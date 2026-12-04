module

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.HessianEnergyError

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Optimal `L²` Error Estimate for Fourth-Order Symmetric Broken-Hessian IPDG

This module proves the Aubin--Nitsche duality `O(h^μ)` `L²(a, b)` error estimate
`exists_sipg_L2_error_le` for fourth-order symmetric broken-Hessian interior penalty DG
(`ε = -1`, `s ≥ 4`, `k ≥ 3`), together with the downward order-restriction linear map
`brokenHsCast4 : BrokenHs hx s →ₗ[ℝ] BrokenHs hx 4` (`s ≥ 4`).

## Main declarations

* `brokenHsCast4`, `brokenCell_brokenHsCast4`, `brokenCellTrace_brokenHsCast4`,
  `nodeJump_brokenHsCast4`, `dgBiharmonicNormSq_brokenHsCast4`, `nodeAvg_brokenHsCast4`,
  `biharmonicIPBilinear_brokenHsCast4`
* `exists_sipg_L2_error_le`
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Polynomial

namespace NumericalAnalysis.DiscontinuousGalerkin

private lemma cs_node_sum_sq {M : ℕ} (f g : Fin M → ℝ) (w : Fin M → ℝ) (hw : ∀ n, 0 < w n) :
    (∑ n : Fin M, f n * g n) ^ 2 ≤
      (∑ n : Fin M, (w n)⁻¹ * (f n) ^ 2) * (∑ n : Fin M, w n * (g n) ^ 2) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
    (fun n ↦ Real.sqrt (w n)⁻¹ * f n) (fun n ↦ Real.sqrt (w n) * g n)
  have hterm : ∀ n, (Real.sqrt (w n)⁻¹ * f n) * (Real.sqrt (w n) * g n) = f n * g n := fun n ↦ by
    have hpos := hw n
    rw [show (Real.sqrt (w n)⁻¹ * f n) * (Real.sqrt (w n) * g n) =
        (Real.sqrt (w n)⁻¹ * Real.sqrt (w n)) * (f n * g n) by ring,
      ← Real.sqrt_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', Real.sqrt_one, one_mul]
  have hsq1 : ∀ n, (Real.sqrt (w n)⁻¹ * f n) ^ 2 = (w n)⁻¹ * (f n) ^ 2 := fun n ↦ by
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (hw n).le)]
  have hsq2 : ∀ n, (Real.sqrt (w n) * g n) ^ 2 = w n * (g n) ^ 2 := fun n ↦ by
    rw [mul_pow, Real.sq_sqrt (hw n).le]
  simp_rw [hterm, hsq1, hsq2] at h1
  exact h1

private noncomputable def wkpCast {a b : ℝ} {m n : ℕ} (h : m = n) :
    TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m →ₗ[ℝ]
      TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 n where
  toFun u := h ▸ u
  map_add' _ _ := by subst h; rfl
  map_smul' _ _ := by subst h; rfl

private lemma value_wkpCast {a b : ℝ} {m n : ℕ} (h : m = n)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m) :
    TauCeti.Wkp.value n (wkpCast h u) = TauCeti.Wkp.value m u := by
  subst h; rfl

private lemma wkpIntervalDeriv_wkpCast {a b : ℝ} {m n : ℕ} (h : m = n) (j : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m) :
    wkpIntervalDeriv a b n j (wkpCast h u) = wkpIntervalDeriv a b m j u := by
  subst h; rfl

private lemma wkpIntervalTrace_wkpCast {a b : ℝ} (hab : a < b) {m n : ℕ} (h : m = n) (j : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m) :
    wkpIntervalTrace hab n j (wkpCast h u) = wkpIntervalTrace hab m j u := by
  subst h; rfl

private lemma norm_wkpCast {a b : ℝ} {m n : ℕ} (h : m = n)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m) :
    ‖wkpCast h u‖ = ‖u‖ := by
  subst h; rfl

private noncomputable def wkpLowerOrderAdd {a b : ℝ} (k : ℕ) :
    ∀ d : ℕ,
      TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + d) →ₗ[ℝ]
        TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 k
  | 0 => LinearMap.id
  | d + 1 =>
      (wkpLowerOrderAdd k d).comp
        ((TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
          (p := 2) (k + d)).toLinearMap)

private lemma value_wkpLowerOrderAdd {a b : ℝ} (k : ℕ) :
    ∀ (d : ℕ) (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + d)),
      TauCeti.Wkp.value k (wkpLowerOrderAdd k d u) = TauCeti.Wkp.value (k + d) u
  | 0, _ => rfl
  | d + 1, u => by
      change TauCeti.Wkp.value k (wkpLowerOrderAdd k d (TauCeti.Wkp.lowerOrderL (k + d) u)) = _
      rw [value_wkpLowerOrderAdd k d, TauCeti.Wkp.lowerOrderL_apply, ← TauCeti.Wkp.value_succ]; rfl

private lemma wkpIntervalDeriv_wkpLowerOrderAdd {a b : ℝ} (k : ℕ) :
    ∀ (d j : ℕ) (_ : j ≤ k)
      (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + d)),
      wkpIntervalDeriv a b k j (wkpLowerOrderAdd k d u) = wkpIntervalDeriv a b (k + d) j u
  | 0, _, _, _ => rfl
  | d + 1, j, hj, u => by
      change wkpIntervalDeriv a b k j
        (wkpLowerOrderAdd k d (TauCeti.Wkp.lowerOrderL (k + d) u)) = _
      rw [wkpIntervalDeriv_wkpLowerOrderAdd k d j hj, TauCeti.Wkp.lowerOrderL_apply]
      exact wkpIntervalDeriv_lowerOrder a b (k + d) j (by omega) u

private noncomputable def wkpLowerOrderTo {a b : ℝ} {m k : ℕ} (hkm : k ≤ m) :
    TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m →ₗ[ℝ]
      TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 k :=
  (wkpLowerOrderAdd k (m - k)).comp (wkpCast (Nat.add_sub_cancel' hkm).symm)

private lemma value_wkpLowerOrderTo {a b : ℝ} {m k : ℕ} (hkm : k ≤ m)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m) :
    TauCeti.Wkp.value k (wkpLowerOrderTo hkm u) = TauCeti.Wkp.value m u := by
  rw [wkpLowerOrderTo, LinearMap.comp_apply, value_wkpLowerOrderAdd, value_wkpCast]

private lemma wkpIntervalDeriv_wkpLowerOrderTo {a b : ℝ} {m k : ℕ} (hkm : k ≤ m)
    (j : ℕ) (hj : j ≤ k) (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m) :
    wkpIntervalDeriv a b k j (wkpLowerOrderTo hkm u) = wkpIntervalDeriv a b m j u := by
  rw [wkpLowerOrderTo, LinearMap.comp_apply, wkpIntervalDeriv_wkpLowerOrderAdd _ _ j hj,
    wkpIntervalDeriv_wkpCast]

private lemma continuousMap_ext_of_projIcc_ae_eq_local {a b : ℝ} (hab : a < b) {f g : C(Icc a b, ℝ)}
    (hae : (fun t ↦ f (projIcc a b hab.le t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ g (projIcc a b hab.le t)) :
    f = g := by
  have heq_Ioo : EqOn (fun t ↦ f (projIcc a b hab.le t))
      (fun t ↦ g (projIcc a b hab.le t)) (Ioo a b) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo
      (f.continuous.comp continuous_projIcc).continuousOn
      (g.continuous.comp continuous_projIcc).continuousOn
  have heq_cl := heq_Ioo.closure
    (f.continuous.comp continuous_projIcc) (g.continuous.comp continuous_projIcc)
  rw [closure_Ioo hab.ne] at heq_cl
  ext p
  simpa [projIcc_of_mem hab.le p.2] using heq_cl p.2

private lemma wkpIntervalTrace_wkpLowerOrderTo {a b : ℝ} (hab : a < b) :
    ∀ {m k : ℕ} (hkm : k ≤ m) (j : ℕ) (_ : j < k)
      (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 m),
      wkpIntervalTrace hab k j (wkpLowerOrderTo hkm u) = wkpIntervalTrace hab m j u := by
  intro m k hkm j hj u
  refine continuousMap_ext_of_projIcc_ae_eq_local hab ?_
  have hae1 := wkpIntervalDeriv_ae_eq_wkpIntervalTrace hab k j hj (wkpLowerOrderTo hkm u)
  have hae2 := wkpIntervalDeriv_ae_eq_wkpIntervalTrace hab m j (lt_of_lt_of_le hj hkm) u
  rw [wkpIntervalDeriv_wkpLowerOrderTo hkm j hj.le u] at hae1
  exact hae1.symm.trans hae2

private lemma mem_brokenHs4_of_mem_brokenHs {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 4 ≤ s)
    {v : Lp ℝ 2 (volume.restrict (Ioo a b))} (hv : v ∈ brokenHsSubmodule hx s) :
    v ∈ brokenHsSubmodule hx 4 := by
  have hm4 : ⌊(4 : ℝ)⌋₊ ≤ ⌊s⌋₊ := Nat.floor_mono hs
  rw [mem_brokenHsSubmodule_iff] at hv ⊢
  intro i
  have hvi := hv i
  rw [memIntervalHs_iff] at hvi ⊢
  obtain ⟨u, hu⟩ := hvi
  let w4 : TauCeti.Wkp volume ⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ 2 ⌊(4 : ℝ)⌋₊ :=
    wkpLowerOrderTo hm4 u.1
  have hw4_mem : w4 ∈ intervalHsSubmodule (x i.castSucc) (x i.succ) 4 := by
    rw [mem_intervalHsSubmodule_iff]
    left; norm_num
  refine ⟨⟨w4, hw4_mem⟩, ?_⟩
  change (TauCeti.Wkp.value ⌊(4 : ℝ)⌋₊ w4 : ℝ → ℝ) =ᵐ[_] v
  rw [value_wkpLowerOrderTo hm4 u.1]
  exact hu

/-- Canonical downward order-restriction map `BrokenHs hx s →ₗ[ℝ] BrokenHs hx 4` for `4 ≤ s`. -/
noncomputable def brokenHsCast4 {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 4 ≤ s) :
    BrokenHs hx s →ₗ[ℝ] BrokenHs hx 4 where
  toFun v := ⟨v.1, mem_brokenHs4_of_mem_brokenHs hx hs v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Cell restriction of `brokenHsCast4 hx hs v` equals `wkpLowerOrderTo` of cell
`brokenCell hx i v`. -/
private lemma brokenCell_brokenHsCast4_eq {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 4 ≤ s)
    (v : BrokenHs hx s) (i : Fin N) :
    (brokenCell hx i (brokenHsCast4 hx hs v)).1 =
      wkpLowerOrderTo (Nat.floor_mono hs) (brokenCell hx i v).1 := by
  apply TauCeti.Wkp.ext ⌊(4 : ℝ)⌋₊; apply Lp.ext
  rw [value_wkpLowerOrderTo]
  exact (brokenCell_value_ae_eq hx i (brokenHsCast4 hx hs v)).trans
    (brokenCell_value_ae_eq hx i v).symm

/-- Cellwise value a.e. equality for `brokenHsCast4 hx hs v`. -/
lemma brokenCell_brokenHsCast4 {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 4 ≤ s)
    (v : BrokenHs hx s) (i : Fin N) :
    (TauCeti.Wkp.value ⌊(4 : ℝ)⌋₊ (brokenCell hx i (brokenHsCast4 hx hs v)).1 : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (x i.castSucc) (x i.succ))]
      TauCeti.Wkp.value ⌊s⌋₊ (brokenCell hx i v).1 := by
  rw [brokenCell_brokenHsCast4_eq hx hs v i, value_wkpLowerOrderTo]

/-- Compatibility of `brokenCellTrace` (`j < 4`) with `brokenHsCast4`. -/
lemma brokenCellTrace_brokenHsCast4 {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 4 ≤ s)
    {j : ℕ} (hj : j < 4) (v : BrokenHs hx s) (i : Fin N) :
    brokenCellTrace hx j i (brokenHsCast4 hx hs v) = brokenCellTrace hx j i v := by
  have hm4 : ⌊(4 : ℝ)⌋₊ ≤ ⌊s⌋₊ := Nat.floor_mono hs
  have hfl4 : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
  have hj' : j < ⌊(4 : ℝ)⌋₊ := by omega
  have h1 : intervalHsTrace (hx.apply_castSucc_lt_succ i) j
      (brokenCell hx i (brokenHsCast4 hx hs v)) =
      wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊(4 : ℝ)⌋₊ j
        (brokenCell hx i (brokenHsCast4 hx hs v)).1 :=
    intervalHsTrace_of_lt (hx.apply_castSucc_lt_succ i) hj' _
  have h2 : intervalHsTrace (hx.apply_castSucc_lt_succ i) j (brokenCell hx i v) =
      wkpIntervalTrace (hx.apply_castSucc_lt_succ i) ⌊s⌋₊ j (brokenCell hx i v).1 :=
    intervalHsTrace_of_lt (hx.apply_castSucc_lt_succ i) (lt_of_lt_of_le hj' hm4) _
  rw [brokenCellTrace_def, brokenCellTrace_def, LinearMap.comp_apply, LinearMap.comp_apply,
    h1, h2, brokenCell_brokenHsCast4_eq hx hs v i,
    wkpIntervalTrace_wkpLowerOrderTo (hx.apply_castSucc_lt_succ i) hm4 j hj']

/-- Compatibility of `nodeJump` (`j < 4`) with `brokenHsCast4`. -/
lemma nodeJump_brokenHsCast4 {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 4 ≤ s)
    {j : ℕ} (hj : j < 4) (n : Fin (N + 1)) (v : BrokenHs hx s) :
    nodeJump hx j n (brokenHsCast4 hx hs v) = nodeJump hx j n v := by
  rw [nodeJump_def hx 4, nodeJump_def hx s]
  split_ifs with hn0 hnN
  · simp only [LinearMap.neg_apply, brokenTraceRight_apply, brokenCellTrace_brokenHsCast4 hx hs hj]
  · simp only [LinearMap.sub_apply, brokenTraceLeft_apply, brokenTraceRight_apply,
      brokenCellTrace_brokenHsCast4 hx hs hj]
  · simp only [brokenTraceLeft_apply, brokenCellTrace_brokenHsCast4 hx hs hj]

/-- Preservation of `dgBiharmonicNormSq` under `brokenHsCast4`. -/
lemma dgBiharmonicNormSq_brokenHsCast4 {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 4 ≤ s)
    (σ₀ σ₁ : ℝ) (v : BrokenHs hx s) :
    dgBiharmonicNormSq hx σ₀ σ₁ (brokenHsCast4 hx hs v) = dgBiharmonicNormSq hx σ₀ σ₁ v := by
  have hm4 : ⌊(4 : ℝ)⌋₊ ≤ ⌊s⌋₊ := Nat.floor_mono hs
  have hfl4 : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
  rw [dgBiharmonicNormSq_def, dgBiharmonicNormSq_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [brokenCell_brokenHsCast4_eq hx hs v i,
      wkpIntervalDeriv_wkpLowerOrderTo hm4 2 (by omega)]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [nodeJump_brokenHsCast4 hx hs (by omega), nodeJump_brokenHsCast4 hx hs (by omega)]

/-- Compatibility of `nodeAvg` (`j < 4`) with `brokenHsCast4`. -/
lemma nodeAvg_brokenHsCast4 {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 4 ≤ s)
    {j : ℕ} (hj : j < 4) (n : Fin (N + 1)) (v : BrokenHs hx s) :
    nodeAvg hx j n (brokenHsCast4 hx hs v) = nodeAvg hx j n v := by
  rw [nodeAvg_def hx (4 : ℝ), nodeAvg_def hx s]
  split_ifs with hn0 hnN
  · simp only [brokenTraceRight_apply, brokenCellTrace_brokenHsCast4 hx hs hj]
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      brokenTraceLeft_apply, brokenTraceRight_apply, brokenCellTrace_brokenHsCast4 hx hs hj]
  · simp only [brokenTraceLeft_apply, brokenCellTrace_brokenHsCast4 hx hs hj]

/-- Preservation of `biharmonicIPBilinear` under `brokenHsCast4`. -/
lemma biharmonicIPBilinear_brokenHsCast4 {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (hs : 4 ≤ s)
    (ε σ₀ σ₁ : ℝ) (w v : BrokenHs hx s) :
    biharmonicIPBilinear hx ε σ₀ σ₁ (brokenHsCast4 hx hs w) (brokenHsCast4 hx hs v) =
      biharmonicIPBilinear hx ε σ₀ σ₁ w v := by
  have hm4 : ⌊(4 : ℝ)⌋₊ ≤ ⌊s⌋₊ := Nat.floor_mono hs
  have hfl4 : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
  rw [biharmonicIPBilinear_apply, biharmonicIPBilinear_apply]
  congr 1
  · congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [brokenCell_brokenHsCast4_eq hx hs w i, brokenCell_brokenHsCast4_eq hx hs v i,
          wkpIntervalDeriv_wkpLowerOrderTo hm4 2 (by omega),
          wkpIntervalDeriv_wkpLowerOrderTo hm4 2 (by omega)]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [nodeAvg_brokenHsCast4 hx hs (by omega), nodeJump_brokenHsCast4 hx hs (by omega),
          nodeAvg_brokenHsCast4 hx hs (by omega), nodeJump_brokenHsCast4 hx hs (by omega)]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [nodeAvg_brokenHsCast4 hx hs (by omega), nodeJump_brokenHsCast4 hx hs (by omega),
        nodeAvg_brokenHsCast4 hx hs (by omega), nodeJump_brokenHsCast4 hx hs (by omega)]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [nodeJump_brokenHsCast4 hx hs (by omega : 0 < 4),
      nodeJump_brokenHsCast4 hx hs (by omega : 1 < 4)]

private lemma biharmonicIPBilinear_cast4_right_clamped {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (w v : BrokenHs hx 4)
    (hv0 : ∀ n : Fin (N + 1), nodeJump hx 0 n v = 0)
    (hv1 : ∀ n : Fin (N + 1), nodeJump hx 1 n v = 0) :
    (biharmonicIPBilinear hx (-1) σ₀ σ₁ w v) ^ 2 ≤
      3 * (1 + 1 / σ₀ + 1 / σ₁) * dgBiharmonicNormSq hx σ₀ σ₁ w *
        (dgBiharmonicNormSq hx σ₀ σ₁ v +
          ∑ n : Fin (N + 1),
            ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n v) ^ 2 +
              nodeLengthScale hx n * (nodeAvg hx 2 n v) ^ 2)) := by
  rw [biharmonicIPBilinear_apply]
  simp only [hv0, hv1, mul_zero, add_zero, zero_sub, neg_mul, one_mul, neg_neg,
    Finset.sum_const_zero]
  set S_vol := ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
    wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i w).1 t *
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i v).1 t
  set S_3 := ∑ n : Fin (N + 1), nodeAvg hx 3 n v * nodeJump hx 0 n w
  set S_2 := ∑ n : Fin (N + 1), nodeAvg hx 2 n v * nodeJump hx 1 n w
  set Iw := ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i w).1 t) ^ 2
  set Iv := ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i v).1 t) ^ 2
  set J0w := ∑ n : Fin (N + 1), (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n w) ^ 2
  set J1w := ∑ n : Fin (N + 1), (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n w) ^ 2
  set A3v := ∑ n : Fin (N + 1), (nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n v) ^ 2
  set A2v := ∑ n : Fin (N + 1), nodeLengthScale hx n * (nodeAvg hx 2 n v) ^ 2
  have hIw_nn : 0 ≤ Iw := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hIv_nn : 0 ≤ Iv := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hJ0w_nn : 0 ≤ J0w := Finset.sum_nonneg fun n _ ↦ by
    have := nodeLengthScale_pos hx n; positivity
  have hJ1w_nn : 0 ≤ J1w := Finset.sum_nonneg fun n _ ↦ by
    have := nodeLengthScale_pos hx n; positivity
  have hA3v_nn : 0 ≤ A3v := Finset.sum_nonneg fun n _ ↦ by
    have := nodeLengthScale_pos hx n; positivity
  have hA2v_nn : 0 ≤ A2v := Finset.sum_nonneg fun n _ ↦ by
    have := nodeLengthScale_pos hx n; positivity
  set Mw := dgBiharmonicNormSq hx σ₀ σ₁ w
  set Mv := dgBiharmonicNormSq hx σ₀ σ₁ v +
    ∑ n : Fin (N + 1),
      ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n v) ^ 2 +
        nodeLengthScale hx n * (nodeAvg hx 2 n v) ^ 2)
  have hMw_nn : 0 ≤ Mw := dgBiharmonicNormSq_nonneg hx hσ₀.le hσ₁.le w
  have hMv_nn : 0 ≤ Mv := add_nonneg (dgBiharmonicNormSq_nonneg hx hσ₀.le hσ₁.le v)
    (Finset.sum_nonneg fun n _ ↦ by have := nodeLengthScale_pos hx n; positivity)
  have hMw_split : Mw = Iw + σ₀ * J0w + σ₁ * J1w := by
    dsimp only [Mw, Iw, J0w, J1w]
    rw [dgBiharmonicNormSq_def]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]; ring
  have hMv_split : Mv = Iv +
      (∑ n : Fin (N + 1),
        (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v) ^ 2 +
          σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v) ^ 2)) +
      A3v + A2v := by
    dsimp only [Mv, Iv, A3v, A2v]
    rw [dgBiharmonicNormSq_def]
    simp only [Finset.sum_add_distrib]; ring
  have hpenv_nn : 0 ≤ ∑ n : Fin (N + 1),
      (σ₀ * (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v) ^ 2 +
        σ₁ * (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v) ^ 2) :=
    Finset.sum_nonneg fun n _ ↦ by have := nodeLengthScale_pos hx n; positivity
  have hIw_le : Iw ≤ Mw := by
    rw [hMw_split]; linarith [mul_nonneg hσ₀.le hJ0w_nn, mul_nonneg hσ₁.le hJ1w_nn]
  have hJ0w_le : J0w ≤ (1 / σ₀) * Mw := by
    rw [one_div_mul_eq_div, le_div_iff₀ hσ₀, mul_comm, hMw_split]
    linarith [mul_nonneg hσ₁.le hJ1w_nn]
  have hJ1w_le : J1w ≤ (1 / σ₁) * Mw := by
    rw [one_div_mul_eq_div, le_div_iff₀ hσ₁, mul_comm, hMw_split]
    linarith [mul_nonneg hσ₀.le hJ0w_nn]
  have hIv_le : Iv ≤ Mv := by rw [hMv_split]; linarith
  have hA3v_le : A3v ≤ Mv := by rw [hMv_split]; linarith
  have hA2v_le : A2v ≤ Mv := by rw [hMv_split]; linarith
  have hSvol_sq : S_vol ^ 2 ≤ Iw * Iv := by
    have hcell : ∀ i : Fin N,
        (∫ t in Ioo (x i.castSucc) (x i.succ),
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i w).1 t *
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i v).1 t) ^ 2 ≤
        (∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i w).1 t) ^ 2) *
        (∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2
            (brokenCell hx i v).1 t) ^ 2) := by
      intro i
      set dw := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i w).1
      set dv := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i v).1
      have hcs := abs_real_inner_le_norm dw dv
      rw [L2.inner_def] at hcs
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs, mul_pow] at hsq
      have hnw : ‖dw‖ ^ 2 = ∫ t in Ioo (x i.castSucc) (x i.succ), (dw t) ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq dw).symm
      have hnv : ‖dv‖ ^ 2 = ∫ t in Ioo (x i.castSucc) (x i.succ), (dv t) ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq dv).symm
      have hint_eq : (∫ t in Ioo (x i.castSucc) (x i.succ), dw t * dv t) =
          ∫ t in Ioo (x i.castSucc) (x i.succ), inner ℝ (dw t) (dv t) :=
        integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [real_inner_comm]; rfl)
      rw [← hint_eq] at hsq
      rw [← hnw, ← hnv]
      exact hsq
    have hsum_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun i ↦ Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i w).1 t) ^ 2))
      (fun i ↦ Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i v).1 t) ^ 2))
    have habs_le : |S_vol| ≤ ∑ i : Fin N,
        Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2 (brokenCell hx i w).1 t) ^ 2) *
        Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 2
            (brokenCell hx i v).1 t) ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hsq := hcell i
      rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact (sq_le_sq.mp (hsq.trans_eq (Real.sq_sqrt (mul_nonneg
        (integral_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _))).symm)).trans_eq (abs_of_nonneg (Real.sqrt_nonneg _))
    have hsq_s := (pow_le_pow_left₀ (abs_nonneg _) habs_le 2).trans hsum_cs
    rw [sq_abs] at hsq_s
    refine hsq_s.trans_eq ?_
    simp only [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), Iw, Iv]
  have hS3_sq : S_3 ^ 2 ≤ J0w * A3v := by
    have h := cs_node_sum_sq (fun n ↦ nodeJump hx 0 n w) (fun n ↦ nodeAvg hx 3 n v)
      (fun n ↦ (nodeLengthScale hx n) ^ 3) (fun n ↦ pow_pos (nodeLengthScale_pos hx n) 3)
    have hinv_eq : ∀ n, ((nodeLengthScale hx n) ^ 3)⁻¹ = (nodeLengthScale hx n)⁻¹ ^ 3 := fun n ↦ by
      rw [inv_pow]
    have hS3_eq : S_3 = ∑ n : Fin (N + 1), nodeJump hx 0 n w * nodeAvg hx 3 n v :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hJ0_eq : J0w = ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3)⁻¹ *
        (nodeJump hx 0 n w) ^ 2 :=
      Finset.sum_congr rfl fun n _ ↦ by rw [hinv_eq]
    rw [hS3_eq, hJ0_eq]; exact h
  have hS2_sq : S_2 ^ 2 ≤ J1w * A2v := by
    have h := cs_node_sum_sq (fun n ↦ nodeJump hx 1 n w) (fun n ↦ nodeAvg hx 2 n v)
      (fun n ↦ nodeLengthScale hx n) (fun n ↦ nodeLengthScale_pos hx n)
    have hS2_eq : S_2 = ∑ n : Fin (N + 1), nodeJump hx 1 n w * nodeAvg hx 2 n v :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hS2_eq]; exact h
  have h3 : ∀ a₁ a₂ a₃ : ℝ, (a₁ + a₂ - a₃) ^ 2 ≤ 3 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) :=
    fun a₁ a₂ a₃ ↦ by
      have hid : 3 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) - (a₁ + a₂ - a₃) ^ 2 =
          (a₁ - a₂) ^ 2 + (a₁ + a₃) ^ 2 + (a₂ + a₃) ^ 2 := by ring
      have hnn : 0 ≤ 3 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) - (a₁ + a₂ - a₃) ^ 2 := by
        rw [hid]; positivity
      linarith only [hnn]
  have h1 : S_vol ^ 2 ≤ Mw * Mv := hSvol_sq.trans (mul_le_mul hIw_le hIv_le hIv_nn hMw_nn)
  have h2 : S_3 ^ 2 ≤ (1 / σ₀) * (Mw * Mv) :=
    hS3_sq.trans ((mul_le_mul hJ0w_le hA3v_le hA3v_nn (by positivity)).trans_eq (by ring))
  have h3t : S_2 ^ 2 ≤ (1 / σ₁) * (Mw * Mv) :=
    hS2_sq.trans ((mul_le_mul hJ1w_le hA2v_le hA2v_nn (by positivity)).trans_eq (by ring))
  calc (S_vol + S_3 - S_2) ^ 2 ≤ 3 * (S_vol ^ 2 + S_3 ^ 2 + S_2 ^ 2) := h3 ..
    _ ≤ 3 * (Mw * Mv + (1 / σ₀) * (Mw * Mv) + (1 / σ₁) * (Mw * Mv)) := by
        linarith only [h1, h2, h3t]
    _ = 3 * (1 + 1 / σ₀ + 1 / σ₁) * Mw * Mv := by ring

/-- **Optimal `O(h^{μ})` `L²(a, b)` error estimate for symmetric IPDG (`ε = -1`)** (`s ≥ 4`,
`k ≥ 3`, `μ = min((k : ℝ) + 1, s)`) on any fixed interval `a < b`: via the Aubin--Nitsche duality
argument using `existsUnique_clampedBiharmonic_wkp4`, there exists `C > 0` depending only on
`(a, b, k, σ₀, σ₁, α, s)` such that
`‖(brokenHsOfGlobal hx s u - u_h.1 : Lp ℝ 2 (volume.restrict (Ioo a b)))‖ ^ 2 ≤`
`  C * (meshSize hx) ^ (2 * μ) * intervalHsNormSq u`. -/
theorem exists_sipg_L2_error_le {a b : ℝ} (hab : a < b) {k : ℕ} (hk : 3 ≤ k) {s : ℝ} (hs : 4 ≤ s)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b) (v : BrokenHsPolySpace hx s k),
      α * dgBiharmonicNormSq hx σ₀ σ₁ v.1 ≤ biharmonicIPBilinear hx (-1) σ₀ σ₁ v.1 v.1) :
    let μ := min ((k : ℝ) + 1) s
    ∃ C > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b) (u : IntervalHs a b s),
      intervalHsTrace hab 0 u ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 →
      intervalHsTrace hab 0 u ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 →
      intervalHsTrace hab 1 u ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 →
      intervalHsTrace hab 1 u ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 →
      ∀ u_h : BrokenHsPolySpace hx s k,
      (∀ v_h : BrokenHsPolySpace hx s k,
        biharmonicIPBilinear hx (-1) σ₀ σ₁ u_h.1 v_h.1 =
          ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 4
              (brokenCell hx i (brokenHsOfGlobal hx s u)).1 t * v_h.1.1 t) →
      ‖(brokenHsOfGlobal hx s u - u_h.1 : Lp ℝ 2 (volume.restrict (Ioo a b)))‖ ^ 2 ≤
        C * (meshSize hx) ^ (2 * μ) * intervalHsNormSq u := by
  intro μ
  have hs72 : 7 / 2 < s := by linarith
  obtain ⟨C_cont, hCcont_pos, hcont⟩ :=
    exists_biharmonicIPBilinear_cont_on_poly (k := k) (-1) hσ₀ hσ₁
  obtain ⟨C_int_u, hCintu_pos, hinterp_u⟩ :=
    exists_clamped_hermiteInterpolant_approx (k := k) hk hs72 σ₀ σ₁
  obtain ⟨C_int4, hCint4_pos, hinterp4⟩ :=
    exists_clamped_hermiteInterpolant_approx (k := k) hk (s := 4) (by norm_num) σ₀ σ₁
  set C_en := (2 + 2 * C_cont / α ^ 2) * C_int_u
  set C_ell := clampedBiharmonicConst a b
  have hCell_nn : 0 ≤ C_ell := (clampedBiharmonicConst_pos a b).le
  set μ4 := min ((k : ℝ) + 1) (4 : ℝ)
  have hμ4_eq : μ4 = 4 := by
    have : (4 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ k + 1)
    exact min_eq_right this
  have h2μ_eq : 2 * (μ4 - 2) + 2 * (μ - 2) = 2 * μ := by
    rw [hμ4_eq]; ring
  refine ⟨3 * (1 + 1 / σ₀ + 1 / σ₁) * C_int4 * C_ell ^ 2 * C_en + 1, by positivity,
    fun {N} _ {x} hx u hua0 hub0 hua1 hub1 u_h huh ↦ ?_⟩
  let e : BrokenHs hx s := brokenHsOfGlobal hx s u - u_h.1
  have he_en : dgBiharmonicNormSq hx σ₀ σ₁ e ≤
      C_en * (meshSize hx) ^ (2 * (μ - 2)) * intervalHsNormSq u := by
    obtain ⟨Iu, _, _, he_int⟩ := hinterp_u hx u hua0 hub0 hua1 hub1
    set e_int := brokenHsOfGlobal hx s u - Iu.1
    set e_disc : BrokenHsPolySpace hx s k := Iu - u_h
    have hdiff : e = e_int - (-e_disc.1) := by
      dsimp [e, e_int, e_disc]; abel
    have hgal := biharmonicIPBilinear_galerkin_orthogonality hx (-1) σ₀ σ₁ hs u hua0 hub0 hua1
      hub1 u_h huh e_disc
    have heq_disc : biharmonicIPBilinear hx (-1) σ₀ σ₁ e_disc.1 e_disc.1 =
        biharmonicIPBilinear hx (-1) σ₀ σ₁ e_int (-e_disc.1) := by
      have hsum_e : e = e_int + e_disc.1 := by
        dsimp [e, e_int, e_disc]; abel
      change biharmonicIPBilinear hx (-1) σ₀ σ₁ e e_disc.1 = 0 at hgal
      rw [hsum_e, map_add, LinearMap.add_apply] at hgal
      rw [map_neg]; linarith
    have hco := hcoerc hx e_disc
    have hct := hcont hx hs72 e_int e_disc
    have hsq_co : (α * dgBiharmonicNormSq hx σ₀ σ₁ e_disc.1) ^ 2 ≤
        (biharmonicIPBilinear hx (-1) σ₀ σ₁ e_disc.1 e_disc.1) ^ 2 := by
      have hnn : 0 ≤ α * dgBiharmonicNormSq hx σ₀ σ₁ e_disc.1 :=
        mul_nonneg hα.le (dgBiharmonicNormSq_nonneg hx hσ₀.le hσ₁.le e_disc.1)
      exact pow_le_pow_left₀ hnn hco 2
    rw [heq_disc, map_neg, neg_sq] at hsq_co
    have hdg_disc_le : dgBiharmonicNormSq hx σ₀ σ₁ e_disc.1 ≤
        (C_cont / α ^ 2) *
          (dgBiharmonicNormSq hx σ₀ σ₁ e_int +
            ∑ n : Fin (N + 1),
              ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n e_int) ^ 2 +
                nodeLengthScale hx n * (nodeAvg hx 2 n e_int) ^ 2)) := by
      set E := dgBiharmonicNormSq hx σ₀ σ₁ e_int +
        ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n e_int) ^ 2 +
          nodeLengthScale hx n * (nodeAvg hx 2 n e_int) ^ 2)
      have hE_nn : 0 ≤ E := add_nonneg (dgBiharmonicNormSq_nonneg hx hσ₀.le hσ₁.le e_int)
        (Finset.sum_nonneg fun n _ ↦ by have := nodeLengthScale_pos hx n; positivity)
      set D := dgBiharmonicNormSq hx σ₀ σ₁ e_disc.1
      have hD_nn : 0 ≤ D := dgBiharmonicNormSq_nonneg hx hσ₀.le hσ₁.le e_disc.1
      rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
      · rw [← hD0]; positivity
      · have h1 : α ^ 2 * D ^ 2 ≤ C_cont * E * D := by
          simpa [mul_pow, D, E] using hsq_co.trans hct
        have h2 : α ^ 2 * D ≤ C_cont * E := by nlinarith
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hα)]
        linarith
    have hsplit := dgBiharmonicNormSq_sub_le hx hσ₀.le hσ₁.le e_int (-e_disc.1)
    have hneg_norm : dgBiharmonicNormSq hx σ₀ σ₁ (-e_disc.1) =
        dgBiharmonicNormSq hx σ₀ σ₁ e_disc.1 := by
      rw [dgBiharmonicNormSq_def, dgBiharmonicNormSq_def]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
        rw [map_neg, Submodule.coe_neg, map_neg]
        filter_upwards [Lp.coeFn_neg
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i e_disc.1).1)]
          with t ht
        change (-wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
          (brokenCell hx i e_disc.1).1 : Lp ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ))))
          t ^ 2 = _
        rw [ht, Pi.neg_apply, neg_sq]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp [map_neg]
    rw [← hdiff, hneg_norm] at hsplit
    have he_int_le : dgBiharmonicNormSq hx σ₀ σ₁ e_int ≤
        dgBiharmonicNormSq hx σ₀ σ₁ e_int +
          ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n e_int) ^ 2 +
            nodeLengthScale hx n * (nodeAvg hx 2 n e_int) ^ 2) :=
      le_add_of_nonneg_right
        (Finset.sum_nonneg fun n _ ↦ by have := nodeLengthScale_pos hx n; positivity)
    have hcomb : dgBiharmonicNormSq hx σ₀ σ₁ e ≤
        (2 + 2 * C_cont / α ^ 2) *
          (dgBiharmonicNormSq hx σ₀ σ₁ e_int +
            ∑ n : Fin (N + 1),
              ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n e_int) ^ 2 +
                nodeLengthScale hx n * (nodeAvg hx 2 n e_int) ^ 2)) := by
      set E_int := dgBiharmonicNormSq hx σ₀ σ₁ e_int +
        ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n e_int) ^ 2 +
          nodeLengthScale hx n * (nodeAvg hx 2 n e_int) ^ 2)
      have hmul : 2 * dgBiharmonicNormSq hx σ₀ σ₁ e_disc.1 ≤ 2 * (C_cont / α ^ 2) * E_int := by
        linarith only [hdg_disc_le]
      have htot_eq : 2 * E_int + 2 * (C_cont / α ^ 2) * E_int =
          (2 + 2 * C_cont / α ^ 2) * E_int := by ring
      linarith only [hsplit, he_int_le, hmul, htot_eq]
    exact hcomb.trans ((mul_le_mul_of_nonneg_left he_int (by positivity)).trans_eq (by ring))
  rcases eq_or_lt_of_le (norm_nonneg (e.1 : Lp ℝ 2 (volume.restrict (Ioo a b)))) with he0 | he_pos
  · change ‖e.1‖ ^ 2 ≤ _
    rw [← he0, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (meshSize_pos hx).le _))
      (intervalHsNormSq_nonneg u)
  obtain ⟨z_wkp, ⟨hz4, hza0, hzb0, hza1, hzb1, hznorm⟩, _⟩ :=
    existsUnique_clampedBiharmonic_wkp4 hab e.1
  have hfl4 : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
  have hz_mem : wkpCast hfl4.symm z_wkp ∈ intervalHsSubmodule a b 4 := by
    rw [mem_intervalHsSubmodule_iff]; left; norm_num
  let z : IntervalHs a b 4 := ⟨wkpCast hfl4.symm z_wkp, hz_mem⟩
  have hz_tr0a : intervalHsTrace hab 0 z ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 := by
    rw [intervalHsTrace_of_lt hab (s := 4) (by rw [hfl4]; omega) z]
    change wkpIntervalTrace hab ⌊(4 : ℝ)⌋₊ 0 (wkpCast hfl4.symm z_wkp)
      ⟨a, left_mem_Icc.mpr hab.le⟩ = 0
    rw [wkpIntervalTrace_wkpCast hab hfl4.symm 0 z_wkp]; exact hza0
  have hz_tr0b : intervalHsTrace hab 0 z ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 := by
    rw [intervalHsTrace_of_lt hab (s := 4) (by rw [hfl4]; omega) z]
    change wkpIntervalTrace hab ⌊(4 : ℝ)⌋₊ 0 (wkpCast hfl4.symm z_wkp)
      ⟨b, right_mem_Icc.mpr hab.le⟩ = 0
    rw [wkpIntervalTrace_wkpCast hab hfl4.symm 0 z_wkp]; exact hzb0
  have hz_tr1a : intervalHsTrace hab 1 z ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 := by
    rw [intervalHsTrace_of_lt hab (s := 4) (by rw [hfl4]; omega) z]
    change wkpIntervalTrace hab ⌊(4 : ℝ)⌋₊ 1 (wkpCast hfl4.symm z_wkp)
      ⟨a, left_mem_Icc.mpr hab.le⟩ = 0
    rw [wkpIntervalTrace_wkpCast hab hfl4.symm 1 z_wkp]; exact hza1
  have hz_tr1b : intervalHsTrace hab 1 z ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 := by
    rw [intervalHsTrace_of_lt hab (s := 4) (by rw [hfl4]; omega) z]
    change wkpIntervalTrace hab ⌊(4 : ℝ)⌋₊ 1 (wkpCast hfl4.symm z_wkp)
      ⟨b, right_mem_Icc.mpr hab.le⟩ = 0
    rw [wkpIntervalTrace_wkpCast hab hfl4.symm 1 z_wkp]; exact hzb1
  obtain ⟨Iz, hIz0, hIz1, he_z_bound⟩ := hinterp4 hx z hz_tr0a hz_tr0b hz_tr1a hz_tr1b
  let e4 : BrokenHs hx 4 := brokenHsCast4 hx hs e
  let e_z : BrokenHs hx 4 := brokenHsOfGlobal hx 4 z - Iz.1
  have hsub_ae : (⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ) : Set ℝ) =ᵐ[volume] Ioo a b := by
    classical
    have hdiff2 : Ioo a b \ (⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ)) ⊆ Set.range x := by
      intro t ⟨htI, htnU⟩
      by_contra htr
      have ht0 : x 0 < t := by rw [hx.isIntervalSubdivision.apply_zero]; exact htI.1
      have htN : t < x (Fin.last N) := by rw [hx.isIntervalSubdivision.apply_last]; exact htI.2
      have hex : ∃ m : ℕ, ∃ hm : m ≤ N, t ≤ x ⟨m, Nat.lt_succ_of_le hm⟩ :=
        ⟨N, le_rfl, htN.le⟩
      let m := Nat.find hex
      have hm_spec : ∃ hm : m ≤ N, t ≤ x ⟨m, Nat.lt_succ_of_le hm⟩ := Nat.find_spec hex
      have hm_le : m ≤ N := hm_spec.1
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        have htx0 : t ≤ x ⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ := by
          simpa [hm0] using hm_spec.2
        exact absurd (ht0.trans_le htx0) (lt_irrefl _)
      let i : Fin N := ⟨m - 1, by omega⟩
      have hi_lt : x i.castSucc < t := by
        by_contra hle
        have hlt_m : m - 1 < m := by omega
        have hbad := Nat.find_min hex hlt_m
        push Not at hbad
        have hbad' := hbad (by omega)
        have hcast_eq : (⟨m - 1, Nat.lt_succ_of_le (by omega)⟩ : Fin (N + 1)) = i.castSucc :=
          Fin.ext rfl
        rw [hcast_eq] at hbad'
        exact absurd (not_lt.mp hle) hbad'.not_ge
      have hi_gt : t < x i.succ := by
        have hle : t ≤ x i.succ := by
          convert hm_spec.2 using 2; ext; dsimp [i]; omega
        refine lt_of_le_of_ne hle ?_
        intro heq; exact htr ⟨i.succ, heq.symm⟩
      exact htnU (Set.mem_iUnion.mpr ⟨i, hi_lt, hi_gt⟩)
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) ((Set.finite_range x).measure_zero volume)
    change ¬(t ∈ ⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ) ↔ t ∈ Ioo a b) at ht
    by_cases h1 : t ∈ ⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ)
    · exfalso
      have h2 : t ∈ Ioo a b := iUnion_subset (cell_subset_Ioo hx) h1
      exact ht ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · have h2 : t ∈ Ioo a b := by
        by_contra h2; exact ht ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
      exact hdiff2 ⟨h2, h1⟩
  have hnorm_e_sq : ‖e.1‖ ^ 2 =
      ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 4
          (brokenCell hx i (brokenHsOfGlobal hx 4 z)).1 t * e4.1 t := by
    have hsq_int : ‖e.1‖ ^ 2 = ∫ t in Ioo a b, (e.1 t) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq e.1).symm
    have hcell_eq : ∀ i : Fin N,
        ∫ t in Ioo (x i.castSucc) (x i.succ),
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 4
            (brokenCell hx i (brokenHsOfGlobal hx 4 z)).1 t * e4.1 t =
        ∫ t in Ioo (x i.castSucc) (x i.succ), (e.1 t) ^ 2 := by
      intro i
      have hca : a ≤ x i.castSucc := (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
      have hdb : x i.succ ≤ b := (hx.isIntervalSubdivision.mem_Icc i.succ).2
      have hcd : x i.castSucc < x i.succ := hx.apply_castSucc_lt_succ i
      have hcell_z : brokenCell hx i (brokenHsOfGlobal hx 4 z) =
          intervalHsRestrict hca hdb 4 z :=
        brokenCell_brokenHsOfGlobal hx z i
      have hres_ae_cell : (TauCeti.Wkp.value ⌊(4 : ℝ)⌋₊ (intervalHsRestrict hca hdb 4 z).1 :
          ℝ → ℝ) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
          TauCeti.Wkp.value ⌊(4 : ℝ)⌋₊ z.1 := by
        have hloc := wkpIntervalDeriv_ae_eq_intervalHsTrace hcd (by norm_num : (0 : ℝ) ≤ 4)
          (j := 0) (by norm_num) (intervalHsRestrict hca hdb 4 z)
        have hglob := ae_restrict_of_ae_restrict_of_subset (cell_subset_Ioo hx i)
          (wkpIntervalDeriv_ae_eq_intervalHsTrace hab (by norm_num : (0 : ℝ) ≤ 4)
            (j := 0) (by norm_num) z)
        rw [wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply] at hloc hglob
        refine hloc.trans ?_
        have htr_eq : (fun t ↦ intervalHsTrace hcd 0 (intervalHsRestrict hca hdb 4 z)
            (projIcc (x i.castSucc) (x i.succ) hcd.le t)) =ᵐ[
              volume.restrict (Ioo (x i.castSucc) (x i.succ))]
            fun t ↦ intervalHsTrace hab 0 z (projIcc a b hab.le t) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have ht_cd : t ∈ Icc (x i.castSucc) (x i.succ) := Ioo_subset_Icc_self ht
          have ht_ab : t ∈ Icc a b := ⟨hca.trans ht_cd.1, ht_cd.2.trans hdb⟩
          rw [projIcc_of_mem hcd.le ht_cd, projIcc_of_mem hab.le ht_ab]
          exact intervalHsTrace_intervalHsRestrict hca hcd hdb (by norm_num) (by norm_num) z
            ⟨t, ht_cd⟩
        exact htr_eq.trans
          (show (fun t ↦ intervalHsTrace hab 0 z (projIcc a b hab.le t)) =ᵐ[
              volume.restrict (Ioo (x i.castSucc) (x i.succ))]
            TauCeti.Wkp.value ⌊(4 : ℝ)⌋₊ z.1 from hglob.mono fun _ ht ↦ ht.symm)
      have hzw : (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 4
          (brokenCell hx i (brokenHsOfGlobal hx 4 z)).1 : ℝ → ℝ) =
          wkpIntervalDeriv (x i.castSucc) (x i.succ) 4 4
            (TauCeti.Wkp.restrictL (show (⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ : Opens ℝ) ≤
              ⟨Ioo a b, isOpen_Ioo⟩ from Ioo_subset_Ioo hca hdb) 4 z_wkp) := by
        rw [congrArg (fun v ↦ (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 4 v.1 :
          ℝ → ℝ)) hcell_z]
        rw [← wkpIntervalDeriv_wkpCast hfl4 4 (intervalHsRestrict hca hdb 4 z).1]
        have hwkpeq : wkpCast hfl4 (intervalHsRestrict hca hdb 4 z).1 =
            TauCeti.Wkp.restrictL (show (⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ : Opens ℝ) ≤
              ⟨Ioo a b, isOpen_Ioo⟩ from Ioo_subset_Ioo hca hdb) 4 z_wkp := by
          apply TauCeti.Wkp.ext 4; apply Lp.ext
          have hres_ae2 := TauCeti.Wkp.value_restrictL_ae
            (show (⟨Ioo (x i.castSucc) (x i.succ), isOpen_Ioo⟩ : Opens ℝ) ≤
              ⟨Ioo a b, isOpen_Ioo⟩ from Ioo_subset_Ioo hca hdb) 4 z_wkp
          have hcv2 : (TauCeti.Wkp.value ⌊(4 : ℝ)⌋₊ z.1 : ℝ → ℝ) =
              TauCeti.Wkp.value 4 z_wkp := by
            change (TauCeti.Wkp.value ⌊(4 : ℝ)⌋₊ (wkpCast hfl4.symm z_wkp) : ℝ → ℝ) =
              TauCeti.Wkp.value 4 z_wkp
            rw [value_wkpCast hfl4.symm z_wkp]
          rw [value_wkpCast hfl4 (intervalHsRestrict hca hdb 4 z).1]
          exact hres_ae_cell.trans (by rw [hcv2]; exact hres_ae2.symm)
        rw [hwkpeq]
      have hae1 := wkpIntervalDeriv_restrictL_ae hca hdb 4 4 le_rfl z_wkp
      have hae2 := ae_restrict_of_ae_restrict_of_subset (cell_subset_Ioo hx i) (Lp.ext_iff.mp hz4)
      have hae_z : (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 4
          (brokenCell hx i (brokenHsOfGlobal hx 4 z)).1 : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioo (x i.castSucc) (x i.succ))] e.1 := by
        rw [hzw]
        exact hae1.trans hae2
      refine integral_congr_ae (hae_z.mono fun t ht ↦ ?_)
      change (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊(4 : ℝ)⌋₊ 4
        (brokenCell hx i (brokenHsOfGlobal hx 4 z)).1 t) * e.1 t = (e.1 t) ^ 2
      rw [ht, sq]
    simp_rw [hcell_eq]
    rw [hsq_int]
    have hint_all : IntegrableOn (fun t ↦ (e.1 t) ^ 2) (Ioo a b) volume :=
      (Lp.memLp e.1).integrable_sq
    rw [sum_setIntegral_Ioo_eq_biUnion hx hint_all]
    exact setIntegral_congr_set hsub_ae.symm
  have hcons := biharmonicIPBilinear_consistency hx (-1) σ₀ σ₁ le_rfl z hz_tr0a hz_tr0b hz_tr1a
    hz_tr1b e4
  have hB_ez : ‖e.1‖ ^ 2 = biharmonicIPBilinear hx (-1) σ₀ σ₁ e4 e_z := by
    rw [hnorm_e_sq, ← hcons, biharmonicIPBilinear_sipg_symm]
    obtain ⟨Pz, hPz⟩ := brokenPolyOfTuple_surjective hx 4 k Iz
    let Iz_s : BrokenHsPolySpace hx s k := brokenPolyOfTuple hx s k Pz
    have hIz_val : Iz_s.1.1 = Iz.1.1 := by
      rw [← hPz]
      apply Lp.ext
      have hsub_union : (Iz_s.1.1 : ℝ → ℝ) =ᵐ[
          volume.restrict (⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ))]
          ((brokenPolyOfTuple hx 4 k Pz).1.1 : ℝ → ℝ) := by
        rw [Filter.EventuallyEq, ae_restrict_iUnion_iff]
        intro i
        have h1 := brokenCell_value_ae_eq hx i Iz_s.1
        have h2 := brokenCell_value_ae_eq hx i (brokenPolyOfTuple hx 4 k Pz).1
        rw [brokenCell_brokenPolyOfTuple] at h1 h2
        have hp1 := intervalHsOfPolynomial_value_ae_eq (x i.castSucc) (x i.succ) s (Pz i).1
        have hp2 := intervalHsOfPolynomial_value_ae_eq (x i.castSucc) (x i.succ) 4 (Pz i).1
        exact h1.symm.trans (hp1.trans (hp2.symm.trans h2))
      have hres_eq : volume.restrict (Ioo a b) =
          volume.restrict (⋃ i : Fin N, Ioo (x i.castSucc) (x i.succ)) :=
        Measure.restrict_congr_set hsub_ae.symm
      exact hsub_union.filter_mono (le_of_eq (congrArg ae hres_eq))
    have hIz_cast : brokenHsCast4 hx hs Iz_s.1 = Iz.1 := Subtype.ext hIz_val
    have hgal_s := biharmonicIPBilinear_galerkin_orthogonality hx (-1) σ₀ σ₁ hs u hua0 hub0
      hua1 hub1 u_h huh Iz_s
    have hgal_4 : biharmonicIPBilinear hx (-1) σ₀ σ₁ e4 Iz.1 = 0 := by
      rw [← hIz_cast]
      change biharmonicIPBilinear hx (-1) σ₀ σ₁ (brokenHsCast4 hx hs e)
        (brokenHsCast4 hx hs Iz_s.1) = 0
      rw [biharmonicIPBilinear_brokenHsCast4 hx hs (-1) σ₀ σ₁ e Iz_s.1]
      exact hgal_s
    dsimp [e_z]
    rw [map_sub, hgal_4, sub_zero]
  have hbd := biharmonicIPBilinear_cast4_right_clamped hx hσ₀ hσ₁ e4 e_z hIz0 hIz1
  rw [← hB_ez] at hbd
  have hnorm_cast : dgBiharmonicNormSq hx σ₀ σ₁ e4 = dgBiharmonicNormSq hx σ₀ σ₁ e :=
    dgBiharmonicNormSq_brokenHsCast4 hx hs σ₀ σ₁ e
  rw [hnorm_cast] at hbd
  have hznorm_sq : intervalHsNormSq z ≤ C_ell ^ 2 * ‖e.1‖ ^ 2 := by
    have hnf : intervalHsNormSq z = ‖z.1‖ ^ 2 := by
      rw [intervalHsNormSq_def]
      have hf4 : Int.fract (4 : ℝ) = 0 := by norm_num
      simp only [hf4, ↓reduceIte, add_zero]
    have hnorm_cast_z : ‖z.1‖ = ‖z_wkp‖ := norm_wkpCast hfl4.symm z_wkp
    rw [hnf, hnorm_cast_z]
    have hsq := pow_le_pow_left₀ (norm_nonneg z_wkp) hznorm 2
    rw [mul_pow] at hsq
    exact hsq
  have hez_bd : dgBiharmonicNormSq hx σ₀ σ₁ e_z +
      ∑ n : Fin (N + 1), ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n e_z) ^ 2 +
        nodeLengthScale hx n * (nodeAvg hx 2 n e_z) ^ 2) ≤
      C_int4 * (meshSize hx) ^ (2 * (μ4 - 2)) * (C_ell ^ 2 * ‖e.1‖ ^ 2) :=
    he_z_bound.trans (mul_le_mul_of_nonneg_left hznorm_sq
      (mul_nonneg hCint4_pos.le (Real.rpow_nonneg (meshSize_pos hx).le _)))
  have h1 : (‖e.1‖ ^ 2) ^ 2 ≤
      3 * (1 + 1 / σ₀ + 1 / σ₁) * dgBiharmonicNormSq hx σ₀ σ₁ e *
        (C_int4 * (meshSize hx) ^ (2 * (μ4 - 2)) * (C_ell ^ 2 * ‖e.1‖ ^ 2)) :=
    hbd.trans (mul_le_mul_of_nonneg_left hez_bd
      (mul_nonneg (by positivity) (dgBiharmonicNormSq_nonneg hx hσ₀.le hσ₁.le e)))
  have he_sq_pos : 0 < ‖e.1‖ ^ 2 := sq_pos_of_pos he_pos
  have hdiv : ‖e.1‖ ^ 2 ≤
      3 * (1 + 1 / σ₀ + 1 / σ₁) * C_int4 * C_ell ^ 2 *
        (meshSize hx) ^ (2 * (μ4 - 2)) * dgBiharmonicNormSq hx σ₀ σ₁ e := by
    have h1' : ‖e.1‖ ^ 2 * ‖e.1‖ ^ 2 ≤
        (3 * (1 + 1 / σ₀ + 1 / σ₁) * C_int4 * C_ell ^ 2 *
          (meshSize hx) ^ (2 * (μ4 - 2)) * dgBiharmonicNormSq hx σ₀ σ₁ e) * ‖e.1‖ ^ 2 := by
      have hr : (‖e.1‖ ^ 2) ^ 2 = ‖e.1‖ ^ 2 * ‖e.1‖ ^ 2 := sq _
      rw [← hr]
      refine h1.trans_eq ?_
      ring
    exact le_of_mul_le_mul_right h1' he_sq_pos
  have h2 : ‖e.1‖ ^ 2 ≤
      3 * (1 + 1 / σ₀ + 1 / σ₁) * C_int4 * C_ell ^ 2 * C_en *
        ((meshSize hx) ^ (2 * (μ4 - 2)) * (meshSize hx) ^ (2 * (μ - 2))) *
        intervalHsNormSq u := by
    have hc_nn : 0 ≤ 3 * (1 + 1 / σ₀ + 1 / σ₁) * C_int4 * C_ell ^ 2 *
        (meshSize hx) ^ (2 * (μ4 - 2)) := by
      have hms_nn : 0 ≤ meshSize hx := (meshSize_pos hx).le
      positivity
    have hmul := mul_le_mul_of_nonneg_left he_en hc_nn
    exact hdiv.trans (hmul.trans_eq (by ring))
  have hcombine : (meshSize hx) ^ (2 * (μ4 - 2)) * (meshSize hx) ^ (2 * (μ - 2)) =
      (meshSize hx) ^ (2 * μ) := by
    rw [← Real.rpow_add (meshSize_pos hx), h2μ_eq]
  rw [hcombine] at h2
  have hlast : 3 * (1 + 1 / σ₀ + 1 / σ₁) * C_int4 * C_ell ^ 2 * C_en *
      (meshSize hx) ^ (2 * μ) * intervalHsNormSq u ≤
      (3 * (1 + 1 / σ₀ + 1 / σ₁) * C_int4 * C_ell ^ 2 * C_en + 1) *
        (meshSize hx) ^ (2 * μ) * intervalHsNormSq u := by
    have hnn1 : 0 ≤ (meshSize hx) ^ (2 * μ) * intervalHsNormSq u :=
      mul_nonneg (Real.rpow_nonneg (meshSize_pos hx).le _) (intervalHsNormSq_nonneg u)
    have hcoef : 3 * (1 + 1 / σ₀ + 1 / σ₁) * C_int4 * C_ell ^ 2 * C_en ≤
        3 * (1 + 1 / σ₀ + 1 / σ₁) * C_int4 * C_ell ^ 2 * C_en + 1 := by linarith
    calc 3 * (1 + 1 / σ₀ + 1 / σ₁) * C_int4 * C_ell ^ 2 * C_en *
          (meshSize hx) ^ (2 * μ) * intervalHsNormSq u
        = (3 * (1 + 1 / σ₀ + 1 / σ₁) * C_int4 * C_ell ^ 2 * C_en) *
            ((meshSize hx) ^ (2 * μ) * intervalHsNormSq u) := by ring
      _ ≤ (3 * (1 + 1 / σ₀ + 1 / σ₁) * C_int4 * C_ell ^ 2 * C_en + 1) *
            ((meshSize hx) ^ (2 * μ) * intervalHsNormSq u) :=
          mul_le_mul_of_nonneg_right hcoef hnn1
      _ = (3 * (1 + 1 / σ₀ + 1 / σ₁) * C_int4 * C_ell ^ 2 * C_en + 1) *
            (meshSize hx) ^ (2 * μ) * intervalHsNormSq u := by ring
  exact h2.trans hlast

end NumericalAnalysis.DiscontinuousGalerkin
