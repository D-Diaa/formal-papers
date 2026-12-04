module

public import PaperLib.Probability.RandomMatrixUniversality.AiryDiscreteIms

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Stochastic Airy Operator Lower Bound for GOE

First half of the Ramirez--Rider--Virág (2011) tridiagonal operator limit for the `β = 1` GOE top
eigenvalues:

* Discrete Courant--Fischer variational characterization of the scaled Dumitriu--Edelman
  tridiagonal eigenvalues `airyTridiagEigenvalue` / `coupledAiryEigenvalue`.
* Countable-rational modulus of continuity events `IsAiryGoodMod` for `airyWienerPath` and
  explicit `AiryFormSpace` norm boundedness of `airyForm`.
* `ProbabilityTheory.tendsto_prob_coupledAiryEigenvalue_lt_sub`: lower bound in probability for
  every coupled tridiagonal eigenvalue via IMS localization and piecewise-linear embedding.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace ProbabilityTheory

/-! ### Section 1: Discrete Courant--Fischer for `airyTridiagForm` -/

/-- The `r`-th Airy-rescaled upper-edge eigenvalue `N^{2/3} (2 - λ_r)` of the scaled tridiagonal
matrix `tridiagMatrixScaled N d e`, extended by `2 * N^{2/3}` when `N ≤ r`. -/
def airyTridiagEigenvalue (N : ℕ) (d : Fin N → ℝ) (e : Fin (N - 1) → ℝ) (r : ℕ) : ℝ :=
  (N : ℝ) ^ ((2 : ℝ) / 3) * (2 -
    if hr : r < N then
      (isHermitian_tridiagMatrixScaled N d e).eigenvalues₀ ⟨r, by simpa using hr⟩
    else 0)

theorem airyTridiagEigenvalue_def (N : ℕ) (d : Fin N → ℝ) (e : Fin (N - 1) → ℝ) (r : ℕ) :
    airyTridiagEigenvalue N d e r =
      (N : ℝ) ^ ((2 : ℝ) / 3) * (2 -
        if hr : r < N then
          (isHermitian_tridiagMatrixScaled N d e).eigenvalues₀ ⟨r, by simpa using hr⟩
        else 0) := by rfl

/-- The `r`-th coupled Airy-rescaled tridiagonal eigenvalue on `AiryCouplingSpace`. -/
def coupledAiryEigenvalue (N : ℕ) (p : AiryCouplingSpace) (r : ℕ) : ℝ :=
  airyTridiagEigenvalue N (coupledDiag N p) (coupledSubdiag N p) r

theorem coupledAiryEigenvalue_def (N : ℕ) (p : AiryCouplingSpace) (r : ℕ) :
    coupledAiryEigenvalue N p r =
      airyTridiagEigenvalue N (coupledDiag N p) (coupledSubdiag N p) r := by rfl

@[simp]
theorem coupledAiryEigenvalue_zero_N (p : AiryCouplingSpace) (r : ℕ) :
    coupledAiryEigenvalue 0 p r = 0 := by
  rw [coupledAiryEigenvalue_def, airyTridiagEigenvalue_def]
  simp [Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)]

theorem measurable_tridiagMatrixScaled_pair (N : ℕ) :
    Measurable (fun q : (Fin N → ℝ) × (Fin (N - 1) → ℝ) ↦
      tridiagMatrixScaled N q.1 q.2) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  simp only [tridiagMatrixScaled_apply, tridiagMatrix_def]
  refine measurable_const.mul ?_
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    exact (measurable_pi_apply j).comp measurable_fst
  · simp only [hij, ↓reduceIte]
    by_cases h1 : i.val + 1 = j.val
    · simp only [h1, ↓reduceDIte]
      exact (measurable_pi_apply (⟨i.val, by omega⟩ : Fin (N - 1))).comp measurable_snd
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.val + 1 = i.val
      · simp only [h2, ↓reduceDIte]
        exact (measurable_pi_apply (⟨j.val, by omega⟩ : Fin (N - 1))).comp measurable_snd
      · simp only [h2, ↓reduceDIte]
        exact measurable_const

theorem measurable_coupledAiryEigenvalue (N r : ℕ) :
    Measurable (fun p : AiryCouplingSpace ↦ coupledAiryEigenvalue N p r) := by
  simp only [coupledAiryEigenvalue_def, airyTridiagEigenvalue_def]
  refine measurable_const.mul (measurable_const.sub ?_)
  by_cases hr : r < N
  · simp only [hr, ↓reduceDIte]
    have hmat : Measurable (fun p : AiryCouplingSpace ↦
        (⟨tridiagMatrixScaled N (coupledDiag N p) (coupledSubdiag N p),
          isHermitian_tridiagMatrixScaled N (coupledDiag N p) (coupledSubdiag N p)⟩ :
          {A : Matrix (Fin N) (Fin N) ℝ // A.IsHermitian})) :=
      Measurable.subtype_mk ((measurable_tridiagMatrixScaled_pair N).comp
        ((measurable_coupledDiag N).prodMk (measurable_coupledSubdiag N)))
    exact ((measurable_pi_apply ⟨r, by simpa using hr⟩).comp
      (Matrix.measurable_eigenvalues₀ (n := Fin N) (𝕜 := ℝ))).comp hmat
  · simp only [hr, ↓reduceDIte]
    exact measurable_const

/-- Spectral diagonalization of `airyTridiagForm` in the ordered orthonormal eigenbasis of
`tridiagMatrixScaled N d e`. -/
private lemma airyTridiagForm_eq_sum_eigenbasis (N : ℕ) (d : Fin N → ℝ) (e : Fin (N - 1) → ℝ) :
    let hA := isHermitian_tridiagMatrixScaled N d e
    let b := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
      finrank_euclideanSpace
    ∀ u : Fin N → ℝ,
      airyTridiagForm N d e u =
        ∑ j : Fin (Fintype.card (Fin N)),
          (N : ℝ) ^ ((2 : ℝ) / 3) * (2 - hA.eigenvalues₀ j) *
            (b.repr (WithLp.toLp 2 u) j) ^ 2 ∧
      ∑ i : Fin N, (u i) ^ 2 =
        ∑ j : Fin (Fintype.card (Fin N)), (b.repr (WithLp.toLp 2 u) j) ^ 2 := by
  intro hA b u
  set x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 u
  have hnorm_sq : ∑ i : Fin N, (u i) ^ 2 =
      ∑ j : Fin (Fintype.card (Fin N)), (b.repr x j) ^ 2 := by
    have h1 : ‖x‖ ^ 2 = ∑ i : Fin N, (u i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [x, Real.norm_eq_abs, sq_abs]
    have h2 : ‖b.repr x‖ ^ 2 = ∑ j : Fin (Fintype.card (Fin N)), (b.repr x j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [← h1, ← h2, LinearIsometryEquiv.norm_map]
  have hquad : dotProduct u ((tridiagMatrixScaled N d e).mulVec u) =
      ∑ j : Fin (Fintype.card (Fin N)), hA.eigenvalues₀ j * (b.repr x j) ^ 2 := by
    set T := Matrix.toEuclideanLin (tridiagMatrixScaled N d e)
    have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    have hdot : dotProduct u ((tridiagMatrixScaled N d e).mulVec u) = ⟪x, T x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [x, T, dotProduct_comm]
    rw [hdot, ← b.repr.inner_map_map x (T x), EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heig := hT.eigenvectorBasis_apply_self_apply finrank_euclideanSpace x j
    change (b.repr (T x) j) * (b.repr x j) = hA.eigenvalues₀ j * (b.repr x j) ^ 2
    rw [heig]
    change (hA.eigenvalues₀ j * b.repr x j) * b.repr x j = hA.eigenvalues₀ j * (b.repr x j) ^ 2
    ring
  refine ⟨?_, hnorm_sq⟩
  rw [airyTridiagForm_def, hnorm_sq, hquad, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Discrete Courant--Fischer upper bound: if `v : Fin (r + 1) → (Fin N → ℝ)` is linearly
independent and `airyTridiagForm N d e ≤ M * ‖·‖₂²` on its span, then
`airyTridiagEigenvalue N d e r ≤ M`. -/
theorem airyTridiagEigenvalue_le_of_span {N r : ℕ} (hr : r < N) (d : Fin N → ℝ)
    (e : Fin (N - 1) → ℝ) {M : ℝ} (v : Fin (r + 1) → (Fin N → ℝ))
    (hli : LinearIndependent ℝ v)
    (hbd : ∀ a : Fin (r + 1) → ℝ,
      airyTridiagForm N d e (∑ i, a i • v i) ≤ M * ∑ k : Fin N, (∑ i, a i • v i) k ^ 2) :
    airyTridiagEigenvalue N d e r ≤ M := by
  have hA := isHermitian_tridiagMatrixScaled N d e
  set b := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
  have hspec := airyTridiagForm_eq_sum_eigenbasis N d e
  -- Map `a ↦ (b.repr (toLp 2 (∑ a_i • v_i)) k)_{k < r}` has nontrivial kernel by `finrank`.
  let L : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun a k ↦ b.repr (WithLp.toLp 2 (∑ i, a i • v i)) ⟨k.val, by
        rw [Fintype.card_fin]; exact k.isLt.trans hr⟩
      map_add' := fun a₁ a₂ ↦ by
        ext k
        have hsum : ∑ i, (a₁ + a₂) i • v i = (∑ i, a₁ i • v i) + (∑ i, a₂ i • v i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ add_smul _ _ _
        change b.repr (WithLp.toLp 2 (∑ i, (a₁ + a₂) i • v i)) _ =
          b.repr (WithLp.toLp 2 (∑ i, a₁ i • v i)) _ + b.repr (WithLp.toLp 2 (∑ i, a₂ i • v i)) _
        rw [hsum, WithLp.toLp_add, map_add]; rfl
      map_smul' := fun c a ↦ by
        ext k
        have hsum : ∑ i, (c • a) i • v i = c • (∑ i, a i • v i) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
        change b.repr (WithLp.toLp 2 (∑ i, (c • a) i • v i)) _ =
          c * b.repr (WithLp.toLp 2 (∑ i, a i • v i)) _
        rw [hsum, WithLp.toLp_smul, map_smul]; rfl }
  have hnotinj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_fin] at hle
    omega
  have hex : ∃ a : Fin (r + 1) → ℝ, a ≠ 0 ∧ L a = 0 := by
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨a₁, a₂, heq, hne⟩ := hnotinj
    exact ⟨a₁ - a₂, sub_ne_zero.mpr hne, by rw [map_sub, heq, sub_self]⟩
  obtain ⟨a, ha_ne, ha_ker⟩ := hex
  set u : Fin N → ℝ := ∑ i, a i • v i
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hcoeff := Fintype.linearIndependent_iff.mp hli a hu0
    exact ha_ne (funext hcoeff)
  have hu_sq_pos : 0 < ∑ k : Fin N, (u k) ^ 2 := by
    have hex_k : ∃ k : Fin N, u k ≠ 0 := by
      by_contra hall; push Not at hall; exact hu_ne (funext hall)
    obtain ⟨k₀, hk₀⟩ := hex_k
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hk₀)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀))
  have hlow : airyTridiagEigenvalue N d e r * (∑ k : Fin N, (u k) ^ 2) ≤
      airyTridiagForm N d e u := by
    rw [(hspec u).1, (hspec u).2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j.val < r
    · have h0 : b.repr (WithLp.toLp 2 u) j = 0 := by
        have hk := congrFun ha_ker ⟨j.val, hj⟩
        simpa [L, u] using hk
      rw [h0, zero_pow two_ne_zero, mul_zero, mul_zero]
    · push Not at hj
      have hrj : (⟨r, by simpa using hr⟩ : Fin (Fintype.card (Fin N))) ≤ j := hj
      have hev_le : hA.eigenvalues₀ j ≤ hA.eigenvalues₀ ⟨r, by simpa using hr⟩ :=
        hA.eigenvalues₀_antitone hrj
      rw [airyTridiagEigenvalue_def, dite_eq_left hr]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (by linarith only [hev_le]) (by positivity)
  have hup := hbd a
  nlinarith only [hlow, hup, hu_sq_pos]

/-- Discrete Courant--Fischer lower witness: for `r < N`, the top `r + 1` orthonormal eigenvectors
of `tridiagMatrixScaled N d e` span an `(r + 1)`-dimensional subspace on which
`airyTridiagForm N d e ≤ airyTridiagEigenvalue N d e r * ‖·‖₂²`. -/
theorem exists_subspace_airyTridiagForm_le {N r : ℕ} (hr : r < N) (d : Fin N → ℝ)
    (e : Fin (N - 1) → ℝ) :
    ∃ w : Fin (r + 1) → (Fin N → ℝ),
      (∀ a : Fin (r + 1) → ℝ,
        ∑ k : Fin N, (∑ i, a i • w i) k ^ 2 = ∑ i : Fin (r + 1), (a i) ^ 2) ∧
      (∀ a : Fin (r + 1) → ℝ,
        airyTridiagForm N d e (∑ i, a i • w i) ≤
          airyTridiagEigenvalue N d e r * (∑ i : Fin (r + 1), (a i) ^ 2)) := by
  have hA := isHermitian_tridiagMatrixScaled N d e
  set b := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
  have hspec := airyTridiagForm_eq_sum_eigenbasis N d e
  let idx : Fin (r + 1) → Fin (Fintype.card (Fin N)) :=
    fun i ↦ ⟨i.val, by rw [Fintype.card_fin]; omega⟩
  let w : Fin (r + 1) → (Fin N → ℝ) := fun i k ↦ b (idx i) k
  have hrepr : ∀ (a : Fin (r + 1) → ℝ) (j : Fin (Fintype.card (Fin N))),
      b.repr (WithLp.toLp 2 (∑ i, a i • w i)) j =
        if hj : j.val < r + 1 then a ⟨j.val, hj⟩ else 0 := by
    intro a j
    have hlp : WithLp.toLp 2 (∑ i, a i • w i) = ∑ i, a i • b (idx i) := by
      ext k; simp [w, Finset.sum_apply]
    rw [hlp, b.repr_apply_apply, inner_sum]
    have hterm : ∀ i : Fin (r + 1), ⟪b j, a i • b (idx i)⟫_ℝ =
        a i * (if j = idx i then (1 : ℝ) else 0) := fun i ↦ by
      rw [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal j (idx i)]
    simp_rw [hterm]
    split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
      · have heq : idx ⟨j.val, hj⟩ = j := Fin.ext rfl
        rw [ite_eq_left heq.symm, mul_one]
      · intro i _ hi
        have hne : j ≠ idx i := fun h ↦ hi (Fin.ext (by simpa [idx] using congrArg Fin.val h.symm))
        rw [ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : j ≠ idx i := fun h ↦ hj (by
        have := congrArg Fin.val h; dsimp only [idx] at this; omega)
      rw [ite_eq_right hne, mul_zero]
  refine ⟨w, fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [(hspec (∑ i, a i • w i)).2]
    have hcongr : ∑ j : Fin (Fintype.card (Fin N)),
          (b.repr (WithLp.toLp 2 (∑ i, a i • w i)) j) ^ 2 =
        ∑ j : Fin (Fintype.card (Fin N)),
          (if hj : j.val < r + 1 then a ⟨j.val, hj⟩ else 0) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2) (hrepr a j)
    rw [hcongr]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (Fintype.card (Fin N)) ↦ j.val < r + 1)]
    have htail : ∑ j : Fin (Fintype.card (Fin N)) with ¬ j.val < r + 1,
        (if hj : j.val < r + 1 then a ⟨j.val, hj⟩ else 0) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [dite_eq_right (Finset.mem_filter.mp hj).2, zero_pow two_ne_zero]
    rw [htail, add_zero]
    refine Finset.sum_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (r + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun i _ ↦ ⟨idx i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
      (fun j hj ↦ by rw [dite_eq_left (Finset.mem_filter.mp hj).2])
  · rw [(hspec (∑ i, a i • w i)).1]
    have hcongr : ∑ j : Fin (Fintype.card (Fin N)),
          (N : ℝ) ^ ((2 : ℝ) / 3) * (2 - hA.eigenvalues₀ j) *
            (b.repr (WithLp.toLp 2 (∑ i, a i • w i)) j) ^ 2 =
        ∑ j : Fin (Fintype.card (Fin N)),
          (N : ℝ) ^ ((2 : ℝ) / 3) * (2 - hA.eigenvalues₀ j) *
            (if hj : j.val < r + 1 then a ⟨j.val, hj⟩ else 0) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hrepr a j]
    rw [hcongr]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (Fintype.card (Fin N)) ↦ j.val < r + 1)]
    have htail : ∑ j : Fin (Fintype.card (Fin N)) with ¬ j.val < r + 1,
        (N : ℝ) ^ ((2 : ℝ) / 3) * (2 - hA.eigenvalues₀ j) *
          (if hj : j.val < r + 1 then a ⟨j.val, hj⟩ else 0) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [dite_eq_right (Finset.mem_filter.mp hj).2, zero_pow two_ne_zero, mul_zero]
    rw [htail, add_zero]
    have hbij : ∑ j : Fin (Fintype.card (Fin N)) with j.val < r + 1,
          (N : ℝ) ^ ((2 : ℝ) / 3) * (2 - hA.eigenvalues₀ j) *
            (if hj : j.val < r + 1 then a ⟨j.val, hj⟩ else 0) ^ 2 =
        ∑ i : Fin (r + 1),
          (N : ℝ) ^ ((2 : ℝ) / 3) * (2 - hA.eigenvalues₀ (idx i)) * (a i) ^ 2 :=
      Finset.sum_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (r + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun i _ ↦ ⟨idx i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
        (fun j hj ↦ by rw [dite_eq_left (Finset.mem_filter.mp hj).2])
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [airyTridiagEigenvalue_def, dite_eq_left hr]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hle : idx i ≤ ⟨r, by simpa using hr⟩ := Nat.lt_succ_iff.mp i.isLt
    have hev := hA.eigenvalues₀_antitone hle
    exact mul_le_mul_of_nonneg_left (by linarith only [hev]) (by positivity)

/-! ### Section 2: Modulus of Continuity Event and Explicit `airyForm` Bound -/

/-- Countable-rational modulus of continuity event for `airyWienerPath p.1` on `[0, R]` at step
`2 * h` with oscillation bound `ω`. -/
def IsAiryGoodMod (R : ℕ) (h ω : ℝ) (p : AiryCouplingSpace) : Prop :=
  ∀ q₁ q₂ : ℚ, (q₁ : ℝ) ∈ Icc (0 : ℝ) (R : ℝ) → (q₂ : ℝ) ∈ Icc (0 : ℝ) (R : ℝ) →
    |(q₁ : ℝ) - (q₂ : ℝ)| ≤ 2 * h → |airyWienerPath p.1 q₁ - airyWienerPath p.1 q₂| ≤ ω

theorem isAiryGoodMod_def (R : ℕ) (h ω : ℝ) (p : AiryCouplingSpace) :
    IsAiryGoodMod R h ω p ↔
      ∀ q₁ q₂ : ℚ, (q₁ : ℝ) ∈ Icc (0 : ℝ) (R : ℝ) → (q₂ : ℝ) ∈ Icc (0 : ℝ) (R : ℝ) →
        |(q₁ : ℝ) - (q₂ : ℝ)| ≤ 2 * h → |airyWienerPath p.1 q₁ - airyWienerPath p.1 q₂| ≤ ω := by
  rfl

theorem measurableSet_isAiryGoodMod (R : ℕ) (h ω : ℝ) :
    MeasurableSet {p : AiryCouplingSpace | IsAiryGoodMod R h ω p} := by
  have heq : {p : AiryCouplingSpace | IsAiryGoodMod R h ω p} =
      ⋂ q₁ : ℚ, ⋂ q₂ : ℚ,
        if (q₁ : ℝ) ∈ Icc (0 : ℝ) (R : ℝ) ∧ (q₂ : ℝ) ∈ Icc (0 : ℝ) (R : ℝ) ∧
            |(q₁ : ℝ) - (q₂ : ℝ)| ≤ 2 * h then
          {p : AiryCouplingSpace | |airyWienerPath p.1 q₁ - airyWienerPath p.1 q₂| ≤ ω}
        else Set.univ := by
    ext p; simp only [mem_ofPred_eq, mem_iInter, isAiryGoodMod_def]
    constructor
    · intro hp q₁ q₂
      split_ifs with hc
      · exact hp q₁ q₂ hc.1 hc.2.1 hc.2.2
      · exact Set.mem_univ p
    · intro hp q₁ q₂ h1 h2 h3
      have hspec := hp q₁ q₂
      rw [ite_eq_left ⟨h1, h2, h3⟩] at hspec; exact hspec
  rw [heq]
  refine MeasurableSet.iInter fun q₁ ↦ MeasurableSet.iInter fun q₂ ↦ ?_
  split_ifs
  · have hmeas (q : ℚ) : Measurable (fun p : AiryCouplingSpace ↦ airyWienerPath p.1 q) := by
      simp_rw [airyWienerPath_def]
      exact (measurable_gluedWienerProcess (q : ℝ).toNNReal).comp measurable_fst
    exact measurableSet_le
      (continuous_abs.measurable.comp ((hmeas q₁).sub (hmeas q₂))) measurable_const
  · exact MeasurableSet.univ

/-- Any point `x ∈ [0, R]` (`0 < R : ℕ`) can be approximated within `δ > 0` by a rational
`q ∈ [0, R]`. -/
private lemma exists_rat_mem_Icc_close {R : ℕ} (hR : 0 < R) {x δ : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (R : ℝ)) (hδ : 0 < δ) :
    ∃ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) (R : ℝ) ∧ |(q : ℝ) - x| < δ := by
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · exact ⟨0, ⟨by norm_num, by simp⟩, by simpa using hδ⟩
  · rcases hx.2.eq_or_lt with rfl | hx_lt
    · exact ⟨R, ⟨by simp, by simp⟩, by simpa using hδ⟩
    · have hlo : max (0 : ℝ) (x - δ) < min (R : ℝ) (x + δ) := by
        simp only [max_lt_iff, lt_min_iff]
        exact ⟨⟨Nat.cast_pos.mpr hR, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlo
      refine ⟨q, ⟨(le_max_left _ _).trans h1.le, h2.le.trans (min_le_left _ _)⟩, ?_⟩
      rw [abs_lt]
      exact ⟨by linarith [(le_max_right _ _).trans_lt h1],
        by linarith [h2.trans_le (min_le_right _ _)]⟩

/-- `IsAiryGoodMod R h ω p` implies the continuous oscillation bound on `[0, R]` at step `h`. -/
theorem isAiryGoodMod_imp_osc {R : ℕ} (hR : 0 < R) {h ω : ℝ} (hh : 0 < h)
    {p : AiryCouplingSpace} (hp : IsAiryGoodMod R h ω p) :
    ∀ x ∈ Icc (0 : ℝ) (R : ℝ), ∀ y ∈ Icc (0 : ℝ) (R : ℝ), |x - y| ≤ h →
      |airyWienerPath p.1 x - airyWienerPath p.1 y| ≤ ω := by
  intro x hx y hy hxy
  have hcont := continuous_airyWienerPath p.1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x))
    (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := y))
    (ε / 2) (half_pos hε)
  obtain ⟨q₁, hq₁, hd₁⟩ := exists_rat_mem_Icc_close hR hx (lt_min hδ₁ (half_pos hh))
  obtain ⟨q₂, hq₂, hd₂⟩ := exists_rat_mem_Icc_close hR hy (lt_min hδ₂ (half_pos hh))
  have hq12 : |(q₁ : ℝ) - (q₂ : ℝ)| ≤ 2 * h := by
    have htri : (q₁ : ℝ) - (q₂ : ℝ) = ((q₁ : ℝ) - x) + (x - y) - ((q₂ : ℝ) - y) := by ring
    rw [htri]
    have h1 : |((q₁ : ℝ) - x) + (x - y) - ((q₂ : ℝ) - y)| ≤
        |(q₁ : ℝ) - x| + |x - y| + |(q₂ : ℝ) - y| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith [h1, hxy, hd₁.trans_le (min_le_right _ _), hd₂.trans_le (min_le_right _ _)]
  have hmid := hp q₁ q₂ hq₁ hq₂ hq12
  have he1 : |airyWienerPath p.1 q₁ - airyWienerPath p.1 x| < ε / 2 := by
    simpa [Real.dist_eq] using hb₁ (by simpa [Real.dist_eq] using hd₁.trans_le (min_le_left _ _))
  have he2 : |airyWienerPath p.1 q₂ - airyWienerPath p.1 y| < ε / 2 := by
    simpa [Real.dist_eq] using hb₂ (by simpa [Real.dist_eq] using hd₂.trans_le (min_le_left _ _))
  have hrew : airyWienerPath p.1 x - airyWienerPath p.1 y =
      (airyWienerPath p.1 q₁ - airyWienerPath p.1 q₂) -
        (airyWienerPath p.1 q₁ - airyWienerPath p.1 x) +
        (airyWienerPath p.1 q₂ - airyWienerPath p.1 y) := by ring
  rw [hrew]
  have htri2 : |(airyWienerPath p.1 q₁ - airyWienerPath p.1 q₂) -
        (airyWienerPath p.1 q₁ - airyWienerPath p.1 x) +
        (airyWienerPath p.1 q₂ - airyWienerPath p.1 y)| ≤
      |airyWienerPath p.1 q₁ - airyWienerPath p.1 q₂| +
        |airyWienerPath p.1 q₁ - airyWienerPath p.1 x| +
        |airyWienerPath p.1 q₂ - airyWienerPath p.1 y| :=
    (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith [htri2, hmid, he1, he2]

/-- The probability that `IsAiryGoodMod R (airyMesh N) ω` fails tends to `0` as `N → ∞`. -/
theorem tendsto_prob_not_isAiryGoodMod (R : ℕ) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun N : ℕ ↦ airyCouplingMeasure.real {p | ¬ IsAiryGoodMod R (airyMesh N) ω p})
      atTop (𝓝 0) := by
  let A : ℕ → Set AiryCouplingSpace :=
    fun m ↦ {p | ¬ IsAiryGoodMod R (1 / ((m + 1 : ℕ) : ℝ)) ω p}
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦ (measurableSet_isAiryGoodMod R _ ω).compl
  have hA_anti : Antitone A := by
    intro m₁ m₂ hm p hp hgood
    refine hp fun q₁ q₂ h1 h2 h12 ↦ hgood q₁ q₂ h1 h2 (h12.trans ?_)
    have hle : (1 : ℝ) / ((m₂ + 1 : ℕ) : ℝ) ≤ 1 / ((m₁ + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.succ_pos m₁))
        (by exact_mod_cast Nat.succ_le_succ hm)
    linarith only [hle]
  have hA_empty : (⋂ m, A m) = ∅ := by
    ext p; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    have huc : UniformContinuousOn (airyWienerPath p.1) (Icc (0 : ℝ) (R : ℝ)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (continuous_airyWienerPath p.1).continuousOn
    obtain ⟨δ, hδ, hball⟩ := Metric.uniformContinuousOn_iff.mp huc ω hω
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
    refine ⟨m, ?_⟩
    change ¬ ¬ IsAiryGoodMod R (1 / ((m + 1 : ℕ) : ℝ)) ω p
    rw [not_not]
    intro q₁ q₂ h1 h2 h12
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hstep_lt : 2 * (1 / ((m + 1 : ℕ) : ℝ)) < δ := by
      rw [mul_one_div, div_lt_iff₀ hm_pos]
      have h2 : 2 < δ * (m : ℝ) := by
        have := (div_lt_iff₀ hδ).mp hm; linarith only [this]
      push_cast; nlinarith only [h2, hδ]
    have hd : dist (q₁ : ℝ) (q₂ : ℝ) < δ := by
      rw [Real.dist_eq]; exact h12.trans_lt hstep_lt
    simpa [Real.dist_eq] using (hball _ h1 _ h2 hd).le
  have hlim : Tendsto (fun m : ℕ ↦ airyCouplingMeasure (A m)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (μ := airyCouplingMeasure)
      (fun m ↦ (hA_meas m).nullMeasurableSet) hA_anti ⟨0, measure_ne_top airyCouplingMeasure _⟩
    rwa [hA_empty, measure_empty] at ht
  have hlim_real : Tendsto (fun m : ℕ ↦ airyCouplingMeasure.real (A m)) atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hlim
    simpa only [Measure.real_def, Function.comp_def, ENNReal.toReal_zero] using hcomp
  rw [Metric.tendsto_atTop] at hlim_real ⊢
  intro ε hε
  obtain ⟨m, hm⟩ := hlim_real ε hε
  have hm_bd : airyCouplingMeasure.real (A m) < ε := by
    have := hm m le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
  have hmesh_ev : ∀ᶠ N in atTop, airyMesh N ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
    tendsto_airyMesh.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hmesh_ev
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {p | ¬ IsAiryGoodMod R (airyMesh N) ω p} ⊆ A m := fun p hp hgood ↦
    hp fun q₁ q₂ h1 h2 h12 ↦ hgood q₁ q₂ h1 h2 (h12.trans (by linarith only [hN₀ N hN]))
  exact (measureReal_mono hsub).trans_lt hm_bd

/-- Explicit norm boundedness of the stochastic Airy bilinear form `airyForm B hB`. -/
theorem abs_airyForm_le_const_mul_norm {B : ℝ → ℝ} {C : ℝ} (hB : IsAdmissibleNoise B C)
    (u v : AiryFormSpace) :
    |airyForm B hB u v| ≤ (2 + 6 * C) * ‖u‖ * ‖v‖ := by
  rw [airyForm_apply_eq_integral]
  have hC : 0 ≤ C := hB.nonneg
  have hpt : ∀ᵐ x ∂airyMeasure,
      |airyDeriv u x * airyDeriv v x +
        (x + 2 * airyNoiseDeriv B x) * airyEval u x * airyEval v x -
        2 * airyNoiseOsc B x * (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)| ≤
      |airyDeriv u x| * |airyDeriv v x| +
        (1 + 2 * C) * (|airyWeight u x| * |airyWeight v x|) +
        (2 * C) * (|airyDeriv u x| * |airyWeight v x| + |airyWeight u x| * |airyDeriv v x|) := by
    filter_upwards [ae_pos_airyMeasure, airyWeight_ae_eq u, airyWeight_ae_eq v]
      with x (hx : 0 < x) hwu hwv
    have h1x : 1 ≤ 1 + x := by linarith only [hx]
    have hq_le_sq : (1 + x) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (1 + x) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
    have hq_le_id : (1 + x) ^ ((1 : ℝ) / 4) ≤ 1 + x := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 : ℝ) / 4 ≤ 1)
    have hpot : |x + 2 * airyNoiseDeriv B x| ≤ (1 + 2 * C) * (1 + x) := by
      have hd := abs_airyNoiseDeriv_le hB hx.le
      calc |x + 2 * airyNoiseDeriv B x| ≤ |x| + |2 * airyNoiseDeriv B x| := abs_add_le _ _
        _ = x + 2 * |airyNoiseDeriv B x| := by
            rw [abs_of_pos hx, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        _ ≤ (1 + x) + 2 * (C * (1 + x)) := by
            have := mul_le_mul_of_nonneg_left hq_le_id hC; linarith only [hd, this]
        _ = (1 + 2 * C) * (1 + x) := by ring
    have hosc : |2 * airyNoiseOsc B x| ≤ (2 * C) * Real.sqrt (1 + x) := by
      have ho := abs_airyNoiseOsc_le hB hx.le
      rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      have := mul_le_mul_of_nonneg_left hq_le_sq hC
      linarith only [ho, this]
    have hw_prod : |airyWeight u x| * |airyWeight v x| =
        (1 + x) * (|airyEval u x| * |airyEval v x|) := by
      rw [hwu, hwv, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq : Real.sqrt (1 + x) * Real.sqrt (1 + x) = 1 + x :=
        Real.mul_self_sqrt (by linarith only [hx])
      calc Real.sqrt (1 + x) * |airyEval u x| * (Real.sqrt (1 + x) * |airyEval v x|)
          = (Real.sqrt (1 + x) * Real.sqrt (1 + x)) * (|airyEval u x| * |airyEval v x|) := by ring
        _ = (1 + x) * (|airyEval u x| * |airyEval v x|) := by rw [hsq]
    have htri1 : |airyDeriv u x * airyDeriv v x +
          (x + 2 * airyNoiseDeriv B x) * airyEval u x * airyEval v x -
          2 * airyNoiseOsc B x * (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)| ≤
        |airyDeriv u x * airyDeriv v x| +
          |(x + 2 * airyNoiseDeriv B x) * airyEval u x * airyEval v x| +
          |2 * airyNoiseOsc B x *
            (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have ht1 : |airyDeriv u x * airyDeriv v x| = |airyDeriv u x| * |airyDeriv v x| := abs_mul _ _
    have ht2 : |(x + 2 * airyNoiseDeriv B x) * airyEval u x * airyEval v x| ≤
        (1 + 2 * C) * (|airyWeight u x| * |airyWeight v x|) := by
      rw [abs_mul, abs_mul, hw_prod]
      calc |x + 2 * airyNoiseDeriv B x| * |airyEval u x| * |airyEval v x|
          = |x + 2 * airyNoiseDeriv B x| * (|airyEval u x| * |airyEval v x|) := by ring
        _ ≤ ((1 + 2 * C) * (1 + x)) * (|airyEval u x| * |airyEval v x|) :=
            mul_le_mul_of_nonneg_right hpot (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = (1 + 2 * C) * ((1 + x) * (|airyEval u x| * |airyEval v x|)) := by ring
    have ht3 : |2 * airyNoiseOsc B x *
          (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)| ≤
        (2 * C) * (|airyDeriv u x| * |airyWeight v x| + |airyWeight u x| * |airyDeriv v x|) := by
      rw [abs_mul (2 * airyNoiseOsc B x), hwu, hwv, abs_mul (Real.sqrt (1 + x)),
        abs_mul (Real.sqrt (1 + x)), abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsum := abs_add_le (airyDeriv u x * airyEval v x) (airyEval u x * airyDeriv v x)
      rw [abs_mul, abs_mul] at hsum
      calc |2 * airyNoiseOsc B x| * |airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x|
          ≤ ((2 * C) * Real.sqrt (1 + x)) *
              (|airyDeriv u x| * |airyEval v x| + |airyEval u x| * |airyDeriv v x|) :=
            mul_le_mul hosc hsum (abs_nonneg _) (by positivity)
        _ = (2 * C) * (|airyDeriv u x| * (Real.sqrt (1 + x) * |airyEval v x|) +
              Real.sqrt (1 + x) * |airyEval u x| * |airyDeriv v x|) := by ring
    linarith only [htri1, ht1, ht2, ht3]
  have hint_prod (f g : AiryL2) : Integrable (fun x ↦ |f x| * |g x|) airyMeasure :=
    ((Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm).congr
      (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  have hcs (f g : AiryL2) : ∫ x, |f x| * |g x| ∂airyMeasure ≤ ‖f‖ * ‖g‖ := by
    have hf := (Lp.memLp f).norm
    have hg := (Lp.memLp g).norm
    have h2 := abs_real_inner_le_norm (hf.toLp _) (hg.toLp _)
    have heq_int : ∫ x, |f x| * |g x| ∂airyMeasure = ⟪hf.toLp _, hg.toLp _⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
      rw [hx, hy, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    have hnf : ‖hf.toLp _‖ = ‖f‖ := by
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (f := (f : ℝ → ℝ))]
      exact (Lp.memLp f).aestronglyMeasurable
    have hng : ‖hg.toLp _‖ = ‖g‖ := by
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (f := (g : ℝ → ℝ))]
      exact (Lp.memLp g).aestronglyMeasurable
    rw [heq_int]
    exact (le_abs_self _).trans (h2.trans_eq (by rw [hnf, hng]))
  have hi1 : Integrable (fun x ↦ |airyDeriv u x| * |airyDeriv v x|) airyMeasure := hint_prod _ _
  have hi2 : Integrable (fun x ↦ (1 + 2 * C) * (|airyWeight u x| * |airyWeight v x|)) airyMeasure :=
    (hint_prod _ _).const_mul _
  have hi12 : Integrable (fun x ↦ |airyDeriv u x| * |airyDeriv v x| +
      (1 + 2 * C) * (|airyWeight u x| * |airyWeight v x|)) airyMeasure := hi1.add hi2
  have hi3 : Integrable (fun x ↦ |airyDeriv u x| * |airyWeight v x|) airyMeasure := hint_prod _ _
  have hi4 : Integrable (fun x ↦ |airyWeight u x| * |airyDeriv v x|) airyMeasure := hint_prod _ _
  have hi34 : Integrable (fun x ↦ (2 * C) *
      (|airyDeriv u x| * |airyWeight v x| + |airyWeight u x| * |airyDeriv v x|)) airyMeasure :=
    (hi3.add hi4).const_mul _
  have hdom : Integrable (fun x ↦ |airyDeriv u x| * |airyDeriv v x| +
      (1 + 2 * C) * (|airyWeight u x| * |airyWeight v x|) +
      (2 * C) * (|airyDeriv u x| * |airyWeight v x| + |airyWeight u x| * |airyDeriv v x|))
      airyMeasure := hi12.add hi34
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_ae (integrable_airyForm_integrand B hB u v).abs hdom hpt).trans ?_)
  have hsplit : ∫ x, (|airyDeriv u x| * |airyDeriv v x| +
        (1 + 2 * C) * (|airyWeight u x| * |airyWeight v x|) +
        (2 * C) * (|airyDeriv u x| * |airyWeight v x| + |airyWeight u x| * |airyDeriv v x|))
        ∂airyMeasure =
      (∫ x, |airyDeriv u x| * |airyDeriv v x| ∂airyMeasure) +
      (1 + 2 * C) * (∫ x, |airyWeight u x| * |airyWeight v x| ∂airyMeasure) +
      (2 * C) * ((∫ x, |airyDeriv u x| * |airyWeight v x| ∂airyMeasure) +
        (∫ x, |airyWeight u x| * |airyDeriv v x| ∂airyMeasure)) := by
    rw [integral_add hi12 hi34, integral_add hi1 hi2, integral_const_mul,
      integral_const_mul, integral_add hi3 hi4]
  rw [hsplit]
  have h1 := (hcs (airyDeriv u) (airyDeriv v)).trans
    (mul_le_mul (norm_airyDeriv_le u) (norm_airyDeriv_le v) (norm_nonneg _) (norm_nonneg _))
  have h2 := (hcs (airyWeight u) (airyWeight v)).trans
    (mul_le_mul (norm_airyWeight_le u) (norm_airyWeight_le v) (norm_nonneg _) (norm_nonneg _))
  have h3 := (hcs (airyDeriv u) (airyWeight v)).trans
    (mul_le_mul (norm_airyDeriv_le u) (norm_airyWeight_le v) (norm_nonneg _) (norm_nonneg _))
  have h4 := (hcs (airyWeight u) (airyDeriv v)).trans
    (mul_le_mul (norm_airyWeight_le u) (norm_airyDeriv_le v) (norm_nonneg _) (norm_nonneg _))
  nlinarith only [h1, h2, h3, h4, hC]

/-- Quadratic-form difference bound for `airyForm B hB`. -/
theorem abs_airyForm_quad_sub_le {B : ℝ → ℝ} {C : ℝ} (hB : IsAdmissibleNoise B C)
    (u v : AiryFormSpace) :
    |airyForm B hB u u - airyForm B hB v v| ≤
      (2 + 6 * C) * ‖u - v‖ * (‖u‖ + ‖v‖) := by
  have heq : airyForm B hB u u - airyForm B hB v v = airyForm B hB (u - v) (u + v) := by
    rw [map_sub, sub_apply, map_add, map_add, airyForm_symm B hB v u]; ring
  rw [heq]
  exact (abs_airyForm_le_const_mul_norm hB (u - v) (u + v)).trans
    (mul_le_mul_of_nonneg_left (norm_add_le u v) (by have := hB.nonneg; positivity))

/-- Normalize any nonzero coordinate tuple `a : Fin n → ℝ` onto the Euclidean unit sphere. -/
theorem exists_unit_norm_scale {n : ℕ} {a : Fin n → ℝ} (ha : a ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ ∑ i, (s⁻¹ * a i) ^ 2 = 1 := by
  have hpos : 0 < ∑ i, (a i) ^ 2 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by by_contra h; push Not at h; exact ha (funext h)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  refine ⟨Real.sqrt (∑ i, (a i) ^ 2), Real.sqrt_pos.mpr hpos, ?_⟩
  simp_rw [mul_pow, ← Finset.mul_sum, inv_pow, Real.sq_sqrt hpos.le]
  exact inv_mul_cancel₀ hpos.ne'

/-! ### Section 3: Eigenvalue Lower Bound in Probability -/

/-- Deterministic lower bound: on `IsAdmissibleNoise B m`, `IsAiryGoodEvent N c p`, and
`IsAiryGoodMod (L + 2) (airyMesh N) ω p`, if `coupledAiryEigenvalue N p r ≤ m` and the
error terms are sufficiently small, then `airyEigenvalue B hB r ≤ coupledAiryEigenvalue N p r + ε`.
-/
private lemma airyEigenvalue_le_coupled_add_of_good {N L m r : ℕ} (hN : 64 ≤ N) (hL : 1 ≤ L)
    (hr : r < N) (hLcut : L + 1 ≤ coupledCutoffBlocks N) {c ω ε : ℝ} (hc0 : 0 ≤ c)
    (hc64 : c ≤ 1 / 64) (hω : 0 ≤ ω) {p : AiryCouplingSpace}
    (hB : IsAdmissibleNoise (airyWienerPath p.1) (m : ℝ))
    (hgood : IsAiryGoodEvent N c p)
    (hmod : IsAiryGoodMod (L + 2) (airyMesh N) ω p)
    (hLC : 3 * airyDiscreteShift (m : ℝ) ≤ (L : ℝ))
    (hNC : 8 * airyDiscreteShift (m : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3))
    (hlam_up : coupledAiryEigenvalue N p r ≤ (m : ℝ))
    (hη1 : 4 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) / (L : ℝ) +
        (16 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) +
          (8 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) + 20) / 6) * (airyMesh N) ^ 2 ≤ 1 / 2)
    (hη_tot : 2 * (((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) *
          (4 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) / (L : ℝ) +
            (16 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) +
              (8 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) + 20) / 6) * (airyMesh N) ^ 2) +
          c * (68 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) + 8) +
          5 * airyMesh N + 20 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) / (L : ℝ) +
          2 * ω * (8 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) + 21) +
          (2 * ((L + 2 : ℕ) : ℝ) * (8 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) + 20) +
            ((L + 2 : ℕ) : ℝ) ^ 2) * (airyMesh N) ^ 2) ≤ ε) :
    airyEigenvalue (airyWienerPath p.1) hB r ≤ coupledAiryEigenvalue N p r + ε := by
  have hN1 : 1 ≤ N := by omega
  have hN8 : 8 ≤ N := by omega
  have hh := airyMesh_pos hN1
  set B := airyWienerPath p.1
  set S := airyDiscreteShift (m : ℝ)
  set A := (m : ℝ) + S + 2
  set E₀ := 4 * A
  set E₁ := 2 * E₀ + 20
  set R : ℝ := ((L + 2 : ℕ) : ℝ)
  set M_L : ℕ := coupledBlockStart N (L + 1)
  have hS_nn : 0 ≤ S := airyDiscreteShift_nonneg _
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hM_cut : M_L ≤ coupledCutoffIdx N := by
    rw [coupledCutoffIdx_def]; exact coupledBlockStart_mono N hLcut
  have hM_pred : M_L ≤ N - 1 := hM_cut.trans (coupledCutoffIdx_le_pred hN)
  have hR_ge : ((M_L + 1 : ℕ) : ℝ) * airyMesh N ≤ R := by
    have h1 := coupledBlockStart_mul_mesh_le hN1 (L + 1)
    have h2 := airyMesh_le_quarter hN
    dsimp only [R, M_L]; push_cast at h1 ⊢; linarith only [h1, h2]
  have hosc := isAiryGoodMod_imp_osc (Nat.succ_pos _) hh hmod
  obtain ⟨w, hw_norm, hw_form⟩ :=
    exists_subspace_airyTridiagForm_le hr (coupledDiag N p) (coupledSubdiag N p)
  set Λ := coupledAiryEigenvalue N p r
  -- Lower bound `-(S + 2) ≤ Λ` from Garding tightness on `w 0`.
  have hlam_lo : -(S + 2) ≤ Λ := by
    let e0 : Fin (r + 1) → ℝ := Pi.single (0 : Fin (r + 1)) 1
    have hsum1 : ∑ i : Fin (r + 1), (e0 i) ^ 2 = 1 := by
      rw [Finset.sum_eq_single (0 : Fin (r + 1))]
      · simp [e0]
      · intro i _ hi; simp [e0, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hwn := hw_norm e0
    have hwf := hw_form e0
    rw [hsum1] at hwn
    rw [hsum1, mul_one, ← coupledAiryEigenvalue_def] at hwf
    have hg := airyTridiagForm_garding_tightness hN hB (hgood.mono hc64) (∑ i, e0 i • w i)
    rw [hwn, mul_one] at hg
    have hE_nn : 0 ≤ airyDiscreteEnergy N hN1 (coupledCutoffIdx N) (∑ i, e0 i • w i) :=
      airyDiscreteEnergy_nonneg _ _ _ _
    have hT_nn : 0 ≤ ∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (∑ i, e0 i • w i) j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hN23_nn : 0 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    nlinarith only [hg, hwf, hE_nn, hT_nn, hN23_nn]
  have hlam_abs : |Λ| ≤ A := abs_le.mpr ⟨by linarith only [hlam_lo, Nat.cast_nonneg (α := ℝ) m],
    by linarith only [hlam_up, hS_nn]⟩
  -- Define cutoff + embedded test functions `φ i = airyDiscreteEmbed (imsCutoffVec (w i))`.
  let φ : Fin (r + 1) → AiryFormSpace :=
    fun i ↦ airyDiscreteEmbed N hN1 M_L (imsCutoffVec N L (w i))
  have hims_lin : ∀ a : Fin (r + 1) → ℝ,
      imsCutoffVec N L (∑ i, a i • w i) = ∑ i, a i • imsCutoffVec N L (w i) := fun a ↦ by
    ext k
    simp only [imsCutoffVec_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hφ_sum : ∀ a : Fin (r + 1) → ℝ,
      ∑ i, a i • φ i = airyDiscreteEmbed N hN1 M_L (imsCutoffVec N L (∑ i, a i • w i)) :=
    fun a ↦ by rw [hims_lin a, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
  -- Core unit-sphere estimate for `u = ∑ a_i • w_i` with `∑ a_i² = 1`.
  have hunit : ∀ a : Fin (r + 1) → ℝ, ∑ i, (a i) ^ 2 = 1 →
      (1 / 2 : ℝ) ≤ ‖airyFormInclusion (∑ i, a i • φ i)‖ ^ 2 ∧
      airyForm B hB (∑ i, a i • φ i) (∑ i, a i • φ i) ≤
        (Λ + ε) * ‖airyFormInclusion (∑ i, a i • φ i)‖ ^ 2 := by
    intro a ha1
    set u : Fin N → ℝ := ∑ i, a i • w i
    set v : Fin N → ℝ := imsCutoffVec N L u
    set ψ : AiryFormSpace := airyDiscreteEmbed N hN1 M_L v
    have hψ_eq : ∑ i, a i • φ i = ψ := hφ_sum a
    rw [hψ_eq]
    have hu_norm : ∑ j : Fin N, (u j) ^ 2 = 1 := by rw [hw_norm a, ha1]
    have hu_form : airyTridiagForm N (coupledDiag N p) (coupledSubdiag N p) u ≤ Λ := by
      have h := hw_form a
      rw [ha1, mul_one, ← coupledAiryEigenvalue_def] at h
      exact h
    -- Step 1: Garding tightness bounds `E(u)` and tail `T(u)`.
    have hg := airyTridiagForm_garding_tightness hN hB (hgood.mono hc64) u
    rw [hu_norm, mul_one] at hg
    set Eu := airyDiscreteEnergy N hN1 (coupledCutoffIdx N) u
    set Tu := ∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (u j) ^ 2
    have hEu_nn : 0 ≤ Eu := airyDiscreteEnergy_nonneg _ _ _ _
    have hTu_nn : 0 ≤ Tu := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hN23_pos : 0 < (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    have hEu_le : Eu ≤ E₀ := by nlinarith only [hg, hu_form, hlam_up, hTu_nn, hN23_pos]
    have hNTu_le : (N : ℝ) ^ ((2 : ℝ) / 3) * Tu ≤ 4 * E₀ := by
      nlinarith only [hg, hu_form, hlam_up, hEu_nn]
    have hTu_le : Tu ≤ 4 * E₀ * (airyMesh N) ^ 2 := by
      have hsq : (airyMesh N) ^ 2 * (N : ℝ) ^ ((2 : ℝ) / 3) = 1 := by
        rw [← airyMesh_inv_sq hN1, inv_pow]; field_simp [hh.ne']
      have hm := mul_le_mul_of_nonneg_left hNTu_le (sq_nonneg (airyMesh N))
      rw [← mul_assoc, hsq, one_mul] at hm
      linarith only [hm]
    -- Step 2: Coupling error bound on `u`.
    have hcoup := abs_airyTridiagForm_sub_det_wiener_le hN hc0 hgood u
    rw [hu_norm, mul_one] at hcoup
    have hdet_u : airyDetForm N hN1 u + airyWienerForm N (coupledCutoffIdx N) B u ≤
        Λ + c * (17 * E₀ + 8) + 4 * airyMesh N := by
      have h1 := (abs_le.mp hcoup).1
      nlinarith only [h1, hu_form, hEu_le, hNTu_le, hc0]
    -- Step 3: Discrete IMS localization `u ↦ v = imsCutoffVec N L u`.
    have hims := airyDetForm_add_wienerForm_ims_le hN hL hLcut hB hLC hNC u
    dsimp only at hims
    obtain ⟨hims_form, hims_mass, hims_en⟩ := hims
    rw [hu_norm] at hims_mass
    rw [hu_norm, mul_one] at hims_en
    have hv_zero : ∀ j : Fin N, M_L ≤ j.val → v j = 0 :=
      fun j hj ↦ imsCutoffVec_eq_zero_of_ge hN8 L u hj
    have hv_norm_le : ∑ j : Fin N, (v j) ^ 2 ≤ 1 := by
      rw [← hu_norm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [v]; rw [imsCutoffVec_def, imsCos_def, mul_pow]
      have hcos : (Real.cos (imsPhase N L j.val)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith only [Real.abs_cos_le_one (imsPhase N L j.val),
          abs_nonneg (Real.cos (imsPhase N L j.val))]
      nlinarith only [hcos, sq_nonneg (u j)]
    have hEv_le : airyDiscreteEnergy N hN1 (coupledCutoffIdx N) v ≤ E₁ := by
      nlinarith only [hims_en, hEu_le]
    -- Step 4: Discrete-to-continuum embedding `v ↦ ψ`.
    have hderiv_le : ‖airyDeriv ψ‖ ^ 2 ≤ airyDiscreteEnergy N hN1 (coupledCutoffIdx N) v := by
      rw [norm_airyDeriv_airyDiscreteEmbed_sq hN1 hM_pred hv_zero, airyDiscreteEnergy_def, mul_add]
      have hsub_sum : ∑ i : Fin (N - 1) with i.val < M_L,
            (v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 ≤
          ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
            (v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans_le hM_cut⟩)
          (fun _ _ _ ↦ sq_nonneg _)
      have hpot_nn : 0 ≤ ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
          (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
            ((v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hmul := mul_le_mul_of_nonneg_left hsub_sum (sq_nonneg (airyMesh N)⁻¹)
      linarith only [hmul, hpot_nn]
    have hJ_sq := norm_airyFormInclusion_airyDiscreteEmbed_sq hN1 hM_pred hv_zero
    have hJ_le1 : ‖airyFormInclusion ψ‖ ^ 2 ≤ 1 := by
      nlinarith only [hJ_sq, hv_norm_le, sq_nonneg (airyMesh N), sq_nonneg ‖airyDeriv ψ‖]
    have h1_sub_J : 1 - ‖airyFormInclusion ψ‖ ^ 2 ≤
        E₀ / (L : ℝ) + (4 * E₀ + E₁ / 6) * (airyMesh N) ^ 2 := by
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      have h1 : (1 / (L : ℝ)) * Eu ≤ E₀ / (L : ℝ) := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hEu_le hLpos.le
      have h2 : (airyMesh N) ^ 2 / 6 * ‖airyDeriv ψ‖ ^ 2 ≤ E₁ / 6 * (airyMesh N) ^ 2 := by
        nlinarith only [hderiv_le, hEv_le, sq_nonneg (airyMesh N)]
      linarith only [hJ_sq, hims_mass, h1, hTu_le, h2]
    have hJ_ge_half : (1 / 2 : ℝ) ≤ ‖airyFormInclusion ψ‖ ^ 2 := by
      dsimp only [E₀, E₁, A] at h1_sub_J; linarith only [h1_sub_J, hη1]
    have hemb := abs_airyForm_discreteEmbed_sub_det_wiener_le hN hM_cut hB hR_ge hω hosc hv_zero
    have hQ_le : airyForm B hB ψ ψ ≤ Λ +
        c * (17 * E₀ + 8) + 5 * airyMesh N + 5 * E₀ / (L : ℝ) +
        2 * ω * (E₁ + 1) + (2 * R * E₁ + R ^ 2) * (airyMesh N) ^ 2 := by
      have h1 := (abs_le.mp hemb).2
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      have h5 : (5 / (L : ℝ)) * Eu ≤ 5 * E₀ / (L : ℝ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith only [hEu_le]) hLpos.le
      have hEv_nn : 0 ≤ airyDiscreteEnergy N hN1 (coupledCutoffIdx N) v :=
        airyDiscreteEnergy_nonneg _ _ _ _
      have hv_nn : 0 ≤ ∑ j : Fin N, (v j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hR_nn : 0 ≤ R := by positivity
      have hcoef1 : 0 ≤ 2 * ω + 2 * R * (airyMesh N) ^ 2 := by positivity
      have hcoef2 : 0 ≤ 2 * ω + airyMesh N + R ^ 2 * (airyMesh N) ^ 2 := by positivity
      have hm1 := mul_le_mul_of_nonneg_left hEv_le hcoef1
      have hm2 := mul_le_mul_of_nonneg_left hv_norm_le hcoef2
      linarith only [h1, hims_form, hdet_u, h5, hm1, hm2]
    -- Convert `Λ` to `Λ * ‖J ψ‖² + |Λ| * (1 - ‖J ψ‖²)` and divide error by `‖J ψ‖² ≥ 1/2`.
    have hlam_diff : Λ - Λ * ‖airyFormInclusion ψ‖ ^ 2 ≤ A * (1 - ‖airyFormInclusion ψ‖ ^ 2) := by
      have h0 : 0 ≤ 1 - ‖airyFormInclusion ψ‖ ^ 2 := by linarith only [hJ_le1]
      have habs : Λ * (1 - ‖airyFormInclusion ψ‖ ^ 2) ≤ A * (1 - ‖airyFormInclusion ψ‖ ^ 2) :=
        mul_le_mul_of_nonneg_right ((le_abs_self Λ).trans hlam_abs) h0
      linarith only [habs]
    have hQ_sub : airyForm B hB ψ ψ - Λ * ‖airyFormInclusion ψ‖ ^ 2 ≤ ε / 2 := by
      have hA_mul := mul_le_mul_of_nonneg_left h1_sub_J hA_pos.le
      have hring : A * (E₀ / (L : ℝ) + (4 * E₀ + E₁ / 6) * (airyMesh N) ^ 2) +
            (c * (17 * E₀ + 8) + 5 * airyMesh N + 5 * E₀ / (L : ℝ) +
              2 * ω * (E₁ + 1) + (2 * R * E₁ + R ^ 2) * (airyMesh N) ^ 2) =
          (((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) *
            (4 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) / (L : ℝ) +
              (16 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) +
                (8 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) + 20) / 6) * (airyMesh N) ^ 2) +
            c * (68 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) + 8) +
            5 * airyMesh N + 20 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) / (L : ℝ) +
            2 * ω * (8 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) + 21) +
            (2 * ((L + 2 : ℕ) : ℝ) * (8 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) + 20) +
              ((L + 2 : ℕ) : ℝ) ^ 2) * (airyMesh N) ^ 2) := by
        dsimp only [E₀, E₁, A, R, S]; ring
      linarith only [hQ_le, hlam_diff, hA_mul, hring, hη_tot]
    refine ⟨hJ_ge_half, ?_⟩
    have hε_nn : 0 ≤ ε := by
      have hpos_rhs : 0 ≤ (((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) *
            (4 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) / (L : ℝ) +
              (16 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) +
                (8 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) + 20) / 6) * (airyMesh N) ^ 2) +
            c * (68 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) + 8) +
            5 * airyMesh N + 20 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) / (L : ℝ) +
            2 * ω * (8 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) + 21) +
            (2 * ((L + 2 : ℕ) : ℝ) * (8 * ((m : ℝ) + airyDiscreteShift (m : ℝ) + 2) + 20) +
              ((L + 2 : ℕ) : ℝ) ^ 2) * (airyMesh N) ^ 2) := by
        have hS0 : 0 ≤ airyDiscreteShift (m : ℝ) := hS_nn
        positivity
      linarith only [hη_tot, hpos_rhs]
    nlinarith only [hQ_sub, hJ_ge_half, hε_nn]
  -- Deduce linear independence of `φ` and homogeneous Rayleigh bound on `span φ`.
  have hli : LinearIndependent ℝ φ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra hne
    obtain ⟨s, _, ha'⟩ := exists_unit_norm_scale (fun h ↦ hne (fun i ↦ congrFun h i))
    have h0 : ∑ i, (s⁻¹ * a i) • φ i = 0 := by
      have : ∑ i, (s⁻¹ * a i) • φ i = s⁻¹ • (∑ i, a i • φ i) := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
      rw [this, ha, smul_zero]
    have hhalf := (hunit (fun i ↦ s⁻¹ * a i) ha').1
    rw [h0, map_zero, norm_zero, zero_pow two_ne_zero] at hhalf
    linarith only [hhalf]
  refine airyEigenvalue_le_of_span B hB φ hli fun a ↦ ?_
  by_cases ha0 : a = 0
  · subst ha0; simp
  · obtain ⟨s, hs_pos, ha'⟩ := exists_unit_norm_scale ha0
    have hscale : ∑ i, a i • φ i = s • ∑ i, (s⁻¹ * a i) • φ i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
    have hbd := (hunit (fun i ↦ s⁻¹ * a i) ha').2
    rw [hscale, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow]
    nlinarith only [hbd, sq_nonneg s]

/-- The event that `airyWienerPath w` is admissible has full `stdWienerInfinitePi` measure `1`. -/
theorem stdWienerInfinitePi_admissible_eq_one :
    stdWienerInfinitePi {w | ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath w) C} = 1 := by
  have heq : {w | ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath w) C} =
      ⋃ m : ℕ, {w | IsAdmissibleNoise (airyWienerPath w) (m : ℝ)} := by
    ext w; simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨C, hC⟩
      obtain ⟨m, hm⟩ := exists_nat_ge C
      exact ⟨m, ⟨hC.continuousOn, Nat.cast_nonneg m, fun x hx y hy ↦ (hC.osc_le x hx y hy).trans
        (mul_le_mul_of_nonneg_right hm (by positivity))⟩⟩
    · rintro ⟨m, hm⟩; exact ⟨m, hm⟩
  have hmeas : MeasurableSet {w | ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath w) C} := by
    rw [heq]; exact MeasurableSet.iUnion measurableSet_isAdmissibleNoise_nat
  have hcompl : stdWienerInfinitePi {w | ¬ ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath w) C} = 0 :=
    ae_iff.mp ae_admissible_airyWienerPath
  have hadd := measure_add_measure_compl hmeas (μ := stdWienerInfinitePi)
  rw [measure_univ] at hadd
  change stdWienerInfinitePi {w | ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath w) C} +
    stdWienerInfinitePi {w | ¬ ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath w) C} = 1 at hadd
  rw [hcompl, add_zero] at hadd
  exact hadd

/-- **Lower bound in probability**: for every `r : ℕ` and `ε > 0`,
`P(coupledAiryEigenvalue N p r < airyPathEigenvalue (airyWienerPath p.1) r - ε) → 0`. -/
theorem tendsto_prob_coupledAiryEigenvalue_lt_sub (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ airyCouplingMeasure.real
      {p | coupledAiryEigenvalue N p r < airyPathEigenvalue (airyWienerPath p.1) r - ε})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- Choose `m : ℕ` so `P(¬ (IsAdmissibleNoise B m ∧ airyPathEigenvalue B r ≤ m)) < δ / 3`.
  let G : ℕ → Set AiryCouplingSpace := fun m ↦
    {p | IsAdmissibleNoise (airyWienerPath p.1) (m : ℝ) ∧
      airyPathEigenvalue (airyWienerPath p.1) r ≤ (m : ℝ)}
  have hG_meas : ∀ m, MeasurableSet (G m) := fun m ↦
    ((measurableSet_isAdmissibleNoise_nat m).preimage measurable_fst).inter
      (measurableSet_le ((measurable_airyPathEigenvalue r).comp measurable_fst) measurable_const)
  have hG_mono : Monotone G := fun m₁ m₂ hm p ⟨h1, h2⟩ ↦
    ⟨⟨h1.continuousOn, Nat.cast_nonneg m₂, fun x hx y hy ↦ (h1.osc_le x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity))⟩,
      h2.trans (by exact_mod_cast hm)⟩
  have hG_union : (⋃ m, G m) = {p : AiryCouplingSpace |
      ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath p.1) C} := by
    ext p; simp only [mem_iUnion, mem_ofPred_eq, G]
    constructor
    · rintro ⟨m, hm, _⟩; exact ⟨m, hm⟩
    · rintro ⟨C, hC⟩
      obtain ⟨m, hm⟩ := exists_nat_ge (max C (airyPathEigenvalue (airyWienerPath p.1) r))
      exact ⟨m, ⟨hC.continuousOn, Nat.cast_nonneg m, fun x hx y hy ↦ (hC.osc_le x hx y hy).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hm) (by positivity))⟩,
        (le_max_right _ _).trans hm⟩
  have hG_full : airyCouplingMeasure (⋃ m, G m) = 1 := by
    rw [hG_union]
    have hprod : {p : AiryCouplingSpace | ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath p.1) C} =
        {w | ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath w) C} ×ˢ Set.univ := by
      ext ⟨w, x⟩; simp
    rw [hprod, airyCouplingMeasure_def, Measure.prod_prod, measure_univ, mul_one]
    exact stdWienerInfinitePi_admissible_eq_one
  have hG_lim : Tendsto (fun m ↦ airyCouplingMeasure.real (G m)) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := airyCouplingMeasure) hG_mono
    rw [hG_full] at ht
    have hcomp := (ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp ht
    simpa only [Measure.real_def, Function.comp_def, ENNReal.toReal_one] using hcomp
  obtain ⟨m, hm_prob⟩ : ∃ m : ℕ, 1 - δ / 3 < airyCouplingMeasure.real (G m) := by
    obtain ⟨m, hm⟩ := eventually_atTop.mp
      (hG_lim.eventually (Ioi_mem_nhds (by linarith : 1 - δ / 3 < 1)))
    exact ⟨m, hm m le_rfl⟩
  -- Choose deterministic `L, c, ω` from `(m, ε)`.
  set S := airyDiscreteShift (m : ℝ)
  set A := (m : ℝ) + S + 2
  have hS_nn : 0 ≤ S := airyDiscreteShift_nonneg _
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  obtain ⟨L0, hL0⟩ := exists_nat_gt (max (max (3 * S) (16 * A))
    (8 * (A * (4 * A) + 20 * A) / ε))
  let L : ℕ := L0 + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  have hL_gt : max (max (3 * S) (16 * A)) (8 * (A * (4 * A) + 20 * A) / ε) < (L : ℝ) :=
    hL0.trans (by dsimp only [L]; push_cast; linarith)
  have hLC : 3 * S ≤ (L : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_gt.le
  have h4AL : 4 * A / (L : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hLpos]
    have := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_gt.le
    linarith only [this]
  have hL_err : 2 * (A * (4 * A / (L : ℝ)) + 20 * A / (L : ℝ)) ≤ ε / 4 := by
    have hgt := (le_max_right _ _).trans_lt hL_gt
    rw [div_lt_iff₀ hε] at hgt
    have hrew : 2 * (A * (4 * A / (L : ℝ)) + 20 * A / (L : ℝ)) =
        2 * (A * (4 * A) + 20 * A) / (L : ℝ) := by ring
    rw [hrew, div_le_iff₀ hLpos]
    linarith only [hgt]
  let c : ℝ := min (1 / 64) (ε / (8 * (68 * A + 8)))
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc64 : c ≤ 1 / 64 := min_le_left _ _
  have hc_err : 2 * (c * (68 * A + 8)) ≤ ε / 4 := by
    have hle := min_le_right (1 / 64 : ℝ) (ε / (8 * (68 * A + 8)))
    have hpos : 0 < 8 * (68 * A + 8) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    linarith only [hmul]
  let ω : ℝ := ε / (16 * (8 * A + 21))
  have hω_pos : 0 < ω := by positivity
  have hω_err : 2 * (2 * ω * (8 * A + 21)) ≤ ε / 4 := by
    have hpos : 0 < 8 * A + 21 := by positivity
    dsimp only [ω]; field_simp [hpos.ne']; linarith only [hε]
  -- Eventually in `N`: good event and good modulus have failure prob `< δ / 3`, and mesh small.
  have hev_good := (tendsto_prob_not_isAiryGoodEvent hc_pos).eventually
    (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 3))
  have hev_mod := (tendsto_prob_not_isAiryGoodMod (L + 2) hω_pos).eventually
    (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 3))
  set K₁ : ℝ := 16 * A + (8 * A + 20) / 6
  set K₂ : ℝ := A * K₁ + 2 * ((L + 2 : ℕ) : ℝ) * (8 * A + 20) + ((L + 2 : ℕ) : ℝ) ^ 2
  have hK1_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  have hK2_pos : 0 < K₂ := by dsimp only [K₂]; positivity
  have hmesh_small : ∀ᶠ N in atTop,
      airyMesh N ≤ min (min (1 / (4 * K₁ + 1)) (ε / (40 + 8 * K₂))) 1 :=
    tendsto_airyMesh.eventually (ge_mem_nhds (lt_min (lt_min (by positivity) (by positivity))
      zero_lt_one))
  have hN_pow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
  have hev_cut : ∀ᶠ N in atTop,
      64 ≤ N ∧ r < N ∧ L + 1 ≤ coupledCutoffBlocks N ∧
      8 * S ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
    filter_upwards [eventually_ge_atTop (max 64 (r + 1)),
      hN_pow.eventually_ge_atTop (max (3 * ((L + 2 : ℕ) : ℝ)) (8 * S))] with N hN1 hN2
    refine ⟨(le_max_left _ _).trans hN1, Nat.lt_of_succ_le ((le_max_right _ _).trans hN1), ?_,
      (le_max_right _ _).trans hN2⟩
    rw [coupledCutoffBlocks_def]
    refine Nat.le_floor ?_
    have h1 := (le_max_left _ _).trans hN2
    push_cast at h1 ⊢; linarith only [h1]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hev_good.and (hev_mod.and (hmesh_small.and hev_cut)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hpg, hpm, hhm, hN64, hrN, hLcut, hNC⟩ := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hh_nn : 0 ≤ airyMesh N := (airyMesh_pos (by omega)).le
  have hh1 : airyMesh N ≤ 1 := hhm.trans (min_le_right _ _)
  have hsq_le : (airyMesh N) ^ 2 ≤ airyMesh N := by nlinarith only [hh_nn, hh1]
  have hη1 : 4 * A / (L : ℝ) + K₁ * (airyMesh N) ^ 2 ≤ 1 / 2 := by
    have hle := (hhm.trans (min_le_left _ _)).trans (min_le_left _ _)
    have h1 : K₁ * airyMesh N ≤ 1 / 4 := by
      have hpos : 0 < 4 * K₁ + 1 := by positivity
      have hm := mul_le_mul_of_nonneg_left hle hpos.le
      rw [mul_one_div_cancel hpos.ne'] at hm
      nlinarith only [hm, hh_nn]
    nlinarith only [h4AL, h1, hsq_le, hK1_pos]
  have hη_tot : 2 * (A * (4 * A / (L : ℝ) + K₁ * (airyMesh N) ^ 2) +
      c * (68 * A + 8) + 5 * airyMesh N + 20 * A / (L : ℝ) +
      2 * ω * (8 * A + 21) +
      (2 * ((L + 2 : ℕ) : ℝ) * (8 * A + 20) + ((L + 2 : ℕ) : ℝ) ^ 2) * (airyMesh N) ^ 2) ≤ ε := by
    have hle := (hhm.trans (min_le_left _ _)).trans (min_le_right _ _)
    have hpos : 0 < 40 + 8 * K₂ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at hmul
    have hmesh_err : 2 * (A * (K₁ * (airyMesh N) ^ 2) + 5 * airyMesh N +
        (2 * ((L + 2 : ℕ) : ℝ) * (8 * A + 20) + ((L + 2 : ℕ) : ℝ) ^ 2) * (airyMesh N) ^ 2) ≤
        ε / 4 := by
      have hsq_K2 : K₂ * (airyMesh N) ^ 2 ≤ K₂ * airyMesh N :=
        mul_le_mul_of_nonneg_left hsq_le hK2_pos.le
      dsimp only [K₂] at hsq_K2 hmul
      linarith only [hsq_K2, hmul]
    linarith only [hL_err, hc_err, hω_err, hmesh_err]
  have hsub : {p | coupledAiryEigenvalue N p r < airyPathEigenvalue (airyWienerPath p.1) r - ε} ⊆
      (G m)ᶜ ∪ ({p | ¬ IsAiryGoodEvent N c p} ∪
        {p | ¬ IsAiryGoodMod (L + 2) (airyMesh N) ω p}) := by
    intro p hp
    by_contra hnot
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hnot
    obtain ⟨⟨hB, hlam_B⟩, hgood, hmod⟩ := hnot
    have hlam_up : coupledAiryEigenvalue N p r ≤ (m : ℝ) := by
      have : coupledAiryEigenvalue N p r < airyPathEigenvalue (airyWienerPath p.1) r - ε := hp
      linarith only [this, hlam_B, hε]
    have hlow := airyEigenvalue_le_coupled_add_of_good hN64 hL1 hrN hLcut hc_pos.le hc64 hω_pos.le
      hB hgood hmod hLC hNC hlam_up hη1 hη_tot
    rw [← airyPathEigenvalue_of_admissible hB r] at hlow
    have : coupledAiryEigenvalue N p r < airyPathEigenvalue (airyWienerPath p.1) r - ε := hp
    linarith only [hlow, this]
  have hGc : airyCouplingMeasure.real (G m)ᶜ < δ / 3 := by
    rw [measureReal_compl (hG_meas m), Measure.real_def, measure_univ, ENNReal.toReal_one]
    linarith only [hm_prob]
  calc airyCouplingMeasure.real
        {p | coupledAiryEigenvalue N p r < airyPathEigenvalue (airyWienerPath p.1) r - ε}
      ≤ airyCouplingMeasure.real
          ((G m)ᶜ ∪ ({p | ¬ IsAiryGoodEvent N c p} ∪
            {p | ¬ IsAiryGoodMod (L + 2) (airyMesh N) ω p})) := measureReal_mono hsub
    _ ≤ airyCouplingMeasure.real (G m)ᶜ +
          airyCouplingMeasure.real ({p | ¬ IsAiryGoodEvent N c p} ∪
            {p | ¬ IsAiryGoodMod (L + 2) (airyMesh N) ω p}) := measureReal_union_le _ _
    _ ≤ airyCouplingMeasure.real (G m)ᶜ +
          (airyCouplingMeasure.real {p | ¬ IsAiryGoodEvent N c p} +
            airyCouplingMeasure.real {p | ¬ IsAiryGoodMod (L + 2) (airyMesh N) ω p}) :=
        add_le_add le_rfl (measureReal_union_le _ _)
    _ < δ / 3 + (δ / 3 + δ / 3) := add_lt_add hGc (add_lt_add hpg hpm)
    _ = δ := by ring


end ProbabilityTheory

end
end
