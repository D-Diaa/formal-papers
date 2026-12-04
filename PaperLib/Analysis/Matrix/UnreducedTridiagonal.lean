/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HermitianSpectralCount
public import PaperLib.Analysis.Matrix.TridiagonalSpectrum

/-!
# Spectral Simplicity and Commuting Eigenvectors of Unreduced Tridiagonal Matrices

For upper Hessenberg and symmetric tridiagonal matrices with nonzero superdiagonal entries
(the *unreduced* case), this module develops eigenvector rigidity from the initial coordinate,
one-dimensionality of every eigenspace over arbitrary extension fields, strict ordering and
injectivity of eigenvalues for Hermitian and real unreduced symmetric tridiagonal matrices, and
simultaneous eigenvector inheritance for commuting operators (with real eigenvalues when the
commuting operator is Hermitian), together with `Fin 2` and `Fin 3` positive and sharpness
witnesses inside `namespace Matrix`.

## Main declarations

- **Hessenberg and tridiagonal eigenvector rigidity**:
  `Matrix.eq_zero_of_upperHessenberg_mulVec_eq_smul_of_apply_zero`,
  `Matrix.apply_zero_ne_zero_of_upperHessenberg_mulVec_eq_smul`,
  `Matrix.finrank_eigenspace_toLin'_le_one_of_upperHessenberg`,
  `Matrix.exists_smul_eq_of_upperHessenberg_mulVec_eq_smul`,
  `Matrix.symTridiag_mulVec_apply`,
  `Matrix.symTridiag_finrank_eigenspace_le_one`,
  `Matrix.symTridiag_map_finrank_eigenspace_le_one`,
  `Matrix.exists_smul_eq_of_symTridiag_mulVec_eq_smul`,
  `Matrix.exists_smul_eq_of_symTridiag_map_mulVec_eq_smul`.
- **Simple spectrum and strict eigenvalue ordering**:
  `Matrix.IsHermitian.injective_eigenvalues_of_finrank_eigenspace_le_one`,
  `Matrix.IsHermitian.strictAnti_eigenvalues₀_of_finrank_eigenspace_le_one`,
  `Matrix.IsHermitian.strictMono_eigenvaluesInc_of_finrank_eigenspace_le_one`,
  `Matrix.symTridiag_injective_eigenvalues`,
  `Matrix.symTridiag_strictAnti_eigenvalues₀`,
  `Matrix.symTridiag_strictMono_eigenvaluesInc`,
  `Matrix.symTridiag_map_injective_eigenvalues`,
  `Matrix.symTridiag_map_strictAnti_eigenvalues₀`,
  `Matrix.symTridiag_map_strictMono_eigenvaluesInc`.
- **Simultaneous eigenvectors under commutation**:
  `Module.End.apply_eq_smul_of_commute_of_rank_eigenspace_le_one`,
  `Module.End.apply_eq_smul_of_commute_of_finrank_eigenspace_le_one`,
  `Matrix.exists_smul_eq_of_commute_of_finrank_eigenspace_le_one`,
  `Matrix.IsHermitian.exists_real_smul_eq_of_commute_of_finrank_eigenspace_le_one`,
  `Matrix.exists_smul_eq_of_commute_symTridiag`,
  `Matrix.exists_real_smul_eq_of_commute_symTridiag_map`,
  `Matrix.exists_smul_eigenvectorBasis_of_commute_symTridiag`,
  `Matrix.exists_diag_of_commute_symTridiag`.
- **Witnesses**:
  `Matrix.symTridiag_fin_two_simple_and_commute_witness`,
  `Matrix.symTridiag_fin_three_simple_witness`,
  `Matrix.exists_symTridiag_zero_offDiag_repeated_eigenvalues_fin_two`,
  `Matrix.exists_commute_symTridiag_non_eigenvector_fin_two`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Upper Hessenberg Elimination and Eigenspace Dimension Bound -/

section UpperHessenberg

variable {K : Type*} [Field K] {N : ℕ}

/-- **Forward elimination for unreduced upper Hessenberg matrices**: if `T` vanishes strictly
above the first superdiagonal (`T i j = 0` for `i + 1 < j`), has nonzero superdiagonal entries
`T i (i + 1) ≠ 0`, and `T *ᵥ v = μ • v` with `v 0 = 0` (when `0 < N`), then `v = 0`. -/
theorem eq_zero_of_upperHessenberg_mulVec_eq_smul_of_apply_zero
    {T : Matrix (Fin N) (Fin N) K}
    (hband : ∀ i j : Fin N, i.1 + 1 < j.1 → T i j = 0)
    (hsuper : ∀ i : Fin (N - 1), T ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0)
    {μ : K} {v : Fin N → K} (hv : T *ᵥ v = μ • v)
    (h0 : ∀ h : 0 < N, v ⟨0, h⟩ = 0) : v = 0 := by
  have hcoord : ∀ k : ℕ, ∀ hk : k < N, v ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero => exact h0 hk
      | succ m =>
        have hmN : m < N := by omega
        have hm1 : m < N - 1 := by omega
        have hrow := congrFun hv ⟨m, hmN⟩
        rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ih m (by omega) hmN, mul_zero] at hrow
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨m + 1, hk⟩ : Fin N))] at hrow
        have hrest :
            ∑ j ∈ Finset.univ.erase (⟨m + 1, hk⟩ : Fin N), T ⟨m, hmN⟩ j * v j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjne : j.1 ≠ m + 1 := fun hval ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hval)
          rcases Nat.lt_trichotomy j.1 (m + 1) with hlt | heq | hgt
          · have hjm : v j = 0 := ih j.1 (by omega) j.isLt
            rw [hjm, mul_zero]
          · exact absurd heq hjne
          · rw [hband ⟨m, hmN⟩ j hgt, zero_mul]
        rw [hrest, add_zero] at hrow
        have hsup : T ⟨m, hmN⟩ ⟨m + 1, hk⟩ ≠ 0 := by
          simpa using hsuper ⟨m, hm1⟩
        exact (mul_eq_zero.mp hrow).resolve_left hsup
  ext i
  exact hcoord i.1 i.isLt

/-- Any nonzero eigenvector `v` of an unreduced upper Hessenberg matrix has `0 < N` and
nonzero first coordinate `v ⟨0, hN⟩ ≠ 0`. -/
theorem apply_zero_ne_zero_of_upperHessenberg_mulVec_eq_smul
    {T : Matrix (Fin N) (Fin N) K}
    (hband : ∀ i j : Fin N, i.1 + 1 < j.1 → T i j = 0)
    (hsuper : ∀ i : Fin (N - 1), T ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0)
    {μ : K} {v : Fin N → K} (hv : T *ᵥ v = μ • v) (hv0 : v ≠ 0) :
    ∃ hN : 0 < N, v ⟨0, hN⟩ ≠ 0 := by
  by_contra h
  push Not at h
  exact hv0 (eq_zero_of_upperHessenberg_mulVec_eq_smul_of_apply_zero hband hsuper hv h)

/-- Every eigenspace of an unreduced upper Hessenberg matrix has dimension at most `1`. -/
theorem finrank_eigenspace_toLin'_le_one_of_upperHessenberg
    {T : Matrix (Fin N) (Fin N) K}
    (hband : ∀ i j : Fin N, i.1 + 1 < j.1 → T i j = 0)
    (hsuper : ∀ i : Fin (N - 1), T ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0)
    (μ : K) :
    Module.finrank K (Module.End.eigenspace (Matrix.toLin' T) μ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Module.finrank_zero_of_subsingleton]
    exact zero_le_one
  · let ev0 : Module.End.eigenspace (Matrix.toLin' T) μ →ₗ[K] K :=
      { toFun := fun v ↦ v.1 ⟨0, hN⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hev0_inj : Function.Injective ev0 := by
      rw [injective_iff_map_eq_zero]
      intro v hv0
      ext1
      have hmul : T *ᵥ v.1 = μ • v.1 := by
        simpa [Matrix.toLin'_apply] using (Module.End.mem_eigenspace_iff).mp v.2
      exact eq_zero_of_upperHessenberg_mulVec_eq_smul_of_apply_zero hband hsuper hmul
        fun _ ↦ hv0
    calc Module.finrank K (Module.End.eigenspace (Matrix.toLin' T) μ)
        = Module.finrank K (LinearMap.range ev0) := (ev0.finrank_range_of_inj hev0_inj).symm
      _ ≤ Module.finrank K K := Submodule.finrank_le _
      _ = 1 := Module.finrank_self K

/-- Two eigenvectors of an unreduced upper Hessenberg matrix with the same eigenvalue are scalar
multiples when the second is nonzero. -/
theorem exists_smul_eq_of_upperHessenberg_mulVec_eq_smul
    {T : Matrix (Fin N) (Fin N) K}
    (hband : ∀ i j : Fin N, i.1 + 1 < j.1 → T i j = 0)
    (hsuper : ∀ i : Fin (N - 1), T ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0)
    {μ : K} {u v : Fin N → K} (hu : T *ᵥ u = μ • u) (hv : T *ᵥ v = μ • v) (hv0 : v ≠ 0) :
    ∃ c : K, u = c • v := by
  obtain ⟨hN, hv_zero⟩ := apply_zero_ne_zero_of_upperHessenberg_mulVec_eq_smul hband hsuper hv hv0
  let c : K := u ⟨0, hN⟩ / v ⟨0, hN⟩
  refine ⟨c, ?_⟩
  have hdiff : T *ᵥ (u - c • v) = μ • (u - c • v) := by
    rw [mulVec_sub, mulVec_smul, hu, hv, smul_sub, smul_comm c μ v]
  have hd0 : ∀ h : 0 < N, (u - c • v) ⟨0, h⟩ = 0 := fun h ↦ by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c, div_mul_cancel₀ _ hv_zero, sub_self]
  exact sub_eq_zero.mp
    (eq_zero_of_upperHessenberg_mulVec_eq_smul_of_apply_zero hband hsuper hdiff hd0)

end UpperHessenberg

/-! ### 2. Unreduced Symmetric Tridiagonal Action and Eigenspaces -/

section SymTridiagEigenspace

/-- Explicit three-term recurrence formula for applying `Matrix.symTridiag N a b` to a vector
`v`. -/
theorem symTridiag_mulVec_apply (N : ℕ) (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    (v : Fin N → ℝ) (i : Fin N) :
    (symTridiag N a b *ᵥ v) i =
      (if h0 : 0 < i.1 then b ⟨i.1 - 1, by omega⟩ * v ⟨i.1 - 1, by omega⟩ else 0) +
        a i * v i +
        (if h1 : i.1 + 1 < N then b ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ else 0) := by
  rw [mulVec, dotProduct]
  let t0 : Fin N → ℝ := fun j ↦ if j = i then a i * v i else 0
  let tpred : Fin N → ℝ := fun j ↦
    if h : j.1 + 1 = i.1 then b ⟨j.1, by omega⟩ * v j else 0
  let tsucc : Fin N → ℝ := fun j ↦
    if h : i.1 + 1 = j.1 then b ⟨i.1, by omega⟩ * v j else 0
  have hpt : ∀ j : Fin N, symTridiag N a b i j * v j = tpred j + t0 j + tsucc j := fun j ↦ by
    by_cases hij : i = j
    · subst hij
      simp [tpred, t0, tsucc, symTridiag_apply_self]
    · have hji : j ≠ i := Ne.symm hij
      by_cases h1 : j.1 + 1 = i.1
      · have h2 : ¬ (i.1 + 1 = j.1) := by omega
        have hpred := symTridiag_pred a b ⟨j.1, by omega⟩
        have hieq : (⟨j.1 + 1, by omega⟩ : Fin N) = i := Fin.ext h1
        have hjeq : (⟨j.1, j.isLt⟩ : Fin N) = j := Fin.ext rfl
        rw [hieq, hjeq] at hpred
        simp [tpred, t0, tsucc, h1, h2, hji, hpred]
      · by_cases h2 : i.1 + 1 = j.1
        · have hsucc := symTridiag_succ a b ⟨i.1, by omega⟩
          have hieq : (⟨i.1, i.isLt⟩ : Fin N) = i := Fin.ext rfl
          have hjeq : (⟨i.1 + 1, by omega⟩ : Fin N) = j := Fin.ext h2
          rw [hieq, hjeq] at hsucc
          simp [tpred, t0, tsucc, h1, h2, hji, hsucc]
        · have hz := symTridiag_eq_zero_of_dist_gt_one a b hij h2 h1
          simp [tpred, t0, tsucc, h1, h2, hji, hz]
  simp_rw [hpt, Finset.sum_add_distrib]
  have s0 : ∑ j : Fin N, t0 j = a i * v i := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [t0, hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp [t0]
  have spred : ∑ j : Fin N, tpred j =
      if h0 : 0 < i.1 then b ⟨i.1 - 1, by omega⟩ * v ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs with h0
    · rw [Finset.sum_eq_single (⟨i.1 - 1, by omega⟩ : Fin N)]
      · simp [tpred, show i.1 - 1 + 1 = i.1 by omega]
      · intro j _ hj
        have hne : j.1 + 1 ≠ i.1 := fun hval ↦ hj (Fin.ext (by dsimp; omega))
        simp [tpred, hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : j.1 + 1 ≠ i.1 := by omega
      simp [tpred, hne]
  have ssucc : ∑ j : Fin N, tsucc j =
      if h1 : i.1 + 1 < N then b ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩ else 0 := by
    split_ifs with h1
    · rw [Finset.sum_eq_single (⟨i.1 + 1, h1⟩ : Fin N)]
      · simp [tsucc]
      · intro j _ hj
        have hne : i.1 + 1 ≠ j.1 := fun hval ↦ hj (Fin.ext hval.symm)
        simp [tsucc, hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : i.1 + 1 ≠ j.1 := by have := j.isLt; omega
      simp [tsucc, hne]
  rw [spred, s0, ssucc]

private lemma symTridiag_map_upper_band {K : Type*} [Semiring K] (f : ℝ →+* K)
    {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) {i j : Fin N} (hij : i.1 + 1 < j.1) :
    ((symTridiag N a b).map f) i j = 0 := by
  have hij0 : i ≠ j := fun h ↦ by subst h; omega
  have h1 : i.1 + 1 ≠ j.1 := by omega
  have h2 : j.1 + 1 ≠ i.1 := by omega
  rw [Matrix.map_apply, symTridiag_eq_zero_of_dist_gt_one a b hij0 h1 h2, map_zero]

private lemma symTridiag_map_super_ne_zero {K : Type*} [Field K] (f : ℝ →+* K)
    {N : ℕ} (a : Fin N → ℝ) {b : Fin (N - 1) → ℝ} (hb : ∀ i : Fin (N - 1), b i ≠ 0)
    (i : Fin (N - 1)) :
    ((symTridiag N a b).map f) ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0 := by
  rw [Matrix.map_apply, symTridiag_succ]
  exact fun h ↦ hb i (f.injective (h.trans (map_zero f).symm))

/-- Every eigenspace of an unreduced real symmetric tridiagonal matrix has dimension at most `1`. -/
theorem symTridiag_finrank_eigenspace_le_one {N : ℕ} (a : Fin N → ℝ) {b : Fin (N - 1) → ℝ}
    (hb : ∀ i : Fin (N - 1), b i ≠ 0) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (symTridiag N a b)) μ) ≤ 1 :=
  finrank_eigenspace_toLin'_le_one_of_upperHessenberg
    (fun i j hij ↦ by simpa using symTridiag_map_upper_band (RingHom.id ℝ) a b hij)
    (fun i ↦ by simpa using symTridiag_map_super_ne_zero (RingHom.id ℝ) a hb i) μ

/-- Over any field algebra `K` over `ℝ` (including `ℂ`), every eigenspace of the lifted unreduced
symmetric tridiagonal matrix `(symTridiag N a b).map (algebraMap ℝ K)` has `K`-dimension `≤ 1`. -/
theorem symTridiag_map_finrank_eigenspace_le_one {K : Type*} [Field K] [Algebra ℝ K]
    {N : ℕ} (a : Fin N → ℝ) {b : Fin (N - 1) → ℝ} (hb : ∀ i : Fin (N - 1), b i ≠ 0) (μ : K) :
    Module.finrank K
      (Module.End.eigenspace (Matrix.toLin' ((symTridiag N a b).map (algebraMap ℝ K))) μ) ≤ 1 :=
  finrank_eigenspace_toLin'_le_one_of_upperHessenberg
    (fun _ _ ↦ symTridiag_map_upper_band (algebraMap ℝ K) a b)
    (symTridiag_map_super_ne_zero (algebraMap ℝ K) a hb) μ

/-- Any two eigenvectors of an unreduced `Matrix.symTridiag` sharing an eigenvalue are scalar
multiples when the second is nonzero. -/
theorem exists_smul_eq_of_symTridiag_mulVec_eq_smul {N : ℕ} {a : Fin N → ℝ} {b : Fin (N - 1) → ℝ}
    (hb : ∀ i : Fin (N - 1), b i ≠ 0) {μ : ℝ} {u v : Fin N → ℝ}
    (hu : symTridiag N a b *ᵥ u = μ • u) (hv : symTridiag N a b *ᵥ v = μ • v) (hv0 : v ≠ 0) :
    ∃ c : ℝ, u = c • v := by
  have hb' : ∀ i : Fin (N - 1), (symTridiag N a b) ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0 := by
    intro i; rw [symTridiag_succ]; exact hb i
  exact exists_smul_eq_of_upperHessenberg_mulVec_eq_smul
    (fun i j hij ↦ by
      have := symTridiag_map_upper_band (RingHom.id ℝ) a b hij
      simpa using this)
    hb' hu hv hv0

/-- Complex/`K`-lifted version of `exists_smul_eq_of_symTridiag_mulVec_eq_smul`. -/
theorem exists_smul_eq_of_symTridiag_map_mulVec_eq_smul {K : Type*} [Field K] [Algebra ℝ K]
    {N : ℕ} {a : Fin N → ℝ} {b : Fin (N - 1) → ℝ} (hb : ∀ i : Fin (N - 1), b i ≠ 0)
    {μ : K} {u v : Fin N → K}
    (hu : ((symTridiag N a b).map (algebraMap ℝ K)) *ᵥ u = μ • u)
    (hv : ((symTridiag N a b).map (algebraMap ℝ K)) *ᵥ v = μ • v) (hv0 : v ≠ 0) :
    ∃ c : K, u = c • v :=
  exists_smul_eq_of_upperHessenberg_mulVec_eq_smul
    (fun _ _ ↦ symTridiag_map_upper_band (algebraMap ℝ K) a b)
    (symTridiag_map_super_ne_zero (algebraMap ℝ K) a hb) hu hv hv0

end SymTridiagEigenspace

/-! ### 3. Simple Spectrum and Strict Eigenvalue Ordering -/

section SimpleSpectrum

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- If every eigenspace of a Hermitian matrix `A` has dimension at most `1`, then `hA.eigenvalues`
is injective (all eigenvalues are simple). -/
theorem IsHermitian.injective_eigenvalues_of_finrank_eigenspace_le_one {A : Matrix n n 𝕜}
    (hA : A.IsHermitian)
    (hdim : ∀ μ : ℝ, Module.finrank 𝕜 (Module.End.eigenspace (Matrix.toLin' A) (μ : 𝕜)) ≤ 1) :
    Function.Injective hA.eigenvalues := by
  intro i j hij
  by_contra hne
  have hi_mem : ⇑(hA.eigenvectorBasis i) ∈
      Module.End.eigenspace (Matrix.toLin' A) (hA.eigenvalues i : 𝕜) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hA.mulVec_eigenvectorBasis i,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hj_mem : ⇑(hA.eigenvectorBasis j) ∈
      Module.End.eigenspace (Matrix.toLin' A) (hA.eigenvalues i : 𝕜) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hA.mulVec_eigenvectorBasis j,
      ← hij, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  obtain ⟨u, hu⟩ := finrank_le_one_iff.mp (hdim (hA.eigenvalues i))
  obtain ⟨ci, hci⟩ := hu ⟨⇑(hA.eigenvectorBasis i), hi_mem⟩
  obtain ⟨cj, hcj⟩ := hu ⟨⇑(hA.eigenvectorBasis j), hj_mem⟩
  have hvi : ci • u.1 = ⇑(hA.eigenvectorBasis i) := congrArg Subtype.val hci
  have hvj : cj • u.1 = ⇑(hA.eigenvectorBasis j) := congrArg Subtype.val hcj
  have hci_ne : ci ≠ 0 := by
    intro h0
    have hzi : ⇑(hA.eigenvectorBasis i) = 0 := by
      simpa [h0] using hvi.symm
    exact hA.eigenvectorBasis.orthonormal.ne_zero i
      (WithLp.ofLp_injective 2 (by simpa using hzi))
  have hj_eq : (hA.eigenvectorBasis j : EuclideanSpace 𝕜 n) =
      (cj / ci) • (hA.eigenvectorBasis i : EuclideanSpace 𝕜 n) := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_smul, ← hvi, ← hvj, smul_smul, div_mul_cancel₀ _ hci_ne]
  have horth : ⟪hA.eigenvectorBasis i, hA.eigenvectorBasis j⟫_𝕜 = 0 :=
    hA.eigenvectorBasis.orthonormal.2 hne
  rw [hj_eq, inner_smul_right, inner_self_eq_norm_sq_to_K,
    hA.eigenvectorBasis.orthonormal.1 i] at horth
  simp only [one_pow, RCLike.ofReal_one, mul_one] at horth
  have hj_zero : (hA.eigenvectorBasis j : EuclideanSpace 𝕜 n) = 0 := by
    rw [hj_eq, horth, zero_smul]
  exact hA.eigenvectorBasis.orthonormal.ne_zero j hj_zero

/-- If every eigenspace of a Hermitian matrix `A` has dimension at most `1`, then its decreasing
eigenvalue list `hA.eigenvalues₀` is strictly decreasing. -/
theorem IsHermitian.strictAnti_eigenvalues₀_of_finrank_eigenspace_le_one {A : Matrix n n 𝕜}
    (hA : A.IsHermitian)
    (hdim : ∀ μ : ℝ, Module.finrank 𝕜 (Module.End.eigenspace (Matrix.toLin' A) (μ : 𝕜)) ≤ 1) :
    StrictAnti hA.eigenvalues₀ := by
  have hinj0 : Function.Injective hA.eigenvalues₀ := by
    intro i j hij
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have hij' : hA.eigenvalues (e i) = hA.eigenvalues (e j) := by
      simpa only [e, IsHermitian.eigenvalues, Equiv.symm_apply_apply] using hij
    exact e.injective (hA.injective_eigenvalues_of_finrank_eigenspace_le_one hdim hij')
  exact hA.eigenvalues₀_antitone.strictAnti_of_injective hinj0

/-- If every eigenspace of a Hermitian matrix `A` has dimension at most `1`, then its ascending
eigenvalue list `hA.eigenvaluesInc` is strictly increasing. -/
theorem IsHermitian.strictMono_eigenvaluesInc_of_finrank_eigenspace_le_one {A : Matrix n n 𝕜}
    (hA : A.IsHermitian)
    (hdim : ∀ μ : ℝ, Module.finrank 𝕜 (Module.End.eigenspace (Matrix.toLin' A) (μ : 𝕜)) ≤ 1) :
    StrictMono hA.eigenvaluesInc := fun _ _ hij ↦
  hA.strictAnti_eigenvalues₀_of_finrank_eigenspace_le_one hdim (Fin.rev_strictAnti hij)

/-- The matrix-indexed eigenvalues of an unreduced real symmetric tridiagonal matrix are
injective (pairwise distinct). -/
theorem symTridiag_injective_eigenvalues {N : ℕ} (a : Fin N → ℝ) {b : Fin (N - 1) → ℝ}
    (hb : ∀ i : Fin (N - 1), b i ≠ 0) :
    Function.Injective (isHermitian_symTridiag N a b).eigenvalues :=
  (isHermitian_symTridiag N a b).injective_eigenvalues_of_finrank_eigenspace_le_one
    (symTridiag_finrank_eigenspace_le_one a hb)

/-- The decreasing eigenvalues `eigenvalues₀` of an unreduced real symmetric tridiagonal matrix
are strictly decreasing. -/
theorem symTridiag_strictAnti_eigenvalues₀ {N : ℕ} (a : Fin N → ℝ) {b : Fin (N - 1) → ℝ}
    (hb : ∀ i : Fin (N - 1), b i ≠ 0) :
    StrictAnti (isHermitian_symTridiag N a b).eigenvalues₀ :=
  (isHermitian_symTridiag N a b).strictAnti_eigenvalues₀_of_finrank_eigenspace_le_one
    (symTridiag_finrank_eigenspace_le_one a hb)

/-- The ascending eigenvalues `eigenvaluesInc` of an unreduced real symmetric tridiagonal matrix
are strictly increasing. -/
theorem symTridiag_strictMono_eigenvaluesInc {N : ℕ} (a : Fin N → ℝ) {b : Fin (N - 1) → ℝ}
    (hb : ∀ i : Fin (N - 1), b i ≠ 0) :
    StrictMono (isHermitian_symTridiag N a b).eigenvaluesInc :=
  (isHermitian_symTridiag N a b).strictMono_eigenvaluesInc_of_finrank_eigenspace_le_one
    (symTridiag_finrank_eigenspace_le_one a hb)

/-- Casting an unreduced real symmetric tridiagonal matrix to an `RCLike` scalar field `𝕜`
preserves eigenvalue injectivity. -/
theorem symTridiag_map_injective_eigenvalues {N : ℕ} (a : Fin N → ℝ) {b : Fin (N - 1) → ℝ}
    (hb : ∀ i : Fin (N - 1), b i ≠ 0) :
    Function.Injective
      ((isHermitian_symTridiag N a b).map_algebraMap_real (𝕜 := 𝕜)).eigenvalues := by
  rw [(isHermitian_symTridiag N a b).eigenvalues_map_algebraMap_real (𝕜 := 𝕜)]
  exact symTridiag_injective_eigenvalues a hb

/-- Casting an unreduced real symmetric tridiagonal matrix to `𝕜` preserves strict antitonicity of
`eigenvalues₀`. -/
theorem symTridiag_map_strictAnti_eigenvalues₀ {N : ℕ} (a : Fin N → ℝ) {b : Fin (N - 1) → ℝ}
    (hb : ∀ i : Fin (N - 1), b i ≠ 0) :
    StrictAnti
      ((isHermitian_symTridiag N a b).map_algebraMap_real (𝕜 := 𝕜)).eigenvalues₀ := by
  rw [(isHermitian_symTridiag N a b).eigenvalues₀_map_algebraMap_real (𝕜 := 𝕜)]
  exact symTridiag_strictAnti_eigenvalues₀ a hb

/-- Casting an unreduced real symmetric tridiagonal matrix to `𝕜` preserves strict monotonicity of
`eigenvaluesInc`. -/
theorem symTridiag_map_strictMono_eigenvaluesInc {N : ℕ} (a : Fin N → ℝ) {b : Fin (N - 1) → ℝ}
    (hb : ∀ i : Fin (N - 1), b i ≠ 0) :
    StrictMono
      ((isHermitian_symTridiag N a b).map_algebraMap_real (𝕜 := 𝕜)).eigenvaluesInc := by
  intro i j hij
  simpa only [IsHermitian.eigenvaluesInc_def] using
    symTridiag_map_strictAnti_eigenvalues₀ (𝕜 := 𝕜) a hb (Fin.rev_strictAnti hij)

end SimpleSpectrum

/-! ### 4. Simultaneous Eigenvectors for Commuting Operators -/

section CommutingEndomorphism

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Simultaneous eigenvector under commutation with a one-dimensional eigenspace** (arbitrary
dimension): if `f` and `g` commute in `Module.End K V`, `v ≠ 0` satisfies `f v = μ • v`, and
`Module.rank K (Module.End.eigenspace f μ) ≤ 1`, then `g v = l • v` for some scalar `l : K`. -/
theorem _root_.Module.End.apply_eq_smul_of_commute_of_rank_eigenspace_le_one
    {f g : Module.End K V} (hcomm : Commute f g) {μ : K}
    (hrank : Module.rank K (Module.End.eigenspace f μ) ≤ 1)
    {v : V} (hv0 : v ≠ 0) (hv : f v = μ • v) :
    ∃ l : K, g v = l • v := by
  have hv_mem : v ∈ Module.End.eigenspace f μ := Module.End.mem_eigenspace_iff.mpr hv
  have hgv_mem : g v ∈ Module.End.eigenspace f μ := by
    rw [Module.End.mem_eigenspace_iff]
    calc f (g v) = (f * g) v := rfl
      _ = (g * f) v := by rw [hcomm.eq]
      _ = g (f v) := rfl
      _ = g (μ • v) := by rw [hv]
      _ = μ • g v := g.map_smul μ v
  obtain ⟨u, hu⟩ := rank_le_one_iff.mp hrank
  obtain ⟨c₁, hc₁⟩ := hu ⟨v, hv_mem⟩
  obtain ⟨c₂, hc₂⟩ := hu ⟨g v, hgv_mem⟩
  have h1 : c₁ • u.1 = v := congrArg Subtype.val hc₁
  have h2 : c₂ • u.1 = g v := congrArg Subtype.val hc₂
  have hc1_ne : c₁ ≠ 0 := fun h0 ↦ hv0 (by simpa [h0] using h1.symm)
  refine ⟨c₂ / c₁, ?_⟩
  rw [← h2, ← h1, smul_smul, div_mul_cancel₀ _ hc1_ne]

/-- **Simultaneous eigenvector under commutation with a one-dimensional eigenspace** (finite
dimension): if `V` is `K`-finite, `f` and `g` commute in `Module.End K V`, `v ≠ 0` satisfies
`f v = μ • v`, and `Module.finrank K (Module.End.eigenspace f μ) ≤ 1`, then `g v = l • v` for some
scalar `l : K`. -/
theorem _root_.Module.End.apply_eq_smul_of_commute_of_finrank_eigenspace_le_one
    [Module.Finite K V] {f g : Module.End K V} (hcomm : Commute f g) {μ : K}
    (hdim : Module.finrank K (Module.End.eigenspace f μ) ≤ 1)
    {v : V} (hv0 : v ≠ 0) (hv : f v = μ • v) :
    ∃ l : K, g v = l • v :=
  Module.End.apply_eq_smul_of_commute_of_rank_eigenspace_le_one hcomm
    (by
      rw [← Module.finrank_eq_rank]
      exact Nat.cast_le.mpr hdim)
    hv0 hv

end CommutingEndomorphism

section CommutingMatrices

/-- If matrices `J` and `S` over a field `K` commute, `v ≠ 0` is a `μ`-eigenvector of `J`, and
the `μ`-eigenspace of `Matrix.toLin' J` has dimension at most `1`, then `v` is an eigenvector of
`S`. -/
theorem exists_smul_eq_of_commute_of_finrank_eigenspace_le_one {K n : Type*} [Field K]
    [Fintype n] [DecidableEq n] {J S : Matrix n n K} (hcomm : Commute J S) {μ : K}
    (hdim : Module.finrank K (Module.End.eigenspace (Matrix.toLin' J) μ) ≤ 1)
    {v : n → K} (hv0 : v ≠ 0) (hv : J *ᵥ v = μ • v) :
    ∃ l : K, S *ᵥ v = l • v := by
  have hlin : Commute (Matrix.toLin' J) (Matrix.toLin' S) := by
    change Matrix.toLin' J ∘ₗ Matrix.toLin' S = Matrix.toLin' S ∘ₗ Matrix.toLin' J
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hcomm.eq]
  exact Module.End.apply_eq_smul_of_commute_of_finrank_eigenspace_le_one hlin hdim hv0
    (by simpa [Matrix.toLin'_apply] using hv)

/-- Any eigenvalue `l : 𝕜` of a Hermitian matrix `S : Matrix n n 𝕜` on a nonzero eigenvector
`v ≠ 0` is real (`l = (RCLike.re l : 𝕜)`). -/
theorem IsHermitian.eigenvalue_eq_re_of_mulVec_eq_smul {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {S : Matrix n n 𝕜} (hS : S.IsHermitian) {v : n → 𝕜} (hv0 : v ≠ 0) {l : 𝕜}
    (hv : S *ᵥ v = l • v) :
    l = (RCLike.re l : 𝕜) := by
  let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
  have hx0 : x ≠ 0 := fun hx ↦ hv0 (congrArg WithLp.ofLp hx)
  have hsym : ⟪WithLp.toLp 2 (S *ᵥ v), x⟫_𝕜 = ⟪x, WithLp.toLp 2 (S *ᵥ v)⟫_𝕜 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, dotProduct_comm v (star (S *ᵥ v)), star_mulVec,
      ← dotProduct_mulVec, hS.eq, dotProduct_comm (S *ᵥ v)]
  rw [show WithLp.toLp 2 (S *ᵥ v) = l • x from WithLp.ofLp_injective 2 (by simpa [x] using hv),
    inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K] at hsym
  have hn_ne : ((‖x‖ : 𝕜) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.mpr hx0)
  have hconj : (starRingEnd 𝕜) l = l := mul_right_cancel₀ hn_ne hsym
  exact RCLike.ext (by simp) (by simpa using RCLike.conj_eq_iff_im.mp hconj)

end CommutingMatrices

section CommutingHermitianAndTridiagonal

/-- Over an `RCLike` scalar field `𝕜`, if `J` commutes with a Hermitian matrix `S`, `v ≠ 0`
is a `μ`-eigenvector of `J`, and `dim (eigenspace (toLin' J) μ) ≤ 1`, then `S *ᵥ v = (l : 𝕜) • v`
for some real eigenvalue `l : ℝ`. -/
theorem IsHermitian.exists_real_smul_eq_of_commute_of_finrank_eigenspace_le_one
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {J S : Matrix n n 𝕜}
    (hcomm : Commute J S) (hS : S.IsHermitian) {μ : 𝕜}
    (hdim : Module.finrank 𝕜 (Module.End.eigenspace (Matrix.toLin' J) μ) ≤ 1)
    {v : n → 𝕜} (hv0 : v ≠ 0) (hv : J *ᵥ v = μ • v) :
    ∃ l : ℝ, S *ᵥ v = (l : 𝕜) • v := by
  obtain ⟨l, hl⟩ := exists_smul_eq_of_commute_of_finrank_eigenspace_le_one hcomm hdim hv0 hv
  refine ⟨RCLike.re l, ?_⟩
  rw [hl, ← hS.eigenvalue_eq_re_of_mulVec_eq_smul hv0 hl]

/-- Every nonzero eigenvector of an unreduced real symmetric tridiagonal matrix `symTridiag N a b`
is an eigenvector of any real matrix `S` commuting with `symTridiag N a b`. -/
theorem exists_smul_eq_of_commute_symTridiag {N : ℕ} {a : Fin N → ℝ} {b : Fin (N - 1) → ℝ}
    (hb : ∀ i : Fin (N - 1), b i ≠ 0) {S : Matrix (Fin N) (Fin N) ℝ}
    (hcomm : Commute (symTridiag N a b) S) {μ : ℝ} {v : Fin N → ℝ} (hv0 : v ≠ 0)
    (hv : symTridiag N a b *ᵥ v = μ • v) :
    ∃ l : ℝ, S *ᵥ v = l • v :=
  exists_smul_eq_of_commute_of_finrank_eigenspace_le_one hcomm
    (symTridiag_finrank_eigenspace_le_one a hb μ) hv0 hv

/-- Over an `RCLike` scalar field `𝕜`, every nonzero eigenvector of the cast unreduced tridiagonal
matrix `(symTridiag N a b).map (algebraMap ℝ 𝕜)` is an eigenvector of any Hermitian matrix `S`
commuting with it, with a real eigenvalue `l : ℝ`. -/
theorem exists_real_smul_eq_of_commute_symTridiag_map {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    {a : Fin N → ℝ} {b : Fin (N - 1) → ℝ} (hb : ∀ i : Fin (N - 1), b i ≠ 0)
    {S : Matrix (Fin N) (Fin N) 𝕜} (hS : S.IsHermitian)
    (hcomm : Commute ((symTridiag N a b).map (algebraMap ℝ 𝕜)) S)
    {μ : 𝕜} {v : Fin N → 𝕜} (hv0 : v ≠ 0)
    (hv : ((symTridiag N a b).map (algebraMap ℝ 𝕜)) *ᵥ v = μ • v) :
    ∃ l : ℝ, S *ᵥ v = (l : 𝕜) • v :=
  hS.exists_real_smul_eq_of_commute_of_finrank_eigenspace_le_one hcomm
    (symTridiag_map_finrank_eigenspace_le_one a hb μ) hv0 hv

/-- Each basis eigenvector `(isHermitian_symTridiag N a b).eigenvectorBasis k` of an unreduced
symmetric tridiagonal matrix is an eigenvector of every real matrix `S` commuting with it. -/
theorem exists_smul_eigenvectorBasis_of_commute_symTridiag {N : ℕ} {a : Fin N → ℝ}
    {b : Fin (N - 1) → ℝ} (hb : ∀ i : Fin (N - 1), b i ≠ 0) {S : Matrix (Fin N) (Fin N) ℝ}
    (hcomm : Commute (symTridiag N a b) S) (k : Fin N) :
    ∃ l : ℝ,
      S *ᵥ ⇑((isHermitian_symTridiag N a b).eigenvectorBasis k) =
        l • ⇑((isHermitian_symTridiag N a b).eigenvectorBasis k) := by
  let hJ := isHermitian_symTridiag N a b
  have hk0 : ⇑(hJ.eigenvectorBasis k) ≠ 0 := by
    intro h0
    exact hJ.eigenvectorBasis.orthonormal.ne_zero k
      (WithLp.ofLp_injective 2 (by simpa using h0))
  exact exists_smul_eq_of_commute_symTridiag hb hcomm hk0 (hJ.mulVec_eigenvectorBasis k)

/-- **Simultaneous diagonalization by the eigenbasis of an unreduced tridiagonal matrix**: if `S`
commutes with an unreduced `symTridiag N a b`, then the orthogonal matrix
`U := (isHermitian_symTridiag N a b).eigenvectorUnitary` simultaneously diagonalizes `S`, i.e.,
`Uᵀ * S * U = diagonal l` for some `l : Fin N → ℝ`. -/
theorem exists_diag_of_commute_symTridiag {N : ℕ} {a : Fin N → ℝ} {b : Fin (N - 1) → ℝ}
    (hb : ∀ i : Fin (N - 1), b i ≠ 0) {S : Matrix (Fin N) (Fin N) ℝ}
    (hcomm : Commute (symTridiag N a b) S) :
    let hJ := isHermitian_symTridiag N a b
    let U : Matrix (Fin N) (Fin N) ℝ := (hJ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
    ∃ l : Fin N → ℝ, Uᵀ * S * U = diagonal l := by
  dsimp only
  let hJ := isHermitian_symTridiag N a b
  let U : Matrix (Fin N) (Fin N) ℝ := (hJ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have heig : ∀ k : Fin N, ∃ l : ℝ,
      S *ᵥ ⇑(hJ.eigenvectorBasis k) = l • ⇑(hJ.eigenvectorBasis k) :=
    fun k ↦ exists_smul_eigenvectorBasis_of_commute_symTridiag hb hcomm k
  choose l hl using heig
  refine ⟨l, ?_⟩
  have hU_mul : S * U = U * diagonal l := by
    ext i k
    have hk := congrFun (hl k) i
    rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp_rw [U, IsHermitian.eigenvectorUnitary_apply]
    rw [hk, mul_comm]
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hJ.eigenvectorUnitary
  rw [Matrix.mul_assoc, hU_mul, ← Matrix.mul_assoc, hUtU, Matrix.one_mul]

end CommutingHermitianAndTridiagonal

/-! ### 5. Concrete Low-Dimensional Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- **Positive `Fin 2` witness**: `J₂ = symTridiag 2 ![1, 1] ![2]` is unreduced, has strictly
decreasing eigenvalues `λ_1 = -1 < 3 = λ_0`, commutes with `S₂ = symTridiag 2 ![0, 0] ![1]`, and
every nonzero eigenvector of `J₂` is an eigenvector of `S₂`. -/
theorem symTridiag_fin_two_simple_and_commute_witness :
    let a : Fin 2 → ℝ := ![1, 1]
    let b : Fin 1 → ℝ := ![2]
    let J₂ := symTridiag 2 a b
    let S₂ := symTridiag 2 ![0, 0] ![1]
    let hJ₂ := isHermitian_symTridiag 2 a b
    (∀ i : Fin 1, b i ≠ 0) ∧ StrictAnti hJ₂.eigenvalues₀ ∧
      hJ₂.eigenvalues₀ 1 < hJ₂.eigenvalues₀ 0 ∧ hJ₂.eigenvalues₀ 0 = 3 ∧
      hJ₂.eigenvalues₀ 1 = -1 ∧ Commute J₂ S₂ ∧
      (∀ (μ : ℝ) (v : Fin 2 → ℝ), v ≠ 0 → J₂ *ᵥ v = μ • v → ∃ l : ℝ, S₂ *ᵥ v = l • v) ∧
      (S₂ *ᵥ ![1, 1] = (1 : ℝ) • ![1, 1] ∧ S₂ *ᵥ ![1, -1] = (-1 : ℝ) • ![1, -1]) := by
  dsimp only
  set a : Fin 2 → ℝ := ![1, 1]
  set b : Fin 1 → ℝ := ![2]
  set J₂ := symTridiag 2 a b
  set S₂ := symTridiag 2 ![0, 0] ![1]
  have hb : ∀ i : Fin 1, b i ≠ 0 := fun i ↦ by fin_cases i; norm_num [b]
  have hanti : StrictAnti (isHermitian_symTridiag 2 a b).eigenvalues₀ :=
    symTridiag_strictAnti_eigenvalues₀ a hb
  have hw := symTridiag_fin_two_witness
  have h0 : (isHermitian_symTridiag 2 a b).eigenvalues₀ 0 = 3 := by
    have h := hw.2.1
    rw [IsHermitian.maxEigenvalue_def] at h
    exact (congrArg _ (Fin.ext rfl)).trans h
  have h1 : (isHermitian_symTridiag 2 a b).eigenvalues₀ 1 = -1 := by
    have h := hw.2.2.1
    rw [IsHermitian.minEigenvalue_def, IsHermitian.eigenvaluesInc_def] at h
    exact (congrArg _ (Fin.ext (by simp))).trans h
  have hcomm : Commute J₂ S₂ := by
    rw [Commute, SemiconjBy]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J₂, S₂, a, b, Matrix.mul_apply, Fin.sum_univ_two, symTridiag_def]
  have hsim : ∀ (μ : ℝ) (v : Fin 2 → ℝ), v ≠ 0 → J₂ *ᵥ v = μ • v → ∃ l : ℝ, S₂ *ᵥ v = l • v :=
    fun _ _ hv0 hv ↦ exists_smul_eq_of_commute_symTridiag hb hcomm hv0 hv
  have hv1 : S₂ *ᵥ ![1, 1] = (1 : ℝ) • ![1, 1] := by
    ext i; fin_cases i <;>
      simp [S₂, mulVec, dotProduct, Fin.sum_univ_two, symTridiag_def]
  have hv2 : S₂ *ᵥ ![1, -1] = (-1 : ℝ) • ![1, -1] := by
    ext i; fin_cases i <;>
      simp [S₂, mulVec, dotProduct, Fin.sum_univ_two, symTridiag_def]
  refine ⟨hb, hanti, hanti (by decide : (0 : Fin 2) < 1), h0, h1, hcomm, hsim, hv1, hv2⟩

/-- **Positive `Fin 3` witness**: `J₃ = symTridiag 3 ![0, 0, 0] ![1, 1]` is unreduced and has
strictly decreasing eigenvalues `λ₂ < λ₁ < λ₀`. -/
theorem symTridiag_fin_three_simple_witness :
    let a : Fin 3 → ℝ := ![0, 0, 0]
    let b : Fin 2 → ℝ := ![1, 1]
    let hJ₃ := isHermitian_symTridiag 3 a b
    (∀ i : Fin 2, b i ≠ 0) ∧ StrictAnti hJ₃.eigenvalues₀ ∧
      hJ₃.eigenvalues₀ 2 < hJ₃.eigenvalues₀ 1 ∧ hJ₃.eigenvalues₀ 1 < hJ₃.eigenvalues₀ 0 := by
  dsimp only
  have hb : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
  have hanti : StrictAnti (isHermitian_symTridiag 3 ![0, 0, 0] ![1, 1]).eigenvalues₀ :=
    symTridiag_strictAnti_eigenvalues₀ _ hb
  exact ⟨hb, hanti, hanti (by decide : (1 : Fin 3) < 2), hanti (by decide : (0 : Fin 3) < 1)⟩

/-- **Reducibility sharpness counterexample**: when `b 0 = 0`, `J₀ = symTridiag 2 ![1, 1] ![0] = 1`
has repeated eigenvalue `1` (`eigenvalues₀ 0 = eigenvalues₀ 1`) and eigenspace dimension `2`, so
`StrictAnti hJ₀.eigenvalues₀` fails. -/
theorem exists_symTridiag_zero_offDiag_repeated_eigenvalues_fin_two :
    ∃ (a : Fin 2 → ℝ) (b : Fin 1 → ℝ),
      let hJ₀ := isHermitian_symTridiag 2 a b
      b 0 = 0 ∧ hJ₀.eigenvalues₀ 0 = hJ₀.eigenvalues₀ 1 ∧
        ¬ StrictAnti hJ₀.eigenvalues₀ ∧
        Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (symTridiag 2 a b)) 1) = 2 := by
  have hJ_eq : symTridiag 2 ![1, 1] ![0] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [symTridiag_def]
  have heig : ∀ k : Fin (Fintype.card (Fin 2)),
      (isHermitian_symTridiag 2 ![1, 1] ![0]).eigenvalues₀ k = 1 := fun k ↦ by
    let hJ := isHermitian_symTridiag 2 ![1, 1] ![0]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    have hv := hJ.mulVec_eigenvectorBasis (e k)
    have hmul :
        symTridiag 2 ![1, 1] ![0] *ᵥ ⇑(hJ.eigenvectorBasis (e k)) =
          ⇑(hJ.eigenvectorBasis (e k)) :=
      (congrArg (· *ᵥ ⇑(hJ.eigenvectorBasis (e k))) hJ_eq).trans (one_mulVec _)
    rw [hmul] at hv
    have hvne : ⇑(hJ.eigenvectorBasis (e k)) ≠ 0 := by
      intro h0
      exact hJ.eigenvectorBasis.orthonormal.ne_zero (e k)
        (WithLp.ofLp_injective 2 (by simpa using h0))
    have heq : hJ.eigenvalues (e k) = 1 :=
      (smul_left_injective ℝ hvne (by simpa only [one_smul] using hv)).symm
    simpa only [e, IsHermitian.eigenvalues, Equiv.symm_apply_apply] using heq
  refine ⟨![1, 1], ![0], by simp, ?_, ?_, ?_⟩
  · rw [heig 0, heig 1]
  · intro hanti
    have hlt := hanti (by decide : (0 : Fin (Fintype.card (Fin 2))) < 1)
    rw [heig 0, heig 1] at hlt
    exact lt_irrefl 1 hlt
  · rw [hJ_eq, Matrix.toLin'_one,
      show Module.End.eigenspace (LinearMap.id : Module.End ℝ (Fin 2 → ℝ)) 1 = ⊤ by ext v; simp]
    simp

/-- **Non-converse sharpness witness for commutation**: `J = symTridiag 2 ![0, 0] ![1]` commutes
with `S = 1`, so every eigenvector of `J` is an eigenvector of `S`, yet `(1, 0)` is an eigenvector
of `S` that is not an eigenvector of `J`. -/
theorem exists_commute_symTridiag_non_eigenvector_fin_two :
    ∃ (J S : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      Commute J S ∧ v ≠ 0 ∧ S *ᵥ v = (1 : ℝ) • v ∧ ¬ ∃ μ : ℝ, J *ᵥ v = μ • v := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := symTridiag 2 ![0, 0] ![1]
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let v : Fin 2 → ℝ := ![1, 0]
  refine ⟨J, S, v, Commute.one_right J, fun hv ↦ by simpa [v] using congrFun hv 0,
    by simp [S], ?_⟩
  rintro ⟨μ, hμ⟩
  have h0 : (J *ᵥ v) 1 = (μ • v) 1 := congrFun hμ 1
  have hL : (J *ᵥ v) 1 = 1 := by
    simp [J, v, mulVec, dotProduct, Fin.sum_univ_two, symTridiag_def]
  have hR : (μ • v) 1 = 0 := by simp [v]
  linarith

end Witnesses

end Matrix
