module

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import PaperLib.Geometry.BoundedSymmetricDomain.RectangularMatrixBall
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Deriv.Second
/-!
# Rectangular Matrix Ball SVD Frames and Potapov–Hua Automorphisms
Singular-value minimal-tripotent decompositions, involutive Potapov–Hua Möbius automorphisms,
Kähler–Bergman metric invariance, basepoint complex Jacobian modulus, and fourth-order origin Levi
curvature for `Complex.matrixBall p q` on `EuclideanSpace ℂ (Fin p × Fin q)`.

## Main declarations
* `Complex.exists_matrixBall_svd_tripotents`: singular-value decomposition along `min p q`
  pairwise box-orthogonal unit tripotents characterizing `Complex.matrixBall p q`.
* `Complex.matrixMobius`, `Complex.matrixGenericNorm_matrixMobius`,
  `Complex.isBiholomorphicOn_matrixMobius`: involutive Potapov–Hua Möbius automorphisms of
  `Complex.matrixBall p q` built via `CFC.sqrt` defect operators.
* `Complex.leviForm_matrixPotential_matrixMobius`, `Complex.re_leviForm_matrixPotential_pos`,
  `Complex.norm_det_fderiv_matrixMobius_sq`, `Complex.re_leviForm_leviForm_matrixPotential_zero`:
  Kähler metric invariance, strict plurisubharmonicity, basepoint Jacobian modulus
  `N(A, A) ^ (-(p + q))`, and fourth-order origin Levi curvature `Re ⟪V, {U, U, V}⟫_ℂ`.
-/
public section
open Filter Function Metric Set
open scoped ComplexConjugate ComplexOrder ContDiff Matrix MatrixOrder NNReal Topology
namespace Complex
open Matrix (conjTranspose_mul conjTranspose_conjTranspose conjTranspose_sub conjTranspose_add
  conjTranspose_smul conjTranspose_one conjTranspose_sum conjTranspose_nonsing_inv
  conjTranspose_apply nonsing_inv_mul mul_nonsing_inv det_conjTranspose det_mul det_one
  det_nonsing_inv trace_mul_comm trace_add isHermitian_one isHermitian_mul_conjTranspose_self
  isHermitian_conjTranspose_mul_self sub_mulVec one_mulVec mulVec_mulVec star_mulVec
  dotProduct_mulVec toLpLin_apply)
/-! ### Part 1: Singular-Value Minimal-Tripotent Frame Decomposition -/
section SingularValueFrames
local notation "Euc" => EuclideanSpace ℂ
private def rankOne {p q : ℕ} (u : Euc (Fin p)) (v : Euc (Fin q)) : Matrix (Fin p) (Fin q) ℂ :=
  Matrix.of fun i j ↦ u.ofLp i * conj (v.ofLp j)

private lemma rankOne_conjTranspose {p q : ℕ} (u : Euc (Fin p)) (v : Euc (Fin q)) :
    (rankOne u v)ᴴ = rankOne v u := by ext j i; simp [rankOne, conjTranspose_apply, mul_comm]

private lemma rankOne_mul_conjTranspose {p q r : ℕ} (u₁ : Euc (Fin p)) (v₁ : Euc (Fin q))
    (u₂ : Euc (Fin r)) (v₂ : Euc (Fin q)) :
    rankOne u₁ v₁ * (rankOne u₂ v₂)ᴴ = inner ℂ v₁ v₂ • rankOne u₁ u₂ := by
  ext i k
  simp only [rankOne, conjTranspose_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.star_def, map_mul, conj_conj, PiLp.inner_apply, RCLike.inner_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma rankOne_triple_mul {p q : ℕ} (u₁ u₂ u₃ : Euc (Fin p)) (v₁ v₂ v₃ : Euc (Fin q)) :
    rankOne u₁ v₁ * (rankOne u₂ v₂)ᴴ * rankOne u₃ v₃ =
      (inner ℂ v₁ v₂ * inner ℂ u₂ u₃) • rankOne u₁ v₃ := by
  have hr : rankOne u₃ v₃ = (rankOne v₃ u₃)ᴴ := (rankOne_conjTranspose v₃ u₃).symm
  rw [rankOne_mul_conjTranspose, Matrix.smul_mul, hr, rankOne_mul_conjTranspose, smul_smul]

private lemma toEuclideanLin_rankOne {p q : ℕ} (u : Euc (Fin p)) (v x : Euc (Fin q)) :
    (rankOne u v).toEuclideanLin x = inner ℂ v x • u := by
  ext i
  simp only [toLpLin_apply, Matrix.mulVec, dotProduct, rankOne, Matrix.of_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_toMatrix_symm_rankOne {p q : ℕ} (u : Euc (Fin p)) (v : Euc (Fin q)) :
    ‖(toMatrix p q).symm (rankOne u v)‖ = ‖u‖ * ‖v‖ := by
  have htr : ((rankOne u v)ᴴ * rankOne u v).trace = ((‖u‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [rankOne_conjTranspose, ← rankOne_conjTranspose v u, rankOne_mul_conjTranspose,
      Matrix.trace_smul, smul_eq_mul]
    have htrv : (rankOne v v).trace = inner ℂ v v := by
      rw [PiLp.inner_apply, Matrix.trace]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.diag_apply, rankOne, Matrix.of_apply, RCLike.inner_apply]
    rw [htrv, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h := trace_conjTranspose_mul_toMatrix_self p q ((toMatrix p q).symm (rankOne u v))
  rw [toMatrix_toMatrix_symm, htr] at h
  have hsq : ‖(toMatrix p q).symm (rankOne u v)‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    linear_combination -(ofReal_injective h)
  nlinarith [norm_nonneg ((toMatrix p q).symm (rankOne u v)), mul_nonneg (norm_nonneg u)
    (norm_nonneg v)]

private lemma toEuclideanLin_sum_smul {r s m : ℕ} (c : Fin m → ℂ)
    (A : Fin m → Matrix (Fin r) (Fin s) ℂ) (x : Euc (Fin s)) :
    (∑ i, c i • A i).toEuclideanLin x = ∑ i, c i • (A i).toEuclideanLin x := by
  ext a; rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_svd_of_le {p q : ℕ} (hpq : p ≤ q) (M : Matrix (Fin p) (Fin q) ℂ) :
    ∃ (u : Fin p → Euc (Fin p)) (v : Fin p → Euc (Fin q)) (s : Fin p → ℝ),
      Orthonormal ℂ u ∧ Orthonormal ℂ v ∧ (∀ i, 0 ≤ s i) ∧
      M = ∑ i, (s i : ℂ) • rankOne (u i) (v i) ∧
      ((1 - M * Mᴴ).PosDef ↔ ∀ i, s i < 1) := by
  classical
  let H : Matrix (Fin p) (Fin p) ℂ := M * Mᴴ
  have hH : H.IsHermitian := isHermitian_mul_conjTranspose_self M
  let u := hH.eigenvectorBasis
  let w (i : Fin p) : Euc (Fin q) := Mᴴ.toEuclideanLin (u i)
  let s (i : Fin p) : ℝ := ‖w i‖
  have hw_orth {i j : Fin p} (hij : i ≠ j) : inner ℂ (w i) (w j) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hmul : (Mᴴ *ᵥ (u j).ofLp) ⬝ᵥ star (Mᴴ *ᵥ (u i).ofLp) =
        star (u i).ofLp ⬝ᵥ (H *ᵥ (u j).ofLp) := by
      rw [dotProduct_comm, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec,
        Matrix.vecMul_vecMul, ← dotProduct_mulVec]
    change (Mᴴ *ᵥ (u j).ofLp) ⬝ᵥ star (Mᴴ *ᵥ (u i).ofLp) = 0
    rw [hmul, hH.mulVec_eigenvectorBasis j, dotProduct_smul, dotProduct_comm,
      ← EuclideanSpace.inner_eq_star_dotProduct, u.orthonormal.2 hij, smul_zero]
  let emb : Fin p ↪ Fin q := Fin.castLEEmb hpq
  let S : Set (Fin q) := {k | ∃ i : Fin p, emb i = k ∧ w i ≠ 0}
  let v₀ (k : Fin q) : Euc (Fin q) :=
    if hk : ∃ i : Fin p, emb i = k then ((‖w hk.choose‖⁻¹ : ℝ) : ℂ) • w hk.choose else 0
  have hv₀_emb (i : Fin p) : v₀ (emb i) = ((‖w i‖⁻¹ : ℝ) : ℂ) • w i := by
    have hex : ∃ j : Fin p, emb j = emb i := ⟨i, rfl⟩
    have hch : hex.choose = i := emb.injective hex.choose_spec
    simp only [v₀, hex, ↓reduceDIte, hch]
  have hv₀_orth : Orthonormal ℂ (S.domRestrict v₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨k₁, i₁, rfl, hw₁⟩ ⟨k₂, i₂, rfl, hw₂⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq, emb.injective.eq_iff, hv₀_emb]
    by_cases h12 : i₁ = i₂
    · subst h12; simp only [↓reduceIte]
      have hn : 0 < ‖w i₁‖ := norm_pos_iff.mpr hw₁
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp only [conj_ofReal, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow, ← ofReal_mul]
      exact congrArg Complex.ofReal (by field_simp [hn.ne'])
    · simp only [h12, ↓reduceIte, inner_smul_left, inner_smul_right, hw_orth h12, mul_zero]
  obtain ⟨b, hb⟩ := hv₀_orth.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin q))
  let v (i : Fin p) : Euc (Fin q) := b (emb i)
  have hv_on : Orthonormal ℂ v := b.orthonormal.comp emb emb.injective
  have hw_eq (i : Fin p) : w i = (s i : ℂ) • v i := by
    by_cases hwi : w i = 0
    · simp [s, hwi]
    · have hmem : emb i ∈ S := ⟨i, rfl, hwi⟩
      have hn : 0 < ‖w i‖ := norm_pos_iff.mpr hwi
      rw [show v i = v₀ (emb i) from hb (emb i) hmem, hv₀_emb, smul_smul, ← ofReal_mul,
        mul_inv_cancel₀ hn.ne', ofReal_one, one_smul]
  have hM_eq : M = ∑ i, (s i : ℂ) • rankOne (u i) (v i) := by
    let R : Matrix (Fin p) (Fin q) ℂ := ∑ i, (s i : ℂ) • rankOne (u i) (v i)
    have hlin : Mᴴ.toEuclideanLin = Rᴴ.toEuclideanLin :=
      u.toBasis.ext fun k ↦ by
        have hRH : Rᴴ = ∑ i, (s i : ℂ) • rankOne (v i) (u i) := by
          simp [R, conjTranspose_sum, conjTranspose_smul, rankOne_conjTranspose]
        rw [OrthonormalBasis.coe_toBasis, hRH, toEuclideanLin_sum_smul]
        simp only [toEuclideanLin_rankOne]
        rw [Finset.sum_eq_single k]
        · rw [inner_self_eq_norm_sq_to_K, u.orthonormal.1 k]; simpa using hw_eq k
        · intro i _ hik; rw [u.orthonormal.2 hik, zero_smul, smul_zero]
        · simp
    have hMH : Mᴴ = Rᴴ := by
      ext j i
      simpa [toLpLin_apply, Matrix.mulVec, dotProduct] using
        congrArg (fun x : Euc (Fin q) ↦ x.ofLp j)
          (LinearMap.congr_fun hlin (EuclideanSpace.single i 1))
    rw [← conjTranspose_conjTranspose M, hMH, conjTranspose_conjTranspose]
  refine ⟨u, v, s, u.orthonormal, hv_on, fun _ ↦ norm_nonneg _, hM_eq, ?_⟩
  rw [← toMatrix_toMatrix_symm p q M, ← mem_matrixBall_iff,
    mem_matrixBall_iff_norm_toEuclideanLin_lt, toMatrix_toMatrix_symm]
  refine ⟨fun hlt i ↦ ?_, fun hs x hx ↦ ?_⟩
  · rcases eq_or_ne (s i) 0 with h0 | hne
    · linarith
    · have hv_ne : v i ≠ 0 := fun hv0 ↦ by
        have h1 := hv_on.1 i; rw [hv0, norm_zero] at h1; exact zero_ne_one h1
      have hMx : M.toEuclideanLin (v i) = (s i : ℂ) • u i := by
        rw [hM_eq, toEuclideanLin_sum_smul]; simp only [toEuclideanLin_rankOne]
        rw [Finset.sum_eq_single i]
        · rw [inner_self_eq_norm_sq_to_K, hv_on.1 i]; simp
        · intro j _ hji; rw [hv_on.2 hji, zero_smul, smul_zero]
        · simp
      have h1 := hlt (v i) hv_ne
      rw [hMx, norm_smul, hv_on.1 i, u.orthonormal.1 i, mul_one, norm_real,
        Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1
  · have hMx : M.toEuclideanLin x = ∑ i : Fin p, ((s i : ℂ) * inner ℂ (v i) x) • u i := by
      rw [hM_eq, toEuclideanLin_sum_smul]; simp [toEuclideanLin_rankOne, smul_smul]
    have hnorm_Mx : ‖M.toEuclideanLin x‖ ^ 2 = ∑ i : Fin p, s i ^ 2 * ‖inner ℂ (v i) x‖ ^ 2 := by
      rw [← u.sum_sq_norm_inner_right (M.toEuclideanLin x), hMx]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, u.orthonormal.1 i]
        simp [mul_pow, norm_real]
      · intro j _ hji; rw [inner_smul_right, u.orthonormal.2 hji.symm, mul_zero]
      · simp
    have hbessel : ∑ i : Fin p, ‖inner ℂ (v i) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hmap : (∑ i : Fin p, ‖inner ℂ (v i) x‖ ^ 2) =
          ∑ k ∈ Finset.univ.map emb, ‖inner ℂ (b k) x‖ ^ 2 :=
        (Finset.sum_map Finset.univ emb fun k ↦ ‖inner ℂ (b k) x‖ ^ 2).symm
      rw [hmap, ← b.sum_sq_norm_inner_right x]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    by_cases hall : ∀ i : Fin p, inner ℂ (v i) x = 0
    · have h0 : ‖M.toEuclideanLin x‖ ^ 2 = 0 := by simp [hnorm_Mx, hall]
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp h0), norm_zero]; exact norm_pos_iff.mpr hx
    · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
      have hstrict : ∑ i : Fin p, s i ^ 2 * ‖inner ℂ (v i) x‖ ^ 2 <
          ∑ i : Fin p, ‖inner ℂ (v i) x‖ ^ 2 := by
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · have hsi : s i ^ 2 ≤ 1 := by nlinarith [hs i, norm_nonneg (w i)]
          exact mul_le_of_le_one_left (sq_nonneg _) hsi
        · have hsi₀ : s i₀ ^ 2 < 1 := by nlinarith [hs i₀, norm_nonneg (w i₀)]
          exact mul_lt_of_lt_one_left (sq_pos_of_pos (norm_pos_iff.mpr hi₀)) hsi₀
      have hlt_sq : ‖M.toEuclideanLin x‖ ^ 2 < ‖x‖ ^ 2 := by linarith
      by_contra hge; push Not at hge; nlinarith [norm_nonneg (M.toEuclideanLin x), norm_nonneg x]

/-- Singular-value minimal-tripotent decomposition on `EuclideanSpace ℂ (Fin p × Fin q)`: every
`Z` decomposes along a pairwise box-orthogonal frame of `min p q` unit tripotents with nonnegative
singular values `s i`, and `Z ∈ matrixBall p q ↔ ∀ i, s i < 1`. -/
theorem exists_matrixBall_svd_tripotents (p q : ℕ)
    (Z : EuclideanSpace ℂ (Fin p × Fin q)) :
    ∃ (e : Fin (min p q) → EuclideanSpace ℂ (Fin p × Fin q)) (s : Fin (min p q) → ℝ),
      (∀ i, (matrixJordanTriple p q).IsUnitTripotent (e i)) ∧
      (∀ i j, i ≠ j → (matrixJordanTriple p q).IsBoxOrthogonal (e i) (e j)) ∧
      (∀ i, 0 ≤ s i) ∧
      Z = ∑ i, (s i : ℂ) • e i ∧
      (Z ∈ matrixBall p q ↔ ∀ i, s i < 1) := by
  have hframe {r : ℕ} (u : Fin r → Euc (Fin p)) (v : Fin r → Euc (Fin q))
      (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
      (∀ i, (matrixJordanTriple p q).IsUnitTripotent ((toMatrix p q).symm (rankOne (u i) (v i)))) ∧
      (∀ i j, i ≠ j → (matrixJordanTriple p q).IsBoxOrthogonal
        ((toMatrix p q).symm (rankOne (u i) (v i)))
        ((toMatrix p q).symm (rankOne (u j) (v j)))) := by
    refine ⟨fun i ↦ isUnitTripotent_matrixJordanTriple_iff.mpr ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
    · rw [norm_toMatrix_symm_rankOne, hu.1 i, hv.1 i, mul_one]
    · rw [toMatrix_toMatrix_symm, rankOne_triple_mul, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hu.1 i, hv.1 i]; simp
    · rw [HermitianJordanTriple.isBoxOrthogonal_iff]; apply (toMatrix p q).injective
      rw [toMatrix_matrixJordanTriple_triple, map_zero, toMatrix_toMatrix_symm,
        toMatrix_toMatrix_symm, rankOne_triple_mul, rankOne_triple_mul, hu.2 hij, hv.2 hij.symm]
      simp
  by_cases hpq : p ≤ q
  · obtain ⟨u, v, s, hu, hv, hs0, hM, hball⟩ := exists_svd_of_le hpq (toMatrix p q Z)
    let eqv : Fin (min p q) ≃ Fin p := finCongr (Nat.min_eq_left hpq)
    obtain ⟨htrip, horth⟩ := hframe (u ∘ eqv) (v ∘ eqv) (hu.comp eqv eqv.injective)
      (hv.comp eqv eqv.injective)
    refine ⟨fun i ↦ (toMatrix p q).symm (rankOne (u (eqv i)) (v (eqv i))), s ∘ eqv, htrip, horth,
      fun i ↦ hs0 (eqv i), ?_, ?_⟩
    · apply (toMatrix p q).injective
      rw [hM, map_sum]; simp only [Function.comp_apply, map_smul, toMatrix_toMatrix_symm]
      exact (eqv.sum_comp fun j ↦ (s j : ℂ) • rankOne (u j) (v j)).symm
    · rw [mem_matrixBall_iff, hball]
      exact ⟨fun h i ↦ h (eqv i), fun h j ↦ by simpa using h (eqv.symm j)⟩
  · have hqp : q ≤ p := le_of_not_ge hpq
    obtain ⟨v, u, s, hv, hu, hs0, hMH, hball⟩ := exists_svd_of_le hqp (toMatrix p q Z)ᴴ
    let eqv : Fin (min p q) ≃ Fin q := finCongr (Nat.min_eq_right hqp)
    obtain ⟨htrip, horth⟩ := hframe (u ∘ eqv) (v ∘ eqv) (hu.comp eqv eqv.injective)
      (hv.comp eqv eqv.injective)
    refine ⟨fun i ↦ (toMatrix p q).symm (rankOne (u (eqv i)) (v (eqv i))), s ∘ eqv, htrip, horth,
      fun i ↦ hs0 (eqv i), ?_, ?_⟩
    · apply (toMatrix p q).injective
      have hM : toMatrix p q Z = ∑ j : Fin q, (s j : ℂ) • rankOne (u j) (v j) := by
        have h := congrArg Matrix.conjTranspose hMH
        simpa [conjTranspose_conjTranspose, conjTranspose_sum, conjTranspose_smul,
          rankOne_conjTranspose] using h
      rw [hM, map_sum]; simp only [Function.comp_apply, map_smul, toMatrix_toMatrix_symm]
      exact (eqv.sum_comp fun j ↦ (s j : ℂ) • rankOne (u j) (v j)).symm
    · rw [mem_matrixBall_iff_posDef_conjTranspose_mul]
      have hball' : (1 - (toMatrix p q Z)ᴴ * toMatrix p q Z).PosDef ↔ ∀ j : Fin q, s j < 1 := by
        simpa [conjTranspose_conjTranspose] using hball
      rw [hball']; exact ⟨fun h i ↦ h (eqv i), fun h j ↦ by simpa using h (eqv.symm j)⟩
end SingularValueFrames
/-! ### Part 2: Potapov–Hua Möbius Automorphisms, Metric Invariance, and Origin Curvature -/
section PotapovHuaMobius
local notation "Euc" => EuclideanSpace ℂ
local notation "LF" => TauCeti.leviForm
private lemma cfc_sqrt_one (n : ℕ) : CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  (CFC.sqrt_eq_iff (1 : Matrix (Fin n) (Fin n) ℂ) 1 Matrix.PosSemidef.one.nonneg
    Matrix.PosSemidef.one.nonneg).mpr (Matrix.mul_one 1)

private lemma posSemidef_fromBlocks_zero {p q : ℕ} {A : Matrix (Fin p) (Fin p) ℂ}
    {D : Matrix (Fin q) (Fin q) ℂ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  have hAs : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hDs : (CFC.sqrt D).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)
  let S := Matrix.fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt D)
  have hSH : Sᴴ = S := by
    simp [S, Matrix.fromBlocks_conjTranspose, hAs.isHermitian.eq, hDs.isHermitian.eq]
  have hS2 : Sᴴ * S = Matrix.fromBlocks A 0 0 D := by
    rw [hSH]; simp [S, Matrix.fromBlocks_multiply, CFC.sqrt_mul_sqrt_self A hA.nonneg,
      CFC.sqrt_mul_sqrt_self D hD.nonneg]
  exact hS2 ▸ Matrix.posSemidef_conjTranspose_mul_self S

private lemma cfc_sqrt_props {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosDef) :
    (CFC.sqrt P).PosSemidef ∧ (CFC.sqrt P).IsHermitian ∧ CFC.sqrt P * CFC.sqrt P = P ∧
      IsUnit (CFC.sqrt P).det ∧ conj (CFC.sqrt P).det = (CFC.sqrt P).det := by
  have hpsd : (CFC.sqrt P).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hsq : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hdet_pos : 0 < P.det.re := (RCLike.pos_iff.mp hP.det_pos).1
  have hu : IsUnit (CFC.sqrt P).det := Ne.isUnit fun h0 ↦ by
    have hd : P.det = 0 := by rw [← hsq, det_mul, h0, zero_mul]
    rw [hd, zero_re] at hdet_pos; exact lt_irrefl 0 hdet_pos
  have hconj : conj (CFC.sqrt P).det = (CFC.sqrt P).det :=
    conj_eq_iff_im.mpr (RCLike.nonneg_iff.mp hpsd.det_nonneg).2
  exact ⟨hpsd, hpsd.isHermitian, hsq, hu, hconj⟩

private lemma defect_props {p q : ℕ} {A : Euc (Fin p × Fin q)} (hA : A ∈ matrixBall p q) :
    let a := toMatrix p q A
    let PL : Matrix (Fin p) (Fin p) ℂ := 1 - a * aᴴ
    let PR : Matrix (Fin q) (Fin q) ℂ := 1 - aᴴ * a
    let DL := CFC.sqrt PL; let DR := CFC.sqrt PR
    DL.IsHermitian ∧ DR.IsHermitian ∧ DL * DL = PL ∧ DR * DR = PR ∧ IsUnit DL.det ∧ IsUnit DR.det ∧
      IsUnit PL.det ∧ IsUnit PR.det ∧ conj DR.det = DR.det ∧ DL * a = a * DR := by
  intro a PL PR DL DR
  have hPL : PL.PosDef := mem_matrixBall_iff.mp hA
  have hPR : PR.PosDef := mem_matrixBall_iff_posDef_conjTranspose_mul.mp hA
  obtain ⟨hDL_psd, hDL_H, hDL_sq, hDL_u, -⟩ := cfc_sqrt_props hPL
  obtain ⟨hDR_psd, hDR_H, hDR_sq, hDR_u, hDR_c⟩ := cfc_sqrt_props hPR
  let D : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := Matrix.fromBlocks PL 0 0 PR
  let T : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := Matrix.fromBlocks 0 a 0 0
  let S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := Matrix.fromBlocks DL 0 0 DR
  have hPa : PL * a = a * PR := by
    dsimp only [PL, PR]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have hDT : Commute D T := by
    change D * T = T * D; simp [D, T, Matrix.fromBlocks_multiply, hPa]
  have hS_eq : CFC.sqrt D = S :=
    CFC.sqrt_unique (by
        dsimp only [S, D, DL, DR]; simp [Matrix.fromBlocks_multiply, hDL_sq, hDR_sq])
      (posSemidef_fromBlocks_zero hDL_psd hDR_psd).nonneg
  have hST : S * T = T * S := by
    have hc : Commute (CFC.sqrt D) T := hDT.cfcₙ_nnreal NNReal.sqrt
    rwa [hS_eq] at hc
  have hinter : DL * a = a * DR := by
    have hblk := congrArg (fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ ↦
      M.toBlocks₁₂) hST
    simpa [S, T, Matrix.fromBlocks_multiply] using hblk
  exact ⟨hDL_H, hDR_H, hDL_sq, hDR_sq, hDL_u, hDR_u,
    by rw [← hDL_sq, det_mul]; exact hDL_u.mul hDL_u,
    by rw [← hDR_sq, det_mul]; exact hDR_u.mul hDR_u, hDR_c, hinter⟩

/-- Potapov–Hua involutive Möbius transformation on `matrixBall p q` sending `A ↦ 0` and `0 ↦ A`. -/
noncomputable def matrixMobius (p q : ℕ) (A Z : EuclideanSpace ℂ (Fin p × Fin q)) :
    EuclideanSpace ℂ (Fin p × Fin q) := (toMatrix p q).symm
  ((CFC.sqrt (1 - toMatrix p q A * (toMatrix p q A)ᴴ))⁻¹ * (toMatrix p q A - toMatrix p q Z) *
    (1 - (toMatrix p q A)ᴴ * toMatrix p q Z)⁻¹ * CFC.sqrt (1 - (toMatrix p q A)ᴴ * toMatrix p q A))

/-- Definitional unfolding of `Complex.matrixMobius`. -/
theorem matrixMobius_def (p q : ℕ) (A Z : EuclideanSpace ℂ (Fin p × Fin q)) :
    matrixMobius p q A Z = (toMatrix p q).symm
      ((CFC.sqrt (1 - toMatrix p q A * (toMatrix p q A)ᴴ))⁻¹ * (toMatrix p q A - toMatrix p q Z) *
        (1 - (toMatrix p q A)ᴴ * toMatrix p q Z)⁻¹ *
          CFC.sqrt (1 - (toMatrix p q A)ᴴ * toMatrix p q A)) := by rfl

@[simp] theorem matrixMobius_self (p q : ℕ) (A : EuclideanSpace ℂ (Fin p × Fin q)) :
    matrixMobius p q A A = 0 := by simp [matrixMobius_def, Matrix.mul_zero, Matrix.zero_mul]

@[simp] theorem matrixMobius_zero_left (p q : ℕ) (Z : EuclideanSpace ℂ (Fin p × Fin q)) :
    matrixMobius p q 0 Z = -Z := by
  have h1p : (1 : Matrix (Fin p) (Fin p) ℂ)⁻¹ = 1 := by simp
  have h1q : (1 : Matrix (Fin q) (Fin q) ℂ)⁻¹ = 1 := by simp
  rw [matrixMobius_def]; simp only [map_zero, Matrix.conjTranspose_zero, Matrix.zero_mul,
    sub_zero, zero_sub, cfc_sqrt_one, h1p, h1q, Matrix.one_mul, Matrix.mul_one, map_neg,
    toMatrix_symm_toMatrix]

/-- For `A ∈ matrixBall p q`, `matrixMobius p q A 0 = A`. -/
@[simp] theorem matrixMobius_zero_right {p q : ℕ} {A : EuclideanSpace ℂ (Fin p × Fin q)}
    (hA : A ∈ matrixBall p q) : matrixMobius p q A 0 = A := by
  obtain ⟨-, -, -, -, hDL_u, -, -, -, -, hinter⟩ := defect_props hA
  have h1q : (1 : Matrix (Fin q) (Fin q) ℂ)⁻¹ = 1 := by simp
  rw [matrixMobius_def]; simp only [map_zero, sub_zero, Matrix.mul_zero, h1q, Matrix.mul_one]
  rw [Matrix.mul_assoc, ← hinter, ← Matrix.mul_assoc, nonsing_inv_mul _ hDL_u, Matrix.one_mul,
    toMatrix_symm_toMatrix]

private lemma isUnit_det_one_sub_conjTranspose_mul {p q : ℕ}
    {A Z : Euc (Fin p × Fin q)} (hA : A ∈ matrixBall p q) (hZ : Z ∈ matrixBall p q) :
    IsUnit (1 - (toMatrix p q A)ᴴ * toMatrix p q Z).det := by
  refine Ne.isUnit fun hdet ↦ ?_
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x : Euc (Fin q) := WithLp.toLp 2 v; let y := (toMatrix p q Z).toEuclideanLin x
  have hx_ne : x ≠ 0 := fun hx ↦ hv_ne (congrArg WithLp.ofLp hx)
  have hv_eq : x = (toMatrix p q A)ᴴ.toEuclideanLin y := by
    ext j; have hj := congrFun hv0 j
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hj
    simpa [x, y, toLpLin_apply, mulVec_mulVec] using hj
  have hy_lt : ‖y‖ < ‖x‖ := mem_matrixBall_iff_norm_toEuclideanLin_lt.mp hZ x hx_ne
  rcases eq_or_ne y 0 with hy0 | hy_ne
  · rw [hy0, map_zero] at hv_eq; exact hx_ne hv_eq
  · have hAH_ball : (toMatrix q p).symm (toMatrix p q A)ᴴ ∈ matrixBall q p := by
      rw [mem_matrixBall_iff, toMatrix_toMatrix_symm, conjTranspose_conjTranspose]
      exact mem_matrixBall_iff_posDef_conjTranspose_mul.mp hA
    have hx_lt := mem_matrixBall_iff_norm_toEuclideanLin_lt.mp hAH_ball y hy_ne
    rw [toMatrix_toMatrix_symm, ← hv_eq] at hx_lt; linarith

private lemma mobius_gram_identity {p q : ℕ} {A Z : Euc (Fin p × Fin q)}
    (hA : A ∈ matrixBall p q) (hZ : Z ∈ matrixBall p q) :
    let a := toMatrix p q A; let z := toMatrix p q Z; let w := toMatrix p q (matrixMobius p q A Z)
    let Q := (1 - aᴴ * z)⁻¹ * CFC.sqrt (1 - aᴴ * a)
    IsUnit Q.det ∧ 1 - wᴴ * w = Qᴴ * (1 - zᴴ * z) * Q := by
  intro a z w Q
  obtain ⟨hDL_H, hDR_H, hDL_sq, hDR_sq, hDL_u, hDR_u, hPL_u, hPR_u, -, -⟩ := defect_props hA
  set PL : Matrix (Fin p) (Fin p) ℂ := 1 - a * aᴴ; set PR : Matrix (Fin q) (Fin q) ℂ := 1 - aᴴ * a
  set DL := CFC.sqrt PL; set DR := CFC.sqrt PR; set M : Matrix (Fin q) (Fin q) ℂ := 1 - aᴴ * z
  have hM_u : IsUnit M.det := isUnit_det_one_sub_conjTranspose_mul hA hZ
  have hMinv_u : IsUnit M⁻¹.det := by rwa [det_nonsing_inv, isUnit_ringInverse]
  refine ⟨by rw [det_mul]; exact hMinv_u.mul hDR_u, ?_⟩
  have hDL_inv_H : DL⁻¹ᴴ = DL⁻¹ := by rw [conjTranspose_nonsing_inv, hDL_H.eq]
  have hDL_inv_sq : DL⁻¹ * DL⁻¹ = PL⁻¹ := by rw [← hDL_sq, Matrix.mul_inv_rev]
  have hPR_inv_sq : DR * PR⁻¹ * DR = 1 := by
    rw [← hDR_sq, Matrix.mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv _ hDR_u, Matrix.one_mul,
      nonsing_inv_mul _ hDR_u]
  have hP_inter : a * PR⁻¹ = PL⁻¹ * a := by
    have hPa : PL * a = a * PR := by
      dsimp only [PL, PR]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    calc a * PR⁻¹ = PL⁻¹ * (PL * a) * PR⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hPL_u, Matrix.one_mul]
      _ = PL⁻¹ * a := by
          rw [hPa, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hPR_u, Matrix.mul_one]
  have hP_inter_H : PR⁻¹ * aᴴ = aᴴ * PL⁻¹ := by
    have hPL_H : PL.IsHermitian := isHermitian_one.sub (isHermitian_mul_conjTranspose_self a)
    have hPR_H : PR.IsHermitian := isHermitian_one.sub (isHermitian_conjTranspose_mul_self a)
    simpa [conjTranspose_mul, conjTranspose_nonsing_inv, hPL_H.eq, hPR_H.eq] using
      congrArg Matrix.conjTranspose hP_inter
  have hmid : Mᴴ * PR⁻¹ * M - (aᴴ - zᴴ) * PL⁻¹ * (a - z) = 1 - zᴴ * z := by
    have h1 : PR⁻¹ - aᴴ * PL⁻¹ * a = 1 := by
      rw [← hP_inter_H, show PR⁻¹ - PR⁻¹ * aᴴ * a = PR⁻¹ * PR by
        dsimp only [PR]; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc],
        nonsing_inv_mul _ hPR_u]
    have haP : a * PR⁻¹ * aᴴ - PL⁻¹ = -1 := by
      rw [hP_inter, show PL⁻¹ * a * aᴴ - PL⁻¹ = -(PL⁻¹ * PL) by
        dsimp only [PL]; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel,
        nonsing_inv_mul _ hPL_u]
    have h2 : zᴴ * a * PR⁻¹ * aᴴ * z - zᴴ * PL⁻¹ * z = -(zᴴ * z) := by
      rw [show zᴴ * a * PR⁻¹ * aᴴ * z - zᴴ * PL⁻¹ * z = zᴴ * (a * PR⁻¹ * aᴴ - PL⁻¹) * z by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc], haP]
      simp [Matrix.mul_neg, Matrix.neg_mul]
    rw [show Mᴴ = 1 - zᴴ * a by simp [M], show M = 1 - aᴴ * z from rfl]
    calc (1 - zᴴ * a) * PR⁻¹ * (1 - aᴴ * z) - (aᴴ - zᴴ) * PL⁻¹ * (a - z)
        = (PR⁻¹ - aᴴ * PL⁻¹ * a) - (zᴴ * (a * PR⁻¹) - zᴴ * PL⁻¹ * a) -
            ((PR⁻¹ * aᴴ) * z - aᴴ * PL⁻¹ * z) + (zᴴ * a * PR⁻¹ * aᴴ * z - zᴴ * PL⁻¹ * z) := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                Matrix.mul_assoc]; abel
      _ = 1 - zᴴ * z := by
            rw [h1, hP_inter, hP_inter_H, h2]
            simp only [Matrix.mul_assoc, sub_self, sub_zero]; abel
  have hw_eq : w = DL⁻¹ * (a - z) * M⁻¹ * DR := by
    simp only [w, matrixMobius_def, toMatrix_toMatrix_symm]; rfl
  have hQH : Qᴴ = DR * Mᴴ⁻¹ := by
    rw [show Q = M⁻¹ * DR from rfl, conjTranspose_mul, conjTranspose_nonsing_inv, hDR_H.eq]
  have hwH : wᴴ = Qᴴ * (aᴴ - zᴴ) * DL⁻¹ := by
    rw [hw_eq, hQH]; simp [conjTranspose_mul, conjTranspose_sub, conjTranspose_nonsing_inv,
      hDR_H.eq, hDL_inv_H, Matrix.mul_assoc]
  have hMH_u : IsUnit Mᴴ.det := by rw [det_conjTranspose]; exact hM_u.star
  have h1_eq : (1 : Matrix (Fin q) (Fin q) ℂ) = Qᴴ * (Mᴴ * PR⁻¹ * M) * Q := by
    calc (1 : Matrix (Fin q) (Fin q) ℂ) = DR * (Mᴴ⁻¹ * Mᴴ) * PR⁻¹ * (M * M⁻¹) * DR := by
          rw [nonsing_inv_mul _ hMH_u, mul_nonsing_inv _ hM_u, Matrix.mul_one, Matrix.mul_one,
            hPR_inv_sq]
      _ = Qᴴ * (Mᴴ * PR⁻¹ * M) * Q := by
          rw [hQH, show Q = M⁻¹ * DR from rfl]; simp only [Matrix.mul_assoc]
  have hmul : (Qᴴ * (aᴴ - zᴴ) * DL⁻¹) * (DL⁻¹ * (a - z) * Q) =
      Qᴴ * ((aᴴ - zᴴ) * PL⁻¹ * (a - z)) * Q := by
    rw [← hDL_inv_sq]; simp only [Matrix.mul_assoc]
  calc 1 - wᴴ * w = Qᴴ * (Mᴴ * PR⁻¹ * M) * Q - (Qᴴ * (aᴴ - zᴴ) * DL⁻¹) * (DL⁻¹ * (a - z) * Q) := by
        rw [← h1_eq, hwH, hw_eq, show Q = M⁻¹ * DR from rfl]; simp only [Matrix.mul_assoc]
    _ = Qᴴ * (1 - zᴴ * z) * Q := by rw [hmul, ← Matrix.sub_mul, ← Matrix.mul_sub, hmid]

/-- Fundamental Potapov–Hua generic-norm identity:
`N(g_A(Z), g_A(Z)) = N(A, A) * N(Z, Z) / ‖det(1 - Aᴴ Z)‖ ^ 2`. -/
theorem matrixGenericNorm_matrixMobius {p q : ℕ} {A Z : EuclideanSpace ℂ (Fin p × Fin q)}
    (hA : A ∈ matrixBall p q) (hZ : Z ∈ matrixBall p q) :
    matrixGenericNorm p q (matrixMobius p q A Z) (matrixMobius p q A Z) =
      matrixGenericNorm p q A A * matrixGenericNorm p q Z Z /
        (‖(1 - (toMatrix p q A)ᴴ * toMatrix p q Z).det‖ ^ 2 : ℂ) := by
  obtain ⟨-, hgram⟩ := mobius_gram_identity hA hZ
  obtain ⟨-, -, -, hDR_sq, -, -, -, -, hDR_c, -⟩ := defect_props hA
  set a := toMatrix p q A; set z := toMatrix p q Z; set M : Matrix (Fin q) (Fin q) ℂ := 1 - aᴴ * z
  set DR := CFC.sqrt (1 - aᴴ * a); set Q := M⁻¹ * DR
  have hDR2 : DR.det * conj DR.det = matrixGenericNorm p q A A := by
    rw [hDR_c, ← det_mul, hDR_sq, ← matrixGenericNorm_eq_det_one_sub_conjTranspose_mul]
  have hQdet : Qᴴ.det * Q.det = matrixGenericNorm p q A A / (‖M.det‖ ^ 2 : ℂ) := by
    have h1 : Qᴴ.det * Q.det = (DR.det * conj DR.det) * (M.det⁻¹ * (conj M.det)⁻¹) := by
      rw [det_conjTranspose, Complex.star_def, show Q = M⁻¹ * DR from rfl, det_mul,
        det_nonsing_inv, Ring.inverse_eq_inv', map_mul, map_inv₀]
      ring
    rw [h1, hDR2, ← mul_inv, mul_conj, normSq_eq_norm_sq, ← div_eq_mul_inv]; push_cast; rfl
  rw [matrixGenericNorm_eq_det_one_sub_conjTranspose_mul p q (matrixMobius p q A Z), hgram,
    det_mul, det_mul, mul_right_comm _ _ Q.det, hQdet,
    ← matrixGenericNorm_eq_det_one_sub_conjTranspose_mul p q Z Z]
  ring

/-- For `A ∈ matrixBall p q`, `matrixMobius p q A` maps `matrixBall p q` into itself. -/
theorem mapsTo_matrixMobius {p q : ℕ} {A : EuclideanSpace ℂ (Fin p × Fin q)}
    (hA : A ∈ matrixBall p q) :
    MapsTo (matrixMobius p q A) (matrixBall p q) (matrixBall p q) := by
  intro Z hZ
  obtain ⟨hQ_det, hgram⟩ := mobius_gram_identity hA hZ
  have hQ : IsUnit ((1 - (toMatrix p q A)ᴴ * toMatrix p q Z)⁻¹ *
      CFC.sqrt (1 - (toMatrix p q A)ᴴ * toMatrix p q A)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hQ_det
  rw [mem_matrixBall_iff_posDef_conjTranspose_mul, hgram, ← Matrix.star_eq_conjTranspose,
    Matrix.IsUnit.posDef_star_left_conjugate_iff hQ,
    ← mem_matrixBall_iff_posDef_conjTranspose_mul]
  exact hZ

private lemma contDiffAt_det_matrix {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {r : ℕ} {n : WithTop ℕ∞}
    {F : X → Matrix (Fin r) (Fin r) ℂ} {x₀ : X}
    (hF : ∀ i j, ContDiffAt 𝕜 n (fun x ↦ F x i j) x₀) :
    ContDiffAt 𝕜 n (fun x ↦ (F x).det) x₀ := by
  have heq : (fun x ↦ (F x).det) = fun x ↦
      ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, F x (σ i) i := by
    ext x; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul
    (contDiffAt_prod fun i _ ↦ hF (σ i) i)

private lemma contDiffAt_mul_matrix {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {r s t : ℕ} {n : WithTop ℕ∞}
    {F : X → Matrix (Fin r) (Fin s) ℂ} {G : X → Matrix (Fin s) (Fin t) ℂ} {x₀ : X}
    (hF : ∀ i j, ContDiffAt 𝕜 n (fun x ↦ F x i j) x₀)
    (hG : ∀ j k, ContDiffAt 𝕜 n (fun x ↦ G x j k) x₀) (i : Fin r) (k : Fin t) :
    ContDiffAt 𝕜 n (fun x ↦ (F x * G x) i k) x₀ := by
  simp only [Matrix.mul_apply]; exact ContDiffAt.sum fun j _ ↦ (hF i j).mul (hG j k)

private lemma contDiffAt_inv_matrix {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {r : ℕ} {n : WithTop ℕ∞}
    {F : X → Matrix (Fin r) (Fin r) ℂ} {x₀ : X}
    (hF : ∀ i j, ContDiffAt 𝕜 n (fun x ↦ F x i j) x₀) (hu : IsUnit (F x₀).det)
    (i j : Fin r) :
    ContDiffAt 𝕜 n (fun x ↦ (F x)⁻¹ i j) x₀ := by
  have heq : (fun x ↦ (F x)⁻¹ i j) = fun x ↦
      ((F x).det)⁻¹ * ((F x).updateRow j (Pi.single i 1)).det := by
    ext x; rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
  rw [heq]
  refine ((contDiffAt_det_matrix hF).inv hu.ne_zero).mul (contDiffAt_det_matrix fun a b ↦ ?_)
  by_cases ha : a = j <;> simp [contDiffAt_const, ha, hF]

private lemma matrix_eq_sum_single {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℂ) :
    B = ∑ idx : Fin p × Fin q, B idx.1 idx.2 • Matrix.single idx.1 idx.2 (1 : ℂ) := by
  ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (i, j)]
  · simp [Matrix.single]
  · rintro ⟨a, b⟩ _ hab
    have hne : ¬(a = i ∧ b = j) := fun h ↦ hab (Prod.ext h.1 h.2)
    simp [Matrix.single, hne]
  · simp

private noncomputable abbrev eucProj (p q : ℕ) (x : Fin p × Fin q) :
    Euc (Fin p × Fin q) →L[ℂ] ℂ := EuclideanSpace.proj x

/-- For `A, Z ∈ matrixBall p q`, `matrixMobius p q A` is `C^n` over `ℂ` at `Z`. -/
theorem contDiffAt_matrixMobius {p q : ℕ} {A Z : EuclideanSpace ℂ (Fin p × Fin q)}
    (hA : A ∈ matrixBall p q) (hZ : Z ∈ matrixBall p q) {n : WithTop ℕ∞} :
    ContDiffAt ℂ n (matrixMobius p q A) Z := by
  let a := toMatrix p q A
  let DL := CFC.sqrt (1 - a * aᴴ); let DR := CFC.sqrt (1 - aᴴ * a)
  let M (W : Euc (Fin p × Fin q)) : Matrix (Fin q) (Fin q) ℂ := 1 - aᴴ * toMatrix p q W
  have hM (i j : Fin q) : ContDiffAt ℂ n (fun W ↦ M W i j) Z := by
    simp only [M, Matrix.sub_apply, Matrix.mul_apply, toMatrix_apply]
    exact contDiffAt_const.sub (ContDiffAt.sum fun k _ ↦
      contDiffAt_const.mul (eucProj p q (k, j)).contDiff.contDiffAt)
  have hMinv := contDiffAt_inv_matrix hM (isUnit_det_one_sub_conjTranspose_mul hA hZ)
  have h1 := contDiffAt_mul_matrix (n := n) (F := fun _ : Euc (Fin p × Fin q) ↦ DL⁻¹)
    (G := fun W ↦ a - toMatrix p q W) (x₀ := Z) (fun _ _ ↦ contDiffAt_const)
    (fun i j ↦ by
      simp only [Matrix.sub_apply, toMatrix_apply]
      exact contDiffAt_const.sub (eucProj p q (i, j)).contDiff.contDiffAt)
  have h2 := contDiffAt_mul_matrix h1 hMinv
  have h3 := contDiffAt_mul_matrix (G := fun _ ↦ DR) h2 (fun _ _ ↦ contDiffAt_const)
  have hsum : matrixMobius p q A = fun W ↦ ∑ idx : Fin p × Fin q,
      ((DL⁻¹ * (a - toMatrix p q W) * (M W)⁻¹ * DR) idx.1 idx.2) •
        WithLp.toLp 2 (Pi.single idx (1 : ℂ)) := by
    ext W x; simp only [matrixMobius_def, ofLp_toMatrix_symm]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [Ne.symm hy]) (by simp)]; simp [a, DL, DR, M]
  rw [hsum]
  exact ContDiffAt.sum fun idx _ ↦ (h3 idx.1 idx.2).smul contDiffAt_const

/-- For `A ∈ matrixBall p q`, `matrixMobius p q A` is complex differentiable on `matrixBall p q`. -/
theorem differentiableOn_matrixMobius {p q : ℕ} {A : EuclideanSpace ℂ (Fin p × Fin q)}
    (hA : A ∈ matrixBall p q) :
    DifferentiableOn ℂ (matrixMobius p q A) (matrixBall p q) := fun _ hZ ↦
  ((contDiffAt_matrixMobius hA hZ (n := 1)).differentiableAt one_ne_zero).differentiableWithinAt

/-- Involution law `matrixMobius p q A (matrixMobius p q A Z) = Z` on `matrixBall p q`. -/
@[simp] theorem matrixMobius_matrixMobius {p q : ℕ} {A Z : EuclideanSpace ℂ (Fin p × Fin q)}
    (hA : A ∈ matrixBall p q) (hZ : Z ∈ matrixBall p q) :
    matrixMobius p q A (matrixMobius p q A Z) = Z := by
  obtain ⟨hDL_H, hDR_H, hDL_sq, hDR_sq, hDL_u, hDR_u, -, -, -, hinter⟩ := defect_props hA
  set a := toMatrix p q A; set z := toMatrix p q Z
  set DL := CFC.sqrt (1 - a * aᴴ); set DR := CFC.sqrt (1 - aᴴ * a)
  set M : Matrix (Fin q) (Fin q) ℂ := 1 - aᴴ * z
  have hM_u : IsUnit M.det := isUnit_det_one_sub_conjTranspose_mul hA hZ
  set w := DL⁻¹ * (a - z) * M⁻¹ * DR
  have hinter_H : aᴴ * DL⁻¹ = DR⁻¹ * aᴴ := by
    have hH := congrArg Matrix.conjTranspose hinter
    rw [conjTranspose_mul, conjTranspose_mul, hDL_H.eq, hDR_H.eq] at hH
    calc aᴴ * DL⁻¹ = DR⁻¹ * (DR * aᴴ) * DL⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hDR_u, Matrix.one_mul]
      _ = DR⁻¹ * aᴴ := by
          rw [← hH, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hDL_u, Matrix.mul_one]
  have h1_aw : 1 - aᴴ * w = DR * M⁻¹ * DR := by
    calc 1 - aᴴ * w = DR⁻¹ * M * M⁻¹ * DR - (aᴴ * DL⁻¹) * (a - z) * M⁻¹ * DR := by
          rw [Matrix.mul_assoc DR⁻¹, mul_nonsing_inv _ hM_u, Matrix.mul_one,
            nonsing_inv_mul _ hDR_u]
          simp only [w, Matrix.mul_assoc]
      _ = DR⁻¹ * (M - aᴴ * (a - z)) * M⁻¹ * DR := by
          rw [hinter_H]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = DR * M⁻¹ * DR := by
          rw [show M - aᴴ * (a - z) = 1 - aᴴ * a by dsimp only [M]; rw [Matrix.mul_sub]; abel,
            ← hDR_sq, ← Matrix.mul_assoc DR⁻¹, nonsing_inv_mul _ hDR_u, Matrix.one_mul]
  have h1_aw_inv : (1 - aᴴ * w)⁻¹ = DR⁻¹ * M * DR⁻¹ := by
    rw [h1_aw]; refine Matrix.inv_eq_right_inv ?_
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc DR DR⁻¹, mul_nonsing_inv _ hDR_u, Matrix.one_mul,
      ← Matrix.mul_assoc M⁻¹ M, nonsing_inv_mul _ hM_u, Matrix.one_mul, mul_nonsing_inv _ hDR_u]
  have ha_w : a - w = DL * z * M⁻¹ * DR := by
    have ha_eq : a = DL⁻¹ * (a * M) * M⁻¹ * DR := by
      calc a = DL⁻¹ * (DL * a) := by
            rw [← Matrix.mul_assoc, nonsing_inv_mul _ hDL_u, Matrix.one_mul]
        _ = DL⁻¹ * (a * M) * M⁻¹ * DR := by
            rw [hinter]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc M M⁻¹, mul_nonsing_inv _ hM_u, Matrix.one_mul]
    calc a - w = DL⁻¹ * (a * M - (a - z)) * M⁻¹ * DR := by
          conv_lhs => rw [ha_eq]
          simp only [w, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = DL * z * M⁻¹ * DR := by
          rw [show a * M - (a - z) = (1 - a * aᴴ) * z by
            dsimp only [M]
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
            abel, ← hDL_sq]
          simp only [← Matrix.mul_assoc]; rw [nonsing_inv_mul _ hDL_u, Matrix.one_mul]
  rw [matrixMobius_def, matrixMobius_def, toMatrix_toMatrix_symm]
  change (toMatrix p q).symm (DL⁻¹ * (a - w) * (1 - aᴴ * w)⁻¹ * DR) = Z
  rw [ha_w, h1_aw_inv, show DL⁻¹ * (DL * z * M⁻¹ * DR) * (DR⁻¹ * M * DR⁻¹) * DR = z by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc DR DR⁻¹, mul_nonsing_inv _ hDR_u, Matrix.one_mul,
      ← Matrix.mul_assoc M⁻¹ M, nonsing_inv_mul _ hM_u, Matrix.one_mul, nonsing_inv_mul _ hDR_u,
      Matrix.mul_one, ← Matrix.mul_assoc DL⁻¹, nonsing_inv_mul _ hDL_u, Matrix.one_mul],
    toMatrix_symm_toMatrix]

/-- For every `A ∈ matrixBall p q`, `matrixMobius p q A` is a biholomorphic automorphism of
`matrixBall p q`. -/
theorem isBiholomorphicOn_matrixMobius {p q : ℕ} {A : EuclideanSpace ℂ (Fin p × Fin q)}
    (hA : A ∈ matrixBall p q) :
    IsBiholomorphicOn (matrixMobius p q A) (matrixBall p q) (matrixBall p q) :=
  IsBiholomorphicOn.of_inv (differentiableOn_matrixMobius hA) (differentiableOn_matrixMobius hA)
    (mapsTo_matrixMobius hA) (mapsTo_matrixMobius hA) (fun _ hZ ↦ matrixMobius_matrixMobius hA hZ)
    (fun _ hZ ↦ matrixMobius_matrixMobius hA hZ)

/-- Kähler–Bergman metric invariance under Potapov–Hua Möbius automorphisms on `matrixBall p q`. -/
theorem leviForm_matrixPotential_matrixMobius {p q : ℕ} {A Z : EuclideanSpace ℂ (Fin p × Fin q)}
    (hA : A ∈ matrixBall p q) (hZ : Z ∈ matrixBall p q)
    (U V : EuclideanSpace ℂ (Fin p × Fin q)) :
    TauCeti.leviForm (matrixPotential p q) (matrixMobius p q A Z)
        (fderiv ℂ (matrixMobius p q A) Z U) (fderiv ℂ (matrixMobius p q A) Z V) =
      TauCeti.leviForm (matrixPotential p q) Z U V := by
  have hpot_W : ContDiffAt ℝ 2 (matrixPotential p q) (matrixMobius p q A Z) :=
    ((contDiffOn_matrixPotential p q).contDiffAt
      ((isOpen_matrixBall p q).mem_nhds (mapsTo_matrixMobius hA hZ))).of_le (by simp)
  rw [← TauCeti.leviForm_comp_apply hpot_W (contDiffAt_matrixMobius hA hZ) U V]
  let d (Y : Euc (Fin p × Fin q)) : ℂ := (1 - (toMatrix p q A)ᴴ * toMatrix p q Y).det
  let d₀ : ℂ := d Z; have hd₀ : d₀ ≠ 0 := (isUnit_det_one_sub_conjTranspose_mul hA hZ).ne_zero
  let d₁ (Y : Euc (Fin p × Fin q)) : ℂ := d₀⁻¹ * d Y; have hd₁Z : d₁ Z = 1 := inv_mul_cancel₀ hd₀
  have hd_cd : ContDiff ℂ ⊤ d := contDiff_iff_contDiffAt.mpr fun Y₀ ↦
    contDiffAt_det_matrix fun i j ↦ by
      simp only [Matrix.sub_apply, Matrix.mul_apply, toMatrix_apply]
      exact contDiffAt_const.sub (ContDiffAt.sum fun k _ ↦
        contDiffAt_const.mul (eucProj p q (k, j)).contDiff.contDiffAt)
  have hd₁_cd : ContDiff ℂ ⊤ d₁ := contDiff_const.mul hd_cd
  let g (Y : Euc (Fin p × Fin q)) : ℂ :=
    -(Real.log (matrixGenericNorm p q A A).re : ℂ) + (Real.log (‖d₀‖ ^ 2) : ℂ) +
      2 * Complex.log (d₁ Y)
  have hg_cd : ContDiffAt ℂ 2 g Z :=
    contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_log
      (by rw [hd₁Z]; exact one_mem_slitPlane)).comp Z (hd₁_cd.contDiffAt.of_le (by simp))))
  have hev : matrixPotential p q ∘ matrixMobius p q A =ᶠ[𝓝 Z]
      matrixPotential p q + fun Y ↦ (g Y).re := by
    filter_upwards [(isOpen_matrixBall p q).mem_nhds hZ,
      (hd₁_cd.continuous.tendsto Z).eventually
        (isOpen_slitPlane.mem_nhds (by rw [hd₁Z]; exact one_mem_slitPlane))] with Y hY hd₁Y
    have hA_pos : 0 < (matrixGenericNorm p q A A).re := re_matrixGenericNorm_pos hA
    have hY_pos : 0 < (matrixGenericNorm p q Y Y).re := re_matrixGenericNorm_pos hY
    have hA_eq : matrixGenericNorm p q A A = ((matrixGenericNorm p q A A).re : ℂ) :=
      Complex.ext (by simp) (by
        simpa using conj_eq_iff_im.mp (matrixGenericNorm_conj_symm p q A A).symm)
    have hY_eq : matrixGenericNorm p q Y Y = ((matrixGenericNorm p q Y Y).re : ℂ) :=
      Complex.ext (by simp) (by
        simpa using conj_eq_iff_im.mp (matrixGenericNorm_conj_symm p q Y Y).symm)
    have hnorm_eq : (matrixGenericNorm p q (matrixMobius p q A Y) (matrixMobius p q A Y)).re =
        (matrixGenericNorm p q A A).re * (matrixGenericNorm p q Y Y).re / ‖d Y‖ ^ 2 := by
      have h := congrArg Complex.re (matrixGenericNorm_matrixMobius hA hY)
      rw [hA_eq, hY_eq, ← ofReal_mul, ← ofReal_pow, ← ofReal_div, ofReal_re] at h
      exact h
    have hdY : ‖d Y‖ ^ 2 = ‖d₀‖ ^ 2 * ‖d₁ Y‖ ^ 2 := by
      have hm : d Y = d₀ * d₁ Y := (mul_inv_cancel_left₀ hd₀ (d Y)).symm
      rw [hm, norm_mul, mul_pow]
    have hd₀_pos : 0 < ‖d₀‖ := norm_pos_iff.mpr hd₀
    have hd₁_pos : 0 < ‖d₁ Y‖ := norm_pos_iff.mpr (slitPlane_ne_zero hd₁Y)
    simp only [Function.comp_apply, Pi.add_def, matrixPotential_def, hnorm_eq, hdY, g]
    rw [Real.log_div (mul_pos hA_pos hY_pos).ne'
      (mul_pos (pow_pos hd₀_pos 2) (pow_pos hd₁_pos 2)).ne',
      Real.log_mul hA_pos.ne' hY_pos.ne',
      Real.log_mul (pow_pos hd₀_pos 2).ne' (pow_pos hd₁_pos 2).ne', Real.log_pow]
    simp [Complex.log_re]; ring
  have hgre : ContDiffAt ℝ 2 (fun Y ↦ (g Y).re) Z :=
    reCLM.contDiff.contDiffAt.comp Z (hg_cd.restrict_scalars ℝ)
  rw [TauCeti.leviForm_congr_of_eventuallyEq hev,
    TauCeti.leviForm_add (((contDiffOn_matrixPotential p q).contDiffAt
      ((isOpen_matrixBall p q).mem_nhds hZ)).of_le (by simp)) hgre,
    TauCeti.leviForm_re_eq_zero hg_cd]
  simp

/-- Strict plurisubharmonicity (Kähler positivity) of `matrixPotential p q` on `matrixBall p q`. -/
theorem re_leviForm_matrixPotential_pos {p q : ℕ} {Z V : EuclideanSpace ℂ (Fin p × Fin q)}
    (hZ : Z ∈ matrixBall p q) (hV : V ≠ 0) :
    0 < (TauCeti.leviForm (matrixPotential p q) Z V V).re := by
  rw [← leviForm_matrixPotential_matrixMobius hZ hZ V V, matrixMobius_self,
    leviForm_matrixPotential_zero, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← ofReal_pow, ofReal_re]
  refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hV ?_)
  have hdZ := (contDiffAt_matrixMobius hZ hZ (n := 1)).differentiableAt one_ne_zero
  have hd0 := (contDiffAt_matrixMobius hZ (zero_mem_matrixBall p q) (n := 1)).differentiableAt
    one_ne_zero
  have hcomp_fd : fderiv ℂ (matrixMobius p q Z ∘ matrixMobius p q Z) Z =
      (fderiv ℂ (matrixMobius p q Z) 0).comp (fderiv ℂ (matrixMobius p q Z) Z) := by
    have h := fderiv_comp Z (matrixMobius_self p q Z ▸ hd0) hdZ
    rwa [matrixMobius_self] at h
  have hid_ev : matrixMobius p q Z ∘ matrixMobius p q Z =ᶠ[𝓝 Z] id := by
    filter_upwards [(isOpen_matrixBall p q).mem_nhds hZ] with W hW
    exact matrixMobius_matrixMobius hZ hW
  have hid_fd : fderiv ℂ (matrixMobius p q Z ∘ matrixMobius p q Z) Z V = V := by
    rw [hid_ev.fderiv_eq, fderiv_id]; rfl
  rw [hcomp_fd, ContinuousLinearMap.comp_apply, h0, map_zero] at hid_fd
  exact hid_fd.symm

private lemma toMatrix_fderiv_matrixMobius_self {p q : ℕ}
    {A : Euc (Fin p × Fin q)} (hA : A ∈ matrixBall p q) (U : Euc (Fin p × Fin q)) :
    toMatrix p q (fderiv ℂ (matrixMobius p q A) A U) =
      -((CFC.sqrt (1 - toMatrix p q A * (toMatrix p q A)ᴴ))⁻¹ * toMatrix p q U *
        (CFC.sqrt (1 - (toMatrix p q A)ᴴ * toMatrix p q A))⁻¹) := by
  obtain ⟨-, -, -, hDR_sq, -, hDR_u, -, -, -, -⟩ := defect_props hA
  let a := toMatrix p q A
  let DL := CFC.sqrt (1 - a * aᴴ); let DR := CFC.sqrt (1 - aᴴ * a)
  let M (W : Euc (Fin p × Fin q)) : Matrix (Fin q) (Fin q) ℂ := 1 - aᴴ * toMatrix p q W
  let f (idx : Fin p × Fin q) (W : Euc (Fin p × Fin q)) : ℂ := a idx.1 idx.2 - W.ofLp idx
  let ψ (idx : Fin p × Fin q) (W : Euc (Fin p × Fin q)) : Euc (Fin p × Fin q) :=
    (toMatrix p q).symm (DL⁻¹ * Matrix.single idx.1 idx.2 (1 : ℂ) * (M W)⁻¹ * DR)
  have hmob_eq : matrixMobius p q A = fun W ↦ ∑ idx : Fin p × Fin q, f idx W • ψ idx W := by
    funext W; apply (toMatrix p q).injective
    rw [matrixMobius_def, toMatrix_toMatrix_symm, map_sum]
    simp only [ψ, map_smul, toMatrix_toMatrix_symm]
    conv_lhs => rw [matrix_eq_sum_single (a - toMatrix p q W)]
    simp only [Matrix.sub_apply, toMatrix_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [Prod.mk.eta, f, a, DL, DR, M, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hM_cd (i j : Fin q) : ContDiffAt ℂ 1 (fun W ↦ M W i j) A := by
    simp only [M, Matrix.sub_apply, Matrix.mul_apply, toMatrix_apply]
    exact contDiffAt_const.sub (ContDiffAt.sum fun k _ ↦
      contDiffAt_const.mul (eucProj p q (k, j)).contDiff.contDiffAt)
  have hMinv_cd := contDiffAt_inv_matrix hM_cd (isUnit_det_one_sub_conjTranspose_mul hA hA)
  have hψ_d (idx : Fin p × Fin q) : DifferentiableAt ℂ (ψ idx) A := by
    have h1 := contDiffAt_mul_matrix
      (F := fun _ : Euc (Fin p × Fin q) ↦ DL⁻¹ * Matrix.single idx.1 idx.2 (1 : ℂ))
      (G := fun W ↦ (M W)⁻¹) (x₀ := A) (fun _ _ ↦ contDiffAt_const) hMinv_cd
    have h2 := contDiffAt_mul_matrix (G := fun _ ↦ DR) h1 (fun _ _ ↦ contDiffAt_const)
    have hψ_sum : ψ idx = fun W ↦ ∑ y : Fin p × Fin q,
        ((DL⁻¹ * Matrix.single idx.1 idx.2 (1 : ℂ) * (M W)⁻¹ * DR) y.1 y.2) •
          WithLp.toLp 2 (Pi.single y (1 : ℂ)) := by
      ext W x; simp only [ψ, ofLp_toMatrix_symm]; rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [Ne.symm hy]) (by simp)]; simp
    rw [hψ_sum]
    exact ((ContDiffAt.sum fun y _ ↦ (h2 y.1 y.2).smul contDiffAt_const).differentiableAt
      one_ne_zero)
  have hf_d (idx : Fin p × Fin q) : HasFDerivAt (f idx) (-eucProj p q idx) A := by
    have hsub := (hasFDerivAt_const (a idx.1 idx.2) A).sub (eucProj p q idx).hasFDerivAt
    rw [zero_sub] at hsub; exact hsub
  have hfd : HasFDerivAt (matrixMobius p q A)
      (∑ idx : Fin p × Fin q, (-eucProj p q idx).smulRight (ψ idx A)) A := by
    rw [hmob_eq]
    refine HasFDerivAt.fun_sum fun idx _ ↦ ?_
    have hsm := (hf_d idx).fun_smul (hψ_d idx).hasFDerivAt
    have hf0 : f idx A = 0 := by simp [f, a]
    simpa [hf0] using hsm
  have hMA_DR : (M A)⁻¹ * DR = DR⁻¹ := by
    change (1 - aᴴ * a)⁻¹ * DR = DR⁻¹
    rw [← hDR_sq, Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul _ hDR_u, Matrix.mul_one]
  rw [hfd.fderiv, sum_apply, map_sum]
  simp only [ContinuousLinearMap.smulRight_apply, neg_apply, eucProj, EuclideanSpace.coe_proj, ψ,
    neg_smul, map_neg, map_smul, toMatrix_toMatrix_symm, Matrix.mul_assoc, hMA_DR]
  conv_rhs => rw [matrix_eq_sum_single (toMatrix p q U)]
  simp only [toMatrix_apply, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ congrArg Neg.neg ?_
  simp only [Prod.mk.eta, DL, DR, a, Matrix.mul_smul, Matrix.smul_mul]

/-- Squared modulus of the complex Jacobian determinant of `matrixMobius p q A` at `A`:
`‖det d(g_A)_A‖ ^ 2 = (Re N(A, A)) ^ (-(p + q : ℝ))`. -/
theorem norm_det_fderiv_matrixMobius_sq {p q : ℕ} {A : EuclideanSpace ℂ (Fin p × Fin q)}
    (hA : A ∈ matrixBall p q) :
    ‖LinearMap.det (fderiv ℂ (matrixMobius p q A) A).toLinearMap‖ ^ 2 =
      ((matrixGenericNorm p q A A).re) ^ (-(p + q : ℝ)) := by
  obtain ⟨-, -, hDL_sq, hDR_sq, hDL_u, hDR_u, -, -, -, -⟩ := defect_props hA
  let L := (fderiv ℂ (matrixMobius p q A) A).toLinearMap
  let B := (matrixJordanTriple p q).bergmanOp A A
  have hcomp : L.comp (L.comp B) = LinearMap.id := LinearMap.ext fun U ↦ by
    apply (toMatrix p q).injective
    change toMatrix p q (fderiv ℂ (matrixMobius p q A) A
      (fderiv ℂ (matrixMobius p q A) A (B U))) = toMatrix p q U
    rw [toMatrix_fderiv_matrixMobius_self hA, toMatrix_fderiv_matrixMobius_self hA,
      toMatrix_matrixJordanTriple_bergmanOp]
    set DL := CFC.sqrt (1 - toMatrix p q A * (toMatrix p q A)ᴴ)
    set DR := CFC.sqrt (1 - (toMatrix p q A)ᴴ * toMatrix p q A)
    rw [← hDL_sq, ← hDR_sq]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc DR DR⁻¹, mul_nonsing_inv _ hDR_u, Matrix.one_mul,
      mul_nonsing_inv _ hDR_u, Matrix.mul_one,
      ← Matrix.mul_assoc DL⁻¹ DL (DL * toMatrix p q U), nonsing_inv_mul _ hDL_u, Matrix.one_mul,
      ← Matrix.mul_assoc DL⁻¹ DL, nonsing_inv_mul _ hDL_u, Matrix.one_mul]
  have hdet : LinearMap.det L * (LinearMap.det L * LinearMap.det B) = 1 := by
    simpa [LinearMap.det_comp] using congrArg LinearMap.det hcomp
  rw [det_matrixJordanTriple_bergmanOp] at hdet
  have hnorm_prod : ‖LinearMap.det L‖ ^ 2 * ‖matrixGenericNorm p q A A‖ ^ (p + q) = 1 := by
    have hn := congrArg norm hdet
    rw [norm_mul, norm_mul, norm_pow, norm_one, ← mul_assoc, ← sq] at hn; exact hn
  have hA_pos : 0 < (matrixGenericNorm p q A A).re := re_matrixGenericNorm_pos hA
  have hA_eq : matrixGenericNorm p q A A = ((matrixGenericNorm p q A A).re : ℂ) :=
    Complex.ext (by simp) (by
      simpa using conj_eq_iff_im.mp (matrixGenericNorm_conj_symm p q A A).symm)
  have hnorm_N : ‖matrixGenericNorm p q A A‖ = (matrixGenericNorm p q A A).re := by
    rw [hA_eq, norm_real, Real.norm_of_nonneg hA_pos.le, ofReal_re]
  rw [hnorm_N] at hnorm_prod
  have hexp : (-(p + q : ℝ)) = -(((p + q : ℕ) : ℝ)) := by push_cast; ring
  rw [hexp, Real.rpow_neg hA_pos.le, Real.rpow_natCast]
  exact eq_inv_of_mul_eq_one_left hnorm_prod

private lemma re_lf_ray_sq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {g : X → ℝ}
    (hg : ContDiffAt ℝ 2 g 0) {Φ : X → ℝ → ℝ} {c : X → ℝ} (hΦ : ∀ W, ContDiffAt ℝ 2 (Φ W) 0)
    (hd : ∀ W, HasDerivAt (Φ W) (c W) 0) (hray : ∀ W (t : ℝ), g (t • W) = Φ W (t ^ 2)) (U : X) :
    (LF g 0 U U).re = (c U + c (I • U)) / 2 := by
  have hdir (W : X) : fderiv ℝ (fderiv ℝ g) 0 W W = 2 * c W := by
    let γ : ℝ → X := fun t ↦ (0 : X) + t • W; have hγ0 : γ 0 = 0 := by simp [γ]
    have h1 := TauCeti.iteratedDeriv_two_comp (f := g) (γ := γ) (t := 0) (hγ0 ▸ hg)
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    rw [hγ0, TauCeti.deriv_const_add_smul, TauCeti.iteratedDeriv_two_const_add_smul] at h1
    simp only [Pi.zero_apply, map_zero, add_zero] at h1
    have hcomp : g ∘ γ = (Φ W) ∘ fun t : ℝ ↦ t ^ 2 := by ext t; simpa [γ] using hray W t
    have h2 := TauCeti.iteratedDeriv_two_comp (f := Φ W) (γ := fun t : ℝ ↦ t ^ 2) (t := 0)
      (by simpa using hΦ W) (contDiffAt_id.pow 2)
    rw [zero_pow two_ne_zero, show deriv (fun t : ℝ ↦ t ^ 2) 0 = 0 by simp,
      show iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) 0 = 2 by simp, (hd W).hasFDerivAt.fderiv] at h2
    simp only [map_zero, zero_add, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h2
    linarith [h1.symm.trans (congrArg (fun k ↦ iteratedDeriv 2 k 0) hcomp |>.trans h2)]
  rw [TauCeti.re_leviForm_apply, hdir U, hdir (I • U)]; ring

private lemma contDiffAt_trace_re {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ℕ}
    {n : WithTop ℕ∞} {F : X → Matrix (Fin r) (Fin r) ℂ} {x₀ : X}
    (hF : ∀ i j, ContDiffAt ℝ n (fun x ↦ F x i j) x₀) :
    ContDiffAt ℝ n (fun x ↦ (F x).trace.re) x₀ := by
  have heq : (fun x ↦ (F x).trace.re) = fun x ↦ ∑ j : Fin r, (reCLM ∘ fun x ↦ F x j j) x := by
    ext x; simp [Matrix.trace, Complex.re_sum]
  rw [heq]; exact ContDiffAt.sum fun j _ ↦ reCLM.contDiff.contDiffAt.comp x₀ (hF j j)

private lemma hasDerivAt_const_add_mul {Φ K : ℝ → ℝ} {c₀ : ℝ} (hK : ContinuousAt K 0)
    (hev : Φ =ᶠ[𝓝 0] fun s ↦ c₀ + s * K s) : HasDerivAt Φ (K 0) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c₀ + s * K s) (K 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine (hK.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
    simp only [zero_add, zero_mul, add_zero, smul_eq_mul, add_sub_cancel_left]
    exact (inv_mul_cancel_left₀ ht0 (K t)).symm
  exact h1.congr_of_eventuallyEq hev

/-- Fourth-order origin Levi curvature of `matrixPotential p q`:
`Re (LF (Z ↦ Re (LF φ Z V V)) 0 U U) = Re ⟪V, {U, U, V}⟫_ℂ`. -/
theorem re_leviForm_leviForm_matrixPotential_zero (p q : ℕ)
    (U V : EuclideanSpace ℂ (Fin p × Fin q)) :
    (TauCeti.leviForm (fun Z ↦ (TauCeti.leviForm (matrixPotential p q) Z V V).re) 0 U U).re =
      (inner ℂ V ((matrixJordanTriple p q).triple U U V)).re := by
  let v := toMatrix p q V
  let RL (Z : Euc (Fin p × Fin q)) : Matrix (Fin p) (Fin p) ℂ :=
    1 - toMatrix p q Z * (toMatrix p q Z)ᴴ
  let RR (Z : Euc (Fin p × Fin q)) : Matrix (Fin q) (Fin q) ℂ :=
    1 - (toMatrix p q Z)ᴴ * toMatrix p q Z
  let g₀ (Z : Euc (Fin p × Fin q)) : ℝ := (vᴴ * (RL Z)⁻¹ * v * (RR Z)⁻¹).trace.re
  have hev : (fun Z ↦ (LF (matrixPotential p q) Z V V).re) =ᶠ[𝓝 (0 : Euc (Fin p × Fin q))] g₀ := by
    filter_upwards [(isOpen_matrixBall p q).mem_nhds (zero_mem_matrixBall p q)] with Z hZ
    obtain ⟨hDL_H, hDR_H, hDL_sq, hDR_sq, -, -, -, -, -, -⟩ := defect_props hZ
    let DL := CFC.sqrt (RL Z); let DR := CFC.sqrt (RR Z)
    have hDL_inv_H : DL⁻¹ᴴ = DL⁻¹ := by rw [conjTranspose_nonsing_inv, hDL_H.eq]
    have hDR_inv_H : DR⁻¹ᴴ = DR⁻¹ := by rw [conjTranspose_nonsing_inv, hDR_H.eq]
    have hDL_inv_sq : DL⁻¹ * DL⁻¹ = (RL Z)⁻¹ := by
      dsimp only [RL]; rw [← hDL_sq, Matrix.mul_inv_rev]
    have hDR_inv_sq : DR⁻¹ * DR⁻¹ = (RR Z)⁻¹ := by
      dsimp only [RR]; rw [← hDR_sq, Matrix.mul_inv_rev]
    have hLF : (LF (matrixPotential p q) Z V V).re =
        ‖fderiv ℂ (matrixMobius p q Z) Z V‖ ^ 2 := by
      rw [← leviForm_matrixPotential_matrixMobius hZ hZ V V, matrixMobius_self,
        leviForm_matrixPotential_zero, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← ofReal_pow, ofReal_re]
    have hnorm : ‖fderiv ℂ (matrixMobius p q Z) Z V‖ ^ 2 = g₀ Z := by
      have htr := congrArg Complex.re
        (trace_conjTranspose_mul_toMatrix_self p q (fderiv ℂ (matrixMobius p q Z) Z V))
      rw [ofReal_re, toMatrix_fderiv_matrixMobius_self hZ V] at htr
      rw [← htr]; congr 1
      have h1 : (-(DL⁻¹ * v * DR⁻¹))ᴴ * -(DL⁻¹ * v * DR⁻¹) =
          DR⁻¹ * (vᴴ * (RL Z)⁻¹ * v * DR⁻¹) := by
        simp only [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          conjTranspose_mul, hDL_inv_H, hDR_inv_H, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc DL⁻¹ DL⁻¹, hDL_inv_sq]
      rw [h1, trace_mul_comm, Matrix.mul_assoc, hDR_inv_sq]
    exact hLF.trans hnorm
  have hRL_cd (i j : Fin p) : ContDiffAt ℝ 2 (fun Z ↦ RL Z i j) 0 := by
    simp only [RL, Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, toMatrix_apply,
      Complex.star_def]
    exact contDiffAt_const.sub (ContDiffAt.sum fun k _ ↦
      ((eucProj p q (i, k)).contDiff.restrict_scalars ℝ).contDiffAt.mul
        (conjCLE.contDiff.comp ((eucProj p q (j, k)).contDiff.restrict_scalars ℝ)).contDiffAt)
  have hRR_cd (i j : Fin q) : ContDiffAt ℝ 2 (fun Z ↦ RR Z i j) 0 := by
    simp only [RR, Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, toMatrix_apply,
      Complex.star_def]
    exact contDiffAt_const.sub (ContDiffAt.sum fun k _ ↦
      (conjCLE.contDiff.comp ((eucProj p q (k, i)).contDiff.restrict_scalars ℝ)).contDiffAt.mul
        ((eucProj p q (k, j)).contDiff.restrict_scalars ℝ).contDiffAt)
  have hg₀_cd : ContDiffAt ℝ 2 g₀ 0 := by
    have hRLi := contDiffAt_inv_matrix hRL_cd (by simp [RL])
    have hRRi := contDiffAt_inv_matrix hRR_cd (by simp [RR])
    have hm1 := contDiffAt_mul_matrix (F := fun _ : Euc (Fin p × Fin q) ↦ vᴴ)
      (fun _ _ ↦ contDiffAt_const) hRLi
    have hm2 := contDiffAt_mul_matrix (G := fun _ ↦ v) hm1 (fun _ _ ↦ contDiffAt_const)
    exact contDiffAt_trace_re (contDiffAt_mul_matrix hm2 hRRi)
  let P (W : Euc (Fin p × Fin q)) : Matrix (Fin p) (Fin p) ℂ :=
    toMatrix p q W * (toMatrix p q W)ᴴ
  let Q (W : Euc (Fin p × Fin q)) : Matrix (Fin q) (Fin q) ℂ :=
    (toMatrix p q W)ᴴ * toMatrix p q W
  let Φ (W : Euc (Fin p × Fin q)) (s : ℝ) : ℝ :=
    (vᴴ * (1 - (s : ℂ) • P W)⁻¹ * v * (1 - (s : ℂ) • Q W)⁻¹).trace.re
  have hray (W : Euc (Fin p × Fin q)) (t : ℝ) : g₀ (t • W) = Φ W (t ^ 2) := by
    have hRL_t : RL (t • W) = 1 - ((t ^ 2 : ℝ) : ℂ) • P W := by
      simp [RL, P, ← coe_smul, map_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← ofReal_mul, sq]
    have hRR_t : RR (t • W) = 1 - ((t ^ 2 : ℝ) : ℂ) • Q W := by
      simp [RR, Q, ← coe_smul, map_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← ofReal_mul, sq]
    simp only [g₀, Φ, hRL_t, hRR_t]
  have hΦ_props (W : Euc (Fin p × Fin q)) :
      ContDiffAt ℝ 2 (Φ W) 0 ∧
        HasDerivAt (Φ W) (inner ℂ V ((matrixJordanTriple p q).triple W W V)).re 0 := by
    have hsc : ContDiff ℝ ⊤ (Complex.ofReal : ℝ → ℂ) := ofRealCLM.contDiff
    have hP_cd (i j : Fin p) : ContDiffAt ℝ 2 (fun s : ℝ ↦ (1 - (s : ℂ) • P W) i j) 0 := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact contDiffAt_const.sub ((hsc.contDiffAt.of_le (by simp)).mul contDiffAt_const)
    have hQ_cd (i j : Fin q) : ContDiffAt ℝ 2 (fun s : ℝ ↦ (1 - (s : ℂ) • Q W) i j) 0 := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact contDiffAt_const.sub ((hsc.contDiffAt.of_le (by simp)).mul contDiffAt_const)
    have hPi := contDiffAt_inv_matrix hP_cd (by simp)
    have hQi := contDiffAt_inv_matrix hQ_cd (by simp)
    have hm1 := contDiffAt_mul_matrix (F := fun _ : ℝ ↦ vᴴ) (fun _ _ ↦ contDiffAt_const) hPi
    have hm2 := contDiffAt_mul_matrix (G := fun _ : ℝ ↦ v) hm1 (fun _ _ ↦ contDiffAt_const)
    have hm3 := contDiffAt_mul_matrix hm2 hQi
    have hΦ_cd : ContDiffAt ℝ 2 (Φ W) 0 := contDiffAt_trace_re hm3
    let R₁ (s : ℝ) := (1 - (s : ℂ) • P W)⁻¹; let R₂ (s : ℝ) := (1 - (s : ℂ) • Q W)⁻¹
    let K (s : ℝ) : ℝ :=
      (vᴴ * (P W * R₁ s) * v + vᴴ * v * (Q W * R₂ s) +
        (s : ℂ) • (vᴴ * (P W * R₁ s) * v * (Q W * R₂ s))).trace.re
    have hK_cd : ContDiffAt ℝ 2 K 0 := by
      have hp1 := contDiffAt_mul_matrix (F := fun _ : ℝ ↦ P W) (fun _ _ ↦ contDiffAt_const) hPi
      have hp2 := contDiffAt_mul_matrix (F := fun _ : ℝ ↦ vᴴ) (fun _ _ ↦ contDiffAt_const) hp1
      have hp3 := contDiffAt_mul_matrix (G := fun _ : ℝ ↦ v) hp2 (fun _ _ ↦ contDiffAt_const)
      have hq1 := contDiffAt_mul_matrix (F := fun _ : ℝ ↦ Q W) (fun _ _ ↦ contDiffAt_const) hQi
      have hq2 := contDiffAt_mul_matrix (F := fun _ : ℝ ↦ vᴴ * v) (fun _ _ ↦ contDiffAt_const) hq1
      have hpq := contDiffAt_mul_matrix hp3 hq1
      refine contDiffAt_trace_re fun i j ↦ ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((hp3 i j).add (hq2 i j)).add ((hsc.contDiffAt.of_le (by simp)).mul (hpq i j))
    have hdetP : Continuous fun s : ℝ ↦ (1 - (s : ℂ) • P W).det :=
      (contDiff_iff_contDiffAt.mpr fun s₀ ↦ contDiffAt_det_matrix (n := 1) fun i j ↦ by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        exact contDiffAt_const.sub
          ((hsc.contDiffAt.of_le (by simp)).mul contDiffAt_const)).continuous
    have hdetQ : Continuous fun s : ℝ ↦ (1 - (s : ℂ) • Q W).det :=
      (contDiff_iff_contDiffAt.mpr fun s₀ ↦ contDiffAt_det_matrix (n := 1) fun i j ↦ by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        exact contDiffAt_const.sub
          ((hsc.contDiffAt.of_le (by simp)).mul contDiffAt_const)).continuous
    have hev_Φ : Φ W =ᶠ[𝓝 0] fun s ↦ (vᴴ * v).trace.re + s * K s := by
      filter_upwards [(hdetP.tendsto 0).eventually (isOpen_compl_singleton.mem_nhds
        (by simp : (1 - ((0 : ℝ) : ℂ) • P W).det ≠ 0)),
        (hdetQ.tendsto 0).eventually (isOpen_compl_singleton.mem_nhds
        (by simp : (1 - ((0 : ℝ) : ℂ) • Q W).det ≠ 0))] with s hsP hsQ
      have hR₁ : R₁ s = 1 + (s : ℂ) • (P W * R₁ s) := by
        have hm : (1 - (s : ℂ) • P W) * R₁ s = 1 := mul_nonsing_inv _ (Ne.isUnit hsP)
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at hm
        exact eq_add_of_sub_eq hm
      have hR₂ : R₂ s = 1 + (s : ℂ) • (Q W * R₂ s) := by
        have hm : (1 - (s : ℂ) • Q W) * R₂ s = 1 := mul_nonsing_inv _ (Ne.isUnit hsQ)
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at hm
        exact eq_add_of_sub_eq hm
      have hexp : vᴴ * R₁ s * v * R₂ s = vᴴ * v + (s : ℂ) •
          (vᴴ * (P W * R₁ s) * v + vᴴ * v * (Q W * R₂ s) +
            (s : ℂ) • (vᴴ * (P W * R₁ s) * v * (Q W * R₂ s))) := by
        conv_lhs => rw [hR₁, hR₂]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
          Matrix.smul_mul, smul_add, smul_smul, Matrix.mul_assoc]
        abel
      dsimp only [Φ, K]
      change (vᴴ * R₁ s * v * R₂ s).trace.re = _
      rw [hexp, trace_add, Matrix.trace_smul, add_re, smul_eq_mul, re_ofReal_mul]
    have hK0 : K 0 = (inner ℂ V ((matrixJordanTriple p q).triple W W V)).re := by
      have hR₁0 : R₁ 0 = 1 := by simp [R₁, show (1 : Matrix (Fin p) (Fin p) ℂ)⁻¹ = 1 by simp]
      have hR₂0 : R₂ 0 = 1 := by simp [R₂, show (1 : Matrix (Fin q) (Fin q) ℂ)⁻¹ = 1 by simp]
      dsimp only [K]; rw [hR₁0, hR₂0, ofReal_zero, zero_smul, add_zero, Matrix.mul_one,
        Matrix.mul_one, inner_eq_trace_conjTranspose_mul_toMatrix,
        toMatrix_matrixJordanTriple_triple]
      simp [v, P, Q, Matrix.mul_add, Matrix.mul_assoc]
    exact ⟨hΦ_cd, hK0 ▸ hasDerivAt_const_add_mul hK_cd.continuousAt hev_Φ⟩
  rw [TauCeti.leviForm_congr_of_eventuallyEq hev,
    re_lf_ray_sq hg₀_cd (fun W ↦ (hΦ_props W).1) (fun W ↦ (hΦ_props W).2) hray]
  have hIU : (matrixJordanTriple p q).triple (I • U) (I • U) V =
      (matrixJordanTriple p q).triple U U V := by
    simp [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_smul]
  rw [hIU]; ring
end PotapovHuaMobius
end Complex
end
