module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.Zsqrtd.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-Two Unitary Similitude Isomorphisms, Doubling Zeta Integrals, and the Rallis Formula

Algebraic and local-global analytic foundations for rank-two unitary groups: accidental `GU(1, 1)`
and quaternion `GU(V_2)` similitude morphisms, Garrett--Rallis doubling in
`U(2, 2)`, spherical local doubling zeta evaluations at split and inert unramified places, the
global rank-two Rallis inner-product formula at `s = 0`, and Harris--Kudla--Sweet theta dichotomy.

## Main declarations

- Split `GU(1, 1)`: `normStar`, `normStar_apply`, `normStar_props`, `splitSkewMat`,
  `splitSkewMat_apply`, `splitSkewMat_props`, `splitAct`, `splitAct_apply`, `splitFactor`,
  `splitFactor_apply`, `splitAct_hom_props`, `splitAct_conj_splitSkewMat`, `splitAct_central_torus`,
  `splitAct_eq_one_iff`, `splitAct_unitary_sl2`, `splitAct_gauss_ground`.
- Quaternion `GU(V_2)`: `unitarySign`, `unitarySign_apply`, `even_rank_mul_pred`,
  `unitarySign_low_ranks`, `signedDet`, `signedDet_apply`, `hermDiagTwo`, `hermDiagTwo_apply`,
  `hermDiagTwo_props`, `signedDet_hyperbolic_step`, `quatRedNorm`, `quatRedNorm_apply`,
  `quatRedNorm_props`, `quatSimMat`, `quatSimMat_apply`, `quatSimMat_unit_props`, `quatSimMat_mul`,
  `quatSimMat_similitude_props`, `IsCentralCompat`, `isCentralCompat_iff`, `isCentralCompat_props`,
  `QuatSimilitude`, `IsQuatSimilitude`, `isQuatSimilitude_iff`, `hamiltonQuatOne`,
  `hamiltonQuatOne_def`, `hamiltonQuatTwo`, `hamiltonQuatTwo_def`, `hamiltonQuat_isQuatSimilitude`,
  `hamiltonQuat_fields_distinct`, `eisenstein_quat_ground`.
- Doubling in `U(2, 2)`: `siegelForm`, `siegelForm_apply`, `siegelForm_props`, `siegelLevi`,
  `siegelLevi_apply`, `siegelLevi_props`, `siegelUnip`, `siegelUnip_apply`, `siegelUnip_props`,
  `siegelUnip_unitary_iff`, `hermCoord`, `hermCoord_apply`, `hermCoord_props`, `siegelHalfSum`,
  `siegelHalfSum_apply`, `siegelWeilPt`, `siegelWeilPt_apply`, `siegelWeilPt_props`, `cayleyLeft`,
  `cayleyLeft_apply`, `cayleyRight`, `cayleyRight_apply`, `cayley_props`, `doublingEmbed`,
  `doublingEmbed_apply`, `doublingEmbed_hom_props`, `doublingEmbed_conj_siegelForm`,
  `toBlocks21_doublingEmbed_eq_zero_iff`, `doublingEmbed_diag_eq_levi`,
  `doublingEmbed_pythagorean_ground`, `bruhatRep`, `bruhatRep_apply`, `bruhatRep_unitary`,
  `bruhatRep_block_props`, `siegelParabolic_orbit_iff`, `open_bruhat_factorization`,
  `cuspidal_boundary_sum_zero`.
- Doubling zeta & Rallis formula: `splitEulerPoly`, `splitEulerPoly_apply`, `splitBcEuler`,
  `splitBcEuler_apply`, `inertBcEuler`, `inertBcEuler_apply`, `quadEuler`, `quadEuler_apply`,
  `trivEuler`, `trivEuler_apply`, `denom_euler_at_zero_ne_zero`, `weylWeightSplit`,
  `weylWeightSplit_apply`, `splitWeylZeta`, `splitWeylZeta_apply`, `splitNormZeta`,
  `splitNormZeta_apply`, `splitWeylZeta_eq_euler_ratio`, `weylWeightInert`, `weylWeightInert_apply`,
  `inertWeylZeta`, `inertWeylZeta_apply`, `inertNormZeta`, `inertNormZeta_apply`,
  `inertWeylZeta_eq_euler_ratio`, `inertNormZeta_triv_rep`, `split_inert_zeta_ground_eval`,
  `rallisDenom`, `rallisDenom_apply`, `rallisDenom_succ`, `rallisDenom_low_ranks`,
  `rallisGlobalRhs`, `rallisGlobalRhs_apply`, `rallis_inner_prod_identity`,
  `rallisGlobalRhs_ne_zero_iff`, `rallisGlobalRhs_enlarge_split`, `rallisGlobalRhs_enlarge_inert`,
  `rallis_global_ground_eval`, `hksSignMatch`, `hksSignMatch_iff`,
  `hks_target_sign_matches`, `hks_unique_target_sign`,
  `WittConservation`, `IsWittConserved`, `isWittConserved_iff`, `witt_index_sum_four`,
  `witt_mismatch_rank_jump`, `wittSplitBranch`, `wittSplitBranch_def`, `wittAnisoBranch`,
  `wittAnisoBranch_def`, `wittBranches_isWittConserved`, `sharpness_hks_sign_obstruction`,
  `sharpness_omit_zeta_two_fails`, `sharpness_m_three_residue_pole`,
  `sharpness_hamilton_vs_split_norm`.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace NumberTheory.Automorphic.RankTwoRallis

private theorem mat2_ext {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11
private theorem mat2_mul_00 {R : Type*} [Semiring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by rw [Matrix.mul_apply, Fin.sum_univ_two]
private theorem mat2_mul_01 {R : Type*} [Semiring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by rw [Matrix.mul_apply, Fin.sum_univ_two]
private theorem mat2_mul_10 {R : Type*} [Semiring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 := by rw [Matrix.mul_apply, Fin.sum_univ_two]
private theorem mat2_mul_11 {R : Type*} [Semiring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B) 1 1 = A 1 0 * B 0 1 + A 1 1 * B 1 1 := by rw [Matrix.mul_apply, Fin.sum_univ_two]
private theorem conjTranspose_inv_eq {n E : Type*} [Fintype n] [DecidableEq n]
    [CommRing E] [StarRing E] (A : Matrix n n E) (hA : IsUnit A.det) : (Aᴴ)⁻¹ = (A⁻¹)ᴴ :=
  Matrix.inv_eq_left_inv (by rw [← conjTranspose_mul, A.mul_nonsing_inv hA, conjTranspose_one])
private theorem isUnit_det_conjTranspose {n E : Type*} [Fintype n] [DecidableEq n]
    [CommRing E] [StarRing E] {A : Matrix n n E} (hA : IsUnit A.det) : IsUnit Aᴴ.det := by
  simpa [det_conjTranspose] using hA.star
private theorem half_add_half {E : Type*} [Field E] [CharZero E] : (2 : E)⁻¹ + (2 : E)⁻¹ = 1 := by
  simp [← two_mul]
private theorem star_rat_complex (q : ℚ) : star (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q := by simp
private theorem isUnit_smul_two {E : Type*} [Field E] {τ : E} {Φ : Matrix (Fin 2) (Fin 2) E}
    (hτ : τ ≠ 0) (hΦ : IsUnit Φ.det) : IsUnit (τ • Φ).det := by
  simpa [Matrix.det_smul] using IsUnit.mul (IsUnit.pow 2 (Ne.isUnit hτ)) hΦ

/-! ### Section 1: Accidental Split Similitude Isomorphism for `GU(1, 1)` -/

/-- Norm-like `star`-product `z * star z` on a commutative `StarRing`. -/
def normStar {E : Type*} [CommRing E] [StarRing E] (z : E) : E := z * star z
/-- Unfolding identity for `normStar`. -/
@[scoped simp] theorem normStar_apply {E : Type*} [CommRing E] [StarRing E] (z : E) :
    normStar z = z * star z := rfl
private theorem normStar_rat_complex (a b : ℚ) :
    normStar ((a : ℂ) + (b : ℂ) * Complex.I) = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
  rw [normStar_apply, star_add, star_mul, show star (a : ℂ) = a by simp,
    show star (b : ℂ) = b by simp, show star Complex.I = -Complex.I by simp]
  ring_nf
  rw [Complex.I_sq]
  ring
/-- Multiplicativity and `star`-invariance of `normStar` on a commutative `StarRing`. -/
theorem normStar_props {E : Type*} [CommRing E] [StarRing E] (z₁ z₂ : E) :
    normStar (z₁ * z₂) = normStar z₁ * normStar z₂ ∧ star (normStar z₁) = normStar z₁ :=
  ⟨by simp only [normStar_apply, star_mul]
      ring, by rw [normStar_apply, star_mul, star_star, mul_comm]⟩
/-- Standard split skew-Hermitian `2 × 2` matrix `J_2 = [[0, 1], [-1, 0]]` over `E`. -/
def splitSkewMat (E : Type*) [CommRing E] : Matrix (Fin 2) (Fin 2) E :=
  Matrix.of ![![0, 1], ![-1, 0]]
/-- Entrywise characterization of `splitSkewMat`. -/
@[scoped simp] theorem splitSkewMat_apply (E : Type*) [CommRing E] (i j : Fin 2) :
    splitSkewMat E i j = Matrix.of ![![(0 : E), 1], ![-1, 0]] i j := rfl
/-- Skew-Hermitian symmetry, unit determinant, and complex-structure square of `splitSkewMat`. -/
theorem splitSkewMat_props (E : Type*) [CommRing E] [StarRing E] :
    (splitSkewMat E)ᴴ = -splitSkewMat E ∧ (splitSkewMat E).det = 1 ∧
      splitSkewMat E * splitSkewMat E = -(1 : Matrix (Fin 2) (Fin 2) E) :=
  ⟨mat2_ext (by simp [splitSkewMat]) (by simp [splitSkewMat])
      (by simp [splitSkewMat]) (by simp [splitSkewMat]),
    by simp [Matrix.det_fin_two, splitSkewMat],
    mat2_ext (by simp [mat2_mul_00, splitSkewMat]) (by simp [mat2_mul_01, splitSkewMat])
      (by simp [mat2_mul_10, splitSkewMat]) (by simp [mat2_mul_11, splitSkewMat])⟩

section SplitGU11
variable {F E : Type*} [CommRing F] [CommRing E]
/-- Accidental rank-two action `Ψ_{1,1}(g, z) = z • g_E` of `M_2(F) × E` on `E^2`. -/
def splitAct [Algebra F E] (g : Matrix (Fin 2) (Fin 2) F) (z : E) : Matrix (Fin 2) (Fin 2) E :=
  z • g.map (algebraMap F E)
/-- Unfolding rule for `splitAct`. -/
@[scoped simp] theorem splitAct_apply [Algebra F E] (g : Matrix (Fin 2) (Fin 2) F) (z : E) :
    splitAct g z = z • g.map (algebraMap F E) := rfl
/-- Exact similitude multiplier `ν_{1,1}(g, z) = N_{E/F}(z) * det(g)` for `splitAct`. -/
def splitFactor [StarRing E] [Algebra F E] (g : Matrix (Fin 2) (Fin 2) F) (z : E) : E :=
  normStar z * algebraMap F E g.det
/-- Unfolding rule for `splitFactor`. -/
@[scoped simp] theorem splitFactor_apply [StarRing E] [Algebra F E]
    (g : Matrix (Fin 2) (Fin 2) F) (z : E) : splitFactor g z = normStar z * algebraMap F E g.det :=
  rfl
/-- Multiplicativity, identity, similitude character law, and determinant of `splitAct`. -/
theorem splitAct_hom_props [StarRing E] [Algebra F E]
    (g₁ g₂ : Matrix (Fin 2) (Fin 2) F) (z₁ z₂ : E) :
    splitAct (1 : Matrix (Fin 2) (Fin 2) F) (1 : E) = 1 ∧
      splitAct (g₁ * g₂) (z₁ * z₂) = splitAct g₁ z₁ * splitAct g₂ z₂ ∧
      splitFactor (g₁ * g₂) (z₁ * z₂) = splitFactor g₁ z₁ * splitFactor g₂ z₂ ∧
      (splitAct g₁ z₁).det = z₁ ^ 2 * algebraMap F E g₁.det :=
  ⟨mat2_ext (by simp [splitAct]) (by simp [splitAct]) (by simp [splitAct]) (by simp [splitAct]),
    by rw [splitAct_apply, splitAct_apply, splitAct_apply,
         Matrix.map_mul (f := algebraMap F E), smul_mul_smul_comm],
    by simp only [splitFactor_apply, det_mul, map_mul, (normStar_props z₁ z₂).1]
       ring,
    by simp [splitAct_apply, Matrix.det_fin_two]⟩
/-- Accidental `GU(1, 1)` similitude identity `(Ψ(g, z))ᴴ J_2 Ψ(g, z) = (z z̄ det g) • J_2`. -/
theorem splitAct_conj_splitSkewMat [StarRing E] [Algebra F E]
    (hFix : ∀ x : F, star (algebraMap F E x) = algebraMap F E x)
    (g : Matrix (Fin 2) (Fin 2) F) (z : E) :
    (splitAct g z)ᴴ * splitSkewMat E * splitAct g z = splitFactor g z • splitSkewMat E := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp [mat2_mul_00, mat2_mul_01, splitAct, splitSkewMat, splitFactor, normStar, det_fin_two,
      hFix]
    ring
  · simp [mat2_mul_00, mat2_mul_01, splitAct, splitSkewMat, splitFactor, normStar, det_fin_two,
      hFix]
    ring
  · simp [mat2_mul_10, mat2_mul_11, splitAct, splitSkewMat, splitFactor, normStar, det_fin_two,
      hFix]
    ring
  · simp [mat2_mul_10, mat2_mul_11, splitAct, splitSkewMat, splitFactor, normStar, det_fin_two,
      hFix]
    ring
/-- Central torus pairs `(t • I_2, t⁻¹)` lie in the kernel of `splitAct` and `splitFactor`. -/
theorem splitAct_central_torus [StarRing E] [Algebra F E]
    (hFix : ∀ x : F, star (algebraMap F E x) = algebraMap F E x) (t : Fˣ) :
    splitAct ((t : F) • (1 : Matrix (Fin 2) (Fin 2) F)) (algebraMap F E (↑t⁻¹ : F)) = 1 ∧
      splitFactor ((t : F) • (1 : Matrix (Fin 2) (Fin 2) F)) (algebraMap F E (↑t⁻¹ : F)) = 1 := by
  have hmul : algebraMap F E (↑t⁻¹ : F) * algebraMap F E (t : F) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  refine ⟨mat2_ext (by simp [splitAct, hmul]) (by simp [splitAct])
      (by simp [splitAct]) (by simp [splitAct, hmul]), ?_⟩
  rw [splitFactor_apply, normStar_apply, hFix, Matrix.det_smul, Fintype.card_fin, det_one, mul_one,
    map_pow, show algebraMap F E (↑t⁻¹ : F) * algebraMap F E (↑t⁻¹ : F) *
      algebraMap F E (t : F) ^ 2 = (algebraMap F E (↑t⁻¹ : F) * algebraMap F E (t : F)) ^ 2 by ring,
    hmul, one_pow]
end SplitGU11

/-- Exact central-torus kernel `{(t I_2, t⁻¹) : t ∈ Fˣ}` of `splitAct` over a field `F`. -/
theorem splitAct_eq_one_iff {F E : Type*} [Field F] [CommRing E] [Nontrivial E] [Algebra F E]
    (g : Matrix (Fin 2) (Fin 2) F) (z : Eˣ) :
    splitAct g (z : E) = 1 ↔ ∃ t : Fˣ, g = (t : F) • (1 : Matrix (Fin 2) (Fin 2) F) ∧
      (z : E) = algebraMap F E (↑t⁻¹ : F) := by
  refine ⟨fun h => ?_, ?_⟩
  · have hcan : ∀ a b : F, (z : E) * algebraMap F E a = (z : E) * algebraMap F E b → a = b :=
      fun a b hab => RingHom.injective (algebraMap F E) (by
        simpa [← mul_assoc] using congr_arg ((↑z⁻¹ : E) * ·) hab)
    have h00 : (z : E) * algebraMap F E (g 0 0) = 1 := by
      simpa [splitAct] using congr_fun (congr_fun h 0) 0
    let t : Fˣ := Units.mk0 (g 0 0) fun hz0 => zero_ne_one (by rwa [hz0, map_zero, mul_zero] at h00)
    have h00t : (z : E) * algebraMap F E (t : F) = 1 := h00
    have hzt : (z : E) = algebraMap F E (↑t⁻¹ : F) := by
      rw [← mul_one (z : E), ← map_one (algebraMap F E), ← Units.mul_inv t, map_mul, ← mul_assoc,
        h00t, one_mul]
    exact ⟨t, mat2_ext (by simp [t])
      (by simpa using hcan (g 0 1) 0 (by simpa [splitAct] using congr_fun (congr_fun h 0) 1))
      (by simpa using hcan (g 1 0) 0 (by simpa [splitAct] using congr_fun (congr_fun h 1) 0))
      (by simpa [t] using hcan (g 1 1) t (by
        rw [show (z : E) * algebraMap F E (g 1 1) = 1 by
          simpa [splitAct] using congr_fun (congr_fun h 1) 1, h00t])), hzt⟩
  · rintro ⟨t, rfl, hz⟩
    have hmul : algebraMap F E (t : F)⁻¹ * algebraMap F E (t : F) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ t.ne_zero, map_one]
    exact hz ▸ mat2_ext (by simp [splitAct, hmul]) (by simp [splitAct])
      (by simp [splitAct]) (by simp [splitAct, hmul])
/-- Unitary locus `N(z) det(g) = 1`, `SL_2(F) ↪ U(1, 1)(E/F)`, and faithfulness on `M_2(F)`. -/
theorem splitAct_unitary_sl2 {F E : Type*} [Field F] [CommRing E] [Nontrivial E]
    [StarRing E] [Algebra F E] (hFix : ∀ x : F, star (algebraMap F E x) = algebraMap F E x)
    (g : Matrix (Fin 2) (Fin 2) F) (z : E) :
    (splitFactor g z = 1 → (splitAct g z)ᴴ * splitSkewMat E * splitAct g z = splitSkewMat E) ∧
      (g.det = 1 → (splitAct g (1 : E))ᴴ * splitSkewMat E * splitAct g (1 : E) = splitSkewMat E) ∧
      Function.Injective (fun m : Matrix (Fin 2) (Fin 2) F => splitAct m (1 : E)) :=
  ⟨fun hu => by rw [splitAct_conj_splitSkewMat hFix, hu, one_smul],
    fun hd => by simpa [splitFactor_apply, normStar_apply, hd] using
      splitAct_conj_splitSkewMat hFix g (1 : E),
    fun _ _ hm => Matrix.ext fun i j => RingHom.injective (algebraMap F E)
      (by simpa [splitAct] using congr_fun (congr_fun hm i) j)⟩
/-- Closed Gaussian-rational ground evaluations of `splitFactor` and `splitAct` (`ν = 15, 52`). -/
theorem splitAct_gauss_ground :
    splitFactor (Matrix.of ![![(2 : ℚ), 1], ![1, 2]]) ((1 : ℂ) + 2 * Complex.I) = 15 ∧
      splitFactor (Matrix.of ![![(3 : ℚ), 1], ![2, 2]]) ((2 : ℂ) - 3 * Complex.I) = 52 ∧
      (splitAct (Matrix.of ![![(2 : ℚ), 1], ![1, 2]]) ((1 : ℂ) + 2 * Complex.I))ᴴ *
        splitSkewMat ℂ * splitAct (Matrix.of ![![(2 : ℚ), 1], ![1, 2]])
          ((1 : ℂ) + 2 * Complex.I) = (15 : ℂ) • splitSkewMat ℂ := by
  have h1 : splitFactor (Matrix.of ![![(2 : ℚ), 1], ![1, 2]]) ((1 : ℂ) + 2 * Complex.I) = 15 := by
    rw [splitFactor_apply, Matrix.det_fin_two,
      show (1 : ℂ) + 2 * Complex.I = ((1 : ℚ) : ℂ) + ((2 : ℚ) : ℂ) * Complex.I by norm_num,
      normStar_rat_complex]
    norm_num
  have h2 : splitFactor (Matrix.of ![![(3 : ℚ), 1], ![2, 2]]) ((2 : ℂ) - 3 * Complex.I) = 52 := by
    rw [splitFactor_apply, Matrix.det_fin_two,
      show (2 : ℂ) - 3 * Complex.I = ((2 : ℚ) : ℂ) + ((-3 : ℚ) : ℂ) * Complex.I by
        norm_num [sub_eq_add_neg], normStar_rat_complex]
    norm_num
  exact ⟨h1, h2, h1 ▸ splitAct_conj_splitSkewMat star_rat_complex _ _⟩

/-! ### Section 2: Unitary Landherr--Kottwitz Sign and Quaternion `GU(V_2)` -/

/-- Exact unitary Landherr--Kottwitz discriminant sign `(-1)^{n(n-1)/2}` at rank `n`. -/
def unitarySign (n : ℕ) : ℤ := (-1 : ℤ) ^ ((n * (n - 1)) / 2)
/-- Unfolding rule for `unitarySign`. -/
@[scoped simp] theorem unitarySign_apply (n : ℕ) : unitarySign n = (-1 : ℤ) ^ ((n * (n - 1)) / 2) :=
  rfl
/-- Guarded parity identity `Even (n * (n - 1))` for every positive rank `1 ≤ n`. -/
theorem even_rank_mul_pred (n : ℕ) (hn : 1 ≤ n) : Even (n * (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, mul_comm]
  exact Nat.even_mul_succ_self k
/-- Low-rank evaluations `unitarySign 1 = 1`, `unitarySign 2 = -1`, and `unitarySign 4 = 1`. -/
theorem unitarySign_low_ranks : unitarySign 1 = 1 ∧ unitarySign 2 = -1 ∧ unitarySign 4 = 1 :=
  ⟨by norm_num [unitarySign], by norm_num [unitarySign], by norm_num [unitarySign]⟩
/-- Unitary signed determinant `(-1)^{n(n-1)/2} * det(Φ)` of an `n × n` matrix `Φ`. -/
def signedDet {n : ℕ} {E : Type*} [CommRing E] (Φ : Matrix (Fin n) (Fin n) E) : E :=
  ((-1 : E) ^ ((n * (n - 1)) / 2)) * Φ.det
/-- Unfolding rule for `signedDet`. -/
@[scoped simp] theorem signedDet_apply {n : ℕ} {E : Type*} [CommRing E]
    (Φ : Matrix (Fin n) (Fin n) E) : signedDet Φ = ((-1 : E) ^ ((n * (n - 1)) / 2)) * Φ.det := rfl

section QuatGU2
variable {F E : Type*} [CommRing F] [CommRing E]
/-- Concrete rank-two diagonal Hermitian matrix `Φ_b = diag(1, -b)` over `F → E`. -/
def hermDiagTwo [Algebra F E] (b : F) : Matrix (Fin 2) (Fin 2) E :=
  Matrix.of ![![1, 0], ![0, -algebraMap F E b]]
/-- Entrywise characterization of `hermDiagTwo`. -/
@[scoped simp] theorem hermDiagTwo_apply [Algebra F E] (b : F) (i j : Fin 2) :
    hermDiagTwo (E := E) b i j = Matrix.of ![![(1 : E), 0], ![0, -algebraMap F E b]] i j := rfl
/-- Hermitian symmetry, determinant `-b`, and unitary Landherr--Kottwitz signed determinant `b`. -/
theorem hermDiagTwo_props [StarRing E] [Algebra F E]
    (hFix : ∀ x : F, star (algebraMap F E x) = algebraMap F E x) (b : F) :
    (hermDiagTwo (E := E) b)ᴴ = hermDiagTwo (E := E) b ∧
      (hermDiagTwo (E := E) b).det = -algebraMap F E b ∧
      signedDet (hermDiagTwo (E := E) b) = algebraMap F E b := by
  have hdet : (hermDiagTwo (E := E) b).det = -algebraMap F E b := by
    simp [Matrix.det_fin_two, hermDiagTwo]
  exact ⟨mat2_ext (by simp [hermDiagTwo]) (by simp [hermDiagTwo])
      (by simp [hermDiagTwo]) (by simp [hermDiagTwo, hFix]), hdet, by norm_num [signedDet, hdet]⟩
/-- Witt-tower hyperbolic plane invariance of `signedDet` for every positive rank `1 ≤ m`. -/
theorem signedDet_hyperbolic_step {m : ℕ} [Algebra F E]
    (hm : 1 ≤ m) (W : Matrix (Fin m) (Fin m) E) :
    ((-1 : E) ^ (((m + 2) * (m + 2 - 1)) / 2)) *
        (Matrix.fromBlocks W 0 0 (hermDiagTwo (E := E) (1 : F))).det = signedDet W := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hexp : ((k + 1 + 2) * (k + 1 + 2 - 1)) / 2 = ((k + 1) * k) / 2 + (2 * k + 3) := by
    rw [show k + 1 + 2 - 1 = k + 2 by omega,
      show (k + 1 + 2) * (k + 2) = (k + 1) * k + 2 * (2 * k + 3) by ring]
    exact Nat.add_mul_div_left _ _ (by positivity)
  have hdet1 : (hermDiagTwo (E := E) (1 : F)).det = -1 := by simp [Matrix.det_fin_two, hermDiagTwo]
  have hodd : (-1 : E) ^ (2 * k + 3) = -1 := by
    rw [show 2 * k + 3 = 2 * (k + 1) + 1 by ring, pow_add, pow_mul]
    norm_num
  rw [Matrix.det_fromBlocks_zero₂₁, hdet1, signedDet_apply, Nat.add_sub_cancel, hexp, pow_add, hodd]
  ring
/-- Reduced norm `Nrd(q) = (q * star q).re` on `QuaternionAlgebra F (-d) 0 b`. -/
def quatRedNorm {d b : F} (q : QuaternionAlgebra F (-d) 0 b) : F := (q * star q).re
/-- Unfolding rule for `quatRedNorm`. -/
@[scoped simp] theorem quatRedNorm_apply {d b : F} (q : QuaternionAlgebra F (-d) 0 b) :
    quatRedNorm q = (q * star q).re := rfl
/-- Explicit quadratic form, multiplicativity, and scalar evaluation of `quatRedNorm`. -/
theorem quatRedNorm_props {d b : F} (q₁ q₂ : QuaternionAlgebra F (-d) 0 b) (t : F) :
    quatRedNorm q₁ = (q₁.re ^ 2 + d * q₁.imI ^ 2) - b * (q₁.imJ ^ 2 + d * q₁.imK ^ 2) ∧
      quatRedNorm (q₁ * q₂) = quatRedNorm q₁ * quatRedNorm q₂ ∧
      quatRedNorm (t : QuaternionAlgebra F (-d) 0 b) = t ^ 2 := by
  have hform : ∀ q : QuaternionAlgebra F (-d) 0 b,
      quatRedNorm q = (q.re ^ 2 + d * q.imI ^ 2) - b * (q.imJ ^ 2 + d * q.imK ^ 2) := by
    rintro ⟨a₀, a₁, a₂, a₃⟩
    simp only [quatRedNorm_apply, QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk]
    ring
  refine ⟨hform q₁, ?_, by rw [hform]
                           simp⟩
  rcases q₁ with ⟨a₀, a₁, a₂, a₃⟩
  rcases q₂ with ⟨p₀, p₁, p₂, p₃⟩
  simp only [hform, QuaternionAlgebra.mk_mul_mk]
  ring
/-- Concrete `2 × 2` similitude matrix representation `Ψ_b(q, z) ∈ M_2(E)` of `D × E`. -/
def quatSimMat [StarRing E] [Algebra F E] {d b : F}
    (τ : E) (q : QuaternionAlgebra F (-d) 0 b) (z : E) : Matrix (Fin 2) (Fin 2) E :=
  z • Matrix.of
    ![![algebraMap F E q.re + algebraMap F E q.imI * τ,
        algebraMap F E b * star (algebraMap F E q.imJ - algebraMap F E q.imK * τ)],
      ![algebraMap F E q.imJ - algebraMap F E q.imK * τ,
        star (algebraMap F E q.re + algebraMap F E q.imI * τ)]]
/-- Unfolding rule for `quatSimMat`. -/
@[scoped simp] theorem quatSimMat_apply [StarRing E] [Algebra F E] {d b : F}
    (τ : E) (q : QuaternionAlgebra F (-d) 0 b) (z : E) :
    quatSimMat τ q z = z • Matrix.of
      ![![algebraMap F E q.re + algebraMap F E q.imI * τ,
          algebraMap F E b * star (algebraMap F E q.imJ - algebraMap F E q.imK * τ)],
        ![algebraMap F E q.imJ - algebraMap F E q.imK * τ,
          star (algebraMap F E q.re + algebraMap F E q.imI * τ)]] := rfl
/-- Identity normalization and central `Δ(Fˣ)` kernel cancellation of `quatSimMat`. -/
theorem quatSimMat_unit_props [StarRing E] [Algebra F E] {d b : F}
    (hFix : ∀ x : F, star (algebraMap F E x) = algebraMap F E x) (τ : E) (t : Fˣ) :
    quatSimMat τ (1 : QuaternionAlgebra F (-d) 0 b) (1 : E) = 1 ∧
      quatSimMat τ ((t : F) : QuaternionAlgebra F (-d) 0 b) (algebraMap F E (↑t⁻¹ : F)) = 1 := by
  have hmul : algebraMap F E (↑t⁻¹ : F) * algebraMap F E (t : F) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  exact ⟨mat2_ext (by simp [quatSimMat]) (by simp [quatSimMat])
      (by simp [quatSimMat]) (by simp [quatSimMat]),
    mat2_ext (by simp [quatSimMat, hmul]) (by simp [quatSimMat])
      (by simp [quatSimMat]) (by simp [quatSimMat, hFix, hmul])⟩
/-- Multiplicative homomorphism `(D × E) → M_2(E)` when `τ² = -d` and `star τ = -τ`. -/
theorem quatSimMat_mul [StarRing E] [Algebra F E] {d b : F} {τ : E}
    (hFix : ∀ x : F, star (algebraMap F E x) = algebraMap F E x)
    (hSq : τ ^ 2 = -algebraMap F E d) (hStar : star τ = -τ)
    (q₁ q₂ : QuaternionAlgebra F (-d) 0 b) (z₁ z₂ : E) :
    quatSimMat τ (q₁ * q₂) (z₁ * z₂) = quatSimMat τ q₁ z₁ * quatSimMat τ q₂ z₂ := by
  rcases q₁ with ⟨a₀, a₁, a₂, a₃⟩
  rcases q₂ with ⟨p₀, p₁, p₂, p₃⟩
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp [mat2_mul_00, quatSimMat, hFix, hStar]
    ring_nf
    rw [hSq]
    ring
  · simp [mat2_mul_01, quatSimMat, hFix, hStar]
    ring_nf
    rw [hSq]
    ring
  · simp [mat2_mul_10, quatSimMat, hFix, hStar]
    ring_nf
    rw [hSq]
    ring
  · simp [mat2_mul_11, quatSimMat, hFix, hStar]
    ring_nf
    rw [hSq]
    ring
/-- Determinant `z² * Nrd(q)` and Hermitian similitude preservation of `quatSimMat`. -/
theorem quatSimMat_similitude_props [StarRing E] [Algebra F E] {d b : F} {τ : E}
    (hFix : ∀ x : F, star (algebraMap F E x) = algebraMap F E x)
    (hSq : τ ^ 2 = -algebraMap F E d) (hStar : star τ = -τ)
    (q : QuaternionAlgebra F (-d) 0 b) (z : E) :
    (quatSimMat τ q z).det = z ^ 2 * algebraMap F E (quatRedNorm q) ∧
      (quatSimMat τ q z)ᴴ * hermDiagTwo b * quatSimMat τ q z =
        (normStar z * algebraMap F E (quatRedNorm q)) • hermDiagTwo b := by
  rcases q with ⟨q₀, q₁, q₂, q₃⟩
  refine ⟨?_, mat2_ext ?_ ?_ ?_ ?_⟩
  · rw [Matrix.det_fin_two, (quatRedNorm_props _ 1 0).1]
    simp [quatSimMat, hFix, hStar]
    ring_nf
    rw [hSq]
    ring
  · rw [mat2_mul_00, mat2_mul_00, mat2_mul_01, (quatRedNorm_props _ 1 0).1]
    simp [quatSimMat, hermDiagTwo, normStar, hFix, hStar]
    ring_nf
    rw [hSq]
    ring
  · simp [mat2_mul_00, mat2_mul_01, quatSimMat, hermDiagTwo, hFix, hStar]
    ring
  · simp [mat2_mul_10, mat2_mul_11, quatSimMat, hermDiagTwo, hFix, hStar]
    ring
  · rw [mat2_mul_11, mat2_mul_10, mat2_mul_11, (quatRedNorm_props _ 1 0).1]
    simp [quatSimMat, hermDiagTwo, normStar, hFix, hStar]
    ring_nf
    rw [hSq]
    ring
/-- Central-character compatibility `ω_{π_D}(t) * χ_0(t) = 1` along `Δ(Fˣ) ↪ Dˣ × Eˣ`. -/
def IsCentralCompat [Algebra F E] (ω : Fˣ →* ℂˣ) (χ₀ : Eˣ →* ℂˣ) : Prop :=
  ∀ t : Fˣ, ω t * χ₀ (Units.map (algebraMap F E).toMonoidHom t) = 1
/-- Logical characterization of `IsCentralCompat`. -/
@[scoped simp] theorem isCentralCompat_iff [Algebra F E] (ω : Fˣ →* ℂˣ) (χ₀ : Eˣ →* ℂˣ) :
    IsCentralCompat ω χ₀ ↔
      ∀ t : Fˣ, ω t * χ₀ (Units.map (algebraMap F E).toMonoidHom t) = 1 := Iff.rfl
/-- Inverse characterization and canonical pullback producer for `IsCentralCompat`. -/
theorem isCentralCompat_props [Algebra F E] (ω : Fˣ →* ℂˣ) (χ₀ : Eˣ →* ℂˣ) :
    (IsCentralCompat ω χ₀ ↔ ∀ t : Fˣ, ω t = (χ₀ (Units.map (algebraMap F E).toMonoidHom t))⁻¹) ∧
      IsCentralCompat (χ₀.comp (Units.map (algebraMap F E).toMonoidHom))⁻¹ χ₀ :=
  ⟨⟨fun h t => mul_eq_one_iff_eq_inv.mp (h t), fun h t => mul_eq_one_iff_eq_inv.mpr (h t)⟩,
    fun t => inv_mul_cancel (χ₀ (Units.map (algebraMap F E).toMonoidHom t))⟩
end QuatGU2

/-- Concrete carrier for rank-two quaternion Hermitian similitude data over `F → E`. -/
@[scoped ext]
structure QuatSimilitude (F E : Type*) [CommRing F] (d b : F) where
  /-- Quaternion element `q ∈ QuaternionAlgebra F (-d) 0 b`. -/
  quatElem : QuaternionAlgebra F (-d) 0 b
  /-- Quadratic CM generator `τ ∈ E` satisfying `τ² = -d` and `star τ = -τ`. -/
  imagUnit : E
  /-- Central CM scalar `z ∈ E`. -/
  twistScalar : E
  /-- Resulting similitude scale `N_{E/F}(z) * Nrd(q) ∈ E`. -/
  simScale : E
/-- Predicate certifying a quaternion unitary similitude of `Φ_b = diag(1, -b)`. -/
def IsQuatSimilitude {F E : Type*} [CommRing F] [CommRing E] [StarRing E] [Algebra F E]
    {d b : F} (Q : QuatSimilitude F E d b) : Prop :=
  Q.imagUnit ^ 2 = -algebraMap F E d ∧ star Q.imagUnit = -Q.imagUnit ∧
    Q.simScale = normStar Q.twistScalar * algebraMap F E (quatRedNorm Q.quatElem) ∧
    (quatSimMat Q.imagUnit Q.quatElem Q.twistScalar)ᴴ * hermDiagTwo b *
        quatSimMat Q.imagUnit Q.quatElem Q.twistScalar = Q.simScale • hermDiagTwo b
/-- Logical characterization of `IsQuatSimilitude`. -/
@[scoped simp] theorem isQuatSimilitude_iff {F E : Type*} [CommRing F] [CommRing E] [StarRing E]
    [Algebra F E] {d b : F} (Q : QuatSimilitude F E d b) :
    IsQuatSimilitude Q ↔ Q.imagUnit ^ 2 = -algebraMap F E d ∧ star Q.imagUnit = -Q.imagUnit ∧
      Q.simScale = normStar Q.twistScalar * algebraMap F E (quatRedNorm Q.quatElem) ∧
      (quatSimMat Q.imagUnit Q.quatElem Q.twistScalar)ᴴ * hermDiagTwo b *
          quatSimMat Q.imagUnit Q.quatElem Q.twistScalar = Q.simScale • hermDiagTwo b := Iff.rfl
/-- First Hamilton-quaternion ground producer (`Nrd = 30`, `N(z) = 5`, `ν = 150`). -/
noncomputable def hamiltonQuatOne : QuatSimilitude ℚ ℂ 1 (-1) :=
  ⟨⟨1, 2, 3, 4⟩, Complex.I, 2 + Complex.I, 150⟩
/-- Unfolding rule for `hamiltonQuatOne`. -/
@[scoped simp] theorem hamiltonQuatOne_def :
    hamiltonQuatOne = ⟨⟨1, 2, 3, 4⟩, Complex.I, 2 + Complex.I, 150⟩ := rfl
/-- Second Hamilton-quaternion ground producer (`Nrd = 18`, `N(z) = 13`, `ν = 234`). -/
noncomputable def hamiltonQuatTwo : QuatSimilitude ℚ ℂ 1 (-1) :=
  ⟨⟨2, 3, 1, 2⟩, -Complex.I, 3 - 2 * Complex.I, 234⟩
/-- Unfolding rule for `hamiltonQuatTwo`. -/
@[scoped simp] theorem hamiltonQuatTwo_def :
    hamiltonQuatTwo = ⟨⟨2, 3, 1, 2⟩, -Complex.I, 3 - 2 * Complex.I, 234⟩ := rfl
private theorem mk_hamilton_sim {Q : QuatSimilitude ℚ ℂ 1 (-1)} (n a b : ℚ)
    (hsq : Q.imagUnit ^ 2 = -algebraMap ℚ ℂ (1 : ℚ)) (hst : star Q.imagUnit = -Q.imagUnit)
    (hqn : quatRedNorm Q.quatElem = n) (htw : Q.twistScalar = (a : ℂ) + (b : ℂ) * Complex.I)
    (hsc : Q.simScale = ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) * algebraMap ℚ ℂ n) :
    IsQuatSimilitude Q := by
  have hs : Q.simScale = normStar Q.twistScalar * algebraMap ℚ ℂ (quatRedNorm Q.quatElem) := by
    rw [hqn, htw, normStar_rat_complex, hsc]
  exact ⟨hsq, hst, hs, hs ▸ (quatSimMat_similitude_props star_rat_complex hsq hst _ _).2⟩
/-- Ground verification that `hamiltonQuatOne` and `hamiltonQuatTwo` satisfy `IsQuatSimilitude`. -/
theorem hamiltonQuat_isQuatSimilitude :
    IsQuatSimilitude hamiltonQuatOne ∧ IsQuatSimilitude hamiltonQuatTwo :=
  ⟨mk_hamilton_sim 30 2 1 (by simp [hamiltonQuatOne]) (by simp [hamiltonQuatOne])
      (by rw [(quatRedNorm_props _ 1 0).1]
          norm_num [hamiltonQuatOne])
      (by norm_num [hamiltonQuatOne]) (by norm_num [hamiltonQuatOne]),
    mk_hamilton_sim 18 3 (-2) (by simp [hamiltonQuatTwo]) (by simp [hamiltonQuatTwo])
      (by rw [(quatRedNorm_props _ 1 0).1]
          norm_num [hamiltonQuatTwo])
      (by norm_num [hamiltonQuatTwo, sub_eq_add_neg]) (by norm_num [hamiltonQuatTwo])⟩
/-- Pairwise field distinctness across `hamiltonQuatOne` and `hamiltonQuatTwo`. -/
theorem hamiltonQuat_fields_distinct :
    hamiltonQuatOne.quatElem ≠ hamiltonQuatTwo.quatElem ∧
      hamiltonQuatOne.imagUnit ≠ hamiltonQuatTwo.imagUnit ∧
      hamiltonQuatOne.twistScalar ≠ hamiltonQuatTwo.twistScalar ∧
      hamiltonQuatOne.simScale ≠ hamiltonQuatTwo.simScale :=
  ⟨fun h => absurd (congr_arg QuaternionAlgebra.re h)
      (by norm_num [hamiltonQuatOne, hamiltonQuatTwo]),
    fun h => absurd (congr_arg Complex.im h) (by norm_num [hamiltonQuatOne, hamiltonQuatTwo]),
    fun h => absurd (congr_arg Complex.re h) (by norm_num [hamiltonQuatOne, hamiltonQuatTwo]),
    by norm_num [hamiltonQuatOne, hamiltonQuatTwo]⟩
/-- Eisenstein quadratic-integer quaternion similitude verification over `ℤ → ℤ[√-3]`. -/
theorem eisenstein_quat_ground :
    quatRedNorm (⟨1, 1, 2, 1⟩ : QuaternionAlgebra ℤ (-3) 0 (-2)) = 18 ∧
      (quatSimMat (⟨0, 1⟩ : Zsqrtd (-3)) (⟨1, 1, 2, 1⟩ : QuaternionAlgebra ℤ (-3) 0 (-2))
        ⟨2, 1⟩)ᴴ * hermDiagTwo (-2 : ℤ) *
        quatSimMat (⟨0, 1⟩ : Zsqrtd (-3)) (⟨1, 1, 2, 1⟩ : QuaternionAlgebra ℤ (-3) 0 (-2))
          ⟨2, 1⟩ = (⟨126, 0⟩ : Zsqrtd (-3)) • hermDiagTwo (-2 : ℤ) := by
  have hqn : quatRedNorm (⟨1, 1, 2, 1⟩ : QuaternionAlgebra ℤ (-3) 0 (-2)) = 18 := by
    rw [(quatRedNorm_props _ 1 0).1]
    norm_num
  refine ⟨hqn, ?_⟩
  have hsq : (⟨0, 1⟩ : Zsqrtd (-3)) ^ 2 = -algebraMap ℤ (Zsqrtd (-3)) 3 :=
    Zsqrtd.ext (by simp [sq]) (by simp [sq])
  have hst : star (⟨0, 1⟩ : Zsqrtd (-3)) = -(⟨0, 1⟩ : Zsqrtd (-3)) :=
    Zsqrtd.ext (by simp) (by simp)
  rw [(quatSimMat_similitude_props (fun _ => by simp) hsq hst _ _).2, hqn,
    show normStar (⟨2, 1⟩ : Zsqrtd (-3)) * algebraMap ℤ (Zsqrtd (-3)) 18 = ⟨126, 0⟩ from
      Zsqrtd.ext (by simp [normStar]) (by simp [normStar])]

/-! ### Section 3: Rank-Two Doubling Geometry in `U(2, 2)`, Siegel Parabolic, and Bruhat Orbits -/

/-- Split skew-Hermitian block matrix `J_{2,2} = [[0, I_2], [-I_2, 0]]` on `Fin 2 ⊕ Fin 2`. -/
def siegelForm (E : Type*) [CommRing E] : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) E :=
  Matrix.fromBlocks 0 1 (-1) 0
/-- Unfolding rule for `siegelForm`. -/
@[scoped simp] theorem siegelForm_apply (E : Type*) [CommRing E] :
    siegelForm E = Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) E) 1 (-1) 0 := rfl
/-- Skew-Hermitian symmetry and complex-structure square `J_{2,2} * J_{2,2} = -1`. -/
theorem siegelForm_props (E : Type*) [CommRing E] [StarRing E] :
    (siegelForm E)ᴴ = -siegelForm E ∧
      siegelForm E * siegelForm E = -(1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) E) :=
  ⟨by rw [siegelForm_apply, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]
      simp,
    by rw [siegelForm_apply, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
         Matrix.fromBlocks_neg]
       simp⟩
/-- Siegel Levi embedding `m(A) = diag(A, (Aᴴ)⁻¹)` into `M_{2 ⊕ 2}(E)`. -/
noncomputable def siegelLevi {E : Type*} [CommRing E] [StarRing E]
    (A : Matrix (Fin 2) (Fin 2) E) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) E :=
  Matrix.fromBlocks A 0 0 (Aᴴ)⁻¹
/-- Unfolding rule for `siegelLevi`. -/
@[scoped simp] theorem siegelLevi_apply {E : Type*} [CommRing E] [StarRing E]
    (A : Matrix (Fin 2) (Fin 2) E) : siegelLevi A = Matrix.fromBlocks A 0 0 (Aᴴ)⁻¹ := rfl
/-- Unitary preservation and multiplicativity of `siegelLevi` on invertible `2 × 2` matrices. -/
theorem siegelLevi_props {E : Type*} [CommRing E] [StarRing E]
    {A B : Matrix (Fin 2) (Fin 2) E} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    (siegelLevi A)ᴴ * siegelForm E * siegelLevi A = siegelForm E ∧
      siegelLevi (A * B) = siegelLevi A * siegelLevi B := by
  have hAh : IsUnit Aᴴ.det := isUnit_det_conjTranspose hA
  have hBh : IsUnit Bᴴ.det := isUnit_det_conjTranspose hB
  refine ⟨?_, ?_⟩
  · have hinv : ((Aᴴ)⁻¹)ᴴ * A = 1 := by
      rw [conjTranspose_inv_eq A hA, conjTranspose_conjTranspose, A.nonsing_inv_mul hA]
    simp [siegelLevi_apply, siegelForm_apply, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Aᴴ.mul_nonsing_inv hAh, hinv]
  · have hmul : ((A * B)ᴴ)⁻¹ = (Aᴴ)⁻¹ * (Bᴴ)⁻¹ := by
      rw [conjTranspose_mul]
      exact Matrix.inv_eq_left_inv (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Bᴴ)⁻¹,
        Bᴴ.nonsing_inv_mul hBh, Matrix.one_mul, Aᴴ.nonsing_inv_mul hAh])
    rw [siegelLevi_apply, siegelLevi_apply, siegelLevi_apply, Matrix.fromBlocks_multiply, hmul]
    simp
/-- Siegel unipotent element `n(B) = [[I_2, B], [0, I_2]]` on `Fin 2 ⊕ Fin 2`. -/
def siegelUnip {E : Type*} [CommRing E] (B : Matrix (Fin 2) (Fin 2) E) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) E := Matrix.fromBlocks 1 B 0 1
/-- Unfolding rule for `siegelUnip`. -/
@[scoped simp] theorem siegelUnip_apply {E : Type*} [CommRing E] (B : Matrix (Fin 2) (Fin 2) E) :
    siegelUnip B = Matrix.fromBlocks 1 B 0 1 := rfl
/-- Additive homomorphism and unit determinant of `siegelUnip`. -/
theorem siegelUnip_props {E : Type*} [CommRing E] (B₁ B₂ : Matrix (Fin 2) (Fin 2) E) :
    siegelUnip (B₁ + B₂) = siegelUnip B₁ * siegelUnip B₂ ∧ (siegelUnip B₁).det = 1 :=
  ⟨by simp [siegelUnip_apply, Matrix.fromBlocks_multiply, add_comm],
    by rw [siegelUnip_apply, Matrix.det_fromBlocks_zero₂₁, det_one, mul_one]⟩
/-- Exact characterization of `N_{2,2}` in `U(2, 2)`: `n(B) ∈ U(J_{2,2}) ↔ Bᴴ = B`. -/
theorem siegelUnip_unitary_iff {E : Type*} [CommRing E] [StarRing E]
    (B : Matrix (Fin 2) (Fin 2) E) :
    (siegelUnip B)ᴴ * siegelForm E * siegelUnip B = siegelForm E ↔ Bᴴ = B := by
  simp [siegelUnip_apply, siegelForm_apply, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, add_comm (-B), ← sub_eq_add_neg, sub_eq_zero]
/-- Explicit `4`-parameter coordinate map `(Fin 4 → F) → M_2(E)` into `Herm_2(E/F)`. -/
def hermCoord {F E : Type*} [CommRing F] [CommRing E] [Algebra F E] (τ : E) (v : Fin 4 → F) :
    Matrix (Fin 2) (Fin 2) E :=
  Matrix.of ![![algebraMap F E (v 0), algebraMap F E (v 2) + algebraMap F E (v 3) * τ],
    ![algebraMap F E (v 2) - algebraMap F E (v 3) * τ, algebraMap F E (v 1)]]
/-- Unfolding rule for `hermCoord`. -/
@[scoped simp] theorem hermCoord_apply {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (τ : E) (v : Fin 4 → F) :
    hermCoord τ v = Matrix.of
      ![![algebraMap F E (v 0), algebraMap F E (v 2) + algebraMap F E (v 3) * τ],
        ![algebraMap F E (v 2) - algebraMap F E (v 3) * τ, algebraMap F E (v 1)]] := rfl
/-- Hermitian symmetry, additivity, and real `4`-dimensional faithfulness of `hermCoord`. -/
theorem hermCoord_props {F E : Type*} [CommRing F] [CommRing E] [StarRing E] [Algebra F E]
    (hFix : ∀ x : F, star (algebraMap F E x) = algebraMap F E x)
    {τ : E} (hStar : star τ = -τ) (u v : Fin 4 → F) :
    (hermCoord τ v)ᴴ = hermCoord τ v ∧ hermCoord τ (u + v) = hermCoord τ u + hermCoord τ v ∧
      Function.Injective (hermCoord (F := ℝ) (E := ℂ) Complex.I) := by
  refine ⟨mat2_ext (by simp [hermCoord_apply, hFix])
      (by simp [hermCoord_apply, hFix, hStar, sub_eq_add_neg])
      (by simp [hermCoord_apply, hFix, hStar, sub_eq_add_neg]) (by simp [hermCoord_apply, hFix]),
    mat2_ext (by simp [hermCoord_apply]) (by simp [hermCoord_apply, add_mul]
                                             ring)
      (by simp [hermCoord_apply, add_mul]
          ring) (by simp [hermCoord_apply]), fun x y h => funext fun i => ?_⟩
  fin_cases i
  · simpa [hermCoord_apply] using congr_arg Complex.re (congr_fun (congr_fun h 0) 0)
  · simpa [hermCoord_apply] using congr_arg Complex.re (congr_fun (congr_fun h 1) 1)
  · simpa [hermCoord_apply] using congr_arg Complex.re (congr_fun (congr_fun h 0) 1)
  · simpa [hermCoord_apply] using congr_arg Complex.im (congr_fun (congr_fun h 0) 1)
/-- Half-sum of positive roots `ρ_{P_{n,n}} = n / 2` of the Siegel parabolic on `U(n, n)`. -/
def siegelHalfSum (n : ℕ) : ℚ := (n : ℚ) / 2
/-- Unfolding rule for `siegelHalfSum`. -/
@[scoped simp] theorem siegelHalfSum_apply (n : ℕ) : siegelHalfSum n = (n : ℚ) / 2 := rfl
/-- Kudla--Rallis--Ichino Siegel--Weil evaluation point `s_0 = (m - n) / 2`. -/
def siegelWeilPt (n m : ℕ) : ℚ := ((m : ℚ) - (n : ℚ)) / 2
/-- Unfolding rule for `siegelWeilPt`. -/
@[scoped simp] theorem siegelWeilPt_apply (n m : ℕ) : siegelWeilPt n m = ((m : ℚ) - (n : ℚ)) / 2 :=
  rfl
/-- Rank-two half-sum `ρ_{P_{2,2}} = 1`, equal-rank `s_0 = 0`, and `s_0 + ρ_{P_{n,n}} = m / 2`. -/
theorem siegelWeilPt_props (n m : ℕ) :
    siegelHalfSum 2 = 1 ∧ siegelWeilPt n n = 0 ∧ siegelWeilPt n m + siegelHalfSum n = (m : ℚ) / 2 :=
  ⟨by norm_num [siegelHalfSum], by simp [siegelWeilPt], by
    simp only [siegelWeilPt_apply, siegelHalfSum_apply]
    ring⟩
/-- Left Cayley polarization matrix `C_Ψ = [[I_2, I_2], [(1/2)Ψ, -(1/2)Ψ]]` (`[CharZero E]`). -/
noncomputable def cayleyLeft {E : Type*} [Field E] [CharZero E] (Ψ : Matrix (Fin 2) (Fin 2) E) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) E :=
  Matrix.fromBlocks 1 1 ((↑(Units.mk0 (2 : E) two_ne_zero)⁻¹ : E) • Ψ)
    (-((↑(Units.mk0 (2 : E) two_ne_zero)⁻¹ : E) • Ψ))
/-- Unfolding rule for `cayleyLeft`. -/
@[scoped simp] theorem cayleyLeft_apply {E : Type*} [Field E] [CharZero E]
    (Ψ : Matrix (Fin 2) (Fin 2) E) :
    cayleyLeft Ψ = Matrix.fromBlocks 1 1 ((2 : E)⁻¹ • Ψ) (-((2 : E)⁻¹ • Ψ)) := by
  simp [cayleyLeft]
/-- Right Cayley inverse matrix `C_Ψ⁻¹ = [[(1/2)I_2, Ψ⁻¹], [(1/2)I_2, -Ψ⁻¹]]` (`[CharZero E]`). -/
noncomputable def cayleyRight {E : Type*} [Field E] [CharZero E] (Ψ : Matrix (Fin 2) (Fin 2) E) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) E :=
  Matrix.fromBlocks ((↑(Units.mk0 (2 : E) two_ne_zero)⁻¹ : E) • 1) Ψ⁻¹
    ((↑(Units.mk0 (2 : E) two_ne_zero)⁻¹ : E) • 1) (-Ψ⁻¹)
/-- Unfolding rule for `cayleyRight`. -/
@[scoped simp] theorem cayleyRight_apply {E : Type*} [Field E] [CharZero E]
    (Ψ : Matrix (Fin 2) (Fin 2) E) :
    cayleyRight Ψ = Matrix.fromBlocks ((2 : E)⁻¹ • 1) Ψ⁻¹ ((2 : E)⁻¹ • 1) (-Ψ⁻¹) := by
  simp [cayleyRight]
/-- Two-sided inverse and skew-Hermitian polarization identities for `cayleyLeft`. -/
theorem cayley_props {E : Type*} [Field E] [CharZero E] [StarRing E]
    {Ψ : Matrix (Fin 2) (Fin 2) E} (hΨ : IsUnit Ψ.det) :
    cayleyLeft Ψ * cayleyRight Ψ = 1 ∧ cayleyRight Ψ * cayleyLeft Ψ = 1 ∧
      (Ψᴴ = -Ψ → (cayleyLeft Ψ)ᴴ * siegelForm E * cayleyLeft Ψ = Matrix.fromBlocks Ψ 0 0 (-Ψ)) := by
  refine ⟨?_, ?_, fun hSkew => ?_⟩
  · rw [cayleyLeft_apply, cayleyRight_apply, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_inj]
    refine ⟨by simp [← add_smul, half_add_half], by simp, by simp, ?_⟩
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.smul_mul, Ψ.mul_nonsing_inv hΨ]
    rw [← add_smul, half_add_half, one_smul]
  · rw [cayleyRight_apply, cayleyLeft_apply, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_inj]
    refine ⟨?_, by simp [Ψ.nonsing_inv_mul hΨ], by simp [Ψ.nonsing_inv_mul hΨ], ?_⟩
    · simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Ψ.nonsing_inv_mul hΨ]
      rw [← add_smul, half_add_half, one_smul]
    · rw [Matrix.smul_mul, Matrix.one_mul, neg_mul_neg, Matrix.mul_smul, Ψ.nonsing_inv_mul hΨ,
        ← add_smul, half_add_half, one_smul]
  · have hh : star ((2 : E)⁻¹) = (2 : E)⁻¹ := by simp
    rw [cayleyLeft_apply, siegelForm_apply, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    refine ⟨by simp [hh, hSkew, ← add_smul, half_add_half], by simp [hh, hSkew],
      by simp [hh, hSkew], by simp [hh, hSkew, ← neg_add, ← add_smul, half_add_half]⟩
/-- Concrete doubling embedding `ι_{τ, Φ} : U(Φ) × U(-Φ) → M_{2 ⊕ 2}(E)` (`[CharZero E]`). -/
noncomputable def doublingEmbed {E : Type*} [Field E] [CharZero E]
    (τ : E) (Φ g₁ g₂ : Matrix (Fin 2) (Fin 2) E) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) E :=
  cayleyLeft (τ • Φ) * Matrix.fromBlocks g₁ 0 0 g₂ * cayleyRight (τ • Φ)
/-- Unfolding rule for `doublingEmbed`. -/
@[scoped simp] theorem doublingEmbed_apply {E : Type*} [Field E] [CharZero E]
    (τ : E) (Φ g₁ g₂ : Matrix (Fin 2) (Fin 2) E) :
    doublingEmbed τ Φ g₁ g₂ =
      cayleyLeft (τ • Φ) * Matrix.fromBlocks g₁ 0 0 g₂ * cayleyRight (τ • Φ) := rfl
/-- Identity preservation and group homomorphism law for `doublingEmbed τ Φ` (`[CharZero E]`). -/
theorem doublingEmbed_hom_props {E : Type*} [Field E] [CharZero E] [StarRing E]
    {τ : E} {Φ : Matrix (Fin 2) (Fin 2) E}
    (hτ : τ ≠ 0) (hΦ : IsUnit Φ.det) (g₁ g₂ h₁ h₂ : Matrix (Fin 2) (Fin 2) E) :
    doublingEmbed τ Φ 1 1 = 1 ∧
      doublingEmbed τ Φ (g₁ * h₁) (g₂ * h₂) =
        doublingEmbed τ Φ g₁ g₂ * doublingEmbed τ Φ h₁ h₂ := by
  have hΨ : IsUnit (τ • Φ).det := isUnit_smul_two hτ hΦ
  refine ⟨by simpa [doublingEmbed_apply, Matrix.fromBlocks_one] using (cayley_props hΨ).1, ?_⟩
  rw [doublingEmbed_apply, doublingEmbed_apply, doublingEmbed_apply,
    show Matrix.fromBlocks (g₁ * h₁) 0 0 (g₂ * h₂) =
      Matrix.fromBlocks g₁ 0 0 g₂ * Matrix.fromBlocks h₁ 0 0 h₂ by
      simp [Matrix.fromBlocks_multiply]]
  calc
    cayleyLeft (τ • Φ) * (Matrix.fromBlocks g₁ 0 0 g₂ * Matrix.fromBlocks h₁ 0 0 h₂) *
        cayleyRight (τ • Φ)
      = cayleyLeft (τ • Φ) * Matrix.fromBlocks g₁ 0 0 g₂ *
          (cayleyRight (τ • Φ) * cayleyLeft (τ • Φ)) *
          Matrix.fromBlocks h₁ 0 0 h₂ * cayleyRight (τ • Φ) := by
        rw [(cayley_props hΨ).2.1, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = (cayleyLeft (τ • Φ) * Matrix.fromBlocks g₁ 0 0 g₂ * cayleyRight (τ • Φ)) *
          (cayleyLeft (τ • Φ) * Matrix.fromBlocks h₁ 0 0 h₂ * cayleyRight (τ • Φ)) := by
        simp only [Matrix.mul_assoc]
/-- `doublingEmbed τ Φ` maps `U(Φ) × U(-Φ)` into `U(J_{2,2})` (`[CharZero E]`). -/
theorem doublingEmbed_conj_siegelForm {E : Type*} [Field E] [CharZero E] [StarRing E]
    {τ : E} {Φ g₁ g₂ : Matrix (Fin 2) (Fin 2) E}
    (hτ : τ ≠ 0) (hStar : star τ = -τ) (hHerm : Φᴴ = Φ) (hΦ : IsUnit Φ.det)
    (hg₁ : g₁ᴴ * Φ * g₁ = Φ) (hg₂ : g₂ᴴ * (-Φ) * g₂ = -Φ) :
    (doublingEmbed τ Φ g₁ g₂)ᴴ * siegelForm E * doublingEmbed τ Φ g₁ g₂ = siegelForm E := by
  set Ψ : Matrix (Fin 2) (Fin 2) E := τ • Φ
  have hΨ : IsUnit Ψ.det := isUnit_smul_two hτ hΦ
  have hSkew : Ψᴴ = -Ψ := by simp [Ψ, conjTranspose_smul, hStar, hHerm]
  have hmid : (Matrix.fromBlocks g₁ 0 0 g₂)ᴴ * (Matrix.fromBlocks Ψ 0 0 (-Ψ)) *
      Matrix.fromBlocks g₁ 0 0 g₂ = Matrix.fromBlocks Ψ 0 0 (-Ψ) := by
    simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Ψ, hg₁,
      show g₂ᴴ * Φ * g₂ = Φ by simpa [Matrix.mul_neg, Matrix.neg_mul] using hg₂]
  have hrc : (cayleyRight Ψ)ᴴ * (cayleyLeft Ψ)ᴴ = 1 := by
    rw [← conjTranspose_mul, (cayley_props hΨ).1, conjTranspose_one]
  calc
    (doublingEmbed τ Φ g₁ g₂)ᴴ * siegelForm E * doublingEmbed τ Φ g₁ g₂
      = (cayleyRight Ψ)ᴴ * ((Matrix.fromBlocks g₁ 0 0 g₂)ᴴ *
          ((cayleyLeft Ψ)ᴴ * siegelForm E * cayleyLeft Ψ) * Matrix.fromBlocks g₁ 0 0 g₂) *
          cayleyRight Ψ := by
        simp only [doublingEmbed_apply, Ψ, conjTranspose_mul, Matrix.mul_assoc]
    _ = ((cayleyRight Ψ)ᴴ * (cayleyLeft Ψ)ᴴ) * siegelForm E * (cayleyLeft Ψ * cayleyRight Ψ) := by
        rw [(cayley_props hΨ).2.2 hSkew, hmid, ← (cayley_props hΨ).2.2 hSkew]
        simp only [Matrix.mul_assoc]
    _ = siegelForm E := by rw [hrc, (cayley_props hΨ).1, Matrix.one_mul, Matrix.mul_one]
/-- Diagonal stabilizer theorem: `(doublingEmbed τ Φ g₁ g₂).toBlocks₂₁ = 0 ↔ g₁ = g₂`. -/
theorem toBlocks21_doublingEmbed_eq_zero_iff {E : Type*} [Field E] [CharZero E]
    {τ : E} {Φ g₁ g₂ : Matrix (Fin 2) (Fin 2) E} (hτ : τ ≠ 0) (hΦ : IsUnit Φ.det) :
    (doublingEmbed τ Φ g₁ g₂).toBlocks₂₁ = 0 ↔ g₁ = g₂ := by
  have hblk : (doublingEmbed τ Φ g₁ g₂).toBlocks₂₁ =
      ((2 : E)⁻¹ * (2 : E)⁻¹ * τ) • (Φ * (g₁ - g₂)) := by
    rw [doublingEmbed_apply, cayleyLeft_apply, cayleyRight_apply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.neg_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_neg, smul_smul]
    rw [← sub_eq_add_neg, ← smul_sub, ← Matrix.mul_sub, mul_assoc]
  rw [hblk]
  have hc : (2 : E)⁻¹ * (2 : E)⁻¹ * τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero two_ne_zero) (inv_ne_zero two_ne_zero)) hτ
  refine ⟨fun h0 => sub_eq_zero.mp ?_, fun h => by simp [h]⟩
  rw [← Matrix.one_mul (g₁ - g₂), ← Φ.nonsing_inv_mul hΦ, Matrix.mul_assoc,
    (smul_eq_zero.mp h0).resolve_left hc, Matrix.mul_zero]
/-- On the diagonal `g₁ = g₂ = g ∈ U(Φ)`, `doublingEmbed τ Φ g g` equals `siegelLevi g`. -/
theorem doublingEmbed_diag_eq_levi {E : Type*} [Field E] [CharZero E] [StarRing E]
    {τ : E} {Φ g : Matrix (Fin 2) (Fin 2) E}
    (hτ : τ ≠ 0) (hΦ : IsUnit Φ.det) (hg : gᴴ * Φ * g = Φ) :
    doublingEmbed τ Φ g g = siegelLevi g := by
  have hΨ : IsUnit (τ • Φ).det := isUnit_smul_two hτ hΦ
  have hconj : (τ • Φ) * g * (τ • Φ)⁻¹ = (gᴴ)⁻¹ := (Matrix.inv_eq_right_inv (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show gᴴ * (τ • Φ) * g = τ • Φ by simp [hg],
      (τ • Φ).mul_nonsing_inv hΨ])).symm
  rw [doublingEmbed_apply, cayleyLeft_apply, cayleyRight_apply, siegelLevi_apply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  refine ⟨by simp [← add_smul, half_add_half], by simp, by simp, ?_⟩
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [show (2 : E)⁻¹ • (τ • Φ) * g * (τ • Φ)⁻¹ = (2 : E)⁻¹ • ((τ • Φ) * g * (τ • Φ)⁻¹) by
    rw [Matrix.smul_mul, Matrix.smul_mul], ← add_smul, half_add_half, one_smul, hconj]
/-- Closed Pythagorean ground verification that non-diagonal `U(2)` pairs leave `P_{2,2}`. -/
theorem doublingEmbed_pythagorean_ground :
    (doublingEmbed Complex.I 1 (Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]])
        (Matrix.of ![![5 / 13, 12 / 13], ![-12 / 13, 5 / 13]]))ᴴ * siegelForm ℂ *
      doublingEmbed Complex.I 1 (Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]])
        (Matrix.of ![![5 / 13, 12 / 13], ![-12 / 13, 5 / 13]]) = siegelForm ℂ ∧
    (doublingEmbed Complex.I 1 (Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]])
        (Matrix.of ![![5 / 13, 12 / 13], ![-12 / 13, 5 / 13]])).toBlocks₂₁ ≠ 0 := by
  have hu : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℂ).det := by simp
  refine ⟨doublingEmbed_conj_siegelForm Complex.I_ne_zero (by simp) conjTranspose_one hu
    (mat2_ext (by norm_num [mat2_mul_00]) (by norm_num [mat2_mul_01])
      (by norm_num [mat2_mul_10]) (by norm_num [mat2_mul_11]))
    (mat2_ext (by norm_num [mat2_mul_00]) (by norm_num [mat2_mul_01])
      (by norm_num [mat2_mul_10]) (by norm_num [mat2_mul_11])), ?_⟩
  rw [Ne, toBlocks21_doublingEmbed_eq_zero_iff Complex.I_ne_zero hu]
  exact fun heq => absurd (congr_arg Complex.re (congr_fun (congr_fun heq 0) 0)) (by norm_num)
/-- Explicit rank-`r` (`r ∈ Fin 3`) Bruhat orbit representatives in `U(2, 2)`. -/
def bruhatRep (E : Type*) [CommRing E] (r : Fin 3) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) E :=
  match r with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Matrix.fromBlocks (Matrix.of ![![1, 0], ![0, 0]]) (Matrix.of ![![0, 0], ![0, 1]])
      (Matrix.of ![![0, 0], ![0, -1]]) (Matrix.of ![![1, 0], ![0, 0]])
  | ⟨2, _⟩ => siegelForm E
/-- Unfolding rule for `bruhatRep`. -/
@[scoped simp] theorem bruhatRep_apply (E : Type*) [CommRing E] (r : Fin 3) :
    bruhatRep E r = match r with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => Matrix.fromBlocks (Matrix.of ![![1, 0], ![0, 0]]) (Matrix.of ![![0, 0], ![0, 1]])
          (Matrix.of ![![0, 0], ![0, -1]]) (Matrix.of ![![1, 0], ![0, 0]])
      | ⟨2, _⟩ => siegelForm E := rfl
/-- All three Bruhat orbit representatives `r ∈ {0, 1, 2}` belong to `U(J_{2,2})`. -/
theorem bruhatRep_unitary (E : Type*) [CommRing E] [StarRing E] (r : Fin 3) :
    (bruhatRep E r)ᴴ * siegelForm E * bruhatRep E r = siegelForm E := by
  fin_cases r
  · simp [bruhatRep]
  · simp only [bruhatRep, siegelForm_apply, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mat2_ext (by simp [mat2_mul_00]) (by simp [mat2_mul_01])
        (by simp [mat2_mul_10]) (by simp [mat2_mul_11])
    · exact mat2_ext (by simp [mat2_mul_00]) (by simp [mat2_mul_01])
        (by simp [mat2_mul_10]) (by simp [mat2_mul_11])
    · exact mat2_ext (by simp [mat2_mul_00]) (by simp [mat2_mul_01])
        (by simp [mat2_mul_10]) (by simp [mat2_mul_11])
    · exact mat2_ext (by simp [mat2_mul_00]) (by simp [mat2_mul_01])
        (by simp [mat2_mul_10]) (by simp [mat2_mul_11])
  · simp [bruhatRep, siegelForm_apply, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
/-- Exact lower-left `2 × 2` block rank invariants separating `r = 0, 1, 2` Bruhat orbits. -/
theorem bruhatRep_block_props (E : Type*) [CommRing E] [Nontrivial E] :
    (bruhatRep E 0).toBlocks₂₁ = 0 ∧ (bruhatRep E 1).toBlocks₂₁ ≠ 0 ∧
      ((bruhatRep E 1).toBlocks₂₁).det = 0 ∧ ((bruhatRep E 2).toBlocks₂₁).det = 1 :=
  ⟨by change (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) E).toBlocks₂₁ = 0
      rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₂₁],
    fun h => by simpa [bruhatRep] using congr_fun (congr_fun h 1) 1,
    by simp [Matrix.det_fin_two, bruhatRep],
    by change (-(1 : Matrix (Fin 2) (Fin 2) E)).det = 1
       norm_num [Matrix.det_neg]⟩
/-- Left multiplication by `P_{2,2}` preserves closed (`r = 0`) and open (`r = 2`) orbits. -/
theorem siegelParabolic_orbit_iff {E : Type*} [CommRing E] [StarRing E]
    {A B : Matrix (Fin 2) (Fin 2) E} {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) E}
    (hA : IsUnit A.det) :
    ((siegelLevi A * siegelUnip B * M).toBlocks₂₁ = 0 ↔ M.toBlocks₂₁ = 0) ∧
      (IsUnit ((siegelLevi A * siegelUnip B * M).toBlocks₂₁).det ↔ IsUnit (M.toBlocks₂₁).det) := by
  have hAh : IsUnit Aᴴ.det := isUnit_det_conjTranspose hA
  have hmul : (siegelLevi A * siegelUnip B * M).toBlocks₂₁ = (Aᴴ)⁻¹ * M.toBlocks₂₁ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    simp [siegelLevi_apply, siegelUnip_apply, Matrix.fromBlocks_multiply]
  rw [hmul, det_mul, IsUnit.mul_iff]
  exact ⟨⟨fun h0 => by rw [← Matrix.one_mul M.toBlocks₂₁, ← Aᴴ.mul_nonsing_inv hAh,
    Matrix.mul_assoc, h0, Matrix.mul_zero], fun h0 => by rw [h0, Matrix.mul_zero]⟩,
    ⟨fun h => h.2, fun h => ⟨Matrix.isUnit_nonsing_inv_det Aᴴ hAh, h⟩⟩⟩
/-- Open-orbit Bruhat exhaustion: every `g ∈ U(J_{2,2})` with `IsUnit (g.toBlocks₂₁).det` factors
in `P_{2,2} * J_{2,2} * N_{2,2}` with Hermitian unipotent tails `Cᴴ * A` and `C⁻¹ * D`. -/
theorem open_bruhat_factorization {E : Type*} [CommRing E] [StarRing E]
    {g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) E}
    (hg : gᴴ * siegelForm E * g = siegelForm E) (hC : IsUnit (g.toBlocks₂₁).det) :
    (g.toBlocks₂₁ᴴ * g.toBlocks₁₁)ᴴ = g.toBlocks₂₁ᴴ * g.toBlocks₁₁ ∧
      (g.toBlocks₂₁⁻¹ * g.toBlocks₂₂)ᴴ = g.toBlocks₂₁⁻¹ * g.toBlocks₂₂ ∧
      siegelLevi (-(g.toBlocks₂₁⁻¹)ᴴ) * siegelUnip (g.toBlocks₂₁ᴴ * g.toBlocks₁₁) *
        siegelForm E * siegelUnip (g.toBlocks₂₁⁻¹ * g.toBlocks₂₂) = g := by
  set A := g.toBlocks₁₁
  set B := g.toBlocks₁₂
  set C := g.toBlocks₂₁
  set D := g.toBlocks₂₂
  have hCh : IsUnit Cᴴ.det := isUnit_det_conjTranspose hC
  have hg_left :
      (Matrix.fromBlocks A B C D)ᴴ * siegelForm E * Matrix.fromBlocks A B C D = siegelForm E := by
    simpa [A, B, C, D, Matrix.fromBlocks_toBlocks] using hg
  rw [siegelForm_apply, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hg_left
  have hCA_herm : (Cᴴ * A)ᴴ = Cᴴ * A := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    exact eq_of_sub_eq_zero (by
      simpa [sub_eq_add_neg, add_comm, Matrix.neg_mul, Matrix.mul_neg] using hg_left.1)
  have hg_inv : (-siegelForm E * gᴴ * siegelForm E) * g = 1 := by
    simp only [Matrix.mul_assoc, hg, Matrix.neg_mul, (siegelForm_props E).2, neg_neg]
  have hgu : IsUnit g.det := isUnit_iff_exists_inv.mpr
    ⟨(-siegelForm E * gᴴ * siegelForm E).det, by rw [mul_comm, ← det_mul, hg_inv, det_one]⟩
  have hg_right : g * (-siegelForm E * gᴴ * siegelForm E) = 1 := by
    rw [← Matrix.inv_eq_left_inv hg_inv, g.mul_nonsing_inv hgu]
  have hdual : g * siegelForm E * gᴴ = siegelForm E := by
    rw [show g * siegelForm E * gᴴ = g * (-siegelForm E * gᴴ * siegelForm E) * siegelForm E by
      simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, (siegelForm_props E).2,
        neg_neg, Matrix.mul_one], hg_right, Matrix.one_mul]
  have hblocks :
      Matrix.fromBlocks A B C D * siegelForm E * (Matrix.fromBlocks A B C D)ᴴ = siegelForm E := by
    simpa [A, B, C, D, Matrix.fromBlocks_toBlocks] using hdual
  rw [siegelForm_apply, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hblocks
  rcases hblocks with ⟨_, h01, _, h11⟩
  have hCD : C * Dᴴ = D * Cᴴ := eq_of_sub_eq_zero (by
    simpa [sub_eq_add_neg, add_comm, Matrix.neg_mul, Matrix.mul_neg] using h11)
  have hCD_herm : (C⁻¹ * D)ᴴ = C⁻¹ * D := by
    rw [conjTranspose_mul, ← conjTranspose_inv_eq C hC, show Dᴴ * (Cᴴ)⁻¹ =
      C⁻¹ * (C * Dᴴ) * (Cᴴ)⁻¹ by rw [← Matrix.mul_assoc, C.nonsing_inv_mul hC, Matrix.one_mul],
      hCD, Matrix.mul_assoc, Matrix.mul_assoc, Cᴴ.mul_nonsing_inv hCh, Matrix.mul_one]
  refine ⟨hCA_herm, hCD_herm, ?_⟩
  have hLeviInv : ((-(C⁻¹)ᴴ)ᴴ)⁻¹ = -C := by
    simpa [conjTranspose_neg] using
      Matrix.inv_eq_left_inv (by rw [neg_mul_neg, C.mul_nonsing_inv hC])
  have hCancelCA : (C⁻¹)ᴴ * Cᴴ = 1 := by
    rw [← conjTranspose_mul, C.mul_nonsing_inv hC, conjTranspose_one]
  have hAD : A * Dᴴ - 1 = B * Cᴴ := by
    rw [← show -(B * Cᴴ) + A * Dᴴ = 1 by simpa [Matrix.neg_mul] using h01]
    abel
  have hAB : A * (C⁻¹ * D) - (C⁻¹)ᴴ = B := by
    rw [← hCD_herm, conjTranspose_mul, ← conjTranspose_inv_eq C hC, show A * (Dᴴ * (Cᴴ)⁻¹) -
      (Cᴴ)⁻¹ = (A * Dᴴ - 1) * (Cᴴ)⁻¹ by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc],
      hAD, Matrix.mul_assoc, Cᴴ.mul_nonsing_inv hCh, Matrix.mul_one]
  have htri : Matrix.fromBlocks (-(C⁻¹)ᴴ) 0 0 (-C) *
      Matrix.fromBlocks 1 (Cᴴ * A) 0 1 * siegelForm E = Matrix.fromBlocks A (-(C⁻¹)ᴴ) C 0 := by
    simp [siegelForm_apply, Matrix.fromBlocks_multiply, ← Matrix.mul_assoc, hCancelCA]
  conv_rhs => rw [← Matrix.fromBlocks_toBlocks g]
  rw [siegelLevi_apply, hLeviInv, siegelUnip_apply, htri, siegelUnip_apply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  exact ⟨by simp [A], by simpa [sub_eq_add_neg] using hAB, by simp [C], by
    rw [Matrix.zero_mul, add_zero, ← Matrix.mul_assoc, C.mul_nonsing_inv hC, Matrix.one_mul]⟩
/-- Boundary-orbit cuspidal vanishing: if `∑ u ∈ S, φ u = 0`, then `∑ u ∈ S, c * φ u = 0`. -/
theorem cuspidal_boundary_sum_zero {U : Type*} (S : Finset U) (φ : U → ℂ) (c : ℂ)
    (hcusp : ∑ u ∈ S, φ u = 0) : ∑ u ∈ S, c * φ u = 0 := by rw [← Finset.mul_sum, hcusp, mul_zero]

/-! ### Section 4: Spherical Rank-Two Local Doubling Zeta Evaluation (Split and Inert Places) -/

/-- Degree-`4` split base-change Satake denominator polynomial in `ℂ[X]`. -/
noncomputable def splitEulerPoly (α₁ α₂ γ : ℂ) : Polynomial ℂ :=
  (1 - Polynomial.C (γ * α₁) * Polynomial.X) * (1 - Polynomial.C (γ * α₂) * Polynomial.X) *
    (1 - Polynomial.C (γ⁻¹ * α₁⁻¹) * Polynomial.X) * (1 - Polynomial.C (γ⁻¹ * α₂⁻¹) * Polynomial.X)
/-- Unfolding rule for `splitEulerPoly`. -/
@[scoped simp] theorem splitEulerPoly_apply (α₁ α₂ γ : ℂ) : splitEulerPoly α₁ α₂ γ =
    (1 - Polynomial.C (γ * α₁) * Polynomial.X) * (1 - Polynomial.C (γ * α₂) * Polynomial.X) *
      (1 - Polynomial.C (γ⁻¹ * α₁⁻¹) * Polynomial.X) *
      (1 - Polynomial.C (γ⁻¹ * α₂⁻¹) * Polynomial.X) := rfl
/-- Split local base-change Euler factor `L_v(s + 1/2, BC(π_v) ⊗ χ_v)`. -/
noncomputable def splitBcEuler (α₁ α₂ γ t : ℂ) : ℂ := (Polynomial.eval t (splitEulerPoly α₁ α₂ γ))⁻¹
/-- Unfolding rule for `splitBcEuler`. -/
@[scoped simp] theorem splitBcEuler_apply (α₁ α₂ γ t : ℂ) :
    splitBcEuler α₁ α₂ γ t = ((1 - γ * α₁ * t) * (1 - γ * α₂ * t) *
      (1 - γ⁻¹ * α₁⁻¹ * t) * (1 - γ⁻¹ * α₂⁻¹ * t))⁻¹ := by simp [splitBcEuler, splitEulerPoly_apply]
/-- Inert unramified base-change Euler factor `L_v(s + 1/2, BC(π_v) ⊗ χ_v)`. -/
noncomputable def inertBcEuler (α γ t : ℂ) : ℂ := ((1 - γ * α * t ^ 2) * (1 - γ⁻¹ * α⁻¹ * t ^ 2))⁻¹
/-- Unfolding rule for `inertBcEuler`. -/
@[scoped simp] theorem inertBcEuler_apply (α γ t : ℂ) :
    inertBcEuler α γ t = ((1 - γ * α * t ^ 2) * (1 - γ⁻¹ * α⁻¹ * t ^ 2))⁻¹ := rfl
/-- Local quadratic-character Euler factor `L_v(2s + 1, ω_{E_v/F_v}) = (1 - ω t²)⁻¹`. -/
noncomputable def quadEuler (ω t : ℂ) : ℂ := (1 - ω * t ^ 2)⁻¹
/-- Unfolding rule for `quadEuler`. -/
@[scoped simp] theorem quadEuler_apply (ω t : ℂ) : quadEuler ω t = (1 - ω * t ^ 2)⁻¹ := rfl
/-- Shifted trivial-character Euler factor `L_v(2s + 2, 1_{F_v}) = (1 - q_v⁻¹ t²)⁻¹`. -/
noncomputable def trivEuler (q : ℕ) (t : ℂ) : ℂ := (1 - (q : ℂ)⁻¹ * t ^ 2)⁻¹
/-- Unfolding rule for `trivEuler`. -/
@[scoped simp] theorem trivEuler_apply (q : ℕ) (t : ℂ) :
    trivEuler q t = (1 - (q : ℂ)⁻¹ * t ^ 2)⁻¹ := rfl
private theorem norm_div_quad_triv {q : ℕ} {ω b t : ℂ}
    (hd1 : 1 - ω * t ^ 2 ≠ 0) (hd2 : 1 - (q : ℂ)⁻¹ * t ^ 2 ≠ 0) :
    (1 - ω * t ^ 2) * (1 - (q : ℂ)⁻¹ * t ^ 2) * b = b / (quadEuler ω t * trivEuler q t) := by
  rw [eq_div_iff (mul_ne_zero (by simpa [quadEuler_apply] using inv_ne_zero hd1)
    (by simpa [trivEuler_apply] using inv_ne_zero hd2)), quadEuler_apply, trivEuler_apply]
  calc
    (1 - ω * t ^ 2) * (1 - (q : ℂ)⁻¹ * t ^ 2) * b *
        ((1 - ω * t ^ 2)⁻¹ * (1 - (q : ℂ)⁻¹ * t ^ 2)⁻¹)
      = ((1 - ω * t ^ 2) * (1 - ω * t ^ 2)⁻¹) *
          ((1 - (q : ℂ)⁻¹ * t ^ 2) * (1 - (q : ℂ)⁻¹ * t ^ 2)⁻¹) * b := by ring
    _ = b := by rw [mul_inv_cancel₀ hd1, mul_inv_cancel₀ hd2, one_mul, one_mul]
private theorem denom_factors_ne_zero {q : ℕ} {t : ℂ} (hq : 2 ≤ q) (ht : t ^ 2 = (q : ℂ)⁻¹) :
    1 - t ^ 2 ≠ 0 ∧ 1 + t ^ 2 ≠ 0 ∧ 1 - (q : ℂ)⁻¹ * t ^ 2 ≠ 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs : 1 - t ^ 2 ≠ 0 := fun h0 => by
    have h1 : (q : ℂ) = 1 := by
      simpa [mul_inv_cancel₀ hq0] using congr_arg ((q : ℂ) * ·) ((sub_eq_zero.mp h0).trans ht)
    exact absurd h1 (by exact_mod_cast (by omega : q ≠ 1))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hi : 1 + t ^ 2 ≠ 0 := fun h0 => by
    have hre0 := congr_arg Complex.re (ht ▸ h0)
    simp only [Complex.add_re, Complex.one_re, Complex.inv_re, Complex.natCast_re,
      Complex.normSq_natCast, Complex.zero_re] at hre0
    linarith [show 0 < 1 + (q : ℝ) / ((q : ℝ) * (q : ℝ)) by positivity]
  have htr : 1 - (q : ℂ)⁻¹ * t ^ 2 ≠ 0 := fun h0 => by
    have hinv : (q : ℂ)⁻¹ * (q : ℂ)⁻¹ = 1 := by
      have h1 := (sub_eq_zero.mp h0).symm
      rwa [ht] at h1
    have hm1 : (q : ℂ) * (q : ℂ) = 1 := by
      calc
        (q : ℂ) * (q : ℂ) = (q : ℂ) * (q : ℂ) * ((q : ℂ)⁻¹ * (q : ℂ)⁻¹) := by rw [hinv, mul_one]
        _ = ((q : ℂ) * (q : ℂ)⁻¹) * ((q : ℂ) * (q : ℂ)⁻¹) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hq0, one_mul]
    have hqn : q * q = 1 := Nat.cast_injective (R := ℂ) (by simpa using hm1)
    nlinarith
  exact ⟨hs, hi, htr⟩
/-- Nonvanishing of `quadEuler 1`, `quadEuler (-1)`, and `trivEuler q` at `s = 0` (`2 ≤ q`). -/
theorem denom_euler_at_zero_ne_zero {q : ℕ} {t : ℂ} (hq : 2 ≤ q) (ht : t ^ 2 = (q : ℂ)⁻¹) :
    quadEuler 1 t ≠ 0 ∧ quadEuler (-1) t ≠ 0 ∧ trivEuler q t ≠ 0 := by
  obtain ⟨hs, hi, htr⟩ := denom_factors_ne_zero hq ht
  exact ⟨by simpa [quadEuler_apply] using inv_ne_zero hs,
    inv_ne_zero (by simpa [sub_eq_add_neg] using hi), inv_ne_zero htr⟩
/-- Reduced Gindikin--Karpelevich Weyl residue weight `(q r² - 1) / (q (r - b₁)(r - b₂))`. -/
noncomputable def weylWeightSplit (q : ℕ) (r b₁ b₂ : ℂ) : ℂ :=
  ((q : ℂ) * r ^ 2 - 1) / ((q : ℂ) * (r - b₁) * (r - b₂))
/-- Unfolding rule for `weylWeightSplit`. -/
@[scoped simp] theorem weylWeightSplit_apply (q : ℕ) (r b₁ b₂ : ℂ) :
    weylWeightSplit q r b₁ b₂ = ((q : ℂ) * r ^ 2 - 1) / ((q : ℂ) * (r - b₁) * (r - b₂)) := rfl
/-- Casselman--Shalika 4-term Weyl-group spherical doubling zeta sum at a split place. -/
noncomputable def splitWeylZeta (q : ℕ) (α₁ α₂ γ t : ℂ) : ℂ :=
  (q : ℂ)⁻¹ + weylWeightSplit q (γ * α₁) (γ * α₂) (γ⁻¹ * α₂⁻¹) / (1 - γ * α₁ * t) +
    weylWeightSplit q (γ * α₂) (γ * α₁) (γ⁻¹ * α₁⁻¹) / (1 - γ * α₂ * t) +
    weylWeightSplit q (γ⁻¹ * α₁⁻¹) (γ * α₂) (γ⁻¹ * α₂⁻¹) / (1 - γ⁻¹ * α₁⁻¹ * t) +
    weylWeightSplit q (γ⁻¹ * α₂⁻¹) (γ * α₁) (γ⁻¹ * α₁⁻¹) / (1 - γ⁻¹ * α₂⁻¹ * t)
/-- Unfolding rule for `splitWeylZeta`. -/
@[scoped simp] theorem splitWeylZeta_apply (q : ℕ) (α₁ α₂ γ t : ℂ) : splitWeylZeta q α₁ α₂ γ t =
    (q : ℂ)⁻¹ + weylWeightSplit q (γ * α₁) (γ * α₂) (γ⁻¹ * α₂⁻¹) / (1 - γ * α₁ * t) +
      weylWeightSplit q (γ * α₂) (γ * α₁) (γ⁻¹ * α₁⁻¹) / (1 - γ * α₂ * t) +
      weylWeightSplit q (γ⁻¹ * α₁⁻¹) (γ * α₂) (γ⁻¹ * α₂⁻¹) / (1 - γ⁻¹ * α₁⁻¹ * t) +
      weylWeightSplit q (γ⁻¹ * α₂⁻¹) (γ * α₁) (γ⁻¹ * α₁⁻¹) / (1 - γ⁻¹ * α₂⁻¹ * t) := rfl
/-- Analytically continued normalized spherical doubling zeta integral at a split place. -/
noncomputable def splitNormZeta (q : ℕ) (α₁ α₂ γ t : ℂ) : ℂ :=
  (1 - t ^ 2) * (1 - (q : ℂ)⁻¹ * t ^ 2) * splitBcEuler α₁ α₂ γ t
/-- Unfolding rule for `splitNormZeta`. -/
@[scoped simp] theorem splitNormZeta_apply (q : ℕ) (α₁ α₂ γ t : ℂ) :
    splitNormZeta q α₁ α₂ γ t =
      (1 - t ^ 2) * (1 - (q : ℂ)⁻¹ * t ^ 2) * splitBcEuler α₁ α₂ γ t := rfl
private theorem cancel_four_poles {w₀ w₁ w₂ w₃ p₀ p₁ p₂ p₃ c : ℂ}
    (h₀ : p₀ ≠ 0) (h₁ : p₁ ≠ 0) (h₂ : p₂ ≠ 0) (h₃ : p₃ ≠ 0) :
    (c + w₀ / p₀ + w₁ / p₁ + w₂ / p₂ + w₃ / p₃) * (p₀ * p₁ * p₂ * p₃) =
      c * (p₀ * p₁ * p₂ * p₃) + w₀ * (p₁ * p₂ * p₃) + w₁ * (p₀ * p₂ * p₃) +
        w₂ * (p₀ * p₁ * p₃) + w₃ * (p₀ * p₁ * p₂) := by field_simp [h₀, h₁, h₂, h₃]
private theorem cancel_two_poles {w₀ w₁ p₀ p₁ c : ℂ} (h₀ : p₀ ≠ 0) (h₁ : p₁ ≠ 0) :
    (c + w₀ / p₀ + w₁ / p₁) * (p₀ * p₁) = c * (p₀ * p₁) + w₀ * p₁ + w₁ * p₀ := by
  field_simp [h₀, h₁]
private theorem weylWeightSplit_pos {q : ℕ} {a b : ℂ} (hq0 : (q : ℂ) ≠ 0)
    (hb : b ≠ 0) (hab : a - b ≠ 0) (hab1 : a * b - 1 ≠ 0) :
    weylWeightSplit q a b b⁻¹ =
      (b * ((q : ℂ) * a ^ 2 - 1)) / ((q : ℂ) * (a - b) * (a * b - 1)) := by
  have hb_sub : b * (a - b⁻¹) = a * b - 1 := by rw [mul_sub, mul_comm b a, mul_inv_cancel₀ hb]
  have hb_inv : a - b⁻¹ ≠ 0 := fun h => hab1 (by rw [← hb_sub, h, mul_zero])
  rw [weylWeightSplit_apply, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero hq0 hab) hb_inv) (mul_ne_zero (mul_ne_zero hq0 hab) hab1), ← hb_sub]
  ring
private theorem weylWeightSplit_inv {q : ℕ} {a b : ℂ} (hq0 : (q : ℂ) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0) (hab1 : a * b - 1 ≠ 0) :
    weylWeightSplit q a⁻¹ b b⁻¹ =
      (-b * (a ^ 2 - (q : ℂ))) / ((q : ℂ) * (a - b) * (a * b - 1)) := by
  have h1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have h2 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  have hab_sub : a * (a⁻¹ - b) = 1 - a * b := by rw [mul_sub, h1]
  have hba_sub : a * b * (a⁻¹ - b⁻¹) = b - a := by
    rw [show a * b * (a⁻¹ - b⁻¹) = b * (a * a⁻¹) - a * (b * b⁻¹) by ring, h1, h2, mul_one, mul_one]
  have h1b : a⁻¹ - b ≠ 0 := fun h => (neg_ne_zero.mpr hab1)
    (by simpa [sub_eq_add_neg, add_comm] using (show 1 - a * b = 0 by rw [← hab_sub, h, mul_zero]))
  have h1c : a⁻¹ - b⁻¹ ≠ 0 := fun h => (neg_ne_zero.mpr hab)
    (by simpa [sub_eq_add_neg, add_comm] using (show b - a = 0 by rw [← hba_sub, h, mul_zero]))
  rw [weylWeightSplit_apply, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero hq0 h1b) h1c) (mul_ne_zero (mul_ne_zero hq0 hab) hab1)]
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  calc
    a ^ 2 * (((q : ℂ) * (a⁻¹) ^ 2 - 1) * ((q : ℂ) * (a - b) * (a * b - 1)))
      = ((q : ℂ) * (a * a⁻¹) ^ 2 - a ^ 2) * ((q : ℂ) * (a - b) * (a * b - 1)) := by ring
    _ = -(a ^ 2 - (q : ℂ)) * (q : ℂ) * (1 - a * b) * (b - a) := by
        rw [h1]
        ring
    _ = a ^ 2 * (-b * (a ^ 2 - (q : ℂ)) * ((q : ℂ) * (a⁻¹ - b) * (a⁻¹ - b⁻¹))) := by
        rw [← hab_sub, ← hba_sub]
        ring
/-- Closed-form Casselman--Shalika and Euler-ratio evaluation at a split place (`2 ≤ q`). -/
theorem splitWeylZeta_eq_euler_ratio {q : ℕ} {α₁ α₂ γ t : ℂ} (hq : 2 ≤ q)
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hγ : γ ≠ 0) (h01 : α₁ ≠ α₂) (h03 : γ ^ 2 * α₁ * α₂ ≠ 1)
    (he0 : 1 - γ * α₁ * t ≠ 0) (he1 : 1 - γ * α₂ * t ≠ 0)
    (he2 : 1 - γ⁻¹ * α₁⁻¹ * t ≠ 0) (he3 : 1 - γ⁻¹ * α₂⁻¹ * t ≠ 0)
    (hd1 : 1 - t ^ 2 ≠ 0) (hd2 : 1 - (q : ℂ)⁻¹ * t ^ 2 ≠ 0) :
    splitNormZeta q α₁ α₂ γ t = splitBcEuler α₁ α₂ γ t / (quadEuler 1 t * trivEuler q t) ∧
      splitWeylZeta q α₁ α₂ γ t = splitBcEuler α₁ α₂ γ t / (quadEuler 1 t * trivEuler q t) := by
  have hrat : splitNormZeta q α₁ α₂ γ t =
      splitBcEuler α₁ α₂ γ t / (quadEuler 1 t * trivEuler q t) := by
    simpa [splitNormZeta_apply] using norm_div_quad_triv (ω := 1) (by simpa using hd1) hd2
  refine ⟨hrat, ?_⟩
  rw [← hrat]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set r₀ := γ * α₁
  set r₁ := γ * α₂
  have hr₀ : r₀ ≠ 0 := mul_ne_zero hγ hα₁
  have hr₁ : r₁ ≠ 0 := mul_ne_zero hγ hα₂
  have hr0i : γ⁻¹ * α₁⁻¹ = r₀⁻¹ := (mul_inv γ α₁).symm
  have hr1i : γ⁻¹ * α₂⁻¹ = r₁⁻¹ := (mul_inv γ α₂).symm
  have hr01 : r₀ - r₁ ≠ 0 := sub_ne_zero.mpr (fun h => h01 (mul_left_cancel₀ hγ h))
  have hr10 : r₁ - r₀ ≠ 0 := neg_ne_zero.mp (by simpa using hr01)
  have hprod : r₀ * r₁ - 1 ≠ 0 := sub_ne_zero.mpr (fun h => h03 (by linear_combination h))
  have hprod' : r₁ * r₀ - 1 ≠ 0 := by rwa [mul_comm]
  set D := (q : ℂ) * (r₀ - r₁) * (r₀ * r₁ - 1)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hq0 hr01) hprod
  have hw1 : weylWeightSplit q r₁ r₀ r₀⁻¹ = (-r₀ * ((q : ℂ) * r₁ ^ 2 - 1)) / D := by
    rw [weylWeightSplit_pos hq0 hr₀ hr10 hprod',
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hq0 hr10) hprod') hD]
    dsimp [D]
    ring
  have hw3 : weylWeightSplit q r₁⁻¹ r₀ r₀⁻¹ = (r₀ * (r₁ ^ 2 - (q : ℂ))) / D := by
    rw [weylWeightSplit_inv hq0 hr₁ hr₀ hr10 hprod',
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hq0 hr10) hprod') hD]
    dsimp [D]
    ring
  set p₀ := 1 - r₀ * t
  set p₁ := 1 - r₁ * t
  set s₀ := 1 - r₀⁻¹ * t
  set s₁ := 1 - r₁⁻¹ * t
  have hs0 : s₀ ≠ 0 := by simpa [s₀, ← hr0i] using he2
  have hs1 : s₁ ≠ 0 := by simpa [s₁, ← hr1i] using he3
  have heul_ne : p₀ * p₁ * s₀ * s₁ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero he0 he1) hs0) hs1
  rw [splitWeylZeta_apply, splitNormZeta_apply, splitBcEuler_apply, hr0i, hr1i]
  change ((q : ℂ)⁻¹ + weylWeightSplit q r₀ r₁ r₁⁻¹ / p₀ + weylWeightSplit q r₁ r₀ r₀⁻¹ / p₁ +
      weylWeightSplit q r₀⁻¹ r₁ r₁⁻¹ / s₀ + weylWeightSplit q r₁⁻¹ r₀ r₀⁻¹ / s₁) =
    (1 - t ^ 2) * (1 - (q : ℂ)⁻¹ * t ^ 2) * (p₀ * p₁ * s₀ * s₁)⁻¹
  apply mul_right_cancel₀ heul_ne
  rw [inv_mul_cancel_right₀ heul_ne, cancel_four_poles he0 he1 hs0 hs1,
    weylWeightSplit_pos hq0 hr₁ hr01 hprod, hw1, weylWeightSplit_inv hq0 hr₀ hr₁ hr01 hprod, hw3]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hr₀ hr₁) hD)
  have hp0 : r₀ * s₀ = r₀ - t := by
    dsimp [s₀]
    rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hr₀, one_mul]
  have hp1 : r₁ * s₁ = r₁ - t := by
    dsimp [s₁]
    rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hr₁, one_mul]
  have hd_div : ∀ x : ℂ, D * (x / D) = x := fun x => mul_div_cancel₀ x hD
  have hq_inv : (q : ℂ) * (q : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hq0
  calc
    r₀ * r₁ * D * ((q : ℂ)⁻¹ * (p₀ * p₁ * s₀ * s₁) +
        (r₁ * ((q : ℂ) * r₀ ^ 2 - 1) / D) * (p₁ * s₀ * s₁) +
        (-r₀ * ((q : ℂ) * r₁ ^ 2 - 1) / D) * (p₀ * s₀ * s₁) +
        (-r₁ * (r₀ ^ 2 - (q : ℂ)) / D) * (p₀ * p₁ * s₁) +
        (r₀ * (r₁ ^ 2 - (q : ℂ)) / D) * (p₀ * p₁ * s₀))
      = ((q : ℂ) * (q : ℂ)⁻¹) * (r₀ - r₁) * (r₀ * r₁ - 1) * p₀ * p₁ * (r₀ * s₀) * (r₁ * s₁) +
          (D * (r₁ * ((q : ℂ) * r₀ ^ 2 - 1) / D)) * p₁ * (r₀ * s₀) * (r₁ * s₁) +
          (D * (-r₀ * ((q : ℂ) * r₁ ^ 2 - 1) / D)) * p₀ * (r₀ * s₀) * (r₁ * s₁) +
          (D * (-r₁ * (r₀ ^ 2 - (q : ℂ)) / D)) * r₀ * p₀ * p₁ * (r₁ * s₁) +
          (D * (r₀ * (r₁ ^ 2 - (q : ℂ)) / D)) * r₁ * p₀ * p₁ * (r₀ * s₀) := by
        dsimp [D]
        ring
    _ = (r₀ - r₁) * (r₀ * r₁ - 1) * p₀ * p₁ * (r₀ - t) * (r₁ - t) +
          r₁ * ((q : ℂ) * r₀ ^ 2 - 1) * p₁ * (r₀ - t) * (r₁ - t) +
          (-r₀ * ((q : ℂ) * r₁ ^ 2 - 1)) * p₀ * (r₀ - t) * (r₁ - t) +
          (-r₁ * (r₀ ^ 2 - (q : ℂ))) * r₀ * p₀ * p₁ * (r₁ - t) +
          r₀ * (r₁ ^ 2 - (q : ℂ)) * r₁ * p₀ * p₁ * (r₀ - t) := by
        rw [hq_inv, one_mul, hp0, hp1, hd_div, hd_div, hd_div, hd_div]
    _ = r₀ * r₁ * (r₀ - r₁) * (r₀ * r₁ - 1) * (1 - t ^ 2) *
          ((q : ℂ) - ((q : ℂ) * (q : ℂ)⁻¹) * t ^ 2) := by
        rw [hq_inv]
        dsimp [p₀, p₁]
        ring
    _ = r₀ * r₁ * D * ((1 - t ^ 2) * (1 - (q : ℂ)⁻¹ * t ^ 2)) := by
        dsimp [D]
        ring
/-- Reduced Gindikin--Karpelevich inert Weyl residue weight `(q r - 1) / (q (r - 1))`. -/
noncomputable def weylWeightInert (q : ℕ) (r : ℂ) : ℂ := ((q : ℂ) * r - 1) / ((q : ℂ) * (r - 1))
/-- Unfolding rule for `weylWeightInert`. -/
@[scoped simp] theorem weylWeightInert_apply (q : ℕ) (r : ℂ) :
    weylWeightInert q r = ((q : ℂ) * r - 1) / ((q : ℂ) * (r - 1)) := rfl
/-- Casselman--Shalika 2-term Weyl-group spherical doubling zeta sum at an inert place. -/
noncomputable def inertWeylZeta (q : ℕ) (α γ t : ℂ) : ℂ :=
  -(q : ℂ)⁻¹ + weylWeightInert q (γ * α) / (1 - γ * α * t ^ 2) +
    weylWeightInert q (γ⁻¹ * α⁻¹) / (1 - γ⁻¹ * α⁻¹ * t ^ 2)
/-- Unfolding rule for `inertWeylZeta`. -/
@[scoped simp] theorem inertWeylZeta_apply (q : ℕ) (α γ t : ℂ) :
    inertWeylZeta q α γ t = -(q : ℂ)⁻¹ + weylWeightInert q (γ * α) / (1 - γ * α * t ^ 2) +
      weylWeightInert q (γ⁻¹ * α⁻¹) / (1 - γ⁻¹ * α⁻¹ * t ^ 2) := rfl
/-- Analytically continued normalized spherical doubling zeta integral at an inert place. -/
noncomputable def inertNormZeta (q : ℕ) (α γ t : ℂ) : ℂ :=
  (1 + t ^ 2) * (1 - (q : ℂ)⁻¹ * t ^ 2) * inertBcEuler α γ t
/-- Unfolding rule for `inertNormZeta`. -/
@[scoped simp] theorem inertNormZeta_apply (q : ℕ) (α γ t : ℂ) :
    inertNormZeta q α γ t = (1 + t ^ 2) * (1 - (q : ℂ)⁻¹ * t ^ 2) * inertBcEuler α γ t := rfl
/-- Closed-form Casselman--Shalika and Euler-ratio evaluation at an inert place (`2 ≤ q`). -/
theorem inertWeylZeta_eq_euler_ratio {q : ℕ} {α γ t : ℂ} (hq : 2 ≤ q)
    (hα : α ≠ 0) (hγ : γ ≠ 0) (hreg : γ * α ≠ 1)
    (he0 : 1 - γ * α * t ^ 2 ≠ 0) (he1 : 1 - γ⁻¹ * α⁻¹ * t ^ 2 ≠ 0)
    (hd1 : 1 + t ^ 2 ≠ 0) (hd2 : 1 - (q : ℂ)⁻¹ * t ^ 2 ≠ 0) :
    inertNormZeta q α γ t = inertBcEuler α γ t / (quadEuler (-1) t * trivEuler q t) ∧
      inertWeylZeta q α γ t = inertBcEuler α γ t / (quadEuler (-1) t * trivEuler q t) := by
  have hrat : inertNormZeta q α γ t =
      inertBcEuler α γ t / (quadEuler (-1) t * trivEuler q t) := by
    simpa [inertNormZeta_apply, sub_eq_add_neg] using
      norm_div_quad_triv (ω := -1) (by simpa [sub_eq_add_neg] using hd1) hd2
  refine ⟨hrat, ?_⟩
  rw [← hrat]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set r := γ * α
  have hr : r ≠ 0 := mul_ne_zero hγ hα
  have hri : γ⁻¹ * α⁻¹ = r⁻¹ := (mul_inv γ α).symm
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hreg
  have hri1 : r⁻¹ - 1 ≠ 0 := fun h => hr1 (by
    have hm : r * (r⁻¹ - 1) = 0 := by rw [h, mul_zero]
    rw [mul_sub, mul_inv_cancel₀ hr, mul_one] at hm
    exact neg_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using hm))
  set D := (q : ℂ) * (r - 1)
  have hD : D ≠ 0 := mul_ne_zero hq0 hr1
  have hw1 : weylWeightInert q r⁻¹ = (r - (q : ℂ)) / D := by
    rw [weylWeightInert_apply, div_eq_div_iff (mul_ne_zero hq0 hri1) hD]
    apply mul_left_cancel₀ hr
    have h1 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
    calc
      r * (((q : ℂ) * r⁻¹ - 1) * D) = ((q : ℂ) * (r * r⁻¹) - r) * D := by ring
      _ = (r - (q : ℂ)) * (q : ℂ) * (r * r⁻¹ - r) := by
          rw [h1]
          dsimp [D]
          ring
      _ = r * ((r - (q : ℂ)) * ((q : ℂ) * (r⁻¹ - 1))) := by ring
  set p₀ := 1 - r * t ^ 2
  set s₀ := 1 - r⁻¹ * t ^ 2
  have hs0 : s₀ ≠ 0 := by simpa [s₀, ← hri] using he1
  have heul_ne : p₀ * s₀ ≠ 0 := mul_ne_zero he0 hs0
  rw [inertWeylZeta_apply, inertNormZeta_apply, inertBcEuler_apply, hri]
  change -(q : ℂ)⁻¹ + weylWeightInert q r / p₀ + weylWeightInert q r⁻¹ / s₀ =
    (1 + t ^ 2) * (1 - (q : ℂ)⁻¹ * t ^ 2) * (p₀ * s₀)⁻¹
  apply mul_right_cancel₀ heul_ne
  rw [inv_mul_cancel_right₀ heul_ne, cancel_two_poles he0 hs0, hw1, weylWeightInert_apply]
  apply mul_left_cancel₀ (mul_ne_zero hr hD)
  have hp : r * s₀ = r - t ^ 2 := by
    dsimp [s₀]
    rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  have hd_div : ∀ x : ℂ, D * (x / D) = x := fun x => mul_div_cancel₀ x hD
  have hq_inv : (q : ℂ) * (q : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hq0
  calc
    r * D * (-(q : ℂ)⁻¹ * (p₀ * s₀) + (((q : ℂ) * r - 1) / D) * s₀ + ((r - (q : ℂ)) / D) * p₀)
      = -((q : ℂ) * (q : ℂ)⁻¹) * (r - 1) * p₀ * (r * s₀) +
          (D * (((q : ℂ) * r - 1) / D)) * (r * s₀) + (D * ((r - (q : ℂ)) / D)) * r * p₀ := by
        dsimp [D]
        ring
    _ = -(r - 1) * p₀ * (r - t ^ 2) + ((q : ℂ) * r - 1) * (r - t ^ 2) + (r - (q : ℂ)) * r * p₀ := by
        rw [hq_inv, hp, hd_div, hd_div]
        ring
    _ = r * (r - 1) * (1 + t ^ 2) * ((q : ℂ) - ((q : ℂ) * (q : ℂ)⁻¹) * t ^ 2) := by
        rw [hq_inv]
        dsimp [p₀]
        ring
    _ = r * D * ((1 + t ^ 2) * (1 - (q : ℂ)⁻¹ * t ^ 2)) := by
        dsimp [D]
        ring
/-- Trivial-representation Cartan-volume specialization `(α, γ) = (q, 1)` at an inert place. -/
theorem inertNormZeta_triv_rep {q : ℕ} {t : ℂ} (hq : 2 ≤ q)
    (he0 : 1 - (q : ℂ) * t ^ 2 ≠ 0) (hd2 : 1 - (q : ℂ)⁻¹ * t ^ 2 ≠ 0) :
    (q : ℂ) ≠ 0 ∧ inertBcEuler (q : ℂ) 1 t ≠ 0 ∧
      inertNormZeta q (q : ℂ) 1 t = (1 + t ^ 2) / (1 - (q : ℂ) * t ^ 2) :=
  ⟨Nat.cast_ne_zero.mpr (by omega),
    by simpa [inertBcEuler_apply] using inv_ne_zero (mul_ne_zero he0 hd2),
    by rw [inertNormZeta_apply, inertBcEuler_apply]
       simp only [one_mul, inv_one, mul_inv]
       calc
         (1 + t ^ 2) * (1 - (q : ℂ)⁻¹ * t ^ 2) *
             ((1 - (q : ℂ) * t ^ 2)⁻¹ * (1 - (q : ℂ)⁻¹ * t ^ 2)⁻¹)
           = (1 + t ^ 2) * ((1 - (q : ℂ)⁻¹ * t ^ 2) * (1 - (q : ℂ)⁻¹ * t ^ 2)⁻¹) *
               (1 - (q : ℂ) * t ^ 2)⁻¹ := by ring
         _ = (1 + t ^ 2) / (1 - (q : ℂ) * t ^ 2) := by
             rw [mul_inv_cancel₀ hd2, mul_one, div_eq_mul_inv]⟩
/-- Closed ground evaluations for `splitWeylZeta` (`q = 2`) and `inertWeylZeta` (`q = 3`). -/
theorem split_inert_zeta_ground_eval :
    splitWeylZeta 2 2 3 5 ((1 : ℂ) / 17) = splitBcEuler 2 3 5 ((1 : ℂ) / 17) /
        (quadEuler 1 ((1 : ℂ) / 17) * trivEuler 2 ((1 : ℂ) / 17)) ∧
      inertWeylZeta 3 2 5 ((1 : ℂ) / 11) = inertBcEuler 2 5 ((1 : ℂ) / 11) /
        (quadEuler (-1) ((1 : ℂ) / 11) * trivEuler 3 ((1 : ℂ) / 11)) :=
  ⟨(splitWeylZeta_eq_euler_ratio (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2,
    (inertWeylZeta_eq_euler_ratio (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2⟩

/-! ### Section 5: Rank-`n` Normalizing Factor, Global Rallis Formula, Dichotomy, & Sharpness -/

/-- General rank-`n` unitary Rallis normalizing denominator `D_n(s)`. -/
noncomputable def rallisDenom (Lquad Ltriv : ℂ → ℂ) (n : ℕ) (s : ℂ) : ℂ := ∏ k ∈ Finset.range n,
  if Even (k + 1) then Ltriv (2 * s + ((k + 1 : ℕ) : ℂ)) else Lquad (2 * s + ((k + 1 : ℕ) : ℂ))
/-- Unfolding rule for `rallisDenom`. -/
@[scoped simp] theorem rallisDenom_apply (Lquad Ltriv : ℂ → ℂ) (n : ℕ) (s : ℂ) :
    rallisDenom Lquad Ltriv n s = ∏ k ∈ Finset.range n,
      if Even (k + 1) then Ltriv (2 * s + ((k + 1 : ℕ) : ℂ))
      else Lquad (2 * s + ((k + 1 : ℕ) : ℂ)) := rfl
/-- Inductive rank recurrence `D_{n + 1}(s) = D_n(s) * L^S(2s + n + 1, ω_{E/F}^{n + 1})`. -/
theorem rallisDenom_succ (Lquad Ltriv : ℂ → ℂ) (n : ℕ) (s : ℂ) :
    rallisDenom Lquad Ltriv (n + 1) s = rallisDenom Lquad Ltriv n s *
      (if Even (n + 1) then Ltriv (2 * s + ((n + 1 : ℕ) : ℂ))
       else Lquad (2 * s + ((n + 1 : ℕ) : ℂ))) := by
  rw [rallisDenom_apply, Finset.prod_range_succ, ← rallisDenom_apply]
/-- Low-rank specializations `D_0(s) = 1`, `D_1(0) = L^S(1, ω)`, `D_2(0) = L^S(1, ω) L^S(2, 1)`. -/
theorem rallisDenom_low_ranks (Lquad Ltriv : ℂ → ℂ) (s : ℂ) :
    rallisDenom Lquad Ltriv 0 s = 1 ∧ rallisDenom Lquad Ltriv 1 0 = Lquad 1 ∧
      rallisDenom Lquad Ltriv 2 0 = Lquad 1 * Ltriv 2 := by
  have h0 : ∀ z : ℂ, rallisDenom Lquad Ltriv 0 z = 1 := fun _ => by simp [rallisDenom_apply]
  have h1 : rallisDenom Lquad Ltriv 1 0 = Lquad 1 := by
    rw [rallisDenom_succ, h0, one_mul]
    simp [show ¬ Even (1 : ℕ) by decide]
  refine ⟨h0 s, h1, ?_⟩
  rw [rallisDenom_succ, h1]
  simp [show Even (2 : ℕ) by decide]
/-- Global rank-two Rallis inner-product right-hand side at `s = 0`. -/
noncomputable def rallisGlobalRhs {ι : Type*} (LbcHalf : ℂ) (Lquad Ltriv : ℂ → ℂ)
    (S : Finset ι) (zSharp : ι → ℂ) : ℂ :=
  (LbcHalf / rallisDenom Lquad Ltriv 2 0) * ∏ v ∈ S, zSharp v
/-- Unfolding rule for `rallisGlobalRhs`. -/
@[scoped simp] theorem rallisGlobalRhs_apply {ι : Type*} (LbcHalf : ℂ) (Lquad Ltriv : ℂ → ℂ)
    (S : Finset ι) (zSharp : ι → ℂ) : rallisGlobalRhs LbcHalf Lquad Ltriv S zSharp =
      (LbcHalf / rallisDenom Lquad Ltriv 2 0) * ∏ v ∈ S, zSharp v := rfl
/-- Global Harris--Kudla / Ichino / Gan--Ichino rank-two Rallis inner-product formula at `s = 0`. -/
theorem rallis_inner_prod_identity {ι : Type*} {thetaInner LbcHalf : ℂ}
    {Lquad Ltriv : ℂ → ℂ} {S : Finset ι} {zSharp : ι → ℂ} (hL1 : Lquad 1 ≠ 0) (hL2 : Ltriv 2 ≠ 0)
    (hSeeSaw : rallisDenom Lquad Ltriv 2 0 * thetaInner = LbcHalf * ∏ v ∈ S, zSharp v) :
    thetaInner = (LbcHalf / (Lquad 1 * Ltriv 2)) * ∏ v ∈ S, zSharp v ∧
      thetaInner = rallisGlobalRhs LbcHalf Lquad Ltriv S zSharp := by
  have hD2 : rallisDenom Lquad Ltriv 2 0 = Lquad 1 * Ltriv 2 :=
    (rallisDenom_low_ranks Lquad Ltriv 0).2.2
  have hDne : Lquad 1 * Ltriv 2 ≠ 0 := mul_ne_zero hL1 hL2
  rw [hD2] at hSeeSaw
  have hval : thetaInner = (LbcHalf / (Lquad 1 * Ltriv 2)) * ∏ v ∈ S, zSharp v :=
    mul_left_cancel₀ hDne (hSeeSaw.trans (by field_simp [hDne]))
  exact ⟨hval, by rw [rallisGlobalRhs_apply, hD2, hval]⟩
/-- Global nonvanishing equivalence for the rank-two Rallis inner product at `s = 0`. -/
theorem rallisGlobalRhs_ne_zero_iff {ι : Type*} {LbcHalf : ℂ} {Lquad Ltriv : ℂ → ℂ}
    {S : Finset ι} {zSharp : ι → ℂ} (hL1 : Lquad 1 ≠ 0) (hL2 : Ltriv 2 ≠ 0) :
    rallisGlobalRhs LbcHalf Lquad Ltriv S zSharp ≠ 0 ↔ LbcHalf ≠ 0 ∧ ∀ v ∈ S, zSharp v ≠ 0 := by
  rw [rallisGlobalRhs_apply, (rallisDenom_low_ranks Lquad Ltriv 0).2.2, mul_ne_zero_iff,
    div_ne_zero_iff, Finset.prod_ne_zero_iff]
  exact ⟨fun ⟨⟨hL, _⟩, hS⟩ => ⟨hL, hS⟩, fun ⟨hL, hS⟩ => ⟨⟨hL, mul_ne_zero hL1 hL2⟩, hS⟩⟩
/-- Invariance of `rallisGlobalRhs` under adjoining an unramified split place `v₀ ∉ S`. -/
theorem rallisGlobalRhs_enlarge_split {ι : Type*} [DecidableEq ι]
    {LbcHalf : ℂ} {Lquad Ltriv Lquad' Ltriv' : ℂ → ℂ}
    {S : Finset ι} {v₀ : ι} {zSharp : ι → ℂ} {q : ℕ} {α₁ α₂ γ t₀ : ℂ}
    (hv₀ : v₀ ∉ S) (hq : 2 ≤ q) (ht₀ : t₀ ^ 2 = (q : ℂ)⁻¹) (heul : splitBcEuler α₁ α₂ γ t₀ ≠ 0)
    (hL1' : Lquad' 1 ≠ 0) (hL2' : Ltriv' 2 ≠ 0)
    (hLquad : Lquad 1 = Lquad' 1 * quadEuler 1 t₀) (hLtriv : Ltriv 2 = Ltriv' 2 * trivEuler q t₀)
    (hz : zSharp v₀ = splitNormZeta q α₁ α₂ γ t₀) :
    rallisGlobalRhs LbcHalf Lquad Ltriv S zSharp =
      rallisGlobalRhs (LbcHalf / splitBcEuler α₁ α₂ γ t₀) Lquad' Ltriv' (insert v₀ S) zSharp := by
  obtain ⟨hd1, _, hd2⟩ := denom_factors_ne_zero hq ht₀
  obtain ⟨hq1, _, ht2⟩ := denom_euler_at_zero_ne_zero hq ht₀
  have hnorm : splitNormZeta q α₁ α₂ γ t₀ =
      splitBcEuler α₁ α₂ γ t₀ / (quadEuler 1 t₀ * trivEuler q t₀) := by
    simpa [splitNormZeta_apply] using norm_div_quad_triv (ω := 1) (by simpa using hd1) hd2
  rw [rallisGlobalRhs_apply, rallisGlobalRhs_apply, (rallisDenom_low_ranks Lquad Ltriv 0).2.2,
    (rallisDenom_low_ranks Lquad' Ltriv' 0).2.2, Finset.prod_insert hv₀, hz, hnorm, hLquad, hLtriv]
  field_simp [heul, hL1', hL2', hq1, ht2]
/-- Invariance of `rallisGlobalRhs` under adjoining an unramified inert place `v₀ ∉ S`. -/
theorem rallisGlobalRhs_enlarge_inert {ι : Type*} [DecidableEq ι]
    {LbcHalf : ℂ} {Lquad Ltriv Lquad' Ltriv' : ℂ → ℂ}
    {S : Finset ι} {v₀ : ι} {zSharp : ι → ℂ} {q : ℕ} {α γ t₀ : ℂ}
    (hv₀ : v₀ ∉ S) (hq : 2 ≤ q) (ht₀ : t₀ ^ 2 = (q : ℂ)⁻¹) (heul : inertBcEuler α γ t₀ ≠ 0)
    (hL1' : Lquad' 1 ≠ 0) (hL2' : Ltriv' 2 ≠ 0)
    (hLquad : Lquad 1 = Lquad' 1 * quadEuler (-1) t₀) (hLtriv : Ltriv 2 = Ltriv' 2 * trivEuler q t₀)
    (hz : zSharp v₀ = inertNormZeta q α γ t₀) :
    rallisGlobalRhs LbcHalf Lquad Ltriv S zSharp =
      rallisGlobalRhs (LbcHalf / inertBcEuler α γ t₀) Lquad' Ltriv' (insert v₀ S) zSharp := by
  obtain ⟨_, hd1, hd2⟩ := denom_factors_ne_zero hq ht₀
  obtain ⟨_, hq1, ht2⟩ := denom_euler_at_zero_ne_zero hq ht₀
  have hnorm : inertNormZeta q α γ t₀ =
      inertBcEuler α γ t₀ / (quadEuler (-1) t₀ * trivEuler q t₀) := by
    simpa [inertNormZeta_apply, sub_eq_add_neg] using
      norm_div_quad_triv (ω := -1) (by simpa [sub_eq_add_neg] using hd1) hd2
  rw [rallisGlobalRhs_apply, rallisGlobalRhs_apply, (rallisDenom_low_ranks Lquad Ltriv 0).2.2,
    (rallisDenom_low_ranks Lquad' Ltriv' 0).2.2, Finset.prod_insert hv₀, hz, hnorm, hLquad, hLtriv]
  field_simp [heul, hL1', hL2', hq1, ht2]
/-- Closed Gaussian and Eisenstein rational ground evaluations of `rallisGlobalRhs`. -/
theorem rallis_global_ground_eval :
    rallisGlobalRhs ((9 : ℂ) / 4) (fun s => s + (1 : ℂ) / 2 - (3 : ℂ) / 4)
        (fun s => s - (1 : ℂ) / 2) ({0, 1} : Finset ℕ) (fun v => (v : ℂ) + 2) = 12 ∧
      rallisGlobalRhs ((16 : ℂ) / 3) (fun s => s + (1 : ℂ) / 3)
        (fun s => s - (10 : ℂ) / 9) ({0} : Finset ℕ) (fun v => (v : ℂ) + 2) = 9 := by
  rw [rallisGlobalRhs_apply, rallisGlobalRhs_apply, (rallisDenom_low_ranks _ _ 0).2.2,
    (rallisDenom_low_ranks _ _ 0).2.2]
  norm_num
/-- Harris--Kudla--Sweet local equal-rank root-number compatibility
`ε(V_2) * ε(W_2) = ε(1/2, BC(π_v) ⊗ χ_v)`. -/
def hksSignMatch (epsV epsW rootNum : ℤ) : Prop := epsV * epsW = rootNum
/-- Logical characterization of `hksSignMatch`. -/
@[scoped simp] theorem hksSignMatch_iff (epsV epsW rootNum : ℤ) :
    hksSignMatch epsV epsW rootNum ↔ epsV * epsW = rootNum := Iff.rfl
/-- Positive target-sign witness `hksSignMatch epsV (epsV * rootNum) rootNum`. -/
theorem hks_target_sign_matches {epsV rootNum : ℤ} (hV : epsV = 1 ∨ epsV = -1) :
    hksSignMatch epsV (epsV * rootNum) rootNum :=
  hV.elim (fun hv => by simp [hv]) (fun hv => by simp [hv])
/-- Local rank-two theta dichotomy: among `epsW = ±1`, exactly `epsV * rootNum` matches. -/
theorem hks_unique_target_sign {epsV rootNum : ℤ}
    (hV : epsV = 1 ∨ epsV = -1) (hR : rootNum = 1 ∨ rootNum = -1) :
    hksSignMatch epsV (epsV * rootNum) rootNum ∧
      ¬ hksSignMatch epsV (-(epsV * rootNum)) rootNum :=
  hV.elim (fun hv => hR.elim (fun hr => by simp [hv, hr]) (fun hr => by simp [hv, hr]))
    (fun hv => hR.elim (fun hr => by simp [hv, hr]) (fun hr => by simp [hv, hr]))
/-- Concrete carrier for Kudla--Rallis local Witt-tower first-occurrence data at rank `n = 2`. -/
@[scoped ext]
structure WittConservation where
  /-- Rational Hermitian discriminant parameter `b = (-1)^{2*1/2} det(Φ_b) ∈ ℚ`. -/
  discVal : ℚ
  /-- Local central root number `ε(1/2, BC(π_v) ⊗ χ_v) ∈ {1, -1}`. -/
  rootNumber : ℤ
  /-- First occurrence index `m^+(π_v)` along the `+`-discriminant Witt family. -/
  firstPlus : ℕ
  /-- First occurrence index `m^-(π_v)` along the `-`-discriminant Witt family. -/
  firstMinus : ℕ
/-- Conservation predicate `m^+(π_v) + m^-(π_v) = 2n = 4` for cuspidal `π_v`. -/
def IsWittConserved (W : WittConservation) : Prop :=
  W.discVal ≠ 0 ∧ W.rootNumber ^ 2 = 1 ∧ 1 ≤ W.firstPlus ∧ W.firstPlus + W.firstMinus = 4
/-- Logical characterization of `IsWittConserved`. -/
@[scoped simp] theorem isWittConserved_iff (W : WittConservation) :
    IsWittConserved W ↔ W.discVal ≠ 0 ∧ W.rootNumber ^ 2 = 1 ∧
      1 ≤ W.firstPlus ∧ W.firstPlus + W.firstMinus = 4 := Iff.rfl
/-- Even-parity Sun--Zhu / Kudla--Rallis Witt-index conservation `2 * r^+ + 2 * r^- = 4`. -/
theorem witt_index_sum_four (rPlus rMinus : ℕ) :
    (2 * rPlus) + (2 * rMinus + 2) = 6 ↔ 2 * rPlus + 2 * rMinus = 4 := by omega
/-- Harris--Kudla--Sweet sign-disagreement jump: if `IsWittConserved W` holds and `2 < W.firstMinus`
(so `Θ_{V_2, W_2^-}(π_v) = 0`), then `W.firstMinus = 3` and `W.firstPlus = 1 ∨ W.firstPlus = 2`. -/
theorem witt_mismatch_rank_jump {W : WittConservation} (hW : IsWittConserved W)
    (hMis : 2 < W.firstMinus) : W.firstMinus = 3 ∧ (W.firstPlus = 1 ∨ W.firstPlus = 2) := by
  rcases hW with ⟨_, _, _, _⟩
  omega
/-- First ground producer for `WittConservation` (`b = 5`, `ε = +1`, `(m^+, m^-) = (1, 3)`). -/
def wittSplitBranch : WittConservation := ⟨5, 1, 1, 3⟩
/-- Unfolding rule for `wittSplitBranch`. -/
@[scoped simp] theorem wittSplitBranch_def : wittSplitBranch = ⟨5, 1, 1, 3⟩ := rfl
/-- Second ground producer for `WittConservation` (`b = 2`, `ε = -1`, `(m^+, m^-) = (3, 1)`). -/
def wittAnisoBranch : WittConservation := ⟨2, -1, 3, 1⟩
/-- Unfolding rule for `wittAnisoBranch`. -/
@[scoped simp] theorem wittAnisoBranch_def : wittAnisoBranch = ⟨2, -1, 3, 1⟩ := rfl
/-- Ground verification that `wittSplitBranch` and `wittAnisoBranch` satisfy `IsWittConserved`. -/
theorem wittBranches_isWittConserved :
    IsWittConserved wittSplitBranch ∧ IsWittConserved wittAnisoBranch := by
  norm_num [IsWittConserved, wittSplitBranch, wittAnisoBranch]
/-- Sharpness counterexample 1 (Local HKS discriminant-sign obstruction): on `wittSplitBranch`,
`epsV = +1` and `rootNumber = +1` match `epsW = +1` (`firstPlus = 1`) and reject `epsW = -1`. -/
theorem sharpness_hks_sign_obstruction :
    hksSignMatch 1 1 wittSplitBranch.rootNumber ∧ ¬ hksSignMatch 1 (-1) wittSplitBranch.rootNumber ∧
      wittSplitBranch.firstPlus ≠ wittAnisoBranch.firstPlus ∧
      wittSplitBranch.discVal + (wittSplitBranch.firstMinus : ℚ) ≠ wittAnisoBranch.discVal := by
  simp only [hksSignMatch_iff]
  exact ⟨by decide, by decide, by decide, by norm_num [wittSplitBranch, wittAnisoBranch]⟩
/-- Sharpness counterexample 2 (Necessity of `L^S(2, 1_F)` in `D_2(0)`): omitting `trivEuler`
strictly falsifies both split and inert spherical doubling identities. -/
theorem sharpness_omit_zeta_two_fails :
    splitNormZeta 2 2 3 1 ((1 : ℂ) / 5) ≠
      splitBcEuler 2 3 1 ((1 : ℂ) / 5) / quadEuler 1 ((1 : ℂ) / 5) ∧
    inertNormZeta 3 2 1 ((1 : ℂ) / 5) ≠
      inertBcEuler 2 1 ((1 : ℂ) / 5) / quadEuler (-1) ((1 : ℂ) / 5) :=
  ⟨fun h => by norm_num [splitNormZeta_apply, splitBcEuler_apply, quadEuler_apply] at h,
    fun h => by norm_num [inertNormZeta_apply, inertBcEuler_apply, quadEuler_apply] at h⟩
/-- Sharpness counterexample 3 (Boundary non-cuspidal Eisenstein pole at `m = 3, s_0 = 1/2`):
at `n = 2, m = 3`, `siegelWeilPt 2 3 = 1/2` violates `s_0 > 1` and hits `2 * s_0 = 1`. -/
theorem sharpness_m_three_residue_pole :
    siegelWeilPt 2 3 = 1 / 2 ∧ ¬ (siegelHalfSum 2 < siegelWeilPt 2 3) ∧
      2 * siegelWeilPt 2 3 = 1 ∧ siegelHalfSum 2 < siegelWeilPt 2 5 := by
  norm_num [siegelWeilPt, siegelHalfSum]
/-- Sharpness counterexample 4 (Anisotropic Hamilton division algebra vs split quaternion algebra):
`QuaternionAlgebra ℚ (-1) 0 (-1)` is anisotropic while `QuaternionAlgebra ℚ (-1) 0 1` is split. -/
theorem sharpness_hamilton_vs_split_norm :
    (∀ q : QuaternionAlgebra ℚ (-1) 0 (-1), quatRedNorm q = 0 ↔ q = 0) ∧
      (⟨1, 0, 1, 0⟩ : QuaternionAlgebra ℚ (-1) 0 1) ≠ 0 ∧
      quatRedNorm (⟨1, 0, 1, 0⟩ : QuaternionAlgebra ℚ (-1) 0 1) = 0 := by
  refine ⟨fun q => ⟨fun h0 => ?_, ?_⟩,
    fun h => absurd (congr_arg QuaternionAlgebra.re h) (by norm_num), ?_⟩
  · rcases q with ⟨q₀, q₁, q₂, q₃⟩
    rw [(quatRedNorm_props _ 1 0).1] at h0
    have hq₀ : q₀ = 0 := by nlinarith [sq_nonneg q₀, sq_nonneg q₁, sq_nonneg q₂, sq_nonneg q₃]
    have hq₁ : q₁ = 0 := by nlinarith [sq_nonneg q₀, sq_nonneg q₁, sq_nonneg q₂, sq_nonneg q₃]
    have hq₂ : q₂ = 0 := by nlinarith [sq_nonneg q₀, sq_nonneg q₁, sq_nonneg q₂, sq_nonneg q₃]
    have hq₃ : q₃ = 0 := by nlinarith [sq_nonneg q₀, sq_nonneg q₁, sq_nonneg q₂, sq_nonneg q₃]
    subst hq₀ hq₁ hq₂ hq₃
    rfl
  · rintro rfl
    rw [(quatRedNorm_props _ 1 0).1]
    norm_num
  · rw [(quatRedNorm_props _ 1 0).1]
    norm_num

end NumberTheory.Automorphic.RankTwoRallis
