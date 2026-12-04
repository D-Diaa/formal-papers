module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Singular Theta Exhaustion of Discrete Scalar Wallach Modules of $U(r, r)$

This module formalizes the Enright–Howe–Wallach and Kashiwara–Vergne singular theta
exhaustion of the discrete scalar Wallach representations $L(-m \omega_0)$ of $U(r, r)$
($r \ge 2$, $1 \le m \le r - 1$, plus boundary $m = 0$) and their critical Siegel–Weil
embedding $R_r(V_m) \subset I_r(s_0, \chi_m)$ at $s_0(r, m) = (m - r) / 2$:

* **Dual-pair signatures and metaplectic shift**: `compactSig`, `tubeSig`, `signatureDiag`,
  `IsPseudoUnitary`, `normSq_det_of_pseudoUnitary`, `metaplecticShift`, `singularCorank`,
  `wallachCoord`, `siegelPoint`, `DualPair`, `IsSingularPair`, and `IsBoundaryPair`.
* **Kashiwara–Vergne pairing and depth filtration**: `holoPairing`, `sesquiPairing`,
  `rank_holoPairing_le`, `det_minor_holoPairing_eq_zero`, `HasDepthLe`, `bideterminant`,
  `occursInTheta_iff_hasDepthLe`, `occursInTheta_minorPart_iff`, and `theta_multiplicity_one`.
* **Critical Siegel–Weil intertwining operator**: `DomPart`, `tauFactor`, `modeScale`,
  `intertwiningOp`, `intertwiningOp_ne_smul_id`, `ker_intertwiningOp_eq_minor`,
  `siegelWeilImage_eq_wallach`, `kudlaPairing`, and `unique_maximal_unitary_sub`.
* **Singular exhaustion and sharpness**: `SingularIndex`, `critPointEquiv`,
  `weightShiftEquiv`, `exhaustionEquiv`, `exhaustion_card_and_eval`,
  `nonsingular_no_truncation`, `ker_intertwiningOp_eq_minor_iff`, and ground producers.

## References

* T. Enright, R. Howe, and N. Wallach, *A classification of unitary highest weight
  modules*, Progr. Math. 40, Birkhäuser (1983), pp. 97–143.
* M. Kashiwara and M. Vergne, *On the Segal–Shale–Weil representations and harmonic
  polynomials*, Invent. Math. 44 (1978), pp. 1–47.
* N. R. Wallach, *The analytic continuation of the discrete series II*, Trans. Amer.
  Math. Soc. 251 (1979), pp. 19–37.
* S. T. Lee and C.-B. Zhu, *Degenerate principal series and local theta correspondence*,
  Trans. Amer. Math. Soc. 350 (1998), pp. 5017–5046.
-/

@[expose] public section

open Matrix Complex
open scoped BigOperators

namespace RepresentationTheory.RealReductive.SingularThetaExhaustion

/-! ### Compact-Noncompact Dual-Pair Signatures and Metaplectic Weight Shift -/

section DualPairSignatures

/-- Canonical definite Hermitian signature `(m, 0)` of `U(m) = U(m, 0)`. -/
def compactSig (m : ℕ) : ℕ × ℕ := (m, 0)

/-- First coordinate projection of the definite compact signature `compactSig m`. -/
@[scoped simp] theorem compactSig_fst (m : ℕ) : (compactSig m).1 = m := rfl

/-- Vanishing negative signature component of `compactSig m`. -/
@[scoped simp] theorem compactSig_snd (m : ℕ) : (compactSig m).2 = 0 := rfl

/-- Canonical split Hermitian tube signature `(r, r)` of `U(r, r)`. -/
def tubeSig (r : ℕ) : ℕ × ℕ := (r, r)

/-- Positive and negative signature components of `tubeSig r`. -/
@[scoped simp] theorem tubeSig_components (r : ℕ) :
    (tubeSig r).1 = r ∧ (tubeSig r).2 = r := ⟨rfl, rfl⟩

/-- Diagonal Hermitian signature matrix `J_{p, q} = diag(I_p, -I_q)` on `ℂ^(p + q)`. -/
def signatureDiag (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℂ :=
  Matrix.diagonal fun i : Fin (p + q) => if i.val < p then (1 : ℂ) else -1

/-- Involution identity `J_{p, q}^2 = I_{p + q}` for the Hermitian signature matrix. -/
theorem signatureDiag_sq (p q : ℕ) : signatureDiag p q * signatureDiag p q = 1 := by
  unfold signatureDiag
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val < p
    · simp [hi]
    · simp [hi]
  · simp [hij]

/-- Nonvanishing of `det J_{p, q}` for every Hermitian signature `(p, q)`. -/
theorem det_signatureDiag_ne_zero (p q : ℕ) : (signatureDiag p q).det ≠ 0 := by
  intro hdet
  have hsq := congrArg Matrix.det (signatureDiag_sq p q)
  rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at hsq
  exact zero_ne_one hsq

/-- Membership predicate for `U(p, q)`: `g^H J_{p, q} g = J_{p, q}`. -/
def IsPseudoUnitary (p q : ℕ) (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) : Prop :=
  g.conjTranspose * signatureDiag p q * g = signatureDiag p q

/-- The identity matrix belongs to `U(p, q)` for every signature `(p, q)`. -/
theorem isPseudoUnitary_one (p q : ℕ) : IsPseudoUnitary p q 1 := by
  unfold IsPseudoUnitary
  rw [Matrix.conjTranspose_one, one_mul, mul_one]

/-- Closure of `IsPseudoUnitary p q` under matrix multiplication. -/
theorem isPseudoUnitary_mul {p q : ℕ} {g h : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hg : IsPseudoUnitary p q g) (hh : IsPseudoUnitary p q h) :
    IsPseudoUnitary p q (g * h) := by
  unfold IsPseudoUnitary at hg hh ⊢
  rw [Matrix.conjTranspose_mul, show h.conjTranspose * g.conjTranspose * signatureDiag p q *
      (g * h) = h.conjTranspose * (g.conjTranspose * signatureDiag p q * g) * h by
    simp only [Matrix.mul_assoc], hg, hh]

/-- Every pseudo-unitary matrix `g ∈ U(p, q)` satisfies `|det g|^2 = 1`. -/
theorem normSq_det_of_pseudoUnitary {p q : ℕ} {g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hg : IsPseudoUnitary p q g) : Complex.normSq g.det = 1 := by
  have hdet := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hdet
  have hcancel : (star g.det * g.det - 1) * (signatureDiag p q).det = 0 := by
    linear_combination hdet
  have hunit : star g.det * g.det = 1 :=
    (mul_eq_zero.mp hcancel).elim sub_eq_zero.mp fun hJ =>
      False.elim (det_signatureDiag_ne_zero p q hJ)
  simpa [Complex.normSq_apply, Complex.mul_re] using congrArg Complex.re hunit

/-- At definite signature `(m, 0)`, `IsPseudoUnitary m 0 g` reduces to `g^H g = I`. -/
theorem compact_pseudoUnitary_iff (m : ℕ) (g : Matrix (Fin (m + 0)) (Fin (m + 0)) ℂ) :
    IsPseudoUnitary m 0 g ↔ g.conjTranspose * g = 1 := by
  unfold IsPseudoUnitary signatureDiag
  have hJ : (Matrix.diagonal fun i : Fin (m + 0) => if i.val < m then (1 : ℂ) else -1) = 1 := by
    rw [← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => by simp)
  rw [hJ, mul_one]

/-- Metaplectic determinant highest-weight shift `-m` along `ω_0` for `U(m, 0)`. -/
def metaplecticShift (m : ℕ) : ℤ := -(m : ℤ)

/-- Vanishing metaplectic weight shift for `m = 0`. -/
@[scoped simp] theorem metaplecticShift_zero : metaplecticShift 0 = 0 := rfl

/-- Strict negativity of `metaplecticShift m` for `1 ≤ m`. -/
theorem metaplecticShift_neg {m : ℕ} (hm : 1 ≤ m) : metaplecticShift m < 0 := by
  unfold metaplecticShift
  omega

/-- Singular corank `r - m` measuring determinantal rank deficiency on `U(r, r)`. -/
def singularCorank (r m : ℕ) : ℕ := r - m

/-- Guarded rank decomposition `singularCorank r m + m = r` under `m ≤ r` and `1 ≤ r`. -/
theorem singularCorank_add {r m : ℕ} (hmr : m ≤ r) (hr : 1 ≤ r) :
    singularCorank r m + m = r := by
  have hr_pos : 0 < r := hr
  unfold singularCorank
  omega

/-- Positivity of `singularCorank r m` in the singular range `m < r` (`1 ≤ r`). -/
theorem singularCorank_pos {r m : ℕ} (hm : m < r) (hr : 1 ≤ r) :
    1 ≤ singularCorank r m := by
  have hr_pos : 0 < r := hr
  unfold singularCorank
  omega

/-- Holomorphic `K`-type highest-weight coordinate `(d_i : ℤ) - m` of a partition `d`. -/
def wallachCoord {r : ℕ} (m : ℕ) (d : Fin r → ℕ) (i : Fin r) : ℤ :=
  (d i : ℤ) + metaplecticShift m

/-- Vacuum `K`-type (`d = 0`) evaluates on every coordinate to `-m`. -/
@[scoped simp] theorem wallachCoord_vacuum {r : ℕ} (m : ℕ) (i : Fin r) :
    wallachCoord m (0 : Fin r → ℕ) i = metaplecticShift m := by simp [wallachCoord]

/-- Injectivity of `wallachCoord m` at fixed compact rank `m`. -/
theorem wallachCoord_injective {r : ℕ} (m : ℕ) :
    Function.Injective (wallachCoord (r := r) m) := by
  intro d₁ d₂ hEq
  funext i
  have hi : wallachCoord m d₁ i = wallachCoord m d₂ i := congrFun hEq i
  unfold wallachCoord at hi
  omega

/-- Critical Siegel–Weil evaluation point `s_0(r, m) = (m - r) / 2 ∈ ℝ`. -/
noncomputable def siegelPoint (r m : ℕ) : ℝ := ((m : ℝ) - (r : ℝ)) / 2

/-- Strict negativity `s_0(r, m) < 0` throughout the singular range `m < r`. -/
theorem siegelPoint_neg {r m : ℕ} (hm : m < r) : siegelPoint r m < 0 := by
  unfold siegelPoint
  have hlt : (m : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hm
  linarith

/-- Nonnegativity `0 ≤ s_0(r, m)` in the nonsingular range `r ≤ m`. -/
theorem siegelPoint_nonneg {r m : ℕ} (hrm : r ≤ m) : 0 ≤ siegelPoint r m := by
  unfold siegelPoint
  have hle : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrm
  linarith

/-- Complex-determinant spectral identity `2 (s_0(r, m) + r / 2) = m` on `GL_r(ℂ)`. -/
@[scoped simp] theorem siegelPoint_spectral_shift (r m : ℕ) :
    2 * (siegelPoint r m + (r : ℝ) / 2) = (m : ℝ) := by
  unfold siegelPoint
  ring

/-- Pure-data numerical invariants of a Howe–Siegel–Weil dual-pair configuration. -/
structure DualPair where
  /-- Split Hermitian tube rank `r` of `U(r, r)`. -/
  tubeRank : ℕ
  /-- Compact dual-pair rank `m` of `U(m, 0)`. -/
  compactRank : ℕ
  /-- Fock polynomial degree truncation cutoff `D > r`. -/
  truncDeg : ℕ
  /-- Metaplectic determinant weight shift `-m ∈ ℤ` along `ω_0`. -/
  detShift : ℤ
  /-- Critical Siegel–Weil parameter `s_0 = (m - r) / 2 ∈ ℝ`. -/
  critParam : ℝ

/-- Admissibility predicate for a non-trivial singular dual-pair configuration. -/
def IsSingularPair (P : DualPair) : Prop :=
  1 ≤ P.compactRank ∧ P.compactRank < P.tubeRank ∧ P.tubeRank < P.truncDeg ∧
    P.detShift = metaplecticShift P.compactRank ∧
    P.critParam = siegelPoint P.tubeRank P.compactRank

/-- Admissibility predicate for the boundary trivial-lift configuration `m = 0`. -/
def IsBoundaryPair (P : DualPair) : Prop :=
  2 ≤ P.tubeRank ∧ P.compactRank = 0 ∧ P.tubeRank < P.truncDeg ∧
    P.detShift = 0 ∧ P.critParam = siegelPoint P.tubeRank 0

/-- Spectral and rank bounds implied by `IsSingularPair`. -/
theorem isSingularPair_bounds {P : DualPair} (hP : IsSingularPair P) :
    2 ≤ P.tubeRank ∧ P.detShift < 0 ∧ P.critParam < 0 ∧
      1 ≤ singularCorank P.tubeRank P.compactRank := by
  rcases hP with ⟨hm1, hmr, hdeg, hdet, hcrit⟩
  have hdeg_gt : 2 < P.truncDeg := lt_of_le_of_lt (by omega) hdeg
  exact ⟨by omega, hdet ▸ metaplecticShift_neg hm1, hcrit ▸ siegelPoint_neg hmr,
    singularCorank_pos hmr (by omega)⟩

/-- Spectral negativity and full corank implied by `IsBoundaryPair`. -/
theorem isBoundaryPair_props {P : DualPair} (hP : IsBoundaryPair P) :
    P.critParam < 0 ∧ singularCorank P.tubeRank P.compactRank = P.tubeRank := by
  rcases hP with ⟨hr2, hm0, hdeg, _, hcrit⟩
  have hdeg_gt : 2 < P.truncDeg := lt_of_le_of_lt hr2 hdeg
  exact ⟨hcrit ▸ siegelPoint_neg (by omega), hm0 ▸ rfl⟩

end DualPairSignatures

/-! ### Kashiwara–Vergne Invariant Bilinear Pairing and Pluriharmonic Depth Filtration -/

section KashiwaraVergneSpectrum

/-- Holomorphic Kashiwara–Vergne bilinear `r × r` pairing `Z^T W` (`Z, W ∈ M_{m × r}(ℂ)`). -/
def holoPairing {m r : ℕ} (Z W : Matrix (Fin m) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Z.transpose * W

/-- Sesquilinear Hermitian `r × r` pairing `Z^H W` (`Z, W ∈ M_{m × r}(ℂ)`). -/
def sesquiPairing {m r : ℕ} (Z W : Matrix (Fin m) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Z.conjTranspose * W

/-- Left `U(m)`-invariance of `sesquiPairing`: `(g Z)^H (g W) = Z^H W`. -/
theorem sesquiPairing_unitary_inv {m r : ℕ}
    (g : Matrix.unitaryGroup (Fin m) ℂ) (Z W : Matrix (Fin m) (Fin r) ℂ) :
    sesquiPairing (g.1 * Z) (g.1 * W) = sesquiPairing Z W := by
  unfold sesquiPairing
  have hg : g.1.conjTranspose * g.1 = (1 : Matrix (Fin m) (Fin m) ℂ) := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp g.2
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g.1.conjTranspose,
    hg, Matrix.one_mul]

/-- Contragredient-standard left `U(m)` invariance identity for the bilinear map `holoPairing`. -/
theorem holoPairing_unitary_inv {m r : ℕ}
    (g : Matrix.unitaryGroup (Fin m) ℂ) (Z W : Matrix (Fin m) (Fin r) ℂ) :
    holoPairing (g.1.map star * Z) (g.1 * W) = holoPairing Z W := by
  unfold holoPairing
  have hg : g.1.conjTranspose * g.1 = (1 : Matrix (Fin m) (Fin m) ℂ) := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp g.2
  have htr : (g.1.map star).transpose = g.1.conjTranspose := rfl
  rw [Matrix.transpose_mul, htr, Matrix.mul_assoc, ← Matrix.mul_assoc g.1.conjTranspose,
    hg, Matrix.one_mul]

/-- Right `GL_r(ℂ) × GL_r(ℂ)`-equivariance `(Z k₁^T)^T (W k₂) = k₁ (Z^T W) k₂`. -/
theorem holoPairing_equivariant {m r : ℕ} (Z W : Matrix (Fin m) (Fin r) ℂ)
    (k₁ k₂ : Matrix (Fin r) (Fin r) ℂ) :
    holoPairing (Z * k₁.transpose) (W * k₂) = k₁ * holoPairing Z W * k₂ := by
  unfold holoPairing
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Determinantal rank bound `(Z^T W).rank ≤ m`. -/
theorem rank_holoPairing_le {m r : ℕ} (Z W : Matrix (Fin m) (Fin r) ℂ) :
    (holoPairing Z W).rank ≤ m :=
  le_trans (Matrix.rank_mul_le_left Z.transpose W) (Matrix.rank_le_width Z.transpose)

/-- Cauchy–Binet minor vanishing: every `(k + 1) × (k + 1)` minor vanishes for `k ≥ m`. -/
theorem det_minor_holoPairing_eq_zero {m r k : ℕ} (hmk : m ≤ k)
    (Z W : Matrix (Fin m) (Fin r) ℂ) (ρ γ : Fin (k + 1) ↪ Fin r) :
    ((holoPairing Z W).submatrix ρ γ).det = 0 :=
  (Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp
    (le_trans (rank_holoPairing_le Z W) hmk)) ρ γ

/-- Leading `k × k` principal minor `det_k(X)` of an `r × r` complex matrix (`k ≤ r`). -/
def leadingMinor {r : ℕ} (k : ℕ) (hk : k ≤ r) (X : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  (X.submatrix (Fin.castLE hk) (Fin.castLE hk)).det

/-- Vanishing of every leading `k × k` principal minor of `Z^T W` once `m < k ≤ r`. -/
theorem leadingMinor_holoPairing_zero {m r k : ℕ} (hmk : m < k) (hkr : k ≤ r)
    (Z W : Matrix (Fin m) (Fin r) ℂ) :
    leadingMinor k hkr (holoPairing Z W) = 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let emb : Fin (k' + 1) ↪ Fin r :=
    ⟨Fin.castLE hkr, fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩
  exact det_minor_holoPairing_eq_zero (by omega) Z W emb emb

/-- Standard `m × r` coordinate frame matrix `E_{m, r}` with `(E_{m, r})_{a, i} = δ_{a, i}`. -/
def stdFrame (m r : ℕ) : Matrix (Fin m) (Fin r) ℂ :=
  Matrix.of fun a i => if a.val = i.val then (1 : ℂ) else 0

private lemma holoPairing_diag_stdFrame (m r : ℕ) (t : Fin m → ℂ) :
    holoPairing (stdFrame m r) (Matrix.diagonal t * stdFrame m r) =
      Matrix.diagonal fun i : Fin r => if hi : i.val < m then t ⟨i.val, hi⟩ else 0 := by
  ext i j
  simp only [holoPairing, stdFrame, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases him : i.val < m
    · simp only [him, ↓reduceDIte, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨i.val, him⟩ : Fin m)]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single (⟨i.val, him⟩ : Fin m)]
        · simp
        · exact fun b hbMem hbNe => by simp [hbNe.symm]
        · exact fun hmem => False.elim (hmem (Finset.mem_univ _))
      · exact fun a haMem haNe => by simp [show a.val ≠ i.val from fun hv => haNe (Fin.ext hv)]
      · exact fun hmem => False.elim (hmem (Finset.mem_univ _))
    · simp only [him, ↓reduceDIte, ↓reduceIte]
      refine Finset.sum_eq_zero fun a haMem => ?_
      have halt : a.val < m := a.2
      simp [show a.val ≠ i.val by omega]
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun a haMem => ?_
    by_cases hai : a.val = i.val
    · simp only [hai, ↓reduceIte, one_mul]
      refine Finset.sum_eq_zero fun b hbMem => ?_
      by_cases hab : a = b
      · subst hab
        simp [show ¬ (a.val = j.val) from fun hv => hij (Fin.ext (hai.symm.trans hv))]
      · simp [hab]
    · simp [hai]

/-- On `stdFrame m r`, `holoPairing` evaluates to `diag(1, …, 1, 0, …, 0)`. -/
theorem holoPairing_stdFrame (m r : ℕ) :
    holoPairing (stdFrame m r) (stdFrame m r) =
      Matrix.diagonal fun i : Fin r => if i.val < m then (1 : ℂ) else 0 := by
  have h1 := holoPairing_diag_stdFrame m r (fun a => (1 : ℂ))
  rw [Matrix.diagonal_one, Matrix.one_mul] at h1
  rw [h1]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  by_cases him : i.val < m
  · simp [him]
  · simp [him]

private lemma leadingMinor_diagonal {r k : ℕ} (hk : k ≤ r) (t : Fin r → ℂ) :
    leadingMinor k hk (Matrix.diagonal t) = ∏ j : Fin k, t (Fin.castLE hk j) := by
  unfold leadingMinor
  have hsub : (Matrix.diagonal t).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      Matrix.diagonal fun j : Fin k => t (Fin.castLE hk j) := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab, show Fin.castLE hk a ≠ Fin.castLE hk b from
        fun hc => hab (Fin.ext (by simpa using congrArg Fin.val hc))]
  rw [hsub, Matrix.det_diagonal]

/-- Nonvanishing leading principal minors `det_k((stdFrame m r)^T (stdFrame m r)) = 1` (`k ≤ m`). -/
theorem leadingMinor_stdFrame_eq_one {m r k : ℕ} (hkm : k ≤ m) (hmr : m ≤ r) :
    leadingMinor k (le_trans hkm hmr)
      (holoPairing (stdFrame m r) (stdFrame m r)) = 1 := by
  rw [holoPairing_stdFrame m r, leadingMinor_diagonal]
  exact Finset.prod_eq_one fun j hjMem => by simp [lt_of_lt_of_le j.2 hkm]

/-- Depth bound predicate `HasDepthLe m d`: `d_i = 0` for all `i ≥ m`. -/
def HasDepthLe {r : ℕ} (m : ℕ) (d : Fin r → ℕ) : Prop :=
  ∀ i : Fin r, m ≤ i.val → d i = 0

/-- Scoped decidability instance for `HasDepthLe m d`. -/
scoped instance instDecidableHasDepthLe {r : ℕ} (m : ℕ) (d : Fin r → ℕ) :
    Decidable (HasDepthLe m d) := by
  unfold HasDepthLe
  infer_instance

/-- The vacuum partition `0` has depth `≤ m` for every `m`. -/
@[scoped simp] theorem hasDepthLe_zero (r m : ℕ) : HasDepthLe m (0 : Fin r → ℕ) :=
  fun i => Function.const _ (Pi.zero_apply i)

private lemma hasDepthLe_mono {r m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {d : Fin r → ℕ}
    (hd : HasDepthLe m₁ d) : HasDepthLe m₂ d :=
  fun i hi => hd i (le_trans hm hi)

private lemma hasDepthLe_of_rank_le {r m : ℕ} (hrm : r ≤ m) (d : Fin r → ℕ) :
    HasDepthLe m d := by
  intro i hi
  have hilt : i.val < r := i.2
  omega

private lemma hasDepthLe_zero_iff {r : ℕ} (d : Fin r → ℕ) : HasDepthLe 0 d ↔ d = 0 := by
  refine ⟨fun hd => funext fun i => hd i (Nat.zero_le i.val), ?_⟩
  rintro rfl
  exact hasDepthLe_zero r 0

/-- For `Antitone d` and `m < r`, `¬ HasDepthLe m d ↔ 1 ≤ d_m`. -/
theorem not_hasDepthLe_iff_pos {r m : ℕ} (hm : m < r) {d : Fin r → ℕ} (hd : Antitone d) :
    ¬ HasDepthLe m d ↔ 1 ≤ d ⟨m, hm⟩ := by
  unfold HasDepthLe
  constructor
  · intro hnot
    push Not at hnot
    rcases hnot with ⟨i, him, hdi⟩
    have hmono : d i ≤ d ⟨m, hm⟩ := hd him
    omega
  · intro hpos hall
    have hzero : d ⟨m, hm⟩ = 0 := hall ⟨m, hm⟩ (le_refl m)
    omega

/-- Guarded adjacent step-exponent `d_i - d_{i+1}` (with `d_{r-1}` at `i = r - 1`). -/
def stepExp {r : ℕ} (d : Fin r → ℕ) (i : Fin r) : ℕ :=
  if h : i.val + 1 < r then d i - d ⟨i.val + 1, h⟩ else d i

/-- Vanishing of `stepExp` on the vacuum partition `0`. -/
@[scoped simp] theorem stepExp_zero {r : ℕ} (i : Fin r) :
    stepExp (0 : Fin r → ℕ) i = 0 := by
  unfold stepExp
  by_cases h : i.val + 1 < r
  · simp [h]
  · simp [h]

/-- Highest-weight Capelli / Gauss–Bruhat bideterminant `Δ_d(X)` on `M_{r × r}(ℂ)`. -/
def bideterminant {r : ℕ} (d : Fin r → ℕ) (X : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  ∏ i : Fin r, leadingMinor (i.val + 1) i.2 X ^ stepExp d i

/-- Vacuum evaluation `bideterminant 0 X = 1`. -/
@[scoped simp] theorem bideterminant_zero {r : ℕ} (X : Matrix (Fin r) (Fin r) ℂ) :
    bideterminant (0 : Fin r → ℕ) X = 1 := by simp [bideterminant]

/-- Torus character formula: for `Antitone d`, `Δ_d(diag(t)) = ∏_{i < r} t_i^{d_i}`. -/
theorem bideterminant_diagonal {r : ℕ} {d : Fin r → ℕ}
    (hd : Antitone d) (t : Fin r → ℂ) :
    bideterminant d (Matrix.diagonal t) = ∏ i : Fin r, t i ^ d i := by
  induction r with
  | zero => simp [bideterminant]
  | succ r ih =>
      unfold bideterminant
      rw [Fin.prod_univ_castSucc]
      let d' : Fin r → ℕ := fun i => d (Fin.castSucc i) - d (Fin.last r)
      have hd' : Antitone d' := fun i j hij => by
        have hmono := hd (Fin.castSucc_le_castSucc_iff.mpr hij)
        dsimp [d']
        omega
      have hstep : ∀ i : Fin r, stepExp d (Fin.castSucc i) = stepExp d' i := by
        intro i
        unfold stepExp
        simp only [Fin.val_castSucc]
        have hi1 : i.val + 1 < r + 1 := Nat.add_lt_add_right i.2 1
        simp only [hi1, ↓reduceDIte]
        by_cases hi : i.val + 1 < r
        · have h1 : d (Fin.last r) ≤ d ⟨i.val + 1, hi1⟩ := hd (Fin.le_last _)
          have h2 : d ⟨i.val + 1, hi1⟩ ≤ d (Fin.castSucc i) := hd (Nat.le_succ i.val)
          have heq : (⟨i.val + 1, hi1⟩ : Fin (r + 1)) = Fin.castSucc ⟨i.val + 1, hi⟩ :=
            Fin.ext rfl
          simp only [hi, ↓reduceDIte, d']
          rw [heq] at h1 h2 ⊢
          omega
        · simp only [hi, ↓reduceDIte, d']
          have hilt : i.val < r := i.2
          rw [show (⟨i.val + 1, hi1⟩ : Fin (r + 1)) = Fin.last r from
            Fin.ext (show i.val + 1 = r by omega)]
      have hminor : ∀ i : Fin r,
          leadingMinor ((Fin.castSucc i).val + 1) (Fin.castSucc i).2 (Matrix.diagonal t) =
            leadingMinor (i.val + 1) i.2
              (Matrix.diagonal fun j : Fin r => t (Fin.castSucc j)) := fun i => by
        rw [leadingMinor_diagonal, leadingMinor_diagonal]
        exact Finset.prod_congr rfl fun j hjMem => rfl
      have hpref : (∏ i : Fin r,
          leadingMinor ((Fin.castSucc i).val + 1) (Fin.castSucc i).2
            (Matrix.diagonal t) ^ stepExp d (Fin.castSucc i)) =
          ∏ i : Fin r, t (Fin.castSucc i) ^ d' i := by
        rw [← ih hd' (fun j : Fin r => t (Fin.castSucc j)), bideterminant]
        exact Finset.prod_congr rfl fun i hiMem => by rw [hminor i, hstep i]
      have hlast_exp : stepExp d (Fin.last r) = d (Fin.last r) := by simp [stepExp]
      have hlast_min :
          leadingMinor ((Fin.last r).val + 1) (Fin.last r).2 (Matrix.diagonal t) =
            (∏ i : Fin r, t (Fin.castSucc i)) * t (Fin.last r) := by
        rw [leadingMinor_diagonal]
        simp_rw [show ∀ j : Fin (r + 1), Fin.castLE (Fin.last r).2 j = j from fun j => Fin.ext rfl]
        exact Fin.prod_univ_castSucc t
      rw [hpref, hlast_exp, hlast_min, mul_pow, ← Finset.prod_pow, ← mul_assoc,
        ← Finset.prod_mul_distrib]
      have hcomb :
          (∏ x : Fin r, t (Fin.castSucc x) ^ d' x * t (Fin.castSucc x) ^ d (Fin.last r)) =
            ∏ x : Fin r, t (Fin.castSucc x) ^ d (Fin.castSucc x) := by
        refine Finset.prod_congr rfl fun i hiMem => ?_
        have hle : d (Fin.last r) ≤ d (Fin.castSucc i) := hd (Fin.le_last _)
        have hadd : d' i + d (Fin.last r) = d (Fin.castSucc i) := by
          dsimp [d']
          omega
        rw [← pow_add, hadd]
      rw [hcomb]
      exact (Fin.prod_univ_castSucc (fun j : Fin (r + 1) => t j ^ d j)).symm

/-- Occurrence predicate `OccursInTheta m d`: `Δ_d(Z^T W)` is not identically zero. -/
def OccursInTheta {r : ℕ} (m : ℕ) (d : Fin r → ℕ) : Prop :=
  ∃ Z W : Matrix (Fin m) (Fin r) ℂ, bideterminant d (holoPairing Z W) ≠ 0

/-- Kashiwara–Vergne pluriharmonic `K`-type theorem: for `m ≤ r` and `Antitone d`,
`OccursInTheta m d ↔ HasDepthLe m d`. -/
theorem occursInTheta_iff_hasDepthLe {r m : ℕ} (hmr : m ≤ r)
    {d : Fin r → ℕ} (hd : Antitone d) :
    OccursInTheta m d ↔ HasDepthLe m d := by
  have hmr_bound : m ≤ r := hmr
  constructor
  · intro hocc
    by_contra hnot
    rcases hocc with ⟨Z, W, hne⟩
    apply hne
    have hhm : m < r := by
      by_contra hge
      exact hnot (hasDepthLe_of_rank_le (by omega) d)
    let S : Finset (Fin r) := Finset.univ.filter fun i : Fin r => m ≤ i.val ∧ 1 ≤ d i
    have hS_ne : S.Nonempty :=
      ⟨⟨m, hhm⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_refl m, (not_hasDepthLe_iff_pos hhm hd).mp hnot⟩⟩
    obtain ⟨i_max, hi_eq⟩ : ∃ x : Fin r, x = S.max' hS_ne := ⟨S.max' hS_ne, rfl⟩
    have hi_mem : i_max ∈ S := hi_eq ▸ Finset.max'_mem S hS_ne
    rcases (Finset.mem_filter.mp hi_mem).2 with ⟨him, hdi_pos⟩
    have hexp_pos : 1 ≤ stepExp d i_max := by
      unfold stepExp
      by_cases hlt : i_max.val + 1 < r
      · simp only [hlt, ↓reduceDIte]
        have hnext_zero : d ⟨i_max.val + 1, hlt⟩ = 0 := by
          by_contra hnz
          have hnz_pos : 1 ≤ d ⟨i_max.val + 1, hlt⟩ := Nat.one_le_iff_ne_zero.mpr hnz
          have hmem_next : (⟨i_max.val + 1, hlt⟩ : Fin r) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_succ_of_le him, hnz_pos⟩
          have hle_max : (⟨i_max.val + 1, hlt⟩ : Fin r) ≤ i_max :=
            hi_eq ▸ Finset.le_max' S _ hmem_next
          have hval : i_max.val + 1 ≤ i_max.val := hle_max
          omega
        rw [hnext_zero]
        omega
      · simp only [hlt, ↓reduceDIte]
        exact hdi_pos
    unfold bideterminant
    apply Finset.prod_eq_zero (Finset.mem_univ i_max)
    have hm_le : m ≤ r := hmr_bound
    rw [leadingMinor_holoPairing_zero (by omega) i_max.2 Z W]
    exact zero_pow (by omega)
  · intro hdepth
    refine ⟨stdFrame m r, stdFrame m r, ?_⟩
    rw [holoPairing_stdFrame m r, bideterminant_diagonal hd]
    have hprod : (∏ i : Fin r, (if i.val < m then (1 : ℂ) else 0) ^ d i) = 1 :=
      Finset.prod_eq_one fun i hiMem => by
        by_cases him : i.val < m
        · simp [him]
        · simp [him, hdepth i (by omega)]
    rw [hprod]
    exact one_ne_zero

/-- Fundamental column partition `(1, …, 1, 0, …, 0)` of length `k` inside `Fin r → ℕ`. -/
def minorPart (r k : ℕ) : Fin r → ℕ := fun i => if i.val < k then 1 else 0

private lemma antitone_minorPart (r k : ℕ) : Antitone (minorPart r k) := by
  intro i j hij
  unfold minorPart
  by_cases hjk : j.val < k
  · have hik : i.val < k := lt_of_le_of_lt hij hjk
    simp [hik, hjk]
  · simp [hjk]

private lemma hasDepthLe_minorPart {r k m : ℕ} (hkm : k ≤ m) :
    HasDepthLe m (minorPart r k) := by
  intro i him
  unfold minorPart
  have hnot : ¬ (i.val < k) := by omega
  simp [hnot]

private lemma not_hasDepthLe_minorPart {r k m : ℕ} (hmk : m < k) (hkr : k ≤ r) :
    ¬ HasDepthLe m (minorPart r k) := by
  rw [not_hasDepthLe_iff_pos (lt_of_lt_of_le hmk hkr) (antitone_minorPart r k)]
  simp [minorPart, hmk]

/-- Fundamental `k × k` minor partition occurs in `θ_{m, r}(1_{U(m)})` iff `k ≤ m` (`k, m ≤ r`). -/
theorem occursInTheta_minorPart_iff {r m k : ℕ} (hkr : k ≤ r) (hmr : m ≤ r) :
    OccursInTheta m (minorPart r k) ↔ k ≤ m := by
  rw [occursInTheta_iff_hasDepthLe hmr (antitone_minorPart r k)]
  exact ⟨fun hd => by_contra fun hnot => not_hasDepthLe_minorPart (by omega) hkr hd,
    hasDepthLe_minorPart⟩

/-- Fundamental column partition `minorPart r k` occurs in the theta lift whenever `k ≤ m ≤ r`. -/
theorem occursInTheta_minorPart {r m k : ℕ} (hkm : k ≤ m) (hmr : m ≤ r) :
    OccursInTheta m (minorPart r k) :=
  (occursInTheta_iff_hasDepthLe hmr (antitone_minorPart r k)).mpr (hasDepthLe_minorPart hkm)

/-- Torus character evaluation of `Δ_d` on `stdFrame m r` scaled by `t : Fin m → ℂ`. -/
def torusAction (m r : ℕ) (t : Fin m → ℂ) (d : Fin r → ℕ) : ℂ :=
  bideterminant d (holoPairing (stdFrame m r) (Matrix.diagonal t * stdFrame m r))

/-- Explicit monomial character formula for `torusAction` on depth-`≤ m` partitions. -/
theorem torusAction_eq_monomial {m r : ℕ} (hmr : m ≤ r) (t : Fin m → ℂ)
    {d : Fin r → ℕ} (hd : Antitone d) (hdepth : HasDepthLe m d) :
    torusAction m r t d = ∏ a : Fin m, t a ^ d (Fin.castLE hmr a) := by
  unfold torusAction
  rw [holoPairing_diag_stdFrame m r t, bideterminant_diagonal hd]
  let emb : Fin m ↪ Fin r :=
    ⟨Fin.castLE hmr, fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩
  have hsub :
      (∏ i : Fin r, (if hi : i.val < m then t ⟨i.val, hi⟩ else 0) ^ d i) =
        ∏ i ∈ Finset.univ.map emb, (if hi : i.val < m then t ⟨i.val, hi⟩ else 0) ^ d i := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i hiUniv hiNotMem => ?_
    have hge : m ≤ i.val := by
      by_contra hlt
      apply hiNotMem
      rw [Finset.mem_map]
      exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hdepth i hge, pow_zero]
  rw [hsub, Finset.prod_map]
  refine Finset.prod_congr rfl fun a haMem => ?_
  have ha_lt : (emb a).val < m := a.2
  simp only [ha_lt, ↓reduceDIte]
  rw [show (⟨(emb a).val, ha_lt⟩ : Fin m) = a from Fin.ext rfl]
  rfl

/-- Multiplicity-one / torus weight separation theorem on `θ_{m, r}(1_{U(m)})`. -/
theorem theta_multiplicity_one {m r : ℕ} (hmr : m ≤ r) {d₁ d₂ : Fin r → ℕ}
    (hd₁ : Antitone d₁) (hd₂ : Antitone d₂)
    (hdepth₁ : HasDepthLe m d₁) (hdepth₂ : HasDepthLe m d₂)
    (htorus : ∀ t : Fin m → ℂ, torusAction m r t d₁ = torusAction m r t d₂) :
    d₁ = d₂ ∧ wallachCoord m d₁ = wallachCoord m d₂ := by
  have hd_eq : d₁ = d₂ := by
    funext i
    by_cases him : i.val < m
    · let a₀ : Fin m := ⟨i.val, him⟩
      let t₀ : Fin m → ℂ := fun a => if a = a₀ then (2 : ℂ) else 1
      have hp : ∀ d : Fin r → ℕ, (∏ a : Fin m, t₀ a ^ d (Fin.castLE hmr a)) = (2 : ℂ) ^ d i := by
        intro d
        rw [Finset.prod_eq_single a₀]
        · rw [show Fin.castLE hmr a₀ = i from Fin.ext rfl]
          simp [t₀]
        · exact fun a haMem haNe => by simp [t₀, haNe]
        · exact fun hmem => False.elim (hmem (Finset.mem_univ a₀))
      have heval := htorus t₀
      rw [torusAction_eq_monomial hmr t₀ hd₁ hdepth₁,
        torusAction_eq_monomial hmr t₀ hd₂ hdepth₂, hp d₁, hp d₂] at heval
      have hnatC : ((2 ^ d₁ i : ℕ) : ℂ) = ((2 ^ d₂ i : ℕ) : ℂ) := by simpa using heval
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (Nat.cast_injective hnatC)
    · rw [hdepth₁ i (by omega), hdepth₂ i (by omega)]
  exact ⟨hd_eq, congrArg (wallachCoord m) hd_eq⟩

end KashiwaraVergneSpectrum

/-! ### Critical Siegel–Weil Intertwining Operator and Unique Unitary Submodule -/

section SiegelWeilIntertwining

/-- Dominant (`Antitone`) `K`-type partition index type `DomPart r` of `U(r, r)`. -/
def DomPart (r : ℕ) : Type := { d : Fin r → ℕ // Antitone d }

/-- Spherical / vacuum `K`-type `0` inside `DomPart r`. -/
def vacuumPart (r : ℕ) : DomPart r :=
  ⟨0, fun i j hij => by
    have hle : i ≤ j := hij
    exact le_rfl⟩

/-- Underlying tuple of `vacuumPart r` is `0`. -/
@[scoped simp] theorem vacuumPart_val (r : ℕ) : (vacuumPart r).1 = 0 := rfl

/-- Single-row shifted Pochhammer transition factor `∏_{j < n} (2(s + r / 2) - i + j)`. -/
noncomputable def tauMode (r : ℕ) (s : ℝ) (i : Fin r) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (2 * (s + (r : ℝ) / 2) - (i.val : ℝ) + (j : ℝ))

/-- At row degree `0`, `tauMode r s i 0 = 1`. -/
@[scoped simp] theorem tauMode_zero (r : ℕ) (s : ℝ) (i : Fin r) : tauMode r s i 0 = 1 := by
  simp [tauMode]

/-- Lee–Zhu / Kudla–Rallis `K`-type intertwining transition eigenvalue `τ_r(s, d)`. -/
noncomputable def tauFactor (r : ℕ) (s : ℝ) (d : Fin r → ℕ) : ℝ :=
  ∏ i : Fin r, tauMode r s i (d i)

/-- Normalization `τ_r(s, 0) = 1` on the spherical/vacuum partition `0`. -/
@[scoped simp] theorem tauFactor_zero (r : ℕ) (s : ℝ) : tauFactor r s 0 = 1 := by simp [tauFactor]

/-- Strict positivity `0 < τ_r(s_0(r, m), d)` for every partition `d` of depth `≤ m`. -/
theorem tauFactor_siegelPoint_pos {r m : ℕ} {d : Fin r → ℕ} (hd : HasDepthLe m d) :
    0 < tauFactor r (siegelPoint r m) d := by
  unfold tauFactor tauMode
  apply Finset.prod_pos
  intro i hiMem
  rw [siegelPoint_spectral_shift]
  by_cases him : i.val < m
  · apply Finset.prod_pos
    intro j hjMem
    have hilt : (i.val : ℝ) < (m : ℝ) := Nat.cast_lt.mpr him
    have hjnonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  · rw [hd i (by omega)]
    simp

/-- Annihilation `τ_r(s_0(r, m), d) = 0` for `Antitone d` violating `HasDepthLe m d`. -/
theorem tauFactor_siegelPoint_eq_zero {r m : ℕ} {d : Fin r → ℕ}
    (hant : Antitone d) (hd : ¬ HasDepthLe m d) :
    tauFactor r (siegelPoint r m) d = 0 := by
  have hmr : m < r := by
    by_contra hge
    exact hd (hasDepthLe_of_rank_le (by omega) d)
  have hpos : 1 ≤ d ⟨m, hmr⟩ := (not_hasDepthLe_iff_pos hmr hant).mp hd
  unfold tauFactor
  apply Finset.prod_eq_zero (Finset.mem_univ (⟨m, hmr⟩ : Fin r))
  unfold tauMode
  rw [siegelPoint_spectral_shift]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < d ⟨m, hmr⟩))
  simp

/-- Critical nonvanishing dichotomy: `τ_r(s_0(r, m), d) ≠ 0 ↔ HasDepthLe m d`. -/
theorem tauFactor_ne_zero_iff_depth {r m : ℕ} {d : Fin r → ℕ} (hant : Antitone d) :
    tauFactor r (siegelPoint r m) d ≠ 0 ↔ HasDepthLe m d := by
  refine ⟨fun hne => ?_, fun hd => ne_of_gt (tauFactor_siegelPoint_pos hd)⟩
  by_contra hnot
  exact hne (tauFactor_siegelPoint_eq_zero hant hnot)

/-- Critical positivity dichotomy: `0 < τ_r(s_0(r, m), d) ↔ HasDepthLe m d`. -/
theorem tauFactor_pos_iff_depth {r m : ℕ} {d : Fin r → ℕ} (hant : Antitone d) :
    0 < tauFactor r (siegelPoint r m) d ↔ HasDepthLe m d :=
  ⟨fun hpos => (tauFactor_ne_zero_iff_depth hant).mp (ne_of_gt hpos), tauFactor_siegelPoint_pos⟩

/-- Coordinatewise diagonal `K`-type mode scaling operator on `DomPart r →₀ ℝ`. -/
noncomputable def modeScale (r : ℕ) (w : DomPart r → ℝ) :
    (DomPart r →₀ ℝ) →ₗ[ℝ] (DomPart r →₀ ℝ) :=
  Finsupp.lsum ℝ fun d : DomPart r => w d • Finsupp.lsingle d

/-- Coordinatewise evaluation formula for `modeScale r w`. -/
@[scoped simp] theorem modeScale_apply (r : ℕ) (w : DomPart r → ℝ)
    (f : DomPart r →₀ ℝ) (d : DomPart r) :
    modeScale r w f d = w d * f d := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ =>
      rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hf₁, hf₂, mul_add]
  | single d' c =>
      unfold modeScale
      rw [Finsupp.lsum_single]
      by_cases hdd : d = d'
      · subst hdd
        simp [smul_eq_mul]
      · simp [Finsupp.single_eq_of_ne hdd]

/-- Genuine non-scalar `K`-type intertwining operator `Φ_r(s)` on `DomPart r →₀ ℝ`. -/
noncomputable def intertwiningOp (r : ℕ) (s : ℝ) :
    (DomPart r →₀ ℝ) →ₗ[ℝ] (DomPart r →₀ ℝ) :=
  modeScale r fun d => tauFactor r s d.1

/-- Action of `intertwiningOp r s` on a single `K`-type basis mode `Finsupp.single d c`. -/
@[scoped simp] theorem intertwiningOp_single (r : ℕ) (s : ℝ) (d : DomPart r) (c : ℝ) :
    intertwiningOp r s (Finsupp.single d c) = Finsupp.single d (tauFactor r s d.1 * c) := by
  unfold intertwiningOp modeScale
  simp [smul_eq_mul]

/-- Coordinatewise spectral evaluation formula for `intertwiningOp r s`. -/
@[scoped simp] theorem intertwiningOp_apply (r : ℕ) (s : ℝ) (f : DomPart r →₀ ℝ) (d : DomPart r) :
    intertwiningOp r s f d = tauFactor r s d.1 * f d :=
  modeScale_apply r (fun d => tauFactor r s d.1) f d

/-- Genuine non-scalarity theorem: `intertwiningOp r s ≠ c • LinearMap.id` (`1 ≤ r`). -/
theorem intertwiningOp_ne_smul_id {r : ℕ} (hr : 1 ≤ r) (s c : ℝ) :
    intertwiningOp r s ≠ c • LinearMap.id := by
  intro hscal
  have hvac :=
    congrArg (fun L : (DomPart r →₀ ℝ) →ₗ[ℝ] (DomPart r →₀ ℝ) =>
      L (Finsupp.single (vacuumPart r) 1) (vacuumPart r)) hscal
  simp only [intertwiningOp_apply, vacuumPart_val, tauFactor_zero, Finsupp.single_eq_same,
    mul_one, LinearMap.smul_apply, LinearMap.id_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul] at hvac
  have hc1 : c = 1 := hvac.symm
  have hrow0 : ∀ n : ℕ, ∃ p : DomPart r, p.1 = fun i => if i.val = 0 then n else 0 := by
    intro n
    refine ⟨⟨fun i => if i.val = 0 then n else 0, fun i j hij => ?_⟩, rfl⟩
    by_cases hj : j.val = 0
    · have hij_val : i.val ≤ j.val := hij
      simp [show i.val = 0 by omega, hj]
    · simp [hj]
  rcases hrow0 1 with ⟨d₁, hd₁_val⟩
  rcases hrow0 2 with ⟨d₂, hd₂_val⟩
  have heval : ∀ p : DomPart r, tauFactor r s p.1 = 1 := fun p => by
    simpa [intertwiningOp_apply, hc1] using
      congrArg (fun L : (DomPart r →₀ ℝ) →ₗ[ℝ] (DomPart r →₀ ℝ) =>
        L (Finsupp.single p 1) p) hscal
  let i₀ : Fin r := ⟨0, hr⟩
  have htau_row0 : ∀ (p : DomPart r) (n : ℕ),
      (p.1 = fun i => if i.val = 0 then n else 0) →
        tauFactor r s p.1 = tauMode r s i₀ n := by
    intro p n hp_eq
    unfold tauFactor
    rw [Finset.prod_eq_single i₀]
    · simp [hp_eq, i₀]
    · intro i hiMem hiNe
      simp [hp_eq, show i.val ≠ 0 from fun hv => hiNe (Fin.ext hv), tauMode]
    · exact fun hmem => False.elim (hmem (Finset.mem_univ i₀))
  have ht₁ : 2 * (s + (r : ℝ) / 2) = 1 := by
    have h := heval d₁
    rw [htau_row0 d₁ 1 hd₁_val] at h
    simpa [tauMode, i₀] using h
  have ht₂ : (2 * (s + (r : ℝ) / 2)) * (2 * (s + (r : ℝ) / 2) + 1) = 1 := by
    have h := heval d₂
    rw [htau_row0 d₂ 2 hd₂_val] at h
    simpa [tauMode, i₀, Finset.prod_range_succ] using h
  rw [ht₁] at ht₂
  linarith

/-- Idempotent projection retaining dominant `K`-type modes of depth `≤ m`. -/
noncomputable def depthProj (r m : ℕ) : (DomPart r →₀ ℝ) →ₗ[ℝ] (DomPart r →₀ ℝ) :=
  modeScale r fun d => if HasDepthLe m d.1 then 1 else 0

/-- Coordinatewise evaluation of `depthProj r m` on dominant `K`-type modes. -/
@[scoped simp] theorem depthProj_apply (r m : ℕ) (f : DomPart r →₀ ℝ) (d : DomPart r) :
    depthProj r m f d = if HasDepthLe m d.1 then f d else 0 := by
  unfold depthProj
  rw [modeScale_apply]
  by_cases hd : HasDepthLe m d.1
  · simp [hd]
  · simp [hd]

/-- Determinantal `(m + 1) × (m + 1)` minor obstruction submodule `ker (depthProj r m)`. -/
noncomputable def minorSubmodule (r m : ℕ) : Submodule ℝ (DomPart r →₀ ℝ) :=
  LinearMap.ker (depthProj r m)

/-- Scalar Wallach `K`-type submodule `ker (id - depthProj r m)` of depth-`≤ m` modes. -/
noncomputable def wallachSubmodule (r m : ℕ) : Submodule ℝ (DomPart r →₀ ℝ) :=
  LinearMap.ker (LinearMap.id - depthProj r m)

/-- Critical Siegel–Weil image `R_r(V_m) = range(Φ_r(s_0(r, m)))`. -/
noncomputable def siegelWeilImage (r m : ℕ) : Submodule ℝ (DomPart r →₀ ℝ) :=
  LinearMap.range (intertwiningOp r (siegelPoint r m))

/-- Pointwise support characterization of membership in the kernel `minorSubmodule r m`. -/
@[scoped simp] theorem mem_minorSubmodule_iff {r m : ℕ} {f : DomPart r →₀ ℝ} :
    f ∈ minorSubmodule r m ↔ ∀ d : DomPart r, HasDepthLe m d.1 → f d = 0 := by
  unfold minorSubmodule
  rw [LinearMap.mem_ker, Finsupp.ext_iff]
  refine ⟨fun hf d hd => by simpa [hd] using hf d, fun hf d => ?_⟩
  by_cases hd : HasDepthLe m d.1
  · simp [hd, hf d hd]
  · simp [hd]

/-- Pointwise support characterization of membership in the image `wallachSubmodule r m`. -/
@[scoped simp] theorem mem_wallachSubmodule_iff {r m : ℕ} {f : DomPart r →₀ ℝ} :
    f ∈ wallachSubmodule r m ↔ ∀ d : DomPart r, ¬ HasDepthLe m d.1 → f d = 0 := by
  unfold wallachSubmodule
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, Finsupp.ext_iff]
  refine ⟨fun hf d hd => by simpa [hd] using hf d, fun hf d => ?_⟩
  by_cases hd : HasDepthLe m d.1
  · simp [hd]
  · simp [hd, hf d hd]

/-- Exact kernel identification `ker Φ_r(s_0(r, m)) = minorSubmodule r m`. -/
theorem ker_intertwiningOp_eq_minor (r m : ℕ) :
    LinearMap.ker (intertwiningOp r (siegelPoint r m)) = minorSubmodule r m := by
  ext f
  rw [LinearMap.mem_ker, Finsupp.ext_iff, mem_minorSubmodule_iff]
  constructor
  · intro hker d hd
    have hmul : tauFactor r (siegelPoint r m) d.1 * f d = 0 := by
      simpa [intertwiningOp_apply] using hker d
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt (tauFactor_siegelPoint_pos hd))
  · intro hmin d
    rw [intertwiningOp_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hd : HasDepthLe m d.1
    · rw [hmin d hd, mul_zero]
    · rw [tauFactor_siegelPoint_eq_zero d.2 hd, zero_mul]

/-- Exact Siegel–Weil image theorem: `siegelWeilImage r m = wallachSubmodule r m`. -/
theorem siegelWeilImage_eq_wallach (r m : ℕ) :
    siegelWeilImage r m = wallachSubmodule r m := by
  ext g
  rw [siegelWeilImage, LinearMap.mem_range, mem_wallachSubmodule_iff]
  constructor
  · rintro ⟨f, rfl⟩ d hd
    rw [intertwiningOp_apply, tauFactor_siegelPoint_eq_zero d.2 hd, zero_mul]
  · intro hg
    let wInv : DomPart r → ℝ := fun d =>
      if HasDepthLe m d.1 then (tauFactor r (siegelPoint r m) d.1)⁻¹ else 0
    refine ⟨modeScale r wInv g, ?_⟩
    ext d
    rw [intertwiningOp_apply, modeScale_apply]
    by_cases hd : HasDepthLe m d.1
    · simp only [wInv, hd, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (tauFactor_siegelPoint_pos hd)), one_mul]
    · rw [tauFactor_siegelPoint_eq_zero d.2 hd, zero_mul, hg d hd]

/-- Direct-sum complementary decomposition `minorSubmodule r m ⊕ siegelWeilImage r m`. -/
theorem isCompl_minor_siegelWeilImage (r m : ℕ) :
    IsCompl (minorSubmodule r m) (siegelWeilImage r m) := by
  rw [siegelWeilImage_eq_wallach]
  refine IsCompl.of_eq ?_ ?_
  · ext f
    simp only [Submodule.mem_inf, mem_minorSubmodule_iff, mem_wallachSubmodule_iff,
      Submodule.mem_bot, Finsupp.ext_iff, Finsupp.coe_zero, Pi.zero_apply]
    refine ⟨fun ⟨h₁, h₂⟩ d => ?_, fun hf => ⟨fun d hd => hf d, fun d hd => hf d⟩⟩
    by_cases hd : HasDepthLe m d.1
    · exact h₁ d hd
    · exact h₂ d hd
  · ext f
    simp only [Submodule.mem_top, iff_true]
    refine Submodule.mem_sup.mpr ⟨f - depthProj r m f, ?_, depthProj r m f, ?_, sub_add_cancel _ _⟩
    · rw [mem_minorSubmodule_iff]
      exact fun d hd => by simp [hd]
    · rw [mem_wallachSubmodule_iff]
      exact fun d hd => by simp [hd]

/-- Kudla–Rallis invariant intertwining bilinear form on `DomPart r →₀ ℝ`. -/
noncomputable def kudlaPairing (r : ℕ) (s : ℝ) (f g : DomPart r →₀ ℝ) : ℝ :=
  ∑ d ∈ f.support, tauFactor r s d.1 * f d * g d

/-- Diagonal evaluation of `kudlaPairing` on a single `K`-type basis vector. -/
@[scoped simp] theorem kudlaPairing_single (r : ℕ) (s : ℝ) (d : DomPart r) (c : ℝ) :
    kudlaPairing r s (Finsupp.single d c) (Finsupp.single d c) =
      tauFactor r s d.1 * c * c := by
  classical
  unfold kudlaPairing
  by_cases hc : c = 0
  · simp [hc]
  · simp [Finsupp.support_single, hc]

/-- `K`-isotypic homogeneity predicate on a submodule `W ≤ (DomPart r →₀ ℝ)`. -/
def IsHomogeneousSub (r : ℕ) (W : Submodule ℝ (DomPart r →₀ ℝ)) : Prop :=
  ∀ f ∈ W, ∀ d : DomPart r, Finsupp.single d (f d) ∈ W

/-- Unitarizability predicate for a `K`-homogeneous submodule under `kudlaPairing r s`. -/
def IsUnitarySub (r : ℕ) (s : ℝ) (W : Submodule ℝ (DomPart r →₀ ℝ)) : Prop :=
  IsHomogeneousSub r W ∧ ∀ f ∈ W, f ≠ 0 → 0 < kudlaPairing r s f f

/-- At `s_0(r, m)`, `siegelWeilImage r m` is a `K`-homogeneous unitary submodule. -/
theorem isUnitarySub_siegelWeilImage (r m : ℕ) :
    IsUnitarySub r (siegelPoint r m) (siegelWeilImage r m) := by
  classical
  rw [siegelWeilImage_eq_wallach]
  refine ⟨fun f hf d => ?_, fun f hf hne => ?_⟩
  · rw [mem_wallachSubmodule_iff] at hf ⊢
    intro d' hd'
    by_cases hdd : d' = d
    · subst hdd
      rw [hf d' hd', Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply]
    · exact Finsupp.single_eq_of_ne hdd
  · rw [mem_wallachSubmodule_iff] at hf
    refine Finset.sum_pos (fun d hdMem => ?_) (Finsupp.support_nonempty_iff.mpr hne)
    have hfd : f d ≠ 0 := Finsupp.mem_support_iff.mp hdMem
    have hdepth : HasDepthLe m d.1 := by_contra fun hnot => hfd (hf d hnot)
    have hprod := mul_pos (tauFactor_siegelPoint_pos hdepth) (mul_self_pos.mpr hfd)
    linarith

/-- Isotypic homogeneity property of the singular Siegel–Weil image `siegelWeilImage r m`. -/
theorem isHomogeneousSub_siegelWeilImage (r m : ℕ) :
    IsHomogeneousSub r (siegelWeilImage r m) :=
  (isUnitarySub_siegelWeilImage r m).1

/-- Every `K`-homogeneous unitary submodule at `s_0(r, m)` lies inside `siegelWeilImage r m`. -/
theorem le_siegelWeilImage_of_unitary {r m : ℕ} {W : Submodule ℝ (DomPart r →₀ ℝ)}
    (hW : IsUnitarySub r (siegelPoint r m) W) :
    W ≤ siegelWeilImage r m := by
  classical
  rw [siegelWeilImage_eq_wallach]
  rcases hW with ⟨hhom, hpos⟩
  intro f hf
  rw [mem_wallachSubmodule_iff]
  intro d hdnot
  by_contra hfd
  let v : DomPart r →₀ ℝ := Finsupp.single d (f d)
  have hv_pos : 0 < kudlaPairing r (siegelPoint r m) v v :=
    hpos v (hhom f hf d) (Finsupp.single_ne_zero.mpr hfd)
  have hv_zero : kudlaPairing r (siegelPoint r m) v v = 0 := by
    rw [kudlaPairing_single, tauFactor_siegelPoint_eq_zero d.2 hdnot, zero_mul, zero_mul]
  linarith

/-- Uniqueness of the maximal `K`-homogeneous unitary submodule at `s_0(r, m)`. -/
theorem unique_maximal_unitary_sub (r m : ℕ) (W : Submodule ℝ (DomPart r →₀ ℝ)) :
    (IsUnitarySub r (siegelPoint r m) W ∧
      ∀ U : Submodule ℝ (DomPart r →₀ ℝ), IsUnitarySub r (siegelPoint r m) U → U ≤ W) ↔
      W = siegelWeilImage r m :=
  ⟨fun ⟨hW, hmax⟩ =>
    le_antisymm
      (le_siegelWeilImage_of_unitary hW)
      (hmax (siegelWeilImage r m) (isUnitarySub_siegelWeilImage r m)),
   fun hEq => hEq ▸ ⟨isUnitarySub_siegelWeilImage r m,
    fun U hU => le_siegelWeilImage_of_unitary (W := U) hU⟩⟩

end SiegelWeilIntertwining

/-! ### Enright–Howe–Wallach Singular Exhaustion Bijections -/

section SingularExhaustionBijection

/-- Non-trivial singular compact-rank index type `{ m : ℕ // 1 ≤ m ∧ m < r }`. -/
def SingularIndex (r : ℕ) : Type := { m : ℕ // 1 ≤ m ∧ m < r }

/-- Scoped `LinearOrder` instance on `SingularIndex r` inherited from `ℕ`. -/
scoped instance instLinearOrderSingularIndex (r : ℕ) : LinearOrder (SingularIndex r) :=
  Subtype.instLinearOrder _

/-- Canonical equivalence `SingularIndex r ≃ Fin (r - 1)` (`m ↦ m - 1`). -/
def singularEquivFin (r : ℕ) : SingularIndex r ≃ Fin (r - 1) where
  toFun m := ⟨m.1 - 1, Nat.sub_lt_sub_right m.2.1 m.2.2⟩
  invFun k := ⟨k.1 + 1, ⟨Nat.le_add_left 1 k.1, by
    have hk := k.2
    omega⟩⟩
  left_inv m := Subtype.ext (Nat.sub_add_cancel m.2.1)
  right_inv k := Fin.ext (Nat.add_sub_cancel k.1 1)

/-- Coordinate formula `(singularEquivFin r m).1 = m.1 - 1`. -/
@[scoped simp] theorem singularEquivFin_val (r : ℕ) (m : SingularIndex r) :
    (singularEquivFin r m).1 = m.1 - 1 := rfl

/-- Scoped `Fintype` structure on the singular compact rank index `SingularIndex r`. -/
scoped instance instFintypeSingularIndex (r : ℕ) : Fintype (SingularIndex r) :=
  Fintype.ofEquiv (Fin (r - 1)) (singularEquivFin r).symm

/-- Scoped `Finite` instance on the singular compact rank index `SingularIndex r`. -/
scoped instance instFiniteSingularIndex (r : ℕ) : Finite (SingularIndex r) :=
  Finite.of_equiv (Fin (r - 1)) (singularEquivFin r).symm

/-- Exact `Fintype.card` of `SingularIndex r` equals `r - 1`. -/
@[scoped simp] theorem card_singularIndex (r : ℕ) : Fintype.card (SingularIndex r) = r - 1 := by
  rw [Fintype.card_congr (singularEquivFin r), Fintype.card_fin]

/-- Exact `Nat.card` of `SingularIndex r` equals `r - 1`. -/
@[scoped simp] theorem natCard_singularIndex (r : ℕ) : Nat.card (SingularIndex r) = r - 1 := by
  rw [Nat.card_eq_fintype_card, card_singularIndex]

/-- Nonemptiness count `1 ≤ Nat.card (SingularIndex r)` for tube rank `2 ≤ r`. -/
theorem natCard_singularIndex_pos {r : ℕ} (hr : 2 ≤ r) :
    1 ≤ Nat.card (SingularIndex r) := by
  rw [natCard_singularIndex]
  omega

/-- Critical negative Siegel–Weil spectral locus `{(m - r) / 2 | 1 ≤ m < r}`. -/
def CriticalSet (r : ℕ) : Set ℝ :=
  { s : ℝ | ∃ m : SingularIndex r, s = siegelPoint r m.1 }

/-- Integer scalar Wallach highest-weight shift set `{-r + 1, …, -1} ⊂ ℤ`. -/
def ShiftWeightSet (r : ℕ) : Set ℤ :=
  { w : ℤ | -(r : ℤ) < w ∧ w ≤ -1 }

/-- Family of non-trivial discrete scalar Wallach submodules `siegelWeilImage r m` (`1 ≤ m < r`). -/
def WallachFamily (r : ℕ) : Set (Submodule ℝ (DomPart r →₀ ℝ)) :=
  { W : Submodule ℝ (DomPart r →₀ ℝ) | ∃ m : SingularIndex r, W = siegelWeilImage r m.1 }

/-- Strict monotonicity of `m ↦ siegelPoint r m.1` on `SingularIndex r`. -/
theorem strictMono_siegelPoint (r : ℕ) :
    StrictMono fun m : SingularIndex r => siegelPoint r m.1 := by
  intro m₁ m₂ hm
  unfold siegelPoint
  have hlt : (m₁.1 : ℝ) < (m₂.1 : ℝ) := Nat.cast_lt.mpr hm
  linarith

/-- Strict antitonicity of `m ↦ metaplecticShift m.1` on `SingularIndex r`. -/
theorem strictAnti_metaplecticShift (r : ℕ) :
    StrictAnti fun m : SingularIndex r => metaplecticShift m.1 := by
  intro m₁ m₂ hm
  have hlt : m₁.1 < m₂.1 := hm
  change -(m₂.1 : ℤ) < -(m₁.1 : ℤ)
  omega

/-- Bijection between `SingularIndex r` and `CriticalSet r`. -/
noncomputable def critPointEquiv (r : ℕ) : SingularIndex r ≃ CriticalSet r :=
  Equiv.ofBijective
    (fun m => ⟨siegelPoint r m.1, ⟨m, rfl⟩⟩)
    ⟨fun m₁ m₂ hEq =>
      (strictMono_siegelPoint r).injective (a₁ := m₁) (a₂ := m₂) (congrArg Subtype.val hEq),
     fun s => by
      rcases s with ⟨sVal, ⟨m, rfl⟩⟩
      exact ⟨m, rfl⟩⟩

/-- Order-reversing bijection between `SingularIndex r` and `ShiftWeightSet r`. -/
def weightShiftEquiv (r : ℕ) : SingularIndex r ≃ ShiftWeightSet r where
  toFun m := ⟨metaplecticShift m.1, by
    have hm := m.2
    change -(r : ℤ) < -(m.1 : ℤ) ∧ -(m.1 : ℤ) ≤ -1
    omega⟩
  invFun w := ⟨(-w.1).natAbs, by
    have hw_gt : -(r : ℤ) < w.1 := w.2.1
    have hw_le : w.1 ≤ -1 := w.2.2
    omega⟩
  left_inv m := Subtype.ext (by
    unfold metaplecticShift
    dsimp
    omega)
  right_inv w := Subtype.ext (by
    have hw_le : w.1 ≤ -1 := w.2.2
    unfold metaplecticShift
    dsimp
    omega)

/-- Strict order-reversing equivalence property for the shift map `weightShiftEquiv r`. -/
theorem weightShiftEquiv_strictAnti {r : ℕ} {m₁ m₂ : SingularIndex r} :
    m₁ < m₂ ↔ (weightShiftEquiv r m₂).1 < (weightShiftEquiv r m₁).1 := by
  unfold weightShiftEquiv metaplecticShift
  change m₁.1 < m₂.1 ↔ -(m₂.1 : ℤ) < -(m₁.1 : ℤ)
  omega

/-- Strict submodule filtration `siegelWeilImage r m₁ < siegelWeilImage r m₂` (`m₁ < m₂ ≤ r`). -/
theorem siegelWeilImage_strict_lt {r m₁ m₂ : ℕ} (hm₁₂ : m₁ < m₂) (hm₂ : m₂ ≤ r) :
    siegelWeilImage r m₁ < siegelWeilImage r m₂ := by
  classical
  rw [siegelWeilImage_eq_wallach, siegelWeilImage_eq_wallach]
  refine lt_of_le_not_ge (fun f hf => ?_) (fun hge => ?_)
  · rw [mem_wallachSubmodule_iff] at hf ⊢
    exact fun d hd => hf d (fun hd₁ => hd (hasDepthLe_mono (le_of_lt hm₁₂) hd₁))
  · let p_mid : DomPart r := ⟨minorPart r (m₁ + 1), antitone_minorPart r (m₁ + 1)⟩
    have hmem₂ : Finsupp.single p_mid (1 : ℝ) ∈ wallachSubmodule r m₂ := by
      rw [mem_wallachSubmodule_iff]
      intro d hdnot
      exact Finsupp.single_eq_of_ne
        (fun heq => hdnot (heq ▸ hasDepthLe_minorPart (by omega : m₁ + 1 ≤ m₂)))
    have hmem₁ := (mem_wallachSubmodule_iff.mp (hge hmem₂)) p_mid
      (not_hasDepthLe_minorPart (by omega : m₁ < m₁ + 1) (by omega : m₁ + 1 ≤ r))
    rw [Finsupp.single_eq_same] at hmem₁
    exact one_ne_zero hmem₁

/-- Strict monotonicity of `m ↦ siegelWeilImage r m.1` on `SingularIndex r`. -/
theorem strictMono_siegelWeilImage (r : ℕ) :
    StrictMono fun m : SingularIndex r => siegelWeilImage r m.1 :=
  fun m₁ m₂ hm => siegelWeilImage_strict_lt (m₁ := m₁.1) hm (le_of_lt m₂.2.2)

/-- Enright–Howe–Wallach singular exhaustion bijection `SingularIndex r ≃ WallachFamily r`. -/
noncomputable def exhaustionEquiv (r : ℕ) : SingularIndex r ≃ WallachFamily r :=
  Equiv.ofBijective
    (fun m => ⟨siegelWeilImage r m.1, ⟨m, rfl⟩⟩)
    ⟨fun m₁ m₂ hEq =>
      (strictMono_siegelWeilImage r).injective (a₁ := m₁) (a₂ := m₂) (congrArg Subtype.val hEq),
     fun W => by
      rcases W with ⟨WVal, ⟨m, rfl⟩⟩
      exact ⟨m, rfl⟩⟩

/-- Exact cardinality `r - 1` and evaluation laws across the singular exhaustion bijections. -/
theorem exhaustion_card_and_eval (r : ℕ) :
    Nat.card (CriticalSet r) = r - 1 ∧ Nat.card (ShiftWeightSet r) = r - 1 ∧
      Nat.card (WallachFamily r) = r - 1 ∧
      ∀ m : SingularIndex r,
        (critPointEquiv r m).1 = siegelPoint r m.1 ∧
          (exhaustionEquiv r m).1 = siegelWeilImage r m.1 := by
  refine ⟨?_, ?_, ?_, fun m => ⟨rfl, rfl⟩⟩
  · rw [← Nat.card_congr (critPointEquiv r), natCard_singularIndex]
  · rw [← Nat.card_congr (weightShiftEquiv r), natCard_singularIndex]
  · rw [← Nat.card_congr (exhaustionEquiv r), natCard_singularIndex]

/-- Boundary `m = 0` trivial lift theorem: `siegelWeilImage r 0` is spanned by `vacuumPart r`. -/
theorem siegelWeilImage_zero_trivial (r : ℕ) :
    siegelWeilImage r 0 = Submodule.span ℝ {Finsupp.single (vacuumPart r) 1} := by
  classical
  rw [siegelWeilImage_eq_wallach]
  ext f
  rw [mem_wallachSubmodule_iff, Submodule.mem_span_singleton]
  constructor
  · intro hf
    refine ⟨f (vacuumPart r), Finsupp.ext fun d => ?_⟩
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases hdv : d = vacuumPart r
    · subst hdv
      simp
    · have hnot : ¬ HasDepthLe 0 d.1 :=
        fun hd0 => hdv (Subtype.ext ((hasDepthLe_zero_iff d.1).mp hd0))
      rw [Finsupp.single_eq_of_ne hdv, hf d hnot]
  · rintro ⟨c, rfl⟩ d hdnot
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Finsupp.single_eq_of_ne fun heq => hdnot (heq ▸ hasDepthLe_zero r 0)

end SingularExhaustionBijection

/-! ### Concrete Multi-Rank Ground Producers and Sharpness Counterexamples -/

section ConcreteProducersAndSharpness

/-- Rank-range predicate `1 ≤ m < r` for a non-trivial singular dual pair. -/
def IsSingularRank (r m : ℕ) : Prop := 1 ≤ m ∧ m < r

/-- Predicate for a dominant (`Antitone`) partition of depth `≤ m`. -/
def IsDepthDom {r : ℕ} (m : ℕ) (d : Fin r → ℕ) : Prop := Antitone d ∧ HasDepthLe m d

/-- Predicate for a dominant (`Antitone`) partition obstructed beyond depth `m`. -/
def IsObstrDom {r : ℕ} (m : ℕ) (d : Fin r → ℕ) : Prop := Antitone d ∧ ¬ HasDepthLe m d

/-- Pure-data spectral sector record at fixed tube rank `r`. -/
structure ThetaSector (r : ℕ) where
  /-- Compact dual-pair rank `m` (`1 ≤ m < r`). -/
  compactRank : ℕ
  /-- Dominant partition `part : Fin r → ℕ` occurring in `θ_{m, r}(1_{U(m)})`. -/
  part : Fin r → ℕ
  /-- Dominant partition `obstrPart : Fin r → ℕ` annihilated in `ker Φ_r(s_0)`. -/
  obstrPart : Fin r → ℕ
  /-- Critical Siegel–Weil parameter `critVal = (m - r) / 2`. -/
  critVal : ℝ
  /-- Positive Pochhammer transition eigenvalue `tauVal = τ_r(critVal, part)`. -/
  tauVal : ℝ

/-- Admissibility predicate for `ThetaSector r` (5 conjuncts projecting all 5 fields). -/
def IsThetaSector {r : ℕ} (S : ThetaSector r) : Prop :=
  IsSingularRank r S.compactRank ∧ IsDepthDom S.compactRank S.part ∧
    IsObstrDom S.compactRank S.obstrPart ∧
    S.critVal = siegelPoint r S.compactRank ∧ S.tauVal = tauFactor r S.critVal S.part

/-- Spectral positivity and obstruction vanishing implied by `IsThetaSector`. -/
theorem isThetaSector_spectral_props {r : ℕ} {S : ThetaSector r} (hS : IsThetaSector S) :
    S.critVal < 0 ∧ 0 < S.tauVal ∧
      tauFactor r S.critVal S.obstrPart = 0 ∧ S.part ≠ S.obstrPart := by
  rcases hS with ⟨⟨_, hmr⟩, ⟨_, hd_part⟩, ⟨hant_ob, hd_ob⟩, hcrit, htau⟩
  exact ⟨hcrit ▸ siegelPoint_neg hmr, htau ▸ hcrit ▸ tauFactor_siegelPoint_pos hd_part,
    hcrit ▸ tauFactor_siegelPoint_eq_zero hant_ob hd_ob, fun heq => hd_ob (heq ▸ hd_part)⟩

/-- Sharpness theorem 1 (`m ≥ r`): singular truncation fails completely once `r ≤ m`. -/
theorem nonsingular_no_truncation {r m : ℕ} (hrm : r ≤ m) :
    0 ≤ siegelPoint r m ∧
      (∀ d : Fin r → ℕ, 0 < tauFactor r (siegelPoint r m) d) ∧
      LinearMap.ker (intertwiningOp r (siegelPoint r m)) = ⊥ ∧
      siegelWeilImage r m = ⊤ := by
  refine ⟨siegelPoint_nonneg hrm, fun d => tauFactor_siegelPoint_pos (hasDepthLe_of_rank_le hrm d),
    ?_, ?_⟩
  · rw [ker_intertwiningOp_eq_minor]
    ext f
    simp only [mem_minorSubmodule_iff, Submodule.mem_bot, Finsupp.ext_iff,
      Finsupp.coe_zero, Pi.zero_apply]
    exact ⟨fun hf d => hf d (hasDepthLe_of_rank_le hrm d.1), fun hf d hd => by
      have h_unused := hd
      exact hf d⟩
  · rw [siegelWeilImage_eq_wallach]
    ext f
    simp only [mem_wallachSubmodule_iff, Submodule.mem_top, iff_true]
    exact fun d hdnot => False.elim (hdnot (hasDepthLe_of_rank_le hrm d.1))

/-- Sharpness theorem 2 (`s ≠ (m - r) / 2`): for `m < r`,
`ker Φ_r(s) = minorSubmodule r m ↔ s = siegelPoint r m`. -/
theorem ker_intertwiningOp_eq_minor_iff {r m : ℕ} (hm : m < r) (s : ℝ) :
    LinearMap.ker (intertwiningOp r s) = minorSubmodule r m ↔ s = siegelPoint r m := by
  classical
  refine ⟨fun hker => ?_, fun hEq => hEq ▸ ker_intertwiningOp_eq_minor r m⟩
  have hprev_notin : ∀ k : ℕ, k < m → 2 * (s + (r : ℝ) / 2) - (k : ℝ) ≠ 0 := by
    intro k hkm hzero_k
    let p_prev : DomPart r := ⟨minorPart r (k + 1), antitone_minorPart r (k + 1)⟩
    have htau_prev : tauFactor r s p_prev.1 = 0 := by
      unfold tauFactor
      have hkr : k < r := lt_trans hkm hm
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨k, hkr⟩ : Fin r))
      have hp_one : p_prev.1 ⟨k, hkr⟩ = 1 := by simp [p_prev, minorPart]
      rw [hp_one]
      simpa [tauMode] using hzero_k
    have hmem_ker : Finsupp.single p_prev (1 : ℝ) ∈ LinearMap.ker (intertwiningOp r s) := by
      rw [LinearMap.mem_ker, intertwiningOp_single, htau_prev, zero_mul, Finsupp.single_zero]
    rw [hker, mem_minorSubmodule_iff] at hmem_ker
    have h10 := hmem_ker p_prev (hasDepthLe_minorPart (by omega : k + 1 ≤ m))
    rw [Finsupp.single_eq_same] at h10
    exact one_ne_zero h10
  let p_crit : DomPart r := ⟨minorPart r (m + 1), antitone_minorPart r (m + 1)⟩
  have hcrit_in : Finsupp.single p_crit (1 : ℝ) ∈ minorSubmodule r m := by
    rw [mem_minorSubmodule_iff]
    intro d hd
    refine Finsupp.single_eq_of_ne fun heq => ?_
    subst heq
    exact not_hasDepthLe_minorPart (by omega : m < m + 1) (by omega : m + 1 ≤ r) hd
  rw [← hker, LinearMap.mem_ker] at hcrit_in
  have htau_zero : tauFactor r s p_crit.1 = 0 := by
    simpa [intertwiningOp_apply] using congrArg (fun h : DomPart r →₀ ℝ => h p_crit) hcrit_in
  unfold tauFactor at htau_zero
  rcases Finset.prod_eq_zero_iff.mp htau_zero with ⟨i, _, hi_zero⟩
  by_cases him_le : i.val ≤ m
  · have hp_one : p_crit.1 i = 1 := by simp [p_crit, minorPart, show i.val < m + 1 by omega]
    rw [hp_one] at hi_zero
    have hfac : 2 * (s + (r : ℝ) / 2) - (i.val : ℝ) = 0 := by simpa [tauMode] using hi_zero
    by_cases hi_lt : i.val < m
    · exact False.elim (hprev_notin i.val hi_lt hfac)
    · rw [show i.val = m by omega] at hfac
      unfold siegelPoint
      linarith
  · have hp_zero : p_crit.1 i = 0 := by simp [p_crit, minorPart, show ¬ i.val < m + 1 by omega]
    rw [hp_zero, tauMode_zero] at hi_zero
    exact False.elim (one_ne_zero hi_zero)

/-- Closed ground boundary `DualPair` producer at `(r, m) = (2, 0)` (`U(0) × U(2, 2)`). -/
noncomputable def pairTwoZero : DualPair := ⟨2, 0, 4, 0, -1⟩

/-- Closed ground `DualPair` producer at `(r, m) = (2, 1)` (`U(1) × U(2, 2)`). -/
noncomputable def pairTwoOne : DualPair := ⟨2, 1, 5, -1, -1 / 2⟩

/-- Closed ground `DualPair` producer at `(r, m) = (3, 1)` (`U(1) × U(3, 3)`). -/
noncomputable def pairThreeOne : DualPair := ⟨3, 1, 6, -1, -1⟩

/-- Closed ground `DualPair` producer at `(r, m) = (3, 2)` (`U(2) × U(3, 3)`). -/
noncomputable def pairThreeTwo : DualPair := ⟨3, 2, 7, -2, -1 / 2⟩

/-- Closed ground `DualPair` producer at `(r, m) = (4, 2)` (`U(2) × U(4, 4)`). -/
noncomputable def pairFourTwo : DualPair := ⟨4, 2, 8, -2, -1⟩

/-- Closed ground `ThetaSector 2` producer at `(r, m) = (2, 1)`. -/
noncomputable def sectorTwoOne : ThetaSector 2 := ⟨1, ![3, 0], ![4, 1], -1 / 2, 6⟩

/-- Closed ground `ThetaSector 3` producer at `(r, m) = (3, 1)`. -/
noncomputable def sectorThreeOne : ThetaSector 3 := ⟨1, ![4, 0, 0], ![5, 2, 1], -1, 24⟩

/-- Closed ground `ThetaSector 3` producer at `(r, m) = (3, 2)`. -/
noncomputable def sectorThreeTwo : ThetaSector 3 := ⟨2, ![5, 2, 0], ![6, 3, 1], -1 / 2, 1440⟩

/-- Closed ground `ThetaSector 4` producer at `(r, m) = (4, 2)`. -/
noncomputable def sectorFourTwo : ThetaSector 4 := ⟨2, ![4, 2, 0, 0], ![5, 3, 2, 1], -1, 240⟩

/-- Full-rank partition `![4, 2, 1]` on `U(3, 3)` (`d_2 = 1 ≥ 1`). -/
def nonsingPartThree : Fin 3 → ℕ := ![4, 2, 1]

/-- Off-critical spectral parameter `s = -1 / 4 ≠ -1 / 2 = s_0(2, 1)`. -/
noncomputable def offCritParam : ℝ := -1 / 4

private lemma antitone_vecCons {n : ℕ} {a : ℕ} {tl : Fin n → ℕ}
    (htl : Antitone tl) (ha : ∀ k : Fin n, tl k ≤ a) :
    Antitone (Matrix.vecCons a tl) := by
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases (fun hle => le_rfl) (fun j' hle => ?_) j
    simpa using ha j'
  · refine Fin.cases (fun hij => False.elim (Nat.not_lt_zero _ hij)) (fun j' hij => ?_) j
    simpa using htl (Fin.succ_le_succ_iff.mp hij)

private lemma antitone_vec2 {a b : ℕ} (hab : b ≤ a) : Antitone ![a, b] := by
  refine antitone_vecCons (fun i j hij => by rw [Subsingleton.elim i j]) (fun k => ?_)
  rw [Subsingleton.elim k 0]
  exact hab

private lemma antitone_vec3 {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b) :
    Antitone ![a, b, c] := by
  refine antitone_vecCons (antitone_vec2 hbc) (fun k => Fin.cases hab (fun k' => ?_) k)
  rw [Subsingleton.elim k' 0]
  exact le_trans hbc hab

private lemma antitone_vec4 {a b c e : ℕ} (hab : b ≤ a) (hbc : c ≤ b) (hce : e ≤ c) :
    Antitone ![a, b, c, e] := by
  refine antitone_vecCons (antitone_vec3 hbc hce) (fun k => Fin.cases hab (fun k' => ?_) k)
  refine Fin.cases (le_trans hbc hab) (fun k'' => ?_) k'
  rw [Subsingleton.elim k'' 0]
  exact le_trans hce (le_trans hbc hab)

/-- Ground verification of the boundary trivial-lift configuration `pairTwoZero` (`m = 0`). -/
theorem isBoundaryPair_pairTwoZero : IsBoundaryPair pairTwoZero :=
  ⟨by decide, rfl, by decide, rfl, by norm_num [pairTwoZero, siegelPoint]⟩

/-- Ground verification of all four singular `DualPair` producers across ranks `r ∈ {2, 3, 4}`. -/
theorem pair_ground_verified :
    IsSingularPair pairTwoOne ∧ IsSingularPair pairThreeOne ∧
      IsSingularPair pairThreeTwo ∧ IsSingularPair pairFourTwo :=
  ⟨⟨by decide, by decide, by decide, rfl, by norm_num [pairTwoOne, siegelPoint]⟩,
   ⟨by decide, by decide, by decide, rfl, by norm_num [pairThreeOne, siegelPoint]⟩,
   ⟨by decide, by decide, by decide, rfl, by norm_num [pairThreeTwo, siegelPoint]⟩,
   ⟨by decide, by decide, by decide, rfl, by norm_num [pairFourTwo, siegelPoint]⟩⟩

/-- Strict five-field distinctness between `pairTwoOne` and `pairFourTwo`. -/
theorem pair_ground_distinct :
    pairTwoOne.tubeRank ≠ pairFourTwo.tubeRank ∧
      pairTwoOne.compactRank ≠ pairFourTwo.compactRank ∧
      pairTwoOne.truncDeg ≠ pairFourTwo.truncDeg ∧
      pairTwoOne.detShift ≠ pairFourTwo.detShift ∧
      pairTwoOne.critParam ≠ pairFourTwo.critParam :=
  ⟨by decide, by decide, by decide, by decide, by norm_num [pairTwoOne, pairFourTwo]⟩

/-- Structural admissibility verification of `sectorTwoOne` at `(r, m) = (2, 1)`. -/
theorem sector_two_one_verified :
    IsThetaSector sectorTwoOne ∧ IsSingularRank 2 sectorTwoOne.compactRank ∧
      IsDepthDom sectorTwoOne.compactRank sectorTwoOne.part ∧
      IsObstrDom sectorTwoOne.compactRank sectorTwoOne.obstrPart := by
  have hS : IsThetaSector sectorTwoOne :=
    ⟨⟨by decide, by decide⟩, ⟨antitone_vec2 (by decide), by decide⟩,
      ⟨antitone_vec2 (by decide), by decide⟩, by norm_num [sectorTwoOne, siegelPoint],
      by norm_num [sectorTwoOne, tauFactor, tauMode, Fin.prod_univ_two, Finset.prod_range_succ]⟩
  exact ⟨hS, hS.1, hS.2.1, hS.2.2.1⟩

/-- Exact critical parameter and transition eigenvalues of `sectorTwoOne` at `(r, m) = (2, 1)`. -/
theorem sector_two_one_eigenvalues :
    sectorTwoOne.critVal = -1 / 2 ∧ sectorTwoOne.tauVal = 6 ∧
      tauFactor 2 sectorTwoOne.critVal sectorTwoOne.obstrPart = 0 :=
  ⟨rfl, rfl, (isThetaSector_spectral_props sector_two_one_verified.1).2.2.1⟩

/-- Ground admissibility verification of `sectorThreeOne` and `sectorThreeTwo` on `U(3, 3)`. -/
theorem sector_three_verified :
    IsThetaSector sectorThreeOne ∧ IsThetaSector sectorThreeTwo :=
  ⟨⟨⟨by decide, by decide⟩, ⟨antitone_vec3 (by decide) (by decide), by decide⟩,
      ⟨antitone_vec3 (by decide) (by decide), by decide⟩,
      by norm_num [sectorThreeOne, siegelPoint],
      by norm_num [sectorThreeOne, tauFactor, tauMode, Fin.prod_univ_three,
        Finset.prod_range_succ]⟩,
   ⟨⟨by decide, by decide⟩, ⟨antitone_vec3 (by decide) (by decide), by decide⟩,
      ⟨antitone_vec3 (by decide) (by decide), by decide⟩,
      by norm_num [sectorThreeTwo, siegelPoint],
      by norm_num [sectorThreeTwo, tauFactor, tauMode, Fin.prod_univ_three,
        Finset.prod_range_succ]⟩⟩

/-- Strict five-field distinctness between `sectorThreeOne` and `sectorThreeTwo`. -/
theorem sector_three_distinct :
    sectorThreeOne.compactRank ≠ sectorThreeTwo.compactRank ∧
      sectorThreeOne.part ≠ sectorThreeTwo.part ∧
      sectorThreeOne.obstrPart ≠ sectorThreeTwo.obstrPart ∧
      sectorThreeOne.critVal ≠ sectorThreeTwo.critVal ∧
      sectorThreeOne.tauVal ≠ sectorThreeTwo.tauVal := by
  refine ⟨by decide, fun hp => ?_, fun ho => ?_,
    by norm_num [sectorThreeOne, sectorThreeTwo], by norm_num [sectorThreeOne, sectorThreeTwo]⟩
  · simpa [sectorThreeOne, sectorThreeTwo] using congrFun hp 0
  · simpa [sectorThreeOne, sectorThreeTwo] using congrFun ho 0

/-- Ground verification of `sectorFourTwo` (`(r, m) = (4, 2)`). -/
theorem sector_four_two_verified :
    IsThetaSector sectorFourTwo ∧ sectorFourTwo.compactRank = 2 ∧
      sectorFourTwo.critVal = -1 ∧ sectorFourTwo.tauVal = 240 ∧
      tauFactor 4 sectorFourTwo.critVal sectorFourTwo.obstrPart = 0 := by
  have hS : IsThetaSector sectorFourTwo :=
    ⟨⟨by decide, by decide⟩,
      ⟨antitone_vec4 (by decide) (by decide) (by decide), by decide⟩,
      ⟨antitone_vec4 (by decide) (by decide) (by decide), by decide⟩,
      by norm_num [sectorFourTwo, siegelPoint],
      by norm_num [sectorFourTwo, tauFactor, tauMode, Fin.prod_univ_four, Finset.prod_range_succ]⟩
  exact ⟨hS, rfl, rfl, rfl, (isThetaSector_spectral_props hS).2.2.1⟩

/-- Closed ground counterexample at `m = r = 3`: `nonsingPartThree = ![4, 2, 1]` survives. -/
theorem nonsing_part_three_survives :
    1 ≤ nonsingPartThree 2 ∧ siegelPoint 3 3 = 0 ∧
      tauFactor 3 (siegelPoint 3 3) nonsingPartThree = 2160 ∧
      LinearMap.ker (intertwiningOp 3 (siegelPoint 3 3)) = ⊥ :=
  ⟨by decide, by norm_num [siegelPoint],
   by norm_num [nonsingPartThree, tauFactor, tauMode, siegelPoint, Fin.prod_univ_three,
     Finset.prod_range_succ],
   (nonsingular_no_truncation (le_refl 3)).2.2.1⟩

/-- Closed ground counterexample at `offCritParam = -1 / 4 ≠ s_0(2, 1)`. -/
theorem off_crit_truncation_fails :
    offCritParam ≠ siegelPoint 2 1 ∧
      0 < tauFactor 2 offCritParam sectorTwoOne.obstrPart ∧
      LinearMap.ker (intertwiningOp 2 offCritParam) ≠ minorSubmodule 2 1 := by
  have hne : offCritParam ≠ siegelPoint 2 1 := by norm_num [offCritParam, siegelPoint]
  exact ⟨hne,
    by norm_num [offCritParam, sectorTwoOne, tauFactor, tauMode, Fin.prod_univ_two,
      Finset.prod_range_succ],
    fun hker => hne ((ker_intertwiningOp_eq_minor_iff (by decide : 1 < 2) offCritParam).mp hker)⟩

end ConcreteProducersAndSharpness

end RepresentationTheory.RealReductive.SingularThetaExhaustion
