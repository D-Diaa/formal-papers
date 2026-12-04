module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Star.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Local Hermitian Representation Densities and p-adic Singular Series

Classical Braun-Shimura-Hironaka-Ikeda theory of local Hermitian representation densities and
non-archimedean singular series across all three quadratic place types (split, inert, and
ramified) for general ranks `2 ≤ m ≤ n` and prime-power residue cardinalities `q ≥ 2`:

* **Finite-ring Hermitian pullbacks and isometric embedding counts**: `hermitianGramPullback`,
  `hermitianRepFinset`, `hermitianRepCount`, star-homomorphism reduction, left `GL_n(R)` and
  right `GL_m(R)` congruence invariance, Chinese remainder product multiplicativity, and the
  split bilinear pairing representation.
* **Normalized local representation densities and Hensel tower stabilization**:
  `normalizedRepDensity`, `localHermitianDensity`, `hermitianFiberExp_eq`, exact exponent
  identities matching unitary and orthogonal group dimension differences `m(2n - m)`, and uniform
  smooth-fiber stabilization across congruence towers modulo `𝔭_v^r`.
* **Local quadratic Euler factors, unramified densities, and Ikeda Laurent symmetry**:
  `LocalPlaceKind`, `localShimuraPrefactor`, `unramifiedSiegelPrefactor`, explicit `GL_n(𝔽_q)`
  split and sign-alternating `U_n(𝔽_{q^2})` inert unimodular densities, specialization at
  `X = q^{-n}` (`s_0 = (n - m)/2`), Hironaka-Ikeda polynomials in `ℤ[X]` with constant term `1`,
  and Ikeda Laurent functional equations under `T ↔ T⁻¹` and `T ↔ -T⁻¹`.
* **Ramified unimodular densities and codimension parity dichotomy**: `ramifiedOrthogonalFactor`,
  `ramifiedUnimodularDensity`, unit-discriminant sensitivity at even positive codimension
  `n - m = 2r` versus unit-character independence at odd ambient rank and odd codimension.
* **Global genus positivity and sharpness**: `genusDensityProduct`, finite-ring pigeonhole rank
  obstruction `hermitianRepCount L B = 0` for `n < m` and unimodular `B`, strict dominance
  `splitUnimodularDensity q n m < inertUnimodularDensity q n m` for all `2 ≤ m ≤ n` (with equality
  at `m = 1, n = 2k`), and ramified parity/genus obstructions.

## References
* H. Braun (1949), *Hermitian modular functions*, Amer. J. Math. 71, 809-844.
* G. Shimura (1997), *Euler Products and Eisenstein Series*, CBMS Reg. Conf. Ser. Math. 93,
  American Mathematical Society, Chapters 16-19.
* T. Ikeda (2008), *On the lifting of Hermitian modular forms*, Compos. Math. 144, 1107-1154,
  Sections 2-4.
-/
@[expose] public section

namespace NumberTheory.Automorphic

private lemma rat_inv_zpow_eq {T : ℚ} (hT : T ≠ 0) (z : ℤ) : T⁻¹ ^ z = T ^ (-z) := by
  apply mul_left_cancel₀ (zpow_ne_zero z hT)
  rw [← mul_zpow, mul_inv_cancel₀ hT, one_zpow, ← zpow_add₀ hT, add_neg_cancel, zpow_zero]

private lemma rat_neg_one_zpow_two_mul (z : ℤ) : (-1 : ℚ) ^ (2 * z) = 1 := by
  rw [zpow_mul]
  norm_num

open Finset Matrix

/-! ### 1. Finite-Ring Hermitian Pullbacks, Embedding Counts, and Congruence Invariance -/

/-- Pullback `Xᴴ * L * X` of an `n × n` Hermitian Gram matrix `L` along an `n × m` matrix `X`
over a commutative ring `R` with involution. -/
def hermitianGramPullback {R : Type*} [CommRing R] [StarRing R] {n m : ℕ}
    (L : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  Xᴴ * L * X
/-- Pulling back along the zero matrix yields `0`. -/
@[scoped simp] theorem hermitianGramPullback_zero_right {R : Type*} [CommRing R] [StarRing R]
    {n m : ℕ} (L : Matrix (Fin n) (Fin n) R) :
    hermitianGramPullback L (0 : Matrix (Fin n) (Fin m) R) = 0 := by
  simp [hermitianGramPullback]
/-- Pulling back the zero Gram matrix yields `0`. -/
@[scoped simp] theorem hermitianGramPullback_zero_left {R : Type*} [CommRing R] [StarRing R]
    {n m : ℕ} (X : Matrix (Fin n) (Fin m) R) :
    hermitianGramPullback (0 : Matrix (Fin n) (Fin n) R) X = 0 := by
  simp [hermitianGramPullback]
/-- Pulling back `L` along the identity matrix yields `L`. -/
@[scoped simp] theorem hermitianGramPullback_one_right {R : Type*} [CommRing R] [StarRing R]
    {n : ℕ} (L : Matrix (Fin n) (Fin n) R) :
    hermitianGramPullback L (1 : Matrix (Fin n) (Fin n) R) = L := by
  simp [hermitianGramPullback]
/-- If `L` is Hermitian, then `hermitianGramPullback L X` is Hermitian for every `X`. -/
theorem isHermitian_hermitianGramPullback {R : Type*} [CommRing R] [StarRing R] {n m : ℕ}
    {L : Matrix (Fin n) (Fin n) R} (hL : L.IsHermitian) (X : Matrix (Fin n) (Fin m) R) :
    (hermitianGramPullback L X).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianGramPullback, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hL.eq, Matrix.mul_assoc]
/-- Functoriality of `hermitianGramPullback` under matrix multiplication `X * Y`. -/
theorem hermitianGramPullback_mul {R : Type*} [CommRing R] [StarRing R] {n m k : ℕ}
    (L : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin m) R)
    (Y : Matrix (Fin m) (Fin k) R) :
    hermitianGramPullback L (X * Y) = hermitianGramPullback (hermitianGramPullback L X) Y := by
  rw [hermitianGramPullback, hermitianGramPullback, hermitianGramPullback, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
/-- Compatibility of `hermitianGramPullback` with any star-preserving ring homomorphism `φ`
(capturing congruence reduction `𝒪_{E_v} / 𝔭_v^{r+1} → 𝒪_{E_v} / 𝔭_v^r`). -/
theorem map_hermitianGramPullback {R S : Type*} [CommRing R] [StarRing R]
    [CommRing S] [StarRing S] (φ : R →+* S) (hstar : ∀ r : R, φ (star r) = star (φ r))
    {n m : ℕ} (L : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin m) R) :
    (hermitianGramPullback L X).map φ = hermitianGramPullback (L.map φ) (X.map φ) := by
  ext i j
  simp [hermitianGramPullback, Matrix.mul_apply, conjTranspose_apply, map_sum, map_mul, hstar]
/-- Finite set of isometric matrix embeddings `{X ∈ M_{n, m}(R) | Xᴴ * L * X = B}` over a
finite commutative ring `R` with involution. -/
def hermitianRepFinset {R : Type*} [CommRing R] [StarRing R] [Fintype R] [DecidableEq R]
    {n m : ℕ} (L : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R) :
    Finset (Matrix (Fin n) (Fin m) R) :=
  Finset.univ.filter (fun X ↦ hermitianGramPullback L X = B)
/-- Membership characterization for `hermitianRepFinset`. -/
@[scoped simp] theorem mem_hermitianRepFinset_iff {R : Type*} [CommRing R] [StarRing R]
    [Fintype R] [DecidableEq R] {n m : ℕ} {L : Matrix (Fin n) (Fin n) R}
    {B : Matrix (Fin m) (Fin m) R} {X : Matrix (Fin n) (Fin m) R} :
    X ∈ hermitianRepFinset L B ↔ hermitianGramPullback L X = B := by
  simp [hermitianRepFinset]
/-- Finite-ring Hermitian representation count `N(L, B) = #(hermitianRepFinset L B)`. -/
def hermitianRepCount {R : Type*} [CommRing R] [StarRing R] [Fintype R] [DecidableEq R]
    {n m : ℕ} (L : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R) : ℕ :=
  (hermitianRepFinset L B).card
/-- Every Gram matrix `L` represents `0` at least once (via `X = 0`). -/
theorem hermitianRepCount_zero_pos {R : Type*} [CommRing R] [StarRing R]
    [Fintype R] [DecidableEq R] {n m : ℕ} (L : Matrix (Fin n) (Fin n) R) :
    0 < hermitianRepCount L (0 : Matrix (Fin m) (Fin m) R) := by
  rw [hermitianRepCount, Finset.card_pos]
  exact ⟨0, mem_hermitianRepFinset_iff.mpr (hermitianGramPullback_zero_right L)⟩
/-- Every Gram matrix `L` represents itself at least once (via `X = 1`). -/
theorem hermitianRepCount_self_pos {R : Type*} [CommRing R] [StarRing R]
    [Fintype R] [DecidableEq R] {n : ℕ} (L : Matrix (Fin n) (Fin n) R) :
    0 < hermitianRepCount L L := by
  rw [hermitianRepCount, Finset.card_pos]
  exact ⟨1, mem_hermitianRepFinset_iff.mpr (hermitianGramPullback_one_right L)⟩
/-- Left `GL_n(R)` lattice isomorphism invariance of `hermitianRepCount`. -/
theorem hermitianRepCount_conj_left {R : Type*} [CommRing R] [StarRing R]
    [Fintype R] [DecidableEq R] {n m : ℕ} (L : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin m) (Fin m) R) {U : Matrix (Fin n) (Fin n) R} (hU : IsUnit U.det) :
    hermitianRepCount (Uᴴ * L * U) B = hermitianRepCount L B := by
  rw [hermitianRepCount, hermitianRepCount]
  refine Finset.card_bij (fun X _ ↦ U * X) ?_ ?_ ?_
  · intro X hX
    rw [mem_hermitianRepFinset_iff] at hX ⊢
    rw [← hX, hermitianGramPullback, hermitianGramPullback, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  · intro X₁ _ X₂ _ hUX
    calc
      X₁ = (U⁻¹ * U) * X₁ := by rw [Matrix.nonsing_inv_mul U hU, Matrix.one_mul]
      _ = U⁻¹ * (U * X₂) := by rw [Matrix.mul_assoc, hUX]
      _ = X₂ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul U hU, Matrix.one_mul]
  · intro Y hY
    refine ⟨U⁻¹ * Y, ?_, ?_⟩
    · rw [mem_hermitianRepFinset_iff] at hY ⊢
      have hUU : U * (U⁻¹ * Y) = Y := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv U hU, Matrix.one_mul]
      calc
        hermitianGramPullback (Uᴴ * L * U) (U⁻¹ * Y)
          = hermitianGramPullback L (U * (U⁻¹ * Y)) :=
            (hermitianGramPullback_mul L U (U⁻¹ * Y)).symm
        _ = B := by rw [hUU, hY]
    · rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv U hU, Matrix.one_mul]
/-- Right `GL_m(R)` unimodular congruence invariance of `hermitianRepCount`. -/
theorem hermitianRepCount_conj_right {R : Type*} [CommRing R] [StarRing R]
    [Fintype R] [DecidableEq R] {n m : ℕ} (L : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin m) (Fin m) R) {V : Matrix (Fin m) (Fin m) R} (hV : IsUnit V.det) :
    hermitianRepCount L (Vᴴ * B * V) = hermitianRepCount L B := by
  rw [hermitianRepCount, hermitianRepCount]
  symm
  refine Finset.card_bij (fun X _ ↦ X * V) ?_ ?_ ?_
  · intro X hX
    rw [mem_hermitianRepFinset_iff] at hX ⊢
    rw [hermitianGramPullback_mul, hX, hermitianGramPullback]
  · intro X₁ _ X₂ _ hXV
    calc
      X₁ = X₁ * (V * V⁻¹) := by rw [Matrix.mul_nonsing_inv V hV, Matrix.mul_one]
      _ = (X₂ * V) * V⁻¹ := by rw [← Matrix.mul_assoc, hXV]
      _ = X₂ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv V hV, Matrix.mul_one]
  · intro Y hY
    refine ⟨Y * V⁻¹, ?_, ?_⟩
    · rw [mem_hermitianRepFinset_iff] at hY ⊢
      have hconjV : (V⁻¹)ᴴ * Vᴴ = 1 := by
        simpa [conjTranspose_mul] using
          congrArg Matrix.conjTranspose (Matrix.mul_nonsing_inv V hV)
      rw [hermitianGramPullback_mul, hY, hermitianGramPullback]
      calc
        (V⁻¹)ᴴ * (Vᴴ * B * V) * V⁻¹ = ((V⁻¹)ᴴ * Vᴴ) * B * (V * V⁻¹) := by
          simp only [Matrix.mul_assoc]
        _ = B := by
          rw [hconjV, Matrix.mul_nonsing_inv V hV, Matrix.one_mul, Matrix.mul_one]
    · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul V hV, Matrix.mul_one]
/-- Simultaneous left `GL_n(R)` and right `GL_m(R)` invariance of `hermitianRepCount`. -/
theorem hermitianRepCount_congr {R : Type*} [CommRing R] [StarRing R]
    [Fintype R] [DecidableEq R] {n m : ℕ} (L : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin m) (Fin m) R) {U : Matrix (Fin n) (Fin n) R}
    {V : Matrix (Fin m) (Fin m) R} (hU : IsUnit U.det) (hV : IsUnit V.det) :
    hermitianRepCount (Uᴴ * L * U) (Vᴴ * B * V) = hermitianRepCount L B := by
  rw [hermitianRepCount_conj_left L (Vᴴ * B * V) hU, hermitianRepCount_conj_right L B hV]
/-- Chinese remainder product star-ring multiplicativity of `hermitianRepCount` across `R₁ × R₂`. -/
theorem hermitianRepCount_prod {R₁ R₂ : Type*} [CommRing R₁] [StarRing R₁]
    [Fintype R₁] [DecidableEq R₁] [CommRing R₂] [StarRing R₂] [Fintype R₂] [DecidableEq R₂]
    {n m : ℕ} (L : Matrix (Fin n) (Fin n) (R₁ × R₂)) (B : Matrix (Fin m) (Fin m) (R₁ × R₂)) :
    hermitianRepCount L B =
      hermitianRepCount (L.map Prod.fst) (B.map Prod.fst) *
        hermitianRepCount (L.map Prod.snd) (B.map Prod.snd) := by
  rw [hermitianRepCount, hermitianRepCount, hermitianRepCount, ← Finset.card_product]
  refine Finset.card_bij (fun X _ ↦ (X.map Prod.fst, X.map Prod.snd)) ?_ ?_ ?_
  · intro X hX
    rw [mem_hermitianRepFinset_iff] at hX
    rw [Finset.mem_product, mem_hermitianRepFinset_iff, mem_hermitianRepFinset_iff]
    have h1 := congrArg (fun M ↦ M.map (RingHom.fst R₁ R₂)) hX
    have h2 := congrArg (fun M ↦ M.map (RingHom.snd R₁ R₂)) hX
    rw [map_hermitianGramPullback (RingHom.fst R₁ R₂) (fun _ ↦ rfl)] at h1
    rw [map_hermitianGramPullback (RingHom.snd R₁ R₂) (fun _ ↦ rfl)] at h2
    exact ⟨h1, h2⟩
  · intro X₁ _ X₂ _ hpair
    have h1 := congrArg Prod.fst hpair
    have h2 := congrArg Prod.snd hpair
    ext i j
    · exact congrFun (congrFun h1 i) j
    · exact congrFun (congrFun h2 i) j
  · rintro ⟨X₁, X₂⟩ hmem
    rw [Finset.mem_product, mem_hermitianRepFinset_iff, mem_hermitianRepFinset_iff] at hmem
    let X : Matrix (Fin n) (Fin m) (R₁ × R₂) := Matrix.of fun i j ↦ (X₁ i j, X₂ i j)
    have hfst : X.map Prod.fst = X₁ := by
      ext i j
      rfl
    have hsnd : X.map Prod.snd = X₂ := by
      ext i j
      rfl
    refine ⟨X, mem_hermitianRepFinset_iff.mpr ?_, Prod.ext hfst hsnd⟩
    have hp1 : (hermitianGramPullback L X).map (RingHom.fst R₁ R₂) = B.map Prod.fst := by
      rw [map_hermitianGramPullback (RingHom.fst R₁ R₂) (fun _ ↦ rfl)]
      exact hmem.1
    have hp2 : (hermitianGramPullback L X).map (RingHom.snd R₁ R₂) = B.map Prod.snd := by
      rw [map_hermitianGramPullback (RingHom.snd R₁ R₂) (fun _ ↦ rfl)]
      exact hmem.2
    ext i j
    · exact congrFun (congrFun hp1 i) j
    · exact congrFun (congrFun hp2 i) j
/-- Split-place matrix pairing count `#{(U, W) ∈ M_{n, m}(R₀)² | Wᵀ * L₀ * U = B₀}` encoding
the swap involution `(u, w) ↦ (w, u)` on `R₀ × R₀`. -/
def splitBilinearRepCount {R₀ : Type*} [CommRing R₀] [Fintype R₀] [DecidableEq R₀] {n m : ℕ}
    (L₀ : Matrix (Fin n) (Fin n) R₀) (B₀ : Matrix (Fin m) (Fin m) R₀) : ℕ :=
  (Finset.univ.filter
    (fun UW : Matrix (Fin n) (Fin m) R₀ × Matrix (Fin n) (Fin m) R₀ ↦
      UW.2ᵀ * L₀ * UW.1 = B₀)).card
/-- Independent `GL_m(R₀) × GL_m(R₀)` right equivalence invariance `B₀ ↦ Pᵀ * B₀ * Q` of
`splitBilinearRepCount`. -/
theorem splitBilinearRepCount_conj_right {R₀ : Type*} [CommRing R₀] [Fintype R₀] [DecidableEq R₀]
    {n m : ℕ} (L₀ : Matrix (Fin n) (Fin n) R₀) (B₀ : Matrix (Fin m) (Fin m) R₀)
    {P Q : Matrix (Fin m) (Fin m) R₀} (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    splitBilinearRepCount L₀ (Pᵀ * B₀ * Q) = splitBilinearRepCount L₀ B₀ := by
  rw [splitBilinearRepCount, splitBilinearRepCount]
  symm
  refine Finset.card_bij (fun UW _ ↦ (UW.1 * Q, UW.2 * P)) ?_ ?_ ?_
  · intro UW hUW
    rw [Finset.mem_filter] at hUW ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Matrix.transpose_mul]
    calc
      Pᵀ * UW.2ᵀ * L₀ * (UW.1 * Q) = Pᵀ * (UW.2ᵀ * L₀ * UW.1) * Q := by
        simp only [Matrix.mul_assoc]
      _ = Pᵀ * B₀ * Q := by rw [hUW.2]
  · intro UW₁ _ UW₂ _ hpair
    have h1 : UW₁.1 * Q = UW₂.1 * Q := congrArg Prod.fst hpair
    have h2 : UW₁.2 * P = UW₂.2 * P := congrArg Prod.snd hpair
    ext i j
    · have hU : UW₁.1 = UW₂.1 := by
        calc
          UW₁.1 = (UW₁.1 * Q) * Q⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hQ, Matrix.mul_one]
          _ = UW₂.1 := by rw [h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hQ, Matrix.mul_one]
      exact congrFun (congrFun hU i) j
    · have hW : UW₁.2 = UW₂.2 := by
        calc
          UW₁.2 = (UW₁.2 * P) * P⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.mul_one]
          _ = UW₂.2 := by rw [h2, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.mul_one]
      exact congrFun (congrFun hW i) j
  · intro VW hVW
    rw [Finset.mem_filter] at hVW
    refine ⟨(VW.1 * Q⁻¹, VW.2 * P⁻¹), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hPinvT : (P⁻¹)ᵀ * Pᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv P hP, Matrix.transpose_one]
      rw [Matrix.transpose_mul]
      calc
        (P⁻¹)ᵀ * VW.2ᵀ * L₀ * (VW.1 * Q⁻¹) = (P⁻¹)ᵀ * (VW.2ᵀ * L₀ * VW.1) * Q⁻¹ := by
          simp only [Matrix.mul_assoc]
        _ = ((P⁻¹)ᵀ * Pᵀ) * B₀ * (Q * Q⁻¹) := by
          rw [hVW.2]
          simp only [Matrix.mul_assoc]
        _ = B₀ := by rw [hPinvT, Matrix.mul_nonsing_inv Q hQ, Matrix.one_mul, Matrix.mul_one]
    · ext i j
      · change ((VW.1 * Q⁻¹) * Q) i j = VW.1 i j
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQ, Matrix.mul_one]
      · change ((VW.2 * P⁻¹) * P) i j = VW.2 i j
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP, Matrix.mul_one]

/-! ### 2. Normalized Local Densities, Dimension Accounting, and Hensel Tower Stabilization -/

/-- Target Hermitian space `𝒪_{F_v}`-rank identity `m + 2 * (m * (m - 1) / 2) = m * m`. -/
theorem hermitianTargetDim_eq (m : ℕ) : m + 2 * (m * (m - 1) / 2) = m * m := by
  rcases m with _ | k
  · simp
  · have hev : Even ((k + 1) * k) := by simpa [Nat.mul_comm] using Nat.even_mul_succ_self k
    rw [Nat.add_sub_cancel, Nat.two_mul_div_two_of_even hev]
    ring
/-- Smooth Hermitian fiber dimension identity `2 * n * m - m * m = m * (2 * n - m)` for `m ≤ n`. -/
theorem hermitianFiberExp_eq {n m : ℕ} (hmn : m ≤ n) :
    2 * n * m - m * m = m * (2 * n - m) := by
  set d := n - m
  have hn : n = d + m := (Nat.sub_add_cancel hmn).symm
  have h2nm : 2 * (d + m) - m = 2 * d + m := by omega
  have hprod : 2 * (d + m) * m = m * m + m * (2 * d + m) := by ring
  rw [hn, h2nm, hprod, Nat.add_sub_cancel_left]
/-- Unitary group dimension difference `n² - (n - m)² = m * (2 * n - m)` for `m ≤ n`. -/
theorem inertUnitaryDim_diff {n m : ℕ} (hmn : m ≤ n) :
    n * n - (n - m) * (n - m) = m * (2 * n - m) := by
  set d := n - m
  have hn : n = d + m := (Nat.sub_add_cancel hmn).symm
  have h1 : (d + m) * (d + m) = d * d + (2 * d * m + m * m) := by ring
  have h2 : 2 * (d + m) - m = 2 * d + m := by omega
  rw [hn, h1, h2, Nat.add_sub_cancel_left]
  ring
/-- Ramified orthogonal-skew fiber dimension identity
`n(n - 1)/2 + n m - ((n - m)(n - m - 1)/2 + m(m - 1)/2) = m(2n - m)` for `m ≤ n`. -/
theorem ramifiedOrthogonalDim_diff {n m : ℕ} (hmn : m ≤ n) :
    n * (n - 1) / 2 + n * m - ((n - m) * (n - m - 1) / 2 + m * (m - 1) / 2) =
      m * (2 * n - m) := by
  have hsq : ∀ k : ℕ, 2 * (k * (k - 1) / 2) + k = k * k := fun k ↦ by
    rcases k with _ | c
    · simp
    · have hev : Even ((c + 1) * c) := by simpa [Nat.mul_comm] using Nat.even_mul_succ_self c
      rw [Nat.add_sub_cancel, Nat.two_mul_div_two_of_even hev]
      ring
  set d := n - m
  have hn : n = d + m := (Nat.sub_add_cancel hmn).symm
  have h2nm : 2 * n - m = 2 * d + m := by omega
  have hL := hsq n
  have hRd := hsq d
  have hRm := hsq m
  have hpoly : n * n + 2 * (n * m) =
      d * d + m * m + 2 * (m * (2 * n - m)) := by
    rw [h2nm, hn]
    ring
  omega
/-- Level-`r` normalized local representation density `q^{-r m(2n - m)} N`. -/
def normalizedRepDensity (q r n m N : ℕ) : ℚ :=
  (N : ℚ) / ((q : ℚ) ^ (r * m * (2 * n - m)))
/-- Zero embedding count gives zero normalized density. -/
@[scoped simp] theorem normalizedRepDensity_zero_count (q r n m : ℕ) :
    normalizedRepDensity q r n m 0 = 0 := by
  simp [normalizedRepDensity]
/-- Level `r = 0` normalization `normalizedRepDensity q 0 n m N = N`. -/
@[scoped simp] theorem normalizedRepDensity_level_zero (q n m N : ℕ) :
    normalizedRepDensity q 0 n m N = (N : ℚ) := by
  simp [normalizedRepDensity]
/-- Nonnegativity of `normalizedRepDensity`. -/
theorem normalizedRepDensity_nonneg (q r n m N : ℕ) :
    0 ≤ normalizedRepDensity q r n m N := by
  rw [normalizedRepDensity]
  positivity
/-- Positivity characterization of `normalizedRepDensity` for `0 < q`. -/
theorem normalizedRepDensity_pos_iff {q : ℕ} (hq : 0 < q) (r n m N : ℕ) :
    0 < normalizedRepDensity q r n m N ↔ 0 < N := by
  rw [normalizedRepDensity, div_pos_iff_of_pos_right (by positivity)]
  exact_mod_cast Iff.rfl
/-- Concrete finite-ring normalized Hermitian representation density at congruence level `r`. -/
def localHermitianDensity {R : Type*} [CommRing R] [StarRing R] [Fintype R] [DecidableEq R]
    (q r : ℕ) {n m : ℕ} (L : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R) : ℚ :=
  normalizedRepDensity q r n m (hermitianRepCount L B)
/-- Left `GL_n(R)` lattice invariance of `localHermitianDensity`. -/
theorem localHermitianDensity_conj_left {R : Type*} [CommRing R] [StarRing R]
    [Fintype R] [DecidableEq R] (q r : ℕ) {n m : ℕ} (L : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin m) (Fin m) R) {U : Matrix (Fin n) (Fin n) R} (hU : IsUnit U.det) :
    localHermitianDensity q r (Uᴴ * L * U) B = localHermitianDensity q r L B := by
  rw [localHermitianDensity, localHermitianDensity, hermitianRepCount_conj_left L B hU]
/-- Right `GL_m(R)` congruence invariance of `localHermitianDensity`. -/
theorem localHermitianDensity_conj_right {R : Type*} [CommRing R] [StarRing R]
    [Fintype R] [DecidableEq R] (q r : ℕ) {n m : ℕ} (L : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin m) (Fin m) R) {V : Matrix (Fin m) (Fin m) R} (hV : IsUnit V.det) :
    localHermitianDensity q r L (Vᴴ * B * V) = localHermitianDensity q r L B := by
  rw [localHermitianDensity, localHermitianDensity, hermitianRepCount_conj_right L B hV]
/-- Single-step Hensel stabilization across smooth congruence fibers of size `q^{m(2n - m)}`. -/
theorem normalizedRepDensity_succ_of_fiber {q : ℕ} (hq : 0 < q) (r n m Ncurr Nnext : ℕ)
    (hlift : Nnext = q ^ (m * (2 * n - m)) * Ncurr) :
    normalizedRepDensity q (r + 1) n m Nnext = normalizedRepDensity q r n m Ncurr := by
  rw [normalizedRepDensity, normalizedRepDensity, hlift]
  have hexp : (r + 1) * m * (2 * n - m) = m * (2 * n - m) + r * m * (2 * n - m) := by ring
  have hq_ne : (q : ℚ) ^ (m * (2 * n - m)) ≠ 0 := by positivity
  rw [hexp, pow_add, Nat.cast_mul, Nat.cast_pow, mul_div_mul_left _ _ hq_ne]
/-- Multi-step congruence tower stabilization above the Hensel threshold `r₀`. -/
theorem normalizedRepDensity_tower_const {q : ℕ} (hq : 0 < q) (r₀ n m : ℕ) (N : ℕ → ℕ)
    (htower : ∀ r, r₀ ≤ r → N (r + 1) = q ^ (m * (2 * n - m)) * N r) (k : ℕ) :
    normalizedRepDensity q (r₀ + k) n m (N (r₀ + k)) = normalizedRepDensity q r₀ n m (N r₀) := by
  induction k with
  | zero => simp
  | succ c ih =>
    rw [Nat.add_succ, normalizedRepDensity_succ_of_fiber hq (r₀ + c) n m _ _
      (htower (r₀ + c) (Nat.le_add_right r₀ c)), ih]
/-- Finite-ring congruence reduction fiber formula along a star-ring homomorphism `φ : R' →+* R`. -/
theorem hermitianRepCount_lift_of_uniform_fiber {R' R : Type*} [CommRing R'] [StarRing R']
    [Fintype R'] [DecidableEq R'] [CommRing R] [StarRing R] [Fintype R] [DecidableEq R]
    (φ : R' →+* R) (hstar : ∀ x : R', φ (star x) = star (φ x)) {n m : ℕ}
    (L' : Matrix (Fin n) (Fin n) R') (B' : Matrix (Fin m) (Fin m) R') (F : ℕ)
    (hfiber : ∀ X ∈ hermitianRepFinset (L'.map φ) (B'.map φ),
      ((hermitianRepFinset L' B').filter (fun X' ↦ X'.map φ = X)).card = F) :
    hermitianRepCount L' B' = F * hermitianRepCount (L'.map φ) (B'.map φ) := by
  set S := hermitianRepFinset (L'.map φ) (B'.map φ)
  set T := hermitianRepFinset L' B'
  have hpart : T = S.biUnion (fun X ↦ T.filter (fun X' ↦ X'.map φ = X)) := by
    ext X'
    rw [Finset.mem_biUnion]
    constructor
    · intro hX'
      refine ⟨X'.map φ, ?_, Finset.mem_filter.mpr ⟨hX', rfl⟩⟩
      rw [mem_hermitianRepFinset_iff] at hX' ⊢
      rw [← map_hermitianGramPullback φ hstar, hX']
    · rintro ⟨_, _, hmem⟩
      exact (Finset.mem_filter.mp hmem).1
  have hdisj : (S : Set (Matrix (Fin n) (Fin m) R)).PairwiseDisjoint
      (fun X ↦ T.filter (fun X' ↦ X'.map φ = X)) := by
    intro X₁ _ X₂ _ hne A hA₁ hA₂ Y hY
    exact (hne ((Finset.mem_filter.mp (hA₁ hY)).2.symm.trans
      (Finset.mem_filter.mp (hA₂ hY)).2)).elim
  rw [hermitianRepCount, hermitianRepCount, show hermitianRepFinset L' B' = T from rfl,
    hpart, Finset.card_biUnion hdisj]
  calc
    ∑ X ∈ S, (T.filter (fun X' ↦ X'.map φ = X)).card = ∑ _ ∈ S, F :=
      Finset.sum_congr rfl hfiber
    _ = F * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 3. Local Euler Factors, Split & Inert Densities, and Ikeda Laurent Symmetry -/

/-- Splitting behavior of a finite place `v` of `F` in the quadratic extension `E / F`. -/
inductive LocalPlaceKind : Type
  | split : LocalPlaceKind
  | inert : LocalPlaceKind
  | ramified : LocalPlaceKind
/-- Value of the quadratic character `χ_{E/F, v}` on a uniformizer `ϖ_v` (`0` when ramified). -/
def quadUniformizerSign : LocalPlaceKind → ℤ
  | .split => 1
  | .inert => -1
  | .ramified => 0
/-- Uniformizer sign at a split place is `1`. -/
@[scoped simp] theorem quadUniformizerSign_split : quadUniformizerSign .split = 1 := rfl
/-- Uniformizer sign at an inert place is `-1`. -/
@[scoped simp] theorem quadUniformizerSign_inert : quadUniformizerSign .inert = -1 := rfl
/-- Uniformizer value at a ramified place is `0` (ramified Euler factor `L_v(s, χ_v) = 1`). -/
@[scoped simp] theorem quadUniformizerSign_ramified : quadUniformizerSign .ramified = 0 := rfl
/-- Local Euler eigenvalue of `χ_{E/F, v}^j` at `ϖ_v`: `1` for even `j`, `χ_v(ϖ_v)` for odd `j`. -/
def quadHeckePowerVal (pk : LocalPlaceKind) (j : ℕ) : ℤ :=
  if j % 2 = 0 then 1 else quadUniformizerSign pk
/-- Inverse local Euler factor `L_v(s, χ_{E/F, v}^j)⁻¹ = 1 - χ_v^j(ϖ_v) t` at `t = q_v^{-s}`. -/
def localQuadEulerInv (pk : LocalPlaceKind) (j : ℕ) (t : ℚ) : ℚ :=
  1 - (quadHeckePowerVal pk j : ℚ) * t
/-- Evaluation of `localQuadEulerInv` at `t = 0` equals `1`. -/
@[scoped simp] theorem localQuadEulerInv_zero (pk : LocalPlaceKind) (j : ℕ) :
    localQuadEulerInv pk j 0 = 1 := by
  simp [localQuadEulerInv]
/-- Universal Shimura-Ikeda local prefactor `γ_v(X) = ∏_{j=0}^{m-1} (1 - χ_v^j(ϖ_v) q^j X)`
at `X = q^{-2s}`, independent of the Fourier matrix `B`. -/
def localShimuraPrefactor (pk : LocalPlaceKind) (q m : ℕ) (X : ℚ) : ℚ :=
  ∏ j ∈ Finset.range m, localQuadEulerInv pk j ((q : ℚ) ^ j * X)
/-- Rank-`0` normalization `localShimuraPrefactor pk q 0 X = 1`. -/
@[scoped simp] theorem localShimuraPrefactor_zero (pk : LocalPlaceKind) (q : ℕ) (X : ℚ) :
    localShimuraPrefactor pk q 0 X = 1 := by
  simp [localShimuraPrefactor]
/-- Rank-`n` unramified Siegel-Weil prefactor `∏_{j=0}^{m-1} (1 - χ_v(ϖ_v)^{n - j} q^j X)`. -/
def unramifiedSiegelPrefactor (pk : LocalPlaceKind) (q n m : ℕ) (X : ℚ) : ℚ :=
  ∏ j ∈ Finset.range m, (1 - (quadUniformizerSign pk : ℚ) ^ (n - j) * (q : ℚ) ^ j * X)
private lemma unramified_sign_pow_eq (pk : LocalPlaceKind) (hunram : pk ≠ .ramified) (k : ℕ) :
    (quadUniformizerSign pk : ℚ) ^ k = (quadHeckePowerVal pk k : ℚ) := by
  cases pk with
  | split => simp [quadHeckePowerVal]
  | inert =>
    rw [quadUniformizerSign_inert, quadHeckePowerVal]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [ite_eq_left h0]
      rcases Nat.even_iff.mpr h0 with ⟨r, rfl⟩
      rw [← two_mul, pow_mul]
      norm_num
    · rw [ite_eq_right (by omega), quadUniformizerSign_inert]
      have hk : k = 2 * (k / 2) + 1 := by omega
      rw [hk, pow_add, pow_mul]
      norm_num
  | ramified => exact absurd rfl hunram
/-- Coincidence of `unramifiedSiegelPrefactor` and `localShimuraPrefactor` for even rank `n = 2k`
at unramified places. -/
theorem unramifiedSiegelPrefactor_even_rank (pk : LocalPlaceKind) (hunram : pk ≠ .ramified)
    (q k m : ℕ) (hm : m ≤ 2 * k) (X : ℚ) :
    unramifiedSiegelPrefactor pk q (2 * k) m X = localShimuraPrefactor pk q m X := by
  rw [unramifiedSiegelPrefactor, localShimuraPrefactor]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ 2 * k := (Finset.mem_range.mp hj).le.trans hm
  rw [localQuadEulerInv, unramified_sign_pow_eq pk hunram (2 * k - j)]
  have hmod : (2 * k - j) % 2 = j % 2 := by omega
  simp only [quadHeckePowerVal, hmod]
  ring
/-- Explicit Braun-Siegel unimodular local representation density at a **split** place
(`GL_n(𝔽_q)`): `∏_{j=0}^{m-1} (1 - q^{-(n - j)})` for `m ≤ n`, and `0` for `m > n`. -/
def splitUnimodularDensity (q n m : ℕ) : ℚ :=
  if m ≤ n then ∏ j ∈ Finset.range m, (1 - ((q : ℚ) ^ (n - j))⁻¹) else 0
/-- Rank-`0` normalization `splitUnimodularDensity q n 0 = 1`. -/
@[scoped simp] theorem splitUnimodularDensity_zero (q n : ℕ) :
    splitUnimodularDensity q n 0 = 1 := by
  simp [splitUnimodularDensity]
/-- Exact vanishing of `splitUnimodularDensity` when `n < m`. -/
theorem splitUnimodularDensity_eq_zero_of_gt (q : ℕ) {n m : ℕ} (hgt : n < m) :
    splitUnimodularDensity q n m = 0 := by
  rw [splitUnimodularDensity, ite_eq_right (not_le.mpr hgt)]
private lemma one_sub_inv_q_pow_pos {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (0 : ℚ) < 1 - ((q : ℚ) ^ k)⁻¹ := by
  have hq_cast : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have h2le : (2 : ℚ) ≤ (q : ℚ) ^ k := by
    calc
      (2 : ℚ) ≤ (q : ℚ) := hq_cast
      _ = (q : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℚ) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hinv_lt : ((q : ℚ) ^ k)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  linarith
/-- Strict positivity of `splitUnimodularDensity q n m` for all `2 ≤ q` and `m ≤ n`. -/
theorem splitUnimodularDensity_pos {q n m : ℕ} (hq : 2 ≤ q) (hmn : m ≤ n) :
    0 < splitUnimodularDensity q n m := by
  rw [splitUnimodularDensity, ite_eq_left hmn]
  refine Finset.prod_pos fun j hj ↦ ?_
  have hj_lt : j < m := Finset.mem_range.mp hj
  exact one_sub_inv_q_pow_pos hq (by omega)
/-- Strict upper bound `splitUnimodularDensity q n m < 1` for `2 ≤ q` and `1 ≤ m ≤ n`. -/
theorem splitUnimodularDensity_lt_one {q n m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (hmn : m ≤ n) :
    splitUnimodularDensity q n m < 1 := by
  rw [splitUnimodularDensity, ite_eq_left hmn]
  rcases m with _ | c
  · omega
  · rw [Finset.prod_range_succ]
    have hpref_le : ∀ d ≤ c, ∏ j ∈ Finset.range d, (1 - ((q : ℚ) ^ (n - j))⁻¹) ≤ 1 := by
      intro d hd
      induction d with
      | zero => simp
      | succ u ih =>
        rw [Finset.prod_range_succ]
        have hu_pos : (0 : ℚ) ≤ 1 - ((q : ℚ) ^ (n - u))⁻¹ :=
          (one_sub_inv_q_pow_pos hq (by omega)).le
        have hu_le : 1 - ((q : ℚ) ^ (n - u))⁻¹ ≤ 1 := by
          have hinv_nn : (0 : ℚ) ≤ ((q : ℚ) ^ (n - u))⁻¹ := by positivity
          linarith
        nlinarith [ih (Nat.le_of_succ_le hd)]
    have hc_le := hpref_le c le_rfl
    have hlast_pos : (0 : ℚ) < 1 - ((q : ℚ) ^ (n - c))⁻¹ := one_sub_inv_q_pow_pos hq (by omega)
    have hlast_lt : 1 - ((q : ℚ) ^ (n - c))⁻¹ < 1 := by
      have hinv_pos : (0 : ℚ) < ((q : ℚ) ^ (n - c))⁻¹ := by positivity
      linarith
    nlinarith
/-- Braun-Shimura-Ikeda identification at a **split** place (`X = q^{-n}`, `s_0 = (n - m)/2`). -/
theorem splitUnimodularDensity_eq_siegelPrefactor {q n m : ℕ} (hq : 0 < q) (hmn : m ≤ n) :
    unramifiedSiegelPrefactor .split q n m (((q : ℚ) ^ n)⁻¹) = splitUnimodularDensity q n m := by
  rw [unramifiedSiegelPrefactor, splitUnimodularDensity, ite_eq_left hmn]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := (Finset.mem_range.mp hj).le.trans hmn
  have hqn : (q : ℚ) ^ n = (q : ℚ) ^ j * (q : ℚ) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj_le]
  have hqj_ne : (q : ℚ) ^ j ≠ 0 := by positivity
  simp only [quadUniformizerSign_split, Int.cast_one, one_pow, one_mul]
  rw [hqn, mul_inv, mul_inv_cancel_left₀ hqj_ne]
/-- Explicit Braun-Shimura-Ikeda unimodular local representation density at an **inert** place
(`U_n(𝔽_{q^2})`): `∏_{j=0}^{m-1} (1 - (-1)^{n - j} q^{-(n - j)})` for `m ≤ n`, `0` for `m > n`. -/
def inertUnimodularDensity (q n m : ℕ) : ℚ :=
  if m ≤ n then ∏ j ∈ Finset.range m, (1 - (-1 : ℚ) ^ (n - j) * ((q : ℚ) ^ (n - j))⁻¹) else 0
/-- Rank-`0` normalization `inertUnimodularDensity q n 0 = 1`. -/
@[scoped simp] theorem inertUnimodularDensity_zero (q n : ℕ) :
    inertUnimodularDensity q n 0 = 1 := by
  simp [inertUnimodularDensity]
/-- Exact vanishing of `inertUnimodularDensity` when `n < m`. -/
theorem inertUnimodularDensity_eq_zero_of_gt (q : ℕ) {n m : ℕ} (hgt : n < m) :
    inertUnimodularDensity q n m = 0 := by
  rw [inertUnimodularDensity, ite_eq_right (not_le.mpr hgt)]
/-- Sign-alternating unitary base `(-q)^{-(n - j)}` rewrite of `inertUnimodularDensity`. -/
theorem inertUnimodularDensity_eq_neg_q_inv_pow {q n m : ℕ} (hmn : m ≤ n) :
    inertUnimodularDensity q n m = ∏ j ∈ Finset.range m, (1 - (-(q : ℚ))⁻¹ ^ (n - j)) := by
  rw [inertUnimodularDensity, ite_eq_left hmn]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hneg : (-(q : ℚ))⁻¹ = (-1 : ℚ) * (q : ℚ)⁻¹ := by ring
  rw [hneg, mul_pow, inv_pow]
private lemma inert_factor_pos {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (0 : ℚ) < 1 - (-1 : ℚ) ^ k * ((q : ℚ) ^ k)⁻¹ := by
  rcases Nat.even_or_odd' k with ⟨c, rfl | rfl⟩
  · have h1 : (-1 : ℚ) ^ (2 * c) = 1 := by
      rw [pow_mul]
      norm_num
    rw [h1, one_mul]
    exact one_sub_inv_q_pow_pos hq hk
  · have h1 : (-1 : ℚ) ^ (2 * c + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [h1, neg_one_mul, sub_neg_eq_add]
    positivity
/-- Strict positivity of `inertUnimodularDensity q n m` for all `2 ≤ q` and `m ≤ n`. -/
theorem inertUnimodularDensity_pos {q n m : ℕ} (hq : 2 ≤ q) (hmn : m ≤ n) :
    0 < inertUnimodularDensity q n m := by
  rw [inertUnimodularDensity, ite_eq_left hmn]
  refine Finset.prod_pos fun j hj ↦ ?_
  have hj_lt : j < m := Finset.mem_range.mp hj
  exact inert_factor_pos hq (by omega)
/-- Braun-Shimura-Ikeda identification at an **inert** place (`X = q^{-n}`, `s_0 = (n - m)/2`). -/
theorem inertUnimodularDensity_eq_siegelPrefactor {q n m : ℕ} (hq : 0 < q) (hmn : m ≤ n) :
    unramifiedSiegelPrefactor .inert q n m (((q : ℚ) ^ n)⁻¹) = inertUnimodularDensity q n m := by
  rw [unramifiedSiegelPrefactor, inertUnimodularDensity, ite_eq_left hmn]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := (Finset.mem_range.mp hj).le.trans hmn
  have hqn : (q : ℚ) ^ n = (q : ℚ) ^ j * (q : ℚ) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj_le]
  have hqj_ne : (q : ℚ) ^ j ≠ 0 := by positivity
  simp only [quadUniformizerSign_inert, Int.cast_neg, Int.cast_one]
  rw [hqn, mul_inv, mul_assoc ((-1 : ℚ) ^ (n - j)), mul_inv_cancel_left₀ hqj_ne]
/-- Hironaka-Ikeda factored local singular series `b_v(B, X) = γ_v(X) F_v(B, X)` (`F ∈ ℤ[X]`). -/
def localSingularSeriesPoly (pk : LocalPlaceKind) (q m : ℕ) (F : Polynomial ℤ) (X : ℚ) : ℚ :=
  localShimuraPrefactor pk q m X * Polynomial.eval₂ (Int.castRingHom ℚ) X F
/-- When `F ∈ ℤ[X]` has constant term `1`, `localSingularSeriesPoly` evaluates to `1` at `X = 0`. -/
theorem localSingularSeriesPoly_at_zero {pk : LocalPlaceKind} {q m : ℕ} {F : Polynomial ℤ}
    (hF0 : F.coeff 0 = 1) : localSingularSeriesPoly pk q m F 0 = 1 := by
  rw [localSingularSeriesPoly, localShimuraPrefactor]
  have hpref : (∏ j ∈ Finset.range m, localQuadEulerInv pk j ((q : ℚ) ^ j * 0)) = 1 :=
    Finset.prod_eq_one fun j _ ↦ by simp
  rw [hpref, one_mul, Polynomial.eval₂_at_zero, hF0, map_one]
/-- Explicit Hironaka-Ikeda diagonal polynomial `∏_{j=0}^{m-1} ∑_{r=0}^{e_j} (sgn * q^j X)^r`
in `ℤ[X]` attached to elementary-divisor valuations `e : Fin m → ℕ`. -/
noncomputable def ikedaDiagPoly {m : ℕ} (sgn : ℤ) (q : ℕ) (e : Fin m → ℕ) : Polynomial ℤ :=
  ∏ j : Fin m, ∑ r ∈ Finset.range (e j + 1),
    Polynomial.monomial r ((sgn * (q : ℤ) ^ j.val) ^ r)
/-- For unimodular `B` (`e = 0`), `ikedaDiagPoly` is identically `1 ∈ ℤ[X]`. -/
@[scoped simp] theorem ikedaDiagPoly_unimodular {m : ℕ} (sgn : ℤ) (q : ℕ) :
    ikedaDiagPoly sgn q (0 : Fin m → ℕ) = 1 := by
  simp [ikedaDiagPoly]
/-- For every valuation tuple `e : Fin m → ℕ`, `ikedaDiagPoly sgn q e` has constant term `1`. -/
theorem coeff_zero_ikedaDiagPoly {m : ℕ} (sgn : ℤ) (q : ℕ) (e : Fin m → ℕ) :
    (ikedaDiagPoly sgn q e).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ikedaDiagPoly, Polynomial.eval_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have heval : ∀ d : ℕ, Polynomial.eval 0
      (∑ r ∈ Finset.range (d + 1), Polynomial.monomial r ((sgn * (q : ℤ) ^ j.val) ^ r)) = 1 := by
    intro d
    induction d with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Polynomial.eval_add, ih, Polynomial.eval_monomial]
      simp
  exact heval (e j)
/-- Normalized Kac-Moody / Ikeda Laurent polynomial factor
`∏_{j=0}^{m-1} ∑_{r=0}^{e_j} sgn^r T^{2r - e_j}`. -/
def ikedaLaurentFactor {m : ℕ} (sgn : ℤ) (e : Fin m → ℕ) (T : ℚ) : ℚ :=
  ∏ j : Fin m, ∑ r ∈ Finset.range (e j + 1), (sgn : ℚ) ^ r * T ^ ((2 * (r : ℤ)) - (e j : ℤ))
/-- Unimodular (`e = 0`) normalization `ikedaLaurentFactor sgn 0 T = 1`. -/
@[scoped simp] theorem ikedaLaurentFactor_unimodular {m : ℕ} (sgn : ℤ) (T : ℚ) :
    ikedaLaurentFactor sgn (0 : Fin m → ℕ) T = 1 := by
  simp [ikedaLaurentFactor]
/-- Ikeda functional equation at a **split** place (`sgn = 1`): `F̃_v(B, T⁻¹) = F̃_v(B, T)`. -/
theorem ikedaLaurentFactor_split_inv {m : ℕ} (e : Fin m → ℕ) {T : ℚ} (hT : T ≠ 0) :
    ikedaLaurentFactor 1 e T⁻¹ = ikedaLaurentFactor 1 e T := by
  rw [ikedaLaurentFactor, ikedaLaurentFactor]
  simp only [Int.cast_one, one_pow, one_mul]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_range_reflect (fun r ↦ T ^ ((2 * (r : ℤ)) - (e j : ℤ))) (e j + 1)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ e j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub : e j + 1 - 1 - r = e j - r := by omega
  have hexp : -((2 * (r : ℤ)) - (e j : ℤ)) = 2 * ((e j - r : ℕ) : ℤ) - (e j : ℤ) := by
    rw [Nat.cast_sub hr_le]
    ring
  rw [hsub, rat_inv_zpow_eq hT, hexp]
/-- Ikeda functional equation at an **inert** place (`sgn = -1`) under `T ↦ T⁻¹`:
`F̃_v(B, T⁻¹) = (-1)^{∑_j e_j} F̃_v(B, T)`. -/
theorem ikedaLaurentFactor_inert_inv {m : ℕ} (e : Fin m → ℕ) {T : ℚ} (hT : T ≠ 0) :
    ikedaLaurentFactor (-1) e T⁻¹ =
      (-1 : ℚ) ^ (∑ j : Fin m, e j) * ikedaLaurentFactor (-1) e T := by
  rw [ikedaLaurentFactor, ikedaLaurentFactor, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Int.cast_neg, Int.cast_one]
  rw [Finset.mul_sum, ← Finset.sum_range_reflect
    (fun r ↦ (-1 : ℚ) ^ (e j) * ((-1 : ℚ) ^ r * T ^ ((2 * (r : ℤ)) - (e j : ℤ)))) (e j + 1)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ e j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub : e j + 1 - 1 - r = e j - r := by omega
  have hexp : -((2 * (r : ℤ)) - (e j : ℤ)) = 2 * ((e j - r : ℕ) : ℤ) - (e j : ℤ) := by
    rw [Nat.cast_sub hr_le]
    ring
  have hsgn : (-1 : ℚ) ^ (e j) * (-1 : ℚ) ^ (e j - r) = (-1 : ℚ) ^ r := by
    have hej : (-1 : ℚ) ^ (e j) = (-1 : ℚ) ^ r * (-1 : ℚ) ^ (e j - r) := by
      rw [← pow_add, Nat.add_sub_of_le hr_le]
    rw [hej, mul_assoc, ← mul_pow]
    norm_num
  rw [hsub, ← mul_assoc, hsgn, rat_inv_zpow_eq hT, hexp]
/-- Exact `T ↔ T⁻¹` symmetry of `ikedaLaurentFactor (-1) e` whenever `∑_j e_j` is even. -/
theorem ikedaLaurentFactor_inert_inv_of_even {m : ℕ} {e : Fin m → ℕ}
    (he : Even (∑ j : Fin m, e j)) {T : ℚ} (hT : T ≠ 0) :
    ikedaLaurentFactor (-1) e T⁻¹ = ikedaLaurentFactor (-1) e T := by
  rcases he with ⟨k, hk⟩
  rw [ikedaLaurentFactor_inert_inv e hT, hk, ← two_mul, pow_mul]
  norm_num
/-- Exact `T ↔ -T⁻¹` Kac-Moody / Ikeda symmetry at an **inert** place for arbitrary `e`:
`F̃_v(B, -T⁻¹) = F̃_v(B, T)`. -/
theorem ikedaLaurentFactor_inert_neg_inv {m : ℕ} (e : Fin m → ℕ) {T : ℚ} (hT : T ≠ 0) :
    ikedaLaurentFactor (-1) e (-T⁻¹) = ikedaLaurentFactor (-1) e T := by
  rw [ikedaLaurentFactor, ikedaLaurentFactor]
  simp only [Int.cast_neg, Int.cast_one]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_range_reflect
    (fun r ↦ (-1 : ℚ) ^ r * T ^ ((2 * (r : ℤ)) - (e j : ℤ))) (e j + 1)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ e j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub : e j + 1 - 1 - r = e j - r := by omega
  have hnegT : (-T⁻¹) ^ ((2 * (r : ℤ)) - (e j : ℤ)) =
      (-1 : ℚ) ^ (e j) * T ^ (2 * ((e j - r : ℕ) : ℤ) - (e j : ℤ)) := by
    have hsplit_z : (2 * (r : ℤ)) - (e j : ℤ) =
        2 * ((r : ℤ) - (e j : ℤ)) + (e j : ℤ) := by ring
    have hsgn_z : (-1 : ℚ) ^ ((2 * (r : ℤ)) - (e j : ℤ)) = (-1 : ℚ) ^ (e j) := by
      rw [hsplit_z, zpow_add₀ (by norm_num), rat_neg_one_zpow_two_mul, one_mul, zpow_natCast]
    have hexp : -((2 * (r : ℤ)) - (e j : ℤ)) = 2 * ((e j - r : ℕ) : ℤ) - (e j : ℤ) := by
      rw [Nat.cast_sub hr_le]
      ring
    rw [show (-T⁻¹ : ℚ) = (-1 : ℚ) * T⁻¹ by ring, mul_zpow, hsgn_z, rat_inv_zpow_eq hT, hexp]
  have hsgn_r : (-1 : ℚ) ^ r * (-1 : ℚ) ^ (e j) = (-1 : ℚ) ^ (e j - r) := by
    have hej : (-1 : ℚ) ^ (e j) = (-1 : ℚ) ^ r * (-1 : ℚ) ^ (e j - r) := by
      rw [← pow_add, Nat.add_sub_of_le hr_le]
    rw [hej, ← mul_assoc, ← mul_pow]
    norm_num
  rw [hsub, hnegT, ← mul_assoc, hsgn_r]

/-! ### 4. Ramified Unimodular Densities and the Codimension Parity Dichotomy -/

/-- Explicit ramified Shimura prefactor formula: odd-index factors drop out (`L_v(s, χ_v) = 1`),
leaving only even-index Euler factors `∏_{0 ≤ 2i < m} (1 - q^{2i} X)`. -/
theorem localShimuraPrefactor_ramified_eq (q m : ℕ) (X : ℚ) :
    localShimuraPrefactor .ramified q m X =
      ∏ i ∈ Finset.range ((m + 1) / 2), (1 - (q : ℚ) ^ (2 * i) * X) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [localShimuraPrefactor, Finset.prod_range_succ, ← localShimuraPrefactor, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have hdiv : (k + 2) / 2 = (k + 1) / 2 + 1 := by omega
      have hk2 : 2 * ((k + 1) / 2) = k := by omega
      rw [hdiv, Finset.prod_range_succ, localQuadEulerInv, quadHeckePowerVal,
        ite_eq_left h0, Int.cast_one, one_mul, hk2]
    · have hdiv : (k + 2) / 2 = (k + 1) / 2 := by omega
      rw [hdiv, localQuadEulerInv, quadHeckePowerVal, ite_eq_right (by omega),
        quadUniformizerSign_ramified, Int.cast_zero, zero_mul, sub_zero, mul_one]

/-- Normalized orthogonal group density factor `q^{-d(d-1)/2} #O_d^ε(𝔽_q)` governing unimodular
Hermitian reduction at a ramified quadratic place. -/
def ramifiedOrthogonalFactor (q d : ℕ) (eps : ℤ) : ℚ :=
  if d = 0 then
    if eps = 1 then 1 else 0
  else if d % 2 = 1 then
    2 * ∏ i ∈ Finset.Icc 1 (d / 2), (1 - ((q : ℚ) ^ (2 * i))⁻¹)
  else
    2 * (1 - (eps : ℚ) * ((q : ℚ) ^ (d / 2))⁻¹) *
      ∏ i ∈ Finset.Icc 1 (d / 2 - 1), (1 - ((q : ℚ) ^ (2 * i))⁻¹)

/-- Rank-`0` evaluation `ramifiedOrthogonalFactor q 0 1 = 1`. -/
@[scoped simp] theorem ramifiedOrthogonalFactor_zero_one (q : ℕ) :
    ramifiedOrthogonalFactor q 0 1 = 1 := rfl

private lemma one_sub_eps_inv_q_pow_pos {q r : ℕ} {eps : ℤ}
    (hq : 2 ≤ q) (hr : 1 ≤ r) (heps : eps = 1 ∨ eps = -1) :
    (0 : ℚ) < 1 - (eps : ℚ) * ((q : ℚ) ^ r)⁻¹ := by
  rcases heps with rfl | rfl
  · simp only [Int.cast_one, one_mul]
    exact one_sub_inv_q_pow_pos hq hr
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, sub_neg_eq_add, one_mul]
    positivity

/-- Strict positivity of `ramifiedOrthogonalFactor q d eps` for `q ≥ 2`, `d ≥ 1`, and
`eps ∈ {1, -1}`. -/
theorem ramifiedOrthogonalFactor_pos {q d : ℕ} {eps : ℤ}
    (hq : 2 ≤ q) (hd : 1 ≤ d) (heps : eps = 1 ∨ eps = -1) :
    0 < ramifiedOrthogonalFactor q d eps := by
  rw [ramifiedOrthogonalFactor, ite_eq_right (by omega)]
  split_ifs with hodd
  · refine mul_pos two_pos (Finset.prod_pos fun i hi ↦ ?_)
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    exact one_sub_inv_q_pow_pos hq (by omega)
  · refine mul_pos (mul_pos two_pos (one_sub_eps_inv_q_pow_pos hq (by omega) heps))
      (Finset.prod_pos fun i hi ↦ ?_)
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    exact one_sub_inv_q_pow_pos hq (by omega)

/-- Unimodular local Hermitian representation density at a **ramified** quadratic place for
ambient discriminant sign `epsL ∈ {±1}` and orthogonal-complement sign `epsW = epsL * epsB`. -/
def ramifiedUnimodularDensity (q n m : ℕ) (epsL epsW : ℤ) : ℚ :=
  if m ≤ n then
    if m = n ∧ epsW ≠ 1 then 0
    else ramifiedOrthogonalFactor q n epsL / ramifiedOrthogonalFactor q (n - m) epsW
  else 0

/-- Exact vanishing of `ramifiedUnimodularDensity` when `n < m`. -/
theorem ramifiedUnimodularDensity_eq_zero_of_gt (q : ℕ) {n m : ℕ} (hgt : n < m)
    (epsL epsW : ℤ) : ramifiedUnimodularDensity q n m epsL epsW = 0 := by
  rw [ramifiedUnimodularDensity, ite_eq_right (not_le.mpr hgt)]

/-- Strict positivity of `ramifiedUnimodularDensity` for `2 ≤ q`, `m < n`, and
`epsL, epsW ∈ {1, -1}`. -/
theorem ramifiedUnimodularDensity_pos_of_lt {q n m : ℕ} {epsL epsW : ℤ}
    (hq : 2 ≤ q) (hmn : m < n) (hepsL : epsL = 1 ∨ epsL = -1)
    (hepsW : epsW = 1 ∨ epsW = -1) :
    0 < ramifiedUnimodularDensity q n m epsL epsW := by
  rw [ramifiedUnimodularDensity, ite_eq_left hmn.le, ite_eq_right (fun h ↦ hmn.ne h.1)]
  exact div_pos (ramifiedOrthogonalFactor_pos hq (by omega) hepsL)
    (ramifiedOrthogonalFactor_pos hq (by omega) hepsW)

private lemma prod_Icc_split {f : ℕ → ℚ} {r k : ℕ} (hrk : r ≤ k) :
    ∏ i ∈ Finset.Icc 1 k, f i =
      (∏ i ∈ Finset.Icc 1 r, f i) * ∏ i ∈ Finset.Icc (r + 1) k, f i := by
  have hunion : Finset.Icc 1 k = Finset.Icc 1 r ∪ Finset.Icc (r + 1) k := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) k) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [hunion, Finset.prod_union hdisj]

/-- **Ramified Codimension Parity Dichotomy (Odd Codimension)**: for odd ambient rank `n = 2k + 1`
and odd codimension `n - m = 2r + 1` (`r ≤ k`), `ramifiedUnimodularDensity` equals
`∏_{i = r + 1}^k (1 - q^{-2i})` and is completely independent of `epsL` and `epsW`. -/
theorem ramifiedUnimodularDensity_odd_odd {q k r : ℕ} (hq : 2 ≤ q) (hrk : r ≤ k)
    (epsL epsW : ℤ) :
    ramifiedUnimodularDensity q (2 * k + 1) (2 * (k - r)) epsL epsW =
      ∏ i ∈ Finset.Icc (r + 1) k, (1 - ((q : ℚ) ^ (2 * i))⁻¹) := by
  have hlt : 2 * (k - r) < 2 * k + 1 := by omega
  have hdiff : 2 * k + 1 - 2 * (k - r) = 2 * r + 1 := by omega
  rw [ramifiedUnimodularDensity, ite_eq_left hlt.le, ite_eq_right (fun h ↦ hlt.ne h.1), hdiff]
  have hn_odd : ramifiedOrthogonalFactor q (2 * k + 1) epsL =
      2 * ∏ i ∈ Finset.Icc 1 k, (1 - ((q : ℚ) ^ (2 * i))⁻¹) := by
    rw [ramifiedOrthogonalFactor, ite_eq_right (by omega), ite_eq_left (by omega),
      show (2 * k + 1) / 2 = k by omega]
  have hd_odd : ramifiedOrthogonalFactor q (2 * r + 1) epsW =
      2 * ∏ i ∈ Finset.Icc 1 r, (1 - ((q : ℚ) ^ (2 * i))⁻¹) := by
    rw [ramifiedOrthogonalFactor, ite_eq_right (by omega), ite_eq_left (by omega),
      show (2 * r + 1) / 2 = r by omega]
  have hden_pos : (0 : ℚ) < 2 * ∏ i ∈ Finset.Icc 1 r, (1 - ((q : ℚ) ^ (2 * i))⁻¹) := by
    refine mul_pos two_pos (Finset.prod_pos fun i hi ↦ ?_)
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    exact one_sub_inv_q_pow_pos hq (by omega)
  rw [hn_odd, hd_odd, prod_Icc_split hrk, ← mul_assoc]
  exact mul_div_cancel_left₀ _ hden_pos.ne'

/-- **Ramified Codimension Parity Dichotomy (Even Positive Codimension)**: for odd ambient rank
`n = 2k + 1` and even codimension `n - m = 2r` (`1 ≤ r ≤ k`), `ramifiedUnimodularDensity` equals
`(1 + epsW * q^{-r}) * ∏_{i = r + 1}^k (1 - q^{-2i})`, exhibiting explicit dependence on the
nontrivial unit character `epsW ∈ {±1}` and polynomiality in `q⁻¹`. -/
theorem ramifiedUnimodularDensity_odd_even {q k r : ℕ} {epsW : ℤ}
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hrk : r ≤ k) (epsL : ℤ) (hepsW : epsW = 1 ∨ epsW = -1) :
    ramifiedUnimodularDensity q (2 * k + 1) (2 * (k - r) + 1) epsL epsW =
      (1 + (epsW : ℚ) * ((q : ℚ) ^ r)⁻¹) *
        ∏ i ∈ Finset.Icc (r + 1) k, (1 - ((q : ℚ) ^ (2 * i))⁻¹) := by
  have hlt : 2 * (k - r) + 1 < 2 * k + 1 := by omega
  have hdiff : 2 * k + 1 - (2 * (k - r) + 1) = 2 * r := by omega
  rw [ramifiedUnimodularDensity, ite_eq_left hlt.le, ite_eq_right (fun h ↦ hlt.ne h.1), hdiff]
  have hn_odd : ramifiedOrthogonalFactor q (2 * k + 1) epsL =
      2 * ∏ i ∈ Finset.Icc 1 k, (1 - ((q : ℚ) ^ (2 * i))⁻¹) := by
    rw [ramifiedOrthogonalFactor, ite_eq_right (by omega), ite_eq_left (by omega),
      show (2 * k + 1) / 2 = k by omega]
  have hd_even : ramifiedOrthogonalFactor q (2 * r) epsW =
      2 * (1 - (epsW : ℚ) * ((q : ℚ) ^ r)⁻¹) *
        ∏ i ∈ Finset.Icc 1 (r - 1), (1 - ((q : ℚ) ^ (2 * i))⁻¹) := by
    rw [ramifiedOrthogonalFactor, ite_eq_right (by omega), ite_eq_right (by omega),
      show 2 * r / 2 = r by omega]
  have hr_split : ∏ i ∈ Finset.Icc 1 r, (1 - ((q : ℚ) ^ (2 * i))⁻¹) =
      (∏ i ∈ Finset.Icc 1 (r - 1), (1 - ((q : ℚ) ^ (2 * i))⁻¹)) *
        (1 - ((q : ℚ) ^ (2 * r))⁻¹) := by
    have hstep := prod_Icc_split (f := fun i ↦ 1 - ((q : ℚ) ^ (2 * i))⁻¹)
      (show r - 1 ≤ r by omega)
    have hsingle : Finset.Icc (r - 1 + 1) r = {r} := by
      rw [Nat.sub_add_cancel hr, Finset.Icc_self]
    rw [hstep, hsingle, Finset.prod_singleton]
  have hsq_eps : (epsW : ℚ) ^ 2 = 1 := by
    rcases hepsW with rfl | rfl
    · norm_num
    · norm_num
  have hdiff_sq : 1 - ((q : ℚ) ^ (2 * r))⁻¹ =
      (1 - (epsW : ℚ) * ((q : ℚ) ^ r)⁻¹) * (1 + (epsW : ℚ) * ((q : ℚ) ^ r)⁻¹) := by
    have hq2r : ((q : ℚ) ^ (2 * r))⁻¹ = (((q : ℚ) ^ r)⁻¹) ^ 2 := by
      rw [mul_comm 2 r, pow_mul, inv_pow]
    calc
      1 - ((q : ℚ) ^ (2 * r))⁻¹ = 1 - (epsW : ℚ) ^ 2 * (((q : ℚ) ^ r)⁻¹) ^ 2 := by
        rw [hq2r, hsq_eps, one_mul]
      _ = (1 - (epsW : ℚ) * ((q : ℚ) ^ r)⁻¹) * (1 + (epsW : ℚ) * ((q : ℚ) ^ r)⁻¹) := by ring
  have hden_pos : 0 < ramifiedOrthogonalFactor q (2 * r) epsW :=
    ramifiedOrthogonalFactor_pos hq (by omega) hepsW
  rw [hn_odd, prod_Icc_split hrk, hr_split, hdiff_sq]
  have hnum : 2 * ((∏ i ∈ Finset.Icc 1 (r - 1), (1 - ((q : ℚ) ^ (2 * i))⁻¹)) *
        ((1 - (epsW : ℚ) * ((q : ℚ) ^ r)⁻¹) * (1 + (epsW : ℚ) * ((q : ℚ) ^ r)⁻¹)) *
          ∏ i ∈ Finset.Icc (r + 1) k, (1 - ((q : ℚ) ^ (2 * i))⁻¹)) =
      ramifiedOrthogonalFactor q (2 * r) epsW *
        ((1 + (epsW : ℚ) * ((q : ℚ) ^ r)⁻¹) *
          ∏ i ∈ Finset.Icc (r + 1) k, (1 - ((q : ℚ) ^ (2 * i))⁻¹)) := by
    rw [hd_even]
    ring
  rw [hnum, mul_div_cancel_left₀ _ hden_pos.ne']

/-- Explicit integer polynomial `(1 + epsW * X^r) * ∏_{i = r + 1}^k (1 - X^{2i}) ∈ ℤ[X]`
realizing `ramifiedUnimodularDensity` at `X = q⁻¹`. -/
noncomputable def ramifiedEvenCodimPoly (r k : ℕ) (epsW : ℤ) : Polynomial ℤ :=
  (1 + Polynomial.C epsW * Polynomial.X ^ r) *
    ∏ i ∈ Finset.Icc (r + 1) k, (1 - Polynomial.X ^ (2 * i))

/-- Constant term `(ramifiedEvenCodimPoly r k epsW).coeff 0 = 1` for `1 ≤ r`. -/
theorem coeff_zero_ramifiedEvenCodimPoly {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (epsW : ℤ) :
    (ramifiedEvenCodimPoly r k epsW).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ramifiedEvenCodimPoly, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), mul_zero, add_zero, one_mul,
    Polynomial.eval_prod]
  refine Finset.prod_eq_one fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Nat.le_add_left 1 r).trans (Finset.mem_Icc.mp hi).1
  rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (by omega), sub_zero]

/-- Evaluating `ramifiedEvenCodimPoly r k epsW` at `q⁻¹` recovers `ramifiedUnimodularDensity`. -/
theorem eval_ramifiedEvenCodimPoly_eq_density {q k r : ℕ} {epsW : ℤ}
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hrk : r ≤ k) (epsL : ℤ) (hepsW : epsW = 1 ∨ epsW = -1) :
    Polynomial.eval₂ (Int.castRingHom ℚ) (q : ℚ)⁻¹ (ramifiedEvenCodimPoly r k epsW) =
      ramifiedUnimodularDensity q (2 * k + 1) (2 * (k - r) + 1) epsL epsW := by
  rw [ramifiedUnimodularDensity_odd_even hq hr hrk epsL hepsW, ramifiedEvenCodimPoly]
  change (Polynomial.eval₂RingHom (Int.castRingHom ℚ) (q : ℚ)⁻¹)
    ((1 + Polynomial.C epsW * Polynomial.X ^ r) *
      ∏ i ∈ Finset.Icc (r + 1) k, (1 - Polynomial.X ^ (2 * i))) = _
  rw [map_mul, map_prod]
  rcases hepsW with rfl | rfl
  · simp [inv_pow]
  · simp [inv_pow]

/-! ### 5. Global Genus Positivity and Compiled Sharpness Counterexamples -/

/-- Unified unimodular local representation density dispatching across `split`, `inert`, and
`ramified` quadratic places. -/
def localUnimodularDensity (pk : LocalPlaceKind) (q n m : ℕ) (epsL epsW : ℤ) : ℚ :=
  match pk with
  | .split => splitUnimodularDensity q n m
  | .inert => inertUnimodularDensity q n m
  | .ramified => ramifiedUnimodularDensity q n m epsL epsW

/-- Strict positivity of `localUnimodularDensity` across **all three place types** whenever
`2 ≤ q`, `m < n`, and `epsL, epsW ∈ {1, -1}`. -/
theorem localUnimodularDensity_pos_of_lt (pk : LocalPlaceKind) {q n m : ℕ} {epsL epsW : ℤ}
    (hq : 2 ≤ q) (hmn : m < n) (hepsL : epsL = 1 ∨ epsL = -1)
    (hepsW : epsW = 1 ∨ epsW = -1) :
    0 < localUnimodularDensity pk q n m epsL epsW := by
  cases pk with
  | split => exact splitUnimodularDensity_pos hq hmn.le
  | inert => exact inertUnimodularDensity_pos hq hmn.le
  | ramified => exact ramifiedUnimodularDensity_pos_of_lt hq hmn hepsL hepsW

/-- Unramified Siegel-Weil specialization of `localSingularSeriesPoly` on `ikedaDiagPoly` at
`e = 0` and `X = q^{-2r}` (`m ≤ 2r`), recovering `localUnimodularDensity` at split and inert
places. -/
theorem localSingularSeriesPoly_unramified_unimodular {pk : LocalPlaceKind}
    (hunram : pk ≠ .ramified) {q r m : ℕ} (hq : 0 < q) (hm : m ≤ 2 * r) (epsL epsW : ℤ) :
    localSingularSeriesPoly pk q m (ikedaDiagPoly (quadUniformizerSign pk) q (0 : Fin m → ℕ))
        (((q : ℚ) ^ (2 * r))⁻¹) =
      localUnimodularDensity pk q (2 * r) m epsL epsW := by
  rw [localSingularSeriesPoly, ikedaDiagPoly_unimodular, Polynomial.eval₂_one, mul_one,
    ← unramifiedSiegelPrefactor_even_rank pk hunram q r m hm]
  cases pk with
  | split => exact splitUnimodularDensity_eq_siegelPrefactor hq hm
  | inert => exact inertUnimodularDensity_eq_siegelPrefactor hq hm
  | ramified => exact absurd rfl hunram

/-- Finite Eulerian genus product `∏_{v ∈ S} α_v` of local representation densities. -/
def genusDensityProduct {ι : Type*} (S : Finset ι) (α : ι → ℚ) : ℚ :=
  ∏ v ∈ S, α v

/-- Explicit product unfolding equation for `genusDensityProduct`. -/
theorem genusDensityProduct_def {ι : Type*} (S : Finset ι) (α : ι → ℚ) :
    genusDensityProduct S α = ∏ v ∈ S, α v :=
  rfl

/-- Empty-set normalization `genusDensityProduct ∅ α = 1`. -/
@[scoped simp] theorem genusDensityProduct_empty {ι : Type*} (α : ι → ℚ) :
    genusDensityProduct (∅ : Finset ι) α = 1 := by
  simp [genusDensityProduct]

/-- Disjoint-union multiplicativity of `genusDensityProduct`. -/
theorem genusDensityProduct_union {ι : Type*} [DecidableEq ι] {S₁ S₂ : Finset ι}
    (hdisj : Disjoint S₁ S₂) (α : ι → ℚ) :
    genusDensityProduct (S₁ ∪ S₂) α = genusDensityProduct S₁ α * genusDensityProduct S₂ α := by
  rw [genusDensityProduct, genusDensityProduct, genusDensityProduct, Finset.prod_union hdisj]

/-- Siegel-Weil-Braun genus positivity: if every local representation density in `S` is strictly
positive, then `genusDensityProduct S α > 0`. -/
theorem genusDensityProduct_pos {ι : Type*} {S : Finset ι} {α : ι → ℚ}
    (hpos : ∀ v ∈ S, 0 < α v) : 0 < genusDensityProduct S α := by
  rw [genusDensityProduct]
  exact Finset.prod_pos hpos

/-- **Sharpness Counterexample 1 (Finite-Ring Pigeonhole Rank Obstruction)**: over any nontrivial
finite commutative ring `R` with involution, if `n < m` and `B` is unimodular (`IsUnit B.det`),
then `hermitianRepCount L B = 0` for every `n × n` matrix `L`. -/
theorem hermitianRepCount_eq_zero_of_lt_of_isUnit_det {R : Type*} [CommRing R] [StarRing R]
    [Fintype R] [DecidableEq R] [Nontrivial R] {n m : ℕ} (hnm : n < m)
    (L : Matrix (Fin n) (Fin n) R) {B : Matrix (Fin m) (Fin m) R} (hB : IsUnit B.det) :
    hermitianRepCount L B = 0 := by
  rw [hermitianRepCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro X hX
  rw [mem_hermitianRepFinset_iff, hermitianGramPullback] at hX
  have hinj : Function.Injective X.mulVec := by
    intro u v huv
    have hleft := congrArg (B⁻¹ * Xᴴ * L).mulVec huv
    simp only [Matrix.mulVec_mulVec] at hleft
    have hassoc : B⁻¹ * Xᴴ * L * X = 1 := by
      calc
        B⁻¹ * Xᴴ * L * X = B⁻¹ * (Xᴴ * L * X) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hX, Matrix.nonsing_inv_mul B hB]
    simpa [hassoc] using hleft
  have hcard_le := Fintype.card_le_of_injective X.mulVec hinj
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard_le
  have hcard_lt : Fintype.card R ^ n < Fintype.card R ^ m :=
    Nat.pow_lt_pow_right Fintype.one_lt_card hnm
  omega

/-- Vanishing of `localHermitianDensity` whenever `n < m` and `B` is unimodular over a nontrivial
finite commutative ring with involution. -/
theorem localHermitianDensity_eq_zero_of_lt_of_isUnit_det {R : Type*} [CommRing R] [StarRing R]
    [Fintype R] [DecidableEq R] [Nontrivial R] (q r : ℕ) {n m : ℕ} (hnm : n < m)
    (L : Matrix (Fin n) (Fin n) R) {B : Matrix (Fin m) (Fin m) R} (hB : IsUnit B.det) :
    localHermitianDensity q r L B = 0 := by
  rw [localHermitianDensity, hermitianRepCount_eq_zero_of_lt_of_isUnit_det hnm L hB,
    normalizedRepDensity_zero_count]

private lemma split_factor_le_inert_factor (q k : ℕ) :
    1 - ((q : ℚ) ^ k)⁻¹ ≤ 1 - (-1 : ℚ) ^ k * ((q : ℚ) ^ k)⁻¹ := by
  rcases Nat.even_or_odd' k with ⟨c, rfl | rfl⟩
  · have h1 : (-1 : ℚ) ^ (2 * c) = 1 := by
      rw [pow_mul]
      norm_num
    rw [h1, one_mul]
  · have h1 : (-1 : ℚ) ^ (2 * c + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [h1, neg_one_mul, sub_neg_eq_add]
    have hp : (0 : ℚ) ≤ ((q : ℚ) ^ (2 * c + 1))⁻¹ := by positivity
    linarith

private lemma prod_split_le_prod_inert {q n : ℕ} (hq : 2 ≤ q) :
    ∀ c ≤ n, (∏ j ∈ Finset.range c, (1 - ((q : ℚ) ^ (n - j))⁻¹)) ≤
      ∏ j ∈ Finset.range c, (1 - (-1 : ℚ) ^ (n - j) * ((q : ℚ) ^ (n - j))⁻¹) := by
  intro c hc
  induction c with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    refine mul_le_mul (ih (Nat.le_of_succ_le hc)) (split_factor_le_inert_factor q (n - d))
      (one_sub_inv_q_pow_pos hq (by omega)).le ?_
    refine Finset.prod_nonneg fun j hj ↦ ?_
    have hj_lt : j < d := Finset.mem_range.mp hj
    exact (inert_factor_pos hq (by omega)).le

/-- **Sharpness Counterexample 2a (Strict Inert Dominance for `2 ≤ m ≤ n`)**: for every prime
power `q ≥ 2` and every rank pair `2 ≤ m ≤ n`, the sign-alternating unitary inert density is
strictly larger than the split `GL_n(𝔽_q)` density. -/
theorem splitUnimodularDensity_lt_inertUnimodularDensity {q n m : ℕ}
    (hq : 2 ≤ q) (hm : 2 ≤ m) (hmn : m ≤ n) :
    splitUnimodularDensity q n m < inertUnimodularDensity q n m := by
  rw [splitUnimodularDensity, inertUnimodularDensity, ite_eq_left hmn, ite_eq_left hmn]
  set c := m - 2
  have hmc : m = c + 2 := by omega
  rw [hmc]
  simp only [Finset.prod_range_succ, mul_assoc]
  set a := n - (c + 1)
  have ha1 : a ≥ 1 := by omega
  have hnc : n - c = a + 1 := by omega
  rw [hnc]
  have hpair_lt : (1 - ((q : ℚ) ^ (a + 1))⁻¹) * (1 - ((q : ℚ) ^ a)⁻¹) <
      (1 - (-1 : ℚ) ^ (a + 1) * ((q : ℚ) ^ (a + 1))⁻¹) *
        (1 - (-1 : ℚ) ^ a * ((q : ℚ) ^ a)⁻¹) := by
    rcases Nat.even_or_odd' a with ⟨t, ha | ha⟩
    · rw [ha]
      have ht1 : 1 ≤ 2 * t := ha ▸ ha1
      have hev : (-1 : ℚ) ^ (2 * t) = 1 := by
        rw [pow_mul]
        norm_num
      have hodd : (-1 : ℚ) ^ (2 * t + 1) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      rw [hev, hodd, one_mul, neg_one_mul, sub_neg_eq_add]
      have hp1 : (0 : ℚ) < 1 - ((q : ℚ) ^ (2 * t))⁻¹ := one_sub_inv_q_pow_pos hq ht1
      have hinv : (0 : ℚ) < ((q : ℚ) ^ (2 * t + 1))⁻¹ := by positivity
      nlinarith
    · rw [ha]
      have hodd : (-1 : ℚ) ^ (2 * t + 1) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      have hev : (-1 : ℚ) ^ (2 * t + 1 + 1) = 1 := by
        rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, pow_mul]
        norm_num
      rw [hodd, hev, one_mul, neg_one_mul, sub_neg_eq_add]
      have hp1 : (0 : ℚ) < 1 - ((q : ℚ) ^ (2 * t + 1 + 1))⁻¹ := one_sub_inv_q_pow_pos hq (by omega)
      have hinv : (0 : ℚ) < ((q : ℚ) ^ (2 * t + 1))⁻¹ := by positivity
      nlinarith
  have hpref_pos : (0 : ℚ) < ∏ j ∈ Finset.range c, (1 - ((q : ℚ) ^ (n - j))⁻¹) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hj_lt : j < c := Finset.mem_range.mp hj
    exact one_sub_inv_q_pow_pos hq (by omega)
  have hpref_le := @prod_split_le_prod_inert q n hq c (by omega)
  have hpair_pos : (0 : ℚ) < (1 - ((q : ℚ) ^ (a + 1))⁻¹) * (1 - ((q : ℚ) ^ a)⁻¹) :=
    mul_pos (one_sub_inv_q_pow_pos hq (by omega)) (one_sub_inv_q_pow_pos hq ha1)
  nlinarith

/-- **Sharpness Counterexample 2b (Sharpness of `2 ≤ m` at Even Ambient Rank)**: for `2 ≤ q` and
`1 ≤ k`, at `m = 1` and even ambient rank `n = 2k`, `inertUnimodularDensity` coincides with
`splitUnimodularDensity` while remaining strictly positive. -/
theorem inertUnimodularDensity_one_even_eq_split {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    inertUnimodularDensity q (2 * k) 1 = splitUnimodularDensity q (2 * k) 1 ∧
      0 < splitUnimodularDensity q (2 * k) 1 := by
  have hle : 1 ≤ 2 * k := by omega
  refine ⟨?_, splitUnimodularDensity_pos hq hle⟩
  rw [inertUnimodularDensity, splitUnimodularDensity, ite_eq_left hle, ite_eq_left hle,
    Finset.prod_range_one, Finset.prod_range_one, Nat.sub_zero, pow_mul]
  norm_num

/-- **Sharpness Counterexample 3 (Ramified Unit-Discriminant Sensitivity & Full-Rank Obstruction)**:
at even positive codimension `n - m = 2r` (`1 ≤ r ≤ k`), `epsW = -1` gives strictly smaller
density than `epsW = 1`, while at full rank `m = n`, `epsW = -1` forces exact local vanishing. -/
theorem ramifiedUnimodularDensity_sign_strict_and_obstruction {q k r : ℕ}
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hrk : r ≤ k) (epsL : ℤ) :
    ramifiedUnimodularDensity q (2 * k + 1) (2 * (k - r) + 1) epsL (-1) <
        ramifiedUnimodularDensity q (2 * k + 1) (2 * (k - r) + 1) epsL 1 ∧
      ramifiedUnimodularDensity q (2 * k + 1) (2 * k + 1) epsL (-1) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [ramifiedUnimodularDensity_odd_even hq hr hrk epsL (Or.inr rfl),
      ramifiedUnimodularDensity_odd_even hq hr hrk epsL (Or.inl rfl)]
    have hprod_pos : (0 : ℚ) < ∏ i ∈ Finset.Icc (r + 1) k, (1 - ((q : ℚ) ^ (2 * i))⁻¹) := by
      refine Finset.prod_pos fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Nat.le_add_left 1 r).trans (Finset.mem_Icc.mp hi).1
      exact one_sub_inv_q_pow_pos hq (by omega)
    have hinv_pos : (0 : ℚ) < ((q : ℚ) ^ r)⁻¹ := by positivity
    simp only [Int.cast_neg, Int.cast_one, one_mul, neg_one_mul]
    nlinarith
  · rw [ramifiedUnimodularDensity, ite_eq_left le_rfl, ite_eq_left ⟨rfl, by decide⟩]

/-- Ground higher-rank evaluation at `(q, n, m) = (2, 3, 2)` comparing split (`21 / 32`) and inert
(`27 / 32`) unimodular representation densities. -/
theorem unimodularDensities_rankTwo_three_at_two :
    splitUnimodularDensity 2 3 2 = 21 / 32 ∧ inertUnimodularDensity 2 3 2 = 27 / 32 := by
  simp only [splitUnimodularDensity, inertUnimodularDensity, Finset.prod_range_succ,
    Finset.prod_range_zero]
  norm_num

/-- Ground higher-rank evaluation at `(q, n, m) = (3, 4, 2)` exhibiting `inertUnimodularDensity > 1`
(`2240 / 2187 > 1`) in contrast to `splitUnimodularDensity < 1` (`2080 / 2187`). -/
theorem unimodularDensities_rankTwo_four_at_three :
    splitUnimodularDensity 3 4 2 = 2080 / 2187 ∧ inertUnimodularDensity 3 4 2 = 2240 / 2187 := by
  simp only [splitUnimodularDensity, inertUnimodularDensity, Finset.prod_range_succ,
    Finset.prod_range_zero]
  norm_num

end NumberTheory.Automorphic
