module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stable-Range Unitary Oscillator Pairing, Theta Nonvanishing, and Lift Injectivity

Formalizes Jian-Shu Li's stable-range unitary theta-lifting positivity, nonvanishing, and
injectivity (J.-S. Li, *Invent. Math.* **97** (1989), 237--255, Section 5, Lemma 5.3 and Theorem A)
with Roger Howe's dual-pair commutants (R. Howe, *J. Amer. Math. Soc.* **2** (1989), Sections 4--5).

## Main declarations

- `RepresentationTheory.WeilRepresentation.LiOscillatorEmbed.stiefelEmbed`,
  `RepresentationTheory.WeilRepresentation.LiOscillatorEmbed.isoDoubleFrame`,
  `RepresentationTheory.WeilRepresentation.LiOscillatorEmbed.liMomentFrame`.
- `RepresentationTheory.WeilRepresentation.LiOscillatorEmbed.DualPairTheta`,
  `RepresentationTheory.WeilRepresentation.LiOscillatorEmbed.liPairing`,
  `RepresentationTheory.WeilRepresentation.LiOscillatorEmbed.isotypicProj`,
  `RepresentationTheory.WeilRepresentation.LiOscillatorEmbed.liRadical`.
- `RepresentationTheory.WeilRepresentation.LiOscillatorEmbed.schrodAct`,
  `RepresentationTheory.WeilRepresentation.LiOscillatorEmbed.thetaAct`,
  `RepresentationTheory.WeilRepresentation.LiOscillatorEmbed.thetaInner`,
  `RepresentationTheory.WeilRepresentation.LiOscillatorEmbed.thetaSubspace`,
  `RepresentationTheory.WeilRepresentation.LiOscillatorEmbed.thetaLiftIdx_injective`.

## Source correspondence

- J.-S. Li, *Invent. Math.* **97** (1989), Section 5, Lemma 5.3 and Theorem A: `liMomentFrame`,
  `momentGram_liMomentFrame`, `liPairing`, `li_pairing_pos_of_free_orbit`, `thetaInner_pos_def`,
  `thetaSubspace_injective`, `thetaLiftIdx_injective`.
- R. Howe, *J. Amer. Math. Soc.* **2** (1989), Sections 4--5: `DualPairTheta`,
  `IsHoweBicommutant`, `intertwiner_maps_thetaSubspace`.
-/

@[expose] public section

namespace RepresentationTheory.WeilRepresentation.LiOscillatorEmbed

section StiefelAndMomentFrames
/-- Canonical full-row-rank $n \times m$ Stiefel frame $[I_n \mid 0]$ for $n \le m$. -/
def stiefelEmbed (R : Type*) [CommRing R] (n m : ℕ) (hnm : n ≤ m) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j ↦ if j = Fin.castLE hnm i then 1 else 0

/-- Matrix entry evaluation for `stiefelEmbed`. -/
@[scoped simp]
theorem stiefelEmbed_apply (R : Type*) [CommRing R] (n m : ℕ) (hnm : n ≤ m)
    (i : Fin n) (j : Fin m) :
    stiefelEmbed R n m hnm i j = if j = Fin.castLE hnm i then 1 else 0 := rfl
private theorem stiefelEmbed_mul_transpose (R : Type*) [CommRing R] (n m : ℕ) (hnm : n ≤ m) :
    stiefelEmbed R n m hnm * (stiefelEmbed R n m hnm).transpose = 1 := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, stiefelEmbed_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.castLE hnm i)]
  · by_cases hik : i = k
    · simp [hik]
    · have hc : Fin.castLE hnm i ≠ Fin.castLE hnm k :=
        fun h ↦ hik (Fin.ext (by simpa using congrArg Fin.val h))
      simp [hik, hc]
  · exact fun _ _ hj ↦ by simp [hj]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ _))
private theorem eq_one_of_rightInv {R : Type*} [CommRing R] {n m : ℕ}
    {X : Matrix (Fin n) (Fin m) R} {Y : Matrix (Fin m) (Fin n) R} (hXY : X * Y = 1)
    {g : Matrix (Fin n) (Fin n) R} (hg : g * X = X) : g = 1 := by
  rw [← Matrix.mul_one g, ← hXY, ← Matrix.mul_assoc, hg, hXY]

/-- Left multiplication fixes `stiefelEmbed R n m hnm` if and only if $g = I_n$. -/
theorem mul_stiefelEmbed_eq_iff (R : Type*) [CommRing R] (n m : ℕ) (hnm : n ≤ m)
    (g : Matrix (Fin n) (Fin n) R) :
    g * stiefelEmbed R n m hnm = stiefelEmbed R n m hnm ↔ g = 1 :=
  ⟨eq_one_of_rightInv (stiefelEmbed_mul_transpose R n m hnm), fun h ↦ by rw [h, Matrix.one_mul]⟩

/-- Positive-signature block index `i ↦ i` in `Fin m` for $2n \le m$. -/
def posIdx (n m : ℕ) (h2n : 2 * n ≤ m) (i : Fin n) : Fin m := ⟨i.1, by omega⟩

/-- Negative-signature block index `i ↦ n + i` in `Fin m` for $2n \le m$. -/
def negIdx (n m : ℕ) (h2n : 2 * n ≤ m) (i : Fin n) : Fin m := ⟨n + i.1, by omega⟩
private theorem posIdx_inj (n m : ℕ) (h2n : 2 * n ≤ m) : Function.Injective (posIdx n m h2n) :=
  fun _ _ h ↦ Fin.ext (by simpa [posIdx] using congrArg Fin.val h)
private theorem negIdx_inj (n m : ℕ) (h2n : 2 * n ≤ m) : Function.Injective (negIdx n m h2n) := by
  intro i k h
  have hv : n + i.1 = n + k.1 := by simpa [negIdx] using congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Disjointness of `posIdx` and `negIdx` for all $i, k \in \mathrm{Fin}\, n$. -/
theorem posIdx_ne_negIdx (n m : ℕ) (h2n : 2 * n ≤ m) (i k : Fin n) :
    posIdx n m h2n i ≠ negIdx n m h2n k := fun h ↦ by
  have hv : i.1 = n + k.1 := by simpa [posIdx, negIdx] using congrArg Fin.val h
  omega

/-- Diagonal signature profile $(+1, \dots, +1, -1, \dots, -1, 0, \dots, 0)$ on `Fin m`. -/
def splitDiag (R : Type*) [CommRing R] (n m : ℕ) (j : Fin m) : R :=
  if j.1 < n then 1 else if j.1 < 2 * n then -1 else 0

/-- Split-signature diagonal matrix $\mathrm{diag}(I_n, -I_n, 0)$ on `Fin m`. -/
def splitForm (R : Type*) [CommRing R] (n m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.diagonal (splitDiag R n m)

/-- Diagonal entry evaluation of `splitForm`. -/
@[scoped simp]
theorem splitForm_diag (R : Type*) [CommRing R] (n m : ℕ) (j : Fin m) :
    splitForm R n m j j = splitDiag R n m j := Matrix.diagonal_apply_eq _ j

/-- Value of `splitDiag` on `posIdx n m h2n i`. -/
@[scoped simp]
theorem splitDiag_posIdx (R : Type*) [CommRing R] (n m : ℕ) (h2n : 2 * n ≤ m) (i : Fin n) :
    splitDiag R n m (posIdx n m h2n i) = 1 := by simp [splitDiag, posIdx, i.2]

/-- Value of `splitDiag` on `negIdx n m h2n i`. -/
@[scoped simp]
theorem splitDiag_negIdx (R : Type*) [CommRing R] (n m : ℕ) (h2n : 2 * n ≤ m) (i : Fin n) :
    splitDiag R n m (negIdx n m h2n i) = -1 := by
  have hnot : ¬ (n + i.1 < n) := by omega
  have hlt : n + i.1 < 2 * n := by omega
  simp [splitDiag, negIdx, hnot, hlt]

/-- Symmetric split-signature Gram moment $X J_{n, m} X^T$ of an $n \times m$ frame $X$. -/
def momentGram {R : Type*} [CommRing R] (n m : ℕ) (X : Matrix (Fin n) (Fin m) R) :
    Matrix (Fin n) (Fin n) R := X * splitForm R n m * X.transpose

/-- Hermitian split-signature Gram moment $X J_{n, m} X^*$ of an $n \times m$ frame $X$. -/
def hermitianMoment {R : Type*} [CommRing R] [StarRing R] (n m : ℕ)
    (X : Matrix (Fin n) (Fin m) R) : Matrix (Fin n) (Fin n) R :=
  X * splitForm R n m * X.conjTranspose
private theorem momentGram_entry {R : Type*} [CommRing R] (n m : ℕ)
    (X : Matrix (Fin n) (Fin m) R) (i k : Fin n) :
    momentGram n m X i k = ∑ j : Fin m, X i j * splitDiag R n m j * X k j := by
  rw [momentGram, splitForm, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
private theorem hermitianMoment_entry {R : Type*} [CommRing R] [StarRing R] (n m : ℕ)
    (X : Matrix (Fin n) (Fin m) R) (i k : Fin n) :
    hermitianMoment n m X i k = ∑ j : Fin m, X i j * splitDiag R n m j * star (X k j) := by
  rw [hermitianMoment, splitForm, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
private theorem two_col_sum {R : Type*} [CommRing R] {n m : ℕ} (h2n : 2 * n ≤ m)
    (i : Fin n) (u v : R) (f : Fin m → R) :
    (∑ j : Fin m, (if j = posIdx n m h2n i then u else if j = negIdx n m h2n i then v else 0) *
        f j) = u * f (posIdx n m h2n i) + v * f (negIdx n m h2n i) := by
  classical
  have hne := posIdx_ne_negIdx n m h2n i i
  rw [← Finset.sum_subset (Finset.subset_univ ({posIdx n m h2n i, negIdx n m h2n i} : Finset _))]
  · rw [Finset.sum_pair hne]
    simp [hne.symm]
  · intro j _ hj
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [hj.1, hj.2]
private theorem two_block_mul_diag {R : Type*} [CommRing R] {n m : ℕ} (h2n : 2 * n ≤ m)
    (u v : Fin n → R) (c₁ c₂ : R) :
    (Matrix.of fun i j ↦ if j = posIdx n m h2n i then u i else if j = negIdx n m h2n i then v i
      else 0) * (Matrix.of fun j i ↦ if j = posIdx n m h2n i then c₁
      else if j = negIdx n m h2n i then c₂ else 0) =
      Matrix.diagonal (fun i ↦ u i * c₁ + v i * c₂) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
  rw [two_col_sum h2n i (u i) (v i)]
  by_cases hik : i = k
  · subst hik
    simp [(posIdx_ne_negIdx n m h2n i i).symm]
  · have hp : posIdx n m h2n i ≠ posIdx n m h2n k := fun h ↦ hik (posIdx_inj n m h2n h)
    have hn : negIdx n m h2n i ≠ negIdx n m h2n k := fun h ↦ hik (negIdx_inj n m h2n h)
    simp [hik, hp, hn, posIdx_ne_negIdx n m h2n i k, (posIdx_ne_negIdx n m h2n k i).symm]
private theorem two_block_momentGram {R : Type*} [CommRing R] {n m : ℕ} (h2n : 2 * n ≤ m)
    (u v : Fin n → R) :
    momentGram n m (Matrix.of fun i j ↦ if j = posIdx n m h2n i then u i
      else if j = negIdx n m h2n i then v i else 0) =
      Matrix.diagonal (fun i ↦ u i ^ 2 - v i ^ 2) := by
  ext i k
  rw [momentGram_entry, Matrix.diagonal_apply]
  simp only [Matrix.of_apply, mul_assoc]
  rw [two_col_sum h2n i (u i) (v i)]
  simp only [splitDiag_posIdx, splitDiag_negIdx, one_mul, neg_one_mul]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, (posIdx_ne_negIdx n m h2n i i).symm]
    ring
  · have hp : posIdx n m h2n i ≠ posIdx n m h2n k := fun h ↦ hik (posIdx_inj n m h2n h)
    have hn : negIdx n m h2n i ≠ negIdx n m h2n k := fun h ↦ hik (negIdx_inj n m h2n h)
    simp [hik, hp, hn, posIdx_ne_negIdx n m h2n i k, (posIdx_ne_negIdx n m h2n k i).symm]

/-- Isotropic doubled $n \times m$ frame $[I_n \mid I_n \mid 0]$ in the stable range $2n \le m$. -/
def isoDoubleFrame (R : Type*) [CommRing R] (n m : ℕ) (h2n : 2 * n ≤ m) :
    Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j ↦ if j = posIdx n m h2n i then 1 else if j = negIdx n m h2n i then 1 else 0

/-- Left multiplication on `isoDoubleFrame R n m h2n` has trivial stabilizer. -/
theorem mul_isoDoubleFrame_eq_iff (R : Type*) [CommRing R] (n m : ℕ) (h2n : 2 * n ≤ m)
    (g : Matrix (Fin n) (Fin n) R) :
    g * isoDoubleFrame R n m h2n = isoDoubleFrame R n m h2n ↔ g = 1 := by
  refine ⟨eq_one_of_rightInv (Y := Matrix.of fun j i ↦
      if j = posIdx n m h2n i then 1 else if j = negIdx n m h2n i then 0 else 0) ?_,
    fun h ↦ by rw [h, Matrix.one_mul]⟩
  rw [isoDoubleFrame, two_block_mul_diag h2n (fun _ ↦ 1) (fun _ ↦ 1) 1 0]
  simp

/-- The doubled frame `isoDoubleFrame R n m h2n` is totally isotropic under `momentGram`. -/
theorem momentGram_isoDoubleFrame (R : Type*) [CommRing R] (n m : ℕ) (h2n : 2 * n ≤ m) :
    momentGram n m (isoDoubleFrame R n m h2n) = 0 := by
  rw [isoDoubleFrame, two_block_momentGram h2n (fun _ ↦ 1) (fun _ ↦ 1)]
  simp

section PolarizedMomentFrames
variable {K : Type*} [Field K] [CharZero K]
/-- Polarized $n \times m$ split-signature frame in characteristic zero for $2n \le m$. -/
def liMomentFrame (n m : ℕ) (h2n : 2 * n ≤ m) (b : Fin n → K) : Matrix (Fin n) (Fin m) K :=
  Matrix.of fun i j ↦ if j = posIdx n m h2n i then (b i + 1) / 2
    else if j = negIdx n m h2n i then (b i - 1) / 2 else 0

/-- Universal $b$-independent $m \times n$ right inverse $[I_n \mid -I_n \mid 0]^T$. -/
def liMomentRightInv (R : Type*) [CommRing R] (n m : ℕ) (h2n : 2 * n ≤ m) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun j i ↦ if j = posIdx n m h2n i then 1 else if j = negIdx n m h2n i then -1 else 0

/-- Polarization difference ($= 1$) and sum ($= b_i$) identities on row $i$ of `liMomentFrame`. -/
theorem liMomentFrame_sub_entry (n m : ℕ) (h2n : 2 * n ≤ m) (b : Fin n → K) (i : Fin n) :
    liMomentFrame n m h2n b i (posIdx n m h2n i) -
        liMomentFrame n m h2n b i (negIdx n m h2n i) = 1 ∧
      liMomentFrame n m h2n b i (posIdx n m h2n i) +
        liMomentFrame n m h2n b i (negIdx n m h2n i) = b i := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  simp only [liMomentFrame, Matrix.of_apply, ↓reduceIte, (posIdx_ne_negIdx n m h2n i i).symm]
  refine ⟨?_, ?_⟩
  · field_simp [h2]
    ring
  · field_simp [h2]
    ring
private theorem liMomentFrame_mul_rightInv (n m : ℕ) (h2n : 2 * n ≤ m) (b : Fin n → K) :
    liMomentFrame n m h2n b * liMomentRightInv K n m h2n = 1 := by
  rw [liMomentFrame, liMomentRightInv,
    two_block_mul_diag h2n (fun i ↦ (b i + 1) / 2) (fun i ↦ (b i - 1) / 2) 1 (-1)]
  have h1 : (fun i : Fin n ↦ (b i + 1) / 2 * 1 + (b i - 1) / 2 * (-1)) = fun _ ↦ 1 := by
    funext i
    field_simp [(two_ne_zero : (2 : K) ≠ 0)]
    ring
  rw [h1, Matrix.diagonal_one]

/-- Trivial left stabilizer of `liMomentFrame n m h2n b` for every $b$ in the stable range. -/
theorem mul_liMomentFrame_eq_iff (n m : ℕ) (h2n : 2 * n ≤ m) (b : Fin n → K)
    (g : Matrix (Fin n) (Fin n) K) :
    g * liMomentFrame n m h2n b = liMomentFrame n m h2n b ↔ g = 1 :=
  ⟨eq_one_of_rightInv (liMomentFrame_mul_rightInv n m h2n b), fun h ↦ by rw [h, Matrix.one_mul]⟩

/-- Split-signature Gram moment realization `momentGram n m (liMomentFrame ...) = diagonal b`. -/
theorem momentGram_liMomentFrame (n m : ℕ) (h2n : 2 * n ≤ m) (b : Fin n → K) :
    momentGram n m (liMomentFrame n m h2n b) = Matrix.diagonal b := by
  rw [liMomentFrame, two_block_momentGram h2n (fun i ↦ (b i + 1) / 2) (fun i ↦ (b i - 1) / 2)]
  congr 1
  funext i
  field_simp [(two_ne_zero : (2 : K) ≠ 0)]
  ring
end PolarizedMomentFrames
/-- Complex-embedded split-signature moment frame for real eigenvalues $b$. -/
noncomputable def liComplexFrame (n m : ℕ) (h2n : 2 * n ≤ m) (b : Fin n → ℝ) :
    Matrix (Fin n) (Fin m) ℂ := liMomentFrame n m h2n (Complex.ofReal ∘ b)

/-- `liComplexFrame` realizes real diagonal Hermitian moments with trivial left stabilizer. -/
theorem hermitianMoment_liComplexFrame (n m : ℕ) (h2n : 2 * n ≤ m) (b : Fin n → ℝ)
    (g : Matrix (Fin n) (Fin n) ℂ) :
    hermitianMoment n m (liComplexFrame n m h2n b) = Matrix.diagonal (Complex.ofReal ∘ b) ∧
      (g * liComplexFrame n m h2n b = liComplexFrame n m h2n b ↔ g = 1) := by
  refine ⟨?_, mul_liMomentFrame_eq_iff n m h2n (Complex.ofReal ∘ b) g⟩
  have hconj : (liComplexFrame n m h2n b).conjTranspose = (liComplexFrame n m h2n b).transpose := by
    ext j i
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, liComplexFrame, liMomentFrame,
      Matrix.of_apply, Function.comp_apply]
    split_ifs
    · simp [Complex.conj_ofReal]
    · simp [Complex.conj_ofReal]
    · simp
  rw [hermitianMoment, hconj]
  exact momentGram_liMomentFrame n m h2n (Complex.ofReal ∘ b)
end StiefelAndMomentFrames
section OscillatorPairingAndRadical
/-- Pure-data carrier for a reductive dual pair $(G, Q)$ on $H$ coupled to a $G$-module $V$. -/
structure DualPairTheta (G Q H V : Type*) [Group G] [Group Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- Action $\omega_G$ of the smaller group $G$ on the oscillator space $H$. -/
  oscG : G →* (H →ₗ[ℂ] H)
  /-- Commuting action $\omega_Q$ of the partner group $Q$ on the oscillator space $H$. -/
  oscQ : Q →* (H →ₗ[ℂ] H)
  /-- Representation $\pi$ of $G$ on the representation space $V$. -/
  repG : G →* (V →ₗ[ℂ] V)

/-- Predicate asserting that $\rho : G \to \mathrm{End}_{\mathbb{C}}(E)$ is unitary. -/
def IsUnitaryAct {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : G →* (E →ₗ[ℂ] E)) : Prop := ∀ (g : G) (x y : E), inner ℂ (ρ g x) (ρ g y) = inner ℂ x y
private theorem inner_unitary_inv_left {G E : Type*} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ρ : G →* (E →ₗ[ℂ] E)} (hρ : IsUnitaryAct ρ) (g : G) (x y : E) :
    inner ℂ (ρ g⁻¹ x) y = inner ℂ x (ρ g y) := by
  rw [← hρ g (ρ g⁻¹ x) y]
  change inner ℂ ((ρ g * ρ g⁻¹) x) (ρ g y) = inner ℂ x (ρ g y)
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

/-- Unitarity and mutual commutativity of a `DualPairTheta` configuration. -/
def IsUnitaryDualPair {G Q H V : Type*} [Group G] [Group Q] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : DualPairTheta G Q H V) : Prop :=
  IsUnitaryAct D.oscG ∧ IsUnitaryAct D.oscQ ∧ IsUnitaryAct D.repG ∧
    ∀ (g : G) (q : Q) (φ : H), D.oscG g (D.oscQ q φ) = D.oscQ q (D.oscG g φ)

/-- Jian-Shu Li's integrated matrix-coefficient pairing over $G$. -/
def liPairing {G H V : Type*} [Group G] [Fintype G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ωV : G →* (H →ₗ[ℂ] H)) (π : G →* (V →ₗ[ℂ] V)) (φ₁ φ₂ : H) (v₁ v₂ : V) : ℂ :=
  ∑ g : G, inner ℂ (ωV g φ₁) φ₂ * star (inner ℂ (π g v₁) v₂)

/-- Hermitian conjugation symmetry of `liPairing` for unitary representations. -/
theorem liPairing_conj_symm {G H V : Type*} [Group G] [Fintype G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ωV : G →* (H →ₗ[ℂ] H)} {π : G →* (V →ₗ[ℂ] V)}
    (hω : IsUnitaryAct ωV) (hπ : IsUnitaryAct π) (φ₁ φ₂ : H) (v₁ v₂ : V) :
    liPairing ωV π φ₂ φ₁ v₂ v₁ = star (liPairing ωV π φ₁ φ₂ v₁ v₂) := by
  rw [liPairing, liPairing, ← Equiv.sum_comp (Equiv.inv G), star_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [Equiv.inv_apply]
  rw [inner_unitary_inv_left hω g φ₂ φ₁, inner_unitary_inv_left hπ g v₂ v₁]
  have h1 := (inner_conj_symm (𝕜 := ℂ) φ₂ (ωV g φ₁)).symm
  have h2 := inner_conj_symm (𝕜 := ℂ) (π g v₁) v₂
  rw [starRingEnd_apply] at h1 h2
  rw [h1, h2, star_mul', star_star, mul_comm]

/-- Invariance of `liPairing` under the commuting unitary partner action `D.oscQ`. -/
theorem liPairing_oscQ_invariant {G Q H V : Type*} [Group G] [Fintype G] [Group Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {D : DualPairTheta G Q H V} (hD : IsUnitaryDualPair D) (q : Q) (φ₁ φ₂ : H) (v₁ v₂ : V) :
    liPairing D.oscG D.repG (D.oscQ q φ₁) (D.oscQ q φ₂) v₁ v₂ =
      liPairing D.oscG D.repG φ₁ φ₂ v₁ v₂ :=
  Finset.sum_congr rfl fun g _ ↦ by rw [hD.2.2.2 g q φ₁, hD.2.1 q (D.oscG g φ₁) φ₂]
private theorem card_complex_ne_zero (G : Type*) [Group G] [Fintype G] :
    (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero

section GroupAveraging
variable {G E : Type*} [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
/-- Normalized $G$-invariant averaging projector $P_\rho(z) = |G|^{-1} \sum_{g \in G} \rho(g) z$. -/
noncomputable def isotypicProj (ρ : G →* (E →ₗ[ℂ] E)) : E →ₗ[ℂ] E :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, ρ g

/-- Integrated sesquilinear form $\mathcal{B}_\rho(z, w) = \sum_{g \in G} \langle \rho(g) z, w
\rangle_{\mathbb{C}}$. -/
def liSesq (ρ : G →* (E →ₗ[ℂ] E)) (z w : E) : ℂ := ∑ g : G, inner ℂ (ρ g z) w

/-- Diagonal integrated form $\mathcal{Q}_\rho(z) = \mathcal{B}_\rho(z, z)$. -/
def liDiagForm (ρ : G →* (E →ₗ[ℂ] E)) (z : E) : ℂ := liSesq ρ z z

/-- Left $G$-invariance and idempotence of `isotypicProj`. -/
theorem isotypicProj_act_and_idem (ρ : G →* (E →ₗ[ℂ] E)) (h : G) (z : E) :
    ρ h (isotypicProj ρ z) = isotypicProj ρ z ∧
      isotypicProj ρ (isotypicProj ρ z) = isotypicProj ρ z := by
  have hact : ∀ k : G, ρ k (isotypicProj ρ z) = isotypicProj ρ z := fun k ↦ by
    simp only [isotypicProj, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    have hrew : (∑ g : G, ρ k (ρ g z)) = ∑ g : G, ρ (Equiv.mulLeft k g) z :=
      Finset.sum_congr rfl fun g _ ↦ by
        change ρ k (ρ g z) = ρ (k * g) z
        rw [map_mul]
        rfl
    rw [hrew]
    exact Equiv.sum_comp (Equiv.mulLeft k) (fun x ↦ ρ x z)
  refine ⟨hact h, ?_⟩
  change ((Fintype.card G : ℂ)⁻¹ • ∑ g : G, ρ g) (isotypicProj ρ z) = isotypicProj ρ z
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  rw [Finset.sum_congr rfl fun g _ ↦ hact g, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (card_complex_ne_zero G), one_smul]
private theorem inner_isotypicProj_self_adj {ρ : G →* (E →ₗ[ℂ] E)} (hρ : IsUnitaryAct ρ) (z w : E) :
    inner ℂ (isotypicProj ρ z) w = inner ℂ z (isotypicProj ρ w) := by
  have hstar : star ((Fintype.card G : ℂ)⁻¹) = (Fintype.card G : ℂ)⁻¹ := by simp
  simp only [isotypicProj, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left,
    inner_smul_right, inner_sum, sum_inner, starRingEnd_apply, hstar]
  exact congrArg ((Fintype.card G : ℂ)⁻¹ * ·) (by
    rw [← Equiv.sum_comp (Equiv.inv G)]
    exact Finset.sum_congr rfl fun g _ ↦ inner_unitary_inv_left hρ g z w)

/-- Exact factorization $\mathcal{B}_\rho(z, w) = |G| \cdot \langle P_\rho z, P_\rho w \rangle$. -/
theorem liSesq_eq_card_mul_inner_proj {ρ : G →* (E →ₗ[ℂ] E)} (hρ : IsUnitaryAct ρ) (z w : E) :
    liSesq ρ z w = (Fintype.card G : ℂ) * inner ℂ (isotypicProj ρ z) (isotypicProj ρ w) := by
  have hstar : star ((Fintype.card G : ℂ)⁻¹) = (Fintype.card G : ℂ)⁻¹ := by simp
  calc
    liSesq ρ z w = (Fintype.card G : ℂ) * inner ℂ (isotypicProj ρ z) w := by
      simp only [liSesq, isotypicProj, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left,
        sum_inner, starRingEnd_apply, hstar, ← mul_assoc,
        mul_inv_cancel₀ (card_complex_ne_zero G), one_mul]
    _ = (Fintype.card G : ℂ) * inner ℂ (isotypicProj ρ z) (isotypicProj ρ w) := by
      rw [← inner_isotypicProj_self_adj hρ (isotypicProj ρ z) w,
        (isotypicProj_act_and_idem ρ 1 z).2]
private theorem liDiagForm_eq_card_mul_norm_sq {ρ : G →* (E →ₗ[ℂ] E)} (hρ : IsUnitaryAct ρ)
    (z : E) :
    liDiagForm ρ z = (Fintype.card G : ℂ) * ((‖isotypicProj ρ z‖ : ℂ) ^ 2) := by
  rw [liDiagForm, liSesq_eq_card_mul_inner_proj hρ z z, inner_self_eq_norm_sq_to_K]
  rfl

/-- Nonnegativity of `(liDiagForm ρ z).re` and vanishing of `(liDiagForm ρ z).im`. -/
theorem liDiagForm_re_nonneg {ρ : G →* (E →ₗ[ℂ] E)} (hρ : IsUnitaryAct ρ) (z : E) :
    0 ≤ (liDiagForm ρ z).re ∧ (liDiagForm ρ z).im = 0 := by
  rw [liDiagForm_eq_card_mul_norm_sq hρ z]
  have hre : ((Fintype.card G : ℂ) * ((‖isotypicProj ρ z‖ : ℂ) ^ 2)).re =
      (Fintype.card G : ℝ) * ‖isotypicProj ρ z‖ ^ 2 := by norm_cast
  have him : ((Fintype.card G : ℂ) * ((‖isotypicProj ρ z‖ : ℂ) ^ 2)).im = 0 := by norm_cast
  exact ⟨hre ▸ by positivity, him⟩

/-- Cauchy--Schwarz inequality for the integrated sesquilinear form `liSesq`. -/
theorem norm_liSesq_sq_le {ρ : G →* (E →ₗ[ℂ] E)} (hρ : IsUnitaryAct ρ) (z w : E) :
    ‖liSesq ρ z w‖ ^ 2 ≤ (liDiagForm ρ z).re * (liDiagForm ρ w).re := by
  rw [liSesq_eq_card_mul_inner_proj hρ z w, liDiagForm_eq_card_mul_norm_sq hρ z,
    liDiagForm_eq_card_mul_norm_sq hρ w]
  have hre1 : ((Fintype.card G : ℂ) * ((‖isotypicProj ρ z‖ : ℂ) ^ 2)).re =
      (Fintype.card G : ℝ) * ‖isotypicProj ρ z‖ ^ 2 := by norm_cast
  have hre2 : ((Fintype.card G : ℂ) * ((‖isotypicProj ρ w‖ : ℂ) ^ 2)).re =
      (Fintype.card G : ℝ) * ‖isotypicProj ρ w‖ ^ 2 := by norm_cast
  rw [hre1, hre2, norm_mul, Complex.norm_natCast]
  have hcs := mul_le_mul_of_nonneg_left
    (norm_inner_le_norm (𝕜 := ℂ) (isotypicProj ρ z) (isotypicProj ρ w))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card G))
  have hnn : 0 ≤ (Fintype.card G : ℝ) * ‖inner ℂ (isotypicProj ρ z) (isotypicProj ρ w)‖ := by
    positivity
  nlinarith [sq_nonneg ((Fintype.card G : ℝ) * (‖isotypicProj ρ z‖ * ‖isotypicProj ρ w‖) -
    (Fintype.card G : ℝ) * ‖inner ℂ (isotypicProj ρ z) (isotypicProj ρ w)‖)]

/-- Radical submodule $\ker(P_\rho) \subseteq E$ of `liSesq`. -/
noncomputable def liRadical (ρ : G →* (E →ₗ[ℂ] E)) : Submodule ℂ E := LinearMap.ker (isotypicProj ρ)

/-- Diagonal and left-kernel characterizations of `liRadical`. -/
theorem mem_liRadical_iff {ρ : G →* (E →ₗ[ℂ] E)} (hρ : IsUnitaryAct ρ) (z : E) :
    (z ∈ liRadical ρ ↔ liDiagForm ρ z = 0) ∧ (z ∈ liRadical ρ ↔ ∀ w : E, liSesq ρ z w = 0) := by
  have hd : z ∈ liRadical ρ ↔ liDiagForm ρ z = 0 := by
    rw [liRadical, LinearMap.mem_ker, liDiagForm_eq_card_mul_norm_sq hρ z, mul_eq_zero]
    simp [card_complex_ne_zero G]
  refine ⟨hd, fun hz w ↦ ?_, fun hall ↦ hd.mpr (hall z)⟩
  rw [liRadical, LinearMap.mem_ker] at hz
  rw [liSesq_eq_card_mul_inner_proj hρ z w, hz, inner_zero_left, mul_zero]

/-- Any $\mathbb{C}$-linear operator $T$ commuting with $\rho(g)$ stabilizes `liRadical ρ`. -/
theorem map_mem_liRadical_of_commute (ρ : G →* (E →ₗ[ℂ] E)) {T : E →ₗ[ℂ] E}
    (hcomm : ∀ (g : G) (x : E), ρ g (T x) = T (ρ g x)) {z : E} (hz : z ∈ liRadical ρ) :
    T z ∈ liRadical ρ := by
  rw [liRadical, LinearMap.mem_ker] at hz ⊢
  have hT : isotypicProj ρ (T z) = T (isotypicProj ρ z) := by
    simp only [isotypicProj, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    exact congrArg ((Fintype.card G : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun g _ ↦ hcomm g z)
  rw [hT, hz, map_zero]
end GroupAveraging
section TensorOscillator
variable {G Q H ι : Type*} [Group G] [Group Q] [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pure tensor vector $\varphi \otimes \overline{v} \in \ell^2(\iota, H)$. -/
def pureTensorVec (φ : H) (v : EuclideanSpace ℂ ι) : PiLp 2 (fun _ : ι ↦ H) :=
  WithLp.toLp 2 (fun i ↦ star (v i) • φ)

/-- Inner product of two pure tensor vectors in `PiLp 2 (fun _ : ι ↦ H)`. -/
theorem inner_pureTensorVec (φ₁ φ₂ : H) (v₁ v₂ : EuclideanSpace ℂ ι) :
    inner ℂ (pureTensorVec φ₁ v₁) (pureTensorVec φ₂ v₂) =
      inner ℂ φ₁ φ₂ * star (inner ℂ v₁ v₂) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [pureTensorVec, inner_smul_left, inner_smul_right, starRingEnd_apply, star_star]
  rw [RCLike.inner_apply, starRingEnd_apply, star_mul', star_star]
  ring

section DecidableTensor
variable [DecidableEq ι]
private theorem euclidean_basis_expand (v : EuclideanSpace ℂ ι) :
    v = ∑ k : ι, (v k) • EuclideanSpace.single k (1 : ℂ) := PiLp.ext fun r ↦ by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · exact fun k _ hkr ↦ by simp [hkr.symm]
    · exact fun hr ↦ False.elim (hr (Finset.mem_univ _))
private theorem lin_coord_expand (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
    (v : EuclideanSpace ℂ ι) (i : ι) :
    L v i = ∑ j : ι, v j * L (EuclideanSpace.single j 1) i := by
  conv_lhs => rw [euclidean_basis_expand v]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]

/-- Diagonal $G$-action on `PiLp 2 (fun _ : ι ↦ H)` associated to `DualPairTheta`. -/
noncomputable def diagOscAct (D : DualPairTheta G Q H (EuclideanSpace ℂ ι)) :
    G →* (PiLp 2 (fun _ : ι ↦ H) →ₗ[ℂ] PiLp 2 (fun _ : ι ↦ H)) where
  toFun g :=
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦
        ∑ j : ι, star (D.repG g (EuclideanSpace.single j 1) i) • D.oscG g (z j)
      map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ by simp [map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c _ ↦ PiLp.ext fun _ ↦ by simp [map_smul, smul_comm c, Finset.smul_sum] }
  map_one' := LinearMap.ext fun z ↦ PiLp.ext fun i ↦ by
    change (∑ j : ι, star ((D.repG 1 (EuclideanSpace.single j 1)) i) • D.oscG 1 (z j)) = z i
    simp only [map_one]
    change (∑ j : ι, star ((EuclideanSpace.single j (1 : ℂ)) i) • z j) = z i
    rw [Finset.sum_eq_single i]
    · simp [EuclideanSpace.single]
    · exact fun j _ hji ↦ by simp [EuclideanSpace.single, hji.symm]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ _))
  map_mul' g₁ g₂ := LinearMap.ext fun z ↦ PiLp.ext fun i ↦ by
    change (∑ k : ι, star (D.repG (g₁ * g₂) (EuclideanSpace.single k 1) i) •
        D.oscG (g₁ * g₂) (z k)) =
      ∑ j : ι, star (D.repG g₁ (EuclideanSpace.single j 1) i) •
        D.oscG g₁ (∑ k : ι, star (D.repG g₂ (EuclideanSpace.single k 1) j) • D.oscG g₂ (z k))
    trans ∑ j : ι, ∑ k : ι, star (D.repG g₁ (EuclideanSpace.single j 1) i) •
      (star (D.repG g₂ (EuclideanSpace.single k 1) j) • D.oscG g₁ (D.oscG g₂ (z k)))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hm : D.repG (g₁ * g₂) (EuclideanSpace.single k 1) i =
          ∑ j : ι, D.repG g₂ (EuclideanSpace.single k 1) j *
            D.repG g₁ (EuclideanSpace.single j 1) i := by
        rw [map_mul]
        exact lin_coord_expand (D.repG g₁) (D.repG g₂ (EuclideanSpace.single k 1)) i
      rw [hm, map_mul, star_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul', mul_comm, mul_smul]
      rfl
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]

/-- Coordinatewise evaluation of `diagOscAct`. -/
@[scoped simp]
theorem diagOscAct_apply (D : DualPairTheta G Q H (EuclideanSpace ℂ ι)) (g : G)
    (z : PiLp 2 (fun _ : ι ↦ H)) (i : ι) :
    diagOscAct D g z i =
      ∑ j : ι, star (D.repG g (EuclideanSpace.single j 1) i) • D.oscG g (z j) := rfl

/-- Action of `diagOscAct` on pure tensor vectors. -/
theorem diagOscAct_pureTensorVec (D : DualPairTheta G Q H (EuclideanSpace ℂ ι))
    (g : G) (φ : H) (v : EuclideanSpace ℂ ι) :
    diagOscAct D g (pureTensorVec φ v) = pureTensorVec (D.oscG g φ) (D.repG g v) :=
  PiLp.ext fun i ↦ by
    rw [diagOscAct_apply]
    simp only [pureTensorVec, lin_coord_expand (D.repG g) v i, star_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_smul, star_mul', mul_comm]

/-- Unitarity of `diagOscAct D` when `D` satisfies `IsUnitaryDualPair`. -/
theorem isUnitaryAct_diagOscAct {D : DualPairTheta G Q H (EuclideanSpace ℂ ι)}
    (hD : IsUnitaryDualPair D) : IsUnitaryAct (diagOscAct D) := by
  intro g z w
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have horth : ∀ j k : ι, (∑ i : ι, star (D.repG g (EuclideanSpace.single j 1) i) *
      D.repG g (EuclideanSpace.single k 1) i) = if j = k then 1 else 0 := fun j k ↦ by
    have hip : inner ℂ (D.repG g (EuclideanSpace.single j 1))
        (D.repG g (EuclideanSpace.single k 1)) =
        ∑ i : ι, star (D.repG g (EuclideanSpace.single j 1) i) *
          D.repG g (EuclideanSpace.single k 1) i := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, starRingEnd_apply, mul_comm]
    rw [← hip, hD.2.2.1 g, EuclideanSpace.inner_single_left, starRingEnd_apply]
    simp [EuclideanSpace.single]
  trans ∑ j : ι, ∑ k : ι, (∑ i : ι, star (D.repG g (EuclideanSpace.single k 1) i) *
      D.repG g (EuclideanSpace.single j 1) i) * inner ℂ (z j) (w k)
  · trans ∑ i : ι, ∑ j : ι, ∑ k : ι, (D.repG g (EuclideanSpace.single j 1) i *
        star (D.repG g (EuclideanSpace.single k 1) i)) * inner ℂ (z j) (w k)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [diagOscAct_apply, diagOscAct_apply, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_star,
        hD.1 g (z j) (w k)]
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_mul]
      exact congrArg (· * inner ℂ (z j) (w k)) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · rw [horth j j]
      simp
    · intro k _ hkj
      rw [horth k j]
      simp [hkj]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ _))

/-- On pure tensor vectors, `liSesq (diagOscAct D)` recovers `liPairing D.oscG D.repG`. -/
theorem liSesq_pureTensor_eq_liPairing [Fintype G] (D : DualPairTheta G Q H (EuclideanSpace ℂ ι))
    (φ₁ φ₂ : H) (v₁ v₂ : EuclideanSpace ℂ ι) :
    liSesq (diagOscAct D) (pureTensorVec φ₁ v₁) (pureTensorVec φ₂ v₂) =
      liPairing D.oscG D.repG φ₁ φ₂ v₁ v₂ :=
  Finset.sum_congr rfl fun g _ ↦ by rw [diagOscAct_pureTensorVec, inner_pureTensorVec]
end DecidableTensor
/-- Diagonal Bochner nonnegativity and real-valuedness of `liPairing`. -/
theorem liPairing_diag_re_nonneg [Fintype G]
    {D : DualPairTheta G Q H (EuclideanSpace ℂ ι)} (hD : IsUnitaryDualPair D)
    (φ : H) (v : EuclideanSpace ℂ ι) :
    0 ≤ (liPairing D.oscG D.repG φ φ v v).re ∧
      (liPairing D.oscG D.repG φ φ v v).im = 0 := by
  classical
  rw [← liSesq_pureTensor_eq_liPairing D φ φ v v]
  exact liDiagForm_re_nonneg (isUnitaryAct_diagOscAct hD) (pureTensorVec φ v)
end TensorOscillator
end OscillatorPairingAndRadical
section FreeOrbitNonvanishingAndQuotient
/-- Orthogonal-orbit test-vector predicate on $H$. -/
def IsOrthogOrbitVec {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ωV : G →* (H →ₗ[ℂ] H)) (φ₀ : H) : Prop := φ₀ ≠ 0 ∧ ∀ g : G, g ≠ 1 → inner ℂ (ωV g φ₀) φ₀ = 0

/-- Exact norm-product evaluation and strict positivity of `liPairing` for `IsOrthogOrbitVec`. -/
theorem liPairing_orthogOrbit {G H V : Type*} [Group G] [Fintype G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ωV : G →* (H →ₗ[ℂ] H)} (π : G →* (V →ₗ[ℂ] V)) {φ₀ : H}
    (hφ : IsOrthogOrbitVec ωV φ₀) {v : V} (hv : v ≠ 0) :
    liPairing ωV π φ₀ φ₀ v v = ((‖φ₀‖ : ℂ) ^ 2) * ((‖v‖ : ℂ) ^ 2) ∧
      0 < (liPairing ωV π φ₀ φ₀ v v).re ∧ liPairing ωV π φ₀ φ₀ v v ≠ 0 := by
  classical
  have heq : liPairing ωV π φ₀ φ₀ v v = ((‖φ₀‖ : ℂ) ^ 2) * ((‖v‖ : ℂ) ^ 2) := by
    unfold liPairing
    rw [Finset.sum_eq_single (1 : G)]
    · simp [inner_self_eq_norm_sq_to_K]
    · exact fun g _ hg1 ↦ by rw [hφ.2 g hg1, zero_mul]
    · exact fun h1 ↦ False.elim (h1 (Finset.mem_univ _))
  have hpos : 0 < (liPairing ωV π φ₀ φ₀ v v).re := by
    rw [heq]
    have hre : (((‖φ₀‖ : ℂ) ^ 2) * ((‖v‖ : ℂ) ^ 2)).re = ‖φ₀‖ ^ 2 * ‖v‖ ^ 2 := by norm_cast
    rw [hre]
    have h1 : 0 < ‖φ₀‖ := norm_pos_iff.mpr hφ.1
    have h2 : 0 < ‖v‖ := norm_pos_iff.mpr hv
    positivity
  exact ⟨heq, hpos, fun hzero ↦ lt_irrefl (0 : ℝ) (by rwa [hzero, Complex.zero_re] at hpos)⟩

/-- Unitary Schrödinger permutation representation of $G$ on `EuclideanSpace ℂ X`. -/
def schrodAct {G X : Type*} [Group G] (α : G →* Equiv.Perm X) :
    G →* (EuclideanSpace ℂ X →ₗ[ℂ] EuclideanSpace ℂ X) where
  toFun g :=
    { toFun := fun φ ↦ WithLp.toLp 2 (fun x ↦ φ ((α g)⁻¹ x))
      map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl }
  map_one' := LinearMap.ext fun φ ↦ PiLp.ext fun x ↦ by
    change φ ((α 1)⁻¹ x) = φ x
    rw [map_one, inv_one, Equiv.Perm.one_apply]
  map_mul' g₁ g₂ := LinearMap.ext fun φ ↦ PiLp.ext fun x ↦ by
    change φ ((α (g₁ * g₂))⁻¹ x) = φ ((α g₂)⁻¹ ((α g₁)⁻¹ x))
    rw [map_mul, mul_inv_rev]
    rfl

/-- Pointwise evaluation of `schrodAct`. -/
@[scoped simp]
theorem schrodAct_apply {G X : Type*} [Group G] (α : G →* Equiv.Perm X)
    (g : G) (φ : EuclideanSpace ℂ X) (x : X) : schrodAct α g φ x = φ ((α g)⁻¹ x) := rfl

/-- Evaluation of `schrodAct` on standard basis delta vectors. -/
@[scoped simp]
theorem schrodAct_single {G X : Type*} [Group G] [DecidableEq X]
    (α : G →* Equiv.Perm X) (g : G) (x₀ : X) (c : ℂ) :
    schrodAct α g (EuclideanSpace.single x₀ c) = EuclideanSpace.single (α g x₀) c :=
  PiLp.ext fun x ↦ by
    rw [schrodAct_apply]
    simp only [EuclideanSpace.single, PiLp.single_apply, Equiv.Perm.inv_def]
    by_cases hx : x = α g x₀
    · subst hx
      simp [(α g).symm_apply_apply x₀]
    · have hne : (α g).symm x ≠ x₀ := fun heq ↦ hx (by rw [← heq, (α g).apply_symm_apply])
      simp [hx, hne]

/-- `schrodAct α` is a unitary representation on `EuclideanSpace ℂ X`. -/
theorem isUnitaryAct_schrodAct {G X : Type*} [Group G] [Fintype X] (α : G →* Equiv.Perm X) :
    IsUnitaryAct (schrodAct α) := fun g φ₁ φ₂ ↦ by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Equiv.sum_comp ((α g)⁻¹) (fun y ↦ inner ℂ (φ₁ y) (φ₂ y))

/-- Dual-pair oscillator configuration on `EuclideanSpace ℂ X` from commuting permutations. -/
noncomputable def schrodDualPair {G Q X V : Type*} [Group G] [Group Q] [Fintype X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (α : G →* Equiv.Perm X) (β : Q →* Equiv.Perm X) (π : G →* (V →ₗ[ℂ] V)) :
    DualPairTheta G Q (EuclideanSpace ℂ X) V where
  oscG := schrodAct α
  oscQ := schrodAct β
  repG := π

/-- Unitarity of `schrodDualPair α β π` when $\pi$ is unitary and $\alpha, \beta$ commute. -/
theorem isUnitaryDualPair_schrodDualPair {G Q X V : Type*} [Group G] [Group Q] [Fintype X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (α : G →* Equiv.Perm X) (β : Q →* Equiv.Perm X) {π : G →* (V →ₗ[ℂ] V)}
    (hπ : IsUnitaryAct π) (hcomm : ∀ (g : G) (q : Q) (x : X), α g (β q x) = β q (α g x)) :
    IsUnitaryDualPair (schrodDualPair α β π) := by
  refine ⟨isUnitaryAct_schrodAct α, isUnitaryAct_schrodAct β, hπ, fun g q φ ↦ PiLp.ext fun x ↦ ?_⟩
  change schrodAct α g (schrodAct β q φ) x = schrodAct β q (schrodAct α g φ) x
  simp only [schrodAct_apply, ← map_inv, hcomm g⁻¹ q⁻¹ x]

/-- Free-orbit point predicate: $\alpha(g)(x_0) = x_0 \implies g = 1$. -/
def IsFreeOrbitPt {G X : Type*} [Group G] (α : G →* Equiv.Perm X) (x₀ : X) : Prop :=
  ∀ g : G, α g x₀ = x₀ → g = 1

/-- At any free-orbit point $x_0 \in X$, `EuclideanSpace.single x₀ 1` has orthogonal orbit. -/
theorem isOrthogOrbitVec_single_of_free {G X : Type*} [Group G] [Fintype X] [DecidableEq X]
    {α : G →* Equiv.Perm X} {x₀ : X} (hfree : IsFreeOrbitPt α x₀) :
    IsOrthogOrbitVec (schrodAct α) (EuclideanSpace.single x₀ 1) := by
  refine ⟨fun hzero ↦ ?_, fun g hg1 ↦ ?_⟩
  · have h1 := congrFun (congrArg WithLp.ofLp hzero) x₀
    simp [EuclideanSpace.single] at h1
  · rw [schrodAct_single, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    have hne : x₀ ≠ α g x₀ := fun heq ↦ hg1 (hfree g heq.symm)
    simp [EuclideanSpace.single, hne]

/-- Jian-Shu Li's free-orbit nonvanishing principle (Li 1989, Theorem A, Part 1). -/
theorem li_pairing_pos_of_free_orbit {G X V : Type*} [Group G] [Fintype G]
    [Fintype X] [DecidableEq X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {α : G →* Equiv.Perm X} {x₀ : X} (hfree : IsFreeOrbitPt α x₀)
    (π : G →* (V →ₗ[ℂ] V)) {v : V} (hv : v ≠ 0) :
    liPairing (schrodAct α) π (EuclideanSpace.single x₀ 1)
        (EuclideanSpace.single x₀ 1) v v = ((‖v‖ : ℂ) ^ 2) ∧
      0 < (liPairing (schrodAct α) π (EuclideanSpace.single x₀ 1)
        (EuclideanSpace.single x₀ 1) v v).re := by
  have horth := liPairing_orthogOrbit π (isOrthogOrbitVec_single_of_free hfree) hv
  refine ⟨?_, horth.2.1⟩
  have hip : inner ℂ (EuclideanSpace.single x₀ (1 : ℂ) : EuclideanSpace ℂ X)
      (EuclideanSpace.single x₀ 1) = 1 := by simp [EuclideanSpace.single]
  rw [inner_self_eq_norm_sq_to_K] at hip
  have hnormC : ((‖(EuclideanSpace.single x₀ (1 : ℂ) : EuclideanSpace ℂ X)‖ : ℂ) ^ 2) = 1 := hip
  rw [horth.1, hnormC, one_mul]

/-- Left multiplication permutation action of $\mathrm{GL}_n(R)$ on $n \times m$ frames. -/
def glLeftPerm (R : Type*) [CommRing R] (n m : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) R →* Equiv.Perm (Matrix (Fin n) (Fin m) R) where
  toFun g :=
    { toFun := fun M ↦ (g : Matrix (Fin n) (Fin n) R) * M
      invFun := fun M ↦
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) * M
      left_inv := fun M ↦ by simp [← Matrix.mul_assoc]
      right_inv := fun M ↦ by simp [← Matrix.mul_assoc] }
  map_one' := Equiv.ext fun M ↦ Matrix.one_mul M
  map_mul' _ _ := Equiv.ext fun M ↦ Matrix.mul_assoc _ _ M

/-- Free-orbit property of `stiefelEmbed` under `glLeftPerm`. -/
theorem isFreeOrbitPt_stiefelEmbed (R : Type*) [CommRing R] (n m : ℕ) (hnm : n ≤ m) :
    IsFreeOrbitPt (glLeftPerm R n m) (stiefelEmbed R n m hnm) :=
  fun g hg ↦ Units.ext ((mul_stiefelEmbed_eq_iff R n m hnm g).mp hg)

/-- Free-orbit property of `isoDoubleFrame` and `liMomentFrame` in the stable range $2n \le m$. -/
theorem isFreeOrbitPt_liMomentFrame {K : Type*} [Field K] [CharZero K] (n m : ℕ)
    (h2n : 2 * n ≤ m) (b : Fin n → K) :
    IsFreeOrbitPt (glLeftPerm K n m) (isoDoubleFrame K n m h2n) ∧
      IsFreeOrbitPt (glLeftPerm K n m) (liMomentFrame n m h2n b) :=
  ⟨fun g hg ↦ Units.ext ((mul_isoDoubleFrame_eq_iff K n m h2n g).mp hg),
    fun g hg ↦ Units.ext ((mul_liMomentFrame_eq_iff n m h2n b g).mp hg)⟩

section ThetaQuotient
variable {G Q E : Type*} [Group G] [Fintype G] [Group Q]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Canonical injective $\mathbb{C}$-linear embedding of $E / \mathrm{liRadical}(\rho)$ into $E$. -/
noncomputable def thetaEmbed (ρ : G →* (E →ₗ[ℂ] E)) : (E ⧸ liRadical ρ) →ₗ[ℂ] E :=
  (liRadical ρ).liftQ (isotypicProj ρ) le_rfl

/-- Evaluation of `thetaEmbed` on quotient cosets. -/
@[scoped simp]
theorem thetaEmbed_mk (ρ : G →* (E →ₗ[ℂ] E)) (z : E) :
    thetaEmbed ρ (Submodule.Quotient.mk z) = isotypicProj ρ z := rfl

/-- Injectivity of `thetaEmbed ρ` on $E / \mathrm{liRadical}(\rho)$. -/
theorem thetaEmbed_injective (ρ : G →* (E →ₗ[ℂ] E)) : Function.Injective (thetaEmbed ρ) := by
  intro u v huv
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rwa [Submodule.Quotient.eq, liRadical, LinearMap.mem_ker, map_sub, sub_eq_zero]

/-- Descended representation of $Q$ on the Howe--Li quotient $E / \mathrm{liRadical}(\rho)$. -/
noncomputable def thetaAct (ρ : G →* (E →ₗ[ℂ] E)) (qAct : Q →* (E →ₗ[ℂ] E))
    (hcomm : ∀ (g : G) (q : Q) (x : E), ρ g (qAct q x) = qAct q (ρ g x)) :
    Q →* ((E ⧸ liRadical ρ) →ₗ[ℂ] (E ⧸ liRadical ρ)) where
  toFun q := (liRadical ρ).mapQ (liRadical ρ) (qAct q)
    (fun _ hz ↦ map_mem_liRadical_of_commute ρ (fun g x ↦ hcomm g q x) hz)
  map_one' := by
    ext z
    change Submodule.Quotient.mk (qAct 1 z) = _
    rw [map_one]
    rfl
  map_mul' q₁ q₂ := by
    ext z
    change Submodule.Quotient.mk (qAct (q₁ * q₂) z) = _
    rw [map_mul]
    rfl

/-- Action of `thetaAct` on quotient cosets. -/
@[scoped simp]
theorem thetaAct_mk (ρ : G →* (E →ₗ[ℂ] E)) (qAct : Q →* (E →ₗ[ℂ] E))
    (hcomm : ∀ (g : G) (q : Q) (x : E), ρ g (qAct q x) = qAct q (ρ g x)) (q : Q) (z : E) :
    thetaAct ρ qAct hcomm q (Submodule.Quotient.mk z) = Submodule.Quotient.mk (qAct q z) := rfl

/-- Descended Hermitian inner product on $E / \mathrm{liRadical}(\rho)$. -/
noncomputable def thetaInner (ρ : G →* (E →ₗ[ℂ] E)) (u v : E ⧸ liRadical ρ) : ℂ :=
  (Fintype.card G : ℂ) * inner ℂ (thetaEmbed ρ u) (thetaEmbed ρ v)

/-- Squared norm on $E / \mathrm{liRadical}(\rho)$ induced by `thetaInner`. -/
noncomputable def thetaNormSq (ρ : G →* (E →ₗ[ℂ] E)) (u : E ⧸ liRadical ρ) : ℝ :=
  (thetaInner ρ u u).re

/-- On quotient representatives, `thetaInner` agrees identically with `liSesq`. -/
theorem thetaInner_mk {ρ : G →* (E →ₗ[ℂ] E)} (hρ : IsUnitaryAct ρ) (z w : E) :
    thetaInner ρ (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) = liSesq ρ z w := by
  rw [thetaInner, thetaEmbed_mk, thetaEmbed_mk, ← liSesq_eq_card_mul_inner_proj hρ z w]

/-- Strict positive-definiteness of `thetaInner` and `thetaNormSq` on the Howe--Li quotient. -/
theorem thetaInner_pos_def (ρ : G →* (E →ₗ[ℂ] E)) (u : E ⧸ liRadical ρ) :
    (thetaInner ρ u u = 0 ↔ u = 0) ∧ (0 < thetaNormSq ρ u ↔ u ≠ 0) := by
  refine ⟨?_, ?_⟩
  · rw [thetaInner, mul_eq_zero, inner_self_eq_zero]
    simp only [card_complex_ne_zero G, false_or]
    exact ⟨fun h ↦ thetaEmbed_injective ρ (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩
  · have hre : thetaNormSq ρ u = (Fintype.card G : ℝ) * ‖thetaEmbed ρ u‖ ^ 2 := by
      rw [thetaNormSq, thetaInner, inner_self_eq_norm_sq_to_K]
      change ((Fintype.card G : ℂ) * ((‖thetaEmbed ρ u‖ : ℂ) ^ 2)).re = _
      norm_cast
    rw [hre]
    refine ⟨fun hpos hu ↦ ?_, fun hne ↦ ?_⟩
    · rw [hu, map_zero, norm_zero] at hpos
      norm_num at hpos
    · have hcard : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hu0 : 0 < ‖thetaEmbed ρ u‖ :=
        norm_pos_iff.mpr fun h0 ↦ hne (thetaEmbed_injective ρ (by rw [h0, map_zero]))
      positivity

/-- Unitarity of `thetaAct` with respect to `thetaInner` and `thetaNormSq`. -/
theorem thetaInner_thetaAct (ρ : G →* (E →ₗ[ℂ] E)) {qAct : Q →* (E →ₗ[ℂ] E)}
    (hq : IsUnitaryAct qAct)
    (hcomm : ∀ (g : G) (q : Q) (x : E), ρ g (qAct q x) = qAct q (ρ g x))
    (q : Q) (u v : E ⧸ liRadical ρ) :
    thetaInner ρ (thetaAct ρ qAct hcomm q u) (thetaAct ρ qAct hcomm q v) = thetaInner ρ u v ∧
      thetaNormSq ρ (thetaAct ρ qAct hcomm q u) = thetaNormSq ρ u := by
  have hcp : ∀ w : E ⧸ liRadical ρ,
      thetaEmbed ρ (thetaAct ρ qAct hcomm q w) = qAct q (thetaEmbed ρ w) := fun w ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    simp only [thetaAct_mk, thetaEmbed_mk, isotypicProj, LinearMap.smul_apply,
      LinearMap.sum_apply, map_smul, map_sum]
    exact congrArg ((Fintype.card G : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun g _ ↦ hcomm g q z)
  have hinner : ∀ a b : E ⧸ liRadical ρ,
      thetaInner ρ (thetaAct ρ qAct hcomm q a) (thetaAct ρ qAct hcomm q b) =
        thetaInner ρ a b := fun a b ↦ by rw [thetaInner, hcp a, hcp b, hq q, ← thetaInner]
  exact ⟨hinner u v, congrArg Complex.re (hinner u u)⟩
end ThetaQuotient
/-- Nontriviality of the Howe--Li theta quotient along an orthogonal-orbit vector. -/
theorem nontrivial_quot_of_orthogOrbit {G Q H ι : Type*} [Group G] [Fintype G] [Group Q]
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : DualPairTheta G Q H (EuclideanSpace ℂ ι)} (hD : IsUnitaryDualPair D)
    {φ₀ : H} (hφ : IsOrthogOrbitVec D.oscG φ₀) {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    Nontrivial (PiLp 2 (fun _ : ι ↦ H) ⧸ liRadical (diagOscAct D)) := by
  refine ⟨Submodule.Quotient.mk (pureTensorVec φ₀ v), 0, fun heq ↦ ?_⟩
  have hdiag := (mem_liRadical_iff (isUnitaryAct_diagOscAct hD) _).1.mp
    ((Submodule.Quotient.mk_eq_zero _).mp heq)
  rw [liDiagForm, liSesq_pureTensor_eq_liPairing] at hdiag
  exact (liPairing_orthogOrbit D.repG hφ hv).2.2 hdiag
end FreeOrbitNonvanishingAndQuotient
section ThetaWaveAndInjectivity
variable {G Q H V V₁ V₂ : Type*} [Group G] [Fintype G] [Group Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]

/-- Schur matrix-coefficient orthogonality between representations $\pi_1$ and $\pi_2$. -/
def AreCoeffOrthog (π₁ : G →* (V₁ →ₗ[ℂ] V₁)) (π₂ : G →* (V₂ →ₗ[ℂ] V₂)) : Prop :=
  ∀ (v₁ w₁ : V₁) (v₂ w₂ : V₂), ∑ g : G, inner ℂ (π₁ g v₁) w₁ * star (inner ℂ (π₂ g v₂) w₂) = 0

/-- Matrix-coefficient theta wave-packet in $H$. -/
noncomputable def thetaWave (ωV : G →* (H →ₗ[ℂ] H)) (π : G →* (V →ₗ[ℂ] V))
    (φ : H) (v w : V) : H := (Fintype.card G : ℂ)⁻¹ • ∑ g : G, star (inner ℂ (π g v) w) • ωV g φ

private theorem inner_thetaWave_eq {ωV : G →* (H →ₗ[ℂ] H)} (hω : IsUnitaryAct ωV)
    (π₁ : G →* (V₁ →ₗ[ℂ] V₁)) (π₂ : G →* (V₂ →ₗ[ℂ] V₂))
    (φ₁ φ₂ : H) (v₁ w₁ : V₁) (v₂ w₂ : V₂) :
    inner ℂ (thetaWave ωV π₁ φ₁ v₁ w₁) (thetaWave ωV π₂ φ₂ v₂ w₂) =
      ((Fintype.card G : ℂ)⁻¹ ^ 2) * ∑ h : G, inner ℂ (ωV h φ₁) φ₂ *
        ∑ g : G, inner ℂ (π₁ g (π₁ h v₁)) w₁ * star (inner ℂ (π₂ g v₂) w₂) := by
  have hstar : star ((Fintype.card G : ℂ)⁻¹) = (Fintype.card G : ℂ)⁻¹ := by simp
  rw [thetaWave, thetaWave, inner_smul_left, inner_smul_right, starRingEnd_apply, hstar,
    ← mul_assoc, ← sq]
  congr 1
  trans ∑ g₂ : G, ∑ g₁ : G,
      inner ℂ (π₁ g₁ v₁) w₁ * (star (inner ℂ (π₂ g₂ v₂) w₂) * inner ℂ (ωV g₁ φ₁) (ωV g₂ φ₂))
  · rw [inner_sum]
    refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_star]
    ring
  · trans ∑ g₂ : G, ∑ h : G,
        inner ℂ (π₁ (g₂ * h) v₁) w₁ * (star (inner ℂ (π₂ g₂ v₂) w₂) * inner ℂ (ωV h φ₁) φ₂)
    · refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
      rw [← Equiv.sum_comp (Equiv.mulLeft g₂)]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hm : g₂⁻¹ * Equiv.mulLeft g₂ h = h := inv_mul_cancel_left g₂ h
      congr 2
      rw [← hω g₂⁻¹ (ωV (Equiv.mulLeft g₂ h) φ₁) (ωV g₂ φ₂)]
      change inner ℂ ((ωV g₂⁻¹ * ωV (Equiv.mulLeft g₂ h)) φ₁) ((ωV g₂⁻¹ * ωV g₂) φ₂) = _
      rw [← map_mul, ← map_mul, hm, inv_mul_cancel, map_one]
      rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
      rw [map_mul]
      change inner ℂ (π₁ g₂ (π₁ h v₁)) w₁ *
        (star (inner ℂ (π₂ g₂ v₂) w₂) * inner ℂ (ωV h φ₁) φ₂) = _
      ring

/-- Orthogonal matrix coefficients yield mutually orthogonal theta wave-packets in $H$. -/
theorem inner_thetaWave_zero_of_orthog {ωV : G →* (H →ₗ[ℂ] H)} (hω : IsUnitaryAct ωV)
    {π₁ : G →* (V₁ →ₗ[ℂ] V₁)} {π₂ : G →* (V₂ →ₗ[ℂ] V₂)} (horth : AreCoeffOrthog π₁ π₂)
    (φ₁ φ₂ : H) (v₁ w₁ : V₁) (v₂ w₂ : V₂) :
    inner ℂ (thetaWave ωV π₁ φ₁ v₁ w₁) (thetaWave ωV π₂ φ₂ v₂ w₂) = 0 := by
  rw [inner_thetaWave_eq hω π₁ π₂ φ₁ φ₂ v₁ w₁ v₂ w₂]
  have hsum : (∑ h : G, inner ℂ (ωV h φ₁) φ₂ *
      ∑ g : G, inner ℂ (π₁ g (π₁ h v₁)) w₁ * star (inner ℂ (π₂ g v₂) w₂)) = 0 :=
    Finset.sum_eq_zero fun h _ ↦ by rw [horth (π₁ h v₁) w₁ v₂ w₂, mul_zero]
  rw [hsum, mul_zero]

/-- Along an orthogonal-orbit vector $\varphi_0$, `thetaWave ωV π φ₀ v v ≠ 0` for $v \neq 0$. -/
theorem thetaWave_ne_zero_of_orthogOrbit {ωV : G →* (H →ₗ[ℂ] H)} (hω : IsUnitaryAct ωV)
    (π : G →* (V →ₗ[ℂ] V)) {φ₀ : H} (hφ : IsOrthogOrbitVec ωV φ₀) {v : V} (hv : v ≠ 0) :
    thetaWave ωV π φ₀ v v ≠ 0 := by
  classical
  intro hzero
  have hip : inner ℂ (thetaWave ωV π φ₀ v v) (thetaWave ωV π φ₀ v v) = 0 := by
    rw [hzero, inner_zero_left]
  rw [inner_thetaWave_eq hω π π φ₀ φ₀ v v v v] at hip
  have hcollapse : (∑ h : G, inner ℂ (ωV h φ₀) φ₀ *
        ∑ g : G, inner ℂ (π g (π h v)) v * star (inner ℂ (π g v) v)) =
      ((‖φ₀‖ : ℂ) ^ 2) * ∑ g : G, inner ℂ (π g v) v * star (inner ℂ (π g v) v) := by
    rw [Finset.sum_eq_single (1 : G)]
    · simp [inner_self_eq_norm_sq_to_K]
    · exact fun h _ hh1 ↦ by rw [hφ.2 h hh1, zero_mul]
    · exact fun h1 ↦ False.elim (h1 (Finset.mem_univ _))
  rw [hcollapse] at hip
  have hinv_ne := pow_ne_zero 2 (inv_ne_zero (card_complex_ne_zero G))
  have hφ_ne := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hφ.1))
  have hr := congrArg Complex.re
    ((mul_eq_zero.mp ((mul_eq_zero.mp hip).resolve_left hinv_ne)).resolve_left hφ_ne)
  rw [Complex.re_sum, Complex.zero_re] at hr
  have hre_zero : (∑ g : G, ‖inner ℂ (π g v) v‖ ^ 2) = 0 := hr ▸ Finset.sum_congr rfl fun g _ ↦ by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hle := Finset.single_le_sum (f := fun g : G ↦ ‖inner ℂ (π g v) v‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (1 : G))
  have hπ1 : π 1 v = v := by
    rw [map_one]
    rfl
  rw [hre_zero, hπ1, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at hle
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv4 : 0 < (‖v‖ ^ 2) ^ 2 := by positivity
  linarith

/-- Theta-isotypic submodule $\Theta(\pi) \subseteq H$ spanned by all `thetaWave ωV π φ v w`. -/
noncomputable def thetaSubspace (ωV : G →* (H →ₗ[ℂ] H)) (π : G →* (V →ₗ[ℂ] V)) : Submodule ℂ H :=
  Submodule.span ℂ { x : H | ∃ (φ : H) (v w : V), x = thetaWave ωV π φ v w }
private theorem thetaWave_mem_thetaSubspace (ωV : G →* (H →ₗ[ℂ] H)) (π : G →* (V →ₗ[ℂ] V))
    (φ : H) (v w : V) : thetaWave ωV π φ v w ∈ thetaSubspace ωV π :=
  Submodule.subset_span ⟨φ, v, w, rfl⟩

/-- Nonvanishing of `thetaSubspace ωV π` along an orthogonal-orbit vector when $v \neq 0$. -/
theorem thetaSubspace_ne_bot_of_orthog {ωV : G →* (H →ₗ[ℂ] H)} (hω : IsUnitaryAct ωV)
    (π : G →* (V →ₗ[ℂ] V)) {φ₀ : H} (hφ : IsOrthogOrbitVec ωV φ₀) {v : V} (hv : v ≠ 0) :
    thetaSubspace ωV π ≠ ⊥ := fun hbot ↦ by
  have hm := thetaWave_mem_thetaSubspace ωV π φ₀ v v
  rw [hbot, Submodule.mem_bot] at hm
  exact thetaWave_ne_zero_of_orthogOrbit hω π hφ hv hm

/-- Left $G$-invariance of `thetaSubspace ωV π` for any unitary representation $\pi$. -/
theorem oscG_mem_thetaSubspace (ωV : G →* (H →ₗ[ℂ] H)) {π : G →* (V →ₗ[ℂ] V)}
    (hπ : IsUnitaryAct π) (h : G) {x : H} (hx : x ∈ thetaSubspace ωV π) :
    ωV h x ∈ thetaSubspace ωV π := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨φ, v, w, rfl⟩
    have hshift : ωV h (thetaWave ωV π φ v w) = thetaWave ωV π φ v (π h w) := by
      simp only [thetaWave, map_smul, map_sum]
      congr 1
      have hrew : (∑ g : G, star (inner ℂ (π g v) w) • ωV h (ωV g φ)) =
          ∑ g : G, star (inner ℂ (π (Equiv.mulLeft h g) v) (π h w)) •
            ωV (Equiv.mulLeft h g) φ := Finset.sum_congr rfl fun g _ ↦ by
        change star (inner ℂ (π g v) w) • ωV h (ωV g φ) =
          star (inner ℂ (π (h * g) v) (π h w)) • ωV (h * g) φ
        rw [← hπ h (π g v) w, map_mul, map_mul]
        rfl
      rw [hrew]
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun x ↦ star (inner ℂ (π x v) (π h w)) • ωV x φ)
    rw [hshift]
    exact thetaWave_mem_thetaSubspace ωV π φ v (π h w)
  · exact (map_zero (ωV h)).symm ▸ Submodule.zero_mem _
  · exact fun a b _ _ ha hb ↦ (map_add (ωV h) a b).symm ▸ Submodule.add_mem _ ha hb
  · exact fun c a _ ha ↦ (map_smul (ωV h) c a).symm ▸ Submodule.smul_mem _ c ha

/-- $Q$-invariance of `thetaSubspace D.oscG D.repG` under `D.oscQ`. -/
theorem oscQ_mem_thetaSubspace {D : DualPairTheta G Q H V} (hD : IsUnitaryDualPair D)
    (q : Q) {x : H} (hx : x ∈ thetaSubspace D.oscG D.repG) :
    D.oscQ q x ∈ thetaSubspace D.oscG D.repG := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨φ, v, w, rfl⟩
    have hq : D.oscQ q (thetaWave D.oscG D.repG φ v w) =
        thetaWave D.oscG D.repG (D.oscQ q φ) v w := by
      simp only [thetaWave, map_smul, map_sum]
      exact congrArg ((Fintype.card G : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun g _ ↦
        congrArg (star (inner ℂ (D.repG g v) w) • ·) (hD.2.2.2 g q φ).symm)
    rw [hq]
    exact thetaWave_mem_thetaSubspace D.oscG D.repG (D.oscQ q φ) v w
  · exact (map_zero (D.oscQ q)).symm ▸ Submodule.zero_mem _
  · exact fun a b _ _ ha hb ↦ (map_add (D.oscQ q) a b).symm ▸ Submodule.add_mem _ ha hb
  · exact fun c a _ ha ↦ (map_smul (D.oscQ q) c a).symm ▸ Submodule.smul_mem _ c ha

/-- Mutual orthogonality of `thetaSubspace ωV π₁` and `thetaSubspace ωV π₂`. -/
theorem inner_eq_zero_of_thetaSubspace {ωV : G →* (H →ₗ[ℂ] H)} (hω : IsUnitaryAct ωV)
    {π₁ : G →* (V₁ →ₗ[ℂ] V₁)} {π₂ : G →* (V₂ →ₗ[ℂ] V₂)} (horth : AreCoeffOrthog π₁ π₂)
    {x y : H} (hx : x ∈ thetaSubspace ωV π₁) (hy : y ∈ thetaSubspace ωV π₂) :
    inner ℂ x y = 0 := by
  refine Submodule.span_induction ?_ (inner_zero_left _)
    (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hx
  rintro x₀ ⟨φ₁, v₁, w₁, rfl⟩
  refine Submodule.span_induction
    (fun _ ⟨φ₂, v₂, w₂, h⟩ ↦ h ▸ inner_thetaWave_zero_of_orthog hω horth φ₁ φ₂ v₁ w₁ v₂ w₂)
    (inner_zero_right _)
    (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hy

/-- Subspace-level injectivity of stable-range theta lifting on Schur-orthogonal families. -/
theorem thetaSubspace_injective {I : Type*} {U : I → Type*}
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℂ (U i)]
    {ωV : G →* (H →ₗ[ℂ] H)} (hω : IsUnitaryAct ωV) {φ₀ : H} (hφ : IsOrthogOrbitVec ωV φ₀)
    (π : ∀ i : I, G →* (U i →ₗ[ℂ] U i)) (hnz : ∀ i : I, ∃ v : U i, v ≠ 0)
    (horth : ∀ i j : I, i ≠ j → AreCoeffOrthog (π i) (π j)) :
    Function.Injective (fun i : I ↦ thetaSubspace ωV (π i)) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  obtain ⟨v, hv⟩ := hnz i
  have hm := thetaWave_mem_thetaSubspace ωV (π i) φ₀ v v
  exact thetaWave_ne_zero_of_orthogOrbit hω (π i) hφ hv
    (inner_self_eq_zero.mp (inner_eq_zero_of_thetaSubspace hω (horth i j hne) hm (hij ▸ hm)))

/-- Howe dual-pair bicommutant generation of $Q$-intertwiners by $\omega_V(G)$. -/
def IsHoweBicommutant (ωV : G →* (H →ₗ[ℂ] H)) (ωW : Q →* (H →ₗ[ℂ] H)) : Prop :=
  ∀ T : H →ₗ[ℂ] H, (∀ (q : Q) (x : H), T (ωW q x) = ωW q (T x)) →
    ∃ c : G → ℂ, T = ∑ g : G, c g • ωV g

/-- Under `IsHoweBicommutant ωV ωW`, every $Q$-intertwiner stabilizes `thetaSubspace ωV π`. -/
theorem intertwiner_maps_thetaSubspace {ωV : G →* (H →ₗ[ℂ] H)} {ωW : Q →* (H →ₗ[ℂ] H)}
    (hhowe : IsHoweBicommutant ωV ωW) {π : G →* (V →ₗ[ℂ] V)} (hπ : IsUnitaryAct π)
    {T : H →ₗ[ℂ] H} (hT : ∀ (q : Q) (x : H), T (ωW q x) = ωW q (T x))
    {x : H} (hx : x ∈ thetaSubspace ωV π) : T x ∈ thetaSubspace ωV π := by
  obtain ⟨c, rfl⟩ := hhowe T hT
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun g _ ↦
    Submodule.smul_mem _ (c g) (oscG_mem_thetaSubspace ωV hπ g hx)

/-- Injectivity of the stable-range unitary theta lift (Li 1989, Theorem A, Part 2; Howe 1989). -/
theorem thetaLiftIdx_injective {I : Type*} {U : I → Type*}
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℂ (U i)]
    {ωV : G →* (H →ₗ[ℂ] H)} {ωW : Q →* (H →ₗ[ℂ] H)}
    (hω : IsUnitaryAct ωV) (hhowe : IsHoweBicommutant ωV ωW)
    (π : ∀ i : I, G →* (U i →ₗ[ℂ] U i)) (hπ : ∀ i : I, IsUnitaryAct (π i))
    (horth : ∀ i j : I, i ≠ j → AreCoeffOrthog (π i) (π j))
    {i j : I} {T : H →ₗ[ℂ] H} (hT : ∀ (q : Q) (y : H), T (ωW q y) = ωW q (T y))
    {x : H} (hx : x ∈ thetaSubspace ωV (π i))
    (hTx_mem : T x ∈ thetaSubspace ωV (π j)) (hTx_ne : T x ≠ 0) : i = j := by
  by_contra hne
  exact hTx_ne (inner_self_eq_zero.mp (inner_eq_zero_of_thetaSubspace hω (horth i j hne)
    (intertwiner_maps_thetaSubspace hhowe (hπ i) hT hx) hTx_mem))
end ThetaWaveAndInjectivity
section GroundProducersAndSharpness
/-- One-dimensional representation of $G$ on $\mathbb{C}$ from $\chi : G \to \mathbb{C}^\times$. -/
def unitCharRep {G : Type*} [Group G] (χ : G →* ℂˣ) : G →* (ℂ →ₗ[ℂ] ℂ) where
  toFun g := LinearMap.mulLeft ℂ (χ g : ℂ)
  map_one' := LinearMap.ext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ by simp
private theorem sum_nontrivial_char_zero {G : Type*} [Group G] [Fintype G] {χ : G →* ℂˣ}
    (hχ : ∃ g : G, χ g ≠ 1) : (∑ g : G, (χ g : ℂ)) = 0 := by
  obtain ⟨g₀, hg₀⟩ := hχ
  have hmul : (χ g₀ : ℂ) * ∑ g : G, (χ g : ℂ) = ∑ g : G, (χ g : ℂ) := by
    rw [Finset.mul_sum]
    have hrew : (∑ g : G, (χ g₀ : ℂ) * (χ g : ℂ)) =
        ∑ g : G, (χ (Equiv.mulLeft g₀ g) : ℂ) := Finset.sum_congr rfl fun g _ ↦ by
      change (χ g₀ : ℂ) * (χ g : ℂ) = (χ (g₀ * g) : ℂ)
      rw [map_mul, Units.val_mul]
    rw [hrew]
    exact Equiv.sum_comp (Equiv.mulLeft g₀) (fun x ↦ (χ x : ℂ))
  have hsub : ((χ g₀ : ℂ) - 1) * ∑ g : G, (χ g : ℂ) = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left fun h1 ↦ hg₀ (Units.ext (sub_eq_zero.mp h1))

/-- Sharpness 3: any $G$-fixed vector $\varphi_0$ annihilates `liPairing` for nontrivial $\chi$. -/
theorem liPairing_eq_zero_of_fixed_vec {G H : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ωV : G →* (H →ₗ[ℂ] H)) {φ₀ : H} (hfix : ∀ g : G, ωV g φ₀ = φ₀)
    {χ : G →* ℂˣ} (hχ : ∃ g : G, χ g ≠ 1) (φ₂ : H) (v₁ v₂ : ℂ) :
    liPairing ωV (unitCharRep χ) φ₀ φ₂ v₁ v₂ = 0 := by
  unfold liPairing
  have hrew : (∑ g : G, inner ℂ (ωV g φ₀) φ₂ * star (inner ℂ (unitCharRep χ g v₁) v₂)) =
      (inner ℂ φ₀ φ₂ * (v₁ * star v₂)) * ∑ g : G, (χ g : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [hfix g]
    simp only [unitCharRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.mulLeft_apply,
      RCLike.inner_apply, starRingEnd_apply, star_mul', star_star]
    ring
  rw [hrew, sum_nontrivial_char_zero hχ, mul_zero]

/-- Sign character `Equiv.Perm (Fin 2) →* ℂˣ` sending the transposition to $-1$. -/
def permSignChar : Equiv.Perm (Fin 2) →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ : ℤ →* ℂ)).comp Equiv.Perm.sign
private theorem perm_fin_two_cases : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by
  decide
private theorem sum_perm_fin_two {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 2) → M) :
    (∑ g : Equiv.Perm (Fin 2), f g) = f 1 + f (Equiv.swap 0 1) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv]
  exact Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)
private theorem permSignChar_one_swap :
    (permSignChar 1 : ℂ) = 1 ∧ (permSignChar (Equiv.swap 0 1) : ℂ) = -1 := by
  refine ⟨by simp [permSignChar], ?_⟩
  change ((Units.map (Int.castRingHom ℂ : ℤ →* ℂ)) (Equiv.Perm.sign (Equiv.swap 0 1)) : ℂ) = -1
  rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp
private theorem permSignChar_ne_one : ∃ g : Equiv.Perm (Fin 2), permSignChar g ≠ 1 := by
  refine ⟨Equiv.swap 0 1, fun h ↦ ?_⟩
  have hv : (permSignChar (Equiv.swap 0 1) : ℂ) = 1 := congrArg Units.val h
  rw [permSignChar_one_swap.2] at hv
  norm_num at hv

/-- `unitCharRep permSignChar` is unitary and Schur-orthogonal to `unitCharRep 1`. -/
theorem areCoeffOrthog_triv_sign :
    IsUnitaryAct (unitCharRep permSignChar) ∧
      AreCoeffOrthog (unitCharRep 1) (unitCharRep permSignChar) := by
  refine ⟨fun σ x y ↦ ?_, fun v₁ w₁ v₂ w₂ ↦ ?_⟩
  · rcases perm_fin_two_cases σ with rfl | rfl
    · simp [unitCharRep]
    · simp only [unitCharRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.mulLeft_apply,
        permSignChar_one_swap.2, RCLike.inner_apply, starRingEnd_apply, star_mul', star_neg,
        star_one]
      ring
  · rw [sum_perm_fin_two]
    simp only [unitCharRep, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply, Units.val_one,
      permSignChar_one_swap.1, permSignChar_one_swap.2, LinearMap.mulLeft_apply,
      RCLike.inner_apply, starRingEnd_apply, star_mul', star_neg, star_one]
    ring

/-- Closed ground producer 1: rank-one swap dual pair on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def signSwapDualPair :
    DualPairTheta (Equiv.Perm (Fin 2)) (Equiv.Perm (Fin 2)) (EuclideanSpace ℂ (Fin 2)) ℂ :=
  schrodDualPair (MonoidHom.id (Equiv.Perm (Fin 2))) (MonoidHom.id (Equiv.Perm (Fin 2)))
    (unitCharRep permSignChar)

/-- Closed ground verification for `signSwapDualPair` exercising all three structure fields. -/
theorem signSwapDualPair_unitary :
    IsUnitaryDualPair signSwapDualPair ∧
      signSwapDualPair.oscG (Equiv.swap 0 1) (EuclideanSpace.single 0 1) =
        EuclideanSpace.single 1 1 ∧
      signSwapDualPair.oscQ (Equiv.swap 0 1) (EuclideanSpace.single 1 1) =
        EuclideanSpace.single 0 1 ∧
      signSwapDualPair.repG (Equiv.swap 0 1) 1 = -1 := by
  have hcomm : ∀ (g q : Equiv.Perm (Fin 2)) (x : Fin 2), g (q x) = q (g x) := by decide
  refine ⟨isUnitaryDualPair_schrodDualPair _ _ areCoeffOrthog_triv_sign.1 hcomm, ?_, ?_, ?_⟩
  · simp [signSwapDualPair, schrodDualPair]
  · simp [signSwapDualPair, schrodDualPair]
  · simp [signSwapDualPair, schrodDualPair, unitCharRep, permSignChar_one_swap.2]

/-- Non-vacuity witness theorem producing `DualPairTheta` and `IsUnitaryDualPair`. -/
theorem exists_unitary_dualPairTheta :
    ∃ D : DualPairTheta (Equiv.Perm (Fin 2)) (Equiv.Perm (Fin 2)) (EuclideanSpace ℂ (Fin 2)) ℂ,
      IsUnitaryDualPair D ∧ D = signSwapDualPair :=
  ⟨signSwapDualPair, signSwapDualPair_unitary.1, rfl⟩

/-- Howe bicommutant property for the closed ground dual pair `signSwapDualPair`. -/
theorem isHoweBicommutant_signSwap :
    IsHoweBicommutant signSwapDualPair.oscG signSwapDualPair.oscQ := by
  intro T hT
  refine ⟨fun g ↦ if g = 1 then T (EuclideanSpace.single 0 1) 0
      else T (EuclideanSpace.single 0 1) 1, LinearMap.ext fun φ ↦ PiLp.ext fun i ↦ ?_⟩
  have hswap_ne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
  conv_lhs => rw [euclidean_basis_expand φ]
  conv_rhs => rw [euclidean_basis_expand φ]
  have hT1 : T (EuclideanSpace.single 1 1) =
      signSwapDualPair.oscQ (Equiv.swap 0 1) (T (EuclideanSpace.single 0 1)) := by
    rw [← signSwapDualPair_unitary.2.1]
    exact hT (Equiv.swap 0 1) (EuclideanSpace.single 0 1)
  rw [sum_perm_fin_two, Fin.sum_univ_two]
  simp only [↓reduceIte, hswap_ne, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hT1, signSwapDualPair, schrodDualPair, schrodAct_single, MonoidHom.id_apply,
    Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, WithLp.ofLp_add,
    Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, schrodAct_apply, Equiv.swap_inv,
    EuclideanSpace.single, PiLp.single_apply]
  fin_cases i
  · simp
  · simp [add_comm]

/-- Free-orbit nonvanishing and exact unit theta pairing `liPairing = 1` for `signSwapDualPair`. -/
theorem signSwapDualPair_howe_pos :
    IsFreeOrbitPt (MonoidHom.id (Equiv.Perm (Fin 2))) 0 ∧
      liPairing signSwapDualPair.oscG signSwapDualPair.repG
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) 1 1 = 1 := by
  have hfree : IsFreeOrbitPt (MonoidHom.id (Equiv.Perm (Fin 2))) 0 := by
    have hdec : ∀ σ : Equiv.Perm (Fin 2), σ 0 = 0 → σ = 1 := by decide
    exact fun g hg ↦ hdec g hg
  refine ⟨hfree, ?_⟩
  simpa [signSwapDualPair, schrodDualPair] using
    (li_pairing_pos_of_free_orbit hfree (unitCharRep permSignChar) (one_ne_zero : (1 : ℂ) ≠ 0)).1

/-- Row-permutation embedding `Equiv.Perm (Fin 2) →* Equiv.Perm (Fin 4)` on the first factor. -/
def rowSwapPerm : Equiv.Perm (Fin 2) →* Equiv.Perm (Fin 4) where
  toFun σ := finProdFinEquiv.symm.trans
    ((Equiv.prodCongr σ (Equiv.refl (Fin 2))).trans finProdFinEquiv)
  map_one' := Equiv.ext fun _ ↦ by simp
  map_mul' _ _ := Equiv.ext fun _ ↦ by simp [Equiv.Perm.mul_apply, Prod.map_map]

/-- Block-exchange embedding `Equiv.Perm (Fin 2) →* Equiv.Perm (Fin 4)` on the second factor. -/
def blockSwapPerm : Equiv.Perm (Fin 2) →* Equiv.Perm (Fin 4) where
  toFun τ := finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (Equiv.refl (Fin 2)) τ).trans finProdFinEquiv)
  map_one' := Equiv.ext fun _ ↦ by simp
  map_mul' _ _ := Equiv.ext fun _ ↦ by simp [Equiv.Perm.mul_apply, Prod.map_map]

/-- Mutual commutativity of `rowSwapPerm` and `blockSwapPerm` on `Fin 4`. -/
theorem rowSwapPerm_comm_blockSwapPerm (σ τ : Equiv.Perm (Fin 2)) (x : Fin 4) :
    rowSwapPerm σ (blockSwapPerm τ x) = blockSwapPerm τ (rowSwapPerm σ x) := by
  simp [rowSwapPerm, blockSwapPerm, Prod.map_map]

/-- Closed ground producer 2: stable-range $(n, m) = (2, 4)$ dual pair on `Fin 4`. -/
noncomputable def rankTwoDualPair :
    DualPairTheta (Equiv.Perm (Fin 2)) (Equiv.Perm (Fin 2))
      (EuclideanSpace ℂ (Fin 4)) (EuclideanSpace ℂ (Fin 2)) :=
  schrodDualPair rowSwapPerm blockSwapPerm (schrodAct (MonoidHom.id (Equiv.Perm (Fin 2))))

/-- Closed ground verification for `rankTwoDualPair`: unitarity, free orbit, and quotient. -/
theorem rankTwoDualPair_props :
    IsUnitaryDualPair rankTwoDualPair ∧
      IsFreeOrbitPt rowSwapPerm (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) ∧
      liPairing rankTwoDualPair.oscG rankTwoDualPair.repG
        (EuclideanSpace.single (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) 1)
        (EuclideanSpace.single (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) 1)
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 1 ∧
      Nontrivial (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 4)) ⧸
        liRadical (diagOscAct rankTwoDualPair)) := by
  have hunit := isUnitaryDualPair_schrodDualPair rowSwapPerm blockSwapPerm
    (isUnitaryAct_schrodAct (MonoidHom.id (Equiv.Perm (Fin 2)))) rowSwapPerm_comm_blockSwapPerm
  have hfree : IsFreeOrbitPt rowSwapPerm (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) := by
    have hdec : ∀ σ : Equiv.Perm (Fin 2), σ 0 = 0 → σ = 1 := by decide
    intro g hg
    have hp : (g 0, (0 : Fin 2)) = (0, 0) := by
      simpa [rowSwapPerm] using congrArg (finProdFinEquiv (m := 2) (n := 2)).symm hg
    exact hdec g (Prod.mk.inj hp).1
  have hv_ne := (isOrthogOrbitVec_single_of_free (X := Fin 2) signSwapDualPair_howe_pos.1).1
  have hip : inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) (EuclideanSpace.single 0 1) = 1 :=
    by simp [EuclideanSpace.single]
  rw [inner_self_eq_norm_sq_to_K] at hip
  have hpair := (li_pairing_pos_of_free_orbit hfree rankTwoDualPair.repG hv_ne).1
  have hnorm : ((‖(EuclideanSpace.single (0 : Fin 2) (1 : ℂ))‖ : ℂ) ^ 2) = 1 := hip
  rw [hnorm] at hpair
  exact ⟨hunit, hfree, hpair,
    nontrivial_quot_of_orthogOrbit hunit (isOrthogOrbitVec_single_of_free hfree) hv_ne⟩

/-- Closed ground moment-frame producer at $(n, m) = (2, 4)$ for target eigenvalues $(3, -5)$. -/
noncomputable def rankTwoMomentFrame : Matrix (Fin 2) (Fin 4) ℂ :=
  liMomentFrame 2 4 (by decide) ![3, -5]

/-- Moment realization, right invertibility, and trivial stabilizer for `rankTwoMomentFrame`. -/
theorem rankTwoMomentFrame_props (g : Matrix (Fin 2) (Fin 2) ℂ) :
    momentGram 2 4 rankTwoMomentFrame = Matrix.diagonal ![3, -5] ∧
      rankTwoMomentFrame * liMomentRightInv ℂ 2 4 (by decide) = 1 ∧
      (g * rankTwoMomentFrame = rankTwoMomentFrame ↔ g = 1) :=
  ⟨momentGram_liMomentFrame 2 4 (by decide) ![3, -5],
    liMomentFrame_mul_rightInv 2 4 (by decide) ![3, -5],
    mul_liMomentFrame_eq_iff 2 4 (by decide) ![3, -5] g⟩

/-- Sharpness 1a: when $m < n$ over $K$, every $n \times m$ frame has a stabilizer $g \neq 1$. -/
theorem exists_ne_one_mul_eq_of_lt {K : Type*} [Field K] {n m : ℕ} (hmn : m < n)
    (X : Matrix (Fin n) (Fin m) K) : ∃ g : Matrix (Fin n) (Fin n) K, g ≠ 1 ∧ g * X = X := by
  have hfin : Module.finrank K (Fin m → K) < Module.finrank K (Fin n → K) := by
    simpa [Module.finrank_fin_fun] using hmn
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt hfin (f := Matrix.mulVecLin X.transpose))
  have i₀ : Fin n := ⟨0, by omega⟩
  refine ⟨1 + Matrix.of (fun r c ↦ if r = i₀ then u c else 0),
    fun heq ↦ hu_ne (funext fun c ↦ by simpa using congrArg (fun M : Matrix (Fin n) (Fin n) K ↦
      M i₀ c - (1 : Matrix (Fin n) (Fin n) K) i₀ c) heq), ?_⟩
  ext r j
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  have hsum : (∑ c : Fin n,
      (Matrix.of (fun r' c' ↦ if r' = i₀ then u c' else 0) r c) * X c j) = 0 := by
    by_cases hr : r = i₀
    · subst hr
      simp only [Matrix.of_apply, ↓reduceIte]
      have hk : (∑ c : Fin n, X c j * u c) = 0 := congrFun (LinearMap.mem_ker.mp hu_ker) j
      rw [← hk]
      exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    · simp [hr]
  rw [hsum, add_zero]

/-- Concrete rank obstruction at $(n, m) = (3, 2)$: no $3 \times 2$ complex frame is free. -/
theorem not_exists_free_frame_three_two :
    ¬ ∃ X : Matrix (Fin 3) (Fin 2) ℂ, ∀ g : Matrix (Fin 3) (Fin 3) ℂ, g * X = X → g = 1 :=
  fun ⟨X, hX⟩ ↦ let ⟨g, hne, heq⟩ := exists_ne_one_mul_eq_of_lt (by decide : 2 < 3) X
    hne (hX g heq)

/-- Sharpness 1c: unitary dual-pair configuration with trivial $G$-oscillator action. -/
noncomputable def trivialOscSignPair :
    DualPairTheta (Equiv.Perm (Fin 2)) (Equiv.Perm (Fin 2)) (EuclideanSpace ℂ (Fin 2)) ℂ where
  oscG := 1
  oscQ := schrodAct (MonoidHom.id (Equiv.Perm (Fin 2)))
  repG := unitCharRep permSignChar

/-- `trivialOscSignPair` is a unitary dual pair whose `liPairing` vanishes identically. -/
theorem trivialOscSignPair_vanishes (φ₁ φ₂ : EuclideanSpace ℂ (Fin 2)) (v₁ v₂ : ℂ) :
    IsUnitaryDualPair trivialOscSignPair ∧
      liPairing trivialOscSignPair.oscG trivialOscSignPair.repG φ₁ φ₂ v₁ v₂ = 0 :=
  ⟨⟨fun _ _ _ ↦ rfl, isUnitaryAct_schrodAct _, areCoeffOrthog_triv_sign.1, fun _ _ _ ↦ rfl⟩,
    liPairing_eq_zero_of_fixed_vec _ (fun _ ↦ rfl) permSignChar_ne_one φ₂ v₁ v₂⟩

/-- Sharpness 2: characteristic-two polarization failure over `ZMod 2` and `Polynomial (ZMod 2)`. -/
theorem not_exists_momentGram_charTwo (x₁ x₂ : ZMod 2) :
    ¬ IsUnit (2 : ZMod 2) ∧ x₁ ^ 2 - x₂ ^ 2 = (x₁ - x₂) ^ 2 ∧
      ¬ ∃ X : Matrix (Fin 2) (Fin 4) (Polynomial (ZMod 2)),
        momentGram 2 4 X = Matrix.diagonal ![Polynomial.X, 1] := by
  have hsq : ∀ a b : ZMod 2, a ^ 2 - b ^ 2 = (a - b) ^ 2 := by decide
  refine ⟨by decide, hsq x₁ x₂, fun ⟨X, hX⟩ ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Polynomial (ZMod 2)) ↦ M 0 0) hX
  rw [momentGram_entry, Matrix.diagonal_apply_eq, Fin.sum_univ_four, Matrix.cons_val_zero] at h00
  have htwo : (2 : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero (Polynomial (ZMod 2)) 2
  set p : Polynomial (ZMod 2) := X 0 0 + X 0 1 + X 0 2 + X 0 3
  have hp_sq : X 0 0 * splitDiag (Polynomial (ZMod 2)) 2 4 0 * X 0 0 +
      X 0 1 * splitDiag (Polynomial (ZMod 2)) 2 4 1 * X 0 1 +
      X 0 2 * splitDiag (Polynomial (ZMod 2)) 2 4 2 * X 0 2 +
      X 0 3 * splitDiag (Polynomial (ZMod 2)) 2 4 3 * X 0 3 = p ^ 2 := by
    have sd : splitDiag (Polynomial (ZMod 2)) 2 4 0 = 1 ∧
        splitDiag (Polynomial (ZMod 2)) 2 4 1 = 1 ∧
        splitDiag (Polynomial (ZMod 2)) 2 4 2 = -1 ∧
        splitDiag (Polynomial (ZMod 2)) 2 4 3 = -1 := ⟨rfl, rfl, rfl, rfl⟩
    rw [sd.1, sd.2.1, sd.2.2.1, sd.2.2.2]
    simp only [p]
    linear_combination -(X 0 2 ^ 2 + X 0 3 ^ 2 + X 0 0 * X 0 1 + X 0 0 * X 0 2 +
      X 0 0 * X 0 3 + X 0 1 * X 0 2 + X 0 1 * X 0 3 + X 0 2 * X 0 3) * htwo
  rw [hp_sq] at h00
  have hc1 := congrArg (fun q : Polynomial (ZMod 2) ↦ q.coeff 1) h00
  have hp2 : (p ^ 2).coeff 1 = 0 := by
    rw [sq p, Polynomial.coeff_mul]
    have hanti : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    rw [hanti, Finset.sum_pair (by decide : ((0 : ℕ), (1 : ℕ)) ≠ (1, 0))]
    have hz : ∀ a b : ZMod 2, a * b + b * a = 0 := by decide
    exact hz (p.coeff 0) (p.coeff 1)
  rw [hp2, Polynomial.coeff_X_one] at hc1
  exact zero_ne_one hc1

/-- Closed non-free fixed diagonal vector $(1, 1)$ in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def diagFixedVec : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

/-- `diagFixedVec` is nonzero and fixed by `signSwapDualPair.oscG`, yet annihilates the sign rep. -/
theorem diagFixedVec_annihilates_sign (g : Equiv.Perm (Fin 2))
    (φ₂ : EuclideanSpace ℂ (Fin 2)) (v₁ v₂ : ℂ) :
    diagFixedVec ≠ 0 ∧ signSwapDualPair.oscG g diagFixedVec = diagFixedVec ∧
      liPairing signSwapDualPair.oscG signSwapDualPair.repG diagFixedVec φ₂ v₁ v₂ = 0 ∧
      liPairing signSwapDualPair.oscG (unitCharRep 1) diagFixedVec diagFixedVec 1 1 = 4 := by
  have hne : diagFixedVec ≠ 0 := fun h0 ↦ by
    have hc := congrFun (congrArg WithLp.ofLp h0) 0
    simp [diagFixedVec, EuclideanSpace.single] at hc
  have hfix : ∀ σ : Equiv.Perm (Fin 2), signSwapDualPair.oscG σ diagFixedVec = diagFixedVec := by
    intro σ
    rcases perm_fin_two_cases σ with rfl | rfl
    · simp [signSwapDualPair, schrodDualPair]
    · simp [diagFixedVec, signSwapDualPair, schrodDualPair, add_comm]
  refine ⟨hne, hfix g, liPairing_eq_zero_of_fixed_vec _ hfix permSignChar_ne_one φ₂ v₁ v₂, ?_⟩
  unfold liPairing
  rw [sum_perm_fin_two, hfix 1, hfix (Equiv.swap 0 1)]
  have hip : inner ℂ diagFixedVec diagFixedVec = 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [diagFixedVec, EuclideanSpace.single]
    norm_num
  rw [hip]
  simp only [unitCharRep, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply, Units.val_one,
    LinearMap.mulLeft_apply, one_mul, RCLike.inner_apply, starRingEnd_apply, star_one]
  norm_num
end GroundProducersAndSharpness
end RepresentationTheory.WeilRepresentation.LiOscillatorEmbed
