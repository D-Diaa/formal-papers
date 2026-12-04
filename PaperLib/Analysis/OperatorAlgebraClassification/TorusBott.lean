module

public import PaperLib.Analysis.OperatorAlgebraClassification.TorusLoop
public import PaperLib.Analysis.OperatorAlgebraClassification.BottMap
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit Cone-Index Formula and Unital Loop $K$-Theory Decomposition

Establishes the explicit cone-index formula for unital $C^*$-algebras used to compute the Chern
character range on the commutative torus `TorusModel n 0`, together with the direct-sum
decompositions of $K_0(\mathrm{UnitalLoop}\,R)$ and $K_1(\mathrm{UnitalLoop}\,R)$.

## Main declarations

- **Smooth transition & Whitehead rotation**: `CStarAlgebra.bottAngle`, `CStarAlgebra.bottF1`,
  `CStarAlgebra.bottF2`, `CStarAlgebra.bottF3`, `CStarAlgebra.block2x2`, `CStarAlgebra.rotMat`,
  `CStarAlgebra.whiteheadMat`, `CStarAlgebra.bottConeProjMat`.
- **Explicit cone-index formula & loop $K$-theory**: `CStarAlgebra.unitalConeIndexHom`,
  `CStarAlgebra.bottConeProj`, `CStarAlgebra.unitalConeIndexHom_k1OfUnitary`,
  `CStarAlgebra.k0_unitalLoop_decomp`, `CStarAlgebra.k1_unitalLoop_decomp`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology Matrix

namespace CStarAlgebra

/-! ### Explicit Cone-Index Formula and Unital Loop $K$-Theory Decomposition -/

section ExplicitConeIndex

/-- Smooth angle function $\phi : \mathbb{R} \to [0, \pi/2]$ equal to $\pi/2$ for $t \le 1/4$
and $0$ for $t \ge 3/4$. -/
noncomputable def bottAngle (t : ℝ) : ℝ :=
  (Real.pi / 2) * (1 - Real.smoothTransition (2 * t - 1 / 2))

/-- Smooth real-valued bump $f_1(t) = \cos^2 \phi(t) \sin^2 \phi(t)$ supported in $[1/4, 3/4]$. -/
noncomputable def bottF1 (t : ℝ) : ℝ :=
  (Real.cos (bottAngle t)) ^ 2 * (Real.sin (bottAngle t)) ^ 2

/-- Smooth real-valued bump $f_2(t) = \cos^3 \phi(t) \sin \phi(t)$ supported in $[1/4, 3/4]$. -/
noncomputable def bottF2 (t : ℝ) : ℝ :=
  (Real.cos (bottAngle t)) ^ 3 * Real.sin (bottAngle t)

/-- Smooth real-valued bump $f_3(t) = \cos \phi(t) \sin^3 \phi(t)$ supported in $[1/4, 3/4]$. -/
noncomputable def bottF3 (t : ℝ) : ℝ :=
  Real.cos (bottAngle t) * (Real.sin (bottAngle t)) ^ 3

/-- Definitional expansion of `bottF1`. -/
lemma bottF1_eq (t : ℝ) : bottF1 t = (Real.cos (bottAngle t)) ^ 2 * (Real.sin (bottAngle t)) ^ 2 :=
  rfl

/-- Definitional expansion of `bottF2`. -/
lemma bottF2_eq (t : ℝ) : bottF2 t = (Real.cos (bottAngle t)) ^ 3 * Real.sin (bottAngle t) := rfl

/-- Definitional expansion of `bottF3`. -/
lemma bottF3_eq (t : ℝ) : bottF3 t = Real.cos (bottAngle t) * (Real.sin (bottAngle t)) ^ 3 := rfl

/-- `bottAngle t` equals $\pi/2$ for $t \le 1/4$. -/
lemma bottAngle_of_le {t : ℝ} (ht : t ≤ 1 / 4) : bottAngle t = Real.pi / 2 := by
  rw [bottAngle, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

/-- `bottAngle t` equals $0$ for $t \ge 3/4$. -/
lemma bottAngle_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : bottAngle t = 0 := by
  rw [bottAngle, Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]

/-- Value of `bottAngle` at $0$. -/
@[simp] lemma bottAngle_zero : bottAngle 0 = Real.pi / 2 := bottAngle_of_le (by norm_num)

/-- Value of `bottAngle` at $1$. -/
@[simp] lemma bottAngle_one : bottAngle 1 = 0 := bottAngle_of_ge (by norm_num)

/-- `bottAngle` is smooth on $\mathbb{R}$. -/
lemma contDiff_bottAngle : ContDiff ℝ (⊤ : ℕ∞) bottAngle := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ 2 * t - 1 / 2) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  exact contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp hlin))

/-- `bottF1` is smooth on $\mathbb{R}$. -/
lemma contDiff_bottF1 : ContDiff ℝ (⊤ : ℕ∞) bottF1 :=
  (contDiff_bottAngle.cos.pow 2).mul (contDiff_bottAngle.sin.pow 2)

/-- `bottF2` is smooth on $\mathbb{R}$. -/
lemma contDiff_bottF2 : ContDiff ℝ (⊤ : ℕ∞) bottF2 :=
  (contDiff_bottAngle.cos.pow 3).mul contDiff_bottAngle.sin

/-- `bottF3` is smooth on $\mathbb{R}$. -/
lemma contDiff_bottF3 : ContDiff ℝ (⊤ : ℕ∞) bottF3 :=
  contDiff_bottAngle.cos.mul (contDiff_bottAngle.sin.pow 3)

/-- `bottF1 t` vanishes for $t \le 1/4$. -/
lemma bottF1_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) : bottF1 t = 0 := by
  simp [bottF1, bottAngle_of_le ht]

/-- `bottF1 t` vanishes for $t \ge 3/4$. -/
lemma bottF1_eq_zero_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : bottF1 t = 0 := by
  simp [bottF1, bottAngle_of_ge ht]

/-- `bottF2 t` vanishes for $t \le 1/4$. -/
lemma bottF2_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) : bottF2 t = 0 := by
  simp [bottF2, bottAngle_of_le ht]

/-- `bottF2 t` vanishes for $t \ge 3/4$. -/
lemma bottF2_eq_zero_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : bottF2 t = 0 := by
  simp [bottF2, bottAngle_of_ge ht]

/-- `bottF3 t` vanishes for $t \le 1/4$. -/
lemma bottF3_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) : bottF3 t = 0 := by
  simp [bottF3, bottAngle_of_le ht]

/-- `bottF3 t` vanishes for $t \ge 3/4$. -/
lemma bottF3_eq_zero_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : bottF3 t = 0 := by
  simp [bottF3, bottAngle_of_ge ht]

/-- Construct a $2m \times 2m$ matrix from four $m \times m$ blocks. -/
def block2x2 {S : Type*} {m : ℕ}
    (a b c d : Matrix (Fin m) (Fin m) S) : Matrix (Fin (m + m)) (Fin (m + m)) S :=
  fun i j ↦
    if hi : i.1 < m then
      if hj : j.1 < m then a ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else b ⟨i.1, hi⟩ ⟨j.1 - m, by omega⟩
    else
      if hj : j.1 < m then c ⟨i.1 - m, by omega⟩ ⟨j.1, hj⟩
      else d ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩

/-- Top-left block entry of `block2x2 a b c d`. -/
lemma block2x2_castAdd_castAdd {S : Type*} {m : ℕ}
    (a b c d : Matrix (Fin m) (Fin m) S) (i j : Fin m) :
    block2x2 a b c d (Fin.castAdd m i) (Fin.castAdd m j) = a i j := by
  simp [block2x2, i.2, j.2]

/-- Top-right block entry of `block2x2 a b c d`. -/
lemma block2x2_castAdd_natAdd {S : Type*} {m : ℕ}
    (a b c d : Matrix (Fin m) (Fin m) S) (i j : Fin m) :
    block2x2 a b c d (Fin.castAdd m i) (j.addNat m) = b i j := by
  simp [block2x2, i.2]

/-- Bottom-left block entry of `block2x2 a b c d`. -/
lemma block2x2_natAdd_castAdd {S : Type*} {m : ℕ}
    (a b c d : Matrix (Fin m) (Fin m) S) (i j : Fin m) :
    block2x2 a b c d (i.addNat m) (Fin.castAdd m j) = c i j := by
  simp [block2x2, j.2]

/-- Bottom-right block entry of `block2x2 a b c d`. -/
lemma block2x2_natAdd_natAdd {S : Type*} {m : ℕ}
    (a b c d : Matrix (Fin m) (Fin m) S) (i j : Fin m) :
    block2x2 a b c d (i.addNat m) (j.addNat m) = d i j := by
  simp [block2x2]

/-- Block-diagonal identity `block2x2 1 0 0 1 = 1`. -/
lemma block2x2_one {S : Type*} [Zero S] [One S] (m : ℕ) :
    block2x2 (1 : Matrix (Fin m) (Fin m) S) 0 0 1 = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
  · simp [block2x2, Matrix.one_apply, i₁.2, j₁.2]
  · have hne : Fin.castAdd m i₁ ≠ j₂.addNat m := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [block2x2, i₁.2, hne]
  · have hne : i₂.addNat m ≠ Fin.castAdd m j₁ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [block2x2, j₁.2, hne]
  · simp [block2x2, Matrix.one_apply]

/-- `block2x2 a 0 0 d` coincides with `Matrix.finBlockDiag a d`. -/
lemma block2x2_finBlockDiag {S : Type*} [Zero S] {m : ℕ}
    (a d : Matrix (Fin m) (Fin m) S) :
    block2x2 a 0 0 d = Matrix.finBlockDiag a d := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
  · rw [Matrix.finBlockDiag_castAdd_castAdd]; simp [block2x2, i₁.2, j₁.2]
  · rw [Matrix.finBlockDiag_castAdd_natAdd]; simp [block2x2, i₁.2]
  · rw [Matrix.finBlockDiag_natAdd_castAdd]; simp [block2x2, j₁.2]
  · rw [Matrix.finBlockDiag_natAdd_natAdd]; simp [block2x2]

/-- `block2x2 1 0 0 0` equals the standard scalar projection `stdScalarProj S (m + m) m`. -/
lemma block2x2_stdScalarProj {S : Type*} [Semiring S] (m : ℕ) :
    block2x2 (1 : Matrix (Fin m) (Fin m) S) 0 0 0 = stdScalarProj S (m + m) m := by
  rw [block2x2_finBlockDiag, stdScalarProj_add_finBlockDiag]

/-- Conjugate transpose of a $2 \times 2$ block matrix. -/
lemma block2x2_conjTranspose {S : Type*} [Star S] {m : ℕ}
    (a b c d : Matrix (Fin m) (Fin m) S) :
    (block2x2 a b c d)ᴴ = block2x2 aᴴ cᴴ bᴴ dᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, block2x2]
  split_ifs <;> rfl

/-- Entrywise map of a $2 \times 2$ block matrix. -/
lemma block2x2_map {S T : Type*} {m : ℕ} (f : S → T)
    (a b c d : Matrix (Fin m) (Fin m) S) :
    (block2x2 a b c d).map f = block2x2 (a.map f) (b.map f) (c.map f) (d.map f) := by
  ext i j
  simp only [Matrix.map_apply, block2x2]
  split_ifs <;> rfl

/-- Block multiplication formula for `block2x2`. -/
lemma block2x2_mul {S : Type*} [Semiring S] {m : ℕ}
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Matrix (Fin m) (Fin m) S) :
    block2x2 a₁ b₁ c₁ d₁ * block2x2 a₂ b₂ c₂ d₂ =
      block2x2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  have hL : ∀ k : Fin m, (Fin.castAdd m k).1 < m := fun k ↦ k.isLt
  have hR : ∀ k : Fin m, ¬((Fin.natAdd m k).1 < m) := fun k ↦ by simp
  have hRsub : ∀ k : Fin m, (⟨(Fin.natAdd m k).1 - m, by omega⟩ : Fin m) = k := fun k ↦ by
    ext; simp
  simp only [block2x2, Matrix.add_apply, Matrix.mul_apply, hL, hR, hRsub, ↓reduceDIte]
  split_ifs with hi hj <;> rfl

/-- $2m \times 2m$ planar rotation matrix by angle $\phi$. -/
noncomputable def rotMat (S : Type*) [Ring S] [Algebra ℂ S] (m : ℕ) (φ : ℝ) :
    Matrix (Fin (m + m)) (Fin (m + m)) S :=
  block2x2 ((Real.cos φ : ℂ) • (1 : Matrix (Fin m) (Fin m) S))
    ((-(Real.sin φ) : ℂ) • (1 : Matrix (Fin m) (Fin m) S))
    ((Real.sin φ : ℂ) • (1 : Matrix (Fin m) (Fin m) S))
    ((Real.cos φ : ℂ) • (1 : Matrix (Fin m) (Fin m) S))

/-- Multiplying `rotMat S m φ` by `rotMat S m (-φ)` yields the identity matrix. -/
lemma rotMat_mul_neg (S : Type*) [Ring S] [Algebra ℂ S] (m : ℕ) (φ : ℝ) :
    rotMat S m φ * rotMat S m (-φ) = 1 := by
  rw [rotMat, rotMat, block2x2_mul]
  simp only [Real.cos_neg, Real.sin_neg, neg_neg, Complex.ofReal_neg,
    smul_mul_smul_comm, mul_one]
  have hcs : ((Real.cos φ : ℂ) * (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * (Real.sin φ : ℂ)) = 1 := by
    norm_cast
    simpa [sq] using Real.cos_sq_add_sin_sq φ
  have h1' : ((Real.cos φ : ℂ) * (Real.cos φ : ℂ)) • (1 : Matrix (Fin m) (Fin m) S) +
      ((-(Real.sin φ : ℂ)) * (-(Real.sin φ : ℂ))) • 1 = 1 := by
    rw [← add_smul, neg_mul_neg, hcs, one_smul]
  have h2' : ((Real.cos φ : ℂ) * (Real.sin φ : ℂ)) • (1 : Matrix (Fin m) (Fin m) S) +
      ((-(Real.sin φ : ℂ)) * (Real.cos φ : ℂ)) • 1 = 0 := by
    rw [← add_smul]; convert zero_smul ℂ (1 : Matrix (Fin m) (Fin m) S); ring
  have h3' : ((Real.sin φ : ℂ) * (Real.cos φ : ℂ)) • (1 : Matrix (Fin m) (Fin m) S) +
      ((Real.cos φ : ℂ) * (-(Real.sin φ : ℂ))) • 1 = 0 := by
    rw [← add_smul]; convert zero_smul ℂ (1 : Matrix (Fin m) (Fin m) S); ring
  have h4' : ((Real.sin φ : ℂ) * (Real.sin φ : ℂ)) • (1 : Matrix (Fin m) (Fin m) S) +
      ((Real.cos φ : ℂ) * (Real.cos φ : ℂ)) • 1 = 1 := by
    rw [← add_smul, add_comm, hcs, one_smul]
  rw [h1', h2', h3', h4']
  exact block2x2_one m

/-- The conjugate transpose of `rotMat S m φ` is `rotMat S m (-φ)`. -/
lemma rotMat_conjTranspose {S : Type*} [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S]
    (m : ℕ) (φ : ℝ) : (rotMat S m φ)ᴴ = rotMat S m (-φ) := by
  rw [rotMat, rotMat, block2x2_conjTranspose]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg, star_neg, Complex.star_def, Complex.conj_ofReal, neg_neg]

/-- Explicit Whitehead rotation path
$W(A, B, \phi) = R(\phi) (1 \oplus B) R(-\phi) (A \oplus 1)$. -/
noncomputable def whiteheadMat {S : Type*} [Ring S] [Algebra ℂ S] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) S) (φ : ℝ) : Matrix (Fin (m + m)) (Fin (m + m)) S :=
  rotMat S m φ * block2x2 1 0 0 B * rotMat S m (-φ) * block2x2 A 0 0 1

/-- Explicit $2m \times 2m$ Bott-cone projection matrix built from `A`, `B`, and
`bottF1`/`F2`/`F3`. -/
noncomputable def bottConeProjMat {S : Type*} [Ring S] [Algebra ℂ S] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) S) (t : ℝ) : Matrix (Fin (m + m)) (Fin (m + m)) S :=
  block2x2
    (1 + (bottF1 t : ℂ) • (A + B - (2 : ℂ) • 1))
    ((bottF2 t : ℂ) • (1 - A) + (bottF3 t : ℂ) • (B - 1))
    ((bottF2 t : ℂ) • (1 - B) + (bottF3 t : ℂ) • (A - 1))
    ((bottF1 t : ℂ) • ((2 : ℂ) • 1 - A - B))

/-- Block expansion of `bottConeProjMat A B t`. -/
lemma bottConeProjMat_eq {S : Type*} [Ring S] [Algebra ℂ S] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) S) (t : ℝ) :
    bottConeProjMat A B t =
      block2x2
        (1 + (bottF1 t : ℂ) • (A + B - (2 : ℂ) • 1))
        ((bottF2 t : ℂ) • (1 - A) + (bottF3 t : ℂ) • (B - 1))
        ((bottF2 t : ℂ) • (1 - B) + (bottF3 t : ℂ) • (A - 1))
        ((bottF1 t : ℂ) • ((2 : ℂ) • 1 - A - B)) := rfl

/-- Naturality of `whiteheadMat` under $\mathbb{C}$-algebra homomorphisms. -/
lemma whiteheadMat_map {S T : Type*} [Ring S] [Algebra ℂ S] [Ring T] [Algebra ℂ T]
    {m : ℕ} (f : S →ₐ[ℂ] T) (A B : Matrix (Fin m) (Fin m) S) (φ : ℝ) :
    (whiteheadMat A B φ).map f = whiteheadMat (A.map f) (B.map f) φ := by
  have hmul : ∀ X Y : Matrix (Fin (m + m)) (Fin (m + m)) S,
      (X * Y).map f = X.map f * Y.map f := fun X Y ↦ by
    simp
  have hrot : ∀ ψ : ℝ, (rotMat S m ψ).map f = rotMat T m ψ := fun ψ ↦ by
    rw [rotMat, rotMat, block2x2_map]
    have hsm : ∀ c : ℂ, ((c • (1 : Matrix (Fin m) (Fin m) S)).map f) =
        c • (1 : Matrix (Fin m) (Fin m) T) := fun c ↦ by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, map_smul]
      split_ifs <;> simp
    rw [hsm, hsm, hsm]
  have h1 : (1 : Matrix (Fin m) (Fin m) S).map f = 1 := Matrix.map_one f.toRingHom (map_zero f)
    (map_one f)
  have h0 : (0 : Matrix (Fin m) (Fin m) S).map f = 0 := Matrix.map_zero f (map_zero f)
  rw [whiteheadMat, whiteheadMat, hmul, hmul, hmul, hrot, hrot,
    block2x2_map, block2x2_map, h1, h0]

/-- Naturality of `bottConeProjMat` under $\mathbb{C}$-algebra homomorphisms. -/
lemma bottConeProjMat_map {S T : Type*} [Ring S] [Algebra ℂ S] [Ring T] [Algebra ℂ T]
    {m : ℕ} (f : S →ₐ[ℂ] T) (A B : Matrix (Fin m) (Fin m) S) (t : ℝ) :
    (bottConeProjMat A B t).map f = bottConeProjMat (A.map f) (B.map f) t := by
  rw [bottConeProjMat, bottConeProjMat, block2x2_map]
  have h1 : (1 : Matrix (Fin m) (Fin m) S).map f = 1 :=
    Matrix.map_one f.toRingHom (map_zero f) (map_one f)
  have hadd : ∀ X Y : Matrix (Fin m) (Fin m) S, (X + Y).map f = X.map f + Y.map f := fun X Y ↦
    by ext i j; simp [map_add]
  have hsub : ∀ X Y : Matrix (Fin m) (Fin m) S, (X - Y).map f = X.map f - Y.map f := fun X Y ↦
    by ext i j; simp [map_sub]
  have hsm : ∀ (c : ℂ) (X : Matrix (Fin m) (Fin m) S), (c • X).map f = c • X.map f := fun c X ↦
    by ext i j; simp [map_smul]
  simp only [hadd, hsub, hsm, h1]

/-- `whiteheadMat A Aᴴ φ` is unitary whenever `A` is unitary. -/
lemma whiteheadMat_unitary {S : Type*} [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S]
    {m : ℕ} {A : Matrix (Fin m) (Fin m) S} (hAl : Aᴴ * A = 1) (hAr : A * Aᴴ = 1) (φ : ℝ) :
    (whiteheadMat A Aᴴ φ)ᴴ * whiteheadMat A Aᴴ φ = 1 ∧
      whiteheadMat A Aᴴ φ * (whiteheadMat A Aᴴ φ)ᴴ = 1 := by
  have hR1 : rotMat S m φ * rotMat S m (-φ) = 1 := rotMat_mul_neg S m φ
  have hR2 : rotMat S m (-φ) * rotMat S m φ = 1 := by
    simpa [neg_neg] using rotMat_mul_neg S m (-φ)
  have hD1l : (block2x2 A 0 0 1)ᴴ * block2x2 A 0 0 1 = 1 := by
    rw [block2x2_conjTranspose, block2x2_mul]
    simp [hAl, block2x2_one]
  have hD1r : block2x2 A 0 0 1 * (block2x2 A 0 0 1)ᴴ = 1 := by
    rw [block2x2_conjTranspose, block2x2_mul]
    simp [hAr, block2x2_one]
  have hD2l : (block2x2 1 0 0 Aᴴ)ᴴ * block2x2 1 0 0 Aᴴ = 1 := by
    rw [block2x2_conjTranspose, block2x2_mul]
    simp [hAr, block2x2_one]
  have hD2r : block2x2 1 0 0 Aᴴ * (block2x2 1 0 0 Aᴴ)ᴴ = 1 := by
    rw [block2x2_conjTranspose, block2x2_mul]
    simp [hAl, block2x2_one]
  have hWh : (whiteheadMat A Aᴴ φ)ᴴ =
      (block2x2 A 0 0 1)ᴴ * rotMat S m φ * (block2x2 1 0 0 Aᴴ)ᴴ * rotMat S m (-φ) := by
    rw [whiteheadMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      rotMat_conjTranspose, rotMat_conjTranspose, neg_neg]
    simp only [Matrix.mul_assoc]
  constructor
  · rw [hWh, whiteheadMat]
    calc (block2x2 A 0 0 1)ᴴ * rotMat S m φ * (block2x2 1 0 0 Aᴴ)ᴴ * rotMat S m (-φ) *
          (rotMat S m φ * block2x2 1 0 0 Aᴴ * rotMat S m (-φ) * block2x2 A 0 0 1)
        = (block2x2 A 0 0 1)ᴴ * rotMat S m φ * (block2x2 1 0 0 Aᴴ)ᴴ *
            (rotMat S m (-φ) * rotMat S m φ) * block2x2 1 0 0 Aᴴ *
            rotMat S m (-φ) * block2x2 A 0 0 1 := by simp only [Matrix.mul_assoc]
      _ = (block2x2 A 0 0 1)ᴴ * rotMat S m φ *
            ((block2x2 1 0 0 Aᴴ)ᴴ * block2x2 1 0 0 Aᴴ) *
            rotMat S m (-φ) * block2x2 A 0 0 1 := by
          rw [hR2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (block2x2 A 0 0 1)ᴴ * (rotMat S m φ * rotMat S m (-φ)) * block2x2 A 0 0 1 := by
          rw [hD2l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (block2x2 A 0 0 1)ᴴ * block2x2 A 0 0 1 := by rw [hR1, Matrix.mul_one]
      _ = 1 := hD1l
  · rw [hWh, whiteheadMat]
    calc rotMat S m φ * block2x2 1 0 0 Aᴴ * rotMat S m (-φ) * block2x2 A 0 0 1 *
          ((block2x2 A 0 0 1)ᴴ * rotMat S m φ * (block2x2 1 0 0 Aᴴ)ᴴ * rotMat S m (-φ))
        = rotMat S m φ * block2x2 1 0 0 Aᴴ * rotMat S m (-φ) *
            (block2x2 A 0 0 1 * (block2x2 A 0 0 1)ᴴ) * rotMat S m φ *
            (block2x2 1 0 0 Aᴴ)ᴴ * rotMat S m (-φ) := by simp only [Matrix.mul_assoc]
      _ = rotMat S m φ * block2x2 1 0 0 Aᴴ * (rotMat S m (-φ) * rotMat S m φ) *
            (block2x2 1 0 0 Aᴴ)ᴴ * rotMat S m (-φ) := by
          rw [hD1r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = rotMat S m φ * (block2x2 1 0 0 Aᴴ * (block2x2 1 0 0 Aᴴ)ᴴ) * rotMat S m (-φ) := by
          rw [hR2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = rotMat S m φ * rotMat S m (-φ) := by rw [hD2r, Matrix.mul_one]
      _ = 1 := hR1

/-- At $\phi = \pi/2$, `whiteheadMat A B (π / 2) = 1` whenever $B A = 1$. -/
lemma whiteheadMat_pi_div_two {S : Type*} [Ring S] [Algebra ℂ S] {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) S} (hBA : B * A = 1) :
    whiteheadMat A B (Real.pi / 2) = 1 := by
  rw [whiteheadMat, rotMat, rotMat]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, zero_smul, one_smul,
    neg_smul, neg_neg]
  rw [block2x2_mul, block2x2_mul, block2x2_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero, zero_add, add_zero, hBA]
  exact block2x2_one (S := S) m

/-- At $\phi = 0$, `whiteheadMat A B 0` equals the block-diagonal matrix $\mathrm{diag}(A, B)$. -/
lemma whiteheadMat_zero {S : Type*} [Ring S] [Algebra ℂ S] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) S) :
    whiteheadMat A B 0 = Matrix.finBlockDiag A B := by
  rw [whiteheadMat, rotMat, rotMat]
  simp only [neg_zero, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero,
    neg_zero, one_smul, zero_smul]
  rw [block2x2_mul, block2x2_mul, block2x2_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero]
  exact block2x2_finBlockDiag A B

/-- Conjugating `stdScalarProj S (m + m) m` by `whiteheadMat A Aᴴ (bottAngle t)` yields
`bottConeProjMat A Aᴴ t`. -/
lemma whiteheadMat_conj_stdScalarProj {S : Type*} [Ring S] [StarRing S] [Algebra ℂ S]
    [StarModule ℂ S] {m : ℕ} {A : Matrix (Fin m) (Fin m) S} (hAl : Aᴴ * A = 1) (hAr : A * Aᴴ = 1)
    (t : ℝ) :
    whiteheadMat A Aᴴ (bottAngle t) * stdScalarProj S (m + m) m *
        (whiteheadMat A Aᴴ (bottAngle t))ᴴ =
      bottConeProjMat A Aᴴ t := by
  set φ := bottAngle t
  set c : ℂ := (Real.cos φ : ℂ)
  set s : ℂ := (Real.sin φ : ℂ)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    simp only [c, s]
    norm_cast
    exact Real.cos_sq_add_sin_sq φ
  have hV : whiteheadMat A Aᴴ φ * block2x2 (1 : Matrix (Fin m) (Fin m) S) 0 0 0 =
      block2x2 (c ^ 2 • A + s ^ 2 • 1) 0 ((c * s) • (A - 1)) 0 := by
    rw [whiteheadMat, rotMat, rotMat]
    simp only [Real.cos_neg, Real.sin_neg, neg_neg, Complex.ofReal_neg]
    rw [block2x2_mul, block2x2_mul, block2x2_mul, block2x2_mul]
    simp only [Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
      smul_zero, zero_add, add_zero, smul_mul_assoc, mul_smul_comm, smul_smul,
      neg_mul, mul_neg, neg_neg]
    congr 1
    · rw [Matrix.add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.one_mul, hAl]
      change (c * c) • A + (s * s) • (1 : Matrix (Fin m) (Fin m) S) = c ^ 2 • A + s ^ 2 • 1
      rw [← sq, ← sq]
    · rw [Matrix.add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.one_mul, hAl]
      change (c * s) • A + (-(s * c)) • (1 : Matrix (Fin m) (Fin m) S) = (c * s) • (A - 1)
      rw [smul_sub, mul_comm s c, neg_smul, sub_eq_add_neg]
  have hP0 : stdScalarProj S (m + m) m =
      block2x2 (1 : Matrix (Fin m) (Fin m) S) 0 0 0 *
        (block2x2 (1 : Matrix (Fin m) (Fin m) S) 0 0 0)ᴴ := by
    rw [block2x2_conjTranspose, block2x2_mul]
    simp [block2x2_stdScalarProj]
  have hstep : whiteheadMat A Aᴴ φ * stdScalarProj S (m + m) m * (whiteheadMat A Aᴴ φ)ᴴ =
      (whiteheadMat A Aᴴ φ * block2x2 1 0 0 0) *
        (whiteheadMat A Aᴴ φ * block2x2 1 0 0 0)ᴴ := by
    rw [hP0, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hstep, hV, block2x2_conjTranspose, block2x2_mul]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.mul_zero, add_zero]
  have hsc : star c = c := by simp only [c, Complex.star_def, Complex.conj_ofReal]
  have hss : star s = s := by simp only [s, Complex.star_def, Complex.conj_ofReal]
  have hsc2 : star (c ^ 2) = c ^ 2 := by simp [hsc]
  have hss2 : star (s ^ 2) = s ^ 2 := by simp [hss]
  have hscs : star (c * s) = c * s := by simp [hsc, hss]
  rw [hsc2, hss2, hscs]
  have hf1 : (bottF1 t : ℂ) = c ^ 2 * s ^ 2 := by simp [bottF1, φ, c, s]
  have hf2 : (bottF2 t : ℂ) = c ^ 3 * s := by simp [bottF2, φ, c, s]
  have hf3 : (bottF3 t : ℂ) = c * s ^ 3 := by simp [bottF3, φ, c, s]
  rw [bottConeProjMat, hf1, hf2, hf3]
  have hc4s4 : c ^ 4 + s ^ 4 = 1 - 2 * (c ^ 2 * s ^ 2) := by
    linear_combination (c ^ 2 + s ^ 2 + 1) * hcs
  congr 1
  · simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_smul_comm, hAr, Matrix.mul_one,
      Matrix.one_mul, smul_add, smul_sub, smul_smul]
    calc (c ^ 2 * c ^ 2) • (1 : Matrix (Fin m) (Fin m) S) + (s ^ 2 * c ^ 2) • Aᴴ +
            ((c ^ 2 * s ^ 2) • A + (s ^ 2 * s ^ 2) • 1)
        = (c ^ 4 + s ^ 4) • 1 + (c ^ 2 * s ^ 2) • A + (c ^ 2 * s ^ 2) • Aᴴ := by
          have h1 : c ^ 2 * c ^ 2 = c ^ 4 := by ring
          have h2 : s ^ 2 * s ^ 2 = s ^ 4 := by ring
          have h3 : s ^ 2 * c ^ 2 = c ^ 2 * s ^ 2 := by ring
          rw [h1, h2, h3, add_smul]; abel
      _ = (1 - 2 * (c ^ 2 * s ^ 2)) • 1 + (c ^ 2 * s ^ 2) • A + (c ^ 2 * s ^ 2) • Aᴴ := by
          rw [hc4s4]
      _ = 1 + ((c ^ 2 * s ^ 2) • A + (c ^ 2 * s ^ 2) • Aᴴ - (c ^ 2 * s ^ 2 * 2) • 1) := by
          rw [sub_smul, one_smul, mul_comm (c ^ 2 * s ^ 2) 2]; abel
  · simp only [Matrix.add_mul, Matrix.mul_sub, smul_mul_smul_comm, hAr, Matrix.mul_one,
      Matrix.one_mul, smul_sub]
    have h1 : c ^ 2 * (c * s) = c ^ 3 * s := by ring
    have h2 : s ^ 2 * (c * s) = c * s ^ 3 := by ring
    rw [h1, h2]
    abel
  · simp only [Matrix.mul_add, Matrix.sub_mul, smul_mul_smul_comm, hAr, Matrix.mul_one,
      Matrix.one_mul, smul_sub]
    have h1 : c * s * c ^ 2 = c ^ 3 * s := by ring
    have h2 : c * s * s ^ 2 = c * s ^ 3 := by ring
    rw [h1, h2]
  · simp only [smul_mul_smul_comm, Matrix.sub_mul, Matrix.mul_sub, hAr, Matrix.mul_one,
      Matrix.one_mul, smul_sub, smul_smul]
    have h1 : c * s * (c * s) = c ^ 2 * s ^ 2 := by ring
    have h2 : (c ^ 2 * s ^ 2 * 2) • (1 : Matrix (Fin m) (Fin m) S) =
        (c ^ 2 * s ^ 2) • 1 + (c ^ 2 * s ^ 2) • 1 := by
      rw [← add_smul]; congr 1; ring
    rw [h1, h2]
    abel

/-- The cone connecting homomorphism for unital $C^*$-algebras
$K_1(R) \to K_0(\mathrm{UnitalLoop}\, R)$. -/
noncomputable def unitalConeIndexHom (R : Type*)
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] :
    K1Group R →+ StarProjection.OrderedK0 (UnitalLoop R) :=
  (NK0.unitalEquiv (UnitalLoop R)).toAddMonoidHom.comp <|
    (NK0.map ((UnitalLoop.ofLoopCStar R).comp (LoopCStar.ofSuspension R))).comp <|
      (coneIndexEquiv R).toAddMonoidHom.comp (NK1.unitalEquiv R).symm.toAddMonoidHom

/-- Each entry of `bottConeProjMat A B t` depends continuously on $t \in \mathbb{R}$. -/
lemma continuous_bottConeProjMat_entry {R : Type*} [CStarAlgebra R] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) R) (i j : Fin (m + m)) :
    Continuous fun t : ℝ ↦ bottConeProjMat A B t i j := by
  have hc1 : Continuous fun t : ℝ ↦ (bottF1 t : ℂ) :=
    Complex.continuous_ofReal.comp contDiff_bottF1.continuous
  have hc2 : Continuous fun t : ℝ ↦ (bottF2 t : ℂ) :=
    Complex.continuous_ofReal.comp contDiff_bottF2.continuous
  have hc3 : Continuous fun t : ℝ ↦ (bottF3 t : ℂ) :=
    Complex.continuous_ofReal.comp contDiff_bottF3.continuous
  simp only [bottConeProjMat, block2x2]
  split_ifs
  · exact continuous_const.add (hc1.smul continuous_const)
  · exact (hc2.smul continuous_const).add (hc3.smul continuous_const)
  · exact (hc2.smul continuous_const).add (hc3.smul continuous_const)
  · exact hc1.smul continuous_const

/-- Explicit $2m \times 2m$ projection in $\mathrm{M}_{2m}(\mathrm{UnitalLoop}\,R)$ representing
`unitalConeIndexHom R (k1OfUnitary U) + [stdScalarProj]`. -/
noncomputable def bottConeProj {R : Type*} [CStarAlgebra R] {m : ℕ}
    (U : unitary (CStarMatrix (Fin m) (Fin m) R)) :
    Matrix (Fin (m + m)) (Fin (m + m)) (UnitalLoop R) :=
  let A := CStarMatrix.ofMatrix.symm (U : CStarMatrix (Fin m) (Fin m) R)
  fun i j ↦
    UnitalLoop.mk
      ⟨fun t : unitInterval ↦ bottConeProjMat A Aᴴ (t : ℝ) i j,
        (continuous_bottConeProjMat_entry A Aᴴ i j).comp continuous_subtype_val⟩
      (by
        change bottConeProjMat A Aᴴ 0 i j = bottConeProjMat A Aᴴ 1 i j
        simp [bottConeProjMat, bottF1_eq_zero_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4),
          bottF1_eq_zero_of_ge (by norm_num : (3 : ℝ) / 4 ≤ 1),
          bottF2_eq_zero_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4),
          bottF2_eq_zero_of_ge (by norm_num : (3 : ℝ) / 4 ≤ 1),
          bottF3_eq_zero_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4),
          bottF3_eq_zero_of_ge (by norm_num : (3 : ℝ) / 4 ≤ 1)])

/-- Pointwise evaluation of `(bottConeProj U i j)` at $t \in [0, 1]$. -/
lemma bottConeProj_apply {R : Type*} [CStarAlgebra R] {m : ℕ}
    (U : unitary (CStarMatrix (Fin m) (Fin m) R)) (i j : Fin (m + m)) (t : unitInterval) :
    (bottConeProj U i j).toContinuousMap t =
      bottConeProjMat (CStarMatrix.ofMatrix.symm (U : CStarMatrix (Fin m) (Fin m) R))
        (CStarMatrix.ofMatrix.symm (U : CStarMatrix (Fin m) (Fin m) R))ᴴ (t : ℝ) i j := rfl

/-- `bottConeProj U` is a self-adjoint projection in $\mathrm{M}_{2m}(\mathrm{UnitalLoop}\,R)$. -/
lemma bottConeProj_isStarProjection {R : Type*} [CStarAlgebra R] {m : ℕ}
    (U : unitary (CStarMatrix (Fin m) (Fin m) R)) :
    IsStarProjection (bottConeProj U) := by
  let A := CStarMatrix.ofMatrix.symm (U : CStarMatrix (Fin m) (Fin m) R)
  have hAl : Aᴴ * A = 1 := by
    change CStarMatrix.ofMatrix.symm (star U.1 * U.1) = CStarMatrix.ofMatrix.symm 1
    exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_star_mul_self U)
  have hAr : A * Aᴴ = 1 := by
    change CStarMatrix.ofMatrix.symm (U.1 * star U.1) = CStarMatrix.ofMatrix.symm 1
    exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_mul_star_self U)
  have hPt : ∀ t : ℝ, IsStarProjection (bottConeProjMat A Aᴴ t) := fun t ↦ by
    rw [← whiteheadMat_conj_stdScalarProj hAl hAr t]
    obtain ⟨hWl, hWr⟩ := whiteheadMat_unitary hAl hAr (bottAngle t)
    set W := whiteheadMat A Aᴴ (bottAngle t)
    set P₀ := stdScalarProj R (m + m) m
    have hP0 := isStarProjection_stdScalarProj R (m + m) m
    refine ⟨?_, ?_⟩
    · change (W * P₀ * Wᴴ) * (W * P₀ * Wᴴ) = W * P₀ * Wᴴ
      calc (W * P₀ * Wᴴ) * (W * P₀ * Wᴴ)
          = W * P₀ * (Wᴴ * W) * P₀ * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * (P₀ * P₀) * Wᴴ := by rw [hWl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = W * P₀ * Wᴴ := by rw [hP0.isIdempotentElem.eq]
    · change (W * P₀ * Wᴴ)ᴴ = W * P₀ * Wᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ← Matrix.star_eq_conjTranspose, hP0.isSelfAdjoint.star_eq, Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · refine Matrix.ext fun i j ↦ UnitalLoop.ext fun t ↦ ?_
    have hsum : ∀ (s : Finset (Fin (m + m))) (g : Fin (m + m) → UnitalLoop R),
        (∑ k ∈ s, g k).toContinuousMap t = ∑ k ∈ s, (g k).toContinuousMap t := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, UnitalLoop.toContinuousMap_add,
          ContinuousMap.add_apply, ih]
    change (∑ k : Fin (m + m), bottConeProj U i k * bottConeProj U k j).toContinuousMap t = _
    rw [hsum]
    simpa [bottConeProj_apply, Matrix.mul_apply] using
      congrArg (fun M : Matrix (Fin (m + m)) (Fin (m + m)) R ↦ M i j)
        (hPt (t : ℝ)).isIdempotentElem.eq
  · refine Matrix.ext fun i j ↦ UnitalLoop.ext fun t ↦ ?_
    change star ((bottConeProj U j i).toContinuousMap t) = (bottConeProj U i j).toContinuousMap t
    simpa [bottConeProj_apply, Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix (Fin (m + m)) (Fin (m + m)) R ↦ M i j)
        (hPt (t : ℝ)).isSelfAdjoint.star_eq

private lemma continuous_whiteheadMat_entry {R : Type*} [CStarAlgebra R] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) R) (i j : Fin (m + m)) :
    Continuous fun t : ℝ ↦ whiteheadMat A B (bottAngle t) i j := by
  have hrot_cont : ∀ (s : ℝ → ℝ) (hs : Continuous s) (a b : Fin (m + m)),
      Continuous fun t : ℝ ↦ rotMat R m (s t) a b := fun s hs a b ↦ by
    have hc : Continuous fun t : ℝ ↦ (Real.cos (s t) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_cos.comp hs)
    have hsn : Continuous fun t : ℝ ↦ (Real.sin (s t) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_sin.comp hs)
    simp only [rotMat, block2x2]
    split_ifs
    · exact hc.smul continuous_const
    · exact (hsn.neg).smul continuous_const
    · exact hsn.smul continuous_const
    · exact hc.smul continuous_const
  have hmul_cont : ∀ (F G : ℝ → Matrix (Fin (m + m)) (Fin (m + m)) R),
      (∀ a b, Continuous fun t ↦ F t a b) → (∀ a b, Continuous fun t ↦ G t a b) →
      ∀ a b, Continuous fun t ↦ (F t * G t) a b := fun F G hF hG a b ↦ by
    have hsum : ∀ (S : Finset (Fin (m + m))),
        Continuous fun t ↦ ∑ k ∈ S, F t a k * G t k b := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert k S hk ih =>
        simp_rw [Finset.sum_insert hk]
        exact ((hF a k).mul (hG k b)).add ih
    simpa [Matrix.mul_apply] using hsum Finset.univ
  have h1 := hmul_cont (fun t ↦ rotMat R m (bottAngle t)) (fun _ ↦ block2x2 1 0 0 B)
    (hrot_cont bottAngle contDiff_bottAngle.continuous) (fun _ _ ↦ continuous_const)
  have h2 := hmul_cont _ (fun t ↦ rotMat R m (-bottAngle t)) h1
    (hrot_cont (fun t ↦ -bottAngle t) contDiff_bottAngle.continuous.neg)
  exact hmul_cont _ (fun _ ↦ block2x2 A 0 0 1) h2 (fun _ _ ↦ continuous_const) i j

/-- **Explicit cone-index formula for any unital matrix unitary**:
`unitalConeIndexHom R (k1OfUnitary U) = [bottConeProj U] - [stdScalarProj]`. -/
theorem unitalConeIndexHom_k1OfUnitary {R : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] {m : ℕ} (U : unitary (CStarMatrix (Fin m) (Fin m) R)) :
    unitalConeIndexHom R (k1OfUnitary U) =
      StarProjection.k0OfProj (bottConeProj U) (bottConeProj_isStarProjection U) -
        StarProjection.k0OfProj (stdScalarProj (UnitalLoop R) (m + m) m)
          (isStarProjection_stdScalarProj _ _ _) := by
  let A := CStarMatrix.ofMatrix.symm (U : CStarMatrix (Fin m) (Fin m) R)
  have hAl : Aᴴ * A = 1 := by
    change CStarMatrix.ofMatrix.symm (star U.1 * U.1) = CStarMatrix.ofMatrix.symm 1
    exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_star_mul_self U)
  have hAr : A * Aᴴ = 1 := by
    change CStarMatrix.ofMatrix.symm (U.1 * star U.1) = CStarMatrix.ofMatrix.symm 1
    exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_mul_star_self U)
  -- Lift `U` to `u : unitary (CStarMatrix (Fin m) (Fin m) (Unitization ℂ R))`.
  let u_prod : unitary (CStarMatrix (Fin m) (Fin m) (R × ℂ)) :=
    ⟨CStarMatrix.ofMatrix fun i j ↦ (A i j, (1 : Matrix (Fin m) (Fin m) ℂ) i j), by
      rw [Unitary.mem_iff]
      let P_mat : Matrix (Fin m) (Fin m) (R × ℂ) :=
        fun i j ↦ (A i j, (1 : Matrix (Fin m) (Fin m) ℂ) i j)
      have hPfst : P_mat.map (StarAlgHom.fst ℂ R ℂ) = A := rfl
      have hPsnd : P_mat.map (StarAlgHom.snd ℂ R ℂ) = 1 := rfl
      have hPl : P_matᴴ * P_mat = 1 := by
        have h1 : (P_matᴴ * P_mat).map (StarAlgHom.fst ℂ R ℂ) = 1 := by
          rw [Matrix.map_mul, Matrix.conjTranspose_map _ (map_star _), hPfst, hAl]
        have h2 : (P_matᴴ * P_mat).map (StarAlgHom.snd ℂ R ℂ) = 1 := by
          rw [Matrix.map_mul, Matrix.conjTranspose_map _ (map_star _), hPsnd,
            Matrix.conjTranspose_one, Matrix.one_mul]
        refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_
        · have h1' := congrArg (fun X : Matrix _ _ R ↦ X i j) h1
          by_cases hij : i = j <;> simpa [Matrix.one_apply, hij] using h1'
        · have h2' := congrArg (fun X : Matrix _ _ ℂ ↦ X i j) h2
          by_cases hij : i = j <;> simpa [Matrix.one_apply, hij] using h2'
      have hPr : P_mat * P_matᴴ = 1 := by
        have h1 : (P_mat * P_matᴴ).map (StarAlgHom.fst ℂ R ℂ) = 1 := by
          rw [Matrix.map_mul, Matrix.conjTranspose_map _ (map_star _), hPfst, hAr]
        have h2 : (P_mat * P_matᴴ).map (StarAlgHom.snd ℂ R ℂ) = 1 := by
          rw [Matrix.map_mul, Matrix.conjTranspose_map _ (map_star _), hPsnd,
            Matrix.conjTranspose_one, Matrix.one_mul]
        refine Matrix.ext fun i j ↦ Prod.ext ?_ ?_
        · have h1' := congrArg (fun X : Matrix _ _ R ↦ X i j) h1
          by_cases hij : i = j <;> simpa [Matrix.one_apply, hij] using h1'
        · have h2' := congrArg (fun X : Matrix _ _ ℂ ↦ X i j) h2
          by_cases hij : i = j <;> simpa [Matrix.one_apply, hij] using h2'
      constructor
      · apply CStarMatrix.ofMatrix.symm.injective
        rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
        change P_matᴴ * P_mat = 1
        exact hPl
      · apply CStarMatrix.ofMatrix.symm.injective
        rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
        change P_mat * P_matᴴ = 1
        exact hPr⟩
  let u : unitary (CStarMatrix (Fin m) (Fin m) (Unitization ℂ R)) :=
    mapMatrixUnitary m (unitizationUnitalEquiv R).symm.toStarAlgHom u_prod
  have hu_eq : (NK1.unitalEquiv R).symm (k1OfUnitary U) = k1OfUnitary u := by
    apply (NK1.unitalEquiv R).injective
    rw [AddEquiv.apply_symm_apply]
    symm
    change K1Group.map (StarAlgHom.fst ℂ R ℂ)
        (K1Group.map (unitizationUnitalEquiv R).toStarAlgHom (k1OfUnitary u)) = k1OfUnitary U
    rw [K1Group.map_k1OfUnitary, K1Group.map_k1OfUnitary]
    congr 1
    refine Subtype.ext (CStarMatrix.ext fun i j ↦ ?_)
    change ((unitizationUnitalEquiv R ((unitizationUnitalEquiv R).symm
      (A i j, (1 : Matrix (Fin m) (Fin m) ℂ) i j))).1) = U.1 i j
    rw [(unitizationUnitalEquiv R).apply_symm_apply]
    rfl
  let M : Matrix (Fin m) (Fin m) (Unitization ℂ R) := CStarMatrix.ofMatrix.symm u.1
  have hM_equiv : ∀ i j : Fin m,
      unitizationUnitalEquiv R (M i j) = (A i j, (1 : Matrix (Fin m) (Fin m) ℂ) i j) :=
    fun i j ↦ by
      change unitizationUnitalEquiv R ((unitizationUnitalEquiv R).symm
        (A i j, (1 : Matrix (Fin m) (Fin m) ℂ) i j)) = _
      exact (unitizationUnitalEquiv R).apply_symm_apply _
  have hM_fst :
      M.map ((StarAlgHom.fst ℂ R ℂ).comp (unitizationUnitalEquiv R).toStarAlgHom) = A := by
    ext i j; simp [Matrix.map_apply, hM_equiv]
  have hM_snd :
      M.map ((StarAlgHom.snd ℂ R ℂ).comp (unitizationUnitalEquiv R).toStarAlgHom) = 1 := by
    ext i j; simp [Matrix.map_apply, hM_equiv]
  -- Evaluation homomorphisms on `Cone R` and `Unitization ℂ (Cone R)`.
  let coneEvalAt : unitInterval → (Cone R →⋆ₙₐ[ℂ] R) := fun t ↦
    { toFun := fun f ↦ f.toContinuousMap t
      map_smul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  let uConeEvalAt : unitInterval → (Unitization ℂ (Cone R) →⋆ₐ[ℂ] Unitization ℂ R) :=
    fun t ↦ Unitization.starMap (coneEvalAt t)
  have huConeEvalAt_inj : ∀ x y : Unitization ℂ (Cone R),
      (∀ t : unitInterval, uConeEvalAt t x = uConeEvalAt t y) → x = y := fun x y hxy ↦ by
    refine Unitization.ext ?_ (Cone.ext fun t ↦ ?_)
    · have h0 := congrArg (fun z : Unitization ℂ R ↦ z.fst) (hxy 0)
      simpa [uConeEvalAt, Unitization.starMap_apply, Unitization.algebraMap_eq_inl] using h0
    · have ht := congrArg (fun z : Unitization ℂ R ↦ z.snd) (hxy t)
      simp only [uConeEvalAt, Unitization.starMap_apply, Unitization.algebraMap_eq_inl,
        Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add] at ht
      exact ht
  -- Explicit Whitehead lift `W_mat` in `M_{2m}(Unitization ℂ (Cone R))`.
  let W_mat : Matrix (Fin (m + m)) (Fin (m + m)) (Unitization ℂ (Cone R)) :=
    fun i j ↦
      Unitization.inl ((1 : Matrix (Fin (m + m)) (Fin (m + m)) ℂ) i j) +
        Unitization.inr
          (Cone.mk
            ⟨fun t : unitInterval ↦
                whiteheadMat A Aᴴ (bottAngle (t : ℝ)) i j -
                  (1 : Matrix (Fin (m + m)) (Fin (m + m)) R) i j,
              ((continuous_whiteheadMat_entry A Aᴴ i j).comp continuous_subtype_val).sub
                continuous_const⟩
            (by
              change whiteheadMat A Aᴴ (bottAngle 0) i j -
                (1 : Matrix (Fin (m + m)) (Fin (m + m)) R) i j = 0
              rw [bottAngle_zero, whiteheadMat_pi_div_two hAl, sub_self]))
  have hW_eval : ∀ t : unitInterval,
      W_mat.map (uConeEvalAt t) = whiteheadMat M Mᴴ (bottAngle (t : ℝ)) := fun t ↦ by
    refine Matrix.ext fun i j ↦ ?_
    apply (unitizationUnitalEquiv R).injective
    have h1 : (unitizationUnitalEquiv R (uConeEvalAt t (W_mat i j))) =
        (whiteheadMat A Aᴴ (bottAngle (t : ℝ)) i j,
          (1 : Matrix (Fin (m + m)) (Fin (m + m)) ℂ) i j) := by
      have h1eq : algebraMap ℂ R ((1 : Matrix (Fin (m + m)) (Fin (m + m)) ℂ) i j) =
          (1 : Matrix (Fin (m + m)) (Fin (m + m)) R) i j := by
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      refine Prod.ext ?_ ?_
      · simp only [unitizationUnitalEquiv_apply, W_mat, uConeEvalAt, coneEvalAt,
          Unitization.starMap_apply, Unitization.algebraMap_eq_inl,
          Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero,
          Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add]
        change (whiteheadMat A Aᴴ (bottAngle (t : ℝ)) i j -
            (1 : Matrix (Fin (m + m)) (Fin (m + m)) R) i j) +
            algebraMap ℂ R ((1 : Matrix (Fin (m + m)) (Fin (m + m)) ℂ) i j) = _
        rw [h1eq, sub_add_cancel]
      · simp [W_mat, uConeEvalAt, Unitization.starMap_apply, Unitization.algebraMap_eq_inl]
    have h2 : (unitizationUnitalEquiv R (whiteheadMat M Mᴴ (bottAngle (t : ℝ)) i j)) =
        (whiteheadMat A Aᴴ (bottAngle (t : ℝ)) i j,
          (1 : Matrix (Fin (m + m)) (Fin (m + m)) ℂ) i j) := by
      refine Prod.ext ?_ ?_
      · let f1 := (StarAlgHom.fst ℂ R ℂ).comp (unitizationUnitalEquiv R).toStarAlgHom
        have h := whiteheadMat_map f1.toAlgHom M Mᴴ (bottAngle (t : ℝ))
        have hMf : M.map f1.toAlgHom = A := hM_fst
        have hMh : Mᴴ.map f1.toAlgHom = Aᴴ := by
          rw [Matrix.conjTranspose_map f1.toAlgHom (map_star f1), hMf]
        rw [hMf, hMh] at h
        exact congrArg (fun X : Matrix _ _ R ↦ X i j) h
      · let f2 := (StarAlgHom.snd ℂ R ℂ).comp (unitizationUnitalEquiv R).toStarAlgHom
        have h := whiteheadMat_map f2.toAlgHom M Mᴴ (bottAngle (t : ℝ))
        have hMf : M.map f2.toAlgHom = 1 := hM_snd
        have hMh : Mᴴ.map f2.toAlgHom = 1 := by
          rw [Matrix.conjTranspose_map f2.toAlgHom (map_star f2), hMf, Matrix.conjTranspose_one]
        have h1w : whiteheadMat (1 : Matrix (Fin m) (Fin m) ℂ) 1 (bottAngle (t : ℝ)) = 1 := by
          rw [whiteheadMat, block2x2_one, Matrix.mul_one, Matrix.mul_one, rotMat_mul_neg]
        rw [hMf, hMh, h1w] at h
        exact congrArg (fun X : Matrix _ _ ℂ ↦ X i j) h
    exact h1.trans h2.symm
  have hMl : Mᴴ * M = 1 := by
    change CStarMatrix.ofMatrix.symm (star u.1 * u.1) = CStarMatrix.ofMatrix.symm 1
    exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_star_mul_self u)
  have hMr : M * Mᴴ = 1 := by
    change CStarMatrix.ofMatrix.symm (u.1 * star u.1) = CStarMatrix.ofMatrix.symm 1
    exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_mul_star_self u)
  let w : unitary (CStarMatrix (Fin (m + m)) (Fin (m + m)) (Unitization ℂ (Cone R))) :=
    ⟨CStarMatrix.ofMatrix W_mat, by
      rw [Unitary.mem_iff]
      have hWl : W_matᴴ * W_mat = 1 := by
        refine Matrix.ext fun i j ↦ huConeEvalAt_inj _ _ fun t ↦ ?_
        have hmap : (W_matᴴ * W_mat).map (uConeEvalAt t) =
            (W_mat.map (uConeEvalAt t))ᴴ * W_mat.map (uConeEvalAt t) := by
          rw [Matrix.map_mul, Matrix.conjTranspose_map (uConeEvalAt t) (map_star _)]
        have h1 := congrArg (fun X : Matrix _ _ (Unitization ℂ R) ↦ X i j) hmap
        rw [hW_eval t, (whiteheadMat_unitary hMl hMr (bottAngle (t : ℝ))).1] at h1
        have hone : (1 : Matrix (Fin (m + m)) (Fin (m + m)) (Unitization ℂ (Cone R))).map
            (uConeEvalAt t) = 1 :=
          Matrix.map_one (uConeEvalAt t).toRingHom (map_zero _) (map_one _)
        simpa [Matrix.map_apply] using h1.trans (congrArg (fun X ↦ X i j) hone).symm
      have hWr : W_mat * W_matᴴ = 1 := by
        refine Matrix.ext fun i j ↦ huConeEvalAt_inj _ _ fun t ↦ ?_
        have hmap : (W_mat * W_matᴴ).map (uConeEvalAt t) =
            W_mat.map (uConeEvalAt t) * (W_mat.map (uConeEvalAt t))ᴴ := by
          rw [Matrix.map_mul, Matrix.conjTranspose_map (uConeEvalAt t) (map_star _)]
        have h1 := congrArg (fun X : Matrix _ _ (Unitization ℂ R) ↦ X i j) hmap
        rw [hW_eval t, (whiteheadMat_unitary hMl hMr (bottAngle (t : ℝ))).2] at h1
        have hone : (1 : Matrix (Fin (m + m)) (Fin (m + m)) (Unitization ℂ (Cone R))).map
            (uConeEvalAt t) = 1 :=
          Matrix.map_one (uConeEvalAt t).toRingHom (map_zero _) (map_one _)
        simpa [Matrix.map_apply] using h1.trans (congrArg (fun X ↦ X i j) hone).symm
      constructor
      · apply CStarMatrix.ofMatrix.symm.injective
        rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
          Equiv.symm_apply_apply, hWl]; rfl
      · apply CStarMatrix.ofMatrix.symm.injective
        rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
          Equiv.symm_apply_apply, hWr]; rfl⟩
  have hw_evalOne : mapMatrixUnitary (m + m) (Unitization.starMap (Cone.evalOne R)) w =
      blockDiagUnitary u u⁻¹ := by
    refine Subtype.ext (CStarMatrix.ofMatrix.symm.injective ?_)
    have hmap : CStarMatrix.ofMatrix.symm
        ((mapMatrixUnitary (m + m) (Unitization.starMap (Cone.evalOne R)) w :
          CStarMatrix (Fin (m + m)) (Fin (m + m)) (Unitization ℂ R))) =
        W_mat.map (uConeEvalAt 1) :=
      Matrix.ext fun _ _ ↦ rfl
    rw [hmap, hW_eval 1]
    change whiteheadMat M Mᴴ (bottAngle 1) =
      Matrix.finBlockDiag M (CStarMatrix.ofMatrix.symm ((u⁻¹ : unitary _) : _))
    rw [bottAngle_one, whiteheadMat_zero]
    congr 1
  -- Explicit suspension projection `P_susp` in `M_{2m}(Unitization ℂ (Suspension R))`.
  let S_susp : Matrix (Fin (m + m)) (Fin (m + m)) (Suspension R) :=
    fun i j ↦
      Suspension.mk
        ⟨fun t : unitInterval ↦
            bottConeProjMat A Aᴴ (t : ℝ) i j - stdScalarProj R (m + m) m i j,
          ((continuous_bottConeProjMat_entry A Aᴴ i j).comp continuous_subtype_val).sub
            continuous_const⟩
        (by
          change bottConeProjMat A Aᴴ 0 i j - stdScalarProj R (m + m) m i j = 0
          simp [bottConeProjMat, bottF1_eq_zero_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4),
            bottF2_eq_zero_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4),
            bottF3_eq_zero_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4), block2x2_stdScalarProj])
        (by
          change bottConeProjMat A Aᴴ 1 i j - stdScalarProj R (m + m) m i j = 0
          simp [bottConeProjMat, bottF1_eq_zero_of_ge (by norm_num : (3 : ℝ) / 4 ≤ 1),
            bottF2_eq_zero_of_ge (by norm_num : (3 : ℝ) / 4 ≤ 1),
            bottF3_eq_zero_of_ge (by norm_num : (3 : ℝ) / 4 ≤ 1), block2x2_stdScalarProj])
  let P_susp : Matrix (Fin (m + m)) (Fin (m + m)) (Unitization ℂ (Suspension R)) :=
    fun i j ↦ Unitization.inl (stdScalarProj ℂ (m + m) m i j) + Unitization.inr (S_susp i j)
  have hP_toCone : P_susp.map (Unitization.starMap (Suspension.toCone R)) =
      W_mat * stdScalarProj (Unitization ℂ (Cone R)) (m + m) m * W_matᴴ := by
    refine Matrix.ext fun i j ↦ huConeEvalAt_inj _ _ fun t ↦ ?_
    apply (unitizationUnitalEquiv R).injective
    have hL : unitizationUnitalEquiv R
        (uConeEvalAt t (Unitization.starMap (Suspension.toCone R) (P_susp i j))) =
        (bottConeProjMat A Aᴴ (t : ℝ) i j, stdScalarProj ℂ (m + m) m i j) := by
      have hstd : algebraMap ℂ R (stdScalarProj ℂ (m + m) m i j) =
          stdScalarProj R (m + m) m i j :=
        congrArg (fun X ↦ X i j) (map_stdScalarProj (algebraMap ℂ R) (m + m) m)
      refine Prod.ext ?_ ?_
      · simp only [unitizationUnitalEquiv_apply, P_susp, uConeEvalAt, coneEvalAt,
          Unitization.starMap_apply, Unitization.algebraMap_eq_inl,
          Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero,
          Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add]
        change (bottConeProjMat A Aᴴ (t : ℝ) i j - stdScalarProj R (m + m) m i j) +
            algebraMap ℂ R (stdScalarProj ℂ (m + m) m i j) = _
        rw [hstd, sub_add_cancel]
      · simp [P_susp, uConeEvalAt, Unitization.starMap_apply, Unitization.algebraMap_eq_inl]
    have hR_mat : (W_mat * stdScalarProj (Unitization ℂ (Cone R)) (m + m) m * W_matᴴ).map
        (uConeEvalAt t) = bottConeProjMat M Mᴴ (t : ℝ) := by
      rw [Matrix.map_mul, Matrix.map_mul,
        Matrix.conjTranspose_map (uConeEvalAt t) (map_star _), hW_eval t,
        map_stdScalarProj (uConeEvalAt t) (m + m) m]
      exact whiteheadMat_conj_stdScalarProj hMl hMr (t : ℝ)
    have hR : unitizationUnitalEquiv R
        (uConeEvalAt t ((W_mat * stdScalarProj (Unitization ℂ (Cone R)) (m + m) m * W_matᴴ) i j)) =
        (bottConeProjMat A Aᴴ (t : ℝ) i j, stdScalarProj ℂ (m + m) m i j) := by
      have hev := congrArg (fun X : Matrix _ _ (Unitization ℂ R) ↦ X i j) hR_mat
      change uConeEvalAt t
        ((W_mat * stdScalarProj (Unitization ℂ (Cone R)) (m + m) m * W_matᴴ) i j) =
        bottConeProjMat M Mᴴ (t : ℝ) i j at hev
      rw [hev]
      refine Prod.ext ?_ ?_
      · let f1 := (StarAlgHom.fst ℂ R ℂ).comp (unitizationUnitalEquiv R).toStarAlgHom
        have h := bottConeProjMat_map f1.toAlgHom M Mᴴ (t : ℝ)
        have hMf : M.map f1.toAlgHom = A := hM_fst
        have hMh : Mᴴ.map f1.toAlgHom = Aᴴ := by
          rw [Matrix.conjTranspose_map f1.toAlgHom (map_star f1), hMf]
        rw [hMf, hMh] at h
        exact congrArg (fun X : Matrix _ _ R ↦ X i j) h
      · let f2 := (StarAlgHom.snd ℂ R ℂ).comp (unitizationUnitalEquiv R).toStarAlgHom
        have h := bottConeProjMat_map f2.toAlgHom M Mᴴ (t : ℝ)
        have hMf : M.map f2.toAlgHom = 1 := hM_snd
        have hMh : Mᴴ.map f2.toAlgHom = 1 := by
          rw [Matrix.conjTranspose_map f2.toAlgHom (map_star f2), hMf, Matrix.conjTranspose_one]
        have h1p : bottConeProjMat (1 : Matrix (Fin m) (Fin m) ℂ) 1 (t : ℝ) =
            stdScalarProj ℂ (m + m) m := by
          rw [bottConeProjMat]
          have ha : (1 : Matrix (Fin m) (Fin m) ℂ) + 1 - (2 : ℂ) • 1 = 0 := by
            rw [two_smul, sub_self]
          have hb : (2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - 1 - 1 = 0 := by
            rw [two_smul, add_sub_cancel_right, sub_self]
          simp [ha, hb, block2x2_stdScalarProj]
        rw [hMf, hMh, h1p] at h
        exact congrArg (fun X : Matrix _ _ ℂ ↦ X i j) h
    exact hL.trans hR.symm
  have hP_susp : IsStarProjection P_susp := by
    have hjU : Function.Injective (Unitization.starMap (Suspension.toCone R)) :=
      Unitization.starMap_injective (Suspension.toCone_injective R)
    have hW_proj : IsStarProjection
        (W_mat * stdScalarProj (Unitization ℂ (Cone R)) (m + m) m * W_matᴴ) := by
      have hWl : W_matᴴ * W_mat = 1 := by
        have h := congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_star_mul_self w)
        rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star] at h
        exact h
      have hP0 := isStarProjection_stdScalarProj (Unitization ℂ (Cone R)) (m + m) m
      refine ⟨?_, ?_⟩
      · change (W_mat * stdScalarProj _ (m + m) m * W_matᴴ) *
            (W_mat * stdScalarProj _ (m + m) m * W_matᴴ) = _
        calc _ = W_mat * stdScalarProj _ (m + m) m * (W_matᴴ * W_mat) *
              stdScalarProj _ (m + m) m * W_matᴴ := by simp only [Matrix.mul_assoc]
          _ = W_mat * (stdScalarProj _ (m + m) m * stdScalarProj _ (m + m) m) * W_matᴴ := by
              rw [hWl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [hP0.isIdempotentElem.eq]
      · change (W_mat * stdScalarProj _ (m + m) m * W_matᴴ)ᴴ = _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          ← Matrix.star_eq_conjTranspose, hP0.isSelfAdjoint.star_eq, Matrix.mul_assoc]
    refine ⟨?_, ?_⟩
    · apply Matrix.map_injective hjU
      dsimp only
      change (P_susp * P_susp).map (Unitization.starMap (Suspension.toCone R)) =
        P_susp.map (Unitization.starMap (Suspension.toCone R))
      rw [Matrix.map_mul, hP_toCone]
      exact hW_proj.isIdempotentElem.eq
    · apply Matrix.map_injective hjU
      dsimp only
      change P_suspᴴ.map (Unitization.starMap (Suspension.toCone R)) =
        P_susp.map (Unitization.starMap (Suspension.toCone R))
      rw [Matrix.conjTranspose_map _ (map_star _), hP_toCone, ← Matrix.star_eq_conjTranspose]
      exact hW_proj.isSelfAdjoint.star_eq
  -- Compute `coneIndexEquiv R (k1OfUnitary u)` via `indexOfUnitary_eq_of_lift`
  -- and `indexOfLift_eq_of_proj`.
  have hcone_eq : (coneIndexEquiv R ((NK1.unitalEquiv R).symm (k1OfUnitary U))).1 =
      StarProjection.k0OfProj P_susp hP_susp -
        StarProjection.k0OfProj (stdScalarProj (Unitization ℂ (Suspension R)) (m + m) m)
          (isStarProjection_stdScalarProj _ _ _) := by
    rw [hu_eq]
    change (indexHom (Suspension.toCone_injective R) (Cone.evalOne_surjective R)
      (Suspension.cone_exact R) (k1OfUnitary u)).1 = _
    rw [indexHom_k1OfUnitary,
      indexOfUnitary_eq_of_lift (Suspension.toCone_injective R) (Cone.evalOne_surjective R)
        (Suspension.cone_exact R) w hw_evalOne]
    exact indexOfLift_eq_of_proj (Suspension.toCone_injective R) (Suspension.cone_exact R)
      w hw_evalOne P_susp hP_susp (by simpa [w] using hP_toCone)
  -- Push forward from `Unitization ℂ (Suspension R)` to `UnitalLoop R`.
  let ψ : Unitization ℂ (Suspension R) →⋆ₐ[ℂ] UnitalLoop R :=
    (StarAlgHom.fst ℂ (UnitalLoop R) ℂ).comp <|
      (unitizationUnitalEquiv (UnitalLoop R)).toStarAlgHom.comp <|
        Unitization.starMap ((UnitalLoop.ofLoopCStar R).comp (LoopCStar.ofSuspension R))
  have hpush : unitalConeIndexHom R (k1OfUnitary U) =
      StarProjection.OrderedK0.map ψ
        (coneIndexEquiv R ((NK1.unitalEquiv R).symm (k1OfUnitary U))).1 := by
    let g₁ := Unitization.starMap ((UnitalLoop.ofLoopCStar R).comp (LoopCStar.ofSuspension R))
    let g₂ := (unitizationUnitalEquiv (UnitalLoop R)).toStarAlgHom
    let g₃ := StarAlgHom.fst ℂ (UnitalLoop R) ℂ
    let f₁ : Unitization ℂ (Suspension R) →⋆ₙ+* Unitization ℂ (UnitalLoop R) :=
      { toFun := g₁, map_zero' := map_zero g₁, map_add' := map_add g₁,
        map_mul' := map_mul g₁, map_star' := map_star g₁ }
    let f₂ : Unitization ℂ (UnitalLoop R) →⋆ₙ+* UnitalLoop R × ℂ :=
      { toFun := g₂, map_zero' := map_zero g₂, map_add' := map_add g₂,
        map_mul' := map_mul g₂, map_star' := map_star g₂ }
    let f₃ : UnitalLoop R × ℂ →⋆ₙ+* UnitalLoop R :=
      { toFun := g₃, map_zero' := map_zero g₃, map_add' := map_add g₃,
        map_mul' := map_mul g₃, map_star' := map_star g₃ }
    change StarProjection.OrderedK0.map
        (StarProjection.ProjectionMonoid.fstStarRingHom (A := UnitalLoop R) (B := ℂ))
        (StarProjection.OrderedK0.map g₂
          (StarProjection.OrderedK0.map g₁
            (coneIndexEquiv R ((NK1.unitalEquiv R).symm (k1OfUnitary U))).1)) = _
    rw [StarProjection.OrderedK0.map_congr
          (φ := StarProjection.ProjectionMonoid.fstStarRingHom (A := UnitalLoop R) (B := ℂ))
          (ψ := f₃) (fun _ ↦ rfl),
      StarProjection.OrderedK0.map_congr (φ := g₂) (ψ := f₂) (fun _ ↦ rfl),
      StarProjection.OrderedK0.map_congr (φ := g₁) (ψ := f₁) (fun _ ↦ rfl),
      ← AddMonoidHom.comp_apply, ← StarProjection.OrderedK0.map_comp,
      ← AddMonoidHom.comp_apply, ← StarProjection.OrderedK0.map_comp]
    exact DFunLike.congr_fun (StarProjection.OrderedK0.map_congr fun _ ↦ rfl) _
  rw [hpush, hcone_eq, map_sub, StarProjection.OrderedK0.map_k0OfProj,
    StarProjection.OrderedK0.map_k0OfProj]
  have hP_map : P_susp.map ψ = bottConeProj U := by
    refine Matrix.ext fun i j ↦ UnitalLoop.ext fun t ↦ ?_
    have hstd : (algebraMap ℂ (UnitalLoop R) (stdScalarProj ℂ (m + m) m i j)).toContinuousMap t =
        stdScalarProj R (m + m) m i j := by
      change algebraMap ℂ R (stdScalarProj ℂ (m + m) m i j) = stdScalarProj R (m + m) m i j
      exact congrArg (fun X ↦ X i j) (map_stdScalarProj (algebraMap ℂ R) (m + m) m)
    have hψ : ψ (P_susp i j) =
        (UnitalLoop.ofLoopCStar R (LoopCStar.ofSuspension R (S_susp i j))) +
          algebraMap ℂ (UnitalLoop R) (stdScalarProj ℂ (m + m) m i j) := by
      simp [ψ, P_susp, Unitization.starMap_apply, Unitization.algebraMap_eq_inl]
    rw [Matrix.map_apply, hψ, UnitalLoop.toContinuousMap_add, ContinuousMap.add_apply, hstd]
    change (bottConeProjMat A Aᴴ (t : ℝ) i j - stdScalarProj R (m + m) m i j) +
        stdScalarProj R (m + m) m i j = bottConeProjMat A Aᴴ (t : ℝ) i j
    rw [sub_add_cancel]
  have hstd_map : (stdScalarProj (Unitization ℂ (Suspension R)) (m + m) m).map ψ =
      stdScalarProj (UnitalLoop R) (m + m) m :=
    map_stdScalarProj ψ (m + m) m
  congr 1
  · exact k0OfProj_eq_of_eq _ (bottConeProj_isStarProjection U) hP_map
  · exact k0OfProj_eq_of_eq _ (isStarProjection_stdScalarProj _ _ _) hstd_map

/-- Direct-sum decomposition of $K_0(\mathrm{UnitalLoop}\,R)$ into constant loops and the cone
index image of $K_1(R)$. -/
theorem k0_unitalLoop_decomp {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (x : StarProjection.OrderedK0 (UnitalLoop R)) :
    ∃ (x₀ : StarProjection.OrderedK0 R) (y : K1Group R),
      x = StarProjection.OrderedK0.map (UnitalLoop.const R) x₀ + unitalConeIndexHom R y := by
  let g : NK0 (LoopCStar R) :=
    NK0.map (UnitalLoop.toLoopCStar R) ((NK0.unitalEquiv (UnitalLoop R)).symm x)
  let p := (LoopCStar.nk0Equiv R).symm g
  refine ⟨NK0.unitalEquiv R p.2, NK1.unitalEquiv R ((coneIndexEquiv R).symm p.1), ?_⟩
  have hp : LoopCStar.nk0Equiv R p = g := (LoopCStar.nk0Equiv R).apply_symm_apply g
  have hsum : NK0.map (LoopCStar.ofSuspension R) p.1 + NK0.map (LoopCStar.const R) p.2 = g := hp
  have happly := congrArg (fun z ↦ NK0.unitalEquiv (UnitalLoop R)
    (NK0.map (UnitalLoop.ofLoopCStar R) z)) hsum
  simp only [map_add] at happly
  have hRHS : NK0.unitalEquiv (UnitalLoop R) (NK0.map (UnitalLoop.ofLoopCStar R) g) = x := by
    dsimp only [g]
    rw [← AddMonoidHom.comp_apply, ← NK0.map_comp, UnitalLoop.ofLoopCStar_comp_toLoopCStar,
      NK0.map_id, AddMonoidHom.id_apply, (NK0.unitalEquiv (UnitalLoop R)).apply_symm_apply]
  have hconst : NK0.unitalEquiv (UnitalLoop R)
      (NK0.map (UnitalLoop.ofLoopCStar R) (NK0.map (LoopCStar.const R) p.2)) =
      StarProjection.OrderedK0.map (UnitalLoop.const R) (NK0.unitalEquiv R p.2) := by
    rw [← AddMonoidHom.comp_apply, ← NK0.map_comp]
    have hhom : (UnitalLoop.ofLoopCStar R).comp (LoopCStar.const R) =
        (UnitalLoop.const R).toNonUnitalStarAlgHom :=
      NonUnitalStarAlgHom.ext fun a ↦ UnitalLoop.ext fun _ ↦ rfl
    rw [hhom]
    exact NK0.unitalEquiv_map (UnitalLoop.const R) p.2
  have hsusp : NK0.unitalEquiv (UnitalLoop R)
      (NK0.map (UnitalLoop.ofLoopCStar R) (NK0.map (LoopCStar.ofSuspension R) p.1)) =
      unitalConeIndexHom R (NK1.unitalEquiv R ((coneIndexEquiv R).symm p.1)) := by
    rw [← AddMonoidHom.comp_apply, ← NK0.map_comp]
    change _ = NK0.unitalEquiv (UnitalLoop R)
      (NK0.map ((UnitalLoop.ofLoopCStar R).comp (LoopCStar.ofSuspension R))
        (coneIndexEquiv R ((NK1.unitalEquiv R).symm
          (NK1.unitalEquiv R ((coneIndexEquiv R).symm p.1)))))
    rw [(NK1.unitalEquiv R).symm_apply_apply, (coneIndexEquiv R).apply_symm_apply]
  rw [hRHS, hconst, hsusp, add_comm] at happly
  exact happly.symm

/-- Direct-sum decomposition of $K_1(\mathrm{UnitalLoop}\,R)$ into constant loops and the Bott
loop image of $K_0(R)$. -/
theorem k1_unitalLoop_decomp {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (y : K1Group (UnitalLoop R)) :
    ∃ (y₀ : K1Group R) (x : StarProjection.OrderedK0 R),
      y = K1Group.map (UnitalLoop.const R) y₀ + unitalBottLoop R x := by
  let y₀ := K1Group.map (UnitalLoop.evalZero R) y
  have hker :
      K1Group.map (UnitalLoop.evalZero R) (y - K1Group.map (UnitalLoop.const R) y₀) = 0 := by
    rw [map_sub, ← AddMonoidHom.comp_apply, ← K1Group.map_comp, UnitalLoop.evalZero_comp_const,
      K1Group.map_id, AddMonoidHom.id_apply, sub_self]
  obtain ⟨x, hx⟩ := unitalBottLoop_surjective_ker_evalZero _ hker
  refine ⟨y₀, x, ?_⟩
  rw [hx, add_sub_cancel]

end ExplicitConeIndex

end CStarAlgebra
