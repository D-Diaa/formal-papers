module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import PaperLib.RepresentationTheory.ClassicalGroups.KudlaSplittingCocycle

/-!
# Schrödinger–Fock Realizations and Rallis Principal-Series Intertwiners

General-rank Schrödinger, mixed-polarization, and Fock–Bargmann realizations of the unitary Weil
representation for $U(V) \times U(W_m)$ ($n \ge 2$, $m \ge 1$), Rallis–Kudla intertwining into the
normalized Siegel degenerate principal series at $s_0 = (n - m) / 2$, and synthesis with Kudla's
unitary metaplectic splitting cocycle.

## References
* S. S. Kudla (1994), Israel J. Math. 87, 361–401, §§3–5.
* M. Harris, S. S. Kudla, and W. J. Sweet (1996), J. Amer. Math. Soc. 9, 941–1004, §1.
-/

@[expose] public section
open scoped InnerProductSpace BigOperators Matrix
namespace ClassicalGroups.SchrodingerFockIntertwiner
universe u v
/-! ### Part 1: Hermitian Moment Matrices and Skew-Hermitian Siegel Parabolic Blocks -/

section glHelpers
variable {k n m : ℕ} {E : Type u} [CommRing E]
private theorem gl_mul_inv (g : GL (Fin k) E) : g.val * (g⁻¹).val = 1 := by
  change (g * g⁻¹).val = 1
  rw [mul_inv_cancel, Units.val_one]
private theorem gl_inv_mul (g : GL (Fin k) E) : (g⁻¹).val * g.val = 1 := by
  change (g⁻¹ * g).val = 1
  rw [inv_mul_cancel, Units.val_one]
private def mulRightGLEquiv (a : GL (Fin m) E) : Matrix (Fin n) (Fin m) E ≃ Matrix (Fin n) (Fin m)
    E := ⟨(· * a.val), (· * (a⁻¹).val), fun x ↦ by simp only [Matrix.mul_assoc, gl_mul_inv a,
    Matrix.mul_one], fun y ↦ by simp only [Matrix.mul_assoc, gl_inv_mul a, Matrix.mul_one]⟩
private def mulLeftGLEquiv (h : GL (Fin n) E) : Matrix (Fin n) (Fin m) E ≃ Matrix (Fin n) (Fin m) E
    := ⟨(h.val * ·), ((h⁻¹).val * ·), fun z ↦ by simp only [← Matrix.mul_assoc, gl_inv_mul h,
    Matrix.one_mul], fun y ↦ by simp only [← Matrix.mul_assoc, gl_mul_inv h, Matrix.one_mul]⟩
private theorem mulRightGLEquiv_apply (a : GL (Fin m) E) (x : Matrix (Fin n) (Fin m) E) :
    mulRightGLEquiv a x = x * a.val := rfl
private theorem mulLeftGLEquiv_apply (h : GL (Fin n) E) (z : Matrix (Fin n) (Fin m) E) :
    mulLeftGLEquiv h z = h.val * z := rfl
end glHelpers
section HermitianAndSiegelBlocks
variable {n m : ℕ} {E : Type u} [CommRing E] [StarRing E]
private theorem gl_inv_conjTranspose_mul (g : GL (Fin m) E) : (g⁻¹).valᴴ * g.valᴴ = 1 := by
  rw [← Matrix.conjTranspose_mul, gl_mul_inv g, Matrix.conjTranspose_one]
/-- Matrix-valued sesquilinear pairing $\langle x, y \rangle_H = x^* H y \in M_m(E)$. -/
def hermitianPairing (H : Matrix (Fin n) (Fin n) E) (x y : Matrix (Fin n) (Fin m) E) : Matrix (Fin
    m) (Fin m) E := xᴴ * H * y
/-- Matrix-valued Hermitian moment $\langle x, x \rangle_H = x^* H x \in M_m(E)$. -/
def hermitianMoment (H : Matrix (Fin n) (Fin n) E) (x : Matrix (Fin n) (Fin m) E) : Matrix (Fin m)
    (Fin m) E := xᴴ * H * x
/-- Unfolding evaluation of `hermitianPairing`. -/
@[scoped simp] theorem hermitianPairing_def (H : Matrix (Fin n) (Fin n) E) (x y : Matrix (Fin n)
    (Fin m) E) : hermitianPairing H x y = xᴴ * H * y := rfl
/-- The Hermitian moment of the zero matrix vanishes. -/
@[scoped simp] theorem hermitianMoment_zero (H : Matrix (Fin n) (Fin n) E) :
    hermitianMoment H (0 : Matrix (Fin n) (Fin m) E) = 0 := by simp [hermitianMoment]
/-- Whenever $H \in M_n(E)$ is Hermitian, every moment matrix $x^* H x \in M_m(E)$ is Hermitian. -/
theorem isHermitian_hermitianMoment {H : Matrix (Fin n) (Fin n) E} (hH : H.IsHermitian) (x : Matrix
    (Fin n) (Fin m) E) : (hermitianMoment H x).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianMoment, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
/-- Conjugate-transpose symmetry $(x^* H y)^* = y^* H x$ when $H$ is Hermitian. -/
theorem hermitianPairing_conjTranspose {H : Matrix (Fin n) (Fin n) E} (hH : H.IsHermitian) (x y :
    Matrix (Fin n) (Fin m) E) : (hermitianPairing H x y)ᴴ = hermitianPairing H y x := by
  rw [hermitianPairing, hermitianPairing, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
/-- Right covariance $\langle x a, x a \rangle_H = a^* \langle x, x \rangle_H a$. -/
theorem hermitianMoment_mul_right (H : Matrix (Fin n) (Fin n) E) (x : Matrix (Fin n) (Fin m) E) (a
    : Matrix (Fin m) (Fin m) E) : hermitianMoment H (x * a) = aᴴ * hermitianMoment H x * a := by
  simp only [hermitianMoment, Matrix.conjTranspose_mul, Matrix.mul_assoc]
/-- Right covariance $\langle x, y a \rangle_H = \langle x, y \rangle_H a$. -/
theorem hermitianPairing_mul_right (H : Matrix (Fin n) (Fin n) E) (x y : Matrix (Fin n) (Fin m) E)
    (a : Matrix (Fin m) (Fin m) E) : hermitianPairing H x (y * a) = hermitianPairing H x y * a
    := by
  simp only [hermitianPairing, Matrix.mul_assoc]
/-- Left conjugate-transpose covariance $\langle x a, y \rangle_H = a^* \langle x, y \rangle_H$. -/
theorem hermitianPairing_mul_left (H : Matrix (Fin n) (Fin n) E) (x y : Matrix (Fin n) (Fin m) E)
    (a : Matrix (Fin m) (Fin m) E) : hermitianPairing H (x * a) y = aᴴ * hermitianPairing H x y
    := by
  simp only [hermitianPairing, Matrix.conjTranspose_mul, Matrix.mul_assoc]
/-- Predicate that $h \in M_n(E)$ preserves the Hermitian Gram matrix $H$: $h^* H h = H$. -/
def IsGramUnitary (H h : Matrix (Fin n) (Fin n) E) : Prop := hᴴ * H * h = H
/-- The identity matrix preserves every Hermitian Gram matrix $H$. -/
@[scoped simp] theorem isGramUnitary_one (H : Matrix (Fin n) (Fin n) E) : IsGramUnitary H 1 := by
  simp [IsGramUnitary]
/-- Product closure of Gram-preserving matrices: if $h_1, h_2$ preserve $H$, so does $h_1 h_2$. -/
theorem isGramUnitary_mul {H h₁ h₂ : Matrix (Fin n) (Fin n) E} (hh₁ : IsGramUnitary H h₁) (hh₂ :
    IsGramUnitary H h₂) : IsGramUnitary H (h₁ * h₂) := by
  have ha : (h₂ᴴ * h₁ᴴ) * H * (h₁ * h₂) = h₂ᴴ * (h₁ᴴ * H * h₁) * h₂ := by
    simp only [Matrix.mul_assoc]
  rw [IsGramUnitary, Matrix.conjTranspose_mul, ha, hh₁, hh₂]
/-- Inverse closure of invertible Gram-preserving matrices $h \in \mathrm{GL}_n(E)$. -/
theorem isGramUnitary_inv {H : Matrix (Fin n) (Fin n) E} {h : GL (Fin n) E} (hh : IsGramUnitary H
    h.val) : IsGramUnitary H (h⁻¹).val := by
  rw [IsGramUnitary]
  nth_rw 1 [← hh]
  have ha : (h⁻¹).valᴴ * (h.valᴴ * H * h.val) * (h⁻¹).val =
      ((h⁻¹).valᴴ * h.valᴴ) * H * (h.val * (h⁻¹).val) := by simp only [Matrix.mul_assoc]
  rw [ha, gl_inv_conjTranspose_mul h, gl_mul_inv h, Matrix.one_mul, Matrix.mul_one]
/-- Left invariance of `hermitianMoment` under $h^{-1}$ for $h \in U(V, H)$. -/
theorem hermitianMoment_unitary_inv_mul {H : Matrix (Fin n) (Fin n) E} {h : GL (Fin n) E} (hh :
    IsGramUnitary H h.val) (x : Matrix (Fin n) (Fin m) E) : hermitianMoment H ((h⁻¹).val * x) =
    hermitianMoment H x := by
  have ha : hermitianMoment H ((h⁻¹).val * x) = xᴴ * ((h⁻¹).valᴴ * H * (h⁻¹).val) * x := by
    simp only [hermitianMoment, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [ha, isGramUnitary_inv hh, hermitianMoment]
/-- Adjoint transport $x^* H (h z) = (h^{-1} x)^* H z$ for $h \in U(V, H)$. -/
theorem hermitianPairing_mul_unitary {H : Matrix (Fin n) (Fin n) E} {h : GL (Fin n) E} (hh :
    IsGramUnitary H h.val) (x z : Matrix (Fin n) (Fin m) E) : hermitianPairing H x (h.val * z) =
    hermitianPairing H ((h⁻¹).val * x) z := by
  rw [IsGramUnitary] at hh
  calc
    hermitianPairing H x (h.val * z) = xᴴ * ((h⁻¹).valᴴ * h.valᴴ) * H * (h.val * z) := by
      rw [gl_inv_conjTranspose_mul h, Matrix.mul_one, hermitianPairing]
    _ = xᴴ * (h⁻¹).valᴴ * (h.valᴴ * H * h.val) * z := by simp only [Matrix.mul_assoc]
    _ = hermitianPairing H ((h⁻¹).val * x) z := by
      rw [hh]
      simp only [hermitianPairing, Matrix.conjTranspose_mul, Matrix.mul_assoc]
/-- For Hermitian $b$ and $H$, $\mathrm{tr}(b \langle x, x \rangle_H)$ is fixed by `star`. -/
theorem star_trace_mul_hermitianMoment {H : Matrix (Fin n) (Fin n) E} (hH : H.IsHermitian) {b :
    Matrix (Fin m) (Fin m) E} (hb : b.IsHermitian) (x : Matrix (Fin n) (Fin m) E) : star
    (Matrix.trace (b * hermitianMoment H x)) = Matrix.trace (b * hermitianMoment H x) := by
  have hM : (hermitianMoment H x).IsHermitian := isHermitian_hermitianMoment hH x
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq, hb.eq, Matrix.trace_mul_comm]
/-- Canonical skew-Hermitian $2m \times 2m$ matrix $J_m$ on $W_m = E^m \oplus E^m$. -/
def skewHermitianJ (m : ℕ) (R : Type u) [CommRing R] : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R :=
    Matrix.fromBlocks 0 1 (-1) 0
/-- Predicate that a $2m \times 2m$ block matrix $g$ preserves $J_m$: $g J_m g^* = J_m$. -/
def IsSkewHermitianUnitary (m : ℕ) (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) : Prop := g *
    skewHermitianJ m E * gᴴ = skewHermitianJ m E
/-- Siegel Levi block matrix $m(a) = \mathrm{diag}(a, (a^{-1})^*)$ for $a \in \mathrm{GL}_m(E)$. -/
def siegelLeviBlock (a : GL (Fin m) E) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E :=
    Matrix.fromBlocks a.val 0 0 (a⁻¹).valᴴ
/-- Siegel unipotent block matrix $n(b) = \begin{pmatrix} I_m & b \\ 0 & I_m \end{pmatrix}$. -/
def siegelUnipotentBlock {R : Type u} [CommRing R] (b : Matrix (Fin m) (Fin m) R) : Matrix (Fin m ⊕
    Fin m) (Fin m ⊕ Fin m) R := Matrix.fromBlocks 1 b 0 1
/-- Siegel parabolic block matrix $p(a, b) = m(a) n(b)$. -/
def siegelParabolicBlock (a : GL (Fin m) E) (b : Matrix (Fin m) (Fin m) E) : Matrix (Fin m ⊕ Fin m)
    (Fin m ⊕ Fin m) E := siegelLeviBlock a * siegelUnipotentBlock b
/-- Every Siegel Levi block $m(a)$ preserves the skew-Hermitian form $J_m$. -/
theorem isSkewHermitianUnitary_siegelLeviBlock (a : GL (Fin m) E) : IsSkewHermitianUnitary m
    (siegelLeviBlock a) := by
  rw [IsSkewHermitianUnitary, siegelLeviBlock, skewHermitianJ]
  simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_conjTranspose, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add]
  rw [gl_mul_inv a, gl_inv_conjTranspose_mul a, neg_zero]
/-- Exact characterization: $n(b)$ preserves $J_m$ if and only if $b$ is Hermitian ($b^* = b$). -/
theorem isSkewHermitianUnitary_unipotent_iff (b : Matrix (Fin m) (Fin m) E) :
    IsSkewHermitianUnitary m (siegelUnipotentBlock b) ↔ b.IsHermitian := by
  rw [IsSkewHermitianUnitary, siegelUnipotentBlock, skewHermitianJ, Matrix.IsHermitian]
  simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    add_zero, zero_add, Matrix.fromBlocks_inj, and_true]
  refine ⟨fun h ↦ ?_, fun hb ↦ ⟨by rw [hb, neg_add_cancel], trivial, by simp⟩⟩
  calc
    bᴴ = b - b + bᴴ := by rw [sub_self, zero_add]
    _ = b + (-b + bᴴ) := by rw [sub_eq_add_neg, add_assoc]
    _ = b := by rw [h.1, add_zero]
/-- Block conjugation identity $m(a) n(b) m(a^{-1}) = n(a b a^*)$ in $M_{2m}(E)$. -/
theorem siegelLeviBlock_conj_unipotent (a : GL (Fin m) E) (b : Matrix (Fin m) (Fin m) E) :
    siegelLeviBlock a * siegelUnipotentBlock b * siegelLeviBlock a⁻¹ = siegelUnipotentBlock (a.val
    * b * a.valᴴ) := by
  simp only [siegelLeviBlock, siegelUnipotentBlock, inv_inv, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
  rw [gl_mul_inv a, gl_inv_conjTranspose_mul a]
/-- Parabolic product $p(a_1, b_1) p(a_2, b_2) = p(a_1 a_2, a_2^{-1} b_1 (a_2^{-1})^* + b_2)$. -/
theorem siegelParabolicBlock_mul (a₁ a₂ : GL (Fin m) E) (b₁ b₂ : Matrix (Fin m) (Fin m) E) :
    siegelParabolicBlock a₁ b₁ * siegelParabolicBlock a₂ b₂ = siegelParabolicBlock (a₁ * a₂)
    ((a₂⁻¹).val * b₁ * (a₂⁻¹).valᴴ + b₂) := by
  have hmul_inv : ((a₁ * a₂)⁻¹).valᴴ = (a₁⁻¹).valᴴ * (a₂⁻¹).valᴴ := by
    rw [mul_inv_rev, Units.val_mul, Matrix.conjTranspose_mul]
  simp only [siegelParabolicBlock, siegelLeviBlock, siegelUnipotentBlock,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, Units.val_mul, hmul_inv]
  congr 1
  rw [Matrix.mul_add]
  have hterm : a₁.val * a₂.val * ((a₂⁻¹).val * b₁ * (a₂⁻¹).valᴴ) = a₁.val * b₁ * (a₂⁻¹).valᴴ := by
    calc
      a₁.val * a₂.val * ((a₂⁻¹).val * b₁ * (a₂⁻¹).valᴴ)
        = a₁.val * (a₂.val * (a₂⁻¹).val) * b₁ * (a₂⁻¹).valᴴ := by simp only [Matrix.mul_assoc]
      _ = a₁.val * b₁ * (a₂⁻¹).valᴴ := by rw [gl_mul_inv a₂, Matrix.mul_one]
  rw [← Matrix.mul_assoc a₁.val a₂.val b₂, hterm, add_comm]
end HermitianAndSiegelBlocks
/-- Element $(a, b) \in \mathrm{GL}_m(E) \ltimes M_m(E)$ of the Siegel parabolic monoid $P_m$. -/
structure SiegelParabolic (m : ℕ) (E : Type u) [CommRing E] : Type u where
  /-- Levi factor $a \in \mathrm{GL}_m(E)$. -/
  levi : GL (Fin m) E
  /-- Unipotent matrix parameter $b \in M_m(E)$. -/
  unipotent : Matrix (Fin m) (Fin m) E
section SiegelParabolicInstances
variable {m : ℕ} {E : Type u} [CommRing E] [StarRing E]
omit [StarRing E] in
/-- Extensionality for `SiegelParabolic` elements. -/
@[scoped ext] theorem SiegelParabolic.ext {p₁ p₂ : SiegelParabolic m E} (hl : p₁.levi = p₂.levi)
    (hu : p₁.unipotent = p₂.unipotent) : p₁ = p₂ := by
  cases p₁
  cases p₂
  congr
omit [StarRing E] in
/-- Identity element $(1, 0) \in P_m(E)$. -/
scoped instance instOneSiegelParabolic : One (SiegelParabolic m E) := ⟨⟨1, 0⟩⟩
/-- Semidirect product $(a_1, b_1)(a_2, b_2) = (a_1 a_2, a_2^{-1} b_1 (a_2^{-1})^* + b_2)$. -/
scoped instance instMulSiegelParabolic : Mul (SiegelParabolic m E) := ⟨fun p₁ p₂ ↦ ⟨p₁.levi *
    p₂.levi, (p₂.levi⁻¹).val * p₁.unipotent * (p₂.levi⁻¹).valᴴ + p₂.unipotent⟩⟩
/-- Semidirect `Monoid` structure on `SiegelParabolic m E`. -/
scoped instance instMonoidSiegelParabolic : Monoid (SiegelParabolic m E) where
  mul_assoc p₁ p₂ p₃ := by
    refine SiegelParabolic.ext (mul_assoc p₁.levi p₂.levi p₃.levi) ?_
    change (p₃.levi⁻¹).val * ((p₂.levi⁻¹).val * p₁.unipotent * (p₂.levi⁻¹).valᴴ + p₂.unipotent) *
        (p₃.levi⁻¹).valᴴ + p₃.unipotent = ((p₂.levi * p₃.levi)⁻¹).val * p₁.unipotent * ((p₂.levi *
        p₃.levi)⁻¹).valᴴ + ((p₃.levi⁻¹).val * p₂.unipotent * (p₃.levi⁻¹).valᴴ + p₃.unipotent)
    rw [mul_inv_rev, Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc, add_assoc]
  one_mul p := SiegelParabolic.ext (one_mul p.levi) (by
    change (p.levi⁻¹).val * 0 * (p.levi⁻¹).valᴴ + p.unipotent = p.unipotent
    simp)
  mul_one p := SiegelParabolic.ext (mul_one p.levi) (by
    change ((1 : GL (Fin m) E)⁻¹).val * p.unipotent * ((1 : GL (Fin m) E)⁻¹).valᴴ + 0 = p.unipotent
    simp)
end SiegelParabolicInstances
/-! ### Part 2: General-Rank Schrödinger Realization Operators and Dual-Pair Commutant -/
/-- Parameters $(H, \psi, \chi, |\cdot|_E)$ of a rank-$(n, m)$ Schrödinger Weil realization. -/
structure SchrodingerRealization (n m : ℕ) (E : Type u) : Type u where
  /-- Underlying $n \times n$ Hermitian Gram matrix $H$ on $V = E^n$. -/
  gramMatrix : Matrix (Fin n) (Fin n) E
  /-- Additive character $\psi_E : E \to \mathbb{C}$ unitary on the `star`-fixed subring $F$. -/
  addChar : E → ℂ
  /-- Kudla splitting multiplicative character $\chi : E \to \mathbb{C}$. -/
  mulChar : E → ℂ
  /-- Local field norm modulus $|\cdot|_E : E \to \mathbb{R}$. -/
  normModulus : E → ℝ
/-- Extensionality for `SchrodingerRealization` parameter tuples. -/
@[scoped ext] theorem SchrodingerRealization.ext {n m : ℕ} {E : Type u} :
    ∀ {S₁ S₂ : SchrodingerRealization n m E}, S₁.gramMatrix = S₂.gramMatrix →
      S₁.addChar = S₂.addChar → S₁.mulChar = S₂.mulChar → S₁.normModulus = S₂.normModulus →
      S₁ = S₂
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl
/-- Additive character $\psi : E \to \mathbb{C}$ unitary on $F = \{t \in E \mid \mathrm{star}(t) =
t\}$. -/
def IsUnitaryOnFixedAddChar {E : Type u} [AddCommGroup E] [StarAddMonoid E] (ψ : E → ℂ) : Prop := ψ
    0 = 1 ∧ (∀ x y : E, ψ (x + y) = ψ x * ψ y) ∧ (∀ t : E, star t = t → ‖ψ t‖ = 1)
/-- Nondegeneracy of $\psi : E \to \mathbb{C}$ on self-conjugate traces $r w + \mathrm{star}(r w)$.
-/
def IsTraceNondegenerateAddChar {E : Type u} [CommRing E] [StarRing E] (ψ : E → ℂ) : Prop := ∀ w :
    E, (∀ r : E, ψ (r * w + star (r * w)) = 1) → w = 0
/-- Predicate that $\chi : E \to \mathbb{C}$ restricts to a unitary character on $E^\times$. -/
def IsUnitaryUnitChar {E : Type u} [CommRing E] (χ : E → ℂ) : Prop := χ 1 = 1 ∧ (∀ u v : Eˣ, χ ((u
    * v : Eˣ) : E) = χ (u : E) * χ (v : E)) ∧ (∀ u : Eˣ, ‖χ (u : E)‖ = 1)
/-- Strictly positive multiplicative norm modulus $|\cdot|_E : E \to \mathbb{R}$ on $E^\times$. -/
def IsPositiveNormModulus {E : Type u} [CommRing E] (μ : E → ℝ) : Prop := μ 1 = 1 ∧ (∀ u v : Eˣ, μ
    ((u * v : Eˣ) : E) = μ (u : E) * μ (v : E)) ∧ (∀ u : Eˣ, 0 < μ (u : E))
/-- Combined admissibility predicate for the Weil character and modulus triple on nontrivial $E$. -/
def IsAdmissibleCharacterTriple {E : Type u} [CommRing E] [StarRing E] (ψ : E → ℂ) (χ : E → ℂ) (μ :
    E → ℝ) : Prop := Nontrivial E ∧ IsUnitaryOnFixedAddChar ψ ∧ IsUnitaryUnitChar χ ∧
    IsPositiveNormModulus μ
/-- Full admissibility predicate for a higher-rank `SchrodingerRealization` ($n \ge 2, m \ge 1$). -/
def IsAdmissibleSchrodinger {n m : ℕ} {E : Type u} [CommRing E] [StarRing E] (S :
    SchrodingerRealization n m E) : Prop := 2 ≤ n ∧ 1 ≤ m ∧ S.gramMatrix.IsHermitian ∧
    IsAdmissibleCharacterTriple S.addChar S.mulChar S.normModulus
section SchrodingerLeviAndDual
variable {n m : ℕ} {E : Type u} [CommRing E]
private theorem normModulus_det_pos {μ : E → ℝ} (hμ : IsPositiveNormModulus μ) (a : GL (Fin m) E) :
    0 < μ (Matrix.det a.val) := hμ.2.2 (Matrix.GeneralLinearGroup.det a)
private theorem normModulus_det_mul {μ : E → ℝ} (hμ : IsPositiveNormModulus μ) (a₁ a₂ : GL (Fin m)
    E) : μ (Matrix.det (a₁ * a₂).val) = μ (Matrix.det a₁.val) * μ (Matrix.det a₂.val) := by
  have hdet : ∀ g : GL (Fin m) E,
      Matrix.det g.val = ((Matrix.GeneralLinearGroup.det g : Eˣ) : E) := fun _ ↦ rfl
  rw [hdet (a₁ * a₂), map_mul, hμ.2.1, ← hdet a₁, ← hdet a₂]
private theorem mulChar_det_mul {χ : E → ℂ} (hχ : IsUnitaryUnitChar χ) (a₁ a₂ : GL (Fin m) E) : χ
    (Matrix.det (a₁ * a₂).val) = χ (Matrix.det a₁.val) * χ (Matrix.det a₂.val) := by
  have hdet : ∀ g : GL (Fin m) E,
      Matrix.det g.val = ((Matrix.GeneralLinearGroup.det g : Eˣ) : E) := fun _ ↦ rfl
  rw [hdet (a₁ * a₂), map_mul, hχ.2.1, ← hdet a₁, ← hdet a₂]
private theorem norm_mulChar_det {χ : E → ℂ} (hχ : IsUnitaryUnitChar χ) (a : GL (Fin m) E) : ‖χ
    (Matrix.det a.val)‖ = 1 := hχ.2.2 (Matrix.GeneralLinearGroup.det a)
private theorem mulChar_det_ne_zero {χ : E → ℂ} (hχ : IsUnitaryUnitChar χ) (a : GL (Fin m) E) : χ
    (Matrix.det a.val) ≠ 0 := by
  have hu : ‖χ (Matrix.det a.val)‖ = 1 := norm_mulChar_det hχ a
  intro hzero
  rw [hzero, norm_zero] at hu
  exact zero_ne_one hu
/-- Siegel Levi operator $(\omega(m(a))\varphi)(x) = \chi(\det a) |\det a|_E^{n/2} \varphi(x a)$. -/
noncomputable def siegelLeviAction (S : SchrodingerRealization n m E) (a : GL (Fin m) E) (φ :
    Matrix (Fin n) (Fin m) E → ℂ) (x : Matrix (Fin n) (Fin m) E) : ℂ := S.mulChar (Matrix.det
    a.val) * (((S.normModulus (Matrix.det a.val)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * φ (x * a.val)
/-- Pointwise evaluation formula for `siegelLeviAction`. -/
@[scoped simp] theorem siegelLeviAction_apply (S : SchrodingerRealization n m E) (a : GL (Fin m) E)
    (φ : Matrix (Fin n) (Fin m) E → ℂ) (x : Matrix (Fin n) (Fin m) E) : siegelLeviAction S a φ x =
    S.mulChar (Matrix.det a.val) * (((S.normModulus (Matrix.det a.val)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
    φ (x * a.val) := rfl
/-- Identity law $\omega(m(1))\varphi = \varphi$ for `siegelLeviAction`. -/
theorem siegelLeviAction_one {S : SchrodingerRealization n m E} (hχ : IsUnitaryUnitChar S.mulChar)
    (hμ : IsPositiveNormModulus S.normModulus) (φ : Matrix (Fin n) (Fin m) E → ℂ) :
    siegelLeviAction S 1 φ = φ := funext fun x ↦ by simp [siegelLeviAction, hχ.1, hμ.1]
/-- Group multiplicativity $\omega(m(a_1 a_2))\varphi = \omega(m(a_1))(\omega(m(a_2))\varphi)$. -/
theorem siegelLeviAction_mul {S : SchrodingerRealization n m E} (hχ : IsUnitaryUnitChar S.mulChar)
    (hμ : IsPositiveNormModulus S.normModulus) (a₁ a₂ : GL (Fin m) E) (φ : Matrix (Fin n) (Fin m) E
    → ℂ) : siegelLeviAction S (a₁ * a₂) φ = siegelLeviAction S a₁ (siegelLeviAction S a₂ φ) := by
  ext x
  rw [siegelLeviAction_apply, siegelLeviAction_apply, siegelLeviAction_apply,
    mulChar_det_mul hχ a₁ a₂, normModulus_det_mul hμ a₁ a₂,
    Real.mul_rpow (le_of_lt (normModulus_det_pos hμ a₁)) (le_of_lt (normModulus_det_pos hμ a₂)),
    Complex.ofReal_mul, Units.val_mul, Matrix.mul_assoc]
  ring
/-- Haar $L^2$ norm-square preservation for `siegelLeviAction` under the local-field Jacobian
scaling law $\int f(x a)\,d\mu = |\det a|_E^{-n} \int f(x)\,d\mu$. -/
theorem integral_norm_sq_siegelLeviAction {S : SchrodingerRealization n m E} (hχ :
    IsUnitaryUnitChar S.mulChar) (hμ : IsPositiveNormModulus S.normModulus) (a : GL (Fin m) E) (J :
    (Matrix (Fin n) (Fin m) E → ℝ) → ℝ) (hJ_smul : ∀ (c : ℝ) (f : Matrix (Fin n) (Fin m) E → ℝ), J
    (fun x ↦ c * f x) = c * J f) (hJ_jacobian : ∀ f : Matrix (Fin n) (Fin m) E → ℝ, J (fun x ↦ f (x
    * a.val)) = ((S.normModulus (Matrix.det a.val)) ^ (-(n : ℝ))) * J f) (φ : Matrix (Fin n) (Fin
    m) E → ℂ) : J (fun x ↦ ‖siegelLeviAction S a φ x‖ ^ 2) = J (fun x ↦ ‖φ x‖ ^ 2) := by
  have hpos : 0 < S.normModulus (Matrix.det a.val) := normModulus_det_pos hμ a
  have hnn : 0 ≤ S.normModulus (Matrix.det a.val) := le_of_lt hpos
  have hpt : (fun x ↦ ‖siegelLeviAction S a φ x‖ ^ 2) = fun x ↦ ((S.normModulus (Matrix.det a.val))
      ^ (n : ℝ)) * ‖φ (x * a.val)‖ ^ 2 := by
    ext x
    rw [siegelLeviAction_apply, norm_mul, norm_mul, norm_mulChar_det hχ a,
      one_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hnn ((n : ℝ) / 2)), mul_pow,
      ← Real.rpow_natCast ((S.normModulus (Matrix.det a.val)) ^ ((n : ℝ) / 2)) 2,
      ← Real.rpow_mul hnn]
    have hexp : (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) := by norm_num
    rw [hexp]
  rw [hpt, hJ_smul, hJ_jacobian (fun y ↦ ‖φ y‖ ^ 2), ← mul_assoc, ← Real.rpow_add hpos,
    add_neg_cancel, Real.rpow_zero, one_mul]
/-- Finite-space $L^2$ inner-product preservation for `siegelLeviAction` when $|\det a|_E = 1$. -/
theorem inner_siegelLeviAction_eq [Fintype E] {S : SchrodingerRealization n m E} (hχ :
    IsUnitaryUnitChar S.mulChar) (a : GL (Fin m) E) (ha_mod : S.normModulus (Matrix.det a.val) = 1)
    (φ₁ φ₂ : EuclideanSpace ℂ (Matrix (Fin n) (Fin m) E)) : ⟪WithLp.toLp 2 (siegelLeviAction S a
    φ₁), WithLp.toLp 2 (siegelLeviAction S a φ₂)⟫_ℂ = ⟪φ₁, φ₂⟫_ℂ := by
  have hnorm : S.mulChar (Matrix.det a.val) * (starRingEnd ℂ) (S.mulChar (Matrix.det a.val)) = 1
      := by
    rw [Complex.mul_conj', norm_mulChar_det hχ a, Complex.ofReal_one, one_pow]
  simp only [PiLp.inner_apply, RCLike.inner_apply, siegelLeviAction_apply, ha_mod, Real.one_rpow,
    Complex.ofReal_one, mul_one]
  have hterm : ∀ x : Matrix (Fin n) (Fin m) E,
      (S.mulChar (Matrix.det a.val) * φ₂ (mulRightGLEquiv a x)) *
        (starRingEnd ℂ) (S.mulChar (Matrix.det a.val) * φ₁ (mulRightGLEquiv a x)) =
      φ₂ (mulRightGLEquiv a x) * (starRingEnd ℂ) (φ₁ (mulRightGLEquiv a x)) := fun x ↦ by
    rw [map_mul]
    linear_combination φ₂ (mulRightGLEquiv a x) * (starRingEnd ℂ) (φ₁ (mulRightGLEquiv a x)) * hnorm
  change ∑ x : Matrix (Fin n) (Fin m) E, (S.mulChar (Matrix.det a.val) * φ₂ (mulRightGLEquiv a x))
      * (starRingEnd ℂ) (S.mulChar (Matrix.det a.val) * φ₁ (mulRightGLEquiv a x)) =
    ∑ y : Matrix (Fin n) (Fin m) E, φ₂ y * (starRingEnd ℂ) (φ₁ y)
  simp_rw [hterm]
  exact Equiv.sum_comp (mulRightGLEquiv a) (fun y ↦ φ₂ y * (starRingEnd ℂ) (φ₁ y))
/-- Dual-pair $U(V)$ action $(\omega(h)\varphi)(x) = \varphi(h^{-1} x)$. -/
def unitaryDualAction (h : GL (Fin n) E) (φ : Matrix (Fin n) (Fin m) E → ℂ) (x : Matrix (Fin n)
    (Fin m) E) : ℂ := φ ((h⁻¹).val * x)
/-- Pointwise evaluation formula for `unitaryDualAction`. -/
@[scoped simp] theorem unitaryDualAction_apply (h : GL (Fin n) E) (φ : Matrix (Fin n) (Fin m) E →
    ℂ) (x : Matrix (Fin n) (Fin m) E) : unitaryDualAction h φ x = φ ((h⁻¹).val * x) := rfl
/-- Identity law $\omega(1)\varphi = \varphi$ for `unitaryDualAction`. -/
@[scoped simp] theorem unitaryDualAction_one (φ : Matrix (Fin n) (Fin m) E → ℂ) : unitaryDualAction
    (1 : GL (Fin n) E) φ = φ := funext fun x ↦ by simp [unitaryDualAction]
/-- Group homomorphism law $\omega(h_1 h_2)\varphi = \omega(h_1)(\omega(h_2)\varphi)$. -/
theorem unitaryDualAction_mul (h₁ h₂ : GL (Fin n) E) (φ : Matrix (Fin n) (Fin m) E → ℂ) :
    unitaryDualAction (h₁ * h₂) φ = unitaryDualAction h₁ (unitaryDualAction h₂ φ) := funext fun x ↦
    by simp only [unitaryDualAction_apply, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
/-- Commutation $\omega(h) \circ \omega(m(a)) = \omega(m(a)) \circ \omega(h)$. -/
theorem unitaryDualAction_comm_siegelLevi (S : SchrodingerRealization n m E) (h : GL (Fin n) E) (a
    : GL (Fin m) E) (φ : Matrix (Fin n) (Fin m) E → ℂ) : unitaryDualAction h (siegelLeviAction S a
    φ) = siegelLeviAction S a (unitaryDualAction h φ) := funext fun x ↦ by simp only
    [unitaryDualAction_apply, siegelLeviAction_apply, Matrix.mul_assoc]
end SchrodingerLeviAndDual
section SchrodingerUnipotentAndCommutant
variable {n m : ℕ} {E : Type u} [CommRing E] [StarRing E]
/-- Hermitian unipotent operator $(\omega(n(b))\varphi)(x) = \psi(\mathrm{tr}(b \langle x, x
\rangle_H)) \varphi(x)$. -/
def hermitianUnipotentAction (S : SchrodingerRealization n m E) (b : Matrix (Fin m) (Fin m) E) (φ :
    Matrix (Fin n) (Fin m) E → ℂ) (x : Matrix (Fin n) (Fin m) E) : ℂ := S.addChar (Matrix.trace (b
    * hermitianMoment S.gramMatrix x)) * φ x
/-- Pointwise evaluation formula for `hermitianUnipotentAction`. -/
@[scoped simp] theorem hermitianUnipotentAction_apply (S : SchrodingerRealization n m E) (b :
    Matrix (Fin m) (Fin m) E) (φ : Matrix (Fin n) (Fin m) E → ℂ) (x : Matrix (Fin n) (Fin m) E) :
    hermitianUnipotentAction S b φ x = S.addChar (Matrix.trace (b * hermitianMoment S.gramMatrix
    x)) * φ x := rfl
/-- Zero law $\omega(n(0))\varphi = \varphi$ for `hermitianUnipotentAction`. -/
theorem hermitianUnipotentAction_zero {S : SchrodingerRealization n m E} (hψ :
    IsUnitaryOnFixedAddChar S.addChar) (φ : Matrix (Fin n) (Fin m) E → ℂ) :
    hermitianUnipotentAction S 0 φ = φ := funext fun x ↦ by simp [hermitianUnipotentAction, hψ.1]
/-- Additive homomorphism $\omega(n(b_1 + b_2))\varphi = \omega(n(b_1))(\omega(n(b_2))\varphi)$. -/
theorem hermitianUnipotentAction_add {S : SchrodingerRealization n m E} (hψ :
    IsUnitaryOnFixedAddChar S.addChar) (b₁ b₂ : Matrix (Fin m) (Fin m) E) (φ : Matrix (Fin n) (Fin
    m) E → ℂ) : hermitianUnipotentAction S (b₁ + b₂) φ = hermitianUnipotentAction S b₁
    (hermitianUnipotentAction S b₂ φ) := by
  ext x
  rw [hermitianUnipotentAction_apply, hermitianUnipotentAction_apply,
    hermitianUnipotentAction_apply, Matrix.add_mul, Matrix.trace_add, hψ.2.1]
  ring
/-- Pointwise norm preservation $\|(\omega(n(b))\varphi)(x)\| = \|\varphi(x)\|$ for Hermitian $H,
b$. -/
theorem norm_hermitianUnipotentAction_apply {S : SchrodingerRealization n m E} (hH :
    S.gramMatrix.IsHermitian) (hψ : IsUnitaryOnFixedAddChar S.addChar) {b : Matrix (Fin m) (Fin m)
    E} (hb : b.IsHermitian) (φ : Matrix (Fin n) (Fin m) E → ℂ) (x : Matrix (Fin n) (Fin m) E) :
    ‖hermitianUnipotentAction S b φ x‖ = ‖φ x‖ := by
  rw [hermitianUnipotentAction_apply, norm_mul,
    hψ.2.2 _ (star_trace_mul_hermitianMoment hH hb x), one_mul]
/-- Parabolic conjugation $\omega(m(a)) \circ \omega(n(b)) \circ \omega(m(a^{-1})) = \omega(n(a b
a^*))$. -/
theorem siegelLevi_conj_hermitianUnipotent {S : SchrodingerRealization n m E} (hχ :
    IsUnitaryUnitChar S.mulChar) (hμ : IsPositiveNormModulus S.normModulus) (a : GL (Fin m) E) (b :
    Matrix (Fin m) (Fin m) E) (φ : Matrix (Fin n) (Fin m) E → ℂ) : siegelLeviAction S a
    (hermitianUnipotentAction S b (siegelLeviAction S a⁻¹ φ)) = hermitianUnipotentAction S (a.val *
    b * a.valᴴ) φ := by
  have hcancel : siegelLeviAction S a (siegelLeviAction S a⁻¹ φ) = φ := by
    rw [← siegelLeviAction_mul hχ hμ a a⁻¹, mul_inv_cancel, siegelLeviAction_one hχ hμ]
  ext x
  have hpull : siegelLeviAction S a (hermitianUnipotentAction S b (siegelLeviAction S a⁻¹ φ)) x =
      S.addChar (Matrix.trace (b * hermitianMoment S.gramMatrix (x * a.val))) * siegelLeviAction S
      a (siegelLeviAction S a⁻¹ φ) x := by
    simp only [siegelLeviAction_apply, hermitianUnipotentAction_apply]
    ring
  have htr : Matrix.trace (b * hermitianMoment S.gramMatrix (x * a.val)) = Matrix.trace ((a.val * b
      * a.valᴴ) * hermitianMoment S.gramMatrix x) := by
    rw [hermitianMoment_mul_right]
    have ha₁ : b * (a.valᴴ * hermitianMoment S.gramMatrix x * a.val) =
        (b * a.valᴴ * hermitianMoment S.gramMatrix x) * a.val := by simp only [Matrix.mul_assoc]
    rw [ha₁, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hpull, hcancel, htr, hermitianUnipotentAction_apply]
/-- Dual conjugation $\omega(m((a^*)^{-1})) \circ \omega(n(b)) \circ \omega(m(a^*)) =
\omega(n((a^*)^{-1} b a^{-1}))$. -/
theorem siegelLevi_inv_conj_hermitianUnipotent {S : SchrodingerRealization n m E} (hχ
    : IsUnitaryUnitChar S.mulChar) (hμ : IsPositiveNormModulus S.normModulus) (aStar : GL (Fin m)
    E) (b : Matrix (Fin m) (Fin m) E) (φ : Matrix (Fin n) (Fin m) E → ℂ) : siegelLeviAction S
    aStar⁻¹ (hermitianUnipotentAction S b (siegelLeviAction S aStar φ)) = hermitianUnipotentAction
    S ((aStar⁻¹).val * b * (aStar⁻¹).valᴴ) φ := by
  simpa using siegelLevi_conj_hermitianUnipotent hχ hμ aStar⁻¹ b φ
/-- Combined Siegel parabolic operator $\omega(p(a, b)) = \omega(m(a)) \circ \omega(n(b))$. -/
noncomputable def siegelParabolicAction (S : SchrodingerRealization n m E) (a : GL (Fin m) E) (b :
    Matrix (Fin m) (Fin m) E) (φ : Matrix (Fin n) (Fin m) E → ℂ) : Matrix (Fin n) (Fin m) E → ℂ :=
    siegelLeviAction S a (hermitianUnipotentAction S b φ)
/-- Exact semidirect homomorphism law on the Siegel parabolic subgroup $P_m = M_m \ltimes N_m$. -/
theorem siegelParabolicAction_mul {S : SchrodingerRealization n m E} (hψ : IsUnitaryOnFixedAddChar
    S.addChar) (hχ : IsUnitaryUnitChar S.mulChar) (hμ : IsPositiveNormModulus S.normModulus) (a₁ a₂
    : GL (Fin m) E) (b₁ b₂ : Matrix (Fin m) (Fin m) E) (φ : Matrix (Fin n) (Fin m) E → ℂ) :
    siegelParabolicAction S a₁ b₁ (siegelParabolicAction S a₂ b₂ φ) = siegelParabolicAction S (a₁ *
    a₂) ((a₂⁻¹).val * b₁ * (a₂⁻¹).valᴴ + b₂) φ := by
  rw [siegelParabolicAction, siegelParabolicAction, siegelParabolicAction]
  have hinsert : hermitianUnipotentAction S b₁ (siegelLeviAction S a₂ (hermitianUnipotentAction S
      b₂ φ)) = siegelLeviAction S a₂ (siegelLeviAction S a₂⁻¹ (hermitianUnipotentAction S b₁
      (siegelLeviAction S a₂ (hermitianUnipotentAction S b₂ φ)))) := by
    rw [← siegelLeviAction_mul hχ hμ a₂ a₂⁻¹, mul_inv_cancel, siegelLeviAction_one hχ hμ]
  rw [hinsert, ← siegelLeviAction_mul hχ hμ a₁ a₂]
  congr 1
  rw [siegelLevi_inv_conj_hermitianUnipotent hχ hμ a₂ b₁
    (hermitianUnipotentAction S b₂ φ), ← hermitianUnipotentAction_add hψ]
/-- Finite-space $L^2$ inner-product preservation for `hermitianUnipotentAction`. -/
theorem inner_hermitianUnipotentAction_eq [Fintype E] {S : SchrodingerRealization n m E} (hH :
    S.gramMatrix.IsHermitian) (hψ : IsUnitaryOnFixedAddChar S.addChar) {b : Matrix (Fin m) (Fin m)
    E} (hb : b.IsHermitian) (φ₁ φ₂ : EuclideanSpace ℂ (Matrix (Fin n) (Fin m) E)) : ⟪WithLp.toLp 2
    (hermitianUnipotentAction S b φ₁), WithLp.toLp 2 (hermitianUnipotentAction S b φ₂)⟫_ℂ = ⟪φ₁,
    φ₂⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, hermitianUnipotentAction_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hunit : S.addChar (Matrix.trace (b * hermitianMoment S.gramMatrix x)) * (starRingEnd ℂ)
      (S.addChar (Matrix.trace (b * hermitianMoment S.gramMatrix x))) = 1 := by
    rw [Complex.mul_conj', hψ.2.2 _ (star_trace_mul_hermitianMoment hH hb x),
      Complex.ofReal_one, one_pow]
  rw [map_mul]
  linear_combination φ₂.ofLp x * (starRingEnd ℂ) (φ₁.ofLp x) * hunit
/-- Commutation $\omega(h) \circ \omega(n(b)) = \omega(n(b)) \circ \omega(h)$ for $h \in U(V, H)$.
-/
theorem unitaryDualAction_comm_unipotent (S : SchrodingerRealization n m E) {h : GL (Fin
    n) E} (hh : IsGramUnitary S.gramMatrix h.val) (b : Matrix (Fin m) (Fin m) E) (φ : Matrix (Fin
    n) (Fin m) E → ℂ) : unitaryDualAction h (hermitianUnipotentAction S b φ) =
    hermitianUnipotentAction S b (unitaryDualAction h φ) := by
  ext x
  simp only [unitaryDualAction_apply, hermitianUnipotentAction_apply,
    hermitianMoment_unitary_inv_mul hh x]
/-- Commutation $\omega(h) \circ \omega(p(a, b)) = \omega(p(a, b)) \circ \omega(h)$ on $P_m$. -/
theorem unitaryDualAction_comm_siegelParabolic (S : SchrodingerRealization n m E) {h : GL (Fin n)
    E} (hh : IsGramUnitary S.gramMatrix h.val) (a : GL (Fin m) E) (b : Matrix (Fin m) (Fin m) E) (φ
    : Matrix (Fin n) (Fin m) E → ℂ) : unitaryDualAction h (siegelParabolicAction S a b φ) =
    siegelParabolicAction S a b (unitaryDualAction h φ) := by
  rw [siegelParabolicAction, siegelParabolicAction, unitaryDualAction_comm_siegelLevi,
    unitaryDualAction_comm_unipotent S hh b φ]
/-- Symplectic Weyl Fourier inversion operator $w_m$ over a finite involutive ring $E$. -/
def weylFourierOperator [Fintype E] (S : SchrodingerRealization n m E) (γ : ℂ) (φ : Matrix (Fin n)
    (Fin m) E → ℂ) (x : Matrix (Fin n) (Fin m) E) : ℂ := γ * ∑ y : Matrix (Fin n) (Fin m) E,
    S.addChar (Matrix.trace (hermitianPairing S.gramMatrix x y + hermitianPairing S.gramMatrix y
    x)) * φ y
/-- Commutation $\omega(h) \circ w_m = w_m \circ \omega(h)$ between $U(V, H)$ and $w_m$. -/
theorem unitaryDualAction_comm_weylFourier [Fintype E] (S : SchrodingerRealization n m E)
    (γ : ℂ) {h : GL (Fin n) E} (hh : IsGramUnitary S.gramMatrix h.val) (φ : Matrix (Fin n) (Fin m)
    E → ℂ) : unitaryDualAction h (weylFourierOperator S γ φ) = weylFourierOperator S γ
    (unitaryDualAction h φ) := by
  ext x
  simp only [unitaryDualAction_apply, weylFourierOperator]
  congr 1
  rw [← Equiv.sum_comp (mulLeftGLEquiv h) (fun y ↦
    S.addChar (Matrix.trace (hermitianPairing S.gramMatrix x y +
      hermitianPairing S.gramMatrix y x)) * φ ((h⁻¹).val * y))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [mulLeftGLEquiv_apply]
  have hz : (h⁻¹).val * (h.val * z) = z := by rw [← Matrix.mul_assoc, gl_inv_mul h, Matrix.one_mul]
  have hp₂ : hermitianPairing S.gramMatrix (h.val * z) x = hermitianPairing S.gramMatrix z
      ((h⁻¹).val * x) := by
    have hsym := hermitianPairing_mul_unitary (isGramUnitary_inv hh) z x
    rw [inv_inv] at hsym
    exact hsym.symm
  rw [hz, hermitianPairing_mul_unitary hh x z, hp₂]
end SchrodingerUnipotentAndCommutant
/-! ### Part 3: Mixed-Polarization Partial Fourier Intertwiner, Fock Vacuum, and Lattice Vectors -/
/-- Split indefinite Hermitian polarization of signature $(p, q)$ ($p + q \ge 2$) and rank $m \ge
1$. -/
structure IndefinitePolarization (p q m : ℕ) (E : Type u) : Type u where
  /-- Positive-definite block Gram matrix $H_+ \in M_p(E)$ on $V_+$. -/
  posGram : Matrix (Fin p) (Fin p) E
  /-- Positive-definite block Gram matrix $H_- \in M_q(E)$ on $-V_-$. -/
  negGram : Matrix (Fin q) (Fin q) E
  /-- Additive character $\psi_E : E \to \mathbb{C}$. -/
  addChar : E → ℂ
  /-- Splitting multiplicative character $\chi : E \to \mathbb{C}$. -/
  mulChar : E → ℂ
  /-- Local field norm modulus $|\cdot|_E : E \to \mathbb{R}$. -/
  normModulus : E → ℝ
section MixedPolarization
variable {p q m : ℕ} {E : Type u} [CommRing E] [StarRing E]
/-- Admissibility predicate for an `IndefinitePolarization` ($p + q \ge 2, m \ge 1$). -/
def IsAdmissiblePolarization (P : IndefinitePolarization p q m E) : Prop := 2 ≤ p + q ∧ 1 ≤ m ∧
    P.posGram.IsHermitian ∧ P.negGram.IsHermitian ∧ IsAdmissibleCharacterTriple P.addChar P.mulChar
    P.normModulus
/-- Block-diagonal indefinite Gram matrix $\mathrm{diag}(H_+, -H_-)$ on $E^p \oplus E^q$. -/
def indefiniteBlockGram (P : IndefinitePolarization p q m E) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin
    q) E := Matrix.fromBlocks P.posGram 0 0 (-P.negGram)
/-- Row-sum combination of $(x_+, x_-) \in M_{p \times m}(E) \times M_{q \times m}(E)$. -/
def splitRowCombine {R : Type u} (xPos : Matrix (Fin p) (Fin m) R) (xNeg : Matrix (Fin q) (Fin m)
    R) : Matrix (Fin p ⊕ Fin q) (Fin m) R := Matrix.of fun i j ↦ Sum.elim (fun i₁ ↦ xPos i₁ j) (fun
    i₂ ↦ xNeg i₂ j) i
private theorem splitRowCombine_conjTranspose_mul_gram (P : IndefinitePolarization p q m E) (xPos :
    Matrix (Fin p) (Fin m) E) (xNeg : Matrix (Fin q) (Fin m) E) : (splitRowCombine xPos xNeg)ᴴ *
    indefiniteBlockGram P = Matrix.of fun j i ↦ Sum.elim (fun i₁ ↦ (xPosᴴ * P.posGram) j i₁) (fun
    i₂ ↦ -((xNegᴴ * P.negGram) j i₂)) i := by
  ext j i
  cases i with
  | inl i₁ =>
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [indefiniteBlockGram, splitRowCombine, Matrix.mul_apply]
  | inr i₂ =>
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [indefiniteBlockGram, splitRowCombine, Matrix.mul_apply]
/-- Split moment identity $\langle (x_+, x_-), (x_+, x_-) \rangle = x_+^* H_+ x_+ - x_-^* H_- x_-$.
-/
theorem splitRowCombine_moment_eq (P : IndefinitePolarization p q m E) (xPos : Matrix (Fin p) (Fin
    m) E) (xNeg : Matrix (Fin q) (Fin m) E) : (splitRowCombine xPos xNeg)ᴴ * indefiniteBlockGram P
    * splitRowCombine xPos xNeg = hermitianMoment P.posGram xPos - hermitianMoment P.negGram xNeg
    := by
  rw [splitRowCombine_conjTranspose_mul_gram]
  ext j₁ j₂
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [splitRowCombine, hermitianMoment, Matrix.mul_apply, sub_eq_add_neg]
/-- Negative-block Fourier phase kernel $\psi(\mathrm{tr}(\xi_-^* H_- x_- + x_-^* H_- \xi_-))$. -/
def fourierPhaseKernel (P : IndefinitePolarization p q m E) (xiNeg xNeg : Matrix (Fin q) (Fin m) E)
    : ℂ := P.addChar (Matrix.trace (hermitianPairing P.negGram xiNeg xNeg + hermitianPairing
    P.negGram xNeg xiNeg))
/-- Partial Fourier transform $\mathcal{F}_-$ along $x_- \in M_{q \times m}(E)$ into mixed
polarization. -/
def partialFourierTransform [Fintype E] (P : IndefinitePolarization p q m E) (c : ℂ) (φ : Matrix
    (Fin p) (Fin m) E → Matrix (Fin q) (Fin m) E → ℂ) (xPos : Matrix (Fin p) (Fin m) E) (xiNeg :
    Matrix (Fin q) (Fin m) E) : ℂ := c * ∑ xNeg : Matrix (Fin q) (Fin m) E, fourierPhaseKernel P
    xiNeg xNeg * φ xPos xNeg
/-- Inverse partial Fourier transform $\mathcal{F}_-^\dagger$ on $\xi_- \in M_{q \times m}(E)$. -/
def partialFourierInverse [Fintype E] (P : IndefinitePolarization p q m E) (c : ℂ) (Ψ : Matrix (Fin
    p) (Fin m) E → Matrix (Fin q) (Fin m) E → ℂ) (xPos : Matrix (Fin p) (Fin m) E) (xNeg : Matrix
    (Fin q) (Fin m) E) : ℂ := (starRingEnd ℂ) c * ∑ xiNeg : Matrix (Fin q) (Fin m) E, (starRingEnd
    ℂ) (fourierPhaseKernel P xiNeg xNeg) * Ψ xPos xiNeg
/-- Split block-unitary $U(V_+, H_+) \times U(V_-, H_-)$ action on functions of $(x_+, x_-)$. -/
def splitUnitaryAction (hPos : GL (Fin p) E) (hNeg : GL (Fin q) E) (φ : Matrix (Fin p) (Fin m) E →
    Matrix (Fin q) (Fin m) E → ℂ) (xPos : Matrix (Fin p) (Fin m) E) (xNeg : Matrix (Fin q) (Fin m)
    E) : ℂ := φ ((hPos⁻¹).val * xPos) ((hNeg⁻¹).val * xNeg)
/-- `partialFourierTransform` equivariance under $U(V_+, H_+) \times U(V_-, H_-)$. -/
theorem partialFourierTransform_comm_unitary [Fintype E] (P : IndefinitePolarization p q m E)
    (c : ℂ) (hPos : GL (Fin p) E) {hNeg : GL (Fin q) E} (hhNeg : IsGramUnitary P.negGram hNeg.val)
    (φ : Matrix (Fin p) (Fin m) E → Matrix (Fin q) (Fin m) E → ℂ) : partialFourierTransform P c
    (splitUnitaryAction hPos hNeg φ) = splitUnitaryAction hPos hNeg (partialFourierTransform P c φ)
    := by
  ext xPos xiNeg
  simp only [partialFourierTransform, splitUnitaryAction]
  congr 1
  rw [← Equiv.sum_comp (mulLeftGLEquiv hNeg) (fun y ↦
    fourierPhaseKernel P xiNeg y * φ ((hPos⁻¹).val * xPos) ((hNeg⁻¹).val * y))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [mulLeftGLEquiv_apply]
  have hz : (hNeg⁻¹).val * (hNeg.val * z) = z := by
    rw [← Matrix.mul_assoc, gl_inv_mul hNeg, Matrix.one_mul]
  have hp₂ : hermitianPairing P.negGram (hNeg.val * z) xiNeg = hermitianPairing P.negGram z
      ((hNeg⁻¹).val * xiNeg) := by
    have hsym := hermitianPairing_mul_unitary (isGramUnitary_inv hhNeg) z xiNeg
    rw [inv_inv] at hsym
    exact hsym.symm
  rw [fourierPhaseKernel, fourierPhaseKernel, hz, hermitianPairing_mul_unitary hhNeg xiNeg z, hp₂]
/-- Levi equivariance of `partialFourierTransform` taking $\xi_- \mapsto \xi_- (a^{-1})^*$. -/
theorem partialFourierTransform_siegelLevi [Fintype E] (P : IndefinitePolarization p q m E) (c : ℂ)
    (a : GL (Fin m) E) (φ : Matrix (Fin p) (Fin m) E → Matrix (Fin q) (Fin m) E → ℂ) (xPos : Matrix
    (Fin p) (Fin m) E) (xiNeg : Matrix (Fin q) (Fin m) E) : partialFourierTransform P c (fun yPos
    yNeg ↦ P.mulChar (Matrix.det a.val) * φ (yPos * a.val) (yNeg * a.val)) xPos xiNeg = P.mulChar
    (Matrix.det a.val) * partialFourierTransform P c φ (xPos * a.val) (xiNeg * (a⁻¹).valᴴ) := by
  simp only [partialFourierTransform]
  rw [← Equiv.sum_comp (mulRightGLEquiv a⁻¹) (fun yNeg ↦ fourierPhaseKernel P xiNeg yNeg *
    (P.mulChar (Matrix.det a.val) * φ (xPos * a.val) (yNeg * a.val)))]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [mulRightGLEquiv_apply]
  have hz : z * (a⁻¹).val * a.val = z := by rw [Matrix.mul_assoc, gl_inv_mul a, Matrix.mul_one]
  have htr₁ : Matrix.trace (hermitianPairing P.negGram xiNeg (z * (a⁻¹).val)) = Matrix.trace
      (hermitianPairing P.negGram (xiNeg * (a⁻¹).valᴴ) z) := by
    rw [hermitianPairing_mul_right, Matrix.trace_mul_comm, hermitianPairing_mul_left,
      Matrix.conjTranspose_conjTranspose]
  have htr₂ : Matrix.trace (hermitianPairing P.negGram (z * (a⁻¹).val) xiNeg) = Matrix.trace
      (hermitianPairing P.negGram z (xiNeg * (a⁻¹).valᴴ)) := by
    rw [hermitianPairing_mul_left, hermitianPairing_mul_right, Matrix.trace_mul_comm]
  simp only [fourierPhaseKernel, hz, Matrix.trace_add, htr₁, htr₂]
  ring
/-- Local-field Jacobian shift $(p + q)/2 - q = (p - q)/2$ in mixed polarization. -/
theorem mixedPolarizationModulus_rpow (p q : ℕ) {r : ℝ} (hr : 0 < r) : r ^ (((p : ℝ) + (q : ℝ)) /
    2) * r ^ (-(q : ℝ)) = r ^ (((p : ℝ) - (q : ℝ)) / 2) := by
  rw [← Real.rpow_add hr]
  congr 1
  ring
private theorem fourierPhaseKernel_add_left {P : IndefinitePolarization p q m E} (hψ :
    IsUnitaryOnFixedAddChar P.addChar) (xi₁ xi₂ d : Matrix (Fin q) (Fin m) E) : fourierPhaseKernel
    P (xi₁ + xi₂) d = fourierPhaseKernel P xi₁ d * fourierPhaseKernel P xi₂ d := by
  have hmat : hermitianPairing P.negGram (xi₁ + xi₂) d + hermitianPairing P.negGram d (xi₁ + xi₂) =
      (hermitianPairing P.negGram xi₁ d + hermitianPairing P.negGram d xi₁) + (hermitianPairing
      P.negGram xi₂ d + hermitianPairing P.negGram d xi₂) := by
    simp only [hermitianPairing, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    exact add_add_add_comm _ _ _ _
  rw [fourierPhaseKernel, fourierPhaseKernel, fourierPhaseKernel, hmat, Matrix.trace_add, hψ.2.1]
private theorem conj_fourierPhaseKernel_mul {P : IndefinitePolarization p q m E} (hH :
    P.negGram.IsHermitian) (hψ : IsUnitaryOnFixedAddChar P.addChar) (xi y z : Matrix (Fin q) (Fin
    m) E) : (starRingEnd ℂ) (fourierPhaseKernel P xi y) * fourierPhaseKernel P xi z =
    fourierPhaseKernel P xi (z - y) := by
  let ty : E := Matrix.trace (hermitianPairing P.negGram xi y + hermitianPairing P.negGram y xi)
  have hty_star : star ty = ty := by
    dsimp only [ty]
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_add,
      hermitianPairing_conjTranspose hH xi y, hermitianPairing_conjTranspose hH y xi, add_comm]
  have hnorm : ‖P.addChar ty‖ = 1 := hψ.2.2 ty hty_star
  have hne : P.addChar ty ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hconj : (starRingEnd ℂ) (P.addChar ty) = P.addChar (-ty) := by
    apply mul_left_cancel₀ hne
    rw [Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow, ← hψ.2.1, add_neg_cancel, hψ.1]
  have hsub : -ty + Matrix.trace (hermitianPairing P.negGram xi z + hermitianPairing P.negGram z
      xi) = Matrix.trace (hermitianPairing P.negGram xi (z - y) + hermitianPairing P.negGram (z -
      y) xi) := by
    dsimp only [ty]
    simp only [hermitianPairing, Matrix.mul_sub, Matrix.conjTranspose_sub, Matrix.sub_mul,
      Matrix.trace_add, Matrix.trace_sub]
    ring
  change (starRingEnd ℂ) (P.addChar ty) * _ = _
  rw [hconj, fourierPhaseKernel, fourierPhaseKernel, ← hψ.2.1, hsub]
private def singleEntryProbe (i : Fin q) (j : Fin m) (r : E) : Matrix (Fin q) (Fin m) E :=
    Matrix.of fun i' j' ↦ if i' = i ∧ j' = j then star r else 0
private theorem fourierPhaseKernel_singleEntryProbe {P : IndefinitePolarization p q m E} (hH :
    P.negGram.IsHermitian) (i : Fin q) (j : Fin m) (r : E) (d : Matrix (Fin q) (Fin m) E) :
    fourierPhaseKernel P (singleEntryProbe i j r) d = P.addChar (r * (P.negGram * d) i j + star (r
    * (P.negGram * d) i j)) := by
  have htrA : Matrix.trace (hermitianPairing P.negGram (singleEntryProbe i j r) d) = r * (P.negGram
      * d) i j := by
    rw [hermitianPairing, Matrix.mul_assoc, Matrix.trace]
    rw [Finset.sum_eq_single j]
    · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [singleEntryProbe]
      · intro i' _ hi'
        simp [singleEntryProbe, hi']
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · intro j' _ hj'
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      simp [singleEntryProbe, hj']
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [fourierPhaseKernel, ← hermitianPairing_conjTranspose hH (singleEntryProbe i j r) d,
    Matrix.trace_add, Matrix.trace_conjTranspose, htrA]
/-- Character-sum orthogonality of `fourierPhaseKernel` for invertible Hermitian $H_-$. -/
theorem fourierPhaseKernel_sum_orthogonality [Fintype E] [DecidableEq E] {P :
    IndefinitePolarization p q m E} (hH : P.negGram.IsHermitian) (hdet : IsUnit P.negGram.det) (hψ
    : IsUnitaryOnFixedAddChar P.addChar) (hnd : IsTraceNondegenerateAddChar P.addChar) (y z :
    Matrix (Fin q) (Fin m) E) : (∑ xi : Matrix (Fin q) (Fin m) E, (starRingEnd ℂ)
    (fourierPhaseKernel P xi y) * fourierPhaseKernel P xi z) = if y = z then ((Fintype.card (Matrix
    (Fin q) (Fin m) E) : ℕ) : ℂ) else 0 := by
  simp_rw [conj_fourierPhaseKernel_mul hH hψ _ y z]
  by_cases hyz : y = z
  · subst hyz
    simp [fourierPhaseKernel, hermitianPairing, hψ.1]
  · simp only [hyz, ↓reduceIte]
    let d : Matrix (Fin q) (Fin m) E := z - y
    have hd_ne : P.negGram * d ≠ 0 := by
      intro hzero
      have hd0 : d = 0 := by
        rw [← Matrix.nonsing_inv_mul_cancel_left P.negGram d hdet, hzero, Matrix.mul_zero]
      exact hyz (sub_eq_zero.mp hd0).symm
    have hex_entry : ∃ (i : Fin q) (j : Fin m), (P.negGram * d) i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hd_ne (Matrix.ext hall)
    rcases hex_entry with ⟨i, j, hij⟩
    have hex_r : ∃ r : E, P.addChar (r * (P.negGram * d) i j + star (r * (P.negGram * d) i j)) ≠ 1
        := by
      by_contra hall_r
      push Not at hall_r
      exact hij (hnd _ hall_r)
    rcases hex_r with ⟨r, hr⟩
    let xi₀ : Matrix (Fin q) (Fin m) E := singleEntryProbe i j r
    have hxi₀_ne : fourierPhaseKernel P xi₀ d ≠ 1 := by
      rw [fourierPhaseKernel_singleEntryProbe hH i j r d]
      exact hr
    let Ssum : ℂ := ∑ xi : Matrix (Fin q) (Fin m) E, fourierPhaseKernel P xi d
    have hshift : Ssum = Ssum * fourierPhaseKernel P xi₀ d := by
      dsimp only [Ssum]
      nth_rw 1 [← Equiv.sum_comp (Equiv.addRight xi₀) (fun xi ↦ fourierPhaseKernel P xi d)]
      change (∑ xi : Matrix (Fin q) (Fin m) E, fourierPhaseKernel P (xi + xi₀) d) = _
      simp only [fourierPhaseKernel_add_left hψ, ← Finset.sum_mul]
    have hzero_mul : (1 - fourierPhaseKernel P xi₀ d) * Ssum = 0 := by linear_combination hshift
    rcases mul_eq_zero.mp hzero_mul with h1 | hs
    · exact absurd ( sub_eq_zero.mp h1 ).symm hxi₀_ne
    · exact hs
private theorem fourierPhaseKernel_weighted_sum [Fintype E] [DecidableEq E] {P :
    IndefinitePolarization p q m E} (hH : P.negGram.IsHermitian) (hdet : IsUnit P.negGram.det) (hψ
    : IsUnitaryOnFixedAddChar P.addChar) (hnd : IsTraceNondegenerateAddChar P.addChar) {c : ℂ} (hc
    : (starRingEnd ℂ) c * c * ((Fintype.card (Matrix (Fin q) (Fin m) E) : ℕ) : ℂ) = 1) (y z :
    Matrix (Fin q) (Fin m) E) (w : ℂ) : (∑ xi : Matrix (Fin q) (Fin m) E, ((starRingEnd ℂ) c * c) *
    ((starRingEnd ℂ) (fourierPhaseKernel P xi y) * fourierPhaseKernel P xi z) * w) = if y = z then
    w else 0 := by
  rw [← Finset.sum_mul, ← Finset.mul_sum, fourierPhaseKernel_sum_orthogonality hH hdet hψ hnd y z]
  by_cases hyz : y = z
  · subst hyz
    simp [hc]
  · simp [hyz]
/-- Fourier inversion $\mathcal{F}_-^\dagger \circ \mathcal{F}_- = \mathrm{id}$ when $\bar{c} c
|E|^{q m} = 1$. -/
theorem partialFourierInverse_comp [Fintype E] {P : IndefinitePolarization p q m E} (hH :
    P.negGram.IsHermitian) (hdet : IsUnit P.negGram.det) (hψ : IsUnitaryOnFixedAddChar P.addChar)
    (hnd : IsTraceNondegenerateAddChar P.addChar) {c : ℂ} (hc : (starRingEnd ℂ) c * c *
    ((Fintype.card (Matrix (Fin q) (Fin m) E) : ℕ) : ℂ) = 1) (φ : Matrix (Fin p) (Fin m) E → Matrix
    (Fin q) (Fin m) E → ℂ) : partialFourierInverse P c (partialFourierTransform P c φ) = φ := by
  classical
  ext xPos xNeg
  simp only [partialFourierInverse, partialFourierTransform]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ z : Matrix (Fin q) (Fin m) E,
      (∑ xi : Matrix (Fin q) (Fin m) E, (starRingEnd ℂ) c *
        ((starRingEnd ℂ) (fourierPhaseKernel P xi xNeg) *
          (c * (fourierPhaseKernel P xi z * φ xPos z)))) =
      if xNeg = z then φ xPos z else 0 := fun z ↦ by
    rw [← fourierPhaseKernel_weighted_sum hH hdet hψ hnd hc xNeg z (φ xPos z)]
    exact Finset.sum_congr rfl fun xi _ ↦ by ring
  simp_rw [hinner]
  simp
/-- Plancherel inner-product identity for `partialFourierTransform` when $\bar{c} c |E|^{q m} = 1$.
-/
theorem partialFourierTransform_inner_eq [Fintype E] {P : IndefinitePolarization p q m E} (hH :
    P.negGram.IsHermitian) (hdet : IsUnit P.negGram.det) (hψ : IsUnitaryOnFixedAddChar P.addChar)
    (hnd : IsTraceNondegenerateAddChar P.addChar) {c : ℂ} (hc : (starRingEnd ℂ) c * c *
    ((Fintype.card (Matrix (Fin q) (Fin m) E) : ℕ) : ℂ) = 1) (φ₁ φ₂ : EuclideanSpace ℂ (Matrix (Fin
    p) (Fin m) E × Matrix (Fin q) (Fin m) E)) : ⟪WithLp.toLp 2 (fun xy : Matrix (Fin p) (Fin m) E ×
    Matrix (Fin q) (Fin m) E ↦ partialFourierTransform P c (fun u v ↦ φ₁ (u, v)) xy.1 xy.2),
    WithLp.toLp 2 (fun xy : Matrix (Fin p) (Fin m) E × Matrix (Fin q) (Fin m) E ↦
    partialFourierTransform P c (fun u v ↦ φ₂ (u, v)) xy.1 xy.2)⟫_ℂ = ⟪φ₁, φ₂⟫_ℂ := by
  classical
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xPos _ ↦ ?_
  simp only [partialFourierTransform, map_mul, map_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
  rw [Finset.sum_comm]
  have hsum : ∀ z₂ : Matrix (Fin q) (Fin m) E,
      (∑ xi : Matrix (Fin q) (Fin m) E,
        c * (fourierPhaseKernel P xi z₂ * φ₂.ofLp (xPos, z₂)) *
        ((starRingEnd ℂ) c * ((starRingEnd ℂ) (fourierPhaseKernel P xi z₁) *
          (starRingEnd ℂ) (φ₁.ofLp (xPos, z₁))))) =
      if z₁ = z₂ then φ₂.ofLp (xPos, z₂) * (starRingEnd ℂ) (φ₁.ofLp (xPos, z₁)) else 0 :=
    fun z₂ ↦ by
      rw [← fourierPhaseKernel_weighted_sum hH hdet hψ hnd hc z₁ z₂
        (φ₂.ofLp (xPos, z₂) * (starRingEnd ℂ) (φ₁.ofLp (xPos, z₁)))]
      exact Finset.sum_congr rfl fun xi _ ↦ by ring
  simp_rw [hsum]
  simp
end MixedPolarization
section FockAndLatticeVectors
variable {p q n m : ℕ}
/-- Fock–Bargmann Gaussian vacuum $\exp(-\pi (\mathrm{tr}(x_+^* H_+ x_+) + \mathrm{tr}(x_-^* H_-
x_-)))$. -/
noncomputable def fockGaussianVacuum (Hpos : Matrix (Fin p) (Fin p) ℂ) (Hneg : Matrix (Fin q) (Fin
    q) ℂ) (xPos : Matrix (Fin p) (Fin m) ℂ) (xNeg : Matrix (Fin q) (Fin m) ℂ) : ℂ := Complex.exp
    (-(Real.pi : ℂ) * (Matrix.trace (hermitianMoment Hpos xPos) + Matrix.trace (hermitianMoment
    Hneg xNeg)))
/-- Normalization $\varphi_{p,q}(0, 0) = 1$ of the Fock–Bargmann Gaussian vacuum at the origin. -/
@[scoped simp] theorem fockGaussianVacuum_zero (Hpos : Matrix (Fin p) (Fin p) ℂ)
    (Hneg : Matrix (Fin q) (Fin q) ℂ) : fockGaussianVacuum Hpos Hneg (0 : Matrix (Fin p) (Fin m) ℂ)
      (0 : Matrix (Fin q) (Fin m) ℂ) = 1 := by simp [fockGaussianVacuum]
/-- Pointwise nonvanishing of `fockGaussianVacuum` everywhere. -/
theorem fockGaussianVacuum_ne_zero (Hpos : Matrix (Fin p) (Fin p) ℂ) (Hneg : Matrix (Fin q) (Fin q)
    ℂ) (xPos : Matrix (Fin p) (Fin m) ℂ) (xNeg : Matrix (Fin q) (Fin m) ℂ) : fockGaussianVacuum
    Hpos Hneg xPos xNeg ≠ 0 := Complex.exp_ne_zero _
/-- Left $U(V_+, H_+) \times U(V_-, H_-)$ invariance of `fockGaussianVacuum`. -/
theorem fockGaussianVacuum_unitary_left {Hpos : Matrix (Fin p) (Fin p) ℂ} {Hneg : Matrix (Fin q)
    (Fin q) ℂ} {hPos : GL (Fin p) ℂ} {hNeg : GL (Fin q) ℂ} (hhPos : IsGramUnitary Hpos hPos.val)
    (hhNeg : IsGramUnitary Hneg hNeg.val) (xPos : Matrix (Fin p) (Fin m) ℂ) (xNeg : Matrix (Fin q)
    (Fin m) ℂ) : fockGaussianVacuum Hpos Hneg ((hPos⁻¹).val * xPos) ((hNeg⁻¹).val * xNeg) =
    fockGaussianVacuum Hpos Hneg xPos xNeg := by
  simp only [fockGaussianVacuum, hermitianMoment_unitary_inv_mul hhPos xPos,
    hermitianMoment_unitary_inv_mul hhNeg xNeg]
/-- Right $U(m)$ invariance $\varphi_{p,q}(x_+ k, x_- k) = \varphi_{p,q}(x_+, x_-)$. -/
theorem fockGaussianVacuum_unitary_right (Hpos : Matrix (Fin p) (Fin p) ℂ) (Hneg : Matrix (Fin q)
    (Fin q) ℂ) {k : Matrix (Fin m) (Fin m) ℂ} (hk : k ∈ Matrix.unitaryGroup (Fin m) ℂ) (xPos :
    Matrix (Fin p) (Fin m) ℂ) (xNeg : Matrix (Fin q) (Fin m) ℂ) : fockGaussianVacuum Hpos Hneg
    (xPos * k) (xNeg * k) = fockGaussianVacuum Hpos Hneg xPos xNeg := by
  have hk_mul : k * kᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hk
  have htr : ∀ {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) (x : Matrix (Fin r) (Fin m) ℂ),
      Matrix.trace (hermitianMoment H (x * k)) = Matrix.trace (hermitianMoment H x) := fun H x ↦ by
    rw [hermitianMoment_mul_right, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hk_mul,
      Matrix.one_mul]
  simp only [fockGaussianVacuum, htr Hpos xPos, htr Hneg xNeg]
/-- Fock determinant weight vector $(\det(z_+^* H_+ x_+))^d \varphi_{p,q}(x_+, x_-)$. -/
noncomputable def fockDeterminantVector (Hpos : Matrix (Fin p) (Fin p) ℂ) (Hneg : Matrix (Fin q)
    (Fin q) ℂ) (zPos : Matrix (Fin p) (Fin m) ℂ) (d : ℕ) (xPos : Matrix (Fin p) (Fin m) ℂ) (xNeg :
    Matrix (Fin q) (Fin m) ℂ) : ℂ := (Matrix.det (hermitianPairing Hpos zPos xPos)) ^ d *
    fockGaussianVacuum Hpos Hneg xPos xNeg
/-- At polynomial degree $d = 0$, `fockDeterminantVector` reduces to `fockGaussianVacuum`. -/
@[scoped simp] theorem fockDeterminantVector_zero_deg (Hpos : Matrix (Fin p) (Fin p) ℂ)
    (Hneg : Matrix (Fin q) (Fin q) ℂ) (zPos : Matrix (Fin p) (Fin m) ℂ) (xPos : Matrix (Fin p)
    (Fin m) ℂ) (xNeg : Matrix (Fin q) (Fin m) ℂ) : fockDeterminantVector Hpos Hneg zPos 0 xPos
    xNeg = fockGaussianVacuum Hpos Hneg xPos xNeg := by simp [fockDeterminantVector]
/-- Right $U(m)$ weight-$d$ equivariance $\varphi_{p,q,z_+,d}(x_+ k, x_- k) = (\det k)^d
\varphi_{p,q,z_+,d}(x_+, x_-)$. -/
theorem fockDeterminantVector_unitary_right (Hpos : Matrix (Fin p) (Fin p) ℂ) (Hneg : Matrix (Fin
    q) (Fin q) ℂ) (zPos : Matrix (Fin p) (Fin m) ℂ) (d : ℕ) {k : Matrix (Fin m) (Fin m) ℂ} (hk : k
    ∈ Matrix.unitaryGroup (Fin m) ℂ) (xPos : Matrix (Fin p) (Fin m) ℂ) (xNeg : Matrix (Fin q) (Fin
    m) ℂ) : fockDeterminantVector Hpos Hneg zPos d (xPos * k) (xNeg * k) = (Matrix.det k) ^ d *
    fockDeterminantVector Hpos Hneg zPos d xPos xNeg := by
  simp only [fockDeterminantVector, hermitianPairing_mul_right, Matrix.det_mul, mul_pow,
    fockGaussianVacuum_unitary_right Hpos Hneg hk xPos xNeg]
  ring
/-- Left $U(V_+, H_+) \times U(V_-, H_-)$ covariance shifting $z_+ \mapsto h_+ z_+$. -/
theorem fockDeterminantVector_unitary_left {Hpos : Matrix (Fin p) (Fin p) ℂ} {Hneg : Matrix (Fin q)
    (Fin q) ℂ} {hPos : GL (Fin p) ℂ} {hNeg : GL (Fin q) ℂ} (hhPos : IsGramUnitary Hpos hPos.val)
    (hhNeg : IsGramUnitary Hneg hNeg.val) (zPos : Matrix (Fin p) (Fin m) ℂ) (d : ℕ) (xPos : Matrix
    (Fin p) (Fin m) ℂ) (xNeg : Matrix (Fin q) (Fin m) ℂ) : fockDeterminantVector Hpos Hneg zPos d
    ((hPos⁻¹).val * xPos) ((hNeg⁻¹).val * xNeg) = fockDeterminantVector Hpos Hneg (hPos.val * zPos)
    d xPos xNeg := by
  have h := hermitianPairing_mul_unitary (isGramUnitary_inv hhPos) zPos xPos
  rw [inv_inv] at h
  simp only [fockDeterminantVector, h, fockGaussianVacuum_unitary_left hhPos hhNeg xPos xNeg]
/-- Diagonal compact torus matrix $\mathrm{diag}(e^{i \theta_j}) \in U(m)$. -/
noncomputable def compactTorusMatrix (θ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal
    fun j ↦ Complex.exp (Complex.I * (θ j : ℂ))
/-- Every `compactTorusMatrix θ` lies in `Matrix.unitaryGroup (Fin m) ℂ`. -/
theorem compactTorusMatrix_mem_unitaryGroup (θ : Fin m → ℝ) : compactTorusMatrix θ ∈
    Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, compactTorusMatrix,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  refine Matrix.ext fun i j ↦ (eq_or_ne i j).elim (fun h ↦ h ▸ ?_) (fun h ↦ by simp [h])
  simp only [Pi.star_apply, Complex.star_def, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
    ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  simp
/-- Determinant formula $\det(\mathrm{diag}(e^{i \theta_j})) = \exp(i \sum_j \theta_j)$. -/
theorem det_compactTorusMatrix (θ : Fin m → ℝ) : Matrix.det (compactTorusMatrix θ) = Complex.exp
    (Complex.I * ∑ j : Fin m, (θ j : ℂ)) := by
  rw [compactTorusMatrix, Matrix.det_diagonal, ← Complex.exp_sum, Finset.mul_sum]
/-- Maximal compact torus action on signature-$(p, q)$ Fock space of vacuum weight $(p - q) / 2$. -/
noncomputable def fockCompactTorusAction (p q : ℕ) (θ : Fin m → ℝ) (φ : Matrix (Fin p) (Fin m) ℂ →
    Matrix (Fin q) (Fin m) ℂ → ℂ) (xPos : Matrix (Fin p) (Fin m) ℂ) (xNeg : Matrix (Fin q) (Fin m)
    ℂ) : ℂ := Complex.exp (Complex.I * ((((p : ℝ) - (q : ℝ)) / 2 : ℝ) : ℂ) * ∑ j : Fin m, (θ j :
    ℂ)) * φ (xPos * compactTorusMatrix θ) (xNeg * compactTorusMatrix θ)
/-- Compact-torus eigencharacter of `fockGaussianVacuum` with vacuum weight $(p - q) / 2$. -/
theorem fockCompactTorusAction_vacuum (Hpos : Matrix (Fin p) (Fin p) ℂ) (Hneg : Matrix (Fin q) (Fin
    q) ℂ) (θ : Fin m → ℝ) (xPos : Matrix (Fin p) (Fin m) ℂ) (xNeg : Matrix (Fin q) (Fin m) ℂ) :
    fockCompactTorusAction p q θ (fockGaussianVacuum Hpos Hneg) xPos xNeg = Complex.exp (Complex.I
    * ((((p : ℝ) - (q : ℝ)) / 2 : ℝ) : ℂ) * ∑ j : Fin m, (θ j : ℂ)) * fockGaussianVacuum Hpos Hneg
    xPos xNeg := by
  rw [fockCompactTorusAction,
    fockGaussianVacuum_unitary_right Hpos Hneg (compactTorusMatrix_mem_unitaryGroup θ) xPos xNeg]
/-- Compact-torus eigencharacter of `fockDeterminantVector` of weight $(p - q) / 2 + d$. -/
theorem fockCompactTorusAction_detVector (Hpos : Matrix (Fin p) (Fin p) ℂ) (Hneg : Matrix
    (Fin q) (Fin q) ℂ) (zPos : Matrix (Fin p) (Fin m) ℂ) (d : ℕ) (θ : Fin m → ℝ) (xPos : Matrix
    (Fin p) (Fin m) ℂ) (xNeg : Matrix (Fin q) (Fin m) ℂ) : fockCompactTorusAction p q θ
    (fockDeterminantVector Hpos Hneg zPos d) xPos xNeg = Complex.exp (Complex.I * (((((p : ℝ) - (q
    : ℝ)) / 2 + (d : ℝ) : ℝ) : ℂ)) * ∑ j : Fin m, (θ j : ℂ)) * fockDeterminantVector Hpos Hneg zPos
    d xPos xNeg := by
  rw [fockCompactTorusAction, fockDeterminantVector_unitary_right Hpos Hneg zPos d
    (compactTorusMatrix_mem_unitaryGroup θ) xPos xNeg, det_compactTorusMatrix,
    ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
  exact congrArg (· * _) (congrArg Complex.exp (by push_cast
                                                   ring))
/-- Set of integral matrices $M_{n \times m}(\mathcal{O}_E)$ with entries in $\mathcal{O}_E$. -/
def integralMatrixLattice (n m : ℕ) {E : Type u} [CommRing E] (O_E : Subring E) : Set (Matrix (Fin
    n) (Fin m) E) := {x | ∀ (i : Fin n) (j : Fin m), x i j ∈ O_E}
/-- Self-dual lattice indicator Schwartz vector $\mathbf{1}_{L^m}$. -/
noncomputable def latticeIndicatorVector (n m : ℕ) {E : Type u} [CommRing E] (O_E : Subring E) :
    Matrix (Fin n) (Fin m) E → ℂ := Set.indicator (integralMatrixLattice n m O_E) (Function.const
    (Matrix (Fin n) (Fin m) E) (1 : ℂ))
/-- Spherical normalization $\mathbf{1}_{L^m}(0) = 1$ at the origin. -/
@[scoped simp] theorem latticeIndicatorVector_zero (n m : ℕ) {E : Type u} [CommRing E] (O_E :
    Subring E) : latticeIndicatorVector n m O_E 0 = 1 := by
  classical
  exact Set.indicator_of_mem (fun _ _ ↦ O_E.zero_mem) _
private theorem mul_left_mem_integralMatrixLattice {E : Type u} [CommRing E] {O_E : Subring E}
    {M : Matrix (Fin n) (Fin n) E} (hM : M ∈ integralMatrixLattice n n O_E)
    {x : Matrix (Fin n) (Fin m) E} (hx : x ∈ integralMatrixLattice n m O_E) :
    M * x ∈ integralMatrixLattice n m O_E := fun i j ↦ by
  simpa only [Matrix.mul_apply] using O_E.sum_mem fun k _ ↦ O_E.mul_mem (hM i k) (hx k j)
private theorem mul_right_mem_integralMatrixLattice {E : Type u} [CommRing E] {O_E : Subring E}
    {x : Matrix (Fin n) (Fin m) E} (hx : x ∈ integralMatrixLattice n m O_E)
    {A : Matrix (Fin m) (Fin m) E} (hA : A ∈ integralMatrixLattice m m O_E) :
    x * A ∈ integralMatrixLattice n m O_E := fun i j ↦ by
  simpa only [Matrix.mul_apply] using O_E.sum_mem fun k _ ↦ O_E.mul_mem (hx i k) (hA k j)
/-- Invariance of $\mathbf{1}_{L^m}$ under integral $h \in \mathrm{GL}_n(\mathcal{O}_E)$. -/
theorem unitaryDualAction_latticeIndicator {E : Type u} [CommRing E] (O_E : Subring E) {h :
    GL (Fin n) E} (hh : h.val ∈ integralMatrixLattice n n O_E) (hh_inv : (h⁻¹).val ∈
    integralMatrixLattice n n O_E) : unitaryDualAction h (latticeIndicatorVector n m O_E) =
    latticeIndicatorVector n m O_E := by
  classical
  ext x
  rw [unitaryDualAction_apply]
  have hiff : ((h⁻¹).val * x ∈ integralMatrixLattice n m O_E) ↔ x ∈ integralMatrixLattice n m O_E
      := by
    refine ⟨fun hmem ↦ ?_, mul_left_mem_integralMatrixLattice hh_inv⟩
    have hx := mul_left_mem_integralMatrixLattice hh hmem
    rw [← Matrix.mul_assoc, gl_mul_inv h, Matrix.one_mul] at hx
    exact hx
  by_cases hx : x ∈ integralMatrixLattice n m O_E
  · rw [latticeIndicatorVector, Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
    rfl
  · rw [latticeIndicatorVector, Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
/-- Hyperspecial Levi invariance $\omega(m(a))\mathbf{1}_{L^m} = \mathbf{1}_{L^m}$ on
$\mathrm{GL}_m(\mathcal{O}_E)$. -/
theorem siegelLeviAction_latticeIndicator {E : Type u} [CommRing E] (S :
    SchrodingerRealization n m E) (O_E : Subring E) {a : GL (Fin m) E} (ha : a.val ∈
    integralMatrixLattice m m O_E) (ha_inv : (a⁻¹).val ∈ integralMatrixLattice m m O_E) (ha_char :
    S.mulChar (Matrix.det a.val) = 1) (ha_mod : S.normModulus (Matrix.det a.val) = 1) :
    siegelLeviAction S a (latticeIndicatorVector n m O_E) = latticeIndicatorVector n m O_E := by
  classical
  ext x
  rw [siegelLeviAction_apply, ha_char, ha_mod, Real.one_rpow, Complex.ofReal_one, one_mul, one_mul]
  have hiff : (x * a.val ∈ integralMatrixLattice n m O_E) ↔ x ∈ integralMatrixLattice n m O_E := by
    refine ⟨fun hmem ↦ ?_, fun hx ↦ mul_right_mem_integralMatrixLattice hx ha⟩
    have hx := mul_right_mem_integralMatrixLattice hmem ha_inv
    rw [Matrix.mul_assoc, gl_mul_inv a, Matrix.mul_one] at hx
    exact hx
  by_cases hx : x ∈ integralMatrixLattice n m O_E
  · rw [latticeIndicatorVector, Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
    rfl
  · rw [latticeIndicatorVector, Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
/-- Hyperspecial unipotent invariance $\omega(n(b))\mathbf{1}_{L^m} = \mathbf{1}_{L^m}$ on
$M_m(\mathcal{O}_E)$. -/
theorem hermitianUnipotentAction_latticeVec {E : Type u} [CommRing E] [StarRing E] (S :
    SchrodingerRealization n m E) (O_E : Subring E) (hstar : ∀ r : E, r ∈ O_E → star r ∈ O_E)
    (hH_int : S.gramMatrix ∈ integralMatrixLattice n n O_E) (hψ_unram : ∀ r : E, r ∈ O_E →
    S.addChar r = 1) {b : Matrix (Fin m) (Fin m) E} (hb_int : b ∈ integralMatrixLattice m m O_E) :
    hermitianUnipotentAction S b (latticeIndicatorVector n m O_E) = latticeIndicatorVector n m O_E
    := by
  classical
  ext x
  rw [hermitianUnipotentAction_apply]
  by_cases hx : x ∈ integralMatrixLattice n m O_E
  · have hxH : hermitianMoment S.gramMatrix x ∈ integralMatrixLattice m m O_E := fun j₁ j₂ ↦ by
      simp only [hermitianMoment, Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact O_E.sum_mem fun k _ ↦ O_E.mul_mem
        (O_E.sum_mem fun l _ ↦ O_E.mul_mem (hstar _ (hx l j₁)) (hH_int l k)) (hx k j₂)
    have hprod_int : b * hermitianMoment S.gramMatrix x ∈ integralMatrixLattice m m O_E :=
      mul_right_mem_integralMatrixLattice hb_int hxH
    have htr_int : Matrix.trace (b * hermitianMoment S.gramMatrix x) ∈ O_E := by
      rw [Matrix.trace]
      exact O_E.sum_mem fun j _ ↦ hprod_int j j
    rw [latticeIndicatorVector, Set.indicator_of_mem hx, hψ_unram _ htr_int, one_mul]
  · rw [latticeIndicatorVector, Set.indicator_of_notMem hx, mul_zero]
end FockAndLatticeVectors
/-! ### Part 4: Rallis–Kudla Intertwiner, Higher-Rank Realizations, and Sharpness -/

section RallisIntertwinerAndSharpness
/-- Kudla's critical exponent $s_0(n, m) = (n - m) / 2$ for the dual pair $U(V_n) \times U(W_m)$. -/
noncomputable def kudlaCriticalExponent (n m : ℕ) : ℝ := ((n : ℝ) - (m : ℝ)) / 2
/-- Normalized Siegel parabolic modular character $\delta_{P_m}(m(a)) = |\det a|_E^m$. -/
noncomputable def siegelModularChar {m : ℕ} {E : Type u} [CommRing E] (μ : E → ℝ) (a : GL (Fin m)
    E) : ℝ := (μ (Matrix.det a.val)) ^ (m : ℝ)
/-- Critical-exponent identity $(r^m)^{1/2} r^{(n - m)/2} = r^{n / 2}$ for $r > 0$. -/
theorem siegelModularChar_sqrt_mul_critical (n m : ℕ) {r : ℝ} (hr : 0 < r) : (r ^ (m : ℝ)) ^
    ((1 : ℝ) / 2) * r ^ kudlaCriticalExponent n m = r ^ ((n : ℝ) / 2) := by
  rw [← Real.rpow_mul (le_of_lt hr) (m : ℝ) ((1 : ℝ) / 2), ← Real.rpow_add hr]
  congr 1
  unfold kudlaCriticalExponent
  ring
/-- Rallis intertwiner from a rank-$(n, m)$ Schrödinger realization to sections on $G$ at $s$. -/
structure DegeneratePrincipalIntertwiner (n m : ℕ) (G : Type v) (E : Type u) [CommRing E] :
    Type (max u v) where
  /-- Underlying rank-$(n, m)$ Schrödinger realization. -/
  realization : SchrodingerRealization n m E
  /-- Representation operator $\omega(g)$ on functions $M_{n \times m}(E) \to \mathbb{C}$. -/
  groupAction : G → (Matrix (Fin n) (Fin m) E → ℂ) → (Matrix (Fin n) (Fin m) E → ℂ)
  /-- Embedding $(a, b) \mapsto p(a, b) \in G$ of the Siegel parabolic parameters. -/
  parabolicEmbed : GL (Fin m) E → Matrix (Fin m) (Fin m) E → G
  /-- Principal-series real exponent parameter $s \in \mathbb{R}$. -/
  exponent : ℝ
/-- Compatibility of `I.groupAction` on $p(a, b) g$ with `siegelParabolicAction` at $s_0(n, m)$. -/
def IsRallisIntertwiner {n m : ℕ} {G : Type v} [Monoid G] {E : Type u} [CommRing E] [StarRing E] (I
    : DegeneratePrincipalIntertwiner n m G E) : Prop := IsAdmissibleSchrodinger I.realization ∧
    I.exponent = kudlaCriticalExponent n m ∧ (∀ φ, I.groupAction 1 φ = φ) ∧ (∀ g₁ g₂ φ,
    I.groupAction (g₁ * g₂) φ = I.groupAction g₁ (I.groupAction g₂ φ)) ∧ (∀ (a : GL (Fin m) E) (b :
    Matrix (Fin m) (Fin m) E), b.IsHermitian → ∀ (g : G) (φ : Matrix (Fin n) (Fin m) E → ℂ),
    I.groupAction (I.parabolicEmbed a b * g) φ = siegelParabolicAction I.realization a b
    (I.groupAction g φ))
/-- Canonical Rallis intertwiner on `SiegelParabolic m E` attached to `S`. -/
noncomputable def parabolicPrincipalIntertwiner {n m : ℕ} {E : Type u} [CommRing E] [StarRing E] (S
    : SchrodingerRealization n m E) : DegeneratePrincipalIntertwiner n m (SiegelParabolic m E) E :=
    ⟨S, fun p φ ↦ siegelParabolicAction S p.levi p.unipotent φ, fun a b ↦ ⟨a, b⟩,
    kudlaCriticalExponent n m⟩
/-- Every admissible `SchrodingerRealization` gives an `IsRallisIntertwiner` on `SiegelParabolic`.
-/
theorem isRallisIntertwiner_parabolicPrincipal {n m : ℕ} {E : Type u} [CommRing E] [StarRing E] {S
    : SchrodingerRealization n m E} (hS : IsAdmissibleSchrodinger S) : IsRallisIntertwiner
    (parabolicPrincipalIntertwiner S) := by
  refine ⟨hS, rfl, fun φ ↦ ?_, fun p₁ p₂ φ ↦ ?_, fun a b _ g φ ↦ ?_⟩
  · change siegelParabolicAction S 1 0 φ = φ
    rw [siegelParabolicAction, hermitianUnipotentAction_zero hS.2.2.2.2.1,
      siegelLeviAction_one hS.2.2.2.2.2.1 hS.2.2.2.2.2.2]
  · exact (siegelParabolicAction_mul hS.2.2.2.2.1 hS.2.2.2.2.2.1 hS.2.2.2.2.2.2
      p₁.levi p₂.levi p₁.unipotent p₂.unipotent φ).symm
  · exact (siegelParabolicAction_mul hS.2.2.2.2.1 hS.2.2.2.2.2.1 hS.2.2.2.2.2.2
      a g.levi b g.unipotent φ).symm
/-- Rallis zero-evaluation intertwining map $\Phi_\varphi(g) = (\omega(g)\varphi)(0)$. -/
def rallisSection {n m : ℕ} {G : Type v} {E : Type u} [CommRing E] (I :
    DegeneratePrincipalIntertwiner n m G E) (φ : Matrix (Fin n) (Fin m) E → ℂ) (g : G) : ℂ :=
    I.groupAction g φ 0
/-- Unfolding evaluation of `rallisSection`. -/
@[scoped simp] theorem rallisSection_apply {n m : ℕ} {G : Type v} {E : Type u} [CommRing E] (I :
    DegeneratePrincipalIntertwiner n m G E) (φ : Matrix (Fin n) (Fin m) E → ℂ) (g : G) :
    rallisSection I φ g = I.groupAction g φ 0 := rfl
private theorem siegelParabolicAction_eval_zero {n m : ℕ} {E : Type u} [CommRing E] [StarRing E] {S
    : SchrodingerRealization n m E} (hψ : IsUnitaryOnFixedAddChar S.addChar) (a : GL (Fin m) E) (b
    : Matrix (Fin m) (Fin m) E) (φ : Matrix (Fin n) (Fin m) E → ℂ) : siegelParabolicAction S a b φ
    0 = S.mulChar (Matrix.det a.val) * (((S.normModulus (Matrix.det a.val)) ^ ((n : ℝ) / 2) : ℝ) :
    ℂ) * φ 0 := by
  rw [siegelParabolicAction, siegelLeviAction_apply, Matrix.zero_mul,
    hermitianUnipotentAction_apply, hermitianMoment_zero, Matrix.mul_zero, Matrix.trace_zero, hψ.1,
    one_mul]
/-- $U(V)$-invariance $\Phi_{\omega(h)\varphi}(g) = \Phi_\varphi(g)$ of the Rallis section. -/
theorem rallisSection_unitaryDual_invariant {n m : ℕ} {G : Type v} {E : Type u} [CommRing E] (I :
    DegeneratePrincipalIntertwiner n m G E) (h : GL (Fin n) E) (φ : Matrix (Fin n) (Fin m) E → ℂ)
    (g : G) (hcomm : I.groupAction g (unitaryDualAction h φ) = unitaryDualAction h (I.groupAction g
    φ)) : rallisSection I (unitaryDualAction h φ) g = rallisSection I φ g := by
  rw [rallisSection_apply, rallisSection_apply, hcomm, unitaryDualAction_apply, Matrix.mul_zero]
/-- Rallis–Kudla Siegel degenerate principal-series transformation law at $s_0 = (n - m) / 2$. -/
theorem rallisSection_siegelParabolic_law {n m : ℕ} {G : Type v} [Monoid G] {E : Type u} [CommRing
    E] [StarRing E] {I : DegeneratePrincipalIntertwiner n m G E} (hI : IsRallisIntertwiner I) (a :
    GL (Fin m) E) {b : Matrix (Fin m) (Fin m) E} (hb : b.IsHermitian) (φ : Matrix (Fin n) (Fin m) E
    → ℂ) (g : G) : rallisSection I φ (I.parabolicEmbed a b * g) = I.realization.mulChar (Matrix.det
    a.val) * (((siegelModularChar I.realization.normModulus a) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
    (((I.realization.normModulus (Matrix.det a.val)) ^ I.exponent : ℝ) : ℂ) * rallisSection I φ g
    := by
  have hpos : 0 < I.realization.normModulus (Matrix.det a.val) :=
    normModulus_det_pos hI.1.2.2.2.2.2.2 a
  rw [rallisSection_apply, rallisSection_apply, hI.2.2.2.2 a b hb g φ,
    siegelParabolicAction_eval_zero hI.1.2.2.2.2.1 a b (I.groupAction g φ), hI.2.1,
    siegelModularChar, ← siegelModularChar_sqrt_mul_critical n m hpos, Complex.ofReal_mul]
  ring
/-- Right $G$-equivariance $\Phi_{\omega(g_0)\varphi}(g) = \Phi_\varphi(g g_0)$ of `rallisSection`.
-/
theorem rallisSection_right_equivariant {n m : ℕ} {G : Type v} [Monoid G] {E : Type u} [CommRing E]
    [StarRing E] {I : DegeneratePrincipalIntertwiner n m G E} (hI : IsRallisIntertwiner I) (g g₀ :
    G) (φ : Matrix (Fin n) (Fin m) E → ℂ) : rallisSection I (I.groupAction g₀ φ) g = rallisSection
    I φ (g * g₀) := by
  rw [rallisSection_apply, rallisSection_apply, hI.2.2.2.1 g g₀ φ]
/-- Spherical normalization $\Phi_{\varphi_0}(1) = 1$ and right $K$-invariance on $K$-fixed
$\varphi_0$. -/
theorem rallisSection_spherical_invariant {n m : ℕ} {G : Type v} [Monoid G] {E : Type
    u} [CommRing E] [StarRing E] {I : DegeneratePrincipalIntertwiner n m G E} (hI :
    IsRallisIntertwiner I) {φ₀ : Matrix (Fin n) (Fin m) E → ℂ} (hφ₀ : φ₀ 0 = 1) {k : G} (hk :
    I.groupAction k φ₀ = φ₀) (g : G) : rallisSection I φ₀ 1 = 1 ∧ rallisSection I φ₀ (g * k) =
    rallisSection I φ₀ g := by
  refine ⟨by rw [rallisSection_apply, hI.2.2.1 φ₀, hφ₀], ?_⟩
  rw [← rallisSection_right_equivariant hI g k φ₀, hk]
/-- Factorizable pure-tensor Schwartz vector $(\otimes_v \varphi_v)(x) = \prod_v \varphi_v(x_v)$. -/
def restrictedTensorVector {ι : Type*} [Fintype ι] {n m : ℕ} {E : ι → Type u} (φ : ∀ v : ι, Matrix
    (Fin n) (Fin m) (E v) → ℂ) (x : ∀ v : ι, Matrix (Fin n) (Fin m) (E v)) : ℂ := ∏ v : ι, φ v (x
    v)
/-- Factorizable pure-tensor Rallis section collapsing to $\prod_{v \in S}
\Phi_{\varphi_v}(\gamma_v)$. -/
theorem restrictedTensorRallisSection_prod {ι : Type*} [Fintype ι] {n m : ℕ} {G : ι →
    Type v} {E : ι → Type u} [∀ v, CommRing (E v)] (I : ∀ v : ι, DegeneratePrincipalIntertwiner n m
    (G v) (E v)) (φ : ∀ v : ι, Matrix (Fin n) (Fin m) (E v) → ℂ) (γ : ∀ v : ι, G v) (S : Finset ι)
    (hunram : ∀ v : ι, v ∉ S → rallisSection (I v) (φ v) (γ v) = 1) : restrictedTensorVector (fun v
    ↦ (I v).groupAction (γ v) (φ v)) 0 = ∏ v ∈ S, rallisSection (I v) (φ v) (γ v) := by
  change (∏ v : ι, rallisSection (I v) (φ v) (γ v)) = ∏ v ∈ S, rallisSection (I v) (φ v) (γ v)
  symm
  exact Finset.prod_subset (Finset.subset_univ S) fun v _ hv ↦ hunram v hv
/-! #### Closed Higher-Rank Ground Realizations (`(n, m) = (2, 1), (3, 2), (4, 2)`) -/
/-- Standard archimedean complex additive character $\psi_{\mathbb{C}}(z) = \exp(2 \pi i z)$. -/
noncomputable def archimedeanAddChar (z : ℂ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)
/-- Archimedean phase character $\chi_1(z) = z \cdot \|z\|^{-1}$ ($z \ne 0$, $\chi_1(0) = 0$). -/
noncomputable def archimedeanPhaseChar (z : ℂ) : ℂ := if z = 0 then 0 else z * ((‖z‖ : ℂ))⁻¹
/-- Archimedean local norm modulus $|z|_{\mathbb{C}} = \|z\|^2 = z \bar{z}$ on $\mathbb{C}$. -/
noncomputable def archimedeanNormModulus (z : ℂ) : ℝ := Complex.normSq z
/-- `archimedeanAddChar` is an additive character unitary on $\mathbb{R} \subset \mathbb{C}$. -/
theorem isUnitaryOnFixedAddChar_archimedean : IsUnitaryOnFixedAddChar archimedeanAddChar
    := by
  refine ⟨by simp [archimedeanAddChar], fun x y ↦ ?_, fun t ht ↦ ?_⟩
  · rw [archimedeanAddChar, archimedeanAddChar, archimedeanAddChar, mul_add, Complex.exp_add]
  · have him : t.im = 0 := Complex.conj_eq_iff_im.mp ht
    rw [archimedeanAddChar, Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * t).re = 0 := by simp [him]
    rw [hre, Real.exp_zero]
/-- `archimedeanAddChar` is nondegenerate on self-conjugate traces $r w + \overline{r w}$. -/
private theorem archimedeanAddChar_half : archimedeanAddChar ((2 : ℂ)⁻¹) = -1 := by
  rw [archimedeanAddChar]
  have hpi : 2 * (Real.pi : ℂ) * Complex.I * (2 : ℂ)⁻¹ = (Real.pi : ℂ) * Complex.I := by ring
  rw [hpi, Complex.exp_pi_mul_I]
/-- `archimedeanAddChar` is nondegenerate on self-conjugate traces $r w + \overline{r w}$. -/
theorem isTraceNondegenAddChar_archimedean : IsTraceNondegenerateAddChar
    archimedeanAddChar := by
  rw [IsTraceNondegenerateAddChar]
  intro w hw
  by_contra hne
  have hval := hw ((4 * w)⁻¹)
  have hmul : (4 * w)⁻¹ * w = (4 : ℂ)⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  have harg : (4 * w)⁻¹ * w + star ((4 * w)⁻¹ * w) = (2 : ℂ)⁻¹ := by
    rw [hmul, Complex.star_def, map_inv₀, map_ofNat]
    norm_num
  rw [harg, archimedeanAddChar_half] at hval
  norm_num at hval
/-- `archimedeanPhaseChar` restricts to a unitary character on $\mathbb{C}^\times$. -/
theorem isUnitaryUnitChar_archimedeanPhaseChar : IsUnitaryUnitChar archimedeanPhaseChar := by
  refine ⟨by simp [archimedeanPhaseChar], fun u v ↦ ?_, fun u ↦ ?_⟩
  · simp only [archimedeanPhaseChar, Units.val_mul, mul_ne_zero u.ne_zero v.ne_zero, u.ne_zero,
      v.ne_zero, ↓reduceIte, norm_mul, Complex.ofReal_mul, mul_inv_rev]
    ring
  · simp only [archimedeanPhaseChar, u.ne_zero, ↓reduceIte]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr u.ne_zero)]
/-- `archimedeanNormModulus` is a positive multiplicative modulus on $\mathbb{C}^\times$. -/
theorem isPositiveNormModulus_archimedean : IsPositiveNormModulus archimedeanNormModulus
    := ⟨Complex.normSq_one, fun u v ↦ Complex.normSq_mul (u : ℂ) (v : ℂ), fun u ↦
    Complex.normSq_pos.mpr u.ne_zero⟩
/-- Admissibility of the archimedean character and modulus triple. -/
theorem isAdmissibleTriple_archimedeanPhase :
    IsAdmissibleCharacterTriple archimedeanAddChar archimedeanPhaseChar archimedeanNormModulus :=
  ⟨inferInstance, isUnitaryOnFixedAddChar_archimedean, isUnitaryUnitChar_archimedeanPhaseChar,
    isPositiveNormModulus_archimedean⟩
private theorem isAdmissibleCharacterTriple_archimedeanTrivial :
    IsAdmissibleCharacterTriple archimedeanAddChar (Function.const ℂ (1 : ℂ))
      archimedeanNormModulus :=
  ⟨inferInstance, isUnitaryOnFixedAddChar_archimedean, ⟨rfl, fun _ _ ↦ by simp, fun _ ↦ by simp⟩,
    isPositiveNormModulus_archimedean⟩
private theorem isHermitian_diagonal_real_vec {n : ℕ} (v : Fin n → ℝ) :
    (Matrix.diagonal fun i ↦ (v i : ℂ)).IsHermitian :=
  Matrix.ext fun i j ↦ (eq_or_ne i j).elim (fun h ↦ h ▸ by simp) (fun h ↦ by simp [h, Ne.symm h])
/-- Scalar dilation $2 I_m \in \mathrm{GL}_m(\mathbb{C})$ with explicit inverse $2^{-1} I_m$. -/
noncomputable def scalarTwoGL (m : ℕ) : GL (Fin m) ℂ :=
  ⟨(2 : ℂ) • 1, ((2 : ℂ)⁻¹) • 1, by simp [smul_smul], by simp [smul_smul]⟩
/-- Closed rank-$2$ Siegel parabolic element $(2 I_2, I_2) \in P_2(\mathbb{C})$. -/
noncomputable def archimedeanSiegelParabolic2 : SiegelParabolic 2 ℂ := ⟨scalarTwoGL 2, 1⟩
/-- Closed rank-$3$ Siegel parabolic element $(2 I_3, 3 I_3) \in P_3(\mathbb{C})$. -/
noncomputable def archimedeanSiegelParabolic3 : SiegelParabolic 3 ℂ := ⟨scalarTwoGL 3, (3 : ℂ) • 1⟩
/-- Determinant and Hermitian properties of the closed rank-$2$ and rank-$3$ parabolic elements. -/
theorem archimedeanSiegelParabolic_levi_unip :
    Matrix.det archimedeanSiegelParabolic2.levi.val = 4 ∧
      archimedeanSiegelParabolic3.unipotent.IsHermitian :=
  ⟨by
    change Matrix.det ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 4
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num, by simp [archimedeanSiegelParabolic3, Matrix.IsHermitian]⟩
/-- Higher-rank $(n, m) = (2, 1)$ archimedean `SchrodingerRealization` on $U(1, 1) \times U(1, 1)$.
-/
noncomputable def archimedeanSchrodinger21 : SchrodingerRealization 2 1 ℂ :=
  ⟨Matrix.diagonal fun i : Fin 2 ↦ ((![1, -1] i : ℝ) : ℂ), archimedeanAddChar,
    archimedeanPhaseChar, archimedeanNormModulus⟩
/-- Higher-rank $(n, m) = (3, 2)$ archimedean `SchrodingerRealization` on $U(2, 1) \times U(2, 2)$.
-/
noncomputable def archimedeanSchrodinger32 : SchrodingerRealization 3 2 ℂ :=
  ⟨Matrix.diagonal fun i : Fin 3 ↦ ((![1, 1, -1] i : ℝ) : ℂ), archimedeanAddChar,
    archimedeanPhaseChar, archimedeanNormModulus⟩
/-- Higher-rank $(n, m) = (4, 2)$ archimedean `SchrodingerRealization` on $U(2, 2) \times U(2, 2)$.
-/
noncomputable def archimedeanSchrodinger42 : SchrodingerRealization 4 2 ℂ :=
  ⟨Matrix.diagonal fun i : Fin 4 ↦ ((![1, 1, -1, -1] i : ℝ) : ℂ), archimedeanAddChar,
    Function.const ℂ (1 : ℂ), archimedeanNormModulus⟩
theorem isAdmissibleSchrodinger_archimedean21 : IsAdmissibleSchrodinger archimedeanSchrodinger21 :=
  ⟨le_rfl, le_rfl, isHermitian_diagonal_real_vec _, isAdmissibleTriple_archimedeanPhase⟩
theorem isAdmissibleSchrodinger_archimedean32 : IsAdmissibleSchrodinger archimedeanSchrodinger32 :=
  ⟨by omega, by omega, isHermitian_diagonal_real_vec _, isAdmissibleTriple_archimedeanPhase⟩
theorem isAdmissibleSchrodinger_archimedean42 : IsAdmissibleSchrodinger archimedeanSchrodinger42 :=
  ⟨by omega, by omega, isHermitian_diagonal_real_vec _,
    isAdmissibleCharacterTriple_archimedeanTrivial⟩
/-- Higher-rank $(p, q, m) = (2, 1, 2)$ ($n = 3$) archimedean `IndefinitePolarization`. -/
noncomputable def archimedeanPolarization21 : IndefinitePolarization 2 1 2 ℂ :=
  ⟨1, 1, archimedeanAddChar, archimedeanPhaseChar, archimedeanNormModulus⟩
/-- Higher-rank $(p, q, m) = (2, 2, 2)$ ($n = 4$) archimedean `IndefinitePolarization`. -/
noncomputable def archimedeanPolarization22 : IndefinitePolarization 2 2 2 ℂ :=
  ⟨1, 1, archimedeanAddChar, Function.const ℂ (1 : ℂ), archimedeanNormModulus⟩
/-- Higher-rank $(p, q, m) = (3, 1, 2)$ ($n = 4$) archimedean `IndefinitePolarization`. -/
noncomputable def archimedeanPolarization31 : IndefinitePolarization 3 1 2 ℂ :=
  ⟨(2 : ℂ) • 1, (3 : ℂ) • 1, archimedeanAddChar, Function.const ℂ (1 : ℂ), archimedeanNormModulus⟩
theorem isAdmissiblePolarization_archimedean21 :
    IsAdmissiblePolarization archimedeanPolarization21 :=
  ⟨by omega, by omega, Matrix.isHermitian_one, Matrix.isHermitian_one,
    isAdmissibleTriple_archimedeanPhase⟩
theorem isAdmissiblePolarization_archimedean22 :
    IsAdmissiblePolarization archimedeanPolarization22 :=
  ⟨by omega, by omega, Matrix.isHermitian_one, Matrix.isHermitian_one,
    isAdmissibleCharacterTriple_archimedeanTrivial⟩
theorem isAdmissiblePolarization_archimedean31 :
    IsAdmissiblePolarization archimedeanPolarization31 :=
  ⟨by omega, by omega, by simp [archimedeanPolarization31, Matrix.IsHermitian],
    by simp [archimedeanPolarization31, Matrix.IsHermitian],
    isAdmissibleCharacterTriple_archimedeanTrivial⟩
/-- Higher-rank $(n, m) = (2, 1)$ `DegeneratePrincipalIntertwiner` at $s_0 = 1/2$. -/
noncomputable def archimedeanPrincipalIntertwiner21 :
    DegeneratePrincipalIntertwiner 2 1 (SiegelParabolic 1 ℂ) ℂ :=
  parabolicPrincipalIntertwiner archimedeanSchrodinger21
/-- Higher-rank $(n, m) = (3, 2)$ `DegeneratePrincipalIntertwiner` at $s_0 = 1/2$. -/
noncomputable def archimedeanPrincipalIntertwiner32 :
    DegeneratePrincipalIntertwiner 3 2 (SiegelParabolic 2 ℂ) ℂ :=
  parabolicPrincipalIntertwiner archimedeanSchrodinger32
/-- Higher-rank $(n, m) = (4, 2)$ `DegeneratePrincipalIntertwiner` at $s_0 = 1$. -/
noncomputable def archimedeanPrincipalIntertwiner42 :
    DegeneratePrincipalIntertwiner 4 2 (SiegelParabolic 2 ℂ) ℂ :=
  parabolicPrincipalIntertwiner archimedeanSchrodinger42
theorem isRallisIntertwiner_archimedean21 : IsRallisIntertwiner archimedeanPrincipalIntertwiner21 :=
  isRallisIntertwiner_parabolicPrincipal isAdmissibleSchrodinger_archimedean21
theorem isRallisIntertwiner_archimedean32 : IsRallisIntertwiner archimedeanPrincipalIntertwiner32 :=
  isRallisIntertwiner_parabolicPrincipal isAdmissibleSchrodinger_archimedean32
theorem isRallisIntertwiner_archimedean42 : IsRallisIntertwiner archimedeanPrincipalIntertwiner42 :=
  isRallisIntertwiner_parabolicPrincipal isAdmissibleSchrodinger_archimedean42
/-! #### Genuine Sharpness Theorems and Higher-Rank Counterexamples -/
theorem criticalExponent_unique_of_ne_one {n m : ℕ} {E : Type u} [CommRing E]
    {S : SchrodingerRealization n m E} (hχ : IsUnitaryUnitChar S.mulChar)
    (hμ : IsPositiveNormModulus S.normModulus) {a : GL (Fin m) E}
    (ha_ne_one : S.normModulus (Matrix.det a.val) ≠ 1) {φ : Matrix (Fin n) (Fin m) E → ℂ}
    (hφ : φ 0 ≠ 0) (s : ℝ) : siegelLeviAction S a φ 0 = S.mulChar (Matrix.det a.val) *
      (((siegelModularChar S.normModulus a) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
      (((S.normModulus (Matrix.det a.val)) ^ s : ℝ) : ℂ) * φ 0 ↔
      s = kudlaCriticalExponent n m := by
  let r : ℝ := S.normModulus (Matrix.det a.val)
  have hpos : 0 < r := normModulus_det_pos hμ a
  have hχ_ne : S.mulChar (Matrix.det a.val) ≠ 0 := mulChar_det_ne_zero hχ a
  rw [siegelLeviAction_apply, Matrix.zero_mul, siegelModularChar]
  change S.mulChar (Matrix.det a.val) * ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) * φ 0 = S.mulChar
    (Matrix.det a.val) * (((r ^ (m : ℝ)) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * ((r ^ s : ℝ) : ℂ) * φ 0 ↔
    s = kudlaCriticalExponent n m
  rw [← Real.rpow_mul (le_of_lt hpos) (m : ℝ) ((1 : ℝ) / 2)]
  refine ⟨fun heq ↦ ?_, fun hs ↦ ?_⟩
  · have hcancel₁ : ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) * φ 0 =
        (((r ^ ((m : ℝ) * ((1 : ℝ) / 2)) : ℝ) : ℂ) * ((r ^ s : ℝ) : ℂ)) * φ 0 :=
      mul_left_cancel₀ hχ_ne (by linear_combination heq)
    have hcancel₂ := mul_right_cancel₀ hφ hcancel₁
    rw [← Complex.ofReal_mul, ← Real.rpow_add hpos] at hcancel₂
    have hreal := (Real.rpow_right_inj hpos ha_ne_one).mp (Complex.ofReal_injective hcancel₂)
    unfold kudlaCriticalExponent
    linarith
  · have hrpow : ((r ^ ((m : ℝ) * ((1 : ℝ) / 2)) : ℝ) : ℂ) *
        ((r ^ kudlaCriticalExponent n m : ℝ) : ℂ) = ((r ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]
      exact congrArg (fun t : ℝ ↦ ((r ^ t : ℝ) : ℂ)) (by
        rw [kudlaCriticalExponent]
        ring)
    rw [hs]
    linear_combination -S.mulChar (Matrix.det a.val) * φ 0 * hrpow
/-- Standard positive-definite Gaussian Schwartz vector on $M_{n \times m}(\mathbb{C})$. -/
noncomputable def standardGaussianSchwartz (n m : ℕ) (x : Matrix (Fin n) (Fin m) ℂ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * Matrix.trace (hermitianMoment (1 : Matrix (Fin n) (Fin n) ℂ) x))
theorem siegelLeviAction_archimedean32_ne {s : ℝ} (hs : s ≠ (1 : ℝ) / 2) :
    siegelLeviAction archimedeanSchrodinger32 (scalarTwoGL 2) (standardGaussianSchwartz 3 2) 0 ≠
    archimedeanSchrodinger32.mulChar (Matrix.det (scalarTwoGL 2).val) *
      (((siegelModularChar archimedeanSchrodinger32.normModulus (scalarTwoGL 2)) ^
        ((1 : ℝ) / 2) : ℝ) : ℂ) *
      (((archimedeanSchrodinger32.normModulus (Matrix.det (scalarTwoGL 2).val)) ^ s : ℝ) : ℂ) *
      standardGaussianSchwartz 3 2 0 := by
  have hmod_ne : archimedeanSchrodinger32.normModulus (Matrix.det (scalarTwoGL 2).val) ≠ 1 := by
    change Complex.normSq (Matrix.det ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ≠ 1
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  have hφ_ne : standardGaussianSchwartz 3 2 0 ≠ 0 := by simp [standardGaussianSchwartz]
  intro heq
  have hs_eq := (criticalExponent_unique_of_ne_one isUnitaryUnitChar_archimedeanPhaseChar
    isPositiveNormModulus_archimedean hmod_ne hφ_ne s).mp heq
  exact hs (hs_eq.trans (by
    rw [kudlaCriticalExponent]
    norm_num))
/-- Skew-Hermitian $2 \times 2$ matrix $i I_2 \in M_2(\mathbb{C})$ satisfying $b^* = -b \ne b$. -/
def skewImaginaryMatrixTwo : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
/-- Hermitian $2 \times 2$ matrix $2^{-1} I_2 \in M_2(\mathbb{C})$. -/
noncomputable def halfIdentityMatrixTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
/-- Elementary basis matrix $E_{0, 0} \in M_{3 \times 2}(\mathbb{C})$. -/
def firstBasisMatrix32 : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0
private theorem trace_mul_moment_archimedean32_firstBasis (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (B * hermitianMoment archimedeanSchrodinger32.gramMatrix firstBasisMatrix32) =
      B 0 0 := by
  simp [hermitianMoment, archimedeanSchrodinger32, firstBasisMatrix32, Matrix.trace,
    Matrix.mul_apply, Fin.sum_univ_three]
theorem unipotentAction_not_unitary_skew_32 : ¬ skewImaginaryMatrixTwo.IsHermitian ∧
    ‖hermitianUnipotentAction archimedeanSchrodinger32 skewImaginaryMatrixTwo
      (standardGaussianSchwartz 3 2) firstBasisMatrix32‖ ≠
    ‖standardGaussianSchwartz 3 2 firstBasisMatrix32‖ := by
  refine ⟨fun hb ↦ ?_, ?_⟩
  · have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) hb.eq
    simp [skewImaginaryMatrixTwo] at h00
    linarith
  · rw [hermitianUnipotentAction_apply, trace_mul_moment_archimedean32_firstBasis, norm_mul,
      show skewImaginaryMatrixTwo 0 0 = Complex.I by simp [skewImaginaryMatrixTwo]]
    have hnorm_exp : ‖archimedeanSchrodinger32.addChar Complex.I‖ = Real.exp (-2 * Real.pi) := by
      change ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Complex.I)‖ = Real.exp (-2 * Real.pi)
      rw [show 2 * (Real.pi : ℂ) * Complex.I * Complex.I = ((-2 * Real.pi : ℝ) : ℂ) by
        push_cast
        rw [mul_assoc, Complex.I_mul_I]
        ring, Complex.norm_exp_ofReal]
    rw [hnorm_exp]
    have hgauss_pos : 0 < ‖standardGaussianSchwartz 3 2 firstBasisMatrix32‖ :=
      norm_pos_iff.mpr (Complex.exp_ne_zero _)
    have hexp_lt : Real.exp (-2 * Real.pi) < 1 :=
      Real.exp_zero ▸ Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])
    intro heq
    nlinarith
theorem unitaryDual_not_comm_unipotent_32 :
    ¬ IsGramUnitary archimedeanSchrodinger32.gramMatrix (scalarTwoGL 3).val ∧
      halfIdentityMatrixTwo.IsHermitian ∧
      unitaryDualAction (scalarTwoGL 3) (hermitianUnipotentAction archimedeanSchrodinger32
        halfIdentityMatrixTwo (standardGaussianSchwartz 3 2)) ≠
      hermitianUnipotentAction archimedeanSchrodinger32 halfIdentityMatrixTwo
        (unitaryDualAction (scalarTwoGL 3) (standardGaussianSchwartz 3 2)) := by
  refine ⟨fun hh ↦ ?_, by simp [halfIdentityMatrixTwo, Matrix.IsHermitian], fun hcomm ↦ ?_⟩
  · have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ (M 0 0).re) hh
    simp [scalarTwoGL, archimedeanSchrodinger32, Matrix.mul_apply, Fin.sum_univ_three] at h00
    norm_num at h00
  · have heval := congrFun hcomm ((2 : ℂ) • firstBasisMatrix32)
    have hinv_smul : ((scalarTwoGL 3)⁻¹).val * ((2 : ℂ) • firstBasisMatrix32) =
        firstBasisMatrix32 := by
      change (((2 : ℂ)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * ((2 : ℂ) • firstBasisMatrix32) = _
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    rw [unitaryDualAction_apply, hinv_smul, hermitianUnipotentAction_apply,
      hermitianUnipotentAction_apply, unitaryDualAction_apply, hinv_smul] at heval
    have htr₁ : Matrix.trace (halfIdentityMatrixTwo * hermitianMoment
        archimedeanSchrodinger32.gramMatrix firstBasisMatrix32) = (2 : ℂ)⁻¹ := by
      rw [trace_mul_moment_archimedean32_firstBasis]
      simp [halfIdentityMatrixTwo]
    have htr₂ : Matrix.trace (halfIdentityMatrixTwo * hermitianMoment
        archimedeanSchrodinger32.gramMatrix ((2 : ℂ) • firstBasisMatrix32)) = 2 := by
      simp [halfIdentityMatrixTwo, hermitianMoment, archimedeanSchrodinger32, firstBasisMatrix32,
        Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]
    have hchar₂ : archimedeanAddChar 2 = 1 := by
      rw [archimedeanAddChar, show 2 * (Real.pi : ℂ) * Complex.I * 2 =
        ((2 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast
                                                           ring,
        Complex.exp_nat_mul_two_pi_mul_I 2]
    change archimedeanAddChar _ * _ = archimedeanAddChar _ * _ at heval
    rw [htr₁, htr₂, archimedeanAddChar_half, hchar₂, one_mul] at heval
    have hzero : (2 : ℂ) * standardGaussianSchwartz 3 2 firstBasisMatrix32 = 0 := by
      linear_combination -heval
    exact (mul_eq_zero.mp hzero).elim (by norm_num) (Complex.exp_ne_zero _)
end RallisIntertwinerAndSharpness
/-! ### Part 5: Synthesis with Kudla's Metaplectic Splitting Cocycle -/
section KudlaSplittingSynthesis
open ClassicalGroups.KudlaSplittingCocycle
variable {n m : ℕ} {E : Type u}
/-- Schrödinger realization induced by `K : KudlaSplittingParameters n m E`, `ψ`, and `μ`. -/
def schrodingerOfKudla (K : KudlaSplittingParameters n m E) (ψ : E → ℂ) (μ : E → ℝ) :
    SchrodingerRealization n m E :=
  ⟨K.weilInvariants.dualPair.hermitianGram, ψ, fun z ↦ (K.splittingChar z : ℂ), μ⟩
/-- Gram-matrix projection for `schrodingerOfKudla`. -/
@[scoped simp] theorem schrodingerOfKudla_gramMatrix (K : KudlaSplittingParameters n m E)
    (ψ : E → ℂ) (μ : E → ℝ) :
    (schrodingerOfKudla K ψ μ).gramMatrix = K.weilInvariants.dualPair.hermitianGram := rfl
/-- Multiplicative-character projection for `schrodingerOfKudla`. -/
@[scoped simp] theorem schrodingerOfKudla_mulChar (K : KudlaSplittingParameters n m E)
    (ψ : E → ℂ) (μ : E → ℝ) (z : E) :
    (schrodingerOfKudla K ψ μ).mulChar z = (K.splittingChar z : ℂ) := rfl
variable [Field E] [StarRing E]
theorem isAdmissibleSchrodinger_of_kudla {K : KudlaSplittingParameters n m E}
    (hK : IsAdmissibleKudlaParams K) {ψ : E → ℂ} (hψ : IsUnitaryOnFixedAddChar ψ) {μ : E → ℝ}
    (hμ : IsPositiveNormModulus μ) : IsAdmissibleSchrodinger (schrodingerOfKudla K ψ μ) := by
  obtain ⟨hn, hm, hH, hχ1, hχmul⟩ := hK.splitting_spec
  refine ⟨hn, hm, hH, inferInstance, hψ, ⟨by simp [schrodingerOfKudla, hχ1], fun u v ↦ ?_,
    fun u ↦ Circle.norm_coe _⟩, hμ⟩
  simp [schrodingerOfKudla, Units.val_mul, hχmul (u : E) (v : E) u.ne_zero v.ne_zero]
theorem siegelLeviAction_of_kudla_eq {K : KudlaSplittingParameters n m E}
    (hK : IsAdmissibleKudlaParams K) (ψ : E → ℂ) (μ : E → ℝ) (a : GL (Fin m) E)
    {b : Matrix (Fin m) (Fin m) E} (hb : b.IsHermitian) (φ : Matrix (Fin n) (Fin m) E → ℂ)
    (x : Matrix (Fin n) (Fin m) E) : siegelLeviAction (schrodingerOfKudla K ψ μ) a φ x =
    (kudlaSplittingMap K (siegelLevi a.val * siegelUnipotent b) : ℂ) *
      (((μ (Matrix.det a.val)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * φ (x * a.val) := by
  rw [siegelLeviAction_apply, schrodingerOfKudla_mulChar,
    kudlaSplittingMap_siegelParabolic hK (Matrix.GeneralLinearGroup.det a).isUnit hb]
  rfl
theorem rallisSection_of_kudla_siegelParabolic {K : KudlaSplittingParameters n m E}
    (hK : IsAdmissibleKudlaParams K) {ψ : E → ℂ} (hψ : IsUnitaryOnFixedAddChar ψ) {μ : E → ℝ}
    (hμ : IsPositiveNormModulus μ) (a : GL (Fin m) E) {b : Matrix (Fin m) (Fin m) E}
    (hb : b.IsHermitian) (φ : Matrix (Fin n) (Fin m) E → ℂ) (g : SiegelParabolic m E) :
    rallisSection (parabolicPrincipalIntertwiner (schrodingerOfKudla K ψ μ)) φ (⟨a, b⟩ * g) =
      (kudlaSplittingMap K (siegelLevi a.val * siegelUnipotent b) : ℂ) *
        (((siegelModularChar μ a) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        (((μ (Matrix.det a.val)) ^ kudlaCriticalExponent n m : ℝ) : ℂ) *
        rallisSection (parabolicPrincipalIntertwiner (schrodingerOfKudla K ψ μ)) φ g := by
  have hI := isRallisIntertwiner_parabolicPrincipal (isAdmissibleSchrodinger_of_kudla hK hψ hμ)
  simpa only [parabolicPrincipalIntertwiner, schrodingerOfKudla,
    kudlaSplittingMap_siegelParabolic hK (Matrix.GeneralLinearGroup.det a).isUnit hb] using
    rallisSection_siegelParabolic_law hI a hb φ g
/-- Closed rank-$(2, 2)$ Schrödinger realization induced by `archimedeanKudlaParamsRankTwo`. -/
noncomputable def archimedeanKudlaSchrodinger22 : SchrodingerRealization 2 2 ℂ :=
  schrodingerOfKudla archimedeanKudlaParamsRankTwo archimedeanAddChar archimedeanNormModulus
/-- Closed rank-$(3, 2)$ Schrödinger realization induced by `archimedeanKudlaParamsRankThree`. -/
noncomputable def archimedeanKudlaSchrodinger32 : SchrodingerRealization 3 2 ℂ :=
  schrodingerOfKudla archimedeanKudlaParamsRankThree archimedeanAddChar archimedeanNormModulus
theorem isRallisIntertwiner_archimedeanKudla :
    IsAdmissibleSchrodinger archimedeanKudlaSchrodinger22 ∧
      IsRallisIntertwiner (parabolicPrincipalIntertwiner archimedeanKudlaSchrodinger22) ∧
      IsAdmissibleSchrodinger archimedeanKudlaSchrodinger32 ∧
      IsRallisIntertwiner (parabolicPrincipalIntertwiner archimedeanKudlaSchrodinger32) := by
  have h22 := isAdmissibleSchrodinger_of_kudla isAdmissibleKudla_rankTwo
    isUnitaryOnFixedAddChar_archimedean isPositiveNormModulus_archimedean
  have h32 := isAdmissibleSchrodinger_of_kudla isAdmissibleKudla_rankThree
    isUnitaryOnFixedAddChar_archimedean isPositiveNormModulus_archimedean
  exact ⟨h22, isRallisIntertwiner_parabolicPrincipal h22, h32,
    isRallisIntertwiner_parabolicPrincipal h32⟩
end KudlaSplittingSynthesis
end ClassicalGroups.SchrodingerFockIntertwiner
