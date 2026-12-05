module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Monotone.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! # Analytic Component Groups and Tempered Parameters for Unitary Groups
Formalizes cuspidal Levi embeddings into indefinite unitary groups $U(p, q)$, path-connected
Cartan centralizers with trivial analytic component group, Hecht-Schmid non-degenerate limits of
discrete series, hyperoctahedral Weyl uniqueness, Cayley absorption exhaustion, and discrete-series
isolation (Knapp-Zuckerman 1982). -/
@[expose] public section
namespace RepresentationTheory.RealReductive.AnalyticComponentGroup
open scoped Matrix
/-! ### 1. Indefinite Unitary Signature and Cuspidal Levi Matrix Embedding -/
/-- The $(p, q)$ Hermitian signature matrix $\mathrm{diag}(I_p, -I_q)$ on `Fin p ⊕ Fin q`. -/
def sigMat (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 (-1 : Matrix (Fin q) (Fin q) ℂ)

/-- The $(p, q)$ signature matrix is Hermitian. -/
@[scoped simp]
theorem sigMat_conjTranspose (p q : ℕ) : (sigMat p q)ᴴ = sigMat p q := by
  simp [sigMat, Matrix.fromBlocks_conjTranspose]

/-- Membership predicate $g^* J_{p,q} g = J_{p,q}$ for the indefinite unitary group $U(p, q)$. -/
def IsIndefUnitary {p q : ℕ} (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) : Prop :=
  gᴴ * sigMat p q * g = sigMat p q

/-- Hyperbolic-unitary embedding of $GL_1(\mathbb{C})^k$ into $U(k, k)$ via Cayley blocks. -/
noncomputable def glOneBlock {k : ℕ} (z : Fin k → ℂˣ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
  Matrix.fromBlocks
    (Matrix.diagonal (fun j => ((z j : ℂ) + (star (z j : ℂ))⁻¹) / 2))
    (Matrix.diagonal (fun j => ((z j : ℂ) - (star (z j : ℂ))⁻¹) / 2))
    (Matrix.diagonal (fun j => ((z j : ℂ) - (star (z j : ℂ))⁻¹) / 2))
    (Matrix.diagonal (fun j => ((z j : ℂ) + (star (z j : ℂ))⁻¹) / 2))

/-- Multiplicativity of the hyperbolic-unitary torus embedding into $2k \times 2k$ matrices. -/
theorem glOneBlock_mul {k : ℕ} (z₁ z₂ : Fin k → ℂˣ) :
    glOneBlock (z₁ * z₂) = glOneBlock z₁ * glOneBlock z₂ := by
  unfold glOneBlock
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
  have hp : ∀ j, (((z₁ j : ℂ) + (star (z₁ j : ℂ))⁻¹) / 2) *
        (((z₂ j : ℂ) + (star (z₂ j : ℂ))⁻¹) / 2) +
      (((z₁ j : ℂ) - (star (z₁ j : ℂ))⁻¹) / 2) * (((z₂ j : ℂ) - (star (z₂ j : ℂ))⁻¹) / 2) =
      (((z₁ * z₂) j : ℂ) + (star ((z₁ * z₂) j : ℂ))⁻¹) / 2 := fun j => by
    simp only [Pi.mul_apply, Units.val_mul, star_mul, mul_inv]
    ring
  have hm : ∀ j, (((z₁ j : ℂ) + (star (z₁ j : ℂ))⁻¹) / 2) *
        (((z₂ j : ℂ) - (star (z₂ j : ℂ))⁻¹) / 2) +
      (((z₁ j : ℂ) - (star (z₁ j : ℂ))⁻¹) / 2) * (((z₂ j : ℂ) + (star (z₂ j : ℂ))⁻¹) / 2) =
      (((z₁ * z₂) j : ℂ) - (star ((z₁ * z₂) j : ℂ))⁻¹) / 2 := fun j => by
    simp only [Pi.mul_apply, Units.val_mul, star_mul, mul_inv]
    ring
  exact Matrix.fromBlocks_inj.mpr ⟨congrArg Matrix.diagonal (funext fun j => (hp j).symm),
    congrArg Matrix.diagonal (funext fun j => (hm j).symm),
    congrArg Matrix.diagonal (funext fun j => ((add_comm _ _).trans (hm j)).symm),
    congrArg Matrix.diagonal (funext fun j => ((add_comm _ _).trans (hp j)).symm)⟩

/-- Every Cayley block matrix preserves the $(k, k)$ Hermitian signature. -/
theorem isIndefUnitary_glOneBlock {k : ℕ} (z : Fin k → ℂˣ) : IsIndefUnitary (glOneBlock z) := by
  unfold IsIndefUnitary glOneBlock sigMat
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.diagonal_conjTranspose, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_neg, Matrix.diagonal_add, ← Matrix.diagonal_one,
    ← Matrix.diagonal_zero]
  have h10 : ∀ j : Fin k,
      (star (((z j : ℂ) + (star (z j : ℂ))⁻¹) / 2) * (((z j : ℂ) + (star (z j : ℂ))⁻¹) / 2) -
        star (((z j : ℂ) - (star (z j : ℂ))⁻¹) / 2) * (((z j : ℂ) - (star (z j : ℂ))⁻¹) / 2) = 1) ∧
      (star (((z j : ℂ) + (star (z j : ℂ))⁻¹) / 2) * (((z j : ℂ) - (star (z j : ℂ))⁻¹) / 2) -
        star (((z j : ℂ) - (star (z j : ℂ))⁻¹) / 2) *
          (((z j : ℂ) + (star (z j : ℂ))⁻¹) / 2) = 0) := fun j => by
    have hz : (z j : ℂ) ≠ 0 := Units.ne_zero (z j)
    have hsz : star (z j : ℂ) ≠ 0 := star_ne_zero.mpr hz
    simp only [star_div₀, star_add, star_sub, star_inv₀, star_star, star_ofNat]
    refine ⟨?_, ?_⟩
    · field_simp
      ring
    · field_simp
      ring
  refine Matrix.fromBlocks_inj.mpr ⟨congrArg Matrix.diagonal (funext fun i => ?_),
    congrArg Matrix.diagonal (funext fun i => ?_), congrArg Matrix.diagonal (funext fun i => ?_),
    congrArg Matrix.diagonal (funext fun i => ?_)⟩
  · simpa [sub_eq_add_neg] using (h10 i).1
  · simpa [sub_eq_add_neg] using (h10 i).2
  · linear_combination -(h10 i).2
  · linear_combination -(h10 i).1

/-- Index equivalence regrouping `Fin p ⊕ Fin q` into split `(Fin k ⊕ Fin k)` and core summands. -/
def leviIdxEquiv {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q) :
    (Fin p ⊕ Fin q) ≃ (Fin k ⊕ Fin k) ⊕ (Fin (p - k) ⊕ Fin (q - k)) :=
  let sp (n : ℕ) (hk : k ≤ n) : Fin n ≃ Fin k ⊕ Fin (n - k) :=
    { toFun := fun i => if h : i.val < k then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - k, by omega⟩
      invFun := fun | Sum.inl j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
                    | Sum.inr l => ⟨k + l.val, by omega⟩
      left_inv := fun i => by
        by_cases h : i.val < k
        · simp [h]
        · simp only [h, ↓reduceDIte]
          exact Fin.ext (Nat.add_sub_of_le (not_lt.mp h))
      right_inv := fun
        | Sum.inl j => by simp [j.isLt]
        | Sum.inr l => by
            have hn : ¬ k + l.val < k := by omega
            simp only [hn, ↓reduceDIte, Sum.inr.injEq]
            exact Fin.ext (Nat.add_sub_cancel_left k l.val) }
  ((sp p hkp).sumCongr (sp q hkq)).trans (Equiv.sumSumSumComm _ _ _ _)

/-- Evaluation of `leviIdxEquiv.symm` on the positive split summand `Sum.inl (Sum.inl j)`. -/
@[scoped simp]
theorem leviIdxEquiv_symm_inl {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q) (j : Fin k) :
    (leviIdxEquiv hkp hkq).symm (Sum.inl (Sum.inl j)) =
      Sum.inl ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkp⟩ := rfl

private theorem sigMat_submatrix_leviIdx {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q) :
    (Matrix.fromBlocks (sigMat k k) 0 0 (sigMat (p - k) (q - k))).submatrix
      (leviIdxEquiv hkp hkq) (leviIdxEquiv hkp hkq) = sigMat p q := by
  have hdiag : ∀ a b : ℕ, sigMat a b =
      Matrix.diagonal (Sum.elim (fun _ : Fin a => (1 : ℂ)) (fun _ : Fin b => -1)) := fun a b => by
    ext (i | j) (i' | j')
    · simp [sigMat, Matrix.one_apply, Matrix.diagonal_apply]
    · simp [sigMat]
    · simp [sigMat]
    · by_cases hjj : j = j'
      · subst hjj
        simp [sigMat]
      · simp [sigMat, Matrix.one_apply_ne hjj,
          Matrix.diagonal_apply_ne _ (Sum.inr_injective.ne hjj)]
  simp only [hdiag, Matrix.fromBlocks_diagonal, Matrix.submatrix_diagonal_equiv]
  refine congrArg Matrix.diagonal (funext fun x => ?_)
  rcases x with (i | j)
  · by_cases hi : i.val < k
    · simp [leviIdxEquiv, hi]
    · simp [leviIdxEquiv, hi]
  · by_cases hj : j.val < k
    · simp [leviIdxEquiv, hj]
    · simp [leviIdxEquiv, hj]

/-- Block embedding of the cuspidal Levi $GL_1(\mathbb{C})^k \times U(p - k, q - k)$ into matrices
on `Fin p ⊕ Fin q` for $k \le p$ and $k \le q$. -/
noncomputable def leviEmbed {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q) (z : Fin k → ℂˣ)
    (g₀ : Matrix (Fin (p - k) ⊕ Fin (q - k)) (Fin (p - k) ⊕ Fin (q - k)) ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  (Matrix.fromBlocks (glOneBlock z) 0 0 g₀).submatrix (leviIdxEquiv hkp hkq) (leviIdxEquiv hkp hkq)

/-- Multiplicativity of the cuspidal Levi block embedding in both factors. -/
theorem leviEmbed_mul {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q) (z₁ z₂ : Fin k → ℂˣ)
    (g₁ g₂ : Matrix (Fin (p - k) ⊕ Fin (q - k)) (Fin (p - k) ⊕ Fin (q - k)) ℂ) :
    leviEmbed hkp hkq (z₁ * z₂) (g₁ * g₂) = leviEmbed hkp hkq z₁ g₁ * leviEmbed hkp hkq z₂ g₂ := by
  unfold leviEmbed
  rw [Matrix.submatrix_mul_equiv _ _ _ (leviIdxEquiv hkp hkq) _]
  simp [Matrix.fromBlocks_multiply, glOneBlock_mul]

/-- The embedded Levi element preserves `sigMat p q` iff its core block preserves
`sigMat (p - k) (q - k)`. -/
theorem isIndefUnitary_leviEmbed {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q) (z : Fin k → ℂˣ)
    (g₀ : Matrix (Fin (p - k) ⊕ Fin (q - k)) (Fin (p - k) ⊕ Fin (q - k)) ℂ) :
    IsIndefUnitary (leviEmbed hkp hkq z g₀) ↔ IsIndefUnitary g₀ := by
  unfold IsIndefUnitary leviEmbed
  let e := leviIdxEquiv hkp hkq
  rw [← sigMat_submatrix_leviIdx hkp hkq, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv _ _ _ e _, Matrix.submatrix_mul_equiv _ _ _ e _]
  have hgl : (glOneBlock z)ᴴ * sigMat k k * glOneBlock z = sigMat k k := isIndefUnitary_glOneBlock z
  constructor
  · intro h
    have hsub := congrArg (fun M => M.submatrix e.symm e.symm) h
    simp only [e, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.conjTranspose_zero,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hsub
    exact (Matrix.fromBlocks_inj.mp hsub).2.2.2
  · intro hg₀
    congr 1
    simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hgl, hg₀]

/-! ### 2. Connected Compact Centralizers, Trivial $F(M)$, and Matrix Weyl Action -/

/-- Polar decomposition map $(t, u) \mapsto e^t u \in \mathbb{C}^\times$. -/
noncomputable def polarUnit (t : ℝ) (u : Circle) : ℂˣ :=
  Units.mk0 ((Real.exp t : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t)) *
    Units.mk0 (u : ℂ) (Circle.coe_ne_zero u)

/-- Matrix embedding of the real split torus $\mathfrak{a}_M \simeq \mathbb{R}^k$ into $U(p, q)$. -/
noncomputable def splitTorusMat {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q)
    (t : Fin k → ℝ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  leviEmbed hkp hkq (fun j => polarUnit (t j) 1) 1

/-- The split torus embedding converts vector addition into matrix multiplication. -/
theorem splitTorusMat_add {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q) (s t : Fin k → ℝ) :
    splitTorusMat hkp hkq (s + t) = splitTorusMat hkp hkq s * splitTorusMat hkp hkq t := by
  unfold splitTorusMat
  have hmul : (fun j => polarUnit ((s + t) j) 1) =
      (fun j => polarUnit (s j) 1) * (fun j => polarUnit (t j) 1) := by
    ext j
    simp [polarUnit, Real.exp_add]
  rw [hmul, ← leviEmbed_mul, mul_one]

/-- Block-diagonal embedding of $(S^1)^k \times U(p - k) \times U(q - k)$ into $U(p, q)$. -/
noncomputable def cptCentEmbed {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q) (u : Fin k → Circle)
    (up : Matrix (Fin (p - k)) (Fin (p - k)) ℂ) (uq : Matrix (Fin (q - k)) (Fin (q - k)) ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  leviEmbed hkp hkq (fun j => polarUnit 0 (u j)) (Matrix.fromBlocks up 0 0 uq)

private theorem star_inv_circle (u : Circle) : (star (u : ℂ))⁻¹ = (u : ℂ) := by
  have hmul : (u : ℂ) * star (u : ℂ) = 1 := by
    rw [mul_comm]
    simpa using Circle.coe_inv_eq_conj u ▸ inv_mul_cancel₀ (Circle.coe_ne_zero u)
  exact inv_eq_of_mul_eq_one_left hmul

private theorem glOneBlock_circle {k : ℕ} (u : Fin k → Circle) :
    glOneBlock (fun j => polarUnit 0 (u j)) =
      Matrix.fromBlocks (Matrix.diagonal (fun j => (u j : ℂ))) 0
        0 (Matrix.diagonal (fun j => (u j : ℂ))) := by
  have hp : ∀ j, (((polarUnit 0 (u j) : ℂˣ) : ℂ) + (star ((polarUnit 0 (u j) : ℂˣ) : ℂ))⁻¹) / 2 =
      (u j : ℂ) := fun j => by
    simp only [polarUnit, Real.exp_zero, Complex.ofReal_one, Units.val_mul, Units.val_mk0,
      one_mul, star_inv_circle (u j)]
    ring
  have hm : ∀ j, (((polarUnit 0 (u j) : ℂˣ) : ℂ) - (star ((polarUnit 0 (u j) : ℂˣ) : ℂ))⁻¹) / 2 =
      0 := fun j => by
    simp only [polarUnit, Real.exp_zero, Complex.ofReal_one, Units.val_mul, Units.val_mk0,
      one_mul, star_inv_circle (u j)]
    ring
  unfold glOneBlock
  refine Matrix.fromBlocks_inj.mpr ⟨congrArg Matrix.diagonal (funext hp), ?_, ?_,
    congrArg Matrix.diagonal (funext hp)⟩
  · rw [← Matrix.diagonal_zero]
    exact congrArg Matrix.diagonal (funext hm)
  · rw [← Matrix.diagonal_zero]
    exact congrArg Matrix.diagonal (funext hm)

private theorem offDiag_zero_of_cpt_indef {p q : ℕ}
    {m : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (hu : m ∈ Matrix.unitaryGroup (Fin p ⊕ Fin q) ℂ) (hi : IsIndefUnitary m) :
    (∀ i j, m (Sum.inl i) (Sum.inr j) = 0) ∧ (∀ j i, m (Sum.inr j) (Sum.inl i) = 0) := by
  have hmul : m * mᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hu
  have hcomm : sigMat p q * m = m * sigMat p q := by
    calc
      sigMat p q * m = (m * mᴴ) * sigMat p q * m := by rw [hmul, Matrix.one_mul]
      _ = m * (mᴴ * sigMat p q * m) := by simp only [Matrix.mul_assoc]
      _ = m * sigMat p q := by rw [hi]
  rw [← Matrix.fromBlocks_toBlocks m, sigMat, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply] at hcomm
  have hinj := Matrix.fromBlocks_inj.mp hcomm
  refine ⟨fun i j => ?_, fun j i => ?_⟩
  · have he := congrFun (congrFun hinj.2.1 i) j
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_neg, Matrix.mul_one, Matrix.neg_apply] at he
    change m (Sum.inl i) (Sum.inr j) = -m (Sum.inl i) (Sum.inr j) at he
    exact (mul_eq_zero.mp (by linear_combination he :
      (2 : ℂ) * m (Sum.inl i) (Sum.inr j) = 0)).resolve_left two_ne_zero
  · have he := congrFun (congrFun hinj.2.2.1 j) i
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.neg_mul, Matrix.one_mul, Matrix.neg_apply] at he
    change -m (Sum.inr j) (Sum.inl i) = m (Sum.inr j) (Sum.inl i) at he
    exact (mul_eq_zero.mp (by linear_combination -he :
      (2 : ℂ) * m (Sum.inr j) (Sum.inl i) = 0)).resolve_left two_ne_zero

private theorem zero_of_comm_diag {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} {d : I → ℂ}
    (h : A * Matrix.diagonal d = Matrix.diagonal d * A) {r c : I} (hne : d r ≠ d c) :
    A r c = 0 := by
  have hrc := congrFun (congrFun h r) c
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hrc
  exact (mul_eq_zero.mp (by linear_combination hrc :
    (d c - d r) * A r c = 0)).resolve_left (sub_ne_zero.mpr hne.symm)

private theorem real_sinh_cosh_ne :
    (((Real.exp 1 : ℝ) : ℂ) - (star ((Real.exp 1 : ℝ) : ℂ))⁻¹) / 2 ≠ 0 ∧
      (((Real.exp 1 : ℝ) : ℂ) + (star ((Real.exp 1 : ℝ) : ℂ))⁻¹) / 2 ≠ 1 := by
  have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  refine ⟨?_, ?_⟩
  · rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Ne, Complex.ofReal_eq_zero]
    linarith [inv_lt_one_of_one_lt₀ hgt]
  · rw [← sub_ne_zero, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_inv,
      ← Complex.ofReal_add, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Ne, Complex.ofReal_eq_zero]
    have hpos : (0 : ℝ) < Real.exp 1 := lt_trans zero_lt_one hgt
    have hsq : 0 < (Real.exp 1 - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hgt)
    have hmul : Real.exp 1 * ((Real.exp 1 + (Real.exp 1)⁻¹) / 2 - 1) * 2 =
        (Real.exp 1 - 1) ^ 2 := by
      field_simp
      ring
    nlinarith

private theorem diag_circle_unitary {n : ℕ} (v : Fin n → Circle) :
    (Matrix.diagonal (fun i => (v i : ℂ)))ᴴ * Matrix.diagonal (fun i => (v i : ℂ)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.one_apply_eq]
    simpa using Circle.coe_inv_eq_conj (v i) ▸ inv_mul_cancel₀ (Circle.coe_ne_zero (v i))
  · simp [Matrix.diagonal_conjTranspose, hij]

/-- Compact Cartan centralizer $Z_K(\mathfrak{h}) = Z_K(\mathfrak{a}_M \oplus \mathfrak{t}_M)$
inside $K = U(p) \times U(q)$. -/
def cartanCentSet {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q) :
    Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :=
  {m | m ∈ Matrix.unitaryGroup (Fin p ⊕ Fin q) ℂ ∧ IsIndefUnitary m ∧
    (∀ t : Fin k → ℝ, m * splitTorusMat hkp hkq t = splitTorusMat hkp hkq t * m) ∧
    ∀ (vp : Fin (p - k) → Circle) (vq : Fin (q - k) → Circle),
      m * cptCentEmbed hkp hkq 1 (Matrix.diagonal (fun i => (vp i : ℂ)))
            (Matrix.diagonal (fun i => (vq i : ℂ))) =
        cptCentEmbed hkp hkq 1 (Matrix.diagonal (fun i => (vp i : ℂ)))
          (Matrix.diagonal (fun i => (vq i : ℂ))) * m}

/-- Exact torus parameterization of the compact Cartan centralizer $Z_K(\mathfrak{h})$. -/
theorem mem_cartanCentSet_iff {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q)
    (m : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) : m ∈ cartanCentSet hkp hkq ↔
      ∃ (u : Fin k → Circle) (vp : Fin (p - k) → Circle) (vq : Fin (q - k) → Circle),
        m = cptCentEmbed hkp hkq u (Matrix.diagonal (fun i => (vp i : ℂ)))
              (Matrix.diagonal (fun i => (vq i : ℂ))) := by
  constructor
  · rintro ⟨hu, hi, hsplit, hcore⟩
    let e := leviIdxEquiv hkp hkq
    let M := m.submatrix e.symm e.symm
    have hm_sub : m = M.submatrix e e := by simp [M, Matrix.submatrix_submatrix]
    have hoff := offDiag_zero_of_cpt_indef hu hi
    let iCirc : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
    have hi_ne : (iCirc : ℂ) ≠ 1 := fun h => by simpa [iCirc] using congrArg Complex.im h
    have hcore_comm : ∀ (vp : Fin (p - k) → Circle) (vq : Fin (q - k) → Circle),
        M * Matrix.diagonal (Sum.elim (Sum.elim (fun _ => (1 : ℂ)) (fun _ => 1))
          (Sum.elim (fun i => (vp i : ℂ)) (fun i => (vq i : ℂ)))) =
        Matrix.diagonal (Sum.elim (Sum.elim (fun _ => (1 : ℂ)) (fun _ => 1))
          (Sum.elim (fun i => (vp i : ℂ)) (fun i => (vq i : ℂ)))) * M := by
      intro vp vq
      have hc := hcore vp vq
      unfold cptCentEmbed leviEmbed at hc
      change m * (Matrix.fromBlocks (glOneBlock fun j => polarUnit 0 ((1 : Fin k → Circle) j)) 0 0
          (Matrix.fromBlocks (Matrix.diagonal fun i => (vp i : ℂ)) 0
            0 (Matrix.diagonal fun i => (vq i : ℂ)))).submatrix e e =
        (Matrix.fromBlocks (glOneBlock fun j => polarUnit 0 ((1 : Fin k → Circle) j)) 0 0
          (Matrix.fromBlocks (Matrix.diagonal fun i => (vp i : ℂ)) 0
            0 (Matrix.diagonal fun i => (vq i : ℂ)))).submatrix e e * m at hc
      rw [glOneBlock_circle, hm_sub, Matrix.submatrix_mul_equiv _ _ _ e _,
        Matrix.submatrix_mul_equiv _ _ _ e _] at hc
      have hsub := congrArg (fun X => X.submatrix e.symm e.symm) hc
      simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id,
        Pi.one_apply, Circle.coe_one, Matrix.fromBlocks_diagonal] using hsub
    have hkill_inr : ∀ r s, r ≠ Sum.inr s → M r (Sum.inr s) = 0 ∧ M (Sum.inr s) r = 0 := by
      intro r s hrs
      let vp_s : Fin (p - k) → Circle := s.elim (fun p' => Pi.mulSingle p' iCirc) (fun _ => 1)
      let vq_s : Fin (q - k) → Circle := s.elim (fun _ => 1) (fun q' => Pi.mulSingle q' iCirc)
      have hcomm := hcore_comm vp_s vq_s
      have hd : Sum.elim (Sum.elim (fun _ : Fin k => (1 : ℂ)) (fun _ : Fin k => 1))
          (Sum.elim (fun i => (vp_s i : ℂ)) (fun i => (vq_s i : ℂ))) r = 1 := by
        rcases s with (p' | q')
        · rcases r with ((_ | _) | (p'' | _))
          · rfl
          · rfl
          · simp [vp_s, Pi.mulSingle_eq_of_ne (show p'' ≠ p' from fun h => hrs (by rw [h]))]
          · simp [vq_s]
        · rcases r with ((_ | _) | (_ | q''))
          · rfl
          · rfl
          · simp [vp_s]
          · simp [vq_s, Pi.mulSingle_eq_of_ne (show q'' ≠ q' from fun h => hrs (by rw [h]))]
      have hs : Sum.elim (Sum.elim (fun _ : Fin k => (1 : ℂ)) (fun _ : Fin k => 1))
          (Sum.elim (fun i => (vp_s i : ℂ)) (fun i => (vq_s i : ℂ))) (Sum.inr s) = iCirc := by
        rcases s with (p' | q')
        · simp [vp_s]
        · simp [vq_s]
      exact ⟨zero_of_comm_diag hcomm (hd.trans_ne (hi_ne.symm.trans_eq hs.symm)),
        zero_of_comm_diag hcomm (hs.trans_ne (hi_ne.trans_eq hd.symm))⟩
    let B₁ : Matrix (Fin k) (Fin k) ℂ := fun i j => M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j))
    let B₂ : Matrix (Fin k) (Fin k) ℂ := fun i j => M (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j))
    have hM11_eq : M.toBlocks₁₁ = Matrix.fromBlocks B₁ 0 0 B₂ := by
      ext (i | i) (j | j)
      · rfl
      · simpa [Matrix.toBlocks₁₁, M, e, leviIdxEquiv] using
          hoff.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkp⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkq⟩
      · simpa [Matrix.toBlocks₁₁, M, e, leviIdxEquiv] using
          hoff.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkq⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkp⟩
      · rfl
    let c₀ : ℂ := (((Real.exp 1 : ℝ) : ℂ) + (star ((Real.exp 1 : ℝ) : ℂ))⁻¹) / 2
    let s₀ : ℂ := (((Real.exp 1 : ℝ) : ℂ) - (star ((Real.exp 1 : ℝ) : ℂ))⁻¹) / 2
    have hblk : ∀ j : Fin k, (B₁ * Matrix.diagonal (fun j' => if j' = j then c₀ else 1) =
          Matrix.diagonal (fun j' => if j' = j then c₀ else 1) * B₁ ∧
        B₂ * Matrix.diagonal (fun j' => if j' = j then c₀ else 1) =
          Matrix.diagonal (fun j' => if j' = j then c₀ else 1) * B₂) ∧
        B₁ * Matrix.diagonal (fun j' => if j' = j then s₀ else 0) =
          Matrix.diagonal (fun j' => if j' = j then s₀ else 0) * B₂ := by
      intro j
      have ht0 := hsplit (Pi.single j (1 : ℝ) : Fin k → ℝ)
      unfold splitTorusMat leviEmbed at ht0
      change m * (Matrix.fromBlocks
          (glOneBlock fun j' => polarUnit ((Pi.single j (1 : ℝ) : Fin k → ℝ) j') 1) 0 0 1).submatrix
          e e =
        (Matrix.fromBlocks
          (glOneBlock fun j' => polarUnit ((Pi.single j (1 : ℝ) : Fin k → ℝ) j') 1) 0 0 1).submatrix
          e e * m at ht0
      rw [hm_sub, Matrix.submatrix_mul_equiv _ _ _ e _,
        Matrix.submatrix_mul_equiv _ _ _ e _] at ht0
      have ht := congrArg (fun X => X.submatrix e.symm e.symm) ht0
      simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at ht
      rw [← Matrix.fromBlocks_toBlocks M, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply] at ht
      have h11 := (Matrix.fromBlocks_inj.mp ht).1
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero] at h11
      have hg : glOneBlock (fun j' => polarUnit ((Pi.single j (1 : ℝ) : Fin k → ℝ) j') 1) =
          Matrix.fromBlocks (Matrix.diagonal fun j' => if j' = j then c₀ else 1)
            (Matrix.diagonal fun j' => if j' = j then s₀ else 0)
            (Matrix.diagonal fun j' => if j' = j then s₀ else 0)
            (Matrix.diagonal fun j' => if j' = j then c₀ else 1) := by
        unfold glOneBlock
        refine Matrix.fromBlocks_inj.mpr ⟨congrArg Matrix.diagonal (funext fun j' => ?_),
          congrArg Matrix.diagonal (funext fun j' => ?_),
          congrArg Matrix.diagonal (funext fun j' => ?_),
          congrArg Matrix.diagonal (funext fun j' => ?_)⟩
        · by_cases hjj : j' = j
          · simp [hjj, polarUnit, c₀]
          · simp [hjj, polarUnit]
        · by_cases hjj : j' = j
          · simp [hjj, polarUnit, s₀]
          · simp [hjj, polarUnit]
        · by_cases hjj : j' = j
          · simp [hjj, polarUnit, s₀]
          · simp [hjj, polarUnit]
        · by_cases hjj : j' = j
          · simp [hjj, polarUnit, c₀]
          · simp [hjj, polarUnit]
      rw [hM11_eq, hg, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h11
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h11
      rcases Matrix.fromBlocks_inj.mp h11 with ⟨hc1, hs12, _, hc2⟩
      exact ⟨⟨hc1, hc2⟩, hs12⟩
    let d : Fin k → ℂ := fun j => B₁ j j
    let dp : Fin (p - k) → ℂ := fun i => M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))
    let dq : Fin (q - k) → ℂ := fun i => M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i))
    have hB1_diag : B₁ = Matrix.diagonal d := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [d]
      · simpa [Matrix.diagonal_apply_ne _ hij] using zero_of_comm_diag (hblk j).1.1 (by
          simp only [hij, ↓reduceIte]
          exact real_sinh_cosh_ne.2.symm)
    have hB2_diag : B₂ = Matrix.diagonal d := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hs := congrFun (congrFun (hblk i).2 i) i
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, ↓reduceIte, Matrix.diagonal_apply_eq,
          d] at hs ⊢
        exact (mul_eq_zero.mp (by linear_combination -hs :
          s₀ * (B₂ i i - B₁ i i) = 0)).resolve_left real_sinh_cosh_ne.1 |> sub_eq_zero.mp
      · simpa [Matrix.diagonal_apply_ne _ hij] using zero_of_comm_diag (hblk j).1.2 (by
          simp only [hij, ↓reduceIte]
          exact real_sinh_cosh_ne.2.symm)
    have hM22 : M.toBlocks₂₂ = Matrix.fromBlocks (Matrix.diagonal dp) 0 0 (Matrix.diagonal dq) := by
      ext (p₁ | q₁) (p₂ | q₂)
      · by_cases hpp : p₁ = p₂
        · subst hpp
          simp [Matrix.toBlocks₂₂, dp]
        · simpa [Matrix.toBlocks₂₂, Matrix.diagonal_apply_ne _ hpp] using
            (hkill_inr (Sum.inr (Sum.inl p₁)) (Sum.inl p₂)
              (fun h => hpp (Sum.inl.inj (Sum.inr.inj h)))).1
      · simpa [Matrix.toBlocks₂₂] using (hkill_inr (Sum.inr (Sum.inl p₁)) (Sum.inr q₂) (by simp)).1
      · simpa [Matrix.toBlocks₂₂] using (hkill_inr (Sum.inr (Sum.inr q₁)) (Sum.inl p₂) (by simp)).1
      · by_cases hqq : q₁ = q₂
        · subst hqq
          simp [Matrix.toBlocks₂₂, dq]
        · simpa [Matrix.toBlocks₂₂, Matrix.diagonal_apply_ne _ hqq] using
            (hkill_inr (Sum.inr (Sum.inr q₁)) (Sum.inr q₂)
              (fun h => hqq (Sum.inr.inj (Sum.inr.inj h)))).1
    have hM_eq : M = Matrix.fromBlocks
        (Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d)) 0 0
        (Matrix.fromBlocks (Matrix.diagonal dp) 0 0 (Matrix.diagonal dq)) := by
      rw [← Matrix.fromBlocks_toBlocks M, hM11_eq, hB1_diag, hB2_diag, hM22]
      refine Matrix.fromBlocks_inj.mpr ⟨rfl, ?_, ?_, rfl⟩
      · ext r s
        exact (hkill_inr (Sum.inl r) s (by simp)).1
      · ext s r
        exact (hkill_inr (Sum.inl r) s (by simp)).2
    have hM_unit : Mᴴ * M = 1 := by
      have hu1 : mᴴ * m = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
      simp only [M, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e.symm _,
        hu1, Matrix.submatrix_one_equiv]
    rw [hM_eq] at hM_unit
    simp only [Matrix.fromBlocks_diagonal, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal] at hM_unit
    have hnorm_of_one : ∀ {z : ℂ}, star z * z = 1 → z ∈ Metric.sphere (0 : ℂ) 1 := fun {z} hz => by
      rw [mem_sphere_zero_iff_norm]
      have hre := congrArg Complex.re hz
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
        Complex.normSq_eq_norm_sq] at hre
      nlinarith [norm_nonneg z]
    let u : Fin k → Circle := fun j => ⟨d j, hnorm_of_one (by
      simpa using congrFun (congrFun hM_unit (Sum.inl (Sum.inl j))) (Sum.inl (Sum.inl j)))⟩
    let vp : Fin (p - k) → Circle := fun i => ⟨dp i, hnorm_of_one (by
      simpa using congrFun (congrFun hM_unit (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inl i)))⟩
    let vq : Fin (q - k) → Circle := fun i => ⟨dq i, hnorm_of_one (by
      simpa using congrFun (congrFun hM_unit (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr i)))⟩
    refine ⟨u, vp, vq, ?_⟩
    unfold cptCentEmbed leviEmbed
    rw [glOneBlock_circle]
    change m = (Matrix.fromBlocks
      (Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d)) 0 0
      (Matrix.fromBlocks (Matrix.diagonal dp) 0 0 (Matrix.diagonal dq))).submatrix e e
    rw [← hM_eq]
    exact hm_sub
  · rintro ⟨u, vp, vq, rfl⟩
    have hp_s := diag_circle_unitary vp
    have hq_s := diag_circle_unitary vq
    have hgl_u : (glOneBlock (fun j => polarUnit 0 (u j)))ᴴ *
        glOneBlock (fun j => polarUnit 0 (u j)) = 1 := by
      rw [glOneBlock_circle, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        diag_circle_unitary u, Matrix.fromBlocks_one]
    refine ⟨?_, (isIndefUnitary_leviEmbed hkp hkq _ _).mpr ?_, fun t => ?_, fun wp wq => ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff']
      unfold cptCentEmbed leviEmbed
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv _ _ _ (leviIdxEquiv hkp hkq) _]
      simp only [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        hgl_u, hp_s, hq_s, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
    · simp only [IsIndefUnitary, sigMat, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_zero, hp_s, hq_s]
    · unfold cptCentEmbed splitTorusMat
      rw [← leviEmbed_mul, ← leviEmbed_mul, mul_comm (fun j => polarUnit 0 (u j)),
        Matrix.mul_one, Matrix.one_mul]
    · unfold cptCentEmbed
      rw [← leviEmbed_mul, ← leviEmbed_mul, mul_comm (fun j => polarUnit 0 (u j))]
      congr 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [Matrix.diagonal_mul_diagonal, mul_comm]

/-- Path-connectedness of the compact Cartan centralizer $Z_K(\mathfrak{h})$ in $U(p, q)$. -/
theorem isPathConnected_cartanCent {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q) :
    IsPathConnected (cartanCentSet hkp hkq) := by
  let f : (Fin k → Circle) × (Fin (p - k) → Circle) × (Fin (q - k) → Circle) →
      Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
    fun x => cptCentEmbed hkp hkq x.1 (Matrix.diagonal (fun i => (x.2.1 i : ℂ)))
      (Matrix.diagonal (fun i => (x.2.2 i : ℂ)))
  have hcont : Continuous f := by
    refine continuous_pi fun r => continuous_pi fun c => ?_
    by_cases hrc : r = c
    · subst hrc
      have hdiag_f : ∀ x : (Fin k → Circle) × (Fin (p - k) → Circle) × (Fin (q - k) → Circle),
          f x r r = Sum.elim (Sum.elim (fun j => (x.1 j : ℂ)) (fun j => (x.1 j : ℂ)))
            (Sum.elim (fun i => (x.2.1 i : ℂ)) (fun i => (x.2.2 i : ℂ)))
            (leviIdxEquiv hkp hkq r) := fun x => by
        simp [f, cptCentEmbed, leviEmbed, glOneBlock_circle, Matrix.fromBlocks_diagonal]
      simp only [hdiag_f]
      rcases leviIdxEquiv hkp hkq r with ((j | j) | (p' | q'))
      · exact Continuous.comp continuous_subtype_val ((continuous_apply j).comp continuous_fst)
      · exact Continuous.comp continuous_subtype_val ((continuous_apply j).comp continuous_fst)
      · exact Continuous.comp continuous_subtype_val
          ((continuous_apply p').comp (continuous_fst.comp continuous_snd))
      · exact Continuous.comp continuous_subtype_val
          ((continuous_apply q').comp (continuous_snd.comp continuous_snd))
    · have hzero_f : ∀ x, f x r c = 0 := fun x => by
        simp [f, cptCentEmbed, leviEmbed, glOneBlock_circle, Matrix.fromBlocks_diagonal, hrc]
      simp only [hzero_f]
      exact continuous_const
  have himg : f '' Set.univ = cartanCentSet hkp hkq := by
    ext m
    rw [mem_cartanCentSet_iff]
    simp only [Set.mem_image, Set.mem_univ, true_and, Prod.exists, f]
    exact ⟨fun ⟨u, vp, vq, h⟩ => ⟨u, vp, vq, h.symm⟩, fun ⟨u, vp, vq, h⟩ => ⟨u, vp, vq, h.symm⟩⟩
  rw [← himg]
  exact isPathConnected_univ.image hcont

/-- Triviality of the analytic component group of every cuspidal Levi subgroup of $U(p, q)$. -/
theorem analyticCompCard_eq_one {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q) :
    Nat.card (ConnectedComponents (cartanCentSet hkp hkq)) = 1 := by
  have hconn : ConnectedSpace (cartanCentSet hkp hkq) :=
    isConnected_iff_connectedSpace.mp (isPathConnected_cartanCent hkp hkq).isConnected
  exact Nat.card_unique

/-- Compact Weyl sign-reflection matrix in $U(k) \times U(k) \subset U(k, k)$. -/
def glSignFlip {k : ℕ} (ε : Fin k → Bool) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
  Matrix.fromBlocks 1 0 0 (Matrix.diagonal (fun j => if ε j then (1 : ℂ) else -1))

/-- Compact sign-reflection conjugation fixes $S^1$ characters and negates split coordinates. -/
theorem glSignFlip_conj_polar {k : ℕ} (ε : Fin k → Bool) (t : Fin k → ℝ) (u : Fin k → Circle) :
    (glSignFlip ε)ᴴ * glOneBlock (fun j => polarUnit (t j) (u j)) * glSignFlip ε =
      glOneBlock (fun j => polarUnit (if ε j then t j else -t j) (u j)) := by
  have hexp_s : ∀ x : ℝ, (star ((Real.exp x : ℝ) : ℂ))⁻¹ = ((Real.exp x : ℝ) : ℂ)⁻¹ := fun x => by
    rw [RCLike.star_def, Complex.conj_ofReal]
  have hp : ∀ i : Fin k, ((polarUnit (t i) (u i) : ℂ) + (star (polarUnit (t i) (u i) : ℂ))⁻¹) / 2 =
      ((polarUnit (if ε i then t i else -t i) (u i) : ℂ) +
        (star (polarUnit (if ε i then t i else -t i) (u i) : ℂ))⁻¹) / 2 := fun i => by
    cases ε i
    · simp only [polarUnit, Units.val_mul, Units.val_mk0, star_mul, mul_inv, star_inv_circle (u i),
        Bool.false_eq_true, ↓reduceIte, Real.exp_neg, Complex.ofReal_inv, star_inv₀, hexp_s,
        inv_inv]
      ring
    · simp
  have hm : ∀ i : Fin k, ((polarUnit (t i) (u i) : ℂ) - (star (polarUnit (t i) (u i) : ℂ))⁻¹) / 2 *
        (if ε i then 1 else -1) = ((polarUnit (if ε i then t i else -t i) (u i) : ℂ) -
        (star (polarUnit (if ε i then t i else -t i) (u i) : ℂ))⁻¹) / 2 := fun i => by
    cases ε i
    · simp only [polarUnit, Units.val_mul, Units.val_mk0, star_mul, mul_inv, star_inv_circle (u i),
        Bool.false_eq_true, ↓reduceIte, Real.exp_neg, Complex.ofReal_inv, star_inv₀, hexp_s,
        inv_inv]
      ring
    · simp
  unfold glSignFlip glOneBlock
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.diagonal_conjTranspose,
    Pi.star_apply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  refine Matrix.fromBlocks_inj.mpr ⟨congrArg Matrix.diagonal (funext hp),
    congrArg Matrix.diagonal (funext hm), congrArg Matrix.diagonal (funext fun i => ?_),
    congrArg Matrix.diagonal (funext fun i => ?_)⟩
  · rw [← hm i]
    cases ε i
    · simp only [Bool.false_eq_true, ↓reduceIte, star_neg, star_one]
      ring
    · simp
  · rw [← hp i]
    cases ε i
    · simp only [Bool.false_eq_true, ↓reduceIte, star_neg, star_one]
      ring
    · simp

/-! ### 3. Non-Degenerate Limits of Discrete Series on $U(p_0, q_0)$ -/

/-- Pure-data Harish-Chandra / Hecht-Schmid limit of discrete series parameter for $U(p_0, q_0)$. -/
structure LimitDSParam (p₀ q₀ : ℕ) where
  /-- Doubled Harish-Chandra integer weights $2\lambda_i$ on the core Cartan subalgebra. -/
  doubledLam : Fin (p₀ + q₀) → ℤ
  /-- Compact-root signature indicator (`true` on $U(p_0)$, `false` on $U(q_0)$). -/
  cptSign : Fin (p₀ + q₀) → Bool

/-- Extensionality for limit of discrete series parameters. -/
@[scoped ext]
theorem limitDSParam_ext {p₀ q₀ : ℕ} {L₁ L₂ : LimitDSParam p₀ q₀}
    (hlam : L₁.doubledLam = L₂.doubledLam) (hsgn : L₁.cptSign = L₂.cptSign) : L₁ = L₂ := by
  cases L₁
  cases L₂
  congr

/-- Hecht-Schmid non-degeneracy predicate for a limit of discrete series on $U(p_0, q_0)$. -/
def IsNondegLimit {p₀ q₀ : ℕ} (L : LimitDSParam p₀ q₀) : Prop :=
  Antitone L.doubledLam ∧ (∀ i : Fin (p₀ + q₀), Odd (L.doubledLam i + (p₀ + q₀ : ℤ))) ∧
    (Finset.univ.filter (fun i => L.cptSign i = true)).card = p₀ ∧
    ∀ i j : Fin (p₀ + q₀), i ≠ j → L.doubledLam i = L.doubledLam j → L.cptSign i ≠ L.cptSign j

/-- At most $2$ doubled Harish-Chandra coordinates can share any common value $m$. -/
theorem card_wall_le_two {p₀ q₀ : ℕ} {L : LimitDSParam p₀ q₀} (hL : IsNondegLimit L) (m : ℤ) :
    (Finset.univ.filter (fun i => L.doubledLam i = m)).card ≤ 2 := by
  let S := Finset.univ.filter (fun i : Fin (p₀ + q₀) => L.doubledLam i = m)
  have hinj : Set.InjOn L.cptSign (S : Set (Fin (p₀ + q₀))) := by
    intro i hi j hj hsign
    by_contra hij
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hi hj
    exact hL.2.2.2 i j hij (hi.trans hj.symm) hsign
  simpa [S] using (Finset.card_image_of_injOn hinj).symm.trans_le
    (Finset.card_le_univ (S.image L.cptSign))

/-- Genuine Harish-Chandra discrete series parameters on $U(p_0, q_0)$. -/
def IsStrictDS {p₀ q₀ : ℕ} (L : LimitDSParam p₀ q₀) : Prop :=
  IsNondegLimit L ∧ StrictAnti L.doubledLam

/-- Strict anti-monotonicity automatically discharges Hecht-Schmid wall non-degeneracy vacuously. -/
theorem isStrictDS_iff {p₀ q₀ : ℕ} (L : LimitDSParam p₀ q₀) :
    IsStrictDS L ↔ StrictAnti L.doubledLam ∧
      (∀ i : Fin (p₀ + q₀), Odd (L.doubledLam i + (p₀ + q₀ : ℤ))) ∧
      (Finset.univ.filter (fun i => L.cptSign i = true)).card = p₀ := by
  refine ⟨fun ⟨hL, hs⟩ => ⟨hs, hL.2.1, hL.2.2.1⟩,
    fun ⟨hs, ho, hc⟩ => ⟨⟨hs.antitone, ho, hc, ?_⟩, hs⟩⟩
  intro i j hij heq
  exact False.elim (hij (hs.injective heq))

/-! ### 4. Standard Tempered Induction Parameters and Hyperoctahedral Weyl Uniqueness -/

/-- Standard tempered induction parameter on $GL_1(\mathbb{C})^k \times U(p - k, q - k)$. -/
structure TemperedIndParam (p q k : ℕ) where
  /-- Discrete integer character weights $m_j$ on the $k$ split-complex factors. -/
  leviChar : Fin k → ℤ
  /-- Continuous imaginary spectral parameters $\nu_j \in \mathbb{R}$ on the split torus. -/
  leviNu : Fin k → ℝ
  /-- Core Hecht-Schmid limit of discrete series parameter on $U(p - k, q - k)$. -/
  coreLimit : LimitDSParam (p - k) (q - k)

/-- Extensionality for standard tempered induction parameters. -/
@[scoped ext]
theorem temperedIndParam_ext {p q k : ℕ} {T₁ T₂ : TemperedIndParam p q k}
    (hc : T₁.leviChar = T₂.leviChar) (hn : T₁.leviNu = T₂.leviNu)
    (hl : T₁.coreLimit = T₂.coreLimit) : T₁ = T₂ := by
  cases T₁
  cases T₂
  congr

/-- Knapp-Zuckerman basic tempered admissibility on $U(p, q)$. -/
def IsBasicTempered {p q k : ℕ} (T : TemperedIndParam p q k) : Prop :=
  k ≤ p ∧ k ≤ q ∧ IsNondegLimit T.coreLimit ∧ ∀ j : Fin k,
      T.leviNu j ≠ 0 ∨ Even (T.leviChar j + (p + q : ℤ)) ∨
        ∃ l : Fin ((p - k) + (q - k)), T.leviChar j = T.coreLimit.doubledLam l

/-- Hyperoctahedral Levi Weyl equivalence on standard tempered induction parameters. -/
def TemperedWeylEquiv {p q k : ℕ} (T₁ T₂ : TemperedIndParam p q k) : Prop :=
  T₁.coreLimit = T₂.coreLimit ∧ ∃ (σ : Equiv.Perm (Fin k)) (ε : Fin k → Bool), ∀ j : Fin k,
        T₁.leviChar (σ j) = T₂.leviChar j ∧
          T₁.leviNu (σ j) = (if ε j then T₂.leviNu j else -T₂.leviNu j)

/-- Reflexivity of hyperoctahedral Levi Weyl equivalence. -/
theorem temperedWeylEquiv_refl {p q k : ℕ} (T : TemperedIndParam p q k) : TemperedWeylEquiv T T :=
  ⟨rfl, 1, fun _ => true, fun _ => ⟨rfl, rfl⟩⟩

/-- Symmetry of hyperoctahedral Levi Weyl equivalence. -/
theorem temperedWeylEquiv_symm {p q k : ℕ} {T₁ T₂ : TemperedIndParam p q k}
    (h : TemperedWeylEquiv T₁ T₂) : TemperedWeylEquiv T₂ T₁ := by
  rcases h with ⟨hcore, σ, ε, hσε⟩
  refine ⟨hcore.symm, σ.symm, fun j => ε (σ.symm j), fun j => ?_⟩
  rcases hσε (σ.symm j) with ⟨hc, hn⟩
  rw [σ.apply_symm_apply] at hc hn
  refine ⟨hc.symm, ?_⟩
  cases hε : ε (σ.symm j)
  · simp only [hε, Bool.false_eq_true, ↓reduceIte] at hn ⊢
    linarith
  · simp [hε, hn]

/-- Transitivity of hyperoctahedral Levi Weyl equivalence. -/
theorem temperedWeylEquiv_trans {p q k : ℕ} {T₁ T₂ T₃ : TemperedIndParam p q k}
    (h₁₂ : TemperedWeylEquiv T₁ T₂) (h₂₃ : TemperedWeylEquiv T₂ T₃) : TemperedWeylEquiv T₁ T₃ := by
  rcases h₁₂ with ⟨hc₁₂, σ₁, ε₁, h₁⟩
  rcases h₂₃ with ⟨hc₂₃, σ₂, ε₂, h₂⟩
  refine ⟨hc₁₂.trans hc₂₃, σ₁ * σ₂, fun j => ε₁ (σ₂ j) == ε₂ j, fun j => ?_⟩
  rcases h₁ (σ₂ j) with ⟨c₁, n₁⟩
  rcases h₂ j with ⟨c₂, n₂⟩
  refine ⟨c₁.trans c₂, ?_⟩
  change T₁.leviNu (σ₁ (σ₂ j)) = _
  rw [n₁, n₂]
  cases h1e : ε₁ (σ₂ j)
  · cases h2e : ε₂ j
    · simp [h1e, h2e]
    · simp [h1e, h2e]
  · cases h2e : ε₂ j
    · simp [h1e, h2e]
    · simp [h1e, h2e]

/-- Hyperoctahedral Levi Weyl equivalence preserves basic tempered admissibility. -/
theorem isBasic_of_weylEquiv {p q k : ℕ} {T₁ T₂ : TemperedIndParam p q k}
    (h : TemperedWeylEquiv T₁ T₂) : IsBasicTempered T₁ ↔ IsBasicTempered T₂ := by
  have imp : ∀ {A B : TemperedIndParam p q k},
      TemperedWeylEquiv A B → IsBasicTempered A → IsBasicTempered B := by
    intro A B ⟨hcore, σ, ε, hσε⟩ hA
    refine ⟨hA.1, hA.2.1, hcore ▸ hA.2.2.1, fun j => ?_⟩
    rcases hσε j with ⟨hc, hn⟩
    rcases hA.2.2.2 (σ j) with (hnu | hev | ⟨l, hl⟩)
    · left
      intro hz
      apply hnu
      rw [hn, hz]
      cases ε j
      · simp
      · simp
    · exact Or.inr (Or.inl (hc ▸ hev))
    · exact Or.inr (Or.inr ⟨l, hc ▸ hcore ▸ hl⟩)
  exact ⟨imp h, imp (temperedWeylEquiv_symm h)⟩

/-- Unordered multiset of folded Levi pairs $(m_j, |\nu_j|) \in \mathbb{Z} \times \mathbb{R}$. -/
noncomputable def foldedMultiset {p q k : ℕ} (T : TemperedIndParam p q k) : Multiset (ℤ × ℝ) :=
  (List.ofFn (fun j => (T.leviChar j, |T.leviNu j|)) : Multiset (ℤ × ℝ))

/-- Cardinality of the folded Levi multiset equals the split rank $k$. -/
@[scoped simp]
theorem card_foldedMultiset {p q k : ℕ} (T : TemperedIndParam p q k) :
    (foldedMultiset T).card = k := by
  simp [foldedMultiset]

private theorem exists_perm_of_ofFn_eq : ∀ {k : ℕ} {α : Type*} {f₁ f₂ : Fin k → α},
      (List.ofFn f₁ : Multiset α) = (List.ofFn f₂ : Multiset α) →
        ∃ σ : Equiv.Perm (Fin k), ∀ j : Fin k, f₁ (σ j) = f₂ j
  | 0, _, _, _, _ => ⟨1, fun j => absurd j.isLt (Nat.not_lt_zero j.val)⟩
  | k + 1, α, f₁, f₂, h => by
      classical
      have hmem : f₂ 0 ∈ (List.ofFn f₁ : Multiset α) := by
        rw [h, List.ofFn_succ, ← Multiset.cons_coe]
        exact Multiset.mem_cons_self (f₂ 0) _
      rw [Multiset.mem_coe, List.mem_ofFn] at hmem
      rcases hmem with ⟨i₀, hi₀⟩
      let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i₀
      have hstep : (List.ofFn (f₁ ∘ τ) : Multiset α) = (List.ofFn f₂ : Multiset α) :=
        (Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm τ f₁)).trans h
      rw [List.ofFn_succ, List.ofFn_succ, ← Multiset.cons_coe, ← Multiset.cons_coe] at hstep
      have hzero : (f₁ ∘ τ) 0 = f₂ 0 := by simp [τ, hi₀]
      rw [hzero, Multiset.cons_inj_right] at hstep
      rcases exists_perm_of_ofFn_eq hstep with ⟨σ', hσ'⟩
      let σ_ext : Equiv.Perm (Fin (k + 1)) := Equiv.Perm.decomposeFin.symm (0, σ')
      refine ⟨τ * σ_ext, Fin.cases (by simp [σ_ext, τ, hi₀]) fun j' => ?_⟩
      simpa [σ_ext] using hσ' j'

/-- Exact converse uniqueness (Knapp-Zuckerman Theorem 14.2 uniqueness) via folded multisets. -/
theorem weylEquiv_iff_folded {p q k : ℕ} (T₁ T₂ : TemperedIndParam p q k) :
    TemperedWeylEquiv T₁ T₂ ↔
      T₁.coreLimit = T₂.coreLimit ∧ foldedMultiset T₁ = foldedMultiset T₂ := by
  constructor
  · rintro ⟨hcore, σ, ε, hσε⟩
    refine ⟨hcore, ?_⟩
    unfold foldedMultiset
    have hfn : (fun j => (T₂.leviChar j, |T₂.leviNu j|)) =
        (fun j => (T₁.leviChar j, |T₁.leviNu j|)) ∘ σ := funext fun j => by
      rcases hσε j with ⟨hc, hn⟩
      dsimp only [Function.comp_apply]
      refine Prod.ext hc.symm ?_
      rw [hn]
      cases ε j
      · simp
      · simp
    rw [hfn]
    exact (Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm σ _)).symm
  · rintro ⟨hcore, hfold⟩
    classical
    rcases exists_perm_of_ofFn_eq hfold with ⟨σ, hσ⟩
    refine ⟨hcore, σ, fun j => decide (T₁.leviNu (σ j) = T₂.leviNu j), fun j => ?_⟩
    have hj := Prod.mk.inj (hσ j)
    refine ⟨hj.1, ?_⟩
    by_cases hnu : T₁.leviNu (σ j) = T₂.leviNu j
    · simp [hnu]
    · have hneg : T₁.leviNu (σ j) = -T₂.leviNu j := (abs_eq_abs.mp hj.2).resolve_left hnu
      simp only [hnu, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hneg

/-! ### 5. Knapp-Stein $R$-Group Order, Cayley Exhaustion, and Discrete Series Isolation -/

/-- Full $(p + q)$-element Harish-Chandra infinitesimal character multiset. -/
noncomputable def infCharMultiset {p q k : ℕ} (T : TemperedIndParam p q k) : Multiset (ℤ × ℝ) :=
  (List.ofFn (fun j => (T.leviChar j, T.leviNu j)) : Multiset (ℤ × ℝ)) +
    (List.ofFn (fun j => (T.leviChar j, -T.leviNu j)) : Multiset (ℤ × ℝ)) +
    (List.ofFn (fun l => (T.coreLimit.doubledLam l, (0 : ℝ))) : Multiset (ℤ × ℝ))

/-- Under $k \le p$ and $k \le q$, the infinitesimal character multiset has cardinality $p + q$. -/
theorem card_infCharMultiset {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q)
    (T : TemperedIndParam p q k) : (infCharMultiset T).card = p + q := by
  simp only [infCharMultiset, Multiset.card_add]
  have h1 : ((List.ofFn (fun j => (T.leviChar j, T.leviNu j)) : Multiset (ℤ × ℝ))).card = k := by
    simp
  have h2 : ((List.ofFn (fun j => (T.leviChar j, -T.leviNu j)) : Multiset (ℤ × ℝ))).card = k := by
    simp
  have h3 : ((List.ofFn (fun l => (T.coreLimit.doubledLam l, (0 : ℝ))) :
      Multiset (ℤ × ℝ))).card = (p - k) + (q - k) := by simp
  rw [h1, h2, h3]
  omega

/-- Hyperoctahedral Weyl equivalence preserves the infinitesimal character multiset. -/
theorem infChar_of_weylEquiv {p q k : ℕ} {T₁ T₂ : TemperedIndParam p q k}
    (h : TemperedWeylEquiv T₁ T₂) : infCharMultiset T₁ = infCharMultiset T₂ := by
  rcases h with ⟨hcore, σ, ε, hσε⟩
  unfold infCharMultiset
  rw [hcore]
  congr 1
  have hperm1 : ((List.ofFn (fun j => (T₁.leviChar (σ j), T₁.leviNu (σ j))) : Multiset (ℤ × ℝ))) =
      (List.ofFn (fun j => (T₁.leviChar j, T₁.leviNu j)) : Multiset (ℤ × ℝ)) :=
    Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm σ (fun j => (T₁.leviChar j, T₁.leviNu j)))
  have hperm2 : ((List.ofFn (fun j => (T₁.leviChar (σ j), -T₁.leviNu (σ j))) : Multiset (ℤ × ℝ))) =
      (List.ofFn (fun j => (T₁.leviChar j, -T₁.leviNu j)) : Multiset (ℤ × ℝ)) :=
    Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm σ (fun j => (T₁.leviChar j, -T₁.leviNu j)))
  rw [← hperm1, ← hperm2]
  have hpair : ∀ {n : ℕ} (f g u v : Fin n → ℤ × ℝ),
      (∀ j, ({f j, g j} : Multiset (ℤ × ℝ)) = {u j, v j}) →
        (List.ofFn f : Multiset (ℤ × ℝ)) + (List.ofFn g : Multiset (ℤ × ℝ)) =
          (List.ofFn u : Multiset (ℤ × ℝ)) + (List.ofFn v : Multiset (ℤ × ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        intro f g u v hp
        simp only [List.ofFn_succ, ← Multiset.cons_coe, ← Multiset.singleton_add]
        have h0 : ({f 0} : Multiset (ℤ × ℝ)) + {g 0} = {u 0} + {v 0} := by
          simpa [← Multiset.singleton_add] using hp 0
        have hih := ih (fun i => f i.succ) (fun i => g i.succ)
          (fun i => u i.succ) (fun i => v i.succ) (fun i => hp i.succ)
        calc
          ({f 0} + (List.ofFn fun i => f i.succ : Multiset (ℤ × ℝ))) +
              ({g 0} + (List.ofFn fun i => g i.succ : Multiset (ℤ × ℝ))) =
            ({f 0} + {g 0}) + ((List.ofFn fun i => f i.succ : Multiset (ℤ × ℝ)) +
              (List.ofFn fun i => g i.succ : Multiset (ℤ × ℝ))) := by abel
          _ = ({u 0} + {v 0}) + ((List.ofFn fun i => u i.succ : Multiset (ℤ × ℝ)) +
              (List.ofFn fun i => v i.succ : Multiset (ℤ × ℝ))) := by rw [h0, hih]
          _ = ({u 0} + (List.ofFn fun i => u i.succ : Multiset (ℤ × ℝ))) +
              ({v 0} + (List.ofFn fun i => v i.succ : Multiset (ℤ × ℝ))) := by abel
  refine hpair _ _ _ _ fun j => ?_
  rcases hσε j with ⟨hc, hn⟩
  rw [hc, hn]
  cases ε j
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg]
    exact Multiset.pair_comm _ _
  · simp

/-- Order $|R_T| = 2^r$ of the Knapp-Stein $R$-group on $U(p, q)$. -/
noncomputable def rGroupCard {p q k : ℕ} (T : TemperedIndParam p q k) : ℕ :=
  2 ^ ((@Finset.filter (Fin k)
    (fun j => T.leviNu j = 0 ∧ Odd (T.leviChar j + (p + q : ℤ)) ∧
      ∀ l : Fin ((p - k) + (q - k)), T.leviChar j ≠ T.coreLimit.doubledLam l)
    (Classical.decPred _) Finset.univ).image T.leviChar).card

/-- For $k \le p$, $k \le q$ and non-degenerate core, $|R_T| = 1$ iff basic tempered admissibility
holds. -/
theorem rGroupCard_eq_one_iff {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q)
    {T : TemperedIndParam p q k} (hcore : IsNondegLimit T.coreLimit) :
    rGroupCard T = 1 ↔ IsBasicTempered T := by
  unfold rGroupCard IsBasicTempered
  rw [Nat.pow_eq_one]
  simp only [OfNat.ofNat_ne_one, false_or, Finset.card_eq_zero, Finset.image_eq_empty,
    Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left]
  constructor
  · intro hemp
    refine ⟨hkp, hkq, hcore, fun j => ?_⟩
    by_cases hnu : T.leviNu j = 0
    · by_cases hev : Even (T.leviChar j + (p + q : ℤ))
      · exact Or.inr (Or.inl hev)
      · right
        right
        by_contra hno
        exact @hemp j ⟨hnu, Int.not_even_iff_odd.mp hev, fun l hl => hno ⟨l, hl⟩⟩
    · exact Or.inl hnu
  · rintro ⟨_, _, _, hbasic⟩ j ⟨hnu, hodd, havoid⟩
    rcases hbasic j with (hnz | hev | ⟨l, hl⟩)
    · exact hnz hnu
    · exact Int.not_odd_iff_even.mpr hev hodd
    · exact havoid l hl

/-- Sorted Cayley insertion of a noncompact singular wall pair $(m, m)$ with opposite compact signs
into a limit parameter on $U(p_0, q_0)$. -/
def cayleyInsert {p₀ q₀ : ℕ} (L : LimitDSParam p₀ q₀) (m : ℤ) (posBranch : Bool) :
    LimitDSParam (p₀ + 1) (q₀ + 1) where
  doubledLam i :=
    let r := (Finset.univ.filter (fun l : Fin (p₀ + q₀) => m < L.doubledLam l)).card
    if h1 : i.val < r then
      L.doubledLam ⟨i.val, Nat.lt_of_lt_of_le h1
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))⟩
    else if h2 : i.val = r ∨ i.val = r + 1 then m
    else L.doubledLam ⟨i.val - 2, by
      have hi := i.isLt
      omega⟩
  cptSign i :=
    let r := (Finset.univ.filter (fun l : Fin (p₀ + q₀) => m < L.doubledLam l)).card
    if h1 : i.val < r then
      L.cptSign ⟨i.val, Nat.lt_of_lt_of_le h1
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))⟩
    else if h2 : i.val = r then posBranch
    else if h3 : i.val = r + 1 then !posBranch
    else L.cptSign ⟨i.val - 2, by
      have hi := i.isLt
      omega⟩

private theorem exists_cayleyEquiv {p₀ q₀ : ℕ} (L : LimitDSParam p₀ q₀) (m : ℤ)
    (posBranch : Bool) : ∃ e : Fin ((p₀ + 1) + (q₀ + 1)) ≃ Fin (p₀ + q₀) ⊕ Bool,
      (∀ i, (cayleyInsert L m posBranch).doubledLam i = Sum.elim L.doubledLam (fun _ => m) (e i)) ∧
      ∀ i, (cayleyInsert L m posBranch).cptSign i =
        Sum.elim L.cptSign (fun b => cond b posBranch (!posBranch)) (e i) := by
  let cut := (Finset.univ.filter (fun l : Fin (p₀ + q₀) => m < L.doubledLam l)).card
  have hcut : cut ≤ p₀ + q₀ := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  let e : Fin ((p₀ + 1) + (q₀ + 1)) ≃ Fin (p₀ + q₀) ⊕ Bool :=
    { toFun := fun i =>
        if h1 : i.val < cut then Sum.inl ⟨i.val, Nat.lt_of_lt_of_le h1 hcut⟩
        else if h2 : i.val = cut then Sum.inr true
        else if h3 : i.val = cut + 1 then Sum.inr false
        else Sum.inl ⟨i.val - 2, by
          have hi := i.isLt
          omega⟩
      invFun := fun
        | Sum.inl l => if l.val < cut then ⟨l.val, by
            have hl := l.isLt
            omega⟩
          else ⟨l.val + 2, by
            have hl := l.isLt
            omega⟩
        | Sum.inr true => ⟨cut, by omega⟩
        | Sum.inr false => ⟨cut + 1, by omega⟩
      left_inv := fun i => by
        by_cases h1 : i.val < cut
        · simp [h1]
        · by_cases h2 : i.val = cut
          · exact Fin.ext (by simp [h2])
          · by_cases h3 : i.val = cut + 1
            · exact Fin.ext (by simp [h3])
            · have hge : ¬ i.val - 2 < cut := by omega
              simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, hge]
              exact Fin.ext (Nat.sub_add_cancel (by omega))
      right_inv := fun
        | Sum.inl l => by
            by_cases hl : l.val < cut
            · simp [hl]
            · simp only [hl, ↓reduceIte, show ¬ l.val + 2 < cut by omega,
                show l.val + 2 ≠ cut by omega, show l.val + 2 ≠ cut + 1 by omega, ↓reduceDIte,
                Sum.inl.injEq]
              exact Fin.ext (Nat.add_sub_cancel l.val 2)
        | Sum.inr true => by simp
        | Sum.inr false => by simp [show ¬ cut + 1 < cut by omega] }
  have hboth : ∀ i,
      (cayleyInsert L m posBranch).doubledLam i = Sum.elim L.doubledLam (fun _ => m) (e i) ∧
      (cayleyInsert L m posBranch).cptSign i =
        Sum.elim L.cptSign (fun b => cond b posBranch (!posBranch)) (e i) := fun i => by
    dsimp only [cayleyInsert, e, Equiv.coe_fn_mk]
    change (if _ : i.val < cut then _ else _) = _ ∧ (if _ : i.val < cut then _ else _) = _
    by_cases h1 : i.val < cut
    · simp [h1, cut]
    · by_cases h2 : i.val = cut
      · simp [h2, cut]
      · by_cases h3 : i.val = cut + 1
        · simp [h3, cut]
        · simp [h1, h2, h3, cut]
  exact ⟨e, fun i => (hboth i).1, fun i => (hboth i).2⟩

/-- Cayley insertion of an unabsorbed discrete-series-parity weight preserves non-degeneracy. -/
theorem isNondeg_cayleyInsert {p₀ q₀ : ℕ} {L : LimitDSParam p₀ q₀} (hL : IsNondegLimit L) {m : ℤ}
    (hodd : Odd (m + ((p₀ + 1) + (q₀ + 1) : ℤ))) (havoid : ∀ l : Fin (p₀ + q₀), m ≠ L.doubledLam l)
    (posBranch : Bool) : IsNondegLimit (cayleyInsert L m posBranch) := by
  let cut := (Finset.univ.filter (fun l : Fin (p₀ + q₀) => m < L.doubledLam l)).card
  have hr_le : cut ≤ p₀ + q₀ := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hlt_cut : ∀ l : Fin (p₀ + q₀), l.val < cut → m < L.doubledLam l := fun l hl => by
    by_contra hle
    have hsub : Finset.univ.filter (fun x : Fin (p₀ + q₀) => m < L.doubledLam x) ⊆
        Finset.univ.filter (fun x : Fin (p₀ + q₀) => x.val < l.val) := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_contra hge
      have hxle := hL.1 (Fin.le_def.mpr (not_lt.mp hge))
      have hml := not_lt.mp hle
      omega
    have hcard := Finset.card_le_card hsub
    have hlt_c : (Finset.univ.filter (fun x : Fin (p₀ + q₀) => x.val < l.val)).card = l.val := by
      simpa using Finset.card_bij (fun x hx => (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin l.val))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq))
        (fun y _ => ⟨⟨y.val, Nat.lt_trans y.isLt l.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, rfl⟩)
    change cut ≤ _ at hcard
    omega
  have hgt_cut : ∀ l : Fin (p₀ + q₀), cut ≤ l.val → L.doubledLam l < m := fun l hl => by
    by_contra hge
    have hgt : m < L.doubledLam l := lt_of_le_of_ne (not_lt.mp hge) (havoid l)
    have hsub : Finset.univ.filter (fun x : Fin (p₀ + q₀) => x.val ≤ l.val) ⊆
        Finset.univ.filter (fun x : Fin (p₀ + q₀) => m < L.doubledLam x) := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hxge := hL.1 (Fin.le_def.mpr hx)
      omega
    have hcard := Finset.card_le_card hsub
    have hle_c :
        (Finset.univ.filter (fun x : Fin (p₀ + q₀) => x.val ≤ l.val)).card = l.val + 1 := by
      simpa using Finset.card_bij
        (fun x hx => (⟨x.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2⟩ : Fin (l.val + 1)))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq))
        (fun y _ => ⟨⟨y.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ y.isLt) l.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ y.isLt⟩, rfl⟩)
    change _ ≤ cut at hcard
    omega
  rcases exists_cayleyEquiv L m posBranch with ⟨e, hlam, hsgn⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hij_v : i.val ≤ j.val := hij
    dsimp only [cayleyInsert]
    change (if hj1 : j.val < cut then L.doubledLam ⟨j.val, _⟩
        else if hj2 : j.val = cut ∨ j.val = cut + 1 then m
        else L.doubledLam ⟨j.val - 2, _⟩) ≤
      (if hi1 : i.val < cut then L.doubledLam ⟨i.val, _⟩
        else if hi2 : i.val = cut ∨ i.val = cut + 1 then m
        else L.doubledLam ⟨i.val - 2, _⟩)
    by_cases hj1 : j.val < cut
    · have hi1 : i.val < cut := Nat.lt_of_le_of_lt hij_v hj1
      simp only [hj1, hi1, ↓reduceDIte]
      exact hL.1 (Fin.le_def.mpr hij_v)
    · by_cases hj2 : j.val = cut ∨ j.val = cut + 1
      · by_cases hi1 : i.val < cut
        · simp only [hj1, hj2, hi1, ↓reduceDIte]
          exact le_of_lt (hlt_cut ⟨i.val, Nat.lt_of_lt_of_le hi1 hr_le⟩ hi1)
        · have hi2 : i.val = cut ∨ i.val = cut + 1 := by omega
          simp [hj1, hj2, hi1, hi2]
      · have hj_lt : j.val - 2 < p₀ + q₀ := by
          have hj_bound := j.isLt
          omega
        have hj_lt_m : L.doubledLam ⟨j.val - 2, hj_lt⟩ < m :=
          hgt_cut ⟨j.val - 2, hj_lt⟩ (show cut ≤ j.val - 2 by omega)
        by_cases hi1 : i.val < cut
        · simp only [hj1, hj2, hi1, ↓reduceDIte]
          exact le_of_lt (hj_lt_m.trans (hlt_cut ⟨i.val, Nat.lt_of_lt_of_le hi1 hr_le⟩ hi1))
        · by_cases hi2 : i.val = cut ∨ i.val = cut + 1
          · simp only [hj1, hj2, hi1, hi2, ↓reduceDIte]
            exact le_of_lt hj_lt_m
          · simp only [hj1, hj2, hi1, hi2, ↓reduceDIte]
            exact hL.1 (Fin.le_def.mpr (Nat.sub_le_sub_right hij_v 2))
  · intro i
    rw [hlam]
    rcases e i with (l | b)
    · rcases hL.2.1 l with ⟨c, hc⟩
      refine ⟨c + 1, ?_⟩
      simp only [Sum.elim_inl]
      push_cast at hc ⊢
      linarith
    · exact hodd
  · rw [Finset.card_filter]
    simp only [hsgn]
    rw [Fintype.sum_equiv e _
      (fun s => if Sum.elim L.cptSign (fun b => cond b posBranch (!posBranch)) s = true then 1
        else 0) (fun _ => rfl), Fintype.sum_sum_type]
    change ((∑ a₁, if L.cptSign a₁ = true then 1 else 0) +
      ∑ a₂, if cond a₂ posBranch (!posBranch) = true then 1 else 0) = p₀ + 1
    have hb : (∑ b : Bool, if cond b posBranch (!posBranch) = true then 1 else 0) = 1 := by
      cases posBranch
      · decide
      · decide
    rw [← Finset.card_filter, hL.2.2.1, hb]
  · intro i j hij heq
    rw [hlam, hlam] at heq
    rw [hsgn, hsgn]
    have hij_eq : e i ≠ e j := e.injective.ne hij
    rcases hi : e i with (l₁ | b₁)
    · rcases hj : e j with (l₂ | b₂)
      · rw [hi, hj] at heq hij_eq
        exact hL.2.2.2 l₁ l₂ (fun h => hij_eq (by rw [h])) heq
      · rw [hi, hj] at heq
        exact False.elim (havoid l₁ heq.symm)
    · rcases hj : e j with (l₂ | b₂)
      · rw [hi, hj] at heq
        exact False.elim (havoid l₂ heq)
      · rw [hi, hj] at hij_eq
        exact (by decide : ∀ x y z : Bool, x ≠ y → cond x z (!z) ≠ cond y z (!z))
          b₁ b₂ posBranch (fun h => hij_eq (congrArg Sum.inr h))

/-- Single Cayley absorption step from split rank $k + 1$ to split rank $k$ ($k + 1 \le p$,
$k + 1 \le q$). -/
def absorbCayleyStep {p q k : ℕ} (hkp : k + 1 ≤ p) (hkq : k + 1 ≤ q)
    (T : TemperedIndParam p q (k + 1)) (j₀ : Fin (k + 1)) (posBranch : Bool) :
    TemperedIndParam p q k where
  leviChar j := T.leviChar (j₀.succAbove j)
  leviNu j := T.leviNu (j₀.succAbove j)
  coreLimit :=
    { doubledLam := fun i =>
        (cayleyInsert T.coreLimit (T.leviChar j₀) posBranch).doubledLam (Fin.cast (by omega) i)
      cptSign := fun i =>
        (cayleyInsert T.coreLimit (T.leviChar j₀) posBranch).cptSign (Fin.cast (by omega) i) }

private theorem ofFn_succAbove_add :
    ∀ {k : ℕ} {α : Type*} (f : Fin (k + 1) → α) (j₀ : Fin (k + 1)), (List.ofFn f : Multiset α) =
        {f j₀} + (List.ofFn (fun j => f (j₀.succAbove j)) : Multiset α)
  | 0, _, f, j₀ => by
      have hj : j₀ = 0 := Fin.eq_zero j₀
      subst hj
      simp
  | k + 1, α, f, j₀ => by
      refine Fin.cases ?_ (fun j₀' => ?_) j₀
      · rw [List.ofFn_succ, ← Multiset.cons_coe, Multiset.singleton_add]
        rfl
      · rw [List.ofFn_succ (f := f), List.ofFn_succ (f := fun j => f (j₀'.succ.succAbove j)),
          ← Multiset.cons_coe, ← Multiset.cons_coe,
          ← Multiset.singleton_add, ← Multiset.singleton_add]
        have hz0 : j₀'.succ.succAbove 0 = 0 := Fin.ext (by simp [Fin.succAbove])
        have hzs : ∀ i : Fin k, j₀'.succ.succAbove i.succ = (j₀'.succAbove i).succ := fun i => by
          ext
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
          by_cases hlt : i.val < j₀'.val
          · simp [hlt, show i.val + 1 < j₀'.val + 1 by omega]
          · simp [hlt, show ¬ i.val + 1 < j₀'.val + 1 by omega]
        have hfn : List.ofFn (fun i : Fin k => f (j₀'.succ.succAbove i.succ)) =
            List.ofFn (fun i : Fin k => f (j₀'.succAbove i).succ) :=
          congrArg List.ofFn (funext fun i => congrArg f (hzs i))
        rw [hz0, hfn, ofFn_succAbove_add (fun i => f i.succ) j₀']
        abel

/-- Cayley absorption of an unabsorbed $\nu_{j_0} = 0$ weight preserves core non-degeneracy,
conserves the infinitesimal character multiset, and halves the $R$-group order. -/
theorem absorbCayley_valid {p q k : ℕ} (hkp : k + 1 ≤ p) (hkq : k + 1 ≤ q)
    {T : TemperedIndParam p q (k + 1)} (hcore : IsNondegLimit T.coreLimit)
    {j₀ : Fin (k + 1)} (hnu : T.leviNu j₀ = 0) (hodd : Odd (T.leviChar j₀ + (p + q : ℤ)))
    (havoid : ∀ l, T.leviChar j₀ ≠ T.coreLimit.doubledLam l) (posBranch : Bool) :
    IsNondegLimit (absorbCayleyStep hkp hkq T j₀ posBranch).coreLimit ∧
      infCharMultiset (absorbCayleyStep hkp hkq T j₀ posBranch) = infCharMultiset T ∧
      2 * rGroupCard (absorbCayleyStep hkp hkq T j₀ posBranch) = rGroupCard T := by
  let p₀ : ℕ := p - (k + 1)
  let q₀ : ℕ := q - (k + 1)
  have hodd_core : Odd (T.leviChar j₀ + ((p₀ + 1) + (q₀ + 1) : ℤ)) := by
    rcases hodd with ⟨c, hc⟩
    have hpq : ((p₀ + 1 : ℤ) + (q₀ + 1 : ℤ)) = (p + q : ℤ) - 2 * k := by omega
    exact ⟨c - k, by linarith⟩
  have hcast : ∀ {a b : ℕ} (ha : p₀ + 1 = a) (hb : q₀ + 1 = b) (hab : a + b = (p₀ + 1) + (q₀ + 1)),
      IsNondegLimit ({ doubledLam := fun i =>
                         (cayleyInsert T.coreLimit (T.leviChar j₀) posBranch).doubledLam
                           (Fin.cast hab i)
                       cptSign := fun i =>
                         (cayleyInsert T.coreLimit (T.leviChar j₀) posBranch).cptSign
                           (Fin.cast hab i) } : LimitDSParam a b) := fun ha hb _ => by
    subst ha
    subst hb
    exact isNondeg_cayleyInsert hcore hodd_core havoid posBranch
  have hnd : IsNondegLimit (absorbCayleyStep hkp hkq T j₀ posBranch).coreLimit :=
    hcast (by omega) (by omega) (by omega)
  rcases exists_cayleyEquiv T.coreLimit (T.leviChar j₀) posBranch with ⟨eC, hlamC, _⟩
  let eTot : Fin ((p - k) + (q - k)) ≃ Fin (p₀ + q₀) ⊕ Bool :=
    (finCongr (by omega : (p - k) + (q - k) = (p₀ + 1) + (q₀ + 1))).trans eC
  have hcore_lam : ∀ l' : Fin ((p - k) + (q - k)),
      (absorbCayleyStep hkp hkq T j₀ posBranch).coreLimit.doubledLam l' =
        Sum.elim T.coreLimit.doubledLam (fun _ => T.leviChar j₀) (eTot l') :=
    fun l' => hlamC (Fin.cast (by omega) l')
  have hcore_vals : ∀ x : ℤ, (∃ l' : Fin ((p - k) + (q - k)),
          x = (absorbCayleyStep hkp hkq T j₀ posBranch).coreLimit.doubledLam l') ↔
        x = T.leviChar j₀ ∨ ∃ l : Fin (p₀ + q₀), x = T.coreLimit.doubledLam l := fun x =>
    ⟨fun ⟨l', hx⟩ => by
        subst hx
        rw [hcore_lam]
        rcases eTot l' with (l | _)
        · exact Or.inr ⟨l, rfl⟩
        · exact Or.inl rfl,
      fun | Or.inl h => ⟨eTot.symm (Sum.inr true), by simp [h, hcore_lam]⟩
          | Or.inr ⟨l, h⟩ => ⟨eTot.symm (Sum.inl l), by simp [h, hcore_lam]⟩⟩
  refine ⟨hnd, ?_, ?_⟩
  · unfold infCharMultiset
    have h1 := ofFn_succAbove_add (fun j => (T.leviChar j, T.leviNu j)) j₀
    have h2 := ofFn_succAbove_add (fun j => (T.leviChar j, -T.leviNu j)) j₀
    rw [hnu] at h1
    rw [hnu, neg_zero] at h2
    let boolFin : Bool ≃ Fin 2 :=
      { toFun := fun b => cond b 0 1, invFun := fun i => i.val == 0
        left_inv := fun b => Bool.rec rfl rfl b
        right_inv := (by decide : ∀ i : Fin 2, (cond (i.val == 0) (0 : Fin 2) 1) = i) }
    let fSum : Fin (p₀ + q₀) ⊕ Bool → ℤ × ℝ :=
      Sum.elim (fun l => (T.coreLimit.doubledLam l, (0 : ℝ))) (fun _ => (T.leviChar j₀, (0 : ℝ)))
    let eFinSum := ((Equiv.refl (Fin (p₀ + q₀))).sumCongr boolFin).trans finSumFinEquiv
    let eCore : Fin ((p - k) + (q - k)) ≃ Fin ((p₀ + q₀) + 2) := eTot.trans eFinSum
    let g := fSum ∘ eFinSum.symm
    have hcore_fn : (fun l' : Fin ((p - k) + (q - k)) =>
        ((absorbCayleyStep hkp hkq T j₀ posBranch).coreLimit.doubledLam l', (0 : ℝ))) =
        g ∘ eCore := funext fun l' => by
      rw [hcore_lam]
      simp only [Function.comp_apply, g, eCore, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact (eTot l').casesOn (fun _ => rfl) (fun _ => rfl)
    have hofFn_eq : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) (f : Fin n → ℤ × ℝ),
        (List.ofFn (f ∘ e) : Multiset (ℤ × ℝ)) = List.ofFn f := fun {m n} e f => by
      have hmn : m = n := Fintype.card_fin m ▸ Fintype.card_fin n ▸ Fintype.card_congr e
      subst hmn
      exact Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm e f)
    have hcore_ms : (List.ofFn (fun l' =>
        ((absorbCayleyStep hkp hkq T j₀ posBranch).coreLimit.doubledLam l', (0 : ℝ))) :
          Multiset (ℤ × ℝ)) =
        (List.ofFn (fun l => (T.coreLimit.doubledLam l, (0 : ℝ))) : Multiset (ℤ × ℝ)) +
          {(T.leviChar j₀, (0 : ℝ))} + {(T.leviChar j₀, (0 : ℝ))} := by
      rw [hcore_fn, hofFn_eq eCore g, List.ofFn_succ' g, List.ofFn_succ', List.concat_eq_append,
        List.concat_eq_append, ← Multiset.coe_add, ← Multiset.coe_add]
      have ha : List.ofFn (fun i : Fin (p₀ + q₀) => g i.castSucc.castSucc) =
          List.ofFn (fun l => (T.coreLimit.doubledLam l, (0 : ℝ))) :=
        congrArg List.ofFn (funext fun l => by
          change fSum (eFinSum.symm (Fin.castAdd 2 l)) = _
          simp [eFinSum, fSum, finSumFinEquiv_symm_apply_castAdd])
      have hb0 : g (Fin.last (p₀ + q₀)).castSucc = (T.leviChar j₀, 0) := by
        rw [show (Fin.last (p₀ + q₀)).castSucc = Fin.natAdd (p₀ + q₀) (0 : Fin 2) from
          Fin.ext (by simp)]
        simp [g, eFinSum, fSum, finSumFinEquiv_symm_apply_natAdd]
      have hb1 : g (Fin.last (p₀ + q₀ + 1)) = (T.leviChar j₀, 0) := by
        rw [show Fin.last (p₀ + q₀ + 1) = Fin.natAdd (p₀ + q₀) (1 : Fin 2) from Fin.ext (by simp)]
        simp [g, eFinSum, fSum, finSumFinEquiv_symm_apply_natAdd]
      rw [ha, hb0, hb1]
      rfl
    change (List.ofFn (fun j => (T.leviChar (j₀.succAbove j), T.leviNu (j₀.succAbove j))) :
        Multiset (ℤ × ℝ)) +
      (List.ofFn (fun j => (T.leviChar (j₀.succAbove j), -T.leviNu (j₀.succAbove j))) :
        Multiset (ℤ × ℝ)) + _ = _
    rw [hcore_ms, h1, h2]
    abel
  · unfold rGroupCard
    let T' := absorbCayleyStep hkp hkq T j₀ posBranch
    let S_old := ((@Finset.filter (Fin (k + 1))
      (fun j => T.leviNu j = 0 ∧ Odd (T.leviChar j + (p + q : ℤ)) ∧
        ∀ l, T.leviChar j ≠ T.coreLimit.doubledLam l)
      (Classical.decPred _) Finset.univ).image T.leviChar)
    let S_new := ((@Finset.filter (Fin k)
      (fun j => T'.leviNu j = 0 ∧ Odd (T'.leviChar j + (p + q : ℤ)) ∧
        ∀ l', T'.leviChar j ≠ T'.coreLimit.doubledLam l')
      (Classical.decPred _) Finset.univ).image T'.leviChar)
    change 2 * 2 ^ S_new.card = 2 ^ S_old.card
    have hnot_new : T.leviChar j₀ ∉ S_new := by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S_new]
      rintro ⟨j, ⟨_, _, havj⟩, hmj⟩
      rcases (hcore_vals (T.leviChar j₀)).mpr (Or.inl rfl) with ⟨l', hl'⟩
      exact havj l' (hmj.trans hl')
    have hins : S_old = insert (T.leviChar j₀) S_new := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, S_old, S_new]
      constructor
      · rintro ⟨j, ⟨hnj, hodj, havj⟩, rfl⟩
        by_cases hx : T.leviChar j = T.leviChar j₀
        · exact Or.inl hx
        · right
          rcases Fin.exists_succAbove_eq (fun h => hx (congrArg T.leviChar h)) with ⟨j', rfl⟩
          refine ⟨j', ⟨hnj, hodj, fun l' hl' => ?_⟩, rfl⟩
          rcases (hcore_vals (T.leviChar (j₀.succAbove j'))).mp ⟨l', hl'⟩ with (h0 | ⟨l, hl⟩)
          · exact hx h0
          · exact havj l hl
      · rintro (rfl | ⟨j', ⟨hnj, hodj, havj⟩, rfl⟩)
        · exact ⟨j₀, ⟨hnu, hodd, havoid⟩, rfl⟩
        · refine ⟨j₀.succAbove j', ⟨hnj, hodj, fun l hl => ?_⟩, rfl⟩
          rcases (hcore_vals (T'.leviChar j')).mpr (Or.inr ⟨l, hl⟩) with ⟨l', hl'⟩
          exact havj l' hl'
    rw [hins, Finset.card_insert_of_notMem hnot_new, Nat.pow_succ, mul_comm]

/-- Cayley absorption exhaustion (Knapp-Zuckerman Theorem 14.2 exhaustion). -/
theorem exists_basicTempered {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q)
    (T : TemperedIndParam p q k) (hcore : IsNondegLimit T.coreLimit) :
    ∃ (k' : ℕ) (T' : TemperedIndParam p q k'),
      k' ≤ k ∧ IsBasicTempered T' ∧ infCharMultiset T' = infCharMultiset T ∧ rGroupCard T' = 1 := by
  induction k with
  | zero =>
      have hbasic : IsBasicTempered T :=
        ⟨hkp, hkq, hcore, fun j => absurd j.isLt (Nat.not_lt_zero j.val)⟩
      exact ⟨0, T, le_refl 0, hbasic, rfl, (rGroupCard_eq_one_iff hkp hkq hcore).mpr hbasic⟩
  | succ k ih =>
      classical
      by_cases hex : ∃ j₀ : Fin (k + 1), T.leviNu j₀ = 0 ∧ Odd (T.leviChar j₀ + (p + q : ℤ)) ∧
            ∀ l, T.leviChar j₀ ≠ T.coreLimit.doubledLam l
      · rcases hex with ⟨j₀, hnu, hodd, havoid⟩
        have hstep := absorbCayley_valid hkp hkq hcore hnu hodd havoid true
        rcases ih (Nat.le_of_succ_le hkp) (Nat.le_of_succ_le hkq)
          (absorbCayleyStep hkp hkq T j₀ true) hstep.1 with ⟨k', T', hk', hb, hinf, hr⟩
        exact ⟨k', T', Nat.le_succ_of_le hk', hb, hinf.trans hstep.2.1, hr⟩
      · have hbasic : IsBasicTempered T := by
          refine ⟨hkp, hkq, hcore, fun j => ?_⟩
          by_cases hnu : T.leviNu j = 0
          · by_cases hev : Even (T.leviChar j + (p + q : ℤ))
            · exact Or.inr (Or.inl hev)
            · right
              right
              by_contra hno
              exact hex ⟨j, hnu, Int.not_even_iff_odd.mp hev, fun l hl => hno ⟨l, hl⟩⟩
          · exact Or.inl hnu
        exact ⟨k + 1, T, le_refl _, hbasic, rfl, (rGroupCard_eq_one_iff hkp hkq hcore).mpr hbasic⟩

/-- Discrete series locus $L^2_d(U(p, q))$ inside basic tempered parameters. -/
def IsDiscreteSeries {p q k : ℕ} (T : TemperedIndParam p q k) : Prop :=
  IsBasicTempered T ∧ k = 0 ∧ (infCharMultiset T).Nodup

/-- Exact discrete-series isolation at split rank $k = 0$ and strictly decreasing core weights. -/
theorem isDiscreteSeries_iff {p q k : ℕ} (T : TemperedIndParam p q k) : IsDiscreteSeries T ↔
      IsBasicTempered T ∧ k = 0 ∧ StrictAnti T.coreLimit.doubledLam := by
  constructor
  · rintro ⟨hT, hk0, hnodup⟩
    refine ⟨hT, hk0, ?_⟩
    subst hk0
    have hcore_eq : infCharMultiset T =
        (List.ofFn (fun l => (T.coreLimit.doubledLam l, (0 : ℝ))) : Multiset (ℤ × ℝ)) := by
      simp [infCharMultiset]
    rw [hcore_eq, Multiset.coe_nodup, List.nodup_ofFn] at hnodup
    intro i j hij
    refine lt_of_le_of_ne (hT.2.2.1.1 (le_of_lt hij)) fun heq => ne_of_lt hij ?_
    exact hnodup (Prod.ext heq.symm rfl)
  · rintro ⟨hT, hk0, hstrict⟩
    refine ⟨hT, hk0, ?_⟩
    subst hk0
    have hcore_eq : infCharMultiset T =
        (List.ofFn (fun l => (T.coreLimit.doubledLam l, (0 : ℝ))) : Multiset (ℤ × ℝ)) := by
      simp [infCharMultiset]
    rw [hcore_eq, Multiset.coe_nodup, List.nodup_ofFn]
    intro i j hij
    exact hstrict.injective (Prod.mk.inj hij).1

/-! ### 6. Concrete Realizations and Sharpness Counterexamples -/

/-- Closed non-degenerate singular-wall limit parameter on $U(2, 2)$ with wall at $1$. -/
def singularWallLim : LimitDSParam 2 2 where
  doubledLam := ![3, 1, 1, -3]
  cptSign := ![true, true, false, false]

/-- Closed strictly regular discrete-series limit parameter on $U(2, 2)$. -/
def regularCoreLim : LimitDSParam 2 2 where
  doubledLam := ![5, 3, -1, -5]
  cptSign := ![true, false, true, false]

/-- Non-degeneracy and singular root wall coincidence of the $U(2, 2)$ wall realization. -/
theorem isNondeg_singularWallLim :
    IsNondegLimit singularWallLim ∧
      (singularWallLim.doubledLam 1 = singularWallLim.doubledLam 2) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  decide

/-- Genuine discrete-series regularity of the $U(2, 2)$ regular core realization. -/
theorem isStrictDS_regularCoreLim : IsStrictDS regularCoreLim :=
  (isStrictDS_iff regularCoreLim).mpr ⟨by decide, by decide, by decide⟩

/-- Closed discrete-series tempered induction parameter on $U(2, 2)$ at split rank $k = 0$. -/
noncomputable def regularCoreDS : TemperedIndParam 2 2 0 where
  leviChar j := absurd j.isLt (Nat.not_lt_zero j.val)
  leviNu j := absurd j.isLt (Nat.not_lt_zero j.val)
  coreLimit := regularCoreLim

/-- Verification that the $k = 0$ regular $U(2, 2)$ parameter lies in the discrete series locus. -/
theorem isDiscreteSeries_regularCore : IsDiscreteSeries regularCoreDS :=
  (isDiscreteSeries_iff regularCoreDS).mpr
    ⟨⟨by decide, by decide, isStrictDS_regularCoreLim.1,
      fun j => absurd j.isLt (Nat.not_lt_zero j.val)⟩, rfl, isStrictDS_regularCoreLim.2⟩

/-- Compact simple root wall collision on $U(3, 1)$ violates Hecht-Schmid non-degeneracy. -/
theorem not_nondeg_cptWallClash : let L : LimitDSParam 3 1 :=
      { doubledLam := ![3, 1, 1, -3], cptSign := ![true, true, true, false] }
    Antitone L.doubledLam ∧ (Finset.univ.filter (fun i => L.cptSign i = true)).card = 3 ∧
      ¬ IsNondegLimit L :=
  ⟨by decide, by decide, fun hnd => hnd.2.2.2 1 2 (by decide) rfl rfl⟩

/-- Sharpness of binary wall multiplicity: no compact sign assignment makes `![1, 1, 1]` valid. -/
theorem no_nondeg_triple_wall (s : Fin 3 → Bool) :
    ¬ IsNondegLimit ({ doubledLam := ![1, 1, 1], cptSign := s } : LimitDSParam 2 1) := by
  intro hnd
  have hle := card_wall_le_two hnd 1
  have h3 : (Finset.univ.filter (fun i : Fin 3 => (![1, 1, 1] : Fin 3 → ℤ) i = 1)).card = 3 := by
    decide
  change (Finset.univ.filter (fun i : Fin 3 => (![1, 1, 1] : Fin 3 → ℤ) i = 1)).card ≤ 2 at hle
  omega

/-- Closed basic tempered parameter on odd-rank $U(4, 3)$ at split rank $k = 2$. -/
noncomputable def oddRankBasic : TemperedIndParam 4 3 2 where
  leviChar := ![4, -2]
  leviNu := ![(2 : ℝ), (-5 : ℝ)]
  coreLimit := { doubledLam := ![2, 0, -4], cptSign := ![true, false, true] }

/-- Closed basic tempered parameter on even-rank $U(4, 4)$ at split rank $k = 2$. -/
noncomputable def evenWallBasic : TemperedIndParam 4 4 2 where
  leviChar := ![1, -2]
  leviNu := ![(0 : ℝ), (3 : ℝ)]
  coreLimit := singularWallLim

/-- Both closed $k = 2$ realizations satisfy basic tempered admissibility with trivial $R$-group. -/
theorem basic_realizations_valid : IsBasicTempered oddRankBasic ∧ rGroupCard oddRankBasic = 1 ∧
      IsBasicTempered evenWallBasic ∧ rGroupCard evenWallBasic = 1 := by
  have hodd_core : IsNondegLimit oddRankBasic.coreLimit :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hodd_b : IsBasicTempered oddRankBasic := by
    refine ⟨by decide, by decide, hodd_core, fun j => Or.inl ?_⟩
    fin_cases j
    · simp [oddRankBasic]
    · simp [oddRankBasic]
  have hev_b : IsBasicTempered evenWallBasic := by
    refine ⟨by decide, by decide, isNondeg_singularWallLim.1, fun j => ?_⟩
    fin_cases j
    · exact Or.inr (Or.inr ⟨1, rfl⟩)
    · exact Or.inl (by simp [evenWallBasic])
  exact ⟨hodd_b, (rGroupCard_eq_one_iff (by decide) (by decide) hodd_core).mpr hodd_b,
    hev_b, (rGroupCard_eq_one_iff (by decide) (by decide) isNondeg_singularWallLim.1).mpr hev_b⟩
end RepresentationTheory.RealReductive.AnalyticComponentGroup
end
