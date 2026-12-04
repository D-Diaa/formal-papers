module

public import PaperLib.LinearAlgebra.SesquilinearForm.SigmaHermitian
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-One Hermitian Extensions, Gan–Gross–Prasad Unitary Embeddings, and Hasse Sign Coherence

Algebraic and arithmetic-invariant foundations of codimension-one Hermitian space embeddings for the
global Gan–Gross–Prasad conjecture and the Ichino–Ikeda–Zhang central $L$-value formula, following
W. T. Gan, B. H. Gross, and D. Prasad (2012), *Astérisque* 346, §§2–7, and W. Zhang (2014),
*J. Amer. Math. Soc.* 27, §1.1–1.2:
1. **Rank-one `σ`-Hermitian extensions**: $h \oplus \langle c \rangle$ on $\iota \oplus
   \mathrm{Unit}$, $\sigma$-Hermiticity, quadratic splittings, block congruence, $\det$, and
   signed discriminant $(-1)^{n(n-1)/2} \det(h)$.
2. **`σ`-unitary groups and GGP embedding**: $U_\sigma(h) \le \mathrm{GL}_\iota(E)$, form
   invariance, norm-one determinant law, $g \mapsto \mathrm{diag}(g, 1)$, and exact stabilizer of
   $e_0$ for $c \in E^\times$.
3. **Complex unitary bridge and witnesses**: isomorphism with `Matrix.unitaryGroup`,
   $U(1) \hookrightarrow U(2)$ phase witness, and rational Lorentz boost in $U(1, 1)$.
4. **Local Hasse signs and GGP $\varepsilon$-coherence**: unique local $\varepsilon$-coherent Hasse
   sign, global product-one dichotomy ($\prod_{v \in S} \varepsilon_{\mathrm{GGP}}(v) = 1$), and
   single-place flip law.
5. **Sharpness counterexamples**: unipotent shear fixing $e_0$ outside $\mathrm{im}(\iota_{1, 0})$
   at $c = 0$, determinant norm failure at $h = 0$, and global root-number $-1$ obstruction.

## Main declarations

* `GlobalBessel.hermitianRankOneExt`, `GlobalBessel.isSigmaHermitian_hermitianRankOneExt_iff`,
  `GlobalBessel.hermitianFormEval_hermitianRankOneExt`, `GlobalBessel.det_hermitianRankOneExt`,
  `GlobalBessel.isUnit_det_hermitianRankOneExt_iff`, `GlobalBessel.hermitianSignedDet`,
  `GlobalBessel.hermitianSignedDet_hermitianRankOneExt`.
* `GlobalBessel.sigmaUnitaryGroup`, `GlobalBessel.hermitianFormEval_mulVec_sigmaUnitary`,
  `GlobalBessel.sigma_det_mul_det_eq_one_of_mem_sigmaUnitary`, `GlobalBessel.ggpBlockDiagGL`,
  `GlobalBessel.ggpUnitaryEmbed`, `GlobalBessel.ggpUnitaryEmbed_injective`,
  `GlobalBessel.ggpUnitaryEmbed_fixes_basisVec`,
  `GlobalBessel.mem_range_ggpUnitaryEmbed_iff_fixes_basisVec`.
* `GlobalBessel.unitaryGroupEquivSigmaUnitaryOne`, `GlobalBessel.complexPhaseUnitaryTwo`,
  `GlobalBessel.indefiniteFormOneOne`, `GlobalBessel.indefiniteBoostUnitary`.
* `GlobalBessel.globalHasseSignProd`, `GlobalBessel.IsProductOneSign`,
  `GlobalBessel.IsCoherentHasseSign`, `GlobalBessel.coherentHasseSign`,
  `GlobalBessel.existsUnique_coherentHermitianSign`,
  `GlobalBessel.coherentHermitianSign_global_sign_iff`, `GlobalBessel.flipHasseSign`,
  `GlobalBessel.globalHasseSignProd_flipHasseSign_of_mem`.
* `GlobalBessel.exists_stabilizer_notMem_range_ggpUnitaryEmbed_of_c_eq_zero`,
  `GlobalBessel.exists_mem_sigmaUnitaryGroup_sigma_det_mul_det_ne_one_of_h_eq_zero`,
  `GlobalBessel.exists_global_root_neg_one_obstruction`.
-/

@[expose] public section

open scoped Matrix BigOperators
namespace GlobalBessel
private lemma sum_unit_ext {ι κ α : Type*} {M N : Matrix (ι ⊕ Unit) (κ ⊕ Unit) α}
    (h₁₁ : ∀ (i : ι) (j : κ), M (Sum.inl i) (Sum.inl j) = N (Sum.inl i) (Sum.inl j))
    (h₁₂ : ∀ i : ι, M (Sum.inl i) (Sum.inr ()) = N (Sum.inl i) (Sum.inr ()))
    (h₂₁ : ∀ j : κ, M (Sum.inr ()) (Sum.inl j) = N (Sum.inr ()) (Sum.inl j))
    (h₂₂ : M (Sum.inr ()) (Sum.inr ()) = N (Sum.inr ()) (Sum.inr ())) : M = N := by
  ext (i | ⟨⟩) (j | ⟨⟩)
  · exact h₁₁ i j
  · exact h₁₂ i
  · exact h₂₁ j
  · exact h₂₂
private lemma fin1_unit_ext {α : Type*} {M N : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) α}
    (h₁₁ : M (Sum.inl 0) (Sum.inl 0) = N (Sum.inl 0) (Sum.inl 0))
    (h₁₂ : M (Sum.inl 0) (Sum.inr ()) = N (Sum.inl 0) (Sum.inr ()))
    (h₂₁ : M (Sum.inr ()) (Sum.inl 0) = N (Sum.inr ()) (Sum.inl 0))
    (h₂₂ : M (Sum.inr ()) (Sum.inr ()) = N (Sum.inr ()) (Sum.inr ())) : M = N := by
  refine sum_unit_ext (fun i j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) h₂₂
  · fin_cases i
    fin_cases j
    exact h₁₁
  · fin_cases i
    exact h₁₂
  · fin_cases j
    exact h₂₁

/-! ### Section 1: Rank-One Orthogonal `σ`-Hermitian Extensions -/

section RankOneExtBasic
variable {ι κ E : Type*}
/-- The **rank-one orthogonal matrix extension** `h ⊕ ⟨c⟩` on `ι ⊕ Unit`, extending `h` by the
`1 × 1` diagonal block with entry `c : E` along the anisotropic coordinate `Sum.inr ()`. -/
def hermitianRankOneExt [Zero E] (h : Matrix ι ι E) (c : E) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) E :=
  Matrix.fromBlocks h 0 0 (Matrix.diagonal fun _ : Unit ↦ c)
/-- Definitional expansion of `GlobalBessel.hermitianRankOneExt`. -/
theorem hermitianRankOneExt_def [Zero E] (h : Matrix ι ι E) (c : E) :
    hermitianRankOneExt h c = Matrix.fromBlocks h 0 0 (Matrix.diagonal fun _ : Unit ↦ c) := rfl
@[simp, grind =] theorem hermitianRankOneExt_apply_inl_inl [Zero E] (h : Matrix ι ι E) (c : E)
    (i j : ι) : hermitianRankOneExt h c (Sum.inl i) (Sum.inl j) = h i j := rfl
@[simp, grind =] theorem hermitianRankOneExt_apply_inl_inr [Zero E] (h : Matrix ι ι E) (c : E)
    (i : ι) (u : Unit) : hermitianRankOneExt h c (Sum.inl i) (Sum.inr u) = 0 := rfl
@[simp, grind =] theorem hermitianRankOneExt_apply_inr_inl [Zero E] (h : Matrix ι ι E) (c : E)
    (u : Unit) (j : ι) : hermitianRankOneExt h c (Sum.inr u) (Sum.inl j) = 0 := rfl
@[simp, grind =] theorem hermitianRankOneExt_apply_inr_inr [Zero E] (h : Matrix ι ι E) (c : E)
    (u v : Unit) : hermitianRankOneExt h c (Sum.inr u) (Sum.inr v) = c := by
  rcases u, v with ⟨⟨⟩, ⟨⟩⟩
  rfl
@[simp] theorem toBlocks₁₁_hermitianRankOneExt [Zero E] (h : Matrix ι ι E) (c : E) :
    (hermitianRankOneExt h c).toBlocks₁₁ = h := rfl
@[simp] theorem toBlocks₁₂_hermitianRankOneExt [Zero E] (h : Matrix ι ι E) (c : E) :
    (hermitianRankOneExt h c).toBlocks₁₂ = 0 := rfl
@[simp] theorem toBlocks₂₁_hermitianRankOneExt [Zero E] (h : Matrix ι ι E) (c : E) :
    (hermitianRankOneExt h c).toBlocks₂₁ = 0 := rfl
@[simp] theorem toBlocks₂₂_hermitianRankOneExt [Zero E] (h : Matrix ι ι E) (c : E) :
    (hermitianRankOneExt h c).toBlocks₂₂ = Matrix.diagonal fun _ : Unit ↦ c := rfl
@[simp] theorem hermitianRankOneExt_zero_zero [Zero E] :
    hermitianRankOneExt (0 : Matrix ι ι E) (0 : E) = 0 :=
  sum_unit_ext (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
@[simp] theorem hermitianRankOneExt_one_one [DecidableEq ι] [Zero E] [One E] :
    hermitianRankOneExt (1 : Matrix ι ι E) (1 : E) = 1 :=
  sum_unit_ext (fun i j ↦ by simp [Matrix.one_apply]) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
/-- Two rank-one extensions coincide iff both their base matrices and extension scalars coincide. -/
theorem hermitianRankOneExt_inj_iff [Zero E] {h₁ h₂ : Matrix ι ι E} {c₁ c₂ : E} :
    hermitianRankOneExt h₁ c₁ = hermitianRankOneExt h₂ c₂ ↔ h₁ = h₂ ∧ c₁ = c₂ := by
  refine ⟨fun heq ↦ ⟨?_, ?_⟩, fun ⟨hh, hc⟩ ↦ by rw [hh, hc]⟩
  · ext i j
    simpa using congrFun (congrFun heq (Sum.inl i)) (Sum.inl j)
  · simpa using congrFun (congrFun heq (Sum.inr ())) (Sum.inr ())
/-- Addition of rank-one orthogonal extensions distributes componentwise. -/
theorem hermitianRankOneExt_add [AddZeroClass E] (h₁ h₂ : Matrix ι ι E) (c₁ c₂ : E) :
    hermitianRankOneExt (h₁ + h₂) (c₁ + c₂) =
      hermitianRankOneExt h₁ c₁ + hermitianRankOneExt h₂ c₂ :=
  sum_unit_ext (fun _ _ ↦ rfl) (fun _ ↦ (add_zero 0).symm) (fun _ ↦ (add_zero 0).symm) rfl
/-- Negation of a rank-one orthogonal extension negates both components. -/
theorem hermitianRankOneExt_neg [NegZeroClass E] (h : Matrix ι ι E) (c : E) :
    hermitianRankOneExt (-h) (-c) = -hermitianRankOneExt h c :=
  sum_unit_ext (fun _ _ ↦ rfl) (fun _ ↦ neg_zero.symm) (fun _ ↦ neg_zero.symm) rfl
/-- Multiplication of two rank-one block-diagonal matrices multiplies their blocks. -/
@[simp] theorem hermitianRankOneExt_mul [Fintype ι] [NonUnitalNonAssocSemiring E]
    (h₁ h₂ : Matrix ι ι E) (c₁ c₂ : E) :
    hermitianRankOneExt h₁ c₁ * hermitianRankOneExt h₂ c₂ =
      hermitianRankOneExt (h₁ * h₂) (c₁ * c₂) := by
  rw [hermitianRankOneExt_def, hermitianRankOneExt_def, hermitianRankOneExt_def,
    Matrix.fromBlocks_multiply]
  simp [Matrix.diagonal_mul_diagonal]
@[simp] theorem transpose_hermitianRankOneExt [Zero E] (h : Matrix ι ι E) (c : E) :
    (hermitianRankOneExt h c)ᵀ = hermitianRankOneExt hᵀ c :=
  sum_unit_ext (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
@[simp] theorem sigmaConjTranspose_hermitianRankOneExt [NonAssocSemiring E] (σ : E →+* E)
    (h : Matrix ι ι E) (c : E) :
    (hermitianRankOneExt h c).sigmaConjTranspose σ =
      hermitianRankOneExt (h.sigmaConjTranspose σ) (σ c) :=
  sum_unit_ext (fun _ _ ↦ rfl) (fun _ ↦ map_zero σ) (fun _ ↦ map_zero σ) rfl
/-- For any ring endomorphism `σ : E →+* E`, `hermitianRankOneExt h c` is `σ`-Hermitian if and only
if `h` is `σ`-Hermitian and `σ c = c`. -/
@[simp] theorem isSigmaHermitian_hermitianRankOneExt_iff [NonAssocSemiring E] (σ : E →+* E)
    (h : Matrix ι ι E) (c : E) :
    (hermitianRankOneExt h c).IsSigmaHermitian σ ↔ h.IsSigmaHermitian σ ∧ σ c = c := by
  rw [Matrix.isSigmaHermitian_iff, sigmaConjTranspose_hermitianRankOneExt,
    hermitianRankOneExt_inj_iff, Matrix.isSigmaHermitian_iff]
/-- Constructing a `σ`-Hermitian rank-one orthogonal extension from `h` and a `σ`-fixed scalar. -/
theorem IsSigmaHermitian.hermitianRankOneExt [NonAssocSemiring E] {σ : E →+* E}
    {h : Matrix ι ι E} (hh : h.IsSigmaHermitian σ) {c : E} (hc : σ c = c) :
    (GlobalBessel.hermitianRankOneExt h c).IsSigmaHermitian σ :=
  (isSigmaHermitian_hermitianRankOneExt_iff σ h c).mpr ⟨hh, hc⟩
/-- The distinguished anisotropic basis vector `e_0` at coordinate `Sum.inr ()` in
`ι ⊕ Unit → E`, having `0` on `ι` and `1` on `Unit`. -/
def hermitianExtBasisVec (ι E : Type*) [Zero E] [One E] : ι ⊕ Unit → E :=
  Sum.elim (fun _ : ι ↦ 0) fun _ : Unit ↦ 1
/-- Definitional expansion of `GlobalBessel.hermitianExtBasisVec`. -/
theorem hermitianExtBasisVec_def (ι E : Type*) [Zero E] [One E] :
    hermitianExtBasisVec ι E = Sum.elim (fun _ : ι ↦ 0) fun _ : Unit ↦ 1 := rfl
@[simp, grind =] theorem hermitianExtBasisVec_inl [Zero E] [One E] (i : ι) :
    hermitianExtBasisVec ι E (Sum.inl i) = 0 := rfl
@[simp, grind =] theorem hermitianExtBasisVec_inr [Zero E] [One E] (u : Unit) :
    hermitianExtBasisVec ι E (Sum.inr u) = 1 := rfl
/-- Over a decidable index type `ι`, `hermitianExtBasisVec ι E` coincides with
`Pi.single (Sum.inr ()) 1`. -/
theorem hermitianExtBasisVec_eq_single [DecidableEq ι] [Zero E] [One E] :
    hermitianExtBasisVec ι E = Pi.single (Sum.inr ()) 1 := by
  ext (i | ⟨⟩)
  · simp
  · simp
/-- Over any type with `1 ≠ 0`, `hermitianExtBasisVec ι E` is nonzero. -/
theorem hermitianExtBasisVec_ne_zero [Zero E] [One E] [NeZero (1 : E)] :
    hermitianExtBasisVec ι E ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (Sum.inr ()))
/-- Matrix-vector multiplication against `hermitianExtBasisVec ι E` extracts column `Sum.inr ()`. -/
@[simp] theorem mulVec_hermitianExtBasisVec [Fintype ι] [NonAssocSemiring E]
    (M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) E) (k : ι ⊕ Unit) :
    (M *ᵥ hermitianExtBasisVec ι E) k = M k (Sum.inr ()) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
/-- `hermitianExtBasisVec ι E` is an eigenvector of `hermitianRankOneExt h c` with eigenvalue
`c`. -/
@[simp] theorem hermitianRankOneExt_mulVec_hermitianExtBasisVec [Fintype ι] [Semiring E]
    (h : Matrix ι ι E) (c : E) :
    hermitianRankOneExt h c *ᵥ hermitianExtBasisVec ι E = c • hermitianExtBasisVec ι E := by
  ext (i | ⟨⟩)
  · simp
  · simp
end RankOneExtBasic

section FormAndCongruence
/-- The **`σ`-sesquilinear pairing** `(σ ∘ x) ⬝ᵥ (h *ᵥ y)` associated to `h` and `σ`. -/
def hermitianPairEval {ι E : Type*} [Fintype ι] [NonUnitalNonAssocSemiring E] (σ : E → E)
    (h : Matrix ι ι E) (x y : ι → E) : E := (σ ∘ x) ⬝ᵥ (h *ᵥ y)
/-- Definitional expansion of `GlobalBessel.hermitianPairEval`. -/
theorem hermitianPairEval_def {ι E : Type*} [Fintype ι] [NonUnitalNonAssocSemiring E] (σ : E → E)
    (h : Matrix ι ι E) (x y : ι → E) :
    hermitianPairEval σ h x y = (σ ∘ x) ⬝ᵥ (h *ᵥ y) := rfl
/-- On the diagonal `x = y`, `hermitianPairEval` agrees with `Matrix.hermitianFormEval`. -/
@[simp] theorem hermitianPairEval_self {ι E : Type*} [Fintype ι] [NonUnitalNonAssocSemiring E]
    (σ : E → E) (h : Matrix ι ι E) (w : ι → E) :
    hermitianPairEval σ h w w = Matrix.hermitianFormEval σ h w := by
  rw [hermitianPairEval_def, Matrix.hermitianFormEval_def]
@[simp] theorem hermitianPairEval_zero_left {ι E : Type*} [Fintype ι] [NonAssocSemiring E]
    (σ : E →+* E) (h : Matrix ι ι E) (y : ι → E) :
    hermitianPairEval σ h 0 y = 0 := by
  have hcomp : (σ ∘ (0 : ι → E)) = 0 := funext fun _ ↦ map_zero σ
  rw [hermitianPairEval_def, hcomp, zero_dotProduct]
@[simp] theorem hermitianPairEval_zero_right {ι E : Type*} [Fintype ι] [NonUnitalNonAssocSemiring E]
    (σ : E → E) (h : Matrix ι ι E) (x : ι → E) :
    hermitianPairEval σ h x 0 = 0 := by
  rw [hermitianPairEval_def, Matrix.mulVec_zero, dotProduct_zero]
/-- Covariance of `hermitianPairEval` under `Matrix.sigmaCongruence`. -/
theorem hermitianPairEval_sigmaCongruence {ι κ E : Type*} [Fintype ι] [Fintype κ] [CommSemiring E]
    (σ : E →+* E) (P : Matrix ι κ E) (h : Matrix ι ι E) (x y : κ → E) :
    hermitianPairEval σ (Matrix.sigmaCongruence σ P h) x y =
      hermitianPairEval σ h (P *ᵥ x) (P *ᵥ y) := by
  have hcomp : σ ∘ (P *ᵥ x) = P.map σ *ᵥ (σ ∘ x) := funext (σ.map_mulVec P x)
  rw [hermitianPairEval_def, Matrix.sigmaCongruence_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.sigmaConjTranspose_def, Matrix.transpose_transpose, ← hcomp, hermitianPairEval_def]
/-- Orthogonal splitting of `hermitianPairEval` on `hermitianRankOneExt h c`. -/
theorem hermitianPairEval_hermitianRankOneExt {ι E : Type*} [Fintype ι] [CommSemiring E]
    (σ : E → E) (h : Matrix ι ι E) (c : E) (x y : ι ⊕ Unit → E) :
    hermitianPairEval σ (hermitianRankOneExt h c) x y =
      hermitianPairEval σ h (x ∘ Sum.inl) (y ∘ Sum.inl) +
        σ (x (Sum.inr ())) * c * y (Sum.inr ()) := by
  have hinl : ∀ i : ι, (hermitianRankOneExt h c *ᵥ y) (Sum.inl i) =
      (h *ᵥ (y ∘ Sum.inl)) i := fun i ↦ by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hinr : ∀ u : Unit, (hermitianRankOneExt h c *ᵥ y) (Sum.inr u) =
      c * y (Sum.inr ()) := fun u ↦ by
    cases u
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hermitianPairEval_def, hermitianPairEval_def, dotProduct, Fintype.sum_sum_type]
  simp only [Function.comp_apply, hinl, hinr, Fintype.univ_punit, Finset.sum_singleton, dotProduct]
  ring
/-- Vectors supported on `ι` are orthogonal to `hermitianExtBasisVec ι E`. -/
@[simp] theorem hermitianPairEval_inl_hermitianExtBasisVec {ι E : Type*} [Fintype ι]
    [CommSemiring E] (σ : E →+* E) (h : Matrix ι ι E) (c : E) (x : ι → E) :
    hermitianPairEval σ (hermitianRankOneExt h c)
      (Sum.elim x fun _ ↦ 0) (hermitianExtBasisVec ι E) = 0 := by
  have hzero : (hermitianExtBasisVec ι E ∘ Sum.inl) = 0 := rfl
  simp [hermitianPairEval_hermitianRankOneExt, hzero]
/-- `hermitianExtBasisVec ι E` is left-orthogonal to vectors supported on `ι`. -/
@[simp] theorem hermitianPairEval_hermitianExtBasisVec_inl {ι E : Type*} [Fintype ι]
    [CommSemiring E] (σ : E →+* E) (h : Matrix ι ι E) (c : E) (y : ι → E) :
    hermitianPairEval σ (hermitianRankOneExt h c)
      (hermitianExtBasisVec ι E) (Sum.elim y fun _ ↦ 0) = 0 := by
  have hzero : (hermitianExtBasisVec ι E ∘ Sum.inl) = 0 := rfl
  simp [hermitianPairEval_hermitianRankOneExt, hzero]
/-- **Orthogonal quadratic form decomposition** on `V_{n+1} = V_n ⊕^⊥ E e_0`. -/
theorem hermitianFormEval_hermitianRankOneExt {ι E : Type*} [Fintype ι] [CommSemiring E]
    (σ : E → E) (h : Matrix ι ι E) (c : E) (w : ι ⊕ Unit → E) :
    Matrix.hermitianFormEval σ (hermitianRankOneExt h c) w =
      Matrix.hermitianFormEval σ h (w ∘ Sum.inl) + σ (w (Sum.inr ())) * c * w (Sum.inr ()) := by
  rw [← hermitianPairEval_self, hermitianPairEval_hermitianRankOneExt, hermitianPairEval_self]
/-- Quadratic evaluation of `hermitianRankOneExt h c` on `Sum.elim x (fun _ ↦ z)`. -/
@[simp] theorem hermitianFormEval_hermitianRankOneExt_sumElim {ι E : Type*} [Fintype ι]
    [CommSemiring E] (σ : E → E) (h : Matrix ι ι E) (c : E) (x : ι → E) (z : E) :
    Matrix.hermitianFormEval σ (hermitianRankOneExt h c) (Sum.elim x fun _ ↦ z) =
      Matrix.hermitianFormEval σ h x + σ z * c * z :=
  hermitianFormEval_hermitianRankOneExt σ h c (Sum.elim x fun _ ↦ z)
/-- Evaluating the quadratic form of `hermitianRankOneExt h c` at `hermitianExtBasisVec ι E`
recovers `c`. -/
@[simp] theorem hermitianFormEval_hermitianExtBasisVec {ι E : Type*} [Fintype ι] [CommSemiring E]
    (σ : E →+* E) (h : Matrix ι ι E) (c : E) :
    Matrix.hermitianFormEval σ (hermitianRankOneExt h c) (hermitianExtBasisVec ι E) = c := by
  have hzero : (hermitianExtBasisVec ι E ∘ Sum.inl) = 0 := rfl
  simp [hermitianFormEval_hermitianRankOneExt, hzero]
/-- **Block-congruence covariance** of `hermitianRankOneExt` under a block-diagonal transition
matrix `Matrix.fromBlocks P 0 0 (Matrix.diagonal fun _ ↦ d)`. -/
theorem sigmaCongruence_hermitianRankOneExt {ι κ E : Type*} [Fintype ι] [CommSemiring E]
    (σ : E →+* E) (P : Matrix ι κ E) (d : E) (h : Matrix ι ι E) (c : E) :
    Matrix.sigmaCongruence σ (Matrix.fromBlocks P 0 0 (Matrix.diagonal fun _ : Unit ↦ d))
      (hermitianRankOneExt h c) =
      hermitianRankOneExt (Matrix.sigmaCongruence σ P h) (σ d * c * d) := by
  have hconj :
      (Matrix.fromBlocks P 0 0 (Matrix.diagonal fun _ : Unit ↦ d)).sigmaConjTranspose σ =
        Matrix.fromBlocks (P.sigmaConjTranspose σ) 0 0 (Matrix.diagonal fun _ : Unit ↦ σ d) :=
    sum_unit_ext (fun _ _ ↦ rfl) (fun _ ↦ map_zero σ) (fun _ ↦ map_zero σ) rfl
  rw [Matrix.sigmaCongruence_def, hconj, hermitianRankOneExt_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, hermitianRankOneExt_def]
  simp [Matrix.sigmaCongruence_def, Matrix.diagonal_mul_diagonal]
/-- Specialization of `sigmaCongruence_hermitianRankOneExt` with identity `1` on `Unit`. -/
@[simp] theorem sigmaCongruence_fromBlocks_one_hermitianRankOneExt {ι κ E : Type*} [Fintype ι]
    [CommSemiring E] (σ : E →+* E) (P : Matrix ι κ E) (h : Matrix ι ι E) (c : E) :
    Matrix.sigmaCongruence σ (Matrix.fromBlocks P 0 0 (1 : Matrix Unit Unit E))
      (hermitianRankOneExt h c) = hermitianRankOneExt (Matrix.sigmaCongruence σ P h) c := by
  have hone : (1 : Matrix Unit Unit E) = Matrix.diagonal fun _ : Unit ↦ 1 :=
    Matrix.ext fun ⟨⟩ ⟨⟩ ↦ rfl
  rw [hone, sigmaCongruence_hermitianRankOneExt]
  simp
end FormAndCongruence

section DeterminantAndDiscriminant
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [CommRing E]
/-- **Determinant of a rank-one orthogonal extension**:
`(hermitianRankOneExt h c).det = h.det * c`. -/
@[simp] theorem det_hermitianRankOneExt (h : Matrix ι ι E) (c : E) :
    (hermitianRankOneExt h c).det = h.det * c := by
  rw [hermitianRankOneExt_def, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal]
  simp
/-- **Nondegeneracy characterization**: `(hermitianRankOneExt h c).det` is a unit in `E` if and only
if `h.det` is a unit and `c` is a unit. -/
theorem isUnit_det_hermitianRankOneExt_iff (h : Matrix ι ι E) (c : E) :
    IsUnit (hermitianRankOneExt h c).det ↔ IsUnit h.det ∧ IsUnit c := by
  rw [det_hermitianRankOneExt, IsUnit.mul_iff]
/-- Matrix invertibility characterization for `hermitianRankOneExt h c`. -/
theorem isUnit_hermitianRankOneExt_iff (h : Matrix ι ι E) (c : E) :
    IsUnit (hermitianRankOneExt h c) ↔ IsUnit h ∧ IsUnit c := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    isUnit_det_hermitianRankOneExt_iff]
/-- Determinant of a `σ`-conjugate transpose: `(A.sigmaConjTranspose σ).det = σ A.det`. -/
@[scoped simp] theorem det_sigmaConjTranspose (σ : E →+* E) (A : Matrix ι ι E) :
    (A.sigmaConjTranspose σ).det = σ A.det := by
  rw [Matrix.sigmaConjTranspose_def, Matrix.det_transpose, ← RingHom.mapMatrix_apply,
    RingHom.map_det]
/-- If `h` is `σ`-Hermitian, then `σ h.det = h.det`. -/
theorem map_det_of_isSigmaHermitian {σ : E →+* E} {h : Matrix ι ι E}
    (hh : h.IsSigmaHermitian σ) : σ h.det = h.det := by rw [← det_sigmaConjTranspose σ h, hh.eq]
/-- Determinant of a `σ`-congruence: `(sigmaCongruence σ P h).det = σ P.det * P.det * h.det`. -/
theorem det_sigmaCongruence (σ : E →+* E) (P h : Matrix ι ι E) :
    (Matrix.sigmaCongruence σ P h).det = σ P.det * P.det * h.det := by
  rw [Matrix.sigmaCongruence_def, Matrix.det_mul, Matrix.det_mul, det_sigmaConjTranspose]
  ring
private lemma card_add_one_mul_div_two (n : ℕ) :
    (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  rcases n with _ | k
  · simp
  · have hmul : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [hmul, Nat.add_sub_cancel, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
/-- The **signed Hermitian discriminant** `(-1)^(n(n-1)/2) * h.det` of an `n × n` matrix `h`
(`n = Fintype.card ι`), following the Gan–Gross–Prasad discriminant normalization. -/
def hermitianSignedDet (h : Matrix ι ι E) : E :=
  (-1 : E) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) * h.det
/-- Definitional expansion of `GlobalBessel.hermitianSignedDet`. -/
theorem hermitianSignedDet_def (h : Matrix ι ι E) :
    hermitianSignedDet h = (-1 : E) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) * h.det := rfl
@[simp] theorem hermitianSignedDet_one :
    hermitianSignedDet (1 : Matrix ι ι E) =
      (-1 : E) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) := by
  rw [hermitianSignedDet_def, Matrix.det_one, mul_one]
/-- If `h` is `σ`-Hermitian, then `σ` fixes its signed discriminant `hermitianSignedDet h`. -/
theorem map_hermitianSignedDet_of_isSigmaHermitian {σ : E →+* E} {h : Matrix ι ι E}
    (hh : h.IsSigmaHermitian σ) : σ (hermitianSignedDet h) = hermitianSignedDet h := by
  rw [hermitianSignedDet_def, map_mul, map_pow, map_neg, map_one, map_det_of_isSigmaHermitian hh]
/-- Under `σ`-congruence by `P`, `hermitianSignedDet` scales by the norm `σ P.det * P.det`. -/
theorem hermitianSignedDet_sigmaCongruence (σ : E →+* E) (P h : Matrix ι ι E) :
    hermitianSignedDet (Matrix.sigmaCongruence σ P h) =
      σ P.det * P.det * hermitianSignedDet h := by
  rw [hermitianSignedDet_def, hermitianSignedDet_def, det_sigmaCongruence]
  ring
/-- **Signed discriminant of a rank-one orthogonal extension**:
`disc(h ⊕ ⟨c⟩) = (-1)^n * disc(h) * c` where `n = Fintype.card ι`. -/
theorem hermitianSignedDet_hermitianRankOneExt (h : Matrix ι ι E) (c : E) :
    hermitianSignedDet (hermitianRankOneExt h c) =
      (-1 : E) ^ Fintype.card ι * hermitianSignedDet h * c := by
  have hcard : Fintype.card (ι ⊕ Unit) = Fintype.card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_unique]
  have hexp : Fintype.card (ι ⊕ Unit) * (Fintype.card (ι ⊕ Unit) - 1) / 2 =
      Fintype.card ι * (Fintype.card ι - 1) / 2 + Fintype.card ι := by
    rw [hcard, Nat.add_sub_cancel]
    exact card_add_one_mul_div_two (Fintype.card ι)
  rw [hermitianSignedDet_def, hermitianSignedDet_def, hexp, pow_add, det_hermitianRankOneExt]
  ring
/-- `hermitianSignedDet h` is a unit if and only if `h.det` is a unit. -/
theorem isUnit_hermitianSignedDet_iff (h : Matrix ι ι E) :
    IsUnit (hermitianSignedDet h) ↔ IsUnit h.det := by
  rw [hermitianSignedDet_def, IsUnit.mul_iff]
  have hsign : IsUnit ((-1 : E) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2)) :=
    IsUnit.pow _ isUnit_one.neg
  exact ⟨fun ⟨_, hd⟩ ↦ hd, fun hd ↦ ⟨hsign, hd⟩⟩
end DeterminantAndDiscriminant

/-! ### Section 2: `σ`-Unitary Groups and Codimension-One Gan–Gross–Prasad Embedding -/

section SigmaUnitaryAndGGPEmbed
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [CommRing E]
/-- The **`σ`-unitary group** `U_σ(h) ≤ GL(ι, E)` consisting of invertible matrices `g` satisfying
`g.1.sigmaConjTranspose σ * h * g.1 = h`. -/
def sigmaUnitaryGroup (σ : E →+* E) (h : Matrix ι ι E) :
    Subgroup (Matrix.GeneralLinearGroup ι E) where
  carrier := {g | g.1.sigmaConjTranspose σ * h * g.1 = h}
  one_mem' := by
    change (1 : Matrix ι ι E).sigmaConjTranspose σ * h * 1 = h
    rw [Matrix.sigmaConjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1).sigmaConjTranspose σ * h * (a.1 * b.1) = h
    rw [Matrix.sigmaConjTranspose_mul]
    calc
      b.1.sigmaConjTranspose σ * a.1.sigmaConjTranspose σ * h * (a.1 * b.1)
          = b.1.sigmaConjTranspose σ * (a.1.sigmaConjTranspose σ * h * a.1) * b.1 := by
            simp only [Matrix.mul_assoc]
      _ = h := by rw [ha, hb]
  inv_mem' {g} hg := by
    change g.inv.sigmaConjTranspose σ * h * g.inv = h
    have hconj_inv : g.inv.sigmaConjTranspose σ * g.val.sigmaConjTranspose σ = 1 := by
      rw [← Matrix.sigmaConjTranspose_mul, g.val_inv, Matrix.sigmaConjTranspose_one]
    calc
      g.inv.sigmaConjTranspose σ * h * g.inv
          = g.inv.sigmaConjTranspose σ * (g.val.sigmaConjTranspose σ * h * g.val) * g.inv := by
            rw [hg]
      _ = (g.inv.sigmaConjTranspose σ * g.val.sigmaConjTranspose σ) * h * (g.val * g.inv) := by
            simp only [Matrix.mul_assoc]
      _ = h := by rw [hconj_inv, g.val_inv, Matrix.one_mul, Matrix.mul_one]
/-- Definitional expansion of the carrier of `GlobalBessel.sigmaUnitaryGroup`. -/
theorem sigmaUnitaryGroup_def (σ : E →+* E) (h : Matrix ι ι E) :
    (sigmaUnitaryGroup σ h : Set (Matrix.GeneralLinearGroup ι E)) =
      {g | g.1.sigmaConjTranspose σ * h * g.1 = h} := rfl
@[simp, grind =] theorem mem_sigmaUnitaryGroup_iff (σ : E →+* E) (h : Matrix ι ι E)
    {g : Matrix.GeneralLinearGroup ι E} :
    g ∈ sigmaUnitaryGroup σ h ↔ g.1.sigmaConjTranspose σ * h * g.1 = h := Iff.rfl
/-- Membership in `sigmaUnitaryGroup σ h` phrased via `Matrix.sigmaCongruence`. -/
theorem mem_sigmaUnitaryGroup_iff_sigmaCongruence (σ : E →+* E) (h : Matrix ι ι E)
    {g : Matrix.GeneralLinearGroup ι E} :
    g ∈ sigmaUnitaryGroup σ h ↔ Matrix.sigmaCongruence σ g.1 h = h := Iff.rfl
@[scoped simp] theorem sigmaConjTranspose_mul_self_sigmaUnitary {σ : E →+* E} {h : Matrix ι ι E}
    (g : sigmaUnitaryGroup σ h) : g.1.1.sigmaConjTranspose σ * h * g.1.1 = h := g.2
@[scoped simp] theorem sigmaCongruence_sigmaUnitary {σ : E →+* E} {h : Matrix ι ι E}
    (g : sigmaUnitaryGroup σ h) : Matrix.sigmaCongruence σ g.1.1 h = h := g.2
/-- Every element of `sigmaUnitaryGroup σ h` preserves `hermitianPairEval σ h`. -/
@[simp] theorem hermitianPairEval_mulVec_sigmaUnitary {σ : E →+* E} {h : Matrix ι ι E}
    (g : sigmaUnitaryGroup σ h) (x y : ι → E) :
    hermitianPairEval σ h (g.1.1 *ᵥ x) (g.1.1 *ᵥ y) = hermitianPairEval σ h x y := by
  rw [← hermitianPairEval_sigmaCongruence σ g.1.1 h x y, sigmaCongruence_sigmaUnitary]
/-- Every element of `sigmaUnitaryGroup σ h` preserves `Matrix.hermitianFormEval σ h`. -/
@[scoped simp] theorem hermitianFormEval_mulVec_sigmaUnitary {σ : E →+* E} {h : Matrix ι ι E}
    (g : sigmaUnitaryGroup σ h) (w : ι → E) :
    Matrix.hermitianFormEval σ h (g.1.1 *ᵥ w) = Matrix.hermitianFormEval σ h w := by
  rw [← Matrix.hermitianFormEval_sigmaCongruence σ g.1.1 h w, sigmaCongruence_sigmaUnitary]
/-- **Unitary determinant norm-one identity**: when `h.det` is a unit over a commutative ring `E`,
every `g ∈ sigmaUnitaryGroup σ h` satisfies `σ g.1.det * g.1.det = 1`. -/
theorem sigma_det_mul_det_eq_one_of_mem_sigmaUnitary {σ : E →+* E} {h : Matrix ι ι E}
    (hh : IsUnit h.det) {g : Matrix.GeneralLinearGroup ι E} (hg : g ∈ sigmaUnitaryGroup σ h) :
    σ g.1.det * g.1.det = 1 := by
  have hdet : (Matrix.sigmaCongruence σ g.1 h).det = h.det :=
    congrArg Matrix.det ((mem_sigmaUnitaryGroup_iff_sigmaCongruence σ h).mp hg)
  rw [det_sigmaCongruence] at hdet
  obtain ⟨u, hu⟩ := hh
  rw [← hu] at hdet
  have hcancel := congrArg (· * (↑u⁻¹ : E)) hdet
  simpa only [mul_assoc, Units.mul_inv, mul_one, one_mul] using hcancel
/-- Subtype form of `sigma_det_mul_det_eq_one_of_mem_sigmaUnitary`. -/
theorem sigma_det_mul_det_sigmaUnitary {σ : E →+* E} {h : Matrix ι ι E}
    (hh : IsUnit h.det) (g : sigmaUnitaryGroup σ h) :
    σ g.1.1.det * g.1.1.det = 1 := sigma_det_mul_det_eq_one_of_mem_sigmaUnitary hh g.2
variable (ι E) in
/-- Canonical block-diagonal monomorphism `GL(ι, E) →* GL(ι ⊕ Unit, E)` sending `g ↦ diag(g, 1)`. -/
def ggpBlockDiagGL :
    Matrix.GeneralLinearGroup ι E →* Matrix.GeneralLinearGroup (ι ⊕ Unit) E where
  toFun g :=
    { val := hermitianRankOneExt g.val 1
      inv := hermitianRankOneExt g.inv 1
      val_inv := by rw [hermitianRankOneExt_mul, g.val_inv, mul_one, hermitianRankOneExt_one_one]
      inv_val := by rw [hermitianRankOneExt_mul, g.inv_val, mul_one, hermitianRankOneExt_one_one] }
  map_one' := Units.ext hermitianRankOneExt_one_one
  map_mul' a b := Units.ext (by
    change hermitianRankOneExt (a.1 * b.1) 1 =
      hermitianRankOneExt a.1 1 * hermitianRankOneExt b.1 1
    rw [hermitianRankOneExt_mul, mul_one])
/-- Definitional matrix expansion of `GlobalBessel.ggpBlockDiagGL`. -/
theorem ggpBlockDiagGL_def (g : Matrix.GeneralLinearGroup ι E) :
    (ggpBlockDiagGL ι E g : Matrix (ι ⊕ Unit) (ι ⊕ Unit) E) = hermitianRankOneExt g.1 1 := rfl
@[simp, grind =] theorem coe_ggpBlockDiagGL (g : Matrix.GeneralLinearGroup ι E) :
    (ggpBlockDiagGL ι E g : Matrix (ι ⊕ Unit) (ι ⊕ Unit) E) = hermitianRankOneExt g.1 1 := rfl
/-- Injectivity of `ggpBlockDiagGL ι E`. -/
theorem ggpBlockDiagGL_injective : Function.Injective (ggpBlockDiagGL ι E) := fun _ _ hEq ↦
  Units.ext ((hermitianRankOneExt_inj_iff.mp (congrArg Units.val hEq)).1)
theorem det_ggpBlockDiagGL (g : Matrix.GeneralLinearGroup ι E) :
    (ggpBlockDiagGL ι E g : Matrix (ι ⊕ Unit) (ι ⊕ Unit) E).det = g.1.det := by
  rw [coe_ggpBlockDiagGL, det_hermitianRankOneExt, mul_one]
/-- `ggpBlockDiagGL ι E g` preserves `hermitianRankOneExt h c` if and only if `g` preserves `h`. -/
theorem ggpBlockDiagGL_mem_sigmaUnitaryGroup_iff (σ : E →+* E) (h : Matrix ι ι E) (c : E)
    (g : Matrix.GeneralLinearGroup ι E) :
    ggpBlockDiagGL ι E g ∈ sigmaUnitaryGroup σ (hermitianRankOneExt h c) ↔
      g ∈ sigmaUnitaryGroup σ h := by
  rw [mem_sigmaUnitaryGroup_iff, coe_ggpBlockDiagGL, sigmaConjTranspose_hermitianRankOneExt,
    map_one, hermitianRankOneExt_mul, hermitianRankOneExt_mul, one_mul, mul_one,
    hermitianRankOneExt_inj_iff, and_iff_left rfl, mem_sigmaUnitaryGroup_iff]
/-- The **codimension-one Gan–Gross–Prasad unitary embedding**
`U_σ(h) →* U_σ(hermitianRankOneExt h c)` mapping `g ↦ diag(g, 1)`. -/
def ggpUnitaryEmbed (σ : E →+* E) (h : Matrix ι ι E) (c : E) :
    sigmaUnitaryGroup σ h →* sigmaUnitaryGroup σ (hermitianRankOneExt h c) where
  toFun g := ⟨ggpBlockDiagGL ι E g.1, (ggpBlockDiagGL_mem_sigmaUnitaryGroup_iff σ h c g.1).mpr g.2⟩
  map_one' := Subtype.ext (map_one (ggpBlockDiagGL ι E))
  map_mul' a b := Subtype.ext (map_mul (ggpBlockDiagGL ι E) a.1 b.1)
/-- Definitional expansion of `GlobalBessel.ggpUnitaryEmbed`. -/
theorem ggpUnitaryEmbed_def (σ : E →+* E) (h : Matrix ι ι E) (c : E)
    (g : sigmaUnitaryGroup σ h) :
    (ggpUnitaryEmbed σ h c g).1 = ggpBlockDiagGL ι E g.1 := rfl
@[simp, grind =] theorem coe_ggpUnitaryEmbed_gl (σ : E →+* E) (h : Matrix ι ι E) (c : E)
    (g : sigmaUnitaryGroup σ h) :
    (ggpUnitaryEmbed σ h c g).1 = ggpBlockDiagGL ι E g.1 := rfl
@[simp, grind =] theorem coe_ggpUnitaryEmbed_matrix (σ : E →+* E) (h : Matrix ι ι E) (c : E)
    (g : sigmaUnitaryGroup σ h) :
    ((ggpUnitaryEmbed σ h c g).1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) E) =
      hermitianRankOneExt g.1.1 1 := rfl
/-- The Gan–Gross–Prasad unitary embedding `ggpUnitaryEmbed σ h c` is injective. -/
theorem ggpUnitaryEmbed_injective (σ : E →+* E) (h : Matrix ι ι E) (c : E) :
    Function.Injective (ggpUnitaryEmbed σ h c) := fun _ _ hEq ↦
  Subtype.ext (ggpBlockDiagGL_injective (congrArg Subtype.val hEq))
/-- `ggpUnitaryEmbed σ h c` preserves matrix determinants. -/
theorem det_ggpUnitaryEmbed (σ : E →+* E) (h : Matrix ι ι E) (c : E)
    (g : sigmaUnitaryGroup σ h) :
    ((ggpUnitaryEmbed σ h c g).1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) E).det = g.1.1.det := by
  rw [coe_ggpUnitaryEmbed_matrix, det_hermitianRankOneExt, mul_one]
/-- Every element in the image of `ggpUnitaryEmbed σ h c` fixes `hermitianExtBasisVec ι E`. -/
theorem ggpUnitaryEmbed_fixes_basisVec (σ : E →+* E) (h : Matrix ι ι E) (c : E)
    (g : sigmaUnitaryGroup σ h) :
    ((ggpUnitaryEmbed σ h c g).1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) E) *ᵥ
      hermitianExtBasisVec ι E = hermitianExtBasisVec ι E := by
  rw [coe_ggpUnitaryEmbed_matrix, hermitianRankOneExt_mulVec_hermitianExtBasisVec, one_smul]
/-- Action of `ggpUnitaryEmbed σ h c g` on split vectors `Sum.elim x (fun _ ↦ z)`. -/
theorem ggpUnitaryEmbed_mulVec_sumElim (σ : E →+* E) (h : Matrix ι ι E) (c : E)
    (g : sigmaUnitaryGroup σ h) (x : ι → E) (z : E) :
    ((ggpUnitaryEmbed σ h c g).1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) E) *ᵥ Sum.elim x (fun _ ↦ z) =
      Sum.elim (g.1.1 *ᵥ x) (fun _ ↦ z) := by
  ext (i | u)
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · cases u
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
/-- **Gan–Gross–Prasad Codimension-One Unitary Stabilizer Theorem**: when the extension scalar `c`
is a unit (`IsUnit c`), an element `u ∈ sigmaUnitaryGroup σ (hermitianRankOneExt h c)` lies in
`Set.range (ggpUnitaryEmbed σ h c)` if and only if `u` fixes `hermitianExtBasisVec ι E`. -/
theorem mem_range_ggpUnitaryEmbed_iff_fixes_basisVec (σ : E →+* E) (h : Matrix ι ι E)
    {c : E} (hc : IsUnit c) (u : sigmaUnitaryGroup σ (hermitianRankOneExt h c)) :
    u ∈ Set.range (ggpUnitaryEmbed σ h c) ↔
      (u.1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) E) *ᵥ hermitianExtBasisVec ι E =
        hermitianExtBasisVec ι E := by
  refine ⟨?_, fun hfix ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    exact ggpUnitaryEmbed_fixes_basisVec σ h c g
  · let U : Matrix (ι ⊕ Unit) (ι ⊕ Unit) E := u.1.val
    let W : Matrix (ι ⊕ Unit) (ι ⊕ Unit) E := u.1.inv
    have htop_right : ∀ i : ι, U (Sum.inl i) (Sum.inr ()) = 0 := fun i ↦ by
      simpa [U] using congrFun hfix (Sum.inl i)
    have hbot_right : U (Sum.inr ()) (Sum.inr ()) = 1 := by
      simpa [U] using congrFun hfix (Sum.inr ())
    have hbot_left : ∀ j : ι, U (Sum.inr ()) (Sum.inl j) = 0 := fun j ↦ by
      have hentry :
          (U.sigmaConjTranspose σ * hermitianRankOneExt h c * U) (Sum.inr ()) (Sum.inl j) =
            hermitianRankOneExt h c (Sum.inr ()) (Sum.inl j) :=
        congrFun (congrFun u.2 (Sum.inr ())) (Sum.inl j)
      have hmid_inl : ∀ k : ι,
          (U.sigmaConjTranspose σ * hermitianRankOneExt h c) (Sum.inr ()) (Sum.inl k) = 0 :=
        fun k ↦ by simp [Matrix.mul_apply, Fintype.sum_sum_type, htop_right]
      have hmid_inr : ∀ v : Unit,
          (U.sigmaConjTranspose σ * hermitianRankOneExt h c) (Sum.inr ()) (Sum.inr v) = c :=
        fun ⟨⟩ ↦ by simp [Matrix.mul_apply, Fintype.sum_sum_type, htop_right, hbot_right]
      rw [hermitianRankOneExt_apply_inr_inl, Matrix.mul_apply, Fintype.sum_sum_type] at hentry
      simp only [hmid_inl, hmid_inr, zero_mul, Finset.sum_const_zero, zero_add,
        Fintype.univ_punit, Finset.sum_singleton] at hentry
      obtain ⟨cu, rfl⟩ := hc
      simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using
        congrArg ((↑cu⁻¹ : E) * ·) hentry
    let A : Matrix ι ι E := U.toBlocks₁₁
    let B : Matrix ι ι E := W.toBlocks₁₁
    have hU_eq : U = hermitianRankOneExt A 1 :=
      sum_unit_ext (fun _ _ ↦ rfl) htop_right hbot_left hbot_right
    have hAB : A * B = 1 := by
      ext i j
      have hij := congrFun (congrFun u.1.val_inv (Sum.inl i)) (Sum.inl j)
      change (U * W) (Sum.inl i) (Sum.inl j) = _ at hij
      rw [hU_eq, Matrix.mul_apply, Fintype.sum_sum_type] at hij
      simpa [A, B, Matrix.toBlocks₁₁, Matrix.mul_apply, Matrix.one_apply] using hij
    have hBA : B * A = 1 := by
      ext i j
      have hij := congrFun (congrFun u.1.inv_val (Sum.inl i)) (Sum.inl j)
      change (W * U) (Sum.inl i) (Sum.inl j) = _ at hij
      rw [hU_eq, Matrix.mul_apply, Fintype.sum_sum_type] at hij
      simpa [A, B, Matrix.toBlocks₁₁, Matrix.mul_apply, Matrix.one_apply] using hij
    let gGL : Matrix.GeneralLinearGroup ι E := ⟨A, B, hAB, hBA⟩
    have hu_gl : ggpBlockDiagGL ι E gGL = u.1 := Units.ext hU_eq.symm
    exact ⟨⟨gGL, (ggpBlockDiagGL_mem_sigmaUnitaryGroup_iff σ h c gGL).mp (hu_gl ▸ u.2)⟩,
      Subtype.ext hu_gl⟩
/-- `Pi.single` formulation of `mem_range_ggpUnitaryEmbed_iff_fixes_basisVec`. -/
theorem mem_range_ggpUnitaryEmbed_iff_fixes_single (σ : E →+* E) (h : Matrix ι ι E)
    {c : E} (hc : IsUnit c) (u : sigmaUnitaryGroup σ (hermitianRankOneExt h c)) :
    u ∈ Set.range (ggpUnitaryEmbed σ h c) ↔
      (u.1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) E) *ᵥ Pi.single (Sum.inr ()) 1 =
        Pi.single (Sum.inr ()) 1 := by
  rw [← hermitianExtBasisVec_eq_single, mem_range_ggpUnitaryEmbed_iff_fixes_basisVec σ h hc]
end SigmaUnitaryAndGGPEmbed

/-! ### Section 3: Complex Unitary Bridge and Definite / Indefinite Signature Witnesses -/

section ComplexUnitaryBridge
/-- Over any commutative `StarRing`, `sigmaConjTranspose (starRingEnd R)` coincides with `Aᴴ`. -/
@[scoped simp] theorem sigmaConjTranspose_starRingEnd {m n R : Type*} [CommSemiring R] [StarRing R]
    (A : Matrix m n R) : A.sigmaConjTranspose (starRingEnd R) = Aᴴ := by
  ext i j
  rfl
/-- `IsSigmaHermitian (starRingEnd R)` characterizes `Aᴴ = A`. -/
theorem isSigmaHermitian_starRingEnd_iff {n R : Type*} [CommSemiring R] [StarRing R]
    (A : Matrix n n R) : A.IsSigmaHermitian (starRingEnd R) ↔ Aᴴ = A := by
  rw [Matrix.isSigmaHermitian_iff, sigmaConjTranspose_starRingEnd]
/-- Canonical multiplicative isomorphism between Mathlib's `Matrix.unitaryGroup ι R` and
`sigmaUnitaryGroup (starRingEnd R) (1 : Matrix ι ι R)`. -/
def unitaryGroupEquivSigmaUnitaryOne {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [StarRing R] :
    Matrix.unitaryGroup ι R ≃* sigmaUnitaryGroup (starRingEnd R) (1 : Matrix ι ι R) where
  toFun U :=
    ⟨⟨U.1, (star U).1, U.2.2, U.2.1⟩, by
      rw [mem_sigmaUnitaryGroup_iff]
      change U.1.sigmaConjTranspose (starRingEnd R) * 1 * U.1 = 1
      rw [sigmaConjTranspose_starRingEnd, Matrix.mul_one, ← Matrix.star_eq_conjTranspose]
      exact U.2.1⟩
  invFun g :=
    ⟨g.1.1, by
      have hleft : star g.1.1 * g.1.1 = 1 := by
        have hg := g.2
        rw [mem_sigmaUnitaryGroup_iff, sigmaConjTranspose_starRingEnd, Matrix.mul_one,
          ← Matrix.star_eq_conjTranspose] at hg
        exact hg
      have hinv_eq : star g.1.1 = g.1.inv := by
        calc
          star g.1.1 = star g.1.1 * (g.1.1 * g.1.inv) := by rw [g.1.val_inv, Matrix.mul_one]
          _ = (star g.1.1 * g.1.1) * g.1.inv := by rw [Matrix.mul_assoc]
          _ = g.1.inv := by rw [hleft, Matrix.one_mul]
      exact ⟨hleft, hinv_eq ▸ g.1.val_inv⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)
@[simp] theorem coe_unitaryGroupEquivSigmaUnitaryOne {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [StarRing R] (U : Matrix.unitaryGroup ι R) :
    ((unitaryGroupEquivSigmaUnitaryOne U).1 : Matrix ι ι R) = U.1 := rfl
@[simp] theorem coe_unitaryGroupEquivSigmaUnitaryOne_symm {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [StarRing R]
    (g : sigmaUnitaryGroup (starRingEnd R) (1 : Matrix ι ι R)) :
    ((unitaryGroupEquivSigmaUnitaryOne.symm g) : Matrix ι ι R) = g.1.1 := rfl
/-- Every element mapped by `unitaryGroupEquivSigmaUnitaryOne` satisfies the norm-one determinant
law. -/
theorem det_norm_unitaryGroupEquivSigmaUnitaryOne {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [StarRing R] (U : Matrix.unitaryGroup ι R) :
    starRingEnd R ((unitaryGroupEquivSigmaUnitaryOne U).1 : Matrix ι ι R).det *
      ((unitaryGroupEquivSigmaUnitaryOne U).1 : Matrix ι ι R).det = 1 :=
  sigma_det_mul_det_sigmaUnitary (by simp) (unitaryGroupEquivSigmaUnitaryOne U)
/-- Every element mapped by `unitaryGroupEquivSigmaUnitaryOne` preserves the standard Hermitian
form. -/
theorem hermitianFormEval_unitaryGroupEquivSigmaUnitaryOne {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [StarRing R] (U : Matrix.unitaryGroup ι R) (w : ι → R) :
    Matrix.hermitianFormEval (starRingEnd R) (1 : Matrix ι ι R)
      (((unitaryGroupEquivSigmaUnitaryOne U).1 : Matrix ι ι R) *ᵥ w) =
      Matrix.hermitianFormEval (starRingEnd R) (1 : Matrix ι ι R) w :=
  hermitianFormEval_mulVec_sigmaUnitary (unitaryGroupEquivSigmaUnitaryOne U) w
/-- The imaginary phase `i ∈ U(1)` on `Fin 1` over `ℂ`, realized inside
`sigmaUnitaryGroup (starRingEnd ℂ) 1`. -/
def complexPhaseUnitaryOne :
    sigmaUnitaryGroup (starRingEnd ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  unitaryGroupEquivSigmaUnitaryOne ⟨Matrix.diagonal fun _ : Fin 1 ↦ Complex.I, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i
    fin_cases j
    simp⟩
/-- `complexPhaseUnitaryOne` has determinant `Complex.I`. -/
theorem det_complexPhaseUnitaryOne :
    (complexPhaseUnitaryOne.1 : Matrix (Fin 1) (Fin 1) ℂ).det = Complex.I := by
  change (Matrix.diagonal fun _ : Fin 1 ↦ Complex.I).det = Complex.I
  rw [Matrix.det_diagonal]
  simp
/-- `complexPhaseUnitaryOne` preserves the standard Hermitian quadratic form on `Fin 1 → ℂ`. -/
theorem hermitianFormEval_complexPhaseUnitaryOne (w : Fin 1 → ℂ) :
    Matrix.hermitianFormEval (starRingEnd ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
      ((complexPhaseUnitaryOne.1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ w) =
      Matrix.hermitianFormEval (starRingEnd ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) w :=
  hermitianFormEval_mulVec_sigmaUnitary complexPhaseUnitaryOne w
/-- `complexPhaseUnitaryOne` is a non-identity element of `U(1)`. -/
theorem complexPhaseUnitaryOne_ne_one : complexPhaseUnitaryOne ≠ 1 := fun hEq ↦ by
  have hI : (Complex.I : ℂ) = 1 :=
    congrFun (congrFun (congrArg (fun x ↦ (x.1 : Matrix (Fin 1) (Fin 1) ℂ)) hEq) 0) 0
  have him := congrArg Complex.im hI
  norm_num at him
/-- The image `diag(i, 1) ∈ U(2)` of `complexPhaseUnitaryOne` under `ggpUnitaryEmbed` on
`Fin 1 ⊕ Unit`. -/
def complexPhaseUnitaryTwo :
    sigmaUnitaryGroup (starRingEnd ℂ) (hermitianRankOneExt (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) :=
  ggpUnitaryEmbed (starRingEnd ℂ) 1 1 complexPhaseUnitaryOne
/-- `complexPhaseUnitaryTwo` lies in the range of `ggpUnitaryEmbed` and fixes `e_0`. -/
theorem complexPhaseUnitaryTwo_mem_range_and_fixes :
    complexPhaseUnitaryTwo ∈
        Set.range (ggpUnitaryEmbed (starRingEnd ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) ∧
      (complexPhaseUnitaryTwo.1 : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℂ) *ᵥ
        hermitianExtBasisVec (Fin 1) ℂ = hermitianExtBasisVec (Fin 1) ℂ :=
  ⟨⟨complexPhaseUnitaryOne, rfl⟩,
    ggpUnitaryEmbed_fixes_basisVec (starRingEnd ℂ) 1 1 complexPhaseUnitaryOne⟩
/-- `complexPhaseUnitaryTwo` has determinant `Complex.I`. -/
theorem det_complexPhaseUnitaryTwo :
    (complexPhaseUnitaryTwo.1 : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℂ).det = Complex.I := by
  rw [complexPhaseUnitaryTwo, det_ggpUnitaryEmbed, det_complexPhaseUnitaryOne]
/-- `complexPhaseUnitaryTwo` is nontrivial (`≠ 1`). -/
theorem complexPhaseUnitaryTwo_ne_one : complexPhaseUnitaryTwo ≠ 1 := fun hEq ↦ by
  rw [complexPhaseUnitaryTwo, ← map_one (ggpUnitaryEmbed (starRingEnd ℂ) 1 1)] at hEq
  exact complexPhaseUnitaryOne_ne_one (ggpUnitaryEmbed_injective (starRingEnd ℂ) 1 1 hEq)
/-- The indefinite signature `(1, 1)` Hermitian matrix `diag(1, -1)` on `Fin 1 ⊕ Unit` over `ℂ`. -/
abbrev indefiniteFormOneOne : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℂ :=
  hermitianRankOneExt (1 : Matrix (Fin 1) (Fin 1) ℂ) (-1)
/-- `indefiniteFormOneOne` is Hermitian under complex conjugation. -/
theorem isSigmaHermitian_indefiniteFormOneOne :
    indefiniteFormOneOne.IsSigmaHermitian (starRingEnd ℂ) :=
  (isSigmaHermitian_hermitianRankOneExt_iff (starRingEnd ℂ) 1 (-1)).mpr
    ⟨Matrix.isSigmaHermitian_one (starRingEnd ℂ), by simp⟩
/-- `indefiniteFormOneOne` has determinant `-1` and is nondegenerate (`IsUnit`). -/
theorem det_indefiniteFormOneOne :
    indefiniteFormOneOne.det = -1 ∧ IsUnit indefiniteFormOneOne.det :=
  ⟨by rw [det_hermitianRankOneExt, Matrix.det_one, one_mul],
    (isUnit_det_hermitianRankOneExt_iff (1 : Matrix (Fin 1) (Fin 1) ℂ) (-1)).mpr
      ⟨by simp, isUnit_one.neg⟩⟩
/-- Symmetric `2 × 2` hyperbolic block matrix `[[a, b], [b, a]]` on `Fin 1 ⊕ Unit` over `ℂ`. -/
def indefiniteBoostMatrix (a b : ℂ) : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) (Matrix.of fun _ _ ↦ b)
    (Matrix.of fun _ _ ↦ b) (Matrix.of fun _ _ ↦ a)
/-- Definitional expansion of `GlobalBessel.indefiniteBoostMatrix`. -/
theorem indefiniteBoostMatrix_def (a b : ℂ) :
    indefiniteBoostMatrix a b = Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) (Matrix.of fun _ _ ↦ b)
      (Matrix.of fun _ _ ↦ b) (Matrix.of fun _ _ ↦ a) := rfl
/-- Product formula for two symmetric `2 × 2` hyperbolic matrices `indefiniteBoostMatrix`. -/
theorem indefiniteBoostMatrix_mul (a₁ b₁ a₂ b₂ : ℂ) :
    indefiniteBoostMatrix a₁ b₁ * indefiniteBoostMatrix a₂ b₂ =
      indefiniteBoostMatrix (a₁ * a₂ + b₁ * b₂) (a₁ * b₂ + b₁ * a₂) := fin1_unit_ext
    (by simp [indefiniteBoostMatrix, Matrix.mul_apply, Fintype.sum_sum_type])
    (by simp [indefiniteBoostMatrix, Matrix.mul_apply, Fintype.sum_sum_type])
    (by simp [indefiniteBoostMatrix, Matrix.mul_apply, Fintype.sum_sum_type, add_comm])
    (by simp [indefiniteBoostMatrix, Matrix.mul_apply, Fintype.sum_sum_type, add_comm])
/-- Explicit rational Lorentz boost `[[5/3, 4/3], [4/3, 5/3]]` in `U(1, 1)`. -/
noncomputable def indefiniteBoostUnitary :
    sigmaUnitaryGroup (starRingEnd ℂ) indefiniteFormOneOne :=
  ⟨{ val := indefiniteBoostMatrix (5 / 3) (4 / 3)
     inv := indefiniteBoostMatrix (5 / 3) (-4 / 3)
     val_inv := by
       rw [indefiniteBoostMatrix_mul]
       exact fin1_unit_ext (by norm_num [indefiniteBoostMatrix])
         (by norm_num [indefiniteBoostMatrix]) (by norm_num [indefiniteBoostMatrix])
         (by norm_num [indefiniteBoostMatrix])
     inv_val := by
       rw [indefiniteBoostMatrix_mul]
       exact fin1_unit_ext (by norm_num [indefiniteBoostMatrix])
         (by norm_num [indefiniteBoostMatrix]) (by norm_num [indefiniteBoostMatrix])
         (by norm_num [indefiniteBoostMatrix]) },
   by
     rw [mem_sigmaUnitaryGroup_iff]
     change (indefiniteBoostMatrix (5 / 3) (4 / 3)).sigmaConjTranspose (starRingEnd ℂ) *
       indefiniteFormOneOne * indefiniteBoostMatrix (5 / 3) (4 / 3) = indefiniteFormOneOne
     have hconj : (indefiniteBoostMatrix (5 / 3) (4 / 3))ᴴ =
         indefiniteBoostMatrix (5 / 3) (4 / 3) :=
       fin1_unit_ext (by norm_num [indefiniteBoostMatrix]) (by norm_num [indefiniteBoostMatrix])
         (by norm_num [indefiniteBoostMatrix]) (by norm_num [indefiniteBoostMatrix])
     rw [sigmaConjTranspose_starRingEnd, hconj]
     exact fin1_unit_ext
       (by norm_num [indefiniteBoostMatrix, Matrix.mul_apply, Fintype.sum_sum_type])
       (by norm_num [indefiniteBoostMatrix, Matrix.mul_apply, Fintype.sum_sum_type])
       (by norm_num [indefiniteBoostMatrix, Matrix.mul_apply, Fintype.sum_sum_type])
       (by norm_num [indefiniteBoostMatrix, Matrix.mul_apply, Fintype.sum_sum_type])⟩
/-- `indefiniteBoostUnitary` preserves the signature `(1, 1)` Hermitian quadratic form. -/
theorem hermitianFormEval_indefiniteBoostUnitary (w : Fin 1 ⊕ Unit → ℂ) :
    Matrix.hermitianFormEval (starRingEnd ℂ) indefiniteFormOneOne
      ((indefiniteBoostUnitary.1 : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℂ) *ᵥ w) =
      Matrix.hermitianFormEval (starRingEnd ℂ) indefiniteFormOneOne w :=
  hermitianFormEval_mulVec_sigmaUnitary indefiniteBoostUnitary w
/-- Action of `indefiniteBoostUnitary` on `hermitianExtBasisVec (Fin 1) ℂ` at `Sum.inl 0`. -/
theorem mulVec_indefiniteBoostUnitary_basisVec_inl :
    ((indefiniteBoostUnitary.1 : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℂ) *ᵥ
      hermitianExtBasisVec (Fin 1) ℂ) (Sum.inl 0) = 4 / 3 := by
  rw [mulVec_hermitianExtBasisVec]
  rfl
/-- The hyperbolic boost `indefiniteBoostUnitary ∈ U(1, 1)` moves `hermitianExtBasisVec (Fin 1) ℂ`
and therefore lies outside the embedded `U(1)` subgroup. -/
theorem indefiniteBoostUnitary_notMem_range_ggpUnitaryEmbed :
    indefiniteBoostUnitary ∉
      Set.range (ggpUnitaryEmbed (starRingEnd ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) (-1)) := by
  intro hmem
  have hfix := (mem_range_ggpUnitaryEmbed_iff_fixes_basisVec (starRingEnd ℂ)
    (1 : Matrix (Fin 1) (Fin 1) ℂ) isUnit_one.neg indefiniteBoostUnitary).mp hmem
  have hcoord := congrFun hfix (Sum.inl 0)
  rw [mulVec_indefiniteBoostUnitary_basisVec_inl, hermitianExtBasisVec_inl] at hcoord
  norm_num at hcoord
end ComplexUnitaryBridge

/-! ### Section 4: Local Hasse–Hermitian Sign Families and GGP `ε`-Coherent Dichotomy -/

section HasseSignCoherence
/-- Global product `∏ v ∈ S, ε v` in `ℤˣ = {±1}` of a local sign family `ε : P → ℤˣ` across `S`. -/
def globalHasseSignProd {P : Type*} (S : Finset P) (ε : P → ℤˣ) : ℤˣ := ∏ v ∈ S, ε v
/-- Definitional expansion of `GlobalBessel.globalHasseSignProd`. -/
theorem globalHasseSignProd_def {P : Type*} (S : Finset P) (ε : P → ℤˣ) :
    globalHasseSignProd S ε = ∏ v ∈ S, ε v := rfl
@[simp] theorem globalHasseSignProd_empty {P : Type*} (ε : P → ℤˣ) :
    globalHasseSignProd (∅ : Finset P) ε = 1 := rfl
@[simp] theorem globalHasseSignProd_singleton {P : Type*} (v : P) (ε : P → ℤˣ) :
    globalHasseSignProd ({v} : Finset P) ε = ε v := Finset.prod_singleton ε v
@[simp] theorem globalHasseSignProd_const_one {P : Type*} (S : Finset P) :
    globalHasseSignProd S (fun _ : P ↦ (1 : ℤˣ)) = 1 := Finset.prod_const_one
/-- Multiplicativity of `globalHasseSignProd` in the sign family. -/
theorem globalHasseSignProd_mul_distrib {P : Type*} (S : Finset P) (ε₁ ε₂ : P → ℤˣ) :
    globalHasseSignProd S (fun v ↦ ε₁ v * ε₂ v) =
      globalHasseSignProd S ε₁ * globalHasseSignProd S ε₂ := Finset.prod_mul_distrib
/-- Every `globalHasseSignProd S ε` squares to `1` in `ℤˣ`. -/
theorem globalHasseSignProd_mul_self {P : Type*} (S : Finset P) (ε : P → ℤˣ) :
    globalHasseSignProd S ε * globalHasseSignProd S ε = 1 :=
  Int.units_mul_self (globalHasseSignProd S ε)
/-- Every `globalHasseSignProd S ε` takes value `1` or `-1` in `ℤˣ`. -/
theorem globalHasseSignProd_eq_one_or_neg_one {P : Type*} (S : Finset P) (ε : P → ℤˣ) :
    globalHasseSignProd S ε = 1 ∨ globalHasseSignProd S ε = -1 :=
  Int.units_eq_one_or (globalHasseSignProd S ε)
/-- **Global product-one sign coherence** (`∏_{v ∈ S} ε(v) = 1`), encoding Hilbert reciprocity
for the local Hasse–discriminant invariants of a global Hermitian space. -/
def IsProductOneSign {P : Type*} (S : Finset P) (ε : P → ℤˣ) : Prop := globalHasseSignProd S ε = 1
/-- Definitional expansion of `GlobalBessel.IsProductOneSign`. -/
theorem isProductOneSign_def {P : Type*} (S : Finset P) (ε : P → ℤˣ) :
    IsProductOneSign S ε = (globalHasseSignProd S ε = 1) := rfl
@[grind =] theorem isProductOneSign_iff {P : Type*} (S : Finset P) (ε : P → ℤˣ) :
    IsProductOneSign S ε ↔ globalHasseSignProd S ε = 1 := Iff.rfl
/-- Over the empty set of places, every sign family has global product `1`. -/
@[simp] theorem isProductOneSign_empty {P : Type*} (ε : P → ℤˣ) :
    IsProductOneSign (∅ : Finset P) ε := globalHasseSignProd_empty ε
/-- The constant `+1` sign family satisfies `IsProductOneSign` over every finite `S`. -/
@[simp] theorem isProductOneSign_const_one {P : Type*} (S : Finset P) :
    IsProductOneSign S (fun _ : P ↦ (1 : ℤˣ)) := globalHasseSignProd_const_one S
/-- Pointwise multiplication of two product-one sign families preserves `IsProductOneSign`. -/
theorem IsProductOneSign.mul {P : Type*} {S : Finset P} {ε₁ ε₂ : P → ℤˣ}
    (h₁ : IsProductOneSign S ε₁) (h₂ : IsProductOneSign S ε₂) :
    IsProductOneSign S (fun v ↦ ε₁ v * ε₂ v) := by
  rw [isProductOneSign_iff, globalHasseSignProd_mul_distrib, h₁, h₂, mul_one]
/-- Over a two-element set `{v₁, v₂}` (`v₁ ≠ v₂`), the constant `-1` sign family has product `1`. -/
theorem isProductOneSign_pair_neg_one {P : Type*} [DecidableEq P] {v₁ v₂ : P} (hne : v₁ ≠ v₂) :
    IsProductOneSign ({v₁, v₂} : Finset P) (fun _ ↦ (-1 : ℤˣ)) := by
  rw [isProductOneSign_iff, globalHasseSignProd_def, Finset.prod_pair hne]
  decide
/-- **Gan–Gross–Prasad local `ε`-coherence**: `χV : P → ℤˣ` matches `εGgp` on `S` and equals `1`
outside `S`. -/
def IsCoherentHasseSign {P : Type*} (S : Finset P) (εGgp χV : P → ℤˣ) : Prop :=
  (∀ v ∈ S, χV v = εGgp v) ∧ ∀ v, v ∉ S → χV v = 1
/-- Definitional expansion of `GlobalBessel.IsCoherentHasseSign`. -/
theorem isCoherentHasseSign_def {P : Type*} (S : Finset P) (εGgp χV : P → ℤˣ) :
    IsCoherentHasseSign S εGgp χV = ((∀ v ∈ S, χV v = εGgp v) ∧ ∀ v, v ∉ S → χV v = 1) := rfl
@[grind =] theorem isCoherentHasseSign_iff {P : Type*} (S : Finset P) (εGgp χV : P → ℤˣ) :
    IsCoherentHasseSign S εGgp χV ↔ (∀ v ∈ S, χV v = εGgp v) ∧ ∀ v, v ∉ S → χV v = 1 := Iff.rfl
/-- Equivalent local root-number product formulation of `IsCoherentHasseSign`: for `v ∈ S`,
`χV v = εGgp v` iff `εGgp v * χV v = 1` in `ℤˣ`. -/
theorem isCoherentHasseSign_iff_mul_eq_one {P : Type*} (S : Finset P) (εGgp χV : P → ℤˣ) :
    IsCoherentHasseSign S εGgp χV ↔
      (∀ v ∈ S, εGgp v * χV v = 1) ∧ ∀ v, v ∉ S → χV v = 1 := by
  rw [isCoherentHasseSign_iff]
  refine and_congr ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩ Iff.rfl
  · rw [h v hv]
    exact Int.units_mul_self (εGgp v)
  · calc
      χV v = (εGgp v * εGgp v) * χV v := by rw [Int.units_mul_self, one_mul]
      _ = εGgp v * (εGgp v * χV v) := by rw [mul_assoc]
      _ = εGgp v := by rw [h v hv, mul_one]
/-- Canonical constructor of the `ε`-coherent local Hasse-sign family supported on `S`. -/
def coherentHasseSign {P : Type*} [DecidableEq P] (S : Finset P) (εGgp : P → ℤˣ) (v : P) : ℤˣ :=
  if v ∈ S then εGgp v else 1
/-- Definitional expansion of `GlobalBessel.coherentHasseSign`. -/
theorem coherentHasseSign_def {P : Type*} [DecidableEq P] (S : Finset P) (εGgp : P → ℤˣ) (v : P) :
    coherentHasseSign S εGgp v = if v ∈ S then εGgp v else 1 := rfl
@[simp] theorem coherentHasseSign_of_mem {P : Type*} [DecidableEq P] {S : Finset P}
    (εGgp : P → ℤˣ) {v : P} (hv : v ∈ S) : coherentHasseSign S εGgp v = εGgp v := by
  simp [coherentHasseSign_def, hv]
@[simp] theorem coherentHasseSign_of_notMem {P : Type*} [DecidableEq P] {S : Finset P}
    (εGgp : P → ℤˣ) {v : P} (hv : v ∉ S) : coherentHasseSign S εGgp v = 1 := by
  simp [coherentHasseSign_def, hv]
/-- `coherentHasseSign S εGgp` satisfies `IsCoherentHasseSign S εGgp`. -/
theorem isCoherentHasseSign_coherentHasseSign {P : Type*} [DecidableEq P] (S : Finset P)
    (εGgp : P → ℤˣ) : IsCoherentHasseSign S εGgp (coherentHasseSign S εGgp) :=
  ⟨fun _ hv ↦ coherentHasseSign_of_mem εGgp hv, fun _ hv ↦ coherentHasseSign_of_notMem εGgp hv⟩
/-- The trivial sign family `1` is coherent with `εGgp = 1` over any `S`. -/
@[simp] theorem isCoherentHasseSign_const_one {P : Type*} (S : Finset P) :
    IsCoherentHasseSign S (fun _ : P ↦ (1 : ℤˣ)) (fun _ : P ↦ (1 : ℤˣ)) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- Over the empty set of nonsplit places, `fun _ ↦ 1` is coherent with any `εGgp`. -/
@[simp] theorem isCoherentHasseSign_empty {P : Type*} (εGgp : P → ℤˣ) :
    IsCoherentHasseSign (∅ : Finset P) εGgp (fun _ : P ↦ (1 : ℤˣ)) :=
  ⟨fun _ hv ↦ False.elim (Finset.notMem_empty _ hv), fun _ _ ↦ rfl⟩
/-- Any two local Hasse-sign families coherent with `(S, εGgp)` are equal everywhere on `P`. -/
theorem IsCoherentHasseSign.eq_of_isCoherentHasseSign {P : Type*} {S : Finset P}
    {εGgp χ₁ χ₂ : P → ℤˣ} (h₁ : IsCoherentHasseSign S εGgp χ₁)
    (h₂ : IsCoherentHasseSign S εGgp χ₂) : χ₁ = χ₂ := by
  classical
  ext v
  by_cases hv : v ∈ S
  · rw [h₁.1 v hv, h₂.1 v hv]
  · rw [h₁.2 v hv, h₂.2 v hv]
/-- Any `ε`-coherent local Hasse-sign family has global product `globalHasseSignProd S εGgp`. -/
theorem IsCoherentHasseSign.globalHasseSignProd_eq {P : Type*} {S : Finset P}
    {εGgp χV : P → ℤˣ} (hcoh : IsCoherentHasseSign S εGgp χV) :
    globalHasseSignProd S χV = globalHasseSignProd S εGgp := Finset.prod_congr rfl hcoh.1
/-- **Existence and uniqueness of the `ε`-coherent local Hermitian Hasse-sign family**. -/
theorem existsUnique_coherentHermitianSign {P : Type*} (S : Finset P) (εGgp : P → ℤˣ) :
    ∃! χV : P → ℤˣ, IsCoherentHasseSign S εGgp χV := by
  classical
  exact ⟨coherentHasseSign S εGgp, isCoherentHasseSign_coherentHasseSign S εGgp,
    fun _ hχ ↦ hχ.eq_of_isCoherentHasseSign (isCoherentHasseSign_coherentHasseSign S εGgp)⟩
/-- **Gan–Gross–Prasad Global Root-Number Obstruction / Unique Inner-Form Dichotomy**: a global
product-one Hermitian sign family `χV : P → ℤˣ` matching all local GGP root numbers exists if and
only if `globalHasseSignProd S εGgp = 1`. -/
theorem coherentHermitianSign_global_sign_iff {P : Type*} (S : Finset P) (εGgp : P → ℤˣ) :
    (∃ χV : P → ℤˣ, IsProductOneSign S χV ∧ IsCoherentHasseSign S εGgp χV) ↔
      globalHasseSignProd S εGgp = 1 := by
  classical
  refine ⟨?_, fun hprod ↦ ?_⟩
  · rintro ⟨χV, hprod, hcoh⟩
    rw [← hcoh.globalHasseSignProd_eq]
    exact hprod
  · refine ⟨coherentHasseSign S εGgp, ?_, isCoherentHasseSign_coherentHasseSign S εGgp⟩
    rw [isProductOneSign_iff,
      (isCoherentHasseSign_coherentHasseSign S εGgp).globalHasseSignProd_eq]
    exact hprod
/-- Equivalent formulation of `coherentHermitianSign_global_sign_iff` via `IsProductOneSign`. -/
theorem coherentHermitianSign_isProductOneSign_iff {P : Type*} (S : Finset P) (εGgp : P → ℤˣ) :
    (∃ χV : P → ℤˣ, IsProductOneSign S χV ∧ IsCoherentHasseSign S εGgp χV) ↔
      IsProductOneSign S εGgp := coherentHermitianSign_global_sign_iff S εGgp
/-- When the global GGP root number equals `+1`, there exists a **unique** global product-one
Hermitian Hasse-sign family matching all local root numbers. -/
theorem existsUnique_global_coherentHermitianSign_of_prod_eq_one {P : Type*} (S : Finset P)
    {εGgp : P → ℤˣ} (hprod : globalHasseSignProd S εGgp = 1) :
    ∃! χV : P → ℤˣ, IsProductOneSign S χV ∧ IsCoherentHasseSign S εGgp χV := by
  classical
  have hcoh := isCoherentHasseSign_coherentHasseSign S εGgp
  have hp : IsProductOneSign S (coherentHasseSign S εGgp) := by
    rw [isProductOneSign_iff, hcoh.globalHasseSignProd_eq]
    exact hprod
  exact ⟨coherentHasseSign S εGgp, ⟨hp, hcoh⟩, fun _ ⟨_, hχ⟩ ↦ hχ.eq_of_isCoherentHasseSign hcoh⟩
/-- Single-place Hasse-sign modification flipping `χ` to `-χ v₀` at `v₀`. -/
def flipHasseSign {P : Type*} [DecidableEq P] (χ : P → ℤˣ) (v₀ v : P) : ℤˣ :=
  if v = v₀ then -χ v else χ v
/-- Definitional expansion of `GlobalBessel.flipHasseSign`. -/
theorem flipHasseSign_def {P : Type*} [DecidableEq P] (χ : P → ℤˣ) (v₀ v : P) :
    flipHasseSign χ v₀ v = if v = v₀ then -χ v else χ v := rfl
@[simp] theorem flipHasseSign_self {P : Type*} [DecidableEq P] (χ : P → ℤˣ) (v₀ : P) :
    flipHasseSign χ v₀ v₀ = -χ v₀ := by simp [flipHasseSign_def]
@[simp] theorem flipHasseSign_of_ne {P : Type*} [DecidableEq P] (χ : P → ℤˣ) {v₀ v : P}
    (h : v ≠ v₀) : flipHasseSign χ v₀ v = χ v := by simp [flipHasseSign_def, h]
@[simp] theorem flipHasseSign_flipHasseSign {P : Type*} [DecidableEq P] (χ : P → ℤˣ) (v₀ : P) :
    flipHasseSign (flipHasseSign χ v₀) v₀ = χ := by
  ext v
  by_cases hv : v = v₀
  · subst hv
    simp
  · simp [hv]
/-- **Single-place Hasse-sign flip law**: flipping at `v₀ ∈ S` negates `globalHasseSignProd S`. -/
theorem globalHasseSignProd_flipHasseSign_of_mem {P : Type*} [DecidableEq P] {S : Finset P}
    (χ : P → ℤˣ) {v₀ : P} (hv₀ : v₀ ∈ S) :
    globalHasseSignProd S (flipHasseSign χ v₀) = -globalHasseSignProd S χ := by
  rw [globalHasseSignProd_def, globalHasseSignProd_def, ← Finset.mul_prod_erase S _ hv₀,
    ← Finset.mul_prod_erase S χ hv₀, flipHasseSign_self]
  have herase : ∏ v ∈ S.erase v₀, flipHasseSign χ v₀ v = ∏ v ∈ S.erase v₀, χ v :=
    Finset.prod_congr rfl fun _ hv ↦ flipHasseSign_of_ne χ (Finset.ne_of_mem_erase hv)
  rw [herase, neg_mul]
/-- Flipping a place `v₀ ∉ S` outside `S` leaves `globalHasseSignProd S` unchanged. -/
theorem globalHasseSignProd_flipHasseSign_of_notMem {P : Type*} [DecidableEq P] {S : Finset P}
    (χ : P → ℤˣ) {v₀ : P} (hv₀ : v₀ ∉ S) :
    globalHasseSignProd S (flipHasseSign χ v₀) = globalHasseSignProd S χ :=
  Finset.prod_congr rfl fun _ hv ↦ flipHasseSign_of_ne χ fun hEq ↦ hv₀ (hEq ▸ hv)
/-- Modifying a global product-one Hasse-sign family at a single nonsplit place `v₀ ∈ S` flips its
global sign from `+1` to `-1` and breaks global product-one coherence. -/
theorem not_isProductOneSign_flipHasseSign_of_isProductOneSign {P : Type*} [DecidableEq P]
    {S : Finset P} {χ : P → ℤˣ} {v₀ : P} (hv₀ : v₀ ∈ S) (hχ : IsProductOneSign S χ) :
    globalHasseSignProd S (flipHasseSign χ v₀) = -1 ∧
      ¬ IsProductOneSign S (flipHasseSign χ v₀) := by
  have hneg : globalHasseSignProd S (flipHasseSign χ v₀) = -1 := by
    rw [globalHasseSignProd_flipHasseSign_of_mem χ hv₀, hχ]
  refine ⟨hneg, ?_⟩
  rw [isProductOneSign_iff, hneg]
  decide
/-- When `globalHasseSignProd S χ = -1`, flipping at any `v₀ ∈ S` restores `IsProductOneSign`. -/
theorem isProductOneSign_flipHasseSign_of_prod_eq_neg_one {P : Type*} [DecidableEq P]
    {S : Finset P} {χ : P → ℤˣ} {v₀ : P} (hv₀ : v₀ ∈ S)
    (hχ : globalHasseSignProd S χ = -1) :
    IsProductOneSign S (flipHasseSign χ v₀) := by
  rw [isProductOneSign_iff, globalHasseSignProd_flipHasseSign_of_mem χ hv₀, hχ, neg_neg]
/-- Flipping local Hasse signs at any two places `v₁, v₂ ∈ S` preserves `IsProductOneSign`. -/
theorem isProductOneSign_flipHasseSign_twice_of_mem {P : Type*} [DecidableEq P]
    {S : Finset P} {χ : P → ℤˣ} {v₁ v₂ : P} (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S)
    (hχ : IsProductOneSign S χ) :
    IsProductOneSign S (flipHasseSign (flipHasseSign χ v₁) v₂) := by
  rw [isProductOneSign_iff, globalHasseSignProd_flipHasseSign_of_mem _ hv₂,
    globalHasseSignProd_flipHasseSign_of_mem _ hv₁, neg_neg]
  exact hχ
end HasseSignCoherence

/-! ### Section 5: Sharpness Counterexamples and Non-Vacuity Witnesses -/

section SharpnessAndWitnesses
/-- **Sharpness of `IsUnit c` in the Gan–Gross–Prasad stabilizer theorem**: when `c = 0` on
`h = 1` over `ℂ`, the unipotent shear `[[1, 0], [1, 1]]` lies in
`sigmaUnitaryGroup (starRingEnd ℂ) (hermitianRankOneExt 1 0)` and fixes
`hermitianExtBasisVec (Fin 1) ℂ`, yet is outside
`Set.range (ggpUnitaryEmbed (starRingEnd ℂ) 1 0)`. -/
theorem exists_stabilizer_notMem_range_ggpUnitaryEmbed_of_c_eq_zero :
    ∃ u : sigmaUnitaryGroup (starRingEnd ℂ)
        (hermitianRankOneExt (1 : Matrix (Fin 1) (Fin 1) ℂ) 0),
      (u.1 : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℂ) *ᵥ hermitianExtBasisVec (Fin 1) ℂ =
        hermitianExtBasisVec (Fin 1) ℂ ∧
      u ∉ Set.range (ggpUnitaryEmbed (starRingEnd ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 0) := by
  let shearMat : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℂ :=
    Matrix.fromBlocks 1 0 (Matrix.of fun _ _ ↦ 1) 1
  let shearGL : Matrix.GeneralLinearGroup (Fin 1 ⊕ Unit) ℂ :=
    { val := shearMat
      inv := Matrix.fromBlocks 1 0 (Matrix.of fun _ _ ↦ -1) 1
      val_inv := by
        rw [Matrix.fromBlocks_multiply]
        exact fin1_unit_ext (by simp) (by simp) (by simp) (by simp)
      inv_val := by
        rw [Matrix.fromBlocks_multiply]
        exact fin1_unit_ext (by simp) (by simp) (by simp) (by simp) }
  have hmem : shearGL ∈ sigmaUnitaryGroup (starRingEnd ℂ)
      (hermitianRankOneExt (1 : Matrix (Fin 1) (Fin 1) ℂ) 0) := by
    rw [mem_sigmaUnitaryGroup_iff]
    exact fin1_unit_ext
      (by simp [shearGL, shearMat, Matrix.mul_apply, Fintype.sum_sum_type])
      (by simp [shearGL, shearMat, Matrix.mul_apply, Fintype.sum_sum_type])
      (by simp [shearGL, shearMat, Matrix.mul_apply, Fintype.sum_sum_type])
      (by simp [shearGL, shearMat, Matrix.mul_apply, Fintype.sum_sum_type])
  refine ⟨⟨shearGL, hmem⟩, ?_, ?_⟩
  · ext (i | ⟨⟩)
    · fin_cases i
      simp [shearGL, shearMat]
    · simp [shearGL, shearMat]
  · rintro ⟨g, hg⟩
    have hentry := congrFun (congrFun (congrArg (fun x ↦
      (x.1 : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℂ)) hg) (Sum.inr ())) (Sum.inl 0)
    simp [shearGL, shearMat] at hentry
/-- **Sharpness of `IsUnit h.det` in the unitary determinant norm-one theorem**: when `h = 0`,
there exists `g ∈ sigmaUnitaryGroup (starRingEnd ℂ) 0` on `Fin 1` with
`starRingEnd ℂ g.1.1.det * g.1.1.det ≠ 1`. -/
theorem exists_mem_sigmaUnitaryGroup_sigma_det_mul_det_ne_one_of_h_eq_zero :
    ∃ g : sigmaUnitaryGroup (starRingEnd ℂ) (0 : Matrix (Fin 1) (Fin 1) ℂ),
      starRingEnd ℂ g.1.1.det * g.1.1.det ≠ 1 := by
  have hdiag (a b : ℂ) (hab : a * b = 1) :
      Matrix.diagonal (fun _ : Fin 1 ↦ a) * Matrix.diagonal (fun _ : Fin 1 ↦ b) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simpa [Matrix.diagonal_mul_diagonal] using hab
  let gGL : Matrix.GeneralLinearGroup (Fin 1) ℂ :=
    ⟨Matrix.diagonal fun _ ↦ 2, Matrix.diagonal fun _ ↦ 1 / 2,
      hdiag 2 (1 / 2) (by norm_num), hdiag (1 / 2) 2 (by norm_num)⟩
  refine ⟨⟨gGL, by simp [mem_sigmaUnitaryGroup_iff]⟩, ?_⟩
  have hdet : gGL.1.det = (2 : ℂ) := by simp [gGL]
  rw [hdet, map_ofNat]
  norm_num
/-- **Global root-number `-1` obstruction witness** on `Fin 2`. -/
theorem exists_global_root_neg_one_obstruction :
    ∃ (S : Finset (Fin 2)) (εGgp : Fin 2 → ℤˣ),
      globalHasseSignProd S εGgp = -1 ∧
        ¬ ∃ χV : Fin 2 → ℤˣ, IsProductOneSign S χV ∧ IsCoherentHasseSign S εGgp χV := by
  refine ⟨{0}, fun i ↦ if i = 0 then -1 else 1, ?_, ?_⟩
  · rw [globalHasseSignProd_singleton]
    rfl
  · rw [coherentHermitianSign_global_sign_iff, globalHasseSignProd_singleton]
    decide
/-- **Non-trivial global `+1` witness**: two nonsplit places `{0, 1}` with local root numbers `-1`
have global product `+1` and admit a unique global product-one `ε`-coherent Hasse-sign family. -/
theorem existsUnique_global_coherentHermitianSign_twoPlace :
    ∃! χV : Fin 2 → ℤˣ,
      IsProductOneSign ({0, 1} : Finset (Fin 2)) χV ∧
        IsCoherentHasseSign ({0, 1} : Finset (Fin 2)) (fun _ ↦ (-1 : ℤˣ)) χV :=
  existsUnique_global_coherentHermitianSign_of_prod_eq_one {0, 1}
    (isProductOneSign_pair_neg_one (by decide))
/-- Closed two-place ground witness for `GlobalBessel.IsCoherentHasseSign`. -/
theorem isCoherentHasseSign_twoPlace_neg :
    IsCoherentHasseSign ({0, 1} : Finset (Fin 2)) (fun _ ↦ (-1 : ℤˣ))
      (coherentHasseSign ({0, 1} : Finset (Fin 2)) (fun _ ↦ (-1 : ℤˣ))) :=
  isCoherentHasseSign_coherentHasseSign _ _
/-- Closed three-place ground witness for `GlobalBessel.IsCoherentHasseSign` with a split place. -/
theorem isCoherentHasseSign_threePlace_mixed :
    IsCoherentHasseSign ({0, 1} : Finset (Fin 3)) (fun _ ↦ (-1 : ℤˣ))
      (coherentHasseSign ({0, 1} : Finset (Fin 3)) (fun _ ↦ (-1 : ℤˣ))) :=
  isCoherentHasseSign_coherentHasseSign _ _
/-- Closed two-place ground witness for `GlobalBessel.IsProductOneSign` (`(-1) * (-1) = 1`). -/
theorem isProductOneSign_twoPlace_neg :
    IsProductOneSign ({0, 1} : Finset (Fin 2)) (fun _ ↦ (-1 : ℤˣ)) :=
  isProductOneSign_pair_neg_one (by decide)
/-- Closed three-place ground witness for `GlobalBessel.IsProductOneSign` with a split place. -/
theorem isProductOneSign_threePlace_mixed :
    IsProductOneSign ({0, 1} : Finset (Fin 3))
      (coherentHasseSign ({0, 1} : Finset (Fin 3)) (fun _ ↦ (-1 : ℤˣ))) := by
  rw [isProductOneSign_iff, isCoherentHasseSign_threePlace_mixed.globalHasseSignProd_eq]
  exact isProductOneSign_pair_neg_one (by decide)
end SharpnessAndWitnesses

end GlobalBessel
