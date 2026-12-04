module

public import PaperLib.NumberTheory.Transcendental.ReflexLogarithmicDerivative
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Chowla–Selberg–Colmez CM Abelian Variety Period Formula and Stable Faltings Height

Archimedean period lattices, `log_Gamma_rat_symm_sub`, Lerch–Gamma logarithmic derivatives,
Colmez spectral weights, abelian–Galois kernel compatibility, and $2^g$-averaged Faltings heights
(Chowla–Selberg 1967, Gross 1978, Colmez 1993, Andreatta–Goren–Howard–Madapusi Pera 2018).
-/
@[expose] public section
namespace NumberTheory.Transcendental.ColmezPeriod
open Complex Finset Matrix
open scoped NumberTheory.Transcendental.ReflexLog
/-! ### 1. Archimedean Period Lattices and Stable Faltings Height in Arbitrary Dimension -/
/-- A rank-$2g$ period lattice framing in $\mathbb{C}^g$ with polarization norm `normFactor`. -/
structure CMPeriodLattice (g : ℕ) where
  /-- The $2g$ complex basis vectors in $\mathbb{C}^g$. -/
  basis : Fin (2 * g) → Fin g → ℂ
  /-- Normalization factor $N(\mathfrak{a})$ tracking fractional-ideal index scaling. -/
  normFactor : ℝ
/-- The $2g \times 2g$ real period matrix of a complex period lattice in $\mathbb{C}^g$. -/
noncomputable def CMPeriodLattice.realPeriodMatrix {g : ℕ} (L : CMPeriodLattice g) : Matrix (Fin (2
    * g)) (Fin (2 * g)) ℝ :=
  (Matrix.of fun r (p : Fin 2 × Fin g) ↦
    if p.1 = 0 then (L.basis r p.2).re else (L.basis r p.2).im).submatrix id finProdFinEquiv.symm
/-- The $2g \times 2g$ real Gram matrix $P P^{\mathsf{T}}$ of `L` in $\mathbb{C}^g$. -/
noncomputable def CMPeriodLattice.realGramMatrix {g : ℕ} (L : CMPeriodLattice g) : Matrix (Fin (2 *
    g)) (Fin (2 * g)) ℝ := L.realPeriodMatrix * L.realPeriodMatrix.transpose
/-- The $2g \times 2g$ Hermitian Gram matrix of `L.basis` in $\mathbb{C}^g$. -/
noncomputable def CMPeriodLattice.hermitianGramMatrix {g : ℕ} (L : CMPeriodLattice g) : Matrix (Fin
    (2 * g)) (Fin (2 * g)) ℂ :=
  Matrix.of fun r s ↦ ∑ i : Fin g, starRingEnd ℂ (L.basis r i) * L.basis s i
/-- Signed archimedean period determinant $\det_{\mathbb{R}}(P_\Lambda)$ in dimension $g$. -/
noncomputable def CMPeriodLattice.periodDet {g : ℕ} (L : CMPeriodLattice g) : ℝ :=
  L.realPeriodMatrix.det
/-- Euclidean covolume $|\det_{\mathbb{R}}(P_\Lambda)|$ of the rank-$2g$ period lattice. -/
noncomputable def CMPeriodLattice.periodCovolume {g : ℕ} (L : CMPeriodLattice g) : ℝ :=
  |L.periodDet|
/-- Unnormalized Faltings height $-\frac{1}{2}\log(\mathrm{covol}(\Lambda)/(2\pi)^g)$. -/
noncomputable def CMPeriodLattice.faltingsHeight {g : ℕ} (L : CMPeriodLattice g) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (L.periodCovolume / (2 * Real.pi) ^ g)
/-- Index-normalized Faltings height $-\frac{1}{2}\log(\mathrm{covol}(\Lambda)/(N(2\pi)^g))$. -/
noncomputable def CMPeriodLattice.normalizedFaltingsHeight {g : ℕ} (L : CMPeriodLattice g) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (L.periodCovolume / (L.normFactor * (2 * Real.pi) ^ g))
/-- Non-degeneracy predicate asserting $g \ge 1$, positive covolume, and positive norm factor. -/
def CMPeriodLattice.IsFullRank {g : ℕ} (L : CMPeriodLattice g) : Prop :=
  0 < g ∧ 0 < L.periodCovolume ∧ 0 < L.normFactor
/-- Split Néron–Hodge height $-\frac{1}{2}\sum_i\log(|\Omega_i|^2/(2\pi))+\frac{1}{4}\log D$. -/
noncomputable def splitPeriodHeight {g : ℕ} (Ω : Fin g → ℂ) (discAbs : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (∑ i : Fin g, Real.log (Complex.normSq (Ω i) / (2 * Real.pi))) +
    (1 / 4 : ℝ) * Real.log discAbs
private lemma fin_two_eq_zero_or_one (p : Fin 2) : p = 0 ∨ p = 1 := by
  rcases p with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega
/-- Real part of `hermitianGramMatrix` equals `realGramMatrix`. -/
theorem CMPeriodLattice.re_hermitianGramMatrix_eq_realGramMatrix {g : ℕ} (L : CMPeriodLattice g) (r
    s : Fin (2 * g)) : (L.hermitianGramMatrix r s).re = L.realGramMatrix r s := by
  simp only [hermitianGramMatrix, realGramMatrix, realPeriodMatrix, Matrix.of_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
    ↓reduceIte, one_ne_zero, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add]
  rw [Finset.sum_add_distrib]
/-- Determinant of `realGramMatrix` equals the square of `periodCovolume`. -/
theorem CMPeriodLattice.det_realGramMatrix_eq_sq {g : ℕ} (L : CMPeriodLattice g) :
    L.realGramMatrix.det = L.periodCovolume ^ 2 := by
  rw [realGramMatrix, periodCovolume, periodDet, Matrix.det_mul, Matrix.det_transpose, sq_abs]
  ring
/-- Identity equating `normalizedFaltingsHeight` and `splitPeriodHeight` on factorized periods. -/
theorem CMPeriodLattice.normalizedFaltingsHeight_eq_splitPeriodHeight {g : ℕ} (L : CMPeriodLattice
    g) (Ω : Fin g → ℂ) (discAbs : ℝ) (hN : 0 < L.normFactor) (hdisc : 0 < discAbs) (hΩ : ∀ i, Ω i ≠
    0) (hcov : L.periodCovolume = (∏ i : Fin g, Complex.normSq (Ω i)) * L.normFactor / Real.sqrt
    discAbs) : L.normalizedFaltingsHeight = splitPeriodHeight Ω discAbs := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsq : 0 < Real.sqrt discAbs := Real.sqrt_pos.mpr hdisc
  have hquot : L.periodCovolume / (L.normFactor * (2 * Real.pi) ^ g) = (∏ i : Fin g,
    (Complex.normSq (Ω i) / (2 * Real.pi))) / Real.sqrt discAbs := by
    rw [hcov, Finset.prod_div_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hNne := hN.ne'
    have h2pine := pow_ne_zero g h2pi.ne'
    have hsqne := hsq.ne'
    field_simp
  have hnum : 0 < ∏ i : Fin g, (Complex.normSq (Ω i) / (2 * Real.pi)) :=
    Finset.prod_pos fun i _ ↦ div_pos (Complex.normSq_pos.mpr (hΩ i)) h2pi
  rw [normalizedFaltingsHeight, hquot, Real.log_div hnum.ne' hsq.ne',
    Real.log_prod fun i _ ↦ (div_pos (Complex.normSq_pos.mpr (hΩ i)) h2pi).ne',
    Real.log_sqrt hdisc.le, splitPeriodHeight]
  ring
private def rotScaleBlock (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    if a = 0 then (if b = 0 then z.re else z.im) else (if b = 0 then -z.im else z.re)
private lemma det_rotScaleBlock (z : ℂ) : (rotScaleBlock z).det = Complex.normSq z := by
  rw [Matrix.det_fin_two]
  simp only [rotScaleBlock, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
    Complex.normSq_apply]
  ring
/-- Diagonal CM scaling by $\alpha_i$ on coordinate $i$ and $\prod_i|\alpha_i|^2$ on norm. -/
noncomputable def CMPeriodLattice.diagScale {g : ℕ} (α : Fin g → ℂ) (L : CMPeriodLattice g) :
    CMPeriodLattice g where
  basis r i := α i * L.basis r i
  normFactor := (∏ i : Fin g, Complex.normSq (α i)) * L.normFactor
/-- Algebraic torus action of $(\mathbb{C}^\times)^g$ on `CMPeriodLattice g` via `diagScale`. -/
noncomputable scoped instance instSMulCMPeriodLattice (g : ℕ) : SMul (Fin g → ℂˣ) (CMPeriodLattice
    g) where
  smul u L := L.diagScale fun i ↦ (u i : ℂ)
/-- `instSMulCMPeriodLattice` defines a genuine `MulAction` of $(\mathbb{C}^\times)^g$. -/
noncomputable scoped instance instMulActionCMPeriodLattice (g : ℕ) : MulAction (Fin g → ℂˣ)
    (CMPeriodLattice g) where
  one_smul L := by
    cases L
    simp [HSMul.hSMul, SMul.smul, CMPeriodLattice.diagScale]
  mul_smul u v L := by
    cases L
    simp only [HSMul.hSMul, SMul.smul, CMPeriodLattice.diagScale, CMPeriodLattice.mk.injEq,
      Pi.mul_apply, Units.val_mul, map_mul, Finset.prod_mul_distrib]
    exact ⟨funext fun _ ↦ funext fun _ ↦ mul_assoc _ _ _, mul_assoc _ _ _⟩
/-- Signed period determinant scales under `diagScale α` by $\prod_{i=1}^g |\alpha_i|^2$. -/
@[scoped simp]
theorem CMPeriodLattice.periodDet_diagScale {g : ℕ} (α : Fin g → ℂ) (L : CMPeriodLattice g) :
    (L.diagScale α).periodDet = (∏ i : Fin g, Complex.normSq (α i)) * L.periodDet := by
  have hmat : (L.diagScale α).realPeriodMatrix = L.realPeriodMatrix * (Matrix.blockDiagonal fun i ↦
    rotScaleBlock (α i)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    ext r c
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp]
    simp only [realPeriodMatrix, diagScale, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply,
      Matrix.of_apply, Matrix.blockDiagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.isValue]
    rcases fin_two_eq_zero_or_one (finProdFinEquiv.symm c).1 with h0 | h1
    · simp only [h0, ↓reduceIte, one_ne_zero, Complex.mul_re, rotScaleBlock, Matrix.of_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      ring
    · simp only [h1, Fin.isValue, one_ne_zero, ↓reduceIte, Complex.mul_im, rotScaleBlock,
        Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      ring
  simp only [periodDet, hmat, Matrix.det_mul, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal, det_rotScaleBlock]
  ring
/-- Euclidean period covolume scales under `diagScale α` by $\prod_{i=1}^g |\alpha_i|^2$. -/
@[scoped simp]
theorem CMPeriodLattice.periodCovolume_diagScale {g : ℕ} (α : Fin g → ℂ) (L : CMPeriodLattice g) :
    (L.diagScale α).periodCovolume = (∏ i : Fin g, Complex.normSq (α i)) * L.periodCovolume := by
  have hnn : 0 ≤ ∏ i : Fin g, Complex.normSq (α i) :=
    Finset.prod_nonneg fun i _ ↦ Complex.normSq_nonneg (α i)
  simp only [periodCovolume, periodDet_diagScale, abs_mul, abs_of_nonneg hnn]
/-- **Principal CM-Isogeny Invariance**: `normalizedFaltingsHeight` is torus-invariant. -/
theorem CMPeriodLattice.normalizedFaltingsHeight_diagScale {g : ℕ} (α : Fin g → ℂ) (L :
    CMPeriodLattice g) (hα : ∀ i, α i ≠ 0) : (L.diagScale α).normalizedFaltingsHeight =
    L.normalizedFaltingsHeight := by
  have hprod : ∏ i : Fin g, Complex.normSq (α i) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Complex.normSq_pos.mpr (hα i)).ne'
  rw [normalizedFaltingsHeight, normalizedFaltingsHeight, periodCovolume_diagScale]
  simp only [diagScale]
  rw [mul_assoc, mul_div_mul_left _ _ hprod]
/-- $(\mathbb{C}^\times)^g$-orbit invariance of `normalizedFaltingsHeight` under torus action. -/
@[scoped simp]
theorem CMPeriodLattice.normalizedFaltingsHeight_smul {g : ℕ} (u : Fin g → ℂˣ) (L : CMPeriodLattice
    g) : (u • L).normalizedFaltingsHeight = L.normalizedFaltingsHeight :=
  L.normalizedFaltingsHeight_diagScale (fun i ↦ (u i : ℂ)) fun i ↦ Units.ne_zero (u i)
/-- **Fractional Ideal Invariance**: $|\det M| N_1 = N_2 > 0$ preserves $h_F^{\mathrm{norm}}$. -/
theorem CMPeriodLattice.normalizedFaltingsHeight_eq_of_transition {g : ℕ} (L₁ L₂ : CMPeriodLattice
    g) (M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) (hN₂ : 0 < L₂.normFactor) (hM :
    L₂.realPeriodMatrix = M * L₁.realPeriodMatrix) (hdet : |M.det| * L₁.normFactor = L₂.normFactor)
    : L₂.normalizedFaltingsHeight = L₁.normalizedFaltingsHeight := by
  have hcov : L₂.periodCovolume = |M.det| * L₁.periodCovolume := by
    simp only [periodCovolume, periodDet, hM, Matrix.det_mul, abs_mul]
  have hdet_ne : |M.det| ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hdet
    linarith
  simp only [normalizedFaltingsHeight, hcov, ← hdet]
  rw [mul_assoc, mul_div_mul_left _ _ hdet_ne]
/-- Complex-conjugate period lattice representing the dual CM abelian variety $A^\vee$. -/
def CMPeriodLattice.dualLattice {g : ℕ} (L : CMPeriodLattice g) : CMPeriodLattice g where
  basis r i := starRingEnd ℂ (L.basis r i)
  normFactor := L.normFactor
/-- `dualLattice` preserves `normFactor`. -/
@[scoped simp] theorem CMPeriodLattice.normFactor_dualLattice {g : ℕ} (L : CMPeriodLattice g) :
    L.dualLattice.normFactor = L.normFactor := rfl
/-- **Dual Abelian Variety Covolume Invariance**: complex conjugation preserves period covolume. -/
@[scoped simp] theorem CMPeriodLattice.periodCovolume_dualLattice {g : ℕ} (L : CMPeriodLattice g) :
    L.dualLattice.periodCovolume = L.periodCovolume := by
  let signFn : Fin (2 * g) → ℝ := fun c ↦ if (finProdFinEquiv.symm c).1 = 0 then 1 else -1
  have hmat : L.dualLattice.realPeriodMatrix = L.realPeriodMatrix * Matrix.diagonal signFn := by
    ext r c
    rw [Matrix.mul_diagonal]
    simp only [realPeriodMatrix, dualLattice, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
      signFn]
    rcases fin_two_eq_zero_or_one (finProdFinEquiv.symm c).1 with h0 | h1
    · simp only [h0, ↓reduceIte, Complex.conj_re, mul_one]
    · simp only [h1, Fin.isValue, one_ne_zero, ↓reduceIte, Complex.conj_im, mul_neg, mul_one]
  have hprod : ∏ c : Fin (2 * g), signFn c = (-1 : ℝ) ^ g := by
    rw [← finProdFinEquiv.prod_comp]
    simp only [signFn, Equiv.symm_apply_apply, Fintype.prod_prod_type, Fin.prod_univ_two,
      Fin.isValue, ↓reduceIte, one_ne_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      one_pow, one_mul]
  simp only [periodCovolume, periodDet, hmat, Matrix.det_mul, Matrix.det_diagonal, hprod, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, mul_one]
/-- **Dual Abelian Variety Height Invariance**: $h_F(A^\vee) = h_F(A)$. -/
@[scoped simp] theorem CMPeriodLattice.faltingsHeight_dualLattice {g : ℕ} (L : CMPeriodLattice g) :
    L.dualLattice.faltingsHeight = L.faltingsHeight := by
  simp only [faltingsHeight, periodCovolume_dualLattice]
/-- **Normalized Dual Height Invariance**: $h_F^{\mathrm{norm}}(A^\vee)=h_F^{\mathrm{norm}}(A)$. -/
@[scoped simp] theorem CMPeriodLattice.normalizedFaltingsHeight_dualLattice {g : ℕ}
    (L : CMPeriodLattice g) : L.dualLattice.normalizedFaltingsHeight = L.normalizedFaltingsHeight :=
  by simp only [normalizedFaltingsHeight, periodCovolume_dualLattice, normFactor_dualLattice]
/-- Direct-sum product period lattice $L_1 \oplus L_2$ in $\mathbb{C}^{g_1 + g_2}$. -/
def CMPeriodLattice.prodLattice {g₁ g₂ : ℕ} (L₁ : CMPeriodLattice g₁) (L₂ : CMPeriodLattice g₂) :
    CMPeriodLattice (g₁ + g₂) where
  basis r c :=
    match finSumFinEquiv.symm (Fin.cast (Nat.mul_add 2 g₁ g₂) r), finSumFinEquiv.symm c with
    | Sum.inl r₁, Sum.inl c₁ => L₁.basis r₁ c₁
    | Sum.inr r₂, Sum.inr c₂ => L₂.basis r₂ c₂
    | _, _ => 0
  normFactor := L₁.normFactor * L₂.normFactor
private def prodBlockEquiv (g₁ g₂ : ℕ) : (Fin (2 * g₁) ⊕ Fin (2 * g₂)) ≃ (Fin 2 × Fin (g₁ + g₂)) :=
  (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
    ((Equiv.prodSumDistrib (Fin 2) (Fin g₁) (Fin g₂)).symm.trans
      (Equiv.prodCongr (Equiv.refl (Fin 2)) finSumFinEquiv))
/-- Covolume multiplicativity under direct products $L_1 \oplus L_2$. -/
theorem CMPeriodLattice.periodCovolume_prodLattice {g₁ g₂ : ℕ} (L₁ : CMPeriodLattice g₁) (L₂ :
    CMPeriodLattice g₂) : (L₁.prodLattice L₂).periodCovolume = L₁.periodCovolume *
    L₂.periodCovolume := by
  let rowEq : (Fin (2 * g₁) ⊕ Fin (2 * g₂)) ≃ Fin (2 * (g₁ + g₂)) :=
    finSumFinEquiv.trans (finCongr (Nat.mul_add 2 g₁ g₂).symm)
  let colEq := (prodBlockEquiv g₁ g₂).trans finProdFinEquiv
  have hcast : ∀ x, Fin.cast (Nat.mul_add 2 g₁ g₂) (rowEq x) = finSumFinEquiv x :=
    fun _ ↦ Fin.ext rfl
  have hsub : ((L₁.prodLattice L₂).realPeriodMatrix).submatrix rowEq colEq = Matrix.fromBlocks
    L₁.realPeriodMatrix 0 0 L₂.realPeriodMatrix := by
    ext r c
    cases r with
    | inl _ =>
      cases c with
      | inl _ => simp [realPeriodMatrix, prodLattice, colEq, prodBlockEquiv, hcast]
      | inr _ => simp [realPeriodMatrix, prodLattice, colEq, prodBlockEquiv, hcast]
    | inr _ =>
      cases c with
      | inl _ => simp [realPeriodMatrix, prodLattice, colEq, prodBlockEquiv, hcast]
      | inr _ => simp [realPeriodMatrix, prodLattice, colEq, prodBlockEquiv, hcast]
  let σ : Equiv.Perm (Fin (2 * g₁) ⊕ Fin (2 * g₂)) := colEq.trans rowEq.symm
  have hperm : (L₁.prodLattice L₂).realPeriodMatrix.submatrix rowEq colEq = ((L₁.prodLattice
    L₂).realPeriodMatrix.submatrix rowEq rowEq).submatrix id σ := by
    ext i j
    simp [σ]
  have hdet_abs : |((L₁.prodLattice L₂).realPeriodMatrix.submatrix rowEq colEq).det| =
    (L₁.prodLattice L₂).periodCovolume := by
    rw [hperm, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
    simp only [periodCovolume, periodDet, abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simp [hs]
    · simp [hs]
  rw [← hdet_abs, hsub, Matrix.det_fromBlocks_zero₁₂, abs_mul, periodCovolume, periodCovolume,
    periodDet, periodDet]
/-- **Product Additivity of Faltings Height**: $h_F(A_1 \times A_2) = h_F(A_1) + h_F(A_2)$. -/
theorem CMPeriodLattice.faltingsHeight_prodLattice {g₁ g₂ : ℕ} (L₁ : CMPeriodLattice g₁) (L₂ :
    CMPeriodLattice g₂) (hc₁ : 0 < L₁.periodCovolume) (hc₂ : 0 < L₂.periodCovolume) :
    (L₁.prodLattice L₂).faltingsHeight = L₁.faltingsHeight + L₂.faltingsHeight := by
  have h2pi₁ : (0 : ℝ) < (2 * Real.pi) ^ g₁ := by positivity
  have h2pi₂ : (0 : ℝ) < (2 * Real.pi) ^ g₂ := by positivity
  rw [faltingsHeight, faltingsHeight, faltingsHeight, periodCovolume_prodLattice, pow_add,
    ← div_mul_div_comm, Real.log_mul (div_pos hc₁ h2pi₁).ne' (div_pos hc₂ h2pi₂).ne']
  ring
/-- **Product Additivity of Normalized Faltings Height** across dimensions $g_1 + g_2$. -/
theorem CMPeriodLattice.normalizedFaltingsHeight_prodLattice {g₁ g₂ : ℕ} (L₁ : CMPeriodLattice g₁)
    (L₂ : CMPeriodLattice g₂) (h₁ : L₁.IsFullRank) (h₂ : L₂.IsFullRank) : (L₁.prodLattice
    L₂).normalizedFaltingsHeight = L₁.normalizedFaltingsHeight + L₂.normalizedFaltingsHeight := by
  rcases h₁ with ⟨_, hc₁, hn₁⟩
  rcases h₂ with ⟨_, hc₂, hn₂⟩
  have hd₁ : 0 < L₁.normFactor * (2 * Real.pi) ^ g₁ := by positivity
  have hd₂ : 0 < L₂.normFactor * (2 * Real.pi) ^ g₂ := by positivity
  simp only [normalizedFaltingsHeight, periodCovolume_prodLattice]
  have hden : (L₁.prodLattice L₂).normFactor * (2 * Real.pi) ^ (g₁ + g₂) = (L₁.normFactor * (2 *
    Real.pi) ^ g₁) * (L₂.normFactor * (2 * Real.pi) ^ g₂) := by
    simp only [prodLattice, pow_add]
    ring
  rw [hden, ← div_mul_div_comm, Real.log_mul (div_pos hc₁ hd₁).ne' (div_pos hc₂ hd₂).ne']
  ring
private def sumFinEquivFinTwoProd (g : ℕ) : (Fin g ⊕ Fin g) ≃ (Fin 2 × Fin g) where
  toFun x := match x with | Sum.inl i => (0, i) | Sum.inr i => (1, i)
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv x := by cases x with | inl _ => rfl | inr _ => rfl
  right_inv p := by
    rcases p with ⟨a, _⟩
    rcases fin_two_eq_zero_or_one a with rfl | rfl
    · rfl
    · rfl
/-- Siegel period lattice $\mathbb{Z}^g \oplus \tau\mathbb{Z}^g$ in $\mathbb{C}^g$. -/
def siegelLattice {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) : CMPeriodLattice g where
  basis r c :=
    let p := finProdFinEquiv.symm r
    if p.1 = 0 then (if p.2 = c then 1 else 0) else τ p.2 c
  normFactor := 1
/-- `siegelLattice τ` has unit `normFactor`. -/
@[scoped simp] theorem normFactor_siegelLattice {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    (siegelLattice τ).normFactor = 1 := rfl
/-- **Riemann–Siegel Determinant**: $\det_{\mathbb{R}}(\Lambda_\tau) = \det(\mathrm{Im}(\tau))$. -/
@[scoped simp] theorem periodDet_siegelLattice {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    (siegelLattice τ).periodDet = (τ.map Complex.im).det := by
  let e : (Fin g ⊕ Fin g) ≃ Fin (2 * g) := (sumFinEquivFinTwoProd g).trans finProdFinEquiv
  have hsub : ((siegelLattice τ).realPeriodMatrix).submatrix e e = Matrix.fromBlocks (1 : Matrix
    (Fin g) (Fin g) ℝ) 0 (τ.map Complex.re) (τ.map Complex.im) := by
    ext r c
    simp only [CMPeriodLattice.realPeriodMatrix, siegelLattice, e, sumFinEquivFinTwoProd,
      Matrix.submatrix_apply, id_eq, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
      Matrix.of_apply]
    cases r with
    | inl _ =>
      cases c with
      | inl _ => simp only [↓reduceIte, Matrix.fromBlocks_apply₁₁, Matrix.one_apply,
          apply_ite Complex.re, Complex.one_re, Complex.zero_re]
      | inr _ => simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, apply_ite Complex.im, Complex.one_im, Complex.zero_im, ite_self]
    | inr _ =>
      cases c with
      | inl _ => simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.fromBlocks_apply₂₁,
          Matrix.map_apply]
      | inr _ => simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.fromBlocks_apply₂₂,
          Matrix.map_apply]
  rw [CMPeriodLattice.periodDet, ← Matrix.det_submatrix_equiv_self e, hsub,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
/-- Covolume of `siegelLattice τ` equals $|\det(\mathrm{Im}(\tau))|$. -/
theorem periodCovolume_siegelLattice {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) : (siegelLattice
    τ).periodCovolume = |(τ.map Complex.im).det| := by
  rw [CMPeriodLattice.periodCovolume, periodDet_siegelLattice]
/-- Archimedean Faltings height of a Siegel period matrix $\tau \in \mathbb{H}_g$. -/
theorem faltingsHeight_siegelLattice {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) : (siegelLattice
    τ).faltingsHeight = -(1 / 2 : ℝ) * Real.log (|(τ.map Complex.im).det| / (2 * Real.pi) ^ g) :=
    by
  rw [CMPeriodLattice.faltingsHeight, periodCovolume_siegelLattice]

/-! ### 2. Euler Reflection, Kummer–Gauss Distribution, and Abelian Colmez Formula at s = 0 -/

/-- **Euler Reflection Sum**: $\log\Gamma(a/f)+\log\Gamma((f-a)/f)=\log(\pi/\sin(\pi a/f))$. -/
theorem log_Gamma_rat_symm_add {f a : ℕ} (ha1 : 1 ≤ a) (haf : a < f) : Real.log (Real.Gamma ((a :
    ℝ) / f)) + Real.log (Real.Gamma (((f - a : ℕ) : ℝ) / f)) = Real.log (Real.pi / Real.sin
    (Real.pi * ((a : ℝ) / f))) := by
  have hf : (0 : ℝ) < f := Nat.cast_pos.mpr (by omega)
  have hpos1 : 0 < (a : ℝ) / f := div_pos (by positivity) hf
  have hsub : ((f - a : ℕ) : ℝ) / f = 1 - (a : ℝ) / f := by
    rw [Nat.cast_sub haf.le, sub_div, div_self hf.ne']
  have hpos2 : 0 < 1 - (a : ℝ) / f := hsub ▸ div_pos (Nat.cast_pos.mpr (by omega)) hf
  rw [hsub, ← Real.log_mul (Real.Gamma_pos_of_pos hpos1).ne' (Real.Gamma_pos_of_pos hpos2).ne',
    Real.Gamma_mul_Gamma_one_sub]
/-- **Euler Reflection for Rational Log-Gamma Differences** for $1 \le a < f$. -/
theorem log_Gamma_rat_symm_sub {f a : ℕ} (ha1 : 1 ≤ a) (haf : a < f) : Real.log (Real.Gamma ((a :
    ℝ) / f)) - Real.log (Real.Gamma (((f - a : ℕ) : ℝ) / f)) = 2 * Real.log (Real.Gamma ((a : ℝ) /
    f)) - Real.log (Real.pi / Real.sin (Real.pi * ((a : ℝ) / f))) := by
  linarith [log_Gamma_rat_symm_add ha1 haf]
/-- Finite Lerch–Hurwitz–Gamma character sum $\sum_{a=1}^{f-1} \chi(a) \log\Gamma(a/f)$. -/
noncomputable def lerchGammaSum (f : ℕ) (χ : ZMod f → ℂ) : ℂ :=
  ∑ a ∈ Finset.Ico 1 f, χ a * (Real.log (Real.Gamma ((a : ℝ) / f)) : ℂ)
/-- Antisymmetrized Lerch–Gamma sum $\frac{1}{2}\sum_{a=1}^{f-1}\chi(a)\Delta\log\Gamma(a/f)$. -/
noncomputable def antisymmGammaSum (f : ℕ) (χ : ZMod f → ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ a ∈ Finset.Ico 1 f,
    χ a * ((Real.log (Real.Gamma ((a : ℝ) / f)) -
      Real.log (Real.Gamma (((f - a : ℕ) : ℝ) / f)) : ℝ) : ℂ)
/-- Generalized first Bernoulli / $L(0, \chi)$ value $-\frac{1}{f}\sum_{a=1}^{f-1} a \chi(a)$. -/
noncomputable def lerchL0 (f : ℕ) (χ : ZMod f → ℂ) : ℂ :=
  -(1 / (f : ℂ)) * ∑ a ∈ Finset.Ico 1 f, (a : ℂ) * χ a
/-- Finite Lerch derivative $L'_0(f,\chi)=\sum_{a=1}^{f-1}\chi(a)\log\Gamma(a/f)-L_0\log f$. -/
noncomputable def lerchLPrime0 (f : ℕ) (χ : ZMod f → ℂ) : ℂ :=
  lerchGammaSum f χ - lerchL0 f χ * (Real.log f : ℂ)
/-- Logarithmic $L$-derivative at $s = 0$: $\mathrm{lerchGammaSum}(f,\chi)/L_0(f,\chi)-\log f$. -/
noncomputable def lerchLogDeriv0 (f : ℕ) (χ : ZMod f → ℂ) : ℂ :=
  lerchGammaSum f χ / lerchL0 f χ - (Real.log f : ℂ)
/-- When $L_0(f, \chi) \ne 0$, `lerchLogDeriv0` equals `lerchLPrime0 f χ / lerchL0 f χ`. -/
theorem lerchLogDeriv0_eq_div {f : ℕ} {χ : ZMod f → ℂ} (hL0 : lerchL0 f χ ≠ 0) : lerchLogDeriv0 f χ
    = lerchLPrime0 f χ / lerchL0 f χ := by
  rw [lerchLogDeriv0, lerchLPrime0, sub_div, mul_div_cancel_left₀ _ hL0]
private lemma sum_Ico_reflect {M : Type*} [AddCommMonoid M] (f : ℕ) (F : ℕ → M) : ∑ a ∈ Finset.Ico
    1 f, F (f - a) = ∑ a ∈ Finset.Ico 1 f, F a := by
  refine Finset.sum_nbij (fun a ↦ f - a) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a ha
    rcases Finset.mem_Ico.mp ha with ⟨_, _⟩
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_coe, Finset.mem_Ico] at ha₁ ha₂
    dsimp only at heq
    omega
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_Ico] at hb
    rcases hb with ⟨hb1, hbf⟩
    refine ⟨f - b, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_Ico]
      omega
    · dsimp only
      omega
private lemma sum_Ico_zmod_reflect (f : ℕ) (χ : ZMod f → ℂ) (g : ℕ → ℂ) : ∑ a ∈ Finset.Ico 1 f, χ a
    * g (f - a) = ∑ a ∈ Finset.Ico 1 f, χ (-a) * g a := by
  conv_lhs => rw [← sum_Ico_reflect f (fun a ↦ χ a * g (f - a))]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haf : a < f := (Finset.mem_Ico.mp ha).2
  rw [show f - (f - a) = a by omega, Nat.cast_sub haf.le, ZMod.natCast_self, zero_sub]
private lemma antisymmGammaSum_eq_sub (f : ℕ) (χ : ZMod f → ℂ) : antisymmGammaSum f χ = (1 / 2 : ℂ)
    * (lerchGammaSum f χ - ∑ a ∈ Finset.Ico 1 f, χ (-a) * (Real.log (Real.Gamma ((a : ℝ) / f)) :
    ℂ)) := by
  unfold antisymmGammaSum lerchGammaSum
  congr 1
  rw [← sum_Ico_zmod_reflect f χ (fun a ↦ (Real.log (Real.Gamma ((a : ℝ) / f)) : ℂ)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  push_cast
  ring
/-- **Even-Character Vanishing of Antisymmetrized Gamma Sum**: $\chi(-x)=\chi(x)$ implies zero. -/
theorem antisymmGammaSum_eq_zero_of_even {f : ℕ} {χ : ZMod f → ℂ} (heven : ∀ x : ZMod f, χ (-x) = χ
    x) : antisymmGammaSum f χ = 0 := by
  rw [antisymmGammaSum_eq_sub, lerchGammaSum]
  simp_rw [heven]
  ring
/-- Specialization of `antisymmGammaSum_eq_zero_of_even` to an even `DirichletCharacter`. -/
theorem antisymmGammaSum_dirichlet_even {f : ℕ} {χ : DirichletCharacter ℂ f} (hχ : χ.Even) :
    antisymmGammaSum f χ = 0 :=
  antisymmGammaSum_eq_zero_of_even fun x ↦ by rw [show -x = -1 * x by ring, map_mul, hχ, one_mul]
/-- Any odd mod-$f$ function $\chi(-x) = -\chi(x)$ has zero sum on `Ico 1 f`. -/
theorem sum_Ico_eq_zero_of_odd {f : ℕ} {χ : ZMod f → ℂ} (hodd : ∀ x : ZMod f, χ (-x) = -χ x) : ∑ a
    ∈ Finset.Ico 1 f, χ a = 0 := by
  have hrev := sum_Ico_zmod_reflect f χ (fun _ ↦ 1)
  simp only [mul_one, hodd, Finset.sum_neg_distrib] at hrev
  linear_combination (1 / 2 : ℂ) * hrev
/-- **Odd-Character Antisymmetrization Identity**: `lerchGammaSum f χ = antisymmGammaSum f χ`. -/
theorem lerchGammaSum_eq_antisymmGammaSum_of_odd {f : ℕ} {χ : ZMod f → ℂ} (hodd : ∀ x : ZMod f, χ
    (-x) = -χ x) : lerchGammaSum f χ = antisymmGammaSum f χ := by
  rw [antisymmGammaSum_eq_sub, lerchGammaSum]
  simp_rw [hodd, neg_mul, Finset.sum_neg_distrib]
  ring
/-- Specialization of `lerchGammaSum_eq_antisymmGammaSum_of_odd` to an odd `DirichletCharacter`. -/
theorem lerchGammaSum_dirichlet_odd {f : ℕ} {χ : DirichletCharacter ℂ f} (hχ : χ.Odd) :
    lerchGammaSum f χ = antisymmGammaSum f χ :=
  lerchGammaSum_eq_antisymmGammaSum_of_odd fun x ↦ by
    rw [show -x = -1 * x by ring, map_mul, hχ, neg_one_mul]
/-- Complex conjugation commutes with `lerchLogDeriv0`. -/
theorem lerchLogDeriv0_conj (f : ℕ) (χ : ZMod f → ℂ) : lerchLogDeriv0 f (fun x ↦ starRingEnd ℂ (χ
    x)) = starRingEnd ℂ (lerchLogDeriv0 f χ) := by
  simp only [lerchLogDeriv0, lerchGammaSum, lerchL0, map_sub, map_div₀, map_mul, map_neg, map_one,
    map_natCast, map_sum, Complex.conj_ofReal]
private lemma convexOn_finset_sum {ι : Type*} (s : Finset ι) {t : Set ℝ} (ht : Convex ℝ t) {F : ι →
    ℝ → ℝ} (hF : ∀ i ∈ s, ConvexOn ℝ t (F i)) : ConvexOn ℝ t (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) ht
  | insert a s ha ih =>
    refine ((hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ ?_
    simp [Finset.sum_insert ha]
private noncomputable def kummerGammaAux (k : ℕ) (s : ℝ) : ℝ :=
  ((∏ j : Fin k, Real.Gamma ((s + (j : ℝ)) / k)) * (k : ℝ) ^ (s - 1)) /
    (∏ j : Fin k, Real.Gamma ((1 + (j : ℝ)) / k))
private lemma kummerGammaAux_eq_Gamma {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) : kummerGammaAux k
    s = Real.Gamma s := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hden : 0 < ∏ j : Fin k, Real.Gamma ((1 + (j : ℝ)) / k) :=
    Finset.prod_pos fun _ _ ↦ Real.Gamma_pos_of_pos (div_pos (by positivity) hkR)
  have hf_pos : ∀ {y : ℝ}, 0 < y → 0 < kummerGammaAux k y := by
    intro y hy
    unfold kummerGammaAux
    exact div_pos (mul_pos (Finset.prod_pos fun _ _ ↦
      Real.Gamma_pos_of_pos (div_pos (by positivity) hkR)) (Real.rpow_pos_of_pos hkR _)) hden
  have hf_one : kummerGammaAux k 1 = 1 := by
    unfold kummerGammaAux
    rw [sub_self, Real.rpow_zero, mul_one, div_self hden.ne']
  have hf_feq : ∀ {y : ℝ}, 0 < y → kummerGammaAux k (y + 1) = y * kummerGammaAux k y := by
    intro y hy
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    unfold kummerGammaAux
    have hmR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hshift : (∏ j : Fin (m + 1), Real.Gamma ((y + 1 + (j : ℝ)) / ((m + 1 : ℕ) : ℝ))) = (y /
      ((m + 1 : ℕ) : ℝ)) * ∏ j : Fin (m + 1), Real.Gamma ((y + (j : ℝ)) / ((m + 1 : ℕ) : ℝ)) := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
      have hlast : (y + 1 + ((Fin.last m : Fin (m + 1)) : ℝ)) / ((m + 1 : ℕ) : ℝ) = y / ((m + 1 :
        ℕ) : ℝ) + 1 := by
        simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
        have hne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
        ring
      have hmid : ∏ i : Fin m, Real.Gamma ((y + 1 + (i.castSucc : ℝ)) / ((m + 1 : ℕ) : ℝ)) =
          ∏ i : Fin m, Real.Gamma ((y + (i.succ : ℝ)) / ((m + 1 : ℕ) : ℝ)) :=
        Finset.prod_congr rfl fun i _ ↦ by
          simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
          ring_nf
      rw [hlast, Real.Gamma_add_one (div_ne_zero hy.ne' hmR.ne'), hmid]
      simp only [Fin.val_zero, Nat.cast_zero, add_zero]
      ring
    rw [hshift, show y + 1 - 1 = 1 + (y - 1) by ring, Real.rpow_add hmR, Real.rpow_one]
    have hmne := hmR.ne'
    have hdne := hden.ne'
    field_simp [hmne, hdne]
  let C : ℝ := Real.log k + Real.log (∏ j : Fin k, Real.Gamma ((1 + (j : ℝ)) / k))
  have hlog_eq : Set.EqOn (Real.log ∘ kummerGammaAux k) (fun y ↦ (∑ j : Fin k, Real.log (Real.Gamma
    ((y + (j : ℝ)) / k))) + (y * Real.log k - C)) (Set.Ioi 0) := fun y hy ↦ by
    simp only [Set.mem_Ioi] at hy
    have hprod : 0 < ∏ j : Fin k, Real.Gamma ((y + (j : ℝ)) / k) :=
      Finset.prod_pos fun _ _ ↦ Real.Gamma_pos_of_pos (div_pos (by positivity) hkR)
    have hrpow : 0 < (k : ℝ) ^ (y - 1) := Real.rpow_pos_of_pos hkR _
    simp only [Function.comp_apply, kummerGammaAux, C]
    rw [Real.log_div (mul_pos hprod hrpow).ne' hden.ne', Real.log_mul hprod.ne' hrpow.ne',
      Real.log_prod fun _ _ ↦ (Real.Gamma_pos_of_pos (div_pos (by positivity) hkR)).ne',
      Real.log_rpow hkR]
    ring
  have hf_conv : ConvexOn ℝ (Set.Ioi 0) (Real.log ∘ kummerGammaAux k) := by
    refine (ConvexOn.add ?_ ?_).congr hlog_eq.symm
    · refine convexOn_finset_sum Finset.univ (convex_Ioi 0) fun j _ ↦ ⟨convex_Ioi 0, ?_⟩
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_Ioi] at hx hy
      have hcomb : (a • x + b • y + (j : ℝ)) / k = a • ((x + (j : ℝ)) / k) + b • ((y + (j : ℝ)) /
        k) := by
        simp only [smul_eq_mul]
        linear_combination -((j : ℝ) / k) * hab
      simpa only [Function.comp_apply, hcomb] using Real.convexOn_log_Gamma.2
        (div_pos (by positivity) hkR) (div_pos (by positivity) hkR) ha hb hab
    · refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab ↦ ?_⟩
      simp only [smul_eq_mul]
      linarith [show (a * x + b * y) * Real.log k - C =
        a * (x * Real.log k - C) + b * (y * Real.log k - C) by linear_combination C * hab]
  exact Real.eq_Gamma_of_log_convex hf_conv hf_feq hf_pos hf_one hs
/-- **Gauss–Kummer Log-Gamma Distribution Identity** for $k \ge 1$ and $s > 0$. -/
theorem kummer_log_Gamma_distribution {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) : ∑ j : Fin k,
    Real.log (Real.Gamma ((s + (j : ℝ)) / k)) = Real.log (Real.Gamma s) + (1 - s) * Real.log k + ∑
    j : Fin k, Real.log (Real.Gamma ((1 + (j : ℝ)) / k)) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hprod_s : 0 < ∏ j : Fin k, Real.Gamma ((s + (j : ℝ)) / k) :=
    Finset.prod_pos fun _ _ ↦ Real.Gamma_pos_of_pos (div_pos (by positivity) hkR)
  have hprod_1 : 0 < ∏ j : Fin k, Real.Gamma ((1 + (j : ℝ)) / k) :=
    Finset.prod_pos fun _ _ ↦ Real.Gamma_pos_of_pos (div_pos (by positivity) hkR)
  have hrpow : 0 < (k : ℝ) ^ (s - 1) := Real.rpow_pos_of_pos hkR _
  have heq := congrArg Real.log (kummerGammaAux_eq_Gamma hk hs)
  unfold kummerGammaAux at heq
  rw [Real.log_div (mul_pos hprod_s hrpow).ne' hprod_1.ne', Real.log_mul hprod_s.ne' hrpow.ne',
    Real.log_prod fun _ _ ↦ (Real.Gamma_pos_of_pos (div_pos (by positivity) hkR)).ne',
    Real.log_prod fun _ _ ↦ (Real.Gamma_pos_of_pos (div_pos (by positivity) hkR)).ne',
    Real.log_rpow hkR] at heq
  linarith
private lemma sum_Ico_mul_of_dvd_zero {M : Type*} [AddCommMonoid M] {k f : ℕ} (hk : 0 < k) (hf : 1
    ≤ f) (g : ℕ → M) (hmult : ∀ q : ℕ, g (q * f) = 0) : ∑ b ∈ Finset.Ico 1 (k * f), g b = ∑ a ∈
    Finset.Ico 1 f, ∑ j : Fin k, g (a + (j : ℕ) * f) := by
  have hrange : ∀ n : ℕ, ∑ b ∈ Finset.range (n * f), g b = ∑ a ∈ Finset.range f, ∑ j ∈ Finset.range
    n, g (a + j * f) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_range_succ, add_comm (m * f) a]
  have hIco0 : Finset.Ico 0 1 = ({0} : Finset ℕ) := rfl
  have hlhs : ∑ b ∈ Finset.range (k * f), g b = ∑ b ∈ Finset.Ico 1 (k * f), g b := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive g (Nat.zero_le 1) (Nat.mul_pos hk (by omega)), hIco0,
      Finset.sum_singleton, show g 0 = 0 by simpa using hmult 0, zero_add]
  have hrhs : ∑ a ∈ Finset.range f, ∑ j ∈ Finset.range k, g (a + j * f) = ∑ a ∈ Finset.Ico 1 f, ∑ j
    : Fin k, g (a + (j : ℕ) * f) := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive (fun a ↦ ∑ j ∈ Finset.range k, g (a + j * f)) (Nat.zero_le 1) hf,
      hIco0, Finset.sum_singleton]
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [zero_add, hmult], zero_add]
    exact Finset.sum_congr rfl fun a _ ↦ (Fin.sum_univ_eq_sum_range (fun j ↦ g (a + j * f)) k).symm
  rw [← hlhs, hrange k, hrhs]
private lemma lerchL0_inflate_periodic {k f : ℕ} (hk : 0 < k) (hf : 2 ≤ f) {χ : ZMod f → ℂ} (h0 : χ
    0 = 0) (hsum : ∑ a ∈ Finset.Ico 1 f, χ a = 0) : lerchL0 (k * f) (fun x ↦ χ (ZMod.castHom
    (dvd_mul_left f k) (ZMod f) x)) = lerchL0 f χ := by
  unfold lerchL0
  rw [sum_Ico_mul_of_dvd_zero hk (by omega) (fun b : ℕ ↦ (b : ℂ) * χ (ZMod.castHom (dvd_mul_left f
    k) (ZMod f) b)) (fun _ ↦ by simp [h0])]
  have hinner : ∀ a ∈ Finset.Ico 1 f, ∑ j : Fin k, ((a + (j : ℕ) * f : ℕ) : ℂ) * χ (ZMod.castHom
    (dvd_mul_left f k) (ZMod f) (a + (j : ℕ) * f : ℕ)) = (k : ℂ) * ((a : ℂ) * χ a) + (f : ℂ) * (∑ j
    : Fin k, (j : ℂ)) * χ a := fun a _ ↦ by
    trans ∑ j : Fin k, ((a : ℂ) * χ a + (f : ℂ) * (j : ℂ) * χ a)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show ZMod.castHom (dvd_mul_left f k) (ZMod f) (a + (j : ℕ) * f : ℕ) = a by simp]
      push_cast
      ring
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsum, mul_zero, add_zero]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hfC : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hkC, hfC]
private lemma lerchLPrime0_inflate_periodic {k f : ℕ} (hk : 0 < k) (hf : 2 ≤ f) {χ : ZMod f → ℂ}
    (h0 : χ 0 = 0) (hsum : ∑ a ∈ Finset.Ico 1 f, χ a = 0) : lerchLPrime0 (k * f) (fun x ↦ χ
    (ZMod.castHom (dvd_mul_left f k) (ZMod f) x)) = lerchLPrime0 f χ := by
  unfold lerchLPrime0
  rw [lerchL0_inflate_periodic hk hf h0 hsum]
  unfold lerchGammaSum
  rw [sum_Ico_mul_of_dvd_zero hk (by omega) (fun b : ℕ ↦ χ (ZMod.castHom (dvd_mul_left f k) (ZMod
    f) b) * (Real.log (Real.Gamma ((b : ℝ) / (k * f : ℕ))) : ℂ)) (fun _ ↦ by simp [h0])]
  have hfR : (0 : ℝ) < f := by positivity
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let Ck : ℝ := ∑ j : Fin k, Real.log (Real.Gamma ((1 + (j : ℝ)) / k))
  have hinner : ∀ a ∈ Finset.Ico 1 f, ∑ j : Fin k, χ (ZMod.castHom (dvd_mul_left f k) (ZMod f) (a +
    (j : ℕ) * f : ℕ)) * (Real.log (Real.Gamma (((a + (j : ℕ) * f : ℕ) : ℝ) / (k * f : ℕ))) : ℂ) =
    (χ a * (Real.log (Real.Gamma ((a : ℝ) / f)) : ℂ) - ((a : ℂ) / (f : ℂ) * χ a) * (Real.log k :
    ℂ)) + χ a * ((Real.log k + Ck : ℝ) : ℂ) := fun a ha ↦ by
    rcases Finset.mem_Ico.mp ha with ⟨ha1, _⟩
    have ha_pos : 0 < (a : ℝ) / f := div_pos (by positivity) hfR
    have hsum_j : ∑ j : Fin k, χ (ZMod.castHom (dvd_mul_left f k) (ZMod f) (a + (j : ℕ) * f : ℕ)) *
      (Real.log (Real.Gamma (((a + (j : ℕ) * f : ℕ) : ℝ) / (k * f : ℕ))) : ℂ) = χ a * ((∑ j : Fin
      k, Real.log (Real.Gamma (((a : ℝ) / f + (j : ℝ)) / k)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : ((a + (j : ℕ) * f : ℕ) : ℝ) / (k * f : ℕ) = ((a : ℝ) / f + (j : ℝ)) / k := by
        push_cast
        field_simp [hfR.ne', hkR.ne']
      rw [show ZMod.castHom (dvd_mul_left f k) (ZMod f) (a + (j : ℕ) * f : ℕ) = a by simp, harg]
    rw [hsum_j, kummer_log_Gamma_distribution hk ha_pos]
    push_cast [Ck]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, hsum, zero_mul, add_zero]
  have hL0_term : (∑ x ∈ Finset.Ico 1 f, (x : ℂ) / (f : ℂ) * χ x) * (Real.log k : ℂ) = -lerchL0 f χ
    * (Real.log k : ℂ) := by
    unfold lerchL0
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hL0_term, Nat.cast_mul, Real.log_mul hkR.ne' hfR.ne']
  push_cast
  ring
private lemma changeLevel_eq_comp_castHom_of_prime_dvd {k f : ℕ} (hprimes : ∀ p : ℕ, p.Prime → p ∣
    k → p ∣ f) (χ : DirichletCharacter ℂ f) (b : ℕ) : (DirichletCharacter.changeLevel (dvd_mul_left
    f k) χ) (b : ZMod (k * f)) = χ (b : ZMod f) := by
  have hcop_iff : IsCoprime (b : ℤ) (k * f : ℕ) ↔ IsCoprime (b : ℤ) (f : ℕ) := by
    rw [Nat.isCoprime_iff_coprime, Nat.isCoprime_iff_coprime, Nat.coprime_mul_iff_right]
    exact ⟨fun h ↦ h.2, fun hbf ↦ ⟨Nat.coprime_of_dvd fun p hp hpb hpk ↦
      hp.not_dvd_one (hbf.gcd_eq_one ▸ Nat.dvd_gcd hpb (hprimes p hp hpk)), hbf⟩⟩
  by_cases hcop : IsCoprime (b : ℤ) (f : ℕ)
  · simpa using
      DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (dvd_mul_left f k) (hcop_iff.mpr hcop)
  · have hz1 : (DirichletCharacter.changeLevel (dvd_mul_left f k) χ) ((b : ℤ) : ZMod (k * f)) = 0 :=
      (DirichletCharacter.apply_eq_zero_iff _ _).mpr (fun h ↦ hcop (hcop_iff.mp h))
    have hz2 : χ ((b : ℤ) : ZMod f) = 0 := (DirichletCharacter.apply_eq_zero_iff _ _).mpr hcop
    simpa using hz1.trans hz2.symm
/-- **Conductor Inflation Invariance**: same-prime-support inflation preserves `lerchLogDeriv0`. -/
theorem lerchLogDeriv0_inflate_same_primes {k f : ℕ} (hk : 0 < k) (hf : 2 ≤ f) (hprimes : ∀ p : ℕ,
    p.Prime → p ∣ k → p ∣ f) {χ : DirichletCharacter ℂ f} (hodd : χ.Odd) (hL0 : lerchL0 f χ ≠ 0) :
    lerchLogDeriv0 (k * f) (DirichletCharacter.changeLevel (dvd_mul_left f k) χ) = lerchLogDeriv0 f
    χ := by
  let χ' : ZMod (k * f) → ℂ := fun x ↦ χ (ZMod.castHom (dvd_mul_left f k) (ZMod f) x)
  have heq_on : ∀ b : ℕ, (DirichletCharacter.changeLevel (dvd_mul_left f k) χ) (b : ZMod (k * f)) =
    χ' (b : ZMod (k * f)) := fun b ↦ by
    rw [changeLevel_eq_comp_castHom_of_prime_dvd hprimes χ b]
    simp [χ']
  have h0 : (χ : ZMod f → ℂ) 0 = 0 := χ.map_zero' (by omega)
  have hsum : ∑ a ∈ Finset.Ico 1 f, (χ : ZMod f → ℂ) a = 0 :=
    sum_Ico_eq_zero_of_odd fun x ↦ by rw [show -x = -1 * x by ring, map_mul, hodd, neg_one_mul]
  have hL0_eq : lerchL0 (k * f) (DirichletCharacter.changeLevel (dvd_mul_left f k) χ) = lerchL0 f χ
    := by
    refine Eq.trans ?_ (lerchL0_inflate_periodic hk hf h0 hsum)
    unfold lerchL0
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ by rw [heq_on b]
  have hLP_eq : lerchLPrime0 (k * f) (DirichletCharacter.changeLevel (dvd_mul_left f k) χ) =
    lerchLPrime0 f χ := by
    refine Eq.trans ?_ (lerchLPrime0_inflate_periodic hk hf h0 hsum)
    unfold lerchLPrime0 lerchGammaSum lerchL0
    congr 1
    · exact Finset.sum_congr rfl fun b _ ↦ by rw [heq_on b]
    · congr 2
      exact Finset.sum_congr rfl fun b _ ↦ by rw [heq_on b]
  rw [lerchLogDeriv0_eq_div (hL0_eq ▸ hL0), lerchLogDeriv0_eq_div hL0, hLP_eq, hL0_eq]

/-! #### 2.3 Finite-Abelian CM Groups, Parseval Genus Identity, and Chowla–Selberg–Colmez Formula -/

/-- Non-trivial order-$2$ element $c \in G$ ($c + c = 0, c \ne 0$) for complex conjugation. -/
def IsCMInvolution {G : Type*} [AddCommGroup G] (c : G) : Prop := c + c = 0 ∧ c ≠ 0
/-- A CM type $\Phi \subset G$ chooses one element from each conjugation pair $\{x, x + c\}$. -/
def IsCMType {G : Type*} [AddCommGroup G] (c : G) (Φ : Finset G) : Prop :=
  ∀ x : G, x + c ∈ Φ ↔ x ∉ Φ
private lemma cmType_partition {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {c : G} {Φ
    : Finset G} (hc : IsCMInvolution c) (hΦ : IsCMType c Φ) : let shiftEmb : G ↪ G := ⟨fun x ↦ x +
    c, fun _ _ h ↦ add_right_cancel h⟩
    Disjoint Φ (Φ.map shiftEmb) ∧ Φ ∪ Φ.map shiftEmb = Finset.univ := by
  intro shiftEmb
  refine ⟨Finset.disjoint_left.mpr fun x hx hmap ↦ ?_, ?_⟩
  · rcases Finset.mem_map.mp hmap with ⟨y, hy, rfl⟩
    exact (hΦ y).mp hx hy
  · ext x
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, iff_true]
    by_cases hx : x ∈ Φ
    · exact Or.inl hx
    · refine Or.inr ⟨x + c, (hΦ x).mpr hx, ?_⟩
      change x + c + c = x
      rw [add_assoc, hc.1, add_zero]
/-- Every CM type $\Phi \subset G$ satisfies $|G| = 2 |\Phi|$. -/
theorem card_eq_two_mul_card_of_isCMType {G : Type*} [AddCommGroup G] [Fintype G] {c : G} {Φ :
    Finset G} (hc : IsCMInvolution c) (hΦ : IsCMType c Φ) : Fintype.card G = 2 * Φ.card := by
  classical
  rcases cmType_partition hc hΦ with ⟨hdisj, hunion⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ, ← two_mul] at hcard
  exact hcard.symm
/-- Every CM type on a finite abelian CM group has strictly positive genus $g = |\Phi| \ge 1$. -/
theorem card_pos_of_isCMType {G : Type*} [AddCommGroup G] [Finite G] {c : G} {Φ : Finset G} (hc :
    IsCMInvolution c) (hΦ : IsCMType c Φ) : 0 < Φ.card := by
  cases nonempty_fintype G
  have hcard := card_eq_two_mul_card_of_isCMType hc hΦ
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  omega
/-- Finite set of odd characters $\psi \in \widehat{G}$ satisfying $\psi(c) = -1$. -/
noncomputable def oddCMChars {G : Type*} [AddCommGroup G] [Finite G] (c : G) : Finset (AddChar G ℂ)
    := Finset.univ.filter fun ψ ↦ ψ c = -1
/-- Finite set of even characters $\psi \in \widehat{G}$ satisfying $\psi(c) = 1$. -/
noncomputable def evenCMChars {G : Type*} [AddCommGroup G] [Finite G] (c : G) : Finset (AddChar G
    ℂ) := Finset.univ.filter fun ψ ↦ ψ c = 1
/-- Every character $\psi \in \widehat{G}$ takes value $+1$ or $-1$ at a CM involution $c$. -/
theorem addChar_apply_involution_eq_one_or_neg_one {G : Type*} [AddCommGroup G] {c : G} (hc :
    IsCMInvolution c) (ψ : AddChar G ℂ) : ψ c = 1 ∨ ψ c = -1 :=
  mul_self_eq_one_iff.mp (by rw [← AddChar.map_add_eq_mul, hc.1, AddChar.map_zero_eq_one])
private lemma oddCMChars_disjoint_evenCMChars {G : Type*} [AddCommGroup G] [Finite G] (c : G) :
    Disjoint (oddCMChars c) (evenCMChars c) := by
  rw [Finset.disjoint_left]
  intro ψ hodd heven
  have h1 : (-1 : ℂ) = 1 := (Finset.mem_filter.mp hodd).2.symm.trans (Finset.mem_filter.mp heven).2
  norm_num at h1
private lemma oddCMChars_union_evenCMChars {G : Type*} [AddCommGroup G] [Finite G] {c : G} (hc :
    IsCMInvolution c) : oddCMChars c ∪ evenCMChars c = Finset.univ := by
  ext ψ
  simp only [Finset.mem_union, oddCMChars, evenCMChars, Finset.mem_filter, Finset.mem_univ,
    true_and, iff_true]
  exact (addChar_apply_involution_eq_one_or_neg_one hc ψ).symm
/-- An abelian CM group $(G, c)$ of order $2g$ admits exact genus count $g$ of odd characters. -/
theorem card_oddCMChars_eq_card_cmType {G : Type*} [AddCommGroup G] [Finite G] {c : G} {Φ : Finset
    G} (hc : IsCMInvolution c) (hΦ : IsCMType c Φ) : (oddCMChars c).card = Φ.card := by
  cases nonempty_fintype G
  obtain ⟨ψ₀, hψ₀_ne⟩ := AddChar.exists_apply_ne_zero.mpr hc.2
  have hψ₀ : ψ₀ c = -1 := (addChar_apply_involution_eq_one_or_neg_one hc ψ₀).resolve_left hψ₀_ne
  have hbij : (oddCMChars c).card = (evenCMChars c).card := by
    refine Finset.card_bij (fun ψ _ ↦ ψ + ψ₀) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
    · intro ψ hψ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [AddChar.add_apply, (Finset.mem_filter.mp hψ).2, hψ₀]
      ring
    · intro η hη
      refine ⟨η - ψ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel η ψ₀⟩
      have hsub : (η - ψ₀) c * ψ₀ c = η c := by rw [← AddChar.add_apply, sub_add_cancel]
      rw [hψ₀, (Finset.mem_filter.mp hη).2] at hsub
      linear_combination -hsub
  have hunion := congrArg Finset.card (oddCMChars_union_evenCMChars hc)
  rw [Finset.card_union_of_disjoint (oddCMChars_disjoint_evenCMChars c), Finset.card_univ,
    AddChar.card_eq, card_eq_two_mul_card_of_isCMType hc hΦ, ← hbij] at hunion
  omega
/-- Colmez spectral CM weight $c_{\Phi,\psi} = |\sum_{\sigma \in \Phi}\psi(\sigma)|^2 / |\Phi|$. -/
noncomputable def cmWeight {G : Type*} [AddCommGroup G] (Φ : Finset G) (ψ : AddChar G ℂ) : ℝ :=
  Complex.normSq (∑ σ ∈ Φ, ψ σ) / (Φ.card : ℝ)
/-- Non-negativity of `cmWeight Φ ψ`. -/
theorem cmWeight_nonneg {G : Type*} [AddCommGroup G] (Φ : Finset G) (ψ : AddChar G ℂ) : 0 ≤
    cmWeight Φ ψ := div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)
/-- Conjugation symmetry $c_{\Phi, -\psi} = c_{\Phi, \psi}$. -/
@[scoped simp]
theorem cmWeight_neg {G : Type*} [AddCommGroup G] [Finite G] (Φ : Finset G) (ψ : AddChar G ℂ) :
    cmWeight Φ (-ψ) = cmWeight Φ ψ := by
  unfold cmWeight
  have hconj : ∑ σ ∈ Φ, (-ψ) σ = starRingEnd ℂ (∑ σ ∈ Φ, ψ σ) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [AddChar.neg_apply', AddChar.inv_apply_eq_conj]
  rw [hconj, Complex.normSq_conj]
/-- Every non-principal even character $\psi \ne 0$ ($\psi(c) = 1$) has $c_{\Phi, \psi} = 0$. -/
theorem cmWeight_eq_zero_of_even_ne_zero {G : Type*} [AddCommGroup G] [Finite G] {c : G} {Φ :
    Finset G} (hc : IsCMInvolution c) (hΦ : IsCMType c Φ) {ψ : AddChar G ℂ} (heven : ψ ∈
    evenCMChars c) (hne : ψ ≠ 0) : cmWeight Φ ψ = 0 := by
  classical
  cases nonempty_fintype G
  rcases cmType_partition hc hΦ with ⟨hdisj, hunion⟩
  have hsplit : ∑ x : G, ψ x = 2 * ∑ σ ∈ Φ, ψ σ := by
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_map]
    have hshift : ∑ σ ∈ Φ, ψ (σ + c) = ∑ σ ∈ Φ, ψ σ :=
      Finset.sum_congr rfl fun σ _ ↦ by
        rw [AddChar.map_add_eq_mul, (Finset.mem_filter.mp heven).2, mul_one]
    change (∑ σ ∈ Φ, ψ σ) + ∑ σ ∈ Φ, ψ (σ + c) = _
    rw [hshift, two_mul]
  have h0 : ∑ x : G, ψ x = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hne
  rw [hsplit] at h0
  unfold cmWeight
  rw [(mul_eq_zero.mp h0).resolve_left two_ne_zero, Complex.normSq_zero, zero_div]
private lemma normSq_sum_addChar {G : Type*} [AddCommGroup G] [Finite G] (Φ : Finset G) (ψ :
    AddChar G ℂ) : (Complex.normSq (∑ σ ∈ Φ, ψ σ) : ℂ) = ∑ τ ∈ Φ, ∑ σ ∈ Φ, ψ (σ - τ) := by
  calc
    (Complex.normSq (∑ σ ∈ Φ, ψ σ) : ℂ) =
        starRingEnd ℂ (∑ τ ∈ Φ, ψ τ) * (∑ σ ∈ Φ, ψ σ) := by rw [mul_comm, Complex.mul_conj]
    _ = ∑ τ ∈ Φ, ∑ σ ∈ Φ, starRingEnd ℂ (ψ τ) * ψ σ := by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ = ∑ τ ∈ Φ, ∑ σ ∈ Φ, ψ (σ - τ) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, mul_comm,
            ← AddChar.map_add_eq_mul, sub_eq_add_neg]
/-- **Parseval All-Character Sum**: $\sum_{\psi \in \widehat{G}} c_{\Phi, \psi} = 2 |\Phi|$. -/
theorem sum_univ_cmWeight_eq_two_mul_card {G : Type*} [AddCommGroup G] [Finite G] {c : G} {Φ :
    Finset G} (hc : IsCMInvolution c) (hΦ : IsCMType c Φ) : ∑ ψ : AddChar G ℂ, cmWeight Φ ψ = 2 *
    (Φ.card : ℝ) := by
  classical
  cases nonempty_fintype G
  have hg_pos : (0 : ℝ) < Φ.card := Nat.cast_pos.mpr (card_pos_of_isCMType hc hΦ)
  have hparseval : (∑ ψ : AddChar G ℂ, (Complex.normSq (∑ σ ∈ Φ, ψ σ) : ℂ)) = (Fintype.card G : ℂ)
    * (Φ.card : ℂ) := by
    simp_rw [normSq_sum_addChar]
    rw [Finset.sum_comm]
    trans ∑ τ ∈ Φ, ∑ σ ∈ Φ, ∑ ψ : AddChar G ℂ, ψ (σ - τ)
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
      have hdiag : ∀ τ ∈ Φ, (∑ σ ∈ Φ, if σ = τ then (Fintype.card G : ℂ) else 0) =
          (Fintype.card G : ℂ) := fun τ hτ ↦ by simp [hτ]
      rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hre : ∑ ψ : AddChar G ℂ, Complex.normSq (∑ σ ∈ Φ, ψ σ) =
      (Fintype.card G : ℝ) * (Φ.card : ℝ) := by exact_mod_cast hparseval
  unfold cmWeight
  rw [← Finset.sum_div, hre, card_eq_two_mul_card_of_isCMType hc hΦ]
  push_cast
  field_simp [hg_pos.ne']
/-- **Colmez Spectral Weight Sum Identity**: odd CM weights sum identically to the genus $g$. -/
theorem sum_oddCMChars_cmWeight_eq_card {G : Type*} [AddCommGroup G] [Finite G] {c : G} {Φ : Finset
    G} (hc : IsCMInvolution c) (hΦ : IsCMType c Φ) : ∑ ψ ∈ oddCMChars c, cmWeight Φ ψ = (Φ.card :
    ℝ) := by
  have htotal := sum_univ_cmWeight_eq_two_mul_card hc hΦ
  change ∑ ψ ∈ Finset.univ, cmWeight Φ ψ = 2 * (Φ.card : ℝ) at htotal
  rw [← oddCMChars_union_evenCMChars hc,
    Finset.sum_union (oddCMChars_disjoint_evenCMChars c)] at htotal
  have h0_mem : (0 : AddChar G ℂ) ∈ evenCMChars c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, AddChar.zero_apply c⟩
  have h0_val : cmWeight Φ (0 : AddChar G ℂ) = (Φ.card : ℝ) := by
    have hp : (Φ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos_of_isCMType hc hΦ).ne'
    unfold cmWeight
    simp only [AddChar.zero_apply, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.normSq_natCast]
    field_simp [hp]
  have heven_sum : ∑ ψ ∈ evenCMChars c, cmWeight Φ ψ = (Φ.card : ℝ) := by
    rw [← Finset.add_sum_erase _ _ h0_mem, h0_val,
      Finset.sum_eq_zero fun ψ hψ ↦ cmWeight_eq_zero_of_even_ne_zero hc hΦ (Finset.mem_erase.mp
        hψ).2 (Finset.mem_erase.mp hψ).1,
      add_zero]
  linarith
/-- Any conjugate-equivariant $F(-\psi) = \overline{F(\psi)}$ has real odd-character Colmez sum. -/
theorem im_sum_oddCMChars_cmWeight_mul_eq_zero {G : Type*} [AddCommGroup G] [Finite G] {c : G} (hc
    : IsCMInvolution c) (Φ : Finset G) (F : AddChar G ℂ → ℂ) (hconj : ∀ ψ ∈ oddCMChars c, F (-ψ) =
    starRingEnd ℂ (F ψ)) : (∑ ψ ∈ oddCMChars c, (cmWeight Φ ψ : ℂ) * F ψ).im = 0 := by
  have hneg_c : -c = c := (eq_neg_of_add_eq_zero_left hc.1).symm
  have hneg_bij : ∑ ψ ∈ oddCMChars c, (cmWeight Φ (-ψ) : ℂ) * F (-ψ) = ∑ ψ ∈ oddCMChars c,
    (cmWeight Φ ψ : ℂ) * F ψ := by
    refine Finset.sum_nbij (fun ψ ↦ -ψ) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_ (fun _ _ ↦ rfl)
    · intro ψ hψ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [AddChar.neg_apply, hneg_c, (Finset.mem_filter.mp hψ).2]⟩
    · intro ψ hψ
      rw [Finset.mem_coe, oddCMChars, Finset.mem_filter] at hψ
      refine ⟨-ψ, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), neg_neg ψ⟩
      rw [AddChar.neg_apply, hneg_c, hψ.2]
  have hstar : starRingEnd ℂ (∑ ψ ∈ oddCMChars c, (cmWeight Φ ψ : ℂ) * F ψ) = ∑ ψ ∈ oddCMChars c,
    (cmWeight Φ ψ : ℂ) * F ψ := by
    rw [map_sum, ← hneg_bij]
    exact Finset.sum_congr rfl fun ψ hψ ↦ by
      rw [cmWeight_neg, map_mul, Complex.conj_ofReal, hconj ψ hψ]
  exact Complex.conj_eq_iff_im.mp hstar
/-- Autocorrelation overlap count $N_\Phi(x) = |\{\tau \in \Phi : \tau + x \in \Phi\}|$. -/
def cmOverlap {G : Type*} [AddCommGroup G] [DecidableEq G] (Φ : Finset G) (x : G) : ℕ :=
  (Φ.filter fun τ ↦ τ + x ∈ Φ).card
/-- **Fourier Inversion**: $\sum_{\psi\text{ odd}}c_{\Phi,\psi}\overline{\psi(x)}=2N_\Phi(x)-g$. -/
theorem sum_oddCMChars_cmWeight_mul_conj_eq {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    {c : G} {Φ : Finset G} (hc : IsCMInvolution c) (hΦ : IsCMType c Φ) (x : G) : ∑ ψ ∈ oddCMChars
    c, (cmWeight Φ ψ : ℂ) * starRingEnd ℂ (ψ x) = 2 * (cmOverlap Φ x : ℂ) - (Φ.card : ℂ) := by
  cases nonempty_fintype G
  have hg_pos : (Φ.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos_of_isCMType hc hΦ).ne'
  have hodd_proj : ∀ y : G, ∑ ψ ∈ oddCMChars c, ψ y = (Φ.card : ℂ) * ((if y = 0 then 1 else 0) -
    (if y = c then 1 else 0)) := fun y ↦ by
    have hfilter : ∑ ψ ∈ oddCMChars c, ψ y = ∑ ψ : AddChar G ℂ, ((1 - ψ c) / 2) * ψ y := by
      rw [← oddCMChars_union_evenCMChars hc, Finset.sum_union (oddCMChars_disjoint_evenCMChars c)]
      have hev : ∑ ψ ∈ evenCMChars c, ((1 - ψ c) / 2) * ψ y = 0 :=
        Finset.sum_eq_zero fun ψ hψ ↦ by simp [(Finset.mem_filter.mp hψ).2]
      have hod : ∑ ψ ∈ oddCMChars c, ((1 - ψ c) / 2) * ψ y = ∑ ψ ∈ oddCMChars c, ψ y :=
        Finset.sum_congr rfl fun ψ hψ ↦ by
          rw [(Finset.mem_filter.mp hψ).2]
          ring
      rw [hod, hev, add_zero]
    have hlin : ∑ ψ : AddChar G ℂ, ((1 - ψ c) / 2) * ψ y = (1 / 2 : ℂ) * (∑ ψ : AddChar G ℂ, ψ y) -
      (1 / 2 : ℂ) * (∑ ψ : AddChar G ℂ, ψ (c + y)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ψ _ ↦ by
        rw [AddChar.map_add_eq_mul]
        ring
    have hcy : c + y = 0 ↔ y = c :=
      ⟨fun h ↦ by simpa [add_assoc, add_comm c y, hc.1] using congrArg (· + c) h, fun h ↦ h ▸ hc.1⟩
    rw [hfilter, hlin, AddChar.sum_apply_eq_ite, AddChar.sum_apply_eq_ite,
      card_eq_two_mul_card_of_isCMType hc hΦ]
    simp only [hcy, Nat.cast_mul, Nat.cast_ofNat]
    split_ifs
    · ring
    · ring
    · ring
    · ring
  have hexp : ∀ ψ : AddChar G ℂ, (cmWeight Φ ψ : ℂ) * starRingEnd ℂ (ψ x) = (1 / (Φ.card : ℂ)) * ∑
    τ ∈ Φ, ∑ σ ∈ Φ, ψ (σ - τ - x) := fun ψ ↦ by
    unfold cmWeight
    push_cast
    rw [normSq_sum_addChar, div_eq_mul_inv, mul_comm _ (Φ.card : ℂ)⁻¹, mul_assoc, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ ↦ by
        rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul,
          sub_eq_add_neg, sub_eq_add_neg]
  simp_rw [hexp, ← Finset.mul_sum]
  have hswap : ∑ ψ ∈ oddCMChars c, ∑ τ ∈ Φ, ∑ σ ∈ Φ, ψ (σ - τ - x) = ∑ τ ∈ Φ, ∑ σ ∈ Φ, ∑ ψ ∈
    oddCMChars c, ψ (σ - τ - x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  simp_rw [hodd_proj]
  have hinner : ∀ τ ∈ Φ, ∑ σ ∈ Φ, (Φ.card : ℂ) * ((if σ - τ - x = 0 then (1 : ℂ) else 0) - (if σ -
    τ - x = c then 1 else 0)) = (Φ.card : ℂ) * (if τ + x ∈ Φ then 1 else -1) := fun τ _ ↦ by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_sub_distrib]
    have heq1 : ∀ z σ : G, (σ - τ - x = z) ↔ (τ + x + z = σ) := fun z σ ↦
      ⟨fun h ↦ by simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (congrArg (· + (τ + x)) h).symm, fun h ↦ by
          rw [← h]
          abel⟩
    simp_rw [heq1 0, heq1 c, add_zero, Finset.sum_ite_eq]
    by_cases hmem : τ + x ∈ Φ
    · simp [hmem, (hΦ (τ + x)).not.mpr (not_not.mpr hmem)]
    · simp [hmem, (hΦ (τ + x)).mpr hmem]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel hg_pos,
    one_mul]
  unfold cmOverlap
  have hrew : ∀ τ : G, (if τ + x ∈ Φ then (1 : ℂ) else -1) = 2 * (if τ + x ∈ Φ then (1 : ℂ) else 0)
    - 1 := fun _ ↦ by
    split_ifs
    · ring
    · ring
  simp_rw [hrew]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
    mul_one]
/-- **Colmez Stable Faltings Height** attached to $(G, c, \Phi)$, `logDeriv0`, and `cond`. -/
noncomputable def colmezHeight {G : Type*} [AddCommGroup G] [Finite G] (c : G) (Φ : Finset G)
    (logDeriv0 : AddChar G ℂ → ℂ) (cond : AddChar G ℂ → ℕ) : ℝ :=
  -(1 / 2 : ℝ) *
      (∑ ψ ∈ oddCMChars c, cmWeight Φ ψ * ((logDeriv0 ψ).re + (1 / 2 : ℝ) * Real.log (cond ψ))) -
    ((Φ.card : ℝ) / 2) * Real.log (2 * Real.pi)
/-- **Unified Colmez Formula**: merging $-\frac{g}{2}\log(2\pi)$ inside the odd-character sum. -/
theorem colmezHeight_eq_unified_sum {G : Type*} [AddCommGroup G] [Finite G] {c : G} {Φ : Finset G}
    (hc : IsCMInvolution c) (hΦ : IsCMType c Φ) (logDeriv0 : AddChar G ℂ → ℂ) (cond : AddChar G ℂ →
    ℕ) : colmezHeight c Φ logDeriv0 cond = -(1 / 2 : ℝ) * ∑ ψ ∈ oddCMChars c, cmWeight Φ ψ *
    ((logDeriv0 ψ).re + (1 / 2 : ℝ) * Real.log (cond ψ) + Real.log (2 * Real.pi)) := by
  unfold colmezHeight
  have hsum := sum_oddCMChars_cmWeight_eq_card hc hΦ
  have hsplit : ∑ ψ ∈ oddCMChars c, cmWeight Φ ψ * ((logDeriv0 ψ).re + (1 / 2 : ℝ) * Real.log (cond
    ψ) + Real.log (2 * Real.pi)) = (∑ ψ ∈ oddCMChars c, cmWeight Φ ψ * ((logDeriv0 ψ).re + (1 / 2 :
    ℝ) * Real.log (cond ψ))) + (∑ ψ ∈ oddCMChars c, cmWeight Φ ψ) * Real.log (2 * Real.pi) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hsum]
  ring
/-- Gamma-product exponent attached to residue $a \bmod f$ in the exponentiated Colmez formula. -/
noncomputable def gammaColmezExp {G : Type*} [AddCommGroup G] [Finite G] (c : G) (Φ : Finset G) (f
    : ℕ) (charLift : AddChar G ℂ → (ZMod f → ℂ)) (a : ℕ) : ℝ :=
  ∑ ψ ∈ oddCMChars c, cmWeight Φ ψ * (charLift ψ a / lerchL0 f (charLift ψ)).re
/-- **Chowla–Selberg–Colmez Gamma Product** for $\exp(-2 h_F)$ in genus $g$. -/
theorem exp_neg_two_colmezHeight_eq_gamma_prod {G : Type*} [AddCommGroup G] [Finite G] {c : G} {Φ :
    Finset G} (hc : IsCMInvolution c) (hΦ : IsCMType c Φ) {f : ℕ} (hf : 2 ≤ f) (charLift : AddChar
    G ℂ → (ZMod f → ℂ)) : Real.exp (-2 * colmezHeight c Φ (fun ψ ↦ lerchLogDeriv0 f (charLift ψ))
    (Function.const (AddChar G ℂ) f)) = (2 * Real.pi) ^ Φ.card * (f : ℝ) ^ (-((Φ.card : ℝ) / 2)) *
    ∏ a ∈ Finset.Ico 1 f, (Real.Gamma ((a : ℝ) / f)) ^ (gammaColmezExp c Φ f charLift a) := by
  have hfR : (0 : ℝ) < f := by positivity
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hre_lerch : ∀ ψ : AddChar G ℂ, (lerchLogDeriv0 f (charLift ψ)).re + (1 / 2 : ℝ) * Real.log f
    = (∑ a ∈ Finset.Ico 1 f, (charLift ψ a / lerchL0 f (charLift ψ)).re * Real.log (Real.Gamma ((a
    : ℝ) / f))) - (1 / 2 : ℝ) * Real.log f := fun ψ ↦ by
    unfold lerchLogDeriv0 lerchGammaSum
    rw [Finset.sum_div, Complex.sub_re, Complex.re_sum, Complex.ofReal_re]
    have hterm : ∀ a ∈ Finset.Ico 1 f,
        (charLift ψ a * (Real.log (Real.Gamma ((a : ℝ) / f)) : ℂ) / lerchL0 f (charLift ψ)).re =
        (charLift ψ a / lerchL0 f (charLift ψ)).re * Real.log (Real.Gamma ((a : ℝ) / f)) :=
      fun a _ ↦ by
        rw [show charLift ψ a * (Real.log (Real.Gamma ((a : ℝ) / f)) : ℂ) / lerchL0 f (charLift ψ)
          = (charLift ψ a / lerchL0 f (charLift ψ)) * (Real.log (Real.Gamma ((a : ℝ) / f)) : ℂ) by
          ring,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [Finset.sum_congr rfl hterm]
    ring
  have hexp_arg : -2 * colmezHeight c Φ (fun ψ ↦ lerchLogDeriv0 f (charLift ψ))
    (Function.const (AddChar G ℂ) f) = (Φ.card : ℝ) * Real.log (2 * Real.pi) +
    (-((Φ.card : ℝ) / 2)) * Real.log f + ∑ a ∈ Finset.Ico 1 f,
    gammaColmezExp c Φ f charLift a * Real.log (Real.Gamma ((a : ℝ) / f)) := by
    unfold colmezHeight gammaColmezExp Function.const
    simp_rw [hre_lerch, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_oddCMChars_cmWeight_eq_card hc hΦ]
    have hcomm : ∑ ψ ∈ oddCMChars c, cmWeight Φ ψ * (∑ a ∈ Finset.Ico 1 f, (charLift ψ a / lerchL0
      f (charLift ψ)).re * Real.log (Real.Gamma ((a : ℝ) / f))) = ∑ a ∈ Finset.Ico 1 f, (∑ ψ ∈
      oddCMChars c, cmWeight Φ ψ * (charLift ψ a / lerchL0 f (charLift ψ)).re) * Real.log
      (Real.Gamma ((a : ℝ) / f)) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hcomm]
    ring
  rw [hexp_arg, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log h2pi,
    mul_comm (-((Φ.card : ℝ) / 2)) (Real.log f), Real.exp_mul, Real.exp_log hfR, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun a ha ↦ ?_
  have hGpos : 0 < Real.Gamma ((a : ℝ) / f) :=
    Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (Finset.mem_Ico.mp ha).1) hfR)
  rw [mul_comm _ (Real.log _), Real.exp_mul, Real.exp_log hGpos]

/-! ### 3. Averaged Colmez Formula, Ground Higher-Dimensional CM Varieties, and Sharpness -/

/-- Framing of a degree-$2g$ CM group $(G, c)$ by $g$ conjugation-orbit representatives. -/
structure CMTypeEmbedding (G : Type*) (g : ℕ) where
  /-- Order-$2$ complex conjugation element $c \in G$. -/
  conjElem : G
  /-- Distinguished base section $(x_0, \dots, x_{g-1})$ of the $g$ conjugation orbits. -/
  embed : Fin g → G
/-- Predicate that `conjElem` is a CM involution and `embed` sections all orbits. -/
def CMTypeEmbedding.PartitionsOrbits {G : Type*} [AddCommGroup G] {g : ℕ} (E : CMTypeEmbedding G g)
    : Prop :=
  IsCMInvolution E.conjElem ∧ Function.Injective E.embed ∧
    ∀ x : G, (∃ i : Fin g, E.embed i = x) ↔ ¬∃ i : Fin g, E.embed i = x + E.conjElem
/-- The CM type $\Phi(\varepsilon) \subset G$ attached to a sign vector $\varepsilon$. -/
noncomputable def CMTypeEmbedding.cmTypeOfSigns {G : Type*} [AddCommGroup G] {g : ℕ} (E :
    CMTypeEmbedding G g) (ε : Fin g → Bool) : Finset G := by
  classical
  exact Finset.univ.image fun i : Fin g ↦ if ε i then E.embed i else E.embed i + E.conjElem
private lemma cmTypeOfSigns_map_injective {G : Type*} [AddCommGroup G] {g : ℕ} {E : CMTypeEmbedding
    G g} (hE : E.PartitionsOrbits) (ε : Fin g → Bool) : Function.Injective (fun i : Fin g ↦ if ε i
    then E.embed i else E.embed i + E.conjElem) := by
  rcases hE with ⟨_, hinj, horb⟩
  intro i j hij
  dsimp only at hij
  by_cases hi : ε i
  · by_cases hj : ε j
    · exact hinj (by simpa [hi, hj] using hij)
    · exact False.elim (((horb (E.embed j)).mp ⟨j, rfl⟩) ⟨i, by simpa [hi, hj] using hij⟩)
  · by_cases hj : ε j
    · exact False.elim (((horb (E.embed i)).mp ⟨i, rfl⟩) ⟨j, by simpa [hi, hj] using hij.symm⟩)
    · exact hinj (by simpa [hi, hj] using hij)
/-- Every sign choice $\varepsilon$ produces a valid CM type of cardinality $g$. -/
theorem CMTypeEmbedding.isCMType_cmTypeOfSigns {G : Type*} [AddCommGroup G] {g : ℕ} {E :
    CMTypeEmbedding G g} (hE : E.PartitionsOrbits) (ε : Fin g → Bool) : IsCMType E.conjElem
    (E.cmTypeOfSigns ε) ∧ (E.cmTypeOfSigns ε).card = g := by
  classical
  rcases hE with ⟨hc, hinj, horb⟩
  have hinj_ε := cmTypeOfSigns_map_injective ⟨hc, hinj, horb⟩ ε
  have hcard : (E.cmTypeOfSigns ε).card = g := by
    unfold cmTypeOfSigns
    rw [Finset.card_image_of_injective _ hinj_ε, Finset.card_univ, Fintype.card_fin]
  refine ⟨fun x ↦ ?_, hcard⟩
  unfold cmTypeOfSigns
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    by_cases hεi : ε i
    · by_cases hεj : ε j
      · simp only [hεi, hεj, ↓reduceIte] at hi hj
        exact ((horb x).mp ⟨j, hj⟩) ⟨i, hi⟩
      · simp only [hεi, hεj, Bool.false_eq_true, ↓reduceIte] at hi hj
        have hstep : E.embed i = E.embed j + (E.conjElem + E.conjElem) := by
          rw [← add_assoc, hj, hi]
        rw [hc.1, add_zero] at hstep
        exact hεj (hinj hstep ▸ hεi)
    · by_cases hεj : ε j
      · simp only [hεi, hεj, Bool.false_eq_true, ↓reduceIte] at hi hj
        have hstep : E.embed i + E.conjElem = E.embed j + E.conjElem := by rw [hi, hj]
        exact hεi (hinj (add_right_cancel hstep) ▸ hεj)
      · simp only [hεi, hεj, Bool.false_eq_true, ↓reduceIte] at hi hj
        exact ((horb (E.embed j)).mp ⟨j, rfl⟩) ⟨i, (add_right_cancel hi).trans hj.symm⟩
  · intro hnot
    by_cases hex : ∃ i : Fin g, E.embed i = x
    · rcases hex with ⟨i, rfl⟩
      by_cases hεi : ε i
      · exact absurd ⟨i, by simp [hεi]⟩ hnot
      · exact ⟨i, by simp [hεi]⟩
    · have hex_c : ∃ i : Fin g, E.embed i = x + E.conjElem := by
        by_contra hnc
        exact hex ((horb x).mpr hnc)
      rcases hex_c with ⟨i, hi⟩
      by_cases hεi : ε i
      · exact ⟨i, by simp [hεi, hi]⟩
      · exact False.elim (hnot ⟨i, by simp [hεi, hi, add_assoc, hc.1]⟩)
/-- Distinct hypercube sign choices yield distinct CM types (`2 ^ g` distinct CM types). -/
theorem CMTypeEmbedding.cmTypeOfSigns_injective {G : Type*} [AddCommGroup G] {g : ℕ} {E :
    CMTypeEmbedding G g} (hE : E.PartitionsOrbits) : Function.Injective E.cmTypeOfSigns := by
  classical
  rcases hE with ⟨_, hinj, horb⟩
  have hmem : ∀ (ε : Fin g → Bool) (i : Fin g), E.embed i ∈ E.cmTypeOfSigns ε ↔ ε i = true := by
    intro ε i
    unfold cmTypeOfSigns
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, fun hε ↦ ⟨i, by simp [hε]⟩⟩
    rintro ⟨j, hj⟩
    by_cases hε : ε j
    · exact hinj (by simpa [hε] using hj) ▸ hε
    · exact False.elim (((horb (E.embed j)).mp ⟨j, rfl⟩) ⟨i, by simpa [hε] using hj.symm⟩)
  intro ε₁ ε₂ heq
  ext i
  exact Bool.eq_iff_iff.mpr ((hmem ε₁ i).symm.trans (heq ▸ hmem ε₂ i))
/-- **Rademacher Hypercube Norm-Square Average** over `Fin g → Bool`. -/
theorem rademacher_normSq_avg {g : ℕ} (z : Fin g → ℂ) : (1 / (2 : ℝ) ^ g) * (∑ ε : Fin g → Bool,
    Complex.normSq (∑ i : Fin g, if ε i then z i else -z i)) = ∑ i : Fin g, Complex.normSq (z i) :=
    by
  have hbool : ∀ F : Bool → ℝ, (∑ b : Bool, F b) = F true + F false := fun F ↦ by
    rw [Fintype.univ_bool, Finset.sum_pair (by decide : true ≠ false)]
  induction g with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type, hbool]
    simp only [Fin.sum_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ↓reduceIte,
      Bool.false_eq_true]
    have hpar : ∀ w u : ℂ, Complex.normSq (w + u) + Complex.normSq (-w + u) = 2 * Complex.normSq w
      + 2 * Complex.normSq u := fun w u ↦ by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re,
        Complex.neg_im]
      ring
    conv_lhs => rw [← Finset.sum_add_distrib]
    simp_rw [hpar, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hih := ih (fun i : Fin n ↦ z i.succ)
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [← hih, pow_succ']
    field_simp [h2n]
private lemma cmWeight_cmTypeOfSigns {G : Type*} [AddCommGroup G] [Finite G] {g : ℕ}
    {E : CMTypeEmbedding G g} (hE : E.PartitionsOrbits) {ψ : AddChar G ℂ}
    (hodd : ψ ∈ oddCMChars E.conjElem) (ε : Fin g → Bool) :
    cmWeight (E.cmTypeOfSigns ε) ψ =
      Complex.normSq (∑ i : Fin g, if ε i then ψ (E.embed i) else -ψ (E.embed i)) / g := by
  classical
  have hodd_val : ψ E.conjElem = -1 := (Finset.mem_filter.mp hodd).2
  unfold cmWeight
  rw [(E.isCMType_cmTypeOfSigns hE ε).2]
  congr 2
  unfold CMTypeEmbedding.cmTypeOfSigns
  rw [Finset.sum_image fun _ _ _ _ hij ↦ cmTypeOfSigns_map_injective hE ε hij]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases ε i
  · simp [AddChar.map_add_eq_mul, hodd_val]
  · simp
/-- **Uniform Odd-Character Average**: $2^{-g}\sum_\varepsilon c_{\Phi(\varepsilon),\psi} = 1$. -/
theorem avg_cmWeight_eq_one_of_odd {G : Type*} [AddCommGroup G] [Finite G] {g : ℕ} {E :
    CMTypeEmbedding G g} (hE : E.PartitionsOrbits) {ψ : AddChar G ℂ} (hodd : ψ ∈ oddCMChars
    E.conjElem) : (1 / (2 : ℝ) ^ g) * (∑ ε : Fin g → Bool, cmWeight (E.cmTypeOfSigns ε) ψ) = 1 :=
    by
  have h0_cm := E.isCMType_cmTypeOfSigns hE (fun _ ↦ true)
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (h0_cm.2 ▸ card_pos_of_isCMType hE.1 h0_cm.1)
  simp_rw [cmWeight_cmTypeOfSigns hE hodd, ← Finset.sum_div, ← mul_div_assoc,
    rademacher_normSq_avg]
  have hunit : ∀ i : Fin g, Complex.normSq (ψ (E.embed i)) = 1 := fun i ↦ by
    rw [Complex.normSq_eq_norm_sq, ψ.norm_apply, one_pow]
  simp only [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_self hg_pos.ne']
/-- **Averaged Colmez Formula**: $2^{-g}\sum_\varepsilon h_F(\Phi(\varepsilon))$ over odd chars. -/
theorem avg_colmezHeight_eq {G : Type*} [AddCommGroup G] [Finite G] {g : ℕ} {E : CMTypeEmbedding G
    g} (hE : E.PartitionsOrbits) (logDeriv0 : AddChar G ℂ → ℂ) (cond : AddChar G ℂ → ℕ) : (1 / (2 :
    ℝ) ^ g) * (∑ ε : Fin g → Bool, colmezHeight E.conjElem (E.cmTypeOfSigns ε) logDeriv0 cond) =
    -(1 / 2 : ℝ) * (∑ ψ ∈ oddCMChars E.conjElem, ((logDeriv0 ψ).re + (1 / 2 : ℝ) * Real.log (cond
    ψ))) - ((g : ℝ) / 2) * Real.log (2 * Real.pi) := by
  have hcard : ∀ ε : Fin g → Bool, ((E.cmTypeOfSigns ε).card : ℝ) = g := fun ε ↦ by
    exact_mod_cast (E.isCMType_cmTypeOfSigns hE ε).2
  unfold colmezHeight
  simp_rw [hcard, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hswap : ∑ ε : Fin g → Bool, ∑ ψ ∈ oddCMChars E.conjElem, cmWeight (E.cmTypeOfSigns ε) ψ *
    ((logDeriv0 ψ).re + (1 / 2 : ℝ) * Real.log (cond ψ)) = ∑ ψ ∈ oddCMChars E.conjElem, (∑ ε : Fin
    g → Bool, cmWeight (E.cmTypeOfSigns ε) ψ) * ((logDeriv0 ψ).re + (1 / 2 : ℝ) * Real.log (cond
    ψ)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have hmain : (1 / (2 : ℝ) ^ g) * (-(1 / 2 : ℝ) * ∑ ψ ∈ oddCMChars E.conjElem, (∑ ε : Fin g →
    Bool, cmWeight (E.cmTypeOfSigns ε) ψ) * ((logDeriv0 ψ).re + (1 / 2 : ℝ) * Real.log (cond ψ))) =
    -(1 / 2 : ℝ) * ∑ ψ ∈ oddCMChars E.conjElem, ((logDeriv0 ψ).re + (1 / 2 : ℝ) * Real.log (cond
    ψ)) := by
    rw [← mul_assoc, mul_comm (1 / (2 : ℝ) ^ g) (-(1 / 2 : ℝ)), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
    rw [← mul_assoc, avg_cmWeight_eq_one_of_odd hE hψ, one_mul]
  rw [hswap, mul_sub, hmain]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2g : (2 : ℝ) ^ g ≠ 0 := by positivity
  field_simp [h2g]
/-- **Artin Conductor-Discriminant Form** of the $2^g$-averaged Colmez height formula. -/
theorem avg_colmezHeight_eq_artin_discriminant {G : Type*} [AddCommGroup G] [Finite G] {g : ℕ} {E :
    CMTypeEmbedding G g} (hE : E.PartitionsOrbits) (logDeriv0 : AddChar G ℂ → ℂ) (cond : AddChar G
    ℂ → ℕ) (relLogDeriv discE discFPlus : ℝ) (hcond : ∀ ψ ∈ oddCMChars E.conjElem, 0 < cond ψ) (hL
    : relLogDeriv = ∑ ψ ∈ oddCMChars E.conjElem, (logDeriv0 ψ).re) (hD : discE / discFPlus ^ 2 = ∏
    ψ ∈ oddCMChars E.conjElem, (cond ψ : ℝ)) : (1 / (2 : ℝ) ^ g) * (∑ ε : Fin g → Bool,
    colmezHeight E.conjElem (E.cmTypeOfSigns ε) logDeriv0 cond) = -(1 / 2 : ℝ) * relLogDeriv - (1 /
    4 : ℝ) * Real.log (discE / discFPlus ^ 2) - ((g : ℝ) / 2) * Real.log (2 * Real.pi) := by
  have hpos_f : ∀ ψ ∈ oddCMChars E.conjElem, (cond ψ : ℝ) ≠ 0 :=
    fun ψ hψ ↦ (Nat.cast_pos.mpr (hcond ψ hψ)).ne'
  rw [avg_colmezHeight_eq hE, Finset.sum_add_distrib, ← Finset.mul_sum, ← hL, hD,
    Real.log_prod hpos_f]
  ring
/-! #### 3.2 Higher-Dimensional ($g \ge 2$) Ground Producers and Non-Maximal Order Sharpness -/
/-- Ground $g = 2$ cyclic quartic CM embedding realizing $\mathbb{Q}(\zeta_5)$ on `ZMod 4`. -/
def cyclotomic5Embedding : CMTypeEmbedding (ZMod 4) 2 := ⟨2, fun i ↦ if i = 0 then 0 else 1⟩
/-- Ground $g = 2$ biquadratic CM embedding for $\mathbb{Q}(i, \sqrt{2})$ on `ZMod 2 × ZMod 2`. -/
def biquadratic8Embedding : CMTypeEmbedding (ZMod 2 × ZMod 2) 2 :=
  ⟨(1, 1), fun i ↦ if i = 0 then (0, 0) else (0, 1)⟩
/-- Ground $g = 3$ cyclic sextic CM embedding realizing $\mathbb{Q}(\zeta_7)$ on `ZMod 6`. -/
def cyclotomic7Embedding : CMTypeEmbedding (ZMod 6) 3 := ⟨3, fun i ↦ (i.val : ZMod 6)⟩
/-- `cyclotomic5Embedding` satisfies `PartitionsOrbits` in genus $g = 2$. -/
theorem partitionsOrbits_cyclotomic5Embedding : cyclotomic5Embedding.PartitionsOrbits :=
  ⟨⟨by decide, by decide⟩, by decide, by decide⟩
/-- `biquadratic8Embedding` satisfies `PartitionsOrbits` in genus $g = 2$. -/
theorem partitionsOrbits_biquadratic8Embedding : biquadratic8Embedding.PartitionsOrbits :=
  ⟨⟨by decide, by decide⟩, by decide, by decide⟩
/-- `cyclotomic7Embedding` satisfies `PartitionsOrbits` in genus $g = 3$. -/
theorem partitionsOrbits_cyclotomic7Embedding : cyclotomic7Embedding.PartitionsOrbits :=
  ⟨⟨by decide, by decide⟩, by decide, by decide⟩
/-- Ground realization that `cyclotomic5Embedding.conjElem` is a CM involution on `ZMod 4`. -/
theorem isCMInvolution_cyclotomic5 : IsCMInvolution cyclotomic5Embedding.conjElem :=
  partitionsOrbits_cyclotomic5Embedding.1
/-- Ground realization that `cyclotomic7Embedding.conjElem` is a CM involution on `ZMod 6`. -/
theorem isCMInvolution_cyclotomic7 : IsCMInvolution cyclotomic7Embedding.conjElem :=
  partitionsOrbits_cyclotomic7Embedding.1
/-- Ground realization of a genus-$2$ CM type on `ZMod 4` from `cyclotomic5Embedding`. -/
theorem isCMType_cyclotomic5 : IsCMType cyclotomic5Embedding.conjElem
    (cyclotomic5Embedding.cmTypeOfSigns (Function.const (Fin 2) true)) :=
  (cyclotomic5Embedding.isCMType_cmTypeOfSigns partitionsOrbits_cyclotomic5Embedding _).1
/-- Ground realization of a genus-$3$ CM type on `ZMod 6` from `cyclotomic7Embedding`. -/
theorem isCMType_cyclotomic7 : IsCMType cyclotomic7Embedding.conjElem
    (cyclotomic7Embedding.cmTypeOfSigns (Function.const (Fin 3) true)) :=
  (cyclotomic7Embedding.isCMType_cmTypeOfSigns partitionsOrbits_cyclotomic7Embedding _).1
/-- Explicit odd character on `ZMod 2 × ZMod 2` projecting onto the first quadratic factor. -/
def biquadraticOddChar : AddChar (ZMod 2 × ZMod 2) ℂ where
  toFun p := if p.1 = 0 then 1 else -1
  map_zero_eq_one' := rfl
  map_add_eq_mul' p q := by
    have hs : ∀ a b : ZMod 2, (if a + b = 0 then (1 : ℤ) else -1) =
        (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide
    simpa only [Prod.fst_add, apply_ite (Int.cast : ℤ → ℂ), Int.cast_one, Int.cast_neg,
      Int.cast_mul] using congrArg (Int.cast : ℤ → ℂ) (hs p.1 q.1)
private lemma biquadraticOddChar_apply (p : ZMod 2 × ZMod 2) :
    biquadraticOddChar p = if p.1 = 0 then 1 else -1 := rfl
/-- **CM-Weight Jump ($g = 2$)**: biquadratic CM weights jump strictly between `2` and `0`. -/
theorem biquadratic8_cmWeight_jump : biquadraticOddChar ∈ oddCMChars biquadratic8Embedding.conjElem
    ∧ cmWeight (biquadratic8Embedding.cmTypeOfSigns (Function.const (Fin 2) true))
      biquadraticOddChar = 2 ∧
    cmWeight (biquadratic8Embedding.cmTypeOfSigns (fun i ↦ i == 0)) biquadraticOddChar = 0 := by
  have hmem_odd : biquadraticOddChar ∈ oddCMChars biquadratic8Embedding.conjElem := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [biquadraticOddChar_apply, biquadratic8Embedding, one_ne_zero]
  refine ⟨hmem_odd, ?_, ?_⟩
  · rw [cmWeight_cmTypeOfSigns partitionsOrbits_biquadratic8Embedding hmem_odd, Fin.sum_univ_two]
    simp [biquadratic8Embedding, biquadraticOddChar_apply, Function.const]
    norm_num [Complex.normSq_ofNat]
  · rw [cmWeight_cmTypeOfSigns partitionsOrbits_biquadratic8Embedding hmem_odd, Fin.sum_univ_two]
    simp [biquadratic8Embedding, biquadraticOddChar_apply]
/-- Ground $g = 2$ abelian surface period lattice with $\Gamma(a/5)$ Chowla–Selberg periods. -/
noncomputable def cyclotomic5PeriodLattice : CMPeriodLattice 2 :=
  siegelLattice (Matrix.diagonal fun i : Fin 2 ↦
    Complex.I * ((if i = 0 then Real.Gamma (1 / 5) else Real.Gamma (2 / 5) : ℝ) : ℂ))
/-- Ground $g = 2$ biquadratic abelian surface lattice with $\Gamma(1/4), \Gamma(1/8)$ periods. -/
noncomputable def biquadratic8PeriodLattice : CMPeriodLattice 2 :=
  siegelLattice (Matrix.diagonal fun i : Fin 2 ↦
    Complex.I * ((if i = 0 then Real.Gamma (1 / 4) else Real.Gamma (1 / 8) : ℝ) : ℂ))
/-- Ground $g = 3$ abelian threefold period lattice with $\Gamma((i+1)/7)$ periods. -/
noncomputable def cyclotomic7PeriodLattice : CMPeriodLattice 3 :=
  siegelLattice (Matrix.diagonal fun i : Fin 3 ↦ Complex.I * (Real.Gamma (((i : ℝ) + 1) / 7) : ℂ))
private lemma isFullRank_siegel_diag_pos {g : ℕ} (hg : 0 < g) (d : Fin g → ℝ) (hd : ∀ i : Fin g, 0
    < d i) : (siegelLattice (Matrix.diagonal fun i : Fin g ↦ Complex.I * (d i : ℂ))).IsFullRank :=
    by
  refine ⟨hg, ?_, by simp⟩
  rw [periodCovolume_siegelLattice]
  have him : (Matrix.diagonal fun i : Fin g ↦ Complex.I * (d i : ℂ)).map Complex.im =
    Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [him, Matrix.det_diagonal, abs_of_pos (Finset.prod_pos fun i _ ↦ hd i)]
  exact Finset.prod_pos fun i _ ↦ hd i
/-- `cyclotomic5PeriodLattice` is a full-rank $g = 2$ CM abelian surface period lattice. -/
theorem isFullRank_cyclotomic5PeriodLattice : cyclotomic5PeriodLattice.IsFullRank :=
  isFullRank_siegel_diag_pos (by decide) _ fun _ ↦ by
    split_ifs
    all_goals exact Real.Gamma_pos_of_pos (by norm_num)
/-- `biquadratic8PeriodLattice` is a full-rank $g = 2$ CM abelian surface period lattice. -/
theorem isFullRank_biquadratic8PeriodLattice : biquadratic8PeriodLattice.IsFullRank :=
  isFullRank_siegel_diag_pos (by decide) _ fun _ ↦ by
    split_ifs
    all_goals exact Real.Gamma_pos_of_pos (by norm_num)
/-- `cyclotomic7PeriodLattice` is a full-rank $g = 3$ CM abelian threefold period lattice. -/
theorem isFullRank_cyclotomic7PeriodLattice : cyclotomic7PeriodLattice.IsFullRank :=
  isFullRank_siegel_diag_pos (by decide) _ fun _ ↦ Real.Gamma_pos_of_pos (by positivity)
/-- Dual-order superlattice scaling the second $g$-block by $c^{-1}$ for order $\mathcal{O}_c$. -/
noncomputable def CMPeriodLattice.dualOrderSuperlattice {g : ℕ} (c : ℕ) (L : CMPeriodLattice g) :
    CMPeriodLattice g where
  basis r i :=
    if (finProdFinEquiv.symm r).1 = 0 then L.basis r i else ((c : ℝ)⁻¹ : ℂ) * L.basis r i
  normFactor := L.normFactor
/-- Covolume of `dualOrderSuperlattice c L` equals $c^{-g} \cdot \mathrm{covol}(L)$. -/
theorem CMPeriodLattice.periodCovolume_dualOrderSuperlattice {g : ℕ} (c : ℕ) (L : CMPeriodLattice
    g) : (L.dualOrderSuperlattice c).periodCovolume = ((c : ℝ)⁻¹) ^ g * L.periodCovolume := by
  let scaleFn : Fin (2 * g) → ℝ := fun r ↦ if (finProdFinEquiv.symm r).1 = 0 then 1 else (c : ℝ)⁻¹
  have hmat : (L.dualOrderSuperlattice c).realPeriodMatrix = Matrix.diagonal scaleFn *
    L.realPeriodMatrix := by
    ext r col
    rw [Matrix.diagonal_mul]
    simp only [realPeriodMatrix, dualOrderSuperlattice, scaleFn, Matrix.submatrix_apply, id_eq,
      Matrix.of_apply]
    rcases fin_two_eq_zero_or_one (finProdFinEquiv.symm r).1 with h0 | h1
    · simp only [h0, ↓reduceIte, one_mul]
    · simp only [h1, Fin.isValue, one_ne_zero, ↓reduceIte]
      split_ifs
      · simp [Complex.mul_re]
      · simp [Complex.mul_im]
  have hprod : ∏ r : Fin (2 * g), scaleFn r = ((c : ℝ)⁻¹) ^ g := by
    rw [← finProdFinEquiv.prod_comp]
    simp only [scaleFn, Equiv.symm_apply_apply, Fintype.prod_prod_type, Fin.prod_univ_two,
      Fin.isValue, ↓reduceIte, one_ne_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      one_pow, one_mul]
  have hs : 0 ≤ ((c : ℝ)⁻¹) ^ g := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg c)) g
  simp only [periodCovolume, periodDet, hmat, Matrix.det_mul, Matrix.det_diagonal, hprod, abs_mul,
    abs_of_nonneg hs]
/-- **Conductor Jump**: order $\mathcal{O}_c$ shifts $h_F$ by $+\frac{g}{2}\log c \ne 0$. -/
theorem CMPeriodLattice.faltingsHeight_dualOrderSuperlattice {g c : ℕ} (hc : 2 ≤ c) (L :
    CMPeriodLattice g) (hL : L.IsFullRank) : (L.dualOrderSuperlattice c).faltingsHeight =
    L.faltingsHeight + ((g : ℝ) / 2) * Real.log c ∧ (L.dualOrderSuperlattice c).faltingsHeight ≠
    L.faltingsHeight := by
  rcases hL with ⟨hg, hcov, _⟩
  have hcR : (1 : ℝ) < c := by exact_mod_cast hc
  have hc_pos : (0 : ℝ) < c := by linarith
  have h2pi : (0 : ℝ) < (2 * Real.pi) ^ g := by positivity
  have hinv_pos : (0 : ℝ) < ((c : ℝ)⁻¹) ^ g := pow_pos (inv_pos.mpr hc_pos) g
  have hshift : (L.dualOrderSuperlattice c).faltingsHeight = L.faltingsHeight + ((g : ℝ) / 2) *
    Real.log c := by
    rw [faltingsHeight, faltingsHeight, periodCovolume_dualOrderSuperlattice, mul_div_assoc,
      Real.log_mul hinv_pos.ne' (div_pos hcov h2pi).ne', Real.log_pow, Real.log_inv]
    ring
  have hlog_pos : 0 < ((g : ℝ) / 2) * Real.log c :=
    mul_pos (div_pos (Nat.cast_pos.mpr hg) zero_lt_two) (Real.log_pos hcR)
  exact ⟨hshift, by linarith⟩
/-- Explicit $g = 2, c = 2$ counterexample on `cyclotomic5PeriodLattice` ($+\log 2 \ne 0$). -/
theorem cyclotomic5_nonmaximal_order_height_ne : (cyclotomic5PeriodLattice.dualOrderSuperlattice
    2).faltingsHeight = cyclotomic5PeriodLattice.faltingsHeight + Real.log 2 ∧
    (cyclotomic5PeriodLattice.dualOrderSuperlattice 2).faltingsHeight ≠
    cyclotomic5PeriodLattice.faltingsHeight := by
  have h := cyclotomic5PeriodLattice.faltingsHeight_dualOrderSuperlattice
    (le_refl 2) isFullRank_cyclotomic5PeriodLattice
  exact ⟨by linarith [h.1], h.2⟩
/-- Coset-type image of an additive CM type `Φ` in `Multiplicative G ⧸ trivialSubgroup`. -/
def abelianCosetType {G : Type*} [AddCommGroup G] (Φ : Finset G) :
    Finset (Multiplicative G ⧸ ReflexLog.trivialSubgroup (Multiplicative G)) :=
  Φ.map ⟨fun x ↦ QuotientGroup.mk (Multiplicative.ofAdd x),
    fun _ _ h ↦ Multiplicative.ofAdd.injective (inv_mul_eq_one.mp (QuotientGroup.eq.mp h))⟩
/-- Membership in `ReflexLog.cosetLift` of `abelianCosetType Φ` reduces to `m.toAdd ∈ Φ`. -/
@[scoped simp] theorem mem_cosetLift_abelianCosetType {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (Φ : Finset G) (m : Multiplicative G) :
    m ∈ ReflexLog.cosetLift (ReflexLog.trivialSubgroup (Multiplicative G)) (abelianCosetType Φ) ↔
      Multiplicative.toAdd m ∈ Φ := by
  simp only [ReflexLog.mem_cosetLift_iff, abelianCosetType, Finset.mem_map]
  refine ⟨?_, fun hm ↦ ⟨Multiplicative.toAdd m, hm, rfl⟩⟩
  rintro ⟨x, hx, heq⟩
  exact (Multiplicative.ofAdd.injective (inv_mul_eq_one.mp (QuotientGroup.eq.mp heq))).symm ▸ hx
/-- Every additive CM type `(G, c, Φ)` induces a Galois `ReflexLog.IsCMCosetType`. -/
theorem isCMCosetType_abelianCosetType {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {c : G} {Φ : Finset G} (hc : IsCMInvolution c) (hΦ : IsCMType c Φ) :
    ReflexLog.IsCMCosetType (Multiplicative.ofAdd c)
      (ReflexLog.trivialSubgroup (Multiplicative G)) (abelianCosetType Φ) := by
  have hc_cent : ReflexLog.IsCentralInvolution (Multiplicative.ofAdd c) :=
    ⟨by rw [← ofAdd_add, hc.1, ofAdd_zero], fun h ↦ hc.2 (Multiplicative.ofAdd.injective h),
      fun g ↦ mul_comm _ g⟩
  refine ReflexLog.isCMCosetType_of_cosetLift_compl
    ⟨hc_cent, fun h ↦ hc.2 (Multiplicative.ofAdd.injective h)⟩ fun m ↦ ?_
  rw [mem_cosetLift_abelianCosetType, mem_cosetLift_abelianCosetType, toAdd_mul, toAdd_ofAdd,
    add_comm c]
  exact hΦ (Multiplicative.toAdd m)
/-- **Abelian–Galois Colmez Kernel Compatibility**: `ReflexLog.cmKernel` on `Multiplicative G`
evaluates to `(2 * cmOverlap Φ x - |Φ|) / (4 * |Φ|)`. -/
theorem cmKernel_abelianCosetType_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {c : G} {Φ : Finset G} (hc : IsCMInvolution c) (hΦ : IsCMType c Φ) (x : G) :
    ReflexLog.cmKernel (ReflexLog.trivialSubgroup (Multiplicative G)) (abelianCosetType Φ)
      (Multiplicative.ofAdd x) =
      (2 * (cmOverlap Φ x : ℝ) - (Φ.card : ℝ)) / (4 * (Φ.card : ℝ)) := by
  let S := ReflexLog.cosetLift (ReflexLog.trivialSubgroup (Multiplicative G)) (abelianCosetType Φ)
  have hg_pos : (Φ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos_of_isCMType hc hΦ).ne'
  have hcomm : ∀ z u : Multiplicative G, z * u * z⁻¹ = u := fun z u ↦ by
    rw [mul_comm z u, mul_assoc, mul_inv_cancel, mul_one]
  have hker : ReflexLog.cmKernel (ReflexLog.trivialSubgroup (Multiplicative G))
      (abelianCosetType Φ) (Multiplicative.ofAdd x) =
      ((Fintype.card (Multiplicative G) : ℝ) ^ 2)⁻¹ *
        ((Fintype.card (Multiplicative G) : ℝ) * ∑ m : Multiplicative G,
          ReflexLog.centeredIndicator S m *
            ReflexLog.centeredIndicator S (m * Multiplicative.ofAdd x)) := by
    change ReflexLog.colmezKernel S (Multiplicative.ofAdd x) = _
    rw [ReflexLog.colmezKernel_eq_double_sum]
    simp only [hcomm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum : (∑ m : Multiplicative G, ReflexLog.centeredIndicator S m *
      ReflexLog.centeredIndicator S (m * Multiplicative.ofAdd x)) =
      ∑ y ∈ Finset.univ, (if y ∈ Φ then (1 / 2 : ℝ) else -(1 / 2)) *
        (if y + x ∈ Φ then (1 / 2 : ℝ) else -(1 / 2)) :=
    Fintype.sum_equiv Multiplicative.toAdd _ _ fun m ↦ by
      change (if m ∈ S then (1 / 2 : ℝ) else -(1 / 2)) *
          (if m * Multiplicative.ofAdd x ∈ S then (1 / 2 : ℝ) else -(1 / 2)) = _
      simp only [S, mem_cosetLift_abelianCosetType, toAdd_mul, toAdd_ofAdd]
  rcases cmType_partition hc hΦ with ⟨hdisj, hunion⟩
  have h1 : ∀ y ∈ Φ, (if y ∈ Φ then (1 / 2 : ℝ) else -(1 / 2)) *
      (if y + x ∈ Φ then (1 / 2 : ℝ) else -(1 / 2)) =
      (1 / 2 : ℝ) * (if y + x ∈ Φ then (1 : ℝ) else 0) - 1 / 4 := fun y hy ↦ by
    simp only [hy, ↓reduceIte]
    by_cases hyx : y + x ∈ Φ
    · simp only [hyx, ↓reduceIte]
      norm_num
    · simp only [hyx, ↓reduceIte]
      norm_num
  have h2 : ∀ y ∈ Φ, (if y + c ∈ Φ then (1 / 2 : ℝ) else -(1 / 2)) *
      (if y + c + x ∈ Φ then (1 / 2 : ℝ) else -(1 / 2)) =
      (1 / 2 : ℝ) * (if y + x ∈ Φ then (1 : ℝ) else 0) - 1 / 4 := fun y hy ↦ by
    have hny : y + c ∉ Φ := fun h ↦ (hΦ y).mp h hy
    rw [add_right_comm y c x]
    by_cases hyx : y + x ∈ Φ
    · have hnyx : y + x + c ∉ Φ := fun h ↦ (hΦ (y + x)).mp h hyx
      simp only [hny, hyx, hnyx, ↓reduceIte]
      norm_num
    · have hyxc : y + x + c ∈ Φ := (hΦ (y + x)).mpr hyx
      simp only [hny, hyx, hyxc, ↓reduceIte]
      norm_num
  have hsplit : (∑ y ∈ Finset.univ, (if y ∈ Φ then (1 / 2 : ℝ) else -(1 / 2)) *
      (if y + x ∈ Φ then (1 / 2 : ℝ) else -(1 / 2))) =
      2 * ∑ y ∈ Φ, ((1 / 2 : ℝ) * (if y + x ∈ Φ then (1 : ℝ) else 0) - 1 / 4) := by
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_map]
    change (∑ y ∈ Φ, (if y ∈ Φ then (1 / 2 : ℝ) else -(1 / 2)) *
        (if y + x ∈ Φ then (1 / 2 : ℝ) else -(1 / 2))) +
      (∑ y ∈ Φ, (if y + c ∈ Φ then (1 / 2 : ℝ) else -(1 / 2)) *
        (if y + c + x ∈ Φ then (1 / 2 : ℝ) else -(1 / 2))) = _
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← two_mul]
  rw [hker, Fintype.card_congr Multiplicative.toAdd, card_eq_two_mul_card_of_isCMType hc hΦ,
    hsum, hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    nsmul_eq_mul]
  unfold cmOverlap
  push_cast
  field_simp [hg_pos]
  ring

end NumberTheory.Transcendental.ColmezPeriod
