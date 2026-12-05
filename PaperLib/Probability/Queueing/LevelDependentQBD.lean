module

public import PaperLib.Probability.Queueing.QuasiBirthDeath

/-!
# Level-Dependent Quasi-Birth-and-Death Processes and UL-Type RG-Factorization

Algebraic and structural theory of continuous-time level-dependent quasi-birth-and-death (LD-QBD)
processes on $\mathbb{N} \times \Phi$ following Li (2010, Ch. 3) and Ramaswami–Taylor (1996):
level-dependent block-tridiagonal generators (`ProbabilityTheory.ldQbdGen`), row-sum
conservativity (`ProbabilityTheory.hasSum_ldQbdGen_right_of_conservative`), level-collapsed
generators and mean drift rates (`ProbabilityTheory.ldQbdLevelGen`,
`ProbabilityTheory.ldQbdUpwardDrift`, `ProbabilityTheory.ldQbdDownwardDrift`), nonlinear
level-dependent $R$- and $G$-matrix recurrences (`ProbabilityTheory.IsLdQbdRSeq`,
`ProbabilityTheory.IsLdQbdGSeq`), level-dependent $R$--$U$--$G$ duality, exact blockwise UL-type
RG-factorization $Q = (I - R_U) U_D (I - G_L)$ (`ProbabilityTheory.ldQbd_ul_factorization_block`),
ordered block products $X_k^{(l)}$ and $Y_k^{(l)}$, explicit finite-sum RG-inverse blocks
$V_{m, n}$ (`ProbabilityTheory.ldQbdInvBlock`), and exact matrix-product global stationary balance
(`ProbabilityTheory.hasSum_ldQbdMatProdVec_mul_ldQbdGen`).
-/

public section

namespace ProbabilityTheory
open Filter Finset Matrix Topology

section LdQbdGenerator
variable {Φ : Type*} (A_down A_diag A_up : ℕ → Matrix Φ Φ ℝ)

/-- Continuous-time level-dependent QBD generator kernel $Q$ on $\mathbb{N} \times \Phi$. -/
def ldQbdGen (x y : ℕ × Φ) : ℝ :=
  if y.1 = x.1 + 1 then A_up x.1 x.2 y.2 else if x.1 = y.1 then A_diag x.1 x.2 y.2
  else if x.1 = y.1 + 1 then A_down x.1 x.2 y.2 else 0

lemma ldQbdGen_def (x y : ℕ × Φ) : ldQbdGen A_down A_diag A_up x y =
    if y.1 = x.1 + 1 then A_up x.1 x.2 y.2 else if x.1 = y.1 then A_diag x.1 x.2 y.2
    else if x.1 = y.1 + 1 then A_down x.1 x.2 y.2 else 0 := by rw [ldQbdGen]

@[simp, grind =] lemma ldQbdGen_diag (n : ℕ) (i j : Φ) :
    ldQbdGen A_down A_diag A_up (n, i) (n, j) = A_diag n i j := by
  simp only [ldQbdGen_def, show n ≠ n + 1 by omega, ↓reduceIte]

lemma ldQbdGen_zero_zero (i j : Φ) : ldQbdGen A_down A_diag A_up (0, i) (0, j) = A_diag 0 i j :=
  ldQbdGen_diag A_down A_diag A_up 0 i j

lemma ldQbdGen_succ_succ (n : ℕ) (i j : Φ) :
    ldQbdGen A_down A_diag A_up (n + 1, i) (n + 1, j) = A_diag (n + 1) i j :=
  ldQbdGen_diag A_down A_diag A_up (n + 1) i j

@[simp, grind =] lemma ldQbdGen_up (n : ℕ) (i j : Φ) :
    ldQbdGen A_down A_diag A_up (n, i) (n + 1, j) = A_up n i j := by
  simp only [ldQbdGen_def, ↓reduceIte]

@[simp, grind =] lemma ldQbdGen_down (n : ℕ) (i j : Φ) :
    ldQbdGen A_down A_diag A_up (n + 1, i) (n, j) = A_down (n + 1) i j := by
  simp only [ldQbdGen_def, show n ≠ n + 1 + 1 by omega, show n + 1 ≠ n by omega, ↓reduceIte]

@[grind =] lemma ldQbdGen_zero_of_abs_gt_one {n m : ℕ} (hnm : 1 < |(n : ℤ) - (m : ℤ)|) (i j : Φ) :
    ldQbdGen A_down A_diag A_up (n, i) (m, j) = 0 := by
  rw [lt_abs] at hnm; simp only [ldQbdGen_def, show m ≠ n + 1 by omega, show n ≠ m by omega,
    show n ≠ m + 1 by omega, ↓reduceIte]

/-- Level-independent block sequences specialize `ldQbdGen` to `ProbabilityTheory.qbdGen`. -/
theorem ldQbdGen_const_eq_qbdGen (A₀ A₁ A₂ : Matrix Φ Φ ℝ) (x y : ℕ × Φ) :
    ldQbdGen (fun _ ↦ A₂) (fun _ ↦ A₁) (fun _ ↦ A₀) x y = qbdGen A₁ A₀ A₁ A₂ x y := by
  rcases x with ⟨n, i⟩; rcases y with ⟨m, j⟩; rw [ldQbdGen_def, qbdGen_def]
  split_ifs <;> first | rfl | omega

/-- Off-diagonal nonnegativity of `ProbabilityTheory.ldQbdGen`. -/
theorem ldQbdGen_nonneg_of_ne {A_down A_diag A_up : ℕ → Matrix Φ Φ ℝ}
    (hdiag : ∀ k i j, i ≠ j → 0 ≤ A_diag k i j) (hup : ∀ k i j, 0 ≤ A_up k i j)
    (hdown : ∀ k i j, 0 ≤ A_down (k + 1) i j) {x y : ℕ × Φ} (hxy : x ≠ y) :
    0 ≤ ldQbdGen A_down A_diag A_up x y := by
  rcases x with ⟨n, i⟩; rcases y with ⟨m, j⟩; rw [ldQbdGen_def]
  split_ifs with h1 h2 h3
  · exact hup n i j
  · exact hdiag n i j fun hij ↦ hxy (by cases h2; cases hij; rfl)
  · subst h3; exact hdown m i j
  · exact le_rfl

private lemma hasSum_prod_levels [Fintype Φ] (f : ℕ × Φ → ℝ) (ls : Finset ℕ)
    (hf : ∀ x : ℕ × Φ, x.1 ∉ ls → f x = 0) : HasSum f (∑ m ∈ ls, ∑ j : Φ, f (m, j)) := by
  classical
  have hs := hasSum_sum_of_ne_finset_zero (L := .unconditional _)
    (s := ls ×ˢ (univ : Finset Φ)) fun x hx ↦ hf x fun hm ↦ hx (mem_product.mpr ⟨hm, mem_univ _⟩)
  rwa [sum_product] at hs

/-- Row sum of `ProbabilityTheory.ldQbdGen` from boundary level `0`. -/
theorem hasSum_ldQbdGen_right_zero [Fintype Φ] (i : Φ) :
    HasSum (ldQbdGen A_down A_diag A_up (0, i)) (((A_diag 0 + A_up 0) *ᵥ (1 : Φ → ℝ)) i) := by
  have hs := hasSum_prod_levels (ldQbdGen A_down A_diag A_up (0, i)) {0, 1} fun y hy ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hy
    exact ldQbdGen_zero_of_abs_gt_one A_down A_diag A_up (lt_abs.mpr (by omega)) i y.2
  rw [sum_pair (by omega)] at hs
  simpa only [ldQbdGen_diag, ldQbdGen_up, mulVec, dotProduct, Matrix.add_apply, Pi.one_apply,
    mul_one, sum_add_distrib] using hs

/-- Row sum of `ProbabilityTheory.ldQbdGen` from an interior level `n + 1`. -/
theorem hasSum_ldQbdGen_right_succ [Fintype Φ] (n : ℕ) (i : Φ) :
    HasSum (ldQbdGen A_down A_diag A_up (n + 1, i))
      (((A_down (n + 1) + A_diag (n + 1) + A_up (n + 1)) *ᵥ (1 : Φ → ℝ)) i) := by
  have hs := hasSum_prod_levels (ldQbdGen A_down A_diag A_up (n + 1, i)) {n, n + 1, n + 2}
    fun y hy ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hy
      exact ldQbdGen_zero_of_abs_gt_one A_down A_diag A_up (lt_abs.mpr (by omega)) i y.2
  rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; omega),
    sum_pair (by omega), ← add_assoc] at hs
  simpa only [ldQbdGen_down, ldQbdGen_diag, ldQbdGen_up, mulVec, dotProduct, Matrix.add_apply,
    Pi.one_apply, mul_one, sum_add_distrib] using hs

/-- **Row-Sum Conservativity**: vanishing boundary and interior row sums imply every row of
`ldQbdGen` sums to $0$. -/
theorem hasSum_ldQbdGen_right_of_conservative [Fintype Φ]
    {A_down A_diag A_up : ℕ → Matrix Φ Φ ℝ} (h0 : (A_diag 0 + A_up 0) *ᵥ (1 : Φ → ℝ) = 0)
    (hk : ∀ k : ℕ, (A_down (k + 1) + A_diag (k + 1) + A_up (k + 1)) *ᵥ (1 : Φ → ℝ) = 0)
    (x : ℕ × Φ) : HasSum (ldQbdGen A_down A_diag A_up x) 0 := by
  rcases x with ⟨_ | n, i⟩
  · simpa only [h0, Pi.zero_apply] using hasSum_ldQbdGen_right_zero A_down A_diag A_up i
  · simpa only [hk n, Pi.zero_apply] using hasSum_ldQbdGen_right_succ A_down A_diag A_up n i
end LdQbdGenerator

section LdQbdLevelAndDrift
variable {Φ : Type*} (A_down A_diag A_up : ℕ → Matrix Φ Φ ℝ)

/-- Level-collapsed generator $A_k = A_{\mathrm{down}}(k) + A_{\mathrm{diag}}(k) +
A_{\mathrm{up}}(k)$ for $k \ge 1$ and $A_0 = A_{\mathrm{diag}}(0) + A_{\mathrm{up}}(0)$ at $0$. -/
def ldQbdLevelGen (k : ℕ) : Matrix Φ Φ ℝ :=
  if k = 0 then A_diag 0 + A_up 0 else A_down k + A_diag k + A_up k

lemma ldQbdLevelGen_def (k : ℕ) : ldQbdLevelGen A_down A_diag A_up k =
    if k = 0 then A_diag 0 + A_up 0 else A_down k + A_diag k + A_up k := by rw [ldQbdLevelGen]

@[simp, grind =] lemma ldQbdLevelGen_zero :
    ldQbdLevelGen A_down A_diag A_up 0 = A_diag 0 + A_up 0 := by simp [ldQbdLevelGen_def]

@[simp, grind =] lemma ldQbdLevelGen_succ (k : ℕ) : ldQbdLevelGen A_down A_diag A_up (k + 1) =
    A_down (k + 1) + A_diag (k + 1) + A_up (k + 1) := by simp [ldQbdLevelGen_def]

/-- Mean upward level drift rate $(\beta A_{\mathrm{up}}(k)) \cdot \mathbf{1}$ at level $k$. -/
def ldQbdUpwardDrift [Fintype Φ] (A_up : ℕ → Matrix Φ Φ ℝ) (β : Φ → ℝ) (k : ℕ) : ℝ :=
  (β ᵥ* A_up k) ⬝ᵥ (1 : Φ → ℝ)

lemma ldQbdUpwardDrift_def [Fintype Φ] (A_up : ℕ → Matrix Φ Φ ℝ) (β : Φ → ℝ) (k : ℕ) :
    ldQbdUpwardDrift A_up β k = (β ᵥ* A_up k) ⬝ᵥ (1 : Φ → ℝ) := by rw [ldQbdUpwardDrift]

/-- Mean downward level drift rate $(\beta A_{\mathrm{down}}(k)) \cdot \mathbf{1}$ at level $k$. -/
def ldQbdDownwardDrift [Fintype Φ] (A_down : ℕ → Matrix Φ Φ ℝ) (β : Φ → ℝ) (k : ℕ) : ℝ :=
  (β ᵥ* A_down k) ⬝ᵥ (1 : Φ → ℝ)

lemma ldQbdDownwardDrift_def [Fintype Φ] (A_down : ℕ → Matrix Φ Φ ℝ) (β : Φ → ℝ) (k : ℕ) :
    ldQbdDownwardDrift A_down β k = (β ᵥ* A_down k) ⬝ᵥ (1 : Φ → ℝ) := by rw [ldQbdDownwardDrift]

/-- Conservativity of `ProbabilityTheory.ldQbdLevelGen` at every level $k$. -/
theorem ldQbdLevelGen_mulVec_one_eq_zero [Fintype Φ] {A_down A_diag A_up : ℕ → Matrix Φ Φ ℝ}
    (h0 : (A_diag 0 + A_up 0) *ᵥ (1 : Φ → ℝ) = 0)
    (hk : ∀ k : ℕ, (A_down (k + 1) + A_diag (k + 1) + A_up (k + 1)) *ᵥ (1 : Φ → ℝ) = 0)
    (k : ℕ) : ldQbdLevelGen A_down A_diag A_up k *ᵥ (1 : Φ → ℝ) = 0 := by
  cases k with | zero => exact h0 | succ k => exact hk k

/-- Row-sum inner-product form of `ProbabilityTheory.ldQbdUpwardDrift`. -/
theorem ldQbdUpwardDrift_eq_dotProduct_mulVec [Fintype Φ] (A_up : ℕ → Matrix Φ Φ ℝ) (β : Φ → ℝ)
    (k : ℕ) : ldQbdUpwardDrift A_up β k = β ⬝ᵥ (A_up k *ᵥ (1 : Φ → ℝ)) :=
  (Matrix.dotProduct_mulVec β (A_up k) (1 : Φ → ℝ)).symm

/-- Row-sum inner-product form of `ProbabilityTheory.ldQbdDownwardDrift`. -/
theorem ldQbdDownwardDrift_eq_dotProduct_mulVec [Fintype Φ] (A_down : ℕ → Matrix Φ Φ ℝ) (β : Φ → ℝ)
    (k : ℕ) : ldQbdDownwardDrift A_down β k = β ⬝ᵥ (A_down k *ᵥ (1 : Φ → ℝ)) :=
  (Matrix.dotProduct_mulVec β (A_down k) (1 : Φ → ℝ)).symm

/-- Constant row sum $A_{\mathrm{up}}(k)\mathbf{1} = \lambda \mathbf{1}$ with
$\beta \cdot \mathbf{1} = 1$ gives upward drift $\lambda$. -/
theorem ldQbdUpwardDrift_eq_const_of_rowSum [Fintype Φ] {A_up : ℕ → Matrix Φ Φ ℝ} {β : Φ → ℝ}
    {k : ℕ} {lam : ℝ} (hrow : A_up k *ᵥ (1 : Φ → ℝ) = lam • (1 : Φ → ℝ))
    (hβ : β ⬝ᵥ (1 : Φ → ℝ) = 1) : ldQbdUpwardDrift A_up β k = lam := by
  rw [ldQbdUpwardDrift_eq_dotProduct_mulVec, hrow, dotProduct_smul, hβ, smul_eq_mul, mul_one]

/-- Constant row sum $A_{\mathrm{down}}(k)\mathbf{1} = \mu \mathbf{1}$ with
$\beta \cdot \mathbf{1} = 1$ gives downward drift $\mu$. -/
theorem ldQbdDownwardDrift_eq_const_of_rowSum [Fintype Φ] {A_down : ℕ → Matrix Φ Φ ℝ} {β : Φ → ℝ}
    {k : ℕ} {mu : ℝ} (hrow : A_down k *ᵥ (1 : Φ → ℝ) = mu • (1 : Φ → ℝ))
    (hβ : β ⬝ᵥ (1 : Φ → ℝ) = 1) : ldQbdDownwardDrift A_down β k = mu := by
  rw [ldQbdDownwardDrift_eq_dotProduct_mulVec, hrow, dotProduct_smul, hβ, smul_eq_mul, mul_one]

/-- Pointwise comparison of upward and downward level drift rates against $\beta \ge 0$. -/
theorem ldQbdUpwardDrift_le_ldQbdDownwardDrift [Fintype Φ] {A_down A_up : ℕ → Matrix Φ Φ ℝ}
    {β : Φ → ℝ} {k : ℕ} (hβ : ∀ i : Φ, 0 ≤ β i)
    (hrow : ∀ i : Φ, (A_up k *ᵥ (1 : Φ → ℝ)) i ≤ (A_down k *ᵥ (1 : Φ → ℝ)) i) :
    ldQbdUpwardDrift A_up β k ≤ ldQbdDownwardDrift A_down β k := by
  rw [ldQbdUpwardDrift_eq_dotProduct_mulVec, ldQbdDownwardDrift_eq_dotProduct_mulVec]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow i) (hβ i)

/-- Strict drift comparison when upward and downward blocks have constant row sums $\lambda < \mu$
and $\beta \cdot \mathbf{1} = 1$. -/
theorem ldQbdUpwardDrift_lt_ldQbdDownwardDrift_of_rowSum [Fintype Φ]
    {A_down A_up : ℕ → Matrix Φ Φ ℝ} {β : Φ → ℝ} {k : ℕ} {lam mu : ℝ}
    (hup : A_up k *ᵥ (1 : Φ → ℝ) = lam • (1 : Φ → ℝ))
    (hdown : A_down k *ᵥ (1 : Φ → ℝ) = mu • (1 : Φ → ℝ))
    (hβ : β ⬝ᵥ (1 : Φ → ℝ) = 1) (hlt : lam < mu) :
    ldQbdUpwardDrift A_up β k < ldQbdDownwardDrift A_down β k := by
  rwa [ldQbdUpwardDrift_eq_const_of_rowSum hup hβ, ldQbdDownwardDrift_eq_const_of_rowSum hdown hβ]

/-- Drift balance $\beta A_{\mathrm{down}}(k+1)\mathbf{1} + \beta A_{\mathrm{diag}}(k+1)\mathbf{1}
+ \beta A_{\mathrm{up}}(k+1)\mathbf{1} = 0$ when $\beta A_{k+1} = 0$. -/
theorem ldQbdDownwardDrift_add_diag_add_upwardDrift_eq_zero [Fintype Φ]
    {A_down A_diag A_up : ℕ → Matrix Φ Φ ℝ} {β : Φ → ℝ} {k : ℕ}
    (hstat : β ᵥ* ldQbdLevelGen A_down A_diag A_up (k + 1) = 0) :
    ldQbdDownwardDrift A_down β (k + 1) + (β ᵥ* A_diag (k + 1)) ⬝ᵥ (1 : Φ → ℝ) +
      ldQbdUpwardDrift A_up β (k + 1) = 0 := by
  simpa only [ldQbdLevelGen_succ, vecMul_add, add_dotProduct, zero_dotProduct,
    ldQbdDownwardDrift_def, ldQbdUpwardDrift_def] using
    congr_arg (fun v : Φ → ℝ ↦ v ⬝ᵥ (1 : Φ → ℝ)) hstat
end LdQbdLevelAndDrift

section LdQbdRgFactorization
variable {Φ : Type*}

section RgEquations
variable [Fintype Φ]

/-- Nonlinear matrix sequence equation $A_{\mathrm{up}}(k) + R_k A_{\mathrm{diag}}(k + 1) +
R_k R_{k+1} A_{\mathrm{down}}(k + 2) = 0$ for the level-dependent rate sequence $(R_k)_{k \ge 0}$.
-/
def IsLdQbdRSeq (A_down A_diag A_up R : ℕ → Matrix Φ Φ ℝ) : Prop :=
  ∀ k : ℕ, A_up k + R k * A_diag (k + 1) + R k * R (k + 1) * A_down (k + 2) = 0

@[simp, grind =] lemma isLdQbdRSeq_iff {A_down A_diag A_up R : ℕ → Matrix Φ Φ ℝ} :
    IsLdQbdRSeq A_down A_diag A_up R ↔ ∀ k : ℕ,
      A_up k + R k * A_diag (k + 1) + R k * R (k + 1) * A_down (k + 2) = 0 := by rw [IsLdQbdRSeq]

/-- Nonlinear matrix sequence equation $A_{\mathrm{up}}(k + 1) G_{k+2} G_{k+1} +
A_{\mathrm{diag}}(k + 1) G_{k+1} + A_{\mathrm{down}}(k + 1) = 0$ for the level-dependent
first-passage sequence $(G_m)_{m \ge 1}$. -/
def IsLdQbdGSeq (A_down A_diag A_up G : ℕ → Matrix Φ Φ ℝ) : Prop :=
  ∀ k : ℕ,
    A_up (k + 1) * G (k + 2) * G (k + 1) + A_diag (k + 1) * G (k + 1) + A_down (k + 1) = 0

@[simp, grind =] lemma isLdQbdGSeq_iff {A_down A_diag A_up G : ℕ → Matrix Φ Φ ℝ} :
    IsLdQbdGSeq A_down A_diag A_up G ↔ ∀ k : ℕ, A_up (k + 1) * G (k + 2) * G (k + 1) +
      A_diag (k + 1) * G (k + 1) + A_down (k + 1) = 0 := by rw [IsLdQbdGSeq]

/-- Level-dependent auxiliary censored generator $U_k = A_{\mathrm{diag}}(k) +
R_k A_{\mathrm{down}}(k + 1)$ determined by $(R_k)_{k \ge 0}$. -/
def ldQbdAuxUOfR (A_diag A_down R : ℕ → Matrix Φ Φ ℝ) (k : ℕ) : Matrix Φ Φ ℝ :=
  A_diag k + R k * A_down (k + 1)

@[simp, grind =] lemma ldQbdAuxUOfR_def (A_diag A_down R : ℕ → Matrix Φ Φ ℝ) (k : ℕ) :
    ldQbdAuxUOfR A_diag A_down R k = A_diag k + R k * A_down (k + 1) := by rw [ldQbdAuxUOfR]

/-- Level-dependent auxiliary censored generator $U_k = A_{\mathrm{diag}}(k) +
A_{\mathrm{up}}(k) G_{k+1}$ determined by $(G_m)_{m \ge 1}$. -/
def ldQbdAuxUOfG (A_diag A_up G : ℕ → Matrix Φ Φ ℝ) (k : ℕ) : Matrix Φ Φ ℝ :=
  A_diag k + A_up k * G (k + 1)

@[simp, grind =] lemma ldQbdAuxUOfG_def (A_diag A_up G : ℕ → Matrix Φ Φ ℝ) (k : ℕ) :
    ldQbdAuxUOfG A_diag A_up G k = A_diag k + A_up k * G (k + 1) := by rw [ldQbdAuxUOfG]

/-- Constant sequences reduce `IsLdQbdRSeq` to `ProbabilityTheory.IsRateMatrix`. -/
theorem isLdQbdRSeq_const_iff [DecidableEq Φ] (A₀ A₁ A₂ R : Matrix Φ Φ ℝ) :
    IsLdQbdRSeq (fun _ ↦ A₂) (fun _ ↦ A₁) (fun _ ↦ A₀) (fun _ ↦ R) ↔ IsRateMatrix A₀ A₁ A₂ R := by
  rw [isLdQbdRSeq_iff, isRateMatrix_iff]; simp only [sq, forall_const]

/-- Constant sequences reduce `IsLdQbdGSeq` to `ProbabilityTheory.IsDualMatrixG`. -/
theorem isLdQbdGSeq_const_iff [DecidableEq Φ] (A₀ A₁ A₂ G : Matrix Φ Φ ℝ) :
    IsLdQbdGSeq (fun _ ↦ A₂) (fun _ ↦ A₁) (fun _ ↦ A₀) (fun _ ↦ G) ↔
      IsDualMatrixG A₀ A₁ A₂ G := by
  rw [isLdQbdGSeq_iff, isDualMatrixG_iff]
  simp only [sq, Matrix.mul_assoc, forall_const]; constructor <;> intro h <;> rw [← h] <;> abel

/-- Factored rate-sequence identity $A_{\mathrm{up}}(k) + R_k U_{k+1} = 0$. -/
theorem IsLdQbdRSeq.add_mul_ldQbdAuxUOfR {A_down A_diag A_up R : ℕ → Matrix Φ Φ ℝ}
    (hR : IsLdQbdRSeq A_down A_diag A_up R) (k : ℕ) :
    A_up k + R k * ldQbdAuxUOfR A_diag A_down R (k + 1) = 0 := by
  rw [ldQbdAuxUOfR_def, Matrix.mul_add, ← Matrix.mul_assoc, ← add_assoc]; exact hR k

/-- Explicit formula $R_k = A_{\mathrm{up}}(k) W$ whenever $(-U_{k+1}) W = I$. -/
theorem IsLdQbdRSeq.eq_mul_of_neg_ldQbdAuxUOfR_mul_eq_one [DecidableEq Φ]
    {A_down A_diag A_up R : ℕ → Matrix Φ Φ ℝ} (hR : IsLdQbdRSeq A_down A_diag A_up R)
    {k : ℕ} {W : Matrix Φ Φ ℝ} (hW : (-ldQbdAuxUOfR A_diag A_down R (k + 1)) * W = 1) :
    R k = A_up k * W := by
  have h1 : R k * (-ldQbdAuxUOfR A_diag A_down R (k + 1)) = A_up k := by
    rw [Matrix.mul_neg]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hR.add_mul_ldQbdAuxUOfR k)
  calc R k = R k * ((-ldQbdAuxUOfR A_diag A_down R (k + 1)) * W) := by rw [hW, Matrix.mul_one]
    _ = A_up k * W := by rw [← Matrix.mul_assoc, h1]

/-- Factored first-passage identity $U_{k+1} G_{k+1} + A_{\mathrm{down}}(k + 1) = 0$. -/
theorem IsLdQbdGSeq.ldQbdAuxUOfG_mul_add {A_down A_diag A_up G : ℕ → Matrix Φ Φ ℝ}
    (hG : IsLdQbdGSeq A_down A_diag A_up G) (k : ℕ) :
    ldQbdAuxUOfG A_diag A_up G (k + 1) * G (k + 1) + A_down (k + 1) = 0 := by
  rw [ldQbdAuxUOfG_def, Matrix.add_mul, add_comm (A_diag (k + 1) * _)]; exact hG k

/-- Explicit formula $G_{k+1} = W A_{\mathrm{down}}(k + 1)$ whenever $W (-U_{k+1}) = I$. -/
theorem IsLdQbdGSeq.eq_mul_of_mul_neg_ldQbdAuxUOfG_eq_one [DecidableEq Φ]
    {A_down A_diag A_up G : ℕ → Matrix Φ Φ ℝ} (hG : IsLdQbdGSeq A_down A_diag A_up G)
    {k : ℕ} {W : Matrix Φ Φ ℝ} (hW : W * (-ldQbdAuxUOfG A_diag A_up G (k + 1)) = 1) :
    G (k + 1) = W * A_down (k + 1) := by
  have h1 : (-ldQbdAuxUOfG A_diag A_up G (k + 1)) * G (k + 1) = A_down (k + 1) := by
    rw [Matrix.neg_mul]; exact neg_eq_iff_add_eq_zero.mpr (hG.ldQbdAuxUOfG_mul_add k)
  calc G (k + 1) = (W * (-ldQbdAuxUOfG A_diag A_up G (k + 1))) * G (k + 1) := by
          rw [hW, Matrix.one_mul]
    _ = W * A_down (k + 1) := by rw [Matrix.mul_assoc, h1]

/-- **Level-Dependent $G \to R$ Duality Bridge**: from `IsLdQbdGSeq` and left inverses $W_{k+1}$
of $-U_{G, k+1}$, $R_k = A_{\mathrm{up}}(k) W_{k+1}$ satisfies $U_{R, k} = U_{G, k}$ and
`IsLdQbdRSeq`. -/
theorem isLdQbdRSeq_of_isLdQbdGSeq [DecidableEq Φ] {A_down A_diag A_up G W : ℕ → Matrix Φ Φ ℝ}
    (hG : IsLdQbdGSeq A_down A_diag A_up G)
    (hW : ∀ k : ℕ, W (k + 1) * (-ldQbdAuxUOfG A_diag A_up G (k + 1)) = 1) :
    (∀ k : ℕ, G (k + 1) = W (k + 1) * A_down (k + 1)) ∧
      (∀ k : ℕ, ldQbdAuxUOfR A_diag A_down (fun m ↦ A_up m * W (m + 1)) k =
        ldQbdAuxUOfG A_diag A_up G k) ∧
      IsLdQbdRSeq A_down A_diag A_up (fun m ↦ A_up m * W (m + 1)) := by
  have hGW := fun k ↦ hG.eq_mul_of_mul_neg_ldQbdAuxUOfG_eq_one (hW k)
  have hU : ∀ k : ℕ, ldQbdAuxUOfR A_diag A_down (fun m ↦ A_up m * W (m + 1)) k =
      ldQbdAuxUOfG A_diag A_up G k := fun k ↦ by
    rw [ldQbdAuxUOfR_def, ldQbdAuxUOfG_def, Matrix.mul_assoc, ← hGW k]
  refine ⟨hGW, hU, isLdQbdRSeq_iff.mpr fun k ↦ ?_⟩
  have hWU : W (k + 1) * ldQbdAuxUOfG A_diag A_up G (k + 1) = -1 :=
    neg_eq_iff_eq_neg.mp (by have h := hW k; rwa [Matrix.mul_neg] at h)
  have haux : A_up k + (A_up k * W (k + 1)) *
      ldQbdAuxUOfR A_diag A_down (fun m ↦ A_up m * W (m + 1)) (k + 1) = 0 := by
    rw [hU (k + 1), Matrix.mul_assoc, hWU, Matrix.mul_neg, Matrix.mul_one, add_neg_cancel]
  simpa only [ldQbdAuxUOfR_def, Matrix.mul_add, ← Matrix.mul_assoc, add_assoc] using haux

/-- **Level-Dependent $R \to G$ Duality Bridge**: from `IsLdQbdRSeq` and right inverses $W_{k+1}$
of $-U_{R, k+1}$, $G_m = W_m A_{\mathrm{down}}(m)$ satisfies $U_{G, k+1} = U_{R, k+1}$ and
`IsLdQbdGSeq`. -/
theorem isLdQbdGSeq_of_isLdQbdRSeq [DecidableEq Φ] {A_down A_diag A_up R W : ℕ → Matrix Φ Φ ℝ}
    (hR : IsLdQbdRSeq A_down A_diag A_up R)
    (hW : ∀ k : ℕ, (-ldQbdAuxUOfR A_diag A_down R (k + 1)) * W (k + 1) = 1) :
    (∀ k : ℕ, R k = A_up k * W (k + 1)) ∧
      (∀ k : ℕ, ldQbdAuxUOfG A_diag A_up (fun m ↦ W m * A_down m) (k + 1) =
        ldQbdAuxUOfR A_diag A_down R (k + 1)) ∧
      IsLdQbdGSeq A_down A_diag A_up (fun m ↦ W m * A_down m) := by
  have hRW := fun k ↦ hR.eq_mul_of_neg_ldQbdAuxUOfR_mul_eq_one (hW k)
  have hU : ∀ k : ℕ, ldQbdAuxUOfG A_diag A_up (fun m ↦ W m * A_down m) (k + 1) =
      ldQbdAuxUOfR A_diag A_down R (k + 1) := fun k ↦ by
    rw [ldQbdAuxUOfG_def, ldQbdAuxUOfR_def, ← Matrix.mul_assoc, ← hRW (k + 1)]
  refine ⟨hRW, hU, isLdQbdGSeq_iff.mpr fun k ↦ ?_⟩
  have hUW : ldQbdAuxUOfR A_diag A_down R (k + 1) * W (k + 1) = -1 :=
    neg_eq_iff_eq_neg.mp (by have h := hW k; rwa [Matrix.neg_mul] at h)
  have haux : ldQbdAuxUOfG A_diag A_up (fun m ↦ W m * A_down m) (k + 1) *
      (W (k + 1) * A_down (k + 1)) + A_down (k + 1) = 0 := by
    rw [hU k, ← Matrix.mul_assoc, hUW, Matrix.neg_mul, Matrix.one_mul, neg_add_cancel]
  simpa only [ldQbdAuxUOfG_def, Matrix.add_mul, add_comm (A_diag (k + 1) * _)] using haux
end RgEquations

section UlFactorization

/-- Upper block-bidiagonal factor $(I - R_U)_{m, n}$ with $I$ on the diagonal and $-R_m$ on the
superdiagonal $n = m + 1$. -/
def ldQbdUpperFactor [DecidableEq Φ] (R : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) : Matrix Φ Φ ℝ :=
  if m = n then 1 else if n = m + 1 then -R m else 0

lemma ldQbdUpperFactor_def [DecidableEq Φ] (R : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) :
    ldQbdUpperFactor R m n = if m = n then 1 else if n = m + 1 then -R m else 0 := by
  rw [ldQbdUpperFactor]

@[simp, grind =] lemma ldQbdUpperFactor_diag [DecidableEq Φ] (R : ℕ → Matrix Φ Φ ℝ) (m : ℕ) :
    ldQbdUpperFactor R m m = 1 := by simp [ldQbdUpperFactor_def]

@[simp, grind =] lemma ldQbdUpperFactor_super [DecidableEq Φ] (R : ℕ → Matrix Φ Φ ℝ) (m : ℕ) :
    ldQbdUpperFactor R m (m + 1) = -R m := by
  simp only [ldQbdUpperFactor_def, show m ≠ m + 1 by omega, ↓reduceIte]

/-- Block-diagonal factor $(U_D)_{m, n} = \delta_{m, n} U_m$ in the UL-type RG-factorization. -/
def ldQbdDiagFactor (U : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) : Matrix Φ Φ ℝ := if m = n then U m else 0

lemma ldQbdDiagFactor_def (U : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) :
    ldQbdDiagFactor U m n = if m = n then U m else 0 := by rw [ldQbdDiagFactor]

@[simp, grind =] lemma ldQbdDiagFactor_diag (U : ℕ → Matrix Φ Φ ℝ) (m : ℕ) :
    ldQbdDiagFactor U m m = U m := by simp [ldQbdDiagFactor_def]

/-- Lower block-bidiagonal factor $(I - G_L)_{m, n}$ with $I$ on the diagonal and $-G_m$ on the
subdiagonal $m = n + 1$. -/
def ldQbdLowerFactor [DecidableEq Φ] (G : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) : Matrix Φ Φ ℝ :=
  if m = n then 1 else if m = n + 1 then -G m else 0

lemma ldQbdLowerFactor_def [DecidableEq Φ] (G : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) :
    ldQbdLowerFactor G m n = if m = n then 1 else if m = n + 1 then -G m else 0 := by
  rw [ldQbdLowerFactor]

@[simp, grind =] lemma ldQbdLowerFactor_diag [DecidableEq Φ] (G : ℕ → Matrix Φ Φ ℝ) (m : ℕ) :
    ldQbdLowerFactor G m m = 1 := by simp [ldQbdLowerFactor_def]

@[simp, grind =] lemma ldQbdLowerFactor_sub [DecidableEq Φ] (G : ℕ → Matrix Φ Φ ℝ) (n : ℕ) :
    ldQbdLowerFactor G (n + 1) n = -G (n + 1) := by
  simp only [ldQbdLowerFactor_def, show n + 1 ≠ n by omega, ↓reduceIte]

/-- $(m, n)$-block of the triple product $(I - R_U) U_D (I - G_L)$. -/
def ldQbdULProdBlock [Fintype Φ] [DecidableEq Φ] (R U G : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) :
    Matrix Φ Φ ℝ :=
  ∑ k ∈ {m, m + 1}, ldQbdUpperFactor R m k * U k * ldQbdLowerFactor G k n

/-- Expanded two-term form of `ProbabilityTheory.ldQbdULProdBlock`. -/
theorem ldQbdULProdBlock_eq_sub [Fintype Φ] [DecidableEq Φ] (R U G : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) :
    ldQbdULProdBlock R U G m n =
      U m * ldQbdLowerFactor G m n - R m * U (m + 1) * ldQbdLowerFactor G (m + 1) n := by
  rw [ldQbdULProdBlock, sum_pair (by omega), ldQbdUpperFactor_diag, ldQbdUpperFactor_super,
    Matrix.one_mul, Matrix.neg_mul, neg_mul, ← sub_eq_add_neg]

/-- **Blockwise UL-Type RG-Factorization**: $\bigl((I - R_U) U_D (I - G_L)\bigr)_{m, n} =
Q_{m, n}$ for all $m, n \in \mathbb{N}$. -/
theorem ldQbd_ul_factorization_block [Fintype Φ] [DecidableEq Φ]
    {A_down A_diag A_up R U G : ℕ → Matrix Φ Φ ℝ}
    (hU : ∀ k : ℕ, U k = ldQbdAuxUOfR A_diag A_down R k)
    (hRU : ∀ k : ℕ, A_up k + R k * U (k + 1) = 0)
    (hUG : ∀ k : ℕ, U (k + 1) * G (k + 1) + A_down (k + 1) = 0)
    (m n : ℕ) (i j : Φ) :
    ldQbdULProdBlock R U G m n i j = ldQbdGen A_down A_diag A_up (m, i) (n, j) := by
  have h1 : ∀ k : ℕ, -(R k * U (k + 1)) = A_up k := fun k ↦
    neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hRU k)
  have h2 : ∀ k : ℕ, -(U (k + 1) * G (k + 1)) = A_down (k + 1) := fun k ↦
    neg_eq_iff_add_eq_zero.mpr (hUG k)
  have hmat : ldQbdULProdBlock R U G m n = if n = m + 1 then A_up m
      else if m = n then A_diag m else if m = n + 1 then A_down m else 0 := by
    rw [ldQbdULProdBlock_eq_sub]
    split_ifs with hup hdiag hdown
    · subst hup
      have h0 : ldQbdLowerFactor G m (m + 1) = 0 := by
        simp only [ldQbdLowerFactor_def, show m ≠ m + 1 by omega, show m ≠ m + 1 + 1 by omega,
          ↓reduceIte]
      rw [h0, ldQbdLowerFactor_diag, Matrix.mul_zero, zero_sub, Matrix.mul_one, h1 m]
    · subst hdiag
      rw [ldQbdLowerFactor_diag, ldQbdLowerFactor_sub, Matrix.mul_one, Matrix.mul_neg,
        sub_neg_eq_add, Matrix.mul_assoc, hU m, ldQbdAuxUOfR_def, add_assoc, ← Matrix.mul_add,
        add_comm (A_down (m + 1)), hUG m, Matrix.mul_zero, add_zero]
    · subst hdown
      have h0 : ldQbdLowerFactor G (n + 1 + 1) n = 0 := by
        simp only [ldQbdLowerFactor_def, show n + 1 + 1 ≠ n by omega,
          show n + 1 + 1 ≠ n + 1 by omega, ↓reduceIte]
      rw [ldQbdLowerFactor_sub, h0, Matrix.mul_zero, sub_zero, Matrix.mul_neg, h2 n]
    · have h0a : ldQbdLowerFactor G m n = 0 := by
        simp only [ldQbdLowerFactor_def, hdiag, hdown, ↓reduceIte]
      have h0b : ldQbdLowerFactor G (m + 1) n = 0 := by
        simp only [ldQbdLowerFactor_def, show m + 1 ≠ n by omega, show m + 1 ≠ n + 1 by omega,
          ↓reduceIte]
      rw [h0a, h0b, Matrix.mul_zero, Matrix.mul_zero, sub_zero]
  rw [congr_fun (congr_fun hmat i) j, ldQbdGen_def]; split_ifs <;> rfl

/-- Corollary of `ldQbd_ul_factorization_block` directly from `IsLdQbdRSeq` and `IsLdQbdGSeq`
when the two auxiliary censored generators agree on levels $k + 1$. -/
theorem ldQbd_ul_factorization_block_of_rg [Fintype Φ] [DecidableEq Φ]
    {A_down A_diag A_up R G : ℕ → Matrix Φ Φ ℝ}
    (hR : IsLdQbdRSeq A_down A_diag A_up R) (hG : IsLdQbdGSeq A_down A_diag A_up G)
    (hUeq : ∀ k : ℕ, ldQbdAuxUOfR A_diag A_down R (k + 1) = ldQbdAuxUOfG A_diag A_up G (k + 1))
    (m n : ℕ) (i j : Φ) :
    ldQbdULProdBlock R (ldQbdAuxUOfR A_diag A_down R) G m n i j =
      ldQbdGen A_down A_diag A_up (m, i) (n, j) :=
  ldQbd_ul_factorization_block (fun _ ↦ rfl) hR.add_mul_ldQbdAuxUOfR
    (fun k ↦ by rw [hUeq k]; exact hG.ldQbdAuxUOfG_mul_add k) m n i j
end UlFactorization
end LdQbdRgFactorization

section LdQbdBlockProductsAndBalance
variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

/-- Forward ordered block product $X_k^{(l)} = R_l R_{l+1} \cdots R_{l+k-1}$ with
$X_0^{(l)} = I$. -/
def ldQbdBlockProdR (R : ℕ → Matrix Φ Φ ℝ) (l : ℕ) : ℕ → Matrix Φ Φ ℝ
  | 0 => 1
  | k + 1 => ldQbdBlockProdR R l k * R (l + k)

@[simp, grind =] lemma ldQbdBlockProdR_zero (R : ℕ → Matrix Φ Φ ℝ) (l : ℕ) :
    ldQbdBlockProdR R l 0 = 1 := by simp [ldQbdBlockProdR]

@[simp, grind =] lemma ldQbdBlockProdR_succ (R : ℕ → Matrix Φ Φ ℝ) (l k : ℕ) :
    ldQbdBlockProdR R l (k + 1) = ldQbdBlockProdR R l k * R (l + k) := by simp [ldQbdBlockProdR]

lemma ldQbdBlockProdR_one (R : ℕ → Matrix Φ Φ ℝ) (l : ℕ) : ldQbdBlockProdR R l 1 = R l := by
  simp only [ldQbdBlockProdR_succ, ldQbdBlockProdR_zero, Matrix.one_mul, add_zero]

/-- Left peeling identity $X_{k+1}^{(l)} = R_l X_k^{(l+1)}$. -/
theorem ldQbdBlockProdR_succ_left (R : ℕ → Matrix Φ Φ ℝ) (l k : ℕ) :
    ldQbdBlockProdR R l (k + 1) = R l * ldQbdBlockProdR R (l + 1) k := by
  induction k with
  | zero => simp only [ldQbdBlockProdR_succ, ldQbdBlockProdR_zero, Matrix.one_mul, Matrix.mul_one,
      add_zero]
  | succ k ih => rw [ldQbdBlockProdR_succ, ih, ldQbdBlockProdR_succ, Matrix.mul_assoc,
      show l + (k + 1) = l + 1 + k by omega]

/-- Concatenation identity $X_{a + b}^{(l)} = X_a^{(l)} X_b^{(l + a)}$. -/
theorem ldQbdBlockProdR_add (R : ℕ → Matrix Φ Φ ℝ) (l a b : ℕ) :
    ldQbdBlockProdR R l (a + b) = ldQbdBlockProdR R l a * ldQbdBlockProdR R (l + a) b := by
  induction b with
  | zero => simp only [add_zero, ldQbdBlockProdR_zero, Matrix.mul_one]
  | succ b ih => rw [← add_assoc, ldQbdBlockProdR_succ, ih, ldQbdBlockProdR_succ, Matrix.mul_assoc,
      show l + (a + b) = l + a + b by omega]

/-- Constant rate matrices reduce `ldQbdBlockProdR` to matrix powers $R_0^k$. -/
theorem ldQbdBlockProdR_const (R₀ : Matrix Φ Φ ℝ) (l k : ℕ) :
    ldQbdBlockProdR (fun _ ↦ R₀) l k = R₀ ^ k := by
  induction k with
  | zero => exact ldQbdBlockProdR_zero _ l
  | succ k ih => rw [ldQbdBlockProdR_succ, ih, pow_succ]

/-- Backward ordered block product $Y_k^{(l)} = G_l G_{l-1} \cdots G_{l-k+1}$ with
$Y_0^{(l)} = I$. -/
def ldQbdBlockProdG (G : ℕ → Matrix Φ Φ ℝ) : ℕ → ℕ → Matrix Φ Φ ℝ
  | _, 0 => 1
  | l, k + 1 => G l * ldQbdBlockProdG G (l - 1) k

@[simp, grind =] lemma ldQbdBlockProdG_zero (G : ℕ → Matrix Φ Φ ℝ) (l : ℕ) :
    ldQbdBlockProdG G l 0 = 1 := by simp [ldQbdBlockProdG]

@[simp, grind =] lemma ldQbdBlockProdG_succ (G : ℕ → Matrix Φ Φ ℝ) (l k : ℕ) :
    ldQbdBlockProdG G l (k + 1) = G l * ldQbdBlockProdG G (l - 1) k := by simp [ldQbdBlockProdG]

lemma ldQbdBlockProdG_one (G : ℕ → Matrix Φ Φ ℝ) (l : ℕ) : ldQbdBlockProdG G l 1 = G l := by
  simp only [ldQbdBlockProdG_succ, ldQbdBlockProdG_zero, Matrix.mul_one]

/-- Right peeling identity $Y_{k+1}^{(l+1)} = Y_k^{(l+1)} G_{l + 1 - k}$ for $k \le l$. -/
theorem ldQbdBlockProdG_succ_right (G : ℕ → Matrix Φ Φ ℝ) :
    ∀ (l k : ℕ), k ≤ l →
      ldQbdBlockProdG G (l + 1) (k + 1) = ldQbdBlockProdG G (l + 1) k * G (l + 1 - k)
  | _, 0, _ => by
      simp only [ldQbdBlockProdG_succ, ldQbdBlockProdG_zero, Matrix.mul_one, Matrix.one_mul,
        tsub_zero]
  | 0, k + 1, hkl => by omega
  | l + 1, k + 1, hkl => by
      have ih := ldQbdBlockProdG_succ_right G l k (by omega)
      calc ldQbdBlockProdG G (l + 2) (k + 2)
          = G (l + 2) * ldQbdBlockProdG G (l + 1) (k + 1) := ldQbdBlockProdG_succ _ _ _
        _ = G (l + 2) * (ldQbdBlockProdG G (l + 1) k * G (l + 1 - k)) := by rw [ih]
        _ = (G (l + 2) * ldQbdBlockProdG G (l + 1) k) * G (l + 2 - (k + 1)) := by
            rw [← Matrix.mul_assoc]; congr 2; omega
        _ = ldQbdBlockProdG G (l + 2) (k + 1) * G (l + 2 - (k + 1)) := rfl

/-- Constant first-passage matrices reduce `ldQbdBlockProdG` to matrix powers $G_0^k$. -/
theorem ldQbdBlockProdG_const (G₀ : Matrix Φ Φ ℝ) :
    ∀ (l k : ℕ), ldQbdBlockProdG (fun _ ↦ G₀) l k = G₀ ^ k
  | l, 0 => ldQbdBlockProdG_zero _ l
  | l, k + 1 => by rw [ldQbdBlockProdG_succ, ldQbdBlockProdG_const G₀ (l - 1) k, ← pow_succ']

/-- $(m, n)$-block of the upper-triangular inverse $(I - R_U)^{-1}$. -/
def ldQbdUpperFactorInv (R : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) : Matrix Φ Φ ℝ :=
  if m ≤ n then ldQbdBlockProdR R m (n - m) else 0

lemma ldQbdUpperFactorInv_def (R : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) :
    ldQbdUpperFactorInv R m n = if m ≤ n then ldQbdBlockProdR R m (n - m) else 0 := by
  rw [ldQbdUpperFactorInv]

/-- $(m, n)$-block of the lower-triangular inverse $(I - G_L)^{-1}$. -/
def ldQbdLowerFactorInv (G : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) : Matrix Φ Φ ℝ :=
  if n ≤ m then ldQbdBlockProdG G m (m - n) else 0

lemma ldQbdLowerFactorInv_def (G : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) :
    ldQbdLowerFactorInv G m n = if n ≤ m then ldQbdBlockProdG G m (m - n) else 0 := by
  rw [ldQbdLowerFactorInv]

/-- Left-inverse block identity $\bigl((I - R_U)(I - R_U)^{-1}\bigr)_{m, n} = \delta_{m, n} I$. -/
theorem ldQbdUpperFactor_mul_inv (R : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) :
    ldQbdUpperFactorInv R m n - R m * ldQbdUpperFactorInv R (m + 1) n =
      if m = n then 1 else 0 := by
  rw [ldQbdUpperFactorInv_def, ldQbdUpperFactorInv_def]
  by_cases hmn : m = n
  · subst hmn; simp only [le_rfl, ↓reduceIte, tsub_self, ldQbdBlockProdR_zero,
      show ¬m + 1 ≤ m by omega, Matrix.mul_zero, sub_zero]
  · simp only [hmn, ↓reduceIte]
    by_cases hle : m ≤ n
    · have hsub : n - m = (n - (m + 1)) + 1 := by omega
      simp only [hle, show m + 1 ≤ n by omega, ↓reduceIte, hsub,
        ldQbdBlockProdR_succ_left, sub_self]
    · simp only [hle, show ¬m + 1 ≤ n by omega, ↓reduceIte, Matrix.mul_zero, sub_zero]

/-- Boundary left-inverse identity $\bigl((I - G_L)(I - G_L)^{-1}\bigr)_{0, n} =
\delta_{0, n} I$. -/
theorem ldQbdLowerFactor_mul_inv_zero (G : ℕ → Matrix Φ Φ ℝ) (n : ℕ) :
    ldQbdLowerFactorInv G 0 n = if 0 = n then 1 else 0 := by
  rw [ldQbdLowerFactorInv_def]
  by_cases hn : 0 = n
  · subst hn; simp only [le_rfl, ↓reduceIte, tsub_self, ldQbdBlockProdG_zero]
  · simp only [hn, show ¬n ≤ 0 by omega, ↓reduceIte]

/-- Interior left-inverse identity $\bigl((I - G_L)(I - G_L)^{-1}\bigr)_{m+1, n} =
\delta_{m+1, n} I$. -/
theorem ldQbdLowerFactor_mul_inv_succ (G : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) :
    ldQbdLowerFactorInv G (m + 1) n - G (m + 1) * ldQbdLowerFactorInv G m n =
      if m + 1 = n then 1 else 0 := by
  rw [ldQbdLowerFactorInv_def, ldQbdLowerFactorInv_def]
  by_cases hmn : m + 1 = n
  · subst hmn; simp only [le_rfl, ↓reduceIte, tsub_self, ldQbdBlockProdG_zero,
      show ¬m + 1 ≤ m by omega, Matrix.mul_zero, sub_zero]
  · simp only [hmn, ↓reduceIte]
    by_cases hle : n ≤ m + 1
    · have hsub : m + 1 - n = (m - n) + 1 := by omega
      simp only [hle, show n ≤ m by omega, ↓reduceIte, hsub, ldQbdBlockProdG_succ,
        Nat.add_sub_cancel, sub_self]
    · simp only [hle, show ¬n ≤ m by omega, ↓reduceIte, Matrix.mul_zero, sub_zero]

/-- Explicit finite-sum RG-inverse block $V_{m, n} = \sum_{l=0}^{\min(m, n)}
Y_{m - l}^{(m)} U_l^{-1} X_{n - l}^{(l)}$ of $Q = (I - R_U) U_D (I - G_L)$. -/
def ldQbdInvBlock (Uinv R G : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) : Matrix Φ Φ ℝ :=
  ∑ l ∈ range (min m n + 1),
    ldQbdBlockProdG G m (m - l) * Uinv l * ldQbdBlockProdR R l (n - l)

/-- Truncated RG-inverse series $\sum_{l=0}^{N} (I - G_L)^{-1}_{m, l} U_l^{-1}
(I - R_U)^{-1}_{l, n}$. -/
def ldQbdInvBlockTrunc (Uinv R G : ℕ → Matrix Φ Φ ℝ) (N m n : ℕ) : Matrix Φ Φ ℝ :=
  ∑ l ∈ range (N + 1), ldQbdLowerFactorInv G m l * Uinv l * ldQbdUpperFactorInv R l n

private lemma ldQbdInvBlock_term_eq_zero (Uinv R G : ℕ → Matrix Φ Φ ℝ) {m n l : ℕ}
    (hl : min m n < l) :
    ldQbdLowerFactorInv G m l * Uinv l * ldQbdUpperFactorInv R l n = 0 := by
  rcases min_lt_iff.mp hl with h | h
  · simp only [ldQbdLowerFactorInv_def, not_le.mpr h, ↓reduceIte, Matrix.zero_mul]
  · simp only [ldQbdUpperFactorInv_def, not_le.mpr h, ↓reduceIte, Matrix.mul_zero]

/-- For every truncation level $N \ge \min(m, n)$, `ldQbdInvBlockTrunc` equals `ldQbdInvBlock`. -/
theorem ldQbdInvBlockTrunc_eq_ldQbdInvBlock_of_le (Uinv R G : ℕ → Matrix Φ Φ ℝ) {N m n : ℕ}
    (hN : min m n ≤ N) : ldQbdInvBlockTrunc Uinv R G N m n = ldQbdInvBlock Uinv R G m n := by
  rw [ldQbdInvBlockTrunc, ldQbdInvBlock, ← sum_subset (range_mono (Nat.succ_le_succ hN))]
  · refine sum_congr rfl fun l hl ↦ ?_
    have hlt : l ≤ min m n := Nat.lt_succ_iff.mp (mem_range.mp hl)
    simp only [ldQbdLowerFactorInv_def, le_trans hlt (min_le_left m n),
      ldQbdUpperFactorInv_def, le_trans hlt (min_le_right m n), ↓reduceIte]
  · intro l _ hl
    exact ldQbdInvBlock_term_eq_zero Uinv R G
      (not_le.mp fun hle ↦ hl (mem_range.mpr (Nat.lt_succ_of_le hle)))

/-- Unconditional infinite-series representation of `ProbabilityTheory.ldQbdInvBlock`. -/
theorem hasSum_ldQbdInvBlock (Uinv R G : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) :
    HasSum (fun l : ℕ ↦ ldQbdLowerFactorInv G m l * Uinv l * ldQbdUpperFactorInv R l n)
      (ldQbdInvBlock Uinv R G m n) := by
  have hs := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ)
    (s := range (min m n + 1)) (f := fun l : ℕ ↦
      ldQbdLowerFactorInv G m l * Uinv l * ldQbdUpperFactorInv R l n) fun l hl ↦
    ldQbdInvBlock_term_eq_zero Uinv R G
      (not_le.mp fun hle ↦ hl (mem_range.mpr (Nat.lt_succ_of_le hle)))
  rwa [← ldQbdInvBlockTrunc, ldQbdInvBlockTrunc_eq_ldQbdInvBlock_of_le Uinv R G le_rfl] at hs

/-- `tsum` formula for `ProbabilityTheory.ldQbdInvBlock`. -/
theorem ldQbdInvBlock_eq_tsum (Uinv R G : ℕ → Matrix Φ Φ ℝ) (m n : ℕ) :
    ldQbdInvBlock Uinv R G m n =
      ∑' l : ℕ, ldQbdLowerFactorInv G m l * Uinv l * ldQbdUpperFactorInv R l n :=
  (hasSum_ldQbdInvBlock Uinv R G m n).tsum_eq.symm

omit [DecidableEq Φ] in
private lemma ldQbdAuxUOfR_elim {A_diag A_down R U G : ℕ → Matrix Φ Φ ℝ}
    (hU : ∀ k : ℕ, U k = ldQbdAuxUOfR A_diag A_down R k)
    (hUG : ∀ k : ℕ, U (k + 1) * G (k + 1) + A_down (k + 1) = 0) (k : ℕ) :
    A_diag k = U k + R k * U (k + 1) * G (k + 1) := by
  have hUGk : R k * A_down (k + 1) = -(R k * (U (k + 1) * G (k + 1))) := by
    rw [← Matrix.mul_neg]; congr 1; exact (neg_eq_iff_add_eq_zero.mpr (hUG k)).symm
  rw [hU k, ldQbdAuxUOfR_def, hUGk, Matrix.mul_assoc]; abel

private lemma ldQbd_mul_ldQbdInvBlock_row {R U Uinv G : ℕ → Matrix Φ Φ ℝ}
    (hUinv : ∀ k : ℕ, U k * Uinv k = 1) (k n N : ℕ) (hk : k + 1 ≤ N) (B₀ B₁ B₂ : Matrix Φ Φ ℝ)
    (hfac : ∀ l ∈ range (N + 1), B₀ * ldQbdLowerFactorInv G (k - 1) l +
        B₁ * ldQbdLowerFactorInv G k l + B₂ * ldQbdLowerFactorInv G (k + 1) l =
      U k * (if k = l then 1 else 0) - R k * U (k + 1) * (if k + 1 = l then 1 else 0)) :
    B₀ * ldQbdInvBlockTrunc Uinv R G N (k - 1) n + B₁ * ldQbdInvBlockTrunc Uinv R G N k n +
      B₂ * ldQbdInvBlockTrunc Uinv R G N (k + 1) n = if k = n then 1 else 0 := by
  simp only [ldQbdInvBlockTrunc, mul_sum, ← sum_add_distrib]
  have hterm : ∀ l ∈ range (N + 1),
      B₀ * (ldQbdLowerFactorInv G (k - 1) l * Uinv l * ldQbdUpperFactorInv R l n) +
        B₁ * (ldQbdLowerFactorInv G k l * Uinv l * ldQbdUpperFactorInv R l n) +
        B₂ * (ldQbdLowerFactorInv G (k + 1) l * Uinv l * ldQbdUpperFactorInv R l n) =
      (if k = l then 1 else 0) * ldQbdUpperFactorInv R l n -
        (if k + 1 = l then R k else 0) * ldQbdUpperFactorInv R l n := fun l hl ↦ by
    calc _ = (B₀ * ldQbdLowerFactorInv G (k - 1) l + B₁ * ldQbdLowerFactorInv G k l +
              B₂ * ldQbdLowerFactorInv G (k + 1) l) * Uinv l * ldQbdUpperFactorInv R l n := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = (U k * (if k = l then 1 else 0) - R k * U (k + 1) * (if k + 1 = l then 1 else 0)) *
            Uinv l * ldQbdUpperFactorInv R l n := by rw [hfac l hl]
      _ = _ := by
          by_cases h1 : k = l
          · subst h1; simp only [↓reduceIte, show k + 1 ≠ k by omega, Matrix.mul_one,
              Matrix.mul_zero, sub_zero, hUinv k, Matrix.one_mul, Matrix.zero_mul]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : k + 1 = l
            · subst h2; simp only [↓reduceIte, Matrix.mul_zero, zero_sub, Matrix.mul_one,
                Matrix.neg_mul, Matrix.mul_assoc, hUinv (k + 1), Matrix.mul_one, Matrix.zero_mul]
            · simp only [h2, ↓reduceIte, Matrix.mul_zero, sub_self, Matrix.zero_mul]
  rw [sum_congr rfl hterm, sum_sub_distrib,
    sum_eq_single k (fun l _ hl ↦ by simp only [hl.symm, ↓reduceIte, Matrix.zero_mul])
      (fun h ↦ (h (mem_range.mpr (by omega))).elim),
    sum_eq_single (k + 1) (fun l _ hl ↦ by simp only [hl.symm, ↓reduceIte, Matrix.zero_mul])
      (fun h ↦ (h (mem_range.mpr (by omega))).elim)]
  simp only [↓reduceIte, Matrix.one_mul, ldQbdUpperFactor_mul_inv]

/-- **Boundary Left-Inverse Verification**: $(Q V)_{0, n} = \delta_{0, n} I$. -/
theorem ldQbd_mul_ldQbdInvBlock_zero {A_down A_diag A_up R U Uinv G : ℕ → Matrix Φ Φ ℝ}
    (hU : ∀ k : ℕ, U k = ldQbdAuxUOfR A_diag A_down R k)
    (hRU : ∀ k : ℕ, A_up k + R k * U (k + 1) = 0)
    (hUG : ∀ k : ℕ, U (k + 1) * G (k + 1) + A_down (k + 1) = 0)
    (hUinv : ∀ k : ℕ, U k * Uinv k = 1) (n : ℕ) :
    A_diag 0 * ldQbdInvBlock Uinv R G 0 n + A_up 0 * ldQbdInvBlock Uinv R G 1 n =
      if 0 = n then 1 else 0 := by
  have hV0 := (ldQbdInvBlockTrunc_eq_ldQbdInvBlock_of_le Uinv R G (N := max 1 n)
    ((min_le_left 0 n).trans (Nat.zero_le _))).symm
  have hV1 := (ldQbdInvBlockTrunc_eq_ldQbdInvBlock_of_le Uinv R G (N := max 1 n)
    ((min_le_left 1 n).trans (le_max_left 1 n))).symm
  have hAup : A_up 0 = -(R 0 * U 1) :=
    (neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hRU 0)).symm
  have hrow := ldQbd_mul_ldQbdInvBlock_row (G := G) hUinv 0 n (max 1 n) (le_max_left 1 n)
    0 (A_diag 0) (A_up 0) fun l _ ↦ by
    simp only [Matrix.zero_mul, zero_add]
    calc A_diag 0 * ldQbdLowerFactorInv G 0 l + A_up 0 * ldQbdLowerFactorInv G 1 l
        = U 0 * ldQbdLowerFactorInv G 0 l -
            R 0 * U 1 * (ldQbdLowerFactorInv G 1 l - G 1 * ldQbdLowerFactorInv G 0 l) := by
          rw [ldQbdAuxUOfR_elim hU hUG 0, hAup]; noncomm_ring
      _ = _ := by rw [ldQbdLowerFactor_mul_inv_succ G 0 l, ldQbdLowerFactor_mul_inv_zero G l]
  simpa only [hV0, hV1, Matrix.zero_mul, zero_add] using hrow

/-- **Interior Left-Inverse Verification**: $(Q V)_{m + 1, n} = \delta_{m + 1, n} I$. -/
theorem ldQbd_mul_ldQbdInvBlock_succ {A_down A_diag A_up R U Uinv G : ℕ → Matrix Φ Φ ℝ}
    (hU : ∀ k : ℕ, U k = ldQbdAuxUOfR A_diag A_down R k)
    (hRU : ∀ k : ℕ, A_up k + R k * U (k + 1) = 0)
    (hUG : ∀ k : ℕ, U (k + 1) * G (k + 1) + A_down (k + 1) = 0)
    (hUinv : ∀ k : ℕ, U k * Uinv k = 1) (m n : ℕ) :
    A_down (m + 1) * ldQbdInvBlock Uinv R G m n +
        A_diag (m + 1) * ldQbdInvBlock Uinv R G (m + 1) n +
        A_up (m + 1) * ldQbdInvBlock Uinv R G (m + 2) n =
      if m + 1 = n then 1 else 0 := by
  have hVm := (ldQbdInvBlockTrunc_eq_ldQbdInvBlock_of_le Uinv R G (N := max (m + 2) n)
    ((min_le_left m n).trans ((Nat.le_add_right m 2).trans (le_max_left (m + 2) n)))).symm
  have hVm1 := (ldQbdInvBlockTrunc_eq_ldQbdInvBlock_of_le Uinv R G (N := max (m + 2) n)
    ((min_le_left (m + 1) n).trans ((Nat.le_succ (m + 1)).trans (le_max_left (m + 2) n)))).symm
  have hVm2 := (ldQbdInvBlockTrunc_eq_ldQbdInvBlock_of_le Uinv R G (N := max (m + 2) n)
    ((min_le_left (m + 2) n).trans (le_max_left (m + 2) n))).symm
  have hAdown : A_down (m + 1) = -(U (m + 1) * G (m + 1)) :=
    (neg_eq_iff_add_eq_zero.mpr (hUG m)).symm
  have hAup : A_up (m + 1) = -(R (m + 1) * U (m + 2)) :=
    (neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hRU (m + 1))).symm
  rw [hVm, hVm1, hVm2]
  refine ldQbd_mul_ldQbdInvBlock_row hUinv (m + 1) n (max (m + 2) n) (le_max_left _ _)
    _ _ _ fun l _ ↦ ?_
  calc A_down (m + 1) * ldQbdLowerFactorInv G m l +
        A_diag (m + 1) * ldQbdLowerFactorInv G (m + 1) l +
        A_up (m + 1) * ldQbdLowerFactorInv G (m + 2) l
      = U (m + 1) * (ldQbdLowerFactorInv G (m + 1) l - G (m + 1) * ldQbdLowerFactorInv G m l) -
          R (m + 1) * U (m + 2) *
            (ldQbdLowerFactorInv G (m + 2) l - G (m + 2) * ldQbdLowerFactorInv G (m + 1) l) := by
        rw [hAdown, ldQbdAuxUOfR_elim hU hUG (m + 1), hAup]; noncomm_ring
    _ = _ := by
        rw [ldQbdLowerFactor_mul_inv_succ G m l, ldQbdLowerFactor_mul_inv_succ G (m + 1) l]

/-- Matrix-product invariant candidate $\pi(n, j) = (\pi_0 X_n^{(0)})_j =
(\pi_0 R_0 R_1 \cdots R_{n-1})_j$ on $\mathbb{N} \times \Phi$. -/
def ldQbdMatProdVec (π₀ : Φ → ℝ) (R : ℕ → Matrix Φ Φ ℝ) (x : ℕ × Φ) : ℝ :=
  (π₀ ᵥ* ldQbdBlockProdR R 0 x.1) x.2

lemma ldQbdMatProdVec_def (π₀ : Φ → ℝ) (R : ℕ → Matrix Φ Φ ℝ) (x : ℕ × Φ) :
    ldQbdMatProdVec π₀ R x = (π₀ ᵥ* ldQbdBlockProdR R 0 x.1) x.2 := by rw [ldQbdMatProdVec]

@[simp, grind =] lemma ldQbdMatProdVec_zero (π₀ : Φ → ℝ) (R : ℕ → Matrix Φ Φ ℝ) (j : Φ) :
    ldQbdMatProdVec π₀ R (0, j) = π₀ j := by
  simp only [ldQbdMatProdVec_def, ldQbdBlockProdR_zero, vecMul_one]

@[simp, grind =] lemma ldQbdMatProdVec_succ (π₀ : Φ → ℝ) (R : ℕ → Matrix Φ Φ ℝ) (n : ℕ) (j : Φ) :
    ldQbdMatProdVec π₀ R (n + 1, j) = (π₀ ᵥ* ldQbdBlockProdR R 0 (n + 1)) j := by
  rw [ldQbdMatProdVec_def]

/-- Constant rate matrices reduce `ldQbdMatProdVec` to `ProbabilityTheory.qbdMatrixGeomVec`. -/
theorem ldQbdMatProdVec_const_eq_qbdMatrixGeomVec (π₀ : Φ → ℝ) (R₀ : Matrix Φ Φ ℝ) (x : ℕ × Φ) :
    ldQbdMatProdVec π₀ (fun _ ↦ R₀) x = qbdMatrixGeomVec π₀ R₀ x := by
  rw [ldQbdMatProdVec_def, qbdMatrixGeomVec_def, ldQbdBlockProdR_const]

/-- Boundary-level balance $\pi_0 A_{\mathrm{diag}}(0) + (\pi_0 R_0) A_{\mathrm{down}}(1) = 0$
in terms of `ProbabilityTheory.ldQbdMatProdVec`. -/
theorem ldQbdMatProdVec_balance_zero {A_diag A_down R : ℕ → Matrix Φ Φ ℝ} {π₀ : Φ → ℝ}
    (hbound : π₀ ᵥ* (A_diag 0 + R 0 * A_down 1) = 0) :
    (fun i ↦ ldQbdMatProdVec π₀ R (0, i)) ᵥ* A_diag 0 +
      (fun i ↦ ldQbdMatProdVec π₀ R (1, i)) ᵥ* A_down 1 = 0 := by
  have h1 : (fun i ↦ ldQbdMatProdVec π₀ R (1, i)) = π₀ ᵥ* R 0 := by
    ext i; simp only [ldQbdMatProdVec_def, ldQbdBlockProdR_one]
  rw [show (fun i ↦ ldQbdMatProdVec π₀ R (0, i)) = π₀ from funext (ldQbdMatProdVec_zero π₀ R),
    h1, vecMul_vecMul, ← vecMul_add]; exact hbound

/-- Interior-level balance $(\pi_0 X_n^{(0)}) A_{\mathrm{up}}(n) +
(\pi_0 X_{n+1}^{(0)}) A_{\mathrm{diag}}(n+1) + (\pi_0 X_{n+2}^{(0)}) A_{\mathrm{down}}(n+2) = 0$. -/
theorem ldQbdMatProdVec_balance_succ {A_down A_diag A_up R : ℕ → Matrix Φ Φ ℝ}
    (hR : IsLdQbdRSeq A_down A_diag A_up R) (π₀ : Φ → ℝ) (n : ℕ) :
    (fun i ↦ ldQbdMatProdVec π₀ R (n, i)) ᵥ* A_up n +
      (fun i ↦ ldQbdMatProdVec π₀ R (n + 1, i)) ᵥ* A_diag (n + 1) +
      (fun i ↦ ldQbdMatProdVec π₀ R (n + 2, i)) ᵥ* A_down (n + 2) = 0 := by
  have hn1 : ldQbdBlockProdR R 0 (n + 1) = ldQbdBlockProdR R 0 n * R n := by
    rw [ldQbdBlockProdR_succ, zero_add]
  have hn2 : ldQbdBlockProdR R 0 (n + 2) = ldQbdBlockProdR R 0 n * R n * R (n + 1) := by
    rw [ldQbdBlockProdR_succ, hn1, zero_add]
  calc _ = π₀ ᵥ* (ldQbdBlockProdR R 0 n *
          (A_up n + R n * A_diag (n + 1) + R n * R (n + 1) * A_down (n + 2))) := by
        simp only [ldQbdMatProdVec_def, hn1, hn2, vecMul_add, vecMul_vecMul, Matrix.mul_add,
          Matrix.mul_assoc]
    _ = 0 := by rw [isLdQbdRSeq_iff.mp hR n, Matrix.mul_zero, vecMul_zero]

/-- **Exact Matrix-Product Global Balance**: $\sum_{x \in \mathbb{N} \times \Phi} \pi(x)
Q(x, y) = 0$ unconditionally for every $y \in \mathbb{N} \times \Phi$. -/
theorem hasSum_ldQbdMatProdVec_mul_ldQbdGen {A_down A_diag A_up R : ℕ → Matrix Φ Φ ℝ}
    (hR : IsLdQbdRSeq A_down A_diag A_up R) {π₀ : Φ → ℝ}
    (hbound : π₀ ᵥ* (A_diag 0 + R 0 * A_down 1) = 0) (y : ℕ × Φ) :
    HasSum (fun x : ℕ × Φ ↦ ldQbdMatProdVec π₀ R x * ldQbdGen A_down A_diag A_up x y) 0 := by
  rcases y with ⟨_ | m, j⟩
  · have hs := hasSum_prod_levels
      (fun x : ℕ × Φ ↦ ldQbdMatProdVec π₀ R x * ldQbdGen A_down A_diag A_up x (0, j)) {0, 1}
      fun x hx ↦ by
        simp only [mem_insert, mem_singleton, not_or] at hx
        rw [ldQbdGen_zero_of_abs_gt_one A_down A_diag A_up (lt_abs.mpr (by omega)), mul_zero]
    rw [sum_pair (by omega)] at hs
    have hval := congr_fun (ldQbdMatProdVec_balance_zero hbound) j
    simp only [Pi.add_apply, Pi.zero_apply, vecMul, dotProduct] at hval
    simpa only [ldQbdGen_diag, ldQbdGen_down, hval] using hs
  · have hs := hasSum_prod_levels
      (fun x : ℕ × Φ ↦ ldQbdMatProdVec π₀ R x * ldQbdGen A_down A_diag A_up x (m + 1, j))
      {m, m + 1, m + 2} fun x hx ↦ by
        simp only [mem_insert, mem_singleton, not_or] at hx
        rw [ldQbdGen_zero_of_abs_gt_one A_down A_diag A_up (lt_abs.mpr (by omega)), mul_zero]
    rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; omega),
      sum_pair (by omega), ← add_assoc] at hs
    have hval := congr_fun (ldQbdMatProdVec_balance_succ hR π₀ m) j
    simp only [Pi.add_apply, Pi.zero_apply, vecMul, dotProduct] at hval
    simpa only [ldQbdGen_up, ldQbdGen_diag, ldQbdGen_down, hval] using hs
end LdQbdBlockProductsAndBalance

section ConcreteWitnesses
private abbrev LD1 (a : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := diagonal ![a]

private lemma ld1_add (a b : ℝ) : LD1 a + LD1 b = LD1 (a + b) := by
  ext i j; simp [LD1, Fin.eq_zero i, Fin.eq_zero j]

private lemma ld1_mul (a b : ℝ) : LD1 a * LD1 b = LD1 (a * b) := by
  ext i j; simp [LD1, Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply]

/-- Scalar `Fin 1` level-dependent birth--death witness with arrival rates $\lambda_k$ and
service rates $\mu_{k+1} \ne 0$: $R_k = [\lambda_k / \mu_{k+1}]$, $G_k = [1]$,
$U_{R, k} = U_{G, k} = \delta_{k > 0} [-\mu_k]$, and boundary balance at $\pi_0 = (1)$. -/
theorem ldQbdBirthDeath_fin1_witness {lam mu : ℕ → ℝ} (hmu : ∀ k : ℕ, mu (k + 1) ≠ 0) :
    let A_down : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ diagonal ![mu k]
    let A_diag : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun k ↦ diagonal ![if k = 0 then -lam 0 else -(lam k + mu k)]
    let A_up : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ diagonal ![lam k]
    let R : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ diagonal ![lam k / mu (k + 1)]
    let G : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    IsLdQbdRSeq A_down A_diag A_up R ∧ IsLdQbdGSeq A_down A_diag A_up G ∧
      (∀ k : ℕ, ldQbdAuxUOfR A_diag A_down R k = diagonal ![if k = 0 then 0 else -mu k]) ∧
      (∀ k : ℕ, ldQbdAuxUOfG A_diag A_up G k = diagonal ![if k = 0 then 0 else -mu k]) ∧
      ((1 : Fin 1 → ℝ) ᵥ* (A_diag 0 + R 0 * A_down 1) = 0) := by
  intro A_down A_diag A_up R G
  refine ⟨isLdQbdRSeq_iff.mpr fun k ↦ ?_, isLdQbdGSeq_iff.mpr fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ ?_, ?_⟩
  · change LD1 (lam k) + LD1 (lam k / mu (k + 1)) * LD1 (-(lam (k + 1) + mu (k + 1))) +
      LD1 (lam k / mu (k + 1)) * LD1 (lam (k + 1) / mu (k + 2)) * LD1 (mu (k + 2)) = 0
    rw [ld1_mul, ld1_mul, ld1_mul, ld1_add, ld1_add]
    ext i j; fin_cases i; fin_cases j; simp; field_simp [hmu k, hmu (k + 1)]; ring
  · change LD1 (lam (k + 1)) * 1 * 1 + LD1 (-(lam (k + 1) + mu (k + 1))) * 1 +
      LD1 (mu (k + 1)) = 0
    rw [Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, ld1_add, ld1_add]
    ext i j; fin_cases i; fin_cases j; simp
  · rw [ldQbdAuxUOfR_def]
    change LD1 (if k = 0 then -lam 0 else -(lam k + mu k)) +
      LD1 (lam k / mu (k + 1)) * LD1 (mu (k + 1)) = LD1 (if k = 0 then 0 else -mu k)
    rw [ld1_mul, ld1_add]; ext i j; fin_cases i; fin_cases j
    cases k with
    | zero => simp; field_simp [hmu 0]; ring
    | succ k => simp; field_simp [hmu (k + 1)]; ring
  · rw [ldQbdAuxUOfG_def]
    change LD1 (if k = 0 then -lam 0 else -(lam k + mu k)) + LD1 (lam k) * 1 =
      LD1 (if k = 0 then 0 else -mu k)
    rw [Matrix.mul_one, ld1_add]; ext i j; fin_cases i; fin_cases j; cases k <;> simp
  · have h0 : A_diag 0 + R 0 * A_down 1 = 0 := by
      change LD1 (-lam 0) + LD1 (lam 0 / mu 1) * LD1 (mu 1) = 0
      rw [ld1_mul, ld1_add]; ext i j; fin_cases i; fin_cases j; simp; field_simp [hmu 0]; ring
    rw [h0, vecMul_zero]

/-- Non-vacuous non-constant `Fin 1` witness for `ProbabilityTheory.IsLdQbdRSeq` ($R_0 \ne R_1$). -/
theorem exists_isLdQbdRSeq_nonconst_fin1 :
    ∃ (A_down A_diag A_up R : ℕ → Matrix (Fin 1) (Fin 1) ℝ),
      IsLdQbdRSeq A_down A_diag A_up R ∧ R 0 0 0 ≠ R 1 0 0 := by
  let lam : ℕ → ℝ := fun _ ↦ 1
  let mu : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  obtain ⟨hR, _, _, _, _⟩ := ldQbdBirthDeath_fin1_witness (lam := lam) (mu := mu)
    fun k ↦ by dsimp [mu]; positivity
  refine ⟨_, _, _, _, hR, ?_⟩
  simp only [lam, mu, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]; norm_num
end ConcreteWitnesses

end ProbabilityTheory
