module

public import PaperLib.Analysis.OperatorAlgebraClassification.SmoothTorus
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.RingTheory.Binomial

/-!
# Holomorphic Functional Calculus and Smooth Projection Lifting on $\mathcal{A}_\theta^\infty$

This module establishes spectral invariance of the smooth noncommutative torus
`SmoothTorus n θ` inside `TorusModel n θ` at all matrix levels `Matrix (Fin m) (Fin m) _`,
using submultiplicative 1D $C^*$-jet norms along each coordinate derivation $\delta_a$:
$$
  N_{a, M, r}(X) \coloneqq \sum_{j = 0}^{M} \frac{r^j}{j!} \|\iota_\theta(\delta_a^j X)\|_{C^*}.
$$

## Main declarations

- `CStarAlgebra.smoothMatToCStar`, `CStarAlgebra.smoothMatToCStar_injective`,
  `CStarAlgebra.norm_cstarMatrix_le_sum_entries`: faithful matrix $*$-embedding
  $\mathrm{M}_m(\mathcal{A}_\theta^\infty) \hookrightarrow \mathrm{M}_m(A_\theta)$.
- `CStarAlgebra.matDerivPow`, `CStarAlgebra.matJetNorm`, `CStarAlgebra.matJetNorm_mul_le`,
  `CStarAlgebra.matJetNorm_le_base_add`, `CStarAlgebra.wNorm_entry_le_matJetNorm`:
  submultiplicative 1D jet norms controlling weighted Fourier $\ell^1$ norms.
- `CStarAlgebra.invSqrtCoeff`, `CStarAlgebra.abs_invSqrtCoeff_le_one`,
  `CStarAlgebra.sum_antidiagonal_invSqrtCoeff`: binomial coefficients $\binom{-1/2}{s}$.
- `CStarAlgebra.smoothPowerSeries`, `CStarAlgebra.smoothMatToCStar_smoothPowerSeries`,
  `CStarAlgebra.smoothInvOneSub`, `CStarAlgebra.smoothInvSqrtOneAdd`: smooth holomorphic
  functional calculus for $(1 - Z)^{-1}$ and $(1 + Z)^{-1/2}$ when $\|\iota_\theta(Z)\| < 1$.
- `CStarAlgebra.smoothRoundProj`: rounding self-adjoint near-projections
  ($\|\iota_\theta(A^2 - A)\| < 1/4$) to exact smooth self-adjoint projections.
- `CStarAlgebra.smoothMvn_of_cstarMvn`: lifting $C^*$-level stabilized Murray–von Neumann
  equivalence between smooth matrix projections to algebraic equivalence $V W = P$, $W V = Q$
  over `SmoothTorus n θ`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace CStarAlgebra

/-! ### Section 1: Matrix $C^*$-Embedding and Entrywise Bounds -/

section SmoothMatrixEmbed

/-- Faithful unital $*$-algebra embedding
$\mathrm{M}_m(\mathcal{A}_\theta^\infty) \to \mathrm{M}_m(A_\theta)$ into `CStarMatrix`. -/
noncomputable def smoothMatToCStar {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) :
    Matrix (Fin m) (Fin m) (SmoothTorus n θ) →⋆ₐ[ℂ]
      CStarMatrix (Fin m) (Fin m) (TorusModel n θ) where
  toFun X := CStarMatrix.ofMatrix (X.map (smoothToTorusModel hθ))
  map_one' := by
    ext i j
    simp only [CStarMatrix.ofMatrix_apply, Matrix.map_apply, Matrix.one_apply]
    change smoothToTorusModel hθ (if i = j then 1 else 0) =
      (1 : Matrix (Fin m) (Fin m) (TorusModel n θ)) i j
    split_ifs with h <;> simp [Matrix.one_apply, h]
  map_mul' X Y := by
    let e := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin m) (A := TorusModel n θ)
    change e ((X * Y).map (smoothToTorusModel hθ)) =
      e (X.map (smoothToTorusModel hθ)) * e (Y.map (smoothToTorusModel hθ))
    rw [← map_mul]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  map_zero' := by ext i j; simp
  map_add' X Y := by ext i j; simp
  commutes' c := by
    ext i j
    simp only [CStarMatrix.ofMatrix_apply, Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_zero]
    change smoothToTorusModel hθ (if i = j then c • 1 else 0) =
      (c • (1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ))) i j
    split_ifs with h
    · subst h
      rw [map_smul, map_one]
      change c • (1 : TorusModel n θ) =
        c • (1 : Matrix (Fin m) (Fin m) (TorusModel n θ)) i i
      simp
    · simp only [map_zero]
      change (0 : TorusModel n θ) = c • (1 : Matrix (Fin m) (Fin m) (TorusModel n θ)) i j
      simp [h]
  map_star' X := by
    ext i j
    simp only [CStarMatrix.ofMatrix_apply, Matrix.map_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, map_star]
    rfl

@[simp] lemma smoothMatToCStar_apply {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) (i j : Fin m) :
    smoothMatToCStar hθ X i j = smoothToTorusModel hθ (X i j) := rfl

lemma smoothMatToCStar_eq_ofMatrix {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) :
    smoothMatToCStar hθ X = CStarMatrix.ofMatrix (X.map (smoothToTorusModel hθ)) := rfl

/-- Injectivity of the matrix $*$-embedding `smoothMatToCStar hθ`. -/
theorem smoothMatToCStar_injective {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) : Function.Injective (smoothMatToCStar (m := m) hθ) := by
  intro X Y hXY
  refine Matrix.ext fun i j ↦ smoothToTorusModel_injective hθ ?_
  simpa only [smoothMatToCStar_apply] using congrArg (fun M ↦ M i j) hXY

/-- Operator-norm upper bound on a `CStarMatrix` by the sum of entry norms. -/
theorem norm_cstarMatrix_le_sum_entries {m : ℕ} {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (M : CStarMatrix (Fin m) (Fin m) A) :
    ‖M‖ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖M i j‖ := by
  rw [CStarMatrix.norm_def]
  refine (CStarMatrix.toCLM M).opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine (WithCStarModule.pi_norm_le_sum_norm _).trans ?_
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [CStarMatrix.toCLM_apply_eq_sum, Finset.sum_mul]
  change ‖∑ i : Fin m, v i * M i j‖ ≤ ∑ i : Fin m, ‖M i j‖ * ‖v‖
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [mul_comm ‖M i j‖ ‖v‖]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (WithCStarModule.norm_apply_le_norm v i) (norm_nonneg _))

/-- Operator-norm bound for a smooth matrix in terms of the entrywise $\ell^1$ norms. -/
lemma norm_smoothMatToCStar_le_sum_l1Norm {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) :
    ‖smoothMatToCStar hθ X‖ ≤ ∑ i : Fin m, ∑ j : Fin m, (X i j).l1Norm :=
  (norm_cstarMatrix_le_sum_entries _).trans <|
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      norm_smoothToTorusModel_le hθ (X i j)

/-- Each Fourier coefficient of an entry is bounded by the matrix $C^*$-norm. -/
lemma norm_coeff_entry_le_norm_smoothMatToCStar {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ))
    (i j : Fin m) (k : Fin n → ℤ) :
    ‖(X i j).coeff k‖ ≤ ‖smoothMatToCStar hθ X‖ :=
  (norm_coeff_le_norm_smoothToTorusModel hθ (X i j) k).trans
    (by simpa only [smoothMatToCStar_apply] using
      (CStarMatrix.norm_entry_le_norm (M := smoothMatToCStar hθ X) (i := i) (j := j)))

/-- Entrywise iterated coordinate derivation $\delta_a^j$ on matrices over `SmoothTorus n θ`. -/
noncomputable def matDerivPow {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (a : Fin n) (j : ℕ) (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) :
    Matrix (Fin m) (Fin m) (SmoothTorus n θ) :=
  X.map (SmoothTorus.derivPow a j)

@[simp] lemma matDerivPow_apply {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (a : Fin n) (j : ℕ) (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) (i l : Fin m) :
    matDerivPow a j X i l = SmoothTorus.derivPow a j (X i l) := rfl

@[simp] lemma matDerivPow_zero {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (a : Fin n) (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) :
    matDerivPow a 0 X = X := by ext i l; simp

@[simp] lemma matDerivPow_zero_mat {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (a : Fin n) (j : ℕ) :
    matDerivPow a j (0 : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) = 0 := by
  ext i l; simp

/-- Additivity of the entrywise iterated derivation `matDerivPow`. -/
lemma matDerivPow_add {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (a : Fin n) (j : ℕ) (X Y : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) :
    matDerivPow a j (X + Y) = matDerivPow a j X + matDerivPow a j Y := by
  ext i l; simp

/-- Scalar linearity of the entrywise iterated derivation `matDerivPow`. -/
lemma matDerivPow_smul {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (a : Fin n) (j : ℕ) (c : ℂ) (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) :
    matDerivPow a j (c • X) = c • matDerivPow a j X := by
  ext i l; simp

/-- Positive-order iterated derivations annihilate the identity matrix. -/
lemma matDerivPow_one_of_pos {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (a : Fin n) {j : ℕ} (hj : 0 < j) :
    matDerivPow a j (1 : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  ext i l k
  simp only [matDerivPow_apply, SmoothTorus.derivPow_coeff, Matrix.one_apply,
    Matrix.zero_apply, SmoothTorus.zero_coeff]
  split_ifs with h
  · simp only [SmoothTorus.one_coeff]
    split_ifs with hk
    · subst hk; simp
    · simp
  · simp

/-- Higher-order Leibniz rule for the entrywise iterated derivation `matDerivPow`. -/
lemma matDerivPow_mul {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (a : Fin n) (j : ℕ) (X Y : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) :
    matDerivPow a j (X * Y) =
      ∑ r ∈ Finset.range (j + 1),
        (j.choose r : ℂ) • (matDerivPow a r X * matDerivPow a (j - r) Y) := by
  ext i l
  simp only [matDerivPow_apply, Matrix.mul_apply, map_sum, Matrix.sum_apply, Matrix.smul_apply,
    SmoothTorus.derivPow_mul, Finset.smul_sum]
  rw [Finset.sum_comm]

/-- Interaction of `matDerivPow` with conjugate transpose (`(-1)^j` sign factor). -/
lemma matDerivPow_conjTranspose {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (a : Fin n) : ∀ (j : ℕ) (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ)),
      matDerivPow a j Xᴴ = (-1 : ℂ) ^ j • (matDerivPow a j X)ᴴ
  | 0, X => by simp
  | j + 1, X => by
    ext i l
    have hprev := congrFun (congrFun (matDerivPow_conjTranspose a j X) i) l
    simp only [matDerivPow_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      SmoothTorus.derivPow_succ] at hprev ⊢
    rw [hprev, map_smul, SmoothTorus.deriv_star, smul_neg, pow_succ', neg_one_mul, neg_smul]

end SmoothMatrixEmbed

/-! ### Section 2: Submultiplicative 1D $C^*$-Jet Norms -/

section SmoothJetNorm

/-- Submultiplicative 1D $C^*$-jet norm along coordinate derivation $\delta_a$ of order $M$ and
radius $r \ge 0$. -/
noncomputable def matJetNorm {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (a : Fin n) (M : ℕ) (r : ℝ)
    (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) : ℝ :=
  ∑ j ∈ Finset.range (M + 1),
    (r ^ j / (j.factorial : ℝ)) * ‖smoothMatToCStar hθ (matDerivPow a j X)‖

/-- Nonnegativity of `matJetNorm` for nonnegative radius $r \ge 0$. -/
lemma matJetNorm_nonneg {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (a : Fin n) (M : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) :
    0 ≤ matJetNorm hθ a M r X :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

@[simp] lemma matJetNorm_zero {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (a : Fin n) (M : ℕ) (r : ℝ) :
    matJetNorm hθ a M r (0 : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) = 0 := by
  simp [matJetNorm]

/-- The 1D jet norm of the identity matrix is at most $1$. -/
lemma matJetNorm_one_le_one {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (a : Fin n) (M : ℕ) (r : ℝ) :
    matJetNorm hθ a M r (1 : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) ≤ 1 := by
  rw [matJetNorm, Finset.sum_eq_single 0]
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, matDerivPow_zero,
      map_one]
    have hsq : ‖(1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ))‖ *
        ‖(1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ))‖ =
        ‖(1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ))‖ := by
      simpa using (CStarRing.norm_star_mul_self
        (x := (1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ)))).symm
    nlinarith [norm_nonneg (1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ))]
  · intro j _ hj
    rw [matDerivPow_one_of_pos a (Nat.pos_of_ne_zero hj), map_zero, norm_zero, mul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ M)) h0

/-- Triangle inequality for the 1D jet norm `matJetNorm`. -/
lemma matJetNorm_add_le {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (a : Fin n) (M : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (X Y : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) :
    matJetNorm hθ a M r (X + Y) ≤ matJetNorm hθ a M r X + matJetNorm hθ a M r Y := by
  rw [matJetNorm, matJetNorm, matJetNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [matDerivPow_add, map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

/-- Homogeneity of the 1D jet norm `matJetNorm` under complex scalar multiplication. -/
lemma matJetNorm_smul {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (a : Fin n) (M : ℕ) (r : ℝ) (c : ℂ)
    (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) :
    matJetNorm hθ a M r (c • X) = ‖c‖ * matJetNorm hθ a M r X := by
  rw [matJetNorm, matJetNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [matDerivPow_smul, map_smul, norm_smul]
  ring

/-- Invariance of the 1D jet norm `matJetNorm` under conjugate transpose. -/
lemma matJetNorm_conjTranspose {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (a : Fin n) (M : ℕ) (r : ℝ)
    (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) :
    matJetNorm hθ a M r Xᴴ = matJetNorm hθ a M r X := by
  rw [matJetNorm, matJetNorm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [matDerivPow_conjTranspose, map_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul]
  change (r ^ j / (j.factorial : ℝ)) * ‖smoothMatToCStar hθ (star (matDerivPow a j X))‖ = _
  rw [map_star, norm_star]

/-- Submultiplicativity of the 1D $C^*$-jet norm:
$N_{a, M, r}(XY) \le N_{a, M, r}(X) \, N_{a, M, r}(Y)$ for all $r \ge 0$. -/
theorem matJetNorm_mul_le {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (a : Fin n) (M : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (X Y : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) :
    matJetNorm hθ a M r (X * Y) ≤ matJetNorm hθ a M r X * matJetNorm hθ a M r Y := by
  let u : ℕ → ℝ := fun p ↦
    (r ^ p / (p.factorial : ℝ)) * ‖smoothMatToCStar hθ (matDerivPow a p X)‖
  let v : ℕ → ℝ := fun q ↦
    (r ^ q / (q.factorial : ℝ)) * ‖smoothMatToCStar hθ (matDerivPow a q Y)‖
  have hu : ∀ p, 0 ≤ u p := fun _ ↦ by positivity
  have hv : ∀ q, 0 ≤ v q := fun _ ↦ by positivity
  have hstep : ∀ j : ℕ,
      (r ^ j / (j.factorial : ℝ)) * ‖smoothMatToCStar hθ (matDerivPow a j (X * Y))‖ ≤
        ∑ p ∈ Finset.range (j + 1), u p * v (j - p) := fun j ↦ by
    rw [matDerivPow_mul, map_sum]
    calc (r ^ j / (j.factorial : ℝ)) *
            ‖∑ p ∈ Finset.range (j + 1), smoothMatToCStar hθ
              ((j.choose p : ℂ) • (matDerivPow a p X * matDerivPow a (j - p) Y))‖
        ≤ (r ^ j / (j.factorial : ℝ)) *
            ∑ p ∈ Finset.range (j + 1),
              ‖smoothMatToCStar hθ
                ((j.choose p : ℂ) • (matDerivPow a p X * matDerivPow a (j - p) Y))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ∑ p ∈ Finset.range (j + 1), (r ^ j / (j.factorial : ℝ)) *
            ‖smoothMatToCStar hθ
              ((j.choose p : ℂ) • (matDerivPow a p X * matDerivPow a (j - p) Y))‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ Finset.range (j + 1), u p * v (j - p) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpj : p ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          rw [map_smul, map_mul, norm_smul, Complex.norm_natCast]
          have hchoose : (r ^ j / (j.factorial : ℝ)) * (j.choose p : ℝ) =
              (r ^ p / (p.factorial : ℝ)) * (r ^ (j - p) / ((j - p).factorial : ℝ)) := by
            have hfac : (j.choose p : ℝ) * (p.factorial : ℝ) * ((j - p).factorial : ℝ) =
                (j.factorial : ℝ) := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial hpj
            have hpow : r ^ j = r ^ p * r ^ (j - p) := by
              rw [← pow_add, Nat.add_sub_of_le hpj]
            have hjp : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
            have hpp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
            have hqp : ((j - p).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - p))
            rw [hpow]
            field_simp [hjp, hpp, hqp]
            linear_combination (r ^ p * r ^ (j - p)) * hfac
          calc (r ^ j / (j.factorial : ℝ)) * ((j.choose p : ℝ) *
                ‖smoothMatToCStar hθ (matDerivPow a p X) *
                  smoothMatToCStar hθ (matDerivPow a (j - p) Y)‖)
              = ((r ^ p / (p.factorial : ℝ)) * (r ^ (j - p) / ((j - p).factorial : ℝ))) *
                  ‖smoothMatToCStar hθ (matDerivPow a p X) *
                    smoothMatToCStar hθ (matDerivPow a (j - p) Y)‖ := by
                rw [← mul_assoc, hchoose]
            _ ≤ ((r ^ p / (p.factorial : ℝ)) * (r ^ (j - p) / ((j - p).factorial : ℝ))) *
                  (‖smoothMatToCStar hθ (matDerivPow a p X)‖ *
                    ‖smoothMatToCStar hθ (matDerivPow a (j - p) Y)‖) :=
                mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
            _ = u p * v (j - p) := by simp only [u, v]; ring
  calc matJetNorm hθ a M r (X * Y)
      ≤ ∑ j ∈ Finset.range (M + 1), ∑ p ∈ Finset.range (j + 1), u p * v (j - p) :=
        Finset.sum_le_sum fun j _ ↦ hstep j
    _ = ∑ j ∈ Finset.range (M + 1), ∑ p ∈ Finset.range (M + 1),
          if p ≤ j then u p * v (j - p) else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j + 1 ≤ M + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        rw [← Finset.sum_subset (Finset.range_mono hjm) (fun p _ hp ↦ by
          have hgt : ¬(p ≤ j) := by
            simp only [Finset.mem_range, not_lt] at hp
            omega
          simp [hgt])]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpj : p ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        simp [hpj]
    _ = ∑ p ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
          if p ≤ j then u p * v (j - p) else 0 := Finset.sum_comm
    _ ≤ ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1), u p * v q := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hpM : p ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have hfilt : (∑ j ∈ Finset.range (M + 1), if p ≤ j then u p * v (j - p) else 0) =
            ∑ q ∈ Finset.range (M + 1 - p), u p * v q := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ ↦ j - p)
            (fun j hj ↦ by
              simp only [Finset.mem_filter, Finset.mem_range] at hj
              exact Finset.mem_range.mpr (by omega))
            (fun j₁ hj₁ j₂ hj₂ heq ↦ by
              simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
              omega)
            (fun q hq ↦ ⟨q + p, by
              simp only [Finset.mem_range] at hq
              simp only [Finset.mem_filter, Finset.mem_range]; omega, Nat.add_sub_cancel q p⟩)
            (fun _ _ ↦ rfl)
        rw [hfilt]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
          fun _ _ _ ↦ mul_nonneg (hu _) (hv _)
    _ = (∑ p ∈ Finset.range (M + 1), u p) * (∑ q ∈ Finset.range (M + 1), v q) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
    _ = matJetNorm hθ a M r X * matJetNorm hθ a M r Y := rfl

/-- Power submultiplicativity of `matJetNorm` for positive exponents $s \ge 1$. -/
lemma matJetNorm_pow_le {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (a : Fin n) (M : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) :
    ∀ s : ℕ, 1 ≤ s → matJetNorm hθ a M r (X ^ s) ≤ (matJetNorm hθ a M r X) ^ s
  | 0, h => by omega
  | 1, _ => by simp
  | s + 2, _ => by
    rw [pow_succ, pow_succ]
    exact (matJetNorm_mul_le hθ a M hr (X ^ (s + 1)) X).trans
      (mul_le_mul_of_nonneg_right (matJetNorm_pow_le hθ a M hr X (s + 1) (Nat.succ_pos s))
        (matJetNorm_nonneg hθ a M hr X))

/-- Geometric upper bound $N_{a, M, r}(X^s) \le q^s$ for all $s \in \mathbb{N}$. -/
lemma matJetNorm_pow_le_max {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (a : Fin n) (M : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) {q : ℝ}
    (hq : matJetNorm hθ a M r X ≤ q) :
    ∀ s : ℕ, matJetNorm hθ a M r (X ^ s) ≤ q ^ s
  | 0 => by simpa only [pow_zero] using matJetNorm_one_le_one hθ a M r
  | s + 1 =>
    (matJetNorm_pow_le hθ a M hr X (s + 1) (Nat.succ_pos s)).trans
      (pow_le_pow_left₀ (matJetNorm_nonneg hθ a M hr X) hq (s + 1))

/-- Linear bound $N_{a, M, r}(X) \le \|\iota_\theta(X)\| + r N_{a, M, 1}(X)$ for $r \in [0, 1]$. -/
lemma matJetNorm_le_base_add {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (a : Fin n) (M : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) :
    matJetNorm hθ a M r X ≤ ‖smoothMatToCStar hθ X‖ + r * matJetNorm hθ a M 1 X := by
  rw [matJetNorm, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_mul, matDerivPow_zero, add_comm]
  gcongr
  rw [matJetNorm, Finset.sum_range_succ', mul_add, Finset.mul_sum]
  have h0 : 0 ≤ r * ((1 ^ 0 / ((0 : ℕ).factorial : ℝ)) *
      ‖smoothMatToCStar hθ (matDerivPow a 0 X)‖) := by positivity
  calc ∑ j ∈ Finset.range M,
          (r ^ (j + 1) / ((j + 1).factorial : ℝ)) *
            ‖smoothMatToCStar hθ (matDerivPow a (j + 1) X)‖
      ≤ ∑ j ∈ Finset.range M,
          r * ((1 ^ (j + 1) / ((j + 1).factorial : ℝ)) *
            ‖smoothMatToCStar hθ (matDerivPow a (j + 1) X)‖) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpow : r ^ (j + 1) ≤ r := by
          rw [pow_succ']
          exact mul_le_of_le_one_right hr0 (pow_le_one₀ hr0 hr1)
        rw [one_pow]
        calc (r ^ (j + 1) / ((j + 1).factorial : ℝ)) *
                ‖smoothMatToCStar hθ (matDerivPow a (j + 1) X)‖
            ≤ (r / ((j + 1).factorial : ℝ)) *
                ‖smoothMatToCStar hθ (matDerivPow a (j + 1) X)‖ := by gcongr
          _ = r * ((1 / ((j + 1).factorial : ℝ)) *
                ‖smoothMatToCStar hθ (matDerivPow a (j + 1) X)‖) := by ring
    _ ≤ _ := by linarith

/-- Any smooth matrix with $C^*$-norm $\le \rho < 1$ has 1D jet norms $\le (1 + \rho)/2 < 1$
simultaneously along all coordinates $a \in \mathrm{Fin}\,n$ for a small positive radius $r$. -/
lemma exists_jetRadius {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (M : ℕ) (Z : Matrix (Fin m) (Fin m) (SmoothTorus n θ))
    {ρ : ℝ} (hZ : ‖smoothMatToCStar hθ Z‖ ≤ ρ) (hρ : ρ < 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ a : Fin n, matJetNorm hθ a M r Z ≤ (1 + ρ) / 2 := by
  let S : ℝ := 1 + ∑ a : Fin n, matJetNorm hθ a M 1 Z
  have hS : 0 < S := by
    have hnn : 0 ≤ ∑ a : Fin n, matJetNorm hθ a M 1 Z :=
      Finset.sum_nonneg fun a _ ↦ matJetNorm_nonneg hθ a M zero_le_one Z
    linarith
  let r : ℝ := min 1 ((1 - ρ) / (2 * S))
  have hr0 : 0 < r := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have hr1 : r ≤ 1 := min_le_left _ _
  refine ⟨r, hr0, hr1, fun a ↦ ?_⟩
  have ha_le : matJetNorm hθ a M 1 Z ≤ S := by
    have hsingle : matJetNorm hθ a M 1 Z ≤ ∑ b : Fin n, matJetNorm hθ b M 1 Z :=
      Finset.single_le_sum (f := fun b : Fin n ↦ matJetNorm hθ b M 1 Z)
        (fun b _ ↦ matJetNorm_nonneg hθ b M zero_le_one Z) (Finset.mem_univ a)
    linarith
  have hrS : r * matJetNorm hθ a M 1 Z ≤ (1 - ρ) / 2 := by
    calc r * matJetNorm hθ a M 1 Z
        ≤ ((1 - ρ) / (2 * S)) * S :=
          mul_le_mul (min_le_right _ _) ha_le (matJetNorm_nonneg hθ a M zero_le_one Z)
            (div_nonneg (by linarith) (by linarith))
      _ = (1 - ρ) / 2 := by field_simp [hS.ne']
  linarith [matJetNorm_le_base_add hθ a M hr0.le hr1 Z]

/-- Sobolev constant bounding entrywise weighted $\ell^1$-norm `wNorm d` from `matJetNorm`. -/
noncomputable def sobolevJetConst (n d : ℕ) (r : ℝ) : ℝ :=
  (∑' k : Fin n → ℤ, ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹) *
    (((n + 1 : ℕ) : ℝ) ^ (d + 2 * n) * (((d + 2 * n).factorial : ℝ) / r ^ (d + 2 * n)))

/-- Definitional unfolding of `sobolevJetConst`. -/
lemma sobolevJetConst_def (n d : ℕ) (r : ℝ) :
    sobolevJetConst n d r =
      (∑' k : Fin n → ℤ, ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹) *
        (((n + 1 : ℕ) : ℝ) ^ (d + 2 * n) *
          (((d + 2 * n).factorial : ℝ) / r ^ (d + 2 * n))) := rfl

/-- Nonnegativity of `sobolevJetConst` for positive jet radius $r > 0$. -/
lemma sobolevJetConst_nonneg (n d : ℕ) {r : ℝ} (hr : 0 < r) :
    0 ≤ sobolevJetConst n d r := by
  rw [sobolevJetConst_def]
  exact mul_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity)

/-- **1D Sobolev Control**: for $0 < r \le 1$, each entry's weighted $\ell^1$-norm `(X i j).wNorm d`
is bounded linearly by the $C^*$-norm plus the sum of 1D jet norms of order $d + 2n$. -/
theorem wNorm_entry_le_matJetNorm {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (d : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (X : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) (i j : Fin m) :
    (X i j).wNorm d ≤ sobolevJetConst n d r *
      (‖smoothMatToCStar hθ X‖ + ∑ a : Fin n, matJetNorm hθ a (d + 2 * n) r X) := by
  let M : ℕ := d + 2 * n
  let B : ℝ := ‖smoothMatToCStar hθ X‖ + ∑ a : Fin n, matJetNorm hθ a M r X
  have hB : 0 ≤ B := add_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun a _ ↦ matJetNorm_nonneg hθ a M hr0.le X)
  have hfac_ge : (1 : ℝ) ≤ (M.factorial : ℝ) / r ^ M := by
    rw [one_le_div (pow_pos hr0 M)]
    have h1 : r ^ M ≤ 1 := pow_le_one₀ hr0.le hr1
    have h2 : (1 : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
    linarith
  have hcoord : ∀ (a : Fin n) (k : Fin n → ℤ),
      ((k a).natAbs : ℝ) ^ M * ‖(X i j).coeff k‖ ≤
        ((M.factorial : ℝ) / r ^ M) * matJetNorm hθ a M r X := fun a k ↦ by
    have hnorm : ((k a).natAbs : ℝ) ^ M * ‖(X i j).coeff k‖ =
        ‖((matDerivPow a M X) i j).coeff k‖ := by
      rw [matDerivPow_apply, SmoothTorus.derivPow_coeff, norm_mul, norm_pow, Complex.norm_intCast]
      congr 2
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hterm : (r ^ M / (M.factorial : ℝ)) * ‖smoothMatToCStar hθ (matDerivPow a M X)‖ ≤
        matJetNorm hθ a M r X :=
      Finset.single_le_sum
        (f := fun p : ℕ ↦ (r ^ p / (p.factorial : ℝ)) *
          ‖smoothMatToCStar hθ (matDerivPow a p X)‖)
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self M))
    have hMpos : (0 : ℝ) < r ^ M / (M.factorial : ℝ) := by positivity
    have hle1 : ‖smoothMatToCStar hθ (matDerivPow a M X)‖ ≤
        ((M.factorial : ℝ) / r ^ M) * matJetNorm hθ a M r X := by
      have hmul := mul_le_mul_of_nonneg_left hterm
        (show (0 : ℝ) ≤ (M.factorial : ℝ) / r ^ M by positivity)
      have hcancel : ((M.factorial : ℝ) / r ^ M) * (r ^ M / (M.factorial : ℝ)) = 1 := by
        field_simp [(pow_pos hr0 M).ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M))]
      rwa [← mul_assoc, hcancel, one_mul] at hmul
    rw [hnorm]
    exact (norm_coeff_entry_le_norm_smoothMatToCStar hθ (matDerivPow a M X) i j k).trans hle1
  have hpt : ∀ k : Fin n → ℤ,
      (1 + (latLen k : ℝ)) ^ d * ‖(X i j).coeff k‖ ≤
        ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹ *
          ((((n + 1 : ℕ) : ℝ) ^ M * ((M.factorial : ℝ) / r ^ M)) * B) := fun k ↦ by
    have hbase : ‖(X i j).coeff k‖ ≤ ((M.factorial : ℝ) / r ^ M) * ‖smoothMatToCStar hθ X‖ :=
      (norm_coeff_entry_le_norm_smoothMatToCStar hθ X i j k).trans
        (le_mul_of_one_le_left (norm_nonneg _) hfac_ge)
    have hM_bound : (1 + (latLen k : ℝ)) ^ M * ‖(X i j).coeff k‖ ≤
        (((n + 1 : ℕ) : ℝ) ^ M * ((M.factorial : ℝ) / r ^ M)) * B := by
      calc (1 + (latLen k : ℝ)) ^ M * ‖(X i j).coeff k‖
          ≤ (((n + 1 : ℕ) : ℝ) ^ M * (1 + ∑ a : Fin n, ((k a).natAbs : ℝ) ^ M)) *
              ‖(X i j).coeff k‖ :=
            mul_le_mul_of_nonneg_right (one_add_latLen_pow_le_coord_sum M k) (norm_nonneg _)
        _ = ((n + 1 : ℕ) : ℝ) ^ M *
              (‖(X i j).coeff k‖ + ∑ a : Fin n, ((k a).natAbs : ℝ) ^ M * ‖(X i j).coeff k‖) := by
            rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ M *
              (((M.factorial : ℝ) / r ^ M) * ‖smoothMatToCStar hθ X‖ +
                ∑ a : Fin n, ((M.factorial : ℝ) / r ^ M) * matJetNorm hθ a M r X) :=
            mul_le_mul_of_nonneg_left
              (add_le_add hbase (Finset.sum_le_sum fun a _ ↦ hcoord a k)) (by positivity)
        _ = (((n + 1 : ℕ) : ℝ) ^ M * ((M.factorial : ℝ) / r ^ M)) * B := by
            rw [← Finset.mul_sum, ← mul_add]; ring
    have hpos : (0 : ℝ) < (1 + (latLen k : ℝ)) ^ (2 * n) := pow_pos (one_add_latLen_pos k) _
    have hpow : (1 + (latLen k : ℝ)) ^ d =
        ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹ * (1 + (latLen k : ℝ)) ^ M := by
      simp only [M, pow_add]
      field_simp [hpos.ne']
    rw [hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hM_bound (by positivity)
  have hsum_rhs : Summable fun k : Fin n → ℤ ↦
      ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹ *
        ((((n + 1 : ℕ) : ℝ) ^ M * ((M.factorial : ℝ) / r ^ M)) * B) :=
    (summable_inv_one_add_latLen_pow n).mul_right _
  calc (X i j).wNorm d
      ≤ ∑' k : Fin n → ℤ, ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹ *
          ((((n + 1 : ℕ) : ℝ) ^ M * ((M.factorial : ℝ) / r ^ M)) * B) :=
        ((X i j).summable_weight d).tsum_le_tsum hpt hsum_rhs
    _ = (∑' k : Fin n → ℤ, ((1 + (latLen k : ℝ)) ^ (2 * n))⁻¹) *
          ((((n + 1 : ℕ) : ℝ) ^ M * ((M.factorial : ℝ) / r ^ M)) * B) := tsum_mul_right
    _ = sobolevJetConst n d r * B := by rw [sobolevJetConst_def]; ring

end SmoothJetNorm

/-! ### Section 3: Binomial Series, Functional Calculus, Rounding, and Smooth MvN -/

section SmoothFunctionalCalculus

/-- Binomial series coefficient $\binom{-1/2}{s}$ for $(1 + z)^{-1/2}$. -/
noncomputable def invSqrtCoeff (s : ℕ) : ℝ := Ring.choose (-1 / 2 : ℝ) s

@[simp] lemma invSqrtCoeff_zero : invSqrtCoeff 0 = 1 := by
  simp [invSqrtCoeff]

/-- Recurrence relation for the binomial coefficients $\binom{-1/2}{s}$. -/
lemma invSqrtCoeff_succ (s : ℕ) :
    invSqrtCoeff (s + 1) = invSqrtCoeff s * (-(2 * (s : ℝ) + 1) / (2 * ((s : ℝ) + 1))) := by
  simp only [invSqrtCoeff, Ring.choose_eq_smul, smul_eq_mul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    pow_one, pow_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hs : ((s : ℝ) + 1) ≠ 0 := by positivity
  have hsf : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  field_simp [hs, hsf]
  ring

/-- Uniform bound $|\binom{-1/2}{s}| \le 1$ for every $s \in \mathbb{N}$. -/
lemma abs_invSqrtCoeff_le_one : ∀ s : ℕ, |invSqrtCoeff s| ≤ 1
  | 0 => by simp
  | s + 1 => by
    rw [invSqrtCoeff_succ, abs_mul]
    have hfac : |-(2 * (s : ℝ) + 1) / (2 * ((s : ℝ) + 1))| ≤ 1 := by
      rw [abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        div_le_one (by positivity)]
      linarith
    exact (mul_le_mul (abs_invSqrtCoeff_le_one s) hfac (abs_nonneg _) zero_le_one).trans
      (by norm_num)

/-- Cauchy-product identity $\sum_{p + q = k} \binom{-1/2}{p}\binom{-1/2}{q} = (-1)^k$. -/
lemma sum_antidiagonal_invSqrtCoeff (k : ℕ) :
    ∑ p ∈ Finset.antidiagonal k, invSqrtCoeff p.1 * invSqrtCoeff p.2 = (-1 : ℝ) ^ k := by
  have hcv := Ring.add_choose_eq (r := (-1 / 2 : ℝ)) (s := (-1 / 2 : ℝ)) k (Commute.all _ _)
  have hsum : (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -(1 : ℝ) := by norm_num
  have hneg : ∀ m : ℕ, Int.negOnePow (m : ℤ) • (1 : ℝ) = (-1 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Int.natCast_add, Int.natCast_one, Int.negOnePow_succ, Units.neg_smul, ih, pow_succ]
      ring
  rw [hsum, Ring.choose_neg, show (1 : ℝ) + (k : ℝ) - 1 = (k : ℝ) by ring, Ring.choose_natCast,
    Nat.choose_self, Nat.cast_one, hneg k] at hcv
  simpa only [invSqrtCoeff] using hcv.symm

/-- Summability of weighted seminorms `((Z ^ s) i j).wNorm d` when $\|\iota_\theta(Z)\| < 1$. -/
lemma summable_wNorm_pow_of_norm_lt_one {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (d : ℕ) {Z : Matrix (Fin m) (Fin m) (SmoothTorus n θ)}
    (hZ : ‖smoothMatToCStar hθ Z‖ < 1) (i j : Fin m) :
    Summable fun s : ℕ ↦ ((Z ^ s) i j).wNorm d := by
  obtain ⟨r, hr0, hr1, hjet⟩ := exists_jetRadius hθ (d + 2 * n) Z le_rfl hZ
  let q : ℝ := (1 + ‖smoothMatToCStar hθ Z‖) / 2
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by simp only [q]; linarith
  have hbase : ‖smoothMatToCStar hθ Z‖ ≤ q := by simp only [q]; linarith
  have hgeom : Summable fun s : ℕ ↦
      (sobolevJetConst n d r * (1 + (n : ℝ))) * q ^ s :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ ↦ SmoothTorus.wNorm_nonneg _ _) fun s ↦ ?_
  have hZpow : ‖smoothMatToCStar hθ (Z ^ s)‖ ≤ q ^ s := by
    rw [map_pow]
    cases s with
    | zero =>
      simp only [pow_zero]
      have h1 : ‖(1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ))‖ *
          ‖(1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ))‖ =
          ‖(1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ))‖ := by
        simpa using (CStarRing.norm_star_mul_self
          (x := (1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ)))).symm
      nlinarith [norm_nonneg (1 : CStarMatrix (Fin m) (Fin m) (TorusModel n θ))]
    | succ s =>
      exact (norm_pow_le' _ (Nat.succ_pos s)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hbase (s + 1))
  have hsum_jet : ∑ a : Fin n, matJetNorm hθ a (d + 2 * n) r (Z ^ s) ≤ (n : ℝ) * q ^ s := by
    calc ∑ a : Fin n, matJetNorm hθ a (d + 2 * n) r (Z ^ s)
        ≤ ∑ _a : Fin n, q ^ s :=
          Finset.sum_le_sum fun a _ ↦ matJetNorm_pow_le_max hθ a (d + 2 * n) hr0.le Z (hjet a) s
      _ = (n : ℝ) * q ^ s := by simp
  calc ((Z ^ s) i j).wNorm d
      ≤ sobolevJetConst n d r *
          (‖smoothMatToCStar hθ (Z ^ s)‖ + ∑ a : Fin n, matJetNorm hθ a (d + 2 * n) r (Z ^ s)) :=
        wNorm_entry_le_matJetNorm hθ d hr0 hr1 (Z ^ s) i j
    _ ≤ sobolevJetConst n d r * (q ^ s + (n : ℝ) * q ^ s) :=
        mul_le_mul_of_nonneg_left (add_le_add hZpow hsum_jet) (sobolevJetConst_nonneg n d hr0)
    _ = (sobolevJetConst n d r * (1 + (n : ℝ))) * q ^ s := by ring

/-- Smooth matrix power series $\sum_{s = 0}^\infty c_s Z^s$ in
$\mathrm{M}_m(\mathcal{A}_\theta^\infty)$ for bounded coefficients $\|c_s\| \le 1$ and smooth
matrix $Z$ with $\|\iota_\theta(Z)\|_{C^*} < 1$. -/
noncomputable def smoothPowerSeries {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (c : ℕ → ℂ) (hc : ∀ s, ‖c s‖ ≤ 1)
    (Z : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) (hZ : ‖smoothMatToCStar hθ Z‖ < 1) :
    Matrix (Fin m) (Fin m) (SmoothTorus n θ) :=
  Matrix.of fun i j ↦
    ⟨fun k ↦ ∑' s : ℕ, c s * ((Z ^ s) i j).coeff k, fun d ↦ by
      have hprod : Summable fun p : ℕ × (Fin n → ℤ) ↦
          (1 + (latLen p.2 : ℝ)) ^ d * ‖c p.1 * ((Z ^ p.1) i j).coeff p.2‖ := by
        refine (summable_prod_of_nonneg fun _ ↦ by positivity).mpr ⟨fun s ↦ ?_, ?_⟩
        · refine (((Z ^ s) i j).summable_weight d).of_nonneg_of_le (fun _ ↦ by positivity)
            fun k ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (norm_nonneg _) (hc s)) (by positivity)
        · refine (summable_wNorm_pow_of_norm_lt_one hθ d hZ i j).of_nonneg_of_le
            (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) fun s ↦ ?_
          refine ((((Z ^ s) i j).summable_weight d).of_nonneg_of_le (fun _ ↦ by positivity)
            fun k ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left
                (mul_le_of_le_one_left (norm_nonneg _) (hc s)) (by positivity)).tsum_le_tsum
            (fun k ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left
                (mul_le_of_le_one_left (norm_nonneg _) (hc s)) (by positivity))
            (((Z ^ s) i j).summable_weight d)
      have hswap : Summable fun p : (Fin n → ℤ) × ℕ ↦
          (1 + (latLen p.1 : ℝ)) ^ d * ‖c p.2 * ((Z ^ p.2) i j).coeff p.1‖ :=
        (Equiv.prodComm (Fin n → ℤ) ℕ).summable_iff.mpr hprod
      have hiter := (summable_prod_of_nonneg fun _ ↦ by positivity).mp hswap
      refine hiter.2.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      have hsk : Summable fun s : ℕ ↦ ‖c s * ((Z ^ s) i j).coeff k‖ :=
        (hiter.1 k).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun s ↦
          le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_one_add_latLen k))
      calc (1 + (latLen k : ℝ)) ^ d * ‖∑' s : ℕ, c s * ((Z ^ s) i j).coeff k‖
          ≤ (1 + (latLen k : ℝ)) ^ d * ∑' s : ℕ, ‖c s * ((Z ^ s) i j).coeff k‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsk) (by positivity)
        _ = ∑' s : ℕ, (1 + (latLen k : ℝ)) ^ d * ‖c s * ((Z ^ s) i j).coeff k‖ :=
            tsum_mul_left.symm⟩

/-- Fourier coefficient formula for entries of `smoothPowerSeries`. -/
lemma smoothPowerSeries_coeff {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (c : ℕ → ℂ) (hc : ∀ s, ‖c s‖ ≤ 1)
    (Z : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) (hZ : ‖smoothMatToCStar hθ Z‖ < 1)
    (i j : Fin m) (k : Fin n → ℤ) :
    (smoothPowerSeries hθ c hc Z hZ i j).coeff k =
      ∑' s : ℕ, c s * ((Z ^ s) i j).coeff k := rfl

/-- Absolute summability of $\sum_{s = 0}^\infty c_s z^s$ in a normed $\mathbb{C}$-algebra when
$\|c_s\| \le 1$ and $\|z\| < 1$. -/
lemma summable_norm_smul_pow {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (c : ℕ → ℂ) (hc : ∀ s, ‖c s‖ ≤ 1) {z : A} (hz : ‖z‖ < 1) :
    Summable fun s : ℕ ↦ ‖c s • z ^ s‖ := by
  have h1 : Summable fun s : ℕ ↦ max ‖(1 : A)‖ 1 * ‖z‖ ^ s :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _
  refine h1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  rw [norm_smul]
  have hpow : ‖z ^ s‖ ≤ max ‖(1 : A)‖ 1 * ‖z‖ ^ s := by
    cases s with
    | zero => simp
    | succ s =>
      exact (norm_pow_le' z (Nat.succ_pos s)).trans
        (le_mul_of_one_le_left (by positivity) (le_max_right _ _))
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc s)).trans hpow

/-- The $C^*$-image of `smoothPowerSeries` equals the norm-convergent $C^*$-power series
$\sum_{s = 0}^\infty c_s \iota_\theta(Z)^s$. -/
theorem smoothMatToCStar_smoothPowerSeries {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (c : ℕ → ℂ) (hc : ∀ s, ‖c s‖ ≤ 1)
    (Z : Matrix (Fin m) (Fin m) (SmoothTorus n θ)) (hZ : ‖smoothMatToCStar hθ Z‖ < 1) :
    smoothMatToCStar hθ (smoothPowerSeries hθ c hc Z hZ) =
      ∑' s : ℕ, c s • (smoothMatToCStar hθ Z) ^ s := by
  ext i j
  have hsum_mat : Summable fun s : ℕ ↦ ‖c s • (smoothMatToCStar hθ Z) ^ s‖ :=
    summable_norm_smul_pow c hc hZ
  let ev : CStarMatrix (Fin m) (Fin m) (TorusModel n θ) →+ TorusModel n θ :=
    { toFun := fun M ↦ M i j
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hev_cont : Continuous ev := by
    refine continuous_iff_continuousAt.mpr fun M ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun N hMN ↦ ?_⟩
    rw [dist_eq_norm] at hMN ⊢
    exact (CStarMatrix.norm_entry_le_norm (M := N - M) (i := i) (j := j)).trans_lt hMN
  have hrhs : (∑' s : ℕ, c s • (smoothMatToCStar hθ Z) ^ s) i j =
      ∑' s : ℕ, c s • smoothToTorusModel hθ ((Z ^ s) i j) := by
    have hmap := (hsum_mat.of_norm.hasSum.map ev hev_cont).tsum_eq.symm
    refine hmap.trans (tsum_congr fun s ↦ ?_)
    change (c s • (smoothMatToCStar hθ Z) ^ s) i j = _
    rw [← map_pow, ← map_smul, smoothMatToCStar_apply, Matrix.smul_apply, map_smul]
  rw [hrhs, smoothMatToCStar_apply, smoothToTorusModel_apply]
  let F : ℕ × (Fin n → ℤ) → TorusModel n θ :=
    fun p ↦ (c p.1 * ((Z ^ p.1) i j).coeff p.2) • weylBasis n θ p.2
  have hF_norm : Summable fun p : ℕ × (Fin n → ℤ) ↦ ‖F p‖ := by
    have hprod : Summable fun p : ℕ × (Fin n → ℤ) ↦
        (1 + (latLen p.2 : ℝ)) ^ 0 * ‖((Z ^ p.1) i j).coeff p.2‖ :=
      (summable_prod_of_nonneg fun _ ↦ by positivity).mpr
        ⟨fun s ↦ ((Z ^ s) i j).summable_weight 0, summable_wNorm_pow_of_norm_lt_one hθ 0 hZ i j⟩
    refine hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    simp only [F, pow_zero, one_mul, norm_smul, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (norm_weylBasis_le_one n θ p.2)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hc p.1))
  have hF : Summable F := hF_norm.of_norm
  have hFswap : Summable (fun p : (Fin n → ℤ) × ℕ ↦ F (p.2, p.1)) :=
    (Equiv.prodComm (Fin n → ℤ) ℕ).summable_iff.mpr hF
  have hcomm : (∑' k : Fin n → ℤ, ∑' s : ℕ, (c s * ((Z ^ s) i j).coeff k) • weylBasis n θ k) =
      ∑' s : ℕ, ∑' k : Fin n → ℤ, (c s * ((Z ^ s) i j).coeff k) • weylBasis n θ k := by
    calc (∑' k : Fin n → ℤ, ∑' s : ℕ, F (s, k))
        = ∑' p : (Fin n → ℤ) × ℕ, F (p.2, p.1) := hFswap.tsum_prod.symm
      _ = ∑' p : ℕ × (Fin n → ℤ), F p := (Equiv.prodComm (Fin n → ℤ) ℕ).tsum_eq F
      _ = ∑' s : ℕ, ∑' k : Fin n → ℤ, F (s, k) := hF.tsum_prod
  have hLHS : (∑' k : Fin n → ℤ, (smoothPowerSeries hθ c hc Z hZ i j).coeff k • weylBasis n θ k) =
      ∑' k : Fin n → ℤ, ∑' s : ℕ, (c s * ((Z ^ s) i j).coeff k) • weylBasis n θ k := by
    refine tsum_congr fun k ↦ ?_
    rw [smoothPowerSeries_coeff]
    have hsk : Summable fun s : ℕ ↦ c s * ((Z ^ s) i j).coeff k := by
      have h0 : Summable fun s : ℕ ↦ ‖c s * ((Z ^ s) i j).coeff k‖ :=
        (summable_wNorm_pow_of_norm_lt_one hθ 0 hZ i j).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          fun s ↦ by
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hc s)).trans
              (((Z ^ s) i j).norm_coeff_le_l1Norm k)
      exact h0.of_norm
    exact (hsk.hasSum.smul_const (weylBasis n θ k)).tsum_eq.symm
  have hRHS : (∑' s : ℕ, c s • smoothToTorusModel hθ ((Z ^ s) i j)) =
      ∑' s : ℕ, ∑' k : Fin n → ℤ, (c s * ((Z ^ s) i j).coeff k) • weylBasis n θ k := by
    refine tsum_congr fun s ↦ ?_
    rw [smoothToTorusModel_apply]
    have hks : Summable fun k : Fin n → ℤ ↦ ((Z ^ s) i j).coeff k • weylBasis n θ k :=
      ((((Z ^ s) i j).summable_norm_coeff).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_weylBasis_le_one n θ k)).of_norm
    have hsm : c s • ∑' k : Fin n → ℤ, ((Z ^ s) i j).coeff k • weylBasis n θ k =
        ∑' k : Fin n → ℤ, c s • (((Z ^ s) i j).coeff k • weylBasis n θ k) :=
      (hks.hasSum.const_smul (c s)).tsum_eq.symm
    rw [hsm]
    exact tsum_congr fun k ↦ by rw [smul_smul]
  exact hLHS.trans (hcomm.trans hRHS.symm)

private lemma one_sub_mul_tsum_pow {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {z : A} (hz : ‖z‖ < 1) :
    (1 - z) * (∑' s : ℕ, z ^ s) = 1 ∧ (∑' s : ℕ, z ^ s) * (1 - z) = 1 := by
  have hsum : Summable fun s : ℕ ↦ ‖z ^ s‖ := by
    simpa only [one_smul] using summable_norm_smul_pow (fun _ ↦ (1 : ℂ)) (fun _ ↦ by simp) hz
  have hS : Summable fun s : ℕ ↦ z ^ s := hsum.of_norm
  have hshift : (∑' s : ℕ, z ^ s) = 1 + ∑' s : ℕ, z ^ (s + 1) := by
    rw [hS.tsum_eq_zero_add, pow_zero]
  have hL : z * (∑' s : ℕ, z ^ s) = ∑' s : ℕ, z ^ (s + 1) := by
    rw [(hS.hasSum.mul_left z).tsum_eq.symm]
    exact tsum_congr fun s ↦ (pow_succ' z s).symm
  have hR : (∑' s : ℕ, z ^ s) * z = ∑' s : ℕ, z ^ (s + 1) := by
    rw [(hS.hasSum.mul_right z).tsum_eq.symm]
    exact tsum_congr fun s ↦ (pow_succ z s).symm
  constructor
  · rw [sub_mul, one_mul, hL, hshift]; abel
  · rw [mul_sub, mul_one, hR, hshift]; abel

/-- Smooth inverse $(1 - Z)^{-1} = \sum_{s = 0}^\infty Z^s$ for $\|\iota_\theta(Z)\| < 1$. -/
noncomputable def smoothInvOneSub {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Z : Matrix (Fin m) (Fin m) (SmoothTorus n θ))
    (hZ : ‖smoothMatToCStar hθ Z‖ < 1) : Matrix (Fin m) (Fin m) (SmoothTorus n θ) :=
  smoothPowerSeries hθ (fun _ ↦ (1 : ℂ)) (fun _ ↦ by simp) Z hZ

/-- Left and right inverse identities for `smoothInvOneSub`: $(1 - Z)(1 - Z)^{-1} = 1$. -/
lemma smoothInvOneSub_mul {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Z : Matrix (Fin m) (Fin m) (SmoothTorus n θ))
    (hZ : ‖smoothMatToCStar hθ Z‖ < 1) :
    (1 - Z) * smoothInvOneSub hθ Z hZ = 1 ∧ smoothInvOneSub hθ Z hZ * (1 - Z) = 1 := by
  have hι : smoothMatToCStar hθ (smoothInvOneSub hθ Z hZ) =
      ∑' s : ℕ, (smoothMatToCStar hθ Z) ^ s := by
    rw [smoothInvOneSub, smoothMatToCStar_smoothPowerSeries]
    simp only [one_smul]
  have ⟨h1, h2⟩ := one_sub_mul_tsum_pow hZ
  exact ⟨smoothMatToCStar_injective hθ (by rw [map_mul, map_sub, map_one, hι, h1]),
    smoothMatToCStar_injective hθ (by rw [map_mul, map_sub, map_one, hι, h2])⟩

/-- Perturbation bound $\|(1 - Z)^{-1} - 1\| \le \|Z\| / (1 - \|Z\|)$ in the $C^*$-norm. -/
lemma norm_smoothInvOneSub_sub_one_le {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Z : Matrix (Fin m) (Fin m) (SmoothTorus n θ))
    (hZ : ‖smoothMatToCStar hθ Z‖ < 1) :
    ‖smoothMatToCStar hθ (smoothInvOneSub hθ Z hZ - 1)‖ ≤
      ‖smoothMatToCStar hθ Z‖ / (1 - ‖smoothMatToCStar hθ Z‖) := by
  have hsum : Summable fun s : ℕ ↦ ‖(smoothMatToCStar hθ Z) ^ s‖ := by
    simpa only [one_smul] using summable_norm_smul_pow (fun _ ↦ (1 : ℂ)) (fun _ ↦ by simp) hZ
  have hsub : smoothMatToCStar hθ (smoothInvOneSub hθ Z hZ - 1) =
      ∑' s : ℕ, (smoothMatToCStar hθ Z) ^ (s + 1) := by
    rw [map_sub, map_one, smoothInvOneSub, smoothMatToCStar_smoothPowerSeries]
    simp only [one_smul]
    rw [hsum.of_norm.tsum_eq_zero_add, pow_zero, add_sub_cancel_left]
  rw [hsub]
  have hshift : Summable fun s : ℕ ↦ ‖(smoothMatToCStar hθ Z) ^ (s + 1)‖ :=
    (summable_nat_add_iff 1).mpr hsum
  have hgeom : Summable fun s : ℕ ↦ ‖smoothMatToCStar hθ Z‖ * ‖smoothMatToCStar hθ Z‖ ^ s :=
    (summable_geometric_of_lt_one (norm_nonneg _) hZ).mul_left _
  calc ‖∑' s : ℕ, (smoothMatToCStar hθ Z) ^ (s + 1)‖
      ≤ ∑' s : ℕ, ‖(smoothMatToCStar hθ Z) ^ (s + 1)‖ := norm_tsum_le_tsum_norm hshift
    _ ≤ ∑' s : ℕ, ‖smoothMatToCStar hθ Z‖ * ‖smoothMatToCStar hθ Z‖ ^ s :=
        hshift.tsum_le_tsum (fun s ↦ by
          rw [← pow_succ']
          exact norm_pow_le' _ (Nat.succ_pos s)) hgeom
    _ = ‖smoothMatToCStar hθ Z‖ / (1 - ‖smoothMatToCStar hθ Z‖) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hZ, div_eq_mul_inv]

/-- Smooth inverse square root $(1 + Z)^{-1/2} = \sum_{s = 0}^\infty \binom{-1/2}{s} Z^s$
for $\|\iota_\theta(Z)\| < 1$. -/
noncomputable def smoothInvSqrtOneAdd {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Z : Matrix (Fin m) (Fin m) (SmoothTorus n θ))
    (hZ : ‖smoothMatToCStar hθ Z‖ < 1) : Matrix (Fin m) (Fin m) (SmoothTorus n θ) :=
  smoothPowerSeries hθ (fun s ↦ (invSqrtCoeff s : ℂ))
    (fun s ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_invSqrtCoeff_le_one s) Z hZ

/-- Defining square-inverse identity $(1 + Z) \cdot ((1 + Z)^{-1/2})^2 = 1$. -/
lemma smoothInvSqrtOneAdd_sq {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Z : Matrix (Fin m) (Fin m) (SmoothTorus n θ))
    (hZ : ‖smoothMatToCStar hθ Z‖ < 1) :
    (1 + Z) * (smoothInvSqrtOneAdd hθ Z hZ * smoothInvSqrtOneAdd hθ Z hZ) = 1 := by
  let z := smoothMatToCStar hθ Z
  let f : ℕ → CStarMatrix (Fin m) (Fin m) (TorusModel n θ) :=
    fun s ↦ (invSqrtCoeff s : ℂ) • z ^ s
  have hf : Summable fun s ↦ ‖f s‖ :=
    summable_norm_smul_pow (fun s ↦ (invSqrtCoeff s : ℂ))
      (fun s ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_invSqrtCoeff_le_one s) hZ
  have hι : smoothMatToCStar hθ (smoothInvSqrtOneAdd hθ Z hZ) = ∑' s, f s :=
    smoothMatToCStar_smoothPowerSeries hθ _ _ Z hZ
  have hneg_pow : ∀ k : ℕ, ((-1 : ℂ) ^ k) • z ^ k = (-z) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, mul_smul, neg_smul, one_smul, smul_neg, ← smul_mul_assoc, ih,
        pow_succ (-z), mul_neg]
  have hsq : (∑' s, f s) * (∑' s, f s) = ∑' k : ℕ, (-z) ^ k := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hf]
    refine tsum_congr fun k ↦ ?_
    have hterm : ∑ p ∈ Finset.antidiagonal k, f p.1 * f p.2 =
        ((∑ p ∈ Finset.antidiagonal k, invSqrtCoeff p.1 * invSqrtCoeff p.2 : ℝ) : ℂ) • z ^ k := by
      push_cast
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [f, smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.mp hp]
    rw [hterm, sum_antidiagonal_invSqrtCoeff k, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, hneg_pow k]
  have hneg : ‖-z‖ < 1 := by rwa [norm_neg]
  have h1 := (one_sub_mul_tsum_pow hneg).1
  rw [sub_neg_eq_add] at h1
  exact smoothMatToCStar_injective hθ (by rw [map_mul, map_mul, map_add, map_one, hι, hsq, h1])

/-- Any matrix commuting with $Z$ also commutes with $(1 + Z)^{-1/2}$. -/
lemma smoothInvSqrtOneAdd_comm {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) {A Z : Matrix (Fin m) (Fin m) (SmoothTorus n θ)}
    (hZ : ‖smoothMatToCStar hθ Z‖ < 1) (hcomm : A * Z = Z * A) :
    A * smoothInvSqrtOneAdd hθ Z hZ = smoothInvSqrtOneAdd hθ Z hZ * A := by
  have hpow : ∀ s : ℕ, A * Z ^ s = Z ^ s * A := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcomm, ← mul_assoc]
  have hsum : Summable fun s : ℕ ↦ ‖(invSqrtCoeff s : ℂ) • (smoothMatToCStar hθ Z) ^ s‖ :=
    summable_norm_smul_pow _
      (fun s ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_invSqrtCoeff_le_one s) hZ
  refine smoothMatToCStar_injective hθ ?_
  rw [map_mul, map_mul, smoothInvSqrtOneAdd, smoothMatToCStar_smoothPowerSeries]
  rw [(hsum.of_norm.hasSum.mul_left (smoothMatToCStar hθ A)).tsum_eq.symm,
    (hsum.of_norm.hasSum.mul_right (smoothMatToCStar hθ A)).tsum_eq.symm]
  refine tsum_congr fun s ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, ← map_pow, ← map_mul, hpow s, map_mul]

/-- Self-adjointness of $(1 + Z)^{-1/2}$ when $Z = Z^*$. -/
lemma smoothInvSqrtOneAdd_conjTranspose {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) {Z : Matrix (Fin m) (Fin m) (SmoothTorus n θ)}
    (hZ : ‖smoothMatToCStar hθ Z‖ < 1) (hsa : Zᴴ = Z) :
    (smoothInvSqrtOneAdd hθ Z hZ)ᴴ = smoothInvSqrtOneAdd hθ Z hZ := by
  have hsum : Summable fun s : ℕ ↦ ‖(invSqrtCoeff s : ℂ) • (smoothMatToCStar hθ Z) ^ s‖ :=
    summable_norm_smul_pow _
      (fun s ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_invSqrtCoeff_le_one s) hZ
  have hstar_z : star (smoothMatToCStar hθ Z) = smoothMatToCStar hθ Z := by
    rw [← map_star]; exact congrArg (smoothMatToCStar hθ) hsa
  refine smoothMatToCStar_injective hθ ?_
  change smoothMatToCStar hθ (star (smoothInvSqrtOneAdd hθ Z hZ)) = _
  rw [map_star, smoothInvSqrtOneAdd, smoothMatToCStar_smoothPowerSeries]
  have hmap : star (∑' s : ℕ, (invSqrtCoeff s : ℂ) • (smoothMatToCStar hθ Z) ^ s) =
      ∑' s : ℕ, star ((invSqrtCoeff s : ℂ) • (smoothMatToCStar hθ Z) ^ s) :=
    (hsum.of_norm.hasSum.map
      (starAddEquiv (R := CStarMatrix (Fin m) (Fin m) (TorusModel n θ))).toAddMonoidHom
      continuous_star).tsum_eq.symm
  rw [hmap]
  refine tsum_congr fun s ↦ ?_
  simp only [star_smul, Complex.star_def, Complex.conj_ofReal, star_pow, hstar_z]

/-- Perturbation bound $\|(1 + Z)^{-1/2} - 1\| \le \|Z\| / (1 - \|Z\|)$ in the $C^*$-norm. -/
lemma norm_smoothInvSqrtOneAdd_sub_one_le {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (Z : Matrix (Fin m) (Fin m) (SmoothTorus n θ))
    (hZ : ‖smoothMatToCStar hθ Z‖ < 1) :
    ‖smoothMatToCStar hθ (smoothInvSqrtOneAdd hθ Z hZ - 1)‖ ≤
      ‖smoothMatToCStar hθ Z‖ / (1 - ‖smoothMatToCStar hθ Z‖) := by
  have hsum : Summable fun s : ℕ ↦ ‖(invSqrtCoeff s : ℂ) • (smoothMatToCStar hθ Z) ^ s‖ :=
    summable_norm_smul_pow _
      (fun s ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_invSqrtCoeff_le_one s) hZ
  have hsub : smoothMatToCStar hθ (smoothInvSqrtOneAdd hθ Z hZ - 1) =
      ∑' s : ℕ, (invSqrtCoeff (s + 1) : ℂ) • (smoothMatToCStar hθ Z) ^ (s + 1) := by
    rw [map_sub, map_one, smoothInvSqrtOneAdd, smoothMatToCStar_smoothPowerSeries]
    rw [hsum.of_norm.tsum_eq_zero_add, invSqrtCoeff_zero, Complex.ofReal_one, pow_zero, one_smul,
      add_sub_cancel_left]
  rw [hsub]
  have hshift : Summable fun s : ℕ ↦
      ‖(invSqrtCoeff (s + 1) : ℂ) • (smoothMatToCStar hθ Z) ^ (s + 1)‖ :=
    (summable_nat_add_iff 1).mpr hsum
  have hgeom : Summable fun s : ℕ ↦ ‖smoothMatToCStar hθ Z‖ * ‖smoothMatToCStar hθ Z‖ ^ s :=
    (summable_geometric_of_lt_one (norm_nonneg _) hZ).mul_left _
  calc ‖∑' s : ℕ, (invSqrtCoeff (s + 1) : ℂ) • (smoothMatToCStar hθ Z) ^ (s + 1)‖
      ≤ ∑' s : ℕ, ‖(invSqrtCoeff (s + 1) : ℂ) • (smoothMatToCStar hθ Z) ^ (s + 1)‖ :=
        norm_tsum_le_tsum_norm hshift
    _ ≤ ∑' s : ℕ, ‖smoothMatToCStar hθ Z‖ * ‖smoothMatToCStar hθ Z‖ ^ s :=
        hshift.tsum_le_tsum (fun s ↦ by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, ← pow_succ']
          exact (mul_le_of_le_one_left (norm_nonneg _) (abs_invSqrtCoeff_le_one _)).trans
            (norm_pow_le' _ (Nat.succ_pos s))) hgeom
    _ = ‖smoothMatToCStar hθ Z‖ / (1 - ‖smoothMatToCStar hθ Z‖) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hZ, div_eq_mul_inv]

/-- Smooth projection rounding: sends a smooth matrix $A$ with
$\|\iota_\theta(A^2 - A)\|_{C^*} < 1/4$ to
$Q = \frac{1}{2}(1 + (2A - 1)(1 + 4(A^2 - A))^{-1/2})$, which is an exact smooth
self-adjoint projection whenever $A = A^*$. -/
noncomputable def smoothRoundProj {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (A : Matrix (Fin m) (Fin m) (SmoothTorus n θ))
    (hA : ‖smoothMatToCStar hθ (A * A - A)‖ < 1 / 4) :
    Matrix (Fin m) (Fin m) (SmoothTorus n θ) :=
  let Z : Matrix (Fin m) (Fin m) (SmoothTorus n θ) := (4 : ℂ) • (A * A - A)
  have hZ : ‖smoothMatToCStar hθ Z‖ < 1 := by
    simp only [Z, map_smul, norm_smul, Complex.norm_ofNat]
    linarith
  (1 / 2 : ℂ) • (1 + ((2 : ℂ) • A - 1) * smoothInvSqrtOneAdd hθ Z hZ)

/-- `smoothRoundProj hθ A hA` is an exact self-adjoint projection when $A = A^*$. -/
lemma smoothRoundProj_isStarProjection {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) {A : Matrix (Fin m) (Fin m) (SmoothTorus n θ)}
    (hsa : Aᴴ = A) (hA : ‖smoothMatToCStar hθ (A * A - A)‖ < 1 / 4) :
    IsStarProjection (smoothRoundProj hθ A hA) := by
  let Z : Matrix (Fin m) (Fin m) (SmoothTorus n θ) := (4 : ℂ) • (A * A - A)
  have hZ : ‖smoothMatToCStar hθ Z‖ < 1 := by
    simp only [Z, map_smul, norm_smul, Complex.norm_ofNat]; linarith
  let Y := smoothInvSqrtOneAdd hθ Z hZ
  have hZsa : Zᴴ = Z := by
    simp only [Z, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      hsa, Complex.star_def, map_ofNat]
  have hYsa : Yᴴ = Y := smoothInvSqrtOneAdd_conjTranspose hθ hZ hZsa
  have hAZ : A * Z = Z * A := by
    simp only [Z, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc]
  have hAY : A * Y = Y * A := smoothInvSqrtOneAdd_comm hθ hZ hAZ
  have hBcomm : ((2 : ℂ) • A - 1) * Y = Y * ((2 : ℂ) • A - 1) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hAY]
  have hBsq : ((2 : ℂ) • A - 1) * ((2 : ℂ) • A - 1) = 1 + Z := by
    simp only [Z, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      smul_sub]
    rw [show (2 * 2 : ℂ) = 4 by norm_num]
    module
  have hBYsq : (((2 : ℂ) • A - 1) * Y) * (((2 : ℂ) • A - 1) * Y) = 1 := by
    calc (((2 : ℂ) • A - 1) * Y) * (((2 : ℂ) • A - 1) * Y)
        = ((2 : ℂ) • A - 1) * (Y * ((2 : ℂ) • A - 1)) * Y := by simp only [mul_assoc]
      _ = ((2 : ℂ) • A - 1) * (((2 : ℂ) • A - 1) * Y) * Y := by rw [← hBcomm]
      _ = (((2 : ℂ) • A - 1) * ((2 : ℂ) • A - 1)) * (Y * Y) := by simp only [mul_assoc]
      _ = (1 + Z) * (Y * Y) := by rw [hBsq]
      _ = 1 := smoothInvSqrtOneAdd_sq hθ Z hZ
  have hQ_eq : smoothRoundProj hθ A hA = (1 / 2 : ℂ) • (1 + ((2 : ℂ) • A - 1) * Y) := rfl
  refine ⟨?_, ?_⟩
  · change smoothRoundProj hθ A hA * smoothRoundProj hθ A hA = smoothRoundProj hθ A hA
    rw [hQ_eq, smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hBYsq]
    have hsum : (1 + ((2 : ℂ) • A - 1) * Y) + (((2 : ℂ) • A - 1) * Y + 1) =
        (2 : ℂ) • (1 + ((2 : ℂ) • A - 1) * Y) := by module
    rw [hsum, smul_smul]
    norm_num
  · change (smoothRoundProj hθ A hA)ᴴ = smoothRoundProj hθ A hA
    rw [hQ_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, hYsa, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hsa]
    simp only [Complex.star_def, map_div₀, map_one, map_ofNat]
    rw [← hBcomm]

/-- $C^*$-norm distance bound between `smoothRoundProj hθ A hA` and $A$. -/
lemma norm_smoothRoundProj_sub_le {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (A : Matrix (Fin m) (Fin m) (SmoothTorus n θ))
    (hA : ‖smoothMatToCStar hθ (A * A - A)‖ < 1 / 4) :
    ‖smoothMatToCStar hθ (smoothRoundProj hθ A hA - A)‖ ≤
      (1 / 2) * ‖smoothMatToCStar hθ ((2 : ℂ) • A - 1)‖ *
        (4 * ‖smoothMatToCStar hθ (A * A - A)‖ / (1 - 4 * ‖smoothMatToCStar hθ (A * A - A)‖)) := by
  let Z : Matrix (Fin m) (Fin m) (SmoothTorus n θ) := (4 : ℂ) • (A * A - A)
  have hZ : ‖smoothMatToCStar hθ Z‖ < 1 := by
    simp only [Z, map_smul, norm_smul, Complex.norm_ofNat]; linarith
  have hZnorm : ‖smoothMatToCStar hθ Z‖ = 4 * ‖smoothMatToCStar hθ (A * A - A)‖ := by
    simp only [Z, map_smul, norm_smul, Complex.norm_ofNat]
  have hdiff : smoothRoundProj hθ A hA - A =
      (1 / 2 : ℂ) • (((2 : ℂ) • A - 1) * (smoothInvSqrtOneAdd hθ Z hZ - 1)) := by
    change (1 / 2 : ℂ) • (1 + ((2 : ℂ) • A - 1) * smoothInvSqrtOneAdd hθ Z hZ) - A = _
    rw [mul_sub, mul_one]
    module
  rw [hdiff, map_smul, map_mul, norm_smul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (hZnorm ▸ norm_smoothInvSqrtOneAdd_sub_one_le hθ Z hZ)
      (norm_nonneg _))) (by positivity)

private lemma norm_entry_mul_le {a b c : ℕ} {A : Type*} [NormedRing A]
    (X : Matrix (Fin a) (Fin b) A) (Y : Matrix (Fin b) (Fin c) A)
    {Mx My : ℝ} (hMx : ∀ i k, ‖X i k‖ ≤ Mx) (hMy : ∀ k j, ‖Y k j‖ ≤ My)
    (hMx0 : 0 ≤ Mx) (i : Fin a) (j : Fin c) :
    ‖(X * Y) i j‖ ≤ (b : ℝ) * (Mx * My) := by
  rw [Matrix.mul_apply]
  calc ‖∑ k : Fin b, X i k * Y k j‖
      ≤ ∑ k : Fin b, ‖X i k * Y k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin b, Mx * My := Finset.sum_le_sum fun k _ ↦
        (norm_mul_le _ _).trans (mul_le_mul (hMx i k) (hMy k j) (norm_nonneg _) hMx0)
    _ = (b : ℝ) * (Mx * My) := by simp

private lemma exists_mat_norm_bound {a b : ℕ} {A : Type*} [NormedAddCommGroup A]
    (X : Matrix (Fin a) (Fin b) A) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i j, ‖X i j‖ ≤ M :=
  ⟨1 + ∑ i : Fin a, ∑ j : Fin b, ‖X i j‖,
    by
      have hnn : 0 ≤ ∑ i : Fin a, ∑ j : Fin b, ‖X i j‖ :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg (X i j)
      linarith,
    fun i j ↦ by
      have h1 : ‖X i j‖ ≤ ∑ l : Fin b, ‖X i l‖ :=
        Finset.single_le_sum (f := fun l ↦ ‖X i l‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ l : Fin b, ‖X i l‖ ≤ ∑ r : Fin a, ∑ l : Fin b, ‖X r l‖ :=
        Finset.single_le_sum (f := fun r ↦ ∑ l : Fin b, ‖X r l‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      linarith⟩

private lemma smoothMvn_left_right_id {n m₁ m₂ : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating)
    {P : Matrix (Fin m₁) (Fin m₁) (SmoothTorus n θ)}
    {Q : Matrix (Fin m₂) (Fin m₂) (SmoothTorus n θ)}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    {U : Matrix (Fin m₁) (Fin m₂) (TorusModel n θ)}
    (hUU : U * Uᴴ = P.map (smoothToTorusModel hθ))
    (hU'U : Uᴴ * U = Q.map (smoothToTorusModel hθ)) :
    P.map (smoothToTorusModel hθ) * U = U ∧ U * Q.map (smoothToTorusModel hθ) = U := by
  let ι := smoothToTorusModel hθ
  let Pι : Matrix (Fin m₁) (Fin m₁) (TorusModel n θ) := P.map ι
  let Qι : Matrix (Fin m₂) (Fin m₂) (TorusModel n θ) := Q.map ι
  have hUU' : U * Uᴴ = Pι := hUU
  have hU'U' : Uᴴ * U = Qι := hU'U
  have hPι : Pι * Pι = Pι := by
    ext i j; simpa [Pι, Matrix.mul_apply, map_sum, map_mul] using
      congrArg ι (congrFun (congrFun hP.1.eq i) j)
  have hQι : Qι * Qι = Qι := by
    ext i j; simpa [Qι, Matrix.mul_apply, map_sum, map_mul] using
      congrArg ι (congrFun (congrFun hQ.1.eq i) j)
  have hPsa : Pιᴴ = Pι := by
    ext i j; simpa [Pι, Matrix.conjTranspose_apply, map_star] using
      congrArg ι (congrFun (congrFun hP.2.star_eq i) j)
  have hdiff : (U - Pι * U)ᴴ * (U - Pι * U) = 0 := by
    calc (U - Pι * U)ᴴ * (U - Pι * U)
        = (Uᴴ - Uᴴ * Pι) * (U - Pι * U) := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hPsa]
      _ = Uᴴ * U - Uᴴ * Pι * U - Uᴴ * Pι * U + Uᴴ * (Pι * Pι) * U := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
          simp only [Matrix.mul_assoc]
          abel
      _ = Uᴴ * U - Uᴴ * (U * Uᴴ) * U := by rw [hPι, hUU']; abel
      _ = Uᴴ * U - (Uᴴ * U) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = Qι - Qι * Qι := by rw [hU'U']
      _ = 0 := by rw [hQι, sub_self]
  have hPU : Pι * U = U := by
    have hzero : U - Pι * U = 0 := by
      ext i j
      have hjj : ((U - Pι * U)ᴴ * (U - Pι * U)) j j = 0 := by rw [hdiff]; rfl
      rw [Matrix.mul_apply] at hjj
      have hnonneg : ∀ r : Fin m₁, 0 ≤ star ((U - Pι * U) r j) * (U - Pι * U) r j :=
        fun r ↦ star_mul_self_nonneg _
      have hle : star ((U - Pι * U) i j) * (U - Pι * U) i j ≤
          ∑ r : Fin m₁, star ((U - Pι * U) r j) * (U - Pι * U) r j :=
        Finset.single_le_sum (fun r _ ↦ hnonneg r) (Finset.mem_univ i)
      have hsum0 : ∑ r : Fin m₁, star ((U - Pι * U) r j) * (U - Pι * U) r j = 0 := by
        simpa only [Matrix.conjTranspose_apply] using hjj
      have h0 : star ((U - Pι * U) i j) * (U - Pι * U) i j = 0 :=
        le_antisymm (hsum0 ▸ hle) (hnonneg i)
      have hnorm : ‖(U - Pι * U) i j‖ * ‖(U - Pι * U) i j‖ = 0 := by
        rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
      exact norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)
    exact (sub_eq_zero.mp hzero).symm
  have hUQ : U * Qι = U := by
    rw [← hU'U', ← Matrix.mul_assoc, hUU', hPU]
  exact ⟨hPU, hUQ⟩

private lemma smoothMvn_approx_pair {n m₁ m₂ : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating)
    {P : Matrix (Fin m₁) (Fin m₁) (SmoothTorus n θ)}
    {Q : Matrix (Fin m₂) (Fin m₂) (SmoothTorus n θ)}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    {U : Matrix (Fin m₁) (Fin m₂) (TorusModel n θ)}
    (hUU : U * Uᴴ = P.map (smoothToTorusModel hθ))
    (hU'U : Uᴴ * U = Q.map (smoothToTorusModel hθ))
    {MU : ℝ} (hMU1 : 1 ≤ MU) (hMU : ∀ i j, ‖U i j‖ ≤ MU)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V : Matrix (Fin m₁) (Fin m₂) (SmoothTorus n θ))
      (W₀ : Matrix (Fin m₂) (Fin m₁) (SmoothTorus n θ)),
      P * V = V ∧ V * Q = V ∧ Q * W₀ = W₀ ∧
      (∀ i j, ‖(V.map (smoothToTorusModel hθ)) i j‖ ≤ MU + 1) ∧
      (∀ i j, ‖(W₀.map (smoothToTorusModel hθ)) i j‖ ≤ MU + 1) ∧
      ‖smoothMatToCStar hθ (P - V * W₀)‖ ≤ δ ∧
      (∑ i : Fin m₂, ∑ j : Fin m₂,
        ‖((Q - W₀ * V).map (smoothToTorusModel hθ)) i j‖) ≤ δ := by
  let ι := smoothToTorusModel hθ
  let Pι : Matrix (Fin m₁) (Fin m₁) (TorusModel n θ) := P.map ι
  let Qι : Matrix (Fin m₂) (Fin m₂) (TorusModel n θ) := Q.map ι
  have hUU' : U * Uᴴ = Pι := hUU
  have hU'U' : Uᴴ * U = Qι := hU'U
  obtain ⟨hPU, hUQ⟩ := smoothMvn_left_right_id hθ hP hQ hUU hU'U
  have hPsa : Pιᴴ = Pι := by
    ext i j; simpa [Pι, Matrix.conjTranspose_apply, map_star] using
      congrArg ι (congrFun (congrFun hP.2.star_eq i) j)
  have hQsa : Qιᴴ = Qι := by
    ext i j; simpa [Qι, Matrix.conjTranspose_apply, map_star] using
      congrArg ι (congrFun (congrFun hQ.2.star_eq i) j)
  obtain ⟨MP, hMP1, hMP⟩ := exists_mat_norm_bound Pι
  obtain ⟨MQ, hMQ1, hMQ⟩ := exists_mat_norm_bound Qι
  let K : ℝ := ((m₁ + 1 : ℕ) : ℝ) * ((m₂ + 1 : ℕ) : ℝ) * MP * MQ
  have hK1 : 1 ≤ K := by
    have hm1 : (1 : ℝ) ≤ ((m₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m₁
    have hm2 : (1 : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m₂
    have h1 : 1 ≤ ((m₁ + 1 : ℕ) : ℝ) * ((m₂ + 1 : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hm1 hm2
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hMP1) hMQ1
  let L : ℝ := ((m₁ + 1 : ℕ) : ℝ) ^ 2 * ((m₂ + 1 : ℕ) : ℝ) ^ 2 * (2 * MU + 1) * K
  have hL : 0 < L := by positivity
  let ε : ℝ := min (1 / (4 * K)) (δ / L)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have happrox : ∀ i : Fin m₁, ∀ j : Fin m₂,
      ∃ f : SmoothTorus n θ, ‖U i j - ι f‖ < ε := fun i j ↦
    smoothToTorusModel_dense hθ (U i j) hε
  choose V₀f hV₀ using happrox
  let V₀ : Matrix (Fin m₁) (Fin m₂) (SmoothTorus n θ) := Matrix.of V₀f
  let V : Matrix (Fin m₁) (Fin m₂) (SmoothTorus n θ) := P * V₀ * Q
  let W₀ : Matrix (Fin m₂) (Fin m₁) (SmoothTorus n θ) := Q * V₀ᴴ * P
  let D : Matrix (Fin m₁) (Fin m₂) (TorusModel n θ) := V₀.map ι - U
  have hD : ∀ i j, ‖D i j‖ ≤ ε := fun i j ↦ by
    change ‖ι (V₀f i j) - U i j‖ ≤ ε
    rw [norm_sub_rev]
    exact (hV₀ i j).le
  have hV_map : V.map ι = Pι * V₀.map ι * Qι := by
    ext i j
    simp only [V, Pι, Qι, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  have hW₀_map : W₀.map ι = Qι * (V₀.map ι)ᴴ * Pι := by
    ext i j
    simp only [W₀, Pι, Qι, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      map_sum, map_mul, map_star]
  have hVU_eq : V.map ι - U = Pι * D * Qι := by
    rw [hV_map, show D = V₀.map ι - U from rfl, Matrix.mul_sub, Matrix.sub_mul, hPU, hUQ]
  have hVU_bd : ∀ i j, ‖(V.map ι - U) i j‖ ≤ K * ε := fun i j ↦ by
    rw [hVU_eq]
    have hPD : ∀ r l, ‖(Pι * D) r l‖ ≤ (m₁ : ℝ) * (MP * ε) := fun r l ↦
      norm_entry_mul_le Pι D hMP hD (by linarith) r l
    have h1 := norm_entry_mul_le (Pι * D) Qι hPD hMQ (by positivity) i j
    calc ‖(Pι * D * Qι) i j‖
        ≤ (m₂ : ℝ) * ((m₁ : ℝ) * (MP * ε) * MQ) := h1
      _ ≤ ((m₂ + 1 : ℕ) : ℝ) * (((m₁ + 1 : ℕ) : ℝ) * (MP * ε) * MQ) := by
          gcongr <;> exact_mod_cast Nat.le_succ _
      _ = K * ε := by simp only [K]; ring
  have hWU_bd : ∀ i j, ‖(W₀.map ι - Uᴴ) i j‖ ≤ K * ε := fun i j ↦ by
    have hconj : (V.map ι - U)ᴴ = W₀.map ι - Uᴴ := by
      rw [Matrix.conjTranspose_sub, hV_map, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hPsa, hQsa, ← Matrix.mul_assoc, hW₀_map]
    have hij : (W₀.map ι - Uᴴ) i j = star ((V.map ι - U) j i) :=
      (congrFun (congrFun hconj i) j).symm
    rw [hij, norm_star]
    exact hVU_bd j i
  have hKε : K * ε ≤ 1 / 4 := by
    calc K * ε ≤ K * (1 / (4 * K)) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = 1 / 4 := by field_simp [(show (0 : ℝ) < K by linarith).ne']
  have hV_bd : ∀ i j, ‖(V.map ι) i j‖ ≤ MU + 1 := fun i j ↦ by
    have h : (V.map ι) i j = U i j + (V.map ι - U) i j := by simp
    rw [h]
    exact (norm_add_le _ _).trans (by linarith [hMU i j, hVU_bd i j])
  have hW₀_bd : ∀ i j, ‖(W₀.map ι) i j‖ ≤ MU + 1 := fun i j ↦ by
    have h : (W₀.map ι) i j = star (U j i) + (W₀.map ι - Uᴴ) i j := by simp
    rw [h]
    exact (norm_add_le _ _).trans (by rw [norm_star]; linarith [hMU j i, hWU_bd i j])
  have hLε : L * ε ≤ δ := by
    calc L * ε ≤ L * (δ / L) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
      _ = δ := by field_simp [hL.ne']
  have hZ_entry : ∀ i j, ‖smoothMatToCStar hθ (P - V * W₀) i j‖ ≤
      (m₂ : ℝ) * (2 * MU + 1) * (K * ε) := fun i j ↦ by
    have hVW : (V * W₀).map ι = V.map ι * W₀.map ι := by
      ext r l; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    have hZ_eq : (P - V * W₀).map ι = -(V.map ι - U) * Uᴴ - V.map ι * (W₀.map ι - Uᴴ) := by
      have hsub : (P - V * W₀).map ι = Pι - (V * W₀).map ι := by
        ext r l; simp only [Pι, Matrix.map_apply, Matrix.sub_apply, map_sub]
      rw [hsub, hVW, ← hUU', Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub]
      abel
    have heq : smoothMatToCStar hθ (P - V * W₀) i j = ((P - V * W₀).map ι) i j := rfl
    rw [heq, hZ_eq, Matrix.sub_apply, Matrix.neg_mul, Matrix.neg_apply]
    have h1 := norm_entry_mul_le (V.map ι - U) Uᴴ hVU_bd
      (fun r l ↦ by rw [Matrix.conjTranspose_apply, norm_star]; exact hMU l r) (by positivity) i j
    have h2 := norm_entry_mul_le (V.map ι) (W₀.map ι - Uᴴ) hV_bd hWU_bd (by positivity) i j
    calc ‖-((V.map ι - U) * Uᴴ) i j - (V.map ι * (W₀.map ι - Uᴴ)) i j‖
        ≤ ‖((V.map ι - U) * Uᴴ) i j‖ + ‖(V.map ι * (W₀.map ι - Uᴴ)) i j‖ := by
          rw [← norm_neg (((V.map ι - U) * Uᴴ) i j)]
          exact norm_sub_le _ _
      _ ≤ (m₂ : ℝ) * (K * ε * MU) + (m₂ : ℝ) * ((MU + 1) * (K * ε)) := add_le_add h1 h2
      _ = (m₂ : ℝ) * (2 * MU + 1) * (K * ε) := by ring
  have hZ_norm : ‖smoothMatToCStar hθ (P - V * W₀)‖ ≤ δ := by
    calc ‖smoothMatToCStar hθ (P - V * W₀)‖
        ≤ ∑ i : Fin m₁, ∑ j : Fin m₁, ‖smoothMatToCStar hθ (P - V * W₀) i j‖ :=
          norm_cstarMatrix_le_sum_entries _
      _ ≤ ∑ _i : Fin m₁, ∑ _j : Fin m₁, (m₂ : ℝ) * (2 * MU + 1) * (K * ε) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hZ_entry i j
      _ = (m₁ : ℝ) ^ 2 * ((m₂ : ℝ) * (2 * MU + 1) * K) * ε := by simp; ring
      _ ≤ ((m₁ + 1 : ℕ) : ℝ) ^ 2 * (((m₂ + 1 : ℕ) : ℝ) ^ 2 * (2 * MU + 1) * K) * ε := by
          have hm1 : (m₁ : ℝ) ≤ ((m₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m₁
          have hm2 : (m₂ : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) ^ 2 := by
            have h1 : (m₂ : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m₂
            have h2 : (1 : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m₂
            nlinarith
          gcongr
      _ = L * ε := by simp only [L]; ring
      _ ≤ δ := hLε
  have hQW₀_entry : ∀ i j, ‖((Q - W₀ * V).map ι) i j‖ ≤
      (m₁ : ℝ) * (2 * MU + 1) * (K * ε) := fun i j ↦ by
    have hW₀V : (W₀ * V).map ι = W₀.map ι * V.map ι := by
      ext r l; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    have heq : (Q - W₀ * V).map ι = -(W₀.map ι - Uᴴ) * U - W₀.map ι * (V.map ι - U) := by
      have hsub : (Q - W₀ * V).map ι = Qι - (W₀ * V).map ι := by
        ext r l; simp only [Qι, Matrix.map_apply, Matrix.sub_apply, map_sub]
      rw [hsub, hW₀V, ← hU'U', Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [heq, Matrix.sub_apply, Matrix.neg_mul, Matrix.neg_apply]
    have h1 := norm_entry_mul_le (W₀.map ι - Uᴴ) U hWU_bd hMU (by positivity) i j
    have h2 := norm_entry_mul_le (W₀.map ι) (V.map ι - U) hW₀_bd hVU_bd (by positivity) i j
    calc ‖-((W₀.map ι - Uᴴ) * U) i j - (W₀.map ι * (V.map ι - U)) i j‖
        ≤ ‖((W₀.map ι - Uᴴ) * U) i j‖ + ‖(W₀.map ι * (V.map ι - U)) i j‖ := by
          rw [← norm_neg (((W₀.map ι - Uᴴ) * U) i j)]
          exact norm_sub_le _ _
      _ ≤ (m₁ : ℝ) * (K * ε * MU) + (m₁ : ℝ) * ((MU + 1) * (K * ε)) := add_le_add h1 h2
      _ = (m₁ : ℝ) * (2 * MU + 1) * (K * ε) := by ring
  have hQW₀_sum : ∑ i : Fin m₂, ∑ j : Fin m₂, ‖((Q - W₀ * V).map ι) i j‖ ≤ δ := by
    calc ∑ i : Fin m₂, ∑ j : Fin m₂, ‖((Q - W₀ * V).map ι) i j‖
        ≤ ∑ _i : Fin m₂, ∑ _j : Fin m₂, (m₁ : ℝ) * (2 * MU + 1) * (K * ε) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hQW₀_entry i j
      _ = (m₂ : ℝ) ^ 2 * ((m₁ : ℝ) * (2 * MU + 1) * K) * ε := by simp; ring
      _ ≤ ((m₂ + 1 : ℕ) : ℝ) ^ 2 * (((m₁ + 1 : ℕ) : ℝ) ^ 2 * (2 * MU + 1) * K) * ε := by
          have hm2 : (m₂ : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m₂
          have hm1 : (m₁ : ℝ) ≤ ((m₁ + 1 : ℕ) : ℝ) ^ 2 := by
            have h1 : (m₁ : ℝ) ≤ ((m₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m₁
            have h2 : (1 : ℝ) ≤ ((m₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m₁
            nlinarith
          gcongr
      _ = L * ε := by simp only [L]; ring
      _ ≤ δ := hLε
  refine ⟨V, W₀, ?_, ?_, ?_, hV_bd, hW₀_bd, hZ_norm, hQW₀_sum⟩
  · simp only [V, ← Matrix.mul_assoc, hP.1.eq]
  · simp only [V, Matrix.mul_assoc, hQ.1.eq]
  · simp only [W₀, ← Matrix.mul_assoc, hQ.1.eq]

private lemma smoothMat_eq_zero_of_idem_of_norm_lt_one {n m : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) {E : Matrix (Fin m) (Fin m) (SmoothTorus n θ)}
    (hidem : E * E = E) (hnorm : ‖smoothMatToCStar hθ E‖ < 1) : E = 0 := by
  refine smoothMatToCStar_injective hθ ?_
  rw [map_zero]
  have hle : ‖smoothMatToCStar hθ E‖ ≤ ‖smoothMatToCStar hθ E‖ ^ 2 := by
    calc ‖smoothMatToCStar hθ E‖
        = ‖smoothMatToCStar hθ (E * E)‖ := by rw [hidem]
      _ = ‖smoothMatToCStar hθ E * smoothMatToCStar hθ E‖ := by rw [map_mul]
      _ ≤ ‖smoothMatToCStar hθ E‖ * ‖smoothMatToCStar hθ E‖ := norm_mul_le _ _
      _ = ‖smoothMatToCStar hθ E‖ ^ 2 := (sq _).symm
  have h0 : ‖smoothMatToCStar hθ E‖ = 0 := by
    nlinarith [norm_nonneg (smoothMatToCStar hθ E)]
  exact norm_eq_zero.mp h0

private lemma smoothMvn_finish {n m₁ m₂ : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating)
    {P : Matrix (Fin m₁) (Fin m₁) (SmoothTorus n θ)}
    {Q : Matrix (Fin m₂) (Fin m₂) (SmoothTorus n θ)}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    {V : Matrix (Fin m₁) (Fin m₂) (SmoothTorus n θ)}
    {W₀ : Matrix (Fin m₂) (Fin m₁) (SmoothTorus n θ)}
    {X : Matrix (Fin m₁) (Fin m₁) (SmoothTorus n θ)}
    {MU D₀ : ℝ} (hMU1 : 1 ≤ MU) (hDpos : 0 < D₀)
    (hD₀ : D₀ = 8 * (MU + 2) ^ 2 * ((m₁ + 1 : ℕ) : ℝ) ^ 2 * ((m₂ + 1 : ℕ) : ℝ) ^ 2)
    (hPV : P * V = V) (hVQ : V * Q = V) (hQW₀ : Q * W₀ = W₀)
    (hV_bd : ∀ i j, ‖(V.map (smoothToTorusModel hθ)) i j‖ ≤ MU + 1)
    (hW₀_bd : ∀ i j, ‖(W₀.map (smoothToTorusModel hθ)) i j‖ ≤ MU + 1)
    (hQW₀_sum : ∑ i : Fin m₂, ∑ j : Fin m₂,
      ‖((Q - W₀ * V).map (smoothToTorusModel hθ)) i j‖ ≤ 1 / D₀)
    (hδ8 : 1 / D₀ ≤ 1 / 8)
    (hX1 : (1 - (P - V * W₀)) * X = 1)
    (hXsub : ‖smoothMatToCStar hθ (X - 1)‖ ≤ 2 * (1 / D₀)) :
    V * (W₀ * X) = P ∧ (W₀ * X) * V = Q := by
  let ι := smoothToTorusModel hθ
  let W : Matrix (Fin m₂) (Fin m₁) (SmoothTorus n θ) := W₀ * X
  have hP_VW₀ : P * (1 - (P - V * W₀)) = V * W₀ := by
    rw [show 1 - (P - V * W₀) = (1 - P) + V * W₀ by abel, Matrix.mul_add, Matrix.mul_sub,
      Matrix.mul_one, hP.1.eq, sub_self, zero_add, ← Matrix.mul_assoc, hPV]
  have hVW : V * W = P := by
    have h1 : P * (1 - (P - V * W₀)) * X = V * W₀ * X := by rw [hP_VW₀]
    rw [Matrix.mul_assoc, hX1, Matrix.mul_one] at h1
    simpa only [W, Matrix.mul_assoc] using h1.symm
  have hXsub_entry : ∀ r l, ‖((X - 1).map ι) r l‖ ≤ 2 * (1 / D₀) := fun r l ↦
    (CStarMatrix.norm_entry_le_norm (M := smoothMatToCStar hθ (X - 1)) (i := r) (j := l)).trans
      hXsub
  have hrem_entry : ∀ i j, ‖((W₀ * (X - 1) * V).map ι) i j‖ ≤
      (m₁ : ℝ) ^ 2 * (MU + 1) ^ 2 * (2 * (1 / D₀)) := fun i j ↦ by
    have hmap : (W₀ * (X - 1) * V).map ι = W₀.map ι * (X - 1).map ι * V.map ι := by
      ext r l; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    rw [hmap]
    have h1 : ∀ r l, ‖(W₀.map ι * (X - 1).map ι) r l‖ ≤
        (m₁ : ℝ) * ((MU + 1) * (2 * (1 / D₀))) := fun r l ↦
      norm_entry_mul_le (W₀.map ι) ((X - 1).map ι) hW₀_bd hXsub_entry (by positivity) r l
    have h2 := norm_entry_mul_le (W₀.map ι * (X - 1).map ι) (V.map ι) h1 hV_bd (by positivity) i j
    calc ‖(W₀.map ι * (X - 1).map ι * V.map ι) i j‖
        ≤ (m₁ : ℝ) * ((m₁ : ℝ) * ((MU + 1) * (2 * (1 / D₀))) * (MU + 1)) := h2
      _ = (m₁ : ℝ) ^ 2 * (MU + 1) ^ 2 * (2 * (1 / D₀)) := by ring
  have hsplit : Q - W * V = (Q - W₀ * V) - W₀ * (X - 1) * V := by
    simp only [W, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
  have hterm2 : ∑ i : Fin m₂, ∑ j : Fin m₂, ‖((W₀ * (X - 1) * V).map ι) i j‖ ≤ 1 / 4 := by
    have hMU_lt : (MU + 1) ^ 2 ≤ (MU + 2) ^ 2 := by nlinarith
    calc ∑ i : Fin m₂, ∑ j : Fin m₂, ‖((W₀ * (X - 1) * V).map ι) i j‖
        ≤ ∑ _i : Fin m₂, ∑ _j : Fin m₂, (m₁ : ℝ) ^ 2 * (MU + 1) ^ 2 * (2 * (1 / D₀)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hrem_entry i j
      _ = 2 * (m₁ : ℝ) ^ 2 * (m₂ : ℝ) ^ 2 * (MU + 1) ^ 2 * (1 / D₀) := by simp; ring
      _ ≤ 2 * ((m₁ + 1 : ℕ) : ℝ) ^ 2 * ((m₂ + 1 : ℕ) : ℝ) ^ 2 * (MU + 2) ^ 2 * (1 / D₀) := by
          gcongr
          · exact_mod_cast Nat.le_succ m₁
          · exact_mod_cast Nat.le_succ m₂
      _ = 1 / 4 := by
          rw [hD₀]
          field_simp [(show (0 : ℝ) <
            8 * (MU + 2) ^ 2 * ((m₁ + 1 : ℕ) : ℝ) ^ 2 * ((m₂ + 1 : ℕ) : ℝ) ^ 2 by
            rw [← hD₀]; exact hDpos).ne']
          ring
  have hQ_WV_norm : ‖smoothMatToCStar hθ (Q - W * V)‖ < 1 := by
    calc ‖smoothMatToCStar hθ (Q - W * V)‖
        ≤ ∑ i : Fin m₂, ∑ j : Fin m₂, ‖smoothMatToCStar hθ (Q - W * V) i j‖ :=
          norm_cstarMatrix_le_sum_entries _
      _ ≤ ∑ i : Fin m₂, ∑ j : Fin m₂,
            (‖((Q - W₀ * V).map ι) i j‖ + ‖((W₀ * (X - 1) * V).map ι) i j‖) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have heq : smoothMatToCStar hθ (Q - W * V) i j =
              ((Q - W₀ * V).map ι) i j - ((W₀ * (X - 1) * V).map ι) i j := by
            rw [hsplit]
            simp only [ι, smoothMatToCStar_apply, Matrix.sub_apply, Matrix.map_apply, map_sub]
          rw [heq]
          exact norm_sub_le _ _
      _ = (∑ i : Fin m₂, ∑ j : Fin m₂, ‖((Q - W₀ * V).map ι) i j‖) +
            (∑ i : Fin m₂, ∑ j : Fin m₂, ‖((W₀ * (X - 1) * V).map ι) i j‖) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ 1 / D₀ + 1 / 4 := add_le_add hQW₀_sum hterm2
      _ < 1 := by linarith
  have hE_idem : (Q - W * V) * (Q - W * V) = Q - W * V := by
    have hQW : Q * W = W := by simp only [W, ← Matrix.mul_assoc, hQW₀]
    have hWV_sq : (W * V) * (W * V) = W * V := by
      calc (W * V) * (W * V) = W * (V * W) * V := by simp only [Matrix.mul_assoc]
        _ = W * (P * V) := by rw [hVW, Matrix.mul_assoc]
        _ = W * V := by rw [hPV]
    have hQ_WV : Q * (W * V) = W * V := by rw [← Matrix.mul_assoc, hQW]
    have hWV_Q : (W * V) * Q = W * V := by rw [Matrix.mul_assoc, hVQ]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ.1.eq, hQ_WV, hWV_Q, hWV_sq]
    abel
  have hE_zero : Q - W * V = 0 :=
    smoothMat_eq_zero_of_idem_of_norm_lt_one hθ hE_idem hQ_WV_norm
  exact ⟨hVW, (sub_eq_zero.mp hE_zero).symm⟩

/-- **Smooth Murray–von Neumann Lifting**: if smooth matrix projections $P \in \mathrm{M}_{m_1}$
and $Q \in \mathrm{M}_{m_2}$ have $C^*$-images satisfying $U U^* = \iota_\theta(P)$ and
$U^* U = \iota_\theta(Q)$ in `TorusModel n θ`, then there exist smooth rectangular matrices
$V \in \mathrm{M}_{m_1 \times m_2}(\mathcal{A}_\theta^\infty)$ and
$W \in \mathrm{M}_{m_2 \times m_1}(\mathcal{A}_\theta^\infty)$ with $V W = P$ and $W V = Q$. -/
theorem smoothMvn_of_cstarMvn {n m₁ m₂ : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating)
    {P : Matrix (Fin m₁) (Fin m₁) (SmoothTorus n θ)}
    {Q : Matrix (Fin m₂) (Fin m₂) (SmoothTorus n θ)}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    {U : Matrix (Fin m₁) (Fin m₂) (TorusModel n θ)}
    (hUU : U * Uᴴ = P.map (smoothToTorusModel hθ))
    (hU'U : Uᴴ * U = Q.map (smoothToTorusModel hθ)) :
    ∃ (V : Matrix (Fin m₁) (Fin m₂) (SmoothTorus n θ))
      (W : Matrix (Fin m₂) (Fin m₁) (SmoothTorus n θ)),
      V * W = P ∧ W * V = Q := by
  obtain ⟨MU, hMU1, hMU⟩ := exists_mat_norm_bound U
  let D₀ : ℝ := 8 * (MU + 2) ^ 2 * ((m₁ + 1 : ℕ) : ℝ) ^ 2 * ((m₂ + 1 : ℕ) : ℝ) ^ 2
  have hD8 : 8 ≤ D₀ := by
    have h1 : (1 : ℝ) ≤ (MU + 2) ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ ((m₁ + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((m₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m₁
      nlinarith
    have h3 : (1 : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((m₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m₂
      nlinarith
    have h123 : (1 : ℝ) ≤ (MU + 2) ^ 2 * ((m₁ + 1 : ℕ) : ℝ) ^ 2 * ((m₂ + 1 : ℕ) : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    simp only [D₀]; linarith
  have hDpos : 0 < D₀ := by linarith
  obtain ⟨V, W₀, hPV, hVQ, hQW₀, hV_bd, hW₀_bd, hZ_norm, hQW₀_sum⟩ :=
    smoothMvn_approx_pair hθ hP hQ hUU hU'U hMU1 hMU (δ := 1 / D₀) (by positivity)
  have hδ8 : 1 / D₀ ≤ 1 / 8 := by
    rw [div_le_div_iff₀ hDpos (by norm_num)]
    linarith
  have hZ_lt_half : ‖smoothMatToCStar hθ (P - V * W₀)‖ ≤ 1 / 2 := by linarith
  have hZ_lt : ‖smoothMatToCStar hθ (P - V * W₀)‖ < 1 := by linarith
  let X := smoothInvOneSub hθ (P - V * W₀) hZ_lt
  have hXsub : ‖smoothMatToCStar hθ (X - 1)‖ ≤ 2 * (1 / D₀) := by
    calc ‖smoothMatToCStar hθ (X - 1)‖
        ≤ ‖smoothMatToCStar hθ (P - V * W₀)‖ / (1 - ‖smoothMatToCStar hθ (P - V * W₀)‖) :=
          norm_smoothInvOneSub_sub_one_le hθ (P - V * W₀) hZ_lt
      _ ≤ ‖smoothMatToCStar hθ (P - V * W₀)‖ / (1 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by linarith)
      _ = 2 * ‖smoothMatToCStar hθ (P - V * W₀)‖ := by ring
      _ ≤ 2 * (1 / D₀) := by linarith
  exact ⟨V, W₀ * X, smoothMvn_finish hθ hP hQ hMU1 hDpos rfl hPV hVQ hQW₀ hV_bd hW₀_bd
    hQW₀_sum hδ8 (smoothInvOneSub_mul hθ (P - V * W₀) hZ_lt).1 hXsub⟩

end SmoothFunctionalCalculus

end CStarAlgebra
