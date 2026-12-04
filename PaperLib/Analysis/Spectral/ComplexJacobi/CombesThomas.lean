module

public import PaperLib.Analysis.Spectral.ComplexJacobi.Basic

import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Green's Function, Zero-Hopping Decoupling, and Combes–Thomas Decay for Complex Jacobi Operators

Resolvent kernel (Green's function) foundations, zero-hopping block decoupling, and Combes–Thomas
exponential off-diagonal decay for bounded self-adjoint complex-hopping whole-line Jacobi
operators `complexJacobiOp a b` on $\ell^2(\mathbb{Z}; \mathbb{C})$:

- **Resolvent / Green's function kernel** (`greenKernel`, `greenKernel_def`,
  `greenKernel_eq_inner`, `star_greenKernel`, `greenKernel_memℓp_two`,
  `norm_greenKernel_le_inv_infDist`, `greenKernel_column_eq`, `greenKernel_row_eq`): matrix
  entries $g_j(n) = ((J_{a,b} - E I)^{-1} \delta_j)_n = \langle \delta_n, (J_{a,b} - E I)^{-1}
  \delta_j \rangle$, adjoint symmetry $\overline{g_j(n; E)} = g_n(j; \overline{E})$, square
  summability in $n$, uniform $\mathrm{dist}(E, \sigma(J_{a,b}))^{-1}$ bound, and exact column
  and row difference identities.
- **Zero-hopping decoupling** (`greenKernel_eq_zero_of_hopping_zero_left`,
  `greenKernel_eq_zero_of_hopping_zero_right`, `greenKernel_finite_block_inv`): vanishing of
  cross-cut Green's function entries whenever a hopping amplitude vanishes ($a_{j_0} = 0$), and
  exact two-sided matrix inversion of the finite Dirichlet block
  `complexDirichletMatrix a b (j₁ + 1) N - E • 1` between two zero hoppings $a_{j_1} = a_{j_2} = 0$.
- **Combes–Thomas exponential decay and absence of polynomially bounded eigenfunctions**
  (`combesThomasRate`, `combesThomasRate_def`, `combesThomasRate_zero_left`,
  `exp_combesThomasRate`, `combesThomasRate_pos`, `norm_greenKernel_le_combesThomas`,
  `norm_greenKernel_le_combesThomas_infDist`,
  `eq_zero_of_formalDiff_eq_of_poly_bound_of_notMem_spectrum`): bounded-cutoff exponential
  conjugation bound $|g_j(n)| \le (2/\delta) e^{-\gamma(\delta, M) |n - j|}$ with explicit rate
  $\gamma(\delta, M) = \log(1 + \delta / (4(M + 1)))$, and vanishing of every polynomially bounded
  formal eigenfunction for $E \notin \sigma(J_{a,b})$.
- **Active and sharpness witnesses** (`combesThomas_imaginary_three`,
  `greenKernel_zero_zero_one`, `exists_bounded_formalDiff_eq_zero_imaginary`): explicit positive
  decay on purely imaginary hopping at $E = 3$, exact diagonal decoupling at $a = 0, b = 0, E = 1$,
  and a nonzero bounded formal eigenfunction at $E = 0 \in \sigma(J_{i\mathbf{1}, \mathbf{0}})$.

## Main declarations

- `ComplexJacobi.greenKernel`, `ComplexJacobi.greenKernel_def`,
  `ComplexJacobi.greenKernel_eq_inner`, `ComplexJacobi.star_greenKernel`,
  `ComplexJacobi.greenKernel_memℓp_two`, `ComplexJacobi.norm_greenKernel_le_inv_infDist`,
  `ComplexJacobi.greenKernel_column_eq`, `ComplexJacobi.greenKernel_row_eq`: Green's function
  kernel, adjoint symmetry, $\ell^2$ membership, and difference equations.
- `ComplexJacobi.greenKernel_eq_zero_of_hopping_zero_left`,
  `ComplexJacobi.greenKernel_eq_zero_of_hopping_zero_right`,
  `ComplexJacobi.greenKernel_finite_block_inv`: zero-hopping decoupling and finite-block resolvent
  inversion.
- `ComplexJacobi.combesThomasRate`, `ComplexJacobi.combesThomasRate_def`,
  `ComplexJacobi.combesThomasRate_zero_left`, `ComplexJacobi.exp_combesThomasRate`,
  `ComplexJacobi.combesThomasRate_pos`, `ComplexJacobi.norm_greenKernel_le_combesThomas`,
  `ComplexJacobi.norm_greenKernel_le_combesThomas_infDist`,
  `ComplexJacobi.eq_zero_of_formalDiff_eq_of_poly_bound_of_notMem_spectrum`: Combes–Thomas
  exponential decay and absence of polynomially bounded formal eigenfunctions outside the spectrum.
- `ComplexJacobi.combesThomas_imaginary_three`, `ComplexJacobi.greenKernel_zero_zero_one`,
  `ComplexJacobi.exists_bounded_formalDiff_eq_zero_imaginary`: active and sharpness witnesses.
-/

public section

noncomputable section

open Filter
open scoped ENNReal InnerProductSpace Matrix Topology

namespace ComplexJacobi

private lemma nontrivial_l2_int : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) :=
  ⟨⟨lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ), 0, fun h ↦ by
    have h0 : lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ) 0 = 0 := congr($h 0)
    simp at h0⟩⟩

private lemma star_sub_smul_one (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (E : ℂ) :
    star (complexJacobiOp a b -
        E • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)) =
      complexJacobiOp a b -
        star E • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) := by
  rw [star_sub, (isSelfAdjoint_complexJacobiOp a b).star_eq, star_smul, star_one]

private lemma star_notMem_spectrum (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    {E : ℂ} (hE : E ∉ spectrum ℂ (complexJacobiOp a b)) :
    star E ∉ spectrum ℂ (complexJacobiOp a b) := by
  rw [← isUnit_sub_smul_iff_notMem_spectrum] at hE ⊢
  rw [← star_sub_smul_one a b E]
  exact hE.star

/-! ### Resolvent / Green's Function Kernel -/

/-- The resolvent (Green's function) kernel
$g_j(n) = ((J_{a,b} - E I)^{-1} \delta_j)_n$ of `complexJacobiOp a b` at energy $E \in \mathbb{C}$.
Outside the resolvent set it evaluates to `0` via `Ring.inverse`. -/
def greenKernel (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (E : ℂ) (j n : ℤ) : ℂ :=
  (Ring.inverse (complexJacobiOp a b -
    E • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)) (lp.single 2 j 1)) n

/-- Definitional equality for `greenKernel`. -/
lemma greenKernel_def (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (E : ℂ)
    (j n : ℤ) : greenKernel a b E j n =
      (Ring.inverse (complexJacobiOp a b -
        E • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)) (lp.single 2 j 1)) n := by
  rfl

/-- Inner-product representation
$g_j(n) = \langle \delta_n, (J_{a,b} - E I)^{-1} \delta_j \rangle_{\ell^2(\mathbb{Z}; \mathbb{C})}$
of `greenKernel`. -/
theorem greenKernel_eq_inner (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (E : ℂ)
    (j n : ℤ) : greenKernel a b E j n =
      ⟪lp.single 2 n 1, Ring.inverse (complexJacobiOp a b -
        E • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)) (lp.single 2 j 1)⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_eq_single n]
  · simp [greenKernel_def]
  · intro k hk
    rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 n 1 hk, inner_zero_left]

/-- Adjoint symmetry $\overline{g_j(n; E)} = g_n(j; \overline{E})$ of `greenKernel`, derived from
$((J_{a,b} - E I)^{-1})^* = (J_{a,b} - \overline{E} I)^{-1}$. -/
@[simp, grind =] theorem star_greenKernel (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (E : ℂ) (j n : ℤ) : star (greenKernel a b E j n) = greenKernel a b (star E) n j := by
  rw [greenKernel_eq_inner, greenKernel_eq_inner]
  let R := Ring.inverse (complexJacobiOp a b -
    E • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2))
  have hstarR : ContinuousLinearMap.adjoint R = Ring.inverse (complexJacobiOp a b -
      star E • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)) := by
    change star R = _
    rw [← Ring.inverse_star, star_sub_smul_one]
  calc star ⟪lp.single 2 n 1, R (lp.single 2 j 1)⟫_ℂ
      = ⟪R (lp.single 2 j 1), lp.single 2 n 1⟫_ℂ := inner_conj_symm _ _
    _ = ⟪lp.single 2 j 1, ContinuousLinearMap.adjoint R (lp.single 2 n 1)⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪lp.single 2 j 1, Ring.inverse (complexJacobiOp a b -
          star E • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2))
          (lp.single 2 n 1)⟫_ℂ := by rw [hstarR]

/-- Every column `n ↦ greenKernel a b E j n` is square-summable (`Memℓp ... 2`). -/
theorem greenKernel_memℓp_two (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (E : ℂ)
    (j : ℤ) : Memℓp (fun n : ℤ ↦ greenKernel a b E j n) 2 :=
  lp.memℓp (Ring.inverse (complexJacobiOp a b -
    E • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)) (lp.single 2 j 1))

/-- Uniform entrywise resolvent bound
$|g_j(n)| \le \mathrm{dist}(E, \sigma(J_{a,b}))^{-1}$ for every $E \notin \sigma(J_{a,b})$. -/
theorem norm_greenKernel_le_inv_infDist (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    {E : ℂ} (hE : E ∉ spectrum ℂ (complexJacobiOp a b)) (j n : ℤ) :
    ‖greenKernel a b E j n‖ ≤ (Metric.infDist E (spectrum ℂ (complexJacobiOp a b)))⁻¹ := by
  have : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) := nontrivial_l2_int
  let R := Ring.inverse (complexJacobiOp a b -
    E • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2))
  have hnormδ : ‖lp.single (E := fun _ : ℤ ↦ ℂ) 2 j (1 : ℂ)‖ = 1 := by
    simp [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  calc ‖greenKernel a b E j n‖ = ‖(R (lp.single 2 j 1)) n‖ := rfl
    _ ≤ ‖R (lp.single 2 j 1)‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ n
    _ ≤ ‖R‖ * ‖lp.single (E := fun _ : ℤ ↦ ℂ) 2 j (1 : ℂ)‖ := R.le_opNorm _
    _ = ‖R‖ := by rw [hnormδ, mul_one]
    _ = (Metric.infDist E (spectrum ℂ (complexJacobiOp a b)))⁻¹ :=
        norm_ringInverse_sub_smul_eq_inv_infDist (isSelfAdjoint_complexJacobiOp a b) hE

/-- Exact column difference equation $(J_{a,b} - E I) g_j = \delta_j$ for every
$E \notin \sigma(J_{a,b})$ and $j, n \in \mathbb{Z}$. -/
theorem greenKernel_column_eq (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤) {E : ℂ}
    (hE : E ∉ spectrum ℂ (complexJacobiOp a b)) (j n : ℤ) :
    star (a (n - 1)) * greenKernel a b E j (n - 1) + a n * greenKernel a b E j (n + 1) +
        ((b n : ℂ) - E) * greenKernel a b E j n =
      if n = j then 1 else 0 := by
  let Aop : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    complexJacobiOp a b - E • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
  have hunit : IsUnit Aop := (isUnit_sub_smul_iff_notMem_spectrum _ _).mpr hE
  have hmul : Aop (Ring.inverse Aop (lp.single 2 j 1)) = lp.single 2 j 1 := by
    change (Aop * Ring.inverse Aop) (lp.single 2 j 1) = lp.single 2 j 1
    rw [Ring.mul_inverse_cancel Aop hunit]
    rfl
  have heval := congr($hmul n)
  have hlhs : (Aop (Ring.inverse Aop (lp.single 2 j 1))) n =
      star (a (n - 1)) * greenKernel a b E j (n - 1) + a n * greenKernel a b E j (n + 1) +
        ((b n : ℂ) - E) * greenKernel a b E j n := by
    change complexJacobiOp a b (Ring.inverse Aop (lp.single 2 j 1)) n -
      E * (Ring.inverse Aop (lp.single 2 j 1)) n = _
    rw [complexJacobiOp_apply]
    simp only [greenKernel_def, Aop]
    ring
  rw [hlhs, lp.coeFn_single, Pi.single_apply] at heval
  exact heval

/-- Exact row difference equation for `greenKernel`: for every $E \notin \sigma(J_{a,b})$ and
$j, n \in \mathbb{Z}$,
$a_{j-1} g_{j-1}(n) + \overline{a_j} g_{j+1}(n) + (b_j - E) g_j(n) = \delta_{n, j}$. -/
theorem greenKernel_row_eq (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤) {E : ℂ}
    (hE : E ∉ spectrum ℂ (complexJacobiOp a b)) (j n : ℤ) :
    a (j - 1) * greenKernel a b E (j - 1) n + star (a j) * greenKernel a b E (j + 1) n +
        ((b j : ℂ) - E) * greenKernel a b E j n =
      if n = j then 1 else 0 := by
  have hcol := greenKernel_column_eq a b (star_notMem_spectrum a b hE) n j
  have hstar := congrArg star hcol
  have hb : star (b j : ℂ) = (b j : ℂ) := by simp
  simp only [star_add, star_mul, star_sub, star_star, star_greenKernel, hb] at hstar
  have hrhs : star (if j = n then (1 : ℂ) else 0) = if n = j then 1 else 0 := by
    by_cases h : n = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hrhs] at hstar
  simpa only [mul_comm] using hstar

/-! ### Zero-Hopping Decoupling of Green's Function -/

/-- Left zero-hopping decoupling: if $E \notin \sigma(J_{a,b})$ and $a_{j_0} = 0$, then
$g_j(n) = 0$ for all $j > j_0$ and $n \le j_0$. -/
theorem greenKernel_eq_zero_of_hopping_zero_left (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) {E : ℂ} (hE : E ∉ spectrum ℂ (complexJacobiOp a b))
    {j₀ j n : ℤ} (ha : a j₀ = 0) (hj : j₀ < j) (hn : n ≤ j₀) :
    greenKernel a b E j n = 0 := by
  let Aop : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    complexJacobiOp a b - E • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
  have hunit : IsUnit Aop := (isUnit_sub_smul_iff_notMem_spectrum _ _).mpr hE
  let ψ : lp (fun _ : ℤ ↦ ℂ) 2 :=
    ⟨fun k : ℤ ↦ if k ≤ j₀ then greenKernel a b E j k else 0,
      (greenKernel_memℓp_two a b E j).mono' fun k ↦ by split_ifs <;> simp⟩
  have hAψ : Aop ψ = 0 := by
    ext k
    change complexJacobiOp a b ψ k - E * ψ k = 0
    rw [complexJacobiOp_apply]
    have hstep : star (a (k - 1)) * ψ (k - 1) + a k * ψ (k + 1) + (b k : ℂ) * ψ k - E * ψ k =
        star (a (k - 1)) * ψ (k - 1) + a k * ψ (k + 1) + ((b k : ℂ) - E) * ψ k := by ring
    rw [hstep]
    by_cases hk1 : k < j₀
    · have hkm : k - 1 ≤ j₀ := by omega
      have hk0 : k ≤ j₀ := by omega
      have hkp : k + 1 ≤ j₀ := by omega
      have hne : k ≠ j := by omega
      simpa [ψ, hkm, hk0, hkp, hne] using greenKernel_column_eq a b hE j k
    · by_cases hk2 : k = j₀
      · subst hk2
        have hkm : k - 1 ≤ k := by omega
        have hk0 : k ≤ k := le_rfl
        have hkp : ¬ k + 1 ≤ k := by omega
        have hne : k ≠ j := by omega
        simpa [ψ, hkm, hk0, hkp, ha, hne] using greenKernel_column_eq a b hE j k
      · by_cases hk3 : k = j₀ + 1
        · subst hk3
          have hkm_eq : j₀ + 1 - 1 = j₀ := by omega
          have hk0 : ¬ j₀ + 1 ≤ j₀ := by omega
          have hkp : ¬ j₀ + 1 + 1 ≤ j₀ := by omega
          simp [ψ, hkm_eq, hk0, hkp, ha]
        · have hkm : ¬ k - 1 ≤ j₀ := by omega
          have hk0 : ¬ k ≤ j₀ := by omega
          have hkp : ¬ k + 1 ≤ j₀ := by omega
          simp [ψ, hkm, hk0, hkp]
  have hψ0 : ψ = 0 := by
    have hinv : Ring.inverse Aop (Aop ψ) = Ring.inverse Aop 0 :=
      congrArg (fun x ↦ Ring.inverse Aop x) hAψ
    rw [map_zero] at hinv
    change (Ring.inverse Aop * Aop) ψ = 0 at hinv
    rwa [Ring.inverse_mul_cancel Aop hunit] at hinv
  have hψn : ψ n = 0 := congr($hψ0 n)
  simpa [ψ, hn] using hψn

/-- Right zero-hopping decoupling: if $E \notin \sigma(J_{a,b})$ and $a_{j_0} = 0$, then
$g_j(n) = 0$ for all $j \le j_0$ and $n > j_0$. -/
theorem greenKernel_eq_zero_of_hopping_zero_right (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) {E : ℂ} (hE : E ∉ spectrum ℂ (complexJacobiOp a b))
    {j₀ j n : ℤ} (ha : a j₀ = 0) (hj : j ≤ j₀) (hn : j₀ < n) :
    greenKernel a b E j n = 0 := by
  have hleft := greenKernel_eq_zero_of_hopping_zero_left a b
    (star_notMem_spectrum a b hE) ha hn hj
  rw [← star_greenKernel] at hleft
  exact star_eq_zero.mp hleft

/-- Finite-block inversion between two zero hoppings: if $E \notin \sigma(J_{a,b})$ and
$a_{j_1} = a_{j_2} = 0$ with $j_1 < j_2$, then on $N = (j_2 - j_1).\mathrm{toNat}$ the matrix
$G_{i,k} = g_{j_1 + 1 + k}(j_1 + 1 + i)$ is a two-sided inverse of
`complexDirichletMatrix a b (j₁ + 1) N - E • 1`. -/
theorem greenKernel_finite_block_inv (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    {E : ℂ} (hE : E ∉ spectrum ℂ (complexJacobiOp a b)) {j₁ j₂ : ℤ} (hj : j₁ < j₂)
    (ha₁ : a j₁ = 0) (ha₂ : a j₂ = 0) :
    let N : ℕ := (j₂ - j₁).toNat
    let G : Matrix (Fin N) (Fin N) ℂ :=
      fun i k ↦ greenKernel a b E (j₁ + 1 + (k : ℕ)) (j₁ + 1 + (i : ℕ))
    (complexDirichletMatrix a b (j₁ + 1) N - E • 1) * G = 1 ∧
      G * (complexDirichletMatrix a b (j₁ + 1) N - E • 1) = 1 := by
  intro N G
  have hN : (N : ℤ) = j₂ - j₁ := by omega
  have hright : (complexDirichletMatrix a b (j₁ + 1) N - E • 1) * G = 1 := by
    ext i k
    let u : Fin N → ℂ := fun m ↦ G m k
    have hmul : ((complexDirichletMatrix a b (j₁ + 1) N - E • 1) * G) i k =
        (complexDirichletMatrix a b (j₁ + 1) N *ᵥ u) i - E * u i := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      rfl
    rw [hmul, complexDirichletMatrix_mulVec]
    set n : ℤ := j₁ + 1 + (i : ℕ)
    set j : ℤ := j₁ + 1 + (k : ℕ)
    have hleft_term :
        (if 0 < (i : ℕ) then star (a (n - 1)) * u ⟨(i : ℕ) - 1, by omega⟩ else 0) =
          star (a (n - 1)) * greenKernel a b E j (n - 1) := by
      split_ifs with hi
      · have hidx : j₁ + 1 + (((i : ℕ) - 1 : ℕ) : ℤ) = n - 1 := by
          dsimp [n]; rw [Nat.cast_sub hi, Nat.cast_one]; ring
        simp [u, G, j, hidx]
      · have hn1 : n - 1 = j₁ := by dsimp [n]; omega
        rw [hn1, ha₁, star_zero, zero_mul]
    have hright_term :
        (if hi : (i : ℕ) + 1 < N then a n * u ⟨(i : ℕ) + 1, hi⟩ else 0) =
          a n * greenKernel a b E j (n + 1) := by
      split_ifs with hi
      · have hidx : j₁ + 1 + ((i : ℕ) + 1 : ℤ) = n + 1 := by dsimp [n]; ring
        change a n * greenKernel a b E j (j₁ + 1 + (((i : ℕ) + 1 : ℕ) : ℤ)) = _
        rw [Nat.cast_add, Nat.cast_one, hidx]
      · have hn2 : n = j₂ := by dsimp [n]; omega
        rw [hn2, ha₂, zero_mul]
    have hcol := greenKernel_column_eq a b hE j n
    have hsum : (if 0 < (i : ℕ) then star (a (n - 1)) * u ⟨(i : ℕ) - 1, by omega⟩ else 0) +
          (b n : ℂ) * u i +
          (if hi : (i : ℕ) + 1 < N then a n * u ⟨(i : ℕ) + 1, hi⟩ else 0) - E * u i =
        star (a (n - 1)) * greenKernel a b E j (n - 1) + a n * greenKernel a b E j (n + 1) +
          ((b n : ℂ) - E) * greenKernel a b E j n := by
      rw [hleft_term, hright_term]
      change _ + (b n : ℂ) * greenKernel a b E j n + _ - E * greenKernel a b E j n = _
      ring
    rw [hsum, hcol, Matrix.one_apply]
    have hiff : n = j ↔ i = k := ⟨fun heq ↦ Fin.ext (by dsimp [n, j] at heq; omega),
      fun heq ↦ by dsimp [n, j]; rw [heq]⟩
    by_cases hik : i = k
    · simp [hik, hiff.mpr hik]
    · simp [hik, mt hiff.mp hik]
  exact ⟨hright, mul_eq_one_comm.mp hright⟩

/-! ### Combes–Thomas Exponential Off-Diagonal Decay -/

private lemma abs_exp_sub_one_le {η t : ℝ} (ht : |t| ≤ η) :
    |Real.exp t - 1| ≤ Real.exp η - 1 := by
  have hle := abs_le.mp ht
  have h1 : Real.exp t ≤ Real.exp η := Real.exp_le_exp.mpr hle.2
  have h2 : Real.exp (-η) ≤ Real.exp t := Real.exp_le_exp.mpr hle.1
  have h3 : 1 - Real.exp (-η) ≤ Real.exp η - 1 := by
    have hsq : 0 ≤ (Real.exp η - 1) ^ 2 := sq_nonneg _
    have hmul : Real.exp η * (Real.exp η - 1 - (1 - Real.exp (-η))) = (Real.exp η - 1) ^ 2 := by
      have hprod : Real.exp η * Real.exp (-η) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination hprod
    have hpos : 0 < Real.exp η := Real.exp_pos η
    have hdiff : 0 ≤ Real.exp η - 1 - (1 - Real.exp (-η)) := by nlinarith
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma abs_min_sub_min_le (x y c : ℝ) : |min x c - min y c| ≤ |x - y| := by
  rcases le_total x c with hxc | hcx <;> rcases le_total y c with hyc | hcy
  · simp [min_eq_left hxc, min_eq_left hyc]
  · rw [min_eq_left hxc, min_eq_right hcy, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hcx, min_eq_left hyc, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · simp [min_eq_right hcx, min_eq_right hcy]

private lemma conj_resolvent_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {Aop Rx D Di P : H →L[ℂ] H} {K : ℝ} (hK : 0 < K)
    (hRx_le : ‖Rx‖ ≤ K) (hRxA : Rx * Aop = 1) (hARx : Aop * Rx = 1)
    (hDDi : D * Di = 1) (hDiD : Di * D = 1)
    (hP_def : P = D * Aop * Di - Aop) (hP_le : ‖P‖ ≤ (2 * K)⁻¹) :
    ‖D * Rx * Di‖ ≤ 2 * K := by
  let t : H →L[ℂ] H := -(Rx * P)
  have ht_le : ‖t‖ ≤ 1 / 2 := by
    rw [norm_neg]
    calc ‖Rx * P‖ ≤ ‖Rx‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le Rx P
      _ ≤ K * (2 * K)⁻¹ := mul_le_mul hRx_le hP_le (norm_nonneg P) hK.le
      _ = 1 / 2 := by
        rw [← div_eq_mul_inv, div_eq_iff (by positivity : (2 * K : ℝ) ≠ 0)]
        ring
  let u := Units.oneSub t (lt_of_le_of_lt ht_le (by norm_num))
  have hu_inv_le : ‖(↑(u⁻¹) : H →L[ℂ] H)‖ ≤ 2 := by
    have hu_eq : (↑(u⁻¹) : H →L[ℂ] H) = 1 + t * (↑(u⁻¹) : H →L[ℂ] H) := by
      have hmul : (1 - t) * (↑(u⁻¹) : H →L[ℂ] H) = 1 := by simp [u]
      rw [sub_mul, one_mul] at hmul
      exact eq_add_of_sub_eq hmul
    have hnorm : ‖(↑(u⁻¹) : H →L[ℂ] H)‖ ≤ 1 + (1 / 2) * ‖(↑(u⁻¹) : H →L[ℂ] H)‖ := by
      calc ‖(↑(u⁻¹) : H →L[ℂ] H)‖ = ‖(1 : H →L[ℂ] H) + t * (↑(u⁻¹) : H →L[ℂ] H)‖ :=
            congrArg norm hu_eq
        _ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖t * (↑(u⁻¹) : H →L[ℂ] H)‖ := norm_add_le _ _
        _ ≤ 1 + ‖t‖ * ‖(↑(u⁻¹) : H →L[ℂ] H)‖ :=
            add_le_add ContinuousLinearMap.norm_id_le (ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ 1 + (1 / 2) * ‖(↑(u⁻¹) : H →L[ℂ] H)‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right ht_le (norm_nonneg _))
    linarith
  have hconj_eq : D * Rx * Di = (↑(u⁻¹) : H →L[ℂ] H) * Rx := by
    let B : H →L[ℂ] H := D * Aop * Di
    have hB_left : (D * Rx * Di) * B = 1 := by
      calc (D * Rx * Di) * (D * Aop * Di)
          = D * Rx * (Di * D) * Aop * Di := by simp only [mul_assoc]
        _ = D * (Rx * Aop) * Di := by rw [hDiD, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [hRxA, mul_one, hDDi]
    have hB_fac : B = Aop * (u : H →L[ℂ] H) := by
      have hu_val : (u : H →L[ℂ] H) = 1 + Rx * P := by simp [u, t]
      rw [hu_val, mul_add, mul_one, ← mul_assoc, hARx, one_mul, hP_def]
      simp [B]
    have hB_right : B * ((↑(u⁻¹) : H →L[ℂ] H) * Rx) = 1 := by
      rw [hB_fac, mul_assoc Aop, ← mul_assoc (u : H →L[ℂ] H), u.mul_inv, one_mul, hARx]
    calc D * Rx * Di = (D * Rx * Di) * (B * ((↑(u⁻¹) : H →L[ℂ] H) * Rx)) := by
          rw [hB_right, mul_one]
      _ = ((D * Rx * Di) * B) * ((↑(u⁻¹) : H →L[ℂ] H) * Rx) := by simp only [mul_assoc]
      _ = (↑(u⁻¹) : H →L[ℂ] H) * Rx := by rw [hB_left, one_mul]
  rw [hconj_eq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hu_inv_le hRx_le (norm_nonneg Rx) (by norm_num))

private lemma cutoff_weight_step (j : ℤ) (L : ℕ) (k d : ℤ) (hd : |d| = 1) :
    |min |(k - j : ℝ)| (L : ℝ) - min |((k + d : ℤ) - j : ℝ)| (L : ℝ)| ≤ 1 := by
  calc |min |(k - j : ℝ)| (L : ℝ) - min |((k + d : ℤ) - j : ℝ)| (L : ℝ)|
      ≤ abs (|(k - j : ℝ)| - |((k + d : ℤ) - j : ℝ)|) := abs_min_sub_min_le _ _ _
    _ ≤ |(k - j : ℝ) - ((k + d : ℤ) - j : ℝ)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |(d : ℝ)| := by
        push_cast
        rw [show (k : ℝ) - (j : ℝ) - ((k : ℝ) + (d : ℝ) - (j : ℝ)) = -(d : ℝ) by ring, abs_neg]
    _ = 1 := by exact_mod_cast hd

/-- Explicit Combes–Thomas exponential decay rate $\gamma(\delta, M) = \log(1 + \delta / (4(M+1)))$
associated with a spectral distance lower bound $\delta > 0$ and hopping bound $M \ge 0$. -/
def combesThomasRate (δ M : ℝ) : ℝ := Real.log (1 + δ / (4 * (M + 1)))

/-- Definitional equality for `combesThomasRate`. -/
lemma combesThomasRate_def (δ M : ℝ) :
    combesThomasRate δ M = Real.log (1 + δ / (4 * (M + 1))) := by rfl

/-- Zero spectral distance gives decay rate `0`. -/
@[simp, grind =] lemma combesThomasRate_zero_left (M : ℝ) : combesThomasRate 0 M = 0 := by
  simp [combesThomasRate_def]

/-- Exponential of `combesThomasRate δ M` for `0 ≤ δ` and `0 ≤ M`. -/
@[simp, grind =] lemma exp_combesThomasRate {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) :
    Real.exp (combesThomasRate δ M) = 1 + δ / (4 * (M + 1)) := by
  rw [combesThomasRate_def]
  exact Real.exp_log (by positivity)

/-- Positivity of `combesThomasRate δ M` whenever `0 < δ` and `0 ≤ M`. -/
theorem combesThomasRate_pos {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    0 < combesThomasRate δ M := by
  rw [combesThomasRate_def]
  exact Real.log_pos (by linarith [div_pos hδ (by positivity : (0 : ℝ) < 4 * (M + 1))])

private lemma norm_conj_sub_complexJacobiOp_le (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (E : ℂ) {M η : ℝ} (hM : ‖a‖ ≤ M) (hη : 0 < η)
    {φ : ℤ → ℝ} (hφ_plus : ∀ k, |φ k - φ (k + 1)| ≤ 1) (hφ_minus : ∀ k, |φ k - φ (k - 1)| ≤ 1)
    (dE dEi : lp (fun _ : ℤ ↦ ℂ) ⊤) (hdE : ∀ k, dE k = (Real.exp (η * φ k) : ℂ))
    (hdEi : ∀ k, dEi k = (Real.exp (-(η * φ k)) : ℂ)) :
    let Aop : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
      complexJacobiOp a b - E • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
    ‖lp.diagonalCLM (p := 2) dE * Aop * lp.diagonalCLM (p := 2) dEi - Aop‖ ≤
      2 * (M * (Real.exp η - 1)) := by
  intro Aop
  have hM_nn : 0 ≤ M := (norm_nonneg a).trans hM
  have hexp_nn : 0 ≤ Real.exp η - 1 := by linarith [Real.one_le_exp hη.le]
  have ha_le : ∀ k, ‖a k‖ ≤ M := fun k ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero a k).trans hM
  have hstep_bd : ∀ (c : ℂ) {t : ℝ}, |t| ≤ 1 → ‖c‖ ≤ M →
      ‖c * ((Real.exp (η * t) - 1 : ℝ) : ℂ)‖ ≤ M * (Real.exp η - 1) := fun c t ht hc ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul hc (abs_exp_sub_one_le ?_) (abs_nonneg _) hM_nn
    rw [abs_mul, abs_of_pos hη]
    simpa using mul_le_mul_of_nonneg_left ht hη.le
  let dPlus : lp (fun _ : ℤ ↦ ℂ) ⊤ :=
    ⟨fun k ↦ a k * ((Real.exp (η * (φ k - φ (k + 1))) - 1 : ℝ) : ℂ),
      memℓp_infty ⟨M * (Real.exp η - 1), by
        rintro _ ⟨k, rfl⟩; exact hstep_bd (a k) (hφ_plus k) (ha_le k)⟩⟩
  let dMinus : lp (fun _ : ℤ ↦ ℂ) ⊤ :=
    ⟨fun k ↦ star (a (k - 1)) * ((Real.exp (η * (φ k - φ (k - 1))) - 1 : ℝ) : ℂ),
      memℓp_infty ⟨M * (Real.exp η - 1), by
        rintro _ ⟨k, rfl⟩
        exact hstep_bd (star (a (k - 1))) (hφ_minus k) (by simpa using ha_le (k - 1))⟩⟩
  let S : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap
  let Si : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap
  have hP_eq : lp.diagonalCLM (p := 2) dE * Aop * lp.diagonalCLM (p := 2) dEi - Aop =
      lp.diagonalCLM (p := 2) dPlus * S + lp.diagonalCLM (p := 2) dMinus * Si := by
    ext ψ k
    have hexp_p : (Real.exp (η * φ k) : ℂ) * (Real.exp (-(η * φ (k + 1))) : ℂ) =
        (Real.exp (η * (φ k - φ (k + 1))) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    have hexp_m : (Real.exp (η * φ k) : ℂ) * (Real.exp (-(η * φ (k - 1))) : ℂ) =
        (Real.exp (η * (φ k - φ (k - 1))) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    have hexp_0 : (Real.exp (η * φ k) : ℂ) * (Real.exp (-(η * φ k)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    simp only [Aop, S, Si, sub_apply, add_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self,
      lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, lp.diagonalCLM_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, JacobiOperator.bilateralShift_apply,
      JacobiOperator.bilateralShift_symm_apply, complexJacobiOp_apply, hdE, hdEi]
    change (Real.exp (η * φ k) : ℂ) *
        (star (a (k - 1)) * ((Real.exp (-(η * φ (k - 1))) : ℂ) * ψ (k - 1)) +
          a k * ((Real.exp (-(η * φ (k + 1))) : ℂ) * ψ (k + 1)) +
          (b k : ℂ) * ((Real.exp (-(η * φ k)) : ℂ) * ψ k) -
          E * ((Real.exp (-(η * φ k)) : ℂ) * ψ k)) -
        (star (a (k - 1)) * ψ (k - 1) + a k * ψ (k + 1) + (b k : ℂ) * ψ k - E * ψ k) =
      a k * ((Real.exp (η * (φ k - φ (k + 1))) - 1 : ℝ) : ℂ) * ψ (k + 1) +
        star (a (k - 1)) * ((Real.exp (η * (φ k - φ (k - 1))) - 1 : ℝ) : ℂ) * ψ (k - 1)
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination a k * ψ (k + 1) * hexp_p + star (a (k - 1)) * ψ (k - 1) * hexp_m +
      ((b k : ℂ) - E) * ψ k * hexp_0
  have hdPlus_le : ‖dPlus‖ ≤ M * (Real.exp η - 1) :=
    lp.norm_le_of_forall_le (mul_nonneg hM_nn hexp_nn) fun k ↦ hstep_bd (a k) (hφ_plus k) (ha_le k)
  have hdMinus_le : ‖dMinus‖ ≤ M * (Real.exp η - 1) :=
    lp.norm_le_of_forall_le (mul_nonneg hM_nn hexp_nn) fun k ↦
      hstep_bd (star (a (k - 1))) (hφ_minus k) (by simpa using ha_le (k - 1))
  have h2 : ‖lp.diagonalCLM (p := 2) dPlus * S‖ ≤ M * (Real.exp η - 1) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      rw [lp.norm_diagonalCLM]
      calc ‖dPlus‖ * ‖S‖ ≤ (M * (Real.exp η - 1)) * 1 :=
            mul_le_mul hdPlus_le
              JacobiOperator.bilateralShift.toLinearIsometry.norm_toContinuousLinearMap_le
              (norm_nonneg S) (mul_nonneg hM_nn hexp_nn)
        _ = M * (Real.exp η - 1) := mul_one _
  have h3 : ‖lp.diagonalCLM (p := 2) dMinus * Si‖ ≤ M * (Real.exp η - 1) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      rw [lp.norm_diagonalCLM]
      calc ‖dMinus‖ * ‖Si‖ ≤ (M * (Real.exp η - 1)) * 1 :=
            mul_le_mul hdMinus_le
              JacobiOperator.bilateralShift.symm.toLinearIsometry.norm_toContinuousLinearMap_le
              (norm_nonneg Si) (mul_nonneg hM_nn hexp_nn)
        _ = M * (Real.exp η - 1) := mul_one _
  rw [hP_eq]
  linarith [norm_add_le (lp.diagonalCLM (p := 2) dPlus * S) (lp.diagonalCLM (p := 2) dMinus * Si)]

/-- **Combes–Thomas exponential off-diagonal decay** for `complexJacobiOp a b`: whenever
$E \notin \sigma(J_{a,b})$, $0 < \delta \le \mathrm{dist}(E, \sigma(J_{a,b}))$, and
$\|a\|_\infty \le M$, every entry of the Green's function obeys
$|g_j(n)| \le (2/\delta) e^{-\gamma(\delta, M) |n - j|}$. -/
theorem norm_greenKernel_le_combesThomas (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    {E : ℂ} (hE : E ∉ spectrum ℂ (complexJacobiOp a b)) {δ M : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ Metric.infDist E (spectrum ℂ (complexJacobiOp a b))) (hM : ‖a‖ ≤ M) (j n : ℤ) :
    ‖greenKernel a b E j n‖ ≤ (2 / δ) * Real.exp (-combesThomasRate δ M * |(n - j : ℝ)|) := by
  have : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) := nontrivial_l2_int
  have hM_nn : 0 ≤ M := (norm_nonneg a).trans hM
  let K : ℝ := δ⁻¹
  let η : ℝ := combesThomasRate δ M
  have hη : 0 < η := combesThomasRate_pos hδ hM_nn
  have hexpη : Real.exp η = 1 + δ / (4 * (M + 1)) := exp_combesThomasRate hδ.le hM_nn
  let Aop : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    complexJacobiOp a b - E • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
  let Rx := Ring.inverse Aop
  have hunit : IsUnit Aop := (isUnit_sub_smul_iff_notMem_spectrum _ _).mpr hE
  have hRx_le : ‖Rx‖ ≤ K := by
    rw [norm_ringInverse_sub_smul_eq_inv_infDist (isSelfAdjoint_complexJacobiOp a b) hE]
    exact inv_anti₀ hδ hδ_le
  let L : ℕ := (n - j).natAbs
  let φ : ℤ → ℝ := fun k ↦ min |(k - j : ℝ)| (L : ℝ)
  have hφ_j : φ j = 0 := by simp [φ]
  have hφ_n : φ n = |(n - j : ℝ)| := by
    have hL : (L : ℝ) = |(n - j : ℝ)| := by
      dsimp [L]; rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    simp [φ, hL]
  have hφ_plus : ∀ k, |φ k - φ (k + 1)| ≤ 1 := fun k ↦ cutoff_weight_step j L k 1 (by decide)
  have hφ_minus : ∀ k, |φ k - φ (k - 1)| ≤ 1 := fun k ↦ by
    have h := cutoff_weight_step j L k (-1) (by decide)
    rwa [← sub_eq_add_neg] at h
  let dE : lp (fun _ : ℤ ↦ ℂ) ⊤ := ⟨fun k ↦ (Real.exp (η * φ k) : ℂ),
    memℓp_infty ⟨Real.exp (η * L), by
      rintro _ ⟨k, rfl⟩; dsimp only
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hη.le)⟩⟩
  let dEi : lp (fun _ : ℤ ↦ ℂ) ⊤ := ⟨fun k ↦ (Real.exp (-(η * φ k)) : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩; dsimp only
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hη.le (le_min (abs_nonneg _) (Nat.cast_nonneg L))))⟩⟩
  let D : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := lp.diagonalCLM (p := 2) dE
  let Di : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := lp.diagonalCLM (p := 2) dEi
  have hDDi : D * Di = 1 := by
    ext ψ k
    simp only [D, Di, mul_apply_eq_comp, one_apply_eq_self, lp.diagonalCLM_apply]
    change (Real.exp (η * φ k) : ℂ) * ((Real.exp (-(η * φ k)) : ℂ) * ψ k) = ψ k
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  have hDiD : Di * D = 1 := by
    ext ψ k
    simp only [D, Di, mul_apply_eq_comp, one_apply_eq_self, lp.diagonalCLM_apply]
    change (Real.exp (-(η * φ k)) : ℂ) * ((Real.exp (η * φ k) : ℂ) * ψ k) = ψ k
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  have hP_le : ‖D * Aop * Di - Aop‖ ≤ (2 * K)⁻¹ := by
    have h1 := norm_conj_sub_complexJacobiOp_le a b E hM hη hφ_plus hφ_minus dE dEi
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hM1 : (0 : ℝ) < M + 1 := by linarith
    have hratio : M / (M + 1) ≤ 1 := (div_le_one hM1).mpr (by linarith)
    have hsub : Real.exp η - 1 = δ / (4 * (M + 1)) := by linarith
    have hKinv : (2 * K)⁻¹ = δ / 2 := by
      dsimp [K]; rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    refine h1.trans ?_
    rw [hsub, hKinv,
      show 2 * (M * (δ / (4 * (M + 1)))) = (M / (M + 1)) * (δ / 2) by field_simp [hM1.ne']; ring]
    simpa [one_mul] using mul_le_mul_of_nonneg_right hratio (by positivity : 0 ≤ δ / 2)
  have hconj_norm : ‖D * Rx * Di‖ ≤ 2 * K :=
    conj_resolvent_bound (inv_pos.mpr hδ) hRx_le (Ring.inverse_mul_cancel Aop hunit)
      (Ring.mul_inverse_cancel Aop hunit) hDDi hDiD rfl hP_le
  let δj : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 j (1 : ℂ)
  have hDi_single : Di δj = δj := by
    simp only [Di, δj, lp.diagonalCLM_single]
    congr 1
    change (Real.exp (-(η * φ j)) : ℂ) * 1 = 1
    rw [hφ_j, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
  have hstep : Real.exp (η * |(n - j : ℝ)|) * ‖greenKernel a b E j n‖ ≤ 2 * K := by
    have hD_eval : ‖(D (Rx δj)) n‖ = Real.exp (η * |(n - j : ℝ)|) * ‖greenKernel a b E j n‖ := by
      simp only [D, lp.diagonalCLM_apply]
      change ‖(Real.exp (η * φ n) : ℂ) * (Rx δj) n‖ = _
      rw [hφ_n, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rfl
    have h2 : D (Rx δj) = (D * Rx * Di) δj := by
      change D (Rx δj) = D (Rx (Di δj)); rw [hDi_single]
    have h4 : ‖δj‖ = 1 := by simp [δj, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    rw [← hD_eval]
    calc ‖(D (Rx δj)) n‖ ≤ ‖D (Rx δj)‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ n
      _ = ‖(D * Rx * Di) δj‖ := by rw [h2]
      _ ≤ ‖D * Rx * Di‖ * ‖δj‖ := (D * Rx * Di).le_opNorm δj
      _ ≤ 2 * K := by rw [h4, mul_one]; exact hconj_norm
  have hmul_neg := mul_le_mul_of_nonneg_right hstep (Real.exp_pos (-η * |(n - j : ℝ)|)).le
  have hcancel : Real.exp (η * |(n - j : ℝ)|) * Real.exp (-η * |(n - j : ℝ)|) = 1 := by
    rw [← Real.exp_add, show η * |(n - j : ℝ)| + -η * |(n - j : ℝ)| = 0 by ring, Real.exp_zero]
  rw [show Real.exp (η * |(n - j : ℝ)|) * ‖greenKernel a b E j n‖ * Real.exp (-η * |(n - j : ℝ)|) =
      (Real.exp (η * |(n - j : ℝ)|) * Real.exp (-η * |(n - j : ℝ)|)) *
        ‖greenKernel a b E j n‖ by ring, hcancel, one_mul] at hmul_neg
  simpa only [K, div_eq_mul_inv] using hmul_neg

/-- Combes–Thomas exponential off-diagonal decay specialized to the exact spectral distance
$\delta = \mathrm{dist}(E, \sigma(J_{a,b}))$ and hopping norm $M = \|a\|_\infty$. -/
theorem norm_greenKernel_le_combesThomas_infDist (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) {E : ℂ} (hE : E ∉ spectrum ℂ (complexJacobiOp a b)) (j n : ℤ) :
    ‖greenKernel a b E j n‖ ≤
      (2 / Metric.infDist E (spectrum ℂ (complexJacobiOp a b))) *
        Real.exp (-combesThomasRate (Metric.infDist E (spectrum ℂ (complexJacobiOp a b))) ‖a‖ *
          |(n - j : ℝ)|) := by
  have hinf_pos : 0 < Metric.infDist E (spectrum ℂ (complexJacobiOp a b)) :=
    ((isCompact_spectrum_complexJacobiOp a b).isClosed.notMem_iff_infDist_pos
      (spectrum_complex_complexJacobiOp_nonempty a b)).mp hE
  exact norm_greenKernel_le_combesThomas a b hE hinf_pos le_rfl le_rfl j n

private lemma tendsto_two_add_pow_mul_exp_neg {γ : ℝ} (hγ : 0 < γ) (d : ℕ) :
    Tendsto (fun R : ℕ ↦ (2 + (R : ℝ)) ^ d * Real.exp (-γ * (R : ℝ))) atTop (𝓝 0) := by
  have hu : Tendsto (fun R : ℕ ↦ γ * (2 + (R : ℝ))) atTop atTop :=
    (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop hγ
  have hscaled := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp hu).const_mul
    (γ ^ d * Real.exp (-2 * γ))⁻¹
  rw [mul_zero] at hscaled
  refine hscaled.congr fun R ↦ ?_
  simp only [Function.comp_apply, mul_pow]
  have hexp_split : Real.exp (-(γ * (2 + (R : ℝ)))) =
      Real.exp (-2 * γ) * Real.exp (-γ * (R : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hne : γ ^ d * Real.exp (-2 * γ) ≠ 0 := by positivity
  rw [hexp_split]
  field_simp [hne]

private lemma exists_boundary_sum_formalDiff (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    {E : ℂ} (hE : E ∉ spectrum ℂ (complexJacobiOp a b)) {ψ : ℤ → ℂ}
    (hsol : ∀ n : ℤ, complexFormalDiff a b ψ n = E * ψ n) {C : ℝ} {d : ℕ}
    (hC : ∀ n : ℤ, ‖ψ n‖ ≤ C * (1 + |(n : ℝ)|) ^ d) (hC_nn : 0 ≤ C) (j : ℤ) {R : ℕ}
    (hR : j.natAbs + 1 ≤ R) :
    let S : Finset ℤ := {-(R : ℤ) - 1, -(R : ℤ), (R : ℤ), (R : ℤ) + 1}
    ∃ w : ℤ → ℂ, ψ j = ∑ m ∈ S, w m * greenKernel a b E m j ∧
      ∀ m ∈ S, ‖w m‖ ≤ ‖a‖ * (C * (2 + (R : ℝ)) ^ d) := by
  intro S
  have hR1 : (1 : ℤ) ≤ (R : ℤ) := by omega
  have hj_le : -(R : ℤ) ≤ j ∧ j ≤ (R : ℤ) := by omega
  let Aop : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    complexJacobiOp a b - E • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
  have hunit : IsUnit Aop := (isUnit_sub_smul_iff_notMem_spectrum _ _).mpr hE
  let ψR : lp (fun _ : ℤ ↦ ℂ) 2 :=
    ⟨fun k : ℤ ↦ if -(R : ℤ) ≤ k ∧ k ≤ (R : ℤ) then ψ k else 0, by
      refine memℓp_gen (summable_of_ne_finset_zero (s := Finset.Icc (-(R : ℤ)) (R : ℤ))
        fun k hk ↦ ?_)
      simp only [Finset.mem_Icc] at hk
      simp [hk]⟩
  have hψR_in : ∀ k : ℤ, -(R : ℤ) ≤ k → k ≤ (R : ℤ) → ψR k = ψ k := fun k h1 h2 ↦ by
    change (if -(R : ℤ) ≤ k ∧ k ≤ (R : ℤ) then ψ k else 0) = ψ k
    simp [h1, h2]
  have hψR_out : ∀ k : ℤ, k < -(R : ℤ) ∨ (R : ℤ) < k → ψR k = 0 := fun k hk ↦ by
    change (if -(R : ℤ) ≤ k ∧ k ≤ (R : ℤ) then ψ k else 0) = 0
    have hnot : ¬ (-(R : ℤ) ≤ k ∧ k ≤ (R : ℤ)) := by omega
    simp [hnot]
  let w : lp (fun _ : ℤ ↦ ℂ) 2 := Aop ψR
  have hw_eval : ∀ m : ℤ, w m =
      star (a (m - 1)) * ψR (m - 1) + a m * ψR (m + 1) + ((b m : ℂ) - E) * ψR m := fun m ↦ by
    change complexJacobiOp a b ψR m - E * ψR m = _
    rw [complexJacobiOp_apply]; ring
  have hw_out : ∀ m : ℤ, m ∉ S → w m = 0 := fun m hm ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [hw_eval]
    by_cases hlt : m < -(R : ℤ) - 1
    · rw [hψR_out (m - 1) (Or.inl (by omega)), hψR_out m (Or.inl (by omega)),
        hψR_out (m + 1) (Or.inl (by omega))]; simp
    · by_cases hgt : (R : ℤ) + 1 < m
      · rw [hψR_out (m - 1) (Or.inr (by omega)), hψR_out m (Or.inr (by omega)),
          hψR_out (m + 1) (Or.inr (by omega))]; simp
      · rw [hψR_in (m - 1) (by omega) (by omega), hψR_in m (by omega) (by omega),
          hψR_in (m + 1) (by omega) (by omega)]
        have hsolm := hsol m
        rw [complexFormalDiff_apply] at hsolm
        linear_combination hsolm
  have hw_eq_sum : w = ∑ m ∈ S, w m • lp.single (E := fun _ : ℤ ↦ ℂ) 2 m (1 : ℂ) := by
    ext k
    rw [lp.coeFn_sum, Finset.sum_apply]
    by_cases hk : k ∈ S
    · rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk
        rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_eq_of_ne (Ne.symm hmk),
          smul_zero]
      · exact fun hnot ↦ absurd hk hnot
    · rw [hw_out k hk, Finset.sum_eq_zero]
      intro m hm
      have hkm : k ≠ m := fun h ↦ hk (h ▸ hm)
      rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_eq_of_ne hkm, smul_zero]
  have hψR_eq : ψR = ∑ m ∈ S, w m • Ring.inverse Aop (lp.single 2 m 1) := by
    have hinv : Ring.inverse Aop w =
        Ring.inverse Aop (∑ m ∈ S, w m • lp.single (E := fun _ : ℤ ↦ ℂ) 2 m (1 : ℂ)) :=
      congrArg (fun x ↦ Ring.inverse Aop x) hw_eq_sum
    rw [map_sum] at hinv
    have hleft : Ring.inverse Aop w = ψR := by
      change (Ring.inverse Aop * Aop) ψR = ψR
      rw [Ring.inverse_mul_cancel Aop hunit]; rfl
    simpa [hleft, map_smul] using hinv
  have hψj : ψ j = ∑ m ∈ S, w m * greenKernel a b E m j := by
    have heval := congr($hψR_eq j)
    rw [hψR_in j hj_le.1 hj_le.2, lp.coeFn_sum, Finset.sum_apply] at heval
    simpa [greenKernel_def, Aop] using heval
  have hterm_bd : ∀ (c : ℂ) (k : ℤ), ‖c‖ ≤ ‖a‖ → -(R : ℤ) - 1 ≤ k → k ≤ (R : ℤ) + 1 →
      ‖c * ψ k‖ ≤ ‖a‖ * (C * (2 + (R : ℝ)) ^ d) := fun c k hc hk1 hk2 ↦ by
    have hk_abs : |(k : ℝ)| ≤ (R : ℝ) + 1 := by
      rw [abs_le]
      exact ⟨by exact_mod_cast (by omega : -((R : ℤ) + 1) ≤ k), by exact_mod_cast hk2⟩
    have hbase : 1 + |(k : ℝ)| ≤ 2 + (R : ℝ) := by linarith
    have hψk : ‖ψ k‖ ≤ C * (2 + (R : ℝ)) ^ d :=
      (hC k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d) hC_nn)
    rw [norm_mul]
    exact mul_le_mul hc hψk (norm_nonneg _) (norm_nonneg a)
  have ha_bd : ∀ k : ℤ, ‖a k‖ ≤ ‖a‖ := fun k ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero a k
  refine ⟨fun m ↦ w m, hψj, fun m hm ↦ ?_⟩
  dsimp only
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · have hwm : w (-(R : ℤ) - 1) = a (-(R : ℤ) - 1) * ψ (-(R : ℤ)) := by
      rw [hw_eval, hψR_out (-(R : ℤ) - 1 - 1) (Or.inl (by omega)),
        hψR_out (-(R : ℤ) - 1) (Or.inl (by omega)),
        show -(R : ℤ) - 1 + 1 = -(R : ℤ) by omega, hψR_in (-(R : ℤ)) (by omega) (by omega)]
      ring
    rw [hwm]
    exact hterm_bd _ _ (ha_bd _) (by omega) (by omega)
  · have hwm : w (-(R : ℤ)) = -star (a (-(R : ℤ) - 1)) * ψ (-(R : ℤ) - 1) := by
      rw [hw_eval, hψR_out (-(R : ℤ) - 1) (Or.inl (by omega)),
        hψR_in (-(R : ℤ)) (by omega) (by omega), hψR_in (-(R : ℤ) + 1) (by omega) (by omega)]
      have hsolm := hsol (-(R : ℤ))
      rw [complexFormalDiff_apply] at hsolm
      linear_combination hsolm
    rw [hwm]
    exact hterm_bd _ _ (by simpa using ha_bd (-(R : ℤ) - 1)) (by omega) (by omega)
  · have hwm : w (R : ℤ) = -a (R : ℤ) * ψ ((R : ℤ) + 1) := by
      rw [hw_eval, hψR_in ((R : ℤ) - 1) (by omega) (by omega),
        hψR_in (R : ℤ) (by omega) (by omega), hψR_out ((R : ℤ) + 1) (Or.inr (by omega))]
      have hsolm := hsol (R : ℤ)
      rw [complexFormalDiff_apply] at hsolm
      linear_combination hsolm
    rw [hwm]
    exact hterm_bd _ _ (by simpa using ha_bd (R : ℤ)) (by omega) (by omega)
  · have hwm : w ((R : ℤ) + 1) = star (a (R : ℤ)) * ψ (R : ℤ) := by
      rw [hw_eval, show (R : ℤ) + 1 - 1 = (R : ℤ) by omega,
        hψR_in (R : ℤ) (by omega) (by omega), hψR_out ((R : ℤ) + 1) (Or.inr (by omega)),
        hψR_out ((R : ℤ) + 1 + 1) (Or.inr (by omega))]
      ring
    rw [hwm]
    exact hterm_bd _ _ (by simpa using ha_bd (R : ℤ)) (by omega) (by omega)

/-- **Absence of polynomially bounded formal eigenfunctions outside the spectrum**: if
$E \notin \sigma(J_{a,b})$ and $\psi : \mathbb{Z} \to \mathbb{C}$ is a polynomially bounded
solution of `complexFormalDiff a b ψ n = E * ψ n` for all $n \in \mathbb{Z}$, then $\psi = 0$. -/
theorem eq_zero_of_formalDiff_eq_of_poly_bound_of_notMem_spectrum (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) {E : ℂ} (hE : E ∉ spectrum ℂ (complexJacobiOp a b))
    {ψ : ℤ → ℂ} (hsol : ∀ n : ℤ, complexFormalDiff a b ψ n = E * ψ n)
    (hpoly : ∃ (C : ℝ) (d : ℕ), ∀ n : ℤ, ‖ψ n‖ ≤ C * (1 + |(n : ℝ)|) ^ d) : ψ = 0 := by
  obtain ⟨C, d, hC⟩ := hpoly
  have hC_nn : 0 ≤ C := by
    have h0 := hC 0
    simp only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  let δ : ℝ := Metric.infDist E (spectrum ℂ (complexJacobiOp a b))
  have hδ : 0 < δ :=
    ((isCompact_spectrum_complexJacobiOp a b).isClosed.notMem_iff_infDist_pos
      (spectrum_complex_complexJacobiOp_nonempty a b)).mp hE
  let γ : ℝ := combesThomasRate δ ‖a‖
  have hγ : 0 < γ := combesThomasRate_pos hδ (norm_nonneg a)
  funext j
  have hbound : ∀ R : ℕ, j.natAbs + 1 ≤ R →
      ‖ψ j‖ ≤ 4 * (‖a‖ * C * (2 / δ) * Real.exp (γ * |(j : ℝ)|)) *
        ((2 + (R : ℝ)) ^ d * Real.exp (-γ * (R : ℝ))) := by
    intro R hR
    let S : Finset ℤ := {-(R : ℤ) - 1, -(R : ℤ), (R : ℤ), (R : ℤ) + 1}
    obtain ⟨w, hψj, hw_bd⟩ := exists_boundary_sum_formalDiff a b hE hsol hC hC_nn j hR
    have hg_bd : ∀ m ∈ S, ‖greenKernel a b E m j‖ ≤
        (2 / δ) * Real.exp (γ * |(j : ℝ)|) * Real.exp (-γ * (R : ℝ)) := by
      intro m hm
      have hm_ge : (R : ℝ) ≤ |(m : ℝ)| := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; linarith
        · rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; linarith
        · rw [abs_of_nonneg (by positivity)]; exact le_rfl
        · rw [abs_of_nonneg (by push_cast; positivity)]; push_cast; linarith
      have hdist : (R : ℝ) - |(j : ℝ)| ≤ |(j - m : ℝ)| := by
        have htri : |(m : ℝ)| - |(j : ℝ)| ≤ |(m : ℝ) - (j : ℝ)| := abs_sub_abs_le_abs_sub _ _
        rw [abs_sub_comm] at htri
        linarith
      calc ‖greenKernel a b E m j‖
          ≤ (2 / δ) * Real.exp (-γ * |(j - m : ℝ)|) :=
            norm_greenKernel_le_combesThomas_infDist a b hE m j
        _ ≤ (2 / δ) * Real.exp (-γ * ((R : ℝ) - |(j : ℝ)|)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
        _ = (2 / δ) * Real.exp (γ * |(j : ℝ)|) * Real.exp (-γ * (R : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hcard : S.card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    rw [hψj]
    calc ‖∑ m ∈ S, w m * greenKernel a b E m j‖
        ≤ ∑ m ∈ S, ‖w m * greenKernel a b E m j‖ := norm_sum_le S _
      _ ≤ ∑ _m ∈ S, (‖a‖ * C * (2 / δ) * Real.exp (γ * |(j : ℝ)|)) *
            ((2 + (R : ℝ)) ^ d * Real.exp (-γ * (R : ℝ))) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [norm_mul]
          calc ‖w m‖ * ‖greenKernel a b E m j‖
              ≤ (‖a‖ * (C * (2 + (R : ℝ)) ^ d)) *
                  ((2 / δ) * Real.exp (γ * |(j : ℝ)|) * Real.exp (-γ * (R : ℝ))) :=
                mul_le_mul (hw_bd m hm) (hg_bd m hm) (norm_nonneg _) (by positivity)
            _ = (‖a‖ * C * (2 / δ) * Real.exp (γ * |(j : ℝ)|)) *
                  ((2 + (R : ℝ)) ^ d * Real.exp (-γ * (R : ℝ))) := by ring
      _ = (S.card : ℝ) * ((‖a‖ * C * (2 / δ) * Real.exp (γ * |(j : ℝ)|)) *
            ((2 + (R : ℝ)) ^ d * Real.exp (-γ * (R : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (‖a‖ * C * (2 / δ) * Real.exp (γ * |(j : ℝ)|)) *
            ((2 + (R : ℝ)) ^ d * Real.exp (-γ * (R : ℝ))) := by
          rw [mul_assoc 4]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have htend_rhs :
      Tendsto (fun R : ℕ ↦ 4 * (‖a‖ * C * (2 / δ) * Real.exp (γ * |(j : ℝ)|)) *
        ((2 + (R : ℝ)) ^ d * Real.exp (-γ * (R : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_two_add_pow_mul_exp_neg hγ d).const_mul
      (4 * (‖a‖ * C * (2 / δ) * Real.exp (γ * |(j : ℝ)|)))
  have hle0 : ‖ψ j‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs
      (eventually_atTop.mpr ⟨j.natAbs + 1, hbound⟩)
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

/-! ### Active and Sharpness Witnesses -/

/-- Active Combes–Thomas witness on non-real hopping `imaginaryHopping` with zero potential at
$E = 3$: the decay rate `combesThomasRate 1 1` is strictly positive and every Green's function entry
obeys $|g_j(n)| \le 2 e^{-\gamma(1, 1) |n - j|}$. -/
theorem combesThomas_imaginary_three :
    0 < combesThomasRate 1 1 ∧
      ∀ j n : ℤ, ‖greenKernel imaginaryHopping 0 3 j n‖ ≤
        2 * Real.exp (-combesThomasRate 1 1 * |(n - j : ℝ)|) := by
  have : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) := nontrivial_l2_int
  have hnot := three_notMem_spectrum_complexJacobiOp_imaginary.1
  have hnorm_a : ‖imaginaryHopping‖ ≤ 1 := by
    rw [imaginaryHopping_def, norm_smul, Complex.norm_I, one_mul, norm_one]
  have hinf_pos : 0 < Metric.infDist (3 : ℂ) (spectrum ℂ (complexJacobiOp imaginaryHopping 0)) :=
    ((isCompact_spectrum_complexJacobiOp imaginaryHopping 0).isClosed.notMem_iff_infDist_pos
      (spectrum_complex_complexJacobiOp_nonempty imaginaryHopping 0)).mp hnot
  have hinf_ge : 1 ≤ Metric.infDist (3 : ℂ) (spectrum ℂ (complexJacobiOp imaginaryHopping 0)) := by
    have hinv_le := norm_ringInverse_sub_three_imaginary_bounds.2
    rw [norm_ringInverse_sub_smul_eq_inv_infDist
      (isSelfAdjoint_complexJacobiOp imaginaryHopping 0) hnot] at hinv_le
    exact (inv_le_one_iff₀.mp hinv_le).resolve_left (not_le_of_gt hinf_pos)
  refine ⟨combesThomasRate_pos zero_lt_one zero_le_one, fun j n ↦ ?_⟩
  simpa only [div_one] using
    norm_greenKernel_le_combesThomas imaginaryHopping 0 hnot zero_lt_one hinf_ge hnorm_a j n

/-- Active zero-hopping decoupling witness: for $a = 0$, $b = 0$, and $E = 1$, we have
$1 \notin \sigma(J_{0,0})$, $g_j(n) = 0$ for all $j \ne n$, and $g_j(j) = -1$ for all $j$. -/
theorem greenKernel_zero_zero_one :
    (1 : ℂ) ∉ spectrum ℂ (complexJacobiOp 0 0) ∧
      (∀ j n : ℤ, j ≠ n → greenKernel 0 0 1 j n = 0) ∧
      (∀ j : ℤ, greenKernel 0 0 1 j j = -1) := by
  let Aop : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    complexJacobiOp 0 0 - (1 : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
  have hAop : Aop = -1 := by
    dsimp [Aop]
    rw [complexJacobiOp_zero_zero.1, one_smul, zero_sub]
  let u : (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)ˣ := ⟨-1, -1, by simp, by simp⟩
  have hunit : IsUnit Aop := by
    rw [hAop]
    exact ⟨u, rfl⟩
  have hnot : (1 : ℂ) ∉ spectrum ℂ (complexJacobiOp 0 0) :=
    (isUnit_sub_smul_iff_notMem_spectrum _ _).mp hunit
  have hinv : Ring.inverse Aop = -1 := by
    rw [hAop]
    exact Ring.inverse_unit u
  have hval : ∀ j n : ℤ, greenKernel 0 0 1 j n = if n = j then -1 else 0 := fun j n ↦ by
    rw [greenKernel_def]
    change (Ring.inverse Aop (lp.single 2 j 1)) n = _
    rw [hinv]
    change -(lp.single (E := fun _ : ℤ ↦ ℂ) 2 j (1 : ℂ) n) = _
    rw [lp.coeFn_single, Pi.single_apply]
    split_ifs <;> simp
  refine ⟨hnot, fun j n hne ↦ ?_, fun j ↦ ?_⟩
  · simp [hval j n, Ne.symm hne]
  · simp [hval j j]

/-- Sharpness witness for `eq_zero_of_formalDiff_eq_of_poly_bound_of_notMem_spectrum`: at the
spectral energy $E = 0 \in \sigma(J_{i\mathbf{1}, \mathbf{0}})$, the constant sequence
$\psi \equiv 1$ is nonzero, bounded, and solves `complexFormalDiff imaginaryHopping 0 ψ n = 0 * ψ n`
everywhere. -/
theorem exists_bounded_formalDiff_eq_zero_imaginary :
    (0 : ℂ) ∈ spectrum ℂ (complexJacobiOp imaginaryHopping 0) ∧
      ∃ ψ : ℤ → ℂ, ψ ≠ 0 ∧ (∀ n : ℤ, complexFormalDiff imaginaryHopping 0 ψ n = 0 * ψ n) ∧
        ∀ n : ℤ, ‖ψ n‖ ≤ 1 * (1 + |(n : ℝ)|) ^ 0 := by
  refine ⟨zero_mem_spectrum_complexJacobiOp_imaginary, fun _ ↦ 1, ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · simp [complexFormalDiff_apply]
  · simp

end ComplexJacobi
