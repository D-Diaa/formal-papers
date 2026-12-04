/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.ParisiSourlasOp

/-!
# Parisi--Sourlas Algebraic Homotopy Identities

Proves the three fundamental algebraic identities for the Parisi--Sourlas odd localization
operator `parisiSourlasOp` and potential `parisiSourlasPsi` across all three Dyson classes
`β ∈ {1, 2, 4}`:

* `parisiSourlasOp_apply_QQuad`: $D_\beta(Q) = 0$;
* `parisiSourlasOp_apply_expNeg`: $D_\beta(\exp(-t Q)) = 0$;
* `parisiSourlasOp_apply_psi`: $D_\beta(\Psi_\beta) = -Q$.

## References

* G. Parisi and N. Sourlas, *Random Magnetic Fields, Supersymmetry, and Negative Dimensions*,
  Phys. Rev. Lett. **43** (1979), 744--745, doi:10.1103/physrevlett.43.744.
* F. Constantinescu, *The supersymmetric transfer matrix for linear chains with nondiagonal
  disorder*, J. Stat. Phys. **50** (1988), 1167--1177, doi:10.1007/bf01019159.
* M. Kieburg, H. Kohler, and T. Guhr, *Integration of Grassmann variables over invariant functions
  on flat superspaces*, J. Math. Phys. **50** (2009), 013528, doi:10.1063/1.3049630.
-/

public section

noncomputable section

open ProbabilityTheory Superalgebra PaperLib.Superalgebra
open scoped BigOperators ExteriorAlgebra

namespace PaperLib.ProbabilityTheory

private abbrev oDual (k : ℕ) (hk : k < 4) : Fin DysonIndex.orthogonal.dual :=
  ⟨k, by simp [DysonIndex.symplectic_val, hk]⟩

private abbrev uDual (k : ℕ) (hk : k < 2) : Fin DysonIndex.unitary.dual :=
  ⟨k, by simp [DysonIndex.unitary_val, hk]⟩

private abbrev sDual : Fin DysonIndex.symplectic.dual :=
  ⟨0, by simp [DysonIndex.orthogonal_val]⟩

private lemma sum_fin_eq_one {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hn : n = 1) (f : Fin n → M) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ := by
  subst hn; exact Fin.sum_univ_one f

private lemma sum_fin_eq_two {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hn : n = 2) (f : Fin n → M) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; exact Fin.sum_univ_two f

private lemma sum_fin_eq_four {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hn : n = 4) (f : Fin n → M) :
    ∑ i : Fin n, f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  subst hn; exact Fin.sum_univ_four f

private lemma complex_I_pow_three : Complex.I ^ 3 = -Complex.I := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]; ring

/-! ### Section 3: Algebraic Identities `D_β(Q) = 0`, `D_β(exp(-t Q)) = 0`, `D_β(Ψ_β) = -Q` -/

private lemma algebraMap_mem_zero (K : ℕ) (c : ℂ) :
    algebraMap ℂ (ComplexGrassmannAlgebra K) c ∈ grassmannGrading K 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (SetLike.one_mem_graded (grassmannGrading K))

private lemma diffAt_stepX (β : DysonIndex) (c d : ℕ) (m : Fin β.gamma1) (n : Fin c)
    (l : Fin β) (u : DysonStepBosonCoord β c d) :
    DifferentiableAt ℝ (fun y : DysonStepBosonCoord β c d ↦ (y.1 m n l : ℂ)) u := by
  have h : (fun y : DysonStepBosonCoord β c d ↦ (y.1 m n l : ℂ)) = stepCoordX β c d m n l :=
    funext fun y ↦ (stepCoordX_apply β c d m n l y).symm
  rw [h]
  exact (stepCoordX β c d m n l).differentiableAt

private lemma diffAt_stepY (β : DysonIndex) (c d : ℕ) (m : Fin β.gamma2) (n : Fin d)
    (l : Fin β.dual) (u : DysonStepBosonCoord β c d) :
    DifferentiableAt ℝ (fun y : DysonStepBosonCoord β c d ↦ (y.2 m n l : ℂ)) u := by
  have h : (fun y : DysonStepBosonCoord β c d ↦ (y.2 m n l : ℂ)) = stepCoordY β c d m n l :=
    funext fun y ↦ (stepCoordY_apply β c d m n l y).symm
  rw [h]
  exact (stepCoordY β c d m n l).differentiableAt

private lemma apply_sq_algebraMap {K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : OddLocalizationOp E K) {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) :
    D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) ((f y) ^ 2)) x =
      ((2 : ℂ) * f x) •
        D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (f y)) x := by
  have heq : (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) ((f y) ^ 2)) =
      fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (f y) *
        algebraMap ℂ (ComplexGrassmannAlgebra K) (f y) := by
    funext y; rw [sq, map_mul]
  rw [heq, oddLocalizationOp_apply_mul_even D (grassmannDiffAt_algebraMap hf)
    (grassmannDiffAt_algebraMap hf) (algebraMap_mem_zero K (f x))]
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, one_mul,
    ← add_smul, two_mul]

private lemma apply_grassmannPair {K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : OddLocalizationOp E K) (p : Fin K) (x : E) :
    D.apply (fun _ ↦ grassmannConjGen K p * grassmannGen K p) x =
      D.apply (fun _ ↦ grassmannConjGen K p) x * grassmannGen K p -
        grassmannConjGen K p * D.apply (fun _ ↦ grassmannGen K p) x :=
  oddLocalizationOp_apply_mul_odd D (grassmannDiffAt_const _ x) (grassmannDiffAt_const _ x)
    (grassmannConjGen_mem_one K p)

private lemma algebraMap_mul_eq_smul {K : ℕ} (c : ℂ) (w : ComplexGrassmannAlgebra K) :
    algebraMap ℂ (ComplexGrassmannAlgebra K) c * w = c • w := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private lemma mul_algebraMap_eq_smul {K : ℕ} (w : ComplexGrassmannAlgebra K) (c : ℂ) :
    w * algebraMap ℂ (ComplexGrassmannAlgebra K) c = c • w := by
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

/-- `D_β(Q) = 0` for every Dyson index `β ∈ {1, 2, 4}`. -/
theorem parisiSourlasOp_apply_QQuad (β : DysonIndex) (K₀ c d : ℕ)
    (u : DysonStepBosonCoord β c d) :
    (parisiSourlasOp β K₀ c d).apply (dysonStepQQuad β K₀ c d) u = 0 := by
  let D := parisiSourlasOp β K₀ c d
  let K := K₀ + dysonStepGrassmannRank β c d
  have hQ_decomp : dysonStepQQuad β K₀ c d =
      fun y ↦
        (∑ n : Fin c,
          (((β.gamma1 : ℂ)⁻¹ • ∑ m : Fin β.gamma1, ∑ l : Fin β,
              algebraMap ℂ (ComplexGrassmannAlgebra K) ((y.1 m n l : ℂ) ^ 2)) +
            ∑ m : Fin β.gamma2,
              grassmannConjGen K (rightZetaIdx β K₀ c d m n) *
                grassmannGen K (rightZetaIdx β K₀ c d m n))) +
        (∑ n : Fin d,
          (((β.gamma2 : ℂ)⁻¹ • ∑ m : Fin β.gamma2, ∑ l : Fin β.dual,
              algebraMap ℂ (ComplexGrassmannAlgebra K) ((y.2 m n l : ℂ) ^ 2)) -
            ∑ m : Fin β.gamma1,
              grassmannConjGen K (rightChiIdx β K₀ c d m n) *
                grassmannGen K (rightChiIdx β K₀ c d m n))) := by
    funext y
    simp only [dysonStepQQuad_def, dysonStepQBody_def, dysonStepQSoul_def, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
      Complex.ofReal_pow, map_add, map_mul, map_sum, algebraMap_mul_eq_smul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin β.gamma1)),
      Finset.sum_comm (s := Finset.univ (α := Fin β.gamma2)),
      Finset.sum_comm (s := Finset.univ (α := Fin β.gamma2)),
      Finset.sum_comm (s := Finset.univ (α := Fin β.gamma1))]
    abel
  have hdiffX : ∀ (m : Fin β.gamma1) (n : Fin c) (l : Fin β),
      GrassmannDiffAt (fun y : DysonStepBosonCoord β c d ↦
        algebraMap ℂ (ComplexGrassmannAlgebra K) ((y.1 m n l : ℂ) ^ 2)) u := fun m n l ↦
    grassmannDiffAt_algebraMap ((diffAt_stepX β c d m n l u).pow 2)
  have hdiffY : ∀ (m : Fin β.gamma2) (n : Fin d) (l : Fin β.dual),
      GrassmannDiffAt (fun y : DysonStepBosonCoord β c d ↦
        algebraMap ℂ (ComplexGrassmannAlgebra K) ((y.2 m n l : ℂ) ^ 2)) u := fun m n l ↦
    grassmannDiffAt_algebraMap ((diffAt_stepY β c d m n l u).pow 2)
  rw [hQ_decomp]
  rw [D.apply_add
    (grassmannDiffAt_sum _ fun n _ ↦ grassmannDiffAt_add
      (grassmannDiffAt_smul (differentiableAt_const _)
        (grassmannDiffAt_sum _ fun m _ ↦ grassmannDiffAt_sum _ fun l _ ↦ hdiffX m n l))
      (grassmannDiffAt_const _ u))
    (grassmannDiffAt_sum _ fun n _ ↦ grassmannDiffAt_sub
      (grassmannDiffAt_smul (differentiableAt_const _)
        (grassmannDiffAt_sum _ fun m _ ↦ grassmannDiffAt_sum _ fun l _ ↦ hdiffY m n l))
      (grassmannDiffAt_const _ u))]
  rw [D.apply_sum _ (fun n _ ↦ grassmannDiffAt_add
      (grassmannDiffAt_smul (differentiableAt_const _)
        (grassmannDiffAt_sum _ fun m _ ↦ grassmannDiffAt_sum _ fun l _ ↦ hdiffX m n l))
      (grassmannDiffAt_const _ u)),
    D.apply_sum _ (fun n _ ↦ grassmannDiffAt_sub
      (grassmannDiffAt_smul (differentiableAt_const _)
        (grassmannDiffAt_sum _ fun m _ ↦ grassmannDiffAt_sum _ fun l _ ↦ hdiffY m n l))
      (grassmannDiffAt_const _ u))]
  have hX_zero : ∀ n : Fin c,
      D.apply (fun y ↦
        ((β.gamma1 : ℂ)⁻¹ • ∑ m : Fin β.gamma1, ∑ l : Fin β,
            algebraMap ℂ (ComplexGrassmannAlgebra K) ((y.1 m n l : ℂ) ^ 2)) +
          ∑ m : Fin β.gamma2,
            grassmannConjGen K (rightZetaIdx β K₀ c d m n) *
              grassmannGen K (rightZetaIdx β K₀ c d m n)) u = 0 := by
    intro n
    rw [D.apply_add
      (grassmannDiffAt_smul (differentiableAt_const _)
        (grassmannDiffAt_sum _ fun m _ ↦ grassmannDiffAt_sum _ fun l _ ↦ hdiffX m n l))
      (grassmannDiffAt_const _ u),
      D.apply_smul_const _
        (grassmannDiffAt_sum _ fun m _ ↦ grassmannDiffAt_sum _ fun l _ ↦ hdiffX m n l),
      D.apply_sum _ (fun m _ ↦ grassmannDiffAt_sum _ fun l _ ↦ hdiffX m n l),
      D.apply_sum _ (fun _ _ ↦ grassmannDiffAt_const _ u)]
    have hsqX : ∀ (m : Fin β.gamma1) (l : Fin β),
        D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) ((y.1 m n l : ℂ) ^ 2)) u =
          ((2 : ℂ) * (u.1 m n l : ℂ)) •
            D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (y.1 m n l : ℂ)) u :=
      fun m l ↦ apply_sq_algebraMap D (diffAt_stepX β c d m n l u)
    dsimp only [K]
    simp_rw [D.apply_sum _ (fun l _ ↦ hdiffX _ n l), hsqX, apply_grassmannPair D]
    rcases β.eq_cases with rfl | rfl | rfl
    · rw [sum_fin_eq_two DysonIndex.gamma1_orthogonal, sum_fin_eq_one DysonIndex.orthogonal_val,
        sum_fin_eq_one DysonIndex.orthogonal_val, sum_fin_eq_one DysonIndex.gamma2_orthogonal]
      simp only [DysonIndex.gamma1_orthogonal, Nat.cast_ofNat]
      dsimp only [D]
      rw [psOp_orth_x, psOp_orth_x, psOp_orth_zeta, psOp_orth_zetaConj]
      simp only [↓reduceIte, one_ne_zero, one_smul, algebraMap_mul_eq_smul, mul_zero, sub_zero,
        smul_smul, ← add_smul]
      convert zero_smul ℂ _
      ring
    · rw [sum_fin_eq_one DysonIndex.gamma1_unitary, sum_fin_eq_two DysonIndex.unitary_val,
        sum_fin_eq_one DysonIndex.gamma2_unitary]
      simp only [DysonIndex.gamma1_unitary]
      dsimp only [D]
      rw [psOp_unitary_x0, psOp_unitary_x1, psOp_unitary_zeta, psOp_unitary_zetaConj]
      simp only [Nat.cast_one, inv_one, algebraMap_mul_eq_smul, mul_zero, sub_zero,
        smul_smul, ← add_smul]
      convert zero_smul ℂ _
      ring
    · rw [sum_fin_eq_one DysonIndex.gamma1_symplectic, sum_fin_eq_four DysonIndex.symplectic_val,
        sum_fin_eq_two DysonIndex.gamma2_symplectic]
      simp only [DysonIndex.gamma1_symplectic]
      dsimp only [D]
      rw [psOp_symp_x, psOp_symp_x, psOp_symp_x, psOp_symp_x,
        psOp_symp_zeta, psOp_symp_zeta, psOp_symp_zetaConj, psOp_symp_zetaConj]
      simp only [↓reduceIte, one_ne_zero, Nat.cast_one, inv_one, algebraMap_mul_eq_smul,
        mul_algebraMap_eq_smul, smul_add, smul_sub, smul_neg, smul_smul]
      module
  have hY_zero : ∀ n : Fin d,
      D.apply (fun y ↦
        ((β.gamma2 : ℂ)⁻¹ • ∑ m : Fin β.gamma2, ∑ l : Fin β.dual,
            algebraMap ℂ (ComplexGrassmannAlgebra K) ((y.2 m n l : ℂ) ^ 2)) -
          ∑ m : Fin β.gamma1,
            grassmannConjGen K (rightChiIdx β K₀ c d m n) *
              grassmannGen K (rightChiIdx β K₀ c d m n)) u = 0 := by
    intro n
    rw [D.apply_sub
      (grassmannDiffAt_smul (differentiableAt_const _)
        (grassmannDiffAt_sum _ fun m _ ↦ grassmannDiffAt_sum _ fun l _ ↦ hdiffY m n l))
      (grassmannDiffAt_const _ u),
      D.apply_smul_const _
        (grassmannDiffAt_sum _ fun m _ ↦ grassmannDiffAt_sum _ fun l _ ↦ hdiffY m n l),
      D.apply_sum _ (fun m _ ↦ grassmannDiffAt_sum _ fun l _ ↦ hdiffY m n l),
      D.apply_sum _ (fun _ _ ↦ grassmannDiffAt_const _ u)]
    have hsqY : ∀ (m : Fin β.gamma2) (l : Fin β.dual),
        D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) ((y.2 m n l : ℂ) ^ 2)) u =
          ((2 : ℂ) * (u.2 m n l : ℂ)) •
            D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (y.2 m n l : ℂ)) u :=
      fun m l ↦ apply_sq_algebraMap D (diffAt_stepY β c d m n l u)
    dsimp only [K]
    simp_rw [D.apply_sum _ (fun l _ ↦ hdiffY _ n l), hsqY, apply_grassmannPair D]
    rcases β.eq_cases with rfl | rfl | rfl
    · rw [sum_fin_eq_one DysonIndex.gamma2_orthogonal,
        sum_fin_eq_four (by simp [DysonIndex.symplectic_val]),
        sum_fin_eq_two DysonIndex.gamma1_orthogonal]
      simp only [DysonIndex.gamma2_orthogonal]
      dsimp only [D]
      rw [psOp_orth_y, psOp_orth_y, psOp_orth_y, psOp_orth_y,
        psOp_orth_chi, psOp_orth_chi, psOp_orth_chiConj, psOp_orth_chiConj]
      simp only [↓reduceIte, one_ne_zero, Nat.cast_one, inv_one, algebraMap_mul_eq_smul,
        mul_algebraMap_eq_smul, smul_add, smul_smul]
      module
    · rw [sum_fin_eq_one DysonIndex.gamma2_unitary,
        sum_fin_eq_two (by simp [DysonIndex.unitary_val]),
        sum_fin_eq_one DysonIndex.gamma1_unitary]
      simp only [DysonIndex.gamma2_unitary]
      dsimp only [D]
      rw [psOp_unitary_y0, psOp_unitary_y1, psOp_unitary_chi, psOp_unitary_chiConj]
      simp only [Nat.cast_one, inv_one, zero_mul, zero_sub, sub_neg_eq_add,
        mul_algebraMap_eq_smul, smul_smul, ← add_smul]
      convert zero_smul ℂ _
      ring
    · rw [sum_fin_eq_two DysonIndex.gamma2_symplectic,
        sum_fin_eq_one (by simp [DysonIndex.orthogonal_val]),
        sum_fin_eq_one (by simp [DysonIndex.orthogonal_val]),
        sum_fin_eq_one DysonIndex.gamma1_symplectic]
      simp only [DysonIndex.gamma2_symplectic, Nat.cast_ofNat]
      dsimp only [D]
      rw [psOp_symp_y, psOp_symp_y, psOp_symp_chi, psOp_symp_chiConj]
      simp only [↓reduceIte, one_ne_zero, one_smul, zero_mul, zero_sub,
        sub_neg_eq_add, mul_algebraMap_eq_smul, smul_smul, ← add_smul]
      convert zero_smul ℂ _
      ring
  rw [Finset.sum_eq_zero fun n _ ↦ hX_zero n, Finset.sum_eq_zero fun n _ ↦ hY_zero n, add_zero]

private lemma even_mul_comm_any {K : ℕ} {a : ComplexGrassmannAlgebra K}
    (ha : a ∈ grassmannGrading K 0) (b : ComplexGrassmannAlgebra K) :
    a * b = b * a :=
  (commute_of_mem_zero ha b).eq

private lemma apply_even_pow {K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : OddLocalizationOp E K) {a : ComplexGrassmannAlgebra K}
    (ha : a ∈ grassmannGrading K 0) (x : E) :
    ∀ k : ℕ, D.apply (fun _ ↦ a ^ (k + 1)) x =
      ((k + 1 : ℕ) : ℂ) • (a ^ k * D.apply (fun _ ↦ a) x) := by
  have hpow_even : ∀ k : ℕ, a ^ k ∈ grassmannGrading K 0 := by
    intro k; induction k with
    | zero => simpa using SetLike.one_mem_graded (grassmannGrading K)
    | succ k ih => rw [pow_succ]; simpa using SetLike.mul_mem_graded ih ha
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    have heq : (fun _ : E ↦ a ^ (k + 2)) = fun _ ↦ a * a ^ (k + 1) := by
      funext _; rw [pow_succ']
    rw [heq, oddLocalizationOp_apply_mul_even D (grassmannDiffAt_const _ x)
      (grassmannDiffAt_const _ x) ha, ih, mul_smul_comm, ← mul_assoc, ← pow_succ']
    rw [show D.apply (fun _ ↦ a) x * a ^ (k + 1) = a ^ (k + 1) * D.apply (fun _ ↦ a) x from
      (even_mul_comm_any (hpow_even (k + 1)) _).symm]
    conv_lhs => arg 1; rw [← one_smul ℂ (a ^ (k + 1) * D.apply (fun _ ↦ a) x)]
    rw [← add_smul]
    congr 1; push_cast; ring

private lemma apply_algebraMap_exp_neg_mul {K : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (D : OddLocalizationOp E K) {g : E → ℝ} {x : E}
    (hg : DifferentiableAt ℝ g x) (t : ℝ) :
    D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (Real.exp (-t * g y) : ℂ)) x =
      ((-t : ℂ) * (Real.exp (-t * g x) : ℂ)) •
        D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (g y : ℂ)) x := by
  have hcg : DifferentiableAt ℝ (fun y ↦ (g y : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hg
  have hexp_r : DifferentiableAt ℝ (fun y ↦ Real.exp (-t * g y)) x := (hg.const_mul (-t)).exp
  have hexp_c : DifferentiableAt ℝ (fun y ↦ (Real.exp (-t * g y) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hexp_r
  rw [D.apply_algebraMap hexp_c, D.apply_algebraMap hcg]
  have hfderiv : ∀ v : E,
      fderiv ℝ (fun y ↦ (Real.exp (-t * g y) : ℂ)) x v =
        ((-t : ℂ) * (Real.exp (-t * g x) : ℂ)) * fderiv ℝ (fun y ↦ (g y : ℂ)) x v := by
    intro v
    have h1 : HasFDerivAt (fun y ↦ -t * g y) ((-t) • fderiv ℝ g x) x :=
      (hg.hasFDerivAt).const_mul (-t)
    have h2 : HasFDerivAt (fun y ↦ Real.exp (-t * g y))
        (Real.exp (-t * g x) • ((-t) • fderiv ℝ g x)) x :=
      h1.exp
    have h3 : HasFDerivAt (fun y ↦ (Real.exp (-t * g y) : ℂ))
        (Complex.ofRealCLM.comp (Real.exp (-t * g x) • ((-t) • fderiv ℝ g x))) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x h2
    have h4 : HasFDerivAt (fun y ↦ (g y : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ g x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt
    rw [h3.fderiv, h4.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  have hlist : ∀ L : List (↥(⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ)) × E),
      (L.map fun p ↦ (fderiv ℝ (fun y ↦ (Real.exp (-t * g y) : ℂ)) x p.2) •
          (p.1 : ComplexGrassmannAlgebra K)).sum =
        ((-t : ℂ) * (Real.exp (-t * g x) : ℂ)) •
          (L.map fun p ↦ (fderiv ℝ (fun y ↦ (g y : ℂ)) x p.2) •
            (p.1 : ComplexGrassmannAlgebra K)).sum := by
    intro L; induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, smul_add, ih, hfderiv,
        smul_smul]
  exact hlist D.bTerm

/-- `D_β(exp(-t Q)) = 0` for every `β ∈ {1, 2, 4}` and every `t : ℝ`. -/
theorem parisiSourlasOp_apply_expNeg (β : DysonIndex) (K₀ c d : ℕ) (t : ℝ)
    (u : DysonStepBosonCoord β c d) :
    (parisiSourlasOp β K₀ c d).apply (dysonStepExpNeg β K₀ c d t) u = 0 := by
  let D := parisiSourlasOp β K₀ c d
  let K₁ := dysonStepGrassmannRank β c d
  let K := K₀ + K₁
  let Qs := dysonStepQSoul β K₀ c d
  let poly : ComplexGrassmannAlgebra K :=
    ∑ k ∈ Finset.range (K₁ + 1), (((-t : ℂ) ^ k) / (k.factorial : ℂ)) • Qs ^ k
  have hQs_even : Qs ∈ grassmannGrading K 0 := dysonStepQSoul_mem_zero β K₀ c d
  have hqb_diff : DifferentiableAt ℝ (dysonStepQBody β c d) u := by
    have heq : dysonStepQBody β c d = fun y ↦
        (β.gamma1 : ℝ)⁻¹ * (∑ m : Fin β.gamma1, ∑ n : Fin c, ∑ l : Fin β,
          (stepCoordXReal β c d m n l y) ^ 2) +
        (β.gamma2 : ℝ)⁻¹ * (∑ m : Fin β.gamma2, ∑ n : Fin d, ∑ l : Fin β.dual,
          (stepCoordYReal β c d m n l y) ^ 2) := by
      funext y; simp [dysonStepQBody_def]
    rw [heq]
    refine DifferentiableAt.fun_add ?_ ?_
    · refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun m _ ↦
        DifferentiableAt.fun_sum fun n _ ↦ DifferentiableAt.fun_sum fun l _ ↦ ?_) _
      exact (stepCoordXReal β c d m n l).differentiableAt.pow 2
    · refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun m _ ↦
        DifferentiableAt.fun_sum fun n _ ↦ DifferentiableAt.fun_sum fun l _ ↦ ?_) _
      exact (stepCoordYReal β c d m n l).differentiableAt.pow 2
  have hqb_c : DifferentiableAt ℝ (fun y ↦ (dysonStepQBody β c d y : ℂ)) u :=
    Complex.ofRealCLM.differentiableAt.comp u hqb_diff
  have hexp_c :
      DifferentiableAt ℝ (fun y ↦ (Real.exp (-t * dysonStepQBody β c d y) : ℂ)) u :=
    Complex.ofRealCLM.differentiableAt.comp u ((hqb_diff.const_mul (-t)).exp)
  have hDQ_sum :
      D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
          (dysonStepQBody β c d y : ℂ)) u +
        D.apply (fun _ ↦ Qs) u = 0 := by
    have h := parisiSourlasOp_apply_QQuad β K₀ c d u
    have hqeq : dysonStepQQuad β K₀ c d = fun y ↦
        algebraMap ℂ (ComplexGrassmannAlgebra K) (dysonStepQBody β c d y : ℂ) + Qs := by
      funext y; rfl
    rw [hqeq, D.apply_add (grassmannDiffAt_algebraMap hqb_c) (grassmannDiffAt_const _ u)] at h
    exact h
  have hkill_top : Qs ^ K₁ * D.apply (fun _ ↦ Qs) u = 0 := by
    have h0 : D.apply (fun _ ↦ Qs ^ (K₁ + 1)) u = 0 := by
      have hp0 : Qs ^ (K₁ + 1) = 0 :=
        dysonStepQSoul_pow_eq_zero_of_gt β K₀ c d (Nat.lt_succ_self K₁)
      rw [hp0]
      simpa using D.apply_algebraMap (differentiableAt_const (0 : ℂ)) (x := u)
    rw [apply_even_pow D hQs_even u K₁] at h0
    have hne : ((K₁ + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero K₁
    exact (smul_eq_zero.mp h0).resolve_left hne
  have hD_poly : D.apply (fun _ ↦ poly) u = (-t : ℂ) • (poly * D.apply (fun _ ↦ Qs) u) := by
    dsimp only [poly]
    rw [D.apply_sum _ (fun _ _ ↦ grassmannDiffAt_const _ u)]
    simp_rw [D.apply_smul_const _ (grassmannDiffAt_const _ u)]
    rw [Finset.sum_range_succ']
    have h0 : D.apply (fun _ ↦ Qs ^ 0) u = 0 := by
      rw [pow_zero]
      simpa using D.apply_algebraMap (differentiableAt_const (1 : ℂ)) (x := u)
    rw [h0, smul_zero, add_zero]
    rw [Finset.sum_mul, Finset.smul_sum, Finset.sum_range_succ]
    rw [smul_mul_assoc, hkill_top, smul_zero, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [apply_even_pow D hQs_even u m, smul_smul, smul_mul_assoc, smul_smul]
    congr 1
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hfac : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [pow_succ', hfac]
    field_simp [hm1]
  have hdecomp : dysonStepExpNeg β K₀ c d t =
      fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
          (Real.exp (-t * dysonStepQBody β c d y) : ℂ) * poly := by
    funext y; rw [dysonStepExpNeg_def, algebraMap_mul_eq_smul]
  rw [hdecomp, oddLocalizationOp_apply_mul_even D (grassmannDiffAt_algebraMap hexp_c)
    (grassmannDiffAt_const _ u) (algebraMap_mem_zero K _)]
  rw [apply_algebraMap_exp_neg_mul D hqb_diff t, hD_poly, algebraMap_mul_eq_smul]
  have hpoly_even : poly ∈ grassmannGrading K 0 := by
    have hpow_even : ∀ k : ℕ, Qs ^ k ∈ grassmannGrading K 0 := by
      intro k; induction k with
      | zero => simpa using SetLike.one_mem_graded (grassmannGrading K)
      | succ k ih => rw [pow_succ]; simpa using SetLike.mul_mem_graded ih hQs_even
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hpow_even k)
  rw [smul_mul_assoc, smul_smul,
    show D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
        (dysonStepQBody β c d y : ℂ)) u * poly =
      poly * D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
        (dysonStepQBody β c d y : ℂ)) u
      from (even_mul_comm_any hpoly_even _).symm,
    mul_comm (Real.exp (-t * dysonStepQBody β c d u) : ℂ) (-t : ℂ), ← smul_add, ← mul_add,
    hDQ_sum, mul_zero, smul_zero]

private lemma apply_clm_smul_const {β : DysonIndex} {K₀ c d : ℕ}
    (L : DysonStepBosonCoord β c d →L[ℝ] ℂ)
    (w : ComplexGrassmannAlgebra (K₀ + dysonStepGrassmannRank β c d))
    (u : DysonStepBosonCoord β c d) :
    (parisiSourlasOp β K₀ c d).apply (fun y ↦ (L y) • w) u =
      (parisiSourlasOp β K₀ c d).apply (fun y ↦ algebraMap ℂ _ (L y)) u * w +
        (L u) • (parisiSourlasOp β K₀ c d).apply (fun _ ↦ w) u := by
  have heq : (fun y ↦ (L y) • w) = fun y ↦ algebraMap ℂ _ (L y) * w := by
    funext y; rw [algebraMap_mul_eq_smul]
  rw [heq, oddLocalizationOp_apply_mul_even _ (grassmannDiffAt_algebraMap L.differentiableAt)
    (grassmannDiffAt_const _ u) (algebraMap_mem_zero _ _), algebraMap_mul_eq_smul]

/-- Fundamental Parisi--Sourlas homotopy identity: `D_β(Ψ_β) = -Q`
for every `β ∈ {1, 2, 4}`. -/
theorem parisiSourlasOp_apply_psi (β : DysonIndex) (K₀ c d : ℕ)
    (u : DysonStepBosonCoord β c d) :
    (parisiSourlasOp β K₀ c d).apply (parisiSourlasPsi β K₀ c d) u =
      -dysonStepQQuad β K₀ c d u := by
  let D := parisiSourlasOp β K₀ c d
  let K := K₀ + dysonStepGrassmannRank β c d
  have hlist_apply : ∀ L : List ((DysonStepBosonCoord β c d →L[ℝ] ℂ) ×
      ComplexGrassmannAlgebra K),
      D.apply (fun y ↦ (L.map fun p ↦ (p.1 y) • p.2).sum) u =
        (L.map fun p ↦ D.apply (fun y ↦ (p.1 y) • p.2) u).sum := by
    intro L; induction L with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      simpa using D.apply_algebraMap (differentiableAt_const (0 : ℂ)) (x := u)
    | cons p L ih =>
      simp only [List.map_cons, List.sum_cons]
      have hLdiff : GrassmannDiffAt (fun y ↦ (L.map fun q ↦ (q.1 y) • q.2).sum) u := by
        clear ih p; induction L with
        | nil => simp
        | cons q L' ih' =>
          simp only [List.map_cons, List.sum_cons]
          exact grassmannDiffAt_add
            (grassmannDiffAt_smul q.1.differentiableAt (grassmannDiffAt_const _ u)) ih'
      rw [D.apply_add (grassmannDiffAt_smul p.1.differentiableAt (grassmannDiffAt_const _ u))
        hLdiff, ih]
  rw [show parisiSourlasPsi β K₀ c d =
      fun y ↦ ((parisiSourlasPsiTerms β K₀ c d).map fun p ↦ (p.1 y) • p.2).sum from rfl,
    hlist_apply]
  rcases β.eq_cases with rfl | rfl | rfl
  · simp only [parisiSourlasPsiTerms_orthogonal, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, ← Fin.sum_univ_def]
    have hZ : ∀ n : Fin c,
        D.apply (fun y ↦
          (((1 / 2 : ℂ) • (stepCoordX .orthogonal c d ⟨0, by decide⟩ n ⟨0, by decide⟩ -
            Complex.I •
              stepCoordX .orthogonal c d ⟨1, by decide⟩ n ⟨0, by decide⟩)) y) •
            grassmannConjGen K (rightZetaIdx .orthogonal K₀ c d ⟨0, by decide⟩ n)) u =
        algebraMap ℂ (ComplexGrassmannAlgebra K)
          (-((2 : ℂ)⁻¹ * (((u.1 ⟨0, by decide⟩ n ⟨0, by decide⟩ : ℂ) ^ 2 +
            (u.1 ⟨1, by decide⟩ n ⟨0, by decide⟩ : ℂ) ^ 2)))) -
          grassmannConjGen K (rightZetaIdx .orthogonal K₀ c d ⟨0, by decide⟩ n) *
            grassmannGen K (rightZetaIdx .orthogonal K₀ c d ⟨0, by decide⟩ n) := by
      intro n
      rw [apply_clm_smul_const]
      have hL : D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
          (((1 / 2 : ℂ) • (stepCoordX .orthogonal c d ⟨0, by decide⟩ n ⟨0, by decide⟩ -
            Complex.I •
              stepCoordX .orthogonal c d ⟨1, by decide⟩ n ⟨0, by decide⟩)) y)) u =
          grassmannGen K (rightZetaIdx .orthogonal K₀ c d ⟨0, by decide⟩ n) := by
        have heq : (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
            (((1 / 2 : ℂ) •
              (stepCoordX .orthogonal c d ⟨0, by decide⟩ n ⟨0, by decide⟩ -
                Complex.I •
                  stepCoordX .orthogonal c d ⟨1, by decide⟩ n ⟨0, by decide⟩)) y)) =
            fun y ↦ (1 / 2 : ℂ) •
              (algebraMap ℂ _ (y.1 ⟨0, by decide⟩ n ⟨0, by decide⟩ : ℂ) -
                Complex.I •
                  algebraMap ℂ _ (y.1 ⟨1, by decide⟩ n ⟨0, by decide⟩ : ℂ)) := by
          funext y
          simp only [smul_apply, sub_apply,
            stepCoordX_apply, smul_eq_mul, map_mul, map_sub, algebraMap_mul_eq_smul]
        rw [heq,
          D.apply_smul_const _ (grassmannDiffAt_sub
            (grassmannDiffAt_algebraMap (diffAt_stepX .orthogonal c d _ n _ u))
            (grassmannDiffAt_smul (differentiableAt_const _)
              (grassmannDiffAt_algebraMap (diffAt_stepX .orthogonal c d _ n _ u)))),
          D.apply_sub
            (grassmannDiffAt_algebraMap (diffAt_stepX .orthogonal c d _ n _ u))
            (grassmannDiffAt_smul (differentiableAt_const _)
              (grassmannDiffAt_algebraMap (diffAt_stepX .orthogonal c d _ n _ u))),
          D.apply_smul_const _
            (grassmannDiffAt_algebraMap (diffAt_stepX .orthogonal c d _ n _ u))]
        dsimp only [D]
        rw [psOp_orth_x, psOp_orth_x]
        simp only [↓reduceIte, one_ne_zero, one_smul, smul_smul, smul_sub, ← sub_smul]
        rw [Complex.I_mul_I]; norm_num; rfl
      rw [hL, psOp_orth_zetaConj,
        odd_mul_odd_comm (grassmannGen_mem_one K _) (grassmannConjGen_mem_one K _)]
      dsimp only [K]
      rw [smul_apply, sub_apply, smul_apply, stepCoordX_apply, stepCoordX_apply, smul_eq_mul,
        smul_eq_mul, ← algebraMap_mul_eq_smul, ← map_mul,
        add_comm (G := ComplexGrassmannAlgebra _), ← sub_eq_add_neg]
      congr 1; congr 1; ring_nf; rw [Complex.I_sq]; ring
    have hUV : ∀ n : Fin d,
        D.apply (fun y ↦
          (((-(1 / 2 : ℂ)) •
            (stepCoordY .orthogonal c d ⟨0, by decide⟩ n (oDual 0 (by decide)) -
              Complex.I •
                stepCoordY .orthogonal c d ⟨0, by decide⟩ n (oDual 1 (by decide)))) y) •
            (grassmannGen K (rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ n) -
              Complex.I •
                grassmannGen K (rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ n))) u +
        D.apply (fun y ↦
          (((-(1 / 2 : ℂ)) •
            (stepCoordY .orthogonal c d ⟨0, by decide⟩ n (oDual 2 (by decide)) +
              Complex.I •
                stepCoordY .orthogonal c d ⟨0, by decide⟩ n (oDual 3 (by decide)))) y) •
            (-grassmannConjGen K (rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ n) +
              Complex.I •
                grassmannConjGen K
                  (rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ n))) u =
        algebraMap ℂ (ComplexGrassmannAlgebra K)
          (-(((u.2 ⟨0, by decide⟩ n (oDual 0 (by decide)) : ℂ) ^ 2 +
            (u.2 ⟨0, by decide⟩ n (oDual 1 (by decide)) : ℂ) ^ 2 +
            (u.2 ⟨0, by decide⟩ n (oDual 2 (by decide)) : ℂ) ^ 2 +
            (u.2 ⟨0, by decide⟩ n (oDual 3 (by decide)) : ℂ) ^ 2))) +
          (grassmannConjGen K (rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ n) *
              grassmannGen K (rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ n) +
            grassmannConjGen K (rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ n) *
              grassmannGen K (rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ n)) := by
      intro n
      rw [apply_clm_smul_const, apply_clm_smul_const]
      set c0 := grassmannGen K (rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ n)
      set c1 := grassmannGen K (rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ n)
      set cs0 := grassmannConjGen K (rightChiIdx .orthogonal K₀ c d ⟨0, by decide⟩ n)
      set cs1 := grassmannConjGen K (rightChiIdx .orthogonal K₀ c d ⟨1, by decide⟩ n)
      have hDU : D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
          (((-(1 / 2 : ℂ)) •
            (stepCoordY .orthogonal c d ⟨0, by decide⟩ n (oDual 0 (by decide)) -
              Complex.I •
                stepCoordY .orthogonal c d ⟨0, by decide⟩ n (oDual 1 (by decide)))) y)) u =
          (1 / 2 : ℂ) • (cs0 + Complex.I • cs1) := by
        have heq : (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
            (((-(1 / 2 : ℂ)) •
              (stepCoordY .orthogonal c d ⟨0, by decide⟩ n (oDual 0 (by decide)) -
                Complex.I •
                  stepCoordY .orthogonal c d ⟨0, by decide⟩ n (oDual 1 (by decide)))) y)) =
            fun y ↦ (-(1 / 2 : ℂ)) •
              (algebraMap ℂ _ (y.2 ⟨0, by decide⟩ n (oDual 0 (by decide)) : ℂ) -
                Complex.I •
                  algebraMap ℂ _ (y.2 ⟨0, by decide⟩ n (oDual 1 (by decide)) : ℂ)) := by
          funext y
          simp only [smul_apply, sub_apply,
            stepCoordY_apply, smul_eq_mul, map_mul, map_sub, algebraMap_mul_eq_smul]
        rw [heq,
          D.apply_smul_const _ (grassmannDiffAt_sub
            (grassmannDiffAt_algebraMap (diffAt_stepY .orthogonal c d _ n _ u))
            (grassmannDiffAt_smul (differentiableAt_const _)
              (grassmannDiffAt_algebraMap (diffAt_stepY .orthogonal c d _ n _ u)))),
          D.apply_sub
            (grassmannDiffAt_algebraMap (diffAt_stepY .orthogonal c d _ n _ u))
            (grassmannDiffAt_smul (differentiableAt_const _)
              (grassmannDiffAt_algebraMap (diffAt_stepY .orthogonal c d _ n _ u))),
          D.apply_smul_const _
            (grassmannDiffAt_algebraMap (diffAt_stepY .orthogonal c d _ n _ u))]
        dsimp only [D]
        rw [psOp_orth_y, psOp_orth_y]
        simp only [smul_smul, ← sub_smul]
        congr 1; ring_nf; simp only [Complex.I_sq]; ring
      have hDV : D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
          (((-(1 / 2 : ℂ)) •
            (stepCoordY .orthogonal c d ⟨0, by decide⟩ n (oDual 2 (by decide)) +
              Complex.I •
                stepCoordY .orthogonal c d ⟨0, by decide⟩ n (oDual 3 (by decide)))) y)) u =
          (1 / 2 : ℂ) • (c0 + Complex.I • c1) := by
        have heq : (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
            (((-(1 / 2 : ℂ)) •
              (stepCoordY .orthogonal c d ⟨0, by decide⟩ n (oDual 2 (by decide)) +
                Complex.I •
                  stepCoordY .orthogonal c d ⟨0, by decide⟩ n (oDual 3 (by decide)))) y)) =
            fun y ↦ (-(1 / 2 : ℂ)) •
              (algebraMap ℂ _ (y.2 ⟨0, by decide⟩ n (oDual 2 (by decide)) : ℂ) +
                Complex.I •
                  algebraMap ℂ _ (y.2 ⟨0, by decide⟩ n (oDual 3 (by decide)) : ℂ)) := by
          funext y
          simp only [smul_apply, add_apply,
            stepCoordY_apply, smul_eq_mul, map_mul, map_add, algebraMap_mul_eq_smul]
        rw [heq,
          D.apply_smul_const _ (grassmannDiffAt_add
            (grassmannDiffAt_algebraMap (diffAt_stepY .orthogonal c d _ n _ u))
            (grassmannDiffAt_smul (differentiableAt_const _)
              (grassmannDiffAt_algebraMap (diffAt_stepY .orthogonal c d _ n _ u)))),
          D.apply_add
            (grassmannDiffAt_algebraMap (diffAt_stepY .orthogonal c d _ n _ u))
            (grassmannDiffAt_smul (differentiableAt_const _)
              (grassmannDiffAt_algebraMap (diffAt_stepY .orthogonal c d _ n _ u))),
          D.apply_smul_const _
            (grassmannDiffAt_algebraMap (diffAt_stepY .orthogonal c d _ n _ u))]
        dsimp only [D]
        rw [psOp_orth_y, psOp_orth_y]
        simp only [smul_smul, ← add_smul]
        congr 1; ring_nf; simp only [Complex.I_sq]; ring
      have hDc : D.apply (fun _ ↦ c0 - Complex.I • c1) u =
          algebraMap ℂ (ComplexGrassmannAlgebra K)
            ((2 : ℂ) * ((u.2 ⟨0, by decide⟩ n (oDual 0 (by decide)) : ℂ) +
              Complex.I * (u.2 ⟨0, by decide⟩ n (oDual 1 (by decide)) : ℂ))) := by
        rw [D.apply_sub (grassmannDiffAt_const _ u) (grassmannDiffAt_const _ u),
          D.apply_smul_const _ (grassmannDiffAt_const _ u)]
        dsimp only [D, c0, c1]
        rw [psOp_orth_chi, psOp_orth_chi]
        simp only [↓reduceIte, one_ne_zero, ← algebraMap_mul_eq_smul,
          ← map_mul, ← map_sub]
        congr 1; ring_nf; simp only [Complex.I_sq, complex_I_pow_three]; ring
      have hDcs : D.apply (fun _ ↦ -cs0 + Complex.I • cs1) u =
          algebraMap ℂ (ComplexGrassmannAlgebra K)
            ((2 : ℂ) * ((u.2 ⟨0, by decide⟩ n (oDual 2 (by decide)) : ℂ) -
              Complex.I * (u.2 ⟨0, by decide⟩ n (oDual 3 (by decide)) : ℂ))) := by
        rw [D.apply_add (grassmannDiffAt_const _ u) (grassmannDiffAt_const _ u),
          D.apply_neg (grassmannDiffAt_const _ u),
          D.apply_smul_const _ (grassmannDiffAt_const _ u)]
        dsimp only [D, cs0, cs1]
        rw [psOp_orth_chiConj, psOp_orth_chiConj]
        simp only [↓reduceIte, one_ne_zero, ← algebraMap_mul_eq_smul,
          ← map_neg, ← map_mul, ← map_add]
        congr 1; ring_nf; simp only [Complex.I_sq, complex_I_pow_three]; ring
      rw [hDU, hDV, hDc, hDcs]
      have hanti00 : c0 * cs0 = -(cs0 * c0) :=
        odd_mul_odd_comm (grassmannGen_mem_one K _) (grassmannConjGen_mem_one K _)
      have hanti01 : c0 * cs1 = -(cs1 * c0) :=
        odd_mul_odd_comm (grassmannGen_mem_one K _) (grassmannConjGen_mem_one K _)
      have hanti10 : c1 * cs0 = -(cs0 * c1) :=
        odd_mul_odd_comm (grassmannGen_mem_one K _) (grassmannConjGen_mem_one K _)
      have hanti11 : c1 * cs1 = -(cs1 * c1) :=
        odd_mul_odd_comm (grassmannGen_mem_one K _) (grassmannConjGen_mem_one K _)
      have hgrass : (1 / 2 : ℂ) • (cs0 + Complex.I • cs1) * (c0 - Complex.I • c1) +
          (1 / 2 : ℂ) • (c0 + Complex.I • c1) * (-cs0 + Complex.I • cs1) =
          cs0 * c0 + cs1 * c1 := by
        have hI : Complex.I * ((1 / 2 : ℂ) * Complex.I) = -(1 / 2 : ℂ) := by
          rw [mul_left_comm, Complex.I_mul_I]; ring
        simp only [smul_mul_assoc, mul_sub, add_mul, mul_add, mul_neg, mul_smul_comm, smul_add,
          smul_neg, smul_smul, hanti00, hanti01, hanti10, hanti11, hI]
        module
      have hscal :
          (((-(1 / 2 : ℂ)) •
            (stepCoordY .orthogonal c d ⟨0, by decide⟩ n (oDual 0 (by decide)) -
              Complex.I •
                stepCoordY .orthogonal c d ⟨0, by decide⟩ n (oDual 1 (by decide)))) u) •
            algebraMap ℂ (ComplexGrassmannAlgebra K)
              (2 * ((u.2 ⟨0, by decide⟩ n (oDual 0 (by decide)) : ℂ) +
                Complex.I * (u.2 ⟨0, by decide⟩ n (oDual 1 (by decide)) : ℂ))) +
          (((-(1 / 2 : ℂ)) •
            (stepCoordY .orthogonal c d ⟨0, by decide⟩ n (oDual 2 (by decide)) +
              Complex.I •
                stepCoordY .orthogonal c d ⟨0, by decide⟩ n (oDual 3 (by decide)))) u) •
            algebraMap ℂ (ComplexGrassmannAlgebra K)
              (2 * ((u.2 ⟨0, by decide⟩ n (oDual 2 (by decide)) : ℂ) -
                Complex.I * (u.2 ⟨0, by decide⟩ n (oDual 3 (by decide)) : ℂ))) =
          algebraMap ℂ (ComplexGrassmannAlgebra K)
            (-(((u.2 ⟨0, by decide⟩ n (oDual 0 (by decide)) : ℂ) ^ 2 +
              (u.2 ⟨0, by decide⟩ n (oDual 1 (by decide)) : ℂ) ^ 2 +
              (u.2 ⟨0, by decide⟩ n (oDual 2 (by decide)) : ℂ) ^ 2 +
              (u.2 ⟨0, by decide⟩ n (oDual 3 (by decide)) : ℂ) ^ 2))) := by
        simp only [smul_apply, sub_apply, add_apply, stepCoordY_apply, smul_eq_mul,
          ← algebraMap_mul_eq_smul, ← map_mul, ← map_add]
        congr 1; ring_nf; simp only [Complex.I_sq]; ring
      have hrearr : ∀ a b c1 d1 : ComplexGrassmannAlgebra K,
          (a + b) + (c1 + d1) = (b + d1) + (a + c1) := fun _ _ _ _ ↦ by abel
      rw [hrearr, hscal, hgrass]
    rw [add_assoc, ← Finset.sum_add_distrib]
    dsimp only [K] at hZ hUV ⊢; simp_rw [hZ, hUV]
    conv_rhs =>
      simp only [dysonStepQQuad_def, dysonStepQBody_def, dysonStepQSoul_def]
      rw [sum_fin_eq_two DysonIndex.gamma1_orthogonal, sum_fin_eq_one DysonIndex.gamma2_orthogonal,
        sum_fin_eq_one DysonIndex.gamma2_orthogonal, sum_fin_eq_two DysonIndex.gamma1_orthogonal]
      simp only [sum_fin_eq_one DysonIndex.orthogonal_val,
        sum_fin_eq_four (n := (DysonIndex.orthogonal.dual : ℕ))
          (by simp [DysonIndex.symplectic_val]),
        DysonIndex.gamma1_orthogonal, DysonIndex.gamma2_orthogonal, Nat.cast_ofNat,
        Nat.cast_one, inv_one, one_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_pow, map_add, map_neg, map_sum,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, neg_add, neg_sub,
        Finset.mul_sum, mul_add]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      map_add, map_neg, neg_add, mul_add]
    abel
  · simp only [parisiSourlasPsiTerms_unitary, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, ← Fin.sum_univ_def]
    have hZ : ∀ n : Fin c,
        D.apply (fun y ↦
          ((stepCoordX .unitary c d ⟨0, by decide⟩ n ⟨0, by decide⟩ +
            Complex.I • stepCoordX .unitary c d ⟨0, by decide⟩ n ⟨1, by decide⟩) y) •
            grassmannConjGen K (rightZetaIdx .unitary K₀ c d ⟨0, by decide⟩ n)) u =
        algebraMap ℂ (ComplexGrassmannAlgebra K)
          (-((u.1 ⟨0, by decide⟩ n ⟨0, by decide⟩ : ℂ) ^ 2 +
            (u.1 ⟨0, by decide⟩ n ⟨1, by decide⟩ : ℂ) ^ 2)) -
          grassmannConjGen K (rightZetaIdx .unitary K₀ c d ⟨0, by decide⟩ n) *
            grassmannGen K (rightZetaIdx .unitary K₀ c d ⟨0, by decide⟩ n) := by
      intro n
      rw [apply_clm_smul_const]
      have hL : D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
          ((stepCoordX .unitary c d ⟨0, by decide⟩ n ⟨0, by decide⟩ +
            Complex.I • stepCoordX .unitary c d ⟨0, by decide⟩ n ⟨1, by decide⟩) y)) u =
          grassmannGen K (rightZetaIdx .unitary K₀ c d ⟨0, by decide⟩ n) := by
        have heq : (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
            ((stepCoordX .unitary c d ⟨0, by decide⟩ n ⟨0, by decide⟩ +
              Complex.I • stepCoordX .unitary c d ⟨0, by decide⟩ n ⟨1, by decide⟩) y)) =
            fun y ↦ algebraMap ℂ _ (y.1 ⟨0, by decide⟩ n ⟨0, by decide⟩ : ℂ) +
              Complex.I •
                algebraMap ℂ _ (y.1 ⟨0, by decide⟩ n ⟨1, by decide⟩ : ℂ) := by
          funext y
          simp only [add_apply, smul_apply,
            stepCoordX_apply, smul_eq_mul, map_add, map_mul, algebraMap_mul_eq_smul]
        rw [heq, D.apply_add
          (grassmannDiffAt_algebraMap (diffAt_stepX .unitary c d _ n _ u))
          (grassmannDiffAt_smul (differentiableAt_const _)
            (grassmannDiffAt_algebraMap (diffAt_stepX .unitary c d _ n _ u))),
          D.apply_smul_const _ (grassmannDiffAt_algebraMap (diffAt_stepX .unitary c d _ n _ u))]
        dsimp only [D]
        rw [psOp_unitary_x0, psOp_unitary_x1, smul_smul, ← add_smul]
        have hc : (1 / 2 : ℂ) + Complex.I * -(Complex.I / 2) = 1 := by
          ring_nf; rw [Complex.I_sq]; ring
        rw [hc, one_smul]
      rw [hL, psOp_unitary_zetaConj,
        odd_mul_odd_comm (grassmannGen_mem_one K _) (grassmannConjGen_mem_one K _)]
      dsimp only [K]
      rw [add_apply, smul_apply, stepCoordX_apply, stepCoordX_apply, smul_eq_mul,
        ← algebraMap_mul_eq_smul, ← map_mul,
        add_comm (G := ComplexGrassmannAlgebra _), ← sub_eq_add_neg]
      congr 1; congr 1; ring_nf; rw [Complex.I_sq]; ring
    have hW : ∀ n : Fin d,
        D.apply (fun y ↦
          ((-(stepCoordY .unitary c d ⟨0, by decide⟩ n (uDual 0 (by decide)) -
            Complex.I •
              stepCoordY .unitary c d ⟨0, by decide⟩ n (uDual 1 (by decide)))) y) •
            grassmannGen K (rightChiIdx .unitary K₀ c d ⟨0, by decide⟩ n)) u =
        algebraMap ℂ (ComplexGrassmannAlgebra K)
          (-((u.2 ⟨0, by decide⟩ n (uDual 0 (by decide)) : ℂ) ^ 2 +
            (u.2 ⟨0, by decide⟩ n (uDual 1 (by decide)) : ℂ) ^ 2)) +
          grassmannConjGen K (rightChiIdx .unitary K₀ c d ⟨0, by decide⟩ n) *
            grassmannGen K (rightChiIdx .unitary K₀ c d ⟨0, by decide⟩ n) := by
      intro n
      rw [apply_clm_smul_const]
      have hL : D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
          ((-(stepCoordY .unitary c d ⟨0, by decide⟩ n (uDual 0 (by decide)) -
            Complex.I •
              stepCoordY .unitary c d ⟨0, by decide⟩ n (uDual 1 (by decide)))) y)) u =
          grassmannConjGen K (rightChiIdx .unitary K₀ c d ⟨0, by decide⟩ n) := by
        have heq : (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
            ((-(stepCoordY .unitary c d ⟨0, by decide⟩ n (uDual 0 (by decide)) -
              Complex.I •
                stepCoordY .unitary c d ⟨0, by decide⟩ n (uDual 1 (by decide)))) y)) =
            fun y ↦ -(algebraMap ℂ _ (y.2 ⟨0, by decide⟩ n (uDual 0 (by decide)) : ℂ) -
              Complex.I •
                algebraMap ℂ _ (y.2 ⟨0, by decide⟩ n (uDual 1 (by decide)) : ℂ)) := by
          funext y
          simp only [neg_apply, sub_apply, smul_apply, stepCoordY_apply, smul_eq_mul, map_neg,
            map_sub, map_mul, algebraMap_mul_eq_smul]
        rw [heq,
          D.apply_neg (grassmannDiffAt_sub
            (grassmannDiffAt_algebraMap (diffAt_stepY .unitary c d _ n _ u))
            (grassmannDiffAt_smul (differentiableAt_const _)
              (grassmannDiffAt_algebraMap (diffAt_stepY .unitary c d _ n _ u)))),
          D.apply_sub (grassmannDiffAt_algebraMap (diffAt_stepY .unitary c d _ n _ u))
            (grassmannDiffAt_smul (differentiableAt_const _)
              (grassmannDiffAt_algebraMap (diffAt_stepY .unitary c d _ n _ u))),
          D.apply_smul_const _ (grassmannDiffAt_algebraMap (diffAt_stepY .unitary c d _ n _ u))]
        dsimp only [D]
        rw [psOp_unitary_y0, psOp_unitary_y1, smul_smul, ← sub_smul, ← neg_smul]
        have hc : -(-(1 / 2 : ℂ) - Complex.I * -(Complex.I / 2)) = 1 := by
          ring_nf; rw [Complex.I_sq]; ring
        rw [hc, one_smul]
      rw [hL, psOp_unitary_chi]
      dsimp only [K]
      rw [neg_apply, sub_apply, smul_apply, stepCoordY_apply, stepCoordY_apply, smul_eq_mul,
        ← algebraMap_mul_eq_smul, ← map_mul, add_comm (G := ComplexGrassmannAlgebra _)]
      congr 1; congr 1; ring_nf; rw [Complex.I_sq]; ring
    dsimp only [K] at hZ hW ⊢; simp_rw [hZ, hW]
    conv_rhs =>
      simp only [dysonStepQQuad_def, dysonStepQBody_def, dysonStepQSoul_def]
      rw [sum_fin_eq_one DysonIndex.gamma1_unitary, sum_fin_eq_one DysonIndex.gamma2_unitary,
        sum_fin_eq_one DysonIndex.gamma2_unitary, sum_fin_eq_one DysonIndex.gamma1_unitary]
      simp only [sum_fin_eq_two DysonIndex.unitary_val,
        sum_fin_eq_two (n := (DysonIndex.unitary.dual : ℕ)) (by simp [DysonIndex.unitary_val]),
        DysonIndex.gamma1_unitary, DysonIndex.gamma2_unitary, Nat.cast_one, inv_one,
        one_mul, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_pow, map_add, map_neg,
        map_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, neg_add,
        neg_sub]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      map_add, map_neg, neg_add]
    abel
  · simp only [parisiSourlasPsiTerms_symplectic, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, ← Fin.sum_univ_def]
    have hUV : ∀ n : Fin c,
        D.apply (fun y ↦
          (((-(1 / 2 : ℂ)) •
            (stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨0, by decide⟩ +
              Complex.I •
                stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨1, by decide⟩)) y) •
            (grassmannConjGen K (rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ n) +
              Complex.I •
                grassmannConjGen K (rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ n))) u +
        D.apply (fun y ↦
          (((-(1 / 2 : ℂ)) •
            (stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨2, by decide⟩ -
              Complex.I •
                stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨3, by decide⟩)) y) •
            (grassmannGen K (rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ n) +
              Complex.I •
                grassmannGen K (rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ n))) u =
        algebraMap ℂ (ComplexGrassmannAlgebra K)
          (-(((u.1 ⟨0, by decide⟩ n ⟨0, by decide⟩ : ℂ) ^ 2 +
            (u.1 ⟨0, by decide⟩ n ⟨1, by decide⟩ : ℂ) ^ 2 +
            (u.1 ⟨0, by decide⟩ n ⟨2, by decide⟩ : ℂ) ^ 2 +
            (u.1 ⟨0, by decide⟩ n ⟨3, by decide⟩ : ℂ) ^ 2))) -
          (grassmannConjGen K (rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ n) *
              grassmannGen K (rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ n) +
            grassmannConjGen K (rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ n) *
              grassmannGen K (rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ n)) := by
      intro n
      rw [apply_clm_smul_const, apply_clm_smul_const]
      set z0 := grassmannGen K (rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ n)
      set z1 := grassmannGen K (rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ n)
      set zs0 := grassmannConjGen K (rightZetaIdx .symplectic K₀ c d ⟨0, by decide⟩ n)
      set zs1 := grassmannConjGen K (rightZetaIdx .symplectic K₀ c d ⟨1, by decide⟩ n)
      have hDU : D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
          (((-(1 / 2 : ℂ)) •
            (stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨0, by decide⟩ +
              Complex.I •
                stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨1, by decide⟩)) y)) u =
          (-(1 / 2 : ℂ)) • (-z0 + Complex.I • z1) := by
        have heq : (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
            (((-(1 / 2 : ℂ)) •
              (stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨0, by decide⟩ +
                Complex.I •
                  stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨1, by decide⟩)) y)) =
            fun y ↦ (-(1 / 2 : ℂ)) •
              (algebraMap ℂ _ (y.1 ⟨0, by decide⟩ n ⟨0, by decide⟩ : ℂ) +
                Complex.I •
                  algebraMap ℂ _ (y.1 ⟨0, by decide⟩ n ⟨1, by decide⟩ : ℂ)) := by
          funext y
          simp only [smul_apply, add_apply,
            stepCoordX_apply, smul_eq_mul, map_mul, map_add, algebraMap_mul_eq_smul]
        rw [heq,
          D.apply_smul_const _ (grassmannDiffAt_add
            (grassmannDiffAt_algebraMap (diffAt_stepX .symplectic c d _ n _ u))
            (grassmannDiffAt_smul (differentiableAt_const _)
              (grassmannDiffAt_algebraMap (diffAt_stepX .symplectic c d _ n _ u)))),
          D.apply_add
            (grassmannDiffAt_algebraMap (diffAt_stepX .symplectic c d _ n _ u))
            (grassmannDiffAt_smul (differentiableAt_const _)
              (grassmannDiffAt_algebraMap (diffAt_stepX .symplectic c d _ n _ u))),
          D.apply_smul_const _
            (grassmannDiffAt_algebraMap (diffAt_stepX .symplectic c d _ n _ u))]
        dsimp only [D]
        rw [psOp_symp_x, psOp_symp_x]
        simp only [smul_smul, ← add_smul]
        congr 1; ring_nf; simp only [Complex.I_sq]; ring
      have hDV : D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
          (((-(1 / 2 : ℂ)) •
            (stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨2, by decide⟩ -
              Complex.I •
                stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨3, by decide⟩)) y)) u =
          (-(1 / 2 : ℂ)) • (zs0 - Complex.I • zs1) := by
        have heq : (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
            (((-(1 / 2 : ℂ)) •
              (stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨2, by decide⟩ -
                Complex.I •
                  stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨3, by decide⟩)) y)) =
            fun y ↦ (-(1 / 2 : ℂ)) •
              (algebraMap ℂ _ (y.1 ⟨0, by decide⟩ n ⟨2, by decide⟩ : ℂ) -
                Complex.I •
                  algebraMap ℂ _ (y.1 ⟨0, by decide⟩ n ⟨3, by decide⟩ : ℂ)) := by
          funext y
          simp only [smul_apply, sub_apply,
            stepCoordX_apply, smul_eq_mul, map_mul, map_sub, algebraMap_mul_eq_smul]
        rw [heq,
          D.apply_smul_const _ (grassmannDiffAt_sub
            (grassmannDiffAt_algebraMap (diffAt_stepX .symplectic c d _ n _ u))
            (grassmannDiffAt_smul (differentiableAt_const _)
              (grassmannDiffAt_algebraMap (diffAt_stepX .symplectic c d _ n _ u)))),
          D.apply_sub
            (grassmannDiffAt_algebraMap (diffAt_stepX .symplectic c d _ n _ u))
            (grassmannDiffAt_smul (differentiableAt_const _)
              (grassmannDiffAt_algebraMap (diffAt_stepX .symplectic c d _ n _ u))),
          D.apply_smul_const _
            (grassmannDiffAt_algebraMap (diffAt_stepX .symplectic c d _ n _ u))]
        dsimp only [D]
        rw [psOp_symp_x, psOp_symp_x]
        simp only [smul_smul, ← sub_smul]
        congr 1; ring_nf; simp only [Complex.I_sq]; ring
      have hDzs : D.apply (fun _ ↦ zs0 + Complex.I • zs1) u =
          algebraMap ℂ (ComplexGrassmannAlgebra K)
            ((2 : ℂ) * ((u.1 ⟨0, by decide⟩ n ⟨0, by decide⟩ : ℂ) -
              Complex.I * (u.1 ⟨0, by decide⟩ n ⟨1, by decide⟩ : ℂ))) := by
        rw [D.apply_add (grassmannDiffAt_const _ u) (grassmannDiffAt_const _ u),
          D.apply_smul_const _ (grassmannDiffAt_const _ u)]
        dsimp only [D, zs0, zs1]
        rw [psOp_symp_zetaConj, psOp_symp_zetaConj]
        simp only [↓reduceIte, one_ne_zero, ← algebraMap_mul_eq_smul,
          ← map_mul, ← map_add]
        congr 1; ring_nf; simp only [Complex.I_sq, complex_I_pow_three]; ring
      have hDz : D.apply (fun _ ↦ z0 + Complex.I • z1) u =
          algebraMap ℂ (ComplexGrassmannAlgebra K)
            ((2 : ℂ) * ((u.1 ⟨0, by decide⟩ n ⟨2, by decide⟩ : ℂ) +
              Complex.I * (u.1 ⟨0, by decide⟩ n ⟨3, by decide⟩ : ℂ))) := by
        rw [D.apply_add (grassmannDiffAt_const _ u) (grassmannDiffAt_const _ u),
          D.apply_smul_const _ (grassmannDiffAt_const _ u)]
        dsimp only [D, z0, z1]
        rw [psOp_symp_zeta, psOp_symp_zeta]
        simp only [↓reduceIte, one_ne_zero, ← algebraMap_mul_eq_smul,
          ← map_mul, ← map_add]
        congr 1; ring_nf; simp only [Complex.I_sq, complex_I_pow_three]; ring
      rw [hDU, hDV, hDzs, hDz]
      have hanti00 : z0 * zs0 = -(zs0 * z0) :=
        odd_mul_odd_comm (grassmannGen_mem_one K _) (grassmannConjGen_mem_one K _)
      have hanti01 : z0 * zs1 = -(zs1 * z0) :=
        odd_mul_odd_comm (grassmannGen_mem_one K _) (grassmannConjGen_mem_one K _)
      have hanti10 : z1 * zs0 = -(zs0 * z1) :=
        odd_mul_odd_comm (grassmannGen_mem_one K _) (grassmannConjGen_mem_one K _)
      have hanti11 : z1 * zs1 = -(zs1 * z1) :=
        odd_mul_odd_comm (grassmannGen_mem_one K _) (grassmannConjGen_mem_one K _)
      have hgrass : (-(1 / 2 : ℂ)) • (-z0 + Complex.I • z1) * (zs0 + Complex.I • zs1) +
          (-(1 / 2 : ℂ)) • (zs0 - Complex.I • zs1) * (z0 + Complex.I • z1) =
          -(zs0 * z0 + zs1 * z1) := by
        have hI : Complex.I * -((1 / 2 : ℂ) * Complex.I) = (1 / 2 : ℂ) := by
          rw [mul_neg, mul_left_comm, Complex.I_mul_I]; ring
        simp only [smul_mul_assoc, mul_add, add_mul, sub_mul, neg_mul, mul_smul_comm, smul_add,
          smul_sub, smul_neg, smul_smul, hanti00, hanti01, hanti10, hanti11, hI]
        module
      have hscal :
          (((-(1 / 2 : ℂ)) •
            (stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨0, by decide⟩ +
              Complex.I •
                stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨1, by decide⟩)) u) •
            algebraMap ℂ (ComplexGrassmannAlgebra K)
              (2 * ((u.1 ⟨0, by decide⟩ n ⟨0, by decide⟩ : ℂ) -
                Complex.I * (u.1 ⟨0, by decide⟩ n ⟨1, by decide⟩ : ℂ))) +
          (((-(1 / 2 : ℂ)) •
            (stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨2, by decide⟩ -
              Complex.I •
                stepCoordX .symplectic c d ⟨0, by decide⟩ n ⟨3, by decide⟩)) u) •
            algebraMap ℂ (ComplexGrassmannAlgebra K)
              (2 * ((u.1 ⟨0, by decide⟩ n ⟨2, by decide⟩ : ℂ) +
                Complex.I * (u.1 ⟨0, by decide⟩ n ⟨3, by decide⟩ : ℂ))) =
          algebraMap ℂ (ComplexGrassmannAlgebra K)
            (-(((u.1 ⟨0, by decide⟩ n ⟨0, by decide⟩ : ℂ) ^ 2 +
              (u.1 ⟨0, by decide⟩ n ⟨1, by decide⟩ : ℂ) ^ 2 +
              (u.1 ⟨0, by decide⟩ n ⟨2, by decide⟩ : ℂ) ^ 2 +
              (u.1 ⟨0, by decide⟩ n ⟨3, by decide⟩ : ℂ) ^ 2))) := by
        simp only [smul_apply, add_apply,
          sub_apply, stepCoordX_apply, smul_eq_mul, ← algebraMap_mul_eq_smul,
          ← map_mul, ← map_add]
        congr 1; ring_nf; simp only [Complex.I_sq]; ring
      have hrearr : ∀ a b c1 d1 : ComplexGrassmannAlgebra K,
          (a + b) + (c1 + d1) = (b + d1) + (a + c1) := fun _ _ _ _ ↦ by abel
      rw [hrearr, hscal, hgrass, ← sub_eq_add_neg]
    have hW : ∀ n : Fin d,
        D.apply (fun y ↦
          (((1 / 2 : ℂ) • (stepCoordY .symplectic c d ⟨0, by decide⟩ n sDual +
            Complex.I • stepCoordY .symplectic c d ⟨1, by decide⟩ n sDual)) y) •
            grassmannGen K (rightChiIdx .symplectic K₀ c d ⟨0, by decide⟩ n)) u =
        algebraMap ℂ (ComplexGrassmannAlgebra K)
          (-((2 : ℂ)⁻¹ * (((u.2 ⟨0, by decide⟩ n sDual : ℂ) ^ 2 +
            (u.2 ⟨1, by decide⟩ n sDual : ℂ) ^ 2)))) +
          grassmannConjGen K (rightChiIdx .symplectic K₀ c d ⟨0, by decide⟩ n) *
            grassmannGen K (rightChiIdx .symplectic K₀ c d ⟨0, by decide⟩ n) := by
      intro n
      rw [apply_clm_smul_const]
      have hL : D.apply (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
          (((1 / 2 : ℂ) • (stepCoordY .symplectic c d ⟨0, by decide⟩ n sDual +
            Complex.I • stepCoordY .symplectic c d ⟨1, by decide⟩ n sDual)) y)) u =
          grassmannConjGen K (rightChiIdx .symplectic K₀ c d ⟨0, by decide⟩ n) := by
        have heq : (fun y ↦ algebraMap ℂ (ComplexGrassmannAlgebra K)
            (((1 / 2 : ℂ) • (stepCoordY .symplectic c d ⟨0, by decide⟩ n sDual +
              Complex.I • stepCoordY .symplectic c d ⟨1, by decide⟩ n sDual)) y)) =
            fun y ↦ (1 / 2 : ℂ) •
              (algebraMap ℂ _ (y.2 ⟨0, by decide⟩ n sDual : ℂ) +
                Complex.I • algebraMap ℂ _ (y.2 ⟨1, by decide⟩ n sDual : ℂ)) := by
          funext y
          simp only [smul_apply, add_apply,
            stepCoordY_apply, smul_eq_mul, map_mul, map_add, algebraMap_mul_eq_smul]
        rw [heq,
          D.apply_smul_const _ (grassmannDiffAt_add
            (grassmannDiffAt_algebraMap (diffAt_stepY .symplectic c d _ n _ u))
            (grassmannDiffAt_smul (differentiableAt_const _)
              (grassmannDiffAt_algebraMap (diffAt_stepY .symplectic c d _ n _ u)))),
          D.apply_add
            (grassmannDiffAt_algebraMap (diffAt_stepY .symplectic c d _ n _ u))
            (grassmannDiffAt_smul (differentiableAt_const _)
              (grassmannDiffAt_algebraMap (diffAt_stepY .symplectic c d _ n _ u))),
          D.apply_smul_const _
            (grassmannDiffAt_algebraMap (diffAt_stepY .symplectic c d _ n _ u))]
        dsimp only [D]
        rw [psOp_symp_y, psOp_symp_y]
        simp only [↓reduceIte, one_ne_zero, one_smul, smul_smul, smul_add, ← add_smul]
        have hI : (1 / 2 : ℂ) * 1 + (1 / 2 : ℂ) * (Complex.I * -Complex.I) = 1 := by
          ring_nf; rw [Complex.I_sq]; ring
        rw [show (1 / 2 : ℂ) + (1 / 2 : ℂ) * (Complex.I * -Complex.I) =
            (1 / 2 : ℂ) * 1 + (1 / 2 : ℂ) * (Complex.I * -Complex.I) by ring, hI, one_smul]
      rw [hL, psOp_symp_chi]
      dsimp only [K]
      rw [smul_apply, add_apply, smul_apply, stepCoordY_apply, stepCoordY_apply, smul_eq_mul,
        smul_eq_mul, ← algebraMap_mul_eq_smul, ← map_mul,
        add_comm (G := ComplexGrassmannAlgebra _)]
      congr 1; congr 1; ring_nf; rw [Complex.I_sq]; ring
    rw [← Finset.sum_add_distrib]
    dsimp only [K] at hUV hW ⊢; simp_rw [hUV, hW]
    conv_rhs =>
      simp only [dysonStepQQuad_def, dysonStepQBody_def, dysonStepQSoul_def]
      rw [sum_fin_eq_one DysonIndex.gamma1_symplectic, sum_fin_eq_two DysonIndex.gamma2_symplectic,
        sum_fin_eq_two DysonIndex.gamma2_symplectic, sum_fin_eq_one DysonIndex.gamma1_symplectic]
      simp only [sum_fin_eq_four DysonIndex.symplectic_val,
        sum_fin_eq_one (n := (DysonIndex.symplectic.dual : ℕ))
          (by simp [DysonIndex.orthogonal_val]),
        DysonIndex.gamma1_symplectic, DysonIndex.gamma2_symplectic, Nat.cast_ofNat,
        Nat.cast_one, inv_one, one_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_pow, map_add, map_neg, map_sum,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, neg_add, neg_sub,
        Finset.mul_sum, mul_add]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      map_add, map_neg, neg_add, mul_add]
    abel

end PaperLib.ProbabilityTheory

end
