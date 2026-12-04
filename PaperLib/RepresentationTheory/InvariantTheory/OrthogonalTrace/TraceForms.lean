module

public import PaperLib.Algebra.PolynomialIdentity.AmitsurLevitzki
public import PaperLib.Analysis.Calculus.DifferentialForm.AltAlgebra
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence

/-!
# Canonical Trace Alternating Forms and Vanishing Identities on Real Symmetric Matrices

This module develops the grading parity involution and interior product on `AltAlgebra`, constructs
the canonical matrix-valued $1$-form `Matrix.symIdForm` and trace $r$-forms `Matrix.symTraceForm`
on `selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)`, and proves their Amitsur--Levitzki,
cyclic-shift, transposition, and identity-contraction identities.

## Main declarations

- `AltAlgebra.paritySign`, `AltAlgebra.interiorProd`, `AltAlgebra.interiorProd_mul`: the grading
  parity involution and degree-`(-1)` interior product (graded antiderivation) on `AltAlgebra E`.
- `Matrix.symOne`, `Matrix.symCoordForm`, `Matrix.symIdForm`, `Matrix.symTraceForm`: canonical
  coordinate `1`-forms and trace `r`-forms on `selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)`.
- `Matrix.symIdForm_pow_two_mul`, `Matrix.symTraceForm_two_mul`,
  `Matrix.symTraceForm_four_mul_add_three`, `Matrix.symTraceForm_four_mul_add_one_of_lt`:
  Amitsur--Levitzki matrix nilpotence `(symIdForm m) ^ (2 * m) = 0` and vanishing of
  `symTraceForm m r` for $r = 2 k$ ($k \ge 1$), $r = 4 k + 3$, and $r = 4 k + 1$ with $m < 2 k + 1$.
- `Matrix.interiorProd_symOne_of_symTraceForm_one`,
  `Matrix.interiorProd_symOne_of_symTraceForm_four_mul_add_one`: contraction of `symTraceForm m r`
  with the identity matrix `symOne m`.
- `Matrix.symTraceForm_fin_two_one_ne_zero_and_five_eq_zero`: concrete positive and
  Amitsur--Levitzki sharpness witness on $2 \times 2$ real symmetric matrices.
-/

@[expose] public section

noncomputable section

open scoped Matrix

/-! ### 1. Grading Parity and Interior Product on `AltAlgebra` -/

namespace AltAlgebra

section InteriorProd

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma alt_induction {motive : AltAlgebra E → Prop} (x : AltAlgebra E) (h0 : motive 0)
    (hof : ∀ k (φ : E [⋀^Fin k]→L[ℝ] ℝ), motive (of k φ))
    (hadd : ∀ x y, motive x → motive y → motive (x + y)) : motive x :=
  DirectSum.induction_on x h0 hof hadd

/-- The grading parity `ℝ`-algebra involution on `AltAlgebra E`, scaling homogeneous `k`-forms by
`(-1) ^ k`. -/
def paritySign : AltAlgebra E →ₐ[ℝ] AltAlgebra E :=
  let f : AltAlgebra E →ₗ[ℝ] AltAlgebra E :=
    DirectSum.toModule ℝ ℕ (AltAlgebra E) fun k ↦ (-1 : ℝ) ^ k • of (E := E) k
  have hof : ∀ n (η : E [⋀^Fin n]→L[ℝ] ℝ), f (of n η) = (-1 : ℝ) ^ n • of n η := fun n η ↦ by
    change DirectSum.toModule ℝ ℕ (AltAlgebra E) _
      (DirectSum.lof ℝ ℕ (fun j ↦ E [⋀^Fin j]→L[ℝ] ℝ) n η) = _
    simp [DirectSum.toModule_lof]
  AlgHom.ofLinearMap f
    (by rw [one_eq_of_zero, hof, pow_zero, one_smul])
    (fun x y ↦ by
      refine alt_induction (motive := fun x ↦ f (x * y) = f x * f y) x (by simp) (fun k φ ↦ ?_)
        (fun x₁ x₂ hx₁ hx₂ ↦ by simp only [add_mul, map_add, hx₁, hx₂])
      refine alt_induction (motive := fun y ↦ f (of k φ * y) = f (of k φ) * f y) y
        (by simp) (fun l ψ ↦ ?_)
        (fun y₁ y₂ hy₁ hy₂ ↦ by simp only [mul_add, map_add, hy₁, hy₂])
      rw [of_mul_of, hof, hof, hof, smul_mul_smul_comm, of_mul_of, pow_add])

/-- On a homogeneous `k`-form, `AltAlgebra.paritySign` acts by `(-1) ^ k`. -/
@[simp, grind =]
theorem paritySign_of (k : ℕ) (φ : E [⋀^Fin k]→L[ℝ] ℝ) :
    paritySign (of k φ) = (-1 : ℝ) ^ k • of k φ := by
  change DirectSum.toModule ℝ ℕ (AltAlgebra E) (fun j ↦ (-1 : ℝ) ^ j • of (E := E) j)
    (DirectSum.lof ℝ ℕ (fun j ↦ E [⋀^Fin j]→L[ℝ] ℝ) k φ) = _
  simp [DirectSum.toModule_lof]

/-- `AltAlgebra.paritySign` is an involution. -/
@[simp]
theorem paritySign_involutive (x : AltAlgebra E) : paritySign (paritySign x) = x :=
  alt_induction (motive := fun x ↦ paritySign (paritySign x) = x) x (by simp)
    (fun k φ ↦ by rw [paritySign_of, map_smul, paritySign_of, smul_smul, ← mul_pow]; simp)
    (fun _ _ hx₁ hx₂ ↦ by rw [map_add, map_add, hx₁, hx₂])

/-- Interior product (contraction in the first slot) with a vector `v : E` as a degree-`(-1)`
`ℝ`-linear operator on `AltAlgebra E`. -/
def interiorProd (v : E) : AltAlgebra E →ₗ[ℝ] AltAlgebra E :=
  DirectSum.toModule ℝ ℕ (AltAlgebra E) fun
    | 0 => 0
    | k + 1 => (of (E := E) k).comp (ContinuousAlternatingMap.curryLeftTopologicalLinear ℝ v)

/-- Contracting any `0`-form gives `0`. -/
@[simp, grind =]
theorem interiorProd_of_zero (v : E) (φ : E [⋀^Fin 0]→L[ℝ] ℝ) :
    interiorProd v (of 0 φ) = 0 := by
  change DirectSum.toModule ℝ ℕ (AltAlgebra E) _
    (DirectSum.lof ℝ ℕ (fun n ↦ E [⋀^Fin n]→L[ℝ] ℝ) 0 φ) = 0
  simp [DirectSum.toModule_lof]

/-- Contracting a homogeneous `(k + 1)`-form yields `of k (curryLeftTopological φ v)`. -/
@[simp, grind =]
theorem interiorProd_of_succ (v : E) (k : ℕ) (φ : E [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    interiorProd v (of (k + 1) φ) = of k (ContinuousAlternatingMap.curryLeftTopological φ v) := by
  change DirectSum.toModule ℝ ℕ (AltAlgebra E) _
    (DirectSum.lof ℝ ℕ (fun n ↦ E [⋀^Fin n]→L[ℝ] ℝ) (k + 1) φ) = _
  simp [DirectSum.toModule_lof]

/-- Contracting any scalar in `AltAlgebra E` yields `0`. -/
@[simp]
theorem interiorProd_algebraMap (v : E) (c : ℝ) :
    interiorProd v (algebraMap ℝ (AltAlgebra E) c) = 0 := by
  rw [← of_zero_eq_algebraMap, interiorProd_of_zero]

private lemma of_zero_eq_algebraMap_apply (φ : E [⋀^Fin 0]→L[ℝ] ℝ) :
    of 0 φ = algebraMap ℝ (AltAlgebra E) (φ 0) := by
  rw [← of_zero_eq_algebraMap]; congr 1; ext w; simp [Subsingleton.elim w 0]

/-- Graded antiderivation (Leibniz) law for `AltAlgebra.interiorProd`:
`ι_v (x * y) = ι_v x * y + paritySign x * ι_v y`. -/
theorem interiorProd_mul (v : E) (x y : AltAlgebra E) :
    interiorProd v (x * y) = interiorProd v x * y + paritySign x * interiorProd v y := by
  refine alt_induction (motive := fun x ↦
      interiorProd v (x * y) = interiorProd v x * y + paritySign x * interiorProd v y)
    x (by simp) (fun k φ ↦ ?_)
    (fun _ _ hx₁ hx₂ ↦ by simp only [add_mul, map_add, hx₁, hx₂]; abel)
  refine alt_induction (motive := fun y ↦
      interiorProd v (of k φ * y) =
        interiorProd v (of k φ) * y + paritySign (of k φ) * interiorProd v y)
    y (by simp) (fun l ψ ↦ ?_)
    (fun _ _ hy₁ hy₂ ↦ by simp only [mul_add, map_add, hy₁, hy₂]; abel)
  cases k with
  | zero =>
    rw [of_zero_eq_algebraMap_apply φ, interiorProd_algebraMap, zero_mul, zero_add,
      AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
      smul_mul_assoc, one_mul]
  | succ k =>
    cases l with
    | zero =>
      rw [of_zero_eq_algebraMap_apply ψ, interiorProd_algebraMap, mul_zero, add_zero,
        Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, mul_smul_comm, mul_one]
    | succ l =>
      rw [of_mul_of]
      change interiorProd v (of ((k + 1 + l) + 1) (φ.wedge ψ)) = _
      rw [interiorProd_of_succ, interiorProd_of_succ, interiorProd_of_succ,
        of_mul_of, paritySign_of, smul_mul_assoc, of_mul_of,
        ← of_domDomCongr (show k + (l + 1) = k + 1 + l by omega), ← map_smul, ← map_add]
      congr 1; ext w
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.domDomCongr_finCongr_apply, ContinuousAlternatingMap.wedge_def]
      exact ContinuousAlternatingMap.curryLeftTopological_pairedWedge
        (ContinuousLinearMap.mul ℝ ℝ) continuous_mul φ ψ v w

end InteriorProd

end AltAlgebra

/-! ### 2. Canonical Trace Forms and Vanishing Identities on Symmetric Matrices -/

namespace Matrix

section SymTraceForm

/-- The `m × m` identity matrix as an element of
`selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)`. -/
def symOne (m : ℕ) : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  ⟨1, selfAdjoint.mem_iff.mpr (star_one _)⟩

/-- Coercion of `Matrix.symOne m` to a matrix is `1`. -/
@[simp, grind =]
theorem coe_symOne (m : ℕ) : (symOne m : Matrix (Fin m) (Fin m) ℝ) = 1 := rfl

/-- The coordinate `1`-form `H ↦ (H : Matrix (Fin m) (Fin m) ℝ) i j` on real symmetric matrices. -/
def symCoordForm (m : ℕ) (i j : Fin m) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ))
    ℝ (0 : Fin 1)
    ({ toFun := fun H ↦ (H : Matrix (Fin m) (Fin m) ℝ) i j
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- Evaluation of `Matrix.symCoordForm m i j` at a `1`-tuple `H`. -/
@[simp, grind =]
theorem symCoordForm_apply (m : ℕ) (i j : Fin m)
    (H : Fin 1 → selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    symCoordForm m i j H = (H 0 : Matrix (Fin m) (Fin m) ℝ) i j := rfl

/-- The canonical matrix-valued `1`-form `Matrix.symIdForm m` over `AltAlgebra` whose `(i, j)`-entry
is `AltAlgebra.of 1 (Matrix.symCoordForm m i j)`. -/
def symIdForm (m : ℕ) :
    Matrix (Fin m) (Fin m) (AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ))) :=
  Matrix.of fun i j ↦ AltAlgebra.of 1 (symCoordForm m i j)

/-- Definitional expansion of `Matrix.symIdForm`. -/
theorem symIdForm_def (m : ℕ) :
    symIdForm m = Matrix.of fun i j ↦ AltAlgebra.of 1 (symCoordForm m i j) := rfl

/-- Entry evaluation of `Matrix.symIdForm`. -/
@[simp, grind =]
theorem symIdForm_apply (m : ℕ) (i j : Fin m) :
    symIdForm m i j = AltAlgebra.of 1 (symCoordForm m i j) := rfl

/-- `Matrix.symIdForm m` is symmetric as a matrix over `AltAlgebra`. -/
@[simp]
theorem symIdForm_transpose (m : ℕ) : (symIdForm m)ᵀ = symIdForm m := by
  ext i j; simp only [Matrix.transpose_apply, symIdForm_apply]
  have h : symCoordForm m j i = symCoordForm m i j := by
    ext H; exact selfAdjoint.coe_apply_comm (H 0) j i
  rw [h]

/-- The canonical alternating trace `r`-form `symTraceForm m r = proj r ((symIdForm m ^ r).trace)`
on `m × m` real symmetric matrices. -/
def symTraceForm (m r : ℕ) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) [⋀^Fin r]→L[ℝ] ℝ :=
  AltAlgebra.proj r (((symIdForm m) ^ r).trace)

/-- Definitional expansion of `Matrix.symTraceForm`. -/
theorem symTraceForm_def (m r : ℕ) :
    symTraceForm m r = AltAlgebra.proj r (((symIdForm m) ^ r).trace) := rfl

/-- Pointwise evaluation of a wedge product of two signed-permutation sums. -/
theorem wedge_eq_sum_perm_of_eq_sum_perm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℕ} (φ : E [⋀^Fin a]→L[ℝ] ℝ) (ψ : E [⋀^Fin b]→L[ℝ] ℝ)
    (f : (Fin a → E) → ℝ) (g : (Fin b → E) → ℝ)
    (hφ : ∀ v, φ v = ∑ τ : Equiv.Perm (Fin a), Equiv.Perm.sign τ • f (v ∘ τ))
    (hψ : ∀ w, ψ w = ∑ τ : Equiv.Perm (Fin b), Equiv.Perm.sign τ • g (w ∘ τ))
    (v : Fin (a + b) → E) :
    φ.wedge ψ v =
      ∑ σ : Equiv.Perm (Fin (a + b)), Equiv.Perm.sign σ •
        (f (fun i ↦ v (σ (Fin.castAdd b i))) * g (fun j ↦ v (σ (Fin.natAdd a j)))) := by
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
  simp only [ContinuousLinearMap.mul_apply', hφ, hψ]
  let block : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) → Equiv.Perm (Fin (a + b)) := fun ⟨τ₁, τ₂⟩ ↦
    finSumFinEquiv.symm.trans ((Equiv.sumCongr τ₁ τ₂).trans finSumFinEquiv)
  have hcast : ∀ τ₁ τ₂ (i : Fin a), block (τ₁, τ₂) (Fin.castAdd b i) = Fin.castAdd b (τ₁ i) :=
    fun _ _ _ ↦ by simp [block, ← finSumFinEquiv_apply_left]
  have hnat : ∀ τ₁ τ₂ (j : Fin b), block (τ₁, τ₂) (Fin.natAdd a j) = Fin.natAdd a (τ₂ j) :=
    fun _ _ _ ↦ by simp [block, ← finSumFinEquiv_apply_right]
  have hsign : ∀ τ₁ τ₂,
      Equiv.Perm.sign (block (τ₁, τ₂)) = Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂ := fun τ₁ τ₂ ↦ by
    change Equiv.Perm.sign (Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr τ₁ τ₂)) = _
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  have hsum : ∑ σ : Equiv.Perm (Fin (a + b)), Equiv.Perm.sign σ •
        ((∑ τ₁ : Equiv.Perm (Fin a),
            Equiv.Perm.sign τ₁ • f ((fun i ↦ v (σ (Fin.castAdd b i))) ∘ τ₁)) *
          ∑ τ₂ : Equiv.Perm (Fin b),
            Equiv.Perm.sign τ₂ • g ((fun j ↦ v (σ (Fin.natAdd a j))) ∘ τ₂)) =
      ∑ p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b),
        ∑ σ : Equiv.Perm (Fin (a + b)), Equiv.Perm.sign σ •
          (f (fun i ↦ v (σ (Fin.castAdd b i))) * g (fun j ↦ v (σ (Fin.natAdd a j)))) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    conv_lhs => arg 2; ext σ; rw [← Fintype.sum_prod_type']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ⟨τ₁, τ₂⟩ _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.mulRight (block (τ₁, τ₂))) _ _ fun σ ↦ ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_def,
      hcast, hnat, map_mul, hsign, Units.smul_def, zsmul_eq_mul]
    push_cast; ring
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))), one_mul]

private lemma symIdForm_pow_eq_of (m : ℕ) :
    ∀ (r : ℕ) (i j : Fin m),
      ((symIdForm m) ^ r) i j =
        AltAlgebra.of r (AltAlgebra.proj r (((symIdForm m) ^ r) i j)) ∧
      ∀ H : Fin r → selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
        AltAlgebra.proj r (((symIdForm m) ^ r) i j) H =
          Algebra.standardIdentity r (fun t ↦ (H t : Matrix (Fin m) (Fin m) ℝ)) i j
  | 0, i, j => by
    have h0 : ((symIdForm m) ^ 0) i j =
        AltAlgebra.of 0 (ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0)
          (if i = j then (1 : ℝ) else 0)) := by
      rw [pow_zero, Matrix.one_apply]
      by_cases hij : i = j
      · simp [hij, AltAlgebra.one_eq_of_zero]
      · simp only [hij, ↓reduceIte]
        rw [show ContinuousAlternatingMap.constOfIsEmpty ℝ
            (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) (Fin 0) (0 : ℝ) = 0 from by
          ext; rfl, map_zero]
    refine ⟨by rw [h0, AltAlgebra.proj_of], fun H ↦ ?_⟩
    rw [h0, AltAlgebra.proj_of, Algebra.standardIdentity_zero, Matrix.one_apply]; simp
  | r + 1, i, j => by
    have hmul : ((symIdForm m) ^ (r + 1)) i j =
        ∑ k : Fin m, AltAlgebra.of (r + 1)
          ((AltAlgebra.proj r (((symIdForm m) ^ r) i k)).wedge (symCoordForm m k j)) := by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_lhs => rw [(symIdForm_pow_eq_of m r i k).1]
      rw [symIdForm_apply, AltAlgebra.of_mul_of]
    rw [← map_sum] at hmul
    refine ⟨by rw [hmul, AltAlgebra.proj_of], fun H ↦ ?_⟩
    rw [hmul, AltAlgebra.proj_of, ContinuousAlternatingMap.sum_apply]
    have hstep : ∀ k : Fin m,
        ((AltAlgebra.proj r (((symIdForm m) ^ r) i k)).wedge (symCoordForm m k j)) H =
          ∑ σ : Equiv.Perm (Fin (r + 1)), Equiv.Perm.sign σ •
            ((List.ofFn fun t : Fin r ↦
                (H (σ (Fin.castAdd 1 t)) : Matrix (Fin m) (Fin m) ℝ)).prod i k *
              (H (σ (Fin.natAdd r 0)) : Matrix (Fin m) (Fin m) ℝ) k j) := fun k ↦
      wedge_eq_sum_perm_of_eq_sum_perm (E := selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) _ _
        (fun v ↦ (List.ofFn fun t : Fin r ↦ (v t : Matrix (Fin m) (Fin m) ℝ)).prod i k)
        (fun w ↦ (w 0 : Matrix (Fin m) (Fin m) ℝ) k j)
        (fun v ↦ by
          rw [(symIdForm_pow_eq_of m r i k).2 v, Algebra.standardIdentity_def, Matrix.sum_apply]
          exact Finset.sum_congr rfl fun τ _ ↦ by
            simp only [Units.smul_def, Matrix.smul_apply, Function.comp_apply])
        (fun w ↦ by rw [Fintype.sum_unique]; simp) H
    simp_rw [hstep]
    rw [Finset.sum_comm, Algebra.standardIdentity_def, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.smul_sum, Units.smul_def, Matrix.smul_apply, ← Matrix.mul_apply]
    congr 2; rw [List.ofFn_succ', List.prod_concat]; rfl

/-- `((symIdForm m) ^ r).trace` is homogeneous of degree `r`, recovering `symTraceForm m r`. -/
@[simp, grind =]
theorem of_symTraceForm (m r : ℕ) :
    AltAlgebra.of r (symTraceForm m r) = ((symIdForm m) ^ r).trace := by
  rw [symTraceForm_def, Matrix.trace, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ((symIdForm_pow_eq_of m r i i).1).symm

/-- Entrywise evaluation of `((symIdForm m) ^ r)` matches the degree-`r` standard alternating
polynomial `Algebra.standardIdentity r`. -/
theorem proj_symIdForm_pow_apply (m r : ℕ) (i j : Fin m)
    (H : Fin r → selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    AltAlgebra.proj r (((symIdForm m) ^ r) i j) H =
      Algebra.standardIdentity r (fun t ↦ (H t : Matrix (Fin m) (Fin m) ℝ)) i j :=
  (symIdForm_pow_eq_of m r i j).2 H

/-- Pointwise evaluation of `Matrix.symTraceForm m r`: it equals the trace of the standard
alternating polynomial `Algebra.standardIdentity r`. -/
theorem symTraceForm_apply (m r : ℕ)
    (H : Fin r → selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    symTraceForm m r H =
      (Algebra.standardIdentity r (fun t ↦ (H t : Matrix (Fin m) (Fin m) ℝ))).trace := by
  rw [symTraceForm_def, Matrix.trace, map_sum, ContinuousAlternatingMap.sum_apply, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ proj_symIdForm_pow_apply m r i i H

/-- **Amitsur--Levitzki matrix nilpotence**: `(symIdForm m) ^ (2 * m) = 0` in
`Matrix (Fin m) (Fin m) (AltAlgebra _)`. -/
theorem symIdForm_pow_two_mul (m : ℕ) : (symIdForm m) ^ (2 * m) = 0 := by
  ext i j
  rw [(symIdForm_pow_eq_of m (2 * m) i j).1, Matrix.zero_apply]
  suffices h : AltAlgebra.proj (2 * m) (((symIdForm m) ^ (2 * m)) i j) = 0 by rw [h, map_zero]
  ext H
  rw [proj_symIdForm_pow_apply, PaperLib.Matrix.standardIdentity_two_mul ℝ m, Matrix.zero_apply]
  rfl

/-- Every power `(symIdForm m) ^ r` with `2 * m ≤ r` vanishes identically. -/
theorem symIdForm_pow_eq_zero_of_two_mul_le {m r : ℕ} (h : 2 * m ≤ r) :
    (symIdForm m) ^ r = 0 := by
  rw [← Nat.add_sub_cancel' h, pow_add, symIdForm_pow_two_mul, zero_mul]

/-- `Matrix.symTraceForm m r` is invariant under orthogonal congruence `H ↦ gᵀ * H * g` for
`g ∈ O(m, ℝ)`. -/
theorem symTraceForm_comp_orthogonalGroup (m r : ℕ) (g : Matrix.orthogonalGroup (Fin m) ℝ) :
    (symTraceForm m r).compContinuousLinearMap
        (Matrix.symmetricCongruenceLinearMap
          (g : Matrix (Fin m) (Fin m) ℝ)ᵀ).toContinuousLinearMap =
      symTraceForm m r := by
  ext H
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, symTraceForm_apply,
    symTraceForm_apply]
  have hgt : (g : Matrix (Fin m) (Fin m) ℝ) * (g : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp g.2
  have htg : (g : Matrix (Fin m) (Fin m) ℝ)ᵀ * (g : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp g.2
  have hconj : ∀ l : List (Matrix (Fin m) (Fin m) ℝ),
      (l.map fun A ↦ (g : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (g : Matrix (Fin m) (Fin m) ℝ)).prod =
        (g : Matrix (Fin m) (Fin m) ℝ)ᵀ * l.prod * (g : Matrix (Fin m) (Fin m) ℝ) := fun l ↦ by
    induction l with
    | nil => simp [htg]
    | cons A ls ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      calc (g : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * g * ((g : Matrix (Fin m) (Fin m) ℝ)ᵀ * ls.prod * g)
          = (g : Matrix (Fin m) (Fin m) ℝ)ᵀ * A *
              (g * (g : Matrix (Fin m) (Fin m) ℝ)ᵀ) * ls.prod * g := by simp only [Matrix.mul_assoc]
        _ = (g : Matrix (Fin m) (Fin m) ℝ)ᵀ * (A * ls.prod) * g := by
            rw [hgt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [Algebra.standardIdentity_def, Algebra.standardIdentity_def,
    Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Units.smul_def, Matrix.trace_smul, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap']
  congr 1
  have hlist : (List.ofFn fun t : Fin r ↦
        ((Matrix.symmetricCongruenceLinearMap (g : Matrix (Fin m) (Fin m) ℝ)ᵀ) (H (σ t)) :
          Matrix (Fin m) (Fin m) ℝ)) =
      (List.ofFn fun t : Fin r ↦ (H (σ t) : Matrix (Fin m) (Fin m) ℝ)).map
        fun A ↦ (g : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (g : Matrix (Fin m) (Fin m) ℝ) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn
      (funext fun t ↦ by simp [Matrix.coe_symmetricCongruenceLinearMap_apply])
  rw [hlist, hconj, Matrix.trace_mul_cycle, hgt, Matrix.one_mul]

/-- **Even-degree vanishing**: `Matrix.symTraceForm m (2 * k) = 0` for every `k ≥ 1`. -/
theorem symTraceForm_two_mul (m : ℕ) {k : ℕ} (hk : 1 ≤ k) : symTraceForm m (2 * k) = 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by ring]
  ext H
  rw [show (0 : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)
      [⋀^Fin ((2 * k' + 1) + 1)]→L[ℝ] ℝ) H = 0 from rfl,
    symTraceForm_apply, Algebra.standardIdentity_def, Matrix.trace_sum]
  let c : Equiv.Perm (Fin ((2 * k' + 1) + 1)) := finRotate ((2 * k' + 1) + 1)
  have hsign : Equiv.Perm.sign c = -1 := by
    rw [sign_finRotate, Nat.add_sub_cancel, pow_succ, pow_mul]; norm_num
  have hrot : ∀ A : Fin ((2 * k' + 1) + 1) → Matrix (Fin m) (Fin m) ℝ,
      (List.ofFn fun t ↦ A (c t)).prod.trace = (List.ofFn A).prod.trace := fun A ↦ by
    have h1 : (List.ofFn fun t : Fin ((2 * k' + 1) + 1) ↦ A (c t)) =
        (List.ofFn fun t : Fin (2 * k' + 1) ↦ A t.succ) ++ [A 0] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      congr 2
      · funext t; congr 1; exact Fin.ext (coe_finRotate_of_ne_last (Fin.castSucc_ne_last t))
      · exact congrArg A finRotate_last
    rw [h1, List.ofFn_succ (f := A), List.prod_append, List.prod_singleton, List.prod_cons,
      Matrix.trace_mul_comm]
  have hneg : ∑ σ : Equiv.Perm (Fin ((2 * k' + 1) + 1)),
        (Equiv.Perm.sign σ •
          (List.ofFn fun t ↦ (H (σ t) : Matrix (Fin m) (Fin m) ℝ)).prod).trace =
      -(∑ σ : Equiv.Perm (Fin ((2 * k' + 1) + 1)),
        (Equiv.Perm.sign σ •
          (List.ofFn fun t ↦ (H (σ t) : Matrix (Fin m) (Fin m) ℝ)).prod).trace) := by
    conv_lhs => rw [← Fintype.sum_equiv (Equiv.mulRight c) _ _ fun σ ↦ rfl]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Equiv.coe_mulRight, map_mul, hsign, mul_neg, mul_one, Units.smul_def,
      Units.val_neg, neg_smul, Matrix.trace_neg, Matrix.trace_smul, Equiv.Perm.coe_mul,
      Function.comp_apply]
    congr 2; exact hrot (fun t ↦ (H (σ t) : Matrix (Fin m) (Fin m) ℝ))
  linarith

/-- **`4 * k + 3` vanishing**: `Matrix.symTraceForm m (4 * k + 3) = 0` by transposition symmetry. -/
theorem symTraceForm_four_mul_add_three (m k : ℕ) : symTraceForm m (4 * k + 3) = 0 := by
  ext H
  rw [show (0 : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) [⋀^Fin (4 * k + 3)]→L[ℝ] ℝ) H = 0
      from rfl, symTraceForm_apply]
  let A : Fin (4 * k + 3) → Matrix (Fin m) (Fin m) ℝ := fun t ↦ (H t : Matrix (Fin m) (Fin m) ℝ)
  have hmap := RingHom.map_standardIdentity
    (Matrix.transposeRingEquiv (Fin m) ℝ).toRingHom (4 * k + 3) A
  have hAop : ((Matrix.transposeRingEquiv (Fin m) ℝ).toRingHom ∘ A) = MulOpposite.op ∘ A := by
    funext t; apply MulOpposite.unop_injective; ext i j; exact selfAdjoint.coe_apply_comm (H t) j i
  rw [hAop] at hmap
  have htr : (Algebra.standardIdentity (4 * k + 3) A)ᵀ =
      (-1 : ℤ) ^ ((4 * k + 3) * (4 * k + 2) / 2) • Algebra.standardIdentity (4 * k + 3) A := by
    simpa [Matrix.transposeRingEquiv, Algebra.unop_standardIdentity_op] using
      congrArg MulOpposite.unop hmap
  have hdiv : (4 * k + 3) * (4 * k + 2) / 2 = 2 * (4 * k ^ 2 + 5 * k + 1) + 1 := by
    have hmul : (4 * k + 3) * (4 * k + 2) = 2 * (2 * (4 * k ^ 2 + 5 * k + 1) + 1) := by ring
    omega
  have hexp : (-1 : ℤ) ^ ((4 * k + 3) * (4 * k + 2) / 2) = -1 := by
    rw [hdiv, pow_succ, pow_mul]; norm_num
  have htr_trace : (Algebra.standardIdentity (4 * k + 3) A).trace =
      -(Algebra.standardIdentity (4 * k + 3) A).trace := by
    calc (Algebra.standardIdentity (4 * k + 3) A).trace
        = ((Algebra.standardIdentity (4 * k + 3) A)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((-1 : ℤ) • Algebra.standardIdentity (4 * k + 3) A).trace := by rw [htr, hexp]
      _ = -(Algebra.standardIdentity (4 * k + 3) A).trace := by simp
  linarith

/-- **Rank / Amitsur--Levitzki vanishing**: `symTraceForm m (4 * k + 1) = 0` whenever
`m < 2 * k + 1`. -/
theorem symTraceForm_four_mul_add_one_of_lt {m k : ℕ} (hm : m < 2 * k + 1) :
    symTraceForm m (4 * k + 1) = 0 := by
  rw [symTraceForm_def, symIdForm_pow_eq_zero_of_two_mul_le (by omega), Matrix.trace_zero,
    map_zero]

/-- Contracting `symTraceForm m 1` with the identity matrix `symOne m` yields the scalar `m`. -/
theorem interiorProd_symOne_of_symTraceForm_one (m : ℕ) :
    AltAlgebra.interiorProd (symOne m) (AltAlgebra.of 1 (symTraceForm m 1)) =
      algebraMap ℝ (AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ))) (m : ℝ) := by
  rw [AltAlgebra.interiorProd_of_succ, ← AltAlgebra.of_zero_eq_algebraMap]
  congr 1; ext w
  rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply, symTraceForm_apply,
    Algebra.standardIdentity_one]
  simp [Matrix.trace]

/-- Contracting `(symIdForm m).trace` with the identity matrix `symOne m` yields the scalar `m`. -/
@[simp]
theorem interiorProd_symOne_trace_symIdForm (m : ℕ) :
    AltAlgebra.interiorProd (symOne m) (symIdForm m).trace =
      algebraMap ℝ (AltAlgebra (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ))) (m : ℝ) := by
  simpa only [of_symTraceForm, pow_one] using interiorProd_symOne_of_symTraceForm_one m

/-- Contracting `symTraceForm m (4 * j + 1)` (`j ≥ 1`) with the identity matrix `symOne m`
yields `0`. -/
theorem interiorProd_symOne_of_symTraceForm_four_mul_add_one (m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    AltAlgebra.interiorProd (symOne m) (AltAlgebra.of (4 * j + 1) (symTraceForm m (4 * j + 1))) =
      0 := by
  rw [AltAlgebra.interiorProd_of_succ]
  suffices h : ContinuousAlternatingMap.curryLeftTopological (symTraceForm m (4 * j + 1))
      (symOne m) = 0 by rw [h, map_zero]
  ext H
  let v : Fin (4 * j + 1) → selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) :=
    Fin.cons (symOne m) H
  rw [show (0 : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) [⋀^Fin (4 * j)]→L[ℝ] ℝ) H = 0
      from rfl, ContinuousAlternatingMap.curryLeftTopological_apply_apply, symTraceForm_apply]
  change (Algebra.standardIdentity (4 * j + 1)
    (fun t : Fin (4 * j + 1) ↦ (v t : Matrix (Fin m) (Fin m) ℝ))).trace = 0
  rw [Algebra.standardIdentity_succ, Matrix.trace_sum, Fin.sum_univ_succ]
  have h0 : (((v 0 : Matrix (Fin m) (Fin m) ℝ) *
      Algebra.standardIdentity (4 * j)
        (Fin.removeNth 0 fun t ↦ (v t : Matrix (Fin m) (Fin m) ℝ)))).trace = 0 := by
    have hrem : (Fin.removeNth 0 fun t : Fin (4 * j + 1) ↦ (v t : Matrix (Fin m) (Fin m) ℝ)) =
        fun t ↦ (H t : Matrix (Fin m) (Fin m) ℝ) := by ext t i j; simp [v, Fin.tail]
    have hzero_form : symTraceForm m (4 * j) = 0 := by
      have heq : 4 * j = 2 * (2 * j) := by omega
      have hz := symTraceForm_two_mul m (k := 2 * j) (by omega)
      exact heq ▸ hz
    rw [show (v 0 : Matrix (Fin m) (Fin m) ℝ) = 1 from rfl, Matrix.one_mul, hrem,
      ← symTraceForm_apply, hzero_form]; rfl
  have hsucc : ∀ k : Fin (4 * j),
      ((-1 : ℤ) ^ (k.succ : ℕ) •
        ((v k.succ : Matrix (Fin m) (Fin m) ℝ) *
          Algebra.standardIdentity (4 * j)
            (k.succ.removeNth fun t ↦ (v t : Matrix (Fin m) (Fin m) ℝ)))).trace = 0 := fun k ↦ by
    have hzero : Algebra.standardIdentity (4 * j)
        (k.succ.removeNth fun t ↦ (v t : Matrix (Fin m) (Fin m) ℝ)) = 0 := by
      refine Algebra.standardIdentity_even_of_commute ⟨2 * j, by omega⟩
        (⟨0, by omega⟩ : Fin (4 * j)) fun _ ↦ ?_
      have h0' : (k.succ.removeNth fun s ↦ (v s : Matrix (Fin m) (Fin m) ℝ))
          (⟨0, by omega⟩ : Fin (4 * j)) = 1 := by simp [Fin.removeNth, Fin.succAbove, v]
      rw [h0']; exact Commute.one_left _
    rw [hzero, mul_zero, smul_zero, Matrix.trace_zero]
  rw [Fin.val_zero, pow_zero, one_smul, h0, zero_add]
  exact Finset.sum_eq_zero fun k _ ↦ hsucc k

/-- Contracting `(symIdForm m ^ (4 * j + 1)).trace` (`j ≥ 1`) with the identity matrix `symOne m`
yields `0`. -/
@[simp]
theorem interiorProd_symOne_trace_symIdForm_pow_four_mul_add_one (m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    AltAlgebra.interiorProd (symOne m) (symIdForm m ^ (4 * j + 1)).trace = 0 := by
  simpa only [of_symTraceForm] using interiorProd_symOne_of_symTraceForm_four_mul_add_one m hj

/-- **Positive & Amitsur--Levitzki sharpness witness (`m = 2`)**: on `2 × 2` real symmetric
matrices, `symTraceForm 2 1` is nonzero (evaluating to `2` on `symOne 2`), whereas the next
`4 * k + 1` trace form `symTraceForm 2 5` vanishes identically. -/
theorem symTraceForm_fin_two_one_ne_zero_and_five_eq_zero :
    symTraceForm 2 1 ≠ 0 ∧ symTraceForm 2 5 = 0 := by
  refine ⟨fun h ↦ ?_, symTraceForm_four_mul_add_one_of_lt (m := 2) (k := 1) (by omega)⟩
  have heval : symTraceForm 2 1 (fun _ ↦ symOne 2) = 0 := by rw [h]; rfl
  rw [symTraceForm_apply, Algebra.standardIdentity_one] at heval
  simp [Matrix.trace] at heval

end SymTraceForm

end Matrix
