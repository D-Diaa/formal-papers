module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Analytic Wronskians, Iterated Darboux–Crum Transformations, and Deformed Gauge Reductions

Real-analytic Wronskian calculus, iterated Darboux–Crum isospectral transformations for 1D
Schrödinger operators, nonvanishing of prefix Crum Wronskians for distinct-energy eigenfunctions,
and deformed gauge/coordinate similarity reductions.

## Main declarations

* `ODE.analyticWronskianMatrix`, `ODE.analyticWronskian`, `ODE.contDiffAt_analyticWronskian`,
  `ODE.hasDerivAt_analyticWronskian`, `ODE.deriv_analyticWronskian`,
  `ODE.analyticWronskian_mul_left`, `ODE.analyticWronskian_comp`,
  `ODE.analyticWronskian_pair_wronskian` (Sylvester–Jacobi).
* `ODE.schrodingerOp`, `ODE.darbouxPotential`, `ODE.darbouxTransform`, `ODE.crumPotential`,
  `ODE.crumTransform`, `ODE.deriv_deriv_log_abs` (+ `_mul`, `_div`),
  `ODE.analyticWronskian_cons_eq_mul_darbouxTransform`, `ODE.schrodingerOp_darbouxTransform`,
  `ODE.schrodingerOp_crumTransform`, `ODE.not_eqOn_zero_analyticWronskian_of_distinct_energies`.
* `ODE.inv_mul_schrodingerOp_div_comp`, `ODE.schrodingerOp_gauge_div_comp_eq`.
* `ODE.freeParticle_exp_darboux_witness`, `ODE.freeParticle_cosh_poschlTeller_witness`,
  `ODE.analyticWronskian_dependent_zero_witness`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Matrix Topology

namespace ODE

/-! ### 1. Analytic Wronskian Matrices and Determinants -/

/-- The `m × m` analytic Wronskian matrix of `f` at `x`, with `(i, j)` entry `f_j^(i)(x)`. -/
noncomputable def analyticWronskianMatrix {m : ℕ} (f : Fin m → ℝ → ℝ) (x : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ deriv^[i.val] (f j) x

/-- Definitional formula for `ODE.analyticWronskianMatrix`. -/
theorem analyticWronskianMatrix_def {m : ℕ} (f : Fin m → ℝ → ℝ) (x : ℝ) :
    analyticWronskianMatrix f x = Matrix.of fun i j ↦ deriv^[i.val] (f j) x := rfl

@[simp, grind =]
theorem analyticWronskianMatrix_apply {m : ℕ} (f : Fin m → ℝ → ℝ) (x : ℝ)
    (i j : Fin m) : analyticWronskianMatrix f x i j = deriv^[i.val] (f j) x := rfl

/-- The analytic Wronskian `W(f)(x) = det (analyticWronskianMatrix f x)`. -/
noncomputable def analyticWronskian {m : ℕ} (f : Fin m → ℝ → ℝ) (x : ℝ) : ℝ :=
  (analyticWronskianMatrix f x).det

/-- Definitional formula for `ODE.analyticWronskian`. -/
theorem analyticWronskian_def {m : ℕ} (f : Fin m → ℝ → ℝ) (x : ℝ) :
    analyticWronskian f x = (analyticWronskianMatrix f x).det := rfl

@[simp, grind =]
theorem analyticWronskian_zero (f : Fin 0 → ℝ → ℝ) (x : ℝ) :
    analyticWronskian f x = 1 := by simp [analyticWronskian_def]

@[simp, grind =]
theorem analyticWronskian_one (f : Fin 1 → ℝ → ℝ) (x : ℝ) :
    analyticWronskian f x = f 0 x := by simp [analyticWronskian_def]

/-- Explicit `2 × 2` formula for the analytic Wronskian of `f : Fin 2 → ℝ → ℝ`. -/
theorem analyticWronskian_two (f : Fin 2 → ℝ → ℝ) (x : ℝ) :
    analyticWronskian f x = f 0 x * deriv (f 1) x - deriv (f 0) x * f 1 x := by
  simp [analyticWronskian_def, Matrix.det_fin_two]; ring

/-- Explicit `2 × 2` formula for the analytic Wronskian of the pair `![f₀, f₁]`. -/
theorem analyticWronskian_pair (f₀ f₁ : ℝ → ℝ) (x : ℝ) :
    analyticWronskian ![f₀, f₁] x = f₀ x * deriv f₁ x - deriv f₀ x * f₁ x := by
  simpa using analyticWronskian_two ![f₀, f₁] x

private lemma iterate_deriv_eventuallyEq {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    ∀ k : ℕ, deriv^[k] f =ᶠ[𝓝 x] deriv^[k] g
  | 0 => h
  | k + 1 => by
      simpa only [Function.iterate_succ_apply'] using (iterate_deriv_eventuallyEq h k).deriv

/-- Germ invariance of `ODE.analyticWronskianMatrix` under local equality `=ᶠ[𝓝 x]`. -/
theorem analyticWronskianMatrix_congr {m : ℕ} {f g : Fin m → ℝ → ℝ} {x : ℝ}
    (h : ∀ j, f j =ᶠ[𝓝 x] g j) :
    analyticWronskianMatrix f x = analyticWronskianMatrix g x := by
  ext i j; exact (iterate_deriv_eventuallyEq (h j) i.val).eq_of_nhds

/-- Germ invariance of `ODE.analyticWronskian` under local equality `=ᶠ[𝓝 x]`. -/
theorem analyticWronskian_congr {m : ℕ} {f g : Fin m → ℝ → ℝ} {x : ℝ}
    (h : ∀ j, f j =ᶠ[𝓝 x] g j) : analyticWronskian f x = analyticWronskian g x := by
  simp only [analyticWronskian_def, analyticWronskianMatrix_congr h]

/-- Local equality of analytic Wronskians on a neighborhood when all entries agree locally. -/
theorem analyticWronskian_eventuallyEq {m : ℕ} {f g : Fin m → ℝ → ℝ} {x : ℝ}
    (h : ∀ j, f j =ᶠ[𝓝 x] g j) : analyticWronskian f =ᶠ[𝓝 x] analyticWronskian g :=
  (Filter.eventually_all.mpr fun j ↦ (h j).eventuallyEq_nhds).mono
    fun _ ↦ analyticWronskian_congr

private lemma contDiffAt_of_le_nat {m n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (h : m ≤ n) : ContDiffAt ℝ m f x :=
  hf.of_le (by exact_mod_cast h)

private lemma contDiffAt_iterate_deriv :
    ∀ (k : ℕ) {n : ℕ} {f : ℝ → ℝ} {x : ℝ},
      ContDiffAt ℝ (n + k : ℕ) f x → ContDiffAt ℝ n (deriv^[k] f) x
  | 0, _, _, _, hf => hf
  | k + 1, n, f, x, hf => by
    have hk := contDiffAt_iterate_deriv k (n := n + 1) (contDiffAt_of_le_nat hf (by omega))
    simpa only [Function.iterate_succ_apply'] using hk.derivWithin (m := (n : ℕ∞ω)) (by simp)

private lemma hasDerivAt_iterate_deriv {k n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hk : 1 + k ≤ n) (hf : ContDiffAt ℝ n f x) :
    HasDerivAt (deriv^[k] f) (deriv^[k + 1] f x) x := by
  have hd := (contDiffAt_iterate_deriv k (contDiffAt_of_le_nat hf hk)).differentiableAt (by simp)
  simpa only [Function.iterate_succ_apply'] using hd.hasDerivAt

private lemma hasDerivAt_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt f (deriv f x) x := (hf.differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_deriv_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt

private lemma eventually_differentiableAt_of_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
  (hf.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by norm_num)

private lemma contDiffAt_snoc {m n : ℕ} {ψ : Fin m → ℝ → ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hψ : ∀ i, ContDiffAt ℝ n (ψ i) x) (hf : ContDiffAt ℝ n f x) (i : Fin (m + 1)) :
    ContDiffAt ℝ n (Fin.snoc (α := fun _ ↦ ℝ → ℝ) ψ f i) x := by
  by_cases hi : i = Fin.last m
  · subst hi; simpa using hf
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi; simpa using hψ j

/-- Smoothness of `ODE.analyticWronskian`: `C^(n + (m - 1))` entries yield a `C^n` Wronskian. -/
theorem contDiffAt_analyticWronskian {m n : ℕ} {f : Fin m → ℝ → ℝ} {x : ℝ}
    (hf : ∀ j, ContDiffAt ℝ (n + (m - 1) : ℕ) (f j) x) :
    ContDiffAt ℝ n (analyticWronskian f) x := by
  have hdet : analyticWronskian f = fun t ↦ ∑ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, deriv^[(σ i).val] (f i) t := by
    ext t; simp [analyticWronskian_def, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦
    contDiffAt_iterate_deriv (σ i).val (contDiffAt_of_le_nat (hf i) (by omega)))

/-! ### 2. Row-Derivative Formula, Scaling, Chain Rule, and Sylvester–Jacobi Identity -/

private lemma hasDerivAt_det_matrix {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {M' : Matrix (Fin m) (Fin m) ℝ} {x : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) x) :
    HasDerivAt (fun t ↦ (M t).det) (∑ r : Fin m, ((M x).updateRow r (M' r)).det) x := by
  have hdet : (fun t ↦ (M t).det) = fun t ↦
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, M t i (σ i) := by
    ext t; rw [← Matrix.det_transpose, Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine (HasDerivAt.fun_sum fun σ _ ↦ by
    simpa only [smul_eq_mul] using (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i t ↦ M t i (σ i)) fun i _ ↦ hM i (σ i)).const_mul
      (Equiv.Perm.sign σ : ℝ)).congr_deriv ?_
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Matrix.det_transpose, Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]; congr 1
  rw [mul_comm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  exact congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun _ hi ↦ by
    simp [Matrix.updateRow_ne (Finset.ne_of_mem_erase hi)])

/-- Row-derivative formula: differentiating `W(f)` replaces the last row by `(m + 1)`-st derivs. -/
theorem hasDerivAt_analyticWronskian {m : ℕ} {f : Fin (m + 1) → ℝ → ℝ} {x : ℝ}
    (hf : ∀ j, ContDiffAt ℝ (m + 1 : ℕ) (f j) x) :
    HasDerivAt (analyticWronskian f)
      (((analyticWronskianMatrix f x).updateRow (Fin.last m)
        (fun j ↦ deriv^[m + 1] (f j) x)).det) x := by
  refine (hasDerivAt_det_matrix (M := analyticWronskianMatrix f)
    (M' := Matrix.of fun i j ↦ deriv^[i.val + 1] (f j) x) fun i j ↦
    hasDerivAt_iterate_deriv (by omega) (hf j)).congr_deriv ?_
  refine Finset.sum_eq_single (Fin.last m) (fun r _ hr ↦ ?_) (by simp)
  let r' : Fin (m + 1) := ⟨r.val + 1, by have := Fin.val_ne_of_ne hr; simp at this; omega⟩
  have hne : r ≠ r' := fun h ↦ by have := congrArg Fin.val h; dsimp [r'] at this; omega
  exact Matrix.det_zero_of_row_eq hne (funext fun _ ↦ by
    simp [Matrix.updateRow_self, Matrix.updateRow_ne hne.symm, r'])

/-- Derivative of `ODE.analyticWronskian` at `x` for `m + 1` smooth functions. -/
theorem deriv_analyticWronskian {m : ℕ} {f : Fin (m + 1) → ℝ → ℝ} {x : ℝ}
    (hf : ∀ j, ContDiffAt ℝ (m + 1 : ℕ) (f j) x) :
    deriv (analyticWronskian f) x =
      ((analyticWronskianMatrix f x).updateRow (Fin.last m)
        (fun j ↦ deriv^[m + 1] (f j) x)).det :=
  (hasDerivAt_analyticWronskian hf).deriv

private lemma sum_fin_filter_eq_range {m : ℕ} (i : Fin m) (F : ℕ → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val ≤ i.val), F k.val =
      ∑ k ∈ Finset.range (i.val + 1), F k :=
  Finset.sum_nbij (fun k : Fin m ↦ k.val)
    (fun _ hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2))
    (fun _ _ _ _ ↦ Fin.ext)
    (fun k hk ↦ by
      have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact ⟨⟨k, lt_of_le_of_lt hk' i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Common-factor scaling**: `W(g · f_j)(x) = g(x)^m · W(f)(x)` for `C^m` functions. -/
theorem analyticWronskian_mul_left {m : ℕ} {g : ℝ → ℝ} {f : Fin m → ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ m g x) (hf : ∀ j, ContDiffAt ℝ m (f j) x) :
    analyticWronskian (fun j t ↦ g t * f j t) x = g x ^ m * analyticWronskian f x := by
  let L : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k ↦
    if k.val ≤ i.val then (i.val.choose k.val : ℝ) * deriv^[i.val - k.val] g x else 0
  have hmul : analyticWronskianMatrix (fun j t ↦ g t * f j t) x =
      L * analyticWronskianMatrix f x := by
    ext i j; simp only [analyticWronskianMatrix_apply, Matrix.mul_apply, Matrix.of_apply, L]
    have hleib := iteratedDeriv_fun_mul (n := i.val)
      (contDiffAt_of_le_nat (hf j) i.isLt.le) (contDiffAt_of_le_nat hg i.isLt.le)
    simp only [iteratedDeriv_eq_iterate] at hleib
    rw [show (fun t ↦ g t * f j t) = fun t ↦ f j t * g t from funext fun _ ↦ mul_comm _ _,
      hleib, ← sum_fin_filter_eq_range i, Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [analyticWronskian_def, hmul, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular L fun _ _ hik ↦
      ite_eq_right (not_le.mpr (OrderDual.toDual_lt_toDual.mp hik)),
    analyticWronskian_def]; simp [L]

private noncomputable def compDerivCoeff (η : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, 0, _ => 1
  | 0, _ + 1, _ | _ + 1, 0, _ => 0
  | i + 1, k + 1, t => deriv (compDerivCoeff η i (k + 1)) t + compDerivCoeff η i k t * deriv η t

private lemma compDerivCoeff_eq_zero_of_lt (η : ℝ → ℝ) :
    ∀ {i k : ℕ}, i < k → ∀ t, compDerivCoeff η i k t = 0
  | 0, 0, h, _ => (lt_irrefl 0 h).elim
  | 0, _ + 1, _, _ => rfl
  | _ + 1, 0, h, _ => (Nat.not_lt_zero _ h).elim
  | i + 1, k + 1, h, t => by
    have hik := Nat.lt_of_succ_lt_succ h
    simp [compDerivCoeff, show compDerivCoeff η i (k + 1) = fun _ ↦ 0 from
      funext (compDerivCoeff_eq_zero_of_lt η (Nat.lt_succ_of_lt hik)),
      compDerivCoeff_eq_zero_of_lt η hik t]

private lemma compDerivCoeff_diag (η : ℝ → ℝ) :
    ∀ (i : ℕ) (t : ℝ), compDerivCoeff η i i t = (deriv η t) ^ i
  | 0, _ => by simp [compDerivCoeff]
  | i + 1, t => by
    simp [compDerivCoeff, show compDerivCoeff η i (i + 1) = fun _ ↦ 0 from
      funext (compDerivCoeff_eq_zero_of_lt η (Nat.lt_succ_self i)),
      compDerivCoeff_diag η i t, pow_succ]

private lemma contDiffAt_compDerivCoeff {η : ℝ → ℝ} {x : ℝ} :
    ∀ (i k : ℕ) {n : ℕ}, i ≤ n → ContDiffAt ℝ n η x →
      ContDiffAt ℝ (n - i : ℕ) (compDerivCoeff η i k) x
  | 0, 0, _, _, _ | 0, _ + 1, _, _, _ | _ + 1, 0, _, _, _ => contDiffAt_const
  | i + 1, k + 1, n, hin, hη => by
    have hi := Nat.le_of_succ_le hin
    exact ((contDiffAt_compDerivCoeff i (k + 1) hi hη).derivWithin (by exact_mod_cast
      (by omega : (n - (i + 1)) + 1 ≤ n - i))).add ((contDiffAt_of_le_nat
      (contDiffAt_compDerivCoeff i k hi hη) (by omega)).mul (hη.derivWithin (by exact_mod_cast
      (by omega : (n - (i + 1)) + 1 ≤ n))))

private lemma iterate_deriv_comp_eq {η h : ℝ → ℝ} :
    ∀ (i : ℕ) {x : ℝ}, ContDiffAt ℝ i η x → ContDiffAt ℝ i h (η x) →
      deriv^[i] (fun t ↦ h (η t)) x =
        ∑ k ∈ Finset.range (i + 1), compDerivCoeff η i k x * deriv^[k] h (η x)
  | 0, _, _, _ => by simp [compDerivCoeff]
  | i + 1, x, hη, hh => by
    let c := compDerivCoeff η
    have hev : deriv^[i] (fun t ↦ h (η t)) =ᶠ[𝓝 x]
        fun t ↦ ∑ k ∈ Finset.range (i + 1), c i k t * deriv^[k] h (η t) :=
      ((contDiffAt_of_le_nat hη (Nat.le_succ i)).eventually (by simp) |>.and
        (hη.continuousAt.eventually
          ((contDiffAt_of_le_nat hh (Nat.le_succ i)).eventually (by simp)))).mono
        fun _ ⟨h1, h2⟩ ↦ iterate_deriv_comp_eq i h1 h2
    rw [Function.iterate_succ_apply', hev.deriv_eq]
    have hterm : ∀ k ∈ Finset.range (i + 1),
        HasDerivAt (fun t ↦ c i k t * deriv^[k] h (η t))
          (deriv (c i k) x * deriv^[k] h (η x) +
            c i k x * (deriv^[k + 1] h (η x) * deriv η x)) x := fun k hk ↦ by
      have hki := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hc := contDiffAt_compDerivCoeff i k (Nat.le_succ i) hη
      rw [show i + 1 - i = 1 by omega] at hc
      exact (hc.differentiableAt (by simp)).hasDerivAt.fun_mul
        ((hasDerivAt_iterate_deriv (k := k) (by omega) hh).comp x
          (hη.differentiableAt (by simp)).hasDerivAt)
    rw [(HasDerivAt.fun_sum hterm).deriv, Finset.sum_add_distrib,
      Finset.sum_range_succ' (fun k ↦ deriv (c i k) x * deriv^[k] h (η x)),
      Finset.sum_range_succ' (fun k ↦ c (i + 1) k x * deriv^[k] h (η x)),
      Finset.sum_range_succ (fun k ↦ c i k x * (deriv^[k + 1] h (η x) * deriv η x)),
      Finset.sum_range_succ (fun k ↦ c (i + 1) (k + 1) x * deriv^[k + 1] h (η x))]
    simp only [show deriv (c i 0) x = 0 by cases i <;> simp [c, compDerivCoeff], zero_mul,
      add_zero, c, compDerivCoeff, show compDerivCoeff η i (i + 1) = fun _ ↦ 0 from
        funext (compDerivCoeff_eq_zero_of_lt η (Nat.lt_succ_self i)), deriv_const']
    rw [← add_assoc, ← Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)

/-- **Coordinate-change chain rule**: `W(f_j ∘ η)(x) = η'(x)^(m(m-1)/2) · W(f)(η(x))`. -/
theorem analyticWronskian_comp {m : ℕ} {η : ℝ → ℝ} {f : Fin m → ℝ → ℝ} {x : ℝ}
    (hη : ContDiffAt ℝ m η x) (hf : ∀ j, ContDiffAt ℝ m (f j) (η x)) :
    analyticWronskian (fun j t ↦ f j (η t)) x =
      (deriv η x) ^ (m * (m - 1) / 2) * analyticWronskian f (η x) := by
  let L : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k ↦ compDerivCoeff η i.val k.val x
  have hmul : analyticWronskianMatrix (fun j t ↦ f j (η t)) x =
      L * analyticWronskianMatrix f (η x) := by
    ext i j; simp only [analyticWronskianMatrix_apply, Matrix.mul_apply, Matrix.of_apply, L]
    rw [iterate_deriv_comp_eq i.val (contDiffAt_of_le_nat hη i.isLt.le)
      (contDiffAt_of_le_nat (hf j) i.isLt.le), ← sum_fin_filter_eq_range i]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ by
      have hlt : i.val < k.val := Nat.lt_of_not_ge (by simpa using hk)
      simp [compDerivCoeff_eq_zero_of_lt η hlt x]
  have hsum : ∑ i : Fin m, i.val = m * (m - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) m]; exact Finset.sum_range_id m
  rw [analyticWronskian_def, hmul, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular L fun _ _ hik ↦
      compDerivCoeff_eq_zero_of_lt η (OrderDual.toDual_lt_toDual.mp hik) x,
    analyticWronskian_def]
  simp only [L, Matrix.of_apply, compDerivCoeff_diag, Finset.prod_pow_eq_pow_sum, hsum]

private lemma det_adjugate_block_eq {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) R) :
    (A.adjugate.toBlocks₂₂).det = (A.toBlocks₁₁).det * A.det := by
  let P : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) (Polynomial R) := Matrix.charmatrix (-A)
  have hmul_det : P.det * (P.adjugate.toBlocks₂₂).det = (P.toBlocks₁₁).det * P.det ^ 2 := by
    let B := P.adjugate
    let C := Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) _) B.toBlocks₁₂ 0 B.toBlocks₂₂
    have hblk : P * B = P.det • 1 := Matrix.mul_adjugate P
    conv_lhs at hblk =>
      rw [← Matrix.fromBlocks_toBlocks B, ← Matrix.fromBlocks_toBlocks P,
        Matrix.fromBlocks_multiply]
    have h12 : P.toBlocks₁₁ * B.toBlocks₁₂ + P.toBlocks₁₂ * B.toBlocks₂₂ = 0 :=
      Matrix.ext fun i j ↦ by
        simpa [Matrix.one_apply] using congrFun (congrFun hblk (Sum.inl i)) (Sum.inr j)
    have h22 : P.toBlocks₂₁ * B.toBlocks₁₂ + P.toBlocks₂₂ * B.toBlocks₂₂ =
        P.det • (1 : Matrix (Fin 2) (Fin 2) _) := Matrix.ext fun i j ↦ by
      simpa [Matrix.one_apply] using congrFun (congrFun hblk (Sum.inr i)) (Sum.inr j)
    have hAC : P * C = Matrix.fromBlocks P.toBlocks₁₁ 0 P.toBlocks₂₁
        (P.det • (1 : Matrix (Fin 2) (Fin 2) _)) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks P]
      simp [C, Matrix.fromBlocks_multiply, h12, h22]
    have hdetAC : (P * C).det = (P.toBlocks₁₁).det * P.det ^ 2 := by
      rw [hAC, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one]; simp
    rwa [Matrix.det_mul, show C.det = (B.toBlocks₂₂).det by simp [C]] at hdetAC
  have hP' : (P.adjugate.toBlocks₂₂).det = (P.toBlocks₁₁).det * P.det :=
    (show IsRegular P.det by simpa [Matrix.charpoly, P] using
      (Matrix.charpoly_monic (-A)).isRegular).left
      (by simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul_det)
  let ev : Polynomial R →+* R := Polynomial.evalRingHom 0
  have hevP : P.map ev = A := Matrix.ext fun i j ↦ by
    simp only [P, Matrix.map_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
      Matrix.neg_apply, ev, Polynomial.coe_evalRingHom]; split_ifs <;> simp
  have hmap := congrArg ev hP'
  rw [RingHom.map_mul, RingHom.map_det, RingHom.map_det, RingHom.map_det] at hmap
  have h1 : P.adjugate.toBlocks₂₂.map ev = (P.map ev).adjugate.toBlocks₂₂ :=
    Matrix.ext fun i j ↦ by
      simpa [Matrix.toBlocks₂₂, Matrix.submatrix_apply] using
        congrFun (congrFun (RingHom.map_adjugate ev P) (Sum.inr i)) (Sum.inr j)
  change (P.adjugate.toBlocks₂₂.map ev).det =
    (P.toBlocks₁₁.map ev).det * (P.map ev).det at hmap
  rwa [h1, show P.toBlocks₁₁.map ev = (P.map ev).toBlocks₁₁ from rfl, hevP] at hmap

private lemma desnanot_jacobi_fin {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    let q := (Fin.last (m + 1)).succAbove; let p := (Fin.castSucc (Fin.last m)).succAbove
    (A.submatrix q q).det * (A.submatrix p p).det - (A.submatrix p q).det * (A.submatrix q p).det =
      (A.submatrix (Fin.castLE (Nat.le_add_right m 2))
        (Fin.castLE (Nat.le_add_right m 2))).det * A.det := by
  let e : Fin m ⊕ Fin 2 ≃ Fin (m + 2) := finSumFinEquiv
  have h := det_adjugate_block_eq (A.submatrix e e)
  have h11 : (A.submatrix e e).toBlocks₁₁ =
      A.submatrix (Fin.castLE (Nat.le_add_right m 2)) (Fin.castLE (Nat.le_add_right m 2)) :=
    Matrix.ext fun i j ↦ by
      simp [Matrix.toBlocks₁₁, e, finSumFinEquiv_apply_left, Fin.castAdd]
  rw [h11, Matrix.det_submatrix_equiv_self e A] at h
  rw [← h, Matrix.adjugate_submatrix_equiv_self e A, Matrix.det_fin_two]
  simp only [Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply,
    show e (Sum.inr 0) = Fin.castSucc (Fin.last m) from Fin.ext (by simp [e]),
    show e (Sum.inr 1) = Fin.last (m + 1) from Fin.ext (by simp [e]),
    Matrix.adjugate_fin_succ_eq_det_submatrix A, Fin.val_castSucc, Fin.val_last,
    show m + m = 2 * m by omega, show m + 1 + (m + 1) = 2 * (m + 1) by omega,
    show m + 1 + m = 2 * m + 1 by omega, show m + (m + 1) = 2 * m + 1 by omega,
    Even.neg_one_pow (even_two_mul _), Odd.neg_one_pow ⟨m, rfl⟩]; ring

/-- **Sylvester–Jacobi `2 × 2` Wronskian identity**: for `C^(m + 1)` functions at `x`,
`W(W(ψ, f), W(ψ, g))(x) = W(ψ)(x) · W(ψ, f, g)(x)`. -/
theorem analyticWronskian_pair_wronskian {m : ℕ} {ψ : Fin m → ℝ → ℝ} {f g : ℝ → ℝ}
    {x : ℝ} (hψ : ∀ i, ContDiffAt ℝ (m + 1 : ℕ) (ψ i) x)
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f x) (hg : ContDiffAt ℝ (m + 1 : ℕ) g x) :
    analyticWronskian
      ![fun t ↦ analyticWronskian (Fin.snoc ψ f) t,
        fun t ↦ analyticWronskian (Fin.snoc ψ g) t] x =
      analyticWronskian ψ x * analyticWronskian (Fin.snoc (Fin.snoc ψ f) g) x := by
  let ψf : Fin (m + 1) → ℝ → ℝ := Fin.snoc ψ f
  let ψg : Fin (m + 1) → ℝ → ℝ := Fin.snoc ψ g
  let ψfg : Fin (m + 2) → ℝ → ℝ := Fin.snoc ψf g
  rw [analyticWronskian_pair, deriv_analyticWronskian (contDiffAt_snoc hψ hf),
    deriv_analyticWronskian (contDiffAt_snoc hψ hg)]
  let A := analyticWronskianMatrix ψfg x; have hDJ := desnanot_jacobi_fin A
  let q := (Fin.last (m + 1)).succAbove; let p := (Fin.castSucc (Fin.last m)).succAbove
  have hcol_g : ∀ j : Fin (m + 1), ψfg (p j) = ψg j := fun j ↦ by
    by_cases hj : j = Fin.last m
    · subst hj; simp [p, ψfg, ψg]
    · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj; simp [p, ψfg, ψf, ψg, Fin.succAbove]
  have hupd : ∀ (u : Fin (m + 1) → ℝ → ℝ) (col : Fin (m + 1) → Fin (m + 2)),
      (∀ j, ψfg (col j) = u j) → A.submatrix p col =
        (analyticWronskianMatrix u x).updateRow (Fin.last m)
          (fun j ↦ deriv^[m + 1] (u j) x) := fun u col hcol ↦ by
    ext i j; simp only [A, Matrix.submatrix_apply, analyticWronskianMatrix_apply, hcol]
    by_cases hi : i = Fin.last m
    · subst hi; simp [p]
    · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      simp [p, Fin.succAbove, Fin.castSucc_ne_last k, Matrix.updateRow_ne]
  have h_top : A.submatrix (Fin.castLE (Nat.le_add_right m 2))
      (Fin.castLE (Nat.le_add_right m 2)) = analyticWronskianMatrix ψ x := by
    ext i j; simp [A, ψfg, ψf, show (Fin.castLE (Nat.le_add_right m 2) j : Fin (m + 2)) =
      j.castSucc.castSucc from Fin.ext (by simp)]
  dsimp only at hDJ
  rw [show (Fin.last (m + 1)).succAbove = q from rfl,
    show (Fin.castSucc (Fin.last m)).succAbove = p from rfl,
    show A.submatrix q q = analyticWronskianMatrix ψf x by ext i j; simp [A, q, ψfg],
    show A.submatrix q p = analyticWronskianMatrix ψg x by ext i j; simp [A, q, hcol_g],
    hupd ψf q (fun _ ↦ by simp [q, ψfg]), hupd ψg p hcol_g, h_top] at hDJ
  simpa only [analyticWronskian_def, A, ψfg, ψf, ψg] using hDJ

/-! ### 3. Real 1D Schrödinger Operator and Iterated Darboux–Crum Transformations -/

/-- The real 1D **Schrödinger differential operator** `H φ(x) = -φ''(x) + U(x) φ(x)`. -/
noncomputable def schrodingerOp (U φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv φ) x + U x * φ x

/-- Definitional formula for `ODE.schrodingerOp`. -/
theorem schrodingerOp_def (U φ : ℝ → ℝ) (x : ℝ) :
    schrodingerOp U φ x = -deriv (deriv φ) x + U x * φ x := rfl

@[simp, grind =]
theorem schrodingerOp_apply (U φ : ℝ → ℝ) (x : ℝ) :
    schrodingerOp U φ x = -deriv (deriv φ) x + U x * φ x := rfl

theorem schrodingerOp_zero (U : ℝ → ℝ) (x : ℝ) : schrodingerOp U 0 x = 0 := by simp

/-- Germ invariance of `ODE.schrodingerOp` under pointwise `U` and local `φ` equality. -/
theorem schrodingerOp_congr {U₁ U₂ φ₁ φ₂ : ℝ → ℝ} {x : ℝ}
    (hU : U₁ x = U₂ x) (hφ : φ₁ =ᶠ[𝓝 x] φ₂) :
    schrodingerOp U₁ φ₁ x = schrodingerOp U₂ φ₂ x := by
  simp [hU, hφ.eq_of_nhds, hφ.deriv.deriv_eq]

/-- Additivity of `ODE.schrodingerOp` on `C^2` functions at `x`. -/
theorem schrodingerOp_add {U φ ψ : ℝ → ℝ} {x : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ x) :
    schrodingerOp U (fun t ↦ φ t + ψ t) x = schrodingerOp U φ x + schrodingerOp U ψ x := by
  have hev : deriv (fun t ↦ φ t + ψ t) =ᶠ[𝓝 x] fun t ↦ deriv φ t + deriv ψ t :=
    ((eventually_differentiableAt_of_two hφ).and (eventually_differentiableAt_of_two hψ)).mono
      fun _ ⟨h1, h2⟩ ↦ deriv_fun_add h1 h2
  rw [schrodingerOp_def, hev.deriv_eq, deriv_fun_add (hasDerivAt_deriv_of_two hφ).differentiableAt
    (hasDerivAt_deriv_of_two hψ).differentiableAt, schrodingerOp_def, schrodingerOp_def]; ring

/-- Scalar homogeneity of `ODE.schrodingerOp`. -/
theorem schrodingerOp_smul (U : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    schrodingerOp U (fun t ↦ c * φ t) x = c * schrodingerOp U φ x := by
  rw [schrodingerOp_def, show deriv (fun t ↦ c * φ t) = fun t ↦ c * deriv φ t from
    funext fun _ ↦ deriv_const_mul_field c, deriv_const_mul_field, schrodingerOp_def]; ring

/-- Negation equivariance of `ODE.schrodingerOp`. -/
theorem schrodingerOp_neg (U φ : ℝ → ℝ) (x : ℝ) :
    schrodingerOp U (fun t ↦ -φ t) x = -schrodingerOp U φ x := by
  simpa using schrodingerOp_smul U (-1) φ x

/-- Second logarithmic derivative `(log |f|)''(x) = (f''(x) f(x) - f'(x)^2) / f(x)^2`. -/
theorem deriv_deriv_log_abs {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hx : f x ≠ 0) :
    deriv (deriv (fun t ↦ Real.log |f t|)) x =
      (deriv (deriv f) x * f x - (deriv f x) ^ 2) / (f x) ^ 2 := by
  have hev : deriv (fun t ↦ Real.log |f t|) =ᶠ[𝓝 x] fun t ↦ deriv f t / f t :=
    ((eventually_differentiableAt_of_two hf).and (hf.continuousAt.eventually_ne hx)).mono
      fun _ ⟨hd, hne⟩ ↦ by
        rw [show (fun t ↦ Real.log |f t|) = fun t ↦ Real.log (f t) from
          funext fun _ ↦ Real.log_abs _]; exact (hd.hasDerivAt.log hne).deriv
  rw [hev.deriv_eq, ((hasDerivAt_deriv_of_two hf).fun_div (hasDerivAt_of_two hf) hx).deriv]; ring

/-- Additivity of `(log |·|)''` under products of nonvanishing `C^2` functions. -/
theorem deriv_deriv_log_abs_mul {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hfx : f x ≠ 0) (hgx : g x ≠ 0) :
    deriv (deriv (fun t ↦ Real.log |f t * g t|)) x =
      deriv (deriv (fun t ↦ Real.log |f t|)) x + deriv (deriv (fun t ↦ Real.log |g t|)) x := by
  have hev : deriv (fun t ↦ f t * g t) =ᶠ[𝓝 x] fun t ↦ deriv f t * g t + f t * deriv g t :=
    ((eventually_differentiableAt_of_two hf).and (eventually_differentiableAt_of_two hg)).mono
      fun _ ⟨h1, h2⟩ ↦ deriv_fun_mul h1 h2
  rw [deriv_deriv_log_abs (hf.mul hg) (mul_ne_zero hfx hgx),
    ((hasDerivAt_of_two hf).fun_mul (hasDerivAt_of_two hg)).deriv, hev.deriv_eq,
    (((hasDerivAt_deriv_of_two hf).fun_mul (hasDerivAt_of_two hg)).fun_add
      ((hasDerivAt_of_two hf).fun_mul (hasDerivAt_deriv_of_two hg))).deriv,
    deriv_deriv_log_abs hf hfx, deriv_deriv_log_abs hg hgx]; field_simp; ring

/-- Subtractivity of `(log |·|)''` under quotients of nonvanishing `C^2` functions. -/
theorem deriv_deriv_log_abs_div {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hfx : f x ≠ 0) (hgx : g x ≠ 0) :
    deriv (deriv (fun t ↦ Real.log |f t / g t|)) x =
      deriv (deriv (fun t ↦ Real.log |f t|)) x - deriv (deriv (fun t ↦ Real.log |g t|)) x := by
  have h1 := deriv_deriv_log_abs_mul (hf.div hg hgx) hg (div_ne_zero hfx hgx) hgx
  have hev : (fun t ↦ Real.log |(f / g) t * g t|) =ᶠ[𝓝 x] fun t ↦ Real.log |f t| :=
    (hg.continuousAt.eventually_ne hgx).mono fun _ ht ↦ by simp [div_mul_cancel₀ _ ht]
  rw [hev.deriv.deriv_eq] at h1; simpa only [Pi.div_apply] using eq_sub_of_add_eq h1.symm

/-- The **single-step Darboux potential** `U(x) - 2 (log |φ₀|)''(x)`. -/
noncomputable def darbouxPotential (U φ₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  U x - 2 * deriv (deriv (fun t ↦ Real.log |φ₀ t|)) x

/-- Definitional formula for `ODE.darbouxPotential`. -/
theorem darbouxPotential_def (U φ₀ : ℝ → ℝ) (x : ℝ) :
    darbouxPotential U φ₀ x = U x - 2 * deriv (deriv (fun t ↦ Real.log |φ₀ t|)) x := rfl

/-- The **single-step Darboux transform** `W(φ₀, φ)(x) / φ₀(x)`. -/
noncomputable def darbouxTransform (φ₀ φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  analyticWronskian ![φ₀, φ] x / φ₀ x

/-- Definitional formula for `ODE.darbouxTransform`. -/
theorem darbouxTransform_def (φ₀ φ : ℝ → ℝ) (x : ℝ) :
    darbouxTransform φ₀ φ x = analyticWronskian ![φ₀, φ] x / φ₀ x := rfl

/-- Logarithmic-derivative form of `ODE.darbouxTransform` where `φ₀ x ≠ 0`. -/
theorem darbouxTransform_eq_sub {φ₀ φ : ℝ → ℝ} {x : ℝ} (h0 : φ₀ x ≠ 0) :
    darbouxTransform φ₀ φ x = deriv φ x - (deriv φ₀ x / φ₀ x) * φ x := by
  rw [darbouxTransform_def, analyticWronskian_pair]; field_simp

/-- The **iterated `m`-step Crum potential** `U(x) - 2 (log |W(ψ)|)''(x)`. -/
noncomputable def crumPotential {m : ℕ} (U : ℝ → ℝ) (ψ : Fin m → ℝ → ℝ) (x : ℝ) :
    ℝ := U x - 2 * deriv (deriv (fun t ↦ Real.log |analyticWronskian ψ t|)) x

/-- Definitional formula for `ODE.crumPotential`. -/
theorem crumPotential_def {m : ℕ} (U : ℝ → ℝ) (ψ : Fin m → ℝ → ℝ) (x : ℝ) :
    crumPotential U ψ x =
      U x - 2 * deriv (deriv (fun t ↦ Real.log |analyticWronskian ψ t|)) x := rfl

@[simp]
theorem crumPotential_zero (U : ℝ → ℝ) (ψ : Fin 0 → ℝ → ℝ) (x : ℝ) :
    crumPotential U ψ x = U x := by simp [crumPotential_def]

/-- For a single seed `![φ₀]`, `ODE.crumPotential` reduces to `ODE.darbouxPotential`. -/
theorem crumPotential_one (U φ₀ : ℝ → ℝ) (x : ℝ) :
    crumPotential U ![φ₀] x = darbouxPotential U φ₀ x := by
  simp [crumPotential_def, darbouxPotential_def]

/-- The **iterated `m`-step Crum transform** `W(ψ, φ)(x) / W(ψ)(x)`. -/
noncomputable def crumTransform {m : ℕ} (ψ : Fin m → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    ℝ := analyticWronskian (Fin.snoc ψ φ) x / analyticWronskian ψ x

/-- Definitional formula for `ODE.crumTransform`. -/
theorem crumTransform_def {m : ℕ} (ψ : Fin m → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    crumTransform ψ φ x = analyticWronskian (Fin.snoc ψ φ) x / analyticWronskian ψ x := rfl

@[simp]
theorem crumTransform_zero (ψ : Fin 0 → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    crumTransform ψ φ x = φ x := by
  simp [crumTransform_def, show Fin.snoc (α := fun _ ↦ ℝ → ℝ) ψ φ 0 = φ by
    simpa using Fin.snoc_last (α := fun _ ↦ ℝ → ℝ) φ ψ]

/-- For a single seed `![φ₀]`, `ODE.crumTransform` reduces to `ODE.darbouxTransform`. -/
theorem crumTransform_one (φ₀ φ : ℝ → ℝ) (x : ℝ) :
    crumTransform ![φ₀] φ x = darbouxTransform φ₀ φ x := by
  have hsn : Fin.snoc (α := fun _ ↦ ℝ → ℝ) ![φ₀] φ = ![φ₀, φ] := by
    ext i t; fin_cases i <;> simp
  simp [crumTransform_def, darbouxTransform_def, hsn]

/-- **Darboux Wronskian reduction**: factoring a nonvanishing `φ₀` out of `Fin.cons φ₀ ψ`
gives `W(φ₀, ψ_0, …, ψ_{m-1})(x) = φ₀(x) · W(darbouxTransform φ₀ (ψ_i))(x)`. -/
theorem analyticWronskian_cons_eq_mul_darbouxTransform {m : ℕ} {φ₀ : ℝ → ℝ}
    {ψ : Fin m → ℝ → ℝ} {x : ℝ} (h0 : φ₀ x ≠ 0)
    (hφ₀ : ContDiffAt ℝ (m + 1 : ℕ) φ₀ x)
    (hψ : ∀ j, ContDiffAt ℝ (m + 1 : ℕ) (ψ j) x) :
    analyticWronskian (Fin.cons φ₀ ψ) x =
      φ₀ x * analyticWronskian (fun j ↦ darbouxTransform φ₀ (ψ j)) x := by
  let u : Fin m → ℝ → ℝ := fun j t ↦ ψ j t / φ₀ t
  let v : Fin (m + 1) → ℝ → ℝ := Fin.cons (fun _ ↦ 1) u
  have hcongr : analyticWronskian (Fin.cons φ₀ ψ) x =
      analyticWronskian (fun j t ↦ φ₀ t * v j t) x :=
    analyticWronskian_congr (Fin.cases (EventuallyEq.of_eq (funext fun _ ↦ by simp [v])) fun j ↦
      (hφ₀.continuousAt.eventually_ne h0).mono fun _ ht ↦ by
        simp [v, u, mul_div_cancel₀ _ ht])
  have h1 : analyticWronskian v x = analyticWronskian (fun j ↦ deriv (u j)) x := by
    rw [analyticWronskian_def, Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, analyticWronskianMatrix_apply,
        Function.iterate_zero, id_eq, analyticWronskian_def, v, Fin.cons_zero]; congr 1
    · intro i _ hi; obtain ⟨_, rfl⟩ := Fin.exists_succ_eq.mpr hi
      have hz0 : ∀ n : ℕ, deriv^[n] (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := fun n ↦ by
        induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]
      simp [v, Function.iterate_succ_apply, hz0]
    · simp
  have hdiff : ∀ {f : ℝ → ℝ}, ContDiffAt ℝ (m + 1 : ℕ) f x →
      ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t := fun hf ↦
    ((contDiffAt_of_le_nat hf (Nat.succ_pos m)).eventually (by simp)).mono
      fun _ ht ↦ ht.differentiableAt (by simp)
  have hderiv_u : ∀ j : Fin m, deriv (u j) =ᶠ[𝓝 x]
      fun t ↦ (φ₀ t)⁻¹ * darbouxTransform φ₀ (ψ j) t := fun j ↦ by
    filter_upwards [hdiff hφ₀, hdiff (hψ j), hφ₀.continuousAt.eventually_ne h0]
      with t h0d hjd hnt
    rw [(hjd.hasDerivAt.fun_div h0d.hasDerivAt hnt).deriv, darbouxTransform_def,
      analyticWronskian_pair]; field_simp
  have hv_cd : ∀ j, ContDiffAt ℝ (m + 1 : ℕ) (v j) x :=
    Fin.cases contDiffAt_const fun j ↦ (hψ j).div hφ₀ h0
  have hinv_cd : ContDiffAt ℝ m (fun t ↦ (φ₀ t)⁻¹) x :=
    (contDiffAt_of_le_nat hφ₀ (by omega)).inv h0
  have hdt_cd : ∀ j, ContDiffAt ℝ m (darbouxTransform φ₀ (ψ j)) x := fun j ↦
    (contDiffAt_analyticWronskian fun l ↦ by
      fin_cases l <;> [exact contDiffAt_of_le_nat hφ₀ (by omega);
        exact contDiffAt_of_le_nat (hψ j) (by omega)]).div
      (contDiffAt_of_le_nat hφ₀ (by omega)) h0
  rw [hcongr, analyticWronskian_mul_left hφ₀ hv_cd, h1, analyticWronskian_congr hderiv_u,
    analyticWronskian_mul_left hinv_cd hdt_cd, pow_succ, inv_pow]; field_simp

/-- **Single-step Darboux isospectral theorem**: if `φ₀, φ` are `C^2` eigenfunctions of
`schrodingerOp U` near `x` with energies `E₀, E` and `φ₀ x ≠ 0`, `darbouxTransform φ₀ φ`
is an eigenfunction of `schrodingerOp (darbouxPotential U φ₀)` at `x` with energy `E`. -/
theorem schrodingerOp_darbouxTransform {U φ₀ φ : ℝ → ℝ} {E₀ E x : ℝ}
    (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (hφ : ContDiffAt ℝ 2 φ x) (h0 : φ₀ x ≠ 0)
    (heig₀ : schrodingerOp U φ₀ =ᶠ[𝓝 x] fun t ↦ E₀ * φ₀ t)
    (heig : schrodingerOp U φ =ᶠ[𝓝 x] fun t ↦ E * φ t) :
    schrodingerOp (darbouxPotential U φ₀) (darbouxTransform φ₀ φ) x =
      E * darbouxTransform φ₀ φ x := by
  let L : ℝ → ℝ := fun t ↦ deriv φ₀ t / φ₀ t
  let ψ : ℝ → ℝ := darbouxTransform φ₀ φ
  have hW_deriv : ∀ {t : ℝ}, ContDiffAt ℝ 2 φ₀ t → ContDiffAt ℝ 2 φ t →
      HasDerivAt (analyticWronskian ![φ₀, φ])
        (φ₀ t * deriv (deriv φ) t - deriv (deriv φ₀) t * φ t) t := fun h0t h1t ↦ by
    have hfn : analyticWronskian ![φ₀, φ] =
        fun s ↦ φ₀ s * deriv φ s - deriv φ₀ s * φ s := funext (analyticWronskian_pair φ₀ φ)
    rw [hfn]
    exact (((hasDerivAt_of_two h0t).fun_mul (hasDerivAt_deriv_of_two h1t)).fun_sub
      ((hasDerivAt_deriv_of_two h0t).fun_mul (hasDerivAt_of_two h1t))).congr_deriv (by ring)
  have hψ_deriv_ev : deriv ψ =ᶠ[𝓝 x] fun t ↦ (E₀ - E) * φ t - L t * ψ t := by
    filter_upwards [hφ₀.eventually (by simp), hφ.eventually (by simp),
      hφ₀.continuousAt.eventually_ne h0, heig₀, heig] with t h0t h1t hnt he0 he1
    have hd : HasDerivAt ψ _ t := (hW_deriv h0t h1t).fun_div (hasDerivAt_of_two h0t) hnt
    rw [hd.deriv]; simp only [schrodingerOp_def] at he0 he1
    simp only [ψ, darbouxTransform_def, L,
      show deriv (deriv φ₀) t = (U t - E₀) * φ₀ t by linarith,
      show deriv (deriv φ) t = (U t - E) * φ t by linarith]; field_simp; ring
  have hLd : HasDerivAt L
      ((deriv (deriv φ₀) x * φ₀ x - (deriv φ₀ x) ^ 2) / (φ₀ x) ^ 2) x :=
    ((hasDerivAt_deriv_of_two hφ₀).fun_div (hasDerivAt_of_two hφ₀) h0).congr_deriv (by ring)
  have hψd_x : HasDerivAt ψ ((E₀ - E) * φ x - L x * ψ x) x := by
    have hd : HasDerivAt ψ _ x := (hW_deriv hφ₀ hφ).fun_div (hasDerivAt_of_two hφ₀) h0
    have hv := hψ_deriv_ev.eq_of_nhds; rw [hd.deriv] at hv; exact hv ▸ hd
  have hψ2 := hψ_deriv_ev.deriv_eq.trans
    (((hasDerivAt_of_two hφ).const_mul (E₀ - E)).fun_sub (hLd.fun_mul hψd_x)).deriv
  have hd0 : deriv (deriv φ₀) x = (U x - E₀) * φ₀ x := by
    have := heig₀.eq_of_nhds; simp only [schrodingerOp_def] at this; linarith
  have hφ' : deriv φ x = ψ x + L x * φ x := by
    have := darbouxTransform_eq_sub (φ := φ) h0; change ψ x = deriv φ x - L x * φ x at this
    linarith
  rw [schrodingerOp_def, darbouxPotential_def, deriv_deriv_log_abs hφ₀ h0]
  change -deriv (deriv ψ) x + (U x - 2 *
    ((deriv (deriv φ₀) x * φ₀ x - (deriv φ₀ x) ^ 2) / (φ₀ x) ^ 2)) * ψ x = E * ψ x
  rw [hψ2, hφ', hd0]; simp only [L]; field_simp; ring

/-- **Iterated `m`-step Darboux–Crum isospectral theorem**: for `C^(m + 2)` eigenfunctions `ψ`
and `φ` of `schrodingerOp U` near `x` with nonzero prefix Wronskians `W(ψ_0, …, ψ_{k-1})(x)`
(`k ≤ m`), `crumTransform ψ φ` is an eigenfunction of `schrodingerOp (crumPotential U ψ)`. -/
theorem schrodingerOp_crumTransform :
    ∀ {m : ℕ} {U : ℝ → ℝ} {ψ : Fin m → ℝ → ℝ} {Eψ : Fin m → ℝ} {φ : ℝ → ℝ} {E x : ℝ},
      (∀ i, ContDiffAt ℝ (m + 2 : ℕ) (ψ i) x) → ContDiffAt ℝ (m + 2 : ℕ) φ x →
      (∀ i, schrodingerOp U (ψ i) =ᶠ[𝓝 x] fun t ↦ Eψ i * ψ i t) →
      (schrodingerOp U φ =ᶠ[𝓝 x] fun t ↦ E * φ t) →
      (∀ (k : ℕ) (hk : k ≤ m),
        analyticWronskian (fun i : Fin k ↦ ψ (Fin.castLE hk i)) x ≠ 0) →
      schrodingerOp (crumPotential U ψ) (crumTransform ψ φ) x = E * crumTransform ψ φ x
  | 0, U, ψ, _, φ, _, x, _, _, _, heig, _ => by
    rw [show crumTransform ψ φ = φ from funext fun t ↦ crumTransform_zero ψ φ t,
      schrodingerOp_congr (crumPotential_zero U ψ x) EventuallyEq.rfl]; exact heig.eq_of_nhds
  | m + 1, U, ψ, Eψ, φ, E, x, hψ, hφ, heigψ, heigφ, hW => by
    let ψ₀ : Fin m → ℝ → ℝ := fun i ↦ ψ i.castSucc
    let ψm : ℝ → ℝ := ψ (Fin.last m)
    have hsnoc_ψ : Fin.snoc ψ₀ ψm = ψ := by
      ext i t; refine Fin.lastCases (by simp [ψm]) (fun _ ↦ by simp [ψ₀]) i
    have hWm : analyticWronskian ψ₀ x ≠ 0 := by convert hW m (Nat.le_succ m); ext; rfl
    have hWm1 : analyticWronskian ψ x ≠ 0 := by simpa using hW (m + 1) le_rfl
    have hcd_ev : ∀ {g : ℝ → ℝ}, ContDiffAt ℝ (m + 1 + 2 : ℕ) g x →
        ∀ᶠ t in 𝓝 x, ContDiffAt ℝ (m + 2 : ℕ) g t := fun hg ↦
      (contDiffAt_of_le_nat hg (by omega)).eventually
        (fun h ↦ ENat.natCast_ne_top (m + 2) (WithTop.coe_injective h))
    have hψ_ev := Filter.eventually_all.mpr fun i ↦ hcd_ev (hψ i)
    have hW_init_ev : ∀ᶠ t in 𝓝 x, ∀ (k : ℕ) (hk : k ≤ m),
        analyticWronskian (fun i : Fin k ↦ ψ₀ (Fin.castLE hk i)) t ≠ 0 :=
      (Filter.eventually_all.mpr fun k : Fin (m + 1) ↦
        (contDiffAt_analyticWronskian (n := 0) fun _ ↦
          contDiffAt_of_le_nat (hψ _) (by omega)).continuousAt.eventually_ne
          (hW k.val (Nat.le_succ_of_le (Nat.lt_succ_iff.mp k.isLt)))).mono fun _ ht k hk ↦
        ht ⟨k, Nat.lt_succ_of_le hk⟩
    have heigψ_ev := Filter.eventually_all.mpr fun i ↦ (heigψ i).eventuallyEq_nhds
    let Uₘ := crumPotential U ψ₀; let φₘ := crumTransform ψ₀ ψm
    let χₘ := crumTransform ψ₀ φ
    have hstep_eig : ∀ {g : ℝ → ℝ} {Eg : ℝ},
        (∀ᶠ t in 𝓝 x, ContDiffAt ℝ (m + 2 : ℕ) g t) →
        (schrodingerOp U g =ᶠ[𝓝 x] fun t ↦ Eg * g t) →
        schrodingerOp Uₘ (crumTransform ψ₀ g) =ᶠ[𝓝 x]
          fun t ↦ Eg * crumTransform ψ₀ g t := fun hgev hegev ↦ by
      filter_upwards [hψ_ev, hgev, hW_init_ev, heigψ_ev, hegev.eventuallyEq_nhds]
        with t hψt hgt hWt het hegt
      exact schrodingerOp_crumTransform (fun i ↦ hψt i.castSucc) hgt
        (fun i ↦ het i.castSucc) hegt hWt
    have hW0 : ContDiffAt ℝ 2 (analyticWronskian ψ₀) x := contDiffAt_analyticWronskian (n := 2)
      fun i ↦ contDiffAt_of_le_nat (hψ i.castSucc) (by omega)
    have hW1 : ContDiffAt ℝ 2 (analyticWronskian ψ) x :=
      contDiffAt_analyticWronskian (n := 2) fun i ↦ contDiffAt_of_le_nat (hψ i) (by omega)
    have hW0φ : ContDiffAt ℝ 2 (analyticWronskian (Fin.snoc ψ₀ φ)) x :=
      contDiffAt_analyticWronskian (n := 2) (contDiffAt_snoc
        (fun j ↦ contDiffAt_of_le_nat (hψ j.castSucc) (by omega))
        (contDiffAt_of_le_nat hφ (by omega)))
    have hφₘ_cd : ContDiffAt ℝ 2 φₘ x := by
      change ContDiffAt ℝ 2 (fun t ↦ analyticWronskian (Fin.snoc ψ₀ ψm) t /
        analyticWronskian ψ₀ t) x; rw [hsnoc_ψ]; exact hW1.div hW0 hWm
    have hχₘ_cd : ContDiffAt ℝ 2 χₘ x := hW0φ.div hW0 hWm
    have hstep := schrodingerOp_darbouxTransform hφₘ_cd hχₘ_cd
      (by simp only [φₘ, crumTransform_def, hsnoc_ψ]; exact div_ne_zero hWm1 hWm)
      (hstep_eig (hψ_ev.mono fun _ ht ↦ ht (Fin.last m)) (heigψ (Fin.last m)))
      (hstep_eig (hcd_ev hφ) heigφ)
    have hpot_eq : darbouxPotential Uₘ φₘ x = crumPotential U ψ x := by
      have := deriv_deriv_log_abs_div hW1 hW0 hWm1 hWm
      simp only [darbouxPotential_def, Uₘ, crumPotential_def, φₘ, crumTransform_def, hsnoc_ψ]
      linarith
    have htr_ev : darbouxTransform φₘ χₘ =ᶠ[𝓝 x] crumTransform ψ φ := by
      let F : Fin 2 → ℝ → ℝ := ![fun s ↦ analyticWronskian (Fin.snoc ψ₀ ψm) s,
        fun s ↦ analyticWronskian (Fin.snoc ψ₀ φ) s]
      filter_upwards [hψ_ev, hcd_ev hφ, hW0.continuousAt.eventually_ne hWm,
        hW1.continuousAt.eventually_ne hWm1, hW0.eventually (by simp), hW1.eventually (by simp),
        hW0φ.eventually (by simp)] with t hψt hφt hWmt hWm1t hcd0 hcd1 hcd2
      simp only [darbouxTransform_def, crumTransform_def]
      have hmul : analyticWronskian ![φₘ, χₘ] t =
          (analyticWronskian ψ₀ t)⁻¹ ^ 2 * analyticWronskian F t := by
        rw [show ![φₘ, χₘ] = fun j s ↦ (analyticWronskian ψ₀ s)⁻¹ * F j s from by
          ext j s; fin_cases j <;> simp [F, φₘ, χₘ, crumTransform_def, div_eq_inv_mul]]
        refine analyticWronskian_mul_left (hcd0.inv hWmt) fun j ↦ ?_
        fin_cases j <;> [simpa [F, hsnoc_ψ] using hcd1; simpa [F] using hcd2]
      have hSJ := analyticWronskian_pair_wronskian (ψ := ψ₀) (f := ψm) (g := φ) (x := t)
        (fun i ↦ contDiffAt_of_le_nat (hψt i.castSucc) (by omega))
        (contDiffAt_of_le_nat (hψt (Fin.last m)) (by omega)) (contDiffAt_of_le_nat hφt (by omega))
      rw [hmul, hSJ, hsnoc_ψ]; simp only [φₘ, crumTransform_def, hsnoc_ψ]; field_simp
    rwa [schrodingerOp_congr hpot_eq htr_ev, htr_ev.eq_of_nhds] at hstep

private lemma not_eqOn_zero_wronskian_aux :
    ∀ {k : ℕ} {a b : ℝ} {U : ℝ → ℝ} {ψ : Fin k → ℝ → ℝ} {Eψ : Fin k → ℝ},
      a < b → (∀ j, ContDiffOn ℝ (k + 1 : ℕ) (ψ j) (Ioo a b)) →
      (∀ j, ∀ x ∈ Ioo a b, schrodingerOp U (ψ j) x = Eψ j * ψ j x) →
      Function.Injective Eψ →
      (∀ j, ∀ c d, a ≤ c → c < d → d ≤ b → ¬ EqOn (ψ j) 0 (Ioo c d)) →
      ¬ EqOn (analyticWronskian ψ) 0 (Ioo a b)
  | 0, a, b, _, _, _, hab, _, _, _, _, heq => by
    have h := heq (show (a + b) / 2 ∈ Ioo a b from ⟨by linarith, by linarith⟩); simp at h
  | k + 1, a, b, U, ψ, Eψ, hab, hψ, heig, hEinj, hnz, heq => by
    obtain ⟨x₀, hx₀, hψ₀x₀⟩ : ∃ x₀ ∈ Ioo a b, ψ 0 x₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hnz 0 a b le_rfl hab le_rfl fun t ht ↦ hall t ht
    obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp
      (((hψ 0).contDiffAt (isOpen_Ioo.mem_nhds hx₀)).continuousAt.eventually_ne hψ₀x₀)
    let δ' := min δ (min (x₀ - a) (b - x₀)); let c' := x₀ - δ'; let d' := x₀ + δ'
    have hδ'pos : 0 < δ' := lt_min hδpos (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))
    have hδ1 : δ' ≤ δ := min_le_left _ _
    have hac' : a ≤ c' := by
      linarith [le_trans (min_le_right δ _) (min_le_left (x₀ - a) (b - x₀))]
    have hd'b : d' ≤ b := by
      linarith [le_trans (min_le_right δ _) (min_le_right (x₀ - a) (b - x₀))]
    have hI'sub : Ioo c' d' ⊆ Ioo a b := Ioo_subset_Ioo hac' hd'b
    have hcd : ∀ j, ∀ t ∈ Ioo c' d', ContDiffAt ℝ (k + 1 + 1 : ℕ) (ψ j) t :=
      fun j _ ht ↦ (hψ j).contDiffAt (isOpen_Ioo.mem_nhds (hI'sub ht))
    have hψ₀_nz : ∀ t ∈ Ioo c' d', ψ 0 t ≠ 0 := fun t ht ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    let ψ' : Fin k → ℝ → ℝ := fun j ↦ darbouxTransform (ψ 0) (ψ j.succ)
    have hψ'_nz : ∀ j u v, c' ≤ u → u < v → v ≤ d' → ¬ EqOn (ψ' j) 0 (Ioo u v) := by
      intro j u v hcu huv hvd hzero; have huv_sub : Ioo u v ⊆ Ioo c' d' := Ioo_subset_Ioo hcu hvd
      have hd_uv : ∀ i, ∀ t ∈ Ioo u v, DifferentiableAt ℝ (ψ i) t :=
        fun i t ht ↦ (hcd i t (huv_sub ht)).differentiableAt (by simp)
      obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
        (convex_Ioo u v).isPreconnected (fun t ht ↦ ((hd_uv j.succ t ht).div (hd_uv 0 t ht)
          (hψ₀_nz t (huv_sub ht))).differentiableWithinAt) (fun t ht ↦ by
          rw [((hd_uv j.succ t ht).hasDerivAt.div (hd_uv 0 t ht).hasDerivAt
            (hψ₀_nz t (huv_sub ht))).deriv]
          have hz := hzero ht
          simp only [ψ', darbouxTransform_def, analyticWronskian_pair, Pi.zero_apply,
            div_eq_zero_iff] at hz
          have := hz.resolve_right (hψ₀_nz t (huv_sub ht))
          simp [show deriv (ψ j.succ) t * ψ 0 t - ψ j.succ t * deriv (ψ 0) t = 0 by linarith])
      have hprop : ∀ t ∈ Ioo u v, ψ j.succ t = C * ψ 0 t := fun t ht ↦
        (div_eq_iff (hψ₀_nz t (huv_sub ht))).mp (by simpa only [Pi.div_apply] using hC t ht)
      have hmid : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
      have hEq1 := heig j.succ ((u + v) / 2) (hI'sub (huv_sub hmid))
      rw [schrodingerOp_congr rfl (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hmid) hprop),
        schrodingerOp_smul, heig 0 ((u + v) / 2) (hI'sub (huv_sub hmid)), hprop _ hmid] at hEq1
      have hC0 : C = 0 := ((mul_eq_zero.mp ((mul_eq_zero.mp
        (show (Eψ j.succ - Eψ 0) * (C * ψ 0 ((u + v) / 2)) = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr fun h ↦ Fin.succ_ne_zero j (hEinj h)))).resolve_right
        (hψ₀_nz _ (huv_sub hmid)))
      exact hnz j.succ u v (le_trans hac' hcu) huv (le_trans hvd hd'b) fun t ht ↦ by
        simp [hprop t ht, hC0]
    refine not_eqOn_zero_wronskian_aux (by linarith : c' < d') (fun j t ht ↦
      ((contDiffAt_analyticWronskian fun l ↦ by
        fin_cases l <;> [exact contDiffAt_of_le_nat (hcd 0 t ht) (by omega);
          exact contDiffAt_of_le_nat (hcd j.succ t ht) (by omega)]).div
        (contDiffAt_of_le_nat (hcd 0 t ht) (by omega)) (hψ₀_nz t ht)).contDiffWithinAt)
      (fun j t ht ↦ schrodingerOp_darbouxTransform
        ((hcd 0 t ht).of_le (by exact_mod_cast (by omega : 2 ≤ k + 1 + 1)))
        ((hcd j.succ t ht).of_le (by exact_mod_cast (by omega : 2 ≤ k + 1 + 1))) (hψ₀_nz t ht)
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (hI'sub ht)) fun s hs ↦ heig 0 s hs)
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (hI'sub ht)) fun s hs ↦ heig j.succ s hs))
      (hEinj.comp (Fin.succ_injective k)) hψ'_nz fun t ht ↦ ?_
    have hcons := analyticWronskian_cons_eq_mul_darbouxTransform (φ₀ := ψ 0)
      (ψ := fun j : Fin k ↦ ψ j.succ) (hψ₀_nz t ht)
      (contDiffAt_of_le_nat (hcd 0 t ht) (by omega))
      (fun j ↦ contDiffAt_of_le_nat (hcd j.succ t ht) (by omega))
    rw [show Fin.cons (ψ 0) (fun j : Fin k ↦ ψ j.succ) = ψ from Fin.cons_self_tail ψ,
      heq (hI'sub ht)] at hcons
    exact (mul_eq_zero.mp hcons.symm).resolve_left (hψ₀_nz t ht)

/-- **Nonvanishing of Crum Wronskians for distinct-energy eigenfunctions**: if `C^(m + 2)`
eigenfunctions `ψ` of `schrodingerOp U` on `(a, b)` have distinct energies and no `ψ j` vanishes
on any subinterval `(c, d)`, then no prefix Wronskian (`k ≤ m`) vanishes on any `(c, d)`. -/
theorem not_eqOn_zero_analyticWronskian_of_distinct_energies {m : ℕ} {a b : ℝ}
    {U : ℝ → ℝ} {ψ : Fin m → ℝ → ℝ} {Eψ : Fin m → ℝ}
    (hψ : ∀ j, ContDiffOn ℝ (m + 2 : ℕ) (ψ j) (Ioo a b))
    (heig : ∀ j, ∀ x ∈ Ioo a b, schrodingerOp U (ψ j) x = Eψ j * ψ j x)
    (hEinj : Function.Injective Eψ)
    (hnz : ∀ j, ∀ c d, a ≤ c → c < d → d ≤ b → ¬ EqOn (ψ j) 0 (Ioo c d)) :
    ∀ (k : ℕ) (hk : k ≤ m) (c d : ℝ), a ≤ c → c < d → d ≤ b →
      ¬ EqOn (analyticWronskian (fun i : Fin k ↦ ψ (Fin.castLE hk i))) 0 (Ioo c d) :=
  fun k hk c d hac hcd hdb ↦ not_eqOn_zero_wronskian_aux hcd
    (fun _ ↦ ((hψ _).mono (Ioo_subset_Ioo hac hdb)).of_le
      (by exact_mod_cast (by omega : k + 1 ≤ m + 2)))
    (fun _ x hx ↦ heig _ x (Ioo_subset_Ioo hac hdb hx)) (hEinj.comp (Fin.castLE_injective hk))
    (fun _ u v hcu huv hvd ↦ hnz _ u v (le_trans hac hcu) huv (le_trans hvd hdb))

/-! ### 4. Gauge and Coordinate Similarity Transformations -/

private lemma deriv_comp_real {f η : ℝ → ℝ} {x : ℝ}
    (hη : DifferentiableAt ℝ η x) (hf : DifferentiableAt ℝ f (η x)) :
    deriv (fun t ↦ f (η t)) x = deriv η x * deriv f (η x) := by
  have h : HasDerivAt (fun t ↦ f (η t)) (deriv f (η x) * deriv η x) x :=
    hf.hasDerivAt.comp x hη.hasDerivAt
  rw [h.deriv, mul_comm]

private lemma deriv_deriv_comp_real {f η : ℝ → ℝ} {x : ℝ}
    (hη : ContDiffAt ℝ 2 η x) (hf : ContDiffAt ℝ 2 f (η x)) :
    deriv (deriv (fun t ↦ f (η t))) x =
      (deriv η x) ^ 2 * deriv (deriv f) (η x) + deriv (deriv η) x * deriv f (η x) := by
  have hev : deriv (fun t ↦ f (η t)) =ᶠ[𝓝 x] fun t ↦ deriv η t * deriv f (η t) :=
    ((eventually_differentiableAt_of_two hη).and
      (hη.continuousAt.eventually (eventually_differentiableAt_of_two hf))).mono
      fun _ ⟨h1, h2⟩ ↦ deriv_comp_real h1 h2
  have hf' : HasDerivAt (fun t ↦ deriv f (η t)) (deriv (deriv f) (η x) * deriv η x) x :=
    (hasDerivAt_deriv_of_two hf).comp x (hasDerivAt_of_two hη)
  rw [hev.deriv_eq, ((hasDerivAt_deriv_of_two hη).fun_mul hf').deriv]; ring

private lemma inv_mul_deriv_deriv_div_mul {u v f : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (hf : ContDiffAt ℝ 2 f x)
    (hux : u x ≠ 0) (hvx : v x ≠ 0) :
    (u x / v x)⁻¹ * deriv (deriv (fun t ↦ (u t / v t) * f t)) x =
      deriv (deriv f) x + 2 * (deriv u x / u x - deriv v x / v x) * deriv f x +
        (deriv (deriv u) x / u x - 2 * (deriv u x / u x) * (deriv v x / v x) -
          deriv (deriv v) x / v x + 2 * (deriv v x / v x) ^ 2) * f x := by
  have h1_ev : deriv (fun t ↦ (u t / v t) * f t) =ᶠ[𝓝 x]
      fun t ↦ ((deriv u t * f t + u t * deriv f t) * v t - (u t * f t) * deriv v t) /
        (v t) ^ 2 := by
    filter_upwards [eventually_differentiableAt_of_two hu, eventually_differentiableAt_of_two hv,
      eventually_differentiableAt_of_two hf, hv.continuousAt.eventually_ne hvx] with _ h1 h2 h3 hnz
    have hfn : (fun s ↦ (u s / v s) * f s) = fun s ↦ (u s * f s) / v s :=
      funext fun _ ↦ by ring
    rw [hfn]; exact ((h1.hasDerivAt.fun_mul h3.hasDerivAt).fun_div h2.hasDerivAt hnz).deriv
  have hu1 := hasDerivAt_of_two hu; have hv1 := hasDerivAt_of_two hv
  have hf1 := hasDerivAt_of_two hf
  have hnum := ((((hasDerivAt_deriv_of_two hu).fun_mul hf1).fun_add
    (hu1.fun_mul (hasDerivAt_deriv_of_two hf))).fun_mul hv1).fun_sub
    ((hu1.fun_mul hf1).fun_mul (hasDerivAt_deriv_of_two hv))
  rw [h1_ev.deriv_eq, (hnum.fun_div (hv1.fun_pow 2) (pow_ne_zero 2 hvx)).deriv]; field_simp; ring

/-- **Gauge and coordinate similarity**: conjugates `schrodingerOp U` by `φ₀ / (Ξ ∘ η)`. -/
theorem inv_mul_schrodingerOp_div_comp {U φ₀ η Ξ P : ℝ → ℝ} {x : ℝ}
    (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (hη : ContDiffAt ℝ 2 η x)
    (hΞ : ContDiffAt ℝ 2 Ξ (η x)) (hP : ContDiffAt ℝ 2 P (η x))
    (hφ₀x : φ₀ x ≠ 0) (hΞx : Ξ (η x) ≠ 0) :
    (φ₀ x / Ξ (η x))⁻¹ * schrodingerOp U (fun t ↦ (φ₀ t / Ξ (η t)) * P (η t)) x =
      -(deriv η x) ^ 2 * deriv (deriv P) (η x) -
        (deriv (deriv η) x + 2 * (deriv φ₀ x / φ₀ x) * deriv η x -
          2 * (deriv η x) ^ 2 * (deriv Ξ (η x) / Ξ (η x))) * deriv P (η x) +
        (schrodingerOp U φ₀ x / φ₀ x +
          (deriv η x) ^ 2 * (deriv (deriv Ξ) (η x) / Ξ (η x)) +
          (deriv (deriv η) x + 2 * (deriv φ₀ x / φ₀ x) * deriv η x) *
            (deriv Ξ (η x) / Ξ (η x)) -
          2 * (deriv η x) ^ 2 * (deriv Ξ (η x) / Ξ (η x)) ^ 2) * P (η x) := by
  have hdd := inv_mul_deriv_deriv_div_mul hφ₀
    (show ContDiffAt ℝ 2 (fun t ↦ Ξ (η t)) x from hΞ.comp x hη)
    (show ContDiffAt ℝ 2 (fun t ↦ P (η t)) x from hP.comp x hη) hφ₀x hΞx
  have hdη := (hasDerivAt_of_two hη).differentiableAt
  rw [schrodingerOp_def, mul_add, mul_neg, hdd,
    deriv_comp_real hdη (hasDerivAt_of_two hΞ).differentiableAt,
    deriv_comp_real hdη (hasDerivAt_of_two hP).differentiableAt,
    deriv_deriv_comp_real hη hΞ, deriv_deriv_comp_real hη hP, schrodingerOp_def]
  field_simp; ring

/-- **Deformed Darboux–Schrödinger gauge similarity**: under `U - 2 (log |Ξ ∘ η|)''`,
conjugating by `φ₀ / (Ξ ∘ η)` identically cancels all `(Ξ' / Ξ)^2` terms. -/
theorem schrodingerOp_gauge_div_comp_eq {U φ₀ η Ξ P : ℝ → ℝ} {x : ℝ}
    (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (hη : ContDiffAt ℝ 2 η x)
    (hΞ : ContDiffAt ℝ 2 Ξ (η x)) (hP : ContDiffAt ℝ 2 P (η x))
    (hφ₀x : φ₀ x ≠ 0) (hΞx : Ξ (η x) ≠ 0) :
    (φ₀ x / Ξ (η x))⁻¹ *
        schrodingerOp (darbouxPotential U (fun t ↦ Ξ (η t)))
          (fun t ↦ (φ₀ t / Ξ (η t)) * P (η t)) x =
      -(deriv η x) ^ 2 * deriv (deriv P) (η x) -
        (deriv (deriv η) x + 2 * (deriv φ₀ x / φ₀ x) * deriv η x -
          2 * (deriv η x) ^ 2 * (deriv Ξ (η x) / Ξ (η x))) * deriv P (η x) +
        (schrodingerOp U φ₀ x / φ₀ x -
          (deriv η x) ^ 2 * (deriv (deriv Ξ) (η x) / Ξ (η x)) -
          (deriv (deriv η) x - 2 * (deriv φ₀ x / φ₀ x) * deriv η x) *
            (deriv Ξ (η x) / Ξ (η x))) * P (η x) := by
  have hdη := (hasDerivAt_of_two hη).differentiableAt
  rw [inv_mul_schrodingerOp_div_comp hφ₀ hη hΞ hP hφ₀x hΞx, schrodingerOp_def,
    darbouxPotential_def,
    deriv_deriv_log_abs (show ContDiffAt ℝ 2 (fun t ↦ Ξ (η t)) x from hΞ.comp x hη) hΞx,
    deriv_comp_real hdη (hasDerivAt_of_two hΞ).differentiableAt,
    deriv_deriv_comp_real hη hΞ, schrodingerOp_def]; field_simp; ring

/-! ### 5. Domain-Authentic Non-Vacuity and Sharpness Witnesses -/

/-- Free-particle exponential Darboux witness (`U = 0`, `φ₀ = exp`, `φ(t) = exp (2 t)`):
`W = exp (3 x)`, Darboux potential `0`, and Darboux transform `exp (2 x)` of energy `-4`. -/
theorem freeParticle_exp_darboux_witness (x : ℝ) :
    schrodingerOp 0 Real.exp x = (-1) * Real.exp x ∧
      schrodingerOp 0 (fun t ↦ Real.exp (2 * t)) x = (-4) * Real.exp (2 * x) ∧
      analyticWronskian ![Real.exp, fun t ↦ Real.exp (2 * t)] x = Real.exp (3 * x) ∧
      darbouxPotential 0 Real.exp x = 0 ∧
      darbouxTransform Real.exp (fun t ↦ Real.exp (2 * t)) x = Real.exp (2 * x) ∧
      schrodingerOp (darbouxPotential 0 Real.exp)
        (darbouxTransform Real.exp (fun t ↦ Real.exp (2 * t))) x =
        (-4) * darbouxTransform Real.exp (fun t ↦ Real.exp (2 * t)) x := by
  have hd2 : deriv (fun t : ℝ ↦ Real.exp (2 * t)) = fun t ↦ 2 * Real.exp (2 * t) :=
    funext fun t ↦ ((Real.hasDerivAt_exp (2 * t)).comp t
      ((hasDerivAt_id t).const_mul 2)).deriv.trans (by ring)
  have hd2' : deriv (deriv (fun t : ℝ ↦ Real.exp (2 * t))) =
      fun t ↦ 4 * Real.exp (2 * t) := by
    rw [hd2]; ext t; rw [deriv_const_mul_field, hd2]; ring
  have hW : ∀ t, analyticWronskian ![Real.exp, fun s ↦ Real.exp (2 * s)] t = Real.exp (3 * t) :=
    fun t ↦ by
      rw [analyticWronskian_pair, Real.deriv_exp, hd2]
      have : Real.exp t * Real.exp (2 * t) = Real.exp (3 * t) := by rw [← Real.exp_add]; ring_nf
      linarith
  have hpot : darbouxPotential 0 Real.exp = 0 := funext fun _ ↦ by simp [darbouxPotential_def]
  have htr : darbouxTransform Real.exp (fun t ↦ Real.exp (2 * t)) =
      fun t ↦ Real.exp (2 * t) := funext fun t ↦ by
    rw [darbouxTransform_def, hW t, div_eq_iff (Real.exp_pos t).ne', ← Real.exp_add]; ring_nf
  refine ⟨by simp [Real.deriv_exp], by simp [hd2'], hW x, congrFun hpot x, congrFun htr x, ?_⟩
  rw [hpot, htr]; simp [hd2']

/-- Reflectionless Pöschl–Teller Darboux witness (`U = 0`, `φ₀ = cosh`): `-2 / cosh^2`. -/
theorem freeParticle_cosh_poschlTeller_witness (x : ℝ) :
    schrodingerOp 0 Real.cosh x = (-1) * Real.cosh x ∧
      darbouxPotential 0 Real.cosh x = -2 / (Real.cosh x) ^ 2 ∧
      darbouxPotential 0 Real.cosh x ≠ 0 := by
  have hd1 : deriv Real.cosh = Real.sinh := funext fun t ↦ (Real.hasDerivAt_cosh t).deriv
  have hd2 : deriv (deriv Real.cosh) = Real.cosh := by
    rw [hd1]; exact funext fun t ↦ (Real.hasDerivAt_sinh t).deriv
  have hpos : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hpot : darbouxPotential 0 Real.cosh x = -2 / (Real.cosh x) ^ 2 := by
    rw [darbouxPotential_def, deriv_deriv_log_abs Real.contDiff_cosh.contDiffAt hpos, hd2, hd1]
    have := Real.cosh_sq_sub_sinh_sq x; simp only [Pi.zero_apply, zero_sub]
    rw [show Real.cosh x * Real.cosh x - Real.sinh x ^ 2 = 1 by nlinarith]; ring
  refine ⟨by simp, hpot, by rw [hpot]; exact div_ne_zero (by norm_num) (pow_ne_zero 2 hpos)⟩

/-- Sharpness witness: the dependent pair `![exp, 2 * exp]` has zero analytic Wronskian. -/
theorem analyticWronskian_dependent_zero_witness (x : ℝ) :
    analyticWronskian ![Real.exp, fun t ↦ 2 * Real.exp t] x = 0 := by
  rw [analyticWronskian_pair, deriv_const_mul_field, Real.deriv_exp]; ring

end ODE
