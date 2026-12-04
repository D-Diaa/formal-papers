module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.InnerProductSpace.CotlarStein
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint

/-!
# Asymmetric Cotlar–Knapp–Stein Lemma and Dyadic Calderón–Zygmund Kernel Pieces

This module establishes the asymmetric finite and strong-operator-topology Cotlar–Knapp–Stein
almost-orthogonality theorems on Hilbert spaces over `RCLike` scalar fields, together with an
instantiation to zero-mean smooth dyadic Calderón–Zygmund integral kernel families on `L²`.

## Main definitions and theorems

- `CalderonZygmund.cotlarStein_finite_opNorm_le`: asymmetric finite Cotlar–Knapp–Stein bound.
- `CalderonZygmund.IsAlmostOrthogonal`: almost-orthogonality predicate for operator families.
- `CalderonZygmund.cotlarStein_series_convergence`: strong operator topology convergence.
- `CalderonZygmund.DyadicCZKernelFamily`: zero-mean smooth dyadic Calderón–Zygmund kernels.
- `CalderonZygmund.DyadicCZKernelFamily.exists_cotlarStein_sum`: strong operator topology
  convergence of dyadic Calderón–Zygmund kernel pieces on `L²`.

## Source correspondence

- Classical references: M. Cotlar, *A combinatorial inequality and its applications to
  $L^2$-spaces*, Rev. Mat. Cuyana 1 (1955), 41–55; A. W. Knapp and E. M. Stein, *Intertwining
  operators for semisimple groups*, Ann. of Math. 93 (1971), 489–578; E. M. Stein, *Harmonic
  Analysis*, Ch. VII.

All proofs use standard Lean axioms.
-/

public section

namespace CalderonZygmund

open scoped ContinuousLinearMap InnerProductSpace NNReal ENNReal

local postfix:max "†" => ContinuousLinearMap.adjoint

section AsymmetricCotlarStein

private noncomputable def pairOp {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : ι → E →L[𝕜] F) (p : ι × ι) : E →L[𝕜] E :=
  (T p.1)† ∘L T p.2

private noncomputable def wordOp {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : ι → E →L[𝕜] F) : ∀ n : ℕ, (Fin (n + 1) → ι × ι) → E →L[𝕜] E
  | 0, w => pairOp T (w 0)
  | n + 1, w => wordOp T n (Fin.init w) ∘L pairOp T (w (Fin.last (n + 1)))

private noncomputable def innerChainOp {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : ι → E →L[𝕜] F) : ∀ n : ℕ, (Fin (n + 1) → ι × ι) → F →L[𝕜] E
  | 0, w => (T (w 0).1)†
  | n + 1, w =>
    innerChainOp T n (Fin.init w) ∘L
      (T (Fin.init w (Fin.last n)).2 ∘L (T (w (Fin.last (n + 1))).1)†)

private noncomputable def innerChainBound {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : ι → E →L[𝕜] F) : ∀ n : ℕ, (Fin (n + 1) → ι × ι) → ℝ
  | 0, w => ‖(T (w 0).1)†‖
  | n + 1, w =>
    innerChainBound T n (Fin.init w) *
      ‖T (Fin.init w (Fin.last n)).2 ∘L (T (w (Fin.last (n + 1))).1)†‖

private noncomputable def chainBound {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : ι → E →L[𝕜] F) (n : ℕ) (w : Fin (n + 1) → ι × ι) : ℝ :=
  innerChainBound T n w * ‖T (w (Fin.last n)).2‖

private lemma innerChainBound_nonneg {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : ι → E →L[𝕜] F) : ∀ (n : ℕ) (w : Fin (n + 1) → ι × ι), 0 ≤ innerChainBound T n w
  | 0, _ => norm_nonneg _
  | n + 1, w => mul_nonneg (innerChainBound_nonneg T n (Fin.init w)) (norm_nonneg _)

private lemma chainBound_nonneg {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : ι → E →L[𝕜] F) (n : ℕ) (w : Fin (n + 1) → ι × ι) : 0 ≤ chainBound T n w :=
  mul_nonneg (innerChainBound_nonneg T n w) (norm_nonneg _)

private lemma wordOp_eq_innerChainOp_comp {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : ι → E →L[𝕜] F) :
    ∀ (n : ℕ) (w : Fin (n + 1) → ι × ι),
      wordOp T n w = innerChainOp T n w ∘L T (w (Fin.last n)).2
  | 0, _ => rfl
  | n + 1, w => by
    simp only [wordOp, innerChainOp, pairOp]
    rw [wordOp_eq_innerChainOp_comp T n (Fin.init w)]
    ext x
    rfl

private lemma norm_wordOp_le_prod {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : ι → E →L[𝕜] F) :
    ∀ (n : ℕ) (w : Fin (n + 1) → ι × ι),
      ‖wordOp T n w‖ ≤ ∏ m : Fin (n + 1), ‖pairOp T (w m)‖
  | 0, w => by simp [wordOp]
  | n + 1, w => by
    rw [wordOp, Fin.prod_univ_castSucc]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_wordOp_le_prod T n (Fin.init w)) (norm_nonneg _))

private lemma norm_innerChainOp_le {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : ι → E →L[𝕜] F) :
    ∀ (n : ℕ) (w : Fin (n + 1) → ι × ι),
      ‖innerChainOp T n w‖ ≤ innerChainBound T n w
  | 0, _ => le_rfl
  | n + 1, w => by
    rw [innerChainOp, innerChainBound]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_innerChainOp_le T n (Fin.init w)) (norm_nonneg _))

private lemma norm_wordOp_le_chainBound {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : ι → E →L[𝕜] F) (n : ℕ) (w : Fin (n + 1) → ι × ι) :
    ‖wordOp T n w‖ ≤ chainBound T n w := by
  rw [wordOp_eq_innerChainOp_comp, chainBound]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_innerChainOp_le T n w) (norm_nonneg _))

private lemma norm_wordOp_le_sqrt_prod_mul_sqrt_chain {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : ι → E →L[𝕜] F) (n : ℕ) (w : Fin (n + 1) → ι × ι) :
    ‖wordOp T n w‖ ≤
      √(∏ m : Fin (n + 1), ‖pairOp T (w m)‖) * √(chainBound T n w) := by
  have h1 := norm_wordOp_le_prod T n w
  have h2 := norm_wordOp_le_chainBound T n w
  have hprod : ‖wordOp T n w‖ * ‖wordOp T n w‖ ≤
      (∏ m : Fin (n + 1), ‖pairOp T (w m)‖) * chainBound T n w :=
    mul_le_mul h1 h2 (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  calc
    ‖wordOp T n w‖ = √(‖wordOp T n w‖ * ‖wordOp T n w‖) :=
      (Real.sqrt_mul_self (norm_nonneg _)).symm
    _ ≤ √((∏ m : Fin (n + 1), ‖pairOp T (w m)‖) * chainBound T n w) :=
      Real.sqrt_le_sqrt hprod
    _ = √(∏ m : Fin (n + 1), ‖pairOp T (w m)‖) * √(chainBound T n w) :=
      Real.sqrt_mul (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _

private lemma pow_adjoint_comp_self_eq_sum_wordOp {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : ι → E →L[𝕜] F) (s : Finset ι) :
    ∀ n : ℕ,
      ((∑ i ∈ s, T i)† ∘L (∑ i ∈ s, T i)) ^ (n + 1) =
        ∑ w : Fin (n + 1) → ↥(s ×ˢ s), wordOp T n (fun m ↦ (w m).1)
  | 0 => by
    rw [pow_one]
    have hsum : (∑ i ∈ s, T i)† ∘L (∑ j ∈ s, T j) =
        ∑ p ∈ s ×ˢ s, pairOp T p := by
      rw [Finset.sum_product, Finset.sum_comm]
      ext x
      simp [pairOp, map_sum]
    rw [hsum, ← Finset.sum_coe_sort (s ×ˢ s)]
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) ↥(s ×ˢ s)) _ _ fun w ↦ ?_).symm
    simp [wordOp]
  | n + 1 => by
    have h0 := pow_adjoint_comp_self_eq_sum_wordOp T s 0
    rw [pow_one] at h0
    rw [pow_succ, pow_adjoint_comp_self_eq_sum_wordOp T s n, h0]
    rw [Fintype.sum_mul_sum]
    have heq :
        (∑ w : Fin (n + 2) → ↥(s ×ˢ s), wordOp T (n + 1) (fun m ↦ (w m).1)) =
          ∑ p : (Fin (n + 1) → ↥(s ×ˢ s)) × (Fin 1 → ↥(s ×ˢ s)),
            wordOp T n (fun m ↦ (p.1 m).1) * wordOp T 0 (fun m ↦ (p.2 m).1) := by
      let e : (Fin (n + 1) → ↥(s ×ˢ s)) × (Fin 1 → ↥(s ×ˢ s)) ≃
          (Fin (n + 2) → ↥(s ×ˢ s)) :=
        ((Equiv.prodComm _ _).trans
          (Equiv.prodCongr (Equiv.funUnique (Fin 1) ↥(s ×ˢ s)) (Equiv.refl _))).trans
          (Fin.snocEquiv fun _ : Fin (n + 2) ↦ ↥(s ×ˢ s))
      refine (Fintype.sum_equiv e _ _ fun p ↦ ?_).symm
      rcases p with ⟨w', q⟩
      simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongr_apply,
        Equiv.coe_refl, Fin.snocEquiv_apply, wordOp, ContinuousLinearMap.mul_def]
      have hinit : (Fin.init fun m ↦ (Fin.snoc (α := fun _ ↦ ↥(s ×ˢ s)) w' (q 0) m).1) =
          fun m ↦ (w' m).1 :=
        funext fun m ↦ by simp [Fin.init]
      simp [hinit, Equiv.funUnique]
    rw [heq, Fintype.sum_prod_type]

private lemma norm_op_le_of_sum_sqrt_left {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : ι → E →L[𝕜] F} {s : Finset ι} {A : ℝ}
    (h₁ : ∀ i ∈ s, ∑ j ∈ s, √‖(T i)† ∘L T j‖ ≤ A) {i : ι} (hi : i ∈ s) :
    ‖T i‖ ≤ A := by
  have hsq : √‖(T i)† ∘L T i‖ ≤ A :=
    (Finset.single_le_sum (f := fun j ↦ √‖(T i)† ∘L T j‖)
      (fun j _ ↦ Real.sqrt_nonneg _) hi).trans (h₁ i hi)
  have hnorm : ‖(T i)† ∘L T i‖ = ‖T i‖ * ‖T i‖ :=
    ContinuousLinearMap.norm_adjoint_comp_self (T i)
  rwa [hnorm, Real.sqrt_mul_self (norm_nonneg _)] at hsq

private lemma norm_adjoint_le_of_sum_sqrt_right {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : ι → E →L[𝕜] F} {s : Finset ι} {B : ℝ}
    (h₂ : ∀ i ∈ s, ∑ j ∈ s, √‖T i ∘L (T j)†‖ ≤ B) {i : ι} (hi : i ∈ s) :
    ‖(T i)†‖ ≤ B := by
  have hsq : √‖T i ∘L (T i)†‖ ≤ B :=
    (Finset.single_le_sum (f := fun j ↦ √‖T i ∘L (T j)†‖)
      (fun j _ ↦ Real.sqrt_nonneg _) hi).trans (h₂ i hi)
  have hnorm : ‖T i ∘L (T i)†‖ = ‖(T i)†‖ * ‖(T i)†‖ := by
    have h := ContinuousLinearMap.norm_adjoint_comp_self ((T i)†)
    rwa [ContinuousLinearMap.adjoint_adjoint] at h
  rwa [hnorm, Real.sqrt_mul_self (norm_nonneg _)] at hsq

private lemma sum_sqrt_prod_mul_sqrt_innerChainBound_le {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : ι → E →L[𝕜] F} {s : Finset ι} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ i ∈ s, ∑ j ∈ s, √‖(T i)† ∘L T j‖ ≤ A)
    (h₂ : ∀ i ∈ s, ∑ j ∈ s, √‖T i ∘L (T j)†‖ ≤ B) :
    ∀ n : ℕ,
      (∑ w : Fin (n + 1) → ↥(s ×ˢ s),
        √(∏ m : Fin (n + 1), ‖pairOp T (w m).1‖) *
          √(innerChainBound T n (fun m ↦ (w m).1))) ≤
        s.card * √B * A * (A * B) ^ n
  | 0 => by
    rw [pow_zero, mul_one]
    have heq :
        (∑ w : Fin 1 → ↥(s ×ˢ s),
          √(∏ m : Fin 1, ‖pairOp T (w m).1‖) *
            √(innerChainBound T 0 (fun m ↦ (w m).1))) =
          ∑ i ∈ s, √‖(T i)†‖ * ∑ j ∈ s, √‖(T i)† ∘L T j‖ := by
      have h1 :
          (∑ w : Fin 1 → ↥(s ×ˢ s),
            √(∏ m : Fin 1, ‖pairOp T (w m).1‖) *
              √(innerChainBound T 0 (fun m ↦ (w m).1))) =
            ∑ q ∈ s ×ˢ s, √‖(T q.1)†‖ * √‖(T q.1)† ∘L T q.2‖ := by
        rw [← Finset.sum_coe_sort (s ×ˢ s) (fun q : ι × ι ↦ √‖(T q.1)†‖ * √‖(T q.1)† ∘L T q.2‖)]
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ↥(s ×ˢ s)) _ _ fun w ↦ ?_
        simp [innerChainBound, pairOp, mul_comm]
      have h2 :
          (∑ q ∈ s ×ˢ s, √‖(T q.1)†‖ * √‖(T q.1)† ∘L T q.2‖) =
            ∑ i ∈ s, ∑ j ∈ s, √‖(T i)†‖ * √‖(T i)† ∘L T j‖ :=
        Finset.sum_product s s (fun p : ι × ι ↦ √‖(T p.1)†‖ * √‖(T p.1)† ∘L T p.2‖)
      rw [h1, h2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [heq]
    calc ∑ i ∈ s, √‖(T i)†‖ * ∑ j ∈ s, √‖(T i)† ∘L T j‖
        ≤ ∑ i ∈ s, √B * A := Finset.sum_le_sum fun i hi ↦ mul_le_mul
          (Real.sqrt_le_sqrt (norm_adjoint_le_of_sum_sqrt_right h₂ hi))
          (h₁ i hi) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = s.card * √B * A := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  | n + 1 => by
    have hsplit :
        (∑ w : Fin (n + 2) → ↥(s ×ˢ s),
          √(∏ m : Fin (n + 2), ‖pairOp T (w m).1‖) *
            √(innerChainBound T (n + 1) (fun m ↦ (w m).1))) =
          ∑ w' : Fin (n + 1) → ↥(s ×ˢ s),
            (√(∏ m : Fin (n + 1), ‖pairOp T (w' m).1‖) *
              √(innerChainBound T n (fun m ↦ (w' m).1))) *
            (∑ i ∈ s, √‖T (w' (Fin.last n)).1.2 ∘L (T i)†‖ *
              ∑ j ∈ s, √‖(T i)† ∘L T j‖) := by
      have hprod_sum :
          (∑ p : ↥(s ×ˢ s) × (Fin (n + 1) → ↥(s ×ˢ s)),
            √(∏ m : Fin (n + 2),
                ‖pairOp T (Fin.snoc (α := fun _ ↦ ↥(s ×ˢ s)) p.2 p.1 m).1‖) *
              √(innerChainBound T (n + 1)
                (fun m ↦ (Fin.snoc (α := fun _ ↦ ↥(s ×ˢ s)) p.2 p.1 m).1))) =
            ∑ w' : Fin (n + 1) → ↥(s ×ˢ s),
              (√(∏ m : Fin (n + 1), ‖pairOp T (w' m).1‖) *
                √(innerChainBound T n (fun m ↦ (w' m).1))) *
              (∑ i ∈ s, √‖T (w' (Fin.last n)).1.2 ∘L (T i)†‖ *
                ∑ j ∈ s, √‖(T i)† ∘L T j‖) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ ↦ ?_
        dsimp only
        have hsnoc_val : ∀ q : ↥(s ×ˢ s),
            (fun m ↦ (Fin.snoc (α := fun _ ↦ ↥(s ×ˢ s)) w' q m).1) =
              Fin.snoc (α := fun _ ↦ ι × ι) (fun k ↦ (w' k).1) q.1 := fun q ↦
          funext fun m ↦ Fin.lastCases (by simp) (fun k ↦ by simp) m
        have hsnoc_pt : ∀ (q : ↥(s ×ˢ s)) (m : Fin (n + 2)),
            (Fin.snoc (α := fun _ ↦ ↥(s ×ˢ s)) w' q m).1 =
              Fin.snoc (α := fun _ ↦ ι × ι) (fun k ↦ (w' k).1) q.1 m :=
          fun q m ↦ congrFun (hsnoc_val q) m
        simp only [hsnoc_pt]
        rw [Finset.sum_coe_sort (s ×ˢ s) (fun q : ι × ι ↦
          √(∏ m : Fin (n + 2),
              ‖pairOp T (Fin.snoc (α := fun _ ↦ ι × ι) (fun k ↦ (w' k).1) q m)‖) *
            √(innerChainBound T (n + 1)
              (Fin.snoc (α := fun _ ↦ ι × ι) (fun k ↦ (w' k).1) q)))]
        have hprod2 :
            (∑ q ∈ s ×ˢ s,
              √(∏ m : Fin (n + 2),
                  ‖pairOp T (Fin.snoc (α := fun _ ↦ ι × ι) (fun k ↦ (w' k).1) q m)‖) *
                √(innerChainBound T (n + 1)
                  (Fin.snoc (α := fun _ ↦ ι × ι) (fun k ↦ (w' k).1) q))) =
              ∑ i ∈ s, ∑ j ∈ s,
                √(∏ m : Fin (n + 2),
                    ‖pairOp T (Fin.snoc (α := fun _ ↦ ι × ι) (fun k ↦ (w' k).1) (i, j) m)‖) *
                  √(innerChainBound T (n + 1)
                    (Fin.snoc (α := fun _ ↦ ι × ι) (fun k ↦ (w' k).1) (i, j))) :=
          Finset.sum_product s s _
        rw [hprod2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, innerChainBound, Fin.init_snoc]
        rw [Real.sqrt_mul (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _),
          Real.sqrt_mul (innerChainBound_nonneg T n _)]
        simp only [pairOp]; ring
      rw [← hprod_sum]
      exact (Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (n + 2) ↦ ↥(s ×ˢ s)) _ _ fun _ ↦
        rfl).symm
    rw [hsplit]
    have hstep : ∀ w' : Fin (n + 1) → ↥(s ×ˢ s),
        (∑ i ∈ s, √‖T (w' (Fin.last n)).1.2 ∘L (T i)†‖ *
          ∑ j ∈ s, √‖(T i)† ∘L T j‖) ≤ A * B := by
      intro w'
      have hj : (w' (Fin.last n)).1.2 ∈ s := (Finset.mem_product.mp (w' (Fin.last n)).2).2
      calc ∑ i ∈ s, √‖T (w' (Fin.last n)).1.2 ∘L (T i)†‖ * ∑ j ∈ s, √‖(T i)† ∘L T j‖
          ≤ ∑ i ∈ s, √‖T (w' (Fin.last n)).1.2 ∘L (T i)†‖ * A := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (h₁ i hi) (Real.sqrt_nonneg _)
        _ = (∑ i ∈ s, √‖T (w' (Fin.last n)).1.2 ∘L (T i)†‖) * A := (Finset.sum_mul _ _ _).symm
        _ ≤ B * A := mul_le_mul_of_nonneg_right (h₂ _ hj) hA
        _ = A * B := mul_comm B A
    calc ∑ w' : Fin (n + 1) → ↥(s ×ˢ s),
          (√(∏ m : Fin (n + 1), ‖pairOp T (w' m).1‖) *
            √(innerChainBound T n (fun m ↦ (w' m).1))) *
          (∑ i ∈ s, √‖T (w' (Fin.last n)).1.2 ∘L (T i)†‖ *
            ∑ j ∈ s, √‖(T i)† ∘L T j‖)
        ≤ ∑ w' : Fin (n + 1) → ↥(s ×ˢ s),
            (√(∏ m : Fin (n + 1), ‖pairOp T (w' m).1‖) *
              √(innerChainBound T n (fun m ↦ (w' m).1))) * (A * B) :=
          Finset.sum_le_sum fun w' _ ↦ mul_le_mul_of_nonneg_left (hstep w')
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (∑ w' : Fin (n + 1) → ↥(s ×ˢ s),
            √(∏ m : Fin (n + 1), ‖pairOp T (w' m).1‖) *
              √(innerChainBound T n (fun m ↦ (w' m).1))) * (A * B) := (Finset.sum_mul _ _ _).symm
      _ ≤ (s.card * √B * A * (A * B) ^ n) * (A * B) := mul_le_mul_of_nonneg_right
            (sum_sqrt_prod_mul_sqrt_innerChainBound_le hA hB h₁ h₂ n) (mul_nonneg hA hB)
      _ = s.card * √B * A * (A * B) ^ (n + 1) := by rw [pow_succ, mul_assoc]

private lemma sum_norm_wordOp_le {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : ι → E →L[𝕜] F} {s : Finset ι} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ i ∈ s, ∑ j ∈ s, √‖(T i)† ∘L T j‖ ≤ A)
    (h₂ : ∀ i ∈ s, ∑ j ∈ s, √‖T i ∘L (T j)†‖ ≤ B) (n : ℕ) :
    (∑ w : Fin (n + 1) → ↥(s ×ˢ s), ‖wordOp T n (fun m ↦ (w m).1)‖) ≤
      s.card * A * √(A * B) * (A * B) ^ n := by
  calc ∑ w : Fin (n + 1) → ↥(s ×ˢ s), ‖wordOp T n (fun m ↦ (w m).1)‖
      ≤ ∑ w : Fin (n + 1) → ↥(s ×ˢ s),
          √(∏ m : Fin (n + 1), ‖pairOp T (w m).1‖) *
            √(chainBound T n (fun m ↦ (w m).1)) :=
        Finset.sum_le_sum fun w _ ↦ norm_wordOp_le_sqrt_prod_mul_sqrt_chain T n _
    _ ≤ ∑ w : Fin (n + 1) → ↥(s ×ˢ s),
          (√(∏ m : Fin (n + 1), ‖pairOp T (w m).1‖) *
            √(innerChainBound T n (fun m ↦ (w m).1))) * √A := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        have hj : (w (Fin.last n)).1.2 ∈ s := (Finset.mem_product.mp (w (Fin.last n)).2).2
        rw [chainBound, Real.sqrt_mul (innerChainBound_nonneg T n _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (norm_op_le_of_sum_sqrt_left h₁ hj))
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = (∑ w : Fin (n + 1) → ↥(s ×ˢ s),
          √(∏ m : Fin (n + 1), ‖pairOp T (w m).1‖) *
            √(innerChainBound T n (fun m ↦ (w m).1))) * √A := (Finset.sum_mul _ _ _).symm
    _ ≤ (s.card * √B * A * (A * B) ^ n) * √A := mul_le_mul_of_nonneg_right
          (sum_sqrt_prod_mul_sqrt_innerChainBound_le hA hB h₁ h₂ n) (Real.sqrt_nonneg _)
    _ = s.card * A * √(A * B) * (A * B) ^ n := by rw [Real.sqrt_mul hA]; ring

/-- **Asymmetric finite Cotlar–Knapp–Stein inequality.**
If a finite family of bounded linear operators `T i : E →L[𝕜] F` between Hilbert spaces satisfies
`∑ j ∈ s, √‖(T i)† ∘L T j‖ ≤ A` and `∑ j ∈ s, √‖T i ∘L (T j)†‖ ≤ B` for every `i ∈ s`, then
`‖∑ i ∈ s, T i‖ ≤ √(A * B)`. -/
theorem cotlarStein_finite_opNorm_le
    {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : ι → E →L[𝕜] F} (s : Finset ι) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ i ∈ s, ∑ j ∈ s, √‖(T i)† ∘L T j‖ ≤ A)
    (h₂ : ∀ i ∈ s, ∑ j ∈ s, √‖T i ∘L (T j)†‖ ≤ B) :
    ‖∑ i ∈ s, T i‖ ≤ √(A * B) := by
  by_cases hs : s = ∅
  · subst hs; simp [Real.sqrt_nonneg]
  by_cases hA0 : A = 0
  · subst hA0
    have hzero : ∀ i ∈ s, T i = 0 := fun i hi ↦ by
      have hle := norm_op_le_of_sum_sqrt_left h₁ hi
      exact norm_le_zero_iff.mp hle
    simp [Finset.sum_eq_zero hzero]
  by_cases hB0 : B = 0
  · subst hB0
    have hzero : ∀ i ∈ s, T i = 0 := fun i hi ↦ by
      have hle := norm_adjoint_le_of_sum_sqrt_right h₂ hi
      have hnorm : ‖T i‖ ≤ 0 := by rwa [LinearIsometryEquiv.norm_map] at hle
      exact norm_le_zero_iff.mp hnorm
    simp [Finset.sum_eq_zero hzero]
  have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  have hAB_pos : 0 < A * B := mul_pos hA_pos hB_pos
  have hsqrt_pos : 0 < √(A * B) := Real.sqrt_pos.mpr hAB_pos
  have hcard_pos : (0 : ℝ) < s.card :=
    Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs).card_pos
  let S : E →L[𝕜] F := ∑ i ∈ s, T i
  let U : E →L[𝕜] E := S† ∘L S
  have hU_sa : IsSelfAdjoint U := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hU_norm : ‖U‖ = ‖S‖ ^ 2 := by
    rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]
  let C : ℝ := s.card * A * √(A * B)
  have hC_pos : 0 < C := mul_pos (mul_pos hcard_pos hA_pos) hsqrt_pos
  have hpow_bound : ∀ k : ℕ, ‖S‖ ^ (2 ^ (k + 1)) ≤ (C / (A * B)) * (√(A * B)) ^ (2 ^ (k + 1)) := by
    intro k
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hU_pow : ‖S‖ ^ (2 ^ (k + 1)) = ‖U ^ (2 ^ k)‖ := by
      rw [hU_sa.norm_pow_two_pow k, hU_norm, ← pow_mul, ← pow_succ']
    rw [hU_pow]
    have hidx : 2 ^ k = (2 ^ k - 1) + 1 := (Nat.sub_add_cancel h2k_pos).symm
    rw [hidx, pow_adjoint_comp_self_eq_sum_wordOp T s (2 ^ k - 1)]
    have hsum := (norm_sum_le _ _).trans (sum_norm_wordOp_le hA hB h₁ h₂ (2 ^ k - 1))
    have hsq : √(A * B) ^ 2 = A * B := Real.sq_sqrt hAB_pos.le
    have hAB_pow : (A * B) ^ (2 ^ k - 1) * (A * B) = (√(A * B)) ^ (2 ^ (k + 1)) := by
      conv_lhs =>
        rw [← pow_succ, ← hidx, ← hsq, ← pow_mul, ← pow_succ']
    calc
      ‖∑ w : Fin (2 ^ k - 1 + 1) → ↥(s ×ˢ s), wordOp T (2 ^ k - 1) (fun m ↦ (w m).1)‖
        ≤ C * (A * B) ^ (2 ^ k - 1) := hsum
      _ = (C / (A * B)) * ((A * B) ^ (2 ^ k - 1) * (A * B)) := by
          field_simp [hAB_pos.ne']
      _ = (C / (A * B)) * (√(A * B)) ^ (2 ^ (k + 1)) := by rw [hAB_pow]
  by_contra! hgt
  let r : ℝ := ‖S‖ / √(A * B)
  have hr : 1 < r := (one_lt_div hsqrt_pos).mpr hgt
  have hr_pow : ∀ k : ℕ, r ^ (k + 1) ≤ C / (A * B) := by
    intro k
    have hk_le : k + 1 ≤ 2 ^ (k + 1) := (Nat.lt_two_pow_self).le
    calc
      r ^ (k + 1) ≤ r ^ (2 ^ (k + 1)) := pow_le_pow_right₀ hr.le hk_le
      _ = ‖S‖ ^ (2 ^ (k + 1)) / (√(A * B)) ^ (2 ^ (k + 1)) := div_pow _ _ _
      _ ≤ C / (A * B) := (div_le_iff₀ (pow_pos hsqrt_pos _)).mpr (hpow_bound k)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop (C / (A * B)))
  linarith [hk (k + 1) (Nat.le_succ k), hr_pow k]

/-- Finite asymmetric Cotlar–Knapp–Stein norm bound deduced from `tsum` row and column bounds. -/
theorem cotlarStein_finite_opNorm_le_of_tsum
    {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : ι → E →L[𝕜] F} (s : Finset ι) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ i ∈ s, Summable (fun j ↦ √‖(T i)† ∘L T j‖) ∧ ∑' j, √‖(T i)† ∘L T j‖ ≤ A)
    (h₂ : ∀ i ∈ s, Summable (fun j ↦ √‖T i ∘L (T j)†‖) ∧ ∑' j, √‖T i ∘L (T j)†‖ ≤ B) :
    ‖∑ i ∈ s, T i‖ ≤ √(A * B) :=
  cotlarStein_finite_opNorm_le s hA hB
    (fun i hi ↦ ((h₁ i hi).1.sum_le_tsum s (fun _ _ ↦ Real.sqrt_nonneg _)).trans (h₁ i hi).2)
    (fun i hi ↦ ((h₂ i hi).1.sum_le_tsum s (fun _ _ ↦ Real.sqrt_nonneg _)).trans (h₂ i hi).2)

/-- Almost-orthogonality predicate for a family of bounded linear operators between Hilbert
spaces with asymmetric row and column square-root Gram bounds `A` and `B`. -/
@[expose] def IsAlmostOrthogonal {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : ι → E →L[𝕜] F) (A B : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧
    (∀ i (s : Finset ι), ∑ j ∈ s, √‖(T i)† ∘L T j‖ ≤ A) ∧
    (∀ i (s : Finset ι), ∑ j ∈ s, √‖T i ∘L (T j)†‖ ≤ B)

/-- Definitional unfolding of `IsAlmostOrthogonal`. -/
theorem isAlmostOrthogonal_def {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : ι → E →L[𝕜] F) (A B : ℝ) :
    IsAlmostOrthogonal T A B =
      (0 ≤ A ∧ 0 ≤ B ∧
        (∀ i (s : Finset ι), ∑ j ∈ s, √‖(T i)† ∘L T j‖ ≤ A) ∧
        (∀ i (s : Finset ι), ∑ j ∈ s, √‖T i ∘L (T j)†‖ ≤ B)) :=
  rfl

/-- Characterization of `IsAlmostOrthogonal` in terms of nonnegativity and finite Gram sums. -/
@[simp, grind =]
theorem isAlmostOrthogonal_iff {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : ι → E →L[𝕜] F) (A B : ℝ) :
    IsAlmostOrthogonal T A B ↔
      0 ≤ A ∧ 0 ≤ B ∧
        (∀ i (s : Finset ι), ∑ j ∈ s, √‖(T i)† ∘L T j‖ ≤ A) ∧
        (∀ i (s : Finset ι), ∑ j ∈ s, √‖T i ∘L (T j)†‖ ≤ B) :=
  Iff.rfl

/-- Monotonicity of `IsAlmostOrthogonal` in the row and column bounds `(A, B)`. -/
theorem IsAlmostOrthogonal.mono {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : ι → E →L[𝕜] F} {A B A' B' : ℝ}
    (h : IsAlmostOrthogonal T A B) (hA : A ≤ A') (hB : B ≤ B') :
    IsAlmostOrthogonal T A' B' :=
  ⟨h.1.trans hA, h.2.1.trans hB,
    fun i s ↦ (h.2.2.1 i s).trans hA, fun i s ↦ (h.2.2.2 i s).trans hB⟩

/-- Passing to Hilbert-space adjoints swaps the asymmetric bounds `(A, B)` to `(B, A)`. -/
theorem IsAlmostOrthogonal.adjoint {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : ι → E →L[𝕜] F} {A B : ℝ} (h : IsAlmostOrthogonal T A B) :
    IsAlmostOrthogonal (fun i ↦ (T i)†) B A := by
  refine ⟨h.2.1, h.1, fun i s ↦ ?_, fun i s ↦ ?_⟩
  · simpa only [ContinuousLinearMap.adjoint_adjoint] using h.2.2.2 i s
  · simpa only [ContinuousLinearMap.adjoint_adjoint] using h.2.2.1 i s

/-- Scaling an almost-orthogonal family by `c : 𝕜` scales the bounds by `‖c‖`. -/
theorem IsAlmostOrthogonal.smul {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : ι → E →L[𝕜] F} {A B : ℝ} (h : IsAlmostOrthogonal T A B) (c : 𝕜) :
    IsAlmostOrthogonal (fun i ↦ c • T i) (‖c‖ * A) (‖c‖ * B) := by
  refine ⟨mul_nonneg (norm_nonneg c) h.1, mul_nonneg (norm_nonneg c) h.2.1,
    fun i s ↦ ?_, fun i s ↦ ?_⟩
  · have hterm : ∀ j ∈ s, √‖(c • T i)† ∘L (c • T j)‖ = ‖c‖ * √‖(T i)† ∘L T j‖ := fun j _ ↦ by
      rw [map_smulₛₗ, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        smul_smul, norm_smul, norm_mul, RCLike.norm_conj, ← sq,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.2.2.1 i s) (norm_nonneg c)
  · have hterm : ∀ j ∈ s, √‖(c • T i) ∘L (c • T j)†‖ = ‖c‖ * √‖T i ∘L (T j)†‖ := fun j _ ↦ by
      rw [map_smulₛₗ, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        smul_smul, norm_smul, norm_mul, RCLike.norm_conj, ← sq,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.2.2.2 i s) (norm_nonneg c)

private lemma summable_apply_adjoint {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : ι → E →L[𝕜] F} {B : ℝ}
    (h₂ : ∀ i (s : Finset ι), ∑ j ∈ s, √‖T i ∘L (T j)†‖ ≤ B) (j : ι) (z : F) :
    Summable (fun i ↦ T i ((T j)† z)) := by
  have hsum_sqrt : Summable (fun i ↦ √‖T i ∘L (T j)†‖) := by
    refine @summable_of_sum_le _ _ B (fun _ ↦ Real.sqrt_nonneg _) fun s ↦ ?_
    have hsymm : ∀ i ∈ s, √‖T i ∘L (T j)†‖ = √‖T j ∘L (T i)†‖ := by
      intro i _
      have hadj : ‖T i ∘L (T j)†‖ = ‖T j ∘L (T i)†‖ := by
        rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint,
          ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      rw [hadj]
    rw [Finset.sum_congr rfl hsymm]
    exact h₂ j s
  have hsum_norm : Summable (fun i ↦ ‖T i ∘L (T j)†‖) := by
    have htend := hsum_sqrt.tendsto_cofinite_zero
    have hev : ∀ᶠ i in Filter.cofinite, ‖‖T i ∘L (T j)†‖‖ ≤ √‖T i ∘L (T j)†‖ := by
      filter_upwards [htend.eventually_le_const zero_lt_one] with i hi
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hsq : √‖T i ∘L (T j)†‖ * √‖T i ∘L (T j)†‖ = ‖T i ∘L (T j)†‖ :=
        Real.mul_self_sqrt (norm_nonneg _)
      calc
        ‖T i ∘L (T j)†‖ = √‖T i ∘L (T j)†‖ * √‖T i ∘L (T j)†‖ := hsq.symm
        _ ≤ 1 * √‖T i ∘L (T j)†‖ := mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg _)
        _ = √‖T i ∘L (T j)†‖ := one_mul _
    exact Summable.of_norm_bounded_eventually hsum_sqrt hev
  exact Summable.of_norm_bounded (hsum_norm.mul_right ‖z‖) fun i ↦ by
    simpa [ContinuousLinearMap.comp_apply] using (T i ∘L (T j)†).le_opNorm z

/-- **Strong operator topology Cotlar–Knapp–Stein series convergence.**
If `T : ι → E →L[𝕜] F` satisfies uniform finite square-root Gram bounds `A` and `B`, then the
series `∑' i, T i x` converges for every `x : E` to a bounded linear operator `S : E →L[𝕜] F`
with `‖S‖ ≤ √(A * B)`. -/
theorem cotlarStein_series_convergence
    {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : ι → E →L[𝕜] F} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ i (s : Finset ι), ∑ j ∈ s, √‖(T i)† ∘L T j‖ ≤ A)
    (h₂ : ∀ i (s : Finset ι), ∑ j ∈ s, √‖T i ∘L (T j)†‖ ≤ B) :
    ∃ S : E →L[𝕜] F, ‖S‖ ≤ √(A * B) ∧ ∀ x : E, HasSum (fun i ↦ T i x) (S x) := by
  have hfin : ∀ s : Finset ι, ‖∑ i ∈ s, T i‖ ≤ √(A * B) := fun s ↦
    cotlarStein_finite_opNorm_le s hA hB (fun i _ ↦ h₁ i s) (fun i _ ↦ h₂ i s)
  let D : Submodule 𝕜 E :=
    { carrier := {x | Summable fun i ↦ T i x}
      add_mem' := fun hx hy ↦ by
        simpa only [Set.mem_ofPred_eq, map_add] using hx.add hy
      zero_mem' := by
        simpa only [Set.mem_ofPred_eq, map_zero] using summable_zero
      smul_mem' := fun c _ hx ↦ by
        simpa only [Set.mem_ofPred_eq, map_smul] using hx.const_smul c }
  have hD_closed : IsClosed (D : Set E) :=
    ContinuousLinearMap.isClosed_setOf_summable_apply hfin
  have : CompleteSpace D := hD_closed.completeSpace_coe
  have hD_orth : Dᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_orthogonal] at hy
    have hTy : ∀ j : ι, T j y = 0 := fun j ↦ by
      have hmem : (T j)† (T j y) ∈ D := summable_apply_adjoint h₂ j (T j y)
      have hinner : ⟪(T j)† (T j y), y⟫_𝕜 = 0 := hy _ hmem
      rw [ContinuousLinearMap.adjoint_inner_left] at hinner
      exact inner_self_eq_zero.mp hinner
    have hyD : y ∈ D := by
      change Summable fun i ↦ T i y
      simp only [hTy]
      exact summable_zero
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.mp (hy y hyD)
  have hD_top : D = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hD_orth
  have hsumm : ∀ x : E, Summable (fun i ↦ T i x) := fun x ↦ by
    have hx : x ∈ D := hD_top ▸ Submodule.mem_top
    exact hx
  let S₀ : E →ₗ[𝕜] F :=
    { toFun := fun x ↦ ∑' i, T i x
      map_add' := fun x y ↦ by
        simp only [map_add]
        exact (hsumm x).tsum_add (hsumm y)
      map_smul' := fun c x ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact (hsumm x).tsum_const_smul c }
  have hS₀_bound : ∀ x : E, ‖S₀ x‖ ≤ √(A * B) * ‖x‖ := by
    intro x
    have hlim : Filter.Tendsto (fun s : Finset ι ↦ ‖∑ i ∈ s, T i x‖)
        Filter.atTop (nhds ‖S₀ x‖) :=
      (hsumm x).hasSum.norm
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun s ↦ ?_)
    have hsum_apply : ∑ i ∈ s, T i x = (∑ i ∈ s, T i) x := by simp
    rw [hsum_apply]
    exact ((∑ i ∈ s, T i).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hfin s) (norm_nonneg x))
  refine ⟨S₀.mkContinuous (√(A * B)) hS₀_bound,
    S₀.mkContinuous_norm_le (Real.sqrt_nonneg _) hS₀_bound,
    fun x ↦ (hsumm x).hasSum⟩

/-- Strong operator topology Cotlar–Knapp–Stein convergence from `tsum` Gram bounds. -/
theorem cotlarStein_series_convergence_of_tsum
    {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : ι → E →L[𝕜] F} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ i, Summable (fun j ↦ √‖(T i)† ∘L T j‖) ∧ ∑' j, √‖(T i)† ∘L T j‖ ≤ A)
    (h₂ : ∀ i, Summable (fun j ↦ √‖T i ∘L (T j)†‖) ∧ ∑' j, √‖T i ∘L (T j)†‖ ≤ B) :
    ∃ S : E →L[𝕜] F, ‖S‖ ≤ √(A * B) ∧ ∀ x : E, HasSum (fun i ↦ T i x) (S x) :=
  cotlarStein_series_convergence hA hB
    (fun i s ↦ ((h₁ i).1.sum_le_tsum s (fun _ _ ↦ Real.sqrt_nonneg _)).trans (h₁ i).2)
    (fun i s ↦ ((h₂ i).1.sum_le_tsum s (fun _ _ ↦ Real.sqrt_nonneg _)).trans (h₂ i).2)

/-- Uniqueness of the strong-operator-topology Cotlar–Knapp–Stein sum operator. -/
theorem cotlarStein_series_unique
    {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [T2Space F]
    {T : ι → E →L[𝕜] F} {S₁ S₂ : E →L[𝕜] F}
    (h₁ : ∀ x : E, HasSum (fun i ↦ T i x) (S₁ x))
    (h₂ : ∀ x : E, HasSum (fun i ↦ T i x) (S₂ x)) :
    S₁ = S₂ := by
  ext x
  exact (h₁ x).unique (h₂ x)

end AsymmetricCotlarStein

section DyadicCalderonZygmund

open MeasureTheory

private noncomputable def unitBallVol (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] : ℝ≥0 :=
  (volume (Metric.closedBall (0 : V) 1)).toNNReal

private lemma ofNNReal_unitBallVol (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] :
    ((unitBallVol V : ℝ≥0) : ℝ≥0∞) = volume (Metric.closedBall (0 : V) 1) :=
  ENNReal.coe_toNNReal (measure_closedBall_lt_top.ne)

private lemma volume_closedBall_eq {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (x : V) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) =
      ((NNReal.mk (r ^ Module.finrank ℝ V) (pow_nonneg hr _) * unitBallVol V : ℝ≥0) : ℝ≥0∞) := by
  rw [Measure.addHaar_closedBall' volume x hr, ← ofNNReal_unitBallVol, ENNReal.coe_mul,
    ENNReal.ofReal_eq_coe_nnreal (pow_nonneg hr _)]

private lemma lintegral_enorm_le_of_closedBall {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E]
    {g : V → E} {x : V} {r : ℝ} (hr : 0 ≤ r) {C : ℝ≥0}
    (hsupp : ∀ y, r < dist x y → g y = 0)
    (hbound : ∀ y, ‖g y‖ ≤ C) :
    ∫⁻ y, ‖g y‖ₑ ∂volume ≤
      ((C * NNReal.mk (r ^ Module.finrank ℝ V) (pow_nonneg hr _) * unitBallVol V : ℝ≥0) :
        ℝ≥0∞) := by
  have hle : ∀ y, ‖g y‖ₑ ≤ (Metric.closedBall x r).indicator (fun _ ↦ (C : ℝ≥0∞)) y := by
    intro y
    by_cases hy : y ∈ Metric.closedBall x r
    · rw [Set.indicator_of_mem hy, eNorm_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
      exact hbound y
    · have hgt : r < dist x y := by
        rw [Metric.mem_closedBall, dist_comm, not_le] at hy
        exact hy
      rw [Set.indicator_of_notMem hy, hsupp y hgt, eNorm_zero]
  calc
    ∫⁻ y, ‖g y‖ₑ ∂volume
      ≤ ∫⁻ y, (Metric.closedBall x r).indicator (fun _ ↦ (C : ℝ≥0∞)) y ∂volume :=
        lintegral_mono hle
    _ = (C : ℝ≥0∞) * volume (Metric.closedBall x r) :=
        lintegral_indicator_const measurableSet_closedBall _
    _ = ((C * NNReal.mk (r ^ Module.finrank ℝ V) (pow_nonneg hr _) * unitBallVol V : ℝ≥0) :
          ℝ≥0∞) := by
        rw [volume_closedBall_eq x hr, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul,
          mul_assoc]

private lemma dyadic_scale_cancel (d : ℕ) (j : ℤ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (NNReal.mk (a * (2 : ℝ) ^ (-(d : ℝ) * j)) (mul_nonneg ha (Real.rpow_nonneg (by norm_num) _)) *
      NNReal.mk ((b * (2 : ℝ) ^ j) ^ d)
        (pow_nonneg (mul_nonneg hb (zpow_nonneg (by norm_num) _)) _) : ℝ≥0) =
      NNReal.mk (a * b ^ d) (mul_nonneg ha (pow_nonneg hb _)) := by
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk]
  have hpow : ((2 : ℝ) ^ j) ^ d = (2 : ℝ) ^ ((d : ℝ) * j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
      mul_comm (j : ℝ) d]
  have hcancel : (2 : ℝ) ^ (-(d : ℝ) * j) * (2 : ℝ) ^ ((d : ℝ) * j) = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_mul, neg_add_cancel, Real.rpow_zero]
  calc
    a * (2 : ℝ) ^ (-(d : ℝ) * j) * (b * (2 : ℝ) ^ j) ^ d
      = a * b ^ d * ((2 : ℝ) ^ (-(d : ℝ) * j) * ((2 : ℝ) ^ j) ^ d) := by
          rw [mul_pow]; ring
    _ = a * b ^ d * 1 := by rw [hpow, hcancel]
    _ = a * b ^ d := mul_one _

/-- A family of zero-mean smooth dyadic Calderón–Zygmund integral kernels on a finite-dimensional
real inner product space `V` acting on a complex Hilbert space `H`. -/
@[ext]
structure DyadicCZKernelFamily (V H : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The dyadic kernel piece `K_j(x, y)` at scale `j : ℤ`. -/
  kernels : ℤ → V → V → H →L[ℂ] H
  /-- The support radius scale `R > 0`. -/
  radius : ℝ
  /-- Positivity of the support radius scale `R`. -/
  radius_pos : 0 < radius
  /-- Pointwise size constant `C_0`. -/
  sizeConst : ℝ≥0
  /-- Hölder smoothness constant `C_1`. -/
  smoothConst : ℝ≥0
  /-- Hölder smoothness exponent `δ > 0`. -/
  delta : ℝ
  /-- Positivity of the Hölder exponent `δ`. -/
  delta_pos : 0 < delta
  /-- Joint strong measurability of each kernel piece `K_j`. -/
  stronglyMeasurable_kernels : ∀ j, StronglyMeasurable (Function.uncurry (kernels j))
  /-- Vanishing of `K_j(x, y)` outside distance `R · 2^j`. -/
  support_subset : ∀ j x y, radius * (2 : ℝ) ^ j < dist x y → kernels j x y = 0
  /-- Scale-normalized uniform bound `‖K_j(x, y)‖ ≤ C_0 2^{-d j}`. -/
  norm_le : ∀ j x y, ‖kernels j x y‖ ≤ sizeConst * (2 : ℝ) ^ (-(Module.finrank ℝ V : ℝ) * j)
  /-- Left-variable Hölder regularity at scale `2^j`. -/
  norm_sub_left_le : ∀ j x x' y,
    ‖kernels j x y - kernels j x' y‖ ≤
      smoothConst * (2 : ℝ) ^ (-(Module.finrank ℝ V : ℝ) * j) *
        (dist x x' / (2 : ℝ) ^ j) ^ delta
  /-- Right-variable Hölder regularity at scale `2^j`. -/
  norm_sub_right_le : ∀ j x y y',
    ‖kernels j x y - kernels j x y'‖ ≤
      smoothConst * (2 : ℝ) ^ (-(Module.finrank ℝ V : ℝ) * j) *
        (dist y y' / (2 : ℝ) ^ j) ^ delta
  /-- Left zero-mean cancellation `∫ K_j(x, y) dx = 0`. -/
  integral_left_eq_zero : ∀ j y, ∫ x, kernels j x y = 0
  /-- Right zero-mean cancellation `∫ K_j(x, y) dy = 0`. -/
  integral_right_eq_zero : ∀ j x, ∫ y, kernels j x y = 0

namespace DyadicCZKernelFamily

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Uniform Schur test bound for each dyadic kernel piece `F.kernels j`. -/
noncomputable def schurConst (F : DyadicCZKernelFamily V H) : ℝ≥0 :=
  F.sizeConst * NNReal.mk (F.radius ^ Module.finrank ℝ V) (pow_nonneg F.radius_pos.le _) *
    unitBallVol V

private lemma lintegral_kernel_bound (F : DyadicCZKernelFamily V H) (j : ℤ)
    {g : V → H →L[ℂ] H} {z : V}
    (hsupp : ∀ w, F.radius * (2 : ℝ) ^ j < dist z w → g w = 0)
    (hbound : ∀ w, ‖g w‖ ≤ F.sizeConst * (2 : ℝ) ^ (-(Module.finrank ℝ V : ℝ) * j)) :
    ∫⁻ w, ‖g w‖ₑ ∂volume ≤ F.schurConst := by
  let d := Module.finrank ℝ V
  let r := F.radius * (2 : ℝ) ^ j
  have hr : 0 ≤ r := mul_nonneg F.radius_pos.le (zpow_nonneg (by norm_num) _)
  let C : ℝ≥0 := NNReal.mk (F.sizeConst * (2 : ℝ) ^ (-(d : ℝ) * j))
    (mul_nonneg F.sizeConst.coe_nonneg (Real.rpow_nonneg (by norm_num) _))
  calc ∫⁻ w, ‖g w‖ₑ ∂volume
      ≤ ((C * NNReal.mk (r ^ d) (pow_nonneg hr _) * unitBallVol V : ℝ≥0) : ℝ≥0∞) :=
        lintegral_enorm_le_of_closedBall hr hsupp hbound
    _ = F.schurConst := by
        congr 1
        rw [schurConst, dyadic_scale_cancel d j F.sizeConst.coe_nonneg F.radius_pos.le]
        congr 1

private lemma lintegral_kernel_right_le (F : DyadicCZKernelFamily V H) (j : ℤ) (x : V) :
    ∫⁻ y, ‖F.kernels j x y‖ₑ ∂volume ≤ F.schurConst :=
  F.lintegral_kernel_bound j (F.support_subset j x) (F.norm_le j x)

private lemma lintegral_kernel_left_le (F : DyadicCZKernelFamily V H) (j : ℤ) (y : V) :
    ∫⁻ x, ‖F.kernels j x y‖ₑ ∂volume ≤ F.schurConst :=
  F.lintegral_kernel_bound j (fun x hx ↦ F.support_subset j x y (by rwa [dist_comm]))
    (fun x ↦ F.norm_le j x y)

private lemma integrable_kernel_right (F : DyadicCZKernelFamily V H) (j : ℤ) (x : V) :
    Integrable (fun y ↦ F.kernels j x y) volume :=
  ⟨(F.stronglyMeasurable_kernels j).comp_measurable
    (measurable_const.prodMk measurable_id) |>.aestronglyMeasurable,
    lt_of_le_of_lt (F.lintegral_kernel_right_le j x) ENNReal.coe_lt_top⟩

private lemma integrable_kernel_left (F : DyadicCZKernelFamily V H) (j : ℤ) (y : V) :
    Integrable (fun x ↦ F.kernels j x y) volume :=
  ⟨(F.stronglyMeasurable_kernels j).comp_measurable
    (measurable_id.prodMk measurable_const) |>.aestronglyMeasurable,
    lt_of_le_of_lt (F.lintegral_kernel_left_le j y) ENNReal.coe_lt_top⟩

/-- The `j`-th dyadic integral operator on `L²(V; H)` induced by `F.kernels j`. -/
noncomputable def pieceOp (F : DyadicCZKernelFamily V H) (j : ℤ) :
    Lp H 2 (volume : Measure V) →L[ℂ] Lp H 2 (volume : Measure V) :=
  TauCeti.integralOperatorLp (F.kernels j) 2
    (F.stronglyMeasurable_kernels j).aestronglyMeasurable
    (Filter.Eventually.of_forall (F.lintegral_kernel_right_le j))
    (Filter.Eventually.of_forall (F.lintegral_kernel_left_le j))

private noncomputable def adjointRealCLM : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) where
  toFun A := A†
  map_add' := map_add _
  map_smul' r A := by
    rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul, RingHom.id_apply]
  cont := ContinuousLinearMap.adjoint.continuous

private noncomputable def adjointFamily (F : DyadicCZKernelFamily V H)
    : DyadicCZKernelFamily V H where
  kernels j x y := (F.kernels j y x)†
  radius := F.radius
  radius_pos := F.radius_pos
  sizeConst := F.sizeConst
  smoothConst := F.smoothConst
  delta := F.delta
  delta_pos := F.delta_pos
  stronglyMeasurable_kernels j :=
    ContinuousLinearMap.adjoint.continuous.comp_stronglyMeasurable
      ((F.stronglyMeasurable_kernels j).comp_measurable measurable_swap)
  support_subset j x y h := by rw [F.support_subset j y x (by rwa [dist_comm]), map_zero]
  norm_le j x y := by rw [LinearIsometryEquiv.norm_map]; exact F.norm_le j y x
  norm_sub_left_le j x x' y := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]; exact F.norm_sub_right_le j y x x'
  norm_sub_right_le j x y y' := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]; exact F.norm_sub_left_le j y y' x
  integral_left_eq_zero j y := by
    simpa [adjointRealCLM, F.integral_right_eq_zero j y] using
      (adjointRealCLM (H := H)).integral_comp_comm (F.integrable_kernel_right j y)
  integral_right_eq_zero j x := by
    simpa [adjointRealCLM, F.integral_left_eq_zero j x] using
      (adjointRealCLM (H := H)).integral_comp_comm (F.integrable_kernel_left j x)

private lemma pieceOp_adjointFamily_eq (F : DyadicCZKernelFamily V H) (j : ℤ) :
    F.adjointFamily.pieceOp j = (F.pieceOp j)† :=
  (TauCeti.adjoint_integralOperatorLp
    (F.stronglyMeasurable_kernels j).aestronglyMeasurable
    (Filter.Eventually.of_forall (F.lintegral_kernel_right_le j))
    (Filter.Eventually.of_forall (F.lintegral_kernel_left_le j))).symm

private noncomputable def gramConstNNReal (F : DyadicCZKernelFamily V H) : ℝ≥0 :=
  F.smoothConst * F.sizeConst *
    NNReal.mk (F.radius ^ F.delta) (Real.rpow_nonneg F.radius_pos.le _) *
    (NNReal.mk (F.radius ^ Module.finrank ℝ V) (pow_nonneg F.radius_pos.le _) * unitBallVol V) *
    (NNReal.mk ((2 * F.radius) ^ Module.finrank ℝ V)
      (pow_nonneg (mul_nonneg (by norm_num) F.radius_pos.le) _) * unitBallVol V)

/-- Constant controlling the exponential off-diagonal Gram decay of `F.pieceOp`. -/
noncomputable def gramConst (F : DyadicCZKernelFamily V H) : ℝ :=
  (F.gramConstNNReal : ℝ)

/-- Nonnegativity of `F.gramConst`. -/
theorem gramConst_nonneg (F : DyadicCZKernelFamily V H) : 0 ≤ F.gramConst :=
  F.gramConstNNReal.coe_nonneg

private lemma norm_adjoint_comp_pieceOp_le_of_le (F : DyadicCZKernelFamily V H)
    {j k : ℤ} (hkj : k ≤ j) :
    ‖(F.pieceOp j)† ∘L F.pieceOp k‖ ≤ F.gramConst * (2 : ℝ) ^ (-F.delta * ((j : ℝ) - k)) := by
  let d := Module.finrank ℝ V
  let G : V → V → H →L[ℂ] H := fun z y ↦ ∫ x, (F.kernels j x z)† ∘L F.kernels k x y
  let decay : ℝ := (2 : ℝ) ^ (-F.delta * ((j : ℝ) - k))
  have hdecay_nn : 0 ≤ decay := Real.rpow_nonneg (by norm_num) _
  let C_mid : ℝ≥0 :=
    F.smoothConst * F.sizeConst *
      NNReal.mk (F.radius ^ F.delta) (Real.rpow_nonneg F.radius_pos.le _) *
      (NNReal.mk (F.radius ^ d) (pow_nonneg F.radius_pos.le _) * unitBallVol V) *
      NNReal.mk decay hdecay_nn
  have hG_supp : ∀ z y, 2 * F.radius * (2 : ℝ) ^ j < dist z y → G z y = 0 := by
    intro z y hdist
    have hint_zero : ∀ x, (F.kernels j x z)† ∘L F.kernels k x y = 0 := fun x ↦ by
      by_cases hxz : F.radius * (2 : ℝ) ^ j < dist x z
      · rw [F.support_subset j x z hxz, map_zero, ContinuousLinearMap.zero_comp]
      · push Not at hxz
        have h2kj : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ (by norm_num) hkj
        have hxy : F.radius * (2 : ℝ) ^ k < dist x y := by
          have htri : dist z y ≤ dist x z + dist x y := by
            rw [dist_comm x z]; exact dist_triangle z x y
          have hrad : F.radius * (2 : ℝ) ^ k ≤ F.radius * (2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left h2kj F.radius_pos.le
          linarith
        rw [F.support_subset k x y hxy, ContinuousLinearMap.comp_zero]
    simp [G, hint_zero]
  have hG_norm : ∀ z y, ‖G z y‖ ≤ (C_mid : ℝ) * (2 : ℝ) ^ (-(d : ℝ) * j) := by
    intro z y
    have hmean : ∫ x, (F.kernels j y z)† ∘L F.kernels k x y = 0 := by
      let L := ContinuousLinearMap.compL ℂ H H H (F.kernels j y z)†
      simpa [L, F.integral_left_eq_zero k y] using
        L.integral_comp_comm (F.integrable_kernel_left k y)
    have hG_eq : G z y = ∫ x, ((F.kernels j x z)† - (F.kernels j y z)†) ∘L F.kernels k x y := by
      have hsm_j : StronglyMeasurable (fun x ↦ (F.kernels j x z)†) :=
        ContinuousLinearMap.adjoint.continuous.comp_stronglyMeasurable
          ((F.stronglyMeasurable_kernels j).comp_measurable
            (measurable_id.prodMk measurable_const))
      have hsm_prod : StronglyMeasurable (fun x ↦ (F.kernels j x z)† ∘L F.kernels k x y) :=
        (ContinuousLinearMap.compL ℂ H H H).continuous₂.comp_stronglyMeasurable
          (hsm_j.prodMk ((F.stronglyMeasurable_kernels k).comp_measurable
            (measurable_id.prodMk measurable_const)))
      have hint1 : Integrable (fun x ↦ (F.kernels j x z)† ∘L F.kernels k x y) volume := by
        refine ((F.integrable_kernel_left k y).norm.const_mul
          (F.sizeConst * (2 : ℝ) ^ (-(d : ℝ) * j))).mono
          hsm_prod.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg F.sizeConst.coe_nonneg
          (Real.rpow_nonneg (by norm_num) _)) (norm_nonneg _))]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_right (F.norm_le j x z) (norm_nonneg _)
      have hint2 : Integrable (fun x ↦ (F.kernels j y z)† ∘L F.kernels k x y) volume :=
        (ContinuousLinearMap.compL ℂ H H H (F.kernels j y z)†).integrable_comp
          (F.integrable_kernel_left k y)
      have hsub := integral_sub hint1 hint2
      rw [hmean, sub_zero] at hsub
      simpa only [G, ContinuousLinearMap.sub_comp] using hsub.symm
    rw [hG_eq]
    let rk := F.radius * (2 : ℝ) ^ k
    have hrk : 0 ≤ rk := mul_nonneg F.radius_pos.le (zpow_nonneg (by norm_num) _)
    let C_int : ℝ≥0 :=
      NNReal.mk ((F.smoothConst : ℝ) * F.sizeConst * F.radius ^ F.delta * decay *
          (2 : ℝ) ^ (-(d : ℝ) * j) * (2 : ℝ) ^ (-(d : ℝ) * k))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          F.smoothConst.coe_nonneg F.sizeConst.coe_nonneg)
          (Real.rpow_nonneg F.radius_pos.le _)) hdecay_nn)
          (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg (by norm_num) _))
    have hlint :
        ∫⁻ x, ‖((F.kernels j x z)† - (F.kernels j y z)†) ∘L F.kernels k x y‖ₑ ∂volume ≤
          ((C_int * NNReal.mk (rk ^ d) (pow_nonneg hrk _) * unitBallVol V : ℝ≥0) : ℝ≥0∞) := by
      refine lintegral_enorm_le_of_closedBall (x := y) hrk (fun x hx ↦ ?_) (fun x ↦ ?_)
      · rw [F.support_subset k x y (by rwa [dist_comm] at hx), ContinuousLinearMap.comp_zero]
      · by_cases hxy : F.radius * (2 : ℝ) ^ k < dist x y
        · rw [F.support_subset k x y hxy, ContinuousLinearMap.comp_zero, norm_zero]
          exact C_int.coe_nonneg
        · push Not at hxy
          have hdiff : ‖(F.kernels j x z)† - (F.kernels j y z)†‖ ≤
              F.smoothConst * (2 : ℝ) ^ (-(d : ℝ) * j) * (dist x y / (2 : ℝ) ^ j) ^ F.delta := by
            rw [← map_sub, LinearIsometryEquiv.norm_map]; exact F.norm_sub_left_le j x y z
          have hratio : (dist x y / (2 : ℝ) ^ j) ^ F.delta ≤ F.radius ^ F.delta * decay := by
            have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) _
            have hdiv : dist x y / (2 : ℝ) ^ j ≤ F.radius * (2 : ℝ) ^ (-((j : ℝ) - k)) := by
              rw [div_le_iff₀ h2j_pos]
              have hpow_eq : (2 : ℝ) ^ (-((j : ℝ) - k)) * (2 : ℝ) ^ j = (2 : ℝ) ^ k := by
                rw [← Real.rpow_intCast (2 : ℝ) j, ← Real.rpow_add (by norm_num),
                  ← Real.rpow_intCast (2 : ℝ) k]; congr 1; ring
              calc dist x y ≤ F.radius * (2 : ℝ) ^ k := hxy
                _ = F.radius * ((2 : ℝ) ^ (-((j : ℝ) - k)) * (2 : ℝ) ^ j) := by rw [hpow_eq]
                _ = F.radius * (2 : ℝ) ^ (-((j : ℝ) - k)) * (2 : ℝ) ^ j := by ring
            calc (dist x y / (2 : ℝ) ^ j) ^ F.delta
                ≤ (F.radius * (2 : ℝ) ^ (-((j : ℝ) - k))) ^ F.delta :=
                  Real.rpow_le_rpow (div_nonneg dist_nonneg h2j_pos.le) hdiv F.delta_pos.le
              _ = F.radius ^ F.delta * ((2 : ℝ) ^ (-((j : ℝ) - k))) ^ F.delta :=
                  Real.mul_rpow F.radius_pos.le (Real.rpow_nonneg (by norm_num) _)
              _ = F.radius ^ F.delta * decay := by
                  rw [← Real.rpow_mul (by norm_num)]; congr 2; ring
          calc ‖((F.kernels j x z)† - (F.kernels j y z)†) ∘L F.kernels k x y‖
              ≤ ‖(F.kernels j x z)† - (F.kernels j y z)†‖ * ‖F.kernels k x y‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (F.smoothConst * (2 : ℝ) ^ (-(d : ℝ) * j) * (dist x y / (2 : ℝ) ^ j) ^ F.delta) *
                  (F.sizeConst * (2 : ℝ) ^ (-(d : ℝ) * k)) :=
                mul_le_mul hdiff (F.norm_le k x y) (norm_nonneg _)
                  (mul_nonneg (mul_nonneg F.smoothConst.coe_nonneg
                    (Real.rpow_nonneg (by norm_num) _))
                    (Real.rpow_nonneg (div_nonneg dist_nonneg (zpow_nonneg (by norm_num) _)) _))
            _ ≤ (F.smoothConst * (2 : ℝ) ^ (-(d : ℝ) * j) * (F.radius ^ F.delta * decay)) *
                  (F.sizeConst * (2 : ℝ) ^ (-(d : ℝ) * k)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hratio
                    (mul_nonneg F.smoothConst.coe_nonneg (Real.rpow_nonneg (by norm_num) _)))
                  (mul_nonneg F.sizeConst.coe_nonneg (Real.rpow_nonneg (by norm_num) _))
            _ = (C_int : ℝ) := by simp only [C_int, NNReal.coe_mk]; ring
    have hcancel_k :
        C_int * NNReal.mk (rk ^ d) (pow_nonneg hrk _) * unitBallVol V =
          C_mid * NNReal.mk ((2 : ℝ) ^ (-(d : ℝ) * j)) (Real.rpow_nonneg (by norm_num) _) := by
      have ha_nn : 0 ≤ (F.smoothConst : ℝ) * F.sizeConst * F.radius ^ F.delta * decay *
          (2 : ℝ) ^ (-(d : ℝ) * j) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg F.smoothConst.coe_nonneg
          F.sizeConst.coe_nonneg) (Real.rpow_nonneg F.radius_pos.le _)) hdecay_nn)
          (Real.rpow_nonneg (by norm_num) _)
      have hsc := congrArg NNReal.toReal (dyadic_scale_cancel d k ha_nn F.radius_pos.le)
      ext
      simp only [NNReal.coe_mul, C_int, C_mid, rk, NNReal.coe_mk] at hsc ⊢
      rw [hsc]; ring
    rw [hcancel_k] at hlint
    have hen := (eNorm_integral_le_lintegral_eNorm _).trans hlint
    rw [eNorm_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul, NNReal.coe_mk] at hen
    exact hen
  let rj := 2 * F.radius * (2 : ℝ) ^ j
  have hrj : 0 ≤ rj :=
    mul_nonneg (mul_nonneg (by norm_num) F.radius_pos.le) (zpow_nonneg (by norm_num) _)
  let B_op : ℝ≥0 := F.gramConstNNReal * NNReal.mk decay hdecay_nn
  have hcancel_j :
      (C_mid * NNReal.mk ((2 : ℝ) ^ (-(d : ℝ) * j)) (Real.rpow_nonneg (by norm_num) _)) *
        NNReal.mk (rj ^ d) (pow_nonneg hrj _) * unitBallVol V = B_op := by
    have hsc := congrArg NNReal.toReal (dyadic_scale_cancel d j (a := (C_mid : ℝ))
      (b := 2 * F.radius) C_mid.coe_nonneg (mul_nonneg (by norm_num) F.radius_pos.le))
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, rj] at hsc ⊢
    rw [hsc]
    simp only [B_op, gramConstNNReal, C_mid, NNReal.coe_mul, NNReal.coe_mk]; ring
  have hG_row : ∀ z : V, ∫⁻ y, ‖G z y‖ₑ ∂volume ≤ B_op := fun z ↦ by
    calc ∫⁻ y, ‖G z y‖ₑ ∂volume
        ≤ (((C_mid * NNReal.mk ((2 : ℝ) ^ (-(d : ℝ) * j)) (Real.rpow_nonneg (by norm_num) _)) *
            NNReal.mk (rj ^ d) (pow_nonneg hrj _) * unitBallVol V : ℝ≥0) : ℝ≥0∞) :=
          lintegral_enorm_le_of_closedBall hrj (hG_supp z) (hG_norm z)
      _ = (B_op : ℝ≥0∞) := by exact_mod_cast hcancel_j
  have hG_col : ∀ y : V, ∫⁻ z, ‖G z y‖ₑ ∂volume ≤ B_op := fun y ↦ by
    calc ∫⁻ z, ‖G z y‖ₑ ∂volume
        ≤ (((C_mid * NNReal.mk ((2 : ℝ) ^ (-(d : ℝ) * j)) (Real.rpow_nonneg (by norm_num) _)) *
            NNReal.mk (rj ^ d) (pow_nonneg hrj _) * unitBallVol V : ℝ≥0) : ℝ≥0∞) :=
          lintegral_enorm_le_of_closedBall hrj
            (fun z hz ↦ hG_supp z y (by rwa [dist_comm])) (fun z ↦ hG_norm z y)
      _ = (B_op : ℝ≥0∞) := by exact_mod_cast hcancel_j
  have hcomp_eq :
      (F.pieceOp j)† ∘L F.pieceOp k =
        TauCeti.integralOperatorLp G 2 _
          (Filter.Eventually.of_forall hG_row)
          (Filter.Eventually.of_forall hG_col) :=
    TauCeti.adjoint_comp_integralOperatorLp
      (F.stronglyMeasurable_kernels k).aestronglyMeasurable
      (Filter.Eventually.of_forall (F.lintegral_kernel_right_le k))
      (Filter.Eventually.of_forall (F.lintegral_kernel_left_le k))
      (F.stronglyMeasurable_kernels j).aestronglyMeasurable
      (Filter.Eventually.of_forall (F.lintegral_kernel_right_le j))
      (Filter.Eventually.of_forall (F.lintegral_kernel_left_le j))
      (Filter.Eventually.of_forall hG_row)
      (Filter.Eventually.of_forall hG_col)
  rw [hcomp_eq]
  calc ‖TauCeti.integralOperatorLp G 2 _ _ _‖
      ≤ ((max B_op B_op : ℝ≥0) : ℝ) := TauCeti.norm_integralOperatorLp_le_max
    _ = F.gramConst * decay := by
      simp only [B_op, gramConst, max_self, NNReal.coe_mul, NNReal.coe_mk]

/-- Exponential off-diagonal decay of `(F.pieceOp j)† ∘L F.pieceOp k` across dyadic scales. -/
theorem norm_adjoint_comp_pieceOp_le (F : DyadicCZKernelFamily V H) (j k : ℤ) :
    ‖(F.pieceOp j)† ∘L F.pieceOp k‖ ≤ F.gramConst * (2 : ℝ) ^ (-F.delta * |(j : ℝ) - k|) := by
  rcases le_total k j with hkj | hjk
  · have habs : |(j : ℝ) - k| = (j : ℝ) - k :=
      abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hkj))
    rw [habs]; exact F.norm_adjoint_comp_pieceOp_le_of_le hkj
  · have hadj : ‖(F.pieceOp j)† ∘L F.pieceOp k‖ = ‖(F.pieceOp k)† ∘L F.pieceOp j‖ := by
      rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    have habs : |(j : ℝ) - k| = (k : ℝ) - j := by
      rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hjk))
    rw [hadj, habs]; exact F.norm_adjoint_comp_pieceOp_le_of_le hjk

/-- Exponential off-diagonal decay of `F.pieceOp j ∘L (F.pieceOp k)†` across dyadic scales. -/
theorem norm_pieceOp_comp_adjoint_le (F : DyadicCZKernelFamily V H) (j k : ℤ) :
    ‖F.pieceOp j ∘L (F.pieceOp k)†‖ ≤ F.gramConst * (2 : ℝ) ^ (-F.delta * |(j : ℝ) - k|) := by
  have h := F.adjointFamily.norm_adjoint_comp_pieceOp_le j k
  rw [F.pieceOp_adjointFamily_eq j, F.pieceOp_adjointFamily_eq k,
    ContinuousLinearMap.adjoint_adjoint] at h
  exact h

/-- Explicit Cotlar–Knapp–Stein norm bound for a dyadic Calderón–Zygmund kernel family. -/
noncomputable def cotlarSteinBound (F : DyadicCZKernelFamily V H) : ℝ :=
  √F.gramConst * (2 * (1 - (2 : ℝ) ^ (-F.delta / 2))⁻¹)

/-- Nonnegativity of `F.cotlarSteinBound`. -/
theorem cotlarSteinBound_nonneg (F : DyadicCZKernelFamily V H) : 0 ≤ F.cotlarSteinBound := by
  have hlt : (2 : ℝ) ^ (-F.delta / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [F.delta_pos])
  exact mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr hlt.le)))

private lemma sum_zpow_natAbs_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (j : ℤ) (s : Finset ℤ) :
    ∑ k ∈ s, r ^ (j - k).natAbs ≤ 2 * (1 - r)⁻¹ := by
  let t : Finset ℕ := s.image (fun k ↦ (j - k).natAbs)
  have hfiber : ∀ n ∈ t,
      (∑ k ∈ s with (j - k).natAbs = n, r ^ (j - k).natAbs) ≤ 2 * r ^ n := by
    intro n _
    have hsub : (s.filter fun k ↦ (j - k).natAbs = n) ⊆
        ({j - (n : ℤ), j + (n : ℤ)} : Finset ℤ) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq (j - k) with hpos | hneg
      · left; omega
      · right; omega
    calc
      ∑ k ∈ s with (j - k).natAbs = n, r ^ (j - k).natAbs
        = ∑ _ ∈ s.filter (fun k ↦ (j - k).natAbs = n), r ^ n := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [(Finset.mem_filter.mp hk).2]
      _ ≤ ∑ _ ∈ ({j - (n : ℤ), j + (n : ℤ)} : Finset ℤ), r ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0 _
      _ ≤ 2 * r ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ({j - (n : ℤ), j + (n : ℤ)} : Finset ℤ).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (pow_nonneg hr0 _)
  calc
    ∑ k ∈ s, r ^ (j - k).natAbs
      = ∑ n ∈ t, ∑ k ∈ s with (j - k).natAbs = n, r ^ (j - k).natAbs := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun k ↦ (j - k).natAbs)
          (fun k hk ↦ Finset.mem_image_of_mem (fun k ↦ (j - k).natAbs) hk)]
    _ ≤ ∑ n ∈ t, 2 * r ^ n := Finset.sum_le_sum hfiber
    _ = 2 * ∑ n ∈ t, r ^ n := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (1 - r)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum t fun _ _ ↦ pow_nonneg hr0 _

private lemma sum_sqrt_gram_le (F : DyadicCZKernelFamily V H)
    {α : Type*} [NormedAddCommGroup α] {G : ℤ → ℤ → α}
    (hG : ∀ j k, ‖G j k‖ ≤ F.gramConst * (2 : ℝ) ^ (-F.delta * |(j : ℝ) - k|))
    (j : ℤ) (s : Finset ℤ) :
    ∑ k ∈ s, √‖G j k‖ ≤ F.cotlarSteinBound := by
  let r : ℝ := (2 : ℝ) ^ (-F.delta / 2)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [F.delta_pos])
  have hterm : ∀ k ∈ s, √‖G j k‖ ≤ √F.gramConst * r ^ (j - k).natAbs := by
    intro k _
    have habs : |(j : ℝ) - k| = ((j - k).natAbs : ℝ) := by
      rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hpow : (2 : ℝ) ^ (-F.delta * |(j : ℝ) - k|) = (r ^ (j - k).natAbs) ^ 2 := by
      dsimp [r]
      rw [habs, ← Real.rpow_natCast ((2 : ℝ) ^ (-F.delta / 2)),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    calc √‖G j k‖
        ≤ √(F.gramConst * (2 : ℝ) ^ (-F.delta * |(j : ℝ) - k|)) := Real.sqrt_le_sqrt (hG j k)
      _ = √F.gramConst * √((r ^ (j - k).natAbs) ^ 2) := by
          rw [hpow, Real.sqrt_mul F.gramConst_nonneg]
      _ = √F.gramConst * r ^ (j - k).natAbs := by rw [Real.sqrt_sq (pow_nonneg hr0 _)]
  calc ∑ k ∈ s, √‖G j k‖
      ≤ ∑ k ∈ s, √F.gramConst * r ^ (j - k).natAbs := Finset.sum_le_sum hterm
    _ = √F.gramConst * ∑ k ∈ s, r ^ (j - k).natAbs := (Finset.mul_sum _ _ _).symm
    _ ≤ √F.gramConst * (2 * (1 - r)⁻¹) :=
        mul_le_mul_of_nonneg_left (sum_zpow_natAbs_le hr0 hr1 j s) (Real.sqrt_nonneg _)
    _ = F.cotlarSteinBound := rfl

/-- **Strong operator topology convergence of zero-mean smooth dyadic Calderón–Zygmund pieces.**
For any `DyadicCZKernelFamily V H`, the dyadic operators `F.pieceOp j` converge in the strong
operator topology on `L²(V; H)` to a bounded linear operator `S` with `‖S‖ ≤ F.cotlarSteinBound`. -/
theorem exists_cotlarStein_sum (F : DyadicCZKernelFamily V H) :
    ∃ S : Lp H 2 (volume : Measure V) →L[ℂ] Lp H 2 (volume : Measure V),
      ‖S‖ ≤ F.cotlarSteinBound ∧ ∀ f, HasSum (fun j ↦ F.pieceOp j f) (S f) := by
  have hconv := cotlarStein_series_convergence F.cotlarSteinBound_nonneg F.cotlarSteinBound_nonneg
    (F.sum_sqrt_gram_le F.norm_adjoint_comp_pieceOp_le)
    (F.sum_sqrt_gram_le F.norm_pieceOp_comp_adjoint_le)
  rwa [Real.sqrt_mul_self F.cotlarSteinBound_nonneg] at hconv

end DyadicCZKernelFamily

end DyadicCalderonZygmund

section SharpnessWitnesses

open MeasureTheory

/-- Rank-one bounded linear operator `x ↦ ⟪u, x⟫_𝕜 • v` between inner product spaces. -/
@[expose] noncomputable def rankOneOp {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (u : E) (v : F) : E →L[𝕜] F :=
  (InnerProductSpace.toDualMap 𝕜 E u).smulRight v

@[simp, grind =]
theorem rankOneOp_apply {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (u : E) (v : F) (x : E) :
    rankOneOp (𝕜 := 𝕜) u v x = ⟪u, x⟫_𝕜 • v :=
  rfl

private lemma adjoint_rankOneOp {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (u : E) (v : F) :
    (rankOneOp (𝕜 := 𝕜) u v)† = rankOneOp (𝕜 := 𝕜) v u := by
  ext y; apply ext_inner_left (𝕜 := 𝕜) (E := E); intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [rankOneOp_apply, inner_smul_left, inner_smul_right]
  rw [← inner_conj_symm x u, starRingEnd_apply]; ring

private lemma rankOneOp_comp_rankOneOp {𝕜 E F G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    (u₂ : F) (v₂ : G) (u₁ : E) (v₁ : F) :
    rankOneOp (𝕜 := 𝕜) u₂ v₂ ∘L rankOneOp (𝕜 := 𝕜) u₁ v₁ =
      ⟪u₂, v₁⟫_𝕜 • rankOneOp (𝕜 := 𝕜) u₁ v₂ := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, smul_apply, rankOneOp_apply, inner_smul_right,
    smul_smul]
  ring_nf

private lemma norm_rankOneOp_self {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {u : E} (hu : ‖u‖ = 1) :
    ‖rankOneOp (𝕜 := 𝕜) u u‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [rankOneOp_apply, norm_smul, hu, mul_one, one_mul]
    exact (norm_inner_le_norm u x).trans (by rw [hu, one_mul])
  · have h := (rankOneOp (𝕜 := 𝕜) u u).le_opNorm u
    rw [rankOneOp_apply, hu, mul_one, inner_self_eq_norm_sq_to_K, hu] at h
    simpa [hu] using h

/-- **Sharpness witness for the Cotlar–Knapp–Stein bound.**
A nonempty finite family of rank-one partial isometries `x ↦ ⟪e i, x⟫ • f i` between orthonormal
systems is almost orthogonal with `A = 1`, `B = 1` and achieves equality
`‖∑ i ∈ s, T i‖ = √(1 * 1) = 1`. -/
theorem orthogonalRankOne_cotlarStein_eq
    {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (s : Finset ι) (hs : s.Nonempty) (e : ι → E) (f : ι → F)
    (he : Orthonormal 𝕜 e) (hf : Orthonormal 𝕜 f) :
    IsAlmostOrthogonal (fun i ↦ rankOneOp (𝕜 := 𝕜) (e i) (f i)) 1 1 ∧
      ‖∑ i ∈ s, rankOneOp (𝕜 := 𝕜) (e i) (f i)‖ = √(1 * 1) := by
  classical
  let T : ι → E →L[𝕜] F := fun i ↦ rankOneOp (𝕜 := 𝕜) (e i) (f i)
  have hao : IsAlmostOrthogonal T 1 1 := by
    refine ⟨zero_le_one, zero_le_one, fun i t ↦ ?_, fun i t ↦ ?_⟩
    · have hterm : ∀ j ∈ t, √‖(T i)† ∘L T j‖ = if j = i then 1 else 0 := by
        intro j _
        simp only [T, adjoint_rankOneOp, rankOneOp_comp_rankOneOp]
        split_ifs with hji
        · subst hji; rw [inner_self_eq_norm_sq_to_K, hf.1 j]; simp [norm_rankOneOp_self (he.1 j)]
        · rw [hf.2 (Ne.symm hji)]; simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs <;> norm_num
    · have hterm : ∀ j ∈ t, √‖T i ∘L (T j)†‖ = if j = i then 1 else 0 := by
        intro j _
        simp only [T, adjoint_rankOneOp, rankOneOp_comp_rankOneOp]
        split_ifs with hji
        · subst hji; rw [inner_self_eq_norm_sq_to_K, he.1 j]; simp [norm_rankOneOp_self (hf.1 j)]
        · rw [he.2 (Ne.symm hji)]; simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs <;> norm_num
  refine ⟨hao, le_antisymm ?_ ?_⟩
  · exact cotlarStein_finite_opNorm_le s zero_le_one zero_le_one
      (fun i _ ↦ hao.2.2.1 i s) (fun i _ ↦ hao.2.2.2 i s)
  · obtain ⟨i₀, hi₀⟩ := hs
    have happly : (∑ i ∈ s, T i) (e i₀) = f i₀ := by
      rw [sum_apply]
      have hterm : ∀ i ∈ s, T i (e i₀) = if i = i₀ then f i₀ else 0 := by
        intro i _
        simp only [T, rankOneOp_apply]
        split_ifs with hii
        · subst hii; rw [inner_self_eq_norm_sq_to_K, he.1 i]; simp
        · rw [he.2 hii]; simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hi₀]
    have hnorm := (∑ i ∈ s, T i).le_opNorm (e i₀)
    rw [happly, hf.1 i₀, he.1 i₀, mul_one] at hnorm
    simpa using hnorm

private noncomputable def stdBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def stdWavelet (z : ℝ) : ℝ :=
  (stdBump : ℝ → ℝ) z - 2⁻¹ * (stdBump : ℝ → ℝ) (2⁻¹ * z)

private lemma stdWavelet_support {z : ℝ} (hz : 2 < |z|) : stdWavelet z = 0 := by
  have h1 : z ∉ Function.support (stdBump : ℝ → ℝ) := by
    rw [stdBump.support_eq, Metric.mem_ball, dist_zero_right]
    change ¬|z| < 1; linarith
  have h2 : 2⁻¹ * z ∉ Function.support (stdBump : ℝ → ℝ) := by
    rw [stdBump.support_eq, Metric.mem_ball, dist_zero_right]
    change ¬|2⁻¹ * z| < 1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; linarith
  simp [stdWavelet, Function.notMem_support.mp h1, Function.notMem_support.mp h2]

private lemma stdWavelet_integral_eq_zero : ∫ z : ℝ, stdWavelet z = 0 := by
  have hint1 : Integrable (stdBump : ℝ → ℝ) volume :=
    stdBump.continuous.integrable_of_hasCompactSupport stdBump.hasCompactSupport
  have hint2 : Integrable (fun z : ℝ ↦ 2⁻¹ * (stdBump : ℝ → ℝ) (2⁻¹ * z)) volume :=
    (hint1.comp_mul_left' (by norm_num : (2⁻¹ : ℝ) ≠ 0)).const_mul 2⁻¹
  simp only [stdWavelet]
  rw [integral_sub hint1 hint2, integral_const_mul,
    Measure.integral_comp_mul_left (stdBump : ℝ → ℝ) 2⁻¹]
  have habs : |(2⁻¹ : ℝ)⁻¹| = 2 := by norm_num
  rw [habs, smul_eq_mul]; ring

private lemma exists_stdWavelet_bounds :
    ∃ (M L : ℝ≥0), (∀ z, |stdWavelet z| ≤ M) ∧ LipschitzWith L stdWavelet := by
  obtain ⟨L₀, hL₀⟩ :=
    stdBump.contDiff.lipschitzWith_of_hasCompactSupport stdBump.hasCompactSupport one_ne_zero
  have hb1 : (stdBump : ℝ → ℝ) 1 = 0 := by
    rw [← Function.notMem_support, stdBump.support_eq, Metric.mem_ball, dist_zero_right]
    change ¬|(1 : ℝ)| < 1; norm_num
  have hM₀ : ∀ x : ℝ, |(stdBump : ℝ → ℝ) x| ≤ 2 * L₀ := by
    intro x
    by_cases hx : |x| < 1
    · have hdist : dist x 1 ≤ 2 := by
        rw [Real.dist_eq]
        calc |x - 1| ≤ |x| + |1| := abs_sub x 1
          _ ≤ 2 := by norm_num; linarith
      have hlip := hL₀.dist_le_mul x 1
      rw [hb1, Real.dist_eq, sub_zero] at hlip
      exact hlip.trans ((mul_le_mul_of_nonneg_left hdist L₀.coe_nonneg).trans (by rw [mul_comm]))
    · have hsupp : x ∉ Function.support (stdBump : ℝ → ℝ) := by
        rw [stdBump.support_eq, Metric.mem_ball, dist_zero_right]; exact hx
      rw [Function.notMem_support.mp hsupp, abs_zero]; positivity
  refine ⟨NNReal.mk (3 * L₀) (by positivity), L₀ + NNReal.mk 4⁻¹ (by norm_num) * L₀,
    fun z ↦ ?_, ?_⟩
  · calc |stdWavelet z|
        ≤ |(stdBump : ℝ → ℝ) z| + |2⁻¹ * (stdBump : ℝ → ℝ) (2⁻¹ * z)| := abs_sub _ _
      _ = |(stdBump : ℝ → ℝ) z| + 2⁻¹ * |(stdBump : ℝ → ℝ) (2⁻¹ * z)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      _ ≤ 2 * L₀ + 2⁻¹ * (2 * L₀) :=
          add_le_add (hM₀ z) (mul_le_mul_of_nonneg_left (hM₀ _) (by norm_num))
      _ = (NNReal.mk (3 * L₀) (by positivity) : ℝ) := by simp only [NNReal.coe_mk]; ring
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 := hL₀.dist_le_mul x y
    have h2 := hL₀.dist_le_mul (2⁻¹ * x) (2⁻¹ * y)
    have hscaled : |2⁻¹ * x - 2⁻¹ * y| = 2⁻¹ * |x - y| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    simp only [Real.dist_eq] at h1 h2 ⊢
    rw [hscaled] at h2
    calc |stdWavelet x - stdWavelet y|
        = |((stdBump : ℝ → ℝ) x - (stdBump : ℝ → ℝ) y) -
            2⁻¹ * ((stdBump : ℝ → ℝ) (2⁻¹ * x) - (stdBump : ℝ → ℝ) (2⁻¹ * y))| := by
          simp only [stdWavelet]; ring_nf
      _ ≤ |(stdBump : ℝ → ℝ) x - (stdBump : ℝ → ℝ) y| +
            |2⁻¹ * ((stdBump : ℝ → ℝ) (2⁻¹ * x) - (stdBump : ℝ → ℝ) (2⁻¹ * y))| := abs_sub _ _
      _ = |(stdBump : ℝ → ℝ) x - (stdBump : ℝ → ℝ) y| +
            2⁻¹ * |(stdBump : ℝ → ℝ) (2⁻¹ * x) - (stdBump : ℝ → ℝ) (2⁻¹ * y)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      _ ≤ L₀ * |x - y| + 2⁻¹ * (L₀ * (2⁻¹ * |x - y|)) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ = ↑(L₀ + NNReal.mk 4⁻¹ (by norm_num) * L₀) * |x - y| := by
          simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]; ring

private lemma stdWavelet_scaled_sub_le (j : ℤ) {a b : ℝ} :
    ‖(((2 : ℝ) ^ (-j) * stdWavelet ((2 : ℝ) ^ (-j) * a) : ℝ) • ContinuousLinearMap.id ℂ ℂ) -
        (((2 : ℝ) ^ (-j) * stdWavelet ((2 : ℝ) ^ (-j) * b) : ℝ) •
          ContinuousLinearMap.id ℂ ℂ)‖ ≤
      Classical.choose (Classical.choose_spec exists_stdWavelet_bounds) *
        (2 : ℝ) ^ (-(Module.finrank ℝ ℝ : ℝ) * j) * (|a - b| / (2 : ℝ) ^ j) ^ (1 : ℝ) := by
  have hL := (Classical.choose_spec (Classical.choose_spec exists_stdWavelet_bounds)).2
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  rw [← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
    ← mul_sub, abs_mul, abs_of_pos (zpow_pos (by norm_num) _), Real.rpow_one, hfin, neg_one_mul]
  have hlip := hL.dist_le_mul ((2 : ℝ) ^ (-j) * a) ((2 : ℝ) ^ (-j) * b)
  simp only [Real.dist_eq] at hlip
  rw [← mul_sub, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-j))] at hlip
  calc
    (2 : ℝ) ^ (-j) * |stdWavelet ((2 : ℝ) ^ (-j) * a) - stdWavelet ((2 : ℝ) ^ (-j) * b)|
      ≤ (2 : ℝ) ^ (-j) * (Classical.choose (Classical.choose_spec exists_stdWavelet_bounds) *
          ((2 : ℝ) ^ (-j) * |a - b|)) :=
        mul_le_mul_of_nonneg_left hlip (zpow_nonneg (by norm_num) _)
    _ = Classical.choose (Classical.choose_spec exists_stdWavelet_bounds) *
          (2 : ℝ) ^ (-(j : ℝ)) * (|a - b| / (2 : ℝ) ^ j) := by
        rw [zpow_neg, inv_mul_eq_div, Real.rpow_neg (by norm_num), Real.rpow_intCast,
          inv_eq_one_div]; ring

/-- Concrete non-vacuous smooth zero-mean dyadic Calderón–Zygmund kernel family on `ℝ` acting on
`ℂ`, constructed from a smooth compactly supported difference of dyadic bump functions. -/
noncomputable def smoothDyadicCZKernelFamily : DyadicCZKernelFamily ℝ ℂ where
  kernels j x y :=
    ((2 : ℝ) ^ (-j) * stdWavelet ((2 : ℝ) ^ (-j) * (x - y)) : ℝ) •
      ContinuousLinearMap.id ℂ ℂ
  radius := 2
  radius_pos := by norm_num
  sizeConst := Classical.choose exists_stdWavelet_bounds
  smoothConst := Classical.choose (Classical.choose_spec exists_stdWavelet_bounds)
  delta := 1
  delta_pos := zero_lt_one
  stronglyMeasurable_kernels j := by
    have hw : Continuous stdWavelet :=
      (Classical.choose_spec (Classical.choose_spec exists_stdWavelet_bounds)).2.continuous
    exact ((continuous_const.mul (hw.comp (continuous_const.mul
      (continuous_fst.sub continuous_snd)))).smul continuous_const).stronglyMeasurable
  support_subset j x y hdist := by
    rw [Real.dist_eq] at hdist
    have hgt : 2 < |(2 : ℝ) ^ (-j) * (x - y)| := by
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num) _), zpow_neg, inv_mul_eq_div,
        lt_div_iff₀ (zpow_pos (by norm_num) _)]
      exact hdist
    rw [stdWavelet_support hgt, mul_zero, zero_smul]
  norm_le j x y := by
    have hM := (Classical.choose_spec (Classical.choose_spec exists_stdWavelet_bounds)).1
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (zpow_pos (by norm_num) _)]
    have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
    rw [hfin, neg_one_mul, ← Real.rpow_intCast, Int.cast_neg, mul_comm _ ((2 : ℝ) ^ (-(j : ℝ)))]
    exact mul_le_mul_of_nonneg_left (hM _) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  norm_sub_left_le j x x' y := by
    have h := stdWavelet_scaled_sub_le j (a := x - y) (b := x' - y)
    rwa [sub_sub_sub_cancel_right, ← Real.dist_eq] at h
  norm_sub_right_le j x y y' := by
    have h := stdWavelet_scaled_sub_le j (a := x - y) (b := x - y')
    rwa [sub_sub_sub_cancel_left, abs_sub_comm, ← Real.dist_eq] at h
  integral_left_eq_zero j y := by
    rw [integral_smul_const, integral_const_mul,
      integral_sub_right_eq_self (fun u : ℝ ↦ stdWavelet ((2 : ℝ) ^ (-j) * u)) y,
      Measure.integral_comp_mul_left stdWavelet ((2 : ℝ) ^ (-j)), stdWavelet_integral_eq_zero]
    simp
  integral_right_eq_zero j x := by
    have hrew : (fun y : ℝ ↦ stdWavelet ((2 : ℝ) ^ (-j) * (x - y))) =
        fun y : ℝ ↦ stdWavelet ((-(2 : ℝ) ^ (-j)) * (y - x)) := by
      ext y; congr 1; ring
    rw [integral_smul_const, integral_const_mul, hrew,
      integral_sub_right_eq_self (fun u : ℝ ↦ stdWavelet ((-(2 : ℝ) ^ (-j)) * u)) x,
      Measure.integral_comp_mul_left stdWavelet (-(2 : ℝ) ^ (-j)), stdWavelet_integral_eq_zero]
    simp

/-- **Negative sharpness witness.**
The constant family `T_n = id` on `ℂ` fails `IsAlmostOrthogonal` for every pair `(A, B)`, showing
that off-diagonal Gram decay is essential for Cotlar–Knapp–Stein summability. -/
theorem not_isAlmostOrthogonal_const_id :
    ¬ ∃ A B : ℝ, IsAlmostOrthogonal (fun _ : ℕ ↦ ContinuousLinearMap.id ℂ ℂ) A B := by
  rintro ⟨A, B, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt A
  have hsum := h.2.2.1 0 (Finset.range n)
  have h1 : ∀ j ∈ Finset.range n,
      √‖(ContinuousLinearMap.id ℂ ℂ)† ∘L ContinuousLinearMap.id ℂ ℂ‖ = 1 := fun _ _ ↦ by simp
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  linarith

end SharpnessWitnesses

end CalderonZygmund
