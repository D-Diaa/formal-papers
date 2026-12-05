module

public import PaperLib.Analysis.Matrix.TensorIntegral.DividedDifference
public import PaperLib.LinearAlgebra.Tensor.BipartiteEinstein

import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Double and Triple Spectral Tensor Integrals on Hermitian Bipartite Tensors

This module develops `doubleTensorIntegral` and `tripleTensorIntegral` on square bipartite
Euclidean tensors `BipartiteTensor 𝕜 I I`, proving eigen-decomposition independence, algebraic laws,
joint continuity via Stone–Weierstrass, Borel measurability, divided-difference perturbation
identities, and directional Fréchet derivative limits, all under standard Lean axioms.

## Main definitions

* `PaperLib.BipartiteTensor.doubleTensorIntegral`, `PaperLib.BipartiteTensor.tripleTensorIntegral`

## Main results

* Divided-difference regularity: `PaperLib.Real.measurable_dividedDiff₁`,
  `PaperLib.Real.continuous_dividedDiff₂`.
* Spectral expansion & basis independence:
  `PaperLib.BipartiteTensor.{doubleTensorIntegral_def, doubleTensorIntegral_of_not_isHermitian,
  sum_smul_rankOne_eq_of_eigenDecomp, doubleTensorIntegral_eq_sum, tripleTensorIntegral_def,
  tripleTensorIntegral_of_not_isHermitian, tripleTensorIntegral_eq_sum}`.
* Algebraic laws: `PaperLib.BipartiteTensor.{doubleTensorIntegral_one,
  doubleTensorIntegral_zero_left, doubleTensorIntegral_add_left, doubleTensorIntegral_smul_left,
  doubleTensorIntegral_real_smul_left, doubleTensorIntegral_neg_left,
  doubleTensorIntegral_sub_left, doubleTensorIntegral_add_fun, doubleTensorIntegral_smul_fun,
  doubleTensorIntegral_sub_fun, doubleTensorIntegral_comp, doubleTensorIntegral_mul_const,
  inner_toEuclideanLin_doubleTensorIntegral, tripleTensorIntegral_mul_const}`.
* Continuity & measurability:
  `PaperLib.BipartiteTensor.{continuousOn_doubleTensorIntegral_of_continuous,
  continuousOn_tripleTensorIntegral_of_continuous, measurable_doubleTensorIntegral,
  measurable_tripleTensorIntegral}`.
* Perturbations & derivatives: `PaperLib.BipartiteTensor.{cfcTensor_sub_cfcTensor,
  mul_cfcTensor_sub_cfcTensor_mul, cfcTensor_mul_sub_mul_cfcTensor,
  doubleTensorIntegral_sub_doubleTensorIntegral_left,
  doubleTensorIntegral_sub_doubleTensorIntegral_right,
  doubleTensorIntegral_sub_doubleTensorIntegral, tendsto_smul_cfcTensor_sub,
  tendsto_smul_mul_cfcTensor_sub_quasi, doubleTensorIntegral_dividedDiff₁_sq,
  orderFourHermitianWitness_doubleTensorIntegral_sq}`.

## References

* R. Bhatia, *Matrix Analysis* (Springer, 1997, `doi:10.1007/978-1-4612-0653-8`);
  *Positive Definite Matrices* (Princeton, 2007, `doi:10.1515/9781400827787`).
* M. Sh. Birman & M. Solomyak, *Double Operator Integrals in a Hilbert Space* (IEOT, 2003,
  `doi:10.1007/s00020-003-1157-8`).
* V. V. Peller, *Multiple operator integrals and higher operator derivatives* (JFA, 2006,
  `doi:10.1016/j.jfa.2005.09.003`); D. Potapov & F. Sukochev, *Operator-Lipschitz functions in
  Schatten-von Neumann classes* (Acta Math., 2011, `doi:10.1007/s11511-012-0072-8`).
-/

public section

open Filter MeasureTheory Set
open PaperLib.Real
open scoped ContDiff InnerProductSpace Topology

/-! ### Real-analysis measurability and continuity of divided differences -/

namespace PaperLib.Real

/-- For differentiable `f : ℝ → ℝ`, `(x, y) ↦ dividedDiff₁ f x y` is Borel measurable. -/
@[fun_prop]
theorem measurable_dividedDiff₁ {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    Measurable (fun p : ℝ × ℝ ↦ dividedDiff₁ f p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ dividedDiff₁ f p.1 p.2) =
      fun p : ℝ × ℝ ↦ if p.1 = p.2 then deriv f p.1 else (f p.1 - f p.2) / (p.1 - p.2) := by
    ext p; exact dividedDiff₁_def f p.1 p.2
  rw [heq]
  exact Measurable.ite (isClosed_eq continuous_fst continuous_snd).measurableSet
    ((measurable_deriv f).comp measurable_fst)
    (((hf.continuous.measurable.comp measurable_fst).sub
      (hf.continuous.measurable.comp measurable_snd)).div (measurable_fst.sub measurable_snd))

/-- For `C²` `f : ℝ → ℝ`, `(x, y, z) ↦ dividedDiff₂ f x y z` is jointly continuous. -/
@[continuity, fun_prop]
theorem continuous_dividedDiff₂ {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ dividedDiff₂ f p.1 p.2.1 p.2.2) := by
  let G : ((ℝ × ℝ × ℝ) × ℝ) × ℝ → ℝ := fun q ↦
    (1 - q.1.2) * iteratedDeriv 2 f
      ((1 - q.1.2) * ((1 - q.2) * q.1.1.1 + q.2 * q.1.1.2.1) + q.1.2 * q.1.1.2.2)
  have hG : Continuous G :=
    (continuous_const.sub continuous_fst.snd).mul
      ((hf.continuous_iteratedDeriv' 2).comp (by fun_prop))
  have hH : Continuous (fun r : (ℝ × ℝ × ℝ) × ℝ ↦ ∫ u in (0 : ℝ)..1, G (r, u)) :=
    contDiff_zero.mp ((contDiff_zero.mpr hG).parametric_intervalIntegral)
  have hI : Continuous (fun p : ℝ × ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, G ((p, t), u)) :=
    contDiff_zero.mp ((contDiff_zero.mpr hH).parametric_intervalIntegral)
  refine hI.congr fun p ↦ ?_
  rw [dividedDiff₂_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  by_cases ht : 1 - t = 0
  · simp [G, ht]
  · have hcomp := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun s ↦ iteratedDeriv 2 f ((1 - s - t) * p.1 + s * p.2.1 + t * p.2.2)) ht
    rw [zero_mul, one_mul, smul_eq_mul] at hcomp
    have heq_u : (fun u : ℝ ↦ G ((p, t), u)) = fun u : ℝ ↦
        (1 - t) * iteratedDeriv 2 f
          ((1 - u * (1 - t) - t) * p.1 + u * (1 - t) * p.2.1 + t * p.2.2) := by
      ext u; dsimp only [G]; congr 2; ring
    rw [intervalIntegral.integral_congr fun u _ ↦ congrFun heq_u u,
      intervalIntegral.integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

end PaperLib.Real

namespace PaperLib.BipartiteTensor

open _root_.BipartiteTensor

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} {I : Fin N → ℕ}

/-! ### 1. Definitions and Eigen-Decomposition Independence -/

section Definitions

private lemma dite_prop_pos {P : Prop} {α : Type*} (h : P) (t : P → α) (e : α) :
    @dite α P (Classical.propDecidable P) t (fun _ ↦ e) = t h := by
  cases Classical.propDecidable P <;> [exact absurd h ‹_›; rfl]

private lemma dite_prop_neg {P : Prop} {α : Type*} (h : ¬P) (t : P → α) (e : α) :
    @dite α P (Classical.propDecidable P) t (fun _ ↦ e) = e := by
  cases Classical.propDecidable P <;> [rfl; exact absurd ‹_› h]

/-- Double spectral tensor integral `doubleTensorIntegral ψ A B X` of `ψ : ℝ → ℝ → ℝ` against
Hermitian tensors `A, B : BipartiteTensor 𝕜 I I` applied to `X`. -/
@[irreducible]
noncomputable def doubleTensorIntegral (ψ : ℝ → ℝ → ℝ)
    (A B X : BipartiteTensor 𝕜 I I) : BipartiteTensor 𝕜 I I :=
  @dite _ (A.IsHermitian ∧ B.IsHermitian) (Classical.propDecidable _)
    (fun h ↦
      let u := h.1.exists_eigenDecomp.choose
      let v := h.2.exists_eigenDecomp.choose
      ∑ i, ∑ j, (ψ (h.1.eigenvalues₀ i) (h.2.eigenvalues₀ j) : 𝕜) •
        ((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j)))
    (fun _ ↦ 0)

/-- Definitional unfolding of `doubleTensorIntegral`. -/
theorem doubleTensorIntegral_def (ψ : ℝ → ℝ → ℝ) (A B X : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral ψ A B X =
      @dite _ (A.IsHermitian ∧ B.IsHermitian) (Classical.propDecidable _)
        (fun h ↦
          let u := h.1.exists_eigenDecomp.choose
          let v := h.2.exists_eigenDecomp.choose
          ∑ i, ∑ j, (ψ (h.1.eigenvalues₀ i) (h.2.eigenvalues₀ j) : 𝕜) •
            ((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j)))
        (fun _ ↦ 0) := by
  unfold doubleTensorIntegral; rfl

/-- `doubleTensorIntegral ψ A B X` vanishes when `A` and `B` are not both Hermitian. -/
theorem doubleTensorIntegral_of_not_isHermitian (ψ : ℝ → ℝ → ℝ)
    {A B : BipartiteTensor 𝕜 I I} (h : ¬(A.IsHermitian ∧ B.IsHermitian))
    (X : BipartiteTensor 𝕜 I I) : doubleTensorIntegral ψ A B X = 0 := by
  rw [doubleTensorIntegral_def, dite_prop_neg h]

/-- Independence of spectral rank-one sums from the choice of orthonormal eigen-decomposition. -/
theorem sum_smul_rankOne_eq_of_eigenDecomp {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {A : BipartiteTensor 𝕜 I I}
    (u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (lam : ι → ℝ)
    (hA : A = ∑ i, (lam i : 𝕜) • rankOne (u i) (u i))
    (u' : OrthonormalBasis ι' 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (lam' : ι' → ℝ)
    (hA' : A = ∑ i', (lam' i' : 𝕜) • rankOne (u' i') (u' i')) (g : ℝ → ℝ) :
    ∑ i, (g (lam i) : 𝕜) • rankOne (u i) (u i) =
      ∑ i', (g (lam' i') : 𝕜) • rankOne (u' i') (u' i') :=
  (cfcTensor_eq_sum_of_eigenDecomp g u lam hA).symm.trans
    (cfcTensor_eq_sum_of_eigenDecomp g u' lam' hA')

private lemma isHermitian_of_eigenDecomp {ι : Type*} [Fintype ι] {A : BipartiteTensor 𝕜 I I}
    (u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (lam : ι → ℝ)
    (hA : A = ∑ i, (lam i : 𝕜) • rankOne (u i) (u i)) : A.IsHermitian := by
  rw [hA]
  exact IsHermitian.sum Finset.univ _ fun i _ ↦ (isHermitian_rankOne_self (u i)).smul_real _

private lemma sum_rankOne_linear_eq {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {A : BipartiteTensor 𝕜 I I}
    {u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))} {lam : ι → ℝ}
    (hA : A = ∑ i, (lam i : 𝕜) • rankOne (u i) (u i))
    {u' : OrthonormalBasis ι' 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))} {lam' : ι' → ℝ}
    (hA' : A = ∑ i', (lam' i' : 𝕜) • rankOne (u' i') (u' i'))
    (g : ℝ → ℝ) (F : BipartiteTensor 𝕜 I I → BipartiteTensor 𝕜 I I)
    (hF_add : ∀ X Y, F (X + Y) = F X + F Y) (hF_smul : ∀ (c : 𝕜) X, F (c • X) = c • F X) :
    ∑ i, (g (lam i) : 𝕜) • F (rankOne (u i) (u i)) =
      ∑ i', (g (lam' i') : 𝕜) • F (rankOne (u' i') (u' i')) := by
  let L : BipartiteTensor 𝕜 I I →ₗ[𝕜] BipartiteTensor 𝕜 I I :=
    { toFun := F, map_add' := hF_add, map_smul' := hF_smul }
  have h1 : ∑ i, (g (lam i) : 𝕜) • F (rankOne (u i) (u i)) =
      L (∑ i, (g (lam i) : 𝕜) • rankOne (u i) (u i)) := by simp [L, map_sum]
  have h2 : ∑ i', (g (lam' i') : 𝕜) • F (rankOne (u' i') (u' i')) =
      L (∑ i', (g (lam' i') : 𝕜) • rankOne (u' i') (u' i')) := by simp [L, map_sum]
  rw [h1, h2, sum_smul_rankOne_eq_of_eigenDecomp u lam hA u' lam' hA' g]

/-- Eigen-decomposition expansion of `doubleTensorIntegral ψ A B X`. -/
theorem doubleTensorIntegral_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ψ : ℝ → ℝ → ℝ) {A B : BipartiteTensor 𝕜 I I}
    (u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (lam : ι → ℝ)
    (hA : A = ∑ i, (lam i : 𝕜) • rankOne (u i) (u i))
    (v : OrthonormalBasis κ 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (mu : κ → ℝ)
    (hB : B = ∑ j, (mu j : 𝕜) • rankOne (v j) (v j)) (X : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral ψ A B X =
      ∑ i, ∑ j, (ψ (lam i) (mu j) : 𝕜) •
        ((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j)) := by
  have hAh := isHermitian_of_eigenDecomp u lam hA
  have hBh := isHermitian_of_eigenDecomp v mu hB
  rw [doubleTensorIntegral_def, dite_prop_pos ⟨hAh, hBh⟩]
  set u₀ := hAh.exists_eigenDecomp.choose; set v₀ := hBh.exists_eigenDecomp.choose
  have hu₀ := hAh.exists_eigenDecomp.choose_spec.1; have hv₀ := hBh.exists_eigenDecomp.choose_spec.1
  have hstep1 :
      ∑ i, ∑ j, (ψ (hAh.eigenvalues₀ i) (hBh.eigenvalues₀ j) : 𝕜) •
          ((rankOne (u₀ i) (u₀ i)).mul X).mul (rankOne (v₀ j) (v₀ j)) =
        ∑ i, ∑ j, (ψ (hAh.eigenvalues₀ i) (mu j) : 𝕜) •
          ((rankOne (u₀ i) (u₀ i)).mul X).mul (rankOne (v j) (v j)) :=
    Finset.sum_congr rfl fun i _ ↦ sum_rankOne_linear_eq hv₀ hB
      (fun y ↦ ψ (hAh.eigenvalues₀ i) y) (fun Q ↦ ((rankOne (u₀ i) (u₀ i)).mul X).mul Q)
      (fun _ _ ↦ _root_.BipartiteTensor.mul_add _ _ _)
      (fun _ _ ↦ _root_.BipartiteTensor.mul_smul _ _ _)
  rw [hstep1, Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ sum_rankOne_linear_eq hu₀ hA (fun x ↦ ψ x (mu j))
    (fun P ↦ (P.mul X).mul (rankOne (v j) (v j)))
    (fun _ _ ↦ by rw [_root_.BipartiteTensor.add_mul, _root_.BipartiteTensor.add_mul])
    (fun _ _ ↦ by rw [_root_.BipartiteTensor.smul_mul, _root_.BipartiteTensor.smul_mul])

/-- Triple spectral tensor integral `tripleTensorIntegral φ A B C X Y` of `φ : ℝ → ℝ → ℝ → ℝ`
against Hermitian tensors `A, B, C : BipartiteTensor 𝕜 I I` applied to `(X, Y)`. -/
@[irreducible]
noncomputable def tripleTensorIntegral (φ : ℝ → ℝ → ℝ → ℝ)
    (A B C X Y : BipartiteTensor 𝕜 I I) : BipartiteTensor 𝕜 I I :=
  @dite _ (A.IsHermitian ∧ B.IsHermitian ∧ C.IsHermitian) (Classical.propDecidable _)
    (fun h ↦
      let u := h.1.exists_eigenDecomp.choose
      let v := h.2.1.exists_eigenDecomp.choose
      let w := h.2.2.exists_eigenDecomp.choose
      ∑ i, ∑ j, ∑ l,
        (φ (h.1.eigenvalues₀ i) (h.2.1.eigenvalues₀ j) (h.2.2.eigenvalues₀ l) : 𝕜) •
          ((((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j))).mul Y).mul
            (rankOne (w l) (w l)))
    (fun _ ↦ 0)

/-- Definitional unfolding of `tripleTensorIntegral`. -/
theorem tripleTensorIntegral_def (φ : ℝ → ℝ → ℝ → ℝ) (A B C X Y : BipartiteTensor 𝕜 I I) :
    tripleTensorIntegral φ A B C X Y =
      @dite _ (A.IsHermitian ∧ B.IsHermitian ∧ C.IsHermitian) (Classical.propDecidable _)
        (fun h ↦
          let u := h.1.exists_eigenDecomp.choose
          let v := h.2.1.exists_eigenDecomp.choose
          let w := h.2.2.exists_eigenDecomp.choose
          ∑ i, ∑ j, ∑ l,
            (φ (h.1.eigenvalues₀ i) (h.2.1.eigenvalues₀ j) (h.2.2.eigenvalues₀ l) : 𝕜) •
              ((((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j))).mul Y).mul
                (rankOne (w l) (w l)))
        (fun _ ↦ 0) := by
  unfold tripleTensorIntegral; rfl

/-- `tripleTensorIntegral φ A B C X Y` vanishes when `A, B, C` are not all Hermitian. -/
theorem tripleTensorIntegral_of_not_isHermitian (φ : ℝ → ℝ → ℝ → ℝ)
    {A B C : BipartiteTensor 𝕜 I I} (h : ¬(A.IsHermitian ∧ B.IsHermitian ∧ C.IsHermitian))
    (X Y : BipartiteTensor 𝕜 I I) : tripleTensorIntegral φ A B C X Y = 0 := by
  rw [tripleTensorIntegral_def, dite_prop_neg h]

/-- Eigen-decomposition expansion of `tripleTensorIntegral φ A B C X Y`. -/
theorem tripleTensorIntegral_eq_sum {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (φ : ℝ → ℝ → ℝ → ℝ) {A B C : BipartiteTensor 𝕜 I I}
    (u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (lam : ι → ℝ)
    (hA : A = ∑ i, (lam i : 𝕜) • rankOne (u i) (u i))
    (v : OrthonormalBasis κ 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (mu : κ → ℝ)
    (hB : B = ∑ j, (mu j : 𝕜) • rankOne (v j) (v j))
    (w : OrthonormalBasis τ 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (nu : τ → ℝ)
    (hC : C = ∑ l, (nu l : 𝕜) • rankOne (w l) (w l)) (X Y : BipartiteTensor 𝕜 I I) :
    tripleTensorIntegral φ A B C X Y =
      ∑ i, ∑ j, ∑ l, (φ (lam i) (mu j) (nu l) : 𝕜) •
        ((((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j))).mul Y).mul
          (rankOne (w l) (w l)) := by
  have hAh := isHermitian_of_eigenDecomp u lam hA
  have hBh := isHermitian_of_eigenDecomp v mu hB
  have hCh := isHermitian_of_eigenDecomp w nu hC
  rw [tripleTensorIntegral_def, dite_prop_pos ⟨hAh, hBh, hCh⟩]
  set u₀ := hAh.exists_eigenDecomp.choose; set v₀ := hBh.exists_eigenDecomp.choose
  set w₀ := hCh.exists_eigenDecomp.choose
  have hu₀ := hAh.exists_eigenDecomp.choose_spec.1
  have hv₀ := hBh.exists_eigenDecomp.choose_spec.1
  have hw₀ := hCh.exists_eigenDecomp.choose_spec.1
  have h1 :
      ∑ i, ∑ j, ∑ l,
          (φ (hAh.eigenvalues₀ i) (hBh.eigenvalues₀ j) (hCh.eigenvalues₀ l) : 𝕜) •
            ((((rankOne (u₀ i) (u₀ i)).mul X).mul (rankOne (v₀ j) (v₀ j))).mul Y).mul
              (rankOne (w₀ l) (w₀ l)) =
        ∑ i, ∑ j, ∑ l, (φ (hAh.eigenvalues₀ i) (hBh.eigenvalues₀ j) (nu l) : 𝕜) •
            ((((rankOne (u₀ i) (u₀ i)).mul X).mul (rankOne (v₀ j) (v₀ j))).mul Y).mul
              (rankOne (w l) (w l)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      sum_rankOne_linear_eq hw₀ hC (fun z ↦ φ (hAh.eigenvalues₀ i) (hBh.eigenvalues₀ j) z)
        (fun R ↦ ((((rankOne (u₀ i) (u₀ i)).mul X).mul (rankOne (v₀ j) (v₀ j))).mul Y).mul R)
        (fun _ _ ↦ _root_.BipartiteTensor.mul_add _ _ _)
        (fun _ _ ↦ _root_.BipartiteTensor.mul_smul _ _ _)
  have h2 :
      ∑ i, ∑ j, ∑ l, (φ (hAh.eigenvalues₀ i) (hBh.eigenvalues₀ j) (nu l) : 𝕜) •
            ((((rankOne (u₀ i) (u₀ i)).mul X).mul (rankOne (v₀ j) (v₀ j))).mul Y).mul
              (rankOne (w l) (w l)) =
        ∑ i, ∑ j, ∑ l, (φ (hAh.eigenvalues₀ i) (mu j) (nu l) : 𝕜) •
            ((((rankOne (u₀ i) (u₀ i)).mul X).mul (rankOne (v j) (v j))).mul Y).mul
              (rankOne (w l) (w l)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ sum_rankOne_linear_eq hv₀ hB
      (fun y ↦ φ (hAh.eigenvalues₀ i) y (nu l))
      (fun Q ↦ ((((rankOne (u₀ i) (u₀ i)).mul X).mul Q).mul Y).mul (rankOne (w l) (w l)))
      (fun _ _ ↦ by rw [_root_.BipartiteTensor.mul_add, _root_.BipartiteTensor.add_mul,
        _root_.BipartiteTensor.add_mul])
      (fun _ _ ↦ by rw [_root_.BipartiteTensor.mul_smul, _root_.BipartiteTensor.smul_mul,
        _root_.BipartiteTensor.smul_mul])
  rw [h1, h2, Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ sum_rankOne_linear_eq hu₀ hA (fun x ↦ φ x (mu j) (nu l))
    (fun P ↦ ((((P.mul X).mul (rankOne (v j) (v j))).mul Y).mul (rankOne (w l) (w l))))
    (fun _ _ ↦ by rw [_root_.BipartiteTensor.add_mul, _root_.BipartiteTensor.add_mul,
      _root_.BipartiteTensor.add_mul, _root_.BipartiteTensor.add_mul])
    (fun _ _ ↦ by rw [_root_.BipartiteTensor.smul_mul, _root_.BipartiteTensor.smul_mul,
      _root_.BipartiteTensor.smul_mul, _root_.BipartiteTensor.smul_mul])

end Definitions

/-! ### 2. Algebraic Laws and Spectral Coordinate Formula -/

section AlgebraLaws

private lemma mul_sub_tensor {M L : ℕ} {J : Fin M → ℕ} {K : Fin L → ℕ}
    (X : BipartiteTensor 𝕜 I J) (Y₁ Y₂ : BipartiteTensor 𝕜 J K) :
    X.mul (Y₁ - Y₂) = X.mul Y₁ - X.mul Y₂ := by
  rw [sub_eq_add_neg, _root_.BipartiteTensor.mul_add, ← neg_one_smul 𝕜 Y₂,
    _root_.BipartiteTensor.mul_smul, neg_one_smul, ← sub_eq_add_neg]

private lemma sub_mul_tensor {M L : ℕ} {J : Fin M → ℕ} {K : Fin L → ℕ}
    (X₁ X₂ : BipartiteTensor 𝕜 I J) (Y : BipartiteTensor 𝕜 J K) :
    (X₁ - X₂).mul Y = X₁.mul Y - X₂.mul Y := by
  rw [sub_eq_add_neg, _root_.BipartiteTensor.add_mul, ← neg_one_smul 𝕜 X₂,
    _root_.BipartiteTensor.smul_mul, neg_one_smul, ← sub_eq_add_neg]

private lemma sum_rankOne_mul_self {ι : Type*} [Fintype ι]
    (u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (X : BipartiteTensor 𝕜 I I) :
    ∑ i, (rankOne (u i) (u i)).mul X = X := by
  rw [← _root_.BipartiteTensor.sum_mul, sum_rankOne_orthonormalBasis u,
    _root_.BipartiteTensor.one_mul]

private lemma mul_sum_rankOne_self {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (X : BipartiteTensor 𝕜 I I) :
    ∑ j, X.mul (rankOne (v j) (v j)) = X := by
  rw [← _root_.BipartiteTensor.mul_sum, sum_rankOne_orthonormalBasis v,
    _root_.BipartiteTensor.mul_one]

private lemma rankOne_self_mul_eigenDecomp {ι : Type*} [Fintype ι] {A : BipartiteTensor 𝕜 I I}
    (u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (lam : ι → ℝ)
    (hA : A = ∑ i', (lam i' : 𝕜) • rankOne (u i') (u i')) (i : ι) :
    (rankOne (u i) (u i)).mul A = (lam i : 𝕜) • rankOne (u i) (u i) := by
  classical
  rw [hA, _root_.BipartiteTensor.mul_sum]
  simp_rw [_root_.BipartiteTensor.mul_smul, rankOne_mul_rankOne,
    orthonormal_iff_ite.mp u.orthonormal i]
  simp

private lemma eigenDecomp_mul_rankOne_self {ι : Type*} [Fintype ι] {A : BipartiteTensor 𝕜 I I}
    (u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (lam : ι → ℝ)
    (hA : A = ∑ i', (lam i' : 𝕜) • rankOne (u i') (u i')) (i : ι) :
    A.mul (rankOne (u i) (u i)) = (lam i : 𝕜) • rankOne (u i) (u i) := by
  classical
  rw [hA, _root_.BipartiteTensor.sum_mul]
  simp_rw [_root_.BipartiteTensor.smul_mul, rankOne_mul_rankOne,
    orthonormal_iff_ite.mp u.orthonormal _ i]
  simp

/-- The double tensor integral of `1` against Hermitian tensors `A, B` equals `X`. -/
theorem doubleTensorIntegral_one {A B : BipartiteTensor 𝕜 I I}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (X : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral (fun _ _ ↦ 1) A B X = X := by
  obtain ⟨u, hu, _⟩ := hA.exists_eigenDecomp; obtain ⟨v, hv, _⟩ := hB.exists_eigenDecomp
  rw [doubleTensorIntegral_eq_sum _ u _ hu v _ hv X]
  simp only [RCLike.ofReal_one, one_smul, mul_sum_rankOne_self v, sum_rankOne_mul_self u]

/-- `doubleTensorIntegral ψ A B 0 = 0`. -/
@[simp]
theorem doubleTensorIntegral_zero_left (ψ : ℝ → ℝ → ℝ) (A B : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral ψ A B 0 = 0 := by
  by_cases h : A.IsHermitian ∧ B.IsHermitian
  · obtain ⟨u, hu, _⟩ := h.1.exists_eigenDecomp; obtain ⟨v, hv, _⟩ := h.2.exists_eigenDecomp
    simp [doubleTensorIntegral_eq_sum _ u _ hu v _ hv 0]
  · simp [doubleTensorIntegral_of_not_isHermitian _ h]

/-- Additivity of `doubleTensorIntegral` in the operator argument `X`. -/
theorem doubleTensorIntegral_add_left (ψ : ℝ → ℝ → ℝ) (A B X₁ X₂ : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral ψ A B (X₁ + X₂) =
      doubleTensorIntegral ψ A B X₁ + doubleTensorIntegral ψ A B X₂ := by
  by_cases h : A.IsHermitian ∧ B.IsHermitian
  · obtain ⟨u, hu, _⟩ := h.1.exists_eigenDecomp; obtain ⟨v, hv, _⟩ := h.2.exists_eigenDecomp
    simp only [doubleTensorIntegral_eq_sum _ u _ hu v _ hv,
      _root_.BipartiteTensor.mul_add, _root_.BipartiteTensor.add_mul, smul_add,
      Finset.sum_add_distrib]
  · simp [doubleTensorIntegral_of_not_isHermitian _ h]

/-- `𝕜`-scalar homogeneity of `doubleTensorIntegral` in the operator argument `X`. -/
theorem doubleTensorIntegral_smul_left (ψ : ℝ → ℝ → ℝ) (A B : BipartiteTensor 𝕜 I I)
    (c : 𝕜) (X : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral ψ A B (c • X) = c • doubleTensorIntegral ψ A B X := by
  by_cases h : A.IsHermitian ∧ B.IsHermitian
  · obtain ⟨u, hu, _⟩ := h.1.exists_eigenDecomp; obtain ⟨v, hv, _⟩ := h.2.exists_eigenDecomp
    simp only [doubleTensorIntegral_eq_sum _ u _ hu v _ hv,
      _root_.BipartiteTensor.mul_smul, _root_.BipartiteTensor.smul_mul, smul_comm _ c,
      ← Finset.smul_sum]
  · simp [doubleTensorIntegral_of_not_isHermitian _ h]

/-- `ℝ`-scalar homogeneity of `doubleTensorIntegral` in the operator argument `X`. -/
theorem doubleTensorIntegral_real_smul_left (ψ : ℝ → ℝ → ℝ) (A B : BipartiteTensor 𝕜 I I)
    (r : ℝ) (X : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral ψ A B (r • X) = r • doubleTensorIntegral ψ A B X := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), doubleTensorIntegral_smul_left,
    ← RCLike.real_smul_eq_coe_smul]

/-- Negation in the operator argument of `doubleTensorIntegral`. -/
theorem doubleTensorIntegral_neg_left (ψ : ℝ → ℝ → ℝ) (A B X : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral ψ A B (-X) = -doubleTensorIntegral ψ A B X := by
  rw [← neg_one_smul 𝕜 X, doubleTensorIntegral_smul_left, neg_one_smul]

/-- Subtractivity of `doubleTensorIntegral` in the operator argument `X`. -/
theorem doubleTensorIntegral_sub_left (ψ : ℝ → ℝ → ℝ) (A B X₁ X₂ : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral ψ A B (X₁ - X₂) =
      doubleTensorIntegral ψ A B X₁ - doubleTensorIntegral ψ A B X₂ := by
  rw [sub_eq_add_neg, doubleTensorIntegral_add_left, doubleTensorIntegral_neg_left,
    ← sub_eq_add_neg]

/-- Additivity of `doubleTensorIntegral` in the scalar kernel `ψ`. -/
theorem doubleTensorIntegral_add_fun (ψ₁ ψ₂ : ℝ → ℝ → ℝ) (A B X : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral (fun x y ↦ ψ₁ x y + ψ₂ x y) A B X =
      doubleTensorIntegral ψ₁ A B X + doubleTensorIntegral ψ₂ A B X := by
  by_cases h : A.IsHermitian ∧ B.IsHermitian
  · obtain ⟨u, hu, _⟩ := h.1.exists_eigenDecomp; obtain ⟨v, hv, _⟩ := h.2.exists_eigenDecomp
    simp only [doubleTensorIntegral_eq_sum _ u _ hu v _ hv, RCLike.ofReal_add, add_smul,
      Finset.sum_add_distrib]
  · simp [doubleTensorIntegral_of_not_isHermitian _ h]

/-- Scalar homogeneity of `doubleTensorIntegral` in the scalar kernel `ψ`. -/
theorem doubleTensorIntegral_smul_fun (c : ℝ) (ψ : ℝ → ℝ → ℝ) (A B X : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral (fun x y ↦ c * ψ x y) A B X = c • doubleTensorIntegral ψ A B X := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  by_cases h : A.IsHermitian ∧ B.IsHermitian
  · obtain ⟨u, hu, _⟩ := h.1.exists_eigenDecomp; obtain ⟨v, hv, _⟩ := h.2.exists_eigenDecomp
    simp only [doubleTensorIntegral_eq_sum _ u _ hu v _ hv, RCLike.ofReal_mul]
    simp_rw [← smul_smul, ← Finset.smul_sum]
  · simp [doubleTensorIntegral_of_not_isHermitian _ h]

/-- Subtractivity of `doubleTensorIntegral` in the scalar kernel `ψ`. -/
theorem doubleTensorIntegral_sub_fun (ψ₁ ψ₂ : ℝ → ℝ → ℝ) (A B X : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral (fun x y ↦ ψ₁ x y - ψ₂ x y) A B X =
      doubleTensorIntegral ψ₁ A B X - doubleTensorIntegral ψ₂ A B X := by
  have heq : (fun x y ↦ ψ₁ x y - ψ₂ x y) = fun x y ↦ ψ₁ x y + (-1 : ℝ) * ψ₂ x y := by ext x y; ring
  rw [heq, doubleTensorIntegral_add_fun, doubleTensorIntegral_smul_fun,
    RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  simp [sub_eq_add_neg]

/-- Multiplicative composition law for `doubleTensorIntegral`. -/
theorem doubleTensorIntegral_comp (ψ φ : ℝ → ℝ → ℝ) (A B X : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral (fun x y ↦ ψ x y * φ x y) A B X =
      doubleTensorIntegral ψ A B (doubleTensorIntegral φ A B X) := by
  classical
  by_cases h : A.IsHermitian ∧ B.IsHermitian
  · obtain ⟨u, hu, _⟩ := h.1.exists_eigenDecomp; obtain ⟨v, hv, _⟩ := h.2.exists_eigenDecomp
    rw [doubleTensorIntegral_eq_sum φ u _ hu v _ hv X,
      doubleTensorIntegral_eq_sum ψ u _ hu v _ hv,
      doubleTensorIntegral_eq_sum _ u _ hu v _ hv X]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner : ∀ i' j',
        (((rankOne (u i) (u i)).mul
          (((rankOne (u i') (u i')).mul X).mul (rankOne (v j') (v j')))).mul
          (rankOne (v j) (v j))) =
        (if i = i' then (1 : 𝕜) else 0) • (if j' = j then (1 : 𝕜) else 0) •
          ((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j)) := fun i' j' ↦ by
      rw [← _root_.BipartiteTensor.mul_assoc (rankOne (u i) (u i)),
        ← _root_.BipartiteTensor.mul_assoc (rankOne (u i) (u i)),
        rankOne_mul_rankOne, orthonormal_iff_ite.mp u.orthonormal i i']
      by_cases hi : i = i'
      · subst hi
        simp only [↓reduceIte, one_smul]
        rw [_root_.BipartiteTensor.mul_assoc ((rankOne (u i) (u i)).mul X), rankOne_mul_rankOne,
          orthonormal_iff_ite.mp v.orthonormal j' j]
        by_cases hj : j' = j
        · subst hj; simp
        · simp [hj]
      · simp [hi]
    simp_rw [_root_.BipartiteTensor.mul_sum, _root_.BipartiteTensor.sum_mul,
      _root_.BipartiteTensor.mul_smul, _root_.BipartiteTensor.smul_mul, hinner]
    simp only [ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [smul_smul, ← RCLike.ofReal_mul]
  · simp [doubleTensorIntegral_of_not_isHermitian _ h]

/-- Rank-one separable kernel evaluation for `doubleTensorIntegral`. -/
theorem doubleTensorIntegral_mul_const (g h : ℝ → ℝ) {A B : BipartiteTensor 𝕜 I I}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (X : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral (fun x y ↦ g x * h y) A B X =
      ((cfcTensor g A).mul X).mul (cfcTensor h B) := by
  obtain ⟨u, hu, _⟩ := hA.exists_eigenDecomp; obtain ⟨v, hv, _⟩ := hB.exists_eigenDecomp
  rw [doubleTensorIntegral_eq_sum _ u _ hu v _ hv X,
    cfcTensor_eq_sum_of_eigenDecomp g u _ hu, cfcTensor_eq_sum_of_eigenDecomp h v _ hv]
  simp only [_root_.BipartiteTensor.sum_mul, _root_.BipartiteTensor.mul_sum,
    _root_.BipartiteTensor.smul_mul, _root_.BipartiteTensor.mul_smul, RCLike.ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, _root_.mul_comm (g (hA.eigenvalues₀ i) : 𝕜)]

/-- Spectral coordinate action of `doubleTensorIntegral ψ A B X` on eigenbasis vectors. -/
theorem inner_toEuclideanLin_doubleTensorIntegral {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ψ : ℝ → ℝ → ℝ) {A B : BipartiteTensor 𝕜 I I}
    (u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (lam : ι → ℝ)
    (hA : A = ∑ i, (lam i : 𝕜) • rankOne (u i) (u i))
    (v : OrthonormalBasis κ 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (mu : κ → ℝ)
    (hB : B = ∑ j, (mu j : 𝕜) • rankOne (v j) (v j))
    (X : BipartiteTensor 𝕜 I I) (i : ι) (j : κ) :
    ⟪u i, (doubleTensorIntegral ψ A B X).toEuclideanLin (v j)⟫_𝕜 =
      (ψ (lam i) (mu j) : 𝕜) * ⟪u i, X.toEuclideanLin (v j)⟫_𝕜 := by
  classical
  rw [doubleTensorIntegral_eq_sum ψ u lam hA v mu hB X]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_mul,
    LinearMap.comp_apply, toEuclideanLin_rankOne, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single i (fun i' _ hii ↦ by
    simp [orthonormal_iff_ite.mp u.orthonormal i i', hii.symm]) (by simp)]
  rw [Finset.sum_eq_single j (fun j' _ hjj ↦ by
    simp [orthonormal_iff_ite.mp v.orthonormal j' j, hjj]) (by simp)]
  simp

private lemma tripleTensorIntegral_add_fun (φ₁ φ₂ : ℝ → ℝ → ℝ → ℝ)
    (A B C X Y : BipartiteTensor 𝕜 I I) :
    tripleTensorIntegral (fun x y z ↦ φ₁ x y z + φ₂ x y z) A B C X Y =
      tripleTensorIntegral φ₁ A B C X Y + tripleTensorIntegral φ₂ A B C X Y := by
  by_cases h : A.IsHermitian ∧ B.IsHermitian ∧ C.IsHermitian
  · obtain ⟨u, hu, _⟩ := h.1.exists_eigenDecomp
    obtain ⟨v, hv, _⟩ := h.2.1.exists_eigenDecomp; obtain ⟨w, hw, _⟩ := h.2.2.exists_eigenDecomp
    simp only [tripleTensorIntegral_eq_sum _ u _ hu v _ hv w _ hw, RCLike.ofReal_add, add_smul,
      Finset.sum_add_distrib]
  · simp [tripleTensorIntegral_of_not_isHermitian _ h]

private lemma tripleTensorIntegral_smul_fun (c : ℝ) (φ : ℝ → ℝ → ℝ → ℝ)
    (A B C X Y : BipartiteTensor 𝕜 I I) :
    tripleTensorIntegral (fun x y z ↦ c * φ x y z) A B C X Y =
      c • tripleTensorIntegral φ A B C X Y := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  by_cases h : A.IsHermitian ∧ B.IsHermitian ∧ C.IsHermitian
  · obtain ⟨u, hu, _⟩ := h.1.exists_eigenDecomp
    obtain ⟨v, hv, _⟩ := h.2.1.exists_eigenDecomp; obtain ⟨w, hw, _⟩ := h.2.2.exists_eigenDecomp
    simp only [tripleTensorIntegral_eq_sum _ u _ hu v _ hv w _ hw, RCLike.ofReal_mul]
    simp_rw [← smul_smul, ← Finset.smul_sum]
  · simp [tripleTensorIntegral_of_not_isHermitian _ h]

private lemma tripleTensorIntegral_sub_fun (φ₁ φ₂ : ℝ → ℝ → ℝ → ℝ)
    (A B C X Y : BipartiteTensor 𝕜 I I) :
    tripleTensorIntegral (fun x y z ↦ φ₁ x y z - φ₂ x y z) A B C X Y =
      tripleTensorIntegral φ₁ A B C X Y - tripleTensorIntegral φ₂ A B C X Y := by
  have heq : (fun x y z ↦ φ₁ x y z - φ₂ x y z) =
      fun x y z ↦ φ₁ x y z + (-1 : ℝ) * φ₂ x y z := by ext x y z; ring
  rw [heq, tripleTensorIntegral_add_fun, tripleTensorIntegral_smul_fun,
    RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  simp [sub_eq_add_neg]

/-- Rank-one separable kernel evaluation for `tripleTensorIntegral`. -/
theorem tripleTensorIntegral_mul_const (g h k : ℝ → ℝ) {A B C : BipartiteTensor 𝕜 I I}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) (X Y : BipartiteTensor 𝕜 I I) :
    tripleTensorIntegral (fun x y z ↦ g x * h y * k z) A B C X Y =
      ((((cfcTensor g A).mul X).mul (cfcTensor h B)).mul Y).mul (cfcTensor k C) := by
  obtain ⟨u, hu, _⟩ := hA.exists_eigenDecomp
  obtain ⟨v, hv, _⟩ := hB.exists_eigenDecomp; obtain ⟨w, hw, _⟩ := hC.exists_eigenDecomp
  rw [tripleTensorIntegral_eq_sum _ u _ hu v _ hv w _ hw X Y,
    cfcTensor_eq_sum_of_eigenDecomp g u _ hu, cfcTensor_eq_sum_of_eigenDecomp h v _ hv,
    cfcTensor_eq_sum_of_eigenDecomp k w _ hw]
  simp only [_root_.BipartiteTensor.sum_mul, _root_.BipartiteTensor.mul_sum,
    _root_.BipartiteTensor.smul_mul, _root_.BipartiteTensor.mul_smul, RCLike.ofReal_mul]
  simp_rw [Finset.smul_sum, smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext j; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1; ring

end AlgebraLaws

/-! ### 3. Continuity and Borel Measurability -/

section ContinuityAndMeasurability

private lemma rankOne_mul_mul_rankOne_self
    (u v w : EuclideanSpace 𝕜 (MultiIdx N I)) (X : BipartiteTensor 𝕜 I I) :
    ((rankOne u v).mul X).mul (rankOne w w) = ⟪v, X.toEuclideanLin w⟫_𝕜 • rankOne u w := by
  rw [mul_rankOne, toEuclideanLin_mul, LinearMap.comp_apply, toEuclideanLin_rankOne]
  ext p; simp

private lemma inner_rankOne (u u' v v' : EuclideanSpace 𝕜 (MultiIdx N I)) :
    ⟪rankOne u v, rankOne u' v'⟫_𝕜 = ⟪u, u'⟫_𝕜 * ⟪v', v⟫_𝕜 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  change (rankOne u' v' (a, b)) * star (rankOne u v (a, b)) =
    (u' a * star (u a)) * (v b * star (v' b))
  rw [rankOne_apply, rankOne_apply, star_mul, star_star]; ring

private lemma orthonormal_rankOne_prod {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I)))
    (v : OrthonormalBasis κ 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) :
    Orthonormal 𝕜 (fun p : ι × κ ↦ rankOne (u p.1) (v p.2)) := by
  classical
  rw [orthonormal_iff_ite]; rintro ⟨i, j⟩ ⟨i', j'⟩
  rw [inner_rankOne, orthonormal_iff_ite.mp u.orthonormal i i',
    orthonormal_iff_ite.mp v.orthonormal j' j]
  by_cases hi : i = i'
  · subst hi
    by_cases hj : j' = j
    · subst hj; simp
    · have hj' : j ≠ j' := fun h ↦ hj h.symm
      simp [hj, hj']
  · simp [hi]

private lemma norm_sq_sum_orthonormal {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {e : ι → E} (he : Orthonormal 𝕜 e) (c : ι → 𝕜) :
    ‖∑ i, c i • e i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), he.inner_sum c c Finset.univ, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : RCLike.re ((starRingEnd 𝕜) (c i) * c i) = RCLike.re ⟪c i, c i⟫_𝕜 := by
    rw [RCLike.inner_apply, mul_comm]
  rw [h1, ← norm_sq_eq_re_inner (𝕜 := 𝕜)]

private lemma norm_sq_doubleTensorIntegral {ι κ : Type*} [Fintype ι] [Fintype κ]
    (η : ℝ → ℝ → ℝ) {A B : BipartiteTensor 𝕜 I I}
    (u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (lam : ι → ℝ)
    (hA : A = ∑ i, (lam i : 𝕜) • rankOne (u i) (u i))
    (v : OrthonormalBasis κ 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (mu : κ → ℝ)
    (hB : B = ∑ j, (mu j : 𝕜) • rankOne (v j) (v j)) (X : BipartiteTensor 𝕜 I I) :
    ‖doubleTensorIntegral η A B X‖ ^ 2 =
      ∑ i, ∑ j, |η (lam i) (mu j)| ^ 2 * ‖⟪u i, X.toEuclideanLin (v j)⟫_𝕜‖ ^ 2 := by
  rw [doubleTensorIntegral_eq_sum η u lam hA v mu hB X]
  simp_rw [rankOne_mul_mul_rankOne_self, smul_smul]
  have hprod :
      ∑ p : ι × κ, ((η (lam p.1) (mu p.2) : 𝕜) * ⟪u p.1, X.toEuclideanLin (v p.2)⟫_𝕜) •
        rankOne (u p.1) (v p.2) =
      ∑ i, ∑ j, ((η (lam i) (mu j) : 𝕜) * ⟪u i, X.toEuclideanLin (v j)⟫_𝕜) •
        rankOne (u i) (v j) := Fintype.sum_prod_type _
  rw [← hprod, norm_sq_sum_orthonormal (orthonormal_rankOne_prod u v), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_mul, RCLike.norm_ofReal, mul_pow]

private lemma sum_sq_inner_toEuclideanLin {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A B : BipartiteTensor 𝕜 I I}
    (u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (lam : ι → ℝ)
    (hA : A = ∑ i, (lam i : 𝕜) • rankOne (u i) (u i))
    (v : OrthonormalBasis κ 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (mu : κ → ℝ)
    (hB : B = ∑ j, (mu j : 𝕜) • rankOne (v j) (v j)) (X : BipartiteTensor 𝕜 I I) :
    ∑ i, ∑ j, ‖⟪u i, X.toEuclideanLin (v j)⟫_𝕜‖ ^ 2 = ‖X‖ ^ 2 := by
  have hns := norm_sq_doubleTensorIntegral (fun _ _ ↦ 1) u lam hA v mu hB X
  rw [doubleTensorIntegral_one (isHermitian_of_eigenDecomp u lam hA)
    (isHermitian_of_eigenDecomp v mu hB) X] at hns
  simpa using hns.symm

private lemma norm_doubleTensorIntegral_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (η : ℝ → ℝ → ℝ) {A B : BipartiteTensor 𝕜 I I}
    (u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (lam : ι → ℝ)
    (hA : A = ∑ i, (lam i : 𝕜) • rankOne (u i) (u i))
    (v : OrthonormalBasis κ 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (mu : κ → ℝ)
    (hB : B = ∑ j, (mu j : 𝕜) • rankOne (v j) (v j))
    (X : BipartiteTensor 𝕜 I I) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i j, |η (lam i) (mu j)| ≤ M) :
    ‖doubleTensorIntegral η A B X‖ ≤ M * ‖X‖ := by
  have hsq : ‖doubleTensorIntegral η A B X‖ ^ 2 ≤ (M * ‖X‖) ^ 2 := by
    rw [norm_sq_doubleTensorIntegral η u lam hA v mu hB X]
    calc ∑ i, ∑ j, |η (lam i) (mu j)| ^ 2 * ‖⟪u i, X.toEuclideanLin (v j)⟫_𝕜‖ ^ 2
      _ ≤ ∑ i, ∑ j, M ^ 2 * ‖⟪u i, X.toEuclideanLin (v j)⟫_𝕜‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (sq_le_sq' (by linarith [abs_nonneg (η (lam i) (mu j)), hM i j]) (hM i j)) (sq_nonneg _)
      _ = (M * ‖X‖) ^ 2 := by
          simp_rw [← Finset.mul_sum]; rw [sum_sq_inner_toEuclideanLin u lam hA v mu hB X]; ring
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hM0 (norm_nonneg X))).2

private lemma norm_tripleTensorIntegral_le {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (ζ : ℝ → ℝ → ℝ → ℝ) {A B C : BipartiteTensor 𝕜 I I}
    (u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (lam : ι → ℝ)
    (hA : A = ∑ i, (lam i : 𝕜) • rankOne (u i) (u i))
    (v : OrthonormalBasis κ 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (mu : κ → ℝ)
    (hB : B = ∑ j, (mu j : 𝕜) • rankOne (v j) (v j))
    (w : OrthonormalBasis τ 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (nu : τ → ℝ)
    (hC : C = ∑ l, (nu l : 𝕜) • rankOne (w l) (w l))
    (X Y : BipartiteTensor 𝕜 I I) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i j l, |ζ (lam i) (mu j) (nu l)| ≤ M) :
    ‖tripleTensorIntegral ζ A B C X Y‖ ≤ M * ‖X‖ * ‖Y‖ := by
  rw [tripleTensorIntegral_eq_sum ζ u lam hA v mu hB w nu hC X Y]
  simp_rw [rankOne_mul_mul_rankOne_self, _root_.BipartiteTensor.smul_mul,
    rankOne_mul_mul_rankOne_self, smul_smul, ← _root_.mul_assoc]
  have hprod :
      ∑ p : ι × τ, (∑ j, (ζ (lam p.1) (mu j) (nu p.2) : 𝕜) *
        ⟪u p.1, X.toEuclideanLin (v j)⟫_𝕜 * ⟪v j, Y.toEuclideanLin (w p.2)⟫_𝕜) •
        rankOne (u p.1) (w p.2) =
      ∑ i, ∑ j, ∑ l, ((ζ (lam i) (mu j) (nu l) : 𝕜) * ⟪u i, X.toEuclideanLin (v j)⟫_𝕜 *
        ⟪v j, Y.toEuclideanLin (w l)⟫_𝕜) • rankOne (u i) (w l) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_smul
  rw [← hprod]
  have hsq : ‖∑ p : ι × τ, (∑ j, (ζ (lam p.1) (mu j) (nu p.2) : 𝕜) *
      ⟪u p.1, X.toEuclideanLin (v j)⟫_𝕜 * ⟪v j, Y.toEuclideanLin (w p.2)⟫_𝕜) •
      rankOne (u p.1) (w p.2)‖ ^ 2 ≤ (M * ‖X‖ * ‖Y‖) ^ 2 := by
    rw [norm_sq_sum_orthonormal (orthonormal_rankOne_prod u w), Fintype.sum_prod_type]
    have hcs : ∀ i l,
        ‖∑ j, (ζ (lam i) (mu j) (nu l) : 𝕜) * ⟪u i, X.toEuclideanLin (v j)⟫_𝕜 *
          ⟪v j, Y.toEuclideanLin (w l)⟫_𝕜‖ ^ 2 ≤
        M ^ 2 * (∑ j, ‖⟪u i, X.toEuclideanLin (v j)⟫_𝕜‖ ^ 2) *
          (∑ j, ‖⟪v j, Y.toEuclideanLin (w l)⟫_𝕜‖ ^ 2) := fun i l ↦ by
      have h1 : ‖∑ j, (ζ (lam i) (mu j) (nu l) : 𝕜) * ⟪u i, X.toEuclideanLin (v j)⟫_𝕜 *
          ⟪v j, Y.toEuclideanLin (w l)⟫_𝕜‖ ≤
          M * ∑ j, ‖⟪u i, X.toEuclideanLin (v j)⟫_𝕜‖ * ‖⟪v j, Y.toEuclideanLin (w l)⟫_𝕜‖ := by
        refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [norm_mul, RCLike.norm_ofReal]
        rw [_root_.mul_assoc (|ζ (lam i) (mu j) (nu l)|)]
        exact mul_le_mul_of_nonneg_right (hM i j l) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have h2 := sq_le_sq' (by linarith [norm_nonneg (∑ j, (ζ (lam i) (mu j) (nu l) : 𝕜) *
        ⟪u i, X.toEuclideanLin (v j)⟫_𝕜 * ⟪v j, Y.toEuclideanLin (w l)⟫_𝕜), h1]) h1
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j ↦ ‖⟪u i, X.toEuclideanLin (v j)⟫_𝕜‖) (fun j ↦ ‖⟪v j, Y.toEuclideanLin (w l)⟫_𝕜‖)
      nlinarith [sq_nonneg M]
    calc ∑ i, ∑ l, ‖∑ j, (ζ (lam i) (mu j) (nu l) : 𝕜) * ⟪u i, X.toEuclideanLin (v j)⟫_𝕜 *
          ⟪v j, Y.toEuclideanLin (w l)⟫_𝕜‖ ^ 2
      _ ≤ ∑ i, ∑ l, M ^ 2 * (∑ j, ‖⟪u i, X.toEuclideanLin (v j)⟫_𝕜‖ ^ 2) *
          (∑ j, ‖⟪v j, Y.toEuclideanLin (w l)⟫_𝕜‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ hcs i l
      _ = ∑ i, (M ^ 2 * ∑ j, ‖⟪u i, X.toEuclideanLin (v j)⟫_𝕜‖ ^ 2) *
          (∑ l, ∑ j, ‖⟪v j, Y.toEuclideanLin (w l)⟫_𝕜‖ ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (M ^ 2 * ∑ i, ∑ j, ‖⟪u i, X.toEuclideanLin (v j)⟫_𝕜‖ ^ 2) *
          (∑ j, ∑ l, ‖⟪v j, Y.toEuclideanLin (w l)⟫_𝕜‖ ^ 2) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; conv_rhs => arg 2; rw [Finset.sum_comm]
      _ = (M * ‖X‖ * ‖Y‖) ^ 2 := by
        rw [sum_sq_inner_toEuclideanLin u lam hA v mu hB X,
          sum_sq_inner_toEuclideanLin v mu hB w nu hC Y]; ring
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (mul_nonneg hM0 (norm_nonneg X)) (norm_nonneg Y))).2

private lemma exists_nhds_eigenvalues₀_bound {A₀ : BipartiteTensor 𝕜 I I} (hA₀ : A₀.IsHermitian) :
    ∃ U ∈ 𝓝 A₀, ∀ (A : BipartiteTensor 𝕜 I I) (hA : A.IsHermitian), A ∈ U →
      ∀ k, |hA.eigenvalues₀ k| ≤ (∑ j, |hA₀.eigenvalues₀ j|) + 1 := by
  let V : Set {A : BipartiteTensor 𝕜 I I // A.IsHermitian} :=
    {A | ∀ k, |A.2.eigenvalues₀ k - hA₀.eigenvalues₀ k| < 1}
  have hV : IsOpen V := by
    rw [show V = ⋂ k, {A : {A : BipartiteTensor 𝕜 I I // A.IsHermitian} |
        |A.2.eigenvalues₀ k - hA₀.eigenvalues₀ k| < 1} by ext A; simp [V]]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_lt
      ((continuous_apply k).comp continuous_eigenvalues₀ |>.sub continuous_const |>.abs)
      continuous_const
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp hV
  have hA₀U : A₀ ∈ U := by
    change (⟨A₀, hA₀⟩ : {A : BipartiteTensor 𝕜 I I // A.IsHermitian}) ∈ Subtype.val ⁻¹' U
    rw [hUV]; intro k; simp
  refine ⟨U, hU.mem_nhds hA₀U, fun A hA hAU k ↦ ?_⟩
  have hk : (⟨A, hA⟩ : {A : BipartiteTensor 𝕜 I I // A.IsHermitian}) ∈ V := by rw [← hUV]; exact hAU
  have hle := abs_add_le (hA.eigenvalues₀ k - hA₀.eigenvalues₀ k) (hA₀.eigenvalues₀ k)
  rw [sub_add_cancel] at hle
  linarith [hk k,
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (hA₀.eigenvalues₀ j)) (Finset.mem_univ k)]

private lemma norm_le_add_one_of_mem_ball {Z Z₀ : BipartiteTensor 𝕜 I I}
    (hZ : Z ∈ Metric.ball Z₀ 1) : ‖Z‖ ≤ ‖Z₀‖ + 1 := by
  have h := norm_sub_norm_le Z Z₀; rw [← dist_eq_norm] at h; linarith [Metric.mem_ball.mp hZ]

private lemma continuous_tensor_mul :
    Continuous (fun p : BipartiteTensor 𝕜 I I × BipartiteTensor 𝕜 I I ↦ p.1.mul p.2) :=
  continuous_ofMatrix.comp
    ((continuous_toMatrix.comp continuous_fst).mul (continuous_toMatrix.comp continuous_snd))

private lemma continuousOn_tensor_mul {Ω : Type*} [TopologicalSpace Ω]
    {f g : Ω → BipartiteTensor 𝕜 I I} {s : Set Ω}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ (f x).mul (g x)) s :=
  continuous_tensor_mul.comp_continuousOn (hf.prodMk hg)

private lemma continuousOn_of_stoneWeierstrass_box
    {α Ω : Type*} [MetricSpace α] [MetricSpace Ω]
    (T : (α → ℝ) → Ω → BipartiteTensor 𝕜 I I)
    (hsub : ∀ f g x, T (fun a ↦ f a - g a) x = T f x - T g x)
    {S : Set Ω} {𝒜 : Subalgebra ℝ C(α, ℝ)} (hsep : 𝒜.SeparatesPoints)
    (h𝒜_cont : ∀ g ∈ 𝒜, ContinuousOn (fun x ↦ T (fun a ↦ g a) x) S)
    (happrox : ∀ x₀ ∈ S, ∃ (K : Set α) (U : Set Ω) (M : ℝ),
      IsCompact K ∧ U ∈ 𝓝 x₀ ∧ 0 ≤ M ∧
      ∀ (η : α → ℝ) (x : Ω) (δ : ℝ), 0 ≤ δ → x ∈ U → x ∈ S →
        (∀ a ∈ K, |η a| ≤ δ) → ‖T η x‖ ≤ δ * M)
    (f : α → ℝ) (hf : Continuous f) : ContinuousOn (T f) S := by
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  obtain ⟨K, U, M, hK, hU, hM0, hbound⟩ := happrox x₀ hx₀
  let δ : ℝ := ε / (3 * (M + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨g, hg𝒜, hg_near⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep ⟨f, hf⟩ hK hδ
  obtain ⟨η, hη, hη_cont⟩ := Metric.continuousOn_iff.mp (h𝒜_cont g hg𝒜)
    x₀ hx₀ (ε / 3) (by positivity)
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hU (Metric.ball_mem_nhds x₀ hη))
  refine ⟨r, hr, fun x hx hdist ↦ ?_⟩
  have hmem := hr_sub hdist
  have hdiff1 : ‖T f x - T (fun a ↦ g a) x‖ ≤ δ * M := by
    rw [← hsub]; refine hbound _ x δ hδ.le hmem.1 hx fun a ha ↦ ?_
    simpa [Real.norm_eq_abs, abs_sub_comm] using (hg_near a ha).le
  have hdiff2 : ‖T (fun a ↦ g a) x - T (fun a ↦ g a) x₀‖ < ε / 3 := by
    simpa [dist_eq_norm] using hη_cont x hx hmem.2
  have hdiff3 : ‖T (fun a ↦ g a) x₀ - T f x₀‖ ≤ δ * M := by
    rw [← hsub]; refine hbound _ x₀ δ hδ.le (mem_of_mem_nhds hU) hx₀ fun a ha ↦ ?_
    simpa [Real.norm_eq_abs] using (hg_near a ha).le
  have hM_lt : M < M + 1 := by linarith
  have h3_lt : δ * M < ε / 3 :=
    (mul_lt_mul_of_pos_left hM_lt hδ).trans_eq (by dsimp only [δ]; field_simp)
  have d1 := dist_triangle (T f x) (T (fun a ↦ g a) x) (T f x₀)
  have d2 := dist_triangle (T (fun a ↦ g a) x) (T (fun a ↦ g a) x₀) (T f x₀)
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at d1 d2; rw [dist_eq_norm]; linarith

private lemma mem_span_mul_of_mul_mem {A : Type*} [Ring A] [Algebra ℝ A] {P : Set A}
    (h1 : (1 : A) ∈ P) (hmul : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P)
    {f : A} (hf : f ∈ Algebra.adjoin ℝ P) : f ∈ Submodule.span ℝ P := by
  have hmul_span : ∀ x ∈ Submodule.span ℝ P, ∀ y ∈ Submodule.span ℝ P,
      x * y ∈ Submodule.span ℝ P := by
    intro x hx y hy
    induction hx using Submodule.span_induction generalizing y with
    | zero => simp
    | mem a ha =>
      induction hy using Submodule.span_induction with
      | zero => simp
      | mem b hb => exact Submodule.subset_span (hmul a ha b hb)
      | add _ _ _ _ ih₁ ih₂ => rw [_root_.mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul r _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
    | add _ _ _ _ ih₁ ih₂ => rw [_root_.add_mul]; exact Submodule.add_mem _ (ih₁ y hy) (ih₂ y hy)
    | smul r _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r (ih y hy)
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r (Submodule.subset_span h1)
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul _ _ _ _ hx hy => exact hmul_span _ hx _ hy

/-- Continuity of `doubleTensorIntegral ψ` on `{p | p.1.IsHermitian ∧ p.2.1.IsHermitian}` for any
continuous kernel `ψ : ℝ → ℝ → ℝ`. -/
theorem continuousOn_doubleTensorIntegral_of_continuous {ψ : ℝ → ℝ → ℝ}
    (hψ : Continuous (Function.uncurry ψ)) :
    ContinuousOn
      (fun p : BipartiteTensor 𝕜 I I × BipartiteTensor 𝕜 I I × BipartiteTensor 𝕜 I I ↦
        doubleTensorIntegral ψ p.1 p.2.1 p.2.2)
      {p | p.1.IsHermitian ∧ p.2.1.IsHermitian} := by
  let T := BipartiteTensor 𝕜 I I
  let P3 := T × T × T
  let S : Set P3 := {p | p.1.IsHermitian ∧ p.2.1.IsHermitian}
  let P₂ : Set C(ℝ × ℝ, ℝ) := {f | ∃ g h : C(ℝ, ℝ), f = ⟨fun q ↦ g q.1 * h q.2, by fun_prop⟩}
  let 𝒜 : Subalgebra ℝ C(ℝ × ℝ, ℝ) := Algebra.adjoin ℝ P₂
  have hP₂_one : (1 : C(ℝ × ℝ, ℝ)) ∈ P₂ := ⟨1, 1, by ext q; simp⟩
  have hP₂_mul : ∀ f₁ ∈ P₂, ∀ f₂ ∈ P₂, f₁ * f₂ ∈ P₂ := by
    rintro _ ⟨g₁, h₁, rfl⟩ _ ⟨g₂, h₂, rfl⟩; exact ⟨g₁ * g₂, h₁ * h₂, by ext q; simp; ring⟩
  have h𝒜_sep : 𝒜.SeparatesPoints := by
    intro p q hpq
    by_cases h1 : p.1 = q.1
    · let f₂ : C(ℝ × ℝ, ℝ) := ⟨fun r ↦ r.2, continuous_snd⟩
      have hm₂ : f₂ ∈ P₂ := ⟨1, ContinuousMap.id ℝ, by ext r; simp [f₂]⟩
      exact ⟨f₂, ⟨f₂, Algebra.subset_adjoin hm₂, rfl⟩, fun h ↦ hpq (Prod.ext h1 h)⟩
    · let f₁ : C(ℝ × ℝ, ℝ) := ⟨fun r ↦ r.1, continuous_fst⟩
      have hm₁ : f₁ ∈ P₂ := ⟨ContinuousMap.id ℝ, 1, by ext r; simp [f₁]⟩
      exact ⟨f₁, ⟨f₁, Algebra.subset_adjoin hm₁, rfl⟩, h1⟩
  have hspan_cont : ∀ f : C(ℝ × ℝ, ℝ), f ∈ Submodule.span ℝ P₂ →
      ContinuousOn (fun p : P3 ↦ doubleTensorIntegral (fun x y ↦ f (x, y)) p.1 p.2.1 p.2.2) S := by
    intro f hf
    induction hf using Submodule.span_induction with
    | zero => simpa [doubleTensorIntegral_def] using continuousOn_const
    | mem _ hmem =>
      rcases hmem with ⟨g, h, rfl⟩
      have h1 : ContinuousOn (fun p : P3 ↦ cfcTensor g p.1) S :=
        (continuousOn_cfcTensor g.continuous).comp continuous_fst.continuousOn fun _ hp ↦ hp.1
      have h2 : ContinuousOn (fun p : P3 ↦ cfcTensor h p.2.1) S :=
        (continuousOn_cfcTensor h.continuous).comp (continuous_fst.comp continuous_snd).continuousOn
          fun _ hp ↦ hp.2
      exact (continuousOn_tensor_mul
        (continuousOn_tensor_mul h1 (continuous_snd.comp continuous_snd).continuousOn) h2).congr
        fun p hp ↦ doubleTensorIntegral_mul_const g h hp.1 hp.2 p.2.2
    | add _ _ _ _ ih₁ ih₂ =>
      simp only [ContinuousMap.add_apply, doubleTensorIntegral_add_fun]; exact ih₁.add ih₂
    | smul r _ _ ih =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, doubleTensorIntegral_smul_fun]
      exact (continuousOn_const (c := r)).smul ih
  refine continuousOn_of_stoneWeierstrass_box
    (fun (f : ℝ × ℝ → ℝ) (p : P3) ↦ doubleTensorIntegral (fun x y ↦ f (x, y)) p.1 p.2.1 p.2.2)
    (fun f g p ↦ doubleTensorIntegral_sub_fun _ _ p.1 p.2.1 p.2.2)
    h𝒜_sep (fun g hg ↦ hspan_cont g (mem_span_mul_of_mul_mem hP₂_one hP₂_mul hg)) ?_
    (Function.uncurry ψ) hψ
  rintro ⟨A₀, B₀, X₀⟩ ⟨hA₀, hB₀⟩
  obtain ⟨UA, hUA, hUA_bound⟩ := exists_nhds_eigenvalues₀_bound hA₀
  obtain ⟨UB, hUB, hUB_bound⟩ := exists_nhds_eigenvalues₀_bound hB₀
  let R : ℝ := max ((∑ i, |hA₀.eigenvalues₀ i|) + 1) ((∑ j, |hB₀.eigenvalues₀ j|) + 1)
  refine ⟨Set.Icc (-R) R ×ˢ Set.Icc (-R) R, UA ×ˢ (UB ×ˢ Metric.ball X₀ 1), ‖X₀‖ + 1,
    isCompact_Icc.prod isCompact_Icc, ?_, by positivity, ?_⟩
  · rw [nhds_prod_eq, nhds_prod_eq]
    exact Filter.prod_mem_prod hUA (Filter.prod_mem_prod hUB (Metric.ball_mem_nhds X₀ one_pos))
  · rintro η ⟨A, B, X⟩ δ hδ ⟨hA_mem, hB_mem, hX_mem⟩ ⟨hA, hB⟩ hbox
    obtain ⟨u, hu, _⟩ := hA.exists_eigenDecomp; obtain ⟨v, hv, _⟩ := hB.exists_eigenDecomp
    refine (norm_doubleTensorIntegral_le _ u _ hu v _ hv X hδ fun i j ↦ hbox _ ⟨?_, ?_⟩).trans
      (mul_le_mul_of_nonneg_left (norm_le_add_one_of_mem_ball hX_mem) hδ)
    · exact abs_le.mp ((hUA_bound A hA hA_mem i).trans (le_max_left _ _))
    · exact abs_le.mp ((hUB_bound B hB hB_mem j).trans (le_max_right _ _))

/-- Continuity of `tripleTensorIntegral φ` on
`{p | p.1.IsHermitian ∧ p.2.1.IsHermitian ∧ p.2.2.1.IsHermitian}` for any continuous kernel
`φ : ℝ → ℝ → ℝ → ℝ`. -/
theorem continuousOn_tripleTensorIntegral_of_continuous {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : Continuous (fun q : ℝ × ℝ × ℝ ↦ φ q.1 q.2.1 q.2.2)) :
    ContinuousOn
      (fun p : BipartiteTensor 𝕜 I I × BipartiteTensor 𝕜 I I × BipartiteTensor 𝕜 I I ×
          BipartiteTensor 𝕜 I I × BipartiteTensor 𝕜 I I ↦
        tripleTensorIntegral φ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      {p | p.1.IsHermitian ∧ p.2.1.IsHermitian ∧ p.2.2.1.IsHermitian} := by
  let T := BipartiteTensor 𝕜 I I
  let P5 := T × T × T × T × T
  let S : Set P5 := {p | p.1.IsHermitian ∧ p.2.1.IsHermitian ∧ p.2.2.1.IsHermitian}
  let P₃ : Set C(ℝ × ℝ × ℝ, ℝ) :=
    {f | ∃ g h k : C(ℝ, ℝ), f = ⟨fun q ↦ g q.1 * h q.2.1 * k q.2.2, by fun_prop⟩}
  let 𝒜 : Subalgebra ℝ C(ℝ × ℝ × ℝ, ℝ) := Algebra.adjoin ℝ P₃
  have hP₃_one : (1 : C(ℝ × ℝ × ℝ, ℝ)) ∈ P₃ := ⟨1, 1, 1, by ext q; simp⟩
  have hP₃_mul : ∀ f₁ ∈ P₃, ∀ f₂ ∈ P₃, f₁ * f₂ ∈ P₃ := by
    rintro _ ⟨g₁, h₁, k₁, rfl⟩ _ ⟨g₂, h₂, k₂, rfl⟩
    exact ⟨g₁ * g₂, h₁ * h₂, k₁ * k₂, by ext q; simp; ring⟩
  have h𝒜_sep : 𝒜.SeparatesPoints := by
    intro p q hpq
    by_cases h1 : p.1 = q.1
    · by_cases h2 : p.2.1 = q.2.1
      · let f₃ : C(ℝ × ℝ × ℝ, ℝ) := ⟨fun r ↦ r.2.2, continuous_snd.comp continuous_snd⟩
        have hm₃ : f₃ ∈ P₃ := ⟨1, 1, ContinuousMap.id ℝ, by ext r; simp [f₃]⟩
        exact ⟨f₃, ⟨f₃, Algebra.subset_adjoin hm₃, rfl⟩,
          fun h ↦ hpq (Prod.ext h1 (Prod.ext h2 h))⟩
      · let f₂ : C(ℝ × ℝ × ℝ, ℝ) := ⟨fun r ↦ r.2.1, continuous_fst.comp continuous_snd⟩
        have hm₂ : f₂ ∈ P₃ := ⟨1, ContinuousMap.id ℝ, 1, by ext r; simp [f₂]⟩
        exact ⟨f₂, ⟨f₂, Algebra.subset_adjoin hm₂, rfl⟩, h2⟩
    · let f₁ : C(ℝ × ℝ × ℝ, ℝ) := ⟨fun r ↦ r.1, continuous_fst⟩
      have hm₁ : f₁ ∈ P₃ := ⟨ContinuousMap.id ℝ, 1, 1, by ext r; simp [f₁]⟩
      exact ⟨f₁, ⟨f₁, Algebra.subset_adjoin hm₁, rfl⟩, h1⟩
  have hspan_cont : ∀ f : C(ℝ × ℝ × ℝ, ℝ), f ∈ Submodule.span ℝ P₃ →
      ContinuousOn
        (fun p : P5 ↦ tripleTensorIntegral (fun x y z ↦ f (x, y, z)) p.1 p.2.1 p.2.2.1
          p.2.2.2.1 p.2.2.2.2) S := by
    intro f hf
    induction hf using Submodule.span_induction with
    | zero => simpa [tripleTensorIntegral_def] using continuousOn_const
    | mem _ hmem =>
      rcases hmem with ⟨g, h, k, rfl⟩
      have h1 : ContinuousOn (fun p : P5 ↦ cfcTensor g p.1) S :=
        (continuousOn_cfcTensor g.continuous).comp continuous_fst.continuousOn fun _ hp ↦ hp.1
      have h2 : ContinuousOn (fun p : P5 ↦ cfcTensor h p.2.1) S :=
        (continuousOn_cfcTensor h.continuous).comp (continuous_fst.comp continuous_snd).continuousOn
          fun _ hp ↦ hp.2.1
      have h3 : ContinuousOn (fun p : P5 ↦ cfcTensor k p.2.2.1) S :=
        (continuousOn_cfcTensor k.continuous).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn
          fun _ hp ↦ hp.2.2
      have hX : ContinuousOn (fun p : P5 ↦ p.2.2.2.1) S :=
        (continuous_fst.comp (continuous_snd.comp
          (continuous_snd.comp continuous_snd))).continuousOn
      have hY : ContinuousOn (fun p : P5 ↦ p.2.2.2.2) S :=
        (continuous_snd.comp (continuous_snd.comp
          (continuous_snd.comp continuous_snd))).continuousOn
      exact (continuousOn_tensor_mul (continuousOn_tensor_mul
        (continuousOn_tensor_mul (continuousOn_tensor_mul h1 hX) h2) hY) h3).congr fun p hp ↦
        tripleTensorIntegral_mul_const g h k hp.1 hp.2.1 hp.2.2 p.2.2.2.1 p.2.2.2.2
    | add _ _ _ _ ih₁ ih₂ =>
      simp only [ContinuousMap.add_apply, tripleTensorIntegral_add_fun]; exact ih₁.add ih₂
    | smul r _ _ ih =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, tripleTensorIntegral_smul_fun]
      exact (continuousOn_const (c := r)).smul ih
  refine continuousOn_of_stoneWeierstrass_box
    (fun (f : ℝ × ℝ × ℝ → ℝ) (p : P5) ↦
      tripleTensorIntegral (fun x y z ↦ f (x, y, z)) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun f g p ↦ tripleTensorIntegral_sub_fun _ _ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    h𝒜_sep (fun g hg ↦ hspan_cont g (mem_span_mul_of_mul_mem hP₃_one hP₃_mul hg)) ?_
    (fun q : ℝ × ℝ × ℝ ↦ φ q.1 q.2.1 q.2.2) hφ
  rintro ⟨A₀, B₀, C₀, X₀, Y₀⟩ ⟨hA₀, hB₀, hC₀⟩
  obtain ⟨UA, hUA, hUA_bound⟩ := exists_nhds_eigenvalues₀_bound hA₀
  obtain ⟨UB, hUB, hUB_bound⟩ := exists_nhds_eigenvalues₀_bound hB₀
  obtain ⟨UC, hUC, hUC_bound⟩ := exists_nhds_eigenvalues₀_bound hC₀
  let R : ℝ := max ((∑ i, |hA₀.eigenvalues₀ i|) + 1)
    (max ((∑ j, |hB₀.eigenvalues₀ j|) + 1) ((∑ l, |hC₀.eigenvalues₀ l|) + 1))
  refine ⟨Set.Icc (-R) R ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R),
    UA ×ˢ (UB ×ˢ (UC ×ˢ (Metric.ball X₀ 1 ×ˢ Metric.ball Y₀ 1))),
    (‖X₀‖ + 1) * (‖Y₀‖ + 1),
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), ?_, by positivity, ?_⟩
  · rw [nhds_prod_eq, nhds_prod_eq, nhds_prod_eq, nhds_prod_eq]
    exact Filter.prod_mem_prod hUA (Filter.prod_mem_prod hUB (Filter.prod_mem_prod hUC
      (Filter.prod_mem_prod (Metric.ball_mem_nhds X₀ one_pos) (Metric.ball_mem_nhds Y₀ one_pos))))
  · rintro η ⟨A, B, C, X, Y⟩ δ hδ ⟨hA_mem, hB_mem, hC_mem, hX_mem, hY_mem⟩ ⟨hA, hB, hC⟩ hbox
    obtain ⟨u, hu, _⟩ := hA.exists_eigenDecomp
    obtain ⟨v, hv, _⟩ := hB.exists_eigenDecomp; obtain ⟨w, hw, _⟩ := hC.exists_eigenDecomp
    have hle : ‖tripleTensorIntegral (fun x y z ↦ η (x, y, z)) A B C X Y‖ ≤ δ * ‖X‖ * ‖Y‖ := by
      refine norm_tripleTensorIntegral_le _ u _ hu v _ hv w _ hw X Y hδ fun i j l ↦
        hbox _ ⟨?_, ?_, ?_⟩
      · exact abs_le.mp ((hUA_bound A hA hA_mem i).trans (le_max_left _ _))
      · exact abs_le.mp ((hUB_bound B hB hB_mem j).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
      · exact abs_le.mp ((hUC_bound C hC hC_mem l).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
    have hXY : ‖X‖ * ‖Y‖ ≤ (‖X₀‖ + 1) * (‖Y₀‖ + 1) :=
      mul_le_mul (norm_le_add_one_of_mem_ball hX_mem) (norm_le_add_one_of_mem_ball hY_mem)
        (norm_nonneg Y) (by positivity)
    calc ‖tripleTensorIntegral (fun x y z ↦ η (x, y, z)) A B C X Y‖
      _ ≤ δ * ‖X‖ * ‖Y‖ := hle
      _ = δ * (‖X‖ * ‖Y‖) := by ring
      _ ≤ δ * ((‖X₀‖ + 1) * (‖Y₀‖ + 1)) := mul_le_mul_of_nonneg_left hXY hδ

private lemma isClosed_isHermitian : IsClosed {A : BipartiteTensor 𝕜 I I | A.IsHermitian} := by
  rw [show {A : BipartiteTensor 𝕜 I I | A.IsHermitian} = {A | A.conjTranspose = A} by
    ext A; exact isHermitian_iff_conjTranspose A]
  exact isClosed_eq (continuous_ofMatrix.comp (continuous_matrix fun i j ↦
    continuous_star.comp (PiLp.continuous_apply 2 _ (j, i)))) continuous_id

private lemma measurable_of_tensorIntegral_ops
    {α Ω E : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (T : (α → ℝ) → Ω → E)
    (hadd : ∀ f g x, T (fun a ↦ f a + g a) x = T f x + T g x)
    (hsub : ∀ f g x, T (fun a ↦ f a - g a) x = T f x - T g x)
    (hsmul : ∀ (c : ℝ) f x, T (fun a ↦ c * f a) x = c • T f x)
    {S : Set Ω} (hS : IsClosed S) (hoff : ∀ f x, x ∉ S → T f x = 0)
    (hcont : ∀ f, Continuous f → ContinuousOn (T f) S)
    (hlim : ∀ (F : ℕ → α → ℝ) f x,
      (∀ a, Tendsto (fun n ↦ F n a) atTop (𝓝 (f a))) →
      Tendsto (fun n ↦ T (F n) x) atTop (𝓝 (T f x)))
    {f : α → ℝ} (hf : Measurable f) : Measurable (T f) := by
  classical
  have hT_cont : ∀ g, Continuous g → Measurable (T g) := fun g hg ↦ by
    have hpw : T g = S.piecewise (T g) 0 := by
      ext x; by_cases hx : x ∈ S
      · rw [Set.piecewise_eq_of_mem _ _ _ hx]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hx, Pi.zero_apply, hoff g x hx]
    rw [hpw]; exact (hcont g hg).measurable_piecewise continuousOn_const hS.measurableSet
  have hT_lim : ∀ (F : ℕ → α → ℝ) g, (∀ n, Measurable (T (F n))) →
      (∀ a, Tendsto (fun n ↦ F n a) atTop (𝓝 (g a))) → Measurable (T g) := fun F g hFn hFg ↦
    measurable_of_tendsto_metrizable hFn (tendsto_pi_nhds.2 fun x ↦ hlim F g x hFg)
  have hT_ind : ∀ U : Set α, MeasurableSet U → Measurable (T (U.indicator (fun _ ↦ (1 : ℝ)))) := by
    intro U hU
    induction U, hU using MeasurableSet.induction_on_open with
    | isOpen U hU_open =>
      have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun _ ↦ Nat.one_div_pos_of_nat
      let F : ℕ → α → ℝ := fun k a ↦ 1 - ((thickenedIndicator (hδ k) Uᶜ a : NNReal) : ℝ)
      refine hT_lim F _ (fun k ↦ hT_cont _ (continuous_const.sub
        (NNReal.continuous_coe.comp (thickenedIndicator (hδ k) Uᶜ).continuous))) fun a ↦ ?_
      have h := (NNReal.continuous_coe.tendsto _).comp <| tendsto_pi_nhds.1
        (thickenedIndicator_tendsto_indicator_closure hδ
          tendsto_one_div_add_atTop_nhds_zero_nat Uᶜ) a
      rw [hU_open.isClosed_compl.closure_eq] at h
      have h1 : U.indicator (fun _ ↦ (1 : ℝ)) a =
          1 - ((Uᶜ.indicator (fun _ ↦ (1 : NNReal)) a : NNReal) : ℝ) := by
        by_cases ha : a ∈ U <;> simp [ha]
      rw [h1]; exact tendsto_const_nhds.sub h
    | compl U _ ih =>
      have heq : (fun a ↦ Uᶜ.indicator (fun _ ↦ (1 : ℝ)) a) =
          fun a ↦ (1 : ℝ) - U.indicator (fun _ ↦ (1 : ℝ)) a := by
        ext a; by_cases ha : a ∈ U <;> simp [ha]
      have hT_sub : T (Uᶜ.indicator (fun _ ↦ (1 : ℝ))) =
          fun x ↦ T (fun _ ↦ 1) x - T (U.indicator (fun _ ↦ (1 : ℝ))) x := by
        ext x; rw [show Uᶜ.indicator (fun _ ↦ (1 : ℝ)) =
          fun a ↦ (1 : ℝ) - U.indicator (fun _ ↦ (1 : ℝ)) a from heq, hsub]
      rw [hT_sub]; exact continuous_sub.measurable.comp ((hT_cont _ continuous_const).prodMk ih)
    | iUnion g hdisj _ ih =>
      let F : ℕ → α → ℝ := fun n a ↦ ∑ i ∈ Finset.range n, (g i).indicator (fun _ ↦ (1 : ℝ)) a
      have hFn : ∀ n, Measurable (T (F n)) := by
        intro n; induction n with
        | zero => simpa [F] using hT_cont _ continuous_const
        | succ n ihn =>
          have hstep : T (F (n + 1)) =
              fun x ↦ T (F n) x + T ((g n).indicator (fun _ ↦ (1 : ℝ))) x := by
            ext x; simp only [F, Finset.sum_range_succ, hadd]
          rw [hstep]; exact continuous_add.measurable.comp (ihn.prodMk (ih n))
      refine hT_lim F _ hFn fun a ↦ ?_
      by_cases ha : a ∈ ⋃ i, g i
      · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp ha
        refine tendsto_atTop_of_eventually_const (i₀ := i₀ + 1) fun n hn ↦ ?_
        have hmem : i₀ ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        dsimp only [F]; rw [Finset.sum_eq_single i₀ (fun i _ hii ↦ ?_) (fun h ↦ absurd hmem h)]
        · simp [ha, hi₀]
        · simp [Set.disjoint_left.mp (hdisj hii.symm) hi₀]
      · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
        have hnot : ∀ i, a ∉ g i := fun i hi ↦ ha (Set.mem_iUnion.mpr ⟨i, hi⟩)
        dsimp only [F]; rw [Set.indicator_of_notMem ha]
        exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hnot i) _
  have hT_nonneg : ∀ g : α → ℝ, (∀ a, 0 ≤ g a) → Measurable g → Measurable (T g) := by
    intro g hg0 hg
    let g_enn : α → ENNReal := fun a ↦ ENNReal.ofReal (g a)
    let F : ℕ → α → ℝ := fun n a ↦ (SimpleFunc.eapprox g_enn n a).toReal
    have hFn : ∀ n, Measurable (T (F n)) := by
      intro n; let s := SimpleFunc.eapprox g_enn n
      have hs_eq : F n = fun a ↦ ∑ r ∈ s.range, r.toReal * (s ⁻¹' {r}).indicator (fun _ ↦ 1) a := by
        ext a; dsimp only [F, s]; rw [Finset.sum_eq_single (SimpleFunc.eapprox g_enn n a)]
        · simp
        · intro r _ hr; simp [hr.symm]
        · intro hmem; exact absurd (SimpleFunc.mem_range_self _ a) hmem
      have hsum_meas : ∀ t : Finset ENNReal,
          Measurable (T (fun a ↦ ∑ r ∈ t, r.toReal * (s ⁻¹' {r}).indicator (fun _ ↦ 1) a)) := by
        intro t; induction t using Finset.induction_on with
        | empty => simpa using hT_cont _ continuous_const
        | @insert r t hr iht =>
          have hstep : T (fun a ↦ ∑ y ∈ insert r t,
              y.toReal * (s ⁻¹' {y}).indicator (fun _ ↦ 1) a) =
              fun x ↦ r.toReal • T ((s ⁻¹' {r}).indicator (fun _ ↦ 1)) x +
                T (fun a ↦ ∑ y ∈ t, y.toReal * (s ⁻¹' {y}).indicator (fun _ ↦ 1) a) x := by
            ext x; simp_rw [Finset.sum_insert hr]; rw [hadd, hsmul]
          rw [hstep]; exact continuous_add.measurable.comp
            ((continuous_smul.measurable.comp
              (measurable_const.prodMk (hT_ind _ (s.measurableSet_preimage {r})))).prodMk iht)
      rw [hs_eq]; exact hsum_meas s.range
    refine hT_lim F g hFn fun a ↦ ?_
    have h_real := (ENNReal.continuousAt_toReal (by simp)).tendsto.comp
      (SimpleFunc.tendsto_eapprox (ENNReal.measurable_ofReal.comp hg) a)
    dsimp only [F]
    rw [show (fun n ↦ ((SimpleFunc.eapprox g_enn n) a).toReal) =
      ENNReal.toReal ∘ fun n ↦ (SimpleFunc.eapprox g_enn n) a from rfl,
      ← ENNReal.toReal_ofReal (hg0 a)]
    exact h_real
  have hdecomp : T f = fun x ↦ T (fun a ↦ max (f a) 0) x - T (fun a ↦ max (-f a) 0) x := by
    ext x
    have hf_eq : f = fun a ↦ max (f a) 0 - max (-f a) 0 := by
      ext a; rcases le_total 0 (f a) with ha | ha <;> simp [ha]
    nth_rw 1 [hf_eq]; exact hsub _ _ x
  rw [hdecomp]; exact continuous_sub.measurable.comp
    ((hT_nonneg _ (fun a ↦ le_max_right _ _) (hf.max measurable_const)).prodMk
      (hT_nonneg _ (fun a ↦ le_max_right _ _) (hf.neg.max measurable_const)))

private lemma tendsto_sum_univ {ι E : Type*} [Fintype ι] [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {F : ℕ → ι → E} {f : ι → E}
    (h : ∀ i, Tendsto (fun n ↦ F n i) atTop (𝓝 (f i))) :
    Tendsto (fun n ↦ ∑ i, F n i) atTop (𝓝 (∑ i, f i)) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (h a).add ih

/-- For any Borel measurable kernel `ψ : ℝ × ℝ → ℝ`, `(A, B, X) ↦ doubleTensorIntegral ψ A B X` is
Borel measurable. -/
@[fun_prop]
theorem measurable_doubleTensorIntegral {ψ : ℝ → ℝ → ℝ}
    (hψ : Measurable (Function.uncurry ψ)) :
    Measurable
      (fun p : BipartiteTensor 𝕜 I I × BipartiteTensor 𝕜 I I × BipartiteTensor 𝕜 I I ↦
        doubleTensorIntegral ψ p.1 p.2.1 p.2.2) := by
  let S : Set (BipartiteTensor 𝕜 I I × BipartiteTensor 𝕜 I I × BipartiteTensor 𝕜 I I) :=
    {p | p.1.IsHermitian ∧ p.2.1.IsHermitian}
  have hS : IsClosed S := (isClosed_isHermitian.preimage continuous_fst).inter
    (isClosed_isHermitian.preimage (continuous_fst.comp continuous_snd))
  refine measurable_of_tensorIntegral_ops
    (fun f p ↦ doubleTensorIntegral (fun x y ↦ f (x, y)) p.1 p.2.1 p.2.2)
    (fun f g p ↦ doubleTensorIntegral_add_fun _ _ p.1 p.2.1 p.2.2)
    (fun f g p ↦ doubleTensorIntegral_sub_fun _ _ p.1 p.2.1 p.2.2)
    (fun c f p ↦ doubleTensorIntegral_smul_fun c _ p.1 p.2.1 p.2.2) hS
    (fun f p hp ↦ doubleTensorIntegral_of_not_isHermitian _ hp p.2.2)
    (fun f hf ↦ continuousOn_doubleTensorIntegral_of_continuous (ψ := fun x y ↦ f (x, y)) hf)
    (fun F f p hFf ↦ ?_) hψ
  by_cases hp : p.1.IsHermitian ∧ p.2.1.IsHermitian
  · obtain ⟨u, hu, _⟩ := hp.1.exists_eigenDecomp; obtain ⟨v, hv, _⟩ := hp.2.exists_eigenDecomp
    simp_rw [doubleTensorIntegral_eq_sum _ u _ hu v _ hv]
    refine tendsto_sum_univ fun i ↦ tendsto_sum_univ fun j ↦ ?_
    exact ((RCLike.continuous_ofReal.tendsto _).comp
      (hFf (hp.1.eigenvalues₀ i, hp.2.eigenvalues₀ j))).smul_const _
  · simp [doubleTensorIntegral_of_not_isHermitian _ hp]

/-- For any Borel measurable kernel `φ : ℝ × ℝ × ℝ → ℝ`,
`(A, B, C, X, Y) ↦ tripleTensorIntegral φ A B C X Y` is Borel measurable. -/
@[fun_prop]
theorem measurable_tripleTensorIntegral {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : Measurable (fun q : ℝ × ℝ × ℝ ↦ φ q.1 q.2.1 q.2.2)) :
    Measurable
      (fun p : BipartiteTensor 𝕜 I I × BipartiteTensor 𝕜 I I × BipartiteTensor 𝕜 I I ×
          BipartiteTensor 𝕜 I I × BipartiteTensor 𝕜 I I ↦
        tripleTensorIntegral φ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let T := BipartiteTensor 𝕜 I I
  have : BorelSpace (T × T) := inferInstance
  have : BorelSpace (T × T × T) := inferInstance
  have : BorelSpace (T × T × T × T) := inferInstance
  have : BorelSpace (T × T × T × T × T) := inferInstance
  let S : Set (T × T × T × T × T) := {p | p.1.IsHermitian ∧ p.2.1.IsHermitian ∧ p.2.2.1.IsHermitian}
  have hS : IsClosed S := (isClosed_isHermitian.preimage continuous_fst).inter
    ((isClosed_isHermitian.preimage (continuous_fst.comp continuous_snd)).inter
      (isClosed_isHermitian.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  refine measurable_of_tensorIntegral_ops
    (fun f p ↦ tripleTensorIntegral (fun x y z ↦ f (x, y, z)) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun f g p ↦ tripleTensorIntegral_add_fun _ _ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun f g p ↦ tripleTensorIntegral_sub_fun _ _ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun c f p ↦ tripleTensorIntegral_smul_fun c _ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) hS
    (fun f p hp ↦ tripleTensorIntegral_of_not_isHermitian _ hp p.2.2.2.1 p.2.2.2.2)
    (fun f hf ↦ continuousOn_tripleTensorIntegral_of_continuous (φ := fun x y z ↦ f (x, y, z)) hf)
    (fun F f p hFf ↦ ?_) hφ
  by_cases hp : p.1.IsHermitian ∧ p.2.1.IsHermitian ∧ p.2.2.1.IsHermitian
  · obtain ⟨u, hu, _⟩ := hp.1.exists_eigenDecomp
    obtain ⟨v, hv, _⟩ := hp.2.1.exists_eigenDecomp; obtain ⟨w, hw, _⟩ := hp.2.2.exists_eigenDecomp
    simp_rw [tripleTensorIntegral_eq_sum _ u _ hu v _ hv w _ hw]
    refine tendsto_sum_univ fun i ↦ tendsto_sum_univ fun j ↦ tendsto_sum_univ fun l ↦ ?_
    exact ((RCLike.continuous_ofReal.tendsto _).comp
      (hFf (hp.1.eigenvalues₀ i, hp.2.1.eigenvalues₀ j, hp.2.2.eigenvalues₀ l))).smul_const _
  · simp [tripleTensorIntegral_of_not_isHermitian _ hp]

end ContinuityAndMeasurability

/-! ### 4. Perturbation Formulas and Telescoping Identity -/

section Perturbation

private lemma rankOne_self_mul_sub_mul_rankOne_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A B : BipartiteTensor 𝕜 I I}
    (u : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (lam : ι → ℝ)
    (hA : A = ∑ i', (lam i' : 𝕜) • rankOne (u i') (u i'))
    (v : OrthonormalBasis κ 𝕜 (EuclideanSpace 𝕜 (MultiIdx N I))) (mu : κ → ℝ)
    (hB : B = ∑ j', (mu j' : 𝕜) • rankOne (v j') (v j')) (i : ι) (j : κ) :
    ((rankOne (u i) (u i)).mul (A - B)).mul (rankOne (v j) (v j)) =
      ((lam i - mu j : ℝ) : 𝕜) • ((rankOne (u i) (u i)).mul (rankOne (v j) (v j))) := by
  rw [mul_sub_tensor, sub_mul_tensor, rankOne_self_mul_eigenDecomp u lam hA i,
    _root_.BipartiteTensor.smul_mul, _root_.BipartiteTensor.mul_assoc,
    eigenDecomp_mul_rankOne_self v mu hB j, _root_.BipartiteTensor.mul_smul, ← sub_smul,
    ← RCLike.ofReal_sub]

/-- Exact finite-difference perturbation formula for `cfcTensor`. -/
theorem cfcTensor_sub_cfcTensor (f : ℝ → ℝ) {A B : BipartiteTensor 𝕜 I I}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    cfcTensor f A - cfcTensor f B = doubleTensorIntegral (dividedDiff₁ f) A B (A - B) := by
  obtain ⟨u, hu, _⟩ := hA.exists_eigenDecomp; obtain ⟨v, hv, _⟩ := hB.exists_eigenDecomp
  rw [doubleTensorIntegral_eq_sum _ u _ hu v _ hv (A - B),
    cfcTensor_eq_sum_of_eigenDecomp f u _ hu, cfcTensor_eq_sum_of_eigenDecomp f v _ hv]
  have hA_expand : ∑ i, (f (hA.eigenvalues₀ i) : 𝕜) • rankOne (u i) (u i) =
      ∑ i, ∑ j, (f (hA.eigenvalues₀ i) : 𝕜) •
        ((rankOne (u i) (u i)).mul (rankOne (v j) (v j))) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.smul_sum, mul_sum_rankOne_self v]
  have hB_expand : ∑ j, (f (hB.eigenvalues₀ j) : 𝕜) • rankOne (v j) (v j) =
      ∑ i, ∑ j, (f (hB.eigenvalues₀ j) : 𝕜) •
        ((rankOne (u i) (u i)).mul (rankOne (v j) (v j))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.smul_sum, sum_rankOne_mul_self u]
  rw [hA_expand, hB_expand, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rankOne_self_mul_sub_mul_rankOne_self u _ hu v _ hv i j, smul_smul,
    ← RCLike.ofReal_mul, dividedDiff₁_mul_sub, ← sub_smul, ← RCLike.ofReal_sub]

/-- Intertwiner commutator finite-difference formula (left multiplier `D`). -/
theorem mul_cfcTensor_sub_cfcTensor_mul (f : ℝ → ℝ) {A B : BipartiteTensor 𝕜 I I}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (D : BipartiteTensor 𝕜 I I) :
    D.mul (cfcTensor f A) - (cfcTensor f B).mul D =
      doubleTensorIntegral (dividedDiff₁ f) B A (D.mul A - B.mul D) := by
  obtain ⟨u, hu, _⟩ := hB.exists_eigenDecomp; obtain ⟨v, hv, _⟩ := hA.exists_eigenDecomp
  rw [doubleTensorIntegral_eq_sum _ u _ hu v _ hv (D.mul A - B.mul D),
    cfcTensor_eq_sum_of_eigenDecomp f v _ hv, cfcTensor_eq_sum_of_eigenDecomp f u _ hu]
  have hDA : D.mul (∑ j, (f (hA.eigenvalues₀ j) : 𝕜) • rankOne (v j) (v j)) =
      ∑ i, ∑ j, (f (hA.eigenvalues₀ j) : 𝕜) •
        ((rankOne (u i) (u i)).mul D).mul (rankOne (v j) (v j)) := by
    conv_lhs => rw [← _root_.BipartiteTensor.one_mul D, ← sum_rankOne_orthonormalBasis u]
    simp_rw [_root_.BipartiteTensor.sum_mul, _root_.BipartiteTensor.mul_sum,
      _root_.BipartiteTensor.mul_smul]
  have hBD : (∑ i, (f (hB.eigenvalues₀ i) : 𝕜) • rankOne (u i) (u i)).mul D =
      ∑ i, ∑ j, (f (hB.eigenvalues₀ i) : 𝕜) •
        ((rankOne (u i) (u i)).mul D).mul (rankOne (v j) (v j)) := by
    conv_lhs =>
      rw [← _root_.BipartiteTensor.mul_one
          ((∑ i, (f (hB.eigenvalues₀ i) : 𝕜) • rankOne (u i) (u i)).mul D),
        ← sum_rankOne_orthonormalBasis v]
    simp_rw [_root_.BipartiteTensor.sum_mul, _root_.BipartiteTensor.mul_sum,
      _root_.BipartiteTensor.smul_mul]
  rw [hDA, hBD, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiff : ((rankOne (u i) (u i)).mul (D.mul A - B.mul D)).mul (rankOne (v j) (v j)) =
      ((hA.eigenvalues₀ j - hB.eigenvalues₀ i : ℝ) : 𝕜) •
        ((rankOne (u i) (u i)).mul D).mul (rankOne (v j) (v j)) := by
    rw [mul_sub_tensor, sub_mul_tensor,
      _root_.BipartiteTensor.mul_assoc (rankOne (u i) (u i)) (D.mul A),
      _root_.BipartiteTensor.mul_assoc D A, eigenDecomp_mul_rankOne_self v _ hv j,
      _root_.BipartiteTensor.mul_smul, _root_.BipartiteTensor.mul_smul,
      ← _root_.BipartiteTensor.mul_assoc (rankOne (u i) (u i)) D (rankOne (v j) (v j)),
      ← _root_.BipartiteTensor.mul_assoc (rankOne (u i) (u i)) B D,
      rankOne_self_mul_eigenDecomp u _ hu i,
      _root_.BipartiteTensor.smul_mul, _root_.BipartiteTensor.smul_mul, ← sub_smul,
      ← RCLike.ofReal_sub]
  rw [hdiff, smul_smul, ← RCLike.ofReal_mul, dividedDiff₁_comm f (hB.eigenvalues₀ i),
    dividedDiff₁_mul_sub, ← sub_smul, ← RCLike.ofReal_sub]

/-- Intertwiner commutator finite-difference formula (right multiplier `D`). -/
theorem cfcTensor_mul_sub_mul_cfcTensor (f : ℝ → ℝ) {A B : BipartiteTensor 𝕜 I I}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (D : BipartiteTensor 𝕜 I I) :
    (cfcTensor f A).mul D - D.mul (cfcTensor f B) =
      doubleTensorIntegral (dividedDiff₁ f) A B (A.mul D - D.mul B) := by
  have h := mul_cfcTensor_sub_cfcTensor_mul f hB hA D
  rw [← neg_sub (D.mul (cfcTensor f B)), h, ← doubleTensorIntegral_neg_left, neg_sub]

/-- Left second-order perturbation identity for `doubleTensorIntegral (dividedDiff₁ f)`. -/
theorem doubleTensorIntegral_sub_doubleTensorIntegral_left {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {A₁ A₂ B : BipartiteTensor 𝕜 I I}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (hB : B.IsHermitian)
    (X : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral (dividedDiff₁ f) A₁ B X -
      doubleTensorIntegral (dividedDiff₁ f) A₂ B X =
      tripleTensorIntegral (dividedDiff₂ f) A₁ A₂ B (A₁ - A₂) X := by
  obtain ⟨u₁, hu₁, _⟩ := hA₁.exists_eigenDecomp
  obtain ⟨u₂, hu₂, _⟩ := hA₂.exists_eigenDecomp; obtain ⟨v, hv, _⟩ := hB.exists_eigenDecomp
  rw [doubleTensorIntegral_eq_sum _ u₁ _ hu₁ v _ hv X,
    doubleTensorIntegral_eq_sum _ u₂ _ hu₂ v _ hv X,
    tripleTensorIntegral_eq_sum _ u₁ _ hu₁ u₂ _ hu₂ v _ hv (A₁ - A₂) X]
  have h1 :
      ∑ i, ∑ l, (dividedDiff₁ f (hA₁.eigenvalues₀ i) (hB.eigenvalues₀ l) : 𝕜) •
          ((rankOne (u₁ i) (u₁ i)).mul X).mul (rankOne (v l) (v l)) =
        ∑ i, ∑ j, ∑ l, (dividedDiff₁ f (hA₁.eigenvalues₀ i) (hB.eigenvalues₀ l) : 𝕜) •
          ((((rankOne (u₁ i) (u₁ i)).mul (rankOne (u₂ j) (u₂ j))).mul X).mul
            (rankOne (v l) (v l))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [← Finset.smul_sum, ← _root_.BipartiteTensor.sum_mul, ← _root_.BipartiteTensor.sum_mul,
        mul_sum_rankOne_self u₂]
  have h2 :
      ∑ j, ∑ l, (dividedDiff₁ f (hA₂.eigenvalues₀ j) (hB.eigenvalues₀ l) : 𝕜) •
          ((rankOne (u₂ j) (u₂ j)).mul X).mul (rankOne (v l) (v l)) =
        ∑ i, ∑ j, ∑ l, (dividedDiff₁ f (hA₂.eigenvalues₀ j) (hB.eigenvalues₀ l) : 𝕜) •
          ((((rankOne (u₁ i) (u₁ i)).mul (rankOne (u₂ j) (u₂ j))).mul X).mul
            (rankOne (v l) (v l))) := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [← Finset.smul_sum, ← _root_.BipartiteTensor.sum_mul, ← _root_.BipartiteTensor.sum_mul,
        sum_rankOne_mul_self u₁]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [rankOne_self_mul_sub_mul_rankOne_self u₁ _ hu₁ u₂ _ hu₂ i j,
    _root_.BipartiteTensor.smul_mul, _root_.BipartiteTensor.smul_mul, smul_smul,
    ← RCLike.ofReal_mul, ← dividedDiff₁_sub_dividedDiff₁_left hf, RCLike.ofReal_sub, sub_smul]

/-- Right second-order perturbation identity for `doubleTensorIntegral (dividedDiff₁ f)`. -/
theorem doubleTensorIntegral_sub_doubleTensorIntegral_right {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {A B₁ B₂ : BipartiteTensor 𝕜 I I}
    (hA : A.IsHermitian) (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
    (X : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral (dividedDiff₁ f) A B₁ X -
      doubleTensorIntegral (dividedDiff₁ f) A B₂ X =
      tripleTensorIntegral (dividedDiff₂ f) A B₁ B₂ X (B₁ - B₂) := by
  obtain ⟨u, hu, _⟩ := hA.exists_eigenDecomp
  obtain ⟨v₁, hv₁, _⟩ := hB₁.exists_eigenDecomp; obtain ⟨v₂, hv₂, _⟩ := hB₂.exists_eigenDecomp
  rw [doubleTensorIntegral_eq_sum _ u _ hu v₁ _ hv₁ X,
    doubleTensorIntegral_eq_sum _ u _ hu v₂ _ hv₂ X,
    tripleTensorIntegral_eq_sum _ u _ hu v₁ _ hv₁ v₂ _ hv₂ X (B₁ - B₂)]
  have h1 :
      ∑ i, ∑ j, (dividedDiff₁ f (hA.eigenvalues₀ i) (hB₁.eigenvalues₀ j) : 𝕜) •
          ((rankOne (u i) (u i)).mul X).mul (rankOne (v₁ j) (v₁ j)) =
        ∑ i, ∑ j, ∑ l, (dividedDiff₁ f (hA.eigenvalues₀ i) (hB₁.eigenvalues₀ j) : 𝕜) •
          ((((rankOne (u i) (u i)).mul X).mul (rankOne (v₁ j) (v₁ j))).mul
            (rankOne (v₂ l) (v₂ l))) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.smul_sum, mul_sum_rankOne_self v₂]
  have h2 :
      ∑ i, ∑ l, (dividedDiff₁ f (hA.eigenvalues₀ i) (hB₂.eigenvalues₀ l) : 𝕜) •
          ((rankOne (u i) (u i)).mul X).mul (rankOne (v₂ l) (v₂ l)) =
        ∑ i, ∑ j, ∑ l, (dividedDiff₁ f (hA.eigenvalues₀ i) (hB₂.eigenvalues₀ l) : 𝕜) •
          ((((rankOne (u i) (u i)).mul X).mul (rankOne (v₁ j) (v₁ j))).mul
            (rankOne (v₂ l) (v₂ l))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [← Finset.smul_sum, ← _root_.BipartiteTensor.sum_mul, mul_sum_rankOne_self v₁]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hmid :
      ((((rankOne (u i) (u i)).mul X).mul (rankOne (v₁ j) (v₁ j))).mul (B₁ - B₂)).mul
        (rankOne (v₂ l) (v₂ l)) =
      ((hB₁.eigenvalues₀ j - hB₂.eigenvalues₀ l : ℝ) : 𝕜) •
        ((((rankOne (u i) (u i)).mul X).mul (rankOne (v₁ j) (v₁ j))).mul
          (rankOne (v₂ l) (v₂ l))) := by
    rw [_root_.BipartiteTensor.mul_assoc
          (((rankOne (u i) (u i)).mul X).mul (rankOne (v₁ j) (v₁ j))),
      _root_.BipartiteTensor.mul_assoc ((rankOne (u i) (u i)).mul X) (rankOne (v₁ j) (v₁ j))
        ((B₁ - B₂).mul (rankOne (v₂ l) (v₂ l))),
      ← _root_.BipartiteTensor.mul_assoc (rankOne (v₁ j) (v₁ j)) (B₁ - B₂) (rankOne (v₂ l) (v₂ l)),
      rankOne_self_mul_sub_mul_rankOne_self v₁ _ hv₁ v₂ _ hv₂ j l,
      _root_.BipartiteTensor.mul_smul,
      ← _root_.BipartiteTensor.mul_assoc ((rankOne (u i) (u i)).mul X)]
  rw [hmid, smul_smul, ← RCLike.ofReal_mul, ← dividedDiff₁_sub_dividedDiff₁_right hf,
    RCLike.ofReal_sub, sub_smul]

/-- Telescoping second-order perturbation identity for `doubleTensorIntegral (dividedDiff₁ f)`. -/
theorem doubleTensorIntegral_sub_doubleTensorIntegral {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {A₁ A₂ B₁ B₂ : BipartiteTensor 𝕜 I I}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
    (X : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral (dividedDiff₁ f) A₁ B₁ X -
      doubleTensorIntegral (dividedDiff₁ f) A₂ B₂ X =
      tripleTensorIntegral (dividedDiff₂ f) A₁ A₂ B₁ (A₁ - A₂) X +
        tripleTensorIntegral (dividedDiff₂ f) A₂ B₁ B₂ X (B₁ - B₂) := by
  rw [← doubleTensorIntegral_sub_doubleTensorIntegral_left hf hA₁ hA₂ hB₁ X,
    ← doubleTensorIntegral_sub_doubleTensorIntegral_right hf hA₂ hB₁ hB₂ X]
  abel

end Perturbation

/-! ### 5. Deterministic Directional Derivative Limits -/

section DirectionalDerivative

/-- Directional Fréchet derivative of `cfcTensor f` at Hermitian `A` along Hermitian `X`. -/
theorem tendsto_smul_cfcTensor_sub {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {A X : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) (hX : X.IsHermitian) :
    Filter.Tendsto
      (fun t : ℝ ↦ (t⁻¹ : 𝕜) • (cfcTensor f (A + (t : 𝕜) • X) - cfcTensor f A))
      (nhdsWithin 0 {0}ᶜ) (nhds (doubleTensorIntegral (dividedDiff₁ f) A A X)) := by
  have hev :
      (fun t : ℝ ↦ (t⁻¹ : 𝕜) • (cfcTensor f (A + (t : 𝕜) • X) - cfcTensor f A))
        =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun t : ℝ ↦ doubleTensorIntegral (dividedDiff₁ f) (A + (t : 𝕜) • X) A X := by
    refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
    have ht0 : t ≠ 0 := ht; dsimp only
    rw [cfcTensor_sub_cfcTensor f (hA.add (hX.smul_real t)) hA, add_sub_cancel_left,
      doubleTensorIntegral_smul_left, smul_smul, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr ht0),
      one_smul]
  refine Tendsto.congr' hev.symm ?_
  have hg_cont : Continuous (fun t : ℝ ↦ (A + (t : 𝕜) • X, A, X)) := by fun_prop
  have hcomp : Continuous
      (fun t : ℝ ↦ doubleTensorIntegral (dividedDiff₁ f) (A + (t : 𝕜) • X) A X) :=
    (continuousOn_doubleTensorIntegral_of_continuous (ψ := dividedDiff₁ f)
      (continuous_dividedDiff₁ hf)).comp_continuous hg_cont fun t ↦
      ⟨hA.add (hX.smul_real t), hA⟩
  simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcomp.tendsto 0)

/-- Quasi-commutator directional derivative limit when `D.mul A = A.mul D`. -/
theorem tendsto_smul_mul_cfcTensor_sub_quasi {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {A D X : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) (hX : X.IsHermitian)
    (hcomm : D.mul A = A.mul D) :
    Filter.Tendsto
      (fun t : ℝ ↦ (t⁻¹ : 𝕜) • (D.mul (cfcTensor f (A + (t : 𝕜) • X)) - (cfcTensor f A).mul D))
      (nhdsWithin 0 {0}ᶜ) (nhds (doubleTensorIntegral (dividedDiff₁ f) A A (D.mul X))) := by
  have hev :
      (fun t : ℝ ↦ (t⁻¹ : 𝕜) • (D.mul (cfcTensor f (A + (t : 𝕜) • X)) - (cfcTensor f A).mul D))
        =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun t : ℝ ↦ doubleTensorIntegral (dividedDiff₁ f) A (A + (t : 𝕜) • X) (D.mul X) := by
    refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
    have ht0 : t ≠ 0 := ht; dsimp only
    rw [mul_cfcTensor_sub_cfcTensor_mul f (hA.add (hX.smul_real t)) hA D,
      _root_.BipartiteTensor.mul_add, _root_.BipartiteTensor.mul_smul, hcomm,
      add_sub_cancel_left, doubleTensorIntegral_smul_left,
      smul_smul, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr ht0), one_smul]
  refine Tendsto.congr' hev.symm ?_
  have hg_cont : Continuous (fun t : ℝ ↦ (A, A + (t : 𝕜) • X, D.mul X)) := by fun_prop
  have hcomp : Continuous
      (fun t : ℝ ↦ doubleTensorIntegral (dividedDiff₁ f) A (A + (t : 𝕜) • X) (D.mul X)) :=
    (continuousOn_doubleTensorIntegral_of_continuous (ψ := dividedDiff₁ f)
      (continuous_dividedDiff₁ hf)).comp_continuous hg_cont fun t ↦
      ⟨hA, hA.add (hX.smul_real t)⟩
  simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcomp.tendsto 0)

end DirectionalDerivative
/-- Benchmark check: `doubleTensorIntegral` of `dividedDiff₁ (fun z ↦ z ^ 2)` yields the
anticommutator `A.mul X + X.mul B`. -/
theorem doubleTensorIntegral_dividedDiff₁_sq
    {A B : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (X : BipartiteTensor 𝕜 I I) :
    doubleTensorIntegral (dividedDiff₁ (fun z : ℝ ↦ z ^ 2)) A B X = A.mul X + X.mul B := by
  have heq : dividedDiff₁ (fun z : ℝ ↦ z ^ 2) = fun x y ↦ id x * 1 + 1 * id y := by
    ext x y; rw [dividedDiff₁_sq]; simp
  rw [heq, doubleTensorIntegral_add_fun, doubleTensorIntegral_mul_const id (fun _ ↦ 1) hA hB,
    doubleTensorIntegral_mul_const (fun _ ↦ 1) id hA hB, cfcTensor_id hA, cfcTensor_id hB,
    cfcTensor_const 1 hA, cfcTensor_const 1 hB]
  simp

/-- Benchmark check: quadratic divided-difference integral on `orderFourHermitianWitness`. -/
theorem orderFourHermitianWitness_doubleTensorIntegral_sq :
    doubleTensorIntegral (dividedDiff₁ (fun z : ℝ ↦ z ^ 2))
      orderFourHermitianWitness orderFourHermitianWitness orderFourHermitianWitness =
      (2 : ℂ) • orderFourHermitianWitness.mul orderFourHermitianWitness := by
  rw [doubleTensorIntegral_dividedDiff₁_sq orderFourHermitianWitness_isHermitian
    orderFourHermitianWitness_isHermitian, two_smul]
end PaperLib.BipartiteTensor
