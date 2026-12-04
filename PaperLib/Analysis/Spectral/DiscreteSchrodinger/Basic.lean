module

public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.WeylSpectrum
public import Mathlib.Dynamics.Ergodic.Ergodic

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Unbounded Discrete 1D Schrödinger Operators, Purely Continuous Spectra, and Ergodic Families

Foundations for the maximal unbounded discrete 1D Schrödinger operator on
$\ell^2(\mathbb{Z}; \mathbb{C})$ with arbitrary real potential $V : \mathbb{Z} \to \mathbb{R}$,
purely continuous spectrum predicates for both unbounded (`LinearPMap`) and bounded
(`ContinuousLinearMap`) operators, jointly ergodic transformations and ergodic self-adjoint
operator families, and concrete non-vacuity and sharpness witnesses.

## Main definitions

- `PaperLib.JacobiOperator.discreteSchrodingerDomain`,
  `PaperLib.JacobiOperator.discreteSchrodingerPMap`: maximal domain and maximal unbounded discrete
  1D Schrödinger operator on $\ell^2(\mathbb{Z}; \mathbb{C})$.
- `PaperLib.LinearPMap.IsPurelyContinuousSpectrum`,
  `PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum`: purely continuous spectrum predicates
  for unbounded and bounded operators on complex Hilbert spaces.
- `PaperLib.MeasureTheory.IsJointlyErgodic`, `PaperLib.MeasureTheory.IsErgodicOperatorFamily`:
  joint ergodicity of measure-preserving families and ergodic self-adjoint operator families.

## Main results

- `PaperLib.JacobiOperator.dense_discreteSchrodingerDomain`,
  `PaperLib.JacobiOperator.isFormalAdjoint_discreteSchrodingerPMap`,
  `PaperLib.JacobiOperator.adjoint_discreteSchrodingerPMap`,
  `PaperLib.JacobiOperator.isSelfAdjoint_discreteSchrodingerPMap`,
  `PaperLib.JacobiOperator.discreteSchrodingerDomain_eq_top`,
  `PaperLib.JacobiOperator.discreteSchrodingerPMap_eq_toPMap_top`,
  `PaperLib.JacobiOperator.isSelfAdjoint_discreteSchrodinger`.
- `PaperLib.LinearPMap.isPurelyContinuousSpectrum_iff_spectrum_subset_continuousSpectrum`,
  `PaperLib.ContinuousLinearMap.isPurelyContinuousSpectrum_iff_toPMap_top`,
  `PaperLib.ContinuousLinearMap.isPurelyContinuousSpectrum_iff_purePointSubspace_eq_bot`.
- `PaperLib.MeasureTheory.Ergodic.isJointlyErgodic_zpow`,
  `PaperLib.JacobiOperator.isErgodicOperatorFamily_discreteSchrodingerPMap`.
- Non-vacuity and sharpness witnesses:
  `PaperLib.JacobiOperator.isSelfAdjoint_discreteSchrodingerPMap_intCast`,
  `PaperLib.JacobiOperator.discreteSchrodingerDomain_intCast_ne_top`,
  `PaperLib.JacobiOperator.isPurelyContinuousSpectrum_discreteSchrodinger_zero`,
  `PaperLib.JacobiOperator.isPurelyContinuousSpectrum_discreteSchrodingerPMap_zero`,
  `PaperLib.JacobiOperator.not_isPurelyContinuousSpectrum_jacobiOperator_zero_single`,
  `PaperLib.MeasureTheory.exists_isErgodicOperatorFamily_bool`,
  `PaperLib.MeasureTheory.exists_not_isErgodicOperatorFamily_bool`.

## References

- David Damanik and Jake Fillman, *One-Dimensional Ergodic Schrödinger Operators*, Graduate
  Studies in Mathematics **221**, Amer. Math. Soc., Providence, RI (2022),
  ISBN `978-1-4704-6540-7`, DOI `10.1090/gsm/221`.
- Gerald Teschl, *Jacobi Operators and Completely Integrable Nonlinear Lattices*, Mathematical
  Surveys and Monographs **72**, Amer. Math. Soc., Providence, RI (1999),
  DOI `10.1090/surv/072`.
- Leonid Pastur, *Spectral properties of disordered systems in the one-body approximation*,
  Comm. Math. Phys. **75** (1980), DOI `10.1007/bf01222516`.
-/

public section

noncomputable section

open Filter JacobiOperator MeasureTheory Set
open scoped ENNReal InnerProductSpace LinearPMap Topology

/-! ### Unbounded Maximal Discrete 1D Schrödinger Operator -/

namespace PaperLib.JacobiOperator

private lemma formalDiff_zero_fun (a b : ℤ → ℝ) (n : ℤ) : formalDiff a b 0 n = 0 := by
  simp [formalDiff_apply]

private lemma formalDiff_add (a b : ℤ → ℝ) (u v : ℤ → ℂ) (n : ℤ) :
    formalDiff a b (u + v) n = formalDiff a b u n + formalDiff a b v n := by
  simp only [formalDiff_apply, Pi.add_apply]; ring

private lemma formalDiff_smul (a b : ℤ → ℝ) (c : ℂ) (u : ℤ → ℂ) (n : ℤ) :
    formalDiff a b (c • u) n = c * formalDiff a b u n := by
  simp only [formalDiff_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma memℓp_shift_int (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (d : ℤ) :
    Memℓp (fun n : ℤ ↦ ψ (n + d)) 2 := by
  have h := (lp.memℓp ψ).indicator_comp (s := Set.univ) (g := fun n : ℤ ↦ n + d)
    fun _ _ _ _ h ↦ add_right_cancel h
  rwa [Set.indicator_univ] at h

private lemma memℓp_iff_shift_int {f : ℤ → ℂ} (d : ℤ) :
    Memℓp (fun n : ℤ ↦ f (n + d)) 2 ↔ Memℓp f 2 := by
  constructor
  · intro hf
    have h := hf.indicator_comp (s := Set.univ) (g := fun n : ℤ ↦ n - d)
      fun _ _ _ _ h ↦ sub_left_inj.mp h
    rw [Set.indicator_univ] at h
    convert h using 1; ext n; simp
  · intro hf
    have h := hf.indicator_comp (s := Set.univ) (g := fun n : ℤ ↦ n + d)
      fun _ _ _ _ h ↦ add_right_cancel h
    rwa [Set.indicator_univ] at h

/-- Maximal domain of the unbounded discrete 1D Schrödinger operator on
$\ell^2(\mathbb{Z}; \mathbb{C})$ with real potential $V : \mathbb{Z} \to \mathbb{R}$, consisting
of sequences $\psi \in \ell^2(\mathbb{Z}; \mathbb{C})$ satisfying
$\tau_{1, V} \psi \in \ell^2(\mathbb{Z}; \mathbb{C})$. -/
def discreteSchrodingerDomain (V : ℤ → ℝ) : Submodule ℂ (lp (fun _ : ℤ ↦ ℂ) 2) where
  carrier := {ψ : lp (fun _ : ℤ ↦ ℂ) 2 | Memℓp (formalDiff (fun _ ↦ 1) V ψ) 2}
  zero_mem' := by
    have h : formalDiff (fun _ ↦ 1) V ((0 : lp (fun _ : ℤ ↦ ℂ) 2) : ℤ → ℂ) = 0 := by
      ext n; exact formalDiff_zero_fun _ V n
    rw [Set.mem_ofPred_eq, h]; exact (0 : lp (fun _ : ℤ ↦ ℂ) 2).2
  add_mem' {ϕ ψ} hϕ hψ := by
    have h : formalDiff (fun _ ↦ 1) V ((ϕ + ψ : lp (fun _ : ℤ ↦ ℂ) 2) : ℤ → ℂ) =
        formalDiff (fun _ ↦ 1) V ϕ + formalDiff (fun _ ↦ 1) V ψ := by
      ext n; exact formalDiff_add _ V ϕ ψ n
    rw [Set.mem_ofPred_eq, h]; exact hϕ.add hψ
  smul_mem' c {ψ} hψ := by
    have h : formalDiff (fun _ ↦ 1) V ((c • ψ : lp (fun _ : ℤ ↦ ℂ) 2) : ℤ → ℂ) =
        c • formalDiff (fun _ ↦ 1) V ψ := by
      ext n; exact formalDiff_smul _ V c ψ n
    rw [Set.mem_ofPred_eq, h]; exact hψ.const_smul c

/-- Definitional carrier characterization of `discreteSchrodingerDomain`. -/
theorem discreteSchrodingerDomain_def (V : ℤ → ℝ) :
    (discreteSchrodingerDomain V : Set (lp (fun _ : ℤ ↦ ℂ) 2)) =
      {ψ : lp (fun _ : ℤ ↦ ℂ) 2 | Memℓp (formalDiff (fun _ ↦ 1) V ψ) 2} := by rfl

/-- Membership characterization for `discreteSchrodingerDomain`. -/
@[simp, grind =]
theorem mem_discreteSchrodingerDomain_iff (V : ℤ → ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ψ ∈ discreteSchrodingerDomain V ↔ Memℓp (formalDiff (fun _ ↦ 1) V ψ) 2 := Iff.rfl

/-- The maximal unbounded discrete 1D Schrödinger operator $H_V$ on
$\ell^2(\mathbb{Z}; \mathbb{C})$ with arbitrary real potential $V : \mathbb{Z} \to \mathbb{R}$,
acting by $(H_V \psi)_n = \psi_{n+1} + V_n \psi_n + \psi_{n-1}$. -/
def discreteSchrodingerPMap (V : ℤ → ℝ) :
    lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  domain := discreteSchrodingerDomain V
  toFun :=
    { toFun := fun ψ ↦ ⟨formalDiff (fun _ ↦ 1) V (ψ : lp (fun _ : ℤ ↦ ℂ) 2), ψ.2⟩
      map_add' := fun ϕ ψ ↦ by
        ext n; exact formalDiff_add _ V (ϕ : lp (fun _ : ℤ ↦ ℂ) 2) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) n
      map_smul' := fun c ψ ↦ by
        ext n; exact formalDiff_smul _ V c (ψ : lp (fun _ : ℤ ↦ ℂ) 2) n }

/-- The domain of `discreteSchrodingerPMap V` is `discreteSchrodingerDomain V`. -/
@[simp]
theorem discreteSchrodingerPMap_domain (V : ℤ → ℝ) :
    (discreteSchrodingerPMap V).domain = discreteSchrodingerDomain V := by rfl

/-- Coordinate evaluation of `discreteSchrodingerPMap V`. -/
@[simp, grind =]
theorem discreteSchrodingerPMap_apply (V : ℤ → ℝ) (ψ : (discreteSchrodingerPMap V).domain)
    (n : ℤ) :
    discreteSchrodingerPMap V ψ n =
      (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n + 1) + (V n : ℂ) * (ψ : lp (fun _ : ℤ ↦ ℂ) 2) n +
        (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n - 1) := by
  change formalDiff (fun _ ↦ 1) V (ψ : lp (fun _ : ℤ ↦ ℂ) 2) n = _
  simp [formalDiff_apply]

private lemma formalDiff_lpSingle_eq (V : ℤ → ℝ) (n : ℤ) (c : ℂ) :
    formalDiff (fun _ ↦ 1) V (lp.single (E := fun _ : ℤ ↦ ℂ) 2 n c) =
      ((lp.single (E := fun _ : ℤ ↦ ℂ) 2 (n - 1) c +
          lp.single (E := fun _ : ℤ ↦ ℂ) 2 n ((V n : ℂ) * c) +
          lp.single (E := fun _ : ℤ ↦ ℂ) 2 (n + 1) c : lp (fun _ : ℤ ↦ ℂ) 2) : ℤ → ℂ) := by
  ext m
  simp only [formalDiff_apply, Complex.ofReal_one, one_mul, lp.coeFn_add, Pi.add_apply,
    lp.single_apply, Pi.single_apply]
  by_cases h1 : m + 1 = n
  · obtain rfl : m = n - 1 := by omega
    simp [show n - 1 ≠ n by omega, show n - 1 - 1 ≠ n by omega, show n - 1 ≠ n + 1 by omega]
  · by_cases h2 : m = n
    · subst h2; simp [h1, show m - 1 ≠ m by omega, show m ≠ m - 1 by omega, show m ≠ m + 1 by omega]
    · by_cases h3 : m - 1 = n
      · obtain rfl : m = n + 1 := by omega
        simp [h1, h2, show n + 1 ≠ n - 1 by omega]
      · simp [h1, h2, h3, show m ≠ n - 1 by omega, show m ≠ n + 1 by omega]

/-- Every canonical basis vector `lp.single 2 n c` lies in `discreteSchrodingerDomain V`. -/
theorem lpSingle_mem_discreteSchrodingerDomain (V : ℤ → ℝ) (n : ℤ) (c : ℂ) :
    lp.single (E := fun _ : ℤ ↦ ℂ) 2 n c ∈ discreteSchrodingerDomain V := by
  rw [mem_discreteSchrodingerDomain_iff, formalDiff_lpSingle_eq]
  exact lp.memℓp _

/-- The maximal discrete Schrödinger domain is dense in $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
theorem dense_discreteSchrodingerDomain (V : ℤ → ℝ) :
    Dense (discreteSchrodingerDomain V : Set (lp (fun _ : ℤ ↦ ℂ) 2)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy; ext n
  have h0 : ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 n (1 : ℂ), y⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ y).mp hy _ (lpSingle_mem_discreteSchrodingerDomain V n 1)
  simpa [lp.inner_single_left] using h0

private lemma tendsto_lp_two_int_of_injective (u : lp (fun _ : ℤ ↦ ℂ) 2) {g : ℕ → ℤ}
    (hg : Function.Injective g) : Tendsto (fun N : ℕ ↦ u (g N)) atTop (𝓝 0) := by
  have hsum : Summable (fun n : ℤ ↦ ‖u n‖ ^ 2) := by
    simpa using (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (hsum.comp_injective hg).tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (hsqrt.congr fun N ↦ Real.sqrt_sq (norm_nonneg _))

private lemma sum_Icc_neg_sub_telescoping (B : ℤ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (B (n - 1) - B n) = B (-(N : ℤ) - 1) - B (N : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit1 : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : (-((N + 1 : ℕ) : ℤ)) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit1, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
    rw [show (-((N + 1 : ℕ) : ℤ)) = -(N : ℤ) - 1 by push_cast; ring,
      show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by push_cast; ring]
    ring

private lemma tendsto_Icc_nat_atTop :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
  rw [tendsto_atTop]; intro s; rw [eventually_atTop]
  refine ⟨s.sup Int.natAbs, fun N hN x hx ↦ ?_⟩
  rw [Finset.mem_Icc]
  have hx_le : x.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hx).trans hN
  rcases Int.natAbs_eq x with h | h <;> omega

/-- For every potential $V : \mathbb{Z} \to \mathbb{R}$, `discreteSchrodingerPMap V` is formally
self-adjoint (symmetric) on its maximal domain. -/
theorem isFormalAdjoint_discreteSchrodingerPMap (V : ℤ → ℝ) :
    (discreteSchrodingerPMap V).IsFormalAdjoint (discreteSchrodingerPMap V) := by
  intro ϕ ψ
  let ϕ0 : lp (fun _ : ℤ ↦ ℂ) 2 := ϕ.1
  let ψ0 : lp (fun _ : ℤ ↦ ℂ) 2 := ψ.1
  have hsum1 : HasSum (fun n : ℤ ↦ ⟪discreteSchrodingerPMap V ϕ n, ψ0 n⟫_ℂ)
      ⟪discreteSchrodingerPMap V ϕ, ψ0⟫_ℂ :=
    lp.hasSum_inner (discreteSchrodingerPMap V ϕ) ψ0
  have hsum2 : HasSum (fun n : ℤ ↦ ⟪ϕ0 n, discreteSchrodingerPMap V ψ n⟫_ℂ)
      ⟪ϕ0, discreteSchrodingerPMap V ψ⟫_ℂ :=
    lp.hasSum_inner ϕ0 (discreteSchrodingerPMap V ψ)
  have hsumD : HasSum (fun n : ℤ ↦
        ⟪discreteSchrodingerPMap V ϕ n, ψ0 n⟫_ℂ - ⟪ϕ0 n, discreteSchrodingerPMap V ψ n⟫_ℂ)
      (⟪discreteSchrodingerPMap V ϕ, ψ0⟫_ℂ - ⟪ϕ0, discreteSchrodingerPMap V ψ⟫_ℂ) :=
    hsum1.sub hsum2
  have hlimD : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (⟪discreteSchrodingerPMap V ϕ n, ψ0 n⟫_ℂ - ⟪ϕ0 n, discreteSchrodingerPMap V ψ n⟫_ℂ)) atTop
      (𝓝 (⟪discreteSchrodingerPMap V ϕ, ψ0⟫_ℂ - ⟪ϕ0, discreteSchrodingerPMap V ψ⟫_ℂ)) :=
    hsumD.comp tendsto_Icc_nat_atTop
  let B : ℤ → ℂ := fun k ↦
    starRingEnd ℂ (ϕ0 k) * ψ0 (k + 1) - starRingEnd ℂ (ϕ0 (k + 1)) * ψ0 k
  have hD_eq : ∀ n : ℤ,
      ⟪discreteSchrodingerPMap V ϕ n, ψ0 n⟫_ℂ - ⟪ϕ0 n, discreteSchrodingerPMap V ψ n⟫_ℂ =
        B (n - 1) - B n := fun n ↦ by
    dsimp only [B]
    rw [discreteSchrodingerPMap_apply, discreteSchrodingerPMap_apply]
    simp only [RCLike.inner_apply, map_add, map_mul, Complex.conj_ofReal,
      show n - 1 + 1 = n by omega]
    ring
  have hsum_eq : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (⟪discreteSchrodingerPMap V ϕ n, ψ0 n⟫_ℂ - ⟪ϕ0 n, discreteSchrodingerPMap V ψ n⟫_ℂ)) =
      fun N : ℕ ↦ B (-(N : ℤ) - 1) - B (N : ℤ) := by
    ext N; simp_rw [hD_eq]; exact sum_Icc_neg_sub_telescoping B N
  have hϕp : Tendsto (fun N : ℕ ↦ ϕ0 (N : ℤ)) atTop (𝓝 0) :=
    tendsto_lp_two_int_of_injective ϕ0 fun _ _ h ↦ by omega
  have hψp : Tendsto (fun N : ℕ ↦ ψ0 (N : ℤ)) atTop (𝓝 0) :=
    tendsto_lp_two_int_of_injective ψ0 fun _ _ h ↦ by omega
  have hϕp1 : Tendsto (fun N : ℕ ↦ ϕ0 ((N : ℤ) + 1)) atTop (𝓝 0) :=
    tendsto_lp_two_int_of_injective ϕ0 fun _ _ h ↦ by omega
  have hψp1 : Tendsto (fun N : ℕ ↦ ψ0 ((N : ℤ) + 1)) atTop (𝓝 0) :=
    tendsto_lp_two_int_of_injective ψ0 fun _ _ h ↦ by omega
  have hϕn : Tendsto (fun N : ℕ ↦ ϕ0 (-(N : ℤ))) atTop (𝓝 0) :=
    tendsto_lp_two_int_of_injective ϕ0 fun _ _ h ↦ by omega
  have hψn : Tendsto (fun N : ℕ ↦ ψ0 (-(N : ℤ))) atTop (𝓝 0) :=
    tendsto_lp_two_int_of_injective ψ0 fun _ _ h ↦ by omega
  have hϕn1 : Tendsto (fun N : ℕ ↦ ϕ0 (-(N : ℤ) - 1)) atTop (𝓝 0) :=
    tendsto_lp_two_int_of_injective ϕ0 fun _ _ h ↦ by omega
  have hψn1 : Tendsto (fun N : ℕ ↦ ψ0 (-(N : ℤ) - 1)) atTop (𝓝 0) :=
    tendsto_lp_two_int_of_injective ψ0 fun _ _ h ↦ by omega
  have hlimB_pos : Tendsto (fun N : ℕ ↦ B (N : ℤ)) atTop (𝓝 0) := by
    have h1 := (continuous_star.continuousAt.tendsto.comp hϕp).mul hψp1
    have h2 := (continuous_star.continuousAt.tendsto.comp hϕp1).mul hψp
    simpa [B] using h1.sub h2
  have hlimB_neg : Tendsto (fun N : ℕ ↦ B (-(N : ℤ) - 1)) atTop (𝓝 0) := by
    have h1 := (continuous_star.continuousAt.tendsto.comp hϕn1).mul hψn
    have h2 := (continuous_star.continuousAt.tendsto.comp hϕn).mul hψn1
    simpa [B, show ∀ N : ℕ, -(N : ℤ) - 1 + 1 = -(N : ℤ) from fun N ↦ by omega] using h1.sub h2
  have hlim0 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (⟪discreteSchrodingerPMap V ϕ n, ψ0 n⟫_ℂ - ⟪ϕ0 n, discreteSchrodingerPMap V ψ n⟫_ℂ)) atTop
      (𝓝 0) := by
    rw [hsum_eq]; simpa using hlimB_neg.sub hlimB_pos
  exact sub_eq_zero.mp (tendsto_nhds_unique hlimD hlim0)

private lemma inner_discreteSchrodingerPMap_single (V : ℤ → ℝ) (n : ℤ)
    (hn : lp.single (E := fun _ : ℤ ↦ ℂ) 2 n 1 ∈ (discreteSchrodingerPMap V).domain)
    (g : lp (fun _ : ℤ ↦ ℂ) 2) :
    ⟪discreteSchrodingerPMap V ⟨lp.single 2 n 1, hn⟩, g⟫_ℂ =
      formalDiff (fun _ ↦ 1) V g n := by
  have hval : discreteSchrodingerPMap V ⟨lp.single 2 n 1, hn⟩ =
      lp.single (E := fun _ : ℤ ↦ ℂ) 2 (n - 1) 1 +
        lp.single (E := fun _ : ℤ ↦ ℂ) 2 n (V n : ℂ) +
        lp.single (E := fun _ : ℤ ↦ ℂ) 2 (n + 1) 1 := by
    ext m
    change formalDiff (fun _ ↦ 1) V (lp.single (E := fun _ : ℤ ↦ ℂ) 2 n 1) m = _
    rw [formalDiff_lpSingle_eq]; simp
  rw [hval, inner_add_left, inner_add_left, lp.inner_single_left, lp.inner_single_left,
    lp.inner_single_left, formalDiff_apply]
  simp only [RCLike.inner_apply, map_one, one_mul, Complex.conj_ofReal, Complex.ofReal_one]
  ring

/-- The Hilbert-space adjoint of `discreteSchrodingerPMap V` equals `discreteSchrodingerPMap V`
for every real potential $V : \mathbb{Z} \to \mathbb{R}$. -/
theorem adjoint_discreteSchrodingerPMap (V : ℤ → ℝ) :
    (discreteSchrodingerPMap V)† = discreteSchrodingerPMap V := by
  have hdense : Dense ((discreteSchrodingerPMap V).domain : Set (lp (fun _ : ℤ ↦ ℂ) 2)) :=
    dense_discreteSchrodingerDomain V
  refine le_antisymm ?_ ((isFormalAdjoint_discreteSchrodingerPMap V).le_adjoint hdense)
  have hcoord : ∀ (g : (discreteSchrodingerPMap V)†.domain) (n : ℤ),
      ((discreteSchrodingerPMap V)† g) n = formalDiff (fun _ ↦ 1) V (g : lp _ 2) n := by
    intro g n
    have hn : lp.single (E := fun _ : ℤ ↦ ℂ) 2 n 1 ∈ (discreteSchrodingerPMap V).domain :=
      lpSingle_mem_discreteSchrodingerDomain V n 1
    have hadj := LinearPMap.adjoint_isFormalAdjoint hdense g ⟨lp.single 2 n 1, hn⟩
    have h1 : ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 n 1, (discreteSchrodingerPMap V)† g⟫_ℂ =
        ⟪discreteSchrodingerPMap V ⟨lp.single 2 n 1, hn⟩, (g : lp _ 2)⟫_ℂ := by
      rw [← inner_conj_symm, hadj, inner_conj_symm]
    rw [inner_discreteSchrodingerPMap_single] at h1
    simpa [lp.inner_single_left] using h1
  refine ⟨fun g hg ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [discreteSchrodingerPMap_domain, mem_discreteSchrodingerDomain_iff]
    have hfun : formalDiff (fun _ ↦ 1) V (g : lp (fun _ : ℤ ↦ ℂ) 2) =
        (((discreteSchrodingerPMap V)† ⟨g, hg⟩ : lp (fun _ : ℤ ↦ ℂ) 2) : ℤ → ℂ) := by
      ext n; exact (hcoord ⟨g, hg⟩ n).symm
    rw [hfun]; exact ((discreteSchrodingerPMap V)† ⟨g, hg⟩).2
  · ext n
    rw [hcoord x n, discreteSchrodingerPMap_apply, formalDiff_apply]
    simp only [Complex.ofReal_one, one_mul, hxy]

/-- Every maximal unbounded discrete 1D Schrödinger operator `discreteSchrodingerPMap V`
($V : \mathbb{Z} \to \mathbb{R}$) is self-adjoint on $\ell^2(\mathbb{Z}; \mathbb{C})$, with no
boundedness assumption on $V$. -/
theorem isSelfAdjoint_discreteSchrodingerPMap (V : ℤ → ℝ) :
    IsSelfAdjoint (discreteSchrodingerPMap V) :=
  LinearPMap.isSelfAdjoint_def.mpr (adjoint_discreteSchrodingerPMap V)

/-- For a bounded potential $V : \mathbb{Z} \to \mathbb{R}$, the maximal domain
`discreteSchrodingerDomain V` is the full space $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
theorem discreteSchrodingerDomain_eq_top {V : ℤ → ℝ} (hV : ∃ M : ℝ, ∀ n : ℤ, |V n| ≤ M) :
    discreteSchrodingerDomain V = ⊤ := by
  obtain ⟨M, hM⟩ := hV
  let V_lp : lp (fun _ : ℤ ↦ ℝ) ⊤ :=
    ⟨V, memℓp_infty ⟨M, by rintro _ ⟨n, rfl⟩; simpa [Real.norm_eq_abs] using hM n⟩⟩
  rw [Submodule.eq_top_iff']; intro ψ; rw [mem_discreteSchrodingerDomain_iff]
  have hfun : formalDiff (fun _ ↦ 1) V (ψ : ℤ → ℂ) = (discreteSchrodinger V_lp ψ : ℤ → ℂ) := by
    ext n; simp [discreteSchrodinger_apply, formalDiff_apply, V_lp]
  rw [hfun]; exact (discreteSchrodinger V_lp ψ).2

/-- For $V \in \ell^\infty(\mathbb{Z}; \mathbb{R})$, the maximal domain
`discreteSchrodingerDomain V` is `⊤`. -/
theorem discreteSchrodingerDomain_lp_eq_top (V : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    discreteSchrodingerDomain V = ⊤ :=
  discreteSchrodingerDomain_eq_top ⟨‖V‖, fun n ↦ by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero V n⟩

/-- For a bounded potential $V \in \ell^\infty(\mathbb{Z}; \mathbb{R})$, the unbounded operator
`discreteSchrodingerPMap V` coincides with `(discreteSchrodinger V).toPMap ⊤`. -/
theorem discreteSchrodingerPMap_eq_toPMap_top (V : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    discreteSchrodingerPMap V =
      (discreteSchrodinger V : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] _).toPMap ⊤ := by
  refine LinearPMap.ext ?_ fun x hx hx' ↦ ?_
  · rw [discreteSchrodingerPMap_domain, LinearMap.toPMap_domain,
      discreteSchrodingerDomain_lp_eq_top]
  · ext n; rw [discreteSchrodingerPMap_apply]; change _ = discreteSchrodinger V x n
    rw [discreteSchrodinger_apply]

/-- Every bounded discrete Schrödinger operator `discreteSchrodinger V`
($V \in \ell^\infty(\mathbb{Z}; \mathbb{R})$) is self-adjoint. -/
theorem isSelfAdjoint_discreteSchrodinger (V : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    IsSelfAdjoint (discreteSchrodinger V) := by
  rw [discreteSchrodinger_def]; exact isSelfAdjoint_jacobiOperator 1 V

end PaperLib.JacobiOperator

/-! ### Purely Continuous Spectrum Predicates -/

namespace PaperLib.LinearPMap

section PurelyContinuousSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A partial linear map `T : H →ₗ.[ℂ] H` on a complex Hilbert space has *purely continuous
spectrum* if it is self-adjoint and has empty point spectrum. -/
def IsPurelyContinuousSpectrum (T : H →ₗ.[ℂ] H) : Prop :=
  IsSelfAdjoint T ∧ T.pointSpectrum = ∅

/-- Definitional equality for `PaperLib.LinearPMap.IsPurelyContinuousSpectrum`. -/
theorem isPurelyContinuousSpectrum_def (T : H →ₗ.[ℂ] H) :
    IsPurelyContinuousSpectrum T = (IsSelfAdjoint T ∧ T.pointSpectrum = ∅) := by rfl

/-- Characterization of `PaperLib.LinearPMap.IsPurelyContinuousSpectrum`. -/
@[simp, grind =]
theorem isPurelyContinuousSpectrum_iff (T : H →ₗ.[ℂ] H) :
    IsPurelyContinuousSpectrum T ↔ IsSelfAdjoint T ∧ T.pointSpectrum = ∅ := Iff.rfl

/-- A partial linear map `T` has purely continuous spectrum if and only if it is self-adjoint and
its entire spectrum is contained in its continuous spectrum. -/
theorem isPurelyContinuousSpectrum_iff_spectrum_subset_continuousSpectrum (T : H →ₗ.[ℂ] H) :
    IsPurelyContinuousSpectrum T ↔ IsSelfAdjoint T ∧ T.spectrum ⊆ T.continuousSpectrum := by
  rw [isPurelyContinuousSpectrum_iff]
  constructor
  · rintro ⟨hT, hpt⟩
    refine ⟨hT, fun z hz ↦ hT.mem_continuousSpectrum_iff.mpr ⟨hz, ?_⟩⟩
    rw [hpt]; exact Set.notMem_empty z
  · rintro ⟨hT, hsub⟩
    refine ⟨hT, Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_⟩
    exact (hT.mem_continuousSpectrum_iff.mp (hsub (T.pointSpectrum_subset_spectrum hz))).2 hz

end PurelyContinuousSpectrum

end PaperLib.LinearPMap

namespace PaperLib.ContinuousLinearMap

section PurelyContinuousSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded operator `T : H →L[ℂ] H` on a complex Hilbert space has *purely continuous
spectrum* if it is self-adjoint and every eigenspace `ker (T - z • id)` is trivial. -/
def IsPurelyContinuousSpectrum (T : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint T ∧ ∀ z : ℂ, (T - z • ContinuousLinearMap.id ℂ H).ker = ⊥

/-- Definitional equality for `PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum`. -/
theorem isPurelyContinuousSpectrum_def (T : H →L[ℂ] H) :
    IsPurelyContinuousSpectrum T =
      (IsSelfAdjoint T ∧ ∀ z : ℂ, (T - z • ContinuousLinearMap.id ℂ H).ker = ⊥) := by rfl

/-- Characterization of `PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum`. -/
@[grind =]
theorem isPurelyContinuousSpectrum_iff (T : H →L[ℂ] H) :
    IsPurelyContinuousSpectrum T ↔
      IsSelfAdjoint T ∧ ∀ z : ℂ, (T - z • ContinuousLinearMap.id ℂ H).ker = ⊥ := Iff.rfl

private theorem isSelfAdjoint_iff_isSelfAdjoint_toPMap_top (T : H →L[ℂ] H) :
    IsSelfAdjoint T ↔ IsSelfAdjoint ((T : H →ₗ[ℂ] H).toPMap ⊤) := by
  refine ⟨fun hT ↦ _root_.LinearPMap.isSelfAdjoint_toPMap_top hT, fun hT ↦ ?_⟩
  have hdense : Dense ((⊤ : Submodule ℂ H) : Set H) := by rw [Submodule.top_coe]; exact dense_univ
  have hadj : ((T : H →ₗ[ℂ] H).toPMap ⊤)† = (T : H →ₗ[ℂ] H).toPMap ⊤ :=
    _root_.LinearPMap.isSelfAdjoint_def.mp hT
  rw [_root_.ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense T hdense] at hadj
  rw [_root_.ContinuousLinearMap.isSelfAdjoint_iff']; ext x
  exact _root_.LinearPMap.congr_fun hadj Submodule.mem_top Submodule.mem_top

omit [CompleteSpace H] in
private theorem ker_sub_smul_eq_bot_iff_notMem_pointSpectrum_toPMap_top (T : H →L[ℂ] H)
    (z : ℂ) :
    (T - z • ContinuousLinearMap.id ℂ H).ker = ⊥ ↔
      z ∉ ((T : H →ₗ[ℂ] H).toPMap ⊤).pointSpectrum := by
  rw [_root_.LinearPMap.mem_pointSpectrum_iff, Submodule.eq_bot_iff]
  constructor
  · rintro hker ⟨⟨x, _⟩, hx0, hTx⟩
    apply hx0; refine hker x ?_; rw [LinearMap.mem_ker]
    change T x - z • x = 0; change T x = z • x at hTx; exact sub_eq_zero.mpr hTx
  · intro hnot x hx
    rw [LinearMap.mem_ker] at hx; change T x - z • x = 0 at hx
    by_contra hx0
    exact hnot ⟨⟨x, Submodule.mem_top⟩, hx0, by change T x = z • x; exact sub_eq_zero.mp hx⟩

/-- A bounded operator `T : H →L[ℂ] H` has purely continuous spectrum if and only if its
associated full-domain partial linear map `T.toPMap ⊤` has purely continuous spectrum. -/
theorem isPurelyContinuousSpectrum_iff_toPMap_top (T : H →L[ℂ] H) :
    IsPurelyContinuousSpectrum T ↔
      PaperLib.LinearPMap.IsPurelyContinuousSpectrum ((T : H →ₗ[ℂ] H).toPMap ⊤) := by
  rw [isPurelyContinuousSpectrum_iff, PaperLib.LinearPMap.isPurelyContinuousSpectrum_iff,
    isSelfAdjoint_iff_isSelfAdjoint_toPMap_top T, Set.eq_empty_iff_forall_notMem]
  exact and_congr_right fun _ ↦ forall_congr' fun z ↦
    ker_sub_smul_eq_bot_iff_notMem_pointSpectrum_toPMap_top T z

/-- A bounded self-adjoint operator `T` has purely continuous spectrum if and only if the
pure-point subspace of its real spectral PVM `T.realSpectralPVM hT` is trivial. -/
theorem isPurelyContinuousSpectrum_iff_purePointSubspace_eq_bot (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) :
    IsPurelyContinuousSpectrum T ↔ (T.realSpectralPVM hT).purePointSubspace = ⊥ := by
  rw [_root_.ContinuousLinearMap.purePointSubspace_realSpectralPVM T hT,
    isPurelyContinuousSpectrum_iff, and_iff_right hT]
  have hcl_bot :
      (⨆ μ : ℝ, (T - (μ : ℂ) • ContinuousLinearMap.id ℂ H).ker).topologicalClosure = ⊥ ↔
        ⨆ μ : ℝ, (T - (μ : ℂ) • ContinuousLinearMap.id ℂ H).ker = ⊥ := by
    refine ⟨fun h ↦ eq_bot_iff.mpr (h ▸ Submodule.le_topologicalClosure _), fun h ↦ ?_⟩
    rw [h]; exact (isClosed_singleton (x := (0 : H))).submodule_topologicalClosure_eq
  rw [hcl_bot, iSup_eq_bot]
  refine ⟨fun h μ ↦ h (μ : ℂ), fun h z ↦ ?_⟩
  by_cases hz : z.im = 0
  · rw [← (Complex.ext rfl hz.symm : ((z.re : ℝ) : ℂ) = z)]; exact h z.re
  · rw [Submodule.eq_bot_iff]
    intro x hx; rw [LinearMap.mem_ker] at hx; change T x - z • x = 0 at hx
    have hsym := (_root_.LinearPMap.isSelfAdjoint_toPMap_top hT).isFormalAdjoint
    exact hsym.eq_zero_of_apply_eq_smul (𝕜 := ℂ) hz (x := ⟨x, Submodule.mem_top⟩)
      (by change T x = z • x; exact sub_eq_zero.mp hx)

end PurelyContinuousSpectrum

end PaperLib.ContinuousLinearMap

/-! ### Joint Ergodicity and Ergodic Operator Families -/

namespace PaperLib.MeasureTheory

section JointErgodicity

/-- A family `T : ι → Ω → Ω` of self-maps on a measure space `(Ω, μ)` is *jointly ergodic* if
every `T i` preserves `μ` and every measurable set invariant under all `T i` has measure `0` or
conull complement. -/
def IsJointlyErgodic {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (T : ι → Ω → Ω) (μ : Measure Ω) : Prop :=
  (∀ i, MeasurePreserving (T i) μ μ) ∧
    ∀ s : Set Ω, MeasurableSet s → (∀ i, T i ⁻¹' s = s) → μ s = 0 ∨ μ sᶜ = 0

/-- Definitional equality for `PaperLib.MeasureTheory.IsJointlyErgodic`. -/
theorem isJointlyErgodic_def {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (T : ι → Ω → Ω) (μ : Measure Ω) :
    IsJointlyErgodic T μ =
      ((∀ i, MeasurePreserving (T i) μ μ) ∧
        ∀ s : Set Ω, MeasurableSet s → (∀ i, T i ⁻¹' s = s) → μ s = 0 ∨ μ sᶜ = 0) := by rfl

/-- Characterization of `PaperLib.MeasureTheory.IsJointlyErgodic`. -/
@[grind =]
theorem isJointlyErgodic_iff {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (T : ι → Ω → Ω) (μ : Measure Ω) :
    IsJointlyErgodic T μ ↔
      (∀ i, MeasurePreserving (T i) μ μ) ∧
        ∀ s : Set Ω, MeasurableSet s → (∀ i, T i ⁻¹' s = s) → μ s = 0 ∨ μ sᶜ = 0 := Iff.rfl

private lemma int_step_induction {P : ℤ → Prop} (h0 : P 0)
    (hsucc : ∀ n : ℤ, P n → P (n + 1)) (hpred : ∀ n : ℤ, P n → P (n - 1)) (n : ℤ) : P n := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · induction k with
    | zero => exact h0
    | succ k ih => simpa [Nat.cast_add, Nat.cast_one] using hsucc k ih
  · induction k with
    | zero => simpa using h0
    | succ k ih =>
      simpa [Nat.cast_add, Nat.cast_one, sub_eq_add_neg, add_comm, add_left_comm] using
        hpred (-(k : ℤ)) ih

/-- The $\mathbb{Z}$-action generated by an invertible bimeasurable ergodic map `T : Ω ≃ᵐ Ω` is
jointly ergodic. -/
theorem Ergodic.isJointlyErgodic_zpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω ≃ᵐ Ω} (hT : Ergodic T μ) :
    IsJointlyErgodic (fun (n : ℤ) (ω : Ω) ↦ (T.toEquiv ^ n) ω) μ := by
  refine ⟨fun n ↦ ?_, fun s hs hinv ↦ ?_⟩
  · refine int_step_induction (P := fun m ↦ MeasurePreserving (fun ω ↦ (T.toEquiv ^ m) ω) μ μ)
      (MeasurePreserving.id μ) (fun m hm ↦ ?_) (fun m hm ↦ ?_) n
    · have heq : (fun ω : Ω ↦ (T.toEquiv ^ (m + 1)) ω) = fun ω ↦ T ((T.toEquiv ^ m) ω) := by
        ext ω; rw [add_comm m 1, zpow_one_add]; rfl
      rw [heq]; exact hT.toMeasurePreserving.comp hm
    · have heq : (fun ω : Ω ↦ (T.toEquiv ^ (m - 1)) ω) = fun ω ↦ T.symm ((T.toEquiv ^ m) ω) := by
        ext ω; rw [sub_eq_add_neg, add_comm m (-1), zpow_add, zpow_neg_one]; rfl
      rw [heq]; exact hT.toMeasurePreserving.symm.comp hm
  · have hs1 : T ⁻¹' s = s := by simpa using hinv 1
    exact hT.measure_self_or_compl_eq_zero hs.nullMeasurableSet (by rw [hs1])

end JointErgodicity

section ErgodicOperatorFamily

/-- A family `A : Ω → (H →ₗ.[ℂ] H)` on `(Ω, μ)` is an *ergodic operator family* if `μ` is a
probability measure, each `A ω` is self-adjoint, and there exist a jointly ergodic
$\mathbb{Z}$-action `T : ℤ → Ω → Ω` and unitary family `U : ℤ → H ≃ₗᵢ[ℂ] H` satisfying
`A (T i ω) = (A ω).unitaryConj (U i).symm` for all `i : ℤ` and `ω : Ω`. -/
def IsErgodicOperatorFamily {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure Ω) (A : Ω → (H →ₗ.[ℂ] H)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ ω, IsSelfAdjoint (A ω)) ∧
    ∃ (T : ℤ → Ω → Ω) (U : ℤ → H ≃ₗᵢ[ℂ] H),
      IsJointlyErgodic T μ ∧ ∀ i ω, A (T i ω) = (A ω).unitaryConj (U i).symm

/-- Definitional equality for `PaperLib.MeasureTheory.IsErgodicOperatorFamily`. -/
theorem isErgodicOperatorFamily_def {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure Ω) (A : Ω → (H →ₗ.[ℂ] H)) :
    IsErgodicOperatorFamily μ A =
      (IsProbabilityMeasure μ ∧ (∀ ω, IsSelfAdjoint (A ω)) ∧
        ∃ (T : ℤ → Ω → Ω) (U : ℤ → H ≃ₗᵢ[ℂ] H),
          IsJointlyErgodic T μ ∧ ∀ i ω, A (T i ω) = (A ω).unitaryConj (U i).symm) := by rfl

/-- Characterization of `PaperLib.MeasureTheory.IsErgodicOperatorFamily`. -/
@[grind =]
theorem isErgodicOperatorFamily_iff {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure Ω) (A : Ω → (H →ₗ.[ℂ] H)) :
    IsErgodicOperatorFamily μ A ↔
      IsProbabilityMeasure μ ∧ (∀ ω, IsSelfAdjoint (A ω)) ∧
        ∃ (T : ℤ → Ω → Ω) (U : ℤ → H ≃ₗᵢ[ℂ] H),
          IsJointlyErgodic T μ ∧ ∀ i ω, A (T i ω) = (A ω).unitaryConj (U i).symm := Iff.rfl

end ErgodicOperatorFamily

end PaperLib.MeasureTheory

namespace PaperLib.JacobiOperator

private def shiftEquiv (k : ℤ) : lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun ψ ↦ ⟨fun n ↦ ψ (n + k), memℓp_shift_int ψ k⟩
      invFun := fun ψ ↦ ⟨fun n ↦ ψ (n - k), by
        change Memℓp (fun n : ℤ ↦ ψ (n - k)) 2
        simpa only [sub_eq_add_neg] using memℓp_shift_int ψ (-k)⟩
      left_inv := fun ψ ↦ by ext n; simp
      right_inv := fun ψ ↦ by ext n; simp
      map_add' := fun ϕ ψ ↦ by ext n; rfl
      map_smul' := fun c ψ ↦ by ext n; rfl }
    (fun ψ ↦ lp.norm_le_of_forall_eq_indicator_comp
      (s := Set.univ) (g := fun n : ℤ ↦ n + k) (fun _ _ _ _ h ↦ add_right_cancel h)
      fun n ↦ by simp)
    (fun ψ ↦ lp.norm_le_of_forall_eq_indicator_comp
      (s := Set.univ) (g := fun n : ℤ ↦ n - k) (fun _ _ _ _ h ↦ sub_left_inj.mp h)
      fun n ↦ by simp)

@[simp]
private lemma shiftEquiv_apply (k : ℤ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    shiftEquiv k ψ n = ψ (n + k) := rfl

@[simp]
private lemma shiftEquiv_symm_apply (k : ℤ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    (shiftEquiv k).symm ψ n = ψ (n - k) := rfl

/-- Given a probability space `(Ω, μ)`, an invertible bimeasurable ergodic transformation
`T : Ω ≃ᵐ Ω`, and a real observable `f : Ω → ℝ`, the dynamically defined unbounded discrete
Schrödinger family `ω ↦ discreteSchrodingerPMap (fun n ↦ f ((T.toEquiv ^ n) ω))` is an ergodic
operator family on $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
theorem isErgodicOperatorFamily_discreteSchrodingerPMap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω) (hT : Ergodic T μ) (f : Ω → ℝ) :
    PaperLib.MeasureTheory.IsErgodicOperatorFamily μ
      (fun ω ↦ discreteSchrodingerPMap (fun n : ℤ ↦ f ((T.toEquiv ^ n) ω))) := by
  refine ⟨inferInstance, fun ω ↦ isSelfAdjoint_discreteSchrodingerPMap _,
    fun (i : ℤ) (ω : Ω) ↦ (T.toEquiv ^ i) ω, fun i ↦ (shiftEquiv i).symm,
    PaperLib.MeasureTheory.Ergodic.isJointlyErgodic_zpow hT, fun i ω ↦ ?_⟩
  have hzpow : ∀ m : ℤ, (T.toEquiv ^ m) ((T.toEquiv ^ i) ω) = (T.toEquiv ^ (m + i)) ω :=
    fun m ↦ by rw [← Equiv.Perm.mul_apply, ← zpow_add]
  let Aω := discreteSchrodingerPMap (fun n : ℤ ↦ f ((T.toEquiv ^ n) ω))
  let ATω := discreteSchrodingerPMap (fun n : ℤ ↦ f ((T.toEquiv ^ n) ((T.toEquiv ^ i) ω)))
  have hshift_eq (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
      formalDiff (fun _ ↦ 1) (fun n : ℤ ↦ f ((T.toEquiv ^ n) ((T.toEquiv ^ i) ω))) ψ =
        fun n ↦ formalDiff (fun _ ↦ 1) (fun m : ℤ ↦ f ((T.toEquiv ^ m) ω))
          ((shiftEquiv i).symm ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n + i) := by
    ext n
    simp only [formalDiff_apply, Complex.ofReal_one, one_mul, shiftEquiv_symm_apply, hzpow]
    rw [show n + i + 1 - i = n + 1 by omega, show n + i - i = n by omega,
      show n + i - 1 - i = n - 1 by omega]
  refine LinearPMap.ext ?_ fun ψ h1 h2 ↦ ?_
  · ext ψ
    simp only [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
      discreteSchrodingerPMap_domain, mem_discreteSchrodingerDomain_iff]
    rw [hshift_eq ψ]
    exact memℓp_iff_shift_int i
  · ext n
    change ATω ⟨ψ, h1⟩ n = (Aω.unitaryConj (shiftEquiv i) ⟨ψ, h2⟩) n
    rw [LinearPMap.unitaryConj_apply]
    change ATω ⟨ψ, h1⟩ n = shiftEquiv i (Aω ⟨(shiftEquiv i).symm ψ,
      (LinearPMap.mem_unitaryConj_domain_iff (U := shiftEquiv i) (A := Aω)).mp h2⟩) n
    rw [shiftEquiv_apply, discreteSchrodingerPMap_apply, discreteSchrodingerPMap_apply]
    simp only [shiftEquiv_symm_apply, hzpow]
    rw [show n + i + 1 - i = n + 1 by omega, show n + i - i = n by omega,
      show n + i - 1 - i = n - 1 by omega]

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Unbounded self-adjointness witness: the discrete Stark Hamiltonian with linear potential
`V n = n` is self-adjoint on its maximal domain. -/
theorem isSelfAdjoint_discreteSchrodingerPMap_intCast :
    IsSelfAdjoint (discreteSchrodingerPMap (fun n : ℤ ↦ (n : ℝ))) :=
  isSelfAdjoint_discreteSchrodingerPMap _

/-- Strict-domain witness: the maximal domain of `discreteSchrodingerPMap (fun n ↦ (n : ℝ))` is a
proper dense subspace of $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
theorem discreteSchrodingerDomain_intCast_ne_top :
    discreteSchrodingerDomain (fun n : ℤ ↦ (n : ℝ)) ≠ ⊤ := by
  let u : ℤ → ℂ := fun n ↦ if 1 ≤ n then ((n : ℂ)⁻¹) else 0
  have hu2 : Memℓp u 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
      summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      refine (Real.summable_one_div_nat_pow.mpr one_lt_two).congr fun k ↦ ?_
      by_cases hk : 1 ≤ (k : ℤ)
      · simp [u, hk, norm_inv, one_div, inv_pow]
      · have hk0 : k = 0 := by omega
        subst hk0; simp [u]
    · have hneg0 : (fun k : ℕ ↦ ‖u (-(k : ℤ))‖ ^ (2 : ℝ≥0∞).toReal) = fun _ ↦ 0 := by
        ext k
        by_cases hk : k = 0
        · subst hk; simp [u]
        · have hlt : ¬ (1 : ℤ) ≤ -(k : ℤ) := by omega
          simp [u, hlt]
      rw [hneg0]; exact summable_zero
  let ψ : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨u, hu2⟩
  intro htop
  have hmem : ψ ∈ discreteSchrodingerDomain (fun n : ℤ ↦ (n : ℝ)) := by rw [htop]; trivial
  rw [mem_discreteSchrodingerDomain_iff, memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    at hmem
  have hlim : Tendsto (fun k : ℕ ↦
      ‖formalDiff (fun _ ↦ 1) (fun n : ℤ ↦ (n : ℝ)) ψ (k : ℤ)‖ ^ (2 : ℝ≥0∞).toReal)
      atTop (𝓝 0) :=
    (hmem.comp_injective Nat.cast_injective).tendsto_atTop_zero
  have hge1 : ∀ᶠ k : ℕ in atTop, (1 : ℝ) ≤
      ‖formalDiff (fun _ ↦ 1) (fun n : ℤ ↦ (n : ℝ)) ψ (k : ℤ)‖ ^ (2 : ℝ≥0∞).toReal := by
    refine eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩
    have hk1 : (1 : ℤ) ≤ (k : ℤ) + 1 := by omega
    have hk0 : (1 : ℤ) ≤ (k : ℤ) := by omega
    have hkm1 : (1 : ℤ) ≤ (k : ℤ) - 1 := by omega
    have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hval : formalDiff (fun _ ↦ 1) (fun n : ℤ ↦ (n : ℝ)) ψ (k : ℤ) =
        ((((k : ℤ) + 1 : ℤ) : ℝ)⁻¹ + 1 + (((k : ℤ) - 1 : ℤ) : ℝ)⁻¹ : ℝ) := by
      rw [formalDiff_apply]
      change ((1 : ℝ) : ℂ) * u ((k : ℤ) + 1) + ((k : ℝ) : ℂ) * u (k : ℤ) +
          ((1 : ℝ) : ℂ) * u ((k : ℤ) - 1) = _
      simp only [u, hk1, hk0, hkm1, ↓reduceIte, Complex.ofReal_one, one_mul]
      push_cast; rw [mul_inv_cancel₀ hk_ne]
    have hpos : (1 : ℝ) ≤ (((k : ℤ) + 1 : ℤ) : ℝ)⁻¹ + 1 + (((k : ℤ) - 1 : ℤ) : ℝ)⁻¹ := by
      have ha : (0 : ℝ) ≤ (((k : ℤ) + 1 : ℤ) : ℝ)⁻¹ := by positivity
      have hb : (0 : ℝ) ≤ (((k : ℤ) - 1 : ℤ) : ℝ)⁻¹ :=
        inv_nonneg.mpr (by exact_mod_cast (by omega : (0 : ℤ) ≤ (k : ℤ) - 1))
      linarith
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      ENNReal.toReal_ofNat, Real.rpow_two]
    nlinarith
  have h1 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim hge1
  norm_num at h1

private lemma eq_zero_of_discreteSchrodinger_zero_apply_eq_smul {ψ : lp (fun _ : ℤ ↦ ℂ) 2}
    {z : ℂ} (hψ : discreteSchrodinger 0 ψ = z • ψ) : ψ = 0 := by
  by_cases hz_im : z.im = 0
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = z := ⟨z.re, Complex.ext rfl hz_im.symm⟩
    by_cases hr_le : |r| ≤ 2
    · have h4 : 0 ≤ 4 - r ^ 2 := by nlinarith [abs_le.mp hr_le]
      let s : ℝ := Real.sqrt (4 - r ^ 2) / 2
      let z₁ : ℂ := ((r / 2 : ℝ) : ℂ) + (s : ℂ) * Complex.I
      let z₂ : ℂ := ((r / 2 : ℝ) : ℂ) - (s : ℂ) * Complex.I
      have hsum : z₁ + z₂ = (r : ℂ) := by dsimp [z₁, z₂]; push_cast; ring
      have hs_sq : s ^ 2 = (4 - r ^ 2) / 4 := by
        dsimp [s]; rw [div_pow, Real.sq_sqrt h4]; ring
      have hprod : z₁ * z₂ = 1 := by
        dsimp [z₁, z₂]
        have hcalc : (((r / 2 : ℝ) : ℂ) + (s : ℂ) * Complex.I) *
            (((r / 2 : ℝ) : ℂ) - (s : ℂ) * Complex.I) = (((r / 2) ^ 2 + s ^ 2 : ℝ) : ℂ) := by
          push_cast; linear_combination -((s : ℂ) ^ 2) * Complex.I_sq
        rw [hcalc, hs_sq]; norm_cast; ring
      have hnorm1 : ‖z₁‖ = 1 := by
        dsimp [z₁]; rw [Complex.norm_add_mul_I, hs_sq,
          show (r / 2) ^ 2 + (4 - r ^ 2) / 4 = 1 by ring, Real.sqrt_one]
      have hnorm2 : ‖z₂‖ = 1 := by
        have hsub : z₂ = ((r / 2 : ℝ) : ℂ) + ((-s : ℝ) : ℂ) * Complex.I := by
          dsimp [z₂]; push_cast; ring
        rw [hsub, Complex.norm_add_mul_I, neg_sq, hs_sq,
          show (r / 2) ^ 2 + (4 - r ^ 2) / 4 = 1 by ring, Real.sqrt_one]
      have hz1_ne : z₁ ≠ 0 := by intro h0; simp [h0] at hnorm1
      have hz2_ne : z₂ ≠ 0 := by intro h0; simp [h0] at hnorm2
      have hrec : ∀ n : ℤ, ψ (n + 1) + ψ (n - 1) = (r : ℂ) * ψ n := fun n ↦ by
        have hn := congrArg (fun φ : lp (fun _ : ℤ ↦ ℂ) 2 ↦ φ n) hψ
        rw [discreteSchrodinger_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hn
        simpa using hn
      let v : ℤ → ℂ := fun n ↦ ψ (n + 1) - z₂ * ψ n
      have hv_step : ∀ n : ℤ, v (n + 1) = z₁ * v n := fun n ↦ by
        dsimp [v]; have h := hrec (n + 1); rw [show n + 1 - 1 = n by omega] at h
        linear_combination h - ψ (n + 1) * hsum + ψ n * hprod
      have hv_nat : ∀ k : ℕ, v (k : ℤ) = z₁ ^ k * v 0 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.cast_add, Nat.cast_one, hv_step, ih, pow_succ']; ring
      have hlim_ψ : Tendsto (fun k : ℕ ↦ ψ (k : ℤ)) atTop (𝓝 0) :=
        tendsto_lp_two_int_of_injective ψ fun _ _ h ↦ by omega
      have hlim_ψ1 : Tendsto (fun k : ℕ ↦ ψ ((k : ℤ) + 1)) atTop (𝓝 0) :=
        tendsto_lp_two_int_of_injective ψ fun _ _ h ↦ by omega
      have hlim_v : Tendsto (fun k : ℕ ↦ ‖v (k : ℤ)‖) atTop (𝓝 0) := by
        simpa [v] using (hlim_ψ1.sub (tendsto_const_nhds.mul hlim_ψ)).norm
      have hnorm_v : (fun k : ℕ ↦ ‖v (k : ℤ)‖) = fun _ : ℕ ↦ ‖v 0‖ := by
        ext k; rw [hv_nat k, norm_mul, norm_pow, hnorm1, one_pow, one_mul]
      have hv0 : v 0 = 0 := norm_eq_zero.mp (tendsto_const_nhds_iff.mp (hnorm_v ▸ hlim_v))
      have hv_all : ∀ n : ℤ, v n = 0 :=
        PaperLib.MeasureTheory.int_step_induction hv0 (fun n hn ↦ by rw [hv_step, hn, mul_zero])
          fun n hn ↦ by
            have hprev := hv_step (n - 1); rw [show n - 1 + 1 = n by omega, hn] at hprev
            exact (mul_eq_zero.mp hprev.symm).resolve_left hz1_ne
      have hψ_step : ∀ n : ℤ, ψ (n + 1) = z₂ * ψ n := fun n ↦ sub_eq_zero.mp (hv_all n)
      have hψ_nat : ∀ k : ℕ, ψ (k : ℤ) = z₂ ^ k * ψ 0 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.cast_add, Nat.cast_one, hψ_step, ih, pow_succ']; ring
      have hnorm_ψ : (fun k : ℕ ↦ ‖ψ (k : ℤ)‖) = fun _ : ℕ ↦ ‖ψ 0‖ := by
        ext k; rw [hψ_nat k, norm_mul, norm_pow, hnorm2, one_pow, one_mul]
      have hlim_n : Tendsto (fun k : ℕ ↦ ‖ψ (k : ℤ)‖) atTop (𝓝 0) := by
        simpa using hlim_ψ.norm
      have hψ0 : ψ 0 = 0 := norm_eq_zero.mp (tendsto_const_nhds_iff.mp (hnorm_ψ ▸ hlim_n))
      ext n
      refine PaperLib.MeasureTheory.int_step_induction (P := fun m : ℤ ↦ ψ m = 0) hψ0
        (fun m hm ↦ by rw [hψ_step, hm, mul_zero]) (fun m hm ↦ ?_) n
      have hprev := hψ_step (m - 1); rw [show m - 1 + 1 = m by omega, hm] at hprev
      exact (mul_eq_zero.mp hprev.symm).resolve_left hz2_ne
    · have hnorm_le : ‖discreteSchrodinger 0 ψ‖ ≤ 2 * ‖ψ‖ :=
        ((discreteSchrodinger 0).le_opNorm ψ).trans
          (mul_le_mul_of_nonneg_right norm_discreteSchrodinger_zero_bounds.2 (norm_nonneg _))
      rw [hψ, norm_smul, Complex.norm_real, Real.norm_eq_abs] at hnorm_le
      by_contra hne
      have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hne
      have hlt : 2 < |r| := lt_of_not_ge hr_le
      nlinarith [hlt, hpos]
  · have hsym :=
      (_root_.LinearPMap.isSelfAdjoint_toPMap_top
        (isSelfAdjoint_discreteSchrodinger 0)).isFormalAdjoint
    exact hsym.eq_zero_of_apply_eq_smul (𝕜 := ℂ) hz_im (x := ⟨ψ, Submodule.mem_top⟩)
      (by change discreteSchrodinger 0 ψ = z • ψ; exact hψ)

/-- Non-vacuity witness: the bounded free discrete Laplacian `discreteSchrodinger 0` has purely
continuous spectrum. -/
theorem isPurelyContinuousSpectrum_discreteSchrodinger_zero :
    PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum (discreteSchrodinger 0) := by
  refine ⟨isSelfAdjoint_discreteSchrodinger 0, fun z ↦ (Submodule.eq_bot_iff _).mpr fun ψ hψ ↦ ?_⟩
  rw [LinearMap.mem_ker] at hψ
  change discreteSchrodinger 0 ψ - z • ψ = 0 at hψ
  exact eq_zero_of_discreteSchrodinger_zero_apply_eq_smul (sub_eq_zero.mp hψ)

/-- Non-vacuity witness: the unbounded free discrete Laplacian `discreteSchrodingerPMap 0` has
purely continuous spectrum. -/
theorem isPurelyContinuousSpectrum_discreteSchrodingerPMap_zero :
    PaperLib.LinearPMap.IsPurelyContinuousSpectrum (discreteSchrodingerPMap 0) := by
  have h0 : (0 : ℤ → ℝ) = ((0 : lp (fun _ : ℤ ↦ ℝ) ⊤) : ℤ → ℝ) := rfl
  rw [h0, discreteSchrodingerPMap_eq_toPMap_top 0]
  exact (PaperLib.ContinuousLinearMap.isPurelyContinuousSpectrum_iff_toPMap_top
    (discreteSchrodinger 0)).mp isPurelyContinuousSpectrum_discreteSchrodinger_zero

/-- Sharpness witness: the bounded on-site rank-one operator `jacobiOperator 0 (lp.single ⊤ 0 1)`
is self-adjoint but has eigenvalue `1` at `lp.single 2 0 1`, so it does not have purely continuous
spectrum. -/
theorem not_isPurelyContinuousSpectrum_jacobiOperator_zero_single :
    ¬ PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum
        (jacobiOperator 0 (lp.single ⊤ (0 : ℤ) (1 : ℝ))) := by
  intro h
  have h1 : lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ) ∈
      (jacobiOperator 0 (lp.single ⊤ (0 : ℤ) (1 : ℝ)) -
        (1 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2)).ker := by
    rw [LinearMap.mem_ker]; ext n
    change jacobiOperator 0 (lp.single ⊤ (0 : ℤ) (1 : ℝ)) (lp.single 2 (0 : ℤ) (1 : ℂ)) n -
      1 * lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ) n = 0
    rw [jacobiOperator_apply]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [Pi.single_eq_of_ne hn]
  have hbot : lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ) = 0 := by
    rw [h.2 1] at h1; exact (Submodule.mem_bot ℂ).mp h1
  have h0 : lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ) (0 : ℤ) = 0 := congr($hbot 0)
  simp at h0

end PaperLib.JacobiOperator

namespace PaperLib.MeasureTheory

private def boolUniformMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private lemma isProbabilityMeasure_boolUniformMeasure :
    IsProbabilityMeasure boolUniformMeasure := by
  refine ⟨?_⟩
  simp only [boolUniformMeasure, smul_apply, add_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private def boolSwap : Bool ≃ᵐ Bool :=
  MeasurableEquiv.ofInvolutive Bool.not Bool.not_not .of_discrete

private lemma ergodic_boolSwap : Ergodic boolSwap boolUniformMeasure := by
  refine Ergodic.of_preimage_eq ⟨.of_discrete, ?_⟩ fun s _ hinv ↦ ?_
  · ext s _
    rw [Measure.map_apply .of_discrete .of_discrete]
    simp only [boolUniformMeasure, smul_apply, add_apply, smul_eq_mul,
      Measure.dirac_apply' _ .of_discrete]
    have htrue : boolSwap true = false := rfl
    have hfalse : boolSwap false = true := rfl
    by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s <;>
      simp [htrue, hfalse, h1, h2, add_comm]
  · rw [eventuallyEmptyOrUniv_iff']
    by_cases ht : true ∈ s
    · have hf : false ∈ s := by
        have hmem : boolSwap false ∈ s := by change true ∈ s; exact ht
        rwa [← Set.mem_preimage, hinv] at hmem
      right; rw [show s = Set.univ from by ext b; cases b <;> simp [ht, hf]]
    · have hf : false ∉ s := by
        intro hmem
        have hpre : true ∈ boolSwap ⁻¹' s := by
          rw [Set.mem_preimage]; change false ∈ s; exact hmem
        rw [hinv] at hpre; exact ht hpre
      left; rw [show s = ∅ from by ext b; cases b <;> simp [ht, hf]]

/-- Non-vacuity witness: there exists a genuine non-degenerate 2-state ergodic discrete Schrödinger
operator family on `Bool` with uniform probability measure. -/
theorem exists_isErgodicOperatorFamily_bool :
    ∃ (μ : Measure Bool) (A : Bool → (lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)),
      IsErgodicOperatorFamily μ A ∧ A true ≠ A false := by
  have hprob : IsProbabilityMeasure boolUniformMeasure := isProbabilityMeasure_boolUniformMeasure
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  let A : Bool → (lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) :=
    fun b ↦ PaperLib.JacobiOperator.discreteSchrodingerPMap
      (fun n : ℤ ↦ f ((boolSwap.toEquiv ^ n) b))
  refine ⟨boolUniformMeasure, A,
    PaperLib.JacobiOperator.isErgodicOperatorFamily_discreteSchrodingerPMap
      boolUniformMeasure boolSwap ergodic_boolSwap f, fun heq ↦ ?_⟩
  let δ0 : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (0 : ℤ) 1
  have hmemT : δ0 ∈ (A true).domain :=
    PaperLib.JacobiOperator.lpSingle_mem_discreteSchrodingerDomain _ 0 1
  have hmemF : δ0 ∈ (A false).domain :=
    PaperLib.JacobiOperator.lpSingle_mem_discreteSchrodingerDomain _ 0 1
  have hval := congrArg (fun ψ : lp (fun _ : ℤ ↦ ℂ) 2 ↦ ψ (0 : ℤ))
    (_root_.LinearPMap.congr_fun heq hmemT hmemF)
  dsimp only [A] at hval
  rw [PaperLib.JacobiOperator.discreteSchrodingerPMap_apply,
    PaperLib.JacobiOperator.discreteSchrodingerPMap_apply] at hval
  simp [δ0, f] at hval

/-- Sharpness witness: on `Bool` with uniform probability measure, a family assigning operators with
incompatible numerical ranges (`discreteSchrodingerPMap 0` vs
`discreteSchrodingerPMap (fun _ ↦ 10)`) cannot be an ergodic operator family. -/
theorem exists_not_isErgodicOperatorFamily_bool :
    ∃ (μ : Measure Bool) (A : Bool → (lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)),
      IsProbabilityMeasure μ ∧ (∀ b, IsSelfAdjoint (A b)) ∧ ¬ IsErgodicOperatorFamily μ A := by
  let A : Bool → (lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) :=
    fun b ↦ if b then PaperLib.JacobiOperator.discreteSchrodingerPMap 0 else
      PaperLib.JacobiOperator.discreteSchrodingerPMap (fun _ ↦ 10)
  refine ⟨boolUniformMeasure, A, isProbabilityMeasure_boolUniformMeasure, fun b ↦ ?_, ?_⟩
  · cases b <;> exact PaperLib.JacobiOperator.isSelfAdjoint_discreteSchrodingerPMap _
  · rintro ⟨_, _, T, U, hTerg, hcov⟩
    have hμt : boolUniformMeasure {true} = 2⁻¹ := by
      simp [boolUniformMeasure, Measure.dirac_apply' _ (measurableSet_singleton true)]
    have hμf : boolUniformMeasure {false} = 2⁻¹ := by
      simp [boolUniformMeasure, Measure.dirac_apply' _ (measurableSet_singleton false)]
    have hinv_false : ∃ i : ℤ, T i false = true := by
      by_contra hnot; push Not at hnot
      have hpre : ∀ i : ℤ, T i ⁻¹' {true} = {true} := fun i ↦ by
        ext b; cases b
        · simp [hnot i]
        · have hne : T i true = true := by
            by_contra hf
            have htf : T i true = false := Bool.eq_false_iff.mpr hf
            have hsub : T i ⁻¹' {true} = ∅ := by ext x; cases x <;> simp [hnot i, htf]
            have hm := (hTerg.1 i).measure_preimage (measurableSet_singleton true).nullMeasurableSet
            rw [hsub, measure_empty, hμt] at hm
            exact ENNReal.inv_ne_zero.mpr (by norm_num) hm.symm
          simp [hne]
      rcases hTerg.2 {true} (measurableSet_singleton true) hpre with h0 | h0
      · rw [hμt] at h0; exact ENNReal.inv_ne_zero.mpr (by norm_num) h0
      · have hc : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
        rw [hc, hμf] at h0; exact ENNReal.inv_ne_zero.mpr (by norm_num) h0
    obtain ⟨i, hi⟩ := hinv_false
    have hA_eq : A true = (A false).unitaryConj (U i).symm := by rw [← hi]; exact hcov i false
    let δ0 : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (0 : ℤ) 1
    let W := (U i).symm
    let φ : lp (fun _ : ℤ ↦ ℂ) 2 := W.symm δ0
    have hnormδ0 : ‖δ0‖ = 1 := by simp [δ0, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    have hnormφ : ‖φ‖ = 1 := by simp [φ, hnormδ0]
    have hmem_t : δ0 ∈ (A true).domain :=
      PaperLib.JacobiOperator.lpSingle_mem_discreteSchrodingerDomain _ 0 1
    have hmem_conj : δ0 ∈ ((A false).unitaryConj W).domain := by rw [← hA_eq]; exact hmem_t
    have hmem_f : φ ∈ (A false).domain :=
      (_root_.LinearPMap.mem_unitaryConj_domain_iff (U := W) (A := A false)).mp hmem_conj
    have hmem_f' : φ ∈ (PaperLib.JacobiOperator.discreteSchrodingerPMap (fun _ ↦ 10)).domain :=
      hmem_f
    have hinner1 : ⟪δ0, A true ⟨δ0, hmem_t⟩⟫_ℂ = 0 := by
      have hmem_t' : δ0 ∈ (PaperLib.JacobiOperator.discreteSchrodingerPMap 0).domain := hmem_t
      change ⟪δ0, PaperLib.JacobiOperator.discreteSchrodingerPMap 0 ⟨δ0, hmem_t'⟩⟫_ℂ = 0
      rw [lp.inner_single_left, PaperLib.JacobiOperator.discreteSchrodingerPMap_apply]
      simp [δ0]
    have hinner2 :
        ⟪δ0, (A false).unitaryConj W ⟨δ0, hmem_conj⟩⟫_ℂ = ⟪φ, A false ⟨φ, hmem_f⟩⟫_ℂ := by
      rw [_root_.LinearPMap.unitaryConj_apply]
      calc ⟪δ0, W (A false ⟨φ, hmem_f⟩)⟫_ℂ
          = ⟪W (W.symm δ0), W (A false ⟨φ, hmem_f⟩)⟫_ℂ := by rw [W.apply_symm_apply]
        _ = ⟪φ, A false ⟨φ, hmem_f⟩⟫_ℂ := W.inner_map_map _ _
    have hinner_f :
        ⟪φ, A false ⟨φ, hmem_f⟩⟫_ℂ = 10 + ⟪φ, discreteSchrodinger 0 φ⟫_ℂ := by
      have hsplit : A false ⟨φ, hmem_f⟩ =
          (10 : ℂ) • φ + discreteSchrodinger 0 φ := by
        ext n
        change PaperLib.JacobiOperator.discreteSchrodingerPMap (fun _ ↦ 10) ⟨φ, hmem_f'⟩ n = _
        rw [PaperLib.JacobiOperator.discreteSchrodingerPMap_apply, lp.coeFn_add, Pi.add_apply,
          lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, discreteSchrodinger_apply]
        simp only [lp.coeFn_zero, Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero,
          Complex.ofReal_ofNat]
        ring
      rw [hsplit, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hnormφ]; norm_num
    have h0_eq : (0 : ℂ) = 10 + ⟪φ, discreteSchrodinger 0 φ⟫_ℂ := by
      rw [← hinner1, _root_.LinearPMap.congr_fun hA_eq hmem_t hmem_conj, hinner2, hinner_f]
    have hnorm_inner : ‖⟪φ, discreteSchrodinger 0 φ⟫_ℂ‖ = 10 := by
      have hneg : ⟪φ, discreteSchrodinger 0 φ⟫_ℂ = -10 := by
        linear_combination -h0_eq
      rw [hneg]; norm_num
    have hbound : ‖⟪φ, discreteSchrodinger 0 φ⟫_ℂ‖ ≤ 2 := by
      calc ‖⟪φ, discreteSchrodinger 0 φ⟫_ℂ‖
          ≤ ‖φ‖ * ‖discreteSchrodinger 0 φ‖ := norm_inner_le_norm _ _
        _ ≤ ‖φ‖ * (‖discreteSchrodinger 0‖ * ‖φ‖) :=
            mul_le_mul_of_nonneg_left ((discreteSchrodinger 0).le_opNorm φ)
              (norm_nonneg _)
        _ ≤ 1 * (2 * 1) := by
            rw [hnormφ]; gcongr; exact norm_discreteSchrodinger_zero_bounds.2
        _ = 2 := by ring
    linarith

end PaperLib.MeasureTheory
