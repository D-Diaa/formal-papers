/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.AscendingEigenvalues
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Simple-Spectrum Smoothness and Hadamard Derivative

This module establishes $C^\infty$ regularity and the exact Hadamard Fréchet derivative of the
ascending eigenvalue map `Matrix.symmEigAsc n` on the open locus of real symmetric `n × n`
matrices with simple spectrum (`Matrix.simpleSpectrumOpens n`):

1. **Simple-spectrum open locus (`Matrix.simpleSpectrumOpens`)**:
   the preimage of `Matrix.strictMonoCone n` under `Matrix.symmEigAsc n` is open in
   `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)` and maps surjectively onto
   `Matrix.strictMonoCone n`.
2. **Smoothness (`Matrix.contDiffOn_symmEigAsc`, `Matrix.contDiffOn_symmEigAsc_apply`)**:
   at any matrix `X₀ ∈ Matrix.simpleSpectrumOpens n`, the partial derivative of
   `(X, t) ↦ X.1.charpoly.eval t` in `t` at `symmEigAsc n X₀ j` is nonzero because all
   eigenvalues are simple; the smooth implicit function theorem produces local $C^\infty$
   eigenvalue branches whose strict monotonicity locks their order to `symmEigAsc n`.
3. **Exact Hadamard variation (`Matrix.symmEigAscFDeriv`, `Matrix.hasFDerivAt_symmEigAsc`)**:
   for any finite index type `ι` and orthogonal frame `Q : orthogonalGroup ι ℝ`,
   `Matrix.symmEigAscFDeriv Q` defines the Hadamard linear operator `U ↦ (i ↦ (Qᵀ U Q)_{ii})`
   from `selfAdjoint.submodule ℝ (Matrix ι ι ℝ)` to `EuclideanSpace ℝ ι`; at any diagonalizing
   frame `X₀.1 = Q.1 * diagonal (symmEigAsc n X₀) * Q.1ᵀ` with `X₀ ∈ simpleSpectrumOpens n`,
   the Fréchet derivative of `symmEigAsc n` at `X₀` is `symmEigAscFDeriv Q`, proved via
   Leibniz expansion of `det (μ_i(t) I - (D + t H))` at diagonal `D` and orthogonal conjugation
   invariance.
4. **Two-dimensional witnesses**:
   `Matrix.simpleSpectrum_witness_finTwo` exhibits `Matrix.of ![![1, 2], ![2, 1]]` in
   `simpleSpectrumOpens 2` with eigenvalues `-1` and `3` and explicit `π/4` eigenframe, while
   `Matrix.not_mem_simpleSpectrumOpens_one_finTwo` shows `1 ∉ simpleSpectrumOpens 2`.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Matrix.isOpen_simpleSpectrum`, `Matrix.simpleSpectrumOpens`,
  `Matrix.coe_simpleSpectrumOpens`, `Matrix.mem_simpleSpectrumOpens_iff`,
  `Matrix.surjOn_symmEigAsc_strictMonoCone`.
* `Matrix.contDiffOn_symmEigAsc_apply`, `Matrix.contDiffOn_symmEigAsc`.
* `Matrix.symmEigAscFDeriv`, `Matrix.symmEigAscFDeriv_def`,
  `Matrix.symmEigAscFDeriv_apply`, `Matrix.hasFDerivAt_symmEigAsc`,
  `Matrix.fderiv_symmEigAsc`, `Matrix.hasFDerivAt_symmEigAsc_apply`,
  `Matrix.hasDerivAt_symmEigAsc_line`.
* `Matrix.simpleSpectrum_witness_finTwo`, `Matrix.not_mem_simpleSpectrumOpens_one_finTwo`.
-/

public section

noncomputable section

open Filter Topology
open scoped ContDiff Matrix

namespace Matrix

/-! ### Simple-spectrum open locus and surjectivity -/

section Locus

/-- The simple-spectrum locus `{X | StrictMono (symmEigAsc n X)}` is open in
`selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`. -/
theorem isOpen_simpleSpectrum (n : ℕ) :
    IsOpen {X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
      StrictMono (symmEigAsc n X)} :=
  (isOpen_strictMonoCone n).preimage (continuous_symmEigAsc n)

/-- The open subset of real symmetric `n × n` matrices having `n` distinct eigenvalues. -/
def simpleSpectrumOpens (n : ℕ) :
    TopologicalSpace.Opens (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) where
  carrier := {X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
    StrictMono (symmEigAsc n X)}
  is_open' := isOpen_simpleSpectrum n

/-- Carrier expansion of `Matrix.simpleSpectrumOpens`. -/
theorem coe_simpleSpectrumOpens (n : ℕ) :
    (simpleSpectrumOpens n : Set (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))) =
      {X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
        StrictMono (symmEigAsc n X)} := by rfl

/-- Membership characterization of `Matrix.simpleSpectrumOpens`. -/
@[simp, grind =]
theorem mem_simpleSpectrumOpens_iff {n : ℕ}
    {X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} :
    X ∈ simpleSpectrumOpens n ↔ StrictMono (symmEigAsc n X) := by exact Iff.rfl

/-- `symmEigAsc n` maps `simpleSpectrumOpens n` surjectively onto `strictMonoCone n`. -/
theorem surjOn_symmEigAsc_strictMonoCone (n : ℕ) :
    Set.SurjOn (symmEigAsc n) (simpleSpectrumOpens n) (strictMonoCone n) := by
  intro μ hμ
  have hμ_strict : StrictMono μ := mem_strictMonoCone_iff.mp hμ
  let D : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) := selfAdjoint.diagonal μ
  have hD : symmEigAsc n D = μ :=
    symmEigAsc_selfAdjoint_diagonal_of_monotone hμ_strict.monotone
  refine ⟨D, ?_, hD⟩
  simpa [mem_simpleSpectrumOpens_iff, hD] using hμ_strict

end Locus

/-! ### Smoothness on the simple-spectrum locus -/

section Smoothness

private lemma strictMono_fin_le {n : ℕ} {g : Fin n → Fin n} (hg : StrictMono g) :
    ∀ j : Fin n, j.1 ≤ (g j).1 := by
  intro j
  obtain ⟨k, hk⟩ := j
  induction k with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hlt : (⟨m, by omega⟩ : Fin n) < ⟨m + 1, hk⟩ :=
      Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)
    have h1 : m ≤ (g ⟨m, by omega⟩).1 := ih (by omega)
    have h2 : (g ⟨m, by omega⟩).1 < (g ⟨m + 1, hk⟩).1 := Fin.lt_def.mp (hg hlt)
    change m + 1 ≤ (g ⟨m + 1, hk⟩).1
    omega

private lemma strictMono_fin_eq_id {n : ℕ} {g : Fin n → Fin n} (hg : StrictMono g) :
    g = id := by
  have hbij : Function.Bijective g := Finite.injective_iff_bijective.mp hg.injective
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective g hbij
  have he_symm : StrictMono e.symm := by
    intro a b hab
    by_contra hle
    rw [not_lt] at hle
    have hcontra : e (e.symm b) ≤ e (e.symm a) := hg.monotone hle
    simp only [Equiv.apply_symm_apply] at hcontra
    exact hab.not_ge hcontra
  funext j
  have h1 : j.1 ≤ (g j).1 := strictMono_fin_le hg j
  have h2 : (g j).1 ≤ j.1 := by
    have h := strictMono_fin_le he_symm (g j)
    have hsymm_eq : e.symm (g j) = j := e.symm_apply_apply j
    simpa [hsymm_eq] using h
  exact Fin.ext (le_antisymm h2 h1)

private lemma charpolyEval_contDiff (n : ℕ) :
    ContDiff ℝ ∞ (fun p : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) × ℝ ↦
      (p.1 : Matrix (Fin n) (Fin n) ℝ).charpoly.eval p.2) := by
  have heq :
      (fun p : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) × ℝ ↦
        (p.1 : Matrix (Fin n) (Fin n) ℝ).charpoly.eval p.2) =
      fun p ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ j : Fin n,
            ((if σ j = j then p.2 else 0) -
              (p.1 : Matrix (Fin n) (Fin n) ℝ) (σ j) j) := by
    funext p
    rw [Matrix.eval_charpoly, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
  rw [heq]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun j _ ↦ ?_)
  have hentry :
      ContDiff ℝ ∞ (fun p : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) × ℝ ↦
        (p.1 : Matrix (Fin n) (Fin n) ℝ) (σ j) j) := by
    let evalEntry : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] ℝ :=
      { toFun := fun X ↦ (X : Matrix (Fin n) (Fin n) ℝ) (σ j) j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := selfAdjoint.continuous_coe_apply (σ j) j }
    exact evalEntry.contDiff.comp contDiff_fst
  by_cases h : σ j = j
  · have heq' :
        (fun p : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) × ℝ ↦
          (if σ j = j then p.2 else 0) - (p.1 : Matrix (Fin n) (Fin n) ℝ) (σ j) j) =
        fun p ↦ p.2 - (p.1 : Matrix (Fin n) (Fin n) ℝ) (σ j) j :=
      funext fun p ↦ by simp [h]
    rw [heq']
    exact contDiff_snd.sub hentry
  · have heq' :
        (fun p : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) × ℝ ↦
          (if σ j = j then p.2 else 0) - (p.1 : Matrix (Fin n) (Fin n) ℝ) (σ j) j) =
        fun p ↦ 0 - (p.1 : Matrix (Fin n) (Fin n) ℝ) (σ j) j :=
      funext fun p ↦ by simp [h]
    rw [heq']
    exact contDiff_const.sub hentry

private lemma fderiv_charpolyEval_inr_isInvertible {n : ℕ}
    {X₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hX₀ : X₀ ∈ simpleSpectrumOpens n) (i : Fin n) :
    (fderiv ℝ (fun p : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) × ℝ ↦
      (p.1 : Matrix (Fin n) (Fin n) ℝ).charpoly.eval p.2)
        (X₀, symmEigAsc n X₀ i) ∘L
      ContinuousLinearMap.inr ℝ
        (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) ℝ).IsInvertible := by
  let E := selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)
  let F : E × ℝ → ℝ := fun p ↦ (p.1 : Matrix (Fin n) (Fin n) ℝ).charpoly.eval p.2
  let lam₀ := symmEigAsc n X₀ i
  have hF : ContDiff ℝ ∞ F := charpolyEval_contDiff n
  have hF_diff : DifferentiableAt ℝ F (X₀, lam₀) :=
    hF.contDiffAt.differentiableAt (by simp)
  let L : ℝ →L[ℝ] ℝ := fderiv ℝ F (X₀, lam₀) ∘L ContinuousLinearMap.inr ℝ E ℝ
  have hslice : HasDerivAt (fun t : ℝ ↦ F (X₀, t)) (L 1) lam₀ := by
    have hinr : HasDerivAt (fun t : ℝ ↦ (X₀, t)) (0, (1 : ℝ)) lam₀ :=
      (hasDerivAt_const lam₀ X₀).prodMk (hasDerivAt_id lam₀)
    exact hF_diff.hasFDerivAt.comp_hasDerivAt lam₀ hinr
  have hpoly : HasDerivAt (fun t : ℝ ↦ F (X₀, t))
      ((X₀ : Matrix (Fin n) (Fin n) ℝ).charpoly.derivative.eval lam₀) lam₀ :=
    (X₀ : Matrix (Fin n) (Fin n) ℝ).charpoly.hasDerivAt lam₀
  have hL1 : L 1 = (X₀ : Matrix (Fin n) (Fin n) ℝ).charpoly.derivative.eval lam₀ :=
    hslice.unique hpoly
  have hderiv_val :
      (X₀ : Matrix (Fin n) (Fin n) ℝ).charpoly.derivative.eval lam₀ =
        ∏ j ∈ Finset.univ.erase i, (lam₀ - symmEigAsc n X₀ j) := by
    rw [charpoly_eq_prod_symmEigAsc, Polynomial.derivative_prod_finset,
      ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.derivative_X_sub_C, mul_one, Polynomial.coe_evalRingHom]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest :
        ∑ x ∈ Finset.univ.erase i,
          (∏ b ∈ Finset.univ.erase x,
            (Polynomial.X - Polynomial.C (symmEigAsc n X₀ b))).eval lam₀ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i⟩)
        (by simp [lam₀])
    rw [hrest, add_zero, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  have hne : L 1 ≠ 0 := by
    rw [hL1, hderiv_val, Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr
      ((mem_simpleSpectrumOpens_iff.mp hX₀).injective.ne (Finset.mem_erase.mp hj).1.symm)
  let g : ℝ →L[ℝ] ℝ := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := g) ?_ ?_
  · refine ContinuousLinearMap.ext_ring ?_
    change L (g 1) = 1
    simp only [g, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    have hsmul : L ((L 1)⁻¹ • (1 : ℝ)) = (L 1)⁻¹ • L 1 := L.map_smul _ _
    simpa [smul_eq_mul, inv_mul_cancel₀ hne] using hsmul
  · refine ContinuousLinearMap.ext_ring ?_
    change g (L 1) = 1
    simp only [g, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, inv_mul_cancel₀ hne]

/-- Each ascending eigenvalue coordinate `X ↦ symmEigAsc n X i` is `C^∞` on the simple-spectrum
open locus `simpleSpectrumOpens n`. -/
theorem contDiffOn_symmEigAsc_apply {n : ℕ} (i : Fin n) :
    ContDiffOn ℝ ∞ (fun X ↦ symmEigAsc n X i) (simpleSpectrumOpens n) := by
  rw [coe_simpleSpectrumOpens, (isOpen_simpleSpectrum n).contDiffOn_iff]
  intro X₀ hX₀
  let E := selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)
  let F : E × ℝ → ℝ := fun p ↦ (p.1 : Matrix (Fin n) (Fin n) ℝ).charpoly.eval p.2
  have hF : ContDiff ℝ ∞ F := charpolyEval_contDiff n
  have hF_on : ContDiffOn ℝ ∞ F Set.univ := hF.contDiffOn
  have hinv : ∀ j : Fin n,
      (fderiv ℝ F (X₀, symmEigAsc n X₀ j) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible :=
    fun j ↦ fderiv_charpolyEval_inr_isInvertible (mem_simpleSpectrumOpens_iff.mpr hX₀) j
  let ψ : Fin n → E → ℝ := fun j ↦
    (hF_on.contDiffAt
      (isOpen_univ.mem_nhds (Set.mem_univ (X₀, symmEigAsc n X₀ j)))).implicitFunction
        (by simp) (hinv j)
  have hψ_smooth : ∀ j : Fin n, ∃ U : Set E, IsOpen U ∧ X₀ ∈ U ∧ ContDiffOn ℝ ∞ (ψ j) U :=
    fun j ↦ hF_on.exists_isOpen_contDiffOn_implicitFunction isOpen_univ (Set.mem_univ _)
      (by simp) (hinv j)
  have hψ_self : ∀ j : Fin n, ψ j X₀ = symmEigAsc n X₀ j :=
    fun j ↦ ContDiffAt.implicitFunction_apply_self _ _ (hinv j)
  have hψ_cont : ∀ j : Fin n, ContinuousAt (ψ j) X₀ := fun j ↦ by
    obtain ⟨U, hU_open, hX₀U, hU_cd⟩ := hψ_smooth j
    exact hU_cd.continuousOn.continuousAt (hU_open.mem_nhds hX₀U)
  have hψ_root : ∀ᶠ X : E in 𝓝 X₀, ∀ j : Fin n,
      (X : Matrix (Fin n) (Fin n) ℝ).charpoly.IsRoot (ψ j X) := by
    rw [Filter.eventually_all]
    intro j
    have hev := ContDiffAt.eventually_apply_implicitFunction
      (hF_on.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ (X₀, symmEigAsc n X₀ j))))
      (by simp) (hinv j)
    filter_upwards [hev] with X hX
    change F (X, ψ j X) = F (X₀, symmEigAsc n X₀ j) at hX
    have h0 : F (X₀, symmEigAsc n X₀ j) = 0 := by
      change (X₀ : Matrix (Fin n) (Fin n) ℝ).charpoly.eval (symmEigAsc n X₀ j) = 0
      rw [charpoly_eq_prod_symmEigAsc, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [h0] at hX
    exact hX
  have hψ_strict : ∀ᶠ X in 𝓝 X₀, StrictMono (fun j : Fin n ↦ ψ j X) := by
    have hpair : ∀ p : {p : Fin n × Fin n // p.1 < p.2}, ∀ᶠ X in 𝓝 X₀,
        ψ p.1.1 X < ψ p.1.2 X := by
      rintro ⟨⟨j, k⟩, hjk⟩
      have hlt : ψ j X₀ < ψ k X₀ := by
        rw [hψ_self j, hψ_self k]
        exact hX₀ hjk
      exact (hψ_cont j).eventually_lt (hψ_cont k) hlt
    rw [← Filter.eventually_all] at hpair
    filter_upwards [hpair] with X hX j k hjk
    exact hX ⟨(j, k), hjk⟩
  have hmatch : (fun X ↦ symmEigAsc n X i) =ᶠ[𝓝 X₀] ψ i := by
    filter_upwards [hψ_root, hψ_strict] with X hroot hstrict
    have hex : ∀ j : Fin n, ∃ k : Fin n, symmEigAsc n X k = ψ j X := by
      intro j
      have hmem : ψ j X ∈ (X : Matrix (Fin n) (Fin n) ℝ).charpoly.roots :=
        (Polynomial.mem_roots (X : Matrix (Fin n) (Fin n) ℝ).charpoly_monic.ne_zero).mpr
          (hroot j)
      rw [roots_charpoly_eq_symmEigAsc, Multiset.mem_map] at hmem
      obtain ⟨k, _, hk⟩ := hmem
      exact ⟨k, hk⟩
    choose g hg using hex
    have hg_strict : StrictMono g := by
      intro j k hjk
      have hlt : symmEigAsc n X (g j) < symmEigAsc n X (g k) := by
        rw [hg j, hg k]
        exact hstrict hjk
      by_contra hle
      rw [not_lt] at hle
      exact hlt.not_ge (monotone_symmEigAsc n X hle)
    have hgid : g = id := strictMono_fin_eq_id hg_strict
    have hi_eq := hg i
    rw [hgid] at hi_eq
    exact hi_eq
  obtain ⟨U, hU_open, hX₀U, hU_cd⟩ := hψ_smooth i
  have hψ_at : ContDiffAt ℝ ∞ (ψ i) X₀ := hU_cd.contDiffAt (hU_open.mem_nhds hX₀U)
  exact hψ_at.congr_of_eventuallyEq hmatch

/-- The ascending eigenvalue map `symmEigAsc n` is `C^∞` on the simple-spectrum open locus
`simpleSpectrumOpens n`. -/
theorem contDiffOn_symmEigAsc {n : ℕ} :
    ContDiffOn ℝ ∞ (symmEigAsc n) (simpleSpectrumOpens n) := by
  have heq : symmEigAsc n =
      fun X ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ symmEigAsc n X i) := by
    ext X i
    rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi' fun i ↦ contDiffOn_symmEigAsc_apply i)

end Smoothness

/-! ### Exact Hadamard Fréchet derivative and directional variation -/

section Hadamard

/-- The Hadamard directional-derivative linear map `U ↦ (i ↦ (Qᵀ U Q)_{ii})` associated to an
orthogonal eigenframe `Q : Matrix.orthogonalGroup ι ℝ`. -/
def symmEigAscFDeriv {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : orthogonalGroup ι ℝ) :
    selfAdjoint.submodule ℝ (Matrix ι ι ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
  let L : selfAdjoint.submodule ℝ (Matrix ι ι ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun U i ↦
        ((Q : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ) * Q) i i
      map_add' := fun U V ↦ funext fun i ↦ by
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c U ↦ funext fun i ↦ by
        simp }
  let Lcont : Continuous L := by
    refine continuous_pi fun i ↦ ?_
    change Continuous fun U : selfAdjoint.submodule ℝ (Matrix ι ι ℝ) ↦
      ((Q : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ) * Q) i i
    exact ((continuous_const.matrix_mul continuous_subtype_val).matrix_mul
      continuous_const).matrix_elem i i
  (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
    { toLinearMap := L, cont := Lcont }

/-- Definitional expansion of `Matrix.symmEigAscFDeriv`. -/
theorem symmEigAscFDeriv_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : orthogonalGroup ι ℝ) :
    ⇑(symmEigAscFDeriv Q) =
      fun U : selfAdjoint.submodule ℝ (Matrix ι ι ℝ) ↦
        WithLp.toLp 2 fun i : ι ↦
          ((Q : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ) * Q) i i := by rfl

/-- Coordinatewise evaluation of `Matrix.symmEigAscFDeriv`. -/
@[simp, grind =]
theorem symmEigAscFDeriv_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : orthogonalGroup ι ℝ)
    (U : selfAdjoint.submodule ℝ (Matrix ι ι ℝ)) (i : ι) :
    symmEigAscFDeriv Q U i =
      ((Q : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ) * Q) i i := by rfl

private lemma perm_exists_two_ne_of_ne_one {ι : Type*} {σ : Equiv.Perm ι} (hσ : σ ≠ 1) :
    ∃ k₁ k₂ : ι, k₁ ≠ k₂ ∧ σ k₁ ≠ k₁ ∧ σ k₂ ≠ k₂ := by
  have hnot : ∃ k₁ : ι, σ k₁ ≠ k₁ := by
    by_contra hall
    push Not at hall
    exact hσ (Equiv.ext hall)
  obtain ⟨k₁, hk₁⟩ := hnot
  refine ⟨k₁, σ k₁, hk₁.symm, hk₁, fun h ↦ hk₁ (σ.injective h)⟩

private lemma deriv_symmEigAsc_diagonal_line {n : ℕ} {d : Fin n → ℝ} (hd : StrictMono d)
    (H : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (i : Fin n) {lam' : ℝ}
    (hderiv : HasDerivAt
      (fun t : ℝ ↦ symmEigAsc n (selfAdjoint.diagonal d + t • H) i) lam' 0) :
    lam' = (H : Matrix (Fin n) (Fin n) ℝ) i i := by
  let D : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) := selfAdjoint.diagonal d
  let μ : ℝ → ℝ := fun t ↦ symmEigAsc n (D + t • H) i
  have hμ0 : μ 0 = d i := by
    have hdiag := congr_fun (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ ⇑v)
      (symmEigAsc_selfAdjoint_diagonal_of_monotone hd.monotone)) i
    simpa [μ, D] using hdiag
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ Matrix.scalar (Fin n) (μ t) - ((D : Matrix (Fin n) (Fin n) ℝ) + t • H)
  have hM_det_zero : ∀ t : ℝ, (M t).det = 0 := by
    intro t
    have hsub :
        (M t).det =
          ((D + t • H : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
            Matrix (Fin n) (Fin n) ℝ).charpoly.eval (μ t) := by
      rw [Matrix.eval_charpoly]
      rfl
    rw [hsub, charpoly_eq_prod_symmEigAsc, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [μ])
  have hM0_diag : ∀ a : Fin n, M 0 a a = d i - d a := fun a ↦ by
    simp [M, D, selfAdjoint.coe_diagonal, hμ0]
  have hM0_off : ∀ a b : Fin n, a ≠ b → M 0 a b = 0 := fun a b hab ↦ by
    simp [M, D, selfAdjoint.coe_diagonal, Matrix.scalar_apply, hab]
  have hM_deriv : ∀ a b : Fin n,
      HasDerivAt (fun t ↦ M t a b)
        (if a = b then lam' - (H : Matrix (Fin n) (Fin n) ℝ) a b
          else -(H : Matrix (Fin n) (Fin n) ℝ) a b)
        0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have h1 : HasDerivAt (fun t : ℝ ↦ μ t - (d a + t * (H : Matrix (Fin n) (Fin n) ℝ) a a))
          (lam' - (0 + 1 * (H : Matrix (Fin n) (Fin n) ℝ) a a)) 0 :=
        hderiv.sub ((hasDerivAt_const 0 (d a)).add ((hasDerivAt_id 0).mul_const _))
      simpa [M, D, selfAdjoint.coe_diagonal, Matrix.scalar_apply] using h1
    · have h1 : HasDerivAt (fun t : ℝ ↦ -(t * (H : Matrix (Fin n) (Fin n) ℝ) a b))
          (-(1 * (H : Matrix (Fin n) (Fin n) ℝ) a b)) 0 :=
        ((hasDerivAt_id 0).mul_const _).neg
      simpa [M, D, selfAdjoint.coe_diagonal, Matrix.scalar_apply, hab] using h1
  have hprod_deriv : ∀ σ : Equiv.Perm (Fin n),
      HasDerivAt (fun t ↦ ∏ j : Fin n, M t (σ j) j)
        (if σ = 1 then (lam' - (H : Matrix (Fin n) (Fin n) ℝ) i i) *
          ∏ k ∈ Finset.univ.erase i, (d i - d k) else 0) 0 := by
    intro σ
    have hfin := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun j _ ↦ hM_deriv (σ j) j)
    convert hfin using 1
    by_cases hσ : σ = 1
    · subst hσ
      simp only [Equiv.Perm.coe_one, id_eq, ↓reduceIte, smul_eq_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest :
          ∑ j ∈ Finset.univ.erase i,
            (∏ k ∈ Finset.univ.erase j, M 0 k k) *
              (lam' - (H : Matrix (Fin n) (Fin n) ℝ) j j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hi_mem : i ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i⟩
        rw [Finset.prod_eq_zero hi_mem (by rw [hM0_diag i, sub_self]), zero_mul]
      rw [hrest, add_zero, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun k _ ↦ (hM0_diag k).symm
    · simp only [hσ, ↓reduceIte, smul_eq_mul]
      obtain ⟨k₁, k₂, hne, hk₁, hk₂⟩ := perm_exists_two_ne_of_ne_one hσ
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj1 : j = k₁
      · subst hj1
        have hk2_mem : k₂ ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩
        have hzero : ∏ k ∈ Finset.univ.erase j, M 0 (σ k) k = 0 :=
          Finset.prod_eq_zero hk2_mem (hM0_off (σ k₂) k₂ hk₂)
        rw [hzero, zero_mul]
      · have hk1_mem : k₁ ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨Ne.symm hj1, Finset.mem_univ k₁⟩
        have hzero : ∏ k ∈ Finset.univ.erase j, M 0 (σ k) k = 0 :=
          Finset.prod_eq_zero hk1_mem (hM0_off (σ k₁) k₁ hk₁)
        rw [hzero, zero_mul]
  have hdet_deriv :
      HasDerivAt (fun t ↦ (M t).det)
        ((lam' - (H : Matrix (Fin n) (Fin n) ℝ) i i) *
          ∏ k ∈ Finset.univ.erase i, (d i - d k)) 0 := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun σ (_ : σ ∈ Finset.univ) ↦
      (hprod_deriv σ).const_smul ((Equiv.Perm.sign σ : ℤ) : ℝ)
    have hdet_fun : (fun t ↦ (M t).det) = fun t ↦
        ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin n, M t (σ j) j := by
      funext t
      simp only [Matrix.det_apply']
    rw [hdet_fun]
    convert hsum using 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
    simp
  have hzero : ((lam' - (H : Matrix (Fin n) (Fin n) ℝ) i i) *
      ∏ k ∈ Finset.univ.erase i, (d i - d k)) = 0 :=
    hdet_deriv.unique (by simpa [hM_det_zero] using hasDerivAt_const 0 (0 : ℝ))
  have hprod_ne : ∏ k ∈ Finset.univ.erase i, (d i - d k) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    exact sub_ne_zero.mpr (hd.injective.ne (Finset.mem_erase.mp hk).1.symm)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hprod_ne)

private lemma hasFDerivAt_symmEigAsc_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : StrictMono d) :
    HasFDerivAt (symmEigAsc n) (symmEigAscFDeriv (1 : orthogonalGroup (Fin n) ℝ))
      (selfAdjoint.diagonal d) := by
  let D : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) := selfAdjoint.diagonal d
  have hD_eig : symmEigAsc n D = WithLp.toLp 2 d :=
    symmEigAsc_selfAdjoint_diagonal_of_monotone hd.monotone
  have hD_mem : D ∈ simpleSpectrumOpens n := by
    rw [mem_simpleSpectrumOpens_iff, hD_eig]
    exact hd
  have hcd : ContDiffAt ℝ ∞ (symmEigAsc n) D :=
    contDiffOn_symmEigAsc.contDiffAt ((isOpen_simpleSpectrum n).mem_nhds hD_mem)
  have hdiff : DifferentiableAt ℝ (symmEigAsc n) D := hcd.differentiableAt (by simp)
  have hfderiv :
      fderiv ℝ (symmEigAsc n) D = symmEigAscFDeriv (1 : orthogonalGroup (Fin n) ℝ) := by
    ext1 H
    apply PiLp.ext
    intro i
    have hcoord :
        HasFDerivAt (fun X ↦ symmEigAsc n X i)
          ((ContinuousLinearMap.proj i).comp
            ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp
              (fderiv ℝ (symmEigAsc n) D))) D :=
      ((ContinuousLinearMap.proj i).comp
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).hasFDerivAt.comp D
        hdiff.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ symmEigAsc n (D + t • H) i)
        ((fderiv ℝ (symmEigAsc n) D H) i) 0 := by
      have hpath : HasDerivAt (fun t : ℝ ↦ D + t • H) H 0 := by
        have hsmul : HasDerivAt (fun t : ℝ ↦ t • H) H 0 := by
          convert (ContinuousLinearMap.toSpanSingleton ℝ H).hasFDerivAt.hasDerivAt
          · rfl
          · rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        simpa using hsmul.const_add D
      have hcoord0 :
          HasFDerivAt (fun X ↦ symmEigAsc n X i)
            ((ContinuousLinearMap.proj i).comp
              ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp
                (fderiv ℝ (symmEigAsc n) D))) (D + (0 : ℝ) • H) := by
        simpa using hcoord
      refine (hcoord0.comp_hasDerivAt 0 hpath).congr_deriv ?_
      simp
    have heq := deriv_symmEigAsc_diagonal_line hd H i hline
    simpa [symmEigAscFDeriv_apply] using heq
  rw [← hfderiv]
  exact hdiff.hasFDerivAt

/-- **Exact Hadamard Fréchet derivative** of `symmEigAsc n` on the simple-spectrum open locus:
if `X₀ ∈ simpleSpectrumOpens n` and `Q : orthogonalGroup (Fin n) ℝ` diagonalizes `X₀` as
`X₀.1 = Q.1 * diagonal (symmEigAsc n X₀) * Q.1ᵀ`, then
`HasFDerivAt (symmEigAsc n) (symmEigAscFDeriv Q) X₀`. -/
theorem hasFDerivAt_symmEigAsc {n : ℕ}
    {X₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hX₀ : X₀ ∈ simpleSpectrumOpens n) (Q : orthogonalGroup (Fin n) ℝ)
    (hQ : (X₀ : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X₀) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    HasFDerivAt (symmEigAsc n) (symmEigAscFDeriv Q) X₀ := by
  let D : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    selfAdjoint.diagonal (symmEigAsc n X₀)
  have hΦ_X₀ : selfAdjoint.conjOrthogonal Q X₀ = D := by
    have hQtQ : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      (mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.2
    ext i j
    rw [selfAdjoint.coe_conjOrthogonal, selfAdjoint.coe_diagonal, hQ]
    have hmul :
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ *
            ((Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X₀) *
              (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
            (Q : Matrix (Fin n) (Fin n) ℝ) =
          diagonal (symmEigAsc n X₀) := by
      calc (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ *
            ((Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X₀) *
              (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
            (Q : Matrix (Fin n) (Fin n) ℝ)
          = ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ)) *
              diagonal (symmEigAsc n X₀) *
              ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ)) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal (symmEigAsc n X₀) := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hmul
  have hdiag :
      HasFDerivAt (symmEigAsc n) (symmEigAscFDeriv (1 : orthogonalGroup (Fin n) ℝ)) D :=
    hasFDerivAt_symmEigAsc_diagonal (mem_simpleSpectrumOpens_iff.mp hX₀)
  rw [← hΦ_X₀] at hdiag
  have hcomp :=
    hdiag.comp X₀ (selfAdjoint.conjOrthogonal Q).toContinuousLinearMap.hasFDerivAt
  have hfun : (symmEigAsc n ∘ selfAdjoint.conjOrthogonal Q) = symmEigAsc n := by
    funext X
    exact symmEigAsc_conjOrthogonal Q X
  have hclm :
      (symmEigAscFDeriv (1 : orthogonalGroup (Fin n) ℝ)).comp
          (selfAdjoint.conjOrthogonal Q).toContinuousLinearMap =
        symmEigAscFDeriv Q := by
    ext1 U
    apply PiLp.ext
    intro i
    simp [symmEigAscFDeriv_apply, selfAdjoint.coe_conjOrthogonal]
  rwa [hfun, hclm] at hcomp

/-- The Fréchet derivative `fderiv ℝ (symmEigAsc n) X₀` at `X₀ ∈ simpleSpectrumOpens n` equals
`symmEigAscFDeriv Q` for any orthogonal diagonalizing frame `Q`. -/
theorem fderiv_symmEigAsc {n : ℕ}
    {X₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hX₀ : X₀ ∈ simpleSpectrumOpens n) (Q : orthogonalGroup (Fin n) ℝ)
    (hQ : (X₀ : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X₀) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    fderiv ℝ (symmEigAsc n) X₀ = symmEigAscFDeriv Q :=
  (hasFDerivAt_symmEigAsc hX₀ Q hQ).fderiv

/-- Coordinatewise Fréchet derivative of `X ↦ symmEigAsc n X i` on `simpleSpectrumOpens n`. -/
theorem hasFDerivAt_symmEigAsc_apply {n : ℕ}
    {X₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hX₀ : X₀ ∈ simpleSpectrumOpens n) (Q : orthogonalGroup (Fin n) ℝ)
    (hQ : (X₀ : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X₀) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) (i : Fin n) :
    HasFDerivAt (fun X ↦ symmEigAsc n X i)
      ((ContinuousLinearMap.proj i).comp
        ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp
          (symmEigAscFDeriv Q))) X₀ :=
  ((ContinuousLinearMap.proj i).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).hasFDerivAt.comp X₀
      (hasFDerivAt_symmEigAsc hX₀ Q hQ)

/-- **Directional Hadamard first variation** along `t ↦ X₀ + t • U` on `simpleSpectrumOpens n`:
the derivative at `t = 0` of the `i`-th ascending eigenvalue is `(Qᵀ * U * Q) i i`. -/
theorem hasDerivAt_symmEigAsc_line {n : ℕ}
    {X₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hX₀ : X₀ ∈ simpleSpectrumOpens n) (Q : orthogonalGroup (Fin n) ℝ)
    (hQ : (X₀ : Matrix (Fin n) (Fin n) ℝ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal (symmEigAsc n X₀) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (U : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ symmEigAsc n (X₀ + t • U) i)
      (((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) * Q) i i) 0 := by
  have hpath : HasDerivAt (fun t : ℝ ↦ X₀ + t • U) U 0 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • U) U 0 := by
      convert (ContinuousLinearMap.toSpanSingleton ℝ U).hasFDerivAt.hasDerivAt
      · rfl
      · rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    simpa using hsmul.const_add X₀
  have hcoord0 :
      HasFDerivAt (fun X ↦ symmEigAsc n X i)
        ((ContinuousLinearMap.proj i).comp
          ((EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp
            (symmEigAscFDeriv Q)))
        (X₀ + (0 : ℝ) • U) := by
    simpa using hasFDerivAt_symmEigAsc_apply hX₀ Q hQ i
  refine (hcoord0.comp_hasDerivAt 0 hpath).congr_deriv ?_
  simp

end Hadamard

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

/-- Positive `Fin 2` witness: the symmetric matrix `Matrix.of ![![1, 2], ![2, 1]]` lies in
`simpleSpectrumOpens 2` with ascending eigenvalues `-1` and `3`, and its Fréchet derivative at
this point is `symmEigAscFDeriv Q` for the explicit `π/4` orthogonal frame. -/
theorem simpleSpectrum_witness_finTwo :
    ∃ (X : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ))
      (Q : orthogonalGroup (Fin 2) ℝ),
      (X : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 2], ![2, 1]] ∧
      X ∈ simpleSpectrumOpens 2 ∧
      symmEigAsc 2 X 0 = -1 ∧
      symmEigAsc 2 X 1 = 3 ∧
      HasFDerivAt (symmEigAsc 2) (symmEigAscFDeriv Q) X := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 1]]
  let X : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨A, isHermitian_iff_isSelfAdjoint.1 <| by
      rw [isHermitian_iff_isSymm, IsSymm.ext_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [A]⟩
  let d : Fin 2 → ℝ := ![-1, 3]
  have hd : Monotone d := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    norm_num [d]
  let D : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) := selfAdjoint.diagonal d
  have hchar : (X : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      (D : Matrix (Fin 2) (Fin 2) ℝ).charpoly := by
    rw [selfAdjoint.coe_diagonal, charpoly_diagonal]
    have hAchar : A.charpoly =
        (Polynomial.X - Polynomial.C (A 0 0)) * (Polynomial.X - Polynomial.C (A 1 1)) -
          Polynomial.C (A 0 1) * Polynomial.C (A 1 0) := by
      simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
    change A.charpoly = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (d i))
    rw [hAchar, Fin.prod_univ_two]
    simp only [A, d, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.C_neg, Polynomial.C_ofNat, Polynomial.C_1]
    ring
  have heig : symmEigAsc 2 X = WithLp.toLp 2 d := by
    rw [(symmEigAsc_eq_iff_charpoly_eq X D).mpr hchar]
    exact symmEigAsc_selfAdjoint_diagonal_of_monotone hd
  have heig0 : symmEigAsc 2 X 0 = -1 := by
    simpa [d] using congr_fun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⇑v) heig) 0
  have heig1 : symmEigAsc 2 X 1 = 3 := by
    simpa [d] using congr_fun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⇑v) heig) 1
  have hX_mem : X ∈ simpleSpectrumOpens 2 := by
    rw [mem_simpleSpectrumOpens_iff]
    intro a b hab
    fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
    change symmEigAsc 2 X 0 < symmEigAsc 2 X 1
    rw [heig0, heig1]
    norm_num
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 = 2⁻¹ := by
    simp [s, sq, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let Qmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![s, s], ![-s, s]]
  have hQ_mem : Qmat ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Qmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_ne_one, one_ne_zero, ↓reduceIte]
    · ring_nf; linarith [hs2]
    · ring
    · ring
    · ring_nf; linarith [hs2]
  let Q : orthogonalGroup (Fin 2) ℝ := ⟨Qmat, hQ_mem⟩
  have hQ_fac :
      (X : Matrix (Fin 2) (Fin 2) ℝ) =
        (Q : Matrix (Fin 2) (Fin 2) ℝ) * diagonal (symmEigAsc 2 X) *
          (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [X, A, Q, Qmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_ne_one, one_ne_zero, ↓reduceIte,
        heig0, heig1] <;>
      · ring_nf; linarith [hs2]
  exact ⟨X, Q, rfl, hX_mem, heig0, heig1, hasFDerivAt_symmEigAsc hX_mem Q hQ_fac⟩

/-- Degenerate `Fin 2` witness: the `2 × 2` identity matrix does not lie in
`simpleSpectrumOpens 2` since both ascending eigenvalues equal `1`. -/
theorem not_mem_simpleSpectrumOpens_one_finTwo :
    (⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), IsSelfAdjoint.one _⟩ :
        selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) ∉ simpleSpectrumOpens 2 := by
  intro hmem
  let I : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), IsSelfAdjoint.one _⟩
  let d : Fin 2 → ℝ := fun _ ↦ 1
  have hmono : Monotone d := fun _ _ _ ↦ le_rfl
  have hI_eq : I = selfAdjoint.diagonal d := by
    ext i j
    rw [selfAdjoint.coe_diagonal]
    fin_cases i <;> fin_cases j <;> simp [I, d]
  have heig : symmEigAsc 2 I = WithLp.toLp 2 d := by
    rw [hI_eq]
    exact symmEigAsc_selfAdjoint_diagonal_of_monotone hmono
  have h01 : symmEigAsc 2 I 0 < symmEigAsc 2 I 1 :=
    (mem_simpleSpectrumOpens_iff.mp hmem) (by decide : (0 : Fin 2) < 1)
  have h0 : symmEigAsc 2 I 0 = 1 := by
    simpa [d] using congr_fun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⇑v) heig) 0
  have h1 : symmEigAsc 2 I 1 = 1 := by
    simpa [d] using congr_fun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⇑v) heig) 1
  linarith

end Witnesses

end Matrix
