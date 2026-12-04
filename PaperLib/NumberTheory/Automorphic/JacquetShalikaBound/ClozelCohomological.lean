/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import PaperLib.NumberTheory.Automorphic.JacquetShalikaBound.Summary

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clozel Purity and Hecke-Field Rationality for Regular Algebraic Cuspidal Representations
Formalizes Clozel's purity theorem (`clozel_regularAlgebraic_purity`), CM conjugation rigidity
(`cm_embedding_comp_complexConj`, `cm_conjugate_comp_aut`), Hecke-field rationality,
conjugate-self-duality weight laws, and $C$-algebraic purity-reweighted Jacquet-Shalika Satake
bounds for regular $C$-algebraic cohomological cuspidal automorphic representations of
$\mathrm{GL}_n(\mathbb{A}_E)$ over a CM number field $E$, under standard Lean axioms.
## References
- L. Clozel, *Motifs et formes automorphes*, Perspect. Math., vol. 10, Academic Press, 1990,
  pp. 77–159. MR1044819, Zbl 0705.11029.
- A. Borel and N. R. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*, 2nd ed., AMS, 2000. ISBN 978-0-8218-0851-1, MR1721403, Zbl 0980.22015.
-/

public section
namespace PaperLib.NumberTheory.Automorphic.ClozelCohomological
open Finset NumberField
open scoped TensorProduct Polynomial

/-! ### 1. Harish-Chandra Half-Sum Shift, Dominant Weights, and C-Algebraicity -/
/-- Harish-Chandra half-sum coordinate $\rho_{n, i} = ((n - 1) - 2 i) / 2 \in \mathbb{Q}$. -/
@[expose] def halfRho (n : ℕ) (i : Fin n) : ℚ := (((n : ℤ) - 1 - 2 * (i : ℤ) : ℤ) : ℚ) / 2
/-- Unfolding formula for `halfRho`. -/
theorem halfRho_def (n : ℕ) (i : Fin n) :
    halfRho n i = (((n : ℤ) - 1 - 2 * (i : ℤ) : ℤ) : ℚ) / 2 := rfl
/-- Reversal symmetry $\rho_{n, n - 1 - i} = -\rho_{n, i}$. -/
@[simp] theorem halfRho_rev (n : ℕ) (i : Fin n) : halfRho n (Fin.rev i) = -halfRho n i := by
  have h : ((Fin.rev i : Fin n) : ℤ) = (n : ℤ) - 1 - (i : ℤ) := by simp [Fin.val_rev]; omega
  unfold halfRho; rw [h]; push_cast; ring
/-- The Harish-Chandra $\rho$-shift is strictly decreasing. -/
theorem strictAnti_halfRho (n : ℕ) : StrictAnti (halfRho n) := fun i j hij ↦ by
  unfold halfRho; push_cast; linarith [show ((i : ℕ) : ℚ) < ((j : ℕ) : ℚ) from Nat.cast_lt.mpr hij]
/-- Trace vanishing $\sum_{i=0}^{n-1} \rho_{n, i} = 0$. -/
@[simp] theorem sum_halfRho_eq_zero (n : ℕ) : ∑ i : Fin n, halfRho n i = 0 := by
  have h1 := Fintype.sum_equiv Fin.revPerm (fun i ↦ halfRho n (Fin.rev i)) (halfRho n) fun _ ↦ rfl
  simp_rw [halfRho_rev, Finset.sum_neg_distrib] at h1; linarith
/-- Bridge to `AutomorphicForm.twoRhoWeight`. -/
theorem two_mul_halfRho_sum_eq_twoRhoWeight (n : ℕ) (lam : Fin n → ℕ) :
    ∑ i : Fin n, (2 * halfRho n i) * (lam i : ℚ) = (AutomorphicForm.twoRhoWeight n lam : ℚ) := by
  rw [AutomorphicForm.twoRhoWeight_def]; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by unfold halfRho; push_cast; ring
/-- Cohomological infinitesimal character coordinate $\ell(\mu)_i = \mu_i + \rho_{n, i}$. -/
@[expose] def infCharWeight {n : ℕ} (mu : Fin n → ℤ) (i : Fin n) : ℚ := (mu i : ℚ) + halfRho n i
/-- Unfolding formula for `infCharWeight`. -/
theorem infCharWeight_def {n : ℕ} (mu : Fin n → ℤ) (i : Fin n) :
    infCharWeight mu i = (mu i : ℚ) + halfRho n i := rfl
/-- Dominant highest weights yield strictly decreasing infinitesimal characters. -/
theorem strictAnti_infCharWeight {n : ℕ} {mu : Fin n → ℤ}
    (hdom : AutomorphicForm.IsDominantCoweight n mu) : StrictAnti (infCharWeight mu) :=
  fun _ _ h ↦ by unfold infCharWeight; linarith [Int.cast_le (R := ℚ).mpr (hdom h.le),
    strictAnti_halfRho n h]
/-- Rank-$n$ $C$-algebraicity predicate: $x \in \mathbb{Z} + (n - 1) / 2$. -/
@[expose] def IsCAlgebraicCoord (n : ℕ) (x : ℚ) : Prop :=
  ∃ k : ℤ, x = (k : ℚ) + (((n : ℤ) - 1 : ℤ) : ℚ) / 2
/-- Characterization of `IsCAlgebraicCoord`. -/
theorem isCAlgebraicCoord_iff (n : ℕ) (x : ℚ) :
    IsCAlgebraicCoord n x ↔ ∃ k : ℤ, x = (k : ℚ) + (((n : ℤ) - 1 : ℤ) : ℚ) / 2 := Iff.rfl
/-- Every cohomological infinitesimal character coordinate is $C$-algebraic of rank $n$. -/
theorem isCAlgebraicCoord_infCharWeight {n : ℕ} (mu : Fin n → ℤ) (i : Fin n) :
    IsCAlgebraicCoord n (infCharWeight mu i) :=
  ⟨mu i - (i : ℤ), by unfold infCharWeight halfRho; push_cast; ring⟩
/-- Sum of two $C$-algebraic coordinates of rank $n$ is an integer. -/
theorem isCAlgebraicCoord_add_int {n : ℕ} {x y : ℚ}
    (hx : IsCAlgebraicCoord n x) (hy : IsCAlgebraicCoord n y) : ∃ m : ℤ, x + y = (m : ℚ) :=
  let ⟨k, hk⟩ := hx; let ⟨l, hl⟩ := hy; ⟨k + l + ((n : ℤ) - 1), by rw [hk, hl]; push_cast; ring⟩
/-- Difference of two $C$-algebraic coordinates of rank $n$ is an integer. -/
theorem isCAlgebraicCoord_sub_int {n : ℕ} {x y : ℚ}
    (hx : IsCAlgebraicCoord n x) (hy : IsCAlgebraicCoord n y) : ∃ d : ℤ, x - y = (d : ℚ) :=
  let ⟨k, hk⟩ := hx; let ⟨l, hl⟩ := hy; ⟨k - l, by rw [hk, hl]; push_cast; ring⟩
/-- Dual highest weight $\mu^\vee_i = -\mu_{n - 1 - i}$. -/
@[expose] def dualHighestWeight (n : ℕ) (mu : Fin n → ℤ) (i : Fin n) : ℤ := -mu (Fin.rev i)
/-- Unfolding formula for `dualHighestWeight`. -/
theorem dualHighestWeight_def (n : ℕ) (mu : Fin n → ℤ) (i : Fin n) :
    dualHighestWeight n mu i = -mu (Fin.rev i) := rfl
/-- Duality preserves dominance (`AutomorphicForm.IsDominantCoweight`). -/
theorem isDominantCoweight_dualHighestWeight {n : ℕ} {mu : Fin n → ℤ}
    (hdom : AutomorphicForm.IsDominantCoweight n mu) :
    AutomorphicForm.IsDominantCoweight n (dualHighestWeight n mu) := fun _ _ hij ↦
  Int.neg_le_neg (hdom (Fin.rev_le_rev.mpr hij))
/-- Highest-weight duality is involutive: $(\mu^\vee)^\vee = \mu$. -/
@[simp] theorem dualHighestWeight_involutive (n : ℕ) (mu : Fin n → ℤ) :
    dualHighestWeight n (dualHighestWeight n mu) = mu := funext fun i ↦ by simp [dualHighestWeight]
/-- Infinitesimal character of dual highest weight: $\ell(\mu^\vee)_i = -\ell(\mu)_{n-1-i}$. -/
theorem infCharWeight_dualHighestWeight {n : ℕ} (mu : Fin n → ℤ) (i : Fin n) :
    infCharWeight (dualHighestWeight n mu) i = -infCharWeight mu (Fin.rev i) := by
  unfold infCharWeight dualHighestWeight; rw [halfRho_rev]; push_cast; ring
private lemma strictMono_perm_eq_id {n : ℕ} (τ : Equiv.Perm (Fin n)) (hτ : StrictMono τ) :
    τ = Equiv.refl (Fin n) := by
  have hge : ∀ (τ' : Equiv.Perm (Fin n)), StrictMono τ' → ∀ k (hk : k < n), k ≤ (τ' ⟨k, hk⟩ : ℕ) :=
    fun τ' hτ' k ↦ by
      induction k with
      | zero => exact fun _ ↦ Nat.zero_le _
      | succ k ih =>
        intro hk
        have : (τ' ⟨k, Nat.lt_of_succ_lt hk⟩ : ℕ) < (τ' ⟨k + 1, hk⟩ : ℕ) :=
          hτ' (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
        have := ih (Nat.lt_of_succ_lt hk); omega
  have hinv : StrictMono τ.symm := fun _ _ hab ↦ by
    by_contra hle; exact not_lt.mpr (by simpa using hτ.monotone (not_lt.mp hle)) hab
  ext i; have h2 := hge τ.symm hinv (τ i).val (τ i).isLt
  rw [Equiv.symm_apply_apply] at h2; exact le_antisymm h2 (hge τ hτ i.val i.isLt)
/-- **Order-reversing rigidity**: strictly decreasing $f,g$ with $f(i)+g(\sigma(i))=c$ force rev. -/
theorem perm_eq_rev_of_strictAnti_add_const {n : ℕ} {f g : Fin n → ℚ}
    (hf : StrictAnti f) (hg : StrictAnti g) {σ : Equiv.Perm (Fin n)} {c : ℚ}
    (hsum : ∀ i : Fin n, f i + g (σ i) = c) : ∀ i : Fin n, σ i = Fin.rev i := by
  have hσ : StrictAnti σ := fun i j hij ↦ by
    by_contra hle
    exact not_le.mpr (by linarith [hf hij, hsum i, hsum j]) (hg.antitone (not_lt.mp hle))
  have hid := strictMono_perm_eq_id (σ.trans Fin.revPerm) fun _ _ h ↦ Fin.rev_lt_rev.mpr (hσ h)
  intro i; simpa using congrArg Fin.rev (Equiv.congr_fun hid i : Fin.rev (σ i) = i)

/-! ### 2. CM-Field Complex Conjugation and Dirichlet Unit Weight Rigidity -/
/-- On a CM field $E$, precomposing $\tau$ with `complexConj` equals `conjugate τ`. -/
theorem cm_embedding_comp_complexConj {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (τ : E →+* ℂ) : τ.comp (IsCMField.complexConj E).toRingHom = ComplexEmbedding.conjugate τ := by
  ext x; simp [ComplexEmbedding.conjugate_coe_eq]
/-- On a CM field $E$, every $\sigma : \mathbb{C} \simeq \mathbb{C}$ commutes with `conjugate`. -/
theorem cm_conjugate_comp_aut {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (σ : ℂ ≃+* ℂ) (τ : E →+* ℂ) :
    ComplexEmbedding.conjugate (σ.toRingHom.comp τ) =
      σ.toRingHom.comp (ComplexEmbedding.conjugate τ) := by
  rw [← cm_embedding_comp_complexConj, ← cm_embedding_comp_complexConj, RingHom.comp_assoc]
private lemma real_eq_zero_of_exp_zmul_le {s B : ℝ}
    (hbdd : ∀ k : ℤ, Real.exp ((k : ℝ) * s) ≤ B) : s = 0 := by
  by_contra hs
  have ⟨t, ht, hmbdd⟩ : ∃ t : ℝ, 0 < t ∧ ∀ m : ℕ, Real.exp ((m : ℝ) * t) ≤ B :=
    (lt_or_gt_of_ne (Ne.symm hs)).elim (fun h ↦ ⟨s, h, fun m ↦ by simpa using hbdd (m : ℤ)⟩)
      fun h ↦ ⟨-s, neg_pos.mpr h, fun m ↦ by
        simpa [show ((-(m : ℤ) : ℤ) : ℝ) * s = (m : ℝ) * (-s) by push_cast; ring] using
          hbdd (-(m : ℤ))⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (B / t)
  linarith [Real.add_one_le_exp ((m : ℝ) * t), hmbdd m, (div_lt_iff₀ ht).mp hm]
private lemma log_orthog_eq_base {K : Type*} [Field K] [NumberField K] (c : InfinitePlace K → ℝ)
    (horth : ∀ u : (𝓞 K)ˣ, ∑ v : InfinitePlace K, c v * ((v.mult : ℝ) * Real.log (v (u : K))) = 0)
    (v : InfinitePlace K) : c v = c (NumberField.Units.dirichletUnitTheorem.w₀ (K := K)) := by
  classical
  let w0 : InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀ (K := K)
  by_cases hv : v = w0
  · exact congrArg c hv
  · let L : NumberField.Units.dirichletUnitTheorem.logSpace K →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ ∑ w : {w : InfinitePlace K // w ≠ w0}, (c w.1 - c w0) * f w
        map_add' := fun _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    have htop : Submodule.span ℝ (NumberField.Units.unitLattice K : Set _) ≤ LinearMap.ker L :=
      Submodule.span_le.mpr fun g ⟨u_add, _, hg⟩ ↦ LinearMap.mem_ker.mpr <| by
        subst hg; let u : (𝓞 K)ˣ := Additive.toMul u_add
        have hsum0 := NumberField.Units.dirichletUnitTheorem.sum_logEmbedding_component (K := K) u
        have hw0 : (w0.mult : ℝ) * Real.log (w0 (u : K)) = -∑ w : {w : InfinitePlace K // w ≠ w0},
            NumberField.Units.logEmbedding K (Additive.ofMul u) w := by linarith
        change L (NumberField.Units.logEmbedding K (Additive.ofMul u)) = 0
        rw [← horth u, Fintype.sum_eq_add_sum_subtype_ne _ w0, hw0]
        dsimp only [L]; simp only [LinearMap.coe_mk, AddHom.coe_mk, sub_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, NumberField.Units.dirichletUnitTheorem.logEmbedding_component]; ring
    rw [NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top] at htop
    have hzero : L (Pi.single ⟨v, hv⟩ (1 : ℝ)) = 0 := LinearMap.mem_ker.mp (htop Submodule.mem_top)
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hzero; linarith
/-- **Dirichlet Unit Weight Rigidity**: unit-bounded archimedean weight $c(v)$ is constant. -/
theorem dirichlet_unit_bounded_weight_const {K : Type*} [Field K] [NumberField K]
    (c : InfinitePlace K → ℝ)
    (hbdd : ∃ B : ℝ, ∀ u : (𝓞 K)ˣ, ∏ v : InfinitePlace K, (v (u : K)) ^ (c v * (v.mult : ℝ)) ≤ B)
    (v₁ v₂ : InfinitePlace K) : c v₁ = c v₂ := by
  classical
  rcases hbdd with ⟨B, hB⟩
  have horth : ∀ u : (𝓞 K)ˣ,
      ∑ v : InfinitePlace K, c v * ((v.mult : ℝ) * Real.log (v (u : K))) = 0 := fun u ↦
    real_eq_zero_of_exp_zmul_le (B := B) fun k ↦ by
      rw [Finset.mul_sum, Real.exp_sum]
      simpa only [← fun v : InfinitePlace K ↦ show (v ((u ^ k : (𝓞 K)ˣ) : K)) ^
        (c v * (v.mult : ℝ)) = Real.exp ((k : ℝ) * (c v * ((v.mult : ℝ) * Real.log (v (u : K))))) by
          rw [Real.rpow_def_of_pos (NumberField.Units.pos_at_place (u ^ k) v)]; congr 1
          rw [show algebraMap (𝓞 K) K ↑(u ^ k) = (algebraMap (𝓞 K) K ↑u) ^ k by
            change ((Units.map (algebraMap (𝓞 K) K).toMonoidHom (u ^ k) : Kˣ) : K) = _
            rw [map_zpow, Units.val_zpow_eq_zpow_val]; rfl, map_zpow₀, Real.log_zpow]; ring] using
        hB (u ^ k)
  exact (log_orthog_eq_base c horth v₁).trans (log_orthog_eq_base c horth v₂).symm
private lemma cm_place_mult_eq_two {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (v : InfinitePlace E) : (v.mult : ℝ) = 2 := by
  simp [InfinitePlace.mult, InfinitePlace.not_isReal_iff_isComplex.mpr
    (InfinitePlace.isComplex_iff.mpr (IsTotallyComplex.complexEmbedding_not_isReal v.embedding))]
/-- **CM Central-Weight Constancy**: unit-bounded $W(v)$ on a CM field $E$ is constant. -/
theorem cm_place_centralWeight_const {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (W : InfinitePlace E → ℝ)
    (hbdd : ∃ B : ℝ, ∀ u : (𝓞 E)ˣ, ∏ v : InfinitePlace E, (v (u : E)) ^ (W v) ≤ B)
    (v₁ v₂ : InfinitePlace E) : W v₁ = W v₂ := by
  rcases hbdd with ⟨B, hB⟩
  linarith [dirichlet_unit_bounded_weight_const (fun v ↦ W v / 2)
    ⟨B, fun u ↦ by convert hB u using 2 with v; rw [cm_place_mult_eq_two v]; ring_nf⟩ v₁ v₂]

/-! ### 3. Regular C-Algebraic Cohomological Representations and Clozel Purity -/
/-- Archimedean data of a regular $C$-algebraic cohomological cuspidal rep of $\mathrm{GL}_n$. -/
structure CohomologicalArchParams (E : Type*) [Field E] [NumberField E] [IsTotallyComplex E]
    (n : ℕ) where
  /-- Dominant algebraic highest weights $\mu_\tau : \mathrm{Fin}\,n \to \mathbb{Z}$. -/
  mu : (E →+* ℂ) → Fin n → ℤ
  /-- Dominance of $\mu_\tau$ at every complex embedding. -/
  muDominant : ∀ τ : E →+* ℂ, AutomorphicForm.IsDominantCoweight n (mu τ)
  /-- Holomorphic Weil exponents $p_{\tau, i} \in \mathbb{Q}$. -/
  pExp : (E →+* ℂ) → Fin n → ℚ
  /-- Antiholomorphic Weil exponents $q_{\tau, i} \in \mathbb{Q}$. -/
  qExp : (E →+* ℂ) → Fin n → ℚ
  /-- Cohomological infinitesimal character match: $p_\tau$ permutes $\ell(\mu_\tau)$. -/
  cohomMatch : ∀ τ : E →+* ℂ, ∃ σ : Equiv.Perm (Fin n),
    ∀ i : Fin n, pExp τ i = infCharWeight (mu τ) (σ i)
  /-- Complex conjugation symmetry: $q_{\tau, i} = p_{\bar{\tau}, i}$. -/
  conjSwap : ∀ (τ : E →+* ℂ) (i : Fin n), qExp τ i = pExp (ComplexEmbedding.conjugate τ) i
  /-- Automorphic central-character modulus boundedness on global units $\mathcal{O}_E^\times$. -/
  centralUnitBdd : ∃ B : ℝ, ∀ u : (𝓞 E)ˣ,
    ∏ v : InfinitePlace E,
      (v (u : E)) ^ (∑ i : Fin n, ((pExp v.embedding i + qExp v.embedding i : ℚ) : ℝ)) ≤ B
  /-- Hermitian self-duality of the unitary central-character twist $\Pi_\tau^0$. -/
  unitaryHermitian : ∀ τ : E →+* ℂ, ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
    pExp τ (π i) + qExp τ i = (∑ j : Fin n, (pExp τ j + qExp τ j)) / (n : ℚ) ∧
      qExp τ (π i) + pExp τ i = (∑ j : Fin n, (pExp τ j + qExp τ j)) / (n : ℚ)
  /-- Strict archimedean Jacquet-Shalika cuspidal strip bound: $|w_\tau(i) - t_\tau| < 1$. -/
  cuspidalStrip : ∀ (τ : E →+* ℂ) (i : Fin n),
    |(pExp τ i + qExp τ i) - (∑ j : Fin n, (pExp τ j + qExp τ j)) / (n : ℚ)| < 1
section
variable {E : Type*} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
/-- Local archimedean weight $w_\tau(i) = p_{\tau, i} + q_{\tau, i}$. -/
@[expose] def CohomologicalArchParams.weightAt (D : CohomologicalArchParams E n) (τ : E →+* ℂ)
    (i : Fin n) : ℚ := D.pExp τ i + D.qExp τ i
/-- Unfolding formula for `CohomologicalArchParams.weightAt`. -/
theorem CohomologicalArchParams.weightAt_def (D : CohomologicalArchParams E n) (τ : E →+* ℂ)
    (i : Fin n) : D.weightAt τ i = D.pExp τ i + D.qExp τ i := rfl
/-- Central archimedean weight $W(\tau) = \sum_{i=0}^{n-1} w_\tau(i)$. -/
@[expose] def CohomologicalArchParams.centralWeight (D : CohomologicalArchParams E n)
    (τ : E →+* ℂ) : ℚ := ∑ i : Fin n, D.weightAt τ i
/-- Unfolding formula for `CohomologicalArchParams.centralWeight`. -/
theorem CohomologicalArchParams.centralWeight_def (D : CohomologicalArchParams E n) (τ : E →+* ℂ) :
    D.centralWeight τ = ∑ i : Fin n, D.weightAt τ i := rfl
/-- Average archimedean weight $t_\tau = W(\tau) / n$. -/
@[expose] def CohomologicalArchParams.avgWeight (D : CohomologicalArchParams E n)
    (τ : E →+* ℂ) : ℚ := D.centralWeight τ / (n : ℚ)
/-- Unfolding formula for `CohomologicalArchParams.avgWeight`. -/
theorem CohomologicalArchParams.avgWeight_def (D : CohomologicalArchParams E n) (τ : E →+* ℂ) :
    D.avgWeight τ = D.centralWeight τ / (n : ℚ) := rfl
/-- Archimedean purity predicate of integer weight $w$: $w_\tau(i) = w$ for all $\tau$ and $i$. -/
@[expose] def CohomologicalArchParams.IsPureOfWeight (D : CohomologicalArchParams E n)
    (w : ℤ) : Prop := ∀ (τ : E →+* ℂ) (i : Fin n), D.weightAt τ i = (w : ℚ)
/-- Characterization of `CohomologicalArchParams.IsPureOfWeight`. -/
theorem CohomologicalArchParams.isPureOfWeight_iff (D : CohomologicalArchParams E n) (w : ℤ) :
    D.IsPureOfWeight w ↔ ∀ (τ : E →+* ℂ) (i : Fin n), D.weightAt τ i = (w : ℚ) := Iff.rfl
private lemma CohomologicalArchParams.pExp_isCAlgebraic (D : CohomologicalArchParams E n)
    (τ : E →+* ℂ) (i : Fin n) : IsCAlgebraicCoord n (D.pExp τ i) :=
  let ⟨σ, hσ⟩ := D.cohomMatch τ; hσ i ▸ isCAlgebraicCoord_infCharWeight (D.mu τ) (σ i)
/-- Every local archimedean weight $w_\tau(i) = p_{\tau, i} + q_{\tau, i}$ is an integer. -/
theorem CohomologicalArchParams.weightAt_int (D : CohomologicalArchParams E n)
    (τ : E →+* ℂ) (i : Fin n) : ∃ m : ℤ, D.weightAt τ i = (m : ℚ) := by
  unfold CohomologicalArchParams.weightAt; rw [D.conjSwap τ i]
  exact isCAlgebraicCoord_add_int (D.pExp_isCAlgebraic τ i)
    (D.pExp_isCAlgebraic (ComplexEmbedding.conjugate τ) i)
/-- **Local Clozel Purity**: $p_{\tau, i} + q_{\tau, i} = t_\tau$ for all $\tau$ and $i$. -/
theorem CohomologicalArchParams.weightAt_eq_avgWeight (D : CohomologicalArchParams E n)
    (τ : E →+* ℂ) (i : Fin n) : D.weightAt τ i = D.avgWeight τ := by
  rcases D.unitaryHermitian τ with ⟨π, hπ⟩
  have hdiff : D.weightAt τ i - D.avgWeight τ = D.pExp τ i - D.pExp τ (π i) := by
    have hp : D.pExp τ (π i) + D.qExp τ i = D.avgWeight τ := (hπ i).1
    unfold CohomologicalArchParams.weightAt; linarith
  obtain ⟨d, hd⟩ := isCAlgebraicCoord_sub_int (D.pExp_isCAlgebraic τ i)
    (D.pExp_isCAlgebraic τ (π i))
  have h1 := abs_lt.mp (show |(d : ℚ)| < 1 by rw [← hd, ← hdiff]; exact D.cuspidalStrip τ i)
  have : (-1 : ℤ) < d := by exact_mod_cast h1.1
  have : d < (1 : ℤ) := by exact_mod_cast h1.2
  linarith [show D.weightAt τ i - D.avgWeight τ = 0 by rw [hdiff, hd, show d = 0 by omega]; simp]
private lemma CohomologicalArchParams.highestWeight_purity_at (D : CohomologicalArchParams E n)
    {τ : E →+* ℂ} {w : ℤ} (hτ : ∀ i : Fin n, D.weightAt τ i = (w : ℚ)) (i : Fin n) :
    D.mu τ i + D.mu (ComplexEmbedding.conjugate τ) (Fin.rev i) = w := by
  rcases D.cohomMatch τ with ⟨σ₁, hσ₁⟩
  rcases D.cohomMatch (ComplexEmbedding.conjugate τ) with ⟨σ₂, hσ₂⟩
  have hsum : ∀ j, infCharWeight (D.mu τ) j + infCharWeight (D.mu (ComplexEmbedding.conjugate τ))
      ((σ₁.symm.trans σ₂) j) = (w : ℚ) := fun j ↦ by
    have h1 := hτ (σ₁.symm j); unfold CohomologicalArchParams.weightAt at h1
    rwa [hσ₁, D.conjSwap, hσ₂, Equiv.apply_symm_apply] at h1
  have hi := hsum i
  rw [perm_eq_rev_of_strictAnti_add_const (strictAnti_infCharWeight (D.muDominant τ))
    (strictAnti_infCharWeight (D.muDominant (ComplexEmbedding.conjugate τ))) hsum i] at hi
  unfold infCharWeight at hi; rw [halfRho_rev] at hi
  exact_mod_cast (show ((D.mu τ i + D.mu (ComplexEmbedding.conjugate τ) (Fin.rev i) : ℤ) : ℚ) =
    (w : ℚ) by push_cast; linarith)
/-- **Cohomological Highest-Weight Purity**: $\mu_{\tau, i} + \mu_{\bar{\tau}, n - 1 - i} = w$. -/
theorem CohomologicalArchParams.highestWeight_purity (D : CohomologicalArchParams E n) {w : ℤ}
    (hpure : D.IsPureOfWeight w) (τ : E →+* ℂ) (i : Fin n) :
    D.mu τ i + D.mu (ComplexEmbedding.conjugate τ) (Fin.rev i) = w :=
  D.highestWeight_purity_at (hpure τ) i
end
section
variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
/-- **Global Central-Weight Constancy**: over a CM field $E$, $W(\tau)$ is constant in $\tau$. -/
theorem CohomologicalArchParams.centralWeight_const (D : CohomologicalArchParams E n)
    (τ₁ τ₂ : E →+* ℂ) : D.centralWeight τ₁ = D.centralWeight τ₂ := by
  have hconj : ∀ τ, D.centralWeight (ComplexEmbedding.conjugate τ) = D.centralWeight τ := fun τ ↦
    Finset.sum_congr rfl fun i _ ↦ by
      unfold CohomologicalArchParams.weightAt
      rw [D.conjSwap, D.conjSwap, ComplexEmbedding.involutive_conjugate E τ, add_comm]
  have hplace := cm_place_centralWeight_const (E := E) (fun v ↦ (D.centralWeight v.embedding : ℝ))
    (let ⟨B, hB⟩ := D.centralUnitBdd; ⟨B, fun u ↦ by
      convert hB u using 2 with v
      simp [CohomologicalArchParams.centralWeight, CohomologicalArchParams.weightAt]⟩)
  have hmk : ∀ τ, D.centralWeight τ = D.centralWeight (InfinitePlace.mk τ).embedding := fun τ ↦ by
    rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk τ)) with h | h
    · rw [h]
    · conv_lhs => rw [← h]; exact hconj _
  rw [hmk τ₁, hmk τ₂]; exact_mod_cast hplace (InfinitePlace.mk τ₁) (InfinitePlace.mk τ₂)
/-- **Clozel's Purity Lemma** (Clozel 1990, Lem. 4.9): unique global integer purity weight $w$. -/
theorem CohomologicalArchParams.exists_unique_purityWeight (hn : 1 ≤ n)
    (D : CohomologicalArchParams E n) : ∃! w : ℤ, D.IsPureOfWeight w := by
  let τ₀ : E →+* ℂ := Classical.choice inferInstance
  obtain ⟨w, hw⟩ := D.weightAt_int τ₀ ⟨0, hn⟩
  refine ⟨w, fun τ i ↦ ?_, fun w' hw' ↦ by exact_mod_cast (hw' τ₀ ⟨0, hn⟩).symm.trans hw⟩
  rw [D.weightAt_eq_avgWeight τ i, CohomologicalArchParams.avgWeight, D.centralWeight_const τ τ₀,
    ← CohomologicalArchParams.avgWeight, ← D.weightAt_eq_avgWeight τ₀ ⟨0, hn⟩, hw]
/-- **Galois-Twist Purity Invariance**: twisting $\mu$ by $\sigma : \mathbb{C}\simeq\mathbb{C}$
preserves $w$. -/
theorem CohomologicalArchParams.galoisTwist_highestWeight_purity (D : CohomologicalArchParams E n)
    {w : ℤ} (hpure : D.IsPureOfWeight w) (σ : ℂ ≃+* ℂ) (τ : E →+* ℂ) (i : Fin n) :
    D.mu (σ.symm.toRingHom.comp τ) i +
      D.mu (σ.symm.toRingHom.comp (ComplexEmbedding.conjugate τ)) (Fin.rev i) = w := by
  rw [← cm_conjugate_comp_aut σ.symm τ]
  exact D.highestWeight_purity hpure (σ.symm.toRingHom.comp τ) i
end

/-! ### 4. Rational Cohomology, Hecke Eigenvalue Field Q(Pi_f), and Integrality -/
section RationalCohomologyHecke
/-- Commuting $\mathbb{Q}$-Hecke operators on $H$ with a nonzero complex eigenvector. -/
structure RationalHeckeEigenmode (H : Type*) [AddCommGroup H] [Module ℚ H] (I : Type*) where
  /-- Rational Hecke operators $T(i) \in \mathrm{End}_{\mathbb{Q}}(H)$. -/
  heckeOp : I → Module.End ℚ H
  /-- Pairwise commutativity of the rational Hecke operators. -/
  heckeOpComm : ∀ i j : I, Commute (heckeOp i) (heckeOp j)
  /-- Complex Hecke eigencharacter $\lambda : I \to \mathbb{C}$. -/
  eigenval : I → ℂ
  /-- Simultaneous complex eigenvector in $\mathbb{C} \otimes_{\mathbb{Q}} H$. -/
  eigenvec : ℂ ⊗[ℚ] H
  /-- Non-vanishing of the simultaneous eigenvector. -/
  eigenvecNeZero : eigenvec ≠ 0
  /-- Simultaneous eigenvector equation $(1 \otimes T(i))(v) = \lambda(i) v$. -/
  isEigenvec : ∀ i : I, LinearMap.baseChange ℂ (heckeOp i) eigenvec = eigenval i • eigenvec
variable {H : Type*} [AddCommGroup H] [Module ℚ H] {I : Type*}
/-- Rational Hecke algebra $\mathcal{H}_{\mathbb{Q}} = \mathbb{Q}[T(i) : i \in I]$. -/
@[expose] def RationalHeckeEigenmode.heckeAlgebra (M : RationalHeckeEigenmode H I) :
    Subalgebra ℚ (Module.End ℚ H) := Algebra.adjoin ℚ (Set.range M.heckeOp)
/-- Hecke eigenvalue field $\mathbb{Q}(\Pi_f) = \mathbb{Q}(\{\lambda(i) : i \in I\})$. -/
@[expose] noncomputable def RationalHeckeEigenmode.heckeEigenvalueField
    (M : RationalHeckeEigenmode H I) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range M.eigenval)
private lemma baseChange_algebraMap_rat (q : ℚ) :
    LinearMap.baseChange ℂ (algebraMap ℚ (Module.End ℚ H) q) =
      (q : ℂ) • (LinearMap.id : ℂ ⊗[ℚ] H →ₗ[ℂ] ℂ ⊗[ℚ] H) := by
  ext x; simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
private lemma baseChange_aeval {R M : Type*} [CommRing R] [Algebra R ℂ] [AddCommGroup M]
    [Module R M] {T : Module.End R M} {v : ℂ ⊗[R] M} {c : ℂ}
    (heig : LinearMap.baseChange ℂ T v = c • v) (P : R[X]) :
    LinearMap.baseChange ℂ (Polynomial.aeval T P) v = Polynomial.aeval c P • v := by
  induction P using Polynomial.induction_on' with
  | add _ _ hp hq =>
    simp only [map_add, LinearMap.baseChange_add, LinearMap.add_apply, hp, hq, add_smul]
  | monomial k a =>
    have hpow : ∀ m : ℕ, LinearMap.baseChange ℂ (T ^ m) v = c ^ m • v := fun m ↦ by
      induction m with
      | zero => simp
      | succ m hm =>
        rw [pow_succ, Module.End.mul_eq_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
          heig, map_smul, hm, smul_smul, mul_comm c, ← pow_succ]
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.baseChange_smul, LinearMap.smul_apply, hpow k, Polynomial.aeval_monomial,
      ← algebraMap_smul ℂ a (c ^ k • v), smul_smul]
private lemma RationalHeckeEigenmode.exists_eigenScalar (M : RationalHeckeEigenmode H I)
    (A : M.heckeAlgebra) : ∃ c : ℂ, LinearMap.baseChange ℂ A.1 M.eigenvec = c • M.eigenvec :=
  (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact ⟨M.eigenval i, M.isEigenvec i⟩) :
    M.heckeAlgebra ≤
      { carrier := {f | ∃ c : ℂ, LinearMap.baseChange ℂ f M.eigenvec = c • M.eigenvec}
        mul_mem' := fun ⟨cf, hcf⟩ ⟨cg, hcg⟩ ↦ ⟨cf * cg, by
          rw [Module.End.mul_eq_comp, LinearMap.baseChange_comp, LinearMap.comp_apply, hcg,
            map_smul, hcf, smul_smul, mul_comm]⟩
        one_mem' := ⟨1, by simp⟩, zero_mem' := ⟨0, by simp⟩
        add_mem' := fun ⟨cf, hcf⟩ ⟨cg, hcg⟩ ↦ ⟨cf + cg, by
          rw [LinearMap.baseChange_add, LinearMap.add_apply, hcf, hcg, add_smul]⟩
        algebraMap_mem' := fun q ↦ ⟨(q : ℂ), by rw [baseChange_algebraMap_rat]; simp⟩ }) A.2
/-- Eigencharacter $\theta_M : \mathcal{H}_{\mathbb{Q}} \to \mathbb{C}$ on `heckeAlgebra`. -/
@[expose] noncomputable def RationalHeckeEigenmode.heckeEigenCharacter
    (M : RationalHeckeEigenmode H I) : M.heckeAlgebra →ₐ[ℚ] ℂ :=
  let θ : M.heckeAlgebra → ℂ := fun A ↦
    (show ∃ c : ℂ, LinearMap.baseChange ℂ A.1 M.eigenvec = c • M.eigenvec by
      exact M.exists_eigenScalar A).choose
  have hθ : ∀ A, LinearMap.baseChange ℂ A.1 M.eigenvec = θ A • M.eigenvec :=
    fun A ↦ by exact (M.exists_eigenScalar A).choose_spec
  have huniq : ∀ {A : M.heckeAlgebra} {c : ℂ},
      LinearMap.baseChange ℂ A.1 M.eigenvec = c • M.eigenvec → θ A = c := fun {A c} hc ↦ by
    exact (smul_eq_zero.mp (show (θ A - c) • M.eigenvec = 0 by
      rw [sub_smul, ← hθ A, ← hc, sub_self])).elim sub_eq_zero.mp (absurd · M.eigenvecNeZero)
  { toFun := θ, map_one' := by exact huniq (by simp), map_zero' := by exact huniq (by simp)
    map_mul' := fun A B ↦ by exact huniq (by
      change LinearMap.baseChange ℂ (A.1 * B.1) M.eigenvec = _
      rw [Module.End.mul_eq_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
        hθ B, map_smul, hθ A, smul_smul, mul_comm])
    map_add' := fun A B ↦ by exact huniq (by
      change LinearMap.baseChange ℂ (A.1 + B.1) M.eigenvec = _
      rw [LinearMap.baseChange_add, LinearMap.add_apply, hθ A, hθ B, add_smul])
    commutes' := fun q ↦ by exact huniq (by
      change LinearMap.baseChange ℂ (algebraMap ℚ (Module.End ℚ H) q) M.eigenvec = (q : ℂ) • _
      rw [baseChange_algebraMap_rat, LinearMap.smul_apply, LinearMap.id_apply]) }
/-- Defining eigenvector property of `heckeEigenCharacter`: $(1 \otimes A)(v) = \theta_M(A) v$. -/
theorem RationalHeckeEigenmode.heckeEigenCharacter_spec (M : RationalHeckeEigenmode H I)
    (A : M.heckeAlgebra) :
    LinearMap.baseChange ℂ A.1 M.eigenvec = M.heckeEigenCharacter A • M.eigenvec :=
  (M.exists_eigenScalar A).choose_spec
private lemma RationalHeckeEigenmode.finiteDimensional_heckeEigenCharacter_range
    (M : RationalHeckeEigenmode H I) : FiniteDimensional ℚ M.heckeEigenCharacter.range := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ H; let bC := b.baseChange ℂ; let c := bC.repr M.eigenvec
  obtain ⟨α₀, hα₀_mem⟩ := Finsupp.support_nonempty_iff.mpr fun h ↦
    M.eigenvecNeZero (bC.repr.injective (h.trans (map_zero _).symm))
  have hα₀ : c α₀ ≠ 0 := Finsupp.mem_support_iff.mp hα₀_mem
  let Cv : Submodule ℚ ℂ := Submodule.span ℚ (c.support.image c : Set ℂ)
  have : FiniteDimensional ℚ Cv := FiniteDimensional.span_of_finite ℚ (Finset.finite_toSet _)
  have hrepr_tmul : ∀ (h : H) (α : Module.Basis.ofVectorSpaceIndex ℚ H),
      bC.coord α ((1 : ℂ) ⊗ₜ[ℚ] h) = (b.repr h α : ℂ) := fun h α ↦ by
    rw [show (1 : ℂ) ⊗ₜ[ℚ] h = ∑ γ ∈ (b.repr h).support, ((b.repr h γ : ℚ) : ℂ) • bC γ by
        conv_lhs => rw [← b.linearCombination_repr h, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [TensorProduct.tmul_sum]; exact Finset.sum_congr rfl fun γ _ ↦ by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
            Module.Basis.baseChange_apply, eq_ratCast]; simp [TensorProduct.smul_tmul'], map_sum]
    simp only [bC.coord_apply, map_smul, bC.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    by_cases h0 : b.repr h α = 0 <;> simp [h0]
  have hmem : ∀ A : M.heckeAlgebra, M.heckeEigenCharacter A * c α₀ ∈ Cv := fun A ↦ by
    rw [show M.heckeEigenCharacter A * c α₀ = ∑ β ∈ c.support, (b.repr (A.1 (b β)) α₀ : ℚ) • c β by
      rw [show M.heckeEigenCharacter A * c α₀ = bC.coord α₀ (LinearMap.baseChange ℂ A.1 M.eigenvec)
        by rw [M.heckeEigenCharacter_spec A, map_smul, smul_eq_mul, bC.coord_apply],
        show M.eigenvec = ∑ β ∈ c.support, c β • ((1 : ℂ) ⊗ₜ[ℚ] b β) by
          conv_lhs => rw [← bC.linearCombination_repr M.eigenvec, Finsupp.linearCombination_apply,
            Finsupp.sum]
          exact Finset.sum_congr rfl fun β _ ↦ by rw [Module.Basis.baseChange_apply],
        map_sum, map_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by
        rw [map_smul, LinearMap.baseChange_tmul, map_smul, smul_eq_mul,
          hrepr_tmul (A.1 (b β)) α₀, mul_comm, Rat.smul_def]]
    exact Submodule.sum_mem Cv fun β hβ ↦ Submodule.smul_mem Cv _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem c hβ)))
  exact Module.Finite.of_injective
    ({ toFun := fun x : M.heckeEigenCharacter.range ↦
         ⟨x.1 * c α₀, by rcases x.2 with ⟨A, hA⟩; rw [← hA]; exact hmem A⟩
       map_add' := fun x y ↦ Subtype.ext (add_mul x.1 y.1 (c α₀))
       map_smul' := fun _ _ ↦ Subtype.ext (by simp [Algebra.smul_def, mul_assoc]) } :
      M.heckeEigenCharacter.range →ₗ[ℚ] Cv)
    fun _ _ h ↦ Subtype.ext (mul_right_cancel₀ hα₀ (congrArg Subtype.val h))
/-- Evaluation of `heckeEigenCharacter` on a generator $T(i)$ recovers $\lambda(i)$. -/
theorem RationalHeckeEigenmode.heckeEigenCharacter_apply_heckeOp (M : RationalHeckeEigenmode H I)
    (i : I) : M.heckeEigenCharacter
      ⟨M.heckeOp i, Algebra.subset_adjoin (R := ℚ) (s := Set.range M.heckeOp) ⟨i, rfl⟩⟩ =
      M.eigenval i :=
  (smul_eq_zero.mp (show (M.heckeEigenCharacter ⟨M.heckeOp i, _⟩ - M.eigenval i) • M.eigenvec = 0
    by rw [sub_smul, ← M.heckeEigenCharacter_spec, ← M.isEigenvec i, sub_self])).elim
    sub_eq_zero.mp (absurd · M.eigenvecNeZero)
/-- **Algebraicity of Hecke Eigenvalues**: every $\lambda(i)$ is algebraic over $\mathbb{Q}$. -/
theorem RationalHeckeEigenmode.eigenval_isAlgebraic (M : RationalHeckeEigenmode H I) (i : I) :
    IsAlgebraic ℚ (M.eigenval i) :=
  have := M.finiteDimensional_heckeEigenCharacter_range
  ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨M.eigenval i, ⟨⟨M.heckeOp i,
    Algebra.subset_adjoin (R := ℚ) (s := Set.range M.heckeOp) ⟨i, rfl⟩⟩,
    M.heckeEigenCharacter_apply_heckeOp i⟩⟩ : M.heckeEigenCharacter.range)).map
    M.heckeEigenCharacter.range.val).isAlgebraic
/-- Exact identification $\mathbb{Q}(\Pi_f) = \mathrm{range}(\theta_M)$. -/
theorem RationalHeckeEigenmode.heckeEigenvalueField_eq_range (M : RationalHeckeEigenmode H I) :
    (M.heckeEigenvalueField : Set ℂ) = Set.range M.heckeEigenCharacter := by
  have := M.finiteDimensional_heckeEigenCharacter_range
  have hgen : ∀ i, M.eigenval i ∈ M.heckeEigenCharacter.range := fun i ↦
    ⟨⟨M.heckeOp i, Algebra.subset_adjoin (R := ℚ) (s := Set.range M.heckeOp) ⟨i, rfl⟩⟩,
      M.heckeEigenCharacter_apply_heckeOp i⟩
  have hrange_eq : M.heckeEigenCharacter.range = Algebra.adjoin ℚ (Set.range M.eigenval) := by
    refine le_antisymm ?_ (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hgen i))
    have hle : M.heckeAlgebra ≤ ((Algebra.adjoin ℚ (Set.range M.eigenval)).comap
        M.heckeEigenCharacter).map M.heckeAlgebra.val := Algebra.adjoin_le fun _ ⟨i, hi⟩ ↦ by
      subst hi; refine ⟨⟨M.heckeOp i, Algebra.subset_adjoin (R := ℚ) ⟨i, rfl⟩⟩, ?_, rfl⟩
      change M.heckeEigenCharacter _ ∈ Algebra.adjoin ℚ (Set.range M.eigenval)
      rw [M.heckeEigenCharacter_apply_heckeOp i]
      exact Algebra.subset_adjoin (R := ℚ) (s := Set.range M.eigenval) ⟨i, rfl⟩
    rintro _ ⟨A, rfl⟩; rcases hle A.2 with ⟨B, hBT, hBA⟩; exact (Subtype.ext hBA : B = A) ▸ hBT
  let K : IntermediateField ℚ ℂ :=
    { M.heckeEigenCharacter.range with
      inv_mem' := fun x hx ↦
        if hx0 : x = 0 then by rw [hx0, inv_zero]; exact zero_mem M.heckeEigenCharacter.range
        else by
          obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp (show Function.Injective
            (LinearMap.mulLeft ℚ (⟨x, hx⟩ : M.heckeEigenCharacter.range)) from fun _ _ h ↦
              Subtype.ext (mul_left_cancel₀ hx0 (congrArg Subtype.val h)))) 1
          rw [← eq_inv_of_mul_eq_one_right (congrArg Subtype.val hy)]; exact y.2 }
  rw [show M.heckeEigenvalueField = K from le_antisymm
    (IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hgen i))
    (fun _ hx ↦ (Algebra.adjoin_le (IntermediateField.subset_adjoin ℚ _) :
      Algebra.adjoin ℚ (Set.range M.eigenval) ≤ M.heckeEigenvalueField.toSubalgebra)
      (hrange_eq ▸ hx))]; rfl
/-- **Finite-Dimensionality of $\mathbb{Q}(\Pi_f)$** over $\mathbb{Q}$. -/
theorem RationalHeckeEigenmode.heckeEigenvalueField_finiteDimensional
    (M : RationalHeckeEigenmode H I) : FiniteDimensional ℚ M.heckeEigenvalueField :=
  have := M.finiteDimensional_heckeEigenCharacter_range
  Module.Finite.equiv (LinearEquiv.ofEq M.heckeEigenvalueField.toSubalgebra.toSubmodule
    M.heckeEigenCharacter.range.toSubmodule (SetLike.ext' M.heckeEigenvalueField_eq_range)).symm
/-- **Number-Field Rationality of $\mathbb{Q}(\Pi_f)$** (Clozel 1990, Thm. 3.13). -/
theorem RationalHeckeEigenmode.heckeEigenvalueField_numberField (M : RationalHeckeEigenmode H I) :
    NumberField M.heckeEigenvalueField :=
  have := M.heckeEigenvalueField_finiteDimensional; ⟨⟩
/-- **Sharp Linear Degree Bound**: $[\mathbb{Q}(\Pi_f) : \mathbb{Q}] \le \dim_{\mathbb{Q}} H$. -/
theorem RationalHeckeEigenmode.heckeEigenvalueField_finrank_le [FiniteDimensional ℚ H]
    (M : RationalHeckeEigenmode H I) :
    Module.finrank ℚ M.heckeEigenvalueField ≤ Module.finrank ℚ H := by
  classical
  have : FiniteDimensional ℚ M.heckeAlgebra :=
    Submodule.finiteDimensional_of_le (le_top : M.heckeAlgebra.toSubmodule ≤ ⊤)
  let m : Submodule ℚ M.heckeAlgebra := LinearMap.ker M.heckeEigenCharacter.toLinearMap
  have : Module.Free ℚ m := Module.Free.of_divisionRing ℚ m
  let bm := Module.finBasis ℚ m; let r := Module.finrank ℚ m
  let Ψ : H →ₗ[ℚ] (Fin r → H) := LinearMap.pi fun j ↦ (bm j).1.1
  have hΨ_not_inj : ¬ Function.Injective Ψ := fun hinj ↦ by
    obtain ⟨g, hg⟩ := Ψ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
    let term : Fin r → Module.End ℚ H :=
      fun j ↦ (g.comp (LinearMap.single ℚ (fun _ : Fin r ↦ H) j)).comp (bm j).1.1
    have hsum_id : (LinearMap.id : Module.End ℚ H) = ∑ j : Fin r, term j := by
      ext x; rw [← LinearMap.congr_fun hg x, LinearMap.comp_apply,
        show Ψ x = ∑ j : Fin r, Pi.single j ((bm j).1.1 x) by
          ext k; simp [Ψ, Finset.sum_apply, Pi.single_apply], map_sum g]
      simp [term, LinearMap.sum_apply]
    have hbc := congrArg (fun f : Module.End ℚ H ↦ LinearMap.baseChange ℂ f M.eigenvec) hsum_id
    simp only [LinearMap.baseChange_id, LinearMap.id_apply] at hbc
    exact M.eigenvecNeZero (by
      rw [hbc, show LinearMap.baseChange ℂ (∑ j : Fin r, term j) =
        ∑ j : Fin r, LinearMap.baseChange ℂ (term j) from
        map_sum (LinearMap.baseChangeHom ℚ ℂ H H) term Finset.univ, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        dsimp only [term]; rw [LinearMap.baseChange_comp, LinearMap.comp_apply,
          M.heckeEigenCharacter_spec (bm j).1,
          show M.heckeEigenCharacter (bm j).1 = 0 from (bm j).2, zero_smul, map_zero])
  obtain ⟨x₀, hx₀_ker, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hΨ_not_inj (LinearMap.ker_eq_bot.mp hbot))
  have hx₀_ann : ∀ A ∈ m, A.1 x₀ = 0 := fun A hA ↦ by
    have hA_eq : A.1 = ∑ j : Fin r, bm.repr ⟨A, hA⟩ j • (bm j).1.1 := by
      have h := congrArg (M.heckeAlgebra.val.toLinearMap.comp m.subtype) (bm.sum_repr ⟨A, hA⟩).symm
      simpa only [map_sum, map_smul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Subalgebra.coe_val, Submodule.coe_subtype] using h
    rw [hA_eq, LinearMap.sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ by
      have hj0 : (bm j).1.1 x₀ = 0 := congrFun (LinearMap.mem_ker.mp hx₀_ker) j
      rw [LinearMap.smul_apply, hj0, smul_zero]
  let Φ : M.heckeAlgebra →ₗ[ℚ] H :=
    { toFun := fun A ↦ A.1 x₀, map_add' := fun A B ↦ LinearMap.add_apply A.1 B.1 x₀,
      map_smul' := fun q A ↦ LinearMap.smul_apply q A.1 x₀ }
  have hker_eq : LinearMap.ker Φ = m := le_antisymm (fun A hA ↦ by
    by_contra hne0; have hne0' : M.heckeEigenCharacter A ≠ 0 := hne0
    rcases (M.heckeEigenvalueField_eq_range ▸ inv_mem (show M.heckeEigenCharacter A ∈
        M.heckeEigenvalueField by
          change _ ∈ (M.heckeEigenvalueField : Set ℂ)
          rw [M.heckeEigenvalueField_eq_range]; exact ⟨A, rfl⟩) :
        (M.heckeEigenCharacter A)⁻¹ ∈ Set.range M.heckeEigenCharacter) with ⟨B, hB⟩
    have h1 : (1 - B * A).1 x₀ = 0 := hx₀_ann (1 - B * A) (by
      change M.heckeEigenCharacter (1 - B * A) = 0
      rw [map_sub, map_one, map_mul, hB, inv_mul_cancel₀ hne0', sub_self])
    have hBA0 : (B * A).1 x₀ = 0 := by
      change B.1 (A.1 x₀) = 0; rw [show A.1 x₀ = 0 from LinearMap.mem_ker.mp hA, map_zero]
    exact hx₀_ne (by change x₀ - (B * A).1 x₀ = 0 at h1; rwa [hBA0, sub_zero] at h1)) hx₀_ann
  have h1 := LinearMap.finrank_range_add_finrank_ker M.heckeEigenCharacter.toLinearMap
  have h2 := LinearMap.finrank_range_add_finrank_ker Φ; rw [hker_eq] at h2
  have hfin_eq := (LinearEquiv.ofEq M.heckeEigenvalueField.toSubalgebra.toSubmodule
    (LinearMap.range M.heckeEigenCharacter.toLinearMap)
    (SetLike.ext' M.heckeEigenvalueField_eq_range)).finrank_eq
  have := Submodule.finrank_le (LinearMap.range Φ)
  change Module.finrank ℚ _ + Module.finrank ℚ m = _ at h1
  change Module.finrank ℚ M.heckeEigenvalueField = _ at hfin_eq; omega
/-- **Galois Conjugate Eigenmode**: twist of $M$ by a ring automorphism $\sigma$ of $\mathbb{C}$. -/
@[expose] noncomputable def RationalHeckeEigenmode.galoisConjugate
    (M : RationalHeckeEigenmode H I) (σ : ℂ ≃+* ℂ) : RationalHeckeEigenmode H I :=
  let σQ : ℂ ≃ₗ[ℚ] ℂ :=
    { toFun := σ, invFun := σ.symm, left_inv := by exact σ.symm_apply_apply,
      right_inv := by exact σ.apply_symm_apply, map_add' := by exact σ.map_add,
      map_smul' := fun _ _ ↦ by simp only [Algebra.smul_def, eq_ratCast, map_mul, map_ratCast] }
  let σH := TensorProduct.congr σQ (LinearEquiv.refl ℚ H)
  { heckeOp := M.heckeOp, heckeOpComm := by exact M.heckeOpComm
    eigenval := fun i ↦ σ (M.eigenval i), eigenvec := σH M.eigenvec
    eigenvecNeZero := by exact fun h ↦ M.eigenvecNeZero (σH.injective (h.trans (map_zero _).symm))
    isEigenvec := fun i ↦ by
      have hcomm : ∀ w, LinearMap.baseChange ℂ (M.heckeOp i) (σH w) =
          σH (LinearMap.baseChange ℂ (M.heckeOp i) w) := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul _ _ => simp [σH, σQ] | add _ _ hx hy => simp [hx, hy]
      have hsmul : ∀ (c : ℂ) (w : ℂ ⊗[ℚ] H), σH (c • w) = σ c • σH w := fun c w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul _ _ => simp [σH, σQ, TensorProduct.smul_tmul']
        | add _ _ hx hy => simp [smul_add, hx, hy]
      rw [hcomm M.eigenvec, M.isEigenvec i, hsmul] }
/-- Eigenvalues of the Galois conjugate eigenmode $M^\sigma$ are $\sigma(\lambda(i))$. -/
@[simp] theorem RationalHeckeEigenmode.galoisConjugate_eigenval (M : RationalHeckeEigenmode H I)
    (σ : ℂ ≃+* ℂ) (i : I) : (M.galoisConjugate σ).eigenval i = σ (M.eigenval i) := rfl
/-- Rational Hecke operators of $M^\sigma$ agree with those of $M$. -/
@[simp] theorem RationalHeckeEigenmode.galoisConjugate_heckeOp (M : RationalHeckeEigenmode H I)
    (σ : ℂ ≃+* ℂ) (i : I) : (M.galoisConjugate σ).heckeOp i = M.heckeOp i := rfl
/-- **Integrality of Integral-Cohomology Hecke Eigenvalues** on a finite free $\mathbb{Z}$-mod. -/
theorem isIntegral_eigenval_of_intLattice {L : Type*} [AddCommGroup L] [Module.Free ℤ L]
    [Module.Finite ℤ L] (T : I → Module.End ℤ L) (lam : I → ℂ)
    (v : ℂ ⊗[ℤ] L) (hv : v ≠ 0)
    (heig : ∀ i : I, LinearMap.baseChange ℂ (T i) v = lam i • v) (i : I) :
    IsIntegral ℤ (lam i) :=
  ⟨(T i).charpoly, LinearMap.charpoly_monic (T i),
    (smul_eq_zero.mp (show Polynomial.aeval (lam i) (T i).charpoly • v = 0 by
      rw [← baseChange_aeval (heig i), LinearMap.aeval_self_charpoly,
        LinearMap.baseChange_zero, LinearMap.zero_apply])).elim id (absurd · hv)⟩
end RationalCohomologyHecke

/-! ### 5. Conjugate-Self-Duality, Weighted Satake Bounds, and `clozel_regularAlgebraic_purity` -/
section
variable {E : Type*} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
/-- Polarized conjugate-self-duality: $\mu_{\bar{\tau}, i} = \mu^\vee_{\tau, i} + p_{\chi,\tau}$. -/
@[expose] def CohomologicalArchParams.IsPolarizedConjSelfDual (D : CohomologicalArchParams E n)
    (pχ : (E →+* ℂ) → ℤ) : Prop :=
  ∀ (τ : E →+* ℂ) (i : Fin n),
    D.mu (ComplexEmbedding.conjugate τ) i = dualHighestWeight n (D.mu τ) i + pχ τ
/-- Characterization of `CohomologicalArchParams.IsPolarizedConjSelfDual`. -/
theorem CohomologicalArchParams.isPolarizedConjSelfDual_iff (D : CohomologicalArchParams E n)
    (pχ : (E →+* ℂ) → ℤ) :
    D.IsPolarizedConjSelfDual pχ ↔ ∀ (τ : E →+* ℂ) (i : Fin n),
      D.mu (ComplexEmbedding.conjugate τ) i = dualHighestWeight n (D.mu τ) i + pχ τ := Iff.rfl
/-- Untwisted conjugate-self-duality: $\mu_{\bar{\tau}, i} = -\mu_{\tau, n - 1 - i}$. -/
@[expose] def CohomologicalArchParams.IsConjSelfDual (D : CohomologicalArchParams E n) : Prop :=
  D.IsPolarizedConjSelfDual (fun _ ↦ 0)
/-- Characterization of `CohomologicalArchParams.IsConjSelfDual`. -/
theorem CohomologicalArchParams.isConjSelfDual_iff (D : CohomologicalArchParams E n) :
    D.IsConjSelfDual ↔ D.IsPolarizedConjSelfDual (fun _ ↦ 0) := Iff.rfl
/-- **Polarized Conjugate-Self-Duality Weight Law**: $p_{\chi,\tau}=p_{\chi,\bar\tau}=w$. -/
theorem polarizedConjSelfDual_purityWeight_eq (hn : 1 ≤ n) (D : CohomologicalArchParams E n) {w : ℤ}
    (hpure : D.IsPureOfWeight w) {pχ : (E →+* ℂ) → ℤ} (hpol : D.IsPolarizedConjSelfDual pχ)
    (τ : E →+* ℂ) :
    pχ τ = w ∧ pχ (ComplexEmbedding.conjugate τ) = pχ τ ∧
      pχ τ + pχ (ComplexEmbedding.conjugate τ) = 2 * w := by
  have hs : ∀ τ', pχ τ' = w := fun τ' ↦ by
    have h1 := D.highestWeight_purity hpure τ' ⟨0, hn⟩
    have h2 := hpol τ' (Fin.rev ⟨0, hn⟩); unfold dualHighestWeight at h2; rw [Fin.rev_rev] at h2
    omega
  exact ⟨hs τ, (hs _).trans (hs τ).symm, by linarith [hs τ, hs (ComplexEmbedding.conjugate τ)]⟩
/-- **Untwisted Conjugate-Self-Duality Rigidity**: $\Pi^c \cong \Pi^\vee \Rightarrow w = 0$. -/
theorem conjSelfDual_purityWeight_zero (hn : 1 ≤ n) (D : CohomologicalArchParams E n) {w : ℤ}
    (hpure : D.IsPureOfWeight w) (hcsd : D.IsConjSelfDual) : w = 0 :=
  (polarizedConjSelfDual_purityWeight_eq hn D hpure hcsd (Classical.choice inferInstance)).1.symm
/-- **Polarization Parity Law**: $p_{\chi,\tau} + p_{\chi,\bar\tau}$ is always even ($\ne 2k+1$). -/
theorem oddTwistedWeight_not_polarizedConjSelfDual (hn : 1 ≤ n) (D : CohomologicalArchParams E n)
    (pχ : (E →+* ℂ) → ℤ) (hpol : D.IsPolarizedConjSelfDual pχ) (τ : E →+* ℂ) (k : ℤ) :
    pχ τ + pχ (ComplexEmbedding.conjugate τ) ≠ 2 * k + 1 := by
  let i0 : Fin n := ⟨0, hn⟩; obtain ⟨w, hw⟩ := D.weightAt_int τ i0
  have hτ : ∀ i, D.weightAt τ i = (w : ℚ) := fun i ↦ by
    rw [D.weightAt_eq_avgWeight τ i, ← D.weightAt_eq_avgWeight τ i0, hw]
  have hcτ : ∀ i, D.weightAt (ComplexEmbedding.conjugate τ) i = (w : ℚ) := fun i ↦ by
    rw [← hτ i]; unfold CohomologicalArchParams.weightAt
    rw [D.conjSwap, D.conjSwap, ComplexEmbedding.involutive_conjugate E τ, add_comm]
  have h1 := D.highestWeight_purity_at hτ i0; have h3 := D.highestWeight_purity_at hcτ i0
  have h2 := hpol τ (Fin.rev i0); have h4 := hpol (ComplexEmbedding.conjugate τ) (Fin.rev i0)
  unfold dualHighestWeight at h2 h4; rw [Fin.rev_rev] at h2 h4; omega
end
/-- $C$-algebraic weighted Satake parameter $\tilde{\alpha}_i = q^{(w + N - 1)/2} \alpha_i$. -/
@[expose] noncomputable def weightedSatake {N : ℕ} (w : ℤ) (q : ℝ) (α : Fin N → ℂ)
    (i : Fin N) : ℂ := ((q ^ (((w : ℝ) + (N : ℝ) - 1) / 2) : ℝ) : ℂ) * α i
/-- Unfolding formula for `weightedSatake`. -/
theorem weightedSatake_def {N : ℕ} (w : ℤ) (q : ℝ) (α : Fin N → ℂ) (i : Fin N) :
    weightedSatake w q α i = ((q ^ (((w : ℝ) + (N : ℝ) - 1) / 2) : ℝ) : ℂ) * α i := rfl
/-- Homogeneity of complete symmetric Satake traces under $q^{(w + N - 1)/2}$-scaling. -/
@[simp] theorem satakeCompleteSym_weightedSatake (N : ℕ) (w : ℤ) (q : ℝ) (α : Fin N → ℂ) (k : ℕ) :
    AutomorphicForm.satakeCompleteSym N (weightedSatake w q α) k =
      (((q ^ (((w : ℝ) + (N : ℝ) - 1) / 2) : ℝ) : ℂ) ^ k) *
        AutomorphicForm.satakeCompleteSym N α k :=
  AutomorphicForm.satakeCompleteSym_smul N ((q ^ (((w : ℝ) + (N : ℝ) - 1) / 2) : ℝ) : ℂ) α k
/-- **$C$-Algebraic Purity-Shifted Jacquet-Shalika Bound**: $\|\tilde\alpha\|<q_v^{(w+m+1)/2}$. -/
theorem weightedSatake_jacquetShalika_bound {ι : Type*} {S : Finset ι} {m : ℕ} (hm : 1 ≤ m)
    (F : AutomorphicForm.UnramifiedMirabolicFamily ι S m) (w : ℤ)
    {v : ι} (hv : v ∉ S) (i : Fin (m + 1)) :
    ‖weightedSatake w (F.q v) (F.satake v) i‖ < (F.q v) ^ (((w : ℝ) + (m : ℝ) + 1) / 2) := by
  have hq0 := zero_lt_one.trans (F.one_lt_q hv)
  have hpos := Real.rpow_pos_of_pos hq0 (((w : ℝ) + ((m + 1 : ℕ) : ℝ) - 1) / 2)
  unfold weightedSatake; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  calc _ < (F.q v) ^ (((w : ℝ) + ((m + 1 : ℕ) : ℝ) - 1) / 2) * Real.sqrt (F.q v) :=
          mul_lt_mul_of_pos_left (F.jacquet_shalika_bound hm hv i) hpos
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq0]; congr 1; push_cast; ring
/-- **$C$-Algebraic Purity-Shifted Unitary Strip**:
$q_v^{(w + m - 1)/2} < \|\tilde\alpha_{v, i}\| < q_v^{(w + m + 1)/2}$. -/
theorem weightedSatake_unitary_strip {ι : Type*} {S : Finset ι} {m : ℕ} (hm : 1 ≤ m)
    (F : AutomorphicForm.UnramifiedMirabolicFamily ι S m) (w : ℤ)
    {v : ι} (hv : v ∉ S) (hH : AutomorphicForm.IsHermitianSelfDualSatake (m + 1) (F.satake v))
    (i : Fin (m + 1)) :
    (F.q v) ^ (((w : ℝ) + (m : ℝ) - 1) / 2) < ‖weightedSatake w (F.q v) (F.satake v) i‖ ∧
      ‖weightedSatake w (F.q v) (F.satake v) i‖ < (F.q v) ^ (((w : ℝ) + (m : ℝ) + 1) / 2) := by
  refine ⟨?_, weightedSatake_jacquetShalika_bound hm F w hv i⟩
  have hq0 := zero_lt_one.trans (F.one_lt_q hv)
  have hpos := Real.rpow_pos_of_pos hq0 (((w : ℝ) + ((m + 1 : ℕ) : ℝ) - 1) / 2)
  unfold weightedSatake; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  calc _ = (F.q v) ^ (((w : ℝ) + ((m + 1 : ℕ) : ℝ) - 1) / 2) * (Real.sqrt (F.q v))⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hq0.le, ← Real.rpow_add hq0]
          congr 1; push_cast; ring
    _ < _ := mul_lt_mul_of_pos_left
          (AutomorphicForm.jacquet_shalika_unitary_strip hm (F.kirillov v hv) hH i).2.1 hpos
/-- Coupled regular $C$-algebraic cohomological cuspidal automorphic representation datum. -/
structure RegularAlgebraicCuspidalRep (E : Type*) [Field E] [NumberField E] [IsTotallyComplex E]
    (H : Type*) [AddCommGroup H] [Module ℚ H] (ι I : Type*) (S : Finset ι) (m : ℕ) where
  /-- Archimedean regular $C$-algebraic cohomological datum of rank $m + 1$. -/
  arch : CohomologicalArchParams E (m + 1)
  /-- Global unramified mirabolic Kirillov $L^2$-family outside $S$. -/
  finiteSatake : AutomorphicForm.UnramifiedMirabolicFamily ι S m
  /-- Rational cohomology Hecke eigenmode realizing $\Pi_f$. -/
  cohomHecke : RationalHeckeEigenmode H I
  /-- Reference complex embedding for the central reweighting exponent. -/
  refEmb : E →+* ℂ
  /-- Map indexing unramified degree-$k$ spherical Hecke operators at $v \notin S$. -/
  heckeSatakeIdx : {v : ι // v ∉ S} → ℕ → I
  /-- Exact $C$-algebraic Satake-Hecke coupling at every unramified place $v \notin S$. -/
  heckeSatakeLink : ∀ (v : ι) (hv : v ∉ S) (k : ℕ),
    cohomHecke.eigenval (heckeSatakeIdx ⟨v, hv⟩ k) =
      AutomorphicForm.satakeCompleteSym (m + 1)
        (fun i ↦ (((finiteSatake.q v) ^
          (((arch.avgWeight refEmb : ℝ) + (m : ℝ)) / 2) : ℝ) : ℂ) *
          finiteSatake.satake v i) k
/-- **Clozel Purity Theorem & Hecke-Field Rationality** (Clozel 1990; Borel-Wallach 2000). -/
theorem clozel_regularAlgebraic_purity {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {H : Type*} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    {ι I : Type*} {S : Finset ι} {m : ℕ} (hm : 1 ≤ m)
    (rep : RegularAlgebraicCuspidalRep E H ι I S m) :
    ∃! w : ℤ,
      rep.arch.IsPureOfWeight w ∧
      (∀ (τ : E →+* ℂ) (i : Fin (m + 1)),
        rep.arch.mu τ i + rep.arch.mu (ComplexEmbedding.conjugate τ) (Fin.rev i) = w) ∧
      (∀ idx : I, IsAlgebraic ℚ (rep.cohomHecke.eigenval idx)) ∧
      NumberField rep.cohomHecke.heckeEigenvalueField ∧
      Module.finrank ℚ rep.cohomHecke.heckeEigenvalueField ≤ Module.finrank ℚ H ∧
      (∀ v : ι, v ∉ S →
        (∀ i : Fin (m + 1),
          ‖weightedSatake w (rep.finiteSatake.q v) (rep.finiteSatake.satake v) i‖ <
            (rep.finiteSatake.q v) ^ (((w : ℝ) + (m : ℝ) + 1) / 2)) ∧
        (∀ k : ℕ,
          AutomorphicForm.satakeCompleteSym (m + 1)
            (weightedSatake w (rep.finiteSatake.q v) (rep.finiteSatake.satake v)) k ∈
            rep.cohomHecke.heckeEigenvalueField)) ∧
      (∀ pχ : (E →+* ℂ) → ℤ, rep.arch.IsPolarizedConjSelfDual pχ →
        ∀ τ : E →+* ℂ, pχ τ = w ∧ pχ τ + pχ (ComplexEmbedding.conjugate τ) = 2 * w) ∧
      (rep.arch.IsConjSelfDual → w = 0) := by
  have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  obtain ⟨w, hw_pure, hw_uniq⟩ := rep.arch.exists_unique_purityWeight hm1
  have havg_eq : rep.arch.avgWeight rep.refEmb = (w : ℚ) := by
    linarith [rep.arch.weightAt_eq_avgWeight rep.refEmb ⟨0, hm1⟩, hw_pure rep.refEmb ⟨0, hm1⟩]
  refine ⟨w, ⟨hw_pure, fun τ i ↦ rep.arch.highestWeight_purity hw_pure τ i,
    fun idx ↦ rep.cohomHecke.eigenval_isAlgebraic idx,
    rep.cohomHecke.heckeEigenvalueField_numberField,
    rep.cohomHecke.heckeEigenvalueField_finrank_le, fun v hv ↦
      ⟨fun i ↦ weightedSatake_jacquetShalika_bound hm rep.finiteSatake w hv i, fun k ↦ by
        have hlink := rep.heckeSatakeLink v hv k
        rw [show (fun i ↦ (((rep.finiteSatake.q v) ^
            (((rep.arch.avgWeight rep.refEmb : ℝ) + (m : ℝ)) / 2) : ℝ) : ℂ) *
            rep.finiteSatake.satake v i) =
            weightedSatake w (rep.finiteSatake.q v) (rep.finiteSatake.satake v) from
          funext fun i ↦ by unfold weightedSatake; rw [havg_eq]; push_cast; ring_nf] at hlink
        exact hlink ▸ IntermediateField.subset_adjoin ℚ (Set.range rep.cohomHecke.eigenval)
          ⟨_, rfl⟩⟩,
    fun pχ hpol τ ↦ let h := polarizedConjSelfDual_purityWeight_eq hm1 rep.arch hw_pure hpol τ
      ⟨h.1, h.2.2⟩,
    fun hcsd ↦ conjSelfDual_purityWeight_zero hm1 rep.arch hw_pure hcsd⟩,
    fun w' hw' ↦ hw_uniq w' hw'.1⟩

/-! ### 6. Concrete Ground Realizations and Drop-One Sharpness Obstructions -/
private lemma cyc_isCMField (m : ℕ) (hm : 2 < m) : IsCMField (CyclotomicField m ℚ) :=
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) := @CyclotomicField.isCyclotomicExtension
    m ⟨by omega⟩ ℚ _ ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  IsCyclotomicExtension.Rat.isCMField (CyclotomicField m ℚ) (S := {m}) ⟨m, Set.mem_singleton m, hm⟩
private lemma card_infinitePlace_cyc (m : ℕ) (hm : 2 < m) :
    Fintype.card (InfinitePlace (CyclotomicField m ℚ)) = Nat.totient m / 2 := by
  have : NeZero m := ⟨by omega⟩; have : IsCMField (CyclotomicField m ℚ) := cyc_isCMField m hm
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    @CyclotomicField.isCyclotomicExtension m ‹_› ℚ _ ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  have := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (CyclotomicField m ℚ)
  have := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (CyclotomicField m ℚ)
  have := IsTotallyComplex.nrRealPlaces_eq_zero (CyclotomicField m ℚ)
  have : Module.finrank ℚ (CyclotomicField m ℚ) = Nat.totient m :=
    IsCyclotomicExtension.finrank _ (Polynomial.cyclotomic.irreducible_rat (by omega))
  omega
private lemma cm_unit_prod_const_pow {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (W : ℝ) (u : (𝓞 E)ˣ) : ∏ v : InfinitePlace E, (v (u : E)) ^ W = 1 := by
  classical
  have hsum0 := NumberField.Units.dirichletUnitTheorem.sum_logEmbedding_component (K := E) u
  simp only [NumberField.Units.dirichletUnitTheorem.logEmbedding_component] at hsum0
  have hall : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (u : E)) = 0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ (NumberField.Units.dirichletUnitTheorem.w₀ (K := E))]
    linarith
  have hlog : ∑ v : InfinitePlace E, Real.log (v (u : E)) = 0 := by
    simp only [cm_place_mult_eq_two, ← Finset.mul_sum] at hall; linarith
  simp_rw [fun v : InfinitePlace E ↦ show (v (u : E)) ^ W = Real.exp (W * Real.log (v (u : E))) by
    rw [Real.rpow_def_of_pos (NumberField.Units.pos_at_place u v), mul_comm],
    ← Real.exp_sum, ← Finset.mul_sum, hlog, mul_zero, Real.exp_zero]
private lemma cm_conj_flip {E : Type*} [Field E] [NumberField E] [IsCMField E] (τ : E →+* ℂ) :
    (τ = (InfinitePlace.mk τ).embedding) ↔
      ComplexEmbedding.conjugate τ ≠
        (InfinitePlace.mk (ComplexEmbedding.conjugate τ)).embedding := by
  rw [InfinitePlace.mk_conjugate_eq τ]
  have hne : ComplexEmbedding.conjugate τ ≠ τ := fun h ↦
    IsTotallyComplex.complexEmbedding_not_isReal τ (ComplexEmbedding.isReal_iff.mpr h)
  refine ⟨fun h1 h2 ↦ hne (h2.trans h1.symm), fun h2 ↦
    (InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk τ))).elim Eq.symm
      fun h ↦ absurd (by simpa [ComplexEmbedding.involutive_conjugate E] using
        (congrArg ComplexEmbedding.conjugate h).symm) h2⟩
private lemma cm_paired_sum {E : Type*} [Field E] [NumberField E] [IsCMField E] {α : Type*}
    [AddCommMonoid α] [DecidableEq (E →+* ℂ)] (a b : (E →+* ℂ) → α)
    (hconj : ∀ τ, a (ComplexEmbedding.conjugate τ) + b τ = a τ + b (ComplexEmbedding.conjugate τ))
    (τ : E →+* ℂ) :
    (if τ = (InfinitePlace.mk τ).embedding then a τ else b τ) +
      (if ComplexEmbedding.conjugate τ =
          (InfinitePlace.mk (ComplexEmbedding.conjugate τ)).embedding
        then a (ComplexEmbedding.conjugate τ) else b (ComplexEmbedding.conjugate τ)) =
      a τ + b (ComplexEmbedding.conjugate τ) := by
  by_cases h : τ = (InfinitePlace.mk τ).embedding
  · rw [ite_eq_left h, ite_eq_right ((cm_conj_flip τ).mp h)]
  · rw [ite_eq_right h, ite_eq_left (not_not.mp ((not_iff_not.mpr (cm_conj_flip τ)).mp h)),
      add_comm, hconj τ]
private lemma dom2_of_le (a b : ℤ) (hab : b ≤ a) : AutomorphicForm.IsDominantCoweight 2 ![a, b] :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
private lemma cycArch (m : ℕ) {n : ℕ} [DecidableEq (CyclotomicField m ℚ →+* ℂ)]
    (w : ℤ) (mu : Fin n → ℤ) (hpure : ∀ i, mu i + mu (Fin.rev i) = w)
    (pFn : (CyclotomicField m ℚ →+* ℂ) → Fin n → ℚ)
    (hpFn : ∀ τ i, pFn τ i = if τ = (InfinitePlace.mk τ).embedding
      then infCharWeight mu i else infCharWeight mu (Fin.rev i))
    (hm : 2 < m := by decide) (hn : 1 ≤ n := by decide) :
    let qFn := fun τ i ↦ pFn (ComplexEmbedding.conjugate τ) i
    (∀ τ, ∃ σ : Equiv.Perm (Fin n), ∀ i, pFn τ i = infCharWeight mu (σ i)) ∧
      (∃ B : ℝ, ∀ u : (𝓞 (CyclotomicField m ℚ))ˣ, ∏ v : InfinitePlace (CyclotomicField m ℚ),
        (v (u : CyclotomicField m ℚ)) ^
          (∑ i : Fin n, ((pFn v.embedding i + qFn v.embedding i : ℚ) : ℝ)) ≤ B) ∧
      (∀ τ, ∃ π : Equiv.Perm (Fin n), ∀ i,
        pFn τ (π i) + qFn τ i = (∑ j : Fin n, (pFn τ j + qFn τ j)) / (n : ℚ) ∧
        qFn τ (π i) + pFn τ i = (∑ j : Fin n, (pFn τ j + qFn τ j)) / (n : ℚ)) ∧
      (∀ τ i, |(pFn τ i + qFn τ i) - (∑ j : Fin n, (pFn τ j + qFn τ j)) / (n : ℚ)| < 1) := by
  have : IsCMField (CyclotomicField m ℚ) := cyc_isCMField m hm
  have hpq : ∀ τ i, pFn τ i + pFn (ComplexEmbedding.conjugate τ) i = (w : ℚ) := fun τ i ↦ by
    rw [hpFn τ i, hpFn (ComplexEmbedding.conjugate τ) i,
      cm_paired_sum (fun _ ↦ infCharWeight mu i) (fun _ ↦ infCharWeight mu (Fin.rev i))
        (fun _ ↦ rfl) τ]
    unfold infCharWeight; rw [halfRho_rev]
    have hw : ((mu i + mu (Fin.rev i) : ℤ) : ℚ) = (w : ℚ) := Int.cast_inj.mpr (hpure i)
    push_cast at hw; linarith
  have havg : ∀ τ, (∑ j : Fin n, (pFn τ j + pFn (ComplexEmbedding.conjugate τ) j)) / (n : ℚ) = w :=
    fun τ ↦ by
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp only [hpq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  refine ⟨fun τ ↦ if h : τ = (InfinitePlace.mk τ).embedding then
      ⟨Equiv.refl (Fin n), fun i ↦ (hpFn τ i).trans (ite_eq_left h)⟩
    else ⟨Fin.revPerm, fun i ↦ (hpFn τ i).trans (ite_eq_right h)⟩,
    ⟨1, fun u ↦ by
      simp only [hpq, Rat.cast_intCast, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; exact (cm_unit_prod_const_pow ((n : ℝ) * (w : ℝ)) u).le⟩,
    fun τ ↦ ⟨Equiv.refl (Fin n), fun i ↦ by
      rw [havg τ]; exact ⟨hpq τ i, (add_comm _ _).trans (hpq τ i)⟩⟩,
    fun τ i ↦ by rw [havg τ, hpq τ i, sub_self, abs_zero]; norm_num⟩
/-- $\mathbb{Q}(\zeta_4)$ is totally complex. -/
instance cyc4IsTotallyComplex : IsTotallyComplex (CyclotomicField 4 ℚ) :=
  (cyc_isCMField 4 (by decide)).isTotallyComplex
/-- $\mathbb{Q}(\zeta_5)$ is totally complex. -/
instance cyc5IsTotallyComplex : IsTotallyComplex (CyclotomicField 5 ℚ) :=
  (cyc_isCMField 5 (by decide)).isTotallyComplex
/-- Weight-$1$ $\mathrm{GL}_2$ archimedean datum over $\mathbb{Q}(\zeta_4)$ ($\mu=(1,0)$). -/
@[expose] noncomputable def gaussianGL2ArchParams :
    CohomologicalArchParams (CyclotomicField 4 ℚ) 2 :=
  let _ := Classical.decEq (CyclotomicField 4 ℚ →+* ℂ)
  let pFn : (CyclotomicField 4 ℚ →+* ℂ) → Fin 2 → ℚ := fun τ i ↦
    if τ = (InfinitePlace.mk τ).embedding then infCharWeight ![1, 0] i
    else infCharWeight ![1, 0] (Fin.rev i)
  { mu := fun _ ↦ ![1, 0], muDominant := by exact fun _ ↦ dom2_of_le 1 0 (by decide)
    pExp := pFn, qExp := fun τ i ↦ pFn (ComplexEmbedding.conjugate τ) i, conjSwap := fun _ _ ↦ rfl
    cohomMatch := by exact (cycArch 4 1 _ (by decide) pFn fun _ _ ↦ rfl).1
    centralUnitBdd := by exact (cycArch 4 1 _ (by decide) pFn fun _ _ ↦ rfl).2.1
    unitaryHermitian := by exact (cycArch 4 1 _ (by decide) pFn fun _ _ ↦ rfl).2.2.1
    cuspidalStrip := by exact (cycArch 4 1 _ (by decide) pFn fun _ _ ↦ rfl).2.2.2 }
private noncomputable def sqrtTwoSatakePair : Fin 2 → ℂ :=
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) / 2; ![s2 + Complex.I * s2, s2 - Complex.I * s2]
private lemma sqrtTwoSatakePair_norm (i : Fin 2) : ‖sqrtTwoSatakePair i‖ = 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hnsq : ‖sqrtTwoSatakePair i‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    fin_cases i <;> (simp [sqrtTwoSatakePair, Complex.normSq_apply]; nlinarith)
  nlinarith [norm_nonneg (sqrtTwoSatakePair i)]
private lemma satakeCompleteSym_sqrtTwo_period (k : ℕ) :
    AutomorphicForm.satakeCompleteSym 2 sqrtTwoSatakePair k =
      ((match k % 8 with | 0 | 2 => (1 : ℚ) | 4 | 6 => -1 | _ => 0 : ℚ) : ℂ) +
        ((match k % 8 with | 1 => (1 : ℚ) | 5 => -1 | _ => 0 : ℚ) : ℂ) *
          ((Real.sqrt 2 : ℝ) : ℂ) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsum : sqrtTwoSatakePair 0 + sqrtTwoSatakePair 1 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    simp [sqrtTwoSatakePair]
  have hprod : sqrtTwoSatakePair 0 * sqrtTwoSatakePair 1 = 1 := by
    simp only [sqrtTwoSatakePair, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq' : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by rw [sq, hsq]
    ring_nf; rw [Complex.I_sq, hsq']; norm_num
  have hrec : ∀ m : ℕ, AutomorphicForm.satakeCompleteSym 2 sqrtTwoSatakePair (m + 2) =
      ((Real.sqrt 2 : ℝ) : ℂ) * AutomorphicForm.satakeCompleteSym 2 sqrtTwoSatakePair (m + 1) -
        AutomorphicForm.satakeCompleteSym 2 sqrtTwoSatakePair m := fun m ↦ by
    have h1 := AutomorphicForm.satakeCompleteSym_succ_vars 1 sqrtTwoSatakePair (m + 1)
    have h2 := AutomorphicForm.satakeCompleteSym_succ_vars 1 sqrtTwoSatakePair m
    simp only [AutomorphicForm.satakeCompleteSym_fin_one] at h1 h2
    change _ = sqrtTwoSatakePair 0 ^ (m + 2) + sqrtTwoSatakePair 1 * _ at h1
    change _ = sqrtTwoSatakePair 0 ^ (m + 1) + sqrtTwoSatakePair 1 * _ at h2
    linear_combination h1 - sqrtTwoSatakePair 0 * h2 +
      hsum * AutomorphicForm.satakeCompleteSym 2 sqrtTwoSatakePair (m + 1) -
      hprod * AutomorphicForm.satakeCompleteSym 2 sqrtTwoSatakePair m
  induction k using Nat.strong_induction_on with
  | ind k ih => match k with
    | 0 => simp [AutomorphicForm.satakeCompleteSym_zero_deg]
    | 1 => rw [AutomorphicForm.satakeCompleteSym_one_deg, Fin.sum_univ_two, hsum]; simp
    | m + 2 =>
      rw [hrec m, ih (m + 1) (by omega), ih m (by omega)]
      have h1 : (m + 1) % 8 = (m % 8 + 1) % 8 := by omega
      have h2 : (m + 2) % 8 = (m % 8 + 2) % 8 := by omega
      rcases (by omega : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
        m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7) with h | h | h | h | h | h | h | h <;>
        (rw [h1, h2, h]; simp only [Rat.cast_one, Rat.cast_neg, Rat.cast_zero, zero_add, add_zero,
          one_mul, neg_one_mul, zero_mul, mul_zero, mul_one, mul_neg, hsq]; ring)
/-- Concrete rational Hecke eigenmode on $\mathbb{Q}^2$ with Hecke field $\mathbb{Q}(\sqrt{2})$. -/
@[expose] noncomputable def gaussianGL2SqrtTwoHecke : RationalHeckeEigenmode (Fin 2 → ℚ) (ℕ × ℕ) :=
  let A : Module.End ℚ (Fin 2 → ℚ) :=
    { toFun := fun x ↦ ![2 * x 1, x 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
  let cId : ℕ → ℚ := fun k ↦ match k % 8 with | 0 | 2 => 1 | 4 | 6 => -1 | _ => 0
  let cA : ℕ → ℚ := fun k ↦ match k % 8 with | 1 => 1 | 5 => -1 | _ => 0
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) / 2
  let v₀ : ℂ ⊗[ℚ] (Fin 2 → ℚ) := ((Real.sqrt 2 : ℝ) : ℂ) ⊗ₜ[ℚ] ![1, 0] + (1 : ℂ) ⊗ₜ[ℚ] ![0, 1]
  { heckeOp := fun p ↦ ((p.1 + 2 : ℚ) ^ p.2) • (cId p.2 • LinearMap.id + cA p.2 • A)
    heckeOpComm := fun p q ↦ by
      have hA : Commute (cId p.2 • (1 : Module.End ℚ (Fin 2 → ℚ)) + cA p.2 • A)
          (cId q.2 • (1 : Module.End ℚ (Fin 2 → ℚ)) + cA q.2 • A) :=
        (((Commute.one_left _).smul_left _).smul_right _ |>.add_right
          (((Commute.one_left _).smul_left _).smul_right _)).add_left
          ((((Commute.one_right _).smul_left _).smul_right _).add_right
            (((Commute.refl A).smul_left _).smul_right _))
      exact (hA.smul_left _).smul_right _
    eigenval := fun p ↦ (((p.1 + 2 : ℕ) : ℂ) ^ p.2) *
      AutomorphicForm.satakeCompleteSym 2 ![s2 + Complex.I * s2, s2 - Complex.I * s2] p.2
    eigenvec := v₀
    eigenvecNeZero := fun hv0 ↦ by
      let φ : ℂ ⊗[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℂ := (TensorProduct.rid ℚ ℂ).toLinearMap.comp
        (LinearMap.lTensor ℂ (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1))
      exact zero_ne_one (α := ℂ) (by simpa [φ, v₀] using congrArg φ hv0.symm)
    isEigenvec := fun p ↦ by
      have hAv : LinearMap.baseChange ℂ A v₀ = ((Real.sqrt 2 : ℝ) : ℂ) • v₀ := by
        have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
        simp only [v₀, map_add, LinearMap.baseChange_tmul,
          show A ![1, 0] = ![0, 1] by ext i; fin_cases i <;> simp [A],
          show A ![0, 1] = (2 : ℚ) • ![1, 0] by ext i; fin_cases i <;> simp [A],
          show (1 : ℂ) ⊗ₜ[ℚ] ((2 : ℚ) • (![1, 0] : Fin 2 → ℚ)) = (2 : ℂ) ⊗ₜ[ℚ] ![1, 0] by
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']; simp,
          smul_add, TensorProduct.smul_tmul', smul_eq_mul, hsq, mul_one, add_comm]
      rw [show AutomorphicForm.satakeCompleteSym 2 ![s2 + Complex.I * s2, s2 - Complex.I * s2] p.2 =
          (cId p.2 : ℂ) + (cA p.2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) from
          satakeCompleteSym_sqrtTwo_period p.2, LinearMap.baseChange_smul, LinearMap.smul_apply,
        LinearMap.baseChange_add, LinearMap.add_apply, LinearMap.baseChange_smul,
        LinearMap.baseChange_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.baseChange_id, LinearMap.id_apply, hAv, ← algebraMap_smul ℂ (cId p.2),
        ← algebraMap_smul ℂ (cA p.2), smul_smul, ← add_smul,
        ← algebraMap_smul ℂ ((p.1 + 2 : ℚ) ^ p.2), smul_smul]; congr 1; simp [eq_ratCast] }
/-- Closed `0`-binder rank-$2$ weight-$1$ realization over $\mathbb{Q}(\zeta_4)$ with
$q_v = v + 2$ ($q_0 = 2, q_1 = 3, q_3 = 5$) and Hecke field $\mathbb{Q}(\sqrt{2})$. -/
@[expose] noncomputable def gaussianGL2WeightOneRep :
    RegularAlgebraicCuspidalRep (CyclotomicField 4 ℚ) (Fin 2 → ℚ) ℕ (ℕ × ℕ) ∅ 1 :=
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) / 2
  { arch := gaussianGL2ArchParams
    finiteSatake :=
      { q := fun v ↦ ((v + 2 : ℕ) : ℝ)
        satake := fun _ ↦ ![s2 + Complex.I * s2, s2 - Complex.I * s2]
        kirillov := fun v _ ↦ Classical.choice (show Nonempty _ by
          have hnorm : ∀ i, ‖![s2 + Complex.I * s2, s2 - Complex.I * s2] i‖ = 1 :=
            sqrtTwoSatakePair_norm
          exact (AutomorphicForm.nonempty_mirabolicKirillovSpace_iff_norm_lt_sqrt le_rfl (by
            exact_mod_cast (show 1 < v + 2 by omega)) fun i h ↦ by
              have := hnorm i; rw [h, norm_zero] at this; norm_num at this).mpr fun i ↦ by
            rw [hnorm i, Real.lt_sqrt (by norm_num)]; norm_num
            exact_mod_cast (show 1 < v + 2 by omega)) }
    cohomHecke := gaussianGL2SqrtTwoHecke, refEmb := Classical.choice inferInstance
    heckeSatakeIdx := fun v k ↦ (v.1, k)
    heckeSatakeLink := fun v _ k ↦ by
      have : IsCMField (CyclotomicField 4 ℚ) := cyc_isCMField 4 (by decide)
      obtain ⟨w, hw, _⟩ := gaussianGL2ArchParams.exists_unique_purityWeight (by decide)
      have havg : gaussianGL2ArchParams.avgWeight (Classical.choice inferInstance) = 1 := by
        have hw1 := gaussianGL2ArchParams.highestWeight_purity hw (Classical.choice inferInstance) 0
        rw [← gaussianGL2ArchParams.weightAt_eq_avgWeight (Classical.choice inferInstance) 0,
          hw _ 0, show w = 1 by change (1 : ℤ) + 0 = w at hw1; omega]; norm_num
      change (((v + 2 : ℕ) : ℂ) ^ k) * AutomorphicForm.satakeCompleteSym 2 sqrtTwoSatakePair k = _
      rw [havg, show (((1 : ℚ) : ℝ) + ((1 : ℕ) : ℝ)) / 2 = 1 by norm_num, Real.rpow_one,
        AutomorphicForm.satakeCompleteSym_smul]; simp [sqrtTwoSatakePair, s2] }
/-- Residue-field cardinality $q_v = v + 2$ of `gaussianGL2WeightOneRep`. -/
@[simp] theorem gaussianGL2WeightOneRep_q (v : ℕ) :
    gaussianGL2WeightOneRep.finiteSatake.q v = (v : ℝ) + 2 := by simp [gaussianGL2WeightOneRep]
/-- Closed `0`-binder evaluation for `gaussianGL2WeightOneRep`: $w = 1$, non-square primes
$q_0=2, q_1=3, q_3=5$, and exact degree $2$. -/
theorem gaussianGL2WeightOneRep_purity :
    gaussianGL2WeightOneRep.arch.IsPureOfWeight 1 ∧
      gaussianGL2WeightOneRep.arch.IsPolarizedConjSelfDual (fun _ ↦ 1) ∧
      (gaussianGL2WeightOneRep.finiteSatake.q 0 = 2 ∧
        gaussianGL2WeightOneRep.finiteSatake.q 1 = 3 ∧
        gaussianGL2WeightOneRep.finiteSatake.q 3 = 5) ∧
      ((Real.sqrt 2 : ℝ) : ℂ) ∈ gaussianGL2WeightOneRep.cohomHecke.heckeEigenvalueField ∧
      Module.finrank ℚ gaussianGL2WeightOneRep.cohomHecke.heckeEigenvalueField = 2 ∧
      Module.finrank ℚ (Fin 2 → ℚ) = 2 := by
  have : IsCMField (CyclotomicField 4 ℚ) := cyc_isCMField 4 (by decide)
  obtain ⟨w, hw, _⟩ := clozel_regularAlgebraic_purity (le_rfl : 1 ≤ 1) gaussianGL2WeightOneRep
  have hpol : gaussianGL2WeightOneRep.arch.IsPolarizedConjSelfDual (fun _ ↦ 1) :=
    fun _ i ↦ by fin_cases i <;> rfl
  have hw1 : w = 1 := (hw.2.2.2.2.2.2.1 (fun _ ↦ 1) hpol (Classical.choice inferInstance)).1.symm
  have hmem_s : ((Real.sqrt 2 : ℝ) : ℂ) ∈
      gaussianGL2WeightOneRep.cohomHecke.heckeEigenvalueField := by
    have h2s : (2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ∈
        gaussianGL2WeightOneRep.cohomHecke.heckeEigenvalueField :=
      (show gaussianGL2WeightOneRep.cohomHecke.eigenval (0, 1) = (2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)
        by change (((0 + 2 : ℕ) : ℂ) ^ 1) * AutomorphicForm.satakeCompleteSym 2 sqrtTwoSatakePair 1
            = _; rw [satakeCompleteSym_sqrtTwo_period 1]; simp) ▸
        IntermediateField.subset_adjoin ℚ (Set.range gaussianGL2WeightOneRep.cohomHecke.eigenval)
          ⟨(0, 1), rfl⟩
    simpa [eq_ratCast] using mul_mem (inv_mem (algebraMap_mem _ (2 : ℚ))) h2s
  have hge : 2 ≤ Module.finrank ℚ gaussianGL2WeightOneRep.cohomHecke.heckeEigenvalueField := by
    by_contra hlt; have := gaussianGL2WeightOneRep.cohomHecke.heckeEigenvalueField_finiteDimensional
    have : 0 < Module.finrank ℚ gaussianGL2WeightOneRep.cohomHecke.heckeEigenvalueField :=
      Module.finrank_pos
    rcases IntermediateField.mem_bot.mp ((IntermediateField.finrank_eq_one_iff.mp (by omega :
      Module.finrank ℚ gaussianGL2WeightOneRep.cohomHecke.heckeEigenvalueField = 1)) ▸ hmem_s) with
      ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q, by simpa using congrArg Complex.re hq⟩
  exact ⟨hw1 ▸ hw.1, hpol, ⟨by simp, by norm_num, by norm_num⟩, hmem_s,
    le_antisymm (by simpa using hw.2.2.2.2.1) hge, by simp⟩
private lemma gl3TemperedSatake_completeSym_rat (k : ℕ) :
    AutomorphicForm.satakeCompleteSym 3 AutomorphicForm.gl3TemperedSatake k =
      ((if k % 4 ≤ 1 then (1 : ℚ) else 0 : ℚ) : ℂ) := by
  have hrec2 : ∀ m, AutomorphicForm.satakeCompleteSym 3 AutomorphicForm.gl3TemperedSatake (m + 2) +
      AutomorphicForm.satakeCompleteSym 3 AutomorphicForm.gl3TemperedSatake m = 1 := fun m ↦ by
    have h3a := AutomorphicForm.satakeCompleteSym_succ_vars 2
      AutomorphicForm.gl3TemperedSatake (m + 1)
    have h3b := AutomorphicForm.satakeCompleteSym_succ_vars 2 AutomorphicForm.gl3TemperedSatake m
    have h2 := AutomorphicForm.satakeCompleteSym_succ_vars 1
      (Fin.init AutomorphicForm.gl3TemperedSatake) (m + 1)
    simp only [AutomorphicForm.satakeCompleteSym_fin_one] at h2
    change _ = _ + (-Complex.I) * _ at h3a h3b
    change _ = (1 : ℂ) ^ (m + 2) + Complex.I * _ at h2; rw [one_pow] at h2
    have hI : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
    linear_combination h3a + (-Complex.I) * h3b + h2 +
      hI * AutomorphicForm.satakeCompleteSym 3 AutomorphicForm.gl3TemperedSatake m
  induction k using Nat.strong_induction_on with
  | ind k ih => match k with
    | 0 => simp [AutomorphicForm.satakeCompleteSym_zero_deg]
    | 1 => rw [AutomorphicForm.satakeCompleteSym_one_deg, Fin.sum_univ_three]
           change (1 : ℂ) + Complex.I + (-Complex.I) = _; norm_num
    | m + 2 =>
      rw [show AutomorphicForm.satakeCompleteSym 3 AutomorphicForm.gl3TemperedSatake (m + 2) =
        1 - AutomorphicForm.satakeCompleteSym 3 AutomorphicForm.gl3TemperedSatake m by
          linear_combination hrec2 m, ih m (by omega)]
      by_cases hmod : m % 4 ≤ 1 <;> simp [hmod, show ((m + 2) % 4 ≤ 1) ↔ ¬ m % 4 ≤ 1 by omega]
/-- Closed `0`-binder conjugate-self-dual $\mathrm{GL}_3$ realization over $\mathbb{Q}(\zeta_5)$. -/
@[expose] noncomputable def cycFiveGL3ConjSelfDualRep :
    RegularAlgebraicCuspidalRep (CyclotomicField 5 ℚ) ℚ ℕ (ℕ × ℕ) ({0, 1} : Finset ℕ) 2 :=
  let _ := Classical.decEq (CyclotomicField 5 ℚ →+* ℂ)
  let pFn : (CyclotomicField 5 ℚ →+* ℂ) → Fin 3 → ℚ := fun τ i ↦
    if τ = (InfinitePlace.mk τ).embedding then infCharWeight ![1, 0, -1] i
    else infCharWeight ![1, 0, -1] (Fin.rev i)
  let arch5 : CohomologicalArchParams (CyclotomicField 5 ℚ) 3 :=
    { mu := fun _ ↦ ![1, 0, -1]
      muDominant := by exact fun _ i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
      pExp := pFn, qExp := fun τ i ↦ pFn (ComplexEmbedding.conjugate τ) i, conjSwap := fun _ _ ↦ rfl
      cohomMatch := by exact (cycArch 5 0 _ (by decide) pFn fun _ _ ↦ rfl).1
      centralUnitBdd := by exact (cycArch 5 0 _ (by decide) pFn fun _ _ ↦ rfl).2.1
      unitaryHermitian := by exact (cycArch 5 0 _ (by decide) pFn fun _ _ ↦ rfl).2.2.1
      cuspidalStrip := by exact (cycArch 5 0 _ (by decide) pFn fun _ _ ↦ rfl).2.2.2 }
  let hecke5 : RationalHeckeEigenmode ℚ (ℕ × ℕ) :=
    { heckeOp := fun p ↦ ((p.1 : ℚ) ^ p.2 * (if p.2 % 4 ≤ 1 then 1 else 0)) • LinearMap.id
      heckeOpComm := fun _ _ ↦ by exact ((Commute.refl LinearMap.id).smul_left _).smul_right _
      eigenval := fun p ↦ ((p.1 : ℂ) ^ p.2) *
        AutomorphicForm.satakeCompleteSym 3 AutomorphicForm.gl3TemperedSatake p.2
      eigenvec := (1 : ℂ) ⊗ₜ[ℚ] (1 : ℚ)
      eigenvecNeZero := by intro h0; have := congrArg (TensorProduct.rid ℚ ℂ) h0; simp at this
      isEigenvec := fun p ↦ by
        rw [gl3TemperedSatake_completeSym_rat p.2, LinearMap.baseChange_smul,
          LinearMap.baseChange_id, LinearMap.smul_apply, LinearMap.id_apply,
          ← algebraMap_smul ℂ ((p.1 : ℚ) ^ p.2 * (if p.2 % 4 ≤ 1 then 1 else 0))]
        congr 1; by_cases h : p.2 % 4 ≤ 1 <;> simp [h, eq_ratCast] }
  { arch := arch5, finiteSatake := AutomorphicForm.natTemperedGL3MirabolicFamily
    cohomHecke := hecke5, refEmb := Classical.choice inferInstance
    heckeSatakeIdx := fun v k ↦ (v.1, k)
    heckeSatakeLink := fun v _ k ↦ by
      have : IsCMField (CyclotomicField 5 ℚ) := cyc_isCMField 5 (by decide)
      obtain ⟨w, hw, _⟩ := arch5.exists_unique_purityWeight (by decide)
      have havg : arch5.avgWeight (Classical.choice inferInstance) = 0 := by
        rw [← arch5.weightAt_eq_avgWeight (Classical.choice inferInstance) 0, hw _ 0,
          conjSelfDual_purityWeight_zero (by decide) arch5 hw (fun _ i ↦ by fin_cases i <;> rfl)]
        norm_num
      rw [havg, show (((0 : ℚ) : ℝ) + ((2 : ℕ) : ℝ)) / 2 = 1 by norm_num, Real.rpow_one]
      simp [hecke5, AutomorphicForm.natTemperedGL3MirabolicFamily_q,
        AutomorphicForm.natTemperedGL3MirabolicFamily_satake,
        AutomorphicForm.satakeCompleteSym_smul] }
/-- Closed `0`-binder evaluation for `cycFiveGL3ConjSelfDualRep`: $2$ places, $w=0$, finrank $1$. -/
theorem cycFiveGL3ConjSelfDualRep_purity :
    Fintype.card (InfinitePlace (CyclotomicField 5 ℚ)) = 2 ∧
      cycFiveGL3ConjSelfDualRep.arch.IsPureOfWeight 0 ∧
      cycFiveGL3ConjSelfDualRep.arch.IsConjSelfDual ∧
      Module.finrank ℚ cycFiveGL3ConjSelfDualRep.cohomHecke.heckeEigenvalueField = 1 := by
  have : IsCMField (CyclotomicField 5 ℚ) := cyc_isCMField 5 (by decide)
  obtain ⟨w, hw, _⟩ := clozel_regularAlgebraic_purity (by decide : 1 ≤ 2) cycFiveGL3ConjSelfDualRep
  have hcsd : cycFiveGL3ConjSelfDualRep.arch.IsConjSelfDual := fun _ i ↦ by fin_cases i <;> rfl
  have := cycFiveGL3ConjSelfDualRep.cohomHecke.heckeEigenvalueField_finiteDimensional
  have : 0 < Module.finrank ℚ cycFiveGL3ConjSelfDualRep.cohomHecke.heckeEigenvalueField :=
    Module.finrank_pos
  exact ⟨by rw [card_infinitePlace_cyc 5 (by decide)]; decide, hw.2.2.2.2.2.2.2 hcsd ▸ hw.1, hcsd,
    le_antisymm (by simpa using hw.2.2.2.2.1) this⟩
private lemma gl2_symm_pair_bdd (a b : ℚ) (hab : a + b = 0) (u : (𝓞 (CyclotomicField 4 ℚ))ˣ) :
    ∏ v : InfinitePlace (CyclotomicField 4 ℚ), (v (u : CyclotomicField 4 ℚ)) ^
      (∑ i : Fin 2, ((![a, b] i + ![a, b] i : ℚ) : ℝ)) ≤ 1 :=
  (Finset.prod_eq_one fun _ _ ↦ by
    rw [show ∑ i : Fin 2, ((![a, b] i + ![a, b] i : ℚ) : ℝ) = 0 by
      rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have : (a : ℝ) + (b : ℝ) = 0 := by exact_mod_cast hab
      push_cast; linarith, Real.rpow_zero]).le
/-- **Drop-one sharpness (cuspidal strip)**: trivial $\mathrm{GL}_2$ sits at boundary $1$. -/
theorem gl2TrivialEisenstein_strip_obstruction :
    let mu : (CyclotomicField 4 ℚ →+* ℂ) → Fin 2 → ℤ := fun _ ↦ ![0, 0]
    let p : (CyclotomicField 4 ℚ →+* ℂ) → Fin 2 → ℚ := fun _ ↦ ![1 / 2, -1 / 2]
    let q := fun (τ : CyclotomicField 4 ℚ →+* ℂ) (i : Fin 2) ↦ p (ComplexEmbedding.conjugate τ) i
    (∀ τ, AutomorphicForm.IsDominantCoweight 2 (mu τ)) ∧
      (∀ τ, ∃ σ : Equiv.Perm (Fin 2), ∀ i, p τ i = infCharWeight (mu τ) (σ i)) ∧
      (∃ B : ℝ, ∀ u : (𝓞 (CyclotomicField 4 ℚ))ˣ,
        ∏ v : InfinitePlace (CyclotomicField 4 ℚ), (v (u : CyclotomicField 4 ℚ)) ^
          (∑ i : Fin 2, ((p v.embedding i + q v.embedding i : ℚ) : ℝ)) ≤ B) ∧
      (∀ τ, ∃ π : Equiv.Perm (Fin 2), ∀ i,
        p τ (π i) + q τ i = (∑ j : Fin 2, (p τ j + q τ j)) / 2 ∧
          q τ (π i) + p τ i = (∑ j : Fin 2, (p τ j + q τ j)) / 2) ∧
      (∀ τ, |(p τ 0 + q τ 0) - (∑ j : Fin 2, (p τ j + q τ j)) / 2| = 1) ∧
      ¬ ∃ w : ℤ, ∀ (τ : CyclotomicField 4 ℚ →+* ℂ) (i : Fin 2), p τ i + q τ i = (w : ℚ) := by
  refine ⟨fun _ ↦ dom2_of_le 0 0 le_rfl,
    fun _ ↦ ⟨Equiv.refl (Fin 2), fun i ↦ by fin_cases i <;> simp [infCharWeight, halfRho]⟩,
    ⟨1, gl2_symm_pair_bdd (1 / 2) (-1 / 2) (by norm_num)⟩,
    fun _ ↦ ⟨Fin.revPerm, fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num⟩,
    fun _ ↦ by simp [Fin.sum_univ_two]; norm_num, fun ⟨w, hw⟩ ↦ by
      let τ₀ : CyclotomicField 4 ℚ →+* ℂ := Classical.choice inferInstance
      have h0 := hw τ₀ 0; have h1 := hw τ₀ 1; norm_num at h0 h1; linarith⟩
/-- **Drop-one sharpness ($C$-algebraicity)**: complementary series $(1/4,-1/4)$ fails purity. -/
theorem gl2Complementary_algebraicity_obstruction :
    let p : (CyclotomicField 4 ℚ →+* ℂ) → Fin 2 → ℚ := fun _ ↦ ![1 / 4, -1 / 4]
    let q := fun (τ : CyclotomicField 4 ℚ →+* ℂ) (i : Fin 2) ↦ p (ComplexEmbedding.conjugate τ) i
    (∃ B : ℝ, ∀ u : (𝓞 (CyclotomicField 4 ℚ))ˣ,
      ∏ v : InfinitePlace (CyclotomicField 4 ℚ), (v (u : CyclotomicField 4 ℚ)) ^
        (∑ i : Fin 2, ((p v.embedding i + q v.embedding i : ℚ) : ℝ)) ≤ B) ∧
      (∀ τ, ∃ π : Equiv.Perm (Fin 2), ∀ i,
        p τ (π i) + q τ i = (∑ j : Fin 2, (p τ j + q τ j)) / 2 ∧
          q τ (π i) + p τ i = (∑ j : Fin 2, (p τ j + q τ j)) / 2) ∧
      (∀ τ i, |(p τ i + q τ i) - (∑ j : Fin 2, (p τ j + q τ j)) / 2| < 1) ∧
      (¬ IsCAlgebraicCoord 2 (1 / 4 : ℚ)) ∧
      ¬ ∃ w : ℤ, ∀ (τ : CyclotomicField 4 ℚ →+* ℂ) (i : Fin 2), p τ i + q τ i = (w : ℚ) := by
  refine ⟨⟨1, gl2_symm_pair_bdd (1 / 4) (-1 / 4) (by norm_num)⟩,
    fun _ ↦ ⟨Fin.revPerm, fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num⟩,
    fun _ i ↦ by fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num, fun ⟨k, hk⟩ ↦ by
      have : (4 : ℤ) * k = -1 := by exact_mod_cast (by linarith : (4 : ℚ) * (k : ℚ) = -1)
      omega, fun ⟨w, hw⟩ ↦ by
      let τ₀ : CyclotomicField 4 ℚ →+* ℂ := Classical.choice inferInstance
      have h0 := hw τ₀ 0; have h1 := hw τ₀ 1; norm_num at h0 h1; linarith⟩
/-- **Drop-one sharpness (Hermitian unitarity)**: asymmetric $\mu$ fails unitarity and purity. -/
theorem gl2NonHermitian_purity_obstruction :
    ∃ (mu : (CyclotomicField 4 ℚ →+* ℂ) → Fin 2 → ℤ)
      (p : (CyclotomicField 4 ℚ →+* ℂ) → Fin 2 → ℚ),
      let q := fun τ i ↦ p (ComplexEmbedding.conjugate τ) i
      (∀ τ, AutomorphicForm.IsDominantCoweight 2 (mu τ)) ∧
        (∀ τ, ∃ σ : Equiv.Perm (Fin 2), ∀ i, p τ i = infCharWeight (mu τ) (σ i)) ∧
        (∃ B : ℝ, ∀ u : (𝓞 (CyclotomicField 4 ℚ))ˣ,
          ∏ v : InfinitePlace (CyclotomicField 4 ℚ), (v (u : CyclotomicField 4 ℚ)) ^
            (∑ i : Fin 2, ((p v.embedding i + q v.embedding i : ℚ) : ℝ)) ≤ B) ∧
        (∀ τ i, |(p τ i + q τ i) - (∑ j : Fin 2, (p τ j + q τ j)) / 2| < 1) ∧
        (¬ ∀ τ, ∃ π : Equiv.Perm (Fin 2), ∀ i,
          p τ (π i) + q τ i = (∑ j : Fin 2, (p τ j + q τ j)) / 2) ∧
        ¬ ∃ w : ℤ, ∀ (τ : CyclotomicField 4 ℚ →+* ℂ) (i : Fin 2), p τ i + q τ i = (w : ℚ) := by
  classical
  have : IsCMField (CyclotomicField 4 ℚ) := cyc_isCMField 4 (by decide)
  let mu : (CyclotomicField 4 ℚ →+* ℂ) → Fin 2 → ℤ := fun τ ↦
    if τ = (InfinitePlace.mk τ).embedding then ![1, 0] else ![0, 0]
  let p : (CyclotomicField 4 ℚ →+* ℂ) → Fin 2 → ℚ := fun τ i ↦
    if τ = (InfinitePlace.mk τ).embedding then (![3 / 2, -1 / 2] : Fin 2 → ℚ) i
    else (![-1 / 2, 1 / 2] : Fin 2 → ℚ) i
  have hpq : ∀ τ i, p τ i + p (ComplexEmbedding.conjugate τ) i = if i = 0 then 1 else 0 :=
    fun τ i ↦ by
      rw [cm_paired_sum (fun _ ↦ (![3 / 2, -1 / 2] : Fin 2 → ℚ) i)
        (fun _ ↦ (![-1 / 2, 1 / 2] : Fin 2 → ℚ) i) (fun _ ↦ rfl) τ]; fin_cases i <;> norm_num
  refine ⟨mu, p, fun τ ↦ by dsimp only [mu]; split_ifs <;> exact dom2_of_le _ _ (by decide),
    fun τ ↦ if h : τ = (InfinitePlace.mk τ).embedding then
        ⟨Equiv.refl (Fin 2), fun i ↦ by
          simp only [mu, p, ite_eq_left h]; fin_cases i <;> simp [infCharWeight, halfRho]; norm_num⟩
      else ⟨Fin.revPerm, fun i ↦ by
          simp only [mu, p, ite_eq_right h]; fin_cases i <;> simp [infCharWeight, halfRho]⟩,
    ⟨1, fun u ↦ by
      simp_rw [fun v : InfinitePlace (CyclotomicField 4 ℚ) ↦ show ∑ i : Fin 2,
        ((p v.embedding i + p (ComplexEmbedding.conjugate v.embedding) i : ℚ) : ℝ) = 1 by
          rw [Fin.sum_univ_two, hpq v.embedding 0, hpq v.embedding 1]; norm_num]
      exact (cm_unit_prod_const_pow (1 : ℝ) u).le⟩,
    fun τ i ↦ by rw [Fin.sum_univ_two, hpq τ 0, hpq τ 1, hpq τ i]; fin_cases i <;> norm_num,
    fun hherm ↦ by
      let v₀ : InfinitePlace (CyclotomicField 4 ℚ) := Classical.choice inferInstance
      rcases hherm v₀.embedding with ⟨π, hπ⟩; have h0 := hπ 0; dsimp only at h0
      have hemb : v₀.embedding = (InfinitePlace.mk v₀.embedding).embedding := by simp
      rw [Fin.sum_univ_two, hpq v₀.embedding 0, hpq v₀.embedding 1,
        show p v₀.embedding (π 0) = (![3 / 2, -1 / 2] : Fin 2 → ℚ) (π 0) from ite_eq_left hemb,
        show p (ComplexEmbedding.conjugate v₀.embedding) 0 = -1 / 2 from
          ite_eq_right ((cm_conj_flip v₀.embedding).mp hemb)] at h0
      have hp1 : (![3 / 2, -1 / 2] : Fin 2 → ℚ) (π 0) = 1 := by norm_num at h0; linarith
      generalize π 0 = k at hp1; fin_cases k <;> norm_num at hp1,
    fun ⟨w, hw⟩ ↦ by
      let τ₀ : CyclotomicField 4 ℚ →+* ℂ := Classical.choice inferInstance
      have h0 := hw τ₀ 0; have h1 := hw τ₀ 1; simp [hpq] at h0 h1; linarith⟩
/-- **Drop-one sharpness (unit boundedness)**: skew local weights on $\mathbb{Q}(\zeta_5)$. -/
theorem cycFiveSkewWeight_unit_obstruction :
    ∃ (mu : (CyclotomicField 5 ℚ →+* ℂ) → Fin 2 → ℤ)
      (p : (CyclotomicField 5 ℚ →+* ℂ) → Fin 2 → ℚ),
      let q := fun τ i ↦ p (ComplexEmbedding.conjugate τ) i
      (∀ τ, AutomorphicForm.IsDominantCoweight 2 (mu τ)) ∧
        (∀ τ, ∃ σ : Equiv.Perm (Fin 2), ∀ i, p τ i = infCharWeight (mu τ) (σ i)) ∧
        (∀ τ, ∃ π : Equiv.Perm (Fin 2), ∀ i,
          p τ (π i) + q τ i = (∑ j : Fin 2, (p τ j + q τ j)) / 2 ∧
            q τ (π i) + p τ i = (∑ j : Fin 2, (p τ j + q τ j)) / 2) ∧
        (∀ τ i, |(p τ i + q τ i) - (∑ j : Fin 2, (p τ j + q τ j)) / 2| < 1) ∧
        (¬ ∃ B : ℝ, ∀ u : (𝓞 (CyclotomicField 5 ℚ))ˣ,
          ∏ v : InfinitePlace (CyclotomicField 5 ℚ), (v (u : CyclotomicField 5 ℚ)) ^
            (∑ i : Fin 2, ((p v.embedding i + q v.embedding i : ℚ) : ℝ)) ≤ B) ∧
        ¬ ∃ w : ℤ, ∀ (τ : CyclotomicField 5 ℚ →+* ℂ) (i : Fin 2), p τ i + q τ i = (w : ℚ) := by
  classical
  have : IsCMField (CyclotomicField 5 ℚ) := cyc_isCMField 5 (by decide)
  have : Nontrivial (InfinitePlace (CyclotomicField 5 ℚ)) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [card_infinitePlace_cyc 5 (by decide)]; decide)
  obtain ⟨v₁, v₂, hv12⟩ := exists_pair_ne (InfinitePlace (CyclotomicField 5 ℚ))
  let mu : (CyclotomicField 5 ℚ →+* ℂ) → Fin 2 → ℤ := fun τ ↦
    if InfinitePlace.mk τ = v₁ then ![0, 0] else ![1, 1]
  let p : (CyclotomicField 5 ℚ →+* ℂ) → Fin 2 → ℚ := fun τ i ↦
    if τ = (InfinitePlace.mk τ).embedding then infCharWeight (mu τ) i
    else infCharWeight (mu τ) (Fin.rev i)
  have hpq : ∀ τ i, p τ i + p (ComplexEmbedding.conjugate τ) i =
      if InfinitePlace.mk τ = v₁ then 0 else 2 := fun τ i ↦ by
    have hmu : ∀ σ, mu (ComplexEmbedding.conjugate σ) = mu σ := fun _ ↦ by
      simp only [mu, InfinitePlace.mk_conjugate_eq]
    rw [cm_paired_sum (fun σ ↦ infCharWeight (mu σ) i) (fun σ ↦ infCharWeight (mu σ) (Fin.rev i))
      (fun σ ↦ by rw [hmu σ]) τ, hmu τ]; unfold infCharWeight; rw [halfRho_rev]; dsimp only [mu]
    split_ifs <;> fin_cases i <;> simp [halfRho] <;> ring
  have havg : ∀ τ, (∑ j : Fin 2, (p τ j + p (ComplexEmbedding.conjugate τ) j)) / 2 =
      if InfinitePlace.mk τ = v₁ then 0 else 2 := fun τ ↦ by
    rw [Fin.sum_univ_two, hpq τ 0, hpq τ 1]; split_ifs <;> norm_num
  refine ⟨mu, p, fun τ ↦ by dsimp only [mu]; split_ifs <;> exact dom2_of_le _ _ le_rfl,
    fun τ ↦ if he : τ = (InfinitePlace.mk τ).embedding then
        ⟨Equiv.refl (Fin 2), fun i ↦ ite_eq_left he⟩
      else ⟨Fin.revPerm, fun i ↦ ite_eq_right he⟩,
    fun τ ↦ ⟨Equiv.refl (Fin 2), fun i ↦ by
      rw [havg τ]; exact ⟨hpq τ i, (add_comm _ _).trans (hpq τ i)⟩⟩,
    fun τ i ↦ by rw [havg τ, hpq τ i, sub_self, abs_zero]; norm_num, fun hbdd ↦ by
      have hconst := cm_place_centralWeight_const (E := CyclotomicField 5 ℚ) (fun v ↦ ∑ i : Fin 2,
        ((p v.embedding i + p (ComplexEmbedding.conjugate v.embedding) i : ℚ) : ℝ)) hbdd v₁ v₂
      simp only [Fin.sum_univ_two, hpq, InfinitePlace.mk_embedding, ↓reduceIte,
        ite_eq_right hv12.symm] at hconst; norm_num at hconst, fun ⟨w, hw⟩ ↦ by
      have h1 := hw v₁.embedding 0; have h2 := hw v₂.embedding 0
      simp [hpq, hv12.symm] at h1 h2; linarith⟩
private lemma monic_X_pow_sub_two {R : Type*} [CommRing R] [Nontrivial R] [NeZero (2 : R)]
    {m : ℕ} (hm : 1 ≤ m) : ((Polynomial.X : R[X]) ^ m - Polynomial.C 2).Monic :=
  (Polynomial.monic_X_pow m).sub_of_left (by
    rw [Polynomial.degree_X_pow, Polynomial.degree_C (NeZero.ne 2)]
    exact_mod_cast (by omega : 0 < m))
private lemma irreducible_X_pow_sub_two (m : ℕ) (hm : 1 ≤ m) :
    Irreducible ((Polynomial.X : ℚ[X]) ^ m - Polynomial.C 2) := by
  let fZ : ℤ[X] := Polynomial.X ^ m - Polynomial.C 2
  have hmonZ : fZ.Monic := monic_X_pow_sub_two hm
  have hdegZ : fZ.natDegree = m := by
    rw [show fZ = Polynomial.X ^ m - Polynomial.C 2 from rfl,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega), Polynomial.natDegree_X_pow]
  have hirrZ : Irreducible fZ := Polynomial.irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two)
    (by rw [hmonZ.leadingCoeff, Ideal.mem_span_singleton]; omega) (fun k hk ↦ by
      rw [Polynomial.degree_eq_natDegree hmonZ.ne_zero, hdegZ] at hk
      have hk_lt : k < m := WithBot.coe_lt_coe.mp hk
      rw [show fZ = Polynomial.X ^ m - Polynomial.C 2 from rfl, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, ite_eq_right (Nat.ne_of_lt hk_lt), zero_sub]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [Polynomial.coeff_C, ite_eq_right hk0, neg_zero]; exact Ideal.zero_mem _)
    (by rw [Polynomial.degree_eq_natDegree hmonZ.ne_zero, hdegZ]; exact_mod_cast (by omega : 0 < m))
    (by rw [show fZ = Polynomial.X ^ m - Polynomial.C 2 from rfl, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, ite_eq_right (by omega : 0 ≠ m), Polynomial.coeff_C_zero,
      zero_sub, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; norm_num) hmonZ.isPrimitive
  exact (show fZ.map (algebraMap ℤ ℚ) = (Polynomial.X : ℚ[X]) ^ m - Polynomial.C 2 by
    rw [show fZ = Polynomial.X ^ m - Polynomial.C 2 from rfl, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]; simp) ▸
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonZ.isPrimitive).mp hirrZ
/-- **Sharpness of rational eigenmode realization**: $\lambda(k)=2^{1/2^k}$ is integral over
$\mathbb{Z}$, has infinite field degree, and admits no rational Hecke eigenmode on any $H$. -/
theorem dyadicRootTower_not_finiteDimensional :
    let lam : ℕ → ℂ := fun k ↦ (((2 : ℝ) ^ ((1 : ℝ) / (2 ^ k : ℕ)) : ℝ) : ℂ)
    (∀ k : ℕ, IsIntegral ℤ (lam k)) ∧
      ¬ FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range lam)) ∧
      ∀ (H : Type) [AddCommGroup H] [Module ℚ H] (M : RationalHeckeEigenmode H ℕ),
        M.eigenval ≠ lam := by
  intro lam
  have hpow : ∀ k : ℕ, (lam k) ^ (2 ^ k) = (2 : ℂ) := fun k ↦ by
    have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos k).ne'
    change ((((2 : ℝ) ^ ((1 : ℝ) / (2 ^ k : ℕ))) : ℝ) : ℂ) ^ (2 ^ k) = 2
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      one_div_mul_cancel hne, Real.rpow_one]; norm_num
  have hint : ∀ k : ℕ, IsIntegral ℤ (lam k) := fun k ↦
    ⟨Polynomial.X ^ (2 ^ k) - Polynomial.C 2, monic_X_pow_sub_two (Nat.two_pow_pos k),
      by simp [hpow k]⟩
  have hnotfin : ¬ FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range lam)) := fun hfin ↦ by
    set K := IntermediateField.adjoin ℚ (Set.range lam); let d := Module.finrank ℚ K
    have hmin : minpoly ℚ (lam d) = Polynomial.X ^ (2 ^ d) - Polynomial.C 2 :=
      (minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_two (2 ^ d) (Nat.two_pow_pos d))
        (by simp [hpow d]) (monic_X_pow_sub_two (Nat.two_pow_pos d))).symm
    have hfinL : Module.finrank ℚ (IntermediateField.adjoin ℚ ({lam d} : Set ℂ)) = 2 ^ d := by
      rw [IntermediateField.adjoin.finrank (hint d).tower_top, hmin,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact Nat.two_pow_pos d),
        Polynomial.natDegree_X_pow]
    exact not_lt.mpr (hfinL ▸ Submodule.finrank_mono (show (IntermediateField.adjoin ℚ
      ({lam d} : Set ℂ)).toSubalgebra.toSubmodule ≤ K.toSubalgebra.toSubmodule from
        IntermediateField.adjoin_le_iff.mpr (by
          rintro _ rfl; exact IntermediateField.subset_adjoin ℚ (Set.range lam) ⟨d, rfl⟩)))
      Nat.lt_two_pow_self
  exact ⟨hint, hnotfin, fun H _ _ M h ↦ hnotfin (h ▸ M.heckeEigenvalueField_finiteDimensional)⟩
end PaperLib.NumberTheory.Automorphic.ClozelCohomological
