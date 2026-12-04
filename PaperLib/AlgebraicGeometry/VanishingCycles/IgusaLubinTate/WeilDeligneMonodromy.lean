/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.WeightFiltration
public import PaperLib.RepresentationTheory.Langlands.LFactor
public import PaperLib.RepresentationTheory.Langlands.TameWeilCohomology
public import PaperLib.RepresentationTheory.Langlands.WeilDeligne
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Nilpotent.Exp.Basic
import TauCeti.RingTheory.Nilpotent.Log

/-!
# Grothendieck Monodromy, Frobenius-Semisimplification, and Special Representations

Algebraic theory of Weil–Deligne representations over an arbitrary field $k$ (and char-$0$ fields
for truncated matrix logarithms and exponentials): Grothendieck $\ell$-adic quasi-unipotency for
tame inertia ($\sigma \tau \sigma^{-1} = \tau^q$, $q \ge 2$), truncated `nilpotentLog` /
`nilpotentExp` and smooth Weil–Deligne construction, Frobenius-semisimplification via
generalized-eigenspace shifting and Jordan–Chevalley decomposition, special representations
$\mathrm{Sp}(n)$ with explicit monodromy weight filtrations and local inverse $L$-factors
$1 - q^{-(n-1)} X$, Zelevinsky segment partition matching, Steinberg $\mathrm{Sp}(n)$ uniqueness,
and concrete rational witnesses for $n = 3, q = 2$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.AlgebraicGeometry.IgusaLubinTate

open Polynomial
open LinearMap (GeneralLinearGroup)
open Module (End)
open scoped BigOperators TensorProduct

/-! ### Section 1: Grothendieck Quasi-Unipotency of Tame Inertia -/

section GrothendieckQuasiUnipotency

section GeneralRing
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- $(\sigma^{-1}, \tau)$ is a tame Weil pair of parameter $q$ iff $\sigma \tau \sigma^{-1} =
\tau^q$ in $\mathrm{GL}(V)$. -/
theorem isTameWeilPair_inv_iff_conj_eq_pow (σ τ : GeneralLinearGroup k V) (q : ℕ) :
    Representation.IsTameWeilPair q ((σ⁻¹ : GeneralLinearGroup k V) : End k V) (τ : End k V) ↔
      σ * τ * σ⁻¹ = τ ^ q := by
  rw [Representation.isTameWeilPair_iff_conj, inv_inv]
  refine ⟨fun h ↦ Units.ext ?_, fun h ↦ ?_⟩
  · simpa [Units.val_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc] using h
  · have hval := congrArg (fun g : GeneralLinearGroup k V ↦ (g : End k V)) h
    simpa [Units.val_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc] using hval
end GeneralRing

section FieldEigenvalues
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- If $\sigma \tau \sigma^{-1} = \tau^q$ and $\tau v = \mu v$ ($v \neq 0$), then
$\tau(\sigma^{-1} v) = \mu^q (\sigma^{-1} v)$ and $\sigma^{-1} v \neq 0$. -/
theorem hasEigenvector_pow_of_tameComm {σ τ : GeneralLinearGroup k V} {q : ℕ}
    (hcomm : σ * τ * σ⁻¹ = τ ^ q) {μ : k} {v : V} (hv : End.HasEigenvector (τ : End k V) μ v) :
    End.HasEigenvector (τ : End k V) (μ ^ q) (((σ⁻¹ : GeneralLinearGroup k V) : End k V) v) := by
  have hpair := (isTameWeilPair_inv_iff_conj_eq_pow σ τ q).mpr hcomm
  rw [End.hasEigenvector_iff, End.mem_eigenspace_iff]
  refine ⟨by rw [hpair.apply, hv.pow_apply, map_smul], fun h0 ↦ hv.2 ?_⟩
  have h1 := congrArg (fun x ↦ (σ : End k V) x) h0; rw [map_zero] at h1
  have hmul : (σ : End k V) (((σ⁻¹ : GeneralLinearGroup k V) : End k V) v) = v := by
    change ((σ * σ⁻¹ : GeneralLinearGroup k V) : End k V) v = v; simp
  exact hmul.symm.trans h1
/-- Under $\sigma \tau \sigma^{-1} = \tau^q$, eigenvalues of $\tau$ are closed under $q$-th
powers. -/
theorem hasEigenvalue_pow_of_tameComm {σ τ : GeneralLinearGroup k V} {q : ℕ}
    (hcomm : σ * τ * σ⁻¹ = τ ^ q) {μ : k} (hμ : End.HasEigenvalue (τ : End k V) μ) :
    End.HasEigenvalue (τ : End k V) (μ ^ q) :=
  let ⟨_, hv⟩ := hμ.exists_hasEigenvector
  End.hasEigenvalue_of_hasEigenvector (hasEigenvector_pow_of_tameComm hcomm hv)
/-- Under $\sigma \tau \sigma^{-1} = \tau^q$, every eigenvalue $\mu$ of $\tau$ yields eigenvalues
$\mu^{q^r}$ for all $r \in \mathbb{N}$. -/
theorem hasEigenvalue_pow_pow_of_tameComm {σ τ : GeneralLinearGroup k V} {q : ℕ}
    (hcomm : σ * τ * σ⁻¹ = τ ^ q) {μ : k} (hμ : End.HasEigenvalue (τ : End k V) μ) (r : ℕ) :
    End.HasEigenvalue (τ : End k V) (μ ^ (q ^ r)) := by
  induction r with
  | zero => simpa using hμ
  | succ r ih => rw [pow_succ, pow_mul]; exact hasEigenvalue_pow_of_tameComm hcomm ih
/-- Explicit bound $M(q, d) = \prod_{0 \le i < j \le d} (q^j - q^i)$ for tame inertia orders. -/
def tameOrderBound (q d : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (d + 1), ∏ j ∈ Finset.Ioo i (d + 1), (q ^ j - q ^ i)
/-- Unfolding formula for `tameOrderBound`. -/
theorem tameOrderBound_def (q d : ℕ) :
    tameOrderBound q d =
      ∏ i ∈ Finset.range (d + 1), ∏ j ∈ Finset.Ioo i (d + 1), (q ^ j - q ^ i) := by rfl
/-- For every $q \ge 2$ and $d \in \mathbb{N}$, $M(q, d) > 0$. -/
theorem tameOrderBound_pos {q : ℕ} (hq : 2 ≤ q) (d : ℕ) : 0 < tameOrderBound q d := by
  rw [tameOrderBound_def]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  have hlt : q ^ i < q ^ j := Nat.pow_lt_pow_right (by omega) (Finset.mem_Ioo.mp hj).1; omega
/-- Each difference $q^j - q^i$ with $0 \le i < j \le d$ divides $M(q, d)$. -/
theorem sub_pow_dvd_tameOrderBound {q d i j : ℕ} (hij : i < j) (hj : j ≤ d) :
    (q ^ j - q ^ i) ∣ tameOrderBound q d := by
  rw [tameOrderBound_def]
  exact dvd_trans
    (Finset.dvd_prod_of_mem (fun t ↦ q ^ t - q ^ i) (Finset.mem_Ioo.mpr ⟨hij, by omega⟩))
    (Finset.dvd_prod_of_mem (fun s ↦ ∏ t ∈ Finset.Ioo s (d + 1), (q ^ t - q ^ s))
      (Finset.mem_range.mpr (by omega)))
/-- **Roots of Unity Bound for Tame Eigenvalues.** Every eigenvalue $\mu \in k$ of $\tau$ with
$\sigma \tau \sigma^{-1} = \tau^q$ ($q \ge 2$) on a $d$-dimensional space satisfies
$\mu^{M(q, d)} = 1$. -/
theorem eigenvalue_pow_tameOrderBound_eq_one [FiniteDimensional k V]
    {σ τ : GeneralLinearGroup k V} {q : ℕ} (hq : 2 ≤ q) (hcomm : σ * τ * σ⁻¹ = τ ^ q) {μ : k}
    (hμ : End.HasEigenvalue (τ : End k V) μ) :
    μ ^ tameOrderBound q (Module.finrank k V) = 1 := by
  set d := Module.finrank k V
  have hμ0 : μ ≠ 0 := by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector; intro h0
    have h1 := congrArg (fun x ↦ (((τ⁻¹ : GeneralLinearGroup k V) : End k V) x))
      (by rw [hv.apply_eq_smul, h0, zero_smul] : (τ : End k V) v = 0)
    rw [map_zero] at h1
    have hmul : (((τ⁻¹ : GeneralLinearGroup k V) : End k V) ((τ : End k V) v)) = v := by
      change ((τ⁻¹ * τ : GeneralLinearGroup k V) : End k V) v = v; simp
    exact hv.2 (hmul.symm.trans h1)
  let f : Fin (d + 1) → k := fun r ↦ μ ^ (q ^ (r : ℕ))
  have hnotinj : ¬ Function.Injective f := fun hinj ↦ by
    choose v hv using fun r : Fin (d + 1) ↦
      (hasEigenvalue_pow_pow_of_tameComm hcomm hμ r.1).exists_hasEigenvector
    have hle := (End.eigenvectors_linearIndependent' (τ : End k V) f hinj v hv
      ).fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle; omega
  rw [Function.Injective] at hnotinj; push Not at hnotinj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
  obtain ⟨i, j, hij, hj, hpow⟩ : ∃ i j : ℕ, i < j ∧ j ≤ d ∧ μ ^ (q ^ i) = μ ^ (q ^ j) := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨a.1, b.1, hlt, Nat.lt_succ_iff.mp b.2, hab_eq⟩
    · exact ⟨b.1, a.1, hgt, Nat.lt_succ_iff.mp a.2, hab_eq.symm⟩
  have hone : μ ^ (q ^ j - q ^ i) = 1 := mul_left_cancel₀ (pow_ne_zero _ hμ0) <| by
    rw [← pow_add, Nat.add_sub_of_le (Nat.pow_le_pow_right (by omega) (le_of_lt hij)),
      mul_one, ← hpow]
  obtain ⟨t, ht⟩ := sub_pow_dvd_tameOrderBound (q := q) hij hj
  rw [ht, pow_mul, hone, one_pow]
/-- Every eigenvalue of $\tau$ under $\sigma \tau \sigma^{-1} = \tau^q$ ($q \ge 2$) is a root of
unity. -/
theorem exists_pow_eq_one_of_tameComm [FiniteDimensional k V] {σ τ : GeneralLinearGroup k V}
    {q : ℕ} (hq : 2 ≤ q) (hcomm : σ * τ * σ⁻¹ = τ ^ q) {μ : k}
    (hμ : End.HasEigenvalue (τ : End k V) μ) : ∃ m : ℕ, 1 ≤ m ∧ μ ^ m = 1 :=
  ⟨tameOrderBound q (Module.finrank k V), tameOrderBound_pos hq _,
    eigenvalue_pow_tameOrderBound_eq_one hq hcomm hμ⟩
private lemma hasEigenvalue_of_isRoot_charpoly [FiniteDimensional k V]
    {f : End k V} {μ : k} (hμ : f.charpoly.IsRoot μ) : End.HasEigenvalue f μ := by
  have hdet : (algebraMap k (End k V) μ - f).det = 0 := by
    rw [← LinearMap.eval_charpoly]; exact hμ
  rw [End.hasEigenvalue_iff, End.eigenspace_def]; intro hbot
  have hinj : Function.Injective (f - μ • (1 : End k V)) := LinearMap.ker_eq_bot.mp hbot
  have hker_neg : LinearMap.ker (algebraMap k (End k V) μ - f) = ⊥ := by
    rw [LinearMap.ker_eq_bot]; intro x y hxy; apply hinj
    have hx : μ • x - f x = μ • y - f y := by simpa [Module.algebraMap_end_apply] using hxy
    have hneg : f x - μ • x = f y - μ • y := by simpa [neg_sub] using congrArg Neg.neg hx
    simpa [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] using hneg
  exact (((LinearMap.isUnit_iff_ker_eq_bot _).mpr hker_neg).map LinearMap.det).ne_zero hdet
private lemma multiset_prod_dvd_of_forall (d : ℕ) (s : Multiset k)
    (hs : ∀ μ ∈ s, X - C μ ∣ (X ^ d - 1 : k[X])) :
    (s.map fun μ ↦ X - C μ).prod ∣ (s.map fun _ ↦ (X ^ d - 1 : k[X])).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons μ t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact mul_dvd_mul (hs μ (Multiset.mem_cons_self μ t))
      (ih fun ν hν ↦ hs ν (Multiset.mem_cons_of_mem hν))
/-- Split-characteristic-polynomial case of Grothendieck quasi-unipotency. -/
theorem pow_tameOrderBound_sub_one_pow_finrank_eq_zero_of_splits [FiniteDimensional k V]
    {σ τ : GeneralLinearGroup k V} {q : ℕ} (hq : 2 ≤ q) (hcomm : σ * τ * σ⁻¹ = τ ^ q)
    (hsplit : (τ : End k V).charpoly.Splits) :
    ((τ : End k V) ^ tameOrderBound q (Module.finrank k V) - 1) ^ Module.finrank k V = 0 := by
  set f : End k V := (τ : End k V); set d := Module.finrank k V; set M := tameOrderBound q d
  have hp_monic : f.charpoly.Monic := LinearMap.charpoly_monic f
  have hcard : f.charpoly.roots.card = d := by
    rw [← hsplit.natDegree_eq_card_roots, LinearMap.charpoly_natDegree f]
  have hp_prod : f.charpoly = (f.charpoly.roots.map fun a ↦ X - C a).prod := by
    have h := hsplit.eq_prod_roots; rwa [hp_monic.leadingCoeff, map_one, one_mul] at h
  have hdvd : f.charpoly ∣ (X ^ M - 1 : k[X]) ^ d := by
    rw [hp_prod, ← hcard, ← Multiset.prod_replicate, ← Multiset.map_const']
    exact multiset_prod_dvd_of_forall M f.charpoly.roots fun a ha ↦ by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
        eigenvalue_pow_tameOrderBound_eq_one hq hcomm
          (hasEigenvalue_of_isRoot_charpoly ((Polynomial.mem_roots hp_monic.ne_zero).mp ha)),
        sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  have haeval := congrArg (Polynomial.aeval f) hQ
  simp only [map_pow, map_sub, map_one, aeval_X, map_mul] at haeval
  rw [LinearMap.aeval_self_charpoly f, zero_mul] at haeval; exact haeval
/-- Unconditional Grothendieck quasi-unipotency identity over an arbitrary field $k$. -/
theorem pow_tameOrderBound_sub_one_pow_finrank_eq_zero [FiniteDimensional k V]
    {σ τ : GeneralLinearGroup k V} {q : ℕ} (hq : 2 ≤ q) (hcomm : σ * τ * σ⁻¹ = τ ^ q) :
    ((τ : End k V) ^ tameOrderBound q (Module.finrank k V) - 1) ^ Module.finrank k V = 0 := by
  let K := AlgebraicClosure k; let d := Module.finrank k V
  let b : Module.Basis (Fin d) k V := Module.finBasis k V
  let φ : End k V →+* End K (Fin d → K) :=
    (Matrix.toLinAlgEquiv (Pi.basisFun K (Fin d))).toRingHom.comp
      (((algebraMap k K).mapMatrix).comp (LinearMap.toMatrixAlgEquiv b).toRingHom)
  have hmap_inj : Function.Injective ((algebraMap k K).mapMatrix :
      Matrix (Fin d) (Fin d) k → Matrix (Fin d) (Fin d) K) := fun A B hAB ↦ by
    ext i j; exact (algebraMap k K).injective (congrFun (congrFun hAB i) j)
  have hφ_inj : Function.Injective φ :=
    (Matrix.toLinAlgEquiv (Pi.basisFun K (Fin d))).injective.comp
      (hmap_inj.comp (LinearMap.toMatrixAlgEquiv b).injective)
  let σ' : GeneralLinearGroup K (Fin d → K) := Units.map φ.toMonoidHom σ
  let τ' : GeneralLinearGroup K (Fin d → K) := Units.map φ.toMonoidHom τ
  have hcomm' : σ' * τ' * σ'⁻¹ = τ' ^ q := by
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, hcomm]
  have hzero' := pow_tameOrderBound_sub_one_pow_finrank_eq_zero_of_splits hq hcomm'
    (IsAlgClosed.splits _)
  rw [Module.finrank_fin_fun K] at hzero'
  apply hφ_inj; rw [map_zero]; simpa [τ', map_pow, map_sub, map_one] using hzero'
/-- **Grothendieck $\ell$-adic Quasi-Unipotency Theorem.** Over an arbitrary field $k$, if
$\sigma, \tau \in \mathrm{GL}(V)$ satisfy $\sigma \tau \sigma^{-1} = \tau^q$ ($q \ge 2$) on a
finite-dimensional space $V$, then there exists $M \ge 1$ such that $\tau^M$ is unipotent with
$(\tau^M - 1)^{\dim_k V} = 0$ and $\chi_{\tau^M}(X) = (X - 1)^{\dim_k V}$. -/
theorem grothendieck_quasi_unipotent [FiniteDimensional k V] {σ τ : GeneralLinearGroup k V}
    {q : ℕ} (hq : 2 ≤ q) (hcomm : σ * τ * σ⁻¹ = τ ^ q) :
    ∃ M : ℕ, 1 ≤ M ∧
      (((τ ^ M : GeneralLinearGroup k V) : End k V) - 1) ^ Module.finrank k V = 0 ∧
      IsNilpotent (((τ ^ M : GeneralLinearGroup k V) : End k V) - 1) ∧
      ((τ ^ M : GeneralLinearGroup k V) : End k V).charpoly = (X - 1) ^ Module.finrank k V := by
  have hpow : (((τ ^ tameOrderBound q (Module.finrank k V) : GeneralLinearGroup k V) :
      End k V) - 1) ^ Module.finrank k V = 0 := by
    simpa using pow_tameOrderBound_sub_one_pow_finrank_eq_zero hq hcomm
  refine ⟨tameOrderBound q (Module.finrank k V), tameOrderBound_pos hq _, hpow,
    ⟨Module.finrank k V, hpow⟩, ?_⟩
  exact (GeneralLinearGroup.isUnipotent_iff_charpoly _).mp
    ((GeneralLinearGroup.isUnipotent_def _).mpr ⟨Module.finrank k V, hpow⟩)

end FieldEigenvalues
end GrothendieckQuasiUnipotency

/-! ### Section 2: Truncated Matrix Logarithm, Exponential, and Weil–Deligne Construction -/

section TruncatedLogExp

section TruncatedDefs
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Truncated matrix logarithm $\log_d(U) = \sum_{j=1}^{d-1} \frac{(-1)^{j-1}}{j} (U - 1)^j$. -/
noncomputable def nilpotentLog (d : ℕ) (U : End k V) : End k V :=
  ∑ j ∈ Finset.Ico 1 d, (((-1 : k) ^ (j - 1)) / (j : k)) • (U - 1) ^ j
/-- Unfolding identity for `nilpotentLog`. -/
theorem nilpotentLog_def (d : ℕ) (U : End k V) :
    nilpotentLog d U =
      ∑ j ∈ Finset.Ico 1 d, (((-1 : k) ^ (j - 1)) / (j : k)) • (U - 1) ^ j := by rfl
/-- Truncated matrix exponential $\exp_d(N) = \sum_{j=0}^{d-1} \frac{1}{j!} N^j$. -/
noncomputable def nilpotentExp (d : ℕ) (N : End k V) : End k V :=
  ∑ j ∈ Finset.range d, ((Nat.factorial j : k)⁻¹) • N ^ j
/-- Unfolding identity for `nilpotentExp`. -/
theorem nilpotentExp_def (d : ℕ) (N : End k V) :
    nilpotentExp d N = ∑ j ∈ Finset.range d, ((Nat.factorial j : k)⁻¹) • N ^ j := by rfl
@[simp, grind =] theorem nilpotentLog_one (d : ℕ) : nilpotentLog d (1 : End k V) = 0 := by
  rw [nilpotentLog_def]
  exact Finset.sum_eq_zero fun j hj ↦ by
    have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
    simp [sub_self, zero_pow hj1]
@[simp, grind =] theorem nilpotentExp_zero {d : ℕ} (hd : 1 ≤ d) :
    nilpotentExp d (0 : End k V) = 1 := by
  rw [nilpotentExp_def, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0; simp [zero_pow hj0]
  · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
/-- If $U - 1$ is nilpotent, then $\log_d(U)$ is nilpotent. -/
theorem isNilpotent_nilpotentLog {d : ℕ} {U : End k V} (hU : IsNilpotent (U - 1)) :
    IsNilpotent (nilpotentLog d U) := by
  have hfac : nilpotentLog d U =
      (U - 1) * ∑ j ∈ Finset.Ico 1 d, (((-1 : k) ^ (j - 1)) / (j : k)) • (U - 1) ^ (j - 1) := by
    rw [nilpotentLog_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel (Finset.mem_Ico.mp hj).1]
  rw [hfac]
  exact (Commute.sum_right _ _ _ fun _ _ ↦
    ((Commute.refl (U - 1)).pow_right _).smul_right _).isNilpotent_mul_right hU
private lemma conj_pow_end (σ : GeneralLinearGroup k V) (f : End k V) (j : ℕ) :
    (σ : End k V) * f ^ j * ((σ⁻¹ : GeneralLinearGroup k V) : End k V) =
      ((σ : End k V) * f * ((σ⁻¹ : GeneralLinearGroup k V) : End k V)) ^ j := by
  induction j with
  | zero => simp [Units.mul_inv]
  | succ j ih =>
    rw [pow_succ, pow_succ, ← ih]
    calc (σ : End k V) * (f ^ j * f) * ((σ⁻¹ : GeneralLinearGroup k V) : End k V)
        = (σ : End k V) * f ^ j * (((σ⁻¹ : GeneralLinearGroup k V) : End k V) * (σ : End k V)) *
            f * ((σ⁻¹ : GeneralLinearGroup k V) : End k V) := by
            rw [Units.inv_mul]; simp [mul_assoc]
      _ = _ := by simp [mul_assoc]
/-- Conjugation equivariance of `nilpotentLog` under $\sigma \in \mathrm{GL}(V)$. -/
theorem conj_nilpotentLog (d : ℕ) (σ : GeneralLinearGroup k V) (U : End k V) :
    (σ : End k V) ∘ₗ nilpotentLog d U ∘ₗ ((σ⁻¹ : GeneralLinearGroup k V) : End k V) =
      nilpotentLog d ((σ : End k V) ∘ₗ U ∘ₗ ((σ⁻¹ : GeneralLinearGroup k V) : End k V)) := by
  have hsub : (σ : End k V) * (U - 1) * ((σ⁻¹ : GeneralLinearGroup k V) : End k V) =
      (σ : End k V) * U * ((σ⁻¹ : GeneralLinearGroup k V) : End k V) - 1 := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
  change (σ : End k V) * (nilpotentLog d U * ((σ⁻¹ : GeneralLinearGroup k V) : End k V)) = _
  rw [nilpotentLog_def, nilpotentLog_def, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, conj_pow_end, hsub]; rfl
/-- Conjugation equivariance of `nilpotentExp` under $\sigma \in \mathrm{GL}(V)$. -/
theorem conj_nilpotentExp (d : ℕ) (σ : GeneralLinearGroup k V) (N : End k V) :
    (σ : End k V) ∘ₗ nilpotentExp d N ∘ₗ ((σ⁻¹ : GeneralLinearGroup k V) : End k V) =
      nilpotentExp d ((σ : End k V) ∘ₗ N ∘ₗ ((σ⁻¹ : GeneralLinearGroup k V) : End k V)) := by
  change (σ : End k V) * (nilpotentExp d N * ((σ⁻¹ : GeneralLinearGroup k V) : End k V)) = _
  rw [nilpotentExp_def, nilpotentExp_def, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, conj_pow_end]; rfl
private lemma pow_sub_one_pow_eq_zero {d : ℕ} {U : End k V} (hU : (U - 1) ^ d = 0) (q : ℕ) :
    (U ^ q - 1) ^ d = 0 := by
  have hfac : U ^ q - 1 = (U - 1) * (∑ i ∈ Finset.range q, U ^ i) := by
    rw [← Representation.tameNormOp_def]; exact (Representation.sub_one_mul_tameNormOp q U).symm
  have hcomm : Commute (U - 1) (∑ i ∈ Finset.range q, U ^ i) :=
    Commute.sum_right _ _ _ fun i _ ↦
      ((Commute.refl U).sub_left (Commute.one_left U)).pow_right i
  rw [hfac, hcomm.mul_pow, hU, zero_mul]
private lemma commute_nilpotentExp_self (d : ℕ) (N : End k V) (c : k) :
    Commute (nilpotentExp d (c • N)) N := by
  rw [nilpotentExp_def]
  exact Commute.sum_left _ _ _ fun j _ ↦
    ((Commute.smul_left (Commute.refl N) c).pow_left j).smul_left _
private lemma tame_cocycle_one {W : Type*} [Group W] {χ : W →* kˣ} {t : W → k}
    (ht : ∀ w₁ w₂ : W, t (w₁ * w₂) = (((χ w₂)⁻¹ : kˣ) : k) * t w₁ + t w₂) : t 1 = 0 := by
  have h := ht 1 1; simp only [mul_one, map_one, inv_one, Units.val_one, one_mul] at h
  exact (add_left_cancel (by simpa using h : t 1 + 0 = t 1 + t 1)).symm

end TruncatedDefs

section CharZeroProps
variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

private lemma nilpotentLog_eq_isNilpotent_log_aux
    [Algebra ℚ (End k V)] [IsScalarTower ℚ k (End k V)] {d : ℕ} {U : End k V}
    (hU : (U - 1) ^ d = 0) : nilpotentLog d U = IsNilpotent.log U := by
  rw [nilpotentLog_def, IsNilpotent.log_eq_sum hU]
  cases d with
  | zero => simp
  | succ d =>
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos d)]
    have h0 : (((-1 : ℚ) ^ (0 + 1) / (0 : ℕ)) : ℚ) • (U - 1) ^ 0 = 0 := by simp
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hpow : (-1 : k) ^ (j + 1) = (-1 : k) ^ (j - 1) := by
      have : j + 1 = (j - 1) + 2 := by omega
      rw [this, pow_add]; norm_num
    rw [← algebraMap_smul k (((-1 : ℚ) ^ (j + 1) / (j : ℚ)))]; simp [map_div₀, map_pow, hpow]
private lemma nilpotentExp_eq_isNilpotent_exp_aux
    [Algebra ℚ (End k V)] [IsScalarTower ℚ k (End k V)] {d : ℕ} {N : End k V} (hN : N ^ d = 0) :
    nilpotentExp d N = IsNilpotent.exp N := by
  rw [nilpotentExp_def, IsNilpotent.exp_eq_sum hN]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← algebraMap_smul k ((j.factorial : ℚ)⁻¹)]; simp
/-- If $(U - 1)^d = 0$, then $\log_d(U)^d = 0$. -/
theorem nilpotentLog_pow_eq_zero {d : ℕ} {U : End k V} (hU : (U - 1) ^ d = 0) :
    nilpotentLog d U ^ d = 0 := by
  let _ : Algebra ℚ (End k V) := Algebra.compHom (End k V) (algebraMap ℚ k)
  let _ : IsScalarTower ℚ k (End k V) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [nilpotentLog_eq_isNilpotent_log_aux hU]; exact IsNilpotent.pow_log_eq_zero hU
/-- If $(U - 1)^d = 0$, then $\exp_d(\log_d(U)) = U$. -/
theorem nilpotentExp_nilpotentLog {d : ℕ} {U : End k V} (hU : (U - 1) ^ d = 0) :
    nilpotentExp d (nilpotentLog d U) = U := by
  let _ : Algebra ℚ (End k V) := Algebra.compHom (End k V) (algebraMap ℚ k)
  let _ : IsScalarTower ℚ k (End k V) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [nilpotentExp_eq_isNilpotent_exp_aux (nilpotentLog_pow_eq_zero hU),
    nilpotentLog_eq_isNilpotent_log_aux hU]; exact IsNilpotent.exp_log ⟨d, hU⟩
/-- If $N^d = 0$, then $\log_d(\exp_d(N)) = N$. -/
theorem nilpotentLog_nilpotentExp {d : ℕ} {N : End k V} (hN : N ^ d = 0) :
    nilpotentLog d (nilpotentExp d N) = N := by
  let _ : Algebra ℚ (End k V) := Algebra.compHom (End k V) (algebraMap ℚ k)
  let _ : IsScalarTower ℚ k (End k V) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [nilpotentExp_eq_isNilpotent_exp_aux hN,
    nilpotentLog_eq_isNilpotent_log_aux (IsNilpotent.pow_exp_sub_one_eq_zero hN)]
  exact IsNilpotent.log_exp ⟨d, hN⟩
/-- Additivity of `nilpotentExp` on commuting nilpotent operators of index $\le d$. -/
theorem nilpotentExp_add_of_commute {d : ℕ} {N₁ N₂ : End k V} (hcomm : Commute N₁ N₂)
    (h₁ : N₁ ^ d = 0) (h₂ : N₂ ^ d = 0) (h₁₂ : (N₁ + N₂) ^ d = 0) :
    nilpotentExp d (N₁ + N₂) = nilpotentExp d N₁ * nilpotentExp d N₂ := by
  let _ : Algebra ℚ (End k V) := Algebra.compHom (End k V) (algebraMap ℚ k)
  let _ : IsScalarTower ℚ k (End k V) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [nilpotentExp_eq_isNilpotent_exp_aux h₁₂, nilpotentExp_eq_isNilpotent_exp_aux h₁,
    nilpotentExp_eq_isNilpotent_exp_aux h₂]; exact IsNilpotent.exp_add_of_commute hcomm ⟨d, h₁⟩ ⟨d,
      h₂⟩
/-- Multiplicativity of `nilpotentLog` on commuting unipotent operators of index $\le d$. -/
theorem nilpotentLog_mul_of_commute {d : ℕ} {U₁ U₂ : End k V} (hcomm : Commute U₁ U₂)
    (h₁ : (U₁ - 1) ^ d = 0) (h₂ : (U₂ - 1) ^ d = 0) (h₁₂ : (U₁ * U₂ - 1) ^ d = 0) :
    nilpotentLog d (U₁ * U₂) = nilpotentLog d U₁ + nilpotentLog d U₂ := by
  let _ : Algebra ℚ (End k V) := Algebra.compHom (End k V) (algebraMap ℚ k)
  let _ : IsScalarTower ℚ k (End k V) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [nilpotentLog_eq_isNilpotent_log_aux h₁₂, nilpotentLog_eq_isNilpotent_log_aux h₁,
    nilpotentLog_eq_isNilpotent_log_aux h₂]; exact IsNilpotent.log_mul_of_commute hcomm ⟨d, h₁⟩ ⟨d,
      h₂⟩
/-- Power rule: if $(U - 1)^d = 0$, then $\log_d(U^q) = q \cdot \log_d(U)$ for all $q$. -/
theorem nilpotentLog_pow {d : ℕ} {U : End k V} (hU : (U - 1) ^ d = 0) (q : ℕ) :
    nilpotentLog d (U ^ q) = (q : k) • nilpotentLog d U := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, nilpotentLog_mul_of_commute (Commute.pow_self U q)
      (pow_sub_one_pow_eq_zero hU q) hU (by rw [← pow_succ]; exact pow_sub_one_pow_eq_zero hU _),
      ih, Nat.cast_succ, add_smul, one_smul]
/-- **Monodromy Operator from a Tame Generator.** If $\Phi^{-1} \sigma_0 \Phi = \sigma_0^q$ and
$(\rho(\sigma_0) - 1)^d = 0$, then $N = \log_d(\rho(\sigma_0))$ is nilpotent and satisfies
$\rho(\Phi) N \rho(\Phi)^{-1} = q^{-1} N$. -/
theorem monodromy_conj_of_tame_generator {G : Type*} [Group G] (ρ : Representation k G V)
    {Φ σ₀ : G} {q d : ℕ} (hq : (q : k) ≠ 0) (htame : Φ⁻¹ * σ₀ * Φ = σ₀ ^ q)
    (hunip : (ρ σ₀ - 1) ^ d = 0) :
    IsNilpotent (nilpotentLog d (ρ σ₀)) ∧
      ρ Φ ∘ₗ nilpotentLog d (ρ σ₀) ∘ₗ ρ Φ⁻¹ = (q : k)⁻¹ • nilpotentLog d (ρ σ₀) := by
  refine ⟨isNilpotent_nilpotentLog ⟨d, hunip⟩, ?_⟩
  let gΦ : GeneralLinearGroup k V := Representation.asGroupHom ρ Φ
  have hρtame : ((gΦ⁻¹ : GeneralLinearGroup k V) : End k V) ∘ₗ ρ σ₀ ∘ₗ (gΦ : End k V) =
      (ρ σ₀) ^ q := by
    change ρ Φ⁻¹ * (ρ σ₀ * ρ Φ) = (ρ σ₀) ^ q
    rw [← mul_assoc, ← map_mul, ← map_mul, htame, map_pow]
  have hconj_inv := conj_nilpotentLog d gΦ⁻¹ (ρ σ₀)
  rw [inv_inv, hρtame, nilpotentLog_pow hunip q] at hconj_inv
  have hconj : ρ Φ ∘ₗ nilpotentLog d (ρ σ₀) ∘ₗ ρ Φ⁻¹ =
      (q : k)⁻¹ • (ρ Φ ∘ₗ ((q : k) • nilpotentLog d (ρ σ₀)) ∘ₗ ρ Φ⁻¹) := by
    ext v; simp [smul_smul, inv_mul_cancel₀ hq]
  rw [hconj, ← hconj_inv]
  have hg1 : (gΦ : End k V) = ρ Φ := rfl
  have hg2 : ((gΦ⁻¹ : GeneralLinearGroup k V) : End k V) = ρ Φ⁻¹ := rfl
  ext v; simp [hg1, hg2]

section WeilDeligneRepConstruction
variable {W : Type*} [Group W] (ρ : Representation k W V) (χ : W →* kˣ) (N : End k V)
  (d : ℕ) (hd : 1 ≤ d) (hNd : N ^ d = 0) (hN : ρ.IsMonodromy χ N) (t : W → k)
  (ht : ∀ w₁ w₂ : W, t (w₁ * w₂) = (((χ w₂)⁻¹ : kˣ) : k) * t w₁ + t w₂)
/-- The untwisted Weil–Deligne representation $r(w) = \rho(w) \circ \exp_d(-t(w) N)$. -/
noncomputable def weilDeligneRep : Representation k W V where
  toFun w := ρ w ∘ₗ nilpotentExp d (-(t w) • N)
  map_one' := by
    rw [map_one, tame_cocycle_one ht, neg_zero, zero_smul, nilpotentExp_zero hd]; ext v; simp
  map_mul' w₁ w₂ := by
    have hconjN : ρ w₂⁻¹ ∘ₗ (-(t w₁) • N) ∘ₗ ρ w₂ = (-((((χ w₂)⁻¹ : kˣ) : k) * t w₁)) • N := by
      ext v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, hN.apply_rho_apply,
        Representation.inv_self_apply, smul_smul]
      congr 1; ring
    let g₂ : GeneralLinearGroup k V := Representation.asGroupHom ρ w₂
    set A := nilpotentExp d ((-((((χ w₂)⁻¹ : kˣ) : k) * t w₁)) • N)
    set B := nilpotentExp d (-(t w₂) • N)
    set C := nilpotentExp d (-(t w₁) • N)
    have hswap : C ∘ₗ ρ w₂ = ρ w₂ ∘ₗ A := by
      have hc := conj_nilpotentExp d g₂⁻¹ (-(t w₁) • N); rw [inv_inv] at hc
      have hce : ρ w₂⁻¹ ∘ₗ C ∘ₗ ρ w₂ = A := by
        change ((g₂⁻¹ : GeneralLinearGroup k V) : End k V) ∘ₗ C ∘ₗ (g₂ : End k V) = A
        rw [hc]; exact congrArg (nilpotentExp d) hconjN
      ext v; simpa using congrArg (fun f : End k V ↦ ρ w₂ (f v)) hce
    have hpow : ∀ c : k, (c • N) ^ d = 0 := fun c ↦ by rw [_root_.smul_pow, hNd, smul_zero]
    have hadd : (-((((χ w₂)⁻¹ : kˣ) : k) * t w₁)) • N + (-(t w₂) • N) = -(t (w₁ * w₂)) • N := by
      rw [← add_smul, ht w₁ w₂]; congr 1; ring
    have hexp_mul := nilpotentExp_add_of_commute
      (((Commute.refl N).smul_left _).smul_right _) (hpow _) (hpow _) (by rw [hadd]; exact hpow _)
    rw [hadd] at hexp_mul
    change ρ (w₁ * w₂) ∘ₗ nilpotentExp d (-(t (w₁ * w₂)) • N) = (ρ w₁ ∘ₗ C) ∘ₗ (ρ w₂ ∘ₗ B)
    rw [map_mul, End.mul_eq_comp, hexp_mul, End.mul_eq_comp]
    calc (ρ w₁ ∘ₗ ρ w₂) ∘ₗ (A ∘ₗ B)
        = ρ w₁ ∘ₗ (ρ w₂ ∘ₗ A) ∘ₗ B := by simp only [LinearMap.comp_assoc]
      _ = ρ w₁ ∘ₗ (C ∘ₗ ρ w₂) ∘ₗ B := by rw [← hswap]
      _ = (ρ w₁ ∘ₗ C) ∘ₗ (ρ w₂ ∘ₗ B) := by simp only [LinearMap.comp_assoc]
@[simp, grind =] theorem weilDeligneRep_apply (w : W) :
    weilDeligneRep ρ χ N d hd hNd hN t ht w = ρ w ∘ₗ nilpotentExp d (-(t w) • N) := by rfl
/-- The untwisted pair $(r, N)$ satisfies the $\chi$-monodromy relation. -/
theorem isMonodromy_weilDeligneRep :
    (weilDeligneRep ρ χ N d hd hNd hN t ht).IsMonodromy χ N := by
  rw [Representation.isMonodromy_iff]; intro w; rw [weilDeligneRep_apply]
  have hcomm : nilpotentExp d (-(t w) • N) ∘ₗ N = N ∘ₗ nilpotentExp d (-(t w) • N) :=
    commute_nilpotentExp_self d N (-(t w))
  rw [LinearMap.comp_assoc, hcomm, ← LinearMap.comp_assoc,
    (Representation.isMonodromy_iff.mp hN) w, LinearMap.smul_comp, LinearMap.comp_assoc]
/-- The untwisted pair $(r, N)$ is a Weil–Deligne representation relative to $\chi$. -/
theorem isWeilDeligne_weilDeligneRep :
    (weilDeligneRep ρ χ N d hd hNd hN t ht).IsWeilDeligne χ N :=
  Representation.isWeilDeligne_iff.mpr
    ⟨⟨d, hNd⟩, isMonodromy_weilDeligneRep ρ χ N d hd hNd hN t ht⟩
/-- **Smooth Weil–Deligne Structure of the Untwisted Pair.** If $\rho(\sigma) =
\exp_d(t(\sigma) N)$ on an open subgroup $I_1 \le W$, then $r|_{I_1} = 1$ and $(r, N)$ is a smooth
Weil–Deligne representation. -/
theorem isSmoothWeilDeligne_weilDeligneRep [TopologicalSpace W]
    (I₁ : OpenSubgroup W) (hI₁ : ∀ σ ∈ I₁, ρ σ = nilpotentExp d (t σ • N)) :
    (∀ σ ∈ I₁, weilDeligneRep ρ χ N d hd hNd hN t ht σ = 1) ∧
      (weilDeligneRep ρ χ N d hd hNd hN t ht).IsSmoothWeilDeligne χ N := by
  have htriv : ∀ σ ∈ I₁, weilDeligneRep ρ χ N d hd hNd hN t ht σ = 1 := fun σ hσ ↦ by
    rw [weilDeligneRep_apply, hI₁ σ hσ, ← End.mul_eq_comp]
    have hpow : ∀ c : k, (c • N) ^ d = 0 := fun c ↦ by rw [_root_.smul_pow, hNd, smul_zero]
    have hsum : t σ • N + -(t σ) • N = 0 := by rw [← add_smul, add_neg_cancel, zero_smul]
    rw [← nilpotentExp_add_of_commute (((Commute.refl N).smul_left _).smul_right _)
      (hpow _) (hpow _) (by rw [hsum]; exact zero_pow (by omega)), hsum, nilpotentExp_zero hd]
  refine ⟨htriv, Representation.isSmoothWeilDeligne_iff.mpr ⟨?_,
    isWeilDeligne_weilDeligneRep ρ χ N d hd hNd hN t ht⟩⟩
  rw [Representation.isSmooth_iff]
  exact fun _ ↦ ⟨I₁, fun σ hσ ↦ by rw [htriv σ hσ, one_apply_eq_self]⟩

end WeilDeligneRepConstruction
end CharZeroProps
end TruncatedLogExp

/-! ### Section 3: Frobenius-Semisimplification -/

section FrobeniusSemisimplification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Multiplicative Jordan decomposition $\Phi = \Phi_s \Phi_u$ on generalized eigenspaces. -/
structure HasJordanDecomposition (Φ Φs Φu : End k V) : Prop where
  mul_eq : Φ = Φs * Φu
  comm : Commute Φs Φu
  isUnit_s : IsUnit Φs
  isNilpotent_u_sub_one : IsNilpotent (Φu - 1)
  apply_genEigenspace : ∀ (μ : k) (m : ℕ) (v : V),
    v ∈ LinearMap.ker ((Φ - μ • 1) ^ m) → Φs v = μ • v
  iSup_genEigenspace : ⨆ (μ : k) (m : ℕ), LinearMap.ker ((Φ - μ • 1) ^ m) = ⊤
private lemma pow_restrict_coe {W : Submodule k V} {f : End k V}
    (hf : ∀ x ∈ W, f x ∈ W) (r : ℕ) (x : W) : ((f.restrict hf ^ r) x : V) = (f ^ r) x.1 := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', pow_succ', mul_apply_eq_comp,
    mul_apply_eq_comp]; exact congrArg f ih
/-- Over an algebraically closed field $k$ on a finite-dimensional space $V$, every
$\Phi \in \mathrm{GL}(V)$ satisfies `HasJordanDecomposition` with its canonical multiplicative
Jordan–Chevalley components $(\Phi_s, \Phi_u)$. -/
theorem hasJordanDecomposition_of_isAlgClosed [IsAlgClosed k] [FiniteDimensional k V]
    (Φ : GeneralLinearGroup k V) :
    HasJordanDecomposition (Φ : End k V)
      ((GeneralLinearGroup.semisimplePart Φ : GeneralLinearGroup k V) : End k V)
      ((GeneralLinearGroup.unipotentPart Φ : GeneralLinearGroup k V) : End k V) := by
  let Φs := GeneralLinearGroup.semisimplePart Φ
  let Φu := GeneralLinearGroup.unipotentPart Φ
  have hmul : (Φ : End k V) = (Φs : End k V) * (Φu : End k V) :=
    (congrArg (fun g : GeneralLinearGroup k V ↦ (g : End k V))
      (GeneralLinearGroup.semisimplePart_mul_unipotentPart Φ)).symm
  have hcomm_su : Commute (Φs : End k V) (Φu : End k V) :=
    congrArg (fun g : GeneralLinearGroup k V ↦ (g : End k V))
      (GeneralLinearGroup.commute_semisimplePart_unipotentPart Φ)
  have hcomm_Φs : Commute (Φ : End k V) (Φs : End k V) :=
    hmul ▸ Commute.mul_left (Commute.refl _) hcomm_su.symm
  have hcomm_Φu : Commute (Φ : End k V) (Φu : End k V) :=
    hmul ▸ Commute.mul_left hcomm_su (Commute.refl _)
  have hss : End.IsSemisimple (Φs : End k V) :=
    (GeneralLinearGroup.isSemisimple_def Φs).mp (GeneralLinearGroup.isSemisimple_semisimplePart Φ)
  have hunip : IsNilpotent ((Φu : End k V) - 1) :=
    (GeneralLinearGroup.isUnipotent_def Φu).mp (GeneralLinearGroup.isUnipotent_unipotentPart Φ)
  refine ⟨hmul, hcomm_su, Units.isUnit Φs, hunip, ?_, ?_⟩
  · intro μ m v hv
    let W : Submodule k V := End.genEigenspace (Φ : End k V) μ m
    have hW_eq : W = LinearMap.ker (((Φ : End k V) - μ • 1) ^ m) := End.genEigenspace_nat
    have hW_Φ : ∀ x ∈ W, (Φ : End k V) x ∈ W := fun _ hx ↦
      End.mapsTo_genEigenspace_of_comm (Commute.refl (Φ : End k V)) μ m hx
    have hW_s : ∀ x ∈ W, (Φs : End k V) x ∈ W := fun _ hx ↦
      End.mapsTo_genEigenspace_of_comm hcomm_Φs μ m hx
    have hW_u : ∀ x ∈ W, (Φu : End k V) x ∈ W := fun _ hx ↦
      End.mapsTo_genEigenspace_of_comm hcomm_Φu μ m hx
    let rΦ := (Φ : End k V).restrict hW_Φ
    let rs := (Φs : End k V).restrict hW_s
    let ru := (Φu : End k V).restrict hW_u
    have hrs_ss : End.IsSemisimple (rs - algebraMap k (End k W) μ) := by
      rw [End.isSemisimple_sub_algebraMap_iff]; exact hss.restrict hW_s
    have hrΦ_nil : IsNilpotent (rΦ - algebraMap k (End k W) μ) := by
      have hW_Φμ : ∀ x ∈ W, ((Φ : End k V) - μ • 1) x ∈ W := fun x hx ↦
        W.sub_mem (hW_Φ x hx) (W.smul_mem μ hx)
      have heq : rΦ - algebraMap k (End k W) μ = ((Φ : End k V) - μ • 1).restrict hW_Φμ := by
        ext ⟨x, hx⟩; simp [rΦ, Module.algebraMap_end_apply]
      refine ⟨m, ?_⟩
      rw [heq]; ext ⟨x, hx⟩; rw [pow_restrict_coe]; exact LinearMap.mem_ker.mp (hW_eq ▸ hx)
    have hru_nil : IsNilpotent (ru - 1) := by
      obtain ⟨r, hr⟩ := hunip
      have hW_u1 : ∀ x ∈ W, ((Φu : End k V) - 1) x ∈ W := fun x hx ↦ W.sub_mem (hW_u x hx) hx
      have heq : ru - 1 = ((Φu : End k V) - 1).restrict hW_u1 := by ext ⟨x, hx⟩; simp [ru]
      exact ⟨r, by rw [heq]; ext ⟨x, hx⟩; rw [pow_restrict_coe, hr]; rfl⟩
    have hcomm_rsu : Commute rs ru := by ext ⟨x, _⟩; exact LinearMap.congr_fun hcomm_su x
    have hcomm_rΦs : Commute rΦ rs := by ext ⟨x, _⟩; exact LinearMap.congr_fun hcomm_Φs x
    have hcomm_rΦu : Commute rΦ ru := by ext ⟨x, _⟩; exact LinearMap.congr_fun hcomm_Φu x
    have hrmul : rΦ = rs * ru := by ext ⟨x, _⟩; exact LinearMap.congr_fun hmul x
    have hzero : rs - algebraMap k (End k W) μ = 0 :=
      End.eq_zero_of_isNilpotent_isSemisimple
        (by
          rw [show rs - algebraMap k (End k W) μ =
              (rΦ - algebraMap k (End k W) μ) - rs * (ru -
                1) by rw [mul_sub, mul_one, ← hrmul]; abel]
          exact ((hcomm_rΦs.mul_right (hcomm_rΦu.sub_right (Commute.one_right _))).sub_left
            (Algebra.commute_algebraMap_left μ _)).isNilpotent_sub hrΦ_nil
            ((hcomm_rsu.sub_right (Commute.one_right _)).isNilpotent_mul_left hru_nil)) hrs_ss
    have hsub := congrArg (fun f : End k W ↦ (f ⟨v, hW_eq.symm ▸ hv⟩ : V)) hzero
    exact sub_eq_zero.mp (by simpa [rs, Module.algebraMap_end_apply] using hsub)
  · rw [← End.iSup_maxGenEigenspace_eq_top (Φ : End k V)]
    refine iSup_congr fun μ ↦ ?_
    rw [← End.iSup_genEigenspace_eq]
    exact iSup_congr fun _ ↦ (End.genEigenspace_nat (f := (Φ : End k V))).symm
/-- Iterated generalized-eigenspace shift: if $\Phi N = c N \Phi$, then
$(\Phi - c \mu)^m N = c^m N (\Phi - \mu)^m$. -/
theorem pow_sub_smul_comp_of_monodromy {Φ N : End k V} {c : k} (h : Φ ∘ₗ N = c • (N ∘ₗ Φ))
    (μ : k) (m : ℕ) :
    ((Φ - (c * μ) • (1 : End k V)) ^ m) ∘ₗ N = c ^ m • (N ∘ₗ ((Φ - μ • (1 : End k V)) ^ m)) := by
  have h1 : (Φ - (c * μ) • (1 : End k V)) ∘ₗ N = c • (N ∘ₗ (Φ - μ • (1 : End k V))) := by
    ext v; have hv := LinearMap.congr_fun h v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, map_sub, map_smul, smul_sub, smul_smul] at hv ⊢
    rw [hv]
  induction m with
  | zero => ext v; simp
  | succ m ih =>
    rw [pow_succ', pow_succ', pow_succ', End.mul_eq_comp, End.mul_eq_comp, LinearMap.comp_assoc,
      ih, LinearMap.comp_smul, ← LinearMap.comp_assoc, h1, LinearMap.smul_comp,
      LinearMap.comp_assoc, smul_smul, mul_comm (c ^ m) c]
/-- Under $\Phi N = c N \Phi$, $N$ maps $\ker((\Phi - \mu)^m)$ into $\ker((\Phi - c \mu)^m)$. -/
theorem mapsTo_ker_pow_of_monodromy {Φ N : End k V} {c : k} (h : Φ ∘ₗ N = c • (N ∘ₗ Φ))
    (μ : k) (m : ℕ) {v : V} (hv : v ∈ LinearMap.ker ((Φ - μ • 1) ^ m)) :
    N v ∈ LinearMap.ker ((Φ - (c * μ) • 1) ^ m) := by
  rw [LinearMap.mem_ker] at hv ⊢
  simpa [hv] using LinearMap.congr_fun (pow_sub_smul_comp_of_monodromy h μ m) v
/-- **Generalized-Eigenspace Monodromy Preservation.** Under $\Phi N = c N \Phi$ and a Jordan
decomposition $\Phi = \Phi_s \Phi_u$, we have $\Phi_s N = c N \Phi_s$ and $\Phi_u N = N \Phi_u$. -/
theorem frobenius_jordan_monodromy {Φ Φs Φu N : End k V} {c : k} (h : Φ ∘ₗ N = c • (N ∘ₗ Φ))
    (hJ : HasJordanDecomposition Φ Φs Φu) : Φs ∘ₗ N = c • (N ∘ₗ Φs) ∧ Φu ∘ₗ N = N ∘ₗ Φu := by
  have hs : Φs ∘ₗ N = c • (N ∘ₗ Φs) := by
    have hker : LinearMap.ker (Φs ∘ₗ N - c • (N ∘ₗ Φs)) = ⊤ := by
      rw [eq_top_iff, ← hJ.iSup_genEigenspace]
      refine iSup_le fun μ ↦ iSup_le fun m ↦ fun v hv ↦ ?_
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.comp_apply,
        hJ.apply_genEigenspace (c * μ) m (N v) (mapsTo_ker_pow_of_monodromy h μ m hv),
        hJ.apply_genEigenspace μ m v hv, map_smul, mul_smul, sub_self]
    ext v; exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hker.symm ▸ Submodule.mem_top))
  have hu : Φu ∘ₗ N = N ∘ₗ Φu := by
    obtain ⟨u, hu_eq⟩ := hJ.isUnit_s
    have hs_mul : Φs * N = c • (N * Φs) := hs
    have hmul_eq : Φs * (Φu * N) = Φs * (N * Φu) := by
      calc Φs * (Φu * N) = Φ * N := by rw [← mul_assoc, ← hJ.mul_eq]
        _ = c • (N * (Φs * Φu)) := by rw [← hJ.mul_eq]; exact h
        _ = (Φs * N) * Φu := by rw [← mul_assoc, ← smul_mul_assoc, ← hs_mul]
        _ = Φs * (N * Φu) := mul_assoc _ _ _
    have hcancel := congrArg (fun x : End k V ↦ (u⁻¹ : (End k V)ˣ) * x) hmul_eq
    exact (by simpa [← hu_eq, ← mul_assoc] using hcancel : Φu * N = N * Φu)
  exact ⟨hs, hu⟩

section FroSSRep
variable {W : Type*} [Group W] (r : Representation k W V) (deg : W →* Multiplicative ℤ)
  (Φu : GeneralLinearGroup k V) (hcomm : ∀ w : W, Commute (r w) (Φu : End k V))
/-- Frobenius-semisimplification $r^{\mathrm{ss}}(w) = r(w) \circ \Phi_u^{-\deg(w)}$. -/
def frobeniusSemisimplify : Representation k W V where
  toFun w := r w ∘ₗ ((Φu ^ (-Multiplicative.toAdd (deg w)) : GeneralLinearGroup k V) : End k V)
  map_one' := by ext v; simp
  map_mul' w₁ w₂ := by
    have hunit : Commute (Representation.asGroupHom r w₂) Φu := Units.ext (hcomm w₂)
    have hcomm_zpow : ∀ z : ℤ, Commute (r w₂) ((Φu ^ z : GeneralLinearGroup k V) : End k V) :=
      fun z ↦ congrArg (fun g : GeneralLinearGroup k V ↦ (g : End k V)) (hunit.zpow_right z)
    change r (w₁ * w₂) * ((Φu ^ (-Multiplicative.toAdd (deg (w₁ * w₂))) :
        GeneralLinearGroup k V) : End k V) =
      (r w₁ * ((Φu ^ (-Multiplicative.toAdd (deg w₁)) : GeneralLinearGroup k V) : End k V)) *
      (r w₂ * ((Φu ^ (-Multiplicative.toAdd (deg w₂)) : GeneralLinearGroup k V) : End k V))
    rw [map_mul, map_mul, toAdd_mul, neg_add, zpow_add, Units.val_mul]
    set a := ((Φu ^ (-Multiplicative.toAdd (deg w₁)) : GeneralLinearGroup k V) : End k V)
    set b := ((Φu ^ (-Multiplicative.toAdd (deg w₂)) : GeneralLinearGroup k V) : End k V)
    calc r w₁ * r w₂ * (a * b) = r w₁ * ((r w₂ * a) * b) := by simp [mul_assoc]
      _ = r w₁ * ((a * r w₂) * b) := by rw [(hcomm_zpow _).eq]
      _ = r w₁ * a * (r w₂ * b) := by simp [mul_assoc]
@[simp, grind =] theorem frobeniusSemisimplify_apply (w : W) :
    frobeniusSemisimplify r deg Φu hcomm w =
      r w ∘ₗ ((Φu ^ (-Multiplicative.toAdd (deg w)) : GeneralLinearGroup k V) : End k V) := by rfl
/-- At a geometric Frobenius lift $\Phi_0$ with $\deg(\Phi_0) = 1$ and $r(\Phi_0) = \Phi_s \Phi_u$,
we have $r^{\mathrm{ss}}(\Phi_0) = \Phi_s$. -/
theorem frobeniusSemisimplify_apply_deg_one {Φ₀ : W}
    (hdeg : deg Φ₀ = Multiplicative.ofAdd (1 : ℤ)) {Φs : End k V}
    (hmul : r Φ₀ = Φs * (Φu : End k V)) : frobeniusSemisimplify r deg Φu hcomm Φ₀ = Φs := by
  rw [frobeniusSemisimplify_apply, hdeg, toAdd_ofAdd, zpow_neg_one, ← End.mul_eq_comp,
    hmul, mul_assoc, Units.mul_inv Φu, mul_one]
/-- **Frobenius-Semisimplification of Weil–Deligne Representations.** If $(r, N)$ is a
Weil–Deligne representation for $\chi$, then $(r^{\mathrm{ss}}, N)$ is also Weil–Deligne for
$\chi$. -/
theorem isWeilDeligne_frobeniusSemisimplify {χ : W →* kˣ} {r : Representation k W V}
    {N : End k V} (hWD : r.IsWeilDeligne χ N) (deg : W →* Multiplicative ℤ) (Φ₀ : W)
    {Φs : End k V} (Φu : GeneralLinearGroup k V)
    (hJ : HasJordanDecomposition (r Φ₀) Φs (Φu : End k V))
    (hcomm : ∀ w : W, Commute (r w) (Φu : End k V)) :
    (frobeniusSemisimplify r deg Φu hcomm).IsWeilDeligne χ N := by
  refine Representation.isWeilDeligne_iff.mpr ⟨hWD.isNilpotent, ?_⟩
  have hM := Representation.isMonodromy_iff.mp hWD.isMonodromy
  have huN : Commute (Φu : End k V) N := (frobenius_jordan_monodromy (hM Φ₀) hJ).2
  have huN_zpow : ∀ z : ℤ, Commute ((Φu ^ z : GeneralLinearGroup k V) : End k V) N := fun z ↦ by
    cases z with
    | ofNat n => simpa using huN.pow_left n
    | negSucc n =>
      have hinv : Commute ((Φu⁻¹ : GeneralLinearGroup k V) : End k V) N := by
        rw [Commute, SemiconjBy]
        calc ((Φu⁻¹ : GeneralLinearGroup k V) : End k V) * N
            = ((Φu⁻¹ : GeneralLinearGroup k V) : End k V) * (N * (Φu : End k V)) *
                ((Φu⁻¹ : GeneralLinearGroup k V) : End k V) := by simp [mul_assoc]
          _ = ((Φu⁻¹ : GeneralLinearGroup k V) : End k V) * ((Φu : End k V) * N) *
                ((Φu⁻¹ : GeneralLinearGroup k V) : End k V) := by rw [← huN.eq]
          _ = N * ((Φu⁻¹ : GeneralLinearGroup k V) : End k V) := by simp
      rw [zpow_negSucc, ← inv_pow]; simpa using hinv.pow_left (n + 1)
  rw [Representation.isMonodromy_iff]; intro w; rw [frobeniusSemisimplify_apply]
  have hc : ((Φu ^ (-Multiplicative.toAdd (deg w)) : GeneralLinearGroup k V) : End k V) ∘ₗ N =
      N ∘ₗ ((Φu ^ (-Multiplicative.toAdd (deg w)) : GeneralLinearGroup k V) : End k V) :=
    huN_zpow (-Multiplicative.toAdd (deg w))
  rw [LinearMap.comp_assoc, hc, ← LinearMap.comp_assoc, hM w, LinearMap.smul_comp,
    LinearMap.comp_assoc]

end FroSSRep
end FrobeniusSemisimplification

/-! ### Section 4: Special Representations $\mathrm{Sp}(n)$ and Zelevinsky Segments -/

section SpecialRepresentations

section SpecialDefs
variable {k : Type*} [CommRing k]

/-- Scaling character $\chi_q : \mathbb{Z} \to k^\times$ sending $\mathrm{ofAdd}(m)$ to $q^{-m}$. -/
def specialScaleChar (q : kˣ) : Multiplicative ℤ →* kˣ where
  toFun w := q ^ (-Multiplicative.toAdd w)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add, mul_comm]
@[simp, grind =] theorem specialScaleChar_apply (q : kˣ) (w : Multiplicative ℤ) :
    specialScaleChar q w = q ^ (-Multiplicative.toAdd w) := by rfl
@[grind =] theorem val_specialScaleChar_apply (q : kˣ) (w : Multiplicative ℤ) :
    (specialScaleChar q w : k) = ((q ^ (-Multiplicative.toAdd w) : kˣ) : k) := by rfl
/-- Special representation $\mathrm{Sp}_q(n)$ on $k^n$ with geometric Frobenius eigenvalues
$1, q^{-1}, \dots, q^{-(n-1)}$. -/
def specialRep (q : kˣ) (n : ℕ) : Representation k (Multiplicative ℤ) (Fin n → k) where
  toFun w :=
    { toFun := fun v i ↦ ((q ^ (-Multiplicative.toAdd w * (i : ℤ)) : kˣ) : k) * v i
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] }
  map_one' := by apply LinearMap.ext; intro v; ext i; simp
  map_mul' a b := by
    apply LinearMap.ext; intro v; ext i
    simp only [toAdd_mul, neg_add, add_mul, zpow_add, Units.val_mul, mul_apply_eq_comp,
      LinearMap.coe_mk, AddHom.coe_mk]; ring
@[simp, grind =] theorem specialRep_apply (q : kˣ) (n : ℕ) (w : Multiplicative ℤ) (v : Fin n → k)
    (i : Fin n) :
    specialRep q n w v i = ((q ^ (-Multiplicative.toAdd w * (i : ℤ)) : kˣ) : k) * v i := by rfl
/-- Standard subdiagonal nilpotent shift $N_n$ on $k^n$ sending $e_i \mapsto e_{i+1}$ and
$e_{n-1} \mapsto 0$. -/
def specialMonodromy (n : ℕ) : End k (Fin n → k) where
  toFun v j := if _h : (j : ℕ) = 0 then 0 else v ⟨(j : ℕ) - 1, by omega⟩
  map_add' _ _ := funext fun j ↦ by by_cases h : (j : ℕ) = 0 <;> simp [h]
  map_smul' _ _ := funext fun j ↦ by by_cases h : (j : ℕ) = 0 <;> simp [h]
@[simp, grind =] theorem specialMonodromy_apply (n : ℕ) (v : Fin n → k) (j : Fin n) :
    specialMonodromy n v j =
      if h : (j : ℕ) = 0 then 0 else v ⟨(j : ℕ) - 1, by omega⟩ := by rfl
/-- Explicit coordinate formula for iterates of `specialMonodromy`. -/
theorem specialMonodromy_pow_apply (n r : ℕ) (v : Fin n → k) (j : Fin n) :
    (specialMonodromy (k := k) n ^ r) v j =
      if h : r ≤ (j : ℕ) then v ⟨(j : ℕ) - r, by omega⟩ else 0 := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, specialMonodromy_apply]
    by_cases hj : (j : ℕ) = 0
    · simp [hj]
    · simp only [hj, ↓reduceDIte, ih]
      by_cases hle : r + 1 ≤ (j : ℕ)
      · have hle' : r ≤ (j : ℕ) - 1 := by omega
        simp only [hle, hle', ↓reduceDIte]; exact congrArg v (Fin.ext (by dsimp only; omega))
      · have hle' : ¬ r ≤ (j : ℕ) - 1 := by omega
        simp [hle, hle']
/-- $N_n^n = 0$ on $k^n$. -/
theorem specialMonodromy_pow_eq_zero (n : ℕ) : specialMonodromy (k := k) n ^ n = 0 := by
  apply LinearMap.ext; intro v; ext j
  rw [specialMonodromy_pow_apply, LinearMap.zero_apply, Pi.zero_apply]
  have hlt : ¬ n ≤ (j : ℕ) := by omega
  simp [hlt]
/-- The standard monodromy shift $N_n$ is nilpotent. -/
theorem isNilpotent_specialMonodromy (n : ℕ) : IsNilpotent (specialMonodromy (k := k) n) :=
  ⟨n, specialMonodromy_pow_eq_zero n⟩
/-- $(\mathrm{Sp}_q(n), N_n)$ satisfies the $\chi_q$-monodromy relation. -/
theorem isMonodromy_specialRep (q : kˣ) (n : ℕ) :
    (specialRep q n).IsMonodromy (specialScaleChar q) (specialMonodromy n) := by
  rw [Representation.isMonodromy_iff]; intro w; apply LinearMap.ext; intro v; ext j
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    specialRep_apply, specialMonodromy_apply, val_specialScaleChar_apply]
  by_cases hj : (j : ℕ) = 0
  · simp [hj]
  · simp only [hj, ↓reduceDIte]
    have hcast : (((j : ℕ) - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add]; congr 2; rw [hcast]; ring_nf
/-- $(\mathrm{Sp}_q(n), N_n)$ is a Weil–Deligne representation for $\chi_q$. -/
theorem isWeilDeligne_specialRep (q : kˣ) (n : ℕ) :
    (specialRep q n).IsWeilDeligne (specialScaleChar q) (specialMonodromy n) :=
  Representation.isWeilDeligne_iff.mpr
    ⟨isNilpotent_specialMonodromy n, isMonodromy_specialRep q n⟩
/-- Coordinate description of $\mathrm{im}(N_n^r)$: the first $r$ coordinates vanish. -/
theorem mem_range_specialMonodromy_pow_iff (n r : ℕ) (v : Fin n → k) :
    v ∈ LinearMap.range (specialMonodromy (k := k) n ^ r) ↔
      ∀ j : Fin n, (j : ℕ) < r → v j = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ j hj; rw [specialMonodromy_pow_apply]
    have hnot : ¬ r ≤ (j : ℕ) := by omega
    simp [hnot]
  · intro hv
    refine ⟨fun i ↦ if h : (i : ℕ) + r < n then v ⟨(i : ℕ) + r, h⟩ else 0, funext fun j ↦ ?_⟩
    rw [specialMonodromy_pow_apply]
    by_cases hr : r ≤ (j : ℕ)
    · have hlt : (j : ℕ) - r + r < n := by omega
      simp only [hr, hlt, ↓reduceDIte]; exact congrArg v (Fin.ext (by dsimp only; omega))
    · simp only [hr, ↓reduceDIte]; exact (hv j (by omega)).symm
/-- Coordinate description of $\ker(N_n^r)$: the first $n - r$ coordinates vanish. -/
theorem mem_ker_specialMonodromy_pow_iff (n r : ℕ) (v : Fin n → k) :
    v ∈ LinearMap.ker (specialMonodromy (k := k) n ^ r) ↔
      ∀ i : Fin n, (i : ℕ) + r < n → v i = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hv i hi
    have h := congrFun hv ⟨(i : ℕ) + r, hi⟩; rw [specialMonodromy_pow_apply] at h
    have hle : r ≤ (i : ℕ) + r := by omega
    simp only [hle, ↓reduceDIte, Pi.zero_apply] at h
    convert h using 2; exact Fin.ext (by dsimp only; omega)
  · intro hv; ext j; rw [specialMonodromy_pow_apply, Pi.zero_apply]
    by_cases hr : r ≤ (j : ℕ)
    · simp only [hr, ↓reduceDIte]; exact hv ⟨(j : ℕ) - r, by omega⟩ (by dsimp only; omega)
    · simp [hr]
/-- **Explicit Monodromy Weight Filtration of $\mathrm{Sp}(n)$** centered at $0$:
$v \in M_m(N_n) \iff \forall i,\, m < n - 1 - 2 i \to v_i = 0$. -/
theorem mem_monodromyWeightFiltration_specialMonodromy_iff (n : ℕ) (m : ℤ) (v : Fin n → k) :
    v ∈ (specialMonodromy (k := k) n).monodromyWeightFiltration 0 m ↔
      ∀ i : Fin n, m < (n : ℤ) - 1 - 2 * (i : ℤ) → v i = 0 := by
  let U : Submodule k (Fin n → k) :=
    { carrier := {w | ∀ i : Fin n, m < (n : ℤ) - 1 - 2 * (i : ℤ) → w i = 0}
      add_mem' := fun hu hv i hi ↦ by simp [hu i hi, hv i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun _ _ hv i hi ↦ by simp [hv i hi] }
  change v ∈ (specialMonodromy (k := k) n).monodromyWeightFiltration 0 m ↔ v ∈ U
  suffices hEq : (specialMonodromy (k := k) n).monodromyWeightFiltration 0 m = U by rw [hEq]
  apply le_antisymm
  · rw [End.monodromyWeightFiltration_le_iff]; intro a b hab w hw i hi
    have hker := (mem_ker_specialMonodromy_pow_iff n (a + 1) w).mp hw.1
    have hrange := (mem_range_specialMonodromy_pow_iff n b w).mp hw.2
    by_cases hib : (i : ℕ) < b
    · exact hrange i hib
    · exact hker i (by omega)
  · intro w hw
    have hexp : w = ∑ i : Fin n, w i • Pi.single (M := fun _ : Fin n ↦ k) i (1 : k) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hexp]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    · refine Submodule.smul_mem _ _ ?_
      have hnot : ¬ m < (n : ℤ) - 1 - 2 * (i : ℤ) := fun hlt ↦ hwi (hw i hlt)
      have hij : ((n - 1 - (i : ℕ) : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ m - 0 := by omega
      refine End.ker_inf_range_le_monodromyWeightFiltration hij ⟨?_, ?_⟩
      · exact (mem_ker_specialMonodromy_pow_iff n (n - 1 - (i : ℕ) + 1) _).mpr fun j hj ↦ by
          have hne : j ≠ i := fun h ↦ by subst h; omega
          simp [hne]
      · exact (mem_range_specialMonodromy_pow_iff n (i : ℕ) _).mpr fun j hj ↦ by
          have hne : j ≠ i := fun h ↦ by subst h; omega
          simp [hne]
end SpecialDefs

section SpecialField
variable {k : Type*} [Field k]

/-- Exact rank of iterates of $N_n$: $\dim_k \mathrm{im}(N_n^r) = n - r$ for all $r$. -/
theorem finrank_range_specialMonodromy_pow (n r : ℕ) :
    Module.finrank k (LinearMap.range (specialMonodromy (k := k) n ^ r)) = n - r := by
  let e : LinearMap.range (specialMonodromy (k := k) n ^ r) ≃ₗ[k] (Fin (n - r) → k) :=
    { toFun := fun v t ↦ v.1 ⟨(t : ℕ) + r, by omega⟩
      invFun := fun u ↦
        ⟨fun j ↦ if h : r ≤ (j : ℕ) then u ⟨(j : ℕ) - r, by omega⟩ else 0,
         (mem_range_specialMonodromy_pow_iff n r _).mpr fun j hj ↦ by
           have hnot : ¬ r ≤ (j : ℕ) := by omega
           simp [hnot]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ Subtype.ext <| funext fun j ↦ by
        by_cases hj : r ≤ (j : ℕ)
        · simp only [hj, ↓reduceDIte]; exact congrArg v.1 (Fin.ext (by dsimp only; omega))
        · simp only [hj, ↓reduceDIte]
          exact ((mem_range_specialMonodromy_pow_iff n r v.1).mp v.2 j (by omega)).symm
      right_inv := fun u ↦ funext fun t ↦ by
        have hle : r ≤ (t : ℕ) + r := by omega
        simp only [hle, ↓reduceDIte]; exact congrArg u (Fin.ext (by dsimp only; omega)) }
  rw [e.finrank_eq, Module.finrank_fin_fun]
/-- $1$-dimensional identification of the monodromy kernel of $\mathrm{Sp}_q(n)$ ($n \ge 1$) with
$k$ via $e_{n-1}$. -/
noncomputable def specialUnramifiedLinearEquiv (q : kˣ) {n : ℕ} (hn : 1 ≤ n) :
    k ≃ₗ[k] Representation.unramifiedMonodromySubmodule ⊥ (specialRep q n)
      (specialMonodromy n) where
  toFun c :=
    ⟨Pi.single (M := fun _ : Fin n ↦ k) ⟨n - 1, by omega⟩ c,
     Representation.mem_unramifiedMonodromySubmodule_iff.mpr
       ⟨fun σ hσ ↦ by rw [Subgroup.mem_bot.mp hσ, map_one, one_apply_eq_self],
        funext fun j ↦ by
          rw [specialMonodromy_apply, Pi.zero_apply]
          by_cases hj : (j : ℕ) = 0
          · simp [hj]
          · simp only [hj, ↓reduceDIte, Pi.single_apply]
            have hne : (⟨(j : ℕ) - 1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp only at this; omega
            simp [hne]⟩⟩
  invFun v := v.1 ⟨n - 1, by omega⟩
  map_add' _ _ := Subtype.ext <| funext fun i ↦ by by_cases hi : i = ⟨n - 1, by omega⟩ <;> simp [hi]
  map_smul' _ _ :=
    Subtype.ext <| funext fun i ↦ by by_cases hi : i = ⟨n - 1, by omega⟩ <;> simp [hi]
  left_inv _ := by simp
  right_inv v := Subtype.ext <| funext fun i ↦ by
    have hker' := (mem_ker_specialMonodromy_pow_iff n 1 v.1).mp
      (by simpa using (Representation.mem_unramifiedMonodromySubmodule_iff.mp v.2).2)
    by_cases hi : i = ⟨n - 1, by omega⟩
    · subst hi; simp
    · have hlt : (i : ℕ) + 1 < n := by
        have hne : (i : ℕ) ≠ n - 1 := fun h ↦ hi (Fin.ext h); omega
      simp [hi, hker' i hlt]
@[simp, grind =] theorem coe_specialUnramifiedLinearEquiv_apply (q : kˣ) {n : ℕ} (hn : 1 ≤ n)
    (c : k) (i : Fin n) :
    (specialUnramifiedLinearEquiv q hn c : Fin n → k) i =
      Pi.single (M := fun _ : Fin n ↦ k) (⟨n - 1, by omega⟩ : Fin n) c i := by rfl
@[simp, grind =] theorem specialUnramifiedLinearEquiv_symm_apply (q : kˣ) {n : ℕ} (hn : 1 ≤ n)
    (v : Representation.unramifiedMonodromySubmodule ⊥ (specialRep q n) (specialMonodromy n)) :
    (specialUnramifiedLinearEquiv q hn).symm v = v.1 ⟨n - 1, by omega⟩ := by rfl
/-- **Exact Local Weil–Deligne Inverse $L$-Factor of $\mathrm{Sp}(n)$.** For $n \ge 1$, the inverse
local $L$-polynomial of $(\mathrm{Sp}_q(n), N_n)$ at $\mathrm{ofAdd}(1)$ is $1 - q^{-(n-1)} X$. -/
theorem weilDeligneInvLFactor_specialRep (q : kˣ) {n : ℕ} (hn : 1 ≤ n) :
    Representation.weilDeligneInvLFactor ⊥ (isWeilDeligne_specialRep q n).isMonodromy
        (Multiplicative.ofAdd (1 : ℤ)) =
      1 - Polynomial.C ((q⁻¹ ^ (n - 1) : kˣ) : k) * Polynomial.X := by
  let e := specialUnramifiedLinearEquiv q hn; let μ : k := ((q⁻¹ ^ (n - 1) : kˣ) : k)
  have hqeq : ((q ^ (-(1 : ℤ) * ((n - 1 : ℕ) : ℤ)) : kˣ) : k) = μ := by
    change ((q ^ (-(1 : ℤ) * ((n - 1 : ℕ) : ℤ)) : kˣ) : k) = ((q⁻¹ ^ (n - 1) : kˣ) : k)
    congr 1; rw [neg_one_mul, zpow_neg, zpow_natCast, inv_pow]
  have hcomp : ∀ c : k,
      Representation.frobeniusUnramifiedEndo ⊥ (isWeilDeligne_specialRep q n).isMonodromy
        (Multiplicative.ofAdd (1 : ℤ)) (e c) = e ((μ • (LinearMap.id : End k k)) c) := fun c ↦ by
    apply Subtype.ext; ext i
    rw [Representation.coe_frobeniusUnramifiedEndo_apply, specialRep_apply]
    simp only [e, coe_specialUnramifiedLinearEquiv_apply, toAdd_ofAdd, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul]
    by_cases hi : i = ⟨n - 1, by omega⟩
    · subst hi; rw [Pi.single_eq_same, Pi.single_eq_same]; exact congrArg (· * c) hqeq
    · simp [hi]
  have hmap := LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq
    (θ := RingHom.id k) (θ' := RingHom.id k) e (f := μ • (LinearMap.id : End k k))
    (g := Representation.frobeniusUnramifiedEndo ⊥ (isWeilDeligne_specialRep q n).isMonodromy
      (Multiplicative.ofAdd (1 : ℤ))) hcomp
  rw [Polynomial.map_id] at hmap
  rw [Representation.weilDeligneInvLFactor_def, hmap,
    LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
    (Module.Basis.singleton Unit k).reverse_charpoly_of_apply _ (fun _ ↦ μ) (fun _ ↦ rfl),
    Finset.univ_unique, Finset.prod_singleton]
end SpecialField

section ZelevinskySegments

/-- Zelevinsky segment consisting of a base representation $\rho$ and length $m \ge 1$. -/
structure ZelevinskySegment (k W V : Type*) [CommSemiring k] [Monoid W] [AddCommMonoid V]
    [Module k V] where
  /-- Base Weil representation $\rho$ of the Zelevinsky segment. -/
  base : Representation k W V
  /-- Positive length $m \ge 1$ of the Zelevinsky segment. -/
  length : ℕ
  length_pos : 1 ≤ length
/-- Underlying representation $\rho \otimes \mathrm{Sp}_q(m)$ of a Zelevinsky segment. -/
noncomputable def ZelevinskySegment.toRep {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (s : ZelevinskySegment k (Multiplicative ℤ) V) (q : kˣ) :
    Representation k (Multiplicative ℤ) (V ⊗[k] (Fin s.length → k)) :=
  s.base.tprod (specialRep q s.length)
/-- Monodromy operator $0 \otimes 1 + 1 \otimes N_m$ of a Zelevinsky segment. -/
noncomputable def ZelevinskySegment.monodromy {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] (s : ZelevinskySegment k (Multiplicative ℤ) V) :
    End k (V ⊗[k] (Fin s.length → k)) :=
  Representation.weilDeligneTensorEndo 0 (specialMonodromy s.length)
/-- Every Zelevinsky segment gives a Weil–Deligne representation for $\chi_q$. -/
theorem ZelevinskySegment.isWeilDeligne {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (s : ZelevinskySegment k (Multiplicative ℤ) V) (q : kˣ) :
    (s.toRep q).IsWeilDeligne (specialScaleChar q) s.monodromy :=
  (Representation.isWeilDeligne_zero (specialScaleChar q) s.base).tprod
    (isWeilDeligne_specialRep q s.length)
/-- Combinatorial monodromy rank $R(r) = \sum_{a \in I} (k_a - r)_+$ of a segment family. -/
def segmentMonodromyRank {ι : Type*} [Fintype ι] (lengths : ι → ℕ) (r : ℕ) : ℕ :=
  ∑ a : ι, (lengths a - r)
/-- Unfolding identity for `segmentMonodromyRank`. -/
theorem segmentMonodromyRank_def {ι : Type*} [Fintype ι] (lengths : ι → ℕ) (r : ℕ) :
    segmentMonodromyRank lengths r = ∑ a : ι, (lengths a - r) := by rfl
/-- Block-diagonal special representation $\bigoplus_{a \in I} \mathrm{Sp}_q(k_a)$. -/
def segmentFamilyRep {k ι : Type*} [CommRing k] (q : kˣ) (lengths : ι → ℕ) :
    Representation k (Multiplicative ℤ) (∀ a : ι, Fin (lengths a) → k) where
  toFun w :=
    { toFun := fun v a ↦ specialRep q (lengths a) w (v a)
      map_add' := fun _ _ ↦ funext fun a ↦ map_add (specialRep q (lengths a) w) _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  map_one' := by apply LinearMap.ext; intro v; ext a i; simp
  map_mul' _ _ := by apply LinearMap.ext; intro v; ext a i; simp [map_mul]
@[simp, grind =] theorem segmentFamilyRep_apply {k ι : Type*} [CommRing k] (q : kˣ)
    (lengths : ι → ℕ) (w : Multiplicative ℤ) (v : ∀ a : ι, Fin (lengths a) → k) (a : ι) :
    segmentFamilyRep q lengths w v a = specialRep q (lengths a) w (v a) := by rfl
/-- Block-diagonal monodromy operator $\bigoplus_{a \in I} N_{k_a}$. -/
def segmentFamilyMonodromy {k ι : Type*} [CommRing k] (lengths : ι → ℕ) :
    End k (∀ a : ι, Fin (lengths a) → k) where
  toFun v a := specialMonodromy (lengths a) (v a)
  map_add' _ _ := funext fun a ↦ map_add (specialMonodromy (lengths a)) _ _
  map_smul' _ _ := funext fun _ ↦ by simp
@[simp, grind =] theorem segmentFamilyMonodromy_apply {k ι : Type*} [CommRing k] (lengths : ι → ℕ)
    (v : ∀ a : ι, Fin (lengths a) → k) (a : ι) :
    segmentFamilyMonodromy (k := k) lengths v a = specialMonodromy (lengths a) (v a) := by rfl
theorem segmentFamilyMonodromy_pow_apply {k ι : Type*} [CommRing k] (lengths : ι → ℕ)
    (r : ℕ) (v : ∀ a : ι, Fin (lengths a) → k) (a : ι) :
    (segmentFamilyMonodromy (k := k) lengths ^ r) v a =
      (specialMonodromy (k := k) (lengths a) ^ r) (v a) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      segmentFamilyMonodromy_apply, ih]
/-- Any finite block-diagonal family of $\mathrm{Sp}_q(k_a)$ is Weil–Deligne for $\chi_q$. -/
theorem isWeilDeligne_segmentFamilyRep {k ι : Type*} [CommRing k] [Finite ι]
    (q : kˣ) (lengths : ι → ℕ) :
    (segmentFamilyRep q lengths).IsWeilDeligne (specialScaleChar q)
      (segmentFamilyMonodromy lengths) := by
  let _ := Fintype.ofFinite ι
  rw [Representation.isWeilDeligne_iff]
  refine ⟨⟨Finset.univ.sup lengths, ?_⟩, ?_⟩
  · apply LinearMap.ext; intro v; ext a j
    rw [segmentFamilyMonodromy_pow_apply, specialMonodromy_pow_apply, LinearMap.zero_apply,
      Pi.zero_apply, Pi.zero_apply]
    have hle : lengths a ≤ Finset.univ.sup lengths := Finset.le_sup (Finset.mem_univ a)
    have hnot : ¬ Finset.univ.sup lengths ≤ (j : ℕ) := by omega
    simp [hnot]
  · rw [Representation.isMonodromy_iff]; intro w; apply LinearMap.ext; intro v; ext a j
    exact congrFun (LinearMap.congr_fun
      ((Representation.isMonodromy_iff.mp (isMonodromy_specialRep q (lengths a))) w) (v a)) j
/-- **Segment-to-$\mathrm{Sp}(k)$ Monodromy Partition Matching.** -/
theorem finrank_range_segmentFamilyMonodromy_pow {k ι : Type*} [Field k] [Fintype ι]
    (lengths : ι → ℕ) (r : ℕ) :
    Module.finrank k (LinearMap.range (segmentFamilyMonodromy (k := k) lengths ^ r)) =
      segmentMonodromyRank lengths r := by
  let e : LinearMap.range (segmentFamilyMonodromy (k := k) lengths ^ r) ≃ₗ[k]
      (∀ a : ι, LinearMap.range (specialMonodromy (k := k) (lengths a) ^ r)) :=
    { toFun := fun v a ↦
        ⟨v.1 a, by
          obtain ⟨u, hu⟩ := v.2
          exact ⟨u a, by rw [← segmentFamilyMonodromy_pow_apply, hu]⟩⟩
      invFun := fun f ↦
        ⟨fun a ↦ (f a).1, by
          choose u hu using fun a ↦ (f a).2
          exact ⟨u, funext fun a ↦ by rw [segmentFamilyMonodromy_pow_apply, hu a]⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, segmentMonodromyRank_def]
  exact Finset.sum_congr rfl fun a _ ↦ finrank_range_specialMonodromy_pow (lengths a) r
/-- **Multiplicity Recovery from Monodromy Ranks.** For $m \ge 1$, segment multiplicities are
uniquely recovered as the second difference of `segmentMonodromyRank`. -/
theorem card_lengths_eq_of_segmentMonodromyRank {ι : Type*} [Fintype ι] (lengths : ι → ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun a : ι ↦ lengths a = m).card =
      (segmentMonodromyRank lengths (m - 1) - segmentMonodromyRank lengths m) -
        (segmentMonodromyRank lengths m - segmentMonodromyRank lengths (m + 1)) := by
  classical
  have hdiff : ∀ t : ℕ, segmentMonodromyRank lengths t - segmentMonodromyRank lengths (t + 1) =
      (Finset.univ.filter fun a : ι ↦ t < lengths a).card := fun t ↦ by
    have hadd : segmentMonodromyRank lengths (t + 1) +
        (Finset.univ.filter fun a : ι ↦ t < lengths a).card = segmentMonodromyRank lengths t := by
      rw [segmentMonodromyRank_def, segmentMonodromyRank_def, Finset.card_filter,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> omega
    omega
  have h1 := hdiff (m - 1); rw [Nat.sub_add_cancel hm] at h1; rw [h1, hdiff m]
  have hsub : Finset.univ.filter (fun a : ι ↦ m < lengths a) ⊆
      Finset.univ.filter (fun a : ι ↦ m - 1 < lengths a) := fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega
  have hsdiff : (Finset.univ.filter fun a : ι ↦ m - 1 < lengths a) \
      (Finset.univ.filter fun a : ι ↦ m < lengths a) =
      Finset.univ.filter fun a : ι ↦ lengths a = m := by
    ext a; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [← hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]

end ZelevinskySegments
end SpecialRepresentations

/-! ### Section 5: Uniqueness of Steinberg $\mathrm{Sp}(n)$ and Concrete Rational Witness -/

section SteinbergUniqueness

variable {k : Type*} [Field k]

/-- Strictly subdiagonal operator on $k^n$ with weights $c : \mathrm{Fin}(n - 1) \to k$. -/
def subdiagonalMonodromy (n : ℕ) (c : Fin (n - 1) → k) : End k (Fin n → k) where
  toFun v j := if h : (j : ℕ) = 0 then 0 else c ⟨(j : ℕ) - 1, by omega⟩ * v ⟨(j : ℕ) - 1, by omega⟩
  map_add' _ _ := funext fun j ↦ by by_cases h : (j : ℕ) = 0 <;> simp [h, mul_add]
  map_smul' _ _ := funext fun j ↦ by by_cases h : (j : ℕ) = 0 <;> simp [h, mul_left_comm]
@[simp, grind =] theorem subdiagonalMonodromy_apply (n : ℕ) (c : Fin (n - 1) → k) (v : Fin n → k)
    (j : Fin n) :
    subdiagonalMonodromy n c v j =
      if h : (j : ℕ) = 0 then 0
      else c ⟨(j : ℕ) - 1, by omega⟩ * v ⟨(j : ℕ) - 1, by omega⟩ := by rfl
private lemma subdiagonalMonodromy_pow_apply_top {n : ℕ} (hn : 1 ≤ n)
    (c : Fin (n - 1) → k) (r : ℕ) (v : Fin n → k) (j : Fin n) :
    (subdiagonalMonodromy n c ^ r) v j =
      if h : r ≤ (j : ℕ) then
        (∏ t ∈ Finset.Ico ((j : ℕ) - r) (j : ℕ),
          if ht : t < n - 1 then c ⟨t, ht⟩ else 1) * v ⟨(j : ℕ) - r, by omega⟩
      else 0 := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, subdiagonalMonodromy_apply]
    by_cases hj : (j : ℕ) = 0
    · simp [hj]
    · simp only [hj, ↓reduceDIte, ih]
      by_cases hle : r + 1 ≤ (j : ℕ)
      · have hle' : r ≤ (j : ℕ) - 1 := by omega
        simp only [hle, hle', ↓reduceDIte]
        have hstep : Finset.Ico ((j : ℕ) - (r + 1)) (j : ℕ) =
            insert ((j : ℕ) - 1) (Finset.Ico ((j : ℕ) - 1 - r) ((j : ℕ) - 1)) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hstep, Finset.prod_insert (by simp)]
        have hlt : (j : ℕ) - 1 < n - 1 := by omega
        simp only [hlt, ↓reduceDIte, mul_assoc]
        exact congrArg _ (congrArg _ (congrArg v (Fin.ext (by dsimp only; omega))))
      · have hle' : ¬ r ≤ (j : ℕ) - 1 := by omega
        simp [hle, hle']
private lemma subdiagonalMonodromy_pow_eq_zero {n : ℕ} (hn : 1 ≤ n) (c : Fin (n - 1) → k) :
    subdiagonalMonodromy n c ^ n = 0 := by
  apply LinearMap.ext; intro v; ext j
  rw [subdiagonalMonodromy_pow_apply_top hn, LinearMap.zero_apply, Pi.zero_apply]
  have hnot : ¬ n ≤ (j : ℕ) := by omega
  simp [hnot]
private lemma steinberg_monodromy_diagonal_equiv {n : ℕ} {q : kˣ} {c : Fin (n - 1) → k}
    (hc : ∀ i : Fin (n - 1), c i ≠ 0) :
    ∃ e : (specialRep q n).Equiv (specialRep q n),
      e.toIntertwiningMap.IsWeilDeligneHom (subdiagonalMonodromy n c) (specialMonodromy n) := by
  let d : Fin n → k := fun i ↦
    (∏ t ∈ Finset.range (i : ℕ), if ht : t < n - 1 then c ⟨t, ht⟩ else 1)⁻¹
  have hd_ne : ∀ i : Fin n, d i ≠ 0 := fun i ↦ inv_ne_zero <|
    Finset.prod_ne_zero_iff.mpr fun t ht ↦ by
      have hlt : t < n - 1 := by have := Finset.mem_range.mp ht; omega
      simp only [hlt, ↓reduceDIte]; exact hc ⟨t, hlt⟩
  let lin : (Fin n → k) ≃ₗ[k] (Fin n → k) :=
    { toFun := fun v i ↦ d i * v i
      invFun := fun v i ↦ (d i)⁻¹ * v i
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm]
      left_inv := fun v ↦ funext fun i ↦ by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (hd_ne i), one_mul]
      right_inv := fun v ↦ funext fun i ↦ by
        dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (hd_ne i), one_mul] }
  let e : (specialRep q n).Equiv (specialRep q n) :=
    { toLinearEquiv := lin
      isIntertwining' := fun w ↦ by
        apply LinearMap.ext; intro v; ext i
        simp only [LinearMap.comp_apply, lin, LinearMap.coe_mk, AddHom.coe_mk, specialRep_apply]
        ring }
  refine ⟨e, Representation.IntertwiningMap.isWeilDeligneHom_iff.mpr ?_⟩
  apply LinearMap.ext; intro v; ext j
  change d j * subdiagonalMonodromy n c v j = specialMonodromy n (fun i ↦ d i * v i) j
  rw [subdiagonalMonodromy_apply, specialMonodromy_apply]
  by_cases hj : (j : ℕ) = 0
  · simp [hj]
  · simp only [hj, ↓reduceDIte]
    have hlt : (j : ℕ) - 1 < n - 1 := by omega
    have hrange : Finset.range (j : ℕ) = insert ((j : ℕ) - 1) (Finset.range ((j : ℕ) - 1)) := by
      have : (j : ℕ) = ((j : ℕ) - 1) + 1 := by omega
      conv_lhs => rw [this, Finset.range_add_one]
    have hprod_step : d j * c ⟨(j : ℕ) - 1, hlt⟩ = d ⟨(j : ℕ) - 1, by omega⟩ := by
      simp only [d, hrange, Finset.prod_insert Finset.notMem_range_self, hlt, ↓reduceDIte,
        mul_inv_rev]
      rw [mul_assoc, inv_mul_cancel₀ (hc ⟨(j : ℕ) - 1, hlt⟩), mul_one]
    rw [← mul_assoc, hprod_step]
/-- **Uniqueness of Steinberg $\mathrm{Sp}(n)$.** Every $\chi_q$-monodromy operator $N$ on
$\mathrm{Sp}_q(n)$ ($n \ge 1$, $q^m \neq 1$ for $1 \le m \le n$) is strictly subdiagonal;
$N^{n-1} \neq 0$ iff all subdiagonal weights are nonzero iff $\mathrm{gr}^M_{n-1}$ is nontrivial,
in which case Hard Lefschetz $N^{n-1}$ is bijective and $(\mathrm{Sp}_q(n), N) \simeq
(\mathrm{Sp}_q(n), N_n)$ as Weil–Deligne representations. -/
theorem steinberg_monodromy_unique {n : ℕ} (hn : 1 ≤ n) {q : kˣ}
    (hq : ∀ m : ℕ, 1 ≤ m → m ≤ n → q ^ m ≠ 1) {N : End k (Fin n → k)}
    (hN : (specialRep q n).IsMonodromy (specialScaleChar q) N) :
    ∃ c : Fin (n - 1) → k,
      N = subdiagonalMonodromy n c ∧
      (N ^ (n - 1) ≠ 0 ↔ ∀ i : Fin (n - 1), c i ≠ 0) ∧
      (N ^ (n - 1) ≠ 0 ↔
        Nontrivial (LinearMap.filtrationGraded (N.monodromyWeightFiltration 0) ((n : ℤ) - 1))) ∧
      (N ^ (n - 1) ≠ 0 →
        Function.Bijective (End.lefschetzGradedMap N (N.monodromyWeightFiltration 0)
          (N.map_monodromyWeightFiltration_le 0) 0 (n - 1)) ∧
        ∃ e : (specialRep q n).Equiv (specialRep q n),
          e.toIntertwiningMap.IsWeilDeligneHom N (specialMonodromy n)) := by
  have hoff : ∀ (i j : Fin n), (j : ℕ) ≠ (i : ℕ) + 1 →
      N (Pi.single (M := fun _ : Fin n ↦ k) i (1 : k)) j = 0 := fun i j hij ↦ by
    have hrel := congrFun (LinearMap.congr_fun
      ((Representation.isMonodromy_iff.mp hN) (Multiplicative.ofAdd (1 : ℤ)))
      (Pi.single (M := fun _ : Fin n ↦ k) i (1 : k))) j
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      specialRep_apply, val_specialScaleChar_apply, toAdd_ofAdd] at hrel
    have hsingle : specialRep q n (Multiplicative.ofAdd (1 : ℤ))
        (Pi.single (M := fun _ : Fin n ↦ k) i (1 : k)) =
        ((q ^ (-(1 : ℤ) * (i : ℤ)) : kˣ) : k) • Pi.single (M := fun _ : Fin n ↦ k) i (1 : k) := by
      ext t; rw [specialRep_apply, toAdd_ofAdd]
      by_cases ht : t = i
      · subst ht; simp
      · simp [ht]
    rw [hsingle, map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add]
      at hrel
    have hdiff_ne : ((q ^ (-(1 : ℤ) * (j : ℤ)) : kˣ) : k) ≠
        ((q ^ (-(1 : ℤ) + -(1 : ℤ) * (i : ℤ)) : kˣ) : k) := fun heq ↦ by
      have hratio : q ^ (((i : ℤ) + 1) - (j : ℤ)) = 1 := by
        have h1 : q ^ (-(1 : ℤ) * (j : ℤ)) * (q ^ (-(1 : ℤ) + -(1 : ℤ) * (i : ℤ)))⁻¹ = 1 := by
          rw [Units.ext heq, mul_inv_cancel]
        rw [← zpow_neg, ← zpow_add] at h1; convert h1 using 2; ring
      set z : ℤ := ((i : ℤ) + 1) - (j : ℤ)
      have hqm : q ^ z.natAbs = 1 := by
        rcases Int.natAbs_eq z with hpos | hneg
        · exact by simpa using (by rw [← hpos]; exact hratio : q ^ (z.natAbs : ℤ) = 1)
        · have : q ^ (-(z.natAbs : ℤ)) = 1 := by rw [← hneg]; exact hratio
          rwa [zpow_neg, inv_eq_one, zpow_natCast] at this
      exact hq z.natAbs (by omega) (by omega) hqm
    have hsub : (((q ^ (-(1 : ℤ) * (j : ℤ)) : kˣ) : k) -
        ((q ^ (-(1 : ℤ) + -(1 : ℤ) * (i : ℤ)) : kˣ) : k)) *
        N (Pi.single (M := fun _ : Fin n ↦ k) i (1 : k)) j = 0 := by rw [sub_mul, hrel, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hdiff_ne)
  let c : Fin (n - 1) → k := fun i ↦
    N (Pi.single (M := fun _ : Fin n ↦ k) ⟨(i : ℕ), by omega⟩ (1 : k)) ⟨(i : ℕ) + 1, by omega⟩
  have hN_eq : N = subdiagonalMonodromy n c := by
    apply LinearMap.ext; intro v; ext j
    have hv : v = ∑ i : Fin n, v i • Pi.single (M := fun _ : Fin n ↦ k) i (1 : k) := by
      ext t; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_apply, subdiagonalMonodromy_apply]
    by_cases hj : (j : ℕ) = 0
    · simp only [hj, ↓reduceDIte]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, hoff i j (by omega), mul_zero]
    · simp only [hj, ↓reduceDIte]
      let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      have hi₀_val : (i₀ : ℕ) = (j : ℕ) - 1 := rfl
      rw [Finset.sum_eq_single i₀]
      · rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        have hj_eq : (⟨(i₀ : ℕ) + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
        simp [c, i₀, hj_eq]
      · intro i _ hi
        have hne : (j : ℕ) ≠ (i : ℕ) + 1 := fun heq ↦ hi (Fin.ext (by omega))
        rw [map_smul, Pi.smul_apply, smul_eq_mul, hoff i j hne, mul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hpow_ne_iff : N ^ (n - 1) ≠ 0 ↔ ∀ i : Fin (n - 1), c i ≠ 0 := by
    rw [hN_eq]
    have hprod : ∀ (v : Fin n → k) (j : Fin n),
        (subdiagonalMonodromy n c ^ (n - 1)) v j =
          if j = ⟨n - 1, by omega⟩ then (∏ i : Fin (n - 1), c i) * v ⟨0, by omega⟩ else 0 := by
      intro v j; rw [subdiagonalMonodromy_pow_apply_top hn]
      by_cases hj : j = ⟨n - 1, by omega⟩
      · subst hj
        have hle : n - 1 ≤ (⟨n - 1, by omega⟩ : Fin n).1 := le_refl _
        simp only [hle, ↓reduceDIte, ↓reduceIte, Nat.sub_self]; congr 1
        have hIco : Finset.Ico 0 (n - 1) = Finset.range (n - 1) := by ext t; simp
        rw [hIco, ← Fin.prod_univ_eq_prod_range (fun t ↦ if ht : t < n - 1 then c ⟨t, ht⟩ else 1)]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
      · have hnot : ¬ n - 1 ≤ (j : ℕ) := fun hle ↦ hj (Fin.ext (by dsimp only; omega))
        simp [hj, hnot]
    refine ⟨fun hne i hi ↦ hne ?_, fun hc hzero ↦ ?_⟩
    · apply LinearMap.ext; intro v; ext j; rw [hprod, LinearMap.zero_apply, Pi.zero_apply]
      split_ifs <;> [rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]; rfl]
    · have h1 := congrFun (LinearMap.congr_fun hzero
        (Pi.single (M := fun _ : Fin n ↦ k) ⟨0, by omega⟩ (1 : k))) ⟨n - 1, by omega⟩
      rw [hprod] at h1
      simp only [↓reduceIte, Pi.single_eq_same, mul_one, LinearMap.zero_apply, Pi.zero_apply] at h1
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h1; exact hc i hi
  have hgr_iff : N ^ (n - 1) ≠ 0 ↔
      Nontrivial (LinearMap.filtrationGraded (N.monodromyWeightFiltration 0) ((n : ℤ) - 1)) := by
    refine ⟨fun hne ↦ ?_, fun hnt hzero ↦ ?_⟩
    · obtain ⟨e, he⟩ := steinberg_monodromy_diagonal_equiv (q := q) (hpow_ne_iff.mp hne)
      rw [← hN_eq] at he
      have he_comm := Representation.IntertwiningMap.isWeilDeligneHom_iff.mp he
      let e₀ : Fin n → k := Pi.single (M := fun _ : Fin n ↦ k) ⟨0, by omega⟩ (1 : k)
      let x₀ : Fin n → k := e.symm e₀
      have hx₀_top : x₀ ∈ N.monodromyWeightFiltration 0 ((n : ℤ) - 1) := by
        have hmap := End.map_monodromyWeightFiltration_equiv e.toLinearEquiv he_comm 0 ((n : ℤ) - 1)
        have hmem : e₀ ∈ (specialMonodromy (k := k) n).monodromyWeightFiltration 0 ((n : ℤ) - 1) :=
          (mem_monodromyWeightFiltration_specialMonodromy_iff n _ _).mpr fun i hi ↦ by
            have hne0 : i ≠ ⟨0, by omega⟩ := fun h ↦ by
              have : (i : ℕ) = 0 := congrArg Fin.val h; omega
            simp [e₀, hne0]
        rw [← hmap] at hmem; obtain ⟨y, hy, hy_eq⟩ := hmem
        exact (by simpa [x₀] using congrArg e.symm hy_eq : y = x₀) ▸ hy
      have hx₀_not : x₀ ∉ N.monodromyWeightFiltration 0 (((n : ℤ) - 1) - 1) := fun hmem ↦ by
        have hmap := End.map_monodromyWeightFiltration_equiv e.toLinearEquiv he_comm 0
          (((n : ℤ) - 1) - 1)
        have hex : e₀ ∈ (specialMonodromy (k := k) n).monodromyWeightFiltration 0
            (((n : ℤ) - 1) - 1) := by rw [← hmap]; exact ⟨x₀, hmem, by simp [x₀]⟩
        have h1 := (mem_monodromyWeightFiltration_specialMonodromy_iff n _ _).mp hex
          ⟨0, by omega⟩ (by simp)
        simp [e₀] at h1
      refine ⟨⟨Submodule.Quotient.mk ⟨x₀, hx₀_top⟩, 0, fun h0 ↦ ?_⟩⟩
      rw [Submodule.Quotient.mk_eq_zero] at h0; exact hx₀_not h0
    · have hsub : Subsingleton
          (LinearMap.filtrationGraded (N.monodromyWeightFiltration 0) ((n : ℤ) - 1)) := by
        rcases eq_or_lt_of_le hn with rfl | hgt
        · simp at hzero
        · have htop1 := End.monodromyWeightFiltration_eq_top_of_pow_eq_zero (m := n - 1) hzero
            (w := 0) (k := ((n : ℤ) - 1) - 1) (by omega)
          refine ⟨fun a b ↦ ?_⟩
          induction a using Submodule.Quotient.induction_on with
          | H a =>
            induction b using Submodule.Quotient.induction_on with
            | H b =>
              rw [Submodule.Quotient.eq]
              change (a - b : Fin n → k) ∈ N.monodromyWeightFiltration 0 (((n : ℤ) - 1) - 1)
              rw [htop1]; exact Submodule.mem_top
      exact not_nontrivial_iff_subsingleton.mpr hsub hnt
  refine ⟨c, hN_eq, hpow_ne_iff, hgr_iff, fun hne ↦ ⟨?_, ?_⟩⟩
  · have hNil : IsNilpotent N := ⟨n, hN_eq ▸ subdiagonalMonodromy_pow_eq_zero hn c⟩
    rw [End.lefschetzGradedMap_eq_monodromyGradedMap]
    exact (End.isMonodromyWeightFiltration_monodromyWeightFiltration hNil 0).bijective_graded (n -
      1)
  · rw [hN_eq]; exact steinberg_monodromy_diagonal_equiv (hpow_ne_iff.mp hne)
/-- **Concrete Rational Witness for $\mathrm{Sp}(3)$ with $q = 2$.** -/
theorem specialRep_three_rat_two :
    let q : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    (specialRep q 3).IsWeilDeligne (specialScaleChar q) (specialMonodromy 3) ∧
      Representation.weilDeligneInvLFactor ⊥ (isWeilDeligne_specialRep q 3).isMonodromy
          (Multiplicative.ofAdd (1 : ℤ)) =
        1 - Polynomial.C (1 / 4 : ℚ) * Polynomial.X ∧
      Module.finrank ℚ (LinearMap.range (specialMonodromy (k := ℚ) 3)) = 2 ∧
      specialMonodromy (k := ℚ) 3 ^ 2 ≠ 0 ∧
      specialMonodromy (k := ℚ) 3 ^ 3 = 0 ∧
      ¬ (specialRep q 3).IsMonodromy (specialScaleChar q) LinearMap.id := by
  intro q
  refine ⟨isWeilDeligne_specialRep q 3, ?_, ?_, ?_, specialMonodromy_pow_eq_zero 3, ?_⟩
  · rw [weilDeligneInvLFactor_specialRep q (by omega)]; congr 2; norm_num [q]
  · have h := finrank_range_specialMonodromy_pow (k := ℚ) 3 1; rw [pow_one] at h; exact h
  · intro h0
    have hv := congrFun (LinearMap.congr_fun h0
      (Pi.single (M := fun _ : Fin 3 ↦ ℚ) (0 : Fin 3) (1 : ℚ))) (2 : Fin 3)
    rw [specialMonodromy_pow_apply] at hv; norm_num at hv
  · intro hId
    have hv := congrFun (LinearMap.congr_fun
      ((Representation.isMonodromy_iff.mp hId) (Multiplicative.ofAdd (1 : ℤ)))
      (fun _ ↦ (1 : ℚ))) (0 : Fin 3)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, specialRep_apply, val_specialScaleChar_apply, toAdd_ofAdd] at hv
    norm_num [q] at hv

private def shearGL2 : GeneralLinearGroup ℚ (Fin 2 → ℚ) :=
  { val := { toFun := fun v ↦ ![v 0 + v 1, v 1]
             map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_add_add_comm]
             map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add] }
    inv := { toFun := fun v ↦ ![v 0 - v 1, v 1]
             map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_sub_add_comm]
             map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_sub] }
    val_inv := by apply LinearMap.ext; intro v; ext i; fin_cases i <;> simp
    inv_val := by apply LinearMap.ext; intro v; ext i; fin_cases i <;> simp }
private lemma shearGL2_sub_one_sq : ((shearGL2 : End ℚ (Fin 2 → ℚ)) - 1) ^ 2 = 0 := by
  apply LinearMap.ext; intro v; ext i
  rw [sq, mul_apply_eq_comp]; fin_cases i <;> simp [shearGL2, Matrix.vecHead, Matrix.vecTail]
private def scalarTwoGL (n : ℕ) : GeneralLinearGroup ℚ (Fin n → ℚ) :=
  { val := (2 : ℚ) • 1, inv := (1 / 2 : ℚ) • 1
    val_inv := by apply LinearMap.ext; intro v; ext i; simp
    inv_val := by apply LinearMap.ext; intro v; ext i; simp }
private lemma shearGL2_ne_one : shearGL2 ≠ 1 := fun h ↦ by
  have hv := congrFun (LinearMap.congr_fun (congrArg Units.val h) ![0, 1]) 0; simp [shearGL2] at hv
/-- **Grothendieck Tame Monodromy Witness and $q = 1$ Sharpness.**
1. Over $\mathbb{Q}^2$ at $q = 2$, $\sigma = \mathrm{diag}(2, 1)$ and $\tau(x, y) = (x + y, y)$
   satisfy $\sigma \tau \sigma^{-1} = \tau^2$, $\tau \neq 1$, $N = \log_2(\tau) \neq 0$,
   `grothendieck_quasi_unipotent`, and $\sigma^{-1} N \sigma = 2^{-1} N$.
2. Sharpness at $q = 1$: $\sigma = 1$, $\tau = 2 \cdot \mathrm{id}$ on $\mathbb{Q}^1$ satisfy
   $\sigma \tau \sigma^{-1} = \tau^1$, yet $\tau^M - 1$ is never nilpotent for $M \ge 1$. -/
theorem grothendieck_tame_monodromy_witness_and_sharpness :
    (∃ σ τ : GeneralLinearGroup ℚ (Fin 2 → ℚ),
      σ * τ * σ⁻¹ = τ ^ 2 ∧ τ ≠ 1 ∧ nilpotentLog 2 (τ : End ℚ (Fin 2 → ℚ)) ≠ 0 ∧
      (∃ M : ℕ, 1 ≤ M ∧ IsNilpotent (((τ ^ M : GeneralLinearGroup ℚ (Fin 2 → ℚ)) :
        End ℚ (Fin 2 → ℚ)) - 1)) ∧ IsNilpotent (nilpotentLog 2 (τ : End ℚ (Fin 2 → ℚ))) ∧
      ((σ⁻¹ : GeneralLinearGroup ℚ (Fin 2 → ℚ)) : End ℚ (Fin 2 → ℚ)) ∘ₗ
          nilpotentLog 2 (τ : End ℚ (Fin 2 → ℚ)) ∘ₗ (σ : End ℚ (Fin 2 → ℚ)) =
        (2 : ℚ)⁻¹ • nilpotentLog 2 (τ : End ℚ (Fin 2 → ℚ))) ∧
    (∃ σ τ : GeneralLinearGroup ℚ (Fin 1 → ℚ), σ * τ * σ⁻¹ = τ ^ 1 ∧
      ∀ M : ℕ, 1 ≤ M → ¬ IsNilpotent (((τ ^ M : GeneralLinearGroup ℚ (Fin 1 → ℚ)) :
        End ℚ (Fin 1 → ℚ)) - 1)) := by
  let σ : GeneralLinearGroup ℚ (Fin 2 → ℚ) :=
    { val := { toFun := fun v ↦ ![2 * v 0, v 1]
               map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
               map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
      inv := { toFun := fun v ↦ ![(1 / 2 : ℚ) * v 0, v 1]
               map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
               map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
      val_inv := by apply LinearMap.ext; intro v; ext i; fin_cases i <;> simp
      inv_val := by apply LinearMap.ext; intro v; ext i; fin_cases i <;> simp }
  have hcomm : σ * shearGL2 * σ⁻¹ = shearGL2 ^ 2 := by
    apply Units.ext; apply LinearMap.ext; intro v; ext i; fin_cases i <;> simp [σ, shearGL2, sq]
    ring
  have hlog_ne : nilpotentLog 2 (shearGL2 : End ℚ (Fin 2 → ℚ)) ≠ 0 := fun h ↦ by
    have hv := congrFun (LinearMap.congr_fun h ![0, 1]) 0; simp [nilpotentLog_def, shearGL2] at hv
  obtain ⟨M, hM, _, hMn, _⟩ := grothendieck_quasi_unipotent (by omega : 2 ≤ 2) hcomm
  let ρId : Representation ℚ (GeneralLinearGroup ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ) :=
    { toFun := fun g ↦ (g : End ℚ (Fin 2 → ℚ)), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hmon := monodromy_conj_of_tame_generator ρId (Φ := σ⁻¹) (σ₀ := shearGL2) (q := 2) (d := 2)
    (by norm_num) (by rwa [inv_inv]) shearGL2_sub_one_sq
  refine ⟨⟨σ, shearGL2, hcomm, shearGL2_ne_one, hlog_ne, ⟨M, hM, hMn⟩, hmon.1,
    by simpa [ρId] using hmon.2⟩, 1, scalarTwoGL 1, by simp, fun M hM ⟨k, hk⟩ ↦ ?_⟩
  have hpow : ∀ m : ℕ, ((scalarTwoGL 1 ^ m : GeneralLinearGroup ℚ (Fin 1 → ℚ)) :
      End ℚ (Fin 1 → ℚ)) = ((2 : ℚ) ^ m) • 1 := fun m ↦ by
    induction m with
    | zero => apply LinearMap.ext; intro v; ext i; simp
    | succ m ih =>
      rw [pow_succ, Units.val_mul, ih, pow_succ]; apply LinearMap.ext; intro v; ext i
      simp [scalarTwoGL]; ring
  have hev : ∀ r : ℕ, (((((2 : ℚ) ^ M) • (1 : End ℚ (Fin 1 → ℚ)) - 1) ^ r)
      (fun _ ↦ (1 : ℚ))) 0 = ((2 : ℚ) ^ M - 1) ^ r := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ih, pow_succ']; ring
  exact pow_ne_zero k (sub_ne_zero.mpr (ne_of_gt
    (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) (by omega : M ≠ 0))))
    (by rw [← hev k, ← hpow M, hk]; rfl)
/-- **Non-Semisimple Frobenius-Semisimplification Witness.** Over $\mathbb{Q}^2$, $r(\Phi) =
\Phi_s \Phi_u$ ($\Phi_s = 2 \cdot \mathrm{id}$, $\Phi_u(x, y) = (x + y, y) \neq 1$) satisfies
`HasJordanDecomposition` and `IsWeilDeligne` with $N = 0$, while $r^{\mathrm{ss}}(\Phi) = \Phi_s
\neq r(\Phi)$. -/
private theorem frobeniusSemisimplify_nonsemisimple_witness :
    let q : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    ∃ (r : Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ)) (Φs : End ℚ (Fin 2 → ℚ))
      (Φu : GeneralLinearGroup ℚ (Fin 2 → ℚ))
      (hcomm : ∀ w, Commute (r w) (Φu : End ℚ (Fin 2 → ℚ))),
      Φu ≠ 1 ∧
      HasJordanDecomposition (r (Multiplicative.ofAdd (1 : ℤ))) Φs (Φu : End ℚ (Fin 2 → ℚ)) ∧
      r.IsWeilDeligne (specialScaleChar q) 0 ∧
      (frobeniusSemisimplify r (MonoidHom.id _) Φu hcomm).IsWeilDeligne (specialScaleChar q) 0 ∧
      frobeniusSemisimplify r (MonoidHom.id _) Φu hcomm (Multiplicative.ofAdd (1 : ℤ)) = Φs ∧
      frobeniusSemisimplify r (MonoidHom.id _) Φu hcomm (Multiplicative.ofAdd (1 : ℤ)) ≠
        r (Multiplicative.ofAdd (1 : ℤ)) := by
  intro q
  let Φ : GeneralLinearGroup ℚ (Fin 2 → ℚ) := scalarTwoGL 2 * shearGL2
  have hsu : Commute (scalarTwoGL 2) shearGL2 := by
    apply Units.ext; apply LinearMap.ext; intro v; ext i
    fin_cases i <;> simp [scalarTwoGL, shearGL2]
  let r : Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ) :=
    { toFun := fun w ↦ ((Φ ^ Multiplicative.toAdd w : GeneralLinearGroup ℚ (Fin 2 → ℚ)) :
        End ℚ (Fin 2 → ℚ))
      map_one' := by simp, map_mul' := fun _ _ ↦ by simp [toAdd_mul, zpow_add] }
  have hcomm : ∀ w, Commute (r w) (shearGL2 : End ℚ (Fin 2 → ℚ)) := fun w ↦
    congrArg Units.val ((hsu.mul_left (Commute.refl shearGL2)).zpow_left (Multiplicative.toAdd w))
  have hr1 : r (Multiplicative.ofAdd (1 : ℤ)) = (scalarTwoGL 2 : End ℚ (Fin 2 → ℚ)) * shearGL2 :=
    by simp [r, Φ]
  have hΦ_eval : ∀ x : Fin 2 → ℚ, r (Multiplicative.ofAdd (1 : ℤ)) x = ![2 * (x 0 + x 1), 2 * x 1]
      := fun x ↦ by rw [hr1]; ext i; fin_cases i <;> simp [scalarTwoGL, shearGL2]
  have hJ : HasJordanDecomposition (r (Multiplicative.ofAdd (1 : ℤ)))
      (scalarTwoGL 2 : End ℚ (Fin 2 → ℚ)) (shearGL2 : End ℚ (Fin 2 → ℚ)) := by
    refine ⟨hr1, congrArg Units.val hsu, Units.isUnit (scalarTwoGL 2),
      ⟨2, shearGL2_sub_one_sq⟩, ?_, ?_⟩
    · intro μ m v hv
      by_cases hμ : μ = 2
      · subst hμ; ext i; fin_cases i <;> simp [scalarTwoGL]
      · have hzero : ∀ k (x : Fin 2 → ℚ), x ∈ LinearMap.ker
            ((r (Multiplicative.ofAdd (1 : ℤ)) - μ • 1) ^ k) → x = 0 := fun k ↦ by
          induction k with
          | zero => intro x hx; simpa using hx
          | succ k ih =>
            intro x hx
            have h1 : (r (Multiplicative.ofAdd (1 : ℤ)) - μ • 1) x = 0 :=
              ih _ (by rwa [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ])
            have hc1 : 2 * x 1 - μ * x 1 = 0 := by have := congrFun h1 1; simpa [hΦ_eval] using this
            have hc0 : 2 * (x 0 + x 1) - μ * x 0 = 0 := by
              have := congrFun h1 0; simpa [hΦ_eval] using this
            have hne : (2 : ℚ) - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
            have hx1 : x 1 = 0 := (mul_eq_zero.mp (by linarith : (2 - μ) * _ = 0)).resolve_left hne
            have hx0 : x 0 = 0 := (mul_eq_zero.mp (by linarith : (2 - μ) * _ = 0)).resolve_left hne
            ext i; fin_cases i <;> assumption
        rw [hzero m v hv, map_zero, smul_zero]
    · rw [eq_top_iff]; intro v _
      refine le_iSup₂ (f := fun (μ : ℚ) (m : ℕ) ↦
        LinearMap.ker ((r (Multiplicative.ofAdd (1 : ℤ)) - μ • 1) ^ m)) (2 : ℚ) 2 ?_
      have hsq : r (Multiplicative.ofAdd (1 : ℤ)) - (2 : ℚ) • 1 =
          (2 : ℚ) • ((shearGL2 : End ℚ (Fin 2 → ℚ)) - 1) := by
        apply LinearMap.ext; intro x; ext i
        fin_cases i <;> simp [hΦ_eval, shearGL2, Matrix.vecHead, Matrix.vecTail]; ring
      rw [LinearMap.mem_ker, hsq, _root_.smul_pow, shearGL2_sub_one_sq, smul_zero,
        LinearMap.zero_apply]
  have hWD := Representation.isWeilDeligne_zero (specialScaleChar q) r
  have hss_eq : frobeniusSemisimplify r (MonoidHom.id _) shearGL2 hcomm
      (Multiplicative.ofAdd (1 : ℤ)) = (scalarTwoGL 2 : End ℚ (Fin 2 → ℚ)) :=
    frobeniusSemisimplify_apply_deg_one r (MonoidHom.id _) shearGL2 hcomm rfl hJ.mul_eq
  refine ⟨r, (scalarTwoGL 2 : End ℚ (Fin 2 → ℚ)), shearGL2, hcomm, shearGL2_ne_one, hJ, hWD,
    isWeilDeligne_frobeniusSemisimplify hWD (MonoidHom.id _) (Multiplicative.ofAdd (1 : ℤ))
      shearGL2 hJ hcomm, hss_eq, fun heq ↦ shearGL2_ne_one (Units.ext ?_)⟩
  simpa [← mul_assoc] using (congrArg
    ((((scalarTwoGL 2)⁻¹ : GeneralLinearGroup ℚ (Fin 2 → ℚ)) : End ℚ (Fin 2 → ℚ)) * ·)
    (show (scalarTwoGL 2 : End ℚ (Fin 2 → ℚ)) * 1 = (scalarTwoGL 2 : End ℚ (Fin 2 → ℚ)) * shearGL2
      by rw [mul_one, ← hJ.mul_eq, ← hss_eq, heq])).symm
end SteinbergUniqueness
end PaperLib.AlgebraicGeometry.IgusaLubinTate
