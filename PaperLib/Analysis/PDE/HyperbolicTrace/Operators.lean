/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Homogeneous Planar Differential Operators, Symbols, and Characteristic Factorization

This module develops arbitrary-order homogeneous constant-coefficient planar linear differential
operators on $\mathbb{R} \times \mathbb{R}$, their formal $L^2$ adjoints, homogeneous polynomial
symbols, higher-order iterated coordinate partial derivatives and Schwarz symmetry, directional and
characteristic transport derivatives, and permutation-invariant iterated transport factorizations
via characteristic polynomials. Fourth-order and second-order operators are provided as thin
specializations.

All theorems are proved under standard Lean axioms.

## Main definitions

* `PaperLib.HyperbolicTrace.planarHomogOp`, `PaperLib.HyperbolicTrace.planarHomogAdjoint`,
  `PaperLib.HyperbolicTrace.planarHomogSymbol`: order-`n` homogeneous constant-coefficient planar
  differential operator, formal $L^2$ adjoint, and polynomial symbol.
* `PaperLib.HyperbolicTrace.planarFourthOrderOp`,
  `PaperLib.HyperbolicTrace.planarFourthOrderAdjoint`,
  `PaperLib.HyperbolicTrace.planarFourthOrderSymbol`,
  `PaperLib.HyperbolicTrace.planarSecondOrderOp`: fourth-order and second-order specializations.
* `PaperLib.HyperbolicTrace.transportDeriv`, `PaperLib.HyperbolicTrace.dirDeriv`,
  `PaperLib.HyperbolicTrace.iteratedTransportDeriv`: first-order planar transport and directional
  derivatives and iterated transport compositions.
* `PaperLib.HyperbolicTrace.characteristicPoly`,
  `PaperLib.HyperbolicTrace.IsHyperbolicSymbol`: characteristic polynomial and non-degenerate strict
  hyperbolicity of homogeneous planar symbols.

## Main results

* `PaperLib.HyperbolicTrace.partialSnd_iterate_partialFst`,
  `PaperLib.HyperbolicTrace.partialFst_iterate_partialSnd`,
  `PaperLib.HyperbolicTrace.iterate_partialSnd_iterate_partialFst_eq`: general Schwarz symmetry for
  iterated planar coordinate partial derivatives on `C^(i + j)` maps.
* `PaperLib.HyperbolicTrace.transportDeriv_comm`, `PaperLib.HyperbolicTrace.transportDeriv_two_eq`,
  `PaperLib.HyperbolicTrace.iteratedTransportDeriv_eq_sum`,
  `PaperLib.HyperbolicTrace.iteratedTransportDeriv_perm`,
  `PaperLib.HyperbolicTrace.iteratedTransportDeriv_ofFn_perm`: commutativity, characteristic
  polynomial expansion, and permutation invariance of iterated transport derivatives.
* `PaperLib.HyperbolicTrace.isHyperbolicSymbol_coeff_eq_characteristicPoly`,
  `PaperLib.HyperbolicTrace.planarHomogSymbol_ne_zero_of_isHyperbolicSymbol`,
  `PaperLib.HyperbolicTrace.planarHomogOp_eq_iteratedTransportDeriv`,
  `PaperLib.HyperbolicTrace.planarFourthOrderOp_eq_iterated_transport`,
  `PaperLib.HyperbolicTrace.planarSecondOrderOp_eq_iterated_transport`: Vieta coefficient
  extraction, off-characteristic nonvanishing, and characteristic transport factorization.

## References

* Lars Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003,
  doi:10.1007/978-3-642-61497-2.
* Sylvie Benzoni-Gavage and Denis Serre, *Multi-dimensional hyperbolic partial differential
  equations*, Oxford University Press, 2006, doi:10.1093/acprof:oso/9780199211234.001.0001.
* Kurt O. Friedrichs, *Symmetric positive linear differential equations*, Comm. Pure Appl. Math.
  11 (1958), 333–418, doi:10.1002/cpa.3160110306.
* Reiko Sakamoto, *Mixed problems for hyperbolic equations I. Energy inequalities*, J. Math. Kyoto
  Univ. 10 (1970), 349–373, doi:10.1215/kjm/1250523767.
* Jeffrey Rauch, *Symmetric positive systems with boundary characteristic of constant
  multiplicity*, Trans. Amer. Math. Soc. 291 (1985), 167–187,
  doi:10.1090/s0002-9947-1985-0797053-4.
-/

public section

noncomputable section

namespace PaperLib.HyperbolicTrace

open Set
open scoped ContDiff

/-! ### 1. Higher-Order Coordinate Partials and Schwarz Symmetry -/

section IteratedPlanarPartial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma partialFst_const_fun (c : E) : partialFst (fun _ : ℝ × ℝ ↦ c) = 0 :=
  funext fun p ↦ partialFst_const c p

private lemma partialSnd_const_fun (c : E) : partialSnd (fun _ : ℝ × ℝ ↦ c) = 0 :=
  funext fun p ↦ partialSnd_const c p

private lemma partialFst_zero_fun : partialFst (0 : ℝ × ℝ → E) = 0 :=
  partialFst_const_fun 0

private lemma partialSnd_zero_fun : partialSnd (0 : ℝ × ℝ → E) = 0 :=
  partialSnd_const_fun 0

/-- Congruence of iterated first partial derivatives `partialFst^[k]` on an open planar domain. -/
theorem iterate_partialFst_congrOn {k : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {u v : ℝ × ℝ → E} {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn u v Ω) :
    partialFst^[k] u p = partialFst^[k] v p := by
  induction k generalizing p with
  | zero => exact h hp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact partialFst_congrOn hΩ hp fun q hq ↦ ih hq

/-- Congruence of iterated second partial derivatives `partialSnd^[k]` on an open planar domain. -/
theorem iterate_partialSnd_congrOn {k : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {u v : ℝ × ℝ → E} {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn u v Ω) :
    partialSnd^[k] u p = partialSnd^[k] v p := by
  induction k generalizing p with
  | zero => exact h hp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact partialSnd_congrOn hΩ hp fun q hq ↦ ih hq

/-- Vanishing of positive-order iterated first partial derivatives on constant maps. -/
@[simp]
theorem iterate_partialFst_succ_const (k : ℕ) (c : E) (p : ℝ × ℝ) :
    partialFst^[k + 1] (fun _ : ℝ × ℝ ↦ c) p = 0 := by
  rw [Function.iterate_succ_apply, partialFst_const_fun]
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact partialFst_congrOn isOpen_univ (mem_univ p) (fun q _ ↦ ih q) |>.trans
      (partialFst_const 0 p)

/-- Vanishing of positive-order iterated second partial derivatives on constant maps. -/
@[simp]
theorem iterate_partialSnd_succ_const (k : ℕ) (c : E) (p : ℝ × ℝ) :
    partialSnd^[k + 1] (fun _ : ℝ × ℝ ↦ c) p = 0 := by
  rw [Function.iterate_succ_apply, partialSnd_const_fun]
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact partialSnd_congrOn isOpen_univ (mem_univ p) (fun q _ ↦ ih q) |>.trans
      (partialSnd_const 0 p)

/-- Regularity order reduction for `partialFst^[k]` on an open planar domain. -/
theorem ContDiffOn.iterate_partialFst {k : ℕ} {m : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → E} (hu : ContDiffOn ℝ (m + k) u Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ m (partialFst^[k] u) Ω := by
  induction k generalizing u with
  | zero => simpa using hu
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hu' : ContDiffOn ℝ ((m + (k : ℕ)) + 1) u Ω := by
      simpa [Nat.cast_add, add_assoc] using hu
    exact ih (hu'.partialFst hΩ)

/-- Regularity order reduction for `partialSnd^[k]` on an open planar domain. -/
theorem ContDiffOn.iterate_partialSnd {k : ℕ} {m : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → E} (hu : ContDiffOn ℝ (m + k) u Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ m (partialSnd^[k] u) Ω := by
  induction k generalizing u with
  | zero => simpa using hu
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hu' : ContDiffOn ℝ ((m + (k : ℕ)) + 1) u Ω := by
      simpa [Nat.cast_add, add_assoc] using hu
    exact ih (hu'.partialSnd hΩ)

private lemma partialFst_finset_sum {ι : Type*} (s : Finset ι) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ι → ℝ × ℝ → E} (hF : ∀ i ∈ s, ContDiffOn ℝ 1 (F i) Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (fun q ↦ ∑ i ∈ s, F i q) p = ∑ i ∈ s, partialFst (F i) p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha1 : ContDiffOn ℝ 1 (F a) Ω := hF a (Finset.mem_insert_self a s)
    have hs1 : ContDiffOn ℝ 1 (fun q ↦ ∑ i ∈ s, F i q) Ω :=
      ContDiffOn.sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hEq : EqOn (fun q ↦ ∑ i ∈ insert a s, F i q)
        (fun q ↦ F a q + ∑ i ∈ s, F i q) Ω := fun q _ ↦ Finset.sum_insert ha
    rw [partialFst_congrOn hΩ hp hEq, ha1.partialFst_add hs1 hΩ hp,
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma partialSnd_finset_sum {ι : Type*} (s : Finset ι) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ι → ℝ × ℝ → E} (hF : ∀ i ∈ s, ContDiffOn ℝ 1 (F i) Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (fun q ↦ ∑ i ∈ s, F i q) p = ∑ i ∈ s, partialSnd (F i) p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha1 : ContDiffOn ℝ 1 (F a) Ω := hF a (Finset.mem_insert_self a s)
    have hs1 : ContDiffOn ℝ 1 (fun q ↦ ∑ i ∈ s, F i q) Ω :=
      ContDiffOn.sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hEq : EqOn (fun q ↦ ∑ i ∈ insert a s, F i q)
        (fun q ↦ F a q + ∑ i ∈ s, F i q) Ω := fun q _ ↦ Finset.sum_insert ha
    rw [partialSnd_congrOn hΩ hp hEq, ha1.partialSnd_add hs1 hΩ hp,
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Mixed second partial symmetry $\partial_2 \partial_1 u = \partial_1 \partial_2 u$ on $C^2$. -/
theorem partialSnd_partialFst_eq {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {u : ℝ × ℝ → E} (hu : ContDiffOn ℝ 2 u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (partialFst u) p = partialFst (partialSnd u) p :=
  (partialFst_partialSnd_eq_partialSnd_partialFst hΩ hu hp).symm

/-- Higher-order Schwarz symmetry commuting $\partial_2$ across $\partial_1^i$ on $C^{i + 1}$ maps
over an open planar set. -/
theorem partialSnd_iterate_partialFst {i : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {u : ℝ × ℝ → E} (hu : ContDiffOn ℝ (i + 1 : ℕ) u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (partialFst^[i] u) p = partialFst^[i] (partialSnd u) p := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    have hcast : ((i + 1 + 1 : ℕ) : WithTop ℕ∞) = ((i + 1 : ℕ) : WithTop ℕ∞) + 1 := by norm_cast
    have hu_succ : ContDiffOn ℝ (((i + 1 : ℕ) : WithTop ℕ∞) + 1) u Ω := hcast ▸ hu
    have huF : ContDiffOn ℝ (i + 1 : ℕ) (partialFst u) Ω := hu_succ.partialFst hΩ
    have hu2 : ContDiffOn ℝ 2 u Ω :=
      hu.of_le (by exact_mod_cast (by omega : 2 ≤ i + 1 + 1))
    rw [Function.iterate_succ_apply, ih huF]
    rw [Function.iterate_succ_apply]
    exact iterate_partialFst_congrOn hΩ hp fun q hq ↦ partialSnd_partialFst_eq hΩ hu2 hq

/-- Higher-order Schwarz symmetry commuting $\partial_1$ across $\partial_2^j$ on $C^{j + 1}$ maps
over an open planar set. -/
theorem partialFst_iterate_partialSnd {j : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {u : ℝ × ℝ → E} (hu : ContDiffOn ℝ (j + 1 : ℕ) u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (partialSnd^[j] u) p = partialSnd^[j] (partialFst u) p := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    have hcast : ((j + 1 + 1 : ℕ) : WithTop ℕ∞) = ((j + 1 : ℕ) : WithTop ℕ∞) + 1 := by norm_cast
    have hu_succ : ContDiffOn ℝ (((j + 1 : ℕ) : WithTop ℕ∞) + 1) u Ω := hcast ▸ hu
    have huS : ContDiffOn ℝ (j + 1 : ℕ) (partialSnd u) Ω := hu_succ.partialSnd hΩ
    have hu2 : ContDiffOn ℝ 2 u Ω :=
      hu.of_le (by exact_mod_cast (by omega : 2 ≤ j + 1 + 1))
    rw [Function.iterate_succ_apply, ih huS]
    rw [Function.iterate_succ_apply]
    exact iterate_partialSnd_congrOn hΩ hp fun q hq ↦
      partialFst_partialSnd_eq_partialSnd_partialFst hΩ hu2 hq

/-- General Schwarz symmetry $\partial_2^j \partial_1^i u = \partial_1^i \partial_2^j u$ on
$C^{i + j}$ planar maps over an open set. -/
theorem iterate_partialSnd_iterate_partialFst_eq {i j : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {u : ℝ × ℝ → E} (hu : ContDiffOn ℝ (i + j : ℕ) u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd^[j] (partialFst^[i] u) p = partialFst^[i] (partialSnd^[j] u) p := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    have hu_i1 : ContDiffOn ℝ (i + 1 : ℕ) u Ω :=
      hu.of_le (by exact_mod_cast (by omega : i + 1 ≤ i + (j + 1)))
    have hcast : ((i + (j + 1) : ℕ) : WithTop ℕ∞) = ((i + j : ℕ) : WithTop ℕ∞) + 1 := by
      norm_cast
    have hu_succ : ContDiffOn ℝ (((i + j : ℕ) : WithTop ℕ∞) + 1) u Ω := hcast ▸ hu
    have huS : ContDiffOn ℝ (i + j : ℕ) (partialSnd u) Ω := hu_succ.partialSnd hΩ
    have hcomm : partialSnd^[j] (partialSnd (partialFst^[i] u)) p =
        partialSnd^[j] (partialFst^[i] (partialSnd u)) p :=
      iterate_partialSnd_congrOn hΩ hp fun q hq ↦ partialSnd_iterate_partialFst hΩ hu_i1 hq
    rw [Function.iterate_succ_apply, hcomm, ih huS, ← Function.iterate_succ_apply]

end IteratedPlanarPartial

/-! ### 2. Homogeneous Planar Differential Operators, Adjoints, and Symbols -/

section PlanarOperators

/-- Order-`n` homogeneous constant-coefficient planar linear differential operator
$L u = \sum_{j=0}^n a_j \partial_1^{n-j} \partial_2^j u$ on $\mathbb{R} \times \mathbb{R}$. -/
@[expose] def planarHomogOp {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (a : Fin (n + 1) → 𝕜)
    (u : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) : 𝕜 :=
  ∑ j : Fin (n + 1), a j * partialFst^[n - j.1] (partialSnd^[j.1] u) p

/-- Definitional unfolding of `PaperLib.HyperbolicTrace.planarHomogOp`. -/
theorem planarHomogOp_def {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (a : Fin (n + 1) → 𝕜)
    (u : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    planarHomogOp n a u p =
      ∑ j : Fin (n + 1), a j * partialFst^[n - j.1] (partialSnd^[j.1] u) p :=
  rfl

/-- Positive-order homogeneous constant-coefficient planar operators annihilate constant maps. -/
@[simp]
theorem planarHomogOp_const {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 0 < n) (a : Fin (n + 1) → 𝕜)
    (c : 𝕜) (p : ℝ × ℝ) :
    planarHomogOp n a (fun _ ↦ c) p = 0 := by
  rw [planarHomogOp_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j.1 = 0
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - j.1 ≠ 0)
    rw [hm, hj, Function.iterate_zero_apply, iterate_partialFst_succ_const, mul_zero]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hzero : partialSnd^[j.1] (fun _ : ℝ × ℝ ↦ c) = 0 :=
      funext fun q ↦ by rw [hk, iterate_partialSnd_succ_const]; rfl
    rw [hzero]
    by_cases hrem : n - j.1 = 0
    · simp [hrem]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hrem
      rw [hm]
      have h0 : (0 : ℝ × ℝ → 𝕜) = fun _ ↦ (0 : 𝕜) := rfl
      rw [h0, iterate_partialFst_succ_const, mul_zero]

/-- Formal $L^2$ adjoint
$L^* v = (-1)^n \sum_{j=0}^n \overline{a_j} \partial_1^{n-j} \partial_2^j v$
of `PaperLib.HyperbolicTrace.planarHomogOp` on $\mathbb{R} \times \mathbb{R}$. -/
@[expose] def planarHomogAdjoint {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (a : Fin (n + 1) → 𝕜)
    (v : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) : 𝕜 :=
  (-1 : 𝕜) ^ n *
    ∑ j : Fin (n + 1), star (a j) * partialFst^[n - j.1] (partialSnd^[j.1] v) p

/-- Definitional unfolding of `PaperLib.HyperbolicTrace.planarHomogAdjoint`. -/
theorem planarHomogAdjoint_def {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (a : Fin (n + 1) → 𝕜)
    (v : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    planarHomogAdjoint n a v p =
      (-1 : 𝕜) ^ n *
        ∑ j : Fin (n + 1), star (a j) * partialFst^[n - j.1] (partialSnd^[j.1] v) p :=
  rfl

/-- Positive-order formal adjoints annihilate constant maps. -/
@[simp]
theorem planarHomogAdjoint_const {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 0 < n) (a : Fin (n + 1) → 𝕜)
    (c : 𝕜) (p : ℝ × ℝ) :
    planarHomogAdjoint n a (fun _ ↦ c) p = 0 := by
  rw [planarHomogAdjoint_def]
  have hsum :
      (∑ j : Fin (n + 1), star (a j) * partialFst^[n - j.1] (partialSnd^[j.1] (fun _ ↦ c)) p) =
        0 := by
    have hop := planarHomogOp_const hn (fun j ↦ star (a j)) c p
    simpa [planarHomogOp_def] using hop
  rw [hsum, mul_zero]

/-- Real-coefficient relation between `planarHomogAdjoint` and `planarHomogOp`. -/
theorem planarHomogAdjoint_real (n : ℕ) (a : Fin (n + 1) → ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    planarHomogAdjoint n a v p = (-1 : ℝ) ^ n * planarHomogOp n a v p := by
  simp [planarHomogAdjoint_def, planarHomogOp_def]

/-- For real coefficients and even order `n`, `planarHomogAdjoint` equals `planarHomogOp`. -/
theorem planarHomogAdjoint_real_of_even {n : ℕ} (hn : Even n) (a : Fin (n + 1) → ℝ)
    (v : ℝ × ℝ → ℝ) :
    planarHomogAdjoint n a v = planarHomogOp n a v := by
  ext p
  rw [planarHomogAdjoint_real, hn.neg_one_pow, one_mul]

/-- Order-`n` homogeneous polynomial symbol
$P(\xi) = \sum_{j=0}^n a_j \xi_1^{n-j} \xi_2^j$ of `PaperLib.HyperbolicTrace.planarHomogOp`. -/
@[expose] def planarHomogSymbol {𝕜 : Type*} [CommRing 𝕜] [Algebra ℝ 𝕜]
    (n : ℕ) (a : Fin (n + 1) → 𝕜) (ξ : ℝ × ℝ) : 𝕜 :=
  ∑ j : Fin (n + 1), a j * algebraMap ℝ 𝕜 ξ.1 ^ (n - j.1) * algebraMap ℝ 𝕜 ξ.2 ^ j.1

/-- Definitional unfolding of `PaperLib.HyperbolicTrace.planarHomogSymbol`. -/
theorem planarHomogSymbol_def {𝕜 : Type*} [CommRing 𝕜] [Algebra ℝ 𝕜]
    (n : ℕ) (a : Fin (n + 1) → 𝕜) (ξ : ℝ × ℝ) :
    planarHomogSymbol n a ξ =
      ∑ j : Fin (n + 1), a j * algebraMap ℝ 𝕜 ξ.1 ^ (n - j.1) * algebraMap ℝ 𝕜 ξ.2 ^ j.1 :=
  rfl

/-- Real evaluation formula for `PaperLib.HyperbolicTrace.planarHomogSymbol`. -/
theorem planarHomogSymbol_real_apply (n : ℕ) (a : Fin (n + 1) → ℝ) (ξ : ℝ × ℝ) :
    planarHomogSymbol n a ξ = ∑ j : Fin (n + 1), a j * ξ.1 ^ (n - j.1) * ξ.2 ^ j.1 :=
  rfl

/-- Positive-order homogeneous symbols vanish at the origin `(0, 0)`. -/
@[simp]
theorem planarHomogSymbol_zero {𝕜 : Type*} [CommRing 𝕜] [Algebra ℝ 𝕜]
    {n : ℕ} (hn : 0 < n) (a : Fin (n + 1) → 𝕜) :
    planarHomogSymbol n a (0, 0) = 0 := by
  rw [planarHomogSymbol_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j.1 = 0
  · simp [hj, Nat.ne_of_gt hn]
  · simp [hj]

/-- Degree-`n` homogeneity of `PaperLib.HyperbolicTrace.planarHomogSymbol` under scaling. -/
theorem planarHomogSymbol_smul {𝕜 : Type*} [CommRing 𝕜] [Algebra ℝ 𝕜]
    (n : ℕ) (a : Fin (n + 1) → 𝕜) (c : ℝ) (ξ : ℝ × ℝ) :
    planarHomogSymbol n a (c • ξ) = algebraMap ℝ 𝕜 c ^ n * planarHomogSymbol n a ξ := by
  rw [planarHomogSymbol_def, planarHomogSymbol_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (c • ξ).1 = c * ξ.1 := rfl
  have h2 : (c • ξ).2 = c * ξ.2 := rfl
  rw [h1, h2, map_mul, map_mul, mul_pow, mul_pow]
  have hpow : algebraMap ℝ 𝕜 c ^ (n - j.1) * algebraMap ℝ 𝕜 c ^ j.1 =
      algebraMap ℝ 𝕜 c ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]
  calc
    a j * (algebraMap ℝ 𝕜 c ^ (n - j.1) * algebraMap ℝ 𝕜 ξ.1 ^ (n - j.1)) *
        (algebraMap ℝ 𝕜 c ^ j.1 * algebraMap ℝ 𝕜 ξ.2 ^ j.1)
      = (algebraMap ℝ 𝕜 c ^ (n - j.1) * algebraMap ℝ 𝕜 c ^ j.1) *
          (a j * algebraMap ℝ 𝕜 ξ.1 ^ (n - j.1) * algebraMap ℝ 𝕜 ξ.2 ^ j.1) := by ring
    _ = algebraMap ℝ 𝕜 c ^ n *
          (a j * algebraMap ℝ 𝕜 ξ.1 ^ (n - j.1) * algebraMap ℝ 𝕜 ξ.2 ^ j.1) := by rw [hpow]

/-! #### 2a. Fourth-Order and Second-Order Specializations -/

/-- Fourth-order constant-coefficient planar linear differential operator
$L u = \sum_{j=0}^4 a_j \partial_1^{4-j} \partial_2^j u$ on $\mathbb{R} \times \mathbb{R}$,
specialized from `PaperLib.HyperbolicTrace.planarHomogOp 4`. -/
@[expose] def planarFourthOrderOp {𝕜 : Type*} [RCLike 𝕜] (a : Fin 5 → 𝕜)
    (u : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) : 𝕜 :=
  planarHomogOp 4 a u p

/-- Explicit five-term unfolding of `PaperLib.HyperbolicTrace.planarFourthOrderOp`. -/
theorem planarFourthOrderOp_def {𝕜 : Type*} [RCLike 𝕜] (a : Fin 5 → 𝕜)
    (u : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    planarFourthOrderOp a u p =
      a 0 * partialFst (partialFst (partialFst (partialFst u))) p +
        a 1 * partialFst (partialFst (partialFst (partialSnd u))) p +
        a 2 * partialFst (partialFst (partialSnd (partialSnd u))) p +
        a 3 * partialFst (partialSnd (partialSnd (partialSnd u))) p +
        a 4 * partialSnd (partialSnd (partialSnd (partialSnd u))) p := by
  change (∑ j : Fin 5, a j * partialFst^[4 - j.1] (partialSnd^[j.1] u) p) = _
  rw [Fin.sum_univ_five]
  rfl

/-- Constant maps are annihilated by `PaperLib.HyperbolicTrace.planarFourthOrderOp`. -/
@[simp]
theorem planarFourthOrderOp_const {𝕜 : Type*} [RCLike 𝕜] (a : Fin 5 → 𝕜)
    (c : 𝕜) (p : ℝ × ℝ) :
    planarFourthOrderOp a (fun _ ↦ c) p = 0 :=
  planarHomogOp_const (by decide) a c p

/-- Formal $L^2$ adjoint
$L^* v = \sum_{j=0}^4 \overline{a_j} \partial_1^{4-j} \partial_2^j v$ of
`PaperLib.HyperbolicTrace.planarFourthOrderOp` on $\mathbb{R} \times \mathbb{R}$. -/
@[expose] def planarFourthOrderAdjoint {𝕜 : Type*} [RCLike 𝕜] (a : Fin 5 → 𝕜)
    (v : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) : 𝕜 :=
  planarHomogAdjoint 4 a v p

/-- Explicit five-term unfolding of `PaperLib.HyperbolicTrace.planarFourthOrderAdjoint`. -/
theorem planarFourthOrderAdjoint_def {𝕜 : Type*} [RCLike 𝕜] (a : Fin 5 → 𝕜)
    (v : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    planarFourthOrderAdjoint a v p =
      star (a 0) * partialFst (partialFst (partialFst (partialFst v))) p +
        star (a 1) * partialFst (partialFst (partialFst (partialSnd v))) p +
        star (a 2) * partialFst (partialFst (partialSnd (partialSnd v))) p +
        star (a 3) * partialFst (partialSnd (partialSnd (partialSnd v))) p +
        star (a 4) * partialSnd (partialSnd (partialSnd (partialSnd v))) p := by
  change (-1 : 𝕜) ^ 4 *
      (∑ j : Fin 5, star (a j) * partialFst^[4 - j.1] (partialSnd^[j.1] v) p) = _
  rw [Fin.sum_univ_five]
  norm_num

/-- Constant maps are annihilated by `PaperLib.HyperbolicTrace.planarFourthOrderAdjoint`. -/
@[simp]
theorem planarFourthOrderAdjoint_const {𝕜 : Type*} [RCLike 𝕜] (a : Fin 5 → 𝕜)
    (c : 𝕜) (p : ℝ × ℝ) :
    planarFourthOrderAdjoint a (fun _ ↦ c) p = 0 :=
  planarHomogAdjoint_const (by decide) a c p

/-- For real coefficients, `PaperLib.HyperbolicTrace.planarFourthOrderAdjoint` coincides with
`PaperLib.HyperbolicTrace.planarFourthOrderOp`. -/
@[simp]
theorem planarFourthOrderAdjoint_real (a : Fin 5 → ℝ) (v : ℝ × ℝ → ℝ) :
    planarFourthOrderAdjoint a v = planarFourthOrderOp a v :=
  planarHomogAdjoint_real_of_even (by decide) a v

/-- Fourth-order characteristic polynomial symbol
$P(\xi) = \sum_{j=0}^4 a_j \xi_1^{4-j} \xi_2^j$ of
`PaperLib.HyperbolicTrace.planarFourthOrderOp`. -/
@[expose] def planarFourthOrderSymbol {𝕜 : Type*} [CommRing 𝕜] [Algebra ℝ 𝕜]
    (a : Fin 5 → 𝕜) (ξ : ℝ × ℝ) : 𝕜 :=
  planarHomogSymbol 4 a ξ

/-- Explicit five-term unfolding of `PaperLib.HyperbolicTrace.planarFourthOrderSymbol`. -/
theorem planarFourthOrderSymbol_def {𝕜 : Type*} [CommRing 𝕜] [Algebra ℝ 𝕜]
    (a : Fin 5 → 𝕜) (ξ : ℝ × ℝ) :
    planarFourthOrderSymbol a ξ =
      a 0 * algebraMap ℝ 𝕜 ξ.1 ^ 4 +
        a 1 * algebraMap ℝ 𝕜 ξ.1 ^ 3 * algebraMap ℝ 𝕜 ξ.2 +
        a 2 * algebraMap ℝ 𝕜 ξ.1 ^ 2 * algebraMap ℝ 𝕜 ξ.2 ^ 2 +
        a 3 * algebraMap ℝ 𝕜 ξ.1 * algebraMap ℝ 𝕜 ξ.2 ^ 3 +
        a 4 * algebraMap ℝ 𝕜 ξ.2 ^ 4 := by
  change (∑ j : Fin 5, a j * algebraMap ℝ 𝕜 ξ.1 ^ (4 - j.1) * algebraMap ℝ 𝕜 ξ.2 ^ j.1) = _
  rw [Fin.sum_univ_five]
  norm_num

/-- Real evaluation formula for `PaperLib.HyperbolicTrace.planarFourthOrderSymbol`. -/
theorem planarFourthOrderSymbol_real_apply (a : Fin 5 → ℝ) (ξ : ℝ × ℝ) :
    planarFourthOrderSymbol a ξ =
      a 0 * ξ.1 ^ 4 + a 1 * ξ.1 ^ 3 * ξ.2 + a 2 * ξ.1 ^ 2 * ξ.2 ^ 2 +
        a 3 * ξ.1 * ξ.2 ^ 3 + a 4 * ξ.2 ^ 4 :=
  planarFourthOrderSymbol_def a ξ

/-- Fourth-order homogeneous symbols vanish at the origin `(0, 0)`. -/
@[simp]
theorem planarFourthOrderSymbol_zero {𝕜 : Type*} [CommRing 𝕜] [Algebra ℝ 𝕜]
    (a : Fin 5 → 𝕜) :
    planarFourthOrderSymbol a (0, 0) = 0 :=
  planarHomogSymbol_zero (by decide) a

/-- Second-order constant-coefficient planar linear differential operator
$b_0 \partial_1^2 u + b_1 \partial_1 \partial_2 u + b_2 \partial_2^2 u$, specialized from
`PaperLib.HyperbolicTrace.planarHomogOp 2`. -/
@[expose] def planarSecondOrderOp {𝕜 : Type*} [RCLike 𝕜] (b : Fin 3 → 𝕜)
    (u : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) : 𝕜 :=
  planarHomogOp 2 b u p

/-- Explicit three-term unfolding of `PaperLib.HyperbolicTrace.planarSecondOrderOp`. -/
theorem planarSecondOrderOp_def {𝕜 : Type*} [RCLike 𝕜] (b : Fin 3 → 𝕜)
    (u : ℝ × ℝ → 𝕜) (p : ℝ × ℝ) :
    planarSecondOrderOp b u p =
      b 0 * partialFst (partialFst u) p +
        b 1 * partialFst (partialSnd u) p +
        b 2 * partialSnd (partialSnd u) p := by
  change (∑ j : Fin 3, b j * partialFst^[2 - j.1] (partialSnd^[j.1] u) p) = _
  rw [Fin.sum_univ_three]
  rfl

/-- Constant maps are annihilated by `PaperLib.HyperbolicTrace.planarSecondOrderOp`. -/
@[simp]
theorem planarSecondOrderOp_const {𝕜 : Type*} [RCLike 𝕜] (b : Fin 3 → 𝕜)
    (c : 𝕜) (p : ℝ × ℝ) :
    planarSecondOrderOp b (fun _ ↦ c) p = 0 :=
  planarHomogOp_const (by decide) b c p

/-! ### 3. First-Order Planar Transport and Directional Derivatives -/

section FirstOrderPlanar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order planar transport derivative $(\partial_2 - \mu \partial_1) u$ along speed `μ`. -/
@[expose] def transportDeriv (μ : ℝ) (u : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  partialSnd u p - μ • partialFst u p

/-- Definitional unfolding of `PaperLib.HyperbolicTrace.transportDeriv`. -/
theorem transportDeriv_def (μ : ℝ) (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    transportDeriv μ u p = partialSnd u p - μ • partialFst u p :=
  rfl

/-- Constant maps are annihilated by `PaperLib.HyperbolicTrace.transportDeriv`. -/
@[simp]
theorem transportDeriv_const (μ : ℝ) (c : E) (p : ℝ × ℝ) :
    transportDeriv μ (fun _ ↦ c) p = 0 := by
  simp [transportDeriv_def]

/-- Zero-speed `PaperLib.HyperbolicTrace.transportDeriv` reduces to `partialSnd`. -/
@[simp]
theorem transportDeriv_zero_speed (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    transportDeriv 0 u p = partialSnd u p := by
  simp [transportDeriv_def]

/-- Negation commutes with `PaperLib.HyperbolicTrace.transportDeriv`. -/
@[simp]
theorem transportDeriv_neg (μ : ℝ) (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    transportDeriv μ (fun q ↦ -u q) p = -transportDeriv μ u p := by
  simp [transportDeriv_def, sub_eq_add_neg, add_comm]

/-- Constant scalar multiples commute with `PaperLib.HyperbolicTrace.transportDeriv`. -/
@[simp]
theorem transportDeriv_const_smul (μ c : ℝ) (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    transportDeriv μ (fun q ↦ c • u q) p = c • transportDeriv μ u p := by
  simp [transportDeriv_def, smul_sub, smul_comm c μ]

/-- Additivity of `PaperLib.HyperbolicTrace.transportDeriv` for `C¹` planar maps on an open
set. -/
theorem transportDeriv_add {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u v : ℝ × ℝ → E}
    (hu : ContDiffOn ℝ 1 u Ω) (hv : ContDiffOn ℝ 1 v Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) (μ : ℝ) :
    transportDeriv μ (fun q ↦ u q + v q) p = transportDeriv μ u p + transportDeriv μ v p := by
  simp only [transportDeriv_def, hu.partialSnd_add hv hΩ hp, hu.partialFst_add hv hΩ hp, smul_add]
  abel

/-- Subtraction rule for `PaperLib.HyperbolicTrace.transportDeriv` for `C¹` planar maps on an open
set. -/
theorem transportDeriv_sub {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u v : ℝ × ℝ → E}
    (hu : ContDiffOn ℝ 1 u Ω) (hv : ContDiffOn ℝ 1 v Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) (μ : ℝ) :
    transportDeriv μ (fun q ↦ u q - v q) p = transportDeriv μ u p - transportDeriv μ v p := by
  simp only [transportDeriv_def, hu.partialSnd_sub hv hΩ hp, hu.partialFst_sub hv hΩ hp, smul_sub]
  abel

/-- Local congruence of `PaperLib.HyperbolicTrace.transportDeriv` on an open set. -/
theorem transportDeriv_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u v : ℝ × ℝ → E}
    {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn u v Ω) (μ : ℝ) :
    transportDeriv μ u p = transportDeriv μ v p := by
  rw [transportDeriv_def, transportDeriv_def, partialSnd_congrOn hΩ hp h,
    partialFst_congrOn hΩ hp h]

/-- Regularity preservation: `PaperLib.HyperbolicTrace.transportDeriv` maps `C^(n + 1)` maps to
`C^n` maps on an open planar domain. -/
theorem ContDiffOn.transportDeriv {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → E} (hu : ContDiffOn ℝ (n + 1) u Ω) (hΩ : IsOpen Ω) (μ : ℝ) :
    ContDiffOn ℝ n (transportDeriv μ u) Ω :=
  (hu.partialSnd hΩ).sub (contDiffOn_const.smul (hu.partialFst hΩ))

/-- Planar directional derivative $v_1 \partial_1 u + v_2 \partial_2 u$ along `v : ℝ × ℝ`. -/
@[expose] def dirDeriv (v : ℝ × ℝ) (u : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  v.1 • partialFst u p + v.2 • partialSnd u p

/-- Definitional unfolding of `PaperLib.HyperbolicTrace.dirDeriv`. -/
theorem dirDeriv_def (v : ℝ × ℝ) (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    dirDeriv v u p = v.1 • partialFst u p + v.2 • partialSnd u p :=
  rfl

/-- Constant maps are annihilated by `PaperLib.HyperbolicTrace.dirDeriv`. -/
@[simp]
theorem dirDeriv_const (v : ℝ × ℝ) (c : E) (p : ℝ × ℝ) :
    dirDeriv v (fun _ ↦ c) p = 0 := by
  simp [dirDeriv_def]

/-- Directional derivative along `(0, 0)` vanishes identically. -/
@[simp]
theorem dirDeriv_zero (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    dirDeriv (0, 0) u p = 0 := by
  simp [dirDeriv_def]

/-- Directional derivative along `(1, 0)` is `partialFst`. -/
@[simp]
theorem dirDeriv_fst_unit (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    dirDeriv (1, 0) u p = partialFst u p := by
  simp [dirDeriv_def]

/-- Directional derivative along `(0, 1)` is `partialSnd`. -/
@[simp]
theorem dirDeriv_snd_unit (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    dirDeriv (0, 1) u p = partialSnd u p := by
  simp [dirDeriv_def]

/-- `PaperLib.HyperbolicTrace.transportDeriv μ` is `PaperLib.HyperbolicTrace.dirDeriv (-μ, 1)`. -/
theorem transportDeriv_eq_dirDeriv (μ : ℝ) (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    transportDeriv μ u p = dirDeriv (-μ, 1) u p := by
  simp [transportDeriv_def, dirDeriv_def, sub_eq_add_neg, add_comm]

/-- Regularity preservation for `PaperLib.HyperbolicTrace.dirDeriv` on an open planar domain. -/
theorem ContDiffOn.dirDeriv {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → E} (hu : ContDiffOn ℝ (n + 1) u Ω) (hΩ : IsOpen Ω) (v : ℝ × ℝ) :
    ContDiffOn ℝ n (dirDeriv v u) Ω :=
  (contDiffOn_const.smul (hu.partialFst hΩ)).add (contDiffOn_const.smul (hu.partialSnd hΩ))

/-- Iterated composition of `PaperLib.HyperbolicTrace.transportDeriv` along a list of characteristic
speeds `c = [μ₀, ..., μₙ₋₁]`, applying `transportDeriv μₙ₋₁` first and `transportDeriv μ₀`
last. -/
@[expose] def iteratedTransportDeriv (c : List ℝ) (u : ℝ × ℝ → E) : ℝ × ℝ → E :=
  c.foldr transportDeriv u

/-- Definitional unfolding of `PaperLib.HyperbolicTrace.iteratedTransportDeriv`. -/
theorem iteratedTransportDeriv_def (c : List ℝ) (u : ℝ × ℝ → E) :
    iteratedTransportDeriv c u = c.foldr transportDeriv u :=
  rfl

/-- Empty-list `PaperLib.HyperbolicTrace.iteratedTransportDeriv` is the identity on maps. -/
@[simp]
theorem iteratedTransportDeriv_nil (u : ℝ × ℝ → E) :
    iteratedTransportDeriv [] u = u :=
  rfl

/-- Cons step for `PaperLib.HyperbolicTrace.iteratedTransportDeriv`. -/
@[simp]
theorem iteratedTransportDeriv_cons (μ : ℝ) (c : List ℝ) (u : ℝ × ℝ → E) :
    iteratedTransportDeriv (μ :: c) u = transportDeriv μ (iteratedTransportDeriv c u) :=
  rfl

/-- Local congruence of `PaperLib.HyperbolicTrace.iteratedTransportDeriv` on an open set. -/
theorem iteratedTransportDeriv_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u v : ℝ × ℝ → E}
    (c : List ℝ) {p : ℝ × ℝ} (hp : p ∈ Ω) (h : EqOn u v Ω) :
    iteratedTransportDeriv c u p = iteratedTransportDeriv c v p := by
  induction c generalizing p with
  | nil => exact h hp
  | cons μ c ih =>
    rw [iteratedTransportDeriv_cons, iteratedTransportDeriv_cons]
    exact transportDeriv_congrOn hΩ hp (fun q hq ↦ ih hq) μ

/-- Regularity order reduction for `PaperLib.HyperbolicTrace.iteratedTransportDeriv`. -/
theorem ContDiffOn.iteratedTransportDeriv {m : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → E} (c : List ℝ) (hu : ContDiffOn ℝ (m + c.length) u Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ m (iteratedTransportDeriv c u) Ω := by
  induction c generalizing m with
  | nil => simpa using hu
  | cons μ c ih =>
    rw [iteratedTransportDeriv_cons]
    have hcast : m + ((μ :: c).length : ℕ) = (m + 1) + (c.length : ℕ) := by
      simp [List.length_cons, Nat.cast_add, add_comm, add_left_comm]
    have hu' : ContDiffOn ℝ ((m + 1) + c.length) u Ω := hcast ▸ hu
    exact ContDiffOn.transportDeriv (ih hu') hΩ μ

end FirstOrderPlanar

/-! ### 4. Characteristic Polynomials, Hyperbolic Symbols, and General Factorization -/

section HyperbolicAndFactorization

/-- Univariate characteristic polynomial $\prod_{\mu \in c} (X - \mu) \in \mathbb{R}[X]$ attached
to a list of inverse slopes `c : List ℝ`. -/
@[expose] def characteristicPoly (c : List ℝ) : Polynomial ℝ :=
  (c.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod

/-- Characteristic polynomial of the empty speed list is `1`. -/
@[simp]
theorem characteristicPoly_nil : characteristicPoly [] = 1 :=
  rfl

/-- Multiplicative cons rule for `PaperLib.HyperbolicTrace.characteristicPoly`. -/
@[simp]
theorem characteristicPoly_cons (μ : ℝ) (c : List ℝ) :
    characteristicPoly (μ :: c) = (Polynomial.X - Polynomial.C μ) * characteristicPoly c :=
  rfl

/-- Permutation invariance of `PaperLib.HyperbolicTrace.characteristicPoly`. -/
theorem characteristicPoly_perm {c₁ c₂ : List ℝ} (h : c₁.Perm c₂) :
    characteristicPoly c₁ = characteristicPoly c₂ :=
  (h.map _).prod_eq

/-- Evaluation of `PaperLib.HyperbolicTrace.characteristicPoly`. -/
theorem eval_characteristicPoly (c : List ℝ) (t : ℝ) :
    (characteristicPoly c).eval t = (c.map fun μ ↦ t - μ).prod := by
  induction c with
  | nil => simp
  | cons μ c ih => simp [ih]

/-- Monicity of `PaperLib.HyperbolicTrace.characteristicPoly`. -/
theorem monic_characteristicPoly (c : List ℝ) : (characteristicPoly c).Monic := by
  induction c with
  | nil => exact Polynomial.monic_one
  | cons μ c ih => exact (Polynomial.monic_X_sub_C μ).mul ih

/-- Degree of `PaperLib.HyperbolicTrace.characteristicPoly` equals `c.length`. -/
theorem natDegree_characteristicPoly (c : List ℝ) :
    (characteristicPoly c).natDegree = c.length := by
  induction c with
  | nil => simp
  | cons μ c ih =>
    rw [characteristicPoly_cons,
      (Polynomial.monic_X_sub_C μ).natDegree_mul (monic_characteristicPoly c),
      Polynomial.natDegree_X_sub_C, ih, List.length_cons, add_comm]

/-- Non-degenerate strict hyperbolicity of an order-`n` homogeneous symbol `a : Fin (n + 1) → ℝ`
with strictly increasing real characteristic inverse slopes `μ 0 < ⋯ < μ (n - 1)`, requiring
$a_n \neq 0$ and $P(\xi) = a_n \prod_{m=0}^{n-1} (\xi_2 - \mu_m \xi_1)$. -/
@[expose] def IsHyperbolicSymbol {n : ℕ} (a : Fin (n + 1) → ℝ) (μ : Fin n → ℝ) : Prop :=
  a (Fin.last n) ≠ 0 ∧ StrictMono μ ∧
    ∀ ξ : ℝ × ℝ, planarHomogSymbol n a ξ = a (Fin.last n) * ∏ m : Fin n, (ξ.2 - μ m * ξ.1)

/-- Characterization of `PaperLib.HyperbolicTrace.IsHyperbolicSymbol`. -/
theorem isHyperbolicSymbol_iff {n : ℕ} (a : Fin (n + 1) → ℝ) (μ : Fin n → ℝ) :
    IsHyperbolicSymbol a μ ↔
      a (Fin.last n) ≠ 0 ∧ StrictMono μ ∧
        ∀ ξ : ℝ × ℝ, planarHomogSymbol n a ξ = a (Fin.last n) * ∏ m : Fin n, (ξ.2 - μ m * ξ.1) :=
  Iff.rfl

/-- Vieta coefficient formula expressing every coefficient `a j` in terms of `a (Fin.last n)` and
`characteristicPoly (List.ofFn μ)` whenever the symbol factors as
$a_n \prod_{m=0}^{n-1} (\xi_2 - \mu_m \xi_1)$. -/
theorem isHyperbolicSymbol_coeff_eq_characteristicPoly {n : ℕ} {a : Fin (n + 1) → ℝ}
    {μ : Fin n → ℝ}
    (hsymb : ∀ ξ : ℝ × ℝ,
      planarHomogSymbol n a ξ = a (Fin.last n) * ∏ m : Fin n, (ξ.2 - μ m * ξ.1))
    (j : Fin (n + 1)) :
    a j = a (Fin.last n) * (characteristicPoly (List.ofFn μ)).coeff j.1 := by
  let P : Polynomial ℝ := ∑ i : Fin (n + 1), Polynomial.C (a i) * Polynomial.X ^ i.1
  let Q : Polynomial ℝ := Polynomial.C (a (Fin.last n)) * characteristicPoly (List.ofFn μ)
  have hPQ : P = Q := by
    apply Polynomial.funext
    intro t
    have hP_eval : P.eval t = planarHomogSymbol n a (1, t) := by
      change (Polynomial.evalRingHom t) P = planarHomogSymbol n a (1, t)
      simp [P, map_sum, planarHomogSymbol_real_apply]
    have hQ_eval : Q.eval t = a (Fin.last n) * ∏ m : Fin n, (t - μ m * 1) := by
      simp [Q, eval_characteristicPoly, List.map_ofFn, List.prod_ofFn]
    rw [hP_eval, hQ_eval]
    exact hsymb (1, t)
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff j.1) hPQ
  have hP_coeff : P.coeff j.1 = a j := by
    change (Polynomial.lcoeff ℝ j.1) P = a j
    simp only [P, map_sum]
    dsimp [Polynomial.lcoeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
      rw [ite_eq_right]
      intro h
      exact absurd h hne
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  have hQ_coeff : Q.coeff j.1 = a (Fin.last n) * (characteristicPoly (List.ofFn μ)).coeff j.1 :=
    Polynomial.coeff_C_mul _
  exact hP_coeff.symm.trans (hcoeff.trans hQ_coeff)

private lemma coeff_X_sub_C_mul_zero (μ : ℝ) (p : Polynomial ℝ) :
    ((Polynomial.X - Polynomial.C μ) * p).coeff 0 = -μ * p.coeff 0 := by
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
    zero_sub, neg_mul]

private lemma coeff_X_sub_C_mul_succ (μ : ℝ) (p : Polynomial ℝ) (n : ℕ) :
    ((Polynomial.X - Polynomial.C μ) * p).coeff (n + 1) = p.coeff n - μ * p.coeff (n + 1) := by
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]

private lemma list_ofFn_four (μ : Fin 4 → ℝ) :
    List.ofFn μ = [μ 0, μ 1, μ 2, μ 3] := by
  simp only [List.ofFn_succ, List.ofFn_zero]
  rfl

private lemma coeff_characteristicPoly_four (c₀ c₁ c₂ c₃ : ℝ) :
    (characteristicPoly [c₀, c₁, c₂, c₃]).coeff 0 = c₀ * c₁ * c₂ * c₃ ∧
      (characteristicPoly [c₀, c₁, c₂, c₃]).coeff 1 =
        -(c₀ * c₁ * c₂ + c₀ * c₁ * c₃ + c₀ * c₂ * c₃ + c₁ * c₂ * c₃) ∧
      (characteristicPoly [c₀, c₁, c₂, c₃]).coeff 2 =
        c₀ * c₁ + c₀ * c₂ + c₀ * c₃ + c₁ * c₂ + c₁ * c₃ + c₂ * c₃ ∧
      (characteristicPoly [c₀, c₁, c₂, c₃]).coeff 3 = -(c₀ + c₁ + c₂ + c₃) ∧
      (characteristicPoly [c₀, c₁, c₂, c₃]).coeff 4 = 1 := by
  have hdeg3_2 : (Polynomial.X - Polynomial.C c₃).coeff 2 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by simp)
  have hdeg23_3 : ((Polynomial.X - Polynomial.C c₂) * (Polynomial.X - Polynomial.C c₃)).coeff 3 =
      0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by
      rw [(Polynomial.monic_X_sub_C _).natDegree_mul (Polynomial.monic_X_sub_C _),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
      omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [characteristicPoly_cons, characteristicPoly_nil, mul_one,
      coeff_X_sub_C_mul_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, zero_sub]
    ring
  · simp only [characteristicPoly_cons, characteristicPoly_nil, mul_one,
      coeff_X_sub_C_mul_succ, coeff_X_sub_C_mul_zero, Polynomial.coeff_sub,
      Polynomial.coeff_X, Polynomial.coeff_C_succ,
      Polynomial.coeff_C_zero, sub_zero]
    norm_num
    ring
  · simp only [characteristicPoly_cons, characteristicPoly_nil, mul_one,
      coeff_X_sub_C_mul_succ, coeff_X_sub_C_mul_zero, Polynomial.coeff_sub,
      Polynomial.coeff_X, Polynomial.coeff_C_succ,
      Polynomial.coeff_C_zero, sub_zero, hdeg3_2]
    norm_num
    ring
  · simp only [characteristicPoly_cons, characteristicPoly_nil, mul_one,
      coeff_X_sub_C_mul_succ, Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_C_succ, sub_zero, hdeg3_2, hdeg23_3]
    norm_num
    ring
  · have hm := monic_characteristicPoly [c₀, c₁, c₂, c₃]
    have hd : (characteristicPoly [c₀, c₁, c₂, c₃]).natDegree = 4 :=
      natDegree_characteristicPoly [c₀, c₁, c₂, c₃]
    rw [← hd]
    exact hm.leadingCoeff

/-- Explicit fourth-order Vieta formulas expressing `a 0`, `a 1`, `a 2`, `a 3` in terms of `a 4`
and the characteristic speeds `μ` when `PaperLib.HyperbolicTrace.IsHyperbolicSymbol a μ`
holds. -/
theorem isHyperbolicSymbol_coeff_eq {a : Fin 5 → ℝ} {μ : Fin 4 → ℝ}
    (h : IsHyperbolicSymbol a μ) :
    a 0 = a 4 * (μ 0 * μ 1 * μ 2 * μ 3) ∧
      a 1 = -a 4 * (μ 0 * μ 1 * μ 2 + μ 0 * μ 1 * μ 3 + μ 0 * μ 2 * μ 3 + μ 1 * μ 2 * μ 3) ∧
      a 2 = a 4 * (μ 0 * μ 1 + μ 0 * μ 2 + μ 0 * μ 3 + μ 1 * μ 2 + μ 1 * μ 3 + μ 2 * μ 3) ∧
      a 3 = -a 4 * (μ 0 + μ 1 + μ 2 + μ 3) := by
  have hc := fun j ↦ isHyperbolicSymbol_coeff_eq_characteristicPoly h.2.2 j
  have h4 : Fin.last 4 = (4 : Fin 5) := rfl
  obtain ⟨hc0, hc1, hc2, hc3, -⟩ := coeff_characteristicPoly_four (μ 0) (μ 1) (μ 2) (μ 3)
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  rw [list_ofFn_four, h4] at h0 h1 h2 h3
  change a 0 = a 4 * (characteristicPoly [μ 0, μ 1, μ 2, μ 3]).coeff 0 at h0
  change a 1 = a 4 * (characteristicPoly [μ 0, μ 1, μ 2, μ 3]).coeff 1 at h1
  change a 2 = a 4 * (characteristicPoly [μ 0, μ 1, μ 2, μ 3]).coeff 2 at h2
  change a 3 = a 4 * (characteristicPoly [μ 0, μ 1, μ 2, μ 3]).coeff 3 at h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, hc0]
  · rw [h1, hc1]; ring
  · rw [h2, hc2]
  · rw [h3, hc3]; ring

/-- Nonvanishing of a strictly hyperbolic homogeneous symbol away from the characteristic
hyperplanes $\xi_2 = \mu_m \xi_1$. -/
theorem planarHomogSymbol_ne_zero_of_isHyperbolicSymbol {n : ℕ}
    {a : Fin (n + 1) → ℝ} {μ : Fin n → ℝ} (h : IsHyperbolicSymbol a μ)
    {ξ : ℝ × ℝ} (hξ : ∀ m : Fin n, ξ.2 ≠ μ m * ξ.1) :
    planarHomogSymbol n a ξ ≠ 0 := by
  rw [h.2.2 ξ]
  exact mul_ne_zero h.1 (Finset.prod_ne_zero_iff.mpr fun m _ ↦ sub_ne_zero.mpr (hξ m))

/-- Nonvanishing of a strictly hyperbolic fourth-order symbol away from the four characteristic
hyperplanes $\xi_2 = \mu_m \xi_1$. -/
theorem planarFourthOrderSymbol_ne_zero_of_isHyperbolicSymbol
    {a : Fin 5 → ℝ} {μ : Fin 4 → ℝ} (h : IsHyperbolicSymbol a μ)
    {ξ : ℝ × ℝ} (hξ : ∀ m : Fin 4, ξ.2 ≠ μ m * ξ.1) :
    planarFourthOrderSymbol a ξ ≠ 0 :=
  planarHomogSymbol_ne_zero_of_isHyperbolicSymbol h hξ

section MixedTransportFactorization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma partialFst_transportDeriv {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {u : ℝ × ℝ → E} (hu : ContDiffOn ℝ 2 u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) (μ : ℝ) :
    partialFst (transportDeriv μ u) p =
      partialFst (partialSnd u) p - μ • partialFst (partialFst u) p := by
  have hEq : EqOn (transportDeriv μ u) (fun q ↦ partialSnd u q - μ • partialFst u q) Ω :=
    fun _ _ ↦ rfl
  have hF : ContDiffOn ℝ 1 (partialFst u) Ω :=
    (hu : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) u Ω).partialFst hΩ
  have hS : ContDiffOn ℝ 1 (partialSnd u) Ω :=
    (hu : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) u Ω).partialSnd hΩ
  rw [partialFst_congrOn hΩ hp hEq, hS.partialFst_sub (hF.const_smul μ) hΩ hp,
    partialFst_const_smul]

private lemma partialSnd_transportDeriv {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {u : ℝ × ℝ → E} (hu : ContDiffOn ℝ 2 u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) (μ : ℝ) :
    partialSnd (transportDeriv μ u) p =
      partialSnd (partialSnd u) p - μ • partialSnd (partialFst u) p := by
  have hEq : EqOn (transportDeriv μ u) (fun q ↦ partialSnd u q - μ • partialFst u q) Ω :=
    fun _ _ ↦ rfl
  have hF : ContDiffOn ℝ 1 (partialFst u) Ω :=
    (hu : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) u Ω).partialFst hΩ
  have hS : ContDiffOn ℝ 1 (partialSnd u) Ω :=
    (hu : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) u Ω).partialSnd hΩ
  rw [partialSnd_congrOn hΩ hp hEq, hS.partialSnd_sub (hF.const_smul μ) hΩ hp,
    partialSnd_const_smul]

/-- Commutativity of two `PaperLib.HyperbolicTrace.transportDeriv` operators on `C²` maps over an
open set. -/
theorem transportDeriv_comm {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u : ℝ × ℝ → E}
    (hu : ContDiffOn ℝ 2 u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) (μ₁ μ₂ : ℝ) :
    transportDeriv μ₁ (transportDeriv μ₂ u) p =
      transportDeriv μ₂ (transportDeriv μ₁ u) p := by
  rw [transportDeriv_def, partialSnd_transportDeriv hΩ hu hp μ₂,
    partialFst_transportDeriv hΩ hu hp μ₂,
    transportDeriv_def, partialSnd_transportDeriv hΩ hu hp μ₁,
    partialFst_transportDeriv hΩ hu hp μ₁,
    partialSnd_partialFst_eq hΩ hu hp]
  module

/-- Expansion of a two-fold `PaperLib.HyperbolicTrace.transportDeriv` composition on `C²` maps over
an open set into second-order coordinate partial derivatives. -/
theorem transportDeriv_two_eq {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u : ℝ × ℝ → E}
    (hu : ContDiffOn ℝ 2 u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) (c₀ c₁ : ℝ) :
    transportDeriv c₀ (transportDeriv c₁ u) p =
      (c₀ * c₁) • partialFst (partialFst u) p -
        (c₀ + c₁) • partialFst (partialSnd u) p +
        partialSnd (partialSnd u) p := by
  rw [transportDeriv_def, partialSnd_transportDeriv hΩ hu hp c₁,
    partialFst_transportDeriv hΩ hu hp c₁,
    partialSnd_partialFst_eq hΩ hu hp]
  module

/-- General expansion of `PaperLib.HyperbolicTrace.iteratedTransportDeriv c u p` on `C^(c.length)`
maps over an open set in terms of the coefficients of
`PaperLib.HyperbolicTrace.characteristicPoly c` and iterated coordinate partial derivatives. -/
theorem iteratedTransportDeriv_eq_sum {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u : ℝ × ℝ → E}
    (c : List ℝ) (hu : ContDiffOn ℝ c.length u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    iteratedTransportDeriv c u p =
      ∑ j ∈ Finset.range (c.length + 1),
        (characteristicPoly c).coeff j • partialFst^[c.length - j] (partialSnd^[j] u) p := by
  induction c generalizing p with
  | nil => simp
  | cons μ c ih =>
    set k := c.length
    have hu_k : ContDiffOn ℝ k u Ω := hu.of_le (by exact_mod_cast Nat.le_succ k)
    let T : ℕ → ℝ × ℝ → E := fun j q ↦
      (characteristicPoly c).coeff j • partialFst^[k - j] (partialSnd^[j] u) q
    have hT_cd : ∀ j ∈ Finset.range (k + 1), ContDiffOn ℝ 1 (T j) Ω := by
      intro j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hreg : ((1 + (k - j : ℕ) : WithTop ℕ∞) + (j : ℕ)) ≤ (k + 1 : ℕ) := by
        norm_cast
        omega
      have hu_j : ContDiffOn ℝ ((1 + (k - j : ℕ) : WithTop ℕ∞) + (j : ℕ)) u Ω :=
        hu.of_le hreg
      exact (ContDiffOn.iterate_partialFst
        (ContDiffOn.iterate_partialSnd hu_j hΩ) hΩ).const_smul _
    have hEq_w :
        EqOn (iteratedTransportDeriv c u) (fun q ↦ ∑ j ∈ Finset.range (k + 1), T j q) Ω :=
      fun q hq ↦ ih hu_k hq
    rw [iteratedTransportDeriv_cons, transportDeriv_congrOn hΩ hp hEq_w μ, transportDeriv_def,
      partialSnd_finset_sum (Finset.range (k + 1)) hΩ hT_cd hp,
      partialFst_finset_sum (Finset.range (k + 1)) hΩ hT_cd hp,
      Finset.smul_sum, List.length_cons]
    have hS_term : ∀ j ∈ Finset.range (k + 1),
        partialSnd (T j) p =
          (characteristicPoly c).coeff j •
            partialFst^[k + 1 - (j + 1)] (partialSnd^[j + 1] u) p := by
      intro j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hreg : (((k - j + 1 : ℕ) : WithTop ℕ∞) + (j : ℕ)) ≤ ((μ :: c).length : ℕ) := by
        norm_cast
        simp [k]
        omega
      have hu_j : ContDiffOn ℝ (((k - j + 1 : ℕ) : WithTop ℕ∞) + (j : ℕ)) u Ω :=
        hu.of_le hreg
      have huS_j : ContDiffOn ℝ (k - j + 1 : ℕ) (partialSnd^[j] u) Ω :=
        ContDiffOn.iterate_partialSnd hu_j hΩ
      dsimp only [T]
      rw [partialSnd_const_smul, partialSnd_iterate_partialFst hΩ huS_j hp,
        ← Function.iterate_succ_apply' partialSnd j u, Nat.succ_sub_succ]
    have hF_term : ∀ j ∈ Finset.range (k + 1),
        μ • partialFst (T j) p =
          (μ * (characteristicPoly c).coeff j) •
            partialFst^[k + 1 - j] (partialSnd^[j] u) p := by
      intro j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [T]
      rw [partialFst_const_smul, smul_smul,
        ← Function.iterate_succ_apply' partialFst (k - j) (partialSnd^[j] u),
        Nat.sub_add_comm hj_le]
    rw [Finset.sum_congr rfl hS_term, Finset.sum_congr rfl hF_term]
    let V : ℕ → E := fun j ↦ partialFst^[k + 1 - j] (partialSnd^[j] u) p
    have hS_shift :
        (∑ j ∈ Finset.range (k + 1), (characteristicPoly c).coeff j • V (j + 1)) =
          ∑ j ∈ Finset.range (k + 2),
            (if j = 0 then 0 else (characteristicPoly c).coeff (j - 1)) • V j := by
      rw [Finset.sum_range_succ'
        (fun j ↦ (if j = 0 then 0 else (characteristicPoly c).coeff (j - 1)) • V j) (k + 1)]
      simp
    have hk_coeff : (characteristicPoly c).coeff (k + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [natDegree_characteristicPoly]; exact Nat.lt_succ_self k)
    have hF_ext :
        (∑ j ∈ Finset.range (k + 1), (μ * (characteristicPoly c).coeff j) • V j) =
          ∑ j ∈ Finset.range (k + 2), (μ * (characteristicPoly c).coeff j) • V j := by
      symm
      rw [Finset.sum_range_succ, hk_coeff, mul_zero, zero_smul, add_zero]
    rw [hS_shift, hF_ext, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_smul]
    congr 1
    cases j with
    | zero =>
      rw [characteristicPoly_cons, coeff_X_sub_C_mul_zero]
      simp
    | succ j =>
      rw [characteristicPoly_cons, coeff_X_sub_C_mul_succ]
      simp

/-- Permutation invariance of `PaperLib.HyperbolicTrace.iteratedTransportDeriv` for arbitrary
permuted speed lists `c₁.Perm c₂`. -/
theorem iteratedTransportDeriv_perm {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u : ℝ × ℝ → E}
    {c₁ c₂ : List ℝ} (hperm : c₁.Perm c₂) (hu : ContDiffOn ℝ c₁.length u Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    iteratedTransportDeriv c₁ u p = iteratedTransportDeriv c₂ u p := by
  have hu₂ : ContDiffOn ℝ c₂.length u Ω := hperm.length_eq ▸ hu
  rw [iteratedTransportDeriv_eq_sum hΩ c₁ hu hp, iteratedTransportDeriv_eq_sum hΩ c₂ hu₂ hp,
    hperm.length_eq, characteristicPoly_perm hperm]

/-- Permutation invariance of `PaperLib.HyperbolicTrace.iteratedTransportDeriv` along `List.ofFn μ`
under any permutation `σ : Equiv.Perm (Fin n)`. -/
theorem iteratedTransportDeriv_ofFn_perm {n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {u : ℝ × ℝ → E} (hu : ContDiffOn ℝ n u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω)
    (μ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    iteratedTransportDeriv (List.ofFn (μ ∘ σ)) u p =
      iteratedTransportDeriv (List.ofFn μ) u p := by
  have hperm : (List.ofFn (μ ∘ σ)).Perm (List.ofFn μ) := by
    rw [List.perm_iff_count]
    intro x
    classical
    simp only [List.count_ofFn]
    exact Finset.card_equiv σ fun i ↦ by simp
  exact iteratedTransportDeriv_perm hΩ hperm (by simpa using hu) hp

/-- General iterated-transport factorization of `PaperLib.HyperbolicTrace.planarHomogOp` under
polynomial factorization of its symbol. -/
theorem planarHomogOp_eq_iteratedTransportDeriv_of_symbol {n : ℕ}
    {a : Fin (n + 1) → ℝ} {μ : Fin n → ℝ}
    (hsymb : ∀ ξ : ℝ × ℝ,
      planarHomogSymbol n a ξ = a (Fin.last n) * ∏ m : Fin n, (ξ.2 - μ m * ξ.1))
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ n u Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    planarHomogOp n a u p = a (Fin.last n) * iteratedTransportDeriv (List.ofFn μ) u p := by
  have hu' : ContDiffOn ℝ (List.ofFn μ).length u Ω := by simpa using hu
  have hsum :
      (∑ j : Fin (n + 1), a j * partialFst^[n - j.1] (partialSnd^[j.1] u) p) =
        ∑ j : Fin (n + 1),
          (a (Fin.last n) * (characteristicPoly (List.ofFn μ)).coeff j.1) *
            partialFst^[n - j.1] (partialSnd^[j.1] u) p :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [isHyperbolicSymbol_coeff_eq_characteristicPoly hsymb j]
  rw [planarHomogOp_def, hsum,
    Fin.sum_univ_eq_sum_range (fun j ↦
      (a (Fin.last n) * (characteristicPoly (List.ofFn μ)).coeff j) *
        partialFst^[n - j] (partialSnd^[j] u) p) (n + 1),
    iteratedTransportDeriv_eq_sum hΩ (List.ofFn μ) hu' hp,
    List.length_ofFn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_eq_mul, mul_assoc]

/-- Characteristic factorization of `PaperLib.HyperbolicTrace.planarHomogOp` into `n` iterated
`PaperLib.HyperbolicTrace.transportDeriv` operators when
`PaperLib.HyperbolicTrace.IsHyperbolicSymbol a μ` holds. -/
theorem planarHomogOp_eq_iteratedTransportDeriv {n : ℕ}
    {a : Fin (n + 1) → ℝ} {μ : Fin n → ℝ} (h : IsHyperbolicSymbol a μ)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ n u Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    planarHomogOp n a u p = a (Fin.last n) * iteratedTransportDeriv (List.ofFn μ) u p :=
  planarHomogOp_eq_iteratedTransportDeriv_of_symbol h.2.2 hΩ hu hp

/-- Expansion of a four-fold `PaperLib.HyperbolicTrace.transportDeriv` composition on `C⁴` maps over
an open set into fourth-order coordinate partial derivatives. -/
theorem transportDeriv_four_eq {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u : ℝ × ℝ → E}
    (hu : ContDiffOn ℝ 4 u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) (c₀ c₁ c₂ c₃ : ℝ) :
    transportDeriv c₀ (transportDeriv c₁ (transportDeriv c₂ (transportDeriv c₃ u))) p =
      (c₀ * c₁ * c₂ * c₃) • partialFst (partialFst (partialFst (partialFst u))) p -
        (c₀ * c₁ * c₂ + c₀ * c₁ * c₃ + c₀ * c₂ * c₃ + c₁ * c₂ * c₃) •
          partialFst (partialFst (partialFst (partialSnd u))) p +
        (c₀ * c₁ + c₀ * c₂ + c₀ * c₃ + c₁ * c₂ + c₁ * c₃ + c₂ * c₃) •
          partialFst (partialFst (partialSnd (partialSnd u))) p -
        (c₀ + c₁ + c₂ + c₃) •
          partialFst (partialSnd (partialSnd (partialSnd u))) p +
        partialSnd (partialSnd (partialSnd (partialSnd u))) p := by
  have hexp := iteratedTransportDeriv_eq_sum hΩ [c₀, c₁, c₂, c₃] (by simpa using hu) hp
  change transportDeriv c₀ (transportDeriv c₁ (transportDeriv c₂ (transportDeriv c₃ u))) p =
    ∑ j ∈ Finset.range 5,
      (characteristicPoly [c₀, c₁, c₂, c₃]).coeff j •
        partialFst^[4 - j] (partialSnd^[j] u) p at hexp
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := coeff_characteristicPoly_four c₀ c₁ c₂ c₃
  rw [hexp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1, hc2, hc3, hc4]
  simp only [Nat.reduceSub, Function.iterate_succ_apply', Function.iterate_zero_apply]
  module

/-- Characteristic factorization of `PaperLib.HyperbolicTrace.planarFourthOrderOp` into four
iterated `PaperLib.HyperbolicTrace.transportDeriv` operators when
`PaperLib.HyperbolicTrace.IsHyperbolicSymbol a μ` holds. -/
theorem planarFourthOrderOp_eq_iterated_transport
    {a : Fin 5 → ℝ} {μ : Fin 4 → ℝ} (h : IsHyperbolicSymbol a μ)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 4 u Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    planarFourthOrderOp a u p =
      a 4 * transportDeriv (μ 0)
        (transportDeriv (μ 1) (transportDeriv (μ 2) (transportDeriv (μ 3) u))) p := by
  have h4 : Fin.last 4 = (4 : Fin 5) := rfl
  simpa [planarFourthOrderOp, List.ofFn_succ, List.ofFn_zero, h4] using
    planarHomogOp_eq_iteratedTransportDeriv h hΩ hu hp

/-- Permutation invariance of the four-fold `PaperLib.HyperbolicTrace.transportDeriv` operator under
any permutation `σ : Equiv.Perm (Fin 4)`. -/
theorem transportDeriv_four_perm {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u : ℝ × ℝ → E}
    (hu : ContDiffOn ℝ 4 u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω)
    (μ : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    transportDeriv (μ (σ 0))
        (transportDeriv (μ (σ 1)) (transportDeriv (μ (σ 2)) (transportDeriv (μ (σ 3)) u))) p =
      transportDeriv (μ 0)
        (transportDeriv (μ 1) (transportDeriv (μ 2) (transportDeriv (μ 3) u))) p := by
  simpa [List.ofFn_succ, List.ofFn_zero] using
    iteratedTransportDeriv_ofFn_perm hΩ hu hp μ σ

/-- Characteristic factorization of `PaperLib.HyperbolicTrace.planarSecondOrderOp` into two
`PaperLib.HyperbolicTrace.transportDeriv` operators on `C²` functions over an open set. -/
theorem planarSecondOrderOp_eq_iterated_transport
    {b : Fin 3 → ℝ} {ν₀ ν₁ : ℝ}
    (hsymb : ∀ ξ : ℝ × ℝ,
      b 0 * ξ.1 ^ 2 + b 1 * ξ.1 * ξ.2 + b 2 * ξ.2 ^ 2 =
        b 2 * (ξ.2 - ν₀ * ξ.1) * (ξ.2 - ν₁ * ξ.1))
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    planarSecondOrderOp b u p = b 2 * transportDeriv ν₀ (transportDeriv ν₁ u) p := by
  have h2 : Fin.last 2 = (2 : Fin 3) := rfl
  have hsymb' : ∀ ξ : ℝ × ℝ,
      planarHomogSymbol 2 b ξ =
        b (Fin.last 2) * ∏ m : Fin 2, (ξ.2 - ![ν₀, ν₁] m * ξ.1) := by
    intro ξ
    change (∑ j : Fin 3, b j * ξ.1 ^ (2 - j.1) * ξ.2 ^ j.1) =
      b 2 * ∏ m : Fin 2, (ξ.2 - ![ν₀, ν₁] m * ξ.1)
    rw [Fin.sum_univ_three, Fin.prod_univ_two]
    simpa [mul_assoc] using hsymb ξ
  simpa [planarSecondOrderOp, List.ofFn_succ, List.ofFn_zero, h2] using
    planarHomogOp_eq_iteratedTransportDeriv_of_symbol hsymb' hΩ hu hp

end MixedTransportFactorization

end HyperbolicAndFactorization

end PlanarOperators

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

example : IsHyperbolicSymbol (![0, -6, 11, -6, 1] : Fin 5 → ℝ) ![0, 1, 2, 3] := by
  refine ⟨by norm_num, Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num,
    fun ξ ↦ ?_⟩
  change (∑ j : Fin 5, ![0, -6, 11, -6, 1] j * ξ.1 ^ (4 - j.1) * ξ.2 ^ j.1) = _
  rw [Fin.sum_univ_five, Fin.prod_univ_four]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

example : ¬ IsHyperbolicSymbol (0 : Fin 5 → ℝ) ![0, 1, 2, 3] :=
  fun h ↦ h.1 rfl

end PaperLib.HyperbolicTrace
