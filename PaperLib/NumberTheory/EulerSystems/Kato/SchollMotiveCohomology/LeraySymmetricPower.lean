/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Homology.SpectralSequence.ComplexShape
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.SchollKugaProjector

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deligne–Scholl Leray Spectral Sequence Degeneration and Symmetric-Power Isolation

This module formalizes the Leray spectral sequence degeneration and $\mathrm{Sym}^{k-2}$ isolation
for the universal elliptic family $\pi : \mathcal{E} \to Y$ and its $(k - 2)$-fold smooth proper
Kuga–Sato variety $W_{k-2} \to X$ ($k \ge 2$) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Künneth Fiber-Degree Grading $R^q(\pi^m)_* R$ and Binomial Betti Numbers**: decomposes the
   fiber cohomology space `KugaCohomologySpace m R` (reused from `SchollKugaProjector`) into
   homogeneous cohomological degree pieces `fiberDegreeSubmodule m R q` ($0 \le q \le 2m$), proves
   internal direct-sum decomposition, exact Betti dimension $\dim_K R^q(\pi^m)_* K = \binom{2m}{q}$,
   invariance under `SchollKugaGroup m L`, and exact concentration of the Scholl projector
   $\varepsilon_m$ strictly in middle fiber degree $q = m$ ($\varepsilon_m|_{R^q} = 0$ for
   $q \ne m$, $\mathrm{range}(\varepsilon_m|_{R^m}) \simeq \mathrm{Sym}^m H^1(E)$).
2. **Binary Symmetric Power $\mathrm{Sym}^{k-2}(R^2)$ and $\Gamma_1(L)$-Invariant Vanishing**:
   identifies `symmH1Submodule m R` with `MvPolynomial.homogeneousSubmodule (Fin 2) R m`, equips
   it with the canonical left $M_2(R)$-action via adjugate linear substitution (where scalar
   matrices $r I_2$ act by $r^m$ and the star involution acts by $(-1)^j$ on $X_0^{m-j} X_1^j$),
   and proves $H^0(\Gamma_1(L), \mathrm{Sym}^m(K^2)) = 0$ for all $m \ge 1$, $L \ge 1$ in
   characteristic $0$, contrasting sharply with $\dim H^0 = 1$ at weight $k = 2$ ($m = 0$).
3. **Deligne–Scholl Leray Spectral Sequence and $E_2$-Degeneration**: formalizes first-quadrant
   cohomological spectral sequences matching `ComplexShape.spectralSequenceNat ⟨r, 1 - r⟩`, proving
   unconditional vanishing of $d_r$ ($r \ge 3$) over a smooth curve base, Deligne's
   $[n]$-multiplication $E_2$-degeneration ($d_r = 0$ for all $r \ge 2$ in characteristic $0$),
   single-row collapse on the $\varepsilon_{k-2}$-isotypic component, Hecke-equivariant abutment
   isolation $\varepsilon_{k-2} H^{k-1}(W_{k-2}, R) \simeq_R H^1(X, j_* \mathrm{Sym}^{k-2}
   R^1\pi_* R)$, and outside-degree vanishing for $k \ge 3$.
4. **Concrete Kuga–Sato Leray Realization and Pure Weight-$(k - 1)$ Compatibility**: instantiates
   the full Kuga–Sato Leray $E_2$-page on curve cohomology tensored with `KugaCohomologySpace m R`,
   verifying pure motivic weight $(k - 2) + 1 = k - 1$ and closed ground realizations at
   weights $k = 2, 3, 4$.

## Main definitions

* `kugaTotalDegree`, `fiberDegreeSubmodule`, `fiberDegreeProj`, `fiberDegreeIdxEquivSubset`,
  `fiberDegreeSchollProj`.
* `SymPowTwo`, `symPowTwoMonomial`, `symPowTwoEquivFun`, `symPowTwoBasis`, `symmH1EquivSymPowTwo`.
* `symPowTwoMatEnd`, `symPowTwoMatMonoidHom`, `symPowTwoSL2Action`, `symPowTwoGamma1Invariants`.
* `FirstQuadSpectralSeq`, `LerayAbutmentFiltration`, `kugaSatoE2Term`, `kugaSatoE2SchollProj`.

## Main results

* `finrank_fiberDegreeSubmodule`, `fiberDegreeSchollProj_eq_zero_of_ne`,
  `rangeFiberDegreeSchollProjSelfEquiv`.
* `symPowTwoMatEnd_smul_one`, `symPowTwo_gamma1_invariants_eq_bot`,
  `symPowTwo_zero_gamma1_invariants_eq_top`.
* `diff_eq_zero_of_three_le_of_curveBase`, `deligne_e2_degeneration_of_weightScaling`,
  `e2_degeneration_of_singleRow`, `schollLerayAbutmentIso`,
  `schollLerayAbutmentIso_hecke_equivariant`, `scholl_leray_vanishing_outside_middle_degree`.
* `kugaSatoLeraySchollSymPowIso`, `kugaSato_pure_weight_additivity`.

## References

* P. Deligne, *Théorème de Lefschetz et critères de dégénérescence de suites spectrales*,
  Publ. Math. IHÉS **35** (1968), 107–126.
* P. Deligne, *Formes modulaires et représentations $\ell$-adiques*, Sém. Bourbaki **355**,
  LNM **179**, Springer (1971), 139–172.
* A. J. Scholl, *Motives for modular forms*, Invent. Math. **100** (1990), 419–430, §§1–3.
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117–290, §§3 & 11.
-/

public noncomputable section

open CongruenceSubgroup Matrix MvPolynomial
open NumberTheory.Iwasawa.KatoSyntomic.SchollKugaProjector
open scoped BigOperators MatrixGroups TensorProduct
open scoped NumberTheory.Iwasawa.KatoSyntomic.SchollKugaProjector

namespace PaperLib.NumberTheory.EulerSystems.Kato.SchollMotiveCohomology

/-! ### 1. Künneth Fiber-Degree Grading $R^q(\pi^m)_* R$ and Binomial Betti Numbers -/

section FiberDegreeGrading

/-- Total cohomological degree $\sum_{i=1}^m d_i \in \{0, \dots, 2m\}$ of a Künneth basis tuple
for the $m$-fold elliptic fiber $E^m$. -/
@[expose] def kugaTotalDegree {m : ℕ} (idx : Fin m → FiberCohomologyBasis) : ℕ :=
  ∑ i : Fin m, cohomDegree (idx i)

/-- Every single elliptic fiber cohomology basis element has degree at most `2`. -/
theorem cohomDegree_le_two (b : FiberCohomologyBasis) : cohomDegree b ≤ 2 := by
  cases b <;> decide

/-- Total fiber cohomological degree is bounded above by the real fiber dimension `2 * m`. -/
theorem kugaTotalDegree_le {m : ℕ} (idx : Fin m → FiberCohomologyBasis) :
    kugaTotalDegree idx ≤ 2 * m := by
  calc
    kugaTotalDegree idx = ∑ i : Fin m, cohomDegree (idx i) := rfl
    _ ≤ ∑ _i : Fin m, 2 := Finset.sum_le_sum fun i _ ↦ cohomDegree_le_two (idx i)
    _ = 2 * m := by simp [mul_comm]

/-- Every pure-$H^1$ Künneth tuple has total cohomological degree equal to `m`. -/
theorem kugaTotalDegree_of_isPureH1Index {m : ℕ} {idx : Fin m → FiberCohomologyBasis}
    (h : IsPureH1Index idx) : kugaTotalDegree idx = m := by
  calc
    kugaTotalDegree idx = ∑ i : Fin m, cohomDegree (idx i) := rfl
    _ = ∑ _i : Fin m, 1 := Finset.sum_congr rfl fun i _ ↦ h i
    _ = m := by simp

/-- Permuting the `m` elliptic fiber factors preserves total cohomological degree. -/
theorem kugaTotalDegree_comp_perm {m : ℕ} (idx : Fin m → FiberCohomologyBasis)
    (σ : Equiv.Perm (Fin m)) :
    kugaTotalDegree (fun i ↦ idx (σ i)) = kugaTotalDegree idx := by
  unfold kugaTotalDegree
  exact Equiv.sum_comp σ (fun i ↦ cohomDegree (idx i))

/-- Degree-`q` Künneth fiber cohomology submodule $R^q(\pi^m)_* R \le H^*(E^m, R)$, consisting
of vectors supported on basis indices of total degree `q`. -/
@[expose] def fiberDegreeSubmodule (m : ℕ) (R : Type*) [CommRing R] (q : ℕ) :
    Submodule R (KugaCohomologySpace m R) where
  carrier := {v | ∀ idx, kugaTotalDegree idx ≠ q → v.coeff idx = 0}
  add_mem' {u v} hu hv idx hdeg := by
    rw [KugaCohomologySpace.add_coeff, hu idx hdeg, hv idx hdeg, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r {v} hv idx hdeg := by
    rw [KugaCohomologySpace.smul_coeff, hv idx hdeg, mul_zero]

/-- Membership criterion for `fiberDegreeSubmodule`. -/
theorem mem_fiberDegreeSubmodule_iff {m : ℕ} {R : Type*} [CommRing R] {q : ℕ}
    {v : KugaCohomologySpace m R} :
    v ∈ fiberDegreeSubmodule m R q ↔ ∀ idx, kugaTotalDegree idx ≠ q → v.coeff idx = 0 :=
  Iff.rfl

/-- Canonical projection onto the homogeneous degree-`q` fiber Künneth summand. -/
@[expose] def fiberDegreeProj (m : ℕ) (R : Type*) [CommRing R] (q : ℕ) :
    KugaCohomologySpace m R →ₗ[R] KugaCohomologySpace m R where
  toFun v := ⟨fun idx ↦ if kugaTotalDegree idx = q then v.coeff idx else 0⟩
  map_add' u v := KugaCohomologySpace.ext fun idx ↦ by
    change (if kugaTotalDegree idx = q then u.coeff idx + v.coeff idx else 0) =
      (if kugaTotalDegree idx = q then u.coeff idx else 0) +
      (if kugaTotalDegree idx = q then v.coeff idx else 0)
    split_ifs <;> simp
  map_smul' r v := KugaCohomologySpace.ext fun idx ↦ by
    change (if kugaTotalDegree idx = q then r * v.coeff idx else 0) =
      r * (if kugaTotalDegree idx = q then v.coeff idx else 0)
    split_ifs <;> simp

/-- Evaluation of `fiberDegreeProj` on a Künneth coordinate. -/
@[simp]
theorem fiberDegreeProj_coeff (m : ℕ) (R : Type*) [CommRing R] (q : ℕ)
    (v : KugaCohomologySpace m R) (idx : Fin m → FiberCohomologyBasis) :
    (fiberDegreeProj m R q v).coeff idx =
      if kugaTotalDegree idx = q then v.coeff idx else 0 :=
  rfl

/-- `fiberDegreeProj m R q` maps into `fiberDegreeSubmodule m R q`. -/
theorem fiberDegreeProj_mem (m : ℕ) (R : Type*) [CommRing R] (q : ℕ)
    (v : KugaCohomologySpace m R) :
    fiberDegreeProj m R q v ∈ fiberDegreeSubmodule m R q := fun idx hdeg ↦ by
  rw [fiberDegreeProj_coeff, ite_eq_right hdeg]

/-- `fiberDegreeProj m R q` fixes every vector in `fiberDegreeSubmodule m R q`. -/
theorem fiberDegreeProj_eq_self_of_mem {m : ℕ} {R : Type*} [CommRing R] {q : ℕ}
    {v : KugaCohomologySpace m R} (hv : v ∈ fiberDegreeSubmodule m R q) :
    fiberDegreeProj m R q v = v := by
  apply KugaCohomologySpace.ext
  intro idx
  rw [fiberDegreeProj_coeff]
  split_ifs with hdeg
  · rfl
  · exact (hv idx hdeg).symm

/-- `fiberDegreeProj m R q` is an idempotent projector. -/
theorem fiberDegreeProj_idempotent (m : ℕ) (R : Type*) [CommRing R] (q : ℕ) :
    fiberDegreeProj m R q ∘ₗ fiberDegreeProj m R q = fiberDegreeProj m R q := by
  ext v
  exact fiberDegreeProj_eq_self_of_mem (fiberDegreeProj_mem m R q v)

/-- Projectors onto distinct fiber cohomological degrees are orthogonal. -/
theorem fiberDegreeProj_comp_of_ne (m : ℕ) (R : Type*) [CommRing R] {q₁ q₂ : ℕ}
    (hne : q₁ ≠ q₂) :
    fiberDegreeProj m R q₁ ∘ₗ fiberDegreeProj m R q₂ = 0 := by
  ext v
  apply KugaCohomologySpace.ext
  intro idx
  change (if kugaTotalDegree idx = q₁ then
      (if kugaTotalDegree idx = q₂ then v.coeff idx else 0) else 0) = 0
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hne
  · rfl
  · rfl

/-- The range of `fiberDegreeProj m R q` equals `fiberDegreeSubmodule m R q`. -/
theorem range_fiberDegreeProj (m : ℕ) (R : Type*) [CommRing R] (q : ℕ) :
    LinearMap.range (fiberDegreeProj m R q) = fiberDegreeSubmodule m R q := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact fiberDegreeProj_mem m R q v
  · intro v hv
    exact ⟨v, fiberDegreeProj_eq_self_of_mem hv⟩

/-- Resolution of the identity across degrees `0 ≤ q ≤ 2 * m`. -/
theorem sum_fiberDegreeProj (m : ℕ) (R : Type*) [CommRing R] (v : KugaCohomologySpace m R) :
    ∑ q ∈ Finset.range (2 * m + 1), fiberDegreeProj m R q v = v := by
  apply KugaCohomologySpace.ext
  intro idx
  rw [KugaCohomologySpace.sum_coeff]
  have hmem : kugaTotalDegree idx ∈ Finset.range (2 * m + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (kugaTotalDegree_le idx))
  rw [Finset.sum_eq_single (kugaTotalDegree idx)]
  · rw [fiberDegreeProj_coeff, ite_eq_left rfl]
  · intro q _ hq
    rw [fiberDegreeProj_coeff, ite_eq_right hq.symm]
  · intro hnot
    exact absurd hmem hnot

/-- Above real fiber dimension `2 * m`, the degree-`q` fiber cohomology vanishes identically. -/
theorem fiberDegreeSubmodule_eq_bot_of_gt {m : ℕ} {R : Type*} [CommRing R] {q : ℕ}
    (hq : 2 * m < q) : fiberDegreeSubmodule m R q = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  apply KugaCohomologySpace.ext
  intro idx
  exact hv idx (Nat.ne_of_lt (lt_of_le_of_lt (kugaTotalDegree_le idx) hq))

/-- Distinct fiber cohomological degrees are disjoint submodules of `KugaCohomologySpace m R`. -/
theorem fiberDegreeSubmodule_disjoint {m : ℕ} {R : Type*} [CommRing R] {q₁ q₂ : ℕ}
    (hne : q₁ ≠ q₂) :
    Disjoint (fiberDegreeSubmodule m R q₁) (fiberDegreeSubmodule m R q₂) := by
  rw [Submodule.disjoint_def]
  intro v hv₁ hv₂
  apply KugaCohomologySpace.ext
  intro idx
  by_cases hq : kugaTotalDegree idx = q₁
  · exact hv₂ idx (hq.symm ▸ hne)
  · exact hv₁ idx hq

/-- The homogeneous degree submodules `fiberDegreeSubmodule m R q` are mutually independent. -/
theorem fiberDegreeSubmodule_iSupIndep (m : ℕ) (R : Type*) [CommRing R] :
    iSupIndep (fiberDegreeSubmodule m R) := by
  intro q
  rw [Submodule.disjoint_def]
  intro v hv₁ hv₂
  have hv_fix : fiberDegreeProj m R q v = v := fiberDegreeProj_eq_self_of_mem hv₁
  have hkill : fiberDegreeProj m R q v = 0 := by
    have hle : (⨆ j ≠ q, fiberDegreeSubmodule m R j) ≤ LinearMap.ker (fiberDegreeProj m R q) := by
      refine iSup₂_le fun j hne ↦ ?_
      intro w hw
      rw [LinearMap.mem_ker, ← fiberDegreeProj_eq_self_of_mem hw]
      exact LinearMap.congr_fun (fiberDegreeProj_comp_of_ne m R hne.symm) w
    exact hle hv₂
  exact hv_fix.symm.trans hkill

/-- The homogeneous degree submodules for `0 ≤ q ≤ 2 * m` span `KugaCohomologySpace m R`. -/
theorem fiberDegreeSubmodule_iSup_eq_top (m : ℕ) (R : Type*) [CommRing R] :
    (⨆ q ∈ Finset.range (2 * m + 1), fiberDegreeSubmodule m R q) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [← sum_fiberDegreeProj m R v]
  refine Submodule.sum_mem _ fun q hq ↦ ?_
  exact Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hq (fiberDegreeProj_mem m R q v))

/-- Bit-pair encoding of the `4`-element single-fiber basis $H^*(E) = \Lambda^*(H^1(E))$. -/
@[expose] def fiberBasisToBitPair : FiberCohomologyBasis ≃ Bool × Bool where
  toFun
    | .deg0 => (false, false)
    | .deg1Left => (true, false)
    | .deg1Right => (false, true)
    | .deg2 => (true, true)
  invFun
    | (false, false) => .deg0
    | (true, false) => .deg1Left
    | (false, true) => .deg1Right
    | (true, true) => .deg2
  left_inv b := by cases b <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

private theorem cohomDegree_eq_bitPair_sum (b : FiberCohomologyBasis) :
    cohomDegree b = (if (fiberBasisToBitPair b).1 then 1 else 0) +
      (if (fiberBasisToBitPair b).2 then 1 else 0) := by
  cases b <;> rfl

/-- Canonical equivalence `Fin m × Fin 2 ≃ Fin (2 * m)` pairing fiber slots with bits. -/
@[expose] def finMProdFin2Equiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) :=
  finProdFinEquiv.trans (finCongr (mul_comm m 2))

/-- Bijection between Künneth tuples `Fin m → FiberCohomologyBasis` and subsets of `Fin (2 * m)`
reflecting $H^*(E^m) \cong \Lambda^*(H^1(E)^{\oplus m})$. -/
@[expose] def kugaIdxEquivFinset (m : ℕ) :
    (Fin m → FiberCohomologyBasis) ≃ Finset (Fin (2 * m)) where
  toFun idx :=
    Finset.univ.filter fun t : Fin (2 * m) ↦
      let p := (finMProdFin2Equiv m).symm t
      if p.2 = 0 then (fiberBasisToBitPair (idx p.1)).1 else (fiberBasisToBitPair (idx p.1)).2
  invFun s := fun i ↦
    fiberBasisToBitPair.symm
      (decide (finMProdFin2Equiv m (i, 0) ∈ s), decide (finMProdFin2Equiv m (i, 1) ∈ s))
  left_inv idx := funext fun i ↦ by
    have h0 : (finMProdFin2Equiv m).symm (finMProdFin2Equiv m (i, 0)) = (i, 0) :=
      (finMProdFin2Equiv m).symm_apply_apply (i, 0)
    have h1 : (finMProdFin2Equiv m).symm (finMProdFin2Equiv m (i, 1)) = (i, 1) :=
      (finMProdFin2Equiv m).symm_apply_apply (i, 1)
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, h1, ↓reduceIte, hne,
      Bool.decide_eq_true, Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv s := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
    set p := (finMProdFin2Equiv m).symm t
    have htp : finMProdFin2Equiv m p = t := (finMProdFin2Equiv m).apply_symm_apply t
    rcases p with ⟨i, j⟩
    fin_cases j
    · change (finMProdFin2Equiv m) (i, 0) = t at htp
      simp [htp]
    · change (finMProdFin2Equiv m) (i, 1) = t at htp
      simp [htp]

/-- Under `kugaIdxEquivFinset`, the subset cardinality equals the total cohomological degree. -/
theorem card_kugaIdxEquivFinset {m : ℕ} (idx : Fin m → FiberCohomologyBasis) :
    (kugaIdxEquivFinset m idx).card = kugaTotalDegree idx := by
  classical
  have hcard : (kugaIdxEquivFinset m idx).card =
      ∑ t : Fin (2 * m),
        if (let p := (finMProdFin2Equiv m).symm t
          if p.2 = 0 then (fiberBasisToBitPair (idx p.1)).1 else (fiberBasisToBitPair (idx p.1)).2)
        then 1 else 0 := by
    exact Finset.card_filter _ _
  rw [hcard]
  have heq : (∑ t : Fin (2 * m),
      if (let p := (finMProdFin2Equiv m).symm t
        if p.2 = 0 then (fiberBasisToBitPair (idx p.1)).1 else (fiberBasisToBitPair (idx p.1)).2)
      then 1 else 0) =
      ∑ p : Fin m × Fin 2,
        if (if p.2 = 0 then (fiberBasisToBitPair (idx p.1)).1
            else (fiberBasisToBitPair (idx p.1)).2)
        then 1 else 0 :=
    Fintype.sum_equiv (finMProdFin2Equiv m).symm _ _ fun _ ↦ rfl
  rw [heq, Fintype.sum_prod_type]
  unfold kugaTotalDegree
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two, cohomDegree_eq_bitPair_sum]
  simp

/-- Bijection between degree-`q` Künneth tuples and `q`-element subsets of `Fin (2 * m)`. -/
@[expose] def fiberDegreeIdxEquivSubset (m q : ℕ) :
    {idx : Fin m → FiberCohomologyBasis // kugaTotalDegree idx = q} ≃
      {s : Finset (Fin (2 * m)) // s.card = q} where
  toFun x := ⟨kugaIdxEquivFinset m x.1, (card_kugaIdxEquivFinset x.1).trans x.2⟩
  invFun s := ⟨(kugaIdxEquivFinset m).symm s.1, by
    rw [← card_kugaIdxEquivFinset, Equiv.apply_symm_apply, s.2]⟩
  left_inv x := Subtype.ext ((kugaIdxEquivFinset m).symm_apply_apply x.1)
  right_inv s := Subtype.ext ((kugaIdxEquivFinset m).apply_symm_apply s.1)

/-- The number of degree-`q` Künneth basis tuples on $E^m$ equals $\binom{2m}{q}$. -/
theorem card_fiberDegreeIdx (m q : ℕ) :
    Fintype.card {idx : Fin m → FiberCohomologyBasis // kugaTotalDegree idx = q} =
      Nat.choose (2 * m) q := by
  rw [Fintype.card_congr (fiberDegreeIdxEquivSubset m q)]
  let e : {s : Finset (Fin (2 * m)) // s.card = q} ≃
      {s : Finset (Fin (2 * m)) // s ∈ Finset.powersetCard q (Finset.univ : Finset (Fin (2 * m)))}
      :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Explicit coordinate linear isomorphism identifying $R^q(\pi^m)_* R$ with functions on
degree-`q` Künneth tuples. -/
@[expose] def fiberDegreeSubmoduleEquivFun (m : ℕ) (R : Type*) [CommRing R] (q : ℕ) :
    fiberDegreeSubmodule m R q ≃ₗ[R]
      ({idx : Fin m → FiberCohomologyBasis // kugaTotalDegree idx = q} → R) where
  toFun v x := v.1.coeff x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨⟨fun idx ↦ if h : kugaTotalDegree idx = q then f ⟨idx, h⟩ else 0⟩,
    fun idx hne ↦ dite_eq_right hne⟩
  left_inv v := Subtype.ext <| KugaCohomologySpace.ext fun idx ↦ by
    change (if h : kugaTotalDegree idx = q then v.1.coeff idx else 0) = v.1.coeff idx
    split_ifs with h
    · rfl
    · exact (v.2 idx h).symm
  right_inv f := funext fun x ↦ by
    change (if h : kugaTotalDegree x.1 = q then f ⟨x.1, h⟩ else 0) = f x
    exact dite_eq_left x.2

/-- **Fiber Betti Dimension Theorem**: over any field `K`, $\dim_K R^q(\pi^m)_* K = \binom{2m}{q}$.
-/
theorem finrank_fiberDegreeSubmodule {K : Type*} [Field K] (m q : ℕ) :
    Module.finrank K (fiberDegreeSubmodule m K q) = Nat.choose (2 * m) q := by
  rw [(fiberDegreeSubmoduleEquivFun m K q).finrank_eq, Module.finrank_fintype_fun_eq_card,
    card_fiberDegreeIdx]

/-- The wreath-group action of `SchollKugaGroup m L` preserves every fiber cohomological degree
$R^q(\pi^m)_* R$. -/
theorem smul_mem_fiberDegreeSubmodule {m L : ℕ} {R : Type*} [CommRing R] {q : ℕ}
    (g : SchollKugaGroup m L) {v : KugaCohomologySpace m R}
    (hv : v ∈ fiberDegreeSubmodule m R q) :
    g • v ∈ fiberDegreeSubmodule m R q := by
  intro idx hdeg
  rw [KugaCohomologySpace.group_smul_coeff]
  have hdeg' : kugaTotalDegree (fun i ↦ idx (g.perm i)) ≠ q := by
    rwa [kugaTotalDegree_comp_perm]
  rw [hv _ hdeg', mul_zero]

/-- `schollProjector m L` preserves `fiberDegreeSubmodule m R q` for every `q`. -/
theorem schollProjector_mem_fiberDegreeSubmodule (m L : ℕ) [NeZero L]
    {R : Type*} [CommRing R] (u : Rˣ) {q : ℕ} {v : KugaCohomologySpace m R}
    (hv : v ∈ fiberDegreeSubmodule m R q) :
    schollProjector m L (KugaCohomologySpace m R) u v ∈ fiberDegreeSubmodule m R q := by
  change charProjector (SchollKugaGroup m L) (KugaCohomologySpace m R) u
    (intUnitCharToRing R (schollCharacter m L)) v ∈ fiberDegreeSubmodule m R q
  rw [charProjector_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ ↦ ?_)
  exact Submodule.smul_mem _ _ (smul_mem_fiberDegreeSubmodule g hv)

/-- Restriction of the Scholl projector $\varepsilon_m$ to the degree-`q` fiber cohomology
$R^q(\pi^m)_* R$. -/
@[expose] def fiberDegreeSchollProj (m L : ℕ) [NeZero L] (R : Type*) [CommRing R]
    (u : Rˣ) (q : ℕ) :
    Module.End R (fiberDegreeSubmodule m R q) :=
  LinearMap.restrict (schollProjector m L (KugaCohomologySpace m R) u)
    fun _ hv ↦ schollProjector_mem_fiberDegreeSubmodule m L u hv

/-- Evaluation of `fiberDegreeSchollProj` on underlying Künneth vectors. -/
@[simp]
theorem fiberDegreeSchollProj_apply_val (m L : ℕ) [NeZero L] (R : Type*) [CommRing R]
    (u : Rˣ) (q : ℕ) (v : fiberDegreeSubmodule m R q) :
    (fiberDegreeSchollProj m L R u q v).1 =
      schollProjector m L (KugaCohomologySpace m R) u v.1 :=
  rfl

/-- `fiberDegreeSchollProj` is idempotent whenever `(u : R) = |SchollKugaGroup m L|`. -/
theorem fiberDegreeSchollProj_idempotent (m L : ℕ) [NeZero L] (R : Type*) [CommRing R]
    (u : Rˣ) (hu : (u : R) = (Fintype.card (SchollKugaGroup m L) : R)) (q : ℕ) :
    fiberDegreeSchollProj m L R u q ∘ₗ fiberDegreeSchollProj m L R u q =
      fiberDegreeSchollProj m L R u q := by
  ext v
  exact congrArg (fun x : KugaCohomologySpace m R ↦ x) <|
    LinearMap.congr_fun
      (charProjector_comp_self (SchollKugaGroup m L) (KugaCohomologySpace m R) u hu
        (intUnitCharToRing R (schollCharacter m L))) v.1

/-- **Middle-Degree Concentration Theorem** (Scholl 1990, Prop. 1.3.1): on every fiber
cohomological degree `q ≠ m`, the Scholl projector $\varepsilon_m$ annihilates $R^q(\pi^m)_* R$
identically. -/
theorem fiberDegreeSchollProj_eq_zero_of_ne (m L : ℕ) [NeZero L] (R : Type*) [CommRing R]
    (u : Rˣ) {q : ℕ} (hq : q ≠ m) :
    fiberDegreeSchollProj m L R u q = 0 := by
  ext v
  apply KugaCohomologySpace.ext
  intro idx
  rw [fiberDegreeSchollProj_apply_val]
  by_cases hpure : IsPureH1Index idx
  · have hdeg : kugaTotalDegree idx = m := kugaTotalDegree_of_isPureH1Index hpure
    have hcoeff : ∀ g : SchollKugaGroup m L, (g • v.1).coeff idx = 0 := fun g ↦ by
      rw [KugaCohomologySpace.group_smul_coeff]
      have hdeg' : kugaTotalDegree (fun i ↦ idx (g.perm i)) ≠ q := by
        rw [kugaTotalDegree_comp_perm, hdeg]
        exact hq.symm
      rw [v.2 _ hdeg', mul_zero]
    change (charProjector (SchollKugaGroup m L) (KugaCohomologySpace m R) u
      (intUnitCharToRing R (schollCharacter m L)) v.1).coeff idx = _
    rw [charProjector_apply, KugaCohomologySpace.smul_coeff,
      KugaCohomologySpace.sum_coeff]
    simp [KugaCohomologySpace.smul_coeff, hcoeff, KugaCohomologySpace.zero_coeff]
  · exact schollProjector_coeff_eq_zero_of_not_pureH1 m L u v.1 hpure

/-- Every element of `symmH1Submodule m R` lies in middle fiber degree `q = m`. -/
theorem symmH1Submodule_le_fiberDegreeSubmodule_self (m : ℕ) (R : Type*) [CommRing R] :
    symmH1Submodule m R ≤ fiberDegreeSubmodule m R m := fun _ hv idx hdeg ↦
  hv.1 idx fun hpure ↦ hdeg (kugaTotalDegree_of_isPureH1Index hpure)

/-- In middle fiber degree `q = m`, the image of `fiberDegreeSchollProj` is canonically
isomorphic to `symmH1Submodule m R` ($\mathrm{Sym}^m H^1(E)$). -/
@[expose] def rangeFiberDegreeSchollProjSelfEquiv (m L : ℕ) [NeZero L] (R : Type*) [CommRing R]
    (u : Rˣ) (hu : (u : R) = (Fintype.card (SchollKugaGroup m L) : R)) :
    LinearMap.range (fiberDegreeSchollProj m L R u m) ≃ₗ[R] symmH1Submodule m R where
  toFun y := ⟨y.1.1, by
    rcases y.2 with ⟨v, hv⟩
    rw [← hv, fiberDegreeSchollProj_apply_val]
    have hmem : schollProjector m L (KugaCohomologySpace m R) u v.1 ∈
        LinearMap.range (schollProjector m L (KugaCohomologySpace m R) u) := ⟨v.1, rfl⟩
    rwa [range_schollProjector_eq_symmH1Submodule m L u hu] at hmem⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨⟨w.1, symmH1Submodule_le_fiberDegreeSubmodule_self m R w.2⟩,
    ⟨⟨w.1, symmH1Submodule_le_fiberDegreeSubmodule_self m R w.2⟩, Subtype.ext <| by
      rw [fiberDegreeSchollProj_apply_val]
      have hw : w.1 ∈ schollIsotypicSubmodule m L R (KugaCohomologySpace m R) := by
        rw [schollIsotypicSubmodule_eq_symmH1Submodule m L u hu]
        exact w.2
      exact charProjector_eq_self_of_mem _ _ u hu _ hw⟩⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- Over any field `K`, the Scholl-projected middle fiber cohomology $\varepsilon_m R^m(\pi^m)_* K$
has exact dimension `m + 1`. -/
theorem finrank_range_fiberDegreeSchollProj_self {K : Type*} [Field K] (m L : ℕ) [NeZero L]
    (u : Kˣ) (hu : (u : K) = (Fintype.card (SchollKugaGroup m L) : K)) :
    Module.finrank K (LinearMap.range (fiberDegreeSchollProj m L K u m)) = m + 1 := by
  rw [(rangeFiberDegreeSchollProjSelfEquiv m L K u hu).finrank_eq,
    (symmH1EquivFin m K).finrank_eq, Module.finrank_fin_fun]

end FiberDegreeGrading

/-! ### 2. Binary Symmetric Power $\mathrm{Sym}^{k-2}(R^2)$, Left $M_2(R)$ Action, and
$\Gamma_1(L)$-Invariant Vanishing -/

section SymmetricPowerRep

/-- The `m`-th binary symmetric power $\mathrm{Sym}^m(R^2)$, realized canonically as the
submodule of degree-`m` homogeneous polynomials in `MvPolynomial (Fin 2) R`. -/
abbrev SymPowTwo (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  ↥(MvPolynomial.homogeneousSubmodule (Fin 2) R m)

/-- Exponent tuple `(m - j, j) : Fin 2 →₀ ℕ` indexing the monomial $X_0^{m - j} X_1^j$. -/
@[expose] def symPowTwoExp (m : ℕ) (j : Fin (m + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (m - j.1) + Finsupp.single 1 j.1

private theorem symPowTwoExp_apply_zero (m : ℕ) (j : Fin (m + 1)) :
    symPowTwoExp m j 0 = m - j.1 := by
  simp [symPowTwoExp]

private theorem symPowTwoExp_apply_one (m : ℕ) (j : Fin (m + 1)) :
    symPowTwoExp m j 1 = j.1 := by
  simp [symPowTwoExp]

/-- Total degree of the exponent tuple `symPowTwoExp m j` equals `m`. -/
theorem degree_symPowTwoExp (m : ℕ) (j : Fin (m + 1)) :
    (symPowTwoExp m j).degree = m := by
  have hj : j.1 ≤ m := Nat.le_of_lt_succ j.2
  rw [symPowTwoExp, map_add, Finsupp.degree_single, Finsupp.degree_single]
  exact Nat.sub_add_cancel hj

private theorem symPowTwoExp_injective (m : ℕ) : Function.Injective (symPowTwoExp m) := by
  intro j₁ j₂ h
  have h1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
  rw [symPowTwoExp_apply_one, symPowTwoExp_apply_one] at h1
  exact Fin.ext h1

private theorem eq_symPowTwoExp_of_degree_eq {m : ℕ} {d : Fin 2 →₀ ℕ} (hd : d.degree = m) :
    ∃ j : Fin (m + 1), d = symPowTwoExp m j := by
  have hsum : d 0 + d 1 = m := by
    have hdeg : d.degree = d 0 + d 1 := by
      change d.sum (fun _ n ↦ n) = d 0 + d 1
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    exact hdeg.symm.trans hd
  refine ⟨⟨d 1, by omega⟩, Finsupp.ext fun i ↦ ?_⟩
  fin_cases i
  · change d 0 = symPowTwoExp m ⟨d 1, by omega⟩ 0
    rw [symPowTwoExp_apply_zero]
    dsimp only
    omega
  · change d 1 = symPowTwoExp m ⟨d 1, by omega⟩ 1
    rw [symPowTwoExp_apply_one]

/-- Canonical homogeneous basis monomial $X_0^{m - j} X_1^j \in \mathrm{Sym}^m(R^2)$. -/
@[expose] def symPowTwoMonomial (R : Type*) [CommRing R] (m : ℕ) (j : Fin (m + 1)) :
    SymPowTwo R m :=
  ⟨MvPolynomial.monomial (symPowTwoExp m j) (1 : R),
    MvPolynomial.isHomogeneous_monomial (1 : R) (degree_symPowTwoExp m j)⟩

/-- Monomial value formula: `(symPowTwoMonomial R m j).1 = X 0 ^ (m - j) * X 1 ^ j`. -/
theorem symPowTwoMonomial_val (R : Type*) [CommRing R] (m : ℕ) (j : Fin (m + 1)) :
    (symPowTwoMonomial R m j).1 = MvPolynomial.X 0 ^ (m - j.1) * MvPolynomial.X 1 ^ j.1 := by
  simp only [symPowTwoMonomial, symPowTwoExp, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]

/-- Canonical coordinate equivalence $\mathrm{Sym}^m(R^2) \simeq_R R^{m+1}$ via monomial
coefficients. -/
@[expose] def symPowTwoEquivFun (R : Type*) [CommRing R] (m : ℕ) :
    SymPowTwo R m ≃ₗ[R] (Fin (m + 1) → R) where
  toFun p j := p.1.coeff (symPowTwoExp m j)
  map_add' _ _ := funext fun _ ↦ by simp
  map_smul' _ _ := funext fun _ ↦ MvPolynomial.coeff_smul _ _ _
  invFun c := ∑ j : Fin (m + 1), c j • symPowTwoMonomial R m j
  left_inv p := by
    apply Subtype.ext
    apply MvPolynomial.ext
    intro d
    rw [Submodule.coe_sum, MvPolynomial.coeff_sum]
    by_cases hd : d.degree = m
    · obtain ⟨j₀, rfl⟩ := eq_symPowTwoExp_of_degree_eq hd
      rw [Finset.sum_eq_single j₀]
      · simp [symPowTwoMonomial, MvPolynomial.coeff_monomial]
      · intro j _ hne
        have hexp : symPowTwoExp m j ≠ symPowTwoExp m j₀ :=
          fun h ↦ hne (symPowTwoExp_injective m h)
        simp [symPowTwoMonomial, MvPolynomial.coeff_monomial, hexp]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    · have hp0 : p.1.coeff d = 0 := by
        by_contra hne
        exact hd (by rw [Finsupp.degree_eq_weight_one]; exact p.2 hne)
      rw [hp0]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hexp : symPowTwoExp m j ≠ d := fun h ↦ hd (h ▸ degree_symPowTwoExp m j)
      simp [symPowTwoMonomial, MvPolynomial.coeff_monomial, hexp]
  right_inv c := funext fun j₀ ↦ by
    dsimp only
    rw [Submodule.coe_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single j₀]
    · simp [symPowTwoMonomial, MvPolynomial.coeff_monomial]
    · intro j _ hne
      have hexp : symPowTwoExp m j ≠ symPowTwoExp m j₀ :=
        fun h ↦ hne (symPowTwoExp_injective m h)
      simp [symPowTwoMonomial, MvPolynomial.coeff_monomial, hexp]
    · intro hnot; exact absurd (Finset.mem_univ j₀) hnot

/-- Explicit $R$-basis of $\mathrm{Sym}^m(R^2)$ indexed by `Fin (m + 1)`. -/
@[expose] def symPowTwoBasis (R : Type*) [CommRing R] (m : ℕ) :
    Module.Basis (Fin (m + 1)) R (SymPowTwo R m) :=
  Module.Basis.ofEquivFun (symPowTwoEquivFun R m)

/-- Over any field `K`, $\dim_K \mathrm{Sym}^m(K^2) = m + 1$. -/
theorem finrank_symPowTwo {K : Type*} [Field K] (m : ℕ) :
    Module.finrank K (SymPowTwo K m) = m + 1 := by
  rw [(symPowTwoEquivFun K m).finrank_eq, Module.finrank_fin_fun]

/-- Canonical $R$-linear isomorphism identifying the Scholl-projected symmetric-power submodule
`symmH1Submodule m R` with `SymPowTwo R m`. -/
@[expose] def symmH1EquivSymPowTwo (m : ℕ) (R : Type*) [CommRing R] :
    symmH1Submodule m R ≃ₗ[R] SymPowTwo R m :=
  (symmH1EquivFin m R).trans (symPowTwoEquivFun R m).symm

/-- Adjugate linear substitution `P(X₀, X₁) ↦ P(d X₀ - b X₁, -c X₀ + a X₁)` on `R[X₀, X₁]`,
yielding a left monoid action of `M₂(R)`. -/
@[expose] def matAdjSubst {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval fun i : Fin 2 ↦
    ∑ k : Fin 2, MvPolynomial.C (M.adjugate i k) * MvPolynomial.X k

@[simp]
theorem matAdjSubst_X {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (i : Fin 2) :
    matAdjSubst M (MvPolynomial.X i) =
      ∑ k : Fin 2, MvPolynomial.C (M.adjugate i k) * MvPolynomial.X k :=
  MvPolynomial.aeval_X _ i

theorem matAdjSubst_C {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (r : R) :
    matAdjSubst M (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.aeval_C _ r

@[simp]
theorem matAdjSubst_one (R : Type*) [CommRing R] :
    matAdjSubst (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R (MvPolynomial (Fin 2) R) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [matAdjSubst_X, AlgHom.id_apply, Matrix.adjugate_one]
  fin_cases i <;> simp [Matrix.one_apply]

theorem matAdjSubst_mul {R : Type*} [CommRing R] (M₁ M₂ : Matrix (Fin 2) (Fin 2) R) :
    matAdjSubst (M₁ * M₂) = (matAdjSubst M₁).comp (matAdjSubst M₂) := by
  have hadj : (M₁ * M₂).adjugate = M₂.adjugate * M₁.adjugate := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, matAdjSubst_X, matAdjSubst_X, map_sum, hadj]
  simp_rw [map_mul, matAdjSubst_C, matAdjSubst_X, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, mul_assoc]

private theorem isHomogeneous_matAdjSubst_X {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (i : Fin 2) :
    (matAdjSubst M (MvPolynomial.X i)).IsHomogeneous 1 := by
  rw [matAdjSubst_X]
  refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin 2) R 1) fun k _ ↦ ?_
  rw [MvPolynomial.mem_homogeneousSubmodule]
  have h1 : (MvPolynomial.C (M.adjugate i k) * MvPolynomial.X k).IsHomogeneous (0 + 1) :=
    (MvPolynomial.isHomogeneous_C (Fin 2) (M.adjugate i k)).mul
      (MvPolynomial.isHomogeneous_X R k)
  simpa using h1

theorem isHomogeneous_matAdjSubst {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    {m : ℕ} {P : MvPolynomial (Fin 2) R} (hP : P.IsHomogeneous m) :
    (matAdjSubst M P).IsHomogeneous m := by
  classical
  rw [MvPolynomial.as_sum P, map_sum]
  refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin 2) R m) fun d hd ↦ ?_
  rw [MvPolynomial.mem_homogeneousSubmodule]
  have hdeg : d.degree = m := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.monomial_eq, map_mul, matAdjSubst_C]
  have hprod : (matAdjSubst M (d.prod fun i e ↦ MvPolynomial.X i ^ e)).IsHomogeneous m := by
    rw [map_finsuppProd, ← hdeg]
    have hgen : ∀ (s : Finset (Fin 2)),
        (∏ i ∈ s, matAdjSubst M (MvPolynomial.X i ^ d i)).IsHomogeneous (∑ i ∈ s, d i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 2) R
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, map_pow]
        have hpow : (matAdjSubst M (MvPolynomial.X a) ^ d a).IsHomogeneous (d a) := by
          simpa using (isHomogeneous_matAdjSubst_X M a).pow (d a)
        exact hpow.mul ih
    exact hgen d.support
  have hmul := (MvPolynomial.isHomogeneous_C (Fin 2) (P.coeff d)).mul hprod
  simpa using hmul

/-- Left $M_2(R)$-action endomorphism on $\mathrm{Sym}^m(R^2)$ via adjugate substitution. -/
@[expose] def symPowTwoMatEnd {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin 2) (Fin 2) R) : Module.End R (SymPowTwo R m) where
  toFun P := ⟨matAdjSubst M P.1, isHomogeneous_matAdjSubst M P.2⟩
  map_add' P Q := Subtype.ext (map_add (matAdjSubst M) P.1 Q.1)
  map_smul' r P := Subtype.ext (map_smul (matAdjSubst M) r P.1)

@[simp]
theorem symPowTwoMatEnd_one {R : Type*} [CommRing R] {m : ℕ} :
    symPowTwoMatEnd (1 : Matrix (Fin 2) (Fin 2) R) =
      (LinearMap.id : Module.End R (SymPowTwo R m)) := by
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  exact congrArg (fun f : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R ↦ f P.1)
    (matAdjSubst_one R)

theorem symPowTwoMatEnd_mul {R : Type*} [CommRing R] {m : ℕ}
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) R) :
    symPowTwoMatEnd (m := m) (M₁ * M₂) =
      symPowTwoMatEnd (m := m) M₁ ∘ₗ symPowTwoMatEnd (m := m) M₂ := by
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  exact congrArg (fun f : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R ↦ f P.1)
    (matAdjSubst_mul M₁ M₂)

/-- Monoid homomorphism $M_2(R) \to \mathrm{End}_R(\mathrm{Sym}^m(R^2))$. -/
@[expose] def symPowTwoMatMonoidHom (R : Type*) [CommRing R] (m : ℕ) :
    Matrix (Fin 2) (Fin 2) R →* Module.End R (SymPowTwo R m) where
  toFun M := symPowTwoMatEnd M
  map_one' := symPowTwoMatEnd_one
  map_mul' M₁ M₂ := symPowTwoMatEnd_mul M₁ M₂

/-- Scalar matrices $r I_2$ act on $\mathrm{Sym}^m(R^2)$ by $r^m$ (supplying the fiber factor
$p^{k-2}$ in $\langle p \rangle_{\mathrm{KS}} = p^{k-2} \langle p \rangle$). -/
theorem symPowTwoMatEnd_smul_one {R : Type*} [CommRing R] {m : ℕ} (r : R) :
    symPowTwoMatEnd (m := m) (r • (1 : Matrix (Fin 2) (Fin 2) R)) =
      (r ^ m) • (LinearMap.id : Module.End R (SymPowTwo R m)) := by
  have hX : ∀ i : Fin 2, matAdjSubst (r • (1 : Matrix (Fin 2) (Fin 2) R)) (MvPolynomial.X i) =
      MvPolynomial.C r * MvPolynomial.X i := fun i ↦ by
    rw [matAdjSubst_X, Matrix.adjugate_fin_two]
    fin_cases i <;> simp [Fin.sum_univ_two]
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  change matAdjSubst (r • (1 : Matrix (Fin 2) (Fin 2) R)) P.1 = (r ^ m) • P.1
  classical
  rw [MvPolynomial.as_sum P.1, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : d.degree = m := by
    rw [Finsupp.degree_eq_weight_one]
    exact P.2 (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.monomial_eq, map_mul, matAdjSubst_C, map_finsuppProd, Finsupp.prod]
  have hprod : (∏ i ∈ d.support, matAdjSubst (r • (1 : Matrix (Fin 2) (Fin 2) R))
      (MvPolynomial.X i ^ d i)) =
      MvPolynomial.C (r ^ d.degree) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i := by
    simp_rw [map_pow, hX, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
      Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod, hdeg, MvPolynomial.smul_eq_C_mul]
  change MvPolynomial.C (P.1.coeff d) * (MvPolynomial.C (r ^ m) * ∏ x ∈ d.support, X x ^ d x) =
    MvPolynomial.C (r ^ m) * (MvPolynomial.C (P.1.coeff d) * ∏ x ∈ d.support, X x ^ d x)
  ring

/-- Action of a diagonal matrix `diag(a, d)` on the canonical monomial $X_0^{m - j} X_1^j$. -/
theorem symPowTwoMatEnd_diag {R : Type*} [CommRing R] {m : ℕ} (a d : R) (j : Fin (m + 1)) :
    symPowTwoMatEnd !![a, 0; 0, d] (symPowTwoMonomial R m j) =
      (d ^ (m - j.1) * a ^ j.1) • symPowTwoMonomial R m j := by
  apply Subtype.ext
  change matAdjSubst !![a, 0; 0, d] (symPowTwoMonomial R m j).1 =
    (d ^ (m - j.1) * a ^ j.1) • (symPowTwoMonomial R m j).1
  rw [symPowTwoMonomial_val, map_mul, map_pow, map_pow, matAdjSubst_X, matAdjSubst_X]
  simp only [Matrix.adjugate_fin_two, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_zero, map_zero,
    zero_mul, add_zero, zero_add, mul_pow, ← map_pow, MvPolynomial.smul_eq_C_mul, map_mul]
  ring

/-- Action of the star involution `ι = !![-1, 0; 0, 1]` on $X_0^{m - j} X_1^j$ is `(-1) ^ j`. -/
theorem symPowTwoMatEnd_star {R : Type*} [CommRing R] {m : ℕ} (j : Fin (m + 1)) :
    symPowTwoMatEnd !![(-1 : R), 0; 0, 1] (symPowTwoMonomial R m j) =
      ((-1 : R) ^ j.1) • symPowTwoMonomial R m j := by
  simpa using symPowTwoMatEnd_diag (R := R) (m := m) (-1) 1 j

/-- The star involution `ι = !![-1, 0; 0, 1]` is an involution on $\mathrm{Sym}^m(R^2)$. -/
theorem symPowTwoMatEnd_star_sq (R : Type*) [CommRing R] (m : ℕ) :
    symPowTwoMatEnd (m := m) !![(-1 : R), 0; 0, 1] ∘ₗ
      symPowTwoMatEnd (m := m) !![(-1 : R), 0; 0, 1] = LinearMap.id := by
  rw [← symPowTwoMatEnd_mul]
  have hsq : !![(-1 : R), 0; 0, 1] * !![(-1 : R), 0; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hsq, symPowTwoMatEnd_one]

/-- Left linear representation of `SL(2, ℤ)` on $\mathrm{Sym}^m(R^2)$. -/
@[expose] def symPowTwoSL2Action (R : Type*) [CommRing R] (m : ℕ) :
    SL(2, ℤ) →* (SymPowTwo R m ≃ₗ[R] SymPowTwo R m) where
  toFun g :=
    LinearEquiv.ofLinearMap
      (symPowTwoMatEnd ((Int.castRingHom R).mapMatrix (g : Matrix (Fin 2) (Fin 2) ℤ)))
      (symPowTwoMatEnd ((Int.castRingHom R).mapMatrix
        ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)))
      (by
        rw [← symPowTwoMatEnd_mul, ← map_mul, ← Matrix.SpecialLinearGroup.coe_mul,
          mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, map_one, symPowTwoMatEnd_one])
      (by
        rw [← symPowTwoMatEnd_mul, ← map_mul, ← Matrix.SpecialLinearGroup.coe_mul,
          inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, map_one, symPowTwoMatEnd_one])
  map_one' := by
    apply LinearEquiv.ext
    intro P
    change symPowTwoMatEnd ((Int.castRingHom R).mapMatrix (1 : Matrix (Fin 2) (Fin 2) ℤ)) P = P
    rw [map_one, symPowTwoMatEnd_one, LinearMap.id_apply]
  map_mul' g₁ g₂ := by
    apply LinearEquiv.ext
    intro P
    change symPowTwoMatEnd ((Int.castRingHom R).mapMatrix
        ((g₁ * g₂ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) P =
      symPowTwoMatEnd ((Int.castRingHom R).mapMatrix (g₁ : Matrix (Fin 2) (Fin 2) ℤ))
        (symPowTwoMatEnd ((Int.castRingHom R).mapMatrix (g₂ : Matrix (Fin 2) (Fin 2) ℤ)) P)
    rw [Matrix.SpecialLinearGroup.coe_mul, map_mul, symPowTwoMatEnd_mul, LinearMap.comp_apply]

/-- Submodule of $\Gamma_1(L)$-invariant elements $H^0(\Gamma_1(L), \mathrm{Sym}^m(R^2))$. -/
@[expose] def symPowTwoGamma1Invariants (L : ℕ) (R : Type*) [CommRing R] (m : ℕ) :
    Submodule R (SymPowTwo R m) where
  carrier := {P | ∀ g ∈ Gamma1 L, symPowTwoSL2Action R m g P = P}
  add_mem' {P Q} hP hQ g hg := by rw [map_add, hP g hg, hQ g hg]
  zero_mem' g _ := map_zero _
  smul_mem' r {P} hP g hg := by rw [map_smul, hP g hg]

private def upperUnipotentSL2 : SL(2, ℤ) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

private def lowerUnipotentSL2 (L : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (L : ℤ), 1], by simp [Matrix.det_fin_two]⟩

private theorem upperUnipotentSL2_mem_gamma1 (L : ℕ) : upperUnipotentSL2 ∈ Gamma1 L := by
  rw [Gamma1_mem]
  refine ⟨?_, ?_, ?_⟩ <;> simp [upperUnipotentSL2]

private theorem lowerUnipotentSL2_mem_gamma1 (L : ℕ) : lowerUnipotentSL2 L ∈ Gamma1 L := by
  rw [Gamma1_mem]
  refine ⟨?_, ?_, ?_⟩ <;> simp [lowerUnipotentSL2]

private theorem eval_symPowTwo_at_pair {K : Type*} [CommRing K] {m : ℕ}
    (P : SymPowTwo K m) (x y : K) :
    MvPolynomial.eval ![x, y] P.1 =
      ∑ j : Fin (m + 1), P.1.coeff (symPowTwoExp m j) * x ^ (m - j.1) * y ^ j.1 := by
  have hP := (symPowTwoEquivFun K m).symm_apply_apply P
  have hval : P.1 = ∑ j : Fin (m + 1),
      (P.1.coeff (symPowTwoExp m j)) • (symPowTwoMonomial K m j).1 := by
    have := congrArg Subtype.val hP
    simpa [symPowTwoEquivFun, Submodule.coe_sum] using this.symm
  conv_lhs => rw [hval]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [symPowTwoMonomial_val, smul_eq_C_mul, map_mul, map_mul, MvPolynomial.eval_C,
    map_pow, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_X]
  simp [mul_assoc]

private theorem eval_matAdjSubst {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K)
    (P : MvPolynomial (Fin 2) K) (x y : K) :
    MvPolynomial.eval ![x, y] (matAdjSubst M P) =
      MvPolynomial.eval ![M 1 1 * x - M 0 1 * y, -M 1 0 * x + M 0 0 * y] P := by
  have hcomp : (MvPolynomial.eval ![x, y]).comp (matAdjSubst M).toRingHom =
      MvPolynomial.eval ![M 1 1 * x - M 0 1 * y, -M 1 0 * x + M 0 0 * y] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [matAdjSubst]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, matAdjSubst_X,
        MvPolynomial.eval_X, Fin.sum_univ_two, Matrix.adjugate_fin_two]
      fin_cases i <;> simp [sub_eq_add_neg]
  exact RingHom.congr_fun hcomp P

/-- **Higher-Weight Invariant Vanishing**: in characteristic `0`, for every level `L ≥ 1` and
fiber fold `m ≥ 1` (weight `k = m + 2 ≥ 3`), $H^0(\Gamma_1(L), \mathrm{Sym}^m(K^2)) = 0$. -/
theorem symPowTwo_gamma1_invariants_eq_bot {K : Type*} [Field K] [CharZero K]
    {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) :
    symPowTwoGamma1Invariants L K m = ⊥ := by
  rw [eq_bot_iff]
  intro P hP
  rw [Submodule.mem_bot]
  have hT : symPowTwoSL2Action K m upperUnipotentSL2 P = P :=
    hP upperUnipotentSL2 (upperUnipotentSL2_mem_gamma1 L)
  have hU : symPowTwoSL2Action K m (lowerUnipotentSL2 L) P = P :=
    hP (lowerUnipotentSL2 L) (lowerUnipotentSL2_mem_gamma1 L)
  -- Step 1: invariance under `T = !![1, 1; 0, 1]` forces `P(x, 1) = P(0, 1)` for all `x ∈ K`.
  let Q : Polynomial K :=
    ∑ j : Fin (m + 1), Polynomial.C (P.1.coeff (symPowTwoExp m j)) * Polynomial.X ^ (m - j.1)
  have hQ_eval : ∀ x : K, Q.eval x = MvPolynomial.eval ![x, 1] P.1 := fun x ↦ by
    rw [eval_symPowTwo_at_pair]
    change Polynomial.evalRingHom x Q = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Polynomial.evalRingHom]
  have hQ_shift : ∀ x : K, Q.eval (x - 1) = Q.eval x := fun x ↦ by
    rw [hQ_eval (x - 1), hQ_eval x]
    have hTeval := congrArg (fun R : SymPowTwo K m ↦ MvPolynomial.eval ![x, 1] R.1) hT
    change MvPolynomial.eval ![x, 1]
        (matAdjSubst ((Int.castRingHom K).mapMatrix (upperUnipotentSL2 : _)) P.1) =
      MvPolynomial.eval ![x, 1] P.1 at hTeval
    rw [eval_matAdjSubst] at hTeval
    simpa [upperUnipotentSL2] using hTeval
  have hQ_nat : ∀ n : ℕ, Q.eval (-(n : K)) = Q.eval 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := hQ_shift (-(n : K))
      have hcast : -(n : K) - 1 = -((n + 1 : ℕ) : K) := by push_cast; ring
      rw [hcast] at hstep
      exact hstep.trans ih
  have hQ_const : Q - Polynomial.C (Q.eval 0) = 0 := by
    by_contra hne
    have hinf : Set.Infinite {x : K | (Q - Polynomial.C (Q.eval 0)).IsRoot x} := by
      refine Set.Infinite.mono (s := Set.range fun n : ℕ ↦ -(n : K)) ?_
        (Set.infinite_range_of_injective fun a b hab ↦
          Nat.cast_injective (neg_inj.mp hab))
      rintro _ ⟨n, rfl⟩
      simp [Polynomial.IsRoot, hQ_nat n]
    exact hinf (Polynomial.finite_setOfPred_isRoot hne)
  have hQ_eq : Q = Polynomial.C (Q.eval 0) := sub_eq_zero.mp hQ_const
  have hcoeff_lt : ∀ j : Fin (m + 1), j.1 < m →
      P.1.coeff (symPowTwoExp m j) = 0 := fun j hj ↦ by
    have hdeg_pos : 0 < m - j.1 := Nat.sub_pos_of_lt hj
    have hQcoeff := congrArg (fun f : Polynomial K ↦ f.coeff (m - j.1)) hQ_eq
    rw [Polynomial.coeff_C, ite_eq_right (Nat.ne_of_gt hdeg_pos)] at hQcoeff
    change (Polynomial.lcoeff K (m - j.1)) Q = 0 at hQcoeff
    dsimp only [Q] at hQcoeff
    rw [map_sum] at hQcoeff
    rw [Finset.sum_eq_single j] at hQcoeff
    · simpa [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] using hQcoeff
    · intro j' _ hne'
      have hsub_ne : m - j'.1 ≠ m - j.1 := by
        intro heq
        have : j'.1 = j.1 := by omega
        exact hne' (Fin.ext this)
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right hsub_ne.symm]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  -- Step 2: invariance under `U_L = !![1, 0; L, 1]` evaluated at `(1, 0)` kills the `X₁^m` term.
  set c : K := P.1.coeff (symPowTwoExp m ⟨m, Nat.lt_succ_self m⟩)
  have hP_eval : ∀ x y : K, MvPolynomial.eval ![x, y] P.1 = c * y ^ m := fun x y ↦ by
    rw [eval_symPowTwo_at_pair, Finset.sum_eq_single (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))]
    · simp [c]
    · intro j _ hne
      have hj : j.1 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h ↦ hne (Fin.ext h))
      simp [hcoeff_lt j hj]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hUeval := congrArg (fun R : SymPowTwo K m ↦ MvPolynomial.eval ![(1 : K), 0] R.1) hU
  change MvPolynomial.eval ![(1 : K), 0]
      (matAdjSubst ((Int.castRingHom K).mapMatrix (lowerUnipotentSL2 L : _)) P.1) =
    MvPolynomial.eval ![(1 : K), 0] P.1 at hUeval
  rw [eval_matAdjSubst] at hUeval
  have hUeval' : MvPolynomial.eval ![(1 : K), -(L : K)] P.1 = MvPolynomial.eval ![(1 : K), 0] P.1
      := by
    simpa [lowerUnipotentSL2] using hUeval
  rw [hP_eval, hP_eval, zero_pow (Nat.ne_of_gt hm), mul_zero] at hUeval'
  have hLne : (-(L : K)) ^ m ≠ 0 :=
    pow_ne_zero m (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)))
  have hc0 : c = 0 := (mul_eq_zero.mp hUeval').resolve_right hLne
  apply (symPowTwoEquivFun K m).injective
  ext j
  change P.1.coeff (symPowTwoExp m j) = 0
  by_cases hjm : j.1 = m
  · have : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm
    rw [this]; exact hc0
  · exact hcoeff_lt j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.2) hjm)

/-- **Weight-2 Invariant Contrast**: at weight `k = 2` (`m = 0`), $\Gamma_1(L)$ acts trivially
on $\mathrm{Sym}^0(R^2) \cong R$, so $H^0(\Gamma_1(L), \mathrm{Sym}^0(R^2)) = \top$. -/
theorem symPowTwo_zero_gamma1_invariants_eq_top (L : ℕ) (R : Type*) [CommRing R] :
    symPowTwoGamma1Invariants L R 0 = ⊤ := by
  rw [eq_top_iff]
  intro P _ g _
  have hP := (symPowTwoEquivFun R 0).symm_apply_apply P
  apply Subtype.ext
  have h0 : P.1 = MvPolynomial.C (P.1.coeff (symPowTwoExp 0 0)) := by
    have hval := congrArg Subtype.val hP
    simpa [symPowTwoEquivFun, symPowTwoMonomial, symPowTwoExp, Fin.sum_univ_one,
      MvPolynomial.smul_eq_C_mul] using hval.symm
  change matAdjSubst ((Int.castRingHom R).mapMatrix (g : _)) P.1 = P.1
  rw [h0, matAdjSubst_C]

end SymmetricPowerRep

/-! ### 3. Deligne–Scholl First-Quadrant Leray Spectral Sequence and $E_2$-Degeneration -/

section LeraySpectralDegeneration

/-- Exact bidegree relation matching Mathlib's `ComplexShape.spectralSequenceNat ⟨r, 1 - r⟩` for
a first-quadrant cohomological spectral sequence differential `d_r : E_r^{p, q} → E_r^{p+r, q+1-r}`.
-/
theorem spectralSequenceNat_rel_leray_iff (r p q p' q' : ℕ) (hr : 1 ≤ r) :
    (ComplexShape.spectralSequenceNat ⟨(r : ℤ), 1 - (r : ℤ)⟩).Rel (p, q) (p', q') ↔
      p' = p + r ∧ r - 1 ≤ q ∧ q' = q + 1 - r := by
  rw [ComplexShape.spectralSequenceNat_rel_iff]
  constructor
  · rintro ⟨hp, hq⟩
    refine ⟨by omega, by omega, by omega⟩
  · rintro ⟨hp, hle, hq⟩
    refine ⟨by omega, by omega⟩

/-- A first-quadrant cohomological spectral sequence over `R` starting at the $E_2$-page, with
differentials $d_r^{p,q} : E_r^{p,q} \to E_r^{p+r, q+1-r}$ satisfying $d_r \circ d_r = 0$ and
page-transition identifications whenever incoming and outgoing differentials vanish. -/
structure FirstQuadSpectralSeq.{u, v} (R : Type u) [CommRing R] where
  /-- The `R`-module $E_r^{p,q}$ at page `r ≥ 2` and bidegree `(p, q)`. -/
  term : (r : ℕ) → 2 ≤ r → ℕ → ℕ → Type v
  /-- Additive commutative group structure on each page term. -/
  instAddCommGroup : ∀ r hr p q, AddCommGroup (term r hr p q)
  /-- `R`-module structure on each page term. -/
  instModule : ∀ r hr p q, @Module R (term r hr p q) _ (instAddCommGroup r hr p q).toAddCommMonoid
  /-- Outgoing differential $d_r^{p,q} : E_r^{p,q} \to E_r^{p+r, q+1-r}$ (for `r - 1 ≤ q`). -/
  diff : ∀ r hr p q, r - 1 ≤ q →
    @LinearMap R R _ _ (RingHom.id R) (term r hr p q) (term r hr (p + r) (q + 1 - r))
      (instAddCommGroup r hr p q).toAddCommMonoid
      (instAddCommGroup r hr (p + r) (q + 1 - r)).toAddCommMonoid
      (instModule r hr p q) (instModule r hr (p + r) (q + 1 - r))
  /-- Cohomological complex law $d_r \circ d_r = 0$. -/
  diff_comp_diff : ∀ r hr p q (hq1 : r - 1 ≤ q) (hq2 : r - 1 ≤ q + 1 - r),
    (diff r hr (p + r) (q + 1 - r) hq2).comp (diff r hr p q hq1) = 0
  /-- Page transition isomorphism $E_{r+1}^{p,q} \simeq_R E_r^{p,q}$ when incoming and outgoing
  differentials at `(p, q)` vanish. -/
  pageStepEquivOfZero : ∀ r hr p q,
    (∀ hq : r - 1 ≤ q, diff r hr p q hq = 0) →
    (∀ (p₀ q₀ : ℕ) (hq₀ : r - 1 ≤ q₀), p₀ + r = p → q₀ + 1 - r = q →
      diff r hr p₀ q₀ hq₀ = 0) →
    @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) _ _
      (term (r + 1) (Nat.le_succ_of_le hr) p q) (term r hr p q)
      (instAddCommGroup (r + 1) (Nat.le_succ_of_le hr) p q).toAddCommMonoid
      (instAddCommGroup r hr p q).toAddCommMonoid
      (instModule (r + 1) (Nat.le_succ_of_le hr) p q)
      (instModule r hr p q)

attribute [instance] FirstQuadSpectralSeq.instAddCommGroup FirstQuadSpectralSeq.instModule

/-- **Curve-Base Vanishing of Higher Differentials ($r \ge 3$)**: if the spectral sequence
vanishes for horizontal degree `p > 2` (smooth curve base $X$), then every differential `d_r`
for `r ≥ 3` is identically zero. -/
theorem diff_eq_zero_of_three_le_of_curveBase {R : Type*} [CommRing R]
    (E : FirstQuadSpectralSeq R)
    (hcurve : ∀ r hr p q, 2 < p → Subsingleton (E.term r hr p q))
    (r : ℕ) (hr3 : 3 ≤ r) (p q : ℕ) (hq : r - 1 ≤ q) :
    E.diff r (by omega) p q hq = 0 := by
  have _ : Subsingleton (E.term r (by omega) (p + r) (q + 1 - r)) :=
    hcurve r (by omega) (p + r) (q + 1 - r) (by omega)
  exact Subsingleton.elim _ _

/-- **Deligne's $[n]$-Multiplication $E_2$-Degeneration Criterion** (Deligne 1968, IHÉS 35):
if a commuting endomorphism $[n]$ ($n \ge 2$) acts on $E_r^{p,q}$ as scalar multiplication by
$n^q$ over a characteristic-`0` field `K`, then $d_r^{p,q} = 0$ for all `r ≥ 2` and all `(p, q)`.
-/
theorem deligne_e2_degeneration_of_weightScaling {K : Type*} [Field K] [CharZero K]
    (E : FirstQuadSpectralSeq K) (n : ℕ) (hn : 2 ≤ n) (r : ℕ) (hr : 2 ≤ r) (p q : ℕ)
    (hq : r - 1 ≤ q)
    (hcomm : ∀ x : E.term r hr p q,
      E.diff r hr p q hq (((n : K) ^ q) • x) =
        ((n : K) ^ (q + 1 - r)) • E.diff r hr p q hq x) :
    E.diff r hr p q hq = 0 := by
  ext x
  have h1 := hcomm x
  rw [map_smul] at h1
  have hsub : (((n : K) ^ q - (n : K) ^ (q + 1 - r)) • E.diff r hr p q hq x) = 0 := by
    rw [sub_smul, h1, sub_self]
  have hlt : q + 1 - r < q := by omega
  have hpow_ne : (n : K) ^ q - (n : K) ^ (q + 1 - r) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hnat : n ^ q = n ^ (q + 1 - r) := by exact_mod_cast heq
    have hlt_pow : n ^ (q + 1 - r) < n ^ q := Nat.pow_lt_pow_right (by omega) hlt
    omega
  exact (smul_eq_zero.mp hsub).resolve_left hpow_ne

/-- **Single-Row $E_2$-Degeneration Theorem** (Deligne–Scholl): if the $E_2$-page is concentrated
strictly on row `q = m` (`Subsingleton (E.term 2 _ p q)` for all `q ≠ m`), then EVERY
differential `d_r` (`r ≥ 2`) vanishes identically on every page. -/
theorem e2_degeneration_of_singleRow {R : Type*} [CommRing R]
    (E : FirstQuadSpectralSeq R) (m : ℕ)
    (hrow : ∀ p q, q ≠ m → Subsingleton (E.term 2 le_rfl p q)) :
    (∀ r hr p q, q ≠ m → Subsingleton (E.term r hr p q)) ∧
      (∀ r hr p q hq, E.diff r hr p q hq = 0) := by
  suffices h : ∀ d : ℕ,
      (∀ p q, q ≠ m → Subsingleton (E.term (d + 2) (by omega) p q)) ∧
      (∀ p q hq, E.diff (d + 2) (by omega) p q hq = 0) by
    refine ⟨fun r hr p q hq ↦ ?_, fun r hr p q hq ↦ ?_⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hr
      subst hk
      exact (h k).1 p q hq
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hr
      subst hk
      exact (h k).2 p q hq
  intro d
  induction d with
  | zero =>
    refine ⟨hrow, fun p q hq ↦ ?_⟩
    by_cases hqm : q = m
    · have hne : q + 1 - 2 ≠ m := by omega
      have _ := hrow (p + 2) (q + 1 - 2) hne
      exact Subsingleton.elim _ _
    · have _ := hrow p q hqm
      ext x
      rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  | succ d ih =>
    have hsub : ∀ p q, q ≠ m → Subsingleton (E.term (d + 3) (by omega) p q) := by
      intro p q hqm
      have e := E.pageStepEquivOfZero (d + 2) (by omega) p q
        (fun hq ↦ ih.2 p q hq) (fun p₀ q₀ hq₀ _ _ ↦ ih.2 p₀ q₀ hq₀)
      have _ := ih.1 p q hqm
      exact e.toEquiv.subsingleton
    refine ⟨hsub, fun p q hq ↦ ?_⟩
    by_cases hqm : q = m
    · have hne : q + 1 - (d + 3) ≠ m := by omega
      have _ := hsub (p + (d + 3)) (q + 1 - (d + 3)) hne
      exact Subsingleton.elim _ _
    · have _ := hsub p q hqm
      ext x
      rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]

/-- Canonical isomorphism $E_r^{p,q} \simeq_R E_2^{p,q}$ for all `r ≥ 2` on a single-row
degenerating Leray spectral sequence. -/
@[expose] def pageEquivE2OfSingleRow {R : Type*} [CommRing R]
    (E : FirstQuadSpectralSeq R) (m : ℕ)
    (hrow : ∀ p q, q ≠ m → Subsingleton (E.term 2 le_rfl p q)) :
    ∀ (r : ℕ) (hr : 2 ≤ r) (p q : ℕ), E.term r hr p q ≃ₗ[R] E.term 2 le_rfl p q := by
  have hdeg := (e2_degeneration_of_singleRow E m hrow).2
  have hrec : ∀ d : ℕ, ∀ (r : ℕ) (hr : 2 ≤ r), r - 2 = d →
      ∀ p q, E.term r hr p q ≃ₗ[R] E.term 2 le_rfl p q := by
    intro d
    induction d with
    | zero =>
      intro r hr h0 p q
      have hr2 : r = 2 := by omega
      subst hr2
      exact LinearEquiv.refl R _
    | succ d ih =>
      intro r hr hd p q
      cases r with
      | zero => omega
      | succ r' =>
        have hr' : 2 ≤ r' := by omega
        exact (E.pageStepEquivOfZero r' hr' p q
          (fun hq ↦ hdeg r' hr' p q hq)
          (fun p₀ q₀ hq₀ _ _ ↦ hdeg r' hr' p₀ q₀ hq₀)).trans (ih r' hr' (by omega) p q)
  exact fun r hr p q ↦ hrec (r - 2) r hr rfl p q

/-- Decreasing 3-step Leray abutment filtration $H = F^0 H \ge F^1 H \ge F^2 H \ge F^3 H = 0$
on total cohomology $H^n$ over a smooth curve base ($p \in \{0, 1, 2\}$), together with
identifications $\mathrm{gr}^p_F H \simeq_R E_\infty^{p, n - p}$. -/
structure LerayAbutmentFiltration (R : Type*) [CommRing R]
    (H : Type*) [AddCommGroup H] [Module R H]
    (EInf : Fin 3 → Type*)
    [∀ p, AddCommGroup (EInf p)] [∀ p, Module R (EInf p)] where
  /-- Decreasing filtration steps `fil 0 = ⊤ ≥ fil 1 ≥ fil 2 ≥ fil 3 = ⊥`. -/
  fil : Fin 4 → Submodule R H
  /-- Exhaustivity: `fil 0 = ⊤`. -/
  fil_zero : fil 0 = ⊤
  /-- Separatedness: `fil 3 = ⊥`. -/
  fil_three : fil 3 = ⊥
  /-- Antitone inclusion `fil (p + 1) ≤ fil p`. -/
  antitone : Antitone fil
  /-- Graded piece identification $F^p H / F^{p+1} H \simeq_R E_\infty^{p, n-p}$. -/
  grEquiv : ∀ p : Fin 3,
    (fil p.castSucc ⧸ Submodule.comap (fil p.castSucc).subtype (fil p.succ)) ≃ₗ[R] EInf p

/-- If `B ≤ A` and the relative quotient `A / B` is subsingleton, then `B = A`. -/
theorem submodule_eq_of_subsingleton_quot {R : Type*} [CommRing R]
    {H : Type*} [AddCommGroup H] [Module R H]
    {A B : Submodule R H} (hBA : B ≤ A)
    (hsub : Subsingleton (A ⧸ Submodule.comap A.subtype B)) : B = A := by
  apply le_antisymm hBA
  intro x hx
  have hq : Submodule.Quotient.mk (p := Submodule.comap A.subtype B) ⟨x, hx⟩ = 0 :=
    Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero (Submodule.comap A.subtype B)).mp hq

/-- **Scholl Leray Abutment Collapse Theorem** (Scholl 1990, Thm. 1.2.1): when the `p = 0` and
`p = 2` graded pieces of the Leray abutment vanish (automatically satisfied on
$\varepsilon_{k-2} H^{k-1}(W_{k-2}, R)$ since $q \ne k - 2$ at $p = 0, 2$), the filtration
collapses to `fil 1 = ⊤`, `fil 2 = ⊥`, yielding a canonical $R$-linear isomorphism
$H \simeq_R E_\infty^{1, k - 2}$. -/
@[expose] def schollLerayAbutmentIso {R : Type*} [CommRing R]
    {H : Type*} [AddCommGroup H] [Module R H]
    {EInf : Fin 3 → Type*} [∀ p, AddCommGroup (EInf p)] [∀ p, Module R (EInf p)]
    (F : LerayAbutmentFiltration R H EInf)
    (h0 : Subsingleton (EInf 0)) (h2 : Subsingleton (EInf 2)) :
    H ≃ₗ[R] EInf 1 :=
  have hsub0 : Subsingleton (F.fil 0 ⧸ Submodule.comap (F.fil 0).subtype (F.fil 1)) :=
    (F.grEquiv 0).toEquiv.subsingleton
  have hsub2 : Subsingleton (F.fil 2 ⧸ Submodule.comap (F.fil 2).subtype (F.fil 3)) :=
    (F.grEquiv 2).toEquiv.subsingleton
  have h1top : F.fil 1 = ⊤ :=
    (submodule_eq_of_subsingleton_quot (F.antitone (by decide)) hsub0).trans F.fil_zero
  have h2bot : F.fil 2 = ⊥ :=
    (submodule_eq_of_subsingleton_quot (F.antitone (by decide)) hsub2).symm.trans F.fil_three
  have hcomap_bot : Submodule.comap (F.fil 1).subtype (F.fil 2) = ⊥ := by
    rw [h2bot, Submodule.comap_bot, Submodule.ker_subtype]
  let eTop : H ≃ₗ[R] F.fil 1 :=
    (Submodule.topEquiv.symm).trans (LinearEquiv.ofEq ⊤ (F.fil 1) h1top.symm)
  let eQuot : F.fil 1 ≃ₗ[R] (F.fil 1 ⧸ Submodule.comap (F.fil 1).subtype (F.fil 2)) :=
    (Submodule.quotEquivOfEqBot _ hcomap_bot).symm
  (eTop.trans eQuot).trans (F.grEquiv 1)

/-- Explicit formula for `schollLerayAbutmentIso`: it factors through the quotient projection
`F.fil 1 → gr^1 F` followed by `F.grEquiv 1`. -/
theorem schollLerayAbutmentIso_apply {R : Type*} [CommRing R]
    {H : Type*} [AddCommGroup H] [Module R H]
    {EInf : Fin 3 → Type*} [∀ p, AddCommGroup (EInf p)] [∀ p, Module R (EInf p)]
    (F : LerayAbutmentFiltration R H EInf)
    (h0 : Subsingleton (EInf 0)) (h2 : Subsingleton (EInf 2))
    (x : H) (hx : x ∈ F.fil 1) :
    schollLerayAbutmentIso F h0 h2 x =
      F.grEquiv 1 (Submodule.Quotient.mk ⟨x, hx⟩) :=
  rfl

/-- **Hecke Equivariance of the Leray Abutment Isomorphism**: any filtration-preserving Hecke
correspondence `T` on $H$ intertwines under `schollLerayAbutmentIso` with its induced action
`T_gr` on the `p = 1` parabolic graded piece. -/
theorem schollLerayAbutmentIso_hecke_equivariant {R : Type*} [CommRing R]
    {H : Type*} [AddCommGroup H] [Module R H]
    {EInf : Fin 3 → Type*} [∀ p, AddCommGroup (EInf p)] [∀ p, Module R (EInf p)]
    (F : LerayAbutmentFiltration R H EInf)
    (h0 : Subsingleton (EInf 0)) (h2 : Subsingleton (EInf 2))
    (T : Module.End R H) (T_gr : Module.End R (EInf 1))
    (hT_fil : ∀ x ∈ F.fil 1, T x ∈ F.fil 1)
    (hT_gr : ∀ (x : H) (hx : x ∈ F.fil 1),
      F.grEquiv 1 (Submodule.Quotient.mk ⟨T x, hT_fil x hx⟩) =
        T_gr (F.grEquiv 1 (Submodule.Quotient.mk ⟨x, hx⟩)))
    (x : H) :
    schollLerayAbutmentIso F h0 h2 (T x) = T_gr (schollLerayAbutmentIso F h0 h2 x) := by
  have hsub0 : Subsingleton (F.fil 0 ⧸ Submodule.comap (F.fil 0).subtype (F.fil 1)) :=
    (F.grEquiv 0).toEquiv.subsingleton
  have h1top : F.fil 1 = ⊤ :=
    (submodule_eq_of_subsingleton_quot (F.antitone (by decide)) hsub0).trans F.fil_zero
  have hx : x ∈ F.fil 1 := h1top.symm ▸ Submodule.mem_top
  rw [schollLerayAbutmentIso_apply F h0 h2 (T x) (hT_fil x hx),
    schollLerayAbutmentIso_apply F h0 h2 x hx]
  exact hT_gr x hx

/-- **Outside-Degree Vanishing for $k \ge 3$**: when all three curve-base graded pieces vanish
(e.g. $H^n$ for $n \ne k - 1$ when $H^0 = H^2 = 0$ on $\mathrm{Sym}^{k-2}$), the abutment
cohomology module vanishes identically (`Subsingleton H`). -/
theorem scholl_leray_vanishing_outside_middle_degree {R : Type*} [CommRing R]
    {H : Type*} [AddCommGroup H] [Module R H]
    {EInf : Fin 3 → Type*} [∀ p, AddCommGroup (EInf p)] [∀ p, Module R (EInf p)]
    (F : LerayAbutmentFiltration R H EInf)
    (h0 : Subsingleton (EInf 0)) (h1 : Subsingleton (EInf 1)) (h2 : Subsingleton (EInf 2)) :
    Subsingleton H := by
  have _ := h1
  exact (schollLerayAbutmentIso F h0 h2).toEquiv.subsingleton

end LeraySpectralDegeneration

/-! ### 4. Concrete Kuga–Sato Leray Realization and Pure Weight-$(k - 1)$ Compatibility -/

section KugaSatoLerayRealization

/-- Concrete Kuga–Sato Leray $E_2$-term $E_2^{p,q} = H^p_{\mathrm{base}} \otimes_R R^q(\pi^m)_* R$
for a curve-base cohomology family `HBase : ℕ → Type*` and $m$-fold elliptic fiber $E^m$. -/
abbrev kugaSatoE2Term (m : ℕ) (R : Type*) [CommRing R]
    (HBase : ℕ → Type*) [∀ p, AddCommGroup (HBase p)] [∀ p, Module R (HBase p)]
    (p q : ℕ) : Type _ :=
  HBase p ⊗[R] fiberDegreeSubmodule m R q

/-- Induced Scholl projector $\mathrm{id} \otimes \varepsilon_m$ on $E_2^{p,q}$ of the Kuga–Sato
Leray spectral sequence. -/
@[expose] def kugaSatoE2SchollProj (m L : ℕ) [NeZero L] (R : Type*) [CommRing R]
    (HBase : ℕ → Type*) [∀ p, AddCommGroup (HBase p)] [∀ p, Module R (HBase p)]
    (u : Rˣ) (p q : ℕ) :
    Module.End R (kugaSatoE2Term m R HBase p q) :=
  LinearMap.lTensor (HBase p) (fiberDegreeSchollProj m L R u q)

/-- On every off-middle fiber degree `q ≠ m`, `kugaSatoE2SchollProj` vanishes identically. -/
theorem kugaSatoE2SchollProj_eq_zero_of_ne (m L : ℕ) [NeZero L] (R : Type*) [CommRing R]
    (HBase : ℕ → Type*) [∀ p, AddCommGroup (HBase p)] [∀ p, Module R (HBase p)]
    (u : Rˣ) (p : ℕ) {q : ℕ} (hq : q ≠ m) :
    kugaSatoE2SchollProj m L R HBase u p q = 0 := by
  unfold kugaSatoE2SchollProj
  rw [fiberDegreeSchollProj_eq_zero_of_ne m L R u hq, LinearMap.lTensor_zero]

/-- `kugaSatoE2SchollProj` is idempotent whenever `(u : R) = |SchollKugaGroup m L|`. -/
theorem kugaSatoE2SchollProj_idempotent (m L : ℕ) [NeZero L] (R : Type*) [CommRing R]
    (HBase : ℕ → Type*) [∀ p, AddCommGroup (HBase p)] [∀ p, Module R (HBase p)]
    (u : Rˣ) (hu : (u : R) = (Fintype.card (SchollKugaGroup m L) : R)) (p q : ℕ) :
    kugaSatoE2SchollProj m L R HBase u p q ∘ₗ kugaSatoE2SchollProj m L R HBase u p q =
      kugaSatoE2SchollProj m L R HBase u p q := by
  unfold kugaSatoE2SchollProj
  rw [← LinearMap.lTensor_comp, fiberDegreeSchollProj_idempotent m L R u hu q]

/-- **Concrete Scholl-Projected Leray $E_2$-Spectral Sequence**: the $\varepsilon_m$-isotypic
summand of the Kuga–Sato Leray spectral sequence has every page term given by
`LinearMap.range (kugaSatoE2SchollProj m L R HBase u p q)` and zero differentials for all `r ≥ 2`.
-/
@[expose] def kugaSatoSchollSpectralSeq (m L : ℕ) [NeZero L] (R : Type*) [CommRing R]
    (HBase : ℕ → Type*) [∀ p, AddCommGroup (HBase p)] [∀ p, Module R (HBase p)]
    (u : Rˣ) : FirstQuadSpectralSeq R where
  term _ _ p q := LinearMap.range (kugaSatoE2SchollProj m L R HBase u p q)
  instAddCommGroup _ _ _ _ := inferInstance
  instModule _ _ _ _ := inferInstance
  diff _ _ _ _ _ := 0
  diff_comp_diff _ _ _ _ _ _ := LinearMap.zero_comp _
  pageStepEquivOfZero _ _ _ _ _ _ := LinearEquiv.refl R _

/-- The $\varepsilon_m$-isotypic Kuga–Sato spectral sequence is concentrated strictly on row
`q = m` (`Subsingleton` for every `q ≠ m`). -/
theorem kugaSatoSchollSpectralSeq_subsingleton_of_ne (m L : ℕ) [NeZero L] (R : Type*) [CommRing R]
    (HBase : ℕ → Type*) [∀ p, AddCommGroup (HBase p)] [∀ p, Module R (HBase p)]
    (u : Rˣ) (p : ℕ) {q : ℕ} (hq : q ≠ m) :
    Subsingleton ((kugaSatoSchollSpectralSeq m L R HBase u).term 2 le_rfl p q) := by
  change Subsingleton (LinearMap.range (kugaSatoE2SchollProj m L R HBase u p q))
  rw [kugaSatoE2SchollProj_eq_zero_of_ne m L R HBase u p hq, LinearMap.range_zero]
  infer_instance

/-- **Symmetric-Power Isolation on the $(1, m)$ Kuga–Sato Leray Term**: over any field `K` with
`(u : K) = |SchollKugaGroup m L|`, the Scholl-projected $(1, k - 2)$ Leray term is canonically
isomorphic to $H^1_{\mathrm{base}} \otimes_K \mathrm{Sym}^{k-2}(K^2)$. -/
@[expose] def kugaSatoLeraySchollSymPowIso {K : Type*} [Field K] (m L : ℕ) [NeZero L]
    (HBase : ℕ → Type*) [∀ p, AddCommGroup (HBase p)] [∀ p, Module K (HBase p)]
    (u : Kˣ) (hu : (u : K) = (Fintype.card (SchollKugaGroup m L) : K)) :
    LinearMap.range (kugaSatoE2SchollProj m L K HBase u 1 m) ≃ₗ[K]
      (HBase 1 ⊗[K] SymPowTwo K m) := by
  let P : Module.End K (fiberDegreeSubmodule m K m) := fiberDegreeSchollProj m L K u m
  have hPid : P ∘ₗ P = P := fiberDegreeSchollProj_idempotent m L K u hu m
  let eFiber : LinearMap.range P ≃ₗ[K] SymPowTwo K m :=
    (rangeFiberDegreeSchollProjSelfEquiv m L K u hu).trans (symmH1EquivSymPowTwo m K)
  let rMap : HBase 1 ⊗[K] fiberDegreeSubmodule m K m →ₗ[K] HBase 1 ⊗[K] LinearMap.range P :=
    LinearMap.lTensor (HBase 1) (P.rangeRestrict)
  let iMap : HBase 1 ⊗[K] LinearMap.range P →ₗ[K] HBase 1 ⊗[K] fiberDegreeSubmodule m K m :=
    LinearMap.lTensor (HBase 1) (LinearMap.range P).subtype
  have hi_comp_r : iMap ∘ₗ rMap = kugaSatoE2SchollProj m L K HBase u 1 m := by
    dsimp only [iMap, rMap, kugaSatoE2SchollProj]
    rw [← LinearMap.lTensor_comp]
    rfl
  have hr_comp_i : rMap ∘ₗ iMap = LinearMap.id := by
    dsimp only [iMap, rMap]
    rw [← LinearMap.lTensor_comp]
    have hPR : P.rangeRestrict ∘ₗ (LinearMap.range P).subtype = LinearMap.id := by
      apply LinearMap.ext
      rintro ⟨_, ⟨v, rfl⟩⟩
      exact Subtype.ext (LinearMap.congr_fun hPid v)
    rw [hPR, LinearMap.lTensor_id]
  let eRange : LinearMap.range (kugaSatoE2SchollProj m L K HBase u 1 m) ≃ₗ[K]
      (HBase 1 ⊗[K] LinearMap.range P) :=
    LinearEquiv.ofLinearMap
      (rMap.comp (LinearMap.range _).subtype)
      (LinearMap.codRestrict (LinearMap.range (kugaSatoE2SchollProj m L K HBase u 1 m)) iMap
        fun z ↦ by
          refine ⟨iMap z, ?_⟩
          rw [← hi_comp_r, LinearMap.comp_apply]
          exact congrArg iMap (LinearMap.congr_fun hr_comp_i z))
      (by
        apply LinearMap.ext
        intro z
        exact LinearMap.congr_fun hr_comp_i z)
      (by
        apply LinearMap.ext
        rintro ⟨_, ⟨w, rfl⟩⟩
        apply Subtype.ext
        change iMap (rMap (kugaSatoE2SchollProj m L K HBase u 1 m w)) =
          kugaSatoE2SchollProj m L K HBase u 1 m w
        rw [← LinearMap.comp_apply, hi_comp_r, ← LinearMap.comp_apply,
          kugaSatoE2SchollProj_idempotent m L K HBase u hu 1 m])
  exact eRange.trans (LinearEquiv.lTensor (HBase 1) eFiber)

/-- **Pure Motivic Weight Additivity**: if Frobenius acts on the elliptic fiber $H^1(E)$ with
eigenvalues $\alpha, \beta$ (weight $1$, so $\alpha\beta = q$) and on base $H^1(X)$ with
eigenvalue $\gamma$ (weight $1$), then on the $(k - 2)$-fold Kuga–Sato $\mathrm{Sym}^{k-2}$-basis
vector $e_j$ ($0 \le j \le k - 2$), the fiber eigenvalue is $\alpha^{k-2-j}\beta^j$ and the product
of conjugate weights has total exponent $(k - 2) + 1 = k - 1$. -/
theorem kugaSato_pure_weight_additivity {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (c₀ α β c₂ : R) (j : Fin (k - 2 + 1)) :
    diagonalFiberEndo (k - 2) R c₀ α β c₂ (symmH1Basis (k - 2) R j).1 =
      (α ^ ((k - 2) - j.1) * β ^ j.1) • (symmH1Basis (k - 2) R j).1 ∧
    ((k - 2) - j.1) + j.1 + 1 = k - 1 := by
  refine ⟨diagonalFiberEndo_symmH1Basis (k - 2) R c₀ α β c₂ j, ?_⟩
  omega

/-- Closed `0`-binder fiber Betti and symmetric-power ground realization for weights `k = 2, 3, 4`
(`m = 0, 1, 2`) over `ℚ`. -/
theorem leray_fiber_betti_ground_k2_k3_k4 :
    Module.finrank ℚ (fiberDegreeSubmodule 0 ℚ 0) = 1 ∧
    Module.finrank ℚ (fiberDegreeSubmodule 1 ℚ 0) = 1 ∧
    Module.finrank ℚ (fiberDegreeSubmodule 1 ℚ 1) = 2 ∧
    Module.finrank ℚ (fiberDegreeSubmodule 1 ℚ 2) = 1 ∧
    Module.finrank ℚ (fiberDegreeSubmodule 2 ℚ 0) = 1 ∧
    Module.finrank ℚ (fiberDegreeSubmodule 2 ℚ 1) = 4 ∧
    Module.finrank ℚ (fiberDegreeSubmodule 2 ℚ 2) = 6 ∧
    Module.finrank ℚ (fiberDegreeSubmodule 2 ℚ 3) = 4 ∧
    Module.finrank ℚ (fiberDegreeSubmodule 2 ℚ 4) = 1 ∧
    Module.finrank ℚ (SymPowTwo ℚ 0) = 1 ∧
    Module.finrank ℚ (SymPowTwo ℚ 1) = 2 ∧
    Module.finrank ℚ (SymPowTwo ℚ 2) = 3 := by
  simp only [finrank_fiberDegreeSubmodule, finrank_symPowTwo]
  decide

/-- Closed `0`-binder weight-`2` vs higher-weight (`k = 3, 4`) $\Gamma_1(L)$-invariant contrast
over `ℚ` at levels `L = 7, 11, 16`. -/
theorem leray_gamma1_invariant_contrast_k2_vs_k3_k4 :
    symPowTwoGamma1Invariants 11 ℚ 0 = ⊤ ∧
    symPowTwoGamma1Invariants 16 ℚ 1 = ⊥ ∧
    symPowTwoGamma1Invariants 7 ℚ 2 = ⊥ :=
  ⟨symPowTwo_zero_gamma1_invariants_eq_top 11 ℚ,
    symPowTwo_gamma1_invariants_eq_bot (by decide) (by decide),
    symPowTwo_gamma1_invariants_eq_bot (by decide) (by decide)⟩

end KugaSatoLerayRealization

end PaperLib.NumberTheory.EulerSystems.Kato.SchollMotiveCohomology
