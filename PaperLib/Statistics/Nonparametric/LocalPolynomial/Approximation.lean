/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Statistics.Nonparametric.LocalPolynomial.WeightStability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Taylor

/-!
# Multivariate Local Polynomial Interpolation: Hölder Approximation Rates and Grid Complexity

Proves the multivariate local polynomial uniform approximation theorem on $[0, 1]^d$ for
$(\eta, L_2)$-Hölder smooth functions unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): Taylor approximation with Hölder remainder, the uniform
$O(h^\eta)$ error bound for compactly supported local polynomial kernels, and the grid-complexity
guarantee $m^d \le C (1 / \delta)^{d / \eta}$ achieving $\sup_{x \in [h, 1 - h]^d}
|\hat{\varphi}(x) - \varphi(x)| \le \delta$ uniformly across the Hölder class.

## Main definitions

* `Statistics.IsCubeHolderSmooth`: $(\eta, L_2)$-Hölder regularity class on $[0, 1]^d$ with
  $l = \lceil \eta \rceil - 1$ continuous derivatives and $\ell^1$-Hölder $l$-th order partials.
* `Statistics.HasLocalPolySupApprox`: uniform supremum-norm approximation predicate
  $\sup_{x \in [h, 1 - h]^d} |\hat{\varphi}(x) - \varphi(x)| \le \delta$.

## Main results

* `Statistics.isCubeHolderSmooth_def`, `Statistics.hasLocalPolySupApprox_def`: defining formulas
  for the Hölder class and uniform approximation predicates.
* `Statistics.exists_taylor_poly_remainder_le`: multivariate Taylor polynomial expansion around
  $x \in [h, 1 - h]^d$ with remainder bounded by $(L_2 / l!) \|y - x\|_1^\eta$.
* `Statistics.exists_localPolyApprox_error_le`: uniform $O(h^\eta)$ local polynomial error bound
  for any `IsLocalPolyKernel` whenever $m h \ge M_0$.
* `Statistics.exists_localPolyApprox_grid_bound`: main grid-complexity theorem — for any
  `IsLocalPolyKernel`, $d$, $\eta > 0$, $L_2 > 0$, and margin $h' > 0$, there exists $C > 0$
  such that for every $\delta \in (0, 1)$, some bandwidth $h \in (0, h']$ and grid parameter
  $m \ge 1$ with $m^d \le C (1 / \delta)^{d / \eta}$ achieve uniform error $\le \delta$
  simultaneously for every $(\eta, L_2)$-Hölder function on $[0, 1]^d$.
* `Statistics.isCubeHolderSmooth_const`, `Statistics.not_isUnit_localDesignMatrix_of_gap`:
  non-vacuity and bandwidth-threshold sharpness witnesses.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, New York, 2008,
  doi:10.1007/b13794, ISBN 978-0-387-79051-0.
* J. Fan and I. Gijbels, *Local Polynomial Modelling and its Applications*, Springer, 1994,
  doi:10.1007/978-1-4899-3150-4, ISBN 978-0-412-98321-4.
* A. Jadbabaie, A. Makur, and D. Shah, *Estimation of Skill Distributions*, IEEE Trans. Inform.
  Theory (2024), doi:10.1109/tit.2024.3411600, arXiv:2006.08189, Theorem 2.2.
-/

public section

noncomputable section

open Finset Matrix
open scoped BigOperators Pointwise Topology

namespace Statistics

/-! ### 1. Hölder Regularity Class and Uniform Approximation Predicate -/

/-- A function `φ : (Fin d → ℝ) → ℝ` belongs to the `(η, L₂)`-Hölder class on `[0, 1]^d`
(`l = ⌈η⌉₊ - 1`) if `0 < η`, `0 < L₂`, `φ` is `C^l` on `dataCube d = [0, 1]^d`, and every `l`-th
order coordinate partial derivative is `(η - l, L₂)`-Hölder continuous on `[0, 1]^d` with respect
to the `ℓ₁` norm. -/
def IsCubeHolderSmooth (d : ℕ) (η L₂ : ℝ) (φ : (Fin d → ℝ) → ℝ) : Prop :=
  0 < η ∧ 0 < L₂ ∧
    let l : ℕ := Nat.ceil η - 1
    ContDiffOn ℝ l φ (dataCube d) ∧
      ∀ (idx : Fin l → Fin d),
        ∀ y₁ ∈ dataCube d, ∀ y₂ ∈ dataCube d,
          |iteratedFDeriv ℝ l φ y₁ (fun m ↦ Pi.single (idx m) 1) -
            iteratedFDeriv ℝ l φ y₂ (fun m ↦ Pi.single (idx m) 1)| ≤
            L₂ * (∑ j : Fin d, |y₁ j - y₂ j|) ^ (η - (l : ℝ))

/-- Defining formula for `Statistics.IsCubeHolderSmooth`. -/
theorem isCubeHolderSmooth_def (d : ℕ) (η L₂ : ℝ) (φ : (Fin d → ℝ) → ℝ) :
    IsCubeHolderSmooth d η L₂ φ =
      (0 < η ∧ 0 < L₂ ∧
        let l : ℕ := Nat.ceil η - 1
        ContDiffOn ℝ l φ (dataCube d) ∧
          ∀ (idx : Fin l → Fin d),
            ∀ y₁ ∈ dataCube d, ∀ y₂ ∈ dataCube d,
              |iteratedFDeriv ℝ l φ y₁ (fun m ↦ Pi.single (idx m) 1) -
                iteratedFDeriv ℝ l φ y₂ (fun m ↦ Pi.single (idx m) 1)| ≤
                L₂ * (∑ j : Fin d, |y₁ j - y₂ j|) ^ (η - (l : ℝ))) := by
  rw [IsCubeHolderSmooth]

/-- Uniform supremum-norm approximation predicate
`∀ x ∈ [h, 1 - h]^d, |localPolyApprox K d l m h φ x - φ x| ≤ δ`. -/
def HasLocalPolySupApprox (K : ℝ → ℝ) (d l m : ℕ) (h : ℝ)
    (φ : (Fin d → ℝ) → ℝ) (δ : ℝ) : Prop :=
  ∀ x ∈ interiorDataCube d h, |localPolyApprox K d l m h φ x - φ x| ≤ δ

/-- Defining formula for `Statistics.HasLocalPolySupApprox`. -/
theorem hasLocalPolySupApprox_def (K : ℝ → ℝ) (d l m : ℕ) (h : ℝ)
    (φ : (Fin d → ℝ) → ℝ) (δ : ℝ) :
    HasLocalPolySupApprox K d l m h φ δ =
      ∀ x ∈ interiorDataCube d h, |localPolyApprox K d l m h φ x - φ x| ≤ δ := by
  rw [HasLocalPolySupApprox]

/-! ### 2. Multivariate Taylor Approximation with Hölder Remainder -/

private def openCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1

private lemma isOpen_openCube (d : ℕ) : IsOpen (openCube d) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

private lemma openCube_subset_dataCube (d : ℕ) : openCube d ⊆ dataCube d := by
  intro z hz
  rw [dataCube_def, Set.mem_Icc]
  refine ⟨fun j ↦ (hz j (Set.mem_univ j)).1.le, fun j ↦ (hz j (Set.mem_univ j)).2.le⟩

private lemma seg_mem_dataCube {d : ℕ} {x y : Fin d → ℝ} {t : ℝ}
    (hx : x ∈ dataCube d) (hy : y ∈ dataCube d) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    x + t • (y - x) ∈ dataCube d := by
  rw [dataCube_def, Set.mem_Icc] at hx hy ⊢
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have hxj : 0 ≤ x j := hx.1 j
    have hyj : 0 ≤ y j := hy.1 j
    have heq : (x + t • (y - x)) j = (1 - t) * x j + t * y j := by
      simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; ring
    rw [Pi.zero_apply, heq]
    nlinarith
  · have hxj : x j ≤ 1 := hx.2 j
    have hyj : y j ≤ 1 := hy.2 j
    have heq : (x + t • (y - x)) j = (1 - t) * x j + t * y j := by
      simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; ring
    rw [Pi.one_apply, heq]
    nlinarith

private lemma seg_mem_openCube {d : ℕ} {h t : ℝ} {x y : Fin d → ℝ}
    (hh : 0 < h) (hx : x ∈ interiorDataCube d h) (hy : y ∈ dataCube d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    x + t • (y - x) ∈ openCube d := by
  rw [interiorDataCube_def, Set.mem_Icc] at hx
  rw [dataCube_def, Set.mem_Icc] at hy
  intro j _
  have hxj0 : h ≤ x j := hx.1 j
  have hxj1 : x j ≤ 1 - h := hx.2 j
  have hyj0 : 0 ≤ y j := hy.1 j
  have hyj1 : y j ≤ 1 := hy.2 j
  have heq : (x + t • (y - x)) j = (1 - t) * x j + t * y j := by
    simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; ring
  rw [Set.mem_Ioo, heq]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma line_shift_contDiffOn {d l : ℕ} {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ l φ (dataCube d)) (x : Fin d → ℝ) :
    ContDiffOn ℝ l (fun z : Fin d → ℝ ↦ φ (x + z)) ((-x) +ᵥ openCube d) := by
  have hadd : ContDiffOn ℝ l (fun z : Fin d → ℝ ↦ x + z) ((-x) +ᵥ openCube d) :=
    (ContDiff.add contDiff_const contDiff_id : ContDiff ℝ l _).contDiffOn
  refine hφ.comp hadd fun z hz ↦ ?_
  rcases hz with ⟨w, hw, rfl⟩
  simp only [vadd_eq_add]
  rw [show x + (-x + w) = w by abel]
  exact openCube_subset_dataCube d hw

private lemma line_shift_mem {d : ℕ} {h t : ℝ} {x y : Fin d → ℝ} (hh : 0 < h)
    (hx : x ∈ interiorDataCube d h) (hy : y ∈ dataCube d) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (y - x) t ∈
      (-x) +ᵥ openCube d := by
  refine ⟨x + t • (y - x), seg_mem_openCube hh hx hy ht0 ht1, ?_⟩
  simp only [vadd_eq_add, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  change -x + (x + t • (y - x)) = t • (y - x)
  abel

private lemma iteratedDeriv_line_eq_interior {d l k : ℕ} {φ : (Fin d → ℝ) → ℝ} {h t : ℝ}
    {x y : Fin d → ℝ} (hh : 0 < h) (hφ : ContDiffOn ℝ l φ (dataCube d))
    (hx : x ∈ interiorDataCube d h) (hy : y ∈ dataCube d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hk : k ≤ l) :
    iteratedDeriv k (fun s : ℝ ↦ φ (x + s • (y - x))) t =
      iteratedFDeriv ℝ k φ (x + t • (y - x)) (fun _ ↦ y - x) := by
  set v : Fin d → ℝ := y - x
  set L : ℝ →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
  set f' : (Fin d → ℝ) → ℝ := fun z ↦ φ (x + z)
  set U : Set (Fin d → ℝ) := (-x) +ᵥ openCube d
  have hU_open : IsOpen U := (isOpen_openCube d).vadd (-x)
  have hf'_cd : ContDiffOn ℝ l f' U := line_shift_contDiffOn hφ x
  have hgt_mem : L t ∈ U := line_shift_mem hh hx hy ht0 ht1
  set V : Set ℝ := L ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage L.continuous
  have hcomp_eq : (fun s : ℝ ↦ φ (x + s • v)) = f' ∘ L := by
    ext s; rfl
  rw [iteratedDeriv_eq_iteratedFDeriv, hcomp_eq]
  rw [← iteratedFDerivWithin_of_isOpen k hV_open hgt_mem,
    L.iteratedFDerivWithin_comp_right hf'_cd hU_open.uniqueDiffOn hV_open.uniqueDiffOn
      hgt_mem (mod_cast hk),
    iteratedFDerivWithin_of_isOpen k hU_open hgt_mem]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hL1 : (fun _ : Fin k ↦ L 1) = fun _ : Fin k ↦ v := by
    funext _; simp [L]
  rw [hL1]
  have hshift := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := φ) k x (L t)
  simpa [f', L] using congrFun (congrArg DFunLike.coe hshift) (fun _ : Fin k ↦ v)

private lemma iteratedDeriv_line_eq {d l k : ℕ} {φ : (Fin d → ℝ) → ℝ} {h t : ℝ}
    {x y : Fin d → ℝ} (hh : 0 < h) (hφ : ContDiffOn ℝ l φ (dataCube d))
    (hx : x ∈ interiorDataCube d h) (hy : y ∈ dataCube d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hk : k ≤ l) :
    iteratedDerivWithin k (fun s : ℝ ↦ φ (x + s • (y - x))) (Set.Icc 0 1) t =
      iteratedFDeriv ℝ k φ (x + t • (y - x)) (fun _ ↦ y - x) := by
  set v : Fin d → ℝ := y - x
  set L : ℝ →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
  set f' : (Fin d → ℝ) → ℝ := fun z ↦ φ (x + z)
  set U : Set (Fin d → ℝ) := (-x) +ᵥ openCube d
  have hU_open : IsOpen U := (isOpen_openCube d).vadd (-x)
  have hf'_cd : ContDiffOn ℝ l f' U := line_shift_contDiffOn hφ x
  have hgt_mem : L t ∈ U := line_shift_mem hh hx hy ht0 ht1
  have hψ_at : ContDiffAt ℝ k (fun s : ℝ ↦ φ (x + s • v)) t := by
    have hf'_at : ContDiffAt ℝ k f' (L t) :=
      (hf'_cd.of_le (mod_cast hk)).contDiffAt (hU_open.mem_nhds hgt_mem)
    exact hf'_at.comp t L.contDiff.contDiffAt
  rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hψ_at ⟨ht0, ht1.le⟩]
  exact iteratedDeriv_line_eq_interior hh hφ hx hy ht0 ht1 hk

private lemma continuousMultilinear_apply_const_eq_sum {d k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) ℝ) (v : Fin d → ℝ) :
    T (fun _ : Fin k ↦ v) =
      ∑ idx : Fin k → Fin d, (∏ m : Fin k, v (idx m)) * T (fun m ↦ Pi.single (idx m) 1) := by
  have hv_sum : v = ∑ j : Fin d, v j • (Pi.single j (1 : ℝ) : Fin d → ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv_sum]
  rw [ContinuousMultilinearMap.map_sum_finset]
  have hpi : (Fintype.piFinset fun _ : Fin k ↦ (univ : Finset (Fin d))) = univ := by
    ext idx; simp
  rw [hpi]
  refine sum_congr rfl fun idx _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

private def idxCount {d k : ℕ} (idx : Fin k → Fin d) : Fin d → ℕ :=
  fun j ↦ (univ.filter fun m : Fin k ↦ idx m = j).card

private lemma multiIndexDeg_idxCount {d k : ℕ} (idx : Fin k → Fin d) :
    multiIndexDeg (idxCount idx) = k := by
  rw [multiIndexDeg_def]
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k)))
    (t := (univ : Finset (Fin d))) (f := idx) (fun _ _ ↦ mem_univ _)
  simpa only [idxCount, card_univ, Fintype.card_fin] using h.symm

private lemma prod_eq_monomialTerm_idxCount {d k : ℕ} (v : Fin d → ℝ) (idx : Fin k → Fin d) :
    ∏ m : Fin k, v (idx m) = monomialTerm v (idxCount idx) := by
  rw [monomialTerm_def]
  have h := Finset.prod_fiberwise_of_maps_to (s := (univ : Finset (Fin k)))
    (t := (univ : Finset (Fin d))) (g := idx) (f := fun m : Fin k ↦ v (idx m))
    (fun _ _ ↦ mem_univ _)
  rw [← h]
  refine prod_congr rfl fun j _ ↦ ?_
  have hcongr : ∏ m ∈ univ.filter (fun m : Fin k ↦ idx m = j), v (idx m) =
      ∏ _m ∈ univ.filter (fun m : Fin k ↦ idx m = j), v j :=
    prod_congr rfl fun m hm ↦ by rw [(mem_filter.1 hm).2]
  rw [hcongr, prod_const, idxCount]

private lemma sum_prod_abs_eq_pow {d k : ℕ} (v : Fin d → ℝ) :
    ∑ idx : Fin k → Fin d, ∏ m : Fin k, |v (idx m)| = (∑ j : Fin d, |v j|) ^ k := by
  have h := (Fintype.prod_sum (fun (_ : Fin k) (j : Fin d) ↦ |v j|)).symm
  simpa [prod_const, card_univ, Fintype.card_fin] using h

private def taylorPolyCoeff {d : ℕ} (l : ℕ) (h : ℝ) (φ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (s : multiIndexSet d l) : ℝ :=
  ((multiIndexDeg s.1).factorial : ℝ)⁻¹ * h ^ (multiIndexDeg s.1) * (multiIndexFact s.1 : ℝ) *
    ∑ idx : Fin (multiIndexDeg s.1) → Fin d,
      if idxCount idx = s.1 then
        iteratedFDeriv ℝ (multiIndexDeg s.1) φ x (fun m ↦ Pi.single (idx m) 1)
      else 0

private lemma taylorPoly_eq_sum_iteratedFDeriv {d : ℕ} (l : ℕ) {h : ℝ} (hh : h ≠ 0)
    (φ : (Fin d → ℝ) → ℝ) (x y : Fin d → ℝ) :
    ∑ s : multiIndexSet d l,
        taylorPolyCoeff l h φ x s * polyBasisVec d l (fun j ↦ (y j - x j) / h) s =
      ∑ k ∈ range (l + 1), (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k φ x (fun _ ↦ y - x) := by
  have hterm_s : ∀ s : multiIndexSet d l,
      taylorPolyCoeff l h φ x s * polyBasisVec d l (fun j ↦ (y j - x j) / h) s =
        ((multiIndexDeg s.1).factorial : ℝ)⁻¹ *
          ∑ idx : Fin (multiIndexDeg s.1) → Fin d,
            if idxCount idx = s.1 then
              (∏ m : Fin (multiIndexDeg s.1), (y - x) (idx m)) *
                iteratedFDeriv ℝ (multiIndexDeg s.1) φ x (fun m ↦ Pi.single (idx m) 1)
            else 0 := by
    intro s
    have hfac0 : (multiIndexFact s.1 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one
        (one_le_multiIndexFact s.1)))
    have hmon : h ^ (multiIndexDeg s.1) *
        monomialTerm (fun j ↦ (y j - x j) / h) s.1 = monomialTerm (y - x) s.1 := by
      rw [multiIndexDeg_def, monomialTerm_def, monomialTerm_def, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hh)]
      rfl
    dsimp only [taylorPolyCoeff]
    rw [polyBasisVec_def]
    have hmul_cancel :
        (((multiIndexDeg s.1).factorial : ℝ)⁻¹ * h ^ (multiIndexDeg s.1) *
            (multiIndexFact s.1 : ℝ) *
            ∑ idx : Fin (multiIndexDeg s.1) → Fin d,
              if idxCount idx = s.1 then
                iteratedFDeriv ℝ (multiIndexDeg s.1) φ x (fun m ↦ Pi.single (idx m) 1)
              else 0) *
            (monomialTerm (fun j ↦ (y j - x j) / h) s.1 / (multiIndexFact s.1 : ℝ)) =
          ((multiIndexDeg s.1).factorial : ℝ)⁻¹ *
            ((∑ idx : Fin (multiIndexDeg s.1) → Fin d,
              if idxCount idx = s.1 then
                iteratedFDeriv ℝ (multiIndexDeg s.1) φ x (fun m ↦ Pi.single (idx m) 1)
              else 0) * monomialTerm (y - x) s.1) := by
      calc
        (((multiIndexDeg s.1).factorial : ℝ)⁻¹ * h ^ (multiIndexDeg s.1) *
              (multiIndexFact s.1 : ℝ) *
              ∑ idx : Fin (multiIndexDeg s.1) → Fin d,
                if idxCount idx = s.1 then
                  iteratedFDeriv ℝ (multiIndexDeg s.1) φ x (fun m ↦ Pi.single (idx m) 1)
                else 0) *
              (monomialTerm (fun j ↦ (y j - x j) / h) s.1 / (multiIndexFact s.1 : ℝ)) =
            ((multiIndexDeg s.1).factorial : ℝ)⁻¹ *
              ((∑ idx : Fin (multiIndexDeg s.1) → Fin d,
                if idxCount idx = s.1 then
                  iteratedFDeriv ℝ (multiIndexDeg s.1) φ x (fun m ↦ Pi.single (idx m) 1)
                else 0) *
                (h ^ (multiIndexDeg s.1) * monomialTerm (fun j ↦ (y j - x j) / h) s.1)) *
              ((multiIndexFact s.1 : ℝ) / (multiIndexFact s.1 : ℝ)) := by ring
        _ = ((multiIndexDeg s.1).factorial : ℝ)⁻¹ *
              ((∑ idx : Fin (multiIndexDeg s.1) → Fin d,
                if idxCount idx = s.1 then
                  iteratedFDeriv ℝ (multiIndexDeg s.1) φ x (fun m ↦ Pi.single (idx m) 1)
                else 0) * monomialTerm (y - x) s.1) := by
              rw [hmon, div_self hfac0, mul_one]
    rw [hmul_cancel, Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun idx _ ↦ ?_
    split_ifs with hidx
    · rw [prod_eq_monomialTerm_idxCount, hidx, mul_comm]
    · simp
  simp_rw [hterm_s]
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (multiIndexSet d l)))
    (t := range (l + 1)) (g := fun s : multiIndexSet d l ↦ multiIndexDeg s.1)
    (f := fun s : multiIndexSet d l ↦
      ((multiIndexDeg s.1).factorial : ℝ)⁻¹ *
        ∑ idx : Fin (multiIndexDeg s.1) → Fin d,
          if idxCount idx = s.1 then
            (∏ m : Fin (multiIndexDeg s.1), (y - x) (idx m)) *
              iteratedFDeriv ℝ (multiIndexDeg s.1) φ x (fun m ↦ Pi.single (idx m) 1)
          else 0)
    (fun s _ ↦ Finset.mem_range.2 (Nat.lt_succ_iff.2 (mem_multiIndexSet_iff.1 s.2)))
  rw [← hfiber]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkl : k ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [continuousMultilinear_apply_const_eq_sum]
  have hcongr_k :
      ∑ s ∈ univ.filter (fun s : multiIndexSet d l ↦ multiIndexDeg s.1 = k),
        ((multiIndexDeg s.1).factorial : ℝ)⁻¹ *
          ∑ idx : Fin (multiIndexDeg s.1) → Fin d,
            (if idxCount idx = s.1 then
              (∏ m : Fin (multiIndexDeg s.1), (y - x) (idx m)) *
                iteratedFDeriv ℝ (multiIndexDeg s.1) φ x (fun m ↦ Pi.single (idx m) 1)
            else 0) =
      ∑ s ∈ univ.filter (fun s : multiIndexSet d l ↦ multiIndexDeg s.1 = k),
        (k.factorial : ℝ)⁻¹ *
          ∑ idx : Fin k → Fin d,
            (if idxCount idx = s.1 then
              (∏ m : Fin k, (y - x) (idx m)) *
                iteratedFDeriv ℝ k φ x (fun m ↦ Pi.single (idx m) 1)
            else 0) := by
    refine sum_congr rfl fun s hs ↦ ?_
    have hdeg : multiIndexDeg s.1 = k := (mem_filter.1 hs).2
    subst hdeg
    rfl
  rw [hcongr_k, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine sum_congr rfl fun idx _ ↦ ?_
  have hmem : idxCount idx ∈ multiIndexSet d l := by
    rw [mem_multiIndexSet_iff, multiIndexDeg_idxCount]
    exact hkl
  set s_idx : multiIndexSet d l := ⟨idxCount idx, hmem⟩
  rw [Finset.sum_eq_single s_idx]
  · simp [s_idx]
  · intro s _ hs_ne
    have hne : idxCount idx ≠ s.1 := fun h ↦ hs_ne (Subtype.ext h.symm)
    simp [hne]
  · intro hnot
    exfalso
    apply hnot
    exact mem_filter.2 ⟨mem_univ _, multiIndexDeg_idxCount idx⟩

private lemma taylorPoly_eval_zero {d : ℕ} (l : ℕ) {h : ℝ} (hh : h ≠ 0)
    (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    (∑ s : multiIndexSet d l, taylorPolyCoeff l h φ x s * polyBasisVec d l 0 s) = φ x := by
  have hx_eval := taylorPoly_eq_sum_iteratedFDeriv l hh φ x x
  have h0_eq : (fun j : Fin d ↦ (x j - x j) / h) = 0 := by
    funext j; simp
  rw [h0_eq, sub_self] at hx_eval
  rw [hx_eval, Finset.sum_eq_single 0]
  · simp [iteratedFDeriv_zero_apply]
  · intro k _ hk0
    rw [continuousMultilinear_apply_const_eq_sum]
    simp [hk0]
  · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos l)) h0

private lemma taylor_remainder_bound_succ {d l' : ℕ} {η L₂ h : ℝ} {φ : (Fin d → ℝ) → ℝ}
    (hη : 0 < η) (hL₂ : 0 < L₂) (hh : 0 < h) (hl_lt_η : ((l' + 1 : ℕ) : ℝ) < η)
    (hcd : ContDiffOn ℝ (l' + 1 : ℕ) φ (dataCube d))
    (hhold : ∀ (idx : Fin (l' + 1) → Fin d),
      ∀ y₁ ∈ dataCube d, ∀ y₂ ∈ dataCube d,
        |iteratedFDeriv ℝ (l' + 1) φ y₁ (fun m ↦ Pi.single (idx m) 1) -
          iteratedFDeriv ℝ (l' + 1) φ y₂ (fun m ↦ Pi.single (idx m) 1)| ≤
          L₂ * (∑ j : Fin d, |y₁ j - y₂ j|) ^ (η - ((l' + 1 : ℕ) : ℝ)))
    {x y : Fin d → ℝ} (hx : x ∈ interiorDataCube d h) (hy : y ∈ dataCube d) :
    |φ y - ∑ k ∈ range (l' + 1 + 1),
        (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k φ x (fun _ ↦ y - x)| ≤
      (L₂ / ((l' + 1).factorial : ℝ)) * (∑ j : Fin d, |y j - x j|) ^ η := by
  -- Step 1: Apply 1D Lagrange Taylor remainder along the segment γ(t) = x + t • (y - x).
  set ψ : ℝ → ℝ := fun t ↦ φ (x + t • (y - x))
  have hγ_cd : ContDiffOn ℝ (l' + 1 : ℕ) (fun t : ℝ ↦ x + t • (y - x)) (Set.Icc 0 1) :=
    (ContDiff.add contDiff_const (ContDiff.smul contDiff_id contDiff_const) :
      ContDiff ℝ (l' + 1 : ℕ) _).contDiffOn
  have hψ_cd : ContDiffOn ℝ (l' + 1 : ℕ) ψ (Set.Icc 0 1) :=
    hcd.comp hγ_cd fun t ht ↦ seg_mem_dataCube (interiorDataCube_subset_dataCube d hh.le hx)
      hy ht.1 ht.2
  have hψ_uIcc : ContDiffOn ℝ (l' + 1 : ℕ) ψ (Set.uIcc 0 1) := by
    rwa [Set.uIcc_of_le zero_le_one]
  obtain ⟨ξ, hξ_uoo, hlag⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := ψ) (x := 1) (x₀ := 0) (n := l')
      zero_ne_one hψ_uIcc
  rw [Set.uIoo_of_lt zero_lt_one] at hξ_uoo
  rw [Set.uIcc_of_le zero_le_one] at hlag
  have hψ1 : ψ 1 = φ y := by
    dsimp only [ψ]; simp [add_sub_cancel]
  have htay_eq : taylorWithinEval ψ l' (Set.Icc 0 1) 0 1 =
      ∑ k ∈ range (l' + 1), (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k φ x (fun _ ↦ y - x) := by
    rw [taylor_within_apply]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkl : k ≤ l' + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    rw [sub_zero, one_pow, mul_one, smul_eq_mul,
      iteratedDeriv_line_eq hh hcd hx hy le_rfl zero_lt_one hkl]
    simp
  have hder_ξ : iteratedDeriv (l' + 1) ψ ξ =
      iteratedFDeriv ℝ (l' + 1) φ (x + ξ • (y - x)) (fun _ ↦ y - x) :=
    iteratedDeriv_line_eq_interior (k := l' + 1) hh hcd hx hy hξ_uoo.1.le hξ_uoo.2 le_rfl
  rw [hψ1, htay_eq, hder_ξ, sub_zero, one_pow, mul_one] at hlag
  -- Step 2: Subtract the (l' + 1)-th Taylor term and expand multilinear derivatives in basis.
  have hrem_eq :
      φ y - ∑ k ∈ range (l' + 1 + 1), (k.factorial : ℝ)⁻¹ *
          iteratedFDeriv ℝ k φ x (fun _ ↦ y - x) =
        (((l' + 1).factorial : ℝ))⁻¹ *
          (iteratedFDeriv ℝ (l' + 1) φ (x + ξ • (y - x)) (fun _ ↦ y - x) -
            iteratedFDeriv ℝ (l' + 1) φ x (fun _ ↦ y - x)) := by
    rw [Finset.sum_range_succ, ← sub_sub, hlag]
    ring
  rw [hrem_eq, abs_mul, abs_of_pos (inv_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))),
    continuousMultilinear_apply_const_eq_sum, continuousMultilinear_apply_const_eq_sum,
    ← sum_sub_distrib]
  -- Step 3: Bound each coordinate partial increment via Hölder continuity on [0, 1]^d.
  have hξ_cube : x + ξ • (y - x) ∈ dataCube d :=
    seg_mem_dataCube (interiorDataCube_subset_dataCube d hh.le hx) hy hξ_uoo.1.le hξ_uoo.2.le
  have hx_cube : x ∈ dataCube d := interiorDataCube_subset_dataCube d hh.le hx
  have hdist_ξ : ∑ j : Fin d, |(x + ξ • (y - x)) j - x j| ≤ ∑ j : Fin d, |y j - x j| := by
    refine sum_le_sum fun j _ ↦ ?_
    have heq : (x + ξ • (y - x)) j - x j = ξ * (y j - x j) := by
      simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    rw [heq, abs_mul, abs_of_pos hξ_uoo.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hξ_uoo.2.le
  have hη_sub_pos : 0 < η - ((l' + 1 : ℕ) : ℝ) := sub_pos.2 hl_lt_η
  have hterm_le : ∀ idx : Fin (l' + 1) → Fin d,
      |(∏ m : Fin (l' + 1), (y - x) (idx m)) *
          iteratedFDeriv ℝ (l' + 1) φ (x + ξ • (y - x)) (fun m ↦ Pi.single (idx m) 1) -
        (∏ m : Fin (l' + 1), (y - x) (idx m)) *
          iteratedFDeriv ℝ (l' + 1) φ x (fun m ↦ Pi.single (idx m) 1)| ≤
        (∏ m : Fin (l' + 1), |y (idx m) - x (idx m)|) *
          (L₂ * (∑ j : Fin d, |y j - x j|) ^ (η - ((l' + 1 : ℕ) : ℝ))) := by
    intro idx
    rw [← mul_sub, abs_mul, Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun m _ ↦ abs_nonneg _)
    exact (hhold idx (x + ξ • (y - x)) hξ_cube x hx_cube).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sum_nonneg fun j _ ↦ abs_nonneg _) hdist_ξ hη_sub_pos.le) hL₂.le)
  have hsum_bound :
      |∑ idx : Fin (l' + 1) → Fin d,
        ((∏ m : Fin (l' + 1), (y - x) (idx m)) *
            iteratedFDeriv ℝ (l' + 1) φ (x + ξ • (y - x)) (fun m ↦ Pi.single (idx m) 1) -
          (∏ m : Fin (l' + 1), (y - x) (idx m)) *
            iteratedFDeriv ℝ (l' + 1) φ x (fun m ↦ Pi.single (idx m) 1))| ≤
        L₂ * (∑ j : Fin d, |y j - x j|) ^ η := by
    calc
      |∑ idx, _| ≤ ∑ idx : Fin (l' + 1) → Fin d,
          |(∏ m : Fin (l' + 1), (y - x) (idx m)) *
              iteratedFDeriv ℝ (l' + 1) φ (x + ξ • (y - x)) (fun m ↦ Pi.single (idx m) 1) -
            (∏ m : Fin (l' + 1), (y - x) (idx m)) *
              iteratedFDeriv ℝ (l' + 1) φ x (fun m ↦ Pi.single (idx m) 1)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ idx : Fin (l' + 1) → Fin d,
          (∏ m : Fin (l' + 1), |y (idx m) - x (idx m)|) *
            (L₂ * (∑ j : Fin d, |y j - x j|) ^ (η - ((l' + 1 : ℕ) : ℝ))) :=
        sum_le_sum fun idx _ ↦ hterm_le idx
      _ = (∑ idx : Fin (l' + 1) → Fin d, ∏ m : Fin (l' + 1), |y (idx m) - x (idx m)|) *
            (L₂ * (∑ j : Fin d, |y j - x j|) ^ (η - ((l' + 1 : ℕ) : ℝ))) := by
        rw [← Finset.sum_mul]
      _ = (∑ j : Fin d, |y j - x j|) ^ (l' + 1) *
            (L₂ * (∑ j : Fin d, |y j - x j|) ^ (η - ((l' + 1 : ℕ) : ℝ))) := by
        rw [show (fun idx : Fin (l' + 1) → Fin d ↦ ∏ m : Fin (l' + 1), |y (idx m) - x (idx m)|) =
          (fun idx : Fin (l' + 1) → Fin d ↦ ∏ m : Fin (l' + 1), |(y - x) (idx m)|) from rfl,
          sum_prod_abs_eq_pow]
        rfl
      _ = L₂ * (∑ j : Fin d, |y j - x j|) ^ η := by
        set D : ℝ := ∑ j : Fin d, |y j - x j|
        have hD_nn : 0 ≤ D := sum_nonneg fun j _ ↦ abs_nonneg _
        rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
        · rw [← hD0, zero_pow (Nat.succ_ne_zero l'), zero_mul, Real.zero_rpow hη.ne', mul_zero]
        · rw [mul_left_comm, ← Real.rpow_natCast D (l' + 1), ← Real.rpow_add hD_pos,
            add_sub_cancel]
  have hmul := mul_le_mul_of_nonneg_left hsum_bound
    (inv_nonneg.2 (Nat.cast_nonneg (l' + 1).factorial))
  have hrhs : (((l' + 1).factorial : ℝ))⁻¹ * (L₂ * (∑ j : Fin d, |y j - x j|) ^ η) =
      L₂ / ((l' + 1).factorial : ℝ) * (∑ j : Fin d, |y j - x j|) ^ η := by ring
  exact hmul.trans_eq hrhs

/-- **Multivariate Taylor approximation with $(\eta, L_2)$-Hölder remainder:** for any `φ`
satisfying `IsCubeHolderSmooth d η L₂ φ`, `h > 0`, and `x ∈ [h, 1 - h]^d`, there exist local
polynomial coefficients `c : multiIndexSet d (⌈η⌉₊ - 1) → ℝ` with `∑ s, c s * U(0)_s = φ x` such
that for every `y ∈ [0, 1]^d`,
`|φ y - ∑ s, c s * U((y - x)/h)_s| ≤ (L₂ / l!) * (∑ j, |y j - x j|) ^ η`. -/
theorem exists_taylor_poly_remainder_le {d : ℕ} {η L₂ h : ℝ} {φ : (Fin d → ℝ) → ℝ}
    (hφ : IsCubeHolderSmooth d η L₂ φ) (hh : 0 < h) {x : Fin d → ℝ}
    (hx : x ∈ interiorDataCube d h) :
    let l : ℕ := Nat.ceil η - 1
    ∃ c : multiIndexSet d l → ℝ,
      (∑ s : multiIndexSet d l, c s * polyBasisVec d l 0 s) = φ x ∧
      ∀ y ∈ dataCube d,
        |φ y - ∑ s : multiIndexSet d l, c s * polyBasisVec d l (fun j ↦ (y j - x j) / h) s| ≤
          (L₂ / (l.factorial : ℝ)) * (∑ j : Fin d, |y j - x j|) ^ η := by
  obtain ⟨hη, hL₂, hcd, hhold⟩ := (isCubeHolderSmooth_def d η L₂ φ).mp hφ
  set l : ℕ := Nat.ceil η - 1
  have hceil_pos : 1 ≤ Nat.ceil η := Nat.ceil_pos.2 hη
  have hl_lt_η : (l : ℝ) < η := Nat.lt_ceil.1 (by dsimp only [l]; omega)
  refine ⟨taylorPolyCoeff l h φ x, taylorPoly_eval_zero l hh.ne' φ x, fun y hy ↦ ?_⟩
  rw [taylorPoly_eq_sum_iteratedFDeriv l hh.ne' φ x y]
  cases hl : l with
  | zero =>
    have h0_eq : ∑ k ∈ range 1, (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k φ x (fun _ ↦ y - x) =
        φ x := by
      simp [iteratedFDeriv_zero_apply]
    rw [h0_eq, Nat.factorial_zero, Nat.cast_one, div_one]
    have hx_cube : x ∈ dataCube d := interiorDataCube_subset_dataCube d hh.le hx
    have h0_hold := hhold (fun m ↦ Fin.elim0 (hl ▸ m)) y hy x hx_cube
    have hcast : η - (l : ℝ) = η := by rw [hl, Nat.cast_zero, sub_zero]
    rw [hcast] at h0_hold
    have h0_eval : ∀ z : Fin d → ℝ,
        iteratedFDeriv ℝ l φ z (fun m ↦ Pi.single (Fin.elim0 (hl ▸ m)) 1) = φ z := by
      intro z
      revert hl
      generalize l = l0
      rintro rfl
      simp [iteratedFDeriv_zero_apply]
    rw [h0_eval y, h0_eval x] at h0_hold
    exact h0_hold
  | succ l' =>
    have hcd' : ContDiffOn ℝ (l' + 1 : ℕ) φ (dataCube d) := by rwa [← hl]
    have hhold' : ∀ (idx : Fin (l' + 1) → Fin d),
        ∀ y₁ ∈ dataCube d, ∀ y₂ ∈ dataCube d,
          |iteratedFDeriv ℝ (l' + 1) φ y₁ (fun m ↦ Pi.single (idx m) 1) -
            iteratedFDeriv ℝ (l' + 1) φ y₂ (fun m ↦ Pi.single (idx m) 1)| ≤
            L₂ * (∑ j : Fin d, |y₁ j - y₂ j|) ^ (η - ((l' + 1 : ℕ) : ℝ)) := by
      intro idx y₁ hy₁ y₂ hy₂
      have := hhold
      revert this
      rw [hl]
      intro hhold''
      exact hhold'' idx y₁ hy₁ y₂ hy₂
    exact taylor_remainder_bound_succ hη hL₂ hh (by rwa [← hl]) hcd' hhold' hx hy

/-! ### 3. Uniform Error Rate and Grid-Complexity Theorem -/

/-- **Uniform $O(h^\eta)$ local polynomial approximation rate:** for any kernel `K` satisfying
`IsLocalPolyKernel K Kmin Kmax Δ`, dimension `d`, and Hölder parameters `η > 0`, `L₂ > 0`, there
exist positive constants `M₀ > 0` and `A > 0` (independent of `φ`, `h`, `m`) such that for every
`1 ≤ m`, `0 < h` with `M₀ ≤ m * h`, and every `φ` satisfying `IsCubeHolderSmooth d η L₂ φ`,
`HasLocalPolySupApprox K d (⌈η⌉₊ - 1) m h φ (A * h ^ η)`. -/
theorem exists_localPolyApprox_error_le {K : ℝ → ℝ} {Kmin Kmax Δ : ℝ}
    (hK : IsLocalPolyKernel K Kmin Kmax Δ) (d : ℕ) {η L₂ : ℝ} (hη : 0 < η) (hL₂ : 0 < L₂) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∃ A : ℝ, 0 < A ∧ ∀ (m : ℕ) (h : ℝ),
      1 ≤ m → 0 < h → M₀ ≤ (m : ℝ) * h →
        ∀ φ : (Fin d → ℝ) → ℝ, IsCubeHolderSmooth d η L₂ φ →
          HasLocalPolySupApprox K d (Nat.ceil η - 1) m h φ (A * h ^ η) := by
  set l : ℕ := Nat.ceil η - 1
  obtain ⟨_, _, _, _, _, _, hKsupp, _⟩ := (isLocalPolyKernel_def K Kmin Kmax Δ).mp hK
  obtain ⟨M₀, hM₀_pos, _, _, Cw, hCw_pos, hstab⟩ :=
    exists_localDesignMatrix_coercive_and_weight_l1_le hK d l
  set A : ℝ := (L₂ / (l.factorial : ℝ)) * (((d : ℝ) + 1) ^ η) * Cw
  have hA_pos : 0 < A := by positivity
  refine ⟨M₀, hM₀_pos, A, hA_pos, fun m h hm hh hmh φ hφ x hx ↦ ?_⟩
  obtain ⟨_, hdet, hl1⟩ := hstab m h x hm hh hmh hx
  obtain ⟨c, hc0, hrem⟩ := exists_taylor_poly_remainder_le hφ hh hx
  set P : (Fin d → ℝ) → ℝ := fun y ↦
    ∑ s : multiIndexSet d l, c s * polyBasisVec d l (fun j ↦ (y j - x j) / h) s
  have hP_repro : localPolyApprox K d l m h P x = φ x := by
    rw [localPolyApprox_poly_eq hdet c, hc0]
  have hdiff_eq : localPolyApprox K d l m h φ x - φ x =
      ∑ y ∈ uniformGrid d m, (φ y - P y) * localPolyWeight K d l m h x y := by
    rw [← hP_repro, localPolyApprox_def, localPolyApprox_def, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ by ring
  rw [hdiff_eq]
  have hterm : ∀ y ∈ uniformGrid d m,
      |(φ y - P y) * localPolyWeight K d l m h x y| ≤
        ((L₂ / (l.factorial : ℝ)) * (((d : ℝ) + 1) ^ η) * h ^ η) *
          |localPolyWeight K d l m h x y| := by
    intro y hy
    by_cases hnear : ∀ j : Fin d, |(y j - x j) / h| ≤ 1
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hrem_y := hrem y (uniformGrid_subset_dataCube d m hy)
      have hl1_dist : ∑ j : Fin d, |y j - x j| ≤ ((d : ℝ) + 1) * h := by
        calc
          ∑ j : Fin d, |y j - x j| ≤ ∑ _j : Fin d, h := by
            refine sum_le_sum fun j _ ↦ ?_
            have hj := hnear j
            rw [abs_div, abs_of_pos hh, div_le_one hh] at hj
            exact hj
          _ = (d : ℝ) * h := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ((d : ℝ) + 1) * h := by nlinarith
      have hpow_le : (∑ j : Fin d, |y j - x j|) ^ η ≤ (((d : ℝ) + 1) ^ η) * h ^ η := by
        rw [← Real.mul_rpow (by positivity) hh.le]
        exact Real.rpow_le_rpow (sum_nonneg fun j _ ↦ abs_nonneg _) hl1_dist hη.le
      exact hrem_y.trans (by
        have := mul_le_mul_of_nonneg_left hpow_le
          (div_nonneg hL₂.le (Nat.cast_nonneg l.factorial))
        linarith [show L₂ / (l.factorial : ℝ) * (((d : ℝ) + 1) ^ η * h ^ η) =
          L₂ / (l.factorial : ℝ) * ((d : ℝ) + 1) ^ η * h ^ η by ring])
    · push Not at hnear
      obtain ⟨j₀, hj₀⟩ := hnear
      have hw0 : localPolyWeight K d l m h x y = 0 := by
        rw [localPolyWeight_def, localPolyWeightVec_def, Pi.smul_apply, smul_eq_mul,
          Finset.prod_eq_zero (Finset.mem_univ j₀) (hKsupp _ hj₀), mul_zero, zero_mul]
      rw [hw0, mul_zero, abs_zero, mul_zero]
  calc
    |∑ y ∈ uniformGrid d m, (φ y - P y) * localPolyWeight K d l m h x y| ≤
        ∑ y ∈ uniformGrid d m, |(φ y - P y) * localPolyWeight K d l m h x y| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ uniformGrid d m,
          ((L₂ / (l.factorial : ℝ)) * (((d : ℝ) + 1) ^ η) * h ^ η) *
            |localPolyWeight K d l m h x y| := sum_le_sum hterm
    _ = ((L₂ / (l.factorial : ℝ)) * (((d : ℝ) + 1) ^ η) * h ^ η) *
          ∑ y ∈ uniformGrid d m, |localPolyWeight K d l m h x y| := by rw [← Finset.mul_sum]
    _ ≤ ((L₂ / (l.factorial : ℝ)) * (((d : ℝ) + 1) ^ η) * h ^ η) * Cw :=
      mul_le_mul_of_nonneg_left hl1 (by positivity)
    _ = A * h ^ η := by dsimp only [A]; ring

/-- **Multivariate local polynomial grid-complexity theorem (Tsybakov; Jadbabaie--Makur--Shah,
Theorem 2.2):** for any kernel `K` satisfying `IsLocalPolyKernel K Kmin Kmax Δ`, any dimension `d`,
Hölder parameters `η > 0`, `L₂ > 0`, and interior margin `h' > 0`, there exists a constant `C > 0`
(depending only on `Kmin, Kmax, Δ, d, η, L₂, h'`) such that for every target accuracy `δ ∈ (0, 1)`,
there exist a bandwidth `h ∈ (0, h']` and uniform-grid parameter `m ≥ 1` satisfying
`m ^ d ≤ C * (1 / δ) ^ (d / η)` and achieving `HasLocalPolySupApprox K d (⌈η⌉₊ - 1) m h φ δ`
simultaneously for every `φ` satisfying `IsCubeHolderSmooth d η L₂ φ`. -/
theorem exists_localPolyApprox_grid_bound {K : ℝ → ℝ} {Kmin Kmax Δ : ℝ}
    (hK : IsLocalPolyKernel K Kmin Kmax Δ) (d : ℕ) {η L₂ h' : ℝ}
    (hη : 0 < η) (hL₂ : 0 < L₂) (hh' : 0 < h') :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ (h : ℝ) (m : ℕ), 0 < h ∧ h ≤ h' ∧ 1 ≤ m ∧
        (m : ℝ) ^ d ≤ C * (1 / δ) ^ ((d : ℝ) / η) ∧
        ∀ φ : (Fin d → ℝ) → ℝ, IsCubeHolderSmooth d η L₂ φ →
          HasLocalPolySupApprox K d (Nat.ceil η - 1) m h φ δ := by
  obtain ⟨M₀, hM₀_pos, A, hA_pos, herr⟩ := exists_localPolyApprox_error_le hK d hη hL₂
  set B : ℝ := M₀ * max (1 / h') (A ^ (1 / η)) + 1
  have hB_pos : 0 < B := by positivity
  set C : ℝ := B ^ d
  have hC_pos : 0 < C := pow_pos hB_pos d
  refine ⟨C, hC_pos, fun δ hδ0 hδ1 ↦ ?_⟩
  set h : ℝ := min h' ((δ / A) ^ (1 / η))
  have hh_pos : 0 < h := lt_min hh' (Real.rpow_pos_of_pos (div_pos hδ0 hA_pos) _)
  have hh_le_h' : h ≤ h' := min_le_left _ _
  have hh_le_pow : h ≤ (δ / A) ^ (1 / η) := min_le_right _ _
  set m : ℕ := Nat.ceil (M₀ / h)
  have hm_ge1 : 1 ≤ m := Nat.ceil_pos.2 (div_pos hM₀_pos hh_pos)
  have hmh_ge : M₀ ≤ (m : ℝ) * h := (div_le_iff₀ hh_pos).1 (Nat.le_ceil (M₀ / h))
  have hinv_δ_gt1 : 1 ≤ (1 / δ) ^ (1 / η) :=
    Real.one_le_rpow ((one_le_div hδ0).2 hδ1.le) (by positivity)
  have hinv_h_le : 1 / h ≤ max (1 / h') (A ^ (1 / η)) * (1 / δ) ^ (1 / η) := by
    have hcase : h = h' ∨ h = (δ / A) ^ (1 / η) := min_choice h' ((δ / A) ^ (1 / η))
    rcases hcase with hh_eq | hh_eq
    · rw [hh_eq]
      calc
        1 / h' ≤ max (1 / h') (A ^ (1 / η)) := le_max_left _ _
        _ = max (1 / h') (A ^ (1 / η)) * 1 := (mul_one _).symm
        _ ≤ max (1 / h') (A ^ (1 / η)) * (1 / δ) ^ (1 / η) :=
          mul_le_mul_of_nonneg_left hinv_δ_gt1 (by positivity)
    · rw [hh_eq, one_div, ← Real.inv_rpow (div_nonneg hδ0.le hA_pos.le), inv_div,
        div_eq_mul_inv, Real.mul_rpow hA_pos.le (inv_nonneg.2 hδ0.le), ← one_div]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hm_le : (m : ℝ) ≤ B * (1 / δ) ^ (1 / η) := by
    have hlt : (m : ℝ) ≤ M₀ / h + 1 := (Nat.ceil_lt_add_one (div_nonneg hM₀_pos.le hh_pos.le)).le
    have h1 : M₀ / h ≤ M₀ * (max (1 / h') (A ^ (1 / η)) * (1 / δ) ^ (1 / η)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv_h_le hM₀_pos.le
    calc
      (m : ℝ) ≤ M₀ / h + 1 := hlt
      _ ≤ M₀ * (max (1 / h') (A ^ (1 / η)) * (1 / δ) ^ (1 / η)) + 1 * (1 / δ) ^ (1 / η) := by
        linarith
      _ = B * (1 / δ) ^ (1 / η) := by dsimp only [B]; ring
  have hmd_le : (m : ℝ) ^ d ≤ C * (1 / δ) ^ ((d : ℝ) / η) := by
    calc
      (m : ℝ) ^ d ≤ (B * (1 / δ) ^ (1 / η)) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le d
      _ = C * ((1 / δ) ^ (1 / η)) ^ d := by rw [mul_pow]
      _ = C * (1 / δ) ^ ((d : ℝ) / η) := by
        congr 1
        rw [← Real.rpow_natCast ((1 / δ) ^ (1 / η)) d,
          ← Real.rpow_mul (by positivity : 0 ≤ 1 / δ),
          show (1 / η) * (d : ℝ) = (d : ℝ) / η by ring]
  have herr_le : A * h ^ η ≤ δ := by
    have hpow : h ^ η ≤ ((δ / A) ^ (1 / η)) ^ η :=
      Real.rpow_le_rpow hh_pos.le hh_le_pow hη.le
    rw [← Real.rpow_mul (div_nonneg hδ0.le hA_pos.le), one_div_mul_cancel hη.ne',
      Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hA_pos.le
    rwa [mul_div_cancel₀ _ hA_pos.ne'] at hmul
  refine ⟨h, m, hh_pos, hh_le_h', hm_ge1, hmd_le, fun φ hφ x hx ↦ ?_⟩
  exact (herr m h hm_ge1 hh_pos hmh_ge φ hφ x hx).trans herr_le

/-! ### 4. Non-Vacuity and Bandwidth-Threshold Sharpness Witnesses -/

/-- Every constant function on `[0, 1]^d` satisfies `IsCubeHolderSmooth d η L₂` for any
`0 < η` and `0 < L₂`. -/
theorem isCubeHolderSmooth_const (d : ℕ) {η L₂ : ℝ} (hη : 0 < η) (hL₂ : 0 < L₂) (c : ℝ) :
    IsCubeHolderSmooth d η L₂ (fun _ : Fin d → ℝ ↦ c) := by
  rw [isCubeHolderSmooth_def]
  refine ⟨hη, hL₂, contDiffOn_const, fun idx y₁ _ y₂ _ ↦ ?_⟩
  set l : ℕ := Nat.ceil η - 1
  have h1 : iteratedFDeriv ℝ l (fun _ : Fin d → ℝ ↦ c) y₁ =
      iteratedFDeriv ℝ l (fun _ : Fin d → ℝ ↦ c) y₂ := by
    cases l with
    | zero =>
      ext _
      simp [iteratedFDeriv_zero_apply]
    | succ l' =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l')]
      rfl
  rw [h1, sub_self, abs_zero]
  exact mul_nonneg hL₂.le (Real.rpow_nonneg (sum_nonneg fun j _ ↦ abs_nonneg _) _)

/-- **Sharpness of the `m * h ≥ M₀` grid-density condition:** on `d = 1` with the boxcar kernel
and `m = 1`, `h = 1/4`, the sole grid point `0` lies outside `[1/4, 3/4]`, so `localDesignMatrix`
at `x = 1/2` vanishes identically and is singular (`¬ IsUnit det`). -/
theorem not_isUnit_localDesignMatrix_of_gap (l : ℕ) :
    ¬ IsUnit (localDesignMatrix boxcarKernel 1 l 1 (1 / 4) (fun _ ↦ 1 / 2)).det := by
  have hzero : localDesignMatrix boxcarKernel 1 l 1 (1 / 4) (fun _ ↦ 1 / 2) = 0 := by
    ext s r
    rw [localDesignMatrix_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.zero_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun y hy ↦ ?_)
    rw [uniformGrid_def, Fintype.mem_piFinset] at hy
    obtain ⟨k, hk, hky⟩ := mem_image.1 (hy 0)
    have hk0 : k = 0 := Nat.lt_one_iff.1 (Finset.mem_range.1 hk)
    have hy0 : y 0 = 0 := by rw [← hky, hk0]; simp
    have hK0 : boxcarKernel ((y 0 - 1 / 2) / (1 / 4)) = 0 := by
      rw [hy0, boxcarKernel_def]
      norm_num
    rw [Matrix.smul_apply, smul_eq_mul, Fin.prod_univ_one, hK0, zero_mul]
  have : Nonempty (multiIndexSet 1 l) := ⟨⟨0, zero_mem_multiIndexSet 1 l⟩⟩
  rw [hzero, Matrix.det_zero]
  exact not_isUnit_zero

end Statistics

end
