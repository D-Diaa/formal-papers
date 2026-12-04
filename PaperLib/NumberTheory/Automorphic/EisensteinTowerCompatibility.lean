/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Separation.Hausdorff

/-!
# Eisenstein Tower Compatibility and Hermitian Theta Lowering

This module formalizes Braun–Nagaoka genus-tower compatibility for convergent and Hecke–Siegel
boundary-continued Hermitian Siegel Eisenstein series together with positive-definite rank-`m`
Hermitian lattice theta series across genera, establishes finite-genus induction for the Hermitian
Siegel–Weil discrepancy, and characterizes Hermitian cusp forms as the joint kernel of
cusp-translated Siegel `Φ` operators across finite cusp sets under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.EisensteinCoset`,
  `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.IsHermitianUpperHalfSpace`,
  `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.IsConvergentCoset`,
  `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.siegelPhi`,
  `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.iterSiegelPhi`:
  coprime Hermitian-symmetric parabolic cosets on $\mathcal{H}_r$, Klingen boundary rays,
  Siegel `Φ` lowering, and iterated genus-`0` evaluation.
* `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.HeckeEulerFactor`,
  `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.eulerLocalVal`,
  `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.heckeNormEisen`:
  punctured Hecke–Siegel `s`-continuation normalizers.
* `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.HermitianLattice`,
  `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.IsDefiniteLattice`,
  `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.thetaSeries`:
  positive-definite Hermitian lattice Gram matrices and genus-`r` theta series.
* `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.GenusMassPacket`,
  `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.siegelWeilDiff`,
  `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.genusSwDiff`,
  `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.cuspFormSubmod`:
  single-lattice and genus-averaged Siegel–Weil discrepancies and joint cusp-kernel submodules.

## Main results

* `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.cosetDenom_ne_zero`,
  `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.siegelPhi_splitEisenstein`,
  `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.tendsto_hecke_boundary`:
  nonvanishing of convergent parabolic denominators on $\mathcal{H}_r$, Braun–Nagaoka convergent
  Eisenstein lowering $\Phi_r(E_{r, \kappa}) = E_{r - 1, \kappa}$, and $s \to 0^+$ boundary
  lowering compatibility.
* `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.siegelPhi_thetaSeries`:
  exact Hermitian theta genus lowering $\Phi_r(\Theta_{r, L}) = \Theta_{r - 1, L}$.
* `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.multiCusp_eisen_split`,
  `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.siegelWeil_tower_eq_zero`,
  `PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility.genusSw_tower_eq_zero`:
  multi-cusp Eisenstein-plus-cusp splitting and finite-genus Siegel–Weil discrepancy induction.

## References

* Hel Braun, *Hermitian modular functions*, Ann. of Math. (2) **50** (1949), 827–855.
* Aloys Krieg, *Modular Forms on Half-Spaces of Quaternions*, Lecture Notes in Mathematics
  **1143**, Springer-Verlag, Berlin, 1985.
* Shoyu Nagaoka, *Note on Siegel–Eisenstein series of low weight*, Abh. Math. Sem. Univ. Hamburg
  **66** (1996), 159–176.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility

open Filter Topology Matrix
open scoped BigOperators ComplexOrder

/-! ### 1. Klingen Boundary Rays, Parabolic Cosets, and Braun–Nagaoka Eisenstein Lowering -/

/-- Canonical index equivalence `Fin r ≃ Fin ((r - 1) + 1)` under `1 ≤ r`. -/
@[expose] def klingenStepEquiv {r : ℕ} (hr : 1 ≤ r) : Fin r ≃ Fin ((r - 1) + 1) :=
  finCongr (Nat.sub_add_cancel hr).symm

@[scoped simp] lemma klingenStepEquiv_last {r : ℕ} (hr : 1 ≤ r) :
    ((klingenStepEquiv hr).symm (Fin.last (r - 1)) : ℕ) = r - 1 := by simp [klingenStepEquiv]

/-- Block-diagonal boundary ray on `Fin (s + 1)` extending `Z₁` by `i t` at `(last s, last s)`. -/
@[expose] def succRay {s : ℕ} (Z₁ : Matrix (Fin s) (Fin s) ℂ) (t : ℝ) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.1 < s then
      if hj : j.1 < s then Z₁ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if j.1 < s then 0 else Complex.I * (t : ℂ)

@[scoped simp] lemma succRay_castSucc_castSucc {s : ℕ} (Z₁ : Matrix (Fin s) (Fin s) ℂ) (t : ℝ)
    (i j : Fin s) : succRay Z₁ t (Fin.castSucc i) (Fin.castSucc j) = Z₁ i j := by
  simp [succRay, i.isLt, j.isLt]
@[scoped simp] lemma succRay_castSucc_last {s : ℕ} (Z₁ : Matrix (Fin s) (Fin s) ℂ) (t : ℝ)
    (i : Fin s) : succRay Z₁ t (Fin.castSucc i) (Fin.last s) = 0 := by simp [succRay, i.isLt]
@[scoped simp] lemma succRay_last_castSucc {s : ℕ} (Z₁ : Matrix (Fin s) (Fin s) ℂ) (t : ℝ)
    (j : Fin s) : succRay Z₁ t (Fin.last s) (Fin.castSucc j) = 0 := by simp [succRay, j.isLt]
@[scoped simp] lemma succRay_last_last {s : ℕ} (Z₁ : Matrix (Fin s) (Fin s) ℂ) (t : ℝ) :
    succRay Z₁ t (Fin.last s) (Fin.last s) = Complex.I * (t : ℂ) := by simp [succRay]

/-- Genus-`r` Klingen boundary ray `diag(Z₁, i t)` attached to `Z₁` under `1 ≤ r`. -/
@[expose] def klingenRay {r : ℕ} (hr : 1 ≤ r) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (t : ℝ) :
    Matrix (Fin r) (Fin r) ℂ :=
  (succRay Z₁ t).submatrix (klingenStepEquiv hr) (klingenStepEquiv hr)

/-- Pointwise convergence of `F` along `klingenRay hr Z₁ t` as `t → +∞` to `G`. -/
@[expose] def HasRayLimit {r : ℕ} (hr : 1 ≤ r) (F : Matrix (Fin r) (Fin r) ℂ → ℂ)
    (G : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ → ℂ) : Prop :=
  ∀ Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ,
    Tendsto (fun t : ℝ ↦ F (klingenRay hr Z₁ t)) atTop (𝓝 (G Z₁))

/-- Hermitian Siegel `Φ` operator lowering genus `r` to `r - 1` along `klingenRay hr Z₁ t`. -/
@[expose] def siegelPhi {r : ℕ} (hr : 1 ≤ r) (F : Matrix (Fin r) (Fin r) ℂ → ℂ)
    (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) : ℂ :=
  limUnder atTop (fun t : ℝ ↦ F (klingenRay hr Z₁ t))

/-- Pointwise evaluation of `siegelPhi` when `HasRayLimit` holds. -/
theorem siegelPhi_eq_of_limit {r : ℕ} {hr : 1 ≤ r} {F : Matrix (Fin r) (Fin r) ℂ → ℂ}
    {G : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ → ℂ} (hFG : HasRayLimit hr F G) :
    siegelPhi hr F = G := funext fun Z₁ ↦ (hFG Z₁).limUnder_eq

/-- Every constant function on `Matrix (Fin r) (Fin r) ℂ` has constant ray `Φ`-limit. -/
theorem hasRayLimit_const {r : ℕ} (hr : 1 ≤ r) (c : ℂ) :
    HasRayLimit hr (fun _ ↦ c) (fun _ ↦ c) := fun _ ↦ tendsto_const_nhds

@[scoped simp] lemma siegelPhi_const {r : ℕ} (hr : 1 ≤ r) (c : ℂ) :
    siegelPhi hr (fun _ ↦ c) = fun _ ↦ c := siegelPhi_eq_of_limit (hasRayLimit_const hr c)
@[scoped simp] lemma siegelPhi_zero {r : ℕ} (hr : 1 ≤ r) :
    siegelPhi hr (0 : Matrix (Fin r) (Fin r) ℂ → ℂ) = 0 := siegelPhi_const hr 0

/-- Ray `Φ`-limits are closed under pointwise addition. -/
theorem HasRayLimit.add {r : ℕ} {hr : 1 ≤ r} {F₁ F₂ : Matrix (Fin r) (Fin r) ℂ → ℂ}
    {G₁ G₂ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ → ℂ}
    (h₁ : HasRayLimit hr F₁ G₁) (h₂ : HasRayLimit hr F₂ G₂) :
    HasRayLimit hr (F₁ + F₂) (G₁ + G₂) := fun Z₁ ↦ (h₁ Z₁).add (h₂ Z₁)
/-- Ray `Φ`-limits are closed under pointwise subtraction. -/
theorem HasRayLimit.sub {r : ℕ} {hr : 1 ≤ r} {F₁ F₂ : Matrix (Fin r) (Fin r) ℂ → ℂ}
    {G₁ G₂ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ → ℂ}
    (h₁ : HasRayLimit hr F₁ G₁) (h₂ : HasRayLimit hr F₂ G₂) :
    HasRayLimit hr (F₁ - F₂) (G₁ - G₂) := fun Z₁ ↦ (h₁ Z₁).sub (h₂ Z₁)
/-- Ray `Φ`-limits are closed under complex scalar multiplication. -/
theorem HasRayLimit.smul {r : ℕ} {hr : 1 ≤ r} (c : ℂ) {F : Matrix (Fin r) (Fin r) ℂ → ℂ}
    {G : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ → ℂ} (h : HasRayLimit hr F G) :
    HasRayLimit hr (c • F) (c • G) := fun Z₁ ↦ (h Z₁).const_smul c
/-- Ray `Φ`-limits are closed under pointwise multiplication. -/
theorem HasRayLimit.mul {r : ℕ} {hr : 1 ≤ r} {F₁ F₂ : Matrix (Fin r) (Fin r) ℂ → ℂ}
    {G₁ G₂ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ → ℂ}
    (h₁ : HasRayLimit hr F₁ G₁) (h₂ : HasRayLimit hr F₂ G₂) :
    HasRayLimit hr (F₁ * F₂) (G₁ * G₂) := fun Z₁ ↦ (h₁ Z₁).mul (h₂ Z₁)

private lemma tendsto_sum_finset {ι α : Type*} (l : Filter α) (S : Finset ι)
    (f : ι → α → ℂ) (g : ι → ℂ) (hf : ∀ i ∈ S, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ S, f i x) l (𝓝 (∑ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

/-- Finite-sum closure of `HasRayLimit`. -/
theorem hasRayLimit_finset_sum {ι : Type*} {r : ℕ} (hr : 1 ≤ r) (S : Finset ι)
    (F : ι → Matrix (Fin r) (Fin r) ℂ → ℂ)
    (G : ι → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ → ℂ)
    (hFG : ∀ a ∈ S, HasRayLimit hr (F a) (G a)) :
    HasRayLimit hr (fun Z ↦ ∑ a ∈ S, F a Z) (fun Z₁ ↦ ∑ a ∈ S, G a Z₁) :=
  fun Z₁ ↦ tendsto_sum_finset atTop S (fun a t ↦ F a (klingenRay hr Z₁ t)) (fun a ↦ G a Z₁)
    (fun a ha ↦ hFG a ha Z₁)

/-- Linearity and multiplicativity of `siegelPhi` on pairs admitting `HasRayLimit`. -/
theorem siegelPhi_ring_ops {r : ℕ} {hr : 1 ≤ r} {F₁ F₂ : Matrix (Fin r) (Fin r) ℂ → ℂ}
    {G₁ G₂ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ → ℂ} (c : ℂ)
    (h₁ : HasRayLimit hr F₁ G₁) (h₂ : HasRayLimit hr F₂ G₂) :
    siegelPhi hr (F₁ + F₂) = G₁ + G₂ ∧
      siegelPhi hr (c • F₁) = c • G₁ ∧
      siegelPhi hr (F₁ * F₂) = G₁ * G₂ :=
  ⟨siegelPhi_eq_of_limit (h₁.add h₂),
    siegelPhi_eq_of_limit (h₁.smul c),
    siegelPhi_eq_of_limit (h₁.mul h₂)⟩

/-- Iterated Siegel `Φ^{(r)}` operator lowering a genus-`r` function to its genus-`0` constant
term in `ℂ`. -/
@[expose] def iterSiegelPhi : ∀ r : ℕ, (Matrix (Fin r) (Fin r) ℂ → ℂ) → ℂ
  | 0, F => F 0
  | r + 1, F => iterSiegelPhi r (siegelPhi (Nat.succ_pos r) F)

@[scoped simp] lemma iterSiegelPhi_zero (F : Matrix (Fin 0) (Fin 0) ℂ → ℂ) :
    iterSiegelPhi 0 F = F 0 := rfl

@[scoped simp] lemma iterSiegelPhi_succ (r : ℕ) (F : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ → ℂ) :
    iterSiegelPhi (r + 1) F = iterSiegelPhi r (siegelPhi (Nat.succ_pos r) F) := rfl

/-- Iterated `Φ^{(r)}` evaluates any compatible genus-tower family `(F_s)_{s ≥ 0}` to `F_0(0)`. -/
theorem iterSiegelPhi_tower (F : ∀ s : ℕ, Matrix (Fin s) (Fin s) ℂ → ℂ)
    (hstep : ∀ s : ℕ, (hs : 1 ≤ s) → HasRayLimit hs (F s) (F (s - 1))) (r : ℕ) :
    iterSiegelPhi r (F r) = F 0 0 := by
  induction r with
  | zero => rfl
  | succ n ih =>
    rw [iterSiegelPhi_succ, siegelPhi_eq_of_limit (hstep (n + 1) (Nat.succ_pos n))]
    exact ih

/-- Pure-data carrier for a Hermitian bottom-row Eisenstein coset `(C, D)` at genus `r` and
scalar weight `κ`. -/
structure EisensteinCoset where
  /-- Hermitian modular genus `r`. -/
  genus : ℕ
  /-- Scalar modular weight `κ`. -/
  weight : ℕ
  /-- Bottom-left `r × r` block `C` of the parabolic representative. -/
  matC : Matrix (Fin genus) (Fin genus) ℂ
  /-- Bottom-right `r × r` block `D` of the parabolic representative. -/
  matD : Matrix (Fin genus) (Fin genus) ℂ

/-- Predicate asserting that `Z ∈ M_r(ℂ)` lies in the Hermitian upper half-space `ℋ_r`,
meaning that `(-i) • (Z - Zᴴ) = 2 Im(Z)` is Hermitian positive-definite. -/
@[expose] def IsHermitianUpperHalfSpace {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ((-Complex.I) • (Z - Zᴴ)).PosDef

/-- Braun convergence-range and coprime Hermitian-symmetric parabolic bottom-row predicate
(`2 ≤ r`, `2 r < κ`, `C Dᴴ = D Cᴴ`, and full rank `IsUnit (C Cᴴ + D Dᴴ).det`) for an
`EisensteinCoset` (Braun, *Ann. of Math.* **50** (1949), §2 & Theorem I). -/
@[expose] def IsConvergentCoset (P : EisensteinCoset) : Prop :=
  2 ≤ P.genus ∧ 2 * P.genus < P.weight ∧
    P.matC * P.matDᴴ = P.matD * P.matCᴴ ∧
    IsUnit (P.matC * P.matCᴴ + P.matD * P.matDᴴ).det

/-- Automorphy denominator `det(C Z + D)` of an `EisensteinCoset` at `Z`. -/
@[expose] def cosetDenom (P : EisensteinCoset) (Z : Matrix (Fin P.genus) (Fin P.genus) ℂ) : ℂ :=
  (P.matC * Z + P.matD).det

@[scoped simp] lemma cosetDenom_zero_mat (P : EisensteinCoset) :
    cosetDenom P 0 = P.matD.det := by simp [cosetDenom]

/-- Weight-`κ` Eisenstein coset summand `(det(C Z + D))^{-κ}`. -/
@[expose] def cosetSummand (P : EisensteinCoset) (Z : Matrix (Fin P.genus) (Fin P.genus) ℂ) : ℂ :=
  (cosetDenom P Z)⁻¹ ^ P.weight

@[scoped simp] lemma cosetSummand_weight_zero (P : EisensteinCoset)
    (h0 : P.weight = 0) (Z : Matrix (Fin P.genus) (Fin P.genus) ℂ) :
    cosetSummand P Z = 1 := by
  simp [cosetSummand, h0]

private lemma star_conjTranspose_mulVec_dot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (w y : Fin n → ℂ) :
    star (Aᴴ.mulVec w) ⬝ᵥ y = star w ⬝ᵥ A.mulVec y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
    star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Braun's nonvanishing denominator theorem: for any `IsConvergentCoset P` and any
`Z ∈ M_r(ℂ)` in the Hermitian upper half-space (`IsHermitianUpperHalfSpace Z`), both
`cosetDenom P Z = det(C Z + D)` and `cosetSummand P Z = (det(C Z + D))^{-κ}` are nonzero. -/
theorem cosetDenom_ne_zero {P : EisensteinCoset} (hP : IsConvergentCoset P)
    {Z : Matrix (Fin P.genus) (Fin P.genus) ℂ} (hZ : IsHermitianUpperHalfSpace Z) :
    cosetDenom P Z ≠ 0 ∧ cosetSummand P Z ≠ 0 := by
  have hden : cosetDenom P Z ≠ 0 := by
    intro hdet0
    let M : Matrix (Fin P.genus) (Fin P.genus) ℂ := P.matC * Z + P.matD
    have hdetH0 : Mᴴ.det = 0 := by
      rw [Matrix.det_conjTranspose, show M.det = 0 from hdet0, star_zero]
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdetH0 with ⟨w, hw, hMw⟩
    have hMH : Mᴴ = Zᴴ * P.matCᴴ + P.matDᴴ := by
      simp [M, Matrix.conjTranspose_add, Matrix.conjTranspose_mul]
    let u : Fin P.genus → ℂ := P.matCᴴ.mulVec w
    let v : Fin P.genus → ℂ := P.matDᴴ.mulVec w
    have huv : Zᴴ.mulVec u + v = 0 := by
      simpa [hMH, Matrix.add_mulVec, Matrix.mulVec_mulVec, u, v] using hMw
    have hv_eq : v = -(Zᴴ.mulVec u) := eq_neg_of_add_eq_zero_right huv
    have hsym : star u ⬝ᵥ v = star v ⬝ᵥ u := by
      calc star u ⬝ᵥ v
          = star w ⬝ᵥ P.matC.mulVec v := star_conjTranspose_mulVec_dot P.matC w v
        _ = star w ⬝ᵥ (P.matC * P.matDᴴ).mulVec w := by simp [v, Matrix.mulVec_mulVec]
        _ = star w ⬝ᵥ (P.matD * P.matCᴴ).mulVec w := by rw [hP.2.2.1]
        _ = star w ⬝ᵥ P.matD.mulVec u := by simp [u, Matrix.mulVec_mulVec]
        _ = star v ⬝ᵥ u := (star_conjTranspose_mulVec_dot P.matD w u).symm
    have hZeq : star u ⬝ᵥ Z.mulVec u = star u ⬝ᵥ Zᴴ.mulVec u := by
      have hl : star u ⬝ᵥ v = -(star u ⬝ᵥ Zᴴ.mulVec u) := by rw [hv_eq, dotProduct_neg]
      have hr : star v ⬝ᵥ u = -(star u ⬝ᵥ Z.mulVec u) := by
        rw [hv_eq, star_neg, neg_dotProduct, star_conjTranspose_mulVec_dot Z u u]
      exact neg_inj.mp (hr.symm.trans (hsym.symm.trans hl))
    have hdiff0 : star u ⬝ᵥ ((-Complex.I) • (Z - Zᴴ)).mulVec u = 0 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub, hZeq, sub_self,
        smul_zero]
    have hu0 : u = 0 := by
      by_contra hune
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hZ).2 hune
      exact hpos.ne' hdiff0
    have hv0 : v = 0 := by simp [hv_eq, hu0]
    have hGw : (P.matC * P.matCᴴ + P.matD * P.matDᴴ).mulVec w = 0 := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change P.matC.mulVec u + P.matD.mulVec v = 0
      simp [hu0, hv0]
    have hGdet0 : (P.matC * P.matCᴴ + P.matD * P.matDᴴ).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw, hGw⟩
    exact not_isUnit_zero (hGdet0 ▸ hP.2.2.2)
  exact ⟨hden, pow_ne_zero P.weight (inv_ne_zero hden)⟩

/-- Klingen parabolic extension of a genus-`s` matrix `C₁` by zero on the `(s + 1)`-st row and
column. -/
@[expose] def succKlingenC {s : ℕ} (C₁ : Matrix (Fin s) (Fin s) ℂ) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.1 < s then if hj : j.1 < s then C₁ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0

@[scoped simp] lemma succKlingenC_last {s : ℕ} (C₁ : Matrix (Fin s) (Fin s) ℂ)
    (j : Fin (s + 1)) : succKlingenC C₁ (Fin.last s) j = 0 := by
  simp [succKlingenC]

/-- Klingen parabolic extension of a genus-`s` matrix `D₁` by a unit corner entry `u ∈ ℂ` at
`(last s, last s)`. -/
@[expose] def succKlingenD {s : ℕ} (D₁ : Matrix (Fin s) (Fin s) ℂ) (u : ℂ) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.1 < s then
      if hj : j.1 < s then D₁ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if j.1 < s then 0 else u

@[scoped simp] lemma succKlingenD_last_last {s : ℕ} (D₁ : Matrix (Fin s) (Fin s) ℂ) (u : ℂ) :
    succKlingenD D₁ u (Fin.last s) (Fin.last s) = u := by
  simp [succKlingenD]

/-- Transported genus-`r` Klingen `C`-block `diag(C₁, 0)` under `1 ≤ r`. -/
@[expose] def klingenEmbedC {r : ℕ} (hr : 1 ≤ r) (C₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  (succKlingenC C₁).submatrix (klingenStepEquiv hr) (klingenStepEquiv hr)

/-- Transported genus-`r` Klingen `D`-block `diag(D₁, u)` under `1 ≤ r`. -/
@[expose] def klingenEmbedD {r : ℕ} (hr : 1 ≤ r) (D₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ)
    (u : ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (succKlingenD D₁ u).submatrix (klingenStepEquiv hr) (klingenStepEquiv hr)

private lemma det_last_row_zero {s : ℕ} (M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ)
    (hlast : ∀ j : Fin s, M (Fin.last s) (Fin.castSucc j) = 0) :
    M.det = (M.submatrix Fin.castSucc Fin.castSucc).det * M (Fin.last s) (Fin.last s) := by
  rw [Matrix.det_succ_row M (Fin.last s), Fin.sum_univ_castSucc]
  have hsum0 : ∑ j : Fin s,
      (-1 : ℂ) ^ ((Fin.last s : ℕ) + (Fin.castSucc j : ℕ)) *
        M (Fin.last s) (Fin.castSucc j) *
        (M.submatrix (Fin.last s).succAbove (Fin.castSucc j).succAbove).det = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hlast j, mul_zero, zero_mul]
  rw [hsum0, zero_add, Fin.succAbove_last]
  have hsign : (-1 : ℂ) ^ ((Fin.last s : ℕ) + (Fin.last s : ℕ)) = 1 := by
    change (-1 : ℂ) ^ (s + s) = 1
    rw [← two_mul, pow_mul]
    norm_num
  rw [hsign, one_mul, mul_comm]

private lemma succKlingen_mul_ray_add {s : ℕ} (C₁ D₁ Z₁ : Matrix (Fin s) (Fin s) ℂ)
    (u : ℂ) (t : ℝ) :
    succKlingenC C₁ * succRay Z₁ t + succKlingenD D₁ u =
      succKlingenD (C₁ * Z₁ + D₁) u := by
  ext i j
  by_cases hi : i.1 < s
  · by_cases hj : j.1 < s
    · simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hlast : succKlingenC C₁ i (Fin.last s) = 0 := by simp [succKlingenC, hi]
      have hcast : ∀ k : Fin s,
          succKlingenC C₁ i (Fin.castSucc k) * succRay Z₁ t (Fin.castSucc k) j =
            C₁ ⟨i.1, hi⟩ k * Z₁ k ⟨j.1, hj⟩ := fun k ↦ by
        simp [succKlingenC, succRay, hi, hj, k.isLt]
      simp [hlast, hcast, succKlingenD, hi, hj, Matrix.mul_apply]
    · simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hlast : succKlingenC C₁ i (Fin.last s) = 0 := by simp [succKlingenC, hi]
      have hcast : ∀ k : Fin s, succRay Z₁ t (Fin.castSucc k) j = 0 := fun k ↦ by
        simp [succRay, k.isLt, hj]
      simp [hlast, hcast, succKlingenD, hi, hj]
  · simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hrow : ∀ k : Fin (s + 1), succKlingenC C₁ i k = 0 := fun k ↦ by simp [succKlingenC, hi]
    simp [hrow, succKlingenD, hi]

/-- Exact determinant factorization `det(diag(C₁, 0) · diag(Z₁, i t) + diag(D₁, u)) =
det(C₁ Z₁ + D₁) · u` along the Klingen boundary ray for `1 ≤ r`. -/
theorem det_klingenEmbed_ray {r : ℕ} (hr : 1 ≤ r)
    (C₁ D₁ Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (u : ℂ) (t : ℝ) :
    (klingenEmbedC hr C₁ * klingenRay hr Z₁ t + klingenEmbedD hr D₁ u).det =
      (C₁ * Z₁ + D₁).det * u := by
  have hmul : klingenEmbedC hr C₁ * klingenRay hr Z₁ t =
      (succKlingenC C₁ * succRay Z₁ t).submatrix (klingenStepEquiv hr) (klingenStepEquiv hr) := by
    ext i j
    simp only [klingenEmbedC, klingenRay, Matrix.mul_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp (klingenStepEquiv hr)
      (fun k ↦ succKlingenC C₁ (klingenStepEquiv hr i) k *
        succRay Z₁ t k (klingenStepEquiv hr j))
  have hadd : klingenEmbedC hr C₁ * klingenRay hr Z₁ t + klingenEmbedD hr D₁ u =
      (succKlingenC C₁ * succRay Z₁ t + succKlingenD D₁ u).submatrix
        (klingenStepEquiv hr) (klingenStepEquiv hr) := by
    rw [hmul]
    rfl
  rw [hadd, Matrix.det_submatrix_equiv_self, succKlingen_mul_ray_add, det_last_row_zero]
  · have hsub : (succKlingenD (C₁ * Z₁ + D₁) u).submatrix Fin.castSucc Fin.castSucc =
        C₁ * Z₁ + D₁ := by
      ext i j
      simp [succKlingenD, i.isLt, j.isLt]
    rw [hsub, succKlingenD_last_last]
  · intro j
    simp [succKlingenD, j.isLt]

/-- A Klingen-embedded parabolic coset `(diag(C₁, 0), diag(D₁, u))` with unit power `u^κ = 1`
is constant along the boundary ray and lowers identically to `(det(C₁ Z₁ + D₁))^{-κ}`. -/
theorem rayLimit_klingenCoset {r κ : ℕ} (hr : 2 ≤ r)
    (C₁ D₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) {u : ℂ} (hu : u ^ κ = 1) :
    HasRayLimit (by omega : 1 ≤ r)
      (fun Z ↦ ((klingenEmbedC (by omega : 1 ≤ r) C₁ * Z +
        klingenEmbedD (by omega : 1 ≤ r) D₁ u).det)⁻¹ ^ κ)
      (fun Z₁ ↦ ((C₁ * Z₁ + D₁).det)⁻¹ ^ κ) := by
  intro Z₁
  have hconst : ∀ t : ℝ,
      ((klingenEmbedC (by omega : 1 ≤ r) C₁ * klingenRay (by omega : 1 ≤ r) Z₁ t +
        klingenEmbedD (by omega : 1 ≤ r) D₁ u).det)⁻¹ ^ κ =
        ((C₁ * Z₁ + D₁).det)⁻¹ ^ κ := fun t ↦ by
    rw [det_klingenEmbed_ray (by omega : 1 ≤ r) C₁ D₁ Z₁ u t, mul_inv, mul_pow, inv_pow u κ,
      hu, inv_one, mul_one]
  simp only [hconst]
  exact tendsto_const_nhds

/-- Non-parabolic linear-growth boundary decay: for `α ≠ 0` and `2 ≤ κ`, the summand
`(α (i t) + β)^{-κ}` converges to `0` as `t → +∞` (Braun, Section 4). -/
theorem tendsto_linearDenom_zero {α β : ℂ} (hα : α ≠ 0) {κ : ℕ} (hκ : 2 ≤ κ) :
    Tendsto (fun t : ℝ ↦ ((α * (Complex.I * (t : ℂ)) + β)⁻¹) ^ κ) atTop (𝓝 0) := by
  have hnorm_atTop : Tendsto (fun t : ℝ ↦ ‖α * (Complex.I * (t : ℂ)) + β‖) atTop atTop := by
    have hlin : Tendsto (fun t : ℝ ↦ ‖α‖ * t + (-‖β‖)) atTop atTop :=
      (Tendsto.const_mul_atTop (norm_pos_iff.mpr hα) tendsto_id).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hmul : ‖α * (Complex.I * (t : ℂ))‖ = ‖α‖ * t := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    have htri : ‖α * (Complex.I * (t : ℂ))‖ ≤ ‖α * (Complex.I * (t : ℂ)) + β‖ + ‖β‖ := by
      calc
        ‖α * (Complex.I * (t : ℂ))‖ = ‖(α * (Complex.I * (t : ℂ)) + β) + (-β)‖ := by ring_nf
        _ ≤ ‖α * (Complex.I * (t : ℂ)) + β‖ + ‖-β‖ := norm_add_le _ _
        _ = ‖α * (Complex.I * (t : ℂ)) + β‖ + ‖β‖ := by rw [norm_neg]
    linarith
  have hinv : Tendsto (fun t : ℝ ↦ (α * (Complex.I * (t : ℂ)) + β)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv]
    exact tendsto_inv_atTop_zero.comp hnorm_atTop
  have hpow := hinv.pow κ
  rwa [zero_pow (by omega : κ ≠ 0)] at hpow

/-- Predicate stating that a genus-`r` coset `(C, D)` has non-parabolic linear determinant growth
along every Klingen boundary ray. -/
@[expose] def IsNonparabolicCoset {r : ℕ} (hr : 1 ≤ r) (C D : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ∀ Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ, ∃ α β : ℂ, α ≠ 0 ∧
    ∀ t : ℝ, (C * klingenRay hr Z₁ t + D).det = α * (Complex.I * (t : ℂ)) + β

/-- Every non-parabolic coset summand of weight `2 ≤ κ` vanishes under `siegelPhi`. -/
theorem rayLimit_nonParabolic {r κ : ℕ} (hr : 2 ≤ r) (hκ : 2 ≤ κ)
    {C D : Matrix (Fin r) (Fin r) ℂ} (hCD : IsNonparabolicCoset (by omega : 1 ≤ r) C D) :
    HasRayLimit (by omega : 1 ≤ r) (fun Z ↦ ((C * Z + D).det)⁻¹ ^ κ) 0 := by
  intro Z₁
  obtain ⟨α, β, hα, hdet⟩ := hCD Z₁
  simp only [Pi.zero_apply, hdet]
  exact tendsto_linearDenom_zero hα hκ

/-- Finite convergent Hermitian Eisenstein partial sum decomposing into Klingen parabolic cosets
indexed by `S_par` and non-parabolic boundary-decaying cosets indexed by `S_non`. -/
@[expose] def splitEisensteinSum {ι₁ ι₂ : Type*} {r : ℕ} (hr : 1 ≤ r) (κ : ℕ)
    (S_par : Finset ι₁) (C₁ D₁ : ι₁ → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (u : ι₁ → ℂ)
    (S_non : Finset ι₂) (C_non D_non : ι₂ → Matrix (Fin r) (Fin r) ℂ)
    (Z : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  (∑ a ∈ S_par, ((klingenEmbedC hr (C₁ a) * Z + klingenEmbedD hr (D₁ a) (u a)).det)⁻¹ ^ κ) +
    (∑ b ∈ S_non, ((C_non b * Z + D_non b).det)⁻¹ ^ κ)

/-- Lowered genus-`(r - 1)` Hermitian Eisenstein partial sum over `S_par`. -/
@[expose] def loweredEisensteinSum {ι₁ : Type*} {r : ℕ} (κ : ℕ) (S_par : Finset ι₁)
    (C₁ D₁ : ι₁ → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ)
    (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) : ℂ :=
  ∑ a ∈ S_par, ((C₁ a * Z₁ + D₁ a).det)⁻¹ ^ κ

/-- Braun–Nagaoka convergent Eisenstein tower theorem (`Φ_r(E_{r, κ}) = E_{r-1, κ}`): along the
Klingen boundary ray for `2 ≤ r` and `2 ≤ κ`, non-parabolic cosets decay to `0` and Klingen
parabolic cosets reproduce the genus-`(r - 1)` Eisenstein sum. -/
theorem siegelPhi_splitEisenstein {ι₁ ι₂ : Type*} {r κ : ℕ} (hr : 2 ≤ r) (hκ : 2 ≤ κ)
    (S_par : Finset ι₁) (C₁ D₁ : ι₁ → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (u : ι₁ → ℂ)
    (hu : ∀ a ∈ S_par, u a ^ κ = 1)
    (S_non : Finset ι₂) (C_non D_non : ι₂ → Matrix (Fin r) (Fin r) ℂ)
    (hnon : ∀ b ∈ S_non, IsNonparabolicCoset (by omega : 1 ≤ r) (C_non b) (D_non b)) :
    siegelPhi (by omega : 1 ≤ r)
      (splitEisensteinSum (by omega : 1 ≤ r) κ S_par C₁ D₁ u S_non C_non D_non) =
      loweredEisensteinSum κ S_par C₁ D₁ := by
  apply siegelPhi_eq_of_limit
  have hpar := hasRayLimit_finset_sum (by omega : 1 ≤ r) S_par _ _
    (fun a ha ↦ rayLimit_klingenCoset hr (C₁ a) (D₁ a) (hu a ha))
  have hrem := hasRayLimit_finset_sum (by omega : 1 ≤ r) S_non
    (fun b Z ↦ ((C_non b * Z + D_non b).det)⁻¹ ^ κ) (fun _ _ ↦ (0 : ℂ))
    (fun b hb ↦ rayLimit_nonParabolic hr hκ (hnon b hb))
  intro Z₁
  simpa [splitEisensteinSum, loweredEisensteinSum] using (hpar Z₁).add (hrem Z₁)

/-- Pure-data carrier for a normalizing local Euler factor and Hecke `s`-continuation pole point
attached to genus `r`, weight `κ`, and prime power `q`. -/
structure HeckeEulerFactor where
  /-- Modular genus `r`. -/
  genus : ℕ
  /-- Modular weight `κ`. -/
  weight : ℕ
  /-- Local norm prime power `q`. -/
  normPrimePow : ℕ
  /-- Punctured complex pole location `s₀`. -/
  polePoint : ℂ

/-- Admissibility predicate (`2 ≤ genus`, `2 ≤ weight`, strict `1 < q`, and `polePoint ≠ 0`) for
`HeckeEulerFactor`. -/
@[expose] def IsAdmissibleEuler (H : HeckeEulerFactor) : Prop :=
  2 ≤ H.genus ∧ 2 ≤ H.weight ∧ 1 < H.normPrimePow ∧ H.polePoint ≠ 0

/-- Local Euler factor `1 - q^{-κ} e^{-s}` normalizing the Hecke-stabilized Hermitian Eisenstein
series. -/
@[expose] def eulerLocalVal (H : HeckeEulerFactor) (s : ℂ) : ℂ :=
  1 - ((H.normPrimePow : ℂ) ^ H.weight)⁻¹ * Complex.exp (-s)

/-- Punctured meromorphic rescaling factor `(s - s₀) · (1 - q^{-κ} e^{-s})⁻¹`. -/
@[expose] def puncturedRescale (H : HeckeEulerFactor) (s : ℂ) : ℂ :=
  (s - H.polePoint) * (eulerLocalVal H s)⁻¹

/-- Euler-normalized Hecke–Eisenstein family `(eulerLocalVal H s)⁻¹ · F(s, Z)`. -/
@[expose] def heckeNormEisen (H : HeckeEulerFactor) (s : ℂ)
    {n : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ) (Z : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (eulerLocalVal H s)⁻¹ * F s Z

/-- Strict `1 < q` and `1 ≤ κ` guarantee nonvanishing of `eulerLocalVal H (σ : ℂ)` on `0 ≤ σ`. -/
theorem eulerLocalVal_ne_zero (H : HeckeEulerFactor) (hq : 1 < H.normPrimePow)
    (hκ : 1 ≤ H.weight) {σ : ℝ} (hσ : 0 ≤ σ) :
    eulerLocalVal H (σ : ℂ) ≠ 0 := by
  have hpow_gt : (1 : ℝ) < (H.normPrimePow : ℝ) ^ H.weight :=
    one_lt_pow₀ (by exact_mod_cast hq) (by omega)
  have hexp_le : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hprod_lt : ((H.normPrimePow : ℝ) ^ H.weight)⁻¹ * Real.exp (-σ) < 1 := by
    have hinv_lt : ((H.normPrimePow : ℝ) ^ H.weight)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow_gt
    have hinv_pos : 0 < ((H.normPrimePow : ℝ) ^ H.weight)⁻¹ := inv_pos.mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left hexp_le hinv_pos.le]
  intro hzero
  have hre := congrArg Complex.re hzero
  simp only [eulerLocalVal, Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
  have hcast : (((H.normPrimePow : ℂ) ^ H.weight)⁻¹ * Complex.exp (-(σ : ℂ))) =
      ((((H.normPrimePow : ℝ) ^ H.weight)⁻¹ * Real.exp (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re] at hre
  linarith

/-- Nonvanishing of `puncturedRescale H s` at every punctured `s ≠ H.polePoint` with nonzero
local Euler factor. -/
theorem puncturedRescale_ne_zero (H : HeckeEulerFactor) {s : ℂ}
    (hs : s ≠ H.polePoint) (heul : eulerLocalVal H s ≠ 0) :
    puncturedRescale H s ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr hs) (inv_ne_zero heul)

/-- Punctured Hecke–Siegel `s`-continuation lowering: for `2 ≤ H.genus`, `s ≠ H.polePoint`, and
`eulerLocalVal H s ≠ 0`, `siegelPhi` commutes with local Euler normalization. -/
theorem siegelPhi_heckeNormEisen (H : HeckeEulerFactor) (hH : IsAdmissibleEuler H)
    {s : ℂ} (hs : s ≠ H.polePoint) (heul : eulerLocalVal H s ≠ 0)
    (F : ℂ → Matrix (Fin H.genus) (Fin H.genus) ℂ → ℂ)
    (G : ℂ → Matrix (Fin (H.genus - 1)) (Fin (H.genus - 1)) ℂ → ℂ)
    (hFG : HasRayLimit (le_trans (by decide : 1 ≤ 2) hH.1) (F s) (G s)) :
    siegelPhi (le_trans (by decide : 1 ≤ 2) hH.1) (heckeNormEisen H s F) =
      heckeNormEisen H s G ∧ puncturedRescale H s ≠ 0 :=
  ⟨siegelPhi_eq_of_limit (hFG.smul (eulerLocalVal H s)⁻¹),
    puncturedRescale_ne_zero H hs heul⟩

/-- Nagaoka `s → 0⁺` boundary-continuation compatibility: if `F(σ, ·)` lowers to `G(σ, ·)` for
`σ > 0` and `G(σ, Z₁) → G₀(Z₁)` as `σ → 0⁺`, then the `Φ`-lowered Euler-normalized Hecke–Eisenstein
family converges as `σ → 0⁺` to `(eulerLocalVal H 0)⁻¹ · G₀(Z₁)` with nonzero denominator. -/
theorem tendsto_hecke_boundary (H : HeckeEulerFactor) (hH : IsAdmissibleEuler H)
    (F : ℂ → Matrix (Fin H.genus) (Fin H.genus) ℂ → ℂ)
    (G : ℂ → Matrix (Fin (H.genus - 1)) (Fin (H.genus - 1)) ℂ → ℂ)
    (G₀ : Matrix (Fin (H.genus - 1)) (Fin (H.genus - 1)) ℂ → ℂ)
    (hFG : ∀ σ : ℝ, 0 < σ →
      HasRayLimit (le_trans (by decide : 1 ≤ 2) hH.1) (F (σ : ℂ)) (G (σ : ℂ)))
    (hG₀ : ∀ Z₁, Tendsto (fun σ : ℝ ↦ G (σ : ℂ) Z₁) (𝓝[>] 0) (𝓝 (G₀ Z₁)))
    (Z₁ : Matrix (Fin (H.genus - 1)) (Fin (H.genus - 1)) ℂ) :
    eulerLocalVal H 0 ≠ 0 ∧
      Tendsto (fun σ : ℝ ↦
        siegelPhi (le_trans (by decide : 1 ≤ 2) hH.1) (heckeNormEisen H (σ : ℂ) F) Z₁)
        (𝓝[>] 0) (𝓝 ((eulerLocalVal H 0)⁻¹ * G₀ Z₁)) := by
  have heul0 : eulerLocalVal H 0 ≠ 0 := by
    have h0 := eulerLocalVal_ne_zero H hH.2.2.1 (le_trans (by decide : 1 ≤ 2) hH.2.1)
      (le_refl (0 : ℝ))
    rwa [Complex.ofReal_zero] at h0
  refine ⟨heul0, ?_⟩
  have heul_cont : Continuous (fun σ : ℝ ↦ eulerLocalVal H (σ : ℂ)) := by
    unfold eulerLocalVal
    fun_prop
  have hinv_lim : Tendsto (fun σ : ℝ ↦ (eulerLocalVal H (σ : ℂ))⁻¹)
      (𝓝[>] 0) (𝓝 ((eulerLocalVal H 0)⁻¹)) := by
    have hc := heul_cont.continuousAt (x := (0 : ℝ))
    rw [ContinuousAt, Complex.ofReal_zero] at hc
    exact (hc.mono_left nhdsWithin_le_nhds).inv₀ heul0
  refine (hinv_lim.mul (hG₀ Z₁)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hlow : siegelPhi (le_trans (by decide : 1 ≤ 2) hH.1) (heckeNormEisen H (σ : ℂ) F) =
      heckeNormEisen H (σ : ℂ) G :=
    siegelPhi_eq_of_limit ((hFG σ hσ).smul (eulerLocalVal H (σ : ℂ))⁻¹)
  rw [hlow]
  rfl

/-! ### 2. Positive-Definite Hermitian Lattice Theta Series and Tower Identity -/

/-- Pure-data carrier for a rank-`m` Hermitian lattice equipped with level/discriminant scale and
complex `m × m` Gram matrix `H_L`. -/
structure HermitianLattice where
  /-- Lattice rank `m` over the imaginary quadratic ring of integers. -/
  rank : ℕ
  /-- Integral discriminant/level scaling factor (`1 < discScale`). -/
  discScale : ℕ
  /-- Complex `m × m` Hermitian Gram matrix `H_L`. -/
  gram : Matrix (Fin rank) (Fin rank) ℂ

/-- Admissibility predicate for an even-rank positive-definite Hermitian lattice (`2 ≤ m`,
`Even m`, `1 < discScale`, `H_L.PosDef`, and `IsUnit H_L.det`). -/
@[expose] def IsDefiniteLattice (L : HermitianLattice) : Prop :=
  2 ≤ L.rank ∧ Even L.rank ∧ 1 < L.discScale ∧ L.gram.PosDef ∧ IsUnit L.gram.det

/-- Half-rank integer weight parameter `m / 2` attached to an even-rank lattice. -/
@[expose] def halfRankParam (L : HermitianLattice) : ℕ := L.rank / 2
/-- Normalized real Gram determinant ratio `Re(det H_L) / discScale`. -/
@[expose] def normalizedGramDet (L : HermitianLattice) : ℝ := L.gram.det.re / (L.discScale : ℝ)

/-- Under `Even L.rank`, `2 * halfRankParam L = L.rank` holds without remainder. -/
theorem two_mul_halfRankParam (L : HermitianLattice) (heven : Even L.rank) :
    2 * halfRankParam L = L.rank := Nat.two_mul_div_two_of_even heven

/-- Every admissible positive-definite Hermitian lattice has strictly positive real Gram
determinant `0 < Re(det H_L)` and strictly positive `normalizedGramDet L`. -/
theorem det_re_pos_of_definite (L : HermitianLattice) (hL : IsDefiniteLattice L) :
    0 < L.gram.det.re ∧ (L.discScale : ℝ) ≠ 0 ∧ 0 < normalizedGramDet L := by
  have hdet_pos : 0 < L.gram.det.re := (Complex.pos_iff.mp hL.2.2.2.1.det_pos).1
  have hdisc_pos : (0 : ℝ) < (L.discScale : ℝ) := by
    have := hL.2.2.1
    exact_mod_cast (by omega : 0 < L.discScale)
  exact ⟨hdet_pos, hdisc_pos.ne', div_pos hdet_pos hdisc_pos⟩

/-- Hermitian quadratic value `xᴴ H_L x = star x ⬝ᵥ (H_L *ᵥ x)` on `ℂ^m`. -/
@[expose] def hermQuadVal {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (x : Fin m → ℂ) : ℂ :=
  star x ⬝ᵥ H.mulVec x
@[scoped simp] lemma hermQuadVal_zero {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    hermQuadVal H 0 = 0 := by simp [hermQuadVal]

/-- Genus-`r` Hermitian moment matrix `Xᴴ H_L X ∈ M_r(ℂ)` for `X ∈ M_{m × r}(ℂ)`. -/
@[expose] def hermMoment {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (X : Matrix (Fin m) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ := Xᴴ * H * X
@[scoped simp] lemma hermMoment_zero {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    hermMoment H (0 : Matrix (Fin m) (Fin r) ℂ) = 0 := by simp [hermMoment]

/-- Column concatenation `(X₁ | x_r) ∈ M_{m × (s + 1)}(ℂ)` on `Fin (s + 1)`. -/
@[expose] def succAppendCol {m s : ℕ} (X₁ : Matrix (Fin m) (Fin s) ℂ) (xr : Fin m → ℂ) :
    Matrix (Fin m) (Fin (s + 1)) ℂ :=
  Matrix.of fun i j ↦ if hj : j.1 < s then X₁ i ⟨j.1, hj⟩ else xr i
@[scoped simp] lemma succAppendCol_last {m s : ℕ} (X₁ : Matrix (Fin m) (Fin s) ℂ)
    (xr : Fin m → ℂ) (i : Fin m) : succAppendCol X₁ xr i (Fin.last s) = xr i := by
  simp [succAppendCol]

/-- Column concatenation `(X₁ | x_r) ∈ M_{m × r}(ℂ)` under `1 ≤ r`. -/
@[expose] def appendLastCol {m r : ℕ} (hr : 1 ≤ r) (X₁ : Matrix (Fin m) (Fin (r - 1)) ℂ)
    (xr : Fin m → ℂ) : Matrix (Fin m) (Fin r) ℂ :=
  (succAppendCol X₁ xr).submatrix id (klingenStepEquiv hr)

/-- Exact moment-trace splitting along the Klingen boundary ray:
`tr((X₁ | x_r)ᴴ H (X₁ | x_r) · diag(Z₁, i t)) = tr((X₁ᴴ H X₁) Z₁) + (x_rᴴ H x_r) (i t)`. -/
theorem trace_moment_klingenRay {m r : ℕ} (hr : 1 ≤ r)
    (H : Matrix (Fin m) (Fin m) ℂ) (X₁ : Matrix (Fin m) (Fin (r - 1)) ℂ)
    (xr : Fin m → ℂ) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (t : ℝ) :
    Matrix.trace (hermMoment H (appendLastCol hr X₁ xr) * klingenRay hr Z₁ t) =
      Matrix.trace (hermMoment H X₁ * Z₁) + hermQuadVal H xr * (Complex.I * (t : ℂ)) := by
  have hmom : hermMoment H (appendLastCol hr X₁ xr) =
      (hermMoment H (succAppendCol X₁ xr)).submatrix
        (klingenStepEquiv hr) (klingenStepEquiv hr) := by
    ext i j
    simp [hermMoment, appendLastCol, Matrix.mul_apply]
  have hmul : hermMoment H (appendLastCol hr X₁ xr) * klingenRay hr Z₁ t =
      (hermMoment H (succAppendCol X₁ xr) * succRay Z₁ t).submatrix
        (klingenStepEquiv hr) (klingenStepEquiv hr) := by
    rw [hmom]
    ext i j
    simp only [klingenRay, Matrix.mul_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp (klingenStepEquiv hr)
      (fun k ↦ hermMoment H (succAppendCol X₁ xr) (klingenStepEquiv hr i) k *
        succRay Z₁ t k (klingenStepEquiv hr j))
  rw [hmul]
  have htr : Matrix.trace ((hermMoment H (succAppendCol X₁ xr) * succRay Z₁ t).submatrix
        (klingenStepEquiv hr) (klingenStepEquiv hr)) =
      Matrix.trace (hermMoment H (succAppendCol X₁ xr) * succRay Z₁ t) :=
    Equiv.sum_comp (klingenStepEquiv hr)
      (fun k ↦ (hermMoment H (succAppendCol X₁ xr) * succRay Z₁ t) k k)
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, succRay_last_castSucc, mul_zero, add_zero,
      succRay_castSucc_castSucc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    simp [hermMoment, succAppendCol, i.isLt, j.isLt, Matrix.mul_apply]
  · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, succRay_castSucc_last, mul_zero,
      Finset.sum_const_zero, zero_add, succRay_last_last]
    congr 1
    simp only [hermMoment, hermQuadVal, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Matrix.conjTranspose_apply, succAppendCol_last, Pi.star_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Single Hermitian theta summand `exp(2π i · tr((Xᴴ H X) Z))`. -/
@[expose] def thetaSummand {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin m) (Fin r) ℂ) (Z : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Matrix.trace (hermMoment H X * Z))

@[scoped simp] lemma thetaSummand_zero_mat {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (Z : Matrix (Fin r) (Fin r) ℂ) :
    thetaSummand H (0 : Matrix (Fin m) (Fin r) ℂ) Z = 1 := by simp [thetaSummand]

/-- Genus-`r` Hermitian lattice theta series over a finite configuration set `S ⊆ M_{m × r}(ℂ)`. -/
@[expose] def thetaSeries {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (S : Finset (Matrix (Fin m) (Fin r) ℂ)) (Z : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  ∑ X ∈ S, thetaSummand H X Z

/-- Product lattice configuration set `(X₁ | x_r)` built from `S₁` and last-column shell `S_col`
under `1 ≤ r`. -/
@[expose] def prodLatticeShell {m r : ℕ} (hr : 1 ≤ r)
    (S₁ : Finset (Matrix (Fin m) (Fin (r - 1)) ℂ))
    (S_col : Finset (Fin m → ℂ)) : Finset (Matrix (Fin m) (Fin r) ℂ) :=
  (S₁ ×ˢ S_col).image (fun p ↦ appendLastCol hr p.1 p.2)

private lemma appendLastCol_injective {m r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (fun p : Matrix (Fin m) (Fin (r - 1)) ℂ × (Fin m → ℂ) ↦
      appendLastCol hr p.1 p.2) := by
  intro ⟨A₁, a⟩ ⟨B₁, b⟩ hab
  have hsub : succAppendCol A₁ a = succAppendCol B₁ b := by
    ext i j
    simpa [appendLastCol] using congrFun (congrFun hab i) ((klingenStepEquiv hr).symm j)
  refine Prod.ext ?_ ?_
  · ext i j
    simpa [succAppendCol, j.isLt] using congrFun (congrFun hsub i) (Fin.castSucc j)
  · ext i
    simpa [succAppendCol] using congrFun (congrFun hsub i) (Fin.last (r - 1))

/-- Factorization of `thetaSummand` along `klingenRay`: the `(X₁ | x_r)` term splits into the
genus-`(r - 1)` summand at `X₁` times `exp(2π i · (x_rᴴ H x_r) · (i t))`. -/
theorem thetaSummand_klingenRay {m r : ℕ} (hr : 1 ≤ r) (H : Matrix (Fin m) (Fin m) ℂ)
    (X₁ : Matrix (Fin m) (Fin (r - 1)) ℂ) (xr : Fin m → ℂ)
    (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (t : ℝ) :
    thetaSummand H (appendLastCol hr X₁ xr) (klingenRay hr Z₁ t) =
      thetaSummand H X₁ Z₁ *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (hermQuadVal H xr * (Complex.I * (t : ℂ)))) := by
  simp only [thetaSummand, trace_moment_klingenRay hr H X₁ xr Z₁ t, mul_add, Complex.exp_add]

/-- Positive-definiteness forces exponential decay `exp(2π i (x_rᴴ H x_r)(i t)) → 0` as `t → +∞`
for every nonzero last column `xr ≠ 0`. -/
theorem tendsto_thetaLastCol_zero {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosDef)
    {xr : Fin m → ℂ} (hxr : xr ≠ 0) :
    Tendsto (fun t : ℝ ↦
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (hermQuadVal H xr * (Complex.I * (t : ℂ)))))
      atTop (𝓝 0) := by
  obtain ⟨_, hpos⟩ := Matrix.posDef_iff_dotProduct_mulVec.mp hH
  have hval_pos : 0 < hermQuadVal H xr := hpos hxr
  have him0 : (hermQuadVal H xr).im = 0 := (Complex.pos_iff.mp hval_pos).2.symm
  have hre_pos : 0 < (hermQuadVal H xr).re := (Complex.pos_iff.mp hval_pos).1
  let q : ℝ := (hermQuadVal H xr).re
  have hq_eq : hermQuadVal H xr = (q : ℂ) := Complex.ext rfl (by simp [him0])
  have hexp_eq : ∀ t : ℝ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (hermQuadVal H xr * (Complex.I * (t : ℂ)))) =
        ((Real.exp (-(2 * Real.pi * q) * t) : ℝ) : ℂ) := fun t ↦ by
    rw [hq_eq, Complex.ofReal_exp]
    congr 1
    calc
      2 * (Real.pi : ℂ) * Complex.I * ((q : ℂ) * (Complex.I * (t : ℂ)))
          = (2 * (Real.pi : ℂ) * (q : ℂ) * (t : ℂ)) * (Complex.I * Complex.I) := by ring
      _ = ((-(2 * Real.pi * q) * t : ℝ) : ℂ) := by
        rw [Complex.I_mul_I]
        push_cast
        ring
  have hneg : -(2 * Real.pi * q) < 0 := by
    linarith [mul_pos (mul_pos two_pos Real.pi_pos) hre_pos]
  have hreal : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * Real.pi * q) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)
  have hcpx : Tendsto (fun t : ℝ ↦ ((Real.exp (-(2 * Real.pi * q) * t) : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
  exact hcpx.congr (fun t ↦ (hexp_eq t).symm)

/-- Exact Hermitian theta genus-lowering theorem (`Φ_r(Θ_{r, L}) = Θ_{r-1, L}`): for any
admissible positive-definite Hermitian lattice `L`, genus `2 ≤ r`, and product shell
`prodLatticeShell hr S₁ S_col` with `0 ∈ S_col`, every `xr ≠ 0` term decays to `0` and only the
`xr = 0` slice survives. -/
theorem rayLimit_thetaSeries (L : HermitianLattice) (hL : IsDefiniteLattice L)
    {r : ℕ} (hr : 2 ≤ r) (S₁ : Finset (Matrix (Fin L.rank) (Fin (r - 1)) ℂ))
    (S_col : Finset (Fin L.rank → ℂ)) (h0 : (0 : Fin L.rank → ℂ) ∈ S_col) :
    HasRayLimit (by omega : 1 ≤ r)
      (thetaSeries L.gram (prodLatticeShell (by omega : 1 ≤ r) S₁ S_col))
      (thetaSeries L.gram S₁) := by
  classical
  intro Z₁
  have hsum_eq : ∀ t : ℝ,
      thetaSeries L.gram (prodLatticeShell (by omega : 1 ≤ r) S₁ S_col)
        (klingenRay (by omega : 1 ≤ r) Z₁ t) =
        ∑ p ∈ S₁ ×ˢ S_col,
          thetaSummand L.gram (appendLastCol (by omega : 1 ≤ r) p.1 p.2)
            (klingenRay (by omega : 1 ≤ r) Z₁ t) := fun _ ↦
    Finset.sum_image (fun a _ b _ hab ↦ appendLastCol_injective (by omega : 1 ≤ r) hab)
  simp only [hsum_eq]
  have htarget : thetaSeries L.gram S₁ Z₁ =
      ∑ p ∈ S₁ ×ˢ S_col, (if p.2 = 0 then thetaSummand L.gram p.1 Z₁ else 0) := by
    rw [Finset.sum_product]
    unfold thetaSeries
    apply Finset.sum_congr rfl
    intro X₁ _
    simp [h0]
  rw [htarget]
  apply tendsto_sum_finset
  rintro ⟨X₁, xr⟩ _
  simp only [thetaSummand_klingenRay (by omega : 1 ≤ r) L.gram X₁ xr Z₁]
  by_cases hxr : xr = 0
  · subst hxr
    simp only [↓reduceIte, hermQuadVal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one]
    exact tendsto_const_nhds
  · simp only [hxr, ↓reduceIte]
    simpa using (tendsto_const_nhds (x := thetaSummand L.gram X₁ Z₁)).mul
      (tendsto_thetaLastCol_zero hL.2.2.2.1 hxr)

/-- Operator form of Hermitian theta genus lowering: `siegelPhi_r(Θ_{r, L}) = Θ_{r-1, L}`. -/
theorem siegelPhi_thetaSeries (L : HermitianLattice) (hL : IsDefiniteLattice L)
    {r : ℕ} (hr : 2 ≤ r) (S₁ : Finset (Matrix (Fin L.rank) (Fin (r - 1)) ℂ))
    (S_col : Finset (Fin L.rank → ℂ)) (h0 : (0 : Fin L.rank → ℂ) ∈ S_col) :
    siegelPhi (by omega : 1 ≤ r)
      (thetaSeries L.gram (prodLatticeShell (by omega : 1 ≤ r) S₁ S_col)) =
      thetaSeries L.gram S₁ :=
  siegelPhi_eq_of_limit (rayLimit_thetaSeries L hL hr S₁ S_col h0)

/-- Genus-`0` normalization `Θ_{0, L} = 1` on the singleton zero shell `{0}`. -/
@[scoped simp] lemma thetaSeries_genus_zero (L : HermitianLattice)
    (Z₀ : Matrix (Fin 0) (Fin 0) ℂ) :
    thetaSeries L.gram ({0} : Finset (Matrix (Fin L.rank) (Fin 0) ℂ)) Z₀ = 1 := by
  simp [thetaSeries]

/-! ### 3. Hermitian Siegel–Weil Discrepancy Induction and Joint Cusp Kernel -/

/-- Single-lattice genus-`r` Siegel–Weil discrepancy `Δ_r = E_r - Θ_r`. -/
@[expose] def siegelWeilDiff {r : ℕ} (E Θ : Matrix (Fin r) (Fin r) ℂ → ℂ)
    (Z : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  E Z - Θ Z

@[scoped simp] lemma siegelWeilDiff_self {r : ℕ} (F : Matrix (Fin r) (Fin r) ℂ → ℂ) :
    siegelWeilDiff F F = 0 := by
  funext Z
  simp [siegelWeilDiff]

/-- Vanishing of `siegelWeilDiff E Θ` is equivalent to the exact identity `E = Θ`. -/
theorem siegelWeilDiff_eq_zero {r : ℕ} {E Θ : Matrix (Fin r) (Fin r) ℂ → ℂ} :
    siegelWeilDiff E Θ = 0 ↔ E = Θ := by
  constructor
  · intro h
    funext Z
    exact sub_eq_zero.mp (congrFun h Z)
  · rintro rfl
    exact siegelWeilDiff_self E

/-- Exact `Φ`-lowering of the single-lattice Siegel–Weil discrepancy `Δ_r = E_r - Θ_r`. -/
theorem siegelPhi_swDiff {r : ℕ} (hr : 2 ≤ r)
    {E₁ Θ₁ : Matrix (Fin r) (Fin r) ℂ → ℂ}
    {E₀ Θ₀ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ → ℂ}
    (hE : HasRayLimit (by omega : 1 ≤ r) E₁ E₀)
    (hΘ : HasRayLimit (by omega : 1 ≤ r) Θ₁ Θ₀) :
    HasRayLimit (by omega : 1 ≤ r) (siegelWeilDiff E₁ Θ₁) (siegelWeilDiff E₀ Θ₀) ∧
      siegelPhi (by omega : 1 ≤ r) (siegelWeilDiff E₁ Θ₁) = siegelWeilDiff E₀ Θ₀ :=
  ⟨hE.sub hΘ, siegelPhi_eq_of_limit (hE.sub hΘ)⟩

/-- Pure-data carrier for a Hermitian lattice genus packet of size `packetSize` with
reciprocal-automorphism mass weights `massWeight`. -/
structure GenusMassPacket where
  /-- Number of lattice classes in the genus packet (`2 ≤ packetSize`). -/
  packetSize : ℕ
  /-- Positive reciprocal-automorphism mass weights `w_i`. -/
  massWeight : Fin packetSize → ℝ

/-- Total genus mass `∑_i w_i` of a `GenusMassPacket`. -/
@[expose] def totalGenusMass (P : GenusMassPacket) : ℝ :=
  ∑ i : Fin P.packetSize, P.massWeight i

/-- Positivity predicate (`2 ≤ packetSize`, `0 < w_i`, and `0 < ∑ w_i`) for a `GenusMassPacket`. -/
@[expose] def IsPosMass (P : GenusMassPacket) : Prop :=
  2 ≤ P.packetSize ∧ (∀ i, 0 < P.massWeight i) ∧ 0 < totalGenusMass P

/-- Siegel–Minkowski genus-averaged theta series `(∑_i w_i)⁻¹ ∑_i w_i Θ_{r, i}`. -/
@[expose] def genusAvgTheta (P : GenusMassPacket) {r : ℕ}
    (Θ : Fin P.packetSize → Matrix (Fin r) (Fin r) ℂ → ℂ)
    (Z : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  ((totalGenusMass P : ℂ)⁻¹) * ∑ i : Fin P.packetSize, (P.massWeight i : ℂ) * Θ i Z

/-- Genus-averaged Siegel–Weil discrepancy `Δ_{r, gen} = E_r - Θ_{r, gen}`. -/
@[expose] def genusSwDiff (P : GenusMassPacket) {r : ℕ}
    (E : Matrix (Fin r) (Fin r) ℂ → ℂ)
    (Θ : Fin P.packetSize → Matrix (Fin r) (Fin r) ℂ → ℂ)
    (Z : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  E Z - genusAvgTheta P Θ Z

/-- Under `0 < totalGenusMass P`, the mass denominator is nonzero and `genusAvgTheta` preserves
every constant `c ∈ ℂ` (in particular normalizing genus `0` to `1`). -/
theorem genusAvgTheta_const (P : GenusMassPacket) (hmass : 0 < totalGenusMass P)
    {r : ℕ} (c : ℂ) (Z : Matrix (Fin r) (Fin r) ℂ) :
    (totalGenusMass P : ℂ) ≠ 0 ∧ genusAvgTheta P (fun _ _ ↦ c) Z = c := by
  have hne : (totalGenusMass P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmass.ne'
  refine ⟨hne, ?_⟩
  unfold genusAvgTheta
  rw [← Finset.sum_mul]
  have hsum : (∑ i : Fin P.packetSize, (P.massWeight i : ℂ)) = (totalGenusMass P : ℂ) := by
    simp [totalGenusMass]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Exact `Φ`-lowering of `genusAvgTheta` and `genusSwDiff` across genera (`2 ≤ r`) under positive
total genus mass `0 < totalGenusMass P`. -/
theorem siegelPhi_genusSwDiff (P : GenusMassPacket) (hP : IsPosMass P)
    {r : ℕ} (hr : 2 ≤ r)
    {E₁ : Matrix (Fin r) (Fin r) ℂ → ℂ}
    {E₀ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ → ℂ}
    {Θ₁ : Fin P.packetSize → Matrix (Fin r) (Fin r) ℂ → ℂ}
    {Θ₀ : Fin P.packetSize → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ → ℂ}
    (hE : HasRayLimit (by omega : 1 ≤ r) E₁ E₀)
    (hΘ : ∀ i, HasRayLimit (by omega : 1 ≤ r) (Θ₁ i) (Θ₀ i)) :
    HasRayLimit (by omega : 1 ≤ r) (genusSwDiff P E₁ Θ₁) (genusSwDiff P E₀ Θ₀) ∧
      siegelPhi (by omega : 1 ≤ r) (genusSwDiff P E₁ Θ₁) = genusSwDiff P E₀ Θ₀ ∧
      (totalGenusMass P : ℂ) ≠ 0 := by
  have hsum := hasRayLimit_finset_sum (by omega : 1 ≤ r) Finset.univ
    (fun i Z ↦ (P.massWeight i : ℂ) * Θ₁ i Z)
    (fun i Z₁ ↦ (P.massWeight i : ℂ) * Θ₀ i Z₁)
    (fun i _ ↦ (hΘ i).smul (P.massWeight i : ℂ))
  have hne : (totalGenusMass P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.2.2.ne'
  have hdiff := hE.sub (hsum.smul ((totalGenusMass P : ℂ)⁻¹))
  exact ⟨hdiff, siegelPhi_eq_of_limit hdiff, hne⟩

/-- Cusp-translated Siegel `Φ_{[c]}` operator applying `siegelPhi` after a `ℂ`-linear cusp slash
endomorphism `slash c`. -/
@[expose] def cuspPhi {CuspIdx : Type*} {r : ℕ} (hr : 1 ≤ r)
    (slash : CuspIdx → ((Matrix (Fin r) (Fin r) ℂ → ℂ) →ₗ[ℂ] (Matrix (Fin r) (Fin r) ℂ → ℂ)))
    (c : CuspIdx) (F : Matrix (Fin r) (Fin r) ℂ → ℂ) :
    Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ → ℂ :=
  siegelPhi hr (slash c F)

@[scoped simp] lemma cuspPhi_zero {CuspIdx : Type*} {r : ℕ} (hr : 1 ≤ r)
    (slash : CuspIdx → ((Matrix (Fin r) (Fin r) ℂ → ℂ) →ₗ[ℂ] (Matrix (Fin r) (Fin r) ℂ → ℂ)))
    (c : CuspIdx) : cuspPhi hr slash c 0 = 0 := by simp [cuspPhi]

/-- Predicate asserting that `F` admits convergent boundary ray limits across all cusps
`c : CuspIdx`. -/
@[expose] def HasCuspLimits {CuspIdx : Type*} {r : ℕ} (hr : 1 ≤ r)
    (slash : CuspIdx → ((Matrix (Fin r) (Fin r) ℂ → ℂ) →ₗ[ℂ] (Matrix (Fin r) (Fin r) ℂ → ℂ)))
    (F : Matrix (Fin r) (Fin r) ℂ → ℂ) : Prop :=
  ∀ c : CuspIdx, ∃ G, HasRayLimit hr (slash c F) G

/-- Joint cusp-kernel predicate characterizing cusp forms as functions whose cusp-translated
boundary limits vanish across every cusp `c : CuspIdx`. -/
@[expose] def IsJointKer {CuspIdx : Type*} {r : ℕ} (hr : 1 ≤ r)
    (slash : CuspIdx → ((Matrix (Fin r) (Fin r) ℂ → ℂ) →ₗ[ℂ] (Matrix (Fin r) (Fin r) ℂ → ℂ)))
    (F : Matrix (Fin r) (Fin r) ℂ → ℂ) : Prop :=
  ∀ c : CuspIdx, HasRayLimit hr (slash c F) 0

/-- Joint-kernel characterization: for any `F` admitting boundary limits at all cusps,
`IsJointKer` holds if and only if `cuspPhi hr slash c F = 0` for every `c : CuspIdx`. -/
theorem isJointKer_iff {CuspIdx : Type*} {r : ℕ} (hr : 1 ≤ r)
    (slash : CuspIdx → ((Matrix (Fin r) (Fin r) ℂ → ℂ) →ₗ[ℂ] (Matrix (Fin r) (Fin r) ℂ → ℂ)))
    {F : Matrix (Fin r) (Fin r) ℂ → ℂ} (hlim : HasCuspLimits hr slash F) :
    IsJointKer hr slash F ↔ ∀ c : CuspIdx, cuspPhi hr slash c F = 0 := by
  constructor
  · exact fun hker c ↦ siegelPhi_eq_of_limit (hker c)
  · intro hzero c
    obtain ⟨G, hG⟩ := hlim c
    have hGc : cuspPhi hr slash c F = G := siegelPhi_eq_of_limit hG
    rw [hzero c] at hGc
    rwa [← hGc] at hG

/-- Positive finite cusp cardinality `0 < Nat.card CuspIdx` and joint-kernel equivalence across a
nonempty finite cusp representative set `[Finite CuspIdx] [Nonempty CuspIdx]`. -/
theorem cuspCount_pos (CuspIdx : Type*) [Finite CuspIdx] [Nonempty CuspIdx] {r : ℕ} (hr : 1 ≤ r)
    (slash : CuspIdx → ((Matrix (Fin r) (Fin r) ℂ → ℂ) →ₗ[ℂ] (Matrix (Fin r) (Fin r) ℂ → ℂ)))
    {F : Matrix (Fin r) (Fin r) ℂ → ℂ} (hlim : HasCuspLimits hr slash F) :
    0 < Nat.card CuspIdx ∧
      (IsJointKer hr slash F ↔ ∀ c : CuspIdx, cuspPhi hr slash c F = 0) :=
  ⟨Nat.card_pos, isJointKer_iff hr slash hlim⟩

/-- `ℂ`-submodule of Hermitian cusp forms defined as the joint kernel of cusp-translated boundary
ray limits across `CuspIdx`. -/
def cuspFormSubmod {CuspIdx : Type*} {r : ℕ} (hr : 1 ≤ r)
    (slash : CuspIdx → ((Matrix (Fin r) (Fin r) ℂ → ℂ) →ₗ[ℂ] (Matrix (Fin r) (Fin r) ℂ → ℂ))) :
    Submodule ℂ (Matrix (Fin r) (Fin r) ℂ → ℂ) where
  carrier := {F | IsJointKer hr slash F}
  zero_mem' c := by
    rw [map_zero]
    exact hasRayLimit_const hr 0
  add_mem' {F₁ F₂} h₁ h₂ c := by
    rw [map_add]
    simpa using (h₁ c).add (h₂ c)
  smul_mem' a {F} hF c := by
    rw [map_smul]
    simpa using (hF c).smul a

@[scoped simp] lemma mem_cuspFormSubmod {CuspIdx : Type*} {r : ℕ} (hr : 1 ≤ r)
    (slash : CuspIdx → ((Matrix (Fin r) (Fin r) ℂ → ℂ) →ₗ[ℂ] (Matrix (Fin r) (Fin r) ℂ → ℂ)))
    (F : Matrix (Fin r) (Fin r) ℂ → ℂ) :
    F ∈ cuspFormSubmod hr slash ↔ IsJointKer hr slash F :=
  Iff.rfl

/-- Graded ideal property of Hermitian cusp forms: multiplying any `F ∈ cuspFormSubmod` by an
arbitrary modular form `M` admitting finite boundary limits at every cusp produces a cusp form. -/
theorem mul_mem_cuspFormSubmod {CuspIdx : Type*} {r : ℕ} (hr : 1 ≤ r)
    (slash₁ slash₂ slash₁₂ :
      CuspIdx → ((Matrix (Fin r) (Fin r) ℂ → ℂ) →ₗ[ℂ] (Matrix (Fin r) (Fin r) ℂ → ℂ)))
    {F M : Matrix (Fin r) (Fin r) ℂ → ℂ}
    (hmul : ∀ c Z, slash₁₂ c (F * M) Z = slash₁ c F Z * slash₂ c M Z)
    (hF : F ∈ cuspFormSubmod hr slash₁)
    (hM : HasCuspLimits hr slash₂ M) :
    F * M ∈ cuspFormSubmod hr slash₁₂ := by
  intro c
  obtain ⟨Gc, hGc⟩ := hM c
  have hprod : HasRayLimit hr (fun Z ↦ slash₁ c F Z * slash₂ c M Z) (0 * Gc) :=
    (hF c).mul hGc
  rw [zero_mul] at hprod
  intro Z₁
  simpa [hmul c] using hprod Z₁

/-- Multi-cusp direct-sum Eisenstein-plus-cusp decomposition across `[Fintype CuspIdx]`: given
biorthogonal cusp Eisenstein lifts `liftCusp c`, every form `F` with cusp boundary limits `G c`
decomposes into `∑ c, liftCusp c (G c)` plus a cusp form in `cuspFormSubmod`, with trivial
intersection between Eisenstein lifts and `cuspFormSubmod`. -/
theorem multiCusp_eisen_split {CuspIdx : Type*} [Fintype CuspIdx] [DecidableEq CuspIdx]
    {r : ℕ} (hr : 1 ≤ r)
    (slash : CuspIdx → ((Matrix (Fin r) (Fin r) ℂ → ℂ) →ₗ[ℂ] (Matrix (Fin r) (Fin r) ℂ → ℂ)))
    (liftCusp : CuspIdx →
      (Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ → ℂ) → (Matrix (Fin r) (Fin r) ℂ → ℂ))
    (hbiorth : ∀ c c' (G : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ → ℂ),
      HasRayLimit hr (slash c' (liftCusp c G)) (if c' = c then G else 0))
    {F : Matrix (Fin r) (Fin r) ℂ → ℂ}
    {G : CuspIdx → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ → ℂ}
    (hFG : ∀ c, HasRayLimit hr (slash c F) (G c)) :
    F - (∑ c : CuspIdx, liftCusp c (G c)) ∈ cuspFormSubmod hr slash ∧
      ((∑ c : CuspIdx, liftCusp c (G c)) ∈ cuspFormSubmod hr slash → ∀ c, G c = 0) := by
  have heis_lim : ∀ c' : CuspIdx,
      HasRayLimit hr (slash c' (∑ c : CuspIdx, liftCusp c (G c))) (G c') := by
    intro c'
    rw [map_sum]
    have hsum := hasRayLimit_finset_sum hr Finset.univ
      (fun c ↦ slash c' (liftCusp c (G c)))
      (fun c ↦ if c' = c then G c else 0)
      (fun c _ ↦ hbiorth c c' (G c))
    intro Z₁
    have hZ := hsum Z₁
    dsimp only at hZ
    have hite : (∑ a : CuspIdx, (if c' = a then G a else 0) Z₁) = G c' Z₁ := by
      have hfn : ∀ a : CuspIdx,
          (if c' = a then G a else 0) Z₁ = if c' = a then G a Z₁ else 0 := fun a ↦ by
        by_cases hca : c' = a
        · simp [hca]
        · simp [hca]
      simp [hfn]
    rw [hite] at hZ
    simpa [Finset.sum_apply] using hZ
  refine ⟨?_, ?_⟩
  · intro c'
    rw [map_sub]
    simpa using (hFG c').sub (heis_lim c')
  · intro hker c
    have h0 := siegelPhi_eq_of_limit (hker c)
    have hG := siegelPhi_eq_of_limit (heis_lim c)
    exact hG.symm.trans h0

/-- Finite-genus induction theorem for the Hermitian Siegel–Weil discrepancy: if `E_0(0) = Θ_0(0)`
at genus `0`, cusp-translated discrepancies lower across `1 ≤ s ≤ r`, and every cusp-form
discrepancy in `1 ≤ s ≤ r` vanishes, then `siegelWeilDiff (E r) (Θ r) = 0` and `E r = Θ r`. -/
theorem siegelWeil_tower_eq_zero {r : ℕ} (CuspIdx : ℕ → Type*)
    (E Θ : ∀ s : ℕ, Matrix (Fin s) (Fin s) ℂ → ℂ)
    (slash : ∀ s, CuspIdx s →
      ((Matrix (Fin s) (Fin s) ℂ → ℂ) →ₗ[ℂ] (Matrix (Fin s) (Fin s) ℂ → ℂ)))
    (pull : ∀ s, CuspIdx s →
      ((Matrix (Fin (s - 1)) (Fin (s - 1)) ℂ → ℂ) →ₗ[ℂ]
        (Matrix (Fin (s - 1)) (Fin (s - 1)) ℂ → ℂ)))
    (hbase : E 0 0 = Θ 0 0)
    (hstep : ∀ s (hs : 1 ≤ s), s ≤ r → ∀ c : CuspIdx s,
      HasRayLimit hs (slash s c (siegelWeilDiff (E s) (Θ s)))
        (pull s c (siegelWeilDiff (E (s - 1)) (Θ (s - 1)))))
    (hcusp : ∀ s (hs : 1 ≤ s), s ≤ r →
      siegelWeilDiff (E s) (Θ s) ∈ cuspFormSubmod hs (slash s) →
        siegelWeilDiff (E s) (Θ s) = 0) :
    siegelWeilDiff (E r) (Θ r) = 0 ∧ E r = Θ r := by
  have hind : ∀ s : ℕ, s ≤ r → siegelWeilDiff (E s) (Θ s) = 0 := by
    intro s
    induction s with
    | zero =>
      intro _
      funext Z₀
      rw [Subsingleton.elim Z₀ 0]
      exact sub_eq_zero.mpr hbase
    | succ n ih =>
      intro hnr
      apply hcusp (n + 1) (Nat.succ_pos n) hnr
      intro c
      have hprev : siegelWeilDiff (E n) (Θ n) = 0 := ih (by omega)
      simpa [hprev] using hstep (n + 1) (Nat.succ_pos n) hnr c
  have hr0 := hind r le_rfl
  exact ⟨hr0, siegelWeilDiff_eq_zero.mp hr0⟩

/-- Finite-genus induction for the genus-averaged Siegel–Weil discrepancy `Δ_{r, gen} = 0` under
positive total genus mass `IsPosMass P`. -/
theorem genusSw_tower_eq_zero {r : ℕ} (P : GenusMassPacket) (hP : IsPosMass P)
    (CuspIdx : ℕ → Type*)
    (E : ∀ s : ℕ, Matrix (Fin s) (Fin s) ℂ → ℂ)
    (Θ : Fin P.packetSize → ∀ s : ℕ, Matrix (Fin s) (Fin s) ℂ → ℂ)
    (slash : ∀ s, CuspIdx s →
      ((Matrix (Fin s) (Fin s) ℂ → ℂ) →ₗ[ℂ] (Matrix (Fin s) (Fin s) ℂ → ℂ)))
    (pull : ∀ s, CuspIdx s →
      ((Matrix (Fin (s - 1)) (Fin (s - 1)) ℂ → ℂ) →ₗ[ℂ]
        (Matrix (Fin (s - 1)) (Fin (s - 1)) ℂ → ℂ)))
    (hE0 : E 0 0 = 1) (hΘ0 : ∀ i, Θ i 0 0 = 1)
    (hstep : ∀ s (hs : 1 ≤ s), s ≤ r → ∀ c : CuspIdx s,
      HasRayLimit hs (slash s c (genusSwDiff P (E s) (fun i ↦ Θ i s)))
        (pull s c (genusSwDiff P (E (s - 1)) (fun i ↦ Θ i (s - 1)))))
    (hcusp : ∀ s (hs : 1 ≤ s), s ≤ r →
      genusSwDiff P (E s) (fun i ↦ Θ i s) ∈ cuspFormSubmod hs (slash s) →
        genusSwDiff P (E s) (fun i ↦ Θ i s) = 0) :
    genusSwDiff P (E r) (fun i ↦ Θ i r) = 0 ∧
      E r = genusAvgTheta P (fun i ↦ Θ i r) := by
  have hbase : E 0 0 = genusAvgTheta P (fun i ↦ Θ i 0) 0 := by
    have hconst : genusAvgTheta P (fun i ↦ Θ i 0) 0 =
        genusAvgTheta P (fun _ _ ↦ (1 : ℂ)) (0 : Matrix (Fin 0) (Fin 0) ℂ) := by
      unfold genusAvgTheta
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      dsimp only
      rw [hΘ0 i]
    rw [hconst, (genusAvgTheta_const P hP.2.2 1 (0 : Matrix (Fin 0) (Fin 0) ℂ)).2, hE0]
  exact siegelWeil_tower_eq_zero CuspIdx E (fun s ↦ genusAvgTheta P (fun i ↦ Θ i s))
    slash pull hbase hstep hcusp

/-! ### 4. Internal Multi-Genus Realizations and Sharpness Counterexamples -/

private def choleskyUpper (m shift : ℕ) (offDiag : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦
    if i = j then ((i.1 + shift : ℕ) : ℂ) else if i < j then offDiag else 0

private theorem isUpperTri_choleskyUpper (m shift : ℕ) (offDiag : ℂ) :
    (choleskyUpper m shift offDiag).IsUpperTriangular ∧
      (choleskyUpper m shift offDiag).det = ∏ i : Fin m, ((i.1 + shift : ℕ) : ℂ) := by
  have htri : (choleskyUpper m shift offDiag).IsUpperTriangular := fun i j hij ↦ by
    change j < i at hij
    simp [choleskyUpper, ne_of_gt hij, not_lt_of_gt hij]
  refine ⟨htri, ?_⟩
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [choleskyUpper]

private def choleskyGram (m shift : ℕ) (offDiag : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  (choleskyUpper m shift offDiag)ᴴ * choleskyUpper m shift offDiag

private theorem posDef_choleskyGram (m : ℕ) {shift : ℕ} (hshift : 1 ≤ shift) (offDiag : ℂ) :
    (choleskyGram m shift offDiag).PosDef ∧ IsUnit (choleskyGram m shift offDiag).det := by
  have hBdet : (choleskyUpper m shift offDiag).det ≠ 0 := by
    rw [(isUpperTri_choleskyUpper m shift offDiag).2, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ by exact_mod_cast (by omega : i.1 + shift ≠ 0)
  have hGdet : (choleskyGram m shift offDiag).det ≠ 0 := by
    unfold choleskyGram
    rw [Matrix.det_mul, Matrix.det_conjTranspose]
    exact mul_ne_zero (star_ne_zero.mpr hBdet) hBdet
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self (choleskyUpper m shift offDiag)
  exact ⟨hpsd.posDef_iff_det_ne_zero.mpr hGdet, isUnit_iff_ne_zero.mpr hGdet⟩

private def hermLat4 : HermitianLattice :=
  { rank := 4, discScale := 3, gram := choleskyGram 4 2 (1 + Complex.I) }
private def hermLat6 : HermitianLattice :=
  { rank := 6, discScale := 5, gram := choleskyGram 6 3 (1 + 2 * Complex.I) }
private def hermLat8 : HermitianLattice :=
  { rank := 8, discScale := 7, gram := choleskyGram 8 4 (2 + Complex.I) }

example : IsDefiniteLattice hermLat4 ∧
    halfRankParam hermLat4 = 2 ∧ 0 < normalizedGramDet hermLat4 := by
  have hpd := posDef_choleskyGram 4 (by decide : 1 ≤ 2) (1 + Complex.I)
  have hdef : IsDefiniteLattice hermLat4 := ⟨by decide, ⟨2, rfl⟩, by decide, hpd.1, hpd.2⟩
  exact ⟨hdef, rfl, (det_re_pos_of_definite hermLat4 hdef).2.2⟩
example : IsDefiniteLattice hermLat6 ∧
    halfRankParam hermLat6 = 3 ∧ 0 < normalizedGramDet hermLat6 := by
  have hpd := posDef_choleskyGram 6 (by decide : 1 ≤ 3) (1 + 2 * Complex.I)
  have hdef : IsDefiniteLattice hermLat6 := ⟨by decide, ⟨3, rfl⟩, by decide, hpd.1, hpd.2⟩
  exact ⟨hdef, rfl, (det_re_pos_of_definite hermLat6 hdef).2.2⟩
example : IsDefiniteLattice hermLat8 ∧
    halfRankParam hermLat8 = 4 ∧ 0 < normalizedGramDet hermLat8 := by
  have hpd := posDef_choleskyGram 8 (by decide : 1 ≤ 4) (2 + Complex.I)
  have hdef : IsDefiniteLattice hermLat8 := ⟨by decide, ⟨4, rfl⟩, by decide, hpd.1, hpd.2⟩
  exact ⟨hdef, rfl, (det_re_pos_of_definite hermLat8 hdef).2.2⟩

private def eisenCoset2 : EisensteinCoset :=
  { genus := 2, weight := 6,
    matC := Matrix.of ![![2, 1], ![1, 3]], matD := Matrix.of ![![5, 0], ![0, 5]] }
private def eisenCoset3 : EisensteinCoset :=
  { genus := 3, weight := 8,
    matC := klingenEmbedC (by decide : 1 ≤ 3) (Matrix.of ![![2, 1], ![1, 3]]),
    matD := klingenEmbedD (by decide : 1 ≤ 3) (Matrix.of ![![5, 0], ![0, 5]]) (-1) }
private def eisenCoset4 : EisensteinCoset :=
  { genus := 4, weight := 10,
    matC := klingenEmbedC (by decide : 1 ≤ 4) (Matrix.diagonal ![2, 3, 4]),
    matD := klingenEmbedD (by decide : 1 ≤ 4) (Matrix.diagonal ![5, 7, 9]) (-1) }

example :
    IsConvergentCoset eisenCoset2 ∧
      IsConvergentCoset eisenCoset3 ∧
      IsConvergentCoset eisenCoset4 := by
  refine ⟨⟨by decide, by decide, ?_, ?_⟩, ⟨by decide, by decide, ?_, ?_⟩,
    ⟨by decide, by decide, ?_, ?_⟩⟩
  · unfold eisenCoset2; dsimp only; ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num [Complex.ext_iff]
  · rw [isUnit_iff_ne_zero]; unfold eisenCoset2; dsimp only; rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    intro h0; have hre := congrArg Complex.re h0
    simp at hre; norm_num at hre
  · unfold eisenCoset3; dsimp only; ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [klingenEmbedC, klingenEmbedD, klingenStepEquiv, succKlingenC, succKlingenD] <;>
      norm_num [Complex.ext_iff]
  · rw [isUnit_iff_ne_zero]; unfold eisenCoset3; dsimp only; rw [Matrix.det_fin_three]
    intro h0; have hre := congrArg Complex.re h0
    simp [klingenEmbedC, klingenEmbedD, klingenStepEquiv, succKlingenC, succKlingenD,
      Matrix.mul_apply, Fin.sum_univ_three] at hre; norm_num at hre
  · unfold eisenCoset4; dsimp only; ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [klingenEmbedC, klingenEmbedD, klingenStepEquiv, succKlingenC, succKlingenD] <;>
      norm_num
  · rw [isUnit_iff_ne_zero]; unfold eisenCoset4; dsimp only
    let M4 : Matrix (Fin 4) (Fin 4) ℂ :=
      klingenEmbedC (by decide : 1 ≤ 4) (Matrix.diagonal ![2, 3, 4]) *
        (klingenEmbedC (by decide : 1 ≤ 4) (Matrix.diagonal ![2, 3, 4]))ᴴ +
      klingenEmbedD (by decide : 1 ≤ 4) (Matrix.diagonal ![5, 7, 9]) (-1) *
        (klingenEmbedD (by decide : 1 ≤ 4) (Matrix.diagonal ![5, 7, 9]) (-1))ᴴ
    change M4.det ≠ 0
    have htri : M4.IsUpperTriangular := fun i j hij ↦ by
      change j < i at hij; dsimp only [M4]
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four,
        Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;>
        simp [klingenEmbedC, klingenEmbedD, klingenStepEquiv, succKlingenC, succKlingenD] at hij ⊢
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_four]; dsimp only [M4]
    intro h0; have hre := congrArg Complex.re h0
    simp [klingenEmbedC, klingenEmbedD, klingenStepEquiv, succKlingenC, succKlingenD,
      Matrix.mul_apply, Fin.sum_univ_four] at hre; norm_num at hre

example :
    siegelPhi (by decide : 1 ≤ 3) (cosetSummand eisenCoset3) =
      fun Z₁ ↦ ((Matrix.of ![![(2 : ℂ), 1], ![1, 3]] * Z₁ +
        Matrix.of ![![(5 : ℂ), 0], ![0, 5]]).det)⁻¹ ^ 8 := by
  apply siegelPhi_eq_of_limit
  unfold cosetSummand cosetDenom eisenCoset3
  exact rayLimit_klingenCoset (by decide : 2 ≤ 3)
    (Matrix.of ![![2, 1], ![1, 3]]) (Matrix.of ![![5, 0], ![0, 5]])
    (u := (-1 : ℂ)) (κ := 8) (by norm_num)

example :
    siegelPhi (by decide : 1 ≤ 4) (cosetSummand eisenCoset4) =
      fun Z₁ ↦ ((Matrix.diagonal ![(2 : ℂ), 3, 4] * Z₁ +
        Matrix.diagonal ![(5 : ℂ), 7, 9]).det)⁻¹ ^ 10 := by
  apply siegelPhi_eq_of_limit
  unfold cosetSummand cosetDenom eisenCoset4
  exact rayLimit_klingenCoset (by decide : 2 ≤ 4)
    (Matrix.diagonal ![2, 3, 4]) (Matrix.diagonal ![5, 7, 9])
    (u := (-1 : ℂ)) (κ := 10) (by norm_num)

example :
    Tendsto (fun t : ℝ ↦ cosetSummand eisenCoset2 (klingenRay (by decide : 1 ≤ 2) 0 t))
      atTop (𝓝 0) := by
  have hdet : ∀ t : ℝ,
      cosetDenom eisenCoset2 (klingenRay (by decide : 1 ≤ 2) 0 t) =
        (15 : ℂ) * (Complex.I * (t : ℂ)) + 25 := fun t ↦ by
    unfold cosetDenom eisenCoset2
    rw [Matrix.det_fin_two]
    simp [klingenRay, klingenStepEquiv, succRay]
    dsimp [Matrix.vecHead, Matrix.vecTail]
    norm_num
    ring
  simp only [cosetSummand, hdet]
  exact tendsto_linearDenom_zero (by norm_num : (15 : ℂ) ≠ 0) (by decide : 2 ≤ 6)

private def heckeFactor4 : HeckeEulerFactor :=
  { genus := 2, weight := 6, normPrimePow := 4, polePoint := -1 + Complex.I }
private def heckeFactor9 : HeckeEulerFactor :=
  { genus := 3, weight := 8, normPrimePow := 9, polePoint := -2 + 3 * Complex.I }
private def heckeFactor25 : HeckeEulerFactor :=
  { genus := 4, weight := 10, normPrimePow := 25, polePoint := -3 + 5 * Complex.I }

private theorem admissible_heckeFactors :
    IsAdmissibleEuler heckeFactor4 ∧ IsAdmissibleEuler heckeFactor9 ∧
      IsAdmissibleEuler heckeFactor25 := by
  have hp4 : (-1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
  have hp9 : (-2 + 3 * Complex.I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
  have hp25 : (-3 + 5 * Complex.I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
  exact ⟨⟨by decide, by decide, by decide, hp4⟩, ⟨by decide, by decide, by decide, hp9⟩,
    ⟨by decide, by decide, by decide, hp25⟩⟩

example :
    puncturedRescale heckeFactor4 0 ≠ 0 ∧ puncturedRescale heckeFactor9 0 ≠ 0 ∧
      puncturedRescale heckeFactor25 0 ≠ 0 := by
  have hadm := admissible_heckeFactors
  have he4 : eulerLocalVal heckeFactor4 0 ≠ 0 := by
    simpa using eulerLocalVal_ne_zero heckeFactor4 (by decide) (by decide) le_rfl
  have he9 : eulerLocalVal heckeFactor9 0 ≠ 0 := by
    simpa using eulerLocalVal_ne_zero heckeFactor9 (by decide) (by decide) le_rfl
  have he25 : eulerLocalVal heckeFactor25 0 ≠ 0 := by
    simpa using eulerLocalVal_ne_zero heckeFactor25 (by decide) (by decide) le_rfl
  exact ⟨puncturedRescale_ne_zero heckeFactor4 hadm.1.2.2.2.symm he4,
    puncturedRescale_ne_zero heckeFactor9 hadm.2.1.2.2.2.symm he9,
    puncturedRescale_ne_zero heckeFactor25 hadm.2.2.2.2.2.symm he25⟩

private def massPacketTwo : GenusMassPacket :=
  { packetSize := 2, massWeight := fun i ↦ (i.1 : ℝ) + 2 }
private def massPacketThree : GenusMassPacket :=
  { packetSize := 3, massWeight := fun i ↦ 2 * (i.1 : ℝ) + 1 }
private def massPacketFour : GenusMassPacket :=
  { packetSize := 4, massWeight := fun i ↦ 3 * (i.1 : ℝ) + 2 }

private theorem totalGenusMass_packets :
    totalGenusMass massPacketTwo = 5 ∧
      totalGenusMass massPacketThree = 9 ∧
      totalGenusMass massPacketFour = 26 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold totalGenusMass massPacketTwo
    rw [Fin.sum_univ_two]
    norm_num
  · unfold totalGenusMass massPacketThree
    rw [Fin.sum_univ_three]
    norm_num
  · unfold totalGenusMass massPacketFour
    rw [Fin.sum_univ_four]
    norm_num

example : IsPosMass massPacketTwo ∧ IsPosMass massPacketThree ∧ IsPosMass massPacketFour := by
  have hm := totalGenusMass_packets
  have hw2 : ∀ i, 0 < massPacketTwo.massWeight i := fun i ↦ by
    dsimp [massPacketTwo]
    positivity
  have hw3 : ∀ i, 0 < massPacketThree.massWeight i := fun i ↦ by
    dsimp [massPacketThree]
    positivity
  have hw4 : ∀ i, 0 < massPacketFour.massWeight i := fun i ↦ by
    dsimp [massPacketFour]
    positivity
  exact ⟨⟨by decide, hw2, by linarith [hm.1]⟩, ⟨by decide, hw3, by linarith [hm.2.1]⟩,
    ⟨by decide, hw4, by linarith [hm.2.2]⟩⟩

private def cuspForm2 (Z : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Matrix.trace Z)
private def interiorPoint2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then ((i.1 + 1 : ℕ) : ℂ) * Complex.I else 0

example :
    HasRayLimit (by decide : 1 ≤ 2) cuspForm2 0 ∧
      siegelPhi (by decide : 1 ≤ 2) cuspForm2 =
        siegelPhi (by decide : 1 ≤ 2) 0 ∧
      iterSiegelPhi 2 cuspForm2 = 0 ∧
      cuspForm2 interiorPoint2 ≠ 0 := by
  have hlim : HasRayLimit (by decide : 1 ≤ 2) cuspForm2 0 := by
    intro Z₁
    let z00 : ℂ := Z₁ ⟨0, by decide⟩ ⟨0, by decide⟩
    have htr : ∀ t : ℝ,
        cuspForm2 (klingenRay (by decide : 1 ≤ 2) Z₁ t) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z00) *
            ((Real.exp (-(2 * Real.pi) * t) : ℝ) : ℂ) := fun t ↦ by
      unfold cuspForm2
      have htrace : Matrix.trace (klingenRay (by decide : 1 ≤ 2) Z₁ t) =
          z00 + Complex.I * (t : ℂ) := by
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, klingenRay, klingenStepEquiv, succRay,
          z00]
      rw [htrace, mul_add, Complex.exp_add, Complex.ofReal_exp]
      congr 2
      calc
        2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (t : ℂ))
            = (2 * (Real.pi : ℂ) * (t : ℂ)) * (Complex.I * Complex.I) := by ring
        _ = ((-(2 * Real.pi) * t : ℝ) : ℂ) := by
          rw [Complex.I_mul_I]
          push_cast
          ring
    have hneg : -(2 * Real.pi) < 0 := by linarith [Real.pi_pos]
    have hreal : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * Real.pi) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)
    have hcpx : Tendsto (fun t : ℝ ↦ ((Real.exp (-(2 * Real.pi) * t) : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
    have hprod : Tendsto (fun t : ℝ ↦
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z00) *
          ((Real.exp (-(2 * Real.pi) * t) : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x :=
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z00))).mul hcpx
    exact hprod.congr (fun t ↦ (htr t).symm)
  have hphi0 : siegelPhi (by decide : 1 ≤ 2) cuspForm2 = 0 := siegelPhi_eq_of_limit hlim
  have hiter0 : iterSiegelPhi 2 cuspForm2 = 0 := by
    rw [iterSiegelPhi_succ, iterSiegelPhi_succ, hphi0, siegelPhi_zero, iterSiegelPhi_zero]
    rfl
  refine ⟨hlim, ?_, hiter0, Complex.exp_ne_zero _⟩
  rw [hphi0, siegelPhi_zero]

private def degenGram4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ if i = j ∧ i.1 < 3 then ((i.1 + 2 : ℕ) : ℂ) else 0

private def degenLat4 : HermitianLattice where
  rank := 4
  discScale := 11
  gram := degenGram4

private def isotropicCol4 : Fin 4 → ℂ := fun i ↦ if i.1 = 3 then 1 else 0

example :
    degenLat4.gram.det = 0 ∧
      ¬ IsDefiniteLattice degenLat4 ∧
      hermQuadVal degenLat4.gram isotropicCol4 = 0 ∧
      siegelPhi (by decide : 1 ≤ 3)
        (thetaSeries degenGram4
          (prodLatticeShell (by decide : 1 ≤ 3)
            ({0} : Finset (Matrix (Fin 4) (Fin (3 - 1)) ℂ)) {0, isotropicCol4})) 0 = 2 ∧
      thetaSeries degenGram4 ({0} : Finset (Matrix (Fin 4) (Fin (3 - 1)) ℂ)) 0 = 1 := by
  have htri : degenGram4.IsUpperTriangular := fun i j hij ↦ by
    change j < i at hij
    simp [degenGram4, ne_of_gt hij]
  have hdet0 : degenLat4.gram.det = 0 := by
    change degenGram4.det = 0
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_four]
    simp [degenGram4]
  have hnotUnit : ¬ IsUnit degenLat4.gram.det := by
    rw [hdet0]
    exact not_isUnit_zero
  have hnotDef : ¬ IsDefiniteLattice degenLat4 := fun h ↦ hnotUnit h.2.2.2.2
  have hiso_ne : isotropicCol4 ≠ 0 := fun h ↦ by
    simpa [isotropicCol4] using congrFun h ⟨3, by decide⟩
  have hquad0 : hermQuadVal degenGram4 isotropicCol4 = 0 := by
    unfold hermQuadVal dotProduct Matrix.mulVec
    rw [Fin.sum_univ_four]
    simp [degenGram4, isotropicCol4]
  have hth2 : thetaSeries degenGram4
      ({0} : Finset (Matrix (Fin 4) (Fin (3 - 1)) ℂ)) 0 = 1 := by
    simp [thetaSeries]
  have hphi2 : siegelPhi (by decide : 1 ≤ 3)
      (thetaSeries degenGram4
        (prodLatticeShell (by decide : 1 ≤ 3)
          ({0} : Finset (Matrix (Fin 4) (Fin (3 - 1)) ℂ)) {0, isotropicCol4})) 0 = 2 := by
    have hconst_lim : HasRayLimit (by decide : 1 ≤ 3)
        (thetaSeries degenGram4
          (prodLatticeShell (by decide : 1 ≤ 3)
            ({0} : Finset (Matrix (Fin 4) (Fin (3 - 1)) ℂ)) {0, isotropicCol4}))
        (fun Z₁ ↦ 2 * thetaSummand degenGram4 (0 : Matrix (Fin 4) (Fin (3 - 1)) ℂ) Z₁) := by
      intro Z₁
      have hval : ∀ t : ℝ,
          thetaSeries degenGram4
            (prodLatticeShell (by decide : 1 ≤ 3)
              ({0} : Finset (Matrix (Fin 4) (Fin (3 - 1)) ℂ)) {0, isotropicCol4})
            (klingenRay (by decide : 1 ≤ 3) Z₁ t) =
            2 * thetaSummand degenGram4 (0 : Matrix (Fin 4) (Fin (3 - 1)) ℂ) Z₁ := fun t ↦ by
        unfold thetaSeries prodLatticeShell
        rw [Finset.sum_image
          (fun a _ b _ hab ↦ appendLastCol_injective (by decide : 1 ≤ 3) hab)]
        rw [Finset.sum_product, Finset.sum_singleton, Finset.sum_pair hiso_ne.symm]
        rw [thetaSummand_klingenRay (by decide : 1 ≤ 3) degenGram4 0 0 Z₁ t,
          thetaSummand_klingenRay (by decide : 1 ≤ 3) degenGram4 0 isotropicCol4 Z₁ t,
          hermQuadVal_zero, hquad0]
        simp only [zero_mul, mul_zero, Complex.exp_zero, mul_one]
        ring
      simp only [hval]
      exact tendsto_const_nhds
    simp [siegelPhi_eq_of_limit hconst_lim]
  exact ⟨hdet0, hnotDef, hquad0, hphi2, hth2⟩

end PaperLib.NumberTheory.Automorphic.EisensteinTowerCompatibility
