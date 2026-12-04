module

public import PaperLib.RepresentationTheory.QuantumVertex.GhostFock
public import Mathlib.Algebra.Lie.Loop
public import TauCeti.Algebra.Lie.Current.SmoothAction

import Mathlib.Tactic.Ring

/-!
# Quantum BRST Complex, Mode Algebra, and Differential

Formalization of the quantum BRST complex `BRSTSpace M d K := M ⊗[K] GhostFock d K` for a
smooth module `M` over the loop algebra of a finite-dimensional nilpotent Lie algebra `N`
equipped with a character `χ : N →ₗ[K] K` vanishing on `[N, N]`, under standard Lean axioms:

1. **BRST complex & ghost-number grading**: `BRSTSpace`, `brstGrading`, `tmul_mem_brstGrading`,
   `isInternal_brstGrading`, and `brstGhostNumberOp`.
2. **BRST mode operators**: `bMode`, `cMode` (CAR on `BRSTSpace`), and matter modes `mMode`
   commuting with ghosts and satisfying loop-algebra Lie brackets (`lie_mMode`).
3. **BRST differential & ghost-number shift**: `dMat`, `ghostCubicTerm`, `dGhGhost`, `dGh`,
   `dChi`, `brstDifferential`, finite-sum evaluation formulas (`dMat_apply_eq_sum`,
   `dGhGhost_apply_eq_sum`), and homogeneity of degree `+1` (`brstDifferential_mem_brstGrading`).
-/

public section

noncomputable section

open Finset
open scoped DirectSum TensorProduct

namespace WAlgebra

/-- The quantum BRST complex $M \otimes_K \mathcal{F}_{\mathrm{gh}}(d)$ as a $K$-module. -/
abbrev BRSTSpace (M : Type*) (d : ℕ) (K : Type*) [CommSemiring K] [AddCommMonoid M]
    [Module K M] : Type _ := M ⊗[K] GhostFock d K

section BRSTGrading
variable (M : Type*) (d : ℕ) (K : Type*) [CommRing K] [AddCommGroup M] [Module K M]

/-- Ghost-number-$p$ subspace of `BRSTSpace M d K`. -/
def brstGrading (p : ℤ) : Submodule K (BRSTSpace M d K) :=
  LinearMap.range (LinearMap.lTensor M (ghostProj d K p))

/-- Definitional equation for `brstGrading`. -/
lemma brstGrading_def (p : ℤ) :
    brstGrading M d K p = LinearMap.range (LinearMap.lTensor M (ghostProj d K p)) := by
  rw [brstGrading]

/-- Ghost-number operator $\mathrm{id}_M \otimes N_{\mathrm{gh}}$ on `BRSTSpace M d K`. -/
def brstGhostNumberOp : Module.End K (BRSTSpace M d K) := LinearMap.lTensor M (ghostNumberOp d K)

/-- Definitional equation for `brstGhostNumberOp`. -/
lemma brstGhostNumberOp_def :
    brstGhostNumberOp M d K = LinearMap.lTensor M (ghostNumberOp d K) := by rw [brstGhostNumberOp]

end BRSTGrading

/-- Action of `brstGhostNumberOp` on a pure tensor. -/
@[simp, grind =] theorem brstGhostNumberOp_tmul {M : Type*} {d : ℕ} {K : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] (m : M) (v : GhostFock d K) :
    brstGhostNumberOp M d K (m ⊗ₜ[K] v) = m ⊗ₜ[K] ghostNumberOp d K v := by
  rw [brstGhostNumberOp_def, LinearMap.lTensor_tmul]

/-- A pure tensor with a ghost-degree-$p$ factor lies in `brstGrading M d K p`. -/
theorem tmul_mem_brstGrading {M : Type*} {d : ℕ} {K : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] (m : M) {p : ℤ} {v : GhostFock d K} (hv : v ∈ ghostNumber d K p) :
    m ⊗ₜ[K] v ∈ brstGrading M d K p :=
  ⟨m ⊗ₜ v, by simp [LinearMap.lTensor_tmul, ghostProj_apply_of_mem d K hv]⟩

/-- Internal $\mathbb{Z}$-grading of `BRSTSpace M d K` by ghost number. -/
theorem isInternal_brstGrading (M : Type*) (d : ℕ) (K : Type*) [CommRing K] [AddCommGroup M]
    [Module K M] : DirectSum.IsInternal (brstGrading M d K) := by
  classical
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
  · refine iSupIndep_def.mpr fun p ↦ Submodule.disjoint_def.mpr fun x ⟨w, hw⟩ hxq ↦ ?_
    have hker : (⨆ (q : ℤ) (_ : q ≠ p), brstGrading M d K q) ≤
        LinearMap.ker (LinearMap.lTensor M (ghostProj d K p)) :=
      iSup₂_le fun q hqp y ⟨u, hu⟩ ↦ by
        rw [LinearMap.mem_ker, ← hu, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
          ghostProj_comp_ghostProj, ite_eq_right_iff.mpr fun h ↦ absurd h hqp.symm,
          LinearMap.lTensor_zero, LinearMap.zero_apply]
    have h0 := LinearMap.mem_ker.mp (hker hxq)
    rw [← hw, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ghostProj_comp_ghostProj,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h0
    exact hw.symm.trans h0
  · rw [eq_top_iff]; intro x _; induction x using TensorProduct.inductionOn with
    | tmul m v =>
      rw [← Finsupp.sum_single v, Finsupp.sum, TensorProduct.tmul_sum]
      exact Submodule.sum_mem _ fun S _ ↦ Submodule.mem_iSup_of_mem (ghostDeg S)
        (tmul_mem_brstGrading m (single_mem_ghostNumber d K S (v S)))
    | add _ _ hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)

/-- On `brstGrading M d K p`, `brstGhostNumberOp` acts as scalar multiplication by $p$. -/
theorem brstGhostNumberOp_apply_of_mem {M : Type*} {d : ℕ} {K : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] {p : ℤ} {z : BRSTSpace M d K}
    (hz : z ∈ brstGrading M d K p) : brstGhostNumberOp M d K z = (p : K) • z := by
  obtain ⟨w, rfl⟩ := hz
  rw [brstGhostNumberOp_def, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    ghostNumberOp_comp_ghostProj, LinearMap.lTensor_smul, LinearMap.smul_apply]

section Modes
attribute [local instance 100] LieRing.ofAssociativeRing

section GhostModes
variable (M : Type*) (d : ℕ) (K : Type*) [CommRing K] [AddCommGroup M] [Module K M]

/-- Antighost mode $\mathrm{id}_M \otimes b^\alpha_{(n)}$ on `BRSTSpace M d K`. -/
def bMode (α : Fin d) (n : ℤ) : Module.End K (BRSTSpace M d K) :=
  LinearMap.lTensor M (bGhostMode d K α n)

/-- Definitional equation for `bMode`. -/
lemma bMode_def (α : Fin d) (n : ℤ) :
    bMode M d K α n = LinearMap.lTensor M (bGhostMode d K α n) := by rw [bMode]

/-- Action of `bMode` on a pure tensor. -/
@[simp, grind =] theorem bMode_tmul (α : Fin d) (n : ℤ) (m : M) (v : GhostFock d K) :
    bMode M d K α n (m ⊗ₜ[K] v) = m ⊗ₜ[K] bGhostMode d K α n v := by
  rw [bMode_def, LinearMap.lTensor_tmul]

/-- Ghost mode $\mathrm{id}_M \otimes c^\alpha_{(n)}$ on `BRSTSpace M d K`. -/
def cMode (α : Fin d) (n : ℤ) : Module.End K (BRSTSpace M d K) :=
  LinearMap.lTensor M (cGhostMode d K α n)

/-- Definitional equation for `cMode`. -/
lemma cMode_def (α : Fin d) (n : ℤ) :
    cMode M d K α n = LinearMap.lTensor M (cGhostMode d K α n) := by rw [cMode]

/-- Action of `cMode` on a pure tensor. -/
@[simp, grind =] theorem cMode_tmul (α : Fin d) (n : ℤ) (m : M) (v : GhostFock d K) :
    cMode M d K α n (m ⊗ₜ[K] v) = m ⊗ₜ[K] cGhostMode d K α n v := by
  rw [cMode_def, LinearMap.lTensor_tmul]

private lemma lTensor_mul {A B : Module.End K (GhostFock d K)} :
    LinearMap.lTensor M (A * B) = LinearMap.lTensor M A * LinearMap.lTensor M B := by
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.lTensor_comp]

/-- Antighost CAR $\{b^\alpha_{(m)}, b^\beta_{(n)}\} = 0$ on `BRSTSpace`. -/
theorem bMode_anticomm (α β : Fin d) (m n : ℤ) :
    bMode M d K α m * bMode M d K β n + bMode M d K β n * bMode M d K α m = 0 := by
  simp only [bMode_def, ← lTensor_mul, ← LinearMap.lTensor_add, bGhostMode_anticomm,
    LinearMap.lTensor_zero]

/-- Ghost CAR $\{c^\alpha_{(m)}, c^\beta_{(n)}\} = 0$ on `BRSTSpace`. -/
theorem cMode_anticomm (α β : Fin d) (m n : ℤ) :
    cMode M d K α m * cMode M d K β n + cMode M d K β n * cMode M d K α m = 0 := by
  simp only [cMode_def, ← lTensor_mul, ← LinearMap.lTensor_add, cGhostMode_anticomm,
    LinearMap.lTensor_zero]

/-- Mixed $bc$-CAR on `BRSTSpace`. -/
theorem bMode_cMode_anticomm (α β : Fin d) (m n : ℤ) :
    bMode M d K α m * cMode M d K β n + cMode M d K β n * bMode M d K α m =
      if α = β ∧ m + n = -1 then 1 else 0 := by
  simp only [bMode_def, cMode_def, ← lTensor_mul, ← LinearMap.lTensor_add,
    bGhostMode_cGhostMode_anticomm]
  split_ifs <;> simp [Module.End.one_eq_id]

/-- Symmetric mixed $cb$-CAR on `BRSTSpace`. -/
theorem cMode_bMode_anticomm (α β : Fin d) (m n : ℤ) :
    cMode M d K α m * bMode M d K β n + bMode M d K β n * cMode M d K α m =
      if α = β ∧ m + n = -1 then 1 else 0 := by
  rw [add_comm, bMode_cMode_anticomm]; simp [eq_comm, add_comm]

end GhostModes

section MatterModes
variable (M : Type*) {d : ℕ} {K N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
  [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N)

/-- Matter mode $x^\alpha_{(n)} \otimes \mathrm{id}$ on `BRSTSpace M d K`. -/
def mMode (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (α : Fin d) (n : ℤ) : Module.End K (BRSTSpace M d K) :=
  LinearMap.rTensor (GhostFock d K) (ρ (AddMonoidAlgebra.single n 1 ⊗ₜ[K] basisN α))

/-- Definitional equation for `mMode`. -/
lemma mMode_def (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M) (α : Fin d) (n : ℤ) :
    mMode M basisN ρ α n = LinearMap.rTensor (GhostFock d K)
      (ρ (AddMonoidAlgebra.single n 1 ⊗ₜ[K] basisN α)) := by rw [mMode]

/-- Action of `mMode` on a pure tensor. -/
@[simp, grind =] theorem mMode_tmul (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (α : Fin d) (n : ℤ) (m : M) (v : GhostFock d K) :
    mMode M basisN ρ α n (m ⊗ₜ[K] v) =
      (ρ (AddMonoidAlgebra.single n 1 ⊗ₜ[K] basisN α) m) ⊗ₜ[K] v := by
  rw [mMode_def, LinearMap.rTensor_tmul]

private lemma rTensor_mul {A B : Module.End K M} :
    LinearMap.rTensor (GhostFock d K) (A * B) =
      LinearMap.rTensor (GhostFock d K) A * LinearMap.rTensor (GhostFock d K) B := by
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.rTensor_comp]

private lemma rTensor_sum_univ {f : Fin d → Module.End K M} :
    LinearMap.rTensor (GhostFock d K) (∑ γ : Fin d, f γ) =
      ∑ γ : Fin d, LinearMap.rTensor (GhostFock d K) (f γ) :=
  LinearMap.ext fun z ↦ z.inductionOn (fun _ _ ↦ by simp [LinearMap.rTensor_tmul,
    TensorProduct.sum_tmul]) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

/-- Matter modes commute with antighost modes. -/
theorem mMode_comm_bMode (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (α β : Fin d) (m n : ℤ) :
    mMode M basisN ρ α m * bMode M d K β n = bMode M d K β n * mMode M basisN ρ α m :=
  LinearMap.ext fun z ↦ z.inductionOn (fun _ _ ↦ by simp [mul_apply_eq_comp])
    fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

/-- Matter modes commute with ghost modes. -/
theorem mMode_comm_cMode (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (α β : Fin d) (m n : ℤ) :
    mMode M basisN ρ α m * cMode M d K β n = cMode M d K β n * mMode M basisN ρ α m :=
  LinearMap.ext fun z ↦ z.inductionOn (fun _ _ ↦ by simp [mul_apply_eq_comp])
    fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

/-- Lie bracket of matter modes on `BRSTSpace`. -/
theorem lie_mMode (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (α β : Fin d) (m n : ℤ) : ⁅mMode M basisN ρ α m, mMode M basisN ρ β n⁆ =
      ∑ γ : Fin d, basisN.repr ⁅basisN α, basisN β⁆ γ • mMode M basisN ρ γ (m + n) := by
  rw [mMode_def, mMode_def, Ring.lie_def, ← rTensor_mul, ← rTensor_mul, ← LinearMap.rTensor_sub]
  have hbr : ρ (AddMonoidAlgebra.single m 1 ⊗ₜ[K] basisN α) *
      ρ (AddMonoidAlgebra.single n 1 ⊗ₜ[K] basisN β) -
      ρ (AddMonoidAlgebra.single n 1 ⊗ₜ[K] basisN β) *
      ρ (AddMonoidAlgebra.single m 1 ⊗ₜ[K] basisN α) =
      ρ ⁅AddMonoidAlgebra.single m (1 : K) ⊗ₜ[K] basisN α,
        AddMonoidAlgebra.single n (1 : K) ⊗ₜ[K] basisN β⁆ := (ρ.map_lie _ _).symm
  rw [hbr, LieAlgebra.ExtendScalars.bracket_tmul, AddMonoidAlgebra.single_mul_single, mul_one]
  conv_lhs => rw [← basisN.sum_repr ⁅basisN α, basisN β⁆]
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
    rTensor_sum_univ, LinearMap.rTensor_smul, mMode_def]

end MatterModes
end Modes

section Differential
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Simultaneous vanishing bound for matter-ghost mode pairs on any element of `BRSTSpace`. -/
theorem exists_mMode_cMode_bound (M : Type*) {d : ℕ} {K N : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N)
    (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (z : BRSTSpace M d K) :
    ∃ A B : ℤ, ∀ n : ℤ, n ∉ Ico A B → ∀ α : Fin d,
      (mMode M basisN ρ α n * cMode M d K α (-n - 1)) z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul m v =>
    obtain ⟨B, hB⟩ := TauCeti.CurrentAlgebra.isLoopSmooth_iff_modes.mp hρ m
    refine ⟨-(ghostBound v : ℤ), B, fun n hn α ↦ ?_⟩
    rw [mem_Ico, not_and_or, not_le, not_lt] at hn
    simp only [mul_apply_eq_comp, mMode_def, cMode_def, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul]
    rcases hn with hlt | hle
    · rw [(ghostMode_zero_of_bound d K α v (by omega)).2, TensorProduct.tmul_zero]
    · change (ρ.toLinearMap (AddMonoidAlgebra.single n 1 ⊗ₜ[K] basisN α)) m ⊗ₜ[K] _ = 0
      rw [hB n hle (basisN α), TensorProduct.zero_tmul]
  | add x y hx hy =>
    obtain ⟨A₁, B₁, h1⟩ := hx; obtain ⟨A₂, B₂, h2⟩ := hy
    refine ⟨min A₁ A₂, max B₁ B₂, fun n hn α ↦ ?_⟩
    rw [mem_Ico, not_and_or, not_le, not_lt] at hn
    rw [map_add, h1 n (by rw [mem_Ico]; omega) α, h2 n (by rw [mem_Ico]; omega) α, add_zero]

/-- Matter BRST differential
$d_{\mathrm{mat}} = \sum_{n,\alpha} x^\alpha_{(n)} c^\alpha_{(-n-1)}$. -/
def dMat (M : Type*) {d : ℕ} {K N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N)
    (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) :
    Module.End K (BRSTSpace M d K) where
  toFun z := ∑ᶠ n : ℤ, ∑ α : Fin d, (mMode M basisN ρ α n * cMode M d K α (-n - 1)) z
  map_add' x y := by
    obtain ⟨A₁, B₁, h1⟩ := exists_mMode_cMode_bound M basisN ρ hρ x
    obtain ⟨A₂, B₂, h2⟩ := exists_mMode_cMode_bound M basisN ρ hρ y
    let S := Ico (min A₁ A₂) (max B₁ B₂)
    have hsub {w} (hw : ∀ n ∉ S, ∀ α, (mMode M basisN ρ α n * cMode M d K α (-n - 1)) w = 0) :
        (∑ᶠ n : ℤ, ∑ α : Fin d, (mMode M basisN ρ α n * cMode M d K α (-n - 1)) w) =
          ∑ n ∈ S, ∑ α : Fin d, (mMode M basisN ρ α n * cMode M d K α (-n - 1)) w :=
      finsum_eq_sum_of_support_subset _ fun n hn ↦
        by_contra fun hni ↦ hn (sum_eq_zero fun α _ ↦ hw n hni α)
    rw [hsub fun n hn α ↦ by rw [map_add, h1 n (by simp [S, mem_Ico] at hn ⊢; omega) α,
        h2 n (by simp [S, mem_Ico] at hn ⊢; omega) α, add_zero],
      hsub fun n hn α ↦ h1 n (by simp [S, mem_Ico] at hn ⊢; omega) α,
      hsub fun n hn α ↦ h2 n (by simp [S, mem_Ico] at hn ⊢; omega) α, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by simp only [map_add, sum_add_distrib]
  map_smul' c x := by
    obtain ⟨A, B, h⟩ := exists_mMode_cMode_bound M basisN ρ hρ x
    rw [finsum_eq_sum_of_support_subset _ (s := Ico A B) fun n hn ↦
        by_contra fun hni ↦ hn (sum_eq_zero fun α _ ↦ by rw [map_smul, h n hni α, smul_zero]),
      finsum_eq_sum_of_support_subset _ (s := Ico A B) fun n hn ↦
        by_contra fun hni ↦ hn (sum_eq_zero fun α _ ↦ h n hni α),
      RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun _ _ ↦ by simp only [map_smul, smul_sum]

/-- Evaluation formula for `dMat`. -/
theorem dMat_apply (M : Type*) {d : ℕ} {K N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N)
    (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (z : BRSTSpace M d K) :
    dMat M basisN ρ hρ z =
      ∑ᶠ n : ℤ, ∑ α : Fin d, (mMode M basisN ρ α n * cMode M d K α (-n - 1)) z := by
  rw [dMat]; rfl

/-- Finite-sum evaluation formula for `dMat` given vanishing bounds. -/
theorem dMat_apply_eq_sum (M : Type*) {d : ℕ} {K N : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N)
    (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) {z : BRSTSpace M d K} {A B : ℤ}
    (h : ∀ n : ℤ, n ∉ Ico A B → ∀ α : Fin d,
      (mMode M basisN ρ α n * cMode M d K α (-n - 1)) z = 0) :
    dMat M basisN ρ hρ z =
      ∑ n ∈ Ico A B, ∑ α : Fin d, (mMode M basisN ρ α n * cMode M d K α (-n - 1)) z :=
  finsum_eq_sum_of_support_subset _ fun n hn ↦
    by_contra fun hni ↦ hn (sum_eq_zero fun α _ ↦ h n hni α)

/-- Normal-ordered cubic ghost operator `:c^\alpha_{(r)} c^\beta_{(s)} b^\gamma_{(t)}:`. -/
def ghostCubicTerm (d : ℕ) (K : Type*) [CommRing K] (α β γ : Fin d) (r s t : ℤ) :
    Module.End K (GhostFock d K) :=
  if 0 ≤ t then cGhostMode d K α r * cGhostMode d K β s * bGhostMode d K γ t
  else bGhostMode d K γ t * cGhostMode d K α r * cGhostMode d K β s

/-- Definitional equation for `ghostCubicTerm`. -/
lemma ghostCubicTerm_def (d : ℕ) (K : Type*) [CommRing K] (α β γ : Fin d) (r s t : ℤ) :
    ghostCubicTerm d K α β γ r s t =
      if 0 ≤ t then cGhostMode d K α r * cGhostMode d K β s * bGhostMode d K γ t
      else bGhostMode d K γ t * cGhostMode d K α r * cGhostMode d K β s := by rw [ghostCubicTerm]

/-- Vanishing of `ghostCubicTerm` when any mode index reaches or exceeds `ghostBound v`. -/
theorem ghostCubicTerm_eq_zero_of_bound {d : ℕ} {K : Type*} [CommRing K] (α β γ : Fin d)
    {r s t : ℤ} (v : GhostFock d K)
    (h : (ghostBound v : ℤ) ≤ r ∨ (ghostBound v : ℤ) ≤ s ∨ (ghostBound v : ℤ) ≤ t) :
    ghostCubicTerm d K α β γ r s t v = 0 := by
  have hB1 : 1 ≤ (ghostBound v : ℤ) := by rw [ghostBound_def]; omega
  rw [ghostCubicTerm_def]; rcases h with hr | hs | ht
  · split_ifs with ht0
    · have hsub : (ghostBound (bGhostMode d K γ t v) : ℤ) ≤ ghostBound v := by
        rw [bGhostMode_def, ite_eq_left_iff.mpr fun hc ↦ absurd ht0 hc]
        exact_mod_cast ghostBound_annihil_le _ v
      simp only [mul_apply_eq_comp, cGhostMode_cGhostMode_eq_zero_of_bound α β (hsub.trans hr)]
    · simp only [mul_apply_eq_comp, cGhostMode_cGhostMode_eq_zero_of_bound α β hr, map_zero]
  · split_ifs with ht0
    · have hcb := LinearMap.congr_fun (cGhostMode_bGhostMode_anticomm d K β γ s t) v
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega), LinearMap.zero_apply,
        LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        (ghostMode_zero_of_bound d K β v hs).2, map_zero, add_zero] at hcb
      simp only [mul_apply_eq_comp, hcb, map_zero]
    · simp only [mul_apply_eq_comp, (ghostMode_zero_of_bound d K β v hs).2, map_zero]
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd (by omega) hc]
    simp only [mul_apply_eq_comp, (ghostMode_zero_of_bound d K γ v ht).1, map_zero]

private lemma ghostCubicTerm_eq_zero_of_not_mem {d : ℕ} {K : Type*} [CommRing K]
    (α β γ : Fin d) {r s t m : ℤ} (hrst : r + s + t = m) (v : GhostFock d K) (L : ℤ)
    (hL : 2 * (ghostBound v : ℤ) + |m| ≤ L) (h : r ∉ Ico (-L) L ∨ t ∉ Ico (-L) L) :
    ghostCubicTerm d K α β γ r s t v = 0 := by
  by_contra hne
  have hrB : r < ghostBound v :=
    by_contra fun hr ↦ hne (ghostCubicTerm_eq_zero_of_bound α β γ v (Or.inl (not_lt.mp hr)))
  have hsB : s < ghostBound v := by_contra fun hs ↦
    hne (ghostCubicTerm_eq_zero_of_bound α β γ v (Or.inr (Or.inl (not_lt.mp hs))))
  have htB : t < ghostBound v := by_contra fun ht ↦
    hne (ghostCubicTerm_eq_zero_of_bound α β γ v (Or.inr (Or.inr (not_lt.mp ht))))
  have := neg_abs_le m; have := le_abs_self m
  rcases h with h' | h' <;> exact absurd (mem_Ico.mpr (by omega)) h'

/-- Unnormalized pure-ghost cubic BRST operator $Q_{\mathrm{gh}}$ on `GhostFock d K`. -/
def dGhGhost {d : ℕ} {K N : Type*} [CommRing K] [LieRing N] [LieAlgebra K N]
    (basisN : Module.Basis (Fin d) K N) : Module.End K (GhostFock d K) :=
  Finsupp.lsum K fun S ↦
    let B : ℤ := 2 * ((S.sup (·.2.2) + 1 : ℕ) : ℤ) + 2
    (∑ p ∈ Ico (-B) B ×ˢ Ico (-B) B, ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d,
      basisN.repr ⁅basisN α, basisN β⁆ γ •
        ghostCubicTerm d K α β γ p.1 (-2 - p.1 - p.2) p.2) ∘ₗ Finsupp.lsingle S

/-- Definitional equation for `dGhGhost`. -/
lemma dGhGhost_def {d : ℕ} {K N : Type*} [CommRing K] [LieRing N] [LieAlgebra K N]
    (basisN : Module.Basis (Fin d) K N) : dGhGhost basisN = Finsupp.lsum K fun S ↦
      let B : ℤ := 2 * ((S.sup (·.2.2) + 1 : ℕ) : ℤ) + 2
      (∑ p ∈ Ico (-B) B ×ˢ Ico (-B) B, ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d,
        basisN.repr ⁅basisN α, basisN β⁆ γ •
          ghostCubicTerm d K α β γ p.1 (-2 - p.1 - p.2) p.2) ∘ₗ Finsupp.lsingle S := by
  rw [dGhGhost]

/-- Finite-sum evaluation formula for `dGhGhost` above $2\\,\\mathrm{bound}(v) + 2$. -/
theorem dGhGhost_apply_eq_sum {d : ℕ} {K N : Type*} [CommRing K] [LieRing N]
    [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N) (v : GhostFock d K) {M : ℤ}
    (hM : 2 * (ghostBound v : ℤ) + 2 ≤ M) :
    dGhGhost basisN v = ∑ p ∈ Ico (-M) M ×ˢ Ico (-M) M, ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d,
      basisN.repr ⁅basisN α, basisN β⁆ γ •
        ghostCubicTerm d K α β γ p.1 (-2 - p.1 - p.2) p.2 v := by
  let T : Module.End K (GhostFock d K) :=
    ∑ p ∈ Ico (-M) M ×ˢ Ico (-M) M, ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d,
      basisN.repr ⁅basisN α, basisN β⁆ γ • ghostCubicTerm d K α β γ p.1 (-2 - p.1 - p.2) p.2
  have hTv : T v = ∑ p ∈ Ico (-M) M ×ˢ Ico (-M) M, ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d,
      basisN.repr ⁅basisN α, basisN β⁆ γ •
        ghostCubicTerm d K α β γ p.1 (-2 - p.1 - p.2) p.2 v := by
    simp only [T, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [← hTv]
  conv_lhs => rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  have hSle : S.sup (·.2.2) + 1 ≤ ghostBound v := by
    rw [ghostBound_def]; exact Nat.add_le_add_right
      (le_sup (f := fun T : Finset (Bool × Fin d × ℕ) ↦ T.sup (·.2.2)) hS) 1
  have hBsingle : ghostBound (Finsupp.single S (v S)) ≤ S.sup (·.2.2) + 1 := by
    rw [ghostBound_def]
    exact Nat.add_le_add_right ((Finset.sup_mono Finsupp.support_single_subset).trans (by simp)) 1
  let B : ℤ := 2 * ((S.sup (·.2.2) + 1 : ℕ) : ℤ) + 2
  rw [dGhGhost_def, Finsupp.lsum_single, LinearMap.comp_apply, Finsupp.lsingle_apply]
  simp only [T, LinearMap.sum_apply, LinearMap.smul_apply]
  refine sum_subset (Finset.product_subset_product (Ico_subset_Ico (by omega) (by omega))
    (Ico_subset_Ico (by omega) (by omega))) fun p _ hni ↦ ?_
  rw [mem_product, not_and_or] at hni
  exact sum_eq_zero fun α _ ↦ sum_eq_zero fun β _ ↦ sum_eq_zero fun γ _ ↦ by
    rw [ghostCubicTerm_eq_zero_of_not_mem α β γ (m := -2) (by ring) (Finsupp.single S (v S)) B
      (by norm_num; omega) hni, smul_zero]

/-- Pure-ghost BRST differential $d_{\mathrm{gh}}$ on `BRSTSpace M d K`. -/
def dGh (M : Type*) {d : ℕ} {K N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N) :
    Module.End K (BRSTSpace M d K) :=
  -(2 : K)⁻¹ • LinearMap.lTensor M (dGhGhost basisN)

/-- Definitional equation for `dGh`. -/
lemma dGh_def (M : Type*) {d : ℕ} {K N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N) :
    dGh M basisN = -(2 : K)⁻¹ • LinearMap.lTensor M (dGhGhost basisN) := by rw [dGh]

/-- Action of `dGh` on a pure tensor. -/
@[simp, grind =] theorem dGh_tmul (M : Type*) {d : ℕ} {K N : Type*} [Field K] [AddCommGroup M]
    [Module K M] [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N)
    (m : M) (v : GhostFock d K) :
    dGh M basisN (m ⊗ₜ[K] v) = -(2 : K)⁻¹ • (m ⊗ₜ[K] dGhGhost basisN v) := by
  rw [dGh_def, LinearMap.smul_apply, LinearMap.lTensor_tmul]

private lemma dGh_eq_lTensor (M : Type*) {d : ℕ} {K N : Type*} [Field K] [AddCommGroup M]
    [Module K M] [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N) :
    dGh M basisN = LinearMap.lTensor M (-(2 : K)⁻¹ • dGhGhost basisN) := by
  rw [dGh_def, LinearMap.lTensor_smul]

/-- Evaluation formula for `dGh`. -/
theorem dGh_apply (M : Type*) {d : ℕ} {K N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N) (z : BRSTSpace M d K) :
    dGh M basisN z = -(2 : K)⁻¹ • ∑ᶠ p : ℤ × ℤ, ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d,
      basisN.repr ⁅basisN α, basisN β⁆ γ •
        LinearMap.lTensor M (ghostCubicTerm d K α β γ p.1 (-2 - p.1 - p.2) p.2) z := by
  have hbound (w : BRSTSpace M d K) : ∃ B : ℤ, ∀ p ∉ Ico (-B) B ×ˢ Ico (-B) B, ∀ α β γ : Fin d,
      LinearMap.lTensor M (ghostCubicTerm d K α β γ p.1 (-2 - p.1 - p.2) p.2) w = 0 := by
    induction w using TensorProduct.inductionOn with
    | tmul m v =>
      refine ⟨2 * (ghostBound v : ℤ) + 2, fun p hp α β γ ↦ ?_⟩
      rw [mem_product, not_and_or] at hp
      rw [LinearMap.lTensor_tmul, ghostCubicTerm_eq_zero_of_not_mem α β γ (m := -2) (by ring) v
        _ (by norm_num) hp, TensorProduct.tmul_zero]
    | add x y hx hy =>
      obtain ⟨B₁, hB1⟩ := hx; obtain ⟨B₂, hB2⟩ := hy
      refine ⟨max B₁ B₂, fun p hp α β γ ↦ ?_⟩
      rw [mem_product, mem_Ico, mem_Ico, not_and_or] at hp
      rw [map_add, hB1 p (by rw [mem_product, mem_Ico, mem_Ico]; omega) α β γ,
        hB2 p (by rw [mem_product, mem_Ico, mem_Ico]; omega) α β γ, add_zero]
  have hfin (w : BRSTSpace M d K) : (Function.support fun p : ℤ × ℤ ↦ ∑ α : Fin d, ∑ β : Fin d,
      ∑ γ : Fin d, basisN.repr ⁅basisN α, basisN β⁆ γ •
      LinearMap.lTensor M (ghostCubicTerm d K α β γ p.1 (-2 - p.1 - p.2) p.2) w).Finite := by
    obtain ⟨B, hB⟩ := hbound w
    exact ((Set.finite_Ico (-B) B).prod (Set.finite_Ico (-B) B)).subset fun p hp ↦
      by_contra fun hni ↦ hp (sum_eq_zero fun α _ ↦ sum_eq_zero fun β _ ↦ sum_eq_zero fun γ _ ↦
        by rw [hB p (by simpa [Set.mem_prod, mem_product] using hni) α β γ, smul_zero])
  induction z using TensorProduct.inductionOn with
  | tmul m v =>
    let M₀ : ℤ := 2 * (ghostBound v : ℤ) + 2
    rw [dGh_def, LinearMap.smul_apply, LinearMap.lTensor_tmul,
      dGhGhost_apply_eq_sum basisN v (M := M₀) le_rfl]
    congr 1; simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    refine (finsum_eq_sum_of_support_subset (s := Ico (-M₀) M₀ ×ˢ Ico (-M₀) M₀) _
      fun p hp ↦ by_contra fun hni ↦ hp (sum_eq_zero fun α _ ↦ sum_eq_zero fun β _ ↦
        sum_eq_zero fun γ _ ↦ ?_)).symm
    rw [mem_coe, mem_product, not_and_or] at hni
    have hz := ghostCubicTerm_eq_zero_of_not_mem α β γ (r := p.1) (s := -2 - p.1 - p.2)
      (t := p.2) (m := -2) (by ring) v M₀ (by dsimp [M₀]; norm_num) hni
    simp [hz]
  | add x y hx hy =>
    rw [map_add, hx, hy, ← smul_add, ← finsum_add_distrib (hfin x) (hfin y)]
    simp only [map_add, smul_add, sum_add_distrib]

/-- Character shift differential $d_\chi = \sum_\alpha \chi(e_\alpha) c^\alpha_{(0)}$
on `BRSTSpace M d K`. -/
def dChi (M : Type*) {d : ℕ} {K N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (basisN : Module.Basis (Fin d) K N) (χ : N →ₗ[K] K) :
    Module.End K (BRSTSpace M d K) :=
  ∑ α : Fin d, χ (basisN α) • cMode M d K α 0

/-- Definitional equation for `dChi`. -/
lemma dChi_def (M : Type*) {d : ℕ} {K N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (basisN : Module.Basis (Fin d) K N) (χ : N →ₗ[K] K) :
    dChi M basisN χ = ∑ α : Fin d, χ (basisN α) • cMode M d K α 0 := by rw [dChi]

/-- Action of `dChi` on a pure tensor. -/
@[simp, grind =] theorem dChi_tmul (M : Type*) {d : ℕ} {K N : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (basisN : Module.Basis (Fin d) K N) (χ : N →ₗ[K] K) (m : M) (v : GhostFock d K) :
    dChi M basisN χ (m ⊗ₜ[K] v) =
      m ⊗ₜ[K] ∑ α : Fin d, χ (basisN α) • cGhostMode d K α 0 v := by
  rw [dChi_def, LinearMap.sum_apply, TensorProduct.tmul_sum]
  exact sum_congr rfl fun α _ ↦ by
    rw [LinearMap.smul_apply, cMode_tmul, TensorProduct.tmul_smul]

/-- Full quantum BRST differential $Q = d_{\mathrm{mat}} + d_{\mathrm{gh}} + d_\chi$. -/
def brstDifferential (M : Type*) {d : ℕ} {K N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N)
    (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K) :
    Module.End K (BRSTSpace M d K) :=
  dMat M basisN ρ hρ + dGh M basisN + dChi M basisN χ

/-- Definitional equation for `brstDifferential`. -/
lemma brstDifferential_def (M : Type*) {d : ℕ} {K N : Type*} [Field K] [AddCommGroup M]
    [Module K M] [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N)
    (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K) :
    brstDifferential M basisN ρ hρ χ = dMat M basisN ρ hρ + dGh M basisN + dChi M basisN χ := by
  rw [brstDifferential]

private lemma dGhGhost_mem_ghostNumber {d : ℕ} {K N : Type*} [CommRing K] [LieRing N]
    [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N) {p : ℤ} {v : GhostFock d K}
    (hv : v ∈ ghostNumber d K p) : dGhGhost basisN v ∈ ghostNumber d K (p + 1) := by
  rw [dGhGhost_apply_eq_sum basisN v (M := 2 * (ghostBound v : ℤ) + 2) le_rfl]
  refine Submodule.sum_mem _ fun q _ ↦ Submodule.sum_mem _ fun α _ ↦
    Submodule.sum_mem _ fun β _ ↦ Submodule.sum_mem _ fun γ _ ↦ Submodule.smul_mem _ _ ?_
  rw [ghostCubicTerm_def]; split_ifs
  · simpa [sub_add_cancel, add_assoc] using cGhostMode_mem_ghostNumber d K α q.1
      (cGhostMode_mem_ghostNumber d K β (-2 - q.1 - q.2)
        (bGhostMode_mem_ghostNumber d K γ q.2 hv))
  · have h3 := bGhostMode_mem_ghostNumber d K γ q.2 (cGhostMode_mem_ghostNumber d K α q.1
      (cGhostMode_mem_ghostNumber d K β (-2 - q.1 - q.2) hv))
    rwa [show p + 1 + 1 - 1 = p + 1 by omega] at h3

private lemma lTensor_mem_brstGrading {M : Type*} {d : ℕ} {K : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] (F : Module.End K (GhostFock d K)) {p q : ℤ}
    (hF : ∀ v ∈ ghostNumber d K p, F v ∈ ghostNumber d K q) {z : BRSTSpace M d K}
    (hz : z ∈ brstGrading M d K p) : LinearMap.lTensor M F z ∈ brstGrading M d K q := by
  obtain ⟨w, rfl⟩ := hz
  refine ⟨LinearMap.lTensor M F (LinearMap.lTensor M (ghostProj d K p) w), ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    ← LinearMap.lTensor_comp, LinearMap.comp_assoc, ghostProj_comp_of_mem F hF]
  conv_rhs => rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]

private lemma rTensor_mem_brstGrading {M : Type*} {d : ℕ} {K : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] (G : Module.End K M) {p : ℤ} {z : BRSTSpace M d K}
    (hz : z ∈ brstGrading M d K p) :
    LinearMap.rTensor (GhostFock d K) G z ∈ brstGrading M d K p := by
  obtain ⟨w, rfl⟩ := hz; refine ⟨LinearMap.rTensor (GhostFock d K) G w, ?_⟩
  induction w using TensorProduct.inductionOn with
  | tmul m v => simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The BRST differential $Q$ has ghost degree $+1$. -/
theorem brstDifferential_mem_brstGrading {M : Type*} {d : ℕ} {K N : Type*} [Field K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N]
    (basisN : Module.Basis (Fin d) K N)
    (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    {p : ℤ} {z : BRSTSpace M d K} (hz : z ∈ brstGrading M d K p) :
    brstDifferential M basisN ρ hρ χ z ∈ brstGrading M d K (p + 1) := by
  rw [brstDifferential_def]; refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · obtain ⟨A, B, hAB⟩ := exists_mMode_cMode_bound M basisN ρ hρ z
    rw [dMat_apply_eq_sum M basisN ρ hρ hAB]
    refine Submodule.sum_mem _ fun n _ ↦ Submodule.sum_mem _ fun α _ ↦ ?_
    rw [mul_apply_eq_comp, mMode_def, cMode_def]
    exact rTensor_mem_brstGrading _ (lTensor_mem_brstGrading _
      (fun _ hv ↦ cGhostMode_mem_ghostNumber d K α (-n - 1) hv) hz)
  · rw [dGh_eq_lTensor]; exact lTensor_mem_brstGrading _
      (fun _ hv ↦ Submodule.smul_mem _ _ (dGhGhost_mem_ghostNumber basisN hv)) hz
  · rw [dChi_def, LinearMap.sum_apply]; refine Submodule.sum_mem _ fun α _ ↦ ?_
    rw [LinearMap.smul_apply, cMode_def]
    exact Submodule.smul_mem _ _ (lTensor_mem_brstGrading _
      (fun _ hv ↦ cGhostMode_mem_ghostNumber d K α 0 hv) hz)


end Differential

end WAlgebra

end

end
