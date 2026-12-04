/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantumSpin.SpinHamiltonians
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Van Hove Sequences, Block Subadditivity, and Thermodynamic Limit of Spin Systems

Van Hove sequences on $\mathbb{Z}^d$, boundary-to-volume ratio bounds for lattice cubes and boxes,
summable-coupling boundary estimates, multi-cube block decomposition of quantum spin-$S$ partition
functions, and uniform/locally uniform convergence of finite-volume and ground-state free energies
along arbitrary van Hove sequences.

## Main declarations

* `QuantumSpin.IsVanHoveSequence`, `QuantumSpin.vanHoveBoundary`: van Hove sequences and lattice
  boundary sets on $\mathbb{Z}^d$.
* `QuantumSpin.cubeVanHove`, `QuantumSpin.boxVanHove`, `QuantumSpin.isVanHoveSequence_cube`,
  `QuantumSpin.tendsto_boundary_boxVanHove`, `QuantumSpin.tendsto_card_atTop_of_isVanHoveSequence`:
  centered cubes $[-n, n]^d$, positive boxes $[0, \ell)^d$, boundary-to-volume convergence, and
  divergence of volume $|\Lambda_n| \to \infty$ in positive dimension.
* `QuantumSpin.exists_coupling_boundary_const`, `QuantumSpin.abs_finiteFreeEnergy_sub_cube_le`:
  summable interaction boundary estimates and cube block-decomposition free-energy comparison.
* `QuantumSpin.thermoLimitFreeEnergy`, `QuantumSpin.thermoLimitGroundStateFreeEnergy`:
  infinite-volume free energy per site $f(\beta, h)$ and ground-state energy per site $e_0(h)$.
* `QuantumSpin.tendstoUniformlyOn_finiteFreeEnergy_of_folner`,
  `QuantumSpin.tendstoUniformlyOn_finiteFreeEnergy_vanHove`,
  `QuantumSpin.tendstoLocallyUniformly_finiteFreeEnergy_vanHove`,
  `QuantumSpin.tendsto_finiteFreeEnergy_vanHove`,
  `QuantumSpin.tendsto_groundStateFreeEnergy_vanHove`: existence and Følner/van Hove independence
  of the thermodynamic limit at positive and zero temperature.
-/

@[expose] public section

noncomputable section

open Complex Filter NormedSpace Set Topology
open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator

namespace QuantumSpin

private lemma isHermitian_coe_smul_real' {m : Type*} {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (r : ℝ) : ((r : ℂ) • H).IsHermitian := by
  ext i j; simp [star_mul, hH.apply i j, mul_comm]

private lemma isHermitian_smul_real' {m : Type*} {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (r : ℝ) : (r • H).IsHermitian := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]; exact isHermitian_coe_smul_real' hH r

private lemma isHermitian_trace_ofReal' {m : Type*} [Fintype m] {M : Matrix m m ℂ}
    (hM : M.IsHermitian) : (M.trace.re : ℂ) = M.trace := by
  refine Complex.ext rfl (Complex.conj_eq_iff_im.mp <| ?_).symm
  simp only [Matrix.trace, Matrix.diag_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun N : Matrix m m ℂ ↦ N i i) hM.eq

private lemma isHermitian_finset_sum {m ι : Type*} (s : Finset ι) (f : ι → Matrix m m ℂ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.isHermitian_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isHermitian_siteOp_mul_siteOp {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (x y : V) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (siteOp n x A * siteOp n y A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, siteOp_conjTranspose,
    siteOp_conjTranspose, hA.eq]
  by_cases hxy : x = y
  · subst hxy; rfl
  · exact (siteOp_commute_of_ne n hxy A A).symm.eq

private lemma exp_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℂ) :
    NormedSpace.exp (Matrix.reindex e e A) = Matrix.reindex e e (NormedSpace.exp A) := by
  let _ : NormedAlgebra ℝ (Matrix α α ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let _ : NormedAlgebra ℝ (Matrix β β ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix β β ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  have hcont : Continuous φ.toRingHom :=
    (φ.toLinearEquiv.restrictScalars ℝ).continuous_of_finiteDimensional
  exact (NormedSpace.map_exp φ.toRingHom hcont A).symm

private lemma trace_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A : Matrix α α ℂ) : (Matrix.reindex e e A).trace = A.trace :=
  e.symm.sum_comp (fun i ↦ A i i)

private lemma neg_kronecker {m n p q : Type*} (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext ⟨_, _⟩ ⟨_, _⟩; simp [neg_mul]

private lemma kronecker_neg {m n p q : Type*} (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext ⟨_, _⟩ ⟨_, _⟩; simp [mul_neg]

private lemma sub_kronecker {m n p q : Type*} (A B : Matrix m n ℂ) (C : Matrix p q ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by ext ⟨_, _⟩ ⟨_, _⟩; simp [sub_mul]

private lemma kronecker_sub {m n p q : Type*} (A : Matrix m n ℂ) (B C : Matrix p q ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by ext ⟨_, _⟩ ⟨_, _⟩; simp [mul_sub]

private lemma sum_kronecker {m n p q ι : Type*} (s : Finset ι) (f : ι → Matrix m n ℂ)
    (B : Matrix p q ℂ) : (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, f i ⊗ₖ B := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.sum_apply, Finset.sum_mul]

private lemma kronecker_sum {m n p q ι : Type*} (A : Matrix m n ℂ) (s : Finset ι)
    (f : ι → Matrix p q ℂ) : A ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, A ⊗ₖ f i := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.sum_apply, Finset.mul_sum]

private def kroneckerOneAlgHom (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] : Matrix α α ℂ →ₐ[ℂ] Matrix (α × β) (α × β) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix β β ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' _ _ := by rw [← Matrix.mul_kronecker_mul, mul_one]
  map_zero' := Matrix.zero_kronecker _
  map_add' _ _ := Matrix.add_kronecker _ _ 1
  commutes' _ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
      simp [Algebra.algebraMap_eq_smul_one, h₁, h₂]

private def oneKroneckerAlgHom (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] : Matrix β β ℂ →ₐ[ℂ] Matrix (α × β) (α × β) ℂ where
  toFun B := (1 : Matrix α α ℂ) ⊗ₖ B
  map_one' := Matrix.one_kronecker_one
  map_mul' _ _ := by rw [← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := Matrix.kronecker_zero _
  map_add' _ _ := Matrix.kronecker_add 1 _ _
  commutes' _ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
      simp [Algebra.algebraMap_eq_smul_one, h₁, h₂]

private lemma exp_kronecker_add_kronecker {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix α α ℂ) ⊗ₖ B) =
      NormedSpace.exp A ⊗ₖ NormedSpace.exp B := by
  let _ : NormedAlgebra ℝ (Matrix α α ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let _ : NormedAlgebra ℝ (Matrix β β ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix β β ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let _ : NormedAlgebra ℝ (Matrix (α × β) (α × β) ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (α × β) (α × β) ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hcomm : Commute (A ⊗ₖ (1 : Matrix β β ℂ)) ((1 : Matrix α α ℂ) ⊗ₖ B) := by
    rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      mul_one, one_mul, mul_one, one_mul]
  have hcont1 : Continuous (kroneckerOneAlgHom α β).toRingHom :=
    ((kroneckerOneAlgHom α β).toLinearMap.restrictScalars ℝ).continuous_of_finiteDimensional
  have hcont2 : Continuous (oneKroneckerAlgHom α β).toRingHom :=
    ((oneKroneckerAlgHom α β).toLinearMap.restrictScalars ℝ).continuous_of_finiteDimensional
  have h1 : NormedSpace.exp (A ⊗ₖ (1 : Matrix β β ℂ)) = NormedSpace.exp A ⊗ₖ 1 :=
    (NormedSpace.map_exp (kroneckerOneAlgHom α β).toRingHom hcont1 A).symm
  have h2 : NormedSpace.exp ((1 : Matrix α α ℂ) ⊗ₖ B) = 1 ⊗ₖ NormedSpace.exp B :=
    (NormedSpace.map_exp (oneKroneckerAlgHom α β).toRingHom hcont2 B).symm
  rw [NormedSpace.exp_add_of_commute hcomm, h1, h2, ← Matrix.mul_kronecker_mul, mul_one, one_mul]

/-! ### Van Hove Sequences, Cubes, and Boxes -/

/-- A sequence of finite subsets $\Lambda_n \subset \mathbb{Z}^d$ is a van Hove sequence if each
$\Lambda_n$ is nonempty, $\Lambda_n \subseteq \Lambda_{n+1}$, $\bigcup_n \Lambda_n = \mathbb{Z}^d$,
and the boundary-to-volume ratio $|\partial \Lambda_n| / |\Lambda_n| \to 0$ as $n \to \infty$. -/
def IsVanHoveSequence {d : ℕ} (Λ : ℕ → Finset (Fin d → ℤ)) : Prop :=
  (∀ n, (Λ n).Nonempty) ∧ (∀ n, Λ n ⊆ Λ (n + 1)) ∧ (∀ x : Fin d → ℤ, ∃ n, x ∈ Λ n) ∧
  Filter.Tendsto (fun n ↦ (((Λ n).filter (fun x ↦
    ∃ dir : Fin d, x + Pi.single dir 1 ∉ Λ n ∨ x - Pi.single dir 1 ∉ Λ n)).card : ℝ) /
    ((Λ n).card : ℝ)) Filter.atTop (nhds 0)

/-- Definitional equation for `IsVanHoveSequence`. -/
theorem IsVanHoveSequence_def {d : ℕ} (Λ : ℕ → Finset (Fin d → ℤ)) :
    IsVanHoveSequence Λ ↔
      (∀ n, (Λ n).Nonempty) ∧ (∀ n, Λ n ⊆ Λ (n + 1)) ∧ (∀ x : Fin d → ℤ, ∃ n, x ∈ Λ n) ∧
      Filter.Tendsto (fun n ↦ (((Λ n).filter (fun x ↦
        ∃ dir : Fin d, x + Pi.single dir 1 ∉ Λ n ∨ x - Pi.single dir 1 ∉ Λ n)).card : ℝ) /
        ((Λ n).card : ℝ)) Filter.atTop (nhds 0) := Iff.rfl

/-- Along any van Hove sequence in positive dimension $d \ge 1$, the volume $|\Lambda_n|$ diverges
to $\infty$ as $n \to \infty$. -/
theorem tendsto_card_atTop_of_isVanHoveSequence {d : ℕ} (hd : 0 < d)
    {Λ : ℕ → Finset (Fin d → ℤ)} (hΛ : IsVanHoveSequence Λ) :
    Tendsto (fun n ↦ (Λ n).card) atTop atTop := by
  have hmono : Monotone Λ := monotone_nat_of_le_succ hΛ.2.1
  choose idx hidx using hΛ.2.2.1
  let ι : ℕ → (Fin d → ℤ) := fun k ↦ Pi.single ⟨0, hd⟩ (k : ℤ)
  have hι_inj : Function.Injective ι := fun a b h ↦
    Int.ofNat.inj (by simpa [ι] using congrFun h ⟨0, hd⟩)
  rw [Filter.tendsto_atTop_atTop]
  intro M
  let S : Finset (Fin d → ℤ) := (Finset.range M).image ι
  refine ⟨S.sup idx, fun n hn ↦ ?_⟩
  have hsub : S ⊆ Λ n := fun x hx ↦
    hmono ((Finset.le_sup hx).trans hn) (hidx x)
  calc M = (Finset.range M).card := Finset.card_range M |>.symm
    _ = S.card := (Finset.card_image_of_injective _ hι_inj).symm
    _ ≤ (Λ n).card := Finset.card_le_card hsub

/-- Centered lattice cube $[-n, n]^d \subset \mathbb{Z}^d$. -/
def cubeVanHove (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- Definitional equation for `cubeVanHove`. -/
theorem cubeVanHove_def (d n : ℕ) : cubeVanHove d n =
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ) := rfl

/-- Membership characterization for `cubeVanHove d n`. -/
@[simp] theorem mem_cubeVanHove {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ cubeVanHove d n ↔ ∀ j : Fin d, -(n : ℤ) ≤ x j ∧ x j ≤ (n : ℤ) := by simp [cubeVanHove]

/-- Cardinality of the centered lattice cube: $|[-n, n]^d| = (2n + 1)^d$. -/
@[simp] theorem card_cubeVanHove (d n : ℕ) : (cubeVanHove d n).card = (2 * n + 1) ^ d := by
  rw [cubeVanHove_def, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; omega

/-- Half-open lattice box $[0, \ell)^d \subset \mathbb{Z}^d$ representing the fundamental domain
of the discrete torus `TorusSite d ℓ`. -/
def boxVanHove (d ℓ : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (ℓ : ℤ)

/-- Definitional equation for `boxVanHove`. -/
theorem boxVanHove_def (d ℓ : ℕ) : boxVanHove d ℓ =
    Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (ℓ : ℤ) := rfl

/-- Membership characterization for `boxVanHove d ℓ`. -/
@[simp] theorem mem_boxVanHove {d ℓ : ℕ} {x : Fin d → ℤ} :
    x ∈ boxVanHove d ℓ ↔ ∀ j : Fin d, 0 ≤ x j ∧ x j < (ℓ : ℤ) := by simp [boxVanHove]

/-- Cardinality of `boxVanHove d ℓ`: $|[0, \ell)^d| = \ell^d$. -/
@[simp] theorem card_boxVanHove (d ℓ : ℕ) : (boxVanHove d ℓ).card = ℓ ^ d := by simp [boxVanHove]

/-- Internal nearest-neighbor lattice boundary $\partial B$ of a finite subset
$B \subset \mathbb{Z}^d$. -/
def vanHoveBoundary {d : ℕ} (B : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  B.filter (fun x ↦ ∃ dir : Fin d, x + Pi.single dir 1 ∉ B ∨ x - Pi.single dir 1 ∉ B)

/-- Definitional equation for `vanHoveBoundary`. -/
theorem vanHoveBoundary_def {d : ℕ} (B : Finset (Fin d → ℤ)) :
    vanHoveBoundary B = B.filter (fun x ↦
      ∃ dir : Fin d, x + Pi.single dir 1 ∉ B ∨ x - Pi.single dir 1 ∉ B) := rfl

/-- Membership characterization for `vanHoveBoundary`. -/
@[simp]
theorem mem_vanHoveBoundary {d : ℕ} {B : Finset (Fin d → ℤ)} {x : Fin d → ℤ} :
    x ∈ vanHoveBoundary B ↔
      x ∈ B ∧ ∃ dir : Fin d, x + Pi.single dir 1 ∉ B ∨ x - Pi.single dir 1 ∉ B :=
  Finset.mem_filter

private lemma card_vanHoveBoundary_box_le (d : ℕ) (a b : Fin d → ℤ) :
    let B := Fintype.piFinset fun j : Fin d ↦ Finset.Icc (a j) (b j)
    (vanHoveBoundary B).card ≤
      2 * ∑ dir : Fin d, ∏ j ∈ Finset.univ.erase dir, ((b j + 1 - a j).toNat) := by
  intro B
  have hsub : vanHoveBoundary B ⊆ Finset.univ.biUnion fun dir : Fin d ↦
      B.filter (fun x ↦ x dir = b dir ∨ x dir = a dir) := by
    intro x hx; obtain ⟨hxB, dir, hdir⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_biUnion.mpr ⟨dir, Finset.mem_univ dir, Finset.mem_filter.mpr ⟨hxB, ?_⟩⟩
    have hxIcc : ∀ j, a j ≤ x j ∧ x j ≤ b j := fun j ↦
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxB j)
    rcases hdir with hplus | hminus
    · left; by_contra hne; apply hplus
      rw [Fintype.mem_piFinset]; intro j; rw [Finset.mem_Icc, Pi.add_apply]
      by_cases hj : j = dir
      · subst hj; simp only [Pi.single_eq_same]; have := hxIcc j; omega
      · simp only [Pi.single_eq_of_ne hj, add_zero]; exact hxIcc j
    · right; by_contra hne; apply hminus
      rw [Fintype.mem_piFinset]; intro j; rw [Finset.mem_Icc, Pi.sub_apply]
      by_cases hj : j = dir
      · subst hj; simp only [Pi.single_eq_same]; have := hxIcc j; omega
      · simp only [Pi.single_eq_of_ne hj, sub_zero]; exact hxIcc j
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun dir _ ↦ ?_
  let f : ({x : Fin d → ℤ // x ∈ B.filter (fun x ↦ x dir = b dir ∨ x dir = a dir)}) →
      Bool × ({j : Fin d // j ≠ dir} → ℤ) :=
    fun x ↦ (decide (x.1 dir = b dir), fun j ↦ x.1 j.1)
  have hinj : Function.Injective f := by
    intro x y hxy; ext j
    have hx := (Finset.mem_filter.mp x.2).2; have hy := (Finset.mem_filter.mp y.2).2
    by_cases hj : j = dir
    · subst hj; have hb := congrArg Prod.fst hxy
      rcases hx with hx1 | hx1 <;> rcases hy with hy1 | hy1
      · rw [hx1, hy1]
      · by_cases hab_eq : a j = b j
        · rw [hx1, hy1, hab_eq]
        · exfalso; exact hab_eq (by simpa [f, hx1, hy1] using hb)
      · by_cases hab_eq : a j = b j
        · rw [hx1, hy1, hab_eq]
        · exfalso; exact hab_eq (by simpa [f, hx1, hy1] using hb)
      · rw [hx1, hy1]
    · exact congrFun (congrArg Prod.snd hxy) ⟨j, hj⟩
  let T : Finset (Bool × ({j : Fin d // j ≠ dir} → ℤ)) :=
    Finset.univ ×ˢ Fintype.piFinset (fun j : {j : Fin d // j ≠ dir} ↦ Finset.Icc (a j.1) (b j.1))
  have hmaps : ∀ x, f x ∈ T := fun x ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp (Finset.mem_filter.mp x.2).1 j.1⟩
  have hcard1 : (B.filter (fun x ↦ x dir = b dir ∨ x dir = a dir)).card ≤ T.card := by
    rw [← Fintype.card_coe]
    exact Finset.card_le_card_of_injOn f (fun x _ ↦ hmaps x) (fun x _ y _ h ↦ hinj h)
  refine hcard1.trans_eq ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Fintype.card_piFinset]
  congr 1
  refine (Finset.prod_subtype (Finset.univ.erase dir) (fun j ↦ by simp)
    (fun j ↦ (Finset.Icc (a j) (b j)).card)).symm.trans ?_
  exact Finset.prod_congr rfl fun j _ ↦ Int.card_Icc _ _

private lemma boundary_uniform_box_ratio_le (d s : ℕ) (hs : 0 < s) (a b : Fin d → ℤ)
    (hab : ∀ j, (b j + 1 - a j).toNat = s) :
    let B := Fintype.piFinset fun j : Fin d ↦ Finset.Icc (a j) (b j)
    ((vanHoveBoundary B).card : ℝ) / (B.card : ℝ) ≤ 2 * (d : ℝ) / (s : ℝ) := by
  intro B
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [vanHoveBoundary]
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    have hbd := card_vanHoveBoundary_box_le d a b
    have hbd_nat : (vanHoveBoundary B).card ≤ 2 * d * s ^ (d - 1) := by
      refine hbd.trans_eq ?_
      simp only [hab, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul]
      ring
    have hcard_nat : B.card = s ^ d := by
      dsimp only [B]; rw [Fintype.card_piFinset]
      have hterm : ∀ j : Fin d, (Finset.Icc (a j) (b j)).card = s := fun j ↦ by
        rw [Int.card_Icc]; exact hab j
      simp [hterm]
    have hbd_real : ((vanHoveBoundary B).card : ℝ) ≤ 2 * (d : ℝ) * (s : ℝ) ^ (d - 1) := by
      exact_mod_cast hbd_nat
    rw [hcard_nat]
    have hden_pos : (0 : ℝ) < ((s ^ d : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    calc ((vanHoveBoundary B).card : ℝ) * (s : ℝ)
        ≤ (2 * (d : ℝ) * (s : ℝ) ^ (d - 1)) * (s : ℝ) :=
          mul_le_mul_of_nonneg_right hbd_real (by positivity)
      _ = 2 * (d : ℝ) * ((s : ℝ) ^ (d - 1) * (s : ℝ)) := by ring
      _ = 2 * (d : ℝ) * ((s ^ d : ℕ) : ℝ) := by
          congr 1; push_cast; rw [← pow_succ, Nat.sub_add_cancel hd]

/-- The centered cubes `cubeVanHove d` form a van Hove sequence in $\mathbb{Z}^d$. -/
theorem isVanHoveSequence_cube (d : ℕ) : IsVanHoveSequence (cubeVanHove d) := by
  refine ⟨fun n ↦ ⟨0, mem_cubeVanHove.mpr fun _ ↦ ⟨by simp, by simp⟩⟩,
    fun n x hx ↦ mem_cubeVanHove.mpr fun j ↦
      ⟨by have := (mem_cubeVanHove.mp hx j).1; omega,
       by have := (mem_cubeVanHove.mp hx j).2; omega⟩,
    fun x ↦ ⟨Finset.univ.sup (fun j : Fin d ↦ (x j).natAbs),
      mem_cubeVanHove.mpr fun j ↦ by
        have hle : (x j).natAbs ≤ Finset.univ.sup (fun i : Fin d ↦ (x i).natAbs) :=
          Finset.le_sup (f := fun i : Fin d ↦ (x i).natAbs) (Finset.mem_univ j)
        omega⟩, ?_⟩
  have hbound : ∀ n : ℕ,
      (((cubeVanHove d n).filter (fun x ↦
        ∃ dir : Fin d, x + Pi.single dir 1 ∉ cubeVanHove d n ∨
          x - Pi.single dir 1 ∉ cubeVanHove d n)).card : ℝ) /
        ((cubeVanHove d n).card : ℝ) ≤ (2 * (d : ℝ)) / (2 * (n : ℝ) + 1) := fun n ↦ by
    have hcube_eq : cubeVanHove d n =
        Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ) := rfl
    have hle := boundary_uniform_box_ratio_le d (2 * n + 1) (by omega)
      (fun _ ↦ -(n : ℤ)) (fun _ ↦ (n : ℤ)) (fun _ ↦ by omega)
    rw [← hcube_eq] at hle
    exact hle.trans_eq (by push_cast; rfl)
  refine squeeze_zero'
    (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Eventually.of_forall hbound) ?_
  exact tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)

/-- The boundary-to-volume ratio of the boxes `boxVanHove d (n + 1)` converges to `0` as
$n \to \infty$. -/
theorem tendsto_boundary_boxVanHove (d : ℕ) :
    Tendsto (fun n : ℕ ↦ ((vanHoveBoundary (boxVanHove d (n + 1))).card : ℝ) /
        ((boxVanHove d (n + 1)).card : ℝ)) atTop (nhds 0) := by
  have hbound : ∀ n : ℕ,
      ((vanHoveBoundary (boxVanHove d (n + 1))).card : ℝ) /
        ((boxVanHove d (n + 1)).card : ℝ) ≤ (2 * (d : ℝ)) / ((n : ℝ) + 1) := fun n ↦ by
    have hbox_eq : boxVanHove d (n + 1) =
        Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (0 : ℤ) (n : ℤ) := by
      ext x; simp only [mem_boxVanHove, Fintype.mem_piFinset, Finset.mem_Icc]
      exact forall_congr' fun _ ↦ by omega
    have hle := boundary_uniform_box_ratio_le d (n + 1) (by omega)
      (fun _ ↦ (0 : ℤ)) (fun _ ↦ (n : ℤ)) (fun _ ↦ by omega)
    rw [← hbox_eq] at hle
    exact hle.trans_eq (by push_cast; rfl)
  refine squeeze_zero'
    (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Eventually.of_forall hbound) ?_
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-! ### Summable Coupling Boundary Estimates and Cube Block Subadditivity -/

private lemma int_discrete_ivt (P : ℤ → Prop) (a b : ℤ) (ha : P a) (hb : ¬ P b) :
    ∃ t : ℤ, min a b ≤ t ∧ t + 1 ≤ max a b ∧ ((P t ∧ ¬ P (t + 1)) ∨ (¬ P t ∧ P (t + 1))) := by
  classical
  have hind : ∀ n : ℕ, ∀ x y : ℤ, (y - x).natAbs = n → P x → ¬ P y →
      ∃ t : ℤ, min x y ≤ t ∧ t + 1 ≤ max x y ∧
        ((P t ∧ ¬ P (t + 1)) ∨ (¬ P t ∧ P (t + 1))) := fun n ↦ by
    induction n with
    | zero => intro x y hxy hx hy; exact absurd ((by omega : x = y) ▸ hx) hy
    | succ n ih =>
      intro x y hxy hx hy
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · by_cases hx1 : P (x + 1)
        · obtain ⟨t, ht1, ht2, hP⟩ := ih (x + 1) y (by omega) hx1 hy
          exact ⟨t, by omega, by omega, hP⟩
        · exact ⟨x, by omega, by omega, Or.inl ⟨hx, hx1⟩⟩
      · exact absurd hx hy
      · by_cases hx1 : P (x - 1)
        · obtain ⟨t, ht1, ht2, hP⟩ := ih (x - 1) y (by omega) hx1 hy
          exact ⟨t, by omega, by omega, hP⟩
        · exact ⟨x - 1, by omega, by omega, Or.inr ⟨hx1, by simpa using hx⟩⟩
  exact hind (b - a).natAbs a b rfl ha hb

private lemma exists_mem_boundary_of_box {d : ℕ} (B : Finset (Fin d → ℤ))
    (lo hi : Fin d → ℤ) (u v : Fin d → ℤ)
    (hu_box : ∀ j, lo j ≤ u j ∧ u j ≤ hi j) (hv_box : ∀ j, lo j ≤ v j ∧ v j ≤ hi j)
    (hu : u ∈ B) (hv : v ∉ B) :
    ∃ p ∈ vanHoveBoundary B, ∀ j, lo j ≤ p j ∧ p j ≤ hi j := by
  classical
  let w : ℕ → Fin d → ℤ := fun k j ↦ if (j : ℕ) < k then v j else u j
  have hw0 : w 0 ∈ B := by simpa [w] using hu
  have hwd : w d ∉ B := by rwa [show w d = v from funext fun j ↦ by simp [w, j.isLt]]
  have hstep : ∃ k : ℕ, k < d ∧ w k ∈ B ∧ w (k + 1) ∉ B := by
    by_contra hnone; push Not at hnone
    have hall : ∀ k : ℕ, k ≤ d → w k ∈ B := fun k ↦ by
      induction k with
      | zero => intro _; exact hw0
      | succ k ih => intro hk; exact hnone k (by omega) (ih (by omega))
    exact hwd (hall d le_rfl)
  obtain ⟨k, hk, hwk, hwk1⟩ := hstep
  let dir : Fin d := ⟨k, hk⟩
  have hwk_eq : w (k + 1) = Function.update (w k) dir (v dir) := by
    ext j; by_cases hj : j = dir
    · subst hj; simp [w, dir]
    · have hj_ne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
      have hlt_iff : ((j : ℕ) < k + 1) ↔ ((j : ℕ) < k) := by omega
      simp [w, dir, hj, hlt_iff]
  have hwk_other : ∀ j, j ≠ dir → lo j ≤ w k j ∧ w k j ≤ hi j := fun j _ ↦ by
    dsimp only [w]; split_ifs <;> [exact hv_box j; exact hu_box j]
  have hwk_dir : w k dir = u dir := by simp [w, dir]
  obtain ⟨t, ht1, ht2, hP⟩ := int_discrete_ivt (fun s ↦ Function.update (w k) dir s ∈ B)
    (u dir) (v dir) (by simpa [← hwk_dir] using hwk) (by simpa [← hwk_eq] using hwk1)
  have hmin_lo : lo dir ≤ min (u dir) (v dir) := le_min (hu_box dir).1 (hv_box dir).1
  have hmax_hi : max (u dir) (v dir) ≤ hi dir := max_le (hu_box dir).2 (hv_box dir).2
  have hadd_eq : Function.update (w k) dir t + Pi.single dir 1 =
      Function.update (w k) dir (t + 1) := by ext j; by_cases hj : j = dir <;> simp [hj]
  have hsub_eq : Function.update (w k) dir (t + 1) - Pi.single dir 1 =
      Function.update (w k) dir t := by ext j; by_cases hj : j = dir <;> simp [hj]
  rcases hP with ⟨hPt, hPt1⟩ | ⟨hPt, hPt1⟩
  · refine ⟨Function.update (w k) dir t,
      Finset.mem_filter.mpr ⟨hPt, ⟨dir, Or.inl (by rwa [hadd_eq])⟩⟩, fun j ↦ ?_⟩
    by_cases hj : j = dir
    · subst hj; simpa using (⟨by omega, by omega⟩ : lo dir ≤ t ∧ t ≤ hi dir)
    · simpa [Function.update_of_ne hj] using hwk_other j hj
  · refine ⟨Function.update (w k) dir (t + 1),
      Finset.mem_filter.mpr ⟨hPt1, ⟨dir, Or.inr (by rwa [hsub_eq])⟩⟩, fun j ↦ ?_⟩
    by_cases hj : j = dir
    · subst hj; simpa using (⟨by omega, by omega⟩ : lo dir ≤ t + 1 ∧ t + 1 ≤ hi dir)
    · simpa [Function.update_of_ne hj] using hwk_other j hj

private def boxSpan {d : ℕ} (z : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j : Fin d ↦ Finset.Icc (min 0 (z j)) (max 0 (z j))

private lemma card_filter_sub_notMem_le {d : ℕ} (B : Finset (Fin d → ℤ)) (z : Fin d → ℤ) :
    (B.filter (fun x ↦ x - z ∉ B)).card ≤ (vanHoveBoundary B).card * (boxSpan z).card := by
  have hsub : B.filter (fun x ↦ x - z ∉ B) ⊆
      (vanHoveBoundary B).biUnion (fun p ↦ (boxSpan z).image (fun δ ↦ p + δ)) := by
    intro x hx; obtain ⟨hxB, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨p, hpB, hpbox⟩ := exists_mem_boundary_of_box B
      (fun j ↦ min (x j) ((x - z) j)) (fun j ↦ max (x j) ((x - z) j)) x (x - z)
      (fun j ↦ ⟨min_le_left _ _, le_max_left _ _⟩)
      (fun j ↦ ⟨min_le_right _ _, le_max_right _ _⟩) hxB hxz
    refine Finset.mem_biUnion.mpr ⟨p, hpB, Finset.mem_image.mpr
      ⟨x - p, Fintype.mem_piFinset.mpr fun j ↦ ?_, by ext j; simp⟩⟩
    rw [Finset.mem_Icc, Pi.sub_apply]; have hpj := hpbox j; rw [Pi.sub_apply] at hpj; omega
  exact (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans
    (Finset.sum_le_card_nsmul _ _ _ fun _ _ ↦ Finset.card_image_le))

/-- Truncation of summable couplings into a finite core `F` and a boundary-controlled
cross-interaction bound
$\sum_{x \in B} \sum_{y \in \Lambda \setminus B} |J_k(x - y)| \le
C |\partial B| + \varepsilon |B|$. -/
theorem exists_coupling_boundary_const {d : ℕ}
    {J : Fin 3 → (Fin d → ℤ) → ℝ} (hJ_sum : ∀ k, Summable (J k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset (Fin d → ℤ)) (C : ℝ), 0 ≤ C ∧
      (∀ (k : Fin 3) (T : Finset (Fin d → ℤ)),
        Disjoint F T → ∑ z ∈ T, |J k z| ≤ ε) ∧
      (∀ (B Λ : Finset (Fin d → ℤ)) (k : Fin 3),
        ∑ x ∈ B, ∑ y ∈ Λ \ B, |J k (x - y)| ≤
          C * ((vanHoveBoundary B).card : ℝ) + ε * (B.card : ℝ)) := by
  let f : (Fin d → ℤ) → ℝ := fun z ↦ ∑ k : Fin 3, |J k z|
  have hf_sum : Summable f := summable_sum fun k _ ↦ (hJ_sum k).abs
  have hf_nn : ∀ z, 0 ≤ f z := fun z ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨F, hF⟩ := eventually_atTop.mp (hf_sum.hasSum.eventually (Metric.ball_mem_nhds _ hε))
  have hF_tail : ∑' z, f z - ∑ z ∈ F, f z < ε := by
    have hdist := Metric.mem_ball'.mp (hF F le_rfl)
    rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf_sum.sum_le_tsum F fun z _ ↦ hf_nn z))]
      at hdist
  have hdisj_bound : ∀ (k : Fin 3) (T : Finset (Fin d → ℤ)),
      Disjoint F T → ∑ z ∈ T, |J k z| ≤ ε := by
    intro k T hdisj
    have hle_f : ∑ z ∈ T, |J k z| ≤ ∑ z ∈ T, f z := Finset.sum_le_sum fun z _ ↦
      Finset.single_le_sum (f := fun j ↦ |J j z|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
    have hsum_union : ∑ z ∈ F, f z + ∑ z ∈ T, f z ≤ ∑' z, f z := by
      rw [← Finset.sum_union hdisj]; exact hf_sum.sum_le_tsum (F ∪ T) fun z _ ↦ hf_nn z
    linarith
  let C : ℝ := ∑ z ∈ F, f z * ((boxSpan z).card : ℝ)
  refine ⟨F, C, Finset.sum_nonneg fun z _ ↦ mul_nonneg (hf_nn z) (Nat.cast_nonneg _),
    hdisj_bound, fun B Λ k ↦ ?_⟩
  have hsplit : ∀ x : Fin d → ℤ,
      ∑ y ∈ Λ \ B, |J k (x - y)| =
        ∑ y ∈ (Λ \ B).filter (fun y ↦ x - y ∈ F), |J k (x - y)| +
        ∑ y ∈ (Λ \ B).filter (fun y ↦ x - y ∉ F), |J k (x - y)| := fun x ↦
    (Finset.sum_filter_add_sum_filter_not (Λ \ B) (fun y ↦ x - y ∈ F) _).symm
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hpart1 : ∑ x ∈ B, ∑ y ∈ (Λ \ B).filter (fun y ↦ x - y ∈ F), |J k (x - y)| ≤
      C * ((vanHoveBoundary B).card : ℝ) := by
    have hterm : ∀ x ∈ B, ∑ y ∈ (Λ \ B).filter (fun y ↦ x - y ∈ F), |J k (x - y)| ≤
        ∑ z ∈ F, |J k z| * (if x - z ∉ B then (1 : ℝ) else 0) := fun x _ ↦ by
      rw [← Finset.sum_image (f := fun z ↦ |J k z|) (fun _ _ _ _ h ↦ sub_right_injective h)]
      have himg_sub : ((Λ \ B).filter (fun y ↦ x - y ∈ F)).image (fun y ↦ x - y) ⊆
          F.filter (fun z ↦ x - z ∉ B) := by
        intro z hz; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.2, by simpa using (Finset.mem_sdiff.mp hy.1).2⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ abs_nonneg _).trans_eq ?_
      rw [Finset.sum_filter]; simp only [mul_ite, mul_one, mul_zero]
    refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_comm]
    have hinner : ∀ z ∈ F,
        ∑ x ∈ B, |J k z| * (if x - z ∉ B then (1 : ℝ) else 0) ≤
          f z * ((boxSpan z).card : ℝ) * ((vanHoveBoundary B).card : ℝ) := fun z _ ↦ by
      rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hJk : |J k z| ≤ f z :=
        Finset.single_le_sum (f := fun j ↦ |J j z|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
      have hcard_le : ((B.filter (fun x ↦ x - z ∉ B)).card : ℝ) ≤
          ((vanHoveBoundary B).card : ℝ) * ((boxSpan z).card : ℝ) := by
        exact_mod_cast card_filter_sub_notMem_le B z
      calc |J k z| * ((B.filter (fun x ↦ x - z ∉ B)).card : ℝ)
          ≤ f z * (((vanHoveBoundary B).card : ℝ) * ((boxSpan z).card : ℝ)) :=
            mul_le_mul hJk hcard_le (Nat.cast_nonneg _) (hf_nn z)
        _ = f z * ((boxSpan z).card : ℝ) * ((vanHoveBoundary B).card : ℝ) := by ring
    exact (Finset.sum_le_sum hinner).trans_eq (Finset.sum_mul _ _ _).symm
  have hpart2 : ∑ x ∈ B, ∑ y ∈ (Λ \ B).filter (fun y ↦ x - y ∉ F), |J k (x - y)| ≤
      ε * (B.card : ℝ) := by
    have hrow : ∀ x ∈ B, ∑ y ∈ (Λ \ B).filter (fun y ↦ x - y ∉ F), |J k (x - y)| ≤ ε :=
      fun x _ ↦ by
        let S := ((Λ \ B).filter (fun y ↦ x - y ∉ F)).image (fun y ↦ x - y)
        rw [← Finset.sum_image (f := fun z ↦ |J k z|) (fun _ _ _ _ h ↦ sub_right_injective h)]
        exact hdisj_bound k S (Finset.disjoint_left.mpr fun z hzF hzS ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzS; exact (Finset.mem_filter.mp hy).2 hzF)
    exact (Finset.sum_le_sum hrow).trans_eq (by simp [mul_comm])
  exact add_le_add hpart1 hpart2

private def shiftedCube (d L : ℕ) (a : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (cubeVanHove d L).image (fun r j ↦ (2 * (L : ℤ) + 1) * a j + r j)

private def blockIndex {d : ℕ} (L : ℕ) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun j ↦ (x j + (L : ℤ)) / (2 * (L : ℤ) + 1)

private lemma mem_shiftedCube {d L : ℕ} {a x : Fin d → ℤ} :
    x ∈ shiftedCube d L a ↔
      ∀ j : Fin d, (2 * (L : ℤ) + 1) * a j - (L : ℤ) ≤ x j ∧
        x j ≤ (2 * (L : ℤ) + 1) * a j + (L : ℤ) := by
  simp only [shiftedCube, Finset.mem_image, mem_cubeVanHove]
  constructor
  · rintro ⟨r, hr, rfl⟩ j; have := hr j; dsimp; omega
  · intro hx; refine ⟨fun j ↦ x j - (2 * (L : ℤ) + 1) * a j, fun j ↦ ?_, by ext j; simp⟩
    have := hx j; dsimp; omega

private lemma mem_shiftedCube_blockIndex {d : ℕ} (L : ℕ) (x : Fin d → ℤ) :
    x ∈ shiftedCube d L (blockIndex L x) := by
  rw [mem_shiftedCube]; intro j
  have hM : (0 : ℤ) < 2 * (L : ℤ) + 1 := by omega
  have hdiv := Int.mul_ediv_add_emod (x j + (L : ℤ)) (2 * (L : ℤ) + 1)
  have hmod0 : 0 ≤ (x j + (L : ℤ)) % (2 * (L : ℤ) + 1) := Int.emod_nonneg _ hM.ne'
  have hmod1 : (x j + (L : ℤ)) % (2 * (L : ℤ) + 1) < 2 * (L : ℤ) + 1 := Int.emod_lt_of_pos _ hM
  dsimp only [blockIndex]; omega

private lemma blockIndex_eq_of_mem_shiftedCube {d L : ℕ} {a x : Fin d → ℤ}
    (hx : x ∈ shiftedCube d L a) : blockIndex L x = a := by
  rw [mem_shiftedCube] at hx; ext j; dsimp only [blockIndex]
  have hM : (0 : ℤ) < 2 * (L : ℤ) + 1 := by omega
  have hdiv := Int.mul_ediv_add_emod (x j + (L : ℤ)) (2 * (L : ℤ) + 1)
  have hmod0 : 0 ≤ (x j + (L : ℤ)) % (2 * (L : ℤ) + 1) := Int.emod_nonneg _ hM.ne'
  have hmod1 : (x j + (L : ℤ)) % (2 * (L : ℤ) + 1) < 2 * (L : ℤ) + 1 := Int.emod_lt_of_pos _ hM
  have hxj := hx j; set q := (x j + (L : ℤ)) / (2 * (L : ℤ) + 1)
  have h1 : (2 * (L : ℤ) + 1) * (q - a j) < 2 * (L : ℤ) + 1 := by nlinarith
  have h2 : (2 * (L : ℤ) + 1) * (a j - q) < 2 * (L : ℤ) + 1 := by nlinarith
  have hlt1 : q - a j < 1 := by nlinarith
  have hlt2 : a j - q < 1 := by nlinarith
  omega

private lemma shiftedCube_disjoint {d L : ℕ} {a b : Fin d → ℤ} (hab : a ≠ b) :
    Disjoint (shiftedCube d L a) (shiftedCube d L b) :=
  Finset.disjoint_left.mpr fun _ hxa hxb ↦
    hab ((blockIndex_eq_of_mem_shiftedCube hxa).symm.trans (blockIndex_eq_of_mem_shiftedCube hxb))

private lemma card_shiftedCube (d L : ℕ) (a : Fin d → ℤ) :
    (shiftedCube d L a).card = (cubeVanHove d L).card :=
  Finset.card_image_of_injective _ fun _ _ h ↦ funext fun j ↦ add_left_cancel (congrFun h j)

private lemma shiftedCube_eq_image_add (d L : ℕ) (a : Fin d → ℤ) :
    shiftedCube d L a = (cubeVanHove d L).image (· + fun j ↦ (2 * (L : ℤ) + 1) * a j) := by
  ext x; simp only [shiftedCube, Finset.mem_image]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by ext j; exact (add_comm _ _).trans (congrFun h j),
     fun h ↦ by ext j; exact (add_comm _ _).trans (congrFun h j)⟩

private def subHamiltonian {d : ℕ} (twoS : ℕ) (Λ B : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ :=
  -(∑ k : Fin 3, ∑ x : Λ, ∑ y : Λ, if x.1 ∈ B ∧ y.1 ∈ B then (J k (x.1 - y.1) : ℂ) •
    (siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k)) else 0) -
  (h : ℂ) • ∑ x : Λ, if x.1 ∈ B then siteOp (twoS + 1) x (spinOp twoS 2) else 0

private lemma subHamiltonian_eq_coe_sum {d : ℕ} (twoS : ℕ) {Λ B : Finset (Fin d → ℤ)}
    (hB : B ⊆ Λ) (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    subHamiltonian twoS Λ B J h =
      -(∑ k : Fin 3, ∑ x : B, ∑ y : B, (J k (x.1 - y.1) : ℂ) •
        (siteOp (twoS + 1) ⟨x.1, hB x.2⟩ (spinOp twoS k) *
          siteOp (twoS + 1) ⟨y.1, hB y.2⟩ (spinOp twoS k))) -
      (h : ℂ) • ∑ x : B, siteOp (twoS + 1) ⟨x.1, hB x.2⟩ (spinOp twoS 2) := by
  have hsum1 : ∀ (f : Λ → Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ),
      (∑ x : Λ, if x.1 ∈ B then f x else 0) = ∑ x : B, f ⟨x.1, hB x.2⟩ := fun f ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun x _ ↦ ⟨⟨x.1, hB x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  simp only [subHamiltonian]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hxy : ∀ x : Λ, (∑ y : Λ, if x.1 ∈ B ∧ y.1 ∈ B then
        (J k (x.1 - y.1) : ℂ) • (siteOp (twoS + 1) x (spinOp twoS k) *
          siteOp (twoS + 1) y (spinOp twoS k)) else 0) =
        if x.1 ∈ B then ∑ y : B, (J k (x.1 - y.1) : ℂ) •
          (siteOp (twoS + 1) x (spinOp twoS k) *
            siteOp (twoS + 1) ⟨y.1, hB y.2⟩ (spinOp twoS k)) else 0 := fun x ↦ by
      by_cases hx : x.1 ∈ B
      · simp only [hx, true_and, ↓reduceIte]; exact hsum1 _
      · simp [hx]
    simp_rw [hxy]; exact hsum1 _
  · exact congrArg ((h : ℂ) • ·) (hsum1 _)

private lemma isHermitian_subHamiltonian {d : ℕ} (twoS : ℕ) (Λ B : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    (subHamiltonian twoS Λ B J h).IsHermitian := by
  refine Matrix.IsHermitian.sub (Matrix.IsHermitian.neg ?_) ?_
  · refine isHermitian_finset_sum Finset.univ _ fun k _ ↦
      isHermitian_finset_sum Finset.univ _ fun x _ ↦
        isHermitian_finset_sum Finset.univ _ fun y _ ↦ ?_
    split_ifs
    · exact isHermitian_coe_smul_real'
        (isHermitian_siteOp_mul_siteOp (twoS + 1) x y (isHermitian_spinOp twoS k)) _
    · exact Matrix.isHermitian_zero
  · refine isHermitian_coe_smul_real' (isHermitian_finset_sum Finset.univ _ fun x _ ↦ ?_) h
    split_ifs
    · exact IsHermitian.siteOp (isHermitian_spinOp twoS 2)
    · exact Matrix.isHermitian_zero

private lemma spinPartition_image_add {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (v : Fin d → ℤ) (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) :
    spinPartition twoS (Λ.image (· + v)) J β h = spinPartition twoS Λ J β h := by
  let Λ' := Λ.image (· + v)
  let e : Λ ≃ Λ' :=
    { toFun := fun x ↦ ⟨x.1 + v, Finset.mem_image_of_mem _ x.2⟩
      invFun := fun y ↦ ⟨y.1 - v, by
        obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp y.2; simpa [← hxv] using hx⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  let π := Equiv.piCongrLeft (fun _ : Λ' ↦ Fin (twoS + 1)) e
  let φ := Matrix.reindexAlgEquiv ℂ ℂ π
  have hH : φ (spinHamiltonian twoS Λ J h) = spinHamiltonian twoS Λ' J h := by
    rw [spinHamiltonian_def, spinHamiltonian_def]
    simp only [map_sub, map_neg, map_smul, map_sum, map_mul]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← e.sum_comp]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← e.sum_comp]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      change _ = (J k ((e x).1 - (e y).1) : ℂ) • _
      dsimp only [φ]
      rw [Matrix.coe_reindexAlgEquiv, reindex_siteOp, reindex_siteOp,
        show (e x).1 - (e y).1 = x.1 - y.1 by simp [e]]
    · rw [← e.sum_comp]
      exact congrArg ((h : ℂ) • ·) (Finset.sum_congr rfl fun x _ ↦ by
        dsimp only [φ]; rw [Matrix.coe_reindexAlgEquiv, reindex_siteOp])
  rw [spinPartition_def, spinPartition_def, gibbsPartition_def, gibbsPartition_def]
  have hβH : -(β • spinHamiltonian twoS Λ' J h) =
      Matrix.reindex π π (-(β • spinHamiltonian twoS Λ J h)) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), ← hH,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change _ = φ (-((β : ℂ) • spinHamiltonian twoS Λ J h)); rw [map_neg, map_smul]; rfl
  rw [hβH, exp_reindex, trace_reindex]

private lemma finiteFreeEnergy_shiftedCube {d : ℕ} (twoS L : ℕ) (a : Fin d → ℤ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) :
    finiteFreeEnergy twoS (shiftedCube d L a) J β h =
      finiteFreeEnergy twoS (cubeVanHove d L) J β h := by
  rw [finiteFreeEnergy_def, finiteFreeEnergy_def, card_shiftedCube,
    shiftedCube_eq_image_add, spinPartition_image_add]

private lemma gibbsPartition_reindex_sum {Λ₁ Λ₂ : Type*} [Fintype Λ₁] [DecidableEq Λ₁]
    [Fintype Λ₂] [DecidableEq Λ₂] (n : ℕ)
    (H₁ : Matrix (Λ₁ → Fin n) (Λ₁ → Fin n) ℂ) (hH₁ : H₁.IsHermitian)
    (H₂ : Matrix (Λ₂ → Fin n) (Λ₂ → Fin n) ℂ) (hH₂ : H₂.IsHermitian)
    (H : Matrix ((Λ₁ ⊕ Λ₂) → Fin n) ((Λ₁ ⊕ Λ₂) → Fin n) ℂ)
    (hH : Matrix.reindex (piSumEquiv Λ₁ Λ₂ n) (piSumEquiv Λ₁ Λ₂ n) H =
      H₁ ⊗ₖ (1 : Matrix (Λ₂ → Fin n) (Λ₂ → Fin n) ℂ) +
      (1 : Matrix (Λ₁ → Fin n) (Λ₁ → Fin n) ℂ) ⊗ₖ H₂) :
    gibbsPartition H = gibbsPartition H₁ * gibbsPartition H₂ := by
  let π := piSumEquiv Λ₁ Λ₂ n
  have hneg : Matrix.reindex π π (-H) = (-H₁) ⊗ₖ 1 + 1 ⊗ₖ (-H₂) := by
    rw [Matrix.reindex_apply, Matrix.submatrix_neg]
    change -(Matrix.reindex π π H) = _
    rw [hH, neg_add, ← neg_kronecker, ← kronecker_neg]
  rw [gibbsPartition_def, ← trace_reindex π (NormedSpace.exp (-H)), ← exp_reindex π (-H),
    hneg, exp_kronecker_add_kronecker, Matrix.trace_kronecker,
    ← isHermitian_trace_ofReal' hH₁.neg.exp, ← isHermitian_trace_ofReal' hH₂.neg.exp,
    ← Complex.ofReal_mul, Complex.ofReal_re, gibbsPartition_def, gibbsPartition_def]

private lemma reindex_subHamiltonian_split {d : ℕ} (twoS : ℕ)
    (Λ₁ Λ₂ Λ B : Finset (Fin d → ℤ)) (e : Λ₁ ⊕ Λ₂ ≃ Λ)
    (he_inl : ∀ x : Λ₁, (e (Sum.inl x)).1 = x.1)
    (he_inr : ∀ y : Λ₂, (e (Sum.inr y)).1 = y.1)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    let π := (Equiv.piCongrLeft (fun _ : Λ₁ ⊕ Λ₂ ↦ Fin (twoS + 1)) e.symm).trans
      (piSumEquiv Λ₁ Λ₂ (twoS + 1))
    (∀ _ : B ⊆ Λ₁, Matrix.reindex π π (subHamiltonian twoS Λ B J h) =
      subHamiltonian twoS Λ₁ B J h ⊗ₖ
        (1 : Matrix (Λ₂ → Fin (twoS + 1)) (Λ₂ → Fin (twoS + 1)) ℂ)) ∧
    (∀ _ : B ⊆ Λ₂, Matrix.reindex π π (subHamiltonian twoS Λ B J h) =
      (1 : Matrix (Λ₁ → Fin (twoS + 1)) (Λ₁ → Fin (twoS + 1)) ℂ) ⊗ₖ
        subHamiltonian twoS Λ₂ B J h) := by
  intro π
  let φ₁ := Matrix.reindexAlgEquiv ℂ ℂ
    (Equiv.piCongrLeft (fun _ : Λ₁ ⊕ Λ₂ ↦ Fin (twoS + 1)) e.symm)
  let φ₂ := Matrix.reindexAlgEquiv ℂ ℂ (piSumEquiv Λ₁ Λ₂ (twoS + 1))
  have hcomp : ∀ M, Matrix.reindex π π M = φ₂ (φ₁ M) := fun M ↦ by ext ⟨_, _⟩ ⟨_, _⟩; rfl
  have hsite_inl : ∀ (x : Λ₁) A, φ₂ (φ₁ (siteOp (twoS + 1) (e (Sum.inl x)) A)) =
      siteOp (twoS + 1) x A ⊗ₖ (1 : Matrix (Λ₂ → Fin (twoS + 1)) (Λ₂ → Fin (twoS + 1)) ℂ) := by
    intro x A
    have hx : φ₁ (siteOp (twoS + 1) (e (Sum.inl x)) A) = siteOp (twoS + 1) (Sum.inl x) A := by
      dsimp only [φ₁]; rw [Matrix.coe_reindexAlgEquiv, reindex_siteOp, e.symm_apply_apply]
    rw [hx]; exact reindex_siteOp_inl (twoS + 1) x A
  have hsite_inr : ∀ (y : Λ₂) A, φ₂ (φ₁ (siteOp (twoS + 1) (e (Sum.inr y)) A)) =
      (1 : Matrix (Λ₁ → Fin (twoS + 1)) (Λ₁ → Fin (twoS + 1)) ℂ) ⊗ₖ siteOp (twoS + 1) y A := by
    intro y A
    have hy : φ₁ (siteOp (twoS + 1) (e (Sum.inr y)) A) = siteOp (twoS + 1) (Sum.inr y) A := by
      dsimp only [φ₁]; rw [Matrix.coe_reindexAlgEquiv, reindex_siteOp, e.symm_apply_apply]
    rw [hy]; exact reindex_siteOp_inr (twoS + 1) y A
  refine ⟨fun hB1 ↦ ?_, fun hB2 ↦ ?_⟩
  · have hB : B ⊆ Λ := fun z hz ↦ by
      have hm := (e (Sum.inl ⟨z, hB1 hz⟩)).2
      rwa [show (e (Sum.inl ⟨z, hB1 hz⟩)).1 = z from he_inl ⟨z, hB1 hz⟩] at hm
    have hpt : ∀ x : B, (⟨x.1, hB x.2⟩ : Λ) = e (Sum.inl ⟨x.1, hB1 x.2⟩) := fun x ↦
      Subtype.ext (he_inl ⟨x.1, hB1 x.2⟩).symm
    rw [hcomp, subHamiltonian_eq_coe_sum twoS hB, subHamiltonian_eq_coe_sum twoS hB1]
    simp only [hpt, map_sub, map_neg, map_smul, map_sum, map_mul, hsite_inl,
      ← Matrix.mul_kronecker_mul, mul_one, ← Matrix.smul_kronecker, ← sum_kronecker,
      ← neg_kronecker, ← sub_kronecker]
  · have hB : B ⊆ Λ := fun z hz ↦ by
      have hm := (e (Sum.inr ⟨z, hB2 hz⟩)).2
      rwa [show (e (Sum.inr ⟨z, hB2 hz⟩)).1 = z from he_inr ⟨z, hB2 hz⟩] at hm
    have hpt : ∀ x : B, (⟨x.1, hB x.2⟩ : Λ) = e (Sum.inr ⟨x.1, hB2 x.2⟩) := fun x ↦
      Subtype.ext (he_inr ⟨x.1, hB2 x.2⟩).symm
    rw [hcomp, subHamiltonian_eq_coe_sum twoS hB, subHamiltonian_eq_coe_sum twoS hB2]
    simp only [hpt, map_sub, map_neg, map_smul, map_sum, map_mul, hsite_inr,
      ← Matrix.mul_kronecker_mul, one_mul, ← Matrix.kronecker_smul, ← kronecker_sum,
      ← kronecker_neg, ← kronecker_sub]

private lemma gibbsPartition_sum_subHamiltonian {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) :
    ∀ {ι : Type*} (S : Finset ι) (B : ι → Finset (Fin d → ℤ)),
      (∀ i ∈ S, B i ⊆ Λ) → PairwiseDisjoint S B →
      gibbsPartition (β • ∑ i ∈ S, subHamiltonian twoS Λ (B i) J h) =
        (twoS + 1 : ℝ) ^ (Λ \ S.biUnion B).card *
          ∏ i ∈ S, spinPartition twoS (B i) J β h := by
  classical
  intro ι S
  induction S using Finset.induction_on generalizing Λ with
  | empty => intro B _ _; simp [gibbsPartition_def]; norm_cast
  | insert a S ha ih =>
    intro B hsub hdisj
    have ha_sub : B a ⊆ Λ := hsub a (Finset.mem_insert_self a S)
    have hS_sub : ∀ i ∈ S, B i ⊆ Λ \ B a := fun i hi x hx ↦
      Finset.mem_sdiff.mpr ⟨hsub i (Finset.mem_insert_of_mem hi) hx,
        Finset.disjoint_left.mp (hdisj (Finset.mem_insert_of_mem hi)
          (Finset.mem_insert_self a S) (fun h ↦ ha (h ▸ hi))) hx⟩
    let Λ₁ := B a
    let Λ₂ := Λ \ B a
    let e : Λ₁ ⊕ Λ₂ ≃ Λ :=
      { toFun := Sum.elim (fun x ↦ ⟨x.1, ha_sub x.2⟩)
          (fun y ↦ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
        invFun := fun z ↦ if hz : z.1 ∈ B a then Sum.inl ⟨z.1, hz⟩
          else Sum.inr ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hz⟩⟩
        left_inv := fun z ↦ by
          rcases z with x | y
          · simp
          · have hy : y.1 ∉ B a := (Finset.mem_sdiff.mp y.2).2; simp [hy]
        right_inv := fun z ↦ by by_cases hz : z.1 ∈ B a <;> simp [hz] }
    let π₁ := Equiv.piCongrLeft (fun _ : Λ₁ ⊕ Λ₂ ↦ Fin (twoS + 1)) e.symm
    let π₂ := piSumEquiv Λ₁ Λ₂ (twoS + 1)
    let φ₁ := Matrix.reindexAlgEquiv ℂ ℂ π₁
    let φ₂ := Matrix.reindexAlgEquiv ℂ ℂ π₂
    have hcomp : ∀ M, φ₂ (φ₁ M) = Matrix.reindex (π₁.trans π₂) (π₁.trans π₂) M := fun M ↦ by
      ext ⟨_, _⟩ ⟨_, _⟩; rfl
    have hsp := reindex_subHamiltonian_split twoS Λ₁ Λ₂ Λ (B a) e (fun _ ↦ rfl) (fun _ ↦ rfl) J h
    have hBa_eq : φ₂ (φ₁ (subHamiltonian twoS Λ (B a) J h)) =
        spinHamiltonian twoS (B a) J h ⊗ₖ 1 := by
      rw [hcomp, hsp.1 Subset.rfl]; refine congrArg (· ⊗ₖ _) ?_
      dsimp only [Λ₁]; simp [subHamiltonian, spinHamiltonian_def]
    have hBi_eq : ∀ i ∈ S, φ₂ (φ₁ (subHamiltonian twoS Λ (B i) J h)) =
        1 ⊗ₖ subHamiltonian twoS Λ₂ (B i) J h := fun i hi ↦ by
      rw [hcomp]
      exact (reindex_subHamiltonian_split twoS Λ₁ Λ₂ Λ (B i) e
        (fun _ ↦ rfl) (fun _ ↦ rfl) J h).2 (hS_sub i hi)
    have hsum_eq : Matrix.reindex π₂ π₂
        (Matrix.reindex π₁ π₁ (β • ∑ i ∈ insert a S, subHamiltonian twoS Λ (B i) J h)) =
        (β • spinHamiltonian twoS (B a) J h) ⊗ₖ 1 +
          1 ⊗ₖ (β • ∑ i ∈ S, subHamiltonian twoS Λ₂ (B i) J h) := by
      change φ₂ (φ₁ (β • ∑ i ∈ insert a S, subHamiltonian twoS Λ (B i) J h)) = _
      rw [Finset.sum_insert ha, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_add,
        map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      congr 1
      · rw [hBa_eq, ← Matrix.smul_kronecker, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
      · rw [map_sum, map_sum, Finset.sum_congr rfl fun i hi ↦ hBi_eq i hi, ← kronecker_sum,
          ← Matrix.kronecker_smul, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
    have hpart_eq : gibbsPartition (β • ∑ i ∈ insert a S, subHamiltonian twoS Λ (B i) J h) =
        gibbsPartition (Matrix.reindex π₁ π₁
          (β • ∑ i ∈ insert a S, subHamiltonian twoS Λ (B i) J h)) := by
      rw [gibbsPartition_def, gibbsPartition_def,
        show -(Matrix.reindex π₁ π₁ (β • ∑ i ∈ insert a S, subHamiltonian twoS Λ (B i) J h)) =
          Matrix.reindex π₁ π₁ (-(β • ∑ i ∈ insert a S, subHamiltonian twoS Λ (B i) J h)) from
            by ext; simp,
        exp_reindex, trace_reindex]
    rw [hpart_eq]
    have hH1 : (β • spinHamiltonian twoS (B a) J h).IsHermitian :=
      isHermitian_smul_real' (isHermitian_spinHamiltonian twoS (B a) J h) β
    have hH2 : (β • ∑ i ∈ S, subHamiltonian twoS Λ₂ (B i) J h).IsHermitian :=
      isHermitian_smul_real'
        (isHermitian_finset_sum S _ fun i _ ↦ isHermitian_subHamiltonian twoS Λ₂ (B i) J h) β
    rw [gibbsPartition_reindex_sum (twoS + 1) _ hH1 _ hH2 _ hsum_eq, ← spinPartition_def,
      ih Λ₂ B hS_sub (hdisj.subset (Finset.subset_insert a S)), Finset.prod_insert ha,
      Finset.biUnion_insert]
    dsimp only [Λ₂]
    rw [show (Λ \ B a) \ S.biUnion B = Λ \ (B a ∪ S.biUnion B) by
      ext; simp [not_or, and_assoc]]
    ring

private lemma norm_sum_pair_ite_le {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (f : (Fin d → ℤ) → ℝ) (P : (Fin d → ℤ) → (Fin d → ℤ) → Prop) [DecidableRel P] (k : Fin 3) :
    ‖∑ x : Λ, ∑ y : Λ, if P x.1 y.1 then (f (x.1 - y.1) : ℂ) •
        (siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k)) else 0‖ ≤
      spinVal twoS ^ 2 * ∑ x : Λ, ∑ y : Λ, if P x.1 y.1 then |f (x.1 - y.1)| else 0 := by
  rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  split_ifs
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _); rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_siteOp_spinOp_le twoS x k)
      (norm_siteOp_spinOp_le twoS y k) (norm_nonneg _) (spinVal_nonneg twoS))
  · simp

private lemma sum_coe_ite_mem {α : Type*} [DecidableEq α] {A Λ : Finset α} (hA : A ⊆ Λ)
    (g : α → ℝ) : (∑ x : Λ, if x.1 ∈ A then g x.1 else 0) = ∑ x ∈ A, g x := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun x _ ↦ x.1) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, hA hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma norm_subHamiltonian_diff_le {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) {ι : Type*} (S : Finset ι)
    (B : ι → Finset (Fin d → ℤ)) (hsub : ∀ i ∈ S, B i ⊆ Λ) (hdisj : PairwiseDisjoint S B) :
    ‖spinHamiltonian twoS Λ J h - ∑ i ∈ S, subHamiltonian twoS Λ (B i) J h‖ ≤
      spinVal twoS ^ 2 * (∑ k : Fin 3, (∑ x ∈ Λ \ S.biUnion B, ∑ y ∈ Λ, |J k (x - y)| +
        ∑ i ∈ S, ∑ x ∈ B i, ∑ y ∈ Λ \ B i, |J k (x - y)|)) +
      |h| * spinVal twoS * ((Λ \ S.biUnion B).card : ℝ) := by
  classical
  let U := S.biUnion B
  let rest := Λ \ U
  have hrest_sub : rest ⊆ Λ := Finset.sdiff_subset
  have huniq : ∀ x y : Fin d → ℤ, (∑ i ∈ S, if x ∈ B i ∧ y ∈ B i then (1 : ℂ) else 0) =
      if ∃ i ∈ S, x ∈ B i ∧ y ∈ B i then 1 else 0 := fun x y ↦ by
    by_cases hex : ∃ i ∈ S, x ∈ B i ∧ y ∈ B i
    · obtain ⟨i₀, hi₀, hxi, hyi⟩ := hex
      rw [ite_eq_left ⟨i₀, hi₀, hxi, hyi⟩, Finset.sum_eq_single i₀ (fun j hj hji ↦
          ite_eq_right fun hxy ↦ Finset.disjoint_left.mp (hdisj hj hi₀ hji) hxy.1 hxi)
        (fun hn ↦ absurd hi₀ hn), ite_eq_left ⟨hxi, hyi⟩]
    · rw [ite_eq_right hex]
      exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun hxy ↦ hex ⟨i, hi, hxy⟩
  have huniq1 : ∀ x : Fin d → ℤ,
      (∑ i ∈ S, if x ∈ B i then (1 : ℂ) else 0) = if x ∈ U then 1 else 0 := fun x ↦ by
    by_cases hx : x ∈ U
    · obtain ⟨i₀, hi₀, hxi⟩ := Finset.mem_biUnion.mp hx
      rw [ite_eq_left hx, Finset.sum_eq_single i₀ (fun j hj hji ↦
          ite_eq_right fun hxj ↦ Finset.disjoint_left.mp (hdisj hj hi₀ hji) hxj hxi)
        (fun hn ↦ absurd hi₀ hn), ite_eq_left hxi]
    · rw [ite_eq_right hx]
      exact Finset.sum_eq_zero fun i hi ↦
        ite_eq_right fun hxi ↦ hx (Finset.mem_biUnion.mpr ⟨i, hi, hxi⟩)
  have hdiff_eq : spinHamiltonian twoS Λ J h - ∑ i ∈ S, subHamiltonian twoS Λ (B i) J h =
      -(∑ k : Fin 3, ∑ x : Λ, ∑ y : Λ, if ¬ (∃ i ∈ S, x.1 ∈ B i ∧ y.1 ∈ B i) then
          (J k (x.1 - y.1) : ℂ) •
            (siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k)) else 0) -
      (h : ℂ) • ∑ x : Λ, if x.1 ∈ rest then siteOp (twoS + 1) x (spinOp twoS 2) else 0 := by
    rw [spinHamiltonian_def]
    simp only [subHamiltonian, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.smul_sum]
    have h1 : (∑ k : Fin 3, ∑ x : Λ, ∑ y : Λ, (J k (x.1 - y.1) : ℂ) •
          (siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k))) -
        ∑ i ∈ S, ∑ k : Fin 3, ∑ x : Λ, ∑ y : Λ, (if x.1 ∈ B i ∧ y.1 ∈ B i then
          (J k (x.1 - y.1) : ℂ) •
            (siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k)) else 0) =
        ∑ k : Fin 3, ∑ x : Λ, ∑ y : Λ, if ¬ (∃ i ∈ S, x.1 ∈ B i ∧ y.1 ∈ B i) then
          (J k (x.1 - y.1) : ℂ) •
            (siteOp (twoS + 1) x (spinOp twoS k) *
              siteOp (twoS + 1) y (spinOp twoS k)) else 0 := by
      conv_lhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_lhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      conv_lhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      let M := (J k (x.1 - y.1) : ℂ) •
        (siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k))
      have hsumM : (∑ i ∈ S, if x.1 ∈ B i ∧ y.1 ∈ B i then M else 0) =
          (∑ i ∈ S, if x.1 ∈ B i ∧ y.1 ∈ B i then (1 : ℂ) else 0) • M := by
        rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      rw [hsumM, huniq x.1 y.1]; by_cases hex : ∃ i ∈ S, x.1 ∈ B i ∧ y.1 ∈ B i <;> simp [hex, M]
    have h2 : (∑ x : Λ, (h : ℂ) • siteOp (twoS + 1) x (spinOp twoS 2)) -
        ∑ i ∈ S, ∑ x : Λ, (h : ℂ) •
          (if x.1 ∈ B i then siteOp (twoS + 1) x (spinOp twoS 2) else 0) =
        ∑ x : Λ, (h : ℂ) • (if x.1 ∈ rest then siteOp (twoS + 1) x (spinOp twoS 2) else 0) := by
      conv_lhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      let M := siteOp (twoS + 1) x (spinOp twoS 2)
      have hsumM : (∑ i ∈ S, (h : ℂ) • (if x.1 ∈ B i then M else 0)) =
          (h : ℂ) • ((∑ i ∈ S, if x.1 ∈ B i then (1 : ℂ) else 0) • M) := by
        rw [← Finset.smul_sum, Finset.sum_smul]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      rw [hsumM, huniq1 x.1]
      have hrest : x.1 ∈ rest ↔ x.1 ∉ U := by simp [rest, x.2]
      by_cases hx : x.1 ∈ U <;> simp [hx, hrest, M]
    rw [show ∀ a₁ a₂ b₁ b₂ : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ,
      (-a₁ - b₁) - (-a₂ - b₂) = -(a₁ - a₂) - (b₁ - b₂) from fun _ _ _ _ ↦ by abel, h1, h2]
  rw [hdiff_eq]; refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg, Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    refine (norm_sum_pair_ite_le twoS Λ (J k)
      (fun x y ↦ ¬ (∃ i ∈ S, x ∈ B i ∧ y ∈ B i)) k).trans
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have hsplit_x : ∀ x : Λ,
        (∑ y : Λ, if ¬ (∃ i ∈ S, x.1 ∈ B i ∧ y.1 ∈ B i) then |J k (x.1 - y.1)| else 0) ≤
          (if x.1 ∈ rest then ∑ y ∈ Λ, |J k (x.1 - y)| else 0) +
          ∑ i ∈ S, if x.1 ∈ B i then ∑ y ∈ Λ \ B i, |J k (x.1 - y)| else 0 := fun x ↦ by
      by_cases hxU : x.1 ∈ U
      · obtain ⟨i₀, hi₀, hxi⟩ := Finset.mem_biUnion.mp hxU
        have hxrest : x.1 ∉ rest := fun hm ↦ (Finset.mem_sdiff.mp hm).2 hxU
        simp only [hxrest, ↓reduceIte, zero_add]
        have hle_i0 : (∑ y : Λ,
            if ¬ (∃ i ∈ S, x.1 ∈ B i ∧ y.1 ∈ B i) then |J k (x.1 - y.1)| else 0) ≤
            ∑ y ∈ Λ \ B i₀, |J k (x.1 - y)| := by
          rw [← sum_coe_ite_mem (Finset.sdiff_subset : Λ \ B i₀ ⊆ Λ) (fun y ↦ |J k (x.1 - y)|)]
          refine Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hy : y.1 ∈ Λ \ B i₀
          · simp only [hy, ↓reduceIte]; by_cases hex : ∃ i ∈ S, x.1 ∈ B i ∧ y.1 ∈ B i <;> simp [hex]
          · have hyi : y.1 ∈ B i₀ := by by_contra hnot; exact hy (Finset.mem_sdiff.mpr ⟨y.2, hnot⟩)
            simp [hy, show ∃ i ∈ S, x.1 ∈ B i ∧ y.1 ∈ B i from ⟨i₀, hi₀, hxi, hyi⟩]
        exact (hle_i0.trans_eq (ite_eq_left hxi).symm).trans (Finset.single_le_sum
          (f := fun i ↦ if x.1 ∈ B i then ∑ y ∈ Λ \ B i, |J k (x.1 - y)| else 0)
          (fun _ _ ↦ by
            split_ifs <;> [exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _; exact le_rfl])
          hi₀)
      · have hxrest : x.1 ∈ rest := Finset.mem_sdiff.mpr ⟨x.2, hxU⟩
        simp only [hxrest, ↓reduceIte]
        exact le_add_of_le_of_nonneg
          (Finset.sum_le_sum (fun y _ ↦ by
              by_cases hex : ∃ i ∈ S, x.1 ∈ B i ∧ y.1 ∈ B i <;> simp [hex])
            |>.trans_eq (Finset.sum_coe_sort Λ (fun y ↦ |J k (x.1 - y)|)))
          (Finset.sum_nonneg fun _ _ ↦ by
            split_ifs <;> [exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _; exact le_rfl])
    refine (Finset.sum_le_sum fun x _ ↦ hsplit_x x).trans_eq ?_
    rw [Finset.sum_add_distrib, sum_coe_ite_mem hrest_sub (fun z ↦ ∑ y ∈ Λ, |J k (z - y)|)]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi ↦
      sum_coe_ite_mem (hsub i hi) (fun z ↦ ∑ y ∈ Λ \ B i, |J k (z - y)|)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg _)
    refine (Finset.sum_le_sum (g := fun x : Λ ↦
      if x.1 ∈ rest then spinVal twoS else 0) fun x _ ↦ ?_).trans_eq ?_
    · split_ifs <;> [exact norm_siteOp_spinOp_le twoS x 2; simp]
    · rw [sum_coe_ite_mem hrest_sub (fun _ ↦ spinVal twoS), Finset.sum_const, nsmul_eq_mul,
        mul_comm]

private lemma abs_finiteFreeEnergy_bound {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (hΛ : Λ.Nonempty) (J : Fin 3 → (Fin d → ℤ) → ℝ)
    (hJ_sum : ∀ k, Summable (J k)) {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    |finiteFreeEnergy twoS Λ J β h| ≤ Real.log (twoS + 1 : ℝ) / β +
      spinVal twoS ^ 2 * (∑ k : Fin 3, ∑' z, |J k z|) + |h| * spinVal twoS := by
  have hS_nn : 0 ≤ spinVal twoS := spinVal_nonneg twoS
  have hcard : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛ.card_pos
  have h0 : gibbsPartition (0 : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ) =
      (twoS + 1 : ℝ) ^ Λ.card := by simp [gibbsPartition_def]; norm_cast
  have hlog_diff := abs_log_gibbsPartition_sub_le
    (isHermitian_smul_real' (isHermitian_spinHamiltonian twoS Λ J h) β)
    (Matrix.isHermitian_zero :
      (0 : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ).IsHermitian)
  rw [sub_zero, h0, Real.log_pow] at hlog_diff
  have hH_norm : ‖β • spinHamiltonian twoS Λ J h‖ ≤ β * (Λ.card : ℝ) *
      (spinVal twoS ^ 2 * (∑ k : Fin 3, ∑' z, |J k z|) + |h| * spinVal twoS) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg hβ.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    have hsub := norm_subHamiltonian_diff_le twoS Λ J h (∅ : Finset Unit) (fun _ ↦ ∅)
      (fun _ hm ↦ False.elim (Finset.notMem_empty _ hm))
      (fun _ hm ↦ False.elim (Finset.notMem_empty _ hm))
    simp only [Finset.sum_empty, sub_zero, Finset.biUnion_empty, Finset.sdiff_empty,
      add_zero] at hsub
    refine hsub.trans ?_
    have hsum_le : (∑ k : Fin 3, ∑ x ∈ Λ, ∑ y ∈ Λ, |J k (x - y)|) ≤
        (Λ.card : ℝ) * (∑ k : Fin 3, ∑' z, |J k z|) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hrow : ∀ x ∈ Λ, ∑ y ∈ Λ, |J k (x - y)| ≤ ∑' z, |J k z| := fun x _ ↦ by
        rw [← Finset.sum_image (f := fun z ↦ |J k z|) (fun _ _ _ _ h ↦ sub_right_injective h)]
        exact (hJ_sum k).abs.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
      exact (Finset.sum_le_sum hrow).trans_eq (by simp)
    nlinarith [sq_nonneg (spinVal twoS)]
  have hβΛ : 0 < β * (Λ.card : ℝ) := mul_pos hβ hcard
  have h1 : |Real.log (spinPartition twoS Λ J β h)| ≤ (Λ.card : ℝ) * Real.log (twoS + 1 : ℝ) +
      β * (Λ.card : ℝ) *
        (spinVal twoS ^ 2 * (∑ k : Fin 3, ∑' z, |J k z|) + |h| * spinVal twoS) := by
    have htri := abs_sub_abs_le_abs_sub (Real.log (spinPartition twoS Λ J β h))
      ((Λ.card : ℝ) * Real.log (twoS + 1 : ℝ))
    rw [abs_of_nonneg (mul_nonneg hcard.le (Real.log_nonneg (by linarith)))] at htri
    rw [← spinPartition_def] at hlog_diff
    linarith [hlog_diff.trans hH_norm]
  rw [finiteFreeEnergy_def, abs_div, abs_neg, abs_of_pos hβΛ]
  exact (div_le_iff₀ hβΛ).2 (h1.trans_eq (by field_simp [hcard.ne']; ring))

/-- **Cube block-decomposition subadditivity bound**: for summable couplings $J$, any compact
parameter region $[\beta_0, \infty) \times [-M, M]$ ($\beta_0 > 0$), and $\varepsilon > 0$, there
exist cube half-width $L \in \mathbb{N}$ and $K \ge 0$ such that every nonempty finite
$B \subset \mathbb{Z}^d$ satisfies
$|f_B(\beta, h) - f_{[-L, L]^d}(\beta, h)| \le \varepsilon + K |\partial B| / |B|$. -/
theorem abs_finiteFreeEnergy_sub_cube_le {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k))
    (β₀ M : ℝ) (hβ₀ : 0 < β₀) (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ (B : Finset (Fin d → ℤ)), B.Nonempty →
      ∀ (β h : ℝ), β₀ ≤ β → |h| ≤ M →
        |finiteFreeEnergy twoS B J β h - finiteFreeEnergy twoS (cubeVanHove d L) J β h| ≤
          ε + K * (((vanHoveBoundary B).card : ℝ) / (B.card : ℝ)) := by
  have hS_nn : 0 ≤ spinVal twoS := spinVal_nonneg twoS
  let S2 : ℝ := spinVal twoS ^ 2 + 1
  have hS2 : 0 < S2 := by positivity
  obtain ⟨_, C₁, _, _, hC₁⟩ :=
    exists_coupling_boundary_const hJ_sum (by positivity : 0 < ε / (6 * S2))
  have hlim_cube : Tendsto (fun L : ℕ ↦
      C₁ * (((vanHoveBoundary (cubeVanHove d L)).card : ℝ) / ((cubeVanHove d L).card : ℝ)) +
        ε / (6 * S2)) atTop (nhds (ε / (6 * S2))) := by
    simpa only [vanHoveBoundary_def, mul_zero, zero_add] using
      ((isVanHoveSequence_cube d).2.2.2.const_mul C₁).add (tendsto_const_nhds (x := ε / (6 * S2)))
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hlim_cube.eventually
    (Metric.ball_mem_nhds _ (by positivity : 0 < ε / (6 * S2))))
  have hL_bd : C₁ * (((vanHoveBoundary (cubeVanHove d L)).card : ℝ) /
      ((cubeVanHove d L).card : ℝ)) + ε / (6 * S2) < ε / (3 * S2) := by
    have hdist := (abs_lt.mp (Real.dist_eq _ _ ▸ Metric.mem_ball.mp (hL L le_rfl))).2
    have hdiv : ε / (3 * S2) = 2 * (ε / (6 * S2)) := by field_simp [hS2.ne']; ring
    linarith
  have hL_pair : ∀ (Λ' : Finset (Fin d → ℤ)) (k : Fin 3),
      ∑ x ∈ cubeVanHove d L, ∑ y ∈ Λ' \ cubeVanHove d L, |J k (x - y)| ≤
        ((cubeVanHove d L).card : ℝ) * (ε / (3 * S2)) := fun Λ' k ↦ by
    have hcard_pos : (0 : ℝ) < ((cubeVanHove d L).card : ℝ) := by rw [card_cubeVanHove]; positivity
    have h1 := hC₁ (cubeVanHove d L) Λ' k
    rw [show C₁ * ((vanHoveBoundary (cubeVanHove d L)).card : ℝ) +
        (ε / (6 * S2)) * ((cubeVanHove d L).card : ℝ) = ((cubeVanHove d L).card : ℝ) *
          (C₁ * (((vanHoveBoundary (cubeVanHove d L)).card : ℝ) /
            ((cubeVanHove d L).card : ℝ)) + ε / (6 * S2)) by field_simp [hcard_pos.ne']] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hL_bd.le hcard_pos.le)
  let Jnorm : ℝ := ∑ k : Fin 3, ∑' z, |J k z|
  have hJnorm_nn : 0 ≤ Jnorm := Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _
  have hlog_nn : 0 ≤ Real.log (twoS + 1 : ℝ) := Real.log_nonneg (by linarith)
  let Fmax : ℝ := Real.log (twoS + 1 : ℝ) / β₀ + spinVal twoS ^ 2 * Jnorm + M * spinVal twoS
  have hFmax_nn : 0 ≤ Fmax := by positivity
  let qSize : ℝ := ((cubeVanHove d L).card : ℝ)
  have hqSize_pos : 0 < qSize := by dsimp only [qSize]; rw [card_cubeVanHove]; positivity
  let K : ℝ := qSize * (2 * Fmax + 3 * spinVal twoS ^ 2 * Jnorm + M * spinVal twoS)
  refine ⟨L, K, by positivity, fun B hB β h hβ hh ↦ ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀ hβ
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  let inBlocks := (B.image (blockIndex L)).filter (fun a ↦ shiftedCube d L a ⊆ B)
  let bdBlocks := (B.image (blockIndex L)).filter (fun a ↦ ¬ (shiftedCube d L a ⊆ B))
  let U := inBlocks.biUnion (shiftedCube d L)
  let rest := B \ U
  have hU_sub : U ⊆ B := Finset.biUnion_subset.mpr fun _ ha ↦ (Finset.mem_filter.mp ha).2
  have hdisj : PairwiseDisjoint inBlocks (shiftedCube d L) := fun _ _ _ _ h ↦ shiftedCube_disjoint h
  have hU_card : (U.card : ℝ) = (inBlocks.card : ℝ) * qSize := by
    have hnat : U.card = ∑ a ∈ inBlocks, (shiftedCube d L a).card := Finset.card_biUnion hdisj
    simp_rw [card_shiftedCube] at hnat
    rw [hnat, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]; rfl
  have hB_card : (B.card : ℝ) = (inBlocks.card : ℝ) * qSize + (rest.card : ℝ) := by
    have hreal : (rest.card : ℝ) + (U.card : ℝ) = (B.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hU_sub
    linarith
  have hrest_le : (rest.card : ℝ) ≤ qSize * ((vanHoveBoundary B).card : ℝ) := by
    have hrest_sub : rest ⊆ bdBlocks.biUnion (shiftedCube d L) := by
      intro x hx; obtain ⟨hxB, hxU⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_biUnion.mpr ⟨blockIndex L x, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ hxB, fun hsub ↦ hxU (Finset.mem_biUnion.mpr
          ⟨blockIndex L x, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxB, hsub⟩,
            mem_shiftedCube_blockIndex L x⟩)⟩, mem_shiftedCube_blockIndex L x⟩
    have hbd_sub : bdBlocks ⊆ (vanHoveBoundary B).image (blockIndex L) := by
      intro a ha; obtain ⟨ha_img, ha_nsub⟩ := Finset.mem_filter.mp ha
      obtain ⟨u, huB, rfl⟩ := Finset.mem_image.mp ha_img
      obtain ⟨v, hva, hvB⟩ := Finset.not_subset.mp ha_nsub
      obtain ⟨p, hpB, hpbox⟩ := exists_mem_boundary_of_box B
        (fun j ↦ (2 * (L : ℤ) + 1) * blockIndex L u j - (L : ℤ))
        (fun j ↦ (2 * (L : ℤ) + 1) * blockIndex L u j + (L : ℤ)) u v
        (fun j ↦ mem_shiftedCube.mp (mem_shiftedCube_blockIndex L u) j)
        (fun j ↦ mem_shiftedCube.mp hva j) huB hvB
      exact Finset.mem_image.mpr
        ⟨p, hpB, blockIndex_eq_of_mem_shiftedCube (mem_shiftedCube.mpr hpbox)⟩
    have hcard_rest : rest.card ≤ bdBlocks.card * (cubeVanHove d L).card :=
      (Finset.card_le_card hrest_sub).trans ((Finset.card_biUnion_le).trans
        (Finset.sum_le_card_nsmul _ _ _ fun _ _ ↦ (card_shiftedCube d L _).le))
    have hcard_bd : bdBlocks.card ≤ (vanHoveBoundary B).card :=
      (Finset.card_le_card hbd_sub).trans Finset.card_image_le
    dsimp only [qSize]
    exact_mod_cast hcard_rest.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hcard_bd)
  let H_dec := ∑ a ∈ inBlocks, subHamiltonian twoS B (shiftedCube d L a) J h
  have hH_dec : H_dec.IsHermitian :=
    isHermitian_finset_sum inBlocks _ fun _ _ ↦ isHermitian_subHamiltonian twoS B _ J h
  have hpart_dec : gibbsPartition (β • H_dec) =
      (twoS + 1 : ℝ) ^ rest.card * ∏ a ∈ inBlocks, spinPartition twoS (shiftedCube d L a) J β h :=
    gibbsPartition_sum_subHamiltonian twoS B J β h inBlocks (shiftedCube d L)
      (fun _ ha ↦ (Finset.mem_filter.mp ha).2) hdisj
  have hlog_dec : -(Real.log (gibbsPartition (β • H_dec))) / β =
      (inBlocks.card : ℝ) * qSize * finiteFreeEnergy twoS (cubeVanHove d L) J β h -
        (rest.card : ℝ) * (Real.log (twoS + 1 : ℝ) / β) := by
    have hprod_pos : 0 < ∏ a ∈ inBlocks, spinPartition twoS (shiftedCube d L a) J β h :=
      Finset.prod_pos fun a _ ↦ spinPartition_pos twoS (shiftedCube d L a) J β h
    rw [hpart_dec, Real.log_mul (pow_pos (by positivity : (0 : ℝ) < twoS + 1) _).ne' hprod_pos.ne',
      Real.log_pow,
      Real.log_prod fun a _ ↦ (spinPartition_pos twoS (shiftedCube d L a) J β h).ne']
    have hterm_eq : ∀ a ∈ inBlocks, Real.log (spinPartition twoS (shiftedCube d L a) J β h) =
        -(β * qSize * finiteFreeEnergy twoS (cubeVanHove d L) J β h) := fun a _ ↦ by
      have hfe := finiteFreeEnergy_shiftedCube twoS L a J β h
      rw [finiteFreeEnergy_def, card_shiftedCube] at hfe
      change -(Real.log (spinPartition twoS (shiftedCube d L a) J β h)) / (β * qSize) = _ at hfe
      rw [← hfe]; field_simp [hβ_pos.ne', hqSize_pos.ne']
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
    field_simp [hβ_pos.ne']; ring
  have hdiff_H : ‖β • spinHamiltonian twoS B J h - β • H_dec‖ ≤
      β * (spinVal twoS ^ 2 * (3 * (rest.card : ℝ) * Jnorm +
        (inBlocks.card : ℝ) * qSize * (3 * (ε / (3 * S2)))) +
        M * spinVal twoS * (rest.card : ℝ)) := by
    rw [← smul_sub, RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg hβ_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ hβ_pos.le
    refine (norm_subHamiltonian_diff_le twoS B J h inBlocks (shiftedCube d L)
      (fun _ ha ↦ (Finset.mem_filter.mp ha).2) hdisj).trans ?_
    have hrest_sum : ∀ k : Fin 3, ∑ x ∈ rest, ∑ y ∈ B, |J k (x - y)| ≤
        (rest.card : ℝ) * ∑' z, |J k z| := fun k ↦ by
      have hrow : ∀ x ∈ rest, ∑ y ∈ B, |J k (x - y)| ≤ ∑' z, |J k z| := fun x _ ↦ by
        rw [← Finset.sum_image (f := fun z ↦ |J k z|) (fun _ _ _ _ h ↦ sub_right_injective h)]
        exact (hJ_sum k).abs.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
      exact (Finset.sum_le_sum hrow).trans_eq (by simp [mul_comm])
    have hblock_sum : ∀ k : Fin 3, ∀ a ∈ inBlocks,
        ∑ x ∈ shiftedCube d L a, ∑ y ∈ B \ shiftedCube d L a, |J k (x - y)| ≤
          qSize * (ε / (3 * S2)) := fun k a _ ↦ by
      let v : Fin d → ℤ := fun j ↦ (2 * (L : ℤ) + 1) * a j
      let B' : Finset (Fin d → ℤ) := B.image (· - v)
      have himg_Q : shiftedCube d L a = (cubeVanHove d L).image (· + v) :=
        shiftedCube_eq_image_add d L a
      have himg_diff : B \ (cubeVanHove d L).image (· + v) =
          (B' \ cubeVanHove d L).image (· + v) := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_image, B']
        exact ⟨fun ⟨hyB, hyQ⟩ ↦
            ⟨y - v, ⟨⟨y, hyB, rfl⟩, fun hm ↦ hyQ ⟨y - v, hm, sub_add_cancel y v⟩⟩,
              sub_add_cancel y v⟩,
          fun ⟨z, ⟨⟨y', hyB, hyz⟩, hzQ⟩, hzy⟩ ↦
            ⟨(show y = y' by rw [← hzy, ← hyz, sub_add_cancel]) ▸ hyB,
              fun ⟨w, hwQ, hwv⟩ ↦ hzQ (add_right_cancel (hwv.trans hzy.symm) ▸ hwQ)⟩⟩
      rw [himg_Q, Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
      refine (Finset.sum_le_sum fun x _ ↦ ?_).trans (hL_pair B' k)
      rw [himg_diff, Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
      exact (Finset.sum_congr rfl fun y _ ↦ by rw [show (x + v) - (y + v) = x - y by abel]).le
    have hk_sum : ∑ k : Fin 3, (∑ x ∈ rest, ∑ y ∈ B, |J k (x - y)| +
          ∑ a ∈ inBlocks, ∑ x ∈ shiftedCube d L a, ∑ y ∈ B \ shiftedCube d L a, |J k (x - y)|) ≤
        3 * (rest.card : ℝ) * Jnorm + (inBlocks.card : ℝ) * qSize * (3 * (ε / (3 * S2))) := by
      have h1 : ∑ k : Fin 3, ∑ x ∈ rest, ∑ y ∈ B, |J k (x - y)| ≤ (rest.card : ℝ) * Jnorm := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hrest_sum k
      have h2 : ∑ k : Fin 3, ∑ a ∈ inBlocks,
            ∑ x ∈ shiftedCube d L a, ∑ y ∈ B \ shiftedCube d L a, |J k (x - y)| ≤
          3 * ((inBlocks.card : ℝ) * (qSize * (ε / (3 * S2)))) :=
        (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun a ha ↦ hblock_sum k a ha).trans_eq
          (by simp)
      rw [Finset.sum_add_distrib]; nlinarith [mul_nonneg (Nat.cast_nonneg rest.card) hJnorm_nn]
    have hM_le : |h| * spinVal twoS * (rest.card : ℝ) ≤ M * spinVal twoS * (rest.card : ℝ) := by
      gcongr
    nlinarith [sq_nonneg (spinVal twoS)]
  have hlog_sub := abs_log_gibbsPartition_sub_le
    (isHermitian_smul_real' (isHermitian_spinHamiltonian twoS B J h) β)
    (isHermitian_smul_real' hH_dec β)
  have h_log_le : Real.log (twoS + 1 : ℝ) / β ≤ Real.log (twoS + 1 : ℝ) / β₀ :=
    div_le_div_of_nonneg_left hlog_nn hβ₀ hβ
  have hF_cube_le : |finiteFreeEnergy twoS (cubeVanHove d L) J β h| ≤ Fmax := by
    have hb := abs_finiteFreeEnergy_bound twoS (cubeVanHove d L)
      ⟨0, mem_cubeVanHove.mpr fun _ ↦ ⟨by simp, by simp⟩⟩ J hJ_sum hβ_pos h
    have hm : |h| * spinVal twoS ≤ M * spinVal twoS := by gcongr
    linarith
  have hlog_div : |-(Real.log (spinPartition twoS B J β h)) / β -
      (-(Real.log (gibbsPartition (β • H_dec))) / β)| ≤
      spinVal twoS ^ 2 * (3 * (rest.card : ℝ) * Jnorm +
        (inBlocks.card : ℝ) * qSize * (3 * (ε / (3 * S2)))) +
        M * spinVal twoS * (rest.card : ℝ) := by
    rw [show -(Real.log (spinPartition twoS B J β h)) / β -
        (-(Real.log (gibbsPartition (β • H_dec))) / β) =
        -(Real.log (spinPartition twoS B J β h) - Real.log (gibbsPartition (β • H_dec))) / β by
      ring, abs_div, abs_neg, abs_of_pos hβ_pos, div_le_iff₀ hβ_pos]
    exact (hlog_sub.trans hdiff_H).trans_eq (by ring)
  have h_in_le : (inBlocks.card : ℝ) * qSize ≤ (B.card : ℝ) := by
    linarith [show (0 : ℝ) ≤ (rest.card : ℝ) from Nat.cast_nonneg _]
  have hB_diff_eq : (B.card : ℝ) *
      (finiteFreeEnergy twoS B J β h - finiteFreeEnergy twoS (cubeVanHove d L) J β h) =
      (-(Real.log (spinPartition twoS B J β h)) / β -
        (-(Real.log (gibbsPartition (β • H_dec))) / β)) -
      (rest.card : ℝ) * (finiteFreeEnergy twoS (cubeVanHove d L) J β h +
        Real.log (twoS + 1 : ℝ) / β) := by
    rw [finiteFreeEnergy_def, hlog_dec]; field_simp [hB_pos.ne', hβ_pos.ne']; rw [hB_card]; ring
  have h_total : (B.card : ℝ) *
      |finiteFreeEnergy twoS B J β h - finiteFreeEnergy twoS (cubeVanHove d L) J β h| ≤
      (B.card : ℝ) * ε + K * ((vanHoveBoundary B).card : ℝ) := by
    conv_lhs => rw [← abs_of_pos hB_pos, ← abs_mul, hB_diff_eq]
    have htri := abs_sub (-(Real.log (spinPartition twoS B J β h)) / β -
      (-(Real.log (gibbsPartition (β • H_dec))) / β))
      ((rest.card : ℝ) * (finiteFreeEnergy twoS (cubeVanHove d L) J β h +
        Real.log (twoS + 1 : ℝ) / β))
    have hterm2 : |(rest.card : ℝ) * (finiteFreeEnergy twoS (cubeVanHove d L) J β h +
        Real.log (twoS + 1 : ℝ) / β)| ≤ (rest.card : ℝ) * (2 * Fmax) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (Nat.cast_nonneg _)
      rw [abs_of_nonneg (div_nonneg hlog_nn hβ_pos.le)]
      have hnn1 : 0 ≤ spinVal twoS ^ 2 * Jnorm := by positivity
      have hnn2 : 0 ≤ M * spinVal twoS := by positivity
      linarith
    have h_eps_term : spinVal twoS ^ 2 * ((inBlocks.card : ℝ) * qSize * (3 * (ε / (3 * S2)))) ≤
        (B.card : ℝ) * ε := by
      have hS_le : spinVal twoS ^ 2 / S2 ≤ 1 := by rw [div_le_one hS2]; simp [S2]
      calc spinVal twoS ^ 2 * ((inBlocks.card : ℝ) * qSize * (3 * (ε / (3 * S2))))
          = ((inBlocks.card : ℝ) * qSize) * ε * (spinVal twoS ^ 2 / S2) := by field_simp [hS2.ne']
        _ ≤ (B.card : ℝ) * ε * 1 := by gcongr
        _ = (B.card : ℝ) * ε := mul_one _
    have h_rest_coeff : (rest.card : ℝ) *
        (2 * Fmax + 3 * spinVal twoS ^ 2 * Jnorm + M * spinVal twoS) ≤
        K * ((vanHoveBoundary B).card : ℝ) := by
      rw [show K * ((vanHoveBoundary B).card : ℝ) = (qSize * ((vanHoveBoundary B).card : ℝ)) *
          (2 * Fmax + 3 * spinVal twoS ^ 2 * Jnorm + M * spinVal twoS) by dsimp only [K]; ring]
      exact mul_le_mul_of_nonneg_right hrest_le (by positivity)
    linarith
  calc |finiteFreeEnergy twoS B J β h - finiteFreeEnergy twoS (cubeVanHove d L) J β h|
      = ((B.card : ℝ) * |finiteFreeEnergy twoS B J β h -
          finiteFreeEnergy twoS (cubeVanHove d L) J β h|) / (B.card : ℝ) := by
          field_simp [hB_pos.ne']
    _ ≤ ((B.card : ℝ) * ε + K * ((vanHoveBoundary B).card : ℝ)) / (B.card : ℝ) :=
        div_le_div_of_nonneg_right h_total hB_pos.le
    _ = ε + K * (((vanHoveBoundary B).card : ℝ) / (B.card : ℝ)) := by field_simp [hB_pos.ne']

/-! ### Thermodynamic Limit along Følner and Van Hove Sequences -/

/-- Thermodynamic limit of the free energy per site $f(\beta, h) =
\lim_{n \to \infty} f_{[-n, n]^d}(\beta, h)$. -/
def thermoLimitFreeEnergy {d : ℕ} (twoS : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n ↦ finiteFreeEnergy twoS (cubeVanHove d n) J β h)

/-- Definitional equation for `thermoLimitFreeEnergy`. -/
theorem thermoLimitFreeEnergy_def {d : ℕ} (twoS : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) :
    thermoLimitFreeEnergy twoS J β h =
      Filter.limUnder Filter.atTop (fun n ↦ finiteFreeEnergy twoS (cubeVanHove d n) J β h) := rfl

/-- Thermodynamic limit of the ground-state energy per site $e_0(h) =
\lim_{n \to \infty} e_{0, [-n, n]^d}(h)$. -/
def thermoLimitGroundStateFreeEnergy {d : ℕ} (twoS : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ)
    (h : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n ↦ groundStateFreeEnergy twoS (cubeVanHove d n) J h)

/-- Definitional equation for `thermoLimitGroundStateFreeEnergy`. -/
theorem thermoLimitGroundStateFreeEnergy_def {d : ℕ} (twoS : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ)
    (h : ℝ) : thermoLimitGroundStateFreeEnergy twoS J h =
      Filter.limUnder Filter.atTop (fun n ↦ groundStateFreeEnergy twoS (cubeVanHove d n) J h) := rfl

/-- Convergence of the centered-cube free energies $f_{[-n, n]^d}(\beta, h) \to f(\beta, h)$ for
summable couplings and $\beta \ge 0$. -/
theorem tendsto_cubeVanHove_freeEnergy {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k)) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) :
    Tendsto (fun n : ℕ ↦ finiteFreeEnergy twoS (cubeVanHove d n) J β h)
      atTop (nhds (thermoLimitFreeEnergy twoS J β h)) := by
  have hcauchy : CauchySeq (fun n : ℕ ↦ finiteFreeEnergy twoS (cubeVanHove d n) J β h) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    rcases eq_or_lt_of_le hβ with rfl | hβpos
    · exact ⟨0, fun m _ n _ ↦ by simp [finiteFreeEnergy_def, hε]⟩
    · obtain ⟨L, K, _, hB⟩ := abs_finiteFreeEnergy_sub_cube_le twoS J hJ_sum β |h|
        hβpos (abs_nonneg h) (by positivity : 0 < ε / 3)
      have hlim : Tendsto (fun n : ℕ ↦ K * (((vanHoveBoundary (cubeVanHove d n)).card : ℝ) /
          ((cubeVanHove d n).card : ℝ))) atTop (nhds 0) := by
        simpa only [vanHoveBoundary_def, mul_zero] using
          (isVanHoveSequence_cube d).2.2.2.const_mul K
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually
        (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 6)))
      have hrem : ∀ n ≥ N, K * (((vanHoveBoundary (cubeVanHove d n)).card : ℝ) /
          ((cubeVanHove d n).card : ℝ)) < ε / 6 := fun n hn ↦ by
        have hd := Metric.mem_ball.mp (hN n hn)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hm1 := hB (cubeVanHove d m) ((isVanHoveSequence_cube d).1 m) β h le_rfl le_rfl
      have hn1 := hB (cubeVanHove d n) ((isVanHoveSequence_cube d).1 n) β h le_rfl le_rfl
      rw [abs_sub_comm] at hn1; have hm2 := hrem m hm; have hn2 := hrem n hn; rw [Real.dist_eq]
      exact (abs_sub_le _ (finiteFreeEnergy twoS (cubeVanHove d L) J β h) _).trans_lt (by linarith)
  exact hcauchy.tendsto_limUnder

/-- Uniform convergence of finite-volume free energies on $[\beta_0, \infty) \times [-M, M]$ along
any sequence of nonempty finite subsets $B_n \subset \mathbb{Z}^d$ with vanishing
boundary-to-volume ratio $|\partial B_n| / |B_n| \to 0$. -/
theorem tendstoUniformlyOn_finiteFreeEnergy_of_folner {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k))
    (B : ℕ → Finset (Fin d → ℤ)) (hB_ne : ∀ n, (B n).Nonempty)
    (hB_bd : Tendsto (fun n : ℕ ↦ ((vanHoveBoundary (B n)).card : ℝ) / ((B n).card : ℝ))
      atTop (nhds 0))
    {β₀ M : ℝ} (hβ₀ : 0 < β₀) (hM : 0 ≤ M) :
    TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) ↦ finiteFreeEnergy twoS (B n) J p.1 p.2)
      (fun p : ℝ × ℝ ↦ thermoLimitFreeEnergy twoS J p.1 p.2)
      atTop (Set.Ici β₀ ×ˢ Set.Icc (-M) M) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨L, K, hK, hcube⟩ := abs_finiteFreeEnergy_sub_cube_le twoS J hJ_sum β₀ M
    hβ₀ hM (by positivity : 0 < ε / 4)
  have hlim_B : Tendsto (fun n : ℕ ↦
      K * (((vanHoveBoundary (B n)).card : ℝ) / ((B n).card : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using hB_bd.const_mul K
  have hlim_Q : Tendsto (fun m : ℕ ↦ K * (((vanHoveBoundary (cubeVanHove d m)).card : ℝ) /
      ((cubeVanHove d m).card : ℝ))) atTop (nhds 0) := by
    simpa only [vanHoveBoundary_def, mul_zero] using (isVanHoveSequence_cube d).2.2.2.const_mul K
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_B.eventually
    (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)))
  refine eventually_atTop.mpr ⟨N, fun n hn p hp ↦ ?_⟩
  obtain ⟨hp1, hp2⟩ := Set.mem_prod.mp hp
  have hn_bd := hcube (B n) (hB_ne n) p.1 p.2 hp1 (abs_le.mpr hp2)
  have hn_rem : K * (((vanHoveBoundary (B n)).card : ℝ) / ((B n).card : ℝ)) < ε / 4 := by
    have hd := Metric.mem_ball.mp (hN n hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  have hle_lim : |finiteFreeEnergy twoS (B n) J p.1 p.2 - thermoLimitFreeEnergy twoS J p.1 p.2| ≤
      ε / 2 + 0 + K * (((vanHoveBoundary (B n)).card : ℝ) / ((B n).card : ℝ)) := by
    refine le_of_tendsto_of_tendsto'
      ((tendsto_const_nhds.sub (tendsto_cubeVanHove_freeEnergy twoS J hJ_sum
        (hβ₀.le.trans hp1) p.2)).abs)
      ((tendsto_const_nhds.add hlim_Q).add tendsto_const_nhds) fun m ↦ ?_
    have hm_bd := hcube (cubeVanHove d m) ((isVanHoveSequence_cube d).1 m)
      p.1 p.2 hp1 (abs_le.mpr hp2)
    rw [abs_sub_comm] at hm_bd
    have htri := abs_sub_le (finiteFreeEnergy twoS (B n) J p.1 p.2)
      (finiteFreeEnergy twoS (cubeVanHove d L) J p.1 p.2)
      (finiteFreeEnergy twoS (cubeVanHove d m) J p.1 p.2)
    linarith
  rw [Real.dist_eq, abs_sub_comm]; linarith

/-- Uniform convergence of finite-volume free energies on $[\beta_0, \infty) \times [-M, M]$
along any van Hove sequence. -/
theorem tendstoUniformlyOn_finiteFreeEnergy_vanHove {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k))
    (Λ : ℕ → Finset (Fin d → ℤ)) (hΛ : IsVanHoveSequence Λ)
    {β₀ M : ℝ} (hβ₀ : 0 < β₀) (hM : 0 ≤ M) :
    TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) ↦ finiteFreeEnergy twoS (Λ n) J p.1 p.2)
      (fun p : ℝ × ℝ ↦ thermoLimitFreeEnergy twoS J p.1 p.2)
      atTop (Set.Ici β₀ ×ˢ Set.Icc (-M) M) :=
  tendstoUniformlyOn_finiteFreeEnergy_of_folner twoS J hJ_sum Λ hΛ.1 hΛ.2.2.2 hβ₀ hM

/-- Locally uniform convergence of finite-volume free energies on $(0, \infty) \times \mathbb{R}$
along any van Hove sequence. -/
theorem tendstoLocallyUniformly_finiteFreeEnergy_vanHove {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k))
    (Λ : ℕ → Finset (Fin d → ℤ)) (hΛ : IsVanHoveSequence Λ) :
    TendstoLocallyUniformlyOn
      (fun n (p : ℝ × ℝ) ↦ finiteFreeEnergy twoS (Λ n) J p.1 p.2)
      (fun p : ℝ × ℝ ↦ thermoLimitFreeEnergy twoS J p.1 p.2)
      atTop (Set.Ioi 0 ×ˢ Set.univ) := by
  let S : ℕ → Set (ℝ × ℝ) := fun k ↦
    Set.Ioi ((1 : ℝ) / ((k : ℝ) + 1)) ×ˢ Set.Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1)
  have hS_loc : ∀ k, TendstoLocallyUniformlyOn
      (fun n (p : ℝ × ℝ) ↦ finiteFreeEnergy twoS (Λ n) J p.1 p.2)
      (fun p : ℝ × ℝ ↦ thermoLimitFreeEnergy twoS J p.1 p.2) atTop (S k) := fun k ↦
    ((tendstoUniformlyOn_finiteFreeEnergy_vanHove twoS J hJ_sum Λ hΛ
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)).mono
      (Set.prod_mono Set.Ioi_subset_Ici_self Set.Ioo_subset_Icc_self)).tendstoLocallyUniformlyOn
  have hsub : Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) ⊆ ⋃ k : ℕ, S k := by
    rintro ⟨β, h⟩ ⟨hβ, _⟩
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt hβ; obtain ⟨k₂, hk₂⟩ := exists_nat_gt |h|
    refine Set.mem_iUnion.mpr ⟨max k₁ k₂, Set.mem_prod.mpr
      ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (le_max_left k₁ k₂))) hk₁,
       abs_lt.mp (hk₂.trans_le
        (by exact_mod_cast (le_max_right k₁ k₂).trans (Nat.le_succ _)))⟩⟩
  exact (tendstoLocallyUniformlyOn_iUnion (fun _ ↦ isOpen_Ioi.prod isOpen_Ioo) hS_loc).mono hsub

/-- Convergence of finite-volume free energies to `thermoLimitFreeEnergy` along any van Hove
sequence for all $\beta \ge 0$ and $h \in \mathbb{R}$. -/
theorem tendsto_finiteFreeEnergy_vanHove {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k))
    (Λ : ℕ → Finset (Fin d → ℤ)) (hΛ : IsVanHoveSequence Λ) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) :
    Tendsto (fun n : ℕ ↦ finiteFreeEnergy twoS (Λ n) J β h)
      atTop (nhds (thermoLimitFreeEnergy twoS J β h)) := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · have hlim0 : thermoLimitFreeEnergy twoS J 0 h = 0 := by
      rw [thermoLimitFreeEnergy_def]; simp_rw [finiteFreeEnergy_zero_beta]
      exact tendsto_const_nhds.limUnder_eq
    simp [finiteFreeEnergy_zero_beta, hlim0]
  · have hu := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_finiteFreeEnergy_vanHove twoS J hJ_sum Λ hΛ hβpos (abs_nonneg h))
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu ε hε)
    exact ⟨N, fun n hn ↦ by
      simpa [Real.dist_eq, abs_sub_comm] using hN n hn (β, h) ⟨le_rfl, abs_le.mp le_rfl⟩⟩

private lemma exists_beta_log_div_le (twoS : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ β > 0, Real.log (twoS + 1 : ℝ) / β ≤ ε / 3 := by
  let β : ℝ := (3 * Real.log (twoS + 1 : ℝ) + 1) / ε
  have hlog : 0 ≤ Real.log (twoS + 1 : ℝ) := Real.log_nonneg (by linarith)
  refine ⟨β, by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
  calc Real.log (twoS + 1 : ℝ) ≤ Real.log (twoS + 1 : ℝ) + 1 / 3 := by linarith
    _ = (ε / 3) * β := by dsimp only [β]; field_simp

/-- Quantitative zero-temperature bound $|f(\beta, h) - e_0(h)| \le \beta^{-1} \log(2S + 1)$ for
the thermodynamic free energy at $\beta > 0$, together with convergence of centered-cube
ground-state energies. -/
theorem abs_thermoLimitFreeEnergy_sub_groundState_le {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k))
    {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    Tendsto (fun n : ℕ ↦ groundStateFreeEnergy twoS (cubeVanHove d n) J h)
      atTop (nhds (thermoLimitGroundStateFreeEnergy twoS J h)) ∧
    |thermoLimitFreeEnergy twoS J β h - thermoLimitGroundStateFreeEnergy twoS J h| ≤
      Real.log (twoS + 1 : ℝ) / β := by
  have hcauchy : CauchySeq (fun n : ℕ ↦ groundStateFreeEnergy twoS (cubeVanHove d n) J h) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨β', hβ', hlog_bd⟩ := exists_beta_log_div_le twoS hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp
      (tendsto_cubeVanHove_freeEnergy twoS J hJ_sum hβ'.le h).cauchySeq) (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    let e₀ := fun k ↦ groundStateFreeEnergy twoS (cubeVanHove d k) J h
    let fβ := fun k ↦ finiteFreeEnergy twoS (cubeVanHove d k) J β' h
    have hm1 := abs_finiteFreeEnergy_sub_groundState_le twoS (cubeVanHove d m)
      ((isVanHoveSequence_cube d).1 m) J hβ' h
    have hn1 := abs_finiteFreeEnergy_sub_groundState_le twoS (cubeVanHove d n)
      ((isVanHoveSequence_cube d).1 n) J hβ' h
    rw [abs_sub_comm] at hm1
    have hmn := Real.dist_eq _ _ ▸ hN m hm n hn; rw [Real.dist_eq]
    have htri1 := abs_sub_le (e₀ m) (fβ m) (e₀ n)
    have htri2 := abs_sub_le (fβ m) (fβ n) (e₀ n)
    linarith
  have ht := hcauchy.tendsto_limUnder
  refine ⟨ht, le_of_tendsto' ((tendsto_cubeVanHove_freeEnergy twoS J hJ_sum hβ.le h).sub ht).abs
    fun n ↦ abs_finiteFreeEnergy_sub_groundState_le twoS (cubeVanHove d n)
      ((isVanHoveSequence_cube d).1 n) J hβ h⟩

/-- Convergence of finite-volume ground-state free energies along any van Hove sequence. -/
theorem tendsto_groundStateFreeEnergy_vanHove {d : ℕ} (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k))
    (Λ : ℕ → Finset (Fin d → ℤ)) (hΛ : IsVanHoveSequence Λ) (h : ℝ) :
    Tendsto (fun n : ℕ ↦ groundStateFreeEnergy twoS (Λ n) J h)
      atTop (nhds (thermoLimitGroundStateFreeEnergy twoS J h)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨β, hβ, hlog_bd⟩ := exists_beta_log_div_le twoS hε
  have hlim_bd := (abs_thermoLimitFreeEnergy_sub_groundState_le twoS J hJ_sum hβ h).2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_finiteFreeEnergy_vanHove twoS J hJ_sum Λ hΛ hβ.le h) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  let eL := thermoLimitGroundStateFreeEnergy twoS J h; let fL := thermoLimitFreeEnergy twoS J β h
  have h1 := abs_finiteFreeEnergy_sub_groundState_le twoS (Λ n) (hΛ.1 n) J hβ h
  rw [abs_sub_comm] at h1
  have h2 := Real.dist_eq _ _ ▸ hN n hn; rw [Real.dist_eq]
  have htri1 := abs_sub_le (groundStateFreeEnergy twoS (Λ n) J h)
    (finiteFreeEnergy twoS (Λ n) J β h) eL
  have htri2 := abs_sub_le (finiteFreeEnergy twoS (Λ n) J β h) fL eL
  linarith

end QuantumSpin
