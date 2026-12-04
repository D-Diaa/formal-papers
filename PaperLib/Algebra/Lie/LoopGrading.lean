module

public import Mathlib.Algebra.Lie.Loop
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Tactic.Abel

/-!
# Grading Operators, Charge Sectors, and Basis Coordinates on Loop Lie Algebras

This module develops a ring- and Lie-algebra-polymorphic grading theory on untwisted loop Lie
algebras `LieAlgebra.loopAlgebra R ℤ L` over an arbitrary commutative ring `R` and `R`-Lie
algebra `L`.

## Main declarations

* `LieAlgebra.LoopAlgebra.loopSingle`, `LieAlgebra.LoopAlgebra.toFinsupp_loopSingle`,
  `LieAlgebra.LoopAlgebra.lie_loopSingle`, `LieAlgebra.LoopAlgebra.loopSingleZeroLieHom`:
  mode inclusion `x ↦ t^m ⊗ x`, its `toFinsupp` characterization, bracket compatibility, and
  the constant-mode Lie homomorphism `L →ₗ⁅R⁆ loopAlgebra R ℤ L`.
* `LieAlgebra.LoopAlgebra.modeDerivOp`, `LieAlgebra.LoopAlgebra.modeDerivOp_loopSingle`,
  `LieAlgebra.LoopAlgebra.modeDerivOp_lie`: the mode derivation `t ∂_t` acting on `t^m ⊗ x` as
  `m • (t^m ⊗ x)` and satisfying the Lie derivation Leibniz rule.
* `LieAlgebra.LoopAlgebra.gradingOp`, `LieAlgebra.LoopAlgebra.gradingOp_lie`,
  `LieAlgebra.LoopAlgebra.gradingOp_loopSingle`,
  `LieAlgebra.LoopAlgebra.gradingOp_loopSingle_of_lie`: the Lie-derivation grading operator
  `N • modeDerivOp R L + ad(t^0 ⊗ h₀)` and its eigenvalue formula on `ad h₀`-eigenvectors.
* `LieAlgebra.LoopAlgebra.gradeSubmodule`, `LieAlgebra.LoopAlgebra.mem_gradeSubmodule_iff`,
  `LieAlgebra.LoopAlgebra.gradeSubmodule_eq_eigenspace`,
  `LieAlgebra.LoopAlgebra.lie_mem_gradeSubmodule`: integer-eigenspace submodules of
  `gradingOp N h₀` and closure under the Lie bracket.
* `LieAlgebra.LoopAlgebra.loopCoord`, `LieAlgebra.LoopAlgebra.loopCoordLM`,
  `LieAlgebra.LoopAlgebra.loopCoord_loopSingle`, `LieAlgebra.LoopAlgebra.ext_loopCoord`,
  `LieAlgebra.LoopAlgebra.linearIndependent_loopSingle_basis`,
  `LieAlgebra.LoopAlgebra.loopCoord_gradingOp`,
  `LieAlgebra.LoopAlgebra.mem_gradeSubmodule_iff_loopCoord`,
  `LieAlgebra.LoopAlgebra.gradeSubmodule_eq_span`,
  `LieAlgebra.LoopAlgebra.eq_sum_filter_add_sum_filter_of_mem_gradeSubmodule`,
  `LieAlgebra.LoopAlgebra.gradeSubmodule_eq_span_filter`: basis coordinate extraction, exact
  sector characterization, spanning sets, and finite-index bounded-weight sector decompositions.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace LieAlgebra.LoopAlgebra

/-! ### Mode inclusions `t^m ⊗ x` and the mode derivation `t ∂_t` -/

section ModeDeriv

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Mode inclusion `x ↦ t^m ⊗ x` from `L` into `loopAlgebra R ℤ L`. -/
def loopSingle (m : ℤ) : L →ₗ[R] loopAlgebra R ℤ L where
  toFun x := AddMonoidAlgebra.single m (1 : R) ⊗ₜ[R] x
  map_add' x y := TensorProduct.tmul_add _ x y
  map_smul' r x := TensorProduct.tmul_smul (r := r) _ x

/-- Definitional formula for `loopSingle`. -/
theorem loopSingle_def (m : ℤ) (x : L) :
    loopSingle (R := R) m x = AddMonoidAlgebra.single m (1 : R) ⊗ₜ[R] x :=
  rfl

/-- Applying `toFinsupp R ℤ L` to `loopSingle m x` yields `Finsupp.single m x`. -/
@[simp]
theorem toFinsupp_loopSingle (m : ℤ) (x : L) :
    toFinsupp R ℤ L (loopSingle (R := R) m x) = Finsupp.single m x :=
  toFinsupp_single_tmul R ℤ L m x

/-- Inverse `toFinsupp` image of `Finsupp.single m x` is `loopSingle m x`. -/
theorem toFinsupp_symm_single_eq_loopSingle (m : ℤ) (x : L) :
    (toFinsupp R ℤ L).symm (Finsupp.single m x) = loopSingle (R := R) m x :=
  toFinsupp_symm_single R ℤ L m x

/-- For each mode `m`, `loopSingle m` is injective. -/
theorem loopSingle_injective (m : ℤ) : Function.Injective (loopSingle (R := R) (L := L) m) := by
  intro x y h
  have h' := congrArg (fun u ↦ toFinsupp R ℤ L u m) h
  simpa using h'

/-- Lie bracket of mode elements `loopSingle m x` and `loopSingle n y`. -/
@[simp]
theorem lie_loopSingle (m n : ℤ) (x y : L) :
    ⁅loopSingle (R := R) m x, loopSingle (R := R) n y⁆ =
      loopSingle (R := R) (m + n) ⁅x, y⁆ := by
  rw [loopSingle_def, loopSingle_def, loopSingle_def, LieAlgebra.ExtendScalars.bracket_tmul,
    AddMonoidAlgebra.single_mul_single, mul_one]

variable (R L)

/-- The constant-mode inclusion `x ↦ t^0 ⊗ x` as a Lie algebra homomorphism. -/
def loopSingleZeroLieHom : L →ₗ⁅R⁆ loopAlgebra R ℤ L where
  toLinearMap := loopSingle 0
  map_lie' {x y} := by simp

/-- Evaluation of `loopSingleZeroLieHom`. -/
@[simp]
theorem loopSingleZeroLieHom_apply (x : L) :
    loopSingleZeroLieHom R L x = loopSingle 0 x :=
  rfl

/-- Mode derivation `t ∂_t` on `loopAlgebra R ℤ L`, acting on `t^m ⊗ x` by `m • (t^m ⊗ x)`. -/
def modeDerivOp : loopAlgebra R ℤ L →ₗ[R] loopAlgebra R ℤ L :=
  (toFinsupp R ℤ L).symm.conj
    (Finsupp.lsum R (fun m : ℤ ↦ (Finsupp.lsingle m).comp ((m : R) • (LinearMap.id : L →ₗ[R] L))))

/-- Evaluation of `modeDerivOp` on a pure mode element `loopSingle m x`. -/
@[simp]
theorem modeDerivOp_loopSingle (m : ℤ) (x : L) :
    modeDerivOp R L (loopSingle m x) = m • loopSingle (R := R) m x := by
  rw [modeDerivOp, loopSingle_def, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
    toFinsupp_single_tmul, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Finsupp.lsingle_apply, toFinsupp_symm_single,
    TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]

/-- Coordinate action of `modeDerivOp` on `toFinsupp R ℤ L u`. -/
theorem toFinsupp_modeDerivOp (u : loopAlgebra R ℤ L) (m : ℤ) :
    toFinsupp R ℤ L (modeDerivOp R L u) m = m • toFinsupp R ℤ L u m := by
  obtain ⟨f, rfl⟩ := (toFinsupp R ℤ L).symm.surjective u
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, Finsupp.add_apply, smul_add, h₁, h₂]
  | single k x =>
    rw [toFinsupp_symm_single_eq_loopSingle, modeDerivOp_loopSingle, map_zsmul,
      toFinsupp_loopSingle, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases hk : k = m
    · subst hk; rfl
    · simp [hk]

/-- `modeDerivOp R L` is a Lie derivation on `loopAlgebra R ℤ L`. -/
theorem modeDerivOp_lie (u v : loopAlgebra R ℤ L) :
    modeDerivOp R L ⁅u, v⁆ = ⁅modeDerivOp R L u, v⁆ + ⁅u, modeDerivOp R L v⁆ := by
  obtain ⟨fu, rfl⟩ := (toFinsupp R ℤ L).symm.surjective u
  obtain ⟨fv, rfl⟩ := (toFinsupp R ℤ L).symm.surjective v
  refine Finsupp.induction_linear fu (by simp) (fun a₁ a₂ ih₁ ih₂ ↦ ?_) (fun m x ↦ ?_)
  · rw [map_add, add_lie, map_add, map_add, add_lie, add_lie, ih₁, ih₂]; abel
  · refine Finsupp.induction_linear fv (by simp) (fun b₁ b₂ ih₁ ih₂ ↦ ?_) (fun n y ↦ ?_)
    · rw [map_add, lie_add, map_add, map_add, lie_add, lie_add, ih₁, ih₂]; abel
    · rw [toFinsupp_symm_single_eq_loopSingle, toFinsupp_symm_single_eq_loopSingle,
        modeDerivOp_loopSingle, modeDerivOp_loopSingle, zsmul_lie, lie_zsmul, lie_loopSingle,
        modeDerivOp_loopSingle, add_zsmul]

end ModeDeriv

/-! ### Grading operator `N t ∂_t + ad(t^0 ⊗ h₀)` and charge-sector submodules -/

section GradingOp

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Grading operator `N • modeDerivOp R L + ad(loopSingle 0 h₀)` on `loopAlgebra R ℤ L`. -/
def gradingOp (N : ℤ) (h₀ : L) : loopAlgebra R ℤ L →ₗ[R] loopAlgebra R ℤ L :=
  N • modeDerivOp R L + LieAlgebra.ad R (loopAlgebra R ℤ L) (loopSingle 0 h₀)

/-- Definitional formula for `gradingOp`. -/
theorem gradingOp_def (N : ℤ) (h₀ : L) :
    gradingOp (R := R) N h₀ =
      N • modeDerivOp R L + LieAlgebra.ad R (loopAlgebra R ℤ L) (loopSingle 0 h₀) :=
  rfl

/-- `gradingOp N h₀` is a Lie derivation on `loopAlgebra R ℤ L`. -/
theorem gradingOp_lie (N : ℤ) (h₀ : L) (u v : loopAlgebra R ℤ L) :
    gradingOp N h₀ ⁅u, v⁆ = ⁅gradingOp N h₀ u, v⁆ + ⁅u, gradingOp N h₀ v⁆ := by
  simp only [gradingOp, LinearMap.add_apply, LinearMap.smul_apply, modeDerivOp_lie,
    LieAlgebra.ad_apply]
  rw [leibniz_lie (loopSingle (R := R) 0 h₀) u v]
  simp only [smul_add, add_lie, lie_add, zsmul_lie, lie_zsmul]
  abel

/-- Action of `gradingOp N h₀` on a pure mode element `loopSingle m x`. -/
theorem gradingOp_loopSingle (N : ℤ) (h₀ : L) (m : ℤ) (x : L) :
    gradingOp (R := R) N h₀ (loopSingle m x) =
      (N * m) • loopSingle (R := R) m x + loopSingle (R := R) m ⁅h₀, x⁆ := by
  simp only [gradingOp, LinearMap.add_apply, LinearMap.smul_apply, modeDerivOp_loopSingle,
    LieAlgebra.ad_apply, lie_loopSingle, zero_add, mul_zsmul]

/-- Eigenvalue formula for `gradingOp N h₀` on an `ad h₀`-eigenvector `⁅h₀, x⁆ = w • x`. -/
theorem gradingOp_loopSingle_of_lie {N w : ℤ} {h₀ x : L} (hx : ⁅h₀, x⁆ = w • x) (m : ℤ) :
    gradingOp (R := R) N h₀ (loopSingle m x) = (N * m + w) • loopSingle (R := R) m x := by
  rw [gradingOp_loopSingle, hx, map_zsmul, add_zsmul]

/-- Coordinate action of `gradingOp N h₀` on `toFinsupp R ℤ L u`. -/
theorem toFinsupp_gradingOp (N : ℤ) (h₀ : L) (u : loopAlgebra R ℤ L) (m : ℤ) :
    toFinsupp R ℤ L (gradingOp N h₀ u) m =
      (N * m) • toFinsupp R ℤ L u m + ⁅h₀, toFinsupp R ℤ L u m⁆ := by
  obtain ⟨f, rfl⟩ := (toFinsupp R ℤ L).symm.surjective u
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, Finsupp.add_apply, smul_add, lie_add, h₁, h₂]; abel
  | single k x =>
    rw [toFinsupp_symm_single_eq_loopSingle, gradingOp_loopSingle, map_add, map_zsmul,
      toFinsupp_loopSingle, toFinsupp_loopSingle, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply]
    by_cases hk : k = m
    · subst hk; simp
    · simp [hk]

/-- Grade-`d` eigenspace submodule `{ u | gradingOp N h₀ u = d • u }` of `loopAlgebra R ℤ L`. -/
def gradeSubmodule (N : ℤ) (h₀ : L) (d : ℤ) : Submodule R (loopAlgebra R ℤ L) where
  carrier := { u | gradingOp N h₀ u = d • u }
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, map_add, smul_add] at hu hv ⊢
    rw [hu, hv]
  zero_mem' := by simp
  smul_mem' r u hu := by
    simp only [Set.mem_ofPred_eq, map_smul] at hu ⊢
    rw [hu, ← Int.cast_smul_eq_zsmul R d, ← Int.cast_smul_eq_zsmul R d, smul_comm]

/-- Membership criterion for `gradeSubmodule N h₀ d`. -/
theorem mem_gradeSubmodule_iff (N : ℤ) (h₀ : L) (d : ℤ) (u : loopAlgebra R ℤ L) :
    u ∈ gradeSubmodule N h₀ d ↔ gradingOp N h₀ u = d • u :=
  Iff.rfl

/-- `gradeSubmodule N h₀ d` coincides with the `Module.End.eigenspace` at `(d : R)`. -/
theorem gradeSubmodule_eq_eigenspace (N : ℤ) (h₀ : L) (d : ℤ) :
    gradeSubmodule (R := R) N h₀ d = Module.End.eigenspace (gradingOp N h₀) (d : R) := by
  ext u
  rw [mem_gradeSubmodule_iff, Module.End.mem_eigenspace_iff, Int.cast_smul_eq_zsmul R d u]

/-- The Lie bracket maps `gradeSubmodule N h₀ d₁ × gradeSubmodule N h₀ d₂` into
`gradeSubmodule N h₀ (d₁ + d₂)`. -/
theorem lie_mem_gradeSubmodule {N : ℤ} {h₀ : L} {d₁ d₂ : ℤ} {u v : loopAlgebra R ℤ L}
    (hu : u ∈ gradeSubmodule N h₀ d₁) (hv : v ∈ gradeSubmodule N h₀ d₂) :
    ⁅u, v⁆ ∈ gradeSubmodule N h₀ (d₁ + d₂) := by
  rw [mem_gradeSubmodule_iff] at hu hv ⊢
  rw [gradingOp_lie, hu, hv, zsmul_lie, lie_zsmul, add_zsmul]

/-- An `ad h₀`-eigenvector `⁅h₀, x⁆ = w • x` in mode `m` lies in
`gradeSubmodule N h₀ (N * m + w)`. -/
theorem loopSingle_mem_gradeSubmodule_of_lie {N w : ℤ} {h₀ x : L} (hx : ⁅h₀, x⁆ = w • x)
    (m : ℤ) :
    loopSingle (R := R) m x ∈ gradeSubmodule N h₀ (N * m + w) := by
  rw [mem_gradeSubmodule_iff]
  exact gradingOp_loopSingle_of_lie hx m

end GradingOp

/-! ### Basis coordinate functionals and exact sector-spanning API -/

section LoopCoord

variable {R L ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Basis coordinate extraction on `loopAlgebra R ℤ L`: the `i`-th coordinate of the `m`-th mode
of `u` relative to a basis `b : Module.Basis ι R L`. -/
def loopCoord (b : Module.Basis ι R L) (u : loopAlgebra R ℤ L) (m : ℤ) (i : ι) : R :=
  b.repr (toFinsupp R ℤ L u m) i

/-- Definitional formula for `loopCoord`. -/
theorem loopCoord_def (b : Module.Basis ι R L) (u : loopAlgebra R ℤ L) (m : ℤ) (i : ι) :
    loopCoord b u m i = b.repr (toFinsupp R ℤ L u m) i :=
  rfl

/-- `loopCoord b · m i` bundled as an `R`-linear functional `loopAlgebra R ℤ L →ₗ[R] R`. -/
def loopCoordLM (b : Module.Basis ι R L) (m : ℤ) (i : ι) : loopAlgebra R ℤ L →ₗ[R] R where
  toFun u := loopCoord b u m i
  map_add' u v := by simp [loopCoord]
  map_smul' r u := by simp [loopCoord]

/-- Evaluation of `loopCoordLM`. -/
@[simp]
theorem loopCoordLM_apply (b : Module.Basis ι R L) (m : ℤ) (i : ι) (u : loopAlgebra R ℤ L) :
    loopCoordLM b m i u = loopCoord b u m i :=
  rfl

/-- Coordinate of `0` is `0`. -/
@[simp]
theorem loopCoord_zero (b : Module.Basis ι R L) (m : ℤ) (i : ι) :
    loopCoord b 0 m i = 0 := by
  simp [loopCoord]

/-- Additivity of `loopCoord`. -/
@[simp]
theorem loopCoord_add (b : Module.Basis ι R L) (u v : loopAlgebra R ℤ L) (m : ℤ) (i : ι) :
    loopCoord b (u + v) m i = loopCoord b u m i + loopCoord b v m i := by
  simp [loopCoord]

/-- Subtraction law for `loopCoord`. -/
@[simp]
theorem loopCoord_sub (b : Module.Basis ι R L) (u v : loopAlgebra R ℤ L) (m : ℤ) (i : ι) :
    loopCoord b (u - v) m i = loopCoord b u m i - loopCoord b v m i := by
  simp [loopCoord]

/-- Negation law for `loopCoord`. -/
@[simp]
theorem loopCoord_neg (b : Module.Basis ι R L) (u : loopAlgebra R ℤ L) (m : ℤ) (i : ι) :
    loopCoord b (-u) m i = -loopCoord b u m i := by
  simp [loopCoord]

/-- `R`-homogeneity of `loopCoord`. -/
@[simp]
theorem loopCoord_smul (b : Module.Basis ι R L) (r : R) (u : loopAlgebra R ℤ L) (m : ℤ)
    (i : ι) :
    loopCoord b (r • u) m i = r * loopCoord b u m i := by
  simp [loopCoord]

/-- `ℤ`-homogeneity of `loopCoord`. -/
theorem loopCoord_zsmul (b : Module.Basis ι R L) (k : ℤ) (u : loopAlgebra R ℤ L) (m : ℤ)
    (i : ι) :
    loopCoord b (k • u) m i = k • loopCoord b u m i :=
  map_zsmul (loopCoordLM b m i) k u

/-- Finite sum law for `loopCoord`. -/
theorem loopCoord_sum {κ : Type*} (b : Module.Basis ι R L) (s : Finset κ)
    (f : κ → loopAlgebra R ℤ L) (m : ℤ) (i : ι) :
    loopCoord b (∑ k ∈ s, f k) m i = ∑ k ∈ s, loopCoord b (f k) m i :=
  map_sum (loopCoordLM b m i) f s

/-- Basis coordinate of an arbitrary mode element `loopSingle m₀ x`. -/
theorem loopCoord_loopSingle_elem (b : Module.Basis ι R L) (m₀ m : ℤ) (x : L) (i : ι) :
    loopCoord b (loopSingle m₀ x) m i = if m₀ = m then b.repr x i else 0 := by
  simp only [loopCoord, toFinsupp_loopSingle, Finsupp.single_apply]
  split_ifs <;> simp

/-- Basis coordinate of a basis mode element `loopSingle m₀ (b i₀)`. -/
@[simp]
theorem loopCoord_loopSingle [DecidableEq ι] (b : Module.Basis ι R L) (m₀ m : ℤ) (i₀ i : ι) :
    loopCoord b (loopSingle m₀ (b i₀)) m i = if m₀ = m ∧ i₀ = i then 1 else 0 := by
  rw [loopCoord_loopSingle_elem]
  by_cases hm : m₀ = m
  · subst hm; simp [b.repr_self, Finsupp.single_apply]
  · simp [hm]

/-- Extensionality for `loopAlgebra R ℤ L` via all `loopCoord b u m i` coordinates. -/
theorem ext_loopCoord (b : Module.Basis ι R L) {u v : loopAlgebra R ℤ L}
    (h : ∀ m i, loopCoord b u m i = loopCoord b v m i) : u = v := by
  apply (toFinsupp R ℤ L).injective
  ext m : 1
  apply b.repr.injective
  ext i
  exact h m i

/-- The mode-basis family `(m, i) ↦ loopSingle m (b i)` is `R`-linearly independent. -/
theorem linearIndependent_loopSingle_basis (b : Module.Basis ι R L) :
    LinearIndependent R (fun p : ℤ × ι ↦ loopSingle (R := R) p.1 (b p.2)) := by
  classical
  rw [linearIndependent_iff]
  intro f hf
  ext p
  rcases p with ⟨m, i⟩
  have hcoord := congrArg (fun u ↦ loopCoord b u m i) hf
  rw [Finsupp.linearCombination_apply, Finsupp.sum, loopCoord_sum, loopCoord_zero] at hcoord
  have hterm : ∀ q ∈ f.support,
      loopCoord b (f q • loopSingle (R := R) q.1 (b q.2)) m i =
        if q = (m, i) then f (m, i) else 0 := by
    intro q _
    rw [loopCoord_smul, loopCoord_loopSingle]
    by_cases hq : q = (m, i)
    · subst hq; simp
    · have hneq : ¬(q.1 = m ∧ q.2 = i) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
      simp [hq, hneq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoord
  split_ifs at hcoord with hm
  · exact hcoord
  · exact Finsupp.notMem_support_iff.mp hm

/-- Finite coordinate expansion of `u` along `b`: every element of `loopAlgebra R ℤ L` equals the
sum over nonzero modes and basis indices of `loopCoord b u m i • loopSingle m (b i)`. -/
theorem eq_sum_support_loopCoord (b : Module.Basis ι R L) (u : loopAlgebra R ℤ L) :
    u = ∑ m ∈ (toFinsupp R ℤ L u).support,
      ∑ i ∈ (b.repr (toFinsupp R ℤ L u m)).support,
        loopCoord b u m i • loopSingle m (b i) := by
  set f := toFinsupp R ℤ L u
  have hu : u = ∑ m ∈ f.support, loopSingle (R := R) m (f m) := by
    apply (toFinsupp R ℤ L).injective
    rw [map_sum]
    simp_rw [toFinsupp_loopSingle]
    exact (Finsupp.sum_single f).symm
  conv_lhs => rw [hu]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hxm : f m = ∑ i ∈ (b.repr (f m)).support, b.repr (f m) i • b i := by
    have hsum := (b.linearCombination_repr (f m)).symm
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
  conv_lhs => rw [hxm, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, loopCoord]

section Eigenbasis

variable {N : ℤ} {h₀ : L} {wt : ι → ℤ}

private lemma repr_lie_eq_zsmul_of_eigenbasis (b : Module.Basis ι R L)
    (hb : ∀ i : ι, ⁅h₀, b i⁆ = wt i • b i) (x : L) (i : ι) :
    b.repr ⁅h₀, x⁆ i = wt i • b.repr x i := by
  classical
  let φ : L →ₗ[R] R :=
    { toFun := fun y ↦ b.repr ⁅h₀, y⁆ i
      map_add' := fun y₁ y₂ ↦ by simp
      map_smul' := fun r y ↦ by simp }
  let ψ : L →ₗ[R] R :=
    { toFun := fun y ↦ wt i • b.repr y i
      map_add' := fun y₁ y₂ ↦ by simp [smul_add]
      map_smul' := fun r y ↦ by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← Int.cast_smul_eq_zsmul R (wt i), ← Int.cast_smul_eq_zsmul R (wt i),
          smul_eq_mul, smul_eq_mul, mul_left_comm] }
  change φ x = ψ x
  congr 1
  apply b.ext
  intro j
  simp only [φ, ψ, LinearMap.coe_mk, AddHom.coe_mk, hb j, map_zsmul, Finsupp.smul_apply,
    b.repr_self, Finsupp.single_apply]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- Action of `gradingOp N h₀` on basis coordinates when `b` is an `ad h₀`-eigenbasis with
integer weights `wt`. -/
theorem loopCoord_gradingOp (b : Module.Basis ι R L) (hb : ∀ i : ι, ⁅h₀, b i⁆ = wt i • b i)
    (u : loopAlgebra R ℤ L) (m : ℤ) (i : ι) :
    loopCoord b (gradingOp N h₀ u) m i = (N * m + wt i) • loopCoord b u m i := by
  rw [loopCoord, toFinsupp_gradingOp, map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply,
    repr_lie_eq_zsmul_of_eigenbasis b hb, add_zsmul, loopCoord]

variable [NoZeroSMulDivisors ℤ R]

/-- Coordinate characterization of `gradeSubmodule N h₀ d` over any `ℤ`-torsion-free ring `R`:
`u` has grade `d` iff every coordinate `(m, i)` with `N * m + wt i ≠ d` vanishes. -/
theorem mem_gradeSubmodule_iff_loopCoord (b : Module.Basis ι R L)
    (hb : ∀ i : ι, ⁅h₀, b i⁆ = wt i • b i) (d : ℤ) (u : loopAlgebra R ℤ L) :
    u ∈ gradeSubmodule N h₀ d ↔
      ∀ (m : ℤ) (i : ι), N * m + wt i ≠ d → loopCoord b u m i = 0 := by
  rw [mem_gradeSubmodule_iff]
  constructor
  · intro hu m i hne
    have hcoord := congrArg (fun v ↦ loopCoord b v m i) hu
    rw [loopCoord_gradingOp b hb, loopCoord_zsmul] at hcoord
    have hsub : (N * m + wt i - d) • loopCoord b u m i = 0 := by
      rw [sub_zsmul, hcoord, add_neg_cancel]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) hne
    · exact h0
  · intro h
    apply ext_loopCoord b
    intro m i
    rw [loopCoord_gradingOp b hb, loopCoord_zsmul]
    by_cases heq : N * m + wt i = d
    · rw [heq]
    · rw [h m i heq, zsmul_zero, zsmul_zero]

/-- Exact spanning theorem for `gradeSubmodule N h₀ d` with respect to an `ad h₀`-eigenbasis
`b` of integer weights `wt`. -/
theorem gradeSubmodule_eq_span (b : Module.Basis ι R L) (hb : ∀ i : ι, ⁅h₀, b i⁆ = wt i • b i)
    (d : ℤ) :
    gradeSubmodule N h₀ d =
      Submodule.span R { v : loopAlgebra R ℤ L |
        ∃ (m : ℤ) (i : ι), N * m + wt i = d ∧ v = loopSingle m (b i) } := by
  apply le_antisymm
  · intro u hu
    rw [mem_gradeSubmodule_iff_loopCoord b hb] at hu
    rw [eq_sum_support_loopCoord b u]
    refine Submodule.sum_mem _ fun m _ ↦ Submodule.sum_mem _ fun i hi ↦ ?_
    have hne : loopCoord b u m i ≠ 0 := by
      simpa [loopCoord] using Finsupp.mem_support_iff.mp hi
    have hwt : N * m + wt i = d := by by_contra hcon; exact hne (hu m i hcon)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, i, hwt, rfl⟩)
  · rw [Submodule.span_le]
    rintro v ⟨m, i, hwt, rfl⟩
    rw [SetLike.mem_coe, ← hwt]
    exact loopSingle_mem_gradeSubmodule_of_lie (hb i) m

/-- Bounded-weight finite-index expansion: when `0 < N`, `-N < wt i < N` for all `i`, and
`0 ≤ r < N`, any element `u ∈ gradeSubmodule N h₀ (N * m + r)` decomposes uniquely over the
`m`-mode `wt i = r` generators and the `(m + 1)`-mode `wt i = r - N` generators. -/
theorem eq_sum_filter_add_sum_filter_of_mem_gradeSubmodule [Fintype ι]
    (b : Module.Basis ι R L) (hb : ∀ i : ι, ⁅h₀, b i⁆ = wt i • b i)
    (hN : 0 < N) (hwt : ∀ i : ι, -N < wt i ∧ wt i < N) {m r : ℤ} (hr : 0 ≤ r ∧ r < N)
    {u : loopAlgebra R ℤ L} (hu : u ∈ gradeSubmodule N h₀ (N * m + r)) :
    u =
      ∑ i ∈ Finset.univ.filter (fun i ↦ wt i = r),
        loopCoord b u m i • loopSingle m (b i) +
      ∑ i ∈ Finset.univ.filter (fun i ↦ wt i = r - N),
        loopCoord b u (m + 1) i • loopSingle (m + 1) (b i) := by
  classical
  have hmem := (mem_gradeSubmodule_iff_loopCoord b hb (N * m + r) u).mp hu
  apply ext_loopCoord b
  intro m₀ i₀
  rw [loopCoord_add, loopCoord_sum, loopCoord_sum]
  have hsum1 : (∑ i ∈ Finset.univ.filter (fun i ↦ wt i = r),
      loopCoord b (loopCoord b u m i • loopSingle m (b i)) m₀ i₀) =
      if m = m₀ ∧ wt i₀ = r then loopCoord b u m i₀ else 0 := by
    have hterm : ∀ i ∈ Finset.univ.filter (fun i ↦ wt i = r),
        loopCoord b (loopCoord b u m i • loopSingle m (b i)) m₀ i₀ =
          if i = i₀ then (if m = m₀ then loopCoord b u m i₀ else 0) else 0 := by
      intro i _
      rw [loopCoord_smul, loopCoord_loopSingle]
      by_cases hii : i = i₀
      · subst hii; by_cases hmm : m = m₀ <;> simp [hmm]
      · simp [hii]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hmem1 : i₀ ∈ Finset.univ.filter (fun i ↦ wt i = r)
    · have hw : wt i₀ = r := (Finset.mem_filter.mp hmem1).2
      rw [ite_eq_left hmem1]
      by_cases hmm : m = m₀ <;> simp [hmm, hw]
    · have hw : wt i₀ ≠ r := fun h ↦ hmem1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [ite_eq_right hmem1]; simp [hw]
  have hsum2 : (∑ i ∈ Finset.univ.filter (fun i ↦ wt i = r - N),
      loopCoord b (loopCoord b u (m + 1) i • loopSingle (m + 1) (b i)) m₀ i₀) =
      if m + 1 = m₀ ∧ wt i₀ = r - N then loopCoord b u (m + 1) i₀ else 0 := by
    have hterm : ∀ i ∈ Finset.univ.filter (fun i ↦ wt i = r - N),
        loopCoord b (loopCoord b u (m + 1) i • loopSingle (m + 1) (b i)) m₀ i₀ =
          if i = i₀ then (if m + 1 = m₀ then loopCoord b u (m + 1) i₀ else 0) else 0 := by
      intro i _
      rw [loopCoord_smul, loopCoord_loopSingle]
      by_cases hii : i = i₀
      · subst hii; by_cases hmm : m + 1 = m₀ <;> simp [hmm]
      · simp [hii]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hmem2 : i₀ ∈ Finset.univ.filter (fun i ↦ wt i = r - N)
    · have hw : wt i₀ = r - N := (Finset.mem_filter.mp hmem2).2
      rw [ite_eq_left hmem2]
      by_cases hmm : m + 1 = m₀ <;> simp [hmm, hw]
    · have hw : wt i₀ ≠ r - N := fun h ↦ hmem2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [ite_eq_right hmem2]; simp [hw]
  rw [hsum1, hsum2]
  by_cases hdeg : N * m₀ + wt i₀ = N * m + r
  · have hbound := hwt i₀
    have hmul : N * (m₀ - m) = r - wt i₀ := by linarith
    have hlt1 : -N < N * (m₀ - m) := by linarith
    have hlt2 : N * (m₀ - m) < 2 * N := by linarith
    have hge : 0 ≤ m₀ - m := by nlinarith
    have hle : m₀ - m ≤ 1 := by nlinarith
    rcases (by omega : m₀ = m ∨ m₀ = m + 1) with rfl | rfl
    · simp [show wt i₀ = r by linarith]
    · simp [show wt i₀ = r - N by linarith, show m ≠ m + 1 by omega]
  · rw [hmem m₀ i₀ hdeg]
    by_cases h1 : m = m₀ ∧ wt i₀ = r
    · exfalso; apply hdeg; rw [← h1.1, h1.2]
    · by_cases h2 : m + 1 = m₀ ∧ wt i₀ = r - N
      · exfalso; apply hdeg; rw [← h2.1, h2.2]; ring
      · simp [h1, h2]

/-- Bounded-weight spanning characterization: under `0 < N`, `-N < wt i < N`, and
`0 ≤ r < N`, `gradeSubmodule N h₀ (N * m + r)` equals the `R`-span of the mode `m` (`wt i = r`)
and mode `m + 1` (`wt i = r - N`) basis elements. -/
theorem gradeSubmodule_eq_span_filter
    (b : Module.Basis ι R L) (hb : ∀ i : ι, ⁅h₀, b i⁆ = wt i • b i)
    (hN : 0 < N) (hwt : ∀ i : ι, -N < wt i ∧ wt i < N) {m r : ℤ} (hr : 0 ≤ r ∧ r < N) :
    gradeSubmodule N h₀ (N * m + r) =
      Submodule.span R
        ((fun i : ι ↦ loopSingle (R := R) m (b i)) '' { i : ι | wt i = r } ∪
          (fun i : ι ↦ loopSingle (R := R) (m + 1) (b i)) '' { i : ι | wt i = r - N }) := by
  rw [gradeSubmodule_eq_span b hb (N * m + r)]
  congr 1
  ext v
  constructor
  · rintro ⟨m₀, i, hdeg, rfl⟩
    have hbound := hwt i
    have hmul : N * (m₀ - m) = r - wt i := by linarith
    have hlt1 : -N < N * (m₀ - m) := by linarith
    have hlt2 : N * (m₀ - m) < 2 * N := by linarith
    have hge : 0 ≤ m₀ - m := by nlinarith
    have hle : m₀ - m ≤ 1 := by nlinarith
    rcases (by omega : m₀ = m ∨ m₀ = m + 1) with rfl | rfl
    · exact Or.inl ⟨i, add_left_cancel hdeg, rfl⟩
    · exact Or.inr ⟨i, show wt i = r - N by linarith, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · change wt i = r at hi
      exact ⟨m, i, by rw [hi], rfl⟩
    · change wt i = r - N at hi
      exact ⟨m + 1, i, by rw [hi]; ring, rfl⟩

end Eigenbasis

end LoopCoord

end LieAlgebra.LoopAlgebra
