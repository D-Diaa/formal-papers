module

public import PaperLib.GroupTheory.AffineWeyl.Action
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Datum
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic

import TauCeti.Algebra.AlgebraicGroup.Chevalley.SimplyConnected
import TauCeti.Data.Fin.DistinctPairs
import TauCeti.GroupTheory.PresentedGroup
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Dynkin
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.ZeroSum
import TauCeti.LinearAlgebra.Matrix.MulVec
import TauCeti.LinearAlgebra.RootSystem.Alcove
import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimplyLaced
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
import TauCeti.LinearAlgebra.RootSystem.Swap
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.Basic

/-!
# Type-A Affine Weyl Reflection, Cartan Pairing, and Chevalley Weight Bridges

Interoperability between `AffineWeyl` type-$\mathbf{A}_n^{(1)}$ reflection actions on
$\mathbb{R}^{n+1}$ (`AffineWeyl.reflA`, `AffineWeyl.AffineWeylGroupA`, `AffineWeyl.affineCartanA`),
exact rational Cartan inverses (`AlgebraicGeometry.invCartanA`), `TauCeti`'s pinned type-$A_n$
Chevalley data (`TauCeti.DynkinType.ChevalleyDatum`), simply connected root data, rational alcove
geometry, and the type-$A_n$ root lattice (`TauCeti.IntegralLattice.typeARootLattice`).

All results use only standard Lean axioms.
-/

public section

open scoped Matrix

namespace RepresentationTheory.ChevalleyAffineWeylInterop

/-! ### Section 1: Cyclic Vector Rotation and Diagram-Rotation Automorphism -/

private lemma cycNext_iterate (n k : ℕ) (i : Fin (n + 1)) :
    (AffineWeyl.cycNext n)^[k] i =
      ⟨(i.val + k) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  induction k with
  | zero =>
    ext; simp only [Function.iterate_zero, id_eq, add_zero]
    exact (Nat.mod_eq_of_lt i.isLt).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, AffineWeyl.cycNext_def]
    ext; dsimp only; rw [Nat.mod_add_mod, add_assoc]

private lemma cycPrev_iterate (n k : ℕ) (i : Fin (n + 1)) :
    (AffineWeyl.cycPrev n)^[k] i =
      ⟨(i.val + k * n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  induction k with
  | zero =>
    ext; simp only [Function.iterate_zero, id_eq, zero_mul, add_zero]
    exact (Nat.mod_eq_of_lt i.isLt).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, AffineWeyl.cycPrev_def]
    ext; dsimp only; rw [Nat.mod_add_mod, add_assoc, ← Nat.succ_mul]

private lemma cycNext_injective (n : ℕ) : Function.Injective (AffineWeyl.cycNext n) :=
  fun _ _ h ↦ by simpa using congrArg (AffineWeyl.cycPrev n) h

private lemma affineCartanA_cycNext_cycNext (n : ℕ) (a b : Fin (n + 1)) :
    AffineWeyl.affineCartanA n (AffineWeyl.cycNext n a) (AffineWeyl.cycNext n b) =
      AffineWeyl.affineCartanA n a b := by
  simp only [AffineWeyl.affineCartanA_apply, (cycNext_injective n).eq_iff]

/-- Cyclic coordinate-rotation permutation on `Fin (n + 1) → ℝ`, sending `σ ↦ σ ∘ cycPrev n`
with inverse `σ ↦ σ ∘ cycNext n`. -/
def affineVecRotate (n : ℕ) : Equiv.Perm (Fin (n + 1) → ℝ) where
  toFun σ := σ ∘ AffineWeyl.cycPrev n
  invFun σ := σ ∘ AffineWeyl.cycNext n
  left_inv σ := by ext k; simp
  right_inv σ := by ext k; simp

/-- Definitional unfolding of `affineVecRotate`. -/
theorem affineVecRotate_def (n : ℕ) :
    affineVecRotate n =
      ⟨fun σ ↦ σ ∘ AffineWeyl.cycPrev n, fun σ ↦ σ ∘ AffineWeyl.cycNext n,
        fun σ ↦ by ext k; simp, fun σ ↦ by ext k; simp⟩ := (rfl)

/-- Evaluation of `affineVecRotate n` on a vector `σ`. -/
@[simp, grind =]
theorem affineVecRotate_apply (n : ℕ) (σ : Fin (n + 1) → ℝ) :
    affineVecRotate n σ = σ ∘ AffineWeyl.cycPrev n := (rfl)

/-- Evaluation of `(affineVecRotate n).symm` on a vector `σ`. -/
@[simp]
theorem affineVecRotate_symm_apply (n : ℕ) (σ : Fin (n + 1) → ℝ) :
    (affineVecRotate n).symm σ = σ ∘ AffineWeyl.cycNext n := (rfl)

/-- Evaluation of `(affineVecRotate n)⁻¹` on a vector `σ`. -/
theorem affineVecRotate_inv_apply (n : ℕ) (σ : Fin (n + 1) → ℝ) :
    (affineVecRotate n)⁻¹ σ = σ ∘ AffineWeyl.cycNext n := (rfl)

/-- Iterating `affineVecRotate n` for `n + 1` steps is the identity. -/
theorem affineVecRotate_iterate_succ (n : ℕ) (σ : Fin (n + 1) → ℝ) :
    (affineVecRotate n)^[n + 1] σ = σ := by
  have hit : ∀ k, (affineVecRotate n)^[k] σ = σ ∘ (AffineWeyl.cycPrev n)^[k] := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, affineVecRotate_apply]
      ext x; exact congrArg σ (Function.iterate_succ_apply (AffineWeyl.cycPrev n) k x).symm
  rw [hit]; ext x
  exact congrArg σ (by rw [cycPrev_iterate]; ext; simp [Nat.mod_eq_of_lt x.isLt])

/-- The `(n + 1)`-st power of `affineVecRotate n` is `1`. -/
theorem affineVecRotate_pow_succ (n : ℕ) : affineVecRotate n ^ (n + 1) = 1 := by
  ext σ k
  have hpow : ∀ m, (affineVecRotate n ^ m) σ = (affineVecRotate n)^[m] σ := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
  rw [hpow, affineVecRotate_iterate_succ]; rfl

/-- The order of `affineVecRotate n` divides `n + 1`. -/
theorem affineVecRotate_orderOf_dvd (n : ℕ) : orderOf (affineVecRotate n) ∣ n + 1 :=
  orderOf_dvd_of_pow_eq_one (affineVecRotate_pow_succ n)

/-- Conjugating `AffineWeyl.reflA n μ i` by `affineVecRotate n` shifts both parameter `μ` and
reflection index `i` by one cyclic step. -/
theorem affineWeyl_reflA_cycNext_conj (n : ℕ) (μ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    affineVecRotate n * AffineWeyl.reflA n μ i * (affineVecRotate n)⁻¹ =
      AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n i) := by
  ext σ k
  simp only [Equiv.Perm.mul_apply, affineVecRotate_apply, affineVecRotate_inv_apply,
    Function.comp_apply, AffineWeyl.reflA_apply]
  have hiff : AffineWeyl.cycPrev n k = i ↔ k = AffineWeyl.cycNext n i :=
    ⟨fun h ↦ by rw [← h, AffineWeyl.cycNext_cycPrev],
     fun h ↦ by rw [h, AffineWeyl.cycPrev_cycNext]⟩
  by_cases hk : k = AffineWeyl.cycNext n i
  · have hpk : AffineWeyl.cycPrev n k = i := hiff.mpr hk
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hpk hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hk hn)]
    have hsum : ∑ t : Fin (n + 1), (AffineWeyl.affineCartanA n i t : ℝ) *
          σ (AffineWeyl.cycNext n t) =
        ∑ u : Fin (n + 1), (AffineWeyl.affineCartanA n (AffineWeyl.cycNext n i) u : ℝ) *
          σ u := by
      rw [← Equiv.sum_comp (AffineWeyl.cycNextPerm n)
        (fun u ↦ (AffineWeyl.affineCartanA n (AffineWeyl.cycNext n i) u : ℝ) * σ u)]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [AffineWeyl.cycNextPerm_apply, affineCartanA_cycNext_cycNext]
    rw [hsum, AffineWeyl.cycPrev_cycNext]
  · have hpk : AffineWeyl.cycPrev n k ≠ i := mt hiff.mp hk
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpk),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk), AffineWeyl.cycNext_cycPrev]

/-- Pointwise `Function.comp` conjugation of `AffineWeyl.reflA n μ i` by `cycNext` and
`cycPrev`. -/
theorem affineWeyl_reflA_cycNext_conj_apply (n : ℕ) (μ σ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    AffineWeyl.reflA n μ i (σ ∘ AffineWeyl.cycNext n) ∘ AffineWeyl.cycPrev n =
      AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n i) σ := by
  simpa [Equiv.Perm.mul_apply, affineVecRotate_apply, affineVecRotate_inv_apply] using
    Equiv.Perm.ext_iff.mp (affineWeyl_reflA_cycNext_conj n μ i) σ

/-- Intertwining of `AffineWeyl.reflA` with right precomposition by `AffineWeyl.cycPrev n`. -/
theorem affineWeyl_reflA_comp_cycPrev (n : ℕ) (μ σ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n i)
        (σ ∘ AffineWeyl.cycPrev n) =
      AffineWeyl.reflA n μ i σ ∘ AffineWeyl.cycPrev n := by
  have h := affineWeyl_reflA_cycNext_conj_apply n μ (σ ∘ AffineWeyl.cycPrev n) i
  rw [show (σ ∘ AffineWeyl.cycPrev n) ∘ AffineWeyl.cycNext n = σ from funext fun k ↦ by simp] at h
  exact h.symm

/-- Intertwining of `AffineWeyl.reflA` with right precomposition by `AffineWeyl.cycNext n`. -/
theorem affineWeyl_reflA_comp_cycNext (n : ℕ) (μ σ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    AffineWeyl.reflA n (μ ∘ AffineWeyl.cycNext n) i (σ ∘ AffineWeyl.cycNext n) =
      AffineWeyl.reflA n μ (AffineWeyl.cycNext n i) σ ∘ AffineWeyl.cycNext n := by
  have h := affineWeyl_reflA_cycNext_conj_apply n (μ ∘ AffineWeyl.cycNext n) σ i
  rw [show (μ ∘ AffineWeyl.cycNext n) ∘ AffineWeyl.cycPrev n = μ from funext fun k ↦ by simp] at h
  ext k
  simpa [Function.comp_apply] using congrFun h (AffineWeyl.cycNext n k)

/-- Constant-parameter specialization of `affineWeyl_reflA_cycNext_conj`. -/
theorem affineWeyl_reflA_cycNext_conj_const (n : ℕ) (c : ℝ) (i : Fin (n + 1)) :
    affineVecRotate n * AffineWeyl.reflA n (fun _ ↦ c) i * (affineVecRotate n)⁻¹ =
      AffineWeyl.reflA n (fun _ ↦ c) (AffineWeyl.cycNext n i) :=
  affineWeyl_reflA_cycNext_conj n (fun _ ↦ c) i

/-- Constant-parameter pointwise specialization of `affineWeyl_reflA_cycNext_conj_apply`. -/
theorem affineWeyl_reflA_cycNext_conj_const_apply (n : ℕ) (c : ℝ) (σ : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    AffineWeyl.reflA n (fun _ ↦ c) i (σ ∘ AffineWeyl.cycNext n) ∘ AffineWeyl.cycPrev n =
      AffineWeyl.reflA n (fun _ ↦ c) (AffineWeyl.cycNext n i) σ :=
  affineWeyl_reflA_cycNext_conj_apply n (fun _ ↦ c) σ i

private lemma affineWeylGroup_hom_eq {n : ℕ} {G : Type*} [Group G]
    (f g : AffineWeyl.AffineWeylGroupA n →* G)
    (hgen : ∀ i, f (AffineWeyl.genA n i) = g (AffineWeyl.genA n i))
    (x : AffineWeyl.AffineWeylGroupA n) : f x = g x := by
  have hx : x ∈ Subgroup.closure (Set.range (AffineWeyl.genA n)) := by
    rw [show Set.range (AffineWeyl.genA n) = Set.range (PresentedGroup.of) from rfl,
      PresentedGroup.closure_range_of]
    exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem _ hy => rcases hy with ⟨i, rfl⟩; exact hgen i
  | one => simp
  | mul _ _ _ _ h₁ h₂ => simp [map_mul, h₁, h₂]
  | inv _ _ ih => simp [map_inv, ih]

private def affineWeylGroupHomOfPerm (n : ℕ) (e : Equiv.Perm (Fin (n + 1)))
    (he_next : ∀ i, e (AffineWeyl.cycNext n i) = AffineWeyl.cycNext n (e i)) :
    AffineWeyl.AffineWeylGroupA n →* AffineWeyl.AffineWeylGroupA n :=
  PresentedGroup.toGroup (f := fun i ↦ AffineWeyl.genA n (e i)) fun r hr ↦ by
    have he_prev : ∀ i, e (AffineWeyl.cycPrev n i) = AffineWeyl.cycPrev n (e i) := fun i ↦ by
      simpa using (congrArg (AffineWeyl.cycPrev n) (he_next (AffineWeyl.cycPrev n i))).symm
    rcases hr with ⟨i, rfl⟩ | ⟨i, j, hadj, rfl⟩ | ⟨i, j, hsep, rfl⟩
    · simp [AffineWeyl.genA_sq]
    · have hadj' : e j = AffineWeyl.cycNext n (e i) ∨ e j = AffineWeyl.cycPrev n (e i) :=
        hadj.elim (fun h ↦ Or.inl (h ▸ he_next i)) (fun h ↦ Or.inr (h ▸ he_prev i))
      simpa [map_pow, map_mul] using AffineWeyl.genA_mul_cube_eq_one n hadj'
    · have hsep' : e j ≠ e i ∧ e j ≠ AffineWeyl.cycNext n (e i) ∧
          e j ≠ AffineWeyl.cycPrev n (e i) :=
        ⟨fun h ↦ hsep.1 (e.injective h),
         fun h ↦ hsep.2.1 (e.injective (h.trans (he_next i).symm)),
         fun h ↦ hsep.2.2 (e.injective (h.trans (he_prev i).symm))⟩
      simpa [map_pow, map_mul] using AffineWeyl.genA_mul_sq_eq_one n hsep'

private lemma affineWeylGroupHomOfPerm_genA (n : ℕ) (e : Equiv.Perm (Fin (n + 1)))
    (he : ∀ i, e (AffineWeyl.cycNext n i) = AffineWeyl.cycNext n (e i)) (i : Fin (n + 1)) :
    affineWeylGroupHomOfPerm n e he (AffineWeyl.genA n i) = AffineWeyl.genA n (e i) := by
  change PresentedGroup.toGroup (f := fun j ↦ AffineWeyl.genA n (e j)) _
    (PresentedGroup.mk _ (FreeGroup.of i)) = _
  rw [PresentedGroup.toGroup_mk]
  simp

/-- Cyclic diagram-rotation automorphism `AffineWeylGroupA n ≃* AffineWeylGroupA n` sending
`AffineWeyl.genA n i ↦ AffineWeyl.genA n (AffineWeyl.cycNext n i)`. -/
def affineWeylRotateA (n : ℕ) : AffineWeyl.AffineWeylGroupA n ≃* AffineWeyl.AffineWeylGroupA n :=
  let toF := affineWeylGroupHomOfPerm n (AffineWeyl.cycNextPerm n)
    (fun i ↦ by simp [AffineWeyl.cycNextPerm_apply])
  let invF := affineWeylGroupHomOfPerm n (AffineWeyl.cycNextPerm n).symm
    (fun i ↦ by simp [AffineWeyl.cycNextPerm_symm_apply])
  { toFun := toF
    invFun := invF
    left_inv := affineWeylGroup_hom_eq (invF.comp toF) (MonoidHom.id _) fun i ↦ by
      have hto : toF (AffineWeyl.genA n i) = AffineWeyl.genA n (AffineWeyl.cycNext n i) :=
        (affineWeylGroupHomOfPerm_genA n (AffineWeyl.cycNextPerm n) _ i).trans
          (by simp [AffineWeyl.cycNextPerm_apply])
      have hinv : invF (AffineWeyl.genA n (AffineWeyl.cycNext n i)) = AffineWeyl.genA n i :=
        (affineWeylGroupHomOfPerm_genA n (AffineWeyl.cycNextPerm n).symm _ _).trans
          (by simp [AffineWeyl.cycNextPerm_symm_apply])
      exact (congrArg invF hto).trans hinv
    right_inv := affineWeylGroup_hom_eq (toF.comp invF) (MonoidHom.id _) fun i ↦ by
      have hinv : invF (AffineWeyl.genA n i) = AffineWeyl.genA n (AffineWeyl.cycPrev n i) :=
        (affineWeylGroupHomOfPerm_genA n (AffineWeyl.cycNextPerm n).symm _ i).trans
          (by simp [AffineWeyl.cycNextPerm_symm_apply])
      have hto : toF (AffineWeyl.genA n (AffineWeyl.cycPrev n i)) = AffineWeyl.genA n i :=
        (affineWeylGroupHomOfPerm_genA n (AffineWeyl.cycNextPerm n) _ _).trans
          (by simp [AffineWeyl.cycNextPerm_apply])
      exact (congrArg toF hinv).trans hto
    map_mul' := toF.map_mul' }

/-- Action of `affineWeylRotateA n` on Coxeter generators `AffineWeyl.genA n i`. -/
@[simp]
theorem affineWeylRotateA_genA (n : ℕ) (i : Fin (n + 1)) :
    affineWeylRotateA n (AffineWeyl.genA n i) = AffineWeyl.genA n (AffineWeyl.cycNext n i) :=
  affineWeylGroupHomOfPerm_genA n (AffineWeyl.cycNextPerm n)
    (fun j ↦ by simp [AffineWeyl.cycNextPerm_apply]) i

/-- Action of `(affineWeylRotateA n).symm` on Coxeter generators `AffineWeyl.genA n i`. -/
@[simp]
theorem affineWeylRotateA_symm_genA (n : ℕ) (i : Fin (n + 1)) :
    (affineWeylRotateA n).symm (AffineWeyl.genA n i) =
      AffineWeyl.genA n (AffineWeyl.cycPrev n i) := by
  rw [MulEquiv.symm_apply_eq, affineWeylRotateA_genA, AffineWeyl.cycNext_cycPrev]

/-- Equivariance of `AffineWeyl.actionA` with respect to `affineWeylRotateA` and conjugation by
`affineVecRotate`. -/
theorem affineWeylRotateA_actionA {n : ℕ} (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ)
    (g : AffineWeyl.AffineWeylGroupA n) :
    AffineWeyl.actionA n hn (μ ∘ AffineWeyl.cycPrev n) (affineWeylRotateA n g) =
      affineVecRotate n * AffineWeyl.actionA n hn μ g * (affineVecRotate n)⁻¹ :=
  affineWeylGroup_hom_eq
    ((AffineWeyl.actionA n hn (μ ∘ AffineWeyl.cycPrev n)).comp (affineWeylRotateA n).toMonoidHom)
    ((MulAut.conj (affineVecRotate n)).toMonoidHom.comp (AffineWeyl.actionA n hn μ))
    (fun i ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        affineWeylRotateA_genA, AffineWeyl.actionA_genA]
      exact (affineWeyl_reflA_cycNext_conj n μ i).symm) g

/-- Applied equivariance of `AffineWeyl.actionA` under `affineWeylRotateA`. -/
theorem affineWeylRotateA_actionA_apply {n : ℕ} (hn : 2 ≤ n) (μ σ : Fin (n + 1) → ℝ)
    (g : AffineWeyl.AffineWeylGroupA n) :
    AffineWeyl.actionA n hn (μ ∘ AffineWeyl.cycPrev n) (affineWeylRotateA n g)
        (σ ∘ AffineWeyl.cycPrev n) =
      AffineWeyl.actionA n hn μ g σ ∘ AffineWeyl.cycPrev n := by
  rw [affineWeylRotateA_actionA]
  simp only [Equiv.Perm.mul_apply, affineVecRotate_apply, affineVecRotate_inv_apply]
  rw [show (σ ∘ AffineWeyl.cycPrev n) ∘ AffineWeyl.cycNext n = σ from funext fun k ↦ by simp]

/-- Constant-parameter equivariance of `AffineWeyl.actionA` under `affineWeylRotateA`. -/
theorem affineWeylRotateA_actionA_const {n : ℕ} (hn : 2 ≤ n) (c : ℝ)
    (g : AffineWeyl.AffineWeylGroupA n) :
    AffineWeyl.actionA n hn (fun _ ↦ c) (affineWeylRotateA n g) =
      affineVecRotate n * AffineWeyl.actionA n hn (fun _ ↦ c) g * (affineVecRotate n)⁻¹ :=
  affineWeylRotateA_actionA hn (fun _ ↦ c) g

private lemma mulAut_pow_apply {G : Type*} [Group G] (φ : G ≃* G) (k : ℕ) (x : G) :
    ((φ : MulAut G) ^ k) x = φ^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, Function.iterate_succ_apply']

/-- Iterating `affineWeylRotateA n` for `n + 1` steps is the identity on every group element. -/
theorem affineWeylRotateA_iterate_succ (n : ℕ) (g : AffineWeyl.AffineWeylGroupA n) :
    (affineWeylRotateA n)^[n + 1] g = g := by
  rw [← mulAut_pow_apply]
  refine affineWeylGroup_hom_eq
    ((affineWeylRotateA n : MulAut (AffineWeyl.AffineWeylGroupA n)) ^ (n + 1)).toMonoidHom
    (MonoidHom.id _) (fun i ↦ ?_) g
  change ((affineWeylRotateA n : MulAut _) ^ (n + 1)) (AffineWeyl.genA n i) = _
  rw [mulAut_pow_apply]
  have hit : ∀ k, (affineWeylRotateA n)^[k] (AffineWeyl.genA n i) =
      AffineWeyl.genA n ((AffineWeyl.cycNext n)^[k] i) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, affineWeylRotateA_genA, Function.iterate_succ_apply']
  rw [hit, show (AffineWeyl.cycNext n)^[n + 1] i = i by
    rw [cycNext_iterate]; ext; simp [Nat.mod_eq_of_lt i.isLt]]
  rfl

/-- The `(n + 1)`-st power of `affineWeylRotateA n` in `MulAut (AffineWeylGroupA n)` is `1`. -/
theorem affineWeylRotateA_pow_succ (n : ℕ) :
    (affineWeylRotateA n : MulAut (AffineWeyl.AffineWeylGroupA n)) ^ (n + 1) = 1 := by
  ext g; rw [mulAut_pow_apply, affineWeylRotateA_iterate_succ]; rfl

/-- The order of `affineWeylRotateA n` in `MulAut (AffineWeylGroupA n)` divides `n + 1`. -/
theorem affineWeylRotateA_orderOf_dvd (n : ℕ) :
    orderOf (affineWeylRotateA n : MulAut (AffineWeyl.AffineWeylGroupA n)) ∣ n + 1 :=
  orderOf_dvd_of_pow_eq_one (affineWeylRotateA_pow_succ n)

/-- Compatibility of cyclic diagram rotation with the type-$\mathbf{A}_n^{(1)}$ braid relation
for `2 ≤ n` and adjacent indices `j = cycNext n i ∨ j = cycPrev n i`. -/
theorem affineWeyl_reflA_cycNext_braid_compat {n : ℕ} (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ)
    {i j : Fin (n + 1)} (hadj : j = AffineWeyl.cycNext n i ∨ j = AffineWeyl.cycPrev n i) :
    (affineVecRotate n * (AffineWeyl.reflA n μ i * AffineWeyl.reflA n μ j *
          AffineWeyl.reflA n μ i) * (affineVecRotate n)⁻¹ =
        AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n j) *
          AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n i) *
          AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n j)) ∧
      (AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n i) *
        AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n j)) ^ 3 = 1 := by
  have hadj' : AffineWeyl.cycNext n j = AffineWeyl.cycNext n (AffineWeyl.cycNext n i) ∨
      AffineWeyl.cycNext n j = AffineWeyl.cycPrev n (AffineWeyl.cycNext n i) :=
    hadj.elim (fun h ↦ Or.inl (congrArg _ h)) (fun h ↦ Or.inr (by simp [h]))
  have hconj3 : affineVecRotate n * (AffineWeyl.reflA n μ i * AffineWeyl.reflA n μ j *
        AffineWeyl.reflA n μ i) * (affineVecRotate n)⁻¹ =
      AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n i) *
        AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n j) *
        AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n i) := by
    rw [← affineWeyl_reflA_cycNext_conj, ← affineWeyl_reflA_cycNext_conj]; group
  exact ⟨hconj3.trans (AffineWeyl.reflA_braid hn (μ ∘ AffineWeyl.cycPrev n) hadj'),
    AffineWeyl.reflA_mul_cube_eq_one hn (μ ∘ AffineWeyl.cycPrev n) hadj'⟩

/-- Compatibility of cyclic diagram rotation with the type-$\mathbf{A}_n^{(1)}$ commutation
relation for `2 ≤ n` and non-adjacent distinct indices. -/
theorem affineWeyl_reflA_cycNext_comm_compat {n : ℕ} (hn : 2 ≤ n) (μ : Fin (n + 1) → ℝ)
    {i j : Fin (n + 1)} (hne : j ≠ i) (hnext : j ≠ AffineWeyl.cycNext n i)
    (hprev : j ≠ AffineWeyl.cycPrev n i) :
    (affineVecRotate n * (AffineWeyl.reflA n μ i * AffineWeyl.reflA n μ j) *
          (affineVecRotate n)⁻¹ =
        AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n j) *
          AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n i)) ∧
      (AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n i) *
        AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n j)) ^ 2 = 1 := by
  have hne' := (cycNext_injective n).ne hne
  have hnext' := (cycNext_injective n).ne hnext
  have hprev' : AffineWeyl.cycNext n j ≠ AffineWeyl.cycPrev n (AffineWeyl.cycNext n i) := by
    rw [AffineWeyl.cycPrev_cycNext]
    exact fun h ↦ hprev (by simpa using congrArg (AffineWeyl.cycPrev n) h)
  have hconj2 : affineVecRotate n * (AffineWeyl.reflA n μ i * AffineWeyl.reflA n μ j) *
        (affineVecRotate n)⁻¹ =
      AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n i) *
        AffineWeyl.reflA n (μ ∘ AffineWeyl.cycPrev n) (AffineWeyl.cycNext n j) := by
    rw [← affineWeyl_reflA_cycNext_conj, ← affineWeyl_reflA_cycNext_conj]; group
  exact ⟨hconj2.trans (AffineWeyl.reflA_comm hn (μ ∘ AffineWeyl.cycPrev n) hne' hnext' hprev'),
    AffineWeyl.reflA_mul_sq_eq_one hn (μ ∘ AffineWeyl.cycPrev n) hne' hnext' hprev'⟩

/-! ### Section 2: Affine Cartan Pairing and Hyperplane Reflections -/

/-- Affine type-$\mathbf{A}_n^{(1)}$ Cartan pairing `(affineCartanA n *ᵥ σ) i`
on `Fin (n + 1) → ℝ`. -/
def affineCartanPairingA (n : ℕ) (i : Fin (n + 1)) (σ : Fin (n + 1) → ℝ) : ℝ :=
  ∑ t : Fin (n + 1), (AffineWeyl.affineCartanA n i t : ℝ) * σ t

/-- Definitional unfolding of `affineCartanPairingA`. -/
theorem affineCartanPairingA_def (n : ℕ) :
    affineCartanPairingA n =
      fun i σ ↦ ∑ t : Fin (n + 1), (AffineWeyl.affineCartanA n i t : ℝ) * σ t := (rfl)

/-- Entrywise formula for `affineCartanPairingA`. -/
@[simp, grind =]
theorem affineCartanPairingA_apply (n : ℕ) (i : Fin (n + 1)) (σ : Fin (n + 1) → ℝ) :
    affineCartanPairingA n i σ =
      ∑ t : Fin (n + 1), (AffineWeyl.affineCartanA n i t : ℝ) * σ t := (rfl)

/-- Invariance of `affineCartanPairingA` under simultaneous cyclic diagram rotation. -/
theorem affineCartanPairingA_cycNext (n : ℕ) (i : Fin (n + 1)) (σ : Fin (n + 1) → ℝ) :
    affineCartanPairingA n (AffineWeyl.cycNext n i) (affineVecRotate n σ) =
      affineCartanPairingA n i σ := by
  rw [affineCartanPairingA_apply, affineCartanPairingA_apply,
    ← Equiv.sum_comp (AffineWeyl.cycNextPerm n)]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [AffineWeyl.cycNextPerm_apply, affineVecRotate_apply, Function.comp_apply,
      AffineWeyl.cycPrev_cycNext, affineCartanA_cycNext_cycNext]

/-- Hyperplane fixed-point equivalence for `AffineWeyl.reflA`. -/
theorem affineCartanPairingA_reflA_eq_self_iff (n : ℕ) (μ σ : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    AffineWeyl.reflA n μ i σ = σ ↔ affineCartanPairingA n i σ = 2 * μ i := by
  refine ⟨fun h ↦ by
    have hi := congrFun h i
    rw [AffineWeyl.reflA_apply_self, ← affineCartanPairingA_apply] at hi
    linarith, fun h ↦ by
    ext k; by_cases hki : k = i
    · subst hki; rw [AffineWeyl.reflA_apply_self, ← affineCartanPairingA_apply, h]; ring
    · rw [AffineWeyl.reflA_apply_ne n μ hki]⟩

/-- Exact transformation of `affineCartanPairingA n k` under `AffineWeyl.reflA n μ i`. -/
theorem affineCartanPairingA_reflA_apply (n : ℕ) (μ σ : Fin (n + 1) → ℝ) (i k : Fin (n + 1)) :
    affineCartanPairingA n k (AffineWeyl.reflA n μ i σ) =
      affineCartanPairingA n k σ +
        (AffineWeyl.affineCartanA n k i : ℝ) * (2 * μ i - affineCartanPairingA n i σ) := by
  simp only [affineCartanPairingA_apply]
  have hterm (t : Fin (n + 1)) :
      (AffineWeyl.affineCartanA n k t : ℝ) * AffineWeyl.reflA n μ i σ t =
        (AffineWeyl.affineCartanA n k t : ℝ) * σ t +
          if t = i then
            (AffineWeyl.affineCartanA n k i : ℝ) *
              (2 * μ i - ∑ s : Fin (n + 1), (AffineWeyl.affineCartanA n i s : ℝ) * σ s)
          else 0 := by
    by_cases hti : t = i
    · subst hti; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
      AffineWeyl.reflA_apply_self]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hti), AffineWeyl.reflA_apply_ne n μ hti, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  exact ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_univ i) hn) ▸ rfl

/-- Reflection reversal of `affineCartanPairingA n i` under `AffineWeyl.reflA n μ i`. -/
theorem affineCartanPairingA_reflA_self (n : ℕ) (μ σ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    affineCartanPairingA n i (AffineWeyl.reflA n μ i σ) =
      4 * μ i - affineCartanPairingA n i σ := by
  rw [affineCartanPairingA_reflA_apply, AffineWeyl.affineCartanA_apply,
    ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
  norm_num; ring

/-- For `2 ≤ n`, the sum of `affineCartanPairingA n i σ` over all affine nodes `i` vanishes. -/
theorem affineCartanPairingA_sum_zero {n : ℕ} (hn : 2 ≤ n) (σ : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), affineCartanPairingA n i σ = 0 := by
  simp_rw [affineCartanPairingA_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [← Finset.sum_mul,
    show (∑ i : Fin (n + 1), (AffineWeyl.affineCartanA n i t : ℝ)) = 0 by
      exact_mod_cast AffineWeyl.sum_affineCartanA_col hn t, zero_mul]

/-- For `2 ≤ n`, the affine-node pairing at `Fin.last n` is the negative sum of the finite
node pairings `i.castSucc`. -/
theorem affineCartanPairingA_last_eq_neg_sum {n : ℕ} (hn : 2 ≤ n) (σ : Fin (n + 1) → ℝ) :
    affineCartanPairingA n (Fin.last n) σ =
      -∑ i : Fin n, affineCartanPairingA n i.castSucc σ := by
  have h := affineCartanPairingA_sum_zero hn σ
  rw [Fin.sum_univ_castSucc] at h
  linarith

/-! ### Section 3: Chevalley Weight Embedding and Cartan-Weight Reflection Pairing -/

/-- Embedding of `D.weight w : Fin n → ℤ` into `Fin (n + 1) → ℝ` with `0` at `Fin.last n`. -/
def chevalleyWeightToAffineVec {n : ℕ} {ht : (TauCeti.DynkinType.A n).Valid}
    (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht) (w : Fin D.dim) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun k ↦ (D.weight w k : ℝ)) 0

/-- Definitional unfolding of `chevalleyWeightToAffineVec`. -/
theorem chevalleyWeightToAffineVec_def {n : ℕ} {ht : (TauCeti.DynkinType.A n).Valid}
    (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht) :
    chevalleyWeightToAffineVec D = fun w ↦ Fin.snoc (fun k ↦ (D.weight w k : ℝ)) 0 := (rfl)

/-- Evaluation of `chevalleyWeightToAffineVec D w` at a finite node `k.castSucc`. -/
@[simp, grind =]
theorem chevalleyWeightToAffineVec_apply_castSucc {n : ℕ} {ht : (TauCeti.DynkinType.A n).Valid}
    (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht) (w : Fin D.dim) (k : Fin n) :
    chevalleyWeightToAffineVec D w k.castSucc = (D.weight w k : ℝ) := by
  rw [congrFun (chevalleyWeightToAffineVec_def D) w]; exact Fin.snoc_castSucc _ _ _

/-- Evaluation of `chevalleyWeightToAffineVec D w` at the affine node `Fin.last n`. -/
@[simp, grind =]
theorem chevalleyWeightToAffineVec_apply_last {n : ℕ} {ht : (TauCeti.DynkinType.A n).Valid}
    (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht) (w : Fin D.dim) :
    chevalleyWeightToAffineVec D w (Fin.last n) = 0 := by
  rw [congrFun (chevalleyWeightToAffineVec_def D) w]; exact Fin.snoc_last _ _

private lemma affineCartanA_castSucc_castSucc_eq_cartanMatrix (n : ℕ) (i k : Fin n) :
    AffineWeyl.affineCartanA n i.castSucc k.castSucc = CartanMatrix.A n i k := by
  have hi := i.isLt
  have hk := k.isLt
  simp only [AffineWeyl.affineCartanA_apply, CartanMatrix.A, Matrix.of_apply,
    Fin.ext_iff, AffineWeyl.val_cycNext, Fin.val_castSucc,
    Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 1),
    Nat.mod_eq_of_lt (by omega : k.val + 1 < n + 1)]

/-- The affine Cartan pairing at finite node `i.castSucc` on `chevalleyWeightToAffineVec D w`
equals the finite type-$A_n$ Cartan weight pairing. -/
theorem chevalleyWeightToAffineVec_affineCartanPairingA_castSucc {n : ℕ}
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) (i : Fin n) :
    affineCartanPairingA n i.castSucc (chevalleyWeightToAffineVec D w) =
      ∑ k : Fin n, (CartanMatrix.A n i k : ℝ) * (D.weight w k : ℝ) := by
  rw [affineCartanPairingA_apply, Fin.sum_univ_castSucc,
    chevalleyWeightToAffineVec_apply_last, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [chevalleyWeightToAffineVec_apply_castSucc, affineCartanA_castSucc_castSucc_eq_cartanMatrix]

/-- Reflection reversal for `affineCartanPairingA n i.castSucc` on a reflected Chevalley weight. -/
theorem affineWeyl_reflA_castSucc_pairing_chevalleyWeight {n : ℕ}
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) (i : Fin n) (μ : Fin (n + 1) → ℝ) :
    affineCartanPairingA n i.castSucc
        (AffineWeyl.reflA n μ i.castSucc (chevalleyWeightToAffineVec D w)) =
      4 * μ i.castSucc - ∑ k : Fin n, (CartanMatrix.A n i k : ℝ) * (D.weight w k : ℝ) := by
  rw [affineCartanPairingA_reflA_self, chevalleyWeightToAffineVec_affineCartanPairingA_castSucc]

/-- Involution, finite Cartan weight pairing, and reflection reversal for
`AffineWeyl.reflA n μ i.castSucc` acting on `chevalleyWeightToAffineVec D w`. -/
theorem affineWeyl_reflA_involution_weightPairing {n : ℕ}
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) (i : Fin n) (μ : Fin (n + 1) → ℝ) :
    AffineWeyl.reflA n μ i.castSucc
        (AffineWeyl.reflA n μ i.castSucc (chevalleyWeightToAffineVec D w)) =
        chevalleyWeightToAffineVec D w ∧
      affineCartanPairingA n i.castSucc (chevalleyWeightToAffineVec D w) =
        ∑ k : Fin n, (CartanMatrix.A n i k : ℝ) * (D.weight w k : ℝ) ∧
      affineCartanPairingA n i.castSucc
        (AffineWeyl.reflA n μ i.castSucc (chevalleyWeightToAffineVec D w)) =
        4 * μ i.castSucc - ∑ k : Fin n, (CartanMatrix.A n i k : ℝ) * (D.weight w k : ℝ) :=
  ⟨(AffineWeyl.reflA n μ i.castSucc).left_inv _,
   chevalleyWeightToAffineVec_affineCartanPairingA_castSucc D w i,
   affineWeyl_reflA_castSucc_pairing_chevalleyWeight D w i μ⟩

/-- Reflecting `chevalleyWeightToAffineVec D w` at a finite node `i.castSucc` preserves the `0`
coordinate at `Fin.last n`. -/
theorem chevalleyWeightToAffineVec_reflA_castSucc_last {n : ℕ}
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) (i : Fin n) (μ : Fin (n + 1) → ℝ) :
    AffineWeyl.reflA n μ i.castSucc (chevalleyWeightToAffineVec D w) (Fin.last n) = 0 := by
  rw [AffineWeyl.reflA_apply_ne n μ (Fin.castSucc_ne_last i).symm,
    chevalleyWeightToAffineVec_apply_last]

/-- Fixed-point characterization for `AffineWeyl.reflA n μ i.castSucc` on
`chevalleyWeightToAffineVec D w`. -/
theorem chevalleyWeightToAffineVec_reflA_castSucc_fixed_iff {n : ℕ}
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) (i : Fin n) (μ : Fin (n + 1) → ℝ) :
    AffineWeyl.reflA n μ i.castSucc (chevalleyWeightToAffineVec D w) =
        chevalleyWeightToAffineVec D w ↔
      ∑ k : Fin n, (CartanMatrix.A n i k : ℝ) * (D.weight w k : ℝ) = 2 * μ i.castSucc := by
  rw [affineCartanPairingA_reflA_eq_self_iff,
    chevalleyWeightToAffineVec_affineCartanPairingA_castSucc]

/-! ### Section 4: Root Datum, Inverse-Cartan, Highest-Root, and Alcove Bridges -/

private lemma simpleIndex_A_eq {n : ℕ} (ht : (TauCeti.DynkinType.A n).Valid) (i : Fin n) :
    (TauCeti.DynkinType.A n).simpleIndex ht i = TauCeti.DynkinType.typeASimpleIndex n i :=
  Fin.ext ((TauCeti.DynkinType.simpleIndex_val (.A n) ht i).trans
    (TauCeti.DynkinType.typeASimpleIndex_val i).symm)

private lemma root'_sc_A_simpleIndex {n : ℕ} (ht : (TauCeti.DynkinType.A n).Valid)
    (i : Fin n) (x : Fin n → ℤ) :
    ((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).root'
        ((TauCeti.DynkinType.A n).simpleIndex ht i) x =
      ∑ k : Fin n, CartanMatrix.A n i k * x k := by
  have h : ∀ (P : RootDatum (Fin (n * (n + 1))) (Fin n → ℤ) (Fin n → ℤ))
      (s : Fin (n * (n + 1))), P = TauCeti.DynkinType.typeASimplyConnectedRootDatum n →
      s = TauCeti.DynkinType.typeASimpleIndex n i →
      P.root' s x = ∑ k : Fin n, CartanMatrix.A n i k * x k := by
    rintro P s rfl rfl
    rw [RootPairing.root', TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum,
      TauCeti.DynkinType.root_typeASimpleIndex]
    rfl
  exact h _ _ (TauCeti.DynkinType.simplyConnectedRootDatum_A n ht) (simpleIndex_A_eq ht i)

/-- Identification of `affineCartanPairingA n i.castSucc (chevalleyWeightToAffineVec D w)` with
the simple root functional `root'` on `(TauCeti.DynkinType.A n).simplyConnectedRootDatum ht`. -/
theorem chevalleyWeightToAffineVec_affineCartanPairingA_eq_root' {n : ℕ}
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) (i : Fin n) :
    affineCartanPairingA n i.castSucc (chevalleyWeightToAffineVec D w) =
      (((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).root'
        ((TauCeti.DynkinType.A n).simpleIndex ht i) (D.weight w) : ℝ) := by
  have hr := congrArg (Int.cast : ℤ → ℝ) (root'_sc_A_simpleIndex ht i (D.weight w))
  push_cast at hr
  rw [chevalleyWeightToAffineVec_affineCartanPairingA_castSucc, hr]

/-- Symmetry and flip-compatibility of simple root-coroot pairings on
`(TauCeti.DynkinType.A n).simplyConnectedRootDatum ht`. -/
theorem chevalleyWeightToAffineVec_flip_pairing_symm {n : ℕ}
    {ht : (TauCeti.DynkinType.A n).Valid} (i j : Fin n) :
    ((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).flip.pairing
        ((TauCeti.DynkinType.A n).simpleIndex ht i)
        ((TauCeti.DynkinType.A n).simpleIndex ht j) =
      CartanMatrix.A n i j := by
  have h (i' j' : Fin (TauCeti.DynkinType.A n).rank) :
      ((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).flip.pairing
          ((TauCeti.DynkinType.A n).simpleIndex ht i')
          ((TauCeti.DynkinType.A n).simpleIndex ht j') =
        (TauCeti.DynkinType.A n).cartanMatrix i' j' := by
    have h1 := (RootPairing.pairingIn_eq_pairing
      ((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).flip
      ((TauCeti.DynkinType.A n).simpleIndex ht i')
      ((TauCeti.DynkinType.A n).simpleIndex ht j')).symm
    rw [h1, RootPairing.pairingIn_flip, TauCeti.DynkinType.pairingIn_simpleIndex]
    exact (TauCeti.DynkinType.IsSimplyLaced.isSymm_cartanMatrix
      (TauCeti.DynkinType.isSimplyLaced_A n)).apply i' j'
  exact (h i j).trans (congrFun₂ (TauCeti.DynkinType.cartanMatrix_A n) i j)

private lemma coreflection_sc_A_apply {n : ℕ} (ht : (TauCeti.DynkinType.A n).Valid)
    (i : Fin n) (x : Fin n → ℤ) (k : Fin n) :
    ((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).coreflection
        ((TauCeti.DynkinType.A n).simpleIndex ht i) x k =
      x k - (if k = i then ∑ t : Fin n, CartanMatrix.A n i t * x t else 0) := by
  have h : ∀ (P : RootDatum (Fin (n * (n + 1))) (Fin n → ℤ) (Fin n → ℤ))
      (s : Fin (n * (n + 1))), P = TauCeti.DynkinType.typeASimplyConnectedRootDatum n →
      s = TauCeti.DynkinType.typeASimpleIndex n i →
      P.coreflection s x k =
        x k - (if k = i then ∑ t : Fin n, CartanMatrix.A n i t * x t else 0) := by
    rintro P s rfl rfl
    rw [RootPairing.coreflection_apply, Pi.sub_apply, Pi.smul_apply,
      TauCeti.DynkinType.coroot_typeASimpleIndex, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, RootPairing.root',
      TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum,
      TauCeti.DynkinType.root_typeASimpleIndex]
    rfl
  exact h _ _ (TauCeti.DynkinType.simplyConnectedRootDatum_A n ht) (simpleIndex_A_eq ht i)

private lemma affineCoreflection_sc_A_apply {n : ℕ} (ht : (TauCeti.DynkinType.A n).Valid)
    (i : Fin n) (c : ℤ) (x : Fin n → ℤ) (k : Fin n) :
    ((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).affineCoreflection
        ((TauCeti.DynkinType.A n).simpleIndex ht i) c x k =
      ((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).coreflection
        ((TauCeti.DynkinType.A n).simpleIndex ht i) x k + (if k = i then c else 0) := by
  have h : ∀ (P : RootDatum (Fin (n * (n + 1))) (Fin n → ℤ) (Fin n → ℤ))
      (s : Fin (n * (n + 1))), P = TauCeti.DynkinType.typeASimplyConnectedRootDatum n →
      s = TauCeti.DynkinType.typeASimpleIndex n i →
      P.affineCoreflection s c x k = P.coreflection s x k + (if k = i then c else 0) := by
    rintro P s rfl rfl
    rw [RootPairing.affineCoreflection_apply, Pi.add_apply, Pi.smul_apply,
      TauCeti.DynkinType.coroot_typeASimpleIndex, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero]
  exact h _ _ (TauCeti.DynkinType.simplyConnectedRootDatum_A n ht) (simpleIndex_A_eq ht i)

/-- At `μ = 0`, `AffineWeyl.reflA n 0 i.castSucc` on `chevalleyWeightToAffineVec D w` agrees on
all finite coordinates `j.castSucc` with `RootPairing.coreflection` on
`(TauCeti.DynkinType.A n).simplyConnectedRootDatum ht`. -/
theorem chevalleyWeightToAffineVec_reflA_zero_eq_coreflection {n : ℕ}
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) (i j : Fin n) :
    AffineWeyl.reflA n 0 i.castSucc (chevalleyWeightToAffineVec D w) j.castSucc =
      (((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).coreflection
        ((TauCeti.DynkinType.A n).simpleIndex ht i) (D.weight w) j : ℝ) := by
  rw [coreflection_sc_A_apply ht i (D.weight w) j]
  by_cases hji : j = i
  · subst hji
    rw [AffineWeyl.reflA_apply_self, ← affineCartanPairingA_apply,
      chevalleyWeightToAffineVec_affineCartanPairingA_castSucc,
      chevalleyWeightToAffineVec_apply_castSucc]
    simp; ring
  · have hne : j.castSucc ≠ i.castSucc := fun h ↦ hji (Fin.castSucc_injective _ h)
    rw [AffineWeyl.reflA_apply_ne n 0 hne, chevalleyWeightToAffineVec_apply_castSucc]
    simp [hji]

/-- Full vector identity between `AffineWeyl.reflA n 0 i.castSucc (chevalleyWeightToAffineVec D w)`
and the `Fin.snoc`-embedded `RootPairing.coreflection`. -/
theorem chevalleyWeightToAffineVec_reflA_zero_eq_snoc_coreflection {n : ℕ}
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) (i : Fin n) :
    AffineWeyl.reflA n 0 i.castSucc (chevalleyWeightToAffineVec D w) =
      Fin.snoc
        (fun j ↦ (((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).coreflection
          ((TauCeti.DynkinType.A n).simpleIndex ht i) (D.weight w) j : ℝ)) 0 := by
  ext t
  refine Fin.lastCases ?_ (fun j ↦ ?_) t
  · erw [Fin.snoc_last]; exact chevalleyWeightToAffineVec_reflA_castSucc_last D w i 0
  · erw [Fin.snoc_castSucc]; exact chevalleyWeightToAffineVec_reflA_zero_eq_coreflection D w i j

/-- Bridge between `AffineWeyl.reflA n μ i.castSucc` (when `2 * μ i.castSucc = (c : ℝ)`) and
`RootPairing.affineCoreflection` on `(TauCeti.DynkinType.A n).simplyConnectedRootDatum ht`. -/
theorem chevalleyWeightToAffineVec_reflA_eq_affineCoreflection {n : ℕ}
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) (i j : Fin n) (c : ℤ) (μ : Fin (n + 1) → ℝ)
    (hμ : 2 * μ i.castSucc = (c : ℝ)) :
    AffineWeyl.reflA n μ i.castSucc (chevalleyWeightToAffineVec D w) j.castSucc =
      (((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).affineCoreflection
        ((TauCeti.DynkinType.A n).simpleIndex ht i) c (D.weight w) j : ℝ) := by
  rw [affineCoreflection_sc_A_apply ht i c (D.weight w) j]
  push_cast
  rw [← chevalleyWeightToAffineVec_reflA_zero_eq_coreflection D w i j]
  by_cases hji : j = i
  · subst hji
    rw [AffineWeyl.reflA_apply_self, AffineWeyl.reflA_apply_self, hμ]
    simp; ring
  · have hne : j.castSucc ≠ i.castSucc := fun h ↦ hji (Fin.castSucc_injective _ h)
    rw [AffineWeyl.reflA_apply_ne n μ hne, AffineWeyl.reflA_apply_ne n 0 hne]
    simp [hji]

/-- On `((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht)`, `coreflection` shifts any
Chevalley weight by an element of `P.corootSpan ℤ`, `affineCoreflection` lies in
`P.affineWeylGroup`, and dominant weights pair nonnegatively with every positive root. -/
theorem chevalleyWeightToAffineVec_coreflection_sub_mem_corootSpan {n : ℕ}
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) (i : Fin n) (c : ℤ) :
    let P := (TauCeti.DynkinType.A n).simplyConnectedRootDatum ht
    let s := (TauCeti.DynkinType.A n).simpleIndex ht i
    P.coreflection s (D.weight w) - D.weight w ∈ P.corootSpan ℤ ∧
      P.affineCoreflection s c ∈ P.affineWeylGroup ∧
      ((∀ k : Fin n, 0 ≤ D.weight w k) →
        ∀ j ∈ TauCeti.posRoots P ((TauCeti.DynkinType.A n).simplyConnectedBase ht),
          0 ≤ P.coroot' j (D.weight w)) := by
  intro P s
  let _ : P.IsReduced := TauCeti.DynkinType.isReduced_simplyConnectedRootDatum (.A n) ht
  have hcw : D.weight w ∈ P.coweightLattice :=
    (RootPairing.mem_coweightLattice (P := P)).mpr fun k ↦ ⟨P.root' k (D.weight w), rfl⟩
  refine ⟨P.sub_mem_corootSpan_of_mem_closure_range_coreflection
      (Subgroup.subset_closure ⟨s, rfl⟩) hcw,
    P.affineCoreflection_mem_affineWeylGroup s c, fun hnn j hj ↦ ?_⟩
  have hdom : D.weight w ∈
      RootPairing.dominantChamber P ((TauCeti.DynkinType.A n).simplyConnectedBase ht) := by
    rw [RootPairing.mem_dominantChamber]
    intro k hk
    have hk_lt : (k : ℕ) < n :=
      (TauCeti.DynkinType.mem_support_simplyConnectedBase (.A n) ht).mp hk
    have hk_eq : k = (TauCeti.DynkinType.A n).simpleIndex ht ⟨(k : ℕ), hk_lt⟩ :=
      Fin.ext (TauCeti.DynkinType.simpleIndex_val (.A n) ht ⟨(k : ℕ), hk_lt⟩).symm
    rw [hk_eq, TauCeti.DynkinType.coroot'_simpleIndex_apply]
    exact hnn ⟨(k : ℕ), hk_lt⟩
  exact RootPairing.coroot'_nonneg_of_mem_posRoots P _ hdom hj

/-- Compatibility of `(TauCeti.DynkinType.A n).simplyConnectedRootDatum ht` simple Weyl
generators with adjacent transpositions `Equiv.swap i.castSucc i.succ`, order `(n + 1)!`,
and adjacent transposition action formula. -/
theorem typeAAffineWeyl_coreflection_weylGroup_swap_compat {n : ℕ}
    {ht : (TauCeti.DynkinType.A n).Valid} :
    (∃ e : ((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).weylGroup ≃*
          Equiv.Perm (Fin (n + 1)),
        ∀ i : Fin n,
          e (RootPairing.weylGroup.ofIdx _ ((TauCeti.DynkinType.A n).simpleIndex ht i)) =
            Equiv.swap i.castSucc i.succ) ∧
      Nat.card ((TauCeti.DynkinType.A n).rationalRootSystem ht).weylGroup =
        Nat.factorial (n + 1) ∧
      (∀ (i : Fin n) (y : Fin (n + 1) → ℝ) (k : Fin (n + 1)),
        y (Equiv.swap i.castSucc i.succ k) =
          y k - ((if k = i.castSucc then (1 : ℤ) else 0) -
            (if k = i.succ then 1 else 0)) • (y i.castSucc - y i.succ)) := by
  have hn : 1 ≤ n := TauCeti.DynkinType.valid_A.mp ht
  have hex : ∀ (P : RootDatum (Fin (n * (n + 1))) (Fin n → ℤ) (Fin n → ℤ))
      (s : Fin n → Fin (n * (n + 1))), P = TauCeti.DynkinType.typeASimplyConnectedRootDatum n →
      (∀ i, s i = TauCeti.DynkinType.typeASimpleIndex n i) →
      ∃ e : P.weylGroup ≃* Equiv.Perm (Fin (n + 1)),
        ∀ i, e (RootPairing.weylGroup.ofIdx P (s i)) = Equiv.swap i.castSucc i.succ := by
    rintro P s rfl hs
    exact ⟨TauCeti.DynkinType.typeAWeylGroupEquiv n, fun i ↦ by
      rw [hs i, TauCeti.DynkinType.typeAWeylGroupEquiv_ofIdx_typeASimpleIndex]⟩
  have hcard : Nat.card ((TauCeti.DynkinType.A n).rationalRootSystem ht).weylGroup =
      Nat.factorial (n + 1) := by
    rw [Nat.card_congr (TauCeti.DynkinType.typeARationalWeylGroupEquiv n hn).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  exact ⟨hex _ _ (TauCeti.DynkinType.simplyConnectedRootDatum_A n ht) (simpleIndex_A_eq ht),
    hcard, fun i y k ↦ TauCeti.apply_swap_eq y i.castSucc i.succ k⟩

/-- Inverse-Cartan transport on any vector `σ : Fin (n + 1) → ℝ` with `σ (Fin.last n) = 0`:
left multiplication by `AlgebraicGeometry.invCartanA n` recovers `σ i.castSucc`. -/
theorem typeAAffineWeyl_invCartanA_transport {n : ℕ} (σ : Fin (n + 1) → ℝ)
    (hlast : σ (Fin.last n) = 0) (i : Fin n) :
    ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) * affineCartanPairingA n j.castSucc σ =
      σ i.castSucc := by
  have hpair (j : Fin n) : affineCartanPairingA n j.castSucc σ =
      ∑ k : Fin n, (AlgebraicGeometry.cartanMatrixA n j k : ℝ) * σ k.castSucc := by
    rw [affineCartanPairingA_apply, Fin.sum_univ_castSucc, hlast, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [affineCartanA_castSucc_castSucc_eq_cartanMatrix, AlgebraicGeometry.cartanMatrixA_apply]
      simp [CartanMatrix.A]
  simp_rw [hpair, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol (k : Fin n) :
      ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) *
          ((AlgebraicGeometry.cartanMatrixA n j k : ℝ) * σ k.castSucc) =
        (if i = k then (1 : ℝ) else 0) * σ k.castSucc := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    have hQ := congrFun₂ (AlgebraicGeometry.invCartanA_mul_cartanMatrixA n) i k
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hQ
    have hR := congrArg (Rat.cast : ℚ → ℝ) hQ
    push_cast at hR; simpa [apply_ite (Rat.cast : ℚ → ℝ)] using hR
  simp only [hcol, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Inverse-Cartan weight recovery from `chevalleyWeightToAffineVec D w` via
`affineCartanPairingA`. -/
theorem chevalleyWeightToAffineVec_invCartanA_recover {n : ℕ}
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) (i : Fin n) :
    ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) *
        affineCartanPairingA n j.castSucc (chevalleyWeightToAffineVec D w) =
      (D.weight w i : ℝ) := by
  rw [typeAAffineWeyl_invCartanA_transport _ (chevalleyWeightToAffineVec_apply_last D w) i,
    chevalleyWeightToAffineVec_apply_castSucc]

/-- Inverse-Cartan weight transport after applying a simple reflection
`AffineWeyl.reflA n μ m.castSucc` to `chevalleyWeightToAffineVec D w`. -/
theorem typeAAffineWeyl_invCartanA_reflA_transport {n : ℕ}
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) (m i : Fin n) (μ : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) *
        affineCartanPairingA n j.castSucc
          (AffineWeyl.reflA n μ m.castSucc (chevalleyWeightToAffineVec D w)) =
      AffineWeyl.reflA n μ m.castSucc (chevalleyWeightToAffineVec D w) i.castSucc :=
  typeAAffineWeyl_invCartanA_transport _
    (chevalleyWeightToAffineVec_reflA_castSucc_last D w m μ) i

/-- General `2 ≤ n` inverse-Cartan transport recovering `v i.castSucc - v (Fin.last n)` from
`affineCartanPairingA`. -/
theorem typeAAffineWeyl_invCartanA_pairing_sub_last {n : ℕ} (hn : 2 ≤ n)
    (v : Fin (n + 1) → ℝ) (i : Fin n) :
    ∑ j : Fin n, (AlgebraicGeometry.invCartanA n i j : ℝ) *
        affineCartanPairingA n j.castSucc v =
      v i.castSucc - v (Fin.last n) := by
  simpa only [affineCartanPairingA_apply] using
    AffineWeyl.sum_invCartanA_mul_affineCartanA_mulVec hn v i

/-- Any zero-extended vector `σ` with nonnegative finite-node `affineCartanPairingA` values and
at least one strictly positive pairing satisfies `0 < σ i.castSucc`. -/
theorem typeAAffineWeyl_dominant_pos_of_nonneg_pairing {n : ℕ} (σ : Fin (n + 1) → ℝ)
    (hlast : σ (Fin.last n) = 0) (hnn : ∀ j : Fin n, 0 ≤ affineCartanPairingA n j.castSucc σ)
    (hpos : ∃ j : Fin n, 0 < affineCartanPairingA n j.castSucc σ) (i : Fin n) :
    0 < σ i.castSucc := by
  let y : Fin n → ℝ := fun j ↦ affineCartanPairingA n j.castSucc σ
  have hy_ne : y ≠ 0 := by
    rcases hpos with ⟨j₀, hj₀⟩
    intro h0; have := congrFun h0 j₀; dsimp only [y, Pi.zero_apply] at this; linarith
  have hmul := Matrix.mulVec_pos
    (fun a b : Fin n ↦ Rat.cast_pos.mpr (AlgebraicGeometry.invCartanA_pos n a b))
    (fun j ↦ hnn j) hy_ne i
  rw [← typeAAffineWeyl_invCartanA_transport σ hlast i]
  simpa only [Matrix.mulVec, dotProduct, y] using hmul

/-- For `2 ≤ n`, `affineCartanPairingA` at the affine node `Fin.last n` on
`chevalleyWeightToAffineVec D w` is the negated highest-root evaluation
`-(D.weight w 0 + D.weight w (n - 1))`. -/
theorem chevalleyWeightToAffineVec_affineCartanPairingA_last {n : ℕ} (hn : 2 ≤ n)
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) :
    affineCartanPairingA n (Fin.last n) (chevalleyWeightToAffineVec D w) =
      -((D.weight w ⟨0, by rw [TauCeti.DynkinType.rank_A]; omega⟩ : ℝ) +
        (D.weight w ⟨n - 1, by rw [TauCeti.DynkinType.rank_A]; omega⟩ : ℝ)) := by
  rw [affineCartanPairingA_apply, AffineWeyl.affineCartanA_mulVec_apply hn,
    chevalleyWeightToAffineVec_apply_last]
  have hprev : AffineWeyl.cycPrev n (Fin.last n) = (⟨n - 1, by omega⟩ : Fin n).castSucc := by
    ext
    simp only [AffineWeyl.val_cycPrev, Fin.val_last, Fin.val_castSucc]
    rw [show n + n = (n - 1) + (n + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hnext : AffineWeyl.cycNext n (Fin.last n) = (⟨0, by omega⟩ : Fin n).castSucc := by
    ext; simp only [AffineWeyl.val_cycNext, Fin.val_last, Fin.val_castSucc, Nat.mod_self]
  rw [hprev, hnext, chevalleyWeightToAffineVec_apply_castSucc,
    chevalleyWeightToAffineVec_apply_castSucc]
  have h0 : D.weight w (⟨0, by omega⟩ : Fin n) =
      D.weight w ⟨0, by rw [TauCeti.DynkinType.rank_A]; omega⟩ := rfl
  have hn1 : D.weight w (⟨n - 1, by omega⟩ : Fin n) =
      D.weight w ⟨n - 1, by rw [TauCeti.DynkinType.rank_A]; omega⟩ := rfl
  rw [h0, hn1]; ring

/-- For `2 ≤ n`, `chevalleyWeightToAffineVec D w` is fixed by `AffineWeyl.reflA n μ (Fin.last n)`
if and only if the highest-root pairing `D.weight w 0 + D.weight w (n - 1)` equals
`-2 * μ (Fin.last n)`. -/
theorem chevalleyWeightToAffineVec_reflA_last_fixed_iff {n : ℕ} (hn : 2 ≤ n)
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) (μ : Fin (n + 1) → ℝ) :
    AffineWeyl.reflA n μ (Fin.last n) (chevalleyWeightToAffineVec D w) =
        chevalleyWeightToAffineVec D w ↔
      (D.weight w ⟨0, by rw [TauCeti.DynkinType.rank_A]; omega⟩ : ℝ) +
        (D.weight w ⟨n - 1, by rw [TauCeti.DynkinType.rank_A]; omega⟩ : ℝ) =
        -2 * μ (Fin.last n) := by
  rw [affineCartanPairingA_reflA_eq_self_iff,
    chevalleyWeightToAffineVec_affineCartanPairingA_last hn D w]
  constructor <;> intro h <;> linarith

/-- Evaluation at `Fin.last n` of `AffineWeyl.reflA n μ (Fin.last n)` applied to
`chevalleyWeightToAffineVec D w` for `2 ≤ n`. -/
theorem chevalleyWeightToAffineVec_reflA_last_apply_last {n : ℕ} (hn : 2 ≤ n)
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) (μ : Fin (n + 1) → ℝ) :
    AffineWeyl.reflA n μ (Fin.last n) (chevalleyWeightToAffineVec D w) (Fin.last n) =
      2 * μ (Fin.last n) +
        (D.weight w ⟨0, by rw [TauCeti.DynkinType.rank_A]; omega⟩ : ℝ) +
        (D.weight w ⟨n - 1, by rw [TauCeti.DynkinType.rank_A]; omega⟩ : ℝ) := by
  rw [AffineWeyl.reflA_apply_self, ← affineCartanPairingA_apply,
    chevalleyWeightToAffineVec_affineCartanPairingA_last hn D w,
    chevalleyWeightToAffineVec_apply_last]
  ring

private lemma sum_cartanMatrix_A_col {n : ℕ} (hn : 2 ≤ n) (t : Fin n) :
    ∑ k : Fin n, CartanMatrix.A n k t =
      (if t.val = 0 then (1 : ℤ) else 0) + (if t.val = n - 1 then 1 else 0) := by
  have ht_lt := t.isLt
  have hpt (k : Fin n) : CartanMatrix.A n k t =
      (if k = t then (2 : ℤ) else 0) - (if k.val + 1 = t.val then (1 : ℤ) else 0) -
        (if t.val + 1 = k.val then (1 : ℤ) else 0) := by
    simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]; split_ifs <;> omega
  simp_rw [hpt, Finset.sum_sub_distrib]
  have h1 : ∑ k : Fin n, (if k.val + 1 = t.val then (1 : ℤ) else 0) =
      if 0 < t.val then 1 else 0 := by
    by_cases ht0 : 0 < t.val
    · simp only [ht0, ↓reduceIte]
      exact (Finset.sum_eq_single ⟨t.val - 1, by omega⟩
        (fun k _ hk ↦ ite_eq_right_iff.mpr fun hv ↦ absurd (Fin.ext (by dsimp; omega)) hk)
        fun hm ↦ (hm (Finset.mem_univ _)).elim).trans
        (by simp [show t.val - 1 + 1 = t.val by omega])
    · simp only [ht0, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr (fun _ ↦ by omega)
  have h2 : ∑ k : Fin n, (if t.val + 1 = k.val then (1 : ℤ) else 0) =
      if t.val + 1 < n then 1 else 0 := by
    by_cases htn : t.val + 1 < n
    · simp only [htn, ↓reduceIte]
      exact (Finset.sum_eq_single ⟨t.val + 1, htn⟩
        (fun k _ hk ↦ ite_eq_right_iff.mpr fun hv ↦ absurd (Fin.ext (by dsimp; omega)) hk)
        fun hm ↦ (hm (Finset.mem_univ _)).elim).trans (by simp)
    · simp only [htn, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr (fun _ ↦ by have := k.isLt; omega)
  rw [show ∑ k : Fin n, (if k = t then (2 : ℤ) else 0) = 2 by simp, h1, h2]
  by_cases ht0 : t.val = 0 <;> by_cases htn : t.val = n - 1 <;>
    simp [ht0, htn] <;> split_ifs <;> omega

private lemma dot_indicator_endpoints {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℤ) :
    (fun k : Fin n ↦ (if k.val = 0 then (1 : ℤ) else 0) +
        (if k.val = n - 1 then 1 else 0)) ⬝ᵥ x =
      x ⟨0, by omega⟩ + x ⟨n - 1, by omega⟩ := by
  simp only [dotProduct, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib]
  have ha : ∑ y : Fin n, (if y.val = 0 then x y else 0) = x ⟨0, by omega⟩ :=
    (Finset.sum_eq_single ⟨0, by omega⟩
      (fun y _ hy ↦ ite_eq_right_iff.mpr (fun hv ↦ absurd (Fin.ext hv) hy))
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)).trans (by simp)
  have hb : ∑ y : Fin n, (if y.val = n - 1 then x y else 0) = x ⟨n - 1, by omega⟩ :=
    (Finset.sum_eq_single ⟨n - 1, by omega⟩
      (fun y _ hy ↦ ite_eq_right_iff.mpr (fun hv ↦ absurd (Fin.ext hv) hy))
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)).trans (by simp)
  rw [ha, hb]

/-- For `2 ≤ n`, `affineCartanPairingA n (Fin.last n) (chevalleyWeightToAffineVec D w)` equals the
negated pairing against the sum of all simple roots of
`(TauCeti.DynkinType.A n).simplyConnectedRootDatum ht`. -/
theorem chevalleyWeightToAffineVec_pairing_last_eq_neg_sum_simpleRoots {n : ℕ} (hn : 2 ≤ n)
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) :
    affineCartanPairingA n (Fin.last n) (chevalleyWeightToAffineVec D w) =
      -(((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).toLinearMap
        (∑ k : Fin n, ((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).root
          ((TauCeti.DynkinType.A n).simpleIndex ht k)) (D.weight w) : ℝ) := by
  have hgen : ∀ (P : RootDatum (Fin (n * (n + 1))) (Fin n → ℤ) (Fin n → ℤ))
      (s : Fin n → Fin (n * (n + 1))) (x : Fin n → ℤ),
      P = TauCeti.DynkinType.typeASimplyConnectedRootDatum n →
      (∀ k, s k = TauCeti.DynkinType.typeASimpleIndex n k) →
      P.toLinearMap (∑ k : Fin n, P.root (s k)) x =
        x ⟨0, by omega⟩ + x ⟨n - 1, by omega⟩ := by
    rintro P s x rfl hs
    rw [TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum]
    have hvec : (∑ k : Fin n, (TauCeti.DynkinType.typeASimplyConnectedRootDatum n).root (s k)) =
        fun t : Fin n ↦ (if t.val = 0 then (1 : ℤ) else 0) +
          (if t.val = n - 1 then 1 else 0) := by
      ext t; simp [Finset.sum_apply, hs, TauCeti.DynkinType.root_typeASimpleIndex,
        sum_cartanMatrix_A_col hn]
    rw [hvec]; exact dot_indicator_endpoints hn x
  have hsum :
      ((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).toLinearMap
          (∑ k : Fin n, ((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).root
            ((TauCeti.DynkinType.A n).simpleIndex ht k)) (D.weight w) =
        D.weight w ⟨0, by rw [TauCeti.DynkinType.rank_A]; omega⟩ +
          D.weight w ⟨n - 1, by rw [TauCeti.DynkinType.rank_A]; omega⟩ :=
    hgen _ _ (D.weight w) (TauCeti.DynkinType.simplyConnectedRootDatum_A n ht)
      (simpleIndex_A_eq ht)
  rw [chevalleyWeightToAffineVec_affineCartanPairingA_last hn D w, hsum]
  push_cast; ring

/-- Identification of `affineCartanPairingA n (Fin.last n)` with the negated pairing of the
highest-root index `typeAIndexEquiv n ⟨(0, Fin.last n), _⟩`, distinctness from all simple root
indices, and maximal `Fin n × Fin (n + 1)` difference-first index coordinates. -/
theorem chevalleyWeightToAffineVec_pairing_last_eq_neg_highestRoot {n : ℕ} (hn : 2 ≤ n)
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) :
    let p : TauCeti.DynkinType.TypeAIndex n :=
      ⟨(0, Fin.last n), by simp [Fin.ext_iff]; omega⟩
    affineCartanPairingA n (Fin.last n) (chevalleyWeightToAffineVec D w) =
      -(((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).root'
        (TauCeti.DynkinType.typeAIndexEquiv n p) (D.weight w) : ℝ) ∧
      (∀ i : Fin n, TauCeti.DynkinType.typeAIndexEquiv n p ≠
        (TauCeti.DynkinType.A n).simpleIndex ht i) ∧
      (∃ e : TauCeti.DynkinType.TypeAIndex n ≃ Fin n × Fin (n + 1),
        (e p).1.val = n - 1 ∧ (e p).2 = 0) := by
  intro p
  have hgen : ∀ (P : RootDatum (Fin (n * (n + 1))) (Fin n → ℤ) (Fin n → ℤ))
      (q : TauCeti.DynkinType.TypeAIndex n) (x : Fin n → ℤ),
      P = TauCeti.DynkinType.typeASimplyConnectedRootDatum n →
      q = ⟨(0, Fin.last n), by simp [Fin.ext_iff]; omega⟩ →
      P.root' (TauCeti.DynkinType.typeAIndexEquiv n q) x =
        x ⟨0, by omega⟩ + x ⟨n - 1, by omega⟩ := by
    rintro P q x rfl rfl
    rw [RootPairing.root', TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum]
    have hvec : (TauCeti.DynkinType.typeASimplyConnectedRootDatum n).root
          (TauCeti.DynkinType.typeAIndexEquiv n
            ⟨(0, Fin.last n), by simp [Fin.ext_iff]; omega⟩) =
        fun k : Fin n ↦ (if k.val = 0 then (1 : ℤ) else 0) +
          (if k.val = n - 1 then 1 else 0) := by
      ext k
      rw [TauCeti.DynkinType.root_typeAIndexEquiv]
      have hk := k.isLt
      have h1 : ((0 : Fin (n + 1)) = k.castSucc) ↔ k.val = 0 := by
        simp [Fin.ext_iff, eq_comm]
      have h2 : ¬ ((0 : Fin (n + 1)) = k.succ) := by simp [Fin.ext_iff]
      have h3 : ¬ (Fin.last n = k.castSucc) := by simp [Fin.ext_iff]; omega
      have h4 : (Fin.last n = k.succ) ↔ k.val = n - 1 := by simp [Fin.ext_iff]; omega
      by_cases hk0 : k.val = 0 <;> by_cases hkn : k.val = n - 1 <;>
        simp [h1, h2, h3, h4, hk0, hkn]
    rw [hvec]; exact dot_indicator_endpoints hn x
  have hp_root :
      ((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).root'
          (TauCeti.DynkinType.typeAIndexEquiv n p) (D.weight w) =
        D.weight w ⟨0, by rw [TauCeti.DynkinType.rank_A]; omega⟩ +
          D.weight w ⟨n - 1, by rw [TauCeti.DynkinType.rank_A]; omega⟩ :=
    hgen _ p (D.weight w) (TauCeti.DynkinType.simplyConnectedRootDatum_A n ht) rfl
  have hne : ∀ i : Fin n, TauCeti.DynkinType.typeAIndexEquiv n p ≠
      (TauCeti.DynkinType.A n).simpleIndex ht i := by
    intro i heq
    rw [simpleIndex_A_eq ht i] at heq
    have hsym := congrArg (TauCeti.DynkinType.typeAIndexEquiv n).symm heq
    rw [Equiv.symm_apply_apply, TauCeti.DynkinType.typeAIndexEquiv_symm_typeASimpleIndex] at hsym
    have h1 := congrArg (fun q : TauCeti.DynkinType.TypeAIndex n ↦ q.val.1.val) hsym
    have h2 := congrArg (fun q : TauCeti.DynkinType.TypeAIndex n ↦ q.val.2.val) hsym
    dsimp [p] at h1 h2; omega
  have hex : ∃ e : TauCeti.DynkinType.TypeAIndex n ≃ Fin n × Fin (n + 1),
      (e p).1.val = n - 1 ∧ (e p).2 = 0 :=
    ⟨TauCeti.finDistinctPairsEquiv (n + 1),
      by rw [TauCeti.finDistinctPairsEquiv_apply_fst_val]; simp [p],
      TauCeti.finDistinctPairsEquiv_apply_snd p⟩
  refine ⟨?_, hne, hex⟩
  rw [chevalleyWeightToAffineVec_affineCartanPairingA_last hn D w, hp_root]
  push_cast; ring

private lemma rational_root'_simpleIndex_A {n : ℕ} (ht : (TauCeti.DynkinType.A n).Valid)
    (i : Fin n) (y : Fin n → ℚ) :
    ((TauCeti.DynkinType.A n).rationalRootSystem ht).root'
        ((TauCeti.DynkinType.A n).simpleIndex ht i) y =
      ∑ k : Fin n, (CartanMatrix.A n i k : ℚ) * y k := by
  have h : ∀ (i' : Fin (TauCeti.DynkinType.A n).rank) (y' : Fin (TauCeti.DynkinType.A n).rank → ℚ),
      ((TauCeti.DynkinType.A n).rationalRootSystem ht).root'
          ((TauCeti.DynkinType.A n).simpleIndex ht i') y' =
        ∑ k : Fin (TauCeti.DynkinType.A n).rank,
          ((TauCeti.DynkinType.A n).cartanMatrix i' k : ℚ) * y' k := fun i' y' ↦ by
    change (((TauCeti.DynkinType.A n).rationalRootSystem ht).toLinearMap
        (((TauCeti.DynkinType.A n).rationalRootSystem ht).root
          ((TauCeti.DynkinType.A n).simpleIndex ht i'))) y' = _
    rw [TauCeti.DynkinType.toLinearMap_rationalRootSystem, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [TauCeti.DynkinType.root_rationalRootSystem, TauCeti.DynkinType.root_simpleIndex]
  have hEntry (k : Fin (TauCeti.DynkinType.A n).rank) :
      (TauCeti.DynkinType.A n).cartanMatrix i k = CartanMatrix.A n i k :=
    congrFun₂ (TauCeti.DynkinType.cartanMatrix_A n) i k
  have hi := h i y
  simp_rw [hEntry] at hi
  exact hi

/-- Rational alcove transport for `DynkinType.A n`: every `x : Fin n → ℚ` is transported by some
element `f` of `((TauCeti.DynkinType.A n).rationalRootSystem ht).affineWeylGroup` to a vector
with nonnegative finite `affineCartanPairingA` values, and every root pairing of `f x` is at
most `1` (while all Weyl-orbit roots reach a simple root). -/
theorem typeAAffineWeyl_exists_affineWeylGroup_nonneg_pairings {n : ℕ}
    (ht : (TauCeti.DynkinType.A n).Valid) (x : Fin n → ℚ) :
    let P := (TauCeti.DynkinType.A n).rationalRootSystem ht
    let b := (TauCeti.DynkinType.A n).rationalBase ht
    ∃ f ∈ P.affineWeylGroup,
      (∀ i : Fin n, 0 ≤ affineCartanPairingA n i.castSucc
        (Fin.snoc (fun k ↦ (f x k : ℝ)) 0)) ∧
      (∀ j : Fin (TauCeti.DynkinType.A n).numRoots, P.root' j (f x) ≤ 1) ∧
      (∀ j : Fin (TauCeti.DynkinType.A n).numRoots,
        ∃ i ∈ b.support, ∃ u : P.weylGroup, P.weylGroupToPerm u i = j) := by
  intro P b
  have hne : Nonempty (Fin (TauCeti.DynkinType.A n).numRoots) :=
    ⟨⟨0, Nat.lt_of_lt_of_le (TauCeti.DynkinType.rank_pos ht)
      (TauCeti.DynkinType.rank_le_numRoots ht)⟩⟩
  obtain ⟨f, hf, hmem⟩ :=
    RootPairing.exists_mem_affineWeylGroup_apply_mem_closedFundamentalAlcove (P := P) (b := b) x
  have hmem' := (RootPairing.mem_closedFundamentalAlcove (P := P) (b := b)).mp hmem
  have haff0 : 0 ≤ b.affineSimpleRoot none (f x) :=
    (RootPairing.mem_closedFundamentalAlcove_iff_forall_affineSimpleRoot_nonneg
      (P := P) (b := b)).mp hmem none
  have hhighest : P.root' b.highestRoot (f x) ≤ 1 := by
    rw [b.affineSimpleRoot_none (f x)] at haff0; linarith
  have hpair (i : Fin n) : 0 ≤ affineCartanPairingA n i.castSucc
      (Fin.snoc (fun k ↦ (f x k : ℝ)) 0) := by
    have hi_nn := hmem'.1 _ (TauCeti.DynkinType.simpleIndex_mem_support (t := .A n) (ht := ht) i)
    have heq : affineCartanPairingA n i.castSucc (Fin.snoc (fun k ↦ (f x k : ℝ)) 0) =
        ((P.root' ((TauCeti.DynkinType.A n).simpleIndex ht i) (f x) : ℚ) : ℝ) := by
      rw [rational_root'_simpleIndex_A ht i (f x), affineCartanPairingA_apply,
        Fin.sum_univ_castSucc, Fin.snoc_last, mul_zero, add_zero]
      push_cast
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Fin.snoc_castSucc, affineCartanA_castSucc_castSucc_eq_cartanMatrix]
    rw [heq]; exact Rat.cast_nonneg.mpr hi_nn
  exact ⟨f, hf, hpair, fun j ↦ (RootPairing.root'_le_root'_highestRoot hmem'.1 j).trans hhighest,
    fun j ↦ TauCeti.exists_mem_support_weylGroupToPerm_eq b j⟩

/-! ### Section 5: `typeARootLattice` Bilinear-Form, Positivity, and Isometry Agreement -/

/-- Agreement between `affineCartanPairingA n i.castSucc (chevalleyWeightToAffineVec D w)` and
the `TauCeti.IntegralLattice.typeARootLattice n` pairing against the `i`-th simple root. -/
theorem chevalleyWeightToAffineVec_pairing_eq_typeARootLattice_simpleRoot {n : ℕ}
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w : Fin D.dim) (i : Fin n) :
    affineCartanPairingA n i.castSucc (chevalleyWeightToAffineVec D w) =
      ((TauCeti.IntegralLattice.typeARootLattice n).form
        (fun k ↦ (D.weight w k : ℚ)) (TauCeti.IntegralLattice.typeASimpleRoot n i) : ℝ) := by
  rw [chevalleyWeightToAffineVec_affineCartanPairingA_castSucc,
    TauCeti.IntegralLattice.typeARootLattice_form_simpleRoot]
  push_cast
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [(CartanMatrix.A_isSymm n).apply i k, mul_comm]

/-- Full bilinear-form agreement between `affineCartanPairingA` on zero-extended vectors and
`TauCeti.IntegralLattice.typeARootLattice n`. -/
theorem typeAAffineWeyl_pairing_eq_typeARootLattice_form (n : ℕ) (x y : Fin n → ℚ) :
    ∑ i : Fin n, (y i : ℝ) *
        affineCartanPairingA n i.castSucc (Fin.snoc (fun k ↦ (x k : ℝ)) 0) =
      ((TauCeti.IntegralLattice.typeARootLattice n).form x y : ℝ) := by
  have hpair (i : Fin n) :
      affineCartanPairingA n i.castSucc (Fin.snoc (fun k ↦ (x k : ℝ)) 0) =
        ∑ k : Fin n, (CartanMatrix.A n i k : ℝ) * (x k : ℝ) := by
    rw [affineCartanPairingA_apply, Fin.sum_univ_castSucc, Fin.snoc_last, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Fin.snoc_castSucc, affineCartanA_castSucc_castSucc_eq_cartanMatrix]
  rw [TauCeti.IntegralLattice.typeARootLattice_form_apply]; push_cast
  simp_rw [hpair, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [(CartanMatrix.A_isSymm n).apply i k]; ring

/-- For `2 ≤ n`, the cyclic-difference quadratic norm of `σ = Fin.snoc (fun k ↦ (x k : ℝ)) 0`
equals `(typeARootLattice n).norm x` and is nonnegative. -/
theorem typeAAffineWeyl_cyclic_norm_eq_typeARootLattice_norm {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → ℚ) :
    let σ : Fin (n + 1) → ℝ := Fin.snoc (fun k ↦ (x k : ℝ)) 0
    ∑ t : Fin (n + 1), (σ t - σ (AffineWeyl.cycNext n t)) ^ 2 =
        ((TauCeti.IntegralLattice.typeARootLattice n).norm x : ℝ) ∧
      0 ≤ (TauCeti.IntegralLattice.typeARootLattice n).norm x := by
  intro σ
  have hnorm_form : (TauCeti.IntegralLattice.typeARootLattice n).norm x =
      (TauCeti.IntegralLattice.typeARootLattice n).form x x :=
    TauCeti.IntegralLattice.norm_apply _ _
  have hperm_sq : ∑ i, σ (AffineWeyl.cycNext n i) ^ 2 = ∑ i, σ i ^ 2 :=
    Equiv.sum_comp (AffineWeyl.cycNextPerm n) (fun u ↦ σ u ^ 2)
  have hperm_prev : ∑ i, σ i * σ (AffineWeyl.cycPrev n i) =
      ∑ i, σ i * σ (AffineWeyl.cycNext n i) := by
    refine (?_ : _ = ∑ i, σ (AffineWeyl.cycNext n i) * σ i).trans
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    simpa [AffineWeyl.cycNextPerm_apply, AffineWeyl.cycNextPerm_symm_apply] using
      (Equiv.sum_comp (AffineWeyl.cycNextPerm n)
        (fun u ↦ σ u * σ (AffineWeyl.cycPrev n u))).symm
  have hmul : ∑ i, σ i * affineCartanPairingA n i σ =
      2 * (∑ i, σ i ^ 2) - (∑ i, σ i * σ (AffineWeyl.cycPrev n i)) -
        (∑ i, σ i * σ (AffineWeyl.cycNext n i)) := by
    simp_rw [affineCartanPairingA_apply, AffineWeyl.affineCartanA_mulVec_apply hn σ,
      show ∀ i, σ i * (2 * σ i - σ (AffineWeyl.cycPrev n i) - σ (AffineWeyl.cycNext n i)) =
        2 * σ i ^ 2 - σ i * σ (AffineWeyl.cycPrev n i) -
          σ i * σ (AffineWeyl.cycNext n i) from fun _ ↦ by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hexp : ∑ i, (σ i - σ (AffineWeyl.cycNext n i)) ^ 2 =
      (∑ i, σ i ^ 2) + (∑ i, σ (AffineWeyl.cycNext n i) ^ 2) -
        2 * ∑ i, σ i * σ (AffineWeyl.cycNext n i) := by
    simp_rw [show ∀ i, (σ i - σ (AffineWeyl.cycNext n i)) ^ 2 =
        σ i ^ 2 + σ (AffineWeyl.cycNext n i) ^ 2 -
          2 * (σ i * σ (AffineWeyl.cycNext n i)) from fun _ ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsplit : ∑ i : Fin (n + 1), σ i * affineCartanPairingA n i σ =
      ∑ i : Fin n, (x i : ℝ) * affineCartanPairingA n i.castSucc σ := by
    rw [Fin.sum_univ_castSucc, show σ (Fin.last n) = 0 from Fin.snoc_last _ _, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [show σ i.castSucc =
      (x i : ℝ) from Fin.snoc_castSucc _ _ _]
  have hnn : 0 ≤ (TauCeti.IntegralLattice.typeARootLattice n).norm x := by
    rw [hnorm_form, TauCeti.IntegralLattice.typeARootLattice_form_self_eq_dotProduct]
    exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  exact ⟨by
    rw [show ∑ t : Fin (n + 1), (σ t - σ (AffineWeyl.cycNext n t)) ^ 2 =
        ∑ i : Fin (n + 1), σ i * affineCartanPairingA n i σ by linarith,
      hsplit, typeAAffineWeyl_pairing_eq_typeARootLattice_form, hnorm_form], hnn⟩

/-- Strict positivity of the finite-part affine pairing quadratic form for nonzero vectors
`x : Fin n → ℚ`. -/
theorem typeAAffineWeyl_pairing_quad_pos_of_ne_zero {n : ℕ} (x : Fin n → ℚ) (hx : x ≠ 0) :
    0 < ∑ i : Fin n, (x i : ℝ) *
      affineCartanPairingA n i.castSucc (Fin.snoc (fun k ↦ (x k : ℝ)) 0) := by
  rw [typeAAffineWeyl_pairing_eq_typeARootLattice_form,
    TauCeti.IntegralLattice.typeARootLattice_form_apply]
  have hposQ : 0 < star x ⬝ᵥ (((CartanMatrix.A n).map (Int.cast : ℤ → ℚ)) *ᵥ x) :=
    (TauCeti.posDef_map_intCast_cartanMatrix_A n).dotProduct_mulVec_pos hx
  have hEq : star x ⬝ᵥ (((CartanMatrix.A n).map (Int.cast : ℤ → ℚ)) *ᵥ x) =
      ∑ i : Fin n, ∑ j : Fin n, x i * ((CartanMatrix.A n i j : ℤ) : ℚ) * x j := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact_mod_cast hEq ▸ hposQ

private lemma rootLattice_A_form_corefl_aux (n : ℕ) (x y : Fin n → ℤ) (i : Fin n) :
    let x' : Fin n → ℤ := fun k ↦ x k - if k = i then ∑ t : Fin n, CartanMatrix.A n i t * x t else 0
    let y' : Fin n → ℤ := fun k ↦ y k - if k = i then ∑ t : Fin n, CartanMatrix.A n i t * y t else 0
    (TauCeti.IntegralLattice.typeARootLattice n).form
        (fun k ↦ (x' k : ℚ)) (fun k ↦ (y' k : ℚ)) =
      (TauCeti.IntegralLattice.typeARootLattice n).form
        (fun k ↦ (x k : ℚ)) (fun k ↦ (y k : ℚ)) := by
  intro x' y'
  have hL (u w : Fin n → ℤ) : (TauCeti.IntegralLattice.typeARootLattice n).form
        (fun k ↦ (u k : ℚ)) (fun k ↦ (w k : ℚ)) = (((u ᵥ* CartanMatrix.A n) ⬝ᵥ w : ℤ) : ℚ) := by
    have hform : ∀ L : TauCeti.IntegralLattice (Fin n → ℚ),
        L = (TauCeti.DynkinType.A n).rootLattice (TauCeti.DynkinType.isSimplyLaced_A n) →
        L.form (fun k ↦ (u k : ℚ)) (fun k ↦ (w k : ℚ)) =
          (((u ᵥ* (TauCeti.DynkinType.A n).cartanMatrix) ⬝ᵥ w : ℤ) : ℚ) := by
      rintro L rfl; exact TauCeti.DynkinType.form_rootLattice_intCast (.A n) _ u w
    exact (hform _ (TauCeti.DynkinType.rootLattice_A n _).symm).trans
      (congrArg Int.cast (congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ (u ᵥ* M) ⬝ᵥ w)
        (TauCeti.DynkinType.cartanMatrix_A n)))
  rw [hL x' y', hL x y]
  congr 1
  let a₁ : ℤ := ∑ t : Fin n, CartanMatrix.A n i t * x t
  let a₂ : ℤ := ∑ t : Fin n, CartanMatrix.A n i t * y t
  have hx' : x' = x - Pi.single i a₁ := by ext k; by_cases hk : k = i <;> simp [x', a₁, hk]
  have hy' : y' = y - Pi.single i a₂ := by ext k; by_cases hk : k = i <;> simp [y', a₂, hk]
  have h1 : (Pi.single i a₁ ᵥ* CartanMatrix.A n) ⬝ᵥ y = a₁ * a₂ := by
    simp only [dotProduct, Matrix.vecMul, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, a₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have h2 : (x ᵥ* CartanMatrix.A n) ⬝ᵥ Pi.single i a₂ = a₁ * a₂ := by
    simp only [dotProduct, Matrix.vecMul, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, a₁, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [(CartanMatrix.A_isSymm n).apply i t]; ring
  have h3 : (Pi.single i a₁ ᵥ* CartanMatrix.A n) ⬝ᵥ Pi.single i a₂ = 2 * (a₁ * a₂) := by
    have hdiag : CartanMatrix.A n i i = 2 := by simp [CartanMatrix.A]
    simp only [dotProduct, Matrix.vecMul, Pi.single_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hdiag]
    ring
  rw [hx', hy', Matrix.sub_vecMul, dotProduct_sub, sub_dotProduct, sub_dotProduct, h1, h2, h3]
  ring

/-- Invariance of `(typeARootLattice n).form` on integer weights under `RootPairing.coreflection`
at any simple index of `(TauCeti.DynkinType.A n).simplyConnectedRootDatum ht`. -/
theorem chevalleyWeightToAffineVec_typeARootLattice_form_coreflection {n : ℕ}
    {ht : (TauCeti.DynkinType.A n).Valid} (D : TauCeti.DynkinType.ChevalleyDatum (.A n) ht)
    (w₁ w₂ : Fin D.dim) (i : Fin n) :
    let P := (TauCeti.DynkinType.A n).simplyConnectedRootDatum ht
    let s := (TauCeti.DynkinType.A n).simpleIndex ht i
    (TauCeti.IntegralLattice.typeARootLattice n).form
        (fun k ↦ (P.coreflection s (D.weight w₁) k : ℚ))
        (fun k ↦ (P.coreflection s (D.weight w₂) k : ℚ)) =
      (TauCeti.IntegralLattice.typeARootLattice n).form
        (fun k ↦ (D.weight w₁ k : ℚ)) (fun k ↦ (D.weight w₂ k : ℚ)) := by
  intro P s
  have hpt (w : Fin D.dim) : (fun k : Fin n ↦ (P.coreflection s (D.weight w) k : ℚ)) =
      (fun k : Fin n ↦ ((D.weight w k -
        if k = i then ∑ t : Fin n, CartanMatrix.A n i t * D.weight w t else 0 : ℤ) : ℚ)) :=
    funext fun k ↦ congrArg Int.cast (coreflection_sc_A_apply ht i (D.weight w) k)
  rw [hpt w₁, hpt w₂]
  exact rootLattice_A_form_corefl_aux n (D.weight w₁) (D.weight w₂) i

/-! ### Section 6: Non-Degenerate Positive and Negative Witnesses on `DynkinType.A 2` -/

private lemma exists_scChevalleyWeight_single {n : ℕ} (ht : (TauCeti.DynkinType.A n).Valid)
    (i : Fin (TauCeti.DynkinType.A n).rank) :
    ∃ w : Fin ((TauCeti.DynkinType.A n).scChevalleyDatum ht).dim,
      ((TauCeti.DynkinType.A n).scChevalleyDatum ht).weight w = Pi.single i 1 := by
  have h : ∀ (d : ℕ) (wt : Fin d → Fin (TauCeti.DynkinType.A n).rank → ℤ),
      d = (TauCeti.DynkinType.A n).scWeightBasisCard ht →
      (∀ (w : Fin d) (hw : w.val < (TauCeti.DynkinType.A n).scWeightBasisCard ht),
        wt w = (TauCeti.DynkinType.A n).scWeight ht ⟨w.val, hw⟩) →
      ∃ w : Fin d, wt w = Pi.single i 1 := by
    rintro d wt rfl hwt
    obtain ⟨w, hw⟩ := TauCeti.DynkinType.single_mem_range_scWeight (t := .A n) (ht := ht) i
    exact ⟨w, (hwt w w.isLt).trans hw⟩
  refine h _ _ (TauCeti.DynkinType.scChevalleyDatum_dim (.A n) ht) fun w _ ↦ ?_
  rw [TauCeti.DynkinType.scChevalleyDatum_weight]; rfl

/-- Non-degenerate Chevalley weight reflection witness on `DynkinType.A 2` via `scChevalleyDatum`:
non-trivial `reflA` reflection, involution, non-zero pairing, `typeARootLattice` determinant `3`,
and positive-definite Cartan matrix. -/
theorem typeAAffineWeyl_witness_chevalley_A2 (ht : (TauCeti.DynkinType.A 2).Valid := by decide) :
    ∃ (D : TauCeti.DynkinType.ChevalleyDatum (.A 2) ht) (w : Fin D.dim) (μ : Fin 3 → ℝ),
      AffineWeyl.reflA 2 μ 0 (chevalleyWeightToAffineVec D w) ≠ chevalleyWeightToAffineVec D w ∧
      AffineWeyl.reflA 2 μ 0 (AffineWeyl.reflA 2 μ 0 (chevalleyWeightToAffineVec D w)) =
        chevalleyWeightToAffineVec D w ∧
      affineCartanPairingA 2 0 (chevalleyWeightToAffineVec D w) = 2 ∧
      (TauCeti.IntegralLattice.typeARootLattice 2).determinant = 3 ∧
      (((TauCeti.DynkinType.A 2).cartanMatrix).map (Int.cast : ℤ → ℚ)).PosDef := by
  let i₀ := Fin.cast (TauCeti.DynkinType.rank_A 2).symm (0 : Fin 2)
  obtain ⟨w, hw⟩ := exists_scChevalleyWeight_single ht i₀
  let μ : Fin 3 → ℝ := ![0, 1, 0]
  have hw0 : ((TauCeti.DynkinType.A 2).scChevalleyDatum ht).weight w
      (Fin.cast (TauCeti.DynkinType.rank_A 2).symm (0 : Fin 2)) = 1 := by
    rw [hw]; exact Pi.single_eq_same i₀ 1
  have hw1 : ((TauCeti.DynkinType.A 2).scChevalleyDatum ht).weight w
      (Fin.cast (TauCeti.DynkinType.rank_A 2).symm (1 : Fin 2)) = 0 := by
    rw [hw]; exact Pi.single_eq_of_ne (Fin.ne_of_val_ne (by decide)) 1
  have hpair : affineCartanPairingA 2 0
      (chevalleyWeightToAffineVec ((TauCeti.DynkinType.A 2).scChevalleyDatum ht) w) = 2 := by
    change affineCartanPairingA 2 (0 : Fin 2).castSucc
      (chevalleyWeightToAffineVec ((TauCeti.DynkinType.A 2).scChevalleyDatum ht) w) = 2
    rw [chevalleyWeightToAffineVec_affineCartanPairingA_castSucc]
    have hsum : ∀ (r : ℕ) (hr : r = 2) (wt : Fin r → ℤ),
        wt (Fin.cast hr.symm (0 : Fin 2)) = 1 → wt (Fin.cast hr.symm (1 : Fin 2)) = 0 →
        ∑ k : Fin 2, (CartanMatrix.A 2 0 k : ℝ) * (wt (Fin.cast hr.symm k) : ℝ) = 2 := by
      rintro r rfl wt h0 h1
      simp only [Fin.cast_refl] at h0 h1 ⊢
      rw [Fin.sum_univ_two, h0, h1]; norm_num [CartanMatrix.A]
    exact hsum _ (TauCeti.DynkinType.rank_A 2) _ hw0 hw1
  have hne : AffineWeyl.reflA 2 μ 0
        (chevalleyWeightToAffineVec ((TauCeti.DynkinType.A 2).scChevalleyDatum ht) w) ≠
      chevalleyWeightToAffineVec ((TauCeti.DynkinType.A 2).scChevalleyDatum ht) w := fun h ↦ by
    have heq := (affineCartanPairingA_reflA_eq_self_iff 2 μ _ 0).mp h
    rw [hpair] at heq; norm_num [μ] at heq
  have hdet : (TauCeti.IntegralLattice.typeARootLattice 2).determinant = 3 := by
    rw [TauCeti.IntegralLattice.determinant_typeARootLattice]; norm_num
  exact ⟨(TauCeti.DynkinType.A 2).scChevalleyDatum ht, w, μ, hne,
    (affineWeyl_reflA_involution_weightPairing _ w (0 : Fin 2) μ).1, hpair, hdet,
    TauCeti.DynkinType.IsSimplyLaced.posDef_map_intCast_cartanMatrix
      (TauCeti.DynkinType.isSimplyLaced_A 2)⟩

/-- Positive and negative witnesses for `affineVecRotate 2`, `affineWeylRotateA 2`,
`affineWeyl_reflA_cycNext_braid_compat`, hyperplane membership/non-membership, and non-commuting
adjacent reflections `reflA 2 μ 0`, `reflA 2 μ 1` on `Fin 3 → ℝ`. -/
theorem typeAAffineWeyl_witness_rotate_braid_and_hyperplane_A2 :
    ∃ (μ σ_on σ_off : Fin 3 → ℝ),
      (AffineWeyl.reflA 2 μ 0 σ_on = σ_on ∧ affineCartanPairingA 2 0 σ_on = 2 * μ 0) ∧
      (AffineWeyl.reflA 2 μ 1 σ_off ≠ σ_off ∧ affineCartanPairingA 2 1 σ_off ≠ 2 * μ 1) ∧
      AffineWeyl.reflA 2 μ 0 * AffineWeyl.reflA 2 μ 1 ≠
        AffineWeyl.reflA 2 μ 1 * AffineWeyl.reflA 2 μ 0 ∧
      (affineVecRotate 2 * (AffineWeyl.reflA 2 μ 0 * AffineWeyl.reflA 2 μ 1 *
            AffineWeyl.reflA 2 μ 0) * (affineVecRotate 2)⁻¹ =
          AffineWeyl.reflA 2 (μ ∘ AffineWeyl.cycPrev 2) 2 *
            AffineWeyl.reflA 2 (μ ∘ AffineWeyl.cycPrev 2) 1 *
            AffineWeyl.reflA 2 (μ ∘ AffineWeyl.cycPrev 2) 2 ∧
        (AffineWeyl.reflA 2 (μ ∘ AffineWeyl.cycPrev 2) 1 *
          AffineWeyl.reflA 2 (μ ∘ AffineWeyl.cycPrev 2) 2) ^ 3 = 1) ∧
      affineWeylRotateA 2 ≠ 1 ∧
      (affineWeylRotateA 2 : MulAut (AffineWeyl.AffineWeylGroupA 2)) ^ 3 = 1 := by
  let μ : Fin 3 → ℝ := ![1, 1, 1]
  let σ_on : Fin 3 → ℝ := ![1, 0, 0]
  let σ_off : Fin 3 → ℝ := ![1, 0, 0]
  have hon_pair : affineCartanPairingA 2 0 σ_on = 2 * μ 0 := by
    rw [affineCartanPairingA_apply, Fin.sum_univ_three]
    norm_num [AffineWeyl.affineCartanA_apply, AffineWeyl.cycNext_def, μ, σ_on]
  have hon : AffineWeyl.reflA 2 μ 0 σ_on = σ_on :=
    (affineCartanPairingA_reflA_eq_self_iff 2 μ σ_on 0).mpr hon_pair
  have hoff_pair : affineCartanPairingA 2 1 σ_off ≠ 2 * μ 1 := by
    rw [affineCartanPairingA_apply, Fin.sum_univ_three]
    norm_num [AffineWeyl.affineCartanA_apply, AffineWeyl.cycNext_def, μ, σ_off]
  have hnoncomm : AffineWeyl.reflA 2 μ 0 * AffineWeyl.reflA 2 μ 1 ≠
      AffineWeyl.reflA 2 μ 1 * AffineWeyl.reflA 2 μ 0 := fun h ↦ by
    have h0 := congrFun (congrArg (fun p ↦ p σ_on) h) 0
    simp only [Equiv.Perm.mul_apply] at h0
    rw [AffineWeyl.reflA_apply_ne 2 μ (by decide : (0 : Fin 3) ≠ 1), hon,
      AffineWeyl.reflA_apply_eq_add_cyc (by decide : 2 ≤ 2) μ _ 0,
      show AffineWeyl.cycPrev 2 0 = 2 by decide, show AffineWeyl.cycNext 2 0 = 1 by decide,
      AffineWeyl.reflA_apply_ne 2 μ (by decide : (2 : Fin 3) ≠ 1),
      AffineWeyl.reflA_apply_ne 2 μ (by decide : (0 : Fin 3) ≠ 1),
      AffineWeyl.reflA_apply_eq_add_cyc (by decide : 2 ≤ 2)] at h0
    norm_num [AffineWeyl.cycPrev_def, AffineWeyl.cycNext_def, μ, σ_on] at h0
  have hbraid := by
    simpa [show AffineWeyl.cycNext 2 0 = 1 by decide,
      show AffineWeyl.cycNext 2 1 = 2 by decide] using
      affineWeyl_reflA_cycNext_braid_compat (by decide : 2 ≤ 2) μ
        (i := (0 : Fin 3)) (j := (1 : Fin 3)) (Or.inl (by decide))
  have hrot_ne : affineWeylRotateA 2 ≠ 1 := fun h ↦ by
    have hg := congrArg (fun f ↦ f (AffineWeyl.genA 2 0)) h
    rw [affineWeylRotateA_genA] at hg
    change AffineWeyl.genA 2 (AffineWeyl.cycNext 2 0) = AffineWeyl.genA 2 0 at hg
    have hv := congrFun (congrArg (fun p ↦ p σ_off)
      (congrArg (AffineWeyl.actionA 2 (by decide : 2 ≤ 2) μ) hg)) 1
    simp only [AffineWeyl.actionA_genA] at hv
    rw [AffineWeyl.reflA_apply_ne 2 μ (by decide : (1 : Fin 3) ≠ 0),
      show AffineWeyl.cycNext 2 0 = 1 by decide,
      AffineWeyl.reflA_apply_eq_add_cyc (by decide : 2 ≤ 2)] at hv
    norm_num [AffineWeyl.cycPrev_def, AffineWeyl.cycNext_def, μ, σ_off] at hv
  exact ⟨μ, σ_on, σ_off, ⟨hon, hon_pair⟩,
    ⟨fun h ↦ hoff_pair ((affineCartanPairingA_reflA_eq_self_iff 2 μ σ_off 1).mp h), hoff_pair⟩,
    hnoncomm, hbraid, hrot_ne, affineWeylRotateA_pow_succ 2⟩

end RepresentationTheory.ChevalleyAffineWeylInterop
