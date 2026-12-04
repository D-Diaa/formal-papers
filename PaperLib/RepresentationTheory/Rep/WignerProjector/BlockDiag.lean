module

public import PaperLib.RepresentationTheory.Rep.WignerProjector.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

import TauCeti.RepresentationTheory.Irreducible

/-!
# Equivariant Block Diagonalization, Invariant Bilinear Forms, and Real Witnesses

Equivariant block diagonalization along Wigner subspaces and transfer isomorphisms, invariant
bilinear-form orthogonality and transfer isometries for orthogonal matrix representations without
positive-definiteness assumptions, and concrete `ℝ`-witnesses on `Multiplicative (ZMod 2)` and
`DihedralGroup 4`.

## Main declarations

* `PaperLib.Representation.commute_wignerOp_of_mem_endSubalgebra`,
  `PaperLib.Representation.wignerSubspace_mem_invtSubmodule`,
  `PaperLib.Representation.wignerIsotypic_mem_invtSubmodule`,
  `PaperLib.Representation.wignerTransferEquiv_restrict_comm`,
  `PaperLib.Representation.toMatrix_restrict_wignerSubspace_eq`: equivariant operator commutation,
  invariance, intertwining, and identical block matrices.
* `PaperLib.Representation.bilinForm_wignerOp_left`,
  `PaperLib.Representation.bilinForm_wignerOp_diag_self_adjoint`,
  `PaperLib.Representation.bilinForm_eq_zero_of_mem_wignerSubspace_ne`,
  `PaperLib.Representation.bilinForm_eq_zero_of_mem_wignerSubspace_of_ne`,
  `PaperLib.Representation.bilinForm_wignerOp_apply_wignerOp`,
  `PaperLib.Representation.wignerTransferIsometryEquiv`,
  `PaperLib.Representation.wignerTransferIsometryEquiv_toLinearEquiv`: invariant bilinear-form
  adjointness, mutual orthogonality, and transfer isometries.
-/

public section

open Representation
open scoped BigOperators Matrix

namespace PaperLib.Representation

/-! ### 1. Equivariant Operators and Block Diagonalization -/

section EquivariantOperators

variable {k G V : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]

/-- Every equivariant operator `L ∈ σ.endSubalgebra` commutes with `wignerOp σ r i j`. -/
theorem commute_wignerOp_of_mem_endSubalgebra (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) (i j : Fin d) {L : Module.End k V}
    (hL : L ∈ σ.endSubalgebra) :
    L ∘ₗ wignerOp σ r i j = wignerOp σ r i j ∘ₗ L := by
  ext v
  have hLg := (mem_endSubalgebra_iff_apply (ρ := σ)).mp hL
  simp only [LinearMap.comp_apply, wignerOp_apply, map_smul, map_sum, Finset.smul_sum, hLg]

/-- Every equivariant operator `L ∈ σ.endSubalgebra` leaves each Wigner subspace
`wignerSubspace σ r i` invariant. -/
theorem wignerSubspace_mem_invtSubmodule (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) (i : Fin d) {L : Module.End k V}
    (hL : L ∈ σ.endSubalgebra) :
    wignerSubspace σ r i ∈ Module.End.invtSubmodule L := by
  rw [Module.End.mem_invtSubmodule]
  intro x hx
  rw [wignerSubspace_def] at hx
  obtain ⟨u, rfl⟩ := hx
  rw [Submodule.mem_comap, wignerSubspace_def]
  exact ⟨L u, (LinearMap.congr_fun (commute_wignerOp_of_mem_endSubalgebra σ r i i hL) u).symm⟩

/-- Every equivariant operator `L ∈ σ.endSubalgebra` leaves `wignerIsotypic σ r hirr` invariant. -/
theorem wignerIsotypic_mem_invtSubmodule (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) {L : Module.End k V}
    (hL : L ∈ σ.endSubalgebra) :
    (wignerIsotypic σ r hirr).toSubmodule ∈ Module.End.invtSubmodule L := by
  rw [toSubmodule_wignerIsotypic, Module.End.mem_invtSubmodule]
  intro v hv
  refine Submodule.iSup_induction (fun i : Fin d ↦ wignerSubspace σ r i)
    (motive := fun x ↦ L x ∈ ⨆ i : Fin d, wignerSubspace σ r i) hv
    (fun i x hx ↦ Submodule.mem_iSup_of_mem i
      ((Module.End.mem_invtSubmodule L).mp (wignerSubspace_mem_invtSubmodule σ r i hL) hx))
    (by simp) (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)

/-- **Block diagonalization intertwining**: `wignerTransferEquiv σ r hirr i j` intertwines the
restriction of any `L ∈ σ.endSubalgebra` to `wignerSubspace σ r j` with its restriction to
`wignerSubspace σ r i`. -/
theorem wignerTransferEquiv_restrict_comm (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) (i j : Fin d)
    {L : Module.End k V} (hL : L ∈ σ.endSubalgebra) (x : wignerSubspace σ r j) :
    wignerTransferEquiv σ r hirr i j
        (L.restrict (wignerSubspace_mem_invtSubmodule σ r j hL) x) =
      L.restrict (wignerSubspace_mem_invtSubmodule σ r i hL)
        (wignerTransferEquiv σ r hirr i j x) := by
  apply Subtype.ext
  have h1 : (L.restrict (wignerSubspace_mem_invtSubmodule σ r j hL) x : V) = L x.1 := rfl
  have h2 : (L.restrict (wignerSubspace_mem_invtSubmodule σ r i hL)
      (wignerTransferEquiv σ r hirr i j x) : V) =
      L (wignerTransferEquiv σ r hirr i j x : V) := rfl
  rw [coe_wignerTransferEquiv_apply, h1, h2, coe_wignerTransferEquiv_apply]
  exact (LinearMap.congr_fun (commute_wignerOp_of_mem_endSubalgebra σ r i j hL) x.1).symm

/-- **Identical matrix blocks within an isotypic component**: for any basis `b` of
`wignerSubspace σ r j`, the matrix of `L` restricted to `wignerSubspace σ r i` with respect to
`b.map (wignerTransferEquiv σ r hirr i j)` equals the matrix of `L` restricted to
`wignerSubspace σ r j` with respect to `b`. -/
theorem toMatrix_restrict_wignerSubspace_eq (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible) (i j : Fin d)
    {L : Module.End k V} (hL : L ∈ σ.endSubalgebra)
    {μ : Type*} [Fintype μ] [DecidableEq μ] (b : Module.Basis μ k (wignerSubspace σ r j)) :
    LinearMap.toMatrix
        (b.map (wignerTransferEquiv σ r hirr i j))
        (b.map (wignerTransferEquiv σ r hirr i j))
        (L.restrict (wignerSubspace_mem_invtSubmodule σ r i hL)) =
      LinearMap.toMatrix b b (L.restrict (wignerSubspace_mem_invtSubmodule σ r j hL)) := by
  ext m n
  simp only [LinearMap.toMatrix_apply, Module.Basis.map_apply, Module.Basis.map_repr,
    LinearEquiv.trans_apply]
  rw [← wignerTransferEquiv_restrict_comm σ r hirr i j hL (b n), LinearEquiv.symm_apply_apply]

end EquivariantOperators

/-! ### 2. Invariant Bilinear Form Orthogonality and Transfer Isometries -/

section BilinearFormOrthogonality

variable {k G V : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]

/-- **Adjointness of Wigner operators under an invariant bilinear form** (with no symmetry or
positive-definiteness assumption on `B`): when `r` consists of orthogonal matrices
(`(r g)ᵀ = r g⁻¹`) and `B` is `σ`-invariant,
`B (wignerOp σ r i j u) v = B u (wignerOp σ r j i v)`. -/
theorem bilinForm_wignerOp_left (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) (B : LinearMap.BilinForm k V)
    (hB : ∀ g u v, B (σ g u) (σ g v) = B u v) (horth : ∀ g, (r g)ᵀ = r g⁻¹)
    (i j : Fin d) (u v : V) :
    B (wignerOp σ r i j u) v = B u (wignerOp σ r j i v) := by
  have hBleft : ∀ g : G, B (σ g u) v = B u (σ g⁻¹ v) := fun g ↦ by
    have h := hB g u (σ g⁻¹ v)
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
    exact h
  simp only [wignerOp_apply, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
    smul_eq_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_
  have hentry : r g⁻¹ j i = r g i j :=
    (congrArg (fun M : Matrix (Fin d) (Fin d) k ↦ M j i) (horth g)).symm
  rw [Equiv.inv_apply, hBleft g, hentry, inv_inv]

/-- Diagonal Wigner operators `wignerOp σ r i i` are self-adjoint with respect to any
`σ`-invariant bilinear form `B` when `r` is orthogonal. -/
theorem bilinForm_wignerOp_diag_self_adjoint (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) (B : LinearMap.BilinForm k V)
    (hB : ∀ g u v, B (σ g u) (σ g v) = B u v) (horth : ∀ g, (r g)ᵀ = r g⁻¹)
    (i : Fin d) (u v : V) :
    B (wignerOp σ r i i u) v = B u (wignerOp σ r i i v) :=
  bilinForm_wignerOp_left σ r B hB horth i i u v

/-- **Mutual `B`-orthogonality of distinct Wigner subspaces**: for pairwise inequivalent
irreducible matrix representations, if `r α` is orthogonal and `B` is `σ`-invariant, then
`wignerSubspace σ (r α) i` and `wignerSubspace σ (r β) j` are `B`-orthogonal whenever
`⟨α, i⟩ ≠ ⟨β, j⟩`. -/
theorem bilinForm_eq_zero_of_mem_wignerSubspace_ne (σ : Representation k G V) {ι : Type*}
    {d : ι → ℕ} (r : ∀ α : ι, G →* Matrix (Fin (d α)) (Fin (d α)) k) {φ : k →+* ℂ}
    (hirr : ∀ α, (ofMatrixHom (complexifyMatrixRep φ (r α))).IsIrreducible)
    (hpair : Pairwise fun α β ↦
      IsEmpty ((ofMatrixHom (complexifyMatrixRep φ (r α))).Equiv
        (ofMatrixHom (complexifyMatrixRep φ (r β)))))
    (B : LinearMap.BilinForm k V) (hB : ∀ g u v, B (σ g u) (σ g v) = B u v)
    {α β : ι} (horth : ∀ g, (r α g)ᵀ = r α g⁻¹)
    {i : Fin (d α)} {j : Fin (d β)}
    (hne : (⟨α, i⟩ : Σ γ, Fin (d γ)) ≠ ⟨β, j⟩)
    {u v : V} (hu : u ∈ wignerSubspace σ (r α) i) (hv : v ∈ wignerSubspace σ (r β) j) :
    B u v = 0 := by
  have hu' : wignerOp σ (r α) i i u = u := (mem_wignerSubspace_iff σ (r α) (hirr α) i).mp hu
  have hv0 : wignerOp σ (r α) i i v = 0 :=
    wignerOp_apply_eq_zero_of_mem_wignerSubspace_ne σ r hirr hpair hne hv
  calc B u v
      = B (wignerOp σ (r α) i i u) v := by rw [hu']
    _ = B u (wignerOp σ (r α) i i v) :=
        bilinForm_wignerOp_diag_self_adjoint σ (r α) B hB horth i u v
    _ = B u 0 := by rw [hv0]
    _ = 0 := map_zero _

/-- Single-representation mutual `B`-orthogonality of distinct Wigner subspaces `i ≠ j`. -/
theorem bilinForm_eq_zero_of_mem_wignerSubspace_of_ne (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    (B : LinearMap.BilinForm k V) (hB : ∀ g u v, B (σ g u) (σ g v) = B u v)
    (horth : ∀ g, (r g)ᵀ = r g⁻¹) {i j : Fin d} (hne : i ≠ j)
    {u v : V} (hu : u ∈ wignerSubspace σ r i) (hv : v ∈ wignerSubspace σ r j) :
    B u v = 0 := by
  have hu' : wignerOp σ r i i u = u := (mem_wignerSubspace_iff σ r hirr i).mp hu
  have hv0 : wignerOp σ r i i v = 0 := wignerOp_apply_eq_zero_of_mem_wignerSubspace σ r hirr hne hv
  calc B u v
      = B (wignerOp σ r i i u) v := by rw [hu']
    _ = B u (wignerOp σ r i i v) := bilinForm_wignerOp_diag_self_adjoint σ r B hB horth i u v
    _ = B u 0 := by rw [hv0]
    _ = 0 := map_zero _

/-- **Isometry of Wigner transfer operators**: for an orthogonal irreducible matrix representation
`r` and `σ`-invariant bilinear form `B`, `wignerOp σ r i j` preserves `B` on
`wignerSubspace σ r j`. -/
theorem bilinForm_wignerOp_apply_wignerOp (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    (B : LinearMap.BilinForm k V) (hB : ∀ g u v, B (σ g u) (σ g v) = B u v)
    (horth : ∀ g, (r g)ᵀ = r g⁻¹) (i j : Fin d)
    {u v : V} (hv : v ∈ wignerSubspace σ r j) :
    B (wignerOp σ r i j u) (wignerOp σ r i j v) = B u v := by
  have hv' : wignerOp σ r j j v = v := (mem_wignerSubspace_iff σ r hirr j).mp hv
  calc B (wignerOp σ r i j u) (wignerOp σ r i j v)
      = B u (wignerOp σ r j i (wignerOp σ r i j v)) :=
          bilinForm_wignerOp_left σ r B hB horth i j u _
    _ = B u ((wignerOp σ r j i ∘ₗ wignerOp σ r i j) v) := rfl
    _ = B u (wignerOp σ r j j v) := by rw [wignerOp_comp_wignerOp_same_eq σ r hirr j i j]
    _ = B u v := by rw [hv']

/-- **Bundled bilinear-form isometry** between restricted forms on `wignerSubspace σ r j` and
`wignerSubspace σ r i` induced by `wignerTransferEquiv`. -/
noncomputable def wignerTransferIsometryEquiv (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    (B : LinearMap.BilinForm k V) (hB : ∀ g u v, B (σ g u) (σ g v) = B u v)
    (horth : ∀ g, (r g)ᵀ = r g⁻¹) (i j : Fin d) :
    LinearMap.BilinForm.IsometryEquiv
      (B.restrict (wignerSubspace σ r j)) (B.restrict (wignerSubspace σ r i)) where
  toLinearEquiv := wignerTransferEquiv σ r hirr i j
  map_app' x y := by
    change B (wignerTransferEquiv σ r hirr i j x).1 (wignerTransferEquiv σ r hirr i j y).1 =
      B x.1 y.1
    rw [coe_wignerTransferEquiv_apply, coe_wignerTransferEquiv_apply]
    exact bilinForm_wignerOp_apply_wignerOp σ r hirr B hB horth i j (u := x.1) (v := y.1) y.2

/-- Underlying `LinearEquiv` of `PaperLib.Representation.wignerTransferIsometryEquiv`. -/
@[simp]
theorem wignerTransferIsometryEquiv_toLinearEquiv (σ : Representation k G V) {d : ℕ}
    (r : G →* Matrix (Fin d) (Fin d) k) {φ : k →+* ℂ}
    (hirr : (ofMatrixHom (complexifyMatrixRep φ r)).IsIrreducible)
    (B : LinearMap.BilinForm k V) (hB : ∀ g u v, B (σ g u) (σ g v) = B u v)
    (horth : ∀ g, (r g)ᵀ = r g⁻¹) (i j : Fin d) :
    (wignerTransferIsometryEquiv σ r hirr B hB horth i j).toLinearEquiv =
      wignerTransferEquiv σ r hirr i j :=
  (rfl)

end BilinearFormOrthogonality

/-! ### 3. Concrete Real Witnesses on `C₂` and `D₄` -/

section Witnesses

/-- Trivial (`α = 0`) and sign (`α = 1`) `1 × 1` orthogonal matrix representations of `C₂`. -/
def zmodTwoMat (α : Fin 2) : Multiplicative (ZMod 2) →* Matrix (Fin 1) (Fin 1) ℝ where
  toFun g := if α = 0 ∨ g.toAdd = 0 then 1 else -1
  map_one' := by simp
  map_mul' g h := by
    fin_cases α
    · simp
    · have hg : g.toAdd = 0 ∨ g.toAdd = 1 := by fin_cases g <;> [left; right] <;> rfl
      have hh : h.toAdd = 0 ∨ h.toAdd = 1 := by fin_cases h <;> [left; right] <;> rfl
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases hg with hg | hg <;> rcases hh with hh | hh <;>
        simp [toAdd_mul, hg, hh, h11]

/-- Reflection representation of `C₂` on `ℝ³` acting as `diag(1, -1, -1)` at the generator. -/
def zmodTwoReflRep : Representation ℝ (Multiplicative (ZMod 2)) (Fin 3 → ℝ) where
  toFun g :=
    { toFun := fun v i ↦ if i = 0 ∨ g.toAdd = 0 then v i else -v i
      map_add' := fun u v ↦ funext fun i ↦ by dsimp; split_ifs <;> simp [neg_add_rev]; ring
      map_smul' := fun c v ↦ funext fun i ↦ by dsimp; split_ifs <;> simp }
  map_one' := by ext v i; simp
  map_mul' g h := by
    ext v i
    have hg : g.toAdd = 0 ∨ g.toAdd = 1 := by fin_cases g <;> [left; right] <;> rfl
    have hh : h.toAdd = 0 ∨ h.toAdd = 1 := by fin_cases h <;> [left; right] <;> rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    fin_cases i <;> rcases hg with hg | hg <;> rcases hh with hh | hh <;>
      simp [toAdd_mul, hg, hh, h11]

/-- Indefinite signature-`(2, 1)` symmetric bilinear form `u₀v₀ + u₁v₁ - u₂v₂` on `ℝ³`. -/
def zmodTwoIndefBilin : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v ↦ u 0 * v 0 + u 1 * v 1 - u 2 * v 2)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Non-diagonal `C₂`-equivariant operator `(x₀, x₁, x₂) ↦ (2x₀, 3x₁ + x₂, x₁ + 3x₂)` on `ℝ³`. -/
def zmodTwoEquivOp : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := fun i ↦ if i = 0 then 2 * v 0 else if i = 1 then 3 * v 1 + v 2 else v 1 + 3 * v 2
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> simp <;> ring
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> simp <;> ring

private lemma zmodTwoMat_one_apply (α : Fin 2) :
    zmodTwoMat α (Multiplicative.ofAdd (1 : ZMod 2)) 0 0 = if α = 0 then 1 else -1 := by
  fin_cases α <;> simp [zmodTwoMat]

private lemma zmodTwoReflRep_apply (g : Multiplicative (ZMod 2)) (v : Fin 3 → ℝ) (i : Fin 3) :
    zmodTwoReflRep g v i = if i = 0 ∨ g.toAdd = 0 then v i else -v i := rfl

private lemma sum_zmodTwo {M : Type*} [AddCommMonoid M] (f : Multiplicative (ZMod 2) → M) :
    ∑ g : Multiplicative (ZMod 2), f g =
      f (Multiplicative.ofAdd 0) + f (Multiplicative.ofAdd 1) := by
  rw [show (Finset.univ : Finset (Multiplicative (ZMod 2))) =
      {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1} by decide,
    Finset.sum_pair (by decide)]

/-- **Witness 1 (`Multiplicative (ZMod 2)` over `ℝ` with an indefinite bilinear form)**:
exhibits a complete orthogonal family of real matrix irreps (`1^2 + 1^2 = 2`), explicit Wigner
projections on `ℝ³` splitting into the `1`-dimensional trivial subspace and `2`-dimensional sign
subspace, mutual orthogonality with respect to the indefinite signature-`(2, 1)` bilinear form
`u₀v₀ + u₁v₁ - u₂v₂`, and equivariant block diagonalization of a non-diagonal operator. -/
private theorem witness_zmodTwo_indefinite_blockDiag :
    (∑ _ : Fin 2, 1 ^ 2 = Fintype.card (Multiplicative (ZMod 2))) ∧
      (∑ α : Fin 2, ∑ i : Fin 1, wignerOp zmodTwoReflRep (zmodTwoMat α) i i = LinearMap.id) ∧
      (0 < zmodTwoIndefBilin (Pi.single 0 1) (Pi.single 0 1) ∧
        zmodTwoIndefBilin (Pi.single 2 1) (Pi.single 2 1) < 0) ∧
      (∀ u ∈ wignerSubspace zmodTwoReflRep (zmodTwoMat 0) 0,
        ∀ v ∈ wignerSubspace zmodTwoReflRep (zmodTwoMat 1) 0,
          zmodTwoIndefBilin u v = 0) ∧
      (zmodTwoEquivOp ∈ zmodTwoReflRep.endSubalgebra ∧
        Module.finrank ℝ (wignerSubspace zmodTwoReflRep (zmodTwoMat 0) 0) = 1 ∧
        Module.finrank ℝ (wignerSubspace zmodTwoReflRep (zmodTwoMat 1) 0) = 2 ∧
        wignerSubspace zmodTwoReflRep (zmodTwoMat 0) 0 ∈ Module.End.invtSubmodule zmodTwoEquivOp ∧
        wignerSubspace zmodTwoReflRep (zmodTwoMat 1) 0 ∈
          Module.End.invtSubmodule zmodTwoEquivOp) := by
  have hirr : ∀ α : Fin 2,
      (ofMatrixHom (complexifyMatrixRep Complex.ofRealHom (zmodTwoMat α))).IsIrreducible :=
    fun α ↦ isIrreducible_of_finrank_eq_one _ (Module.finrank_fin_fun ℂ)
  have hpair : Pairwise fun α β : Fin 2 ↦
      IsEmpty ((ofMatrixHom (complexifyMatrixRep Complex.ofRealHom (zmodTwoMat α))).Equiv
        (ofMatrixHom (complexifyMatrixRep Complex.ofRealHom (zmodTwoMat β)))) := fun α β hne ↦
    ⟨fun e ↦ hne <| by
      have hch := congrFun (Representation.char_iso e) (Multiplicative.ofAdd (1 : ZMod 2))
      simp only [character_ofMatrixHom, complexifyMatrixRep_apply, Matrix.trace_fin_one,
        zmodTwoMat_one_apply] at hch
      fin_cases α <;> fin_cases β <;> simp_all <;> norm_num at hch⟩
  have hsum : ∑ _ : Fin 2, 1 ^ 2 = Fintype.card (Multiplicative (ZMod 2)) := by
    simp [Fintype.card_multiplicative, ZMod.card]
  have hB : ∀ g u v, zmodTwoIndefBilin (zmodTwoReflRep g u) (zmodTwoReflRep g v) =
      zmodTwoIndefBilin u v := fun g u v ↦ by
    have hg : g.toAdd = 0 ∨ g.toAdd = 1 := by fin_cases g <;> [left; right] <;> rfl
    simp only [zmodTwoIndefBilin, LinearMap.mk₂_apply, zmodTwoReflRep_apply]
    rcases hg with hg | hg <;> simp [hg]
  have horth : ∀ g, (zmodTwoMat 0 g)ᵀ = zmodTwoMat 0 g⁻¹ := fun g ↦ by
    ext i j; fin_cases i; fin_cases j; simp [zmodTwoMat]
  have hL : zmodTwoEquivOp ∈ zmodTwoReflRep.endSubalgebra :=
    mem_endSubalgebra_iff.mpr fun g ↦ by
      ext v i
      have hg : g.toAdd = 0 ∨ g.toAdd = 1 := by fin_cases g <;> [left; right] <;> rfl
      simp only [LinearMap.comp_apply, zmodTwoEquivOp, LinearMap.coe_mk, AddHom.coe_mk,
        zmodTwoReflRep_apply]
      fin_cases i <;> rcases hg with hg | hg <;> simp [hg] <;> ring
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hws0 : wignerSubspace zmodTwoReflRep (zmodTwoMat 0) 0 =
      Submodule.span ℝ {(Pi.single 0 1 : Fin 3 → ℝ)} := by
    refine le_antisymm ?_ ?_
    · intro w hw
      rw [wignerSubspace_def] at hw
      obtain ⟨v, rfl⟩ := hw
      have hv : wignerOp zmodTwoReflRep (zmodTwoMat 0) 0 0 v =
          v 0 • (Pi.single 0 1 : Fin 3 → ℝ) := by
        ext i
        simp only [wignerOp_apply, sum_zmodTwo, Pi.smul_apply, Pi.add_apply, zmodTwoReflRep_apply,
          zmodTwoMat, toAdd_ofAdd, Fintype.card_multiplicative, ZMod.card]
        fin_cases i <;> simp [h10]; ring
      rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem, mem_wignerSubspace_iff _ _ (hirr 0) 0]
      ext i
      simp only [wignerOp_apply, sum_zmodTwo, Pi.smul_apply, Pi.add_apply, zmodTwoReflRep_apply,
        zmodTwoMat, toAdd_ofAdd, Fintype.card_multiplicative, ZMod.card]
      fin_cases i <;> simp [h10]; norm_num
  have hws1 : wignerSubspace zmodTwoReflRep (zmodTwoMat 1) 0 =
      Submodule.span ℝ {(Pi.single 1 1 : Fin 3 → ℝ), (Pi.single 2 1 : Fin 3 → ℝ)} := by
    refine le_antisymm ?_ ?_
    · intro w hw
      rw [wignerSubspace_def] at hw
      obtain ⟨v, rfl⟩ := hw
      have hv : wignerOp zmodTwoReflRep (zmodTwoMat 1) 0 0 v =
          v 1 • (Pi.single 1 1 : Fin 3 → ℝ) + v 2 • (Pi.single 2 1 : Fin 3 → ℝ) := by
        ext i
        simp only [wignerOp_apply, sum_zmodTwo, Pi.smul_apply, Pi.add_apply, zmodTwoReflRep_apply,
          zmodTwoMat, toAdd_ofAdd, Fintype.card_multiplicative, ZMod.card]
        fin_cases i <;> simp [h10] <;> ring
      rw [hv]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    · rw [Submodule.span_le]; rintro x (rfl | rfl) <;>
        rw [SetLike.mem_coe, mem_wignerSubspace_iff _ _ (hirr 1) 0] <;>
        (ext i
         simp only [wignerOp_apply, sum_zmodTwo, Pi.smul_apply, Pi.add_apply, zmodTwoReflRep_apply,
           zmodTwoMat, toAdd_ofAdd, Fintype.card_multiplicative, ZMod.card]
         fin_cases i <;> simp [h10]; norm_num)
  have hne0 : (Pi.single 0 1 : Fin 3 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  refine ⟨hsum, sum_wignerOp_diag_eq_id zmodTwoReflRep zmodTwoMat hirr hpair hsum,
    ⟨by simp [zmodTwoIndefBilin], by simp [zmodTwoIndefBilin]⟩,
    fun u hu v hv ↦ bilinForm_eq_zero_of_mem_wignerSubspace_ne zmodTwoReflRep zmodTwoMat hirr
      hpair zmodTwoIndefBilin hB horth (by decide : (⟨0, 0⟩ : Σ _ : Fin 2, Fin 1) ≠ ⟨1, 0⟩) hu hv,
    hL, ?_, ?_, wignerSubspace_mem_invtSubmodule zmodTwoReflRep (zmodTwoMat 0) 0 hL,
    wignerSubspace_mem_invtSubmodule zmodTwoReflRep (zmodTwoMat 1) 0 hL⟩
  · rw [hws0, finrank_span_singleton hne0]
  · have hset : ({(Pi.single 1 1 : Fin 3 → ℝ), (Pi.single 2 1 : Fin 3 → ℝ)} : Set (Fin 3 → ℝ)) =
        Set.range (fun i : Fin 2 ↦ if i = 0 then Pi.single 1 1 else Pi.single 2 1) := by
      ext x; simp [Fin.exists_fin_two, eq_comm]
    rw [hws1, hset, finrank_span_eq_card]
    · simp
    · rw [Fintype.linearIndependent_iff]
      intro c hc i
      fin_cases i
      · have h1 := congrFun hc 1; simpa [Fin.sum_univ_two] using h1
      · have h2 := congrFun hc 2; simpa [Fin.sum_univ_two] using h2

private def d4Rot (k : ZMod 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if k = 0 then (if i = j then 1 else 0)
    else if k = 1 then (if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0)
    else if k = 2 then (if i = j then -1 else 0)
    else (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0)

private def d4Refl0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

private lemma d4Rot_zero : d4Rot 0 = Matrix.of fun i j ↦ if i = j then 1 else 0 := by
  ext i j; simp [d4Rot]

private lemma d4Rot_one :
    d4Rot 1 = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by
  ext i j; simp [d4Rot, show (1 : ZMod 4) ≠ 0 by decide]

private lemma d4Rot_two : d4Rot 2 = Matrix.of fun i j ↦ if i = j then -1 else 0 := by
  ext i j; simp [d4Rot, show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide]

private lemma d4Rot_three :
    d4Rot 3 = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  ext i j
  simp [d4Rot, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
    show (3 : ZMod 4) ≠ 2 by decide]

private lemma d4Rot_zero_eq_one : d4Rot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [d4Rot_zero]

private lemma zmod4_cases (k : ZMod 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma d4Rot_mul (a b : ZMod 4) : d4Rot a * d4Rot b = d4Rot (a + b) := by
  rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases b with rfl | rfl | rfl | rfl <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [d4Rot_zero, d4Rot_one, d4Rot_two, d4Rot_three, Matrix.mul_apply,
      show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide,
      show (1 : ZMod 4) + 3 = 0 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
      show (2 : ZMod 4) + 2 = 0 by decide, show (2 : ZMod 4) + 3 = 1 by decide,
      show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide,
      show (3 : ZMod 4) + 3 = 2 by decide]

private lemma d4Refl0_mul_self : d4Refl0 * d4Refl0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [d4Refl0, Matrix.mul_apply]

private lemma d4Refl0_transpose : d4Refl0ᵀ = d4Refl0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [d4Refl0]

private lemma d4Rot_mul_d4Refl0 (a : ZMod 4) : d4Rot a * d4Refl0 = d4Refl0 * d4Rot (-a) := by
  rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [d4Rot_zero, d4Rot_one, d4Rot_two, d4Rot_three, d4Refl0, Matrix.mul_apply,
      show -(1 : ZMod 4) = 3 by decide, show -(2 : ZMod 4) = 2 by decide,
      show -(3 : ZMod 4) = 1 by decide]

private lemma d4Rot_mul_transpose (k : ZMod 4) : d4Rot k * (d4Rot k)ᵀ = 1 := by
  rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [d4Rot_zero, d4Rot_one, d4Rot_two, d4Rot_three, Matrix.mul_apply]

/-- Standard `2 × 2` orthogonal irreducible matrix representation of `DihedralGroup 4` over `ℝ`.
-/
def dihedralFourRotRefl : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun
    | .r k => d4Rot k
    | .sr k => d4Refl0 * d4Rot k
  map_one' := by rw [DihedralGroup.one_def]; exact d4Rot_zero_eq_one
  map_mul' x y := by
    cases x with
    | r a => cases y with
      | r b => exact (d4Rot_mul a b).symm
      | sr b =>
        dsimp only; rw [DihedralGroup.r_mul_sr, ← Matrix.mul_assoc, d4Rot_mul_d4Refl0,
          Matrix.mul_assoc, d4Rot_mul, neg_add_eq_sub]
    | sr a => cases y with
      | r b => dsimp only; rw [DihedralGroup.sr_mul_r, Matrix.mul_assoc, d4Rot_mul]
      | sr b =>
        dsimp only
        rw [DihedralGroup.sr_mul_sr, Matrix.mul_assoc, ← Matrix.mul_assoc (d4Rot a) d4Refl0,
          d4Rot_mul_d4Refl0, ← Matrix.mul_assoc, ← Matrix.mul_assoc d4Refl0 d4Refl0 (d4Rot (-a)),
          d4Refl0_mul_self, Matrix.one_mul, d4Rot_mul, neg_add_eq_sub]

/-- Two-copy `DihedralGroup 4`-representation on `Fin 2 → Fin 2 → ℝ`. -/
noncomputable def dihedralFourTwoCopyRep :
    Representation ℝ (DihedralGroup 4) (Fin 2 → Fin 2 → ℝ) :=
  Representation.pi fun _ : Fin 2 ↦ ofMatrixHom dihedralFourRotRefl

/-- Indefinite symmetric bilinear form `u₀ · v₀ - u₁ · v₁` on `Fin 2 → Fin 2 → ℝ`. -/
def dihedralFourIndefBilin : LinearMap.BilinForm ℝ (Fin 2 → Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v ↦ ∑ j : Fin 2, (u 0 j * v 0 j - u 1 j * v 1 j))
    (fun _ _ _ ↦ by simp only [Fin.sum_univ_two, Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Fin.sum_univ_two, Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]; ring)

/-- Equivariant multiplicity-mixing operator `(x₀, x₁) ↦ (2x₀ + x₁, x₀ + 3x₁)` on
`Fin 2 → Fin 2 → ℝ`. -/
def dihedralFourEquivOp : (Fin 2 → Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → Fin 2 → ℝ) where
  toFun x := fun m ↦ if m = 0 then (2 : ℝ) • x 0 + x 1 else x 0 + (3 : ℝ) • x 1
  map_add' _ _ := funext fun m ↦ by fin_cases m <;> simp <;> module
  map_smul' _ _ := funext fun m ↦ by fin_cases m <;> simp <;> module

private lemma dihedralFourRotRefl_isOrth (g : DihedralGroup 4) :
    (dihedralFourRotRefl g)ᵀ = dihedralFourRotRefl g⁻¹ := by
  have hmul : dihedralFourRotRefl g * (dihedralFourRotRefl g)ᵀ = 1 := by
    cases g with
    | r k => exact d4Rot_mul_transpose k
    | sr k =>
      change (d4Refl0 * d4Rot k) * (d4Refl0 * d4Rot k)ᵀ = 1
      rw [Matrix.transpose_mul, d4Refl0_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (d4Rot k), d4Rot_mul_transpose, Matrix.one_mul, d4Refl0_mul_self]
  have hinv : dihedralFourRotRefl g * dihedralFourRotRefl g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hunit : IsUnit (dihedralFourRotRefl g) :=
    ⟨⟨dihedralFourRotRefl g, dihedralFourRotRefl g⁻¹, hinv, by
      rw [← map_mul, inv_mul_cancel, map_one]⟩, rfl⟩
  exact hunit.mul_left_cancel (hmul.trans hinv.symm)

/-- `dihedralFourEquivOp` commutes with `dihedralFourTwoCopyRep`. -/
theorem dihedralFourEquivOp_mem_endSubalgebra :
    dihedralFourEquivOp ∈ dihedralFourTwoCopyRep.endSubalgebra :=
  mem_endSubalgebra_iff.mpr fun g ↦ LinearMap.ext fun x ↦ by
    ext m j
    simp only [LinearMap.comp_apply, dihedralFourEquivOp, LinearMap.coe_mk, AddHom.coe_mk,
      dihedralFourTwoCopyRep, Representation.pi_apply, ofMatrixHom_apply]
    fin_cases m <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma isIrreducible_complexify_dihedralFourRotRefl :
    (ofMatrixHom (complexifyMatrixRep Complex.ofRealHom dihedralFourRotRefl)).IsIrreducible := by
  refine ⟨fun U ↦ or_iff_not_imp_left.mpr fun hU ↦ ?_⟩
  obtain ⟨v, hvU, hv0⟩ := U.toSubmodule.ne_bot_iff.mp
    (fun h ↦ hU (Subrepresentation.toSubmodule_injective h))
  have hsr0 : ofMatrixHom (complexifyMatrixRep Complex.ofRealHom dihedralFourRotRefl)
      (DihedralGroup.sr 0) v = fun i ↦ if i = 0 then v 0 else -v 1 := by
    ext i
    simp only [ofMatrixHom_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      complexifyMatrixRep_apply, dihedralFourRotRefl, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.mul_apply, d4Refl0, d4Rot_zero]
    fin_cases i <;> simp
  have hr1 : ofMatrixHom (complexifyMatrixRep Complex.ofRealHom dihedralFourRotRefl)
      (DihedralGroup.r 1) (Pi.single 0 1) = Pi.single 1 1 := by
    ext i
    simp only [ofMatrixHom_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      complexifyMatrixRep_apply, dihedralFourRotRefl, MonoidHom.coe_mk, OneHom.coe_mk, d4Rot_one]
    fin_cases i <;> simp
  have hr1' : ofMatrixHom (complexifyMatrixRep Complex.ofRealHom dihedralFourRotRefl)
      (DihedralGroup.r 1) (Pi.single 1 1) = (-1 : ℂ) • Pi.single 0 1 := by
    ext i
    simp only [ofMatrixHom_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      complexifyMatrixRep_apply, dihedralFourRotRefl, MonoidHom.coe_mk, OneHom.coe_mk, d4Rot_one]
    fin_cases i <;> simp
  have hvsr : (fun i : Fin 2 ↦ if i = 0 then v 0 else -v 1) ∈ U.toSubmodule :=
    hsr0 ▸ U.apply_mem_toSubmodule (DihedralGroup.sr 0) hvU
  have hsumU : ((2 : ℂ) * v 0) • Pi.single (0 : Fin 2) (1 : ℂ) ∈ U.toSubmodule := by
    have heq : v + (fun i : Fin 2 ↦ if i = 0 then v 0 else -v 1) =
        ((2 : ℂ) * v 0) • Pi.single (0 : Fin 2) (1 : ℂ) := by
      ext i; fin_cases i <;> simp; ring
    exact heq ▸ U.toSubmodule.add_mem hvU hvsr
  have hdiffU : ((2 : ℂ) * v 1) • Pi.single (1 : Fin 2) (1 : ℂ) ∈ U.toSubmodule := by
    have heq : v - (fun i : Fin 2 ↦ if i = 0 then v 0 else -v 1) =
        ((2 : ℂ) * v 1) • Pi.single (1 : Fin 2) (1 : ℂ) := by
      ext i; fin_cases i <;> simp; ring
    exact heq ▸ U.toSubmodule.sub_mem hvU hvsr
  have hbasis : Pi.single (0 : Fin 2) (1 : ℂ) ∈ U.toSubmodule ∧
      Pi.single (1 : Fin 2) (1 : ℂ) ∈ U.toSubmodule := by
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h
      exact hv0 (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases hv01 with hv0' | hv1'
    · have h0 : Pi.single (0 : Fin 2) (1 : ℂ) ∈ U.toSubmodule := by
        have h2 : (2 : ℂ) * v 0 ≠ 0 := mul_ne_zero two_ne_zero hv0'
        have hm := U.toSubmodule.smul_mem ((2 : ℂ) * v 0)⁻¹ hsumU
        rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at hm
      exact ⟨h0, hr1 ▸ U.apply_mem_toSubmodule (DihedralGroup.r 1) h0⟩
    · have h1 : Pi.single (1 : Fin 2) (1 : ℂ) ∈ U.toSubmodule := by
        have h2 : (2 : ℂ) * v 1 ≠ 0 := mul_ne_zero two_ne_zero hv1'
        have hm := U.toSubmodule.smul_mem ((2 : ℂ) * v 1)⁻¹ hdiffU
        rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at hm
      have hm : (-1 : ℂ) • Pi.single (0 : Fin 2) (1 : ℂ) ∈ U.toSubmodule :=
        hr1' ▸ U.apply_mem_toSubmodule (DihedralGroup.r 1) h1
      have hm2 := U.toSubmodule.smul_mem (-1 : ℂ) hm
      rw [smul_smul, neg_one_mul, neg_neg, one_smul] at hm2
      exact ⟨hm2, h1⟩
  refine Subrepresentation.toSubmodule_injective
    ((Submodule.eq_top_iff'.mpr fun w ↦ ?_).trans Subrepresentation.toSubmodule_top.symm)
  have hw : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
  exact hw ▸ U.toSubmodule.add_mem (U.toSubmodule.smul_mem _ hbasis.1)
    (U.toSubmodule.smul_mem _ hbasis.2)

/-- **Witness 2 (Non-abelian `DihedralGroup 4` over `ℝ`)**: exhibits a `2`-dimensional orthogonal
irreducible matrix representation `dihedralFourRotRefl`, a genuine non-identity transfer isometry
`wignerTransferEquiv` (`i = 0, j = 1`) preserving an indefinite bilinear form on `Fin 2 → ℝ²`,
equivariant block diagonalization into two identical `2 × 2` blocks, and left regular multiplicity
equal to `2`. -/
private theorem witness_dihedralFour_transfer_blockDiag :
    ¬ IsMulCommutative (DihedralGroup 4) ∧
      (∀ g, (dihedralFourRotRefl g)ᵀ = dihedralFourRotRefl g⁻¹) ∧
      (0 < dihedralFourIndefBilin (Pi.single 0 (Pi.single 0 1)) (Pi.single 0 (Pi.single 0 1)) ∧
        dihedralFourIndefBilin (Pi.single 1 (Pi.single 0 1)) (Pi.single 1 (Pi.single 0 1)) < 0) ∧
      (∀ u ∈ wignerSubspace dihedralFourTwoCopyRep dihedralFourRotRefl 0,
        ∀ v ∈ wignerSubspace dihedralFourTwoCopyRep dihedralFourRotRefl 1,
          dihedralFourIndefBilin u v = 0) ∧
      (∀ u ∈ wignerSubspace dihedralFourTwoCopyRep dihedralFourRotRefl 1,
        ∀ v ∈ wignerSubspace dihedralFourTwoCopyRep dihedralFourRotRefl 1,
          dihedralFourIndefBilin (wignerOp dihedralFourTwoCopyRep dihedralFourRotRefl 0 1 u)
            (wignerOp dihedralFourTwoCopyRep dihedralFourRotRefl 0 1 v) =
            dihedralFourIndefBilin u v) ∧
      (dihedralFourEquivOp ∈ dihedralFourTwoCopyRep.endSubalgebra ∧
        (∃ hirr : (ofMatrixHom (complexifyMatrixRep Complex.ofRealHom
            dihedralFourRotRefl)).IsIrreducible,
          let b1 := Module.finBasis ℝ
            (wignerSubspace dihedralFourTwoCopyRep dihedralFourRotRefl 1)
          LinearMap.toMatrix
              (b1.map (wignerTransferEquiv dihedralFourTwoCopyRep dihedralFourRotRefl hirr 0 1))
              (b1.map (wignerTransferEquiv dihedralFourTwoCopyRep dihedralFourRotRefl hirr 0 1))
              (dihedralFourEquivOp.restrict (wignerSubspace_mem_invtSubmodule
                dihedralFourTwoCopyRep dihedralFourRotRefl 0
                dihedralFourEquivOp_mem_endSubalgebra)) =
            LinearMap.toMatrix b1 b1
              (dihedralFourEquivOp.restrict (wignerSubspace_mem_invtSubmodule
                dihedralFourTwoCopyRep dihedralFourRotRefl 1
                dihedralFourEquivOp_mem_endSubalgebra)))) ∧
      Module.finrank ℝ (wignerSubspace (leftRegular ℝ (DihedralGroup 4)) dihedralFourRotRefl 0) =
        2 := by
  have hirr := isIrreducible_complexify_dihedralFourRotRefl
  have horth := dihedralFourRotRefl_isOrth
  have hB : ∀ g u v, dihedralFourIndefBilin (dihedralFourTwoCopyRep g u)
      (dihedralFourTwoCopyRep g v) = dihedralFourIndefBilin u v := fun g u v ↦ by
    have hinner : ∀ m : Fin 2, ∑ j : Fin 2, (dihedralFourTwoCopyRep g u m j) *
        (dihedralFourTwoCopyRep g v m j) = ∑ j : Fin 2, u m j * v m j := fun m ↦ by
      have hm : dihedralFourTwoCopyRep g u m = dihedralFourRotRefl g *ᵥ u m := by
        simp only [dihedralFourTwoCopyRep, Representation.pi_apply, ofMatrixHom_apply]
      have hmv : dihedralFourTwoCopyRep g v m = dihedralFourRotRefl g *ᵥ v m := by
        simp only [dihedralFourTwoCopyRep, Representation.pi_apply, ofMatrixHom_apply]
      rw [hm, hmv]
      calc ∑ j : Fin 2, (dihedralFourRotRefl g *ᵥ u m) j * (dihedralFourRotRefl g *ᵥ v m) j
          = dotProduct (dihedralFourRotRefl g *ᵥ u m) (dihedralFourRotRefl g *ᵥ v m) := rfl
        _ = dotProduct (u m ᵥ* (dihedralFourRotRefl g)ᵀ) (dihedralFourRotRefl g *ᵥ v m) := by
            rw [Matrix.vecMul_transpose]
        _ = dotProduct (u m) ((dihedralFourRotRefl g)ᵀ *ᵥ (dihedralFourRotRefl g *ᵥ v m)) := by
            rw [← Matrix.dotProduct_mulVec]
        _ = dotProduct (u m) ((dihedralFourRotRefl g⁻¹ * dihedralFourRotRefl g) *ᵥ v m) := by
            rw [horth g, Matrix.mulVec_mulVec]
        _ = dotProduct (u m) (v m) := by
            rw [← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    simp only [dihedralFourIndefBilin, LinearMap.mk₂_apply, Finset.sum_sub_distrib,
      hinner 0, hinner 1]
  refine ⟨DihedralGroup.not_commutative (by decide) (by decide), horth,
    ⟨by simp [dihedralFourIndefBilin], by simp [dihedralFourIndefBilin]⟩,
    fun u hu v hv ↦ bilinForm_eq_zero_of_mem_wignerSubspace_of_ne dihedralFourTwoCopyRep
      dihedralFourRotRefl hirr dihedralFourIndefBilin hB horth (by decide) hu hv,
    fun u _ v hv ↦ bilinForm_wignerOp_apply_wignerOp dihedralFourTwoCopyRep dihedralFourRotRefl
      hirr dihedralFourIndefBilin hB horth 0 1 hv,
    ⟨dihedralFourEquivOp_mem_endSubalgebra, hirr,
      toMatrix_restrict_wignerSubspace_eq dihedralFourTwoCopyRep dihedralFourRotRefl
        hirr 0 1 dihedralFourEquivOp_mem_endSubalgebra _⟩,
    finrank_wignerSubspace_leftRegular dihedralFourRotRefl hirr 0⟩

end Witnesses

end PaperLib.Representation
