module

public import PaperLib.NumberTheory.LSeries.SubringZeta.IdealQuotient

import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Fiber Subrings for Liu's Ideal-Quotient Map

Given a prime $p$ and any unital subring $S \le \mathbb{Z}^{n+2} = (\mathrm{Fin}\ (n + 2) \to
\mathbb{Z})$ of index $p^e$ with column Hermite normal form $B$ and unit coordinate vector
$y = B^{-1} \mathbf{1}$, this module constructs for each $c \in (\mathbb{Z}/p\mathbb{Z})^n$ an
explicit unital subring $L_c = \mathbb{Z}\cdot \mathbf{1} + p B(\ker \varphi_c) \le
\mathbb{Z}^{n+2}$ and proves that $L_c$ lies in the fiber of Liu's ideal-quotient map over $S$.

## Main declarations

* `NumberTheory.fiberBasisMatrix`, `NumberTheory.fiberOneCoords`,
  `NumberTheory.fiberBasisMatrix_mulVec_fiberOneCoords`, `NumberTheory.fiberOneCoords_last`.
* `NumberTheory.fiberChar`, `NumberTheory.fiberChar_def`, `NumberTheory.fiberChar_apply`,
  `NumberTheory.fiberChar_fiberOneCoords`, `NumberTheory.fiberChar_single_zero`,
  `NumberTheory.fiberChar_surjective`.
* `NumberTheory.fiberKernelSubgroup`, `NumberTheory.fiberKernelSubgroup_def`,
  `NumberTheory.mem_fiberKernelSubgroup`, `NumberTheory.fiberKernelSubgroup_le_pSMul`,
  `NumberTheory.fiberKernelSubgroup_relIndex_pSMul`.
* `NumberTheory.liuFiberSubring`, `NumberTheory.liuFiberSubring_def`,
  `NumberTheory.mem_liuFiberSubring`, `NumberTheory.liuFiberSubring_le_oneAddSMul`,
  `NumberTheory.mem_fiberKernelSubgroup_iff_mem_liuFiberSubring_and_pSMul`,
  `NumberTheory.fiberKernelSubgroup_relIndex_liuFiberSubring`,
  `NumberTheory.liuFiberSubring_mem_fiber`.
-/

@[expose] public section

open scoped Matrix

namespace NumberTheory

section FiberConstruction

open Subring

/-- Hermite normal form matrix of `S : Subring (Fin (n + 2) → ℤ)` used in Liu's fiber
construction. -/
noncomputable def fiberBasisMatrix {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
  S.toAddSubgroup.hermiteNormalForm
    (AddSubgroup.finiteIndex_iff.mpr (hS.symm ▸ (pow_pos hp.pos e).ne'))

/-- Definitional unfolding of `NumberTheory.fiberBasisMatrix`. -/
lemma fiberBasisMatrix_def {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) :
    fiberBasisMatrix hp hS =
      S.toAddSubgroup.hermiteNormalForm
        (AddSubgroup.finiteIndex_iff.mpr (hS.symm ▸ (pow_pos hp.pos e).ne')) :=
  rfl

/-- `NumberTheory.fiberBasisMatrix hp hS` is in column Hermite normal form. -/
lemma fiberBasisMatrix_isColHermiteNormalForm {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) :
    (fiberBasisMatrix hp hS).IsColHermiteNormalForm :=
  S.toAddSubgroup.hermiteNormalForm_isColHermiteNormalForm
    (AddSubgroup.finiteIndex_iff.mpr (hS.symm ▸ (pow_pos hp.pos e).ne'))

/-- Column lattice of `NumberTheory.fiberBasisMatrix hp hS` equals `S.toAddSubgroup`. -/
lemma intLatticeSubgroup_fiberBasisMatrix {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) :
    Matrix.intLatticeSubgroup (fiberBasisMatrix hp hS) = S.toAddSubgroup :=
  S.toAddSubgroup.intLatticeSubgroup_hermiteNormalForm
    (AddSubgroup.finiteIndex_iff.mpr (hS.symm ▸ (pow_pos hp.pos e).ne'))

/-- `NumberTheory.fiberBasisMatrix hp hS` is a subring matrix. -/
lemma fiberBasisMatrix_isSubringMatrix {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) :
    (fiberBasisMatrix hp hS).IsSubringMatrix :=
  Matrix.isSubringMatrix_iff_exists_subring.mpr
    ⟨fiberBasisMatrix_isColHermiteNormalForm hp hS, S,
      (intLatticeSubgroup_fiberBasisMatrix hp hS).symm⟩

/-- Left multiplication by `NumberTheory.fiberBasisMatrix hp hS` is injective. -/
lemma fiberBasisMatrix_mulVecLin_injective {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) :
    Function.Injective (fiberBasisMatrix hp hS).mulVecLin :=
  Matrix.mulVec_injective_of_det_ne_zero
    (fiberBasisMatrix_isColHermiteNormalForm hp hS).det_ne_zero

/-- Basis coordinates of `1` with respect to `fiberBasisMatrix hp hS`. -/
noncomputable def fiberOneCoords {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) :
    Fin (n + 2) → ℤ := by
  classical
  have h1 : (1 : Fin (n + 2) → ℤ) ∈ Matrix.intLatticeSubgroup (fiberBasisMatrix hp hS) :=
    (intLatticeSubgroup_fiberBasisMatrix hp hS).symm ▸
      (S.one_mem : (1 : Fin (n + 2) → ℤ) ∈ S.toAddSubgroup)
  exact (Matrix.mem_intLatticeSubgroup_iff.mp h1).choose

/-- `fiberBasisMatrix hp hS *ᵥ fiberOneCoords hp hS = 1`. -/
@[simp, grind =]
lemma fiberBasisMatrix_mulVec_fiberOneCoords {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) :
    fiberBasisMatrix hp hS *ᵥ fiberOneCoords hp hS = 1 := by
  classical
  have h1 : (1 : Fin (n + 2) → ℤ) ∈ Matrix.intLatticeSubgroup (fiberBasisMatrix hp hS) :=
    (intLatticeSubgroup_fiberBasisMatrix hp hS).symm ▸
      (S.one_mem : (1 : Fin (n + 2) → ℤ) ∈ S.toAddSubgroup)
  exact (Matrix.mem_intLatticeSubgroup_iff.mp h1).choose_spec

/-- The final coordinate of `fiberOneCoords hp hS` equals `1`. -/
@[simp]
lemma fiberOneCoords_last {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) :
    fiberOneCoords hp hS (Fin.last (n + 1)) = 1 := by
  have hB_HNF := fiberBasisMatrix_isColHermiteNormalForm hp hS
  have hB_sub := fiberBasisMatrix_isSubringMatrix hp hS
  have h0 := congrFun (fiberBasisMatrix_mulVec_fiberOneCoords hp hS) (Fin.last (n + 1))
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at h0
  have hzeros : ∀ q : Fin (n + 1),
      fiberBasisMatrix hp hS (Fin.last (n + 1)) q.castSucc *
        fiberOneCoords hp hS q.castSucc = 0 :=
    fun q ↦ by rw [hB_HNF.eq_zero_of_lt (Fin.castSucc_lt_last q), zero_mul]
  simp only [hzeros, Finset.sum_const_zero, zero_add, hB_sub.last_diag_eq_one, one_mul,
    Pi.one_apply] at h0
  exact h0

/-- Additive character on `Fin (n + 2) → ℤ` vanishing on `y` (when `y (Fin.last (n + 1)) = 1`) and
equal to `1` on `e₀`. -/
def fiberChar {p n : ℕ} (y : Fin (n + 2) → ℤ) (c : Fin n → ZMod p) :
    (Fin (n + 2) → ℤ) →+ ZMod p where
  toFun x := (x 0 : ZMod p) +
      (∑ j : Fin n, c j * (x j.succ.castSucc : ZMod p)) -
      ((y 0 : ZMod p) + ∑ j : Fin n, c j * (y j.succ.castSucc : ZMod p)) *
        (x (Fin.last (n + 1)) : ZMod p)
  map_zero' := by simp
  map_add' a b := by
    simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]; ring

/-- Definitional unfolding of `NumberTheory.fiberChar`. -/
theorem fiberChar_def {p n : ℕ} (y : Fin (n + 2) → ℤ) (c : Fin n → ZMod p) :
    fiberChar y c =
      { toFun := fun x ↦ (x 0 : ZMod p) +
          (∑ j : Fin n, c j * (x j.succ.castSucc : ZMod p)) -
          ((y 0 : ZMod p) + ∑ j : Fin n, c j * (y j.succ.castSucc : ZMod p)) *
            (x (Fin.last (n + 1)) : ZMod p)
        map_zero' := (fiberChar y c).map_zero'
        map_add' := (fiberChar y c).map_add' } :=
  rfl

/-- Evaluation formula for `NumberTheory.fiberChar`. -/
@[simp, grind =]
lemma fiberChar_apply {p n : ℕ} (y : Fin (n + 2) → ℤ) (c : Fin n → ZMod p)
    (x : Fin (n + 2) → ℤ) :
    fiberChar y c x = (x 0 : ZMod p) +
      (∑ j : Fin n, c j * (x j.succ.castSucc : ZMod p)) -
      ((y 0 : ZMod p) + ∑ j : Fin n, c j * (y j.succ.castSucc : ZMod p)) *
        (x (Fin.last (n + 1)) : ZMod p) :=
  rfl

/-- `fiberChar (fiberOneCoords hp hS) c` vanishes on `fiberOneCoords hp hS`. -/
lemma fiberChar_fiberOneCoords {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e)
    (c : Fin n → ZMod p) :
    fiberChar (fiberOneCoords hp hS) c (fiberOneCoords hp hS) = 0 := by
  rw [fiberChar_apply, fiberOneCoords_last]; simp

/-- `fiberChar y c` evaluates to `1` on the initial basis vector `e₀`. -/
lemma fiberChar_single_zero {p n : ℕ} (y : Fin (n + 2) → ℤ) (c : Fin n → ZMod p) :
    fiberChar y c (Pi.single 0 (1 : ℤ)) = 1 := by
  rw [fiberChar_apply]; simp

/-- `fiberChar y c` is surjective onto `ZMod p`. -/
lemma fiberChar_surjective {p n : ℕ} (y : Fin (n + 2) → ℤ) (c : Fin n → ZMod p) :
    Function.Surjective (fiberChar y c) := fun a ↦ by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  refine ⟨k • Pi.single 0 (1 : ℤ), ?_⟩
  rw [map_zsmul, fiberChar_single_zero, zsmul_one]

/-- Kernel sublattice `(p : ℤ) • B (ker (fiberChar y c))` inside `(p : ℤ) • S`. -/
noncomputable def fiberKernelSubgroup {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e)
    (c : Fin n → ZMod p) : AddSubgroup (Fin (n + 2) → ℤ) :=
  ((fiberChar (fiberOneCoords hp hS) c).ker.map
    (fiberBasisMatrix hp hS).mulVecLin.toAddMonoidHom).map (zsmulAddGroupHom (p : ℤ))

/-- Definitional unfolding of `NumberTheory.fiberKernelSubgroup`. -/
theorem fiberKernelSubgroup_def {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e)
    (c : Fin n → ZMod p) :
    fiberKernelSubgroup hp hS c =
      ((fiberChar (fiberOneCoords hp hS) c).ker.map
        (fiberBasisMatrix hp hS).mulVecLin.toAddMonoidHom).map (zsmulAddGroupHom (p : ℤ)) :=
  rfl

/-- Membership characterization for `NumberTheory.fiberKernelSubgroup`. -/
@[simp, grind =]
lemma mem_fiberKernelSubgroup {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e)
    {c : Fin n → ZMod p} {u : Fin (n + 2) → ℤ} :
    u ∈ fiberKernelSubgroup hp hS c ↔
      ∃ x : Fin (n + 2) → ℤ, fiberChar (fiberOneCoords hp hS) c x = 0 ∧
        u = (p : ℤ) • (fiberBasisMatrix hp hS *ᵥ x) := by
  simp only [fiberKernelSubgroup, AddSubgroup.mem_map, AddMonoidHom.mem_ker,
    LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, zsmulAddGroupHom_apply]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨fiberBasisMatrix hp hS *ᵥ x, ⟨x, hx, rfl⟩, rfl⟩

/-- `fiberKernelSubgroup hp hS c` is contained in `(p : ℤ) • S`. -/
lemma fiberKernelSubgroup_le_pSMul {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e)
    (c : Fin n → ZMod p) :
    fiberKernelSubgroup hp hS c ≤ S.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ)) := by
  intro _ hmem
  obtain ⟨x, _, rfl⟩ := (mem_fiberKernelSubgroup hp hS).mp hmem
  exact ⟨fiberBasisMatrix hp hS *ᵥ x,
    intLatticeSubgroup_fiberBasisMatrix hp hS ▸ Matrix.mem_intLatticeSubgroup_iff.mpr ⟨x, rfl⟩,
    rfl⟩

/-- Relative index of `fiberKernelSubgroup hp hS c` inside `(p : ℤ) • S` equals `p`. -/
lemma fiberKernelSubgroup_relIndex_pSMul {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e)
    (c : Fin n → ZMod p) :
    (fiberKernelSubgroup hp hS c).relIndex
      (S.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ))) = p := by
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  let B := fiberBasisMatrix hp hS
  have hB_lat := intLatticeSubgroup_fiberBasisMatrix hp hS
  have hinjB := fiberBasisMatrix_mulVecLin_injective hp hS
  let pS := S.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ))
  let eB : (Fin (n + 2) → ℤ) →+ pS :=
    ((zsmulAddGroupHom (p : ℤ)).comp B.mulVecLin.toAddMonoidHom).codRestrict pS fun x ↦
      ⟨B *ᵥ x, hB_lat ▸ Matrix.mem_intLatticeSubgroup_iff.mpr ⟨x, rfl⟩, rfl⟩
  have heB_bij : Function.Bijective eB := by
    refine ⟨fun x₁ x₂ h ↦ hinjB (funext fun i ↦ mul_left_cancel₀ hpZ ?_),
        fun ⟨v, s, hs, hsv⟩ ↦ ?_⟩
    · have h1 := congrFun (congrArg Subtype.val h) i
      change (p : ℤ) * (B *ᵥ x₁) i = (p : ℤ) * (B *ᵥ x₂) i at h1
      exact h1
    · obtain ⟨x, rfl⟩ := Matrix.mem_intLatticeSubgroup_iff.mp (hB_lat ▸ hs)
      exact ⟨x, Subtype.ext hsv⟩
  let eqB := AddEquiv.ofBijective eB heB_bij
  let qHom : pS →+ ZMod p := (fiberChar (fiberOneCoords hp hS) c).comp eqB.symm.toAddMonoidHom
  have hq_surj : Function.Surjective qHom :=
    (fiberChar_surjective (fiberOneCoords hp hS) c).comp eqB.symm.surjective
  have hq_ker : qHom.ker = (fiberKernelSubgroup hp hS c).addSubgroupOf pS := by
    ext v
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    change fiberChar (fiberOneCoords hp hS) c (eqB.symm v) = 0 ↔ v.1 ∈ fiberKernelSubgroup hp hS c
    constructor
    · intro hv
      refine ⟨B *ᵥ (eqB.symm v), ⟨eqB.symm v, hv, rfl⟩, ?_⟩
      exact congrArg Subtype.val (eqB.apply_symm_apply v)
    · rintro ⟨_, ⟨x, hx, rfl⟩, hvx⟩
      have hv_eq : eqB.symm v = x := (eqB.symm_apply_eq).mpr (Subtype.ext hvx.symm)
      rw [hv_eq]
      exact hx
  change Nat.card (pS ⧸ (fiberKernelSubgroup hp hS c).addSubgroupOf pS) = p
  rw [← hq_ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective qHom hq_surj).toEquiv,
    Nat.card_zmod]

/-- Explicit subring in the fiber of `liuQuotientSubring` over `S` indexed by
`c : Fin n → ZMod p`. -/
noncomputable def liuFiberSubring {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e)
    (c : Fin n → ZMod p) : Subring (Fin (n + 2) → ℤ) where
  carrier := {v : Fin (n + 2) → ℤ |
    ∃ m : ℤ, ∃ u ∈ fiberKernelSubgroup hp hS c, v = m • (1 : Fin (n + 2) → ℤ) + u}
  zero_mem' := ⟨0, 0, (fiberKernelSubgroup hp hS c).zero_mem, by simp⟩
  one_mem' := ⟨1, 0, (fiberKernelSubgroup hp hS c).zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m₁, u₁, hu₁, rfl⟩ ⟨m₂, u₂, hu₂, rfl⟩
    exact ⟨m₁ + m₂, u₁ + u₂, (fiberKernelSubgroup hp hS c).add_mem hu₁ hu₂,
      by rw [add_smul]; abel⟩
  neg_mem' := by
    rintro _ ⟨m, u, hu, rfl⟩
    exact ⟨-m, -u, (fiberKernelSubgroup hp hS c).neg_mem hu, by rw [neg_smul]; abel⟩
  mul_mem' := by
    rintro _ _ ⟨m₁, u₁, hu₁, rfl⟩ ⟨m₂, u₂, hu₂, rfl⟩
    have hB_lat := intLatticeSubgroup_fiberBasisMatrix hp hS
    obtain ⟨s₁, hs₁, hs₁_eq⟩ := fiberKernelSubgroup_le_pSMul hp hS c hu₁
    obtain ⟨s₂, hs₂, hs₂_eq⟩ := fiberKernelSubgroup_le_pSMul hp hS c hu₂
    have hprod : u₁ * u₂ ∈ fiberKernelSubgroup hp hS c := by
      have hmul_lat : s₁ * s₂ ∈ Matrix.intLatticeSubgroup (fiberBasisMatrix hp hS) :=
        hB_lat.symm ▸ (S.mul_mem hs₁ hs₂ : s₁ * s₂ ∈ S.toAddSubgroup)
      obtain ⟨z, hz⟩ := Matrix.mem_intLatticeSubgroup_iff.mp hmul_lat
      refine (mem_fiberKernelSubgroup hp hS).mpr ⟨(p : ℤ) • z, ?_, ?_⟩
      · rw [map_zsmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
      · rw [← hs₁_eq, ← hs₂_eq]; ext i
        have hzi := congrFun hz i
        simp only [zsmulAddGroupHom_apply, Matrix.mulVec_smul, Pi.smul_apply, Pi.mul_apply,
          smul_eq_mul] at hzi ⊢
        rw [hzi]; ring
    refine ⟨m₁ * m₂, m₁ • u₂ + m₂ • u₁ + u₁ * u₂,
      (fiberKernelSubgroup hp hS c).add_mem
        ((fiberKernelSubgroup hp hS c).add_mem
          ((fiberKernelSubgroup hp hS c).zsmul_mem hu₂ m₁)
          ((fiberKernelSubgroup hp hS c).zsmul_mem hu₁ m₂)) hprod, ?_⟩
    ext i; simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]; ring

/-- Definitional unfolding of `NumberTheory.liuFiberSubring`. -/
theorem liuFiberSubring_def {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e)
    (c : Fin n → ZMod p) :
    (liuFiberSubring hp hS c : Set (Fin (n + 2) → ℤ)) =
      {v : Fin (n + 2) → ℤ |
        ∃ m : ℤ, ∃ u ∈ fiberKernelSubgroup hp hS c, v = m • (1 : Fin (n + 2) → ℤ) + u} :=
  rfl

/-- Membership characterization for `NumberTheory.liuFiberSubring`. -/
@[simp, grind =]
lemma mem_liuFiberSubring {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e)
    {c : Fin n → ZMod p} {v : Fin (n + 2) → ℤ} :
    v ∈ liuFiberSubring hp hS c ↔
      ∃ m : ℤ, ∃ u ∈ fiberKernelSubgroup hp hS c, v = m • (1 : Fin (n + 2) → ℤ) + u :=
  Iff.rfl

/-- `liuFiberSubring hp hS c` is contained in `oneAddSMul p S`. -/
lemma liuFiberSubring_le_oneAddSMul {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e)
    (c : Fin n → ZMod p) :
    liuFiberSubring hp hS c ≤ oneAddSMul p S := by
  intro _ hv
  obtain ⟨m, u, hu, rfl⟩ := (mem_liuFiberSubring hp hS).mp hv
  obtain ⟨s, hs, rfl⟩ := fiberKernelSubgroup_le_pSMul hp hS c hu
  exact mem_oneAddSMul.mpr ⟨m, s, hs, rfl⟩

/-- `fiberKernelSubgroup hp hS c` equals the intersection of `liuFiberSubring hp hS c` with
`(p : ℤ) • S`. -/
lemma mem_fiberKernelSubgroup_iff_mem_liuFiberSubring_and_pSMul {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e)
    (c : Fin n → ZMod p) (u : Fin (n + 2) → ℤ) :
    u ∈ fiberKernelSubgroup hp hS c ↔
      u ∈ liuFiberSubring hp hS c ∧ u ∈ S.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ)) := by
  refine ⟨fun hu ↦ ⟨(mem_liuFiberSubring hp hS).mpr ⟨0, u, hu, by simp⟩,
    fiberKernelSubgroup_le_pSMul hp hS c hu⟩, ?_⟩
  rintro ⟨hL, ⟨s, hs, hs_eq⟩⟩
  obtain ⟨m, u', hu', rfl⟩ := (mem_liuFiberSubring hp hS).mp hL
  obtain ⟨s', hs', hs'_eq⟩ := fiberKernelSubgroup_le_pSMul hp hS c hu'
  have hm_dvd : (p : ℤ) ∣ m := by
    have hsub : m • (1 : Fin (n + 2) → ℤ) = (p : ℤ) • (s - s') := by
      ext i
      have hi1 := congrFun hs_eq i
      have hi2 := congrFun hs'_eq i
      change (p : ℤ) * s i = m * 1 + u' i at hi1
      change (p : ℤ) * s' i = u' i at hi2
      simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.sub_apply]
      linarith
    have h0 := congrFun hsub 0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at h0
    exact ⟨(s - s') 0, h0⟩
  rcases hm_dvd with ⟨k, rfl⟩
  obtain ⟨x, hx, rfl⟩ := (mem_fiberKernelSubgroup hp hS).mp hu'
  refine (mem_fiberKernelSubgroup hp hS).mpr ⟨k • fiberOneCoords hp hS + x, ?_, ?_⟩
  · rw [map_add, map_zsmul, fiberChar_fiberOneCoords, smul_zero, zero_add]; exact hx
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, fiberBasisMatrix_mulVec_fiberOneCoords]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    ring

/-- Relative index of `fiberKernelSubgroup hp hS c` inside `liuFiberSubring hp hS c` equals `p`. -/
lemma fiberKernelSubgroup_relIndex_liuFiberSubring {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e)
    (c : Fin n → ZMod p) :
    (fiberKernelSubgroup hp hS c).relIndex (liuFiberSubring hp hS c).toAddSubgroup = p := by
  let M := fiberKernelSubgroup hp hS c
  let Lc := liuFiberSubring hp hS c
  let ψ₂ : ℤ →+ Lc.toAddSubgroup ⧸ M.addSubgroupOf Lc.toAddSubgroup :=
    { toFun := fun m ↦ QuotientAddGroup.mk ⟨m • (1 : Fin (n + 2) → ℤ),
        (mem_liuFiberSubring hp hS).mpr ⟨m, 0, M.zero_mem, by simp⟩⟩
      map_zero' := by simp [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      map_add' := fun a b ↦ by rw [← QuotientAddGroup.mk_add]; congr 1; ext i; simp }
  have hψ₂_surj : Function.Surjective ψ₂ := fun q ↦ by
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      rcases (mem_liuFiberSubring hp hS).mp x.2 with ⟨m, u, hu, hxm⟩
      refine ⟨m, ?_⟩
      symm
      change QuotientAddGroup.mk x = QuotientAddGroup.mk ⟨m • (1 : Fin (n + 2) → ℤ), _⟩
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      have hdiff : -x.1 + m • (1 : Fin (n + 2) → ℤ) = -u := by rw [hxm]; abel
      change -x.1 + m • (1 : Fin (n + 2) → ℤ) ∈ M
      rw [hdiff]; exact M.neg_mem hu
  have hψ₂_ker : ψ₂.ker = AddSubgroup.zmultiples (p : ℤ) := by
    ext m
    rw [AddMonoidHom.mem_ker]
    simp only [ψ₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, Int.mem_zmultiples_iff]
    constructor
    · intro hm
      obtain ⟨s, _, hsm⟩ := fiberKernelSubgroup_le_pSMul hp hS c hm
      have h0 := congrFun hsm 0
      simp only [zsmulAddGroupHom_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at h0
      exact ⟨s 0, h0.symm⟩
    · rintro ⟨k, rfl⟩
      refine (mem_fiberKernelSubgroup hp hS).mpr ⟨k • fiberOneCoords hp hS, ?_, ?_⟩
      · rw [map_zsmul, fiberChar_fiberOneCoords, smul_zero]
      · ext i
        have hyi := congrFun (fiberBasisMatrix_mulVec_fiberOneCoords hp hS) i
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul, hyi, Pi.one_apply]
        ring
  change Nat.card (Lc.toAddSubgroup ⧸ M.addSubgroupOf Lc.toAddSubgroup) = p
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ₂ hψ₂_surj).symm.toEquiv,
    hψ₂_ker, ← AddSubgroup.index_eq_card, Int.index_zmultiples, Int.natAbs_natCast]

/-- Every `liuFiberSubring hp hS c` belongs to the fiber of `liuQuotientSubring` over `S`. -/
theorem liuFiberSubring_mem_fiber {p n e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 2) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e)
    (c : Fin n → ZMod p) :
    (liuFiberSubring hp hS c).toAddSubgroup.index = p ^ (e + (n + 2)) ∧
      (liuFiberSubring hp hS c).IsIrreducible p ∧
      ((liuFiberSubring hp hS c).map (projTailRingHom (n + 1))).IsFullAt p ∧
      (p : ℤ) • Pi.single 0 (1 : ℤ) ∉ liuFiberSubring hp hS c ∧
      invPMultipleSubgroup p (tauSubring p (liuFiberSubring hp hS c)) = S.toAddSubgroup := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hS_fin : S.toAddSubgroup.FiniteIndex :=
    AddSubgroup.finiteIndex_iff.mpr (hS.symm ▸ (pow_pos hp.pos e).ne')
  let B := fiberBasisMatrix hp hS
  have hB_HNF := fiberBasisMatrix_isColHermiteNormalForm hp hS
  have hB_lat := intLatticeSubgroup_fiberBasisMatrix hp hS
  have hinjB := fiberBasisMatrix_mulVecLin_injective hp hS
  let φ := fiberChar (fiberOneCoords hp hS) c
  let pS := S.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ))
  let M := fiberKernelSubgroup hp hS c
  let Lc := liuFiberSubring hp hS c
  have hM_le_Lc : M ≤ Lc.toAddSubgroup := fun u hu ↦
    (mem_liuFiberSubring hp hS).mpr ⟨0, u, hu, by simp⟩
  have hM_index : M.index = p ^ (e + (n + 3)) := by
    have ht := AddSubgroup.relIndex_mul_index (fiberKernelSubgroup_le_pSMul hp hS c)
    have hpS_idx : pS.index = p ^ (e + (n + 2)) := by
      have ht2 := AddSubgroup.relIndex_mul_index (H := pS) (K := S.toAddSubgroup)
        (fun _ ⟨s, hs, h⟩ ↦ h ▸ S.zsmul_mem hs (p : ℤ))
      rw [pSMul_relIndex_in_subring hp.pos S hS_fin, hS, ← pow_add, add_comm (n + 2) e] at ht2
      exact ht2.symm
    rw [fiberKernelSubgroup_relIndex_pSMul hp hS c, hpS_idx, ← pow_succ'] at ht
    exact ht.symm
  have hLc_idx : Lc.toAddSubgroup.index = p ^ (e + (n + 2)) := by
    have ht := AddSubgroup.relIndex_mul_index hM_le_Lc
    rw [fiberKernelSubgroup_relIndex_liuFiberSubring hp hS c, hM_index,
      show e + (n + 3) = (e + (n + 2)) + 1 by omega, pow_succ'] at ht
    exact mul_left_cancel₀ hp.ne_zero ht
  have hLc_irr : Lc.IsIrreducible p := fun x hx i j ↦
    oneAddSMul_isIrreducible p S x (liuFiberSubring_le_oneAddSMul hp hS c hx) i j
  have hLc_proj : Lc.map (projTailRingHom (n + 1)) =
      oneAddSMul p (S.map (projTailRingHom (n + 1))) := by
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨m, s, hs, rfl⟩ := mem_oneAddSMul.mp (liuFiberSubring_le_oneAddSMul hp hS c hv)
      refine mem_oneAddSMul.mpr ⟨m, projTailRingHom (n + 1) s, ⟨s, hs, rfl⟩, ?_⟩
      ext i; simp
    · rintro _ ⟨m, _, ⟨s, hs, rfl⟩, rfl⟩
      have hs_lat : s ∈ Matrix.intLatticeSubgroup B := hB_lat.symm ▸ (hs : s ∈ S.toAddSubgroup)
      obtain ⟨x, hx⟩ := Matrix.mem_intLatticeSubgroup_iff.mp hs_lat
      let a : ℤ := (φ x).val
      let x' := x - a • Pi.single 0 (1 : ℤ)
      have hx' : φ x' = 0 := by
        dsimp only [x', a, φ]
        rw [map_sub, map_zsmul, fiberChar_single_zero, zsmul_eq_mul, mul_one, Int.cast_natCast,
          ZMod.natCast_zmod_val, sub_self]
      have hv_mem : m • (1 : Fin (n + 2) → ℤ) + (p : ℤ) • (B *ᵥ x') ∈ Lc :=
        (mem_liuFiberSubring hp hS).mpr
          ⟨m, (p : ℤ) • (B *ᵥ x'), (mem_fiberKernelSubgroup hp hS).mpr ⟨x', hx', rfl⟩, rfl⟩
      refine ⟨m • (1 : Fin (n + 2) → ℤ) + (p : ℤ) • (B *ᵥ x'), hv_mem, ?_⟩
      ext i
      have hB0 : (B *ᵥ (Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ)) i.succ = 0 := by
        have hcol : B *ᵥ (Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ) = B.col 0 := by
          ext r; simp [Matrix.mulVec_single]
        rw [hcol, Matrix.col_apply]
        exact hB_HNF.eq_zero_of_lt (Fin.succ_pos i)
      have hxi := congrFun hx i.succ
      simp only [projTailRingHom_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
        mul_one]
      change m + (p : ℤ) * (B *ᵥ x') i.succ = m + (p : ℤ) * s i.succ
      simp only [x', Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, hB0, mul_zero, sub_zero, hxi]
  have hS_proj_fin : (S.map (projTailRingHom (n + 1))).toAddSubgroup.FiniteIndex := by
    rw [AddSubgroup.finiteIndex_iff]
    have hdvd : (S.map (projTailRingHom (n + 1))).toAddSubgroup.index ∣ S.toAddSubgroup.index :=
      AddSubgroup.index_map_dvd (H := S.toAddSubgroup)
        (f := (projTailRingHom (n + 1)).toAddMonoidHom) (projTailRingHom_surjective (n + 1))
    intro h0
    rw [h0, zero_dvd_iff, hS] at hdvd
    exact (pow_ne_zero _ hp.ne_zero) hdvd
  have hLc_full : (Lc.map (projTailRingHom (n + 1))).IsFullAt p := by
    rw [hLc_proj]; exact oneAddSMul_isFullAt hp.pos _ hS_proj_fin
  have hLc_not : (p : ℤ) • Pi.single 0 (1 : ℤ) ∉ Lc := by
    intro hmem
    have hpS_mem : (p : ℤ) • Pi.single 0 (1 : ℤ) ∈ pS := by
      obtain ⟨s, hs, hs_eq⟩ := mem_pMultipleSubgroup_oneAddSMul.mp
        (mem_pMultipleSubgroup.mpr ⟨liuFiberSubring_le_oneAddSMul hp hS c hmem, fun i ↦ by
          induction i using Fin.cases <;> simp⟩)
      exact ⟨s, hs, hs_eq.symm⟩
    have hmem_M : (p : ℤ) • Pi.single 0 (1 : ℤ) ∈ M :=
      (mem_fiberKernelSubgroup_iff_mem_liuFiberSubring_and_pSMul hp hS c _).mpr ⟨hmem, hpS_mem⟩
    obtain ⟨x, hx, hBx⟩ := (mem_fiberKernelSubgroup hp hS).mp hmem_M
    have hBx1 : B *ᵥ x = Pi.single 0 (1 : ℤ) := funext fun i ↦ mul_left_cancel₀ hpZ (by
      have hi := congrFun hBx i
      simpa [Pi.smul_apply, smul_eq_mul] using hi.symm)
    have hzero : ∀ r : Fin (n + 2), 0 < r → (Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ) r = 0 :=
      fun r hr ↦ by rw [Pi.single_eq_of_ne hr.ne']
    have hdvd := (hB_HNF.isUpperTriangular.mem_intLatticeSubgroup_iff_of_pos_eq_zero
      (fun i ↦ (hB_HNF.diag_pos i).ne') hzero).mp
      (Matrix.mem_intLatticeSubgroup_iff.mpr ⟨x, hBx1⟩)
    simp only [Pi.single_eq_same] at hdvd
    have hB00 : B 0 0 = 1 := Int.eq_one_of_dvd_one (hB_HNF.diag_pos 0).le hdvd
    have hx_e0 : B *ᵥ x = B *ᵥ Pi.single 0 (1 : ℤ) := by
      rw [hBx1]; ext r; induction r using Fin.cases with
      | zero => simp [Matrix.mulVec_single, hB00]
      | succ r' =>
        rw [Pi.single_eq_of_ne (Fin.succ_ne_zero r')]
        simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
        exact (hB_HNF.eq_zero_of_lt (Fin.succ_pos r')).symm
    have hx_eq : x = Pi.single 0 (1 : ℤ) := hinjB hx_e0
    have h01 : (0 : ZMod p) = 1 := by rw [← hx, hx_eq, fiberChar_single_zero]
    have hval := congrArg ZMod.val h01
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt] at hval
    exact Nat.zero_ne_one hval
  have hS_le_inv : S.toAddSubgroup ≤ invPMultipleSubgroup p (tauSubring p Lc) := by
    intro s hs
    rw [Subring.mem_toAddSubgroup] at hs
    rw [mem_invPMultipleSubgroup, mem_tauSubring]
    have hs_lat : s ∈ Matrix.intLatticeSubgroup B := hB_lat.symm ▸ hs
    obtain ⟨x, hx⟩ := Matrix.mem_intLatticeSubgroup_iff.mp hs_lat
    let a : ℤ := (φ x).val
    let x' := x - a • Pi.single 0 (1 : ℤ)
    have hx' : φ x' = 0 := by
      dsimp only [x', a, φ]
      rw [map_sub, map_zsmul, fiberChar_single_zero, zsmul_eq_mul, mul_one, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    have hl_mem : (p : ℤ) • (B *ᵥ x') ∈ Lc := (mem_liuFiberSubring hp hS).mpr
      ⟨0, (p : ℤ) • (B *ᵥ x'), (mem_fiberKernelSubgroup hp hS).mpr ⟨x', hx', rfl⟩, by simp⟩
    have hB0_vec : B *ᵥ (Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ) = B.col 0 :=
      funext fun r ↦ by simp [Matrix.mulVec_single]
    have hBcol0_0 : B.col 0 0 = B 0 0 := rfl
    have hBcol0_succ : ∀ r' : Fin (n + 1), B.col 0 r'.succ = 0 := fun r' ↦
      hB_HNF.eq_zero_of_lt (Fin.succ_pos r')
    have hpa_mem : ((p : ℤ) * ((p : ℤ) * a * B 0 0)) • Pi.single 0 (1 : ℤ) ∈ Lc := by
      have hker_pa : φ (((p : ℤ) * a) • Pi.single 0 (1 : ℤ)) = 0 := by
        dsimp only [φ]
        rw [map_zsmul, fiberChar_single_zero, zsmul_eq_mul, mul_one, Int.cast_mul,
          Int.cast_natCast, ZMod.natCast_self, zero_mul]
      have hu_mem : (p : ℤ) • (B *ᵥ (((p : ℤ) * a) • Pi.single 0 (1 : ℤ))) ∈ M :=
        (mem_fiberKernelSubgroup hp hS).mpr ⟨_, hker_pa, rfl⟩
      have hu_eq : ((p : ℤ) * ((p : ℤ) * a * B 0 0)) • (Pi.single 0 (1 : ℤ) : Fin (n + 2) → ℤ) =
          (p : ℤ) • (B *ᵥ (((p : ℤ) * a) • Pi.single 0 (1 : ℤ))) := by
        rw [Matrix.mulVec_smul, hB0_vec]
        ext r; induction r using Fin.cases with
        | zero =>
          simp only [Pi.smul_apply, smul_eq_mul, hBcol0_0, Pi.single_eq_same, mul_one]
        | succ r' =>
          simp only [Pi.smul_apply, smul_eq_mul, hBcol0_succ r', mul_zero,
            Pi.single_eq_of_ne (Fin.succ_ne_zero r')]
      rw [hu_eq]
      exact (mem_liuFiberSubring hp hS).mpr ⟨0, _, hu_mem, by simp⟩
    refine ⟨(p : ℤ) • (B *ᵥ x'), hl_mem, (p : ℤ) * a * B 0 0, hpa_mem, ?_⟩
    have hs_eq : s = B *ᵥ x := hx.symm
    rw [hs_eq]
    dsimp only [x']
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hB0_vec]
    ext r; induction r using Fin.cases with
    | zero =>
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, hBcol0_0,
        Pi.single_eq_same, mul_one]; ring
    | succ r' =>
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, hBcol0_succ r',
        mul_zero, sub_zero, Pi.single_eq_of_ne (Fin.succ_ne_zero r'), add_zero]
  have hinv_eq : invPMultipleSubgroup p (tauSubring p Lc) = S.toAddSubgroup := by
    have hidx_inv := liuQuotientSubring_index hp hLc_idx hLc_irr hLc_full hLc_not
    rw [liuQuotientSubring_toAddSubgroup] at hidx_inv
    have hmul := AddSubgroup.relIndex_mul_index hS_le_inv
    rw [hS, ← hidx_inv] at hmul
    have hrel1 : S.toAddSubgroup.relIndex (invPMultipleSubgroup p (tauSubring p Lc)) = 1 :=
      Nat.mul_right_cancel (hidx_inv ▸ pow_pos hp.pos e)
        (hmul.trans (one_mul _).symm)
    exact (le_antisymm hS_le_inv (AddSubgroup.relIndex_eq_one.mp hrel1)).symm
  exact ⟨hLc_idx, hLc_irr, hLc_full, hLc_not, hinv_eq⟩

end FiberConstruction

end NumberTheory
