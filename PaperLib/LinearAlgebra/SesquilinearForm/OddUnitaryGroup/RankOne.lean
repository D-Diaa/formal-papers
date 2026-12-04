module

public import PaperLib.LinearAlgebra.SesquilinearForm.OddUnitaryGroup.Hyperbolic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Rank-One Generation of Odd Elementary Hyperbolic Groups and Concrete Witnesses

This module proves Petrov's rank-one generation theorem for `EU_{2m}(R, L₀)` and establishes
concrete integral and Gaussian-integer hyperbolic witnesses:

1. **Maximal parameter splitting (`PaperLib.OddUnitary.hypSpaceParam_max`)**:
   `hypSpaceParam m (max hB₀)` equals
   `OddFormParameter.max (hypSpaceForm_isAntiHermitian σ m hB₀)`, and
   `OddHyperbolicGroup m (OddFormParameter.max hB₀)` equals `isometryGroup (hypSpaceForm σ m B₀)`.
2. **Short-root shift identities and rank-one generation (Petrov Proposition 1)**:
   `esdTransvection_hypBasis_inl_zero`, `esdTransvection_hypBasis_inr_zero`,
   `esdTransvection_hypBasis_inr_zero_comm`, `rankOneGenSubgroup`, `shortRootOneGenSubgroup`,
   `weylSwapOne`, and `elementaryHyperbolicGroup_eq_rankOneGenSubgroup` /
   `elementaryHyperbolicGroup_eq_shortRootOneGenSubgroup`.
3. **Integral and Gaussian-integer hyperbolic witnesses**: odd orthogonal spaces over `ℤ` (`d = 1`
   and `d = 2`), the symplectic plane over `ℤ` (`U₂(ℤ, L_{0,max}) ≃* SL₂(ℤ)`), and twisted
   Gaussian-integer hyperbolic space (`B₀ = (1 - i)`).

## Main declarations

* `PaperLib.OddUnitary.hypSpaceParam_max`,
  `PaperLib.OddUnitary.oddHyperbolicGroup_max_eq_isometryGroup`
* `PaperLib.OddUnitary.esdTransvection_hypBasis_inl_zero`,
  `PaperLib.OddUnitary.esdTransvection_hypBasis_inr_zero`,
  `PaperLib.OddUnitary.esdTransvection_hypBasis_inr_zero_comm`
* `PaperLib.OddUnitary.rankOneGenSubgroup`, `PaperLib.OddUnitary.shortRootOneGenSubgroup`,
  `PaperLib.OddUnitary.weylSwapOne`,
  `PaperLib.OddUnitary.elementaryHyperbolicGroup_eq_rankOneGenSubgroup`,
  `PaperLib.OddUnitary.elementaryHyperbolicGroup_eq_shortRootOneGenSubgroup`
* `PaperLib.OddUnitary.intOrthWitnessOne`, `PaperLib.OddUnitary.intOrthWitnessTwo`,
  `PaperLib.OddUnitary.sympPlaneMatrixEquivSL2`, `PaperLib.OddUnitary.sympPlaneWitnessOne`,
  `PaperLib.OddUnitary.sympPlaneWitnessTwo`, `PaperLib.OddUnitary.gaussianTwistWitnessOne`,
  `PaperLib.OddUnitary.gaussianTwistWitnessTwo`

## References

* V. A. Petrov, *Odd Unitary Groups*, Journal of Mathematical Sciences (2005),
  doi:10.1007/s10958-005-0372-z.
* A. J. Hahn and O. T. O'Meara, *The Classical Groups and K-Theory*, Grundlehren der
  mathematischen Wissenschaften 291, Springer-Verlag (1989), doi:10.1007/978-3-662-13152-7.
* N. Bourbaki, *Algèbre. Chapitre IX*, Springer-Verlag (2007), ISBN 978-3-540-35338-6.
-/

public section

open scoped commutatorElement _root_.Matrix

namespace PaperLib.OddUnitary

private lemma right_smul_eq_ro {R V : Type*} [Ring R] [AddCommGroup V] [Module Rᵐᵒᵖ V]
    (v : V) (r s : R) :
    MulOpposite.op s • (MulOpposite.op r • v) = MulOpposite.op (r * s) • v := by
  rw [← mul_smul, ← MulOpposite.op_mul]

private lemma neg_one_smul_ro {R V : Type*} [Ring R] [AddCommGroup V] [Module Rᵐᵒᵖ V] (v : V) :
    MulOpposite.op (-1 : R) • v = -v := by
  rw [MulOpposite.op_neg, MulOpposite.op_one, neg_smul, one_smul]

private lemma map_neg_one_twist {R : Type*} [Ring R] (σ : Ring.Pseudoinvolution R) (a : R) :
    σ (-1 : R) * σ.invOne * a * (-1 : R) = a := by
  rw [σ.map_neg, neg_mul, σ.map_one_mul_invOne, neg_one_mul, neg_mul_neg, mul_one]

private lemma map_invOne_twist_invOne {R : Type*} [Ring R] (σ : Ring.Pseudoinvolution R) (a : R) :
    σ σ.invOne * σ.invOne * (σ.invOne * a * σ 1) * σ.invOne = a := by
  rw [σ.map_invOne, mul_assoc (σ 1) (σ 1) σ.invOne, σ.map_one_mul_invOne, mul_one]
  calc σ 1 * (σ.invOne * a * σ 1) * σ.invOne
      = (σ 1 * σ.invOne) * a * (σ 1 * σ.invOne) := by simp only [mul_assoc]
    _ = a := by rw [σ.map_one_mul_invOne, one_mul, mul_one]

private lemma map_invOne_twist {R : Type*} [Ring R] (σ : Ring.Pseudoinvolution R) (a : R) :
    σ σ.invOne * σ.invOne * a * σ.invOne = σ 1 * a * σ.invOne := by
  rw [σ.map_invOne, mul_assoc (σ 1) (σ 1) σ.invOne, σ.map_one_mul_invOne, mul_one]

/-! ### Section 1: Maximal Parameter Splitting on `ℍ^m ⊕ V₀` -/

section MaximalSplitting

variable {R : Type*} [Ring R] {σ : Ring.Pseudoinvolution R}
variable {V₀ : Type*} [AddCommGroup V₀] [Module Rᵐᵒᵖ V₀] {B₀ : σ.SesqForm V₀}

/-- Membership characterization for `PaperLib.OddUnitary.hypSpaceParam`. -/
@[grind =]
theorem mem_hypSpaceParam_iff {m : ℕ} {hB₀ : B₀.IsAntiHermitian}
    (L₀ : OddFormParameter hB₀) {ζ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)} :
    ζ ∈ hypSpaceParam m L₀ ↔ ∃ r₁ r₂ : R, ζ.scalar = r₁ + r₂ ∧
      (⟨ζ.vec.1, r₁⟩ : Heisenberg (hypSumForm_isAntiHermitian σ m)) ∈ hypSumParam σ m ∧
      (⟨ζ.vec.2, r₂⟩ : Heisenberg hB₀) ∈ L₀ :=
  OddFormParameter.mem_prod_iff (hypSumParam σ m) L₀
    (ζ := (⟨ζ.vec, ζ.scalar⟩ : Heisenberg ((hypSumForm_isAntiHermitian σ m).prod hB₀)))

/-- Every vector of `ℍ^m` is even in `hypSumParam σ m`. -/
theorem evenVectors_hypSumParam (σ : Ring.Pseudoinvolution R) (m : ℕ) :
    (hypSumParam σ m).evenVectors = ⊤ :=
  eq_top_iff.mpr fun u _ ↦ (OddFormParameter.mem_evenVectors_iff _).mpr
    ⟨∑ i : Fin m, σ (u i).1 * σ.invOne * (u i).2, (mem_hypSumParam_iff σ m).mpr ⟨0, by simp⟩⟩

/-- On `ℍ^m ⊕ V₀`, `hypSpaceParam m (OddFormParameter.max hB₀)` coincides with
`OddFormParameter.max (hypSpaceForm_isAntiHermitian σ m hB₀)`. -/
theorem hypSpaceParam_max {m : ℕ} (hB₀ : B₀.IsAntiHermitian) :
    hypSpaceParam m (OddFormParameter.max hB₀) =
      OddFormParameter.max (hypSpaceForm_isAntiHermitian σ m hB₀) := by
  refine le_antisymm le_top fun ζ hζ ↦ ?_
  let r₁ : R := ∑ i : Fin m, σ (ζ.vec.1 i).1 * σ.invOne * (ζ.vec.1 i).2
  have h₁ : (⟨ζ.vec.1, r₁⟩ : Heisenberg (hypSumForm_isAntiHermitian σ m)) ∈
      hypSumParam σ m := (mem_hypSumParam_iff σ m).mpr ⟨0, by simp [r₁]⟩
  have htr₁ := (hypSumParam σ m).trace_eq_zero_of_mem h₁
  have htr := (OddFormParameter.max (hypSpaceForm_isAntiHermitian σ m hB₀)).trace_eq_zero_of_mem hζ
  rw [Heisenberg.trace_mk] at htr₁; rw [Heisenberg.trace_def, hypSpaceForm_apply] at htr
  have h₂ : (⟨ζ.vec.2, ζ.scalar - r₁⟩ : Heisenberg hB₀) ∈ OddFormParameter.max hB₀ := by
    rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk, map_sub]
    calc (ζ.scalar - r₁) - (σ ζ.scalar - σ r₁) - B₀ ζ.vec.2 ζ.vec.2
        = (ζ.scalar - σ ζ.scalar - (hypSumForm σ m ζ.vec.1 ζ.vec.1 + B₀ ζ.vec.2 ζ.vec.2)) -
            (r₁ - σ r₁ - hypSumForm σ m ζ.vec.1 ζ.vec.1) := by abel
      _ = 0 := by rw [htr, htr₁, sub_zero]
  exact (mem_hypSpaceParam_iff (OddFormParameter.max hB₀)).mpr
    ⟨r₁, ζ.scalar - r₁, (add_sub_cancel r₁ ζ.scalar).symm, h₁, h₂⟩

/-- `Group (hypSpaceParam m (OddFormParameter.max hB₀))` coincides with `isometryGroup`. -/
theorem group_hypSpaceParam_max_eq_isometryGroup {m : ℕ} (hB₀ : B₀.IsAntiHermitian) :
    Group (hypSpaceParam m (OddFormParameter.max hB₀)) = isometryGroup (hypSpaceForm σ m B₀) := by
  rw [hypSpaceParam_max hB₀, group_max_eq_isometryGroup]

/-- For `OddFormParameter.max hB₀`, `OddHyperbolicGroup m` equals `isometryGroup`. -/
theorem oddHyperbolicGroup_max_eq_isometryGroup {m : ℕ} (hB₀ : B₀.IsAntiHermitian) :
    OddHyperbolicGroup m (OddFormParameter.max hB₀) = isometryGroup (hypSpaceForm σ m B₀) :=
  congrArg (fun S : Subgroup _ ↦ (S : Type _)) (group_hypSpaceParam_max_eq_isometryGroup hB₀)

end MaximalSplitting

/-! ### Section 2: Short-Root Shift Identities, Weyl Swaps, and Rank-One Generation -/

section RankOneGeneration

variable {R : Type*} [Ring R] {σ : Ring.Pseudoinvolution R}
variable {V₀ : Type*} [AddCommGroup V₀] [Module Rᵐᵒᵖ V₀]
variable {B₀ : σ.SesqForm V₀} {hB₀ : B₀.IsAntiHermitian}

private lemma act_mem_hypSpaceParam_of {m : ℕ} (L₀ : OddFormParameter hB₀)
    {v v' : (Fin m → R × R) × V₀} {a b s : R}
    (hva : (⟨v, a⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀)
    (hv : MulOpposite.op s • v = v') (hb : σ s * σ.invOne * a * s = b) :
    (⟨v', b⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀ := by
  have hact : (⟨v, a⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)).act s =
      ⟨v', b⟩ := Heisenberg.ext (by rw [Heisenberg.act_vec, hv]) (by rw [Heisenberg.act_scalar, hb])
  exact hact ▸ (hypSpaceParam m L₀).act_mem hva s

private lemma neg_mem_hypSpaceParam {m : ℕ} (L₀ : OddFormParameter hB₀)
    {v : (Fin m → R × R) × V₀} {a : R}
    (hva : (⟨v, a⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀) :
    (⟨-v, a⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀ :=
  act_mem_hypSpaceParam_of L₀ hva (neg_one_smul_ro v) (map_neg_one_twist σ a)

private lemma act_invOne_mem_hypSpaceParam {m : ℕ} (L₀ : OddFormParameter hB₀)
    {v : (Fin m → R × R) × V₀} {a : R}
    (hva : (⟨v, a⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀) :
    (⟨MulOpposite.op σ.invOne • v, σ 1 * a * σ.invOne⟩ :
        Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀ :=
  act_mem_hypSpaceParam_of L₀ hva rfl (map_invOne_twist σ a)

/-- Short-root shift identity at `e_1`: `T_{e_1, v}(a) = T_1(-v, a)`. -/
theorem esdTransvection_hypBasis_inl_zero {m : ℕ} [NeZero m] (L₀ : OddFormParameter hB₀)
    {v : (Fin m → R × R) × V₀} {a : R}
    (hv : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) v = 0)
    (hva : (⟨v, a⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀) :
    esdTransvection (hypSpaceParam m L₀) (hypBasis_mem_hypSpaceParam L₀ (Sum.inl 0)) hva hv =
      shortRootTransvection L₀ (Sum.inl 0) (-v) a
        (by rw [(hypSpaceForm σ m B₀).map_neg_right, hv, neg_zero])
        (by
          have h := (hypSpaceParam m L₀).act_mem hva (-1 : R)
          rw [Heisenberg.act_def, neg_one_smul_ro, map_neg_one_twist] at h; exact h) := by
  refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
  rw [esdTransvection_apply, shortRootTransvection_apply, Sum.swap_inl, hypEps_inr,
    neg_one_smul_ro, neg_neg, map_neg_one_twist]

/-- Short-root shift identity at `e_{-1}`:
`T_{e_{-1}, v}(a) = T_{-1}(v · σ 1, σ.invOne * a * σ 1)`. -/
theorem esdTransvection_hypBasis_inr_zero {m : ℕ} [NeZero m] (L₀ : OddFormParameter hB₀)
    {v : (Fin m → R × R) × V₀} {a : R}
    (hv : hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0)) v = 0)
    (hva : (⟨v, a⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀) :
    esdTransvection (hypSpaceParam m L₀) (hypBasis_mem_hypSpaceParam L₀ (Sum.inr 0)) hva hv =
      shortRootTransvection L₀ (Sum.inr 0) (MulOpposite.op (σ 1) • v) (σ.invOne * a * σ 1)
        (by rw [(hypSpaceForm σ m B₀).map_smul_right, hv, zero_mul])
        (by simpa [Heisenberg.act_def] using (hypSpaceParam m L₀).act_mem hva (σ 1)) := by
  refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
  rw [esdTransvection_apply, shortRootTransvection_apply, Sum.swap_inr, hypEps_inl,
    right_smul_eq_ro, σ.map_one_mul_invOne, MulOpposite.op_one, one_smul, map_invOne_twist_invOne]

/-- Inverse short-root shift identity at `e_1`: `T_1(v, a) = T_{e_1, -v}(a)`. -/
theorem shortRootTransvection_inl_zero_eq_esdTransvection {m : ℕ} [NeZero m]
    (L₀ : OddFormParameter hB₀) {v : (Fin m → R × R) × V₀} {a : R}
    (hv : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) v = 0)
    (hva : (⟨v, a⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀) :
    shortRootTransvection L₀ (Sum.inl 0) v a hv hva =
      esdTransvection (hypSpaceParam m L₀) (hypBasis_mem_hypSpaceParam L₀ (Sum.inl 0))
        (v := -v) (r := a)
        (by
          have h := (hypSpaceParam m L₀).act_mem hva (-1 : R)
          rw [Heisenberg.act_def, neg_one_smul_ro, map_neg_one_twist] at h; exact h)
        (by rw [(hypSpaceForm σ m B₀).map_neg_right, hv, neg_zero]) := by
  refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
  rw [esdTransvection_apply, shortRootTransvection_apply, Sum.swap_inl, hypEps_inr,
    neg_one_smul_ro, map_neg_one_twist]

/-- Inverse short-root shift identity at `e_{-1}`:
`T_{-1}(v, a) = T_{e_{-1}, v · σ.invOne}(σ 1 * a * σ.invOne)`. -/
theorem shortRootTransvection_inr_zero_eq_esdTransvection {m : ℕ} [NeZero m]
    (L₀ : OddFormParameter hB₀) {v : (Fin m → R × R) × V₀} {a : R}
    (hv : hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0)) v = 0)
    (hva : (⟨v, a⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀) :
    shortRootTransvection L₀ (Sum.inr 0) v a hv hva =
      esdTransvection (hypSpaceParam m L₀) (hypBasis_mem_hypSpaceParam L₀ (Sum.inr 0))
        (v := MulOpposite.op σ.invOne • v) (r := σ 1 * a * σ.invOne)
        (by
          simpa [Heisenberg.act_def, σ.map_invOne, mul_assoc, σ.map_one_mul_invOne] using
            (hypSpaceParam m L₀).act_mem hva σ.invOne)
        (by rw [(hypSpaceForm σ m B₀).map_smul_right, hv, zero_mul]) := by
  refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
  rw [esdTransvection_apply, shortRootTransvection_apply, Sum.swap_inr, hypEps_inl,
    map_invOne_twist]

/-- The subgroup of `OddHyperbolicGroup m L₀` generated by rank-one ESD transvections
`T_{e_{±1}, v}(a)` with `v ⊥ {e_1, e_{-1}}` and `⟨v, a⟩ ∈ hypSpaceParam m L₀`. -/
def rankOneGenSubgroup (m : ℕ) [NeZero m] (L₀ : OddFormParameter hB₀) :
    Subgroup (OddHyperbolicGroup m L₀) :=
  Subgroup.closure {g | ∃ (v : (Fin m → R × R) × V₀) (a : R)
    (hv1 : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) v = 0)
    (hv1' : hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0)) v = 0)
    (hva : (⟨v, a⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀),
    g = esdTransvection (hypSpaceParam m L₀) (hypBasis_mem_hypSpaceParam L₀ (Sum.inl 0)) hva hv1 ∨
    g = esdTransvection (hypSpaceParam m L₀) (hypBasis_mem_hypSpaceParam L₀ (Sum.inr 0)) hva hv1'}

/-- Definitional unfolding of `PaperLib.OddUnitary.rankOneGenSubgroup`. -/
theorem rankOneGenSubgroup_def (m : ℕ) [NeZero m] (L₀ : OddFormParameter hB₀) :
    rankOneGenSubgroup m L₀ = Subgroup.closure {g | ∃ (v : (Fin m → R × R) × V₀) (a : R)
      (hv1 : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) v = 0)
      (hv1' : hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0)) v = 0)
      (hva : (⟨v, a⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀),
      g = esdTransvection (hypSpaceParam m L₀)
        (hypBasis_mem_hypSpaceParam L₀ (Sum.inl 0)) hva hv1 ∨
      g = esdTransvection (hypSpaceParam m L₀)
        (hypBasis_mem_hypSpaceParam L₀ (Sum.inr 0)) hva hv1'} := by rfl

/-- Any `T_{e_1, v}(a)` with `v ⊥ {e_1, e_{-1}}` lies in `rankOneGenSubgroup m L₀`. -/
theorem esdTransvection_inl_zero_mem_rankOneGenSubgroup {m : ℕ} [NeZero m]
    (L₀ : OddFormParameter hB₀) {v : (Fin m → R × R) × V₀} {a : R}
    (hv1 : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) v = 0)
    (hv1' : hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0)) v = 0)
    (hva : (⟨v, a⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀) :
    esdTransvection (hypSpaceParam m L₀) (hypBasis_mem_hypSpaceParam L₀ (Sum.inl 0)) hva hv1 ∈
      rankOneGenSubgroup m L₀ :=
  Subgroup.subset_closure ⟨v, a, hv1, hv1', hva, Or.inl rfl⟩

/-- Any `T_{e_{-1}, v}(a)` with `v ⊥ {e_1, e_{-1}}` lies in `rankOneGenSubgroup m L₀`. -/
theorem esdTransvection_inr_zero_mem_rankOneGenSubgroup {m : ℕ} [NeZero m]
    (L₀ : OddFormParameter hB₀) {v : (Fin m → R × R) × V₀} {a : R}
    (hv1 : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) v = 0)
    (hv1' : hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0)) v = 0)
    (hva : (⟨v, a⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀) :
    esdTransvection (hypSpaceParam m L₀) (hypBasis_mem_hypSpaceParam L₀ (Sum.inr 0)) hva hv1' ∈
      rankOneGenSubgroup m L₀ :=
  Subgroup.subset_closure ⟨v, a, hv1, hv1', hva, Or.inr rfl⟩

/-- The subgroup of `OddHyperbolicGroup m L₀` generated by rank-one short-root transvections
`T_{±1}(v, a)` with `v ⊥ {e_1, e_{-1}}` and `⟨v, a⟩ ∈ hypSpaceParam m L₀`. -/
def shortRootOneGenSubgroup (m : ℕ) [NeZero m] (L₀ : OddFormParameter hB₀) :
    Subgroup (OddHyperbolicGroup m L₀) :=
  Subgroup.closure {g | ∃ (v : (Fin m → R × R) × V₀) (a : R)
    (hv1 : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) v = 0)
    (hv1' : hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0)) v = 0)
    (hva : (⟨v, a⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀),
    g = shortRootTransvection L₀ (Sum.inl 0) v a hv1 hva ∨
    g = shortRootTransvection L₀ (Sum.inr 0) v a hv1' hva}

/-- Definitional unfolding of `PaperLib.OddUnitary.shortRootOneGenSubgroup`. -/
theorem shortRootOneGenSubgroup_def (m : ℕ) [NeZero m] (L₀ : OddFormParameter hB₀) :
    shortRootOneGenSubgroup m L₀ = Subgroup.closure {g | ∃ (v : (Fin m → R × R) × V₀) (a : R)
      (hv1 : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) v = 0)
      (hv1' : hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0)) v = 0)
      (hva : (⟨v, a⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀),
      g = shortRootTransvection L₀ (Sum.inl 0) v a hv1 hva ∨
      g = shortRootTransvection L₀ (Sum.inr 0) v a hv1' hva} := by rfl

/-- `rankOneGenSubgroup m L₀` and `shortRootOneGenSubgroup m L₀` coincide. -/
theorem rankOneGenSubgroup_eq_shortRootOneGenSubgroup {m : ℕ} [NeZero m]
    (L₀ : OddFormParameter hB₀) :
    rankOneGenSubgroup m L₀ = shortRootOneGenSubgroup m L₀ := by
  refine le_antisymm ?_ ?_
  · rw [rankOneGenSubgroup_def, Subgroup.closure_le]
    rintro g ⟨v, a, hv1, hv1', hva, rfl | rfl⟩
    · rw [esdTransvection_hypBasis_inl_zero]
      exact Subgroup.subset_closure ⟨-v, a,
        by rw [(hypSpaceForm σ m B₀).map_neg_right, hv1, neg_zero],
        by rw [(hypSpaceForm σ m B₀).map_neg_right, hv1', neg_zero],
        neg_mem_hypSpaceParam L₀ hva, Or.inl rfl⟩
    · rw [esdTransvection_hypBasis_inr_zero]
      exact Subgroup.subset_closure ⟨MulOpposite.op (σ 1) • v, σ.invOne * a * σ 1,
        by rw [(hypSpaceForm σ m B₀).map_smul_right, hv1, zero_mul],
        by rw [(hypSpaceForm σ m B₀).map_smul_right, hv1', zero_mul],
        act_mem_hypSpaceParam_of L₀ hva rfl (by rw [σ.involutive, one_mul]), Or.inr rfl⟩
  · rw [shortRootOneGenSubgroup_def, Subgroup.closure_le]
    rintro g ⟨v, a, hv1, hv1', hva, rfl | rfl⟩
    · rw [shortRootTransvection_inl_zero_eq_esdTransvection]
      exact esdTransvection_inl_zero_mem_rankOneGenSubgroup L₀
        (by rw [(hypSpaceForm σ m B₀).map_neg_right, hv1, neg_zero])
        (by rw [(hypSpaceForm σ m B₀).map_neg_right, hv1', neg_zero])
        (neg_mem_hypSpaceParam L₀ hva)
    · rw [shortRootTransvection_inr_zero_eq_esdTransvection]
      exact esdTransvection_inr_zero_mem_rankOneGenSubgroup L₀
        (by rw [(hypSpaceForm σ m B₀).map_smul_right, hv1, zero_mul])
        (by rw [(hypSpaceForm σ m B₀).map_smul_right, hv1', zero_mul])
        (act_invOne_mem_hypSpaceParam L₀ hva)

private lemma swap_ne_inl_zero {m : ℕ} [NeZero m] {k : Fin m ⊕ Fin m} (hk1' : k ≠ Sum.inr 0) :
    Sum.inl 0 ≠ k.swap := fun h ↦ hk1' (by cases k <;> simp_all)

private lemma swap_ne_inr_zero {m : ℕ} [NeZero m] {k : Fin m ⊕ Fin m} (hk1 : k ≠ Sum.inl 0) :
    k.swap ≠ Sum.inr 0 := fun h ↦ hk1 (by cases k <;> simp_all)

private lemma ne_swap_self' {α : Type*} (i : α ⊕ α) : i ≠ i.swap := by cases i <;> simp

/-- Petrov's **Weyl swap element** `W_{1, k} := T_{k, 1}(1) * T_{1, k}(-1) * T_{k, 1}(1)`. -/
def weylSwapOne {m : ℕ} [NeZero m] (L₀ : OddFormParameter hB₀) {k : Fin m ⊕ Fin m}
    (hk1 : k ≠ Sum.inl 0) (hk1' : k ≠ Sum.inr 0) : OddHyperbolicGroup m L₀ :=
  longRootTransvection L₀ hk1 hk1' 1 *
    longRootTransvection L₀ hk1.symm (fun h ↦ hk1' (by cases k <;> simp_all)) (-1) *
    longRootTransvection L₀ hk1 hk1' 1

/-- Definitional unfolding of `PaperLib.OddUnitary.weylSwapOne`. -/
theorem weylSwapOne_def {m : ℕ} [NeZero m] (L₀ : OddFormParameter hB₀) {k : Fin m ⊕ Fin m}
    (hk1 : k ≠ Sum.inl 0) (hk1' : k ≠ Sum.inr 0) :
    weylSwapOne L₀ hk1 hk1' = longRootTransvection L₀ hk1 hk1' 1 *
      longRootTransvection L₀ hk1.symm (fun h ↦ hk1' (by cases k <;> simp_all)) (-1) *
      longRootTransvection L₀ hk1 hk1' 1 := by rfl

private lemma weylSwapOne_apply_eq {m : ℕ} [NeZero m] (L₀ : OddFormParameter hB₀)
    {k : Fin m ⊕ Fin m} (hk1 : k ≠ Sum.inl 0) (hk1' : k ≠ Sum.inr 0)
    (hk1s : k ≠ (Sum.inl 0).swap) (w : (Fin m → R × R) × V₀) :
    ((weylSwapOne L₀ hk1 hk1' : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) w =
      ((longRootTransvection L₀ hk1 hk1s 1 : OddHyperbolicGroup m L₀) :
          ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀))
        (((longRootTransvection L₀ hk1.symm (swap_ne_inl_zero hk1') (-1) :
            OddHyperbolicGroup m L₀) :
            ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀))
          (((longRootTransvection L₀ hk1 hk1s 1 : OddHyperbolicGroup m L₀) :
            ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) w)) := by
  rw [weylSwapOne_def, Subgroup.coe_mul, Subgroup.coe_mul, mul_apply_eq_comp, mul_apply_eq_comp]

/-- Action of `weylSwapOne L₀ hk1 hk1'` on `e_1`: sends `e_1 ↦ e_k`. -/
theorem weylSwapOne_apply_inl_zero {m : ℕ} [NeZero m] (L₀ : OddFormParameter hB₀)
    {k : Fin m ⊕ Fin m} (hk1 : k ≠ Sum.inl 0) (hk1' : k ≠ Sum.inr 0) :
    ((weylSwapOne L₀ hk1 hk1' : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) (hypBasis (Sum.inl 0)) =
      hypBasis k := by
  have hk1s : k ≠ (Sum.inl 0).swap := hk1'
  rw [weylSwapOne_apply_eq L₀ hk1 hk1' hk1s, longRootTransvection_apply_hypBasis_left,
    MulOpposite.op_one, one_smul, LinearEquiv.map_add,
    longRootTransvection_apply_hypBasis_of_ne L₀ hk1.symm (swap_ne_inl_zero hk1') hk1.symm
      Sum.inl_ne_inr (-1),
    longRootTransvection_apply_hypBasis_left, MulOpposite.op_neg, MulOpposite.op_one, neg_smul,
    one_smul, add_add_neg_cancel'_right,
    longRootTransvection_apply_hypBasis_of_ne L₀ hk1 hk1s hk1 (ne_swap_self' k) 1]

/-- Action of `weylSwapOne L₀ hk1 hk1'` on `e_k`: sends `e_k ↦ -e_1`. -/
@[simp, grind =] theorem weylSwapOne_apply_self {m : ℕ} [NeZero m] (L₀ : OddFormParameter hB₀)
    {k : Fin m ⊕ Fin m} (hk1 : k ≠ Sum.inl 0) (hk1' : k ≠ Sum.inr 0) :
    ((weylSwapOne L₀ hk1 hk1' : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) (hypBasis k) =
      -hypBasis (Sum.inl 0) := by
  have hk1s : k ≠ (Sum.inl 0).swap := hk1'
  rw [weylSwapOne_apply_eq L₀ hk1 hk1' hk1s,
    longRootTransvection_apply_hypBasis_of_ne L₀ hk1 hk1s hk1 (ne_swap_self' k) 1,
    longRootTransvection_apply_hypBasis_left, LinearEquiv.map_add,
    longRootTransvection_apply_hypBasis_of_ne L₀ hk1 hk1s hk1 (ne_swap_self' k) 1,
    LinearEquiv.map_smul, longRootTransvection_apply_hypBasis_left, MulOpposite.op_neg,
    MulOpposite.op_one, neg_smul, one_smul]
  simp only [one_smul]; abel

private lemma weylSwapOne_scalars {m : ℕ} [NeZero m] (k : Fin m ⊕ Fin m) :
    hypEps σ k.swap * σ (-1 : R) * hypEps σ (Sum.inl (0 : Fin m)) = -hypEps σ k.swap ∧
      hypEps σ (Sum.inl (0 : Fin m)).swap * σ 1 * hypEps σ k = -σ 1 * hypEps σ k ∧
      (-σ 1 * hypEps σ k) * (-hypEps σ k.swap) = -1 ∧
      (-hypEps σ k.swap) * (-σ 1 * hypEps σ k) = -1 := by
  refine ⟨by rw [σ.map_neg, hypEps_inl, mul_assoc, neg_mul, σ.map_one_mul_invOne, mul_neg,
      mul_one], by rw [Sum.swap_inl, hypEps_inr, neg_mul, one_mul], ?_, ?_⟩
  · calc (-σ 1 * hypEps σ k) * (-hypEps σ k.swap)
        = (-(σ 1 * hypEps σ k)) * (-hypEps σ k.swap) := by rw [neg_mul]
      _ = (σ 1 * hypEps σ k) * hypEps σ k.swap := neg_mul_neg _ _
      _ = -1 := map_one_mul_hypEps_mul_hypEps_swap σ k
  · calc (-hypEps σ k.swap) * (-σ 1 * hypEps σ k)
        = (-hypEps σ k.swap) * (-(σ 1 * hypEps σ k)) := by rw [neg_mul (σ 1)]
      _ = hypEps σ k.swap * (σ 1 * hypEps σ k) := neg_mul_neg _ _
      _ = -1 := by
        rw [← mul_assoc]; simpa [Sum.swap_swap] using hypEps_mul_map_one_mul_hypEps_swap σ k.swap

/-- Action of `weylSwapOne L₀ hk1 hk1'` on `e_{-1}`: sends `e_{-1} ↦ -e_{-k} ε_{-k}`. -/
theorem weylSwapOne_apply_inr_zero {m : ℕ} [NeZero m] (L₀ : OddFormParameter hB₀)
    {k : Fin m ⊕ Fin m} (hk1 : k ≠ Sum.inl 0) (hk1' : k ≠ Sum.inr 0) :
    ((weylSwapOne L₀ hk1 hk1' : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) (hypBasis (Sum.inr 0)) =
      MulOpposite.op (-hypEps σ k.swap) • hypBasis k.swap := by
  have hk1s : k ≠ (Sum.inl 0).swap := hk1'
  have hk_neg1 : Sum.inr 0 ≠ k.swap := (swap_ne_inr_zero hk1).symm
  obtain ⟨hsc, hsc2, hsc3, _⟩ := weylSwapOne_scalars (σ := σ) k
  rw [weylSwapOne_apply_eq L₀ hk1 hk1' hk1s,
    longRootTransvection_apply_hypBasis_of_ne L₀ hk1 hk1s Sum.inr_ne_inl hk_neg1 1]
  conv_lhs => arg 2; rw [show (Sum.inr (0 : Fin m) : Fin m ⊕ Fin m) = (Sum.inl 0).swap from rfl,
    longRootTransvection_apply_hypBasis_swap L₀ hk1.symm (swap_ne_inl_zero hk1') (-1), hsc,
    Sum.swap_inl]
  rw [LinearEquiv.map_add, LinearEquiv.map_smul,
    longRootTransvection_apply_hypBasis_of_ne L₀ hk1 hk1s Sum.inr_ne_inl hk_neg1 1,
    longRootTransvection_apply_hypBasis_swap L₀ hk1 hk1s 1, hsc2, smul_add, right_smul_eq_ro,
    hsc3, Sum.swap_inl]
  simp only [MulOpposite.op_neg, MulOpposite.op_one, neg_smul, one_smul]; abel

/-- Action of `weylSwapOne L₀ hk1 hk1'` on `e_{-k}`: sends `e_{-k} ↦ -e_{-1} (σ 1) ε_k`. -/
@[simp, grind =] theorem weylSwapOne_apply_swap {m : ℕ} [NeZero m] (L₀ : OddFormParameter hB₀)
    {k : Fin m ⊕ Fin m} (hk1 : k ≠ Sum.inl 0) (hk1' : k ≠ Sum.inr 0) :
    ((weylSwapOne L₀ hk1 hk1' : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) (hypBasis k.swap) =
      MulOpposite.op (-σ 1 * hypEps σ k) • hypBasis (Sum.inr 0) := by
  have hk1s : k ≠ (Sum.inl 0).swap := hk1'
  have hk_neg1 : k.swap ≠ Sum.inr 0 := swap_ne_inr_zero hk1
  have hks_k : k.swap ≠ k := (ne_swap_self' k).symm
  obtain ⟨hsc2, hsc1, _, hsc3⟩ := weylSwapOne_scalars (σ := σ) k
  rw [weylSwapOne_apply_eq L₀ hk1 hk1' hk1s,
    longRootTransvection_apply_hypBasis_swap L₀ hk1 hk1s 1, hsc1, LinearEquiv.map_add,
    LinearEquiv.map_smul, longRootTransvection_apply_hypBasis_of_ne L₀ hk1.symm
      (swap_ne_inl_zero hk1') hks_k hk_neg1 (-1)]
  conv_lhs => arg 2; arg 2; arg 2; rw [longRootTransvection_apply_hypBasis_swap
    L₀ hk1.symm (swap_ne_inl_zero hk1') (-1), hsc2, Sum.swap_inl]
  rw [smul_add, right_smul_eq_ro, hsc3, MulOpposite.op_neg, MulOpposite.op_one, neg_smul, one_smul,
    LinearEquiv.map_add, LinearEquiv.map_add, LinearEquiv.map_smul, map_neg,
    longRootTransvection_apply_hypBasis_of_ne L₀ hk1 hk1s Sum.inr_ne_inl hk_neg1.symm 1]
  abel

/-- Action of `weylSwapOne L₀ hk1 hk1'` on `e_j` for `j ∉ {inl 0, inr 0, k, k.swap}`. -/
theorem weylSwapOne_apply_of_ne {m : ℕ} [NeZero m] (L₀ : OddFormParameter hB₀)
    {k j : Fin m ⊕ Fin m} (hk1 : k ≠ Sum.inl 0) (hk1' : k ≠ Sum.inr 0)
    (hj1 : j ≠ Sum.inl 0) (hj1' : j ≠ Sum.inr 0) (hjk : j ≠ k) (hjk' : j ≠ k.swap) :
    ((weylSwapOne L₀ hk1 hk1' : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) (hypBasis j) = hypBasis j := by
  have hk1s : k ≠ (Sum.inl 0).swap := hk1'
  rw [weylSwapOne_apply_eq L₀ hk1 hk1' hk1s,
    longRootTransvection_apply_hypBasis_of_ne L₀ hk1 hk1s hj1 hjk' 1,
    longRootTransvection_apply_hypBasis_of_ne L₀ hk1.symm (swap_ne_inl_zero hk1') hjk hj1' (-1),
    longRootTransvection_apply_hypBasis_of_ne L₀ hk1 hk1s hj1 hjk' 1]

/-- Action of `weylSwapOne L₀ hk1 hk1'` on `{0} × V₀` is the identity. -/
@[simp, grind =] theorem weylSwapOne_apply_inr {m : ℕ} [NeZero m] (L₀ : OddFormParameter hB₀)
    {k : Fin m ⊕ Fin m} (hk1 : k ≠ Sum.inl 0) (hk1' : k ≠ Sum.inr 0) (v₀ : V₀) :
    ((weylSwapOne L₀ hk1 hk1' : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) (0, v₀) = (0, v₀) := by
  have hk1s : k ≠ (Sum.inl 0).swap := hk1'
  rw [weylSwapOne_apply_eq L₀ hk1 hk1' hk1s, longRootTransvection_apply_inr,
    longRootTransvection_apply_inr, longRootTransvection_apply_inr]

private lemma longRootTransvection_mem_of_right_mem_zero {m : ℕ} [NeZero m]
    (L₀ : OddFormParameter hB₀) {i j : Fin m ⊕ Fin m} (hij : i ≠ j) (hij' : i ≠ j.swap)
    (hj : j = Sum.inl 0 ∨ j = Sum.inr 0) (r : R) :
    longRootTransvection L₀ hij hij' r ∈ rankOneGenSubgroup m L₀ := by
  have hi1 : i ≠ Sum.inl 0 := by rcases hj with rfl | rfl <;> assumption
  have hi1' : i ≠ Sum.inr 0 := by
    rcases hj with rfl | rfl
    · exact hij'
    · exact hij
  let v : (Fin m → R × R) × V₀ := MulOpposite.op (-r * hypEps σ j) • hypBasis i
  have hv1 : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) v = 0 := by
    rw [(hypSpaceForm σ m B₀).map_smul_right,
      hypSpaceForm_hypBasis_eq_zero_of_ne_swap (by simpa [Sum.swap_inl] using hi1'), zero_mul]
  have hv1' : hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0)) v = 0 := by
    rw [(hypSpaceForm σ m B₀).map_smul_right,
      hypSpaceForm_hypBasis_eq_zero_of_ne_swap (by simpa [Sum.swap_inr] using hi1), zero_mul]
  have hv0 : (⟨v, 0⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀ := by
    simpa [v, Heisenberg.act_def] using
      (hypSpaceParam m L₀).act_mem (hypBasis_mem_hypSpaceParam L₀ i) (-r * hypEps σ j)
  have hmem : ∀ s : Fin m ⊕ Fin m, j.swap = s → (hs1 : hypSpaceForm σ m B₀ (hypBasis s) v = 0) →
      longRootTransvection L₀ hij hij' r =
        esdTransvection (hypSpaceParam m L₀) (hypBasis_mem_hypSpaceParam L₀ s) hv0 hs1 := by
    intro s hs hs1; refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
    rw [longRootTransvection_def, coe_esdTransvection, esdTransvectionEquiv_apply,
      esdTransvectionEquiv_apply]; subst hs; rfl
  rcases hj with rfl | rfl
  · rw [hmem (Sum.inr 0) rfl hv1']
    exact esdTransvection_inr_zero_mem_rankOneGenSubgroup L₀ hv1 hv1' hv0
  · rw [hmem (Sum.inl 0) rfl hv1]
    exact esdTransvection_inl_zero_mem_rankOneGenSubgroup L₀ hv1 hv1' hv0

/-- Every long-root transvection lies in `rankOneGenSubgroup m L₀`. -/
theorem longRootTransvection_mem_rankOneGenSubgroup {m : ℕ} [NeZero m]
    (L₀ : OddFormParameter hB₀) {i j : Fin m ⊕ Fin m} (hij : i ≠ j) (hij' : i ≠ j.swap) (r : R) :
    longRootTransvection L₀ hij hij' r ∈ rankOneGenSubgroup m L₀ := by
  by_cases hj : j = Sum.inl 0 ∨ j = Sum.inr 0
  · exact longRootTransvection_mem_of_right_mem_zero L₀ hij hij' hj r
  · by_cases hi : i = Sum.inl 0 ∨ i = Sum.inr 0
    · rw [longRootTransvection_swap]
      refine longRootTransvection_mem_of_right_mem_zero L₀ _ _ ?_ _
      rcases hi with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · push Not at hi hj
      rw [← commutatorElement_longRootTransvection L₀ hi.1 hi.2 (Ne.symm hj.1)
        (swap_ne_inl_zero hj.2) hij hij' r, commutatorElement_def]
      have hg := longRootTransvection_mem_of_right_mem_zero L₀ hi.1 hi.2 (Or.inl rfl) r
      have hh : longRootTransvection L₀ (Ne.symm hj.1) (swap_ne_inl_zero hj.2) 1 ∈
          rankOneGenSubgroup m L₀ := by
        rw [longRootTransvection_swap]
        exact longRootTransvection_mem_of_right_mem_zero L₀ _ _ (Or.inr rfl) _
      exact mul_mem (mul_mem (mul_mem hg hh) (inv_mem hg)) (inv_mem hh)

/-- Every Weyl swap `weylSwapOne L₀ hk1 hk1'` lies in `rankOneGenSubgroup m L₀`. -/
theorem weylSwapOne_mem_rankOneGenSubgroup {m : ℕ} [NeZero m] (L₀ : OddFormParameter hB₀)
    {k : Fin m ⊕ Fin m} (hk1 : k ≠ Sum.inl 0) (hk1' : k ≠ Sum.inr 0) :
    weylSwapOne L₀ hk1 hk1' ∈ rankOneGenSubgroup m L₀ :=
  mul_mem (mul_mem (longRootTransvection_mem_rankOneGenSubgroup L₀ hk1 hk1' 1)
    (longRootTransvection_mem_rankOneGenSubgroup L₀ hk1.symm (swap_ne_inl_zero hk1') (-1)))
    (longRootTransvection_mem_rankOneGenSubgroup L₀ hk1 hk1' 1)

private lemma mul_act_basis_mem {m : ℕ} (L₀ : OddFormParameter hB₀)
    (i : Fin m ⊕ Fin m) {u : (Fin m → R × R) × V₀} {r c : R}
    (hu : hypSpaceForm σ m B₀ (hypBasis i) u = 0)
    (hur : (⟨u, r⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀) :
    (⟨u + MulOpposite.op c • hypBasis i, r⟩ :
        Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀ := by
  have hmul : (⟨u, r⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) *
      ((⟨hypBasis i, 0⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)).act c) =
      ⟨u + MulOpposite.op c • hypBasis i, r⟩ :=
    Heisenberg.ext (by rw [Heisenberg.mul_vec, Heisenberg.act_vec]) (by
      rw [Heisenberg.mul_scalar, Heisenberg.act_scalar, Heisenberg.act_vec,
        (hypSpaceForm σ m B₀).map_smul_right, (hypSpaceForm_isAntiHermitian σ m hB₀).isRefl hu,
        zero_mul, mul_zero, zero_mul, add_zero, add_zero])
  exact hmul ▸ mul_mem hur ((hypSpaceParam m L₀).act_mem (hypBasis_mem_hypSpaceParam L₀ i) c)

/-- `T_1(u, r)` lies in `rankOneGenSubgroup m L₀` for `(u, r) ∈ hypSpaceParam m L₀` with
`⟨e_1, u⟩ = 0`. -/
theorem shortRootTransvection_inl_zero_mem_rankOneGenSubgroup {m : ℕ} [NeZero m]
    (L₀ : OddFormParameter hB₀) {u : (Fin m → R × R) × V₀} {r : R}
    (hu : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) u = 0)
    (hur : (⟨u, r⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀) :
    shortRootTransvection L₀ (Sum.inl 0) u r hu hur ∈ rankOneGenSubgroup m L₀ := by
  let b : R := -σ.invOne * hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0)) u
  let v : (Fin m → R × R) × V₀ := u + MulOpposite.op (-b) • hypBasis (Sum.inl 0)
  have hv1 : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) v = 0 := by
    simp only [v, (hypSpaceForm σ m B₀).map_add_right, (hypSpaceForm σ m B₀).map_smul_right,
      hu, hypSpaceForm_hypBasis_inl_inl, zero_mul, add_zero]
  have hv1' : hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0)) v = 0 := by
    simp only [v, (hypSpaceForm σ m B₀).map_add_right, (hypSpaceForm σ m B₀).map_smul_right,
      hypSpaceForm_hypBasis_inr_inl, ↓reduceIte, neg_mul, neg_neg, b, ← mul_assoc,
      σ.map_one_mul_invOne, one_mul, add_neg_cancel]
  have hnv1 : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) (-v) = 0 := by
    rw [(hypSpaceForm σ m B₀).map_neg_right, hv1, neg_zero]
  have hnv1' : hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0)) (-v) = 0 := by
    rw [(hypSpaceForm σ m B₀).map_neg_right, hv1', neg_zero]
  have hnvr := neg_mem_hypSpaceParam L₀ (mul_act_basis_mem L₀ (Sum.inl 0) hu hur (c := -b))
  have hshift := esdTransvection_add_smul_right (hypSpaceParam m L₀) (-b) r
    (hypBasis_mem_hypSpaceParam L₀ (Sum.inl 0)) hnvr hnv1
  have hstep : shortRootTransvection L₀ (Sum.inl 0) u r hu hur =
      esdTransvection (hypSpaceParam m L₀) (hypBasis_mem_hypSpaceParam L₀ (Sum.inl 0))
        (v := -v + MulOpposite.op (-b) • hypBasis (Sum.inl 0)) (r := r)
        (mul_act_basis_mem L₀ (Sum.inl 0) hnv1 hnvr)
        (by rw [(hypSpaceForm σ m B₀).map_add_right, (hypSpaceForm σ m B₀).map_smul_right, hnv1,
          hypSpaceForm_hypBasis_inl_inl, zero_mul, add_zero]) := by
    refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
    rw [shortRootTransvection_apply, esdTransvection_apply, Sum.swap_inl, hypEps_inr,
      neg_one_smul_ro, map_neg_one_twist]
    have hvec : -v + MulOpposite.op (-b) • hypBasis (Sum.inl 0) = -u := by
      simp only [v, neg_add, MulOpposite.op_neg, neg_smul, neg_neg, add_assoc, add_neg_cancel,
        add_zero]
    rw [hvec]
  rw [hstep, hshift]; exact esdTransvection_inl_zero_mem_rankOneGenSubgroup L₀ hnv1 hnv1' _

/-- `T_{-1}(u, r)` lies in `rankOneGenSubgroup m L₀` for `(u, r) ∈ hypSpaceParam m L₀` with
`⟨e_{-1}, u⟩ = 0`. -/
theorem shortRootTransvection_inr_zero_mem_rankOneGenSubgroup {m : ℕ} [NeZero m]
    (L₀ : OddFormParameter hB₀) {u : (Fin m → R × R) × V₀} {r : R}
    (hu : hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0)) u = 0)
    (hur : (⟨u, r⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀) :
    shortRootTransvection L₀ (Sum.inr 0) u r hu hur ∈ rankOneGenSubgroup m L₀ := by
  let b : R := hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) u
  let v : (Fin m → R × R) × V₀ := u + MulOpposite.op (-b) • hypBasis (Sum.inr 0)
  have hv1 : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) v = 0 := by
    simp only [v, (hypSpaceForm σ m B₀).map_add_right, (hypSpaceForm σ m B₀).map_smul_right,
      hypSpaceForm_hypBasis_inl_inr, ↓reduceIte, one_mul, b, add_neg_cancel]
  have hv1' : hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0)) v = 0 := by
    simp only [v, (hypSpaceForm σ m B₀).map_add_right, (hypSpaceForm σ m B₀).map_smul_right,
      hu, hypSpaceForm_hypBasis_inr_inr, zero_mul, add_zero]
  let v' : (Fin m → R × R) × V₀ := MulOpposite.op σ.invOne • v
  let s : R := b * σ.invOne; let a : R := σ 1 * r * σ.invOne
  have hv'1 : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) v' = 0 := by
    rw [(hypSpaceForm σ m B₀).map_smul_right, hv1, zero_mul]
  have hv'1' : hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0)) v' = 0 := by
    rw [(hypSpaceForm σ m B₀).map_smul_right, hv1', zero_mul]
  have hv'a := act_invOne_mem_hypSpaceParam L₀ (mul_act_basis_mem L₀ (Sum.inr 0) hu hur (c := -b))
  have hshift := esdTransvection_add_smul_right (hypSpaceParam m L₀) s a
    (hypBasis_mem_hypSpaceParam L₀ (Sum.inr 0)) hv'a hv'1'
  have huv' : hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0))
      (v' + MulOpposite.op s • hypBasis (Sum.inr 0)) = 0 := by
    rw [(hypSpaceForm σ m B₀).map_add_right, hv'1', (hypSpaceForm σ m B₀).map_smul_right,
      hypSpaceForm_hypBasis_inr_inr, zero_mul, add_zero]
  have hstep : shortRootTransvection L₀ (Sum.inr 0) u r hu hur =
      esdTransvection (hypSpaceParam m L₀) (hypBasis_mem_hypSpaceParam L₀ (Sum.inr 0))
        (v := v' + MulOpposite.op s • hypBasis (Sum.inr 0)) (r := a)
        (mul_act_basis_mem L₀ (Sum.inr 0) hv'1' hv'a) huv' := by
    refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
    rw [shortRootTransvection_apply, esdTransvection_apply, Sum.swap_inr, hypEps_inl,
      map_invOne_twist]
    have hvec : v' + MulOpposite.op s • hypBasis (Sum.inr 0) = MulOpposite.op σ.invOne • u := by
      simp only [v', v, s, smul_add, smul_neg, right_smul_eq_ro, MulOpposite.op_neg, neg_smul,
        add_assoc, neg_add_cancel, add_zero]
    rw [hvec]
  rw [hstep, hshift]; exact esdTransvection_inr_zero_mem_rankOneGenSubgroup L₀ hv'1 hv'1' _

private lemma group_conj_eq {V : Type*} [AddCommGroup V] [Module Rᵐᵒᵖ V]
    {B : σ.SesqForm V} {hB : B.IsAntiHermitian} {L : OddFormParameter hB} (W g h : Group L)
    (hfg : (W : V ≃ₗ[Rᵐᵒᵖ] V).symm.trans ((g : V ≃ₗ[Rᵐᵒᵖ] V).trans (W : V ≃ₗ[Rᵐᵒᵖ] V)) =
      (h : V ≃ₗ[Rᵐᵒᵖ] V)) : W * g * W⁻¹ = h := by
  refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_apply_eq_comp, mul_apply_eq_comp,
    ← hfg]; rfl

private lemma weylSwapOne_conj_shortRoot {m : ℕ} [NeZero m] (L₀ : OddFormParameter hB₀)
    {k : Fin m ⊕ Fin m} (hk1 : k ≠ Sum.inl 0) (hk1' : k ≠ Sum.inr 0)
    {u u' : (Fin m → R × R) × V₀} {r s : R} (hku : hypSpaceForm σ m B₀ (hypBasis k) u = 0)
    (hur : (⟨u, r⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀)
    (hu' : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) u' = 0)
    (hu's : (⟨u', s⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀)
    (hvec : ((weylSwapOne L₀ hk1 hk1' : OddHyperbolicGroup m L₀) :
        ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀)) (-u') =
      MulOpposite.op (hypEps σ k.swap) • u)
    (hscal : s = σ (hypEps σ k.swap) * σ.invOne * r * hypEps σ k.swap) :
    weylSwapOne L₀ hk1 hk1' * shortRootTransvection L₀ (Sum.inl 0) u' s hu' hu's *
        (weylSwapOne L₀ hk1 hk1')⁻¹ = shortRootTransvection L₀ k u r hku hur := by
  let W := weylSwapOne L₀ hk1 hk1'
  let Weq : ((Fin m → R × R) × V₀) ≃ₗ[Rᵐᵒᵖ] ((Fin m → R × R) × V₀) :=
    (W : OddHyperbolicGroup m L₀)
  have hnu' : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) (-u') = 0 := by
    rw [(hypSpaceForm σ m B₀).map_neg_right, hu', neg_zero]
  have h1 : shortRootTransvection L₀ (Sum.inl 0) u' s hu' hu's =
      esdTransvection (hypSpaceParam m L₀) (hypBasis_mem_hypSpaceParam L₀ (Sum.inl 0))
        (neg_mem_hypSpaceParam L₀ hu's) hnu' := by
    refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
    rw [shortRootTransvection_apply, esdTransvection_apply, Sum.swap_inl, hypEps_inr,
      neg_one_smul_ro, map_neg_one_twist]
  rw [h1]; refine group_conj_eq W _ _ ?_
  rw [conj_esdTransvection (hypSpaceParam m L₀) (hypSpaceParam m L₀) Weq
    (isIsometry_of_mem_group W.2) (preservesOddForm_of_mem_group W.2)
    (hypBasis_mem_hypSpaceParam L₀ (Sum.inl 0)) (neg_mem_hypSpaceParam L₀ hu's) hnu']
  refine LinearEquiv.ext fun w ↦ ?_
  rw [esdTransvection_apply, shortRootTransvection_apply,
    weylSwapOne_apply_inl_zero L₀ hk1 hk1', hvec, hscal]

private lemma shortRootTransvection_conj_weyl {m : ℕ} [NeZero m] (L₀ : OddFormParameter hB₀)
    {k : Fin m ⊕ Fin m} (hk1 : k ≠ Sum.inl 0) (hk1' : k ≠ Sum.inr 0)
    (u : (Fin m → R × R) × V₀) (r : R) (hku : hypSpaceForm σ m B₀ (hypBasis k) u = 0)
    (hur : (⟨u, r⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀) :
    shortRootTransvection L₀ k u r hku hur ∈ rankOneGenSubgroup m L₀ := by
  let W := weylSwapOne L₀ hk1 hk1'
  have hW : W ∈ rankOneGenSubgroup m L₀ := weylSwapOne_mem_rankOneGenSubgroup L₀ hk1 hk1'
  have hWiso := isIsometry_of_mem_group W.2
  have hWsymm_pres := preservesOddForm_of_mem_group (inv_mem W.2)
  rcases k with j | j
  · let u' : (Fin m → R × R) × V₀ := (W : _ ≃ₗ[Rᵐᵒᵖ] _).symm u
    have hu' : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) u' = 0 := by
      rw [← hWiso (hypBasis (Sum.inl 0)) u', weylSwapOne_apply_inl_zero,
        LinearEquiv.apply_symm_apply, hku]
    have hT := shortRootTransvection_inl_zero_mem_rankOneGenSubgroup L₀ hu' (hWsymm_pres u r hur)
    have heq := weylSwapOne_conj_shortRoot L₀ hk1 hk1' hku hur hu' (hWsymm_pres u r hur)
      (by
        rw [map_neg, LinearEquiv.apply_symm_apply, Sum.swap_inl, hypEps_inr, neg_one_smul_ro])
      (by rw [Sum.swap_inl, hypEps_inr, map_neg_one_twist])
    exact heq ▸ mul_mem (mul_mem hW hT) (inv_mem hW)
  · let s : R := σ 1 * r * σ.invOne
    let v_act : (Fin m → R × R) × V₀ := MulOpposite.op (-σ.invOne) • u
    have hv_act : (⟨v_act, s⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈
        hypSpaceParam m L₀ := by
      have hact : (⟨u, r⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)).act (-σ.invOne) =
          ⟨v_act, s⟩ := Heisenberg.ext (by rw [Heisenberg.act_vec]) (by
        rw [Heisenberg.act_scalar]
        calc σ (-σ.invOne) * σ.invOne * r * (-σ.invOne)
            = -(σ σ.invOne * σ.invOne * r) * (-σ.invOne) := by rw [σ.map_neg, neg_mul, neg_mul]
          _ = (σ σ.invOne * σ.invOne * r) * σ.invOne := neg_mul_neg _ _
          _ = s := map_invOne_twist σ r)
      exact hact ▸ (hypSpaceParam m L₀).act_mem hur (-σ.invOne)
    let u' : (Fin m → R × R) × V₀ := (W : _ ≃ₗ[Rᵐᵒᵖ] _).symm v_act
    have hu' : hypSpaceForm σ m B₀ (hypBasis (Sum.inl 0)) u' = 0 := by
      rw [← hWiso (hypBasis (Sum.inl 0)) u', weylSwapOne_apply_inl_zero,
        LinearEquiv.apply_symm_apply, (hypSpaceForm σ m B₀).map_smul_right, hku, zero_mul]
    have hT := shortRootTransvection_inl_zero_mem_rankOneGenSubgroup L₀ hu'
      (hWsymm_pres v_act s hv_act)
    have heq := weylSwapOne_conj_shortRoot L₀ hk1 hk1' hku hur hu' (hWsymm_pres v_act s hv_act)
      (by
        rw [map_neg, LinearEquiv.apply_symm_apply, ← neg_one_smul_ro (R := R),
          right_smul_eq_ro, neg_mul_neg, mul_one, Sum.swap_inr, hypEps_inl])
      (by rw [Sum.swap_inr, hypEps_inl, map_invOne_twist])
    exact heq ▸ mul_mem (mul_mem hW hT) (inv_mem hW)

/-- Every short-root transvection lies in `rankOneGenSubgroup m L₀`. -/
theorem shortRootTransvection_mem_rankOneGenSubgroup {m : ℕ} [NeZero m]
    (L₀ : OddFormParameter hB₀) (i : Fin m ⊕ Fin m) (u : (Fin m → R × R) × V₀) (r : R)
    (hiu : hypSpaceForm σ m B₀ (hypBasis i) u = 0)
    (hur : (⟨u, r⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀) :
    shortRootTransvection L₀ i u r hiu hur ∈ rankOneGenSubgroup m L₀ := by
  by_cases hi1 : i = Sum.inl 0
  · subst hi1; exact shortRootTransvection_inl_zero_mem_rankOneGenSubgroup L₀ hiu hur
  · by_cases hi1' : i = Sum.inr 0
    · subst hi1'; exact shortRootTransvection_inr_zero_mem_rankOneGenSubgroup L₀ hiu hur
    · exact shortRootTransvection_conj_weyl L₀ hi1 hi1' u r hiu hur

/-- **Petrov's Proposition 1 (rank-one generation)**: for `m ≥ 1` (`[NeZero m]`),
`elementaryHyperbolicGroup m L₀ = rankOneGenSubgroup m L₀`. -/
theorem elementaryHyperbolicGroup_eq_rankOneGenSubgroup (m : ℕ) [NeZero m]
    (L₀ : OddFormParameter hB₀) : elementaryHyperbolicGroup m L₀ = rankOneGenSubgroup m L₀ := by
  refine le_antisymm ?_ ?_
  · change Subgroup.closure _ ≤ rankOneGenSubgroup m L₀; rw [Subgroup.closure_le]
    rintro g (⟨i, j, hij, hij', r, rfl⟩ | ⟨i, u, r, hiu, hur, rfl⟩)
    · exact longRootTransvection_mem_rankOneGenSubgroup L₀ hij hij' r
    · exact shortRootTransvection_mem_rankOneGenSubgroup L₀ i u r hiu hur
  · rw [rankOneGenSubgroup_def, Subgroup.closure_le]
    rintro g ⟨v, a, hv1, hv1', hva, rfl | rfl⟩
    · rw [esdTransvection_hypBasis_inl_zero]
      exact shortRootTransvection_mem_elementaryHyperbolicGroup L₀ _ _ _ _ _
    · rw [esdTransvection_hypBasis_inr_zero]
      exact shortRootTransvection_mem_elementaryHyperbolicGroup L₀ _ _ _ _ _

/-- **Petrov's Proposition 1 (short-root rank-one generation)**: for `m ≥ 1` (`[NeZero m]`),
`elementaryHyperbolicGroup m L₀ = shortRootOneGenSubgroup m L₀`. -/
theorem elementaryHyperbolicGroup_eq_shortRootOneGenSubgroup (m : ℕ) [NeZero m]
    (L₀ : OddFormParameter hB₀) :
    elementaryHyperbolicGroup m L₀ = shortRootOneGenSubgroup m L₀ :=
  (elementaryHyperbolicGroup_eq_rankOneGenSubgroup m L₀).trans
    (rankOneGenSubgroup_eq_shortRootOneGenSubgroup L₀)

end RankOneGeneration

section CommRing

variable {R : Type*} [CommRing R] {σ : Ring.Pseudoinvolution R}
variable {V₀ : Type*} [AddCommGroup V₀] [Module Rᵐᵒᵖ V₀]
variable {B₀ : σ.SesqForm V₀} {hB₀ : B₀.IsAntiHermitian}

/-- Commutative-ring specialization of the short-root shift identity at `e_{-1}`:
`T_{e_{-1}, v}(a) = T_{-1}(v · σ 1, a)`. -/
theorem esdTransvection_hypBasis_inr_zero_comm {m : ℕ} [NeZero m] (L₀ : OddFormParameter hB₀)
    {v : (Fin m → R × R) × V₀} {a : R} (hv : hypSpaceForm σ m B₀ (hypBasis (Sum.inr 0)) v = 0)
    (hva : (⟨v, a⟩ : Heisenberg (hypSpaceForm_isAntiHermitian σ m hB₀)) ∈ hypSpaceParam m L₀) :
    esdTransvection (hypSpaceParam m L₀) (hypBasis_mem_hypSpaceParam L₀ (Sum.inr 0)) hva hv =
      shortRootTransvection L₀ (Sum.inr 0) (MulOpposite.op (σ 1) • v) a
        (by rw [(hypSpaceForm σ m B₀).map_smul_right, hv, zero_mul])
        (by
          have ha : σ.invOne * a * σ 1 = a := by
            rw [mul_comm (σ.invOne * a) (σ 1), ← mul_assoc, σ.map_one_mul_invOne, one_mul]
          simpa [Heisenberg.act_def, ha] using (hypSpaceParam m L₀).act_mem hva (σ 1)) := by
  have ha : σ.invOne * a * σ 1 = a := by
    rw [mul_comm (σ.invOne * a) (σ 1), ← mul_assoc, σ.map_one_mul_invOne, one_mul]
  rw [esdTransvection_hypBasis_inr_zero]; simp_rw [ha]

end CommRing

/-! ### Section 3: Integral and Gaussian-Integer Hyperbolic Witnesses -/

section Witnesses

/-- Matrix of `g : V ≃ₗ[Rᵐᵒᵖ] V` with respect to `e : V ≃ₗ[Rᵐᵒᵖ] (Fin n → R)`. -/
def equivToMatrix {R V : Type*} [CommRing R] [AddCommGroup V] [Module Rᵐᵒᵖ V]
    {n : ℕ} (e : V ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) (g : V ≃ₗ[Rᵐᵒᵖ] V) : _root_.Matrix (Fin n) (Fin n) R :=
  _root_.Matrix.of fun i j ↦ e (g (e.symm (Pi.single j 1))) i

private lemma equivToMatrix_mulVec {R V : Type*} [CommRing R] [AddCommGroup V] [Module Rᵐᵒᵖ V]
    {n : ℕ} (e : V ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) (g : V ≃ₗ[Rᵐᵒᵖ] V) (x : Fin n → R) :
    (equivToMatrix e g) *ᵥ x = e (g (e.symm x)) := by
  classical
  have hx : x = ∑ j : Fin n, MulOpposite.op (x j) • Pi.single j (1 : R) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum, map_sum, map_sum]
  ext i; simp only [_root_.Matrix.mulVec_apply_eq_sum, Finset.sum_apply, Pi.smul_apply, map_smul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; rfl

private lemma equivToMatrix_apply {R V : Type*} [CommRing R] [AddCommGroup V] [Module Rᵐᵒᵖ V]
    {n : ℕ} (e : V ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) (g : V ≃ₗ[Rᵐᵒᵖ] V) (v : V) :
    e (g v) = (equivToMatrix e g) *ᵥ (e v) := by
  simpa using (equivToMatrix_mulVec e g (e v)).symm

private lemma equivToMatrix_mul {R V : Type*} [CommRing R] [AddCommGroup V] [Module Rᵐᵒᵖ V]
    {n : ℕ} (e : V ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) (g h : V ≃ₗ[Rᵐᵒᵖ] V) :
    equivToMatrix e (g * h) = equivToMatrix e g * equivToMatrix e h := by
  classical
  ext i j
  have hmul : (equivToMatrix e g * equivToMatrix e h) *ᵥ Pi.single j (1 : R) =
      equivToMatrix e (g * h) *ᵥ Pi.single j 1 := by
    rw [← _root_.Matrix.mulVec_mulVec, equivToMatrix_mulVec, equivToMatrix_mulVec,
      e.symm_apply_apply, equivToMatrix_mulVec, mul_apply_eq_comp]
  simpa [_root_.Matrix.mulVec_single, mul_one] using (congrFun hmul i).symm

private lemma matrix_isometry_of_mem_oddHyperbolicGroup {R V : Type*} [CommRing R]
    {σ : Ring.Pseudoinvolution R} [AddCommGroup V] [Module Rᵐᵒᵖ V]
    {B : σ.SesqForm V} {hB : B.IsAntiHermitian} {L : OddFormParameter hB}
    {n : ℕ} (e : V ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) (Φ : _root_.Matrix (Fin n) (Fin n) R)
    (hΦ : ∀ u v : V, B u v = PaperLib.Matrix.toPseudoinvSesqForm σ Φ (e u) (e v))
    (g : Group L) (M : _root_.Matrix (Fin n) (Fin n) R)
    (hM : equivToMatrix e (g : V ≃ₗ[Rᵐᵒᵖ] V) = M) :
    σ.invOne • ((M.map σ)ᵀ * Φ * M) = Φ := by
  rw [← PaperLib.Matrix.toPseudoinvSesqForm_isometry_iff]; intro x y
  have hiso := isIsometry_of_mem_group g.2 (e.symm x) (e.symm y)
  simp_rw [hΦ, e.apply_symm_apply, equivToMatrix_apply, hM, e.apply_symm_apply] at hiso
  exact hiso

/-- Right `Rᵐᵒᵖ`-linear equivalence `((Fin 1 → R × R) × (Fin 1 → R)) ≃ₗ[Rᵐᵒᵖ] (Fin 3 → R)`. -/
def hypOneRankOneEquiv (R : Type*) [CommRing R] :
    ((Fin 1 → R × R) × (Fin 1 → R)) ≃ₗ[Rᵐᵒᵖ] (Fin 3 → R) where
  toFun p i := match i with | 0 => (p.1 0).1 | 1 => (p.1 0).2 | 2 => p.2 0
  invFun x := (fun _ ↦ (x 0, x 1), fun _ ↦ x 2)
  left_inv p := by ext i <;> simp [Fin.eq_zero]
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl

/-- Evaluation of `hypOneRankOneEquiv`. -/
@[simp, grind =] theorem hypOneRankOneEquiv_apply {R : Type*} [CommRing R]
    (p : (Fin 1 → R × R) × (Fin 1 → R)) (i : Fin 3) :
    hypOneRankOneEquiv R p i =
      match i with | 0 => (p.1 0).1 | 1 => (p.1 0).2 | 2 => p.2 0 := by rfl

/-- Evaluation of `(hypOneRankOneEquiv R).symm`. -/
@[simp, grind =] theorem hypOneRankOneEquiv_symm_apply {R : Type*} [CommRing R] (x : Fin 3 → R) :
    (hypOneRankOneEquiv R).symm x = (fun _ ↦ (x 0, x 1), fun _ ↦ x 2) := by rfl

private lemma hypOneRankOneEquiv_form_eq {R : Type*} [CommRing R] (σ : Ring.Pseudoinvolution R)
    (d : R) (u v : (Fin 1 → R × R) × (Fin 1 → R)) :
    hypSpaceForm σ 1
        (PaperLib.Matrix.toPseudoinvSesqForm σ (_root_.Matrix.of fun (_ _ : Fin 1) ↦ d)) u v =
      PaperLib.Matrix.toPseudoinvSesqForm σ
        (_root_.Matrix.of fun i j : Fin 3 ↦ match i, j with
          | 0, 1 => (1 : R) | 1, 0 => -σ 1 | 2, 2 => d | _, _ => 0)
        (hypOneRankOneEquiv R u) (hypOneRankOneEquiv R v) := by
  rw [hypSpaceForm_apply, hypSumForm_apply, Fin.sum_univ_one, hypPlaneForm_apply,
    PaperLib.Matrix.toPseudoinvSesqForm_apply, PaperLib.Matrix.toPseudoinvSesqForm_apply,
    Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, hypOneRankOneEquiv_apply, _root_.Matrix.of_apply, mul_zero,
    zero_mul, add_zero, zero_add]
  have h10 : σ.invOne * (σ (u.1 0).2 * (-σ 1) * (v.1 0).1) = -σ (u.1 0).2 * (v.1 0).1 := by
    calc σ.invOne * (σ (u.1 0).2 * (-σ 1) * (v.1 0).1)
        = -(σ.invOne * σ 1) * σ (u.1 0).2 * (v.1 0).1 := by ring
      _ = -σ (u.1 0).2 * (v.1 0).1 := by rw [σ.invOne_mul_map_one]; ring
  rw [mul_add, mul_add, h10]; ring

/-! #### Part 1: Odd Orthogonal Spaces over `ℤ` (`d = 1` and `d = 2`) -/

/-- Rank-one symmetric form `⟨x, y⟩ = d * x 0 * y 0` on `Fin 1 → ℤ` for `neg ℤ`. -/
def intOrthRankOneForm (d : ℤ) : (Ring.Pseudoinvolution.neg ℤ).SesqForm (Fin 1 → ℤ) :=
  PaperLib.Matrix.toPseudoinvSesqForm (Ring.Pseudoinvolution.neg ℤ)
    (_root_.Matrix.of fun (_ _ : Fin 1) ↦ d)

/-- `intOrthRankOneForm d` is anti-Hermitian for every `d : ℤ`. -/
theorem intOrthRankOneForm_isAntiHermitian (d : ℤ) : (intOrthRankOneForm d).IsAntiHermitian := by
  rw [intOrthRankOneForm, PaperLib.Matrix.isAntiHermitian_toPseudoinvSesqForm_neg_iff]
  ext i j; rfl

private lemma intOrthRankOneForm_apply (d : ℤ) (x y : Fin 1 → ℤ) :
    intOrthRankOneForm d x y = d * x 0 * y 0 := by
  rw [intOrthRankOneForm, PaperLib.Matrix.toPseudoinvSesqForm_apply,
    Ring.Pseudoinvolution.invOne_neg, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [_root_.Matrix.of_apply, Ring.Pseudoinvolution.neg_apply]; ring

/-- The `3 × 3` integral hyperbolic matrix `diag([[0, 1], [1, 0]], d)`. -/
@[expose] def intOrthHypMatrix (d : ℤ) : _root_.Matrix (Fin 3) (Fin 3) ℤ :=
  _root_.Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => 1 | 2, 2 => d | _, _ => 0

/-- Witness matrix `M₁ = [[1, -2, -2], [0, 1, 0], [0, 2, 1]]` for `d = 1`. -/
@[expose] def intOrthWitnessMatrixOne : _root_.Matrix (Fin 3) (Fin 3) ℤ :=
  _root_.Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -2 | 0, 2 => -2 | 1, 1 => 1 | 2, 1 => 2 | 2, 2 => 1 | _, _ => 0

/-- Witness matrix `M₂ = [[1, -1, -2], [0, 1, 0], [0, 1, 1]]` for `d = 2`. -/
@[expose] def intOrthWitnessMatrixTwo : _root_.Matrix (Fin 3) (Fin 3) ℤ :=
  _root_.Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -2 | 1, 1 => 1 | 2, 1 => 1 | 2, 2 => 1 | _, _ => 0

/-- For `intOrthRankOneForm d`, `Lmin = ⊥` and `(max).evenScalars = ⊥`. -/
theorem intOrthRankOne_Lmin_and_evenScalars (d : ℤ) :
    Lmin (intOrthRankOneForm_isAntiHermitian d) = ⊥ ∧
      (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian d)).evenScalars = ⊥ := by
  refine ⟨eq_bot_iff.mpr fun ζ hζ ↦ ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := (mem_Lmin_iff _).mp hζ; rw [Subgroup.mem_bot]; ext <;> simp
  · ext a; rw [OddFormParameter.mem_evenScalars_max_iff, AddSubgroup.mem_bot,
      Ring.Pseudoinvolution.neg_apply]; omega

/-- For `d = 1`, `(OddFormParameter.max (intOrthRankOneForm_isAntiHermitian 1)).evenVectors ≠ ⊤`.
-/
theorem intOrth_d1_evenVectors_ne_top :
    (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian 1)).evenVectors ≠ ⊤ := by
  intro htop
  obtain ⟨a, ha⟩ := (OddFormParameter.mem_evenVectors_iff _).mp
    (htop ▸ Submodule.mem_top : (fun _ : Fin 1 ↦ (1 : ℤ)) ∈ _)
  rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk,
    intOrthRankOneForm_apply, Ring.Pseudoinvolution.neg_apply] at ha; omega

/-- For `d = 2`, `(OddFormParameter.max (intOrthRankOneForm_isAntiHermitian 2)).evenVectors = ⊤`.
-/
theorem intOrth_d2_evenVectors_eq_top :
    (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian 2)).evenVectors = ⊤ := by
  rw [eq_top_iff]; intro u _
  refine (OddFormParameter.mem_evenVectors_iff _).mpr ⟨u 0 * u 0, ?_⟩
  rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk, intOrthRankOneForm_apply,
    Ring.Pseudoinvolution.neg_apply]; ring

/-- Membership of `(0, fun _ ↦ c, r)` in `hypSpaceParam 1 (max ...)` when `2 * r = d * c * c`. -/
theorem intOrthWitness_mem {d c r : ℤ} (hdr : 2 * r = d * c * c) :
    (⟨(0, fun _ ↦ c), r⟩ : Heisenberg (hypSpaceForm_isAntiHermitian
      (Ring.Pseudoinvolution.neg ℤ) 1 (intOrthRankOneForm_isAntiHermitian d))) ∈
      hypSpaceParam 1 (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian d)) := by
  rw [hypSpaceParam_max, OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk,
    hypSpaceForm_apply, (hypSumForm (Ring.Pseudoinvolution.neg ℤ) 1).map_zero_left, zero_add,
    intOrthRankOneForm_apply, Ring.Pseudoinvolution.neg_apply]
  dsimp only; omega

private lemma intOrthEsd_mem_and_iso (d c r : ℤ) (hc : (⟨(0, fun _ ↦ c), r⟩ : Heisenberg
      (hypSpaceForm_isAntiHermitian (Ring.Pseudoinvolution.neg ℤ) 1
        (intOrthRankOneForm_isAntiHermitian d))) ∈
      hypSpaceParam 1 (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian d)))
    (M : _root_.Matrix (Fin 3) (Fin 3) ℤ)
    (hM : ∀ i j : Fin 3, hypOneRankOneEquiv ℤ (esdTransvectionMap
        (hypSpaceForm (Ring.Pseudoinvolution.neg ℤ) 1 (intOrthRankOneForm d))
        (hypBasis (Sum.inl 0)) (0, fun _ ↦ c) r
        ((hypOneRankOneEquiv ℤ).symm (Pi.single j 1))) i = M i j) :
    let g := esdTransvection
      (hypSpaceParam 1 (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian d)))
      (hypBasis_mem_hypSpaceParam _ (Sum.inl 0)) hc (hypSpaceForm_hypBasis_inr _ _)
    g ∈ elementaryHyperbolicGroup 1
        (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian d)) ∧
      (∀ x, hypOneRankOneEquiv ℤ ((g : _ ≃ₗ[ℤᵐᵒᵖ] _) x) = M *ᵥ hypOneRankOneEquiv ℤ x) ∧
      Mᵀ * intOrthHypMatrix d * M = intOrthHypMatrix d := by
  intro g
  have hmem : g ∈ elementaryHyperbolicGroup 1
      (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian d)) := by
    rw [elementaryHyperbolicGroup_eq_rankOneGenSubgroup]
    exact esdTransvection_inl_zero_mem_rankOneGenSubgroup _
      (hypSpaceForm_hypBasis_inr _ _) (hypSpaceForm_hypBasis_inr _ _) _
  have hmat : equivToMatrix (hypOneRankOneEquiv ℤ) (g : _ ≃ₗ[ℤᵐᵒᵖ] _) = M := by
    ext i j
    simp only [equivToMatrix, _root_.Matrix.of_apply, g, esdTransvection_apply]
    exact hM i j
  have hPhi : (_root_.Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 1 => (1 : ℤ) | 1, 0 => -Ring.Pseudoinvolution.neg ℤ 1
      | 2, 2 => d | _, _ => 0) = intOrthHypMatrix d := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [intOrthHypMatrix]
  have hiso := matrix_isometry_of_mem_oddHyperbolicGroup (hypOneRankOneEquiv ℤ)
    (intOrthHypMatrix d) (fun u v ↦ by
      have h := hypOneRankOneEquiv_form_eq (Ring.Pseudoinvolution.neg ℤ) d u v
      rw [hPhi] at h; exact h) g M hmat
  have hmap : M.map (Ring.Pseudoinvolution.neg ℤ) = -M := by ext i j; simp
  rw [Ring.Pseudoinvolution.invOne_neg, hmap, _root_.Matrix.transpose_neg, _root_.Matrix.neg_mul,
    _root_.Matrix.neg_mul, neg_one_smul, neg_neg] at hiso
  exact ⟨hmem, fun x ↦ by rw [equivToMatrix_apply, hmat], hiso⟩

/-- The witness `T_{e_1, 2 v_0}(2)` in `OddHyperbolicGroup 1 (max ...)` for `d = 1`. -/
def intOrthWitnessOne :
    OddHyperbolicGroup 1 (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian 1)) :=
  esdTransvection (hypSpaceParam 1 (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian 1)))
    (u := hypBasis (Sum.inl 0)) (v := (0, fun _ ↦ (2 : ℤ))) (r := 2)
    (hypBasis_mem_hypSpaceParam _ (Sum.inl 0)) (intOrthWitness_mem rfl)
    (hypSpaceForm_hypBasis_inr _ _)

/-- `intOrthWitnessOne ∈ EU₂(ℤ, L_{0,max})`, acts by `M₁`, and satisfies `M₁ᵀ * Φ₁ * M₁ = Φ₁`. -/
theorem intOrthWitnessOne_spec :
    intOrthWitnessOne ∈ elementaryHyperbolicGroup 1
        (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian 1)) ∧
      (∀ x, hypOneRankOneEquiv ℤ ((intOrthWitnessOne : _ ≃ₗ[ℤᵐᵒᵖ] _) x) =
        intOrthWitnessMatrixOne *ᵥ hypOneRankOneEquiv ℤ x) ∧
      intOrthWitnessMatrixOneᵀ * intOrthHypMatrix 1 * intOrthWitnessMatrixOne =
        intOrthHypMatrix 1 :=
  intOrthEsd_mem_and_iso 1 2 2 (intOrthWitness_mem rfl) intOrthWitnessMatrixOne fun i j ↦ by
    fin_cases j <;> fin_cases i <;> simp [intOrthWitnessMatrixOne, esdTransvectionMap_apply,
      hypSpaceForm_apply, hypSumForm_apply, intOrthRankOneForm_apply,
      Ring.Pseudoinvolution.invOne_neg, Pi.single_apply]

/-- The witness `T_{e_1, v_0}(1)` in `OddHyperbolicGroup 1 (max ...)` for `d = 2`. -/
def intOrthWitnessTwo :
    OddHyperbolicGroup 1 (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian 2)) :=
  esdTransvection (hypSpaceParam 1 (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian 2)))
    (u := hypBasis (Sum.inl 0)) (v := (0, fun _ ↦ (1 : ℤ))) (r := 1)
    (hypBasis_mem_hypSpaceParam _ (Sum.inl 0)) (intOrthWitness_mem rfl)
    (hypSpaceForm_hypBasis_inr _ _)

/-- `intOrthWitnessTwo ∈ EU₂(ℤ, L_{0,max}) \ U₂(ℤ, L_{0,min})`, acts by `M₂`, and satisfies
`M₂ᵀ * Φ₂ * M₂ = Φ₂`. -/
theorem intOrthWitnessTwo_spec :
    intOrthWitnessTwo ∈ elementaryHyperbolicGroup 1
        (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian 2)) ∧
      (∀ x, hypOneRankOneEquiv ℤ ((intOrthWitnessTwo : _ ≃ₗ[ℤᵐᵒᵖ] _) x) =
        intOrthWitnessMatrixTwo *ᵥ hypOneRankOneEquiv ℤ x) ∧
      intOrthWitnessMatrixTwoᵀ * intOrthHypMatrix 2 * intOrthWitnessMatrixTwo =
        intOrthHypMatrix 2 ∧
      ((intOrthWitnessTwo :
          OddHyperbolicGroup 1 (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian 2))) :
          ((Fin 1 → ℤ × ℤ) × (Fin 1 → ℤ)) ≃ₗ[ℤᵐᵒᵖ] ((Fin 1 → ℤ × ℤ) × (Fin 1 → ℤ))) ∉
        Group (hypSpaceParam 1 (OddFormParameter.min (intOrthRankOneForm_isAntiHermitian 2))) := by
  have hs := intOrthEsd_mem_and_iso 2 1 1 (intOrthWitness_mem rfl) intOrthWitnessMatrixTwo
    fun i j ↦ by
      fin_cases j <;> fin_cases i <;> simp [intOrthWitnessMatrixTwo, esdTransvectionMap_apply,
        hypSpaceForm_apply, hypSumForm_apply, intOrthRankOneForm_apply,
        Ring.Pseudoinvolution.invOne_neg, Pi.single_apply]
  refine ⟨hs.1, hs.2.1, hs.2.2, fun hmin ↦ ?_⟩
  have hcong := ((mem_group_iff _).mp hmin).2 (hypBasis (Sum.inr 0))
  rw [mem_hypSpaceParam_iff] at hcong; obtain ⟨_, r₂, _, _, hr₂⟩ := hcong
  have hev : (((intOrthWitnessTwo :
      OddHyperbolicGroup 1 (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian 2))) :
      ((Fin 1 → ℤ × ℤ) × (Fin 1 → ℤ)) ≃ₗ[ℤᵐᵒᵖ] ((Fin 1 → ℤ × ℤ) × (Fin 1 → ℤ)))
      (hypBasis (Sum.inr 0)) - hypBasis (Sum.inr 0)).2 ∈
      (OddFormParameter.min (intOrthRankOneForm_isAntiHermitian 2)).evenVectors :=
    (OddFormParameter.mem_evenVectors_iff _).mpr ⟨r₂, hr₂⟩
  rw [OddFormParameter.evenVectors_min, Submodule.mem_bot] at hev
  have hval : (((intOrthWitnessTwo :
      OddHyperbolicGroup 1 (OddFormParameter.max (intOrthRankOneForm_isAntiHermitian 2))) :
      ((Fin 1 → ℤ × ℤ) × (Fin 1 → ℤ)) ≃ₗ[ℤᵐᵒᵖ] ((Fin 1 → ℤ × ℤ) × (Fin 1 → ℤ)))
      (hypBasis (Sum.inr 0)) - hypBasis (Sum.inr 0)).2 0 = 1 := by
    rw [intOrthWitnessTwo, esdTransvection_apply, esdTransvectionMap_apply,
      hypSpaceForm_hypBasis_inl_inr]
    simp
  have hz := congrFun hev 0; rw [hval] at hz; simp at hz

/-! #### Part 2: Symplectic Plane over `ℤ` -/

/-- The zero `id ℤ`-sesquilinear form on `Fin 0 → ℤ`. -/
def sympZeroForm : (Ring.Pseudoinvolution.id ℤ).SesqForm (Fin 0 → ℤ) := 0

/-- Evaluation of `sympZeroForm` is `0`. -/
@[simp, grind =] theorem sympZeroForm_apply (x y : Fin 0 → ℤ) : sympZeroForm x y = 0 := by rfl

/-- `sympZeroForm` is anti-Hermitian. -/
theorem sympZeroForm_isAntiHermitian : sympZeroForm.IsAntiHermitian :=
  Ring.Pseudoinvolution.SesqForm.isAntiHermitian_zero

/-- Right `Rᵐᵒᵖ`-linear equivalence `((Fin 1 → R × R) × (Fin 0 → R)) ≃ₗ[Rᵐᵒᵖ] (Fin 2 → R)`. -/
def hypOneRankZeroEquiv (R : Type*) [CommRing R] :
    ((Fin 1 → R × R) × (Fin 0 → R)) ≃ₗ[Rᵐᵒᵖ] (Fin 2 → R) where
  toFun p i := match i with | 0 => (p.1 0).1 | 1 => (p.1 0).2
  invFun x := (fun _ ↦ (x 0, x 1), Fin.elim0)
  left_inv p := by
    ext i
    · rw [Fin.eq_zero i]
    · rw [Fin.eq_zero i]
    · exact Fin.elim0 i
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl

/-- Evaluation of `hypOneRankZeroEquiv`. -/
@[simp, grind =] theorem hypOneRankZeroEquiv_apply {R : Type*} [CommRing R]
    (p : (Fin 1 → R × R) × (Fin 0 → R)) (i : Fin 2) :
    hypOneRankZeroEquiv R p i = match i with | 0 => (p.1 0).1 | 1 => (p.1 0).2 := by rfl

/-- Evaluation of `(hypOneRankZeroEquiv R).symm`. -/
@[simp, grind =] theorem hypOneRankZeroEquiv_symm_apply {R : Type*} [CommRing R] (x : Fin 2 → R) :
    (hypOneRankZeroEquiv R).symm x = (fun _ ↦ (x 0, x 1), Fin.elim0) := by rfl

/-- The standard `2 × 2` symplectic matrix `[[0, 1], [-1, 0]]` over `ℤ`. -/
@[expose] def sympPlaneMatrix : _root_.Matrix (Fin 2) (Fin 2) ℤ :=
  _root_.Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0

private lemma hypOneRankZeroEquiv_form_eq (u v : (Fin 1 → ℤ × ℤ) × (Fin 0 → ℤ)) :
    hypSpaceForm (Ring.Pseudoinvolution.id ℤ) 1 sympZeroForm u v =
      PaperLib.Matrix.toPseudoinvSesqForm (Ring.Pseudoinvolution.id ℤ) sympPlaneMatrix
        (hypOneRankZeroEquiv ℤ u) (hypOneRankZeroEquiv ℤ v) := by
  rw [hypSpaceForm_apply, hypSumForm_apply, Fin.sum_univ_one, hypPlaneForm_apply,
    sympZeroForm_apply, add_zero, PaperLib.Matrix.toPseudoinvSesqForm_apply,
    Ring.Pseudoinvolution.invOne_id, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Ring.Pseudoinvolution.id_apply, hypOneRankZeroEquiv_apply, sympPlaneMatrix,
    _root_.Matrix.of_apply]; ring

/-- `Lmin sympZeroForm_isAntiHermitian` consists of `(0, 2k)` and `Lmax = ⊤`. -/
theorem sympZeroForm_Lmin_and_Lmax :
    (∀ ζ : Heisenberg sympZeroForm_isAntiHermitian,
        ζ ∈ Lmin sympZeroForm_isAntiHermitian ↔ ∃ k : ℤ, ζ = ⟨0, 2 * k⟩) ∧
      Lmax sympZeroForm_isAntiHermitian = ⊤ := by
  refine ⟨fun ζ ↦ ?_, eq_top_iff.mpr fun ζ _ ↦ ?_⟩
  · rw [mem_Lmin_iff]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, by simpa [two_mul] using hr⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by simpa [two_mul] using hk⟩⟩
  · rw [mem_Lmax_iff, Heisenberg.trace_def, sympZeroForm_apply, Ring.Pseudoinvolution.id_apply,
      sub_self, sub_zero]

/-- `Mᵀ * sympPlaneMatrix * M = sympPlaneMatrix ↔ M.det = 1`. -/
theorem sympPlane_isometry_iff_det_eq_one (M : _root_.Matrix (Fin 2) (Fin 2) ℤ) :
    Mᵀ * sympPlaneMatrix * M = sympPlaneMatrix ↔ M.det = 1 := by
  rw [_root_.Matrix.det_fin_two]
  have hprod : Mᵀ * sympPlaneMatrix * M =
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) • sympPlaneMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (dsimp [sympPlaneMatrix]; simp only [_root_.Matrix.mul_apply, Fin.sum_univ_two,
        _root_.Matrix.transpose_apply, _root_.Matrix.of_apply]; ring)
  rw [hprod]
  constructor
  · intro h
    have h01 := congrArg (fun A : _root_.Matrix (Fin 2) (Fin 2) ℤ ↦ A 0 1) h
    simpa [sympPlaneMatrix] using h01
  · intro h; rw [h, one_smul]

/-- Group isomorphism `U₂(ℤ, L_{0,max}) ≃* SL₂(ℤ)` in the symplectic plane over `ℤ`. -/
def sympPlaneMatrixEquivSL2 :
    OddHyperbolicGroup 1 (OddFormParameter.max sympZeroForm_isAntiHermitian) ≃*
      _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ where
  toFun g := ⟨equivToMatrix (hypOneRankZeroEquiv ℤ) (g : _ ≃ₗ[ℤᵐᵒᵖ] _), by
    have hiso := matrix_isometry_of_mem_oddHyperbolicGroup (hypOneRankZeroEquiv ℤ)
      sympPlaneMatrix hypOneRankZeroEquiv_form_eq g
      (equivToMatrix (hypOneRankZeroEquiv ℤ) (g : _ ≃ₗ[ℤᵐᵒᵖ] _)) rfl
    have hmap : (equivToMatrix (hypOneRankZeroEquiv ℤ) (g : _ ≃ₗ[ℤᵐᵒᵖ] _)).map
        (Ring.Pseudoinvolution.id ℤ) =
        equivToMatrix (hypOneRankZeroEquiv ℤ) (g : _ ≃ₗ[ℤᵐᵒᵖ] _) := by ext i j; rfl
    rw [Ring.Pseudoinvolution.invOne_id, one_smul, hmap] at hiso
    exact (sympPlane_isometry_iff_det_eq_one _).mp hiso⟩
  invFun M := ⟨{
    toFun := fun v ↦ (hypOneRankZeroEquiv ℤ).symm (M.1 *ᵥ hypOneRankZeroEquiv ℤ v)
    invFun := fun v ↦ (hypOneRankZeroEquiv ℤ).symm
      ((M⁻¹ : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ).1 *ᵥ hypOneRankZeroEquiv ℤ v)
    left_inv := fun v ↦ by simp only [LinearEquiv.apply_symm_apply, _root_.Matrix.mulVec_mulVec,
      ← _root_.Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      _root_.Matrix.SpecialLinearGroup.coe_one, _root_.Matrix.one_mulVec,
      LinearEquiv.symm_apply_apply]
    right_inv := fun v ↦ by simp only [LinearEquiv.apply_symm_apply, _root_.Matrix.mulVec_mulVec,
      ← _root_.Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      _root_.Matrix.SpecialLinearGroup.coe_one, _root_.Matrix.one_mulVec,
      LinearEquiv.symm_apply_apply]
    map_add' := fun u v ↦ by rw [map_add, _root_.Matrix.mulVec_add, LinearEquiv.map_add]
    map_smul' := fun c v ↦ by
      rcases c with ⟨c⟩
      have hmv : M.1 *ᵥ (MulOpposite.op c • hypOneRankZeroEquiv ℤ v) =
          MulOpposite.op c • (M.1 *ᵥ hypOneRankZeroEquiv ℤ v) := by
        ext i; simp only [_root_.Matrix.mulVec, dotProduct, Pi.smul_apply,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      change (hypOneRankZeroEquiv ℤ).symm (M.1 *ᵥ hypOneRankZeroEquiv ℤ (MulOpposite.op c • v)) =
        MulOpposite.op c • (hypOneRankZeroEquiv ℤ).symm (M.1 *ᵥ hypOneRankZeroEquiv ℤ v)
      rw [LinearEquiv.map_smul, hmv, ← LinearEquiv.map_smul] }, by
    rw [group_hypSpaceParam_max_eq_isometryGroup, mem_isometryGroup_iff]
    intro u v; rw [hypOneRankZeroEquiv_form_eq, hypOneRankZeroEquiv_form_eq]
    change PaperLib.Matrix.toPseudoinvSesqForm (Ring.Pseudoinvolution.id ℤ) sympPlaneMatrix
        (hypOneRankZeroEquiv ℤ ((hypOneRankZeroEquiv ℤ).symm _))
        (hypOneRankZeroEquiv ℤ ((hypOneRankZeroEquiv ℤ).symm _)) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      PaperLib.Matrix.toPseudoinvSesqForm_mulVec]
    have hdet := (sympPlane_isometry_iff_det_eq_one M.1).mpr M.2
    have hmap : M.1.map (Ring.Pseudoinvolution.id ℤ) = M.1 := by ext i j; rfl
    rw [Ring.Pseudoinvolution.invOne_id, one_smul, hmap, hdet]⟩
  left_inv g := by
    refine Subtype.ext (LinearEquiv.ext fun v ↦ ?_)
    change (hypOneRankZeroEquiv ℤ).symm ((equivToMatrix (hypOneRankZeroEquiv ℤ)
      (g : _ ≃ₗ[ℤᵐᵒᵖ] _)) *ᵥ hypOneRankZeroEquiv ℤ v) = (g : _ ≃ₗ[ℤᵐᵒᵖ] _) v
    rw [equivToMatrix_mulVec, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv M := by
    refine Subtype.ext (_root_.Matrix.ext fun i j ↦ ?_)
    change hypOneRankZeroEquiv ℤ ((hypOneRankZeroEquiv ℤ).symm (M.1 *ᵥ
      hypOneRankZeroEquiv ℤ ((hypOneRankZeroEquiv ℤ).symm (Pi.single j 1)))) i = M.1 i j
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, _root_.Matrix.mulVec_single]
    simp
  map_mul' g h := by
    refine Subtype.ext ?_
    change equivToMatrix (hypOneRankZeroEquiv ℤ) ((g * h : _ ≃ₗ[ℤᵐᵒᵖ] _)) =
      equivToMatrix (hypOneRankZeroEquiv ℤ) (g : _ ≃ₗ[ℤᵐᵒᵖ] _) *
        equivToMatrix (hypOneRankZeroEquiv ℤ) (h : _ ≃ₗ[ℤᵐᵒᵖ] _)
    exact equivToMatrix_mul (hypOneRankZeroEquiv ℤ) _ _

private lemma coe_sympPlaneMatrixEquivSL2
    (g : OddHyperbolicGroup 1 (OddFormParameter.max sympZeroForm_isAntiHermitian)) :
    (sympPlaneMatrixEquivSL2 g : _root_.Matrix (Fin 2) (Fin 2) ℤ) =
      equivToMatrix (hypOneRankZeroEquiv ℤ) (g : _ ≃ₗ[ℤᵐᵒᵖ] _) := by rfl

/-- Every element of `U₂(ℤ, L_{0,max})` in the symplectic plane has determinant `1`. -/
theorem sympPlane_det_eq_one
    (g : OddHyperbolicGroup 1 (OddFormParameter.max sympZeroForm_isAntiHermitian)) :
    (sympPlaneMatrixEquivSL2 g : _root_.Matrix (Fin 2) (Fin 2) ℤ).det = 1 :=
  (sympPlaneMatrixEquivSL2 g).2

/-- The elementary transvection `T₁(0, 1)` in `U₂(ℤ, L_{0,max})`. -/
def sympPlaneWitnessOne :
    OddHyperbolicGroup 1 (OddFormParameter.max sympZeroForm_isAntiHermitian) :=
  doubleRootTransvection (OddFormParameter.max sympZeroForm_isAntiHermitian) (Sum.inl 0) 1
    (by rw [hypSpaceParam_max, OddFormParameter.mem_evenScalars_max_iff,
      Ring.Pseudoinvolution.id_apply])

/-- The elementary transvection `T₁(0, 2)` in `U₂(ℤ, L_{0,min})`. -/
def sympPlaneWitnessTwo :
    OddHyperbolicGroup 1 (OddFormParameter.min sympZeroForm_isAntiHermitian) :=
  doubleRootTransvection (OddFormParameter.min sympZeroForm_isAntiHermitian) (Sum.inl 0) 2
    (by
      rw [OddFormParameter.mem_evenScalars_iff, mem_hypSpaceParam_iff]
      refine ⟨0, 2, (zero_add 2).symm, one_mem _, ?_⟩
      rw [OddFormParameter.mem_min_iff, mem_Lmin_iff]; exact ⟨1, by ext <;> simp⟩)

private lemma sympDoubleRoot_matrix (L₀ : OddFormParameter sympZeroForm_isAntiHermitian) (r : ℤ)
    (hr : r ∈ (hypSpaceParam 1 L₀).evenScalars) :
    equivToMatrix (hypOneRankZeroEquiv ℤ)
        ((doubleRootTransvection L₀ (Sum.inl 0) r hr : OddHyperbolicGroup 1 L₀) :
          ((Fin 1 → ℤ × ℤ) × (Fin 0 → ℤ)) ≃ₗ[ℤᵐᵒᵖ] ((Fin 1 → ℤ × ℤ) × (Fin 0 → ℤ))) =
      _root_.Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 | 0, 1 => r | 1, 1 => 1 | _, _ => 0 := by
  ext i j; rw [equivToMatrix]
  fin_cases j <;> fin_cases i <;>
    simp [hypOneRankZeroEquiv_symm_apply, doubleRootTransvection_def, shortRootTransvection_apply,
      esdTransvectionMap_apply, hypSpaceForm_apply, hypSumForm_apply,
      Ring.Pseudoinvolution.invOne_id, Ring.Pseudoinvolution.id_apply, Pi.single_apply]

/-- `T₁(0, 1) ∈ EU₂(ℤ, L_{0,max}) \ U₂(ℤ, L_{0,min})` and `T₁(0, 2) ∈ EU₂(ℤ, L_{0,min})`. -/
theorem sympPlaneWitness_spec :
    sympPlaneWitnessOne ∈
        elementaryHyperbolicGroup 1 (OddFormParameter.max sympZeroForm_isAntiHermitian) ∧
      ((sympPlaneWitnessOne :
          OddHyperbolicGroup 1 (OddFormParameter.max sympZeroForm_isAntiHermitian)) :
          ((Fin 1 → ℤ × ℤ) × (Fin 0 → ℤ)) ≃ₗ[ℤᵐᵒᵖ] ((Fin 1 → ℤ × ℤ) × (Fin 0 → ℤ))) ∉
        Group (hypSpaceParam 1 (OddFormParameter.min sympZeroForm_isAntiHermitian)) ∧
      (sympPlaneMatrixEquivSL2 sympPlaneWitnessOne : _root_.Matrix (Fin 2) (Fin 2) ℤ) =
        (_root_.Matrix.of fun i j ↦ match i, j with
          | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | _, _ => 0) ∧
      sympPlaneWitnessTwo ∈
        elementaryHyperbolicGroup 1 (OddFormParameter.min sympZeroForm_isAntiHermitian) ∧
      equivToMatrix (hypOneRankZeroEquiv ℤ)
          ((sympPlaneWitnessTwo :
            OddHyperbolicGroup 1 (OddFormParameter.min sympZeroForm_isAntiHermitian)) :
            ((Fin 1 → ℤ × ℤ) × (Fin 0 → ℤ)) ≃ₗ[ℤᵐᵒᵖ] ((Fin 1 → ℤ × ℤ) × (Fin 0 → ℤ))) =
        (_root_.Matrix.of fun i j ↦ match i, j with
          | 0, 0 => 1 | 0, 1 => 2 | 1, 1 => 1 | _, _ => 0) := by
  refine ⟨doubleRootTransvection_mem_elementaryHyperbolicGroup _ _ _ _, fun hmin ↦ ?_,
    ?_, doubleRootTransvection_mem_elementaryHyperbolicGroup _ _ _ _, sympDoubleRoot_matrix _ 2 _⟩
  · have hcong := ((mem_group_iff _).mp hmin).2 (hypBasis (Sum.inr 0))
    rw [mem_hypSpaceParam_iff] at hcong; obtain ⟨r₁, r₂, hsum, hr₁, hr₂⟩ := hcong
    rw [mem_hypSumParam_iff, Fin.sum_univ_one] at hr₁; obtain ⟨a, ha⟩ := hr₁
    rw [OddFormParameter.mem_min_iff, mem_Lmin_iff] at hr₂; obtain ⟨b, hb⟩ := hr₂
    have hsc2 : r₂ = 2 * b := by
      simpa [Ring.Pseudoinvolution.id_apply, two_mul] using congrArg Heisenberg.scalar hb
    have hdiff : (((sympPlaneWitnessOne :
        OddHyperbolicGroup 1 (OddFormParameter.max sympZeroForm_isAntiHermitian)) :
        ((Fin 1 → ℤ × ℤ) × (Fin 0 → ℤ)) ≃ₗ[ℤᵐᵒᵖ] ((Fin 1 → ℤ × ℤ) × (Fin 0 → ℤ)))
        (hypBasis (Sum.inr 0)) - hypBasis (Sum.inr 0)).1 0 = (1, 0) := by
      rw [sympPlaneWitnessOne, doubleRootTransvection_def, shortRootTransvection_apply,
        esdTransvectionMap_apply]
      simp [hypSpaceForm_apply, hypSumForm_apply, Ring.Pseudoinvolution.invOne_id,
        Ring.Pseudoinvolution.id_apply]
    have hpair : hypSpaceForm (Ring.Pseudoinvolution.id ℤ) 1 sympZeroForm
        (hypBasis (Sum.inr 0) - ((sympPlaneWitnessOne :
          OddHyperbolicGroup 1 (OddFormParameter.max sympZeroForm_isAntiHermitian)) :
          ((Fin 1 → ℤ × ℤ) × (Fin 0 → ℤ)) ≃ₗ[ℤᵐᵒᵖ] ((Fin 1 → ℤ × ℤ) × (Fin 0 → ℤ)))
          (hypBasis (Sum.inr 0)))
        (hypBasis (Sum.inr 0)) = -1 := by
      rw [← neg_sub, (hypSpaceForm _ 1 sympZeroForm).map_neg_left, hypSpaceForm_apply,
        hypSumForm_apply, Fin.sum_univ_one, hdiff, hypBasis_inr, hypPlaneForm_apply]; simp
    simp only [id_eq] at hsum ha; rw [hdiff] at ha; rw [hpair, ha, hsc2] at hsum
    simp only [Ring.Pseudoinvolution.id_apply, Ring.Pseudoinvolution.invOne_id] at hsum; omega
  · rw [coe_sympPlaneMatrixEquivSL2, sympPlaneWitnessOne]
    exact sympDoubleRoot_matrix (OddFormParameter.max sympZeroForm_isAntiHermitian) 1 _

/-! #### Part 3: Twisted Gaussian-Integer Hyperbolic Space -/

/-- Rank-one anti-Hermitian form `⟨x, y⟩ = star (x 0) * (1 - i) * y 0` on `Fin 1 → GaussianInt`
for `Ring.Pseudoinvolution.gaussianUnitI`. -/
def gaussianTwistRankOneForm :
    Ring.Pseudoinvolution.gaussianUnitI.SesqForm (Fin 1 → GaussianInt) :=
  PaperLib.Matrix.toPseudoinvSesqForm Ring.Pseudoinvolution.gaussianUnitI
    (_root_.Matrix.of fun (_ _ : Fin 1) ↦ (⟨1, -1⟩ : GaussianInt))

private lemma gaussianUnitI_coords (z : GaussianInt) :
    Ring.Pseudoinvolution.gaussianUnitI z = ⟨z.im, z.re⟩ := by
  rw [Ring.Pseudoinvolution.gaussianUnitI_apply]; apply Zsqrtd.ext <;> simp

/-- `gaussianTwistRankOneForm` is anti-Hermitian. -/
theorem gaussianTwistRankOneForm_isAntiHermitian : gaussianTwistRankOneForm.IsAntiHermitian := by
  rw [gaussianTwistRankOneForm, PaperLib.Matrix.isAntiHermitian_toPseudoinvSesqForm_iff]
  refine _root_.Matrix.ext fun i j ↦ ?_; apply Zsqrtd.ext <;> simp

private lemma gaussianTwistRankOneForm_apply (x y : Fin 1 → GaussianInt) :
    gaussianTwistRankOneForm x y =
      ⟨-1, -1⟩ * Ring.Pseudoinvolution.gaussianUnitI (x 0) * y 0 := by
  rw [gaussianTwistRankOneForm, PaperLib.Matrix.toPseudoinvSesqForm_apply,
    Ring.Pseudoinvolution.invOne_gaussianUnitI, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [_root_.Matrix.of_apply]; apply Zsqrtd.ext <;> simp <;> ring

private lemma gaussianTwistRankOneForm_diag (t : Fin 1 → GaussianInt) :
    gaussianTwistRankOneForm t t =
      ⟨(t 0).re ^ 2 + (t 0).im ^ 2, -((t 0).re ^ 2 + (t 0).im ^ 2)⟩ := by
  rw [gaussianTwistRankOneForm_apply, gaussianUnitI_coords]; apply Zsqrtd.ext <;> simp <;> ring

/-- The `3 × 3` twisted Gaussian-integer hyperbolic form matrix. -/
@[expose] def gaussianTwistHypMatrix : _root_.Matrix (Fin 3) (Fin 3) GaussianInt :=
  _root_.Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 1 | 1, 0 => ⟨0, -1⟩ | 2, 2 => ⟨1, -1⟩ | _, _ => 0

/-- `gaussianTwistHypMatrix` satisfies `Φᵀ = -Φ.map gaussianUnitI`. -/
theorem gaussianTwistHypMatrix_isAntiHermitian :
    gaussianTwistHypMatrixᵀ = -gaussianTwistHypMatrix.map Ring.Pseudoinvolution.gaussianUnitI := by
  refine _root_.Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> (apply Zsqrtd.ext <;> simp [gaussianTwistHypMatrix])

/-- For `gaussianTwistRankOneForm`, `(max).evenScalars = (min).evenScalars = ℤ · (1 + i)` and
`(max).evenVectors = ⊤`. -/
theorem gaussianTwistRankOne_evenScalars_and_evenVectors :
    (OddFormParameter.max gaussianTwistRankOneForm_isAntiHermitian).evenScalars =
        (OddFormParameter.min gaussianTwistRankOneForm_isAntiHermitian).evenScalars ∧
      (∀ a : GaussianInt,
        a ∈ (OddFormParameter.max gaussianTwistRankOneForm_isAntiHermitian).evenScalars ↔
          ∃ k : ℤ, a = ⟨k, k⟩) ∧
      (OddFormParameter.max gaussianTwistRankOneForm_isAntiHermitian).evenVectors = ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · ext a; rw [OddFormParameter.mem_evenScalars_max_iff, OddFormParameter.mem_evenScalars_min_iff]
    refine ⟨fun ha ↦ ⟨⟨a.re, 0⟩, ?_⟩,
      fun ⟨r, hr⟩ ↦ hr ▸ Zsqrtd.ext (by simp [add_comm]) (by simp [add_comm])⟩
    have hre : a.re = a.im := by simpa [gaussianUnitI_coords] using congrArg Zsqrtd.re ha
    exact Zsqrtd.ext (by simp) (by simp [hre])
  · intro a; rw [OddFormParameter.mem_evenScalars_max_iff]
    refine ⟨fun ha ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ Zsqrtd.ext (by simp) (by simp)⟩
    have hre : a.re = a.im := by simpa [gaussianUnitI_coords] using congrArg Zsqrtd.re ha
    exact ⟨a.re, Zsqrtd.ext rfl hre.symm⟩
  · rw [eq_top_iff]; intro t _
    refine (OddFormParameter.mem_evenVectors_iff _).mpr ⟨⟨(t 0).re ^ 2 + (t 0).im ^ 2, 0⟩, ?_⟩
    rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk,
      gaussianTwistRankOneForm_diag]; apply Zsqrtd.ext <;> simp

/-- Witness matrix `N₁ = [[1, -i, -1 - i], [0, 1, 0], [0, 1, 1]]` over `GaussianInt`. -/
@[expose] def gaussianTwistWitnessMatrixOne : _root_.Matrix (Fin 3) (Fin 3) GaussianInt :=
  _root_.Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => ⟨0, -1⟩ | 0, 2 => ⟨-1, -1⟩ | 1, 1 => 1 | 2, 1 => 1 | 2, 2 => 1
    | _, _ => 0

/-- Witness matrix `N₂ = [[1, 1 - i, 0], [0, 1, 0], [0, 0, 1]]` over `GaussianInt`. -/
@[expose] def gaussianTwistWitnessMatrixTwo : _root_.Matrix (Fin 3) (Fin 3) GaussianInt :=
  _root_.Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => ⟨1, -1⟩ | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0

/-- The witness `T_{e_1, v_0}(1)` in `OddHyperbolicGroup 1 (max gaussianTwistRankOneForm)`. -/
def gaussianTwistWitnessOne :
    OddHyperbolicGroup 1 (OddFormParameter.max gaussianTwistRankOneForm_isAntiHermitian) :=
  esdTransvection (hypSpaceParam 1 (OddFormParameter.max gaussianTwistRankOneForm_isAntiHermitian))
    (u := hypBasis (Sum.inl 0)) (v := (0, fun _ ↦ (1 : GaussianInt))) (r := 1)
    (hypBasis_mem_hypSpaceParam _ (Sum.inl 0)) (by
      rw [hypSpaceParam_max, OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk,
        hypSpaceForm_apply, hypSumForm_apply, gaussianTwistRankOneForm_diag]
      apply Zsqrtd.ext <;> simp) (hypSpaceForm_hypBasis_inr _ _)

/-- The witness `T_{2χ_1}(1 + i)` in `OddHyperbolicGroup 1 (max gaussianTwistRankOneForm)`. -/
def gaussianTwistWitnessTwo :
    OddHyperbolicGroup 1 (OddFormParameter.max gaussianTwistRankOneForm_isAntiHermitian) :=
  doubleRootTransvection (OddFormParameter.max gaussianTwistRankOneForm_isAntiHermitian)
    (Sum.inl 0) ⟨1, 1⟩
    (by rw [hypSpaceParam_max, OddFormParameter.mem_evenScalars_max_iff]; apply Zsqrtd.ext <;> simp)

/-- `gaussianTwistWitnessOne` and `gaussianTwistWitnessTwo` belong to `EU₂(ℤ[i], L_{0,max})`,
have matrices `N₁` and `N₂`, and satisfy `σ.invOne • ((N.map σ)ᵀ * Φ * N) = Φ`. -/
theorem gaussianTwistWitness_spec :
    gaussianTwistWitnessOne ∈ elementaryHyperbolicGroup 1
        (OddFormParameter.max gaussianTwistRankOneForm_isAntiHermitian) ∧
      (∀ x, hypOneRankOneEquiv GaussianInt ((gaussianTwistWitnessOne : _ ≃ₗ[GaussianIntᵐᵒᵖ] _) x) =
        gaussianTwistWitnessMatrixOne *ᵥ hypOneRankOneEquiv GaussianInt x) ∧
      Ring.Pseudoinvolution.gaussianUnitI.invOne •
          ((gaussianTwistWitnessMatrixOne.map Ring.Pseudoinvolution.gaussianUnitI)ᵀ *
            gaussianTwistHypMatrix * gaussianTwistWitnessMatrixOne) =
        gaussianTwistHypMatrix ∧
      gaussianTwistWitnessTwo ∈ elementaryHyperbolicGroup 1
        (OddFormParameter.max gaussianTwistRankOneForm_isAntiHermitian) ∧
      (∀ x, hypOneRankOneEquiv GaussianInt ((gaussianTwistWitnessTwo : _ ≃ₗ[GaussianIntᵐᵒᵖ] _) x) =
        gaussianTwistWitnessMatrixTwo *ᵥ hypOneRankOneEquiv GaussianInt x) ∧
      Ring.Pseudoinvolution.gaussianUnitI.invOne •
          ((gaussianTwistWitnessMatrixTwo.map Ring.Pseudoinvolution.gaussianUnitI)ᵀ *
            gaussianTwistHypMatrix * gaussianTwistWitnessMatrixTwo) =
        gaussianTwistHypMatrix := by
  have h1_mem : gaussianTwistWitnessOne ∈ elementaryHyperbolicGroup 1
      (OddFormParameter.max gaussianTwistRankOneForm_isAntiHermitian) := by
    rw [elementaryHyperbolicGroup_eq_rankOneGenSubgroup]
    exact esdTransvection_inl_zero_mem_rankOneGenSubgroup _
      (hypSpaceForm_hypBasis_inr _ _) (hypSpaceForm_hypBasis_inr _ _) _
  have h1_mat : equivToMatrix (hypOneRankOneEquiv GaussianInt)
      (gaussianTwistWitnessOne : _ ≃ₗ[GaussianIntᵐᵒᵖ] _) = gaussianTwistWitnessMatrixOne := by
    refine _root_.Matrix.ext fun i j ↦ ?_; rw [equivToMatrix]
    fin_cases j <;> fin_cases i <;>
      · apply Zsqrtd.ext <;> simp [gaussianTwistWitnessOne, gaussianTwistWitnessMatrixOne,
          esdTransvectionMap_apply, hypSpaceForm_apply, hypSumForm_apply,
          gaussianTwistRankOneForm_apply, Ring.Pseudoinvolution.invOne_gaussianUnitI,
          Pi.single_apply]
  have h2_mat : equivToMatrix (hypOneRankOneEquiv GaussianInt)
      (gaussianTwistWitnessTwo : _ ≃ₗ[GaussianIntᵐᵒᵖ] _) = gaussianTwistWitnessMatrixTwo := by
    refine _root_.Matrix.ext fun i j ↦ ?_; rw [equivToMatrix]
    fin_cases j <;> fin_cases i <;>
      · apply Zsqrtd.ext <;> simp [gaussianTwistWitnessTwo, gaussianTwistWitnessMatrixTwo,
          doubleRootTransvection_def, shortRootTransvection_apply, esdTransvectionMap_apply,
          hypSpaceForm_apply, hypSumForm_apply, Ring.Pseudoinvolution.invOne_gaussianUnitI,
          Pi.single_apply]
  have hform : ∀ u v, hypSpaceForm Ring.Pseudoinvolution.gaussianUnitI 1
      gaussianTwistRankOneForm u v =
      PaperLib.Matrix.toPseudoinvSesqForm Ring.Pseudoinvolution.gaussianUnitI
        gaussianTwistHypMatrix
        (hypOneRankOneEquiv GaussianInt u) (hypOneRankOneEquiv GaussianInt v) := fun u v ↦ by
    have he := hypOneRankOneEquiv_form_eq Ring.Pseudoinvolution.gaussianUnitI
      (⟨1, -1⟩ : GaussianInt) u v
    have hPhi : (_root_.Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 1 => (1 : GaussianInt) | 1, 0 => -Ring.Pseudoinvolution.gaussianUnitI 1
        | 2, 2 => ⟨1, -1⟩ | _, _ => 0) = gaussianTwistHypMatrix := by
      refine _root_.Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> (apply Zsqrtd.ext <;> simp [gaussianTwistHypMatrix])
    rwa [gaussianTwistRankOneForm, ← hPhi]
  exact ⟨h1_mem, fun x ↦ by rw [equivToMatrix_apply, h1_mat],
    matrix_isometry_of_mem_oddHyperbolicGroup (hypOneRankOneEquiv GaussianInt)
      gaussianTwistHypMatrix hform gaussianTwistWitnessOne gaussianTwistWitnessMatrixOne h1_mat,
    doubleRootTransvection_mem_elementaryHyperbolicGroup _ _ _ _,
    fun x ↦ by rw [equivToMatrix_apply, h2_mat],
    matrix_isometry_of_mem_oddHyperbolicGroup (hypOneRankOneEquiv GaussianInt)
      gaussianTwistHypMatrix hform gaussianTwistWitnessTwo gaussianTwistWitnessMatrixTwo h2_mat⟩

end Witnesses

end PaperLib.OddUnitary
