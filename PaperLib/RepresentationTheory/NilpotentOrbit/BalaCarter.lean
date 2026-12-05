module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Semisimple
public import PaperLib.LinearAlgebra.RootSystem.Subsystem
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.Algebra.Lie.Sl2.WeightedDiagram.Finite
public import TauCeti.Algebra.Lie.Weights.Borel

import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.Solvable
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.JordanChevalley
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.Derivation.JordanChevalley
import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.Algebra.Lie.Killing.AdNilpotent
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Sl2.Centralizer
import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
import TauCeti.Algebra.Lie.Sl2.Spectrum
import TauCeti.Algebra.Lie.Sl2.WeightMultiplicity
import TauCeti.Algebra.Lie.Weights.Diagonalizable
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Trace.Exact

/-!
# Dynkin Grading, Jacobson--Morozov Parabolics, and Bala--Carter Theory

Structure theory of `sl₂`-triples and nilpotent orbits over characteristic-zero fields under
standard Lean axioms:
Dynkin `ℤ`-grading (`IsSl2Triple.dynkinPiece`), Jacobson--Morozov Levi, parabolic, and nilradical
subalgebras, Kostant--Richardson dimension identities, the canonical symplectic form on the
weight-`1` piece and evenness (`IsSl2Triple.IsEven`), triple centralizers
(`IsSl2Triple.tripleCentralizer`), Bala--Carter reduction via `LieAlgebra.setCentralizer` and
`LieAlgebra.IsDistinguishedNilpotent`, standard Levis and parabolics via weighted Dynkin diagrams
(`LieAlgebra.standardLeviSubalgebra`, `LieAlgebra.standardParabolicSubalgebra`), and a concrete
regular distinguished witness in `sl₂(ℚ)`.

## References
* P. Bala and R. W. Carter, *Classes of unipotent elements in simple algebraic groups. I*,
  Math. Proc. Cambridge Philos. Soc. **79** (1976), 401--425.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, 1993.
-/

public section

open LieAlgebra LieModule Module
open scoped DirectSum TensorProduct

/-! ### 1. Dynkin Grading and Jacobson--Morozov Parabolic -/

namespace IsSl2Triple
section Grading
variable {L : Type*} [LieRing L] {h e f : L} (t : IsSl2Triple h e f)

/-- The `i`-th Dynkin eigenspace `𝔤(i) = ker (ad h - i)` attached to an `sl₂` triple. -/
def dynkinPiece (_t : IsSl2Triple h e f) (K : Type*) [Field K] [LieAlgebra K L] (i : ℤ) :
    Submodule K L := (ad K L h).eigenspace (i : K)

theorem dynkinPiece_def {K : Type*} [Field K] [LieAlgebra K L] (i : ℤ) :
    t.dynkinPiece K i = (ad K L h).eigenspace (i : K) := by rw [dynkinPiece]

@[simp, grind =] theorem mem_dynkinPiece_iff {K : Type*} [Field K] [LieAlgebra K L] {i : ℤ}
    {x : L} : x ∈ t.dynkinPiece K i ↔ ⁅h, x⁆ = (i : K) • x := by
  rw [dynkinPiece_def, Module.End.mem_eigenspace_iff, ad_apply]

theorem lie_mem_dynkinPiece {K : Type*} [Field K] [LieAlgebra K L] {i j : ℤ} {x y : L}
    (hx : x ∈ t.dynkinPiece K i) (hy : y ∈ t.dynkinPiece K j) :
    ⁅x, y⁆ ∈ t.dynkinPiece K (i + j) := by
  rw [mem_dynkinPiece_iff] at hx hy ⊢
  rw [leibniz_lie, hx, hy, lie_smul, smul_lie, ← add_smul, Int.cast_add]

section ExplicitK1
variable (K : Type*) [Field K] [LieAlgebra K L]
theorem h_mem_dynkinPiece : h ∈ t.dynkinPiece K 0 := by simp

theorem e_mem_dynkinPiece : e ∈ t.dynkinPiece K 2 := by
  rw [mem_dynkinPiece_iff, t.lie_h_e_nsmul, Int.cast_ofNat, two_smul, two_smul]

theorem f_mem_dynkinPiece : f ∈ t.dynkinPiece K (-2) := by
  rw [mem_dynkinPiece_iff, t.lie_h_f_nsmul]; simp [two_smul]

private lemma dynkinPiece_fun_eq :
    t.dynkinPiece K = fun z : ℤ ↦ (toEnd K L L h).eigenspace (z : K) :=
  funext fun _ ↦ by rw [dynkinPiece_def, ad_eq_toEnd]

theorem isInternal_dynkinPiece [CharZero K] [FiniteDimensional K L] :
    DirectSum.IsInternal (t.dynkinPiece K) :=
  t.dynkinPiece_fun_eq K ▸ TauCeti.isInternal_eigenspace_toEnd_intCast (M := L) t

theorem iSup_dynkinPiece_eq_top [CharZero K] [FiniteDimensional K L] :
    ⨆ i : ℤ, t.dynkinPiece K i = ⊤ :=
  t.dynkinPiece_fun_eq K ▸ TauCeti.iSup_eigenspace_toEnd_intCast_eq_top (M := L) t

/-- The linear equivalence decomposing `L` into the direct sum of its Dynkin pieces `𝔤(i)`. -/
noncomputable def dynkinDecompose [CharZero K] [FiniteDimensional K L] :
    L ≃ₗ[K] ⨁ i : ℤ, t.dynkinPiece K i :=
  @DirectSum.decomposeLinearEquiv _ _ _ _ _ _ _ (t.dynkinPiece K)
    (t.isInternal_dynkinPiece K).chooseDecomposition

@[simp] theorem dynkinDecompose_of_mem_same [CharZero K] [FiniteDimensional K L] {x : L} {i : ℤ}
    (hx : x ∈ t.dynkinPiece K i) : (t.dynkinDecompose K x i : L) = x := by
  rw [dynkinDecompose]; let _ := (t.isInternal_dynkinPiece K).chooseDecomposition
  exact DirectSum.decompose_of_mem_same (t.dynkinPiece K) hx

@[simp] theorem dynkinDecompose_of_mem_ne [CharZero K] [FiniteDimensional K L] {x : L} {i j : ℤ}
    (hx : x ∈ t.dynkinPiece K i) (hij : i ≠ j) : (t.dynkinDecompose K x j : L) = 0 := by
  rw [dynkinDecompose]; let _ := (t.isInternal_dynkinPiece K).chooseDecomposition
  exact DirectSum.decompose_of_mem_ne (t.dynkinPiece K) hx hij

/-- The Jacobson--Morozov Levi subalgebra `𝔤(0) = ker (ad h)` of an `sl₂` triple. -/
def jacobsonMorozovLevi : LieSubalgebra K L where
  __ := t.dynkinPiece K 0; lie_mem' hx hy := zero_add (0 : ℤ) ▸ t.lie_mem_dynkinPiece hx hy

theorem jacobsonMorozovLevi_toSubmodule :
    (t.jacobsonMorozovLevi K : Submodule K L) = t.dynkinPiece K 0 := by rw [jacobsonMorozovLevi]
end ExplicitK1

@[simp, grind =] theorem mem_jacobsonMorozovLevi_iff {K : Type*} [Field K] [LieAlgebra K L]
    {x : L} : x ∈ t.jacobsonMorozovLevi K ↔ x ∈ t.dynkinPiece K 0 := Iff.rfl

section ExplicitK2
variable (K : Type*) [Field K] [LieAlgebra K L]
private lemma lie_mem_iSup_dynkinPiece_ge {a b : ℤ} {x y : L}
    (hx : x ∈ ⨆ (i : ℤ) (_ : a ≤ i), t.dynkinPiece K i)
    (hy : y ∈ ⨆ (j : ℤ) (_ : b ≤ j), t.dynkinPiece K j) :
    ⁅x, y⁆ ∈ ⨆ (k : ℤ) (_ : a + b ≤ k), t.dynkinPiece K k := by
  let P := ⨆ (k : ℤ) (_ : a + b ≤ k), t.dynkinPiece K k
  have hm := IsConcreteLE.le_iff.mp (iSup₂_le fun i hi x' hx' ↦ by
    rw [Submodule.mem_comap, LinearMap.neg_apply, ad_apply, lie_skew]
    exact IsConcreteLE.le_iff.mp (iSup₂_le fun j hj y' hy' ↦ Submodule.mem_iSup_of_mem (i + j)
      (Submodule.mem_iSup_of_mem (add_le_add hi hj) (t.lie_mem_dynkinPiece hx' hy')) :
      _ ≤ P.comap (ad K L x')) hy : _ ≤ P.comap (-ad K L y)) hx
  rwa [Submodule.mem_comap, LinearMap.neg_apply, ad_apply, lie_skew] at hm

/-- The Jacobson--Morozov parabolic subalgebra `𝔭 = ⨁_{i ≥ 0} 𝔤(i)` of an `sl₂` triple. -/
def jacobsonMorozovParabolic : LieSubalgebra K L where
  __ := ⨆ (i : ℤ) (_ : 0 ≤ i), t.dynkinPiece K i
  lie_mem' hx hy := zero_add (0 : ℤ) ▸ t.lie_mem_iSup_dynkinPiece_ge K hx hy

theorem jacobsonMorozovParabolic_toSubmodule :
    (t.jacobsonMorozovParabolic K : Submodule K L) =
      ⨆ (i : ℤ) (_ : 0 ≤ i), t.dynkinPiece K i := by
  rw [jacobsonMorozovParabolic]
end ExplicitK2

@[simp, grind =] theorem mem_jacobsonMorozovParabolic_iff {K : Type*} [Field K] [CharZero K]
    [LieAlgebra K L] [FiniteDimensional K L] {x : L} :
    x ∈ t.jacobsonMorozovParabolic K ↔ ∀ i : ℤ, i < 0 → (t.dynkinDecompose K x i : L) = 0 := by
  classical
  let _ := (t.isInternal_dynkinPiece K).chooseDecomposition
  refine ⟨fun hx j hj ↦ ?_, fun hneg ↦ ?_⟩
  · rw [← LieSubalgebra.mem_toSubmodule, jacobsonMorozovParabolic_toSubmodule] at hx
    let φ : L →ₗ[K] t.dynkinPiece K j :=
      (DirectSum.component K ℤ (fun i ↦ t.dynkinPiece K i) j).comp
        (t.dynkinDecompose K).toLinearMap
    exact congrArg Subtype.val <| (iSup₂_le (f := fun i (_ : 0 ≤ i) ↦ t.dynkinPiece K i)
      fun i hi _ hz ↦ Subtype.ext (t.dynkinDecompose_of_mem_ne K hz (by omega)) :
      _ ≤ LinearMap.ker φ) hx
  · have hsum : (∑ i ∈ (t.dynkinDecompose K x).support, (t.dynkinDecompose K x i : L)) = x := by
      simp_rw [dynkinDecompose, DirectSum.decomposeLinearEquiv_apply]
      exact DirectSum.sum_support_decompose (t.dynkinPiece K) x
    rw [← hsum, ← LieSubalgebra.mem_toSubmodule, jacobsonMorozovParabolic_toSubmodule]
    exact Submodule.sum_mem _ fun i _ ↦ if hi : 0 ≤ i then Submodule.mem_iSup_of_mem i
      (Submodule.mem_iSup_of_mem hi (t.dynkinDecompose K x i).2)
      else by rw [hneg i (not_le.mp hi)]; exact Submodule.zero_mem _

/-- The nilradical `𝔫 = ⨁_{i > 0} 𝔤(i)` of the Jacobson--Morozov parabolic `𝔭`. -/
def jacobsonMorozovNilradical (K : Type*) [Field K] [LieAlgebra K L] :
    LieIdeal K (t.jacobsonMorozovParabolic K) where
  __ := Submodule.comap (t.jacobsonMorozovParabolic K).toSubmodule.subtype
    (⨆ (i : ℤ) (_ : 0 < i), t.dynkinPiece K i)
  lie_mem {x y} hy := by
    change ⁅(x : L), (y : L)⁆ ∈ ⨆ (i : ℤ) (_ : 0 < i), t.dynkinPiece K i
    change (y : L) ∈ ⨆ (i : ℤ) (_ : 0 < i), t.dynkinPiece K i at hy
    simp only [Int.lt_iff_add_one_le, zero_add] at hy ⊢
    exact zero_add (1 : ℤ) ▸ t.lie_mem_iSup_dynkinPiece_ge K x.2 hy

@[simp, grind =] theorem mem_jacobsonMorozovNilradical_iff {K : Type*} [Field K] [LieAlgebra K L]
    {x : t.jacobsonMorozovParabolic K} :
    x ∈ t.jacobsonMorozovNilradical K ↔ (x : L) ∈ ⨆ (i : ℤ) (_ : 0 < i), t.dynkinPiece K i :=
  Iff.rfl

section ExplicitK3
variable (K : Type*) [Field K] [LieAlgebra K L]
theorem jacobsonMorozovNilradical_toSubmodule_map :
    (t.jacobsonMorozovNilradical K : Submodule K (t.jacobsonMorozovParabolic K)).map
      (t.jacobsonMorozovParabolic K).toSubmodule.subtype =
      ⨆ (i : ℤ) (_ : 0 < i), t.dynkinPiece K i := by
  ext y; exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hy ↦ ⟨⟨y, t.jacobsonMorozovParabolic_toSubmodule K
    ▸ IsConcreteLE.le_iff.mp (iSup₂_le fun i (hi : 0 < i) ↦
      le_iSup_of_le i (le_iSup_of_le hi.le le_rfl)) hy⟩, hy, rfl⟩⟩

/-- The weight `≥ 2` nilpotent submodule `⨆_{i ≥ 2} 𝔤(i)`, equal to `ad e (𝔭)`. -/
def jacobsonMorozovTwoNil : Submodule K L := ⨆ (i : ℤ) (_ : 2 ≤ i), t.dynkinPiece K i

theorem jacobsonMorozovTwoNil_def :
    t.jacobsonMorozovTwoNil K = ⨆ (i : ℤ) (_ : 2 ≤ i), t.dynkinPiece K i := by
  rw [jacobsonMorozovTwoNil]
end ExplicitK3

theorem ker_ad_e_le_jacobsonMorozovParabolic {K : Type*} [Field K] [CharZero K] [LieAlgebra K L]
    [FiniteDimensional K L] :
    LinearMap.ker (ad K L e) ≤ (t.jacobsonMorozovParabolic K : Submodule K L) := by
  rw [jacobsonMorozovParabolic_toSubmodule, ad_eq_toEnd, t.ker_toEnd_e_eq_iSup_inf_eigenspace]
  refine iSup_le fun n ↦ inf_le_right.trans ?_
  rw [← Int.cast_natCast (R := K) n, ← ad_eq_toEnd, ← t.dynkinPiece_def]
  exact le_iSup_of_le (n : ℤ) (le_iSup_of_le (Int.natCast_nonneg n) le_rfl)

theorem map_ad_e_dynkinPiece_nat {K : Type*} [Field K] [CharZero K] [LieAlgebra K L]
    [FiniteDimensional K L] (n : ℕ) :
    (t.dynkinPiece K n).map (ad K L e) = t.dynkinPiece K (n + 2 : ℤ) := by
  simp only [dynkinPiece_def, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, ad_eq_toEnd]
  exact t.map_toEnd_e_eigenspace (M := L) (μ := (n : K)) fun m hm ↦
    Nat.cast_ne_zero.mpr (by omega : n + 2 + m ≠ 0) (by push_cast; linear_combination hm)

section ExplicitK4
variable (K : Type*) [Field K] [LieAlgebra K L]
theorem map_ad_e_jacobsonMorozovParabolic [CharZero K] [FiniteDimensional K L] :
    (t.jacobsonMorozovParabolic K : Submodule K L).map (ad K L e) =
      t.jacobsonMorozovTwoNil K := by
  rw [jacobsonMorozovParabolic_toSubmodule, jacobsonMorozovTwoNil_def, Submodule.map_iSup]
  refine le_antisymm (iSup_le fun i ↦ Submodule.map_iSup (ad K L e) _ ▸ iSup_le fun hi ↦ by
    lift i to ℕ using hi; rw [t.map_ad_e_dynkinPiece_nat]
    exact le_iSup_of_le (i + 2 : ℤ) (le_iSup_of_le (by omega) le_rfl)) (iSup₂_le fun i hi ↦ ?_)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) + 2 := ⟨(i - 2).toNat, by omega⟩
  rw [← t.map_ad_e_dynkinPiece_nat n]
  exact le_iSup_of_le (n : ℤ) (Submodule.map_mono (le_iSup_of_le (Int.natCast_nonneg n) le_rfl))

theorem finrank_dynkinPiece_neg [CharZero K] [FiniteDimensional K L] (i : ℤ) :
    finrank K (t.dynkinPiece K (-i)) = finrank K (t.dynkinPiece K i) := by
  rw [dynkinPiece_def, dynkinPiece_def, ad_eq_toEnd, Int.cast_neg]
  exact (TauCeti.finrank_eigenspace_toEnd_neg (M := L) t (i : K)).symm

theorem finrank_ker_ad_e_eq_add [CharZero K] [FiniteDimensional K L] :
    finrank K (LinearMap.ker (ad K L e)) =
      finrank K (t.dynkinPiece K 0) + finrank K (t.dynkinPiece K 1) := by
  rw [dynkinPiece_def, dynkinPiece_def, Int.cast_zero, Int.cast_one, ad_eq_toEnd]
  exact t.finrank_ker_toEnd_e_eq_finrank_eigenspace_zero_add_finrank_eigenspace_one
    (K := K) (M := L)

private lemma exists_bound_dynkinPiece_eq_bot [CharZero K] [FiniteDimensional K L] :
    ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) < |i| → t.dynkinPiece K i = ⊥ := by
  obtain ⟨N, hN⟩ := ((ad K L h).finite_hasEigenvalue.preimage
    (Int.cast_injective (α := K)).injOn).bddAbove
  refine ⟨N.natAbs, fun i hi ↦ by_contra fun hne ↦ ?_⟩
  have := hN (Module.End.hasEigenvalue_iff.mpr hne)
  have := hN (Module.End.hasEigenvalue_iff.mpr fun hb ↦ hne <| Submodule.finrank_eq_zero.mp
    ((t.finrank_dynkinPiece_neg K i).symm.trans (by rw [t.dynkinPiece_def, hb, finrank_bot])))
  rcases abs_cases i with _ | _ <;> omega

private lemma finrank_iSup_finset_dynkinPiece [CharZero K] [FiniteDimensional K L]
    (s : Finset ℤ) :
    finrank K (⨆ i : s, t.dynkinPiece K i.1 : Submodule K L) =
      ∑ i ∈ s, finrank K (t.dynkinPiece K i) := by
  rw [TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep (V := fun i : s ↦ t.dynkinPiece K i.1)
      ((t.isInternal_dynkinPiece K).submodule_iSupIndep.comp Subtype.coe_injective),
    Finset.univ_eq_attach, Finset.sum_attach s (fun i ↦ finrank K (t.dynkinPiece K i))]

theorem finrank_eq_finrank_dynkinPiece_zero_add_two_mul_nilradical [CharZero K]
    [FiniteDimensional K L] : finrank K L =
      finrank K (t.dynkinPiece K 0) + 2 * finrank K (t.jacobsonMorozovNilradical K) := by
  obtain ⟨N, hN⟩ := t.exists_bound_dynkinPiece_eq_bot K
  have htop : (⊤ : Submodule K L) = ⨆ i : Finset.Icc (-(N : ℤ)) N, t.dynkinPiece K i.1 :=
    le_antisymm (t.iSup_dynkinPiece_eq_top K ▸ iSup_le fun i ↦ if hm : |i| ≤ N then le_iSup
      (fun j : Finset.Icc (-(N : ℤ)) N ↦ t.dynkinPiece K j.1)
      ⟨i, Finset.mem_Icc.mpr (abs_le.mp hm)⟩
      else (hN i (not_le.mp hm)).le.trans bot_le) le_top
  have hpos : (⨆ (i : ℤ) (_ : 0 < i), t.dynkinPiece K i) =
      ⨆ i : Finset.Ioc (0 : ℤ) N, t.dynkinPiece K i.1 :=
    le_antisymm (iSup₂_le fun i hi ↦ if hl : i ≤ N then le_iSup
      (fun j : Finset.Ioc (0 : ℤ) N ↦ t.dynkinPiece K j.1) ⟨i, Finset.mem_Ioc.mpr ⟨hi, hl⟩⟩
      else (hN i (lt_of_lt_of_le (not_le.mp hl) (le_abs_self i))).le.trans bot_le)
      (iSup_le fun i ↦ le_iSup_of_le i.1 (le_iSup_of_le (Finset.mem_Ioc.mp i.2).1 le_rfl))
  have heq : finrank K (t.jacobsonMorozovNilradical K) =
      ∑ i ∈ Finset.Ioc (0 : ℤ) N, finrank K (t.dynkinPiece K i) := by
    have e := (Submodule.equivMapOfInjective (t.jacobsonMorozovParabolic K).toSubmodule.subtype
      (Submodule.subtype_injective _)
      (t.jacobsonMorozovNilradical K : Submodule K (t.jacobsonMorozovParabolic K))).finrank_eq
    change finrank K (t.jacobsonMorozovNilradical K) = _ at e
    rwa [t.jacobsonMorozovNilradical_toSubmodule_map, hpos,
      t.finrank_iSup_finset_dynkinPiece] at e
  have hneg : ∑ i ∈ Finset.Ico (-(N : ℤ)) 0, finrank K (t.dynkinPiece K i) =
      ∑ i ∈ Finset.Ioc (0 : ℤ) N, finrank K (t.dynkinPiece K i) :=
    Finset.sum_bij (fun i _ ↦ -i) (fun _ h ↦ by simp at h ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun j h ↦ ⟨-j, by simp at h ⊢; omega, by simp⟩) fun i _ ↦
        (t.finrank_dynkinPiece_neg K i).symm
  rw [← finrank_top K L, htop, t.finrank_iSup_finset_dynkinPiece,
    show Finset.Icc (-(N : ℤ)) N = Finset.Ico (-(N : ℤ)) 0 ∪ insert 0 (Finset.Ioc 0 N) by
      ext i; simp; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega),
    Finset.sum_insert (by simp), hneg, heq]; ring

theorem finrank_range_ad_e_add_dynkinPiece_one [CharZero K] [FiniteDimensional K L] :
    finrank K (LinearMap.range (ad K L e)) + finrank K (t.dynkinPiece K 1) =
      2 * finrank K (t.jacobsonMorozovNilradical K) := by
  have h1 := t.finrank_range_ad_e_add_finrank_eigenspace_zero_add_finrank_eigenspace_one (K := K)
  have h2 := t.finrank_eq_finrank_dynkinPiece_zero_add_two_mul_nilradical K
  rw [← Int.cast_zero (R := K), ← Int.cast_one (R := K), ← t.dynkinPiece_def,
    ← t.dynkinPiece_def] at h1; omega

theorem finrank_range_ad_e_eq [CharZero K] [FiniteDimensional K L] :
    finrank K (LinearMap.range (ad K L e)) =
      2 * finrank K (t.jacobsonMorozovNilradical K) - finrank K (t.dynkinPiece K 1) := by
  have := t.finrank_range_ad_e_add_dynkinPiece_one K; omega
end ExplicitK4
end Grading

section SymplecticAndEven
variable {L : Type*} [LieRing L] {h e f : L} (t : IsSl2Triple h e f)

theorem killingForm_eq_zero_of_mem_dynkinPiece {K : Type*} [Field K] [LieAlgebra K L] [CharZero K]
    {i j : ℤ} (hij : i + j ≠ 0) {x y : L} (hx : x ∈ t.dynkinPiece K i)
    (hy : y ∈ t.dynkinPiece K j) : killingForm K L x y = 0 := by
  rw [mem_dynkinPiece_iff] at hx hy
  have hinv := LieModule.traceForm_apply_lie_apply' K L L h x y
  rw [hx, hy, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at hinv
  exact (mul_eq_zero.mp (show ((i + j : ℤ) : K) * killingForm K L x y = 0 by
    push_cast; linear_combination hinv)).resolve_left (Int.cast_ne_zero.mpr hij)

/-- The canonical alternating bilinear form `(x, y) ↦ κ(f, [x, y])` on `𝔤(1)`. -/
noncomputable def dynkinOneSymplecticForm (K : Type*) [Field K] [LieAlgebra K L] :
    LinearMap.BilinForm K (t.dynkinPiece K 1) :=
  LinearMap.mk₂ K (fun x y ↦ killingForm K L f ⁅(x : L), (y : L)⁆)
    (fun _ _ _ ↦ by simp [add_lie, map_add]) (fun _ _ _ ↦ by simp [smul_lie, map_smul])
    (fun _ _ _ ↦ by simp [lie_add, map_add]) (fun _ _ _ ↦ by simp [lie_smul, map_smul])

section ImplicitK1
variable {K : Type*} [Field K] [LieAlgebra K L]
@[simp, grind =] theorem dynkinOneSymplecticForm_apply (x y : t.dynkinPiece K 1) :
    t.dynkinOneSymplecticForm K x y = killingForm K L f ⁅(x : L), (y : L)⁆ := by
  simp only [dynkinOneSymplecticForm, LinearMap.mk₂_apply]

theorem isAlt_dynkinOneSymplecticForm : (t.dynkinOneSymplecticForm K).IsAlt := fun _ ↦ by
  simp [dynkinOneSymplecticForm_apply]

theorem nondegenerate_dynkinOneSymplecticForm [CharZero K] [FiniteDimensional K L]
    [IsKilling K L] : (t.dynkinOneSymplecticForm K).Nondegenerate := by
  have hleft : (t.dynkinOneSymplecticForm K).SeparatingLeft := fun x hx ↦ by_contra fun hx0 ↦ by
    obtain ⟨w, hw, hwx⟩ := (IsKilling.killingForm_nondegenerate
      K L).exists_mem_apply_ne_zero_of_iSup_eq_top neg_neg (t.iSup_dynkinPiece_eq_top K)
      (fun _ _ hij _ hv _ hw ↦ t.killingForm_eq_zero_of_mem_dynkinPiece (by omega) hv hw)
      x.2 (Subtype.coe_ne_coe.mpr hx0)
    have hmapf : (t.dynkinPiece K 1).map (ad K L f) = t.dynkinPiece K (-1) := by
      rw [t.dynkinPiece_def, t.dynkinPiece_def, ad_eq_toEnd, Int.cast_one,
        show ((-1 : ℤ) : K) = (1 : K) - 2 by norm_num]
      exact t.map_toEnd_f_eigenspace (M := L) (μ := (1 : K)) fun n hn ↦
        Nat.cast_ne_zero.mpr (by omega : 1 + n ≠ 0) (by push_cast; linear_combination -hn)
    obtain ⟨y, hy, hyf⟩ := Submodule.mem_map.mp (hmapf ▸ hw)
    have hzero := (dynkinOneSymplecticForm_apply t x ⟨y, hy⟩).symm.trans (hx ⟨y, hy⟩)
    have hcalc : killingForm K L f ⁅(x : L), y⁆ = -killingForm K L w (x : L) := by
      rw [LieModule.traceForm_comm K L L f,
        LieModule.traceForm_apply_lie_apply' K L L (x : L) y f,
        ← lie_skew (x : L) f, map_neg, neg_neg, LieModule.traceForm_comm K L L y,
        LieModule.traceForm_apply_lie_apply' K L L f (x : L) y,
        LieModule.traceForm_comm K L L (x : L), show ⁅f, y⁆ = ad K L f y from rfl, hyf]
    exact hwx (by linear_combination -hzero + hcalc)
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ by
    have hxy := hy x; simp only [dynkinOneSymplecticForm_apply] at hxy ⊢
    rw [← lie_skew (y : L), map_neg, hxy, neg_zero]⟩

theorem even_finrank_dynkinPiece_one [CharZero K] [FiniteDimensional K L] [IsKilling K L] :
    Even (finrank K (t.dynkinPiece K 1)) :=
  (t.isAlt_dynkinOneSymplecticForm (K := K)).even_finrank t.nondegenerate_dynkinOneSymplecticForm

include t in
theorem even_finrank_range_ad_e [CharZero K] [FiniteDimensional K L] [IsKilling K L] :
    Even (finrank K (LinearMap.range (ad K L e))) := by
  have := t.finrank_range_ad_e_add_dynkinPiece_one K
  obtain ⟨m, _⟩ := t.even_finrank_dynkinPiece_one (K := K)
  exact ⟨finrank K (t.jacobsonMorozovNilradical K) - m, by omega⟩
end ImplicitK1

/-- An `sl₂` triple `(h, e, f)` is *even* if `ad h` has no eigenvalue `1` (`𝔤(1) = 0`). -/
def IsEven (_t : IsSl2Triple h e f) : Prop := ∀ x : L, ⁅h, x⁆ = x → x = 0

@[simp, grind =] theorem isEven_iff : t.IsEven ↔ ∀ x : L, ⁅h, x⁆ = x → x = 0 := Iff.rfl

@[simp, grind =] theorem dynkinPiece_one_eq_bot_iff (K : Type*) [Field K] [LieAlgebra K L] :
    t.dynkinPiece K 1 = ⊥ ↔ t.IsEven := by
  simp only [Submodule.eq_bot_iff, mem_dynkinPiece_iff, Int.cast_one, one_smul, isEven_iff]

theorem isEven_iff_dynkinPiece_one_eq_bot (K : Type*) [Field K] [LieAlgebra K L] :
    t.IsEven ↔ t.dynkinPiece K 1 = ⊥ := (t.dynkinPiece_one_eq_bot_iff K).symm

section ImplicitK2
variable {K : Type*} [Field K] [LieAlgebra K L]
theorem isEven_iff_forall_odd [CharZero K] [FiniteDimensional K L] :
    t.IsEven ↔ ∀ i : ℤ, Odd i → t.dynkinPiece K i = ⊥ := by
  refine ⟨fun hev ↦ ?_, fun hodd ↦ (t.isEven_iff_dynkinPiece_one_eq_bot K).mpr (hodd 1 odd_one)⟩
  have hodd_nat (n : ℕ) : t.dynkinPiece K (2 * (n : ℤ) + 1) = ⊥ := by
    induction n with
    | zero => simpa using (t.dynkinPiece_one_eq_bot_iff K).mpr hev
    | succ n ih =>
      rw [show 2 * ((n + 1 : ℕ) : ℤ) + 1 = ((2 * n + 1 : ℕ) + 2 : ℤ) by omega,
        ← t.map_ad_e_dynkinPiece_nat (K := K) (2 * n + 1),
        show t.dynkinPiece K ((2 * n + 1 : ℕ) : ℤ) = ⊥ by simpa [Nat.cast_add, Nat.cast_mul]
          using ih, Submodule.map_bot]
  rintro i ⟨k, rfl⟩; by_cases hk : 0 ≤ k
  · lift k to ℕ using hk; exact hodd_nat k
  · lift -(k + 1) to ℕ using (by omega) with m hm
    have hf := t.finrank_dynkinPiece_neg K (2 * k + 1)
    rw [show -(2 * k + 1) = 2 * (m : ℤ) + 1 by omega, hodd_nat m, finrank_bot] at hf
    exact Submodule.finrank_eq_zero.mp hf.symm

theorem finrank_range_ad_e_eq_two_mul_nilradical_of_isEven [CharZero K] [FiniteDimensional K L]
    (heven : t.IsEven) :
    finrank K (LinearMap.range (ad K L e)) = 2 * finrank K (t.jacobsonMorozovNilradical K) := by
  have h1 := t.finrank_range_ad_e_eq K
  rwa [(t.dynkinPiece_one_eq_bot_iff K).mpr heven, finrank_bot, Nat.sub_zero] at h1
end ImplicitK2
end SymplecticAndEven

section TripleCentralizer
variable {L : Type*} [LieRing L] {h e f : L} (t : IsSl2Triple h e f)

/-- The setCentralizer `𝔷_L(h, e, f) = ker (ad h) ⊓ ker (ad e) ⊓ ker (ad f)` of an `sl₂` triple. -/
def tripleCentralizer (_t : IsSl2Triple h e f) (K : Type*) [Field K] [LieAlgebra K L] :
    LieSubalgebra K L where
  __ := LinearMap.ker (ad K L h) ⊓ LinearMap.ker (ad K L e) ⊓ LinearMap.ker (ad K L f)
  lie_mem' {x y} hx hy := by
    simp only [Submodule.carrier_eq_coe, SetLike.mem_coe, Submodule.mem_inf, LinearMap.mem_ker,
      ad_apply] at hx hy ⊢
    exact ⟨⟨by rw [leibniz_lie, hx.1.1, hy.1.1, lie_zero, zero_lie, add_zero],
      by rw [leibniz_lie, hx.1.2, hy.1.2, lie_zero, zero_lie, add_zero]⟩,
      by rw [leibniz_lie, hx.2, hy.2, lie_zero, zero_lie, add_zero]⟩

theorem tripleCentralizer_toSubmodule (K : Type*) [Field K] [LieAlgebra K L] :
    (t.tripleCentralizer K : Submodule K L) =
      LinearMap.ker (ad K L h) ⊓ LinearMap.ker (ad K L e) ⊓ LinearMap.ker (ad K L f) := by
  rw [tripleCentralizer]

@[simp, grind =] theorem mem_tripleCentralizer_iff {K : Type*} [Field K] [LieAlgebra K L]
    {x : L} : x ∈ t.tripleCentralizer K ↔ ⁅h, x⁆ = 0 ∧ ⁅e, x⁆ = 0 ∧ ⁅f, x⁆ = 0 := by
  simp only [← LieSubalgebra.mem_toSubmodule, tripleCentralizer_toSubmodule, Submodule.mem_inf,
    LinearMap.mem_ker, ad_apply, and_assoc]

section ExplicitK
variable (K : Type*) [Field K] [LieAlgebra K L]
theorem tripleCentralizer_eq_inf [CharZero K] [FiniteDimensional K L] :
    (t.tripleCentralizer K : Submodule K L) = LinearMap.ker (ad K L e) ⊓ t.dynkinPiece K 0 := by
  ext x; simp only [LieSubalgebra.mem_toSubmodule, mem_tripleCentralizer_iff, Submodule.mem_inf,
    LinearMap.mem_ker, ad_apply, mem_dynkinPiece_iff, Int.cast_zero, zero_smul]
  refine ⟨fun ⟨hh, he, _⟩ ↦ ⟨he, hh⟩, fun ⟨he, hh⟩ ↦ ⟨hh, he, ?_⟩⟩
  simpa [LinearMap.mem_ker, toEnd_apply_apply] using
    t.ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f (K := K) (M := L)
      (by simpa [LinearMap.mem_ker, toEnd_apply_apply] using ⟨hh, he⟩)

theorem finrank_dynkinPiece_zero_eq_two_iff [CharZero K] [FiniteDimensional K L] :
    finrank K (t.dynkinPiece K 0) = finrank K (t.dynkinPiece K 2) ↔
      t.tripleCentralizer K = ⊥ := by
  have hdim := t.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two
    (K := K) (M := L) (μ := (0 : K)) fun n hn ↦
      Nat.cast_ne_zero.mpr (by omega : 2 + n ≠ 0) (by push_cast; linear_combination hn)
  rw [zero_add, ← Int.cast_zero (R := K), ← Int.cast_two (R := K), ← ad_eq_toEnd,
    ← t.dynkinPiece_def, ← t.dynkinPiece_def, ← t.tripleCentralizer_eq_inf K] at hdim
  rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.bot_toSubmodule, ← Submodule.finrank_eq_zero]
  omega
end ExplicitK
end TripleCentralizer
end IsSl2Triple

/-! ### 3. Centralizers, Distinguished Nilpotent Elements, and Bala--Carter Reduction -/

namespace LieAlgebra
section CentralizerAndDistinguished

/-- The setCentralizer `Z_L(S) = {x ∈ L | ∀ s ∈ S, ⁅s, x⁆ = 0}` of a subset `S ⊆ L`. -/
def setCentralizer (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (S : Set L) :
    LieSubalgebra R L where
  carrier := {x : L | ∀ s ∈ S, ⁅s, x⁆ = 0}
  zero_mem' _ _ := lie_zero _
  add_mem' hx hy s hs := by rw [lie_add, hx s hs, hy s hs, add_zero]
  smul_mem' _ _ hx s hs := by rw [lie_smul, hx s hs, smul_zero]
  lie_mem' hx hy s hs := by rw [leibniz_lie, hx s hs, hy s hs, lie_zero, zero_lie, add_zero]

@[simp, grind =] theorem mem_setCentralizer_iff {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {S : Set L} {x : L} : x ∈ setCentralizer R S ↔ ∀ s ∈ S, ⁅s, x⁆ = 0 := Iff.rfl

/-- A nilpotent element `e : L` is *distinguished* if every `ad`-semisimple element centralizing
`e` lies in the center of `L`. -/
def IsDistinguishedNilpotent (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] (e : L) :
    Prop :=
  IsNilpotent (ad K L e) ∧ ∀ s : L, ⁅e, s⁆ = 0 → (ad K L s).IsSemisimple → s ∈ center K L

@[simp, grind =] theorem isDistinguishedNilpotent_def (K L : Type*) [CommRing K] [LieRing L]
    [LieAlgebra K L] (e : L) : IsDistinguishedNilpotent K L e ↔ IsNilpotent (ad K L e) ∧
      ∀ s : L, ⁅e, s⁆ = 0 → (ad K L s).IsSemisimple → s ∈ center K L := Iff.rfl
end CentralizerAndDistinguished

section ReductionTheory
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L]

omit [CharZero K] in
private lemma ad_injective_of_isKilling [IsKilling K L] : Function.Injective (ad K L) :=
  fun a b hab ↦ sub_eq_zero.mp <| by
    rw [← LieSubmodule.mem_bot (R := K) (L := L),
      ← IsKilling.ideal_eq_bot_of_isLieAbelian (center K L)]
    exact (LieModule.mem_maxTrivSubmodule K L L _).mpr fun y ↦ by
      simpa [sub_lie, ← lie_skew y, sub_eq_zero] using (LinearMap.congr_fun hab y).symm

omit [CharZero K] in
private lemma lie_eq_zero_of_ad_mem_adjoin_killing [IsKilling K L] {x y z : L}
    (hz : ad K L z ∈ Algebra.adjoin K {ad K L x}) (hxy : ⁅x, y⁆ = 0) : ⁅z, y⁆ = 0 :=
  @TauCeti.LieAlgebra.lie_eq_zero_of_ad_mem_adjoin K L _ _ _
    ⟨by simpa [← ad_eq_toEnd] using ad_injective_of_isKilling⟩ x y z hz hxy

omit [CharZero K] [FiniteDimensional K L] in
private lemma tmul_injective_of_field (A : Type*) [Field A] [Algebra K A] :
    Function.Injective (fun x : L ↦ (1 : A) ⊗ₜ[K] x) := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K A)
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective K A))
  exact fun _ _ hxy ↦ by
    simpa [show π 1 = 1 by simpa using LinearMap.congr_fun hπ 1] using
      congrArg ((TensorProduct.lid K L).comp (TensorProduct.map π LinearMap.id)) hxy

private lemma isSemisimple_baseChange {S : Module.End K L} (hS : S.IsSemisimple)
    (A : Type*) [Field A] [Algebra K A] : Module.End.IsSemisimple (R := A) (S.baseChange A) := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    ((PerfectField.separable_iff_squarefree.mpr hS.minpoly_squarefree).map
      (f := algebraMap K A)).squarefree ?_
  change Polynomial.aeval (Module.End.baseChangeHom K A L S)
    (Polynomial.map (algebraMap K A) (minpoly K S)) = 0
  rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

private lemma exists_jordan_chevalley_ad [IsKilling K L] (x : L) :
    ∃ n s : L, ad K L n ∈ Algebra.adjoin K {ad K L x} ∧
      ad K L s ∈ Algebra.adjoin K {ad K L x} ∧ IsNilpotent (ad K L n) ∧
      (ad K L s).IsSemisimple ∧ ⁅n, s⁆ = 0 ∧ x = n + s := by
  obtain ⟨N, hN, S, hS, hNn, hSs, hxNS⟩ := (ad K L x).exists_isNilpotent_isSemisimple
  have hc : Commute N S := Algebra.commute_of_mem_adjoin_singleton_of_commute hS
    (Algebra.commute_of_mem_adjoin_self hN).symm
  let A := AlgebraicClosure K
  have : IsKilling A (A ⊗[K] L) := (TauCeti.isKilling_baseChange_iff K A L).mpr inferInstance
  obtain ⟨N', S', hN', hS', hNn', hSs', hx'⟩ :=
    LieDerivation.exists_isNilpotent_isSemisimple (LieDerivation.ad A (A ⊗[K] L) ((1 : A) ⊗ₜ x))
  obtain ⟨hNeq, hSeq⟩ := Module.End.isNilpotent_isSemisimple_unique
    (hNn.map (Module.End.baseChangeHom K A L)) (isSemisimple_baseChange hSs A) hNn' hSs'
    (hc.map (Module.End.baseChangeHom K A L)) (Algebra.commute_of_mem_adjoin_singleton_of_commute
      hS' (Algebra.commute_of_mem_adjoin_self hN').symm)
    ((show N.baseChange A + S.baseChange A = (LieDerivation.ad A (A ⊗[K] L) ((1 : A) ⊗ₜ[K] x) :
        Module.End A _) by rw [← LinearMap.baseChange_add, ← hxNS]; ext; simp [ad_eq_toEnd]).trans
      (congrArg LieDerivation.toLinearMap hx'))
  let mkD (F : Module.End K L) (D : LieDerivation A (A ⊗[K] L) (A ⊗[K] L))
      (hFD : F.baseChange A = (D : Module.End A _)) : LieDerivation K L L :=
    LieDerivation.mk F fun u v ↦ tmul_injective_of_field (K := K) (L := L) A <| by
      have hm (w : L) : (D : Module.End A _) ((1 : A) ⊗ₜ[K] w) = (1 : A) ⊗ₜ[K] F w := by
        simpa [LinearMap.baseChange_tmul] using (LinearMap.congr_fun hFD ((1 : A) ⊗ₜ[K] w)).symm
      dsimp only; rw [show (1 : A) ⊗ₜ[K] F ⁅u, v⁆ = (D : Module.End A _)
        ⁅(1 : A) ⊗ₜ[K] u, (1 : A) ⊗ₜ[K] v⁆ by simp [hm], D.leibniz', hm u, hm v]
      simp [LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.tmul_sub]
  obtain ⟨n, hn⟩ := LieDerivation.IsKilling.exists_eq_ad (mkD N N' hNeq)
  obtain ⟨s, hs⟩ := LieDerivation.IsKilling.exists_eq_ad (mkD S S' hSeq)
  have hna : ad K L n = N := by rw [← LieDerivation.coe_ad_apply_eq_ad_apply, hn]
  have hsa : ad K L s = S := by rw [← LieDerivation.coe_ad_apply_eq_ad_apply, hs]
  exact ⟨n, s, hna ▸ hN, hsa ▸ hS, hna ▸ hNn, hsa ▸ hSs, ad_injective_of_isKilling (K := K)
    (LinearMap.ext fun z ↦ by
      simpa [ad_apply, lie_lie, hna, hsa, sub_eq_zero] using LinearMap.congr_fun hc.eq z),
    ad_injective_of_isKilling (K := K) (by rw [map_add, hna, hsa, hxNS])⟩

omit [CharZero K] [FiniteDimensional K L] in
private lemma isCompl_ker_range_of_isSemisimple {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {T : Module.End K W} (hT : T.IsSemisimple) :
    IsCompl (LinearMap.ker T) (LinearMap.range T) := by
  obtain ⟨U, hUi, hUc⟩ := Module.End.isSemisimple_iff.mp hT (LinearMap.ker T)
    fun x hx ↦ by simpa [Submodule.mem_comap, LinearMap.mem_ker] using congrArg T hx
  have hmU : U.map T = U := Submodule.eq_of_le_of_finrank_eq (fun _ ⟨_, hu, h⟩ ↦ h ▸ hUi hu)
    ((LinearMap.range_domRestrict U T).symm ▸ (LinearEquiv.ofInjective _ (LinearMap.ker_eq_bot.mp
      (eq_bot_iff.mpr fun ⟨u, hu⟩ hk ↦ Subtype.ext (Submodule.disjoint_def.mp hUc.disjoint u hk
        hu)))).finrank_eq.symm)
  rwa [show LinearMap.range T = U by rw [LinearMap.range_eq_map, ← hUc.sup_eq_top,
    Submodule.map_sup, show (LinearMap.ker T).map T = ⊥ from eq_bot_iff.mpr fun _ ⟨_, hx, h⟩ ↦
      by simpa [← h] using hx, bot_sup_eq, hmU]]

omit [CharZero K] in
private lemma nondegenerate_killingForm_restrict_finset [IsKilling K L] :
    ∀ t : Finset L, (∀ s ∈ t, (ad K L s).IsSemisimple) → (∀ s ∈ t, ∀ s' ∈ t, ⁅s, s'⁆ = 0) →
      ((killingForm K L).restrict
        (setCentralizer K (t : Set L) : Submodule K L)).Nondegenerate := by
  classical
  have hrefl := (LieModule.traceForm_isSymm K L L).isRefl
  intro t; induction t using Finset.induction with
  | empty =>
    intro _ _; rw [Finset.coe_empty, show (setCentralizer K (∅ : Set L) : Submodule K L) = ⊤ from
      eq_top_iff.mpr fun _ _ ↦ by simp,
      LinearMap.BilinForm.restrict_nondegenerate_iff_disjoint_orthogonal hrefl,
      Submodule.disjoint_def]
    exact fun x _ hxo ↦ (IsKilling.killingForm_nondegenerate K L).1 x fun y ↦ by
      rw [LieModule.traceForm_comm]; exact hxo y trivial
  | insert s t _ ih =>
    intro hss hcomm
    have ih' := ih (fun _ h ↦ hss _ (Finset.mem_insert_of_mem h))
      (fun _ ha _ hb ↦ hcomm _ (Finset.mem_insert_of_mem ha) _ (Finset.mem_insert_of_mem hb))
    let W := setCentralizer K (t : Set L)
    have hWi : (W : Submodule K L) ∈ (ad K L s).invtSubmodule := fun x hx a ha ↦ by
      rw [ad_apply, leibniz_lie, ← lie_skew a s, hcomm s (Finset.mem_insert_self s t) a
        (Finset.mem_insert_of_mem ha), neg_zero, zero_lie, zero_add, hx a ha, lie_zero]
    let T : Module.End K W := (ad K L s).restrict hWi
    have hcompl := isCompl_ker_range_of_isSemisimple
      ((hss s (Finset.mem_insert_self s t)).restrict hWi)
    rw [LinearMap.BilinForm.restrict_nondegenerate_iff_disjoint_orthogonal hrefl,
      Submodule.disjoint_def] at ih' ⊢
    intro w hw hxo
    have hwt : w ∈ W := fun a ha ↦ hw a (Finset.mem_insert_of_mem ha)
    have hsw : ⁅s, w⁆ = 0 := hw s (Finset.mem_insert_self s t)
    refine ih' w hwt (LinearMap.BilinForm.mem_orthogonal_iff.mpr fun u hu ↦ ?_)
    obtain ⟨k, hk, _, ⟨z, rfl⟩, hkr⟩ := Submodule.mem_sup.mp
      (hcompl.sup_eq_top ▸ trivial : (⟨u, hu⟩ : W) ∈ LinearMap.ker T ⊔ LinearMap.range T)
    have hk' : (k : L) ∈ setCentralizer K ((insert s t : Finset L) : Set L) := fun a ha ↦ by
      rcases Finset.mem_insert.mp ha with rfl | hat
      · exact congrArg Subtype.val (LinearMap.mem_ker.mp hk)
      · exact k.2 a hat
    rw [show u = (k : L) + ⁅s, (z : L)⁆ from (congrArg Subtype.val hkr).symm, map_add,
      LinearMap.add_apply, LinearMap.BilinForm.mem_orthogonal_iff.mp hxo (k : L) hk', zero_add,
      LieModule.traceForm_apply_lie_apply' K L L s (z : L) w, hsw, map_zero, neg_zero]

omit [CharZero K] in
theorem nondegenerate_killingForm_restrict_centralizer [IsKilling K L] {S : Set L}
    (hS_ss : ∀ s ∈ S, (ad K L s).IsSemisimple) (hS_comm : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ = 0) :
    ((killingForm K L).restrict (setCentralizer K S : Submodule K L)).Nondegenerate := by
  classical
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent K S
  have : Finite b := hli.finite; let t : Finset L := Set.Finite.toFinset (Set.toFinite b)
  have htm : ∀ x ∈ t, x ∈ S := fun x hx ↦ hbS (by simpa [t] using hx)
  rw [show setCentralizer K S = setCentralizer K (t : Set L) from
    le_antisymm (fun _ hx s hs ↦ hx s (htm s hs)) fun x hx s hs ↦ by
      have hsp : s ∈ Submodule.span K b := hspan ▸ Submodule.subset_span hs
      clear hs; induction hsp using Submodule.span_induction with
      | mem y hy => exact hx y (by simpa [t] using hy)
      | zero => exact zero_lie _ | add _ _ _ _ ha hb => rw [add_lie, ha, hb, add_zero]
      | smul _ _ _ ha => rw [smul_lie, ha, smul_zero]]
  exact nondegenerate_killingForm_restrict_finset t (fun s hs ↦ hS_ss s (htm s hs))
    (fun s hs s' hs' ↦ hS_comm s (htm s hs) s' (htm s' hs'))

private lemma trace_comp_derived_ideal_eq_zero_aux {A : Type*} [Field A] [CharZero A]
    [IsAlgClosed A] {M : Type*} [LieRing M] [LieAlgebra A M] (I : LieIdeal A M) [IsSolvable I]
    {W : Type*} [AddCommGroup W] [Module A W] [LieRingModule M W] [LieModule A M W]
    [FiniteDimensional A W] : ∀ n : ℕ, finrank A W = n → ∀ u : M, ∀ y ∈ ⁅(⊤ : LieIdeal A M), I⁆,
      LinearMap.trace A W (toEnd A M W u ∘ₗ toEnd A M W y) = 0 := by
  intro n; induction n using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    intro hdim u y hy; rcases subsingleton_or_nontrivial W with _ | _
    · simp
    · obtain ⟨χ, _⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable A (↥I) W
      let V₀ : LieSubmodule A M W := LieModule.weightSpaceOfIsLieTower A W χ
      have hV₀ : 0 < finrank A V₀ :=
        let ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := exists_pair_ne ↥(LieModule.weightSpace W χ)
        have : Nontrivial ↥V₀ := ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (Subtype.ext (congrArg _ h))⟩⟩
        Module.finrank_pos
      have hχb (a b : M) (hb : b ∈ I) : χ ⟨⁅a, b⁆, I.lie_mem hb⟩ = 0 := by
        have htr : LinearMap.trace A V₀ (toEnd A M V₀ ⁅a, b⁆) = 0 := by
          rw [show toEnd A M V₀ ⁅a, b⁆ = toEnd A M V₀ a ∘ₗ toEnd A M V₀ b -
            toEnd A M V₀ b ∘ₗ toEnd A M V₀ a from LinearMap.ext fun ⟨w, _⟩ ↦
              Subtype.ext (lie_lie a b w), map_sub]
          exact sub_eq_zero.mpr (LinearMap.trace_mul_comm A _ _)
        rw [show toEnd A M V₀ ⁅a, b⁆ = χ ⟨⁅a, b⁆, I.lie_mem hb⟩ • LinearMap.id from
          LinearMap.ext fun ⟨w, hw⟩ ↦ Subtype.ext
            ((LieModule.mem_weightSpace χ w).mp hw ⟨⁅a, b⁆, I.lie_mem hb⟩),
          map_smul, LinearMap.trace_id, smul_eq_mul] at htr
        exact (mul_eq_zero.mp htr).resolve_right (Nat.cast_ne_zero.mpr hV₀.ne')
      have hy0 (w : W) (hw : w ∈ V₀) : toEnd A M W y w = 0 := by
        have hy' : y ∈ (⁅(⊤ : LieIdeal A M), I⁆ : LieSubmodule A M M) := hy
        rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy'
        clear hy; induction hy' using Submodule.span_induction with
        | mem _ hz => obtain ⟨a, -, b, hb, rfl⟩ := hz; simpa [hχb a b hb] using
            (LieModule.mem_weightSpace χ w).mp hw ⟨⁅a, b⁆, I.lie_mem hb⟩
        | zero => simp | add _ _ _ _ h₁ h₂ => simp [h₁, h₂] | smul _ _ _ hz => simp [hz]
      rw [LinearMap.trace_eq_add_of_exact V₀.toSubmodule.injective_subtype
        (Submodule.mkQ_surjective V₀.toSubmodule) (LinearMap.exact_subtype_mkQ V₀.toSubmodule)
        (show (toEnd A M W u ∘ₗ toEnd A M W y) ∘ₗ V₀.toSubmodule.subtype =
          V₀.toSubmodule.subtype ∘ₗ (0 : Module.End A V₀) by ext ⟨w, hw⟩; simp [hy0 w hw])
        (show V₀.toSubmodule.mkQ ∘ₗ (toEnd A M W u ∘ₗ toEnd A M W y) =
          (toEnd A M (W ⧸ V₀) u ∘ₗ toEnd A M (W ⧸ V₀) y) ∘ₗ V₀.toSubmodule.mkQ by ext _; rfl),
        map_zero, zero_add]
      exact ih (finrank A (W ⧸ V₀)) (by
        have hadd := Submodule.finrank_quotient_add_finrank V₀.toSubmodule
        change finrank A (W ⧸ V₀) + finrank A V₀ = finrank A W at hadd; omega) rfl u y hy

theorem hasCentralRadical_of_nondegenerate_killingForm_restrict (M : LieSubalgebra K L)
    (hnd : ((killingForm K L).restrict (M : Submodule K L)).Nondegenerate) :
    HasCentralRadical K M := by
  refine hasCentralRadical_of_radical_le K M fun y hy ↦
    (LieModule.mem_maxTrivSubmodule _ _ _ _).mpr fun x ↦ Subtype.ext (congrArg Subtype.val
      (hnd.1 ⟨⁅(x : L), (y : L)⁆, M.lie_mem x.2 y.2⟩ fun ⟨z, hz⟩ ↦ ?_))
  let A := AlgebraicClosure K
  let R' : LieIdeal A (A ⊗[K] M) := LieSubmodule.baseChange A (radical K M)
  obtain ⟨k, hk⟩ :=
    ((LieIdeal.solvable_iff_le_radical K M (radical K M)).mpr le_rfl).solvable (R := K)
  have : IsSolvable R' := IsSolvable.mk (R := A) (k := k) (by
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hk ⊢
    change derivedSeriesOfIdeal A (A ⊗[K] M) k (LieSubmodule.baseChange A (radical K M)) = ⊥
    rw [LieAlgebra.derivedSeriesOfIdeal_baseChange, hk, LieSubmodule.baseChange_bot])
  have hm : (1 : A) ⊗ₜ[K] ⁅x, y⁆ ∈ ⁅(⊤ : LieIdeal A (A ⊗[K] M)), R'⁆ := by
    have := LieSubmodule.tmul_mem_baseChange_of_mem (1 : A)
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hy)
    rwa [LieSubmodule.lie_baseChange, LieSubmodule.baseChange_top] at this
  have htr : traceForm A (A ⊗[K] M) (A ⊗[K] L) ((1 : A) ⊗ₜ[K] ⟨z, hz⟩)
      ((1 : A) ⊗ₜ[K] ⁅x, y⁆) = 0 :=
    trace_comp_derived_ideal_eq_zero_aux R' (W := A ⊗[K] L) (finrank A (A ⊗[K] L)) rfl _ _ hm
  have hbc := congrArg (fun B : LinearMap.BilinForm A (A ⊗[K] M) ↦
      B ((1 : A) ⊗ₜ[K] ⟨z, hz⟩) ((1 : A) ⊗ₜ[K] ⁅x, y⁆)) (LieModule.traceForm_baseChange K M L A)
  rwa [htr, LinearMap.BilinForm.baseChange_tmul, one_mul,
    show traceForm K M L ⟨z, hz⟩ ⁅x, y⁆ = killingForm K L ⁅(x : L), (y : L)⁆ z by
      simp [LieModule.traceForm_comm K L L z ⁅(x : L), (y : L)⁆], Algebra.smul_def, mul_one,
    eq_comm, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K A)] at hbc

theorem isCompl_center_derivedSeries_centralizer [IsKilling K L] {S : Set L}
    (hS_ss : ∀ s ∈ S, (ad K L s).IsSemisimple) (hS_comm : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ = 0) :
    IsCompl (center K (setCentralizer K S)) (derivedSeries K (setCentralizer K S) 1) :=
  @TauCeti.isCompl_center_derivedSeries K (setCentralizer K S) _ _ _ _ _
    (hasCentralRadical_of_nondegenerate_killingForm_restrict _
      (nondegenerate_killingForm_restrict_centralizer hS_ss hS_comm))

theorem isKilling_derivedSeries_centralizer [IsKilling K L] {S : Set L}
    (hS_ss : ∀ s ∈ S, (ad K L s).IsSemisimple) (hS_comm : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ = 0) :
    IsKilling K (derivedSeries K (setCentralizer K S) 1) :=
  @TauCeti.isKilling_derivedSeries K (setCentralizer K S) _ _ _ _ _
    (hasCentralRadical_of_nondegenerate_killingForm_restrict _
      (nondegenerate_killingForm_restrict_centralizer hS_ss hS_comm))
end ReductionTheory
end LieAlgebra

namespace IsSl2Triple
section BalaCarterReduction
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

omit [CharZero K] in
private lemma mem_derivedSeries_centralizer {S : LieSubalgebra K L} {a b x : L}
    (ha : a ∈ LieAlgebra.setCentralizer K (S : Set L))
    (hb : b ∈ LieAlgebra.setCentralizer K (S : Set L))
    (hx : x ∈ LieAlgebra.setCentralizer K (S : Set L)) (c : K) (hc : c ≠ 0) (hbr : ⁅a, b⁆ = c • x) :
    (⟨x, hx⟩ : LieAlgebra.setCentralizer K (S : Set L)) ∈
      LieAlgebra.derivedSeries K (LieAlgebra.setCentralizer K (S : Set L)) 1 := by
  let M := LieAlgebra.setCentralizer K (S : Set L)
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]
  have hm := (⁅(⊤ : LieIdeal K M), ⊤⁆ : LieSubmodule K M M).smul_mem c⁻¹
    (show c • (⟨x, hx⟩ : M) ∈ (⁅(⊤ : LieIdeal K M), ⊤⁆ : LieSubmodule K M M) from
      (Subtype.ext hbr : ⁅(⟨a, ha⟩ : M), ⟨b, hb⟩⁆ = c • ⟨x, hx⟩) ▸
        LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hm

variable {h e f : L} (t : IsSl2Triple h e f)

private lemma isNilpotent_ad_of_mem_iSup_dynkinPiece_pos [FiniteDimensional K L] {y : L}
    (hy : y ∈ ⨆ (i : ℤ) (_ : 0 < i), t.dynkinPiece K i) : IsNilpotent (ad K L y) := by
  obtain ⟨N, hN⟩ := t.exists_bound_dynkinPiece_eq_bot K
  let F (m : ℤ) : Submodule K L := ⨆ (i : ℤ) (_ : m ≤ i), t.dynkinPiece K i
  have hpow (k : ℕ) (m : ℤ) : (F m).map (ad K L y ^ k) ≤ F (m + k) := by
    induction k generalizing m with
    | zero => simp [Module.End.one_eq_id]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
      refine (Submodule.map_mono (ih m)).trans ?_; rintro - ⟨z, hz, rfl⟩
      rw [show m + ((k + 1 : ℕ) : ℤ) = 1 + (m + k) by push_cast; ring]
      exact t.lie_mem_iSup_dynkinPiece_ge K (by simpa [F, Int.lt_iff_add_one_le] using hy) hz
  have htop : (⊤ : Submodule K L) ≤ F (-(N : ℤ)) :=
    (t.iSup_dynkinPiece_eq_top K).symm ▸ iSup_le fun i ↦ if hi : -(N : ℤ) ≤ i
      then le_iSup_of_le i (le_iSup_of_le hi le_rfl)
      else (hN i (by rcases abs_cases i with _ | _ <;> omega)).le.trans bot_le
  refine ⟨2 * N + 1, LinearMap.ext fun z ↦ ?_⟩
  have hz := hpow (2 * N + 1) (-(N : ℤ)) ⟨z, htop Submodule.mem_top, rfl⟩
  rwa [show -(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 by push_cast; ring,
    show F ((N : ℤ) + 1) = ⊥ from eq_bot_iff.mpr (iSup₂_le fun i _ ↦
      (hN i (by rcases abs_cases i with _ | _ <;> omega)).le), Submodule.mem_bot] at hz

theorem nondegenerate_killingForm_restrict_tripleCentralizer [FiniteDimensional K L]
    [IsKilling K L] :
    ((killingForm K L).restrict (t.tripleCentralizer K : Submodule K L)).Nondegenerate := by
  let V : Submodule K L := (t.dynkinPiece K (-2)).map (ad K L e)
  have hde : Disjoint (LinearMap.ker (ad K L e)) (t.dynkinPiece K (-2)) := by
    rw [t.dynkinPiece_def, ad_eq_toEnd]
    exact t.disjoint_ker_toEnd_e_eigenspace fun n ↦ by exact_mod_cast (by omega : n + 2 ≠ 0)
  have hfinV : finrank K V = finrank K (t.dynkinPiece K 2) := by
    rw [show V = ((ad K L e).domRestrict (t.dynkinPiece K (-2))).range from
        (LinearMap.range_domRestrict _ _).symm, ← (LinearEquiv.ofInjective _ (by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_domRestrict, eq_bot_iff]
      exact fun ⟨x, hx⟩ hk ↦ Subtype.ext (Submodule.disjoint_def.mp hde x hk hx))).finrank_eq,
      t.finrank_dynkinPiece_neg K 2]
  have hdisj : Disjoint (t.tripleCentralizer K : Submodule K L) V :=
    Submodule.disjoint_def.mpr fun x hx ⟨z, _, hzx⟩ ↦ Submodule.disjoint_def.mp
      (t.isCompl_range_ad_e_ker_ad_f (K := K)).disjoint x ⟨z, hzx⟩
      (by simpa [LinearMap.mem_ker, ad_apply] using ((mem_tripleCentralizer_iff t).mp hx).2.2)
  have hsup : (t.tripleCentralizer K : Submodule K L) ⊔ V = t.dynkinPiece K 0 := by
    have hdim := t.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two
      (K := K) (M := L) (μ := (0 : K)) fun n hn ↦
        Nat.cast_ne_zero.mpr (by omega : 2 + n ≠ 0) (by push_cast; linear_combination hn)
    rw [zero_add, ← Int.cast_zero (R := K), ← Int.cast_two (R := K), ← ad_eq_toEnd,
      ← t.dynkinPiece_def, ← t.dynkinPiece_def, ← t.tripleCentralizer_eq_inf K, ← hfinV] at hdim
    refine Submodule.eq_of_le_of_finrank_eq (sup_le (t.tripleCentralizer_eq_inf K ▸ inf_le_right)
      (by rintro - ⟨z, hz, rfl⟩; simpa using t.lie_mem_dynkinPiece (t.e_mem_dynkinPiece K) hz)) ?_
    have h := Submodule.finrank_sup_add_finrank_inf_eq (t.tripleCentralizer K : Submodule K L) V
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h; exact h.trans hdim
  rw [LinearMap.BilinForm.restrict_nondegenerate_iff_disjoint_orthogonal
    (LieModule.traceForm_isSymm K L L).isRefl, Submodule.disjoint_def]
  intro x hx hxo; have hxz : x ∈ t.dynkinPiece K 0 := (t.tripleCentralizer_eq_inf K ▸ hx).2
  refine (IsKilling.killingForm_nondegenerate K L).1 x fun w ↦
    Submodule.iSup_induction (p := fun i : ℤ ↦ t.dynkinPiece K i)
      (motive := fun w ↦ killingForm K L x w = 0) (by rw [t.iSup_dynkinPiece_eq_top K]; trivial)
      (fun i w hwi ↦ ?_) (map_zero _) (fun a b ha hb ↦ by rw [map_add, ha, hb, add_zero])
  rcases eq_or_ne i 0 with rfl | hi
  · obtain ⟨u, hu, -, ⟨z, _, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ hwi)
    rw [map_add, LieModule.traceForm_comm K L L x u, LinearMap.BilinForm.mem_orthogonal_iff.mp
        hxo u hu, ad_apply, LieModule.traceForm_comm K L L x ⁅e, z⁆,
      LieModule.traceForm_apply_lie_apply' K L L e z x, ((mem_tripleCentralizer_iff t).mp hx).2.1,
      map_zero, neg_zero, add_zero]
  · exact t.killingForm_eq_zero_of_mem_dynkinPiece (by omega) hxz hwi

private lemma tripleCentralizer_eq_bot_of_forall_isNilpotent [FiniteDimensional K L]
    [IsKilling K L] (hnil : ∀ x ∈ t.tripleCentralizer K, IsNilpotent (ad K L x)) :
    t.tripleCentralizer K = ⊥ := by
  let Z := t.tripleCentralizer K
  have : LieRing.IsNilpotent Z := (LieAlgebra.isNilpotent_iff_forall (R := K) (L := Z)).mpr
    fun ⟨x, hx⟩ ↦ Module.End.isNilpotent.restrict (fun _ hy ↦ Z.lie_mem hx hy) (hnil x hx)
  obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_of_isNilpotent Z).solvable (R := K)
  have htc : (⊤ : LieIdeal K Z) ≤ center K Z := ((LieIdeal.solvable_iff_le_radical K Z ⊤).mp
    (LieAlgebra.IsSolvable.mk (R := K) (k := k) (by rwa [LieIdeal.derivedSeries_eq_bot_iff,
      ← LieAlgebra.derivedSeries_def]))).trans
    (LieAlgebra.hasCentralRadical_of_nondegenerate_killingForm_restrict
      Z t.nondegenerate_killingForm_restrict_tripleCentralizer).radical_eq_center.le
  rw [eq_bot_iff]; intro x hx; rw [LieSubalgebra.mem_bot]
  refine Subtype.ext_iff.mp (t.nondegenerate_killingForm_restrict_tripleCentralizer.1 ⟨x, hx⟩
    fun ⟨y, hy⟩ ↦ TauCeti.killingForm_eq_zero_of_isNilpotent_ad_of_lie_eq_zero (hnil x hx) (by
      have hyx := (LieModule.mem_maxTrivSubmodule K Z Z ⟨x, hx⟩).mp (htc trivial) ⟨y, hy⟩
      change ⁅x, y⁆ = 0; rw [← lie_skew x y]; exact neg_eq_zero.mpr (congrArg Subtype.val hyx)))

theorem isDistinguishedNilpotent_iff_tripleCentralizer_eq_bot [FiniteDimensional K L]
    [IsKilling K L] : LieAlgebra.IsDistinguishedNilpotent K L e ↔ t.tripleCentralizer K = ⊥ := by
  refine ⟨fun hd ↦ t.tripleCentralizer_eq_bot_of_forall_isNilpotent fun x hx ↦ ?_,
    fun ht ↦ ⟨by simpa [ad_eq_toEnd] using t.isNilpotent_toEnd_e (K := K) (M := L),
      fun s hse hs_ss ↦ ?_⟩⟩
  · obtain ⟨n, s, _, hsm, hnn, hss, _, hsum⟩ := LieAlgebra.exists_jordan_chevalley_ad (K := K) x
    have hsc := hd.2 s (by rw [← lie_skew, LieAlgebra.lie_eq_zero_of_ad_mem_adjoin_killing hsm (by
      rw [← lie_skew, ((mem_tripleCentralizer_iff t).mp hx).2.1, neg_zero]), neg_zero]) hss
    rw [IsKilling.ideal_eq_bot_of_isLieAbelian (center K L), LieSubmodule.mem_bot] at hsc
    simpa [hsum, hsc] using hnn
  · have hker := t.ker_toEnd_e_eq_sup (K := K) (M := L); simp_rw [← ad_eq_toEnd] at hker
    have hsk : s ∈ LinearMap.ker (ad K L e) := by rw [LinearMap.mem_ker, ad_apply, hse]
    rw [show LinearMap.ker (ad K L e) = (t.tripleCentralizer K : Submodule K L) ⊔
        (LinearMap.ker (ad K L e) ⊓ ⨆ n : ℕ, t.dynkinPiece K ((n + 1 : ℕ) : ℤ)) by
      nth_rw 1 [hker]; rw [t.tripleCentralizer_toSubmodule K,
        show (⨆ n : ℕ, (ad K L h).eigenspace ((n + 1 : ℕ) : K)) =
          ⨆ n : ℕ, t.dynkinPiece K ((n + 1 : ℕ) : ℤ) from
          iSup_congr fun n ↦ by rw [t.dynkinPiece_def, Int.cast_natCast]],
      ht, LieSubalgebra.bot_toSubmodule, bot_sup_eq] at hsk
    have had0 := Module.End.eq_zero_of_isNilpotent_isSemisimple
      (t.isNilpotent_ad_of_mem_iSup_dynkinPiece_pos (IsConcreteLE.le_iff.mp (iSup_le
        fun n : ℕ ↦ le_iSup₂ (f := fun i (_ : 0 < i) ↦ t.dynkinPiece K i)
          ((n + 1 : ℕ) : ℤ) (by omega)) hsk.2)) hs_ss
    exact (LieModule.mem_maxTrivSubmodule K L L s).mpr fun y ↦ by
      rw [← lie_skew, show ⁅s, y⁆ = ad K L s y from rfl, had0, LinearMap.zero_apply, neg_zero]

theorem exists_maximal_toral_tripleCentralizer [FiniteDimensional K L] :
    ∃ S : LieSubalgebra K L, S ≤ t.tripleCentralizer K ∧
      (∀ s ∈ S, (ad K L s).IsSemisimple) ∧ IsLieAbelian S ∧
      ∀ s ∈ t.tripleCentralizer K, (∀ x ∈ S, ⁅x, s⁆ = 0) → (ad K L s).IsSemisimple → s ∈ S := by
  classical
  let P (S : LieSubalgebra K L) :=
    S ≤ t.tripleCentralizer K ∧ (∀ s ∈ S, (ad K L s).IsSemisimple) ∧ IsLieAbelian S
  obtain ⟨S, hPS, hSm⟩ := Nat.findGreatest_spec
    (P := fun k ↦ ∃ S : LieSubalgebra K L, P S ∧ finrank K S = k) (Nat.zero_le (finrank K L))
    ⟨⊥, ⟨bot_le, fun s hs ↦ by
      rw [(LieSubalgebra.mem_bot _).mp hs, map_zero]; exact Module.End.isSemisimple_zero,
      ⟨fun ⟨x, hx⟩ _ ↦ Subtype.ext (by
        change ⁅x, _⁆ = 0; rw [(LieSubalgebra.mem_bot _).mp hx, zero_lie])⟩⟩, finrank_bot K L⟩
  refine ⟨S, hPS.1, hPS.2.1, hPS.2.2, fun s hs hc hss ↦ by_contra fun hsn ↦ ?_⟩
  let C : Submodule K L := Submodule.span K {s} ⊔ (S : Submodule K L)
  have hC {u} (hu : u ∈ C) : ∃ (a : K) (x : L), x ∈ S ∧ u = a • s + x := by
    obtain ⟨_, hy, x, hx, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy; exact ⟨a, x, hx, rfl⟩
  have hCl {u v : L} (hu : u ∈ C) (hv : v ∈ C) : ⁅u, v⁆ = 0 := by
    obtain ⟨a, x, hx, rfl⟩ := hC hu; obtain ⟨b, y, hy, rfl⟩ := hC hv
    have hxy : ⁅x, y⁆ = 0 :=
      congrArg Subtype.val (@LieModule.IsTrivial.trivial _ _ _ _ hPS.2.2 ⟨x, hx⟩ ⟨y, hy⟩)
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, hc x hx,
      show ⁅s, y⁆ = 0 by rw [← lie_skew, hc y hy, neg_zero], hxy, add_zero]
  let S' : LieSubalgebra K L :=
    { __ := C, lie_mem' := fun hu hv ↦ by rw [hCl hu hv]; exact C.zero_mem }
  have hPS' : P S' := ⟨fun u hu ↦ let ⟨a, x, hx, he⟩ := hC hu
      he ▸ (t.tripleCentralizer K).add_mem ((t.tripleCentralizer K).smul_mem a hs) (hPS.1 hx),
    fun u hu ↦ by
      obtain ⟨a, x, hx, rfl⟩ := hC hu; rw [map_add, map_smul]
      refine Module.End.IsSemisimple.add_of_commute ?_
        (Module.End.IsSemisimple_smul a hss) (hPS.2.1 x hx)
      rw [Commute, SemiconjBy, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1; ext z
      simp only [mul_apply_eq_comp, ad_apply]
      rw [← sub_eq_zero, ← lie_lie, show ⁅s, x⁆ = 0 by rw [← lie_skew, hc x hx, neg_zero],
        zero_lie], ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext (hCl hu hv)⟩⟩
  exact absurd (hSm ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
    (le_sup_right : (S : Submodule K L) ≤ C) fun h ↦ hsn <|
      (LieSubalgebra.mem_toSubmodule S).mp (h ▸ Submodule.mem_sup_left
        (Submodule.subset_span (Set.mem_singleton s)))))
    (not_lt.mpr (Nat.le_findGreatest (Submodule.finrank_le (S' : Submodule K L)) ⟨S', hPS', rfl⟩))

omit [CharZero K] in
theorem h_mem_centralizer {S : LieSubalgebra K L} (hS : S ≤ t.tripleCentralizer K) :
    h ∈ LieAlgebra.setCentralizer K (S : Set L) :=
  fun _ hs ↦ by rw [← lie_skew, ((mem_tripleCentralizer_iff t).mp (hS hs)).1, neg_zero]

omit [CharZero K] in
theorem e_mem_centralizer {S : LieSubalgebra K L} (hS : S ≤ t.tripleCentralizer K) :
    e ∈ LieAlgebra.setCentralizer K (S : Set L) :=
  fun _ hs ↦ by rw [← lie_skew, ((mem_tripleCentralizer_iff t).mp (hS hs)).2.1, neg_zero]

omit [CharZero K] in
theorem f_mem_centralizer {S : LieSubalgebra K L} (hS : S ≤ t.tripleCentralizer K) :
    f ∈ LieAlgebra.setCentralizer K (S : Set L) :=
  fun _ hs ↦ by rw [← lie_skew, ((mem_tripleCentralizer_iff t).mp (hS hs)).2.2, neg_zero]

omit [CharZero K] in
theorem h_mem_derivedSeries_centralizer {S : LieSubalgebra K L} (hS : S ≤ t.tripleCentralizer K) :
    (⟨h, t.h_mem_centralizer hS⟩ : LieAlgebra.setCentralizer K (S : Set L)) ∈
      LieAlgebra.derivedSeries K (LieAlgebra.setCentralizer K (S : Set L)) 1 :=
  mem_derivedSeries_centralizer (t.e_mem_centralizer hS) (t.f_mem_centralizer hS)
    (t.h_mem_centralizer hS) 1 one_ne_zero (by simpa using t.lie_e_f)

theorem e_mem_derivedSeries_centralizer {S : LieSubalgebra K L} (hS : S ≤ t.tripleCentralizer K) :
    (⟨e, t.e_mem_centralizer hS⟩ : LieAlgebra.setCentralizer K (S : Set L)) ∈
      LieAlgebra.derivedSeries K (LieAlgebra.setCentralizer K (S : Set L)) 1 :=
  mem_derivedSeries_centralizer (t.h_mem_centralizer hS) (t.e_mem_centralizer hS)
    (t.e_mem_centralizer hS) 2 two_ne_zero (by simpa [two_smul] using t.lie_h_e_nsmul)

theorem f_mem_derivedSeries_centralizer {S : LieSubalgebra K L} (hS : S ≤ t.tripleCentralizer K) :
    (⟨f, t.f_mem_centralizer hS⟩ : LieAlgebra.setCentralizer K (S : Set L)) ∈
      LieAlgebra.derivedSeries K (LieAlgebra.setCentralizer K (S : Set L)) 1 :=
  mem_derivedSeries_centralizer (t.h_mem_centralizer hS) (t.f_mem_centralizer hS)
    (t.f_mem_centralizer hS) (-2) (neg_ne_zero.mpr two_ne_zero)
    (by simpa [two_smul, neg_smul] using t.lie_h_f_nsmul)

/-- Restricts an `sl₂` triple to the derived ideal of `Z_L(S)` for `S ≤ 𝔷_L(h, e, f)`. -/
theorem isSl2Triple_derivedSeries_centralizer {S : LieSubalgebra K L}
    (hS : S ≤ t.tripleCentralizer K) :
    IsSl2Triple (⟨⟨h, t.h_mem_centralizer hS⟩, t.h_mem_derivedSeries_centralizer hS⟩ :
        LieAlgebra.derivedSeries K (LieAlgebra.setCentralizer K (S : Set L)) 1)
      ⟨⟨e, t.e_mem_centralizer hS⟩, t.e_mem_derivedSeries_centralizer hS⟩
      ⟨⟨f, t.f_mem_centralizer hS⟩, t.f_mem_derivedSeries_centralizer hS⟩ where
  h_ne_zero h0 :=
    t.h_ne_zero (congrArg (fun x : LieAlgebra.derivedSeries K _ 1 ↦ ((x : _) : L)) h0)
  lie_e_f := Subtype.ext (Subtype.ext t.lie_e_f)
  lie_h_e_nsmul := Subtype.ext (Subtype.ext t.lie_h_e_nsmul)
  lie_h_f_nsmul := Subtype.ext (Subtype.ext t.lie_h_f_nsmul)

theorem isDistinguishedNilpotent_derivedSeries_centralizer [FiniteDimensional K L] [IsKilling K L]
    {S : LieSubalgebra K L} (hS_le : S ≤ t.tripleCentralizer K)
    (hS_ss : ∀ s ∈ S, (ad K L s).IsSemisimple) (hS_ab : IsLieAbelian S)
    (hS_max : ∀ s ∈ t.tripleCentralizer K, (∀ x ∈ S, ⁅x, s⁆ = 0) →
      (ad K L s).IsSemisimple → s ∈ S) :
    LieAlgebra.IsDistinguishedNilpotent K
      (LieAlgebra.derivedSeries K (LieAlgebra.setCentralizer K (S : Set L)) 1)
      ⟨⟨e, t.e_mem_centralizer hS_le⟩, t.e_mem_derivedSeries_centralizer hS_le⟩ := by
  let M := LieAlgebra.setCentralizer K (S : Set L); let D := LieAlgebra.derivedSeries K M 1
  let _ : IsKilling K D := LieAlgebra.isKilling_derivedSeries_centralizer hS_ss fun x hx y hy ↦
    congrArg Subtype.val (@LieModule.IsTrivial.trivial _ _ _ _ hS_ab ⟨x, hx⟩ ⟨y, hy⟩)
  let tD := t.isSl2Triple_derivedSeries_centralizer hS_le
  rw [tD.isDistinguishedNilpotent_iff_tripleCentralizer_eq_bot]
  refine tD.tripleCentralizer_eq_bot_of_forall_isNilpotent fun w hw ↦ ?_
  obtain ⟨n, s, _, hsm, hnn, hss, _, hsum⟩ :=
    LieAlgebra.exists_jordan_chevalley_ad (K := K) ((w : M) : L)
  have hk (z : L) (hz : ⁅z, ((w : M) : L)⁆ = 0) : ⁅z, s⁆ = 0 := by
    rw [← lie_skew, LieAlgebra.lie_eq_zero_of_ad_mem_adjoin_killing hsm
      (by rw [← lie_skew, hz, neg_zero]), neg_zero]
  have hsS : ∀ x ∈ S, ⁅x, s⁆ = 0 := fun x hx ↦
    hk x ((LieAlgebra.mem_setCentralizer_iff.mp (w : M).2) x hx)
  have hnM : n ∈ M :=
    (show n = ((w : M) : L) - s from eq_sub_of_add_eq hsum.symm) ▸ M.sub_mem (w : M).2 hsS
  have htc := (mem_tripleCentralizer_iff tD).mp hw
  have hs_tc : s ∈ t.tripleCentralizer K := (mem_tripleCentralizer_iff t).mpr
    ⟨hk h (congrArg (fun u : D ↦ ((u : M) : L)) htc.1),
      hk e (congrArg (fun u : D ↦ ((u : M) : L)) htc.2.1),
      hk f (congrArg (fun u : D ↦ ((u : M) : L)) htc.2.2)⟩
  have hadM : ad K M (w : M) = ad K M ⟨n, hnM⟩ := by
    ext m; have hads : ⁅(⟨s, hsS⟩ : M), m⁆ = 0 := Subtype.ext <|
      (LieAlgebra.mem_setCentralizer_iff.mp m.2) s (hS_max s hs_tc hsS hss)
    rw [ad_apply, (Subtype.ext hsum : (w : M) = ⟨n, hnM⟩ + ⟨s, hsS⟩), add_lie, hads, add_zero,
      ad_apply]
  have hm : Set.MapsTo (ad K L n) (M : Set L) (M : Set L) := fun _ hu ↦ M.lie_mem hnM hu
  have hmD : Set.MapsTo (ad K M (w : M)) (D : Set M) (D : Set M) := fun _ hu ↦ D.lie_mem hu
  rw [show ad K D w = (ad K M (w : M)).restrict hmD from by ext ⟨_, _⟩; rfl]
  refine Module.End.isNilpotent.restrict hmD ?_
  rw [hadM, show ad K M ⟨n, hnM⟩ = (ad K L n).restrict hm from by ext ⟨_, _⟩; rfl]
  exact Module.End.isNilpotent.restrict hm hnn
end BalaCarterReduction
end IsSl2Triple

/-! ### 3C. Standard Levi, Standard Parabolic, and Weighted Dynkin Diagrams -/

namespace LieAlgebra
section StandardParabolic
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (IsKilling.rootSystem H).Base)

private lemma sum_nsmul_mem_leviSpan_left (J : Set b.support) {f g : H.root → ℕ}
    (hsum : ∑ j ∈ b.support, (f j + g j) • (IsKilling.rootSystem H).root j ∈
      Submodule.span ℤ ((IsKilling.rootSystem H).root '' (Subtype.val '' J))) :
    ∑ j ∈ b.support, f j • (IsKilling.rootSystem H).root j ∈
      Submodule.span ℤ ((IsKilling.rootSystem H).root '' (Subtype.val '' J)) := by
  classical
  let P := IsKilling.rootSystem H
  have hspanK : ∑ s ∈ b.support, ((f s + g s : ℕ) : K) • P.root s ∈
      Submodule.span K ((fun t : b.support ↦ P.root t.1) '' J) := by
    rw [show (fun t : b.support ↦ P.root t.1) '' J = P.root '' (Subtype.val '' J) by
      ext; simp [Subtype.exists]]
    simpa only [Nat.cast_smul_eq_nsmul] using (Submodule.restrictScalars_mem ℤ
      (Submodule.span K (P.root '' (Subtype.val '' J))) _).mp
      ((Submodule.span_le (p := (Submodule.span K
        (P.root '' (Subtype.val '' J))).restrictScalars ℤ)).mpr
        (fun _ h ↦ Submodule.subset_span h) hsum)
  obtain ⟨l, hl_supp, hl_eq⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp hspanK
  have hlin := b.linearIndepOn_root (hl_eq.trans
    (show ∑ s ∈ b.support, ((f s + g s : ℕ) : K) • P.root s = Finsupp.linearCombination K
        (fun t : b.support ↦ P.root t.1) ((Finsupp.linearEquivFunOnFinite K K b.support).symm
          fun t ↦ ((f t.1 + g t.1 : ℕ) : K)) by
      rw [Finsupp.linearCombination_eq_fintype_linearCombination_apply,
        Fintype.linearCombination_apply,
        ← b.support.sum_coe_sort fun t ↦ ((f t + g t : ℕ) : K) • P.root t]))
  refine Submodule.sum_mem _ fun j hj ↦ if hfj : f j = 0 then by simp [hfj] else by
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    refine zsmul_mem (Submodule.subset_span ?_) (f j : ℤ)
    exact Set.mem_image_of_mem P.root ⟨⟨j, hj⟩, hl_supp <| Finsupp.mem_support_iff.mpr <|
      ne_of_eq_of_ne (congrArg (fun u : b.support →₀ K ↦ u ⟨j, hj⟩) hlin)
        (by simpa [Finsupp.linearEquivFunOnFinite] using
          (Nat.cast_ne_zero.mpr (by omega : f j + g j ≠ 0))), rfl⟩

private lemma lie_rootSpaceSpan_le {U V : Set H.root} {M : Submodule K L}
    (h0 : ∀ α ∈ U, ∀ β ∈ V, (IsKilling.rootSystem H).root α +
      (IsKilling.rootSystem H).root β = 0 → (H : Submodule K L) ≤ M)
    (h1 : ∀ α ∈ U, ∀ β ∈ V, ∀ γ : H.root, (IsKilling.rootSystem H).root γ =
        (IsKilling.rootSystem H).root α + (IsKilling.rootSystem H).root β →
      (rootSpace H ((γ : Weight K H L) : H → K) : Submodule K L) ≤ M)
    {a b' : L} (ha : a ∈ TauCeti.rootSpaceSpan H U) (hb : b' ∈ TauCeti.rootSpaceSpan H V) :
    ⁅a, b'⁆ ∈ M := by
  rw [TauCeti.rootSpaceSpan_eq_iSup] at ha hb
  refine LieSubmodule.iSup_induction (motive := fun u ↦ ⁅u, b'⁆ ∈ M) _ ha (fun α u hu ↦ ?_)
    (by simp) fun _ _ h₁ h₂ ↦ by rw [add_lie]; exact M.add_mem h₁ h₂
  refine LieSubmodule.iSup_induction (motive := fun v ↦ ⁅u, v⁆ ∈ M) _ hb (fun β v hv ↦ ?_)
    (by simp) fun _ _ h₁ h₂ ↦ by rw [lie_add]; exact M.add_mem h₁ h₂
  have huv : ⁅u, v⁆ ∈ rootSpace H ((α.1 : H → K) + (β.1 : H → K)) :=
    LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hu hv
  rcases eq_or_ne (rootSpace H ((α.1 : H → K) + (β.1 : H → K))) ⊥ with hbot | hne
  · rw [hbot, LieSubmodule.mem_bot] at huv; rw [huv]; exact M.zero_mem
  · by_cases hz : (α.1 : H → K) + (β.1 : H → K) = 0
    · rw [hz, LieAlgebra.rootSpace_zero_eq] at huv
      exact h0 α.1 α.2 β.1 β.2 (by ext x; simpa [Weight.toLinear_apply] using congrFun hz x) huv
    · let γ : H.root := ⟨⟨_, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
        hz (by ext x; exact congrFun h x)⟩⟩
      exact h1 α.1 α.2 β.1 β.2 γ (by ext x; simp [Weight.toLinear_apply, γ]) huv

/-- The standard Levi subalgebra `𝔩_J = H ⊕ ⨁_{α ∈ Φ_J} L_α` attached to `J ⊆ Δ`. -/
noncomputable def standardLeviSubalgebra (J : Set b.support) : LieSubalgebra K L where
  __ := (H : Submodule K L) ⊔ (TauCeti.rootSpaceSpan H
    ((IsKilling.rootSystem H).leviSet (Subtype.val '' J)) : Submodule K L)
  lie_mem' {x y} hx hy := by
    let P := IsKilling.rootSystem H; let Ψ := P.leviSet (Subtype.val '' J)
    let M : Submodule K L := (H : Submodule K L) ⊔ (TauCeti.rootSpaceSpan H Ψ : Submodule K L)
    obtain ⟨u, hu, m, hm, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨v, hv, n, hn, rfl⟩ := Submodule.mem_sup.mp hy; rw [add_lie, lie_add, lie_add]
    exact M.add_mem (M.add_mem (Submodule.mem_sup_left (H.lie_mem hu hv))
      (Submodule.mem_sup_right (LieSubmodule.lie_mem _ (x := (⟨u, hu⟩ : H)) hn)))
      (M.add_mem (by rw [← lie_skew]; exact M.neg_mem (Submodule.mem_sup_right
        (LieSubmodule.lie_mem _ (x := (⟨v, hv⟩ : H)) hm))) (lie_rootSpaceSpan_le H
        (fun _ _ _ _ _ ↦ le_sup_left) (fun _ hα _ hβ _ hγ ↦ le_sup_of_le_right <|
          (LieSubmodule.toSubmodule_le_toSubmodule _ _).mpr <|
            TauCeti.rootSpace_le_rootSpaceSpan <| (RootPairing.mem_leviSet_iff P).mpr <|
              hγ ▸ Submodule.add_mem _ ((RootPairing.mem_leviSet_iff P).mp hα)
                ((RootPairing.mem_leviSet_iff P).mp hβ)) hm hn))

theorem standardLeviSubalgebra_toSubmodule (J : Set b.support) :
    (standardLeviSubalgebra H b J : Submodule K L) = (H : Submodule K L) ⊔
      (TauCeti.rootSpaceSpan H ((IsKilling.rootSystem H).leviSet (Subtype.val '' J)) :
        Submodule K L) := SetLike.ext fun _ ↦ Iff.rfl

@[simp, grind =] theorem mem_standardLeviSubalgebra_iff (J : Set b.support) (x : L) :
    x ∈ standardLeviSubalgebra H b J ↔ x ∈ (H : Submodule K L) ⊔
      (TauCeti.rootSpaceSpan H ((IsKilling.rootSystem H).leviSet (Subtype.val '' J)) :
        Submodule K L) := Iff.rfl

theorem le_standardLeviSubalgebra (J : Set b.support) : H ≤ standardLeviSubalgebra H b J :=
  fun _ hx ↦ Submodule.mem_sup_left hx

private lemma isSpecialClosedRootSet_posRoots_diff_leviSet (J : Set b.support) :
    TauCeti.IsSpecialClosedRootSet H (TauCeti.posRoots (IsKilling.rootSystem H) b \
      (IsKilling.rootSystem H).leviSet (Subtype.val '' J)) where
  add_mem α hα β hβ k hk := ⟨TauCeti.add_mem_posRoots _ b hα.1 hβ.1 hk, fun hkl ↦ hα.2 <| by
    obtain ⟨f, _, hf⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots _ b hα.1
    obtain ⟨g, _, hg⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots _ b hβ.1
    rw [RootPairing.mem_leviSet_iff (IsKilling.rootSystem H), hf]
    exact sum_nsmul_mem_leviSpan_left H b J (by
      rw [show ∑ j ∈ b.support, (f j + g j) • (IsKilling.rootSystem H).root j =
        (IsKilling.rootSystem H).root k by simp [hk, hf, hg, Finset.sum_add_distrib, add_nsmul]]
      exact (RootPairing.mem_leviSet_iff (IsKilling.rootSystem H)).mp hkl)⟩
  reflectionPerm_self_notMem α hα hmem :=
    TauCeti.reflectionPerm_self_notMem_posRoots _ b hα.1 hmem.1

/-- The nilradical `𝔲_J = ⨁_{α ∈ Φ⁺ \ Φ_J} L_α` of the standard parabolic subalgebra for `J`. -/
noncomputable def standardParabolicNilradical (J : Set b.support) : LieSubalgebra K L :=
  TauCeti.rootSpaceSubalgebra H _ (isSpecialClosedRootSet_posRoots_diff_leviSet H b J)

theorem standardParabolicNilradical_toSubmodule (J : Set b.support) :
    (standardParabolicNilradical H b J : Submodule K L) =
      (TauCeti.rootSpaceSpan H (TauCeti.posRoots (IsKilling.rootSystem H) b \
        (IsKilling.rootSystem H).leviSet (Subtype.val '' J)) : Submodule K L) :=
  TauCeti.rootSpaceSubalgebra_toSubmodule _

@[simp, grind =] theorem mem_standardParabolicNilradical_iff (J : Set b.support) (x : L) :
    x ∈ standardParabolicNilradical H b J ↔
      x ∈ TauCeti.rootSpaceSpan H (TauCeti.posRoots (IsKilling.rootSystem H) b \
        (IsKilling.rootSystem H).leviSet (Subtype.val '' J)) :=
  TauCeti.mem_rootSpaceSubalgebra _ x

private lemma lie_mem_standardParabolicNilradical_of_mem_standardLevi (J : Set b.support)
    {x y : L} (hx : x ∈ standardLeviSubalgebra H b J)
    (hy : y ∈ standardParabolicNilradical H b J) :
    ⁅x, y⁆ ∈ standardParabolicNilradical H b J := by
  let P := IsKilling.rootSystem H; let Ψ := P.leviSet (Subtype.val '' J)
  let U := TauCeti.posRoots P b \ Ψ; rw [mem_standardParabolicNilradical_iff] at hy ⊢
  obtain ⟨u, hu, m, hm, rfl⟩ := Submodule.mem_sup.mp hx; rw [add_lie]
  refine (TauCeti.rootSpaceSpan H U).add_mem (LieSubmodule.lie_mem _ (x := (⟨u, hu⟩ : H)) hy)
    (lie_rootSpaceSpan_le H (U := Ψ) (V := U) (M := (TauCeti.rootSpaceSpan H U : Submodule K L))
      (fun α hα _ hβ h0 ↦ False.elim <| hβ.2 <| (RootPairing.mem_leviSet_iff P).mpr <|
        eq_neg_of_add_eq_zero_right h0 ▸ neg_mem ((RootPairing.mem_leviSet_iff P).mp hα))
      (fun α hα β hβ k hk ↦ (LieSubmodule.toSubmodule_le_toSubmodule _ _).mpr <|
        TauCeti.rootSpace_le_rootSpaceSpan (S := U) ⟨?_, fun hkm ↦ hβ.2 <|
          (RootPairing.mem_leviSet_iff P).mpr <|
            (show P.root β = P.root k - P.root α by rw [hk]; abel) ▸ Submodule.sub_mem _
              ((RootPairing.mem_leviSet_iff P).mp hkm) ((RootPairing.mem_leviSet_iff P).mp hα)⟩)
      hm hy)
  refine (TauCeti.mem_posRoots_or_mem_negRoots P b k).resolve_right fun hk_neg ↦ hβ.2 <| by
    obtain ⟨g, _, hg⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b hβ.1
    obtain ⟨n, _, hn⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b
      (TauCeti.neg_mem_posRoots_of_mem_negRoots b hk_neg)
    rw [RootPairing.mem_leviSet_iff P, hg]
    exact sum_nsmul_mem_leviSpan_left H b J (f := g) (g := n) (by
      rw [show ∑ j ∈ b.support, (g j + n j) • P.root j = -P.root α by
        rw [Finset.sum_congr rfl fun j _ ↦ add_nsmul _ _ _, Finset.sum_add_distrib, ← hg, ← hn,
          ← IsKilling.rootSystem_reflectionPerm_self_eq_neg, P.root_reflectionPerm,
          P.reflection_apply_self, hk]; abel]
      exact neg_mem ((RootPairing.mem_leviSet_iff P).mp hα))

/-- The standard parabolic subalgebra `𝔭_J = 𝔩_J ⊕ 𝔲_J` associated to `J ⊆ Δ`. -/
noncomputable def standardParabolicSubalgebra (J : Set b.support) : LieSubalgebra K L where
  __ := (standardLeviSubalgebra H b J : Submodule K L) ⊔
    (standardParabolicNilradical H b J : Submodule K L)
  lie_mem' {x y} hx hy := by
    simp only [Submodule.carrier_eq_coe, SetLike.mem_coe, Submodule.mem_sup] at hx hy ⊢
    obtain ⟨l₁, hl₁, u₁, hu₁, rfl⟩ := hx; obtain ⟨l₂, hl₂, u₂, hu₂, rfl⟩ := hy
    refine ⟨⁅l₁, l₂⁆, (standardLeviSubalgebra H b J).lie_mem hl₁ hl₂,
      ⁅l₁, u₂⁆ + (⁅u₁, l₂⁆ + ⁅u₁, u₂⁆), (standardParabolicNilradical H b J).add_mem
        (lie_mem_standardParabolicNilradical_of_mem_standardLevi H b J hl₁ hu₂)
        ((standardParabolicNilradical H b J).add_mem (by
          rw [← lie_skew]; exact (standardParabolicNilradical H b J).neg_mem
            (lie_mem_standardParabolicNilradical_of_mem_standardLevi H b J hl₂ hu₁))
          ((standardParabolicNilradical H b J).lie_mem hu₁ hu₂)),
      by simp only [lie_add, add_lie]; abel⟩

theorem standardParabolicSubalgebra_toSubmodule (J : Set b.support) :
    (standardParabolicSubalgebra H b J : Submodule K L) =
      (standardLeviSubalgebra H b J : Submodule K L) ⊔
        (standardParabolicNilradical H b J : Submodule K L) := SetLike.ext fun _ ↦ Iff.rfl

theorem standardParabolicSubalgebra_eq_sup (J : Set b.support) :
    standardParabolicSubalgebra H b J =
      standardLeviSubalgebra H b J ⊔ standardParabolicNilradical H b J :=
  le_antisymm (fun _ hx ↦ let ⟨_, hu, _, hv, h⟩ := Submodule.mem_sup.mp hx
    h ▸ add_mem (le_sup_left (a := standardLeviSubalgebra H b J) hu)
      (le_sup_right (a := standardLeviSubalgebra H b J) hv))
    (sup_le (fun _ hx ↦ Submodule.mem_sup_left hx) (fun _ hx ↦ Submodule.mem_sup_right hx))

@[simp, grind =] theorem mem_standardParabolicSubalgebra_iff (J : Set b.support) (x : L) :
    x ∈ standardParabolicSubalgebra H b J ↔
      x ∈ standardLeviSubalgebra H b J ⊔ standardParabolicNilradical H b J := by
  rw [standardParabolicSubalgebra_eq_sup]

theorem standardLeviSubalgebra_le_standardParabolicSubalgebra (J : Set b.support) :
    standardLeviSubalgebra H b J ≤ standardParabolicSubalgebra H b J :=
  fun _ hx ↦ Submodule.mem_sup_left hx

theorem standardParabolicNilradical_le_standardParabolicSubalgebra (J : Set b.support) :
    standardParabolicNilradical H b J ≤ standardParabolicSubalgebra H b J :=
  fun _ hx ↦ Submodule.mem_sup_right hx

theorem borelSubalgebra_le_standardParabolicSubalgebra (J : Set b.support) :
    TauCeti.borelSubalgebra H b ≤ standardParabolicSubalgebra H b J := by
  rw [TauCeti.borelSubalgebra_eq_sup]
  refine sup_le ((le_standardLeviSubalgebra H b J).trans
      (standardLeviSubalgebra_le_standardParabolicSubalgebra H b J))
    ((TauCeti.positiveNilradical_le_iff H b).mpr fun α hα x hx ↦ ?_)
  by_cases hlevi : α ∈ (IsKilling.rootSystem H).leviSet (Subtype.val '' J)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (TauCeti.rootSpace_le_rootSpaceSpan
      hlevi hx))
  · exact Submodule.mem_sup_right ((mem_standardParabolicNilradical_iff H b J x).mpr
      (TauCeti.rootSpace_le_rootSpaceSpan (S := TauCeti.posRoots _ b \
        (IsKilling.rootSystem H).leviSet (Subtype.val '' J)) ⟨hα, hlevi⟩ hx))
end StandardParabolic
end LieAlgebra

namespace IsSl2Triple
section WeightedDiagramComparison
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] (b : (IsKilling.rootSystem H).Base)
  {h : H} (hh : h ∈ b.dominantNeutralElements) {e f : L} (t : IsSl2Triple (h : L) e f)

private lemma exists_posRoot_apply_eq_natCast {β : H.root}
    (hβ : β ∈ TauCeti.posRoots (IsKilling.rootSystem H) b) :
    ∃ f : H.root → ℕ, (β : Weight K H L) h =
      ((∑ j ∈ b.support.attach, f j.1 * (b.weightedDynkinDiagram ⟨h, hh⟩ j : ℕ) : ℕ) : K) ∧
      (IsKilling.rootSystem H).root β =
        ∑ j ∈ b.support, f j • (IsKilling.rootSystem H).root j := by
  obtain ⟨f, _, hf⟩ := TauCeti.exists_root_eq_sum_nat_of_mem_posRoots _ b hβ; refine ⟨f, ?_, hf⟩
  have heval := congrArg (fun φ : Dual K H ↦ φ h) hf
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, nsmul_eq_mul,
    IsKilling.rootSystem_root_apply, Weight.toLinear_apply] at heval
  rw [heval, Nat.cast_sum, ← Finset.sum_attach b.support]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Nat.cast_mul, b.natCast_weightedDynkinDiagram_apply ⟨h, hh⟩ j]

private lemma eigenspace_ad_eq_iSup_genWeightSpace (μ : K) :
    (ad K L (h : L)).eigenspace μ =
      ⨆ (χ : Weight K H L) (_ : χ h = μ), (genWeightSpace L (χ : H → K) : Submodule K L) := by
  have h1 : (ad K L (h : L)).eigenspace μ = (genWeightSpaceOf L μ h : Submodule K L) :=
    (TauCeti.genWeightSpaceOf_eq_eigenspace (K := K) (L := L) (H := H) (M := L) μ h).symm
  rw [h1, LieModule.genWeightSpaceOf_eq_iSup_genWeightSpace]
  simp only [LieSubmodule.iSup_toSubmodule]

private lemma mem_dynkinPiece_of_mem_genWeightSpace {t : IsSl2Triple (h : L) e f}
    {χ : H → K} {n : ℤ} (hχ : χ h = (n : K)) {x : L} (hx : x ∈ genWeightSpace L χ) :
    x ∈ t.dynkinPiece K n := by
  rw [TauCeti.genWeightSpace_eq_weightSpace (K := K) (L := L) (H := H) (M := L) χ] at hx
  rw [t.mem_dynkinPiece_iff, ← hχ]; exact (LieModule.mem_weightSpace _ _).mp hx h

private lemma root_apply_eq_zero_iff_mem_leviSet (α : H.root) :
    (α : Weight K H L) h = 0 ↔ α ∈ (IsKilling.rootSystem H).leviSet
      (Subtype.val '' {i : b.support | b.weightedDynkinDiagram ⟨h, hh⟩ i = 0}) := by
  let P := IsKilling.rootSystem H
  let J₀ : Set b.support := {i : b.support | b.weightedDynkinDiagram ⟨h, hh⟩ i = 0}
  have hpos_imp : ∀ β ∈ TauCeti.posRoots P b, (β : Weight K H L) h = 0 →
      β ∈ P.leviSet (Subtype.val '' J₀) := fun β hβ hβ0 ↦ by
    obtain ⟨f, hfval, hf⟩ := exists_posRoot_apply_eq_natCast b hh hβ
    have hj0 := Finset.sum_eq_zero_iff.mp <|
      Nat.cast_injective (R := K) (hfval.symm.trans (hβ0.trans Nat.cast_zero.symm))
    rw [RootPairing.mem_leviSet_iff P, hf]
    refine Submodule.sum_mem _ fun j hj ↦ if hfj : f j = 0 then by simp [hfj] else by
      rw [← Nat.cast_smul_eq_nsmul ℤ]
      exact zsmul_mem (Submodule.subset_span (Set.mem_image_of_mem P.root
        (Set.mem_image_of_mem Subtype.val (show (⟨j, hj⟩ : b.support) ∈ J₀ from Fin.ext <| by
          simpa using (mul_eq_zero.mp
            (hj0 ⟨j, hj⟩ (Finset.mem_attach _ _))).resolve_left hfj)))) (f j : ℤ)
  refine ⟨fun h0 ↦ (TauCeti.mem_posRoots_or_mem_negRoots P b α).elim (hpos_imp α · h0)
    fun hneg ↦ by
      have hs := (RootPairing.isSymmetricSet_iff.mp (P.isSymmetricSet_leviSet
        (Subtype.val '' J₀))) (hpos_imp (-α) (TauCeti.neg_mem_posRoots_of_mem_negRoots b hneg) (by
          rw [← Weight.toLinear_apply, ← IsKilling.rootSystem_root_apply,
            ← IsKilling.rootSystem_reflectionPerm_self_eq_neg, P.root_reflectionPerm,
            P.reflection_apply_self, LinearMap.neg_apply, IsKilling.rootSystem_root_apply,
            Weight.toLinear_apply, h0, neg_zero]))
      rwa [IsKilling.rootSystem_reflectionPerm_self_eq_neg, neg_neg] at hs, fun hmem ↦ ?_⟩
  rw [RootPairing.mem_leviSet_iff P] at hmem
  rw [← Weight.toLinear_apply, ← IsKilling.rootSystem_root_apply]
  generalize hφ_eq : P.root α = φ at hmem; clear hφ_eq
  induction hmem using Submodule.span_induction with
  | mem _ hψ => obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hψ; rw [IsKilling.rootSystem_root_apply,
      Weight.toLinear_apply, ← b.natCast_weightedDynkinDiagram_apply ⟨h, hh⟩ i, hi]; simp
  | zero => simp | add _ _ _ _ h₁ h₂ => simp [h₁, h₂] | smul _ _ _ h₁ => simp [h₁]

include t in
theorem isEven_iff_weightedDynkinDiagram :
    t.IsEven ↔ ∀ i : b.support,
      b.weightedDynkinDiagram ⟨h, hh⟩ i = 0 ∨ b.weightedDynkinDiagram ⟨h, hh⟩ i = 2 := by
  let P := IsKilling.rootSystem H; have hh_dom := (b.mem_dominantNeutralElements_iff h).mp hh |>.2
  refine ⟨fun heven i ↦ ?_, fun hwdd ↦ ?_⟩
  · rcases t.root_apply_eq_zero_or_eq_one_or_eq_two hh_dom i.2 with h0 | h1 | h2
    · exact .inl ((b.weightedDynkinDiagram_apply_eq_iff ⟨h, hh⟩ i 0).mpr (by simpa using h0))
    · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦
        (i.1 : Weight K H L).genWeightSpace_ne_bot L (LieSubmodule.toSubmodule_injective hbot)
      rw [TauCeti.genWeightSpace_eq_weightSpace] at hx
      exact absurd (heven x (by simpa [h1] using (LieModule.mem_weightSpace _ _).mp hx h)) hx0
    · exact .inr ((b.weightedDynkinDiagram_apply_eq_iff ⟨h, hh⟩ i 2).mpr (by simpa using h2))
  · rw [t.isEven_iff_dynkinPiece_one_eq_bot K, t.dynkinPiece_def, Int.cast_one,
      eigenspace_ad_eq_iSup_genWeightSpace, eq_bot_iff]
    refine iSup₂_le fun χ hχ ↦ False.elim ?_
    let α : H.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hz ↦
      one_ne_zero (α := K) <| by simpa [hz] using hχ.symm⟩⟩
    rcases TauCeti.mem_posRoots_or_mem_negRoots P b α with hpos | hneg
    · obtain ⟨f, hfval, _⟩ := exists_posRoot_apply_eq_natCast b hh hpos
      have h1 : 1 = ∑ j ∈ b.support.attach, f j.1 * (b.weightedDynkinDiagram ⟨h, hh⟩ j : ℕ) :=
        Nat.cast_injective (R := K) (by simpa [← hχ] using hfval)
      exact Nat.not_even_one (h1 ▸ Finset.even_sum _ fun j _ ↦ Even.mul_left (by
        rcases hwdd j with hj | hj <;> simp [hj]) _)
    · obtain ⟨m, hm⟩ := TauCeti.exists_nat_root_apply_eq_neg_of_mem_negRoots hh_dom hneg
      exact absurd (Nat.cast_eq_zero.mp (show ((1 + m : ℕ) : K) = 0 by
        rw [Nat.cast_add, Nat.cast_one, add_eq_zero_iff_eq_neg.mpr (hχ.symm.trans hm)]))
        (by omega)

include t in
theorem jacobsonMorozovLevi_eq_standardLeviSubalgebra :
    t.jacobsonMorozovLevi K = LieAlgebra.standardLeviSubalgebra H b
      {i : b.support | b.weightedDynkinDiagram ⟨h, hh⟩ i = 0} := by
  rw [← LieSubalgebra.toSubmodule_inj, t.jacobsonMorozovLevi_toSubmodule K,
    LieAlgebra.standardLeviSubalgebra_toSubmodule]
  refine le_antisymm ?_ (sup_le (fun x hx ↦ t.mem_dynkinPiece_of_mem_genWeightSpace (χ := 0)
    (by simp) (by change x ∈ rootSpace H (0 : H → K); rwa [LieAlgebra.rootSpace_zero_eq K L H]))
    ?_)
  · rw [t.dynkinPiece_def, Int.cast_zero, eigenspace_ad_eq_iSup_genWeightSpace]
    refine iSup₂_le fun χ hχ ↦ ?_; by_cases h0 : χ.IsZero
    · rw [TauCeti.toSubmodule_rootSpace_eq_of_isZero h0]; exact le_sup_left
    · exact fun x hx ↦ Submodule.mem_sup_right (TauCeti.rootSpace_le_rootSpaceSpan
        ((root_apply_eq_zero_iff_mem_leviSet b hh
          ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩).mp hχ) hx)
  · rw [TauCeti.rootSpaceSpan_eq_iSup, LieSubmodule.iSup_toSubmodule]
    exact iSup_le fun α _ hx ↦ t.mem_dynkinPiece_of_mem_genWeightSpace (n := 0)
      (by simp [(root_apply_eq_zero_iff_mem_leviSet b hh α.1).mpr α.2]) hx

include t in
theorem jacobsonMorozovParabolic_eq_standardParabolicSubalgebra :
    t.jacobsonMorozovParabolic K = LieAlgebra.standardParabolicSubalgebra H b
      {i : b.support | b.weightedDynkinDiagram ⟨h, hh⟩ i = 0} := by
  let P := IsKilling.rootSystem H
  let J₀ : Set b.support := {i : b.support | b.weightedDynkinDiagram ⟨h, hh⟩ i = 0}
  have hh_dom := (b.mem_dominantNeutralElements_iff h).mp hh |>.2
  rw [← LieSubalgebra.toSubmodule_inj, t.jacobsonMorozovParabolic_toSubmodule K,
    LieAlgebra.standardParabolicSubalgebra_toSubmodule]
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (sup_le (by
    rw [← t.jacobsonMorozovLevi_eq_standardLeviSubalgebra b hh]
    exact t.jacobsonMorozovLevi_toSubmodule K ▸ le_iSup_of_le 0 (le_iSup_of_le le_rfl le_rfl)) ?_)
  · lift i to ℕ using hi; rcases eq_or_ne i 0 with rfl | hi0
    · rw [Nat.cast_zero, ← t.jacobsonMorozovLevi_toSubmodule K,
        t.jacobsonMorozovLevi_eq_standardLeviSubalgebra b hh]; exact le_sup_left
    · rw [t.dynkinPiece_def, Int.cast_natCast, eigenspace_ad_eq_iSup_genWeightSpace]
      refine iSup₂_le fun χ hχ ↦ ?_
      let α : H.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hz ↦ hi0 (by simpa [hz] using hχ.symm)⟩⟩
      have hα_pos : α ∈ TauCeti.posRoots P b :=
        (TauCeti.mem_posRoots_or_mem_negRoots P b α).resolve_right fun hneg ↦ by
          obtain ⟨m, hm⟩ := TauCeti.exists_nat_root_apply_eq_neg_of_mem_negRoots hh_dom hneg
          exact hi0 (by have := Nat.cast_eq_zero.mp (show ((i + m : ℕ) : K) = 0 by
            rw [Nat.cast_add, add_eq_zero_iff_eq_neg.mpr (hχ.symm.trans hm)]); omega)
      exact fun x hx ↦ Submodule.mem_sup_right <|
        (LieAlgebra.mem_standardParabolicNilradical_iff H b J₀ x).mpr <|
          TauCeti.rootSpace_le_rootSpaceSpan (S := TauCeti.posRoots P b \
            P.leviSet (Subtype.val '' J₀)) ⟨hα_pos, fun hmem ↦ hi0 <| Nat.cast_eq_zero.mp <|
              hχ.symm.trans ((root_apply_eq_zero_iff_mem_leviSet b hh α).mpr hmem)⟩ hx
  · rw [LieAlgebra.standardParabolicNilradical_toSubmodule, TauCeti.rootSpaceSpan_eq_iSup,
      LieSubmodule.iSup_toSubmodule]; refine iSup_le fun α x hx ↦ ?_
    obtain ⟨n, hn⟩ := TauCeti.exists_nat_root_apply_of_mem_posRoots hh_dom α.2.1
    exact Submodule.mem_iSup_of_mem (n : ℤ) (Submodule.mem_iSup_of_mem (Int.natCast_nonneg n)
      (t.mem_dynkinPiece_of_mem_genWeightSpace (by simpa using hn) hx))
end WeightedDiagramComparison
end IsSl2Triple

/-! ### 4. Concrete Witness in `sl₂(ℚ)` -/

namespace IsSl2Triple
section SlFinTwoWitness

/-- The standard `sl₂`-triple `(E₀₀ - E₁₁, E₀₁, E₁₀)` in `𝔰𝔩₂(ℚ)` is even. -/
theorem isEven_slFinTwoSingle :
    (TauCeti.isSl2Triple_single (R := ℚ) (zero_ne_one : (0 : Fin 2) ≠ 1)).IsEven := by
  intro x hx; refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
  have hij := congrFun (congrFun (congrArg Subtype.val hx) i) j
  rw [SpecialLinear.sl_bracket, SpecialLinear.val_singleSubSingle] at hij
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] at hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

/-- The triple setCentralizer of the standard `sl₂`-triple in `𝔰𝔩₂(ℚ)` is trivial. -/
theorem tripleCentralizer_slFinTwoSingle :
    (TauCeti.isSl2Triple_single (R := ℚ) (zero_ne_one : (0 : Fin 2) ≠ 1)).tripleCentralizer ℚ =
      ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [LieSubalgebra.mem_bot]
  obtain ⟨hh, he, _⟩ := (mem_tripleCentralizer_iff _).mp hx
  have h01 := congrFun (congrFun (congrArg Subtype.val hh) 0) 1
  have h10 := congrFun (congrFun (congrArg Subtype.val hh) 1) 0
  have he01 := congrFun (congrFun (congrArg Subtype.val he) 0) 1
  have htr := SpecialLinear.mem_sl_iff.mp x.2
  simp only [SpecialLinear.sl_bracket, SpecialLinear.val_singleSubSingle,
    SpecialLinear.val_single, Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.single_apply, Fin.sum_univ_two, ZeroMemClass.coe_zero, Matrix.zero_apply]
    at h01 h10 he01 htr
  simp at h01 h10 he01
  refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The raising element `E₀₁` of the standard triple in `𝔰𝔩₂(ℚ)` is distinguished nilpotent. -/
theorem isDistinguishedNilpotent_slFinTwoSingle :
    LieAlgebra.IsDistinguishedNilpotent ℚ (SpecialLinear.sl (Fin 2) ℚ)
      (SpecialLinear.single 0 1 zero_ne_one 1) := by
  let t := TauCeti.isSl2Triple_single (R := ℚ) (zero_ne_one : (0 : Fin 2) ≠ 1)
  have hnil_e : IsNilpotent (ad ℚ (SpecialLinear.sl (Fin 2) ℚ)
      (SpecialLinear.single 0 1 zero_ne_one 1)) := by
    simpa [ad_eq_toEnd] using t.isNilpotent_toEnd_e (K := ℚ) (M := _)
  refine ⟨hnil_e, fun s hse hs_ss ↦ ?_⟩
  have h00 := congrFun (congrFun (congrArg Subtype.val hse) 0) 0
  have h01 := congrFun (congrFun (congrArg Subtype.val hse) 0) 1
  have htr := SpecialLinear.mem_sl_iff.mp s.2
  simp only [SpecialLinear.sl_bracket, SpecialLinear.val_single, Matrix.trace, Matrix.diag,
    Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply,
    ZeroMemClass.coe_zero, Matrix.zero_apply] at h00 h01 htr
  simp at h00 h01
  set c : ℚ := s.val 0 1
  have hs_eq : s = c • SpecialLinear.single 0 1 zero_ne_one (1 : ℚ) := by
    refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [c] <;> linarith
  have hnil : IsNilpotent (ad ℚ (SpecialLinear.sl (Fin 2) ℚ) s) := by
    rw [hs_eq, map_smul]; exact hnil_e.smul c
  have had0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hnil hs_ss
  have hf := LinearMap.congr_fun had0 (SpecialLinear.single 1 0 one_ne_zero 1)
  rw [ad_apply, hs_eq, smul_lie, TauCeti.lie_single_single_eq_singleSubSingle,
    LinearMap.zero_apply] at hf
  have h00' := congrFun (congrFun (congrArg Subtype.val hf) 0) 0
  simp only [Fin.isValue, SetLike.val_smul, SpecialLinear.val_singleSubSingle, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.single_apply_same, one_ne_zero, and_self, not_false_eq_true,
    Matrix.single_apply_of_ne, sub_zero, smul_eq_mul, mul_one, ZeroMemClass.coe_zero,
    Matrix.zero_apply] at h00'
  have hs0 : s = 0 := by rw [hs_eq, h00', zero_smul]
  rw [hs0]; exact Submodule.zero_mem _

/-- The adjoint orbit tangent space `range (ad E₀₁)` in `𝔰𝔩₂(ℚ)` has dimension `2`. -/
theorem finrank_range_ad_slFinTwoSingle :
    finrank ℚ (LinearMap.range (ad ℚ (SpecialLinear.sl (Fin 2) ℚ)
      (SpecialLinear.single 0 1 zero_ne_one 1))) = 2 := by
  let t := TauCeti.isSl2Triple_single (R := ℚ) (zero_ne_one : (0 : Fin 2) ≠ 1)
  let e₀ : ℚ ≃ₗ[ℚ] t.dynkinPiece ℚ 0 :=
    { toFun := fun c ↦ ⟨SpecialLinear.singleSubSingle 0 1 c, t.mem_dynkinPiece_iff.mpr <|
        Subtype.ext <| Matrix.ext fun i j ↦ by
          rw [SpecialLinear.sl_bracket, SpecialLinear.val_singleSubSingle,
            SpecialLinear.val_singleSubSingle]
          simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply,
            Int.cast_zero, zero_smul, ZeroMemClass.coe_zero, Matrix.zero_apply]
          fin_cases i <;> fin_cases j <;> simp⟩
      map_add' := fun _ _ ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun _ _ ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp
      invFun := fun X ↦ X.1.val 0 0
      left_inv := fun _ ↦ by simp
      right_inv := fun ⟨X, hX⟩ ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
        have h01 := congrFun (congrFun (congrArg Subtype.val (t.mem_dynkinPiece_iff.mp hX)) 0) 1
        have h10 := congrFun (congrFun (congrArg Subtype.val (t.mem_dynkinPiece_iff.mp hX)) 1) 0
        have htr := SpecialLinear.mem_sl_iff.mp X.2
        simp only [SpecialLinear.sl_bracket, SpecialLinear.val_singleSubSingle, Matrix.trace,
          Matrix.diag, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two,
          Int.cast_zero, zero_smul, ZeroMemClass.coe_zero, Matrix.zero_apply] at h01 h10 htr
        simp at h01 h10
        fin_cases i <;> fin_cases j <;> simp <;> linarith }
  have h1 := t.finrank_eq_finrank_dynkinPiece_zero_add_two_mul_nilradical ℚ
  have h2 := t.finrank_range_ad_e_eq_two_mul_nilradical_of_isEven (K := ℚ) isEven_slFinTwoSingle
  have hsl : finrank ℚ (SpecialLinear.sl (Fin 2) ℚ) = 3 := by simp [TauCeti.finrank_sl]
  have hd0 : finrank ℚ (t.dynkinPiece ℚ 0) = 1 := by
    rw [← LinearEquiv.finrank_eq e₀, Module.finrank_self]
  rw [hsl, hd0] at h1; rw [h2]; omega

end SlFinTwoWitness
end IsSl2Triple
