module

public import PaperLib.LinearAlgebra.IntegralLattice.DualScaling
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Niemeier
public import TauCeti.LinearAlgebra.RootSystem.Alcove
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Isometry
import TauCeti.LinearAlgebra.RootSystem.DualCoxeterNumber
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.UniqueScale
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove

/-!
# Niemeier Root-System Alcove Geometry and Kneser Neighbor Dual Generators

This module establishes the foundational bridge between the root systems of rootful Niemeier
lattices (`TauCeti.RootfulNiemeierType`), their Weyl groups and alcove centers, and the dual
generators of Kneser vector neighbors of `TauCeti.leechLattice`:

1. **Simply-laced root-lattice bridge**: For every valid simply-laced `DynkinType` `t`, we identify
   `t.rootLattice ht` with the coroot lattice of `t.rationalRootSystem hv`, prove that the Weyl
   group `Subgroup.closure (Set.range P.coreflection)` acts by isometries of `t.rootLattice ht`
   fixing its discriminant group pointwise, and show uniformly via
   `RootPairing.InvariantForm.UniqueScale` and `RootPairing.Base.corootForm_coroot_highestRoot`
   that `b.height b.highestRoot + 1 = (r.coxeterNumber : ℤ)` for every component of
   `r : RootfulNiemeierType`.
2. **Componentwise Weyl isometries and alcove center**: Componentwise Weyl elements lift to
   self-isometries `niemeierWeylIsometry` of `r.lattice`; norm-`2` vectors of `r.lattice` are
   precisely `componentRoot r i k`; and `alcoveCenter r` is the unique point at which every simple
   root evaluates to `1 / r.coxeterNumber`.
3. **Dual generator for Kneser vector neighbors**: For any rational vector `w` with
   `leechLattice.form w w = 2`, there exists a minimal positive order `d ≥ 2` modulo `Λ` and a
   dual generator `u₀ ∈ Λ` with `⟨u₀, w⟩ ≡ 1 / d (mod ℤ)` reconstructing `Λ` as the vector neighbor
   of `Λ^{[w]}` at `u₀`.

## Main definitions

* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.niemeierWeylIsometry`
* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.componentRoot`
* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.alcoveCenter`

## Main results

* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.height_highestRoot_add_one_eq_coxeterNumber`
* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.exists_componentRoot_eq_of_norm_two`
* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.root'_alcoveCenter`
* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.eq_alcoveCenter_of_root'_simple_eq`
* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.exists_exact_order_of_norm_two`
* `PaperLib.LinearAlgebra.IntegralLattice.DeepHole.exists_dual_generator_of_exact_order`

## References

* J. H. Conway, R. A. Parker, and N. J. A. Sloane, *The covering radius of the Leech lattice*,
  Proc. R. Soc. Lond. A 380 (1982), 261–290, doi:10.1098/rspa.1982.0042.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, Ch. 23, doi:10.1007/978-1-4757-6568-7, ISBN 978-0-387-98585-5.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Springer, 2002, Ch. VI, §2.
-/

public section

namespace PaperLib.LinearAlgebra.IntegralLattice.DeepHole

open TauCeti TauCeti.IntegralLattice Matrix

/-! ## Single-component bridge between `DynkinType.rootLattice` and `rationalRootSystem` -/

section SingleComponent

/-- Every valid Dynkin type has strictly positive rank. -/
theorem rank_pos_of_valid (t : DynkinType) (hv : t.Valid) : 0 < t.rank := by
  cases t with
  | A n => exact Nat.succ_le_iff.mp (DynkinType.valid_A.mp hv)
  | B n => have := DynkinType.valid_B.mp hv; simp; omega
  | C n => have := DynkinType.valid_C.mp hv; simp; omega
  | D n => have := DynkinType.valid_D.mp hv; simp; omega
  | E6 => simp
  | E7 => simp
  | E8 => simp
  | F4 => simp
  | G2 => simp

/-- Every valid Dynkin type has strictly positive number of roots. -/
theorem numRoots_pos_of_valid (t : DynkinType) (hv : t.Valid) : 0 < t.numRoots := by
  cases t with
  | A n =>
    have h := DynkinType.valid_A.mp hv
    simp only [DynkinType.numRoots_A]
    exact Nat.mul_pos (by omega) (by omega)
  | B n =>
    have h := DynkinType.valid_B.mp hv
    simp only [DynkinType.numRoots_B]
    exact Nat.mul_pos (by omega) (by nlinarith)
  | C n =>
    have h := DynkinType.valid_C.mp hv
    simp only [DynkinType.numRoots_C]
    exact Nat.mul_pos (by omega) (by nlinarith)
  | D n =>
    have h := DynkinType.valid_D.mp hv
    simp only [DynkinType.numRoots_D]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  | E6 => simp
  | E7 => simp
  | E8 => simp
  | F4 => simp
  | G2 => simp

/-- Every valid Dynkin type has nonempty root index type `Fin t.numRoots`. -/
theorem nonempty_fin_numRoots (t : DynkinType) (hv : t.Valid) : Nonempty (Fin t.numRoots) :=
  ⟨⟨0, numRoots_pos_of_valid t hv⟩⟩

/-- For a valid simply-laced Dynkin type, the `k`-th rational coroot equals the `k`-th root of
`t.rootLattice ht`. -/
theorem coroot_rationalRootSystem_eq_rootLatticeRoot
    (t : DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) (k : Fin t.numRoots) :
    (t.rationalRootSystem hv).coroot k = (t.rootLatticeRoot ht hv k : Fin t.rank → ℚ) := by
  ext j
  simp [DynkinType.coroot_rationalRootSystem, DynkinType.coe_rootLatticeRoot_apply]

/-- For a valid simply-laced Dynkin type, evaluating `root' k` equals pairing with the `k`-th root
in `t.rootLattice ht`. -/
theorem root'_rationalRootSystem_eq_form_rootLatticeRoot
    (t : DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) (k : Fin t.numRoots)
    (x : Fin t.rank → ℚ) :
    (t.rationalRootSystem hv).root' k x =
      (t.rootLattice ht).form (t.rootLatticeRoot ht hv k) x := by
  rw [RootPairing.root', DynkinType.toLinearMap_rationalRootSystem,
    DynkinType.rootLattice_form_apply]
  have hroot : (t.simplyConnectedRootDatum hv).root k =
      (t.simplyConnectedRootDatum hv).coroot k ᵥ* t.cartanMatrix :=
    t.root_eq_coroot_vecMul_cartanMatrix hv ht k
  simp only [dotProduct, DynkinType.root_rationalRootSystem, hroot, vecMul,
    DynkinType.coe_rootLatticeRoot_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For a valid simply-laced Dynkin type, evaluating `root' k` equals pairing with `coroot k` in
`t.rootLattice ht`. -/
theorem root'_rationalRootSystem_eq_form_coroot
    (t : DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) (k : Fin t.numRoots)
    (x : Fin t.rank → ℚ) :
    (t.rationalRootSystem hv).root' k x =
      (t.rootLattice ht).form ((t.rationalRootSystem hv).coroot k) x := by
  rw [coroot_rationalRootSystem_eq_rootLatticeRoot t ht hv k]
  exact root'_rationalRootSystem_eq_form_rootLatticeRoot t ht hv k x

/-- For a valid simply-laced Dynkin type, the integral coroot span equals
`(t.rootLattice ht).carrier`. -/
theorem corootSpan_rationalRootSystem_eq_rootLattice_carrier
    (t : DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) :
    (t.rationalRootSystem hv).corootSpan ℤ = (t.rootLattice ht).carrier := by
  refine le_antisymm ?_ ?_
  · rw [RootPairing.corootSpan, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [coroot_rationalRootSystem_eq_rootLatticeRoot t ht hv k]
    exact (t.rootLatticeRoot ht hv k).property
  · rw [DynkinType.rootLattice_carrier, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change Pi.single i (1 : ℚ) ∈ (t.rationalRootSystem hv).corootSpan ℤ
    rw [← DynkinType.coroot_rationalRootSystem_simpleIndex t hv i]
    exact Submodule.subset_span ⟨t.simpleIndex hv i, rfl⟩

private lemma coreflection_preserves_rootLattice_form
    (t : DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) (k : Fin t.numRoots)
    (x y : Fin t.rank → ℚ) :
    (t.rootLattice ht).form ((t.rationalRootSystem hv).coreflection k x)
        ((t.rationalRootSystem hv).coreflection k y) =
      (t.rootLattice ht).form x y := by
  set B := (t.rootLattice ht).form
  have hαα : B ((t.rationalRootSystem hv).coroot k) ((t.rationalRootSystem hv).coroot k) = 2 := by
    rw [coroot_rationalRootSystem_eq_rootLatticeRoot t ht hv k]
    have h := t.norm_rootLatticeRoot ht hv k
    rw [norm_apply] at h
    exact h
  have hrx : (t.rationalRootSystem hv).root' k x = B ((t.rationalRootSystem hv).coroot k) x :=
    root'_rationalRootSystem_eq_form_coroot t ht hv k x
  have hry : (t.rationalRootSystem hv).root' k y = B ((t.rationalRootSystem hv).coroot k) y :=
    root'_rationalRootSystem_eq_form_coroot t ht hv k y
  have hsym1 : B x ((t.rationalRootSystem hv).coroot k) =
      B ((t.rationalRootSystem hv).coroot k) x :=
    (t.rootLattice ht).isSymm.eq x _
  simp only [RootPairing.coreflection_apply, hrx, hry, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hαα, hsym1]
  ring

private lemma coreflection_sub_mem_rootLattice
    (t : DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) (k : Fin t.numRoots)
    {x : Fin t.rank → ℚ} (hx : x ∈ (t.rootLattice ht).dualCarrier) :
    (t.rationalRootSystem hv).coreflection k x - x ∈ (t.rootLattice ht).carrier := by
  have hsub : (t.rationalRootSystem hv).coreflection k x - x =
      -((t.rationalRootSystem hv).root' k x) • (t.rationalRootSystem hv).coroot k := by
    rw [RootPairing.coreflection_apply, sub_sub_cancel_left, neg_smul]
  rw [hsub, root'_rationalRootSystem_eq_form_rootLatticeRoot t ht hv k x,
    coroot_rationalRootSystem_eq_rootLatticeRoot t ht hv k]
  have hmem : (t.rootLattice ht).form (t.rootLatticeRoot ht hv k) x ∈ (1 : Submodule ℤ ℚ) := by
    rw [(t.rootLattice ht).isSymm.eq]
    exact (LinearMap.BilinForm.mem_dualSubmodule _).mp hx _ (t.rootLatticeRoot ht hv k).2
  obtain ⟨z, hz⟩ := Submodule.mem_one.mp hmem
  have hzeq : (t.rootLattice ht).form (t.rootLatticeRoot ht hv k) x = (z : ℚ) := by
    simpa [eq_intCast] using hz.symm
  rw [hzeq]
  have hsmul : -(z : ℚ) • (t.rootLatticeRoot ht hv k : Fin t.rank → ℚ) =
      (-z) • (t.rootLatticeRoot ht hv k : Fin t.rank → ℚ) := by
    ext j
    simp
  rw [hsmul]
  exact Submodule.smul_mem _ (-z) (t.rootLatticeRoot ht hv k).2

private lemma mem_closure_range_coreflection_props
    (t : DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid)
    {w : (Fin t.rank → ℚ) ≃ₗ[ℚ] (Fin t.rank → ℚ)}
    (hw : w ∈ Subgroup.closure (Set.range (t.rationalRootSystem hv).coreflection)) :
    (∀ x y, (t.rootLattice ht).form (w x) (w y) = (t.rootLattice ht).form x y) ∧
    (∀ x ∈ (t.rootLattice ht).dualCarrier, w x - x ∈ (t.rootLattice ht).carrier) ∧
    (∀ x ∈ (t.rootLattice ht).dualCarrier, w⁻¹ x - x ∈ (t.rootLattice ht).carrier) := by
  induction hw using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨k, rfl⟩ := hu
    have hinv : ((t.rationalRootSystem hv).coreflection k)⁻¹ =
        (t.rationalRootSystem hv).coreflection k := by
      refine LinearEquiv.ext fun x ↦ ?_
      exact ((t.rationalRootSystem hv).coreflection k).symm_apply_eq.mpr
        ((t.rationalRootSystem hv).coreflection_same k x).symm
    exact ⟨coreflection_preserves_rootLattice_form t ht hv k,
      fun x hx ↦ coreflection_sub_mem_rootLattice t ht hv k hx,
      fun x hx ↦ by rw [hinv]; exact coreflection_sub_mem_rootLattice t ht hv k hx⟩
  | one =>
    exact ⟨fun _ _ ↦ rfl, fun x _ ↦ by simp, fun x _ ↦ by simp⟩
  | mul u v _ _ ihu ihv =>
    refine ⟨fun x y ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact (ihu.1 (v x) (v y)).trans (ihv.1 x y)
    · have hvx : v x ∈ (t.rootLattice ht).dualCarrier := by
        have h1 : v x = (v x - x) + x := by abel
        rw [h1]
        exact add_mem ((t.rootLattice ht).le_dualCarrier (ihv.2.1 x hx)) hx
      have hsplit : (u * v) x - x = (u (v x) - v x) + (v x - x) := by
        change u (v x) - x = _
        abel
      rw [hsplit]
      exact add_mem (ihu.2.1 (v x) hvx) (ihv.2.1 x hx)
    · have hux : u⁻¹ x ∈ (t.rootLattice ht).dualCarrier := by
        have h1 : u⁻¹ x = (u⁻¹ x - x) + x := by abel
        rw [h1]
        exact add_mem ((t.rootLattice ht).le_dualCarrier (ihu.2.2 x hx)) hx
      have hsplit : (u * v)⁻¹ x - x = (v⁻¹ (u⁻¹ x) - u⁻¹ x) + (u⁻¹ x - x) := by
        rw [_root_.mul_inv_rev]
        change v⁻¹ (u⁻¹ x) - x = _
        abel
      rw [hsplit]
      exact add_mem (ihv.2.2 (u⁻¹ x) hux) (ihu.2.2 x hx)
  | inv u _ ihu =>
    refine ⟨fun x y ↦ ?_, ihu.2.2, fun x hx ↦ by simpa using ihu.2.1 x hx⟩
    have h := ihu.1 (u⁻¹ x) (u⁻¹ y)
    have h1 : u (u⁻¹ x) = x := u.apply_symm_apply x
    have h2 : u (u⁻¹ y) = y := u.apply_symm_apply y
    rw [h1, h2] at h
    exact h.symm

private noncomputable def rootLatticeInvariantFormFlip
    (t : DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) :
    (t.rationalRootSystem hv).flip.InvariantForm where
  form := (t.rootLattice ht).form
  symm := ⟨fun x y ↦ (t.rootLattice ht).isSymm.eq x y⟩
  ne_zero k := by
    change (t.rootLattice ht).form ((t.rationalRootSystem hv).coroot k)
      ((t.rationalRootSystem hv).coroot k) ≠ 0
    rw [coroot_rationalRootSystem_eq_rootLatticeRoot t ht hv k]
    have h := t.norm_rootLatticeRoot ht hv k
    rw [norm_apply] at h
    rw [h]
    norm_num
  isOrthogonal_reflection k := by
    intro x y
    exact coreflection_preserves_rootLattice_form t ht hv k x y

private lemma flip_height_eq_height
    (t : DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) (k : Fin t.numRoots) :
    (t.rationalBase hv).flip.height k = (t.rationalBase hv).height k := by
  classical
  set P := t.rationalRootSystem hv
  set b := t.rationalBase hv
  have hsum_root : P.root k = ∑ s ∈ b.support,
      (if h : s ∈ b.support then
        (t.simplyConnectedRootDatum hv).coroot k
          ((t.simpleSupportEquiv hv).symm ⟨s, h⟩) else 0) • P.root s := by
    have h1 := t.root_eq_sum_coroot_smul_root_simpleIndex hv ht k
    have hrat : P.root k = ∑ i : Fin t.rank,
        (t.simplyConnectedRootDatum hv).coroot k i • P.root (t.simpleIndex hv i) := by
      ext j
      have hj := congrFun h1 j
      have hq := congrArg (fun z : ℤ ↦ (z : ℚ)) hj
      simp only [Finset.sum_apply, zsmul_eq_mul, Int.cast_sum] at hq
      rw [Finset.sum_apply, DynkinType.root_rationalRootSystem, hq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [P, DynkinType.root_rationalRootSystem]
    rw [hrat, ← Finset.sum_coe_sort b.support]
    refine Fintype.sum_equiv (t.simpleSupportEquiv hv) _ _ fun i ↦ ?_
    have hi : ((t.simpleSupportEquiv hv) i : Fin t.numRoots) = t.simpleIndex hv i :=
      DynkinType.coe_simpleSupportEquiv t hv i
    have hmem : ((t.simpleSupportEquiv hv) i : Fin t.numRoots) ∈ b.support :=
      ((t.simpleSupportEquiv hv) i).property
    simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    rw [hi]
  have hsum_coroot : P.coroot k = ∑ s ∈ b.flip.support,
      (if h : s ∈ b.support then
        (t.simplyConnectedRootDatum hv).coroot k
          ((t.simpleSupportEquiv hv).symm ⟨s, h⟩) else 0) • P.coroot s := by
    have hrat : P.coroot k = ∑ i : Fin t.rank,
        (t.simplyConnectedRootDatum hv).coroot k i • P.coroot (t.simpleIndex hv i) := by
      ext j
      rw [Finset.sum_apply, DynkinType.coroot_rationalRootSystem]
      have hterm (i : Fin t.rank) :
          ((t.simplyConnectedRootDatum hv).coroot k i • P.coroot (t.simpleIndex hv i)) j =
            if i = j then ((t.simplyConnectedRootDatum hv).coroot k i : ℚ) else 0 := by
        rw [Pi.smul_apply, zsmul_eq_mul]
        change ((t.simplyConnectedRootDatum hv).coroot k i : ℚ) *
          (t.rationalRootSystem hv).coroot (t.simpleIndex hv i) j = _
        rw [DynkinType.coroot_rationalRootSystem_simpleIndex, Pi.single_apply]
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      simp [hterm]
    rw [hrat]
    have hsupp : b.flip.support = b.support := rfl
    rw [hsupp, ← Finset.sum_coe_sort b.support]
    refine Fintype.sum_equiv (t.simpleSupportEquiv hv) _ _ fun i ↦ ?_
    have hi : ((t.simpleSupportEquiv hv) i : Fin t.numRoots) = t.simpleIndex hv i :=
      DynkinType.coe_simpleSupportEquiv t hv i
    have hmem : ((t.simpleSupportEquiv hv) i : Fin t.numRoots) ∈ b.support :=
      ((t.simpleSupportEquiv hv) i).property
    simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    rw [hi]
  rw [RootPairing.Base.height_eq_sum hsum_root, RootPairing.Base.height_eq_sum hsum_coroot]
  rfl

private lemma dualCoxeterNumber_mul_rank_eq_numRoots
    (t : DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) :
    have : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t hv
    (t.rationalBase hv).dualCoxeterNumber * (t.rank : ℤ) = (t.numRoots : ℤ) := by
  have : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t hv
  set P := t.rationalRootSystem hv
  set b := t.rationalBase hv
  set B := rootLatticeInvariantFormFlip t ht hv
  set C := P.flip.toInvariantForm
  have hC_θ : C.form (P.flip.root b.highestRoot) (P.flip.root b.highestRoot) =
      (2 * (b.dualCoxeterNumber : ℚ)) *
        B.form (P.flip.root b.highestRoot) (P.flip.root b.highestRoot) := by
    change P.CorootForm (P.coroot b.highestRoot) (P.coroot b.highestRoot) =
      (2 * (b.dualCoxeterNumber : ℚ)) *
        (t.rootLattice ht).form (P.coroot b.highestRoot) (P.coroot b.highestRoot)
    rw [b.corootForm_coroot_highestRoot, coroot_rationalRootSystem_eq_rootLatticeRoot t ht hv]
    have h2 : (t.rootLattice ht).form (t.rootLatticeRoot ht hv b.highestRoot)
        (t.rootLatticeRoot ht hv b.highestRoot) = 2 := by
      have h := t.norm_rootLatticeRoot ht hv b.highestRoot
      rw [norm_apply] at h
      exact h
    rw [h2]
    ring
  have hscale : P.CorootForm = (2 * (b.dualCoxeterNumber : ℚ)) • (t.rootLattice ht).form :=
    RootPairing.InvariantForm.form_eq_smul_of_apply_root_root_eq B C b.highestRoot hC_θ
  let T : (Fin t.rank → ℚ) → (Fin t.rank → ℚ) := fun x ↦ ∑ k, P.root' k x • P.coroot k
  have hT_eq (x : Fin t.rank → ℚ) : T x = (2 * (b.dualCoxeterNumber : ℚ)) • x := by
    set d := T x - (2 * (b.dualCoxeterNumber : ℚ)) • x
    have hd_orth (y : Fin t.rank → ℚ) : (t.rootLattice ht).form d y = 0 := by
      have hTy : (t.rootLattice ht).form (T x) y = P.CorootForm x y := by
        simp only [T, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          RootPairing.corootForm_apply_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [root'_rationalRootSystem_eq_form_coroot t ht hv k y]
      have hsc : P.CorootForm x y =
          (2 * (b.dualCoxeterNumber : ℚ)) * (t.rootLattice ht).form x y := by
        rw [hscale]
        simp
      simp only [d, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hTy, hsc, sub_self]
    have hpd := t.isPosDef_rootLattice ht
    by_contra hne
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < (t.rootLattice ht).form d d := hpd d hd0
    linarith [hd_orth d]
  have htrace1 : ∑ i : Fin t.rank, T (Pi.single i 1) i =
      2 * (b.dualCoxeterNumber : ℚ) * (t.rank : ℚ) := by
    have hterm (i : Fin t.rank) : T (Pi.single i 1) i = 2 * (b.dualCoxeterNumber : ℚ) := by
      rw [hT_eq (Pi.single i 1)]
      simp
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have htrace2 : ∑ i : Fin t.rank, T (Pi.single i 1) i = 2 * (t.numRoots : ℚ) := by
    simp only [T, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have hinner (k : Fin t.numRoots) :
        ∑ i : Fin t.rank, P.root' k (Pi.single i 1) * P.coroot k i = 2 := by
      have hlin : ∑ i : Fin t.rank, P.coroot k i • (Pi.single i (1 : ℚ) : Fin t.rank → ℚ) =
          P.coroot k := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hcalc : ∑ i : Fin t.rank, P.root' k (Pi.single i 1) * P.coroot k i =
          P.root' k (P.coroot k) := by
        conv_rhs => rw [← hlin]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      rw [hcalc, RootPairing.root'_coroot_eq_pairing, RootPairing.pairing_same]
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hq : (2 : ℚ) * (b.dualCoxeterNumber : ℚ) * (t.rank : ℚ) = 2 * (t.numRoots : ℚ) :=
    htrace1.symm.trans htrace2
  have hq' : (b.dualCoxeterNumber : ℚ) * (t.rank : ℚ) = (t.numRoots : ℚ) := by linarith
  exact_mod_cast hq'

/-- For every irreducible component of a rootful Niemeier lattice, the height of its highest root
plus `1` equals the common Coxeter number `r.coxeterNumber`. -/
theorem height_highestRoot_add_one_eq_coxeterNumber (r : RootfulNiemeierType)
    (i : Fin r.components.length) :
    have : Nonempty (Fin (r.componentType i).numRoots) :=
      nonempty_fin_numRoots _ (r.valid_componentType i)
    ((r.componentType i).rationalBase (r.valid_componentType i)).height
        ((r.componentType i).rationalBase (r.valid_componentType i)).highestRoot + 1 =
      (r.coxeterNumber : ℤ) := by
  have : Nonempty (Fin (r.componentType i).numRoots) :=
    nonempty_fin_numRoots _ (r.valid_componentType i)
  set t := r.componentType i
  set ht := r.isSimplyLaced_componentType i
  set hv := r.valid_componentType i
  have hnum : t.numRoots = t.rank * r.coxeterNumber :=
    r.numRoots_eq_rank_mul_coxeterNumber r.components[i] (List.getElem_mem _)
  have hdcn := dualCoxeterNumber_mul_rank_eq_numRoots t ht hv
  have hrank : (t.rank : ℤ) ≠ 0 := by
    have := rank_pos_of_valid t hv
    omega
  have hflip := flip_height_eq_height t ht hv (t.rationalBase hv).highestRoot
  have hdcn_def : (t.rationalBase hv).dualCoxeterNumber =
      (t.rationalBase hv).height (t.rationalBase hv).highestRoot + 1 := by
    rw [RootPairing.Base.dualCoxeterNumber_def, hflip]
  change (t.rationalBase hv).height (t.rationalBase hv).highestRoot + 1 = (r.coxeterNumber : ℤ)
  rw [← hdcn_def]
  have hmul : (t.rationalBase hv).dualCoxeterNumber * (t.rank : ℤ) =
      (r.coxeterNumber : ℤ) * (t.rank : ℤ) := by
    rw [hdcn, hnum]
    push_cast
    ring
  exact mul_right_cancel₀ hrank hmul

end SingleComponent

/-! ## Componentwise Weyl isometries and alcove center on `r.lattice` -/

section NiemeierAlcove

private lemma component_mem_dualCarrier_of_mem_pi_dualCarrier {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (L : ∀ i, IntegralLattice (V i)) {x : ∀ i, V i} (hx : x ∈ (pi L).dualCarrier) (i : ι) :
    x i ∈ (L i).dualCarrier := by
  classical
  rw [dualCarrier, LinearMap.BilinForm.mem_dualSubmodule]
  intro y hy
  have h := (LinearMap.BilinForm.mem_dualSubmodule _).mp hx (Pi.single i y)
    (single_mem_pi_carrier L i hy)
  rwa [pi_form, piForm_single_right] at h

/-- Build a self-isometry of `r.lattice` from componentwise Weyl group elements. -/
noncomputable def niemeierWeylIsometry (r : RootfulNiemeierType)
    (w : ∀ i : Fin r.components.length,
      (Fin (r.componentType i).rank → ℚ) ≃ₗ[ℚ] (Fin (r.componentType i).rank → ℚ))
    (hw : ∀ i, w i ∈ Subgroup.closure
      (Set.range ((r.componentType i).rationalRootSystem (r.valid_componentType i)).coreflection)) :
    Isometry r.lattice r.lattice := by
  let e : (∀ i, Fin (r.componentType i).rank → ℚ) ≃ₗ[ℚ]
      (∀ i, Fin (r.componentType i).rank → ℚ) :=
    LinearEquiv.piCongrRight w
  have hform (x y : ∀ i, Fin (r.componentType i).rank → ℚ) :
      r.lattice.form (e x) (e y) = r.lattice.form x y := by
    rw [r.lattice_form, pi_form, piForm_apply, piForm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (mem_closure_range_coreflection_props _ (r.isSimplyLaced_componentType i)
      (r.valid_componentType i) (hw i)).1 (x i) (y i)
  have hsub (x : ∀ i, Fin (r.componentType i).rank → ℚ) (hx : x ∈ r.lattice.carrier) :
      e x - x ∈ r.rootLattice.carrier := by
    have hxdual : x ∈ r.rootLattice.dualCarrier :=
      r.dualCarrier_lattice_le (r.lattice.le_dualCarrier hx)
    rw [mem_pi_carrier_iff]
    intro i
    have hxi := component_mem_dualCarrier_of_mem_pi_dualCarrier _ hxdual i
    exact (mem_closure_range_coreflection_props _ (r.isSimplyLaced_componentType i)
      (r.valid_componentType i) (hw i)).2.1 (x i) hxi
  have hsub_inv (x : ∀ i, Fin (r.componentType i).rank → ℚ) (hx : x ∈ r.lattice.carrier) :
      e.symm x - x ∈ r.rootLattice.carrier := by
    have hxdual : x ∈ r.rootLattice.dualCarrier :=
      r.dualCarrier_lattice_le (r.lattice.le_dualCarrier hx)
    rw [mem_pi_carrier_iff]
    intro i
    have hxi := component_mem_dualCarrier_of_mem_pi_dualCarrier _ hxdual i
    exact (mem_closure_range_coreflection_props _ (r.isSimplyLaced_componentType i)
      (r.valid_componentType i) (hw i)).2.2 (x i) hxi
  refine ⟨⟨e, hform⟩, ?_⟩
  ext y
  simp only [Submodule.mem_map, LinearEquiv.restrictScalars_toLinearMap,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 : e x = (e x - x) + x := by abel
    rw [h1]
    exact add_mem (r.rootLattice_carrier_le_lattice_carrier (hsub x hx)) hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have h1 : e.symm y = (e.symm y - y) + y := by abel
    rw [h1]
    exact add_mem (r.rootLattice_carrier_le_lattice_carrier (hsub_inv y hy)) hy

/-- Componentwise evaluation of `niemeierWeylIsometry`. -/
@[simp]
theorem niemeierWeylIsometry_apply (r : RootfulNiemeierType)
    (w : ∀ i : Fin r.components.length,
      (Fin (r.componentType i).rank → ℚ) ≃ₗ[ℚ] (Fin (r.componentType i).rank → ℚ))
    (hw : ∀ i, w i ∈ Subgroup.closure
      (Set.range ((r.componentType i).rationalRootSystem (r.valid_componentType i)).coreflection))
    (x : ∀ i, Fin (r.componentType i).rank → ℚ) (i : Fin r.components.length) :
    niemeierWeylIsometry r w hw x i = w i (x i) := by
  rfl

/-- The canonical norm-`2` root of `r.rootLattice` supported in component `i` with index `k`. -/
noncomputable def componentRoot (r : RootfulNiemeierType)
    (i : Fin r.components.length) (k : Fin (r.componentType i).numRoots) :
    ∀ j, Fin (r.componentType j).rank → ℚ :=
  fun j ↦ if h : j = i then
    h ▸ ((r.componentType i).rootLatticeRoot (r.isSimplyLaced_componentType i)
      (r.valid_componentType i) k : Fin (r.componentType i).rank → ℚ)
  else 0

/-- Evaluation of `componentRoot r i k` at its own component `i`. -/
theorem componentRoot_apply_self (r : RootfulNiemeierType)
    (i : Fin r.components.length) (k : Fin (r.componentType i).numRoots) :
    componentRoot r i k i =
      ((r.componentType i).rootLatticeRoot (r.isSimplyLaced_componentType i)
        (r.valid_componentType i) k : Fin (r.componentType i).rank → ℚ) := by
  simp [componentRoot]

/-- Evaluation of `componentRoot r i k` at any distinct component `j ≠ i`. -/
theorem componentRoot_apply_ne (r : RootfulNiemeierType)
    (i j : Fin r.components.length) (k : Fin (r.componentType i).numRoots) (h : j ≠ i) :
    componentRoot r i k j = 0 := by
  simp [componentRoot, h]

/-- Every `componentRoot r i k` lies in `r.rootLattice.carrier`. -/
theorem componentRoot_mem_rootLattice (r : RootfulNiemeierType)
    (i : Fin r.components.length) (k : Fin (r.componentType i).numRoots) :
    componentRoot r i k ∈ r.rootLattice.carrier := by
  rw [mem_pi_carrier_iff]
  intro j
  by_cases h : j = i
  · subst h
    rw [componentRoot_apply_self]
    exact ((r.componentType j).rootLatticeRoot (r.isSimplyLaced_componentType j)
      (r.valid_componentType j) k).property
  · rw [componentRoot_apply_ne r i j k h]
    exact zero_mem _

/-- Pairing `componentRoot r i k` with `x` in `r.lattice` equals evaluating `root' k` at `x i`. -/
theorem form_componentRoot (r : RootfulNiemeierType)
    (i : Fin r.components.length) (k : Fin (r.componentType i).numRoots)
    (x : ∀ j, Fin (r.componentType j).rank → ℚ) :
    r.lattice.form (componentRoot r i k) x =
      ((r.componentType i).rationalRootSystem (r.valid_componentType i)).root' k (x i) := by
  rw [r.lattice_form, pi_form, piForm_apply, Finset.sum_eq_single i]
  · rw [componentRoot_apply_self]
    exact (root'_rationalRootSystem_eq_form_rootLatticeRoot _ _ _ k (x i)).symm
  · intro j _ hji
    rw [componentRoot_apply_ne r i j k hji, map_zero, LinearMap.zero_apply]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Every `componentRoot r i k` has squared norm `2` in `r.lattice`. -/
theorem form_componentRoot_self (r : RootfulNiemeierType)
    (i : Fin r.components.length) (k : Fin (r.componentType i).numRoots) :
    r.lattice.form (componentRoot r i k) (componentRoot r i k) = 2 := by
  rw [form_componentRoot, componentRoot_apply_self,
    ← coroot_rationalRootSystem_eq_rootLatticeRoot, RootPairing.root'_coroot_eq_pairing,
    RootPairing.pairing_same]

/-- Every norm-`2` vector of `r.lattice` is `componentRoot r i k` for some `(i, k)`. -/
theorem exists_componentRoot_eq_of_norm_two (r : RootfulNiemeierType)
    {v : ∀ j, Fin (r.componentType j).rank → ℚ} (hvL : v ∈ r.lattice.carrier)
    (hv2 : r.lattice.form v v = 2) :
    ∃ (i : Fin r.components.length) (k : Fin (r.componentType i).numRoots),
      v = componentRoot r i k := by
  have hvR : v ∈ r.rootLattice.carrier :=
    r.mem_rootLattice_carrier_of_form_self_eq_two hvL hv2
  have hvcomp (j : Fin r.components.length) :
      v j ∈ ((r.componentType j).rootLattice (r.isSimplyLaced_componentType j)).carrier :=
    (mem_pi_carrier_iff _ v).mp hvR j
  have hsum : ∑ j : Fin r.components.length,
      ((r.componentType j).rootLattice (r.isSimplyLaced_componentType j)).form (v j) (v j) = 2 := by
    rw [r.lattice_form, pi_form, piForm_apply] at hv2
    exact hv2
  have hnonneg (j : Fin r.components.length) :
      0 ≤ ((r.componentType j).rootLattice (r.isSimplyLaced_componentType j)).form (v j) (v j) := by
    by_cases h0 : v j = 0
    · simp [h0]
    · exact ((r.componentType j).isPosDef_rootLattice
        (r.isSimplyLaced_componentType j) (v j) h0).le
  have heven (j : Fin r.components.length) :
      v j = 0 ∨
        2 ≤ ((r.componentType j).rootLattice
          (r.isSimplyLaced_componentType j)).form (v j) (v j) := by
    by_cases h0 : v j = 0
    · exact Or.inl h0
    · right
      obtain ⟨m, hm⟩ := ((r.componentType j).isEven_rootLattice
        (r.isSimplyLaced_componentType j)).exists_norm_eq_two_mul ⟨v j, hvcomp j⟩
      rw [norm_apply] at hm
      have hpos : 0 < ((r.componentType j).rootLattice
          (r.isSimplyLaced_componentType j)).form (v j) (v j) :=
        (r.componentType j).isPosDef_rootLattice (r.isSimplyLaced_componentType j) (v j) h0
      have hm_pos : 0 < m := by
        have : (0 : ℚ) < (m : ℚ) := by linarith
        exact_mod_cast this
      have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_pos
      linarith
  have hex : ∃ i : Fin r.components.length, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ j : Fin r.components.length,
        ((r.componentType j).rootLattice (r.isSimplyLaced_componentType j)).form (v j) (v j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
    linarith
  obtain ⟨i, hi⟩ := hex
  have hi_ge : 2 ≤ ((r.componentType i).rootLattice
      (r.isSimplyLaced_componentType i)).form (v i) (v i) :=
    (heven i).resolve_left hi
  have hother (j : Fin r.components.length) (hji : j ≠ i) : v j = 0 := by
    by_contra hj
    have hj_ge : 2 ≤ ((r.componentType j).rootLattice
        (r.isSimplyLaced_componentType j)).form (v j) (v j) :=
      (heven j).resolve_left hj
    have h2le :
        ((r.componentType i).rootLattice (r.isSimplyLaced_componentType i)).form (v i) (v i) +
        ((r.componentType j).rootLattice (r.isSimplyLaced_componentType j)).form (v j) (v j) ≤
        ∑ l : Fin r.components.length,
          ((r.componentType l).rootLattice (r.isSimplyLaced_componentType l)).form (v l) (v l) := by
      have hpair : ({i, j} : Finset (Fin r.components.length)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair fun l _ _ ↦ hnonneg l
      rwa [Finset.sum_pair hji.symm] at hle
    linarith
  have hi_eq : ((r.componentType i).rootLattice (r.isSimplyLaced_componentType i)).norm
      (⟨v i, hvcomp i⟩ :
        ((r.componentType i).rootLattice (r.isSimplyLaced_componentType i)).carrier) = 2 := by
    rw [norm_apply]
    rw [Finset.sum_eq_single i] at hsum
    · exact hsum
    · intro j _ hji
      simp [hother j hji]
    · intro h
      exact absurd (Finset.mem_univ i) h
  obtain ⟨k, hk⟩ := ((r.componentType i).norm_rootLattice_eq_two_iff
    (r.isSimplyLaced_componentType i) (r.valid_componentType i) ⟨v i, hvcomp i⟩).mp hi_eq
  refine ⟨i, k, funext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji
    rw [componentRoot_apply_self]
    exact (congrArg Subtype.val hk).symm
  · rw [componentRoot_apply_ne r i j k hji, hother j hji]

/-- The unique canonical alcove center `z_r` of `r.rootLattice`, where every simple root evaluates
to `1 / r.coxeterNumber`. -/
noncomputable def alcoveCenter (r : RootfulNiemeierType) :
    ∀ i : Fin r.components.length, Fin (r.componentType i).rank → ℚ := fun i ↦
  let t := r.componentType i
  let hv := r.valid_componentType i
  have : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t hv
  ((t.rationalBase hv).exists_forall_root'_eq
    (fun _ ↦ (1 : ℚ) / (r.coxeterNumber : ℚ))).choose

/-- Every simple root evaluates to `1 / r.coxeterNumber` at `alcoveCenter r`. -/
theorem root'_alcoveCenter_simple (r : RootfulNiemeierType)
    (i : Fin r.components.length) {s : Fin (r.componentType i).numRoots}
    (hs : s ∈ ((r.componentType i).rationalBase (r.valid_componentType i)).support) :
    ((r.componentType i).rationalRootSystem (r.valid_componentType i)).root' s
        (alcoveCenter r i) =
      1 / (r.coxeterNumber : ℚ) := by
  have : Nonempty (Fin (r.componentType i).numRoots) :=
    nonempty_fin_numRoots _ (r.valid_componentType i)
  exact (((r.componentType i).rationalBase (r.valid_componentType i)).exists_forall_root'_eq
    (fun _ ↦ (1 : ℚ) / (r.coxeterNumber : ℚ))).choose_spec s hs

/-- Every root `k` evaluates to `height k / r.coxeterNumber` at `alcoveCenter r`. -/
theorem root'_alcoveCenter (r : RootfulNiemeierType)
    (i : Fin r.components.length) (k : Fin (r.componentType i).numRoots) :
    ((r.componentType i).rationalRootSystem (r.valid_componentType i)).root' k
        (alcoveCenter r i) =
      (((r.componentType i).rationalBase (r.valid_componentType i)).height k : ℚ) /
        (r.coxeterNumber : ℚ) := by
  let P := (r.componentType i).rationalRootSystem (r.valid_componentType i)
  let b := (r.componentType i).rationalBase (r.valid_componentType i)
  have h := TauCeti.apply_root_eq_height_zsmul P b
    (P.toLinearMap.flip (alcoveCenter r i)).toAddMonoidHom
    (fun s hs ↦ root'_alcoveCenter_simple r i hs) k
  simpa [P, b, RootPairing.root', zsmul_eq_mul, div_eq_mul_inv] using h

/-- A vector whose pairings with all simple roots equal `1 / r.coxeterNumber` equals
`alcoveCenter r`. -/
theorem eq_alcoveCenter_of_root'_simple_eq (r : RootfulNiemeierType)
    (z : ∀ i : Fin r.components.length, Fin (r.componentType i).rank → ℚ)
    (hz : ∀ i, ∀ s ∈ ((r.componentType i).rationalBase (r.valid_componentType i)).support,
      ((r.componentType i).rationalRootSystem (r.valid_componentType i)).root' s (z i) =
        1 / (r.coxeterNumber : ℚ)) :
    z = alcoveCenter r := by
  funext i
  set t := r.componentType i
  set ht := r.isSimplyLaced_componentType i
  set hv := r.valid_componentType i
  set P := t.rationalRootSystem hv
  set b := t.rationalBase hv
  set d := z i - alcoveCenter r i
  have hsimple (j : Fin t.rank) : (t.rootLattice ht).form (Pi.single j 1) d = 0 := by
    have hs : t.simpleIndex hv j ∈ b.support := by
      rw [← DynkinType.coe_simpleSupportEquiv t hv j]
      exact (t.simpleSupportEquiv hv j).property
    have h1 := hz i (t.simpleIndex hv j) hs
    have h2 := root'_alcoveCenter_simple r i hs
    have h3 : P.root' (t.simpleIndex hv j) d = 0 := by
      rw [map_sub, h1, h2, sub_self]
    rwa [root'_rationalRootSystem_eq_form_coroot t ht hv,
      DynkinType.coroot_rationalRootSystem_simpleIndex] at h3
  have hd_orth : (t.rootLattice ht).form d d = 0 := by
    have hd_sum : d = ∑ j : Fin t.rank, d j • (Pi.single j (1 : ℚ) : Fin t.rank → ℚ) := by
      ext m
      simp [Finset.sum_apply, Pi.single_apply]
    have hsum0 : (t.rootLattice ht).form
        (∑ j : Fin t.rank, d j • (Pi.single j (1 : ℚ) : Fin t.rank → ℚ)) d = 0 := by
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hsimple j, mul_zero]
    rwa [← hd_sum] at hsum0
  by_contra hne
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < (t.rootLattice ht).form d d := (t.isPosDef_rootLattice ht) d hd0
  linarith

end NiemeierAlcove

/-! ## Dual generator for Kneser vector neighbor of `leechLattice` -/

section DualGenerator

/-- Every rational vector `w` of squared norm `2` has a minimal positive order `d ≥ 2` modulo
`leechLattice`. -/
theorem exists_exact_order_of_norm_two {w : Fin 24 → ℚ}
    (hw : leechLattice.form w w = 2) :
    ∃ d : ℕ, 2 ≤ d ∧ (d : ℤ) • w ∈ leechLattice.carrier ∧
      (∀ k : ℕ, 0 < k → k < d → (k : ℤ) • w ∉ leechLattice.carrier) := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ (m : ℤ) • w ∈ leechLattice.carrier := by
    let b := Module.Free.chooseBasis ℤ leechLattice.carrier
    let bQ := b.extendOfIsFullLattice ℚ
    let c := bQ.repr w
    let D : ℕ := ∏ i, (c i).den
    have hDpos : 0 < D := Finset.prod_pos fun i _ ↦ (c i).pos
    refine ⟨D, hDpos, ?_⟩
    have hDmul : ∀ i, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * c i := fun i ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j ↦ (c j).den) (Finset.mem_univ i)
      refine ⟨(q : ℤ) * (c i).num, ?_⟩
      have hden0 : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).pos.ne'
      have hDq : (D : ℚ) = ((c i).den : ℚ) * (q : ℚ) := by exact_mod_cast hq
      have hci : c i = ((c i).num : ℚ) / ((c i).den : ℚ) := (Rat.num_div_den (c i)).symm
      calc (((q : ℤ) * (c i).num : ℤ) : ℚ)
          = ((c i).den : ℚ) * (q : ℚ) * (((c i).num : ℚ) / ((c i).den : ℚ)) := by
            push_cast
            field_simp [hden0]
        _ = (D : ℚ) * c i := by rw [← hDq, ← hci]
    choose z hz using hDmul
    have hw_eq : (D : ℤ) • w = ∑ i, z i • ((b i : leechLattice.carrier) : Fin 24 → ℚ) := by
      have hw_repr : w = ∑ i, c i • bQ i := (bQ.sum_repr w).symm
      conv_lhs => rw [hw_repr]
      rw [← Int.cast_smul_eq_zsmul ℚ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      have hbi : bQ i = ((b i : leechLattice.carrier) : Fin 24 → ℚ) := by
        simp [bQ, Module.Basis.extendOfIsFullLattice_apply]
      have hcoef : ((D : ℤ) : ℚ) * c i = (z i : ℚ) := by
        rw [Int.cast_natCast, hz i]
      rw [hbi, hcoef]
    rw [hw_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (z i) (b i).property
  let d := Nat.find hex
  have hd := Nat.find_spec hex
  have hd_min : ∀ k : ℕ, 0 < k → k < d → (k : ℤ) • w ∉ leechLattice.carrier := by
    intro k hk hkd hmem
    exact Nat.find_min hex hkd ⟨hk, hmem⟩
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    have hw_mem : w ∈ leechLattice.carrier := by
      have h := hd.2
      change (d : ℤ) • w ∈ leechLattice.carrier at h
      rw [hd1, Nat.cast_one, one_zsmul] at h
      exact h
    have hw0 : w ≠ 0 := by
      intro hw0'
      have hw' := hw
      rw [hw0', map_zero] at hw'
      norm_num at hw'
    have h4 := four_le_norm_leechLattice hw_mem hw0
    rw [norm_apply] at h4
    linarith
  exact ⟨d, hd2, hd.2, hd_min⟩

/-- Given `w` of norm `2` and exact order `d` mod `Λ`, there exists `u₀ ∈ Λ` such that
`⟨u₀, w⟩ ≡ 1 / d (mod ℤ)` and `Λ.carrier = vectorNeighborCarrier Λ^{[w]} u₀`. -/
theorem exists_dual_generator_of_exact_order {w : Fin 24 → ℚ}
    (hw : leechLattice.form w w = 2) {d : ℕ} (hd_pos : 0 < d)
    (hd_mem : (d : ℤ) • w ∈ leechLattice.carrier)
    (hd_min : ∀ k : ℕ, 0 < k → k < d → (k : ℤ) • w ∉ leechLattice.carrier) :
    ∃ u₀ ∈ leechLattice.carrier,
      (∃ k : ℤ, leechLattice.form u₀ w = 1 / (d : ℚ) + (k : ℚ)) ∧
      leechLattice.carrier =
        vectorNeighborCarrier (vectorNeighbor leechLattice w ⟨2, by exact_mod_cast hw.symm⟩) u₀ ∧
      kerPairingSubmodule (vectorNeighbor leechLattice w ⟨2, by exact_mod_cast hw.symm⟩) u₀ =
        kerPairingSubmodule leechLattice w := by
  have : NeZero d := ⟨hd_pos.ne'⟩
  set N := vectorNeighbor leechLattice w ⟨2, by exact_mod_cast hw.symm⟩
  have hdw_int (x : leechLattice.carrier) :
      ∃ z : ℤ, (z : ℚ) = (d : ℚ) * leechLattice.form x w := by
    have hmem : leechLattice.form x ((d : ℤ) • w) ∈ (1 : Submodule ℤ ℚ) :=
      leechLattice.form_mem_one x ⟨(d : ℤ) • w, hd_mem⟩
    obtain ⟨z, hz⟩ := Submodule.mem_one.mp hmem
    refine ⟨z, ?_⟩
    have h1 : (z : ℚ) = leechLattice.form x ((d : ℤ) • w) := by
      simpa [eq_intCast] using hz
    rw [h1, map_zsmul, zsmul_eq_mul]
    simp
  choose ψ_val hψ_val using hdw_int
  let ψ : leechLattice.carrier →+ ZMod d :=
    { toFun := fun x ↦ (ψ_val x : ZMod d)
      map_zero' := by
        have h0 : ψ_val 0 = 0 := by
          have h := hψ_val 0
          rw [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, mul_zero] at h
          exact_mod_cast h
        simp [h0]
      map_add' := fun x y ↦ by
        have hadd : ψ_val (x + y) = ψ_val x + ψ_val y := by
          have h1 := hψ_val (x + y)
          have h2 := hψ_val x
          have h3 := hψ_val y
          have hq : (ψ_val (x + y) : ℚ) = (ψ_val x : ℚ) + (ψ_val y : ℚ) := by
            rw [h1, h2, h3]
            simp [map_add, mul_add]
          exact_mod_cast hq
        rw [hadd, Int.cast_add] }
  have hker : ψ.ker = ((kerPairingSubmodule leechLattice w).submoduleOf
      leechLattice.carrier).toAddSubgroup := by
    ext x
    change ψ x = 0 ↔ (x : Fin 24 → ℚ) ∈ kerPairingSubmodule leechLattice w
    rw [mem_kerPairingSubmodule_iff]
    simp only [x.2, true_and, ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have h1 := hψ_val x
      rw [hq] at h1
      push_cast at h1
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      exact mul_left_cancel₀ hd0 (by linarith)
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have h1 := hψ_val x
      rw [← hq] at h1
      exact_mod_cast h1
  have hcard_range : Nat.card ψ.range = d := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv, hker]
    have hidx := relIndex_kerPairingSubmodule_left hd_pos hd_mem hd_min isUnimodular_leechLattice
    rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card] at hidx
    have hsubeq := Submodule.toAddSubgroup_submoduleOf
      (kerPairingSubmodule leechLattice w) leechLattice.carrier
    exact (Nat.card_congr (AddSubgroup.quotientEquivOfEq hsubeq)).trans hidx
  have hsurj : Function.Surjective ψ := by
    have htop : ψ.range = ⊤ := AddSubgroup.eq_top_of_card_eq ψ.range (by
      rw [hcard_range, Nat.card_zmod])
    intro y
    have hy : y ∈ ψ.range := htop ▸ trivial
    exact hy
  obtain ⟨u₀, hu₀⟩ := hsurj 1
  have hu₀_eq : ∃ k : ℤ, leechLattice.form u₀ w = 1 / (d : ℚ) + (k : ℚ) := by
    have hdvd : (d : ℤ) ∣ ψ_val u₀ - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one]
      exact sub_eq_zero.mpr hu₀
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    have h1 := hψ_val u₀
    have h2 : (ψ_val u₀ : ℚ) = 1 + (d : ℚ) * (k : ℚ) := by
      have : ψ_val u₀ = 1 + (d : ℤ) * k := by omega
      exact_mod_cast this
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    field_simp [hd0]
    linarith
  have hkerN : kerPairingSubmodule N u₀ = kerPairingSubmodule leechLattice w := by
    ext x
    rw [mem_kerPairingSubmodule_iff, mem_kerPairingSubmodule_iff]
    constructor
    · rintro ⟨hxN, z, hz⟩
      rw [vectorNeighbor_carrier, mem_vectorNeighborCarrier_iff] at hxN
      rw [vectorNeighbor_form] at hz
      obtain ⟨y, hy, t, rfl⟩ := hxN
      have hyΛ : y ∈ leechLattice.carrier := (mem_kerPairingSubmodule_iff _ _ _).mp hy |>.1
      obtain ⟨zy, hzy⟩ := Submodule.mem_one.mp (leechLattice.form_mem_one ⟨y, hyΛ⟩ u₀)
      obtain ⟨k, hk⟩ := hu₀_eq
      have hdt : (d : ℤ) ∣ t := by
        have hzy' : leechLattice.form y u₀ = (zy : ℚ) := by
          simpa [eq_intCast] using hzy.symm
        have hpair : (z : ℚ) = (zy : ℚ) + (t : ℚ) * (1 / (d : ℚ) + (k : ℚ)) := by
          rw [hz, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul,
            leechLattice.isSymm.eq w u₀, hk, hzy']
        have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        have hmul : (d : ℚ) * ((z : ℚ) - (zy : ℚ) - (t : ℚ) * (k : ℚ)) = (t : ℚ) := by
          field_simp [hd0] at hpair ⊢
          linarith
        refine ⟨z - zy - t * k, ?_⟩
        exact_mod_cast hmul.symm
      obtain ⟨q, rfl⟩ := hdt
      have hdw_ker : (d : ℤ) • w ∈ kerPairingSubmodule leechLattice w := by
        rw [mem_kerPairingSubmodule_iff]
        refine ⟨hd_mem, 2 * (d : ℤ), ?_⟩
        rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, hw]
        push_cast
        ring
      have htw : ((d : ℤ) * q) • w ∈ kerPairingSubmodule leechLattice w := by
        rw [mul_comm, mul_smul]
        exact Submodule.smul_mem _ q hdw_ker
      exact (mem_kerPairingSubmodule_iff _ _ _).mp (add_mem hy htw)
    · intro hx
      have hx_ker : x ∈ kerPairingSubmodule leechLattice w :=
        (mem_kerPairingSubmodule_iff _ _ _).mpr hx
      refine ⟨?_, ?_⟩
      · rw [vectorNeighbor_carrier, vectorNeighborCarrier_def]
        exact Submodule.mem_sup_left hx_ker
      · rw [vectorNeighbor_form]
        obtain ⟨z, hz⟩ := Submodule.mem_one.mp (leechLattice.form_mem_one ⟨x, hx.1⟩ u₀)
        exact ⟨z, by simpa [eq_intCast] using hz⟩
  have hΛeq : leechLattice.carrier = vectorNeighborCarrier N u₀ := by
    rw [vectorNeighborCarrier_def, hkerN]
    refine le_antisymm ?_ (sup_le (kerPairingSubmodule_le_carrier _ _)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr u₀.2)))
    intro x hx
    let m : ℤ := ψ_val ⟨x, hx⟩
    have hdiff : x - m • (u₀ : Fin 24 → ℚ) ∈ kerPairingSubmodule leechLattice w := by
      have hmem : (⟨x, hx⟩ : leechLattice.carrier) - m • u₀ ∈ ψ.ker := by
        rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, hu₀, zsmul_eq_mul, mul_one]
        exact sub_self _
      rw [hker] at hmem
      exact hmem
    have hsplit : x = (x - m • (u₀ : Fin 24 → ℚ)) + m • (u₀ : Fin 24 → ℚ) := by abel
    rw [hsplit]
    exact Submodule.add_mem_sup hdiff (Submodule.mem_span_singleton.mpr ⟨m, rfl⟩)
  exact ⟨u₀, u₀.2, hu₀_eq, hΛeq, hkerN⟩

end DualGenerator

end PaperLib.LinearAlgebra.IntegralLattice.DeepHole
