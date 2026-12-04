module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.CartanSign
public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.HighestWeightLattice
public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.KostantTriangular.Grading
public import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
public import TauCeti.LinearAlgebra.End.Exp

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank-One Fibers and Rational Weyl Automorphisms on `hwtSpace A`

For a generalized Cartan matrix `A : Matrix B B ℤ` (`A i i = 2`, `A i j ≤ 0` for `i ≠ j`,
`A i j = 0 ↔ A j i = 0`) on an index type `B : Type`, this module develops the integer Cartan
weights, locally nilpotent rational Weyl automorphisms, weight reflection, rank-one weight bounds,
finite-dimensional rank-one fibers, integral lattice stability, and finite free rank-one sublattices
on the integrable highest-weight module `hwtSpace A` of highest weight $\rho$.

## Main declarations

* `AlgebraicGeometry.Parahoric.hwtWeight`: the integer Cartan weight `1 - ∑ r, A i r * β r` on
  `hwtDeg A β`.
* `AlgebraicGeometry.Parahoric.hwtWeylOp`: the locally nilpotent rational Weyl automorphism
  `exp(hwtE i) ∘ exp(-hwtF i) ∘ exp(hwtE i)` on `hwtSpace A`.
* `AlgebraicGeometry.Parahoric.cartanAffineStep_nonneg_of_hwtDeg_ne_bot`,
  `AlgebraicGeometry.Parahoric.hwtWeylOp_apply_mem_hwtDeg`,
  `AlgebraicGeometry.Parahoric.le_rankOne_weight_bound_of_hwtDeg_ne_bot`: weight reflection and
  rank-one weight bound.
* `AlgebraicGeometry.Parahoric.hwtRankOneFiber`, `AlgebraicGeometry.Parahoric.hwtRankOneLattice`,
  `AlgebraicGeometry.Parahoric.finite_hwtDeg`,
  `AlgebraicGeometry.Parahoric.finite_hwtRankOneFiber`,
  `AlgebraicGeometry.Parahoric.isNilpotent_hwtE_restrict_rankOneFiber`,
  `AlgebraicGeometry.Parahoric.isNilpotent_hwtF_restrict_rankOneFiber`,
  `AlgebraicGeometry.Parahoric.hwtWeylLatticeEquiv`: finite-dimensional rank-one fibers, global
  nilpotence, integral lattice stability under `hwtWeylOp`, and finite free rank-one sublattices.

## Source correspondence

Under standard Lean axioms, representation-theoretic infrastructure supporting
`PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormality`
(`\label{subsec:pf-schubert-normality}`).
-/

public section

namespace AlgebraicGeometry.Parahoric

open TauCeti PaperLib.LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Cartan Weights -/

section Weight

variable {B : Type} (A : Matrix B B ℤ)

/-- The integer `H_i`-eigenvalue `1 - ∑ r ∈ β.support, A i r * (β r : ℤ)` on the multidegree
component `hwtDeg A β`. -/
noncomputable def hwtWeight (i : B) (β : B →₀ ℕ) : ℤ :=
  1 - ∑ r ∈ β.support, A i r * (β r : ℤ)

/-- Definitional unfolding of `hwtWeight`. -/
theorem hwtWeight_def (i : B) (β : B →₀ ℕ) :
    hwtWeight A i β = 1 - ∑ r ∈ β.support, A i r * (β r : ℤ) := by
  rw [hwtWeight]

/-- `hwtWeight A i β` equals the affine pairing of row `i` of `A` with `natToIntRootDeg β`. -/
theorem hwtWeight_eq_natToIntRootDeg (i : B) (β : B →₀ ℕ) :
    hwtWeight A i β =
      1 - ∑ r ∈ (natToIntRootDeg β).support, A i r * (natToIntRootDeg β) r := by
  rw [hwtWeight_def]
  have hsupp : (natToIntRootDeg β).support = β.support := by
    ext r
    simp only [Finsupp.mem_support_iff, natToIntRootDeg_apply, ne_eq, Nat.cast_eq_zero]
  rw [hsupp]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by rw [natToIntRootDeg_apply]

/-- On `hwtDeg A β`, `hwtH A i` acts by scalar multiplication by `(hwtWeight A i β : ℚ)`. -/
theorem hwtH_apply_of_mem_hwtDeg_weight (i : B) {β : B →₀ ℕ} {v : hwtSpace A (fun _ ↦ 1)}
    (hv : v ∈ hwtDeg A (fun _ ↦ 1) β) :
    hwtH A (fun _ ↦ 1) i v = (hwtWeight A i β : ℚ) • v := by
  rw [hwtH_apply_of_mem_hwtDeg A (fun _ ↦ 1) i hv, hwtWeight_def]
  congr 3
  rw [Finsupp.sum]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- The `hwtWeight` at degree `0` is `1`. -/
@[simp]
theorem hwtWeight_zero (i : B) : hwtWeight A i 0 = 1 := by
  simp [hwtWeight_def]

/-- Adding a simple root `single j n` shifts `hwtWeight A i` by `-A i j * n`. -/
theorem hwtWeight_add_single (i j : B) (β : B →₀ ℕ) (n : ℕ) :
    hwtWeight A i (β + Finsupp.single j n) = hwtWeight A i β - A i j * (n : ℤ) := by
  rw [hwtWeight_def, hwtWeight_def]
  have hadd : ∑ r ∈ (β + Finsupp.single j n).support, A i r * ((β + Finsupp.single j n) r : ℤ) =
      (∑ r ∈ β.support, A i r * (β r : ℤ)) + A i j * (n : ℤ) := by
    change (β + Finsupp.single j n).sum (fun r c ↦ A i r * (c : ℤ)) =
      β.sum (fun r c ↦ A i r * (c : ℤ)) + A i j * (n : ℤ)
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
      Finsupp.sum_single_index (by simp)]
  rw [hadd]
  ring

/-- `hwtWeight A i β` separated into the `i`-th coordinate and the remaining coordinates. -/
theorem hwtWeight_eq_sub_erase [DecidableEq B] (hdiag : ∀ i, A i i = 2) (i : B) (β : B →₀ ℕ) :
    hwtWeight A i β =
      (1 - ∑ r ∈ β.support.erase i, A i r * (β r : ℤ)) - 2 * (β i : ℤ) := by
  rw [hwtWeight_def]
  by_cases hi : i ∈ β.support
  · rw [← Finset.add_sum_erase _ _ hi, hdiag i]; ring
  · rw [Finset.erase_eq_of_notMem hi, Finsupp.notMem_support_iff.mp hi]; simp

end Weight

/-! ### 2. Rational Weyl Automorphism, Weight Reflection, and Rank-One Bound -/

section RationalWeylOp

variable {B : Type} (A : Matrix B B ℤ)

/-- Every negated lowering operator `-hwtF A i` acts locally nilpotently on `hwtSpace A`. -/
theorem exists_neg_hwtF_pow_apply_eq_zero (i : B) (v : hwtSpace A (fun _ ↦ 1)) :
    ∃ n : ℕ, ((-hwtF A (fun _ ↦ 1) i) ^ n) v = 0 := by
  obtain ⟨n, hn⟩ := exists_hwtF_pow_apply_eq_zero A (fun _ ↦ 1) i v
  exact ⟨n, by rwa [Module.End.neg_pow_apply_eq_zero_iff]⟩

/-- The locally nilpotent rational Weyl automorphism `exp(E_i) ∘ exp(-F_i) ∘ exp(E_i)` on
`hwtSpace A`. -/
noncomputable def hwtWeylOp
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) :
    hwtSpace A (fun _ ↦ 1) ≃ₗ[ℚ] hwtSpace A (fun _ ↦ 1) :=
  (Module.End.locallyNilpotentExp (hwtE A (fun _ ↦ 1) hdiag hoff hsymm i)
      (exists_hwtE_pow_apply_eq_zero A (fun _ ↦ 1) hdiag hoff hsymm i)).trans
    ((Module.End.locallyNilpotentExp (-hwtF A (fun _ ↦ 1) i)
        (exists_neg_hwtF_pow_apply_eq_zero A i)).trans
      (Module.End.locallyNilpotentExp (hwtE A (fun _ ↦ 1) hdiag hoff hsymm i)
        (exists_hwtE_pow_apply_eq_zero A (fun _ ↦ 1) hdiag hoff hsymm i)))

/-- Evaluation of `hwtWeylOp` as the threefold composite of locally nilpotent exponentials. -/
theorem hwtWeylOp_apply
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) (v : hwtSpace A (fun _ ↦ 1)) :
    hwtWeylOp A hdiag hoff hsymm i v =
      Module.End.locallyNilpotentExp (hwtE A (fun _ ↦ 1) hdiag hoff hsymm i)
          (exists_hwtE_pow_apply_eq_zero A (fun _ ↦ 1) hdiag hoff hsymm i)
        (Module.End.locallyNilpotentExp (-hwtF A (fun _ ↦ 1) i)
            (exists_neg_hwtF_pow_apply_eq_zero A i)
          (Module.End.locallyNilpotentExp (hwtE A (fun _ ↦ 1) hdiag hoff hsymm i)
            (exists_hwtE_pow_apply_eq_zero A (fun _ ↦ 1) hdiag hoff hsymm i) v)) := by
  rw [hwtWeylOp]; rfl

/-- Evaluation of `(hwtWeylOp ... i).symm` as `exp(-E_i) ∘ exp(F_i) ∘ exp(-E_i)`. -/
theorem hwtWeylOp_symm_apply
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) (v : hwtSpace A (fun _ ↦ 1)) :
    (hwtWeylOp A hdiag hoff hsymm i).symm v =
      (Module.End.locallyNilpotentExp (hwtE A (fun _ ↦ 1) hdiag hoff hsymm i)
          (exists_hwtE_pow_apply_eq_zero A (fun _ ↦ 1) hdiag hoff hsymm i)).symm
        ((Module.End.locallyNilpotentExp (-hwtF A (fun _ ↦ 1) i)
            (exists_neg_hwtF_pow_apply_eq_zero A i)).symm
          ((Module.End.locallyNilpotentExp (hwtE A (fun _ ↦ 1) hdiag hoff hsymm i)
            (exists_hwtE_pow_apply_eq_zero A (fun _ ↦ 1) hdiag hoff hsymm i)).symm v)) := by
  rw [hwtWeylOp]; rfl

private theorem locallyNilpotentExp_apply_eq_exp_restrict_rat {V : Type*} [AddCommGroup V]
    [Module ℚ V] (f : Module.End ℚ V) (hf : ∀ v, ∃ n, (f ^ n) v = 0)
    {W : Submodule ℚ V} (hW : ∀ v ∈ W, f v ∈ W)
    (hnil : IsNilpotent (f.restrict hW)) (v : W) :
    Module.End.locallyNilpotentExp f hf (v : V) =
      (IsNilpotent.exp (f.restrict hW) v : V) := by
  obtain ⟨n, hn⟩ := hnil
  have hrat : f.toAddMonoidHom.toRatLinearMap = f := by ext x; rfl
  have hW' : ∀ v ∈ W, f.toAddMonoidHom.toRatLinearMap v ∈ W := fun x hx ↦ by
    rw [hrat]; exact hW x hx
  have hreq : f.toAddMonoidHom.toRatLinearMap.restrict hW' = f.restrict hW := by
    ext x; simp [hrat]
  have hn' : f.toAddMonoidHom.toRatLinearMap.restrict hW' ^ n = 0 := by rwa [hreq]
  rw [Module.End.locallyNilpotentExp_apply_eq_exp_restrict f hf hW' hn' v, hreq]

/-- On any subspace `W ≤ hwtSpace A` stable under `hwtE i` and `hwtF i` on which their restrictions
are nilpotent, `hwtWeylOp` coincides with `TauCeti.weylUnit` of the restricted operators. -/
theorem hwtWeylOp_apply_eq_weylUnit_restrict
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {W : Submodule ℚ (hwtSpace A (fun _ ↦ 1))}
    (hWE : ∀ v ∈ W, hwtE A (fun _ ↦ 1) hdiag hoff hsymm i v ∈ W)
    (hWF : ∀ v ∈ W, hwtF A (fun _ ↦ 1) i v ∈ W)
    (hEnil : IsNilpotent ((hwtE A (fun _ ↦ 1) hdiag hoff hsymm i).restrict hWE))
    (hFnil : IsNilpotent ((hwtF A (fun _ ↦ 1) i).restrict hWF)) (v : W) :
    hwtWeylOp A hdiag hoff hsymm i (v : hwtSpace A (fun _ ↦ 1)) =
      (((TauCeti.weylUnit hEnil hFnil : (Module.End ℚ W)ˣ) : Module.End ℚ W) v :
        hwtSpace A (fun _ ↦ 1)) := by
  have hWnegF : ∀ x ∈ W, (-hwtF A (fun _ ↦ 1) i) x ∈ W := fun x hx ↦ W.neg_mem (hWF x hx)
  have hnegEq : (-hwtF A (fun _ ↦ 1) i).restrict hWnegF =
      -((hwtF A (fun _ ↦ 1) i).restrict hWF) := by ext x; rfl
  have hnegFnil : IsNilpotent ((-hwtF A (fun _ ↦ 1) i).restrict hWnegF) := by
    rw [hnegEq]; exact hFnil.neg
  rw [hwtWeylOp_apply,
    locallyNilpotentExp_apply_eq_exp_restrict_rat _ _ hWE hEnil v,
    locallyNilpotentExp_apply_eq_exp_restrict_rat _ _ hWnegF hnegFnil _,
    locallyNilpotentExp_apply_eq_exp_restrict_rat _ _ hWE hEnil _,
    hnegEq, TauCeti.coe_weylUnit, mul_apply_eq_comp, mul_apply_eq_comp]

/-- On any subspace `W ≤ hwtSpace A` stable under `hwtE i` and `hwtF i` on which their restrictions
are nilpotent, `(hwtWeylOp ... i).symm` coincides with `(TauCeti.weylUnit)⁻¹`. -/
theorem hwtWeylOp_symm_apply_eq_inv_weylUnit_restrict
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {W : Submodule ℚ (hwtSpace A (fun _ ↦ 1))}
    (hWE : ∀ v ∈ W, hwtE A (fun _ ↦ 1) hdiag hoff hsymm i v ∈ W)
    (hWF : ∀ v ∈ W, hwtF A (fun _ ↦ 1) i v ∈ W)
    (hEnil : IsNilpotent ((hwtE A (fun _ ↦ 1) hdiag hoff hsymm i).restrict hWE))
    (hFnil : IsNilpotent ((hwtF A (fun _ ↦ 1) i).restrict hWF)) (v : W) :
    (hwtWeylOp A hdiag hoff hsymm i).symm (v : hwtSpace A (fun _ ↦ 1)) =
      ((((TauCeti.weylUnit hEnil hFnil)⁻¹ : (Module.End ℚ W)ˣ) : Module.End ℚ W) v :
        hwtSpace A (fun _ ↦ 1)) := by
  have hWnegE : ∀ x ∈ W, (-hwtE A (fun _ ↦ 1) hdiag hoff hsymm i) x ∈ W :=
    fun x hx ↦ W.neg_mem (hWE x hx)
  have hnegEq : (-hwtE A (fun _ ↦ 1) hdiag hoff hsymm i).restrict hWnegE =
      -((hwtE A (fun _ ↦ 1) hdiag hoff hsymm i).restrict hWE) := by ext x; rfl
  have hnegEnil : IsNilpotent ((-hwtE A (fun _ ↦ 1) hdiag hoff hsymm i).restrict hWnegE) := by
    rw [hnegEq]; exact hEnil.neg
  rw [hwtWeylOp_symm_apply, Module.End.locallyNilpotentExp_symm,
    Module.End.locallyNilpotentExp_symm]
  have hnegneg : -(-hwtF A (fun _ ↦ 1) i) = hwtF A (fun _ ↦ 1) i := neg_neg _
  have hFexp : ∀ x : W,
      Module.End.locallyNilpotentExp (-(-hwtF A (fun _ ↦ 1) i))
          (by simpa only [Module.End.neg_pow_apply_eq_zero_iff] using
            exists_neg_hwtF_pow_apply_eq_zero A i) (x : hwtSpace A (fun _ ↦ 1)) =
        (IsNilpotent.exp ((hwtF A (fun _ ↦ 1) i).restrict hWF) x :
          hwtSpace A (fun _ ↦ 1)) := fun x ↦ by
    have hWF' : ∀ y ∈ W, (-(-hwtF A (fun _ ↦ 1) i)) y ∈ W :=
      fun y hy ↦ by rw [hnegneg]; exact hWF y hy
    have hEq' : (-(-hwtF A (fun _ ↦ 1) i)).restrict hWF' = (hwtF A (fun _ ↦ 1) i).restrict hWF := by
      ext y; simp [hnegneg]
    have hnil' : IsNilpotent ((-(-hwtF A (fun _ ↦ 1) i)).restrict hWF') := by rwa [hEq']
    rw [locallyNilpotentExp_apply_eq_exp_restrict_rat _ _ hWF' hnil' x, hEq']
  rw [locallyNilpotentExp_apply_eq_exp_restrict_rat _ _ hWnegE hnegEnil v,
    hFexp _,
    locallyNilpotentExp_apply_eq_exp_restrict_rat _ _ hWnegE hnegEnil _,
    hnegEq, TauCeti.coe_inv_weylUnit, mul_apply_eq_comp, mul_apply_eq_comp]

/-- Global nilpotence of a locally nilpotent operator on a finitely generated `ℚ`-subspace. -/
theorem isNilpotent_restrict_of_finite {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : Module.End ℚ V) (hf : ∀ v, ∃ n, (f ^ n) v = 0)
    {W : Submodule ℚ V} [Module.Finite ℚ W] (hW : ∀ v ∈ W, f v ∈ W) :
    IsNilpotent (f.restrict hW) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℚ) (M := W)
  choose deg hdeg using fun x : W ↦ hf (x : V)
  let N : ℕ := S.sup deg
  refine ⟨N, ?_⟩
  have hpow : ∀ (k : ℕ) (x : W), ((f.restrict hW ^ k) x : V) = (f ^ k) (x : V) := fun k x ↦ by
    rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply]
  have hker : (⊤ : Submodule ℚ W) ≤ LinearMap.ker (f.restrict hW ^ N) := by
    rw [← hS, Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    apply Subtype.ext
    rw [hpow N x, Submodule.coe_zero]
    exact Module.End.pow_map_zero_of_le (Finset.le_sup hx) (hdeg x)
  ext x
  exact congrArg Subtype.val (LinearMap.mem_ker.mp (hker (Submodule.mem_top : x ∈ ⊤)))

/-- Finite supremum of finite submodules is finite. -/
theorem finite_biSup_finset {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (s : Finset ι) (P : ι → Submodule R M) [∀ x, Module.Finite R (P x)] :
    Module.Finite R ↥(⨆ x ∈ s, P x : Submodule R M) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ x ∈ (∅ : Finset ι), P x : Submodule R M) = ⊥ := by simp
    rw [hbot]
    infer_instance
  | @insert a s ha ih =>
    have hEq : (⨆ x ∈ insert a s, P x : Submodule R M) = P a ⊔ (⨆ x ∈ s, P x : Submodule R M) := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    rw [hEq]
    exact Submodule.finite_sup (P a) (⨆ x ∈ s, P x : Submodule R M)

private theorem exists_finite_sl2_subspace
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {β : B →₀ ℕ} (v : hwtSpace A (fun _ ↦ 1))
    (hv : v ∈ hwtDeg A (fun _ ↦ 1) β) :
    ∃ W : Submodule ℚ (hwtSpace A (fun _ ↦ 1)),
      v ∈ W ∧ Module.Finite ℚ W ∧
        (∀ x ∈ W, hwtE A (fun _ ↦ 1) hdiag hoff hsymm i x ∈ W) ∧
        (∀ x ∈ W, hwtF A (fun _ ↦ 1) i x ∈ W) ∧
        (∀ x ∈ W, hwtH A (fun _ ↦ 1) i x ∈ W) := by
  classical
  let e := hwtE A (fun _ ↦ 1) hdiag hoff hsymm i
  let f := hwtF A (fun _ ↦ 1) i
  let h := hwtH A (fun _ ↦ 1) i
  obtain ⟨Ne', hNe'⟩ := exists_hwtE_pow_apply_eq_zero A (fun _ ↦ 1) hdiag hoff hsymm i v
  let Ne := Ne' + 1
  have hNe : (e ^ Ne) v = 0 := Module.End.pow_map_zero_of_le (Nat.le_succ _) hNe'
  choose df hdf using fun a : ℕ ↦ exists_hwtF_pow_apply_eq_zero A (fun _ ↦ 1) i ((e ^ a) v)
  let Nf : ℕ := (Finset.range Ne).sup df + 1
  have hNf : ∀ a < Ne, (f ^ Nf) ((e ^ a) v) = 0 := fun a ha ↦
    Module.End.pow_map_zero_of_le (le_trans (Finset.le_sup (Finset.mem_range.mpr ha))
      (Nat.le_succ _)) (hdf a)
  let gen : Finset (hwtSpace A (fun _ ↦ 1)) :=
    (Finset.range Ne ×ˢ Finset.range Nf).image fun p ↦ (f ^ p.2) ((e ^ p.1) v)
  let W : Submodule ℚ (hwtSpace A (fun _ ↦ 1)) :=
    Submodule.span ℚ (gen : Set (hwtSpace A (fun _ ↦ 1)))
  have hgen_mem : ∀ a < Ne, ∀ b < Nf, (f ^ b) ((e ^ a) v) ∈ W := fun a ha b hb ↦
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩, rfl⟩))
  have hvW : v ∈ W := by simpa using hgen_mem 0 (Nat.succ_pos _) 0 (Nat.succ_pos _)
  have hWfin : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ gen.finite_toSet
  have hdeg_e : ∀ a : ℕ, (e ^ a) v ∈ hwtDeg A (fun _ ↦ 1) (β - Finsupp.single i a) := fun a ↦ by
    induction a with
    | zero => simpa using hv
    | succ a ih =>
      rw [pow_succ', mul_apply_eq_comp]
      have hsub : β - Finsupp.single i (a + 1) = (β - Finsupp.single i a) - Finsupp.single i 1 := by
        ext r; by_cases hri : r = i
        · subst hri; simp; omega
        · simp [hri]
      rw [hsub]; exact hwtE_apply_mem_hwtDeg A (fun _ ↦ 1) hdiag hoff hsymm i ih
  have hdeg_f : ∀ a b : ℕ,
      (f ^ b) ((e ^ a) v) ∈
        hwtDeg A (fun _ ↦ 1) ((β - Finsupp.single i a) + Finsupp.single i b) := fun a b ↦ by
    induction b with
    | zero => simpa using hdeg_e a
    | succ b ih =>
      rw [pow_succ', mul_apply_eq_comp,
        show Finsupp.single i (b + 1) = Finsupp.single i b + Finsupp.single i 1 by
          rw [← Finsupp.single_add], ← add_assoc]
      exact hwtF_apply_mem_hwtDeg A (fun _ ↦ 1) i ih
  have hWH : ∀ x ∈ W, h x ∈ W := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      rw [hwtH_apply_of_mem_hwtDeg_weight A i (hdeg_f a b)]
      exact Submodule.smul_mem _ _ (hgen_mem a (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
        b (Finset.mem_range.mp (Finset.mem_product.mp hp).2))
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have hWF : ∀ x ∈ W, f x ∈ W := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have ha : a < Ne := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have hb : b < Nf := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      rw [← mul_apply_eq_comp, ← pow_succ']
      by_cases hb' : b + 1 < Nf
      · exact hgen_mem a ha (b + 1) hb'
      · rw [show b + 1 = Nf by omega, hNf a ha]; exact zero_mem _
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have hWE_gen : ∀ a < Ne, ∀ b < Nf, e ((f ^ b) ((e ^ a) v)) ∈ W := by
    intro a ha b
    induction b with
    | zero =>
      intro _
      simp only [pow_zero, one_apply_eq_self]
      rw [← mul_apply_eq_comp, ← pow_succ']
      by_cases ha' : a + 1 < Ne
      · simpa using hgen_mem (a + 1) ha' 0 (Nat.succ_pos _)
      · rw [show a + 1 = Ne by omega, hNe]; exact zero_mem _
    | succ b ih =>
      intro hb
      rw [pow_succ', mul_apply_eq_comp]
      have hcomm : e (f ((f ^ b) ((e ^ a) v))) =
          f (e ((f ^ b) ((e ^ a) v))) + h ((f ^ b) ((e ^ a) v)) := by
        have hbr := LinearMap.congr_fun
          ((isSerreSystem_hwt A (fun _ ↦ 1) hdiag hoff hsymm).lie_E_F_self i)
          ((f ^ b) ((e ^ a) v))
        change e (f ((f ^ b) ((e ^ a) v))) - f (e ((f ^ b) ((e ^ a) v))) =
          h ((f ^ b) ((e ^ a) v)) at hbr
        exact eq_add_of_sub_eq' hbr
      rw [hcomm]
      exact add_mem (hWF _ (ih (Nat.lt_of_succ_lt hb)))
        (hWH _ (hgen_mem a ha b (Nat.lt_of_succ_lt hb)))
  have hWE : ∀ x ∈ W, e x ∈ W := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact hWE_gen a (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
        b (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  exact ⟨W, hvW, hWfin, hWE, hWF, hWH⟩

private theorem hwtH_apply_weylUnit_and_inv
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {β : B →₀ ℕ} {v : hwtSpace A (fun _ ↦ 1)}
    (hv : v ∈ hwtDeg A (fun _ ↦ 1) β) :
    hwtH A (fun _ ↦ 1) i (hwtWeylOp A hdiag hoff hsymm i v) =
        (-hwtWeight A i β : ℚ) • hwtWeylOp A hdiag hoff hsymm i v ∧
      hwtH A (fun _ ↦ 1) i ((hwtWeylOp A hdiag hoff hsymm i).symm v) =
        (-hwtWeight A i β : ℚ) • (hwtWeylOp A hdiag hoff hsymm i).symm v := by
  obtain ⟨W, hvW, hWfin, hWE, hWF, hWH⟩ := exists_finite_sl2_subspace A hdiag hoff hsymm i v hv
  have hEnil : IsNilpotent ((hwtE A (fun _ ↦ 1) hdiag hoff hsymm i).restrict hWE) :=
    isNilpotent_restrict_of_finite _
      (exists_hwtE_pow_apply_eq_zero A (fun _ ↦ 1) hdiag hoff hsymm i) hWE
  have hFnil : IsNilpotent ((hwtF A (fun _ ↦ 1) i).restrict hWF) :=
    isNilpotent_restrict_of_finite _ (exists_hwtF_pow_apply_eq_zero A (fun _ ↦ 1) i) hWF
  let hW := (hwtH A (fun _ ↦ 1) i).restrict hWH
  let u := TauCeti.weylUnit hEnil hFnil
  have hveig : hW ⟨v, hvW⟩ = (hwtWeight A i β : ℚ) • (⟨v, hvW⟩ : W) :=
    Subtype.ext (hwtH_apply_of_mem_hwtDeg_weight A i hv)
  have hfrom : ∀ g : (Module.End ℚ W)ˣ,
      (hW = 0 ∨ (g : Module.End ℚ W) * hW = -hW * (g : Module.End ℚ W)) →
      hwtH A (fun _ ↦ 1) i (((g : Module.End ℚ W) ⟨v, hvW⟩ : W) : hwtSpace A (fun _ ↦ 1)) =
        (-hwtWeight A i β : ℚ) •
          (((g : Module.End ℚ W) ⟨v, hvW⟩ : W) : hwtSpace A (fun _ ↦ 1)) := by
    intro g hg
    rcases hg with hH0 | hanti
    · have hEq0 : (hwtWeight A i β : ℚ) • (⟨v, hvW⟩ : W) = 0 := by rw [← hveig, hH0]; rfl
      rcases smul_eq_zero.mp hEq0 with hwt0 | hv0
      · have hres : hW ((g : Module.End ℚ W) ⟨v, hvW⟩) = 0 := by rw [hH0]; rfl
        have hHval :
            hwtH A (fun _ ↦ 1) i
              (((g : Module.End ℚ W) ⟨v, hvW⟩ : W) : hwtSpace A (fun _ ↦ 1)) = 0 :=
          congrArg Subtype.val hres
        rw [hHval, show (-(hwtWeight A i β : ℚ)) = 0 by
          simp only [neg_eq_zero]; exact hwt0, zero_smul]
      · simp [hv0]
    · have happ := LinearMap.congr_fun hanti ⟨v, hvW⟩
      simp only [mul_apply_eq_comp, LinearMap.neg_apply, hveig, map_smul] at happ
      have hres : hW ((g : Module.End ℚ W) ⟨v, hvW⟩) =
          (-(hwtWeight A i β : ℚ)) • (g : Module.End ℚ W) ⟨v, hvW⟩ := by
        rw [neg_smul]
        exact (neg_eq_iff_eq_neg.mpr happ).symm
      exact congrArg Subtype.val hres
  rw [hwtWeylOp_apply_eq_weylUnit_restrict A hdiag hoff hsymm i hWE hWF hEnil hFnil ⟨v, hvW⟩,
    hwtWeylOp_symm_apply_eq_inv_weylUnit_restrict A hdiag hoff hsymm i hWE hWF hEnil hFnil ⟨v, hvW⟩]
  by_cases hH0 : hW = 0
  · exact ⟨hfrom u (Or.inl hH0), hfrom u⁻¹ (Or.inl hH0)⟩
  · have hT : IsSl2Triple hW ((hwtE A (fun _ ↦ 1) hdiag hoff hsymm i).restrict hWE)
        ((hwtF A (fun _ ↦ 1) i).restrict hWF) :=
      { h_ne_zero := hH0
        lie_e_f := by
          ext x
          exact LinearMap.congr_fun
            ((isSerreSystem_hwt A (fun _ ↦ 1) hdiag hoff hsymm).lie_E_F_self i) x
        lie_h_e_nsmul := by
          ext x
          have hbr := LinearMap.congr_fun
            ((isSerreSystem_hwt A (fun _ ↦ 1) hdiag hoff hsymm).lie_H_E i i) x
          rw [hdiag i] at hbr; simpa [hW] using hbr
        lie_h_f_nsmul := by
          ext x
          have hbr := LinearMap.congr_fun
            ((isSerreSystem_hwt A (fun _ ↦ 1) hdiag hoff hsymm).lie_H_F i i) x
          rw [hdiag i] at hbr; simpa [hW] using hbr }
    have hconj := TauCeti.weylUnit_conj_h hT hEnil hFnil
    rw [← TauCeti.coe_weylUnit hEnil hFnil, ← TauCeti.coe_inv_weylUnit hEnil hFnil] at hconj
    have hu : (u : Module.End ℚ W) * hW = -hW * (u : Module.End ℚ W) := by
      change (u : Module.End ℚ W) * hW *
          ((u⁻¹ : (Module.End ℚ W)ˣ) : Module.End ℚ W) = -hW at hconj
      rw [← hconj, mul_assoc, mul_assoc, Units.inv_mul, mul_one]
    have huinv : ((u⁻¹ : (Module.End ℚ W)ˣ) : Module.End ℚ W) * hW =
        -hW * ((u⁻¹ : (Module.End ℚ W)ˣ) : Module.End ℚ W) := by
      have h1 : hW * ((u⁻¹ : (Module.End ℚ W)ˣ) : Module.End ℚ W) =
          -(((u⁻¹ : (Module.End ℚ W)ˣ) : Module.End ℚ W) * hW) := by
        calc hW * ((u⁻¹ : (Module.End ℚ W)ˣ) : Module.End ℚ W)
            = ((u⁻¹ : (Module.End ℚ W)ˣ) : Module.End ℚ W) *
                ((u : Module.End ℚ W) * hW * ((u⁻¹ : (Module.End ℚ W)ˣ) : Module.End ℚ W)) := by
              rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
          _ = ((u⁻¹ : (Module.End ℚ W)ˣ) : Module.End ℚ W) * (-hW) := by rw [hconj]
          _ = -(((u⁻¹ : (Module.End ℚ W)ˣ) : Module.End ℚ W) * hW) := by rw [mul_neg]
      rw [neg_mul]
      exact (neg_eq_iff_eq_neg.mpr h1).symm
    exact ⟨hfrom u (Or.inr hu), hfrom u⁻¹ (Or.inr huinv)⟩

/-- `hwtWeylOp ... i` negates the `hwtH A i`-eigenvalue of any homogeneous vector. -/
theorem hwtH_hwtWeylOp_apply
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {β : B →₀ ℕ} {v : hwtSpace A (fun _ ↦ 1)}
    (hv : v ∈ hwtDeg A (fun _ ↦ 1) β) :
    hwtH A (fun _ ↦ 1) i (hwtWeylOp A hdiag hoff hsymm i v) =
      (-hwtWeight A i β : ℚ) • hwtWeylOp A hdiag hoff hsymm i v :=
  (hwtH_apply_weylUnit_and_inv A hdiag hoff hsymm i hv).1

/-- `(hwtWeylOp ... i).symm` also negates the `hwtH A i`-eigenvalue of any homogeneous vector. -/
theorem hwtH_hwtWeylOp_symm_apply
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {β : B →₀ ℕ} {v : hwtSpace A (fun _ ↦ 1)}
    (hv : v ∈ hwtDeg A (fun _ ↦ 1) β) :
    hwtH A (fun _ ↦ 1) i ((hwtWeylOp A hdiag hoff hsymm i).symm v) =
      (-hwtWeight A i β : ℚ) • (hwtWeylOp A hdiag hoff hsymm i).symm v :=
  (hwtH_apply_weylUnit_and_inv A hdiag hoff hsymm i hv).2

/-- The rank-one fiber `⨆ m : ℕ, hwtDeg A (μ₀ + Finsupp.single i m)` over an off-`i` multidegree
`μ₀`. -/
noncomputable def hwtRankOneFiber (i : B) (μ₀ : B →₀ ℕ) : Submodule ℚ (hwtSpace A (fun _ ↦ 1)) :=
  ⨆ m : ℕ, hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i m)

/-- Definitional unfolding of `hwtRankOneFiber`. -/
theorem hwtRankOneFiber_def (i : B) (μ₀ : B →₀ ℕ) :
    hwtRankOneFiber A i μ₀ = ⨆ m : ℕ, hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i m) := by
  rw [hwtRankOneFiber]

/-- `hwtDeg A β` is contained in `hwtRankOneFiber A i (β.erase i)`. -/
theorem hwtDeg_le_hwtRankOneFiber (i : B) (β : B →₀ ℕ) :
    hwtDeg A (fun _ ↦ 1) β ≤ hwtRankOneFiber A i (β.erase i) := by
  rw [hwtRankOneFiber_def]
  have hβ : β.erase i + Finsupp.single i (β i) = β := Finsupp.erase_add_single i β
  simpa [hβ] using le_iSup (fun m ↦ hwtDeg A (fun _ ↦ 1) (β.erase i + Finsupp.single i m)) (β i)

/-- `hwtRankOneFiber A i μ₀` is stable under `hwtE ... i` whenever `μ₀ i = 0`. -/
theorem hwtE_mem_hwtRankOneFiber
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {μ₀ : B →₀ ℕ} (hμ₀ : μ₀ i = 0)
    {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtRankOneFiber A i μ₀) :
    hwtE A (fun _ ↦ 1) hdiag hoff hsymm i v ∈ hwtRankOneFiber A i μ₀ := by
  classical
  have hle : hwtRankOneFiber A i μ₀ ≤ (hwtRankOneFiber A i μ₀).comap
      (hwtE A (fun _ ↦ 1) hdiag hoff hsymm i) := by
    rw [hwtRankOneFiber_def]
    refine iSup_le fun m x hx ↦ ?_
    rcases m with _ | m
    · have h0 : (μ₀ + Finsupp.single i 0 : B →₀ ℕ) i = 0 := by simp [hμ₀]
      rw [Submodule.mem_comap,
        hwtE_apply_eq_zero_of_mem_hwtDeg A (fun _ ↦ 1) hdiag hoff hsymm i h0 hx]
      exact zero_mem _
    · have hsub :
          (μ₀ + Finsupp.single i (m + 1)) - Finsupp.single i 1 = μ₀ + Finsupp.single i m := by
        ext r; by_cases hri : r = i
        · subst hri; simp
        · simp [hri]
      rw [Submodule.mem_comap]
      exact Submodule.mem_iSup_of_mem m
        (hsub ▸ hwtE_apply_mem_hwtDeg A (fun _ ↦ 1) hdiag hoff hsymm i hx)
  exact hle hv

/-- `hwtRankOneFiber A i μ₀` is stable under `hwtF A i`. -/
theorem hwtF_mem_hwtRankOneFiber (i : B) (μ₀ : B →₀ ℕ)
    {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtRankOneFiber A i μ₀) :
    hwtF A (fun _ ↦ 1) i v ∈ hwtRankOneFiber A i μ₀ := by
  have hle : hwtRankOneFiber A i μ₀ ≤ (hwtRankOneFiber A i μ₀).comap (hwtF A (fun _ ↦ 1) i) := by
    rw [hwtRankOneFiber_def]
    refine iSup_le fun m x hx ↦ ?_
    rw [Submodule.mem_comap]
    have hadd : (μ₀ + Finsupp.single i m) + Finsupp.single i 1 = μ₀ + Finsupp.single i (m + 1) := by
      rw [add_assoc, ← Finsupp.single_add]
    exact Submodule.mem_iSup_of_mem (m + 1) (hadd ▸ hwtF_apply_mem_hwtDeg A (fun _ ↦ 1) i hx)
  exact hle hv

/-- `hwtRankOneFiber A i μ₀` is stable under every Cartan operator `hwtH A j`. -/
theorem hwtH_mem_hwtRankOneFiber (i j : B) (μ₀ : B →₀ ℕ)
    {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtRankOneFiber A i μ₀) :
    hwtH A (fun _ ↦ 1) j v ∈ hwtRankOneFiber A i μ₀ := by
  have hle : hwtRankOneFiber A i μ₀ ≤ (hwtRankOneFiber A i μ₀).comap (hwtH A (fun _ ↦ 1) j) := by
    rw [hwtRankOneFiber_def]
    refine iSup_le fun m x hx ↦ ?_
    rw [Submodule.mem_comap, hwtH_apply_of_mem_hwtDeg_weight A j hx]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem m hx)
  exact hle hv

private theorem locallyNilpotentExp_mem_of_stable {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : Module.End ℚ V) (hf : ∀ v, ∃ n, (f ^ n) v = 0)
    {W : Submodule ℚ V} (hW : ∀ x ∈ W, f x ∈ W) {v : V} (hv : v ∈ W) :
    Module.End.locallyNilpotentExp f hf v ∈ W := by
  obtain ⟨k, hk⟩ := hf v
  rw [Module.End.locallyNilpotentExp_apply_eq_sum f hf hk]
  refine Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ ?_
  have hpow : ∀ m : ℕ, (f ^ m) v ∈ W := fun m ↦ by
    induction m with
    | zero => simpa using hv
    | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact hW _ ih
  exact hpow n

/-- `hwtWeylOp ... i` preserves `hwtRankOneFiber A i μ₀` whenever `μ₀ i = 0`. -/
theorem hwtWeylOp_mem_hwtRankOneFiber
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {μ₀ : B →₀ ℕ} (hμ₀ : μ₀ i = 0)
    {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtRankOneFiber A i μ₀) :
    hwtWeylOp A hdiag hoff hsymm i v ∈ hwtRankOneFiber A i μ₀ := by
  rw [hwtWeylOp_apply]
  refine locallyNilpotentExp_mem_of_stable _ _ (fun x hx ↦
    hwtE_mem_hwtRankOneFiber A hdiag hoff hsymm i hμ₀ hx) ?_
  refine locallyNilpotentExp_mem_of_stable _ _ (fun x hx ↦
    (hwtRankOneFiber A i μ₀).neg_mem (hwtF_mem_hwtRankOneFiber A i μ₀ hx)) ?_
  exact locallyNilpotentExp_mem_of_stable _ _ (fun x hx ↦
    hwtE_mem_hwtRankOneFiber A hdiag hoff hsymm i hμ₀ hx) hv

/-- `(hwtWeylOp ... i).symm` preserves `hwtRankOneFiber A i μ₀` whenever `μ₀ i = 0`. -/
theorem hwtWeylOp_symm_mem_hwtRankOneFiber
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {μ₀ : B →₀ ℕ} (hμ₀ : μ₀ i = 0)
    {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtRankOneFiber A i μ₀) :
    (hwtWeylOp A hdiag hoff hsymm i).symm v ∈ hwtRankOneFiber A i μ₀ := by
  rw [hwtWeylOp_symm_apply, Module.End.locallyNilpotentExp_symm,
    Module.End.locallyNilpotentExp_symm]
  have hnegE : ∀ x ∈ hwtRankOneFiber A i μ₀, (-hwtE A (fun _ ↦ 1) hdiag hoff hsymm i) x ∈
      hwtRankOneFiber A i μ₀ := fun x hx ↦
    (hwtRankOneFiber A i μ₀).neg_mem (hwtE_mem_hwtRankOneFiber A hdiag hoff hsymm i hμ₀ hx)
  have hposF : ∀ x ∈ hwtRankOneFiber A i μ₀,
      (-(-hwtF A (fun _ ↦ 1) i)) x ∈ hwtRankOneFiber A i μ₀ :=
    fun x hx ↦ by rw [neg_neg]; exact hwtF_mem_hwtRankOneFiber A i μ₀ hx
  exact locallyNilpotentExp_mem_of_stable _ _ hnegE
    (locallyNilpotentExp_mem_of_stable _ _ hposF
      (locallyNilpotentExp_mem_of_stable _ _ hnegE hv))

private theorem mem_hwtDeg_of_mem_rankOneFiber_of_hwtH_eq_neg
    (hdiag : ∀ i, A i i = 2) (i : B) (β : B →₀ ℕ)
    {w : hwtSpace A (fun _ ↦ 1)} (hwF : w ∈ hwtRankOneFiber A i (β.erase i))
    (hwH : hwtH A (fun _ ↦ 1) i w = (-hwtWeight A i β : ℚ) • w) :
    (w ≠ 0 → ∀ r : B, 0 ≤ cartanAffineStep A i (natToIntRootDeg β) r) ∧
      ∀ δ : B →₀ ℕ, natToIntRootDeg δ = cartanAffineStep A i (natToIntRootDeg β) →
        w ∈ hwtDeg A (fun _ ↦ 1) δ := by
  classical
  have hdecomp : ∀ x ∈ hwtRankOneFiber A i (β.erase i),
      ∃ S : Finset ℕ, x = ∑ m ∈ S, hwtProj A (fun _ ↦ 1) (β.erase i + Finsupp.single i m) x := by
    intro x hx
    rw [hwtRankOneFiber_def] at hx
    induction hx using Submodule.iSup_induction' with
    | mem m y hy =>
      exact ⟨{m}, by rw [Finset.sum_singleton, hwtProj_apply_of_mem_hwtDeg A (fun _ ↦ 1) hy]⟩
    | zero => exact ⟨∅, by simp⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨S₁, h₁⟩ := ih₁
      obtain ⟨S₂, h₂⟩ := ih₂
      refine ⟨S₁ ∪ S₂, ?_⟩
      have hext : ∀ (z : hwtSpace A (fun _ ↦ 1)) (T₁ T₂ : Finset ℕ),
          z = ∑ m ∈ T₁, hwtProj A (fun _ ↦ 1) (β.erase i + Finsupp.single i m) z →
          z = ∑ m ∈ T₁ ∪ T₂, hwtProj A (fun _ ↦ 1) (β.erase i + Finsupp.single i m) z := by
        intro z T₁ T₂ hz
        conv_lhs => rw [hz]
        refine Finset.sum_subset (Finset.subset_union_left (s₁ := T₁) (s₂ := T₂)) fun m _ hnot ↦ ?_
        rw [hz, map_sum]
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        refine hwtProj_apply_of_mem_hwtDeg_ne A (fun _ ↦ 1) ?_
          (hwtProj_apply_mem_hwtDeg A (fun _ ↦ 1) _ z)
        intro hEq
        have hmn : n = m := by
          have := DFunLike.congr_fun hEq i
          simp only [Finsupp.add_apply, Finsupp.erase_same, Finsupp.single_eq_same,
            zero_add] at this
          exact this
        exact hnot (hmn ▸ hn)
      have hx₁' := hext x₁ S₁ S₂ h₁
      have hx₂' : x₂ =
          ∑ m ∈ S₁ ∪ S₂, hwtProj A (fun _ ↦ 1) (β.erase i + Finsupp.single i m) x₂ := by
        rw [Finset.union_comm]; exact hext x₂ S₂ S₁ h₂
      calc x₁ + x₂
          = (∑ m ∈ S₁ ∪ S₂, hwtProj A (fun _ ↦ 1) (β.erase i + Finsupp.single i m) x₁) +
              (∑ m ∈ S₁ ∪ S₂, hwtProj A (fun _ ↦ 1) (β.erase i + Finsupp.single i m) x₂) := by
            rw [← hx₁', ← hx₂']
        _ = ∑ m ∈ S₁ ∪ S₂, hwtProj A (fun _ ↦ 1) (β.erase i + Finsupp.single i m) (x₁ + x₂) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun m _ ↦ (map_add _ x₁ x₂).symm
  obtain ⟨S, hS⟩ := hdecomp w hwF
  have hproj_zero : ∀ m : ℕ, (m : ℤ) ≠ (β i : ℤ) + hwtWeight A i β →
      hwtProj A (fun _ ↦ 1) (β.erase i + Finsupp.single i m) w = 0 := by
    intro m hm
    have hcomm : hwtProj A (fun _ ↦ 1) (β.erase i + Finsupp.single i m) (hwtH A (fun _ ↦ 1) i w) =
        (hwtWeight A i (β.erase i + Finsupp.single i m) : ℚ) •
          hwtProj A (fun _ ↦ 1) (β.erase i + Finsupp.single i m) w := by
      conv_lhs => rw [hS]
      rw [map_sum, map_sum]
      conv_rhs => rw [hS]
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hwtH_apply_of_mem_hwtDeg_weight A i
        (hwtProj_apply_mem_hwtDeg A (fun _ ↦ 1) _ w), map_smul]
      by_cases hnm : n = m
      · subst hnm
        rw [hwtProj_apply_of_mem_hwtDeg A (fun _ ↦ 1)
          (hwtProj_apply_mem_hwtDeg A (fun _ ↦ 1) _ w)]
      · have hne : β.erase i + Finsupp.single i n ≠ β.erase i + Finsupp.single i m := by
          intro hEq
          have := DFunLike.congr_fun hEq i
          simp only [Finsupp.add_apply, Finsupp.erase_same, Finsupp.single_eq_same,
            zero_add] at this
          exact hnm this
        rw [hwtProj_apply_of_mem_hwtDeg_ne A (fun _ ↦ 1) hne
            (hwtProj_apply_mem_hwtDeg A (fun _ ↦ 1) _ w), smul_zero, smul_zero]
    rw [hwH, map_smul] at hcomm
    have hwt_m : hwtWeight A i (β.erase i + Finsupp.single i m) =
        hwtWeight A i β + 2 * (β i : ℤ) - 2 * (m : ℤ) := by
      have h1 := hwtWeight_add_single A i i (β.erase i) m
      have h2 := hwtWeight_add_single A i i (β.erase i) (β i)
      rw [Finsupp.erase_add_single, hdiag i] at h2
      rw [hdiag i] at h1
      omega
    have hdiff_ne : ((-hwtWeight A i β : ℚ) -
        (hwtWeight A i (β.erase i + Finsupp.single i m) : ℚ)) ≠ 0 := by
      rw [hwt_m]
      intro h0
      have hint : -hwtWeight A i β - (hwtWeight A i β + 2 * (β i : ℤ) - 2 * (m : ℤ)) = 0 := by
        exact_mod_cast h0
      exact hm (by omega)
    have hsub0 : ((-hwtWeight A i β : ℚ) -
        (hwtWeight A i (β.erase i + Finsupp.single i m) : ℚ)) •
          hwtProj A (fun _ ↦ 1) (β.erase i + Finsupp.single i m) w = 0 := by
      rw [sub_smul, hcomm, sub_self]
    exact (smul_eq_zero.mp hsub0).resolve_left hdiff_ne
  constructor
  · intro hw0 r
    rw [cartanAffineStep_def, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      natToIntRootDeg_apply, ← hwtWeight_eq_natToIntRootDeg]
    by_cases hri : r = i
    · subst hri
      rw [Finsupp.single_eq_same, mul_one]
      by_contra hlt; push Not at hlt; apply hw0
      rw [hS]; exact Finset.sum_eq_zero fun m _ ↦ hproj_zero m (by omega)
    · rw [Finsupp.single_eq_of_ne hri, mul_zero, add_zero]; exact Int.natCast_nonneg _
  · intro δ hδ
    have hδi : (δ i : ℤ) = (β i : ℤ) + hwtWeight A i β := by
      have h1 := DFunLike.congr_fun hδ i
      rw [natToIntRootDeg_apply, cartanAffineStep_def, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one, natToIntRootDeg_apply,
        ← hwtWeight_eq_natToIntRootDeg] at h1
      exact h1
    have hδ_eq : δ = β.erase i + Finsupp.single i (δ i) := by
      ext r
      by_cases hri : r = i
      · subst hri; simp
      · have h1 := DFunLike.congr_fun hδ r
        rw [natToIntRootDeg_apply, cartanAffineStep_def, Finsupp.add_apply, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne hri, smul_eq_mul, mul_zero, add_zero,
          natToIntRootDeg_apply] at h1
        simp only [Finsupp.add_apply, Finsupp.erase_ne hri, Finsupp.single_eq_of_ne hri, add_zero]
        exact Int.ofNat.inj h1
    rw [hS]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    by_cases hm : m = δ i
    · subst hm; rw [← hδ_eq]; exact hwtProj_apply_mem_hwtDeg A (fun _ ↦ 1) δ w
    · rw [hproj_zero m (by omega)]; exact zero_mem _

/-- **Weight nonnegativity under `cartanAffineStep`**: if `hwtDeg A β ≠ ⊥`, then
`cartanAffineStep A i (natToIntRootDeg β)` has nonnegative integer coordinates everywhere. -/
theorem cartanAffineStep_nonneg_of_hwtDeg_ne_bot
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {β : B →₀ ℕ} (hβ : hwtDeg A (fun _ ↦ 1) β ≠ ⊥) :
    ∀ r : B, 0 ≤ cartanAffineStep A i (natToIntRootDeg β) r := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ
  have hw0 : hwtWeylOp A hdiag hoff hsymm i v ≠ 0 :=
    (map_ne_zero_iff _ (hwtWeylOp A hdiag hoff hsymm i).injective).mpr hv0
  have hwF : hwtWeylOp A hdiag hoff hsymm i v ∈ hwtRankOneFiber A i (β.erase i) :=
    hwtWeylOp_mem_hwtRankOneFiber A hdiag hoff hsymm i Finsupp.erase_same
      (hwtDeg_le_hwtRankOneFiber A i β hv)
  have hwH := hwtH_hwtWeylOp_apply A hdiag hoff hsymm i hv
  exact (mem_hwtDeg_of_mem_rankOneFiber_of_hwtH_eq_neg A hdiag i β hwF hwH).1 hw0

/-- **Weight reflection for `hwtWeylOp`**: if `v ∈ hwtDeg A β` and
`natToIntRootDeg δ = cartanAffineStep A i (natToIntRootDeg β)`, then
`hwtWeylOp ... i v ∈ hwtDeg A δ`. -/
theorem hwtWeylOp_apply_mem_hwtDeg
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {β δ : B →₀ ℕ}
    (hδ : natToIntRootDeg δ = cartanAffineStep A i (natToIntRootDeg β))
    {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtDeg A (fun _ ↦ 1) β) :
    hwtWeylOp A hdiag hoff hsymm i v ∈ hwtDeg A (fun _ ↦ 1) δ := by
  have hwF : hwtWeylOp A hdiag hoff hsymm i v ∈ hwtRankOneFiber A i (β.erase i) :=
    hwtWeylOp_mem_hwtRankOneFiber A hdiag hoff hsymm i Finsupp.erase_same
      (hwtDeg_le_hwtRankOneFiber A i β hv)
  have hwH := hwtH_hwtWeylOp_apply A hdiag hoff hsymm i hv
  exact (mem_hwtDeg_of_mem_rankOneFiber_of_hwtH_eq_neg A hdiag i β hwF hwH).2 δ hδ

/-- **Weight reflection for `(hwtWeylOp ... i).symm`**: if `v ∈ hwtDeg A β` and
`natToIntRootDeg δ = cartanAffineStep A i (natToIntRootDeg β)`, then
`(hwtWeylOp ... i).symm v ∈ hwtDeg A δ`. -/
theorem hwtWeylOp_symm_apply_mem_hwtDeg
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {β δ : B →₀ ℕ}
    (hδ : natToIntRootDeg δ = cartanAffineStep A i (natToIntRootDeg β))
    {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtDeg A (fun _ ↦ 1) β) :
    (hwtWeylOp A hdiag hoff hsymm i).symm v ∈ hwtDeg A (fun _ ↦ 1) δ := by
  have hwF : (hwtWeylOp A hdiag hoff hsymm i).symm v ∈ hwtRankOneFiber A i (β.erase i) :=
    hwtWeylOp_symm_mem_hwtRankOneFiber A hdiag hoff hsymm i Finsupp.erase_same
      (hwtDeg_le_hwtRankOneFiber A i β hv)
  have hwH := hwtH_hwtWeylOp_symm_apply A hdiag hoff hsymm i hv
  exact (mem_hwtDeg_of_mem_rankOneFiber_of_hwtH_eq_neg A hdiag i β hwF hwH).2 δ hδ

/-- Bundled weight-reflection lemma for a nonzero vector `v ∈ hwtDeg A β`. -/
theorem hwtWeylOp_apply_mem_hwtDeg_of_ne_zero
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {β : B →₀ ℕ} {v : hwtSpace A (fun _ ↦ 1)}
    (hv : v ∈ hwtDeg A (fun _ ↦ 1) β) (hv0 : v ≠ 0) :
    hwtWeylOp A hdiag hoff hsymm i v ≠ 0 ∧
      (∀ r : B, 0 ≤ cartanAffineStep A i (natToIntRootDeg β) r) ∧
      ∃ δ : B →₀ ℕ,
        natToIntRootDeg δ = cartanAffineStep A i (natToIntRootDeg β) ∧
        hwtWeylOp A hdiag hoff hsymm i v ∈ hwtDeg A (fun _ ↦ 1) δ := by
  have hne : hwtDeg A (fun _ ↦ 1) β ≠ ⊥ := fun hbot ↦ hv0 (by rwa [hbot] at hv)
  have hnonneg := cartanAffineStep_nonneg_of_hwtDeg_ne_bot A hdiag hoff hsymm i hne
  let δ : B →₀ ℕ := (cartanAffineStep A i (natToIntRootDeg β)).mapRange Int.toNat rfl
  have hδ : natToIntRootDeg δ = cartanAffineStep A i (natToIntRootDeg β) := by
    ext r; simp only [δ, natToIntRootDeg_apply, Finsupp.mapRange_apply]
    exact Int.toNat_of_nonneg (hnonneg r)
  exact ⟨(map_ne_zero_iff _ (hwtWeylOp A hdiag hoff hsymm i).injective).mpr hv0,
    hnonneg, ⟨δ, hδ, hwtWeylOp_apply_mem_hwtDeg A hdiag hoff hsymm i hδ hv⟩⟩

/-- **Rank-one weight bound (integer form)**: if `hwtDeg A β ≠ ⊥`, then
`(β i : ℤ) ≤ 1 - ∑ r ∈ β.support.erase i, A i r * (β r : ℤ)`. -/
theorem int_le_rankOne_weight_bound_of_hwtDeg_ne_bot [DecidableEq B]
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {β : B →₀ ℕ} (hβ : hwtDeg A (fun _ ↦ 1) β ≠ ⊥) :
    (β i : ℤ) ≤ 1 - ∑ r ∈ β.support.erase i, A i r * (β r : ℤ) := by
  have hi := cartanAffineStep_nonneg_of_hwtDeg_ne_bot A hdiag hoff hsymm i hβ i
  rw [cartanAffineStep_def, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, natToIntRootDeg_apply, ← hwtWeight_eq_natToIntRootDeg,
    hwtWeight_eq_sub_erase A hdiag i β] at hi
  omega

/-- The rank-one upper bound `(1 - ∑ r ∈ β.support.erase i, A i r * (β r : ℤ)).toNat` on the
`i`-th coordinate of any nonzero multidegree piece in the `i`-fiber of `β`. -/
noncomputable def rankOneBound [DecidableEq B] (i : B) (β : B →₀ ℕ) : ℕ :=
  (1 - ∑ r ∈ β.support.erase i, A i r * (β r : ℤ)).toNat

/-- **Rank-one weight bound**: if `hwtDeg A β ≠ ⊥`, then `β i ≤ rankOneBound A i β`. -/
theorem le_rankOne_weight_bound_of_hwtDeg_ne_bot [DecidableEq B]
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {β : B →₀ ℕ} (hβ : hwtDeg A (fun _ ↦ 1) β ≠ ⊥) :
    β i ≤ rankOneBound A i β := by
  have hint := int_le_rankOne_weight_bound_of_hwtDeg_ne_bot A hdiag hoff hsymm i hβ
  rw [rankOneBound]
  omega

/-- `rankOneBound A i` is invariant under changing the `i`-th coordinate of `β`. -/
theorem rankOneBound_add_single [DecidableEq B] (i : B) (μ₀ : B →₀ ℕ) (m : ℕ) :
    rankOneBound A i (μ₀ + Finsupp.single i m) = rankOneBound A i μ₀ := by
  simp only [rankOneBound]
  congr 2
  have hsupp : (μ₀ + Finsupp.single i m).support.erase i = μ₀.support.erase i := by
    ext r
    simp only [Finset.mem_erase, Finsupp.mem_support_iff, Finsupp.add_apply]
    constructor
    · rintro ⟨hri, hne⟩
      refine ⟨hri, ?_⟩
      rwa [Finsupp.single_eq_of_ne hri, add_zero] at hne
    · rintro ⟨hri, hne⟩
      refine ⟨hri, ?_⟩
      rwa [Finsupp.single_eq_of_ne hri, add_zero]
  rw [hsupp]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hri : r ≠ i := (Finset.mem_erase.mp hr).1
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hri, add_zero]

end RationalWeylOp

/-! ### 3. Finite-Dimensionality of Rank-One Fibers and Lattice Stability -/

section RankOneFiber

variable {B : Type} (A : Matrix B B ℤ)
  (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
  (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)

/-- The `ℚ`-span of the integral sublattice `hwtLatticeDeg ... β` equals `hwtDeg A β`. -/
theorem span_rat_hwtLatticeDeg_eq_hwtDeg [DecidableEq B] (β : B →₀ ℕ) :
    Submodule.span ℚ ((fun x : hwtLatticeDeg A hdiag hoff hsymm β ↦
        ((x : hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1))) '' Set.univ) =
      hwtDeg A (fun _ ↦ 1) β := by
  classical
  have := (isInternal_hwtLatticeDeg A hdiag hoff hsymm).chooseDecomposition
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨x, -, rfl⟩
    exact (mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp x.2
  · intro v hv
    have hvL :
        v ∈ Submodule.span ℚ (hwtLattice A hdiag hoff hsymm : Set (hwtSpace A (fun _ ↦ 1))) := by
      rw [span_rat_hwtLattice_eq_top A hdiag hoff hsymm]; trivial
    have hproj :
        ∀ w ∈ Submodule.span ℚ (hwtLattice A hdiag hoff hsymm : Set (hwtSpace A (fun _ ↦ 1))),
        hwtProj A (fun _ ↦ 1) β w ∈
          Submodule.span ℚ ((fun x : hwtLatticeDeg A hdiag hoff hsymm β ↦
            ((x : hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1))) '' Set.univ) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hxL =>
        let lx : hwtLattice A hdiag hoff hsymm := ⟨x, hxL⟩
        have hxsum : x = ∑ γ ∈ (DirectSum.decompose (hwtLatticeDeg A hdiag hoff hsymm) lx).support,
            ((DirectSum.decompose (hwtLatticeDeg A hdiag hoff hsymm) lx γ :
              hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1)) := by
          have h := congrArg Subtype.val
            (DirectSum.sum_support_decompose (hwtLatticeDeg A hdiag hoff hsymm) lx).symm
          simpa [lx, AddSubmonoidClass.coe_finsetSum] using h
        rw [hxsum, map_sum]
        refine Submodule.sum_mem _ fun γ _ ↦ ?_
        have hmem := (mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp
          (DirectSum.decompose (hwtLatticeDeg A hdiag hoff hsymm) lx γ).2
        by_cases hγ : γ = β
        · subst hγ
          rw [hwtProj_apply_of_mem_hwtDeg A (fun _ ↦ 1) hmem]
          exact Submodule.subset_span ⟨DirectSum.decompose (hwtLatticeDeg A hdiag hoff hsymm) lx γ,
            Set.mem_univ _, rfl⟩
        · rw [hwtProj_apply_of_mem_hwtDeg_ne A (fun _ ↦ 1) hγ hmem]
          exact zero_mem _
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    rw [← hwtProj_apply_of_mem_hwtDeg A (fun _ ↦ 1) hv]
    exact hproj v hvL

include hdiag hoff hsymm in
/-- Every multidegree component `hwtDeg A β` is finite-dimensional over `ℚ`. -/
theorem finite_hwtDeg (β : B →₀ ℕ) : Module.Finite ℚ (hwtDeg A (fun _ ↦ 1) β) := by
  classical
  have hfin : Module.Finite ℤ ↥(hwtLatticeDeg A hdiag hoff hsymm β) :=
    instFiniteHwtLatticeDeg A hdiag hoff hsymm β
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := ↥(hwtLatticeDeg A hdiag hoff hsymm β))
  let S' : Finset (hwtDeg A (fun _ ↦ 1) β) :=
    S.image fun x : ↥(hwtLatticeDeg A hdiag hoff hsymm β) ↦
      ⟨((x.1 : hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1)),
        (mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp x.2⟩
  refine Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨S', S'.finite_toSet, ?_⟩)
  rw [eq_top_iff]
  rintro ⟨v, hv⟩ _
  have hv' : v ∈ Submodule.span ℚ ((fun x : hwtLatticeDeg A hdiag hoff hsymm β ↦
      ((x : hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1))) '' Set.univ) := by
    rw [span_rat_hwtLatticeDeg_eq_hwtDeg A hdiag hoff hsymm β]; exact hv
  have hsub : ∀ w ∈ Submodule.span ℚ ((fun x : hwtLatticeDeg A hdiag hoff hsymm β ↦
      ((x : hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1))) '' Set.univ),
      ∃ hw : w ∈ hwtDeg A (fun _ ↦ 1) β,
        (⟨w, hw⟩ : hwtDeg A (fun _ ↦ 1) β) ∈
          Submodule.span ℚ (S' : Set (hwtDeg A (fun _ ↦ 1) β)) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, -, rfl⟩ := hy
      have hxS : x ∈ Submodule.span ℤ (S : Set ↥(hwtLatticeDeg A hdiag hoff hsymm β)) := by
        rw [hS]; trivial
      induction hxS using Submodule.span_induction with
      | mem z hz =>
        refine ⟨(mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp z.2, Submodule.subset_span ?_⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, Finset.mem_coe.mp hz, rfl⟩)
      | zero => exact ⟨zero_mem _, zero_mem _⟩
      | add _ _ _ _ ha hb =>
        obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
        exact ⟨add_mem ha1 hb1, add_mem ha2 hb2⟩
      | smul n a _ ha =>
        obtain ⟨ha1, ha2⟩ := ha
        have hna : (((n • a : hwtLatticeDeg A hdiag hoff hsymm β) :
            hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1)) ∈
            hwtDeg A (fun _ ↦ 1) β := by
          have h1 : (((n • a : hwtLatticeDeg A hdiag hoff hsymm β) :
              hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1)) =
              (n : ℚ) • (((a : hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1))) := by
            simp [Int.cast_smul_eq_zsmul]
          rw [h1]
          exact Submodule.smul_mem _ (n : ℚ) ha1
        refine ⟨hna, ?_⟩
        have hEq : (⟨(((n • a : hwtLatticeDeg A hdiag hoff hsymm β) :
            hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1)), hna⟩ :
              hwtDeg A (fun _ ↦ 1) β) =
            (n : ℚ) • (⟨((a : hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1)), ha1⟩ :
              hwtDeg A (fun _ ↦ 1) β) := by
          apply Subtype.ext; simp [Int.cast_smul_eq_zsmul]
        exact hEq ▸ Submodule.smul_mem _ (n : ℚ) ha2
    | zero => exact ⟨zero_mem _, zero_mem _⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
      exact ⟨add_mem ha1 hb1, add_mem ha2 hb2⟩
    | smul c _ _ ha =>
      obtain ⟨ha1, ha2⟩ := ha
      exact ⟨Submodule.smul_mem _ c ha1, Submodule.smul_mem _ c ha2⟩
  exact (hsub v hv').2

include hdiag hoff hsymm in
/-- Every rank-one fiber `hwtRankOneFiber A i μ₀` (with `μ₀ i = 0`) is a finite supremum of
multidegree components up to `rankOneBound A i μ₀`. -/
theorem hwtRankOneFiber_eq_biSup [DecidableEq B] (i : B) {μ₀ : B →₀ ℕ} (hμ₀ : μ₀ i = 0) :
    hwtRankOneFiber A i μ₀ =
      ⨆ m ∈ Finset.range (rankOneBound A i μ₀ + 1),
        hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i m) := by
  rw [hwtRankOneFiber_def]
  refine le_antisymm ?_
    (iSup₂_le fun m _ ↦ le_iSup (fun n ↦ hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i n)) m)
  refine iSup_le fun m ↦ ?_
  by_cases hbot : hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i m) = ⊥
  · rw [hbot]; exact bot_le
  · have hle := le_rankOne_weight_bound_of_hwtDeg_ne_bot A hdiag hoff hsymm i hbot
    rw [rankOneBound_add_single, Finsupp.add_apply, hμ₀, Finsupp.single_eq_same, zero_add] at hle
    exact le_iSup₂ (f := fun m _ ↦ hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i m)) m
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))

include hdiag hoff hsymm in
/-- Every rank-one fiber `hwtRankOneFiber A i μ₀` (with `μ₀ i = 0`) is finite-dimensional
over `ℚ`. -/
theorem finite_hwtRankOneFiber (i : B) {μ₀ : B →₀ ℕ} (hμ₀ : μ₀ i = 0) :
    Module.Finite ℚ (hwtRankOneFiber A i μ₀) := by
  classical
  rw [hwtRankOneFiber_eq_biSup A hdiag hoff hsymm i hμ₀]
  have : ∀ m : ℕ, Module.Finite ℚ (hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i m)) := fun m ↦
    finite_hwtDeg A hdiag hoff hsymm (μ₀ + Finsupp.single i m)
  exact finite_biSup_finset (Finset.range (rankOneBound A i μ₀ + 1))
    (fun m ↦ hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i m))

include hdiag hoff hsymm in
/-- `hwtE ... i` restricted to a rank-one fiber `hwtRankOneFiber A i μ₀` is globally nilpotent. -/
theorem isNilpotent_hwtE_restrict_rankOneFiber (i : B) {μ₀ : B →₀ ℕ} (hμ₀ : μ₀ i = 0) :
    IsNilpotent ((hwtE A (fun _ ↦ 1) hdiag hoff hsymm i).restrict
      (fun _ hv ↦ hwtE_mem_hwtRankOneFiber A hdiag hoff hsymm i hμ₀ hv)) := by
  have := finite_hwtRankOneFiber A hdiag hoff hsymm i hμ₀
  exact isNilpotent_restrict_of_finite _
    (exists_hwtE_pow_apply_eq_zero A (fun _ ↦ 1) hdiag hoff hsymm i) _

include hdiag hoff hsymm in
/-- `hwtF A i` restricted to a rank-one fiber `hwtRankOneFiber A i μ₀` is globally nilpotent. -/
theorem isNilpotent_hwtF_restrict_rankOneFiber (i : B) {μ₀ : B →₀ ℕ} (hμ₀ : μ₀ i = 0) :
    IsNilpotent ((hwtF A (fun _ ↦ 1) i).restrict
      (fun _ hv ↦ hwtF_mem_hwtRankOneFiber A i μ₀ hv)) := by
  have := finite_hwtRankOneFiber A hdiag hoff hsymm i hμ₀
  exact isNilpotent_restrict_of_finite _ (exists_hwtF_pow_apply_eq_zero A (fun _ ↦ 1) i) _

section Lattice

variable [DecidableEq B]

/-- The integral sublattice of a rank-one fiber `hwtRankOneFiber A i μ₀`. -/
noncomputable def hwtRankOneLattice (i : B) (μ₀ : B →₀ ℕ) :
    Submodule ℤ (hwtRankOneFiber A i μ₀) :=
  (hwtLattice A hdiag hoff hsymm).comap ((hwtRankOneFiber A i μ₀).subtype.restrictScalars ℤ)

/-- Membership in `hwtRankOneLattice` is membership of the underlying vector in `hwtLattice`. -/
@[simp]
theorem mem_hwtRankOneLattice_iff (i : B) (μ₀ : B →₀ ℕ) {v : hwtRankOneFiber A i μ₀} :
    v ∈ hwtRankOneLattice A hdiag hoff hsymm i μ₀ ↔
      (v : hwtSpace A (fun _ ↦ 1)) ∈ hwtLattice A hdiag hoff hsymm := by
  rw [hwtRankOneLattice]; rfl

private theorem locallyNilpotentExp_mem_hwtLattice
    (u : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A))
    (hu : ∀ n : ℕ, Associative.dividedPower n u ∈ TauCeti.serreKostantForm A)
    (f : Module.End ℚ (hwtSpace A (fun _ ↦ 1))) (hf : ∀ v, ∃ k, (f ^ k) v = 0)
    (hfeq : f = hwtRep A hdiag hoff hsymm u ∨ f = -hwtRep A hdiag hoff hsymm u)
    {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtLattice A hdiag hoff hsymm) :
    Module.End.locallyNilpotentExp f hf v ∈ hwtLattice A hdiag hoff hsymm := by
  obtain ⟨k, hk⟩ := hf v
  rw [Module.End.locallyNilpotentExp_apply_eq_sum f hf hk]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  have hdiv : ∀ c : ℤ,
      (n.factorial : ℚ)⁻¹ • (((c : ℚ) • hwtRep A hdiag hoff hsymm u) ^ n) v =
        (c ^ n) • hwtRep A hdiag hoff hsymm (Associative.dividedPower n u) v := fun c ↦ by
    rw [smul_pow, LinearMap.smul_apply, smul_comm, Associative.map_dividedPower,
      Associative.dividedPower_def, LinearMap.smul_apply, ← Int.cast_pow,
      Int.cast_smul_eq_zsmul ℚ]
  rcases hfeq with rfl | rfl
  · have h1 := hdiv 1
    simp only [Int.cast_one, one_smul, one_pow] at h1
    rw [h1]
    exact serreKostantForm_apply_mem_hwtLattice A hdiag hoff hsymm (hu n) hv
  · have h1 := hdiv (-1)
    simp only [Int.cast_neg, Int.cast_one, neg_one_smul] at h1
    rw [h1]
    exact Submodule.smul_mem _ _
      (serreKostantForm_apply_mem_hwtLattice A hdiag hoff hsymm (hu n) hv)

/-- `hwtWeylOp ... i` preserves the integral lattice `hwtLattice`. -/
theorem hwtWeylOp_mem_hwtLattice (i : B) {v : hwtSpace A (fun _ ↦ 1)}
    (hv : v ∈ hwtLattice A hdiag hoff hsymm) :
    hwtWeylOp A hdiag hoff hsymm i v ∈ hwtLattice A hdiag hoff hsymm := by
  rw [hwtWeylOp_apply]
  have hE : ∀ w ∈ hwtLattice A hdiag hoff hsymm,
      Module.End.locallyNilpotentExp (hwtE A (fun _ ↦ 1) hdiag hoff hsymm i)
        (exists_hwtE_pow_apply_eq_zero A (fun _ ↦ 1) hdiag hoff hsymm i) w ∈
        hwtLattice A hdiag hoff hsymm := fun w hw ↦
    locallyNilpotentExp_mem_hwtLattice A hdiag hoff hsymm _
      (TauCeti.dividedPower_serreE_mem A i) _ _ (Or.inl (hwtRep_ι_serreE A hdiag hoff hsymm i).symm)
      hw
  have hF : ∀ w ∈ hwtLattice A hdiag hoff hsymm,
      Module.End.locallyNilpotentExp (-hwtF A (fun _ ↦ 1) i)
        (exists_neg_hwtF_pow_apply_eq_zero A i) w ∈
        hwtLattice A hdiag hoff hsymm := fun w hw ↦
    locallyNilpotentExp_mem_hwtLattice A hdiag hoff hsymm _
      (TauCeti.dividedPower_serreF_mem A i) _ _
      (Or.inr (by rw [hwtRep_ι_serreF A hdiag hoff hsymm i])) hw
  exact hE _ (hF _ (hE v hv))

/-- `(hwtWeylOp ... i).symm` preserves the integral lattice `hwtLattice`. -/
theorem hwtWeylOp_symm_mem_hwtLattice (i : B) {v : hwtSpace A (fun _ ↦ 1)}
    (hv : v ∈ hwtLattice A hdiag hoff hsymm) :
    (hwtWeylOp A hdiag hoff hsymm i).symm v ∈ hwtLattice A hdiag hoff hsymm := by
  rw [hwtWeylOp_symm_apply, Module.End.locallyNilpotentExp_symm,
    Module.End.locallyNilpotentExp_symm]
  have hEneg_nil : ∀ x : hwtSpace A (fun _ ↦ 1),
      ∃ n, ((-hwtE A (fun _ ↦ 1) hdiag hoff hsymm i) ^ n) x = 0 := fun x ↦ by
    obtain ⟨n, hn⟩ := exists_hwtE_pow_apply_eq_zero A (fun _ ↦ 1) hdiag hoff hsymm i x
    exact ⟨n, by rwa [Module.End.neg_pow_apply_eq_zero_iff]⟩
  have hFpos_nil : ∀ x : hwtSpace A (fun _ ↦ 1),
      ∃ n, ((-(-hwtF A (fun _ ↦ 1) i)) ^ n) x = 0 := fun x ↦ by
    obtain ⟨n, hn⟩ := exists_neg_hwtF_pow_apply_eq_zero A i x
    exact ⟨n, by rwa [Module.End.neg_pow_apply_eq_zero_iff]⟩
  have hE : ∀ w ∈ hwtLattice A hdiag hoff hsymm,
      Module.End.locallyNilpotentExp (-hwtE A (fun _ ↦ 1) hdiag hoff hsymm i) hEneg_nil w ∈
        hwtLattice A hdiag hoff hsymm := fun w hw ↦
    locallyNilpotentExp_mem_hwtLattice A hdiag hoff hsymm _
      (TauCeti.dividedPower_serreE_mem A i) _ hEneg_nil
      (Or.inr (by rw [hwtRep_ι_serreE A hdiag hoff hsymm i])) hw
  have hF : ∀ w ∈ hwtLattice A hdiag hoff hsymm,
      Module.End.locallyNilpotentExp (-(-hwtF A (fun _ ↦ 1) i)) hFpos_nil w ∈
        hwtLattice A hdiag hoff hsymm := fun w hw ↦
    locallyNilpotentExp_mem_hwtLattice A hdiag hoff hsymm _
      (TauCeti.dividedPower_serreF_mem A i) _ hFpos_nil
      (Or.inl (by rw [neg_neg, hwtRep_ι_serreF A hdiag hoff hsymm i])) hw
  exact hE _ (hF _ (hE v hv))

/-- The restriction of `hwtWeylOp ... i` to the integral lattice `hwtLattice` as a `ℤ`-linear
automorphism. -/
noncomputable def hwtWeylLatticeEquiv (i : B) :
    hwtLattice A hdiag hoff hsymm ≃ₗ[ℤ] hwtLattice A hdiag hoff hsymm where
  toFun x := ⟨hwtWeylOp A hdiag hoff hsymm i x.1,
    hwtWeylOp_mem_hwtLattice A hdiag hoff hsymm i x.2⟩
  invFun x := ⟨(hwtWeylOp A hdiag hoff hsymm i).symm x.1,
    hwtWeylOp_symm_mem_hwtLattice A hdiag hoff hsymm i x.2⟩
  left_inv x := Subtype.ext ((hwtWeylOp A hdiag hoff hsymm i).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((hwtWeylOp A hdiag hoff hsymm i).apply_symm_apply x.1)
  map_add' x y := Subtype.ext (map_add (hwtWeylOp A hdiag hoff hsymm i) x.1 y.1)
  map_smul' z x := Subtype.ext (map_zsmul (hwtWeylOp A hdiag hoff hsymm i) z x.1)

/-- Coercion of `hwtWeylLatticeEquiv` to `hwtSpace A`. -/
@[simp]
theorem coe_hwtWeylLatticeEquiv_apply (i : B) (x : hwtLattice A hdiag hoff hsymm) :
    ((hwtWeylLatticeEquiv A hdiag hoff hsymm i x : hwtLattice A hdiag hoff hsymm) :
      hwtSpace A (fun _ ↦ 1)) = hwtWeylOp A hdiag hoff hsymm i (x : hwtSpace A (fun _ ↦ 1)) := by
  rw [hwtWeylLatticeEquiv]; rfl

/-- Coercion of `(hwtWeylLatticeEquiv ... i).symm` to `hwtSpace A`. -/
@[simp]
theorem coe_hwtWeylLatticeEquiv_symm_apply (i : B) (x : hwtLattice A hdiag hoff hsymm) :
    (((hwtWeylLatticeEquiv A hdiag hoff hsymm i).symm x : hwtLattice A hdiag hoff hsymm) :
      hwtSpace A (fun _ ↦ 1)) =
      (hwtWeylOp A hdiag hoff hsymm i).symm (x : hwtSpace A (fun _ ↦ 1)) := by
  rw [hwtWeylLatticeEquiv]; rfl

/-- The canonical `ℤ`-linear embedding of `hwtRankOneLattice ... i μ₀` into `hwtLattice`. -/
noncomputable def hwtRankOneLatticeIncl (i : B) (μ₀ : B →₀ ℕ) :
    hwtRankOneLattice A hdiag hoff hsymm i μ₀ →ₗ[ℤ] hwtLattice A hdiag hoff hsymm where
  toFun x :=
    ⟨(x.1 : hwtSpace A (fun _ ↦ 1)), (mem_hwtRankOneLattice_iff A hdiag hoff hsymm i μ₀).mp x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Evaluation of `hwtRankOneLatticeIncl` in `hwtSpace A`. -/
@[simp]
theorem coe_hwtRankOneLatticeIncl (i : B) (μ₀ : B →₀ ℕ)
    (x : hwtRankOneLattice A hdiag hoff hsymm i μ₀) :
    ((hwtRankOneLatticeIncl A hdiag hoff hsymm i μ₀ x : hwtLattice A hdiag hoff hsymm) :
      hwtSpace A (fun _ ↦ 1)) = (x.1 : hwtSpace A (fun _ ↦ 1)) := by
  rw [hwtRankOneLatticeIncl]; rfl

/-- `hwtRankOneLatticeIncl` is injective. -/
theorem hwtRankOneLatticeIncl_injective (i : B) (μ₀ : B →₀ ℕ) :
    Function.Injective (hwtRankOneLatticeIncl A hdiag hoff hsymm i μ₀) := fun _ _ hxy ↦
  Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hxy))

/-- The `m`-th graded piece of `hwtRankOneLattice A hdiag hoff hsymm i μ₀`. -/
noncomputable def hwtRankOneLatticeDeg (i : B) (μ₀ : B →₀ ℕ) (m : ℕ) :
    Submodule ℤ (hwtRankOneLattice A hdiag hoff hsymm i μ₀) :=
  (hwtLatticeDeg A hdiag hoff hsymm (μ₀ + Finsupp.single i m)).comap
    (hwtRankOneLatticeIncl A hdiag hoff hsymm i μ₀)

/-- Membership in `hwtRankOneLatticeDeg ... i μ₀ m`. -/
@[simp]
theorem mem_hwtRankOneLatticeDeg_iff (i : B) (μ₀ : B →₀ ℕ) (m : ℕ)
    {x : hwtRankOneLattice A hdiag hoff hsymm i μ₀} :
    x ∈ hwtRankOneLatticeDeg A hdiag hoff hsymm i μ₀ m ↔
      hwtRankOneLatticeIncl A hdiag hoff hsymm i μ₀ x ∈
        hwtLatticeDeg A hdiag hoff hsymm (μ₀ + Finsupp.single i m) := by
  rw [hwtRankOneLatticeDeg]; rfl

/-- `hwtRankOneLattice ... i μ₀` decomposes internally as the direct sum of its graded pieces
`hwtRankOneLatticeDeg ... i μ₀ m`. -/
theorem isInternal_hwtRankOneLatticeDeg (i : B) {μ₀ : B →₀ ℕ} :
    DirectSum.IsInternal (hwtRankOneLatticeDeg A hdiag hoff hsymm i μ₀) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  let incl := hwtRankOneLatticeIncl A hdiag hoff hsymm i μ₀
  constructor
  · rw [iSupIndep_def]
    intro m
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    apply hwtRankOneLatticeIncl_injective A hdiag hoff hsymm i μ₀
    rw [map_zero]
    have hdisj := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      (isInternal_hwtLatticeDeg A hdiag hoff hsymm) |>.1
    rw [iSupIndep_def] at hdisj
    refine (Submodule.disjoint_def.mp (hdisj (μ₀ + Finsupp.single i m))) (incl x)
      ((mem_hwtRankOneLatticeDeg_iff A hdiag hoff hsymm i μ₀ m).mp hx1) ?_
    have hle : (⨆ (n : ℕ) (_ : n ≠ m), hwtRankOneLatticeDeg A hdiag hoff hsymm i μ₀ n).map incl ≤
        ⨆ (γ : B →₀ ℕ) (_ : γ ≠ μ₀ + Finsupp.single i m), hwtLatticeDeg A hdiag hoff hsymm γ := by
      rw [Submodule.map_iSup]
      refine iSup_le fun n ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun hnm ↦ ?_
      have hne : μ₀ + Finsupp.single i n ≠ μ₀ + Finsupp.single i m := by
        intro hEq
        have := DFunLike.congr_fun hEq i
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
        exact hnm (by omega)
      refine le_trans ?_ (le_iSup₂ (μ₀ + Finsupp.single i n) hne)
      rintro _ ⟨y, hy, rfl⟩
      exact (mem_hwtRankOneLatticeDeg_iff A hdiag hoff hsymm i μ₀ n).mp hy
    exact hle (Submodule.mem_map_of_mem hx2)
  · rw [eq_top_iff]
    rintro ⟨⟨v, hvF⟩, hvL⟩ _
    have := (isInternal_hwtLatticeDeg A hdiag hoff hsymm).chooseDecomposition
    let lv : hwtLattice A hdiag hoff hsymm :=
      ⟨v, (mem_hwtRankOneLattice_iff A hdiag hoff hsymm i μ₀).mp hvL⟩
    let d := DirectSum.decompose (hwtLatticeDeg A hdiag hoff hsymm) lv
    have hproj_mem : ∀ γ ∈ d.support, ∃ m : ℕ, γ = μ₀ + Finsupp.single i m := by
      intro γ hγ
      have hprojEq : hwtProj A (fun _ ↦ 1) γ v =
          ((d γ : hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1)) := by
        have hsum : v = ∑ δ ∈ d.support,
            ((d δ : hwtLattice A hdiag hoff hsymm) : hwtSpace A (fun _ ↦ 1)) := by
          have h := congrArg Subtype.val
            (DirectSum.sum_support_decompose (hwtLatticeDeg A hdiag hoff hsymm) lv).symm
          simpa [lv, d, AddSubmonoidClass.coe_finsetSum] using h
        conv_lhs => rw [hsum]
        rw [map_sum, Finset.sum_eq_single γ]
        · exact hwtProj_apply_of_mem_hwtDeg A (fun _ ↦ 1)
            ((mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp (d γ).2)
        · intro δ _ hδγ
          exact hwtProj_apply_of_mem_hwtDeg_ne A (fun _ ↦ 1) hδγ
            ((mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp (d δ).2)
        · intro habs; exact absurd hγ habs
      by_contra hnot
      have hle : hwtRankOneFiber A i μ₀ ≤ LinearMap.ker (hwtProj A (fun _ ↦ 1) γ) := by
        rw [hwtRankOneFiber_def]
        refine iSup_le fun m x hx ↦ ?_
        rw [LinearMap.mem_ker]
        exact hwtProj_apply_of_mem_hwtDeg_ne A (fun _ ↦ 1) (fun hEq ↦ hnot ⟨m, hEq.symm⟩) hx
      have h0 : hwtProj A (fun _ ↦ 1) γ v = 0 := hle hvF
      rw [hprojEq] at h0
      exact (DFinsupp.mem_support_iff.mp hγ) (Subtype.ext (Subtype.ext h0))
    have hterm : ∀ γ ∈ d.support,
        ∃ y ∈ (⨆ m : ℕ, hwtRankOneLatticeDeg A hdiag hoff hsymm i μ₀ m),
          incl y = (d γ : hwtLattice A hdiag hoff hsymm) := by
      intro γ hγ
      obtain ⟨m, rfl⟩ := hproj_mem γ hγ
      let dm : hwtLattice A hdiag hoff hsymm := (d (μ₀ + Finsupp.single i m)).1
      have hdF : (dm : hwtSpace A (fun _ ↦ 1)) ∈ hwtRankOneFiber A i μ₀ := by
        rw [hwtRankOneFiber_def]
        exact Submodule.mem_iSup_of_mem m
          ((mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp (d (μ₀ + Finsupp.single i m)).2)
      let y₀ : hwtRankOneLattice A hdiag hoff hsymm i μ₀ :=
        ⟨⟨dm.1, hdF⟩, (mem_hwtRankOneLattice_iff A hdiag hoff hsymm i μ₀).mpr dm.2⟩
      have hEq : incl y₀ = dm := Subtype.ext (by simp [incl, y₀])
      refine ⟨y₀, Submodule.mem_iSup_of_mem m ?_, hEq⟩
      rw [mem_hwtRankOneLatticeDeg_iff]
      exact hEq ▸ (d (μ₀ + Finsupp.single i m)).2
    choose fn hfn_mem hfn_eq using fun γ (hγ : γ ∈ d.support) ↦ hterm γ hγ
    have hsum_eq : (⟨⟨v, hvF⟩, hvL⟩ : hwtRankOneLattice A hdiag hoff hsymm i μ₀) =
        ∑ γ ∈ d.support.attach, fn γ.1 γ.2 := by
      apply hwtRankOneLatticeIncl_injective A hdiag hoff hsymm i μ₀
      rw [map_sum]
      change lv = _
      rw [(DirectSum.sum_support_decompose (hwtLatticeDeg A hdiag hoff hsymm) lv).symm,
        ← Finset.sum_attach _ (fun γ ↦ (d γ : hwtLattice A hdiag hoff hsymm))]
      exact Finset.sum_congr rfl fun γ _ ↦ (hfn_eq γ.1 γ.2).symm
    rw [hsum_eq]
    exact Submodule.sum_mem _ fun γ _ ↦ hfn_mem γ.1 γ.2

/-- Each graded piece `hwtRankOneLatticeDeg ... i μ₀ m` is isomorphic to
`hwtLatticeDeg ... (μ₀ + Finsupp.single i m)`. -/
noncomputable def hwtRankOneLatticeDegEquiv (i : B) (μ₀ : B →₀ ℕ) (m : ℕ) :
    hwtRankOneLatticeDeg A hdiag hoff hsymm i μ₀ m ≃ₗ[ℤ]
      hwtLatticeDeg A hdiag hoff hsymm (μ₀ + Finsupp.single i m) where
  toFun x := ⟨hwtRankOneLatticeIncl A hdiag hoff hsymm i μ₀ x.1,
    (mem_hwtRankOneLatticeDeg_iff A hdiag hoff hsymm i μ₀ m).mp x.2⟩
  invFun y :=
    let y₀ : hwtRankOneLattice A hdiag hoff hsymm i μ₀ :=
      ⟨⟨(y.1 : hwtSpace A (fun _ ↦ 1)), by
          rw [hwtRankOneFiber_def]
          exact Submodule.mem_iSup_of_mem m ((mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp y.2)⟩,
        (mem_hwtRankOneLattice_iff A hdiag hoff hsymm i μ₀).mpr y.1.2⟩
    ⟨y₀, by
      rw [mem_hwtRankOneLatticeDeg_iff]
      have hEq : hwtRankOneLatticeIncl A hdiag hoff hsymm i μ₀ y₀ = y.1 :=
        Subtype.ext (by simp [y₀])
      exact hEq ▸ y.2⟩
  left_inv x := Subtype.ext (Subtype.ext (Subtype.ext (by simp)))
  right_inv y := Subtype.ext (Subtype.ext (by simp))
  map_add' _ _ := Subtype.ext (Subtype.ext (by simp))
  map_smul' _ _ := Subtype.ext (Subtype.ext (by simp))

/-- `hwtRankOneLattice ... i μ₀` is a finite `ℤ`-module whenever `μ₀ i = 0`. -/
theorem finite_hwtRankOneLattice (i : B) {μ₀ : B →₀ ℕ} (hμ₀ : μ₀ i = 0) :
    Module.Finite ℤ (hwtRankOneLattice A hdiag hoff hsymm i μ₀) := by
  have htop : (⨆ m ∈ Finset.range (rankOneBound A i μ₀ + 1),
      hwtRankOneLatticeDeg A hdiag hoff hsymm i μ₀ m) = ⊤ := by
    rw [← (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      (isInternal_hwtRankOneLatticeDeg A hdiag hoff hsymm i) |>.2]
    refine le_antisymm
      (iSup₂_le fun m _ ↦ le_iSup (hwtRankOneLatticeDeg A hdiag hoff hsymm i μ₀) m)
      (iSup_le fun m ↦ ?_)
    by_cases hbot : hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i m) = ⊥
    · intro x hx
      have hxmem :
          (x.1 : hwtSpace A (fun _ ↦ 1)) ∈ hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i m) := by
        have := (mem_hwtLatticeDeg_iff A hdiag hoff hsymm).mp
          ((mem_hwtRankOneLatticeDeg_iff A hdiag hoff hsymm i μ₀ m).mp hx)
        simpa using this
      rw [hbot] at hxmem
      have : x = 0 := Subtype.ext (Subtype.ext hxmem)
      rw [this]; exact zero_mem _
    · have hle := le_rankOne_weight_bound_of_hwtDeg_ne_bot A hdiag hoff hsymm i hbot
      rw [rankOneBound_add_single, Finsupp.add_apply, hμ₀, Finsupp.single_eq_same, zero_add] at hle
      exact le_iSup₂ (f := fun m _ ↦ hwtRankOneLatticeDeg A hdiag hoff hsymm i μ₀ m) m
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  have : ∀ m : ℕ, Module.Finite ℤ (hwtRankOneLatticeDeg A hdiag hoff hsymm i μ₀ m) := fun m ↦
    Module.Finite.equiv (hwtRankOneLatticeDegEquiv A hdiag hoff hsymm i μ₀ m).symm
  have hfin := finite_biSup_finset (Finset.range (rankOneBound A i μ₀ + 1))
    (hwtRankOneLatticeDeg A hdiag hoff hsymm i μ₀)
  rw [htop] at hfin
  exact Module.Finite.equiv (Submodule.topEquiv (R := ℤ))

/-- `hwtRankOneLattice ... i μ₀` is a free `ℤ`-module with a graded basis of Cartan weight
vectors. -/
instance instFreeHwtRankOneLattice (i : B) (μ₀ : B →₀ ℕ) :
    Module.Free ℤ (hwtRankOneLattice A hdiag hoff hsymm i μ₀) := by
  have : ∀ m : ℕ, Module.Free ℤ (hwtRankOneLatticeDeg A hdiag hoff hsymm i μ₀ m) := fun m ↦
    Module.Free.of_equiv (hwtRankOneLatticeDegEquiv A hdiag hoff hsymm i μ₀ m).symm
  exact Module.Free.of_basis ((isInternal_hwtRankOneLatticeDeg A hdiag hoff hsymm i).collectedBasis
    fun m ↦ Module.Free.chooseBasis ℤ (hwtRankOneLatticeDeg A hdiag hoff hsymm i μ₀ m))

end Lattice

end RankOneFiber

end AlgebraicGeometry.Parahoric
