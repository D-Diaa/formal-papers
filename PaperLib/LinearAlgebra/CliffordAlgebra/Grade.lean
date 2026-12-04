module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Star
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
public import TauCeti.LinearAlgebra.CliffordAlgebra.Quadratic.Lie.Subalgebra
public import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
public import TauCeti.LinearAlgebra.ExteriorPower.Projection

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv

/-!
# Fixed-grade subspaces and grade projections of a Clifford algebra

Away from characteristic `2`, Mathlib's linear isomorphism
`CliffordAlgebra.equivExterior Q : CliffordAlgebra Q ≃ₗ[R] ExteriorAlgebra R M` transports the
canonical `ℕ`-grading of the exterior algebra `⨁ k : ℕ, ⋀[R]^k M` to an internal direct-sum
decomposition of `CliffordAlgebra Q` by fixed-grade subspaces `CliffordAlgebra.gradeSubmodule Q k`
and linear projections `CliffordAlgebra.gradeProj Q k`. Unlike the Clifford multiplication, which
does not preserve this `ℕ`-grading, the linear grading interacts cleanly with the grade involution,
reversion, Clifford conjugation, low-degree spaces (`0`, `1`, `2`), the `ℤ/2ℤ`-grading
`CliffordAlgebra.evenOdd`, orthogonal monomial bases, and multiplication by an orthogonal volume
element.

## Main declarations

* `CliffordAlgebra.gradeSubmodule`: the fixed-grade `R`-submodule of degree `k`, defined by
  transporting `⋀[R]^k M` along `(CliffordAlgebra.equivExterior Q).symm`.
* `CliffordAlgebra.gradeSubmoduleEquiv`: the canonical linear equivalence
  `gradeSubmodule Q k ≃ₗ[R] ⋀[R]^k M`.
* `CliffordAlgebra.gradeProj`: the idempotent linear projection `CliffordAlgebra Q →ₗ[R]
  CliffordAlgebra Q` onto `gradeSubmodule Q k`.
* `CliffordAlgebra.isInternal_gradeSubmodule`: internal direct-sum decomposition
  `DirectSum.IsInternal (gradeSubmodule Q)` of `CliffordAlgebra Q`.
* `CliffordAlgebra.involute_eq_of_mem_gradeSubmodule`,
  `CliffordAlgebra.reverse_eq_of_mem_gradeSubmodule`,
  `CliffordAlgebra.star_eq_of_mem_gradeSubmodule`: sign action of the grade involution (`(-1)^k`),
  reversion (`(-1)^(k.choose 2)`), and Clifford conjugation (`(-1)^((k + 1).choose 2)`).
* `CliffordAlgebra.gradeSubmodule_zero`, `CliffordAlgebra.gradeProj_zero`,
  `CliffordAlgebra.gradeSubmodule_one`, `CliffordAlgebra.gradeProj_one`,
  `CliffordAlgebra.gradeSubmodule_two`: identification of degrees `0`, `1`, and `2` with scalars
  (`CliffordAlgebra.scalarTrace`), generating vectors (`LinearMap.range (ι Q)` and
  `ExteriorAlgebra.ιInv`), and quadratic bivectors (`CliffordAlgebra.quadraticLieSubalgebra`).
* `CliffordAlgebra.gradeSubmodule_le_evenOdd`, `CliffordAlgebra.evenOdd_eq_iSup_gradeSubmodule`,
  `CliffordAlgebra.mem_evenOdd_iff_forall_gradeProj`: relation to the `ℤ/2ℤ`-grading `evenOdd Q`.
* `CliffordAlgebra.basis_mem_gradeSubmodule`, `CliffordAlgebra.gradeSubmodule_eq_span_basis`,
  `CliffordAlgebra.finrank_gradeSubmodule_eq_choose`, `CliffordAlgebra.sum_gradeProj_eq_self`:
  compatibility with orthogonal and general bases, binomial ranks `(finrank R M).choose k`,
  vanishing above rank, and finite sum decomposition.
* `CliffordAlgebra.mul_basis_univ_mem_gradeSubmodule_sub`,
  `CliffordAlgebra.basis_univ_mul_mem_gradeSubmodule_sub`,
  `CliffordAlgebra.gradeProj_sub_mul_basis_univ`, `CliffordAlgebra.gradeProj_sub_basis_univ_mul`:
  grade-complement duality under multiplication by an orthogonal volume element.
-/

public section

open Module
open scoped DirectSum

namespace CliffordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section ExteriorHelpers

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma involute_mem_exteriorPower {k : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^k M) :
    involute x = (-1 : R) ^ k • x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y _ _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | mem_mul m hm k x _ hx =>
    obtain ⟨v, rfl⟩ := hm
    have hinv : involute (ExteriorAlgebra.ι R v) = -ExteriorAlgebra.ι R v := involute_ι v
    rw [map_mul, hinv, hx, neg_mul, mul_smul_comm, pow_succ', neg_one_mul, neg_smul]

private lemma mul_ι_mem_exteriorPower {k : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^k M)
    (v : M) : x * ExteriorAlgebra.ι R v = (-1 : R) ^ k • (ExteriorAlgebra.ι R v * x) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [Algebra.commutes]
  | add x y _ _ _ hx hy => rw [add_mul, mul_add, hx, hy, smul_add]
  | mem_mul m hm k x _ hx =>
    obtain ⟨w, rfl⟩ := hm
    have hanti : ExteriorAlgebra.ι R w * ExteriorAlgebra.ι R v =
        -(ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap w v)
    rw [mul_assoc, hx, mul_smul_comm, ← mul_assoc, hanti, neg_mul, smul_neg, mul_assoc, pow_succ',
      neg_one_mul, neg_smul]

private lemma reverse_mem_exteriorPower {k : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^k M) :
    reverse x = (-1 : R) ^ (k.choose 2) • x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y _ _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | mem_mul m hm k x hk hx =>
    obtain ⟨v, rfl⟩ := hm
    have hrev : reverse (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι R v := reverse_ι v
    rw [reverse.map_mul, hrev, hx, smul_mul_assoc, mul_ι_mem_exteriorPower hk v, smul_smul,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm k (k.choose 2), pow_add]

private lemma exteriorPower_algebraMapInv_eq_zero_of_pos {k : ℕ} (hk : 0 < k)
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^k M) :
    ExteriorAlgebra.algebraMapInv x = 0 := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap => simp at hk
  | add x y _ _ _ hx' hy' => rw [map_add, hx' hk, hy' hk, add_zero]
  | mem_mul m hm _ _ _ _ =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, ExteriorAlgebra.algebraMapInv_ι, zero_mul]

private lemma exteriorPower_toTrivSqZeroExt_eq_zero_of_two_le
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] {k : ℕ} (hk : 2 ≤ k)
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^k M) :
    ExteriorAlgebra.toTrivSqZeroExt x = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  change x ∈ LinearMap.range (ExteriorAlgebra.ι R) ^ (j + 1 + 1) at hx
  rw [pow_succ'] at hx
  refine Submodule.mul_induction_on' (fun m hm y hy ↦ ?_)
    (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero]) hx
  obtain ⟨v, rfl⟩ := hm
  change y ∈ LinearMap.range (ExteriorAlgebra.ι R) ^ (j + 1) at hy
  rw [pow_succ'] at hy
  refine Submodule.mul_induction_on' (fun n hn z _ ↦ ?_)
    (fun a b _ _ ha hb ↦ by rw [mul_add, map_add, ha, hb, add_zero]) hy
  obtain ⟨w, rfl⟩ := hn
  rw [← mul_assoc, map_mul, map_mul, ExteriorAlgebra.toTrivSqZeroExt_ι,
    ExteriorAlgebra.toTrivSqZeroExt_ι, TrivSqZeroExt.inr_mul_inr, zero_mul]

private lemma exteriorPower_ιInv_eq_zero_of_two_le {k : ℕ} (hk : 2 ≤ k)
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^k M) :
    ExteriorAlgebra.ιInv x = 0 := by
  let _ : Module Rᵐᵒᵖ M := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  have _ : IsCentralScalar R M := ⟨fun _ _ ↦ rfl⟩
  have h := congrArg TrivSqZeroExt.snd (exteriorPower_toTrivSqZeroExt_eq_zero_of_two_le hk hx)
  exact h.trans TrivSqZeroExt.snd_zero

private lemma proj_zero_eq_algebraMap_algebraMapInv (y : ExteriorAlgebra R M) :
    (TauCeti.exteriorPower.proj R M 0 y : ExteriorAlgebra R M) =
      algebraMap R (ExteriorAlgebra R M) (ExteriorAlgebra.algebraMapInv y) := by
  induction y using DirectSum.Decomposition.inductionOn fun k : ℕ ↦ ⋀[R]^k M with
  | zero => simp
  | add x z hx hz => simp only [map_add, Submodule.coe_add, hx, hz]
  | @homogeneous k y =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [TauCeti.exteriorPower.coe_proj_of_mem y.2, ite_eq_left rfl]
      have hy : (y : ExteriorAlgebra R M) ∈ (1 : Submodule R (ExteriorAlgebra R M)) := by
        simpa only [pow_zero] using y.2
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp hy
      rw [← hr, ExteriorAlgebra.algebraMap_leftInverse M r]
    · rw [TauCeti.exteriorPower.coe_proj_of_mem y.2, ite_eq_right hk.ne',
        exteriorPower_algebraMapInv_eq_zero_of_pos hk y.2, map_zero]

private lemma proj_one_eq_ι_ιInv (y : ExteriorAlgebra R M) :
    (TauCeti.exteriorPower.proj R M 1 y : ExteriorAlgebra R M) =
      ExteriorAlgebra.ι R (ExteriorAlgebra.ιInv y) := by
  induction y using DirectSum.Decomposition.inductionOn fun k : ℕ ↦ ⋀[R]^k M with
  | zero => simp
  | add x z hx hz => simp only [map_add, Submodule.coe_add, hx, hz]
  | @homogeneous k y =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [TauCeti.exteriorPower.coe_proj_of_mem y.2, ite_eq_right Nat.zero_ne_one]
      have hy : (y : ExteriorAlgebra R M) ∈ (1 : Submodule R (ExteriorAlgebra R M)) := by
        simpa only [pow_zero] using y.2
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp hy
      let _ : Module Rᵐᵒᵖ M := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
      have _ : IsCentralScalar R M := ⟨fun _ _ ↦ rfl⟩
      have h0 : ExteriorAlgebra.ιInv (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
        simp only [ExteriorAlgebra.ιInv, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          AlgHom.commutes]
        rfl
      rw [← hr, h0, map_zero]
    · rcases eq_or_ne k 1 with rfl | hk1
      · rw [TauCeti.exteriorPower.coe_proj_of_mem y.2, ite_eq_left rfl]
        have hy : (y : ExteriorAlgebra R M) ∈ LinearMap.range (ExteriorAlgebra.ι R) := by
          simpa only [pow_one] using y.2
        obtain ⟨v, hv⟩ := hy
        rw [← hv, ExteriorAlgebra.ι_leftInverse v]
      · rw [TauCeti.exteriorPower.coe_proj_of_mem y.2, ite_eq_right hk1,
          exteriorPower_ιInv_eq_zero_of_two_le (by omega) y.2, map_zero]

end ExteriorHelpers

section Core

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (Q : QuadraticForm R M) [Invertible (2 : R)]

/-- The degree-`k` fixed-grade submodule of `CliffordAlgebra Q`, obtained by transporting the
`k`-th exterior power `⋀[R]^k M` along `(CliffordAlgebra.equivExterior Q).symm`. -/
@[expose] def gradeSubmodule (k : ℕ) : Submodule R (CliffordAlgebra Q) :=
  (⋀[R]^k M).map (equivExterior Q).symm.toLinearMap

theorem gradeSubmodule_def (k : ℕ) :
    gradeSubmodule Q k = (⋀[R]^k M).map (equivExterior Q).symm.toLinearMap :=
  rfl

variable {Q} in
theorem mem_gradeSubmodule_iff {k : ℕ} {x : CliffordAlgebra Q} :
    x ∈ gradeSubmodule Q k ↔ equivExterior Q x ∈ ⋀[R]^k M := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ Submodule.mem_map.mpr
    ⟨equivExterior Q x, hx, (equivExterior Q).symm_apply_apply x⟩⟩
  obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp hx
  rw [← hxy, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact hy

/-- Transporting `gradeSubmodule Q k` along `equivExterior Q` recovers `⋀[R]^k M`. -/
theorem equivExterior_map_gradeSubmodule (k : ℕ) :
    (gradeSubmodule Q k).map (equivExterior Q).toLinearMap = ⋀[R]^k M := by
  ext y
  rw [Submodule.mem_map]
  refine ⟨?_, fun hy ↦ ⟨(equivExterior Q).symm y, ?_, (equivExterior Q).apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_gradeSubmodule_iff.mp hx
  · rw [mem_gradeSubmodule_iff, LinearEquiv.apply_symm_apply]
    exact hy

/-- The canonical `R`-linear equivalence between `gradeSubmodule Q k` and the `k`-th exterior
power `⋀[R]^k M`. -/
@[expose] noncomputable def gradeSubmoduleEquiv (k : ℕ) : gradeSubmodule Q k ≃ₗ[R] ⋀[R]^k M where
  toFun x := ⟨equivExterior Q x.1, mem_gradeSubmodule_iff.mp x.2⟩
  map_add' x y := Subtype.ext (map_add (equivExterior Q) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (equivExterior Q) r x.1)
  invFun y := ⟨(equivExterior Q).symm y.1, mem_gradeSubmodule_iff.mpr (by
    rw [LinearEquiv.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext ((equivExterior Q).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((equivExterior Q).apply_symm_apply y.1)

@[simp]
theorem gradeSubmoduleEquiv_apply (k : ℕ) (x : gradeSubmodule Q k) :
    (gradeSubmoduleEquiv Q k x : ExteriorAlgebra R M) = equivExterior Q x :=
  rfl

@[simp]
theorem gradeSubmoduleEquiv_symm_apply (k : ℕ) (y : ⋀[R]^k M) :
    ((gradeSubmoduleEquiv Q k).symm y : CliffordAlgebra Q) = (equivExterior Q).symm y :=
  rfl

/-- The linear projection of `CliffordAlgebra Q` onto its degree-`k` fixed-grade subspace
`gradeSubmodule Q k`. -/
@[expose] noncomputable def gradeProj (k : ℕ) : CliffordAlgebra Q →ₗ[R] CliffordAlgebra Q :=
  (equivExterior Q).symm.toLinearMap ∘ₗ (⋀[R]^k M).subtype ∘ₗ
    TauCeti.exteriorPower.proj R M k ∘ₗ (equivExterior Q).toLinearMap

theorem gradeProj_def (k : ℕ) :
    gradeProj Q k = (equivExterior Q).symm.toLinearMap ∘ₗ (⋀[R]^k M).subtype ∘ₗ
      TauCeti.exteriorPower.proj R M k ∘ₗ (equivExterior Q).toLinearMap :=
  rfl

/-- Transporting `gradeProj Q k x` along `equivExterior Q` matches the `k`-th exterior power
projection of `equivExterior Q x`. -/
theorem equivExterior_gradeProj (k : ℕ) (x : CliffordAlgebra Q) :
    equivExterior Q (gradeProj Q k x) =
      (TauCeti.exteriorPower.proj R M k (equivExterior Q x) : ExteriorAlgebra R M) := by
  rw [gradeProj_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

@[simp]
theorem gradeProj_mem (k : ℕ) (x : CliffordAlgebra Q) :
    gradeProj Q k x ∈ gradeSubmodule Q k := by
  rw [mem_gradeSubmodule_iff, equivExterior_gradeProj]
  exact Submodule.coe_mem _

variable {Q} in
/-- Elements of `gradeSubmodule Q k` are fixed by `gradeProj Q k`. -/
theorem gradeProj_eq_self_of_mem {k : ℕ} {x : CliffordAlgebra Q} (hx : x ∈ gradeSubmodule Q k) :
    gradeProj Q k x = x := by
  apply (equivExterior Q).injective
  rw [equivExterior_gradeProj,
    TauCeti.exteriorPower.coe_proj_of_mem (mem_gradeSubmodule_iff.mp hx), ite_eq_left rfl]

variable {Q} in
/-- Elements of `gradeSubmodule Q j` are annihilated by `gradeProj Q k` whenever `k ≠ j`. -/
theorem gradeProj_eq_zero_of_mem {k j : ℕ} {x : CliffordAlgebra Q} (hkj : k ≠ j)
    (hx : x ∈ gradeSubmodule Q j) : gradeProj Q k x = 0 := by
  apply (equivExterior Q).injective
  rw [equivExterior_gradeProj,
    TauCeti.exteriorPower.coe_proj_of_mem (mem_gradeSubmodule_iff.mp hx), ite_eq_right hkj.symm,
    map_zero]

variable {Q} in
/-- Value of `gradeProj Q k` on an element of `gradeSubmodule Q j`. -/
theorem gradeProj_of_mem {k j : ℕ} {x : CliffordAlgebra Q} (hx : x ∈ gradeSubmodule Q j) :
    gradeProj Q k x = if j = k then x else 0 := by
  split_ifs with hjk
  · subst hjk; exact gradeProj_eq_self_of_mem hx
  · exact gradeProj_eq_zero_of_mem (Ne.symm hjk) hx

variable {Q} in
theorem mem_gradeSubmodule_iff_gradeProj_eq {k : ℕ} {x : CliffordAlgebra Q} :
    x ∈ gradeSubmodule Q k ↔ gradeProj Q k x = x :=
  ⟨gradeProj_eq_self_of_mem, fun h ↦ h ▸ gradeProj_mem Q k x⟩

@[simp]
theorem gradeProj_gradeProj (k : ℕ) (x : CliffordAlgebra Q) :
    gradeProj Q k (gradeProj Q k x) = gradeProj Q k x :=
  gradeProj_eq_self_of_mem (gradeProj_mem Q k x)

/-- Projection `gradeProj Q k` is idempotent as a linear endomorphism. -/
theorem gradeProj_comp_gradeProj (k : ℕ) :
    gradeProj Q k ∘ₗ gradeProj Q k = gradeProj Q k :=
  LinearMap.ext (gradeProj_gradeProj Q k)

/-- Distinct grade projections compose to zero: `gradeProj Q k (gradeProj Q j x) = 0` for `k ≠ j`.
-/
theorem gradeProj_gradeProj_of_ne {k j : ℕ} (hkj : k ≠ j) (x : CliffordAlgebra Q) :
    gradeProj Q k (gradeProj Q j x) = 0 :=
  gradeProj_eq_zero_of_mem hkj (gradeProj_mem Q j x)

/-! ### Internal direct-sum decomposition -/

private lemma coeLinearMap_gradeSubmodule_eq :
    DirectSum.coeLinearMap (gradeSubmodule Q) =
      (equivExterior Q).symm.toLinearMap ∘ₗ DirectSum.coeLinearMap (fun k : ℕ ↦ ⋀[R]^k M) ∘ₗ
        DirectSum.lmap (fun k : ℕ ↦ (gradeSubmoduleEquiv Q k).toLinearMap) := by
  ext k x
  change DirectSum.coeLinearMap (gradeSubmodule Q) (DirectSum.of _ k x) =
      (equivExterior Q).symm (DirectSum.coeLinearMap (fun j : ℕ ↦ ⋀[R]^j M)
        (DirectSum.lmap (fun j : ℕ ↦ (gradeSubmoduleEquiv Q j).toLinearMap)
          (DirectSum.of (fun j : ℕ ↦ gradeSubmodule Q j) k x)))
  rw [DirectSum.coeLinearMap_of, DirectSum.lmap_of, DirectSum.coeLinearMap_of,
    LinearEquiv.coe_coe, gradeSubmoduleEquiv_apply]
  exact ((equivExterior Q).symm_apply_apply x.1).symm

/-- **Internal direct-sum decomposition of `CliffordAlgebra Q` by fixed-grade subspaces**:
`CliffordAlgebra Q` decomposes internally as `⨁ k : ℕ, gradeSubmodule Q k`. -/
theorem isInternal_gradeSubmodule : DirectSum.IsInternal (gradeSubmodule Q) := by
  have hfun : ⇑(DirectSum.coeLinearMap (gradeSubmodule Q)) =
      ⇑((equivExterior Q).symm.toLinearMap ∘ₗ
        DirectSum.coeLinearMap (fun k : ℕ ↦ ⋀[R]^k M) ∘ₗ
        DirectSum.lmap (fun k : ℕ ↦ (gradeSubmoduleEquiv Q k).toLinearMap)) :=
    congrArg DFunLike.coe (coeLinearMap_gradeSubmodule_eq Q)
  rw [DirectSum.IsInternal]
  change Function.Bijective ⇑(DirectSum.coeLinearMap (gradeSubmodule Q))
  rw [hfun]
  have hlmap : Function.Bijective
      (DirectSum.lmap (fun k : ℕ ↦ (gradeSubmoduleEquiv Q k).toLinearMap)) :=
    ⟨(DirectSum.lmap_injective _).mpr fun k ↦ (gradeSubmoduleEquiv Q k).injective,
      (DirectSum.lmap_surjective _).mpr fun k ↦ (gradeSubmoduleEquiv Q k).surjective⟩
  exact (equivExterior Q).symm.bijective.comp
    ((DirectSum.Decomposition.isInternal (fun k : ℕ ↦ ⋀[R]^k M)).comp hlmap)

/-- The fixed-grade subspaces `gradeSubmodule Q k` span all of `CliffordAlgebra Q`. -/
theorem iSup_gradeSubmodule_eq_top : ⨆ k : ℕ, gradeSubmodule Q k = ⊤ :=
  (isInternal_gradeSubmodule Q).submodule_iSup_eq_top

/-- The family `gradeSubmodule Q` is internally independent. -/
theorem iSupIndep_gradeSubmodule : iSupIndep (gradeSubmodule Q) :=
  (isInternal_gradeSubmodule Q).submodule_iSupIndep

/-- The linear equivalence identifying `CliffordAlgebra Q` with the external direct sum
`⨁ k : ℕ, gradeSubmodule Q k`, whose `k`-th component projects via `gradeProj Q k`. -/
@[expose] noncomputable def gradeDecomposeEquiv :
    CliffordAlgebra Q ≃ₗ[R] ⨁ k : ℕ, gradeSubmodule Q k :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap (gradeSubmodule Q))
    (isInternal_gradeSubmodule Q)).symm

@[simp]
theorem coe_gradeDecomposeEquiv_apply (x : CliffordAlgebra Q) (k : ℕ) :
    (gradeDecomposeEquiv Q x k : CliffordAlgebra Q) = gradeProj Q k x := by
  have hmem : ∀ y : ⨁ j : ℕ, gradeSubmodule Q j,
      gradeProj Q k (DirectSum.coeLinearMap (gradeSubmodule Q) y) = (y k : CliffordAlgebra Q) := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp
    | @of j z =>
      rw [DirectSum.coeLinearMap_of, gradeProj_of_mem z.2]
      by_cases hjk : j = k
      · subst hjk
        rw [ite_eq_left rfl, DirectSum.of_eq_same]
      · have hzero : (DirectSum.of (fun j ↦ ↥(gradeSubmodule Q j)) j z) k = 0 :=
          DirectSum.of_eq_of_ne (β := fun j ↦ ↥(gradeSubmodule Q j)) j k z (Ne.symm hjk)
        rw [ite_eq_right hjk, hzero, ZeroMemClass.coe_zero]
    | add a b ha hb => simp only [map_add, DirectSum.add_apply, Submodule.coe_add, ha, hb]
  have hx : DirectSum.coeLinearMap (gradeSubmodule Q) (gradeDecomposeEquiv Q x) = x :=
    (gradeDecomposeEquiv Q).symm_apply_apply x
  simpa only [hx] using (hmem (gradeDecomposeEquiv Q x)).symm

private lemma sum_support_gradeProj [∀ k (y : gradeSubmodule Q k), Decidable (y ≠ 0)]
    (x : CliffordAlgebra Q) :
    ∑ k ∈ (gradeDecomposeEquiv Q x).support, gradeProj Q k x = x := by
  have hcoe := congrArg (DirectSum.coeLinearMap (gradeSubmodule Q))
    (DirectSum.sum_support_of (gradeDecomposeEquiv Q x))
  rw [map_sum] at hcoe
  have hx : DirectSum.coeLinearMap (gradeSubmodule Q) (gradeDecomposeEquiv Q x) = x :=
    (gradeDecomposeEquiv Q).symm_apply_apply x
  rw [hx] at hcoe
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hcoe
  rw [DirectSum.coeLinearMap_of, coe_gradeDecomposeEquiv_apply]

variable {Q} in
/-- Two elements of `CliffordAlgebra Q` with the same fixed-grade projections are equal. -/
theorem ext_gradeProj {x y : CliffordAlgebra Q}
    (h : ∀ k : ℕ, gradeProj Q k x = gradeProj Q k y) : x = y := by
  apply (gradeDecomposeEquiv Q).injective
  apply DFinsupp.ext
  intro k
  exact Subtype.ext (by simpa only [coe_gradeDecomposeEquiv_apply] using h k)

variable {Q} in
/-- An element whose fixed-grade projections all vanish is zero. -/
theorem eq_zero_of_forall_gradeProj_eq_zero {x : CliffordAlgebra Q}
    (hx : ∀ k : ℕ, gradeProj Q k x = 0) : x = 0 :=
  ext_gradeProj fun k ↦ (hx k).trans (map_zero (gradeProj Q k)).symm

private lemma gradeProj_comm_of_mapsTo {N : Type*} [AddCommGroup N] [Module R N]
    {Q₂ : QuadraticForm R N} (f : CliffordAlgebra Q →ₗ[R] CliffordAlgebra Q₂)
    (hf : ∀ j y, y ∈ gradeSubmodule Q j → f y ∈ gradeSubmodule Q₂ j)
    (k : ℕ) (x : CliffordAlgebra Q) :
    gradeProj Q₂ k (f x) = f (gradeProj Q k x) := by
  have hx : DirectSum.coeLinearMap (gradeSubmodule Q) (gradeDecomposeEquiv Q x) = x :=
    (gradeDecomposeEquiv Q).symm_apply_apply x
  nth_rw 1 [← hx]
  nth_rw 2 [← hx]
  induction gradeDecomposeEquiv Q x using DirectSum.induction_on with
  | zero => simp
  | @of j z =>
    rw [DirectSum.coeLinearMap_of, gradeProj_of_mem (hf j z z.2), gradeProj_of_mem z.2]
    split_ifs <;> simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-! ### Action of involutions -/

variable {Q} in
/-- The grade involution acts on `gradeSubmodule Q k` by `(-1 : R) ^ k`. -/
theorem involute_eq_of_mem_gradeSubmodule {k : ℕ} {x : CliffordAlgebra Q}
    (hx : x ∈ gradeSubmodule Q k) : involute x = (-1 : R) ^ k • x := by
  apply (equivExterior Q).injective
  rw [equivExterior_involute, involute_mem_exteriorPower (mem_gradeSubmodule_iff.mp hx), map_smul]

variable {Q} in
/-- Reversion acts on `gradeSubmodule Q k` by `(-1 : R) ^ (k.choose 2)`. -/
theorem reverse_eq_of_mem_gradeSubmodule {k : ℕ} {x : CliffordAlgebra Q}
    (hx : x ∈ gradeSubmodule Q k) : reverse x = (-1 : R) ^ (k.choose 2) • x := by
  apply (equivExterior Q).injective
  rw [equivExterior_reverse, reverse_mem_exteriorPower (mem_gradeSubmodule_iff.mp hx), map_smul]

variable {Q} in
/-- Clifford conjugation `star` acts on `gradeSubmodule Q k` by `(-1 : R) ^ ((k + 1).choose 2)`. -/
theorem star_eq_of_mem_gradeSubmodule {k : ℕ} {x : CliffordAlgebra Q}
    (hx : x ∈ gradeSubmodule Q k) : star x = (-1 : R) ^ ((k + 1).choose 2) • x := by
  rw [star_def, involute_eq_of_mem_gradeSubmodule hx, map_smul, reverse_eq_of_mem_gradeSubmodule hx,
    smul_smul, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]

private lemma involute_mem_gradeSubmodule {k : ℕ} {x : CliffordAlgebra Q}
    (hx : x ∈ gradeSubmodule Q k) : involute x ∈ gradeSubmodule Q k := by
  rw [involute_eq_of_mem_gradeSubmodule hx]
  exact Submodule.smul_mem _ _ hx

private lemma reverse_mem_gradeSubmodule {k : ℕ} {x : CliffordAlgebra Q}
    (hx : x ∈ gradeSubmodule Q k) : reverse x ∈ gradeSubmodule Q k := by
  rw [reverse_eq_of_mem_gradeSubmodule hx]
  exact Submodule.smul_mem _ _ hx

@[simp]
theorem involute_mem_gradeSubmodule_iff {k : ℕ} {x : CliffordAlgebra Q} :
    involute x ∈ gradeSubmodule Q k ↔ x ∈ gradeSubmodule Q k :=
  ⟨fun h ↦ by simpa [involute_involute] using involute_mem_gradeSubmodule Q h,
    involute_mem_gradeSubmodule Q⟩

@[simp]
theorem reverse_mem_gradeSubmodule_iff {k : ℕ} {x : CliffordAlgebra Q} :
    reverse x ∈ gradeSubmodule Q k ↔ x ∈ gradeSubmodule Q k :=
  ⟨fun h ↦ by simpa [reverse_reverse] using reverse_mem_gradeSubmodule Q h,
    reverse_mem_gradeSubmodule Q⟩

@[simp]
theorem star_mem_gradeSubmodule_iff {k : ℕ} {x : CliffordAlgebra Q} :
    star x ∈ gradeSubmodule Q k ↔ x ∈ gradeSubmodule Q k := by
  rw [star_def, reverse_mem_gradeSubmodule_iff, involute_mem_gradeSubmodule_iff]

@[simp]
theorem involute_gradeProj (k : ℕ) (x : CliffordAlgebra Q) :
    involute (gradeProj Q k x) = (-1 : R) ^ k • gradeProj Q k x :=
  involute_eq_of_mem_gradeSubmodule (gradeProj_mem Q k x)

@[simp]
theorem reverse_gradeProj (k : ℕ) (x : CliffordAlgebra Q) :
    reverse (gradeProj Q k x) = (-1 : R) ^ (k.choose 2) • gradeProj Q k x :=
  reverse_eq_of_mem_gradeSubmodule (gradeProj_mem Q k x)

@[simp]
theorem star_gradeProj (k : ℕ) (x : CliffordAlgebra Q) :
    star (gradeProj Q k x) = (-1 : R) ^ ((k + 1).choose 2) • gradeProj Q k x :=
  star_eq_of_mem_gradeSubmodule (gradeProj_mem Q k x)

@[simp]
theorem gradeProj_involute (k : ℕ) (x : CliffordAlgebra Q) :
    gradeProj Q k (involute x) = (-1 : R) ^ k • gradeProj Q k x := by
  have h := gradeProj_comm_of_mapsTo Q involute.toLinearMap
    (fun j y hy ↦ involute_mem_gradeSubmodule Q hy) k x
  simpa using h.trans (involute_gradeProj Q k x)

@[simp]
theorem gradeProj_reverse (k : ℕ) (x : CliffordAlgebra Q) :
    gradeProj Q k (reverse x) = (-1 : R) ^ (k.choose 2) • gradeProj Q k x := by
  have h := gradeProj_comm_of_mapsTo Q reverse
    (fun j y hy ↦ reverse_mem_gradeSubmodule Q hy) k x
  simpa using h.trans (reverse_gradeProj Q k x)

@[simp]
theorem gradeProj_star (k : ℕ) (x : CliffordAlgebra Q) :
    gradeProj Q k (star x) = (-1 : R) ^ ((k + 1).choose 2) • gradeProj Q k x := by
  rw [star_def, gradeProj_reverse, gradeProj_involute, smul_smul, Nat.choose_succ_succ,
    Nat.choose_one_right, add_comm, pow_add]

/-! ### Low-degree identifications and `ℤ/2ℤ` grading -/

/-- Degree `0` is the scalar submodule `1` (`LinearMap.range (Algebra.linearMap R _)`). -/
@[simp]
theorem gradeSubmodule_zero : gradeSubmodule Q 0 = 1 := by
  ext x
  rw [mem_gradeSubmodule_iff]
  change equivExterior Q x ∈ LinearMap.range (ExteriorAlgebra.ι R) ^ 0 ↔ x ∈ 1
  rw [pow_zero, Submodule.mem_one, Submodule.mem_one]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, (equivExterior Q).injective ?_⟩, ?_⟩
  · rw [equivExterior_algebraMap, hr]
  · rintro ⟨r, rfl⟩
    exact ⟨r, (equivExterior_algebraMap Q r).symm⟩

@[simp]
theorem gradeProj_zero (x : CliffordAlgebra Q) :
    gradeProj Q 0 x = algebraMap R (CliffordAlgebra Q) (scalarTrace Q x) := by
  apply (equivExterior Q).injective
  rw [equivExterior_gradeProj, proj_zero_eq_algebraMap_algebraMapInv, scalarTrace_apply,
    equivExterior_algebraMap]

/-- Degree `1` is the vector subspace `LinearMap.range (ι Q)`. -/
@[simp]
theorem gradeSubmodule_one : gradeSubmodule Q 1 = LinearMap.range (ι Q) := by
  ext x
  rw [mem_gradeSubmodule_iff]
  change equivExterior Q x ∈ LinearMap.range (ExteriorAlgebra.ι R) ^ 1 ↔ x ∈ LinearMap.range (ι Q)
  rw [pow_one]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v, (equivExterior Q).injective ?_⟩, ?_⟩
  · rw [equivExterior_ι, hv]
  · rintro ⟨v, rfl⟩
    exact ⟨v, (equivExterior_ι Q v).symm⟩

@[simp]
theorem gradeProj_one (x : CliffordAlgebra Q) :
    gradeProj Q 1 x = ι Q (ExteriorAlgebra.ιInv (equivExterior Q x)) := by
  apply (equivExterior Q).injective
  rw [equivExterior_gradeProj, proj_one_eq_ι_ιInv, equivExterior_ι]

theorem ι_ιInv_gradeProj_one (x : CliffordAlgebra Q) :
    ι Q (ιInv Q (gradeProj Q 1 x)) = gradeProj Q 1 x :=
  ι_ιInv_of_mem Q (gradeSubmodule_one Q ▸ gradeProj_mem Q 1 x)

/-- On `filtration Q 1`, `gradeProj Q 1` agrees with `ι Q ∘ ιInv Q`. -/
theorem gradeProj_one_of_mem_filtration_one {x : CliffordAlgebra Q} (hx : x ∈ filtration Q 1) :
    gradeProj Q 1 x = ι Q (ιInv Q x) := by
  rw [← range_scalarAddVector] at hx
  obtain ⟨⟨r, v⟩, rfl⟩ := hx
  rw [scalarAddVector_apply, map_add, map_add, ιInv_algebraMap, ιInv_ι, zero_add]
  have h0 : gradeProj Q 1 (algebraMap R (CliffordAlgebra Q) r) = 0 := by
    apply gradeProj_eq_zero_of_mem one_ne_zero
    rw [gradeSubmodule_zero, Submodule.mem_one]
    exact ⟨r, rfl⟩
  have h1 : gradeProj Q 1 (ι Q v) = ι Q v := by
    apply gradeProj_eq_self_of_mem
    rw [gradeSubmodule_one]
    exact LinearMap.mem_range_self (ι Q) v
  rw [h0, h1, zero_add]

/-- Degree `2` is the image `LinearMap.range (bivectorExterior Q)`. -/
theorem gradeSubmodule_two_eq_range :
    gradeSubmodule Q 2 = LinearMap.range (bivectorExterior Q) := by
  ext x
  rw [mem_gradeSubmodule_iff]
  refine ⟨fun hx ↦ ⟨⟨equivExterior Q x, hx⟩, (equivExterior Q).injective ?_⟩, ?_⟩
  · exact equivExterior_bivectorExterior Q _
  · rintro ⟨y, rfl⟩
    rw [equivExterior_bivectorExterior]
    exact y.2

/-- Degree `2` is the quadratic Lie subalgebra `quadraticLieSubalgebra Q`. -/
theorem gradeSubmodule_two : gradeSubmodule Q 2 = (quadraticLieSubalgebra Q).toSubmodule := by
  rw [quadraticLieSubalgebra_toSubmodule_eq_range]
  exact gradeSubmodule_two_eq_range Q

/-- Every fixed-grade subspace of degree `k` lies in the `ℤ/2ℤ`-graded part `k mod 2`. -/
theorem gradeSubmodule_le_evenOdd (k : ℕ) :
    gradeSubmodule Q k ≤ evenOdd Q (k : ZMod 2) := by
  intro x hx
  rw [← equivExterior_mem_evenOdd_iff]
  exact ι_range_pow_le_evenOdd k (mem_gradeSubmodule_iff.mp hx)

/-- An element lies in `evenOdd Q p` if and only if all grade projections with `k ≢ p (mod 2)`
vanish. -/
theorem mem_evenOdd_iff_forall_gradeProj {p : ZMod 2} {x : CliffordAlgebra Q} :
    x ∈ evenOdd Q p ↔ ∀ k : ℕ, (k : ZMod 2) ≠ p → gradeProj Q k x = 0 := by
  classical
  constructor
  · intro hx k hkp
    have h2 : (2 : R) • gradeProj Q k x = 0 := by
      rw [two_smul]
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) p with rfl | rfl
      · have hk1 : (k : ZMod 2) = 1 := by
          rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (k : ZMod 2) with h0 | h1
          · exact absurd h0 hkp
          · exact h1
        have hodd : Odd k := Nat.odd_iff.mpr ((ZMod.natCast_eq_natCast_iff' k 1 2).mp hk1)
        have hinv : gradeProj Q k (involute x) = -gradeProj Q k x := by
          rw [gradeProj_involute, hodd.neg_one_pow, neg_one_smul]
        rw [involute_eq_of_mem_even hx] at hinv
        nth_rw 2 [hinv]
        exact add_neg_cancel (gradeProj Q k x)
      · have hk0 : (k : ZMod 2) = 0 := by
          rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (k : ZMod 2) with h0 | h1
          · exact h0
          · exact absurd h1 hkp
        have heven : Even k := Nat.even_iff.mpr (by
          simpa using (ZMod.natCast_eq_natCast_iff' k 0 2).mp hk0)
        have hinv : gradeProj Q k (involute x) = gradeProj Q k x := by
          rw [gradeProj_involute, heven.neg_one_pow, one_smul]
        rw [involute_eq_of_mem_odd hx, map_neg] at hinv
        nth_rw 2 [← hinv]
        exact add_neg_cancel (gradeProj Q k x)
    exact (isUnit_of_invertible (2 : R)).smul_eq_zero.mp h2
  · intro h
    rw [← sum_support_gradeProj Q x]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hne : gradeProj Q k x ≠ 0 := by
      rw [← coe_gradeDecomposeEquiv_apply Q x k]
      exact ZeroMemClass.coe_eq_zero.not.mpr (DFinsupp.mem_support_iff.mp hk)
    have hkp : (k : ZMod 2) = p := by_contra fun hne' ↦ hne (h k hne')
    exact hkp ▸ gradeSubmodule_le_evenOdd Q k (gradeProj_mem Q k x)

/-- The `ℤ/2ℤ`-graded piece `evenOdd Q p` is the supremum of `gradeSubmodule Q k` over all `k`
congruent to `p` modulo `2`. -/
theorem evenOdd_eq_iSup_gradeSubmodule (p : ZMod 2) :
    evenOdd Q p = ⨆ k : {k : ℕ // (k : ZMod 2) = p}, gradeSubmodule Q k.1 := by
  classical
  refine le_antisymm ?_ (iSup_le fun k ↦ by
    have h := gradeSubmodule_le_evenOdd Q k.1
    rwa [k.2] at h)
  intro x hx
  rw [← sum_support_gradeProj Q x]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hne : gradeProj Q k x ≠ 0 := by
    rw [← coe_gradeDecomposeEquiv_apply Q x k]
    exact ZeroMemClass.coe_eq_zero.not.mpr (DFinsupp.mem_support_iff.mp hk)
  have hkp : (k : ZMod 2) = p := by_contra fun hne' ↦
    hne ((mem_evenOdd_iff_forall_gradeProj Q).mp hx k hne')
  exact Submodule.mem_iSup_of_mem ⟨k, hkp⟩ (gradeProj_mem Q k x)

/-! ### Bases, vanishing above rank, and volume duality -/

section BasisAndRank

variable {I : Type*} [LinearOrder I]

/-- Every Clifford basis element `basis Q b s` belongs to `gradeSubmodule Q s.card`. -/
theorem basis_mem_gradeSubmodule (b : Module.Basis I R M) (s : Finset I) :
    basis Q b s ∈ gradeSubmodule Q s.card := by
  rw [mem_gradeSubmodule_iff, equivExterior_basis]
  have h := (b.exteriorPower s.card ⟨s, rfl⟩).2
  rw [← ExteriorAlgebra.basis_eq_coe_basis] at h
  exact h

/-- Projecting the basis element `basis Q b s` onto grade `k` returns `basis Q b s` when
`s.card = k` and `0` otherwise. -/
theorem gradeProj_basis (b : Module.Basis I R M) (s : Finset I) (k : ℕ) :
    gradeProj Q k (basis Q b s) = if s.card = k then basis Q b s else 0 :=
  gradeProj_of_mem (basis_mem_gradeSubmodule Q b s)

theorem basis_mem_gradeSubmodule_iff [Nontrivial R] (b : Module.Basis I R M) (s : Finset I)
    (k : ℕ) : basis Q b s ∈ gradeSubmodule Q k ↔ s.card = k := by
  refine ⟨fun hx ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ basis_mem_gradeSubmodule Q b s⟩
  have h1 := gradeProj_eq_self_of_mem hx
  rw [gradeProj_basis, ite_eq_right hne] at h1
  exact (basis Q b).ne_zero s h1.symm

@[simp]
theorem basis_repr_gradeProj (b : Module.Basis I R M) (k : ℕ) (x : CliffordAlgebra Q)
    (s : Finset I) :
    (basis Q b).repr (gradeProj Q k x) s =
      if s.card = k then (basis Q b).repr x s else 0 := by
  by_cases hsk : s.card = k
  · rw [ite_eq_left hsk]
    have heq : (basis Q b).coord s ∘ₗ gradeProj Q k = (basis Q b).coord s := by
      apply (basis Q b).ext
      intro t
      simp only [LinearMap.comp_apply, Module.Basis.coord_apply, gradeProj_basis]
      by_cases htk : t.card = k
      · rw [ite_eq_left htk]
      · rw [ite_eq_right htk, map_zero, Finsupp.zero_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne]
        rintro rfl
        exact htk hsk
    simpa only [LinearMap.comp_apply, Module.Basis.coord_apply] using LinearMap.congr_fun heq x
  · rw [ite_eq_right hsk]
    have heq : (basis Q b).coord s ∘ₗ gradeProj Q k = 0 := by
      apply (basis Q b).ext
      intro t
      simp only [LinearMap.comp_apply, Module.Basis.coord_apply, gradeProj_basis,
        LinearMap.zero_apply]
      by_cases htk : t.card = k
      · rw [ite_eq_left htk, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
        rintro rfl
        exact hsk htk
      · rw [ite_eq_right htk, map_zero, Finsupp.zero_apply]
    simpa only [LinearMap.comp_apply, Module.Basis.coord_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun heq x

/-- An element belongs to `gradeSubmodule Q k` if and only if all basis coordinates indexed by
subsets of cardinality different from `k` vanish. -/
theorem mem_gradeSubmodule_iff_basis_repr_eq_zero (b : Module.Basis I R M) {k : ℕ}
    {x : CliffordAlgebra Q} :
    x ∈ gradeSubmodule Q k ↔ ∀ s : Finset I, s.card ≠ k → (basis Q b).repr x s = 0 := by
  rw [mem_gradeSubmodule_iff_gradeProj_eq, (basis Q b).repr.injective.eq_iff.symm, Finsupp.ext_iff]
  simp only [basis_repr_gradeProj]
  refine ⟨fun h s hs ↦ by simpa [hs] using (h s).symm, fun h s ↦ ?_⟩
  split_ifs with hsk
  · rfl
  · exact (h s hsk).symm

/-- For any basis `b` of `M`, `gradeSubmodule Q k` is spanned by the basis elements `basis Q b s`
with `s.card = k`. -/
theorem gradeSubmodule_eq_span_basis (b : Module.Basis I R M) (k : ℕ) :
    gradeSubmodule Q k =
      Submodule.span R (Set.range fun s : Set.powersetCard I k ↦ basis Q b s) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rw [← (basis Q b).linearCombination_repr x, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_
    have hcard : s.card = k := by_contra fun hne ↦
      Finsupp.mem_support_iff.mp hs
        ((mem_gradeSubmodule_iff_basis_repr_eq_zero Q b).mp hx s hne)
    exact Submodule.subset_span ⟨⟨s, hcard⟩, rfl⟩
  · rintro _ ⟨s, rfl⟩
    have hmem := basis_mem_gradeSubmodule Q b s.1
    rwa [s.2] at hmem

end BasisAndRank

section FiniteRank

/-- If `M` is spanned by finitely many vectors `g : ι → M`, then `gradeSubmodule Q k = ⊥` for
all `k > Nat.card ι`. -/
theorem gradeSubmodule_eq_bot_of_span_eq_top_of_card_lt {ι : Type*} [Finite ι] (g : ι → M)
    (hg : Submodule.span R (Set.range g) = ⊤) {k : ℕ} (hk : Nat.card ι < k) :
    gradeSubmodule Q k = ⊥ := by
  have _ : Subsingleton (⋀[R]^k M) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt g hg k hk
  have _ : Subsingleton (gradeSubmodule Q k) := (gradeSubmoduleEquiv Q k).toEquiv.subsingleton
  rw [← le_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : gradeSubmodule Q k) 0)

/-- On a finite free module `M`, `gradeSubmodule Q k = ⊥` for all `k > finrank R M`. -/
theorem gradeSubmodule_eq_bot_of_finrank_lt [Module.Free R M] [Module.Finite R M] {k : ℕ}
    (hk : finrank R M < k) : gradeSubmodule Q k = ⊥ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [← le_bot_iff]
    intro x _
    rw [Submodule.mem_bot, ← one_smul R x, Subsingleton.elim (1 : R) 0, zero_smul]
  · let b := Module.Free.chooseBasis R M
    have hcard : Nat.card (Module.Free.ChooseBasisIndex R M) < k := by
      simpa [finrank_eq_nat_card_basis b] using hk
    exact gradeSubmodule_eq_bot_of_span_eq_top_of_card_lt Q b b.span_eq hcard

/-- On a finite free module `M`, the degree-`k` grade projection vanishes for `k > finrank R M`. -/
theorem gradeProj_eq_zero_of_finrank_lt [Module.Free R M] [Module.Finite R M] {k : ℕ}
    (hk : finrank R M < k) (x : CliffordAlgebra Q) : gradeProj Q k x = 0 := by
  have hmem := gradeProj_mem Q k x
  rwa [gradeSubmodule_eq_bot_of_finrank_lt Q hk, Submodule.mem_bot] at hmem

/-- **Finite grade decomposition**: on a finite free module of rank `n`, every Clifford element
equals the sum of its fixed-grade projections for `0 ≤ k ≤ n`. -/
theorem sum_gradeProj_eq_self [Module.Free R M] [Module.Finite R M] (x : CliffordAlgebra Q) :
    ∑ k ∈ Finset.range (finrank R M + 1), gradeProj Q k x = x := by
  classical
  have hsub : (gradeDecomposeEquiv Q x).support ⊆ Finset.range (finrank R M + 1) := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra! hlt
    have h0 : gradeProj Q k x = 0 := gradeProj_eq_zero_of_finrank_lt Q hlt x
    rw [← coe_gradeDecomposeEquiv_apply Q x k] at h0
    exact (DFinsupp.mem_support_iff.mp hk) (Subtype.ext h0)
  rw [← Finset.sum_subset hsub, sum_support_gradeProj Q x]
  intro k _ hnot
  rw [← coe_gradeDecomposeEquiv_apply Q x k, DFinsupp.notMem_support_iff.mp hnot,
    ZeroMemClass.coe_zero]

/-- On a finite free module of rank `n` over a nontrivial commutative ring, the `k`-th fixed-grade
subspace has rank `n.choose k`. -/
theorem finrank_gradeSubmodule_eq_choose [Nontrivial R] [Module.Free R M] [Module.Finite R M]
    (k : ℕ) : finrank R (gradeSubmodule Q k) = (finrank R M).choose k :=
  (gradeSubmoduleEquiv Q k).finrank_eq.trans (exteriorPower.finrank_eq (n := k) R M)

end FiniteRank

section VolumeDuality

variable {I : Type*} [Fintype I] [LinearOrder I]

open scoped symmDiff

private lemma card_symmDiff_univ (s : Finset I) :
    (s ∆ Finset.univ).card = Fintype.card I - s.card := by
  have hdiff : s ∆ Finset.univ = Finset.univ \ s := by
    ext i
    simp [Finset.mem_symmDiff]
  rw [hdiff, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ]

/-- Multiplying an element of grade `k` on the right by an orthogonal volume element lands in
grade `Fintype.card I - k`. -/
theorem mul_basis_univ_mem_gradeSubmodule_sub {b : Module.Basis I R M}
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) {k : ℕ} {x : CliffordAlgebra Q}
    (hx : x ∈ gradeSubmodule Q k) :
    x * basis Q b Finset.univ ∈ gradeSubmodule Q (Fintype.card I - k) := by
  have key : gradeSubmodule Q k ≤
      (gradeSubmodule Q (Fintype.card I - k)).comap
        (LinearMap.mulRight R (basis Q b Finset.univ)) := by
    rw [gradeSubmodule_eq_span_basis Q b k, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    change basis Q b s.1 * basis Q b Finset.univ ∈ gradeSubmodule Q (Fintype.card I - k)
    rw [basis_mul_basis hb s.1 Finset.univ]
    refine Submodule.smul_mem _ _ ?_
    have hcard : (s.1 ∆ Finset.univ).card = Fintype.card I - k := by
      rw [card_symmDiff_univ, s.2]
    exact hcard ▸ basis_mem_gradeSubmodule Q b (s.1 ∆ Finset.univ)
  exact key hx

/-- Multiplying an element of grade `k` on the left by an orthogonal volume element lands in
grade `Fintype.card I - k`. -/
theorem basis_univ_mul_mem_gradeSubmodule_sub {b : Module.Basis I R M}
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) {k : ℕ} {x : CliffordAlgebra Q}
    (hx : x ∈ gradeSubmodule Q k) :
    basis Q b Finset.univ * x ∈ gradeSubmodule Q (Fintype.card I - k) := by
  have key : gradeSubmodule Q k ≤
      (gradeSubmodule Q (Fintype.card I - k)).comap
        (LinearMap.mulLeft R (basis Q b Finset.univ)) := by
    rw [gradeSubmodule_eq_span_basis Q b k, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    change basis Q b Finset.univ * basis Q b s.1 ∈ gradeSubmodule Q (Fintype.card I - k)
    rw [basis_mul_basis hb Finset.univ s.1]
    refine Submodule.smul_mem _ _ ?_
    have hcard : (Finset.univ ∆ s.1).card = Fintype.card I - k := by
      rw [symmDiff_comm, card_symmDiff_univ, s.2]
    exact hcard ▸ basis_mem_gradeSubmodule Q b (Finset.univ ∆ s.1)
  exact key hx

/-- Right multiplication by an orthogonal volume element intertwines grade `k` projection with
grade `Fintype.card I - k` projection for `k ≤ Fintype.card I`. -/
theorem gradeProj_sub_mul_basis_univ {b : Module.Basis I R M}
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) {k : ℕ} (hk : k ≤ Fintype.card I)
    (x : CliffordAlgebra Q) :
    gradeProj Q (Fintype.card I - k) (x * basis Q b Finset.univ) =
      gradeProj Q k x * basis Q b Finset.univ := by
  have hlin : gradeProj Q (Fintype.card I - k) ∘ₗ LinearMap.mulRight R (basis Q b Finset.univ) =
      LinearMap.mulRight R (basis Q b Finset.univ) ∘ₗ gradeProj Q k := by
    apply (basis Q b).ext
    intro s
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, gradeProj_basis]
    have hsle : s.card ≤ Fintype.card I := s.card_le_univ
    have hiff : Fintype.card I - s.card = Fintype.card I - k ↔ s.card = k := by omega
    by_cases hsk : s.card = k
    · rw [ite_eq_left hsk, basis_mul_basis hb s Finset.univ, map_smul, gradeProj_basis,
        card_symmDiff_univ, ite_eq_left (hiff.mpr hsk)]
    · rw [ite_eq_right hsk, zero_mul, basis_mul_basis hb s Finset.univ, map_smul, gradeProj_basis,
        card_symmDiff_univ, ite_eq_right (mt hiff.mp hsk), smul_zero]
  exact LinearMap.congr_fun hlin x

/-- Left multiplication by an orthogonal volume element intertwines grade `k` projection with
grade `Fintype.card I - k` projection for `k ≤ Fintype.card I`. -/
theorem gradeProj_sub_basis_univ_mul {b : Module.Basis I R M}
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) {k : ℕ} (hk : k ≤ Fintype.card I)
    (x : CliffordAlgebra Q) :
    gradeProj Q (Fintype.card I - k) (basis Q b Finset.univ * x) =
      basis Q b Finset.univ * gradeProj Q k x := by
  have hlin : gradeProj Q (Fintype.card I - k) ∘ₗ LinearMap.mulLeft R (basis Q b Finset.univ) =
      LinearMap.mulLeft R (basis Q b Finset.univ) ∘ₗ gradeProj Q k := by
    apply (basis Q b).ext
    intro s
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, gradeProj_basis]
    have hsle : s.card ≤ Fintype.card I := s.card_le_univ
    have hiff : Fintype.card I - s.card = Fintype.card I - k ↔ s.card = k := by omega
    by_cases hsk : s.card = k
    · rw [ite_eq_left hsk, basis_mul_basis hb Finset.univ s, map_smul, gradeProj_basis,
        symmDiff_comm, card_symmDiff_univ, ite_eq_left (hiff.mpr hsk)]
    · rw [ite_eq_right hsk, mul_zero, basis_mul_basis hb Finset.univ s, map_smul, gradeProj_basis,
        symmDiff_comm, card_symmDiff_univ, ite_eq_right (mt hiff.mp hsk), smul_zero]
  exact LinearMap.congr_fun hlin x

end VolumeDuality

end Core

section Map

variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
  [Invertible (2 : R)]

omit [Invertible (2 : R)] in
private lemma map_mem_exteriorPower (f : M₁ →ₗ[R] M₂) {k : ℕ} {x : ExteriorAlgebra R M₁}
    (hx : x ∈ ⋀[R]^k M₁) : ExteriorAlgebra.map f x ∈ ⋀[R]^k M₂ := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    change ExteriorAlgebra.map f (algebraMap R (ExteriorAlgebra R M₁) r) ∈
      LinearMap.range (ExteriorAlgebra.ι R) ^ 0
    rw [AlgHom.commutes, pow_zero, Submodule.mem_one]
    exact ⟨r, rfl⟩
  | add x y _ _ _ hx' hy' => rw [map_add]; exact Submodule.add_mem _ hx' hy'
  | mem_mul m hm j x _ hx' =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, ExteriorAlgebra.map_apply_ι]
    change ExteriorAlgebra.ι R (f v) * ExteriorAlgebra.map f x ∈
      LinearMap.range (ExteriorAlgebra.ι R) ^ (j + 1)
    rw [pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ (f v)) hx'

/-- Clifford functoriality `CliffordAlgebra.map f` preserves `gradeSubmodule`. -/
theorem map_mem_gradeSubmodule (f : Q₁ →qᵢ Q₂) {k : ℕ} {x : CliffordAlgebra Q₁}
    (hx : x ∈ gradeSubmodule Q₁ k) : map f x ∈ gradeSubmodule Q₂ k := by
  rw [mem_gradeSubmodule_iff, equivExterior_map]
  exact map_mem_exteriorPower f.toLinearMap (mem_gradeSubmodule_iff.mp hx)

/-- Clifford functoriality `CliffordAlgebra.map f` commutes with each grade projection
`gradeProj`. -/
theorem map_gradeProj (f : Q₁ →qᵢ Q₂) (k : ℕ) (x : CliffordAlgebra Q₁) :
    map f (gradeProj Q₁ k x) = gradeProj Q₂ k (map f x) :=
  (gradeProj_comm_of_mapsTo Q₁ (map f).toLinearMap
    (fun _ _ hy ↦ map_mem_gradeSubmodule f hy) k x).symm

end Map

end CliffordAlgebra
