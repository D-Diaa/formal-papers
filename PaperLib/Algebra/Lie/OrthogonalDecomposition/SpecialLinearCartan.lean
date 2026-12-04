/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Algebra.Lie.GeneralLinear.Borel
import TauCeti.Algebra.Lie.Matrix.BaseChange
import TauCeti.Algebra.Lie.SpecialLinear.Diagonal
import TauCeti.Algebra.Lie.Subalgebra.Cartan
import TauCeti.Algebra.Lie.Weights.Projection
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Cartan Subalgebra Rank Rigidity for `gl n` and `sl n`

This module establishes rank rigidity for abelian Cartan subalgebras of the general linear Lie
algebra `Matrix n n K` and the special linear Lie algebra `LieAlgebra.SpecialLinear.sl n R` over
arbitrary fields (whose characteristic does not divide `Fintype.card n`) and over arbitrary
commutative Artinian local rings (in which `Fintype.card n` is a unit), under standard Lean axioms.

Over an algebraically closed field `K`, an abelian Cartan subalgebra `H` of `Module.End K V`
decomposes `V` into generalized weight spaces `W_χ`. The weight-space projections commute with `H`
and hence lie in `H.normalizer = H`. On each nonzero weight space `W_χ`, the restricted subalgebra
splits as `K • id + N_χ` where `N_χ` consists of commuting nilpotent endomorphisms; simultaneous
strict upper-triangularization and the normalizer growth property of nilpotent Lie algebras force
`Module.finrank K W_χ = 1`, yielding `Module.finrank K H = Module.finrank K V` in every
characteristic. Base change to `AlgebraicClosure K` and the splitting `gl n = K • 1 ⊕ sl n`
transfer this rigidity to `sl n K` over arbitrary fields with `(Fintype.card n : K) ≠ 0`, and a
socle reduction lifts it to direct-summand abelian Cartan subalgebras of `sl n R` over commutative
Artinian local rings.

## Main definitions

* `PaperLib.LieAlgebra.SpecialLinear.residueSubalgebra`: reduction of a Lie subalgebra of `sl n R`
  to `sl n (IsLocalRing.ResidueField R)`, with
  `PaperLib.LieAlgebra.SpecialLinear.mem_residueSubalgebra_iff` and
  `PaperLib.LieAlgebra.SpecialLinear.instIsLieAbelianResidueSubalgebra`.

## Main results

* `PaperLib.LieSubalgebra.lt_normalizer_of_lt_of_isNilpotent`: every proper Lie subalgebra of a
  nilpotent Lie algebra is strictly contained in its normalizer.
* `PaperLib.LieAlgebra.finrank_eq_card_of_isCartanSubalgebra_matrix`: every abelian Cartan
  subalgebra of `Matrix n n K` over an algebraically closed field `K` has dimension
  `Fintype.card n`.
* `PaperLib.LieAlgebra.SpecialLinear.finrank_eq_card_sub_one_of_isCartanSubalgebra`: over any
  field `K` with `(Fintype.card n : K) ≠ 0`, every abelian Cartan subalgebra `H` of `sl n K`
  satisfies `Module.finrank K H + 1 = Fintype.card n`.
* `PaperLib.IsLocalRing.exists_ne_zero_mul_maximalIdeal_eq_zero`: every commutative Artinian local
  ring has a nonzero socle element annihilating its maximal ideal.
* `PaperLib.LieAlgebra.SpecialLinear.isCartanSubalgebra_residueSubalgebra`: socle reduction
  preserving the Cartan property for direct-summand abelian Cartan subalgebras of `sl n R`.
* `PaperLib.LieAlgebra.SpecialLinear.finrank_eq_card_sub_one_of_isCartanSubalgebra_local`: over a
  commutative Artinian local ring `R` with `IsUnit (Fintype.card n : R)`, every direct-summand
  abelian Cartan subalgebra `H` of `sl n R` is finite free with
  `Module.finrank R H + 1 = Fintype.card n`.
* `PaperLib.LieAlgebra.SpecialLinear.card_eq_add_one_of_directSum_isAbelianCartan_local`: any
  direct-sum decomposition of `sl n R` into `k` abelian Cartan subalgebras (with
  `2 ≤ Fintype.card n` and `IsUnit (Fintype.card n : R)`) has `k = Fintype.card n + 1`.

## References

* A. I. Kostrikin and P. H. Tiep, *Orthogonal Decompositions and Integral Lattices*,
  De Gruyter Expositions in Mathematics 15, De Gruyter, 1994, doi:10.1515/9783110901757.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*,
  Graduate Texts in Mathematics 9, Springer, 1972, doi:10.1007/978-1-4612-6398-2.
* N. Bourbaki, *Lie Groups and Lie Algebras: Chapters 7–9*, Elements of Mathematics,
  Springer, 2008.
* G. B. Seligman, *Modular Lie Algebras*, Ergebnisse der Mathematik und ihrer Grenzgebiete,
  Springer, 1967, doi:10.1007/978-3-642-94985-2.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189,
  Springer, 1999, doi:10.1007/978-1-4612-0525-8.
-/

public section

open Matrix

section NilpotentNormalizer

namespace PaperLib.LieSubalgebra

open _root_.LieSubalgebra

/-- Every proper Lie subalgebra of a nilpotent Lie algebra is strictly contained in its
normalizer. -/
theorem lt_normalizer_of_lt_of_isNilpotent {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing.IsNilpotent L] {N : LieSubalgebra R L} (hN : N < ⊤) : N < N.normalizer := by
  classical
  obtain ⟨m, hm⟩ := LieModule.IsNilpotent.nilpotent R L L
  have hex : ∃ k : ℕ, (LieModule.lowerCentralSeries R L L k).toSubmodule ≤ N.toSubmodule :=
    ⟨m, by rw [hm, LieSubmodule.bot_toSubmodule]; exact bot_le⟩
  let k := Nat.find hex
  have hk_le : (LieModule.lowerCentralSeries R L L k).toSubmodule ≤ N.toSubmodule :=
    Nat.find_spec hex
  have hk_pos : 0 < k := by
    refine Nat.pos_of_ne_zero fun hk0 ↦ hN.ne ?_
    rw [hk0, LieModule.lowerCentralSeries_zero, LieSubmodule.top_toSubmodule] at hk_le
    exact le_antisymm le_top fun x _ ↦ hk_le trivial
  have hprev : ¬ (LieModule.lowerCentralSeries R L L (k - 1)).toSubmodule ≤ N.toSubmodule :=
    Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos)
  obtain ⟨y, hy_lcs, hy_not⟩ := IsConcreteLE.not_le_iff_exists.mp hprev
  refine lt_of_le_of_ne N.le_normalizer fun hEq ↦ hy_not ?_
  have hy_norm : y ∈ N.normalizer := by
    rw [mem_normalizer_iff]
    intro x _
    have hxy : ⁅x, y⁆ ∈ LieModule.lowerCentralSeries R L L k := by
      rw [← Nat.sub_add_cancel hk_pos, LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (trivial : x ∈ (⊤ : LieIdeal R L)) hy_lcs
    have hmem : ⁅y, x⁆ ∈ LieModule.lowerCentralSeries R L L k := by
      rw [← lie_skew]
      exact (LieModule.lowerCentralSeries R L L k).neg_mem hxy
    exact hk_le hmem
  rwa [← hEq] at hy_norm

end PaperLib.LieSubalgebra

end NilpotentNormalizer

/-! ### Part 1: Abelian Cartan Subalgebras of `Module.End K V` and `Matrix n n K` -/

section AlgClosedGL

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A commuting family of nilpotent endomorphisms on a finite-dimensional vector space admits a
basis in which every endomorphism is strictly upper triangular. -/
private lemma exists_basis_toMatrix_mem_strictUpperTriangular
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (N : LieSubalgebra K (Module.End K V)) [IsLieAbelian N]
    (hnil : ∀ f ∈ N, IsNilpotent f) :
    ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      ∀ f ∈ N, LinearMap.toMatrix b b f ∈
        TauCeti.strictUpperTriangular K (Fin (Module.finrank K V)) := by
  classical
  suffices ∀ d : ℕ, ∀ (W : Type _) [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = d →
      ∀ (M : LieSubalgebra K (Module.End K W)) [IsLieAbelian M],
        (∀ f ∈ M, IsNilpotent f) →
        ∃ b : Module.Basis (Fin d) K W,
          ∀ f ∈ M, LinearMap.toMatrix b b f ∈ TauCeti.strictUpperTriangular K (Fin d) by
    exact this (Module.finrank K V) V rfl N hnil
  intro d
  induction d with
  | zero =>
    intro W _ _ _ hdim M _ _
    have : Subsingleton W := Module.finrank_zero_iff.mp hdim
    exact ⟨Module.Basis.empty W, fun _ _ ↦
      TauCeti.mem_strictUpperTriangular_iff.mpr fun i _ _ ↦ Fin.elim0 i⟩
  | succ d ih =>
    intro W _ _ _ hdim M _ hnilM
    have hpos : 0 < Module.finrank K W := by omega
    have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
    have : LieModule.IsNilpotent M W :=
      LieModule.isNilpotent_iff_forall'.mpr fun f ↦ hnilM f.1 f.2
    have : Nontrivial (LieModule.maxTrivSubmodule K M W) :=
      LieModule.nontrivial_max_triv_of_isNilpotent K M W
    obtain ⟨⟨v, hv_triv⟩, hv0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule K M W)
    have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    have hv_ann : ∀ f ∈ M, f v = 0 := fun f hf ↦
      (LieModule.mem_maxTrivSubmodule K M W v).mp hv_triv ⟨f, hf⟩
    let L₀ : Submodule K W := K ∙ v
    have hL₀_dim : Module.finrank K L₀ = 1 := finrank_span_singleton hv_ne
    have hQ_dim : Module.finrank K (W ⧸ L₀) = d := by
      have := Submodule.finrank_quotient_add_finrank L₀; omega
    have hinv : ∀ f ∈ M, ∀ w ∈ L₀, f w ∈ L₀ := fun f hf w hw ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [map_smul, hv_ann f hf, smul_zero]; exact Submodule.zero_mem L₀
    let mapQ : M →ₗ⁅K⁆ Module.End K (W ⧸ L₀) :=
      { toFun := fun f ↦ Submodule.mapQ L₀ L₀ f.1 (fun w hw ↦ hinv f.1 f.2 w hw)
        map_add' := fun _ _ ↦ Submodule.linearMap_qext L₀ (LinearMap.ext fun _ ↦ by simp)
        map_smul' := fun _ _ ↦ Submodule.linearMap_qext L₀ (LinearMap.ext fun _ ↦ by simp)
        map_lie' := fun {f g} ↦ Submodule.linearMap_qext L₀ (LinearMap.ext fun w ↦ by
          change Submodule.mkQ L₀ ((f.1 * g.1 - g.1 * f.1) w) =
            Submodule.mkQ L₀ (f.1 (g.1 w)) - Submodule.mkQ L₀ (g.1 (f.1 w))
          rw [LinearMap.sub_apply, map_sub, mul_apply_eq_comp, mul_apply_eq_comp]) }
    let M' : LieSubalgebra K (Module.End K (W ⧸ L₀)) := mapQ.range
    have : IsLieAbelian M' := ⟨fun x y ↦ by
      obtain ⟨f, hf⟩ := x.2; obtain ⟨g, hg⟩ := y.2
      apply Subtype.ext; change ⁅x.1, y.1⁆ = 0; rw [← hf, ← hg]
      change ⁅mapQ f, mapQ g⁆ = 0
      rw [← LieHom.map_lie, trivial_lie_zero M M f g, map_zero]⟩
    have hnilM' : ∀ g ∈ M', IsNilpotent g := by
      rintro _ ⟨f, rfl⟩
      obtain ⟨k, hk⟩ := hnilM f.1 f.2
      refine ⟨k, Submodule.linearMap_qext L₀ (LinearMap.ext fun w ↦ ?_)⟩
      have hpow : ∀ m, (mapQ f ^ m) (Submodule.mkQ L₀ w) = Submodule.mkQ L₀ ((f.1 ^ m) w) := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [pow_succ', mul_apply_eq_comp, ihm, pow_succ', mul_apply_eq_comp]; rfl
      change (mapQ f ^ k) (Submodule.mkQ L₀ w) = 0
      rw [hpow k, hk, LinearMap.zero_apply, map_zero]
    obtain ⟨bQ, hbQ⟩ := ih (W ⧸ L₀) hQ_dim M' hnilM'
    let lift (i : Fin d) : W := (Submodule.mkQ_surjective L₀ (bQ i)).choose
    have hlift (i : Fin d) : Submodule.mkQ L₀ (lift i) = bQ i :=
      (Submodule.mkQ_surjective L₀ (bQ i)).choose_spec
    let vec : Fin (d + 1) → W := Fin.cons v lift
    have hli : LinearIndependent K vec := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hq : ∑ i : Fin d, c i.succ • bQ i = 0 := by
        have h1 := congrArg (Submodule.mkQ L₀) hc
        rw [Fin.sum_univ_succ, map_add, map_sum, map_smul, map_zero] at h1
        have hv0' : Submodule.mkQ L₀ v = 0 :=
          (Submodule.Quotient.mk_eq_zero L₀).mpr (Submodule.mem_span_singleton_self v)
        simpa only [vec, Fin.cons_zero, Fin.cons_succ, hv0', smul_zero, zero_add,
          map_smul, hlift] using h1
      have hc_succ : ∀ i : Fin d, c i.succ = 0 :=
        Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hq
      rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ ↦ by rw [hc_succ i, zero_smul],
        add_zero] at hc
      exact fun j ↦ Fin.cases ((smul_eq_zero.mp hc).resolve_right hv_ne) hc_succ j
    let b : Module.Basis (Fin (d + 1)) K W :=
      basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
    refine ⟨b, fun f hf ↦ TauCeti.mem_strictUpperTriangular_iff.mpr fun i j hij ↦ ?_⟩
    have hb_apply (k : Fin (d + 1)) : b k = vec k := by simp [b]
    cases j using Fin.cases with
    | zero =>
      rw [LinearMap.toMatrix_apply, hb_apply, show f (vec 0) = 0 from hv_ann f hf, map_zero,
        Finsupp.zero_apply]
    | succ j' =>
      cases i using Fin.cases with
      | zero => exact absurd hij (not_le.mpr (Fin.succ_pos j'))
      | succ i' =>
        have hrepr_q : ∀ w : W, (b.repr w) i'.succ = bQ.repr (Submodule.mkQ L₀ w) i' := fun w ↦ by
          have hsum := congrArg (Submodule.mkQ L₀) (b.sum_repr w)
          rw [Fin.sum_univ_succ, map_add, map_sum, map_smul] at hsum
          have hv0' : Submodule.mkQ L₀ v = 0 :=
            (Submodule.Quotient.mk_eq_zero L₀).mpr (Submodule.mem_span_singleton_self v)
          simp only [hb_apply, vec, Fin.cons_zero, Fin.cons_succ, hv0', smul_zero, zero_add,
            map_smul, hlift] at hsum
          have hcomp := congrArg (fun x ↦ bQ.coord i' x) hsum
          rw [map_sum] at hcomp
          rw [Finset.sum_eq_single i'
            (fun x _ hx ↦ by simp [Module.Basis.coord_apply, Finsupp.single_eq_of_ne hx.symm])
            (by simp)] at hcomp
          simpa [Module.Basis.coord_apply] using hcomp
        rw [LinearMap.toMatrix_apply, hrepr_q, hb_apply,
          show Submodule.mkQ L₀ (f (vec j'.succ)) = mapQ ⟨f, hf⟩ (bQ j') by rw [← hlift j']; rfl,
          ← LinearMap.toMatrix_apply bQ bQ (mapQ ⟨f, hf⟩) i' j']
        exact TauCeti.mem_strictUpperTriangular_iff.mp
          (hbQ (mapQ ⟨f, hf⟩) ⟨⟨f, hf⟩, rfl⟩) i' j' (Fin.succ_le_succ_iff.mp hij)

/-- A matrix `e₀₀` of size `m ≥ 2` cannot differ from a scalar matrix by a nilpotent matrix. -/
private lemma not_isNilpotent_single_zero_zero_sub_smul
    {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m) (c : K) :
    ¬ IsNilpotent
      (Matrix.single (⟨0, by omega⟩ : Fin m) (⟨0, by omega⟩ : Fin m) (1 : K) - c • 1) := by
  intro ⟨k, hk⟩
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  let A : Matrix (Fin m) (Fin m) K := Matrix.single i0 i0 1 - c • 1
  have hdiag : A = Matrix.diagonal (fun i : Fin m ↦ if i = i0 then (1 : K) - c else -c) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = i0
      · subst hi; simp [A]
      · simp [A, hi, Ne.symm hi]
    · simp [A, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij,
        show ¬ (i0 = i ∧ i0 = j) from fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)]
  have hpow : A ^ k =
      Matrix.diagonal (fun i : Fin m ↦ (if i = i0 then (1 : K) - c else -c) ^ k) := by
    rw [hdiag, Matrix.diagonal_pow]; rfl
  have h0 : ((1 : K) - c) ^ k = 0 := by
    simpa using congrArg (fun M : Matrix (Fin m) (Fin m) K ↦ M i0 i0) (hpow.symm.trans hk)
  have h1 : (-c) ^ k = 0 := by
    simpa [hne.symm] using
      congrArg (fun M : Matrix (Fin m) (Fin m) K ↦ M i1 i1) (hpow.symm.trans hk)
  have hc0 : c = 0 := neg_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
  have h10 : (1 : K) - c = 0 := eq_zero_of_pow_eq_zero h0
  rw [hc0, sub_zero] at h10
  exact one_ne_zero h10

/-- Every strictly upper triangular matrix of size `m` is nilpotent. -/
private lemma isNilpotent_of_mem_strictUpperTriangular {K : Type*} [Field K] {m : ℕ}
    {Y : Matrix (Fin m) (Fin m) K} (hY : Y ∈ TauCeti.strictUpperTriangular K (Fin m)) :
    IsNilpotent Y := by
  refine ⟨m, ?_⟩
  have hpow : ∀ r : ℕ, ∀ i j : Fin m, j.1 < i.1 + r → (Y ^ r) i j = 0 := by
    intro r; induction r with
    | zero =>
      intro i j hij
      exact Matrix.one_apply_ne (fun h ↦ by subst h; omega)
    | succ r ihr =>
      intro i j hij
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hil : i < l
      · rw [ihr l j (by have : i.1 < l.1 := hil; omega), mul_zero]
      · rw [TauCeti.mem_strictUpperTriangular_iff.mp hY i l (not_lt.mp hil), zero_mul]
  ext i j; exact hpow m i j (by omega)

/-- A nilpotent upper-triangular matrix with constant diagonal `c` in size `m ≥ 1` has `c = 0`. -/
private lemma eq_zero_of_isNilpotent_smul_one_add_strictUpperTriangular
    {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) {c : K} {B : Matrix (Fin m) (Fin m) K}
    (hB : B ∈ TauCeti.strictUpperTriangular K (Fin m))
    (hnil : IsNilpotent (c • (1 : Matrix _ _ K) + B)) :
    c = 0 := by
  set M : Matrix (Fin m) (Fin m) K := c • 1 + B
  have hdiag (i : Fin m) : M i i = c := by
    simp [M, TauCeti.apply_diag_eq_zero_of_mem_strictUpperTriangular hB i]
  have hUT : M.BlockTriangular id :=
    TauCeti.mem_upperTriangular_iff_blockTriangular.mp (TauCeti.mem_upperTriangular_iff.mpr
      fun i j hij ↦ by
        simp [M, Matrix.one_apply_ne (ne_of_gt hij),
          TauCeti.mem_strictUpperTriangular_iff.mp hB i j hij.le])
  obtain ⟨k, hk⟩ := hnil
  have hpow_diag : ∀ r : ℕ, (M ^ r) ⟨0, hm⟩ ⟨0, hm⟩ = c ^ r := by
    intro r; induction r with
    | zero => simp
    | succ r ihr =>
      have hrUT : (M ^ r).BlockTriangular id := by
        clear ihr hk; induction r with
        | zero => exact Matrix.blockTriangular_one
        | succ r ih' => rw [pow_succ']; exact hUT.mul ih'
      rw [pow_succ', Matrix.mul_apply_diag_of_isUpperTriangular hUT hrUT, hdiag, ihr, pow_succ']
  have h0 := congrArg (fun X : Matrix (Fin m) (Fin m) K ↦ X ⟨0, hm⟩ ⟨0, hm⟩) hk
  rw [hpow_diag k] at h0
  exact eq_zero_of_pow_eq_zero h0

/-- An abelian Cartan subalgebra of `Module.End K W` whose elements all act as scalar plus
nilpotent forces `Module.finrank K W ≤ 1`. -/
private lemma finrank_le_one_of_isCartanSubalgebra_scalar_add_nilpotent
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (H : LieSubalgebra K (Module.End K W)) [IsLieAbelian H] [H.IsCartanSubalgebra]
    (χ : H →ₗ[K] K) (hnil : ∀ f : H, IsNilpotent (f.1 - χ f • LinearMap.id)) :
    Module.finrank K W ≤ 1 := by
  classical
  by_contra hgt
  have hm : 2 ≤ Module.finrank K W := by omega
  have hid_comm (g : Module.End K W) : ⁅(LinearMap.id : Module.End K W), g⁆ = 0 := by
    rw [LieRing.of_associative_ring_bracket, ← Module.End.one_eq_id, one_mul, mul_one, sub_self]
  have hid_mem : (LinearMap.id : Module.End K W) ∈ H := by
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H),
      LieSubalgebra.mem_normalizer_iff]
    intro y _; rw [hid_comm y]; exact H.zero_mem
  let N : LieSubalgebra K (Module.End K W) :=
    { carrier := {g | ∃ f : H, g = f.1 - χ f • LinearMap.id}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩
        refine ⟨f₁ + f₂, ?_⟩
        change f₁.1 - χ f₁ • LinearMap.id + (f₂.1 - χ f₂ • LinearMap.id) =
          (f₁.1 + f₂.1) - χ (f₁ + f₂) • LinearMap.id
        rw [map_add, add_smul]; abel
      smul_mem' := by
        rintro c _ ⟨f, rfl⟩
        refine ⟨c • f, ?_⟩
        simp only [SetLike.val_smul, map_smul, smul_eq_mul, smul_sub, smul_smul]
      lie_mem' := by
        rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩
        refine ⟨0, ?_⟩
        have hcomm : ⁅f₁.1, f₂.1⁆ = 0 := by
          simpa using congrArg Subtype.val (trivial_lie_zero H H f₁ f₂)
        have hid_r (g : Module.End K W) : ⁅g, (LinearMap.id : Module.End K W)⁆ = 0 := by
          rw [← lie_skew, hid_comm, neg_zero]
        simp [lie_sub, sub_lie, lie_smul, smul_lie, hcomm, hid_comm, hid_r] }
  have hN_le_H : N ≤ H := by rintro _ ⟨f, rfl⟩; exact H.sub_mem f.2 (H.smul_mem (χ f) hid_mem)
  have : IsLieAbelian N := ⟨fun x y ↦ Subtype.ext <| by
    simpa using congrArg Subtype.val
      (trivial_lie_zero H H ⟨x.1, hN_le_H x.2⟩ ⟨y.1, hN_le_H y.2⟩)⟩
  obtain ⟨b, hb⟩ := exists_basis_toMatrix_mem_strictUpperTriangular N
    (by rintro _ ⟨f, rfl⟩; exact hnil f)
  let e : Module.End K W ≃ₗ⁅K⁆ Matrix (Fin (Module.finrank K W)) (Fin (Module.finrank K W)) K :=
    (b.equivFun.lieConj).trans lieEquivMatrix'
  have he_apply (g : Module.End K W) : e g = LinearMap.toMatrix b b g := by
    ext i j
    have h1 : e g i j = (b.equivFun (g (b.equivFun.symm (Pi.single j 1)))) i := by
      change (LinearMap.toMatrix' (b.equivFun.conj g)) i j = _
      rw [LinearMap.toMatrix'_apply, LinearEquiv.conj_apply]
      rfl
    have hsymm : b.equivFun.symm (Pi.single j (1 : K)) = b j := by
      apply b.equivFun.injective; ext k
      simp [Pi.single_apply, eq_comm]
    rw [h1, hsymm, Module.Basis.equivFun_apply, LinearMap.toMatrix_apply]
  let U := TauCeti.strictUpperTriangular K (Fin (Module.finrank K W))
  let N_mat := N.map e.toLieHom
  let H_mat := H.map e.toLieHom
  have : H_mat.IsCartanSubalgebra :=
    (LieSubalgebra.isCartanSubalgebra_map_lieEquiv_iff e H).mpr inferInstance
  have hN_le_U : N_mat ≤ U := by
    rintro _ ⟨g, hg, rfl⟩; change e g ∈ U; rw [he_apply]; exact hb g hg
  have hH_decomp : ∀ A ∈ H_mat, ∃ c : K, ∃ B ∈ N_mat, A = c • (1 : Matrix _ _ K) + B := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨χ ⟨f, hf⟩, e (f - χ ⟨f, hf⟩ • LinearMap.id), ⟨_, ⟨⟨f, hf⟩, rfl⟩, rfl⟩, ?_⟩
    have h1 : e (LinearMap.id : Module.End K W) = 1 := by rw [he_apply, LinearMap.toMatrix_id]
    change e f = _
    conv_lhs => rw [show f = χ ⟨f, hf⟩ • LinearMap.id + (f - χ ⟨f, hf⟩ • LinearMap.id) by abel]
    rw [map_add, map_smul, h1]
  have hN_mem_of_nil : ∀ A ∈ H_mat, IsNilpotent A → A ∈ N_mat := fun A hA hAnil ↦ by
    obtain ⟨c, B, hB, rfl⟩ := hH_decomp A hA
    have hc0 := eq_zero_of_isNilpotent_smul_one_add_strictUpperTriangular
      (by omega : 0 < Module.finrank K W) (hN_le_U hB) hAnil
    simpa [hc0] using hB
  by_cases hEq : N_mat = U
  · let i0 : Fin (Module.finrank K W) := ⟨0, by omega⟩
    let E0 : Matrix (Fin (Module.finrank K W)) (Fin (Module.finrank K W)) K := Matrix.single i0 i0 1
    have hE0_UT : E0 ∈ TauCeti.upperTriangular K (Fin (Module.finrank K W)) :=
      TauCeti.mem_upperTriangular_iff.mpr fun i j hij ↦ by
        simp only [E0, Matrix.single_apply, ite_eq_right_iff, and_imp]
        rintro rfl rfl; exact absurd rfl (ne_of_gt hij)
    have hE0_norm : E0 ∈ H_mat.normalizer := by
      rw [LieSubalgebra.mem_normalizer_iff]; intro A hA
      obtain ⟨c, B, hB, rfl⟩ := hH_decomp A hA
      rw [lie_add, lie_smul, show ⁅E0, (1 : Matrix _ _ K)⁆ = 0 by
        rw [LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self], smul_zero, zero_add]
      have hlie_U : ⁅E0, B⁆ ∈ U := TauCeti.lie_mem_strictUpperTriangular hE0_UT
        (TauCeti.strictUpperTriangular_le_upperTriangular (hN_le_U hB))
      rw [← hEq] at hlie_U; obtain ⟨g, hg, hg_eq⟩ := hlie_U; exact ⟨g, hN_le_H hg, hg_eq⟩
    rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hE0_norm
    obtain ⟨f, hf, hfE0⟩ := hE0_norm
    have hnilE0 : IsNilpotent (E0 - χ ⟨f, hf⟩ • (1 : Matrix _ _ K)) := by
      have h1 : e (LinearMap.id : Module.End K W) = 1 := by rw [he_apply, LinearMap.toMatrix_id]
      have hmap : e (f - χ ⟨f, hf⟩ • LinearMap.id) = E0 - χ ⟨f, hf⟩ • 1 := by
        rw [map_sub, map_smul, h1, show e f = E0 from hfE0]
      rw [← hmap]; obtain ⟨k, hk⟩ := hnil ⟨f, hf⟩; refine ⟨k, ?_⟩
      have he_pow : ∀ r, (e (f - χ ⟨f, hf⟩ • LinearMap.id)) ^ r =
          e ((f - χ ⟨f, hf⟩ • LinearMap.id) ^ r) := fun r ↦ by
        induction r with
        | zero => rw [pow_zero, pow_zero, Module.End.one_eq_id, he_apply, LinearMap.toMatrix_id]
        | succ r ihr =>
          rw [pow_succ', pow_succ', ihr, he_apply, he_apply, he_apply, ← LinearMap.toMatrix_mul]
      rw [he_pow k, hk, map_zero]
    exact not_isNilpotent_single_zero_zero_sub_smul hm (χ ⟨f, hf⟩) hnilE0
  · let N_in_U : LieSubalgebra K U := LieSubalgebra.ofLe hN_le_U
    have hlt_top : N_in_U < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
      hEq (le_antisymm hN_le_U fun A hA ↦ (LieSubalgebra.mem_ofLe hN_le_U ⟨A, hA⟩).mp
        (by change (⟨A, hA⟩ : U) ∈ N_in_U; rw [htop]; trivial))
    obtain ⟨⟨Y, hYU⟩, hYnorm, hYnot⟩ :=
      IsConcreteLE.exists_of_lt (PaperLib.LieSubalgebra.lt_normalizer_of_lt_of_isNilpotent hlt_top)
    have hY_Hnorm : Y ∈ H_mat.normalizer := by
      rw [LieSubalgebra.mem_normalizer_iff]; intro A hA
      obtain ⟨c, B, hB, rfl⟩ := hH_decomp A hA
      rw [lie_add, lie_smul, show ⁅Y, (1 : Matrix _ _ K)⁆ = 0 by
        rw [LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self], smul_zero, zero_add]
      have hB_in : (⟨B, hN_le_U hB⟩ : U) ∈ N_in_U :=
        (LieSubalgebra.mem_ofLe hN_le_U ⟨B, hN_le_U hB⟩).mpr hB
      have hlie_N : ⁅Y, B⁆ ∈ N_mat := (LieSubalgebra.mem_ofLe hN_le_U _).mp
        ((LieSubalgebra.mem_normalizer_iff N_in_U ⟨Y, hYU⟩).mp hYnorm _ hB_in)
      obtain ⟨g, hg, hg_eq⟩ := hlie_N; exact ⟨g, hN_le_H hg, hg_eq⟩
    rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hY_Hnorm
    exact hYnot ((LieSubalgebra.mem_ofLe hN_le_U ⟨Y, hYU⟩).mpr
      (hN_mem_of_nil Y hY_Hnorm (isNilpotent_of_mem_strictUpperTriangular hYU)))

/-- On a 1-dimensional vector space over a field `K`, any nilpotent endomorphism is zero. -/
private lemma eq_zero_of_isNilpotent_of_finrank_eq_one
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hW1 : Module.finrank K W = 1) {T : Module.End K W} (hnil : IsNilpotent T) : T = 0 := by
  classical
  have : Unique (Module.Free.ChooseBasisIndex K W) :=
    (Fintype.card_eq_one_iff_nonempty_unique.mp
      (by rw [← Module.finrank_eq_card_chooseBasisIndex, hW1])).some
  let e0 := Module.Free.chooseBasis K W default
  have he0 : e0 ≠ 0 := (Module.Free.chooseBasis K W).ne_zero default
  set c : K := (Module.Free.chooseBasis K W).repr (T e0) default
  have hc : T e0 = c • e0 := by
    have hrepr := (Module.Free.chooseBasis K W).sum_repr (T e0)
    rw [Fintype.sum_unique] at hrepr; exact hrepr.symm
  obtain ⟨k, hk⟩ := hnil
  have hpow : ∀ m, (T ^ m) e0 = c ^ m • e0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', mul_apply_eq_comp, ihm, map_smul, hc, smul_smul, mul_comm, pow_succ']
  have hc0 : c = 0 := by
    have h0 := congrArg (fun f : Module.End K W ↦ f e0) hk
    rw [hpow k, LinearMap.zero_apply] at h0
    exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0).resolve_right he0)
  ext w
  have hw := (Module.Free.chooseBasis K W).sum_repr w
  rw [Fintype.sum_unique] at hw
  rw [← hw, map_smul, hc, hc0, zero_smul, smul_zero, LinearMap.zero_apply]

/-- **Dimension rigidity for abelian Cartan subalgebras of `End K V`**: over an algebraically
closed field `K`, every abelian Cartan subalgebra of `Module.End K V` has dimension
`Module.finrank K V`. -/
private lemma finrank_eq_of_isCartanSubalgebra_end
    {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (H : LieSubalgebra K (Module.End K V))
    [IsLieAbelian H] [H.IsCartanSubalgebra] :
    Module.finrank K H = Module.finrank K V := by
  classical
  let P (χ : LieModule.Weight K H V) : Module.End K V := TauCeti.genWeightSpaceProjection K H V χ
  have hP_comm (χ : LieModule.Weight K H V) (h : H) : ⁅P χ, h.1⁆ = 0 := by
    rw [LieRing.of_associative_ring_bracket, sub_eq_zero]; ext v
    have hv := TauCeti.sum_genWeightSpaceProjection_apply (K := K) (L := H) (M := V) v
    conv_lhs => rw [← hv]
    conv_rhs => rw [← hv]
    simp only [mul_apply_eq_comp, map_sum]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    have hmem : h.1 (P ψ v) ∈ LieModule.genWeightSpace V (ψ : H → K) :=
      (LieModule.genWeightSpace V (ψ : H → K)).lie_mem
        (TauCeti.genWeightSpaceProjection_apply_mem ψ v)
    rcases eq_or_ne ψ χ with rfl | hne
    · rw [TauCeti.genWeightSpaceProjection_apply_of_mem hmem,
        TauCeti.genWeightSpaceProjection_apply_apply]
    · rw [TauCeti.genWeightSpaceProjection_apply_of_mem_of_ne hne hmem,
        TauCeti.genWeightSpaceProjection_apply_apply_of_ne hne, map_zero]
  have hP_mem (χ : LieModule.Weight K H V) : P χ ∈ H := by
    suffices hnorm : P χ ∈ H.normalizer by
      rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hnorm
    rw [LieSubalgebra.mem_normalizer_iff]; intro y hy
    rw [hP_comm χ ⟨y, hy⟩]; exact H.zero_mem
  have hPh_mem (χ : LieModule.Weight K H V) (h : H) : P χ * h.1 ∈ H := by
    suffices hnorm : P χ * h.1 ∈ H.normalizer by
      rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hnorm
    rw [LieSubalgebra.mem_normalizer_iff]; intro y hy
    have hPy : P χ * y = y * P χ := sub_eq_zero.mp (hP_comm χ ⟨y, hy⟩)
    have hhy : h.1 * y = y * h.1 := sub_eq_zero.mp (by
      have h0 : ⁅h.1, y⁆ = 0 := by
        simpa using congrArg Subtype.val (trivial_lie_zero H H h ⟨y, hy⟩)
      exact h0)
    rw [show ⁅P χ * h.1, y⁆ = 0 by
      rw [LieRing.of_associative_ring_bracket, mul_assoc, hhy, ← mul_assoc, hPy, mul_assoc,
        sub_self]]
    exact H.zero_mem
  have hW_dim (χ : LieModule.Weight K H V) :
      Module.finrank K (LieModule.genWeightSpace V (χ : H → K)) = 1 := by
    set W := LieModule.genWeightSpace V (χ : H → K)
    have hpos : 0 < Module.finrank K W := by
      have : Nontrivial W := (LieSubmodule.nontrivial_iff_ne_bot K H V).mpr χ.genWeightSpace_ne_bot
      exact Module.finrank_pos
    let q : V →ₗ[K] W := (P χ).codRestrict W.toSubmodule (fun v ↦
      TauCeti.genWeightSpaceProjection_apply_mem χ v)
    have hq_sub (w : W) : q w.1 = w :=
      Subtype.ext (TauCeti.genWeightSpaceProjection_apply_of_mem w.2)
    let ext0 : Module.End K W →ₗ⁅K⁆ Module.End K V :=
      { toFun := fun f ↦ W.toSubmodule.subtype ∘ₗ f ∘ₗ q
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
        map_lie' := fun {f g} ↦ LinearMap.ext fun v ↦ by
          change ((f * g - g * f) (q v) : V) =
            (f (q (g (q v) : V)) : V) - (g (q (f (q v) : V)) : V)
          simp only [hq_sub, LinearMap.sub_apply, mul_apply_eq_comp]
          rfl }
    have hext0_inj : Function.Injective ext0 := fun f g hfg ↦ LinearMap.ext fun w ↦
      Subtype.ext (by simpa [ext0, hq_sub] using congrArg (fun T : Module.End K V ↦ T w.1) hfg)
    let Hχ : LieSubalgebra K (Module.End K W) := H.comap ext0
    have : IsLieAbelian Hχ := ⟨fun x y ↦ Subtype.ext (hext0_inj <| by
      change ext0 ⁅x.1, y.1⁆ = ext0 0; rw [LieHom.map_lie, map_zero]
      exact congrArg Subtype.val (trivial_lie_zero H H ⟨ext0 x.1, x.2⟩ ⟨ext0 y.1, y.2⟩))⟩
    have : Hχ.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun g hg ↦ by
      change ext0 g ∈ H
      suffices hnorm : ext0 g ∈ H.normalizer by
        rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hnorm
      rw [LieSubalgebra.mem_normalizer_iff]; intro y hy
      have hyW : ∀ w ∈ W.toSubmodule, y w ∈ W.toSubmodule := fun _ hw ↦
        W.lie_mem (x := (⟨y, hy⟩ : H)) hw
      let y_res : Module.End K W := y.restrict hyW
      have hPy (v : V) : P χ (y v) = y (P χ v) := by
        simpa [LieRing.of_associative_ring_bracket, sub_eq_zero] using
          congrArg (fun T : Module.End K V ↦ T v) (hP_comm χ ⟨y, hy⟩)
      have hy_res_mem : y_res ∈ Hχ := by
        change ext0 y_res ∈ H
        rw [show ext0 y_res = P χ * y from LinearMap.ext fun v ↦ by
          change (y_res (q v) : V) = P χ (y v); rw [hPy]; rfl]
        exact hPh_mem χ ⟨y, hy⟩
      have hcomm_ext : ⁅ext0 g, y⁆ = ext0 ⁅g, y_res⁆ := LinearMap.ext fun v ↦ by
        have hqy : q (y v) = y_res (q v) := Subtype.ext (hPy v)
        change (g (q (y v)) : V) - y (g (q v) : V) = ((g (y_res (q v)) - y_res (g (q v))) : W)
        rw [hqy, Submodule.coe_sub]; rfl
      rw [hcomm_ext]
      exact (LieSubalgebra.mem_normalizer_iff Hχ g).mp hg y_res hy_res_mem) Hχ.le_normalizer⟩
    let χ_lin : Hχ →ₗ[K] K :=
      { toFun := fun f ↦ (χ : H →ₗ[K] K) ⟨ext0 f.1, f.2⟩
        map_add' := fun f g ↦ map_add (χ : H →ₗ[K] K) ⟨ext0 f.1, f.2⟩ ⟨ext0 g.1, g.2⟩
        map_smul' := fun c f ↦ by
          change (χ : H →ₗ[K] K) (c • ⟨ext0 f.1, f.2⟩) = _; simp [map_smul] }
    have hnil_Hχ : ∀ f : Hχ, IsNilpotent (f.1 - χ_lin f • LinearMap.id) := fun f ↦ by
      have h := LieModule.isNilpotent_toEnd_sub_algebraMap V (χ : H → K) ⟨ext0 f.1, f.2⟩
      have htoEnd : LieModule.toEnd K H W ⟨ext0 f.1, f.2⟩ = f.1 :=
        LinearMap.ext fun w ↦ Subtype.ext (by
          change ext0 f.1 w.1 = (f.1 w).1
          simp [ext0, hq_sub])
      rw [htoEnd, Module.algebraMap_end_eq_smul_id] at h
      exact h
    have hle1 := finrank_le_one_of_isCartanSubalgebra_scalar_add_nilpotent Hχ χ_lin hnil_Hχ
    omega
  have hP_span (h : H) : h.1 = ∑ χ : LieModule.Weight K H V, χ h • P χ := by
    ext v
    conv_lhs => rw [← TauCeti.sum_genWeightSpaceProjection_apply (K := K) (L := H) (M := V) v]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    set W := LieModule.genWeightSpace V (χ : H → K)
    have hzero := eq_zero_of_isNilpotent_of_finrank_eq_one (hW_dim χ)
      (LieModule.isNilpotent_toEnd_sub_algebraMap V (χ : H → K) h)
    have hact := congrArg (fun f : Module.End K W ↦
      (f ⟨P χ v, TauCeti.genWeightSpaceProjection_apply_mem χ v⟩).1) hzero
    simp only [LinearMap.sub_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero] at hact
    exact sub_eq_zero.mp hact
  let P_in_H (χ : LieModule.Weight K H V) : H := ⟨P χ, hP_mem χ⟩
  have hli : LinearIndependent K P_in_H := by
    rw [Fintype.linearIndependent_iff]; intro c hc χ
    obtain ⟨w, hw_mem, hw_ne⟩ := χ.exists_ne_zero
    have hsum_val : (∑ i : LieModule.Weight K H V, c i • P_in_H i).1 =
        ∑ i : LieModule.Weight K H V, c i • P i := by
      change H.incl (∑ i, c i • P_in_H i) = _; simp [map_sum, P_in_H]
    have h1 := congrArg (fun f : H ↦ f.1 w) hc
    rw [hsum_val] at h1
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, ZeroMemClass.coe_zero,
      LinearMap.zero_apply] at h1
    rw [Finset.sum_eq_single χ (fun ψ _ hne ↦ by
      rw [TauCeti.genWeightSpaceProjection_apply_of_mem_of_ne hne.symm hw_mem, smul_zero])
      (by simp), TauCeti.genWeightSpaceProjection_apply_of_mem hw_mem] at h1
    exact (smul_eq_zero.mp h1).resolve_right hw_ne
  have hsp : ⊤ ≤ Submodule.span K (Set.range P_in_H) := fun h _ ↦ by
    rw [show h = ∑ χ : LieModule.Weight K H V, χ h • P_in_H χ from Subtype.ext <| by
      change h.1 = H.incl (∑ χ, χ h • P_in_H χ); rw [map_sum]; simpa [P_in_H] using hP_span h]
    exact Submodule.sum_mem _ fun χ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨χ, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp),
    TauCeti.finrank_eq_sum_finrank_of_isInternal (TauCeti.isInternal_genWeightSpace K H V)]
  have hsum1 : ∑ i : LieModule.Weight K H V,
      Module.finrank K (LieModule.genWeightSpace V (i : H → K)).toSubmodule =
      ∑ _i : LieModule.Weight K H V, 1 := Finset.sum_congr rfl fun χ _ ↦ hW_dim χ
  rw [hsum1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

namespace PaperLib.LieAlgebra

open _root_.LieAlgebra

/-- **Dimension rigidity for abelian Cartan subalgebras of `gl n K`**: over an algebraically closed
field `K`, every abelian Cartan subalgebra of `Matrix n n K` has dimension `Fintype.card n`. -/
theorem finrank_eq_card_of_isCartanSubalgebra_matrix
    {K n : Type*} [Field K] [IsAlgClosed K] [Fintype n] [DecidableEq n]
    (H : LieSubalgebra K (Matrix n n K)) [IsLieAbelian H] [H.IsCartanSubalgebra] :
    Module.finrank K H = Fintype.card n := by
  let e : Matrix n n K ≃ₗ⁅K⁆ Module.End K (n → K) := lieEquivMatrix'.symm
  let H' : LieSubalgebra K (Module.End K (n → K)) := H.map (e : Matrix n n K →ₗ⁅K⁆ _)
  have : IsLieAbelian H' := ⟨fun x y ↦ by
    obtain ⟨a, ha, hax⟩ := x.2; obtain ⟨b, hb, hby⟩ := y.2
    apply Subtype.ext; change ⁅x.1, y.1⁆ = 0; rw [← hax, ← hby]
    have hab : ⁅a, b⁆ = 0 := by
      simpa using congrArg Subtype.val (trivial_lie_zero H H ⟨a, ha⟩ ⟨b, hb⟩)
    change ⁅e a, e b⁆ = 0; rw [← LieEquiv.map_lie, hab, map_zero]⟩
  have : H'.IsCartanSubalgebra :=
    (LieSubalgebra.isCartanSubalgebra_map_lieEquiv_iff e H).mpr inferInstance
  rw [(e.lieSubalgebraMap H).toLinearEquiv.finrank_eq, finrank_eq_of_isCartanSubalgebra_end H',
    Module.finrank_pi]

end PaperLib.LieAlgebra

end AlgClosedGL

/-! ### Part 2: Abelian Cartan Subalgebras of `sl n K` over Arbitrary Fields -/

section FieldSL

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct

namespace PaperLib.LieAlgebra.SpecialLinear

open _root_.LieAlgebra.SpecialLinear _root_.LieAlgebra

/-- Scalar extension of a Lie subalgebra `H` of `L` to `A ⊗[R] L`. -/
private def baseChangeSubalgebra {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] (H : LieSubalgebra R L) : LieSubalgebra A (A ⊗[R] L) where
  __ := H.toSubmodule.baseChange A
  lie_mem' {x y} hx hy := by
    rw [Submodule.mem_carrier, SetLike.mem_coe, Submodule.baseChange_eq_span] at hx hy
    refine Submodule.span_induction (p := fun x _ ↦ ⁅x, y⁆ ∈ H.toSubmodule.baseChange A)
      ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [add_lie]; exact (H.toSubmodule.baseChange A).add_mem hu hv)
      (fun c _ _ hu ↦ by rw [smul_lie]; exact (H.toSubmodule.baseChange A).smul_mem c hu) hx
    rintro _ ⟨a, ha, rfl⟩
    refine Submodule.span_induction
      (p := fun y _ ↦ ⁅(1 : A) ⊗ₜ[R] a, y⁆ ∈ H.toSubmodule.baseChange A) ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [lie_add]; exact (H.toSubmodule.baseChange A).add_mem hu hv)
      (fun c _ _ hu ↦ by rw [lie_smul]; exact (H.toSubmodule.baseChange A).smul_mem c hu) hy
    rintro _ ⟨b, hb, rfl⟩
    change ⁅(1 : A) ⊗ₜ[R] a, (1 : A) ⊗ₜ[R] b⁆ ∈ H.toSubmodule.baseChange A
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
    exact Submodule.tmul_mem_baseChange_of_mem 1 (H.lie_mem ha hb)

private lemma baseChangeSubalgebra_isLieAbelian {K F L : Type*} [Field K] [Field F] [Algebra K F]
    [LieRing L] [LieAlgebra K L] (H : LieSubalgebra K L) [IsLieAbelian H] :
    IsLieAbelian (baseChangeSubalgebra (A := F) H) := ⟨fun x y ↦ Subtype.ext <| by
  change ⁅x.1, y.1⁆ = 0
  have hx : x.1 ∈ H.toSubmodule.baseChange F := x.2
  have hy : y.1 ∈ H.toSubmodule.baseChange F := y.2
  rw [Submodule.baseChange_eq_span] at hx hy
  refine Submodule.span_induction (p := fun u _ ↦ ⁅u, y.1⁆ = 0) ?_ (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [add_lie, hu, hv, add_zero])
    (fun _ _ _ hu ↦ by rw [smul_lie, hu, smul_zero]) hx
  rintro _ ⟨a, ha, rfl⟩
  refine Submodule.span_induction (p := fun v _ ↦ ⁅(1 : F) ⊗ₜ[K] a, v⁆ = 0) ?_ (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [lie_add, hu, hv, add_zero])
    (fun _ _ _ hu ↦ by rw [lie_smul, hu, smul_zero]) hy
  rintro _ ⟨b, hb, rfl⟩
  have hab : ⁅a, b⁆ = 0 := by
    simpa using congrArg Subtype.val (trivial_lie_zero H H ⟨a, ha⟩ ⟨b, hb⟩)
  change ⁅(1 : F) ⊗ₜ[K] a, (1 : F) ⊗ₜ[K] b⁆ = 0
  rw [LieAlgebra.ExtendScalars.bracket_tmul, hab, TensorProduct.tmul_zero]⟩

private lemma baseChangeSubalgebra_isCartan {K F L : Type*} [Field K] [Field F] [Algebra K F]
    [LieRing L] [LieAlgebra K L] (H : LieSubalgebra K L) [IsLieAbelian H]
    [H.IsCartanSubalgebra] :
    (baseChangeSubalgebra (A := F) H).IsCartanSubalgebra := by
  classical
  have : IsLieAbelian (baseChangeSubalgebra (A := F) H) := baseChangeSubalgebra_isLieAbelian H
  refine ⟨inferInstance, le_antisymm (fun x hx ↦ ?_)
    (baseChangeSubalgebra (A := F) H).le_normalizer⟩
  obtain ⟨ι, ⟨bF⟩⟩ := Module.Basis.exists_basis K F
  let e : (ι →₀ L) ≃ₗ[K] F ⊗[K] L :=
    (TensorProduct.finsuppScalarLeft K L ι).symm.trans
      (TensorProduct.congr bF.repr.symm (LinearEquiv.refl K L))
  have he_single (i : ι) (l : L) : e (Finsupp.single i l) = bF i ⊗ₜ[K] l := by simp [e]
  set f := e.symm x
  have hx_eq : x = f.sum fun i l ↦ bF i ⊗ₜ[K] l := by
    conv_lhs => rw [← e.apply_symm_apply x]
    change e f = _
    conv_lhs => rw [← Finsupp.sum_single f]
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ he_single i (f i)
  have hf_mem (i : ι) : f i ∈ H := by
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H),
      LieSubalgebra.mem_normalizer_iff]
    intro y hy
    have hxy : ⁅x, (1 : F) ⊗ₜ[K] y⁆ ∈ baseChangeSubalgebra (A := F) H :=
      (LieSubalgebra.mem_normalizer_iff _ x).mp hx _ (Submodule.tmul_mem_baseChange_of_mem 1 hy)
    let proj : F ⊗[K] L →ₗ[K] L :=
      (TensorProduct.lid K L).toLinearMap ∘ₗ TensorProduct.map (bF.coord i) LinearMap.id
    have hproj_tmul (c : F) (l : L) : proj (c ⊗ₜ[K] l) = bF.coord i c • l := by simp [proj]
    have hproj_baseChange : ∀ z ∈ H.toSubmodule.baseChange F, proj z ∈ H := fun z hz ↦ by
      obtain ⟨t, ht⟩ := (Submodule.toBaseChange.toLinearEquiv F H.toSubmodule).surjective ⟨z, hz⟩
      have hzt : z = LinearMap.lTensor F H.toSubmodule.subtype t :=
        (congrArg Subtype.val ht).symm
      rw [hzt]
      clear ht hz z hzt
      induction t using TensorProduct.inductionOn with
      | tmul c h =>
        rw [LinearMap.lTensor_tmul, Submodule.coe_subtype, hproj_tmul]; exact H.smul_mem _ h.2
      | add u v hu hv => rw [map_add, map_add]; exact H.add_mem hu hv
    have hsum_lie (s : Finset ι) (g : ι → F ⊗[K] L) (w : F ⊗[K] L) :
        ⁅∑ j ∈ s, g j, w⁆ = ∑ j ∈ s, ⁅g j, w⁆ := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, add_lie, ih, Finset.sum_insert ha]
    have hproj_xy : proj ⁅x, (1 : F) ⊗ₜ[K] y⁆ = ⁅f i, y⁆ := by
      rw [hx_eq, Finsupp.sum, hsum_lie, map_sum, Finset.sum_eq_single i]
      · simp [LieAlgebra.ExtendScalars.bracket_tmul, hproj_tmul]
      · intro j _ hji; simp [LieAlgebra.ExtendScalars.bracket_tmul, hproj_tmul, hji]
      · intro hi
        rw [Finsupp.notMem_support_iff.mp hi, TensorProduct.tmul_zero, zero_lie, map_zero]
    rw [← hproj_xy]
    exact hproj_baseChange _ hxy
  rw [hx_eq, Finsupp.sum]
  exact (baseChangeSubalgebra (A := F) H).toSubmodule.sum_mem fun i _ ↦
    Submodule.tmul_mem_baseChange_of_mem (bF i) (hf_mem i)

/-- Over an algebraically closed field `K` with `(Fintype.card n : K) ≠ 0`, every abelian Cartan
subalgebra `H` of `sl n K` satisfies `Module.finrank K H + 1 = Fintype.card n`. -/
private lemma finrank_eq_card_sub_one_of_isCartanSubalgebra_algClosed
    {K n : Type*} [Field K] [IsAlgClosed K] [Fintype n] [DecidableEq n]
    (hcard : (Fintype.card n : K) ≠ 0) (H : LieSubalgebra K (sl n K))
    [IsLieAbelian H] [H.IsCartanSubalgebra] :
    Module.finrank K H + 1 = Fintype.card n := by
  let H_gl : LieSubalgebra K (Matrix n n K) := H.map (sl n K).incl
  have h1l (X : Matrix n n K) : ⁅(1 : Matrix n n K), X⁆ = 0 := by
    rw [LieRing.of_associative_ring_bracket, one_mul, mul_one, sub_self]
  have h1r (X : Matrix n n K) : ⁅X, (1 : Matrix n n K)⁆ = 0 := by
    rw [← lie_skew, h1l, neg_zero]
  let G : LieSubalgebra K (Matrix n n K) :=
    { carrier := {A | ∃ c : K, ∃ B ∈ H_gl, A = c • (1 : Matrix n n K) + B}
      zero_mem' := ⟨0, 0, H_gl.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨c₁, B₁, hB₁, rfl⟩ ⟨c₂, B₂, hB₂, rfl⟩
        exact ⟨c₁ + c₂, B₁ + B₂, H_gl.add_mem hB₁ hB₂, by rw [add_smul]; abel⟩
      smul_mem' := by
        rintro r _ ⟨c, B, hB, rfl⟩
        exact ⟨r * c, r • B, H_gl.smul_mem r hB, by rw [smul_add, smul_smul]⟩
      lie_mem' := by
        rintro _ _ ⟨c₁, B₁, hB₁, rfl⟩ ⟨c₂, B₂, hB₂, rfl⟩
        exact ⟨0, ⁅B₁, B₂⁆, H_gl.lie_mem hB₁ hB₂, by
          simp [add_lie, lie_add, smul_lie, lie_smul, h1l, h1r]⟩ }
  have : IsLieAbelian G := ⟨fun x y ↦ Subtype.ext <| by
    obtain ⟨c₁, _, ⟨b₁, hb₁, rfl⟩, hx⟩ := x.2
    obtain ⟨c₂, _, ⟨b₂, hb₂, rfl⟩, hy⟩ := y.2
    have hb : ⁅(b₁ : Matrix n n K), (b₂ : Matrix n n K)⁆ = 0 := by
      simpa using congrArg (fun z : sl n K ↦ z.1)
        (congrArg Subtype.val (trivial_lie_zero H H ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩))
    change ⁅x.1, y.1⁆ = 0; rw [hx, hy]
    simp [add_lie, lie_add, smul_lie, lie_smul, h1l, h1r, hb]⟩
  have : G.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun X hX ↦ by
    let c : K := X.trace / (Fintype.card n : K)
    let Y : Matrix n n K := X - c • 1
    have hY_sl : Y ∈ sl n K := by
      rw [mem_sl_iff]; simp [Y, c, Matrix.trace_one, div_mul_cancel₀ _ hcard]
    have hY_norm : (⟨Y, hY_sl⟩ : sl n K) ∈ H.normalizer := by
      rw [LieSubalgebra.mem_normalizer_iff]; intro b hb
      have hbG : (b : Matrix n n K) ∈ G := ⟨0, b.1, ⟨b, hb, rfl⟩, by simp⟩
      obtain ⟨r, _, ⟨b', hb', rfl⟩, hEq⟩ :=
        (LieSubalgebra.mem_normalizer_iff G X).mp hX _ hbG
      have hEq' : ⁅X, (b : Matrix n n K)⁆ = r • (1 : Matrix n n K) + b'.1 := hEq
      have htr : (r • (1 : Matrix n n K) + b'.1).trace = 0 := by
        rw [← hEq']; exact LieAlgebra.matrix_trace_commutator_zero n K X b.1
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, mem_sl_iff.mp b'.2, add_zero,
        smul_eq_mul] at htr
      have hr0 : r = 0 := (mul_eq_zero.mp htr).resolve_right hcard
      have hYb : ⁅(⟨Y, hY_sl⟩ : sl n K), b⁆ = b' := Subtype.ext <| by
        change ⁅X - c • 1, (b : Matrix n n K)⁆ = b'.1
        rw [sub_lie, smul_lie, h1l, smul_zero, sub_zero, hEq', hr0, zero_smul, zero_add]
      rw [hYb]; exact hb'
    rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hY_norm
    exact ⟨c, Y, ⟨⟨Y, hY_sl⟩, hY_norm, rfl⟩, by simp [Y]⟩) G.le_normalizer⟩
  have hinf : G.toSubmodule ⊓ (sl n K).toSubmodule = H_gl.toSubmodule := by
    ext A; simp only [Submodule.mem_inf, LieSubalgebra.mem_toSubmodule]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨c, _, ⟨b, hb, rfl⟩, rfl⟩, hAsl⟩
      have htr : (c • (1 : Matrix n n K) + b.1).trace = 0 := mem_sl_iff.mp hAsl
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, mem_sl_iff.mp b.2, add_zero,
        smul_eq_mul] at htr
      have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_right hcard
      rw [hc0, zero_smul, zero_add]
      exact ⟨b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨0, b.1, ⟨b, hb, rfl⟩, by simp⟩, b.2⟩
  have hH_gl_dim : Module.finrank K H = Module.finrank K H_gl :=
    (Submodule.equivMapOfInjective ((sl n K).incl : sl n K →ₗ[K] Matrix n n K)
      (fun _ _ h ↦ Subtype.ext h) H.toSubmodule).finrank_eq
  have h1G : (1 : Matrix n n K) ∈ G.toSubmodule := ⟨1, 0, H_gl.zero_mem, by simp⟩
  have hcodim := TauCeti.finrank_inf_sl_add_one hcard h1G
  rw [hinf] at hcodim
  rw [hH_gl_dim]
  exact hcodim.trans (PaperLib.LieAlgebra.finrank_eq_card_of_isCartanSubalgebra_matrix G)

/-- **Rank rigidity for abelian Cartan subalgebras of `sl n K`**: over any field `K` in which
`Fintype.card n` is nonzero, every abelian Cartan subalgebra `H` of `sl n K` has dimension
`Fintype.card n - 1` (written untruncated as `Module.finrank K H + 1 = Fintype.card n`). -/
theorem finrank_eq_card_sub_one_of_isCartanSubalgebra
    {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (hcard : (Fintype.card n : K) ≠ 0) (H : LieSubalgebra K (sl n K))
    [IsLieAbelian H] [H.IsCartanSubalgebra] :
    Module.finrank K H + 1 = Fintype.card n := by
  let F := AlgebraicClosure K
  let eMat : F ⊗[K] Matrix n n K ≃ₗ⁅F⁆ Matrix n n F := TauCeti.matrixBaseChangeLieEquiv n K F
  let emb : F ⊗[K] sl n K →ₗ⁅F⁆ Matrix n n F :=
    eMat.toLieHom.comp
      { toFun := TensorProduct.map LinearMap.id (sl n K).incl.toLinearMap
        map_add' := map_add _
        map_smul' := fun c x ↦ by
          induction x using TensorProduct.inductionOn with
          | tmul a X => simp [TensorProduct.smul_tmul']
          | add x y hx hy => simp [smul_add, hx, hy]
        map_lie' := fun {x y} ↦ by
          induction x using TensorProduct.inductionOn with
          | tmul a X =>
            induction y using TensorProduct.inductionOn with
            | tmul b Y => simp [LieAlgebra.ExtendScalars.bracket_tmul]
            | add y z hy hz => simp [lie_add, hy, hz]
          | add x z hx hz => simp [add_lie, hx, hz] }
  have hemb_tmul (a : F) (X : sl n K) : emb (a ⊗ₜ[K] X) = a • X.1.map (algebraMap K F) := by
    simp [emb, eMat]
  have hemb_sl (x : F ⊗[K] sl n K) : emb x ∈ sl n F := by
    induction x using TensorProduct.inductionOn with
    | tmul a X =>
      rw [hemb_tmul, mem_sl_iff, Matrix.trace_smul]
      have htr : (X.1.map (algebraMap K F)).trace = algebraMap K F X.1.trace := by
        simp [Matrix.trace, map_sum]
      rw [htr, mem_sl_iff.mp X.2, map_zero, smul_zero]
    | add x y hx hy => rw [map_add]; exact (sl n F).add_mem hx hy
  have hemb_inj : Function.Injective emb :=
    eMat.injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap _ (fun _ _ h ↦ Subtype.ext h))
  let eSL_hom : F ⊗[K] sl n K →ₗ⁅F⁆ sl n F :=
    { toFun := fun x ↦ ⟨emb x, hemb_sl x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add emb x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul emb c x)
      map_lie' := fun {x y} ↦ Subtype.ext (LieHom.map_lie emb x y) }
  have heSL_inj : Function.Injective eSL_hom := fun x y h ↦ hemb_inj (congrArg Subtype.val h)
  have heSL_surj : Function.Surjective eSL_hom := by
    change Function.Surjective eSL_hom.toLinearMap
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj heSL_inj).trans
      (by rw [Module.finrank_baseChange, TauCeti.finrank_sl, TauCeti.finrank_sl]))
  let eSL : F ⊗[K] sl n K ≃ₗ⁅F⁆ sl n F := LieEquiv.ofBijective eSL_hom ⟨heSL_inj, heSL_surj⟩
  let H_bc : LieSubalgebra F (F ⊗[K] sl n K) := baseChangeSubalgebra (A := F) H
  have : IsLieAbelian H_bc := baseChangeSubalgebra_isLieAbelian H
  have : H_bc.IsCartanSubalgebra := baseChangeSubalgebra_isCartan H
  let H_F : LieSubalgebra F (sl n F) := H_bc.map (eSL : F ⊗[K] sl n K →ₗ⁅F⁆ sl n F)
  have : IsLieAbelian H_F := ⟨fun x y ↦ by
    obtain ⟨a, ha, hax⟩ := x.2; obtain ⟨b, hb, hby⟩ := y.2
    apply Subtype.ext; change ⁅x.1, y.1⁆ = 0; rw [← hax, ← hby]
    have hab : ⁅a, b⁆ = 0 := by
      simpa using congrArg Subtype.val (trivial_lie_zero H_bc H_bc ⟨a, ha⟩ ⟨b, hb⟩)
    change ⁅eSL a, eSL b⁆ = 0; rw [← LieEquiv.map_lie, hab, map_zero]⟩
  have : H_F.IsCartanSubalgebra :=
    (LieSubalgebra.isCartanSubalgebra_map_lieEquiv_iff eSL H_bc).mpr inferInstance
  have hcardF : (Fintype.card n : F) ≠ 0 := by
    rw [← map_natCast (algebraMap K F)]
    exact map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective _)
      (mem_nonZeroDivisors_of_ne_zero hcard)
  have hdim_eq : Module.finrank K H = Module.finrank F H_F :=
    (((Submodule.toBaseChange.toLinearEquiv F H.toSubmodule).finrank_eq).symm.trans
      Module.finrank_baseChange).symm.trans (eSL.lieSubalgebraMap H_bc).toLinearEquiv.finrank_eq
  rw [hdim_eq]
  exact finrank_eq_card_sub_one_of_isCartanSubalgebra_algClosed hcardF H_F

end PaperLib.LieAlgebra.SpecialLinear

end FieldSL

/-! ### Part 3: Socle Reduction over Commutative Artinian Local Rings -/

section ArtinianLocal

namespace PaperLib.IsLocalRing

open _root_.IsLocalRing

/-- Every commutative Artinian local ring contains a nonzero socle element annihilating the maximal
ideal. -/
theorem exists_ne_zero_mul_maximalIdeal_eq_zero (R : Type*) [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] :
    ∃ a : R, a ≠ 0 ∧ ∀ m ∈ maximalIdeal R, a * m = 0 := by
  classical
  have hnil : IsNilpotent (maximalIdeal R) := by
    rw [← ringJacobson_eq_maximalIdeal]
    exact IsArtinianRing.isNilpotent_jacobson R
  obtain ⟨k, hk⟩ := hnil
  have hex : ∃ n : ℕ, (maximalIdeal R) ^ n = ⊥ := ⟨k, hk⟩
  let d := Nat.find hex
  have hd_eq : (maximalIdeal R) ^ d = ⊥ := Nat.find_spec hex
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, pow_zero, Ideal.one_eq_top] at hd_eq; exact top_ne_bot hd_eq
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Nat.find_min hex (Nat.sub_lt hd_pos Nat.one_pos))
  refine ⟨a, ha_ne, fun m hm ↦ ?_⟩
  have ham : a * m ∈ (maximalIdeal R) ^ d := by
    rw [← Nat.sub_add_cancel hd_pos, pow_succ]
    exact Ideal.mul_mem_mul ha_mem hm
  rwa [hd_eq, Ideal.mem_bot] at ham

end PaperLib.IsLocalRing

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PaperLib.LieAlgebra.SpecialLinear

open _root_.LieAlgebra.SpecialLinear _root_.LieAlgebra

section Residue

variable {R n : Type*} [CommRing R] [IsLocalRing R] [Fintype n] [DecidableEq n]

/-- Entrywise reduction of a trace-zero matrix over a local ring `R` to `sl n (ResidueField R)`. -/
private def residueMap (X : sl n R) : sl n (IsLocalRing.ResidueField R) :=
  ⟨X.1.map (IsLocalRing.residue R), by
    rw [mem_sl_iff]
    have htr : (X.1.map (IsLocalRing.residue R)).trace = IsLocalRing.residue R X.1.trace := by
      simp [Matrix.trace, map_sum]
    rw [htr, mem_sl_iff.mp X.2, map_zero]⟩

private lemma residueMap_zero : residueMap (R := R) (n := n) 0 = 0 :=
  Subtype.ext (by ext i j; simp [residueMap])

private lemma residueMap_add (X Y : sl n R) :
    residueMap (X + Y) = residueMap X + residueMap Y :=
  Subtype.ext (by ext i j; simp [residueMap])

private lemma residueMap_sub (X Y : sl n R) :
    residueMap (X - Y) = residueMap X - residueMap Y :=
  Subtype.ext (by ext i j; simp [residueMap])

private lemma residueMap_smul (r : R) (X : sl n R) :
    residueMap (r • X) = IsLocalRing.residue R r • residueMap X :=
  Subtype.ext (by ext i j; simp [residueMap])

private lemma residueMap_sum {ι : Type*} (s : Finset ι) (f : ι → sl n R) :
    residueMap (∑ i ∈ s, f i) = ∑ i ∈ s, residueMap (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residueMap_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, residueMap_add, ih, Finset.sum_insert ha]

private lemma residueMap_lie (X Y : sl n R) :
    residueMap ⁅X, Y⁆ = ⁅residueMap X, residueMap Y⁆ := by
  apply Subtype.ext
  change (X.1 * Y.1 - Y.1 * X.1).map (IsLocalRing.residue R) =
    X.1.map (IsLocalRing.residue R) * Y.1.map (IsLocalRing.residue R) -
      Y.1.map (IsLocalRing.residue R) * X.1.map (IsLocalRing.residue R)
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]

private lemma residueMap_surjective :
    Function.Surjective (residueMap (R := R) (n := n)) := by
  intro Y
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · exact ⟨0, Subtype.ext (by ext i; exact isEmptyElim i)⟩
  · let g (p : {p : n × n // p ≠ (i₀, i₀)}) : R :=
      (IsLocalRing.residue_surjective (Y.1 p.1.1 p.1.2)).choose
    have hg (p : {p : n × n // p ≠ (i₀, i₀)}) :
        IsLocalRing.residue R (g p) = Y.1 p.1.1 p.1.2 :=
      (IsLocalRing.residue_surjective (Y.1 p.1.1 p.1.2)).choose_spec
    let X : sl n R := (TauCeti.specialLinearEntryEquiv (R := R) i₀).symm g
    refine ⟨X, Subtype.ext ?_⟩
    ext i j
    by_cases hij : (i, j) = (i₀, i₀)
    · obtain ⟨hi, hj⟩ := Prod.mk.inj hij
      rw [hi, hj]
      simp only [residueMap, Matrix.map_apply, X,
        TauCeti.specialLinearEntryEquiv_symm_apply_self, map_neg, map_sum, hg]
      have htr := mem_sl_iff.mp Y.2
      simp only [Matrix.trace, Matrix.diag_apply] at htr
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀] at htr
      exact (neg_eq_of_add_eq_zero_left htr).symm.symm
    · simp only [residueMap, Matrix.map_apply, X,
        TauCeti.specialLinearEntryEquiv_symm_apply_of_ne i₀ g hij, hg]

private lemma smul_eq_zero_of_residueMap_eq_zero {a : R}
    (ha : ∀ m ∈ IsLocalRing.maximalIdeal R, a * m = 0) {Z : sl n R} (hZ : residueMap Z = 0) :
    a • Z = 0 := Subtype.ext <| by
  ext i j
  have hmem : Z.1 i j ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.ker_residue, RingHom.mem_ker]
    exact congrArg (fun M : sl n (IsLocalRing.ResidueField R) ↦ M.1 i j) hZ
  simp [ha _ hmem]

/-- The image of a Lie subalgebra `H` of `sl n R` in `sl n (IsLocalRing.ResidueField R)` under
entrywise reduction modulo the maximal ideal. -/
def residueSubalgebra (H : LieSubalgebra R (sl n R)) :
    LieSubalgebra (IsLocalRing.ResidueField R) (sl n (IsLocalRing.ResidueField R)) where
  carrier := {Y | ∃ X ∈ H, residueMap X = Y}
  zero_mem' := ⟨0, H.zero_mem, residueMap_zero⟩
  add_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨X + Y, H.add_mem hX hY, residueMap_add X Y⟩
  smul_mem' := by
    rintro c _ ⟨X, hX, rfl⟩
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
    exact ⟨r • X, H.smul_mem r hX, residueMap_smul r X⟩
  lie_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨⁅X, Y⁆, H.lie_mem hX hY, residueMap_lie X Y⟩

/-- Membership in `residueSubalgebra H` is equivalent to lifting to an element of `H` whose
entrywise reduction modulo the maximal ideal matches the given matrix. -/
theorem mem_residueSubalgebra_iff (H : LieSubalgebra R (sl n R))
    (Y : sl n (IsLocalRing.ResidueField R)) :
    Y ∈ residueSubalgebra H ↔
      ∃ X ∈ H, X.1.map (IsLocalRing.residue R) = Y.1 := by
  change (∃ X ∈ H, residueMap X = Y) ↔ _
  simp [residueMap, Subtype.ext_iff]

/-- The reduction of an abelian Lie subalgebra of `sl n R` is abelian. -/
instance instIsLieAbelianResidueSubalgebra (H : LieSubalgebra R (sl n R)) [IsLieAbelian H] :
    IsLieAbelian (residueSubalgebra H) where
  trivial x y := by
    obtain ⟨X, hX, hx⟩ := (mem_residueSubalgebra_iff H x.1).mp x.2
    obtain ⟨Y, hY, hy⟩ := (mem_residueSubalgebra_iff H y.1).mp y.2
    apply Subtype.ext
    have hXY : ⁅X, Y⁆ = 0 := by
      simpa using congrArg Subtype.val (trivial_lie_zero H H ⟨X, hX⟩ ⟨Y, hY⟩)
    have hresX : residueMap X = x.1 := Subtype.ext hx
    have hresY : residueMap Y = y.1 := Subtype.ext hy
    change ⁅x.1, y.1⁆ = 0
    rw [← hresX, ← hresY, ← residueMap_lie, hXY, residueMap_zero]

/-- Any direct-summand submodule of `sl n R` over a local ring `R` is finite and free, and its
rank equals the residue-field dimension of its reduction. -/
private lemma free_finite_and_finrank_residueSubalgebra
    (H : LieSubalgebra R (sl n R)) (hcompl : ∃ M : Submodule R (sl n R), IsCompl H.toSubmodule M) :
    Module.Free R H ∧ Module.Finite R H ∧
      Module.finrank R H = Module.finrank (IsLocalRing.ResidueField R) (residueSubalgebra H) := by
  classical
  obtain ⟨M, hM⟩ := hcompl
  let p : sl n R →ₗ[R] H.toSubmodule := H.toSubmodule.projectionOnto M hM
  have hfin_sub : Module.Finite R H.toSubmodule :=
    Module.Finite.of_surjective p (Submodule.projectionOnto_surjective hM)
  have : Module.Flat R H.toSubmodule :=
    Module.Flat.of_retract H.toSubmodule.subtype p (Submodule.projectionOnto_comp_subtype hM)
  have hfree_sub : Module.Free R H.toSubmodule := Module.free_of_flat_of_isLocalRing
  let ι := Module.Free.ChooseBasisIndex R H.toSubmodule
  let bH : Module.Basis ι R H.toSubmodule := Module.Free.chooseBasis R H.toSubmodule
  let k := IsLocalRing.ResidueField R
  let vec (i : ι) : residueSubalgebra H := ⟨residueMap (bH i).1, ⟨(bH i).1, (bH i).2, rfl⟩⟩
  have hli : LinearIndependent k vec := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    let lift (j : ι) : R := (IsLocalRing.residue_surjective (c j)).choose
    have hlift (j : ι) : IsLocalRing.residue R (lift j) = c j :=
      (IsLocalRing.residue_surjective (c j)).choose_spec
    let S : H.toSubmodule := ∑ j : ι, lift j • bH j
    have hresS : residueMap S.1 = 0 := by
      have h1 : residueMap S.1 = (∑ j : ι, c j • vec j).1 := by
        rw [show S.1 = ∑ j : ι, lift j • (bH j).1 by simp [S], residueMap_sum,
          show (∑ j : ι, c j • vec j).1 = ∑ j : ι, c j • (vec j).1 by
            change (residueSubalgebra H).incl (∑ j, c j • vec j) = _; simp [map_sum]]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [residueMap_smul, hlift j]
      rw [h1, hc]; rfl
    have hS_in_m : bH.repr S i ∈ IsLocalRing.maximalIdeal R := by
      let φ : sl n R →ₗ[R] R := (bH.coord i).comp p
      have hφS : φ S.1 = bH.repr S i := by
        change bH.coord i (H.toSubmodule.projectionOnto M hM S.1) = bH.repr S i
        rw [Submodule.projectionOnto_apply_left hM S]; rfl
      rw [← hφS]
      rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
      · rw [show S.1 = 0 from Subtype.ext (by ext a; exact isEmptyElim a), map_zero]
        exact (IsLocalRing.maximalIdeal R).zero_mem
      · let e := TauCeti.specialLinearEntryEquiv (R := R) i₀
        have hS_decomp : S.1 = ∑ q : {q : n × n // q ≠ (i₀, i₀)},
            e S.1 q • e.symm (Pi.single q 1) := by
          apply e.injective; rw [map_sum]; ext q; simp [map_smul, Pi.single_apply]
        rw [hS_decomp, map_sum]
        refine (IsLocalRing.maximalIdeal R).sum_mem fun q _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        refine Ideal.mul_mem_right _ _ ?_
        rw [← IsLocalRing.ker_residue, RingHom.mem_ker,
          TauCeti.specialLinearEntryEquiv_apply i₀ S.1 q]
        exact congrArg (fun M : sl n k ↦ M.1 q.1.1 q.1.2) hresS
    have hrepr_S : bH.repr S i = lift i := by
      change bH.coord i (∑ j : ι, lift j • bH j) = lift i
      rw [map_sum, Finset.sum_eq_single i
        (fun j _ hj ↦ by simp [Module.Basis.coord_apply, Finsupp.single_eq_of_ne hj.symm])
        (by simp)]
      simp [Module.Basis.coord_apply]
    rw [hrepr_S] at hS_in_m
    rw [← hlift i, ← RingHom.mem_ker, IsLocalRing.ker_residue]
    exact hS_in_m
  have hsp : ⊤ ≤ Submodule.span k (Set.range vec) := by
    rintro ⟨Y, ⟨X, hX, rfl⟩⟩ _
    have hX_val : X = ∑ i : ι, bH.repr ⟨X, hX⟩ i • (bH i).1 := by
      have hcoe := congrArg H.toSubmodule.subtype (bH.sum_repr ⟨X, hX⟩).symm
      simpa only [Submodule.coe_subtype, map_sum, map_smul] using hcoe
    have hY_eq : (⟨residueMap X, ⟨X, hX, rfl⟩⟩ : residueSubalgebra H) =
        ∑ i : ι, IsLocalRing.residue R (bH.repr ⟨X, hX⟩ i) • vec i := Subtype.ext <| by
      rw [show (∑ i : ι, IsLocalRing.residue R (bH.repr ⟨X, hX⟩ i) • vec i).1 =
          ∑ i : ι, IsLocalRing.residue R (bH.repr ⟨X, hX⟩ i) • (vec i).1 by
        change (residueSubalgebra H).incl _ = _; simp [map_sum]]
      change residueMap X = _
      conv_lhs => rw [hX_val]
      rw [residueMap_sum]
      exact Finset.sum_congr rfl fun i _ ↦ residueMap_smul _ _
    rw [hY_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨hfree_sub, hfin_sub, ?_⟩
  change Module.finrank R H.toSubmodule = _
  rw [Module.finrank_eq_card_basis bH, Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)]

/-- **Socle reduction for direct-summand Cartan subalgebras**: over a commutative Artinian local
ring `R`, if `H` is a direct-summand abelian Cartan subalgebra of `sl n R`, then its reduction
`residueSubalgebra H` is a Cartan subalgebra of `sl n (IsLocalRing.ResidueField R)`. -/
theorem isCartanSubalgebra_residueSubalgebra [IsArtinianRing R]
    (H : LieSubalgebra R (sl n R)) [IsLieAbelian H] [H.IsCartanSubalgebra]
    (hcompl : ∃ M : Submodule R (sl n R), IsCompl H.toSubmodule M) :
    (residueSubalgebra H).IsCartanSubalgebra := by
  classical
  obtain ⟨M, hM⟩ := hcompl
  refine ⟨inferInstance, le_antisymm (fun Y hY ↦ ?_) (residueSubalgebra H).le_normalizer⟩
  obtain ⟨a, ha_ne, ha_ann⟩ := PaperLib.IsLocalRing.exists_ne_zero_mul_maximalIdeal_eq_zero R
  obtain ⟨X, rfl⟩ := residueMap_surjective Y
  obtain ⟨h₀, hh₀, m, hm, hX_eq⟩ := Submodule.mem_sup.mp
    (show X ∈ H.toSubmodule ⊔ M by rw [hM.sup_eq_top]; trivial)
  have ham_norm : a • m ∈ H.normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]; intro y hy
    obtain ⟨z, hz, hres_z⟩ := (LieSubalgebra.mem_normalizer_iff _ _).mp hY _ ⟨y, hy, rfl⟩
    have hdiff : residueMap (⁅X, y⁆ - z) = 0 := by
      rw [residueMap_sub, residueMap_lie, hres_z, sub_self]
    have ha_Xy : a • ⁅X, y⁆ = a • z := sub_eq_zero.mp <| by
      rw [← smul_sub]; exact smul_eq_zero_of_residueMap_eq_zero ha_ann hdiff
    have hh₀_y : ⁅h₀, y⁆ = 0 := by
      simpa using congrArg Subtype.val (trivial_lie_zero H H ⟨h₀, hh₀⟩ ⟨y, hy⟩)
    rw [show ⁅a • m, y⁆ = a • z by
      rw [smul_lie, ← ha_Xy, ← hX_eq, add_lie, hh₀_y, zero_add]]
    exact H.smul_mem a hz
  rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at ham_norm
  have ham_zero : a • m = 0 := by
    have hmem_inf : a • m ∈ H.toSubmodule ⊓ M := ⟨ham_norm, M.smul_mem a hm⟩
    rwa [hM.inf_eq_bot, Submodule.mem_bot] at hmem_inf
  have hm_res : residueMap m = 0 := Subtype.ext <| by
    ext i j
    have hij : a * m.1 i j = 0 := congrArg (fun Z : sl n R ↦ Z.1 i j) ham_zero
    have hnonunit : ¬ IsUnit (m.1 i j) := fun ⟨u, hu_eq⟩ ↦ ha_ne <| by
      have hmul : (a * m.1 i j) * (u⁻¹ : Rˣ) = 0 * (u⁻¹ : Rˣ) :=
        congrArg (fun r : R ↦ r * (u⁻¹ : Rˣ)) hij
      rw [mul_assoc, ← hu_eq, Units.mul_inv, mul_one, zero_mul] at hmul
      exact hmul
    change IsLocalRing.residue R (m.1 i j) = 0
    rw [← RingHom.mem_ker, IsLocalRing.ker_residue]
    exact (IsLocalRing.mem_maximalIdeal _).mpr hnonunit
  exact ⟨h₀, hh₀, by rw [← hX_eq, residueMap_add, hm_res, add_zero]⟩

/-- **Cartan rank rigidity over commutative Artinian local rings**: if `R` is a commutative
Artinian local ring in which `Fintype.card n` is a unit, then every direct-summand abelian Cartan
subalgebra `H` of `sl n R` is finite and free of rank `Fintype.card n - 1` (written untruncated as
`Module.finrank R H + 1 = Fintype.card n`). -/
theorem finrank_eq_card_sub_one_of_isCartanSubalgebra_local [IsArtinianRing R]
    (hunit : IsUnit (Fintype.card n : R)) (H : LieSubalgebra R (sl n R))
    [IsLieAbelian H] [H.IsCartanSubalgebra]
    (hcompl : ∃ M : Submodule R (sl n R), IsCompl H.toSubmodule M) :
    Module.Free R H ∧ Module.Finite R H ∧ Module.finrank R H + 1 = Fintype.card n := by
  obtain ⟨hfree, hfin, hdim⟩ := free_finite_and_finrank_residueSubalgebra H hcompl
  have : (residueSubalgebra H).IsCartanSubalgebra :=
    isCartanSubalgebra_residueSubalgebra H hcompl
  have hcard_k : (Fintype.card n : IsLocalRing.ResidueField R) ≠ 0 := by
    rw [← map_natCast (IsLocalRing.residue R)]
    exact (hunit.map (IsLocalRing.residue R)).ne_zero
  exact ⟨hfree, hfin, hdim.symm ▸
    finrank_eq_card_sub_one_of_isCartanSubalgebra hcard_k (residueSubalgebra H)⟩

/-- Each summand in an internal direct sum of submodules has a direct-sum complement. -/
private lemma exists_isCompl_of_isInternal {R' M ι : Type*} [Ring R'] [AddCommGroup M]
    [Module R' M] [DecidableEq ι] {V : ι → Submodule R' M}
    (hdir : DirectSum.IsInternal V) (i : ι) :
    ∃ W : Submodule R' M, IsCompl (V i) W := by
  refine ⟨⨆ (j : ι) (_ : j ≠ i), V j, hdir.submodule_iSupIndep i, ?_⟩
  rw [codisjoint_iff, eq_top_iff, ← hdir.submodule_iSup_eq_top]
  refine iSup_le fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; exact le_sup_left
  · exact le_trans (le_iSup₂ (f := fun j (_ : j ≠ i) ↦ V j) j hji) le_sup_right

/-- **Direct-sum component count rigidity over Artinian local rings**: if `sl n R` (with
`2 ≤ Fintype.card n` and `IsUnit (Fintype.card n : R)`) decomposes as an internal direct sum of
`k` abelian Cartan subalgebras, then `k = Fintype.card n + 1`. -/
theorem card_eq_add_one_of_directSum_isAbelianCartan_local [IsArtinianRing R]
    (hn : 2 ≤ Fintype.card n) (hunit : IsUnit (Fintype.card n : R))
    {k : ℕ} (H : Fin k → LieSubalgebra R (sl n R))
    (hH : ∀ i, IsLieAbelian (H i) ∧ (H i).IsCartanSubalgebra)
    (hdir : DirectSum.IsInternal (fun i ↦ (H i).toSubmodule)) :
    k = Fintype.card n + 1 := by
  have hall (i : Fin k) : Module.Free R (H i) ∧ Module.Finite R (H i) ∧
      Module.finrank R (H i) + 1 = Fintype.card n := by
    have := (hH i).1
    have := (hH i).2
    exact finrank_eq_card_sub_one_of_isCartanSubalgebra_local hunit (H i)
      (exists_isCompl_of_isInternal hdir i)
  have : ∀ i : Fin k, Module.Free R (H i).toSubmodule := fun i ↦ (hall i).1
  have : ∀ i : Fin k, Module.Finite R (H i).toSubmodule := fun i ↦ (hall i).2.1
  have hsum := TauCeti.finrank_eq_sum_finrank_of_isInternal hdir
  have hrank_each (i : Fin k) : Module.finrank R (H i).toSubmodule = Fintype.card n - 1 := by
    have h := (hall i).2.2
    change Module.finrank R (H i).toSubmodule + 1 = Fintype.card n at h
    omega
  rw [TauCeti.finrank_sl R n] at hsum
  simp only [hrank_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hmul : k * (Fintype.card n - 1) = (Fintype.card n + 1) * (Fintype.card n - 1) := by
    rw [← hsum]
    zify [show 1 ≤ Fintype.card n by omega, show 1 ≤ Fintype.card n ^ 2 by nlinarith]
    ring
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < Fintype.card n - 1) hmul

end Residue

end PaperLib.LieAlgebra.SpecialLinear

end ArtinianLocal

/-! ### Part 4: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PaperLib.IsLocalRing

open _root_.IsLocalRing

/-- Concrete Artinian local ring socle witness on `ZMod (3 ^ 2)` (`a = 3`). -/
theorem exists_ne_zero_mul_maximalIdeal_eq_zero_zmod_nine :
    ∃ a : ZMod (3 ^ 2), a ≠ 0 ∧ ∀ m ∈ maximalIdeal (ZMod (3 ^ 2)), a * m = 0 := by
  refine ⟨(3 : ZMod (3 ^ 2)), by decide, fun m hm ↦ ?_⟩
  have hnu : ¬ IsUnit m := (mem_maximalIdeal m).mp hm
  have hunit (x y : ZMod (3 ^ 2)) (h : x * y = 1) : IsUnit x := isUnit_iff_exists_inv.mpr ⟨y, h⟩
  fin_cases m
  · decide
  · exact absurd (hunit 1 1 (by decide)) hnu
  · exact absurd (hunit 2 5 (by decide)) hnu
  · decide
  · exact absurd (hunit 4 7 (by decide)) hnu
  · exact absurd (hunit 5 2 (by decide)) hnu
  · decide
  · exact absurd (hunit 7 4 (by decide)) hnu
  · exact absurd (hunit 8 8 (by decide)) hnu

end PaperLib.IsLocalRing

namespace PaperLib.LieAlgebra.SpecialLinear

open _root_.LieAlgebra.SpecialLinear _root_.LieAlgebra

/-- Concrete diagonal Cartan `finrank` witness in `sl (Fin 2) (ZMod 3)`. -/
theorem finrank_diagonalCartan_sl_fin_two_zmod_three :
    ∃ H : LieSubalgebra (ZMod 3) (sl (Fin 2) (ZMod 3)),
      IsLieAbelian H ∧ H.IsCartanSubalgebra ∧ Module.finrank (ZMod 3) H = 1 := by
  have : NeZero (2 : ZMod 3) := ⟨by decide⟩
  refine ⟨TauCeti.specialLinearDiagonalCartan 1 (ZMod 3), inferInstance, inferInstance, ?_⟩
  have hcard : (Fintype.card (Fin 2) : ZMod 3) ≠ 0 := by
    rw [Fintype.card_fin]; decide
  have h := finrank_eq_card_sub_one_of_isCartanSubalgebra hcard
    (TauCeti.specialLinearDiagonalCartan 1 (ZMod 3))
  simp only [Fintype.card_fin] at h
  omega

/-- Concrete diagonal Cartan `finrank` witness in `sl (Fin 2) (ZMod 9)`. -/
theorem finrank_diagonalCartan_sl_fin_two_zmod_nine :
    ∃ H : LieSubalgebra (ZMod 9) (sl (Fin 2) (ZMod 9)),
      IsLieAbelian H ∧ H.IsCartanSubalgebra ∧ Module.finrank (ZMod 9) H = 1 := by
  have hreg : IsRegular (2 : ZMod 9) :=
    (isUnit_iff_exists_inv.mpr ⟨(5 : ZMod 9), by decide⟩).isRegular
  have : Fact (IsRegular (2 : ZMod 9)) := ⟨hreg⟩
  have : Nontrivial (ZMod 9) := ⟨⟨0, 1, by decide⟩⟩
  have : StrongRankCondition (ZMod 9) := commRing_strongRankCondition (ZMod 9)
  refine ⟨TauCeti.specialLinearDiagonalCartan 1 (ZMod 9), inferInstance, inferInstance, ?_⟩
  rw [Module.finrank_eq_card_basis (TauCeti.specialLinearDiagonalCartanBasis 1 (ZMod 9)),
    Fintype.card_fin]

end PaperLib.LieAlgebra.SpecialLinear

end Witnesses
