/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.AlgebraRepresentation.SchurSplit
public import PaperLib.RepresentationTheory.HeckeAlgebra.TensorSpacePermutation
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Basic
public import TauCeti.GroupTheory.Perm.Coxeter

import PaperLib.RepresentationTheory.HeckeAlgebra.GenericSemisimplicity
import PaperLib.RepresentationTheory.HeckeAlgebra.SeminormalWedderburn
import Mathlib.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.GroupTheory.Coxeter.Parabolic
import TauCeti.KnotTheory.Jimbo.Basic

/-!
# Generic Type-A Hecke Tensor-Space Spectrum

Constructs a complete, irredundant family `seminormalIdeal` of Schur-split minimal left ideals of
`(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ` indexed by `r.Partition` over any characteristic-zero field
`F` with `q : Fˣ` transcendental over `ℚ` and `1 ≤ r`, proves parabolic antisymmetrizer
annihilation on the tensor space `(Fin r → Fin n) →₀ F` when `n + 1 ≤ r`, and characterizes the
simple `(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ`-constituents of `(Fin r → Fin n) →₀ F` as precisely
those indexed by partitions with at most `n` parts. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.RepresentationTheory.HeckeAlgebra.seminormalIdeal`: seminormal minimal left ideal of
  `(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ` attached to a partition `lam : r.Partition`.

## Main results

* `PaperLib.RepresentationTheory.HeckeAlgebra.seminormalIdeal_isSchurSplit`: each
  `seminormalIdeal` is Schur-split over `F` (hence simple).
* `PaperLib.RepresentationTheory.HeckeAlgebra.seminormalIdeal_eq_of_linearEquiv`: distinct
  partitions yield non-isomorphic seminormal minimal left ideals.
* `PaperLib.RepresentationTheory.HeckeAlgebra.exists_linearEquiv_seminormalIdeal`: every simple
  left ideal of `(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ` is isomorphic to `seminormalIdeal hq hr lam`
  for some partition `lam : r.Partition`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.op_parabolicEigenSum_neg_inv_smul_tensorSpace_eq_zero`
  — parabolic antisymmetrizer annihilation on `(Fin r → Fin n) →₀ F` when `n + 1 ≤ r`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.nontrivial_hom_seminormalIdeal_tensorSpace_iff`:
  `seminormalIdeal hq hr lam` embeds into `(Fin r → Fin n) →₀ F` iff `lam.parts.card ≤ n`.
* `PaperLib.RepresentationTheory.HeckeAlgebra.typeAHeckeAlgebra_tensorSpace_spectrum_pos`:
  complete generic type-A Hecke tensor-space spectrum theorem for `1 ≤ r`.

## References

* C. W. Curtis and I. Reiner, *Methods of Representation Theory, With Applications to Finite Groups
  and Orders, Vol. I* (1981), John Wiley & Sons, New York, ISBN 0-471-18994-4.
* N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 4–6* (2002), Elements of Mathematics,
  Springer-Verlag, Berlin, ISBN 3-540-42650-7, MR1890629.
* W. Fulton, *Young Tableaux: With Applications to Representation Theory and Geometry* (1997),
  LMS Student Texts 35, Cambridge University Press, ISBN 978-0-521-56724-4.
* C. Kassel, *Quantum Groups* (1995), Graduate Texts in Mathematics 155, Springer-Verlag, New York,
  ISBN 0-387-94370-6, doi:10.1007/978-1-4612-0783-2, MR1321145.
* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) **52** (1986), 20–52, Theorem 7.6; *The q-Schur algebra*,
  Proc. London Math. Soc. (3) **59** (1989), 23–50, Theorem 8.8.
* M. Jimbo, *A q-analogue of U(gl(N+1)), Hecke algebra, and the Yang-Baxter equation*,
  Lett. Math. Phys. **11** (1986), no. 3, 247–252, Proposition 2.

## Tags

Iwahori–Hecke algebra, Schur–Weyl duality, seminormal representation, Specht module, tensor space
-/

public section

open MulOpposite TauCeti HeckeAlgebra
open scoped HeckeAlgebra

namespace PaperLib.RepresentationTheory.HeckeAlgebra

universe u

/-! ### 1. Seminormal minimal left ideals and Schur-split simple modules -/

private noncomputable def rankOneEnd {F : Type u} [Field F] {r : ℕ} (lam : r.Partition)
    (v : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F)
    (t : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1) :
    Module.End F (StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F) where
  toFun u := u t • v
  map_add' u₁ u₂ := by simp [add_smul]
  map_smul' c u := by simp [mul_smul]

private theorem rankOneEnd_apply {F : Type u} [Field F] {r : ℕ} (lam : r.Partition)
    (v u : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F)
    (t : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1) :
    rankOneEnd lam v t u = u t • v := rfl

private theorem mul_rankOneEnd {F : Type u} [Field F] {r : ℕ} (lam : r.Partition)
    (f : Module.End F (StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F))
    (v : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F)
    (t : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1) :
    f * rankOneEnd lam v t = rankOneEnd lam (f v) t := by
  refine LinearMap.ext fun u ↦ funext fun s ↦ ?_
  change f (u t • v) s = (u t • f v) s
  rw [map_smul]

private noncomputable def blockRankOne {F : Type u} [Field F] {r : ℕ} (lam : r.Partition)
    (v : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F)
    (t : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1) :
    ∀ μ : r.Partition,
      Module.End F (StandardMultiTableau (partitionEquivSizedMultiPartition r μ).1 → F) :=
  Pi.single lam (rankOneEnd lam v t)

private theorem blockRankOne_apply_same {F : Type u} [Field F] {r : ℕ} (lam : r.Partition)
    (v : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F)
    (t : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1) :
    blockRankOne lam v t lam = rankOneEnd lam v t := by
  simp only [blockRankOne, Pi.single_eq_same]

private theorem mul_blockRankOne {F : Type u} [Field F] {r : ℕ} (lam : r.Partition)
    (g : ∀ μ : r.Partition,
      Module.End F (StandardMultiTableau (partitionEquivSizedMultiPartition r μ).1 → F))
    (v : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F)
    (t : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1) :
    g * blockRankOne lam v t = blockRankOne lam (g lam v) t := by
  funext μ
  by_cases hμ : μ = lam
  · subst hμ
    simp only [Pi.mul_apply, blockRankOne, Pi.single_eq_same, mul_rankOneEnd]
  · simp only [Pi.mul_apply, blockRankOne, Pi.single_eq_of_ne hμ, mul_zero]

private noncomputable def seminormalIdempotent
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {r : ℕ} (hr : 1 ≤ r) (lam : r.Partition) :
    (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ :=
  (typeAHeckeOpWedderburnEquiv hq hr).symm
    (blockRankOne lam (Pi.single (rowReadingTableau lam) (1 : F)) (rowReadingTableau lam))

/-- The seminormal minimal left ideal of `(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ` attached to a
partition `lam : r.Partition`, generated by the rank-1 row-reading idempotent in the `lam`-block
of the split Wedderburn decomposition. -/
noncomputable def seminormalIdeal
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {r : ℕ} (hr : 1 ≤ r) (lam : r.Partition) :
    Submodule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ :=
  Ideal.span ({seminormalIdempotent hq hr lam} : Set (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ)

private structure SeminormalMod {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) {r : ℕ} (hr : 1 ≤ r) (lam : r.Partition) where
  val : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F

private instance instAddCommGroupSeminormalMod {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) {r : ℕ} (hr : 1 ≤ r) (lam : r.Partition) :
    AddCommGroup (SeminormalMod hq hr lam) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := congrArg SeminormalMod.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg SeminormalMod.mk (zero_add x.val)
  add_zero x := congrArg SeminormalMod.mk (add_zero x.val)
  add_comm x y := congrArg SeminormalMod.mk (add_comm x.val y.val)
  neg_add_cancel x := congrArg SeminormalMod.mk (neg_add_cancel x.val)
  sub_eq_add_neg x y := congrArg SeminormalMod.mk (sub_eq_add_neg x.val y.val)
  nsmul_zero x := congrArg SeminormalMod.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg SeminormalMod.mk (succ_nsmul x.val n)
  zsmul_zero' x := congrArg SeminormalMod.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg SeminormalMod.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg SeminormalMod.mk (SubNegMonoid.zsmul_neg' n x.val)

private instance instModuleFieldSeminormalMod {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) {r : ℕ} (hr : 1 ≤ r) (lam : r.Partition) :
    Module F (SeminormalMod hq hr lam) where
  smul c x := ⟨c • x.val⟩
  one_smul x := congrArg SeminormalMod.mk (one_smul F x.val)
  mul_smul c₁ c₂ x := congrArg SeminormalMod.mk (mul_smul c₁ c₂ x.val)
  smul_zero c := congrArg SeminormalMod.mk (smul_zero c)
  smul_add c x y := congrArg SeminormalMod.mk (smul_add c x.val y.val)
  add_smul c₁ c₂ x := congrArg SeminormalMod.mk (add_smul c₁ c₂ x.val)
  zero_smul x := congrArg SeminormalMod.mk (zero_smul F x.val)

private noncomputable instance instModuleHeckeSeminormalMod {F : Type u} [Field F] [CharZero F]
    {q : Fˣ} (hq : Transcendental ℚ (q : F)) {r : ℕ} (hr : 1 ≤ r) (lam : r.Partition) :
    Module (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (SeminormalMod hq hr lam) where
  smul a x := ⟨typeAHeckeOpWedderburnEquiv hq hr a lam x.val⟩
  one_smul x := congrArg SeminormalMod.mk (by simp)
  mul_smul a b x := congrArg SeminormalMod.mk (by
    change typeAHeckeOpWedderburnEquiv hq hr (a * b) lam x.val =
      typeAHeckeOpWedderburnEquiv hq hr a lam (typeAHeckeOpWedderburnEquiv hq hr b lam x.val)
    rw [map_mul]
    rfl)
  smul_zero a := congrArg SeminormalMod.mk (by
    change typeAHeckeOpWedderburnEquiv hq hr a lam 0 = 0
    exact map_zero _)
  smul_add a x y := congrArg SeminormalMod.mk (by
    change typeAHeckeOpWedderburnEquiv hq hr a lam (x.val + y.val) =
      typeAHeckeOpWedderburnEquiv hq hr a lam x.val + typeAHeckeOpWedderburnEquiv hq hr a lam y.val
    exact map_add _ _ _)
  add_smul a b x := congrArg SeminormalMod.mk (by
    change typeAHeckeOpWedderburnEquiv hq hr (a + b) lam x.val =
      typeAHeckeOpWedderburnEquiv hq hr a lam x.val + typeAHeckeOpWedderburnEquiv hq hr b lam x.val
    rw [map_add]
    rfl)
  zero_smul x := congrArg SeminormalMod.mk (by simp)

private instance instIsScalarTowerSeminormalMod {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) {r : ℕ} (hr : 1 ≤ r) (lam : r.Partition) :
    IsScalarTower F (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (SeminormalMod hq hr lam) where
  smul_assoc c a x := congrArg SeminormalMod.mk (by
    change typeAHeckeOpWedderburnEquiv hq hr (c • a) lam x.val =
      c • typeAHeckeOpWedderburnEquiv hq hr a lam x.val
    rw [map_smul]
    rfl)

private theorem seminormalMod_single_ne_zero {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) {r : ℕ} (hr : 1 ≤ r) (lam : r.Partition)
    (t : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1) :
    (⟨Pi.single t (1 : F)⟩ : SeminormalMod hq hr lam) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x : SeminormalMod hq hr lam ↦ x.val t) h0
  change (Pi.single t (1 : F) :
    StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F) t = (0 : F) at h1
  rw [Pi.single_eq_same] at h1
  exact one_ne_zero h1

private def seminormalModValEquiv {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) {r : ℕ} (hr : 1 ≤ r) (lam : r.Partition) :
    SeminormalMod hq hr lam ≃ₗ[F]
      (StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F) where
  toFun := SeminormalMod.val
  invFun := SeminormalMod.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem seminormalMod_isSchurSplit {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) {r : ℕ} (hr : 1 ≤ r) (lam : r.Partition) :
    Module.IsSchurSplit F (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (SeminormalMod hq hr lam) := by
  have : FiniteDimensional F (SeminormalMod hq hr lam) :=
    (seminormalModValEquiv hq hr lam).symm.finiteDimensional
  have : Nontrivial (SeminormalMod hq hr lam) :=
    ⟨⟨⟨Pi.single (rowReadingTableau lam) (1 : F)⟩, 0,
      seminormalMod_single_ne_zero hq hr lam (rowReadingTableau lam)⟩⟩
  rw [Module.isSchurSplit_iff_lsmul_surjective]
  intro f
  let e := seminormalModValEquiv hq hr lam
  let f' : Module.End F (StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F) :=
    e.toLinearMap.comp (f.comp e.symm.toLinearMap)
  refine ⟨(typeAHeckeOpWedderburnEquiv hq hr).symm (Pi.single lam f'), ?_⟩
  refine LinearMap.ext fun x ↦ congrArg SeminormalMod.mk (funext fun s ↦ ?_)
  change typeAHeckeOpWedderburnEquiv hq hr
    ((typeAHeckeOpWedderburnEquiv hq hr).symm (Pi.single lam f')) lam x.val s = (f x).val s
  rw [AlgEquiv.apply_symm_apply, Pi.single_eq_same]
  rfl

private noncomputable def seminormalIdealEquiv {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) {r : ℕ} (hr : 1 ≤ r) (lam : r.Partition) :
    seminormalIdeal hq hr lam ≃ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
      SeminormalMod hq hr lam :=
  let ψ := typeAHeckeOpWedderburnEquiv hq hr
  let t₀ := rowReadingTableau lam
  let e_t0 : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1 → F :=
    Pi.single t₀ (1 : F)
  { toFun := fun x ↦ ⟨ψ x.1 lam e_t0⟩
    invFun := fun v ↦
      ⟨ψ.symm (blockRankOne lam v.val t₀), by
        change ψ.symm (blockRankOne lam v.val t₀) ∈
          Submodule.span (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ {seminormalIdempotent hq hr lam}
        rw [Submodule.mem_span_singleton]
        refine ⟨ψ.symm (blockRankOne lam v.val t₀), ?_⟩
        rw [smul_eq_mul]
        apply ψ.injective
        rw [map_mul, AlgEquiv.apply_symm_apply, seminormalIdempotent, AlgEquiv.apply_symm_apply,
          mul_blockRankOne, blockRankOne_apply_same, rankOneEnd_apply]
        simp [t₀]⟩
    map_add' := fun x y ↦ congrArg SeminormalMod.mk (by simp [map_add])
    map_smul' := fun a x ↦ congrArg SeminormalMod.mk (by
      change ψ (a * x.1) lam e_t0 = ψ a lam (ψ x.1 lam e_t0)
      rw [map_mul]
      rfl)
    left_inv := fun x ↦ Subtype.ext <| by
      have hx : x.1 ∈ Submodule.span (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ
          {seminormalIdempotent hq hr lam} := x.2
      rw [Submodule.mem_span_singleton] at hx
      rcases hx with ⟨a, ha⟩
      apply ψ.injective
      rw [AlgEquiv.apply_symm_apply, ← ha, smul_eq_mul, map_mul, seminormalIdempotent,
        AlgEquiv.apply_symm_apply, mul_blockRankOne]
      congr 1
      change ψ x.1 lam e_t0 = _
      rw [← ha, smul_eq_mul, map_mul, seminormalIdempotent, AlgEquiv.apply_symm_apply,
        mul_blockRankOne, blockRankOne_apply_same, rankOneEnd_apply]
      simp [e_t0, t₀]
    right_inv := fun v ↦ by
      apply congrArg SeminormalMod.mk
      change ψ (ψ.symm (blockRankOne lam v.val t₀)) lam e_t0 = v.val
      rw [AlgEquiv.apply_symm_apply, blockRankOne_apply_same, rankOneEnd_apply]
      simp [e_t0] }

/-- Every seminormal minimal left ideal `seminormalIdeal hq hr lam` is Schur-split over `F`. -/
theorem seminormalIdeal_isSchurSplit
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {r : ℕ} (hr : 1 ≤ r) (lam : r.Partition) :
    Module.IsSchurSplit F (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (seminormalIdeal hq hr lam) :=
  (seminormalMod_isSchurSplit hq hr lam).congr (seminormalIdealEquiv hq hr lam).symm

/-- Distinct partitions yield non-isomorphic seminormal minimal left ideals. -/
theorem seminormalIdeal_eq_of_linearEquiv
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {r : ℕ} (hr : 1 ≤ r) {lam mu : r.Partition}
    (h : Nonempty (seminormalIdeal hq hr lam ≃ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
      seminormalIdeal hq hr mu)) :
    lam = mu := by
  by_contra hne
  rcases h with ⟨e⟩
  let e' : SeminormalMod hq hr lam ≃ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
      SeminormalMod hq hr mu :=
    (seminormalIdealEquiv hq hr lam).symm.trans (e.trans (seminormalIdealEquiv hq hr mu))
  let z : (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ :=
    (typeAHeckeOpWedderburnEquiv hq hr).symm (Pi.single lam LinearMap.id)
  let v₀ : SeminormalMod hq hr lam := ⟨Pi.single (rowReadingTableau lam) (1 : F)⟩
  have hv₀_ne : v₀ ≠ 0 := seminormalMod_single_ne_zero hq hr lam (rowReadingTableau lam)
  have hzv : z • v₀ = v₀ := by
    apply congrArg SeminormalMod.mk
    change typeAHeckeOpWedderburnEquiv hq hr z lam v₀.val = v₀.val
    simp [z]
  have hze : z • e' v₀ = 0 := by
    apply congrArg SeminormalMod.mk
    change typeAHeckeOpWedderburnEquiv hq hr z mu (e' v₀).val = 0
    simp [z, Pi.single_eq_of_ne (Ne.symm hne)]
  have hev₀ : e' v₀ = 0 := by
    rw [← hzv, map_smul, hze]
  exact hv₀_ne (e'.injective (by simpa using hev₀))

private theorem sum_blockRankOne_eq_one
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {r : ℕ} (hr : 1 ≤ r) :
    let ψ := typeAHeckeOpWedderburnEquiv hq hr
    (∑ lam : r.Partition,
      ∑ t : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1,
        ψ.symm (blockRankOne lam (Pi.single t (1 : F)) (rowReadingTableau lam)) *
          ψ.symm (blockRankOne lam (Pi.single (rowReadingTableau lam) (1 : F)) t)) = 1 := by
  intro ψ
  apply ψ.injective
  rw [map_sum, map_one]
  funext lam
  rw [Finset.sum_apply]
  refine LinearMap.ext fun u ↦ funext fun s ↦ ?_
  change (∑ μ : r.Partition,
    ψ (∑ t : StandardMultiTableau (partitionEquivSizedMultiPartition r μ).1,
      ψ.symm (blockRankOne μ (Pi.single t (1 : F)) (rowReadingTableau μ)) *
        ψ.symm (blockRankOne μ (Pi.single (rowReadingTableau μ) (1 : F)) t)) lam) u s = u s
  have hterm : ∀ μ : r.Partition,
      ψ (∑ t : StandardMultiTableau (partitionEquivSizedMultiPartition r μ).1,
        ψ.symm (blockRankOne μ (Pi.single t (1 : F)) (rowReadingTableau μ)) *
          ψ.symm (blockRankOne μ (Pi.single (rowReadingTableau μ) (1 : F)) t)) lam =
        if μ = lam then LinearMap.id else 0 := by
    intro μ
    rw [map_sum, Finset.sum_apply]
    by_cases hμ : μ = lam
    · subst hμ
      simp only [↓reduceIte]
      refine LinearMap.ext fun v ↦ funext fun s' ↦ ?_
      have hstep : ∀ t : StandardMultiTableau (partitionEquivSizedMultiPartition r μ).1,
          ψ (ψ.symm (blockRankOne μ (Pi.single t (1 : F)) (rowReadingTableau μ)) *
              ψ.symm (blockRankOne μ (Pi.single (rowReadingTableau μ) (1 : F)) t)) μ v s' =
            if s' = t then v t else 0 := by
        intro t
        rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
          Pi.mul_apply, blockRankOne_apply_same, blockRankOne_apply_same]
        change rankOneEnd μ (Pi.single t (1 : F)) (rowReadingTableau μ)
          (rankOneEnd μ (Pi.single (rowReadingTableau μ) (1 : F)) t v) s' = _
        rw [rankOneEnd_apply, rankOneEnd_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, Pi.single_apply,
          mul_ite, mul_zero]
      rw [LinearMap.sum_apply, Finset.sum_apply]
      simp_rw [hstep]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, LinearMap.id_apply]
    · simp only [hμ, ↓reduceIte]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, mul_blockRankOne,
        blockRankOne, Pi.single_eq_of_ne (Ne.symm hμ)]
  simp_rw [hterm]
  simp

/-- Every simple left ideal `M` of `(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ` is isomorphic to
`seminormalIdeal hq hr lam` for some partition `lam : r.Partition`. -/
theorem exists_linearEquiv_seminormalIdeal
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {r : ℕ} (hr : 1 ≤ r)
    (M : Submodule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ)
    [IsSimpleModule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ M] :
    ∃ lam : r.Partition,
      Nonempty (seminormalIdeal hq hr lam ≃ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ] M) := by
  let ψ := typeAHeckeOpWedderburnEquiv hq hr
  have : Nontrivial M := IsSimpleModule.nontrivial (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ M
  obtain ⟨m, hm_ne⟩ := exists_ne (0 : M)
  -- Step 1: Decompose `1` into matrix-unit summands and extract a nonzero product `v • m`.
  have hsum_one := sum_blockRankOne_eq_one hq hr
  have hex : ∃ (lam : r.Partition)
      (t : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1),
      ψ.symm (blockRankOne lam (Pi.single (rowReadingTableau lam) (1 : F)) t) • m ≠ 0 := by
    by_contra hall
    push Not at hall
    have hm0 : m = 0 := by
      calc m = (1 : (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ) • m := (one_smul _ m).symm
        _ = (∑ lam : r.Partition,
              ∑ t : StandardMultiTableau (partitionEquivSizedMultiPartition r lam).1,
                ψ.symm (blockRankOne lam (Pi.single t (1 : F)) (rowReadingTableau lam)) *
                  ψ.symm (blockRankOne lam (Pi.single (rowReadingTableau lam) (1 : F)) t)) • m := by
            rw [hsum_one]
        _ = 0 := by
            rw [Finset.sum_smul]
            refine Finset.sum_eq_zero fun lam _ ↦ ?_
            rw [Finset.sum_smul]
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            rw [mul_smul, hall lam t, smul_zero]
    exact hm_ne hm0
  -- Step 2: Build a nonzero map `seminormalIdeal hq hr lam →ₗ M` via action on `v • m`.
  rcases hex with ⟨lam, t, hm'_ne⟩
  let v := ψ.symm (blockRankOne lam (Pi.single (rowReadingTableau lam) (1 : F)) t)
  let m' : M := v • m
  have hev : seminormalIdempotent hq hr lam * v = v := by
    apply ψ.injective
    rw [map_mul, seminormalIdempotent, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
      mul_blockRankOne, blockRankOne_apply_same, rankOneEnd_apply]
    simp
  let f : seminormalIdeal hq hr lam →ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ] M :=
    { toFun := fun x ↦ x.1 • m'
      map_add' := fun x y ↦ add_smul x.1 y.1 m'
      map_smul' := fun a x ↦ mul_smul a x.1 m' }
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hval := LinearMap.congr_fun hf0 ⟨seminormalIdempotent hq hr lam, Ideal.subset_span rfl⟩
    simp only [LinearMap.zero_apply] at hval
    have h1 : f ⟨seminormalIdempotent hq hr lam, Ideal.subset_span rfl⟩ = m' := by
      change seminormalIdempotent hq hr lam • (v • m) = v • m
      rw [← mul_smul, hev]
    rw [h1] at hval
    exact hm'_ne hval
  -- Step 3: Conclude bijectivity by simplicity of `seminormalIdeal hq hr lam` and `M`.
  have : IsSimpleModule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (seminormalIdeal hq hr lam) :=
    (seminormalIdeal_isSchurSplit hq hr lam).isSimpleModule
  have hker : LinearMap.ker f = ⊥ :=
    (eq_bot_or_eq_top (LinearMap.ker f)).resolve_right fun htop ↦
      hf_ne (LinearMap.ker_eq_top.mp htop)
  have hrange : LinearMap.range f = ⊤ :=
    (eq_bot_or_eq_top (LinearMap.range f)).resolve_left fun hbot ↦
      hf_ne (LinearMap.range_eq_bot.mp hbot)
  exact ⟨lam, ⟨LinearEquiv.ofBijective f
    ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩⟩⟩

/-! ### 2. Parabolic antisymmetrizer annihilation on tensor space -/

private theorem strand_mk_eq {r : ℕ} (k : Fin (r - 1)) (h : k.1 < r) :
    (⟨k.1, h⟩ : Fin r) = BraidGroup.strand k :=
  Fin.ext (BraidGroup.val_strand k).symm

private theorem strandSucc_mk_eq {r : ℕ} (k : Fin (r - 1)) (h : k.1 + 1 < r) :
    (⟨k.1 + 1, h⟩ : Fin r) = BraidGroup.strandSucc k :=
  Fin.ext (BraidGroup.val_strandSucc k).symm

private def prefixInvFinset {n r : ℕ} (hnr : n + 1 ≤ r) (w : Fin r → Fin n) :
    Finset (Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ w ⟨p.2.1, by omega⟩ < w ⟨p.1.1, by omega⟩

private theorem prefixInv_swap_lt {n r : ℕ} (hnr : n + 1 ≤ r) (w : Fin r → Fin n)
    (k : Fin (r - 1)) (hk : k.1 < n)
    (hw : w (BraidGroup.strandSucc k) < w (BraidGroup.strand k)) :
    (prefixInvFinset hnr (w ∘ Equiv.swap (BraidGroup.strand k) (BraidGroup.strandSucc k))).card <
      (prefixInvFinset hnr w).card := by
  let a : Fin (n + 1) := ⟨k.1, by omega⟩
  let b : Fin (n + 1) := ⟨k.1 + 1, by omega⟩
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap a b
  let w' : Fin r → Fin n := w ∘ Equiv.swap (BraidGroup.strand k) (BraidGroup.strandSucc k)
  -- Step 1: Identify prefix restriction of `w'` with `w` precomposed by `σ = Equiv.swap a b`.
  have hσ_eval : ∀ x : Fin (n + 1), w' ⟨x.1, by omega⟩ = w ⟨(σ x).1, by omega⟩ := by
    intro x
    change w (Equiv.swap (BraidGroup.strand k) (BraidGroup.strandSucc k) ⟨x.1, by omega⟩) = _
    congr 1
    apply Fin.ext
    dsimp only
    by_cases hxa : x = a
    · subst hxa
      rw [strand_mk_eq k (by omega), Equiv.swap_apply_left, BraidGroup.val_strandSucc]
      simp [σ, a, b]
    · by_cases hxb : x = b
      · subst hxb
        rw [strandSucc_mk_eq k (by omega), Equiv.swap_apply_right, BraidGroup.val_strand]
        simp [σ, a, b]
      · have hne1 : (⟨x.1, by omega⟩ : Fin r) ≠ BraidGroup.strand k := fun h ↦ hxa <| Fin.ext <| by
          have := congrArg Fin.val h
          rw [BraidGroup.val_strand] at this
          exact this
        have hne2 : (⟨x.1, by omega⟩ : Fin r) ≠ BraidGroup.strandSucc k := fun h ↦ hxb <|
          Fin.ext <| by
            have := congrArg Fin.val h
            rw [BraidGroup.val_strandSucc] at this
            exact this
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        simp [σ, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  -- Step 2: Embed `prefixInvFinset hnr w'` injectively into `(prefixInvFinset hnr w).erase (a, b)`.
  have hab_mem : (a, b) ∈ prefixInvFinset hnr w := by
    rw [prefixInvFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, by simp [a, b, Fin.lt_def], ?_⟩
    rw [strand_mk_eq k (by omega), strandSucc_mk_eq k (by omega)]
    exact hw
  let φ : Fin (n + 1) × Fin (n + 1) → Fin (n + 1) × Fin (n + 1) := fun p ↦ (σ p.1, σ p.2)
  have hφ_inj : Set.InjOn φ (prefixInvFinset hnr w') := by
    intro p₁ _ p₂ _ h
    exact Prod.ext (σ.injective (congrArg Prod.fst h)) (σ.injective (congrArg Prod.snd h))
  have hφ_maps : Set.MapsTo φ (prefixInvFinset hnr w') ((prefixInvFinset hnr w).erase (a, b)) := by
    intro p hp
    rw [Finset.mem_coe, prefixInvFinset, Finset.mem_filter] at hp
    rcases hp with ⟨_, hlt, hw'⟩
    have hp_ne : p ≠ (a, b) := by
      intro h
      subst h
      rw [hσ_eval a, hσ_eval b] at hw'
      simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right] at hw'
      rw [strand_mk_eq k (by omega), strandSucc_mk_eq k (by omega)] at hw'
      exact lt_asymm hw hw'
    rw [Finset.mem_coe, Finset.mem_erase, prefixInvFinset, Finset.mem_filter]
    refine ⟨?_, Finset.mem_univ _, ?_, ?_⟩
    · intro h
      have h1 : p.1 = b := by
        have := congrArg σ (congrArg Prod.fst h)
        simpa [φ, σ] using this
      have h2 : p.2 = a := by
        have := congrArg σ (congrArg Prod.snd h)
        simpa [φ, σ] using this
      rw [Fin.lt_def, h1, h2] at hlt
      simp [a, b] at hlt
    · dsimp only [φ]
      rw [Fin.lt_def] at hlt ⊢
      by_cases h1a : p.1 = a
      · have h2b : p.2 ≠ b := fun h2b ↦ hp_ne (Prod.ext h1a h2b)
        have h2a : p.2 ≠ a := fun h2a ↦ by rw [h1a, h2a] at hlt; omega
        rw [h1a, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2a h2b]
        have : p.2.1 ≠ k.1 + 1 := fun h ↦ h2b (Fin.ext h)
        rw [h1a] at hlt
        dsimp only [a, b] at hlt ⊢
        omega
      · by_cases h1b : p.1 = b
        · have h2a : p.2 ≠ a := fun h2a ↦ by rw [h1b, h2a] at hlt; simp [a, b] at hlt
          have h2b : p.2 ≠ b := fun h2b ↦ by rw [h1b, h2b] at hlt; omega
          rw [h1b, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2a h2b]
          rw [h1b] at hlt
          dsimp only [a, b] at hlt ⊢
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1a h1b]
          by_cases h2a : p.2 = a
          · rw [h2a, Equiv.swap_apply_left]
            rw [h2a] at hlt
            dsimp only [a, b] at hlt ⊢
            omega
          · by_cases h2b : p.2 = b
            · rw [h2b, Equiv.swap_apply_right]
              have : p.1.1 ≠ k.1 := fun h ↦ h1a (Fin.ext h)
              rw [h2b] at hlt
              dsimp only [a, b] at hlt ⊢
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne h2a h2b]
              exact hlt
    · dsimp only [φ]
      rwa [← hσ_eval p.1, ← hσ_eval p.2]
  -- Step 3: Compare cardinalities using the removed inversion `(a, b)`.
  have hle : (prefixInvFinset hnr w').card ≤ ((prefixInvFinset hnr w).erase (a, b)).card :=
    Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
  have hlt_erase : ((prefixInvFinset hnr w).erase (a, b)).card < (prefixInvFinset hnr w).card :=
    Finset.card_erase_lt_of_mem hab_mem
  exact lt_of_le_of_lt hle hlt_erase

private theorem exists_adj_inv_of_prefixInv_pos {n r : ℕ} (hnr : n + 1 ≤ r) (w : Fin r → Fin n)
    (hpos : 0 < (prefixInvFinset hnr w).card) :
    ∃ k : Fin (r - 1), k.1 < n ∧ w (BraidGroup.strandSucc k) < w (BraidGroup.strand k) := by
  by_contra hno
  push Not at hno
  have hmono : Monotone (fun j : Fin (n + 1) ↦ w ⟨j.1, by omega⟩) := by
    intro x y hxy
    have hstep : ∀ d : ℕ, ∀ (a : Fin (n + 1)) (h : a.1 + d < n + 1),
        w ⟨a.1, by omega⟩ ≤ w ⟨a.1 + d, by omega⟩ := by
      intro d
      induction d with
      | zero => intro a _; simp
      | succ d ih =>
        intro a h
        have h1 := ih a (by omega)
        let k : Fin (r - 1) := ⟨a.1 + d, by omega⟩
        have hk := hno k (by dsimp [k]; omega)
        rw [← strand_mk_eq k (by omega), ← strandSucc_mk_eq k (by omega)] at hk
        exact le_trans h1 hk
    have hdiff := hstep (y.1 - x.1) x (by omega)
    have hy : x.1 + (y.1 - x.1) = y.1 := by omega
    simpa [hy] using hdiff
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [prefixInvFinset, Finset.mem_filter] at hp
  exact not_le_of_gt hp.2.2 (hmono hp.2.1.le)

private theorem exists_adj_eq_of_prefixInv_zero {n r : ℕ} (hnr : n + 1 ≤ r) (w : Fin r → Fin n)
    (hzero : (prefixInvFinset hnr w).card = 0) :
    ∃ k : Fin (r - 1), k.1 < n ∧ w (BraidGroup.strand k) = w (BraidGroup.strandSucc k) := by
  have hmono : Monotone (fun j : Fin (n + 1) ↦ w ⟨j.1, by omega⟩) := by
    intro x y hxy
    by_contra hlt
    push Not at hlt
    have hxy_lt : x < y := lt_of_le_of_ne hxy fun heq ↦ by subst heq; exact lt_irrefl _ hlt
    have hmem : (x, y) ∈ prefixInvFinset hnr w := by
      rw [prefixInvFinset, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hxy_lt, hlt⟩
    have hpos : 0 < (prefixInvFinset hnr w).card := Finset.card_pos.mpr ⟨(x, y), hmem⟩
    omega
  have hlt_card : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨x, y, hne, hfeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin (n + 1) ↦ w ⟨j.1, by omega⟩) hlt_card
  have hordered : ∃ a b : Fin (n + 1), a < b ∧ w ⟨a.1, by omega⟩ = w ⟨b.1, by omega⟩ := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x, y, h, hfeq⟩
    · exact ⟨y, x, h, hfeq.symm⟩
  rcases hordered with ⟨a, b, hab, heq⟩
  let k : Fin (r - 1) := ⟨a.1, by omega⟩
  refine ⟨k, show k.1 < n from by dsimp [k]; omega, ?_⟩
  rw [← strand_mk_eq k (by omega), ← strandSucc_mk_eq k (by omega)]
  have hle1 : w ⟨a.1, by omega⟩ ≤ w ⟨a.1 + 1, by omega⟩ :=
    hmono (show a ≤ ⟨a.1 + 1, by omega⟩ from Nat.le_succ a.1)
  have hle2 : w ⟨a.1 + 1, by omega⟩ ≤ w ⟨b.1, by omega⟩ :=
    hmono (show (⟨a.1 + 1, by omega⟩ : Fin (n + 1)) ≤ b from Nat.succ_le_of_lt hab)
  exact le_antisymm hle1 (heq ▸ hle2)

private theorem q_add_inv_ne_zero_of_transcendental {F : Type*} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) : (q : F) + ((q⁻¹ : Fˣ) : F) ≠ 0 := by
  intro h
  have hsq : (q : F) ^ 2 = -1 := by
    have hmul := congrArg ((q : F) * ·) h
    have hq0 : (q : F) ≠ 0 := q.ne_zero
    simp only [mul_add, mul_zero, Units.val_inv_eq_inv_val, mul_inv_cancel₀ hq0] at hmul
    linear_combination hmul
  have h4 : (q : F) ^ 4 - (q : F) ^ 0 = 0 := by
    have : (q : F) ^ 4 = ((q : F) ^ 2) ^ 2 := by ring
    rw [this, hsq]
    norm_num
  exact pow_sub_pow_ne_zero_of_transcendental hq (by decide : (4 : ℕ) ≠ 0) h4

private theorem op_parabolicEigenSum_op_T_smul
    {F : Type u} [Field F] {q : Fˣ} {n r : ℕ} (k : Fin (r - 1)) (hk : k.1 < n)
    (v : (Fin r → Fin n) →₀ F) :
    let y : TauCeti.TypeAHeckeAlgebra F q r :=
      TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q)
        (TauCeti.permCoxeterSystem r) {j : Fin (r - 1) | j.1 < n} (-((q⁻¹ : Fˣ) : F))
    MulOpposite.op y • (MulOpposite.op (TauCeti.TypeAHeckeAlgebra.T q k) • v) =
      (-((q⁻¹ : Fˣ) : F)) • (MulOpposite.op y • v) := by
  intro y
  have ha_quad : (-((q⁻¹ : Fˣ) : F)) * (-((q⁻¹ : Fˣ) : F)) =
      ((q : F) - ((q⁻¹ : Fˣ) : F)) * (-((q⁻¹ : Fˣ) : F)) + 1 := by
    have hq0 : (q : F) ≠ 0 := q.ne_zero
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  have hTy : TauCeti.TypeAHeckeAlgebra.T q k * y = (-((q⁻¹ : Fˣ) : F)) • y :=
    TauCeti.TypeAHeckeAlgebra.T_mul_parabolicEigenSum
      (TauCeti.permCoxeterSystem r) {j : Fin (r - 1) | j.1 < n} ha_quad hk
  calc MulOpposite.op y • (MulOpposite.op (TauCeti.TypeAHeckeAlgebra.T q k) • v)
      = (MulOpposite.op y * MulOpposite.op (TauCeti.TypeAHeckeAlgebra.T q k)) • v := by
          rw [← mul_smul]
    _ = MulOpposite.op (TauCeti.TypeAHeckeAlgebra.T q k * y) • v := by
          rw [← MulOpposite.op_mul]
    _ = (-((q⁻¹ : Fˣ) : F)) • (MulOpposite.op y • v) := by
          rw [hTy, MulOpposite.op_smul, smul_assoc]

/-- When `n + 1 ≤ r` and `q : Fˣ` is transcendental over `ℚ`, the opposite parabolic
antisymmetrizer on the first `n + 1` strands annihilates the entire tensor space
`(Fin r → Fin n) →₀ F`. -/
theorem op_parabolicEigenSum_neg_inv_smul_tensorSpace_eq_zero
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {n r : ℕ} (hnr : n + 1 ≤ r) (v : (Fin r → Fin n) →₀ F) :
    MulOpposite.op (TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q)
      (TauCeti.permCoxeterSystem r) {k : Fin (r - 1) | k.1 < n} (-((q⁻¹ : Fˣ) : F))) • v = 0 := by
  set y : TauCeti.TypeAHeckeAlgebra F q r :=
    TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q)
      (TauCeti.permCoxeterSystem r) {k : Fin (r - 1) | k.1 < n} (-((q⁻¹ : Fˣ) : F))
  -- Step 1: Prove annihilation on every basis tensor by strong induction on prefix inversions.
  have hsingle : ∀ w : Fin r → Fin n, MulOpposite.op y • (Finsupp.single w (1 : F)) = 0 := by
    suffices h : ∀ m : ℕ, ∀ w : Fin r → Fin n, (prefixInvFinset hnr w).card = m →
        MulOpposite.op y • (Finsupp.single w (1 : F)) = 0 from fun w ↦ h _ w rfl
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro w hm
      by_cases hm0 : m = 0
      · subst hm0
        obtain ⟨k, hk, heq⟩ := exists_adj_eq_of_prefixInv_zero hnr w hm
        have hT_act : MulOpposite.op (TauCeti.TypeAHeckeAlgebra.T q k) •
            (Finsupp.single w (1 : F)) = (q : F) • (Finsupp.single w (1 : F)) := by
          rw [op_T_smul_tensorSpace, TauCeti.TypeAHeckeAlgebra.jimbo_T,
            KnotTheory.jimboGenerator_single_one]
          simp [heq]
        have hmul_act : (q : F) • (MulOpposite.op y • (Finsupp.single w (1 : F))) =
            (-((q⁻¹ : Fˣ) : F)) • (MulOpposite.op y • (Finsupp.single w (1 : F))) := by
          rw [smul_comm, ← hT_act]
          exact op_parabolicEigenSum_op_T_smul k hk (Finsupp.single w (1 : F))
        have hsum_zero : ((q : F) + ((q⁻¹ : Fˣ) : F)) •
            (MulOpposite.op y • (Finsupp.single w (1 : F))) = 0 := by
          rw [add_smul, hmul_act, neg_smul, neg_add_cancel]
        exact (smul_eq_zero.mp hsum_zero).resolve_left (q_add_inv_ne_zero_of_transcendental hq)
      · have hpos : 0 < (prefixInvFinset hnr w).card := by omega
        obtain ⟨k, hk, hlt⟩ := exists_adj_inv_of_prefixInv_pos hnr w hpos
        let w' : Fin r → Fin n :=
          w ∘ Equiv.swap (BraidGroup.strand k) (BraidGroup.strandSucc k)
        have hlt_card : (prefixInvFinset hnr w').card < m := by
          rw [← hm]
          exact prefixInv_swap_lt hnr w k hk hlt
        have hw'_act : MulOpposite.op (TauCeti.TypeAHeckeAlgebra.T q k) •
            (Finsupp.single w' (1 : F)) = Finsupp.single w (1 : F) := by
          rw [op_T_smul_tensorSpace, TauCeti.TypeAHeckeAlgebra.jimbo_T,
            KnotTheory.jimboGenerator_single_one]
          have h1 : w' (BraidGroup.strand k) = w (BraidGroup.strandSucc k) := by simp [w']
          have h2 : w' (BraidGroup.strandSucc k) = w (BraidGroup.strand k) := by simp [w']
          have hne : w' (BraidGroup.strand k) ≠ w' (BraidGroup.strandSucc k) := by
            rw [h1, h2]; exact ne_of_lt hlt
          have hlt' : w' (BraidGroup.strand k) < w' (BraidGroup.strandSucc k) := by
            rw [h1, h2]; exact hlt
          have hcomp : w' ∘ Equiv.swap (BraidGroup.strand k) (BraidGroup.strandSucc k) = w := by
            ext i; simp [w']
          simp [hne, hlt', hcomp]
        calc MulOpposite.op y • (Finsupp.single w (1 : F))
            = MulOpposite.op y •
                (MulOpposite.op (TauCeti.TypeAHeckeAlgebra.T q k) •
                  (Finsupp.single w' (1 : F))) := by rw [← hw'_act]
          _ = (-((q⁻¹ : Fˣ) : F)) • (MulOpposite.op y • (Finsupp.single w' (1 : F))) :=
                op_parabolicEigenSum_op_T_smul k hk (Finsupp.single w' (1 : F))
          _ = 0 := by rw [ih _ hlt_card w' rfl, smul_zero]
  -- Step 2: Extend from basis tensors to all `v` by `F`-linearity.
  refine Finsupp.induction_linear v (by simp) (fun f g hf hg ↦ by rw [smul_add, hf, hg, add_zero])
    (fun w c ↦ ?_)
  have hsc : Finsupp.single w c = c • Finsupp.single w (1 : F) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsc, smul_comm, hsingle w, smul_zero]

/-! ### 3. Parabolic eigen-action and tensor-space spectrum characterization -/

private theorem op_wordProd_T_smul_of_forall_op_T_smul {F : Type u} [Field F] {q : Fˣ} {r : ℕ}
    {M : Type*} [AddCommGroup M] [Module F M] [Module (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ M]
    [IsScalarTower F (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ M]
    {J : Set (Fin (r - 1))} {v : M} {a : F}
    (hv : ∀ k ∈ J, MulOpposite.op (TauCeti.TypeAHeckeAlgebra.T q k) • v = a • v) :
    ∀ ω : List (Fin (r - 1)), (∀ k ∈ ω, k ∈ J) →
      MulOpposite.op (ω.map (TauCeti.TypeAHeckeAlgebra.T (R := F) q)).prod • v =
        a ^ ω.length • v := by
  intro ω
  induction ω with
  | nil =>
    intro _
    simp
  | cons k tl ih =>
    intro hmem
    rw [List.map_cons, List.prod_cons, MulOpposite.op_mul, mul_smul,
      hv k (hmem k List.mem_cons_self), smul_comm,
      ih (fun j hj ↦ hmem j (List.mem_cons_of_mem k hj)), smul_smul, List.length_cons,
      pow_succ']

private theorem op_parabolicEigenSum_smul_of_forall_op_T_smul {F : Type u} [Field F] {q : Fˣ}
    {r : ℕ} {M : Type*} [AddCommGroup M] [Module F M]
    [Module (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ M]
    [IsScalarTower F (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ M]
    (J : Set (Fin (r - 1))) [Fintype ((TauCeti.permCoxeterSystem r).parabolic J)] {v : M} {a : F}
    (hv : ∀ k ∈ J, MulOpposite.op (TauCeti.TypeAHeckeAlgebra.T q k) • v = a • v) :
    let cs := TauCeti.permCoxeterSystem r
    MulOpposite.op (TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs J a) • v =
      (∑ w : cs.parabolic J, a ^ (2 * cs.length (w : Equiv.Perm (Fin r)))) • v := by
  intro cs
  rw [TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_eq_sum,
    show MulOpposite.op (∑ w : cs.parabolic J,
        a ^ cs.length (w : Equiv.Perm (Fin r)) •
          TauCeti.TypeAHeckeAlgebra.Tw (R := F) q cs (w : Equiv.Perm (Fin r))) =
      ∑ w : cs.parabolic J,
        MulOpposite.op (a ^ cs.length (w : Equiv.Perm (Fin r)) •
          TauCeti.TypeAHeckeAlgebra.Tw (R := F) q cs (w : Equiv.Perm (Fin r))) from
      map_sum MulOpposite.opAddEquiv _ _,
    Finset.sum_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [MulOpposite.op_smul, smul_assoc]
  obtain ⟨ω, hω, hωJ, hω_eq⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic w.2
  have hTw : TauCeti.TypeAHeckeAlgebra.Tw (R := F) q cs (w : Equiv.Perm (Fin r)) =
      (ω.map (TauCeti.TypeAHeckeAlgebra.T (R := F) q)).prod := by
    rw [← hω_eq]
    exact TauCeti.TypeAHeckeAlgebra.Tw_wordProd cs hω
  have hlen : cs.length (w : Equiv.Perm (Fin r)) = ω.length := by
    rw [← hω_eq]
    exact hω
  rw [hTw, op_wordProd_T_smul_of_forall_op_T_smul hv ω hωJ, hlen, smul_smul, ← pow_add, two_mul]

private theorem sum_pow_two_mul_length_ne_zero {F : Type u} [Field F] [CharZero F]
    {a : F} (ha : Transcendental ℚ a) {r : ℕ} (J : Set (Fin (r - 1)))
    [Fintype ((TauCeti.permCoxeterSystem r).parabolic J)] :
    let cs := TauCeti.permCoxeterSystem r
    (∑ w : cs.parabolic J, a ^ (2 * cs.length (w : Equiv.Perm (Fin r)))) ≠ 0 := by
  intro cs
  let P : Polynomial ℚ :=
    ∑ w : cs.parabolic J, Polynomial.X ^ (2 * cs.length (w : Equiv.Perm (Fin r)))
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc0 : P.coeff 0 = 0 := by rw [h0, Polynomial.coeff_zero]
    have hcoeff : P.coeff 0 =
        ∑ w : cs.parabolic J,
          (Polynomial.X ^ (2 * cs.length (w : Equiv.Perm (Fin r))) : Polynomial ℚ).coeff 0 :=
      map_sum (Polynomial.lcoeff ℚ 0) _ _
    have hnonneg : ∀ w : cs.parabolic J,
        (0 : ℚ) ≤
          (Polynomial.X ^ (2 * cs.length (w : Equiv.Perm (Fin r))) : Polynomial ℚ).coeff 0 := by
      intro w
      rw [Polynomial.coeff_X_pow]
      split_ifs <;> norm_num
    have hone_mem : (1 : cs.parabolic J) ∈ (Finset.univ : Finset (cs.parabolic J)) :=
      Finset.mem_univ 1
    have hge :
        (Polynomial.X ^ (2 * cs.length ((1 : cs.parabolic J) : Equiv.Perm (Fin r))) :
          Polynomial ℚ).coeff 0 ≤ P.coeff 0 := by
      rw [hcoeff]
      exact Finset.single_le_sum (fun w _ ↦ hnonneg w) hone_mem
    have hone_val :
        (Polynomial.X ^ (2 * cs.length ((1 : cs.parabolic J) : Equiv.Perm (Fin r))) :
          Polynomial ℚ).coeff 0 = 1 := by
      simp [CoxeterSystem.length_one]
    rw [hone_val, hc0] at hge
    norm_num at hge
  intro hzero
  apply ha
  refine ⟨P, hP_ne, ?_⟩
  simpa [P, map_sum, map_pow] using hzero

private theorem parts_card_le_of_nontrivial_hom_seminormalIdeal
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (lam : r.Partition)
    (hnt : Nontrivial (seminormalIdeal hq hr lam →ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
        ((Fin r → Fin n) →₀ F))) :
    lam.parts.card ≤ n := by
  by_contra hlt
  push Not at hlt
  have hnr : n + 1 ≤ r := le_trans (Nat.succ_le_of_lt hlt) (Nat.Partition.card_parts_le lam)
  -- Step 1: Transport a nonzero homomorphism to an injection `SeminormalMod →ₗ V^{⊗r}`.
  obtain ⟨f0, hf0_ne⟩ := exists_ne
    (0 : seminormalIdeal hq hr lam →ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
      ((Fin r → Fin n) →₀ F))
  let f : SeminormalMod hq hr lam →ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
      ((Fin r → Fin n) →₀ F) :=
    f0.comp (seminormalIdealEquiv hq hr lam).symm.toLinearMap
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hf0_ne
    refine LinearMap.ext fun x ↦ ?_
    have := LinearMap.congr_fun hf0 (seminormalIdealEquiv hq hr lam x)
    simpa [f] using this
  have : IsSimpleModule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (SeminormalMod hq hr lam) :=
    (seminormalMod_isSchurSplit hq hr lam).isSimpleModule
  have hker : LinearMap.ker f = ⊥ :=
    (eq_bot_or_eq_top (LinearMap.ker f)).resolve_right fun htop ↦
      hf_ne (LinearMap.ker_eq_top.mp htop)
  have hfinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker
  -- Step 2: Evaluate the `(n+1)`-strand antisymmetrizer on the column-reading basis vector.
  let e_col : SeminormalMod hq hr lam := ⟨Pi.single (colReadingTableau lam) (1 : F)⟩
  have he_col_ne : e_col ≠ 0 := seminormalMod_single_ne_zero hq hr lam (colReadingTableau lam)
  let J : Set (Fin (r - 1)) := {k : Fin (r - 1) | k.1 < n}
  let instFinJ : Fintype ((TauCeti.permCoxeterSystem r).parabolic J) :=
    Fintype.ofFinite ((TauCeti.permCoxeterSystem r).parabolic J)
  have hT_col : ∀ k ∈ J,
      MulOpposite.op (TauCeti.TypeAHeckeAlgebra.T q k) • e_col =
        (-((q⁻¹ : Fˣ) : F)) • e_col := by
    intro k hk
    change k.1 < n at hk
    apply congrArg SeminormalMod.mk
    exact typeAHeckeOpWedderburnEquiv_op_T_colReading hq hr lam k (by omega)
  let y : TauCeti.TypeAHeckeAlgebra F q r :=
    TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q)
      (TauCeti.permCoxeterSystem r) J (-((q⁻¹ : Fˣ) : F))
  have hy_act : MulOpposite.op y • e_col =
      (∑ w : (TauCeti.permCoxeterSystem r).parabolic J,
        ((q⁻¹ : Fˣ) : F) ^ (2 * (TauCeti.permCoxeterSystem r).length
          (w : Equiv.Perm (Fin r)))) • e_col := by
    have h := op_parabolicEigenSum_smul_of_forall_op_T_smul J hT_col
    refine h.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [pow_mul, neg_sq, ← pow_mul]
  have hcoeff_ne :
      (∑ w : (TauCeti.permCoxeterSystem r).parabolic J,
        ((q⁻¹ : Fˣ) : F) ^ (2 * (TauCeti.permCoxeterSystem r).length
          (w : Equiv.Perm (Fin r)))) ≠ 0 :=
    sum_pow_two_mul_length_ne_zero (transcendental_inv hq) J
  have hye_ne : MulOpposite.op y • e_col ≠ 0 := by
    rw [hy_act]
    exact smul_ne_zero hcoeff_ne he_col_ne
  -- Step 3: Tensor-space annihilation kills `f (op y • e_col)`, contradicting injectivity.
  have hf_zero : f (MulOpposite.op y • e_col) = 0 := by
    rw [map_smul]
    exact op_parabolicEigenSum_neg_inv_smul_tensorSpace_eq_zero hq hnr (f e_col)
  exact hye_ne (hfinj (hf_zero.trans (map_zero f).symm))

private theorem nontrivial_hom_seminormalIdeal_of_parts_card_le
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (lam : r.Partition) (hcard : lam.parts.card ≤ n) :
    Nontrivial (seminormalIdeal hq hr lam →ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
        ((Fin r → Fin n) →₀ F)) := by
  let μ : WeakComposition n r :=
    ((antitoneWeakCompositionEquivPartitionBounded n r).symm ⟨lam, hcard⟩).1
  let instFinMu : Fintype ((TauCeti.permCoxeterSystem r).parabolic (youngParabolicSet μ)) :=
    Fintype.ofFinite ((TauCeti.permCoxeterSystem r).parabolic (youngParabolicSet μ))
  -- Step 1: Map the permutation module `M^μ` onto `SeminormalMod` via the row-reading vector.
  let e_row : SeminormalMod hq hr lam := ⟨Pi.single (rowReadingTableau lam) (1 : F)⟩
  have he_row_ne : e_row ≠ 0 := seminormalMod_single_ne_zero hq hr lam (rowReadingTableau lam)
  let φ : rightPermutationModule F q μ →ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
      SeminormalMod hq hr lam :=
    { toFun := fun x ↦ MulOpposite.op x.1 • e_row
      map_add' := fun x y ↦ by
        change MulOpposite.op (x.1 + y.1) • e_row = _
        rw [MulOpposite.op_add, add_smul]
      map_smul' := fun h x ↦ by
        change MulOpposite.op (x.1 * MulOpposite.unop h) • e_row = _
        rw [MulOpposite.op_mul, MulOpposite.op_unop, mul_smul]
        rfl }
  have hT_row : ∀ k ∈ youngParabolicSet μ,
      MulOpposite.op (TauCeti.TypeAHeckeAlgebra.T q k) • e_row = (q : F) • e_row := by
    intro k hk
    apply congrArg SeminormalMod.mk
    exact typeAHeckeOpWedderburnEquiv_op_T_rowReading hq hr lam hcard k hk
  have hsym_mem : youngSymmetrizer (F := F) q μ ∈ rightPermutationModule F q μ := by
    rw [rightPermutationModule_def]
    exact Submodule.subset_span rfl
  have hφ_ne : φ ≠ 0 := by
    intro hφ0
    have hval := LinearMap.congr_fun hφ0 ⟨youngSymmetrizer q μ, hsym_mem⟩
    simp only [LinearMap.zero_apply] at hval
    change MulOpposite.op (youngSymmetrizer q μ) • e_row = 0 at hval
    rw [youngSymmetrizer_def,
      op_parabolicEigenSum_smul_of_forall_op_T_smul (youngParabolicSet μ) hT_row] at hval
    exact smul_ne_zero (sum_pow_two_mul_length_ne_zero hq (youngParabolicSet μ)) he_row_ne hval
  have : IsSimpleModule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (SeminormalMod hq hr lam) :=
    (seminormalMod_isSchurSplit hq hr lam).isSimpleModule
  have hφ_surj : Function.Surjective φ := by
    have hrange : LinearMap.range φ = ⊤ :=
      (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left fun hbot ↦
        hφ_ne (LinearMap.range_eq_bot.mp hbot)
    exact LinearMap.range_eq_top.mp hrange
  -- Step 2: Split `ker φ` by semisimplicity to embed `seminormalIdeal` into tensor space.
  have : IsSemisimpleRing (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ :=
    isSemisimpleRing_typeAHeckeAlgebra_op_of_transcendental hq r
  obtain ⟨K, hK⟩ := exists_isCompl (LinearMap.ker φ)
  let g : K →ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ] SeminormalMod hq hr lam :=
    φ.comp K.subtype
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hker_mem : (x - y).1 ∈ LinearMap.ker φ :=
      LinearMap.mem_ker.mpr (by rw [Submodule.coe_sub, map_sub]; exact sub_eq_zero.mpr hxy)
    have hsub : (x - y).1 ∈ LinearMap.ker φ ⊓ K := ⟨hker_mem, (x - y).2⟩
    rw [hK.inf_eq_bot, Submodule.mem_bot] at hsub
    exact sub_eq_zero.mp (Subtype.ext hsub)
  have hg_surj : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := hφ_surj y
    have hx : x ∈ LinearMap.ker φ ⊔ K := by rw [hK.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨b, hb⟩, ?_⟩
    change φ b = φ (a + b)
    rw [map_add, LinearMap.mem_ker.mp ha, zero_add]
  let eK : K ≃ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ] SeminormalMod hq hr lam :=
    LinearEquiv.ofBijective g ⟨hg_inj, hg_surj⟩
  let ι : SeminormalMod hq hr lam →ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
      ((Fin r → Fin n) →₀ F) :=
    (tensorSpaceEquivDirectSumPermutation F q n r).symm.toLinearMap.comp
      ((DirectSum.lof (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (WeakComposition n r)
        (fun ν ↦ rightPermutationModule F q ν) μ).comp
        (K.subtype.comp eK.symm.toLinearMap))
  have hι_inj : Function.Injective ι :=
    (tensorSpaceEquivDirectSumPermutation F q n r).symm.injective.comp
      ((DirectSum.of_injective (β := fun ν ↦ rightPermutationModule F q ν) μ).comp
        (Subtype.val_injective.comp eK.symm.injective))
  let f : seminormalIdeal hq hr lam →ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
      ((Fin r → Fin n) →₀ F) :=
    ι.comp (seminormalIdealEquiv hq hr lam).toLinearMap
  have hf_ne : f ≠ 0 := by
    intro hf0
    have h0 := LinearMap.congr_fun hf0 ((seminormalIdealEquiv hq hr lam).symm e_row)
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearMap.zero_apply] at h0
    exact he_row_ne (hι_inj (h0.trans (map_zero ι).symm))
  exact ⟨⟨f, 0, hf_ne⟩⟩

/-- A seminormal minimal left ideal `seminormalIdeal hq hr lam` admits a nonzero
`(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ`-linear homomorphism into the tensor space
`(Fin r → Fin n) →₀ F` if and only if `lam` has at most `n` parts. -/
theorem nontrivial_hom_seminormalIdeal_tensorSpace_iff
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (lam : r.Partition) :
    Nontrivial (seminormalIdeal hq hr lam →ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
        ((Fin r → Fin n) →₀ F)) ↔ lam.parts.card ≤ n :=
  ⟨parts_card_le_of_nontrivial_hom_seminormalIdeal hq hr n lam,
    nontrivial_hom_seminormalIdeal_of_parts_card_le hq hr n lam⟩

/-! ### 4. Complete generic type-A Hecke tensor-space spectrum -/

/-- Complete generic type-A Hecke tensor-space spectrum theorem for `1 ≤ r`: there exists a family
of Schur-split minimal left ideals of `(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ` indexed by
`r.Partition` that is pairwise non-isomorphic, exhausts all simple left ideals up to isomorphism,
and whose members admit nonzero homomorphisms into `(Fin r → Fin n) →₀ F` if and only if the
partition has at most `n` parts. -/
theorem typeAHeckeAlgebra_tensorSpace_spectrum_pos
    {F : Type u} [Field F] [CharZero F] {q : Fˣ} (hq : Transcendental ℚ (q : F))
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∃ S : r.Partition →
        Submodule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ,
      (∀ lam : r.Partition,
        Module.IsSchurSplit F (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ (S lam)) ∧
      (∀ lam mu : r.Partition,
        Nonempty (S lam ≃ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ] S mu) → lam = mu) ∧
      (∀ M : Submodule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ
          (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ,
        IsSimpleModule (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ M →
        ∃ lam : r.Partition, Nonempty (S lam ≃ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ] M)) ∧
      (∀ lam : r.Partition,
        Nontrivial (S lam →ₗ[(TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ] ((Fin r → Fin n) →₀ F)) ↔
          lam.parts.card ≤ n) :=
  ⟨seminormalIdeal hq hr,
    seminormalIdeal_isSchurSplit hq hr,
    fun _ _ h ↦ seminormalIdeal_eq_of_linearEquiv hq hr h,
    fun M _ ↦ exists_linearEquiv_seminormalIdeal hq hr M,
    nontrivial_hom_seminormalIdeal_tensorSpace_iff hq hr n⟩

end PaperLib.RepresentationTheory.HeckeAlgebra
