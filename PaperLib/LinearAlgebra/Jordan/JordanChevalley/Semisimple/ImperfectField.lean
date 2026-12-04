module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Lie.AdjointAction.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.LinearAlgebra.GeneralLinearGroup.TensorProduct
public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative

import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Semisimple.Basic
import Mathlib.Algebra.Central.End
import TauCeti.Algebra.Lie.AdjointAction.Frobenius
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.LinearAlgebra.Dual.Exp
import TauCeti.LinearAlgebra.End.TensorProduct
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Sharp Positive-Characteristic Counterexamples over Imperfect Fields

This module constructs sharp positive-characteristic counterexamples over imperfect fields showing
that the `[PerfectField K]` hypothesis is essential for:
1. Closure of semisimplicity under commuting differences/sums on `L ⊗[K] L` for
   `L = AdjoinRoot (X ^ p - C t)` in prime characteristic `p` with `∀ c : K, c ^ p ≠ t`
   (`Module.End.not_isSemisimple_adjoinRoot_rTensor_sub_lTensor`).
2. Preservation of semisimplicity under purely inseparable scalar extension
   (`Module.End.not_isSemisimple_lmul_baseChange`,
   `Module.End.minpoly_powerBasis_gen_baseChange_charP`).
3. Preservation of semisimplicity under the Lie adjoint operator `LieAlgebra.ad`
   (`Module.End.not_isSemisimple_ad_adjoinRoot_lmul_root`).
4. Tensor products of semisimple automorphisms: contrast between odd prime characteristic
   (`Module.End.isSemisimple_adjoinRoot_tensorSquare_of_ne_two`), characteristic `2`
   (`Module.End.not_isSemisimple_adjoinRoot_tensorSquare_two`), and contragredient tensor products
   in arbitrary prime characteristic
   (`Module.End.exists_contragredient_tensorProduct_unipotent_not_isSemisimple`), together with
   unconditional `[Nontrivial]` witnesses over `RatFunc (ZMod 2)`.

## Main declarations

- `Module.End.finrank_adjoinRoot_X_pow_sub_C`, `Module.End.minpoly_adjoinRoot_lmul_root`,
  `Module.End.isSemisimple_adjoinRoot_lmul_root`.
- `Module.End.adjoinRoot_rTensor_sub_lTensor_ne_zero`,
  `Module.End.adjoinRoot_rTensor_sub_lTensor_pow_eq_zero`,
  `Module.End.isNilpotent_adjoinRoot_rTensor_sub_lTensor`,
  `Module.End.not_isSemisimple_adjoinRoot_rTensor_sub_lTensor`.
- `Module.End.ad_adjoinRoot_lmul_root_ne_zero`,
  `Module.End.ad_adjoinRoot_lmul_root_pow_eq_zero`,
  `Module.End.isNilpotent_ad_adjoinRoot_lmul_root`,
  `Module.End.not_isSemisimple_ad_adjoinRoot_lmul_root`.
- `Module.End.lmul_baseChange_sub_algebraMap_ne_zero`,
  `Module.End.lmul_baseChange_sub_algebraMap_pow_eq_zero`,
  `Module.End.not_isSemisimple_lmul_baseChange`,
  `Module.End.minpoly_powerBasis_gen_baseChange_charP`.
- `Module.End.isSemisimple_adjoinRoot_tensorSquare_of_ne_two`,
  `Module.End.not_isSemisimple_adjoinRoot_tensorSquare_two`,
  `Module.End.exists_contragredient_tensorProduct_unipotent_not_isSemisimple`.
- `Module.End.exists_commute_isSemisimple_sub_not_isSemisimple_ratFunc_zmod_two`,
  `Module.End.exists_isSemisimple_ad_not_isSemisimple_ratFunc_zmod_two`,
  `Module.End.exists_isSemisimple_baseChange_not_isSemisimple_ratFunc_zmod_two`.
-/

public section

open Module Polynomial
open scoped TensorProduct

namespace Module.End

section PrimePowerIrreducible

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] {t : K}

/-- When `p` is prime and `∀ c : K, c ^ p ≠ t`, `AdjoinRoot (X ^ p - C t)` has `K`-vector-space
dimension `p`. -/
theorem finrank_adjoinRoot_X_pow_sub_C (ht : ∀ c : K, c ^ p ≠ t) :
    Module.finrank K (AdjoinRoot (X ^ p - C t)) = p := by
  have hp0 : (X ^ p - C t : K[X]) ≠ 0 :=
    (irreducible_X_pow_sub_C_of_prime Fact.out ht).ne_zero
  rw [(AdjoinRoot.powerBasis hp0).finrank, AdjoinRoot.powerBasis_dim]
  exact Polynomial.natDegree_X_pow_sub_C (n := p) (a := t)

/-- When `p` is prime and `∀ c : K, c ^ p ≠ t`, left multiplication by
`AdjoinRoot.root (X ^ p - C t)` on `AdjoinRoot (X ^ p - C t)` has minimal polynomial
`X ^ p - C t` over `K`. -/
theorem minpoly_adjoinRoot_lmul_root (ht : ∀ c : K, c ^ p ≠ t) :
    minpoly K (Algebra.lmul K (AdjoinRoot (X ^ p - C t)) (AdjoinRoot.root (X ^ p - C t))) =
      X ^ p - C t := by
  have hirr : Irreducible (X ^ p - C t : K[X]) := irreducible_X_pow_sub_C_of_prime Fact.out ht
  have : Fact (Irreducible (X ^ p - C t : K[X])) := ⟨hirr⟩
  have hmonic : (X ^ p - C t : K[X]).Monic :=
    Polynomial.monic_X_pow_sub_C t (Fact.out : p.Prime).ne_zero
  refine (minpoly.eq_of_irreducible_of_monic hirr ?_ hmonic).symm
  rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]

/-- Over any field `K`, if `p` is prime and `t : K` has no `p`-th root in `K`, then `K`-linear left
multiplication by `AdjoinRoot.root (X ^ p - C t)` on `AdjoinRoot (X ^ p - C t)` is semisimple
(since its annihilating polynomial `X ^ p - C t` is irreducible and therefore squarefree). -/
theorem isSemisimple_adjoinRoot_lmul_root (ht : ∀ c : K, c ^ p ≠ t) :
    IsSemisimple (Algebra.lmul K (AdjoinRoot (X ^ p - C t))
      (AdjoinRoot.root (X ^ p - C t))) := by
  refine isSemisimple_of_squarefree_aeval_eq_zero
    (irreducible_X_pow_sub_C_of_prime Fact.out ht).squarefree ?_
  rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]

private lemma adjoinRoot_root_notMem_range_algebraMap (ht : ∀ c : K, c ^ p ≠ t) :
    AdjoinRoot.root (X ^ p - C t) ∉ Set.range (algebraMap K (AdjoinRoot (X ^ p - C t))) := by
  rintro ⟨c, hc⟩
  have : Fact (Irreducible (X ^ p - C t : K[X])) :=
    ⟨irreducible_X_pow_sub_C_of_prime Fact.out ht⟩
  have hpow : AdjoinRoot.root (X ^ p - C t) ^ p =
      algebraMap K (AdjoinRoot (X ^ p - C t)) t := by
    rw [AdjoinRoot.algebraMap_eq]
    exact root_X_pow_sub_C_pow p t
  rw [← hc, ← map_pow] at hpow
  exact ht c ((algebraMap K (AdjoinRoot (X ^ p - C t))).injective hpow)

private lemma adjoinRoot_lmul_root_ne_algebraMap (ht : ∀ c : K, c ^ p ≠ t) (c : K) :
    Algebra.lmul K (AdjoinRoot (X ^ p - C t)) (AdjoinRoot.root (X ^ p - C t)) ≠
      algebraMap K (End K (AdjoinRoot (X ^ p - C t))) c := by
  intro hc
  refine adjoinRoot_root_notMem_range_algebraMap p ht ⟨c, ?_⟩
  have h1 := LinearMap.congr_fun hc 1
  change AdjoinRoot.root (X ^ p - C t) * 1 = c • 1 at h1
  rwa [mul_one, ← Algebra.algebraMap_eq_smul_one, eq_comm] at h1

/-- On `L ⊗[K] L` for `L = AdjoinRoot (X ^ p - C t)` with `∀ c : K, c ^ p ≠ t`, the difference
`mX.rTensor L - mX.lTensor L` of the two commuting one-sided multiplication operators is nonzero. -/
theorem adjoinRoot_rTensor_sub_lTensor_ne_zero (ht : ∀ c : K, c ^ p ≠ t) :
    (Algebra.lmul K (AdjoinRoot (X ^ p - C t)) (AdjoinRoot.root (X ^ p - C t))).rTensor
        (AdjoinRoot (X ^ p - C t)) -
      (Algebra.lmul K (AdjoinRoot (X ^ p - C t)) (AdjoinRoot.root (X ^ p - C t))).lTensor
        (AdjoinRoot (X ^ p - C t)) ≠ 0 := by
  set L := AdjoinRoot (X ^ p - C t)
  set mX : End K L := Algebra.lmul K L (AdjoinRoot.root (X ^ p - C t))
  intro hzero
  have : Fact (Irreducible (X ^ p - C t : K[X])) :=
    ⟨irreducible_X_pow_sub_C_of_prime Fact.out ht⟩
  obtain ⟨φ, hφ1⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := L))
  have h11 := LinearMap.congr_fun hzero (1 ⊗ₜ[K] 1)
  simp only [LinearMap.sub_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    LinearMap.zero_apply, sub_eq_zero] at h11
  have hproj := congr_arg ((TensorProduct.lid K L).toLinearMap ∘ₗ φ.rTensor L) h11
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, hφ1, one_smul] at hproj
  rw [show mX 1 = AdjoinRoot.root (X ^ p - C t) from mul_one _] at hproj
  set c : K := φ (AdjoinRoot.root (X ^ p - C t))
  refine adjoinRoot_lmul_root_ne_algebraMap p ht c (LinearMap.ext fun x ↦ ?_)
  change AdjoinRoot.root (X ^ p - C t) * x = c • x
  rw [← hproj, smul_mul_assoc, one_mul]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- On `End K L` for `L = AdjoinRoot (X ^ p - C t)` with `∀ c : K, c ^ p ≠ t`, the inner derivation
`LieAlgebra.ad K (End K L) mX` of multiplication by `AdjoinRoot.root (X ^ p - C t)` is nonzero. -/
theorem ad_adjoinRoot_lmul_root_ne_zero (ht : ∀ c : K, c ^ p ≠ t) :
    LieAlgebra.ad K (End K (AdjoinRoot (X ^ p - C t)))
      (Algebra.lmul K (AdjoinRoot (X ^ p - C t)) (AdjoinRoot.root (X ^ p - C t))) ≠ 0 := by
  intro had
  have : Fact (Irreducible (X ^ p - C t : K[X])) :=
    ⟨irreducible_X_pow_sub_C_of_prime Fact.out ht⟩
  rw [TauCeti.LieAlgebra.ad_eq_zero_iff_mem_center, Algebra.IsCentral.center_eq_bot,
    Algebra.mem_bot] at had
  obtain ⟨c, hc⟩ := had
  exact adjoinRoot_lmul_root_ne_algebraMap p ht c hc.symm

end PrimePowerIrreducible

private lemma adjoinRoot_lmul_root_pow {K : Type*} [Field K] (p : ℕ) (t : K) :
    (Algebra.lmul K (AdjoinRoot (X ^ p - C t)) (AdjoinRoot.root (X ^ p - C t))) ^ p =
      algebraMap K (End K (AdjoinRoot (X ^ p - C t))) t := by
  rw [← map_pow (Algebra.lmul K _), root_X_pow_sub_C_pow p t, ← AdjoinRoot.algebraMap_eq,
    AlgHom.commutes]

private lemma adjoinRoot_tensorSquare_pow {K : Type*} [Field K] (p : ℕ) (t : K) :
    (TensorProduct.map
      (Algebra.lmul K (AdjoinRoot (X ^ p - C t)) (AdjoinRoot.root (X ^ p - C t)))
      (Algebra.lmul K (AdjoinRoot (X ^ p - C t)) (AdjoinRoot.root (X ^ p - C t)))) ^ p =
      algebraMap K (End K (AdjoinRoot (X ^ p - C t) ⊗[K] AdjoinRoot (X ^ p - C t))) (t ^ 2) := by
  set L := AdjoinRoot (X ^ p - C t)
  set mX : End K L := Algebra.lmul K L (AdjoinRoot.root (X ^ p - C t))
  change (TensorProduct.map mX mX) ^ p = algebraMap K (End K (L ⊗[K] L)) (t ^ 2)
  have hmXp : mX ^ p = algebraMap K (End K L) t := adjoinRoot_lmul_root_pow p t
  have hprod : TensorProduct.map mX mX = mX.rTensor L * mX.lTensor L := by
    rw [mul_eq_comp, LinearMap.rTensor_comp_lTensor]
  have hr : (mX.rTensor L) ^ p = (mX ^ p).rTensor L := by
    rw [← rTensorAlgHom_apply, ← map_pow (rTensorAlgHom K L L), rTensorAlgHom_apply]
  have hl : (mX.lTensor L) ^ p = (mX ^ p).lTensor L := by
    rw [← lTensorAlgHom_apply, ← map_pow (lTensorAlgHom K L L), lTensorAlgHom_apply]
  rw [hprod, (commute_rTensor_lTensor mX mX).mul_pow, hr, hl, hmXp]
  refine TensorProduct.ext' fun x y ↦ ?_
  simp [Module.algebraMap_end_apply, sq, TensorProduct.smul_tmul]

section CharP

variable {K : Type*} [Field K] (p : ℕ) [CharP K p] [Fact p.Prime] {t : K}

/-- In characteristic `p`, on `L ⊗[K] L` for `L = AdjoinRoot (X ^ p - C t)`, the `p`-th power of
`mX.rTensor L - mX.lTensor L` vanishes. -/
theorem adjoinRoot_rTensor_sub_lTensor_pow_eq_zero (t : K) :
    ((Algebra.lmul K (AdjoinRoot (X ^ p - C t)) (AdjoinRoot.root (X ^ p - C t))).rTensor
        (AdjoinRoot (X ^ p - C t)) -
      (Algebra.lmul K (AdjoinRoot (X ^ p - C t)) (AdjoinRoot.root (X ^ p - C t))).lTensor
        (AdjoinRoot (X ^ p - C t))) ^ p = 0 := by
  set L := AdjoinRoot (X ^ p - C t)
  set mX : End K L := Algebra.lmul K L (AdjoinRoot.root (X ^ p - C t))
  cases subsingleton_or_nontrivial (End K (L ⊗[K] L))
  · exact Subsingleton.elim _ _
  have : CharP (End K (L ⊗[K] L)) p :=
    charP_of_injective_algebraMap (algebraMap K (End K (L ⊗[K] L))).injective p
  have hr : (mX.rTensor L) ^ p = (mX ^ p).rTensor L := by
    rw [← rTensorAlgHom_apply, ← map_pow, rTensorAlgHom_apply]
  have hl : (mX.lTensor L) ^ p = (mX ^ p).lTensor L := by
    rw [← lTensorAlgHom_apply, ← map_pow, lTensorAlgHom_apply]
  rw [sub_pow_char_of_commute p (commute_rTensor_lTensor mX mX), hr, hl,
    adjoinRoot_lmul_root_pow p t, sub_eq_zero]
  refine TensorProduct.ext' fun x y ↦ ?_
  simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  exact TensorProduct.smul_tmul t x y

/-- In characteristic `p`, `mX.rTensor L - mX.lTensor L` is nilpotent on `L ⊗[K] L`. -/
theorem isNilpotent_adjoinRoot_rTensor_sub_lTensor (t : K) :
    IsNilpotent ((Algebra.lmul K (AdjoinRoot (X ^ p - C t))
      (AdjoinRoot.root (X ^ p - C t))).rTensor (AdjoinRoot (X ^ p - C t)) -
      (Algebra.lmul K (AdjoinRoot (X ^ p - C t)) (AdjoinRoot.root (X ^ p - C t))).lTensor
        (AdjoinRoot (X ^ p - C t))) :=
  ⟨p, adjoinRoot_rTensor_sub_lTensor_pow_eq_zero p t⟩

/-- **Failure of difference semisimplicity over imperfect fields**: in characteristic `p` with
`∀ c : K, c ^ p ≠ t`, `mX.rTensor L` and `mX.lTensor L` commute and are semisimple on `L ⊗[K] L`,
yet their difference is not semisimple. -/
theorem not_isSemisimple_adjoinRoot_rTensor_sub_lTensor (ht : ∀ c : K, c ^ p ≠ t) :
    ¬ IsSemisimple ((Algebra.lmul K (AdjoinRoot (X ^ p - C t))
      (AdjoinRoot.root (X ^ p - C t))).rTensor (AdjoinRoot (X ^ p - C t)) -
      (Algebra.lmul K (AdjoinRoot (X ^ p - C t)) (AdjoinRoot.root (X ^ p - C t))).lTensor
        (AdjoinRoot (X ^ p - C t))) := fun hss ↦
  adjoinRoot_rTensor_sub_lTensor_ne_zero p ht
    (eq_zero_of_isNilpotent_isSemisimple (isNilpotent_adjoinRoot_rTensor_sub_lTensor p t) hss)

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- In characteristic `p`, the `p`-th power of the Lie adjoint action
`LieAlgebra.ad K (End K L) mX` on `End K L` (`L = AdjoinRoot (X ^ p - C t)`) vanishes. -/
theorem ad_adjoinRoot_lmul_root_pow_eq_zero (t : K) :
    (LieAlgebra.ad K (End K (AdjoinRoot (X ^ p - C t)))
      (Algebra.lmul K (AdjoinRoot (X ^ p - C t)) (AdjoinRoot.root (X ^ p - C t)))) ^ p = 0 := by
  set L := AdjoinRoot (X ^ p - C t)
  set mX : End K L := Algebra.lmul K L (AdjoinRoot.root (X ^ p - C t))
  cases subsingleton_or_nontrivial (End K L)
  · exact Subsingleton.elim _ _
  have : CharP (End K L) p := charP_of_injective_algebraMap (algebraMap K (End K L)).injective p
  have : ExpChar (End K L) p := ExpChar.prime Fact.out
  have h1 := TauCeti.LieAlgebra.ad_pow_expChar_pow (R := K) (A := End K L) p mX 1
  rw [pow_one] at h1
  rw [← h1, adjoinRoot_lmul_root_pow p t, TauCeti.LieAlgebra.ad_eq_zero_iff_mem_center]
  exact Subalgebra.algebraMap_mem _ t

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- In characteristic `p`, `LieAlgebra.ad K (End K L) mX` is nilpotent on `End K L` for
`L = AdjoinRoot (X ^ p - C t)`. -/
theorem isNilpotent_ad_adjoinRoot_lmul_root (t : K) :
    IsNilpotent (LieAlgebra.ad K (End K (AdjoinRoot (X ^ p - C t)))
      (Algebra.lmul K (AdjoinRoot (X ^ p - C t)) (AdjoinRoot.root (X ^ p - C t)))) :=
  ⟨p, ad_adjoinRoot_lmul_root_pow_eq_zero p t⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Failure of adjoint semisimplicity over imperfect fields**: in characteristic `p` with
`∀ c : K, c ^ p ≠ t`, `mX` on `L = AdjoinRoot (X ^ p - C t)` is semisimple over `K`, yet its Lie
adjoint operator `LieAlgebra.ad K (End K L) mX` on `End K L` is not semisimple. -/
theorem not_isSemisimple_ad_adjoinRoot_lmul_root (ht : ∀ c : K, c ^ p ≠ t) :
    ¬ (LieAlgebra.ad K (End K (AdjoinRoot (X ^ p - C t)))
      (Algebra.lmul K (AdjoinRoot (X ^ p - C t))
        (AdjoinRoot.root (X ^ p - C t)))).IsSemisimple := fun hss ↦
  ad_adjoinRoot_lmul_root_ne_zero p ht
    (eq_zero_of_isNilpotent_isSemisimple (isNilpotent_ad_adjoinRoot_lmul_root p t) hss)

end CharP

section PurelyInseparableScalarExtension

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- For any field extension `L / K` and `α ∈ L \ K`, the `L`-linear scalar extension
`(Algebra.lmul K L α).baseChange L` on `L ⊗[K] L` differs from scalar multiplication by `α`. -/
theorem lmul_baseChange_sub_algebraMap_ne_zero {α : L}
    (hα : α ∉ Set.range (algebraMap K L)) :
    (Algebra.lmul K L α).baseChange L - algebraMap L (End L (L ⊗[K] L)) α ≠ 0 := by
  intro hzero
  obtain ⟨φ, hφ1⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := L))
  have h11 := LinearMap.congr_fun hzero (1 ⊗ₜ[K] 1)
  simp only [LinearMap.sub_apply, LinearMap.baseChange_tmul, Module.algebraMap_end_apply,
    LinearMap.zero_apply, sub_eq_zero] at h11
  have hproj := congr_arg ((TensorProduct.lid K L).toLinearMap ∘ₗ φ.rTensor L) h11
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hproj
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, hφ1, one_smul,
    ← Algebra.algebraMap_eq_smul_one] at hproj
  change α * 1 = algebraMap K L (φ α) at hproj
  rw [mul_one] at hproj
  exact hα ⟨φ α, hproj.symm⟩

/-- In characteristic `p`, if `α ∈ L` satisfies `α ^ p = algebraMap K L t` (`t : K`), then
`((Algebra.lmul K L α).baseChange L - algebraMap L _ α) ^ p = 0` on `L ⊗[K] L`. -/
theorem lmul_baseChange_sub_algebraMap_pow_eq_zero (p : ℕ) [CharP K p] [Fact p.Prime]
    {α : L} {t : K} (hαp : α ^ p = algebraMap K L t) :
    ((Algebra.lmul K L α).baseChange L - algebraMap L (End L (L ⊗[K] L)) α) ^ p = 0 := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  cases subsingleton_or_nontrivial (End L (L ⊗[K] L))
  · exact Subsingleton.elim _ _
  have : CharP (End L (L ⊗[K] L)) p :=
    charP_of_injective_algebraMap (algebraMap L (End L (L ⊗[K] L))).injective p
  have hc : Commute ((Algebra.lmul K L α).baseChange L) (algebraMap L (End L (L ⊗[K] L)) α) :=
    Algebra.commute_algebraMap_right α _
  have hmX : (Algebra.lmul K L α) ^ p = algebraMap K (End K L) t := by
    rw [← map_pow, hαp, AlgHom.commutes]
  rw [sub_pow_char_of_commute p hc, ← LinearMap.baseChange_pow, hmX, ← map_pow, hαp, sub_eq_zero]
  refine LinearMap.restrictScalars_injective K (TensorProduct.ext' fun x y ↦ ?_)
  simp only [LinearMap.restrictScalars_apply, LinearMap.baseChange_tmul,
    Module.algebraMap_end_apply]
  rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul L t (x ⊗ₜ[K] y)]

/-- **Failure of semisimplicity under purely inseparable scalar extension**: in characteristic `p`,
if `α ∈ L \ K` satisfies `α ^ p = algebraMap K L t`, then `(Algebra.lmul K L α).baseChange L` is
not semisimple over `L`. -/
theorem not_isSemisimple_lmul_baseChange (p : ℕ) [CharP K p] [Fact p.Prime]
    {α : L} {t : K} (hα : α ∉ Set.range (algebraMap K L)) (hαp : α ^ p = algebraMap K L t) :
    ¬ IsSemisimple ((Algebra.lmul K L α).baseChange L) := by
  rw [← isSemisimple_sub_algebraMap_iff (μ := α)]
  intro hss
  exact lmul_baseChange_sub_algebraMap_ne_zero hα
    (eq_zero_of_isNilpotent_isSemisimple ⟨p, lmul_baseChange_sub_algebraMap_pow_eq_zero p hαp⟩ hss)

/-- For a power basis `pb : PowerBasis K L` of degree `pb.dim = p` in characteristic `p` with
`pb.gen ^ p = algebraMap K L t`, the `L`-linear scalar extension
`(Algebra.lmul K L pb.gen).baseChange L` on `L ⊗[K] L` has minimal polynomial `(X - C pb.gen) ^ p`
over `L`. -/
theorem minpoly_powerBasis_gen_baseChange_charP (p : ℕ) [CharP K p] [Fact p.Prime]
    (pb : PowerBasis K L) (hdim : pb.dim = p) {t : K} (hgp : pb.gen ^ p = algebraMap K L t) :
    minpoly L ((Algebra.lmul K L pb.gen).baseChange L) = (X - C pb.gen) ^ p := by
  set F : End L (L ⊗[K] L) := (Algebra.lmul K L pb.gen).baseChange L
  have hmonic : ((X - C pb.gen : L[X]) ^ p).Monic := (Polynomial.monic_X_sub_C pb.gen).pow p
  have haeval : aeval F ((X - C pb.gen) ^ p) = 0 := by
    rw [map_pow, map_sub, aeval_X, aeval_C]
    exact lmul_baseChange_sub_algebraMap_pow_eq_zero p hgp
  symm
  refine minpoly.unique L F hmonic haeval fun Q hQm hQ ↦ ?_
  by_contra! hlt
  have hlt_nat : Q.natDegree < ((X - C pb.gen : L[X]) ^ p).natDegree :=
    Polynomial.natDegree_lt_natDegree hQm.ne_zero hlt
  have hlt' : Q.natDegree < pb.dim := by
    rwa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, ← hdim] at hlt_nat
  have hpow : ∀ j : ℕ, (F ^ j) ((1 : L) ⊗ₜ[K] (1 : L)) = (1 : L) ⊗ₜ[K] (pb.gen ^ j) := fun j ↦ by
    induction j with
    | zero =>
      rw [pow_zero, pow_zero]
      rfl
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      simp [F, pow_succ']
  have h0 : ∑ i : Fin pb.dim, Q.coeff (i : ℕ) • ((1 : L) ⊗ₜ[K] pb.basis i) = 0 := by
    have h1 := LinearMap.congr_fun hQ ((1 : L) ⊗ₜ[K] (1 : L))
    rw [Polynomial.as_sum_range' Q pb.dim hlt', map_sum, LinearMap.sum_apply,
      LinearMap.zero_apply] at h1
    rw [← Fin.sum_univ_eq_sum_range
      (fun j ↦ ((aeval F) ((monomial j) (Q.coeff j))) ((1 : L) ⊗ₜ[K] (1 : L))) pb.dim] at h1
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
    rw [PowerBasis.basis_eq_pow, aeval_monomial, mul_apply_eq_comp,
      Module.algebraMap_end_apply, hpow]
  have hcoeff : ∀ j : ℕ, Q.coeff j = 0 := fun j ↦ by
    by_cases hj : j < pb.dim
    · let i : Fin pb.dim := ⟨j, hj⟩
      have hcoord := congr_arg ((TensorProduct.rid K L).toLinearMap ∘ₗ (pb.basis.coord i).lTensor L)
        h0
      rw [map_sum, map_zero] at hcoord
      rw [Finset.sum_eq_single i] at hcoord
      · have hself : (pb.basis.coord i) (pb.basis i) = 1 := by
          rw [Module.Basis.coord_apply, Module.Basis.repr_self]
          simp
        rw [LinearMap.comp_apply, TensorProduct.smul_tmul', LinearMap.lTensor_tmul, hself,
          LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul, smul_eq_mul, mul_one] at hcoord
        exact hcoord
      · intro b _ hbi
        have hne : (pb.basis.coord i) (pb.basis b) = 0 := by
          rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hbi.symm]
        rw [LinearMap.comp_apply, TensorProduct.smul_tmul', LinearMap.lTensor_tmul, hne,
          TensorProduct.tmul_zero, map_zero]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt' (le_of_not_gt hj))
  exact hQm.ne_zero (AddMonoidAlgebra.ext (Finsupp.ext hcoeff))

end PurelyInseparableScalarExtension

section ImperfectTensorSquare

variable {K : Type*} [Field K]

/-- For an odd prime `p ≠ 2` and `∀ c : K, c ^ p ≠ t`, the multiplicative tensor square
`TensorProduct.map mX mX` on `L ⊗[K] L` (`L = AdjoinRoot (X ^ p - C t)`) is semisimple over `K`. -/
theorem isSemisimple_adjoinRoot_tensorSquare_of_ne_two (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) {t : K} (ht : ∀ c : K, c ^ p ≠ t) :
    IsSemisimple (TensorProduct.map
      (Algebra.lmul K (AdjoinRoot (X ^ p - C t)) (AdjoinRoot.root (X ^ p - C t)))
      (Algebra.lmul K (AdjoinRoot (X ^ p - C t)) (AdjoinRoot.root (X ^ p - C t)))) := by
  have ht0 : t ≠ 0 := fun h ↦ ht 0 (by rw [h, zero_pow (Fact.out : p.Prime).ne_zero])
  obtain ⟨m, hm⟩ : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have ht2 : ∀ c : K, c ^ p ≠ t ^ 2 := by
    intro c hc
    refine ht (t * (c ^ m)⁻¹) ?_
    rw [mul_pow, inv_pow, ← pow_mul, mul_comm m p, pow_mul, hc, ← pow_mul, hm]
    have hcancel : (t ^ (2 * m)) * (t ^ (2 * m))⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero _ ht0)
    calc
      t ^ (2 * m + 1) * (t ^ (2 * m))⁻¹ = t * ((t ^ (2 * m)) * (t ^ (2 * m))⁻¹) := by
        rw [pow_succ', mul_assoc]
      _ = t := by rw [hcancel, mul_one]
  refine isSemisimple_of_squarefree_aeval_eq_zero
    (irreducible_X_pow_sub_C_of_prime Fact.out ht2).squarefree ?_
  rw [map_sub, aeval_X_pow, aeval_C, adjoinRoot_tensorSquare_pow p t, sub_self]

/-- In characteristic `2` with `∀ c : K, c ^ 2 ≠ t`, the multiplicative tensor square
`TensorProduct.map mX mX` on `L ⊗[K] L` (`L = AdjoinRoot (X ^ 2 - C t)`) fails to be semisimple
over `K`. -/
theorem not_isSemisimple_adjoinRoot_tensorSquare_two [CharP K 2] {t : K}
    (ht : ∀ c : K, c ^ 2 ≠ t) :
    ¬ IsSemisimple (TensorProduct.map
      (Algebra.lmul K (AdjoinRoot (X ^ 2 - C t)) (AdjoinRoot.root (X ^ 2 - C t)))
      (Algebra.lmul K (AdjoinRoot (X ^ 2 - C t)) (AdjoinRoot.root (X ^ 2 - C t)))) := by
  set L := AdjoinRoot (X ^ 2 - C t)
  set mX : End K L := Algebra.lmul K L (AdjoinRoot.root (X ^ 2 - C t))
  set T : End K (L ⊗[K] L) := TensorProduct.map mX mX
  rw [← isSemisimple_sub_algebraMap_iff (μ := t)]
  intro hss
  have hirr : Irreducible (X ^ 2 - C t : K[X]) := irreducible_X_pow_sub_C_of_prime Fact.out ht
  let hfact : Fact (Irreducible (X ^ 2 - C t : K[X])) := ⟨hirr⟩
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have hdim : pb.dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim]
    exact Polynomial.natDegree_X_pow_sub_C (n := 2) (a := t)
  have hnontriv : Nontrivial (End K (L ⊗[K] L)) := by
    have : Nontrivial (L ⊗[K] L) :=
      not_subsingleton_iff_nontrivial.mp fun _ ↦
        adjoinRoot_rTensor_sub_lTensor_ne_zero 2 ht (Subsingleton.elim _ _)
    infer_instance
  have : CharP (End K (L ⊗[K] L)) 2 :=
    charP_of_injective_algebraMap (algebraMap K (End K (L ⊗[K] L))).injective 2
  have hpow0 : (T - algebraMap K (End K (L ⊗[K] L)) t) ^ 2 = 0 := by
    rw [sub_pow_char_of_commute 2 (Algebra.commute_algebraMap_right t T),
      adjoinRoot_tensorSquare_pow 2 t, ← map_pow, sub_self]
  have hzero := eq_zero_of_isNilpotent_isSemisimple ⟨2, hpow0⟩ hss
  have h11 := LinearMap.congr_fun hzero ((1 : L) ⊗ₜ[K] (1 : L))
  let i1 : Fin pb.dim := ⟨1, by omega⟩
  let i0 : Fin pb.dim := ⟨0, by omega⟩
  have hb0 : pb.basis i0 = 1 := by simp [i0, PowerBasis.basis_eq_pow]
  have hb1 : pb.basis i1 = AdjoinRoot.root (X ^ 2 - C t) := by
    simp [i1, pb, PowerBasis.basis_eq_pow]
  have hc0 : (pb.basis.coord i1) 1 = 0 := by
    rw [← hb0, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (by simp [i0, i1] : i1 ≠ i0)]
  have hc1 : (pb.basis.coord i1) (AdjoinRoot.root (X ^ 2 - C t)) = 1 := by
    rw [← hb1, Module.Basis.coord_apply, Module.Basis.repr_self]
    simp
  have hproj := congr_arg ((TensorProduct.lid K L).toLinearMap ∘ₗ (pb.basis.coord i1).rTensor L) h11
  have hm1 : mX 1 = AdjoinRoot.root (X ^ 2 - C t) := mul_one _
  simp only [T, LinearMap.sub_apply, TensorProduct.map_tmul, hm1, Module.algebraMap_end_apply,
    LinearMap.zero_apply, map_sub, map_smul, map_zero, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.rTensor_tmul, hc1, hc0, TensorProduct.zero_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, one_smul, smul_zero, sub_zero] at hproj
  have hroot0 : AdjoinRoot.root (X ^ 2 - C t) ≠ 0 := fun hr ↦ by
    have hp := root_X_pow_sub_C_pow 2 t
    rw [hr, zero_pow two_ne_zero, ← AdjoinRoot.algebraMap_eq] at hp
    have ht_zero : t = 0 := (algebraMap K L).injective (by simpa using hp.symm)
    exact ht 0 (by rw [ht_zero, zero_pow two_ne_zero])
  exact hroot0 hproj

/-- In any prime characteristic `p` with `∀ c : K, c ^ p ≠ t`, left multiplication by
`AdjoinRoot.root (X ^ p - C t)` defines a semisimple automorphism `g ∈ GL_K(L)` whose
contragredient `gDual ∈ GL_K(Dual K L)` is also semisimple, yet their tensor product in
`GL_K(L ⊗[K] Dual K L)` is nontrivial unipotent (`≠ 1`) and not semisimple over `K`. -/
theorem exists_contragredient_tensorProduct_unipotent_not_isSemisimple
    (p : ℕ) [CharP K p] [Fact p.Prime] {t : K} (ht : ∀ c : K, c ^ p ≠ t) :
    ∃ g : LinearMap.GeneralLinearGroup K (AdjoinRoot (X ^ p - C t)),
      LinearMap.GeneralLinearGroup.IsSemisimple g ∧
      LinearMap.GeneralLinearGroup.IsSemisimple
        (LinearMap.GeneralLinearGroup.ofLinearEquiv g.toLinearEquiv.symm.dualMap) ∧
      LinearMap.GeneralLinearGroup.IsUnipotent
        (LinearMap.GeneralLinearGroup.tensorProduct g
          (LinearMap.GeneralLinearGroup.ofLinearEquiv g.toLinearEquiv.symm.dualMap)) ∧
      LinearMap.GeneralLinearGroup.tensorProduct g
        (LinearMap.GeneralLinearGroup.ofLinearEquiv g.toLinearEquiv.symm.dualMap) ≠ 1 ∧
      ¬ LinearMap.GeneralLinearGroup.IsSemisimple
        (LinearMap.GeneralLinearGroup.tensorProduct g
          (LinearMap.GeneralLinearGroup.ofLinearEquiv g.toLinearEquiv.symm.dualMap)) := by
  set L := AdjoinRoot (X ^ p - C t)
  set mX : End K L := Algebra.lmul K L (AdjoinRoot.root (X ^ p - C t))
  have hirr : Irreducible (X ^ p - C t : K[X]) := irreducible_X_pow_sub_C_of_prime Fact.out ht
  let hfact : Fact (Irreducible (X ^ p - C t : K[X])) := ⟨hirr⟩
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have hfinL : FiniteDimensional K L := pb.finite
  have hdim : pb.dim = p := by
    rw [AdjoinRoot.powerBasis_dim]
    exact Polynomial.natDegree_X_pow_sub_C (n := p) (a := t)
  have ht0 : t ≠ 0 := fun h ↦ ht 0 (by rw [h, zero_pow (Fact.out : p.Prime).ne_zero])
  have hmXp : mX ^ p = algebraMap K (End K L) t := adjoinRoot_lmul_root_pow p t
  let invX : End K L := t⁻¹ • mX ^ (p - 1)
  have hp1 : 1 + (p - 1) = p := Nat.add_sub_of_le (Fact.out : p.Prime).pos
  have hmul1 : mX * invX = 1 := by
    dsimp [invX]
    calc
      mX * (t⁻¹ • mX ^ (p - 1)) = t⁻¹ • (mX ^ 1 * mX ^ (p - 1)) := by rw [mul_smul_comm, pow_one]
      _ = t⁻¹ • mX ^ p := by rw [← pow_add, hp1]
      _ = 1 := by
        rw [hmXp, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  have hmul2 : invX * mX = 1 := by
    dsimp [invX]
    calc
      (t⁻¹ • mX ^ (p - 1)) * mX = t⁻¹ • (mX ^ (p - 1) * mX ^ 1) := by rw [smul_mul_assoc, pow_one]
      _ = t⁻¹ • mX ^ p := by rw [← pow_add, add_comm, hp1]
      _ = 1 := by
        rw [hmXp, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  let g : LinearMap.GeneralLinearGroup K L := ⟨mX, invX, hmul1, hmul2⟩
  let gDual := LinearMap.GeneralLinearGroup.ofLinearEquiv g.toLinearEquiv.symm.dualMap
  let G := LinearMap.GeneralLinearGroup.tensorProduct g gDual
  have hg_ss : LinearMap.GeneralLinearGroup.IsSemisimple g :=
    (LinearMap.GeneralLinearGroup.isSemisimple_def g).mpr (isSemisimple_adjoinRoot_lmul_root p ht)
  have hgDual_ss : LinearMap.GeneralLinearGroup.IsSemisimple gDual :=
    (PaperLib.LinearMap.GeneralLinearGroup.isSemisimple_ofLinearEquiv_symm_dualMap_iff g).mpr hg_ss
  have htp_pow : ∀ k : ℕ, G ^ k = LinearMap.GeneralLinearGroup.tensorProduct (g ^ k) (gDual ^ k) :=
    fun k ↦ by
      induction k with
      | zero => simp [G, LinearMap.GeneralLinearGroup.tensorProduct_one]
      | succ k ih =>
        rw [pow_succ, pow_succ, pow_succ, ih, LinearMap.GeneralLinearGroup.tensorProduct_mul]
  have hgDual_inv :
      gDual = (LinearMap.GeneralLinearGroup.ofLinearEquiv g.toLinearEquiv.dualMap)⁻¹ := by
    ext; rfl
  have hgDual_pow_coe :
      ((gDual ^ p : LinearMap.GeneralLinearGroup K (Dual K L)) : End K (Dual K L)) = t⁻¹ • 1 := by
    have h1 : ((LinearMap.GeneralLinearGroup.ofLinearEquiv g.toLinearEquiv.dualMap ^ p :
        LinearMap.GeneralLinearGroup K (Dual K L)) : End K (Dual K L)) = t • 1 := by
      rw [Units.val_pow_eq_pow_val, LinearMap.GeneralLinearGroup.val_ofLinearEquiv]
      change mX.dualMap ^ p = t • 1
      rw [← LinearMap.dualMap_pow, hmXp, Module.algebraMap_end_eq_smul_id]
      ext φ x; simp
    have hmul : gDual ^ p *
        (LinearMap.GeneralLinearGroup.ofLinearEquiv g.toLinearEquiv.dualMap ^ p) = 1 := by
      rw [hgDual_inv, inv_pow, inv_mul_cancel]
    have hval := congrArg Units.val hmul
    rw [Units.val_mul, h1, Units.val_one, mul_smul_comm, mul_one] at hval
    calc
      ((gDual ^ p : _) : End K (Dual K L)) =
          t⁻¹ • (t • ((gDual ^ p : _) : End K (Dual K L))) := by
        rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
      _ = t⁻¹ • 1 := by rw [hval]
  have hGp_coe : ((G ^ p : _) : End K (L ⊗[K] Dual K L)) = 1 := by
    rw [htp_pow p, LinearMap.GeneralLinearGroup.coe_tensorProduct,
      Units.val_pow_eq_pow_val, show (g : End K L) = mX from rfl, hmXp, hgDual_pow_coe]
    refine TensorProduct.ext' fun x φ ↦ ?_
    simp [Module.algebraMap_end_apply, TensorProduct.smul_tmul, smul_smul, inv_mul_cancel₀ ht0]
  have hG_ne : G ≠ 1 := by
    intro hG1
    have hp2 : 2 ≤ pb.dim := by rw [hdim]; exact (Fact.out : p.Prime).two_le
    let i0 : Fin pb.dim := ⟨0, by omega⟩
    let i1 : Fin pb.dim := ⟨1, by omega⟩
    have hb0 : pb.basis i0 = 1 := by simp [i0, PowerBasis.basis_eq_pow]
    have hb1 : pb.basis i1 = AdjoinRoot.root (X ^ p - C t) := by
      simp [i1, pb, PowerBasis.basis_eq_pow]
    have hc00 : (pb.basis.coord i0) 1 = 1 := by
      rw [← hb0, Module.Basis.coord_apply, Module.Basis.repr_self]; simp
    have hc10 : (pb.basis.coord i1) 1 = 0 := by
      rw [← hb0, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (by simp [i0, i1] : i1 ≠ i0)]
    have hc11 : (pb.basis.coord i1) (AdjoinRoot.root (X ^ p - C t)) = 1 := by
      rw [← hb1, Module.Basis.coord_apply, Module.Basis.repr_self]; simp
    have happ := LinearMap.congr_fun (congrArg Units.val hG1)
      ((1 : L) ⊗ₜ[K] pb.basis.coord i0)
    have hproj := congr_arg ((TensorProduct.lid K (Dual K L)).toLinearMap ∘ₗ
      (pb.basis.coord i1).rTensor (Dual K L)) happ
    have hm1 : (g : End K L) 1 = AdjoinRoot.root (X ^ p - C t) := mul_one _
    simp only [G, LinearMap.GeneralLinearGroup.coe_tensorProduct, Units.val_one,
      TensorProduct.map_tmul, hm1, one_apply_eq_self, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.rTensor_tmul, hc11, hc10, TensorProduct.zero_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, one_smul, map_zero] at hproj
    have hcoord0 : pb.basis.coord i0 = 0 := by
      have hunit := congrArg
        (((gDual⁻¹ : LinearMap.GeneralLinearGroup K (Dual K L)) : End K (Dual K L))) hproj
      rw [map_zero, ← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_apply_eq_self] at hunit
      exact hunit
    have : (1 : K) = 0 := by rw [← hc00, hcoord0, LinearMap.zero_apply]
    exact one_ne_zero this
  have hG_uni : LinearMap.GeneralLinearGroup.IsUnipotent G := by
    rw [LinearMap.GeneralLinearGroup.isUnipotent_def]
    refine ⟨p, ?_⟩
    have hnontriv : Nontrivial (End K (L ⊗[K] Dual K L)) :=
      ⟨(G : End K _), 1, fun h ↦ hG_ne (Units.ext h)⟩
    have : CharP (End K (L ⊗[K] Dual K L)) p :=
      charP_of_injective_algebraMap (algebraMap K (End K (L ⊗[K] Dual K L))).injective p
    rw [sub_pow_char_of_commute p (Commute.one_right (G : End K (L ⊗[K] Dual K L))), one_pow,
      ← Units.val_pow_eq_pow_val, hGp_coe, sub_self]
  have hG_not_ss : ¬ LinearMap.GeneralLinearGroup.IsSemisimple G := by
    rw [LinearMap.GeneralLinearGroup.isSemisimple_def]
    intro hss
    have hss' : IsSemisimple ((G : End K (L ⊗[K] Dual K L)) -
        algebraMap K (End K (L ⊗[K] Dual K L)) 1) :=
      isSemisimple_sub_algebraMap_iff.mpr hss
    rw [map_one] at hss'
    have h0 := eq_zero_of_isNilpotent_isSemisimple
      ((LinearMap.GeneralLinearGroup.isUnipotent_def G).mp hG_uni) hss'
    exact hG_ne (Units.ext (sub_eq_zero.mp h0))
  exact ⟨g, hg_ss, hgDual_ss, hG_uni, hG_ne, hG_not_ss⟩

end ImperfectTensorSquare

/-- Unconditional sharpness witness for `[PerfectField K]` in
`Module.End.IsSemisimple.sub_of_commute` and `Module.End.IsSemisimple.add_of_commute` over
`K = RatFunc (ZMod 2)` on `L ⊗[K] L` with `L = AdjoinRoot (X ^ 2 - C RatFunc.X)`. -/
theorem exists_commute_isSemisimple_sub_not_isSemisimple_ratFunc_zmod_two :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (RatFunc (ZMod 2)) V)
      (_ : FiniteDimensional (RatFunc (ZMod 2)) V) (_ : Nontrivial V),
      ∃ f g : End (RatFunc (ZMod 2)) V,
        Commute f g ∧ f.IsSemisimple ∧ g.IsSemisimple ∧
          f - g ≠ 0 ∧ (f - g) ^ 2 = 0 ∧ ¬ (f - g).IsSemisimple := by
  have : CharP (RatFunc (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2
  have ht : ∀ c : RatFunc (ZMod 2), c ^ 2 ≠ RatFunc.X := RatFunc.pow_ne_X one_lt_two
  let pX : (RatFunc (ZMod 2))[X] := X ^ 2 - C (RatFunc.X : RatFunc (ZMod 2))
  have hirr : Fact (Irreducible pX) := ⟨irreducible_X_pow_sub_C_of_prime Fact.out ht⟩
  have : FiniteDimensional (RatFunc (ZMod 2)) (AdjoinRoot pX) :=
    (AdjoinRoot.powerBasis hirr.out.ne_zero).finite
  have hmX := isSemisimple_adjoinRoot_lmul_root 2 ht
  have hne := adjoinRoot_rTensor_sub_lTensor_ne_zero 2 ht
  have hnontriv : Nontrivial (AdjoinRoot pX ⊗[RatFunc (ZMod 2)] AdjoinRoot pX) :=
    not_subsingleton_iff_nontrivial.mp fun _ ↦ hne (Subsingleton.elim _ _)
  exact ⟨AdjoinRoot pX ⊗[RatFunc (ZMod 2)] AdjoinRoot pX, inferInstance, inferInstance,
    inferInstance, hnontriv, _, _, commute_rTensor_lTensor _ _, hmX.rTensor, hmX.lTensor,
    hne, adjoinRoot_rTensor_sub_lTensor_pow_eq_zero 2 RatFunc.X,
    not_isSemisimple_adjoinRoot_rTensor_sub_lTensor 2 ht⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Unconditional sharpness witness for `[PerfectField K]` in
`LieAlgebra.ad_isSemisimple_of_isSemisimple` over `K = RatFunc (ZMod 2)` on
`L = AdjoinRoot (X ^ 2 - C RatFunc.X)`. -/
theorem exists_isSemisimple_ad_not_isSemisimple_ratFunc_zmod_two :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (RatFunc (ZMod 2)) V)
      (_ : FiniteDimensional (RatFunc (ZMod 2)) V) (_ : Nontrivial V),
      ∃ s : End (RatFunc (ZMod 2)) V,
        s.IsSemisimple ∧
          LieAlgebra.ad (RatFunc (ZMod 2)) (End (RatFunc (ZMod 2)) V) s ≠ 0 ∧
          (LieAlgebra.ad (RatFunc (ZMod 2)) (End (RatFunc (ZMod 2)) V) s) ^ 2 = 0 ∧
          ¬ (LieAlgebra.ad (RatFunc (ZMod 2)) (End (RatFunc (ZMod 2)) V) s).IsSemisimple := by
  have : CharP (RatFunc (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2
  have ht : ∀ c : RatFunc (ZMod 2), c ^ 2 ≠ RatFunc.X := RatFunc.pow_ne_X one_lt_two
  let pX : (RatFunc (ZMod 2))[X] := X ^ 2 - C (RatFunc.X : RatFunc (ZMod 2))
  have hirr : Fact (Irreducible pX) := ⟨irreducible_X_pow_sub_C_of_prime Fact.out ht⟩
  have hfinL : FiniteDimensional (RatFunc (ZMod 2)) (AdjoinRoot pX) :=
    (AdjoinRoot.powerBasis hirr.out.ne_zero).finite
  exact ⟨AdjoinRoot pX, inferInstance, inferInstance, hfinL, inferInstance, _,
    isSemisimple_adjoinRoot_lmul_root 2 ht,
    ad_adjoinRoot_lmul_root_ne_zero 2 ht, ad_adjoinRoot_lmul_root_pow_eq_zero 2 RatFunc.X,
    not_isSemisimple_ad_adjoinRoot_lmul_root 2 ht⟩

/-- Unconditional sharpness witness for `[PerfectField K]` under scalar extension: over
`K = RatFunc (ZMod 2)`, `L = AdjoinRoot (X ^ 2 - C RatFunc.X)` is a finite field extension of `K`
and `mX` on `L` is semisimple over `K`, yet its scalar extension `mX.baseChange L` on `L ⊗[K] L`
is not semisimple over `L`. -/
theorem exists_isSemisimple_baseChange_not_isSemisimple_ratFunc_zmod_two :
    ∃ (L : Type) (_ : Field L) (_ : Algebra (RatFunc (ZMod 2)) L)
      (_ : FiniteDimensional (RatFunc (ZMod 2)) L),
      ∃ s : End (RatFunc (ZMod 2)) L,
        s.IsSemisimple ∧ ¬ IsSemisimple (s.baseChange L) := by
  have : CharP (RatFunc (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2
  have ht : ∀ c : RatFunc (ZMod 2), c ^ 2 ≠ RatFunc.X := RatFunc.pow_ne_X one_lt_two
  let pX : (RatFunc (ZMod 2))[X] := X ^ 2 - C (RatFunc.X : RatFunc (ZMod 2))
  let hirr : Fact (Irreducible pX) := ⟨irreducible_X_pow_sub_C_of_prime Fact.out ht⟩
  let fL : Field (AdjoinRoot pX) := AdjoinRoot.instField
  have hfinL : FiniteDimensional (RatFunc (ZMod 2)) (AdjoinRoot pX) :=
    (AdjoinRoot.powerBasis hirr.out.ne_zero).finite
  have hrootp : AdjoinRoot.root pX ^ 2 =
      algebraMap (RatFunc (ZMod 2)) (AdjoinRoot pX) RatFunc.X := by
    rw [AdjoinRoot.algebraMap_eq]
    exact root_X_pow_sub_C_pow 2 RatFunc.X
  exact ⟨AdjoinRoot pX, fL, inferInstance, hfinL,
    Algebra.lmul (RatFunc (ZMod 2)) (AdjoinRoot pX) (AdjoinRoot.root pX),
    isSemisimple_adjoinRoot_lmul_root 2 ht,
    not_isSemisimple_lmul_baseChange 2 (adjoinRoot_root_notMem_range_algebraMap 2 ht) hrootp⟩

end Module.End
