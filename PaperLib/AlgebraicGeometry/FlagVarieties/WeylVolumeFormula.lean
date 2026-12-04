module

public import PaperLib.LinearAlgebra.RootSystem.WeightLattice
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Dimension
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.RankTwo

/-!
# Weyl Volume Polynomial, Alternating Factorization, and Regular-Representation Invariants

Coordinate polynomial algebra `MvPolynomial b.support K` of a finite reduced crystallographic root
system `P`, centered on the `ρ`-normalized coroot forms `F_i(x) = ⟨x, α_i^∨⟩ / ⟨ρ, α_i^∨⟩` and
the Weyl volume / dimension polynomial `weylDimPoly = ∏_{i ∈ Φ_+} F_i`.

## Main declarations

* `RootPairing.Base.linearPullback`, `RootPairing.Base.weylPolyEquiv`: contravariant linear
  pullback and left `P.weylGroup` action on `MvPolynomial b.support R`.
* `RootPairing.Base.corootPoly`, `RootPairing.Base.corootProd`,
  `RootPairing.Base.corootLinearForm`, `RootPairing.Base.weylDimPoly`: coroot forms, Weyl volume
  polynomial, homogeneity, evaluation at `ρ` / `λ + ρ`, bridge to
  `TauCeti.sum_coeff_mul_prod_coroot'_weylVector_eq`, and `W`-alternation.
* `RootPairing.Base.weylDimPoly_dvd_of_simple_antiInvariant`,
  `RootPairing.Base.weylDimPoly_dvd_of_vanish_corootHyperplanes`,
  `RootPairing.Base.eq_C_eval_one_mul_weylDimPoly_of_simple_antiInvariant`,
  `RootPairing.Base.eq_C_eval_one_mul_weylDimPoly_of_eval_reflection_neg`,
  `RootPairing.Base.eq_C_eval_one_mul_weylDimPoly_of_vanish_corootHyperplanes`: UFD factorization
  and uniqueness of `W`-alternating and coroot-hyperplane-vanishing polynomials in degree `≤ |Φ_+|`.
* `RootPairing.Base.shiftByNegRho`,
  `RootPairing.Base.homogeneousComponent_shiftByNegRho_of_totalDegree_le`,
  `RootPairing.Base.degree_one_of_weylDimPoly_eq_nat_mul_antiInvariant`,
  `RootPairing.Base.degree_one_of_weylDimPoly_eq_nat_mul_leadingPart`: `ρ`-shift equivalence and
  the integrality / degree-one criterion.
* `Representation.regularSum`, `Representation.invariants_leftRegular_eq_span`,
  `Representation.finrank_invariants_of_intertwining_leftRegular`,
  `Representation.eq_zero_of_mem_invariants_of_notMem_of_intertwining_leftRegular`,
  `RootPairing.Base.eq_zero_of_simple_invariant_of_intertwining_leftRegular`: regular-representation
  invariants and vanishing in proper submodules, plus `A₂` and `S₃` witnesses.
-/

public section

open Module MvPolynomial

namespace RootPairing

namespace Base

/-! ### Coordinate Pullback and Weyl Action on Polynomials -/

section LinearPullback

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [P.IsRootSystem] (b : P.Base)

/-- Contravariant pullback of a coordinate polynomial along a linear map `T : M →ₗ[R] M`. -/
noncomputable def linearPullback (T : M →ₗ[R] M) :
    MvPolynomial b.support R →ₐ[R] MvPolynomial b.support R :=
  MvPolynomial.aeval fun j ↦
    ∑ k : b.support,
      MvPolynomial.C (b.fundamentalWeightBasis.repr (T (b.fundamentalWeightBasis k)) j) *
        MvPolynomial.X k

/-- Unfolds `RootPairing.Base.linearPullback`. -/
lemma linearPullback_def (T : M →ₗ[R] M) :
    b.linearPullback T = MvPolynomial.aeval fun j ↦
      ∑ k : b.support,
        MvPolynomial.C (b.fundamentalWeightBasis.repr (T (b.fundamentalWeightBasis k)) j) *
          MvPolynomial.X k := (rfl)

/-- Evaluates `RootPairing.Base.linearPullback` on a coordinate variable `X j`. -/
@[simp, grind =]
theorem linearPullback_X (T : M →ₗ[R] M) (j : b.support) :
    b.linearPullback T (MvPolynomial.X j) =
      ∑ k : b.support,
        MvPolynomial.C (b.fundamentalWeightBasis.repr (T (b.fundamentalWeightBasis k)) j) *
          MvPolynomial.X k := by
  rw [linearPullback_def, MvPolynomial.aeval_X]

/-- Evaluating `b.linearPullback T f` at `repr x` equals evaluating `f` at `repr (T x)`. -/
@[simp, grind =]
theorem eval_linearPullback (T : M →ₗ[R] M) (f : MvPolynomial b.support R) (x : M) :
    MvPolynomial.eval (b.fundamentalWeightBasis.repr x) (b.linearPullback T f) =
      MvPolynomial.eval (b.fundamentalWeightBasis.repr (T x)) f := by
  have hcoord : ∀ j : b.support,
      MvPolynomial.eval (b.fundamentalWeightBasis.repr x)
          (b.linearPullback T (MvPolynomial.X j)) =
        b.fundamentalWeightBasis.repr (T x) j := fun j ↦ by
    rw [linearPullback_X, map_sum]
    have hsum :
        ∑ k : b.support, b.fundamentalWeightBasis.repr (T (b.fundamentalWeightBasis k)) j *
          b.fundamentalWeightBasis.repr x k =
        b.fundamentalWeightBasis.repr
          (T (∑ k : b.support,
            b.fundamentalWeightBasis.repr x k • b.fundamentalWeightBasis k)) j := by
      rw [map_sum, map_sum, Finset.sum_apply']
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rw [b.fundamentalWeightBasis.sum_repr x] at hsum
    simpa [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] using hsum
  induction f using MvPolynomial.induction_on with
  | C r => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, hcoord j, MvPolynomial.eval_X]

/-- Pullback along the identity linear map is the identity algebra homomorphism. -/
@[simp]
theorem linearPullback_id :
    b.linearPullback LinearMap.id = AlgHom.id R (MvPolynomial b.support R) := by
  classical
  refine MvPolynomial.algHom_ext fun j ↦ ?_
  rw [AlgHom.id_apply, linearPullback_X, Finset.sum_eq_single j]
  · simp [Basis.repr_self]
  · intro k _ hkj; simp [Basis.repr_self, hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Pullback along linear endomorphisms is contravariantly functorial. -/
theorem linearPullback_comp (S T : M →ₗ[R] M) :
    b.linearPullback (S.comp T) = (b.linearPullback T).comp (b.linearPullback S) := by
  refine MvPolynomial.algHom_ext fun j ↦ ?_
  rw [AlgHom.comp_apply, linearPullback_X, linearPullback_X, map_sum]
  have hterm : ∀ m : b.support,
      b.linearPullback T
        (MvPolynomial.C (b.fundamentalWeightBasis.repr (S (b.fundamentalWeightBasis m)) j) *
          MvPolynomial.X m) =
      ∑ k : b.support,
        MvPolynomial.C (b.fundamentalWeightBasis.repr (S (b.fundamentalWeightBasis m)) j *
          b.fundamentalWeightBasis.repr (T (b.fundamentalWeightBasis k)) m) *
          MvPolynomial.X k := fun m ↦ by
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      linearPullback_X, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← map_mul]
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum]; congr 2
  conv_lhs => rw [LinearMap.comp_apply, ← b.fundamentalWeightBasis.sum_repr (T _)]
  rw [map_sum, map_sum, Finset.sum_apply']
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- Pullback along a linear endomorphism preserves homogeneous polynomials of every degree `d`. -/
theorem isHomogeneous_linearPullback {d : ℕ} (T : M →ₗ[R] M) {f : MvPolynomial b.support R}
    (hf : f.IsHomogeneous d) : (b.linearPullback T f).IsHomogeneous d := by
  have hX : ∀ j : b.support, (b.linearPullback T (MvPolynomial.X j)).IsHomogeneous 1 := fun j ↦ by
    rw [linearPullback_X]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦
      MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.isHomogeneous_X R k) _
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hdeg : ∑ j ∈ m.support, m j = d := by
    change m.degree = d; rw [Finsupp.degree_eq_weight_one]
    exact hf (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  rw [Finsupp.prod, map_prod]
  have hprod := MvPolynomial.IsHomogeneous.prod m.support
    (fun j ↦ (b.linearPullback T (MvPolynomial.X j)) ^ m j) (fun j ↦ m j) fun j _ ↦ by
      simpa using (hX j).pow (m j)
  rw [hdeg] at hprod; simpa [map_pow] using hprod

/-- Pullback along a linear endomorphism does not increase total degree. -/
theorem totalDegree_linearPullback_le (T : M →ₗ[R] M) (f : MvPolynomial b.support R) :
    (b.linearPullback T f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
  rw [map_sum]
  exact MvPolynomial.totalDegree_finsetSum_le fun d hd ↦
    (b.isHomogeneous_linearPullback T
      (MvPolynomial.homogeneousComponent_isHomogeneous d f)).totalDegree_le.trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))

/-- Left action of `P.weylGroup` on coordinate polynomials `MvPolynomial b.support R` by
`R`-algebra automorphisms, defined via contravariant pullback along `w⁻¹`. -/
noncomputable def weylPolyEquiv :
    P.weylGroup →* (MvPolynomial b.support R ≃ₐ[R] MvPolynomial b.support R) where
  toFun w :=
    AlgEquiv.ofAlgHom
      (b.linearPullback ((w⁻¹ : P.weylGroup) : P.Aut).weightEquiv.toLinearMap)
      (b.linearPullback ((w : P.weylGroup) : P.Aut).weightEquiv.toLinearMap)
      (by
        rw [← linearPullback_comp]
        convert b.linearPullback_id; ext x; change w • (w⁻¹ • x) = x; simp)
      (by
        rw [← linearPullback_comp]
        convert b.linearPullback_id; ext x; change w⁻¹ • (w • x) = x; simp)
  map_one' := AlgEquiv.ext fun f ↦ by
    have hid : (((1⁻¹ : P.weylGroup) : P.Aut).weightEquiv.toLinearMap) = LinearMap.id := by
      ext x; change (1 : P.weylGroup)⁻¹ • x = x; simp
    change b.linearPullback _ f = f; rw [hid, linearPullback_id, AlgHom.id_apply]
  map_mul' v w := AlgEquiv.ext fun f ↦ by
    have hcomp : (((v * w)⁻¹ : P.weylGroup) : P.Aut).weightEquiv.toLinearMap =
        (((w⁻¹ : P.weylGroup) : P.Aut).weightEquiv.toLinearMap).comp
          (((v⁻¹ : P.weylGroup) : P.Aut).weightEquiv.toLinearMap) := by
      ext x; change (v * w)⁻¹ • x = w⁻¹ • (v⁻¹ • x); rw [mul_inv_rev, mul_smul]
    change b.linearPullback _ f = b.linearPullback _ (b.linearPullback _ f)
    rw [hcomp, linearPullback_comp, AlgHom.comp_apply]

/-- Unfolds the underlying algebra homomorphism of `RootPairing.Base.weylPolyEquiv`. -/
lemma weylPolyEquiv_def (w : P.weylGroup) :
    (b.weylPolyEquiv w : MvPolynomial b.support R →ₐ[R] MvPolynomial b.support R) =
      b.linearPullback (((w⁻¹ : P.weylGroup) : P.Aut).weightEquiv.toLinearMap) := (rfl)

/-- Applying `b.weylPolyEquiv w` agrees with `b.linearPullback` along `w⁻¹`. -/
@[grind =]
theorem weylPolyEquiv_apply (w : P.weylGroup) (f : MvPolynomial b.support R) :
    b.weylPolyEquiv w f =
      b.linearPullback (((w⁻¹ : P.weylGroup) : P.Aut).weightEquiv.toLinearMap) f := (rfl)

/-- The inverse of `b.weylPolyEquiv w` is `b.weylPolyEquiv w⁻¹`. -/
@[simp, grind =]
theorem weylPolyEquiv_symm (w : P.weylGroup) : (b.weylPolyEquiv w).symm = b.weylPolyEquiv w⁻¹ :=
  AlgEquiv.ext fun _ ↦ by
    change b.linearPullback _ _ = b.linearPullback _ _; simp only [inv_inv]

/-- Evaluating `b.weylPolyEquiv w f` at `repr x` equals evaluating `f` at `repr (w⁻¹ • x)`. -/
@[simp, grind =]
theorem eval_weylPolyEquiv (w : P.weylGroup) (f : MvPolynomial b.support R) (x : M) :
    MvPolynomial.eval (b.fundamentalWeightBasis.repr x) (b.weylPolyEquiv w f) =
      MvPolynomial.eval (b.fundamentalWeightBasis.repr (w⁻¹ • x)) f := by
  rw [weylPolyEquiv_apply, eval_linearPullback]; rfl

/-- Evaluating the action of a reflection `s_i` on `f` at `x` yields `f(P.reflection i x)`. -/
@[grind =]
theorem eval_weylPolyEquiv_ofIdx (i : ι) (f : MvPolynomial b.support R) (x : M) :
    MvPolynomial.eval (b.fundamentalWeightBasis.repr x)
        (b.weylPolyEquiv (RootPairing.weylGroup.ofIdx P i) f) =
      MvPolynomial.eval (b.fundamentalWeightBasis.repr (P.reflection i x)) f := by
  rw [eval_weylPolyEquiv, RootPairing.weylGroup.ofIdx_inv_eq, RootPairing.weylGroup.ofIdx_smul]; rfl

/-- The Weyl group action preserves homogeneous polynomials of every degree `d`. -/
theorem isHomogeneous_weylPolyEquiv {d : ℕ} (w : P.weylGroup) {f : MvPolynomial b.support R}
    (hf : f.IsHomogeneous d) : (b.weylPolyEquiv w f).IsHomogeneous d :=
  b.isHomogeneous_linearPullback _ hf

/-- The Weyl group action preserves total degree. -/
@[simp]
theorem totalDegree_weylPolyEquiv (w : P.weylGroup) (f : MvPolynomial b.support R) :
    (b.weylPolyEquiv w f).totalDegree = f.totalDegree := by
  refine le_antisymm (b.totalDegree_linearPullback_le _ f) ?_
  have h := b.totalDegree_linearPullback_le (((w : P.weylGroup) : P.Aut).weightEquiv.toLinearMap)
    (b.weylPolyEquiv w f)
  have hmul : b.weylPolyEquiv w⁻¹ (b.weylPolyEquiv w f) = f := by
    rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]
  rw [weylPolyEquiv_apply, inv_inv] at hmul; rwa [hmul] at h

/-! ### Unnormalized Coroot Linear Forms and Divided-Difference Divisibility -/

/-- The unnormalized coroot linear form `x ↦ ⟨x, α_i^∨⟩` in fundamental-weight coordinates. -/
noncomputable def corootPoly (i : ι) : MvPolynomial b.support R :=
  ∑ j : b.support, MvPolynomial.C (P.coroot' i (b.fundamentalWeightBasis j)) * MvPolynomial.X j

/-- Unfolds `RootPairing.Base.corootPoly`. -/
lemma corootPoly_def (i : ι) :
    b.corootPoly i =
      ∑ j : b.support,
        MvPolynomial.C (P.coroot' i (b.fundamentalWeightBasis j)) * MvPolynomial.X j := (rfl)

/-- Evaluating `b.corootPoly i` at `repr x` yields `⟨x, α_i^∨⟩`. -/
@[simp, grind =]
theorem eval_corootPoly (i : ι) (x : M) :
    MvPolynomial.eval (b.fundamentalWeightBasis.repr x) (b.corootPoly i) = P.coroot' i x := by
  rw [corootPoly_def, map_sum]
  conv_rhs => rw [← b.fundamentalWeightBasis.sum_repr x, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

/-- Every coroot linear form `b.corootPoly i` is homogeneous of degree `1`. -/
theorem isHomogeneous_corootPoly (i : ι) : (b.corootPoly i).IsHomogeneous 1 := by
  rw [corootPoly_def]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
    MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.isHomogeneous_X R j) _

/-- The Weyl group permutes the coroot linear forms according to `P.weylGroupToPerm`. -/
@[simp, grind =]
theorem weylPolyEquiv_corootPoly (w : P.weylGroup) (i : ι) :
    b.weylPolyEquiv w (b.corootPoly i) = b.corootPoly (P.weylGroupToPerm w i) := by
  rw [corootPoly_def, corootPoly_def, map_sum]
  have hterm : ∀ j : b.support,
      b.weylPolyEquiv w
        (MvPolynomial.C (P.coroot' i (b.fundamentalWeightBasis j)) * MvPolynomial.X j) =
      ∑ k : b.support,
        MvPolynomial.C (P.coroot' i (b.fundamentalWeightBasis j) *
          b.fundamentalWeightBasis.repr (w⁻¹ • b.fundamentalWeightBasis k) j) *
          MvPolynomial.X k := fun j ↦ by
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq,
      weylPolyEquiv_apply, linearPullback_X, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← map_mul]; rfl
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum]; congr 2
  have hact := P.coroot'_weylGroupToPerm_smul w i (w⁻¹ • b.fundamentalWeightBasis k)
  rw [smul_inv_smul] at hact; rw [hact]
  conv_rhs => rw [← b.fundamentalWeightBasis.sum_repr (w⁻¹ • b.fundamentalWeightBasis k), map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [LinearMap.map_smul, smul_eq_mul, mul_comm]

/-- Reflecting a root in itself negates its coroot linear form. -/
@[simp]
theorem corootPoly_reflectionPerm_self (i : ι) :
    b.corootPoly (P.reflectionPerm i i) = -b.corootPoly i := by
  rw [corootPoly_def, corootPoly_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [P.coroot'_reflectionPerm_self, LinearMap.neg_apply, map_neg, neg_mul]

/-- The reflection `s_i` displaces `X j` by `⟨α_i, α_j^∨⟩ · b.corootPoly i`. -/
theorem X_sub_weylPolyEquiv_ofIdx (i : ι) (j : b.support) :
    MvPolynomial.X j - b.weylPolyEquiv (RootPairing.weylGroup.ofIdx P i) (MvPolynomial.X j) =
      MvPolynomial.C (P.coroot' j (P.root i)) * b.corootPoly i := by
  classical
  rw [weylPolyEquiv_apply, linearPullback_X, corootPoly_def, Finset.mul_sum]
  have hterm : ∀ k : b.support,
      b.fundamentalWeightBasis.repr
          ((((RootPairing.weylGroup.ofIdx P i)⁻¹ : P.weylGroup) : P.Aut).weightEquiv.toLinearMap
            (b.fundamentalWeightBasis k)) j =
        (if k = j then (1 : R) else 0) -
          P.coroot' i (b.fundamentalWeightBasis k) * P.coroot' j (P.root i) := fun k ↦ by
    have href :
        ((((RootPairing.weylGroup.ofIdx P i)⁻¹ : P.weylGroup) : P.Aut).weightEquiv.toLinearMap
          (b.fundamentalWeightBasis k)) = P.reflection i (b.fundamentalWeightBasis k) := by
      change (RootPairing.weylGroup.ofIdx P i)⁻¹ • b.fundamentalWeightBasis k = _
      rw [RootPairing.weylGroup.ofIdx_inv_eq, RootPairing.weylGroup.ofIdx_smul]; rfl
    rw [href, P.reflection_apply, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
      smul_eq_mul, Basis.repr_self, Finsupp.single_apply, b.fundamentalWeightBasis_repr]
  simp_rw [hterm, map_sub, sub_mul, Finset.sum_sub_distrib]
  have hfirst :
      ∑ k : b.support, MvPolynomial.C (if k = j then (1 : R) else 0) * MvPolynomial.X k =
        MvPolynomial.X j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hfirst, sub_sub_cancel]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← mul_assoc, ← map_mul, mul_comm (P.coroot' j (P.root i))]

/-- **Reflection divided-difference divisibility**: `b.corootPoly i` divides `p - s_i(p)`. -/
theorem corootPoly_dvd_sub_weylPolyEquiv_ofIdx (i : ι) (p : MvPolynomial b.support R) :
    b.corootPoly i ∣ p - b.weylPolyEquiv (RootPairing.weylGroup.ofIdx P i) p := by
  set φ := b.weylPolyEquiv (RootPairing.weylGroup.ofIdx P i)
  induction p using MvPolynomial.induction_on with
  | C r => rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, sub_self]; exact dvd_zero _
  | add p q hp hq => rw [map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p j hp =>
    have hsplit : p * MvPolynomial.X j - φ (p * MvPolynomial.X j) =
        (p - φ p) * MvPolynomial.X j + φ p * (MvPolynomial.X j - φ (MvPolynomial.X j)) := by
      rw [map_mul]; ring
    rw [hsplit]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    rw [b.X_sub_weylPolyEquiv_ofIdx i j]; exact dvd_mul_left _ _

/-- Evaluating `b.corootPoly i` at `(1, …, 1)` (the coordinates of `ρ`) yields `b.flip.height i`. -/
@[simp, grind =]
theorem eval_one_corootPoly [CharZero R] (i : ι) :
    MvPolynomial.eval (fun _ : b.support ↦ (1 : R)) (b.corootPoly i) =
      (b.flip.height i : R) := by
  have hpair : ∀ k : ι,
      P.toLinearMap (∑ j : b.support, b.fundamentalWeightBasis j) (P.flip.root k) =
        P.coroot' k (∑ j : b.support, b.fundamentalWeightBasis j) := fun k ↦ by
    rw [RootPairing.flip_root, LinearMap.flip_apply]
  have hsimple : ∀ k ∈ b.flip.support,
      P.toLinearMap (∑ j : b.support, b.fundamentalWeightBasis j) (P.flip.root k) = 1 := by
    classical
    intro k hk; rw [RootPairing.Base.flip_support] at hk; rw [hpair, map_sum]
    have hsum : ∑ j : b.support, P.coroot' k (b.fundamentalWeightBasis j) =
        ∑ j : b.support, if j = ⟨k, hk⟩ then (1 : R) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        simpa [LinearMap.flip_apply] using b.toLinearMap_fundamentalWeightBasis_coroot j ⟨k, hk⟩
    rw [hsum, Finset.sum_ite_eq']; simp
  have hheight := TauCeti.apply_root_eq_height_zsmul P.flip b.flip
    (P.toLinearMap (∑ j : b.support, b.fundamentalWeightBasis j)).toAddMonoidHom hsimple i
  rw [LinearMap.toAddMonoidHom_coe, zsmul_eq_mul, mul_one, hpair] at hheight
  rw [corootPoly_def, map_sum, ← hheight, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

end LinearPullback

/-! ### Coroot Product, Normalized Forms, and the Weyl Volume Polynomial -/

section CorootProd

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [Finite ι] [CharZero R] [P.IsRootSystem] (b : P.Base)

/-- The unnormalized product `∏_{i ∈ Φ_+} ⟨x, α_i^∨⟩` of all positive coroot linear forms. -/
noncomputable def corootProd : MvPolynomial b.support R :=
  ∏ i ∈ TauCeti.posRootsFinset P b, b.corootPoly i

/-- Unfolds `RootPairing.Base.corootProd`. -/
lemma corootProd_def :
    b.corootProd = ∏ i ∈ TauCeti.posRootsFinset P b, b.corootPoly i := (rfl)

/-- `b.corootProd` is homogeneous of degree `|Φ_+|`. -/
theorem isHomogeneous_corootProd :
    b.corootProd.IsHomogeneous (TauCeti.posRootsFinset P b).card := by
  rw [corootProd_def]
  simpa using MvPolynomial.IsHomogeneous.prod (TauCeti.posRootsFinset P b)
    (fun i ↦ b.corootPoly i) (fun _ ↦ 1) (fun i _ ↦ b.isHomogeneous_corootPoly i)

/-- Evaluating `b.corootProd` at `repr x` yields `∏_{i ∈ Φ_+} ⟨x, α_i^∨⟩`. -/
@[simp, grind =]
theorem eval_corootProd (x : M) :
    MvPolynomial.eval (b.fundamentalWeightBasis.repr x) b.corootProd =
      ∏ i ∈ TauCeti.posRootsFinset P b, P.coroot' i x := by
  rw [corootProd_def, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ b.eval_corootPoly i x

section Reduced

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- A polynomial transforms by `TauCeti.weylSign` under `P.weylGroup` iff every simple reflection
negates it. -/
theorem weylPolyEquiv_eq_weylSign_smul_iff (f : MvPolynomial b.support R) :
    (∀ w : P.weylGroup, b.weylPolyEquiv w f = (TauCeti.weylSign P b w : ℤ) • f) ↔
      ∀ j ∈ b.support, b.weylPolyEquiv (RootPairing.weylGroup.ofIdx P j) f = -f := by
  refine ⟨fun h j _ ↦ by simpa [TauCeti.weylSign_ofIdx] using h (RootPairing.weylGroup.ofIdx P j),
    fun h w ↦ ?_⟩
  have hw : w ∈ Subgroup.closure (Set.range fun j : b.support ↦
      RootPairing.weylGroup.ofIdx P (j : ι)) := by
    rw [← TauCeti.weylGroup_eq_closure_simple P b]; exact Subgroup.mem_top w
  induction hw using Subgroup.closure_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; rw [h j j.2, TauCeti.weylSign_ofIdx]; simp
  | one => simp
  | mul x y _ _ hx hy =>
    rw [map_mul, AlgEquiv.mul_apply, hy, map_zsmul, hx, map_mul, Units.val_mul, ← mul_zsmul,
      mul_comm]
  | inv x _ hx =>
    have hinv : (TauCeti.weylSign P b x : ℤ) • b.weylPolyEquiv x⁻¹ f = f := by
      rw [← map_zsmul, ← hx, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        AlgEquiv.one_apply]
    rcases Int.units_eq_one_or (TauCeti.weylSign P b x) with h' | h'
    · rw [map_inv (TauCeti.weylSign P b), h', inv_one]; simpa [h'] using hinv
    · rw [map_inv (TauCeti.weylSign P b), h', inv_neg, inv_one]
      simpa [h', neg_eq_iff_eq_neg] using hinv

/-- Every simple reflection negates `b.corootProd`. -/
theorem weylPolyEquiv_ofIdx_corootProd {j : ι} (hj : j ∈ b.support) :
    b.weylPolyEquiv (RootPairing.weylGroup.ofIdx P j) b.corootProd = -b.corootProd := by
  classical
  have hjmem : j ∈ TauCeti.posRootsFinset P b :=
    (TauCeti.mem_posRootsFinset P b j).mpr (TauCeti.support_subset_posRoots P b hj)
  rw [corootProd_def, map_prod, ← Finset.mul_prod_erase _ _ hjmem,
    ← Finset.mul_prod_erase _ _ hjmem, weylPolyEquiv_corootPoly,
    P.weylGroupToPerm_ofIdx_apply, corootPoly_reflectionPerm_self, neg_mul]
  congr 2
  refine Finset.prod_equiv (P.reflectionPerm j)
    (fun k ↦ (TauCeti.reflectionPerm_mem_posRootsFinset_erase_iff P b hj k).symm)
    fun k _ ↦ by rw [weylPolyEquiv_corootPoly, P.weylGroupToPerm_ofIdx_apply]

/-- `b.corootProd` is `W`-alternating under `P.weylGroup`. -/
theorem weylPolyEquiv_corootProd (w : P.weylGroup) :
    b.weylPolyEquiv w b.corootProd = (TauCeti.weylSign P b w : ℤ) • b.corootProd :=
  (b.weylPolyEquiv_eq_weylSign_smul_iff b.corootProd).mpr
    (fun _ hj ↦ b.weylPolyEquiv_ofIdx_corootProd hj) w

end Reduced

end CorootProd

section WeylDimPolyDefs

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [P.IsRootSystem] (b : P.Base)

/-- The `ρ`-normalized coroot linear form `F_i(x) = ⟨x, α_i^∨⟩ / ht(α_i^∨)`. -/
noncomputable def corootLinearForm (i : ι) : MvPolynomial b.support K :=
  MvPolynomial.C ((b.flip.height i : K)⁻¹) * b.corootPoly i

/-- Unfolds `RootPairing.Base.corootLinearForm`. -/
lemma corootLinearForm_def (i : ι) :
    b.corootLinearForm i = MvPolynomial.C ((b.flip.height i : K)⁻¹) * b.corootPoly i := (rfl)

/-- Every normalized coroot linear form is homogeneous of degree `1`. -/
theorem isHomogeneous_corootLinearForm (i : ι) : (b.corootLinearForm i).IsHomogeneous 1 :=
  (b.isHomogeneous_corootPoly i).C_mul _

/-- Evaluating `b.corootLinearForm i` at `repr x` yields `⟨x, α_i^∨⟩ / ht(α_i^∨)`. -/
@[simp, grind =]
theorem eval_corootLinearForm (i : ι) (x : M) :
    MvPolynomial.eval (b.fundamentalWeightBasis.repr x) (b.corootLinearForm i) =
      P.coroot' i x / (b.flip.height i : K) := by
  rw [corootLinearForm_def, map_mul, MvPolynomial.eval_C, b.eval_corootPoly, div_eq_inv_mul]

/-- The **Weyl volume / shifted Euler polynomial** `∏_{i ∈ Φ_+} F_i` in fundamental-weight
coordinates. -/
noncomputable def weylDimPoly [Finite ι] : MvPolynomial b.support K :=
  ∏ i ∈ TauCeti.posRootsFinset P b, b.corootLinearForm i

/-- Unfolds `RootPairing.Base.weylDimPoly`. -/
lemma weylDimPoly_def [Finite ι] :
    b.weylDimPoly = ∏ i ∈ TauCeti.posRootsFinset P b, b.corootLinearForm i := (rfl)

/-- `b.weylDimPoly` is a scalar multiple of the unnormalized coroot product `b.corootProd`. -/
theorem weylDimPoly_eq_C_mul_corootProd [Finite ι] :
    b.weylDimPoly =
      MvPolynomial.C ((∏ i ∈ TauCeti.posRootsFinset P b, (b.flip.height i : K))⁻¹) *
        b.corootProd := by
  rw [weylDimPoly_def, corootProd_def]
  simp_rw [corootLinearForm_def]
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib]

/-- `b.weylDimPoly` is homogeneous of degree `|Φ_+|`. -/
theorem isHomogeneous_weylDimPoly [Finite ι] :
    b.weylDimPoly.IsHomogeneous (TauCeti.posRootsFinset P b).card := by
  rw [weylDimPoly_eq_C_mul_corootProd]; exact b.isHomogeneous_corootProd.C_mul _

/-- Evaluating `b.weylDimPoly` at `repr x` yields
`(∏_{i ∈ Φ_+} ⟨x, α_i^∨⟩) / (∏_{i ∈ Φ_+} ht(α_i^∨))`. -/
theorem eval_weylDimPoly [Finite ι] (x : M) :
    MvPolynomial.eval (b.fundamentalWeightBasis.repr x) b.weylDimPoly =
      (∏ i ∈ TauCeti.posRootsFinset P b, P.coroot' i x) /
        (∏ i ∈ TauCeti.posRootsFinset P b, (b.flip.height i : K)) := by
  rw [weylDimPoly_def, map_prod, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ b.eval_corootLinearForm i x

/-- Over a characteristic-zero field, reflection anti-invariance of `f` as a polynomial is
equivalent to pointwise anti-invariance `f(s_i(x)) = -f(x)` on `M`. -/
theorem weylPolyEquiv_ofIdx_eq_neg_iff_eval (f : MvPolynomial b.support K) (i : ι) :
    b.weylPolyEquiv (RootPairing.weylGroup.ofIdx P i) f = -f ↔
      ∀ x : M,
        MvPolynomial.eval (b.fundamentalWeightBasis.repr (P.reflection i x)) f =
          -MvPolynomial.eval (b.fundamentalWeightBasis.repr x) f := by
  refine ⟨fun h x ↦ by
    simpa [b.eval_weylPolyEquiv_ofIdx] using
      congrArg (MvPolynomial.eval (b.fundamentalWeightBasis.repr x)) h,
    fun h ↦ MvPolynomial.funext fun v ↦ ?_⟩
  set x := b.fundamentalWeightBasis.repr.symm (Finsupp.equivFunOnFinite.symm v)
  have hv : (b.fundamentalWeightBasis.repr x : b.support → K) = v := by ext j; simp [x]
  rw [← hv, b.eval_weylPolyEquiv_ofIdx, map_neg]; exact h x

private lemma weylDimPoly_dvd_of_corootProd_dvd [Finite ι] {f : MvPolynomial b.support K}
    (h : b.corootProd ∣ f) : b.weylDimPoly ∣ f := by
  obtain ⟨q, hq⟩ := h
  set c : K := ∏ i ∈ TauCeti.posRootsFinset P b, (b.flip.height i : K)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ by exact_mod_cast b.flip.height_ne_zero i
  refine ⟨MvPolynomial.C c * q, ?_⟩
  rw [weylDimPoly_eq_C_mul_corootProd, hq]
  have h1 : MvPolynomial.C c⁻¹ * b.corootProd * (MvPolynomial.C c * q) =
      MvPolynomial.C (c⁻¹ * c) * (b.corootProd * q) := by rw [map_mul]; ring
  rw [h1, inv_mul_cancel₀ hc, map_one, one_mul]

/-- Every normalized coroot linear form evaluates to `1` at `ρ` (the coordinate vector
`(1, …, 1)`). -/
@[simp, grind =]
theorem eval_one_corootLinearForm (i : ι) :
    MvPolynomial.eval (fun _ : b.support ↦ (1 : K)) (b.corootLinearForm i) = 1 := by
  have hne : (b.flip.height i : K) ≠ 0 := by exact_mod_cast b.flip.height_ne_zero i
  rw [corootLinearForm_def, map_mul, MvPolynomial.eval_C, b.eval_one_corootPoly,
    inv_mul_cancel₀ hne]

/-- Every normalized coroot linear form is nonzero. -/
theorem corootLinearForm_ne_zero (i : ι) : b.corootLinearForm i ≠ 0 := fun h ↦ by
  have h1 := congrArg (MvPolynomial.eval (fun _ : b.support ↦ (1 : K))) h; simp at h1

/-- `b.weylDimPoly` evaluates to `1` at `ρ` (the coordinate vector `(1, …, 1)`). -/
@[simp, grind =]
theorem eval_one_weylDimPoly [Finite ι] :
    MvPolynomial.eval (fun _ : b.support ↦ (1 : K)) b.weylDimPoly = 1 := by
  rw [weylDimPoly_def, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ b.eval_one_corootLinearForm i

/-- `b.weylDimPoly` is nonzero. -/
theorem weylDimPoly_ne_zero [Finite ι] : b.weylDimPoly ≠ 0 := fun h ↦ by
  have h1 := congrArg (MvPolynomial.eval (fun _ : b.support ↦ (1 : K))) h; simp at h1

/-- The total degree of `b.weylDimPoly` equals the number of positive roots `|Φ_+|`. -/
@[simp]
theorem totalDegree_weylDimPoly [Finite ι] :
    b.weylDimPoly.totalDegree = (TauCeti.posRootsFinset P b).card :=
  b.isHomogeneous_weylDimPoly.totalDegree b.weylDimPoly_ne_zero

/-- Every coroot linear form `b.corootPoly i` is prime in `MvPolynomial b.support K`. -/
theorem prime_corootPoly (i : ι) : Prime (b.corootPoly i) := by
  have hne : b.corootPoly i ≠ 0 := fun h ↦ by
    have h1 := congrArg (MvPolynomial.eval (fun _ : b.support ↦ (1 : K))) h
    rw [b.eval_one_corootPoly, map_zero] at h1
    exact (by exact_mod_cast b.flip.height_ne_zero i : (b.flip.height i : K) ≠ 0) h1
  have hirr : Irreducible (b.corootPoly i) := by
    refine MvPolynomial.irreducible_of_totalDegree_eq_one
      ((b.isHomogeneous_corootPoly i).totalDegree hne) fun c hc ↦ ?_
    by_contra hnu
    have hc0 : c = 0 := by simpa [isUnit_iff_ne_zero] using hnu
    subst hc0; exact hne (MvPolynomial.ext _ _ fun d ↦ by simpa using hc d)
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

end WeylDimPolyDefs

section WeylDimPoly

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι] [P.IsRootSystem]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Evaluating `b.corootLinearForm i` at `repr x` equals `⟨x, α_i^∨⟩ / ⟨ρ, α_i^∨⟩`. -/
theorem eval_corootLinearForm_eq_div_weylVector [Invertible (2 : K)] (i : ι) (x : M) :
    MvPolynomial.eval (b.fundamentalWeightBasis.repr x) (b.corootLinearForm i) =
      P.coroot' i x / P.coroot' i (TauCeti.weylVector P b) := by
  rw [b.eval_corootLinearForm, TauCeti.coroot'_weylVector_eq_height_flip]

/-- Evaluating `b.weylDimPoly` at `repr (λ + ρ)` yields the Weyl dimension ratio
`(∏_{i ∈ Φ_+} ⟨λ + ρ, α_i^∨⟩) / (∏_{i ∈ Φ_+} ⟨ρ, α_i^∨⟩)`. -/
theorem eval_weylDimPoly_add_weylVector [Invertible (2 : K)] (lam : M) :
    MvPolynomial.eval (b.fundamentalWeightBasis.repr (lam + TauCeti.weylVector P b))
        b.weylDimPoly =
      (∏ i ∈ TauCeti.posRootsFinset P b, P.coroot' i (lam + TauCeti.weylVector P b)) /
        (∏ i ∈ TauCeti.posRootsFinset P b, P.coroot' i (TauCeti.weylVector P b)) := by
  rw [b.eval_weylDimPoly]; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ (TauCeti.coroot'_weylVector_eq_height_flip P b i).symm

/-- Bridge to `TauCeti.sum_coeff_mul_prod_coroot'_weylVector_eq`: if `f · Δ = N(λ)` and
`g · Δ = N(0)`, then `∑ f = (∑ g) · weylDimPoly(λ + ρ)`. -/
theorem sum_coeff_eq_mul_eval_weylDimPoly [Invertible (2 : K)] [Fintype P.weylGroup]
    (B : P.InvariantForm) {f g : AddMonoidAlgebra ℤ M} {lam : M}
    (hf : f * TauCeti.weylDenominator P b = TauCeti.weylNumerator P b lam)
    (hg : g * TauCeti.weylDenominator P b = TauCeti.weylNumerator P b 0) :
    ((f.coeff.sum fun _ n ↦ n : ℤ) : K) =
      ((g.coeff.sum fun _ n ↦ n : ℤ) : K) *
        MvPolynomial.eval (b.fundamentalWeightBasis.repr (lam + TauCeti.weylVector P b))
          b.weylDimPoly := by
  have hden : ∏ i ∈ TauCeti.posRootsFinset P b, P.coroot' i (TauCeti.weylVector P b) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ TauCeti.coroot'_weylVector_ne_zero P b i
  rw [b.eval_weylDimPoly_add_weylVector, mul_div_assoc', eq_div_iff hden]
  exact TauCeti.sum_coeff_mul_prod_coroot'_weylVector_eq P b B hf hg

/-- Every simple reflection negates `b.weylDimPoly`. -/
theorem weylPolyEquiv_ofIdx_weylDimPoly {j : ι} (hj : j ∈ b.support) :
    b.weylPolyEquiv (RootPairing.weylGroup.ofIdx P j) b.weylDimPoly = -b.weylDimPoly := by
  rw [weylDimPoly_eq_C_mul_corootProd, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
    MvPolynomial.algebraMap_eq, b.weylPolyEquiv_ofIdx_corootProd hj, mul_neg]

/-- `b.weylDimPoly` is `W`-alternating under `P.weylGroup`. -/
theorem weylPolyEquiv_weylDimPoly (w : P.weylGroup) :
    b.weylPolyEquiv w b.weylDimPoly = (TauCeti.weylSign P b w : ℤ) • b.weylDimPoly := by
  rw [weylDimPoly_eq_C_mul_corootProd, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
    MvPolynomial.algebraMap_eq, b.weylPolyEquiv_corootProd w, mul_smul_comm]

/-! ### Alternating Polynomial Factorization and Uniqueness -/

omit [P.IsCrystallographic] in
/-- Distinct positive roots define non-associated coroot linear forms in
`MvPolynomial b.support K`. -/
theorem not_associated_corootPoly {i j : ι} (hi : i ∈ TauCeti.posRootsFinset P b)
    (hj : j ∈ TauCeti.posRootsFinset P b) (hij : i ≠ j) :
    ¬ Associated (b.corootPoly i) (b.corootPoly j) := by
  rintro ⟨u, hu⟩
  obtain ⟨c, hc⟩ : ∃ c : K, (u : MvPolynomial b.support K) = MvPolynomial.C c :=
    ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2⟩
  have hcor : P.coroot j = c • P.coroot i := by
    have hpair : ∀ x : M, P.toLinearMap x (P.coroot j) = P.toLinearMap x (c • P.coroot i) :=
      fun x ↦ by
        have hx := congrArg (MvPolynomial.eval (b.fundamentalWeightBasis.repr x)) hu
        rw [map_mul, hc, MvPolynomial.eval_C, b.eval_corootPoly, b.eval_corootPoly] at hx
        simpa [LinearMap.flip_apply, map_smul, smul_eq_mul, mul_comm] using hx.symm
    exact P.flip.toPerfPair.injective (LinearMap.ext hpair)
  have hdep : ¬ LinearIndependent K ![P.flip.root i, P.flip.root j] := fun hli ↦ by
    have hlin := Fintype.linearIndependent_iff.mp hli ![c, -1] (by
      simp [Fin.sum_univ_two, RootPairing.flip_root, hcor])
    have h1 := hlin 1; simp at h1
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := P.flip) i j hdep with heq | hneg
  · exact hij (P.coroot.injective heq)
  · have hji : j = P.reflectionPerm i i := P.coroot.injective (by
      rw [P.coroot_reflectionPerm, P.coreflection_apply_self]
      have hneg' : P.coroot i = -P.coroot j := hneg
      rw [hneg', neg_neg])
    exact TauCeti.reflectionPerm_self_notMem_posRoots P b
      ((TauCeti.mem_posRootsFinset P b i).mp hi)
      (hji ▸ (TauCeti.mem_posRootsFinset P b j).mp hj)

private lemma prod_dvd_of_prime_of_not_associated {α R' : Type*} [CommRing R'] [IsDomain R']
    {s : Finset α} {g : α → R'} {f : R'} (hprime : ∀ i ∈ s, Prime (g i))
    (hassoc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Associated (g i) (g j)) (hdvd : ∀ i ∈ s, g i ∣ f) :
    (∏ i ∈ s, g i) ∣ f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    obtain ⟨q, hq⟩ := ih (fun i hi ↦ hprime i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj ↦ hassoc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    have ha_prime : Prime (g a) := hprime a (Finset.mem_insert_self a t)
    rcases ha_prime.dvd_or_dvd (hq ▸ hdvd a (Finset.mem_insert_self a t)) with hprod | ⟨r, hr⟩
    · have hex : ∀ s : Finset α, g a ∣ ∏ i ∈ s, g i → ∃ i ∈ s, g a ∣ g i := fun s hs ↦ by
        induction s using Finset.induction_on with
        | empty => exact absurd (isUnit_of_dvd_one (by simpa using hs)) ha_prime.not_isUnit
        | insert b u hbu ihu =>
          rw [Finset.prod_insert hbu] at hs
          rcases ha_prime.dvd_or_dvd hs with hb | hu
          · exact ⟨b, Finset.mem_insert_self b u, hb⟩
          · obtain ⟨i, hi, hgi⟩ := ihu hu; exact ⟨i, Finset.mem_insert_of_mem hi, hgi⟩
      obtain ⟨i, hi, ⟨u, hu⟩⟩ := hex t hprod
      rcases (hprime i (Finset.mem_insert_of_mem hi)).irreducible.isUnit_or_isUnit hu with h | h
      · exact absurd h ha_prime.not_isUnit
      · exact absurd ⟨h.unit, hu.symm⟩ (hassoc a (Finset.mem_insert_self a t) i
          (Finset.mem_insert_of_mem hi) (fun h' ↦ hat (h' ▸ hi)))
    · exact ⟨r, by rw [Finset.prod_insert hat, hq, hr]; ring⟩

/-- Every polynomial anti-invariant under every simple reflection is divisible by
`b.weylDimPoly`. -/
theorem weylDimPoly_dvd_of_simple_antiInvariant {f : MvPolynomial b.support K}
    (hf : ∀ j ∈ b.support, b.weylPolyEquiv (RootPairing.weylGroup.ofIdx P j) f = -f) :
    b.weylDimPoly ∣ f := by
  have hW := (b.weylPolyEquiv_eq_weylSign_smul_iff f).mpr hf
  refine b.weylDimPoly_dvd_of_corootProd_dvd ?_
  rw [corootProd_def]
  refine prod_dvd_of_prime_of_not_associated (fun i _ ↦ b.prime_corootPoly i)
    (fun i hi j hj hij ↦ b.not_associated_corootPoly hi hj hij) fun i _ ↦ ?_
  have hsi : b.weylPolyEquiv (RootPairing.weylGroup.ofIdx P i) f = -f := by
    simpa [TauCeti.weylSign_ofIdx] using hW (RootPairing.weylGroup.ofIdx P i)
  have hsub := b.corootPoly_dvd_sub_weylPolyEquiv_ofIdx i f
  rw [hsi, sub_neg_eq_add, show f + f = MvPolynomial.C (2 : K) * f by rw [map_ofNat, two_mul]]
    at hsub
  obtain ⟨q, hq⟩ := hsub
  refine ⟨MvPolynomial.C ((2 : K)⁻¹) * q, ?_⟩
  have h1 : MvPolynomial.C ((2 : K)⁻¹) * (MvPolynomial.C (2 : K) * f) = f := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul]
  rw [← h1, hq]; ring

omit [P.IsCrystallographic] [P.IsReduced] in
/-- **Coroot-hyperplane vanishing divisibility**: if `f` vanishes on `⟨x, α_i^∨⟩ = 0` in `M`,
then `b.corootPoly i ∣ f` in `MvPolynomial b.support K`. -/
theorem corootPoly_dvd_of_eval_eq_zero_of_coroot'_eq_zero {i : ι} {f : MvPolynomial b.support K}
    (hf : ∀ x : M, P.coroot' i x = 0 →
      MvPolynomial.eval (b.fundamentalWeightBasis.repr x) f = 0) :
    b.corootPoly i ∣ f := by
  classical
  have hex : ∃ k₀ : b.support, P.coroot' i (b.fundamentalWeightBasis k₀) ≠ 0 := by
    by_contra h; push Not at h
    have h1 := b.eval_one_corootPoly i; rw [corootPoly_def, map_sum] at h1
    have hzero : (b.flip.height i : K) = 0 := by
      rw [← h1]; exact Finset.sum_eq_zero fun k _ ↦ by simp [h k]
    exact (by exact_mod_cast b.flip.height_ne_zero i : (b.flip.height i : K) ≠ 0) hzero
  obtain ⟨k₀, hc₀⟩ := hex
  set c₀ : K := P.coroot' i (b.fundamentalWeightBasis k₀)
  let τ := {j : b.support // j ≠ k₀}
  let e : Option τ ≃ b.support := Equiv.optionSubtypeNe k₀
  let Φ : MvPolynomial b.support K ≃ₐ[K] Polynomial (MvPolynomial τ K) :=
    (MvPolynomial.renameEquiv K e.symm).trans (MvPolynomial.optionEquivLeft K τ)
  let S : MvPolynomial τ K :=
    ∑ j : τ, MvPolynomial.C (P.coroot' i (b.fundamentalWeightBasis j.1)) * MvPolynomial.X j
  let a : MvPolynomial τ K := -MvPolynomial.C c₀⁻¹ * S
  have hΦ_C : ∀ r : K, Φ (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := fun r ↦ by
    change optionEquivLeft K τ (rename e.symm (C r)) = _; simp
  have hΦ_X_k₀ : Φ (MvPolynomial.X k₀) = Polynomial.X := by
    change MvPolynomial.optionEquivLeft K τ (MvPolynomial.rename e.symm (MvPolynomial.X k₀)) = _
    simp [show e.symm k₀ = none from e.symm_apply_eq.mpr rfl]
  have hΦ_X_ne : ∀ j : τ, Φ (MvPolynomial.X j.1) = Polynomial.C (MvPolynomial.X j) := fun j ↦ by
    change MvPolynomial.optionEquivLeft K τ (MvPolynomial.rename e.symm (MvPolynomial.X j.1)) = _
    simp [show e.symm j.1 = some j from e.symm_apply_eq.mpr rfl]
  have hΦ_coroot : Φ (b.corootPoly i) =
      Polynomial.C (MvPolynomial.C c₀) * (Polynomial.X - Polynomial.C a) := by
    rw [corootPoly_def, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have hrest :
        ∑ j ∈ Finset.univ.erase k₀,
          Φ (MvPolynomial.C (P.coroot' i (b.fundamentalWeightBasis j)) * MvPolynomial.X j) =
        Polynomial.C S := by
      rw [map_sum]
      exact Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : τ))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩) fun j hj ↦ by
          rw [map_mul, hΦ_C, hΦ_X_ne ⟨j, (Finset.mem_erase.mp hj).1⟩, Polynomial.C_mul]
    rw [map_mul, hΦ_C, hΦ_X_k₀, hrest, mul_sub, ← Polynomial.C_mul, ← sub_neg_eq_add]
    congr 1; rw [← Polynomial.C_neg]; congr 1
    simp only [a, mul_neg, neg_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₀, map_one, one_mul]
  have heval_zero : Polynomial.eval a (Φ f) = 0 := by
    refine MvPolynomial.funext fun v ↦ ?_
    let w : b.support → K := fun j ↦
      if hjk : j = k₀ then MvPolynomial.eval v a else v ⟨j, hjk⟩
    let x : M := b.fundamentalWeightBasis.repr.symm (Finsupp.equivFunOnFinite.symm w)
    have hrepr : (b.fundamentalWeightBasis.repr x : b.support → K) = w := by ext j; simp [x]
    have hbridge : ∀ p : MvPolynomial b.support K,
        MvPolynomial.eval v (Polynomial.eval a (Φ p)) = MvPolynomial.eval w p := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C r => simp [hΦ_C]
      | add p q hp hq => simp [hp, hq]
      | mul_X p j hp =>
        by_cases hjk : j = k₀
        · subst hjk; simp [hp, hΦ_X_k₀, w]
        · simp [hp, hΦ_X_ne ⟨j, hjk⟩, w, hjk]
    have hcor0 : P.coroot' i x = 0 := by
      rw [← b.eval_corootPoly, hrepr, ← hbridge, hΦ_coroot]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, mul_zero, map_zero]
    rw [hbridge f, ← hrepr, hf x hcor0, map_zero]
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr heval_zero
  refine ⟨Φ.symm (Polynomial.C (MvPolynomial.C c₀⁻¹) * q), Φ.injective ?_⟩
  rw [map_mul, AlgEquiv.apply_symm_apply, hΦ_coroot, hq]
  have h1 : Polynomial.C (MvPolynomial.C (σ := τ) c₀) *
      Polynomial.C (MvPolynomial.C (σ := τ) c₀⁻¹) = 1 := by
    rw [← Polynomial.C_mul, ← map_mul, mul_inv_cancel₀ hc₀, map_one, map_one]
  linear_combination -((Polynomial.X - Polynomial.C a) * q) * h1

omit [P.IsCrystallographic] in
/-- Every polynomial vanishing on all positive coroot hyperplanes `⟨x, α_i^∨⟩ = 0` (`i ∈ Φ_+`) is
divisible by `b.weylDimPoly`. -/
theorem weylDimPoly_dvd_of_vanish_corootHyperplanes {f : MvPolynomial b.support K}
    (hf : ∀ i ∈ TauCeti.posRootsFinset P b, ∀ x : M, P.coroot' i x = 0 →
      MvPolynomial.eval (b.fundamentalWeightBasis.repr x) f = 0) :
    b.weylDimPoly ∣ f :=
  b.weylDimPoly_dvd_of_corootProd_dvd <| by
    rw [corootProd_def]
    exact prod_dvd_of_prime_of_not_associated (fun i _ ↦ b.prime_corootPoly i)
      (fun i hi j hj hij ↦ b.not_associated_corootPoly hi hj hij)
      (fun i hi ↦ b.corootPoly_dvd_of_eval_eq_zero_of_coroot'_eq_zero (hf i hi))

omit [P.IsCrystallographic] [P.IsReduced] in
/-- Any polynomial of total degree `≤ |Φ_+|` divisible by `b.weylDimPoly` equals
`C (eval (fun _ ↦ 1) f) * b.weylDimPoly`. -/
theorem eq_C_eval_one_mul_weylDimPoly_of_dvd {f : MvPolynomial b.support K}
    (hdeg : f.totalDegree ≤ (TauCeti.posRootsFinset P b).card) (hdvd : b.weylDimPoly ∣ f) :
    f = MvPolynomial.C (MvPolynomial.eval (fun _ : b.support ↦ (1 : K)) f) * b.weylDimPoly := by
  obtain ⟨q, hq⟩ := hdvd
  by_cases hq0 : q = 0
  · subst hq0; simp [hq]
  · have hsum : f.totalDegree = (TauCeti.posRootsFinset P b).card + q.totalDegree := by
      rw [hq, MvPolynomial.totalDegree_mul_of_isDomain b.weylDimPoly_ne_zero hq0,
        b.totalDegree_weylDimPoly]
    obtain ⟨c, hc⟩ : ∃ c : K, q = MvPolynomial.C c :=
      ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
    have hf : f = MvPolynomial.C c * b.weylDimPoly := by rw [hq, hc, mul_comm]
    have hceval : MvPolynomial.eval (fun _ : b.support ↦ (1 : K)) f = c := by
      rw [hf, map_mul, MvPolynomial.eval_C, b.eval_one_weylDimPoly, mul_one]
    rw [hceval]; exact hf

/-- **Uniqueness of `W`-alternating polynomials of degree `≤ |Φ_+|`**: any coordinate polynomial
of total degree `≤ |Φ_+|` anti-invariant under every simple reflection equals
`C (eval (fun _ ↦ 1) f) * b.weylDimPoly`. -/
theorem eq_C_eval_one_mul_weylDimPoly_of_simple_antiInvariant {f : MvPolynomial b.support K}
    (hdeg : f.totalDegree ≤ (TauCeti.posRootsFinset P b).card)
    (hf : ∀ j ∈ b.support, b.weylPolyEquiv (RootPairing.weylGroup.ofIdx P j) f = -f) :
    f = MvPolynomial.C (MvPolynomial.eval (fun _ : b.support ↦ (1 : K)) f) * b.weylDimPoly :=
  b.eq_C_eval_one_mul_weylDimPoly_of_dvd hdeg (b.weylDimPoly_dvd_of_simple_antiInvariant hf)

/-- Pointwise form: any polynomial of total degree `≤ |Φ_+|` satisfying `f(s_j(x)) = -f(x)` for
all simple reflections `s_j` and all `x ∈ M` equals `C (eval (fun _ ↦ 1) f) * b.weylDimPoly`. -/
theorem eq_C_eval_one_mul_weylDimPoly_of_eval_reflection_neg {f : MvPolynomial b.support K}
    (hdeg : f.totalDegree ≤ (TauCeti.posRootsFinset P b).card)
    (hf : ∀ j ∈ b.support, ∀ x : M,
      MvPolynomial.eval (b.fundamentalWeightBasis.repr (P.reflection j x)) f =
        -MvPolynomial.eval (b.fundamentalWeightBasis.repr x) f) :
    f = MvPolynomial.C (MvPolynomial.eval (fun _ : b.support ↦ (1 : K)) f) * b.weylDimPoly :=
  b.eq_C_eval_one_mul_weylDimPoly_of_simple_antiInvariant hdeg fun j hj ↦
    (b.weylPolyEquiv_ofIdx_eq_neg_iff_eval f j).mpr (hf j hj)

omit [P.IsCrystallographic] in
/-- Hyperplane-vanishing form: any polynomial of total degree `≤ |Φ_+|` vanishing on every positive
coroot hyperplane `⟨x, α_i^∨⟩ = 0` equals `C (eval (fun _ ↦ 1) f) * b.weylDimPoly`. -/
theorem eq_C_eval_one_mul_weylDimPoly_of_vanish_corootHyperplanes {f : MvPolynomial b.support K}
    (hdeg : f.totalDegree ≤ (TauCeti.posRootsFinset P b).card)
    (hf : ∀ i ∈ TauCeti.posRootsFinset P b, ∀ x : M, P.coroot' i x = 0 →
      MvPolynomial.eval (b.fundamentalWeightBasis.repr x) f = 0) :
    f = MvPolynomial.C (MvPolynomial.eval (fun _ : b.support ↦ (1 : K)) f) * b.weylDimPoly :=
  b.eq_C_eval_one_mul_weylDimPoly_of_dvd hdeg (b.weylDimPoly_dvd_of_vanish_corootHyperplanes hf)

end WeylDimPoly

/-! ### The `ρ`-Shift Equivalence and the Integrality / Degree-One Criterion -/

section ShiftByNegRho

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- The `R`-algebra automorphism `χ ↦ χ^T` shifting each coordinate `X_j ↦ X_j - 1` (corresponding
to `x ↦ x - ρ` on `M`). -/
noncomputable def shiftByNegRho :
    MvPolynomial b.support R ≃ₐ[R] MvPolynomial b.support R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun j : b.support ↦ MvPolynomial.X j - 1)
    (MvPolynomial.aeval fun j : b.support ↦ MvPolynomial.X j + 1)
    (MvPolynomial.algHom_ext fun j ↦ by simp)
    (MvPolynomial.algHom_ext fun j ↦ by simp)

/-- Unfolds `RootPairing.Base.shiftByNegRho` as an `R`-algebra homomorphism. -/
lemma shiftByNegRho_def :
    (b.shiftByNegRho : MvPolynomial b.support R →ₐ[R] MvPolynomial b.support R) =
      MvPolynomial.aeval fun j : b.support ↦ MvPolynomial.X j - 1 := (rfl)

/-- `b.shiftByNegRho` sends `X j` to `X j - 1`. -/
@[simp, grind =]
theorem shiftByNegRho_X (j : b.support) :
    b.shiftByNegRho (MvPolynomial.X j) = MvPolynomial.X j - 1 := by
  simp [shiftByNegRho]

/-- The inverse of `b.shiftByNegRho` sends `X j` to `X j + 1`. -/
@[simp, grind =]
theorem shiftByNegRho_symm_X (j : b.support) :
    b.shiftByNegRho.symm (MvPolynomial.X j) = MvPolynomial.X j + 1 := by
  simp [shiftByNegRho]

/-- Evaluating `b.shiftByNegRho f` at `v` equals evaluating `f` at `v - 1`. -/
@[simp, grind =]
theorem eval_shiftByNegRho (f : MvPolynomial b.support R) (v : b.support → R) :
    MvPolynomial.eval v (b.shiftByNegRho f) = MvPolynomial.eval (fun j ↦ v j - 1) f := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

/-- Evaluating `b.shiftByNegRho f` at `repr x` equals evaluating `f` at `repr (x - ρ)`. -/
theorem eval_shiftByNegRho_repr [P.IsRootSystem] [Finite ι] [CharZero R] [IsDomain R]
    [Invertible (2 : R)] [P.IsCrystallographic] [P.IsReduced] (f : MvPolynomial b.support R)
    (x : M) :
    MvPolynomial.eval (b.fundamentalWeightBasis.repr x) (b.shiftByNegRho f) =
      MvPolynomial.eval (b.fundamentalWeightBasis.repr (x - TauCeti.weylVector P b)) f := by
  rw [b.eval_shiftByNegRho]
  refine congrArg (fun g ↦ MvPolynomial.eval g f) (funext fun j ↦ ?_)
  rw [b.fundamentalWeightBasis_repr, b.fundamentalWeightBasis_repr, map_sub,
    TauCeti.coroot'_weylVector P b j.2]

/-- Evaluating `b.shiftByNegRho f` at `(1, …, 1)` extracts `constantCoeff f`. -/
@[grind =]
theorem eval_one_shiftByNegRho (f : MvPolynomial b.support R) :
    MvPolynomial.eval (fun _ : b.support ↦ (1 : R)) (b.shiftByNegRho f) =
      MvPolynomial.constantCoeff f := by
  rw [b.eval_shiftByNegRho, show (fun _ : b.support ↦ (1 : R) - 1) = 0 by ext; simp,
    MvPolynomial.eval_zero]

private lemma totalDegree_aeval_X_add_C_le {σ : Type*} (c : σ → R) (f : MvPolynomial σ R) :
    (MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (c j)) f).totalDegree ≤
      f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, ← smul_eq_C_mul]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [Finsupp.prod, map_prod]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ ?_).trans (MvPolynomial.le_totalDegree hd))
  rw [map_pow, MvPolynomial.aeval_X]
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have h1 : (MvPolynomial.X j + MvPolynomial.C (c j)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le (MvPolynomial.isHomogeneous_X R j).totalDegree_le (by simp))
  simpa using Nat.mul_le_mul_left (d j) h1

/-- `b.shiftByNegRho` preserves total degree. -/
@[simp]
theorem totalDegree_shiftByNegRho (f : MvPolynomial b.support R) :
    (b.shiftByNegRho f).totalDegree = f.totalDegree := by
  have h1 : (b.shiftByNegRho f).totalDegree ≤ f.totalDegree := by
    have hsub : (fun j : b.support ↦ MvPolynomial.X j - (1 : MvPolynomial b.support R)) =
        (fun j ↦ MvPolynomial.X j + MvPolynomial.C (-1 : R)) := by ext j; simp [sub_eq_add_neg]
    simpa [shiftByNegRho, hsub] using totalDegree_aeval_X_add_C_le (fun _ : b.support ↦ (-1 : R)) f
  have h2 : (b.shiftByNegRho.symm (b.shiftByNegRho f)).totalDegree ≤
      (b.shiftByNegRho f).totalDegree := by
    have hadd : (fun j : b.support ↦ MvPolynomial.X j + (1 : MvPolynomial b.support R)) =
        (fun j ↦ MvPolynomial.X j + MvPolynomial.C (1 : R)) := by ext j; simp
    simpa [shiftByNegRho, hadd] using
      totalDegree_aeval_X_add_C_le (fun _ : b.support ↦ (1 : R)) (b.shiftByNegRho f)
  rw [AlgEquiv.symm_apply_apply] at h2; exact le_antisymm h1 h2

private lemma shiftByNegRho_monomial_sub_lt :
    ∀ (n : ℕ) (d : b.support →₀ ℕ), d.degree = n →
      b.shiftByNegRho (MvPolynomial.monomial d (1 : R)) - MvPolynomial.monomial d 1 = 0 ∨
        (b.shiftByNegRho (MvPolynomial.monomial d (1 : R)) -
          MvPolynomial.monomial d 1).totalDegree < n
  | 0, d, hd => by
    classical
    have hd0 : d = 0 := Finsupp.ext fun j ↦
      if hj : j ∈ d.support then Finset.sum_eq_zero_iff.mp hd j hj
      else Finsupp.notMem_support_iff.mp hj
    subst hd0; left; simp
  | n + 1, d, hd => by
    obtain ⟨j, hj⟩ : d.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hempty ↦ by
      have h0 : d.degree = 0 := by change ∑ j ∈ d.support, d j = 0; simp [hempty]
      omega
    have hdj : 0 < d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    let d' : b.support →₀ ℕ := d - Finsupp.single j 1
    have hadd : d' + Finsupp.single j 1 = d := by
      classical
      ext k; simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hkj <;> [subst hkj; skip] <;> omega
    have hdeg' : d'.degree = n := by
      have h := congrArg Finsupp.degree hadd; rw [map_add, Finsupp.degree_single, hd] at h; omega
    have hsplit : b.shiftByNegRho (MvPolynomial.monomial d (1 : R)) - MvPolynomial.monomial d 1 =
        (b.shiftByNegRho (MvPolynomial.monomial d' 1) - MvPolynomial.monomial d' 1) *
          (MvPolynomial.X j - 1) - MvPolynomial.monomial d' 1 := by
      rw [← hadd, show MvPolynomial.monomial (d' + Finsupp.single j 1) (1 : R) =
          MvPolynomial.monomial d' 1 * MvPolynomial.X j by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one],
        map_mul, b.shiftByNegRho_X]; ring
    have hX1 : (MvPolynomial.X (R := R) j - 1).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (MvPolynomial.isHomogeneous_X R j).totalDegree_le (by simp))
    have hM_le : (MvPolynomial.monomial d' (1 : R)).totalDegree ≤ n :=
      hdeg' ▸ MvPolynomial.totalDegree_monomial_le d' (1 : R)
    right; rw [hsplit]
    refine (MvPolynomial.totalDegree_sub _ _).trans_lt (max_lt ?_ (by omega))
    rcases shiftByNegRho_monomial_sub_lt n d' hdeg' with h0 | hlt
    · rw [h0, zero_mul, MvPolynomial.totalDegree_zero]; omega
    · exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by omega)

/-- Shifting by `-ρ` preserves the top-degree homogeneous component: whenever `f.totalDegree ≤ N`,
`homogeneousComponent N (b.shiftByNegRho f) = homogeneousComponent N f`. -/
theorem homogeneousComponent_shiftByNegRho_of_totalDegree_le {N : ℕ}
    {f : MvPolynomial b.support R} (hf : f.totalDegree ≤ N) :
    MvPolynomial.homogeneousComponent N (b.shiftByNegRho f) =
      MvPolynomial.homogeneousComponent N f := by
  rw [← sub_eq_zero, ← map_sub, f.as_sum, map_sum, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hd_le : d.degree ≤ N := (MvPolynomial.le_totalDegree hd).trans hf
  have hmon : MvPolynomial.monomial d (f.coeff d) =
      f.coeff d • MvPolynomial.monomial d (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, ← smul_sub]
  rcases shiftByNegRho_monomial_sub_lt b d.degree d rfl with h0 | hlt
  · rw [h0, smul_zero, map_zero]
  · exact MvPolynomial.homogeneousComponent_eq_zero N _
      ((MvPolynomial.totalDegree_smul_le _ _).trans_lt (hlt.trans_le hd_le))

end ShiftByNegRho

section DegreeOneCriterion

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι] [P.IsRootSystem]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- If `χ` has total degree `≤ |Φ_+|` and `W`-alternating `ρ`-shift `χ^T`, then both `χ^T` and the
degree-`|Φ_+|` leading part of `χ` equal `C (constantCoeff χ) * b.weylDimPoly`. -/
theorem shiftByNegRho_eq_C_constantCoeff_mul_weylDimPoly {χ : MvPolynomial b.support K}
    (hdeg : χ.totalDegree ≤ (TauCeti.posRootsFinset P b).card)
    (hanti : ∀ j ∈ b.support,
      b.weylPolyEquiv (RootPairing.weylGroup.ofIdx P j) (b.shiftByNegRho χ) =
        -b.shiftByNegRho χ) :
    b.shiftByNegRho χ = MvPolynomial.C (MvPolynomial.constantCoeff χ) * b.weylDimPoly ∧
      MvPolynomial.homogeneousComponent (TauCeti.posRootsFinset P b).card χ =
        MvPolynomial.C (MvPolynomial.constantCoeff χ) * b.weylDimPoly := by
  have hshift : b.shiftByNegRho χ =
      MvPolynomial.C (MvPolynomial.constantCoeff χ) * b.weylDimPoly := by
    have h := b.eq_C_eval_one_mul_weylDimPoly_of_simple_antiInvariant
      (by rwa [b.totalDegree_shiftByNegRho]) hanti
    rwa [b.eval_one_shiftByNegRho] at h
  refine ⟨hshift, ?_⟩
  rw [← b.homogeneousComponent_shiftByNegRho_of_totalDegree_le hdeg, hshift,
    MvPolynomial.homogeneousComponent_C_mul,
    MvPolynomial.homogeneousComponent_eq_self b.isHomogeneous_weylDimPoly]

private lemma eq_one_and_eq_one_of_nat_mul_int_eq_one {d : ℕ} {n : ℤ}
    (h : (1 : K) = (d : K) * (n : K)) : d = 1 ∧ n = 1 := by
  have hint : ((d : ℤ) * n : ℤ) = 1 :=
    Int.cast_injective (α := K) (by simpa [Int.cast_mul, Int.cast_natCast] using h.symm)
  have hd1 : d = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hint with h' | h' <;> omega
  refine ⟨hd1, ?_⟩; subst hd1; simpa using hint

/-- **Integrality and degree-one criterion (unshifted form)**: if `f` is `W`-alternating of total
degree `≤ |Φ_+|` with `f(ρ) = n ∈ ℤ` and `b.weylDimPoly = d • f` for `d : ℕ`, then `d = 1`,
`n = 1`, and `f = b.weylDimPoly`. -/
theorem degree_one_of_weylDimPoly_eq_nat_mul_antiInvariant {f : MvPolynomial b.support K}
    {n : ℤ} {d : ℕ} (hdeg : f.totalDegree ≤ (TauCeti.posRootsFinset P b).card)
    (hanti : ∀ j ∈ b.support, b.weylPolyEquiv (RootPairing.weylGroup.ofIdx P j) f = -f)
    (hint : MvPolynomial.eval (fun _ : b.support ↦ (1 : K)) f = (n : K))
    (hvol : b.weylDimPoly = (d : K) • f) :
    d = 1 ∧ n = 1 ∧ f = b.weylDimPoly := by
  have hf := b.eq_C_eval_one_mul_weylDimPoly_of_simple_antiInvariant hdeg hanti
  rw [hint] at hf
  have h1 : (1 : K) = (d : K) * (n : K) := by
    have hev := congrArg (MvPolynomial.eval (fun _ : b.support ↦ (1 : K))) hvol
    rwa [b.eval_one_weylDimPoly, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
      MvPolynomial.eval_C, hint] at hev
  obtain ⟨hd1, hn1⟩ := eq_one_and_eq_one_of_nat_mul_int_eq_one (K := K) h1
  exact ⟨hd1, hn1, by rw [hf, hn1, Int.cast_one, map_one, one_mul]⟩

/-- **Integrality and degree-one criterion (shifted Euler / volume polynomial form)**: if `χ` has
total degree `≤ |Φ_+|`, `W`-alternating `ρ`-shift `χ^T`, integral constant term `χ(0) = n ∈ ℤ`,
and leading degree-`|Φ_+|` part `vol` with `b.weylDimPoly = d • vol` for `d : ℕ`, then `d = 1`,
`n = 1`, `χ^T = b.weylDimPoly`, and `vol = b.weylDimPoly`. -/
theorem degree_one_of_weylDimPoly_eq_nat_mul_leadingPart {χ : MvPolynomial b.support K}
    {n : ℤ} {d : ℕ} (hdeg : χ.totalDegree ≤ (TauCeti.posRootsFinset P b).card)
    (hanti : ∀ j ∈ b.support,
      b.weylPolyEquiv (RootPairing.weylGroup.ofIdx P j) (b.shiftByNegRho χ) =
        -b.shiftByNegRho χ)
    (hint : MvPolynomial.constantCoeff χ = (n : K))
    (hvol : b.weylDimPoly =
      (d : K) • MvPolynomial.homogeneousComponent (TauCeti.posRootsFinset P b).card χ) :
    d = 1 ∧ n = 1 ∧ b.shiftByNegRho χ = b.weylDimPoly ∧
      MvPolynomial.homogeneousComponent (TauCeti.posRootsFinset P b).card χ = b.weylDimPoly := by
  obtain ⟨hshift, hlead⟩ := b.shiftByNegRho_eq_C_constantCoeff_mul_weylDimPoly hdeg hanti
  have h1 : (1 : K) = (d : K) * (n : K) := by
    have hev := congrArg (MvPolynomial.eval (fun _ : b.support ↦ (1 : K))) hvol
    rwa [hlead, hint, b.eval_one_weylDimPoly, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C, b.eval_one_weylDimPoly,
      mul_one] at hev
  obtain ⟨hd1, hn1⟩ := eq_one_and_eq_one_of_nat_mul_int_eq_one (K := K) h1
  exact ⟨hd1, hn1, by rw [hshift, hint, hn1, Int.cast_one, map_one, one_mul],
    by rw [hlead, hint, hn1, Int.cast_one, map_one, one_mul]⟩

end DegreeOneCriterion

end Base

end RootPairing

/-! ### Invariants in the Regular Representation and Weyl-Group Specialization -/

namespace Representation

/-- The group-sum element `∑_{g ∈ G} e_g` in the group algebra `MonoidAlgebra R G`. -/
noncomputable def regularSum (R G : Type*) [CommSemiring R] [Fintype G] : MonoidAlgebra R G :=
  ∑ g : G, MonoidAlgebra.single g (1 : R)

/-- Unfolds `Representation.regularSum`. -/
lemma regularSum_def (R G : Type*) [CommSemiring R] [Fintype G] :
    regularSum R G = ∑ g : G, MonoidAlgebra.single g (1 : R) := (rfl)

/-- Every group element has coefficient `1` in `Representation.regularSum R G`. -/
@[simp, grind =]
theorem regularSum_coeff (R G : Type*) [CommSemiring R] [Fintype G] (g : G) :
    (regularSum R G).coeff g = 1 := by
  classical
  rw [regularSum_def, MonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single g]
  · simp [MonoidAlgebra.coeff_single]
  · intro h _ hhg; simp [MonoidAlgebra.coeff_single, hhg]
  · intro hg; exact absurd (Finset.mem_univ g) hg

section RegularInvariants

variable {R G : Type*} [CommRing R] [Group G] [Fintype G]

/-- Over a nontrivial ring, `Representation.regularSum R G` is nonzero. -/
theorem regularSum_ne_zero [Nontrivial R] : regularSum R G ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun x : MonoidAlgebra R G ↦ x.coeff 1) h; simp at h1

/-- `Representation.regularSum R G` is invariant under the left regular representation. -/
@[simp]
theorem leftRegular_regularSum (g : G) :
    leftRegular R G g (regularSum R G) = regularSum R G := by
  rw [regularSum_def, map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h ↦ by simp [leftRegular, ofMulAction_single]

/-- An element of `R[G]` is invariant under `leftRegular R G` iff it is a scalar multiple of
`regularSum R G`. -/
theorem mem_invariants_leftRegular_iff {x : MonoidAlgebra R G} :
    x ∈ (leftRegular R G).invariants ↔ ∃ c : R, x = c • regularSum R G := by
  refine ⟨fun hx ↦ ⟨x.coeff 1, ?_⟩, fun ⟨c, hc⟩ g ↦ by rw [hc, map_smul, leftRegular_regularSum]⟩
  classical
  have hxsum : x = ∑ h : G, MonoidAlgebra.single h (x.coeff h) := by
    ext k; rw [MonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single k]
    · simp [MonoidAlgebra.coeff_single]
    · intro h _ hhk; simp [MonoidAlgebra.coeff_single, hhk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  ext g
  have hg := congrArg (fun y : MonoidAlgebra R G ↦ y.coeff g) (hx g)
  have hcoeff : (leftRegular R G g x).coeff g = x.coeff 1 := by
    conv_lhs => rw [hxsum]
    rw [map_sum, MonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single (1 : G)]
    · simp [leftRegular, ofMulAction_single, MonoidAlgebra.coeff_single]
    · intro h _ hh1
      have hne : g * h ≠ g := fun h' ↦ hh1 (mul_left_cancel (h'.trans (mul_one g).symm))
      simp [leftRegular, ofMulAction_single, MonoidAlgebra.coeff_single, hne]
    · intro h1; exact absurd (Finset.mem_univ (1 : G)) h1
  rw [hcoeff] at hg; simp [hg]

/-- The `G`-invariants in `leftRegular R G` equal `Submodule.span R {regularSum R G}`. -/
theorem invariants_leftRegular_eq_span :
    (leftRegular R G).invariants = Submodule.span R {regularSum R G} := by
  ext x; rw [mem_invariants_leftRegular_iff, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

end RegularInvariants

section RegularModule

variable {K G V : Type*} [Field K] [Group G] [Finite G] [AddCommGroup V] [Module K V]

/-- Every representation isomorphic to `leftRegular K G` has `1`-dimensional invariant subspace. -/
theorem finrank_invariants_of_intertwining_leftRegular {ρ : Representation K G V}
    (e : V ≃ₗ[K] MonoidAlgebra K G) (he : ∀ g v, e (ρ g v) = leftRegular K G g (e v)) :
    Module.finrank K ρ.invariants = 1 := by
  have := Fintype.ofFinite G
  have hmap : ρ.invariants.map e.toLinearMap = (leftRegular K G).invariants := by
    ext y; simp only [Submodule.mem_map, mem_invariants, LinearEquiv.coe_coe]
    exact ⟨fun ⟨v, hv, hvy⟩ g ↦ by rw [← hvy, ← he, hv g],
      fun hy ↦ ⟨e.symm y, fun g ↦ e.injective (by rw [he, e.apply_symm_apply, hy g]),
        e.apply_symm_apply y⟩⟩
  rw [LinearEquiv.finrank_eq (e.submoduleMap ρ.invariants), hmap, invariants_leftRegular_eq_span]
  exact finrank_span_singleton (regularSum_ne_zero (R := K) (G := G))

/-- In a representation isomorphic to `K[G]`, every `G`-invariant vector is a scalar multiple of
any chosen nonzero `G`-invariant vector `v₀`. -/
theorem exists_smul_eq_of_mem_invariants_of_intertwining_leftRegular {ρ : Representation K G V}
    (e : V ≃ₗ[K] MonoidAlgebra K G) (he : ∀ g v, e (ρ g v) = leftRegular K G g (e v))
    {v₀ : V} (hv₀ : v₀ ∈ ρ.invariants) (hv₀_ne : v₀ ≠ 0) {x : V} (hx : x ∈ ρ.invariants) :
    ∃ c : K, x = c • v₀ := by
  have := Fintype.ofFinite G
  obtain ⟨c₀, hc₀⟩ := mem_invariants_leftRegular_iff.mp
    (show e v₀ ∈ (leftRegular K G).invariants from fun g ↦ by rw [← he, hv₀ g])
  obtain ⟨c₁, hc₁⟩ := mem_invariants_leftRegular_iff.mp
    (show e x ∈ (leftRegular K G).invariants from fun g ↦ by rw [← he, hx g])
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ hv₀_ne (e.injective (by simp [hc₀, h]))
  refine ⟨c₁ * c₀⁻¹, e.injective ?_⟩
  rw [map_smul, hc₁, hc₀, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀_ne, mul_one]

/-- **Vanishing of `G`-invariants in proper submodules**: in a representation isomorphic to `K[G]`,
if `v₀` is a nonzero `G`-invariant vector and `v₀ ∉ W`, then every `G`-invariant element of `W`
vanishes. -/
theorem eq_zero_of_mem_invariants_of_notMem_of_intertwining_leftRegular {ρ : Representation K G V}
    (e : V ≃ₗ[K] MonoidAlgebra K G) (he : ∀ g v, e (ρ g v) = leftRegular K G g (e v))
    {v₀ : V} (hv₀ : v₀ ∈ ρ.invariants) (hv₀_ne : v₀ ≠ 0) {W : Submodule K V} (hW : v₀ ∉ W)
    {x : V} (hxW : x ∈ W) (hx : x ∈ ρ.invariants) :
    x = 0 := by
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_invariants_of_intertwining_leftRegular e he hv₀ hv₀_ne hx
  by_cases hc : c = 0
  · simp [hc]
  · exfalso; have h := W.smul_mem c⁻¹ hxW
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h; exact hW h

end RegularModule

end Representation

namespace RootPairing

namespace Base

section WeylInvariants

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- A vector in a `P.weylGroup`-representation is `W`-invariant iff it is fixed by every simple
reflection `s_j` (`j ∈ b.support`). -/
theorem mem_invariants_weylGroup_iff_simple {S V : Type*} [CommRing S] [AddCommGroup V]
    [Module S V] (ρ : Representation S P.weylGroup V) (v : V) :
    v ∈ ρ.invariants ↔ ∀ j ∈ b.support, ρ (RootPairing.weylGroup.ofIdx P j) v = v := by
  refine ⟨fun h j _ ↦ h _, fun h w ↦ ?_⟩
  have hw : w ∈ Subgroup.closure (Set.range fun j : b.support ↦
      RootPairing.weylGroup.ofIdx P (j : ι)) := by
    rw [← TauCeti.weylGroup_eq_closure_simple P b]; exact Subgroup.mem_top w
  induction hw using Subgroup.closure_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j j.2
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul]; change ρ x (ρ y v) = v; rw [hy, hx]
  | inv x _ hx =>
    have hinv : ρ x⁻¹ (ρ x v) = v := by
      change (ρ x⁻¹ * ρ x) v = v; rw [← map_mul, inv_mul_cancel, map_one]; rfl
    rwa [hx] at hinv

/-- In a `P.weylGroup`-representation isomorphic to `K[W]`, any element of a submodule `W` not
containing a chosen nonzero `W`-invariant vector `v₀` that is fixed by every simple reflection
vanishes. -/
theorem eq_zero_of_simple_invariant_of_intertwining_leftRegular {K V : Type*} [Field K]
    [Finite P.weylGroup] [AddCommGroup V] [Module K V] {ρ : Representation K P.weylGroup V}
    (e : V ≃ₗ[K] MonoidAlgebra K P.weylGroup)
    (he : ∀ w v, e (ρ w v) = Representation.leftRegular K P.weylGroup w (e v))
    {v₀ : V} (hv₀ : v₀ ∈ ρ.invariants) (hv₀_ne : v₀ ≠ 0) {W : Submodule K V} (hW : v₀ ∉ W)
    {x : V} (hxW : x ∈ W) (hx : ∀ j ∈ b.support, ρ (RootPairing.weylGroup.ofIdx P j) x = x) :
    x = 0 :=
  Representation.eq_zero_of_mem_invariants_of_notMem_of_intertwining_leftRegular e he hv₀ hv₀_ne hW
    hxW ((b.mem_invariants_weylGroup_iff_simple ρ x).mpr hx)

end WeylInvariants

end Base

end RootPairing

/-! ### Domain-Authentic `A₂` and `S₃` Witnesses -/

namespace TauCeti.DynkinType

/-- The rational `A₂` root system has `3` positive roots. -/
theorem card_posRootsFinset_rationalBase_A_two :
    (TauCeti.posRootsFinset ((A 2).rationalRootSystem (by decide))
      ((A 2).rationalBase (by decide))).card = 3 := by
  have ht : (A 2).Valid := by decide
  rw [TauCeti.card_posRootsFinset, posRoots_rationalRootSystem,
    TauCeti.ncard_posRoots_eq_natCard_div_two]
  simp [Nat.card_eq_fintype_card, numRoots]

/-- Explicit formula for the Weyl volume polynomial of `A₂` in fundamental-weight coordinates:
`weylDimPoly = (1/2) · X₀ · X₁ · (X₀ + X₁)`. -/
theorem weylDimPoly_rationalBase_A_two :
    ((A 2).rationalBase (by decide)).weylDimPoly =
      MvPolynomial.C (1 / 2 : ℚ) *
        MvPolynomial.X ((A 2).simpleSupportEquiv (by decide) ⟨0, by decide⟩) *
        MvPolynomial.X ((A 2).simpleSupportEquiv (by decide) ⟨1, by decide⟩) *
        (MvPolynomial.X ((A 2).simpleSupportEquiv (by decide) ⟨0, by decide⟩) +
          MvPolynomial.X ((A 2).simpleSupportEquiv (by decide) ⟨1, by decide⟩)) := by
  classical
  have ht : (A 2).Valid := by decide
  set P := (A 2).rationalRootSystem ht
  set b := (A 2).rationalBase ht
  set e := (A 2).simpleSupportEquiv ht
  let k₀ : Fin (A 2).rank := ⟨0, by decide⟩
  let k₁ : Fin (A 2).rank := ⟨1, by decide⟩
  let i₀ : Fin (A 2).numRoots := (e k₀).1
  let i₁ : Fin (A 2).numRoots := (e k₁).1
  let i₂ : Fin (A 2).numRoots := Fin.cast (numRoots_A 2).symm typeA2HighestRootIndex
  have hcast0 : Fin.cast (numRoots_A 2) i₀ = typeASimpleIndex 2 0 :=
    Fin.ext (by simp only [Fin.val_cast, i₀, k₀, e, coe_simpleSupportEquiv, simpleIndex_val,
      typeASimpleIndex_val]; rfl)
  have hcast1 : Fin.cast (numRoots_A 2) i₁ = typeASimpleIndex 2 1 :=
    Fin.ext (by simp only [Fin.val_cast, i₁, k₁, e, coe_simpleSupportEquiv, simpleIndex_val,
      typeASimpleIndex_val]; rfl)
  have hcast2 : Fin.cast (numRoots_A 2) i₂ = typeA2HighestRootIndex := by ext; simp [i₂]
  have hi₂_root : P.root i₂ = P.root i₀ + P.root i₁ := by
    have hval : ∀ (r : Fin (A 2).numRoots) (k : Fin (A 2).rank),
        ((A 2).simplyConnectedRootDatum ht).root r k =
          (typeASimplyConnectedRootDatum 2).root (Fin.cast (numRoots_A 2) r)
            (Fin.cast (rank_A 2) k) := fun r k ↦ by rw [simplyConnectedRootDatum_A 2 ht]; rfl
    ext k; simp only [Pi.add_apply, P, root_rationalRootSystem]
    rw [hval i₂, hval i₀, hval i₁, hcast2, hcast0, hcast1,
      congrFun root_typeA2HighestRootIndex (Fin.cast (rank_A 2) k)]; simp
  have hcor_i₂ : P.coroot i₂ = P.coroot i₀ + P.coroot i₁ := by
    have hval : ∀ (r : Fin (A 2).numRoots) (k : Fin (A 2).rank),
        ((A 2).simplyConnectedRootDatum ht).coroot r k =
          (typeASimplyConnectedRootDatum 2).coroot (Fin.cast (numRoots_A 2) r)
            (Fin.cast (rank_A 2) k) := fun r k ↦ by rw [simplyConnectedRootDatum_A 2 ht]; rfl
    ext k; simp only [Pi.add_apply, P, coroot_rationalRootSystem]
    rw [hval i₂, hval i₀, hval i₁, hcast2, hcast0, hcast1,
      congrFun coroot_typeA2HighestRootIndex (Fin.cast (rank_A 2) k)]; simp
  have hht₀ : b.flip.height i₀ = 1 :=
    b.flip.height_one_of_mem_support (by rw [RootPairing.Base.flip_support]; exact (e k₀).2)
  have hht₁ : b.flip.height i₁ = 1 :=
    b.flip.height_one_of_mem_support (by rw [RootPairing.Base.flip_support]; exact (e k₁).2)
  have hht₂ : b.flip.height i₂ = 2 := by
    have := b.flip.height_add (show P.flip.root i₂ = P.flip.root i₀ + P.flip.root i₁ from hcor_i₂)
    omega
  have h01 : i₀ ≠ i₁ := fun h ↦ by
    have := congrArg Fin.val (e.injective (Subtype.ext h)); simp [k₀, k₁] at this
  have h02 : i₀ ≠ i₂ := fun h ↦ by have := congrArg b.flip.height h; omega
  have h12 : i₁ ≠ i₂ := fun h ↦ by have := congrArg b.flip.height h; omega
  have h12_notMem : i₁ ∉ ({i₂} : Finset _) := by simp only [Finset.mem_singleton]; exact h12
  have h0_notMem : i₀ ∉ ({i₁, i₂} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩
  have hpos_eq : TauCeti.posRootsFinset P b = {i₀, i₁, i₂} := by
    symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact (TauCeti.mem_posRootsFinset P b i₀).mpr (TauCeti.support_subset_posRoots P b (e k₀).2)
      · exact (TauCeti.mem_posRootsFinset P b i₁).mpr (TauCeti.support_subset_posRoots P b (e k₁).2)
      · rw [TauCeti.mem_posRootsFinset, TauCeti.mem_posRoots]
        exact RootPairing.Base.IsPos.add (b.isPos_of_mem_support (e k₀).2)
          (b.isPos_of_mem_support (e k₁).2) hi₂_root
    · rw [card_posRootsFinset_rationalBase_A_two, Finset.card_insert_of_notMem h0_notMem,
        Finset.card_insert_of_notMem h12_notMem, Finset.card_singleton]
  have hpoly_simple : ∀ k : Fin (A 2).rank, b.corootPoly (e k).1 = MvPolynomial.X (e k) :=
    fun k ↦ by
      rw [RootPairing.Base.corootPoly_def, Finset.sum_eq_single (e k)]
      · have h1 := b.toLinearMap_fundamentalWeightBasis_coroot (e k) (e k)
        simp only [↓reduceIte] at h1
        rw [RootPairing.coroot', LinearMap.flip_apply, h1, map_one, one_mul]
      · intro j _ hjk
        have h0 := b.toLinearMap_fundamentalWeightBasis_coroot j (e k)
        simp only [hjk, ↓reduceIte] at h0
        rw [RootPairing.coroot', LinearMap.flip_apply, h0, map_zero, zero_mul]
      · intro hk; exact absurd (Finset.mem_univ (e k)) hk
  have hpoly_i₂ : b.corootPoly i₂ = MvPolynomial.X (e k₀) + MvPolynomial.X (e k₁) := by
    rw [← hpoly_simple k₀, ← hpoly_simple k₁, RootPairing.Base.corootPoly_def,
      RootPairing.Base.corootPoly_def, RootPairing.Base.corootPoly_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_mul, ← map_add]; congr 2
    rw [RootPairing.coroot', RootPairing.coroot', RootPairing.coroot', LinearMap.flip_apply,
      LinearMap.flip_apply, LinearMap.flip_apply, hcor_i₂, map_add]
  change b.weylDimPoly = _
  rw [RootPairing.Base.weylDimPoly_def, hpos_eq, Finset.prod_insert h0_notMem,
    Finset.prod_insert h12_notMem, Finset.prod_singleton,
    RootPairing.Base.corootLinearForm_def, RootPairing.Base.corootLinearForm_def,
    RootPairing.Base.corootLinearForm_def, hht₀, hht₁, hht₂, hpoly_i₂,
    hpoly_simple k₀, hpoly_simple k₁]
  push_cast; norm_num; ring

/-- Non-vacuity witness on `A₂`: `weylDimPoly` is nonzero, homogeneous of degree `3`, evaluates to
`1` at `ρ` and `(a + 1)(b + 1)(a + b + 2) / 2` at `(a + 1, b + 1)`, and alternates under `W`. -/
theorem weylDimPoly_rationalBase_A_two_witness (a b' : ℚ) :
    let P := (A 2).rationalRootSystem (by decide)
    let b := (A 2).rationalBase (by decide)
    b.weylDimPoly ≠ 0 ∧ b.weylDimPoly.IsHomogeneous 3 ∧
      MvPolynomial.eval (fun _ ↦ (1 : ℚ)) b.weylDimPoly = 1 ∧
      MvPolynomial.eval
          (b.fundamentalWeightBasis.repr
            (fun k : Fin (A 2).rank ↦ if k.val = 0 then a + 1 else b' + 1))
          b.weylDimPoly =
        (a + 1) * (b' + 1) * (a + b' + 2) / 2 ∧
      ∀ w : P.weylGroup,
        b.weylPolyEquiv w b.weylDimPoly = (TauCeti.weylSign P b w : ℤ) • b.weylDimPoly := by
  have ht : (A 2).Valid := by decide
  set P := (A 2).rationalRootSystem ht
  set b := (A 2).rationalBase ht
  set e := (A 2).simpleSupportEquiv ht
  let v : Fin (A 2).rank → ℚ := fun k ↦ if k.val = 0 then a + 1 else b' + 1
  refine ⟨b.weylDimPoly_ne_zero,
    card_posRootsFinset_rationalBase_A_two ▸ b.isHomogeneous_weylDimPoly,
    b.eval_one_weylDimPoly, ?_, b.weylPolyEquiv_weylDimPoly⟩
  rw [weylDimPoly_rationalBase_A_two]
  have hcoord : ∀ k : Fin (A 2).rank, b.fundamentalWeightBasis.repr v (e k) = v k := fun k ↦ by
    rw [b.fundamentalWeightBasis_repr, RootPairing.coroot', LinearMap.flip_apply,
      toLinearMap_rationalRootSystem, coe_simpleSupportEquiv]
    have hcor : P.coroot ((A 2).simpleIndex ht k) = Pi.single k (1 : ℚ) := by
      ext j; rw [coroot_rationalRootSystem, coroot_simpleIndex, Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [hcor, dotProduct_single, mul_one]
  simp only [map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]
  change (1 / 2 : ℚ) * b.fundamentalWeightBasis.repr v (e ⟨0, by decide⟩) *
      b.fundamentalWeightBasis.repr v (e ⟨1, by decide⟩) *
      (b.fundamentalWeightBasis.repr v (e ⟨0, by decide⟩) +
        b.fundamentalWeightBasis.repr v (e ⟨1, by decide⟩)) = _
  rw [hcoord ⟨0, by decide⟩, hcoord ⟨1, by decide⟩]; simp only [v, ↓reduceIte, one_ne_zero]; ring

/-- Sharpness witness on `A₂`: `X₀^3` has total degree `3 = |Φ_+|`, is **not** anti-invariant under
`s₁`, and is **not** a scalar multiple of `weylDimPoly`. -/
theorem not_multiple_weylDimPoly_rationalBase_A_two :
    let b := (A 2).rationalBase (by decide)
    let e := (A 2).simpleSupportEquiv (by decide)
    let p : MvPolynomial b.support ℚ := MvPolynomial.X (e ⟨0, by decide⟩) ^ 3
    p.totalDegree = 3 ∧
      b.weylPolyEquiv
        (RootPairing.weylGroup.ofIdx ((A 2).rationalRootSystem (by decide)) (e ⟨1, by decide⟩).1)
        p ≠ -p ∧
      ∀ c : ℚ, p ≠ MvPolynomial.C c * b.weylDimPoly := by
  have ht : (A 2).Valid := by decide
  set P := (A 2).rationalRootSystem ht
  set b := (A 2).rationalBase ht
  set e := (A 2).simpleSupportEquiv ht
  let k₀ : Fin (A 2).rank := ⟨0, by decide⟩
  let k₁ : Fin (A 2).rank := ⟨1, by decide⟩
  set ω₀ := b.fundamentalWeightBasis (e k₀)
  set p : MvPolynomial b.support ℚ := MvPolynomial.X (e k₀) ^ 3
  have hne : e k₀ ≠ e k₁ := fun h ↦ by
    have := congrArg Fin.val (e.injective h); simp [k₀, k₁] at this
  have h0 : b.fundamentalWeightBasis.repr ω₀ (e k₀) = 1 := by
    rw [b.fundamentalWeightBasis.repr_self, Finsupp.single_eq_same]
  have h1 : b.fundamentalWeightBasis.repr ω₀ (e k₁) = 0 := by
    rw [b.fundamentalWeightBasis.repr_self, Finsupp.single_eq_of_ne hne.symm]
  refine ⟨?_, ?_, ?_⟩
  · exact (MvPolynomial.isHomogeneous_X_pow (R := ℚ) (e k₀) 3).totalDegree fun h0' ↦ by
      have h := congrArg (MvPolynomial.eval (fun _ : b.support ↦ (1 : ℚ))) h0'
      rw [map_pow, MvPolynomial.eval_X, one_pow, map_zero] at h; exact one_ne_zero h
  · intro hanti
    have hev := congrArg (MvPolynomial.eval (b.fundamentalWeightBasis.repr ω₀)) hanti
    rw [b.eval_weylPolyEquiv_ofIdx, map_neg] at hev
    have hfix : P.reflection (e k₁).1 ω₀ = ω₀ := by
      have href := b.reflection_fundamentalWeightBasis (e k₀) (e k₁)
      simp only [hne, ↓reduceIte, sub_zero] at href; exact href
    rw [hfix, map_pow, MvPolynomial.eval_X, h0, one_pow] at hev; norm_num at hev
  · intro c hc
    have hev := congrArg (MvPolynomial.eval (b.fundamentalWeightBasis.repr ω₀)) hc
    rw [weylDimPoly_rationalBase_A_two] at hev
    simp only [map_pow, map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X] at hev
    change (b.fundamentalWeightBasis.repr ω₀ (e k₀)) ^ 3 =
      c * (1 / 2 * b.fundamentalWeightBasis.repr ω₀ (e k₀) *
        b.fundamentalWeightBasis.repr ω₀ (e k₁) *
        (b.fundamentalWeightBasis.repr ω₀ (e k₀) + b.fundamentalWeightBasis.repr ω₀ (e k₁))) at hev
    rw [h0, h1] at hev; norm_num at hev

/-- Non-vacuity witness for regular-representation invariants on `S₃ = Perm (Fin 3)` over `ℚ`. -/
theorem invariants_leftRegular_perm_three_witness :
    Module.finrank ℚ (Representation.leftRegular ℚ (Equiv.Perm (Fin 3))).invariants = 1 ∧
      ∀ x : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)),
        (∑ g : Equiv.Perm (Fin 3), x.coeff g) = 0 →
        x ∈ (Representation.leftRegular ℚ (Equiv.Perm (Fin 3))).invariants → x = 0 := by
  refine ⟨Representation.finrank_invariants_of_intertwining_leftRegular
    (LinearEquiv.refl ℚ _) (fun _ _ ↦ rfl), fun x haug hx ↦ ?_⟩
  let aug : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) →ₗ[ℚ] ℚ :=
    { toFun := fun y ↦ ∑ g : Equiv.Perm (Fin 3), y.coeff g
      map_add' := fun y z ↦ by
        simp_rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Finset.sum_add_distrib
      map_smul' := fun c y ↦ by
        simp_rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact (Finset.mul_sum ..).symm }
  exact Representation.eq_zero_of_mem_invariants_of_notMem_of_intertwining_leftRegular
    (LinearEquiv.refl ℚ _) (fun _ _ ↦ rfl) (fun g ↦ Representation.leftRegular_regularSum g)
    Representation.regularSum_ne_zero
    (show Representation.regularSum ℚ (Equiv.Perm (Fin 3)) ∉ LinearMap.ker aug by
      change ∑ g : Equiv.Perm (Fin 3),
        (Representation.regularSum ℚ (Equiv.Perm (Fin 3))).coeff g ≠ 0; simp)
    haug hx

end TauCeti.DynkinType
