module

public import PaperLib.GroupTheory.SpecificGroups.HypergeometricGroup
public import PaperLib.GroupTheory.ArithmeticHypergeometric.Defs

import PaperLib.LinearAlgebra.Matrix.CompanionInvariantSubspace
import Mathlib.LinearAlgebra.Matrix.Integer
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Levelt Rigidity and the Beukers–Heckman Symplectic–Orthogonal Dichotomy

Joint centralizer rigidity, Levelt conjugacy rigidity, invariant bilinear form existence and
projective uniqueness, and the symplectic–orthogonal sign dichotomy with integral polarization for
hypergeometric monodromy groups $\mathcal{H}_{d+1}(f, g) \le \mathrm{GL}_{d+1}(R)$.

## Main declarations

- `Matrix.eq_last_smul_one_of_commute_companion`,
  `Matrix.existsUnique_smul_one_of_commute_companion`
- `Matrix.leveltObservabilityMatrix`, `Matrix.leveltObservabilityMatrix_apply`,
  `Matrix.leveltObservabilityMatrix_mulVec`, `Matrix.ne_zero_and_isUnit_leveltObservabilityMatrix`,
  `Matrix.leveltObservabilityGL`, `Matrix.existsUnique_conj_companion_of_sub_eq_vecMulVec`
- `Matrix.hypergeometricGroup_le_formIsometrySubgroup_iff`,
  `Matrix.isUnit_of_hypergeometricGroup_le_formIsometrySubgroup`,
  `Matrix.det_ne_zero_of_hypergeometricGroup_le_formIsometrySubgroup`,
  `Matrix.existsUnique_smul_of_hypergeometricGroup_le_formIsometrySubgroup`,
  `Matrix.exists_ne_zero_hypergeometricGroup_le_formIsometrySubgroup_iff`
- `Matrix.coeff_zero_eq_or_eq_neg_of_hypergeometricGroup_le_formIsometrySubgroup`,
  `Matrix.coeff_zero_eq_one_or_neg_one_of_hypergeometricGroup_le_formIsometrySubgroup`,
  `Matrix.transpose_eq_neg_of_hypergeometricGroup_le_formIsometrySubgroup`,
  `Matrix.alternating_and_even_of_hypergeometricGroup_le_formIsometrySubgroup`,
  `Matrix.transpose_eq_self_of_hypergeometricGroup_le_formIsometrySubgroup`,
  `Matrix.isUnit_coeff_zero_of_monic_of_isSignReciprocal`,
  `Matrix.exists_int_form_of_isCoprime_rat_of_isSignReciprocal`
- `Matrix.exists_ne_zero_invariant_form_quinticMirror_rat`,
  `Matrix.not_exists_ne_zero_invariant_form_nonReciprocal_rat`
-/

public section


open PaperLib PaperLib.Matrix
open Polynomial

namespace Matrix

/-! ### Levelt observability matrix and commutative-ring form invariance -/
section Semiring
variable {R : Type*} [Semiring R]
/-- The $n \times n$ Levelt observability matrix attached to `A : Matrix (Fin n) (Fin n) R` and
covector `v : Fin n → R`, whose $k$-th row is `v ᵥ* (A ^ k.1)`. -/
def leveltObservabilityMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    Matrix (Fin n) (Fin n) R := Matrix.of fun k j ↦ (v ᵥ* (A ^ k.1)) j

/-- Definitional unfolding of `Matrix.leveltObservabilityMatrix`. -/
lemma leveltObservabilityMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    leveltObservabilityMatrix A v = Matrix.of fun k j ↦ (v ᵥ* (A ^ k.1)) j := (rfl)

/-- Entrywise evaluation of `Matrix.leveltObservabilityMatrix A v`: its `(k, j)`-entry is
`(v ᵥ* (A ^ k.1)) j`. -/
@[simp, grind =]
lemma leveltObservabilityMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R)
    (k j : Fin n) : leveltObservabilityMatrix A v k j = (v ᵥ* (A ^ k.1)) j := (rfl)

/-- Action of `Matrix.leveltObservabilityMatrix A v` on a column vector `x`: its `k`-th coordinate
is `v ⬝ᵥ ((A ^ k.1) *ᵥ x)`. -/
@[simp]
theorem leveltObservabilityMatrix_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (v x : Fin n → R)
    (k : Fin n) : (leveltObservabilityMatrix A v *ᵥ x) k = v ⬝ᵥ ((A ^ k.1) *ᵥ x) := by
  rw [mulVec, dotProduct, dotProduct_mulVec]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [leveltObservabilityMatrix_apply]
end Semiring

section CommSemiring
variable {R : Type*} [CommSemiring R]
/-- Automatic constant-term invertibility: if `p` is monic of degree `d + 1` over a commutative
semiring and $(d + 1, \varepsilon)$-sign-reciprocal, then `p.coeff 0` is a unit. -/
theorem isUnit_coeff_zero_of_monic_of_isSignReciprocal {d : ℕ} {ε : R} {p : R[X]} (hp : p.Monic)
    (hpdeg : p.degree = (d + 1 : ℕ)) (hsr : p.IsSignReciprocal (d + 1) ε) : IsUnit (p.coeff 0) :=
  hsr.isUnit_coeff_zero (by rw [← natDegree_eq_of_degree_eq_some hpdeg, coeff_natDegree, hp])
end CommSemiring

section CommRing
variable {R : Type*} [CommRing R]
/-- Over any commutative ring `R`, `Matrix.hypergeometricGroup d f g hf hg` preserves a Gram matrix
`Q` if and only if both companion generators `companionGL d f hf` and `companionGL d g hg` belong
to `Matrix.GeneralLinearGroup.formIsometrySubgroup Q`. -/
@[simp, grind =]
theorem hypergeometricGroup_le_formIsometrySubgroup_iff {d : ℕ} {f g : R[X]}
    (hf : IsUnit (f.coeff 0)) (hg : IsUnit (g.coeff 0))
    {Q : Matrix (Fin (d + 1)) (Fin (d + 1)) R} :
    hypergeometricGroup d f g hf hg ≤ GeneralLinearGroup.formIsometrySubgroup Q ↔
      companionGL d f hf ∈ GeneralLinearGroup.formIsometrySubgroup Q ∧
        companionGL d g hg ∈ GeneralLinearGroup.formIsometrySubgroup Q := by
  rw [hypergeometricGroup_def, Subgroup.closure_le, Set.pair_subset_iff]; rfl
end CommRing

/-! ### Scalar joint centralizer, Levelt rigidity, invariant forms, and sign dichotomy -/
section Field
variable {K : Type*} [Field K]
local notation "Mat" d => Matrix (Fin (d + 1)) (Fin (d + 1)) K
local notation "GLd" d => GL (Fin (d + 1)) K
private lemma ne_of_isCoprime_of_degree_eq_succ {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hfdeg : f.degree = (d + 1 : ℕ)) : f ≠ g := fun h ↦
  Nat.succ_ne_zero d (WithBot.coe_inj.mp
    (hfdeg.symm.trans (degree_eq_zero_of_isUnit (isCoprime_self.mp (h ▸ hcop)))))

private lemma coeff_top_eq_one {d : ℕ} {p : K[X]} (hp : p.Monic)
    (hpdeg : p.degree = (d + 1 : ℕ)) : p.coeff (d + 1) = 1 :=
  natDegree_eq_of_degree_eq_some hpdeg ▸ hp.coeff_natDegree

private lemma isCompanionIrreducible_of_isCoprime {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ)) : IsCompanionIrreducible (d + 1) f g :=
  (isCompanionIrreducible_iff_isCoprime_of_ne hf hfdeg hg hgdeg
    (ne_of_isCoprime_of_degree_eq_succ hcop hfdeg)).mpr hcop

private lemma isJointCompanionInvariant_ker {d : ℕ} {f g : K[X]} {M A₁ B₁ : Mat d}
    (hf : A₁ * M = M * companion (d + 1) f) (hg : B₁ * M = M * companion (d + 1) g) :
    IsJointCompanionInvariant (d + 1) f g (LinearMap.ker M.mulVecLin) :=
  isJointCompanionInvariant_iff.mpr
    ⟨fun x hx ↦ by
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
      rw [mulVec_mulVec, ← hf, ← mulVec_mulVec, hx, mulVec_zero],
     fun x hx ↦ by
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
      rw [mulVec_mulVec, ← hg, ← mulVec_mulVec, hx, mulVec_zero]⟩

/-- Over any field `K`, every matrix `T` commuting with `companion (d + 1) f` and
`companion (d + 1) g` for coprime monic `f, g` of degree `d + 1` equals `T_d,d • 1`. -/
theorem eq_last_smul_one_of_commute_companion {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ)) {T : Mat d}
    (hTf : T * companion (d + 1) f = companion (d + 1) f * T)
    (hTg : T * companion (d + 1) g = companion (d + 1) g * T) :
    T = T (Fin.last d) (Fin.last d) • 1 := by
  set w : Fin (d + 1) → K := fun i ↦ g.coeff i.1 - f.coeff i.1
  have hw_ne : w ≠ 0 := fun hw ↦ by
    have hsub : companion (d + 1) f - companion (d + 1) g = 0 := by
      rw [companion_sub_companion,
        show (fun i : Fin (d + 1) ↦ g.coeff i.1 - f.coeff i.1) = w from rfl, hw, zero_vecMulVec]
    exact ne_of_isCoprime_of_degree_eq_succ hcop hfdeg
      (by rw [← charpoly_companion hf hfdeg, ← charpoly_companion hg hgdeg, sub_eq_zero.mp hsub])
  have hTdiff : T * (companion (d + 1) f - companion (d + 1) g) =
      (companion (d + 1) f - companion (d + 1) g) * T := by rw [mul_sub, sub_mul, hTf, hTg]
  rw [companion_sub_companion] at hTdiff
  have hTw : T *ᵥ w = T (Fin.last d) (Fin.last d) • w := by
    have hev := congrArg (· *ᵥ Pi.single (Fin.last d) (1 : K)) hTdiff
    rw [← mulVec_mulVec, ← mulVec_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
      single_dotProduct, one_mul, Pi.single_eq_same, MulOpposite.op_one, one_smul,
      single_dotProduct, one_mul, mulVec_single_one] at hev
    exact hev.trans (funext fun i ↦ mul_comm (w i) (T (Fin.last d) (Fin.last d)))
  set S : Mat d := T - T (Fin.last d) (Fin.last d) • 1
  have hSf : S * companion (d + 1) f = companion (d + 1) f * S := by
    simp only [S, sub_mul, mul_sub, hTf, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have hSg : S * companion (d + 1) g = companion (d + 1) g * S := by
    simp only [S, sub_mul, mul_sub, hTg, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  let W : Submodule K (Fin (d + 1) → K) := LinearMap.ker S.mulVecLin
  have hW_inv := isJointCompanionInvariant_ker hSf.symm hSg.symm
  have hwW : w ∈ W := by
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, hTw, sub_self]
  have hW_ne_bot : W ≠ ⊥ := fun hbot ↦ hw_ne ((Submodule.eq_bot_iff W).mp hbot w hwW)
  have hirr := isCompanionIrreducible_of_isCoprime hcop hf hfdeg hg hgdeg
  exact sub_eq_zero.mp ((LinearEquiv.map_eq_zero_iff toLin').mp (toLin'_apply' S ▸
    LinearMap.ker_eq_top.mp (((isCompanionIrreducible_iff_forall.mp hirr) W hW_inv).resolve_left
      hW_ne_bot)))

/-- Unique scalar witness for a matrix commuting with a coprime monic companion pair over any
field `K`. -/
theorem existsUnique_smul_one_of_commute_companion {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ)) {T : Mat d}
    (hTf : T * companion (d + 1) f = companion (d + 1) f * T)
    (hTg : T * companion (d + 1) g = companion (d + 1) g * T) :
    ∃! c : K, T = c • 1 := by
  refine ⟨T (Fin.last d) (Fin.last d),
    eq_last_smul_one_of_commute_companion hcop hf hfdeg hg hgdeg hTf hTg, fun c hc ↦ ?_⟩
  have hlast := congrFun (congrFun hc (Fin.last d)) (Fin.last d)
  rwa [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, eq_comm] at hlast

private lemma leveltObservabilityMatrix_mul {d : ℕ} {f : K[X]}
    (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    {A : Mat d} (hA : A.charpoly = f) (v : Fin (d + 1) → K) :
    leveltObservabilityMatrix A v * A =
      (companion (d + 1) f)ᵀ * leveltObservabilityMatrix A v := by
  have hrow_pow : ∀ k : Fin (d + 1),
      (leveltObservabilityMatrix A v * A) k = v ᵥ* (A ^ (k.1 + 1)) := fun k ↦ by
    change vecMul (leveltObservabilityMatrix A v k) A = _
    rw [funext fun m ↦ leveltObservabilityMatrix_apply A v k m, vecMul_vecMul, ← pow_succ]
  ext k j; rw [congrFun (hrow_pow k) j]
  refine Fin.lastCases ?_ (fun r ↦ ?_) k
  · have hch : Polynomial.aeval A f = 0 := hA ▸ aeval_self_charpoly A
    have hf_eq : f = X ^ (d + 1) + ∑ i : Fin (d + 1), C (f.coeff i.1) * X ^ i.1 := by
      conv_lhs => rw [← charpoly_companion hf hfdeg, charpoly_companion_eq]
    have hpow : A ^ (d + 1) = -∑ i : Fin (d + 1), f.coeff i.1 • (A ^ i.1) := by
      conv_lhs at hch => rw [hf_eq]
      rw [map_add, map_pow, aeval_X, map_sum] at hch
      have hsum : (∑ x : Fin (d + 1), (Polynomial.aeval A) (C (f.coeff x.1) * X ^ x.1)) =
          ∑ i : Fin (d + 1), f.coeff i.1 • (A ^ i.1) := Finset.sum_congr rfl fun i _ ↦ by
        rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul]
      exact eq_neg_of_add_eq_zero_left (hsum ▸ hch)
    rw [Fin.val_last, hpow, Matrix.mul_apply,
      show ∑ i : Fin (d + 1), (companion (d + 1) f)ᵀ (Fin.last d) i *
          leveltObservabilityMatrix A v i j = ∑ i : Fin (d + 1), -f.coeff i.1 * (v ᵥ* (A ^ i.1)) j
        from Finset.sum_congr rfl fun i _ ↦ by
          rw [transpose_apply, companion_last_apply, leveltObservabilityMatrix_apply]]
    simp only [vecMul_neg, Pi.neg_apply, vecMul_sum, Finset.sum_apply, vecMul_smul, Pi.smul_apply,
      smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
  · rw [Fin.val_castSucc, Matrix.mul_apply, Fintype.sum_eq_single r.succ]
    · rw [transpose_apply, companion_castSucc_apply, ite_eq_left rfl, one_mul,
        leveltObservabilityMatrix_apply, Fin.val_succ]
    · intro i hi; rw [transpose_apply, companion_castSucc_apply, ite_eq_right hi, zero_mul]

/-- Over a field `K`, if `A, B` have coprime monic characteristic polynomials `f, g` of degree
`d + 1` and `A - B = vecMulVec u v`, then `u ≠ 0`, `v ≠ 0`, and `leveltObservabilityMatrix A v`
is invertible. -/
theorem ne_zero_and_isUnit_leveltObservabilityMatrix {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    {A B : Mat d} {u v : Fin (d + 1) → K}
    (hA : A.charpoly = f) (hB : B.charpoly = g) (hAB : A - B = vecMulVec u v) :
    u ≠ 0 ∧ v ≠ 0 ∧ IsUnit (leveltObservabilityMatrix A v) := by
  have hfg_ne : f ≠ g := ne_of_isCoprime_of_degree_eq_succ hcop hfdeg
  have huv_ne : vecMulVec u v ≠ 0 := hAB ▸ sub_ne_zero.mpr fun h ↦ hfg_ne (by rw [← hA, ← hB, h])
  refine ⟨fun hu0 ↦ huv_ne (by rw [hu0, zero_vecMulVec]),
    fun hv0 ↦ huv_ne (by rw [hv0, vecMulVec_zero]), ?_⟩
  rw [← mulVec_injective_iff_isUnit]
  set W : Submodule K (Fin (d + 1) → K) := LinearMap.ker (leveltObservabilityMatrix A v).mulVecLin
  have hker : W = ⊥ := by_contra fun hne_bot ↦ by
    have hWA : ∀ x ∈ W, A.mulVecLin x ∈ W := fun x hx ↦ by
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
      rw [mulVecLin_apply, mulVec_mulVec, leveltObservabilityMatrix_mul hf hfdeg hA v,
        ← mulVec_mulVec, hx, mulVec_zero]
    have hAB_W : ∀ x ∈ W, B *ᵥ x = A *ᵥ x := fun x hx ↦ by
      have hx0 : v ⬝ᵥ x = 0 := by
        have h0 := congrFun (LinearMap.mem_ker.mp hx) 0
        rwa [mulVecLin_apply, leveltObservabilityMatrix_mulVec, Fin.val_zero, pow_zero,
          one_mulVec, Pi.zero_apply] at h0
      have hsub : (A - B) *ᵥ x = 0 := by
        rw [hAB, vecMulVec_mulVec, hx0, MulOpposite.op_zero, zero_smul]
      exact (sub_eq_zero.mp (sub_mulVec A B x ▸ hsub)).symm
    have hWB : ∀ x ∈ W, B.mulVecLin x ∈ W := fun x hx ↦ by
      rw [mulVecLin_apply, hAB_W x hx]; exact hWA x hx
    have hrest_eq : A.mulVecLin.restrict hWA = B.mulVecLin.restrict hWB := by
      ext ⟨x, hx⟩ i; exact (congrFun (hAB_W x hx) i).symm
    set h := (A.mulVecLin.restrict hWA).charpoly
    have hdvd_f : h ∣ f := by
      rw [← hA, ← charpoly_mulVecLin A,
        LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W A.mulVecLin hWA]
      exact dvd_mul_right _ _
    have hdvd_g : h ∣ g := by
      rw [← hB, ← charpoly_mulVecLin B,
        LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W B.mulVecLin hWB, ← hrest_eq]
      exact dvd_mul_right _ _
    exact hne_bot <| Submodule.finrank_eq_zero.mp <| (LinearMap.charpoly_natDegree _).symm.trans
      (natDegree_eq_zero_of_isUnit (hcop.isUnit_of_dvd' hdvd_f hdvd_g))
  exact LinearMap.ker_eq_bot.mp hker

/-- General-linear lift of `Matrix.leveltObservabilityMatrix A v` in `GL (Fin (d + 1)) K` under the
hypotheses of Levelt rigidity. -/
noncomputable def leveltObservabilityGL {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    {A B : Mat d} {u v : Fin (d + 1) → K}
    (hA : A.charpoly = f) (hB : B.charpoly = g) (hAB : A - B = vecMulVec u v) : GLd d :=
  (ne_zero_and_isUnit_leveltObservabilityMatrix hcop hf hfdeg hA hB hAB).2.2.unit

/-- Definitional unfolding of `Matrix.leveltObservabilityGL`. -/
lemma leveltObservabilityGL_def {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    {A B : Mat d} {u v : Fin (d + 1) → K}
    (hA : A.charpoly = f) (hB : B.charpoly = g) (hAB : A - B = vecMulVec u v) :
    leveltObservabilityGL hcop hf hfdeg hA hB hAB =
      (ne_zero_and_isUnit_leveltObservabilityMatrix hcop hf hfdeg hA hB hAB).2.2.unit := (rfl)

/-- Underlying matrix coercion of `Matrix.leveltObservabilityGL` equals
`Matrix.leveltObservabilityMatrix A v`. -/
@[simp, grind =]
theorem coe_leveltObservabilityGL {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    {A B : Mat d} {u v : Fin (d + 1) → K}
    (hA : A.charpoly = f) (hB : B.charpoly = g) (hAB : A - B = vecMulVec u v) :
    (leveltObservabilityGL hcop hf hfdeg hA hB hAB : Mat d) = leveltObservabilityMatrix A v := (rfl)

private lemma leveltObservabilityMatrix_mul_of_conj_companion {d : ℕ} {f : K[X]}
    {A : Mat d} {v : Fin (d + 1) → K} {M : GLd d}
    (hMv : (M : Mat d)ᵀ *ᵥ v = Pi.single (Fin.last d) 1)
    (hMA : (↑M⁻¹ : Mat d) * A * (M : Mat d) = companion (d + 1) f) :
    leveltObservabilityMatrix A v * (M : Mat d) =
      leveltObservabilityMatrix (companion (d + 1) f) (Pi.single (Fin.last d) 1) := by
  have hAM : A * (M : Mat d) = (M : Mat d) * companion (d + 1) f :=
    M.inv_mul_eq_iff_eq_mul.mp (by rwa [← Matrix.mul_assoc])
  have hpow : ∀ k : ℕ, A ^ k * (M : Mat d) = (M : Mat d) * companion (d + 1) f ^ k := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAM, Matrix.mul_assoc, ← pow_succ']
  have hvM : v ᵥ* (M : Mat d) = Pi.single (Fin.last d) 1 := by rwa [← mulVec_transpose]
  ext k j
  have hrow : (leveltObservabilityMatrix A v * (M : Mat d)) k = v ᵥ* (A ^ k.1 * (M : Mat d)) := by
    change vecMul (leveltObservabilityMatrix A v k) (M : Mat d) = _
    rw [funext fun m ↦ leveltObservabilityMatrix_apply A v k m, vecMul_vecMul]
  rw [congrFun hrow j, hpow k.1, ← vecMul_vecMul, hvM, leveltObservabilityMatrix_apply]

/-- **Beukers–Heckman Levelt Rigidity**: for coprime monic `f, g : K[X]` of degree `d + 1` with
`A.charpoly = f`, `B.charpoly = g`, and `A - B = vecMulVec u v`, a unique `P : GL (Fin (d + 1)) K`
satisfies `Pᵀ *ᵥ v = e_d` and conjugates `(A, B)` to `(companion f, companion g)`. -/
theorem existsUnique_conj_companion_of_sub_eq_vecMulVec {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ)) (hg : g.Monic)
    (hgdeg : g.degree = (d + 1 : ℕ)) {A B : Mat d} {u v : Fin (d + 1) → K}
    (hA : A.charpoly = f) (hB : B.charpoly = g) (hAB : A - B = vecMulVec u v) :
    ∃! P : GLd d,
      (P : Mat d)ᵀ *ᵥ v = Pi.single (Fin.last d) 1 ∧
      (↑P⁻¹ : Mat d) * A * (P : Mat d) = companion (d + 1) f ∧
      (↑P⁻¹ : Mat d) * B * (P : Mat d) = companion (d + 1) g := by
  let ΦGL : GLd d := leveltObservabilityGL hcop hf hfdeg hA hB hAB
  let Φ₀GL : GLd d := leveltObservabilityGL hcop hf hfdeg
    (charpoly_companion hf hfdeg) (charpoly_companion hg hgdeg) (companion_sub_companion d f g)
  let P : GLd d := ΦGL⁻¹ * Φ₀GL
  have hΦ_eq : (ΦGL : Mat d) = leveltObservabilityMatrix A v :=
    coe_leveltObservabilityGL hcop hf hfdeg hA hB hAB
  have hΦ₀_eq : (Φ₀GL : Mat d) =
      leveltObservabilityMatrix (companion (d + 1) f) (Pi.single (Fin.last d) 1) :=
    coe_leveltObservabilityGL hcop hf hfdeg (charpoly_companion hf hfdeg)
      (charpoly_companion hg hgdeg) (companion_sub_companion d f g)
  have hP_val : (P : Mat d) = (↑ΦGL⁻¹ : Mat d) * (Φ₀GL : Mat d) := rfl
  have hP_inv : (↑P⁻¹ : Mat d) = (↑Φ₀GL⁻¹ : Mat d) * (ΦGL : Mat d) := by
    have hinv : P⁻¹ = Φ₀GL⁻¹ * ΦGL := by
      change (ΦGL⁻¹ * Φ₀GL)⁻¹ = Φ₀GL⁻¹ * ΦGL; rw [_root_.mul_inv_rev, inv_inv]
    rw [hinv, Units.val_mul]
  have hΦP : leveltObservabilityMatrix A v * (P : Mat d) =
      leveltObservabilityMatrix (companion (d + 1) f) (Pi.single (Fin.last d) 1) := by
    rw [← hΦ_eq, ← hΦ₀_eq, hP_val, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have hPv : (P : Mat d)ᵀ *ᵥ v = Pi.single (Fin.last d) 1 := by
    rw [mulVec_transpose]; ext j
    have h0 := congrFun (congrFun hΦP (0 : Fin (d + 1))) j
    have hlhs : (leveltObservabilityMatrix A v * (P : Mat d)) 0 j = (v ᵥ* (P : Mat d)) j := by
      change (vecMul (leveltObservabilityMatrix A v 0) (P : Mat d)) j = _
      rw [show leveltObservabilityMatrix A v 0 = v from
        funext fun m ↦ by rw [leveltObservabilityMatrix_apply, Fin.val_zero, pow_zero, vecMul_one]]
    rwa [hlhs, leveltObservabilityMatrix_apply, Fin.val_zero, pow_zero, vecMul_one] at h0
  have hPA : (↑P⁻¹ : Mat d) * A * (P : Mat d) = companion (d + 1) f := by
    have h1 := leveltObservabilityMatrix_mul hf hfdeg hA v
    have h2 := leveltObservabilityMatrix_mul hf hfdeg (charpoly_companion hf hfdeg)
      (Pi.single (Fin.last d) 1)
    have hcancel : (ΦGL : Mat d) * ((↑ΦGL⁻¹ : Mat d) * (Φ₀GL : Mat d)) = (Φ₀GL : Mat d) := by
      rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    rw [hP_inv, hP_val]
    calc (↑Φ₀GL⁻¹ : Mat d) * (ΦGL : Mat d) * A * ((↑ΦGL⁻¹ : Mat d) * (Φ₀GL : Mat d))
        = (↑Φ₀GL⁻¹ : Mat d) * ((ΦGL : Mat d) * A) *
            (↑ΦGL⁻¹ : Mat d) * (Φ₀GL : Mat d) := by simp only [Matrix.mul_assoc]
      _ = (↑Φ₀GL⁻¹ : Mat d) * ((companion (d + 1) f)ᵀ * (Φ₀GL : Mat d)) := by
          rw [hΦ_eq, h1, ← hΦ_eq]; simp only [Matrix.mul_assoc, hcancel]
      _ = companion (d + 1) f := by
          rw [hΦ₀_eq, ← h2, ← hΦ₀_eq, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hPB : (↑P⁻¹ : Mat d) * B * (P : Mat d) = companion (d + 1) g := by
    set B' := (↑P⁻¹ : Mat d) * B * (P : Mat d)
    set u' : Fin (d + 1) → K := (↑P⁻¹ : Mat d) *ᵥ u
    have hvP : v ᵥ* (P : Mat d) = Pi.single (Fin.last d) 1 := by rwa [← mulVec_transpose]
    have hdiff : companion (d + 1) f - B' = vecMulVec u' (Pi.single (Fin.last d) 1) := by
      calc companion (d + 1) f - B'
          = (↑P⁻¹ : Mat d) * (A - B) * (P : Mat d) := by
            rw [← hPA]; simp only [B', mul_sub, sub_mul]
        _ = vecMulVec u' (Pi.single (Fin.last d) 1) := by
            rw [hAB, mul_vecMulVec, vecMulVec_mul, hvP]
    let g' : K[X] := X ^ (d + 1) + ∑ i : Fin (d + 1), C (f.coeff i.1 + u' i) * X ^ i.1
    have hB'_eq : B' = companion (d + 1) g' := by
      rw [show B' = companion (d + 1) f - vecMulVec u' (Pi.single (Fin.last d) 1) by
        rw [← hdiff, sub_sub_cancel]]
      ext i j; refine Fin.lastCases ?_ (fun r ↦ ?_) j
      · rw [Matrix.sub_apply, companion_last_apply, vecMulVec_apply, Pi.single_eq_same, mul_one,
          companion_last_apply]
        have hg'_coeff : g'.coeff i.1 = f.coeff i.1 + u' i := by
          simp only [g', coeff_add, coeff_X_pow, ite_eq_right i.2.ne, zero_add,
            coeff_sum_fin_C_mul_X_pow, dite_eq_left i.2]
        rw [hg'_coeff]; ring
      · rw [Matrix.sub_apply, companion_castSucc_apply, vecMulVec_apply,
          Pi.single_eq_of_ne (Fin.castSucc_lt_last r).ne, mul_zero, sub_zero,
          companion_castSucc_apply]
    have hg'_coeff_top : g'.coeff (d + 1) = 1 := by
      simp only [g', coeff_add, coeff_X_pow, ↓reduceIte, coeff_sum_fin_C_mul_X_pow,
        dite_eq_right (Nat.lt_irrefl _), add_zero]
    have hg'_deg : g'.degree ≤ (d + 1 : ℕ) := by
      refine (degree_add_le _ _).trans (max_le (degree_X_pow_le _) ?_)
      refine (degree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ (degree_mul_le _ _).trans ?_)
      refine (add_le_add degree_C_le (degree_X_pow_le _)).trans ?_
      rw [zero_add]; exact WithBot.coe_le_coe.mpr i.2.le
    rw [hB'_eq, ← charpoly_companion_of_coeff hg'_coeff_top hg'_deg, ← hB'_eq]
    rw [show B' = (↑P⁻¹ : Mat d) * B * (P : Mat d) from rfl, coe_units_inv,
      charpoly_units_conj' P B, hB]
  refine ⟨P, ⟨hPv, hPA, hPB⟩, fun M ⟨hMv, hMA, _⟩ ↦ ?_⟩
  have hΦM := leveltObservabilityMatrix_mul_of_conj_companion hMv hMA
  ext i j
  have hMeq : (M : Mat d) = (P : Mat d) := by
    rw [← Matrix.one_mul (M : Mat d), ← Units.inv_mul ΦGL, Matrix.mul_assoc, hΦ_eq, hΦM, ← hΦ₀_eq,
      ← hP_val]
  exact congrFun (congrFun hMeq i) j

/-- Every nonzero Gram matrix `Q` preserved by `hypergeometricGroup d f g hf0 hg0` for coprime
monic `f, g : K[X]` of degree `d + 1` is invertible (`IsUnit Q`). -/
theorem isUnit_of_hypergeometricGroup_le_formIsometrySubgroup {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ)) (hg : g.Monic)
    (hgdeg : g.degree = (d + 1 : ℕ)) (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0))
    {Q : Mat d} (hQ_ne : Q ≠ 0)
    (hQ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q) :
    IsUnit Q := by
  obtain ⟨hQf, hQg⟩ := (hypergeometricGroup_le_formIsometrySubgroup_iff hf0 hg0).mp hQ
  have hAf := GeneralLinearGroup.inv_transpose_mul_eq_mul_of_mem_formIsometrySubgroup hQf
  have hBg := GeneralLinearGroup.inv_transpose_mul_eq_mul_of_mem_formIsometrySubgroup hQg
  rw [coe_companionGL] at hAf hBg
  rw [← mulVec_injective_iff_isUnit]
  let W : Submodule K (Fin (d + 1) → K) := LinearMap.ker Q.mulVecLin
  have hW_inv := isJointCompanionInvariant_ker hAf hBg
  have hW_ne_top : W ≠ ⊤ := fun htop ↦
    hQ_ne ((LinearEquiv.map_eq_zero_iff toLin').mp (toLin'_apply' Q ▸ LinearMap.ker_eq_top.mp htop))
  have hirr := isCompanionIrreducible_of_isCoprime hcop hf hfdeg hg hgdeg
  exact LinearMap.ker_eq_bot.mp
    (((isCompanionIrreducible_iff_forall.mp hirr) W hW_inv).resolve_right hW_ne_top)

/-- Over any field `K`, every nonzero Gram matrix `Q` preserved by `hypergeometricGroup` for
coprime monic `f, g : K[X]` of degree `d + 1` satisfies `Q.det ≠ 0`. -/
theorem det_ne_zero_of_hypergeometricGroup_le_formIsometrySubgroup {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ)) (hg : g.Monic)
    (hgdeg : g.degree = (d + 1 : ℕ)) (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0))
    {Q : Mat d} (hQ_ne : Q ≠ 0)
    (hQ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q) :
    Q.det ≠ 0 :=
  ((isUnit_iff_isUnit_det Q).mp
    (isUnit_of_hypergeometricGroup_le_formIsometrySubgroup hcop hf hfdeg hg hgdeg hf0 hg0 hQ_ne
      hQ)).ne_zero

private lemma commute_inv_mul_of_mem_formIsometrySubgroup {d : ℕ}
    {Q₁ : GLd d} {Q₂ : Mat d} {g : GLd d}
    (hg₁ : g ∈ GeneralLinearGroup.formIsometrySubgroup (Q₁ : Mat d))
    (hg₂ : g ∈ GeneralLinearGroup.formIsometrySubgroup Q₂) :
    ((↑Q₁⁻¹ : Mat d) * Q₂) * (g : Mat d) = (g : Mat d) * ((↑Q₁⁻¹ : Mat d) * Q₂) := by
  have h₁ := GeneralLinearGroup.inv_transpose_mul_eq_mul_of_mem_formIsometrySubgroup hg₁
  have h₂ := GeneralLinearGroup.inv_transpose_mul_eq_mul_of_mem_formIsometrySubgroup hg₂
  have hQ₂g : Q₂ * (g : Mat d) = (Q₁ : Mat d) * (g : Mat d) * (↑Q₁⁻¹ : Mat d) * Q₂ := by
    rw [← h₂, ← h₁]
    calc ((g⁻¹ : GLd d) : Mat d)ᵀ * Q₂
        = ((g⁻¹ : GLd d) : Mat d)ᵀ * ((Q₁ : Mat d) * (↑Q₁⁻¹ : Mat d)) * Q₂ := by
          rw [Units.mul_inv, Matrix.mul_one]
      _ = ((g⁻¹ : GLd d) : Mat d)ᵀ * (Q₁ : Mat d) * (↑Q₁⁻¹ : Mat d) * Q₂ := by
          simp only [Matrix.mul_assoc]
  calc ((↑Q₁⁻¹ : Mat d) * Q₂) * (g : Mat d)
      = (↑Q₁⁻¹ : Mat d) * ((Q₁ : Mat d) * (g : Mat d) * (↑Q₁⁻¹ : Mat d) * Q₂) := by
        rw [Matrix.mul_assoc, hQ₂g]
    _ = (g : Mat d) * ((↑Q₁⁻¹ : Mat d) * Q₂) := by
        simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Over any field `K`, for coprime monic `f, g : K[X]` of degree `d + 1`, any invariant form `Q₂`
is a unique scalar multiple of any nonzero invariant form `Q₁`. -/
theorem existsUnique_smul_of_hypergeometricGroup_le_formIsometrySubgroup {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ)) (hg : g.Monic)
    (hgdeg : g.degree = (d + 1 : ℕ)) (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0))
    {Q₁ Q₂ : Mat d} (hQ₁_ne : Q₁ ≠ 0)
    (hQ₁ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q₁)
    (hQ₂ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q₂) :
    ∃! c : K, Q₂ = c • Q₁ := by
  let Q₁GL : GLd d := (isUnit_of_hypergeometricGroup_le_formIsometrySubgroup
    hcop hf hfdeg hg hgdeg hf0 hg0 hQ₁_ne hQ₁).unit
  have hQ₁_coe : (Q₁GL : Mat d) = Q₁ := rfl
  obtain ⟨hQ₁f, hQ₁g⟩ := (hypergeometricGroup_le_formIsometrySubgroup_iff hf0 hg0).mp hQ₁
  obtain ⟨hQ₂f, hQ₂g⟩ := (hypergeometricGroup_le_formIsometrySubgroup_iff hf0 hg0).mp hQ₂
  let T : Mat d := (↑Q₁GL⁻¹ : Mat d) * Q₂
  have hTf : T * companion (d + 1) f = companion (d + 1) f * T := by
    simpa only [coe_companionGL] using commute_inv_mul_of_mem_formIsometrySubgroup hQ₁f hQ₂f
  have hTg : T * companion (d + 1) g = companion (d + 1) g * T := by
    simpa only [coe_companionGL] using commute_inv_mul_of_mem_formIsometrySubgroup hQ₁g hQ₂g
  obtain ⟨c, hc, huniq⟩ :=
    existsUnique_smul_one_of_commute_companion hcop hf hfdeg hg hgdeg hTf hTg
  refine ⟨c, ?_, fun c' hc' ↦ huniq c' ?_⟩
  · calc Q₂ = (Q₁GL : Mat d) * T := by
          simp only [T, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      _ = c • Q₁ := by rw [hQ₁_coe, hc, Matrix.mul_smul, Matrix.mul_one]
  · change T = c' • 1
    rw [show T = (↑Q₁GL⁻¹ : Mat d) * Q₂ from rfl, hc', ← hQ₁_coe, Matrix.mul_smul, Units.inv_mul]

/-- For coprime monic `f, g : K[X]` of degree `d + 1` with unit constant terms, a nonzero
`hypergeometricGroup`-invariant form exists iff `f` and `g` are `(d + 1, p(0))`-sign-reciprocal. -/
theorem exists_ne_zero_hypergeometricGroup_le_formIsometrySubgroup_iff {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ)) (hg : g.Monic)
    (hgdeg : g.degree = (d + 1 : ℕ)) (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0)) :
    (∃ Q : Mat d,
        Q ≠ 0 ∧ hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q) ↔
      f.IsSignReciprocal (d + 1) (f.coeff 0) ∧ g.IsSignReciprocal (d + 1) (g.coeff 0) := by
  have hfc := coeff_top_eq_one hf hfdeg
  have hgc := coeff_top_eq_one hg hgdeg
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, hQ_ne, hQ⟩
    let QGL : GLd d := (isUnit_of_hypergeometricGroup_le_formIsometrySubgroup
      hcop hf hfdeg hg hgdeg hf0 hg0 hQ_ne hQ).unit
    obtain ⟨hQf, hQg⟩ := (hypergeometricGroup_le_formIsometrySubgroup_iff hf0 hg0).mp hQ
    have hinv_char : ∀ {p : K[X]} (hp : p.Monic) (hpdeg : p.degree = (d + 1 : ℕ))
        (hpc : p.coeff (d + 1) = 1) (hp0 : IsUnit (p.coeff 0)),
        companionGL d p hp0 ∈ GeneralLinearGroup.formIsometrySubgroup Q →
        p.IsSignReciprocal (d + 1) (p.coeff 0) := fun {p} hp hpdeg hpc hp0 hQp ↦ by
      have hint := GeneralLinearGroup.inv_transpose_mul_eq_mul_of_mem_formIsometrySubgroup hQp
      have hconj : (↑QGL⁻¹ : Mat d) * ((companionGL d p hp0)⁻¹ : GLd d).valᵀ * (QGL : Mat d) =
          companion (d + 1) p := by
        have hQGL_eq : (QGL : Mat d) = Q := rfl
        rw [Matrix.mul_assoc, hQGL_eq, hint, ← hQGL_eq, coe_companionGL, ← Matrix.mul_assoc,
          Units.inv_mul, Matrix.one_mul]
      have hchar : (companionInv d p hp0.unit).charpoly = p := by
        rw [← coe_companionGL_inv d p hp0, ← charpoly_transpose,
          ← charpoly_units_conj' QGL (((companionGL d p hp0)⁻¹ : GLd d).valᵀ), ← coe_units_inv,
          hconj, charpoly_companion hp hpdeg]
      exact (charpoly_companionInv_eq_self_iff_isSignReciprocal hpc hpdeg.le hp0.unit
        hp0.unit_spec.symm).mp hchar
    exact ⟨hinv_char hf hfdeg hfc hf0 hQf, hinv_char hg hgdeg hgc hg0 hQg⟩
  · rintro ⟨hfsr, hgsr⟩
    set A := companionGL d f hf0
    set B := companionGL d g hg0
    let A_inv : Mat d := (↑A⁻¹ : Mat d)
    let B_inv : Mat d := (↑B⁻¹ : Mat d)
    have hinv_t : ∀ {p : K[X]} (hpc : p.coeff (d + 1) = 1) (hpdeg : p.degree = (d + 1 : ℕ))
        (hp0 : IsUnit (p.coeff 0)), p.IsSignReciprocal (d + 1) (p.coeff 0) →
        ((↑(companionGL d p hp0)⁻¹ : Mat d)ᵀ).charpoly = p := fun hpc hpdeg hp0 hsr ↦ by
      rw [charpoly_transpose, coe_companionGL_inv]
      exact (charpoly_companionInv_eq_self_iff_isSignReciprocal hpc hpdeg.le hp0.unit
        hp0.unit_spec.symm).mpr hsr
    let w : Fin (d + 1) → K := fun i ↦ g.coeff i.1 - f.coeff i.1
    let u_tilde : Fin (d + 1) → K := -(B_invᵀ *ᵥ Pi.single (Fin.last d) 1)
    let v_tilde : Fin (d + 1) → K := A_inv *ᵥ w
    have hdiff_inv : A_inv - B_inv = -vecMulVec v_tilde (Pi.single (Fin.last d) 1 ᵥ* B_inv) := by
      calc A_inv - B_inv = A_inv * ((B : Mat d) - (A : Mat d)) * B_inv := by
            rw [mul_sub, sub_mul, Matrix.mul_assoc A_inv (B : Mat d) B_inv,
              show (B : Mat d) * B_inv = 1 from Units.mul_inv B, Matrix.mul_one,
              show A_inv * (A : Mat d) = 1 from Units.inv_mul A, Matrix.one_mul]
        _ = -(A_inv * (companion (d + 1) f - companion (d + 1) g) * B_inv) := by
            rw [coe_companionGL, coe_companionGL, ← neg_sub (companion (d + 1) f),
              Matrix.mul_neg, Matrix.neg_mul]
        _ = -vecMulVec v_tilde (Pi.single (Fin.last d) 1 ᵥ* B_inv) := by
            rw [companion_sub_companion, mul_vecMulVec, vecMulVec_mul]
    have hAB_tilde : A_invᵀ - B_invᵀ = vecMulVec u_tilde v_tilde := by
      rw [← transpose_sub, hdiff_inv, transpose_neg, transpose_vecMulVec, ← mulVec_transpose,
        ← neg_vecMulVec]
    obtain ⟨P, ⟨_, hPA, hPB⟩, _⟩ := existsUnique_conj_companion_of_sub_eq_vecMulVec
      hcop hf hfdeg hg hgdeg (hinv_t hfc hfdeg hf0 hfsr) (hinv_t hgc hgdeg hg0 hgsr) hAB_tilde
    let P_mat : Mat d := (P : Mat d)
    let P_inv : Mat d := (↑P⁻¹ : Mat d)
    let Q : Mat d := P_matᵀ
    have hQ_ne : Q ≠ 0 := fun h0 ↦ zero_ne_one <| by
      have hPQ : Q * P_invᵀ = 1 := by
        change P_matᵀ * P_invᵀ = 1
        rw [← transpose_mul, show P_inv * P_mat = 1 from Units.inv_mul P, transpose_one]
      rwa [h0, Matrix.zero_mul] at hPQ
    have hmem : ∀ {X : GLd d}, P_inv * ((↑X⁻¹ : Mat d)ᵀ) * P_mat = (X : Mat d) →
        X ∈ GeneralLinearGroup.formIsometrySubgroup Q := fun {X} hPX ↦ by
      rw [GeneralLinearGroup.mem_formIsometrySubgroup_iff]
      have hPX' : ((↑X⁻¹ : Mat d)ᵀ) * P_mat = P_mat * (X : Mat d) :=
        P.inv_mul_eq_iff_eq_mul.mp (by rwa [← Matrix.mul_assoc])
      have ht := congrArg transpose hPX'
      rw [transpose_mul, transpose_mul, transpose_transpose] at ht
      change (X : Mat d)ᵀ * P_matᵀ * (X : Mat d) = P_matᵀ
      rw [← ht, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    exact ⟨Q, hQ_ne, (hypergeometricGroup_le_formIsometrySubgroup_iff hf0 hg0).mpr
      ⟨hmem hPA, hmem hPB⟩⟩

private lemma transpose_eq_self_or_neg_of_hypergeometricGroup_le {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ)) (hg : g.Monic)
    (hgdeg : g.degree = (d + 1 : ℕ)) (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0))
    {Q : Mat d} (hQ_ne : Q ≠ 0)
    (hQ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q) :
    Qᵀ = Q ∨ Qᵀ = -Q := by
  have hQt_inv : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Qᵀ :=
    fun γ hγ ↦ GeneralLinearGroup.mem_formIsometrySubgroup_iff.mpr <| by
      have ht := congrArg transpose (GeneralLinearGroup.mem_formIsometrySubgroup_iff.mp (hQ hγ))
      rwa [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at ht
  obtain ⟨c, hc, _⟩ := existsUnique_smul_of_hypergeometricGroup_le_formIsometrySubgroup
    hcop hf hfdeg hg hgdeg hf0 hg0 hQ_ne hQ hQt_inv
  have hQt : Q = (c * c) • Q := by
    calc Q = (Qᵀ)ᵀ := (transpose_transpose Q).symm
      _ = (c * c) • Q := by rw [hc, transpose_smul, hc, smul_smul]
  have hsub : (c * c - 1) • Q = 0 := by rw [sub_smul, one_smul, ← hQt, sub_self]
  rcases mul_self_eq_one_iff.mp
      (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hQ_ne)) with rfl | rfl
  · exact Or.inl (hc.trans (one_smul K Q))
  · exact Or.inr (hc.trans (neg_one_smul K Q))

private lemma h1_form_balance {d : ℕ} {f g : K[X]}
    (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0)) {Q : Mat d}
    (hQ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q) :
    vecMulVec (Pi.single (Fin.last d) 1) (hypergeometricReflVec d f g hf0 ᵥ* Q) +
      vecMulVec (Q *ᵥ hypergeometricReflVec d f g hf0) (Pi.single (Fin.last d) 1) =
    (hypergeometricReflVec d f g hf0 ⬝ᵥ (Q *ᵥ hypergeometricReflVec d f g hf0)) •
      vecMulVec (Pi.single (Fin.last d) 1) (Pi.single (Fin.last d) 1) := by
  set u := hypergeometricReflVec d f g hf0
  set ed : Fin (d + 1) → K := Pi.single (Fin.last d) 1
  have hh1 : leveltOne d f g hf0 hg0 ∈ GeneralLinearGroup.formIsometrySubgroup Q :=
    hQ (leveltOne_mem_hypergeometricGroup d f g hf0 hg0)
  rw [GeneralLinearGroup.mem_formIsometrySubgroup_iff, coe_leveltOne_eq_one_sub_vecMulVec] at hh1
  have ht : (1 - vecMulVec u ed)ᵀ = 1 - vecMulVec ed u := by
    rw [transpose_sub, transpose_one, transpose_vecMulVec]
  have hexp : (1 - vecMulVec ed u) * Q * (1 - vecMulVec u ed) =
      Q - vecMulVec ed (u ᵥ* Q) - vecMulVec (Q *ᵥ u) ed +
        (vecMulVec ed u * Q * vecMulVec u ed) := by
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, vecMulVec_mul, mul_vecMulVec]; abel
  have hmid : vecMulVec ed u * Q * vecMulVec u ed = (u ⬝ᵥ (Q *ᵥ u)) • vecMulVec ed ed := by
    ext i j
    rw [vecMulVec_mul, Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    have hsum : ∑ k : Fin (d + 1), vecMulVec ed (u ᵥ* Q) i k * vecMulVec u ed k j =
        ed i * ed j * ∑ k : Fin (d + 1), (u ᵥ* Q) k * u k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [vecMulVec_apply, vecMulVec_apply]; ring
    rw [hsum, dotProduct_mulVec]
    change ed i * ed j * (u ᵥ* Q ⬝ᵥ u) = (u ᵥ* Q ⬝ᵥ u) * (ed i * ed j); ring
  rw [ht, hexp, hmid] at hh1
  ext i j
  have hij := congrFun (congrFun hh1 i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  linear_combination -hij

private lemma mulVec_hypergeometricReflVec_ne_zero {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ)) (hg : g.Monic)
    (hgdeg : g.degree = (d + 1 : ℕ)) (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0))
    {Q : Mat d} (hQ_ne : Q ≠ 0)
    (hQ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q) :
    Q *ᵥ hypergeometricReflVec d f g hf0 ≠ 0 := by
  have hu_ne : hypergeometricReflVec d f g hf0 ≠ 0 := fun hu0 ↦ by
    have hh1 : (leveltOne d f g hf0 hg0 : Mat d) = 1 := by
      rw [coe_leveltOne_eq_one_sub_vecMulVec, hu0, zero_vecMulVec, sub_zero]
    have hone : leveltOne d f g hf0 hg0 = 1 := Units.ext hh1
    rw [leveltOne_def, inv_mul_eq_one] at hone
    have hcomp : companion (d + 1) f = companion (d + 1) g := by
      simpa only [Units.ext_iff, coe_companionGL] using hone
    exact ne_of_isCoprime_of_degree_eq_succ hcop hfdeg
      (by rw [← charpoly_companion hf hfdeg, ← charpoly_companion hg hgdeg, hcomp])
  have hQ_unit := isUnit_of_hypergeometricGroup_le_formIsometrySubgroup
    hcop hf hfdeg hg hgdeg hf0 hg0 hQ_ne hQ
  exact fun hw0 ↦ hu_ne (mulVec_injective_iff_isUnit.mpr hQ_unit (hw0.trans (mulVec_zero Q).symm))

private lemma eq_last_smul_and_last_ne_zero {d : ℕ} {w : Fin (d + 1) → K} (hw_ne : w ≠ 0)
    (hw : ∀ i : Fin d, w i.castSucc = 0) :
    w = w (Fin.last d) • Pi.single (Fin.last d) 1 ∧ w (Fin.last d) ≠ 0 := by
  have heq : w = w (Fin.last d) • Pi.single (Fin.last d) 1 := funext fun k ↦
    Fin.lastCases (by rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one])
      (fun i ↦ by rw [hw i, Pi.smul_apply, Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne,
        smul_eq_mul, mul_zero]) k
  exact ⟨heq, fun h0 ↦ hw_ne (by rw [heq, h0, zero_smul])⟩

/-- Under the hypotheses of the Beukers–Heckman invariant form theorem, the constant coefficients of
`f` and `g` both belong to `{1, -1}`. -/
theorem coeff_zero_eq_one_or_neg_one_of_hypergeometricGroup_le_formIsometrySubgroup {d : ℕ}
    {f g : K[X]} (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ))
    (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0))
    {Q : Mat d} (hQ_ne : Q ≠ 0)
    (hQ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q) :
    (f.coeff 0 = 1 ∨ f.coeff 0 = -1) ∧ (g.coeff 0 = 1 ∨ g.coeff 0 = -1) := by
  obtain ⟨hfsr, hgsr⟩ := (exists_ne_zero_hypergeometricGroup_le_formIsometrySubgroup_iff
    hcop hf hfdeg hg hgdeg hf0 hg0).mp ⟨Q, hQ_ne, hQ⟩
  exact ⟨mul_self_eq_one_iff.mp (hfsr.mul_self_eq_one (coeff_top_eq_one hf hfdeg)),
    mul_self_eq_one_iff.mp (hgsr.mul_self_eq_one (coeff_top_eq_one hg hgdeg))⟩

/-- If `hypergeometricGroup d f g hf0 hg0` preserves `Q ≠ 0` for coprime monic `f, g : K[X]` of
degree `d + 1`, then `f.coeff 0 = g.coeff 0` or `f.coeff 0 = -g.coeff 0`. -/
theorem coeff_zero_eq_or_eq_neg_of_hypergeometricGroup_le_formIsometrySubgroup {d : ℕ}
    {f g : K[X]} (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ))
    (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0))
    {Q : Mat d} (hQ_ne : Q ≠ 0)
    (hQ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q) :
    f.coeff 0 = g.coeff 0 ∨ f.coeff 0 = -g.coeff 0 := by
  obtain ⟨hf_pm, hg_pm⟩ :=
    coeff_zero_eq_one_or_neg_one_of_hypergeometricGroup_le_formIsometrySubgroup
      hcop hf hfdeg hg hgdeg hf0 hg0 hQ_ne hQ
  rcases hf_pm with hf1 | hfn1 <;> rcases hg_pm with hg1 | hgn1
  · exact Or.inl (hf1.trans hg1.symm)
  · exact Or.inr (by rw [hf1, hgn1, neg_neg])
  · exact Or.inr (by rw [hfn1, hg1])
  · exact Or.inl (hfn1.trans hgn1.symm)

/-- Symplectic regime over any field `K`: if `hypergeometricGroup d f g hf0 hg0` preserves `Q ≠ 0`
for coprime monic `f, g` of degree `d + 1` with `f.coeff 0 = g.coeff 0`, then `Qᵀ = -Q`. -/
theorem transpose_eq_neg_of_hypergeometricGroup_le_formIsometrySubgroup {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ)) (hg : g.Monic)
    (hgdeg : g.degree = (d + 1 : ℕ)) (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0))
    (h0 : f.coeff 0 = g.coeff 0)
    {Q : Mat d} (hQ_ne : Q ≠ 0)
    (hQ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q) :
    Qᵀ = -Q := by
  rcases transpose_eq_self_or_neg_of_hypergeometricGroup_le
      hcop hf hfdeg hg hgdeg hf0 hg0 hQ_ne hQ with hsym | hskew
  · by_cases hchar2 : (2 : K) = 0
    · have h1_eq : (-1 : K) = 1 := by linear_combination -hchar2
      rw [hsym, ← neg_one_smul K Q, h1_eq, one_smul]
    · exfalso
      set u := hypergeometricReflVec d f g hf0
      set w : Fin (d + 1) → K := Q *ᵥ u
      have hw_ne : w ≠ 0 :=
        mulVec_hypergeometricReflVec_ne_zero hcop hf hfdeg hg hgdeg hf0 hg0 hQ_ne hQ
      have huQ : u ᵥ* Q = w := by rw [← mulVec_transpose, hsym]
      have hbal := h1_form_balance hf0 hg0 hQ
      rw [huQ] at hbal
      have hwi : ∀ i : Fin d, w i.castSucc = 0 := fun i ↦ by
        have hij := congrFun (congrFun hbal i.castSucc) (Fin.last d)
        rwa [Matrix.add_apply, vecMulVec_apply, vecMulVec_apply, Matrix.smul_apply, vecMulVec_apply,
          Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne, Pi.single_eq_same, zero_mul, zero_add,
          mul_one, mul_one, smul_eq_mul, mul_zero] at hij
      obtain ⟨hw_eq, hwd_ne⟩ := eq_last_smul_and_last_ne_zero hw_ne hwi
      have hud : u (Fin.last d) = 0 := hypergeometricReflVec_last_of_coeff_zero_eq hf0 h0
      have hdot : u ⬝ᵥ w = 0 := by
        rw [hw_eq, dotProduct_smul, dotProduct_single, mul_one, hud, smul_eq_mul, mul_zero]
      have hdd := congrFun (congrFun hbal (Fin.last d)) (Fin.last d)
      rw [hdot, zero_smul, Matrix.zero_apply, Matrix.add_apply, vecMulVec_apply, vecMulVec_apply,
        Pi.single_eq_same, one_mul, mul_one, ← two_mul] at hdd
      exact (mul_eq_zero.mp hdd).elim hchar2 hwd_ne
  · exact hskew

/-- When `2 ≠ 0` in `K` and `f.coeff 0 = g.coeff 0`, any nonzero invariant form `Q` is alternating,
`d + 1` is even, `f(0) = g(0) = 1`, and every element of `hypergeometricGroup` has `det = 1`. -/
theorem alternating_and_even_of_hypergeometricGroup_le_formIsometrySubgroup [NeZero (2 : K)]
    {d : ℕ} {f g : K[X]} (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ))
    (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0)) (h0 : f.coeff 0 = g.coeff 0)
    {Q : Mat d} (hQ_ne : Q ≠ 0)
    (hQ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q) :
    (∀ i : Fin (d + 1), Q i i = 0) ∧ Even (d + 1) ∧ f.coeff 0 = 1 ∧ g.coeff 0 = 1 ∧
      ∀ γ ∈ hypergeometricGroup d f g hf0 hg0, (γ : Mat d).det = 1 := by
  have hskew := transpose_eq_neg_of_hypergeometricGroup_le_formIsometrySubgroup
    hcop hf hfdeg hg hgdeg hf0 hg0 h0 hQ_ne hQ
  have hdiag := diag_eq_zero_of_transpose_eq_neg hskew
    (fun x hx ↦ (mul_eq_zero.mp ((two_mul x).trans hx)).resolve_left (NeZero.ne (2 : K)))
  obtain ⟨hfsr, hgsr⟩ := (exists_ne_zero_hypergeometricGroup_le_formIsometrySubgroup_iff
    hcop hf hfdeg hg hgdeg hf0 hg0).mp ⟨Q, hQ_ne, hQ⟩
  rw [← h0] at hgsr
  obtain ⟨hf0_one, heven⟩ := hfsr.eq_one_and_even_of_isCoprime hcop hf hfdeg hgsr
  have hg0_one : g.coeff 0 = 1 := h0.symm.trans hf0_one
  refine ⟨hdiag, heven, hf0_one, hg0_one, fun γ hγ ↦ ?_⟩
  rw [hypergeometricGroup_def] at hγ
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [coe_companionGL, det_companion, heven.neg_one_pow, one_mul, hf0_one]
    · rw [coe_companionGL, det_companion, heven.neg_one_pow, one_mul, hg0_one]
  | one => rw [Units.val_one, det_one]
  | mul x y _ _ ihx ihy => rw [Units.val_mul, det_mul, ihx, ihy, mul_one]
  | inv x _ ihx =>
    have hmul : ((x * x⁻¹ : GLd d) : Mat d).det = 1 := by
      rw [mul_inv_cancel, Units.val_one, det_one]
    rwa [Units.val_mul, det_mul, ihx, one_mul] at hmul

/-- Orthogonal regime over any field `K`: if `hypergeometricGroup d f g hf0 hg0` preserves `Q ≠ 0`
for coprime monic `f, g` of degree `d + 1` with `f.coeff 0 = -g.coeff 0`, then `Qᵀ = Q`. -/
theorem transpose_eq_self_of_hypergeometricGroup_le_formIsometrySubgroup {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ)) (hg : g.Monic)
    (hgdeg : g.degree = (d + 1 : ℕ)) (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0))
    (h0 : f.coeff 0 = -g.coeff 0)
    {Q : Mat d} (hQ_ne : Q ≠ 0)
    (hQ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q) :
    Qᵀ = Q := by
  rcases transpose_eq_self_or_neg_of_hypergeometricGroup_le
      hcop hf hfdeg hg hgdeg hf0 hg0 hQ_ne hQ with hsym | hskew
  · exact hsym
  · by_cases hchar2 : (2 : K) = 0
    · have h1_eq : (-1 : K) = 1 := by linear_combination -hchar2
      rw [hskew, ← neg_one_smul K Q, h1_eq, one_smul]
    · exfalso
      set u := hypergeometricReflVec d f g hf0
      set w : Fin (d + 1) → K := Q *ᵥ u
      have hw_ne : w ≠ 0 :=
        mulVec_hypergeometricReflVec_ne_zero hcop hf hfdeg hg hgdeg hf0 hg0 hQ_ne hQ
      have hquad0 : u ⬝ᵥ w = 0 := by
        have h1 : u ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ (Qᵀ *ᵥ u) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
        rw [hskew, neg_mulVec, dotProduct_neg] at h1
        have h2 : (2 : K) * (u ⬝ᵥ (Q *ᵥ u)) = 0 := by linear_combination h1
        exact (mul_eq_zero.mp h2).resolve_left hchar2
      have huQ : u ᵥ* Q = -w := by rw [← mulVec_transpose, hskew, neg_mulVec]
      have hbal := h1_form_balance hf0 hg0 hQ
      rw [huQ, hquad0, zero_smul, vecMulVec_neg] at hbal
      have hwi : ∀ i : Fin d, w i.castSucc = 0 := fun i ↦ by
        have hij := congrFun (congrFun hbal i.castSucc) (Fin.last d)
        rwa [Matrix.add_apply, Matrix.neg_apply, vecMulVec_apply, vecMulVec_apply,
          Matrix.zero_apply, Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne, Pi.single_eq_same,
          zero_mul, neg_zero, zero_add, mul_one] at hij
      obtain ⟨hw_eq, hwd_ne⟩ := eq_last_smul_and_last_ne_zero hw_ne hwi
      have hud : u (Fin.last d) = 2 := by
        have hp := dotProduct_single_last_hypergeometricReflVec_of_coeff_zero_eq_neg (d := d) hf0 h0
        rwa [single_dotProduct, one_mul] at hp
      rw [hw_eq, dotProduct_smul, dotProduct_single, mul_one, hud, smul_eq_mul, mul_comm] at hquad0
      exact (mul_eq_zero.mp hquad0).elim hchar2 hwd_ne
end Field

/-! ### Integral polarization and rational separation witnesses -/
section IntegralPolarization
/-- Integral polarization: monic `f, g : ℤ[X]` of degree `d + 1` that are `ℚ`-coprime and
`ℤ`-sign-reciprocal preserve an integral form `Q` (`det Q ≠ 0`), alternating if `f(0) = g(0)`
and symmetric if `f(0) = -g(0)`. -/
theorem exists_int_form_of_isCoprime_rat_of_isSignReciprocal {d : ℕ} {f g : ℤ[X]}
    (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ))
    (hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)))
    (hfsr : ∃ εf : ℤ, f.IsSignReciprocal (d + 1) εf)
    (hgsr : ∃ εg : ℤ, g.IsSignReciprocal (d + 1) εg)
    (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0)) :
    ∃ Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ,
      Q.det ≠ 0 ∧ hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q ∧
      (f.coeff 0 = g.coeff 0 → Qᵀ = -Q ∧ ∀ i : Fin (d + 1), Q i i = 0) ∧
      (f.coeff 0 = -g.coeff 0 → Qᵀ = Q) := by
  have hlift : ∀ {p : ℤ[X]} (hp : p.Monic) (hpdeg : p.degree = (d + 1 : ℕ))
      (hsr : ∃ ε : ℤ, p.IsSignReciprocal (d + 1) ε) (hp0 : IsUnit (p.coeff 0)),
      let pQ := p.map (Int.castRingHom ℚ)
      pQ.Monic ∧ pQ.degree = (d + 1 : ℕ) ∧ IsUnit (pQ.coeff 0) ∧
        pQ.IsSignReciprocal (d + 1) (pQ.coeff 0) := fun {p} hp hpdeg ⟨ε, hsr⟩ hp0 ↦ by
    have hpc : p.coeff (d + 1) = 1 :=
      natDegree_eq_of_degree_eq_some hpdeg ▸ hp.coeff_natDegree
    refine ⟨hp.map _, ?_, coeff_map (Int.castRingHom ℚ) 0 ▸ hp0.map _,
      coeff_map (Int.castRingHom ℚ) 0 ▸ ((hsr.coeff_zero_eq hpc).symm ▸ hsr).map _⟩
    rw [degree_map_eq_of_leadingCoeff_ne_zero _
      (by rw [hp.leadingCoeff, map_one]; exact one_ne_zero), hpdeg]
  obtain ⟨hfQ_monic, hfQ_deg, hfQ0, hfQ_sr⟩ := hlift hf hfdeg hfsr hf0
  obtain ⟨hgQ_monic, hgQ_deg, hgQ0, hgQ_sr⟩ := hlift hg hgdeg hgsr hg0
  set fQ : ℚ[X] := f.map (Int.castRingHom ℚ); set gQ : ℚ[X] := g.map (Int.castRingHom ℚ)
  obtain ⟨Q_rat, hQ_rat_ne, hQ_rat_inv⟩ :=
    (exists_ne_zero_hypergeometricGroup_le_formIsometrySubgroup_iff
      hcop hfQ_monic hfQ_deg hgQ_monic hgQ_deg hfQ0 hgQ0).mpr ⟨hfQ_sr, hgQ_sr⟩
  have hQ_rat_det := det_ne_zero_of_hypergeometricGroup_le_formIsometrySubgroup
    hcop hfQ_monic hfQ_deg hgQ_monic hgQ_deg hfQ0 hgQ0 hQ_rat_ne hQ_rat_inv
  have hD_ne : (Q_rat.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Q_rat.den_ne_zero
  have hQ_map : Q_rat.num.map (Int.castRingHom ℚ) = (Q_rat.den : ℚ) • Q_rat := by
    ext i j
    rw [map_apply, Int.coe_castRingHom, Matrix.smul_apply, smul_eq_mul, ← Q_rat.num_div_den i j,
      mul_div_cancel₀ _ hD_ne]
  have hinj_mat : Function.Injective (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ ↦
      M.map (Int.castRingHom ℚ)) := Matrix.map_injective Int.cast_injective
  have hQ_int_det : Q_rat.num.det ≠ 0 := fun hdet0 ↦ by
    have hmap_det : (Q_rat.num.map (Int.castRingHom ℚ)).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet0, map_zero]
    rw [hQ_map, det_smul, Fintype.card_fin] at hmap_det
    exact mul_ne_zero (pow_ne_zero (d + 1) hD_ne) hQ_rat_det hmap_det
  have hcomp_mem : ∀ {p : ℤ[X]} (hp0 : IsUnit (p.coeff 0))
      (hpQ0 : IsUnit ((p.map (Int.castRingHom ℚ)).coeff 0)),
      companionGL d (p.map (Int.castRingHom ℚ)) hpQ0 ∈
        GeneralLinearGroup.formIsometrySubgroup Q_rat →
      companionGL d p hp0 ∈ GeneralLinearGroup.formIsometrySubgroup Q_rat.num :=
    fun hp0 hpQ0 hp_mem ↦ by
      have hp_scaled := GeneralLinearGroup.le_formIsometrySubgroup_smul (Q_rat.den : ℚ) Q_rat hp_mem
      rw [GeneralLinearGroup.mem_formIsometrySubgroup_iff, coe_companionGL, ← hQ_map] at hp_scaled
      rw [GeneralLinearGroup.mem_formIsometrySubgroup_iff, coe_companionGL]
      exact hinj_mat (by
        dsimp only; rw [Matrix.map_mul, Matrix.map_mul, transpose_map, companion_map, hp_scaled])
  obtain ⟨hQ_rat_f, hQ_rat_g⟩ :=
    (hypergeometricGroup_le_formIsometrySubgroup_iff hfQ0 hgQ0).mp hQ_rat_inv
  refine ⟨Q_rat.num, hQ_int_det,
    (hypergeometricGroup_le_formIsometrySubgroup_iff hf0 hg0).mpr
      ⟨hcomp_mem hf0 hfQ0 hQ_rat_f, hcomp_mem hg0 hgQ0 hQ_rat_g⟩,
    fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have h0Q : fQ.coeff 0 = gQ.coeff 0 := by rw [coeff_map, coeff_map, h0]
    have hskewQ := transpose_eq_neg_of_hypergeometricGroup_le_formIsometrySubgroup
      hcop hfQ_monic hfQ_deg hgQ_monic hgQ_deg hfQ0 hgQ0 h0Q hQ_rat_ne hQ_rat_inv
    have hskew_int : Q_rat.numᵀ = -Q_rat.num := by
      rw [← Matrix.num_transpose, hskewQ, Matrix.num_neg]
    exact ⟨hskew_int, diag_eq_zero_of_transpose_eq_neg hskew_int (fun x hx ↦ by omega)⟩
  · have h0Q : fQ.coeff 0 = -gQ.coeff 0 := by rw [coeff_map, coeff_map, h0, map_neg]
    have hsymQ := transpose_eq_self_of_hypergeometricGroup_le_formIsometrySubgroup
      hcop hfQ_monic hfQ_deg hgQ_monic hgQ_deg hfQ0 hgQ0 h0Q hQ_rat_ne hQ_rat_inv
    rw [← Matrix.num_transpose, hsymQ]

/-- Concrete positive separation witness over `ℚ`: the coprime sign-reciprocal quintic mirror pair
`((X - 1) ^ 4, cyclotomic 5 ℚ)` admits a nonzero `hypergeometricGroup`-invariant bilinear form on
`Fin 4 → ℚ`. -/
theorem exists_ne_zero_invariant_form_quinticMirror_rat :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℚ, Q ≠ 0 ∧
      hypergeometricGroup 3 ((X - 1 : ℚ[X]) ^ 4) (Polynomial.cyclotomic 5 ℚ)
          (isUnit_X_sub_one_pow_coeff_zero 4) (isUnit_cyclotomic_coeff_zero (by decide)) ≤
        GeneralLinearGroup.formIsometrySubgroup Q := by
  have hx1 : (X - 1 : ℚ[X]) = X - C 1 := by rw [map_one]
  have hf : ((X - 1 : ℚ[X]) ^ 4).Monic := hx1 ▸ (monic_X_sub_C (1 : ℚ)).pow 4
  have hfdeg : ((X - 1 : ℚ[X]) ^ 4).degree = (3 + 1 : ℕ) := by
    rw [hx1, degree_pow, degree_X_sub_C]; rfl
  have hg : (Polynomial.cyclotomic 5 ℚ).Monic := Polynomial.cyclotomic.monic 5 ℚ
  have hgdeg : (Polynomial.cyclotomic 5 ℚ).degree = (3 + 1 : ℕ) := by
    rw [Polynomial.degree_cyclotomic]; decide
  have hne : ((X - 1 : ℚ[X]) ^ 4) ≠ Polynomial.cyclotomic 5 ℚ := fun heq ↦ by
    have hev := congrArg (Polynomial.eval 1) heq
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [Polynomial.cyclotomic_prime ℚ 5] at hev
    norm_num [Finset.sum_range_succ, eval_pow, eval_sub, eval_X, eval_one] at hev
  have hcop := (isCompanionIrreducible_iff_isCoprime_of_ne hf hfdeg hg hgdeg hne).mp
    isCompanionIrreducible_quinticMirror_rat
  rw [exists_ne_zero_hypergeometricGroup_le_formIsometrySubgroup_iff hcop hf hfdeg hg hgdeg]
  have hfsr : ((X - 1 : ℚ[X]) ^ 4).IsSignReciprocal 4 1 :=
    (by norm_num : (-1 : ℚ) ^ 4 = 1) ▸ isSignReciprocal_X_sub_one_pow (R := ℚ) 4
  have hgsr : (Polynomial.cyclotomic 5 ℚ).IsSignReciprocal 4 1 :=
    (by decide : (5 : ℕ).totient = 4) ▸ isSignReciprocal_cyclotomic (R := ℚ) (m := 5) (by decide)
  rw [hfsr.coeff_zero_eq (coeff_top_eq_one hf hfdeg),
    hgsr.coeff_zero_eq (coeff_top_eq_one hg hgdeg)]
  exact ⟨hfsr, hgsr⟩

/-- Concrete negative separation witness over `ℚ`: the coprime monic quadratic pair
`((X - 1) ^ 2, X ^ 2 + X + 2)` has unit constant coefficients (`1` and `2`) yet admits NO nonzero
`hypergeometricGroup`-invariant bilinear form on `Fin 2 → ℚ`. -/
theorem not_exists_ne_zero_invariant_form_nonReciprocal_rat
    (hg0 : IsUnit ((X ^ 2 + X + 2 : ℚ[X]).coeff 0)) :
    ¬ ∃ Q : Matrix (Fin 2) (Fin 2) ℚ, Q ≠ 0 ∧
      hypergeometricGroup 1 ((X - 1 : ℚ[X]) ^ 2) (X ^ 2 + X + 2 : ℚ[X])
          (isUnit_X_sub_one_pow_coeff_zero 2) hg0 ≤
        GeneralLinearGroup.formIsometrySubgroup Q := by
  have hx1 : (X - 1 : ℚ[X]) = X - C 1 := by rw [map_one]
  have hf : ((X - 1 : ℚ[X]) ^ 2).Monic := hx1 ▸ (monic_X_sub_C (1 : ℚ)).pow 2
  have hfdeg : ((X - 1 : ℚ[X]) ^ 2).degree = (1 + 1 : ℕ) := by
    rw [hx1, degree_pow, degree_X_sub_C]; rfl
  have h2 : (2 : ℚ[X]) = C (2 : ℚ) := by simpa only [Nat.cast_ofNat] using (C_eq_natCast 2).symm
  have hg_deg_lt : (X + 2 : ℚ[X]).degree < (X ^ 2 : ℚ[X]).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt (degree_add_le X 2)
      (max_lt (by rw [degree_X]; decide) (by rw [h2]; exact lt_of_le_of_lt degree_C_le (by decide)))
  have hg : (X ^ 2 + X + 2 : ℚ[X]).Monic := add_assoc (X ^ 2 : ℚ[X]) X 2 ▸
    (monic_X_pow 2).add_of_left hg_deg_lt
  have hgdeg : (X ^ 2 + X + 2 : ℚ[X]).degree = (1 + 1 : ℕ) := by
    rw [add_assoc, degree_add_eq_left_of_degree_lt hg_deg_lt, degree_X_pow]
  have hcop : IsCoprime ((X - 1 : ℚ[X]) ^ 2) (X ^ 2 + X + 2 : ℚ[X]) := by
    refine IsCoprime.pow_left ⟨-C (1 / 4 : ℚ) * (X + 2), C (1 / 4 : ℚ), ?_⟩
    have h4 : (4 : ℚ[X]) = C (4 : ℚ) := by simpa only [Nat.cast_ofNat] using (C_eq_natCast 4).symm
    have hpoly : -C (1 / 4 : ℚ) * (X + 2) * (X - 1) + C (1 / 4 : ℚ) * (X ^ 2 + X + 2) =
        C (1 / 4 : ℚ) * (4 : ℚ[X]) := by ring
    rw [hpoly, h4, ← map_mul]; norm_num
  rw [exists_ne_zero_hypergeometricGroup_le_formIsometrySubgroup_iff hcop hf hfdeg hg hgdeg]
  rintro ⟨_, hgsr⟩
  have hg_sq := hgsr.mul_self_eq_one (coeff_top_eq_one hg hgdeg)
  rw [show (X ^ 2 + X + 2 : ℚ[X]).coeff 0 = 2 by simp [h2, coeff_X_pow]] at hg_sq
  norm_num at hg_sq
end IntegralPolarization
end Matrix
