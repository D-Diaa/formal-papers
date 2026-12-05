module

public import PaperLib.NumberTheory.Automorphic.KlingenParabolicConstantTerm.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Witt Extension and Bruhat Double-Coset Classification for Unitary Klingen Parabolics

Orthogonal complements, elementary Witt extension for finite-dimensional split skew-Hermitian
spaces over fields of characteristic `≠ 2`, explicit signed-permutation Weyl representatives
`bruhatRep`, and complete double-coset classification `Q_{r'} \ U(n, n) / Q_r` by admissible
intersection-and-pairing-rank pairs `(k, t)`, together with the rank-1 Klingen specialization
(3 double cosets for `n ≥ 2` and 2 double cosets for `n = 1`), proved strictly from standard
Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.orthComp`: orthogonal complement `S⊥` with
  respect to the split skew-Hermitian pairing on `Fin (2 * n) → K`.
* `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.signedPermUnitary`: lift of a
  `Fin.rev`-commuting permutation of `Fin (2 * n)` to `splitUnitaryGroup σ n`.
* `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.IsAdmissibleDoubleCoset`: admissibility
  condition on `(k, t)` indexing `Q_{r'} \ U(n, n) / Q_r`.
* `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.bruhatPerm`,
  `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.bruhatRep`: explicit Weyl representatives
  `w_{k,t} ∈ U(n, n)` for admissible pairs `(k, t)`.
* `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.doubleCosetInvariant`: the double-coset
  invariant `(dim(X_{r'} ∩ g(X_r)), r - dim(g(X_r) ∩ X_{r'}⊥))` on `U(n, n)`.
* `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.klingenWeylOne`,
  `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.klingenWeylMid`: rank-1 Klingen Weyl
  representatives `w_1 = w_{0,1}` (`1 ≤ n`) and `w_mid = w_{0,0}` (`2 ≤ n`).

## Main results

* `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.finrank_orthComp`,
  `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.orthComp_orthComp`: dimension formula
  `dim S + dim S⊥ = 2n` and double orthogonal complement `(S⊥)⊥ = S`.
* `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.witt_extension`: Witt's extension theorem
  for split skew-Hermitian spaces over fields of characteristic `≠ 2`.
* `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.doubleCosetInvariant_bruhatRep`,
  `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.bruhat_doubleCoset_disjoint`,
  `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.bruhat_doubleCoset_exhaustive`: complete
  Bruhat double-coset classification of `Q_{r'} \ U(n, n) / Q_r`.
* `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.klingenWeylOne_conj_leviEmbed`,
  `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.klingen_doubleCoset_two_le`,
  `PaperLib.NumberTheory.Automorphic.UnitaryKlingen.klingen_doubleCoset_one`: Levi conjugation
  by `w_1` and the rank-1 three-cell (`n ≥ 2`) and two-cell (`n = 1`) decompositions.

## References

* E. Witt, *Theorie der quadratischen Formen in beliebigen Körpern*, J. Reine Angew. Math. 176
  (1937), 31–44, DOI:10.1515/crll.1937.176.31.
* H. Klingen, *Zum Darstellungssatz für Siegelsche Modulformen*, Math. Z. 102 (1967), 30–43,
  DOI:10.1007/bf01110283.
* I. Piatetski-Shapiro and S. Rallis, *L-functions for the classical groups*, Lecture Notes in
  Mathematics 1254, Springer, 1987, pp. 1–52, DOI:10.1007/bfb0078126.
* H. Klingen, *Introductory Lectures on Siegel Modular Forms*, Cambridge University Press,
  1990, DOI:10.1017/cbo9780511619878.
* G. Shimura, *Eisenstein series and zeta functions on symplectic groups*, Invent. Math. 119
  (1995), 539–584, DOI:10.1007/bf01245192.
* D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997,
  DOI:10.1017/cbo9780511609572.
* G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Mathematical Surveys and
  Monographs 82, American Mathematical Society, 2010, DOI:10.1090/surv/082.
-/

public section
open Matrix
namespace PaperLib.NumberTheory.Automorphic.UnitaryKlingen

/-! ### 6. Orthogonal Complements, Witt Extension, and Bruhat Double-Coset Classification -/
section WittBruhat
open BruhatTits
open Module (finrank)
open Submodule

section WittRing
variable {K : Type*} [CommRing K] {σ : K →+* K} {n : ℕ}
local notation "⟪" u ", " v "⟫" => hermitianPairing σ (splitSkewForm K n) u v
local notation "V₂" => Fin (2 * n) → K
private theorem hp_eq_dot (u v : V₂) : ⟪u, v⟫ = (σ ∘ u) ⬝ᵥ (splitSkewForm K n *ᵥ v) := by
  simp [hermitianPairing_eq_sum, dotProduct, mulVec, Finset.mul_sum]

private def hpLin (σ : K →+* K) (n : ℕ) (u : Fin (2 * n) → K) : (Fin (2 * n) → K) →ₗ[K] K where
  toFun v := hermitianPairing σ (splitSkewForm K n) u v
  map_add' _ _ := by simp [hp_eq_dot]
  map_smul' _ _ := by simp [hp_eq_dot]

private theorem hp_add_l (u₁ u₂ v : V₂) : ⟪u₁ + u₂, v⟫ = ⟪u₁, v⟫ + ⟪u₂, v⟫ := by
  simp [hp_eq_dot, dotProduct]

private theorem hp_smul_l (c : K) (u v : V₂) : ⟪c • u, v⟫ = σ c * ⟪u, v⟫ := by
  simp [hp_eq_dot, dotProduct, Finset.mul_sum]

private theorem hp_sub_l (u₁ u₂ v : V₂) : ⟪u₁ - u₂, v⟫ = ⟪u₁, v⟫ - ⟪u₂, v⟫ := by
  simp [hp_eq_dot, dotProduct, sub_mul, Finset.sum_sub_distrib]

private theorem hp_add_r (u v₁ v₂ : V₂) : ⟪u, v₁ + v₂⟫ = ⟪u, v₁⟫ + ⟪u, v₂⟫ :=
  (hpLin σ n u).map_add v₁ v₂

private theorem hp_sub_r (u v₁ v₂ : V₂) : ⟪u, v₁ - v₂⟫ = ⟪u, v₁⟫ - ⟪u, v₂⟫ :=
  (hpLin σ n u).map_sub v₁ v₂

private theorem hp_smul_r (c : K) (u v : V₂) : ⟪u, c • v⟫ = c * ⟪u, v⟫ :=
  (hpLin σ n u).map_smul c v

private theorem hp_sum_l {ι : Type*} (s : Finset ι) (c : ι → K) (x : ι → V₂) (y : V₂) :
    ⟪∑ p ∈ s, c p • x p, y⟫ = ∑ p ∈ s, σ (c p) * ⟪x p, y⟫ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, hp_add_l, hp_smul_l, ih, Finset.sum_insert ha]

private theorem hp_sum_lr {ι : Type*} [Fintype ι] (c d : ι → K) (x y : ι → V₂) :
    ⟪∑ p, c p • x p, ∑ q, d q • y q⟫ = ∑ p, σ (c p) * ∑ q, d q * ⟪x p, y q⟫ := by
  rw [hp_sum_l]; refine Finset.sum_congr rfl fun p _ ↦ congrArg _ ?_
  change hpLin σ n (x p) (∑ q, d q • y q) = _; simp [map_sum, map_smul, hpLin]

private theorem hp_right_single (v : V₂) (j : Fin (2 * n)) :
    ⟪v, Pi.single j 1⟫ = σ (v j.rev) * splitSkewForm K n j.rev j := by
  rw [hp_eq_dot, mulVec_single]; simp only [dotProduct, Function.comp_apply, col_apply,
    MulOpposite.op_one, one_smul]
  exact Finset.sum_eq_single j.rev (fun i _ hi ↦ by
    simp only [splitSkewForm_apply, show i.1 + j.1 ≠ 2 * n - 1 from fun h ↦ hi (Fin.ext (by
      rw [Fin.val_rev]; omega)), ↓reduceIte]; split_ifs <;> simp) (by simp)

private theorem hp_single_single (σ : K →+* K) (a b : Fin (2 * n)) :
    hermitianPairing σ (splitSkewForm K n) (Pi.single a (1 : K)) (Pi.single b 1) =
      splitSkewForm K n a b := by
  rw [hp_right_single]; by_cases h : a = b.rev
  · subst h; simp
  · rw [Pi.single_eq_of_ne (Ne.symm h), map_zero, zero_mul]
    simp only [splitSkewForm_apply, show a.1 + b.1 ≠ 2 * n - 1 from fun h' ↦ h (Fin.ext (by
      rw [Fin.val_rev]; omega)), ↓reduceIte]; split_ifs <;> rfl

/-- Skew-Hermitian symmetry `B(v, u) = -σ(B(u, v))` of `hermitianPairing σ (splitSkewForm K n)`. -/
theorem hermitianPairing_skew (hσ : Function.Involutive σ) (u v : Fin (2 * n) → K) :
    ⟪v, u⟫ = -σ ⟪u, v⟫ := by
  rw [hermitianPairing_eq_sum, hermitianPairing_eq_sum, map_sum, ← Finset.sum_neg_distrib,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hJ : σ (splitSkewForm K n i j) = -splitSkewForm K n j i := by
    simpa [starMat_apply] using congrFun (congrFun (starMat_splitSkewForm σ n) j) i
  rw [_root_.map_mul, _root_.map_mul, hσ (u i), hJ]; ring

/-- The orthogonal complement `S⊥` with respect to `hermitianPairing σ (splitSkewForm K n)`. -/
def orthComp (σ : K →+* K) (n : ℕ) (S : Submodule K (Fin (2 * n) → K)) :
    Submodule K (Fin (2 * n) → K) where
  carrier := {x | ∀ y ∈ S, hermitianPairing σ (splitSkewForm K n) x y = 0}
  zero_mem' _ _ := by simp
  add_mem' hx hy y hyS := by rw [hp_add_l, hx y hyS, hy y hyS, add_zero]
  smul_mem' _ _ hx y hyS := by rw [hp_smul_l, hx y hyS, mul_zero]

@[grind =] theorem mem_orthComp_iff {S : Submodule K (Fin (2 * n) → K)}
    {x : Fin (2 * n) → K} : x ∈ orthComp σ n S ↔ ∀ y ∈ S, ⟪x, y⟫ = 0 := by rfl

private theorem orthComp_sup (S T : Submodule K V₂) :
    orthComp σ n (S ⊔ T) = orthComp σ n S ⊓ orthComp σ n T := by
  ext x; simp only [mem_orthComp_iff, Submodule.mem_inf, Submodule.mem_sup]
  exact ⟨fun h ↦ ⟨fun s hs ↦ h s ⟨s, hs, 0, T.zero_mem, add_zero s⟩,
      fun t ht ↦ h t ⟨0, S.zero_mem, t, ht, zero_add t⟩⟩,
    fun ⟨hS, hT⟩ _ ⟨s, hs, t, ht, hst⟩ ↦ by rw [← hst, hp_add_r, hS s hs, hT t ht, add_zero]⟩
end WittRing

section WittField
variable {F : Type*} [Field F] {σ : F →+* F} {n : ℕ}
local notation "⟪" u ", " v "⟫" => hermitianPairing σ (splitSkewForm F n) u v
local notation "V₂" => Fin (2 * n) → F
local notation "S₂" => Submodule F (Fin (2 * n) → F)
local notation "O⊥" => orthComp σ n
private theorem coe_sum_basis {V : Type*} [AddCommGroup V] [Module F V] {S : Submodule F V}
    {ι : Type*} [Fintype ι] (b : Module.Basis ι F S) (x : S) :
    x.1 = ∑ i, b.repr x i • (b i).1 := by
  have := congrArg Subtype.val (b.sum_repr x).symm; rwa [Submodule.coe_sum] at this

private theorem exists_hermitianPairing_eq (hσ : Function.Involutive σ) (f : V₂ →ₗ[F] F) :
    ∃ y : V₂, ∀ x, ⟪y, x⟫ = f x := by
  let c : V₂ := fun j ↦ f (Pi.single j 1); refine ⟨σ ∘ (splitSkewForm F n *ᵥ c), fun x ↦ ?_⟩
  rw [hp_eq_dot, show σ ∘ (σ ∘ (splitSkewForm F n *ᵥ c)) = splitSkewForm F n *ᵥ c from
    funext fun i ↦ hσ _, dotProduct_mulVec, ← mulVec_transpose, splitSkewForm_transpose, neg_mulVec,
    mulVec_mulVec, splitSkewForm_mul_self, neg_mulVec, neg_neg, one_mulVec]
  conv_rhs => rw [show x = ∑ j, x j • Pi.single j (1 : F) by ext k; simp [Finset.sum_apply,
    Pi.single_apply]]
  simp [dotProduct, c, map_sum, mul_comm]

private theorem hermitianPairing_left_eq_zero {y : V₂} (hy : ∀ x, ⟪y, x⟫ = 0) : y = 0 := by
  ext i; have h0 := hy (Pi.single i.rev 1); rw [hp_right_single, Fin.rev_rev] at h0
  simp only [splitSkewForm_apply, show i.1 + i.rev.1 = 2 * n - 1 by rw [Fin.val_rev]; omega,
    ↓reduceIte] at h0
  by_cases hi : i.1 < n <;> simp only [hi, ↓reduceIte, mul_one, mul_neg, neg_eq_zero] at h0 <;>
    exact (map_eq_zero σ).mp h0

/-- If `v ∉ S`, there exists `y ∈ S⊥` with `B(y, v) ≠ 0`. -/
theorem exists_orth_ne_zero (hσ : Function.Involutive σ) {S : Submodule F (Fin (2 * n) → F)}
    {v : Fin (2 * n) → F} (hv : v ∉ S) : ∃ y ∈ orthComp σ n S, ⟪y, v⟫ ≠ 0 := by
  rcases Submodule.exists_le_ker_of_notMem hv with ⟨f, hfv, hS⟩
  rcases exists_hermitianPairing_eq hσ f with ⟨y, hy⟩
  exact ⟨y, fun s hs ↦ by rw [hy s]; exact hS hs, by rwa [hy v]⟩

/-- Dimension formula `dim S + dim S⊥ = 2n`. -/
theorem finrank_orthComp (hσ : Function.Involutive σ) (S : Submodule F (Fin (2 * n) → F)) :
    finrank F S + finrank F (orthComp σ n S) = 2 * n := by
  let b := Module.finBasis F S
  let L : V₂ →ₗ[F] (Fin (finrank F S) → F) := LinearMap.pi fun i ↦ hpLin σ n (b i).1
  have hker : L.ker = O⊥ S := by
    ext x; simp only [LinearMap.mem_ker, mem_orthComp_iff, funext_iff, Pi.zero_apply]
    refine ⟨fun hx y hy ↦ ?_, fun hx i ↦ by
      change ⟪(b i).1, x⟫ = 0; rw [hermitianPairing_skew hσ, hx _ (b i).2]; simp⟩
    have hy' : y = (⟨y, hy⟩ : S).1 := rfl
    rw [hermitianPairing_skew hσ, hy', coe_sum_basis b ⟨y, hy⟩, hp_sum_l,
      Finset.sum_eq_zero fun i _ ↦ by rw [show ⟪(b i).1, x⟫ = 0 from hx i, mul_zero],
      map_zero, neg_zero]
  have hsurj : L.range = ⊤ := eq_top_iff.mpr fun c _ ↦ by
    rcases (b.constr F fun i ↦ -σ (c i)).exists_extend with ⟨f, hf⟩
    rcases exists_hermitianPairing_eq hσ f with ⟨y, hy⟩
    refine ⟨y, funext fun i ↦ ?_⟩; change ⟪(b i).1, y⟫ = c i
    rw [hermitianPairing_skew hσ, hy (b i).1, show f (b i).1 = -σ (c i) by
      simpa [Module.Basis.constr_basis] using congrArg (fun g : S →ₗ[F] F ↦ g (b i)) hf,
      map_neg, hσ (c i), neg_neg]
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rwa [hsurj, hker, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk

/-- Double orthogonal complement `(S⊥)⊥ = S`. -/
theorem orthComp_orthComp (hσ : Function.Involutive σ) (S : Submodule F (Fin (2 * n) → F)) :
    orthComp σ n (orthComp σ n S) = S := by
  have hle : S ≤ O⊥ (O⊥ S) := fun s hs y hy ↦ by rw [hermitianPairing_skew hσ, hy s hs]; simp
  have := finrank_orthComp hσ S; have := finrank_orthComp hσ (O⊥ S)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private theorem orthComp_inf (hσ : Function.Involutive σ) (S T : S₂) :
    O⊥ (S ⊓ T) = O⊥ S ⊔ O⊥ T := by
  rw [← orthComp_orthComp hσ (O⊥ S ⊔ O⊥ T), orthComp_sup, orthComp_orthComp hσ,
    orthComp_orthComp hσ]

private theorem compl_in_sub {V : Type*} [AddCommGroup V] [Module F V] {P Q : Submodule F V}
    (h : P ≤ Q) : ∃ R : Submodule F V, P ⊔ R = Q ∧ P ⊓ R = ⊥ := by
  rcases Submodule.exists_isCompl (P.comap Q.subtype) with ⟨Rsub, hR⟩
  have hmc : (P.comap Q.subtype).map Q.subtype = P :=
    Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact h)
  refine ⟨Rsub.map Q.subtype, ?_, ?_⟩
  · have := congrArg (Submodule.map Q.subtype) hR.sup_eq_top
    rwa [Submodule.map_sup, hmc, Submodule.map_top, Submodule.range_subtype] at this
  · have := congrArg (Submodule.map Q.subtype) hR.inf_eq_bot
    rwa [Submodule.map_inf _ Q.injective_subtype, hmc, Submodule.map_bot] at this

private noncomputable def unitaryOfLinear (T : V₂ →ₗ[F] V₂)
    (hT : ∀ u v, ⟪T u, T v⟫ = ⟪u, v⟫) : splitUnitaryGroup σ n := by
  have hinj : Function.Injective T := fun u v huv ↦ sub_eq_zero.mp <|
    hermitianPairing_left_eq_zero fun x ↦ by rw [← hT, map_sub, huv, sub_self]; simp
  let e := LinearEquiv.ofBijective T ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let M := LinearMap.toMatrix' T; let Minv := LinearMap.toMatrix' e.symm.toLinearMap
  have h1 : M * Minv = 1 := by
    rw [← LinearMap.toMatrix'_mul,
      show T * e.symm.toLinearMap = 1 from LinearMap.ext fun x ↦ e.apply_symm_apply x,
      LinearMap.toMatrix'_one]
  refine ⟨⟨M, Minv, h1, mul_eq_one_comm.mp h1⟩, mem_splitUnitaryGroup_iff.mpr ?_⟩; ext i j
  have hcol k a : T (Pi.single k 1) a = M a k := by
    have := congrFun (congrFun (congrArg DFunLike.coe (toLin'_toMatrix' T)) (Pi.single k 1)) a
    rw [← this]; simp [M]
  have hL : ⟪T (Pi.single i 1), T (Pi.single j 1)⟫ = (starMat σ M * splitSkewForm F n * M) i j := by
    rw [hermitianPairing_eq_sum, Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [starMat_apply, hcol, hcol]
  rw [← hL, hT, hp_single_single]

private theorem witt_transvection (hσ : Function.Involutive σ) {U : S₂} {v w : V₂}
    (hvv : ⟪v, v⟫ = ⟪w, w⟫) (hU : ∀ u ∈ U, ⟪u, v⟫ = ⟪u, w⟫) (hβ : ⟪v - w, v⟫ ≠ 0) :
    ∃ h : splitUnitaryGroup σ n, (∀ u ∈ U, h.1.val *ᵥ u = u) ∧ h.1.val *ᵥ v = w := by
  set d := v - w; set β := ⟪d, v⟫
  have hσβ : σ β ≠ 0 := fun h ↦ hβ (by simpa [hσ β] using congrArg σ h)
  have hβ_sub : β - σ β = ⟪d, d⟫ := by
    rw [sub_eq_add_neg, ← hermitianPairing_skew hσ d v]
    simp only [β, d, hp_sub_r, hp_sub_l, hvv]; ring
  let T : V₂ →ₗ[F] V₂ := LinearMap.id - LinearMap.smulRight (β⁻¹ • hpLin σ n d) d
  have hT x y : ⟪T x, T y⟫ = ⟪x, y⟫ := by
    change ⟪x - (β⁻¹ * ⟪d, x⟫) • d, y - (β⁻¹ * ⟪d, y⟫) • d⟫ = ⟪x, y⟫
    simp only [hp_sub_r, hp_smul_r, hp_sub_l, hp_smul_l, hermitianPairing_skew hσ d x, ← hβ_sub,
      _root_.map_mul, map_inv₀]; field_simp [hβ, hσβ]; ring
  have hmv x : (unitaryOfLinear T hT).1.val *ᵥ x = x - (β⁻¹ * ⟪d, x⟫) • d := by
    change (toLin' (LinearMap.toMatrix' T)) x = T x; rw [toLin'_toMatrix']
  refine ⟨unitaryOfLinear T hT, fun u hu ↦ ?_, ?_⟩
  · have hdu : ⟪d, u⟫ = 0 := by
      rw [hermitianPairing_skew hσ, hp_sub_r, hU u hu, sub_self, map_zero, neg_zero]
    rw [hmv, hdu]; simp
  · rw [hmv]; change v - (β⁻¹ * β) • (v - w) = w; rw [inv_mul_cancel₀ hβ, one_smul, sub_sub_cancel]

private theorem witt_step (hσ : Function.Involutive σ) (h2 : (2 : F) ≠ 0) {U : S₂} {v w : V₂}
    (hvU : v ∉ U) (hwU : w ∉ U) (hvv : ⟪v, v⟫ = ⟪w, w⟫) (hU : ∀ u ∈ U, ⟪u, v⟫ = ⟪u, w⟫) :
    ∃ h : splitUnitaryGroup σ n, (∀ u ∈ U, h.1.val *ᵥ u = u) ∧ h.1.val *ᵥ v = w := by
  classical
  by_cases hβ : ⟪v - w, v⟫ ≠ 0; · exact witt_transvection hσ hvv hU hβ
  · push Not at hβ; rcases exists_orth_ne_zero hσ hvU with ⟨y₁, hy₁U, hy₁v⟩
    rcases exists_orth_ne_zero hσ hwU with ⟨y₂, hy₂U, hy₂w⟩
    have ⟨y, hyU, hyv, hyw⟩ : ∃ y ∈ O⊥ U, ⟪y, v⟫ ≠ 0 ∧ ⟪y, w⟫ ≠ 0 := by
      by_cases h1w : ⟪y₁, w⟫ ≠ 0; · exact ⟨y₁, hy₁U, hy₁v, h1w⟩
      · by_cases h2v : ⟪y₂, v⟫ ≠ 0; · exact ⟨y₂, hy₂U, h2v, hy₂w⟩
        · push Not at h1w h2v; exact ⟨y₁ + y₂, (O⊥ U).add_mem hy₁U hy₂U,
            by rw [hp_add_l, h2v, add_zero]; exact hy₁v,
            by rw [hp_add_l, h1w, zero_add]; exact hy₂w⟩
    set byy := ⟪y, y⟫; let α : F := if byy = 0 then 1 else -(2⁻¹ * byy)
    have hα0 : α ≠ 0 := by dsimp [α]; split_ifs with h0 <;> simp [h0, h2]
    have hσα0 : σ α ≠ 0 := fun h ↦ hα0 (by simpa [hσ α] using congrArg σ h)
    have hα_rel : σ α - α = byy := by
      have hs : σ byy = -byy := neg_eq_iff_eq_neg.mp (hermitianPairing_skew hσ y y).symm
      dsimp only [α]; split_ifs with h0; · simp [h0]
      · rw [map_neg, _root_.map_mul, map_inv₀, map_ofNat, hs]; field_simp [h2]; ring
    let t : F := α⁻¹ * ⟪y, v⟫; have ht0 : t ≠ 0 := mul_ne_zero (inv_ne_zero hα0) hyv
    let z := v + t • y
    have hzU u (hu : u ∈ U) : ⟪u, z⟫ = ⟪u, v⟫ := by
      rw [hp_add_r, hp_smul_r, hermitianPairing_skew hσ y u, hyU u hu]; simp
    have hzz : ⟪z, z⟫ = ⟪v, v⟫ := by
      simp only [z, hp_add_r, hp_smul_r, hp_add_l, hp_smul_l, hermitianPairing_skew hσ y v,
        show ⟪y, y⟫ = byy from rfl, ← hα_rel, t, _root_.map_mul, map_inv₀]
      field_simp [hα0, hσα0]; ring
    have h1 : ⟪v - z, v⟫ ≠ 0 := by
      rw [show v - z = (-t) • y by simp [z], hp_smul_l, map_neg]
      exact mul_ne_zero (neg_ne_zero.mpr fun h ↦ ht0 (by simpa [hσ t] using congrArg σ h)) hyv
    have h2' : ⟪z - w, z⟫ ≠ 0 := by
      have hz0 := hzz; simp only [z, hp_add_r, hp_smul_r, hp_add_l, hp_smul_l] at hz0
      rw [show ⟪z - w, z⟫ = t * σ ⟪y, w⟫ by
        rw [show z - w = (v - w) + t • y by simp [z]; abel]
        simp only [z, hp_add_r, hp_smul_r, hp_add_l, hp_smul_l, hβ, zero_add, hp_sub_l]
        linear_combination hz0 - t * hermitianPairing_skew hσ y w]
      exact mul_ne_zero ht0 fun h ↦ hyw (by simpa [hσ _] using congrArg σ h)
    rcases witt_transvection hσ hzz.symm (fun u hu ↦ (hzU u hu).symm) h1 with ⟨h₁, h₁U, h₁v⟩
    rcases witt_transvection hσ (hzz.trans hvv) (fun u hu ↦ (hzU u hu).trans (hU u hu)) h2'
      with ⟨h₂, h₂U, h₂z⟩
    exact ⟨h₂ * h₁, fun u hu ↦ by change (_ * _) *ᵥ u = u; rw [← mulVec_mulVec, h₁U u hu, h₂U u hu],
      by change (_ * _) *ᵥ v = w; rw [← mulVec_mulVec, h₁v, h₂z]⟩

/-- Witt's extension theorem for `U(n, n)` over a field of characteristic `≠ 2`. -/
theorem witt_extension (hσ : Function.Involutive σ) (h2 : (2 : F) ≠ 0)
    {W : Submodule F (Fin (2 * n) → F)} (f : W →ₗ[F] (Fin (2 * n) → F))
    (hf_inj : Function.Injective f) (hf : ∀ u v : W, ⟪f u, f v⟫ = ⟪u.1, v.1⟫) :
    ∃ g : splitUnitaryGroup σ n, ∀ w : W, g.1.val *ᵥ w.1 = f w := by
  revert f hf_inj hf; induction hW : finrank F W generalizing W with
  | zero =>
    intro f _ _; refine ⟨1, fun w ↦ ?_⟩
    have hw0 : w = 0 :=
      Subtype.ext ((Submodule.mem_bot F).mp (Submodule.finrank_eq_zero.mp hW ▸ w.2))
    subst hw0; simp
  | succ k ih =>
    intro f hf_inj hf; let vW : W := (Module.finBasis F W).reindex (finCongr hW) 0
    have hv0 : vW.1 ≠ 0 := fun h0 ↦
      ((Module.finBasis F W).reindex (finCongr hW)).ne_zero 0 (Subtype.ext h0)
    rcases compl_in_sub (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr vW.2))
      with ⟨U, hLU_sup, hLU_inf⟩
    have hUW : U ≤ W := hLU_sup ▸ le_sup_right
    have hvU : vW.1 ∉ U := fun hv ↦ hv0 <| (Submodule.mem_bot F).mp <|
      hLU_inf ▸ ⟨Submodule.subset_span rfl, hv⟩
    have hU_dim : finrank F U = k := by
      have hs := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {vW.1}) U
      rw [hLU_sup, hLU_inf, finrank_bot, add_zero, hW, finrank_span_singleton hv0] at hs; omega
    rcases ih hU_dim (f.comp (Submodule.inclusion hUW))
      (hf_inj.comp (Submodule.inclusion_injective hUW))
      (fun u₁ u₂ ↦ hf ⟨u₁.1, hUW u₁.2⟩ ⟨u₂.1, hUW u₂.2⟩) with ⟨g₁, hg₁⟩
    have hg₁' u (hu : u ∈ U) : g₁.1.val *ᵥ u = f ⟨u, hUW hu⟩ := hg₁ ⟨u, hu⟩
    let w := g₁.1.inv *ᵥ f vW
    have hwU : w ∉ U := fun hw ↦ hvU <| congrArg Subtype.val (hf_inj
      (show f vW = f ⟨w, hUW hw⟩ by rw [← hg₁' w hw]; simp [w, mulVec_mulVec])) ▸ hw
    have hvv : ⟪vW.1, vW.1⟫ = ⟪w, w⟫ := by
      rw [← hf vW vW, ← hermitianPairing_mulVec_of_mem_unitaryGroup
        ((splitUnitaryGroup σ n).inv_mem g₁.2)]; rfl
    have hUeq u (hu : u ∈ U) : ⟪u, vW.1⟫ = ⟪u, w⟫ := by
      rw [← hf ⟨u, hUW hu⟩ vW, ← hg₁' u hu]
      simpa [w, mulVec_mulVec] using hermitianPairing_mulVec_of_mem_unitaryGroup g₁.2 u w
    rcases witt_step hσ h2 hvU hwU hvv hUeq with ⟨h, hhU, hhv⟩; refine ⟨g₁ * h, fun x ↦ ?_⟩
    rcases Submodule.mem_sup.mp (show x.1 ∈ Submodule.span F {vW.1} ⊔ U by rw [hLU_sup]; exact x.2)
      with ⟨l, hl, u, hu, hlu⟩
    rcases Submodule.mem_span_singleton.mp hl with ⟨c, rfl⟩
    rw [show x = c • vW + ⟨u, hUW hu⟩ from Subtype.ext hlu.symm, map_add, map_smul]
    change (g₁.1.val * h.1.val) *ᵥ (c • vW.1 + u) = _
    rw [mulVec_add, mulVec_smul, ← mulVec_mulVec, ← mulVec_mulVec, hhv, hhU u hu, hg₁' u hu,
      show g₁.1.val *ᵥ w = f vW by simp [w, mulVec_mulVec]]
end WittField

private theorem rev_lt_iff {n : ℕ} (i : Fin (2 * n)) : i.rev.1 < n ↔ ¬ i.1 < n := by
  rw [Fin.val_rev]; omega

/-- Lift a `Fin.rev`-commuting permutation `π` of `Fin (2n)` to a signed permutation
in `U(n, n)`. -/
def signedPermUnitary {K : Type*} [CommRing K] (σ : K →+* K) {n : ℕ}
    (π : Equiv.Perm (Fin (2 * n))) (hπ : ∀ i, π i.rev = (π i).rev) : splitUnitaryGroup σ n := by
  let s : Fin (2 * n) → K := fun j ↦ if j.1 < n then 1 else if (π j).1 < n then -1 else 1
  have hs_sq j : s j * s j = 1 := by dsimp only [s]; split_ifs <;> simp
  have hs_σ j : σ (s j) = s j := by dsimp only [s]; split_ifs <;> simp
  let M : Matrix (Fin (2 * n)) (Fin (2 * n)) K := Matrix.of fun i j ↦ if i = π j then s j else 0
  have hMM : M * Mᵀ = 1 := by
    ext i k; rw [Matrix.mul_apply, Matrix.one_apply]; simp only [M, transpose_apply, of_apply]
    rw [Finset.sum_eq_single (π.symm i) (fun j _ hj ↦ by
      simp [show i ≠ π j from fun h ↦ hj (π.injective (by simpa using h.symm))]) (by simp)]
    simp only [Equiv.apply_symm_apply, ↓reduceIte]
    by_cases hik : i = k; · subst hik; simp [hs_sq]
    · simp [hik, Ne.symm hik]
  refine ⟨⟨M, Mᵀ, hMM, mul_eq_one_comm.mp hMM⟩, mem_splitUnitaryGroup_iff.mpr ?_⟩; ext a b
  have hl : (starMat σ M * splitSkewForm K n * M) a b =
      s a * s b * splitSkewForm K n (π a) (π b) := by
    rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, starMat_apply, M, of_apply, Finset.sum_mul]
    rw [Finset.sum_eq_single (π b) (fun j _ hj ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hj])
      (by simp), Finset.sum_eq_single (π a) (fun i _ hi ↦ by simp [hi]) (by simp)]; simp [hs_σ]
  rw [hl]; by_cases hba : b = a.rev
  · subst hba; rw [hπ a]
    simp only [splitSkewForm_apply, show a.1 + a.rev.1 = 2 * n - 1 by rw [Fin.val_rev]; omega,
      show (π a).1 + (π a).rev.1 = 2 * n - 1 by rw [Fin.val_rev]; omega, ↓reduceIte, s, hπ a,
      rev_lt_iff]
    by_cases ha : a.1 < n <;> by_cases hπa : (π a).1 < n <;> simp [ha, hπa]
  · simp only [splitSkewForm_apply,
      show (π a).1 + (π b).1 ≠ 2 * n - 1 from fun h ↦ hba <| π.injective <| by
        rw [hπ a]; exact Fin.ext (by rw [Fin.val_rev]; omega),
      show a.1 + b.1 ≠ 2 * n - 1 from fun h ↦ hba <| Fin.ext (by rw [Fin.val_rev]; omega),
      ↓reduceIte]; split_ifs <;> simp

theorem signedPermUnitary_val_apply {K : Type*} [CommRing K] (σ : K →+* K) {n : ℕ}
    (π : Equiv.Perm (Fin (2 * n))) (hπ : ∀ i, π i.rev = (π i).rev) (i j : Fin (2 * n)) :
    (signedPermUnitary σ π hπ).1.val i j =
      if i = π j then (if j.1 < n then 1 else if (π j).1 < n then -1 else 1) else 0 := by rfl

theorem signedPermUnitary_inv_val_apply {K : Type*} [CommRing K] (σ : K →+* K) {n : ℕ}
    (π : Equiv.Perm (Fin (2 * n))) (hπ : ∀ i, π i.rev = (π i).rev) (i j : Fin (2 * n)) :
    ((signedPermUnitary σ π hπ)⁻¹).1.val i j =
      if j = π i then (if i.1 < n then 1 else if (π i).1 < n then -1 else 1) else 0 := by rfl

theorem signedPermUnitary_mulVec_single {K : Type*} [CommRing K] (σ : K →+* K) {n : ℕ}
    (π : Equiv.Perm (Fin (2 * n))) (hπ : ∀ i, π i.rev = (π i).rev) (j : Fin (2 * n)) :
    (signedPermUnitary σ π hπ).1.val *ᵥ Pi.single j (1 : K) =
      (if j.1 < n then 1 else if (π j).1 < n then (-1 : K) else 1) • Pi.single (π j) 1 := by
  ext i; simp only [mulVec_single, signedPermUnitary, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    of_apply, MulOpposite.op_one, one_smul, col_apply]; split_ifs <;> simp

/-- Admissibility condition for double-coset parameters `(k, t)` in `Q_{r'} \ U(n, n) / Q_r`. -/
def IsAdmissibleDoubleCoset (n r' r k t : ℕ) : Prop :=
  k ≤ min r' r ∧ t ≤ min (r' - k) (r - k) ∧ r' + r ≤ n + k + t

@[grind =] theorem isAdmissibleDoubleCoset_iff {n r' r k t : ℕ} :
    IsAdmissibleDoubleCoset n r' r k t ↔
      k ≤ min r' r ∧ t ≤ min (r' - k) (r - k) ∧ r' + r ≤ n + k + t := by rfl

private theorem adm_le {n r' r k t : ℕ} (h : IsAdmissibleDoubleCoset n r' r k t) :
    k ≤ r' ∧ k ≤ r ∧ t ≤ r' - k ∧ t ≤ r - k ∧ r' + r ≤ n + k + t := by
  have ⟨h1, h2, h3⟩ := h; simp only [le_min_iff] at h1 h2; omega

private def blockShiftFun (n c a b : ℕ) (h : c + a + b ≤ n) (i : Fin n) : Fin n :=
  if _ : i.1 < c then i else if _ : i.1 < c + a then ⟨i.1 + b, by omega⟩
  else if _ : i.1 < c + a + b then ⟨i.1 - a, by omega⟩ else i

private theorem blockShiftFun_val (n c a b : ℕ) (h : c + a + b ≤ n) (i : Fin n) :
    (blockShiftFun n c a b h i).1 = if i.1 < c then i.1 else if i.1 < c + a then i.1 + b
      else if i.1 < c + a + b then i.1 - a else i.1 := by
  unfold blockShiftFun; split_ifs <;> rfl

private def blockShift (n c a b : ℕ) (h : c + a + b ≤ n) : Equiv.Perm (Fin n) :=
  have hi x y (hx : c + x + y ≤ n) (i : Fin n) :
      blockShiftFun n c y x (by omega) (blockShiftFun n c x y hx i) = i :=
    Fin.ext (by rw [blockShiftFun_val, blockShiftFun_val]; split_ifs <;> omega)
  ⟨blockShiftFun n c a b h, blockShiftFun n c b a (by omega), hi a b h, hi b a (by omega)⟩

private def liftPermFun {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin (2 * n)) : Fin (2 * n) :=
  if h : i.1 < n then ⟨(τ ⟨i.1, h⟩).1, by omega⟩
  else (⟨(τ ⟨i.rev.1, (rev_lt_iff i).mpr h⟩).1, by omega⟩ : Fin (2 * n)).rev

private theorem liftPermFun_rev {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin (2 * n)) :
    liftPermFun τ i.rev = (liftPermFun τ i).rev := by
  by_cases h : i.1 < n
  · simp only [liftPermFun, h, (rev_lt_iff i).not.mpr (not_not.mpr h), ↓reduceDIte, Fin.rev_rev]
  · simp only [liftPermFun, h, (rev_lt_iff i).mpr h, ↓reduceDIte, Fin.rev_rev]

private def liftPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) :=
  have hs σ' i : liftPermFun σ'.symm (liftPermFun σ' i) = i := by
    have hlt (j : Fin (2 * n)) (hj : j.1 < n) : liftPermFun σ'.symm (liftPermFun σ' j) = j := by
      simp [liftPermFun, hj, (σ' ⟨j.1, hj⟩).2]
    by_cases h : i.1 < n; · exact hlt i h
    · have h2 := congrArg Fin.rev (hlt i.rev ((rev_lt_iff i).mpr h))
      rwa [← liftPermFun_rev, ← liftPermFun_rev, Fin.rev_rev] at h2
  ⟨liftPermFun τ, liftPermFun τ.symm, hs τ, hs τ.symm⟩

private theorem liftPerm_apply_lt {n : ℕ} (τ : Equiv.Perm (Fin n)) (j : Fin (2 * n))
    (hj : j.1 < n) : liftPerm τ j = ⟨(τ ⟨j.1, hj⟩).1, by omega⟩ := by
  change liftPermFun τ j = _; simp [liftPermFun, hj]

private theorem liftPerm_blockShift_zz {n c : ℕ} (h : c + 0 + 0 ≤ n) :
    liftPerm (blockShift n c 0 0 h) = 1 := by
  ext j; have hlt (x : Fin (2 * n)) (hx : x.1 < n) : liftPerm (blockShift n c 0 0 h) x = x := by
    rw [liftPerm_apply_lt _ _ hx]
    exact Fin.ext (by
      change (blockShiftFun n c 0 0 h _).1 = _
      rw [blockShiftFun_val]; dsimp; split_ifs <;> omega)
  by_cases hj : j.1 < n; · exact congrArg Fin.val (hlt j hj)
  · have := congrArg Fin.rev (hlt j.rev ((rev_lt_iff j).mpr hj))
    rw [show liftPerm (blockShift n c 0 0 h) j.rev = (liftPerm (blockShift n c 0 0 h) j).rev from
      liftPermFun_rev _ j, Fin.rev_rev, Fin.rev_rev] at this; exact congrArg Fin.val this

private def revFlipFun (n k t : ℕ) (i : Fin (2 * n)) : Fin (2 * n) :=
  if (k ≤ i.1 ∧ i.1 < k + t) ∨ (k ≤ i.rev.1 ∧ i.rev.1 < k + t) then i.rev else i

private def revFlip (n k t : ℕ) : Equiv.Perm (Fin (2 * n)) :=
  have h i : revFlipFun n k t (revFlipFun n k t i) = i := by
    unfold revFlipFun; split_ifs <;> simp_all [Fin.rev_rev, or_comm]
  ⟨revFlipFun n k t, revFlipFun n k t, h, h⟩

private theorem revFlip_rev (n k t : ℕ) (i : Fin (2 * n)) :
    revFlip n k t i.rev = (revFlip n k t i).rev := by
  change revFlipFun n k t i.rev = (revFlipFun n k t i).rev
  unfold revFlipFun; simp only [Fin.rev_rev, or_comm]; split_ifs <;> simp

/-- The underlying permutation on `Fin (2n)` of the Bruhat representative `w_{k, t}`. -/
def bruhatPerm {n r' r k t : ℕ} (hr' : r' ≤ n) (hr : r ≤ n)
    (hadm : IsAdmissibleDoubleCoset n r' r k t) : Equiv.Perm (Fin (2 * n)) :=
  revFlip n k t * liftPerm (blockShift n (k + t) (r - (k + t)) (r' - (k + t)) (by
    have := adm_le hadm; omega))

theorem bruhatPerm_rev {n r' r k t : ℕ} (hr' : r' ≤ n) (hr : r ≤ n)
    (hadm : IsAdmissibleDoubleCoset n r' r k t) (i : Fin (2 * n)) :
    bruhatPerm hr' hr hadm i.rev = (bruhatPerm hr' hr hadm i).rev := by
  simp only [bruhatPerm, Equiv.Perm.mul_apply, liftPerm, Equiv.coe_fn_mk, liftPermFun_rev,
    revFlip_rev]

/-- Explicit Bruhat double-coset representative `w_{k,t} ∈ U(n, n)` for admissible `(k, t)`. -/
def bruhatRep {K : Type*} [CommRing K] (σ : K →+* K) {n r' r k t : ℕ}
    (hr' : r' ≤ n) (hr : r ≤ n) (hadm : IsAdmissibleDoubleCoset n r' r k t) :
    splitUnitaryGroup σ n :=
  signedPermUnitary σ (bruhatPerm hr' hr hadm) (bruhatPerm_rev hr' hr hadm)

theorem bruhatRep_def {K : Type*} [CommRing K] (σ : K →+* K) {n r' r k t : ℕ}
    (hr' : r' ≤ n) (hr : r ≤ n) (hadm : IsAdmissibleDoubleCoset n r' r k t) :
    bruhatRep σ hr' hr hadm =
      signedPermUnitary σ (bruhatPerm hr' hr hadm) (bruhatPerm_rev hr' hr hadm) := by rfl

theorem bruhatPerm_apply_lt_n {n r' r k t : ℕ} (hr' : r' ≤ n) (hr : r ≤ n)
    (hadm : IsAdmissibleDoubleCoset n r' r k t) (i : Fin (2 * n)) (hi : i.1 < n) :
    (bruhatPerm hr' hr hadm i).1 =
      if i.1 < k then i.1
      else if i.1 < k + t then 2 * n - 1 - i.1
      else if i.1 < r then i.1 + (r' - (k + t))
      else if i.1 < r + (r' - (k + t)) then i.1 - (r - (k + t))
      else i.1 := by
  have := adm_le hadm
  unfold bruhatPerm; rw [Equiv.Perm.mul_apply, liftPerm_apply_lt _ _ hi]
  set x : Fin (2 * n) :=
    ⟨(blockShift n (k + t) (r - (k + t)) (r' - (k + t)) (by omega) ⟨i.1, hi⟩).1, by omega⟩
  have hx : x.1 = if i.1 < k + t then i.1 else if i.1 < r then i.1 + (r' - (k + t))
      else if i.1 < r + (r' - (k + t)) then i.1 - (r - (k + t)) else i.1 := by
    change (blockShiftFun _ _ _ _ _ _).1 = _; rw [blockShiftFun_val]; dsimp; split_ifs <;> omega
  change (revFlipFun n k t x).1 = _; unfold revFlipFun; have := Fin.val_rev x
  split_ifs at hx ⊢ <;> omega

private theorem bruhatPerm_apply_lt {n r' r k t : ℕ} (hr' : r' ≤ n) (hr : r ≤ n)
    (hadm : IsAdmissibleDoubleCoset n r' r k t) (i : Fin r) :
    (bruhatPerm hr' hr hadm ⟨i.1, by omega⟩).1 =
      if i.1 < k then i.1 else if i.1 < k + t then 2 * n - 1 - i.1 else i.1 + (r' - (k + t)) := by
  have h := bruhatPerm_apply_lt_n hr' hr hadm ⟨i.1, by omega⟩ (by dsimp; omega)
  simp only [show i.1 < r from i.2, ↓reduceIte] at h; exact h

private abbrev BruhatIdx (r' r k t : ℕ) :=
  (Fin k ⊕ Fin t ⊕ Fin (r' - k - t)) ⊕ (Fin t ⊕ Fin (r - k - t))

private def bruhatTargetIdx {n r' r k t : ℕ} (hr' : r' ≤ n) (hr : r ≤ n)
    (hadm : IsAdmissibleDoubleCoset n r' r k t) : BruhatIdx r' r k t → Fin (2 * n)
  | .inl (.inl i) => ⟨i.1, by have := adm_le hadm; omega⟩
  | .inl (.inr (.inl i)) => ⟨k + i.1, by have := adm_le hadm; omega⟩
  | .inl (.inr (.inr i)) => ⟨k + t + i.1, by have := adm_le hadm; omega⟩
  | .inr (.inl i) => (⟨k + i.1, by have := adm_le hadm; omega⟩ : Fin (2 * n)).rev
  | .inr (.inr i) => ⟨r' + i.1, by have := adm_le hadm; omega⟩

private theorem bruhatTargetIdx_inj {n r' r k t : ℕ} (hr' : r' ≤ n) (hr : r ≤ n)
    (hadm : IsAdmissibleDoubleCoset n r' r k t) :
    Function.Injective (bruhatTargetIdx hr' hr hadm) := by
  have := adm_le hadm
  rintro ((i | (i | i)) | (i | i)) ((j | (j | j)) | (j | j)) heq <;>
    have hval := congrArg Fin.val heq <;> simp only [bruhatTargetIdx, Fin.val_rev] at hval <;>
    first | exact congrArg _ (congrArg _ (Fin.ext (by omega)))
          | exact congrArg _ (congrArg _ (congrArg _ (Fin.ext (by omega)))) | omega

private def bruhatCrossGram (K : Type*) [CommRing K] {k t a b : ℕ} :
    (Fin k ⊕ Fin t ⊕ Fin a) → (Fin t ⊕ Fin b) → K
  | .inr (.inl i), .inl j => if i = j then 1 else 0
  | _, _ => 0

private theorem bruhatTargetIdx_pairing {K : Type*} [CommRing K] (σ : K →+* K)
    {n r' r k t : ℕ} (hr' : r' ≤ n) (hr : r ≤ n) (hadm : IsAdmissibleDoubleCoset n r' r k t)
    (p q) : hermitianPairing σ (splitSkewForm K n)
      (Pi.single (bruhatTargetIdx hr' hr hadm p) (1 : K))
      (Pi.single (bruhatTargetIdx hr' hr hadm q) (1 : K)) =
      match p, q with
      | .inl _, .inl _ => 0 | .inr _, .inr _ => 0
      | .inl p', .inr q' => bruhatCrossGram K p' q'
      | .inr p', .inl q' => -bruhatCrossGram K q' p' := by
  rw [hp_single_single]; have := adm_le hadm
  rcases p with (i | (i | i)) | (i | i) <;> rcases q with (j | (j | j)) | (j | j) <;>
    simp only [bruhatTargetIdx, bruhatCrossGram, splitSkewForm_apply, Fin.val_rev, neg_zero] <;>
    (have := i.2; have := j.2; split_ifs <;> first | rfl | omega | simp)

section BruhatField
variable {F : Type*} [Field F] {σ : F →+* F} {n r' r : ℕ}
open Submodule (mem_sup mem_sup_left mem_sup_right mem_inf mem_bot mem_map map_span
  span_le subset_span finrank_mono finrank_sup_add_finrank_inf_eq)
local notation "⟪" u ", " v "⟫" => hermitianPairing σ (splitSkewForm F n) u v
local notation "V₂" => Fin (2 * n) → F
local notation "S₂" => Submodule F (Fin (2 * n) → F)
local notation "O⊥" => orthComp σ n
local notation "Uₙ" => splitUnitaryGroup σ n
local notation "X_" => stdIsotropicSubspace F n
/-- The double-coset invariant `(dim(X_{r'} ∩ g(X_r)), r - dim(g(X_r) ∩ X_{r'}⊥))` on `U(n, n)`. -/
noncomputable def doubleCosetInvariant (σ : F →+* F) {n r' r : ℕ} (hr' : r' ≤ n) (hr : r ≤ n)
    (g : splitUnitaryGroup σ n) : ℕ × ℕ :=
  (finrank F ↥(stdIsotropicSubspace F n r' hr' ⊓
      (stdIsotropicSubspace F n r hr).map (toLin' g.1.val)),
   r - finrank F ↥((stdIsotropicSubspace F n r hr).map (toLin' g.1.val) ⊓
      orthComp σ n (stdIsotropicSubspace F n r' hr')))

private noncomputable def linEquivOfUnitary (g : Uₙ) : V₂ ≃ₗ[F] V₂ :=
  { toLin' g.1.val with
    invFun := toLin' g.1.inv
    left_inv := fun _ ↦ by simp [toLin'_apply, mulVec_mulVec]
    right_inv := fun _ ↦ by simp [toLin'_apply, mulVec_mulVec] }

private theorem finrank_map_unitary (g : Uₙ) (S : S₂) :
    finrank F ↥(S.map (toLin' g.1.val)) = finrank F S := (linEquivOfUnitary g).finrank_map_eq S

private theorem map_mul_unitary (a b : Uₙ) (S : S₂) :
    S.map (toLin' (a * b).1.val) = (S.map (toLin' b.1.val)).map (toLin' a.1.val) := by
  rw [show toLin' (a * b).1.val = (toLin' a.1.val).comp (toLin' b.1.val) by
    ext v; simp [toLin'_apply], Submodule.map_comp]

private theorem map_orthComp_eq (g : Uₙ) (S : S₂) :
    (O⊥ S).map (toLin' g.1.val) = O⊥ (S.map (toLin' g.1.val)) := by
  ext x; simp only [mem_map, mem_orthComp_iff]; constructor
  · rintro ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    simpa [toLin'_apply] using (hermitianPairing_mulVec_of_mem_unitaryGroup g.2 u v).trans (hu v hv)
  · intro hx; refine ⟨g.1.inv *ᵥ x, fun v hv ↦ ?_, by simp [toLin'_apply, mulVec_mulVec]⟩
    have h2 := hermitianPairing_mulVec_of_mem_unitaryGroup g.2 (g.1.inv *ᵥ x) v
    rw [mulVec_mulVec, g.1.val_inv, one_mulVec] at h2
    exact h2.symm.trans (hx (g.1.val *ᵥ v) ⟨v, hv, rfl⟩)

private theorem isIso_map_unitary (hr : r ≤ n) (g : Uₙ) :
    (X_ r hr).map (toLin' g.1.val) ≤ O⊥ ((X_ r hr).map (toLin' g.1.val)) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  simpa [toLin'_apply] using (hermitianPairing_mulVec_of_mem_unitaryGroup g.2 u v).trans
    (isTotallyIsotropic_stdIsotropicSubspace σ hr hu hv)

/-- `doubleCosetInvariant` is invariant under left multiplication by `Q_{r'}`. -/
theorem doubleCosetInvariant_mul_left (hr' : r' ≤ n) (hr : r ≤ n)
    (q' : klingenParabolic σ n r' hr') (g : splitUnitaryGroup σ n) :
    doubleCosetInvariant σ hr' hr (q'.1 * g) = doubleCosetInvariant σ hr' hr g := by
  let e := linEquivOfUnitary q'.1; set A := X_ r' hr'; set Y := (X_ r hr).map (toLin' g.1.val)
  have hA : A.map (toLin' q'.1.1.val) = A := (mem_klingenParabolic_iff_map_eq hr').mp q'.2
  have hAo : (O⊥ A).map (toLin' q'.1.1.val) = O⊥ A := by rw [map_orthComp_eq, hA]
  have h1 : (A ⊓ Y).map e.toLinearMap = A ⊓ Y.map (toLin' q'.1.1.val) := by
    rw [Submodule.map_inf _ e.injective]; exact congrArg (· ⊓ _) hA
  have h2 : (Y ⊓ O⊥ A).map e.toLinearMap = Y.map (toLin' q'.1.1.val) ⊓ O⊥ A := by
    rw [Submodule.map_inf _ e.injective]; exact congrArg (_ ⊓ ·) hAo
  unfold doubleCosetInvariant; rw [map_mul_unitary]
  change (finrank F ↥(A ⊓ Y.map _), r - finrank F ↥(Y.map _ ⊓ O⊥ A)) = _
  rw [← h1, ← h2, e.finrank_map_eq, e.finrank_map_eq]

/-- `doubleCosetInvariant` is invariant under right multiplication by `Q_r`. -/
theorem doubleCosetInvariant_mul_right (hr' : r' ≤ n) (hr : r ≤ n)
    (g : splitUnitaryGroup σ n) (q : klingenParabolic σ n r hr) :
    doubleCosetInvariant σ hr' hr (g * q.1) = doubleCosetInvariant σ hr' hr g := by
  unfold doubleCosetInvariant; rw [map_mul_unitary, (mem_klingenParabolic_iff_map_eq hr).mp q.2]

private theorem finrank_inf_orth_symm (hσ : Function.Involutive σ) (A Y : S₂) :
    finrank F ↥(A ⊓ O⊥ Y) + finrank F Y = finrank F ↥(Y ⊓ O⊥ A) + finrank F A := by
  have h1 := finrank_orthComp hσ (A ⊓ O⊥ Y); have h2 := finrank_sup_add_finrank_inf_eq (O⊥ A) Y
  have h3 := finrank_orthComp hσ A; rw [orthComp_inf hσ, orthComp_orthComp hσ] at h1
  rw [inf_comm] at h2; omega

/-- Every element `g ∈ U(n, n)` produces admissible invariants `(k, t)`. -/
theorem doubleCosetInvariant_admissible (hσ : Function.Involutive σ) (hr' : r' ≤ n) (hr : r ≤ n)
    (g : splitUnitaryGroup σ n) :
    IsAdmissibleDoubleCoset n r' r (doubleCosetInvariant σ hr' hr g).1
      (doubleCosetInvariant σ hr' hr g).2 := by
  set A := X_ r' hr'; set Y := (X_ r hr).map (toLin' g.1.val)
  have hdA : finrank F A = r' := finrank_stdIsotropicSubspace hr'
  have hdY : finrank F Y = r := by rw [finrank_map_unitary, finrank_stdIsotropicSubspace]
  have hA_iso : A ≤ O⊥ A := fun _ hu _ hv ↦ isTotallyIsotropic_stdIsotropicSubspace σ hr' hu hv
  have hY_iso : Y ≤ O⊥ Y := isIso_map_unitary hr g
  have h1 : finrank F ↥(A ⊓ Y) ≤ r' := hdA ▸ finrank_mono inf_le_left
  have h2 : finrank F ↥(A ⊓ Y) ≤ r := hdY ▸ finrank_mono inf_le_right
  have h3 : finrank F ↥(A ⊓ Y) ≤ finrank F ↥(Y ⊓ O⊥ A) :=
    finrank_mono fun _ ⟨hA, hY⟩ ↦ ⟨hY, hA_iso hA⟩
  have h4 : finrank F ↥(Y ⊓ O⊥ A) ≤ r := hdY ▸ finrank_mono inf_le_left
  have hAY := finrank_inf_orth_symm hσ A Y; rw [hdA, hdY] at hAY
  have h5 : finrank F ↥(A ⊓ Y) ≤ finrank F ↥(A ⊓ O⊥ Y) :=
    finrank_mono fun _ ⟨hA, hY⟩ ↦ ⟨hA, hY_iso hY⟩
  have hZ_iso : A ⊔ (Y ⊓ O⊥ A) ≤ O⊥ (A ⊔ (Y ⊓ O⊥ A)) := by
    rw [orthComp_sup]; refine sup_le (le_inf hA_iso fun a ha y hy ↦ by
      rw [hermitianPairing_skew hσ, hy.2 a ha]; simp)
      (le_inf inf_le_right (le_trans inf_le_left (le_trans hY_iso fun _ hy _ hz ↦ hy _ hz.1)))
  have := finrank_mono hZ_iso; have := finrank_orthComp hσ (A ⊔ (Y ⊓ O⊥ A))
  have hZ_eq := finrank_sup_add_finrank_inf_eq A (Y ⊓ O⊥ A)
  rw [show A ⊓ (Y ⊓ O⊥ A) = A ⊓ Y from le_antisymm (fun _ ⟨hA, hY, _⟩ ↦ ⟨hA, hY⟩)
    (fun _ ⟨hA, hY⟩ ↦ ⟨hA, hY, hA_iso hA⟩), hdA] at hZ_eq
  unfold IsAdmissibleDoubleCoset doubleCosetInvariant
  change finrank F ↥(A ⊓ Y) ≤ min r' r ∧
    r - finrank F ↥(Y ⊓ O⊥ A) ≤ min (r' - finrank F ↥(A ⊓ Y)) (r - finrank F ↥(A ⊓ Y)) ∧
    r' + r ≤ n + finrank F ↥(A ⊓ Y) + (r - finrank F ↥(Y ⊓ O⊥ A))
  exact ⟨le_min h1 h2, le_min (by omega) (by omega), by omega⟩

private def coordSubspace {m : ℕ} (S : Finset (Fin m)) :
    Submodule F (Fin m → F) where
  carrier := {v | ∀ j, j ∉ S → v j = 0}
  zero_mem' _ _ := rfl; add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
  smul_mem' _ _ hx j hj := by simp [hx j hj]

private theorem finrank_coordSubspace {m : ℕ} (S : Finset (Fin m)) :
    finrank F (coordSubspace (F := F) S) = S.card := by
  let e : (S → F) ≃ₗ[F] coordSubspace (F := F) S :=
    ⟨⟨⟨fun c ↦ ⟨fun j ↦ if h : j ∈ S then c ⟨j, h⟩ else 0, fun j hj ↦ by simp [hj]⟩,
      fun _ _ ↦ Subtype.ext (funext fun j ↦ by simp; split_ifs <;> simp)⟩,
      fun _ _ ↦ Subtype.ext (funext fun j ↦ by simp)⟩, fun v j ↦ v.1 j.1,
      fun _ ↦ by ext j; simp [j.2],
      fun v ↦ Subtype.ext (funext fun j ↦ by by_cases h : j ∈ S <;> simp [h, v.2 j])⟩
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- The explicit representative `bruhatRep` realizes the exact invariant `(k, t)`. -/
theorem doubleCosetInvariant_bruhatRep {k t : ℕ} (hr' : r' ≤ n) (hr : r ≤ n)
    (hadm : IsAdmissibleDoubleCoset n r' r k t) :
    doubleCosetInvariant σ hr' hr (bruhatRep σ hr' hr hadm) = (k, t) := by
  let SA : Finset (Fin (2 * n)) := Finset.univ.filter (·.1 < r')
  let SAo : Finset (Fin (2 * n)) := Finset.univ.filter (·.1 < 2 * n - r')
  let fp : Fin r → Fin (2 * n) := fun i ↦ bruhatPerm hr' hr hadm ⟨i.1, by omega⟩
  let SY : Finset (Fin (2 * n)) := Finset.univ.image fp
  have hA : X_ r' hr' = coordSubspace (F := F) SA := by
    ext v; simp [coordSubspace, SA, mem_stdIsotropicSubspace_iff]
  have hAo : O⊥ (X_ r' hr') = coordSubspace (F := F) SAo := by
    ext v; simp only [mem_orthComp_iff, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, SAo, Finset.mem_filter, Finset.mem_univ, true_and,
      not_lt]; refine ⟨fun hv j hj ↦ ?_, fun hv y hy ↦ ?_⟩
    · have h0 := hv (Pi.single j.rev 1) (by
        rw [stdIsotropicSubspace_def]; exact subset_span ⟨⟨j.rev.1, by rw [Fin.val_rev]; omega⟩,
          rfl⟩)
      rw [hp_right_single, Fin.rev_rev, splitSkewForm_apply,
        show j.1 + j.rev.1 = 2 * n - 1 by rw [Fin.val_rev]; omega] at h0
      simp only [↓reduceIte, show ¬ j.1 < n by omega, mul_neg, mul_one, neg_eq_zero] at h0
      exact (map_eq_zero σ).mp h0
    · rw [hermitianPairing_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : r' ≤ j.1; · simp [(mem_stdIsotropicSubspace_iff hr').mp hy j hj]
      · by_cases hi : 2 * n - r' ≤ i.1; · simp [hv i hi]
        · simp only [splitSkewForm_apply, show i.1 + j.1 ≠ 2 * n - 1 by omega, ↓reduceIte]
          split_ifs <;> simp
  have hinjY : Function.Injective fp := fun _ _ h ↦
    Fin.ext (by simpa using congrArg Fin.val ((bruhatPerm hr' hr hadm).injective h))
  have hY : (X_ r hr).map (toLin' (bruhatRep σ hr' hr hadm).1.val) = coordSubspace (F := F) SY := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (by
      rw [finrank_map_unitary, finrank_stdIsotropicSubspace, finrank_coordSubspace,
        Finset.card_image_of_injective _ hinjY, Finset.card_univ, Fintype.card_fin])
    rw [stdIsotropicSubspace_def, map_span, span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [toLin'_apply, bruhatRep, signedPermUnitary_mulVec_single]
    exact Submodule.smul_mem _ _ fun j hj ↦ Pi.single_eq_of_ne
      (fun h ↦ hj (by rw [h]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)) _
  have hinf (T₁ T₂ : Finset (Fin (2 * n))) :
      coordSubspace (F := F) T₁ ⊓ coordSubspace (F := F) T₂ = coordSubspace (F := F) (T₁ ∩ T₂) := by
    ext v; simp only [mem_inf, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.mem_inter, not_and_or]
    exact ⟨fun ⟨h1, h2⟩ j hj ↦ hj.elim (h1 j) (h2 j),
      fun h ↦ ⟨fun j hj ↦ h j (.inl hj), fun j hj ↦ h j (.inr hj)⟩⟩
  have := adm_le hadm
  have himg (P : Fin (2 * n) → Prop) [DecidablePred P] :
      (Finset.univ.filter P ∩ SY).card = (Finset.univ.filter fun i : Fin r ↦ P (fp i)).card :=
    (Finset.card_bij (fun i _ ↦ fp i) (fun _ _ ↦ by simp_all [SY]) (fun _ _ _ _ h ↦ hinjY h)
      fun _ hj ↦ by simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, SY,
        Finset.mem_image] at hj; rcases hj with ⟨hP, i, rfl⟩; exact ⟨i, by simp [hP], rfl⟩).symm
  have hIco (a b : ℕ) (hab : a + b ≤ r) :
      (Finset.univ.filter fun i : Fin r ↦ a ≤ i.1 ∧ i.1 < a + b).card = b :=
    (Finset.card_bij (s := (Finset.univ : Finset (Fin b))) (fun j _ ↦ (⟨a + j.1, by omega⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                    exact ⟨⟨i.1 - a, by omega⟩, Finset.mem_univ _,
                      Fin.ext (by dsimp; omega)⟩).symm.trans
      (by simp)
  have hcard1 : (SA ∩ SY).card = k := by
    rw [himg (·.1 < r'), show (Finset.univ.filter fun i : Fin r ↦ (fp i).1 < r') =
      Finset.univ.filter fun i : Fin r ↦ 0 ≤ i.1 ∧ i.1 < 0 + k by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, zero_add]
        have hpi := bruhatPerm_apply_lt hr' hr hadm i; dsimp only [fp]; split_ifs at hpi <;> omega]
    exact hIco 0 k (by omega)
  have hcard2 : (SY ∩ SAo).card = r - t := by
    rw [Finset.inter_comm, himg (·.1 < 2 * n - r'),
      show (Finset.univ.filter fun i : Fin r ↦ (fp i).1 < 2 * n - r') =
        Finset.univ.filter fun i : Fin r ↦ ¬ (k ≤ i.1 ∧ i.1 < k + t) by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hpi := bruhatPerm_apply_lt hr' hr hadm i
          dsimp only [fp]; split_ifs at hpi <;> omega]
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
      (fun i : Fin r ↦ k ≤ i.1 ∧ i.1 < k + t)
    rw [hIco k t (by omega), Finset.card_univ, Fintype.card_fin] at hc; omega
  unfold doubleCosetInvariant
  rw [hAo, hA, hY, hinf, hinf, finrank_coordSubspace, finrank_coordSubspace, hcard1, hcard2]
  exact Prod.ext rfl (by omega)

/-- Distinct admissible parameters `(k, t)` yield disjoint double cosets `Q_{r'} w_{k,t} Q_r`. -/
theorem bruhat_doubleCoset_disjoint {k₁ t₁ k₂ t₂ : ℕ} (hr' : r' ≤ n) (hr : r ≤ n)
    (h₁ : IsAdmissibleDoubleCoset n r' r k₁ t₁) (h₂ : IsAdmissibleDoubleCoset n r' r k₂ t₂)
    (q' : klingenParabolic σ n r' hr') (q : klingenParabolic σ n r hr)
    (heq : q'.1 * bruhatRep σ hr' hr h₁ * q.1 = bruhatRep σ hr' hr h₂) : k₁ = k₂ ∧ t₁ = t₂ := by
  have hinv := congrArg (doubleCosetInvariant σ hr' hr) heq
  rw [doubleCosetInvariant_mul_right, doubleCosetInvariant_mul_left,
    doubleCosetInvariant_bruhatRep, doubleCosetInvariant_bruhatRep] at hinv
  exact Prod.mk.inj hinv

private theorem map_le_of_basis {V : Type*} [AddCommGroup V] [Module F V]
    {S T : Submodule F V} {ι : Type*} (L : V →ₗ[F] V) (bS : Module.Basis ι F S)
    (h : ∀ i, L (bS i).1 ∈ T) : S.map L ≤ T := by
  rw [← Submodule.range_subtype S, ← Submodule.map_top, ← bS.span_eq, map_span, map_span, span_le]
  rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩; exact h i

private theorem finrank_compl {P R Q : S₂} (hs : P ⊔ R = Q) (hi : P ⊓ R = ⊥) :
    finrank F P + finrank F R = finrank F Q := by
  have := finrank_sup_add_finrank_inf_eq P R; rw [hs, hi, finrank_bot, add_zero] at this
  exact this.symm

/-- Complete Bruhat double-coset exhaustiveness for `Q_{r'} \ U(n, n) / Q_r` over any field of
characteristic `≠ 2`. -/
theorem bruhat_doubleCoset_exhaustive (hσ : Function.Involutive σ) (h2 : (2 : F) ≠ 0)
    (hr' : r' ≤ n) (hr : r ≤ n) (g : splitUnitaryGroup σ n) :
    ∃ (k t : ℕ) (hadm : IsAdmissibleDoubleCoset n r' r k t)
      (q' : klingenParabolic σ n r' hr') (q : klingenParabolic σ n r hr),
      g = q'.1 * bruhatRep σ hr' hr hadm * q.1 := by
  set A := X_ r' hr'; set Y := (X_ r hr).map (toLin' g.1.val)
  set k := (doubleCosetInvariant σ hr' hr g).1; set t := (doubleCosetInvariant σ hr' hr g).2
  have hadm : IsAdmissibleDoubleCoset n r' r k t := doubleCosetInvariant_admissible hσ hr' hr g
  have := adm_le hadm
  have hdA : finrank F A = r' := finrank_stdIsotropicSubspace hr'
  have hdY : finrank F Y = r := by rw [finrank_map_unitary, finrank_stdIsotropicSubspace]
  have hA_iso : A ≤ O⊥ A := fun _ hu _ hv ↦ isTotallyIsotropic_stdIsotropicSubspace σ hr' hu hv
  have hY_iso : Y ≤ O⊥ Y := isIso_map_unitary hr g
  set I := A ⊓ Y; set AK := A ⊓ O⊥ Y; set YK := Y ⊓ O⊥ A; have hk_eq : finrank F I = k := rfl
  have hdYK : finrank F YK = r - t := by
    have : finrank F YK ≤ r := hdY ▸ finrank_mono inf_le_left
    change finrank F YK = r - (r - finrank F YK); omega
  have hdAK : finrank F AK = r' - t := by
    have := finrank_inf_orth_symm hσ A Y; rw [hdA, hdY] at this
    change finrank F ↥(A ⊓ O⊥ Y) = r' - t; change finrank F ↥(Y ⊓ O⊥ A) = r - t at hdYK; omega
  rcases compl_in_sub (fun _ ⟨hA, hY⟩ ↦ ⟨hA, hY_iso hY⟩ : I ≤ AK) with ⟨A2, hA2_sup, hA2_inf⟩
  rcases compl_in_sub (inf_le_left : AK ≤ A) with ⟨A1, hA1_sup, hA1_inf⟩
  rcases compl_in_sub (fun _ ⟨hA, hY⟩ ↦ ⟨hY, hA_iso hA⟩ : I ≤ YK) with ⟨Y2, hY2_sup, hY2_inf⟩
  rcases compl_in_sub (inf_le_left : YK ≤ Y) with ⟨Y1, hY1_sup, hY1_inf⟩
  have hA_eq : I ⊔ A2 ⊔ A1 = A := by rwa [hA2_sup]
  have hY_eq : I ⊔ Y2 ⊔ Y1 = Y := by rwa [hY2_sup]
  have hdA2 : finrank F A2 = r' - k - t := by
    have := finrank_compl hA2_sup hA2_inf; rw [hdAK, hk_eq] at this; omega
  have hdA1 : finrank F A1 = t := by
    have := finrank_compl hA1_sup hA1_inf; rw [hdA, hdAK] at this; omega
  have hdY2 : finrank F Y2 = r - k - t := by
    have := finrank_compl hY2_sup hY2_inf; rw [hdYK, hk_eq] at this; omega
  have hdY1 : finrank F Y1 = t := by
    have := finrank_compl hY1_sup hY1_inf; rw [hdY, hdYK] at this; omega
  let bI := (Module.finBasis F I).reindex (finCongr hk_eq)
  let bA1 := (Module.finBasis F A1).reindex (finCongr hdA1)
  let bA2 := (Module.finBasis F A2).reindex (finCongr hdA2)
  let bY2 := (Module.finBasis F Y2).reindex (finCongr hdY2)
  let Φ : Y1 →ₗ[F] (Fin t → F) := LinearMap.pi fun i ↦ (hpLin σ n (bA1 i).1).comp Y1.subtype
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro y hy; have hyY : y.1 ∈ Y := hY1_sup ▸ mem_sup_right y.2
    have hyAo : y.1 ∈ O⊥ A := fun a ha ↦ by
      rcases mem_sup.mp (hA1_sup.symm ▸ ha) with ⟨aK, haK, a1, ha1, rfl⟩
      rw [hermitianPairing_skew hσ, hp_add_l, haK.2 y.1 hyY, zero_add,
        show a1 = ∑ i, bA1.repr ⟨a1, ha1⟩ i • (bA1 i).1 from coe_sum_basis bA1 ⟨a1, ha1⟩,
        hp_sum_l, Finset.sum_eq_zero fun i _ ↦ by
          rw [show ⟪(bA1 i).1, y.1⟫ = 0 from congrFun hy i, mul_zero], map_zero, neg_zero]
    exact Subtype.ext ((mem_bot F).mp (hY1_inf ▸ (⟨⟨hyY, hyAo⟩, y.2⟩ : y.1 ∈ YK ⊓ Y1)))
  let eΦ := LinearEquiv.ofBijective Φ ⟨hΦ_inj, fun _ ↦ by
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.ker_eq_bot.mpr hΦ_inj, finrank_bot, add_zero, hdY1] at hrk
    exact LinearMap.mem_range.mp
      ((Submodule.eq_top_of_finrank_eq (by rw [hrk, Module.finrank_fin_fun])) ▸ Submodule.mem_top)⟩
  let bY1 : Module.Basis (Fin t) F Y1 := (Pi.basisFun F (Fin t)).map eΦ.symm
  let vecA : Fin k ⊕ Fin t ⊕ Fin (r' - k - t) → A
    | .inl i => ⟨(bI i).1, (bI i).2.1⟩ | .inr (.inl i) => ⟨(bA1 i).1,
      (hA1_sup ▸ le_sup_right) (bA1 i).2⟩
    | .inr (.inr i) => ⟨(bA2 i).1, (le_trans (hA2_sup ▸ le_sup_right) inf_le_left : A2 ≤
      A) (bA2 i).2⟩
  let vecY : Fin t ⊕ Fin (r - k - t) → Y
    | .inl i => ⟨(bY1 i).1, (hY1_sup ▸ le_sup_right) (bY1 i).2⟩
    | .inr i => ⟨(bY2 i).1, (le_trans (hY2_sup ▸ le_sup_right) inf_le_left : Y2 ≤ Y) (bY2 i).2⟩
  let vec : BruhatIdx r' r k t → ↥(A ⊔ Y) :=
    Sum.elim (fun p ↦ ⟨(vecA p).1, mem_sup_left (vecA p).2⟩)
      (fun q ↦ ⟨(vecY q).1, mem_sup_right (vecY q).2⟩)
  have hspan : ⊤ ≤ Submodule.span F (Set.range vec) := by
    have hsp {S : S₂} {ι : Type} (bS : Module.Basis ι F S) (inj : ι → BruhatIdx r' r k t)
        (hv : ∀ i, (vec (inj i)).1 =
          (bS i).1) : S ≤ Submodule.span F (Set.range fun p ↦ (vec p).1) := by
      simpa using map_le_of_basis (T := Submodule.span F (Set.range fun p ↦ (vec p).1))
        LinearMap.id bS fun i ↦ subset_span ⟨inj i, by simp [hv i]⟩
    have hAYW : A ⊔ Y ≤ (Submodule.span F (Set.range vec)).map (A ⊔ Y).subtype := by
      rw [map_span, ← Set.range_comp]; nth_rw 1 [← hA_eq, ← hY_eq]
      exact sup_le (sup_le (sup_le (hsp bI (.inl ∘ .inl) fun _ ↦ rfl)
          (hsp bA2 (.inl ∘ .inr ∘ .inr) fun _ ↦ rfl)) (hsp bA1 (.inl ∘ .inr ∘ .inl) fun _ ↦ rfl))
        (sup_le (sup_le (hsp bI (.inl ∘ .inl) fun _ ↦ rfl)
          (hsp bY2 (.inr ∘ .inr) fun _ ↦ rfl)) (hsp bY1 (.inr ∘ .inl) fun _ ↦ rfl))
    intro x _; rcases hAYW x.2 with ⟨y, hy, hyx⟩; rwa [show x = y from Subtype.ext hyx.symm]
  have hcard : Fintype.card (BruhatIdx r' r k t) = finrank F ↥(A ⊔ Y) := by
    have := finrank_sup_add_finrank_inf_eq A Y
    rw [hdA, hdY, hk_eq] at this; simp only [BruhatIdx, Fintype.card_sum, Fintype.card_fin]; omega
  let b := basisOfTopLeSpanOfCardEqFinrank vec hspan hcard
  have hb_eq p : (b p).1 = (vec p).1 := by simp [b, basisOfTopLeSpanOfCardEqFinrank]
  let idx := bruhatTargetIdx hr' hr hadm
  let f : ↥(A ⊔ Y) →ₗ[F] V₂ := b.constr F fun p ↦ Pi.single (idx p) 1
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro u hu
    have hlin : LinearIndependent F (fun p : BruhatIdx r' r k t ↦ (Pi.single (idx p) (1 : F) : V₂))
      := by
      convert (Pi.basisFun F (Fin (2 * n))).linearIndependent.comp idx
        (bruhatTargetIdx_inj hr' hr hadm) using 1; ext p j; simp [Pi.basisFun_apply]
    have hsum : ∑ p, b.repr u p • (Pi.single (idx p) (1 : F) : V₂) = 0 := by
      have := congrArg f (b.sum_repr u); rw [map_sum] at this
      simpa [f, map_smul, Module.Basis.constr_basis, hu] using this
    rw [← b.sum_repr u]
    exact Finset.sum_eq_zero fun p _ ↦ by rw [(Fintype.linearIndependent_iff.mp hlin) _ hsum p,
      zero_smul]
  have hbG p q : ⟪(b p).1, (b q).1⟫ = ⟪Pi.single (idx p) (1 : F), Pi.single (idx q) 1⟫ := by
    have hcross p q : ⟪(vecA p).1, (vecY q).1⟫ = bruhatCrossGram F p q := by
      rcases p with i | (i | i); · exact hY_iso (bI i).2.2 _ (vecY q).2
      · rcases q with j | j
        · have h1 : Φ (bY1 j) = Pi.single j 1 := by
            rw [show bY1 j = eΦ.symm (Pi.single j 1) by simp [bY1]]; exact eΦ.apply_symm_apply _
          simpa [vecA, vecY, bruhatCrossGram, Φ, hpLin, Pi.single_apply,
            eq_comm] using congrFun h1 i
        · rw [hermitianPairing_skew hσ]; simp [vecA, vecY, bruhatCrossGram,
            (hY2_sup ▸ mem_sup_right (bY2 j).2).2 _ ((hA1_sup ▸ le_sup_right) (bA1 i).2)]
      · exact (hA2_sup ▸ mem_sup_right (bA2 i).2).2 _ (vecY q).2
    rw [bruhatTargetIdx_pairing, hb_eq p, hb_eq q]
    match p, q with
    | .inl p, .inl q => exact hA_iso (vecA p).2 _ (vecA q).2
    | .inr p, .inr q => exact hY_iso (vecY p).2 _ (vecY q).2
    | .inl p, .inr q => exact hcross p q
    | .inr p, .inl q =>
        change ⟪(vecY p).1, (vecA q).1⟫ = -bruhatCrossGram F q p
        rw [hermitianPairing_skew hσ, hcross q p]
        rcases q with _ | (_ | _) <;> rcases p with _ | _ <;> simp [bruhatCrossGram]
  have hf_iso (u v : ↥(A ⊔ Y)) : ⟪f u, f v⟫ = ⟪u.1, v.1⟫ := by
    have hfx x : f x = ∑ p, b.repr x p • Pi.single (idx p) 1 := by
      conv_lhs => rw [← b.sum_repr x]; simp only [f, map_sum, map_smul, Module.Basis.constr_basis]
    rw [hfx u, hfx v, coe_sum_basis b u, coe_sum_basis b v, hp_sum_lr, hp_sum_lr]
    exact Finset.sum_congr rfl fun p _ ↦ congrArg _ <|
      Finset.sum_congr rfl fun q _ ↦ congrArg _ (hbG p q).symm
  rcases witt_extension hσ h2 f hf_inj hf_iso with ⟨q₁', hq₁'⟩
  have hq₁'_app p : q₁'.1.val *ᵥ (vec p).1 = Pi.single (idx p) 1 := by
    rw [← hb_eq p, hq₁' (b p)]; simp [f]
  have hq₁'_A : q₁' ∈ klingenParabolic σ n r' hr' := by
    have hltA p (hp : (idx p).1 < r') : q₁'.1.val *ᵥ (vec p).1 ∈ A := by
      rw [hq₁'_app, mem_stdIsotropicSubspace_iff hr']
      exact fun j hj ↦ Pi.single_eq_of_ne (fun h ↦ by rw [h] at hj; omega) _
    have hle : A.map (toLin' q₁'.1.val) ≤ A := by
      nth_rw 1 [← hA_eq]; rw [Submodule.map_sup, Submodule.map_sup]
      refine sup_le (sup_le (map_le_of_basis _ bI fun i ↦ hltA (.inl (.inl i)) ?_)
          (map_le_of_basis _ bA2 fun i ↦ hltA (.inl (.inr (.inr i))) ?_))
        (map_le_of_basis _ bA1 fun i ↦ hltA (.inl (.inr (.inl i))) ?_)
      · dsimp [idx, bruhatTargetIdx]; omega
      · dsimp [idx, bruhatTargetIdx]; omega
      · dsimp [idx, bruhatTargetIdx]; omega
    exact (mem_klingenParabolic_iff hr').mpr fun a ha ↦ hle ⟨a, ha, rfl⟩
  let w := bruhatRep σ hr' hr hadm; let Y₀ := (X_ r hr).map (toLin' w.1.val)
  have hY₀_p (i : Fin r) p (he : (idx p).1 = (bruhatPerm hr' hr hadm ⟨i.1, by omega⟩).1) :
      q₁'.1.val *ᵥ (vec p).1 ∈ Y₀ := by
    rw [hq₁'_app, show idx p = bruhatPerm hr' hr hadm ⟨i.1, by omega⟩ from Fin.ext he]
    have hmv := signedPermUnitary_mulVec_single (K := F) σ (bruhatPerm hr' hr hadm)
      (bruhatPerm_rev hr' hr hadm) ⟨i.1, by omega⟩
    simp only [show i.1 < n by omega, ↓reduceIte, one_smul] at hmv
    exact ⟨Pi.single ⟨i.1, by omega⟩ 1, by rw [stdIsotropicSubspace_def]; exact subset_span ⟨i,
      rfl⟩, hmv⟩
  have hq₁'_Y : Y.map (toLin' q₁'.1.val) = Y₀ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (by
      rw [finrank_map_unitary, hdY, finrank_map_unitary, finrank_stdIsotropicSubspace])
    rw [← hY_eq, Submodule.map_sup, Submodule.map_sup]
    refine sup_le (sup_le (map_le_of_basis _ bI fun i ↦ hY₀_p ⟨i.1, by omega⟩ (.inl (.inl i)) (by
        have h := bruhatPerm_apply_lt hr' hr hadm ⟨i.1, by omega⟩
        dsimp only [idx, bruhatTargetIdx] at h ⊢; split_ifs at h <;> omega))
      (map_le_of_basis _ bY2 fun i ↦ hY₀_p ⟨k + t + i.1, by omega⟩ (.inr (.inr i)) (by
        have h := bruhatPerm_apply_lt hr' hr hadm ⟨k + t + i.1, by omega⟩
        dsimp only [idx, bruhatTargetIdx] at h ⊢; split_ifs at h <;> omega)))
      (map_le_of_basis _ bY1 fun i ↦ hY₀_p ⟨k + i.1, by omega⟩ (.inr (.inl i)) (by
        have h := bruhatPerm_apply_lt hr' hr hadm ⟨k + i.1, by omega⟩
        dsimp only [idx, bruhatTargetIdx, Fin.val_rev] at h ⊢; split_ifs at h <;> omega))
  let q₂ : Uₙ := w⁻¹ * q₁' * g
  have hq₂_mem : q₂ ∈ klingenParabolic σ n r hr := by
    rw [mem_klingenParabolic_iff_map_eq hr]; dsimp only [q₂]
    rw [mul_assoc, map_mul_unitary, map_mul_unitary, hq₁'_Y, ← map_mul_unitary, inv_mul_cancel]
    ext v; simp
  refine ⟨k, t, hadm, ⟨q₁'⁻¹, (klingenParabolic σ n r' hr').inv_mem hq₁'_A⟩, ⟨q₂, hq₂_mem⟩, ?_⟩
  simp [q₂, w, mul_assoc]
end BruhatField

private theorem adm_w1 {n : ℕ} (hn : 1 ≤ n) : IsAdmissibleDoubleCoset n 1 1 0 1 :=
  ⟨by omega, by omega, by omega⟩

/-- The Klingen Weyl element `w_1 = w_{0,1} ∈ U(n, n)` swapping `e_0 ↔ e_{2n-1}` (`1 ≤ n`). -/
def klingenWeylOne {K : Type*} [CommRing K] (σ : K →+* K) {n : ℕ} (hn : 1 ≤ n) :
    splitUnitaryGroup σ n := bruhatRep σ hn hn (adm_w1 hn)

theorem klingenWeylOne_def {K : Type*} [CommRing K] (σ : K →+* K) {n : ℕ} (hn : 1 ≤ n) :
    klingenWeylOne σ hn = bruhatRep σ hn hn (k := 0) (t := 1)
      (isAdmissibleDoubleCoset_iff.mpr ⟨by omega, by omega, by omega⟩) := by rfl

/-- The intermediate Klingen Weyl element `w_mid = w_{0,0} ∈ U(n, n)` (`2 ≤ n`). -/
def klingenWeylMid {K : Type*} [CommRing K] (σ : K →+* K) {n : ℕ} (hn : 2 ≤ n) :
    splitUnitaryGroup σ n :=
  bruhatRep σ (by omega : 1 ≤ n) (by omega : 1 ≤ n) (k := 0) (t := 0) ⟨by omega, by omega, by omega⟩

theorem klingenWeylMid_def {K : Type*} [CommRing K] (σ : K →+* K) {n : ℕ} (hn : 2 ≤ n) :
    klingenWeylMid σ hn =
      bruhatRep σ (by omega : 1 ≤ n) (by omega : 1 ≤ n) (k := 0) (t := 0)
        (isAdmissibleDoubleCoset_iff.mpr ⟨by omega, by omega, by omega⟩) := by rfl

/-- `klingenWeylOne` conjugates `leviEmbed (a, h)` to `leviEmbed (a^♯, h)` for `r = 1`. -/
theorem klingenWeylOne_conj_leviEmbed {K : Type*} [CommRing K] (σ : K →+* K)
    (hσ : Function.Involutive σ) {n : ℕ} (hn : 1 ≤ n)
    (a : GL (Fin 1) K) (h : splitUnitaryGroup σ (n - 1)) :
    let aSharp : GL (Fin 1) K :=
      ⟨antiDiagStarInv σ a, antiDiagMat K 1 * starMat σ a.val * antiDiagMat K 1,
        antiDiagStarInv_mul_star σ a, mul_eq_one_comm.mp (antiDiagStarInv_mul_star σ a)⟩
    klingenWeylOne σ hn * (leviEmbed σ hσ hn (a, h)).1 * (klingenWeylOne σ hn)⁻¹ =
      (leviEmbed σ hσ hn (aSharp, h)).1 := by
  intro aSharp
  have hπ : bruhatPerm hn hn (adm_w1 hn) = revFlip n 0 1 := by
    unfold bruhatPerm; rw [liftPerm_blockShift_zz (by omega), mul_one]
  have hπ0 : revFlip n 0 1 (block3Equiv hn (.inl 0)) = block3Equiv hn (.inr (.inr 0)) := by
    apply Fin.ext
    change (revFlipFun n 0 1 (block3Equiv hn (.inl 0))).1 = (block3Equiv hn (.inr (.inr 0))).1
    unfold revFlipFun
    have hcond : (0 ≤ (block3Equiv hn (.inl 0)).1 ∧ (block3Equiv hn (.inl 0)).1 < 0 + 1) ∨
        (0 ≤ (block3Equiv hn (.inl 0)).rev.1 ∧ (block3Equiv hn (.inl 0)).rev.1 < 0 + 1) :=
      Or.inl ⟨Nat.zero_le _, by simp only [block3Equiv_inl_val]; omega⟩
    simp only [hcond, ↓reduceIte]
    simp only [Fin.val_rev, block3Equiv_inl_val, block3Equiv_inr_val]; omega
  have hπ2 : revFlip n 0 1 (block3Equiv hn (.inr (.inr 0))) = block3Equiv hn (.inl 0) :=
    hπ0 ▸ (revFlip n 0 1).left_inv _
  have hπ1 (x : Fin (2 * (n - 1))) :
      revFlip n 0 1 (block3Equiv hn (.inr (.inl x))) = block3Equiv hn (.inr (.inl x)) := by
    apply Fin.ext
    change (revFlipFun n 0 1 (block3Equiv hn (.inr (.inl x)))).1 =
      (block3Equiv hn (.inr (.inl x))).1
    unfold revFlipFun
    have hcond : ¬ ((0 ≤ (block3Equiv hn (.inr (.inl x))).1 ∧
        (block3Equiv hn (.inr (.inl x))).1 < 0 + 1) ∨
        (0 ≤ (block3Equiv hn (.inr (.inl x))).rev.1 ∧
        (block3Equiv hn (.inr (.inl x))).rev.1 < 0 + 1)) := by
      have := x.2; simp only [Fin.val_rev, block3Equiv_mid_val]; omega
    simp only [hcond, ↓reduceIte]
  have hw_blk : (klingenWeylOne σ hn).1.val = block3Mat (K := K) hn 0 0 (-1) 0 1 0 1 0 0 := by
    ext i j; rw [← (block3Equiv hn).apply_symm_apply i, ← (block3Equiv hn).apply_symm_apply j]
    dsimp only [klingenWeylOne, bruhatRep, signedPermUnitary, of_apply]
    change (if _ = bruhatPerm hn hn (adm_w1 hn) _ then
      (if _ then (1 : K) else if (bruhatPerm hn hn (adm_w1 hn) _).1 < n then -1 else 1) else 0) = _
    have h0lt : (0 : ℕ) < n := by omega
    have hnot : ¬ 1 + 2 * (n - 1) < n := by omega
    rw [hπ]; rcases (block3Equiv hn).symm i with i0 | (i1 | i2) <;>
      rcases (block3Equiv hn).symm j with j0 | (j1 | j2) <;>
      first
      | (by_cases hij : i1 = j1 <;> by_cases hlt : 1 + j1.1 < n <;> simp [hπ1, hij, hlt])
      | simp [Fin.eq_zero, hπ0, hπ1, hπ2, h0lt, hnot]
  have hwinv_blk : ((klingenWeylOne σ hn)⁻¹).1.val = block3Mat (K :=
    K) hn 0 0 1 0 1 0 (-1) 0 0 := by
    have hmul : block3Mat (K := K) hn 0 0 (-1) 0 1 0 1 0 0 *
        block3Mat hn 0 0 1 0 1 0 (-1) 0 0 = 1 := by simp [block3Mat_mul, block3Mat_one]
    rw [← mul_one ((klingenWeylOne σ hn)⁻¹).1.val, ← hmul, ← hw_blk, ← mul_assoc,
      show ((klingenWeylOne σ hn)⁻¹).1.val * (klingenWeylOne σ hn).1.val = 1 from
        (klingenWeylOne σ hn).1.inv_val, one_mul]
  have hsharp2 : antiDiagStarInv σ aSharp = a.val := by
    simp only [antiDiagStarInv_def, aSharp, starMat_mul, starMat_antiDiagMat, starMat_starMat hσ,
      mul_assoc, antiDiagMat_mul_self, mul_one]; rw [← mul_assoc, antiDiagMat_mul_self, one_mul]
  apply Subtype.ext; apply Units.ext
  change (klingenWeylOne σ hn).1.val * (leviEmbed σ hσ hn (a, h)).1.1.val *
      ((klingenWeylOne σ hn)⁻¹).1.val = (leviEmbed σ hσ hn (aSharp, h)).1.1.val
  rw [hw_blk, hwinv_blk, leviEmbed_val, leviEmbed_val, block3Mat_mul, block3Mat_mul]
  simp [aSharp, hsharp2]

private theorem bruhatRep_one_zero {K : Type*} [CommRing K] (σ : K →+* K) {n : ℕ} (hn : 1 ≤ n)
    (hadm : IsAdmissibleDoubleCoset n 1 1 1 0) : bruhatRep σ hn hn hadm = 1 := by
  have hπ : bruhatPerm hn hn hadm = 1 := by
    unfold bruhatPerm; rw [liftPerm_blockShift_zz (by omega), mul_one]; ext j
    change (revFlipFun n 1 0 j).1 = j.1; unfold revFlipFun; split_ifs <;> omega
  apply Subtype.ext; apply Units.ext; ext i j
  change (if i = bruhatPerm hn hn hadm j then
      (if j.1 < n then (1 : K) else if (bruhatPerm hn hn hadm j).1 < n then -1 else 1) else 0) =
      (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) K) i j
  rw [hπ, Equiv.Perm.one_apply, Matrix.one_apply]
  by_cases hij : i = j; · subst hij; by_cases hj : i.1 < n <;> simp [hj]
  · simp [hij]

/-- For `2 ≤ n`, `Q_1 \ U(n, n) / Q_1` consists of exactly 3 double cosets: `1`, `w_1`, `w_mid`. -/
theorem klingen_doubleCoset_two_le {F : Type*} [Field F] {σ : F →+* F}
    (hσ : Function.Involutive σ) (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (g : splitUnitaryGroup σ n) :
    (∃ q' q : klingenParabolic σ n 1 (by omega), g = q'.1 * 1 * q.1) ∨
    (∃ q' q : klingenParabolic σ n 1 (by omega), g = q'.1 * klingenWeylOne σ (by omega) * q.1) ∨
    (∃ q' q : klingenParabolic σ n 1 (by omega), g = q'.1 * klingenWeylMid σ hn * q.1) := by
  rcases bruhat_doubleCoset_exhaustive hσ h2 (by omega : 1 ≤ n) (by omega : 1 ≤ n) g
    with ⟨k, t, hadm, q', q, rfl⟩
  have := adm_le hadm
  rcases (show (k = 1 ∧ t = 0) ∨ (k = 0 ∧ t = 1) ∨ (k = 0 ∧ t = 0) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨q', q, by rw [bruhatRep_one_zero]⟩
  · exact Or.inr (Or.inl ⟨q', q, rfl⟩)
  · exact Or.inr (Or.inr ⟨q', q, rfl⟩)

/-- For `n = 1`, `Q_1 \ U(1, 1) / Q_1` consists of exactly 2 double cosets: `1` and `w_1`. -/
theorem klingen_doubleCoset_one {F : Type*} [Field F] {σ : F →+* F}
    (hσ : Function.Involutive σ) (h2 : (2 : F) ≠ 0) (g : splitUnitaryGroup σ 1) :
    (∃ q' q : klingenParabolic σ 1 1 le_rfl, g = q'.1 * 1 * q.1) ∨
    (∃ q' q : klingenParabolic σ 1 1 le_rfl, g = q'.1 * klingenWeylOne σ le_rfl * q.1) := by
  rcases bruhat_doubleCoset_exhaustive hσ h2 le_rfl le_rfl g with ⟨k, t, hadm, q', q, rfl⟩
  have := adm_le hadm
  rcases (show (k = 1 ∧ t = 0) ∨ (k = 0 ∧ t = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨q', q, by rw [bruhatRep_one_zero]⟩
  · exact Or.inr ⟨q', q, rfl⟩

/-- Non-vacuity witness over `ℂ` with complex conjugation: `U(2, 2)` has 3 distinct Klingen cells,
`U(1, 1)` has 2 distinct Klingen cells, and the modular character is strictly positive. -/
private theorem complex_klingen_nonvacuous :
    let σ := starRingEnd ℂ
    doubleCosetInvariant σ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) (1 : splitUnitaryGroup σ 2) =
        (1, 0) ∧
      doubleCosetInvariant σ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
        (klingenWeylOne σ (by omega : 1 ≤ 2)) = (0, 1) ∧
      doubleCosetInvariant σ (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
        (klingenWeylMid σ (le_refl 2)) = (0, 0) ∧
      doubleCosetInvariant σ le_rfl le_rfl (klingenWeylOne σ (n := 1) le_rfl) = (0, 1) ∧
      0 < klingenModChar (σ := σ) (n := 2) (r := 1) (by omega) (fun z : ℂ ↦ ‖z‖ ^ 2) 1 := by
  refine ⟨?_, doubleCosetInvariant_bruhatRep _ _ _, doubleCosetInvariant_bruhatRep _ _ _,
    doubleCosetInvariant_bruhatRep _ _ _, ?_⟩
  · rw [← bruhatRep_one_zero (starRingEnd ℂ) (by omega : 1 ≤ 2) ⟨by omega, by omega, by omega⟩]
    exact doubleCosetInvariant_bruhatRep _ _ _
  · rw [klingenModChar_one (by omega) (by simp)]; norm_num
end WittBruhat
end PaperLib.NumberTheory.Automorphic.UnitaryKlingen

