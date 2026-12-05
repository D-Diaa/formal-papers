module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NormalCrossing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

/-!
# Embedded Order-Reduction of Quasi-Ordinary Weierstrass Hypersurfaces

This module develops the unconditional arbitrary-dimension embedded order-reduction tower for pure
binomial (monomial-discriminant) quasi-ordinary Weierstrass hypersurfaces
`f_{b, c, a}(z, x₀, …, x_{n-1}) = z^b - c ∏_{i=0}^{n-1} xᵢ^{aᵢ}` in
`MvPolynomial (Option (Fin n)) K` (`none` = transverse variable `z`, `some i` = base coordinate
`xᵢ`), following Bierstone–Milman (1997, §§2, 7), Włodarczyk (2005), and Kollár (2007, Ch. 3,
§§3.10–3.12, 3.70).

## Main declarations

* `AlgebraicGeometry.EmbeddedDesingularization.QuasiOrdinaryWeierstrass`:
  * `qoPoly`, `IsQOResolved`, `derivIdeal`, `maximalIdealAt`, `HasOrderAtLeast`, `zeroBaseCoords`,
    `iterate_pderiv_none_qoPoly`, `X_none_mem_derivIdeal_qoPoly`,
    `mem_maximalIdealAt_pow_qoPoly_iff`, `hasOrderAtLeast_qoPoly_iff`,
    `forall_not_hasOrderAtLeast_qoPoly_iff`.
  * `IsMinimalCriticalSubset`, `canonicalCriticalSubset`, `qoCenterIdeal`, `qoCoordEquiv`,
    `qoZChartAlgEquiv`, `qoBaseChartAlgEquiv`, `qoZChartTransform`, `qoNextExp`,
    `qoPoly_mem_qoCenterIdeal_pow`, `qoZChart_totalTransform_eq`, `qoZChart_ideal_eq`,
    `qoBaseChart_totalTransform_eq`, `qoBaseChart_ideal_eq`, `qoNextExp_sum_lt`,
    `X_mul_pderiv_qoZChartTransform`, `qoZChartTransform_pderiv_ne_zero_of_eval_eq_zero`.
  * `QOResolutionTree`, `QOLeaf`, `QOResolutionTree.MemLeaf`, `QOResolutionTree.depth`,
    `qoResolutionTree`, `QOResolutionTree.leaf_dichotomy`,
    `qoResolutionTree_not_hasOrderAtLeast_of_memLeaf`.
  * `cusp_hasOrderAtLeast_iff`, `cusp_resolution_depth`, `whitney_hasOrderAtLeast_iff`,
    `whitney_isMinimalCriticalSubset_iff`, `whitney_resolution_depth`,
    `threefold_hasOrderAtLeast_iff`, `threefold_leaf_not_hasOrderAtLeast`,
    `charP_qoZChartTransform_eq_pow`, `charP_qoZChartTransform_mem_maximalIdealAt_pow`.

## Source correspondence

* Paired TeX file (`\label{subsec:edesing_quasi_ord}`): `QuasiOrdinaryWeierstrass.tex`.
* `\label{def:edesing_qo_weierstrass_and_order}`: `qoPoly`, `qoPoly_def`, `IsQOResolved`,
  `isQOResolved_iff`, `derivIdeal`, `derivIdeal_zero`, `derivIdeal_succ`, `maximalIdealAt`,
  `maximalIdealAt_def`, `HasOrderAtLeast`, `hasOrderAtLeast_iff`, `zeroBaseCoords`,
  `mem_zeroBaseCoords`.
* `\label{thm:edesing_qo_contact_and_singular_locus}`: `iterate_pderiv_none_qoPoly`,
  `X_none_mem_derivIdeal_qoPoly`, `pderiv_none_X_none`, `hasOrderAtLeast_of_mem_maximalIdealAt_pow`,
  `mem_maximalIdealAt_pow_qoPoly_iff`, `hasOrderAtLeast_qoPoly_iff`,
  `forall_not_hasOrderAtLeast_qoPoly_iff`, `forall_notMem_maximalIdealAt_pow_qoPoly_iff`.
* `\label{def:edesing_qo_critical_center_and_charts}`: `IsMinimalCriticalSubset`,
  `isMinimalCriticalSubset_iff`, `canonicalCriticalSubset`, `qoCenterIdeal`, `qoCenterIdeal_def`,
  `qoBasePerm`, `qoCoordEquiv`, `qoCoordEquiv_lt_iff`, `qoCenterRank_le`, `qoReesChartAlgEquiv`,
  `qoZChartAlgEquiv`, `qoBaseChartAlgEquiv`, `qoZChartTransform`, `qoZChartTransform_def`,
  `qoNextExp`, `qoNextExp_self`, `qoNextExp_of_ne`.
* `\label{thm:edesing_qo_chart_transforms_and_smoothness}`: `canonicalCriticalSubset_sum_ge`,
  `canonicalCriticalSubset_card_le`, `isMinimalCriticalSubset_canonicalCriticalSubset`,
  `IsMinimalCriticalSubset.pos_of_mem`, `IsMinimalCriticalSubset.sub_lt_of_mem`,
  `IsMinimalCriticalSubset.nonempty`, `qoPoly_mem_qoCenterIdeal_pow`, `qoZChart_totalTransform_eq`,
  `qoZChart_ideal_eq`, `qoBaseChart_totalTransform_eq`, `qoBaseChart_ideal_eq`, `qoNextExp_sum_lt`,
  `X_mul_pderiv_qoZChartTransform`, `qoZChartTransform_pderiv_ne_zero_of_eval_eq_zero`,
  `qoZChartTransform_not_hasOrderAtLeast_two`, `qoZChartTransform_notMem_maximalIdealAt_sq`.
* `\label{def:edesing_qo_resolution_tree}`: `QOResolutionTree`, `QOLeaf`, `QOLeaf.chartPoly`,
  `QOResolutionTree.MemLeaf`, `QOResolutionTree.depth`, `qoResolutionTree`.
* `\label{thm:edesing_qo_order_reduction_tower}`: `QOResolutionTree.exists_weierstrassLeaf`,
  `QOResolutionTree.depth_le_sum`, `qoResolutionTree_depth_eq_zero_iff`,
  `QOResolutionTree.leaf_dichotomy`, `qoResolutionTree_not_hasOrderAtLeast_of_memLeaf`,
  `qoResolutionTree_notMem_maximalIdealAt_pow_of_memLeaf`.
* `\label{prop:edesing_qo_classical_examples}`: `cusp_hasOrderAtLeast_iff`,
  `cusp_isMinimalCriticalSubset_iff`, `cusp_nextPoly_pderiv_ne_zero`, `cusp_resolution_depth`,
  `whitney_hasOrderAtLeast_iff`, `whitney_isMinimalCriticalSubset_iff`,
  `whitney_nextPoly_pderiv_ne_zero`, `whitney_resolution_depth`, `threefold_hasOrderAtLeast_iff`,
  `threefold_isMinimalCriticalSubset_iff`, `threefold_leaf_not_hasOrderAtLeast`,
  `cusp_isQOResolved_nextExp`, `whitney_isQOResolved_nextExp`, `cusp_origin_hasOrderAtLeast`,
  `whitney_origin_hasOrderAtLeast`, `cusp_isMinimalCriticalSubset_zero`,
  `whitney_isMinimalCriticalSubset_zero`, `cuspQOTree`, `whitneyQOTree`, `cuspZChartLeaf`,
  `whitneyZChartLeaf`, `memLeaf_cuspZChartLeaf`, `memLeaf_whitneyZChartLeaf`.
* `\label{prop:edesing_qo_char_p_sharpness}`: `charPPoint`, `charP_isMinimalCriticalSubset`,
  `charP_qoZChartTransform_eq_pow`, `charP_qoZChartTransform_eval_eq_zero`,
  `charP_qoZChartTransform_pderiv_eq_zero`, `charP_qoZChartTransform_mem_maximalIdealAt_pow`,
  `charP_qoZChartTransform_hasOrderAtLeast`.
* `\label{rem:edesing_qo_jung_abhyankar_lipman}`:
  `qoCenterIdeal_map_renameEquiv_eq_coordCenterIdeal`.
-/

@[expose] public section
universe u
open TauCeti.Localization

namespace AlgebraicGeometry.EmbeddedDesingularization.QuasiOrdinaryWeierstrass

/-! ### 1. Binomial Quasi-Ordinary Weierstrass Polynomials, Maximal Contact, and Singular Locus -/

/-- Binomial quasi-ordinary Weierstrass polynomial `z^b - c ∏ᵢ xᵢ^{aᵢ}`
(`\label{def:edesing_qo_weierstrass_and_order}`). -/
noncomputable def qoPoly (K : Type u) [CommRing K] {n : ℕ} (b : ℕ) (c : K) (a : Fin n → ℕ) :
    MvPolynomial (Option (Fin n)) K :=
  MvPolynomial.X none ^ b - MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X (some i) ^ a i

/-- Definitional unfolding of `qoPoly`. -/
@[simp] theorem qoPoly_def (K : Type u) [CommRing K] {n : ℕ} (b : ℕ) (c : K) (a : Fin n → ℕ) :
    qoPoly K b c a =
      MvPolynomial.X none ^ b - MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X (some i) ^ a i := rfl

/-- Combinatorial order-`< b` resolution predicate `∑ i : Fin n, a i < b`. -/
def IsQOResolved {n : ℕ} (a : Fin n → ℕ) (b : ℕ) : Prop := ∑ i : Fin n, a i < b

/-- Characterization of `IsQOResolved a b` as `∑ i : Fin n, a i < b`. -/
@[simp] theorem isQOResolved_iff {n : ℕ} (a : Fin n → ℕ) (b : ℕ) :
    IsQOResolved a b ↔ ∑ i : Fin n, a i < b := Iff.rfl

section DefinitionsAndCommRing
variable {K : Type u} [CommRing K] {n : ℕ}
/-- The `k`-th differential closure `𝒟^{≤ k}(I)` of `I ⊆ K[X_σ]`. -/
noncomputable def derivIdeal {σ : Type*} (I : Ideal (MvPolynomial σ K)) :
    ℕ → Ideal (MvPolynomial σ K)
  | 0 => I
  | k + 1 => derivIdeal I k ⊔
      Ideal.span {g | ∃ f ∈ derivIdeal I k, ∃ v : σ, g = MvPolynomial.pderiv v f}

/-- At order `0`, `derivIdeal I 0` equals `I`. -/
@[simp] theorem derivIdeal_zero {σ : Type*} (I : Ideal (MvPolynomial σ K)) : derivIdeal I 0 = I :=
  rfl

/-- Recursive step of `derivIdeal I (k + 1)`. -/
theorem derivIdeal_succ {σ : Type*} (I : Ideal (MvPolynomial σ K)) (k : ℕ) :
    derivIdeal I (k + 1) = derivIdeal I k ⊔
      Ideal.span {g | ∃ f ∈ derivIdeal I k, ∃ v : σ, g = MvPolynomial.pderiv v f} := rfl

/-- The point maximal ideal `𝔪_p = ⟨X_v - p(v) : v ∈ σ⟩` at `p : σ → K`. -/
noncomputable def maximalIdealAt {σ : Type*} (p : σ → K) : Ideal (MvPolynomial σ K) :=
  Ideal.span (Set.range fun v : σ ↦ MvPolynomial.X v - MvPolynomial.C (p v))

/-- Definitional unfolding of `maximalIdealAt p`. -/
theorem maximalIdealAt_def {σ : Type*} (p : σ → K) :
    maximalIdealAt p = Ideal.span (Set.range fun v : σ ↦ MvPolynomial.X v - MvPolynomial.C (p v)) :=
  rfl

/-- Partial-derivative vanishing order `≥ m` of `f ∈ K[X_σ]` at `p : σ → K`. -/
def HasOrderAtLeast {σ : Type*} (m : ℕ) (f : MvPolynomial σ K) (p : σ → K) : Prop :=
  ∀ L : List σ, L.length < m →
    MvPolynomial.eval p (L.foldr (fun v g ↦ MvPolynomial.pderiv v g) f) = 0

/-- Characterization of `HasOrderAtLeast m f p`. -/
theorem hasOrderAtLeast_iff {σ : Type*} (m : ℕ) (f : MvPolynomial σ K) (p : σ → K) :
    HasOrderAtLeast m f p ↔ ∀ L : List σ, L.length < m →
      MvPolynomial.eval p (L.foldr (fun v g ↦ MvPolynomial.pderiv v g) f) = 0 := Iff.rfl

/-- Finite set `Z_base(p) = {i ∈ Fin n | p (some i) = 0}` of base coordinates vanishing at `p`. -/
noncomputable def zeroBaseCoords (p : Option (Fin n) → K) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ p (some i) = 0

/-- Membership in `zeroBaseCoords p` holds iff `p (some i) = 0`. -/
@[simp] theorem mem_zeroBaseCoords (p : Option (Fin n) → K) (i : Fin n) :
    i ∈ zeroBaseCoords p ↔ p (some i) = 0 := by
  classical
  simp [zeroBaseCoords]

private lemma iterate_pderiv_mem_derivIdeal {σ : Type*} {I : Ideal (MvPolynomial σ K)}
    {f : MvPolynomial σ K} (hf : f ∈ I) (v : σ) :
    ∀ k : ℕ, ((MvPolynomial.pderiv v)^[k] f) ∈ derivIdeal I k
  | 0 => hf
  | k + 1 => by
      rw [Function.iterate_succ_apply', derivIdeal_succ]
      exact Ideal.mem_sup_right (Ideal.subset_span
        ⟨(MvPolynomial.pderiv v)^[k] f, iterate_pderiv_mem_derivIdeal hf v k, v, rfl⟩)

private lemma descFactorial_mul_sub_factorial :
    ∀ {k b : ℕ}, k ≤ b → b.descFactorial k * (b - k).factorial = b.factorial
  | 0, _, _ => by simp
  | k + 1, b, hk => by
      have hsub : b - k = (b - (k + 1)) + 1 := by omega
      calc b.descFactorial (k + 1) * (b - (k + 1)).factorial
          = b.descFactorial k * ((b - k) * (b - (k + 1)).factorial) := by
            rw [Nat.descFactorial_succ]
            ring
        _ = b.descFactorial k * (b - k).factorial := by rw [hsub, Nat.factorial_succ]
        _ = b.factorial := descFactorial_mul_sub_factorial (Nat.le_of_succ_le hk)

private lemma iterate_pderiv_X_pow {σ : Type*} (v : σ) (b : ℕ) :
    ∀ {k : ℕ}, k ≤ b → ((MvPolynomial.pderiv v)^[k] (MvPolynomial.X v ^ b : MvPolynomial σ K)) =
      MvPolynomial.C (b.descFactorial k : K) * MvPolynomial.X v ^ (b - k)
  | 0, _ => by simp
  | k + 1, hk => by
      rw [Function.iterate_succ_apply', iterate_pderiv_X_pow v b (Nat.le_of_succ_le hk),
        MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
        Nat.descFactorial_succ, Nat.cast_mul, MvPolynomial.C_mul, Nat.sub_sub,
        ← map_natCast MvPolynomial.C (b - k)]
      ring

private lemma pderiv_base_prod_eq_zero_of_notMem (S : Finset (Fin n)) (a : Fin n → ℕ)
    {v : Option (Fin n)} (hv : ∀ i ∈ S, some i ≠ v) :
    MvPolynomial.pderiv v
      (∏ i ∈ S, MvPolynomial.X (some i) ^ a i : MvPolynomial (Option (Fin n)) K) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      rw [Finset.prod_insert hj, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_of_ne (hv j (Finset.mem_insert_self j s)),
        ih (fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))]
      simp

/-- Over any commutative ring `K` (`2 ≤ b`), `∂_z^{(b - 1)}(qoPoly K b c a) = b! · z`
(`\label{thm:edesing_qo_contact_and_singular_locus}`). -/
theorem iterate_pderiv_none_qoPoly {b : ℕ} (hb : 2 ≤ b) (c : K) (a : Fin n → ℕ) :
    ((MvPolynomial.pderiv (none : Option (Fin n)))^[b - 1]) (qoPoly K b c a) =
      MvPolynomial.C (b.factorial : K) * MvPolynomial.X none := by
  have hb1 : b - 1 = (b - 2) + 1 := by omega
  rw [qoPoly_def, hb1, Function.iterate_succ_apply, map_sub, MvPolynomial.pderiv_C_mul,
    pderiv_base_prod_eq_zero_of_notMem Finset.univ a (fun i _ ↦ Option.some_ne_none i),
    mul_zero, sub_zero]
  change ((MvPolynomial.pderiv none)^[b - 2 + 1]) (MvPolynomial.X none ^ b) = _
  rw [← hb1, iterate_pderiv_X_pow none b (by omega : b - 1 ≤ b)]
  have hsub : b - (b - 1) = 1 := by omega
  have hmul := descFactorial_mul_sub_factorial (by omega : b - 1 ≤ b)
  rw [hsub, Nat.factorial_one, mul_one] at hmul
  rw [hsub, pow_one, hmul]

/-- Smoothness witness for `H = V(z)`: `∂_z(z) = 1`. -/
theorem pderiv_none_X_none :
    MvPolynomial.pderiv (none : Option (Fin n))
      (MvPolynomial.X none : MvPolynomial (Option (Fin n)) K) = 1 := MvPolynomial.pderiv_X_self none

private lemma eval_eq_zero_of_mem_maximalIdealAt {σ : Type*} {p : σ → K} {f : MvPolynomial σ K}
    (hf : f ∈ maximalIdealAt p) : MvPolynomial.eval p f = 0 := by
  rw [maximalIdealAt_def] at hf
  induction hf using Submodule.span_induction with
  | mem _ hg =>
      rcases hg with ⟨v, rfl⟩
      simp
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
  | smul _ _ _ hg => simp [hg]

private lemma pderiv_mem_pow_of_mem_pow_succ {σ : Type*} {I : Ideal (MvPolynomial σ K)} (v : σ) :
    ∀ {k : ℕ} {f : MvPolynomial σ K}, f ∈ I ^ (k + 1) → MvPolynomial.pderiv v f ∈ I ^ k
  | 0, _, _ => by simp
  | k + 1, f, hf => by
      rw [pow_succ I (k + 1)] at hf
      induction hf using Submodule.mul_induction_on' with
      | mem_mul_mem x hx y hy =>
          rw [MvPolynomial.pderiv_mul]
          exact add_mem (pow_succ I k ▸ Ideal.mul_mem_mul (pderiv_mem_pow_of_mem_pow_succ v hx) hy)
            (Ideal.mul_mem_right _ _ hx)
      | add _ _ _ _ hx hy =>
          rw [map_add]
          exact add_mem hx hy

private lemma foldr_pderiv_mem_pow {σ : Type*} {I : Ideal (MvPolynomial σ K)} :
    ∀ (L : List σ) {m : ℕ} {f : MvPolynomial σ K}, L.length ≤ m → f ∈ I ^ m →
      L.foldr (fun v g ↦ MvPolynomial.pderiv v g) f ∈ I ^ (m - L.length)
  | [], _, _, _, hf => by simpa using hf
  | v :: tl, m, _, hlen, hf => by
      rw [List.length_cons] at hlen ⊢
      have ih := foldr_pderiv_mem_pow tl (Nat.le_of_succ_le hlen) hf
      rw [show m - tl.length = (m - (tl.length + 1)) + 1 by omega] at ih
      exact pderiv_mem_pow_of_mem_pow_succ v ih

/-- Over any commutative ring, `f ∈ maximalIdealAt p ^ m` implies `HasOrderAtLeast m f p`. -/
theorem hasOrderAtLeast_of_mem_maximalIdealAt_pow {σ : Type*} {m : ℕ} {f : MvPolynomial σ K}
    {p : σ → K} (hf : f ∈ maximalIdealAt p ^ m) : HasOrderAtLeast m f p := fun L hL ↦ by
  have hle := Ideal.pow_le_pow_right (I := maximalIdealAt p) (by omega : 1 ≤ m - L.length)
  rw [pow_one] at hle
  exact eval_eq_zero_of_mem_maximalIdealAt (hle (foldr_pderiv_mem_pow L (Nat.le_of_lt hL) hf))

private lemma prod_X_pow_mem_ideal_pow (I : Ideal (MvPolynomial (Option (Fin n)) K))
    (a : Fin n → ℕ) (S : Finset (Fin n)) (hS : ∀ i ∈ S, MvPolynomial.X (some i) ∈ I) :
    (∏ i ∈ S, MvPolynomial.X (some i) ^ a i) ∈ I ^ (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hS j (Finset.mem_insert_self j s)) (a j))
        (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))

private lemma qoPoly_mem_maximalIdealAt_pow_of_zero {b : ℕ} {c : K} {a : Fin n → ℕ}
    {p : Option (Fin n) → K} (hz : p none = 0) (hsum : b ≤ ∑ i ∈ zeroBaseCoords p, a i) :
    qoPoly K b c a ∈ maximalIdealAt p ^ b := by
  classical
  have hmem : ∀ v : Option (Fin n), p v = 0 → MvPolynomial.X v ∈ maximalIdealAt p := fun v hv ↦ by
    rw [show (MvPolynomial.X v : MvPolynomial (Option (Fin n)) K) =
      MvPolynomial.X v - MvPolynomial.C (p v) by simp [hv], maximalIdealAt_def]
    exact Ideal.subset_span ⟨v, rfl⟩
  have hZ := Ideal.pow_le_pow_right hsum (prod_X_pow_mem_ideal_pow (maximalIdealAt p) a
    (zeroBaseCoords p) fun i hi ↦ hmem (some i) ((mem_zeroBaseCoords p i).mp hi))
  rw [qoPoly_def, ← Finset.prod_sdiff (Finset.subset_univ (zeroBaseCoords p)), ← mul_assoc]
  exact sub_mem (Ideal.pow_mem_pow (hmem none hz) b) (Ideal.mul_mem_left _ _ hZ)

private lemma foldr_replicate_apply {α β : Type*} (F : β → α → α) (x : α) :
    ∀ (k : ℕ) (u : β), (List.replicate k u).foldr F x = (F u)^[k] x
  | 0, _ => rfl
  | k + 1, u => by
      rw [List.replicate_succ, List.foldr_cons, foldr_replicate_apply F x k u,
        Function.iterate_succ_apply']

private lemma iterate_pderiv_mul_of_pderiv_left_eq_zero {σ : Type*} {v : σ} {P : MvPolynomial σ K}
    (hP : MvPolynomial.pderiv v P = 0) : ∀ (k : ℕ) (Q : MvPolynomial σ K),
      ((MvPolynomial.pderiv v)^[k]) (P * Q) = P * ((MvPolynomial.pderiv v)^[k]) Q
  | 0, _ => rfl
  | k + 1, Q => by
      rw [Function.iterate_succ_apply', iterate_pderiv_mul_of_pderiv_left_eq_zero hP k Q,
        MvPolynomial.pderiv_mul, hP, zero_mul, zero_add, Function.iterate_succ_apply']

private lemma foldr_pderiv_X_none_pow_eq_zero (b : ℕ) :
    ∀ {L : List (Option (Fin n))}, L ≠ [] → (∀ v ∈ L, v ≠ none) →
      L.foldr (fun v g ↦ MvPolynomial.pderiv v g)
        (MvPolynomial.X none ^ b : MvPolynomial (Option (Fin n)) K) = 0
  | [], hne, _ => False.elim (hne rfl)
  | [v], _, hv => by
      simp only [List.foldr_cons, List.foldr_nil]
      rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (Ne.symm (hv v (by simp))), mul_zero]
  | v :: w :: tl, _, hv => by
      rw [List.foldr_cons, foldr_pderiv_X_none_pow_eq_zero b (List.cons_ne_nil w tl)
        (fun u hu ↦ hv u (List.mem_cons_of_mem v hu)), map_zero]

private lemma exists_base_pderiv_list (a : Fin n → ℕ) (S : Finset (Fin n)) :
    ∃ L : List (Option (Fin n)), L.length = ∑ i ∈ S, a i ∧ (∀ v ∈ L, v ≠ none) ∧
      L.foldr (fun v g ↦ MvPolynomial.pderiv v g)
          (∏ i : Fin n, MvPolynomial.X (some i) ^ a i : MvPolynomial (Option (Fin n)) K) =
        MvPolynomial.C (∏ i ∈ S, ((a i).factorial : K)) *
          ∏ i ∈ Finset.univ \ S, MvPolynomial.X (some i) ^ a i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp⟩
  | @insert j s hj ih =>
      rcases ih with ⟨L, hlen, hnone, hfold⟩
      refine ⟨List.replicate (a j) (some j) ++ L, ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_replicate, hlen, Finset.sum_insert hj]
      · intro v hv
        rcases List.mem_append.mp hv with hv1 | hv2
        · exact List.eq_of_mem_replicate hv1 ▸ Option.some_ne_none j
        · exact hnone v hv2
      · rw [List.foldr_append,
          foldr_replicate_apply (fun v g ↦ MvPolynomial.pderiv v g) _ (a j) (some j), hfold]
        have hj_mem : j ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        have herase : (Finset.univ \ s).erase j = Finset.univ \ insert j s := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            true_and]
          tauto
        rw [← Finset.mul_prod_erase (Finset.univ \ s) _ hj_mem, herase]
        have reassoc : MvPolynomial.C (∏ i ∈ s, ((a i).factorial : K)) *
            ((MvPolynomial.X (some j) ^ a j : MvPolynomial (Option (Fin n)) K) *
              ∏ i ∈ Finset.univ \ insert j s, MvPolynomial.X (some i) ^ a i) =
            (MvPolynomial.C (∏ i ∈ s, ((a i).factorial : K)) *
              ∏ i ∈ Finset.univ \ insert j s, MvPolynomial.X (some i) ^ a i) *
              MvPolynomial.X (some j) ^ a j := by ring
        have hp0 : MvPolynomial.pderiv (some j)
            (MvPolynomial.C (∏ i ∈ s, ((a i).factorial : K)) *
              ∏ i ∈ Finset.univ \ insert j s,
                MvPolynomial.X (some i) ^ a i : MvPolynomial (Option (Fin n)) K) = 0 := by
          rw [MvPolynomial.pderiv_C_mul, pderiv_base_prod_eq_zero_of_notMem _ a (fun i hi hEq ↦
            (Finset.mem_sdiff.mp hi).2 (Option.some.inj hEq ▸ Finset.mem_insert_self i s)),
            mul_zero]
        change ((MvPolynomial.pderiv (some j))^[a j]) _ = _
        rw [reassoc, iterate_pderiv_mul_of_pderiv_left_eq_zero hp0 (a j),
          iterate_pderiv_X_pow (some j) (a j) le_rfl]
        simp [Nat.descFactorial_self, Finset.prod_insert hj, MvPolynomial.C_mul, mul_assoc,
          mul_comm]
end DefinitionsAndCommRing

section MaximalContactAndSingularLocus
variable {K : Type u} [Field K] [CharZero K] {n : ℕ}
/-- **Tschirnhaus maximal contact** (`\label{thm:edesing_qo_contact_and_singular_locus}`):
`X none ∈ derivIdeal (Ideal.span {qoPoly K b c a}) (b - 1)` for `2 ≤ b`. -/
theorem X_none_mem_derivIdeal_qoPoly {b : ℕ} (hb : 2 ≤ b) (c : K) (a : Fin n → ℕ) :
    (MvPolynomial.X none : MvPolynomial (Option (Fin n)) K) ∈
      derivIdeal (Ideal.span {qoPoly K b c a}) (b - 1) := by
  have hmem := iterate_pderiv_mem_derivIdeal (Ideal.mem_span_singleton_self (qoPoly K b c a))
    none (b - 1)
  rw [iterate_pderiv_none_qoPoly hb c a] at hmem
  have hbf : (b.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have hmul := Ideal.mul_mem_left _ (MvPolynomial.C ((b.factorial : K)⁻¹)) hmem
  rwa [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hbf, map_one, one_mul] at hmul

private lemma zero_and_sum_ge_of_hasOrderAtLeast_qoPoly {b : ℕ} (hb : 2 ≤ b) {c : K} (hc : c ≠ 0)
    {a : Fin n → ℕ} {p : Option (Fin n) → K} (hord : HasOrderAtLeast b (qoPoly K b c a) p) :
    p none = 0 ∧ b ≤ ∑ i ∈ zeroBaseCoords p, a i := by
  have hlen_z : (List.replicate (b - 1) (none : Option (Fin n))).length < b := by
    rw [List.length_replicate]
    omega
  have hz_eval := hord (List.replicate (b - 1) none) hlen_z
  rw [foldr_replicate_apply (fun v g ↦ MvPolynomial.pderiv v g) _ (b - 1) none] at hz_eval
  change MvPolynomial.eval p (((MvPolynomial.pderiv none)^[b - 1]) (qoPoly K b c a)) = 0 at hz_eval
  rw [iterate_pderiv_none_qoPoly hb c a, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    at hz_eval
  have hz : p none = 0 :=
    (mul_eq_zero.mp hz_eval).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b))
  refine ⟨hz, ?_⟩
  by_contra hlt
  replace hlt : ∑ i ∈ zeroBaseCoords p, a i < b := Nat.lt_of_not_ge hlt
  by_cases hsum0 : ∑ i ∈ zeroBaseCoords p, a i = 0
  · have ha0 : ∀ i ∈ zeroBaseCoords p, a i = 0 := Finset.sum_eq_zero_iff.mp hsum0
    have hnil : ([] : List (Option (Fin n))).length < b := by
      rw [List.length_nil]
      omega
    have hev0 := hord [] hnil
    simp only [List.foldr_nil, qoPoly_def, map_sub, map_pow, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, map_prod, hz] at hev0
    rw [zero_pow (by omega : b ≠ 0), zero_sub, neg_eq_zero] at hev0
    have hprod_ne : (∏ i : Fin n, p (some i) ^ a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      by_cases hpi : p (some i) = 0
      · rw [ha0 i ((mem_zeroBaseCoords p i).mpr hpi), pow_zero]
        exact one_ne_zero
      · exact pow_ne_zero (a i) hpi
    exact mul_ne_zero hc hprod_ne hev0
  · obtain ⟨L, hlen, hnone, hfold⟩ := exists_base_pderiv_list (K := K) a (zeroBaseCoords p)
    have hL_ne : L ≠ [] := fun hnil ↦ hsum0 (by rw [← hlen, hnil, List.length_nil])
    have hevL := hord L (by omega)
    have hfold_sub : L.foldr (fun v g ↦ MvPolynomial.pderiv v g) (qoPoly K b c a) =
        L.foldr (fun v g ↦ MvPolynomial.pderiv v g) (MvPolynomial.X none ^ b) -
          MvPolynomial.C c * L.foldr (fun v g ↦ MvPolynomial.pderiv v g)
            (∏ i : Fin n, MvPolynomial.X (some i) ^ a i) := by
      clear hlen hnone hfold hL_ne hevL
      induction L with
      | nil => rfl
      | cons v tl ih =>
          rw [List.foldr_cons, ih, map_sub, MvPolynomial.pderiv_C_mul, List.foldr_cons,
            List.foldr_cons]
    rw [hfold_sub, foldr_pderiv_X_none_pow_eq_zero b hL_ne hnone, hfold, zero_sub, map_neg,
      neg_eq_zero, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C, map_prod] at hevL
    have hfac_ne : (∏ i ∈ zeroBaseCoords p, ((a i).factorial : K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a i))
    have hrem_ne : (∏ i ∈ Finset.univ \ zeroBaseCoords p,
        MvPolynomial.eval p (MvPolynomial.X (some i) ^ a i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
        rw [map_pow, MvPolynomial.eval_X]
        exact pow_ne_zero (a i) fun h0 ↦
          (Finset.mem_sdiff.mp hi).2 ((mem_zeroBaseCoords p i).mpr h0)
    exact mul_ne_zero hc (mul_ne_zero hfac_ne hrem_ne) hevL

/-- **Exact point-maximal-ideal locus** (`\label{thm:edesing_qo_contact_and_singular_locus}`). -/
theorem mem_maximalIdealAt_pow_qoPoly_iff {b : ℕ} (hb : 2 ≤ b) {c : K} (hc : c ≠ 0)
    (a : Fin n → ℕ) (p : Option (Fin n) → K) :
    qoPoly K b c a ∈ maximalIdealAt p ^ b ↔ p none = 0 ∧ b ≤ ∑ i ∈ zeroBaseCoords p, a i :=
  ⟨fun h ↦ zero_and_sum_ge_of_hasOrderAtLeast_qoPoly hb hc
    (hasOrderAtLeast_of_mem_maximalIdealAt_pow h),
    fun ⟨hz, hsum⟩ ↦ qoPoly_mem_maximalIdealAt_pow_of_zero hz hsum⟩

/-- **Exact partial-derivative order-`≥ b` singular locus**
(`\label{thm:edesing_qo_contact_and_singular_locus}`). -/
theorem hasOrderAtLeast_qoPoly_iff {b : ℕ} (hb : 2 ≤ b) {c : K} (hc : c ≠ 0) (a : Fin n → ℕ)
    (p : Option (Fin n) → K) :
    HasOrderAtLeast b (qoPoly K b c a) p ↔ p none = 0 ∧ b ≤ ∑ i ∈ zeroBaseCoords p, a i :=
  ⟨zero_and_sum_ge_of_hasOrderAtLeast_qoPoly hb hc, fun ⟨hz, hsum⟩ ↦
    hasOrderAtLeast_of_mem_maximalIdealAt_pow (qoPoly_mem_maximalIdealAt_pow_of_zero hz hsum)⟩

/-- **Exact rational order-`< b` resolution criterion**
(`\label{thm:edesing_qo_contact_and_singular_locus}`). -/
theorem forall_not_hasOrderAtLeast_qoPoly_iff {b : ℕ} (hb : 2 ≤ b) {c : K} (hc : c ≠ 0)
    (a : Fin n → ℕ) :
    (∀ p : Option (Fin n) → K, ¬ HasOrderAtLeast b (qoPoly K b c a) p) ↔ IsQOResolved a b := by
  refine ⟨fun hall ↦ ?_, fun hres p hp ↦ ?_⟩
  · by_contra hnot
    have h0 : zeroBaseCoords (0 : Option (Fin n) → K) = Finset.univ := by
      ext i
      simp
    exact hall 0 ((hasOrderAtLeast_qoPoly_iff hb hc a 0).mpr
      ⟨rfl, h0.symm ▸ Nat.le_of_not_lt hnot⟩)
  · rcases (hasOrderAtLeast_qoPoly_iff hb hc a p).mp hp with ⟨-, hsum⟩
    exact Nat.not_lt.mpr
      (hsum.trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)) hres

/-- Ideal-power counterpart of `forall_not_hasOrderAtLeast_qoPoly_iff`. -/
theorem forall_notMem_maximalIdealAt_pow_qoPoly_iff {b : ℕ} (hb : 2 ≤ b) {c : K} (hc : c ≠ 0)
    (a : Fin n → ℕ) :
    (∀ p : Option (Fin n) → K, qoPoly K b c a ∉ maximalIdealAt p ^ b) ↔ IsQOResolved a b := by
  simp only [mem_maximalIdealAt_pow_qoPoly_iff hb hc, ← hasOrderAtLeast_qoPoly_iff hb hc]
  exact forall_not_hasOrderAtLeast_qoPoly_iff hb hc a
end MaximalContactAndSingularLocus

/-! ### 2. Minimal Critical Coordinate Subsets, Smooth Centers, and Rees Blowup Charts -/

section CriticalSubsetsAndCombinatorics
variable {n : ℕ}
/-- Minimal critical base-coordinate subset predicate
(`\label{def:edesing_qo_critical_center_and_charts}`). -/
def IsMinimalCriticalSubset (b : ℕ) (a : Fin n → ℕ) (J : Finset (Fin n)) : Prop :=
  b ≤ ∑ i ∈ J, a i ∧ ∀ j₀ ∈ J, ∑ i ∈ J.erase j₀, a i < b

/-- Characterization of `IsMinimalCriticalSubset b a J`. -/
theorem isMinimalCriticalSubset_iff (b : ℕ) (a : Fin n → ℕ) (J : Finset (Fin n)) :
    IsMinimalCriticalSubset b a J ↔ b ≤ ∑ i ∈ J, a i ∧ ∀ j₀ ∈ J, ∑ i ∈ J.erase j₀, a i < b :=
  Iff.rfl

/-- Canonical minimum-cardinality critical subset `J_can(b, a) ⊆ Fin n` when `b ≤ ∑ i, a i`. -/
noncomputable def canonicalCriticalSubset (b : ℕ) (a : Fin n → ℕ) : Finset (Fin n) := by
  classical
  exact if h : b ≤ ∑ i : Fin n, a i then
    (((Finset.univ : Finset (Finset (Fin n))).filter fun J ↦ b ≤ ∑ i ∈ J, a i).exists_min_image
      Finset.card ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).choose
  else Finset.univ

/-- Whenever `b ≤ ∑ i, a i`, `canonicalCriticalSubset b a` satisfies `b ≤ ∑ i ∈ J, a i`. -/
theorem canonicalCriticalSubset_sum_ge {b : ℕ} {a : Fin n → ℕ} (h : b ≤ ∑ i : Fin n, a i) :
    b ≤ ∑ i ∈ canonicalCriticalSubset b a, a i := by
  classical
  simp only [canonicalCriticalSubset, h, ↓reduceDIte]
  exact (Finset.mem_filter.mp
    ((((Finset.univ : Finset (Finset (Fin n))).filter fun J ↦ b ≤ ∑ i ∈ J, a i).exists_min_image
      Finset.card ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).choose_spec.1)).2

/-- `canonicalCriticalSubset b a` minimizes `|J|` among all `J'` with `b ≤ ∑ i ∈ J', a i`. -/
theorem canonicalCriticalSubset_card_le {b : ℕ} {a : Fin n → ℕ} (h : b ≤ ∑ i : Fin n, a i)
    {J' : Finset (Fin n)} (hJ' : b ≤ ∑ i ∈ J', a i) :
    (canonicalCriticalSubset b a).card ≤ J'.card := by
  classical
  simp only [canonicalCriticalSubset, h, ↓reduceDIte]
  exact ((((Finset.univ : Finset (Finset (Fin n))).filter fun J ↦ b ≤ ∑ i ∈ J, a i).exists_min_image
    Finset.card ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).choose_spec.2)
    J' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ'⟩)

/-- Whenever `b ≤ ∑ i, a i`, `canonicalCriticalSubset b a` is a minimal critical subset
(`\label{thm:edesing_qo_chart_transforms_and_smoothness}`). -/
theorem isMinimalCriticalSubset_canonicalCriticalSubset {b : ℕ} {a : Fin n → ℕ}
    (h : b ≤ ∑ i : Fin n, a i) : IsMinimalCriticalSubset b a (canonicalCriticalSubset b a) :=
  ⟨canonicalCriticalSubset_sum_ge h, fun j₀ hj₀ ↦ by
    by_contra hnot
    have hcard := canonicalCriticalSubset_card_le h (Nat.le_of_not_lt hnot)
    have hlt := Finset.card_erase_lt_of_mem hj₀
    omega⟩

/-- Every coordinate `j₀ ∈ J` in a minimal critical subset has `1 ≤ a j₀`. -/
theorem IsMinimalCriticalSubset.pos_of_mem {b : ℕ} {a : Fin n → ℕ} {J : Finset (Fin n)}
    (hJ : IsMinimalCriticalSubset b a J) {j₀ : Fin n} (hj₀ : j₀ ∈ J) : 1 ≤ a j₀ := by
  have hsplit := (Finset.add_sum_erase J a hj₀).symm
  have hlt := hJ.2 j₀ hj₀
  have hge := hJ.1
  omega

/-- Every `j₀ ∈ J` in a minimal critical subset satisfies `(∑ i ∈ J, a i) - b < a j₀`. -/
theorem IsMinimalCriticalSubset.sub_lt_of_mem {b : ℕ} {a : Fin n → ℕ} {J : Finset (Fin n)}
    (hJ : IsMinimalCriticalSubset b a J) {j₀ : Fin n} (hj₀ : j₀ ∈ J) :
    (∑ i ∈ J, a i) - b < a j₀ := by
  have hsplit := (Finset.add_sum_erase J a hj₀).symm
  have hlt := hJ.2 j₀ hj₀
  have hge := hJ.1
  omega

/-- Any minimal critical subset `J` for `1 ≤ b` is nonempty. -/
theorem IsMinimalCriticalSubset.nonempty {b : ℕ} (hb : 1 ≤ b) {a : Fin n → ℕ} {J : Finset (Fin n)}
    (hJ : IsMinimalCriticalSubset b a J) : J.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  have hge := hJ.1
  simp only [Finset.sum_empty] at hge
  omega

/-- Updated base exponent tuple `a'` on the `x_{j₀}`-chart: `a' j₀ = (∑ i ∈ J, a i) - b`. -/
def qoNextExp (b : ℕ) (a : Fin n → ℕ) (J : Finset (Fin n)) (j₀ : Fin n) : Fin n → ℕ :=
  Function.update a j₀ ((∑ i ∈ J, a i) - b)

/-- Value of `qoNextExp b a J j₀` at `j₀`. -/
@[simp] theorem qoNextExp_self (b : ℕ) (a : Fin n → ℕ) (J : Finset (Fin n)) (j₀ : Fin n) :
    qoNextExp b a J j₀ j₀ = (∑ i ∈ J, a i) - b := by simp [qoNextExp]

/-- Value of `qoNextExp b a J j₀` away from `j₀`. -/
@[simp] theorem qoNextExp_of_ne (b : ℕ) (a : Fin n → ℕ) (J : Finset (Fin n)) {j₀ i : Fin n}
    (hi : i ≠ j₀) : qoNextExp b a J j₀ i = a i := by simp [qoNextExp, hi]

/-- **Strict exponent-sum drop** on every base `x_{j₀}`-chart (`j₀ ∈ J`). -/
theorem qoNextExp_sum_lt {b : ℕ} {a : Fin n → ℕ} {J : Finset (Fin n)}
    (hJ : IsMinimalCriticalSubset b a J) {j₀ : Fin n} (hj₀ : j₀ ∈ J) :
    ∑ i : Fin n, qoNextExp b a J j₀ i < ∑ i : Fin n, a i := by
  have h1 := (Finset.add_sum_erase Finset.univ (qoNextExp b a J j₀) (Finset.mem_univ j₀)).symm
  have h2 := (Finset.add_sum_erase Finset.univ a (Finset.mem_univ j₀)).symm
  have heq := Finset.sum_congr (s₁ := Finset.univ.erase j₀) rfl fun i hi ↦
    qoNextExp_of_ne b a J (Finset.ne_of_mem_erase hi)
  have hlt := hJ.sub_lt_of_mem hj₀
  rw [h1, h2, qoNextExp_self, heq]
  omega
end CriticalSubsetsAndCombinatorics

/-- Smooth codimension-`(|J| + 1)` blowup center ideal `C_J = ⟨z⟩ + ⟨xᵢ : i ∈ J⟩`
(`\label{def:edesing_qo_critical_center_and_charts}`). -/
noncomputable def qoCenterIdeal (K : Type u) [CommRing K] {n : ℕ} (J : Finset (Fin n)) :
    Ideal (MvPolynomial (Option (Fin n)) K) :=
  Ideal.span (insert (MvPolynomial.X none)
    ((fun i : Fin n ↦ MvPolynomial.X (some i)) '' (J : Set (Fin n))))

/-- Definitional unfolding of `qoCenterIdeal`. -/
theorem qoCenterIdeal_def (K : Type u) [CommRing K] {n : ℕ} (J : Finset (Fin n)) :
    qoCenterIdeal K J = Ideal.span (insert (MvPolynomial.X none)
      ((fun i : Fin n ↦ MvPolynomial.X (some i)) '' (J : Set (Fin n)))) := rfl

/-- The `b`-controlled transform `f^{(z)} = 1 - c z^{(∑_{i ∈ J} a i) - b} ∏_{i=0}^{n-1} yᵢ^{aᵢ}`
on the transverse `z`-chart of the blowup along `C_J`. -/
noncomputable def qoZChartTransform (K : Type u) [CommRing K] {n : ℕ} (b : ℕ) (c : K)
    (a : Fin n → ℕ) (J : Finset (Fin n)) : MvPolynomial (Option (Fin n)) K :=
  1 - MvPolynomial.C c * MvPolynomial.X none ^ ((∑ i ∈ J, a i) - b) *
    ∏ i : Fin n, MvPolynomial.X (some i) ^ a i

/-- Definitional unfolding of `qoZChartTransform`. -/
@[simp] theorem qoZChartTransform_def (K : Type u) [CommRing K] {n : ℕ} (b : ℕ) (c : K)
    (a : Fin n → ℕ) (J : Finset (Fin n)) :
    qoZChartTransform K b c a J = 1 - MvPolynomial.C c *
      MvPolynomial.X none ^ ((∑ i ∈ J, a i) - b) * ∏ i : Fin n, MvPolynomial.X (some i) ^ a i := rfl

section CenterAndZChartSmoothness
variable {K : Type u} [CommRing K] {n : ℕ}
/-- **Permissibility of `C_J`**: `qoPoly K b c a ∈ qoCenterIdeal K J ^ b` (`b ≤ ∑ i ∈ J, a i`). -/
theorem qoPoly_mem_qoCenterIdeal_pow {b : ℕ} (c : K) {a : Fin n → ℕ} {J : Finset (Fin n)}
    (hJ : b ≤ ∑ i ∈ J, a i) : qoPoly K b c a ∈ qoCenterIdeal K J ^ b := by
  classical
  have hz : (MvPolynomial.X none : MvPolynomial (Option (Fin n)) K) ∈ qoCenterIdeal K J :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hprod := prod_X_pow_mem_ideal_pow (qoCenterIdeal K J) a J fun j hj ↦
    Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩)
  rw [qoPoly_def, ← Finset.prod_sdiff (Finset.subset_univ J), ← mul_assoc]
  exact sub_mem (Ideal.pow_mem_pow hz b) (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hJ hprod))

/-- **Euler differential identity on the transverse `z`-chart**: for `1 ≤ a j₀`,
`y_{j₀} · ∂_{y_{j₀}} f^{(z)} = - a_{j₀} · (1 - f^{(z)})`. -/
theorem X_mul_pderiv_qoZChartTransform (b : ℕ) (c : K) (a : Fin n → ℕ) (J : Finset (Fin n))
    {j₀ : Fin n} (hj₀ : 1 ≤ a j₀) :
    MvPolynomial.X (some j₀) * MvPolynomial.pderiv (some j₀) (qoZChartTransform K b c a J) =
      -(a j₀ : MvPolynomial (Option (Fin n)) K) * (1 - qoZChartTransform K b c a J) := by
  classical
  have hprod : (∏ i : Fin n, MvPolynomial.X (some i) ^ a i : MvPolynomial (Option (Fin n)) K) =
      (∏ i ∈ Finset.univ.erase j₀, MvPolynomial.X (some i) ^ a i) *
        MvPolynomial.X (some j₀) ^ a j₀ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), mul_comm]
  set P : MvPolynomial (Option (Fin n)) K :=
    MvPolynomial.C c * MvPolynomial.X none ^ ((∑ i ∈ J, a i) - b) *
      ∏ i ∈ Finset.univ.erase j₀, MvPolynomial.X (some i) ^ a i
  have hpP : MvPolynomial.pderiv (some j₀) P = 0 := by
    dsimp [P]
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_of_ne (Option.some_ne_none j₀).symm,
      pderiv_base_prod_eq_zero_of_notMem (Finset.univ.erase j₀) a
        (fun i hi hEq ↦ (Finset.ne_of_mem_erase hi) (Option.some.inj hEq))]
    simp
  have hf_eq : qoZChartTransform K b c a J = 1 - P * MvPolynomial.X (some j₀) ^ a j₀ := by
    rw [qoZChartTransform_def, hprod]
    dsimp [P]
    ring
  have hpow : MvPolynomial.X (some j₀) *
      (MvPolynomial.X (some j₀) ^ (a j₀ - 1) : MvPolynomial (Option (Fin n)) K) =
      MvPolynomial.X (some j₀) ^ a j₀ := by
    conv_rhs => rw [show a j₀ = 1 + (a j₀ - 1) by omega, pow_add, pow_one]
  rw [show 1 - qoZChartTransform K b c a J = P * MvPolynomial.X (some j₀) ^ a j₀ by
      rw [hf_eq]
      ring,
    hf_eq, map_sub, MvPolynomial.pderiv_one, zero_sub, MvPolynomial.pderiv_mul, hpP,
    zero_mul, zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
  calc MvPolynomial.X (some j₀) * -(P * ((a j₀ : MvPolynomial (Option (Fin n)) K) *
        MvPolynomial.X (some j₀) ^ (a j₀ - 1)))
      = -(a j₀ : MvPolynomial (Option (Fin n)) K) *
          (P * (MvPolynomial.X (some j₀) * MvPolynomial.X (some j₀) ^ (a j₀ - 1))) := by ring
    _ = -(a j₀ : MvPolynomial (Option (Fin n)) K) * (P * MvPolynomial.X (some j₀) ^ a j₀) := by
          rw [hpow]
end CenterAndZChartSmoothness

section ReesBlowupCharts
variable (K : Type u) [Field K] {n : ℕ}
/-- Base coordinate permutation placing `J` into `{0, …, |J| - 1}`. -/
noncomputable def qoBasePerm (J : Finset (Fin n)) : Fin n ≃ Fin n :=
  have h1 : Fintype.card {i : Fin n // i ∈ J} = J.card := Fintype.card_coe J
  have h2 : Fintype.card {i : Fin n // i ∉ J} = n - J.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  ((Equiv.sumCompl (fun i : Fin n ↦ i ∈ J)).symm.trans
    (Equiv.sumCongr (Fintype.equivFinOfCardEq h1) (Fintype.equivFinOfCardEq h2))).trans
    (finSumFinEquiv.trans
      (finCongr (Nat.add_sub_of_le (J.card_le_univ.trans_eq (Fintype.card_fin n)))))

private lemma qoBasePerm_lt_card_iff (J : Finset (Fin n)) (i : Fin n) :
    (qoBasePerm J i : ℕ) < J.card ↔ i ∈ J := by
  dsimp [qoBasePerm]
  by_cases hi : i ∈ J
  · simp [Equiv.sumCompl_symm_apply_of_pos hi, hi]
  · simp [Equiv.sumCompl_symm_apply_of_neg hi, hi]

/-- Coordinate bijection `Option (Fin n) ≃ Fin (n + 1)` sending `none ↦ 0` and `J` to `1..|J|`. -/
noncomputable def qoCoordEquiv (J : Finset (Fin n)) : Option (Fin n) ≃ Fin (n + 1) where
  toFun v := Option.elim v 0 (fun i ↦ (qoBasePerm J i).succ)
  invFun := Fin.cases none (fun k ↦ some ((qoBasePerm J).symm k))
  left_inv v := by
    cases v with
    | none => rfl
    | some i => simp
  right_inv m := Fin.cases rfl (fun k ↦ by simp) m

/-- `qoCoordEquiv J v < |J| + 1` holds iff `v = none` or `v = some i` with `i ∈ J`. -/
theorem qoCoordEquiv_lt_iff (J : Finset (Fin n)) (v : Option (Fin n)) :
    (qoCoordEquiv J v : ℕ) < J.card + 1 ↔ v = none ∨ ∃ i ∈ J, v = some i := by
  cases v with
  | none => simp [qoCoordEquiv]
  | some i => simp [qoCoordEquiv, qoBasePerm_lt_card_iff]

/-- Bound `|J| + 1 ≤ n + 1` for the codimension of `C_J`. -/
theorem qoCenterRank_le (J : Finset (Fin n)) : J.card + 1 ≤ n + 1 :=
  Nat.succ_le_succ (J.card_le_univ.trans_eq (Fintype.card_fin n))

/-- Under `MvPolynomial.renameEquiv K (qoCoordEquiv J)`, `qoCenterIdeal K J` maps onto
`AlgebraicGeometry.coordCenterIdeal K (qoCenterRank_le J)`
(`\label{rem:edesing_qo_jung_abhyankar_lipman}`). -/
theorem qoCenterIdeal_map_renameEquiv_eq_coordCenterIdeal (J : Finset (Fin n)) :
    (qoCenterIdeal K J).map (MvPolynomial.renameEquiv K (qoCoordEquiv J)).toRingHom =
      coordCenterIdeal K (qoCenterRank_le J) := by
  rw [qoCenterIdeal_def, coordCenterIdeal_def, Ideal.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_insert_iff, Finset.mem_coe, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, rfl | ⟨i, hi, rfl⟩, rfl⟩
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩
      change MvPolynomial.X _ = MvPolynomial.rename (qoCoordEquiv J) (MvPolynomial.X none)
      rw [MvPolynomial.rename_X]
      rfl
    · refine ⟨⟨(qoCoordEquiv J (some i)).1,
        (qoCoordEquiv_lt_iff J (some i)).mpr (Or.inr ⟨i, hi, rfl⟩)⟩, ?_⟩
      change MvPolynomial.X _ = MvPolynomial.rename (qoCoordEquiv J) (MvPolynomial.X (some i))
      rw [MvPolynomial.rename_X]
      rfl
  · rintro ⟨j, rfl⟩
    let v : Option (Fin n) := (qoCoordEquiv J).symm (Fin.castLE (qoCenterRank_le J) j)
    have hv : qoCoordEquiv J v = Fin.castLE (qoCenterRank_le J) j :=
      (qoCoordEquiv J).apply_symm_apply _
    refine ⟨MvPolynomial.X v, ?_, ?_⟩
    · rcases (qoCoordEquiv_lt_iff J v).mp (hv.symm ▸ j.2) with hv0 | ⟨i, hi, hvi⟩
      · exact Or.inl (congrArg MvPolynomial.X hv0)
      · exact Or.inr ⟨i, hi, congrArg MvPolynomial.X hvi.symm⟩
    · change MvPolynomial.rename (qoCoordEquiv J) (MvPolynomial.X v) = _
      rw [MvPolynomial.rename_X, hv]

/-- Polynomial `K`-algebra presentation of any Rees center chart via `coordBlowupAlgEquiv`. -/
noncomputable def qoReesChartAlgEquiv (J : Finset (Fin n)) (c₀ : Option (Fin n))
    (hc₀ : (qoCoordEquiv J c₀ : ℕ) < J.card + 1) :
    MvPolynomial (Option (Fin n)) K ≃ₐ[K]
      (coordCenterIdeal K (qoCenterRank_le J)).affineBlowup
        (MvPolynomial.X (R := K) (Fin.castLE (qoCenterRank_le J) ⟨(qoCoordEquiv J c₀).1, hc₀⟩))
        (Localization.Away (MvPolynomial.X (R := K)
          (Fin.castLE (qoCenterRank_le J) ⟨(qoCoordEquiv J c₀).1, hc₀⟩))) :=
  (MvPolynomial.renameEquiv K (qoCoordEquiv J)).trans
    (coordBlowupAlgEquiv K (qoCenterRank_le J) ⟨(qoCoordEquiv J c₀).1, hc₀⟩)

private noncomputable def qoChartSubst (J : Finset (Fin n)) (c₀ : Option (Fin n)) :
    Option (Fin n) → MvPolynomial (Option (Fin n)) K
  | none => if (none : Option (Fin n)) = c₀ then MvPolynomial.X c₀
      else MvPolynomial.X c₀ * MvPolynomial.X none
  | some i => by
      classical
      exact if i ∈ J then
        if (some i : Option (Fin n)) = c₀ then MvPolynomial.X c₀
        else MvPolynomial.X c₀ * MvPolynomial.X (some i)
      else MvPolynomial.X (some i)

private lemma qoReesChartAlgEquiv_comp_subst (J : Finset (Fin n)) (c₀ : Option (Fin n))
    (hc₀ : (qoCoordEquiv J c₀ : ℕ) < J.card + 1) (f : MvPolynomial (Option (Fin n)) K) :
    qoReesChartAlgEquiv K J c₀ hc₀ (MvPolynomial.aeval (qoChartSubst K J c₀) f) =
      algebraMap (MvPolynomial (Fin (n + 1)) K) _
        (MvPolynomial.renameEquiv K (qoCoordEquiv J) f) := by
  classical
  let i₀ : Fin (J.card + 1) := ⟨(qoCoordEquiv J c₀).1, hc₀⟩
  let x₀ : MvPolynomial (Fin (n + 1)) K := MvPolynomial.X (Fin.castLE (qoCenterRank_le J) i₀)
  let B := (coordCenterIdeal K (qoCenterRank_le J)).affineBlowup x₀ (Localization.Away x₀)
  let ρ := MvPolynomial.renameEquiv K (qoCoordEquiv J)
  suffices ((qoReesChartAlgEquiv K J c₀ hc₀).toAlgHom.comp
      (MvPolynomial.aeval (qoChartSubst K J c₀)) : MvPolynomial (Option (Fin n)) K →ₐ[K] B) =
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin (n + 1)) K) B).comp ρ.toAlgHom from
    AlgHom.congr_fun this f
  refine MvPolynomial.algHom_ext fun v ↦ ?_
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgEquiv.coe_toAlgHom,
    IsScalarTower.toAlgHom_apply, qoReesChartAlgEquiv, AlgEquiv.trans_apply]
  have hρc : ρ (MvPolynomial.X c₀) = x₀ := MvPolynomial.rename_X (qoCoordEquiv J) c₀
  have hstep : ∀ (w : Option (Fin n)) (hw : (qoCoordEquiv J w : ℕ) < J.card + 1),
      coordBlowupAlgEquiv K (qoCenterRank_le J) i₀
          (ρ (if w = c₀ then MvPolynomial.X c₀ else MvPolynomial.X c₀ * MvPolynomial.X w)) =
        algebraMap _ B (ρ (MvPolynomial.X w)) := fun w hw ↦ by
    by_cases hwc : w = c₀
    · subst hwc
      simp only [↓reduceIte, hρc]
      exact coordBlowupAlgEquiv_apply_X_eq_of_eq K (qoCenterRank_le J) i₀
    · simp only [hwc, ↓reduceIte, map_mul, hρc]
      let j : Fin (J.card + 1) := ⟨(qoCoordEquiv J w).1, hw⟩
      have hj : j ≠ i₀ := fun h ↦ hwc
        ((qoCoordEquiv J).injective (Fin.ext (show (j : ℕ) = (i₀ : ℕ) from congrArg Fin.val h)))
      have hρw : ρ (MvPolynomial.X w) = MvPolynomial.X (Fin.castLE (qoCenterRank_le J) j) :=
        MvPolynomial.rename_X (qoCoordEquiv J) w
      rw [hρw, coordBlowupAlgEquiv_apply_X_eq_of_eq,
        coordBlowupAlgEquiv_apply_X_eq_divBy _ _ _ _ hj]
      ext
      exact algebraMap_mul_divBy _ _
  cases v with
  | none =>
      dsimp [qoChartSubst]
      exact hstep none ((qoCoordEquiv_lt_iff J none).mpr (Or.inl rfl))
  | some i =>
      dsimp [qoChartSubst]
      by_cases hi : i ∈ J
      · simp only [hi, ↓reduceIte]
        exact hstep (some i) ((qoCoordEquiv_lt_iff J (some i)).mpr (Or.inr ⟨i, hi, rfl⟩))
      · simp only [hi, ↓reduceIte]
        have hnot : ¬ (qoCoordEquiv J (some i) : ℕ) < J.card + 1 := by
          rw [qoCoordEquiv_lt_iff]
          rintro (h0 | ⟨k, hk, hEq⟩)
          · exact Option.some_ne_none i h0
          · exact hi (Option.some.inj hEq ▸ hk)
        have hρi : ρ (MvPolynomial.X (some i)) = MvPolynomial.X (qoCoordEquiv J (some i)) :=
          MvPolynomial.rename_X (qoCoordEquiv J) (some i)
        dsimp only [ρ] at hρi ⊢
        rw [hρi]
        exact coordBlowupAlgEquiv_apply_X_eq_of_not_lt K (qoCenterRank_le J) i₀ hnot

/-- Polynomial `K`-algebra presentation of the transverse `z`-chart of `C_J`
(`\label{def:edesing_qo_critical_center_and_charts}`). -/
noncomputable def qoZChartAlgEquiv (J : Finset (Fin n)) :=
  qoReesChartAlgEquiv K J none ((qoCoordEquiv_lt_iff J none).mpr (Or.inl rfl))

/-- Polynomial `K`-algebra presentation of the base `x_{j₀}`-chart (`j₀ ∈ J`) of `C_J`
(`\label{def:edesing_qo_critical_center_and_charts}`). -/
noncomputable def qoBaseChartAlgEquiv (J : Finset (Fin n)) {j₀ : Fin n} (hj₀ : j₀ ∈ J) :=
  qoReesChartAlgEquiv K J (some j₀) ((qoCoordEquiv_lt_iff J (some j₀)).mpr (Or.inr ⟨j₀, hj₀, rfl⟩))

private lemma prod_subst_mul_subset (a : Fin n → ℕ) (J S : Finset (Fin n)) (c₀ : Option (Fin n))
    (hSJ : S ⊆ J) (hc : ∀ i ∈ S, (some i : Option (Fin n)) ≠ c₀) :
    (∏ i ∈ S, qoChartSubst K J c₀ (some i) ^ a i) =
      MvPolynomial.X c₀ ^ (∑ i ∈ S, a i) * ∏ i ∈ S, MvPolynomial.X (some i) ^ a i := by
  have hcongr : (∏ i ∈ S, qoChartSubst K J c₀ (some i) ^ a i) =
      ∏ i ∈ S, (MvPolynomial.X (R := K) c₀ ^ a i * MvPolynomial.X (some i) ^ a i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      simp only [qoChartSubst, hSJ hi, hc i hi, ↓reduceIte]
      rw [mul_pow]
  rw [hcongr, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private lemma prod_subst_compl (a : Fin n → ℕ) (J : Finset (Fin n)) (c₀ : Option (Fin n)) :
    (∏ i ∈ Finset.univ \ J, qoChartSubst K J c₀ (some i) ^ a i) =
      ∏ i ∈ Finset.univ \ J, MvPolynomial.X (some i) ^ a i :=
  Finset.prod_congr rfl fun i hi ↦ by simp [qoChartSubst, (Finset.mem_sdiff.mp hi).2]

/-- **Exact element factorization on the transverse `z`-chart**
(`\label{thm:edesing_qo_chart_transforms_and_smoothness}`). -/
theorem qoZChart_totalTransform_eq {b : ℕ} (c : K) {a : Fin n → ℕ} {J : Finset (Fin n)}
    (hJ : b ≤ ∑ i ∈ J, a i) :
    algebraMap (MvPolynomial (Fin (n + 1)) K) _
        (MvPolynomial.renameEquiv K (qoCoordEquiv J) (qoPoly K b c a)) =
      algebraMap (MvPolynomial (Fin (n + 1)) K) _
          (MvPolynomial.renameEquiv K (qoCoordEquiv J) (MvPolynomial.X none)) ^ b *
        qoZChartAlgEquiv K J (qoZChartTransform K b c a J) := by
  have hc₀ := (qoCoordEquiv_lt_iff J none).mpr (Or.inl rfl)
  have hcomp := qoReesChartAlgEquiv_comp_subst K J none hc₀
  change algebraMap _ _ _ = algebraMap _ _ _ ^ b *
    qoReesChartAlgEquiv K J none hc₀ (qoZChartTransform K b c a J)
  rw [← hcomp (qoPoly K b c a), ← hcomp (MvPolynomial.X none), ← map_pow, ← map_mul]
  congr 1
  rw [qoPoly_def, map_sub, map_pow, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    map_prod]
  simp only [map_pow, MvPolynomial.aeval_X]
  have hbase : (∏ i : Fin n, qoChartSubst K J none (some i) ^ a i) =
      MvPolynomial.X none ^ (∑ i ∈ J, a i) * ∏ i : Fin n, MvPolynomial.X (some i) ^ a i := by
    rw [← Finset.prod_sdiff (Finset.subset_univ J), prod_subst_compl K a J none,
      prod_subst_mul_subset K a J J none Finset.Subset.rfl (fun i _ ↦ Option.some_ne_none i)]
    conv_rhs => rw [← Finset.prod_sdiff (Finset.subset_univ J)]
    ring
  have hpow : MvPolynomial.X (R := K) (none : Option (Fin n)) ^ (∑ i ∈ J, a i) =
      MvPolynomial.X none ^ b * MvPolynomial.X none ^ ((∑ i ∈ J, a i) - b) := by
    rw [← pow_add, Nat.add_sub_of_le hJ]
  have hnone : qoChartSubst K J none none = MvPolynomial.X none := by simp [qoChartSubst]
  rw [hnone, hbase, qoZChartTransform_def, hpow]
  ring

private lemma qoChart_ideal_eq_of_totalTransform {b : ℕ} (c : K) {a : Fin n → ℕ}
    {J : Finset (Fin n)} (c₀ : Option (Fin n)) (hc₀ : (qoCoordEquiv J c₀ : ℕ) < J.card + 1)
    {g : MvPolynomial (Option (Fin n)) K}
    (htot : algebraMap (MvPolynomial (Fin (n + 1)) K) _
        (MvPolynomial.renameEquiv K (qoCoordEquiv J) (qoPoly K b c a)) =
      algebraMap (MvPolynomial (Fin (n + 1)) K) _
          (MvPolynomial.renameEquiv K (qoCoordEquiv J) (MvPolynomial.X c₀)) ^ b *
        qoReesChartAlgEquiv K J c₀ hc₀ g) :
    ((Ideal.span {qoPoly K b c a}).map
        (MvPolynomial.renameEquiv K (qoCoordEquiv J)).toRingHom).map (algebraMap _ _) =
      (((qoCenterIdeal K J).map
          (MvPolynomial.renameEquiv K (qoCoordEquiv J)).toRingHom).map (algebraMap _ _)) ^ b *
        Ideal.span {qoReesChartAlgEquiv K J c₀ hc₀ g} := by
  let i₀ : Fin (J.card + 1) := ⟨(qoCoordEquiv J c₀).1, hc₀⟩
  have hmem : MvPolynomial.X (R := K) (Fin.castLE (qoCenterRank_le J) i₀) ∈
      coordCenterIdeal K (qoCenterRank_le J) := by
    rw [coordCenterIdeal_def]
    exact Ideal.subset_span ⟨i₀, rfl⟩
  let B := (coordCenterIdeal K (qoCenterRank_le J)).affineBlowup
    (MvPolynomial.X (R := K) (Fin.castLE (qoCenterRank_le J) i₀))
    (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE (qoCenterRank_le J) i₀)))
  have hx : algebraMap (MvPolynomial (Fin (n + 1)) K) B
      (MvPolynomial.X (Fin.castLE (qoCenterRank_le J) i₀)) =
      algebraMap (MvPolynomial (Fin (n + 1)) K) B
        (MvPolynomial.renameEquiv K (qoCoordEquiv J) (MvPolynomial.X c₀)) :=
    congrArg (algebraMap (MvPolynomial (Fin (n + 1)) K) B)
      (MvPolynomial.rename_X (qoCoordEquiv J) c₀).symm
  rw [qoCenterIdeal_map_renameEquiv_eq_coordCenterIdeal, Ideal.map_algebraMap_affineBlowup hmem,
    Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, Ideal.map_span,
    Set.image_singleton, Ideal.map_span, Set.image_singleton]
  congr 1
  congr 1
  rw [hx]
  exact htot

/-- **Exact ideal factorization on the transverse `z`-chart**. -/
theorem qoZChart_ideal_eq {b : ℕ} (c : K) {a : Fin n → ℕ} {J : Finset (Fin n)}
    (hJ : b ≤ ∑ i ∈ J, a i) :
    ((Ideal.span {qoPoly K b c a}).map
        (MvPolynomial.renameEquiv K (qoCoordEquiv J)).toRingHom).map (algebraMap _ _) =
      (((qoCenterIdeal K J).map
          (MvPolynomial.renameEquiv K (qoCoordEquiv J)).toRingHom).map (algebraMap _ _)) ^ b *
        Ideal.span {qoZChartAlgEquiv K J (qoZChartTransform K b c a J)} :=
  qoChart_ideal_eq_of_totalTransform K c none _ (qoZChart_totalTransform_eq K c hJ)

/-- **Exact element factorization on each base `x_{j₀}`-chart (`j₀ ∈ J`)**
(`\label{thm:edesing_qo_chart_transforms_and_smoothness}`). -/
theorem qoBaseChart_totalTransform_eq {b : ℕ} (c : K) {a : Fin n → ℕ} {J : Finset (Fin n)}
    {j₀ : Fin n} (hj₀ : j₀ ∈ J) (hJ : b ≤ ∑ i ∈ J, a i) :
    algebraMap (MvPolynomial (Fin (n + 1)) K) _
        (MvPolynomial.renameEquiv K (qoCoordEquiv J) (qoPoly K b c a)) =
      algebraMap (MvPolynomial (Fin (n + 1)) K) _
          (MvPolynomial.renameEquiv K (qoCoordEquiv J) (MvPolynomial.X (some j₀))) ^ b *
        qoBaseChartAlgEquiv K J hj₀ (qoPoly K b c (qoNextExp b a J j₀)) := by
  classical
  have hc₀ := (qoCoordEquiv_lt_iff J (some j₀)).mpr (Or.inr ⟨j₀, hj₀, rfl⟩)
  have hcomp := qoReesChartAlgEquiv_comp_subst K J (some j₀) hc₀
  change algebraMap _ _ _ = algebraMap _ _ _ ^ b *
    qoReesChartAlgEquiv K J (some j₀) hc₀ (qoPoly K b c (qoNextExp b a J j₀))
  rw [← hcomp (qoPoly K b c a), ← hcomp (MvPolynomial.X (some j₀)), ← map_pow, ← map_mul]
  congr 1
  rw [qoPoly_def, map_sub, map_pow, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    map_prod]
  simp only [map_pow, MvPolynomial.aeval_X]
  have hnone : qoChartSubst K J (some j₀) none =
      MvPolynomial.X (some j₀) * MvPolynomial.X none := by simp [qoChartSubst]
  have hj0_s : qoChartSubst K J (some j₀) (some j₀) = MvPolynomial.X (some j₀) := by
    simp [qoChartSubst, hj₀]
  have hJ_prod : (∏ i ∈ J, qoChartSubst K J (some j₀) (some i) ^ a i) =
      MvPolynomial.X (some j₀) ^ (∑ i ∈ J, a i) *
        ∏ i ∈ J.erase j₀, MvPolynomial.X (some i) ^ a i := by
    rw [← Finset.mul_prod_erase J _ hj₀, hj0_s,
      prod_subst_mul_subset K a J (J.erase j₀) (some j₀) (Finset.erase_subset j₀ J)
        (fun i hi hEq ↦ (Finset.ne_of_mem_erase hi) (Option.some.inj hEq)),
      ← mul_assoc, ← pow_add, Finset.add_sum_erase J a hj₀]
  have hrhs : (∏ i : Fin n, MvPolynomial.X (R := K) (some i) ^ qoNextExp b a J j₀ i) =
      MvPolynomial.X (some j₀) ^ ((∑ i ∈ J, a i) - b) *
        ((∏ i ∈ Finset.univ \ J, MvPolynomial.X (some i) ^ a i) *
          (∏ i ∈ J.erase j₀, MvPolynomial.X (some i) ^ a i)) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ J), ← Finset.mul_prod_erase J _ hj₀, qoNextExp_self]
    have h1 : (∏ i ∈ Finset.univ \ J, MvPolynomial.X (R := K) (some i) ^ qoNextExp b a J j₀ i) =
        ∏ i ∈ Finset.univ \ J, MvPolynomial.X (some i) ^ a i :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [qoNextExp_of_ne b a J (fun hEq ↦ (Finset.mem_sdiff.mp hi).2 (by simpa [hEq] using hj₀))]
    have h2 : (∏ i ∈ J.erase j₀, MvPolynomial.X (R := K) (some i) ^ qoNextExp b a J j₀ i) =
        ∏ i ∈ J.erase j₀, MvPolynomial.X (some i) ^ a i :=
      Finset.prod_congr rfl fun i hi ↦ by rw [qoNextExp_of_ne b a J (Finset.ne_of_mem_erase hi)]
    rw [h1, h2]
    ring
  have hpow : MvPolynomial.X (R := K) (some j₀) ^ (∑ i ∈ J, a i) =
      MvPolynomial.X (some j₀) ^ b * MvPolynomial.X (some j₀) ^ ((∑ i ∈ J, a i) - b) := by
    rw [← pow_add, Nat.add_sub_of_le hJ]
  rw [hnone, hj0_s, mul_pow, ← Finset.prod_sdiff (Finset.subset_univ J),
    prod_subst_compl K a J (some j₀), hJ_prod, hpow, qoPoly_def, hrhs]
  ring

/-- **Exact ideal factorization on each base `x_{j₀}`-chart (`j₀ ∈ J`)**. -/
theorem qoBaseChart_ideal_eq {b : ℕ} (c : K) {a : Fin n → ℕ} {J : Finset (Fin n)}
    {j₀ : Fin n} (hj₀ : j₀ ∈ J) (hJ : b ≤ ∑ i ∈ J, a i) :
    ((Ideal.span {qoPoly K b c a}).map
        (MvPolynomial.renameEquiv K (qoCoordEquiv J)).toRingHom).map (algebraMap _ _) =
      (((qoCenterIdeal K J).map
          (MvPolynomial.renameEquiv K (qoCoordEquiv J)).toRingHom).map (algebraMap _ _)) ^ b *
        Ideal.span {qoBaseChartAlgEquiv K J hj₀ (qoPoly K b c (qoNextExp b a J j₀))} :=
  qoChart_ideal_eq_of_totalTransform K c (some j₀) _ (qoBaseChart_totalTransform_eq K c hj₀ hJ)
end ReesBlowupCharts

section ZChartSmoothnessCharZero
variable {K : Type u} [Field K] [CharZero K] {n : ℕ}
/-- **Unconditional smoothness on the transverse `z`-chart in characteristic zero**
(`\label{thm:edesing_qo_chart_transforms_and_smoothness}`). -/
theorem qoZChartTransform_pderiv_ne_zero_of_eval_eq_zero (b : ℕ) (c : K) (a : Fin n → ℕ)
    (J : Finset (Fin n)) {j₀ : Fin n} (hj₀ : 1 ≤ a j₀) {p : Option (Fin n) → K}
    (hp : MvPolynomial.eval p (qoZChartTransform K b c a J) = 0) :
    p (some j₀) ≠ 0 ∧
      MvPolynomial.eval p (MvPolynomial.pderiv (some j₀) (qoZChartTransform K b c a J)) ≠ 0 := by
  have hid := congrArg (MvPolynomial.eval p) (X_mul_pderiv_qoZChartTransform b c a J hj₀)
  simp only [map_mul, MvPolynomial.eval_X, map_neg, map_natCast, map_sub, map_one, hp,
    sub_zero, mul_one] at hid
  have hne : -(a j₀ : K) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  rw [← hid] at hne
  exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

/-- On the entire transverse `z`-chart (`1 ≤ a j₀`, `CharZero K`), no `K`-rational point has
vanishing order `≥ 2` for `qoZChartTransform K b c a J`. -/
theorem qoZChartTransform_not_hasOrderAtLeast_two (b : ℕ) (c : K) (a : Fin n → ℕ)
    (J : Finset (Fin n)) {j₀ : Fin n} (hj₀ : 1 ≤ a j₀) (p : Option (Fin n) → K) :
    ¬ HasOrderAtLeast 2 (qoZChartTransform K b c a J) p := fun hord ↦
  (qoZChartTransform_pderiv_ne_zero_of_eval_eq_zero b c a J hj₀ (hord [] (by simp))).2
    (hord [some j₀] (by simp))

/-- Ideal-power counterpart: `qoZChartTransform K b c a J ∉ maximalIdealAt p ^ 2` everywhere. -/
theorem qoZChartTransform_notMem_maximalIdealAt_sq (b : ℕ) (c : K) (a : Fin n → ℕ)
    (J : Finset (Fin n)) {j₀ : Fin n} (hj₀ : 1 ≤ a j₀) (p : Option (Fin n) → K) :
    qoZChartTransform K b c a J ∉ maximalIdealAt p ^ 2 := fun hmem ↦
  qoZChartTransform_not_hasOrderAtLeast_two b c a J hj₀ p
    (hasOrderAtLeast_of_mem_maximalIdealAt_pow hmem)
end ZChartSmoothnessCharZero

/-! ### 3. Unconditional Arbitrary-Dimension Embedded Order-Reduction Tower -/

section ResolutionTower
/-- Embedded coordinate-blowup resolution tree for `qoPoly K b c a` on `𝔸^{n+1}_K`
(`\label{def:edesing_qo_resolution_tree}`). -/
inductive QOResolutionTree (K : Type u) [CommRing K] {n : ℕ} (b : ℕ) (c : K) : (Fin n → ℕ) → Type
  | terminal {a : Fin n → ℕ} (hres : IsQOResolved a b) : QOResolutionTree K b c a
  | blowup {a : Fin n → ℕ} (J : Finset (Fin n)) (hJ : IsMinimalCriticalSubset b a J)
      (baseCharts : (j₀ : J) → QOResolutionTree K b c (qoNextExp b a J j₀.1)) :
      QOResolutionTree K b c a

/-- Affine leaf chart descriptor in a quasi-ordinary resolution tree. -/
inductive QOLeaf (n : ℕ) : Type
  | zChart (a : Fin n → ℕ) (J : Finset (Fin n)) : QOLeaf n
  | weierstrassLeaf (a : Fin n → ℕ) : QOLeaf n

/-- Controlled-transform polynomial attached to a leaf chart `L : QOLeaf n`. -/
noncomputable def QOLeaf.chartPoly (K : Type u) [CommRing K] {n : ℕ} (b : ℕ) (c : K) :
    QOLeaf n → MvPolynomial (Option (Fin n)) K
  | .zChart a J => qoZChartTransform K b c a J
  | .weierstrassLeaf a => qoPoly K b c a

/-- Membership of an affine leaf chart `L : QOLeaf n` in `T : QOResolutionTree K b c a`. -/
inductive QOResolutionTree.MemLeaf {K : Type u} [CommRing K] {n b : ℕ} {c : K} :
    {a : Fin n → ℕ} → QOResolutionTree K b c a → QOLeaf n → Prop
  | terminal {a : Fin n → ℕ} (hres : IsQOResolved a b) :
      MemLeaf (.terminal hres) (.weierstrassLeaf a)
  | zChart {a : Fin n → ℕ} {J : Finset (Fin n)} (hJ : IsMinimalCriticalSubset b a J)
      (baseCharts : (j₀ : J) → QOResolutionTree K b c (qoNextExp b a J j₀.1)) :
      MemLeaf (.blowup J hJ baseCharts) (.zChart a J)
  | baseChart {a : Fin n → ℕ} {J : Finset (Fin n)} (hJ : IsMinimalCriticalSubset b a J)
      (baseCharts : (j₀ : J) → QOResolutionTree K b c (qoNextExp b a J j₀.1))
      (j₀ : J) {L : QOLeaf n} (hL : MemLeaf (baseCharts j₀) L) : MemLeaf (.blowup J hJ baseCharts) L

/-- Blowup tower height `depth(T) ∈ ℕ` of `T : QOResolutionTree K b c a`. -/
def QOResolutionTree.depth {K : Type u} [CommRing K] {n b : ℕ} {c : K} :
    {a : Fin n → ℕ} → QOResolutionTree K b c a → ℕ
  | _, .terminal _ => 0
  | _, .blowup J _ baseCharts => 1 + J.attach.sup (fun j₀ ↦ (baseCharts j₀).depth)

/-- **Canonical arbitrary-dimension embedded blowup resolution tree** for `qoPoly K b c a`
(`\label{def:edesing_qo_resolution_tree}`). -/
noncomputable def qoResolutionTree (K : Type u) [CommRing K] {n : ℕ} (b : ℕ) (c : K)
    (a : Fin n → ℕ) : QOResolutionTree K b c a :=
  if hres : ∑ i : Fin n, a i < b then QOResolutionTree.terminal hres
  else if hb0 : b = 0 then
    QOResolutionTree.blowup ∅ ⟨by omega, fun j₀ hj₀ ↦ False.elim (Finset.notMem_empty j₀ hj₀)⟩
      (fun j₀ ↦ False.elim (Finset.notMem_empty j₀.1 j₀.2))
  else
    QOResolutionTree.blowup (canonicalCriticalSubset b a)
      (isMinimalCriticalSubset_canonicalCriticalSubset (Nat.le_of_not_lt hres))
      (fun j₀ ↦ qoResolutionTree K b c (qoNextExp b a (canonicalCriticalSubset b a) j₀.1))
termination_by ∑ i : Fin n, a i
decreasing_by
  exact qoNextExp_sum_lt
    (isMinimalCriticalSubset_canonicalCriticalSubset (Nat.le_of_not_lt hres)) j₀.2

private lemma qoResolutionTree_of_lt {K : Type u} [CommRing K] {n b : ℕ} {c : K} {a : Fin n → ℕ}
    (hres : ∑ i : Fin n, a i < b) : qoResolutionTree K b c a = QOResolutionTree.terminal hres := by
  rw [qoResolutionTree]
  simp only [hres, ↓reduceDIte]

private lemma qoResolutionTree_of_ge {K : Type u} [CommRing K] {n b : ℕ} (hb : 1 ≤ b) {c : K}
    {a : Fin n → ℕ} (hge : b ≤ ∑ i : Fin n, a i) :
    qoResolutionTree K b c a = QOResolutionTree.blowup (canonicalCriticalSubset b a)
      (isMinimalCriticalSubset_canonicalCriticalSubset hge)
      (fun j₀ ↦ qoResolutionTree K b c (qoNextExp b a (canonicalCriticalSubset b a) j₀.1)) := by
  have hnot : ¬ (∑ i : Fin n, a i < b) := Nat.not_lt.mpr hge
  have hb0 : b ≠ 0 := by omega
  conv_lhs => rw [qoResolutionTree]
  simp only [hnot, hb0, ↓reduceDIte]

/-- Every `T : QOResolutionTree K b c a` (`1 ≤ b`) contains a resolved Weierstrass leaf
(`\label{thm:edesing_qo_order_reduction_tower}`). -/
theorem QOResolutionTree.exists_weierstrassLeaf {K : Type u} [CommRing K] {n b : ℕ} (hb : 1 ≤ b)
    {c : K} {a : Fin n → ℕ} (T : QOResolutionTree K b c a) :
    ∃ a_leaf : Fin n → ℕ, IsQOResolved a_leaf b ∧ T.MemLeaf (.weierstrassLeaf a_leaf) := by
  induction T with
  | terminal hres => exact ⟨_, hres, .terminal hres⟩
  | blowup J hJ baseCharts ih =>
      obtain ⟨j₀, hj₀⟩ := hJ.nonempty hb
      obtain ⟨a_leaf, hres, hmem⟩ := ih ⟨j₀, hj₀⟩
      exact ⟨a_leaf, hres, .baseChart hJ baseCharts ⟨j₀, hj₀⟩ hmem⟩

/-- Height bound `T.depth ≤ ∑ i : Fin n, a i` for any `T : QOResolutionTree K b c a` (`1 ≤ b`). -/
theorem QOResolutionTree.depth_le_sum {K : Type u} [CommRing K] {n b : ℕ} (hb : 1 ≤ b) {c : K}
    {a : Fin n → ℕ} (T : QOResolutionTree K b c a) : T.depth ≤ ∑ i : Fin n, a i := by
  induction T with
  | terminal _ => exact Nat.zero_le _
  | @blowup a_cur J hJ baseCharts ih =>
      simp only [QOResolutionTree.depth]
      have hpos : 1 ≤ ∑ i : Fin n, a_cur i := by
        have hge := hJ.1
        have hle := Finset.sum_le_univ_sum_of_nonneg (s := J) (f := a_cur) fun _ ↦ Nat.zero_le _
        omega
      have hsup : J.attach.sup (fun j₀ ↦ (baseCharts j₀).depth) ≤ (∑ i : Fin n, a_cur i) - 1 :=
        Finset.sup_le fun j₀ _ ↦ by
          have h1 := ih j₀
          have h2 := qoNextExp_sum_lt hJ j₀.2
          omega
      omega

/-- `(qoResolutionTree K b c a).depth = 0` (`1 ≤ b`) iff `IsQOResolved a b`. -/
theorem qoResolutionTree_depth_eq_zero_iff {K : Type u} [CommRing K] {n b : ℕ} (hb : 1 ≤ b)
    (c : K) (a : Fin n → ℕ) : (qoResolutionTree K b c a).depth = 0 ↔ IsQOResolved a b := by
  by_cases hres : ∑ i : Fin n, a i < b
  · rw [qoResolutionTree_of_lt hres]
    exact ⟨fun _ ↦ hres, fun _ ↦ rfl⟩
  · rw [qoResolutionTree_of_ge hb (Nat.le_of_not_lt hres)]
    simp [QOResolutionTree.depth, IsQOResolved, hres]

/-- **Canonical leaf dichotomy** (`\label{thm:edesing_qo_order_reduction_tower}`) for any
`T : QOResolutionTree K b c a` (`2 ≤ b`, `c ≠ 0`, `CharZero K`). -/
theorem QOResolutionTree.leaf_dichotomy {K : Type u} [Field K] [CharZero K] {n b : ℕ} (hb : 2 ≤ b)
    {c : K} (hc : c ≠ 0) {a : Fin n → ℕ} {T : QOResolutionTree K b c a} {L : QOLeaf n}
    (hL : T.MemLeaf L) :
    (∃ (a_par : Fin n → ℕ) (J : Finset (Fin n)), L = .zChart a_par J ∧
      IsMinimalCriticalSubset b a_par J ∧
      ∀ p : Option (Fin n) → K, MvPolynomial.eval p (L.chartPoly K b c) = 0 →
        ∃ v : Option (Fin n), MvPolynomial.eval p (MvPolynomial.pderiv v (L.chartPoly K b c)) ≠ 0) ∨
    (∃ a_leaf : Fin n → ℕ, L = .weierstrassLeaf a_leaf ∧ IsQOResolved a_leaf b ∧
      ∀ p : Option (Fin n) → K, ¬ HasOrderAtLeast b (L.chartPoly K b c) p) := by
  induction hL with
  | @terminal a_leaf hres =>
      exact Or.inr
        ⟨a_leaf, rfl, hres, (forall_not_hasOrderAtLeast_qoPoly_iff hb hc a_leaf).mpr hres⟩
  | @zChart a_par J hJ _ =>
      refine Or.inl ⟨a_par, J, rfl, hJ, fun p hp ↦ ?_⟩
      obtain ⟨j₀, hj₀⟩ := hJ.nonempty (by omega)
      exact ⟨some j₀,
        (qoZChartTransform_pderiv_ne_zero_of_eval_eq_zero b c a_par J (hJ.pos_of_mem hj₀) hp).2⟩
  | baseChart _ _ _ _ ih => exact ih

/-- **Uniform order drop below `b`** on every leaf `L` of `qoResolutionTree K b c a`
(`\label{thm:edesing_qo_order_reduction_tower}`). -/
theorem qoResolutionTree_not_hasOrderAtLeast_of_memLeaf {K : Type u} [Field K] [CharZero K]
    {n b : ℕ} (hb : 2 ≤ b) {c : K} (hc : c ≠ 0) {a : Fin n → ℕ} {L : QOLeaf n}
    (hL : (qoResolutionTree K b c a).MemLeaf L) (p : Option (Fin n) → K) :
    ¬ HasOrderAtLeast b (L.chartPoly K b c) p := by
  rcases QOResolutionTree.leaf_dichotomy hb hc hL with
    ⟨a_par, J, rfl, -, hsmooth⟩ | ⟨a_leaf, rfl, -, hterm⟩
  · intro hord
    have hl0 : ([] : List (Option (Fin n))).length < b := by
      rw [List.length_nil]
      omega
    obtain ⟨v, hv⟩ := hsmooth p (hord [] hl0)
    have hl1 : ([v] : List (Option (Fin n))).length < b := by
      rw [List.length_singleton]
      omega
    exact hv (hord [v] hl1)
  · exact hterm p

/-- Maximal-ideal power counterpart of `qoResolutionTree_not_hasOrderAtLeast_of_memLeaf`. -/
theorem qoResolutionTree_notMem_maximalIdealAt_pow_of_memLeaf {K : Type u} [Field K] [CharZero K]
    {n b : ℕ} (hb : 2 ≤ b) {c : K} (hc : c ≠ 0) {a : Fin n → ℕ} {L : QOLeaf n}
    (hL : (qoResolutionTree K b c a).MemLeaf L) (p : Option (Fin n) → K) :
    L.chartPoly K b c ∉ maximalIdealAt p ^ b := fun hmem ↦
  qoResolutionTree_not_hasOrderAtLeast_of_memLeaf hb hc hL p
    (hasOrderAtLeast_of_mem_maximalIdealAt_pow hmem)
end ResolutionTower

/-! ### 4. Worked Classical Singularities and Positive-Characteristic Sharpness -/

section ClassicalExamplesAndCharP
private lemma depth_eq_one_of_canonical_singleton {K : Type u} [CommRing K] {n b : ℕ} (hb : 1 ≤ b)
    (c : K) {a : Fin n → ℕ} (hge : b ≤ ∑ i : Fin n, a i) {k₀ : Fin n}
    (hcan : canonicalCriticalSubset b a = {k₀})
    (hnext : ∑ i : Fin n, qoNextExp b a {k₀} k₀ i < b) :
    (qoResolutionTree K b c a).depth = 1 := by
  rw [qoResolutionTree_of_ge hb hge]
  simp only [QOResolutionTree.depth]
  suffices (canonicalCriticalSubset b a).attach.sup
      (fun j₀ ↦ (qoResolutionTree K b c (qoNextExp b a (canonicalCriticalSubset b a) j₀.1)).depth) =
      0 by rw [this]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun j₀ _ ↦ ?_)
  have hj0 : j₀.1 = k₀ := Finset.mem_singleton.mp (hcan ▸ j₀.2)
  have heq : qoNextExp b a (canonicalCriticalSubset b a) j₀.1 = qoNextExp b a {k₀} k₀ := by
    rw [hj0, hcan]
  rw [qoResolutionTree_of_lt (heq.symm ▸ hnext)]
  rfl

/-- **Semicubical cusp (`z² - x₀³ ∈ ℚ[z, x₀]`)** (`\label{prop:edesing_qo_classical_examples}`). -/
theorem cusp_hasOrderAtLeast_iff (p : Option (Fin 1) → ℚ) :
    HasOrderAtLeast 2 (qoPoly ℚ 2 1 ![3]) p ↔ p none = 0 ∧ p (some 0) = 0 := by
  rw [hasOrderAtLeast_qoPoly_iff (by decide : 2 ≤ 2) one_ne_zero ![3] p]
  refine and_congr_right fun _ ↦ ?_
  by_cases hp0 : p (some 0) = 0
  · have hZ : zeroBaseCoords p = {0} := by
      ext i
      fin_cases i
      simp [hp0]
    simp [hZ, hp0]
  · have hZ : zeroBaseCoords p = ∅ := by
      ext i
      fin_cases i
      simp [hp0]
    simp [hZ, hp0]

/-- `{0}` is the unique minimal critical subset for the semicubical cusp `(b = 2, a = ![3])`. -/
theorem cusp_isMinimalCriticalSubset_iff (J : Finset (Fin 1)) :
    IsMinimalCriticalSubset 2 (![3] : Fin 1 → ℕ) J ↔ J = {0} := by
  refine ⟨fun hJ ↦ ?_, ?_⟩
  · obtain ⟨j₀, hj₀⟩ := hJ.nonempty (by decide)
    ext i
    fin_cases i
    fin_cases j₀
    simpa using hj₀
  · rintro rfl
    refine ⟨by simp, fun j₀ hj₀ ↦ ?_⟩
    fin_cases j₀
    simp

/-- After one blowup of `z² - x₀³`, `∂_{x₀}(z'² - x₀) = -1` everywhere on `𝔸²_ℚ`. -/
theorem cusp_nextPoly_pderiv_ne_zero (p : Option (Fin 1) → ℚ) :
    MvPolynomial.eval p
      (MvPolynomial.pderiv (some 0) (qoPoly ℚ 2 1 (qoNextExp 2 ![3] {0} 0))) = -1 := by
  have hexp : qoNextExp 2 (![3] : Fin 1 → ℕ) {0} 0 = ![1] := by
    ext i
    fin_cases i
    simp [qoNextExp]
  rw [hexp, qoPoly_def, Fin.prod_univ_one]
  simp

/-- The canonical resolution tower of the semicubical cusp `z² - x₀³` has depth `1`. -/
theorem cusp_resolution_depth : (qoResolutionTree ℚ 2 (1 : ℚ) ![3]).depth = 1 :=
  have hge : 2 ≤ ∑ i : Fin 1, (![3] : Fin 1 → ℕ) i := by simp
  depth_eq_one_of_canonical_singleton (by decide) 1 hge
    ((cusp_isMinimalCriticalSubset_iff _).mp (isMinimalCriticalSubset_canonicalCriticalSubset hge))
    (by simp [qoNextExp])

/-- **Whitney's umbrella (`z² - x₀² x₁ ∈ ℚ[z, x₀, x₁]`)**
(`\label{prop:edesing_qo_classical_examples}`): order-`≥ 2` locus is the double line `V(z, x₀)`. -/
theorem whitney_hasOrderAtLeast_iff (p : Option (Fin 2) → ℚ) :
    HasOrderAtLeast 2 (qoPoly ℚ 2 1 ![2, 1]) p ↔ p none = 0 ∧ p (some 0) = 0 := by
  rw [hasOrderAtLeast_qoPoly_iff (by decide : 2 ≤ 2) one_ne_zero ![2, 1] p]
  refine and_congr_right fun _ ↦ ?_
  by_cases hp0 : p (some 0) = 0
  · exact ⟨fun _ ↦ hp0, fun _ ↦ Finset.single_le_sum (f := (![2, 1] : Fin 2 → ℕ))
      (fun _ _ ↦ Nat.zero_le _) ((mem_zeroBaseCoords p 0).mpr hp0)⟩
  · refine ⟨fun hsum ↦ ?_, fun h0 ↦ False.elim (hp0 h0)⟩
    have hsub : zeroBaseCoords p ⊆ {1} := fun i hi ↦ by
      have hpi := (mem_zeroBaseCoords p i).mp hi
      fin_cases i
      · exact False.elim (hp0 hpi)
      · simp
    have hle : ∑ i ∈ zeroBaseCoords p, (![2, 1] : Fin 2 → ℕ) i ≤ 1 :=
      (Finset.sum_le_sum_of_subset (f := (![2, 1] : Fin 2 → ℕ)) hsub).trans_eq (by simp)
    exact absurd (hsum.trans hle) (by decide)

/-- `{0}` is the *unique* minimal critical subset for Whitney's umbrella `(b = 2, a = ![2, 1])`. -/
theorem whitney_isMinimalCriticalSubset_iff (J : Finset (Fin 2)) :
    IsMinimalCriticalSubset 2 (![2, 1] : Fin 2 → ℕ) J ↔ J = {0} := by
  refine ⟨fun hJ ↦ ?_, ?_⟩
  · have h0 : (0 : Fin 2) ∈ J := by
      by_contra hnot0
      have hsub : J ⊆ {1} := fun i hi ↦ by
        fin_cases i
        · exact False.elim (hnot0 hi)
        · simp
      have hle : ∑ i ∈ J, (![2, 1] : Fin 2 → ℕ) i ≤ 1 :=
        (Finset.sum_le_sum_of_subset (f := (![2, 1] : Fin 2 → ℕ)) hsub).trans_eq (by simp)
      exact absurd (hJ.1.trans hle) (by decide)
    have hnot1 : (1 : Fin 2) ∉ J := fun h1 ↦ by
      have hge : 2 ≤ ∑ i ∈ J.erase 1, (![2, 1] : Fin 2 → ℕ) i :=
        Finset.single_le_sum (f := (![2, 1] : Fin 2 → ℕ)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨by decide, h0⟩)
      exact absurd (hge.trans_lt (hJ.2 1 h1)) (by decide)
    ext i
    fin_cases i
    · simp [h0]
    · simp [hnot1]
  · rintro rfl
    refine ⟨by simp, fun j₀ hj₀ ↦ ?_⟩
    rw [Finset.mem_singleton] at hj₀
    subst hj₀
    simp

/-- Blowing up Whitney's umbrella along `⟨z, x₀⟩` gives `z'² - x₁`, with `∂_{x₁}(z'² - x₁) = -1`. -/
theorem whitney_nextPoly_pderiv_ne_zero (p : Option (Fin 2) → ℚ) :
    MvPolynomial.eval p
      (MvPolynomial.pderiv (some 1) (qoPoly ℚ 2 1 (qoNextExp 2 ![2, 1] {0} 0))) = -1 := by
  have hexp : qoNextExp 2 (![2, 1] : Fin 2 → ℕ) {0} 0 = ![0, 1] := by
    ext i
    fin_cases i
    · simp [qoNextExp]
    · simp [qoNextExp]
  rw [hexp, qoPoly_def, Fin.prod_univ_two]
  simp

/-- The canonical resolution tower of Whitney's umbrella `z² - x₀² x₁` has depth `1`. -/
theorem whitney_resolution_depth : (qoResolutionTree ℚ 2 (1 : ℚ) ![2, 1]).depth = 1 := by
  have hge : 2 ≤ ∑ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i := by
    rw [Fin.sum_univ_two]
    decide
  have hcan : canonicalCriticalSubset 2 (![2, 1] : Fin 2 → ℕ) = {0} :=
    (whitney_isMinimalCriticalSubset_iff _).mp (isMinimalCriticalSubset_canonicalCriticalSubset hge)
  refine depth_eq_one_of_canonical_singleton (by decide) 1 hge hcan ?_
  rw [Fin.sum_univ_two]
  simp [qoNextExp]

private lemma sum_two_threefold (S : Finset (Fin 3)) :
    ∑ i ∈ S, (![2, 2, 2] : Fin 3 → ℕ) i = 2 * S.card := by
  have hconst : ∀ i ∈ S, (![2, 2, 2] : Fin 3 → ℕ) i = 2 := fun i _ ↦ by
    fin_cases i
    · rfl
    · rfl
    · rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Equimultiple threefold (`z³ - x₀² x₁² x₂² ∈ ℚ[z, x₀, x₁, x₂]`)**
(`\label{prop:edesing_qo_classical_examples}`). -/
theorem threefold_hasOrderAtLeast_iff (p : Option (Fin 3) → ℚ) :
    HasOrderAtLeast 3 (qoPoly ℚ 3 1 ![2, 2, 2]) p ↔ p none = 0 ∧ 2 ≤ (zeroBaseCoords p).card := by
  rw [hasOrderAtLeast_qoPoly_iff (by decide : 2 ≤ 3) one_ne_zero ![2, 2, 2] p,
    sum_two_threefold (zeroBaseCoords p)]
  exact and_congr_right fun _ ↦ by omega

/-- For `z³ - x₀² x₁² x₂²`, `IsMinimalCriticalSubset 3 ![2, 2, 2] J` holds iff `J.card = 2`. -/
theorem threefold_isMinimalCriticalSubset_iff (J : Finset (Fin 3)) :
    IsMinimalCriticalSubset 3 (![2, 2, 2] : Fin 3 → ℕ) J ↔ J.card = 2 := by
  rw [isMinimalCriticalSubset_iff, sum_two_threefold J]
  refine ⟨fun ⟨hge, her⟩ ↦ ?_, fun hcard ↦ ⟨by omega, fun j₀ hj₀ ↦ ?_⟩⟩
  · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
    have hlt := her j₀ hj₀
    rw [sum_two_threefold (J.erase j₀), Finset.card_erase_of_mem hj₀] at hlt
    omega
  · rw [sum_two_threefold (J.erase j₀), Finset.card_erase_of_mem hj₀]
    omega

/-- Every leaf of `qoResolutionTree ℚ 3 1 ![2, 2, 2]` has vanishing order `< 3` on `𝔸⁴_ℚ`. -/
theorem threefold_leaf_not_hasOrderAtLeast {L : QOLeaf 3}
    (hL : (qoResolutionTree ℚ 3 (1 : ℚ) ![2, 2, 2]).MemLeaf L) (p : Option (Fin 3) → ℚ) :
    ¬ HasOrderAtLeast 3 (L.chartPoly ℚ 3 1) p :=
  qoResolutionTree_not_hasOrderAtLeast_of_memLeaf (by decide : 2 ≤ 3) one_ne_zero hL p

/-- Concrete `IsQOResolved` witness after one blowup of `z² - x₀³` (`a' = ![1], b = 2`). -/
theorem cusp_isQOResolved_nextExp : IsQOResolved (qoNextExp 2 (![3] : Fin 1 → ℕ) {0} 0) 2 := by
  simp [IsQOResolved, qoNextExp]

/-- Concrete `IsQOResolved` witness after one blowup of `z² - x₀² x₁` (`a' = ![0, 1], b = 2`). -/
theorem whitney_isQOResolved_nextExp :
    IsQOResolved (qoNextExp 2 (![2, 1] : Fin 2 → ℕ) {0} 0) 2 := by
  rw [IsQOResolved, Fin.sum_univ_two]
  simp [qoNextExp]

/-- Concrete `HasOrderAtLeast` witness for `z² - x₀³` at the origin over `ℚ`. -/
theorem cusp_origin_hasOrderAtLeast :
    HasOrderAtLeast 2 (qoPoly ℚ 2 (1 : ℚ) ![3]) (0 : Option (Fin 1) → ℚ) :=
  (cusp_hasOrderAtLeast_iff 0).mpr ⟨rfl, rfl⟩

/-- Concrete `HasOrderAtLeast` witness for `z² - x₀² x₁` at the origin over `ℚ`. -/
theorem whitney_origin_hasOrderAtLeast :
    HasOrderAtLeast 2 (qoPoly ℚ 2 (1 : ℚ) ![2, 1]) (0 : Option (Fin 2) → ℚ) :=
  (whitney_hasOrderAtLeast_iff 0).mpr ⟨rfl, rfl⟩

/-- Concrete `IsMinimalCriticalSubset` witness `{0}` for `z² - x₀³`. -/
theorem cusp_isMinimalCriticalSubset_zero : IsMinimalCriticalSubset 2 (![3] : Fin 1 → ℕ) {0} :=
  (cusp_isMinimalCriticalSubset_iff {0}).mpr rfl

/-- Concrete `IsMinimalCriticalSubset` witness `{0}` for `z² - x₀² x₁`. -/
theorem whitney_isMinimalCriticalSubset_zero :
    IsMinimalCriticalSubset 2 (![2, 1] : Fin 2 → ℕ) {0} :=
  (whitney_isMinimalCriticalSubset_iff {0}).mpr rfl

/-- Canonical resolution tree of the semicubical cusp `z² - x₀³` over `ℚ`. -/
noncomputable def cuspQOTree : QOResolutionTree ℚ 2 1 ![3] := qoResolutionTree ℚ 2 1 ![3]

/-- Canonical resolution tree of Whitney's umbrella `z² - x₀² x₁` over `ℚ`. -/
noncomputable def whitneyQOTree : QOResolutionTree ℚ 2 1 ![2, 1] :=
  qoResolutionTree ℚ 2 1 ![2, 1]

/-- Transverse `z`-chart leaf of `cuspQOTree`. -/
def cuspZChartLeaf : QOLeaf 1 := .zChart ![3] {0}

/-- Transverse `z`-chart leaf of `whitneyQOTree`. -/
def whitneyZChartLeaf : QOLeaf 2 := .zChart ![2, 1] {0}

/-- Concrete `QOResolutionTree.MemLeaf` witness for `cuspZChartLeaf` in `cuspQOTree`. -/
theorem memLeaf_cuspZChartLeaf : cuspQOTree.MemLeaf cuspZChartLeaf := by
  have hge : 2 ≤ ∑ i : Fin 1, (![3] : Fin 1 → ℕ) i := by simp
  have hcan : canonicalCriticalSubset 2 (![3] : Fin 1 → ℕ) = {0} :=
    (cusp_isMinimalCriticalSubset_iff _).mp (isMinimalCriticalSubset_canonicalCriticalSubset hge)
  have hleaf : QOLeaf.zChart ![3] (canonicalCriticalSubset 2 ![3]) = cuspZChartLeaf :=
    congrArg (QOLeaf.zChart ![3]) hcan
  unfold cuspQOTree
  rw [qoResolutionTree_of_ge (by decide) hge, ← hleaf]
  exact QOResolutionTree.MemLeaf.zChart (isMinimalCriticalSubset_canonicalCriticalSubset hge) _

/-- Concrete `QOResolutionTree.MemLeaf` witness for `whitneyZChartLeaf` in `whitneyQOTree`. -/
theorem memLeaf_whitneyZChartLeaf : whitneyQOTree.MemLeaf whitneyZChartLeaf := by
  have hge : 2 ≤ ∑ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i := by
    rw [Fin.sum_univ_two]
    decide
  have hcan : canonicalCriticalSubset 2 (![2, 1] : Fin 2 → ℕ) = {0} :=
    (whitney_isMinimalCriticalSubset_iff _).mp (isMinimalCriticalSubset_canonicalCriticalSubset hge)
  have hleaf : QOLeaf.zChart ![2, 1] (canonicalCriticalSubset 2 ![2, 1]) = whitneyZChartLeaf :=
    congrArg (QOLeaf.zChart ![2, 1]) hcan
  unfold whitneyQOTree
  rw [qoResolutionTree_of_ge (by decide) hge, ← hleaf]
  exact QOResolutionTree.MemLeaf.zChart (isMinimalCriticalSubset_canonicalCriticalSubset hge) _

/-- Exceptional-divisor point `q₀ = (0, 1)` on the transverse `z`-chart over `ZMod p`
(`\label{prop:edesing_qo_char_p_sharpness}`). -/
def charPPoint (p : ℕ) : Option (Fin 1) → ZMod p
  | none => 0
  | some _ => 1

/-- `{0}` is a minimal critical subset for `z^p - x₀^p` (`b = p, a = ![p]`) over `ZMod p`. -/
theorem charP_isMinimalCriticalSubset (p : ℕ) [Fact p.Prime] :
    IsMinimalCriticalSubset p (![p] : Fin 1 → ℕ) {0} := by
  refine ⟨by simp, fun j₀ hj₀ ↦ ?_⟩
  fin_cases j₀
  simpa using (Fact.out : p.Prime).pos

/-- **Positive-characteristic Frobenius collapse on the `z`-chart**
(`\label{prop:edesing_qo_char_p_sharpness}`): `1 - y₀^p = (1 - y₀)^p` over `ZMod p`. -/
theorem charP_qoZChartTransform_eq_pow (p : ℕ) [Fact p.Prime] :
    qoZChartTransform (ZMod p) p 1 ![p] {0} =
      (1 - MvPolynomial.X (some 0) : MvPolynomial (Option (Fin 1)) (ZMod p)) ^ p := by
  rw [qoZChartTransform_def, Fin.prod_univ_one]
  simp only [Finset.sum_singleton, Matrix.cons_val_zero, tsub_self, pow_zero, map_one, one_mul]
  rw [sub_pow_char, one_pow]

/-- At `q₀ = (0, 1)` over `ZMod p`, `qoZChartTransform (ZMod p) p 1 ![p] {0}` vanishes. -/
theorem charP_qoZChartTransform_eval_eq_zero (p : ℕ) [Fact p.Prime] :
    MvPolynomial.eval (charPPoint p) (qoZChartTransform (ZMod p) p 1 ![p] {0}) = 0 := by
  rw [charP_qoZChartTransform_eq_pow, map_pow, map_sub, map_one, MvPolynomial.eval_X, charPPoint,
    sub_self, zero_pow (Fact.out : p.Prime).ne_zero]

/-- Over `ZMod p`, every first partial derivative of `qoZChartTransform (ZMod p) p 1 ![p] {0}`
vanishes identically in `(ZMod p)[z, y₀]`. -/
theorem charP_qoZChartTransform_pderiv_eq_zero (p : ℕ) [Fact p.Prime] (v : Option (Fin 1)) :
    MvPolynomial.pderiv v (qoZChartTransform (ZMod p) p 1 ![p] {0}) = 0 := by
  rw [charP_qoZChartTransform_eq_pow, MvPolynomial.pderiv_pow,
    CharP.cast_eq_zero (MvPolynomial (Option (Fin 1)) (ZMod p)) p, zero_mul, zero_mul]

/-- **Failure of `z`-chart order reduction in characteristic `p`**
(`\label{prop:edesing_qo_char_p_sharpness}`): `qoZChartTransform ∈ maximalIdealAt q₀ ^ p`. -/
theorem charP_qoZChartTransform_mem_maximalIdealAt_pow (p : ℕ) [Fact p.Prime] :
    qoZChartTransform (ZMod p) p 1 ![p] {0} ∈ maximalIdealAt (charPPoint p) ^ p := by
  rw [charP_qoZChartTransform_eq_pow,
    show (1 - MvPolynomial.X (some 0) : MvPolynomial (Option (Fin 1)) (ZMod p)) =
      -(MvPolynomial.X (some 0) - MvPolynomial.C (charPPoint p (some 0))) by simp [charPPoint]]
  refine Ideal.pow_mem_pow (neg_mem ?_) p
  rw [maximalIdealAt_def]
  exact Ideal.subset_span ⟨some 0, rfl⟩

/-- At `q₀ = (0, 1)` over `ZMod p`, `qoZChartTransform` retains `HasOrderAtLeast p`. -/
theorem charP_qoZChartTransform_hasOrderAtLeast (p : ℕ) [Fact p.Prime] :
    HasOrderAtLeast p (qoZChartTransform (ZMod p) p 1 ![p] {0}) (charPPoint p) :=
  hasOrderAtLeast_of_mem_maximalIdealAt_pow (charP_qoZChartTransform_mem_maximalIdealAt_pow p)
end ClassicalExamplesAndCharP

end AlgebraicGeometry.EmbeddedDesingularization.QuasiOrdinaryWeierstrass
