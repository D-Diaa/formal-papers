/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Kahler.LinearHodge.WeilIdentity

/-!
# The Linear Hodge–Riemann Bilinear Relations

This module establishes the linear Hodge–Riemann bilinear relations on a finite-dimensional Kähler
vector space `(V, g, ω, J)`, building on Weil's Hodge star identity (`WeilIdentity`), the Hard
Lefschetz decomposition (`HardLefschetz`), and the bidegree decomposition (`KahlerBidegree`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Geometry.Kahler.LinearHodge.hodgeRiemannPairing`: the Hermitian Hodge–Riemann pairing
  `Q_K` on `ExteriorComplexSpace V k` for `k ≤ K.complexDim`.

## Main results

* `PaperLib.Geometry.Kahler.LinearHodge.hodgeRiemannPairing_def`: explicit evaluation formula for
  `hodgeRiemannPairing`.
* `PaperLib.Geometry.Kahler.LinearHodge.hodgeRiemannPairing_bidegree_orthogonal`: orthogonality of
  distinct bidegree subspaces under `Q_K`.
* `PaperLib.Geometry.Kahler.LinearHodge.hodgeRiemannPairing_conj_symm`: conjugate (Hermitian)
  symmetry of `Q_K`.
* `PaperLib.Geometry.Kahler.LinearHodge.hodgeRiemannPairing_of_mem_primitive`,
  `PaperLib.Geometry.Kahler.LinearHodge.hodgeRiemannPairing_self_primitive`: coincidence of `Q_K`
  with the Hermitian inner product on primitive forms and positivity `Q_K(α, α) = ‖α‖²`.
* `PaperLib.Geometry.Kahler.LinearHodge.hodgeRiemannPairing_lefschetz_orthogonal`: orthogonality
  of distinct Lefschetz components `L^r P^{k - 2r}`.
* `PaperLib.Geometry.Kahler.LinearHodge.hodgeRiemannPairing_self_lefschetz`: alternating
  Lefschetz signature `Q_K(L^r γ, L^r γ) = (-1)^r (n - k + 2r)_{2r} ‖γ‖²`.
* `PaperLib.Geometry.Kahler.LinearHodge.hodgeRiemann_bilinear_posDef`: combined statement of the
  linear Hodge–Riemann bilinear relations.

## References

* C. Voisin, *Hodge Theory and Complex Algebraic Geometry, I* (2002), Cambridge Studies in Advanced
  Mathematics 76, Ch. 6, §6.2–§6.3, doi:10.1017/cbo9780511615344, ISBN 978-0-521-80260-4, MR1967689.
* D. Huybrechts, *Complex Geometry: An Introduction* (2005), Universitext, Ch. 1, §1.2,
  doi:10.1007/b137952, ISBN 978-3-540-21290-4, MR2093043.

## Tags

Kahler geometry, linear Hodge theory, Hodge-Riemann bilinear relations, Lefschetz decomposition,
Weil operator, primitive forms
-/

public section

noncomputable section

namespace PaperLib.Geometry.Kahler.LinearHodge

open _root_.Geometry.Kahler.LinearHodge TauCeti
open scoped InnerProductSpace WithLp

section HodgeRiemann

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma bidegree_decomp_sum (K : KahlerVectorSpace V) (k : ℕ)
    (α : ExteriorComplexSpace V k) :
    ∑ p : Fin (k + 1), bidegreeProjection K k p.val (k - p.val) α = α := by
  have hsum := (bidegreeDecomposition_exterior K k).2.2.1
  simpa only [sum_apply, ContinuousLinearMap.coe_id', id_eq] using
    DFunLike.congr_fun hsum α

private lemma kahlerConj_exteriorComplexCast {a b : ℕ} (h : a = b)
    (z : ExteriorComplexSpace V a) :
    kahlerConj V b (exteriorComplexCast V h z) = exteriorComplexCast V h (kahlerConj V a z) := by
  subst h; simp

private lemma weilOperator_exteriorComplexCast (K : KahlerVectorSpace V) {a b : ℕ} (h : a = b)
    (z : ExteriorComplexSpace V a) :
    weilOperator K b (exteriorComplexCast V h z) =
      exteriorComplexCast V h (weilOperator K a z) := by
  subst h; simp

private lemma lefschetzMap_exteriorComplexCast (K : KahlerVectorSpace V) {a b : ℕ} (h : a = b)
    (z : ExteriorComplexSpace V a) :
    lefschetzMap K b (exteriorComplexCast V h z) =
      exteriorComplexCast V (by omega : a + 2 = b + 2) (lefschetzMap K a z) := by
  subst h; simp

private lemma lefschetzPow_exteriorComplexCast (K : KahlerVectorSpace V) {a b : ℕ} (r : ℕ)
    (h : a = b) (z : ExteriorComplexSpace V a) :
    lefschetzPow K b r (exteriorComplexCast V h z) =
      exteriorComplexCast V (by omega : a + 2 * r = b + 2 * r) (lefschetzPow K a r z) := by
  subst h; simp

private lemma lefschetzPow_congr (K : KahlerVectorSpace V) (k : ℕ) {r₁ r₂ : ℕ} (hr : r₁ = r₂)
    (z : ExteriorComplexSpace V k) :
    lefschetzPow K k r₁ z =
      exteriorComplexCast V (by omega : k + 2 * r₂ = k + 2 * r₁) (lefschetzPow K k r₂ z) := by
  subst hr; simp

private lemma lefschetzPow_add_apply (K : KahlerVectorSpace V) (k r s : ℕ)
    (z : ExteriorComplexSpace V k) :
    lefschetzPow K k (r + s) z =
      exteriorComplexCast V (by omega : (k + 2 * r) + 2 * s = k + 2 * (r + s))
        (lefschetzPow K (k + 2 * r) s (lefschetzPow K k r z)) := by
  induction s with
  | zero =>
    change lefschetzPow K k r z = _
    rw [lefschetzPow_zero, ContinuousLinearMap.id_apply, exteriorComplexCast_rfl]
  | succ s ih =>
    rw [lefschetzPow_congr K k (show r + (s + 1) = (r + s) + 1 by omega) z, lefschetzPow_succ,
      ContinuousLinearMap.comp_apply, ih, lefschetzPow_succ, ContinuousLinearMap.comp_apply,
      lefschetzMap_exteriorComplexCast, exteriorComplexCast_trans]

private lemma exteriorComplexCast_lefschetzPow_lefschetzPow (K : KahlerVectorSpace V)
    {a c : ℕ} (r s : ℕ) (h : (a + 2 * r) + 2 * s = c) (z : ExteriorComplexSpace V a) :
    exteriorComplexCast V h (lefschetzPow K (a + 2 * r) s (lefschetzPow K a r z)) =
      exteriorComplexCast V (by omega : a + 2 * (r + s) = c) (lefschetzPow K a (r + s) z) := by
  rw [lefschetzPow_add_apply K a r s z, exteriorComplexCast_trans]

private lemma lefschetzPow_lefschetzPow_eq_cast (K : KahlerVectorSpace V)
    (k r s : ℕ) (z : ExteriorComplexSpace V k) :
    lefschetzPow K (k + 2 * r) s (lefschetzPow K k r z) =
      exteriorComplexCast V (by omega : k + 2 * (r + s) = (k + 2 * r) + 2 * s)
        (lefschetzPow K k (r + s) z) := by
  rw [lefschetzPow_add_apply K k r s z, exteriorComplexCast_trans, exteriorComplexCast_rfl]

private lemma neg_one_pow_add_two_mul_sign (a b : ℕ) :
    (-1 : ℂ) ^ (a + 2 * b) = (-1 : ℂ) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma neg_one_pow_choose_two_add_two_mul_sign (s m : ℕ) :
    (-1 : ℂ) ^ ((s + 2 * m) * (s + 2 * m - 1) / 2) = (-1 : ℂ) ^ (s * (s - 1) / 2 + m) := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show s + 2 * (m + 1) = (s + 2 * m) + 1 + 1 by omega,
      Nat.choose_succ_succ (s + 2 * m + 1) 1, Nat.choose_succ_succ (s + 2 * m) 1,
      show Nat.succ 1 = 2 from rfl, Nat.choose_succ_succ (s + 2 * m) 0, Nat.choose_zero_right,
      Nat.choose_one_right,
      show 1 + (s + 2 * m) + (s + 2 * m + (s + 2 * m).choose 2) =
        ((s + 2 * m).choose 2 + 1) + 2 * (s + 2 * m) by omega,
      neg_one_pow_add_two_mul_sign, pow_add, ih, ← pow_add, Nat.add_assoc]

/-- The Hermitian Hodge–Riemann pairing on `ExteriorComplexSpace V k` for `k ≤ K.complexDim`:
`Q_K(α, β) = ((-1)^{k(k-1)/2} / (n - k)!) * W_K(β, L^{n - k} (C_K ᾱ))`. -/
def hodgeRiemannPairing (K : KahlerVectorSpace V) (k : ℕ) (hk : k ≤ K.complexDim) :
    ExteriorComplexSpace V k →ₗ⋆[ℂ] ExteriorComplexSpace V k →ₗ[ℂ] ℂ where
  toFun α :=
    (((-1 : ℂ) ^ (k * (k - 1) / 2) / ((K.complexDim - k).factorial : ℂ))) •
      (kahlerWedgePairing K (by omega : k + (2 * K.complexDim - k) = 2 * K.complexDim)).flip
        (exteriorComplexCast V (by omega : k + 2 * (K.complexDim - k) = 2 * K.complexDim - k)
          (lefschetzPow K k (K.complexDim - k) (weilOperator K k (kahlerConj V k α))))
  map_add' α₁ α₂ := by
    ext β
    simp [map_add]
  map_smul' c α := by
    ext β
    simp only [RingHom.id_apply, map_smulₛₗ, LinearMap.smul_apply, LinearMap.flip_apply,
      smul_eq_mul]
    ring

/-- Explicit evaluation formula for `hodgeRiemannPairing K k hk α β`. -/
theorem hodgeRiemannPairing_def (K : KahlerVectorSpace V) {k : ℕ} (hk : k ≤ K.complexDim)
    (α β : ExteriorComplexSpace V k) :
    hodgeRiemannPairing K k hk α β =
      (((-1 : ℂ) ^ (k * (k - 1) / 2) / ((K.complexDim - k).factorial : ℂ))) *
        kahlerWedgePairing K (by omega : k + (2 * K.complexDim - k) = 2 * K.complexDim) β
          (exteriorComplexCast V (by omega : k + 2 * (K.complexDim - k) = 2 * K.complexDim - k)
            (lefschetzPow K k (K.complexDim - k) (weilOperator K k (kahlerConj V k α)))) := by
  rfl

/-- Orthogonality of distinct bidegree subspaces under `hodgeRiemannPairing`. -/
theorem hodgeRiemannPairing_bidegree_orthogonal (K : KahlerVectorSpace V) {k : ℕ}
    (hk : k ≤ K.complexDim) {p q p' q' : ℕ} (hne : (p, q) ≠ (p', q'))
    {α β : ExteriorComplexSpace V k}
    (hα : α ∈ bidegreeSubspace K k p q) (hβ : β ∈ bidegreeSubspace K k p' q') :
    hodgeRiemannPairing K k hk α β = 0 := by
  by_cases hpq : p + q = k
  · by_cases hpq' : p' + q' = k
    · rw [hodgeRiemannPairing_def]
      have hconj : kahlerConj V k α ∈ bidegreeSubspace K k q p :=
        (kahlerConj_mem_bidegreeSubspace_iff K α).mpr hα
      have hweil : weilOperator K k (kahlerConj V k α) ∈ bidegreeSubspace K k q p := by
        rw [weilOperator_apply_of_mem K (by omega : q + p = k) hconj]
        exact Submodule.smul_mem _ _ hconj
      have hL : exteriorComplexCast V
            (by omega : k + 2 * (K.complexDim - k) = 2 * K.complexDim - k)
            (lefschetzPow K k (K.complexDim - k) (weilOperator K k (kahlerConj V k α))) ∈
          bidegreeSubspace K (2 * K.complexDim - k) (q + (K.complexDim - k))
            (p + (K.complexDim - k)) := by
        rw [exteriorComplexCast_mem_bidegreeSubspace_iff]
        exact lefschetzPow_mem_bidegreeSubspace K (K.complexDim - k) hweil
      have hne_dim : (p' + (q + (K.complexDim - k)), q' + (p + (K.complexDim - k))) ≠
          (K.complexDim, K.complexDim) := fun h ↦
        hne (Prod.ext
          (by have := congrArg Prod.fst h; dsimp at this; omega)
          (by have := congrArg Prod.snd h; dsimp at this; omega))
      rw [kahlerWedgePairing_eq_zero_of_bidegree K
        (by omega : k + (2 * K.complexDim - k) = 2 * K.complexDim) hβ hL hne_dim, mul_zero]
    · have hbot : bidegreeSubspace K k p' q' = ⊥ := by
        rw [bidegreeSubspace_def, bidegreeSubmodule_eq_bot K hpq', Submodule.map_bot]
      rw [hbot, Submodule.mem_bot] at hβ; rw [hβ, map_zero]
  · have hbot : bidegreeSubspace K k p q = ⊥ := by
      rw [bidegreeSubspace_def, bidegreeSubmodule_eq_bot K hpq, Submodule.map_bot]
    rw [hbot, Submodule.mem_bot] at hα; rw [hα, map_zero, LinearMap.zero_apply]

private lemma hodgeRiemannPairing_conj_symm_of_bidegree (K : KahlerVectorSpace V) {k p q : ℕ}
    (hk : k ≤ K.complexDim) (hpq : p + q = k) {α β : ExteriorComplexSpace V k}
    (hα : α ∈ bidegreeSubspace K k p q) (hβ : β ∈ bidegreeSubspace K k p q) :
    star (hodgeRiemannPairing K k hk α β) = hodgeRiemannPairing K k hk β α := by
  -- Step 1: Evaluate the Weil operator on the conjugated `(q, p)`-forms `ᾱ` and `β̄`.
  have hca : kahlerConj V k α ∈ bidegreeSubspace K k q p :=
    (kahlerConj_mem_bidegreeSubspace_iff K α).mpr hα
  have hcb : kahlerConj V k β ∈ bidegreeSubspace K k q p :=
    (kahlerConj_mem_bidegreeSubspace_iff K β).mpr hβ
  have hwa : weilOperator K k (kahlerConj V k α) =
      Complex.I ^ ((q : ℤ) - (p : ℤ)) • kahlerConj V k α :=
    weilOperator_apply_of_mem K (by omega) hca
  have hwb : weilOperator K k (kahlerConj V k β) =
      Complex.I ^ ((q : ℤ) - (p : ℤ)) • kahlerConj V k β :=
    weilOperator_apply_of_mem K (by omega) hcb
  rw [hodgeRiemannPairing_def, hodgeRiemannPairing_def, hwa, hwb]
  simp only [map_smul, smul_eq_mul]
  -- Step 2: Conjugate the scalar prefactor and the wedge pairing via graded commutativity.
  have hI : starRingEnd ℂ Complex.I = Complex.I⁻¹ := by simp [Complex.inv_I]
  have hconj_Ipow : star (Complex.I ^ ((q : ℤ) - (p : ℤ))) = Complex.I ^ ((p : ℤ) - (q : ℤ)) := by
    change starRingEnd ℂ (Complex.I ^ ((q : ℤ) - (p : ℤ))) = _
    rw [map_zpow₀, hI, inv_zpow, ← zpow_neg]
    congr 1; omega
  have hconj_coeff :
      star ((-1 : ℂ) ^ (k * (k - 1) / 2) / ((K.complexDim - k).factorial : ℂ)) =
        (-1 : ℂ) ^ (k * (k - 1) / 2) / ((K.complexDim - k).factorial : ℂ) := by
    change starRingEnd ℂ _ = _
    simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]
  have hpair_star :
      star (kahlerWedgePairing K (by omega : k + (2 * K.complexDim - k) = 2 * K.complexDim) β
        (exteriorComplexCast V (by omega : k + 2 * (K.complexDim - k) = 2 * K.complexDim - k)
          (lefschetzPow K k (K.complexDim - k) (kahlerConj V k α)))) =
        (-1 : ℂ) ^ (k * (2 * K.complexDim - k)) *
          kahlerWedgePairing K (by omega : k + (2 * K.complexDim - k) = 2 * K.complexDim) α
            (exteriorComplexCast V
              (by omega : k + 2 * (K.complexDim - k) = 2 * K.complexDim - k)
              (lefschetzPow K k (K.complexDim - k) (kahlerConj V k β))) := by
    rw [star_kahlerWedgePairing, kahlerConj_exteriorComplexCast, kahlerConj_lefschetzPow,
      kahlerConj_kahlerConj, kahlerWedgePairing_swap K
        (by omega : k + (2 * K.complexDim - k) = 2 * K.complexDim)
        (by omega : (2 * K.complexDim - k) + k = 2 * K.complexDim),
      kahlerWedgePairing_exteriorComplexCast_left K
        (by omega : k + 2 * (K.complexDim - k) = 2 * K.complexDim - k)
        (by omega : (k + 2 * (K.complexDim - k)) + k = 2 * K.complexDim)
        (by omega : (2 * K.complexDim - k) + k = 2 * K.complexDim),
      kahlerWedgePairing_lefschetzPow_left K
        (by omega : (k + 2 * (K.complexDim - k)) + k = 2 * K.complexDim)
        (by omega : k + (k + 2 * (K.complexDim - k)) = 2 * K.complexDim),
      ← kahlerWedgePairing_exteriorComplexCast_right K
        (by omega : k + 2 * (K.complexDim - k) = 2 * K.complexDim - k)
        (by omega : k + (k + 2 * (K.complexDim - k)) = 2 * K.complexDim)
        (by omega : k + (2 * K.complexDim - k) = 2 * K.complexDim)]
  -- Step 3: Cancel the combined Weil and graded-commutativity signs.
  have hsign : Complex.I ^ ((p : ℤ) - (q : ℤ)) * (-1 : ℂ) ^ (k * (2 * K.complexDim - k)) =
      Complex.I ^ ((q : ℤ) - (p : ℤ)) := by
    have h4 : Complex.I ^ ((p : ℤ) - (q : ℤ)) =
        Complex.I ^ ((q : ℤ) - (p : ℤ)) * (-1 : ℂ) ^ k := by
      have hI2 : (-1 : ℂ) = Complex.I ^ (2 : ℤ) := by norm_num [Complex.I_sq]
      rw [hI2, ← zpow_natCast (Complex.I ^ (2 : ℤ)) k, ← zpow_mul, ← zpow_add₀ Complex.I_ne_zero]
      have hexp : ((q : ℤ) - (p : ℤ)) + 2 * (k : ℤ) =
          ((p : ℤ) - (q : ℤ)) + 4 * (q : ℤ) := by omega
      rw [hexp, zpow_add₀ Complex.I_ne_zero, zpow_mul,
        show Complex.I ^ (4 : ℤ) = 1 by norm_num [Complex.I_sq], one_zpow, mul_one]
    have heven : Even (k * (2 * K.complexDim - k) + k) := by
      have hfac : k * (2 * K.complexDim - k) + k = k * (2 * K.complexDim - k + 1) := by
        zify [show k ≤ 2 * K.complexDim by omega]; ring
      rw [hfac]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (2 * K.complexDim - (m + m) + 1), by ring⟩
      · refine ⟨(2 * m + 1) * (K.complexDim - m), ?_⟩
        zify [show 2 * m + 1 ≤ 2 * K.complexDim by omega, show m ≤ K.complexDim by omega]; ring
    obtain ⟨m, hm⟩ := heven
    rw [h4, mul_assoc, ← pow_add, add_comm k, hm, show m + m = 2 * m by omega, pow_mul, neg_one_sq,
      one_pow, mul_one]
  have hrearr : ∀ c i1 s w : ℂ, (s * w) * i1 * c = c * ((i1 * s) * w) := fun _ _ _ _ ↦ by ring
  rw [star_mul, star_mul, hconj_coeff, hconj_Ipow, hpair_star, hrearr, hsign]

/-- Conjugate symmetry (Hermitianity) of `hodgeRiemannPairing`:
`star (Q_K(α, β)) = Q_K(β, α)`. -/
theorem hodgeRiemannPairing_conj_symm (K : KahlerVectorSpace V) {k : ℕ} (hk : k ≤ K.complexDim)
    (α β : ExteriorComplexSpace V k) :
    star (hodgeRiemannPairing K k hk α β) = hodgeRiemannPairing K k hk β α := by
  conv_lhs => rw [← bidegree_decomp_sum K k α, ← bidegree_decomp_sum K k β]
  conv_rhs => rw [← bidegree_decomp_sum K k α, ← bidegree_decomp_sum K k β]
  simp only [star_sum, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  have hp : bidegreeProjection K k p.val (k - p.val) α ∈
      bidegreeSubspace K k p.val (k - p.val) := by
    rw [bidegreeProjection_def]; exact Submodule.starProjection_apply_mem _ _
  have hq : bidegreeProjection K k q.val (k - q.val) β ∈
      bidegreeSubspace K k q.val (k - q.val) := by
    rw [bidegreeProjection_def]; exact Submodule.starProjection_apply_mem _ _
  by_cases hpq : p = q
  · subst hpq
    exact hodgeRiemannPairing_conj_symm_of_bidegree K hk (by have := p.isLt; omega) hp hq
  · have hne : (p.val, k - p.val) ≠ (q.val, k - q.val) :=
      fun h ↦ hpq (Fin.ext (congrArg Prod.fst h))
    rw [hodgeRiemannPairing_bidegree_orthogonal K hk hne hp hq,
      hodgeRiemannPairing_bidegree_orthogonal K hk hne.symm hq hp, star_zero]

/-- On a primitive form `α ∈ primitiveSubspace K k`, `Q_K(α, β) = ⟪α, β⟫_ℂ`. -/
theorem hodgeRiemannPairing_of_mem_primitive (K : KahlerVectorSpace V) {k : ℕ}
    (hk : k ≤ K.complexDim) {α β : ExteriorComplexSpace V k}
    (hα : α ∈ primitiveSubspace K k) :
    hodgeRiemannPairing K k hk α β = ⟪α, β⟫_ℂ := by
  rw [hodgeRiemannPairing_def, ← smul_eq_mul, ← map_smul,
    ← weil_barHodgeStar_primitive K hk (by omega : k + (2 * K.complexDim - k) =
      2 * K.complexDim) hα,
    kahlerWedgePairing_kahlerBarHodgeStar]

/-- Positive definiteness on `primitiveSubspace K k`: `Q_K(α, α) = ‖α‖²`. -/
theorem hodgeRiemannPairing_self_primitive (K : KahlerVectorSpace V) {k : ℕ}
    (hk : k ≤ K.complexDim) {α : ExteriorComplexSpace V k}
    (hα : α ∈ primitiveSubspace K k) :
    hodgeRiemannPairing K k hk α α = (‖α‖ ^ 2 : ℂ) := by
  rw [hodgeRiemannPairing_of_mem_primitive K hk hα, inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma hodgeRiemannPairing_lefschetz_both (K : KahlerVectorSpace V) {k r s : ℕ}
    (hk : k ≤ K.complexDim) (hr : 2 * r ≤ k) (hs : 2 * s ≤ k)
    (γ : ExteriorComplexSpace V (k - 2 * r)) (δ : ExteriorComplexSpace V (k - 2 * s)) :
    hodgeRiemannPairing K k hk
        (exteriorComplexCast V (by omega : (k - 2 * r) + 2 * r = k)
          (lefschetzPow K (k - 2 * r) r γ))
        (exteriorComplexCast V (by omega : (k - 2 * s) + 2 * s = k)
          (lefschetzPow K (k - 2 * s) s δ)) =
      (((-1 : ℂ) ^ (k * (k - 1) / 2) / ((K.complexDim - k).factorial : ℂ))) *
        kahlerWedgePairing K
          (by omega : (k - 2 * s) + ((k - 2 * r) + 2 * (r + (K.complexDim - k) + s)) =
            2 * K.complexDim)
          δ (lefschetzPow K (k - 2 * r) (r + (K.complexDim - k) + s)
            (weilOperator K (k - 2 * r) (kahlerConj V (k - 2 * r) γ))) := by
  rw [hodgeRiemannPairing_def, kahlerConj_exteriorComplexCast, kahlerConj_lefschetzPow,
    weilOperator_exteriorComplexCast, ← weilOperator_lefschetzPow,
    lefschetzPow_exteriorComplexCast, exteriorComplexCast_trans,
    exteriorComplexCast_lefschetzPow_lefschetzPow K r (K.complexDim - k),
    kahlerWedgePairing_exteriorComplexCast_left K (by omega : (k - 2 * s) + 2 * s = k)
      (by omega : (k - 2 * s) + 2 * s + (2 * K.complexDim - k) = 2 * K.complexDim)
      (by omega : k + (2 * K.complexDim - k) = 2 * K.complexDim),
    kahlerWedgePairing_exteriorComplexCast_right K
      (by omega : (k - 2 * r) + 2 * (r + (K.complexDim - k)) = 2 * K.complexDim - k)
      (by omega : (k - 2 * s) + 2 * s + ((k - 2 * r) + 2 * (r + (K.complexDim - k))) =
        2 * K.complexDim)
      (by omega : (k - 2 * s) + 2 * s + (2 * K.complexDim - k) = 2 * K.complexDim),
    kahlerWedgePairing_lefschetzPow_left K
      (by omega : (k - 2 * s) + 2 * s + ((k - 2 * r) + 2 * (r + (K.complexDim - k))) =
        2 * K.complexDim)
      (by omega : (k - 2 * s) + (((k - 2 * r) + 2 * (r + (K.complexDim - k))) + 2 * s) =
        2 * K.complexDim),
    lefschetzPow_lefschetzPow_eq_cast K (k - 2 * r) (r + (K.complexDim - k)) s,
    ← kahlerWedgePairing_exteriorComplexCast_right K
      (by omega : (k - 2 * r) + 2 * (r + (K.complexDim - k) + s) =
        ((k - 2 * r) + 2 * (r + (K.complexDim - k))) + 2 * s)
      (by omega : (k - 2 * s) + ((k - 2 * r) + 2 * (r + (K.complexDim - k) + s)) =
        2 * K.complexDim)
      (by omega : (k - 2 * s) + (((k - 2 * r) + 2 * (r + (K.complexDim - k))) + 2 * s) =
        2 * K.complexDim)]

/-- Orthogonality of distinct Lefschetz components `lefschetzImageSubspace K k r` and
`lefschetzImageSubspace K k s` under `hodgeRiemannPairing`. -/
theorem hodgeRiemannPairing_lefschetz_orthogonal (K : KahlerVectorSpace V) {k r s : ℕ}
    (hk : k ≤ K.complexDim) (hrs : r ≠ s) {α β : ExteriorComplexSpace V k}
    (hα : α ∈ lefschetzImageSubspace K k r) (hβ : β ∈ lefschetzImageSubspace K k s) :
    hodgeRiemannPairing K k hk α β = 0 := by
  wlog hlt : r < s generalizing r s α β
  · have hslt : s < r := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hrs.symm
    exact star_eq_zero.mp ((hodgeRiemannPairing_conj_symm K hk α β).trans
      (this hrs.symm hβ hα hslt))
  by_cases hr : 2 * r ≤ k
  · by_cases hs : 2 * s ≤ k
    · obtain ⟨γ, hγ, rfl⟩ := (mem_lefschetzImageSubspace_of_le K hr α).mp hα
      obtain ⟨δ, _, rfl⟩ := (mem_lefschetzImageSubspace_of_le K hs β).mp hβ
      rw [hodgeRiemannPairing_lefschetz_both K hk hr hs γ δ]
      have hu : weilOperator K (k - 2 * r) (kahlerConj V (k - 2 * r) γ) ∈
          primitiveSubspace K (k - 2 * r) :=
        weilOperator_mem_primitiveSubspace K ((kahlerConj_mem_primitiveSubspace_iff K γ).mpr hγ)
      have hzero : lefschetzPow K (k - 2 * r) (K.complexDim - (k - 2 * r) + 1)
          (weilOperator K (k - 2 * r) (kahlerConj V (k - 2 * r) γ)) = 0 :=
        lefschetzPow_succ_eq_zero_of_mem_primitive K (by omega : k - 2 * r ≤ K.complexDim) hu
      have hpow0 : lefschetzPow K (k - 2 * r) (r + (K.complexDim - k) + s)
          (weilOperator K (k - 2 * r) (kahlerConj V (k - 2 * r) γ)) = 0 := by
        rw [lefschetzPow_congr K (k - 2 * r)
          (show r + (K.complexDim - k) + s = (K.complexDim - (k - 2 * r) + 1) + (s - r - 1) by
            omega), lefschetzPow_add_apply, hzero, map_zero, map_zero, map_zero]
      rw [hpow0, map_zero, mul_zero]
    · have hbot : lefschetzImageSubspace K k s = ⊥ := by
        rw [lefschetzImageSubspace_def]; simp only [hs, ↓reduceDIte]
      rw [hbot, Submodule.mem_bot] at hβ; rw [hβ, map_zero]
  · have hbot : lefschetzImageSubspace K k r = ⊥ := by
      rw [lefschetzImageSubspace_def]; simp only [hr, ↓reduceDIte]
    rw [hbot, Submodule.mem_bot] at hα; rw [hα, map_zero, LinearMap.zero_apply]

/-- Alternating Lefschetz signature on `L^r P^{k - 2r}`:
`Q_K(L^r γ, L^r γ) = (-1)^r ((n - k + 2r)_{2r}) ‖γ‖²`. -/
theorem hodgeRiemannPairing_self_lefschetz (K : KahlerVectorSpace V) {k r : ℕ}
    (hk : k ≤ K.complexDim) (hr : 2 * r ≤ k) {γ : ExteriorComplexSpace V (k - 2 * r)}
    (hγ : γ ∈ primitiveSubspace K (k - 2 * r)) :
    let α := exteriorComplexCast V (by omega : (k - 2 * r) + 2 * r = k)
      (lefschetzPow K (k - 2 * r) r γ)
    hodgeRiemannPairing K k hk α α =
      (-1 : ℂ) ^ r * ((Nat.descFactorial (K.complexDim - k + 2 * r) (2 * r) : ℕ) : ℂ) *
        (‖γ‖ ^ 2 : ℂ) := by
  -- Step 1: Transfer both copies of `L^r` into the right slot and invert Weil's identity.
  intro α
  dsimp only [α]
  rw [hodgeRiemannPairing_lefschetz_both K hk hr hr γ γ]
  have hd_le : k - 2 * r ≤ K.complexDim := by omega
  have hweil := weil_barHodgeStar_primitive K hd_le
    (by omega : (k - 2 * r) + (2 * K.complexDim - (k - 2 * r)) = 2 * K.complexDim) hγ
  have hcast :
      exteriorComplexCast V
          (by omega : (k - 2 * r) + 2 * (K.complexDim - (k - 2 * r)) =
            2 * K.complexDim - (k - 2 * r))
          (lefschetzPow K (k - 2 * r) (K.complexDim - (k - 2 * r))
            (weilOperator K (k - 2 * r) (kahlerConj V (k - 2 * r) γ))) =
        (((-1 : ℂ) ^ ((k - 2 * r) * ((k - 2 * r) - 1) / 2) /
            ((K.complexDim - (k - 2 * r)).factorial : ℂ))⁻¹) •
          kahlerBarHodgeStar K
            (by omega : (k - 2 * r) + (2 * K.complexDim - (k - 2 * r)) = 2 * K.complexDim) γ := by
    have hcne : (-1 : ℂ) ^ ((k - 2 * r) * ((k - 2 * r) - 1) / 2) /
        ((K.complexDim - (k - 2 * r)).factorial : ℂ) ≠ 0 := by
      apply div_ne_zero (pow_ne_zero _ (by norm_num))
      exact_mod_cast (Nat.factorial_pos _).ne'
    rw [hweil, inv_smul_smul₀ hcne]
  have hpair :
      kahlerWedgePairing K
          (by omega : (k - 2 * r) + ((k - 2 * r) + 2 * (r + (K.complexDim - k) + r)) =
            2 * K.complexDim)
          γ (lefschetzPow K (k - 2 * r) (r + (K.complexDim - k) + r)
            (weilOperator K (k - 2 * r) (kahlerConj V (k - 2 * r) γ))) =
        (((-1 : ℂ) ^ ((k - 2 * r) * ((k - 2 * r) - 1) / 2) /
            ((K.complexDim - (k - 2 * r)).factorial : ℂ))⁻¹) *
          (‖γ‖ ^ 2 : ℂ) := by
    rw [lefschetzPow_congr K (k - 2 * r)
        (by omega : r + (K.complexDim - k) + r = K.complexDim - (k - 2 * r)),
      kahlerWedgePairing_exteriorComplexCast_right K
        (by omega : (k - 2 * r) + 2 * (K.complexDim - (k - 2 * r)) =
          (k - 2 * r) + 2 * (r + (K.complexDim - k) + r))
        (by omega : (k - 2 * r) + ((k - 2 * r) + 2 * (K.complexDim - (k - 2 * r))) =
          2 * K.complexDim)
        (by omega : (k - 2 * r) + ((k - 2 * r) + 2 * (r + (K.complexDim - k) + r)) =
          2 * K.complexDim),
      ← kahlerWedgePairing_exteriorComplexCast_right K
        (by omega : (k - 2 * r) + 2 * (K.complexDim - (k - 2 * r)) =
          2 * K.complexDim - (k - 2 * r))
        (by omega : (k - 2 * r) + ((k - 2 * r) + 2 * (K.complexDim - (k - 2 * r))) =
          2 * K.complexDim)
        (by omega : (k - 2 * r) + (2 * K.complexDim - (k - 2 * r)) = 2 * K.complexDim),
      hcast, map_smul, smul_eq_mul, kahlerWedgePairing_kahlerBarHodgeStar,
      inner_self_eq_norm_sq_to_K]
    congr 1
  -- Step 2: Simplify the sign ratio `(-1)^{C(k,2) - C(k - 2r, 2)} = (-1)^r` and falling factorial.
  rw [hpair]
  have hsign : (-1 : ℂ) ^ (k * (k - 1) / 2) *
      ((-1 : ℂ) ^ ((k - 2 * r) * ((k - 2 * r) - 1) / 2))⁻¹ = (-1 : ℂ) ^ r := by
    have hk_eq : k = (k - 2 * r) + 2 * r := by omega
    conv_lhs => arg 1; rw [hk_eq]
    rw [neg_one_pow_choose_two_add_two_mul_sign (k - 2 * r) r, pow_add, mul_assoc,
      mul_comm ((-1 : ℂ) ^ r), ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]
  have hfac_eq : ((K.complexDim - (k - 2 * r)).factorial : ℂ) /
      ((K.complexDim - k).factorial : ℂ) =
      ((Nat.descFactorial (K.complexDim - k + 2 * r) (2 * r) : ℕ) : ℂ) := by
    have hd_eq : K.complexDim - (k - 2 * r) = K.complexDim - k + 2 * r := by omega
    rw [hd_eq]
    have hdvd : (K.complexDim - k).factorial ∣ (K.complexDim - k + 2 * r).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have hdesc : (K.complexDim - k + 2 * r).descFactorial (2 * r) *
        (K.complexDim - k).factorial = (K.complexDim - k + 2 * r).factorial := by
      rw [Nat.descFactorial_eq_div (by omega), Nat.add_sub_cancel, Nat.div_mul_cancel hdvd]
    have hdescC : ((Nat.descFactorial (K.complexDim - k + 2 * r) (2 * r) : ℕ) : ℂ) *
        ((K.complexDim - k).factorial : ℂ) = ((K.complexDim - k + 2 * r).factorial : ℂ) := by
      exact_mod_cast hdesc
    have hne : ((K.complexDim - k).factorial : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos _).ne'
    rw [div_eq_iff hne, hdescC]
  -- Step 3: Combine scalar factors with `‖γ‖²`.
  calc
    ((-1 : ℂ) ^ (k * (k - 1) / 2) / ((K.complexDim - k).factorial : ℂ)) *
        (((-1 : ℂ) ^ ((k - 2 * r) * ((k - 2 * r) - 1) / 2) /
            ((K.complexDim - (k - 2 * r)).factorial : ℂ))⁻¹ *
          (‖γ‖ ^ 2 : ℂ))
      = ((-1 : ℂ) ^ (k * (k - 1) / 2) *
          ((-1 : ℂ) ^ ((k - 2 * r) * ((k - 2 * r) - 1) / 2))⁻¹) *
          (((K.complexDim - (k - 2 * r)).factorial : ℂ) / ((K.complexDim - k).factorial : ℂ)) *
          (‖γ‖ ^ 2 : ℂ) := by
        rw [inv_div]; ring
    _ = (-1 : ℂ) ^ r * ((Nat.descFactorial (K.complexDim - k + 2 * r) (2 * r) : ℕ) : ℂ) *
          (‖γ‖ ^ 2 : ℂ) := by
        rw [hsign, hfac_eq]

/-- **Linear Hodge–Riemann Bilinear Relations**:
on a finite-dimensional Kähler vector space `(V, g, ω, J)` in degree `k ≤ dim_ℂ V`,
`hodgeRiemannPairing K k hk` satisfies:
1. Hermitian (conjugate) symmetry;
2. orthogonality of distinct bidegree subspaces;
3. orthogonality of distinct Lefschetz components `lefschetzImageSubspace K k r`;
4. positive definiteness `Q_K(α, α) = ‖α‖²` on `primitiveSubspace K k`;
5. alternating signature `(-1)^r` on `L^r P^{k - 2r}` (`2 * r ≤ k`). -/
theorem hodgeRiemann_bilinear_posDef (K : KahlerVectorSpace V) {k : ℕ} (hk : k ≤ K.complexDim) :
    (∀ α β : ExteriorComplexSpace V k,
      star (hodgeRiemannPairing K k hk α β) = hodgeRiemannPairing K k hk β α) ∧
    (∀ {p q p' q' : ℕ}, (p, q) ≠ (p', q') →
      ∀ {α β : ExteriorComplexSpace V k},
        α ∈ bidegreeSubspace K k p q → β ∈ bidegreeSubspace K k p' q' →
          hodgeRiemannPairing K k hk α β = 0) ∧
    (∀ {r s : ℕ}, r ≠ s → ∀ {α β : ExteriorComplexSpace V k},
      α ∈ lefschetzImageSubspace K k r → β ∈ lefschetzImageSubspace K k s →
        hodgeRiemannPairing K k hk α β = 0) ∧
    (∀ {α : ExteriorComplexSpace V k}, α ∈ primitiveSubspace K k →
      hodgeRiemannPairing K k hk α α = (‖α‖ ^ 2 : ℂ) ∧
        (α ≠ 0 → 0 < (hodgeRiemannPairing K k hk α α).re)) ∧
    (∀ {r : ℕ} (hr : 2 * r ≤ k) {γ : ExteriorComplexSpace V (k - 2 * r)},
      γ ∈ primitiveSubspace K (k - 2 * r) →
        let α := exteriorComplexCast V (by omega : (k - 2 * r) + 2 * r = k)
          (lefschetzPow K (k - 2 * r) r γ)
        hodgeRiemannPairing K k hk α α =
          (-1 : ℂ) ^ r * ((Nat.descFactorial (K.complexDim - k + 2 * r) (2 * r) : ℕ) : ℂ) *
            (‖γ‖ ^ 2 : ℂ) ∧
          (γ ≠ 0 → 0 < (-1 : ℝ) ^ r * (hodgeRiemannPairing K k hk α α).re)) := by
  refine ⟨fun α β ↦ hodgeRiemannPairing_conj_symm K hk α β,
    fun {_ _ _ _} hne {_ _} hα hβ ↦ hodgeRiemannPairing_bidegree_orthogonal K hk hne hα hβ,
    fun {_ _} hrs {_ _} hα hβ ↦ hodgeRiemannPairing_lefschetz_orthogonal K hk hrs hα hβ,
    fun {α} hα ↦ ⟨hodgeRiemannPairing_self_primitive K hk hα, fun hne ↦ ?_⟩,
    fun {r} hr {γ} hγ ↦ ?_⟩
  · rw [hodgeRiemannPairing_self_primitive K hk hα, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  · intro α
    have hval := hodgeRiemannPairing_self_lefschetz K hk hr hγ
    refine ⟨hval, fun hne ↦ ?_⟩
    dsimp only [α] at hval ⊢
    rw [hval]
    have hre : ((-1 : ℂ) ^ r *
        ((Nat.descFactorial (K.complexDim - k + 2 * r) (2 * r) : ℕ) : ℂ) *
        (‖γ‖ ^ 2 : ℂ)).re =
        (-1 : ℝ) ^ r * (Nat.descFactorial (K.complexDim - k + 2 * r) (2 * r) : ℝ) *
          ‖γ‖ ^ 2 := by
      have hcast : (-1 : ℂ) ^ r *
          ((Nat.descFactorial (K.complexDim - k + 2 * r) (2 * r) : ℕ) : ℂ) *
          (‖γ‖ ^ 2 : ℂ) =
          (((-1 : ℝ) ^ r * (Nat.descFactorial (K.complexDim - k + 2 * r) (2 * r) : ℝ) *
            ‖γ‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hre, ← mul_assoc, ← mul_assoc ((-1 : ℝ) ^ r), ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_mul]
    have hdesc : 0 < (Nat.descFactorial (K.complexDim - k + 2 * r) (2 * r) : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
    exact mul_pos hdesc (sq_pos_of_pos (norm_pos_iff.mpr hne))

end HodgeRiemann

/-! ### Non-Degenerate Witness on `stdKahlerVectorSpace 2` -/

section Witness

/-- Non-degenerate witness for `hodgeRiemann_bilinear_posDef` on `stdKahlerVectorSpace 2` (`ℝ⁴`):
exhibits nonzero primitive `(1, 1)`- and `(2, 0)`-forms with `Q_K = 1 > 0` and an `L`-exact
`(1, 1)`-form with `Q_K = -2 < 0` that is orthogonal to the primitive `(1, 1)`-form. -/
private theorem stdKahlerVectorSpace_hodgeRiemann_witness :
    let K := stdKahlerVectorSpace 2
    let hk : 2 ≤ K.complexDim := by rw [stdKahlerVectorSpace_complexDim]
    ∃ (α₁₁ α₂₀ β : ExteriorComplexSpace (EuclideanSpace ℝ (Fin 4)) 2),
      α₁₁ ∈ primitiveBidegreeSubspace K 2 1 1 ∧ α₁₁ ≠ 0 ∧
      hodgeRiemannPairing K 2 hk α₁₁ α₁₁ = 1 ∧ 0 < (hodgeRiemannPairing K 2 hk α₁₁ α₁₁).re ∧
      α₂₀ ∈ primitiveBidegreeSubspace K 2 2 0 ∧ α₂₀ ≠ 0 ∧
      hodgeRiemannPairing K 2 hk α₂₀ α₂₀ = 1 ∧ 0 < (hodgeRiemannPairing K 2 hk α₂₀ α₂₀).re ∧
      hodgeRiemannPairing K 2 hk α₁₁ α₂₀ = 0 ∧
      β ∈ lefschetzImageSubspace K 2 1 ⊓ bidegreeSubspace K 2 1 1 ∧ β ≠ 0 ∧
      hodgeRiemannPairing K 2 hk β β = -2 ∧ (hodgeRiemannPairing K 2 hk β β).re < 0 ∧
      hodgeRiemannPairing K 2 hk α₁₁ β = 0 := by
  intro K hk
  have hdim : K.complexDim = 2 := stdKahlerVectorSpace_complexDim 2
  obtain ⟨α₁₁, α₂₀, h11_pb, hn11, hnorm11, _, h20_pb, hn20, hnorm20, _⟩ :=
    stdKahlerVectorSpace_weil_witness
  have h11_mem := (mem_primitiveBidegreeSubspace_iff K 2 1 1 α₁₁).mp h11_pb
  have h20_mem := (mem_primitiveBidegreeSubspace_iff K 2 2 0 α₂₀).mp h20_pb
  have hQ11 : hodgeRiemannPairing K 2 hk α₁₁ α₁₁ = 1 := by
    rw [hodgeRiemannPairing_self_primitive K hk h11_mem.1, hnorm11]; norm_num
  have hQ20 : hodgeRiemannPairing K 2 hk α₂₀ α₂₀ = 1 := by
    rw [hodgeRiemannPairing_self_primitive K hk h20_mem.1, hnorm20]; norm_num
  have hQ11_re : 0 < (hodgeRiemannPairing K 2 hk α₁₁ α₁₁).re := by rw [hQ11]; norm_num
  have hQ20_re : 0 < (hodgeRiemannPairing K 2 hk α₂₀ α₂₀).re := by rw [hQ20]; norm_num
  have hQ1120 : hodgeRiemannPairing K 2 hk α₁₁ α₂₀ = 0 :=
    hodgeRiemannPairing_bidegree_orthogonal K hk (by decide) h11_mem.2 h20_mem.2
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hb : ∀ a : Fin K.complexDim, b ⟨2 * a.val + 1, by omega⟩ = K.J (b ⟨2 * a.val, by omega⟩) :=
    fun a ↦ by
      have ha' : a.val < 2 := by have := a.isLt; omega
      exact (stdKahlerVectorSpace_J_basisFun_even 2 ⟨a.val, ha'⟩).symm
  let b' : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    b.reindex (finCongr (by rw [hdim]))
  have hb' : ∀ a : Fin K.complexDim,
      b' ⟨2 * a.val + 1, by omega⟩ = K.J (b' ⟨2 * a.val, by omega⟩) := fun a ↦ by
    simpa [b'] using hb a
  let γ₀ : ExteriorComplexSpace (EuclideanSpace ℝ (Fin 4)) 0 :=
    adaptedExteriorVec K b' ∅ Finset.card_empty
  have hγ₀_norm_sq : ‖γ₀‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) γ₀)
    rw [inner_adaptedExteriorVec_eq_ite, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      Complex.one_re] at hre
    exact_mod_cast hre.symm
  have hγ₀_prim : γ₀ ∈ primitiveSubspace K 0 := by rw [primitiveSubspace_zero]; trivial
  have hγ₀_bid : γ₀ ∈ bidegreeSubspace K 0 0 0 := by
    have hmem := adaptedExteriorVec_mem_bidegreeSubspace K b' hb' ∅ Finset.card_empty
    rwa [Finset.filter_empty, Finset.filter_empty, Finset.card_empty] at hmem
  let β : ExteriorComplexSpace (EuclideanSpace ℝ (Fin 4)) 2 :=
    exteriorComplexCast _ (by omega : (2 - 2 * 1) + 2 * 1 = 2)
      (lefschetzPow K (2 - 2 * 1) 1 γ₀)
  have hβ_lef : β ∈ lefschetzImageSubspace K 2 1 :=
    (mem_lefschetzImageSubspace_of_le K (by omega : 2 * 1 ≤ 2) β).mpr ⟨γ₀, hγ₀_prim, rfl⟩
  have hβ_bid : β ∈ bidegreeSubspace K 2 1 1 := by
    dsimp only [β]
    rw [exteriorComplexCast_mem_bidegreeSubspace_iff]
    exact lefschetzPow_mem_bidegreeSubspace K 1 hγ₀_bid
  have hQβ : hodgeRiemannPairing K 2 hk β β = -2 := by
    have hself := hodgeRiemannPairing_self_lefschetz K hk (by omega : 2 * 1 ≤ 2) hγ₀_prim
    dsimp only at hself
    rw [hself, hdim, ← Complex.ofReal_pow, hγ₀_norm_sq]
    norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero]
  have hQβ_re : (hodgeRiemannPairing K 2 hk β β).re < 0 := by rw [hQβ]; norm_num
  have hnβ : β ≠ 0 := fun h ↦ by
    have h0 : hodgeRiemannPairing K 2 hk β β = 0 := by rw [h, map_zero]
    rw [h0] at hQβ; norm_num at hQβ
  have hα₁₁_lef : α₁₁ ∈ lefschetzImageSubspace K 2 0 := by
    rw [lefschetzImageSubspace_zero]; exact h11_mem.1
  have hQ11β : hodgeRiemannPairing K 2 hk α₁₁ β = 0 :=
    hodgeRiemannPairing_lefschetz_orthogonal K hk (by omega : (0 : ℕ) ≠ 1) hα₁₁_lef hβ_lef
  exact ⟨α₁₁, α₂₀, β, h11_pb, hn11, hQ11, hQ11_re, h20_pb, hn20, hQ20, hQ20_re, hQ1120,
    ⟨hβ_lef, hβ_bid⟩, hnβ, hQβ, hQβ_re, hQ11β⟩

end Witness

end PaperLib.Geometry.Kahler.LinearHodge
