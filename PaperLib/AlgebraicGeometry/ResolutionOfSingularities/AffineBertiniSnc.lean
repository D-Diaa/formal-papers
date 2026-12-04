/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.Basic

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.Field
import PaperLib.AlgebraicGeometry.ModuliCurveK3.K3BertiniSmooth
import TauCeti.RingTheory.Derivation.FormallyEtale

/-!
# Affine Bertini Transversality on Étale and Simple Normal Crossings Charts

This module develops coordinate partial derivations induced by an étale homomorphism from a
polynomial ring over a field `K` and proves, unconditionally under standard Lean axioms in
characteristic zero, two affine Bertini transversality theorems for basepoint-free linear systems:

1. **Affine Bertini smoothness (`exists_nonzero_poly_smooth_hypersurface_of_etale`)**: given an
   étale `K`-algebra map `c : MvPolynomial (Fin n) K →ₐ[K] R` over a characteristic-zero field `K`
   and elements `q : Fin M → R` generating the unit ideal of `R`, there exists a nonzero polynomial
   `G : MvPolynomial (Fin M) K` such that whenever `MvPolynomial.eval t G ≠ 0`, the linear
   combination `q_t = ∑ j, t j • q j` and its étale partial derivatives `etalePartialDeriv c het k`
   generate the unit ideal of `R`.
2. **Affine Bertini transversality to a simple normal crossings boundary
   (`exists_nonzero_poly_snc_transverse_of_algebraicChart`)**: on an algebraic normal crossings
   chart `c : TauCeti.SmoothPair.AlgebraicChart K σ I`, a Zariski-open condition on `t : Fin M → K`
   ensures that at every prime ideal `P` containing `q_t`, some coordinate partial derivative
   `chartPartialDeriv c k q_t` avoids `P` for an index `k` not among the boundary coordinates lying
   in `P`.

## Main definitions

- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.etalePartialDeriv`: the `k`-th coordinate
  `K`-derivation `Derivation K R R` extending `MvPolynomial.pderiv k` along an étale map
  `c : MvPolynomial (Fin n) K →ₐ[K] R`.
- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.chartPartialDeriv`: the `k`-th coordinate
  `K`-derivation on an algebraic normal crossings chart `c : TauCeti.SmoothPair.AlgebraicChart`.

## Main results

- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.etalePartialDeriv_apply_coord`: evaluation
  of `etalePartialDeriv` on `c p`.
- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.etalePartialDeriv_apply_X`: Kronecker-delta
  action of `etalePartialDeriv` on `c (MvPolynomial.X j)`.
- `exists_nonzero_poly_smooth_hypersurface_of_etale`: characteristic-zero affine Bertini Jacobian
  smoothness on an étale chart.
- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.chartPartialDeriv_apply_X`: Kronecker-delta
  action of `chartPartialDeriv` on `c.coord (MvPolynomial.X j)`.
- `exists_nonzero_poly_snc_transverse_of_algebraicChart`: characteristic-zero affine Bertini
  transversality to all boundary strata of an algebraic normal crossings chart.

## References

- Robin Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer, 1977,
  DOI `10.1007/978-1-4757-3849-0`, Section II.8.
- Jean-Pierre Jouanolou, *Théorèmes de Bertini et applications*, Progress in Mathematics **42**,
  Birkhäuser, 1983, ISBN `978-0-8176-3164-2`, Chapter I.
- Robert Lazarsfeld, *Positivity in Algebraic Geometry II*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete **49**, Springer, 2004, DOI `10.1007/978-3-642-18810-7`, Section 9.2.
-/

public section

universe u

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities

open scoped TensorProduct

/-! ### 1. Coordinate Partial Derivations on Étale Charts -/

section EtalePartialDeriv

/-- The `k`-th coordinate `K`-derivation `∂ / ∂X_k : Derivation K R R` extending
`MvPolynomial.pderiv k` uniquely along an étale homomorphism `c : MvPolynomial (Fin n) K →ₐ[K] R`.
-/
noncomputable def etalePartialDeriv
    {K R : Type u} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
    (c : MvPolynomial (Fin n) K →ₐ[K] R)
    (het : let _ : Algebra (MvPolynomial (Fin n) K) R := c.toRingHom.toAlgebra
      Algebra.Etale (MvPolynomial (Fin n) K) R)
    (k : Fin n) : Derivation K R R :=
  let _ : Algebra (MvPolynomial (Fin n) K) R := c.toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin n) K) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (c.commutes a).symm
  have : Algebra.Etale (MvPolynomial (Fin n) K) R := het
  (((Algebra.linearMap (MvPolynomial (Fin n) K) R).compDer
    (MvPolynomial.pderiv k)).extendOfFormallyEtale R)

/-- Evaluating `etalePartialDeriv c het k` on `c p` applies `MvPolynomial.pderiv k` to `p`. -/
theorem etalePartialDeriv_apply_coord
    {K R : Type u} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
    (c : MvPolynomial (Fin n) K →ₐ[K] R)
    (het : let _ : Algebra (MvPolynomial (Fin n) K) R := c.toRingHom.toAlgebra
      Algebra.Etale (MvPolynomial (Fin n) K) R)
    (k : Fin n) (p : MvPolynomial (Fin n) K) :
    etalePartialDeriv c het k (c p) = c (MvPolynomial.pderiv k p) := by
  let _ : Algebra (MvPolynomial (Fin n) K) R := c.toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin n) K) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (c.commutes a).symm
  have : Algebra.Etale (MvPolynomial (Fin n) K) R := het
  change (((Algebra.linearMap (MvPolynomial (Fin n) K) R).compDer
    (MvPolynomial.pderiv k)).extendOfFormallyEtale R)
    (algebraMap (MvPolynomial (Fin n) K) R p) = c (MvPolynomial.pderiv k p)
  rw [Derivation.extendOfFormallyEtale_algebraMap]
  rfl

/-- Kronecker-delta action of `etalePartialDeriv` on the étale coordinates `c (X j)`. -/
@[simp]
theorem etalePartialDeriv_apply_X
    {K R : Type u} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
    (c : MvPolynomial (Fin n) K →ₐ[K] R)
    (het : let _ : Algebra (MvPolynomial (Fin n) K) R := c.toRingHom.toAlgebra
      Algebra.Etale (MvPolynomial (Fin n) K) R)
    (k j : Fin n) :
    etalePartialDeriv c het k (c (MvPolynomial.X j)) = if j = k then 1 else 0 := by
  rw [etalePartialDeriv_apply_coord]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, MvPolynomial.pderiv_X_of_ne hjk]

private lemma derivation_eq_of_apply_X
    {K R : Type u} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
    (c : MvPolynomial (Fin n) K →ₐ[K] R)
    (het : let _ : Algebra (MvPolynomial (Fin n) K) R := c.toRingHom.toAlgebra
      Algebra.Etale (MvPolynomial (Fin n) K) R)
    {N : Type*} [AddCommGroup N] [Module R N] [Module K N]
    {δ₁ δ₂ : Derivation K R N}
    (hX : ∀ j : Fin n, δ₁ (c (MvPolynomial.X j)) = δ₂ (c (MvPolynomial.X j))) :
    δ₁ = δ₂ := by
  let _ : Algebra (MvPolynomial (Fin n) K) R := c.toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin n) K) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (c.commutes a).symm
  have : Algebra.Etale (MvPolynomial (Fin n) K) R := het
  apply Derivation.eq_of_formallyUnramified (S := MvPolynomial (Fin n) K)
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hc : algebraMap (MvPolynomial (Fin n) K) R (MvPolynomial.C a) = algebraMap K R a :=
      c.commutes a
    rw [hc, δ₁.map_algebraMap, δ₂.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, δ₁.leibniz, δ₂.leibniz, hp]
    congr 1
    congr 1
    exact hX j

private lemma derivation_eq_sum_etalePartialDeriv
    {K R : Type u} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
    (c : MvPolynomial (Fin n) K →ₐ[K] R)
    (het : let _ : Algebra (MvPolynomial (Fin n) K) R := c.toRingHom.toAlgebra
      Algebra.Etale (MvPolynomial (Fin n) K) R)
    {N : Type*} [AddCommGroup N] [Module R N] [Module K N] [IsScalarTower K R N]
    (δ : Derivation K R N) (r : R) :
    δ r = ∑ k : Fin n, etalePartialDeriv c het k r • δ (c (MvPolynomial.X k)) := by
  let δ' : Derivation K R N :=
    { toFun := fun b ↦ ∑ k : Fin n, etalePartialDeriv c het k b • δ (c (MvPolynomial.X k))
      map_add' := fun b₁ b₂ ↦ by
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a b ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [(etalePartialDeriv c het k).map_smul, smul_assoc]
      map_one_eq_zero' := by simp
      leibniz' := fun b₁ b₂ ↦ by
        change ∑ k : Fin n,
            etalePartialDeriv c het k (b₁ * b₂) • δ (c (MvPolynomial.X k)) =
          b₁ • ∑ k : Fin n, etalePartialDeriv c het k b₂ • δ (c (MvPolynomial.X k)) +
          b₂ • ∑ k : Fin n, etalePartialDeriv c het k b₁ • δ (c (MvPolynomial.X k))
        simp only [Derivation.leibniz, add_smul, Finset.sum_add_distrib, smul_assoc,
          Finset.smul_sum] }
  have heq : δ = δ' := derivation_eq_of_apply_X c het fun j ↦ by
    change δ (c (MvPolynomial.X j)) =
      ∑ k : Fin n, etalePartialDeriv c het k (c (MvPolynomial.X j)) • δ (c (MvPolynomial.X k))
    simp [etalePartialDeriv_apply_X]
  exact congrArg (fun d : Derivation K R N ↦ d r) heq

end EtalePartialDeriv

/-! ### 2. Characteristic-Zero Affine Bertini Smoothness -/

section AffineBertiniSmooth

private lemma mem_maximalIdeal_sq_of_forall_etalePartialDeriv_mem
    {K R : Type u} [Field K] [CharZero K] [CommRing R] [Algebra K R] {n : ℕ}
    (c : MvPolynomial (Fin n) K →ₐ[K] R)
    (het : let _ : Algebra (MvPolynomial (Fin n) K) R := c.toRingHom.toAlgebra
      Algebra.Etale (MvPolynomial (Fin n) K) R)
    (Q : Ideal R) [Q.IsMaximal] {f : R} (hf : f ∈ Q)
    (hderiv : ∀ k : Fin n, etalePartialDeriv c het k f ∈ Q) :
    f ∈ Q ^ 2 := by
  let _ : Algebra (MvPolynomial (Fin n) K) R := c.toRingHom.toAlgebra
  have _ : IsScalarTower K (MvPolynomial (Fin n) K) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (c.commutes a).symm
  have _ : Algebra.Etale (MvPolynomial (Fin n) K) R := het
  have _ : Algebra.FiniteType K R :=
    Algebra.FiniteType.trans (S := MvPolynomial (Fin n) K) inferInstance inferInstance
  let κ := R ⧸ Q
  let _ : Field κ := Ideal.Quotient.field Q
  have _ : Algebra.FiniteType K κ :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K Q) Ideal.Quotient.mk_surjective
  have _ : Module.Finite K κ := finite_of_finite_type_of_isJacobsonRing K κ
  have _ : Algebra.IsAlgebraic K κ := Algebra.IsAlgebraic.of_finite K κ
  have _ : Algebra.IsSeparable K κ := inferInstance
  have _ : Algebra.FormallyEtale K κ := Algebra.FormallyEtale.of_isSeparable K κ
  let R₂ := R ⧸ Q ^ 2
  let mk₂ : R →ₐ[K] R₂ := Ideal.Quotient.mkₐ K (Q ^ 2)
  let mk₁ : R →ₐ[K] κ := Ideal.Quotient.mkₐ K Q
  let π : R₂ →ₐ[K] κ := Ideal.Quotient.factorₐ K (Ideal.pow_le_self two_ne_zero)
  have hπ_surj : Function.Surjective π := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨mk₂ r, rfl⟩
  have hker_sq : (RingHom.ker π.toRingHom) ^ 2 = ⊥ := by
    rw [eq_bot_iff, pow_two (RingHom.ker π.toRingHom), Ideal.mul_le]
    intro x hx y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha : a ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hx
    have hb : b ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hy
    change Ideal.Quotient.mk (Q ^ 2) a * Ideal.Quotient.mk (Q ^ 2) b = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two Q]
    exact Ideal.mul_mem_mul ha hb
  let s : κ →ₐ[K] R₂ :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K κ) π hπ_surj ⟨2, hker_sq⟩
  have hπs : ∀ y : κ, π (s y) = y :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K κ) π hπ_surj ⟨2, hker_sq⟩
  let I₂ : Ideal R₂ := RingHom.ker π.toRingHom
  have hI₂_mul : ∀ x y : R₂, x ∈ I₂ → y ∈ I₂ → x * y = 0 := fun x y hx hy ↦ by
    have hmem : x * y ∈ I₂ ^ 2 := by rw [pow_two I₂]; exact Ideal.mul_mem_mul hx hy
    rw [hker_sq] at hmem
    exact hmem
  have hmem_I₂ : ∀ r : R, mk₂ r - s (mk₁ r) ∈ I₂ := fun r ↦ by
    change π (mk₂ r - s (mk₁ r)) = 0
    rw [map_sub, hπs]
    exact sub_self _
  let δ : Derivation K R I₂ :=
    { toFun := fun r ↦ ⟨mk₂ r - s (mk₁ r), hmem_I₂ r⟩
      map_add' := fun a b ↦ by
        apply Subtype.ext
        change mk₂ (a + b) - s (mk₁ (a + b)) = (mk₂ a - s (mk₁ a)) + (mk₂ b - s (mk₁ b))
        simp only [map_add]
        ring
      map_smul' := fun a b ↦ by
        apply Subtype.ext
        change mk₂ (a • b) - s (mk₁ (a • b)) = a • (mk₂ b - s (mk₁ b))
        simp only [map_smul, smul_sub]
      map_one_eq_zero' := by
        apply Subtype.ext
        change mk₂ 1 - s (mk₁ 1) = 0
        simp only [map_one, sub_self]
      leibniz' := fun a b ↦ by
        apply Subtype.ext
        change mk₂ (a * b) - s (mk₁ (a * b)) =
          mk₂ a * (mk₂ b - s (mk₁ b)) + mk₂ b * (mk₂ a - s (mk₁ a))
        have hzero : (mk₂ a - s (mk₁ a)) * (mk₂ b - s (mk₁ b)) = 0 :=
          hI₂_mul _ _ (hmem_I₂ a) (hmem_I₂ b)
        rw [map_mul, map_mul, map_mul]
        linear_combination -hzero }
  have hdecomp : δ f = ∑ k : Fin n, etalePartialDeriv c het k f • δ (c (MvPolynomial.X k)) :=
    derivation_eq_sum_etalePartialDeriv c het δ f
  have hsum_zero : ∑ k : Fin n, etalePartialDeriv c het k f • δ (c (MvPolynomial.X k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    apply Subtype.ext
    change mk₂ (etalePartialDeriv c het k f) * (δ (c (MvPolynomial.X k))).1 = 0
    refine hI₂_mul _ _ ?_ (δ (c (MvPolynomial.X k))).2
    change π (mk₂ (etalePartialDeriv c het k f)) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hderiv k)
  have hδf_zero : (δ f).1 = 0 := by
    rw [hdecomp, hsum_zero]
    rfl
  have hmk₁_f : mk₁ f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have hmk₂_f : mk₂ f = 0 := by
    have h : mk₂ f - s (mk₁ f) = 0 := hδf_zero
    rw [hmk₁_f, map_zero, sub_zero] at h
    exact h
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmk₂_f

/-- **Characteristic-zero affine Bertini smoothness via étale partial derivations**: given an étale
`K`-algebra homomorphism `c : MvPolynomial (Fin n) K →ₐ[K] R` over a characteristic-zero field `K`
and elements `q : Fin M → R` generating the unit ideal of `R`, there exists a nonzero polynomial
`G : MvPolynomial (Fin M) K` such that for every `t : Fin M → K` with `MvPolynomial.eval t G ≠ 0`,
the linear combination `q_t = ∑ j, t j • q j` and its étale partial derivatives
`etalePartialDeriv c het k q_t` generate the unit ideal of `R`. -/
theorem exists_nonzero_poly_smooth_hypersurface_of_etale
    {K R : Type u} [Field K] [CharZero K] [CommRing R] [Algebra K R] {n M : ℕ}
    (c : MvPolynomial (Fin n) K →ₐ[K] R)
    (het : let _ : Algebra (MvPolynomial (Fin n) K) R := c.toRingHom.toAlgebra
      Algebra.Etale (MvPolynomial (Fin n) K) R)
    (q : Fin M → R) (hq : Ideal.span (Set.range q) = ⊤) :
    ∃ G : MvPolynomial (Fin M) K, G ≠ 0 ∧
      ∀ t : Fin M → K, MvPolynomial.eval t G ≠ 0 →
        let q_t : R := ∑ j : Fin M, t j • q j
        Ideal.span
          (insert q_t (Set.range (fun k : Fin n ↦ etalePartialDeriv c het k q_t))) = ⊤ := by
  have hcC : c.toRingHom.comp MvPolynomial.C = algebraMap K R := by
    ext a
    exact c.commutes a
  have hc_et : c.toRingHom.Etale := by
    let _ : Algebra (MvPolynomial (Fin n) K) R := c.toRingHom.toAlgebra
    exact RingHom.etale_algebraMap.mpr het
  obtain ⟨G, hG_ne, hG⟩ :=
    _root_.AlgebraicGeometry.K3Projective.exists_poly_bertini_smooth_affine
      c.toRingHom hcC hc_et q hq
  refine ⟨G, hG_ne, fun t ht ↦ ?_⟩
  dsimp only
  set q_t : R := ∑ j : Fin M, t j • q j
  have hqt_eq : q_t = ∑ j : Fin M, algebraMap K R (t j) * q j := by
    simp only [q_t, Algebra.smul_def]
  by_contra hne
  obtain ⟨Q, hQ_max, hle⟩ := Ideal.exists_le_maximal _ hne
  have hqt_mem : q_t ∈ Q := hle (Ideal.subset_span (Set.mem_insert q_t _))
  have hderiv_mem : ∀ k : Fin n, etalePartialDeriv c het k q_t ∈ Q := fun k ↦
    hle (Ideal.subset_span (Set.mem_insert_of_mem q_t (Set.mem_range_self k)))
  have hqt_sq : q_t ∈ Q ^ 2 :=
    mem_maximalIdeal_sq_of_forall_etalePartialDeriv_mem c het Q hqt_mem hderiv_mem
  have hloc_not :
      algebraMap R (Localization.AtPrime Q) q_t ∉
        IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ 2 := by
    rw [hqt_eq]
    exact hG t ht Q (hqt_eq ▸ hqt_mem)
  apply hloc_not
  have hmap_sq :
      (Q ^ 2).map (algebraMap R (Localization.AtPrime Q)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ 2 := by
    rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal Q (Localization.AtPrime Q)]
  rw [← hmap_sq]
  exact Ideal.mem_map_of_mem _ hqt_sq

end AffineBertiniSmooth

/-! ### 3. Chart Partial Derivations and Simple Normal Crossings Transversality -/

section AlgebraicChartTransversality

/-- The `k`-th coordinate `K`-derivation on an algebraic normal crossings chart
`c : TauCeti.SmoothPair.AlgebraicChart K σ I`, viewing `R` as a `K`-algebra via `σ`. -/
noncomputable def chartPartialDeriv
    {K R : Type u} [Field K] [CommRing R] {σ : K →+* R} {I : Ideal R}
    (c : TauCeti.SmoothPair.AlgebraicChart K σ I) (k : Fin c.n) :
    let _ : Algebra K R := σ.toAlgebra
    Derivation K R R :=
  let _ : Algebra K R := σ.toAlgebra
  etalePartialDeriv
    { c.coord with commutes' := fun a ↦ c.coord_C a }
    c.etale k

/-- Kronecker-delta action of `chartPartialDeriv` on the chart coordinates `c.coord (X j)`. -/
@[simp]
theorem chartPartialDeriv_apply_X
    {K R : Type u} [Field K] [CommRing R] {σ : K →+* R} {I : Ideal R}
    (c : TauCeti.SmoothPair.AlgebraicChart K σ I) (k j : Fin c.n) :
    chartPartialDeriv c k (c.coord (MvPolynomial.X j)) = if j = k then 1 else 0 := by
  let _ : Algebra K R := σ.toAlgebra
  exact etalePartialDeriv_apply_X
    { c.coord with commutes' := fun a ↦ c.coord_C a } c.etale k j

private lemma exists_nonzero_poly_snc_stratum
    {K R : Type u} [Field K] [CharZero K] [CommRing R] {σ : K →+* R} {I : Ideal R}
    (c : TauCeti.SmoothPair.AlgebraicChart K σ I) {M : ℕ} (q : Fin M → R)
    (hq : Ideal.span (Set.range q) = ⊤) (Λ : Finset (Fin c.r)) :
    let _ : Algebra K R := σ.toAlgebra
    ∃ G : MvPolynomial (Fin M) K, G ≠ 0 ∧
      ∀ t : Fin M → K, MvPolynomial.eval t G ≠ 0 →
        let q_t : R := ∑ j : Fin M, t j • q j
        ∀ (P : Ideal R) [P.IsPrime], q_t ∈ P →
          (∀ i ∈ Λ, c.coord (MvPolynomial.X (Fin.castLE c.le i)) ∈ P) →
          ∃ k : Fin c.n, (∀ i ∈ Λ, Fin.castLE c.le i ≠ k) ∧
            chartPartialDeriv c k q_t ∉ P := by
  classical
  let _ : Algebra K R := σ.toAlgebra
  let cAlg : MvPolynomial (Fin c.n) K →ₐ[K] R :=
    { c.coord with commutes' := fun a ↦ c.coord_C a }
  let S : Finset (Fin c.n) :=
    Finset.univ.filter (fun k : Fin c.n ↦ ∀ i ∈ Λ, Fin.castLE c.le i ≠ k)
  let e : Fin S.card ≃ {k : Fin c.n // k ∈ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let proj : MvPolynomial (Fin c.n) K →ₐ[K] MvPolynomial (Fin S.card) K :=
    MvPolynomial.aeval fun k : Fin c.n ↦
      if hk : k ∈ S then MvPolynomial.X (e.symm ⟨k, hk⟩) else 0
  let incl : MvPolynomial (Fin S.card) K →ₐ[K] MvPolynomial (Fin c.n) K :=
    MvPolynomial.aeval fun m : Fin S.card ↦ MvPolynomial.X (e m).1
  have hproj_X : ∀ k : Fin c.n,
      proj (MvPolynomial.X k) = if hk : k ∈ S then MvPolynomial.X (e.symm ⟨k, hk⟩) else 0 :=
    fun k ↦ MvPolynomial.aeval_X _ k
  have hincl_X : ∀ m : Fin S.card, incl (MvPolynomial.X m) = MvPolynomial.X (e m).1 :=
    fun m ↦ MvPolynomial.aeval_X _ m
  have hproj_incl : ∀ p : MvPolynomial (Fin S.card) K, proj (incl p) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X p₁ m h₁ =>
      rw [map_mul, map_mul, h₁, hincl_X, hproj_X, dite_eq_left (e m).2]
      simp
  let J : Ideal (MvPolynomial (Fin c.n) K) :=
    Ideal.span ((fun i : Fin c.r ↦
      (MvPolynomial.X (Fin.castLE c.le i) : MvPolynomial (Fin c.n) K)) '' (Λ : Set (Fin c.r)))
  let IΛ : Ideal R := J.map c.coord
  have hsub_J : ∀ p : MvPolynomial (Fin c.n) K, p - incl (proj p) ∈ J := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, sub_self]
      exact J.zero_mem
    | add p₁ p₂ h₁ h₂ =>
      have h : (p₁ + p₂) - incl (proj (p₁ + p₂)) =
          (p₁ - incl (proj p₁)) + (p₂ - incl (proj p₂)) := by
        simp only [map_add]; ring
      rw [h]
      exact J.add_mem h₁ h₂
    | mul_X p₁ k h₁ =>
      by_cases hk : k ∈ S
      · have hX : incl (proj (MvPolynomial.X k)) = MvPolynomial.X k := by
          rw [hproj_X, dite_eq_left hk, hincl_X]
          simp
        have h : p₁ * MvPolynomial.X k - incl (proj (p₁ * MvPolynomial.X k)) =
            (p₁ - incl (proj p₁)) * MvPolynomial.X k := by
          simp only [map_mul, hX]; ring
        rw [h]
        exact J.mul_mem_right _ h₁
      · have hk_mem : (MvPolynomial.X k : MvPolynomial (Fin c.n) K) ∈ J := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hk
          obtain ⟨i, hi, rfl⟩ := hk
          exact Ideal.subset_span ⟨i, hi, rfl⟩
        have hX0 : proj (MvPolynomial.X k) = 0 := by
          rw [hproj_X, dite_eq_right hk]
        simp only [map_mul, hX0, mul_zero, map_zero, sub_zero]
        exact J.mul_mem_left _ hk_mem
  let RΛ := R ⧸ IΛ
  let π : R →ₐ[K] RΛ := Ideal.Quotient.mkₐ K IΛ
  let cΛ : MvPolynomial (Fin S.card) K →ₐ[K] RΛ := π.comp (cAlg.comp incl)
  have hcΛ_proj : ∀ p : MvPolynomial (Fin c.n) K, cΛ (proj p) = π (cAlg p) := fun p ↦ by
    change π (cAlg (incl (proj p))) = π (cAlg p)
    symm
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem c.coord (hsub_J p))
  -- Prove `cΛ` is étale via base change `A' ⊗[A] R ≃ₐ[A'] RΛ`.
  have hetΛ :
      let _ : Algebra (MvPolynomial (Fin S.card) K) RΛ := cΛ.toRingHom.toAlgebra
      Algebra.Etale (MvPolynomial (Fin S.card) K) RΛ := by
    let A := MvPolynomial (Fin c.n) K
    let A' := MvPolynomial (Fin S.card) K
    let _ : Algebra A R := c.coord.toAlgebra
    let _ : Algebra A A' := proj.toRingHom.toAlgebra
    let _ : Algebra A' RΛ := cΛ.toRingHom.toAlgebra
    let _ : Algebra A RΛ := (π.toRingHom.comp c.coord).toAlgebra
    have htower : IsScalarTower A A' RΛ :=
      IsScalarTower.of_algebraMap_eq fun p ↦ (hcΛ_proj p).symm
    have _ : Algebra.Etale A R := c.etale
    have _ : Algebra.Etale A' (A' ⊗[A] R) := inferInstance
    let πA : R →ₐ[A] RΛ :=
      { π.toRingHom with commutes' := fun _ ↦ rfl }
    let toFunAlg : A' ⊗[A] R →ₐ[A'] RΛ :=
      @Algebra.TensorProduct.lift A A' A' R RΛ _ _ _ _ _ _ _ _ _ _ _ _ htower
        (Algebra.ofId A' RΛ) πA (fun _ _ ↦ mul_comm _ _)
    have htoFunAlg_tmul : ∀ (a' : A') (r : R), toFunAlg (a' ⊗ₜ[A] r) = cΛ a' * π r :=
      fun a' r ↦ by
        simp [toFunAlg, πA]
        rfl
    let invRing : R →+* A' ⊗[A] R := Algebra.TensorProduct.includeRight.toRingHom
    have hIΛ_le : IΛ ≤ RingHom.ker invRing := by
      rw [Ideal.map_le_iff_le_comap]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      change (1 : A') ⊗ₜ[A] (c.coord (MvPolynomial.X (Fin.castLE c.le i))) = 0
      have hmul : c.coord (MvPolynomial.X (Fin.castLE c.le i)) =
          (MvPolynomial.X (Fin.castLE c.le i) : A) • (1 : R) := by
        rw [Algebra.smul_def, mul_one]
        rfl
      rw [hmul, ← TensorProduct.smul_tmul]
      have hnotS : Fin.castLE c.le i ∉ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not]
        exact ⟨i, hi, rfl⟩
      have hsmul0 : (MvPolynomial.X (Fin.castLE c.le i) : A) • (1 : A') = 0 := by
        change proj (MvPolynomial.X (Fin.castLE c.le i)) * 1 = 0
        rw [hproj_X, dite_eq_right hnotS, zero_mul]
      rw [hsmul0, TensorProduct.zero_tmul]
    let invFunRing : RΛ →+* A' ⊗[A] R := Ideal.Quotient.lift IΛ invRing hIΛ_le
    have hleft : Function.LeftInverse invFunRing toFunAlg := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a' r =>
        rw [htoFunAlg_tmul, map_mul]
        have ha' : invFunRing (cΛ a') = a' ⊗ₜ[A] (1 : R) := by
          change (1 : A') ⊗ₜ[A] (c.coord (incl a')) = a' ⊗ₜ[A] (1 : R)
          have hmul : c.coord (incl a') = (incl a') • (1 : R) := by
            rw [Algebra.smul_def, mul_one]
            rfl
          rw [hmul, ← TensorProduct.smul_tmul]
          change (proj (incl a') * 1) ⊗ₜ[A] (1 : R) = a' ⊗ₜ[A] (1 : R)
          rw [hproj_incl, mul_one]
        have hr : invFunRing (π r) = (1 : A') ⊗ₜ[A] r := rfl
        rw [ha', hr, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add x y hx hy => simp [hx, hy]
    have hright : Function.RightInverse invFunRing toFunAlg := by
      intro z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      change toFunAlg ((1 : A') ⊗ₜ[A] r) = Ideal.Quotient.mk IΛ r
      rw [htoFunAlg_tmul, map_one, one_mul]
      rfl
    let eR : (A' ⊗[A] R) ≃ₐ[A'] RΛ :=
      AlgEquiv.ofBijective toFunAlg ⟨hleft.injective, hright.surjective⟩
    exact Algebra.Etale.of_equiv eR
  -- Apply affine Bertini smoothness on `RΛ`.
  let qΛ : Fin M → RΛ := fun j ↦ π (q j)
  have hqΛ : Ideal.span (Set.range qΛ) = ⊤ := by
    have hrange : Set.range qΛ = π '' Set.range q := Set.range_comp π q
    rw [hrange, ← Ideal.map_span, hq, Ideal.map_top]
  obtain ⟨G, hG_ne, hG⟩ := exists_nonzero_poly_smooth_hypersurface_of_etale cΛ hetΛ qΛ hqΛ
  -- Compatibility between `etalePartialDeriv cΛ hetΛ m` and `chartPartialDeriv c (e m).1`.
  have hderiv_compat : ∀ (m : Fin S.card) (r : R),
      etalePartialDeriv cΛ hetΛ m (π r) = π (chartPartialDeriv c (e m).1 r) := by
    intro m
    let _ : Module R RΛ := Module.compHom RΛ π.toRingHom
    have _ : IsScalarTower K R RΛ :=
      { smul_assoc := fun a r x ↦ by
          change π (a • r) * x = a • (π r * x)
          rw [map_smul, smul_mul_assoc] }
    let D₁ : Derivation K R RΛ :=
      { toFun := fun r ↦ etalePartialDeriv cΛ hetΛ m (π r)
        map_add' := fun a b ↦ by simp
        map_smul' := fun a b ↦ by simp
        map_one_eq_zero' := by simp
        leibniz' := fun a b ↦ by
          change etalePartialDeriv cΛ hetΛ m (π (a * b)) =
            π a * etalePartialDeriv cΛ hetΛ m (π b) +
            π b * etalePartialDeriv cΛ hetΛ m (π a)
          rw [map_mul, Derivation.leibniz]
          simp [smul_eq_mul] }
    let D₂ : Derivation K R RΛ :=
      { toFun := fun r ↦ π (chartPartialDeriv c (e m).1 r)
        map_add' := fun a b ↦ by simp
        map_smul' := fun a b ↦ by simp
        map_one_eq_zero' := by simp
        leibniz' := fun a b ↦ by
          change π (chartPartialDeriv c (e m).1 (a * b)) =
            π a * π (chartPartialDeriv c (e m).1 b) +
            π b * π (chartPartialDeriv c (e m).1 a)
          rw [Derivation.leibniz, map_add]
          simp [smul_eq_mul, map_mul] }
    have heq : D₁ = D₂ := derivation_eq_of_apply_X cAlg c.etale fun j ↦ by
      change etalePartialDeriv cΛ hetΛ m (π (cAlg (MvPolynomial.X j))) =
        π (chartPartialDeriv c (e m).1 (c.coord (MvPolynomial.X j)))
      rw [← hcΛ_proj, chartPartialDeriv_apply_X]
      by_cases hj : j ∈ S
      · rw [hproj_X, dite_eq_left hj, etalePartialDeriv_apply_X]
        by_cases hjm : j = (e m).1
        · have hm' : e.symm ⟨j, hj⟩ = m := by
            apply e.injective
            apply Subtype.ext
            simp [hjm]
          simp [hjm]
        · have hm' : e.symm ⟨j, hj⟩ ≠ m := fun h ↦ hjm (by
            have := congrArg (fun x ↦ (e x).1) h
            simpa using this)
          simp [hjm, hm']
      · have hjm : j ≠ (e m).1 := fun h ↦ hj (h ▸ (e m).2)
        rw [hproj_X, dite_eq_right hj, map_zero, map_zero, ite_eq_right hjm, map_zero]
    intro r
    exact congrArg (fun d : Derivation K R RΛ ↦ d r) heq
  refine ⟨G, hG_ne, fun t ht ↦ ?_⟩
  dsimp only
  intro P hP hqt hΛP
  have hIΛ_le_P : IΛ ≤ P := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    exact hΛP i hi
  let Pbar : Ideal RΛ := P.map π.toRingHom
  have hPbar_comap : Pbar.comap π.toRingHom = P := by
    have hker : Ideal.comap π.toRingHom ⊥ = IΛ := Ideal.mk_ker
    rw [Ideal.comap_map_of_surjective π.toRingHom Ideal.Quotient.mk_surjective P, hker]
    exact sup_eq_left.mpr hIΛ_le_P
  have hPbar_ne_top : Pbar ≠ ⊤ := by
    intro htop
    have : (⊤ : Ideal R) = P := by
      rw [← hPbar_comap, htop, Ideal.comap_top]
    exact hP.ne_top this.symm
  have hqt_map : (∑ j : Fin M, t j • qΛ j) = π (∑ j : Fin M, t j • q j) := by
    simp [qΛ, map_sum, map_smul]
  have hspan_top := hG t ht
  rw [hqt_map] at hspan_top
  have hnot_le : ¬ Ideal.span (insert (π (∑ j : Fin M, t j • q j))
      (Set.range (fun m : Fin S.card ↦
        etalePartialDeriv cΛ hetΛ m (π (∑ j : Fin M, t j • q j))))) ≤ Pbar := by
    rw [hspan_top, top_le_iff]
    exact hPbar_ne_top
  rw [Ideal.span_le] at hnot_le
  obtain ⟨y, hy_mem, hy_not⟩ := Set.not_subset.mp hnot_le
  rcases Set.mem_insert_iff.mp hy_mem with rfl | ⟨m, rfl⟩
  · exact absurd (Ideal.mem_map_of_mem π.toRingHom hqt) hy_not
  · refine ⟨(e m).1, ?_, ?_⟩
    · have hmS := (e m).2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmS
      exact hmS
    · intro hmem
      apply hy_not
      dsimp only
      rw [hderiv_compat]
      exact Ideal.mem_map_of_mem π.toRingHom hmem

/-- **Characteristic-zero affine Bertini transversality on an algebraic normal crossings chart**:
given an algebraic normal crossings chart `c : TauCeti.SmoothPair.AlgebraicChart K σ I` over a
characteristic-zero field `K` and elements `q : Fin M → R` generating the unit ideal of `R`, there
exists a nonzero polynomial `G : MvPolynomial (Fin M) K` such that whenever
`MvPolynomial.eval t G ≠ 0`, the linear combination `q_t = ∑ j, t j • q j` meets every boundary
stratum transversely at every prime ideal `P` containing `q_t`. -/
theorem exists_nonzero_poly_snc_transverse_of_algebraicChart
    {K R : Type u} [Field K] [CharZero K] [CommRing R] {σ : K →+* R} {I : Ideal R}
    (c : TauCeti.SmoothPair.AlgebraicChart K σ I) {M : ℕ} (q : Fin M → R)
    (hq : Ideal.span (Set.range q) = ⊤) :
    let _ : Algebra K R := σ.toAlgebra
    ∃ G : MvPolynomial (Fin M) K, G ≠ 0 ∧
      ∀ t : Fin M → K, MvPolynomial.eval t G ≠ 0 →
        let q_t : R := ∑ j : Fin M, t j • q j
        ∀ (P : Ideal R) [P.IsPrime], q_t ∈ P →
          ∃ k : Fin c.n,
            (∀ i : Fin c.r, c.coord (MvPolynomial.X (Fin.castLE c.le i)) ∈ P →
              Fin.castLE c.le i ≠ k) ∧
            chartPartialDeriv c k q_t ∉ P := by
  classical
  let _ : Algebra K R := σ.toAlgebra
  have hstratum : ∀ Λ : Finset (Fin c.r),
      ∃ G : MvPolynomial (Fin M) K, G ≠ 0 ∧
        ∀ t : Fin M → K, MvPolynomial.eval t G ≠ 0 →
          let q_t : R := ∑ j : Fin M, t j • q j
          ∀ (P : Ideal R) [P.IsPrime], q_t ∈ P →
            (∀ i ∈ Λ, c.coord (MvPolynomial.X (Fin.castLE c.le i)) ∈ P) →
            ∃ k : Fin c.n, (∀ i ∈ Λ, Fin.castLE c.le i ≠ k) ∧
              chartPartialDeriv c k q_t ∉ P :=
    fun Λ ↦ exists_nonzero_poly_snc_stratum c q hq Λ
  choose Gfam hGfam_ne hGfam using hstratum
  refine ⟨∏ Λ : Finset (Fin c.r), Gfam Λ, Finset.prod_ne_zero_iff.mpr fun Λ _ ↦ hGfam_ne Λ, ?_⟩
  intro t ht
  dsimp only
  intro P hP hqt
  let Λ : Finset (Fin c.r) :=
    Finset.univ.filter fun i : Fin c.r ↦ c.coord (MvPolynomial.X (Fin.castLE c.le i)) ∈ P
  have htΛ : MvPolynomial.eval t (Gfam Λ) ≠ 0 := by
    rw [map_prod] at ht
    exact Finset.prod_ne_zero_iff.mp ht Λ (Finset.mem_univ Λ)
  have hΛP : ∀ i ∈ Λ, c.coord (MvPolynomial.X (Fin.castLE c.le i)) ∈ P := fun i hi ↦
    (Finset.mem_filter.mp hi).2
  obtain ⟨k, hk_ne, hk_deriv⟩ := hGfam Λ t htΛ P hqt hΛP
  exact ⟨k, fun i hi ↦ hk_ne i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩), hk_deriv⟩

end AlgebraicChartTransversality

/-! ### 4. Concrete Non-Vacuity Witnesses on `ℚ[X₀, X₁]` -/

section Examples

example :
    ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧
      ∀ t : Fin 2 → ℚ, MvPolynomial.eval t G ≠ 0 →
        let q : Fin 2 → MvPolynomial (Fin 2) ℚ := ![1, MvPolynomial.X 0]
        let q_t : MvPolynomial (Fin 2) ℚ := ∑ j : Fin 2, t j • q j
        Ideal.span (insert q_t (Set.range (fun k : Fin 2 ↦
          etalePartialDeriv (AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ))
            (by
              have h : (AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ)).toRingHom.Etale :=
                RingHom.etale_algebraMap.mpr inferInstance
              let _ : Algebra (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
                (AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ)).toRingHom.toAlgebra
              exact RingHom.etale_algebraMap.mp h)
            k q_t))) = ⊤ := by
  let q : Fin 2 → MvPolynomial (Fin 2) ℚ := ![1, MvPolynomial.X 0]
  have hq : Ideal.span (Set.range q) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, rfl⟩) isUnit_one
  exact exists_nonzero_poly_smooth_hypersurface_of_etale
    (AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ))
    (by
      have h : (AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ)).toRingHom.Etale :=
        RingHom.etale_algebraMap.mpr inferInstance
      let _ : Algebra (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
        (AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ)).toRingHom.toAlgebra
      exact RingHom.etale_algebraMap.mp h)
    q hq

example :
    let R := MvPolynomial (Fin 2) ℚ
    let I : Ideal R := Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1}
    let c : TauCeti.SmoothPair.AlgebraicChart ℚ (MvPolynomial.C : ℚ →+* R) I :=
      { n := 2
        r := 2
        le := le_refl 2
        coord := RingHom.id R
        coord_comp_C := rfl
        etale := RingHom.etale_algebraMap.mpr (inferInstance : Algebra.Etale R R)
        ideal_eq := by simp [I, Fin.prod_univ_two]; rfl }
    let q : Fin 2 → R := ![1, MvPolynomial.X 0]
    ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧
      ∀ t : Fin 2 → ℚ, MvPolynomial.eval t G ≠ 0 →
        let _ : Algebra ℚ R := (MvPolynomial.C : ℚ →+* R).toAlgebra
        let q_t : R := ∑ j : Fin 2, t j • q j
        ∀ (P : Ideal R) [P.IsPrime], q_t ∈ P →
          ∃ k : Fin c.n,
            (∀ i : Fin c.r, c.coord (MvPolynomial.X (Fin.castLE c.le i)) ∈ P →
              Fin.castLE c.le i ≠ k) ∧
            chartPartialDeriv c k q_t ∉ P := by
  intro R I c q
  have hq : Ideal.span (Set.range q) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, rfl⟩) isUnit_one
  exact exists_nonzero_poly_snc_transverse_of_algebraicChart c q hq

end Examples

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities
