/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.DiscreteConvolution
public import PaperLib.Analysis.Fourier.WienerAlgebra
public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann

import PaperLib.Analysis.VonNeumannAlgebra.FactorType

/-!
# Kaplansky Idempotent Orthogonalization and Direct Finiteness of Group Convolution Algebras

This module develops Kaplansky's orthogonalization of idempotents in arbitrary unital
$C^*$-algebras, deduces Dedekind finiteness (`IsDedekindFiniteMonoid`) and stable ring finiteness
(`IsStablyFiniteRing`) for every unital $C^*$-algebra admitting a faithful tracial state (or a
tracial strictly-positive-faithful linear functional), and applies this to discrete group von
Neumann algebras $L(G)$ and discrete $\ell^1(G)$ group convolution Banach algebras
(`MonoidLpOneAlgebra ℂ G` and `AddLpOneAlgebra G`).

For any idempotent $e$ in a unital $C^*$-algebra $A$, the Kaplansky element
$z = 1 + (e - e^*)^*(e - e^*)$ is strictly positive, invertible, and commutes with both $e$ and
$e^*$. The resulting Kaplansky projection $p = e e^* z^{-1}$ is the unique $*$-projection in $A$
satisfying $p e = e$ and $e p = p$. Applying this construction to the matrix $C^*$-algebra
$\mathrm{M}_n(A)$ (`CStarMatrix (Fin n) (Fin n) A`) paired with the unnormalized matrix trace sum
yields `IsStablyFiniteRing A` and `IsDedekindFiniteMonoid A`.

For every discrete group $G$, the canonical faithful tracial state $\tau_G$ on $L(G)$ makes $L(G)$
stably finite. Integrating the left regular representation $\lambda_g \in L(G)$ yields a
contractive injective unital $\mathbb{C}$-algebra homomorphism
$\lambda : \ell^1(G) \to L(G)$ recovering $\tau_G(\lambda(a)) = a(1)$, establishing stable and
Dedekind finiteness of `MonoidLpOneAlgebra ℂ G` and (via an explicit isometric unital algebra
equivalence) `AddLpOneAlgebra G`. Sharpness counterexamples on $\mathcal{B}(\ell^2(\mathbb{N}))$
and $\ell^1(\mathrm{End}(\mathbb{N}))$ show that neither the faithful tracial state nor the group
inversion hypothesis can be dropped.

## Main declarations

* `CStarAlgebra.isUnit_one_add_star_mul_self`, `CStarAlgebra.kaplanskyElt`,
  `CStarAlgebra.kaplanskyElt_def`, `CStarAlgebra.isSelfAdjoint_kaplanskyElt`,
  `CStarAlgebra.one_le_kaplanskyElt`, `CStarAlgebra.isUnit_kaplanskyElt`,
  `CStarAlgebra.mul_kaplanskyElt`, `CStarAlgebra.kaplanskyElt_mul`,
  `CStarAlgebra.commute_kaplanskyElt`, `CStarAlgebra.commute_star_kaplanskyElt`:
  Kaplansky's invertible element $z = 1 + (e - e^*)^*(e - e^*)$ and its commutation identities.
* `CStarAlgebra.kaplanskyProj`, `CStarAlgebra.kaplanskyProj_def`,
  `CStarAlgebra.kaplanskyProj_eq_mul_unit_inv`, `CStarAlgebra.isSelfAdjoint_kaplanskyProj`,
  `CStarAlgebra.isIdempotentElem_kaplanskyProj`, `CStarAlgebra.isStarProjection_kaplanskyProj`,
  `CStarAlgebra.kaplanskyProj_mul_self`, `CStarAlgebra.self_mul_kaplanskyProj`,
  `CStarAlgebra.kaplanskyProj_eq_self`, `CStarAlgebra.existsUnique_isStarProjection_mul_eq_self`:
  Kaplansky's orthogonalization of an idempotent to a range-equivalent $*$-projection.
* `CStarAlgebra.isStablyFiniteRing_of_tracial_faithful`,
  `PositiveLinearMap.IsTracialState.isStablyFiniteRing_of_isFaithful`,
  `PositiveLinearMap.IsTracialState.isDedekindFiniteMonoid_of_isFaithful`:
  stable and Dedekind ring finiteness of unital $C^*$-algebras with a faithful tracial state.
* `VonNeumannAlgebra.instIsStablyFiniteRingGroupVonNeumannAlgebra`,
  `VonNeumannAlgebra.instIsDedekindFiniteMonoidGroupVonNeumannAlgebra`:
  stable and Dedekind finiteness of discrete group von Neumann algebras $L(G)$.
* `DiscreteConvolution.MonoidLpOneAlgebra.summable_smul_leftRegularElem`,
  `DiscreteConvolution.MonoidLpOneAlgebra.toGroupVonNeumannCLM`,
  `DiscreteConvolution.MonoidLpOneAlgebra.toGroupVonNeumann`,
  `DiscreteConvolution.MonoidLpOneAlgebra.toGroupVonNeumann_def`,
  `DiscreteConvolution.MonoidLpOneAlgebra.toGroupVonNeumann_single`,
  `DiscreteConvolution.MonoidLpOneAlgebra.norm_toGroupVonNeumann_le`,
  `DiscreteConvolution.MonoidLpOneAlgebra.inner_groupDelta_toGroupVonNeumann`,
  `DiscreteConvolution.MonoidLpOneAlgebra.toGroupVonNeumann_injective`,
  `DiscreteConvolution.MonoidLpOneAlgebra.groupTrace_toGroupVonNeumann`,
  `DiscreteConvolution.MonoidLpOneAlgebra.instIsStablyFiniteRing`,
  `DiscreteConvolution.MonoidLpOneAlgebra.instIsDedekindFiniteMonoid`:
  left regular representation $\ell^1(G) \hookrightarrow L(G)$ and stable/Dedekind finiteness of
  `MonoidLpOneAlgebra ℂ G`.
* `DiscreteConvolution.AddLpOneAlgebra.toMultiplicativeLinearIsometryEquiv`,
  `DiscreteConvolution.AddLpOneAlgebra.toMultiplicativeAlgEquiv`,
  `DiscreteConvolution.AddLpOneAlgebra.instIsStablyFiniteRing`,
  `DiscreteConvolution.AddLpOneAlgebra.instIsDedekindFiniteMonoid`:
  isometric unital algebra equivalence with `MonoidLpOneAlgebra ℂ (Multiplicative G)` and
  stable/Dedekind finiteness of `AddLpOneAlgebra G`.
* `DiscreteConvolution.MonoidLpOneAlgebra.witness_freeGroup_fin_two_stablyFinite`,
  `ContinuousLinearMap.not_isDedekindFiniteMonoid_lp_two_nat`,
  `ContinuousLinearMap.not_isStablyFiniteRing_lp_two_nat`,
  `DiscreteConvolution.MonoidLpOneAlgebra.not_isDedekindFiniteMonoid_end_nat`,
  `DiscreteConvolution.MonoidLpOneAlgebra.not_isStablyFiniteRing_end_nat`:
  non-vacuity and hypothesis-sharpness witnesses.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix

/-! ### Section 1: Kaplansky Idempotent Orthogonalization in Unital $C^*$-Algebras -/

namespace CStarAlgebra

section Algebraic

variable {A : Type*}

/-- The Kaplansky element $z(e) \coloneqq 1 + (e - e^*)^*(e - e^*)$ associated to an element `e`
of a unital $*$-ring. -/
def kaplanskyElt [Ring A] [Star A] (e : A) : A :=
  1 + star (e - star e) * (e - star e)

/-- Definitional unfolding of `CStarAlgebra.kaplanskyElt`. -/
theorem kaplanskyElt_def [Ring A] [Star A] (e : A) :
    kaplanskyElt e = 1 + star (e - star e) * (e - star e) := rfl

/-- The Kaplansky element of any self-adjoint element is `1`. -/
theorem kaplanskyElt_eq_one_of_isSelfAdjoint [Ring A] [StarRing A] {e : A}
    (he : IsSelfAdjoint e) : kaplanskyElt e = 1 := by
  rw [kaplanskyElt_def, he.star_eq, sub_self, mul_zero, add_zero]

@[simp] theorem kaplanskyElt_zero [Ring A] [StarRing A] : kaplanskyElt (0 : A) = 1 :=
  kaplanskyElt_eq_one_of_isSelfAdjoint (.zero A)

@[simp] theorem kaplanskyElt_one [Ring A] [StarRing A] : kaplanskyElt (1 : A) = 1 :=
  kaplanskyElt_eq_one_of_isSelfAdjoint (.one A)

/-- The Kaplansky element $1 + (e - e^*)^*(e - e^*)$ is always self-adjoint. -/
theorem isSelfAdjoint_kaplanskyElt [Ring A] [StarRing A] (e : A) :
    IsSelfAdjoint (kaplanskyElt e) := by
  rw [kaplanskyElt_def]
  exact (IsSelfAdjoint.one A).add (IsSelfAdjoint.star_mul_self (e - star e))

/-- In any star-ordered ring, $1 \le 1 + (e - e^*)^*(e - e^*)$. -/
theorem one_le_kaplanskyElt [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A] (e : A) :
    1 ≤ kaplanskyElt e := by
  rw [kaplanskyElt_def]
  exact le_add_of_nonneg_right (star_mul_self_nonneg (e - star e))

/-- For any idempotent `e`, multiplying `e` on the right by `kaplanskyElt e` equals
`e * star e * e`. -/
theorem mul_kaplanskyElt [Ring A] [StarRing A] {e : A} (he : IsIdempotentElem e) :
    e * kaplanskyElt e = e * star e * e := by
  have he2 : e * e = e := he.eq
  have hs2 : star e * star e = star e := he.star.eq
  have he3 : (e * e) * e = e := by rw [he2, he2]
  rw [kaplanskyElt_def, star_sub, star_star]
  calc e * (1 + (star e - e) * (e - star e))
      = e + e * star e * e - e * (star e * star e) - (e * e) * e + (e * e) * star e := by
        noncomm_ring
    _ = e + e * star e * e - e * star e - e + e * star e := by rw [hs2, he3, he2]
    _ = e * star e * e := by noncomm_ring

/-- For any idempotent `e`, multiplying `e` on the left by `kaplanskyElt e` equals
`e * star e * e`. -/
theorem kaplanskyElt_mul [Ring A] [StarRing A] {e : A} (he : IsIdempotentElem e) :
    kaplanskyElt e * e = e * star e * e := by
  have he2 : e * e = e := he.eq
  have hs2 : star e * star e = star e := he.star.eq
  have he3 : e * (e * e) = e := by rw [he2, he2]
  rw [kaplanskyElt_def, star_sub, star_star]
  calc (1 + (star e - e) * (e - star e)) * e
      = e + star e * (e * e) - (star e * star e) * e - e * (e * e) + e * star e * e := by
        noncomm_ring
    _ = e + star e * e - star e * e - e + e * star e * e := by rw [hs2, he3, he2]
    _ = e * star e * e := by noncomm_ring

/-- Every idempotent `e` commutes with its Kaplansky element `kaplanskyElt e`. -/
theorem commute_kaplanskyElt [Ring A] [StarRing A] {e : A} (he : IsIdempotentElem e) :
    Commute e (kaplanskyElt e) :=
  (mul_kaplanskyElt he).trans (kaplanskyElt_mul he).symm

/-- The adjoint `star e` of an idempotent `e` commutes with `kaplanskyElt e`. -/
theorem commute_star_kaplanskyElt [Ring A] [StarRing A] {e : A} (he : IsIdempotentElem e) :
    Commute (star e) (kaplanskyElt e) := by
  rw [commute_iff_eq]
  calc star e * kaplanskyElt e
      = star e * star (kaplanskyElt e) := by rw [(isSelfAdjoint_kaplanskyElt e).star_eq]
    _ = star (kaplanskyElt e * e) := (star_mul _ _).symm
    _ = star (e * kaplanskyElt e) := by rw [(commute_kaplanskyElt he).eq]
    _ = star (kaplanskyElt e) * star e := star_mul _ _
    _ = kaplanskyElt e * star e := by rw [(isSelfAdjoint_kaplanskyElt e).star_eq]

end Algebraic

section CStar

variable {A : Type*} [CStarAlgebra A]

/-- In any unital $C^*$-algebra, every element of the form $1 + x^* x$ is invertible. -/
theorem isUnit_one_add_star_mul_self (x : A) : IsUnit (1 + star x * x) := by
  by_contra h
  have hneg : ¬ IsUnit (-(1 + star x * x)) := fun hu ↦ h (by simpa [neg_neg] using hu.neg)
  have hmem : (-1 : ℝ) ∈ spectrum ℝ (star x * x) := by
    rw [spectrum.mem_iff, map_neg, map_one, ← neg_add']
    exact hneg
  have hnonneg : (0 : ℝ) ≤ -1 := spectrum_star_mul_self_nonneg (-1) hmem
  linarith

/-- In any unital $C^*$-algebra, `kaplanskyElt e = 1 + (e - e^*)^*(e - e^*)` is invertible. -/
theorem isUnit_kaplanskyElt (e : A) : IsUnit (kaplanskyElt e) :=
  isUnit_one_add_star_mul_self (e - star e)

/-- Kaplansky's orthogonalization $p(e) \coloneqq e e^* (1 + (e - e^*)^*(e - e^*))^{-1}$ of an
element `e` in a unital $C^*$-algebra. When `e` is idempotent, `kaplanskyProj e` is the unique
$*$-projection with the same range as `e` (`p e = e` and `e p = p`). -/
def kaplanskyProj (e : A) : A :=
  e * star e * Ring.inverse (kaplanskyElt e)

/-- Definitional unfolding of `CStarAlgebra.kaplanskyProj`. -/
theorem kaplanskyProj_def (e : A) :
    kaplanskyProj e = e * star e * Ring.inverse (kaplanskyElt e) := rfl

/-- Equivalent expression of `kaplanskyProj e` via the unit inverse of `isUnit_kaplanskyElt e`. -/
theorem kaplanskyProj_eq_mul_unit_inv (e : A) :
    kaplanskyProj e = e * star e * ↑(isUnit_kaplanskyElt e).unit⁻¹ := by
  rw [kaplanskyProj_def, ← Ring.inverse_unit (isUnit_kaplanskyElt e).unit, IsUnit.unit_spec]

private lemma isSelfAdjoint_ringInverse_kaplanskyElt (e : A) :
    IsSelfAdjoint (Ring.inverse (kaplanskyElt e)) := by
  have hu := isUnit_kaplanskyElt e
  have hstar : star (Ring.inverse (kaplanskyElt e)) * kaplanskyElt e = 1 := by
    calc star (Ring.inverse (kaplanskyElt e)) * kaplanskyElt e
        = star (Ring.inverse (kaplanskyElt e)) * star (kaplanskyElt e) := by
          rw [(isSelfAdjoint_kaplanskyElt e).star_eq]
      _ = star (kaplanskyElt e * Ring.inverse (kaplanskyElt e)) := (star_mul _ _).symm
      _ = star (1 : A) := by rw [Ring.mul_inverse_cancel _ hu]
      _ = 1 := star_one A
  exact hu.mul_right_cancel (hstar.trans (Ring.inverse_mul_cancel _ hu).symm)

private lemma commute_ringInverse_kaplanskyElt {e : A} (he : IsIdempotentElem e) :
    Commute e (Ring.inverse (kaplanskyElt e)) := by
  have hu := isUnit_kaplanskyElt e
  rw [commute_iff_eq]
  calc e * Ring.inverse (kaplanskyElt e)
      = Ring.inverse (kaplanskyElt e) * (kaplanskyElt e * e) * Ring.inverse (kaplanskyElt e) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    _ = Ring.inverse (kaplanskyElt e) * (e * kaplanskyElt e) * Ring.inverse (kaplanskyElt e) := by
        rw [(commute_kaplanskyElt he).eq]
    _ = Ring.inverse (kaplanskyElt e) * e * (kaplanskyElt e * Ring.inverse (kaplanskyElt e)) := by
        simp only [mul_assoc]
    _ = Ring.inverse (kaplanskyElt e) * e := by rw [Ring.mul_inverse_cancel _ hu, mul_one]

private lemma commute_star_ringInverse_kaplanskyElt {e : A} (he : IsIdempotentElem e) :
    Commute (star e) (Ring.inverse (kaplanskyElt e)) := by
  rw [commute_iff_eq]
  calc star e * Ring.inverse (kaplanskyElt e)
      = star e * star (Ring.inverse (kaplanskyElt e)) := by
        rw [(isSelfAdjoint_ringInverse_kaplanskyElt e).star_eq]
    _ = star (Ring.inverse (kaplanskyElt e) * e) := (star_mul _ _).symm
    _ = star (e * Ring.inverse (kaplanskyElt e)) := by
        rw [(commute_ringInverse_kaplanskyElt he).eq]
    _ = star (Ring.inverse (kaplanskyElt e)) * star e := star_mul _ _
    _ = Ring.inverse (kaplanskyElt e) * star e := by
        rw [(isSelfAdjoint_ringInverse_kaplanskyElt e).star_eq]

/-- For every idempotent `e` in a unital $C^*$-algebra, `kaplanskyProj e` is self-adjoint. -/
theorem isSelfAdjoint_kaplanskyProj {e : A} (he : IsIdempotentElem e) :
    IsSelfAdjoint (kaplanskyProj e) := by
  have hcomm : Commute (e * star e) (Ring.inverse (kaplanskyElt e)) :=
    (commute_ringInverse_kaplanskyElt he).mul_left (commute_star_ringInverse_kaplanskyElt he)
  rw [kaplanskyProj_def, IsSelfAdjoint, star_mul,
    (isSelfAdjoint_ringInverse_kaplanskyElt e).star_eq, star_mul, star_star, ← hcomm.eq]

/-- For every idempotent `e` in a unital $C^*$-algebra, `kaplanskyProj e * e = e`. -/
theorem kaplanskyProj_mul_self {e : A} (he : IsIdempotentElem e) :
    kaplanskyProj e * e = e := by
  rw [kaplanskyProj_def, mul_assoc, ← (commute_ringInverse_kaplanskyElt he).eq, ← mul_assoc,
    ← mul_kaplanskyElt he, mul_assoc, Ring.mul_inverse_cancel _ (isUnit_kaplanskyElt e), mul_one]

/-- For every idempotent `e` in a unital $C^*$-algebra, `e * kaplanskyProj e = kaplanskyProj e`. -/
theorem self_mul_kaplanskyProj {e : A} (he : IsIdempotentElem e) :
    e * kaplanskyProj e = kaplanskyProj e := by
  rw [kaplanskyProj_def, ← mul_assoc, ← mul_assoc, he.eq]

/-- For every idempotent `e` in a unital $C^*$-algebra, `kaplanskyProj e` is idempotent. -/
theorem isIdempotentElem_kaplanskyProj {e : A} (he : IsIdempotentElem e) :
    IsIdempotentElem (kaplanskyProj e) := by
  rw [IsIdempotentElem, kaplanskyProj_def]
  calc (e * star e * Ring.inverse (kaplanskyElt e)) *
        (e * star e * Ring.inverse (kaplanskyElt e))
      = (kaplanskyProj e * e) * star e * Ring.inverse (kaplanskyElt e) := by
        simp only [kaplanskyProj_def, mul_assoc]
    _ = e * star e * Ring.inverse (kaplanskyElt e) := by rw [kaplanskyProj_mul_self he]

/-- **Kaplansky's Idempotent Orthogonalization Theorem.** For every idempotent `e` in a unital
$C^*$-algebra, `kaplanskyProj e` is a $*$-projection satisfying `kaplanskyProj e * e = e` and
`e * kaplanskyProj e = kaplanskyProj e`. -/
theorem isStarProjection_kaplanskyProj {e : A} (he : IsIdempotentElem e) :
    IsStarProjection (kaplanskyProj e) :=
  ⟨isIdempotentElem_kaplanskyProj he, isSelfAdjoint_kaplanskyProj he⟩

/-- On an existing $*$-projection `p`, Kaplansky orthogonalization acts as the identity. -/
theorem kaplanskyProj_eq_self {p : A} (hp : IsStarProjection p) : kaplanskyProj p = p := by
  rw [kaplanskyProj_def, kaplanskyElt_eq_one_of_isSelfAdjoint hp.isSelfAdjoint, Ring.inverse_one,
    mul_one, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]

@[simp] theorem kaplanskyProj_zero : kaplanskyProj (0 : A) = 0 :=
  kaplanskyProj_eq_self (.zero A)

@[simp] theorem kaplanskyProj_one : kaplanskyProj (1 : A) = 1 :=
  kaplanskyProj_eq_self (.one A)

/-- For every idempotent `e` in a unital $C^*$-algebra, `kaplanskyProj e` is the unique
$*$-projection `p` with the same range as `e` (`p * e = e ∧ e * p = p`). -/
theorem existsUnique_isStarProjection_mul_eq_self {e : A} (he : IsIdempotentElem e) :
    ∃! p : A, IsStarProjection p ∧ p * e = e ∧ e * p = p := by
  refine ⟨kaplanskyProj e,
    ⟨isStarProjection_kaplanskyProj he, kaplanskyProj_mul_self he, self_mul_kaplanskyProj he⟩,
    fun q ⟨hq, hqe, heq⟩ ↦ ?_⟩
  have h1 : kaplanskyProj e * q = q := by
    calc kaplanskyProj e * q = kaplanskyProj e * (e * q) := by rw [heq]
      _ = (kaplanskyProj e * e) * q := by rw [mul_assoc]
      _ = e * q := by rw [kaplanskyProj_mul_self he]
      _ = q := heq
  have h2 : q * kaplanskyProj e = kaplanskyProj e := by
    calc q * kaplanskyProj e = q * (e * kaplanskyProj e) := by rw [self_mul_kaplanskyProj he]
      _ = (q * e) * kaplanskyProj e := by rw [mul_assoc]
      _ = e * kaplanskyProj e := by rw [hqe]
      _ = kaplanskyProj e := self_mul_kaplanskyProj he
  have h3 : q * kaplanskyProj e = q := by
    calc q * kaplanskyProj e
        = star q * star (kaplanskyProj e) := by
          rw [hq.isSelfAdjoint.star_eq, (isSelfAdjoint_kaplanskyProj he).star_eq]
      _ = star (kaplanskyProj e * q) := (star_mul _ _).symm
      _ = star q := by rw [h1]
      _ = q := hq.isSelfAdjoint.star_eq
  exact h3.symm.trans h2

/-! ### Section 2: Direct and Stable Ring Finiteness from Faithful Tracial States -/

private theorem isDedekindFiniteMonoid_cstarMatrix_of_spectral {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (τ : B →ₗ[ℂ] ℂ)
    (htr : ∀ x y : B, τ (x * y) = τ (y * x))
    (hpos : ∀ y : B, 0 ≤ τ (star y * y))
    (hf : ∀ y : B, τ (star y * y) = 0 → y = 0) (n : ℕ) :
    IsDedekindFiniteMonoid (CStarMatrix (Fin n) (Fin n) B) := by
  refine ⟨fun {u v} huv ↦ ?_⟩
  set e : CStarMatrix (Fin n) (Fin n) B := v * u
  have he : IsIdempotentElem e := by
    rw [IsIdempotentElem]
    calc (v * u) * (v * u) = v * (u * v) * u := by simp only [mul_assoc]
      _ = v * u := by rw [huv, mul_one]
  set p : CStarMatrix (Fin n) (Fin n) B := kaplanskyProj e
  have hp : IsStarProjection p := isStarProjection_kaplanskyProj he
  have hpe : p * e = e := kaplanskyProj_mul_self he
  have hep : e * p = p := self_mul_kaplanskyProj he
  have hcomm : ∀ X Y : CStarMatrix (Fin n) (Fin n) B,
      ∑ i : Fin n, τ ((X * Y) i i) = ∑ i : Fin n, τ ((Y * X) i i) := fun X Y ↦ by
    have hmul : ∀ i : Fin n, (X * Y) i i = ∑ j : Fin n, X i j * Y j i := fun _ ↦ rfl
    have hmul' : ∀ i : Fin n, (Y * X) i i = ∑ j : Fin n, Y i j * X j i := fun _ ↦ rfl
    simp_rw [hmul, hmul', map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ htr (X j i) (Y i j)
  have htr_eq : ∑ i : Fin n, τ (p i i) =
      ∑ i : Fin n, τ ((1 : CStarMatrix (Fin n) (Fin n) B) i i) := by
    calc ∑ i : Fin n, τ (p i i)
        = ∑ i : Fin n, τ ((e * p) i i) := by rw [hep]
      _ = ∑ i : Fin n, τ ((p * e) i i) := hcomm e p
      _ = ∑ i : Fin n, τ (e i i) := by rw [hpe]
      _ = ∑ i : Fin n, τ ((v * u) i i) := rfl
      _ = ∑ i : Fin n, τ ((u * v) i i) := hcomm v u
      _ = ∑ i : Fin n, τ ((1 : CStarMatrix (Fin n) (Fin n) B) i i) := by rw [huv]
  set q : CStarMatrix (Fin n) (Fin n) B := 1 - p
  have hq : IsStarProjection q := hp.one_sub
  have htr0 : ∑ i : Fin n, τ (q i i) = 0 := by
    have hsub : ∀ i : Fin n, q i i = (1 : CStarMatrix (Fin n) (Fin n) B) i i - p i i := fun _ ↦ rfl
    simp_rw [hsub, map_sub, Finset.sum_sub_distrib, htr_eq, sub_self]
  have hq_eq : q = star q * q := by
    rw [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq]
  have hsum : ∑ i : Fin n, ∑ k : Fin n, τ (star (q k i) * q k i) = 0 := by
    rw [← htr0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag : q i i = ∑ k : Fin n, star (q k i) * q k i := by
      conv_lhs => rw [hq_eq]
      rfl
    rw [hdiag, map_sum]
  have hsum_re : ∑ i : Fin n, ∑ k : Fin n, (τ (star (q k i) * q k i)).re = 0 := by
    simpa [Complex.re_sum] using congrArg Complex.re hsum
  have hterm : ∀ a b : Fin n, 0 ≤ τ (star (q b a) * q b a) := fun a b ↦ hpos (q b a)
  have hre : ∀ a b : Fin n, 0 ≤ (τ (star (q b a) * q b a)).re := fun a b ↦
    (Complex.nonneg_iff.mp (hterm a b)).1
  have hq0 : q = 0 := by
    ext k i
    have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ hre a b).mp hsum_re i (Finset.mem_univ i)
    have hki_re := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hre i b).mp hi_zero k
      (Finset.mem_univ k)
    exact hf (q k i) (Complex.ext hki_re (Complex.nonneg_iff.mp (hterm i k)).2.symm)
  have hp1 : p = 1 := (sub_eq_zero.mp hq0).symm
  calc v * u = e := rfl
    _ = e * 1 := (mul_one e).symm
    _ = e * p := by rw [hp1]
    _ = p := hep
    _ = 1 := hp1

/-- Every unital $C^*$-algebra admitting a tracial $\mathbb{C}$-linear functional $\tau$ satisfying
$\tau(y^* y) \ge 0$ and $\tau(y^* y) = 0 \implies y = 0$ is stably finite as a ring. -/
theorem isStablyFiniteRing_of_tracial_faithful (τ : A →ₗ[ℂ] ℂ)
    (htr : ∀ x y : A, τ (x * y) = τ (y * x))
    (hpos : ∀ y : A, 0 ≤ τ (star y * y))
    (hf : ∀ y : A, τ (star y * y) = 0 → y = 0) : IsStablyFiniteRing A where
  isDedekindFiniteMonoid n := by
    have hded : @IsDedekindFiniteMonoid (CStarMatrix (Fin n) (Fin n) A) _ :=
      @isDedekindFiniteMonoid_cstarMatrix_of_spectral A _
        (CStarAlgebra.spectralOrder A) (CStarAlgebra.spectralOrderedRing A) τ htr hpos hf n
    exact IsDedekindFiniteMonoid.of_injective
      (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := A)).toRingEquiv.toMonoidHom
      (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := A)).injective

end CStar

end CStarAlgebra

namespace PositiveLinearMap

section TracialFiniteness

/-- **Kaplansky's Stable Finiteness Theorem for Tracial $C^*$-Algebras.** Every unital
$C^*$-algebra admitting a faithful tracial state (for any partial order in which `star y * y` is
nonnegative, in particular any `[StarOrderedRing A]` or concrete operator order) is stably finite
as a ring: every matrix ring $\mathrm{M}_n(A)$ ($n \in \mathbb{N}$) is Dedekind-finite. -/
theorem IsTracialState.isStablyFiniteRing_of_isFaithful {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hf : τ.IsFaithful) : IsStablyFiniteRing A :=
  CStarAlgebra.isStablyFiniteRing_of_tracial_faithful τ.toLinearMap hτ.map_mul_comm
    (fun y ↦ map_nonneg τ (star_mul_self_nonneg y)) (fun y hy ↦ hf y hy)

/-- Every unital $C^*$-algebra admitting a faithful tracial state is a Dedekind-finite monoid. -/
theorem IsTracialState.isDedekindFiniteMonoid_of_isFaithful {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hf : τ.IsFaithful) : IsDedekindFiniteMonoid A := by
  have := hτ.isStablyFiniteRing_of_isFaithful hf
  infer_instance

end TracialFiniteness

end PositiveLinearMap

/-! ### Section 3: Direct and Stable Finiteness of Group von Neumann Algebras $L(G)$ -/

namespace VonNeumannAlgebra

/-- Every discrete group von Neumann algebra $L(G)$ is stably finite as a ring. -/
instance instIsStablyFiniteRingGroupVonNeumannAlgebra (G : Type*) [Group G] :
    IsStablyFiniteRing (groupVonNeumannAlgebra G) :=
  CStarAlgebra.isStablyFiniteRing_of_tracial_faithful
    (groupTrace G).toLinearMap
    (isTracialState_groupTrace G).map_mul_comm
    (fun y ↦ by
      change 0 ≤ groupTrace G (star y * y)
      rw [groupTrace_apply]
      have hinner :
          ⟪groupDelta (1 : G), (star y * y).1 (groupDelta (1 : G))⟫_ℂ =
            ⟪y.1 (groupDelta (1 : G)), y.1 (groupDelta (1 : G))⟫_ℂ := by
        change ⟪groupDelta (1 : G), (star y.1 * y.1) (groupDelta (1 : G))⟫_ℂ = _
        simp [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
      rw [hinner, Complex.nonneg_iff]
      exact ⟨inner_self_nonneg (𝕜 := ℂ), (inner_self_im (𝕜 := ℂ) _).symm⟩)
    (fun y hy ↦ isFaithful_groupTrace G y hy)

/-- Every discrete group von Neumann algebra $L(G)$ is Dedekind-finite. -/
instance instIsDedekindFiniteMonoidGroupVonNeumannAlgebra (G : Type*) [Group G] :
    IsDedekindFiniteMonoid (groupVonNeumannAlgebra G) :=
  inferInstance

end VonNeumannAlgebra

/-! ### Section 4: Left Regular Representation $\ell^1(G) \to L(G)$ and Direct Finiteness -/

namespace DiscreteConvolution

namespace MonoidLpOneAlgebra

section LeftRegular

variable {G : Type*} [Group G]

private lemma norm_leftRegularElem_le_one (g : G) :
    ‖VonNeumannAlgebra.leftRegularElem G g‖ ≤ 1 := by
  change ‖VonNeumannAlgebra.leftRegularCLM G g‖ ≤ 1
  exact (VonNeumannAlgebra.lpReindexEquiv (Equiv.mulLeft g⁻¹)).toLinearIsometry
    |>.norm_toContinuousLinearMap_le

/-- For every `a : MonoidLpOneAlgebra ℂ G`, the series
`∑' g : G, a.ofConv g • VonNeumannAlgebra.leftRegularElem G g` is unconditionally summable in the
group von Neumann algebra $L(G)$. -/
theorem summable_smul_leftRegularElem (a : MonoidLpOneAlgebra ℂ G) :
    Summable fun g : G ↦ a.ofConv g • VonNeumannAlgebra.leftRegularElem G g := by
  refine Summable.of_norm_bounded (summable_norm_ofConv a) fun g ↦ ?_
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (norm_leftRegularElem_le_one g) (norm_nonneg _)).trans_eq
    (mul_one _)

private lemma norm_smul_leftRegularElem_le (a : MonoidLpOneAlgebra ℂ G) (g : G) :
    ‖a.ofConv g • VonNeumannAlgebra.leftRegularElem G g‖ ≤ ‖a.ofConv g‖ := by
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (norm_leftRegularElem_le_one g) (norm_nonneg _)).trans_eq
    (mul_one _)

private lemma summable_norm_smul_leftRegularElem (a : MonoidLpOneAlgebra ℂ G) :
    Summable fun g : G ↦ ‖a.ofConv g • VonNeumannAlgebra.leftRegularElem G g‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_smul_leftRegularElem_le a)
    (summable_norm_ofConv a)

private lemma norm_tsum_smul_leftRegularElem_le (a : MonoidLpOneAlgebra ℂ G) :
    ‖∑' g : G, a.ofConv g • VonNeumannAlgebra.leftRegularElem G g‖ ≤ 1 * ‖a‖ := by
  have hnorm_sum := summable_norm_smul_leftRegularElem a
  rw [one_mul]
  calc ‖∑' g : G, a.ofConv g • VonNeumannAlgebra.leftRegularElem G g‖
      ≤ ∑' g : G, ‖a.ofConv g • VonNeumannAlgebra.leftRegularElem G g‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' g : G, ‖a.ofConv g‖ :=
        Summable.tsum_le_tsum (norm_smul_leftRegularElem_le a) hnorm_sum (summable_norm_ofConv a)
    _ = ‖a‖ := tsum_norm_ofConv a

variable (G) in
/-- The left regular representation $\lambda : \ell^1(G) \to L(G)$ bundled as a contractive
continuous linear map $a \mapsto \sum_{g \in G} a(g) \lambda_g$. -/
def toGroupVonNeumannCLM :
    MonoidLpOneAlgebra ℂ G →L[ℂ] VonNeumannAlgebra.groupVonNeumannAlgebra G :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ∑' g : G, a.ofConv g • VonNeumannAlgebra.leftRegularElem G g
      map_add' := fun a b ↦ by
        simp only [ofConv_add_apply, add_smul]
        exact (summable_smul_leftRegularElem a).tsum_add (summable_smul_leftRegularElem b)
      map_smul' := fun c a ↦ by
        simp only [ofConv_smul_apply, mul_smul, RingHom.id_apply]
        exact (summable_smul_leftRegularElem a).hasSum.const_smul c |>.tsum_eq }
    1
    (by exact norm_tsum_smul_leftRegularElem_le)

/-- Evaluation formula for `toGroupVonNeumannCLM`. -/
theorem toGroupVonNeumannCLM_apply (a : MonoidLpOneAlgebra ℂ G) :
    toGroupVonNeumannCLM G a = ∑' g : G, a.ofConv g • VonNeumannAlgebra.leftRegularElem G g :=
  rfl

/-- Contractivity of `toGroupVonNeumannCLM`: `‖toGroupVonNeumannCLM G a‖ ≤ ‖a‖`. -/
theorem norm_toGroupVonNeumannCLM_le (a : MonoidLpOneAlgebra ℂ G) :
    ‖toGroupVonNeumannCLM G a‖ ≤ ‖a‖ := by
  rw [toGroupVonNeumannCLM_apply]
  simpa only [one_mul] using norm_tsum_smul_leftRegularElem_le a

/-- Operator norm bound `‖toGroupVonNeumannCLM G‖ ≤ 1`. -/
theorem opNorm_toGroupVonNeumannCLM_le : ‖toGroupVonNeumannCLM G‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    simpa only [one_mul] using norm_toGroupVonNeumannCLM_le a

private lemma toGroupVonNeumannCLM_single (g : G) (c : ℂ) :
    toGroupVonNeumannCLM G (single g c) = c • VonNeumannAlgebra.leftRegularElem G g := by
  rw [toGroupVonNeumannCLM_apply, tsum_eq_single g]
  · rw [ofConv_single_self]
  · intro h hh
    rw [ofConv_single_of_ne c hh, zero_smul]

private lemma leftRegularElem_one :
    VonNeumannAlgebra.leftRegularElem G 1 = 1 :=
  Subtype.ext (VonNeumannAlgebra.leftRegularCLM_one G)

private lemma leftRegularElem_mul (g h : G) :
    VonNeumannAlgebra.leftRegularElem G (g * h) =
      VonNeumannAlgebra.leftRegularElem G g * VonNeumannAlgebra.leftRegularElem G h :=
  Subtype.ext (VonNeumannAlgebra.leftRegularCLM_mul g h)

private lemma toGroupVonNeumannCLM_mul (a b : MonoidLpOneAlgebra ℂ G) :
    toGroupVonNeumannCLM G (a * b) = toGroupVonNeumannCLM G a * toGroupVonNeumannCLM G b := by
  rw [toGroupVonNeumannCLM_apply, toGroupVonNeumannCLM_apply, toGroupVonNeumannCLM_apply,
    tsum_mul_tsum_of_summable_norm (summable_norm_smul_leftRegularElem a)
      (summable_norm_smul_leftRegularElem b)]
  have hprod_norm : Summable fun p : G × G ↦ ‖a.ofConv p.1‖ * ‖b.ofConv p.2‖ :=
    (summable_norm_ofConv a).mul_of_nonneg (summable_norm_ofConv b)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hprod_op : Summable fun p : G × G ↦
      (a.ofConv p.1 • VonNeumannAlgebra.leftRegularElem G p.1) *
        (b.ofConv p.2 • VonNeumannAlgebra.leftRegularElem G p.2) := by
    refine Summable.of_norm_bounded hprod_norm fun p ↦ ?_
    calc ‖(a.ofConv p.1 • VonNeumannAlgebra.leftRegularElem G p.1) *
            (b.ofConv p.2 • VonNeumannAlgebra.leftRegularElem G p.2)‖
        ≤ ‖a.ofConv p.1 • VonNeumannAlgebra.leftRegularElem G p.1‖ *
            ‖b.ofConv p.2 • VonNeumannAlgebra.leftRegularElem G p.2‖ := _root_.norm_mul_le _ _
      _ ≤ ‖a.ofConv p.1‖ * ‖b.ofConv p.2‖ :=
          mul_le_mul (norm_smul_leftRegularElem_le a p.1) (norm_smul_leftRegularElem_le b p.2)
            (norm_nonneg _) (norm_nonneg _)
  have hfib := hprod_op.hasSum.tsum_fiberwise (fun p : G × G ↦ p.1 * p.2)
  rw [← hfib.tsum_eq]
  refine tsum_congr fun g ↦ ?_
  rw [ofConv_mul_apply]
  have hsmul_fib :
      (∑' p : {p : G × G // p.1 * p.2 = g},
        (a.ofConv p.1.1 * b.ofConv p.1.2) • VonNeumannAlgebra.leftRegularElem G g) =
      (∑' p : {p : G × G // p.1 * p.2 = g}, a.ofConv p.1.1 * b.ofConv p.1.2) •
        VonNeumannAlgebra.leftRegularElem G g :=
    ((summable_ofConv_mul_fiber a b g).hasSum.mapL
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
        (VonNeumannAlgebra.leftRegularElem G g))).tsum_eq
  rw [← hsmul_fib]
  exact tsum_congr fun ⟨⟨x, y⟩, hxy⟩ ↦ by
    rw [smul_mul_smul_comm, ← leftRegularElem_mul, hxy]

variable (G) in
/-- The left regular representation $\lambda : \ell^1(G) \to L(G)$ bundled as a unital
$\mathbb{C}$-algebra homomorphism. -/
def toGroupVonNeumann :
    MonoidLpOneAlgebra ℂ G →ₐ[ℂ] VonNeumannAlgebra.groupVonNeumannAlgebra G where
  toFun := toGroupVonNeumannCLM G
  map_one' := by
    rw [one_def, toGroupVonNeumannCLM_single, one_smul, leftRegularElem_one]
  map_mul' a b := by exact toGroupVonNeumannCLM_mul a b
  map_zero' := map_zero (toGroupVonNeumannCLM G)
  map_add' := map_add (toGroupVonNeumannCLM G)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, one_def,
      toGroupVonNeumannCLM_single, one_smul, leftRegularElem_one]

/-- Definitional expansion of `toGroupVonNeumann`. -/
theorem toGroupVonNeumann_def (a : MonoidLpOneAlgebra ℂ G) :
    toGroupVonNeumann G a = ∑' g : G, a.ofConv g • VonNeumannAlgebra.leftRegularElem G g :=
  rfl

/-- Compatibility between `toGroupVonNeumann` and `toGroupVonNeumannCLM`. -/
theorem toGroupVonNeumann_eq_toGroupVonNeumannCLM (a : MonoidLpOneAlgebra ℂ G) :
    toGroupVonNeumann G a = toGroupVonNeumannCLM G a := rfl

/-- Evaluation of `toGroupVonNeumann` on a point mass `single g c`. -/
@[simp, grind =] theorem toGroupVonNeumann_single (g : G) (c : ℂ) :
    toGroupVonNeumann G (single g c) = c • VonNeumannAlgebra.leftRegularElem G g :=
  toGroupVonNeumannCLM_single g c

/-- Contractivity of `toGroupVonNeumann`: `‖toGroupVonNeumann G a‖ ≤ ‖a‖`. -/
theorem norm_toGroupVonNeumann_le (a : MonoidLpOneAlgebra ℂ G) :
    ‖toGroupVonNeumann G a‖ ≤ ‖a‖ :=
  norm_toGroupVonNeumannCLM_le a

/-- Coordinate recovery from the left regular representation on $\ell^2(G)$:
$\langle \delta_g, \lambda(a) \delta_1 \rangle = a(g)$ for every $g \in G$. -/
theorem inner_groupDelta_toGroupVonNeumann (a : MonoidLpOneAlgebra ℂ G) (g : G) :
    ⟪VonNeumannAlgebra.groupDelta g,
      (toGroupVonNeumann G a :
        lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) (VonNeumannAlgebra.groupDelta 1)⟫_ℂ =
      a.ofConv g := by
  classical
  let φ : VonNeumannAlgebra.groupVonNeumannAlgebra G →L[ℂ] ℂ :=
    (innerSL ℂ (VonNeumannAlgebra.groupDelta g)).comp
      ((ContinuousLinearMap.apply ℂ (lp (fun _ : G ↦ ℂ) 2)
        (VonNeumannAlgebra.groupDelta (1 : G))).comp
        (VonNeumannAlgebra.groupVonNeumannAlgebra G).toSubmodule.subtypeL)
  have hsum : HasSum (fun h : G ↦ φ (a.ofConv h • VonNeumannAlgebra.leftRegularElem G h))
      (φ (toGroupVonNeumann G a)) :=
    (summable_smul_leftRegularElem a).hasSum.mapL φ
  have hterm : (fun h : G ↦ φ (a.ofConv h • VonNeumannAlgebra.leftRegularElem G h)) =
      fun h : G ↦ if h = g then a.ofConv g else 0 := by
    funext h
    have hφ : φ (a.ofConv h • VonNeumannAlgebra.leftRegularElem G h) =
        a.ofConv h * ⟪VonNeumannAlgebra.groupDelta g,
          VonNeumannAlgebra.leftRegularCLM G h (VonNeumannAlgebra.groupDelta 1)⟫_ℂ := by
      rw [map_smul, smul_eq_mul]
      rfl
    rw [hφ, VonNeumannAlgebra.leftRegularCLM_groupDelta, mul_one,
      VonNeumannAlgebra.inner_groupDelta_left, VonNeumannAlgebra.groupDelta_eq_single]
    by_cases hhg : h = g
    · subst hhg; simp
    · simp [hhg, Ne.symm hhg]
  rw [hterm] at hsum
  exact hsum.unique (hasSum_ite_eq g (a.ofConv g))

variable (G) in
/-- The left regular representation $\lambda : \ell^1(G) \to L(G)$ is injective. -/
theorem toGroupVonNeumann_injective : Function.Injective (toGroupVonNeumann G) := by
  intro a b hab
  ext g
  rw [← inner_groupDelta_toGroupVonNeumann a g, ← inner_groupDelta_toGroupVonNeumann b g, hab]

/-- The canonical trace $\tau_G$ on $L(G)$ pulls back along $\lambda : \ell^1(G) \to L(G)$ to
evaluation at the identity element $1 \in G$. -/
@[simp] theorem groupTrace_toGroupVonNeumann (a : MonoidLpOneAlgebra ℂ G) :
    VonNeumannAlgebra.groupTrace G (toGroupVonNeumann G a) = a.ofConv 1 := by
  rw [VonNeumannAlgebra.groupTrace_apply]
  exact inner_groupDelta_toGroupVonNeumann a 1

end LeftRegular

/-- **Kaplansky's Theorem for Discrete Group Convolution Algebras.** For every group `G`, the
$\ell^1(G)$ convolution Banach algebra `MonoidLpOneAlgebra ℂ G` is stably finite as a ring. -/
instance instIsStablyFiniteRing (G : Type*) [Group G] :
    IsStablyFiniteRing (MonoidLpOneAlgebra ℂ G) :=
  IsStablyFiniteRing.of_injective (toGroupVonNeumann G) (toGroupVonNeumann_injective G)

/-- For every group `G`, the $\ell^1(G)$ convolution Banach algebra `MonoidLpOneAlgebra ℂ G` is
Dedekind-finite. -/
instance instIsDedekindFiniteMonoid (G : Type*) [Group G] :
    IsDedekindFiniteMonoid (MonoidLpOneAlgebra ℂ G) :=
  inferInstance

end MonoidLpOneAlgebra

/-! ### Section 5: Isometric Equivalence and Direct Finiteness of `AddLpOneAlgebra G` -/

namespace AddLpOneAlgebra

section MultiplicativeEquiv

variable {G : Type*} [AddGroup G]

variable (G) in
private def negToAddEquiv : Multiplicative G ≃ G where
  toFun m := -Multiplicative.toAdd m
  invFun g := Multiplicative.ofAdd (-g)
  left_inv m := by simp
  right_inv g := by simp

private theorem memℓp_reindex_toMultiplicative (a : AddLpOneAlgebra G) :
    Memℓp (fun m : Multiplicative G ↦ a.ofConv (-Multiplicative.toAdd m)) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one]
  exact ((negToAddEquiv G).summable_iff.2 (summable_norm_ofConv a))

private theorem memℓp_reindex_ofMultiplicative (b : MonoidLpOneAlgebra ℂ (Multiplicative G)) :
    Memℓp (fun g : G ↦ b.ofConv (Multiplicative.ofAdd (-g))) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one]
  exact ((negToAddEquiv G).symm.summable_iff.2 (MonoidLpOneAlgebra.summable_norm_ofConv b))

variable (G) in
/-- Isometric complex linear equivalence between `AddLpOneAlgebra G` and
`MonoidLpOneAlgebra ℂ (Multiplicative G)`, sending `a` to `m ↦ a(-toAdd m)`. The sign inversion
reverses group multiplication so that the right-convolution convention of `AddLpOneAlgebra G`
matches the standard convolution of `MonoidLpOneAlgebra ℂ (Multiplicative G)` even for non-abelian
additive groups `G`. -/
def toMultiplicativeLinearIsometryEquiv :
    AddLpOneAlgebra G ≃ₗᵢ[ℂ] MonoidLpOneAlgebra ℂ (Multiplicative G) where
  toFun a := MonoidLpOneAlgebra.toConv
    ⟨fun m ↦ a.ofConv (-Multiplicative.toAdd m), by exact memℓp_reindex_toMultiplicative a⟩
  invFun b := AddLpOneAlgebra.toConv
    ⟨fun g ↦ b.ofConv (Multiplicative.ofAdd (-g)), by exact memℓp_reindex_ofMultiplicative b⟩
  left_inv a := by
    ext g
    change a.ofConv (-Multiplicative.toAdd (Multiplicative.ofAdd (-g))) = a.ofConv g
    simp
  right_inv b := by
    ext m
    change b.ofConv (Multiplicative.ofAdd (- -Multiplicative.toAdd m)) = b.ofConv m
    simp
  map_add' a b := by
    ext m
    change (a + b).ofConv (-Multiplicative.toAdd m) =
      a.ofConv (-Multiplicative.toAdd m) + b.ofConv (-Multiplicative.toAdd m)
    exact AddLpOneAlgebra.ofConv_add_apply a b (-Multiplicative.toAdd m)
  map_smul' c a := by
    ext m
    change (c • a).ofConv (-Multiplicative.toAdd m) = c * a.ofConv (-Multiplicative.toAdd m)
    exact AddLpOneAlgebra.ofConv_smul_apply c a (-Multiplicative.toAdd m)
  norm_map' a := by
    rw [← MonoidLpOneAlgebra.tsum_norm_ofConv, ← AddLpOneAlgebra.tsum_norm_ofConv]
    exact (negToAddEquiv G).tsum_eq (fun g : G ↦ ‖a.ofConv g‖)

/-- Coordinatewise forward formula for `toMultiplicativeLinearIsometryEquiv`. -/
@[simp, grind =] theorem toMultiplicativeLinearIsometryEquiv_ofConv_apply
    (a : AddLpOneAlgebra G) (m : Multiplicative G) :
    (toMultiplicativeLinearIsometryEquiv G a).ofConv m = a.ofConv (-Multiplicative.toAdd m) :=
  rfl

/-- Coordinatewise inverse formula for `toMultiplicativeLinearIsometryEquiv`. -/
@[simp, grind =] theorem toMultiplicativeLinearIsometryEquiv_symm_ofConv_apply
    (b : MonoidLpOneAlgebra ℂ (Multiplicative G)) (g : G) :
    ((toMultiplicativeLinearIsometryEquiv G).symm b).ofConv g =
      b.ofConv (Multiplicative.ofAdd (-g)) :=
  rfl

private def mulFiberEquiv (m : Multiplicative G) :
    G ≃ {p : Multiplicative G × Multiplicative G // p.1 * p.2 = m} where
  toFun h :=
    ⟨(Multiplicative.ofAdd (-h), Multiplicative.ofAdd (h + Multiplicative.toAdd m)), by
      rw [← ofAdd_add, neg_add_cancel_left, ofAdd_toAdd]⟩
  invFun p := -Multiplicative.toAdd p.1.1
  left_inv h := by simp
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext (by simp) ?_
    change Multiplicative.ofAdd (-Multiplicative.toAdd p.1.1 + Multiplicative.toAdd m) = p.1.2
    have hm : Multiplicative.toAdd p.1.1 + Multiplicative.toAdd p.1.2 = Multiplicative.toAdd m := by
      simpa only [toAdd_mul] using congrArg Multiplicative.toAdd p.2
    rw [← hm, neg_add_cancel_left, ofAdd_toAdd]

variable (G) in
/-- Isometric unital $\mathbb{C}$-algebra equivalence between `AddLpOneAlgebra G` and
`MonoidLpOneAlgebra ℂ (Multiplicative G)` for any (not necessarily abelian) additive group `G`. -/
def toMultiplicativeAlgEquiv :
    AddLpOneAlgebra G ≃ₐ[ℂ] MonoidLpOneAlgebra ℂ (Multiplicative G) where
  toFun := toMultiplicativeLinearIsometryEquiv G
  invFun := (toMultiplicativeLinearIsometryEquiv G).symm
  left_inv := (toMultiplicativeLinearIsometryEquiv G).left_inv
  right_inv := (toMultiplicativeLinearIsometryEquiv G).right_inv
  map_add' := map_add (toMultiplicativeLinearIsometryEquiv G)
  map_mul' a b := by
    ext m
    rw [toMultiplicativeLinearIsometryEquiv_ofConv_apply, AddLpOneAlgebra.ofConv_mul_apply,
      MonoidLpOneAlgebra.ofConv_mul_apply, ← (mulFiberEquiv m).tsum_eq]
    refine tsum_congr fun h ↦ ?_
    simp only [mulFiberEquiv, Equiv.coe_fn_mk, toMultiplicativeLinearIsometryEquiv_ofConv_apply,
      toAdd_ofAdd, neg_neg, neg_add_rev, sub_eq_add_neg]
  commutes' c := by
    ext m
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      MonoidLpOneAlgebra.ofConv_smul_apply, toMultiplicativeLinearIsometryEquiv_ofConv_apply,
      AddLpOneAlgebra.ofConv_smul_apply]
    congr 1
    by_cases hm : m = 1
    · subst hm; simp
    · have hneg : -Multiplicative.toAdd m ≠ 0 := fun h0 ↦
        hm (Multiplicative.toAdd.injective (by simpa using neg_eq_zero.mp h0))
      rw [AddLpOneAlgebra.ofConv_one_of_ne hneg, MonoidLpOneAlgebra.ofConv_one_of_ne hm]

/-- Coordinatewise forward formula for `toMultiplicativeAlgEquiv`. -/
@[simp, grind =] theorem toMultiplicativeAlgEquiv_ofConv_apply
    (a : AddLpOneAlgebra G) (m : Multiplicative G) :
    (toMultiplicativeAlgEquiv G a).ofConv m = a.ofConv (-Multiplicative.toAdd m) :=
  rfl

/-- Coordinatewise inverse formula for `toMultiplicativeAlgEquiv`. -/
@[simp, grind =] theorem toMultiplicativeAlgEquiv_symm_ofConv_apply
    (b : MonoidLpOneAlgebra ℂ (Multiplicative G)) (g : G) :
    ((toMultiplicativeAlgEquiv G).symm b).ofConv g = b.ofConv (Multiplicative.ofAdd (-g)) :=
  rfl

/-- `toMultiplicativeAlgEquiv` is an isometry. -/
@[simp] theorem norm_toMultiplicativeAlgEquiv (a : AddLpOneAlgebra G) :
    ‖toMultiplicativeAlgEquiv G a‖ = ‖a‖ :=
  (toMultiplicativeLinearIsometryEquiv G).norm_map a

/-- Action of `toMultiplicativeAlgEquiv` on point masses. -/
@[simp] theorem toMultiplicativeAlgEquiv_single (g : G) (c : ℂ) :
    toMultiplicativeAlgEquiv G (AddLpOneAlgebra.single g c) =
      MonoidLpOneAlgebra.single (Multiplicative.ofAdd (-g)) c := by
  ext m
  rw [toMultiplicativeAlgEquiv_ofConv_apply]
  by_cases hm : m = Multiplicative.ofAdd (-g)
  · subst hm; simp
  · have hne : -Multiplicative.toAdd m ≠ g := fun h ↦
      hm (Multiplicative.toAdd.injective (by simpa using (neg_eq_iff_eq_neg.mp h)))
    rw [AddLpOneAlgebra.ofConv_single_of_ne c hne, MonoidLpOneAlgebra.ofConv_single_of_ne c hm]

/-- Action of `(toMultiplicativeAlgEquiv G).symm` on point masses. -/
@[simp] theorem toMultiplicativeAlgEquiv_symm_single (m : Multiplicative G) (c : ℂ) :
    (toMultiplicativeAlgEquiv G).symm (MonoidLpOneAlgebra.single m c) =
      AddLpOneAlgebra.single (-Multiplicative.toAdd m) c := by
  rw [AlgEquiv.symm_apply_eq, toMultiplicativeAlgEquiv_single, neg_neg, ofAdd_toAdd]

end MultiplicativeEquiv

/-- For every additive group `G`, the discrete convolution Banach $\star$-algebra
`AddLpOneAlgebra G` is stably finite as a ring. -/
instance instIsStablyFiniteRing (G : Type*) [AddGroup G] :
    IsStablyFiniteRing (AddLpOneAlgebra G) :=
  IsStablyFiniteRing.of_injective (toMultiplicativeAlgEquiv G).toAlgHom
    (toMultiplicativeAlgEquiv G).injective

/-- For every additive group `G`, the discrete convolution Banach $\star$-algebra
`AddLpOneAlgebra G` is Dedekind-finite. -/
instance instIsDedekindFiniteMonoid (G : Type*) [AddGroup G] :
    IsDedekindFiniteMonoid (AddLpOneAlgebra G) :=
  inferInstance

end AddLpOneAlgebra

/-! ### Section 6: Non-Vacuity and Hypothesis-Sharpness Witnesses -/

namespace MonoidLpOneAlgebra

/-- **Non-vacuity witness on $\mathbb{F}_2$.** The discrete group convolution algebra
$\ell^1(\mathbb{F}_2)$ is nontrivial, non-commutative, stably finite, and Dedekind-finite. -/
theorem witness_freeGroup_fin_two_stablyFinite :
    Nontrivial (MonoidLpOneAlgebra ℂ (FreeGroup (Fin 2))) ∧
      ¬ (∀ a b : MonoidLpOneAlgebra ℂ (FreeGroup (Fin 2)), a * b = b * a) ∧
      IsStablyFiniteRing (MonoidLpOneAlgebra ℂ (FreeGroup (Fin 2))) ∧
      IsDedekindFiniteMonoid (MonoidLpOneAlgebra ℂ (FreeGroup (Fin 2))) := by
  refine ⟨inferInstance, fun hcomm ↦ ?_, inferInstance, inferInstance⟩
  let g₀ : FreeGroup (Fin 2) := FreeGroup.of (0 : Fin 2)
  let g₁ : FreeGroup (Fin 2) := FreeGroup.of (1 : Fin 2)
  have hne : g₀ * g₁ ≠ g₁ * g₀ := by
    intro h
    let ρ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
      FreeGroup.lift fun i ↦ if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
    have hρ := congrArg (fun x ↦ ρ x 0) h
    simp only [ρ, g₀, g₁, map_mul, FreeGroup.lift_apply_of, Equiv.Perm.coe_mul,
      Function.comp_apply] at hρ
    revert hρ
    decide
  have hsing := hcomm (single g₀ 1) (single g₁ 1)
  rw [single_mul_single, single_mul_single, one_mul] at hsing
  have hcoord := congrArg (fun x : MonoidLpOneAlgebra ℂ (FreeGroup (Fin 2)) ↦ x.ofConv (g₀ * g₁))
    hsing
  rw [ofConv_single_self, ofConv_single_of_ne 1 hne] at hcoord
  exact one_ne_zero hcoord

/-- **Sharpness counterexample (group hypothesis cannot be weakened to monoids).**
The $\ell^1$ convolution Banach algebra on the endomorphism monoid $\mathrm{End}(\mathbb{N})$ is
not Dedekind-finite, witnessed by the successor and predecessor point masses. -/
theorem not_isDedekindFiniteMonoid_end_nat :
    ¬ IsDedekindFiniteMonoid (MonoidLpOneAlgebra ℂ (Function.End ℕ)) := by
  intro hfin
  let r : Function.End ℕ := Nat.succ
  let l : Function.End ℕ := Nat.pred
  have hlr : l * r = 1 := funext fun n ↦ rfl
  have hrl : r * l ≠ 1 := fun h ↦ by
    have h0 := congrFun h 0
    exact Nat.one_ne_zero h0
  have hmul : single l (1 : ℂ) * single r 1 = 1 := by
    rw [single_mul_single, hlr, one_mul, one_def]
  have hrev : single r (1 : ℂ) * single l 1 = 1 :=
    IsDedekindFiniteMonoid.mul_eq_one_symm hmul
  rw [single_mul_single, one_mul] at hrev
  have hcoord := congrArg (fun x : MonoidLpOneAlgebra ℂ (Function.End ℕ) ↦ x.ofConv 1) hrev
  rw [ofConv_single_of_ne 1 hrl.symm, ofConv_one_one] at hcoord
  exact zero_ne_one hcoord

/-- The $\ell^1$ convolution Banach algebra on $\mathrm{End}(\mathbb{N})$ is not stably finite. -/
theorem not_isStablyFiniteRing_end_nat :
    ¬ IsStablyFiniteRing (MonoidLpOneAlgebra ℂ (Function.End ℕ)) :=
  fun _ ↦ not_isDedekindFiniteMonoid_end_nat inferInstance

end MonoidLpOneAlgebra

end DiscreteConvolution

namespace ContinuousLinearMap

/-- **Sharpness counterexample (faithful tracial state hypothesis is essential).**
The unital $C^*$-algebra (and Type $\mathrm{I}_\infty$ factor) $\mathcal{B}(\ell^2(\mathbb{N}))$
is not Dedekind-finite, witnessed by the unilateral right shift and its adjoint. -/
theorem not_isDedekindFiniteMonoid_lp_two_nat :
    ¬ IsDedekindFiniteMonoid (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  let S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lp.rightShift.toContinuousLinearMap
  have hS : star S * S = 1 := ext fun x ↦ ext_inner_right ℂ fun y ↦ by
    rw [mul_def, comp_apply, star_eq_adjoint, adjoint_inner_left, one_def, id_apply]
    exact lp.rightShift.inner_map_map x y
  have hrev : S * star S = 1 := IsDedekindFiniteMonoid.mul_eq_one_symm hS
  have h0 := congrArg
    (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
      T (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1) 0) hrev
  change lp.rightShift ((star S) (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1)) 0 =
    (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1) 0 at h0
  simp only [lp.rightShift_apply_zero, lp.single_apply_self] at h0
  exact zero_ne_one h0

/-- $\mathcal{B}(\ell^2(\mathbb{N}))$ is not stably finite as a ring. -/
theorem not_isStablyFiniteRing_lp_two_nat :
    ¬ IsStablyFiniteRing (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  fun _ ↦ not_isDedekindFiniteMonoid_lp_two_nat inferInstance

end ContinuousLinearMap

end
