module

public import Mathlib.LinearAlgebra.Contraction

import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Half-Finite Hom–Tensor Equivalences and Minimal-Rank Tensor Separation

This module establishes the half-finite Hom–tensor equivalences over an arbitrary commutative
semiring (requiring finite projectivity only on the right-hand factors) together with minimal-rank
pure-tensor decompositions and separation lemmas for linear maps over a field:

1. **Half-finite Hom–tensor equivalence**:
   over any `[CommSemiring R]` and arbitrary `R`-modules `M` and `P`, when `Q` is finitely
   generated and projective (`[Module.Finite R Q] [Module.Projective R Q]`), the canonical map
   `TensorProduct.rTensorHomToHomRTensor (.id R) M P Q` is an equivalence
   `PaperLib.TensorProduct.rTensorHomEquivHomRTensorRight`:
   `(M →ₗ[R] P) ⊗[R] Q ≃ₗ[R] (M →ₗ[R] P ⊗[R] Q)`,
   proved by retracting `Q` onto `Fin n → R` via `Module.Finite.exists_comp_eq_id_of_projective`.
   Combined with `PaperLib.Module.Finite.linearMap_of_projective`,
   `PaperLib.Module.Projective.linearMap`, and `TensorProduct.lTensorHomEquivHomLTensor`, this
   yields `PaperLib.TensorProduct.rightFiniteHomTensorHomEquiv`:
   `(M →ₗ[R] P) ⊗[R] (N →ₗ[R] Q) ≃ₗ[R] (M ⊗[R] N →ₗ[R] P ⊗[R] Q)` whenever `N` and `Q` are finite
   projective `R`-modules, with no finiteness or projectivity hypotheses on `M` or `P`.
2. **Minimal-rank tensor decomposition and separation over a field**:
   `PaperLib.TensorProduct.tmul_eq_zero_iff_of_field` (derived from `TauCeti.tmul_ne_zero`),
   `PaperLib.TensorProduct.exists_linearIndependent_sum_tmul` expressing any `z : U ⊗[K] V` as a
   finite sum `∑ i : Fin r, u i ⊗ₜ[K] v i` with both `u` and `v` linearly independent, the rank
   minimality bound `PaperLib.TensorProduct.le_of_linearIndependent_sum_tmul`, and the two
   pointwise separation lemmas `PaperLib.LinearMap.eq_zero_of_sum_tmul_apply_eq_zero` and
   `PaperLib.LinearMap.eq_zero_of_sum_smul_eq_zero`.
3. **Non-vacuity witnesses on `ℕ →₀ ℚ` and `Fin 2 → ℚ`**:
   infinite-dimensionality of `ℕ →₀ ℚ` (`PaperLib.TensorProduct.not_finite_nat_finsupp_rat`),
   together with concrete examples witnessing `PaperLib.TensorProduct.rightFiniteHomTensorHomEquiv`
   on `((ℕ →₀ ℚ) ⊗[ℚ] (Fin 2 → ℚ)) →ₗ[ℚ] ((ℕ →₀ ℚ) ⊗[ℚ] (Fin 2 → ℚ))` and the minimal rank-2
   pure tensor `e₀ ⊗ₜ d₀ + e₁ ⊗ₜ d₁` in `(ℕ →₀ ℚ) ⊗[ℚ] (Fin 2 → ℚ)`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.TensorProduct.rTensorHomEquivHomRTensorRight`: half-finite Hom–tensor equivalence on
  the right factor without finiteness or projectivity hypotheses on `M` or `P`.
* `PaperLib.TensorProduct.rightFiniteHomTensorHomEquiv`: right-finite Hom–tensor equivalence
  `(M →ₗ[R] P) ⊗[R] (N →ₗ[R] Q) ≃ₗ[R] (M ⊗[R] N →ₗ[R] P ⊗[R] Q)`.

## Main results

* `PaperLib.TensorProduct.bijective_rTensorHomToHomRTensor_right`: bijectivity of
  `TensorProduct.rTensorHomToHomRTensor (.id R) M P Q` for finite projective `Q`.
* `PaperLib.Module.Finite.linearMap_of_projective`, `PaperLib.Module.Projective.linearMap`:
  finite projectivity of `N →ₗ[R] Q` from finite projectivity of `N` and `Q`.
* `PaperLib.TensorProduct.bijective_homTensorHomMap_right`: bijectivity of
  `TensorProduct.homTensorHomMap (.id R) M N P Q` for finite projective `N` and `Q`.
* `PaperLib.TensorProduct.tmul_eq_zero_iff_of_field`,
  `PaperLib.TensorProduct.exists_linearIndependent_sum_tmul`,
  `PaperLib.TensorProduct.le_of_linearIndependent_sum_tmul`: vanishing of pure tensors,
  minimal-rank bi-independent pure-tensor decomposition, and rank minimality over a field.
* `PaperLib.LinearMap.eq_zero_of_sum_tmul_apply_eq_zero`,
  `PaperLib.LinearMap.eq_zero_of_sum_smul_eq_zero`: pointwise linear-map separation over a field
  or commutative semiring.
* `PaperLib.TensorProduct.not_finite_nat_finsupp_rat`: infinite-dimensionality of `ℕ →₀ ℚ`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  ISBN `3-540-64243-9`.
* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics,
  vol. 189, Springer, New York, DOI `10.1007/978-1-4612-0525-8`.

## Tags

tensor product, Hom-tensor equivalence, projective module, tensor rank, linear independence,
pointwise separation
-/

public section

open scoped TensorProduct

namespace PaperLib

/-! ### 1. Half-finite Hom–tensor equivalences over commutative semirings -/

section HalfFiniteHomTensor

variable {R : Type*} [CommSemiring R]

namespace Module

/-- If `N` is finite projective and `Q` is finite over a commutative semiring `R`, then
`N →ₗ[R] Q` is a finite `R`-module. -/
theorem Finite.linearMap_of_projective {N Q : Type*} [AddCommMonoid N] [_root_.Module R N]
    [AddCommMonoid Q] [_root_.Module R Q] [_root_.Module.Finite R N]
    [_root_.Module.Projective R N] [_root_.Module.Finite R Q] :
    _root_.Module.Finite R (N →ₗ[R] Q) :=
  _root_.Module.Finite.equiv (dualTensorHomEquiv R N Q)

/-- If `N` is finite projective and `Q` is projective over a commutative semiring `R`, then
`N →ₗ[R] Q` is a projective `R`-module. -/
theorem Projective.linearMap {N Q : Type*} [AddCommMonoid N] [_root_.Module R N]
    [AddCommMonoid Q] [_root_.Module R Q] [_root_.Module.Finite R N]
    [_root_.Module.Projective R N] [_root_.Module.Projective R Q] :
    _root_.Module.Projective R (N →ₗ[R] Q) :=
  _root_.Module.Projective.of_equiv' (dualTensorHomEquiv R N Q)

end Module

namespace TensorProduct

open _root_.TensorProduct

variable (R)

section RightHomRTensor

variable (M P Q : Type*) [AddCommMonoid M] [_root_.Module R M] [AddCommMonoid P]
  [_root_.Module R P] [AddCommMonoid Q] [_root_.Module R Q]
  [_root_.Module.Finite R Q] [_root_.Module.Projective R Q]

/-- When `Q` is finite projective over `R`, the canonical map
`TensorProduct.rTensorHomToHomRTensor (.id R) M P Q` is bijective with no finiteness or
projectivity hypotheses on `M` or `P`. -/
theorem bijective_rTensorHomToHomRTensor_right :
    Function.Bijective (rTensorHomToHomRTensor (.id R) M P Q) := by
  obtain ⟨n, p, i, -, -, hpi⟩ := _root_.Module.Finite.exists_comp_eq_id_of_projective R Q
  let b : Fin n → Q := fun j ↦ p (Pi.single j 1)
  let φ : Fin n → Q →ₗ[R] R := fun j ↦ LinearMap.proj j ∘ₗ i
  have hb (q : Q) : ∑ j : Fin n, φ j q • b j = q := by
    calc
      ∑ j : Fin n, φ j q • b j = p (∑ j : Fin n, i q j • Pi.single j 1) := by
        simp only [map_sum, map_smul, b, φ, LinearMap.comp_apply, LinearMap.proj_apply]
      _ = p (i q) := by
        congr 1
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      _ = q := LinearMap.congr_fun hpi q
  let inv : (M →ₗ[R] P ⊗[R] Q) →ₗ[R] (M →ₗ[R] P) ⊗[R] Q :=
    ∑ j : Fin n, (_root_.TensorProduct.mk R (M →ₗ[R] P) Q).flip (b j) ∘ₗ
      LinearMap.compRight R (LinearMap.tensorComponent (φ j))
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro z
    induction z using _root_.TensorProduct.inductionOn with
    | tmul f q =>
      have hcomp (j : Fin n) :
          LinearMap.compRight R (LinearMap.tensorComponent (φ j))
              (rTensorHomToHomRTensor (.id R) M P Q (f ⊗ₜ[R] q)) =
            φ j q • f := by
        ext m
        simp
      simp only [inv, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
        mk_apply, hcomp, smul_tmul, ← tmul_sum, hb]
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]
  · intro g
    ext m
    simp only [inv, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.compRight_apply,
      LinearMap.flip_apply, mk_apply, map_sum, rTensorHomToHomRTensor_apply]
    exact LinearMap.sum_tensorComponent_tmul b φ hb (g m)

/-- Half-finite Hom–tensor equivalence `(M →ₗ[R] P) ⊗[R] Q ≃ₗ[R] (M →ₗ[R] P ⊗[R] Q)` when `Q` is
finite projective over `R`, with no finiteness or projectivity hypotheses on `M` or `P`. -/
noncomputable def rTensorHomEquivHomRTensorRight :
    (M →ₗ[R] P) ⊗[R] Q ≃ₗ[R] (M →ₗ[R] P ⊗[R] Q) :=
  .ofBijective (rTensorHomToHomRTensor (.id R) M P Q)
    (bijective_rTensorHomToHomRTensor_right R M P Q)

/-- Definitional unfolding of `PaperLib.TensorProduct.rTensorHomEquivHomRTensorRight`. -/
theorem rTensorHomEquivHomRTensorRight_def :
    rTensorHomEquivHomRTensorRight R M P Q =
      .ofBijective (rTensorHomToHomRTensor (.id R) M P Q)
        (bijective_rTensorHomToHomRTensor_right R M P Q) := by
  rfl

/-- The underlying linear map of `PaperLib.TensorProduct.rTensorHomEquivHomRTensorRight` is
`TensorProduct.rTensorHomToHomRTensor (.id R) M P Q`. -/
@[simp, grind =]
theorem rTensorHomEquivHomRTensorRight_toLinearMap :
    (rTensorHomEquivHomRTensorRight R M P Q).toLinearMap =
      rTensorHomToHomRTensor (.id R) M P Q := by
  rfl

/-- Evaluating `PaperLib.TensorProduct.rTensorHomEquivHomRTensorRight` equals applying
`TensorProduct.rTensorHomToHomRTensor (.id R) M P Q`. -/
@[simp, grind =]
theorem rTensorHomEquivHomRTensorRight_apply (x : (M →ₗ[R] P) ⊗[R] Q) :
    rTensorHomEquivHomRTensorRight R M P Q x = rTensorHomToHomRTensor (.id R) M P Q x := by
  rfl

/-- Action of `PaperLib.TensorProduct.rTensorHomEquivHomRTensorRight` on a pure tensor
`f ⊗ₜ[R] q`. -/
theorem rTensorHomEquivHomRTensorRight_tmul (f : M →ₗ[R] P) (q : Q) (m : M) :
    rTensorHomEquivHomRTensorRight R M P Q (f ⊗ₜ[R] q) m = f m ⊗ₜ[R] q := by
  rfl

end RightHomRTensor

section RightFiniteHomTensorHom

variable (M N P Q : Type*) [AddCommMonoid M] [_root_.Module R M] [AddCommMonoid N]
  [_root_.Module R N] [AddCommMonoid P] [_root_.Module R P] [AddCommMonoid Q]
  [_root_.Module R Q] [_root_.Module.Finite R N] [_root_.Module.Projective R N]
  [_root_.Module.Finite R Q] [_root_.Module.Projective R Q]

/-- When `N` and `Q` are finite projective over `R`, the canonical map
`TensorProduct.homTensorHomMap (.id R) M N P Q` is bijective with no finiteness or projectivity
hypotheses on `M` or `P`. -/
theorem bijective_homTensorHomMap_right :
    Function.Bijective (homTensorHomMap (.id R) M N P Q) := by
  have hfinHom : _root_.Module.Finite R (N →ₗ[R] Q) :=
    PaperLib.Module.Finite.linearMap_of_projective
  have hprojHom : _root_.Module.Projective R (N →ₗ[R] Q) :=
    PaperLib.Module.Projective.linearMap
  convert (rTensorHomEquivHomRTensorRight R M P (N →ₗ[R] Q) ≪≫ₗ
    (LinearEquiv.refl R M).arrowCongr (lTensorHomEquivHomLTensor R N P Q) ≪≫ₗ
    lift.equiv (.id R) M N (P ⊗[R] Q)).bijective
  congr
  ext f g m n
  simp

/-- Half-finite Hom–tensor equivalence
`(M →ₗ[R] P) ⊗[R] (N →ₗ[R] Q) ≃ₗ[R] (M ⊗[R] N →ₗ[R] P ⊗[R] Q)` when `N` and `Q` are finite
projective over `R`, with no finiteness or projectivity hypotheses on `M` or `P`. -/
noncomputable def rightFiniteHomTensorHomEquiv :
    (M →ₗ[R] P) ⊗[R] (N →ₗ[R] Q) ≃ₗ[R] (M ⊗[R] N →ₗ[R] P ⊗[R] Q) :=
  .ofBijective (homTensorHomMap (.id R) M N P Q)
    (bijective_homTensorHomMap_right R M N P Q)

/-- Definitional unfolding of `PaperLib.TensorProduct.rightFiniteHomTensorHomEquiv`. -/
theorem rightFiniteHomTensorHomEquiv_def :
    rightFiniteHomTensorHomEquiv R M N P Q =
      .ofBijective (homTensorHomMap (.id R) M N P Q)
        (bijective_homTensorHomMap_right R M N P Q) := by
  rfl

/-- The underlying linear map of `PaperLib.TensorProduct.rightFiniteHomTensorHomEquiv` is
`TensorProduct.homTensorHomMap (.id R) M N P Q`. -/
@[simp, grind =]
theorem rightFiniteHomTensorHomEquiv_toLinearMap :
    (rightFiniteHomTensorHomEquiv R M N P Q).toLinearMap =
      homTensorHomMap (.id R) M N P Q := by
  rfl

/-- Evaluating `PaperLib.TensorProduct.rightFiniteHomTensorHomEquiv` equals applying
`TensorProduct.homTensorHomMap (.id R) M N P Q`. -/
@[simp, grind =]
theorem rightFiniteHomTensorHomEquiv_apply (x : (M →ₗ[R] P) ⊗[R] (N →ₗ[R] Q)) :
    rightFiniteHomTensorHomEquiv R M N P Q x = homTensorHomMap (.id R) M N P Q x := by
  rfl

/-- Evaluating `PaperLib.TensorProduct.rightFiniteHomTensorHomEquiv` on a pure tensor
`f ⊗ₜ[R] g` produces `TensorProduct.map f g`. -/
theorem rightFiniteHomTensorHomEquiv_tmul (f : M →ₗ[R] P) (g : N →ₗ[R] Q) :
    rightFiniteHomTensorHomEquiv R M N P Q (f ⊗ₜ[R] g) = _root_.TensorProduct.map f g := by
  rfl

end RightFiniteHomTensorHom

end TensorProduct

end HalfFiniteHomTensor

/-! ### 2. Minimal-rank tensor decomposition and separation over a field -/

section MinimalRankAndSeparation

namespace TensorProduct

open _root_.TensorProduct

variable {K U V : Type*} [Field K] [AddCommGroup U] [_root_.Module K U]
  [AddCommGroup V] [_root_.Module K V]

/-- Over a field `K`, a pure tensor `u ⊗ₜ[K] v` vanishes if and only if `u = 0` or `v = 0`. -/
theorem tmul_eq_zero_iff_of_field {u : U} {v : V} :
    u ⊗ₜ[K] v = 0 ↔ u = 0 ∨ v = 0 := by
  constructor
  · intro h
    by_contra! huv
    exact TauCeti.tmul_ne_zero huv.1 huv.2 h
  · rintro (rfl | rfl) <;> simp

private lemma exists_smaller_sum_tmul_of_not_linearIndependent_left {r : ℕ}
    {u : Fin r → U} {v : Fin r → V} {z : U ⊗[K] V}
    (hz : z = ∑ i : Fin r, u i ⊗ₜ[K] v i) (hnot : ¬ LinearIndependent K u) :
    ∃ m : ℕ, m < r ∧ ∃ (u' : Fin m → U) (v' : Fin m → V), z = ∑ j : Fin m, u' j ⊗ₜ[K] v' j := by
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨c, hc_sum, i₀, hi₀⟩
  rcases r with _ | m
  · exact Fin.elim0 i₀
  · let d : Fin m → K := fun j ↦ -((c i₀)⁻¹ * c (i₀.succAbove j))
    have hu₀ : u i₀ = ∑ j : Fin m, d j • u (i₀.succAbove j) := by
      rw [Fin.sum_univ_succAbove (fun i ↦ c i • u i) i₀] at hc_sum
      have hisol : c i₀ • u i₀ = -(∑ j : Fin m, c (i₀.succAbove j) • u (i₀.succAbove j)) :=
        eq_neg_of_add_eq_zero_left hc_sum
      have hdiv : u i₀ = (c i₀)⁻¹ • c i₀ • u i₀ := by
        rw [smul_smul, inv_mul_cancel₀ hi₀, one_smul]
      rw [hdiv, hisol, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, neg_smul]
    refine ⟨m, Nat.lt_succ_self m, fun j ↦ u (i₀.succAbove j),
      fun j ↦ d j • v i₀ + v (i₀.succAbove j), ?_⟩
    rw [hz, Fin.sum_univ_succAbove (fun i ↦ u i ⊗ₜ[K] v i) i₀, hu₀, sum_tmul]
    simp_rw [smul_tmul, tmul_add, Finset.sum_add_distrib]

private lemma exists_smaller_sum_tmul_of_not_linearIndependent_right {r : ℕ}
    {u : Fin r → U} {v : Fin r → V} {z : U ⊗[K] V}
    (hz : z = ∑ i : Fin r, u i ⊗ₜ[K] v i) (hnot : ¬ LinearIndependent K v) :
    ∃ m : ℕ, m < r ∧ ∃ (u' : Fin m → U) (v' : Fin m → V), z = ∑ j : Fin m, u' j ⊗ₜ[K] v' j := by
  have hz' : _root_.TensorProduct.comm K U V z = ∑ i : Fin r, v i ⊗ₜ[K] u i := by
    rw [hz, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  obtain ⟨m, hm, v', u', hz''⟩ :=
    exists_smaller_sum_tmul_of_not_linearIndependent_left hz' hnot
  refine ⟨m, hm, u', v', (_root_.TensorProduct.comm K U V).injective ?_⟩
  rw [hz'', map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Every element `z : U ⊗[K] V` over a field `K` admits a minimal-length pure-tensor
decomposition `z = ∑ i : Fin r, u i ⊗ₜ[K] v i` with both `u` and `v` `K`-linearly independent. -/
theorem exists_linearIndependent_sum_tmul (z : U ⊗[K] V) :
    ∃ (r : ℕ) (u : Fin r → U) (v : Fin r → V),
      LinearIndependent K u ∧ LinearIndependent K v ∧ z = ∑ i : Fin r, u i ⊗ₜ[K] v i := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ (u : Fin k → U) (v : Fin k → V), z = ∑ i : Fin k, u i ⊗ₜ[K] v i
  have hex : ∃ k : ℕ, P k := _root_.TensorProduct.exists_sum_tmul_eq z
  let r : ℕ := Nat.find hex
  obtain ⟨u, v, hz⟩ := Nat.find_spec hex
  have hu : LinearIndependent K u := by
    by_contra hnot
    obtain ⟨m, hm, u', v', hz'⟩ := exists_smaller_sum_tmul_of_not_linearIndependent_left hz hnot
    exact Nat.find_min hex hm ⟨u', v', hz'⟩
  have hv : LinearIndependent K v := by
    by_contra hnot
    obtain ⟨m, hm, u', v', hz'⟩ := exists_smaller_sum_tmul_of_not_linearIndependent_right hz hnot
    exact Nat.find_min hex hm ⟨u', v', hz'⟩
  exact ⟨r, u, v, hu, hv, hz⟩

/-- If `z = ∑ i : Fin r, u i ⊗ₜ[K] v i` with both `u` and `v` `K`-linearly independent, then any
pure-tensor decomposition `z = ∑ j : Fin s, u' j ⊗ₜ[K] v' j` has length at least `r`. -/
theorem le_of_linearIndependent_sum_tmul {r s : ℕ} {u : Fin r → U} {v : Fin r → V}
    (hu : LinearIndependent K u) (hv : LinearIndependent K v)
    {u' : Fin s → U} {v' : Fin s → V}
    (h : ∑ i : Fin r, u i ⊗ₜ[K] v i = ∑ j : Fin s, u' j ⊗ₜ[K] v' j) :
    r ≤ s := by
  have hmem (i₀ : Fin r) : u i₀ ∈ Submodule.span K (Set.range u') := by
    obtain ⟨ψ, hψ⟩ := LinearMap.dualMap_surjective_of_injective
      (Submodule.span K (Set.range v)).injective_subtype
      ((_root_.Module.Basis.span hv).coord i₀)
    have hψ_eval (i : Fin r) : ψ (v i) = if i = i₀ then (1 : K) else 0 := by
      have hpt := LinearMap.congr_fun hψ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
      simpa only [LinearMap.dualMap_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        _root_.Module.Basis.coord_apply, _root_.Module.Basis.span_repr_eq_single,
        Finsupp.single_apply] using hpt
    have hcomp := congrArg (LinearMap.tensorComponent ψ) h
    simp only [map_sum, LinearMap.tensorComponent_tmul, hψ_eval, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcomp
    rw [hcomp]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hle : Submodule.span K (Set.range u) ≤ Submodule.span K (Set.range u') :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  have hfinU' : _root_.Module.Finite K (Submodule.span K (Set.range u')) :=
    _root_.Module.Finite.span_of_finite K (Set.finite_range u')
  have hfin : _root_.Module.finrank K (Submodule.span K (Set.range u)) ≤
      _root_.Module.finrank K (Submodule.span K (Set.range u')) := Submodule.finrank_mono hle
  have hlhs : _root_.Module.finrank K (Submodule.span K (Set.range u)) = r := by
    rw [finrank_span_eq_card hu, Fintype.card_fin]
  have hrhs : _root_.Module.finrank K (Submodule.span K (Set.range u')) ≤ s :=
    (finrank_range_le_card (R := K) u').trans_eq (Fintype.card_fin s)
  omega

end TensorProduct

namespace LinearMap

/-- Pointwise separation for tensor sums of linearly independent maps over a field `K`: if
`β : Fin r → (V₁ →ₗ[K] V₂)` is `K`-linearly independent and `∑ i, w i ⊗ₜ[K] β i x = 0` for all
`x : V₁`, then `w i = 0` for all `i`. -/
theorem eq_zero_of_sum_tmul_apply_eq_zero {K V₁ V₂ W : Type*} [Field K]
    [AddCommGroup V₁] [_root_.Module K V₁] [AddCommGroup V₂] [_root_.Module K V₂]
    [AddCommGroup W] [_root_.Module K W] {r : ℕ} {β : Fin r → (V₁ →ₗ[K] V₂)}
    (hβ : LinearIndependent K β) {w : Fin r → W}
    (hw : ∀ x : V₁, ∑ i : Fin r, w i ⊗ₜ[K] β i x = 0) :
    ∀ i : Fin r, w i = 0 := by
  have hdual (γ : _root_.Module.Dual K W) (i : Fin r) : γ (w i) = 0 := by
    have hlin : ∑ i : Fin r, γ (w i) • β i = 0 := by
      refine _root_.LinearMap.ext fun x ↦ ?_
      have hx := congrArg
        ((_root_.TensorProduct.lid K V₂).toLinearMap ∘ₗ γ.rTensor V₂) (hw x)
      simpa only [map_sum, _root_.LinearMap.comp_apply, _root_.LinearMap.rTensor_tmul,
        LinearEquiv.coe_coe, _root_.TensorProduct.lid_tmul, map_zero,
        _root_.LinearMap.sum_apply, _root_.LinearMap.smul_apply,
        _root_.LinearMap.zero_apply] using hx
    exact (Fintype.linearIndependent_iff.mp hβ) (fun i ↦ γ (w i)) hlin i
  intro i
  exact (_root_.Module.forall_dual_apply_eq_zero_iff K (w i)).mp fun γ ↦ hdual γ i

/-- Pointwise separation for linear combinations of linearly independent linear maps over a
commutative semiring `K`: if `α : Fin r → (V →ₗ[K] W)` is `K`-linearly independent and
`∑ i, c i • α i v = 0` for all `v : V`, then `c i = 0` for all `i`. -/
theorem eq_zero_of_sum_smul_eq_zero {K V W : Type*} [CommSemiring K]
    [AddCommMonoid V] [_root_.Module K V] [AddCommMonoid W] [_root_.Module K W] {r : ℕ}
    {α : Fin r → (V →ₗ[K] W)} (hα : LinearIndependent K α) {c : Fin r → K}
    (hc : ∀ v : V, ∑ i : Fin r, c i • α i v = 0) :
    ∀ i : Fin r, c i = 0 :=
  Fintype.linearIndependent_iffₛ.mp hα c 0
    (_root_.LinearMap.ext fun v ↦ by
      simpa only [_root_.LinearMap.sum_apply, _root_.LinearMap.smul_apply, Pi.zero_apply,
        zero_smul, Finset.sum_const_zero, _root_.LinearMap.zero_apply] using hc v)

end LinearMap

end MinimalRankAndSeparation

/-! ### 3. Non-vacuity witnesses on `ℕ →₀ ℚ` and `Fin 2 → ℚ` -/

section Witnesses

namespace TensorProduct

/-- The countable direct sum `ℕ →₀ ℚ` is not finitely generated over `ℚ`, so two-sided
finite-projective Hom–tensor equivalences do not apply to `(ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ)`. -/
theorem not_finite_nat_finsupp_rat : ¬ _root_.Module.Finite ℚ (ℕ →₀ ℚ) := by
  intro hfin
  have : Finite ℕ :=
    _root_.Module.Finite.finite_basis (Finsupp.basisSingleOne : _root_.Module.Basis ℕ ℚ (ℕ →₀ ℚ))
  exact not_finite ℕ

/- Concrete non-vacuity witness for `PaperLib.TensorProduct.rightFiniteHomTensorHomEquiv` on
`((ℕ →₀ ℚ) ⊗[ℚ] (Fin 2 → ℚ)) →ₗ[ℚ] ((ℕ →₀ ℚ) ⊗[ℚ] (Fin 2 → ℚ))` combining the unilateral right
shift on the infinite-dimensional space `ℕ →₀ ℚ` with the nilpotent shear on `Fin 2 → ℚ`. -/
example :
    let S : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) := Finsupp.lmapDomain ℚ ℚ Nat.succ
    let T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
      (_root_.LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1).smulRight
        (Pi.single 0 (1 : ℚ))
    let Φ := rightFiniteHomTensorHomEquiv ℚ (ℕ →₀ ℚ) (Fin 2 → ℚ) (ℕ →₀ ℚ) (Fin 2 → ℚ)
    Φ (S ⊗ₜ[ℚ] T) ((Finsupp.single 0 (1 : ℚ)) ⊗ₜ[ℚ] (Pi.single 1 (1 : ℚ))) =
      (Finsupp.single 1 (1 : ℚ)) ⊗ₜ[ℚ] (Pi.single 0 (1 : ℚ)) ∧
    Φ (S ⊗ₜ[ℚ] T) ((Finsupp.single 0 (1 : ℚ)) ⊗ₜ[ℚ] (Pi.single 1 (1 : ℚ))) ≠ 0 ∧
    Φ.symm (_root_.TensorProduct.map S T) = S ⊗ₜ[ℚ] T := by
  intro S T Φ
  have heval : Φ (S ⊗ₜ[ℚ] T) ((Finsupp.single 0 (1 : ℚ)) ⊗ₜ[ℚ] (Pi.single 1 (1 : ℚ))) =
      (Finsupp.single 1 (1 : ℚ)) ⊗ₜ[ℚ] (Pi.single 0 (1 : ℚ)) := by
    simp [Φ, S, T]
  have hne : (Finsupp.single 1 (1 : ℚ)) ⊗ₜ[ℚ] (Pi.single 0 (1 : ℚ)) ≠
      (0 : (ℕ →₀ ℚ) ⊗[ℚ] (Fin 2 → ℚ)) := by
    rw [ne_eq, tmul_eq_zero_iff_of_field]
    push Not
    exact ⟨Finsupp.single_ne_zero.mpr one_ne_zero, by simp⟩
  have hsymm : Φ.symm (_root_.TensorProduct.map S T) = S ⊗ₜ[ℚ] T := by
    simpa [Φ] using Φ.symm_apply_apply (S ⊗ₜ[ℚ] T)
  exact ⟨heval, by rw [heval]; exact hne, hsymm⟩

/- Rank-2 minimal pure-tensor decomposition witness
`e₀ ⊗ₜ d₀ + e₁ ⊗ₜ d₁` in `(ℕ →₀ ℚ) ⊗[ℚ] (Fin 2 → ℚ)`: both factor pairs are `ℚ`-linearly
independent, and no decomposition of length `< 2` exists. -/
example :
    let e₀ : ℕ →₀ ℚ := Finsupp.single 0 (1 : ℚ)
    let e₁ : ℕ →₀ ℚ := Finsupp.single 1 (1 : ℚ)
    let d₀ : Fin 2 → ℚ := Pi.single 0 (1 : ℚ)
    let d₁ : Fin 2 → ℚ := Pi.single 1 (1 : ℚ)
    let z : (ℕ →₀ ℚ) ⊗[ℚ] (Fin 2 → ℚ) := e₀ ⊗ₜ[ℚ] d₀ + e₁ ⊗ₜ[ℚ] d₁
    LinearIndependent ℚ ![e₀, e₁] ∧
      LinearIndependent ℚ ![d₀, d₁] ∧
      z = ∑ i : Fin 2, ![e₀, e₁] i ⊗ₜ[ℚ] ![d₀, d₁] i ∧
      ∀ (r : ℕ) (u : Fin r → ℕ →₀ ℚ) (v : Fin r → Fin 2 → ℚ),
        z = ∑ i : Fin r, u i ⊗ₜ[ℚ] v i → 2 ≤ r := by
  intro e₀ e₁ d₀ d₁ z
  have hle : LinearIndependent ℚ ![e₀, e₁] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 : s = 0 := by
      simpa [e₀, e₁] using congrArg (fun f : ℕ →₀ ℚ ↦ f 0) hst
    have h1 : t = 0 := by
      simpa [e₀, e₁] using congrArg (fun f : ℕ →₀ ℚ ↦ f 1) hst
    exact ⟨h0, h1⟩
  have hld : LinearIndependent ℚ ![d₀, d₁] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 : s = 0 := by
      simpa [d₀, d₁] using congrArg (fun f : Fin 2 → ℚ ↦ f 0) hst
    have h1 : t = 0 := by
      simpa [d₀, d₁] using congrArg (fun f : Fin 2 → ℚ ↦ f 1) hst
    exact ⟨h0, h1⟩
  have hz : z = ∑ i : Fin 2, ![e₀, e₁] i ⊗ₜ[ℚ] ![d₀, d₁] i := by
    simp [z, Fin.sum_univ_two]
  refine ⟨hle, hld, hz, fun r u v hruv ↦ ?_⟩
  exact le_of_linearIndependent_sum_tmul hle hld (hz.symm.trans hruv)

end TensorProduct

end Witnesses

end PaperLib
