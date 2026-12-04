module

public import PaperLib.Combinatorics.Matroid.ArithmeticMatroid.Basic
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import PaperLib.Order.MobiusInversion.Inversion

import Mathlib.Tactic.Ring

/-!
# Arithmetic Tutte Polynomial, Poset Characteristic Polynomials, and Moci's Theorem

This module develops the arithmetic Tutte polynomial `PaperLib.Matroid.ArithmeticMatroid.tuttePoly`
of a finite arithmetic matroid (Moci 2012, D'Adderio–Moci 2013, Brändén–Moci 2014), the
characteristic polynomial `PaperLib.Matroid.ArithmeticMatroid.posetCharPoly` of a finite ranked
poset with bottom, Moci's characterization equating the characteristic polynomial of a layered
poset to the specialization of the arithmetic Tutte polynomial, and the no-broken-circuit (NBC)
formula for layers.

## Main definitions

- `PaperLib.Matroid.ArithmeticMatroid.tuttePoly`: the bivariate arithmetic Tutte polynomial
  $M_A(x, y) \in \mathbb{Z}[x, y]$.
- `PaperLib.Matroid.ArithmeticMatroid.posetCharPoly`: the characteristic polynomial
  $\chi_L(t) = \sum_{W \in L} \mu(\hat{0}, W) t^{n - \mathrm{rk}(W)}$ of a finite ranked poset
  with bottom.

## Main results

- `PaperLib.Matroid.ArithmeticMatroid.tuttePoly_def`,
  `PaperLib.Matroid.ArithmeticMatroid.tuttePoly_trivial`: unfolding formula and reduction to
  `_root_.Matroid.tuttePoly` on the trivial arithmetic matroid.
- `PaperLib.Matroid.ArithmeticMatroid.dual_tuttePoly`: Whitney duality
  $M_{A^*}(x, y) = M_A(y, x)$.
- `PaperLib.Matroid.ArithmeticMatroid.Iso.tuttePoly_eq`: isomorphism invariance of `tuttePoly`.
- `PaperLib.Matroid.ArithmeticMatroid.eval_tuttePoly_one_sub_zero`,
  `PaperLib.Matroid.ArithmeticMatroid.eval_tuttePoly_one_zero`: specializations at $(1 - t, 0)$
  and $(1, 0)$.
- `PaperLib.Matroid.ArithmeticMatroid.posetCharPoly_def`,
  `PaperLib.Matroid.ArithmeticMatroid.mu_bot_eq_finsum_layers`,
  `PaperLib.Matroid.ArithmeticMatroid.posetCharPoly_eq_arithTutte`,
  `PaperLib.Matroid.ArithmeticMatroid.posetCharPoly_eq_arithTutte_of_rank_eq`,
  `PaperLib.Matroid.ArithmeticMatroid.eval_zero_posetCharPoly_eq_arithTutte`:
  **Moci's Theorem** expressing the Möbius function and characteristic polynomial of a layered
  poset in terms of the arithmetic Tutte polynomial.
- `PaperLib.Matroid.ArithmeticMatroid.mu_bot_eq_neg_one_pow_card_nbc`,
  `PaperLib.Matroid.ArithmeticMatroid.eval_zero_posetCharPoly_eq_sum_nbc`:
  the **NBC formula for layers** connecting Möbius values on layers and $M_A(1, 0)$ to
  no-broken-circuit bases via `_root_.Matroid.charPoly_eq_finsum_isNBC`.

## References

- L. Moci, *A Tutte polynomial for toric arrangements*,
  Trans. Amer. Math. Soc. **364** (2012), no. 2, 1067–1088, doi:10.1090/s0002-9947-2011-05491-7.
- M. D'Adderio and L. Moci, *Arithmetic matroids, the Tutte polynomial and toric arrangements*,
  Adv. Math. **232** (2013), 335–367, doi:10.1016/j.aim.2012.09.001.
- P. Brändén and L. Moci, *The multivariate arithmetic Tutte polynomial*,
  Trans. Amer. Math. Soc. **366** (2014), no. 10, 5523–5540, doi:10.1090/s0002-9947-2014-06092-3.
- J. Oxley, *Matroid Theory*, 2nd ed., Oxford Univ. Press, 2011,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
- M. Aigner, *Combinatorial Theory*, Springer, 1997, doi:10.1007/978-3-642-59101-3.
-/

public section

open Set Function

namespace PaperLib.Matroid

open _root_.Matroid

namespace ArithmeticMatroid

/-! ### 1. The Arithmetic Tutte Polynomial -/

section TuttePoly

variable {α β : Type*}

/-- The bivariate arithmetic Tutte polynomial $M_A(x, y) \in \mathbb{Z}[x, y]$ of a finite
arithmetic matroid `A`. -/
@[expose] noncomputable def tuttePoly (A : ArithmeticMatroid α) : MvPolynomial (Fin 2) ℤ :=
  ∑ᶠ S : {S : Set α // S ⊆ A.toMatroid.E},
    (A.mult S.1 : MvPolynomial (Fin 2) ℤ) *
      (MvPolynomial.X 0 - 1) ^ A.toMatroid.corank S.1 *
      (MvPolynomial.X 1 - 1) ^ A.toMatroid.nullity S.1

/-- Unfolding equation for `PaperLib.Matroid.ArithmeticMatroid.tuttePoly`. -/
lemma tuttePoly_def (A : ArithmeticMatroid α) :
    A.tuttePoly =
      ∑ᶠ S : {S : Set α // S ⊆ A.toMatroid.E},
        (A.mult S.1 : MvPolynomial (Fin 2) ℤ) *
          (MvPolynomial.X 0 - 1) ^ A.toMatroid.corank S.1 *
          (MvPolynomial.X 1 - 1) ^ A.toMatroid.nullity S.1 :=
  rfl

private lemma tuttePoly_eq_finsum_powerset (A : ArithmeticMatroid α) :
    A.tuttePoly =
      ∑ᶠ S ∈ 𝒫 A.toMatroid.E,
        (A.mult S : MvPolynomial (Fin 2) ℤ) *
          (MvPolynomial.X 0 - 1) ^ A.toMatroid.corank S *
          (MvPolynomial.X 1 - 1) ^ A.toMatroid.nullity S :=
  A.tuttePoly_def.trans <| finsum_subtype_eq_finsum_cond
    (f := fun S ↦ (A.mult S : MvPolynomial (Fin 2) ℤ) *
      (MvPolynomial.X 0 - 1) ^ A.toMatroid.corank S *
      (MvPolynomial.X 1 - 1) ^ A.toMatroid.nullity S)
    (· ⊆ A.toMatroid.E)

private lemma map_finsum_mem_of_finite {γ R S F : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [FunLike F R S] [AddMonoidHomClass F R S] (g : F) {s : Set γ} (hs : s.Finite) (f : γ → R) :
    g (∑ᶠ x ∈ s, f x) = ∑ᶠ x ∈ s, g (f x) :=
  (AddMonoidHom.ofClass g).map_finsum_mem f hs

private lemma finsum_subset_eq_finsum_powerset {γ M : Type*} [AddCommMonoid M]
    (E : Set γ) (f : Set γ → M) :
    (∑ᶠ S : {S : Set γ // S ⊆ E}, f S.1) = ∑ᶠ S ∈ 𝒫 E, f S :=
  finsum_subtype_eq_finsum_cond (f := f) (· ⊆ E)

private lemma finsum_isNBC_eq_finsum_mem {γ : Type*} [LinearOrder γ] (N : _root_.Matroid γ)
    {M : Type*} [AddCommMonoid M] (f : Set γ → M) :
    (∑ᶠ I : {I : Set γ // N.IsNBC I}, f I.1) = ∑ᶠ I ∈ {I | N.IsNBC I}, f I :=
  finsum_subtype_eq_finsum_cond (f := f) N.IsNBC

private lemma rk_add_nullity_of_subset {M : _root_.Matroid α} [M.Finite] {S : Set α}
    (hS : S ⊆ M.E) :
    M.rk S + M.nullity S = S.ncard := by
  have hsub : S ∩ M.E = S := inter_eq_self_of_subset_left hS
  simpa [hsub] using M.rk_add_nullity (X := S) (hsub.symm ▸ M.set_finite S hS)

/-- The arithmetic Tutte polynomial of a trivial arithmetic matroid equals the ordinary matroid
Tutte polynomial. -/
@[simp] theorem tuttePoly_trivial (M : _root_.Matroid α) [M.Finite] :
    (trivial M).tuttePoly = M.tuttePoly := by
  rw [tuttePoly_def, _root_.Matroid.tuttePoly_def]
  congr 1
  ext S
  simp [trivial_toMatroid, trivial_mult]

/-- **Whitney duality for the arithmetic Tutte polynomial**:
$M_{A^*}(x, y) = M_A(y, x)$. -/
theorem dual_tuttePoly (A : ArithmeticMatroid α) :
    A.dual.tuttePoly = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) A.tuttePoly := by
  rw [tuttePoly_eq_finsum_powerset, tuttePoly_eq_finsum_powerset, dual_toMatroid, dual_ground,
    map_finsum_mem_of_finite (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1))
      A.toMatroid.ground_finite.powerset]
  refine finsum_mem_eq_of_bijOn (fun S ↦ A.toMatroid.E \ S)
    ⟨fun _ _ ↦ sdiff_subset, fun S₁ hS₁ S₂ hS₂ (h : A.toMatroid.E \ S₁ = A.toMatroid.E \ S₂) ↦ by
      rw [← sdiff_sdiff_cancel_left hS₁, h, sdiff_sdiff_cancel_left hS₂],
      fun T hT ↦ ⟨A.toMatroid.E \ T, sdiff_subset, sdiff_sdiff_cancel_left hT⟩⟩ fun S hS ↦ ?_
  rw [dual_mult, A.toMatroid.dual_corank_eq_nullity_compl hS,
    A.toMatroid.dual_nullity_eq_corank_compl hS]
  simp only [map_mul, map_pow, map_sub, map_one, map_natCast, MvPolynomial.rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- Isomorphic arithmetic matroids have identical arithmetic Tutte polynomials. -/
theorem Iso.tuttePoly_eq {A : ArithmeticMatroid α} {B : ArithmeticMatroid β} (e : A.Iso B) :
    A.tuttePoly = B.tuttePoly := by
  rw [tuttePoly_eq_finsum_powerset, tuttePoly_eq_finsum_powerset]
  have hbij : BijOn e.toMatroidIso.image (𝒫 A.toMatroid.E) (𝒫 B.toMatroid.E) :=
    ⟨fun _ _ ↦ e.toMatroidIso.image_subset_ground _,
      fun _ hS₁ _ hS₂ h ↦ by
        rw [← e.toMatroidIso.symm_image_image hS₁, h, e.toMatroidIso.symm_image_image hS₂],
      fun T hT ↦ ⟨e.toMatroidIso.symm.image T, e.toMatroidIso.symm.image_subset_ground T,
        e.toMatroidIso.image_symm_image hT⟩⟩
  refine finsum_mem_eq_of_bijOn e.toMatroidIso.image hbij fun S hS ↦ ?_
  rw [e.mult_image S hS, e.toMatroidIso.corank_image hS, e.toMatroidIso.nullity_image hS]

/-- Specialization of the arithmetic Tutte polynomial at `(1 - t, 0)`:
`(-1)^r(A) * M_A(1 - t, 0) = ∑_{S ⊆ E} m(S) * (-1)^|S| * t^{r(A) - r(S)}`. -/
theorem eval_tuttePoly_one_sub_zero (A : ArithmeticMatroid α) :
    (-1 : Polynomial ℤ) ^ A.toMatroid.rank *
        MvPolynomial.aeval ![1 - Polynomial.X, (0 : Polynomial ℤ)] A.tuttePoly =
      ∑ᶠ S : {S : Set α // S ⊆ A.toMatroid.E},
        (A.mult S.1 : Polynomial ℤ) * (-1 : Polynomial ℤ) ^ S.1.ncard *
          Polynomial.X ^ A.toMatroid.corank S.1 := by
  rw [tuttePoly_eq_finsum_powerset,
    finsum_subset_eq_finsum_powerset A.toMatroid.E
      (fun S ↦ (A.mult S : Polynomial ℤ) * (-1 : Polynomial ℤ) ^ S.ncard *
        Polynomial.X ^ A.toMatroid.corank S),
    map_finsum_mem_of_finite (MvPolynomial.aeval ![1 - Polynomial.X, (0 : Polynomial ℤ)])
      A.toMatroid.ground_finite.powerset,
    mul_finsum_mem]
  refine finsum_mem_congr rfl fun S hS ↦ ?_
  simp only [map_mul, map_pow, map_sub, map_one, map_natCast, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_sub_cancel_left,
    zero_sub]
  have hnegX : (-Polynomial.X : Polynomial ℤ) ^ A.toMatroid.corank S =
      (-1 : Polynomial ℤ) ^ A.toMatroid.corank S * Polynomial.X ^ A.toMatroid.corank S := by
    rw [show (-Polynomial.X : Polynomial ℤ) = (-1) * Polynomial.X by ring, mul_pow]
  have h1 := A.toMatroid.rk_add_corank S
  have h2 := rk_add_nullity_of_subset hS
  have hsign : (-1 : Polynomial ℤ) ^ A.toMatroid.rank *
      (-1 : Polynomial ℤ) ^ A.toMatroid.corank S *
      (-1 : Polynomial ℤ) ^ A.toMatroid.nullity S = (-1 : Polynomial ℤ) ^ S.ncard := by
    rw [← pow_add, ← pow_add,
      show A.toMatroid.rank + A.toMatroid.corank S + A.toMatroid.nullity S =
        S.ncard + 2 * A.toMatroid.corank S by omega,
      pow_add, pow_mul]
    simp
  rw [← hsign, hnegX]
  ring

/-- Evaluation of the arithmetic Tutte polynomial at `(1, 0)`:
`(-1)^r(A) * M_A(1, 0) = ∑_{S ⊆ E, r(S) = r(A)} m(S) * (-1)^|S|`. -/
theorem eval_tuttePoly_one_zero (A : ArithmeticMatroid α) :
    (-1 : ℤ) ^ A.toMatroid.rank * MvPolynomial.eval ![1, 0] A.tuttePoly =
      ∑ᶠ S : {S : Set α // S ⊆ A.toMatroid.E},
        if A.toMatroid.rk S.1 = A.toMatroid.rank then
          (A.mult S.1 : ℤ) * (-1 : ℤ) ^ S.1.ncard
        else 0 := by
  have h0 := congrArg (Polynomial.eval 0) (eval_tuttePoly_one_sub_zero A)
  have hcomp : (Polynomial.evalRingHom (0 : ℤ)).comp
      (MvPolynomial.aeval ![1 - Polynomial.X, (0 : Polynomial ℤ)] :
        MvPolynomial (Fin 2) ℤ →ₐ[ℤ] Polynomial ℤ).toRingHom =
      MvPolynomial.eval ![1, 0] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; fin_cases i <;> simp
  have hlhs : Polynomial.eval 0 ((-1 : Polynomial ℤ) ^ A.toMatroid.rank *
      MvPolynomial.aeval ![1 - Polynomial.X, (0 : Polynomial ℤ)] A.tuttePoly) =
      (-1 : ℤ) ^ A.toMatroid.rank * MvPolynomial.eval ![1, 0] A.tuttePoly := by
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one]
    congr 1
    exact DFunLike.congr_fun hcomp A.tuttePoly
  rw [hlhs] at h0
  rw [h0,
    finsum_subset_eq_finsum_powerset A.toMatroid.E
      (fun S ↦ (A.mult S : Polynomial ℤ) * (-1 : Polynomial ℤ) ^ S.ncard *
        Polynomial.X ^ A.toMatroid.corank S),
    finsum_subset_eq_finsum_powerset A.toMatroid.E
      (fun S ↦ if A.toMatroid.rk S = A.toMatroid.rank then
        (A.mult S : ℤ) * (-1 : ℤ) ^ S.ncard else 0),
    ← Polynomial.coe_evalRingHom,
    map_finsum_mem_of_finite (Polynomial.evalRingHom (0 : ℤ))
      A.toMatroid.ground_finite.powerset]
  refine finsum_mem_congr rfl fun S _ ↦ ?_
  rw [Polynomial.coe_evalRingHom]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_natCast, Polynomial.eval_X, zero_pow_eq]
  have hiff : A.toMatroid.corank S = 0 ↔ A.toMatroid.rk S = A.toMatroid.rank := by
    have h1 := A.toMatroid.rk_add_corank S
    omega
  simp only [hiff]
  split_ifs <;> simp

end TuttePoly

/-! ### 2. Poset Characteristic Polynomial and Moci's Theorem -/

section PosetCharPoly

variable {L : Type*} [Fintype L] [PartialOrder L] [OrderBot L] [LocallyFiniteOrder L]
  [DecidableEq L]

/-- The characteristic polynomial of a finite poset `L` with bottom element `⊥`, rank function
`rkL : L → ℕ`, and ambient dimension `n : ℕ`:
`χ_L(t) = ∑_{W ∈ L} μ(⊥, W) * t^(n - rkL W)`. -/
@[expose] noncomputable def posetCharPoly (rkL : L → ℕ) (n : ℕ) : Polynomial ℤ :=
  ∑ W : L, (IncidenceAlgebra.mu ℤ (⊥ : L) W : Polynomial ℤ) * Polynomial.X ^ (n - rkL W)

/-- Unfolding equation for `PaperLib.Matroid.ArithmeticMatroid.posetCharPoly`. -/
lemma posetCharPoly_def (rkL : L → ℕ) (n : ℕ) :
    posetCharPoly rkL n =
      ∑ W : L, (IncidenceAlgebra.mu ℤ (⊥ : L) W : Polynomial ℤ) * Polynomial.X ^ (n - rkL W) :=
  rfl

private lemma finsum_powerset_neg_one_pow {α : Type*} {s : Set α} (hs : s.Finite) :
    ∑ᶠ S ∈ 𝒫 s, (-1 : ℤ) ^ S.ncard = if s = ∅ then 1 else 0 := by
  by_cases hEmpty : s = ∅
  · subst hEmpty; rw [powerset_empty, finsum_mem_singleton, ncard_empty, pow_zero, ite_eq_left rfl]
  · rw [ite_eq_right hEmpty]
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
    have hpart : 𝒫 s = 𝒫 (s \ {x}) ∪ (insert x '' 𝒫 (s \ {x})) := by
      ext S; simp only [mem_powerset_iff, mem_union, mem_image]
      by_cases hxS : x ∈ S
      · refine ⟨fun hSs ↦ Or.inr ⟨S \ {x}, sdiff_subset_sdiff_left hSs,
          by rw [insert_sdiff_singleton, insert_eq_of_mem hxS]⟩, ?_⟩
        rintro (hS | ⟨T, hT, rfl⟩)
        · exact ((hS hxS).2 rfl).elim
        · exact insert_subset hx (hT.trans sdiff_subset)
      · refine ⟨fun hSs ↦ Or.inl (subset_sdiff_singleton hSs hxS), ?_⟩
        rintro (hS | ⟨T, _, rfl⟩)
        · exact hS.trans sdiff_subset
        · exact (hxS (mem_insert x T)).elim
    have hdisj : Disjoint (𝒫 (s \ {x})) (insert x '' 𝒫 (s \ {x})) :=
      disjoint_iff_forall_ne.mpr fun S hS _ ⟨T, _, hEq⟩ hST ↦
        (hS (hST ▸ hEq ▸ mem_insert x T)).2 rfl
    have hinj : InjOn (insert x) (𝒫 (s \ {x})) := fun T₁ hT₁ T₂ hT₂ hEq ↦ by
      have h1 : x ∉ T₁ := fun h ↦ (hT₁ h).2 rfl
      have h2 : x ∉ T₂ := fun h ↦ (hT₂ h).2 rfl
      simpa [insert_sdiff_self_of_notMem h1, insert_sdiff_self_of_notMem h2] using
        congrArg (· \ {x}) hEq
    rw [hpart, finsum_mem_union hdisj hs.sdiff.powerset (hs.sdiff.powerset.image _),
      finsum_mem_image hinj]
    have hneg : ∀ T ∈ 𝒫 (s \ {x}), (-1 : ℤ) ^ (insert x T).ncard = -((-1 : ℤ) ^ T.ncard) := by
      intro T hT
      have hxT : x ∉ T := fun h ↦ (hT h).2 rfl
      rw [ncard_insert_of_notMem hxT (hs.sdiff.subset hT), pow_succ]; ring
    rw [finsum_mem_congr rfl hneg,
      finsum_mem_eq_finite_toFinset_sum _ hs.sdiff.powerset,
      finsum_mem_eq_finite_toFinset_sum _ hs.sdiff.powerset,
      Finset.sum_neg_distrib, add_neg_cancel]

omit [Fintype L] in
/-- **Möbius formula for layered posets** (Moci 2012):
given a finite ground set `E : Set α`, a locally finite poset `L` with bottom, a map
`layers : Set α → Finset L`, and an incidence relation `contains : L → α → Prop` such that
`(∀ e ∈ S, contains W e) ↔ ∃! W' ∈ layers S, W' ≤ W` for every `W : L` and `S ⊆ E`, and
`(∀ e ∈ E, ¬ contains W e) ↔ W = ⊥`, if moreover every `W' ∈ layers S` with `W' ≤ W` satisfies
`∀ e ∈ S, contains W e` (automatically true for connected components of subtorus intersections),
the Möbius value `μ(⊥, W)` equals `∑_{S ⊆ E, W ∈ layers S} (-1)^|S|`. -/
theorem mu_bot_eq_finsum_layers {α : Type*} {E : Set α} (hE : E.Finite)
    (layers : Set α → Finset L) (contains : L → α → Prop)
    (hcover : ∀ W : L, ∀ S ⊆ E,
      ((∀ e ∈ S, contains W e) → ∃! W' ∈ layers S, W' ≤ W) ∧
      (∀ W' ∈ layers S, W' ≤ W → ∀ e ∈ S, contains W e))
    (hbot : ∀ W : L, (∀ e ∈ E, ¬ contains W e) ↔ W = ⊥)
    (W : L) :
    IncidenceAlgebra.mu ℤ (⊥ : L) W =
      ∑ᶠ S : {S : Set α // S ⊆ E}, if W ∈ layers S.1 then (-1 : ℤ) ^ S.1.ncard else 0 := by
  classical
  let f : L → ℤ := fun V ↦
    ∑ᶠ S ∈ 𝒫 E, if V ∈ layers S then (-1 : ℤ) ^ S.ncard else 0
  let g : L → ℤ := fun V ↦ if V = ⊥ then 1 else 0
  have hzeta : ∀ V : L, g V = ∑ V' ∈ Finset.Iic V, f V' := by
    intro V
    have hsum_comm : ∑ V' ∈ Finset.Iic V, f V' =
        ∑ᶠ S ∈ 𝒫 E, ∑ V' ∈ Finset.Iic V,
          if V' ∈ layers S then (-1 : ℤ) ^ S.ncard else 0 := by
      simp only [f]
      rw [finsum_mem_eq_finite_toFinset_sum _ hE.powerset]
      trans ∑ V' ∈ Finset.Iic V, ∑ S ∈ hE.powerset.toFinset,
          if V' ∈ layers S then (-1 : ℤ) ^ S.ncard else 0
      · refine Finset.sum_congr rfl fun V' _ ↦ ?_
        rw [finsum_mem_eq_finite_toFinset_sum _ hE.powerset]
      · exact Finset.sum_comm
    rw [hsum_comm]
    have hinner : ∀ S ∈ 𝒫 E,
        (∑ V' ∈ Finset.Iic V, if V' ∈ layers S then (-1 : ℤ) ^ S.ncard else 0) =
          if S ⊆ {e ∈ E | contains V e} then (-1 : ℤ) ^ S.ncard else 0 := by
      intro S (hSE : S ⊆ E)
      have hsub_iff : S ⊆ {e ∈ E | contains V e} ↔ ∀ e ∈ S, contains V e :=
        ⟨fun h e he ↦ (h he).2, fun h e he ↦ ⟨hSE he, h e he⟩⟩
      by_cases hcont : ∀ e ∈ S, contains V e
      · rw [ite_eq_left (hsub_iff.mpr hcont)]
        obtain ⟨W', ⟨hW'mem, hW'le⟩, huniq⟩ := (hcover V S hSE).1 hcont
        rw [Finset.sum_eq_single W']
        · rw [ite_eq_left hW'mem]
        · intro U hU hUW'
          rw [ite_eq_right]
          intro hUmem
          exact hUW' (huniq U ⟨hUmem, Finset.mem_Iic.mp hU⟩)
        · intro hnot; exact (hnot (Finset.mem_Iic.mpr hW'le)).elim
      · rw [ite_eq_right (mt hsub_iff.mp hcont)]
        refine Finset.sum_eq_zero fun U hU ↦ ?_
        rw [ite_eq_right]
        intro hUmem
        exact hcont ((hcover V S hSE).2 U hUmem (Finset.mem_Iic.mp hU))
    rw [finsum_mem_congr rfl hinner]
    have hsplit : ∀ S ∈ 𝒫 E,
        (if S ⊆ {e ∈ E | contains V e} then (-1 : ℤ) ^ S.ncard else 0) =
          if S ∈ 𝒫 {e ∈ E | contains V e} then (-1 : ℤ) ^ S.ncard else 0 := fun _ _ ↦ rfl
    rw [finsum_mem_congr rfl hsplit]
    have hpow_sub : 𝒫 {e ∈ E | contains V e} ⊆ 𝒫 E :=
      fun S (hS : S ⊆ _) ↦ hS.trans fun _ h ↦ h.1
    have hrest : ∑ᶠ S ∈ 𝒫 E \ 𝒫 {e ∈ E | contains V e},
        (if S ∈ 𝒫 {e ∈ E | contains V e} then (-1 : ℤ) ^ S.ncard else 0) = 0 :=
      finsum_mem_eq_zero_of_forall_eq_zero fun _ hS ↦ ite_eq_right hS.2
    have hsub_sum : ∑ᶠ S ∈ 𝒫 {e ∈ E | contains V e},
        (if S ∈ 𝒫 {e ∈ E | contains V e} then (-1 : ℤ) ^ S.ncard else 0) =
        ∑ᶠ S ∈ 𝒫 {e ∈ E | contains V e}, (-1 : ℤ) ^ S.ncard :=
      finsum_mem_congr rfl fun _ hS ↦ ite_eq_left hS
    rw [← finsum_mem_add_sdiff hpow_sub hE.powerset, hsub_sum, hrest, add_zero,
      finsum_powerset_neg_one_pow (hE.subset (sep_subset _ _))]
    have heq_empty : ({e ∈ E | contains V e} = ∅) ↔ (V = ⊥) := by
      rw [← hbot V, eq_empty_iff_forall_notMem]
      simp only [mem_sep_iff, not_and]
    by_cases hV : V = ⊥
    · rw [heq_empty.mpr hV]; simp [g, hV]
    · simp only [g, ite_eq_right hV, ite_eq_right (mt heq_empty.mp hV)]
  have hinv := (IncidenceAlgebra.moebius_inversion_bot_iff (α := L) (M := ℤ)).mp hzeta W
  have hsum_bot : ∑ V ∈ Finset.Iic W, IncidenceAlgebra.mu ℤ V W * g V =
      IncidenceAlgebra.mu ℤ (⊥ : L) W := by
    rw [Finset.sum_eq_single (⊥ : L)]
    · simp [g]
    · intro V _ hV
      simp [g, hV]
    · intro hnot
      exact (hnot (Finset.mem_Iic.mpr bot_le)).elim
  simp only [smul_eq_mul] at hinv
  rw [hsum_bot] at hinv
  rw [← hinv, finsum_subset_eq_finsum_powerset E
    (fun S ↦ if W ∈ layers S then (-1 : ℤ) ^ S.ncard else 0)]

/-- **Moci's Characteristic Polynomial Theorem**:
given an arithmetic matroid `A` and a finite poset `L` with bottom, rank function `rkL : L → ℕ`,
layer map `layers : Set α → Finset L`, and incidence `contains : L → α → Prop` satisfying the layer
axioms `(layers S).card = A.mult S` and `rkL W = A.toMatroid.rk S` for `W ∈ layers S`,
the poset characteristic polynomial satisfies
`posetCharPoly rkL n = X^(n - A.toMatroid.rank) * ((-1)^A.toMatroid.rank * M_A(1 - X, 0))`. -/
theorem posetCharPoly_eq_arithTutte {α : Type*} (A : ArithmeticMatroid α)
    (rkL : L → ℕ) (n : ℕ) (hrank : A.toMatroid.rank ≤ n)
    (layers : Set α → Finset L) (contains : L → α → Prop)
    (hcard : ∀ S ⊆ A.toMatroid.E, (layers S).card = A.mult S)
    (hrk : ∀ S ⊆ A.toMatroid.E, ∀ W ∈ layers S, rkL W = A.toMatroid.rk S)
    (hcover : ∀ W : L, ∀ S ⊆ A.toMatroid.E,
      ((∀ e ∈ S, contains W e) → ∃! W' ∈ layers S, W' ≤ W) ∧
      (∀ W' ∈ layers S, W' ≤ W → ∀ e ∈ S, contains W e))
    (hbot : ∀ W : L, (∀ e ∈ A.toMatroid.E, ¬ contains W e) ↔ W = ⊥) :
    posetCharPoly rkL n =
      Polynomial.X ^ (n - A.toMatroid.rank) *
        ((-1 : Polynomial ℤ) ^ A.toMatroid.rank *
          MvPolynomial.aeval ![1 - Polynomial.X, (0 : Polynomial ℤ)] A.tuttePoly) := by
  classical
  rw [posetCharPoly_def, eval_tuttePoly_one_sub_zero]
  have hmu : ∀ W : L,
      (IncidenceAlgebra.mu ℤ (⊥ : L) W : Polynomial ℤ) * Polynomial.X ^ (n - rkL W) =
        ∑ᶠ S ∈ 𝒫 A.toMatroid.E,
          if W ∈ layers S then (-1 : Polynomial ℤ) ^ S.ncard * Polynomial.X ^ (n - rkL W)
          else 0 := by
    intro W
    have hmuZ := mu_bot_eq_finsum_layers A.toMatroid.ground_finite layers contains hcover hbot W
    rw [finsum_subset_eq_finsum_powerset A.toMatroid.E
      (fun S ↦ if W ∈ layers S then (-1 : ℤ) ^ S.ncard else 0)] at hmuZ
    rw [hmuZ]
    change (Int.castRingHom (Polynomial ℤ))
        (∑ᶠ S ∈ 𝒫 A.toMatroid.E, if W ∈ layers S then (-1 : ℤ) ^ S.ncard else 0) *
        Polynomial.X ^ (n - rkL W) = _
    rw [map_finsum_mem_of_finite (Int.castRingHom (Polynomial ℤ))
        A.toMatroid.ground_finite.powerset,
      finsum_mem_mul]
    refine finsum_mem_congr rfl fun S _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hmu]
  rw [finsum_subset_eq_finsum_powerset A.toMatroid.E
    (fun S ↦ (A.mult S : Polynomial ℤ) * (-1 : Polynomial ℤ) ^ S.ncard *
      Polynomial.X ^ A.toMatroid.corank S),
    mul_finsum_mem]
  have hswap :
      ∑ W : L, ∑ᶠ S ∈ 𝒫 A.toMatroid.E,
        (if W ∈ layers S then
          (-1 : Polynomial ℤ) ^ S.ncard * Polynomial.X ^ (n - rkL W)
        else 0) =
      ∑ᶠ S ∈ 𝒫 A.toMatroid.E, ∑ W : L,
        if W ∈ layers S then (-1 : Polynomial ℤ) ^ S.ncard * Polynomial.X ^ (n - rkL W) else 0 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ A.toMatroid.ground_finite.powerset]
    trans ∑ W : L, ∑ S ∈ A.toMatroid.ground_finite.powerset.toFinset,
        if W ∈ layers S then (-1 : Polynomial ℤ) ^ S.ncard * Polynomial.X ^ (n - rkL W) else 0
    · refine Finset.sum_congr rfl fun W _ ↦ ?_
      rw [finsum_mem_eq_finite_toFinset_sum _ A.toMatroid.ground_finite.powerset]
    · exact Finset.sum_comm
  rw [hswap]
  refine finsum_mem_congr rfl fun S (hS : S ⊆ A.toMatroid.E) ↦ ?_
  have hterm : ∀ W ∈ layers S,
      (-1 : Polynomial ℤ) ^ S.ncard * Polynomial.X ^ (n - rkL W) =
        (-1 : Polynomial ℤ) ^ S.ncard * Polynomial.X ^ (n - A.toMatroid.rk S) := by
    intro W hW
    rw [hrk S hS W hW]
  rw [← Finset.sum_filter (p := (· ∈ layers S)),
    show Finset.univ.filter (· ∈ layers S) = layers S by ext W; simp,
    Finset.sum_congr rfl hterm, Finset.sum_const, hcard S hS, nsmul_eq_mul]
  have hle : A.toMatroid.rk S ≤ A.toMatroid.rank := A.toMatroid.rk_le_rank S
  have hexp : n - A.toMatroid.rk S = (n - A.toMatroid.rank) + A.toMatroid.corank S := by
    rw [A.toMatroid.corank_def]; omega
  rw [hexp, pow_add]
  ring

/-- When `A.toMatroid.rank = n`, Moci's theorem simplifies directly to
`posetCharPoly rkL n = (-1) ^ n * M_A(1 - X, 0)`. -/
theorem posetCharPoly_eq_arithTutte_of_rank_eq {α : Type*} (A : ArithmeticMatroid α)
    (rkL : L → ℕ) (n : ℕ) (hrank : A.toMatroid.rank = n)
    (layers : Set α → Finset L) (contains : L → α → Prop)
    (hcard : ∀ S ⊆ A.toMatroid.E, (layers S).card = A.mult S)
    (hrk : ∀ S ⊆ A.toMatroid.E, ∀ W ∈ layers S, rkL W = A.toMatroid.rk S)
    (hcover : ∀ W : L, ∀ S ⊆ A.toMatroid.E,
      ((∀ e ∈ S, contains W e) → ∃! W' ∈ layers S, W' ≤ W) ∧
      (∀ W' ∈ layers S, W' ≤ W → ∀ e ∈ S, contains W e))
    (hbot : ∀ W : L, (∀ e ∈ A.toMatroid.E, ¬ contains W e) ↔ W = ⊥) :
    posetCharPoly rkL n =
      (-1 : Polynomial ℤ) ^ n *
        MvPolynomial.aeval ![1 - Polynomial.X, (0 : Polynomial ℤ)] A.tuttePoly := by
  have h := posetCharPoly_eq_arithTutte A rkL n hrank.le layers contains hcard hrk hcover hbot
  simpa [hrank] using h

/-- Evaluation of Moci's theorem at `t = 0`: when `A.toMatroid.rank = n`,
`(posetCharPoly rkL n).eval 0 = (-1)^n * M_A(1, 0)`. -/
theorem eval_zero_posetCharPoly_eq_arithTutte {α : Type*} (A : ArithmeticMatroid α)
    (rkL : L → ℕ) (n : ℕ) (hrank : A.toMatroid.rank = n)
    (layers : Set α → Finset L) (contains : L → α → Prop)
    (hcard : ∀ S ⊆ A.toMatroid.E, (layers S).card = A.mult S)
    (hrk : ∀ S ⊆ A.toMatroid.E, ∀ W ∈ layers S, rkL W = A.toMatroid.rk S)
    (hcover : ∀ W : L, ∀ S ⊆ A.toMatroid.E,
      ((∀ e ∈ S, contains W e) → ∃! W' ∈ layers S, W' ≤ W) ∧
      (∀ W' ∈ layers S, W' ≤ W → ∀ e ∈ S, contains W e))
    (hbot : ∀ W : L, (∀ e ∈ A.toMatroid.E, ¬ contains W e) ↔ W = ⊥) :
    (posetCharPoly rkL n).eval 0 =
      (-1 : ℤ) ^ n * MvPolynomial.eval ![1, 0] A.tuttePoly := by
  have h := congrArg (Polynomial.eval 0)
    (posetCharPoly_eq_arithTutte_of_rank_eq A rkL n hrank layers contains hcard hrk hcover hbot)
  have hcomp : (Polynomial.evalRingHom (0 : ℤ)).comp
      (MvPolynomial.aeval ![1 - Polynomial.X, (0 : Polynomial ℤ)] :
        MvPolynomial (Fin 2) ℤ →ₐ[ℤ] Polynomial ℤ).toRingHom =
      MvPolynomial.eval ![1, 0] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; fin_cases i <;> simp
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one] at h
  exact h.trans (congrArg ((-1 : ℤ) ^ n * ·) (DFunLike.congr_fun hcomp A.tuttePoly))

/-! ### 3. The No-Broken-Circuit (NBC) Formula for Layers -/

private lemma rk_restrict_eq_of_subset {α : Type*} {M : _root_.Matroid α} {R S : Set α}
    (hSR : S ⊆ R) : (M ↾ R).rk S = M.rk S :=
  M.restrict_rk_eq hSR

omit [Fintype L] in
/-- **NBC formula for a single layer `W`**:
Suppose `[LinearOrder α]`, and let `E_W := {e ∈ A.toMatroid.E | contains W e}` be the set of
elements containing `W`. If `W ∈ layers S` holds for `S ⊆ E_W` if and only if
`A.toMatroid.rk S = rkL W`, and `(A.toMatroid ↾ E_W).rank = rkL W`, then
`μ(⊥, W)` equals the evaluation `((A.toMatroid ↾ E_W).charPoly).eval 0`, which by Whitney's
broken-circuit theorem (`_root_.Matroid.charPoly_eq_finsum_isNBC`) equals
`(-1)^(rkL W) * #{I ⊆ E_W | (A.toMatroid ↾ E_W).IsNBC I ∧ I.ncard = rkL W}`. -/
theorem mu_bot_eq_neg_one_pow_card_nbc {α : Type*} [LinearOrder α] (A : ArithmeticMatroid α)
    (layers : Set α → Finset L) (contains : L → α → Prop)
    (rkL : L → ℕ)
    (hcover : ∀ W : L, ∀ S ⊆ A.toMatroid.E,
      ((∀ e ∈ S, contains W e) → ∃! W' ∈ layers S, W' ≤ W) ∧
      (∀ W' ∈ layers S, W' ≤ W → ∀ e ∈ S, contains W e))
    (hbot : ∀ W : L, (∀ e ∈ A.toMatroid.E, ¬ contains W e) ↔ W = ⊥)
    (W : L)
    (hW_iff : ∀ S ⊆ {e ∈ A.toMatroid.E | contains W e},
      W ∈ layers S ↔ A.toMatroid.rk S = rkL W)
    (hW_rank : (A.toMatroid ↾ {e ∈ A.toMatroid.E | contains W e}).rank = rkL W) :
    IncidenceAlgebra.mu ℤ (⊥ : L) W =
      (-1 : ℤ) ^ rkL W *
        ∑ᶠ I : {I : Set α // (A.toMatroid ↾ {e ∈ A.toMatroid.E | contains W e}).IsNBC I},
          if (I : Set α).ncard = rkL W then (1 : ℤ) else 0 := by
  classical
  let EW := {e ∈ A.toMatroid.E | contains W e}
  let MW := A.toMatroid ↾ EW
  have hEW_sub : EW ⊆ A.toMatroid.E := fun _ h ↦ h.1
  have hMW_fin : MW.Finite := ⟨A.toMatroid.ground_finite.subset hEW_sub⟩
  have hmu := mu_bot_eq_finsum_layers A.toMatroid.ground_finite layers contains hcover hbot W
  rw [finsum_subset_eq_finsum_powerset A.toMatroid.E
    (fun S ↦ if W ∈ layers S then (-1 : ℤ) ^ S.ncard else 0)] at hmu
  -- Terms with `¬ S ⊆ EW` vanish since `W ∈ layers S` forces `S ⊆ EW` by `hcover`.
  have hvanish : ∀ S ∈ 𝒫 A.toMatroid.E \ 𝒫 EW,
      (if W ∈ layers S then (-1 : ℤ) ^ S.ncard else 0) = 0 := by
    rintro S ⟨hSE, hnotEW⟩
    rw [ite_eq_right]
    intro hWmem
    apply hnotEW
    intro e heS
    exact ⟨hSE heS, (hcover W S hSE).2 W hWmem le_rfl e heS⟩
  have hpow_sub : 𝒫 EW ⊆ 𝒫 A.toMatroid.E := fun S hS ↦ hS.trans hEW_sub
  have hmu_EW : IncidenceAlgebra.mu ℤ (⊥ : L) W =
      ∑ᶠ S ∈ 𝒫 EW, if MW.rk S = rkL W then (-1 : ℤ) ^ S.ncard else 0 := by
    rw [hmu, ← finsum_mem_add_sdiff hpow_sub A.toMatroid.ground_finite.powerset,
      finsum_mem_eq_zero_of_forall_eq_zero hvanish, add_zero]
    refine finsum_mem_congr rfl fun S (hSEW : S ⊆ EW) ↦ ?_
    have hrk : MW.rk S = A.toMatroid.rk S := rk_restrict_eq_of_subset hSEW
    simp only [hW_iff S hSEW, hrk]
  -- Compare with `MW.charPoly.eval 0` and apply `_root_.Matroid.charPoly_eq_finsum_isNBC`.
  have hchar0 : MW.charPoly.eval 0 =
      ∑ᶠ S ∈ 𝒫 EW, if MW.rk S = rkL W then (-1 : ℤ) ^ S.ncard else 0 := by
    rw [_root_.Matroid.charPoly_def,
      finsum_subset_eq_finsum_powerset MW.E
        (fun S ↦ (-1 : Polynomial ℤ) ^ S.ncard * Polynomial.X ^ MW.corank S),
      restrict_ground_eq, ← Polynomial.coe_evalRingHom,
      map_finsum_mem_of_finite (Polynomial.evalRingHom (0 : ℤ))
        (A.toMatroid.ground_finite.subset hEW_sub).powerset]
    refine finsum_mem_congr rfl fun S _ ↦ ?_
    rw [Polynomial.coe_evalRingHom]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_X, zero_pow_eq]
    have hiff : MW.corank S = 0 ↔ MW.rk S = rkL W := by
      have h1 := MW.rk_add_corank S
      rw [hW_rank] at h1
      omega
    simp only [hiff]
    split_ifs <;> simp
  have hnbc := congrArg (Polynomial.eval 0) (_root_.Matroid.charPoly_eq_finsum_isNBC (M := MW))
  rw [hchar0, ← hmu_EW] at hnbc
  rw [hnbc, hW_rank,
    finsum_isNBC_eq_finsum_mem MW
      (fun I ↦ (-1 : Polynomial ℤ) ^ I.ncard * Polynomial.X ^ (rkL W - I.ncard)),
    finsum_isNBC_eq_finsum_mem MW (fun I ↦ if I.ncard = rkL W then (1 : ℤ) else 0),
    mul_finsum_mem]
  have hfinNBC : {I : Set α | MW.IsNBC I}.Finite :=
    hMW_fin.ground_finite.powerset.subset fun _ hI ↦ hI.subset_ground
  rw [← Polynomial.coe_evalRingHom,
    map_finsum_mem_of_finite (Polynomial.evalRingHom (0 : ℤ)) hfinNBC]
  refine finsum_mem_congr rfl fun I (hI : MW.IsNBC I) ↦ ?_
  rw [Polynomial.coe_evalRingHom]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_X, zero_pow_eq]
  have hI_le : I.ncard ≤ rkL W := by
    rw [← hW_rank, ← hI.indep.rk_eq_ncard]
    exact MW.rk_le_rank I
  have hiff : rkL W - I.ncard = 0 ↔ I.ncard = rkL W := by omega
  simp only [hiff]
  split_ifs with hcard
  · rw [hcard, mul_one]
  · simp

/-- **Global NBC identity for top-rank layers**:
if `A.toMatroid.rank = n` and every layer `W : L` of rank `rkL W = n` satisfies the hypotheses of
`mu_bot_eq_neg_one_pow_card_nbc`, then `(-1)^n * M_A(1, 0) = (posetCharPoly rkL n).eval 0`, which
equals `(-1)^n * ∑_{W : rkL W = n} #{I ⊆ E_W | (A.toMatroid ↾ E_W).IsNBC I ∧ I.ncard = n}`. -/
theorem eval_zero_posetCharPoly_eq_sum_nbc {α : Type*} [LinearOrder α]
    (A : ArithmeticMatroid α) (rkL : L → ℕ) (n : ℕ) (hrk_le : ∀ W : L, rkL W ≤ n)
    (layers : Set α → Finset L) (contains : L → α → Prop)
    (hcover : ∀ W : L, ∀ S ⊆ A.toMatroid.E,
      ((∀ e ∈ S, contains W e) → ∃! W' ∈ layers S, W' ≤ W) ∧
      (∀ W' ∈ layers S, W' ≤ W → ∀ e ∈ S, contains W e))
    (hbot : ∀ W : L, (∀ e ∈ A.toMatroid.E, ¬ contains W e) ↔ W = ⊥)
    (hW_iff : ∀ W : L, rkL W = n →
      ∀ S ⊆ {e ∈ A.toMatroid.E | contains W e}, W ∈ layers S ↔ A.toMatroid.rk S = rkL W)
    (hW_rank : ∀ W : L, rkL W = n →
      (A.toMatroid ↾ {e ∈ A.toMatroid.E | contains W e}).rank = rkL W) :
    (posetCharPoly rkL n).eval 0 =
      (-1 : ℤ) ^ n *
        ∑ W : L, if rkL W = n then
          ∑ᶠ I : {I : Set α // (A.toMatroid ↾ {e ∈ A.toMatroid.E | contains W e}).IsNBC I},
            if (I : Set α).ncard = n then (1 : ℤ) else 0
        else 0 := by
  classical
  rw [posetCharPoly_def, ← Polynomial.coe_evalRingHom,
    map_sum (Polynomial.evalRingHom (0 : ℤ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_intCast, Int.cast_id,
    Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hWn : rkL W = n
  · rw [ite_eq_left hWn, hWn, Nat.sub_self, pow_zero, mul_one,
      mu_bot_eq_neg_one_pow_card_nbc A layers contains rkL hcover hbot W (hW_iff W hWn)
        (hW_rank W hWn),
      hWn]
  · have hpos : 0 < n - rkL W := Nat.sub_pos_of_lt (lt_of_le_of_ne (hrk_le W) hWn)
    rw [ite_eq_right hWn, zero_pow hpos.ne', mul_zero, mul_zero]

end PosetCharPoly

end ArithmeticMatroid

end PaperLib.Matroid
