module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.Defs

import PaperLib.LinearAlgebra.Projective.Kaplansky
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.RingTheory.Idempotents.Projective

/-!
# Projective-Free Rings and $2 \times 2$ Idempotent Diagonalization

A commutative ring $R$ is **projective-free** (`PaperLib.Ring.IsProjectiveFree R`) if every
finitely generated projective $R$-module is free over $R$. By Kaplansky's finite free summand
theorem (`Module.Projective.free_of_finite_of_isLocalRing`), every commutative local ring is
projective-free. Over any projective-free commutative ring $R$, every idempotent element is $0$ or
$1$, and every $2 \times 2$ idempotent matrix $E \in M_2(R)$ is $\mathrm{GL}_2(R)$-conjugate to $0$,
$I_2$, or $\mathrm{diag}(1, 0)$.

## Main definitions

* `PaperLib.Ring.IsProjectiveFree`: typeclass asserting that every finitely generated projective
  module over a commutative ring `R` is free.

## Main results

* `PaperLib.Ring.isProjectiveFree_def`, `PaperLib.Ring.isProjectiveFree_iff`,
  `PaperLib.Ring.IsProjectiveFree.free`: unfolding equivalences and universe-polymorphic
  elimination for projective-free commutative rings.
* `PaperLib.IsLocalRing.isProjectiveFree`: every commutative local ring is projective-free.
* `PaperLib.Ring.IsProjectiveFree.eq_zero_or_one_of_isIdempotentElem`: projective-free
  commutative rings have only trivial idempotents $0$ and $1$.
* `PaperLib.Ring.IsProjectiveFree.exists_conj_diag_of_isIdempotentElem_fin_two`: every idempotent
  $2 \times 2$ matrix over a projective-free commutative ring is $\mathrm{GL}_2(R)$-conjugate to
  $0$, $1$, or `Matrix.diagonal ![1, 0]`.
* `PaperLib.Ring.isProjectiveFree_zmod_four`, `PaperLib.Ring.not_isProjectiveFree_rat_prod_rat`:
  positive and negative witnesses on `ZMod 4` and `ℚ × ℚ`.

## References

* P. M. Cohn, *Some remarks on the invariant basis property*, Topology **5** (1966), 215--228,
  DOI `10.1016/0040-9383(66)90006-1`.
* P. M. Cohn, *Some remarks on projective-free rings*, Algebra Universalis **49** (2003),
  159--164, DOI `10.1007/s00012-003-1725-4`.
* I. Kaplansky, *Projective modules*, Ann. of Math. (2) **68** (1958), 372--377,
  DOI `10.2307/1970252`.
* T. Y. Lam, *Serre's Problem on Projective Modules*, Springer, 2006,
  DOI `10.1007/978-3-540-34575-6`.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, AMS, 2013,
  ISBN `978-0-8218-9132-2`.
-/

public section

universe u v

namespace PaperLib

namespace Ring

section Definition

variable (R : Type u) [CommRing R] in
/-- A commutative ring `R` is **projective-free** (`PaperLib.Ring.IsProjectiveFree R`) if every
finitely generated projective `R`-module is free over `R`. -/
class IsProjectiveFree : Prop where
  /-- Every finitely generated projective `R`-module in `Type u` is free over `R`. Use
  `PaperLib.Ring.IsProjectiveFree.free` for modules in an arbitrary universe. -/
  free_of_finite_of_projective :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M],
      Module.Free R M

/-- Definitional unfolding of `PaperLib.Ring.IsProjectiveFree`. -/
theorem isProjectiveFree_def (R : Type u) [CommRing R] :
    IsProjectiveFree R ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M],
        Module.Free R M :=
  ⟨fun h ↦ h.free_of_finite_of_projective, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `PaperLib.Ring.IsProjectiveFree`. -/
@[grind =]
theorem isProjectiveFree_iff {R : Type u} [CommRing R] :
    IsProjectiveFree R ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M],
        Module.Free R M :=
  isProjectiveFree_def R

/-- Universe-polymorphic elimination for `PaperLib.Ring.IsProjectiveFree`: over a projective-free
commutative ring `R`, every finitely generated projective `R`-module `M` in any universe is free
over `R`. -/
theorem IsProjectiveFree.free {R : Type u} [CommRing R] [IsProjectiveFree R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    Module.Free R M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let e : ((Fin n → R) ⧸ LinearMap.ker f) ≃ₗ[R] M := f.quotKerEquivOfSurjective hf
  have : Module.Finite R ((Fin n → R) ⧸ LinearMap.ker f) := Module.Finite.equiv e.symm
  have : Module.Projective R ((Fin n → R) ⧸ LinearMap.ker f) := Module.Projective.of_equiv e.symm
  have : Module.Free R ((Fin n → R) ⧸ LinearMap.ker f) :=
    IsProjectiveFree.free_of_finite_of_projective ((Fin n → R) ⧸ LinearMap.ker f)
  exact Module.Free.of_equiv e

end Definition

end Ring

namespace IsLocalRing

/-- Every commutative local ring is projective-free, by Kaplansky's finite free summand theorem. -/
instance (priority := 100) isProjectiveFree {R : Type u} [CommRing R] [IsLocalRing R] :
    PaperLib.Ring.IsProjectiveFree R where
  free_of_finite_of_projective _ _ _ _ _ := Module.Projective.free_of_finite_of_isLocalRing

end IsLocalRing

namespace Ring.IsProjectiveFree

section Idempotents

/-- Over a projective-free commutative ring `R`, every idempotent element equals `0` or `1`. -/
theorem eq_zero_or_one_of_isIdempotentElem {R : Type u} [CommRing R] [IsProjectiveFree R]
    {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  classical
  let I : Ideal R := Ideal.span {e}
  have : Module.Finite R I := Module.Finite.iff_fg.mpr ⟨{e}, by simp [I]⟩
  have : Module.Projective R I := he.projective_span_singleton
  have : Module.Free R I := IsProjectiveFree.free I
  let b := Module.Free.chooseBasis R I
  rcases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex R I) with hEmpty | hNe
  · left
    have hsub : Subsingleton I := b.repr.toEquiv.subsingleton
    exact congrArg Subtype.val (Subsingleton.elim (⟨e, Ideal.subset_span rfl⟩ : I) 0)
  · right
    obtain ⟨i₀⟩ := hNe
    have hsmul : (1 - e) • b i₀ = 0 := by
      apply Subtype.ext
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (b i₀).2
      change (1 - e) * (b i₀ : R) = 0
      rw [← hr, mul_left_comm, sub_mul, one_mul, he.eq, sub_self, mul_zero]
    have hrepr : b.repr ((1 - e) • b i₀) i₀ = 1 - e := by
      simp [b]
    rw [hsmul, map_zero, Finsupp.zero_apply] at hrepr
    exact (sub_eq_zero.mp hrepr.symm).symm

private def glOfLinearEquiv {R : Type*} [CommRing R] (φ : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) :
    Matrix.GeneralLinearGroup (Fin 2) R where
  val := LinearMap.toMatrixAlgEquiv' φ.toLinearMap
  inv := LinearMap.toMatrixAlgEquiv' φ.symm.toLinearMap
  val_inv := by
    rw [← map_mul, Module.End.mul_eq_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, ← Module.End.one_eq_id, map_one]
  inv_val := by
    rw [← map_mul, Module.End.mul_eq_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, ← Module.End.one_eq_id, map_one]

/-- Every idempotent $2 \times 2$ matrix over a projective-free commutative ring `R` is
`Matrix.GeneralLinearGroup (Fin 2) R`-conjugate to `0`, `1`, or `Matrix.diagonal ![1, 0]`. -/
theorem exists_conj_diag_of_isIdempotentElem_fin_two {R : Type u} [CommRing R]
    [IsProjectiveFree R] {E : Matrix (Fin 2) (Fin 2) R} (hE : IsIdempotentElem E) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) R,
      (P.1 * E * P⁻¹.1 = 0 ∨ P.1 * E * P⁻¹.1 = 1 ∨ P.1 * E * P⁻¹.1 = Matrix.diagonal ![1, 0]) := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnon
  · exact ⟨1, Or.inl (Subsingleton.elim _ _)⟩
  let T : Module.End R (Fin 2 → R) := Matrix.toLinAlgEquiv' E
  have hT : IsIdempotentElem T := by
    rw [IsIdempotentElem, ← map_mul, hE.eq]
  let P₁ : Submodule R (Fin 2 → R) := LinearMap.range T
  let P₂ : Submodule R (Fin 2 → R) := LinearMap.ker T
  have hcompl : IsCompl P₁ P₂ := LinearMap.IsIdempotentElem.isCompl hT
  let eProd : (P₁ × P₂) ≃ₗ[R] (Fin 2 → R) := Submodule.prodEquivOfIsCompl P₁ P₂ hcompl
  have : Module.Finite R (P₁ × P₂) := Module.Finite.equiv eProd.symm
  have : Module.Finite R P₁ :=
    Module.Finite.of_surjective (LinearMap.fst R P₁ P₂) LinearMap.fst_surjective
  have : Module.Finite R P₂ :=
    Module.Finite.of_surjective (LinearMap.snd R P₁ P₂) LinearMap.snd_surjective
  have : Module.Projective R P₁ :=
    Module.Projective.of_split P₁.subtype (P₁.projectionOnto P₂ hcompl) (by ext x; simp)
  have : Module.Projective R P₂ :=
    Module.Projective.of_split P₂.subtype (P₂.projectionOnto P₁ hcompl.symm) (by ext x; simp)
  have : Module.Free R P₁ := IsProjectiveFree.free P₁
  have : Module.Free R P₂ := IsProjectiveFree.free P₂
  let b₁ := Module.Free.chooseBasis R P₁
  let b₂ := Module.Free.chooseBasis R P₂
  let _ : Fintype (Module.Free.ChooseBasisIndex R P₁) :=
    Fintype.ofFinite (Module.Free.ChooseBasisIndex R P₁)
  let _ : Fintype (Module.Free.ChooseBasisIndex R P₂) :=
    Fintype.ofFinite (Module.Free.ChooseBasisIndex R P₂)
  let n₁ := Fintype.card (Module.Free.ChooseBasisIndex R P₁)
  let n₂ := Fintype.card (Module.Free.ChooseBasisIndex R P₂)
  let e₁Fin : P₁ ≃ₗ[R] (Fin n₁ → R) :=
    b₁.equivFun.trans (LinearEquiv.funCongrLeft R R (Fintype.equivFin _).symm)
  let e₂Fin : P₂ ≃ₗ[R] (Fin n₂ → R) :=
    b₂.equivFun.trans (LinearEquiv.funCongrLeft R R (Fintype.equivFin _).symm)
  let eSum : ((Fin n₁ → R) × (Fin n₂ → R)) ≃ₗ[R] (Fin (n₁ + n₂) → R) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) R R).symm.trans
      (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)
  let eTot : (Fin (n₁ + n₂) → R) ≃ₗ[R] (Fin 2 → R) :=
    eSum.symm.trans ((e₁Fin.symm.prodCongr e₂Fin.symm).trans eProd)
  have hsum : n₁ + n₂ = 2 := InvariantBasisNumber.eq_of_fin_equiv eTot
  have hn : (n₁ = 0 ∧ n₂ = 2) ∨ (n₁ = 2 ∧ n₂ = 0) ∨ (n₁ = 1 ∧ n₂ = 1) := by omega
  rcases hn with ⟨hn₁, _⟩ | ⟨_, hn₂⟩ | ⟨hn₁, hn₂⟩
  · refine ⟨1, Or.inl ?_⟩
    have hcard0 : IsEmpty (Module.Free.ChooseBasisIndex R P₁) :=
      Fintype.card_eq_zero_iff.mp hn₁
    have hsub₁ : Subsingleton P₁ := b₁.repr.toEquiv.subsingleton
    have hE0 : E = 0 := by
      apply Matrix.toLinAlgEquiv'.injective
      rw [map_zero]
      exact LinearMap.ext fun v ↦
        congrArg Subtype.val (Subsingleton.elim (⟨T v, ⟨v, rfl⟩⟩ : P₁) 0)
    simp [hE0]
  · refine ⟨1, Or.inr (Or.inl ?_)⟩
    have hcard0 : IsEmpty (Module.Free.ChooseBasisIndex R P₂) :=
      Fintype.card_eq_zero_iff.mp hn₂
    have hsub₂ : Subsingleton P₂ := b₂.repr.toEquiv.subsingleton
    have hP₂bot : P₂ = ⊥ := (Submodule.eq_bot_iff P₂).mpr fun x hx ↦
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : P₂) 0)
    have hP₁top : P₁ = ⊤ := by
      have hsup := hcompl.sup_eq_top
      rwa [hP₂bot, sup_bot_eq] at hsup
    have hE1 : E = 1 := by
      apply Matrix.toLinAlgEquiv'.injective
      rw [map_one]
      refine LinearMap.ext fun v ↦ ?_
      have hv : v ∈ P₁ := hP₁top ▸ Submodule.mem_top
      exact (LinearMap.IsIdempotentElem.mem_range_iff hT).mp hv
    simp [hE1]
  · let e₁ : P₁ ≃ₗ[R] R :=
      (e₁Fin.trans (LinearEquiv.funCongrLeft R R (finCongr hn₁).symm)).trans
        (LinearEquiv.funUnique (Fin 1) R R)
    let e₂ : P₂ ≃ₗ[R] R :=
      (e₂Fin.trans (LinearEquiv.funCongrLeft R R (finCongr hn₂).symm)).trans
        (LinearEquiv.funUnique (Fin 1) R R)
    let φ : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) :=
      eProd.symm.trans ((e₁.prodCongr e₂).trans (LinearEquiv.finTwoArrow R R).symm)
    let P : Matrix.GeneralLinearGroup (Fin 2) R := glOfLinearEquiv φ
    refine ⟨P, Or.inr (Or.inr ?_)⟩
    have hconj : P.1 * E * P⁻¹.1 =
        LinearMap.toMatrixAlgEquiv' (φ.toLinearMap ∘ₗ T ∘ₗ φ.symm.toLinearMap) := by
      have hP1 : P.1 = LinearMap.toMatrixAlgEquiv' φ.toLinearMap := rfl
      have hPinv : P⁻¹.1 = LinearMap.toMatrixAlgEquiv' φ.symm.toLinearMap := rfl
      have hE' : E = LinearMap.toMatrixAlgEquiv' T :=
        (LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' E).symm
      rw [hP1, hPinv, hE', ← map_mul, ← map_mul]
      rfl
    have hφ0 : φ.symm (Pi.single 0 1) = (e₁.symm 1 : Fin 2 → R) := by
      simp [φ, eProd, LinearEquiv.finTwoArrow]
    have hφ1 : φ.symm (Pi.single 1 1) = (e₂.symm 1 : Fin 2 → R) := by
      simp [φ, eProd, LinearEquiv.finTwoArrow]
    have hT0 : (φ.toLinearMap ∘ₗ T ∘ₗ φ.symm.toLinearMap) (Pi.single 0 1) = Pi.single 0 1 := by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hφ0, (LinearMap.IsIdempotentElem.mem_range_iff hT).mp (e₁.symm 1).2, ← hφ0,
        φ.apply_symm_apply]
    have hT1 : (φ.toLinearMap ∘ₗ T ∘ₗ φ.symm.toLinearMap) (Pi.single 1 1) = 0 := by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hφ1, LinearMap.mem_ker.mp (e₂.symm 1).2, map_zero]
    rw [hconj]
    ext i j
    rw [LinearMap.toMatrixAlgEquiv'_apply]
    fin_cases i <;> fin_cases j <;> simp [hT0, hT1]

end Idempotents

end Ring.IsProjectiveFree

namespace Ring

section Witnesses

/-- The local Artinian ring `ZMod 4` is projective-free. -/
theorem isProjectiveFree_zmod_four : IsProjectiveFree (ZMod 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsLocalRing (ZMod 4) := inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))
  exact inferInstance

/-- The commutative product ring `ℚ × ℚ` is not projective-free, witnessed by the nontrivial
idempotent `(1, 0)`. -/
theorem not_isProjectiveFree_rat_prod_rat : ¬ IsProjectiveFree (ℚ × ℚ) := by
  intro h
  rcases IsProjectiveFree.eq_zero_or_one_of_isIdempotentElem (e := ((1 : ℚ), (0 : ℚ)))
      (by simp [IsIdempotentElem]) with h0 | h1
  · exact one_ne_zero (congrArg Prod.fst h0)
  · exact zero_ne_one (congrArg Prod.snd h1)

end Witnesses

end Ring

end PaperLib
