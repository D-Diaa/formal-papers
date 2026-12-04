module

public import PaperLib.LinearAlgebra.FiniteBilinearModule.Subquotient
public import PaperLib.LinearAlgebra.FiniteBilinearModule.WeilOperator
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rational isotropic induction and small-length leaves for finite quadratic modules

For a finite quadratic module `(A, q)` and `a ∈ ℚ/ℤ`, `normGradedSubspace A a ⊆ (A → ℚ)` is the
rational subspace supported on `{x ∈ A | q(x) = a}`. For each quadratically isotropic subgroup
`H ≤ A`, `isotropicIndRat A H hH : (H⊥ / H → ℚ) →ₗ[ℚ] (A → ℚ)` pulls back functions along
`H⊥ ↠ H⊥ / H` and extends by zero outside `H⊥`. It preserves the norm grading, agrees with complex
isotropic induction `WeilOperator.isotropicInd` under `ℚ ↪ ℂ`, and satisfies transitivity along
`orthogonalQuotientTowerIsometry`.

Writing `A[p] := pTorsion A p` (with its canonical `ZMod p`-module structure) and
`pLength A p := dim_{ZMod p} A[p]`, we establish:
1. **Two-dimensional isotropic spanning**: for a 2-dimensional isotropic `ZMod p`-subspace
   `I ≤ A[p]` orthogonal to `μ ∈ A`, `(p : ℚ) • δ_μ` is the difference of `isotropicIndRat`
   images of point masses along the `p + 1` lines of `I` and the `p` cosets of one line in `I`.
2. **Large-length isotropic induction spanning**: if `p ≠ 2` is prime with `6 ≤ A.pLength p`, or
   `p = 2` with `7 ≤ A.pLength 2`, or `p = 2` with `6 ≤ A.pLength 2` and `2 • q = 0` on `A[2]`,
   then `normGradedSubspace A a` is spanned over `ℚ` by images of `isotropicIndRat` from order-`p`
   quadratically isotropic subgroups.
3. **Small-length leaves**: for every nondegenerate finite quadratic module `A` and `a ∈ ℚ/ℤ`,
   `normGradedSubspace A a` is spanned by images of `isotropicIndRat A H hH` over isotropic
   subgroups `H ≤ A` whose orthogonal quotient satisfies `HasSmallPrimaryLengths`.

## Main declarations

* `TauCeti.FiniteQuadraticModule.normGradedSubspace`, `normGradedSubspace_def`,
  `mem_normGradedSubspace_iff`, `single_mem_normGradedSubspace`: norm-graded rational subspace.
* `TauCeti.FiniteQuadraticModule.isotropicIndRat`, `isotropicIndRatGraded`,
  `isotropicIndRat_single`, `isotropicIndRat_mem_normGradedSubspace`,
  `ratCast_isotropicIndRat_eq_isotropicInd`, `isotropicIndRat_comp_isotropicIndRat`: rational
  isotropic induction, coset-sum formula, complex compatibility, and tower transitivity.
* `TauCeti.FiniteQuadraticModule.pTorsion`, `pLength`, `card_pTorsion_eq_pow_pLength`,
  `pLength_eq_zero_of_not_dvd_card`, `two_nsmul_quadratic_eq_zero_iff_pairing_self_eq_zero`:
  `p`-torsion `ZMod p`-vector space, `p`-length, and `2`-torsion polar norm criterion.
* `TauCeti.FiniteQuadraticModule.single_mem_iSup_isotropicIndRat_of_two_dim_isotropic`,
  `normGradedSubspace_eq_iSup_isotropicIndRat_of_odd_prime`,
  `normGradedSubspace_eq_iSup_isotropicIndRat_of_two`: 2-dimensional and large-length spanning.
* `TauCeti.FiniteQuadraticModule.HasSmallPrimaryLengths`, `Isometry.hasSmallPrimaryLengths_iff`,
  `normGradedSubspace_eq_iSup_isotropicIndRat_hasSmallPrimaryLengths`: small-length leaf predicate,
  isometry invariance, and spanning by small-length orthogonal quotients.
* `TauCeti.FiniteQuadraticModule.hasSmallPrimaryLengths_zmodStandard_two`,
  `hasSmallPrimaryLengths_pi_six_zmodStandard_two`,
  `not_hasSmallPrimaryLengths_pi_three_hyperbolic_zmod_two`,
  `exists_nontrivial_hasSmallPrimaryLengths_dichotomy`: nontrivial positive, negative, and boundary
  witnesses.
-/

public section

namespace TauCeti.FiniteQuadraticModule

universe u

/-! ## Norm-graded rational function space and isotropic induction -/

section NormGradedAndInduction

variable (A : FiniteQuadraticModule.{u})

/-- The norm-graded rational subspace of `A → ℚ` supported on `{x ∈ A | A.quadratic x = a}`. -/
def normGradedSubspace (a : AddCircle (1 : ℚ)) : Submodule ℚ (A → ℚ) where
  carrier := {f : A → ℚ | ∀ x, f x ≠ 0 → A.quadratic x = a}
  add_mem' {f g} hf hg x hx := by
    by_cases hfx : f x = 0
    · exact hg x (by simpa [hfx] using hx)
    · exact hf x hfx
  zero_mem' _ hx := absurd rfl hx
  smul_mem' _ {_} hf x hx := hf x (right_ne_zero_of_mul hx)

/-- Defining membership characterization of `normGradedSubspace`. -/
theorem normGradedSubspace_def (a : AddCircle (1 : ℚ)) (f : A → ℚ) :
    f ∈ A.normGradedSubspace a ↔ ∀ x, f x ≠ 0 → A.quadratic x = a := Iff.rfl

@[simp, grind =]
theorem mem_normGradedSubspace_iff (a : AddCircle (1 : ℚ)) (f : A → ℚ) :
    f ∈ A.normGradedSubspace a ↔ ∀ x, f x ≠ 0 → A.quadratic x = a := Iff.rfl

/-- A rational point mass `Pi.single μ 1` belongs to `normGradedSubspace A a` when `q(μ) = a`. -/
theorem single_mem_normGradedSubspace [DecidableEq A] {a : AddCircle (1 : ℚ)} {μ : A}
    (hμ : A.quadratic μ = a) : Pi.single μ (1 : ℚ) ∈ A.normGradedSubspace a := fun x hx ↦ by
  by_cases h : x = μ
  · exact h ▸ hμ
  · rw [Pi.single_eq_of_ne h] at hx; exact absurd rfl hx

/-- Rational isotropic induction `Ind_H^A : (H⊥ / H → ℚ) →ₗ[ℚ] (A → ℚ)`, pulling back along
`H⊥ ↠ H⊥ / H` and extending by zero outside `H⊥`. -/
noncomputable def isotropicIndRat (H : AddSubgroup A) (hH : A.IsIsotropic H) :
    (A.orthogonalQuotient H hH → ℚ) →ₗ[ℚ] (A → ℚ) where
  toFun f x :=
    @dite ℚ (x ∈ A.toFiniteBilinearModule.orthogonalComplement H) (Classical.propDecidable _)
      (fun hx ↦ f (A.orthogonalQuotientMk H hH ⟨x, hx⟩)) (fun _ ↦ 0)
  map_add' _ _ := funext fun x ↦ by
    by_cases hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H <;> simp [hx]
  map_smul' _ _ := funext fun x ↦ by
    by_cases hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H <;> simp [hx]

/-- Explicit piecewise formula defining `isotropicIndRat`. -/
theorem isotropicIndRat_def (H : AddSubgroup A) (hH : A.IsIsotropic H)
    (f : A.orthogonalQuotient H hH → ℚ) (x : A) :
    A.isotropicIndRat H hH f x =
      @dite ℚ (x ∈ A.toFiniteBilinearModule.orthogonalComplement H) (Classical.propDecidable _)
        (fun hx ↦ f (A.orthogonalQuotientMk H hH ⟨x, hx⟩)) (fun _ ↦ 0) := by rfl

@[simp, grind =]
theorem isotropicIndRat_apply_of_mem (H : AddSubgroup A) (hH : A.IsIsotropic H)
    (f : A.orthogonalQuotient H hH → ℚ) {x : A}
    (hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H) :
    A.isotropicIndRat H hH f x = f (A.orthogonalQuotientMk H hH ⟨x, hx⟩) := by
  rw [isotropicIndRat_def, dite_eq_left hx]

@[simp, grind =]
theorem isotropicIndRat_apply_of_notMem (H : AddSubgroup A) (hH : A.IsIsotropic H)
    (f : A.orthogonalQuotient H hH → ℚ) {x : A}
    (hx : x ∉ A.toFiniteBilinearModule.orthogonalComplement H) :
    A.isotropicIndRat H hH f x = 0 := by
  rw [isotropicIndRat_def, dite_eq_right hx]

private theorem isotropicIndRat_single_apply {A : FiniteQuadraticModule.{u}}
    (H : AddSubgroup A) (hH : A.IsIsotropic H) [DecidableEq (A.orthogonalQuotient H hH)]
    (μ : A.toFiniteBilinearModule.orthogonalComplement H) (x : A) :
    A.isotropicIndRat H hH (Pi.single (A.orthogonalQuotientMk H hH μ) (1 : ℚ)) x =
      @ite ℚ (x - (μ : A) ∈ H) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H
  · rw [A.isotropicIndRat_apply_of_mem H hH _ hx, Pi.single_apply]
    by_cases hsub : x - (μ : A) ∈ H
    · simp [(A.orthogonalQuotientMk_eq_iff H hH ⟨x, hx⟩ μ).mpr hsub, hsub]
    · simp [mt (A.orthogonalQuotientMk_eq_iff H hH ⟨x, hx⟩ μ).mp hsub, hsub]
  · rw [A.isotropicIndRat_apply_of_notMem H hH _ hx]
    have hnot : x - (μ : A) ∉ H := fun hmem ↦ hx <| by
      rw [show x = (μ : A) + (x - (μ : A)) by abel]
      exact (A.toFiniteBilinearModule.orthogonalComplement H).add_mem μ.2
        (hH.le_orthogonalComplement A hmem)
    simp [hnot]

/-- Rational isotropic induction maps a point mass at `π_H(μ)` (`μ ∈ H⊥`) to the coset sum
`∑ h : H, Pi.single (μ + h) 1`. -/
theorem isotropicIndRat_single [DecidableEq A] {H : AddSubgroup A} [Fintype H]
    (hH : A.IsIsotropic H) [DecidableEq (A.orthogonalQuotient H hH)]
    (μ : A.toFiniteBilinearModule.orthogonalComplement H) :
    A.isotropicIndRat H hH (Pi.single (A.orthogonalQuotientMk H hH μ) (1 : ℚ)) =
      ∑ h : H, Pi.single ((μ : A) + h) (1 : ℚ) := by
  classical
  funext x
  rw [Finset.sum_apply, isotropicIndRat_single_apply]
  by_cases hsub : x - (μ : A) ∈ H
  · rw [show (@ite ℚ (x - (μ : A) ∈ H) (Classical.propDecidable _) 1 0) = 1 by simp [hsub]]
    let h₀ : H := ⟨x - (μ : A), hsub⟩
    rw [Finset.sum_eq_single h₀
      (fun h _ hh ↦ Pi.single_eq_of_ne (M := fun _ : A ↦ ℚ)
        (fun heq ↦ hh <| Subtype.ext <| by simpa [h₀] using eq_sub_of_add_eq' heq.symm) 1)
      (fun h ↦ absurd (Finset.mem_univ h₀) h)]
    simp [h₀, add_sub_cancel]
  · rw [show (@ite ℚ (x - (μ : A) ∈ H) (Classical.propDecidable _) 1 0) = 0 by simp [hsub]]
    exact (Finset.sum_eq_zero fun h _ ↦ Pi.single_eq_of_ne (M := fun _ : A ↦ ℚ)
      (fun heq ↦ hsub <| by rw [heq, add_sub_cancel_left]; exact h.2) 1).symm

/-- Rational isotropic induction preserves the norm-graded subspace `normGradedSubspace · a`. -/
theorem isotropicIndRat_mem_normGradedSubspace (H : AddSubgroup A) (hH : A.IsIsotropic H)
    {a : AddCircle (1 : ℚ)} {f : A.orthogonalQuotient H hH → ℚ}
    (hf : f ∈ (A.orthogonalQuotient H hH).normGradedSubspace a) :
    A.isotropicIndRat H hH f ∈ A.normGradedSubspace a := fun x hx ↦ by
  by_cases hmem : x ∈ A.toFiniteBilinearModule.orthogonalComplement H
  · rw [isotropicIndRat_apply_of_mem A H hH f hmem] at hx
    simpa [A.orthogonalQuotient_quadratic_mk H hH ⟨x, hmem⟩] using hf _ hx
  · rw [isotropicIndRat_apply_of_notMem A H hH f hmem] at hx; exact absurd rfl hx

/-- Restricted rational isotropic induction between norm-graded subspaces. -/
noncomputable def isotropicIndRatGraded (H : AddSubgroup A) (hH : A.IsIsotropic H)
    (a : AddCircle (1 : ℚ)) :
    (A.orthogonalQuotient H hH).normGradedSubspace a →ₗ[ℚ] A.normGradedSubspace a :=
  (A.isotropicIndRat H hH).restrict fun _ hf ↦ A.isotropicIndRat_mem_normGradedSubspace H hH hf

/-- Defining formula for `isotropicIndRatGraded`. -/
theorem isotropicIndRatGraded_def (H : AddSubgroup A) (hH : A.IsIsotropic H)
    (a : AddCircle (1 : ℚ)) (f : (A.orthogonalQuotient H hH).normGradedSubspace a) :
    (A.isotropicIndRatGraded H hH a f : A → ℚ) = A.isotropicIndRat H hH f.1 := by rfl

@[simp, grind =]
theorem isotropicIndRatGraded_apply (H : AddSubgroup A) (hH : A.IsIsotropic H)
    (a : AddCircle (1 : ℚ)) (f : (A.orthogonalQuotient H hH).normGradedSubspace a) (x : A) :
    (A.isotropicIndRatGraded H hH a f : A → ℚ) x = A.isotropicIndRat H hH f.1 x := by rfl

/-- Rational isotropic induction agrees with `WeilOperator.isotropicInd` under `ℚ ↪ ℂ`. -/
theorem ratCast_isotropicIndRat_eq_isotropicInd (H : AddSubgroup A) (hH : A.IsIsotropic H)
    (f : A.orthogonalQuotient H hH → ℚ) (x : A) :
    (A.isotropicIndRat H hH f x : ℂ) = A.isotropicInd hH (fun q ↦ (f q : ℂ)) x := by
  by_cases hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H
  · rw [A.isotropicIndRat_apply_of_mem H hH f hx, A.isotropicInd_apply_of_mem hH _ hx]
  · rw [A.isotropicIndRat_apply_of_notMem H hH f hx, A.isotropicInd_apply_of_notMem hH _ hx,
      Rat.cast_zero]

/-- **Transitivity of rational isotropic induction** along `orthogonalQuotientTowerIsometry`. -/
theorem isotropicIndRat_comp_isotropicIndRat {H K : AddSubgroup A}
    (hH : A.IsIsotropic H) (hK : A.IsIsotropic K) (hHK : H ≤ K)
    (f : A.orthogonalQuotient K hK → ℚ) :
    A.isotropicIndRat H hH
      ((A.orthogonalQuotient H hH).isotropicIndRat
        ((K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
          (A.orthogonalQuotientMk H hH))
        (hK.map_orthogonalQuotientMk hH)
        (f ∘ orthogonalQuotientTowerIsometry hH hK hHK)) =
      A.isotropicIndRat K hK f := by
  set Kbar := (K.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)).map
    (A.orthogonalQuotientMk H hH)
  set hKbar := hK.map_orthogonalQuotientMk hH
  funext x
  by_cases hxK : x ∈ A.toFiniteBilinearModule.orthogonalComplement K
  · have hxH := A.toFiniteBilinearModule.orthogonalComplement_anti hHK hxK
    have hxbar := orthogonalQuotientMk_mem_orthogonalComplement_map hH (x := ⟨x, hxH⟩) hxK
    rw [A.isotropicIndRat_apply_of_mem H hH _ hxH,
      (A.orthogonalQuotient H hH).isotropicIndRat_apply_of_mem Kbar hKbar _ hxbar,
      Function.comp_apply, orthogonalQuotientTowerIsometry_apply hH hK hHK ⟨x, hxK⟩ hxH hxbar,
      A.isotropicIndRat_apply_of_mem K hK f hxK]
  · rw [A.isotropicIndRat_apply_of_notMem K hK f hxK]
    by_cases hxH : x ∈ A.toFiniteBilinearModule.orthogonalComplement H
    · rw [A.isotropicIndRat_apply_of_mem H hH _ hxH]
      have hxbar : A.orthogonalQuotientMk H hH ⟨x, hxH⟩ ∉
          (A.orthogonalQuotient H hH).toFiniteBilinearModule.orthogonalComplement Kbar := fun hmem ↦
        hxK ((orthogonalQuotientMk_mem_map_addSubgroupOf_iff hH
          (hHK.trans (hK.le_orthogonalComplement A)) ⟨x, hxH⟩).mp <| by
            rwa [orthogonalComplement_map_orthogonalQuotientMk hH
              (hK.le_orthogonalComplement_of_le hHK)] at hmem)
      exact (A.orthogonalQuotient H hH).isotropicIndRat_apply_of_notMem Kbar hKbar _ hxbar
    · exact A.isotropicIndRat_apply_of_notMem H hH _ hxH

end NormGradedAndInduction

/-! ## `p`-torsion subgroup and `p`-length -/

section PTorsion

variable (A : FiniteQuadraticModule.{u})

/-- The `p`-torsion subgroup `A[p] = {x ∈ A | p • x = 0}` of a finite quadratic module `A`. -/
def pTorsion (p : ℕ) : AddSubgroup A where
  carrier := {x : A | p • x = 0}
  zero_mem' := nsmul_zero p
  add_mem' hx hy := by rw [Set.mem_ofPred_eq, nsmul_add, hx, hy, add_zero]
  neg_mem' hx := by rw [Set.mem_ofPred_eq, smul_neg, hx, neg_zero]

/-- Defining membership formula for `pTorsion`. -/
theorem pTorsion_def (p : ℕ) (x : A) : x ∈ A.pTorsion p ↔ p • x = 0 := Iff.rfl

@[simp, grind =]
theorem mem_pTorsion_iff (p : ℕ) (x : A) : x ∈ A.pTorsion p ↔ p • x = 0 := Iff.rfl

/-- Canonical `ZMod p`-module structure on the `p`-torsion subgroup `A.pTorsion p`. -/
instance instModuleZModPTorsion (p : ℕ) : Module (ZMod p) (A.pTorsion p) :=
  AddCommGroup.zmodModule fun x ↦ Subtype.ext ((A.mem_pTorsion_iff p x.1).mp x.2)

/-- The `p`-length of a finite quadratic module `A`, defined as `dim_{ZMod p} A[p]`. -/
noncomputable def pLength (p : ℕ) : ℕ :=
  Module.finrank (ZMod p) (A.pTorsion p)

/-- Unfolding lemma for `pLength`. -/
theorem pLength_def (p : ℕ) : A.pLength p = Module.finrank (ZMod p) (A.pTorsion p) := by rfl

/-- For a prime `p`, the cardinality of `A.pTorsion p` equals `p ^ A.pLength p`. -/
theorem card_pTorsion_eq_pow_pLength (p : ℕ) [Fact p.Prime] :
    Nat.card (A.pTorsion p) = p ^ A.pLength p := by
  have : Module.Finite (ZMod p) (A.pTorsion p) := Module.Finite.of_finite
  rw [pLength_def, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

/-- If a prime `p` does not divide `|A|`, then `A.pLength p = 0`. -/
theorem pLength_eq_zero_of_not_dvd_card {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ Nat.card A) :
    A.pLength p = 0 := by
  by_contra hne
  have hdvd : Nat.card (A.pTorsion p) ∣ Nat.card A :=
    ⟨(A.pTorsion p).index, (A.pTorsion p).index_mul_card.symm.trans (mul_comm _ _)⟩
  rw [A.card_pTorsion_eq_pow_pLength p] at hdvd
  exact hp ((dvd_pow_self p hne).trans hdvd)

/-- For every `x : A` (in particular for `x ∈ A.pTorsion 2`), `2 • A.quadratic x = 0` iff
`A.toFiniteBilinearModule.pairing x x = 0`. -/
theorem two_nsmul_quadratic_eq_zero_iff_pairing_self_eq_zero (x : A) :
    2 • A.quadratic x = 0 ↔ A.toFiniteBilinearModule.pairing x x = 0 := by
  rw [← A.polar_eq_pairing, QuadraticMap.polar_self]

/-- A quadratic isometry `e : A ≅ B` preserves `pLength` for every `p`. -/
theorem Isometry.pLength_eq {A B : FiniteQuadraticModule.{u}} (e : Isometry A B) (p : ℕ) :
    A.pLength p = B.pLength p := by
  let f : A.pTorsion p ≃+ B.pTorsion p :=
    { toFun := fun x ↦ ⟨e x.1, by rw [mem_pTorsion_iff, ← map_nsmul, x.2, map_zero]⟩
      invFun := fun y ↦ ⟨e.symm y.1, by rw [mem_pTorsion_iff, ← map_nsmul, y.2, map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1) }
  exact ({ f with map_smul' := fun c x ↦ ZMod.map_smul f.toAddMonoidHom c x } :
    A.pTorsion p ≃ₗ[ZMod p] B.pTorsion p).finrank_eq

end PTorsion

/-! ## Elementary `ZMod p` quadratic-form and spanning helpers -/

section Helpers

private noncomputable def toZModOfNsmulZero (p : ℕ) [NeZero p]
    (u : AddCircle (1 : ℚ)) (hu : p • u = 0) : ZMod p :=
  (ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero p hu).choose

private theorem toRatAddCircle_toZModOfNsmulZero (p : ℕ) [NeZero p]
    (u : AddCircle (1 : ℚ)) (hu : p • u = 0) :
    ZMod.toRatAddCircle p (toZModOfNsmulZero p u hu) = u :=
  (ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero p hu).choose_spec

private theorem toZModOfNsmulZero_eq_zero_iff (p : ℕ) [NeZero p]
    (u : AddCircle (1 : ℚ)) (hu : p • u = 0) :
    toZModOfNsmulZero p u hu = 0 ↔ u = 0 := by
  rw [← ZMod.toRatAddCircle_eq_zero p, toRatAddCircle_toZModOfNsmulZero]

private theorem zmod_smul_pTorsion_coe {A : FiniteQuadraticModule.{u}} {p : ℕ} [NeZero p]
    (c : ZMod p) (v : A.pTorsion p) : ((c • v : A.pTorsion p) : A) = c.val • (v : A) := by
  cases p with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ _ => rfl

private theorem finrank_ker_functional_ge {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (f : V →ₗ[ZMod p] ZMod p) {k : ℕ} (hk : k + 1 ≤ Module.finrank (ZMod p) V) :
    k ≤ Module.finrank (ZMod p) (LinearMap.ker f) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange : Module.finrank (ZMod p) (LinearMap.range f) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range f)
  omega

private theorem exists_three_indep {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (hdim : 3 ≤ Module.finrank K V) :
    ∃ u v w : V, ∀ c₀ c₁ c₂ : K, c₀ • u + c₁ • v + c₂ • w = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  let b := Module.finBasis K V
  refine ⟨b ⟨0, by omega⟩, b ⟨1, by omega⟩, b ⟨2, by omega⟩, fun c₀ c₁ c₂ h ↦ ?_⟩
  have h0 := congrArg (fun x ↦ b.repr x ⟨0, by omega⟩) h
  have h1 := congrArg (fun x ↦ b.repr x ⟨1, by omega⟩) h
  have h2 := congrArg (fun x ↦ b.repr x ⟨2, by omega⟩) h
  simp only [map_add, map_smul, map_zero, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.zero_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul] at h0 h1 h2
  exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩

private theorem card_sq_image_zmod_ge (p : ℕ) [Fact p.Prime] :
    p + 1 ≤ 2 * (Finset.univ.image (fun x : ZMod p ↦ x ^ 2)).card := by
  classical
  set Sq : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p ↦ x ^ 2)
  have h0Sq : (0 : ZMod p) ∈ Sq := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
  have hmaps : ∀ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x ^ 2 ∈ Sq.erase 0 := fun x hx ↦ by
    rw [Finset.mem_erase] at hx ⊢
    exact ⟨pow_ne_zero 2 hx.1, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
  have hfib : ∀ y ∈ Sq.erase 0,
      ((Finset.univ.erase (0 : ZMod p)).filter fun x ↦ x ^ 2 = y).card ≤ 2 := fun y hy ↦ by
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hy)
    refine (Finset.card_le_card (t := {x₀, -x₀}) fun x hx ↦ ?_).trans Finset.card_le_two
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (Finset.mem_filter.mp hx).2 with rfl | rfl <;> simp
  have hineq := Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfib
  rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
    Finset.card_erase_of_mem h0Sq] at hineq
  have hSqPos : 1 ≤ Sq.card := Finset.one_le_card.mpr ⟨0, h0Sq⟩
  have hpPos : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  omega

private theorem exists_isotropic_of_finrank_ge_three_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (hdim : 3 ≤ Module.finrank (ZMod p) V)
    (Q : V → ZMod p) (B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hQsmul : ∀ (c : ZMod p) (v : V), Q (c • v) = c ^ 2 * Q v)
    (hQadd : ∀ u v : V, Q (u + v) = Q u + Q v + B u v) :
    ∃ v : V, v ≠ 0 ∧ Q v = 0 := by
  classical
  have h2ne : (2 : ZMod p) ≠ 0 := fun h2 ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)))
  have hBself (x : V) : B x x = 2 * Q x := by
    have h1 := hQadd x x; rw [← two_smul (ZMod p) x, hQsmul] at h1; linear_combination -h1
  obtain ⟨u, v, w, hind⟩ := exists_three_indep hdim
  by_cases hQu : Q u = 0
  · exact ⟨u, fun hu ↦ one_ne_zero (hind 1 0 0 (by simp [hu])).1, hQu⟩
  have hBuu : B u u ≠ 0 := by rw [hBself]; exact mul_ne_zero h2ne hQu
  let α : ZMod p := B u v * (B u u)⁻¹; let β : ZMod p := B u w * (B u u)⁻¹
  let v' : V := v - α • u; let w' : V := w - β • u
  have hBuv' : B u v' = 0 := by simp [v', α, sub_eq_add_neg, mul_assoc, inv_mul_cancel₀ hBuu]
  have hBuw' : B u w' = 0 := by simp [w', β, sub_eq_add_neg, mul_assoc, inv_mul_cancel₀ hBuu]
  by_cases hQv' : Q v' = 0
  · exact ⟨v', fun hv' ↦ one_ne_zero (hind (-α) 1 0 (by
      calc (-α) • u + (1 : ZMod p) • v + (0 : ZMod p) • w = v' := by simp [v']; module
        _ = 0 := hv')).2.1, hQv'⟩
  have hBv'v' : B v' v' ≠ 0 := by rw [hBself]; exact mul_ne_zero h2ne hQv'
  let γ : ZMod p := B v' w' * (B v' v')⁻¹; let w'' : V := w' - γ • v'
  have hBuw'' : B u w'' = 0 := by simp [w'', hBuw', hBuv']
  have hBv'w'' : B v' w'' = 0 := by simp [w'', γ, sub_eq_add_neg, mul_assoc, inv_mul_cancel₀ hBv'v']
  by_cases hQw'' : Q w'' = 0
  · exact ⟨w'', fun hw'' ↦ one_ne_zero (hind (-β + γ * α) (-γ) 1 (by
      calc (-β + γ * α) • u + (-γ) • v + (1 : ZMod p) • w = w'' := by simp [w'', w', v']; module
        _ = 0 := hw'')).2.2, hQw''⟩
  set Sq : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p ↦ x ^ 2)
  set S₁ : Finset (ZMod p) := Sq.image (fun t ↦ Q u * t)
  set S₂ : Finset (ZMod p) := Sq.image (fun t ↦ -Q w'' - Q v' * t)
  have hS₁ : S₁.card = Sq.card := Finset.card_image_of_injective Sq (mul_right_injective₀ hQu)
  have hS₂ : S₂.card = Sq.card := Finset.card_image_of_injective Sq fun _ _ h ↦
    mul_left_cancel₀ hQv' (by linear_combination -h)
  have hndisj : ¬ Disjoint S₁ S₂ := fun hdisj ↦ by
    have hle : (S₁ ∪ S₂).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, ZMod.card, hS₁, hS₂] at hle
    have hge : p + 1 ≤ 2 * Sq.card := card_sq_image_zmod_ge p; omega
  obtain ⟨_, hz₁, hz₂⟩ := Finset.not_disjoint_iff.mp hndisj
  obtain ⟨_, ht₁, rfl⟩ := Finset.mem_image.mp hz₁; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht₁
  obtain ⟨_, ht₂, hy⟩ := Finset.mem_image.mp hz₂; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht₂
  refine ⟨x • u + y • v' + w'', fun hzero ↦ one_ne_zero (hind (x - y * α - β + γ * α) (y - γ) 1 (by
    calc (x - y * α - β + γ * α) • u + (y - γ) • v + (1 : ZMod p) • w
        = x • u + y • v' + w'' := by simp [w'', w', v']; module
      _ = 0 := hzero)).2.2, ?_⟩
  rw [hQadd (x • u + y • v') w'', hQadd (x • u) (y • v'), hQsmul, hQsmul]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hBuv', hBuw'', hBv'w'', mul_zero, add_zero]
  linear_combination -hy

private theorem exists_isotropic_of_finrank_ge_three_two
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    (hdim : 3 ≤ Module.finrank (ZMod 2) V)
    (Q : V → ZMod 2) (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (hQadd : ∀ u v : V, Q (u + v) = Q u + Q v + B u v) :
    ∃ v : V, v ≠ 0 ∧ Q v = 0 := by
  obtain ⟨u, v, w, hind⟩ := exists_three_indep hdim
  have h1 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  by_cases hQu : Q u = 0
  · exact ⟨u, fun h ↦ one_ne_zero (hind 1 0 0 (by simp [h])).1, hQu⟩
  by_cases hQv : Q v = 0
  · exact ⟨v, fun h ↦ one_ne_zero (hind 0 1 0 (by simp [h])).2.1, hQv⟩
  by_cases hQw : Q w = 0
  · exact ⟨w, fun h ↦ one_ne_zero (hind 0 0 1 (by simp [h])).2.2, hQw⟩
  have hQu1 := h1 _ hQu; have hQv1 := h1 _ hQv; have hQw1 := h1 _ hQw
  by_cases hBuv : B u v = 0
  · exact ⟨u + v, fun h ↦ one_ne_zero (hind 1 1 0 (by simpa using h)).1, by
      rw [hQadd, hQu1, hQv1, hBuv]; decide⟩
  by_cases hBuw : B u w = 0
  · exact ⟨u + w, fun h ↦ one_ne_zero (hind 1 0 1 (by simpa using h)).1, by
      rw [hQadd, hQu1, hQw1, hBuw]; decide⟩
  by_cases hBvw : B v w = 0
  · exact ⟨v + w, fun h ↦ one_ne_zero (hind 0 1 1 (by simpa using h)).2.1, by
      rw [hQadd, hQv1, hQw1, hBvw]; decide⟩
  refine ⟨u + v + w, fun h ↦ one_ne_zero (hind 1 1 1 (by simpa using h)).1, ?_⟩
  rw [hQadd (u + v) w, hQadd u v, map_add, LinearMap.add_apply,
    hQu1, hQv1, hQw1, h1 _ hBuv, h1 _ hBuw, h1 _ hBvw]; decide

private theorem exists_two_dim_isotropic_of_finrank_ge_five {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (hdim : 5 ≤ Module.finrank (ZMod p) V)
    (Q : V → ZMod p) (B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hQsmul : ∀ (c : ZMod p) (v : V), Q (c • v) = c ^ 2 * Q v)
    (hQadd : ∀ u v : V, Q (u + v) = Q u + Q v + B u v)
    (hBself : ∀ v : V, Q v = 0 → B v v = 0)
    (hIso3 : ∀ W : Submodule (ZMod p) V, 3 ≤ Module.finrank (ZMod p) W →
      ∃ v : W, v ≠ 0 ∧ Q v.1 = 0) :
    ∃ I : Submodule (ZMod p) V, Module.finrank (ZMod p) I = 2 ∧ ∀ x ∈ I, Q x = 0 := by
  obtain ⟨⟨v₁, _⟩, hv₁_ne, hQv₁⟩ := hIso3 ⊤ (by rw [finrank_top]; omega)
  have hv₁ : v₁ ≠ 0 := fun h ↦ hv₁_ne (Subtype.ext h)
  let W₁ : Submodule (ZMod p) V := LinearMap.ker (B v₁)
  have hW₁_dim : 4 ≤ Module.finrank (ZMod p) W₁ := finrank_ker_functional_ge (B v₁) (by omega)
  let v₁W : W₁ := ⟨v₁, LinearMap.mem_ker.mpr (hBself v₁ hQv₁)⟩
  let L₁ : Submodule (ZMod p) W₁ := Submodule.span (ZMod p) {v₁W}
  obtain ⟨W₂, hcompl⟩ := Submodule.exists_isCompl L₁
  have hL₁_dim : Module.finrank (ZMod p) L₁ = 1 :=
    finrank_span_singleton fun h ↦ hv₁ (congrArg Subtype.val h)
  have hW₂_dim : 3 ≤ Module.finrank (ZMod p) W₂ := by
    have := Submodule.finrank_add_eq_of_isCompl hcompl; omega
  obtain ⟨⟨v₂, hv₂_mem⟩, hv₂_ne, hQv₂⟩ :=
    hIso3 (W₂.map W₁.subtype) (by rw [Submodule.finrank_map_subtype_eq]; exact hW₂_dim)
  have hv₂ : v₂ ≠ 0 := fun h ↦ hv₂_ne (Subtype.ext h)
  obtain ⟨⟨w₂, hw₂_W₁⟩, hw₂_W₂, hw₂_eq⟩ := Submodule.mem_map.mp hv₂_mem
  have hBv₁v₂ : B v₁ v₂ = 0 := LinearMap.mem_ker.mp (hw₂_eq ▸ hw₂_W₁)
  have hdisj : Submodule.span (ZMod p) {v₁} ⊓ Submodule.span (ZMod p) {v₂} = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hx₁, hx₂⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
    by_cases hc : c = 0
    · simp [hc]
    · obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (Submodule.smul_mem _ c⁻¹ hx₁)
      rw [inv_smul_smul₀ hc] at hd
      have hinf : (⟨w₂, hw₂_W₁⟩ : W₁) ∈ L₁ ⊓ W₂ :=
        ⟨Submodule.mem_span_singleton.mpr ⟨d, Subtype.ext (hd.trans hw₂_eq.symm)⟩, hw₂_W₂⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hinf
      exact absurd (hw₂_eq.symm.trans (congrArg Subtype.val hinf)) hv₂
  refine ⟨Submodule.span (ZMod p) {v₁, v₂}, ?_, fun x hx ↦ ?_⟩
  · have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span (ZMod p) {v₁}) (Submodule.span (ZMod p) {v₂})
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hv₁,
      finrank_span_singleton hv₂] at hsum
    rwa [Set.insert_eq, Submodule.span_union]
  · obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hx
    rw [hQadd, hQsmul, hQsmul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      hQv₁, hQv₂, hBv₁v₂]; simp

private theorem card_zmod_line_subtype {A : FiniteQuadraticModule.{u}} {p : ℕ} [Fact p.Prime]
    {v : A.pTorsion p} (hv : v ≠ 0) :
    Nat.card ((Submodule.span (ZMod p) {v}).toAddSubgroup.map (A.pTorsion p).subtype) = p := by
  let L : Submodule (ZMod p) (A.pTorsion p) := Submodule.span (ZMod p) {v}
  have heq : Nat.card (L.toAddSubgroup.map (A.pTorsion p).subtype) = Nat.card L :=
    Nat.card_congr
      (AddSubgroup.equivMapOfInjective _ _ (A.pTorsion p).subtype_injective).symm.toEquiv
  have : Module.Finite (ZMod p) L := Module.Finite.of_finite
  rw [heq, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
    finrank_span_singleton hv, pow_one]

private theorem normGradedSubspace_le_of_forall_single {A : FiniteQuadraticModule.{u}}
    [DecidableEq A] {a : AddCircle (1 : ℚ)} {M : Submodule ℚ (A → ℚ)}
    (h : ∀ μ : A, A.quadratic μ = a → Pi.single μ (1 : ℚ) ∈ M) :
    A.normGradedSubspace a ≤ M := by
  cases nonempty_fintype A
  intro f hf
  rw [show f = ∑ x : A, f x • Pi.single x (1 : ℚ) from funext fun y ↦ by
    simp [Finset.sum_apply, Pi.single_apply]]
  refine Submodule.sum_mem M fun x _ ↦ ?_
  by_cases hfx : f x = 0
  · simp [hfx]
  · exact M.smul_mem (f x) (h x (hf x hfx))

private noncomputable def pairingFunctionalToZMod {A : FiniteQuadraticModule.{u}} {p : ℕ} [NeZero p]
    (μ : A) {W : Type*} [AddCommGroup W] [Module (ZMod p) W] (emb : W →ₗ[ZMod p] A.pTorsion p) :
    W →ₗ[ZMod p] ZMod p :=
  ({ toFun := fun v ↦ toZModOfNsmulZero p (A.toFiniteBilinearModule.pairing μ (emb v).1)
       (by rw [← map_nsmul, (emb v).2, map_zero])
     map_zero' := (toZModOfNsmulZero_eq_zero_iff p _ _).mpr (by simp)
     map_add' := fun u v ↦ by
       apply ZMod.toRatAddCircle_injective p
       rw [map_add (ZMod.toRatAddCircle p), toRatAddCircle_toZModOfNsmulZero,
         toRatAddCircle_toZModOfNsmulZero, toRatAddCircle_toZModOfNsmulZero,
         map_add emb, AddSubgroup.coe_add, map_add] } : W →+ ZMod p).toZModLinearMap p

private theorem toRatAddCircle_pairingFunctionalToZMod {A : FiniteQuadraticModule.{u}} {p : ℕ}
    [NeZero p] (μ : A) {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (emb : W →ₗ[ZMod p] A.pTorsion p) (w : W) :
    ZMod.toRatAddCircle p (pairingFunctionalToZMod μ emb w) =
      A.toFiniteBilinearModule.pairing μ (emb w).1 :=
  toRatAddCircle_toZModOfNsmulZero p _ (by rw [← map_nsmul, (emb w).2, map_zero])

private theorem mem_ker_pairingFunctionalToZMod_iff {A : FiniteQuadraticModule.{u}} {p : ℕ}
    [NeZero p] (μ : A) {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (emb : W →ₗ[ZMod p] A.pTorsion p) (w : W) :
    w ∈ LinearMap.ker (pairingFunctionalToZMod μ emb) ↔
      A.toFiniteBilinearModule.pairing μ (emb w).1 = 0 := by
  rw [LinearMap.mem_ker, ← ZMod.toRatAddCircle_eq_zero p, toRatAddCircle_pairingFunctionalToZMod]

private noncomputable def pairingToZModBilin {A : FiniteQuadraticModule.{u}} {p : ℕ} [NeZero p]
    {W : Type*} [AddCommGroup W] [Module (ZMod p) W] (emb : W →ₗ[ZMod p] A.pTorsion p) :
    W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p :=
  ({ toFun := fun u ↦ pairingFunctionalToZMod (emb u).1 emb
     map_zero' := LinearMap.ext fun v ↦ by
       apply ZMod.toRatAddCircle_injective p
       rw [LinearMap.zero_apply, map_zero, toRatAddCircle_pairingFunctionalToZMod, map_zero,
         AddSubgroup.coe_zero, FiniteBilinearModule.pairing_zero_left]
     map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
       apply ZMod.toRatAddCircle_injective p
       rw [LinearMap.add_apply, map_add (ZMod.toRatAddCircle p),
         toRatAddCircle_pairingFunctionalToZMod, toRatAddCircle_pairingFunctionalToZMod,
         toRatAddCircle_pairingFunctionalToZMod, map_add emb, AddSubgroup.coe_add,
         FiniteBilinearModule.pairing_add_left] } :
    W →+ (W →ₗ[ZMod p] ZMod p)).toZModLinearMap p

private theorem toRatAddCircle_pairingToZModBilin {A : FiniteQuadraticModule.{u}} {p : ℕ}
    [NeZero p] {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (emb : W →ₗ[ZMod p] A.pTorsion p) (u v : W) :
    ZMod.toRatAddCircle p (pairingToZModBilin emb u v) =
      A.toFiniteBilinearModule.pairing (emb u).1 (emb v).1 :=
  toRatAddCircle_pairingFunctionalToZMod (emb u).1 emb v

private theorem toZMod_quadratic_add {A : FiniteQuadraticModule.{u}} {p : ℕ} [NeZero p]
    {W : Type*} [AddCommGroup W] [Module (ZMod p) W] (emb : W →ₗ[ZMod p] A.pTorsion p)
    (hq_tor : ∀ w : W, p • A.quadratic (emb w).1 = 0) (u v : W) :
    toZModOfNsmulZero p (A.quadratic (emb (u + v)).1) (hq_tor (u + v)) =
      toZModOfNsmulZero p (A.quadratic (emb u).1) (hq_tor u) +
        toZModOfNsmulZero p (A.quadratic (emb v).1) (hq_tor v) +
        pairingToZModBilin emb u v := by
  apply ZMod.toRatAddCircle_injective p
  rw [map_add (ZMod.toRatAddCircle p), map_add (ZMod.toRatAddCircle p),
    toRatAddCircle_toZModOfNsmulZero, toRatAddCircle_toZModOfNsmulZero,
    toRatAddCircle_toZModOfNsmulZero, toRatAddCircle_pairingToZModBilin,
    map_add emb, AddSubgroup.coe_add, QuadraticMap.map_add A.quadratic, A.polar_eq_pairing]

end Helpers

/-! ## Isotropic induction spanning (two-dimensional subspace and large-length cases) -/

section Spanning

private theorem two_dim_pointwise_identity {p : ℕ} [Fact p.Prime] (c₁ c₂ : ZMod p) :
    (if c₁ = 0 ∧ c₂ = 0 then (p : ℚ) else 0) =
      (if c₁ = 0 then (1 : ℚ) else 0) + (∑ t : ZMod p, if c₂ = c₁ * t then (1 : ℚ) else 0) -
        (∑ s : ZMod p, if s = c₁ then (1 : ℚ) else 0) := by
  classical
  have hsum_s : (∑ s : ZMod p, if s = c₁ then (1 : ℚ) else 0) = 1 := by simp
  rw [hsum_s]
  by_cases hc₁ : c₁ = 0
  · by_cases hc₂ : c₂ = 0
    · simp only [hc₁, hc₂, and_self, ite_true, zero_mul]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]; ring
    · simp [hc₁, hc₂]
  · have hsum_t : (∑ t : ZMod p, if c₂ = c₁ * t then (1 : ℚ) else 0) = 1 := by
      have heq (t : ZMod p) : (c₂ = c₁ * t) ↔ (t = c₁⁻¹ * c₂) :=
        ⟨fun h ↦ by rw [h, inv_mul_cancel_left₀ hc₁], fun h ↦ by rw [h, mul_inv_cancel_left₀ hc₁]⟩
      simp_rw [heq]; simp
    simp [hc₁, hsum_t]

private theorem mem_zmod_line_iff {A : FiniteQuadraticModule.{u}} {p : ℕ} [Fact p.Prime]
    {e₁ e₂ : A.pTorsion p} (hlin : ∀ c₁ c₂ : ZMod p, c₁ • e₁ + c₂ • e₂ = 0 → c₁ = 0 ∧ c₂ = 0)
    (a₁ a₂ b₁ b₂ : ZMod p) :
    (((a₁ • e₁ + a₂ • e₂ : A.pTorsion p) : A) ∈
      (Submodule.span (ZMod p) {b₁ • e₁ + b₂ • e₂}).toAddSubgroup.map (A.pTorsion p).subtype) ↔
      ∃ r : ZMod p, a₁ = r * b₁ ∧ a₂ = r * b₂ := by
  refine ⟨fun ⟨_, hw, hweq⟩ ↦ ?_, fun ⟨r, h1, h2⟩ ↦
    ⟨r • (b₁ • e₁ + b₂ • e₂), Submodule.mem_span_singleton.mpr ⟨r, rfl⟩,
      congrArg Subtype.val (by rw [h1, h2, smul_add, smul_smul, smul_smul])⟩⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have heq : a₁ • e₁ + a₂ • e₂ = r • (b₁ • e₁ + b₂ • e₂) :=
    ((A.pTorsion p).subtype_injective hweq).symm
  have h0 := hlin (a₁ - r * b₁) (a₂ - r * b₂) (by
    calc (a₁ - r * b₁) • e₁ + (a₂ - r * b₂) • e₂
        = (a₁ • e₁ + a₂ • e₂) - r • (b₁ • e₁ + b₂ • e₂) := by module
      _ = 0 := sub_eq_zero.mpr heq)
  exact ⟨r, sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2⟩

/-- **Two-dimensional isotropic subspace spanning lemma**: if `I ≤ A.pTorsion p` is a
2-dimensional `ZMod p`-subspace whose underlying subgroup `I_sub ≤ A` is quadratically isotropic,
and `μ ∈ I_sub⊥` has `A.quadratic μ = a`, then `Pi.single μ 1` lies in the `ℚ`-span of images of
`isotropicIndRat A H hH` on `normGradedSubspace (A.orthogonalQuotient H hH) a` over order-`p`
quadratically isotropic subgroups `H ≤ A`. -/
theorem single_mem_iSup_isotropicIndRat_of_two_dim_isotropic
    (A : FiniteQuadraticModule.{u}) [DecidableEq A] {p : ℕ} [Fact p.Prime]
    {a : AddCircle (1 : ℚ)} (I : Submodule (ZMod p) (A.pTorsion p))
    (hIdim : Module.finrank (ZMod p) I = 2)
    (hIiso : A.IsIsotropic (I.toAddSubgroup.map (A.pTorsion p).subtype))
    {μ : A}
    (hμperp : μ ∈ A.toFiniteBilinearModule.orthogonalComplement
      (I.toAddSubgroup.map (A.pTorsion p).subtype))
    (hμq : A.quadratic μ = a) :
    Pi.single μ (1 : ℚ) ∈
      ⨆ (H : AddSubgroup A) (hH : A.IsIsotropic H) (_ : Nat.card H = p),
        Submodule.map (A.isotropicIndRat H hH)
          ((A.orthogonalQuotient H hH).normGradedSubspace a) := by
  classical
  have : Module.Finite (ZMod p) I := Module.Finite.of_finite
  let b : Module.Basis (Fin 2) (ZMod p) I := Module.finBasisOfFinrankEq (ZMod p) I hIdim
  let e₁ : A.pTorsion p := (b 0).1; let e₂ : A.pTorsion p := (b 1).1
  have hlin : ∀ c₁ c₂ : ZMod p, c₁ • e₁ + c₂ • e₂ = 0 → c₁ = 0 ∧ c₂ = 0 := fun c₁ c₂ h ↦ by
    have hI0 : c₁ • b 0 + c₂ • b 1 = 0 := Subtype.ext h
    have h0 := congrArg (fun x ↦ b.repr x 0) hI0; have h1 := congrArg (fun x ↦ b.repr x 1) hI0
    simp only [map_add, map_smul, map_zero, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.zero_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul] at h0 h1
    exact ⟨by simpa using h0, by simpa using h1⟩
  let Isub : AddSubgroup A := I.toAddSubgroup.map (A.pTorsion p).subtype
  let mkLine : A.pTorsion p → AddSubgroup A := fun v ↦
    (Submodule.span (ZMod p) {v}).toAddSubgroup.map (A.pTorsion p).subtype
  have hLine_le (v : A.pTorsion p) (hv : v ∈ I) : mkLine v ≤ Isub :=
    AddSubgroup.map_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
  let H₀ := mkLine e₂
  have hH₀_le : H₀ ≤ Isub := hLine_le e₂ (b 1).2
  have hH₀_iso : A.IsIsotropic H₀ := IsIsotropic.mono A hIiso hH₀_le
  have hH₀_card : Nat.card H₀ = p :=
    card_zmod_line_subtype fun h ↦ one_ne_zero (hlin 0 1 (by simp [h])).2
  let Ht : ZMod p → AddSubgroup A := fun t ↦ mkLine (e₁ + t • e₂)
  have hHt_le (t : ZMod p) : Ht t ≤ Isub := hLine_le _ (I.add_mem (b 0).2 (I.smul_mem t (b 1).2))
  have hHt_iso (t : ZMod p) : A.IsIsotropic (Ht t) := IsIsotropic.mono A hIiso (hHt_le t)
  have hHt_card (t : ZMod p) : Nat.card (Ht t) = p :=
    card_zmod_line_subtype fun h ↦ one_ne_zero (hlin 1 t (by simpa using h)).1
  have hμ_H₀ := A.toFiniteBilinearModule.orthogonalComplement_anti hH₀_le hμperp
  have hμ_Ht (t : ZMod p) := A.toFiniteBilinearModule.orthogonalComplement_anti (hHt_le t) hμperp
  have hs_Isub (s : ZMod p) : ((s • e₁ : A.pTorsion p) : A) ∈ Isub :=
    AddSubgroup.mem_map.mpr ⟨s • e₁, I.smul_mem s (b 0).2, rfl⟩
  have hμs_H₀ (s : ZMod p) :
      μ + ((s • e₁ : A.pTorsion p) : A) ∈ A.toFiniteBilinearModule.orthogonalComplement H₀ :=
    (A.toFiniteBilinearModule.orthogonalComplement H₀).add_mem hμ_H₀
      (A.toFiniteBilinearModule.orthogonalComplement_anti hH₀_le
        (hIiso.le_orthogonalComplement A (hs_Isub s)))
  have hμs_q (s : ZMod p) : A.quadratic (μ + ((s • e₁ : A.pTorsion p) : A)) = a := by
    rw [QuadraticMap.map_add A.quadratic, A.polar_eq_pairing,
      (A.isIsotropic_def.mp hIiso) _ (hs_Isub s),
      (A.toFiniteBilinearModule.mem_orthogonalComplement_iff Isub μ).mp hμperp _ (hs_Isub s),
      add_zero, add_zero, hμq]
  set M := ⨆ (H : AddSubgroup A) (hH : A.IsIsotropic H) (_ : Nat.card H = p),
    Submodule.map (A.isotropicIndRat H hH) ((A.orthogonalQuotient H hH).normGradedSubspace a)
  let g₀ := A.isotropicIndRat H₀ hH₀_iso
    (Pi.single (A.orthogonalQuotientMk H₀ hH₀_iso ⟨μ, hμ_H₀⟩) (1 : ℚ))
  let gt (t : ZMod p) := A.isotropicIndRat (Ht t) (hHt_iso t)
    (Pi.single (A.orthogonalQuotientMk (Ht t) (hHt_iso t) ⟨μ, hμ_Ht t⟩) (1 : ℚ))
  let hs (s : ZMod p) := A.isotropicIndRat H₀ hH₀_iso
    (Pi.single (A.orthogonalQuotientMk H₀ hH₀_iso ⟨μ + ((s • e₁ : A.pTorsion p) : A), hμs_H₀ s⟩)
      (1 : ℚ))
  have hmem_s (H : AddSubgroup A) (hH : A.IsIsotropic H) (hc : Nat.card H = p)
      (ν : A.toFiniteBilinearModule.orthogonalComplement H) (hνq : A.quadratic ν.1 = a) :
      A.isotropicIndRat H hH (Pi.single (A.orthogonalQuotientMk H hH ν) (1 : ℚ)) ∈ M :=
    Submodule.mem_iSup_of_mem H (Submodule.mem_iSup_of_mem hH (Submodule.mem_iSup_of_mem hc
      ⟨_, single_mem_normGradedSubspace _ (by simp [hνq]), rfl⟩))
  have hcomb_mem : g₀ + (∑ t : ZMod p, gt t) - (∑ s : ZMod p, hs s) ∈ M :=
    M.sub_mem (M.add_mem (hmem_s H₀ hH₀_iso hH₀_card ⟨μ, hμ_H₀⟩ hμq)
      (Submodule.sum_mem M fun t _ ↦ hmem_s (Ht t) (hHt_iso t) (hHt_card t) ⟨μ, hμ_Ht t⟩ hμq))
      (Submodule.sum_mem M fun s _ ↦ hmem_s H₀ hH₀_iso hH₀_card ⟨_, hμs_H₀ s⟩ (hμs_q s))
  have hkey : (p : ℚ) • Pi.single μ (1 : ℚ) =
      g₀ + (∑ t : ZMod p, gt t) - (∑ s : ZMod p, hs s) := by
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul,
      g₀, gt, hs, isotropicIndRat_single_apply]
    by_cases hxI : x - μ ∈ Isub
    · obtain ⟨v, hvI, hvx⟩ := AddSubgroup.mem_map.mp hxI
      set c₁ : ZMod p := b.repr ⟨v, hvI⟩ 0; set c₂ : ZMod p := b.repr ⟨v, hvI⟩ 1
      have hv_eq : v = c₁ • e₁ + c₂ • e₂ := by
        have hrepr := b.sum_repr ⟨v, hvI⟩; rw [Fin.sum_univ_two] at hrepr
        exact (congrArg Subtype.val hrepr).symm
      have hvx' : x - μ = ((c₁ • e₁ + c₂ • e₂ : A.pTorsion p) : A) := by
        rw [← hv_eq]; exact hvx.symm
      have hmem_H₀ : x - μ ∈ H₀ ↔ c₁ = 0 := by
        rw [hvx', show H₀ = mkLine ((0 : ZMod p) • e₁ + (1 : ZMod p) • e₂) by simp [H₀]]
        rw [mem_zmod_line_iff hlin]; simp
      have hmem_Ht (t : ZMod p) : x - μ ∈ Ht t ↔ c₂ = c₁ * t := by
        rw [hvx', show Ht t = mkLine ((1 : ZMod p) • e₁ + t • e₂) by simp [Ht]]
        rw [mem_zmod_line_iff hlin]; simp
      have hmem_hs (s : ZMod p) : x - (μ + ((s • e₁ : A.pTorsion p) : A)) ∈ H₀ ↔ s = c₁ := by
        rw [show x - (μ + ((s • e₁ : A.pTorsion p) : A)) =
            (((c₁ - s) • e₁ + c₂ • e₂ : A.pTorsion p) : A) by
          rw [show (c₁ - s) • e₁ + c₂ • e₂ = (c₁ • e₁ + c₂ • e₂) - s • e₁ by module,
            AddSubgroup.coe_sub, ← hvx']; abel]
        rw [show H₀ = mkLine ((0 : ZMod p) • e₁ + (1 : ZMod p) • e₂) by simp [H₀]]
        rw [mem_zmod_line_iff hlin]; simp only [mul_zero, mul_one, exists_eq_right', sub_eq_zero]
        exact eq_comm
      have hxμ_iff : x = μ ↔ c₁ = 0 ∧ c₂ = 0 :=
        ⟨fun h ↦ hlin c₁ c₂ ((A.pTorsion p).subtype_injective (hvx'.symm.trans (by simp [h]))),
          fun ⟨h1, h2⟩ ↦ sub_eq_zero.mp (hvx'.trans (by simp [h1, h2]))⟩
      simp_rw [hmem_H₀, hmem_Ht, hmem_hs]
      rw [← two_dim_pointwise_identity c₁ c₂]
      by_cases hxμ : x = μ
      · have h0 : c₁ = 0 ∧ c₂ = 0 := hxμ_iff.mp hxμ; simp [hxμ, h0]
      · have h0 : ¬ (c₁ = 0 ∧ c₂ = 0) := mt hxμ_iff.mpr hxμ; simp [hxμ, h0]
    · have hxne : x ≠ μ := fun h ↦ hxI (by rw [h, sub_self]; exact Isub.zero_mem)
      have hnoths (s : ZMod p) :
          x - (μ + ((s • e₁ : A.pTorsion p) : A)) ∉ H₀ := fun hmem ↦ hxI <| by
        rw [show x - μ = (x - (μ + ((s • e₁ : A.pTorsion p) : A))) +
          ((s • e₁ : A.pTorsion p) : A) by abel]
        exact Isub.add_mem (hH₀_le hmem) (hs_Isub s)
      have hH₀not : x - μ ∉ H₀ := fun h ↦ hxI (hH₀_le h)
      have hHtnot (t : ZMod p) : x - μ ∉ Ht t := fun h ↦ hxI (hHt_le t h)
      simp [hxne, hH₀not, hHtnot, hnoths]
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hscaled : (p : ℚ)⁻¹ • ((p : ℚ) • Pi.single μ (1 : ℚ)) ∈ M := by
    rw [hkey]; exact M.smul_mem (p : ℚ)⁻¹ hcomb_mem
  rwa [inv_smul_smul₀ hp_ne] at hscaled

private theorem single_mem_iSup_of_five_dim_subspace {A : FiniteQuadraticModule.{u}} [DecidableEq A]
    {p : ℕ} [Fact p.Prime] {a : AddCircle (1 : ℚ)} {μ : A} (hμq : A.quadratic μ = a)
    {W : Type*} [AddCommGroup W] [Module (ZMod p) W] [Module.Finite (ZMod p) W]
    (hW_dim : 5 ≤ Module.finrank (ZMod p) W) (emb : W →ₗ[ZMod p] A.pTorsion p)
    (hemb : Function.Injective emb)
    (hperp : ∀ w : W, A.toFiniteBilinearModule.pairing μ (emb w).1 = 0)
    (hq_tor : ∀ w : W, p • A.quadratic (emb w).1 = 0)
    (hQsmul : ∀ (c : ZMod p) (w : W),
      toZModOfNsmulZero p (A.quadratic (emb (c • w)).1) (hq_tor (c • w)) =
        c ^ 2 * toZModOfNsmulZero p (A.quadratic (emb w).1) (hq_tor w))
    (hBself : ∀ w : W, toZModOfNsmulZero p (A.quadratic (emb w).1) (hq_tor w) = 0 →
      pairingToZModBilin emb w w = 0)
    (hIso3 : ∀ U : Submodule (ZMod p) W, 3 ≤ Module.finrank (ZMod p) U →
      ∃ u : U, u ≠ 0 ∧ toZModOfNsmulZero p (A.quadratic (emb u.1).1) (hq_tor u.1) = 0) :
    Pi.single μ (1 : ℚ) ∈
      ⨆ (H : AddSubgroup A) (hH : A.IsIsotropic H) (_ : Nat.card H = p),
        Submodule.map (A.isotropicIndRat H hH)
          ((A.orthogonalQuotient H hH).normGradedSubspace a) := by
  obtain ⟨Iw, hIw_dim, hIw_iso⟩ := exists_two_dim_isotropic_of_finrank_ge_five hW_dim
    (fun w ↦ toZModOfNsmulZero p (A.quadratic (emb w).1) (hq_tor w)) (pairingToZModBilin emb)
    hQsmul (toZMod_quadratic_add emb hq_tor) hBself hIso3
  let I : Submodule (ZMod p) (A.pTorsion p) := Iw.map emb
  have hIdim : Module.finrank (ZMod p) I = 2 := by
    have e := LinearEquiv.ofInjective (emb.comp Iw.subtype) (hemb.comp Iw.injective_subtype)
    have hrange : LinearMap.range (emb.comp Iw.subtype) = I := by
      ext x; simp [I, LinearMap.mem_range, Submodule.mem_map]
    rw [← hrange, ← e.finrank_eq, hIw_dim]
  have hIiso : A.IsIsotropic (I.toAddSubgroup.map (A.pTorsion p).subtype) := by
    rw [A.isIsotropic_def]; intro x hx
    obtain ⟨_, hvI, rfl⟩ := AddSubgroup.mem_map.mp hx
    obtain ⟨w, hwIw, rfl⟩ := Submodule.mem_map.mp hvI
    exact (toZModOfNsmulZero_eq_zero_iff p _ (hq_tor w)).mp (hIw_iso w hwIw)
  have hμperp : μ ∈ A.toFiniteBilinearModule.orthogonalComplement
      (I.toAddSubgroup.map (A.pTorsion p).subtype) := by
    rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro x hx
    obtain ⟨_, hvI, rfl⟩ := AddSubgroup.mem_map.mp hx
    obtain ⟨w, _, rfl⟩ := Submodule.mem_map.mp hvI
    exact hperp w
  exact single_mem_iSup_isotropicIndRat_of_two_dim_isotropic A I hIdim hIiso hμperp hμq

/-- **Odd-prime isotropic induction spanning theorem**: for an odd prime `p` with `6 ≤ A.pLength p`
and every `a ∈ ℚ/ℤ`, `normGradedSubspace A a` is spanned over `ℚ` by images of `isotropicIndRat`
from order-`p` quadratically isotropic subgroups `H ≤ A`. -/
theorem normGradedSubspace_eq_iSup_isotropicIndRat_of_odd_prime
    (A : FiniteQuadraticModule.{u}) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hdim : 6 ≤ A.pLength p) (a : AddCircle (1 : ℚ)) :
    A.normGradedSubspace a =
      ⨆ (H : AddSubgroup A) (hH : A.IsIsotropic H) (_ : Nat.card H = p),
        Submodule.map (A.isotropicIndRat H hH)
          ((A.orthogonalQuotient H hH).normGradedSubspace a) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Module.Finite (ZMod p) (A.pTorsion p) := Module.Finite.of_finite
  have hpOdd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  refine le_antisymm ?_ (iSup_le fun H ↦ iSup_le fun hH ↦ iSup_le fun _ ↦
    Submodule.map_le_iff_le_comap.mpr fun _ hf ↦
      A.isotropicIndRat_mem_normGradedSubspace H hH hf)
  refine normGradedSubspace_le_of_forall_single fun μ hμq ↦ ?_
  let ψμ := pairingFunctionalToZMod (p := p) μ LinearMap.id
  let W : Submodule (ZMod p) (A.pTorsion p) := LinearMap.ker ψμ
  have hW_dim : 5 ≤ Module.finrank (ZMod p) W := finrank_ker_functional_ge ψμ (by
    rw [← pLength_def]; exact hdim)
  have hq_tor (w : W) : p • A.quadratic (W.subtype w).1 = 0 :=
    A.nsmul_quadratic_of_odd hpOdd w.1.1 w.1.2
  have hQsmul (c : ZMod p) (w : W) :
      toZModOfNsmulZero p (A.quadratic (W.subtype (c • w)).1) (hq_tor (c • w)) =
        c ^ 2 * toZModOfNsmulZero p (A.quadratic (W.subtype w).1) (hq_tor w) := by
    apply ZMod.toRatAddCircle_injective p
    have hq : A.quadratic (W.subtype (c • w)).1 = (c.val ^ 2) • A.quadratic (W.subtype w).1 := by
      change A.quadratic ((c • w.1 : A.pTorsion p) : A) = (c.val ^ 2) • A.quadratic (w.1 : A)
      rw [zmod_smul_pTorsion_coe c w.1, ← Nat.cast_smul_eq_nsmul ℤ, QuadraticMap.map_smul, ← sq,
        ← Nat.cast_pow, Nat.cast_smul_eq_nsmul ℤ]
    rw [toRatAddCircle_toZModOfNsmulZero, hq,
      show c ^ 2 = ((c.val ^ 2 : ℕ) : ZMod p) by rw [Nat.cast_pow, ZMod.natCast_zmod_val],
      ← nsmul_eq_mul, map_nsmul, toRatAddCircle_toZModOfNsmulZero]
  have : Module.Finite (ZMod p) W := Module.Finite.of_finite
  refine single_mem_iSup_of_five_dim_subspace hμq hW_dim W.subtype W.injective_subtype
    (fun w ↦ (mem_ker_pairingFunctionalToZMod_iff μ LinearMap.id w.1).mp w.2)
    hq_tor hQsmul (fun w hw ↦ by
      have h1 := toZMod_quadratic_add W.subtype hq_tor w w
      rw [← two_smul (ZMod p) w, hQsmul, hw, mul_zero, zero_add, zero_add] at h1; exact h1.symm)
    fun U hUdim ↦ ?_
  have : Module.Finite (ZMod p) U := Module.Finite.of_finite
  exact exists_isotropic_of_finrank_ge_three_odd hp2 hUdim
    (fun x ↦ toZModOfNsmulZero p (A.quadratic (W.subtype x.1).1) (hq_tor x.1))
    (((pairingToZModBilin W.subtype).comp U.subtype).flip.comp U.subtype).flip
    (fun c x ↦ hQsmul c x.1) (fun x y ↦ toZMod_quadratic_add W.subtype hq_tor x.1 y.1)

/-- **Prime-2 isotropic induction spanning theorem**: if either `7 ≤ A.pLength 2` or
`6 ≤ A.pLength 2` with `2 • A.quadratic v = 0` for all `v ∈ A.pTorsion 2`, then for every
`a ∈ ℚ/ℤ`, `normGradedSubspace A a` is spanned over `ℚ` by images of `isotropicIndRat` from
order-`2` quadratically isotropic subgroups `H ≤ A`. -/
theorem normGradedSubspace_eq_iSup_isotropicIndRat_of_two
    (A : FiniteQuadraticModule.{u})
    (hdim : 7 ≤ A.pLength 2 ∨ (6 ≤ A.pLength 2 ∧ ∀ v ∈ A.pTorsion 2, 2 • A.quadratic v = 0))
    (a : AddCircle (1 : ℚ)) :
    A.normGradedSubspace a =
      ⨆ (H : AddSubgroup A) (hH : A.IsIsotropic H) (_ : Nat.card H = 2),
        Submodule.map (A.isotropicIndRat H hH)
          ((A.orthogonalQuotient H hH).normGradedSubspace a) := by
  classical
  have : Module.Finite (ZMod 2) (A.pTorsion 2) := Module.Finite.of_finite
  refine le_antisymm ?_ (iSup_le fun H ↦ iSup_le fun hH ↦ iSup_le fun _ ↦
    Submodule.map_le_iff_le_comap.mpr fun _ hf ↦
      A.isotropicIndRat_mem_normGradedSubspace H hH hf)
  refine normGradedSubspace_le_of_forall_single fun μ hμq ↦ ?_
  have hpair_tor (x : A) (v : A.pTorsion 2) :
      2 • A.toFiniteBilinearModule.pairing x v.1 = 0 := by rw [← map_nsmul, v.2, map_zero]
  let α : A.pTorsion 2 →ₗ[ZMod 2] ZMod 2 :=
    ({ toFun := fun v ↦ toZModOfNsmulZero 2 (A.toFiniteBilinearModule.pairing v.1 v.1)
         (hpair_tor v.1 v)
       map_zero' := (toZModOfNsmulZero_eq_zero_iff 2 _ (hpair_tor 0 0)).mpr (by simp)
       map_add' := fun u v ↦ by
         let b := A.toFiniteBilinearModule.pairing
         have h2uv : b u.1 v.1 + b u.1 v.1 = 0 := by rw [← two_nsmul]; exact hpair_tor u.1 v
         apply ZMod.toRatAddCircle_injective 2
         rw [map_add (ZMod.toRatAddCircle 2), toRatAddCircle_toZModOfNsmulZero,
           toRatAddCircle_toZModOfNsmulZero, toRatAddCircle_toZModOfNsmulZero,
           AddSubgroup.coe_add, FiniteBilinearModule.pairing_add_left, map_add, map_add,
           A.toFiniteBilinearModule.pairing_comm v.1 u.1]
         change b u.1 u.1 + b u.1 v.1 + (b u.1 v.1 + b v.1 v.1) = b u.1 u.1 + b v.1 v.1
         rw [show b u.1 u.1 + b u.1 v.1 + (b u.1 v.1 + b v.1 v.1) =
           b u.1 u.1 + (b u.1 v.1 + b u.1 v.1) + b v.1 v.1 by abel, h2uv, add_zero] } :
      A.pTorsion 2 →+ ZMod 2).toZModLinearMap 2
  let V₀ : Submodule (ZMod 2) (A.pTorsion 2) := LinearMap.ker α
  have hV₀_dim : 6 ≤ Module.finrank (ZMod 2) V₀ := by
    rcases hdim with h7 | ⟨h6, hall⟩
    · exact finrank_ker_functional_ge α (by rw [← pLength_def]; exact h7)
    · have htop : V₀ = ⊤ := eq_top_iff.mpr fun v _ ↦
        (toZModOfNsmulZero_eq_zero_iff 2 _ (hpair_tor v.1 v)).mpr
          ((A.two_nsmul_quadratic_eq_zero_iff_pairing_self_eq_zero v.1).mp (hall v.1 v.2))
      rw [htop, finrank_top]; exact h6
  have : Module.Finite (ZMod 2) V₀ := Module.Finite.of_finite
  let ψμ := pairingFunctionalToZMod (p := 2) μ V₀.subtype
  let W : Submodule (ZMod 2) V₀ := LinearMap.ker ψμ
  have hW_dim : 5 ≤ Module.finrank (ZMod 2) W := finrank_ker_functional_ge ψμ hV₀_dim
  let emb : W →ₗ[ZMod 2] A.pTorsion 2 := V₀.subtype.comp W.subtype
  have hq_tor (w : W) : 2 • A.quadratic (emb w).1 = 0 :=
    (A.two_nsmul_quadratic_eq_zero_iff_pairing_self_eq_zero (emb w).1).mpr
      ((toZModOfNsmulZero_eq_zero_iff 2 _ (hpair_tor (emb w).1 (emb w))).mp
        (LinearMap.mem_ker.mp w.1.2))
  have : Module.Finite (ZMod 2) W := Module.Finite.of_finite
  refine single_mem_iSup_of_five_dim_subspace hμq hW_dim emb
    (V₀.injective_subtype.comp W.injective_subtype)
    (fun w ↦ (mem_ker_pairingFunctionalToZMod_iff μ V₀.subtype w.1).mp w.2)
    hq_tor (fun c w ↦ by
      have hc : c = 0 ∨ c = 1 := by fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hc with rfl | rfl
      · simp only [zero_smul, zero_pow two_ne_zero, zero_mul]
        exact (toZModOfNsmulZero_eq_zero_iff 2 _ (hq_tor 0)).mpr (by simp)
      · simp)
    (fun w _ ↦ by
      apply ZMod.toRatAddCircle_injective 2
      rw [toRatAddCircle_pairingToZModBilin, map_zero]
      exact (toZModOfNsmulZero_eq_zero_iff 2 _ (hpair_tor (emb w).1 (emb w))).mp
        (LinearMap.mem_ker.mp w.1.2))
    fun U hUdim ↦ ?_
  have : Module.Finite (ZMod 2) U := Module.Finite.of_finite
  exact exists_isotropic_of_finrank_ge_three_two hUdim
    (fun x ↦ toZModOfNsmulZero 2 (A.quadratic (emb x.1).1) (hq_tor x.1))
    (((pairingToZModBilin emb).comp U.subtype).flip.comp U.subtype).flip
    (fun x y ↦ toZMod_quadratic_add emb hq_tor x.1 y.1)

end Spanning

/-! ## Small-length leaves -/

section SmallLengthLeaves

/-- A finite quadratic module `A` has small primary lengths when:
* `A.pLength p ≤ 5` for every odd prime `p`,
* `A.pLength 2 ≤ 6`, and
* whenever `A.pLength 2 = 6`, there exists `z ∈ A.pTorsion 2` with `2 • A.quadratic z ≠ 0`. -/
def HasSmallPrimaryLengths (A : FiniteQuadraticModule.{u}) : Prop :=
  (∀ p : ℕ, p.Prime → p ≠ 2 → A.pLength p ≤ 5) ∧
    A.pLength 2 ≤ 6 ∧
    (A.pLength 2 = 6 → ∃ z ∈ A.pTorsion 2, 2 • A.quadratic z ≠ 0)

/-- Defining formula for `HasSmallPrimaryLengths`. -/
theorem hasSmallPrimaryLengths_def (A : FiniteQuadraticModule.{u}) :
    A.HasSmallPrimaryLengths ↔
      (∀ p : ℕ, p.Prime → p ≠ 2 → A.pLength p ≤ 5) ∧
        A.pLength 2 ≤ 6 ∧
        (A.pLength 2 = 6 → ∃ z ∈ A.pTorsion 2, 2 • A.quadratic z ≠ 0) := Iff.rfl

/-- `HasSmallPrimaryLengths` is invariant under quadratic isometries. -/
theorem Isometry.hasSmallPrimaryLengths_iff {A B : FiniteQuadraticModule.{u}} (e : Isometry A B) :
    A.HasSmallPrimaryLengths ↔ B.HasSmallPrimaryLengths := by
  have hplen : ∀ p, A.pLength p = B.pLength p := e.pLength_eq
  rw [hasSmallPrimaryLengths_def, hasSmallPrimaryLengths_def]
  simp_rw [hplen]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ imp_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨z, hz, hzq⟩
    exact ⟨e z, by rw [mem_pTorsion_iff, ← map_nsmul, (mem_pTorsion_iff A 2 z).mp hz, map_zero],
      by rwa [e.map_app]⟩
  · rintro ⟨z, hz, hzq⟩
    exact ⟨e.symm z,
      by rw [mem_pTorsion_iff, ← map_nsmul, (mem_pTorsion_iff B 2 z).mp hz, map_zero],
      by rwa [e.symm.map_app]⟩

private theorem mem_orthogonalComplement_bot (A : FiniteQuadraticModule.{u}) (x : A) :
    x ∈ A.toFiniteBilinearModule.orthogonalComplement ⊥ := by
  rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]
  intro y hy; rw [AddSubgroup.mem_bot.mp hy, map_zero]

private noncomputable def orthogonalQuotientBotIsometry (A : FiniteQuadraticModule.{u}) :
    Isometry A (A.orthogonalQuotient ⊥ A.isIsotropic_bot) := by
  let f : Hom A (A.orthogonalQuotient ⊥ A.isIsotropic_bot) :=
    { toFun := fun x ↦
        A.orthogonalQuotientMk ⊥ A.isIsotropic_bot ⟨x, mem_orthogonalComplement_bot A x⟩
      map_add' := fun x y ↦ map_add (A.orthogonalQuotientMk ⊥ A.isIsotropic_bot)
        ⟨x, mem_orthogonalComplement_bot A x⟩ ⟨y, mem_orthogonalComplement_bot A y⟩
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply]
        exact map_zsmul (A.orthogonalQuotientMk ⊥ A.isIsotropic_bot) c
          ⟨x, mem_orthogonalComplement_bot A x⟩
      map_app' := fun x ↦ A.orthogonalQuotient_quadratic_mk ⊥ A.isIsotropic_bot _ }
  refine f.toIsometry ⟨fun x y hxy ↦ sub_eq_zero.mp (AddSubgroup.mem_bot.mp
    ((A.orthogonalQuotientMk_eq_iff ⊥ A.isIsotropic_bot _ _).mp hxy)), fun q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := A.orthogonalQuotientMk_surjective ⊥ A.isIsotropic_bot q; exact ⟨x.1, rfl⟩

private theorem orthogonalQuotientBotIsometry_apply (A : FiniteQuadraticModule.{u}) (x : A) :
    orthogonalQuotientBotIsometry A x =
      A.orthogonalQuotientMk ⊥ A.isIsotropic_bot ⟨x, mem_orthogonalComplement_bot A x⟩ := by
  unfold orthogonalQuotientBotIsometry; exact Hom.toIsometry_apply _ _ x

private theorem isotropicIndRat_congr {A : FiniteQuadraticModule.{u}} {H₁ H₂ : AddSubgroup A}
    (hH₁ : A.IsIsotropic H₁) (hH₂ : A.IsIsotropic H₂) (hEq : H₁ = H₂)
    (g : A.orthogonalQuotient H₁ hH₁ → ℚ) :
    A.isotropicIndRat H₁ hH₁ g =
      A.isotropicIndRat H₂ hH₂ (g ∘ (A.orthogonalQuotientCongr hH₁ hH₂ hEq).symm) := by
  subst hEq; funext x
  by_cases hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H₁
  · rw [A.isotropicIndRat_apply_of_mem H₁ hH₁ g hx, A.isotropicIndRat_apply_of_mem H₁ hH₂ _ hx,
      Function.comp_apply]
    have hsymm : (A.orthogonalQuotientCongr hH₁ hH₂ rfl).symm
        (A.orthogonalQuotientMk H₁ hH₂ ⟨x, hx⟩) = A.orthogonalQuotientMk H₁ hH₁ ⟨x, hx⟩ := by
      apply EquivLike.injective (A.orthogonalQuotientCongr hH₁ hH₂ rfl)
      rw [QuadraticMap.IsometryEquiv.apply_symm_apply,
        A.orthogonalQuotientCongr_orthogonalQuotientMk]
    rw [hsymm]
  · rw [A.isotropicIndRat_apply_of_notMem H₁ hH₁ g hx,
      A.isotropicIndRat_apply_of_notMem H₁ hH₂ _ hx]

private theorem normGradedSubspace_comp_isometry {A B : FiniteQuadraticModule.{u}}
    (e : Isometry A B) {a : AddCircle (1 : ℚ)} {f : B → ℚ}
    (hf : f ∈ B.normGradedSubspace a) : f ∘ e ∈ A.normGradedSubspace a := fun x hx ↦ by
  rw [← e.map_app x]; exact hf (e x) hx

/-- **Small-length leaves spanning theorem**: for every nondegenerate finite quadratic module `A`
and every `a ∈ ℚ/ℤ`, `normGradedSubspace A a` is spanned over `ℚ` by images of `isotropicIndRat`
over quadratically isotropic subgroups `H ≤ A` whose orthogonal quotient `A.orthogonalQuotient H hH`
satisfies `HasSmallPrimaryLengths`. -/
theorem normGradedSubspace_eq_iSup_isotropicIndRat_hasSmallPrimaryLengths
    (A : FiniteQuadraticModule.{u}) (hA : A.IsNondegenerate) (a : AddCircle (1 : ℚ)) :
    A.normGradedSubspace a =
      ⨆ (H : AddSubgroup A) (hH : A.IsIsotropic H)
        (_ : (A.orthogonalQuotient H hH).HasSmallPrimaryLengths),
        Submodule.map (A.isotropicIndRat H hH)
          ((A.orthogonalQuotient H hH).normGradedSubspace a) := by
  suffices hrec : ∀ n : ℕ, ∀ B : FiniteQuadraticModule.{u},
      Nat.card B = n → B.IsNondegenerate →
      B.normGradedSubspace a =
        ⨆ (H : AddSubgroup B) (hH : B.IsIsotropic H)
          (_ : (B.orthogonalQuotient H hH).HasSmallPrimaryLengths),
          Submodule.map (B.isotropicIndRat H hH)
            ((B.orthogonalQuotient H hH).normGradedSubspace a) from hrec (Nat.card A) A rfl hA
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B hcardB hB
    refine le_antisymm ?_ (iSup_le fun H ↦ iSup_le fun hH ↦ iSup_le fun _ ↦
      Submodule.map_le_iff_le_comap.mpr fun _ hf ↦
        B.isotropicIndRat_mem_normGradedSubspace H hH hf)
    by_cases hSmall : B.HasSmallPrimaryLengths
    · let e := orthogonalQuotientBotIsometry B
      intro f hf
      refine Submodule.mem_iSup_of_mem ⊥ (Submodule.mem_iSup_of_mem B.isIsotropic_bot
        (Submodule.mem_iSup_of_mem ((Isometry.hasSmallPrimaryLengths_iff e).mp hSmall)
          ⟨f ∘ e.symm, normGradedSubspace_comp_isometry e.symm hf, funext fun x ↦ ?_⟩))
      rw [B.isotropicIndRat_apply_of_mem ⊥ B.isIsotropic_bot _ (mem_orthogonalComplement_bot B x),
        ← orthogonalQuotientBotIsometry_apply B x, Function.comp_apply, e.symm_apply_apply]
    · have hstep : ∃ p : ℕ, 1 < p ∧ B.normGradedSubspace a =
            ⨆ (H : AddSubgroup B) (hH : B.IsIsotropic H) (_ : Nat.card H = p),
              Submodule.map (B.isotropicIndRat H hH)
                ((B.orthogonalQuotient H hH).normGradedSubspace a) := by
        by_cases hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → B.pLength p ≤ 5
        · by_cases h2 : B.pLength 2 ≤ 6
          · have h6 : B.pLength 2 = 6 ∧ ∀ z ∈ B.pTorsion 2, 2 • B.quadratic z = 0 := by
              by_contra hnot; apply hSmall; refine ⟨hodd, h2, fun heq ↦ ?_⟩
              by_contra hne; push Not at hne; exact hnot ⟨heq, hne⟩
            exact ⟨2, by omega, normGradedSubspace_eq_iSup_isotropicIndRat_of_two B
              (Or.inr ⟨by omega, h6.2⟩) a⟩
          · exact ⟨2, by omega, normGradedSubspace_eq_iSup_isotropicIndRat_of_two B
              (Or.inl (by omega)) a⟩
        · push Not at hodd; obtain ⟨p, hp, hp2, h6⟩ := hodd
          have : Fact p.Prime := ⟨hp⟩
          exact ⟨p, hp.one_lt, normGradedSubspace_eq_iSup_isotropicIndRat_of_odd_prime B hp2 h6 a⟩
      obtain ⟨p, hp1, hspan⟩ := hstep
      rw [hspan]
      refine iSup_le fun H ↦ iSup_le fun hH ↦ iSup_le fun hcardH ↦ ?_
      let Q := B.orthogonalQuotient H hH
      have hcardQ_lt : Nat.card Q < n := by
        have hmul := IsNondegenerate.card_orthogonalQuotient_mul_card_sq B hB hH
        rw [hcardB, hcardH] at hmul
        have hQpos : 0 < Nat.card Q := Nat.card_pos
        have hp2_gt : 1 < p ^ 2 := by nlinarith
        nlinarith
      have hQnd := IsNondegenerate.isNondegenerate_orthogonalQuotient B hB hH
      rw [ih (Nat.card Q) hcardQ_lt Q rfl hQnd, Submodule.map_iSup]
      refine iSup_le fun Kbar ↦ ?_; rw [Submodule.map_iSup]
      refine iSup_le fun hKbar ↦ ?_; rw [Submodule.map_iSup]
      refine iSup_le fun hKbarSmall ↦ ?_; rw [← Submodule.map_comp]
      rintro _ ⟨g, hg, rfl⟩
      let K := (orthogonalQuotientSubgroupOrderIso hH Kbar).1
      have hHK : H ≤ K := (orthogonalQuotientSubgroupOrderIso hH Kbar).2.1
      have hK : B.IsIsotropic K :=
        (isIsotropic_orthogonalQuotientSubgroupOrderIso_iff hH Kbar).mpr hKbar
      have hKbarEq : Kbar = (K.addSubgroupOf (B.toFiniteBilinearModule.orthogonalComplement H)).map
          (B.orthogonalQuotientMk H hH) := by
        have hs := (orthogonalQuotientSubgroupOrderIso hH).symm_apply_apply Kbar
        rw [orthogonalQuotientSubgroupOrderIso_symm_apply] at hs; exact hs.symm
      let eCongr := Q.orthogonalQuotientCongr hKbar (hK.map_orthogonalQuotientMk hH) hKbarEq
      let e := eCongr.trans (orthogonalQuotientTowerIsometry hH hK hHK)
      refine Submodule.mem_iSup_of_mem K (Submodule.mem_iSup_of_mem hK
        (Submodule.mem_iSup_of_mem ((Isometry.hasSmallPrimaryLengths_iff e).mp hKbarSmall)
          ⟨g ∘ e.symm, normGradedSubspace_comp_isometry e.symm hg, ?_⟩))
      change B.isotropicIndRat K hK (g ∘ e.symm) =
        B.isotropicIndRat H hH (Q.isotropicIndRat Kbar hKbar g)
      rw [← isotropicIndRat_comp_isotropicIndRat B hH hK hHK (g ∘ e.symm),
        isotropicIndRat_congr hKbar (hK.map_orthogonalQuotientMk hH) hKbarEq g]
      congr 2; funext q; apply congrArg g; apply EquivLike.injective e
      rw [e.apply_symm_apply, Isometry.trans_apply, eCongr.apply_symm_apply]

end SmallLengthLeaves

/-! ## Nontrivial positive, negative, and boundary witnesses -/

section Witnesses

private theorem pLength_eq_of_forall_nsmul_eq_zero {A : FiniteQuadraticModule.{u}}
    {p k : ℕ} [Fact p.Prime] (htor : ∀ x : A, p • x = 0) (hcard : Nat.card A = p ^ k) :
    A.pLength p = k := by
  have htop : A.pTorsion p = ⊤ := eq_top_iff.mpr fun x _ ↦ htor x
  have hcardT : Nat.card (A.pTorsion p) = p ^ k := by
    rw [htop, ← hcard]; exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  have hpow := A.card_pTorsion_eq_pow_pLength p
  rw [hcardT] at hpow
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hpow.symm

private theorem pLength_odd_eq_zero_of_card_eq_two_pow {A : FiniteQuadraticModule.{u}} {k p : ℕ}
    (hcard : Nat.card A = 2 ^ k) (hp : p.Prime) (hp2 : p ≠ 2) : A.pLength p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  exact A.pLength_eq_zero_of_not_dvd_card fun hdvd ↦ by
    rw [hcard] at hdvd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))

private theorem two_nsmul_zmod_two (x : ZMod 2) : (2 : ℕ) • x = 0 := by fin_cases x <;> decide

/-- Positive `[Nontrivial]` witness: `zmodStandard 2 even_two` has `pLength 2 = 1` and satisfies
`HasSmallPrimaryLengths`. -/
theorem hasSmallPrimaryLengths_zmodStandard_two :
    (zmodStandard 2 even_two).HasSmallPrimaryLengths := by
  have hcard : Nat.card (zmodStandard 2 even_two) = 2 ^ 1 := by
    change Nat.card (ZMod 2) = 2 ^ 1; rw [Nat.card_zmod, pow_one]
  have hlen2 : (zmodStandard 2 even_two).pLength 2 = 1 :=
    pLength_eq_of_forall_nsmul_eq_zero two_nsmul_zmod_two hcard
  refine ⟨fun p hp hp2 ↦ ?_, by omega, by omega⟩
  rw [pLength_odd_eq_zero_of_card_eq_two_pow hcard hp hp2]; omega

/-- Positive boundary `[Nontrivial]` witness at `pLength 2 = 6`: the 6-fold orthogonal sum
`pi (fun _ : Fin 6 ↦ zmodStandard 2 even_two)` satisfies `HasSmallPrimaryLengths`. -/
theorem hasSmallPrimaryLengths_pi_six_zmodStandard_two :
    (pi (fun _ : Fin 6 ↦ zmodStandard 2 even_two)).HasSmallPrimaryLengths := by
  set A := pi (fun _ : Fin 6 ↦ zmodStandard 2 even_two)
  have hcard : Nat.card A = 2 ^ 6 := by change Nat.card (Fin 6 → ZMod 2) = 2 ^ 6; simp
  have htor : ∀ x : A, 2 • x = 0 := fun x ↦ funext fun i ↦ two_nsmul_zmod_two (x i)
  have hlen2 : A.pLength 2 = 6 := pLength_eq_of_forall_nsmul_eq_zero htor hcard
  refine ⟨fun p hp hp2 ↦ ?_, by omega, fun _ ↦ ?_⟩
  · rw [pLength_odd_eq_zero_of_card_eq_two_pow hcard hp hp2]; omega
  · let z : A := Pi.single (0 : Fin 6) (1 : ZMod 2)
    refine ⟨z, htor z, ?_⟩
    rw [ne_eq, A.two_nsmul_quadratic_eq_zero_iff_pairing_self_eq_zero z, pi_pairing]
    have hsum : ∑ i : Fin 6,
        (zmodStandard 2 even_two).toFiniteBilinearModule.pairing (z i) (z i) =
        (zmodStandard 2 even_two).toFiniteBilinearModule.pairing (1 : ZMod 2) (1 : ZMod 2) := by
      rw [Finset.sum_eq_single (0 : Fin 6) (fun j _ hj ↦ by simp [z, Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ 0) h)]; simp [z]
    rw [hsum, FiniteBilinearModule.zmodStandard_pairing_eq_zero_iff]; decide

/-- Negative boundary `[Nontrivial]` witness at `pLength 2 = 6`: the 3-fold orthogonal sum
`pi (fun _ : Fin 3 ↦ hyperbolic (ZMod 2))` fails `HasSmallPrimaryLengths`. -/
theorem not_hasSmallPrimaryLengths_pi_three_hyperbolic_zmod_two :
    ¬ (pi (fun _ : Fin 3 ↦ hyperbolic (ZMod 2))).HasSmallPrimaryLengths := by
  set B := pi (fun _ : Fin 3 ↦ hyperbolic (ZMod 2))
  have htorB : ∀ x : B, 2 • x = 0 := fun x ↦ funext fun i ↦ Prod.ext (two_nsmul_zmod_two (x i).1)
    (AddMonoidHom.ext fun t ↦ by
      change (2 : ℕ) • (x i).2 t = 0; rw [← map_nsmul, two_nsmul_zmod_two, map_zero])
  have hcardB : Nat.card B = 2 ^ 6 := by
    change Nat.card (Fin 3 → hyperbolic (ZMod 2)) = 2 ^ 6
    rw [Nat.card_pi]; simp [natCard_hyperbolic]
  have hlen2 : B.pLength 2 = 6 := pLength_eq_of_forall_nsmul_eq_zero htorB hcardB
  intro hSmall; obtain ⟨z, _, hzq⟩ := hSmall.2.2 hlen2; apply hzq
  rw [pi_quadratic, Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  change (2 : ℕ) • (z i).2 (z i).1 = 0; rw [← map_nsmul, two_nsmul_zmod_two, map_zero]

/-- Dichotomy of `[Nontrivial]` nondegenerate finite quadratic modules exhibiting both
`HasSmallPrimaryLengths` and `¬ HasSmallPrimaryLengths`. -/
theorem exists_nontrivial_hasSmallPrimaryLengths_dichotomy :
    (∃ A : FiniteQuadraticModule.{0}, Nontrivial A ∧ A.IsNondegenerate ∧
      A.HasSmallPrimaryLengths) ∧
    (∃ B : FiniteQuadraticModule.{0}, Nontrivial B ∧ B.IsNondegenerate ∧
      ¬ B.HasSmallPrimaryLengths) := by
  refine ⟨⟨zmodStandard 2 even_two, inferInstance, isNondegenerate_zmodStandard 2 even_two,
    hasSmallPrimaryLengths_zmodStandard_two⟩, ?_⟩
  let B := pi (fun _ : Fin 3 ↦ hyperbolic (ZMod 2))
  exact ⟨B, ⟨⟨0, fun _ ↦ ((1 : ZMod 2), 0), fun h ↦
      absurd (congrArg (fun f : B ↦ (f 0).1) h) (by decide)⟩⟩,
    (isNondegenerate_pi_iff _).mpr fun _ ↦ isNondegenerate_hyperbolic (ZMod 2),
    not_hasSmallPrimaryLengths_pi_three_hyperbolic_zmod_two⟩

end Witnesses

end TauCeti.FiniteQuadraticModule
