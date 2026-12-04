module

public import PaperLib.RepresentationTheory.Modular.ModularHermite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RepresentationTheory.Rep.Dual
public import TauCeti.RepresentationTheory.SymmetricPower

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Order.Hom.PowersetCard
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.SymmetricPower.Basis
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.Intertwining

/-!
# Characteristic-Free Modular Vandermonde Division and Symmetric-to-Exterior Plethysm

Bihomogeneous Vandermonde division over `ℤ` (specialized to any commutative ring `R`), identifying
the exterior power `⋀^d(S^{i + d - 1}(R^2))` equivariantly with the bihomogeneous symmetric
polynomial module `bihomogSymmRep ρ d i`, and proving the characteristic-free symmetric-to-exterior
plethysm isomorphism
`S^d(S^i(R^2)^*) ≅ ⋀^d(S^{i + d - 1}(R^2)^*)`
for any 2-dimensional special linear representation `ρ` over a commutative ring `R` and `1 ≤ d`,
together with concrete characteristic-2 and characteristic-3 benchmark witnesses.

## Main declarations

- `Representation.symDualEquivExteriorDual`: equivariant `R`-linear isomorphism
  `S^d(S^i(R^2)^*) ≃ ⋀^d(S^{i + d - 1}(R^2)^*)` for any 2-dimensional special linear representation
  `ρ` over `R` and any `1 ≤ d`.
- `Rep.symDualIsoExteriorDual`: categorical `Rep` isomorphism realizing
  `S^d(S^i(R^2)^*) ≅ ⋀^d(S^{i + d - 1}(R^2)^*)`.
- `Rep.modularPlethysm_witness_zmod2`, `Rep.modularPlethysm_witness_zmod3`: concrete non-vacuity
  witnesses in characteristic `2` and characteristic `3`.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace Representation

section VandermondeIsomorphism

private theorem card_filter_lt_eq (m k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter fun t : Fin m ↦ t.1 < k).card = k := by
  have himg : (Finset.univ.filter fun t : Fin m ↦ t.1 < k) =
      Finset.univ.image (Fin.castLE hk) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun ht ↦ ⟨⟨t.1, ht⟩, rfl⟩, fun ⟨s, hs⟩ ↦ hs ▸ s.2⟩
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]

private noncomputable def extToPoly (R : Type) [CommRing R] (d m : ℕ) :
    ⋀[R]^d (Sym[R]^m (Fin 2 → R)) →ₗ[R] MvPolynomial (PairVar d) R :=
  let rowMap : Sym[R]^m (Fin 2 → R) →ₗ[R] (Fin d → MvPolynomial (PairVar d) R) :=
    { toFun := fun u s ↦ symToPolyPair R m d s u
      map_add' := fun u v ↦ funext fun _ ↦ map_add _ u v
      map_smul' := fun c u ↦ funext fun _ ↦ map_smul _ c u }
  let detAlt : AlternatingMap R (Fin d → MvPolynomial (PairVar d) R)
      (MvPolynomial (PairVar d) R) (Fin d) :=
    { Matrix.detRowAlternating.toMultilinearMap.restrictScalars R with
      map_eq_zero_of_eq' := fun v _ _ hij hne ↦
        Matrix.detRowAlternating.map_eq_zero_of_eq v hij hne }
  _root_.exteriorPower.alternatingMapLinearEquiv (detAlt.compLinearMap rowMap)

private theorem extToPoly_ιMulti (R : Type) [CommRing R] (d m : ℕ)
    (u : Fin d → Sym[R]^m(Fin 2 → R)) :
    extToPoly R d m (_root_.exteriorPower.ιMulti R d u) =
      (Matrix.of fun r s : Fin d ↦ symToPolyPair R m d s (u r)).det := by
  simp [extToPoly, _root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]; rfl

private theorem extToPoly_equivariant {R : Type} {G : Type*} [CommRing R] [Monoid G]
    (ρ : Representation R G (Fin 2 → R)) (d m : ℕ) (g : G)
    (x : ⋀[R]^d (Sym[R]^m(Fin 2 → R))) :
    extToPoly R d m ((ρ.symmetricPower m).exteriorPower d g x) =
      mvPolyPairAction R d (ρ g) (extToPoly R d m x) := by
  have hlin : (extToPoly R d m).comp ((ρ.symmetricPower m).exteriorPower d g) =
      (mvPolyPairAction R d (ρ g)).toLinearMap.comp (extToPoly R d m) := by
    refine LinearMap.ext_on (_root_.exteriorPower.ιMulti_span R d (Sym[R]^m (Fin 2 → R))) ?_
    rintro _ ⟨u, rfl⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      exteriorPower_apply_ιMulti, extToPoly_ιMulti, symToPolyPair_equivariant]
    rw [AlgHom.map_det]; apply congrArg Matrix.det; refine Matrix.ext fun r s ↦ rfl
  exact LinearMap.congr_fun hlin x

private noncomputable def vdmPair (R : Type*) [CommRing R] (d : ℕ) :
    MvPolynomial (PairVar d) R :=
  ∏ r : Fin d, ∏ s ∈ Finset.Ioi r, pairDet d r s

private theorem mvPolyPairAction_vdmPair {R G : Type*} [CommRing R] [Monoid G]
    (ρ : Representation R G (Fin 2 → R)) (hρ : ρ.IsSpecialLinearFinTwo) (d : ℕ) (g : G) :
    mvPolyPairAction R d (ρ g) (vdmPair R d) = vdmPair R d := by
  rw [vdmPair, map_prod]
  exact Finset.prod_congr rfl fun r _ ↦ by
    rw [map_prod]
    exact Finset.prod_congr rfl fun s _ ↦ by rw [mvPolyPairAction_pairDet, hρ g, one_smul]

private theorem sub_X_dvd_sub_rename {R σ : Type*} [CommRing R] [DecidableEq σ]
    (r s : σ) (P : MvPolynomial σ R) :
    (MvPolynomial.X s - MvPolynomial.X r) ∣
      P - MvPolynomial.rename (Function.update id s r) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P₁ P₂ hP₁ hP₂ => rw [map_add, add_sub_add_comm]; exact dvd_add hP₁ hP₂
  | mul_X P₁ t hP₁ =>
    rw [map_mul, MvPolynomial.rename_X]
    have hdecomp : P₁ * MvPolynomial.X t -
        MvPolynomial.rename (Function.update id s r) P₁ *
          MvPolynomial.X (Function.update id s r t) =
        (P₁ - MvPolynomial.rename (Function.update id s r) P₁) * MvPolynomial.X t +
          MvPolynomial.rename (Function.update id s r) P₁ *
            (MvPolynomial.X t - MvPolynomial.X (Function.update id s r t)) := by ring
    rw [hdecomp]
    refine dvd_add (dvd_mul_of_dvd_left hP₁ _) (dvd_mul_of_dvd_right ?_ _)
    by_cases hts : t = s
    · subst hts; simp
    · simp [Function.update_of_ne hts]

private theorem sub_X_dvd_of_rename_update_eq_zero {R σ : Type*} [CommRing R] [DecidableEq σ]
    (r s : σ) (P : MvPolynomial σ R)
    (h : MvPolynomial.rename (Function.update id s r) P = 0) :
    (MvPolynomial.X s - MvPolynomial.X r) ∣ P := by
  rw [← sub_zero P, ← h]; exact sub_X_dvd_sub_rename r s P

private theorem finset_prod_sub_X_dvd (d : ℕ) (S : Finset (Fin d × Fin d))
    (hlt : ∀ p ∈ S, p.1 < p.2) (P : MvPolynomial (Fin d) ℤ)
    (hP : ∀ p ∈ S, MvPolynomial.rename (Function.update id p.2 p.1) P = 0) :
    (∏ p ∈ S, (MvPolynomial.X p.2 - MvPolynomial.X p.1)) ∣ P := by
  induction S using Finset.induction with
  | empty => simp
  | insert p S hpS ih =>
    obtain ⟨Q, hQ⟩ := ih (fun q hq ↦ hlt q (Finset.mem_insert_of_mem hq))
      (fun q hq ↦ hP q (Finset.mem_insert_of_mem hq))
    have hzero := hP p (Finset.mem_insert_self p S)
    rw [hQ, map_mul, map_prod] at hzero
    have hprod_ne : (∏ q ∈ S,
        MvPolynomial.rename (Function.update id p.2 p.1)
          (MvPolynomial.X q.2 - MvPolynomial.X q.1 : MvPolynomial (Fin d) ℤ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro q hq
      have hq_lt := hlt q (Finset.mem_insert_of_mem hq)
      have hqp : q ≠ p := fun heq ↦ hpS (heq ▸ hq)
      rw [map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X, sub_ne_zero, ne_eq,
        MvPolynomial.X_inj, ← ne_eq]
      by_cases hq2 : q.2 = p.2 <;> by_cases hq1 : q.1 = p.2
      · omega
      · rw [Function.update_of_ne hq1, hq2, Function.update_self]
        intro heq; apply hqp; exact Prod.ext heq.symm hq2
      · rw [hq1, Function.update_self, Function.update_of_ne hq2]
        have hlt_p := hlt p (Finset.mem_insert_self p S)
        have hq2_gt : p.1 < q.2 := lt_trans hlt_p (hq1 ▸ hq_lt)
        exact hq2_gt.ne'
      · rw [Function.update_of_ne hq1, Function.update_of_ne hq2]; exact hq_lt.ne'
    obtain ⟨Q', hQ'⟩ := sub_X_dvd_of_rename_update_eq_zero p.1 p.2 Q
      ((mul_eq_zero.mp hzero).resolve_left hprod_ne)
    exact ⟨Q', by rw [Finset.prod_insert hpS, hQ, hQ']; ring⟩

private noncomputable def homogVec (R : Type*) [CommRing R] (d : ℕ) (N : Fin d → ℕ)
    (F : MvPolynomial (Fin d) R) : MvPolynomial (PairVar d) R :=
  ∑ γ ∈ F.support,
    F.coeff γ • ∏ s : Fin d, (pairX d s 0 ^ (N s - γ s) * pairX d s 1 ^ γ s)

private theorem homogVec_eq_sum_superset (R : Type*) [CommRing R] (d : ℕ) (N : Fin d → ℕ)
    (F : MvPolynomial (Fin d) R) {T : Finset (Fin d →₀ ℕ)} (hFT : F.support ⊆ T) :
    homogVec R d N F =
      ∑ γ ∈ T, F.coeff γ • ∏ s : Fin d, (pairX d s 0 ^ (N s - γ s) * pairX d s 1 ^ γ s) :=
  Finset.sum_subset hFT fun γ _ hγ ↦ by rw [Finsupp.notMem_support_iff.mp hγ, zero_smul]

private theorem homogVec_add (R : Type*) [CommRing R] (d : ℕ) (N : Fin d → ℕ)
    (F₁ F₂ : MvPolynomial (Fin d) R) :
    homogVec R d N (F₁ + F₂) = homogVec R d N F₁ + homogVec R d N F₂ := by
  classical
  rw [homogVec_eq_sum_superset R d N (F₁ + F₂) Finsupp.support_add,
    homogVec_eq_sum_superset R d N F₁ Finset.subset_union_left,
    homogVec_eq_sum_superset R d N F₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun γ _ ↦ by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]

private theorem homogVec_smul (R : Type*) [CommRing R] (d : ℕ) (N : Fin d → ℕ)
    (c : R) (F : MvPolynomial (Fin d) R) :
    homogVec R d N (c • F) = c • homogVec R d N F := by
  rw [homogVec_eq_sum_superset R d N (c • F) Finsupp.support_smul, homogVec, Finset.smul_sum]
  exact Finset.sum_congr rfl fun γ _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

private theorem homogVec_sum {R ι : Type*} [CommRing R] (d : ℕ) (N : Fin d → ℕ)
    (s : Finset ι) (F : ι → MvPolynomial (Fin d) R) :
    homogVec R d N (∑ i ∈ s, F i) = ∑ i ∈ s, homogVec R d N (F i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [homogVec]
  | insert i s his ih => rw [Finset.sum_insert his, homogVec_add, ih, Finset.sum_insert his]

private theorem homogVec_monomial (R : Type*) [CommRing R] (d : ℕ) (N : Fin d → ℕ)
    (γ : Fin d →₀ ℕ) (c : R) :
    homogVec R d N (MvPolynomial.monomial γ c) =
      c • ∏ s : Fin d, (pairX d s 0 ^ (N s - γ s) * pairX d s 1 ^ γ s) := by
  by_cases hc : c = 0
  · subst hc; simp [homogVec]
  · simp [homogVec, hc]

private theorem homogVec_mul (R : Type*) [CommRing R] (d : ℕ) (N₁ N₂ : Fin d → ℕ)
    {F₁ F₂ : MvPolynomial (Fin d) R}
    (h₁ : ∀ α ∈ F₁.support, ∀ s : Fin d, α s ≤ N₁ s)
    (h₂ : ∀ β ∈ F₂.support, ∀ s : Fin d, β s ≤ N₂ s) :
    homogVec R d N₁ F₁ * homogVec R d N₂ F₂ = homogVec R d (N₁ + N₂) (F₁ * F₂) := by
  conv_rhs => rw [F₁.as_sum, F₂.as_sum, Finset.sum_mul, homogVec_sum]
  conv_lhs => dsimp [homogVec]; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, homogVec_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [MvPolynomial.monomial_mul_monomial, homogVec_monomial, smul_mul_smul_comm,
    ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun s _ ↦ ?_
  have ha := h₁ α hα s; have hb := h₂ β hβ s
  have hexp : (N₁ s - α s) + (N₂ s - β s) = (N₁ + N₂) s - (α + β) s := by
    simp only [Pi.add_apply, Finsupp.add_apply]; omega
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, hexp]; rfl

private theorem fin_lt_add_gt_card (d : ℕ) (s : Fin d) :
    (Finset.univ.filter fun t : Fin d ↦ s < t).card +
      (Finset.univ.filter fun r : Fin d ↦ r < s).card = d - 1 := by
  have huniv : Finset.univ = insert s ((Finset.univ.filter fun t : Fin d ↦ s < t) ∪
      (Finset.univ.filter fun r : Fin d ↦ r < s)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    rcases lt_trichotomy x s with h | rfl | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h)
  have hdisj : Disjoint (Finset.univ.filter fun t : Fin d ↦ s < t)
      (Finset.univ.filter fun r : Fin d ↦ r < s) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hcard := congrArg Finset.card huniv
  have hs := s.2
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem (by simp),
    Finset.card_union_of_disjoint hdisj] at hcard; omega

private theorem degreeOf_X_sub_X_le (d : ℕ) (r t s : Fin d) :
    (MvPolynomial.X t - MvPolynomial.X r : MvPolynomial (Fin d) ℤ).degreeOf s ≤
      (if s = r then 1 else 0) + (if s = t then 1 else 0) := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun γ hγ ↦ ?_
  rcases Finset.mem_union.mp (Finsupp.support_sub hγ) with h | h <;>
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset h) <;>
    subst this <;> simp only [Finsupp.single_apply] <;> split_ifs <;> omega

private theorem homogVec_X_sub_X (d : ℕ) (r t : Fin d) (hrt : r ≠ t) :
    homogVec ℤ d (Pi.single r 1 + Pi.single t 1)
        (MvPolynomial.X t - MvPolynomial.X r : MvPolynomial (Fin d) ℤ) =
      pairDet d r t := by
  classical
  have hsub : (MvPolynomial.X t - MvPolynomial.X r : MvPolynomial (Fin d) ℤ) =
      MvPolynomial.monomial (Finsupp.single t 1) 1 +
      MvPolynomial.monomial (Finsupp.single r 1) (-1) := by
    rw [MvPolynomial.X, MvPolynomial.X, sub_eq_add_neg, ← map_neg]
  have hprod : ∀ a b : Fin d, a ≠ b →
      (∏ s : Fin d, (pairX d s 0 ^ ((Pi.single a 1 + Pi.single b 1 : Fin d → ℕ) s -
          Finsupp.single a 1 s) *
        pairX d s 1 ^ Finsupp.single a 1 s : MvPolynomial (PairVar d) ℤ)) =
      pairX d b 0 * pairX d a 1 := fun a b hab ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) _
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.prod_eq_one fun s hs ↦ by
        have hsb := (Finset.mem_erase.mp hs).1
        have hsa := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        simp [hsa, hsb],
      mul_one]
    simp [hab, hab.symm, mul_comm]
  have h1 := hprod t r hrt.symm
  rw [add_comm (Pi.single t 1) (Pi.single r 1)] at h1
  have h2 := hprod r t hrt
  rw [hsub, homogVec_add, homogVec_monomial, homogVec_monomial, h1, h2,
    one_smul, neg_smul, one_smul, ← sub_eq_add_neg, pairDet_def]
  ring

private theorem vandermondeQuot_exists (R : Type*) [CommRing R] (d i : ℕ) (hd : 1 ≤ d)
    (k : Fin d ↪o Fin (i + d - 1 + 1)) :
    ∃ H : bihomogSymmSubmodule R d i,
      vdmPair R d * (H : MvPolynomial (PairVar d) R) =
        (Matrix.of fun r s : Fin d ↦
          pairX d s 0 ^ (i + d - 1 - (k r).1) * pairX d s 1 ^ (k r).1).det := by
  let m := i + d - 1
  let P₀ : MvPolynomial (Fin d) ℤ :=
    (Matrix.of fun r s : Fin d ↦ (MvPolynomial.X s : MvPolynomial (Fin d) ℤ) ^ (k r).1).det
  let V₀ : MvPolynomial (Fin d) ℤ :=
    (Matrix.vandermonde (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℤ)).det
  let S : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hS_lt : ∀ p ∈ S, p.1 < p.2 := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hvdm_eq : V₀ = ∏ p ∈ S, (MvPolynomial.X p.2 - MvPolynomial.X p.1) := by
    dsimp [V₀]; rw [Matrix.det_vandermonde, Finset.prod_sigma']
    exact Finset.prod_bij (fun ⟨r, s⟩ _ ↦ (r, s))
      (fun ⟨r, s⟩ hrs ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_Ioi.mp (Finset.mem_sigma.mp hrs).2⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨r, s⟩ hrs ↦ ⟨⟨r, s⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_Ioi.mpr (Finset.mem_filter.mp hrs).2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  obtain ⟨Q, hQ⟩ : V₀ ∣ P₀ := by
    rw [hvdm_eq]
    refine finset_prod_sub_X_dvd d S hS_lt P₀ fun p hp ↦ ?_
    have hmat : MvPolynomial.rename (Function.update id p.2 p.1) P₀ =
        (Matrix.of fun r s : Fin d ↦
          (MvPolynomial.X (Function.update id p.2 p.1 s) :
            MvPolynomial (Fin d) ℤ) ^ (k r).1).det := by
      dsimp [P₀]; rw [AlgHom.map_det]; congr 1; ext r s; simp
    rw [hmat]
    exact Matrix.det_zero_of_column_eq (hS_lt p hp).ne fun r ↦ by
      simp [Function.update_of_ne (hS_lt p hp).ne]
  have hV₀_ne : V₀ ≠ 0 := by
    dsimp [V₀]; rw [Matrix.det_vandermonde]
    simp [Finset.prod_eq_zero_iff, sub_eq_zero, MvPolynomial.X_inj]
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun F : MvPolynomial (Fin d) ℤ ↦
      F.coeff (∑ r : Fin d, Finsupp.single r (k r).1)) h0
    dsimp [P₀] at hcoeff; rw [Matrix.det_apply] at hcoeff
    simp only [Matrix.of_apply, MvPolynomial.coeff_sum] at hcoeff
    have hperm_eq : ∀ σ : _root_.Equiv.Perm (Fin d),
        (∏ r : Fin d, (MvPolynomial.X r : MvPolynomial (Fin d) ℤ) ^ (k (σ r)).1) =
          MvPolynomial.monomial (∑ r : Fin d, Finsupp.single r (k (σ r)).1) 1 := fun σ ↦ by
      simp_rw [MvPolynomial.X_pow_eq_monomial, mvPoly_prod_monomial, Finset.prod_const_one]
    have hterm_coeff : ∀ (σ : _root_.Equiv.Perm (Fin d)) (m₀ : Fin d →₀ ℕ),
        (_root_.Equiv.Perm.sign σ •
          ∏ r : Fin d, (MvPolynomial.X r : MvPolynomial (Fin d) ℤ) ^ (k (σ r)).1).coeff m₀ =
        if (∑ r : Fin d, Finsupp.single r (k (σ r)).1) = m₀ then
          (_root_.Equiv.Perm.sign σ : ℤ) else 0 := fun σ m₀ ↦ by
      rw [hperm_eq]
      rcases Int.units_eq_one_or (_root_.Equiv.Perm.sign σ) with hs | hs
      · simp [hs, MvPolynomial.coeff_monomial]
      · simp [hs, MvPolynomial.coeff_monomial]; split_ifs <;> rfl
    simp_rw [hterm_coeff] at hcoeff
    rw [Finset.sum_eq_single 1] at hcoeff
    · simp at hcoeff
    · intro σ _ hσ1
      have hne : (∑ r : Fin d, Finsupp.single r (k (σ r)).1) ≠
          ∑ r : Fin d, Finsupp.single r (k r).1 := fun heq ↦ hσ1 <| by
        ext r
        have h1 := congrArg (fun m : Fin d →₀ ℕ ↦ m r) heq
        have hsum1 : (∑ x : Fin d, Finsupp.single x (k (σ x)).1) r = (k (σ r)).1 := by
          rw [Finsupp.finsetSum_apply, Finset.sum_eq_single r]
          · simp
          · intro x _ hx; simp [hx.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsum2 : (∑ x : Fin d, Finsupp.single x (k x).1) r = (k r).1 := by
          rw [Finsupp.finsetSum_apply, Finset.sum_eq_single r]
          · simp
          · intro x _ hx; simp [hx.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum1, hsum2] at h1
        exact congrArg Fin.val (k.injective (Fin.ext h1))
      simp [hne]
    · intro h1; exact absurd (Finset.mem_univ 1) h1
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hP₀_ne (by rw [hQ, h0, mul_zero])
  have hQ_symm : ∀ σ : _root_.Equiv.Perm (Fin d), MvPolynomial.rename σ Q = Q := fun σ ↦ by
    have hP_sym : MvPolynomial.rename σ P₀ = (_root_.Equiv.Perm.sign σ : ℤ) • P₀ := by
      have hm : MvPolynomial.rename σ P₀ = ((Matrix.of fun r s : Fin d ↦
          (MvPolynomial.X s : MvPolynomial (Fin d) ℤ) ^ (k r).1).submatrix id σ).det := by
        dsimp [P₀]; rw [AlgHom.map_det]; congr 1; ext r s; simp
      rw [hm, Matrix.det_permute' σ]; simp [P₀, zsmul_eq_mul]
    have hV_sym : MvPolynomial.rename σ V₀ = (_root_.Equiv.Perm.sign σ : ℤ) • V₀ := by
      have hm : MvPolynomial.rename σ V₀ = ((Matrix.vandermonde
          (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℤ)).submatrix σ id).det := by
        dsimp [V₀]; rw [AlgHom.map_det]; congr 1; ext r s; simp [Matrix.vandermonde]
      rw [hm, Matrix.det_permute σ]; simp [V₀, zsmul_eq_mul]
    have hmul : ((_root_.Equiv.Perm.sign σ : ℤ) • V₀) * MvPolynomial.rename σ Q =
        ((_root_.Equiv.Perm.sign σ : ℤ) • V₀) * Q := by
      calc ((_root_.Equiv.Perm.sign σ : ℤ) • V₀) * MvPolynomial.rename σ Q
          = MvPolynomial.rename σ V₀ * MvPolynomial.rename σ Q := by rw [← hV_sym]
        _ = MvPolynomial.rename σ (V₀ * Q) := (map_mul _ _ _).symm
        _ = MvPolynomial.rename σ P₀ := by rw [← hQ]
        _ = (_root_.Equiv.Perm.sign σ : ℤ) • P₀ := hP_sym
        _ = (_root_.Equiv.Perm.sign σ : ℤ) • (V₀ * Q) := by rw [hQ]
        _ = ((_root_.Equiv.Perm.sign σ : ℤ) • V₀) * Q := (smul_mul_assoc _ _ _).symm
    exact mul_left_cancel₀ (smul_ne_zero (Units.ne_zero _) hV₀_ne) hmul
  have hsum_pair_eq : (∑ p ∈ S, (Pi.single p.1 1 + Pi.single p.2 1 : Fin d → ℕ)) =
      fun _ ↦ d - 1 := by
    ext s; simp only [Finset.sum_apply, Pi.add_apply, Pi.single_apply, Finset.sum_add_distrib]
    have h1 : (∑ x ∈ S, if s = x.1 then (1 : ℕ) else 0) =
        (Finset.univ.filter fun t : Fin d ↦ s < t).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      refine Finset.card_bij (fun p _ ↦ p.2)
        (fun p hp ↦ by
          obtain ⟨hpS, hs1⟩ : p ∈ S ∧ s = p.1 := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1.symm ▸ hS_lt p hpS⟩)
        (fun p₁ hp₁ p₂ hp₂ (h : p₁.2 = p₂.2) ↦ by
          obtain ⟨_, h1⟩ : p₁ ∈ S ∧ s = p₁.1 := Finset.mem_filter.mp hp₁
          obtain ⟨_, h2⟩ : p₂ ∈ S ∧ s = p₂.1 := Finset.mem_filter.mp hp₂
          exact Prod.ext (h1.symm.trans h2) h)
        (fun t ht ↦ ⟨(s, t), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp ht).2⟩, rfl⟩, rfl⟩)
    have h2 : (∑ x ∈ S, if s = x.2 then (1 : ℕ) else 0) =
        (Finset.univ.filter fun r : Fin d ↦ r < s).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      refine Finset.card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ by
          obtain ⟨hpS, hs2⟩ : p ∈ S ∧ s = p.2 := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2.symm ▸ hS_lt p hpS⟩)
        (fun p₁ hp₁ p₂ hp₂ (h : p₁.1 = p₂.1) ↦ by
          obtain ⟨_, h1⟩ : p₁ ∈ S ∧ s = p₁.2 := Finset.mem_filter.mp hp₁
          obtain ⟨_, h2⟩ : p₂ ∈ S ∧ s = p₂.2 := Finset.mem_filter.mp hp₂
          exact Prod.ext h (h1.symm.trans h2))
        (fun r hr ↦ ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hr).2⟩, rfl⟩, rfl⟩)
    rw [h1, h2, fin_lt_add_gt_card d s]
  have hV_deg_le : ∀ s : Fin d, V₀.degreeOf s ≤ d - 1 := fun s ↦ by
    rw [hvdm_eq]; refine (MvPolynomial.degreeOf_prod_le s S _).trans ?_
    refine (Finset.sum_le_sum fun p _ ↦ degreeOf_X_sub_X_le d p.1 p.2 s).trans_eq ?_
    simpa [Finset.sum_add_distrib, Pi.single_apply] using congrFun hsum_pair_eq s
  have hV_deg_ge : ∀ s : Fin d, d - 1 ≤ V₀.degreeOf s := fun s ↦ by
    rw [hvdm_eq, MvPolynomial.degreeOf_prod_eq S _ (fun p hp ↦
      sub_ne_zero.mpr (fun h ↦ (hS_lt p hp).ne' ((MvPolynomial.X_inj _ _).mp h)))]
    have hge_fac : ∀ p ∈ S,
        ((if s = p.1 then 1 else 0) + (if s = p.2 then 1 else 0)) ≤
          (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin d) ℤ).degreeOf s := by
      intro p hp; have hlt := hS_lt p hp
      by_cases h1 : s = p.1 <;> by_cases h2 : s = p.2
      · omega
      · subst h1
        have hdeg1 := MvPolynomial.le_degreeOf_of_mem_support p.1 (by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.X, MvPolynomial.X, MvPolynomial.coeff_sub,
            MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          have hne : Finsupp.single p.2 1 ≠ Finsupp.single p.1 (1 : ℕ) :=
            fun h ↦ hlt.ne' (Finsupp.single_left_injective one_ne_zero h)
          simp [hne] :
          Finsupp.single p.1 1 ∈
            (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin d) ℤ).support)
        simpa [hlt.ne] using hdeg1
      · subst h2
        have hdeg2 := MvPolynomial.le_degreeOf_of_mem_support p.2 (by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.X, MvPolynomial.X, MvPolynomial.coeff_sub,
            MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          have hne : Finsupp.single p.1 1 ≠ Finsupp.single p.2 (1 : ℕ) :=
            fun h ↦ hlt.ne (Finsupp.single_left_injective one_ne_zero h)
          simp [hne] :
          Finsupp.single p.2 1 ∈
            (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin d) ℤ).support)
        simpa [hlt.ne'] using hdeg2
      · simp [h1, h2]
    refine (Finset.sum_le_sum hge_fac).trans_eq' ?_
    simpa [Finset.sum_add_distrib, Pi.single_apply] using congrFun hsum_pair_eq s
  have hQ_deg : ∀ α ∈ Q.support, ∀ s : Fin d, α s ≤ i := by
    intro α hα s
    have hdeg_eq := MvPolynomial.degreeOf_mul_eq (n := s) hV₀_ne hQ_ne
    rw [← hQ] at hdeg_eq
    have hP_deg : P₀.degreeOf s ≤ m := by
      dsimp [P₀]; rw [Matrix.det_apply, MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun γ hγ ↦ ?_
      obtain ⟨σ, _, hsupp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ)
      have hmon : (_root_.Equiv.Perm.sign σ •
          ∏ r : Fin d, Matrix.of (fun r' s' : Fin d ↦
            (MvPolynomial.X s' : MvPolynomial (Fin d) ℤ) ^ (k r').1) (σ r) r) =
          MvPolynomial.monomial (∑ r : Fin d, Finsupp.single r (k (σ r)).1)
            (_root_.Equiv.Perm.sign σ : ℤ) := by
        simp only [Matrix.of_apply]
        have hprod : (∏ r : Fin d, (MvPolynomial.X r : MvPolynomial (Fin d) ℤ) ^ (k (σ r)).1) =
            MvPolynomial.monomial (∑ r : Fin d, Finsupp.single r (k (σ r)).1) 1 := by
          simp_rw [MvPolynomial.X_pow_eq_monomial, mvPoly_prod_monomial, Finset.prod_const_one]
        rw [hprod]
        rcases Int.units_eq_one_or (_root_.Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      refine (MvPolynomial.le_degreeOf_of_mem_support s hsupp).trans ?_
      rw [hmon, MvPolynomial.degreeOf_monomial_eq _ _ (Units.ne_zero _),
        Finsupp.finsetSum_apply, Finset.sum_eq_single s]
      · simp only [Finsupp.single_eq_same]; exact Nat.lt_succ_iff.mp (k (σ s)).2
      · intro r _ hr; simp [hr.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hv := hV_deg_ge s; have hdeg' := hdeg_eq.symm
    have hQ_deg' : Q.degreeOf s ≤ i := by omega
    exact (MvPolynomial.le_degreeOf_of_mem_support s hα).trans hQ_deg'
  let H_Z : MvPolynomial (PairVar d) ℤ := homogVec ℤ d (fun _ ↦ i) Q
  have hH_Z_mem : H_Z ∈ bihomogSymmSubmodule ℤ d i := by
    refine ⟨?_, fun σ ↦ ?_⟩
    · refine hasPairDeg_sum d _ Q.support _ fun α hα ↦ hasPairDeg_smul d _ _ ?_
      have hconst : (fun _ : Fin d ↦ i) = ∑ s : Fin d, Pi.single s i := by ext s; simp
      conv in (fun _ : Fin d ↦ i) => rw [hconst]
      refine hasPairDeg_prod d (fun s ↦ Pi.single s i) Finset.univ _ fun s _ ↦ ?_
      have hs : (Pi.single s i : Fin d → ℕ) =
          (i - α s) • Pi.single s 1 + α s • Pi.single s 1 := by
        have hle := hQ_deg α hα s
        ext t; by_cases hts : t = s <;> simp [hts]; omega
      rw [hs]; exact hasPairDeg_mul d _ _ (hasPairDeg_pow d _ (hasPairDeg_pairX d s 0) _)
        (hasPairDeg_pow d _ (hasPairDeg_pairX d s 1) _)
    · dsimp [H_Z, homogVec]; rw [map_sum]; conv_rhs => rw [← hQ_symm σ]
      rw [MvPolynomial.support_rename_of_injective σ.injective,
        Finset.sum_image fun α₁ _ α₂ _ h ↦ Finsupp.mapDomain_injective σ.injective h]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [MvPolynomial.coeff_rename_mapDomain σ σ.injective Q α, map_smul, map_prod]; congr 1
      exact Finset.prod_equiv σ (fun _ ↦ by simp) fun s _ ↦ by
        simp [pairX_def, MvPolynomial.rename_X, pairPerm_toLex,
          Finsupp.mapDomain_apply_of_injective σ.injective]
  have hV₀_hom : homogVec ℤ d (fun _ ↦ d - 1) V₀ = vdmPair ℤ d := by
    rw [hvdm_eq, ← hsum_pair_eq]
    have hS_hom : ∀ S' ⊆ S,
        homogVec ℤ d (∑ p ∈ S', (Pi.single p.1 1 + Pi.single p.2 1))
          (∏ p ∈ S', (MvPolynomial.X p.2 - MvPolynomial.X p.1)) =
        ∏ p ∈ S', pairDet d p.1 p.2 := by
      intro S'; induction S' using Finset.induction with
      | empty => intro _; simp [homogVec]
      | insert p S'' hpS ih =>
        intro hsub; have hp_lt := hS_lt p (hsub (Finset.mem_insert_self p S''))
        rw [Finset.sum_insert hpS, Finset.prod_insert hpS, Finset.prod_insert hpS,
          ← ih (Finset.Subset.trans (Finset.subset_insert p S'') hsub),
          ← homogVec_X_sub_X d p.1 p.2 hp_lt.ne]
        refine (homogVec_mul ℤ d _ _ ?_ ?_).symm
        · intro α hα s
          exact (MvPolynomial.le_degreeOf_of_mem_support s hα).trans
            ((degreeOf_X_sub_X_le d p.1 p.2 s).trans_eq (by simp [Pi.single_apply]))
        · intro β hβ s; exact (MvPolynomial.le_degreeOf_of_mem_support s hβ).trans
            ((MvPolynomial.degreeOf_prod_le s S'' _).trans <|
              (Finset.sum_le_sum fun q _ ↦ degreeOf_X_sub_X_le d q.1 q.2 s).trans_eq <| by
                simp [Finset.sum_add_distrib, Pi.single_apply])
    rw [hS_hom S Finset.Subset.rfl, vdmPair, Finset.prod_sigma']
    exact Finset.prod_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr (hS_lt p hp)⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨r, s⟩ hrs ↦ ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_Ioi.mp (Finset.mem_sigma.mp hrs).2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hmul_Z : vdmPair ℤ d * H_Z =
      (Matrix.of fun r s : Fin d ↦
        pairX d s 0 ^ (m - (k r).1) * pairX d s 1 ^ (k r).1).det := by
    rw [← hV₀_hom]
    have hV_deg : ∀ α ∈ V₀.support, ∀ s : Fin d, α s ≤ d - 1 :=
      fun α hα s ↦ (MvPolynomial.le_degreeOf_of_mem_support s hα).trans (hV_deg_le s)
    have hmul' := homogVec_mul ℤ d (fun _ ↦ d - 1) (fun _ ↦ i) hV_deg hQ_deg
    have hsum_m : (fun _ : Fin d ↦ d - 1) + (fun _ : Fin d ↦ i) = fun _ ↦ m := by
      ext s; simp [m]; omega
    rw [hmul', hsum_m, ← hQ]
    dsimp [P₀]; rw [Matrix.det_apply, Matrix.det_apply, homogVec_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.of_apply]
    have hsign_hom : homogVec ℤ d (fun _ ↦ m)
        (_root_.Equiv.Perm.sign σ •
          ∏ r : Fin d, (MvPolynomial.X r : MvPolynomial (Fin d) ℤ) ^ (k (σ r)).1) =
        _root_.Equiv.Perm.sign σ • homogVec ℤ d (fun _ ↦ m)
          (∏ r : Fin d, (MvPolynomial.X r : MvPolynomial (Fin d) ℤ) ^ (k (σ r)).1) := by
      rcases Int.units_eq_one_or (_root_.Equiv.Perm.sign σ) with hs | hs
      · simp [hs]
      · rw [hs]; simpa using homogVec_smul ℤ d (fun _ ↦ m) (-1 : ℤ)
          (∏ r : Fin d, (MvPolynomial.X r : MvPolynomial (Fin d) ℤ) ^ (k (σ r)).1)
    rw [hsign_hom]; congr 1
    have hmon : (∏ r : Fin d, (MvPolynomial.X r : MvPolynomial (Fin d) ℤ) ^ (k (σ r)).1) =
        MvPolynomial.monomial (∑ r : Fin d, Finsupp.single r (k (σ r)).1) 1 := by
      simp_rw [MvPolynomial.X_pow_eq_monomial, mvPoly_prod_monomial, Finset.prod_const_one]
    rw [hmon, homogVec_monomial, one_smul]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hsum_val : (∑ r : Fin d, Finsupp.single r (k (σ r)).1) s = (k (σ s)).1 := by
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single s]
      · simp
      · intro r _ hr; simp [hr.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_val]
  let φ : MvPolynomial (PairVar d) ℤ →+* MvPolynomial (PairVar d) R :=
    MvPolynomial.map (Int.castRingHom R)
  have hH_R_mem : φ H_Z ∈ bihomogSymmSubmodule R d i :=
    ⟨fun m' hm' r ↦ hH_Z_mem.1 m' (MvPolynomial.support_map_subset _ _ hm') r,
      fun σ ↦ by rw [← MvPolynomial.map_rename, hH_Z_mem.2 σ]⟩
  refine ⟨⟨φ H_Z, hH_R_mem⟩, ?_⟩
  have hmap_mul := congrArg φ hmul_Z; rw [map_mul] at hmap_mul
  have hvdm_map : φ (vdmPair ℤ d) = vdmPair R d := by
    simp [φ, vdmPair, pairDet_def, pairX_def]
  have hdet_map : φ ((Matrix.of fun r s : Fin d ↦
      pairX d s 0 ^ (m - (k r).1) * pairX d s 1 ^ (k r).1).det) =
      (Matrix.of fun r s : Fin d ↦
        pairX d s 0 ^ (m - (k r).1) * pairX d s 1 ^ (k r).1).det := by
    rw [RingHom.map_det]; congr 1; ext r s; simp [φ, pairX_def]
  rwa [hvdm_map, hdet_map] at hmap_mul

private theorem emb_step_le {d n : ℕ} (k : Fin d ↪o Fin n) {a b : ℕ} (hab : a ≤ b)
    (hb : b < d) : (k ⟨a, by omega⟩).1 + (b - a) ≤ (k ⟨b, hb⟩).1 := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; omega
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · omega
    · have h1 := ih (by omega) (by omega)
      have h2 : (k ⟨b, by omega⟩).1 < (k ⟨b + 1, hb⟩).1 :=
        k.strictMono (by simp [Fin.lt_def])
      omega

private noncomputable def powersetCardEquivMonotone (d i : ℕ) :
    Set.powersetCard (Fin (i + d - 1 + 1)) d ≃ { f : Fin d → Fin (i + 1) // Monotone f } where
  toFun S :=
    let k := Set.powersetCard.ofFinEmbEquiv.symm S
    ⟨fun r ↦ ⟨(k r).1 - r.1, by
        have hr_lt : r.1 < d := r.2
        have htop := emb_step_le k (by omega : r.1 ≤ d - 1) (by omega)
        have hrr : (k ⟨r.1, by omega⟩).1 = (k r).1 := rfl
        rw [hrr] at htop
        have hmax := Nat.lt_succ_iff.mp (k ⟨d - 1, by omega⟩).2
        omega⟩,
      fun r₁ r₂ hrs ↦ by
        rcases eq_or_lt_of_le hrs with rfl | hlt
        · exact le_rfl
        · have h := emb_step_le k (Fin.le_def.mp hlt.le) r₂.2
          have hr₁ : (k ⟨r₁.1, by omega⟩).1 = (k r₁).1 := rfl
          have hr₂ : (k ⟨r₂.1, r₂.2⟩).1 = (k r₂).1 := rfl
          rw [hr₁, hr₂] at h
          have hlt' : r₁.1 < r₂.1 := hlt
          change (k r₁).1 - r₁.1 ≤ (k r₂).1 - r₂.1; omega⟩
  invFun f :=
    Set.powersetCard.ofFinEmbEquiv
      ⟨⟨fun r ↦ ⟨(f.1 r).1 + r.1, by have := (f.1 r).2; omega⟩, fun r₁ r₂ heq ↦ by
        have hv : (f.1 r₁).1 + r₁.1 = (f.1 r₂).1 + r₂.1 := congrArg Fin.val heq
        ext; by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have : (f.1 r₁).1 ≤ (f.1 r₂).1 := f.2 (Fin.le_def.mpr h.le); omega
        · have : (f.1 r₂).1 ≤ (f.1 r₁).1 := f.2 (Fin.le_def.mpr h.le); omega⟩,
        by
          intro r₁ r₂
          refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
          · by_contra! hle
            have : (f.1 r₂).1 ≤ (f.1 r₁).1 := f.2 hle.le
            have : r₂.1 < r₁.1 := hle
            have hlt' : (f.1 r₁).1 + r₁.1 ≤ (f.1 r₂).1 + r₂.1 := hlt; omega
          · have : (f.1 r₁).1 ≤ (f.1 r₂).1 := f.2 hlt
            have : r₁.1 ≤ r₂.1 := hlt
            change (f.1 r₁).1 + r₁.1 ≤ (f.1 r₂).1 + r₂.1; omega⟩
  left_inv S := by
    have hk_ge : ∀ r : Fin d, r.1 ≤ (Set.powersetCard.ofFinEmbEquiv.symm S r).1 := fun r ↦ by
      have h0 := emb_step_le (Set.powersetCard.ofFinEmbEquiv.symm S) (Nat.zero_le r.1) r.2
      have hrr : (Set.powersetCard.ofFinEmbEquiv.symm S ⟨r.1, r.2⟩).1 =
        (Set.powersetCard.ofFinEmbEquiv.symm S r).1 := rfl
      rw [hrr] at h0; omega
    apply Set.powersetCard.ofFinEmbEquiv.symm.injective
    rw [_root_.Equiv.symm_apply_apply]; ext r
    exact Nat.sub_add_cancel (hk_ge r)
  right_inv f := by
    ext r
    simp only [_root_.Equiv.symm_apply_apply]
    exact Nat.add_sub_cancel _ _

private theorem vdmPair_monic (R : Type*) [CommRing R] (d : ℕ) :
    (vdmPair R d).Monic toLex ∧
      (∀ [Nontrivial R], (vdmPair R d).supDegree toLex = toLex (∑ r : Fin d,
        (Finsupp.single (toLex (r, (0 : Fin 2))) (d - 1 - r.1) +
          Finsupp.single (toLex (r, (1 : Fin 2))) r.1))) := by
  classical
  have hpair_monic : ∀ r s : Fin d, r < s →
      (pairDet (R := R) d r s).Monic toLex ∧
      (∀ [Nontrivial R], (pairDet (R := R) d r s).supDegree toLex =
        toLex (Finsupp.single (toLex (r, (0 : Fin 2))) 1 +
          Finsupp.single (toLex (s, (1 : Fin 2))) 1)) := by
    intro r s hrs
    rcases subsingleton_or_nontrivial R with hsub | hnontriv
    · refine ⟨Subsingleton.elim _ _, ?_⟩
      intro _; exact absurd (Subsingleton.elim (0 : R) 1) zero_ne_one
    · let m₁ : PairVar d →₀ ℕ :=
        Finsupp.single (toLex (r, (0 : Fin 2))) 1 + Finsupp.single (toLex (s, (1 : Fin 2))) 1
      let m₂ : PairVar d →₀ ℕ :=
        Finsupp.single (toLex (r, (1 : Fin 2))) 1 + Finsupp.single (toLex (s, (0 : Fin 2))) 1
      have hdet_eq : (pairDet (R := R) d r s) =
          AddMonoidAlgebra.single m₁ (1 : R) + (-AddMonoidAlgebra.single m₂ (1 : R)) := by
        rw [pairDet_def, sub_eq_add_neg, pairX_def, pairX_def, pairX_def, pairX_def, MvPolynomial.X,
          MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
        rfl
      have hlt : (-AddMonoidAlgebra.single m₂ (1 : R)).supDegree toLex <
          (AddMonoidAlgebra.single m₁ (1 : R)).supDegree toLex := by
        rw [AddMonoidAlgebra.supDegree_neg,
          AddMonoidAlgebra.supDegree_single_ne_zero _ one_ne_zero,
          AddMonoidAlgebra.supDegree_single_ne_zero _ one_ne_zero, Finsupp.Lex.lt_iff]
        refine ⟨toLex (r, (0 : Fin 2)), fun q hq ↦ ?_, ?_⟩
        · obtain ⟨⟨t, j⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ PairVar d).surjective q
          have htr : t < r := by
            rcases Prod.Lex.lt_iff.mp hq with h | ⟨_, hj⟩
            · exact h
            · exact absurd hj (Fin.not_lt_zero j)
          have h1 : toLex (r, (0 : Fin 2)) ≠ toLex (t, j) :=
            fun h ↦ htr.ne' (congrArg (fun p : PairVar d ↦ (ofLex p).1) h)
          have h2 : toLex (s, (1 : Fin 2)) ≠ toLex (t, j) :=
            fun h ↦ (lt_trans htr hrs).ne' (congrArg (fun p : PairVar d ↦ (ofLex p).1) h)
          have h3 : toLex (r, (1 : Fin 2)) ≠ toLex (t, j) :=
            fun h ↦ htr.ne' (congrArg (fun p : PairVar d ↦ (ofLex p).1) h)
          have h4 : toLex (s, (0 : Fin 2)) ≠ toLex (t, j) :=
            fun h ↦ (lt_trans htr hrs).ne' (congrArg (fun p : PairVar d ↦ (ofLex p).1) h)
          simp [m₁, m₂, h1, h2, h3, h4]
        · have hne2 : toLex (s, (0 : Fin 2)) ≠ toLex (r, (0 : Fin 2)) :=
            fun h ↦ hrs.ne' (congrArg (fun p : PairVar d ↦ (ofLex p).1) h)
          simp [m₁, m₂, hne2]
      refine ⟨?_, ?_⟩
      · rw [AddMonoidAlgebra.Monic, hdet_eq, AddMonoidAlgebra.leadingCoeff_add_eq_left hlt,
          AddMonoidAlgebra.leadingCoeff_single toLex.injective]
      · intro _
        rw [hdet_eq, AddMonoidAlgebra.supDegree_add_eq_left hlt,
          AddMonoidAlgebra.supDegree_single_ne_zero _ one_ne_zero]
  have hrow : ∀ r : Fin d,
      (∏ s ∈ Finset.Ioi r, pairDet (R := R) d r s).Monic toLex ∧
      (∀ [Nontrivial R], (∏ s ∈ Finset.Ioi r, pairDet (R := R) d r s).supDegree toLex =
        toLex (∑ s ∈ Finset.Ioi r, (Finsupp.single (toLex (r, (0 : Fin 2))) 1 +
          Finsupp.single (toLex (s, (1 : Fin 2))) 1))) := fun r ↦
    prod_monic (Finset.Ioi r) (pairDet d r)
      (fun s ↦ Finsupp.single (toLex (r, (0 : Fin 2))) 1 +
        Finsupp.single (toLex (s, (1 : Fin 2))) 1)
      (fun s hs ↦ (hpair_monic r s (Finset.mem_Ioi.mp hs)).1)
      (fun s hs _ ↦ (hpair_monic r s (Finset.mem_Ioi.mp hs)).2)
  have hall := prod_monic Finset.univ
    (fun r : Fin d ↦ ∏ s ∈ Finset.Ioi r, pairDet (R := R) d r s)
    (fun r : Fin d ↦ ∑ s ∈ Finset.Ioi r, (Finsupp.single (toLex (r, (0 : Fin 2))) 1 +
      Finsupp.single (toLex (s, (1 : Fin 2))) 1))
    (fun r _ ↦ (hrow r).1) (fun r _ _ ↦ (hrow r).2)
  refine ⟨hall.1, ?_⟩
  intro _
  rw [vdmPair, hall.2]; apply congrArg toLex
  refine Finsupp.ext fun p ↦ ?_
  obtain ⟨⟨t, j⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ PairVar d).surjective p
  rcases j with ⟨_ | _ | j, hj⟩
  · rw [show (⟨0, hj⟩ : Fin 2) = 0 from rfl]
    simp only [Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply,
      toLex.injective.eq_iff, Prod.mk.injEq]
    rw [Finset.sum_eq_single t]
    · simp [Fin.card_Ioi]
    · intro r _ hrt; exact Finset.sum_eq_zero fun s _ ↦ by simp [hrt]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  · rw [show (⟨1, hj⟩ : Fin 2) = 1 from rfl]
    simp only [Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply,
      toLex.injective.eq_iff, Prod.mk.injEq]
    have hcomm : (∑ x : Fin d, ∑ i ∈ Finset.Ioi x,
        ((if x = t ∧ (0 : Fin 2) = 1 then (1 : ℕ) else 0) +
          (if i = t ∧ True then 1 else 0))) =
        ∑ r : Fin d, ∑ s ∈ Finset.Ioi r, (if s = t then (1 : ℕ) else 0) :=
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by simp
    have hsigma : (∑ r : Fin d, ∑ s ∈ Finset.Ioi r, (if s = t then (1 : ℕ) else 0)) =
        ∑ x ∈ Finset.univ.sigma (fun r : Fin d ↦ Finset.Ioi r),
          if x.2 = t then (1 : ℕ) else 0 :=
      Finset.sum_sigma' (s := Finset.univ) (t := fun r : Fin d ↦ Finset.Ioi r)
        (f := fun _ s ↦ if s = t then (1 : ℕ) else 0)
    rw [hcomm, hsigma]
    have hcard : (∑ x ∈ Finset.univ.sigma (fun r : Fin d ↦ Finset.Ioi r),
        if x.2 = t then (1 : ℕ) else 0) =
        (Finset.univ.filter fun r : Fin d ↦ r.1 < t.1).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      refine Finset.card_bij (fun x _ ↦ x.1)
        (fun x hx ↦ by
          obtain ⟨hxs, hxt⟩ := Finset.mem_filter.mp hx
          have hlt : x.1 < x.2 := Finset.mem_Ioi.mp (Finset.mem_sigma.mp hxs).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp (hxt ▸ hlt)⟩)
        (fun x₁ hx₁ x₂ hx₂ h ↦ by
          have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
          ext <;> simp [h, h1, h2])
        (fun r hr ↦ ⟨⟨r, t⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr (Fin.lt_def.mpr (Finset.mem_filter.mp hr).2)⟩,
          rfl⟩, rfl⟩)
    rw [hcard, card_filter_lt_eq d t.1 (le_of_lt t.2), Finset.sum_eq_single t]
    · simp
    · intro r _ hrt; simp [hrt]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  · omega

private theorem extToPoly_basis_monic (R : Type) [CommRing R] (d m : ℕ)
    (S : Set.powersetCard (Fin (m + 1)) d) :
    (extToPoly R d m ((symFinTwoBasis R m).exteriorPower d S)).Monic toLex ∧
      (∀ [Nontrivial R],
        (extToPoly R d m ((symFinTwoBasis R m).exteriorPower d S)).supDegree toLex =
          toLex (monomOfTuple d m fun s ↦
            ⟨(Set.powersetCard.ofFinEmbEquiv.symm S s).1,
              (Set.powersetCard.ofFinEmbEquiv.symm S s).2⟩)) := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · refine ⟨Subsingleton.elim _ _, ?_⟩
    intro _; exact absurd (Subsingleton.elim (0 : R) 1) zero_ne_one
  · let k := Set.powersetCard.ofFinEmbEquiv.symm S
    have hext : extToPoly R d m ((symFinTwoBasis R m).exteriorPower d S) =
        ∑ σ : _root_.Equiv.Perm (Fin d), ((_root_.Equiv.Perm.sign σ : ℤ) : R) •
          AddMonoidAlgebra.single
            (monomOfTuple d m fun s ↦ ⟨(k (σ s)).1, (k (σ s)).2⟩) (1 : R) := by
      rw [_root_.exteriorPower.basis_apply, _root_.exteriorPower.ιMulti_family, extToPoly_ιMulti,
        Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Matrix.of_apply, Function.comp_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul R]
      congr 1
      simp_rw [symToPolyPair_symFinTwoBasis, pairX_def, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, mvPoly_prod_monomial, Finset.prod_const_one,
        monomOfTuple_def]
      rfl
    let term : _root_.Equiv.Perm (Fin d) → MvPolynomial (PairVar d) R := fun σ ↦
      ((_root_.Equiv.Perm.sign σ : ℤ) : R) •
        AddMonoidAlgebra.single
          (monomOfTuple d m fun s ↦ ⟨(k (σ s)).1, (k (σ s)).2⟩) (1 : R)
    have hmax : ∀ σ ∈ (Finset.univ : Finset (_root_.Equiv.Perm (Fin d))), σ ≠ 1 →
        (term σ).supDegree toLex < (term 1).supDegree toLex := by
      intro σ _ hσ1
      have hdeg_σ : (term σ).supDegree toLex =
          toLex (monomOfTuple d m fun s ↦ ⟨(k (σ s)).1, (k (σ s)).2⟩) := by
        have hu : ((_root_.Equiv.Perm.sign σ : ℤ) : R) ≠ 0 := by
          rcases Int.units_eq_one_or (_root_.Equiv.Perm.sign σ) with h | h <;>
            simp [h, one_ne_zero]
        have hlc1 : (AddMonoidAlgebra.single
            (monomOfTuple d m fun s ↦ ⟨(k (σ s)).1, (k (σ s)).2⟩)
            (1 : R)).leadingCoeff toLex = 1 :=
          AddMonoidAlgebra.leadingCoeff_single toLex.injective _ _
        exact smul_supDegree_eq (u := (1 : Rˣ))
          (AddMonoidAlgebra.supDegree_single_ne_zero _ one_ne_zero) hlc1 hu
      have hdeg_1 : (term 1).supDegree toLex =
          toLex (monomOfTuple d m fun s ↦ ⟨(k s).1, (k s).2⟩) := by
        have h1 : (term 1) = AddMonoidAlgebra.single
            (monomOfTuple d m fun s ↦ ⟨(k s).1, (k s).2⟩) (1 : R) := by simp [term]
        rw [h1, AddMonoidAlgebra.supDegree_single_ne_zero _ one_ne_zero]
      rw [hdeg_σ, hdeg_1, toLex_monomOfTuple_lt_iff]
      have hne_set : (Finset.univ.filter fun s : Fin d ↦ σ s ≠ s).Nonempty := by
        by_contra! hempty; apply hσ1; ext s; by_contra hs
        exact Finset.notMem_empty s (hempty ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun h ↦ hs (congrArg Fin.val h)⟩)
      let s₀ := (Finset.univ.filter fun s : Fin d ↦ σ s ≠ s).min' hne_set
      have hs₀_ne : σ s₀ ≠ s₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hne_set)).2
      have hlt_fix : ∀ s : Fin d, s < s₀ → σ s = s := fun s hs ↦ by
        by_contra hne
        exact not_le_of_gt hs
          (Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      have hs₀_lt : s₀ < σ s₀ := by
        rcases lt_trichotomy s₀ (σ s₀) with h | h | h
        · exact h
        · exact absurd h.symm hs₀_ne
        · exact absurd (σ.injective (hlt_fix (σ s₀) h)) hs₀_ne
      exact ⟨s₀, fun s hs ↦ by simp [hlt_fix s hs], k.strictMono hs₀_lt⟩
    have hsum := AddMonoidAlgebra.supDegree_leadingCoeff_sum_eq
      (Finset.mem_univ (1 : _root_.Equiv.Perm (Fin d))) hmax
    have h1_eq : (term 1) = AddMonoidAlgebra.single
        (monomOfTuple d m fun s ↦ ⟨(k s).1, (k s).2⟩) (1 : R) := by simp [term]
    have h1_lead : (term 1).leadingCoeff toLex = 1 := by
      rw [h1_eq, AddMonoidAlgebra.leadingCoeff_single toLex.injective]
    have h1_deg : (term 1).supDegree toLex =
        toLex (monomOfTuple d m fun s ↦ ⟨(k s).1, (k s).2⟩) := by
      rw [h1_eq, AddMonoidAlgebra.supDegree_single_ne_zero _ one_ne_zero]
    rw [hext]
    exact ⟨hsum.2.trans h1_lead, fun [_] ↦ hsum.1.trans h1_deg⟩

private noncomputable def extEquivBihomogSymm {R : Type} {G : Type*} [CommRing R] [Group G]
    (ρ : Representation R G (Fin 2 → R)) (hρ : ρ.IsSpecialLinearFinTwo)
    (d i : ℕ) (hd : 1 ≤ d) :
    ((ρ.symmetricPower (i + d - 1)).exteriorPower d).Equiv (bihomogSymmRep ρ d i) := by
  let m := i + d - 1
  let b := (symFinTwoBasis R m).exteriorPower d
  let q : Set.powersetCard (Fin (m + 1)) d → bihomogSymmSubmodule R d i :=
    fun S ↦ Classical.choose (vandermondeQuot_exists R d i hd
      (Set.powersetCard.ofFinEmbEquiv.symm S))
  have hq : ∀ S : Set.powersetCard (Fin (m + 1)) d,
      vdmPair R d * (q S : MvPolynomial (PairVar d) R) = extToPoly R d m (b S) := fun S ↦ by
    have hspec := Classical.choose_spec (vandermondeQuot_exists R d i hd
      (Set.powersetCard.ofFinEmbEquiv.symm S))
    rw [hspec, _root_.exteriorPower.basis_apply, _root_.exteriorPower.ιMulti_family,
      extToPoly_ιMulti]
    apply congrArg Matrix.det
    refine Matrix.ext fun r s ↦ ?_
    exact (symToPolyPair_symFinTwoBasis (R := R) m d s _).symm
  let Φ : ⋀[R]^d (Sym[R]^m (Fin 2 → R)) →ₗ[R] bihomogSymmSubmodule R d i := b.constr R q
  have hΦ_mul : ∀ x, vdmPair R d * (Φ x : MvPolynomial (PairVar d) R) = extToPoly R d m x := by
    intro x; have hx : x = ∑ S, (b.repr x S) • b S := (b.sum_repr x).symm
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [map_sum, Submodule.coe_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_smul, SetLike.val_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      ← mul_assoc, mul_comm (vdmPair R d) _, mul_assoc, ← MvPolynomial.algebraMap_eq,
      ← Algebra.smul_def, b.constr_basis, hq S, map_smul, Algebra.smul_def,
      MvPolynomial.algebraMap_eq]
  have hq_monic : ∀ f : { f : Fin d → Fin (i + 1) // Monotone f },
      (q ((powersetCardEquivMonotone d i).symm f) : MvPolynomial (PairVar d) R).Monic toLex :=
    fun f ↦ by
      have hmul_f := hq ((powersetCardEquivMonotone d i).symm f)
      have hv_mon := (vdmPair_monic R d).1
      have he_mon := (extToPoly_basis_monic R d m ((powersetCardEquivMonotone d i).symm f)).1
      rw [AddMonoidAlgebra.Monic, ← hv_mon.leadingCoeff_mul_eq_right toLex.injective toLex_add,
        hmul_f, he_mon]
  have hΦ_bij : Function.Bijective Φ := by
    refine bijective_of_basis_bihomogSymm d i b (powersetCardEquivMonotone d i) Φ
      (fun f ↦ by rw [b.constr_basis, hq_monic f]; exact isUnit_one) fun f _ ↦ ?_
    rw [b.constr_basis]
    have hmul_f := hq ((powersetCardEquivMonotone d i).symm f)
    have hv_mon := (vdmPair_monic R d).1
    have hv_deg := (vdmPair_monic R d).2
    have he_deg := (extToPoly_basis_monic R d m ((powersetCardEquivMonotone d i).symm f)).2
    have hq_ne : (q ((powersetCardEquivMonotone d i).symm f) :
        MvPolynomial (PairVar d) R) ≠ 0 := (hq_monic f).ne_zero
    have hdeg_sum := hv_mon.supDegree_mul_of_ne_zero_right toLex.injective toLex_add hq_ne
    rw [hmul_f, he_deg, hv_deg] at hdeg_sum
    have hdeg_sum' := congrArg ofLex hdeg_sum
    rw [ofLex_toLex, ofLex_add, ofLex_toLex] at hdeg_sum'
    have hsub : ofLex ((q ((powersetCardEquivMonotone d i).symm f) :
        MvPolynomial (PairVar d) R).supDegree toLex) = monomOfTuple d i f.1 := by
      refine add_left_cancel (a := ∑ r : Fin d,
          (Finsupp.single (toLex (r, (0 : Fin 2))) (d - 1 - r.1) +
            Finsupp.single (toLex (r, (1 : Fin 2))) r.1)) ?_
      rw [← hdeg_sum']
      refine Finsupp.ext fun p ↦ ?_
      obtain ⟨⟨r, j⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ PairVar d).surjective p
      have hk_eq : (Set.powersetCard.ofFinEmbEquiv.symm
          ((powersetCardEquivMonotone d i).symm f) r).1 = (f.1 r).1 + r.1 := by
        simp [powersetCardEquivMonotone]; rfl
      rcases j with ⟨_ | _ | j, hj⟩
      · rw [show (⟨0, hj⟩ : Fin 2) = 0 from rfl]
        simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
          toLex.injective.eq_iff, Prod.mk.injEq]
        rw [monomOfTuple_apply_zero, monomOfTuple_apply_zero, hk_eq]
        have hsum_r : (∑ r' : Fin d,
            ((if r' = r ∧ True then d - 1 - r'.1 else 0) +
              (if r' = r ∧ (1 : Fin 2) = 0 then r'.1 else 0))) = d - 1 - r.1 := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hr'; simp [hr']
          · intro hr; exact absurd (Finset.mem_univ r) hr
        rw [hsum_r]; have : r.1 ≤ d - 1 := by omega
        have : (f.1 r).1 ≤ i := Nat.lt_succ_iff.mp (f.1 r).2; omega
      · rw [show (⟨1, hj⟩ : Fin 2) = 1 from rfl]
        simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
          toLex.injective.eq_iff, Prod.mk.injEq]
        rw [monomOfTuple_apply_one, monomOfTuple_apply_one, hk_eq]
        have hsum_r : (∑ r' : Fin d,
            ((if r' = r ∧ (0 : Fin 2) = 1 then d - 1 - r'.1 else 0) +
              (if r' = r ∧ True then r'.1 else 0))) = r.1 := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hr'; simp [hr']
          · intro hr; exact absurd (Finset.mem_univ r) hr
        rw [hsum_r, add_comm]
      · omega
    exact congrArg toLex hsub
  refine .mk (LinearEquiv.ofBijective Φ hΦ_bij) fun g ↦ ?_
  refine LinearMap.ext_on (_root_.exteriorPower.ιMulti_span R d (Sym[R]^m (Fin 2 → R))) ?_
  rintro _ ⟨u, rfl⟩; apply Subtype.ext
  suffices hsub0 : (Φ (((ρ.symmetricPower m).exteriorPower d g)
        (_root_.exteriorPower.ιMulti R d u)) : MvPolynomial (PairVar d) R) -
      mvPolyPairAction R d (ρ g) (Φ (_root_.exteriorPower.ιMulti R d u)) = 0 by
    simpa [sub_eq_zero] using hsub0
  rw [← AddMonoidAlgebra.leadingCoeff_eq_zero toLex.injective,
    ← (vdmPair_monic R d).1.leadingCoeff_mul_eq_right toLex.injective toLex_add, mul_sub]
  have hmul_eq : vdmPair R d * (Φ (((ρ.symmetricPower m).exteriorPower d g)
        (_root_.exteriorPower.ιMulti R d u)) : MvPolynomial (PairVar d) R) =
      vdmPair R d * mvPolyPairAction R d (ρ g) (Φ (_root_.exteriorPower.ιMulti R d u)) := by
    rw [hΦ_mul, extToPoly_equivariant, ← hΦ_mul, map_mul, mvPolyPairAction_vdmPair ρ hρ d g]
  rw [hmul_eq, sub_self, AddMonoidAlgebra.leadingCoeff_zero]

private noncomputable def pairingDualEquiv {R G M : Type*}
    [CommRing R] [Group G] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (σ : Representation R G M) (d : ℕ) :
    (σ.dual.exteriorPower d).Equiv (σ.exteriorPower d).dual := by
  refine .mk (LinearEquiv.ofBijective (_root_.exteriorPower.pairingDual R M d)
    (_root_.exteriorPower.bijective_pairingDual R M d)) fun g ↦ ?_
  refine LinearMap.ext_on (_root_.exteriorPower.ιMulti_span R d (Module.Dual R M)) ?_
  rintro _ ⟨f, rfl⟩
  refine LinearMap.ext_on (_root_.exteriorPower.ιMulti_span R d M) ?_
  rintro _ ⟨v, rfl⟩
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.ofBijective_apply, exteriorPower_apply_ιMulti, dual_apply,
    Module.Dual.transpose_apply, _root_.exteriorPower.pairingDual_ιMulti_ιMulti]

/-- **Characteristic-free symmetric-to-exterior plethysm isomorphism**: for any 2-dimensional
special linear representation `ρ` over a commutative ring `R` and any `1 ≤ d`,
`S^d(S^i(R^2)^*)` is equivariantly equivalent to `⋀^d(S^{i + d - 1}(R^2)^*)`. -/
noncomputable def symDualEquivExteriorDual {R : Type} {G : Type*} [CommRing R] [Group G]
    (ρ : Representation R G (Fin 2 → R)) (hρ : ρ.IsSpecialLinearFinTwo)
    (d i : ℕ) (hd : 1 ≤ d) :
    ((ρ.symmetricPower i).dual.symmetricPower d).Equiv
      ((ρ.symmetricPower (i + d - 1)).dual.exteriorPower d) := by
  have h1 : ((ρ.symmetricPower (i + d - 1)).exteriorPower d).Equiv
      ((ρ.symmetricPower i).dual.symmetricPower d).dual :=
    (extEquivBihomogSymm ρ hρ d i hd).trans (dualSymDualToBihomogEquiv ρ d i).symm
  have h2 := Representation.Equiv.dual h1
  have : Module.Free R (Sym[R]^i (Fin 2 → R)) := Module.Free.of_basis (symFinTwoBasis R i)
  have : Module.Finite R (Sym[R]^i (Fin 2 → R)) := Module.Finite.of_basis (symFinTwoBasis R i)
  have : Module.Free R (Module.Dual R (Sym[R]^i (Fin 2 → R))) :=
    Module.Free.of_basis (dualSymFinTwoBasis R i)
  have : Module.Finite R (Module.Dual R (Sym[R]^i (Fin 2 → R))) :=
    Module.Finite.of_basis (dualSymFinTwoBasis R i)
  have : Module.Free R (Sym[R]^d (Module.Dual R (Sym[R]^i (Fin 2 → R)))) :=
    Module.Free.of_basis ((dualSymFinTwoBasis R i).symmetricPower d)
  have : Module.Finite R (Sym[R]^d (Module.Dual R (Sym[R]^i (Fin 2 → R)))) :=
    Module.Finite.of_basis ((dualSymFinTwoBasis R i).symmetricPower d)
  have : Module.Free R (Sym[R]^(i + d - 1) (Fin 2 → R)) :=
    Module.Free.of_basis (symFinTwoBasis R (i + d - 1))
  have : Module.Finite R (Sym[R]^(i + d - 1) (Fin 2 → R)) :=
    Module.Finite.of_basis (symFinTwoBasis R (i + d - 1))
  have hdd : ((ρ.symmetricPower i).dual.symmetricPower d).Equiv
      ((ρ.symmetricPower i).dual.symmetricPower d).dual.dual :=
    .mk (Module.evalEquiv R _) fun g ↦ by ext x φ; simp [dual_apply, Module.Dual.transpose_apply]
  exact (hdd.trans h2.symm).trans (pairingDualEquiv (ρ.symmetricPower (i + d - 1)) d).symm

end VandermondeIsomorphism

end Representation

namespace Rep

open CategoryTheory Representation

/-- Categorical `Rep` isomorphism realizing characteristic-free symmetric-to-exterior plethysm for
any 2-dimensional special linear representation `ρ` and `1 ≤ d`:
`S^d(S^i(R^2)^*) ≅ ⋀^d(S^{i + d - 1}(R^2)^*)`. -/
noncomputable def symDualIsoExteriorDual {R : Type} {G : Type*} [CommRing R] [Group G]
    (ρ : Representation R G (Fin 2 → R)) (hρ : ρ.IsSpecialLinearFinTwo)
    (d i : ℕ) (hd : 1 ≤ d) :
    Rep.of (X := Sym[R]^d (Module.Dual R (Sym[R]^i (Fin 2 → R))))
        ((ρ.symmetricPower i).dual.symmetricPower d) ≅
      Rep.of (X := ⋀[R]^d (Module.Dual R (Sym[R]^(i + d - 1) (Fin 2 → R))))
        ((ρ.symmetricPower (i + d - 1)).dual.exteriorPower d) :=
  Rep.mkIso (Representation.symDualEquivExteriorDual ρ hρ d i hd)

/-- Non-vacuity benchmark witness over `ZMod 2` for `upperUnipotentTwo` and
`symDualIsoExteriorDual`. -/
theorem modularPlethysm_witness_zmod2 :
    (upperUnipotentTwo (MonoidHom.id (Multiplicative (ZMod 2)))).IsSpecialLinearFinTwo ∧
      Function.Injective (upperUnipotentTwo (MonoidHom.id (Multiplicative (ZMod 2)))) ∧
      Nonempty (Rep.of (X := Sym[ZMod 2]^2 (Module.Dual (ZMod 2) (Sym[ZMod 2]^2 (Fin 2 → ZMod 2))))
          (((upperUnipotentTwo
            (MonoidHom.id (Multiplicative (ZMod 2)))).symmetricPower 2).dual.symmetricPower 2) ≅
        Rep.of (X := ⋀[ZMod 2]^2 (Module.Dual (ZMod 2) (Sym[ZMod 2]^3 (Fin 2 → ZMod 2))))
          (((upperUnipotentTwo
            (MonoidHom.id (Multiplicative (ZMod 2)))).symmetricPower 3).dual.exteriorPower 2)) :=
  ⟨upperUnipotentTwo_isSpecialLinearFinTwo _,
    (upperUnipotentTwo_injective_iff _).mpr Function.injective_id,
    ⟨Rep.symDualIsoExteriorDual _ (upperUnipotentTwo_isSpecialLinearFinTwo _) 2 2 (by decide)⟩⟩

/-- Non-vacuity benchmark witness over `ZMod 3` for `upperUnipotentTwo` and
`hermiteReciprocityIso`. -/
theorem modularPlethysm_witness_zmod3 :
    (upperUnipotentTwo (MonoidHom.id (Multiplicative (ZMod 3)))).IsSpecialLinearFinTwo ∧
      Function.Injective (upperUnipotentTwo (MonoidHom.id (Multiplicative (ZMod 3)))) ∧
      Nonempty (Rep.of (X := Sym[ZMod 3]^2 (Module.Dual (ZMod 3) (Sym[ZMod 3]^1 (Fin 2 → ZMod 3))))
          (((upperUnipotentTwo
            (MonoidHom.id (Multiplicative (ZMod 3)))).symmetricPower 1).dual.symmetricPower 2) ≅
        Rep.of ((((upperUnipotentTwo
            (MonoidHom.id (Multiplicative (ZMod 3)))).symmetricPower 2).dual).symmetricPower
          1).dual) :=
  ⟨upperUnipotentTwo_isSpecialLinearFinTwo _,
    (upperUnipotentTwo_injective_iff _).mpr Function.injective_id,
    ⟨Rep.hermiteReciprocityIso _ (upperUnipotentTwo_isSpecialLinearFinTwo _) 2 1⟩⟩

end Rep
