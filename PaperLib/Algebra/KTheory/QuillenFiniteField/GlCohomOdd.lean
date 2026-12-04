/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlOddExterior
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlStableOdd
public import PaperLib.Algebra.KTheory.QuillenFiniteField.LangFrobeniusCohomology

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quillen's All-Rank and Stable Mod-`ℓ` Cohomology of `GL_N(𝔽_q)` (Odd Primes `ℓ ∤ q`)

Combines `GlOddSetup`, `GlOddBase`, `GlOddExterior`, and `GlStableOdd` to establish Quillen's
(1972) Theorem 3 for EVERY finite field `F`, EVERY odd prime `ℓ ∤ |F|`, and ALL ranks `N : ℕ`
(including `N ≥ ℓ`), together with rank stabilization compatibility and the stable inverse-limit
algebra isomorphisms `stableGLCohomologyEquivOdd` and `stableGLCohomologyEquivOddTensor`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–5, Theorem 3.
-/

public noncomputable section

open CategoryTheory Matrix
open scoped BigOperators DirectSum TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

open PolyExteriorDga

/-! ### 3. All-Rank and Stable Mod-`ℓ` Cohomology Ring Isomorphisms (Odd Primes `ℓ ∤ q`) -/

section OddCohomologyMain

variable (F : Type) [Field F] [Fintype F]
variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

/-- All-rank `ZMod ℓ`-algebra homomorphism
`PolyExtAlg (ZMod ℓ) (N / r) →ₐ[ZMod ℓ] CohomologyRing (ZMod ℓ) (GL (Fin N) F)` sending
`xGen j ↦ oddCGen N j` and `yGen j ↦ oddEGen N j`. -/
def oddCohomRingHom (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ) :
    PolyExtAlg (ZMod ℓ) (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)
      →ₐ[ZMod ℓ]
        groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F) :=
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let m := N / r
  let torE := torusCohomologyRingEquiv ℓ (oddTorusOrder F ℓ hndvd) m
    (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd)
  let hdet : Function.Injective
      (torE.symm.toAlgHom.comp (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
        (oddTorusHom F ℓ hndvd N))) :=
    torE.symm.injective.comp (oddTorus_detection F ℓ hodd hndvd N)
  let cCenter : Fin m → Subalgebra.center (ZMod ℓ)
      (groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F)) :=
    fun j ↦ ⟨oddCGen F ℓ hodd hndvd N j, Subalgebra.mem_center_iff.mpr fun u ↦ hdet <| by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul]
      rw [show torE.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
          (oddTorusHom F ℓ hndvd N) (oddCGen F ℓ hodd hndvd N j)) =
          weylHom (ZMod ℓ) m r (PolyExtAlg.xGen j) from oddCGen_res_torus F ℓ hodd hndvd N j]
      have hweyl_x : weylHom (ZMod ℓ) m r (PolyExtAlg.xGen j) =
          PolyExtAlg.polyIncl (MvPolynomial.aeval
            (fun i : Fin m ↦ (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod ℓ)) ^ r)
            (MvPolynomial.esymm (Fin m) (ZMod ℓ) (j.val + 1))) := by
        rw [weylHom_apply, solomonHom_apply, PolyExtAlg.xGen_eq_polyIncl]
        have h1 : PolyExtAlg.polyBaseMap (esymmPolyHom (ZMod ℓ) m)
            (PolyExtAlg.polyIncl (MvPolynomial.X j)) =
            PolyExtAlg.polyIncl (MvPolynomial.esymm (Fin m) (ZMod ℓ) (j.val + 1)) := by
          apply PolyExtAlg.ext; intro I
          rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.polyIncl_coeff, PolyExtAlg.polyIncl_coeff]
          split_ifs
          · exact esymmPolyHom_X (ZMod ℓ) m j
          · exact map_zero _
        rw [h1, PolyExtAlg.extMap_polyIncl, weylPowerHom_polyIncl]
      rw [hweyl_x, PolyExtAlg.mul_polyIncl]⟩
  let polyMap : MvPolynomial (Fin m) (ZMod ℓ) →ₐ[ZMod ℓ]
      groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F) :=
    (Subalgebra.val _).comp (MvPolynomial.aeval cCenter)
  PolyExtAlg.lift polyMap (oddEGen F ℓ hodd hndvd N)
    (fun p j ↦ hdet <| by
      have hcomm_p : ∀ q : MvPolynomial (Fin m) (ZMod ℓ),
          torE.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (oddTorusHom F ℓ hndvd N)
            (polyMap q)) =
            weylHom (ZMod ℓ) m r (PolyExtAlg.polyIncl q) := fun q ↦ by
        induction q using MvPolynomial.induction_on with
        | C c =>
          change torE.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
            (oddTorusHom F ℓ hndvd N) (polyMap (algebraMap (ZMod ℓ) _ c))) = _
          rw [AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes, MvPolynomial.C_eq_algebraMap,
            AlgHom.commutes, AlgHom.commutes]
        | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X q₁ a hq =>
          rw [map_mul, map_mul, map_mul, hq]
          have hXa : polyMap (MvPolynomial.X a) = oddCGen F ℓ hodd hndvd N a := by
            dsimp only [polyMap, AlgHom.comp_apply]
            rw [MvPolynomial.aeval_X]
            rfl
          rw [hXa, show torE.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
              (oddTorusHom F ℓ hndvd N) (oddCGen F ℓ hodd hndvd N a)) =
              weylHom (ZMod ℓ) m r (PolyExtAlg.xGen a) from oddCGen_res_torus F ℓ hodd hndvd N a,
            map_mul, map_mul, PolyExtAlg.xGen_eq_polyIncl]
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul]
      rw [hcomm_p p, show torE.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
          (oddTorusHom F ℓ hndvd N) (oddEGen F ℓ hodd hndvd N j)) =
          weylHom (ZMod ℓ) m r (PolyExtAlg.yGen j) from oddEGen_res_torus F ℓ hodd hndvd N j,
        ← map_mul, ← map_mul, PolyExtAlg.mul_polyIncl])
    (fun j ↦ hdet <| by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul, map_zero]
      rw [show torE.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
          (oddTorusHom F ℓ hndvd N) (oddEGen F ℓ hodd hndvd N j)) =
          weylHom (ZMod ℓ) m r (PolyExtAlg.yGen j) from oddEGen_res_torus F ℓ hodd hndvd N j,
        ← map_mul, PolyExtAlg.yGen_mul_self, map_zero])
    (fun i j ↦ hdet <| by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul, map_neg]
      rw [show torE.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
          (oddTorusHom F ℓ hndvd N) (oddEGen F ℓ hodd hndvd N i)) =
          weylHom (ZMod ℓ) m r (PolyExtAlg.yGen i) from oddEGen_res_torus F ℓ hodd hndvd N i,
        show torE.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
          (oddTorusHom F ℓ hndvd N) (oddEGen F ℓ hodd hndvd N j)) =
          weylHom (ZMod ℓ) m r (PolyExtAlg.yGen j) from oddEGen_res_torus F ℓ hodd hndvd N j,
        ← map_mul, ← map_mul, PolyExtAlg.yGen_mul_comm, map_neg])

theorem oddCohomRingHom_xGen (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) :
    oddCohomRingHom F ℓ hodd hndvd N (PolyExtAlg.xGen j) = oddCGen F ℓ hodd hndvd N j := by
  unfold oddCohomRingHom
  rw [PolyExtAlg.xGen_eq_polyIncl, PolyExtAlg.lift_polyIncl, AlgHom.comp_apply,
    MvPolynomial.aeval_X]
  rfl

theorem oddCohomRingHom_yGen (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) :
    oddCohomRingHom F ℓ hodd hndvd N (PolyExtAlg.yGen j) = oddEGen F ℓ hodd hndvd N j :=
  PolyExtAlg.lift_yGen _ _ _ _ _ j

theorem oddCohomRingHom_res_torus (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ) :
    let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
    let m := N / r
    let torE := torusCohomologyRingEquiv ℓ (oddTorusOrder F ℓ hndvd) m
      (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd)
    (torE.symm.toAlgHom.comp (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
      (oddTorusHom F ℓ hndvd N))).comp (oddCohomRingHom F ℓ hodd hndvd N) =
      weylHom (ZMod ℓ) m r := by
  intro r m torE
  refine PolyExtAlg.algHom_ext (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, oddCohomRingHom_xGen]
    exact oddCGen_res_torus F ℓ hodd hndvd N j
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, oddCohomRingHom_yGen]
    exact oddEGen_res_torus F ℓ hodd hndvd N j

/-- **Quillen (1972) Theorem 3 — All-Rank Mod-`ℓ` Cohomology of `GL_N(𝔽_q)` (Odd Primes `ℓ ∤ q`)**:
for EVERY finite field `F`, EVERY odd prime `ℓ ∤ |F|`, and EVERY rank `N : ℕ` (including `N ≥ ℓ`),
`H^*(B GL_N(F); ZMod ℓ) ≃ₐ[ZMod ℓ] (ZMod ℓ)[c_r, …, c_{mr}] ⊗ Λ(e_r, …, e_{mr})`
(`m = N / r`, `r = adamsMulOrder |F| ℓ`). -/
def glCohomologyRingEquivOdd (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ) :
    PolyExtAlg (ZMod ℓ) (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)
      ≃ₐ[ZMod ℓ]
        groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F) := by
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  have hr : 1 ≤ r := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
  let m := N / r
  let torE := torusCohomologyRingEquiv ℓ (oddTorusOrder F ℓ hndvd) m
    (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd)
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hge := hℓ.out.two_le
    omega
  refine AlgEquiv.ofBijective (oddCohomRingHom F ℓ hodd hndvd N) ⟨?_, ?_⟩
  · intro x₁ x₂ hEq
    have h1 := congrArg (fun z ↦ torE.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
      (oddTorusHom F ℓ hndvd N) z)) hEq
    have hcomp := oddCohomRingHom_res_torus F ℓ hodd hndvd N
    have hx₁ := congrArg (fun φ ↦ φ x₁) hcomp
    have hx₂ := congrArg (fun φ ↦ φ x₂) hcomp
    dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hx₁ hx₂
    rw [hx₁, hx₂, weylHom_apply, weylHom_apply] at h1
    exact solomonHom_injective (ZMod ℓ) m (weylPowerHom_injective hr h1)
  · intro y
    have hmem := mem_weylInvariantSubalg_res_oddTorus F ℓ hodd hndvd N y
    let eW := weylInvariantsEquiv (R := ZMod ℓ) (m := m) h2 (oddQUnit F ℓ hndvd) hr
      (orderOf_oddQUnit F ℓ hndvd)
    let x := eW.symm ⟨torE.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
      (oddTorusHom F ℓ hndvd N) y), hmem⟩
    refine ⟨x, oddTorus_detection F ℓ hodd hndvd N (torE.symm.injective ?_)⟩
    have hcomp := congrArg (fun φ ↦ φ x) (oddCohomRingHom_res_torus F ℓ hodd hndvd N)
    dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hcomp
    rw [hcomp, ← weylInvariantsEquiv_apply h2 (oddQUnit F ℓ hndvd) hr (orderOf_oddQUnit F ℓ hndvd)]
    exact congrArg Subtype.val (eW.apply_symm_apply _)

@[simp]
theorem glCohomologyRingEquivOdd_xGen (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) :
    glCohomologyRingEquivOdd F ℓ hodd hndvd N (PolyExtAlg.xGen j) = oddCGen F ℓ hodd hndvd N j :=
  oddCohomRingHom_xGen F ℓ hodd hndvd N j

@[simp]
theorem glCohomologyRingEquivOdd_yGen (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) :
    glCohomologyRingEquivOdd F ℓ hodd hndvd N (PolyExtAlg.yGen j) = oddEGen F ℓ hodd hndvd N j :=
  oddCohomRingHom_yGen F ℓ hodd hndvd N j

private lemma polyExtTrunc_comp_weylHom {R : Type*} [CommRing R] (r : ℕ) (hr : 1 ≤ r)
    {m m' : ℕ} (h : m ≤ m') :
    (polyExtTrunc R h).comp (weylHom R m' r) = (weylHom R m r).comp (polyExtTrunc R h) := by
  have hesymm_tr : ∀ d : ℕ,
      MvPolynomial.aeval (fun j : Fin m' ↦
          if hj : j.val < m then (MvPolynomial.X ⟨j.val, hj⟩ : MvPolynomial (Fin m) R) ^ r else 0)
        (MvPolynomial.esymm (Fin m') R d) =
      MvPolynomial.aeval (fun j : Fin m ↦ (MvPolynomial.X j : MvPolynomial (Fin m) R) ^ r)
        (MvPolynomial.esymm (Fin m) R d) := fun d ↦ by
    unfold MvPolynomial.esymm
    rw [map_sum, map_sum]
    let emb : Fin m ↪ Fin m' := Fin.castLEEmb h
    rw [← Finset.sum_subset (s₁ := ((Finset.univ : Finset (Fin m)).powersetCard d).map
        (Finset.mapEmbedding emb).toEmbedding)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, map_prod, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [emb, i.isLt]
    · intro s hs
      rcases Finset.mem_map.mp hs with ⟨t, ht, rfl⟩
      rw [Finset.mem_powersetCard] at ht ⊢
      exact ⟨Finset.subset_univ _, by
        rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.card_map, ht.2]⟩
    · intro s hs hnot
      rw [map_prod]
      have hex : ∃ j ∈ s, ¬ j.val < m := by
        by_contra hall; push Not at hall
        apply hnot
        rw [Finset.mem_map]
        let s' : Finset (Fin m) := s.attach.image fun j ↦ ⟨j.1.val, hall j.1 j.2⟩
        have hmap : s'.map emb = s := by
          ext x; simp only [Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists, s', emb]
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hy
          · intro hx; exact ⟨⟨x.val, hall x hx⟩, ⟨x, hx, rfl⟩, Fin.ext rfl⟩
        refine ⟨s', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [← Finset.card_map emb, hmap, (Finset.mem_powersetCard.mp hs).2]⟩, ?_⟩
        exact hmap
      rcases hex with ⟨j, hjs, hj_not⟩
      refine Finset.prod_eq_zero hjs ?_
      simp [hj_not]
  have hpb_x : ∀ {k : ℕ} (a : Fin k),
      PolyExtAlg.polyBaseMap (esymmPolyHom R k) (PolyExtAlg.xGen a) =
        PolyExtAlg.polyIncl (MvPolynomial.esymm (Fin k) R (a.val + 1)) := fun {k} a ↦ by
    apply PolyExtAlg.ext; intro I
    rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.xGen_eq_polyIncl, PolyExtAlg.polyIncl_coeff,
      PolyExtAlg.polyIncl_coeff]
    split_ifs
    · exact esymmPolyHom_X R k a
    · exact map_zero _
  have hpb_y : ∀ {k : ℕ} (a : Fin k),
      PolyExtAlg.polyBaseMap (esymmPolyHom R k) (PolyExtAlg.yGen a) = PolyExtAlg.yGen a :=
    fun a ↦ by
      apply PolyExtAlg.ext; intro I
      rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.yGen_coeff]
      split_ifs <;> simp
  refine PolyExtAlg.algHom_ext (fun j ↦ ?_) (fun j ↦ ?_)
  · simp only [AlgHom.comp_apply, polyExtTrunc_xGen,
      weylHom_apply, solomonHom_apply, hpb_x, PolyExtAlg.extMap_polyIncl, weylPowerHom_polyIncl]
    have hL : polyExtTrunc R h (PolyExtAlg.polyIncl (MvPolynomial.aeval
        (fun i : Fin m' ↦ (MvPolynomial.X i : MvPolynomial (Fin m') R) ^ r)
        (MvPolynomial.esymm (Fin m') R (j.val + 1)))) =
        PolyExtAlg.polyIncl (MvPolynomial.aeval (fun i : Fin m' ↦
          if hi : i.val < m then (MvPolynomial.X ⟨i.val, hi⟩ : MvPolynomial (Fin m) R) ^ r else 0)
          (MvPolynomial.esymm (Fin m') R (j.val + 1))) := by
      rw [polyExtTrunc_polyIncl, ← AlgHom.comp_apply (MvPolynomial.aeval _),
        MvPolynomial.comp_aeval]
      have hfn : (fun i : Fin m' ↦ (MvPolynomial.aeval fun j : Fin m' ↦
            if hj : j.val < m then (MvPolynomial.X ⟨j.val, hj⟩ : MvPolynomial (Fin m) R) else 0)
            ((MvPolynomial.X i : MvPolynomial (Fin m') R) ^ r)) =
          fun i : Fin m' ↦
            if hi : i.val < m then (MvPolynomial.X ⟨i.val, hi⟩ : MvPolynomial (Fin m) R) ^ r
            else 0 := funext fun i ↦ by
        simp only [map_pow, MvPolynomial.aeval_X]
        split_ifs
        · rfl
        · exact zero_pow (by omega)
      change PolyExtAlg.polyIncl ((MvPolynomial.aeval (fun i : Fin m' ↦
        (MvPolynomial.aeval fun j : Fin m' ↦
          if hj : j.val < m then (MvPolynomial.X ⟨j.val, hj⟩ : MvPolynomial (Fin m) R) else 0)
          ((MvPolynomial.X i : MvPolynomial (Fin m') R) ^ r))) _) = _
      rw [hfn]
    rw [hL, hesymm_tr]
    split_ifs with hj
    · rw [hpb_x, PolyExtAlg.extMap_polyIncl, weylPowerHom_polyIncl]
    · rw [map_zero, map_zero, map_zero]
      have h0 : MvPolynomial.esymm (Fin m) R (j.val + 1) = 0 := by
        unfold MvPolynomial.esymm
        have : (Finset.univ : Finset (Fin m)).powersetCard (j.val + 1) = ∅ :=
          Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; omega)
        rw [this, Finset.sum_empty]
      rw [h0, map_zero, map_zero]
  · simp only [AlgHom.comp_apply, polyExtTrunc_yGen, weylHom_apply, solomonHom_apply,
      hpb_y, PolyExtAlg.extMap_yGen, esymmJacobian_apply, map_sum, map_mul,
      weylPowerHom_polyIncl, weylPowerHom_yGen]
    have hpderiv_tr : ∀ (i : Fin m') (hi : i.val < m),
        MvPolynomial.aeval (fun k : Fin m' ↦
            if hk : k.val < m then (MvPolynomial.X ⟨k.val, hk⟩ : MvPolynomial (Fin m) R) ^ r else 0)
          (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin m') R (j.val + 1))) =
        MvPolynomial.aeval (fun k : Fin m ↦ (MvPolynomial.X k : MvPolynomial (Fin m) R) ^ r)
          (MvPolynomial.pderiv ⟨i.val, hi⟩ (MvPolynomial.esymm (Fin m) R (j.val + 1))) := by
      intro i hi
      have hpd : ∀ {k : ℕ} (a : Fin k),
          MvPolynomial.pderiv a (MvPolynomial.esymm (Fin k) R (j.val + 1)) =
            ∑ s ∈ (Finset.univ.erase a).powersetCard j.val, ∏ b ∈ s, MvPolynomial.X b := by
        intro k a; unfold MvPolynomial.esymm; rw [map_sum]
        have hp : ∀ s : Finset (Fin k),
            MvPolynomial.pderiv a (∏ b ∈ s, (MvPolynomial.X b : MvPolynomial (Fin k) R)) =
              if a ∈ s then ∏ b ∈ s.erase a, MvPolynomial.X b else 0 := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert b t hbt ih =>
            rw [Finset.prod_insert hbt, MvPolynomial.pderiv_mul, ih]
            by_cases hba : b = a
            · subst hba; simp [hbt, Finset.erase_insert hbt]
            · rw [MvPolynomial.pderiv_X_of_ne hba, zero_mul, zero_add]
              by_cases hat : a ∈ t
              · have hins : a ∈ insert b t := Finset.mem_insert_of_mem hat
                have hbt' : b ∉ t.erase a := fun h ↦ hbt (Finset.mem_of_mem_erase h)
                simp only [hat, hins, ↓reduceIte, Finset.erase_insert_of_ne hba,
                  Finset.prod_insert hbt']
              · have hins : a ∉ insert b t := by simp [Ne.symm hba, hat]
                simp [hat, hins]
        rw [Finset.sum_congr rfl fun s _ ↦ hp s, ← Finset.sum_filter]
        refine Finset.sum_bij (fun s _ ↦ s.erase a) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hs
          rw [Finset.mem_powersetCard]
          exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩,
            by rw [Finset.card_erase_of_mem hs.2, hs.1.2]; omega⟩
        · intro s₁ hs₁ s₂ hs₂ hEq
          rw [← Finset.insert_erase (Finset.mem_filter.mp hs₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp hs₂).2, hEq]
        · intro t ht
          rw [Finset.mem_powersetCard] at ht
          have hat : a ∉ t := fun h ↦ (Finset.mem_erase.mp (ht.1 h)).1 rfl
          exact ⟨insert a t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hat, ht.2]⟩,
            Finset.mem_insert_self a t⟩, Finset.erase_insert hat⟩
      rw [hpd i, hpd ⟨i.val, hi⟩, map_sum, map_sum]
      let emb : Fin m ↪ Fin m' := Fin.castLEEmb h
      rw [← Finset.sum_subset (s₁ := ((Finset.univ.erase ⟨i.val, hi⟩).powersetCard j.val).map
          (Finset.mapEmbedding emb).toEmbedding)]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, map_prod,
          Finset.prod_map]
        refine Finset.prod_congr rfl fun k _ ↦ by simp [emb, k.isLt]
      · intro s hs
        rcases Finset.mem_map.mp hs with ⟨t, ht, rfl⟩
        rw [Finset.mem_powersetCard] at ht ⊢
        refine ⟨fun x hx ↦ ?_, by
          rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.card_map, ht.2]⟩
        rcases Finset.mem_map.mp hx with ⟨k, hk, rfl⟩
        have hne : k ≠ ⟨i.val, hi⟩ := (Finset.mem_erase.mp (ht.1 hk)).1
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hne (Fin.ext (by
          have := congrArg Fin.val heq; simpa [emb] using this)), Finset.mem_univ _⟩
      · intro s hs hnot
        rw [map_prod]
        have hex : ∃ k ∈ s, ¬ k.val < m := by
          by_contra hall; push Not at hall
          apply hnot
          rw [Finset.mem_map]
          let s' : Finset (Fin m) := s.attach.image fun k ↦ ⟨k.1.val, hall k.1 k.2⟩
          have hmap : s'.map emb = s := by
            ext x; simp only [Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
              Subtype.exists, s', emb]
            constructor
            · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hy
            · intro hx; exact ⟨⟨x.val, hall x hx⟩, ⟨x, hx, rfl⟩, Fin.ext rfl⟩
          refine ⟨s', Finset.mem_powersetCard.mpr ⟨fun k hk ↦ ?_, by
            rw [← Finset.card_map emb, hmap, (Finset.mem_powersetCard.mp hs).2]⟩, hmap⟩
          rcases Finset.mem_image.mp hk with ⟨⟨y, hy⟩, _, rfl⟩
          have hne : y ≠ i := (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hs).1 hy)).1
          exact Finset.mem_erase.mpr ⟨fun heq ↦ hne (Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)),
            Finset.mem_univ _⟩
        rcases hex with ⟨k, hks, hk_not⟩
        exact Finset.prod_eq_zero hks (by simp [hk_not])
    -- Now reduce LHS sum over `Fin m'` to `Fin m`:
    let emb : Fin m ↪ Fin m' := Fin.castLEEmb h
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      split_ifs with hj
      · rw [hpb_y, PolyExtAlg.extMap_yGen, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, weylPowerHom_polyIncl, weylPowerHom_yGen,
          dite_eq_left (show (emb i).val < m from i.isLt)]
        have hfin_i : (⟨(emb i).val, i.isLt⟩ : Fin m) = i := Fin.ext rfl
        rw [hfin_i, esymmJacobian_apply]
        have hP1 : polyExtTrunc R h (PolyExtAlg.polyIncl (MvPolynomial.aeval
            (fun k : Fin m' ↦ (MvPolynomial.X k : MvPolynomial (Fin m') R) ^ r)
            (MvPolynomial.pderiv (emb i) (MvPolynomial.esymm (Fin m') R (j.val + 1))))) =
            PolyExtAlg.polyIncl (MvPolynomial.aeval
              (fun k : Fin m ↦ (MvPolynomial.X k : MvPolynomial (Fin m) R) ^ r)
              (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin m) R (j.val + 1)))) := by
          rw [polyExtTrunc_polyIncl, ← AlgHom.comp_apply (MvPolynomial.aeval _),
            MvPolynomial.comp_aeval]
          have h1 := hpderiv_tr (emb i) i.isLt
          rw [hfin_i] at h1
          rw [← h1]
          have hfn : (fun k : Fin m' ↦ (MvPolynomial.aeval fun j : Fin m' ↦
                if hj : j.val < m then (MvPolynomial.X ⟨j.val, hj⟩ : MvPolynomial (Fin m) R)
                else 0)
                ((MvPolynomial.X k : MvPolynomial (Fin m') R) ^ r)) =
              fun k : Fin m' ↦
                if hk : k.val < m then (MvPolynomial.X ⟨k.val, hk⟩ : MvPolynomial (Fin m) R) ^ r
                else 0 := funext fun k ↦ by
            simp only [map_pow, MvPolynomial.aeval_X]
            split_ifs
            · rfl
            · exact zero_pow (by omega)
          change PolyExtAlg.polyIncl ((MvPolynomial.aeval (fun k : Fin m' ↦
            (MvPolynomial.aeval fun j : Fin m' ↦
              if hj : j.val < m then (MvPolynomial.X ⟨j.val, hj⟩ : MvPolynomial (Fin m) R) else 0)
              ((MvPolynomial.X k : MvPolynomial (Fin m') R) ^ r))) _) = _
          rw [hfn]
        have hP2 : polyExtTrunc R h (PolyExtAlg.polyIncl
            ((MvPolynomial.X (emb i) : MvPolynomial (Fin m') R) ^ (r - 1))) =
            PolyExtAlg.polyIncl ((MvPolynomial.X i : MvPolynomial (Fin m) R) ^ (r - 1)) := by
          rw [polyExtTrunc_polyIncl, map_pow, MvPolynomial.aeval_X]
          simp [emb, i.isLt]
        rw [hP1, hP2]
      · rw [map_zero, map_zero, map_zero]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hP1 : polyExtTrunc R h (PolyExtAlg.polyIncl (MvPolynomial.aeval
            (fun k : Fin m' ↦ (MvPolynomial.X k : MvPolynomial (Fin m') R) ^ r)
            (MvPolynomial.pderiv (emb i) (MvPolynomial.esymm (Fin m') R (j.val + 1))))) = 0 := by
          rw [polyExtTrunc_polyIncl, ← AlgHom.comp_apply (MvPolynomial.aeval _),
            MvPolynomial.comp_aeval]
          have h1 := hpderiv_tr (emb i) i.isLt
          have h0 : MvPolynomial.esymm (Fin m) R (j.val + 1) = 0 := by
            unfold MvPolynomial.esymm
            have : (Finset.univ : Finset (Fin m)).powersetCard (j.val + 1) = ∅ :=
              Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; omega)
            rw [this, Finset.sum_empty]
          rw [h0, map_zero, map_zero] at h1
          have hfn : (fun k : Fin m' ↦ (MvPolynomial.aeval fun a : Fin m' ↦
                if ha : a.val < m then (MvPolynomial.X ⟨a.val, ha⟩ : MvPolynomial (Fin m) R)
                else 0)
                ((MvPolynomial.X k : MvPolynomial (Fin m') R) ^ r)) =
              fun k : Fin m' ↦
                if hk : k.val < m then (MvPolynomial.X ⟨k.val, hk⟩ : MvPolynomial (Fin m) R) ^ r
                else 0 := funext fun k ↦ by
            simp only [map_pow, MvPolynomial.aeval_X]
            split_ifs
            · rfl
            · exact zero_pow (by omega)
          change PolyExtAlg.polyIncl ((MvPolynomial.aeval (fun k : Fin m' ↦
            (MvPolynomial.aeval fun a : Fin m' ↦
              if ha : a.val < m then (MvPolynomial.X ⟨a.val, ha⟩ : MvPolynomial (Fin m) R) else 0)
              ((MvPolynomial.X k : MvPolynomial (Fin m') R) ^ r))) _) = 0
          rw [hfn, h1, map_zero]
        rw [hP1, zero_mul]
    · intro i _ hnot
      have hge : ¬ i.val < m := fun hlt ↦ hnot (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      rw [dite_eq_right hge, mul_zero, mul_zero]

/-- **Rank Stabilization Compatibility**: `glStabHom^*` matches `polyExtTrunc` under
`glCohomologyRingEquivOdd`. -/
theorem glCohomologyRingEquivOdd_compat (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F)
    {N M : ℕ} (hNM : N ≤ M)
    (z : PolyExtAlg (ZMod ℓ) (M / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) :
    groupCohomology.cohomologyRingMap (k := ZMod ℓ) (glStabHom F hNM)
        (glCohomologyRingEquivOdd F ℓ hodd hndvd M z) =
      glCohomologyRingEquivOdd F ℓ hodd hndvd N
        (polyExtTrunc (ZMod ℓ) (Nat.div_le_div_right hNM) z) := by
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  have hr : 1 ≤ r := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
  let n := oddTorusOrder F ℓ hndvd
  let torEN := torusCohomologyRingEquiv ℓ n (N / r) (prime_dvd_oddTorusOrder F ℓ hndvd)
    (Or.inl hodd)
  let torEM := torusCohomologyRingEquiv ℓ n (M / r) (prime_dvd_oddTorusOrder F ℓ hndvd)
    (Or.inl hodd)
  apply oddTorus_detection F ℓ hodd hndvd N
  apply torEN.symm.injective
  have hdiv : N / r ≤ M / r := Nat.div_le_div_right hNM
  let padT : CyclicTorus n (N / r) →* CyclicTorus n (M / r) :=
    MonoidHom.pi fun i : Fin (M / r) ↦
      if hi : i.val < N / r then Pi.evalMonoidHom (fun _ : Fin (N / r) ↦ CyclicGrp n) ⟨i.val, hi⟩
      else 1
  have hcomm_tor : (glStabHom F hNM).comp (oddTorusHom F ℓ hndvd N) =
      (oddTorusHom F ℓ hndvd M).comp padT := by
    ext t a b
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, glStabHom_apply_val,
      oddTorusHom_eq_glExtToGlF, oddTorusHom_eq_glExtToGlF]
    have hNle := Nat.div_mul_le_self N r
    have hMle := Nat.div_mul_le_self M r
    have hmul_le : (N / r) * r ≤ (M / r) * r := Nat.mul_le_mul_right r hdiv
    -- Compare matrix entries via `extBlockSplitEquiv`!
    let _eN := extBlockSplitEquiv r (N / r) N hNle
    let _eM := extBlockSplitEquiv r (M / r) M hMle
    have hval_mat : ∀ (k : ℕ) (hk : (k / r) * r ≤ k) (u : Fin (k / r) → (FiniteExtField F r)ˣ)
        (x y : Fin k),
        (glExtToGlF F r hr (k / r) k hk (glDiagUnits u)).1 x y =
          if hx : x.val < (k / r) * r then
            if _hy : y.val < (k / r) * r then
              if _hblk : x.val / r = y.val / r then
                extMulMat F r hr (u ⟨x.val / r, (Nat.div_lt_iff_lt_mul hr).mpr hx⟩).1
                  ⟨x.val % r, Nat.mod_lt _ (by omega)⟩ ⟨y.val % r, Nat.mod_lt _ (by omega)⟩
              else 0
            else 0
          else if x = y then 1 else 0 := fun k hk u x y ↦ by
      let ek := extBlockSplitEquiv r (k / r) k hk
      have hek_inl : ∀ p : Fin (k / r) × Fin r, (ek (Sum.inl p)).val = p.1.val * r + p.2.val :=
        extBlockSplitEquiv_inl_val r (k / r) k hk
      have hek_inr : ∀ z : Fin (k - (k / r) * r), (ek (Sum.inr z)).val = (k / r) * r + z.val :=
        extBlockSplitEquiv_inr_val r (k / r) k hk
      have hsym_lt : ∀ w : Fin k, (hw : w.val < (k / r) * r) →
          ek.symm w = Sum.inl (⟨w.val / r, (Nat.div_lt_iff_lt_mul hr).mpr hw⟩,
            ⟨w.val % r, Nat.mod_lt _ (by omega)⟩) := fun w hw ↦ ek.injective <| by
        rw [ek.apply_symm_apply]; apply Fin.ext; rw [hek_inl]; dsimp only
        rw [mul_comm, Nat.div_add_mod]
      have hsym_ge : ∀ w : Fin k, (hw : ¬ w.val < (k / r) * r) →
          ek.symm w = Sum.inr ⟨w.val - (k / r) * r, by have := w.isLt; omega⟩ := fun w hw ↦
        ek.injective <| by
          rw [ek.apply_symm_apply]; apply Fin.ext; rw [hek_inr]; dsimp only; omega
      rw [glExtToGlF_val, Matrix.reindex_apply, Matrix.submatrix_apply]
      change (Matrix.fromBlocks
        (Matrix.of fun p q : Fin (k / r) × Fin r ↦
          extMulMat F r hr ((glDiagUnits u).1 p.1 q.1) p.2 q.2)
        0 0 1) (ek.symm x) (ek.symm y) = _
      by_cases hx : x.val < (k / r) * r
      · rw [dite_eq_left hx, hsym_lt x hx]
        by_cases hy : y.val < (k / r) * r
        · rw [dite_eq_left hy, hsym_lt y hy]
          by_cases hblk : x.val / r = y.val / r
          · rw [dite_eq_left hblk]
            have hfin : (⟨x.val / r, (Nat.div_lt_iff_lt_mul hr).mpr hx⟩ : Fin (k / r)) =
                ⟨y.val / r, (Nat.div_lt_iff_lt_mul hr).mpr hy⟩ := Fin.ext hblk
            simp [Matrix.fromBlocks, glDiagUnits_val, hfin]
          · rw [dite_eq_right hblk]
            have hfin : (⟨x.val / r, (Nat.div_lt_iff_lt_mul hr).mpr hx⟩ : Fin (k / r)) ≠
                ⟨y.val / r, (Nat.div_lt_iff_lt_mul hr).mpr hy⟩ := fun h ↦ hblk (congrArg Fin.val h)
            simp [Matrix.fromBlocks, glDiagUnits_val, hfin]
        · rw [dite_eq_right hy, hsym_ge y hy]; simp [Matrix.fromBlocks]
      · rw [dite_eq_right hx, hsym_ge x hx]
        by_cases hy : y.val < (k / r) * r
        · rw [hsym_lt y hy]
          have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
          simp [Matrix.fromBlocks, hxy]
        · rw [hsym_ge y hy]
          by_cases hxy : x = y
          · subst hxy; simp [Matrix.fromBlocks]
          · have hne : (⟨x.val - (k / r) * r, by have := x.isLt; omega⟩ : Fin (k - (k / r) * r)) ≠
                ⟨y.val - (k / r) * r, by have := y.isLt; omega⟩ := fun h ↦ hxy (Fin.ext (by
              have := congrArg Fin.val h; dsimp only at this; omega))
            simp [Matrix.fromBlocks, hxy, hne]
    rw [hval_mat M hMle]
    by_cases haN : a.val < N
    · rw [dite_eq_left haN]
      by_cases hbN : b.val < N
      · rw [dite_eq_left hbN, hval_mat N hNle]
        by_cases ha_blk : a.val < (N / r) * r
        · have ha_blkM : a.val < (M / r) * r := lt_of_lt_of_le ha_blk hmul_le
          rw [dite_eq_left ha_blk, dite_eq_left ha_blkM]
          by_cases hb_blk : b.val < (N / r) * r
          · have hb_blkM : b.val < (M / r) * r := lt_of_lt_of_le hb_blk hmul_le
            rw [dite_eq_left hb_blk, dite_eq_left hb_blkM]
            by_cases hdiv_eq : a.val / r = b.val / r
            · rw [dite_eq_left hdiv_eq, dite_eq_left hdiv_eq]
              have hlt : a.val / r < N / r := (Nat.div_lt_iff_lt_mul hr).mpr ha_blk
              simp [padT, hlt]
            · rw [dite_eq_right hdiv_eq, dite_eq_right hdiv_eq]
          · rw [dite_eq_right hb_blk]
            by_cases hb_blkM : b.val < (M / r) * r
            · rw [dite_eq_left hb_blkM]
              have hne_div : a.val / r ≠ b.val / r := fun h ↦ by
                have h1 : a.val / r < N / r := (Nat.div_lt_iff_lt_mul hr).mpr ha_blk
                have h2 : N / r ≤ b.val / r := (Nat.le_div_iff_mul_le hr).mpr (not_lt.mp hb_blk)
                omega
              rw [dite_eq_right hne_div]
            · rw [dite_eq_right hb_blkM]
        · rw [dite_eq_right ha_blk]
          by_cases ha_blkM : a.val < (M / r) * r
          · rw [dite_eq_left ha_blkM]
            by_cases hb_blkM : b.val < (M / r) * r
            · rw [dite_eq_left hb_blkM]
              have hge : ¬ a.val / r < N / r := not_lt.mpr
                ((Nat.le_div_iff_mul_le hr).mpr (not_lt.mp ha_blk))
              by_cases hdiv_eq : a.val / r = b.val / r
              · rw [dite_eq_left hdiv_eq]
                have hpad1 : padT t ⟨a.val / r, (Nat.div_lt_iff_lt_mul hr).mpr ha_blkM⟩ = 1 := by
                  simp [padT, hge]
                rw [hpad1, map_one, Units.val_one, map_one, Matrix.one_apply]
                have hiff : (⟨a.val, haN⟩ : Fin N) = ⟨b.val, hbN⟩ ↔
                    (⟨a.val % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
                      ⟨b.val % r, Nat.mod_lt _ (by omega)⟩ := by
                  constructor
                  · intro h; have hv := congrArg Fin.val h; dsimp only at hv
                    exact Fin.ext (by rw [hv])
                  · intro h; have hv := congrArg Fin.val h; dsimp only at hv
                    exact Fin.ext (by
                      have ha_dm := Nat.div_add_mod a.val r
                      have hb_dm := Nat.div_add_mod b.val r
                      rw [hdiv_eq] at ha_dm
                      dsimp only; omega)
                by_cases h : (⟨a.val, haN⟩ : Fin N) = ⟨b.val, hbN⟩
                · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
                · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
              · rw [dite_eq_right hdiv_eq]
                have hne : (⟨a.val, haN⟩ : Fin N) ≠ ⟨b.val, hbN⟩ := fun h ↦
                  hdiv_eq (by have := congrArg Fin.val h; dsimp only at this; rw [this])
                rw [ite_eq_right hne]
            · rw [dite_eq_right hb_blkM]
              have hne : (⟨a.val, haN⟩ : Fin N) ≠ ⟨b.val, hbN⟩ := fun h ↦
                hb_blkM (by have := congrArg Fin.val h; dsimp only at this; rwa [← this])
              rw [ite_eq_right hne]
          · rw [dite_eq_right ha_blkM]
            by_cases hab : a = b
            · subst hab; simp
            · have hne : (⟨a.val, haN⟩ : Fin N) ≠ ⟨b.val, hbN⟩ := fun h ↦
                hab (Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
              rw [ite_eq_right hne, ite_eq_right hab]
      · rw [dite_eq_right hbN]
        by_cases ha_blkM : a.val < (M / r) * r
        · rw [dite_eq_left ha_blkM]
          by_cases hb_blkM : b.val < (M / r) * r
          · rw [dite_eq_left hb_blkM]
            by_cases hdiv_eq : a.val / r = b.val / r
            · rw [dite_eq_left hdiv_eq]
              have hge : ¬ a.val / r < N / r := by
                have h1 : N / r ≤ b.val / r := (Nat.le_div_iff_mul_le hr).mpr
                  (le_trans hNle (not_lt.mp hbN))
                omega
              have hpad1 : padT t ⟨a.val / r, (Nat.div_lt_iff_lt_mul hr).mpr ha_blkM⟩ = 1 := by
                simp [padT, hge]
              rw [hpad1, map_one, Units.val_one, map_one, Matrix.one_apply]
              have hne_mod : (⟨a.val % r, Nat.mod_lt _ (by omega)⟩ : Fin r) ≠
                  ⟨b.val % r, Nat.mod_lt _ (by omega)⟩ := fun h ↦ by
                have hv := congrArg Fin.val h; dsimp only at hv
                have ha_dm := Nat.div_add_mod a.val r
                have hb_dm := Nat.div_add_mod b.val r
                rw [hdiv_eq] at ha_dm
                omega
              rw [ite_eq_right hne_mod]
            · rw [dite_eq_right hdiv_eq]
          · rw [dite_eq_right hb_blkM]
        · rw [dite_eq_right ha_blkM]
          have hab : a ≠ b := fun h ↦ hbN (h ▸ haN)
          rw [ite_eq_right hab]
    · rw [dite_eq_right haN]
      by_cases ha_blkM : a.val < (M / r) * r
      · rw [dite_eq_left ha_blkM]
        have hge : ¬ a.val / r < N / r := not_lt.mpr
          ((Nat.le_div_iff_mul_le hr).mpr (le_trans hNle (not_lt.mp haN)))
        by_cases hb_blkM : b.val < (M / r) * r
        · rw [dite_eq_left hb_blkM]
          by_cases hdiv_eq : a.val / r = b.val / r
          · rw [dite_eq_left hdiv_eq]
            have hpad1 : padT t ⟨a.val / r, (Nat.div_lt_iff_lt_mul hr).mpr ha_blkM⟩ = 1 := by
              simp [padT, hge]
            rw [hpad1, map_one, Units.val_one, map_one, Matrix.one_apply]
            have hiff : a = b ↔ (⟨a.val % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
                ⟨b.val % r, Nat.mod_lt _ (by omega)⟩ := by
              constructor
              · intro h; subst h; rfl
              · intro h; have hv := congrArg Fin.val h; dsimp only at hv
                exact Fin.ext (by
                  have ha_dm := Nat.div_add_mod a.val r
                  have hb_dm := Nat.div_add_mod b.val r
                  rw [hdiv_eq] at ha_dm
                  omega)
            by_cases hab : a = b
            · rw [ite_eq_left hab, ite_eq_left (hiff.mp hab)]
            · rw [ite_eq_right hab, ite_eq_right (mt hiff.mpr hab)]
          · rw [dite_eq_right hdiv_eq]
            have hab : a ≠ b := fun h ↦ hdiv_eq (by rw [h])
            rw [ite_eq_right hab]
        · rw [dite_eq_right hb_blkM]
          have hab : a ≠ b := fun h ↦ hb_blkM (h ▸ ha_blkM)
          rw [ite_eq_right hab]
      · rw [dite_eq_right ha_blkM]
  have hpad_trunc : (torEN.symm.toAlgHom.comp (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
      padT)).comp torEM.toAlgHom = polyExtTrunc (ZMod ℓ) hdiv := by
    refine PolyExtAlg.algHom_ext (fun i ↦ ?_) (fun i ↦ ?_)
    · dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, torEM]
      rw [torusCohomologyRingEquiv_xGen, polyExtTrunc_xGen, ← AlgHom.comp_apply,
        ← groupCohomology.cohomologyRingMap_comp]
      by_cases hi : i.val < N / r
      · rw [dite_eq_left hi]
        have hcomp : (Pi.evalMonoidHom (fun _ : Fin (M / r) ↦ CyclicGrp n) i).comp padT =
            Pi.evalMonoidHom (fun _ : Fin (N / r) ↦ CyclicGrp n) ⟨i.val, hi⟩ := by
          ext t; simp [padT, hi]
        rw [hcomp, ← torusCohomologyRingEquiv_xGen ℓ n (N / r)
          (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd) ⟨i.val, hi⟩, torEN.symm_apply_apply]
      · rw [dite_eq_right hi]
        have hcomp : (Pi.evalMonoidHom (fun _ : Fin (M / r) ↦ CyclicGrp n) i).comp padT =
            (cyclicPowerHom n n 0 ⟨0, by simp⟩).comp 1 := by ext t; simp [padT, hi]
        rw [hcomp, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
          cohomologyRingMap_cyclicPowerHom_X (s := 0) (by simp)]
        simp
    · dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, torEM]
      rw [torusCohomologyRingEquiv_yGen, polyExtTrunc_yGen, ← AlgHom.comp_apply,
        ← groupCohomology.cohomologyRingMap_comp]
      by_cases hi : i.val < N / r
      · rw [dite_eq_left hi]
        have hcomp : (Pi.evalMonoidHom (fun _ : Fin (M / r) ↦ CyclicGrp n) i).comp padT =
            Pi.evalMonoidHom (fun _ : Fin (N / r) ↦ CyclicGrp n) ⟨i.val, hi⟩ := by
          ext t; simp [padT, hi]
        rw [hcomp, ← torusCohomologyRingEquiv_yGen ℓ n (N / r)
          (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd) ⟨i.val, hi⟩, torEN.symm_apply_apply]
      · rw [dite_eq_right hi]
        have hcomp : (Pi.evalMonoidHom (fun _ : Fin (M / r) ↦ CyclicGrp n) i).comp padT =
            (cyclicPowerHom n n 0 ⟨0, by simp⟩).comp 1 := by ext t; simp [padT, hi]
        rw [hcomp, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
          cohomologyRingMap_cyclicPowerHom_Y (h := ⟨0, by simp⟩)
            (prime_dvd_oddTorusOrder F ℓ hndvd) (prime_dvd_oddTorusOrder F ℓ hndvd)]
        simp
  rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp, hcomm_tor,
    groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply]
  have hM := congrArg (fun φ ↦ φ z) (oddCohomRingHom_res_torus F ℓ hodd hndvd M)
  have hN := congrArg (fun φ ↦ φ (polyExtTrunc (ZMod ℓ) hdiv z))
    (oddCohomRingHom_res_torus F ℓ hodd hndvd N)
  dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hM hN
  change torEN.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ) padT
      (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (oddTorusHom F ℓ hndvd M)
        (oddCohomRingHom F ℓ hodd hndvd M z))) =
    torEN.symm (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (oddTorusHom F ℓ hndvd N)
      (oddCohomRingHom F ℓ hodd hndvd N (polyExtTrunc (ZMod ℓ) hdiv z)))
  rw [hN, ← torEM.apply_symm_apply (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
      (oddTorusHom F ℓ hndvd M) (oddCohomRingHom F ℓ hodd hndvd M z)), hM]
  have hp := congrArg (fun φ ↦ φ (weylHom (ZMod ℓ) (M / r) r z)) hpad_trunc
  dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hp
  rw [hp, ← AlgHom.comp_apply, polyExtTrunc_comp_weylHom r hr hdiv, AlgHom.comp_apply]

/-- **Quillen (1972) Theorem 3 — Stable Mod-`ℓ` Cohomology of `GL(𝔽_q)` (Odd Primes `ℓ ∤ q`)**:
degree-preserving `ZMod ℓ`-algebra isomorphism
`StableGLCohomologyRing F ℓ ≃ₐ[ZMod ℓ] (isDGAlgebra_langFrobDiff (ZMod ℓ) q).Cohomology`. -/
def stableGLCohomologyEquivOdd (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) :
    StableGLCohomologyRing F ℓ ≃ₐ[ZMod ℓ]
      (LangFrobE2Alg.isDGAlgebra_langFrobDiff (ZMod ℓ) (Fintype.card F)).Cohomology :=
  stableGLCohomologyEquivLangFrob F ℓ hndvd
    (glCohomologyRingEquivOdd F ℓ hodd hndvd)
    (fun h z ↦ glCohomologyRingEquivOdd_compat F ℓ hodd hndvd h z)
    (fun N j d hd ↦ by
      rw [glCohomologyRingEquivOdd_xGen]; exact oddCGen_deg F ℓ hodd hndvd N j d hd)
    (fun N j d hd ↦ by
      rw [glCohomologyRingEquivOdd_yGen]; exact oddEGen_deg F ℓ hodd hndvd N j d hd)

/-- **Tensor Presentation of Stable Mod-`ℓ` Cohomology of `GL(𝔽_q)` (Odd Primes `ℓ ∤ q`)**:
directly interoperable with `LangFrobeniusCohomology.langFrobCohomologyEquivTensor`:
`StableGLCohomologyRing F ℓ ≃ₐ[ZMod ℓ] (ZMod ℓ)[c_r, c_{2r}, …] ⊗ Λ(e_r, e_{2r}, …)`. -/
@[expose] def stableGLCohomologyEquivOddTensor (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) :
    StableGLCohomologyRing F ℓ ≃ₐ[ZMod ℓ]
      MvPolynomial
          {k : ℕ+ // ¬ ¬ LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd ∣ (k : ℕ)}
          (ZMod ℓ) ⊗[ZMod ℓ]
        ExteriorAlgebra (ZMod ℓ)
          ({k : ℕ+ // ¬ ¬ LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd ∣ (k : ℕ)}
            →₀ ZMod ℓ) :=
  (stableGLCohomologyEquivOdd F ℓ hodd hndvd).trans
    (LangFrobeniusCohomology.langFrobCohomologyEquivTensor Fintype.one_lt_card hndvd)

/-- **Rank-`N` Projection Compatibility of `stableGLCohomologyEquivOdd`**:
evaluating the inverse isomorphism at `c` and projecting to rank `N` applies
`glCohomologyRingEquivOdd N ∘ survToPolyExt` to `langFrobCohomologyEquivSurv c`. -/
theorem stableGLProj_stableGLCohomologyEquivOdd_symm (hodd : ℓ ≠ 2)
    (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (c : (LangFrobE2Alg.isDGAlgebra_langFrobDiff (ZMod ℓ) (Fintype.card F)).Cohomology) :
    stableGLProj F ℓ N ((stableGLCohomologyEquivOdd F ℓ hodd hndvd).symm c) =
      glCohomologyRingEquivOdd F ℓ hodd hndvd N
        (survToPolyExt (ZMod ℓ)
          (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)
          (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)
          (LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd)
          (LangFrobeniusCohomology.langFrobCohomologyEquivSurv Fintype.one_lt_card hndvd c)) :=
  stableGLProj_stableGLCohomologyEquivLangFrob_symm F ℓ hndvd _ _ _ _ N c

/-- **Exact Grading Preservation of `stableGLCohomologyEquivOdd`**:
for every degree `d : ℕ`, `x ∈ stableGLGrading F ℓ d` if and only if its image lies in
`(isDGAlgebra_langFrobDiff (ZMod ℓ) |F|).cohomologyGrading d`. -/
theorem stableGLCohomologyEquivOdd_mem_grading (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F)
    (d : ℕ) (x : StableGLCohomologyRing F ℓ) :
    x ∈ stableGLGrading F ℓ d ↔
      stableGLCohomologyEquivOdd F ℓ hodd hndvd x ∈
        (LangFrobE2Alg.isDGAlgebra_langFrobDiff (ZMod ℓ) (Fintype.card F)).cohomologyGrading
          (d : ℤ) :=
  stableGLCohomologyEquivLangFrob_mem_grading F ℓ hndvd _ _ _ _ d x

/-- **Degree-`d` Linear Equivalence for Stable Odd-Prime Cohomology**:
restricts `stableGLCohomologyEquivOdd` to `stableGLGrading F ℓ d ≃ₗ[ZMod ℓ] cohomologyGrading d`. -/
def stableGLCohomologyGradingEquivOdd (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) (d : ℕ) :
    stableGLGrading F ℓ d ≃ₗ[ZMod ℓ]
      (LangFrobE2Alg.isDGAlgebra_langFrobDiff (ZMod ℓ) (Fintype.card F)).cohomologyGrading
        (d : ℤ) :=
  let e := stableGLCohomologyEquivOdd F ℓ hodd hndvd
  let hmem := stableGLCohomologyEquivOdd_mem_grading F ℓ hodd hndvd d
  { toFun := fun x ↦ ⟨e x.1, (hmem x.1).mp x.2⟩
    invFun := fun y ↦ ⟨e.symm y.1, (hmem (e.symm y.1)).mpr (by
      rw [AlgEquiv.apply_symm_apply]; exact y.2)⟩
    map_add' := fun a b ↦ Subtype.ext (e.map_add' a.1 b.1)
    map_smul' := fun c a ↦ Subtype.ext (e.toLinearEquiv.map_smul' c a.1)
    left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
    right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1) }

@[simp]
theorem stableGLCohomologyGradingEquivOdd_apply (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F)
    (d : ℕ) (x : stableGLGrading F ℓ d) :
    (stableGLCohomologyGradingEquivOdd F ℓ hodd hndvd d x).1 =
      stableGLCohomologyEquivOdd F ℓ hodd hndvd x.1 := by
  rfl

/-- **Rank-`N` Projection Compatibility of `stableGLCohomologyEquivOddTensor`**:
factors the inverse tensor isomorphism through `stableGLCohomologyEquivOdd.symm` and
`langFrobCohomologyEquivTensor.symm`. -/
theorem stableGLProj_stableGLCohomologyEquivOddTensor_symm (hodd : ℓ ≠ 2)
    (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (t : MvPolynomial
          {k : ℕ+ // ¬ ¬ LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd ∣ (k : ℕ)}
          (ZMod ℓ) ⊗[ZMod ℓ]
        ExteriorAlgebra (ZMod ℓ)
          ({k : ℕ+ // ¬ ¬ LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd ∣ (k : ℕ)}
            →₀ ZMod ℓ)) :
    stableGLProj F ℓ N ((stableGLCohomologyEquivOddTensor F ℓ hodd hndvd).symm t) =
      stableGLProj F ℓ N ((stableGLCohomologyEquivOdd F ℓ hodd hndvd).symm
        ((LangFrobeniusCohomology.langFrobCohomologyEquivTensor Fintype.one_lt_card hndvd).symm
          t)) := by
  rfl

/-- **Positive-Divisibility Reindexed Tensor Presentation of Stable Mod-`ℓ` Cohomology**:
eliminates the double negation in `stableGLCohomologyEquivOddTensor`, targeting the clean subtype
`{k : ℕ+ // adamsMulOrder |F| ℓ hndvd ∣ (k : ℕ)}` with explicit rank-`N` generator evaluation. -/
def stableGLCohomologyEquivOddTensorPos (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) :
    StableGLCohomologyRing F ℓ ≃ₐ[ZMod ℓ]
      MvPolynomial
          {k : ℕ+ // LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd ∣ (k : ℕ)}
          (ZMod ℓ) ⊗[ZMod ℓ]
        ExteriorAlgebra (ZMod ℓ)
          ({k : ℕ+ // LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd ∣ (k : ℕ)}
            →₀ ZMod ℓ) :=
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let α := {k : ℕ+ // ¬ ¬ r ∣ (k : ℕ)}
  let β := {k : ℕ+ // r ∣ (k : ℕ)}
  let eIdx : α ≃ β :=
    { toFun := fun k ↦ ⟨k.1, not_not.mp k.2⟩
      invFun := fun k ↦ ⟨k.1, not_not.mpr k.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let ePoly : MvPolynomial α (ZMod ℓ) ≃ₐ[ZMod ℓ] MvPolynomial β (ZMod ℓ) :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval fun a ↦ MvPolynomial.X (eIdx a))
      (MvPolynomial.aeval fun b ↦ MvPolynomial.X (eIdx.symm b))
      (MvPolynomial.algHom_ext fun b ↦ by simp)
      (MvPolynomial.algHom_ext fun a ↦ by simp)
  let eExt : ExteriorAlgebra (ZMod ℓ) (α →₀ ZMod ℓ) ≃ₐ[ZMod ℓ]
      ExteriorAlgebra (ZMod ℓ) (β →₀ ZMod ℓ) :=
    AlgEquiv.ofAlgHom
      (ExteriorAlgebra.map (Finsupp.lmapDomain (ZMod ℓ) (ZMod ℓ) eIdx))
      (ExteriorAlgebra.map (Finsupp.lmapDomain (ZMod ℓ) (ZMod ℓ) eIdx.symm))
      (ExteriorAlgebra.hom_ext <| Finsupp.lhom_ext' fun b ↦ LinearMap.ext fun c ↦ by
        simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single])
      (ExteriorAlgebra.hom_ext <| Finsupp.lhom_ext' fun a ↦ LinearMap.ext fun c ↦ by
        simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single])
  ((stableGLCohomologyEquivOdd F ℓ hodd hndvd).trans
    ((LangFrobeniusCohomology.langFrobCohomologyEquivSurv Fintype.one_lt_card hndvd).trans
      (KoszulHomotopy.survSubalgEquivTensor (ZMod ℓ) _).symm)).trans
    (Algebra.TensorProduct.congr ePoly eExt)

theorem stableGLProj_stableGLCohomologyEquivOddTensorPos_symm_X_tmul_one (hodd : ℓ ≠ 2)
    (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (k : {k : ℕ+ // LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd ∣ (k : ℕ)}) :
    let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
    stableGLProj F ℓ N ((stableGLCohomologyEquivOddTensorPos F ℓ hodd hndvd).symm
        (MvPolynomial.X k ⊗ₜ[ZMod ℓ] 1)) =
      if h : (k.1 : ℕ) / r - 1 < N / r then
        oddCGen F ℓ hodd hndvd N ⟨(k.1 : ℕ) / r - 1, h⟩
      else 0 := by
  simp only [stableGLCohomologyEquivOddTensorPos, AlgEquiv.symm_trans_apply,
    AlgEquiv.symm_symm, Algebra.TensorProduct.congr_symm_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, AlgEquiv.ofAlgHom_symm_apply, MvPolynomial.aeval_X, map_one,
    Equiv.coe_fn_symm_mk]
  rw [stableGLProj_stableGLCohomologyEquivOdd_symm, AlgEquiv.apply_symm_apply,
    survToPolyExt_X_tmul_one]
  split_ifs with h
  · exact glCohomologyRingEquivOdd_xGen F ℓ hodd hndvd N ⟨(k.1 : ℕ) / _ - 1, h⟩
  · exact map_zero _

theorem stableGLProj_stableGLCohomologyEquivOddTensorPos_symm_one_tmul_ι (hodd : ℓ ≠ 2)
    (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ)
    (k : {k : ℕ+ // LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd ∣ (k : ℕ)}) :
    let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
    stableGLProj F ℓ N ((stableGLCohomologyEquivOddTensorPos F ℓ hodd hndvd).symm
        (1 ⊗ₜ[ZMod ℓ] ExteriorAlgebra.ι (ZMod ℓ) (Finsupp.single k (1 : ZMod ℓ)))) =
      if h : (k.1 : ℕ) / r - 1 < N / r then
        oddEGen F ℓ hodd hndvd N ⟨(k.1 : ℕ) / r - 1, h⟩
      else 0 := by
  simp only [stableGLCohomologyEquivOddTensorPos, AlgEquiv.symm_trans_apply,
    AlgEquiv.symm_symm, Algebra.TensorProduct.congr_symm_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, AlgEquiv.ofAlgHom_symm_apply, map_one, ExteriorAlgebra.map_apply_ι,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Equiv.coe_fn_symm_mk]
  rw [stableGLProj_stableGLCohomologyEquivOdd_symm, AlgEquiv.apply_symm_apply,
    survToPolyExt_one_tmul_ι]
  split_ifs with h
  · exact glCohomologyRingEquivOdd_yGen F ℓ hodd hndvd N ⟨(k.1 : ℕ) / _ - 1, h⟩
  · exact map_zero _

end OddCohomologyMain

end PaperLib.Algebra.KTheory.QuillenFiniteField
