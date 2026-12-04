/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharHom
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ModularMonomialRep
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
import TauCeti.GroupTheory.Elementary
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Induction.Brauer.Characterization
import TauCeti.RepresentationTheory.InvariantForm.Hermitian
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup

/-!
# Green–Brauer Virtual Character Theorem and Unitary Adams–Frobenius Equivalences

Combines `BrauerCharHom` and `ModularMonomialRep` with Brauer's characterization of characters
(`TauCeti.mem_virtualCharacters_iff_forall_comp_subtype_isElementary`) to prove
`brauerChar Fq N ∈ TauCeti.virtualCharacters ℂ (GL (Fin N) Fq)`, and unitarizes via invariant
Hermitian forms and polar decomposition (`LinearMap.operatorAbs`) to obtain explicit unitary
representation pairs `(ρPos, ρNeg)` satisfying exact unitary Adams, Frobenius, stabilization,
block-sum, and diagonal-torus conjugacies matching `AdamsPolyBundle`.
-/

public noncomputable section

open Matrix Module Polynomial TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPolyBundle
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharHom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ModularMonomialRep
open scoped BigOperators ComplexOrder InnerProductSpace Matrix

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharLift

private lemma ringChar_prime_of_finiteField (Fq : Type*) [Field Fq] [Finite Fq] :
    (ringChar Fq).Prime :=
  CharP.char_is_prime Fq (ringChar Fq)

private lemma charP_algebraicClosure (Fq : Type*) [Field Fq] :
    CharP (AlgebraicClosure Fq) (ringChar Fq) :=
  charP_of_injective_algebraMap (algebraMap Fq (AlgebraicClosure Fq)).injective (ringChar Fq)

private lemma exists_coprime_nilpotent_quot_of_isElementary {E : Type*} [Group E] [Finite E]
    (hE : IsElementary E) (p : ℕ) [Fact p.Prime] :
    ∃ (H P : Subgroup E), P.Normal ∧ IsPGroup p P ∧ ¬ p ∣ Nat.card H ∧ Group.IsNilpotent H ∧
      (∀ h ∈ H, ∀ u ∈ P, Commute h u) ∧ H.IsComplement' P := by
  obtain ⟨r, hr, hEr⟩ := isElementary_def.mp hE
  obtain ⟨C, Q, hC, hCr, hQ, hcomm, hcompl⟩ := isPElementary_def.mp hEr
  have _ : Fact r.Prime := ⟨hr⟩
  have _ : IsCyclic C := hC
  by_cases hrp : r = p
  · subst hrp
    have hPnorm : Q.Normal :=
      normal_of_commute_of_isComplement' (fun x hx c hc ↦ (hcomm c hc x hx).symm) hcompl.symm
    have _ : CommGroup C := IsCyclic.commGroup
    exact ⟨C, Q, hPnorm, hQ, hCr, inferInstance, hcomm, hcompl⟩
  · -- Split finite cyclic `C` into `C_{p'} × C_p` using `isPElementary_of_isCyclic p`!
    obtain ⟨C₁, C₂, hC1cyc, hC1p, hC2p, hCcomm, hCcompl⟩ :=
      isPElementary_def.mp (isPElementary_of_isCyclic (G := C) p)
    let H₁ : Subgroup E := C₁.map C.subtype
    let P : Subgroup E := C₂.map C.subtype
    let H : Subgroup E := H₁ ⊔ Q
    have hP_le_C : P ≤ C := Subgroup.map_subtype_le C₂
    have hH1_le_C : H₁ ≤ C := Subgroup.map_subtype_le C₁
    have hP_isP : IsPGroup p P := hC2p.map C.subtype
    have hC_center : C ≤ Subgroup.center E := fun c hc ↦ Subgroup.mem_center_iff.mpr fun g ↦ by
      obtain ⟨⟨a, b⟩, rfl⟩ := hcompl.2 g
      have hca : Commute c a :=
        congrArg Subtype.val (IsCyclic.commGroup.mul_comm (⟨c, hc⟩ : C) a)
      exact (hca.mul_right (hcomm c hc b b.2)).eq.symm
    have hP_center : P ≤ Subgroup.center E := hP_le_C.trans hC_center
    have hP_norm : P.Normal := ⟨fun x hx g ↦ by
      have hc := Subgroup.mem_center_iff.mp (hP_center hx) g
      rwa [hc, mul_inv_cancel_right]⟩
    have hHP_comm : ∀ h ∈ H, ∀ u ∈ P, Commute h u := fun h _ u hu ↦
      Subgroup.mem_center_iff.mp (hP_center hu) h
    have hH1_card : Nat.card H₁ = Nat.card C₁ :=
      Nat.card_congr (Subgroup.equivMapOfInjective C₁ C.subtype C.subtype_injective).toEquiv.symm
    have hH1_ndvd : ¬ p ∣ Nat.card H₁ := hH1_card ▸ hC1p
    have hQ_ndvd : ¬ p ∣ Nat.card Q := by
      intro hd
      have _ : Fintype Q := Fintype.ofFinite Q
      rw [Nat.card_eq_fintype_card] at hd
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hd
      obtain ⟨k, hk⟩ := hQ x
      have hdvd : orderOf x ∣ r ^ k := orderOf_dvd_of_pow_eq_one hk
      rw [hx] at hdvd
      exact hrp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hr).mp
        ((Fact.out : p.Prime).dvd_of_dvd_pow hdvd)).symm
    have hH_ndvd : ¬ p ∣ Nat.card H := by
      have hH1_norm : H₁ ≤ Subgroup.normalizer (Q : Set E) := fun x hx ↦
        Subgroup.mem_normalizer_iff.mpr fun y ↦ by
          have hc := Subgroup.mem_center_iff.mp (hC_center (hH1_le_C hx)) y
          rw [← hc, mul_inv_cancel_right]
      have hdisj : Disjoint H₁ Q := hcompl.disjoint.mono_left hH1_le_C
      have hHcard : Nat.card H = Nat.card H₁ * Nat.card Q := by
        have hcomplHQ : (H₁.subgroupOf H).IsComplement' (Q.subgroupOf H) := by
          refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_
            (Set.eq_univ_of_forall fun z ↦ ?_)
          · rw [Subgroup.disjoint_def]
            intro z hz1 hz2
            exact Subtype.ext (Subgroup.disjoint_def.mp hdisj hz1 hz2)
          · have hz : (z : E) ∈ (↑(H₁ ⊔ Q) : Set E) := z.2
            rw [Subgroup.coe_mul_of_left_le_normalizer_right H₁ Q hH1_norm] at hz
            obtain ⟨a, ha, b, hb, hab⟩ := hz
            exact ⟨⟨a, (le_sup_left : H₁ ≤ H) ha⟩, ha, ⟨b, (le_sup_right : Q ≤ H) hb⟩, hb,
              Subtype.ext hab⟩
        have hmul : Nat.card (H₁.subgroupOf H) * Nat.card (Q.subgroupOf H) = Nat.card H := by
          have := Nat.card_congr (Equiv.ofBijective _ hcomplHQ)
          rwa [Nat.card_prod] at this
        rw [← hmul,
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : H₁ ≤ H)).toEquiv,
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : Q ≤ H)).toEquiv]
      rw [hHcard]
      exact fun hd ↦ ((Fact.out : p.Prime).dvd_mul.mp hd).elim hH1_ndvd hQ_ndvd
    have hH_compl : H.IsComplement' P := by
      refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
        (disjoint_of_not_dvd_natCard_of_isPGroup hH_ndvd hP_isP) (Set.eq_univ_of_forall fun g ↦ ?_)
      obtain ⟨⟨c, q⟩, rfl⟩ := hcompl.2 g
      obtain ⟨⟨c₁, c₂⟩, hc⟩ := hCcompl.2 c
      have hc' : (c : E) = (c₁.1 : E) * (c₂.1 : E) := by
        have := congrArg (fun x : C ↦ (x : E)) hc; simpa using this.symm
      refine ⟨(c₁.1 : E) * q.1,
        mul_mem ((le_sup_left : H₁ ≤ H) ⟨c₁.1, c₁.2, rfl⟩) ((le_sup_right : Q ≤ H) q.2),
        (c₂.1 : E), ⟨c₂.1, c₂.2, rfl⟩, ?_⟩
      have hcomm2 : (q : E) * (c₂.1 : E) = (c₂.1 : E) * (q : E) :=
        (hcomm c₂.1 c₂.1.2 q q.2).symm.eq
      change ((c₁.1 : E) * q.1) * (c₂.1 : E) = (c : E) * q.1
      rw [hc', mul_assoc, hcomm2, ← mul_assoc]
    have hE_nilp : Group.IsNilpotent E := hE.isNilpotent
    exact ⟨H, P, hP_norm, hP_isP, hH_ndvd, inferInstance, hHP_comm, hH_compl⟩

/-- **Green–Brauer Virtual-Character Theorem**: `brauerChar Fq N` belongs to the virtual-character
lattice `TauCeti.virtualCharacters ℂ (GL (Fin N) Fq)` (`\label{thm:sct-bcl-virt}`). -/
theorem brauerChar_mem_virtualCharacters (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ) :
    brauerChar Fq N ∈ virtualCharacters ℂ (GL (Fin N) Fq) := by
  have hp : (ringChar Fq).Prime := ringChar_prime_of_finiteField Fq
  have _ : Fact (ringChar Fq).Prime := ⟨hp⟩
  have _ : CharP (AlgebraicClosure Fq) (ringChar Fq) := charP_algebraicClosure Fq
  rw [mem_virtualCharacters_iff_forall_comp_subtype_isElementary
    (brauerChar_mem_classFunction Fq N)]
  intro E hE
  -- Standard representation of `E` on `Fin N → AlgebraicClosure Fq`.
  let ρE : Representation (AlgebraicClosure Fq) E (Fin N → AlgebraicClosure Fq) :=
    { toFun := fun g ↦ Matrix.toLin' (g.1.val.map (algebraMap Fq (AlgebraicClosure Fq)))
      map_one' := by
        have h1 : ((1 : GL (Fin N) Fq).val.map (algebraMap Fq (AlgebraicClosure Fq))) = 1 :=
          Matrix.map_one _ (map_zero _) (map_one _)
        change Matrix.toLin' ((1 : GL (Fin N) Fq).val.map (algebraMap Fq (AlgebraicClosure Fq))) = 1
        rw [h1, Matrix.toLin'_one]; rfl
      map_mul' := fun g₁ g₂ ↦ by
        have hm : ((g₁.1 * g₂.1 : GL (Fin N) Fq).val.map (algebraMap Fq (AlgebraicClosure Fq))) =
            (g₁.1.val.map (algebraMap Fq (AlgebraicClosure Fq))) *
              (g₂.1.val.map (algebraMap Fq (AlgebraicClosure Fq))) := by
          simp [Matrix.map_mul]
        rw [Subgroup.coe_mul, hm, Matrix.toLin'_mul]; rfl }
  have hrep_eq : (fun e : E ↦ brauerChar Fq N e) = repBrauerChar Fq ρE := funext fun e ↦ by
    rw [brauerChar_eq_sum_roots, repBrauerChar_eq_sum_roots]
    congr 3
    exact (Matrix.charpoly_toLin' _).symm
  rw [hrep_eq]
  obtain ⟨H, P, hPnorm, hPisP, hHndvd, hHnilp, hHPcomm, hHcompl⟩ :=
    exists_coprime_nilpotent_quot_of_isElementary hE (ringChar Fq)
  let eHP : (H × P) ≃ E := Equiv.ofBijective _ hHcompl
  let projH : E →* H :=
    { toFun := fun e ↦ (eHP.symm e).1
      map_one' := by
        have h1 : eHP (1, 1) = 1 := by simp [eHP]
        simp [← h1]
      map_mul' := fun e₁ e₂ ↦ by
        set p₁ := eHP.symm e₁
        set p₂ := eHP.symm e₂
        have he1 : (p₁.1 : E) * p₁.2 = e₁ := eHP.apply_symm_apply e₁
        have he2 : (p₂.1 : E) * p₂.2 = e₂ := eHP.apply_symm_apply e₂
        have hmul : eHP (p₁.1 * p₂.1, p₁.2 * p₂.2) = e₁ * e₂ := by
          change ((p₁.1 * p₂.1 : H) : E) * ((p₁.2 * p₂.2 : P) : E) = e₁ * e₂
          simp only [Subgroup.coe_mul]
          rw [mul_assoc, ← mul_assoc (p₂.1 : E), (hHPcomm p₂.1 p₂.1.2 p₁.2 p₁.2.2).eq,
            mul_assoc, ← mul_assoc (p₁.1 : E), he1, he2]
        simp [← hmul] }
  have hfac : repBrauerChar Fq ρE =
      repBrauerChar Fq (ρE.comp H.subtype) ∘ projH := funext fun e ↦ by
    set p := eHP.symm e
    have he : (p.1 : E) * p.2 = e := eHP.apply_symm_apply e
    have hproj : projH e = p.1 := rfl
    rw [Function.comp_apply, hproj, repBrauerChar_eq_sum_roots, repBrauerChar_eq_sum_roots, ← he]
    change (((ρE ((p.1 : E) * p.2)).charpoly.roots).map (brauerLiftVal Fq)).sum =
      (((ρE (p.1 : E)).charpoly.roots).map (brauerLiftVal Fq)).sum
    rw [charpoly_mul_eq_of_normal_isPGroup ρE P hPisP p.1 p.2]
  rw [hfac]
  exact comp_mem_virtualCharacters projH
    (repBrauerChar_mem_virtualCharacters_of_isNilpotent_coprime Fq hHndvd (ρE.comp H.subtype))

/-! ### Unitary Representations, Polar Conjugacy, and Unitary Brauer Lift Package -/

section UnitaryBrauerLift

/-- Trace character of a unitary matrix representation `ρ : G →* U(r)`
(`\label{def:sct-bcl-unitary}`). -/
def unitaryChar {G : Type*} [Group G] {r : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ)
    (g : G) : ℂ :=
  (ρ g : Matrix (Fin r) (Fin r) ℂ).trace

@[simp] theorem unitaryChar_one {G : Type*} [Group G] {r : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) : unitaryChar ρ 1 = (r : ℂ) := by
  simp [unitaryChar]

@[simp] theorem unitaryChar_comp {G H : Type*} [Group G] [Group H] {r : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) (φ : H →* G) (h : H) :
    unitaryChar (ρ.comp φ) h = unitaryChar ρ (φ h) := by
  simp [unitaryChar]

/-- Zero-dimensional unitary representation (`\label{def:sct-bcl-unitary}`). -/
def unitaryTrivZero (G : Type*) [Group G] : G →* Matrix.unitaryGroup (Fin 0) ℂ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one 1).symm

/-- Trivial `1`-dimensional unitary representation (`\label{def:sct-bcl-unitary}`). -/
def unitaryTrivOne (G : Type*) [Group G] : G →* Matrix.unitaryGroup (Fin 1) ℂ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one 1).symm

/-- `1`-dimensional unitary representation from a circle-valued character
(`\label{def:sct-bcl-unitary}`). -/
def unitaryOneDim {G : Type*} [Group G] (χ : G →* ℂˣ) (hχ : ∀ g, ‖(χ g : ℂ)‖ = 1) :
    G →* Matrix.unitaryGroup (Fin 1) ℂ where
  toFun g := ⟨Matrix.of fun _ _ ↦ (χ g : ℂ), by
    have hmul : (starRingEnd ℂ) (χ g : ℂ) * (χ g : ℂ) = 1 := by
      rw [Complex.conj_mul', hχ g]; simp
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.mul_apply, hmul]⟩
  map_one' := Subtype.ext <| by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  map_mul' g₁ g₂ := Subtype.ext <| by
    ext i j; simp [Matrix.mul_apply]

@[simp] theorem unitaryChar_unitaryOneDim {G : Type*} [Group G] (χ : G →* ℂˣ)
    (hχ : ∀ g, ‖(χ g : ℂ)‖ = 1) (g : G) :
    unitaryChar (unitaryOneDim χ hχ) g = (χ g : ℂ) := by
  simp [unitaryChar, unitaryOneDim, Matrix.trace]

/-- Block direct sum of two unitary representations (`\label{def:sct-bcl-unitary}`). -/
def unitaryDirectSum {G : Type*} [Group G] {r₁ r₂ : ℕ}
    (ρ₁ : G →* Matrix.unitaryGroup (Fin r₁) ℂ) (ρ₂ : G →* Matrix.unitaryGroup (Fin r₂) ℂ) :
    G →* Matrix.unitaryGroup (Fin (r₁ + r₂)) ℂ where
  toFun g := ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (ρ₁ g).1 0 0 (ρ₂ g).1), by
    rw [Matrix.mem_unitaryGroup_iff']
    have h1 : (ρ₁ g).1ᴴ * (ρ₁ g).1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp (ρ₁ g).2)
    have h2 : (ρ₂ g).1ᴴ * (ρ₂ g).1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp (ρ₂ g).2)
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (ρ₁ g).1 0 0 (ρ₂ g).1))ᴴ *
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (ρ₁ g).1 0 0 (ρ₂ g).1) = 1
    rw [Matrix.conjTranspose_reindex]
    change (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv)
        (Matrix.fromBlocks (ρ₁ g).1 0 0 (ρ₂ g).1)ᴴ *
      (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv)
        (Matrix.fromBlocks (ρ₁ g).1 0 0 (ρ₂ g).1) = 1
    rw [← map_mul (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv), Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply]
    simp [h1, h2, ← Matrix.fromBlocks_one]⟩
  map_one' := Subtype.ext <| by
    simp [Matrix.fromBlocks_one]
  map_mul' g₁ g₂ := Subtype.ext <| by
    simp only [map_mul, Submonoid.coe_mul]
    change (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv)
        (Matrix.fromBlocks ((ρ₁ g₁).1 * (ρ₁ g₂).1) 0 0 ((ρ₂ g₁).1 * (ρ₂ g₂).1)) =
      (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv) (Matrix.fromBlocks (ρ₁ g₁).1 0 0 (ρ₂ g₁).1) *
      (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv) (Matrix.fromBlocks (ρ₁ g₂).1 0 0 (ρ₂ g₂).1)
    rw [← map_mul (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv), Matrix.fromBlocks_multiply]
    simp

@[simp] theorem unitaryChar_unitaryDirectSum {G : Type*} [Group G] {r₁ r₂ : ℕ}
    (ρ₁ : G →* Matrix.unitaryGroup (Fin r₁) ℂ) (ρ₂ : G →* Matrix.unitaryGroup (Fin r₂) ℂ)
    (g : G) :
    unitaryChar (unitaryDirectSum ρ₁ ρ₂) g = unitaryChar ρ₁ g + unitaryChar ρ₂ g := by
  simp only [unitaryChar, unitaryDirectSum, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace,
    Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂]

@[simp] theorem unitaryDirectSum_castAdd_natAdd {G : Type*} [Group G] {r₁ r₂ : ℕ}
    (ρ₁ : G →* Matrix.unitaryGroup (Fin r₁) ℂ) (ρ₂ : G →* Matrix.unitaryGroup (Fin r₂) ℂ)
    (g : G) (i : Fin r₁) (j : Fin r₂) :
    (unitaryDirectSum ρ₁ ρ₂ g).1 (Fin.castAdd r₂ i) (Fin.natAdd r₁ j) = 0 := by
  simp [unitaryDirectSum, Matrix.reindex_apply, Matrix.submatrix_apply]

@[simp] theorem unitaryDirectSum_natAdd_castAdd {G : Type*} [Group G] {r₁ r₂ : ℕ}
    (ρ₁ : G →* Matrix.unitaryGroup (Fin r₁) ℂ) (ρ₂ : G →* Matrix.unitaryGroup (Fin r₂) ℂ)
    (g : G) (j : Fin r₂) (i : Fin r₁) :
    (unitaryDirectSum ρ₁ ρ₂ g).1 (Fin.natAdd r₁ j) (Fin.castAdd r₂ i) = 0 := by
  simp [unitaryDirectSum, Matrix.reindex_apply, Matrix.submatrix_apply]

@[simp] theorem unitaryDirectSum_castAdd_castAdd {G : Type*} [Group G] {r₁ r₂ : ℕ}
    (ρ₁ : G →* Matrix.unitaryGroup (Fin r₁) ℂ) (ρ₂ : G →* Matrix.unitaryGroup (Fin r₂) ℂ)
    (g : G) (i₁ i₂ : Fin r₁) :
    (unitaryDirectSum ρ₁ ρ₂ g).1 (Fin.castAdd r₂ i₁) (Fin.castAdd r₂ i₂) = (ρ₁ g).1 i₁ i₂ := by
  simp [unitaryDirectSum, Matrix.reindex_apply, Matrix.submatrix_apply]

@[simp] theorem unitaryDirectSum_natAdd_natAdd {G : Type*} [Group G] {r₁ r₂ : ℕ}
    (ρ₁ : G →* Matrix.unitaryGroup (Fin r₁) ℂ) (ρ₂ : G →* Matrix.unitaryGroup (Fin r₂) ℂ)
    (g : G) (j₁ j₂ : Fin r₂) :
    (unitaryDirectSum ρ₁ ρ₂ g).1 (Fin.natAdd r₁ j₁) (Fin.natAdd r₁ j₂) = (ρ₂ g).1 j₁ j₂ := by
  simp [unitaryDirectSum, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Kronecker tensor product of two unitary representations (`\label{def:sct-bcl-unitary}`). -/
def unitaryTensor {G : Type*} [Group G] {r₁ r₂ : ℕ}
    (ρ₁ : G →* Matrix.unitaryGroup (Fin r₁) ℂ) (ρ₂ : G →* Matrix.unitaryGroup (Fin r₂) ℂ) :
    G →* Matrix.unitaryGroup (Fin (r₁ * r₂)) ℂ where
  toFun g := ⟨Matrix.of fun p q ↦
      (ρ₁ g).1 (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
      (ρ₂ g).1 (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2, by
    rw [Matrix.mem_unitaryGroup_iff']
    have h1 : (ρ₁ g).1ᴴ * (ρ₁ g).1 = 1 := Matrix.mem_unitaryGroup_iff'.mp (ρ₁ g).2
    have h2 : (ρ₂ g).1ᴴ * (ρ₂ g).1 = 1 := Matrix.mem_unitaryGroup_iff'.mp (ρ₂ g).2
    ext p q
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have hfact : ∑ a : Fin r₁, ∑ b : Fin r₂,
        star ((ρ₁ g).1 a (finProdFinEquiv.symm p).1 * (ρ₂ g).1 b (finProdFinEquiv.symm p).2) *
        ((ρ₁ g).1 a (finProdFinEquiv.symm q).1 * (ρ₂ g).1 b (finProdFinEquiv.symm q).2) =
        ((ρ₁ g).1ᴴ * (ρ₁ g).1) (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
        ((ρ₂ g).1ᴴ * (ρ₂ g).1) (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hfact, h1, h2, Matrix.one_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp only [hpq, ↓reduceIte]
      have hne : (finProdFinEquiv.symm p).1 ≠ (finProdFinEquiv.symm q).1 ∨
          (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 := by
        by_contra h; push Not at h
        exact hpq (finProdFinEquiv.symm.injective (Prod.ext h.1 h.2))
      rcases hne with h | h
      · simp only [h, ↓reduceIte, zero_mul]
      · simp only [h, ↓reduceIte, mul_zero]⟩
  map_one' := Subtype.ext <| by
    ext p q
    simp only [map_one, OneMemClass.coe_one, Matrix.of_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp only [hpq, ↓reduceIte]
      have hne : (finProdFinEquiv.symm p).1 ≠ (finProdFinEquiv.symm q).1 ∨
          (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 := by
        by_contra h; push Not at h
        exact hpq (finProdFinEquiv.symm.injective (Prod.ext h.1 h.2))
      rcases hne with h | h
      · simp only [h, ↓reduceIte, zero_mul]
      · simp only [h, ↓reduceIte, mul_zero]
  map_mul' g₁ g₂ := Subtype.ext <| by
    ext p q
    simp only [map_mul, Submonoid.coe_mul, Matrix.of_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring

@[simp] theorem unitaryChar_unitaryTensor {G : Type*} [Group G] {r₁ r₂ : ℕ}
    (ρ₁ : G →* Matrix.unitaryGroup (Fin r₁) ℂ) (ρ₂ : G →* Matrix.unitaryGroup (Fin r₂) ℂ)
    (g : G) :
    unitaryChar (unitaryTensor ρ₁ ρ₂) g = unitaryChar ρ₁ g * unitaryChar ρ₂ g := by
  simp only [unitaryChar, unitaryTensor, Matrix.trace, Matrix.diag, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.of_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by simp

@[simp] theorem unitaryTensor_apply {G : Type*} [Group G] {r₁ r₂ : ℕ}
    (ρ₁ : G →* Matrix.unitaryGroup (Fin r₁) ℂ) (ρ₂ : G →* Matrix.unitaryGroup (Fin r₂) ℂ)
    (g : G) (p q : Fin (r₁ * r₂)) :
    (unitaryTensor ρ₁ ρ₂ g).1 p q =
      (ρ₁ g).1 (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
        (ρ₂ g).1 (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 := by
  unfold unitaryTensor; rfl

/-- `k`-th exterior power of a unitary representation via `compoundMatrix k`
(`\label{def:sct-bcl-unitary}`). -/
def unitaryExtPower (k : ℕ) {G : Type*} [Group G] {r : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) :
    G →* Matrix.unitaryGroup (Fin (r.choose k)) ℂ where
  toFun g := ⟨compoundMatrix k (ρ g).1, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (compoundMatrix k (ρ g).1)ᴴ * compoundMatrix k (ρ g).1 = 1
    have hct : (compoundMatrix k (ρ g).1)ᴴ = compoundMatrix k (ρ g).1ᴴ := by
      ext J I
      rw [Matrix.conjTranspose_apply, compoundMatrix_apply, compoundMatrix_apply,
        ← Matrix.det_conjTranspose]
      rfl
    have hu : (ρ g).1ᴴ * (ρ g).1 = 1 := Matrix.mem_unitaryGroup_iff'.mp (ρ g).2
    rw [hct, ← compoundMatrix_mul, hu, compoundMatrix_one]⟩
  map_one' := Subtype.ext <| by simp [compoundMatrix_one]
  map_mul' g₁ g₂ := Subtype.ext <| by simp [compoundMatrix_mul]

@[simp] theorem unitaryExtPower_coe (k : ℕ) {G : Type*} [Group G] {r : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) (g : G) :
    (unitaryExtPower k ρ g).1 = compoundMatrix k (ρ g).1 := by
  unfold unitaryExtPower; rfl

/-- Exterior-monomial unitary representation matching `extMonomGrassmann`
(`\label{def:sct-bcl-unitary}`). -/
def unitaryExtMonom {G : Type*} [Group G] {r : ℕ} :
    (a : List ℕ) → (G →* Matrix.unitaryGroup (Fin r) ℂ) →
      (G →* Matrix.unitaryGroup (Fin (extMonomRank r a)) ℂ)
  | [], _ => unitaryTrivOne G
  | k :: ks, ρ => unitaryTensor (unitaryExtPower k ρ) (unitaryExtMonom ks ρ)

/-- Exterior-polynomial unitary representation matching `polyBundleGrassmann`
(`\label{def:sct-bcl-unitary}`). -/
def unitaryPolyBundle {G : Type*} [Group G] {r : ℕ} :
    (L : List (List ℕ)) → (G →* Matrix.unitaryGroup (Fin r) ℂ) →
      (G →* Matrix.unitaryGroup (Fin (polyBundleRank r L)) ℂ)
  | [], _ => unitaryTrivZero G
  | a :: L, ρ => unitaryDirectSum (unitaryExtMonom a ρ) (unitaryPolyBundle L ρ)

private lemma trace_compoundMatrix_diagonal (k r : ℕ) (d : Fin r → ℂ) :
    (compoundMatrix k (Matrix.diagonal d)).trace =
      (MvPolynomial.esymm (Fin r) ℂ k).eval d := by
  rw [Matrix.trace, ← Equiv.sum_comp (kSubsetEquiv k r), MvPolynomial.esymm_eq_sum_subtype,
    MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Matrix.diag, compoundMatrix_apply, Equiv.symm_apply_apply, MvPolynomial.eval_prod,
    MvPolynomial.eval_X]
  have hsub : (Matrix.diagonal d).submatrix (s.1.orderEmbOfFin s.2) (s.1.orderEmbOfFin s.2) =
      Matrix.diagonal fun a : Fin k ↦ d (s.1.orderEmbOfFin s.2 a) := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : s.1.orderEmbOfFin s.2 a ≠ s.1.orderEmbOfFin s.2 b :=
        fun h ↦ hab ((s.1.orderEmbOfFin s.2).injective h)
      simp [hab, hne]
  rw [hsub, Matrix.det_diagonal]
  have hemb : Finset.univ.image (fun a : Fin k ↦ s.1.orderEmbOfFin s.2 a) = s.1 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ Finset.orderEmbOfFin_mem s.1 s.2 a,
      fun hx ↦ ⟨(s.1.orderIsoOfFin s.2).symm ⟨x, hx⟩,
        congrArg Subtype.val ((s.1.orderIsoOfFin s.2).apply_symm_apply ⟨x, hx⟩)⟩⟩
  conv_rhs => rw [← hemb]
  rw [Finset.prod_image (fun a _ b _ h ↦ (s.1.orderEmbOfFin s.2).injective h)]

/-- **Adams–Newton Character Identity**: for `q ≥ 1`, `unitaryPolyBundle (adamsPosList q) ρ -
unitaryPolyBundle (adamsNegList q) ρ` has trace `unitaryChar ρ (g ^ q)`
(`\label{thm:sct-bcl-adams}`). -/
theorem unitaryChar_adamsPos_sub_adamsNeg {G : Type*} [Group G] {r : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) {q : ℕ} (hq : 0 < q) (g : G) :
    unitaryChar (unitaryPolyBundle (adamsPosList q) ρ) g -
        unitaryChar (unitaryPolyBundle (adamsNegList q) ρ) g =
      unitaryChar ρ (g ^ q) := by
  obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom (ρ g)
  obtain ⟨u, hu⟩ := isConj_iff.mp hz
  set d : Fin r → ℂ := fun i ↦ (z i : ℂ)
  have hρg : (ρ g).1 = u.1⁻¹ * Matrix.diagonal d * u.1 := by
    have h1 := congrArg (fun x : Matrix.unitaryGroup (Fin r) ℂ ↦ (x : Matrix (Fin r) (Fin r) ℂ)) hu
    have huinv : u.1⁻¹ * u.1 = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp u.2
      exact (Matrix.inv_eq_left_inv h).symm ▸ h
    calc (ρ g).1 = (u.1⁻¹ * u.1) * (ρ g).1 * (u.1⁻¹ * u.1) := by rw [huinv, one_mul, mul_one]
      _ = u.1⁻¹ * (u.1 * (ρ g).1 * u.1⁻¹) * u.1 := by simp [Matrix.mul_assoc]
      _ = u.1⁻¹ * Matrix.diagonal d * u.1 := by
          have h1' : u.1 * (ρ g).1 * u.1⁻¹ = Matrix.diagonal d := by
            have hinv : (u⁻¹ : Matrix.unitaryGroup (Fin r) ℂ).1 = u.1⁻¹ := by
              change u.1ᴴ = u.1⁻¹
              exact (Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp u.2)).symm
            simpa [Submonoid.coe_mul, hinv, d] using h1
          rw [h1']
  have hext (k : ℕ) : unitaryChar (unitaryExtPower k ρ) g =
      (MvPolynomial.esymm (Fin r) ℂ k).eval d := by
    unfold unitaryChar unitaryExtPower
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    have huinv : u.1 * u.1⁻¹ = 1 := by
      have hinv : u.1⁻¹ = u.1ᴴ := Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp u.2)
      rw [hinv]; exact Matrix.mem_unitaryGroup_iff.mp u.2
    rw [hρg, compoundMatrix_mul, compoundMatrix_mul, Matrix.trace_mul_cycle,
      ← compoundMatrix_mul, huinv, compoundMatrix_one, Matrix.one_mul,
      trace_compoundMatrix_diagonal]
  have hmon (a : List ℕ) : unitaryChar (unitaryExtMonom a ρ) g =
      (a.map fun k ↦ (MvPolynomial.esymm (Fin r) ℂ k).eval d).prod := by
    induction a with
    | nil =>
      change (1 : Matrix (Fin 1) (Fin 1) ℂ).trace = _
      simp
    | cons k ks ih =>
      change unitaryChar (unitaryTensor (unitaryExtPower k ρ) (unitaryExtMonom ks ρ)) g = _
      rw [unitaryChar_unitaryTensor, hext, ih]
      simp
  have hpoly (L : List (List ℕ)) : unitaryChar (unitaryPolyBundle L ρ) g =
      MvPolynomial.aeval (fun k ↦ (MvPolynomial.esymm (Fin r) ℂ k).eval d) (listToMvPoly L) := by
    induction L with
    | nil =>
      change (1 : Matrix (Fin 0) (Fin 0) ℂ).trace = _
      simp
    | cons a L ih =>
      change unitaryChar (unitaryDirectSum (unitaryExtMonom a ρ) (unitaryPolyBundle L ρ)) g = _
      rw [unitaryChar_unitaryDirectSum, hmon, ih]
      simp only [listToMvPoly_cons_eq, map_add]
      congr 1
      clear ih
      induction a with
      | nil => simp
      | cons k ks iha =>
        rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_mul, iha]
        simp
  rw [hpoly, hpoly, ← map_sub, listToMvPoly_adamsPos_sub_adamsNeg]
  have heval : MvPolynomial.aeval (fun k ↦ (MvPolynomial.esymm (Fin r) ℂ k).eval d) (newtonPoly q) =
      (MvPolynomial.psum (Fin r) ℂ q).eval d := by
    have h1 := congrArg (MvPolynomial.eval d) (aeval_esymm_newtonPoly (ι := Fin r) (R := ℂ) hq)
    rw [← h1]
    have hcomp : (MvPolynomial.eval d).comp
        ((MvPolynomial.aeval (R := ℤ) (fun k ↦ MvPolynomial.esymm (Fin r) ℂ k)).toRingHom) =
        ((MvPolynomial.aeval (R := ℤ)
          (fun k ↦ (MvPolynomial.esymm (Fin r) ℂ k).eval d)).toRingHom) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro k; simp
    exact (RingHom.congr_fun hcomp (newtonPoly q)).symm
  rw [heval]
  have hpsum : (MvPolynomial.psum (Fin r) ℂ q).eval d = ∑ i : Fin r, d i ^ q := by
    simp [MvPolynomial.psum, map_sum]
  rw [hpsum]
  -- Now compare with `unitaryChar ρ (g ^ q) = ∑ i, (d i) ^ q`!
  unfold unitaryChar
  have hpow : (ρ (g ^ q)).1 = u.1⁻¹ * (Matrix.diagonal d) ^ q * u.1 := by
    rw [map_pow, SubmonoidClass.coe_pow, hρg]
    have huinv : u.1 * u.1⁻¹ = 1 := by
      have hinv : u.1⁻¹ = u.1ᴴ := Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp u.2)
      rw [hinv]; exact Matrix.mem_unitaryGroup_iff.mp u.2
    clear hq heval hpsum
    induction q with
    | zero =>
      simp [Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp u.2),
        Matrix.mem_unitaryGroup_iff'.mp u.2]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      calc u.1⁻¹ * Matrix.diagonal d ^ k * u.1 * (u.1⁻¹ * Matrix.diagonal d * u.1)
          = u.1⁻¹ * Matrix.diagonal d ^ k * (u.1 * u.1⁻¹) * Matrix.diagonal d * u.1 := by
            simp [Matrix.mul_assoc]
        _ = u.1⁻¹ * (Matrix.diagonal d ^ k * Matrix.diagonal d) * u.1 := by
            rw [huinv, mul_one]; simp [Matrix.mul_assoc]
  have huinv : u.1 * u.1⁻¹ = 1 := by
    have hinv : u.1⁻¹ = u.1ᴴ := Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp u.2)
    rw [hinv]; exact Matrix.mem_unitaryGroup_iff.mp u.2
  rw [hpow, Matrix.trace_mul_cycle, huinv, Matrix.one_mul, Matrix.diagonal_pow,
    Matrix.trace_diagonal]
  simp [Pi.pow_apply]

/-- Every finite-dimensional complex representation of a finite group is realizable as a unitary
matrix representation with the same character (`\label{thm:sct-bcl-unitarize}`). -/
theorem exists_unitary_of_fdRep {G : Type*} [Group G] [Finite G] (V : FDRep ℂ G) :
    ∃ ρ : G →* Matrix.unitaryGroup (Fin (finrank ℂ V)) ℂ, unitaryChar ρ = V.character := by
  obtain ⟨H, hHinv, hHpsd, hHdef⟩ :=
    Representation.exists_isInvariantSesqForm_isPosSemidef_apply_self_ne_zero V.ρ
  let core : InnerProductSpace.Core ℂ V :=
    { inner x y := H x y
      conj_inner_symm x y := by simpa using hHpsd.isSymm.eq y x
      re_inner_nonneg x := by
        have hnn := hHpsd.isNonneg.nonneg x
        exact (Complex.le_def.mp hnn).1
      add_left x y z := by simp
      smul_left x y c := by simp
      definite x hx := by
        by_contra hne
        exact hHdef x hne hx }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore core.toCore
  let b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V := stdOrthonormalBasis ℂ V
  have hpres : ∀ (g : G) (x y : V), ⟪V.ρ g x, V.ρ g y⟫_ℂ = ⟪x, y⟫_ℂ :=
    fun g x y ↦ hHinv.apply g x y
  let ρ : G →* Matrix.unitaryGroup (Fin (finrank ℂ V)) ℂ :=
    { toFun := fun g ↦ ⟨LinearMap.toMatrix b.toBasis b.toBasis (V.ρ g), by
        rw [Matrix.mem_unitaryGroup_iff']
        ext i j
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
        have hcol (k : Fin (finrank ℂ V)) :
            V.ρ g (b k) = ∑ m : Fin (finrank ℂ V),
              (LinearMap.toMatrix b.toBasis b.toBasis (V.ρ g) m k) • b m := by
          simpa [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis] using
            (b.toBasis.sum_repr (V.ρ g (b k))).symm
        have hinner : ⟪V.ρ g (b i), V.ρ g (b j)⟫_ℂ =
            ∑ m : Fin (finrank ℂ V),
              star (LinearMap.toMatrix b.toBasis b.toBasis (V.ρ g) m i) *
                LinearMap.toMatrix b.toBasis b.toBasis (V.ρ g) m j := by
          rw [hcol i, hcol j, sum_inner]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [inner_sum, Finset.sum_eq_single m]
          · rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal m m]
            simp only [↓reduceIte, one_mul, mul_comm, Complex.star_def]
          · intro l _ hlm
            rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal m l]
            simp only [hlm.symm, ↓reduceIte, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        rw [← hinner, hpres g (b i) (b j), orthonormal_iff_ite.mp b.orthonormal i j]⟩
      map_one' := Subtype.ext <| by simp [LinearMap.toMatrix_one]
      map_mul' := fun g₁ g₂ ↦ Subtype.ext <| by simp [LinearMap.toMatrix_mul] }
  refine ⟨ρ, funext fun g ↦ ?_⟩
  change (LinearMap.toMatrix b.toBasis b.toBasis (V.ρ g)).trace = LinearMap.trace ℂ V (V.ρ g)
  rw [← LinearMap.trace_eq_matrix_trace ℂ b.toBasis]

/-- **Polar Unitary Conjugacy**: two unitary representations of a finite group with equal
characters are unitarily conjugate (`\label{thm:sct-bcl-polar}`). -/
theorem exists_unitary_conj_of_unitaryChar_eq {G : Type*} [Group G] [Finite G] {r : ℕ}
    (ρ₁ ρ₂ : G →* Matrix.unitaryGroup (Fin r) ℂ) (hchar : unitaryChar ρ₁ = unitaryChar ρ₂) :
    ∃ U : Matrix.unitaryGroup (Fin r) ℂ, ∀ g : G, ρ₂ g = U * ρ₁ g * U⁻¹ := by
  let E := EuclideanSpace ℂ (Fin r)
  let b := EuclideanSpace.basisFun (Fin r) ℂ
  let toRep (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) : Representation ℂ G E :=
    { toFun := fun g ↦ (LinearMap.toMatrix b.toBasis b.toBasis).symm (ρ g).1
      map_one' := by
        apply (LinearMap.toMatrix b.toBasis b.toBasis).injective
        rw [LinearEquiv.apply_symm_apply, LinearMap.toMatrix_one b.toBasis]; simp
      map_mul' := fun g₁ g₂ ↦ by
        apply (LinearMap.toMatrix b.toBasis b.toBasis).injective
        change (LinearMap.toMatrix b.toBasis b.toBasis)
            ((LinearMap.toMatrix b.toBasis b.toBasis).symm (ρ (g₁ * g₂)).1) =
          (LinearMap.toMatrix b.toBasis b.toBasis)
            (((LinearMap.toMatrix b.toBasis b.toBasis).symm (ρ g₁).1).comp
              ((LinearMap.toMatrix b.toBasis b.toBasis).symm (ρ g₂).1))
        rw [LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_mul, Submonoid.coe_mul] }
  have hchar_rep : (toRep ρ₁).character = (toRep ρ₂).character := funext fun g ↦ by
    have ht (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) :
        (toRep ρ).character g = unitaryChar ρ g := by
      change LinearMap.trace ℂ E ((LinearMap.toMatrix b.toBasis b.toBasis).symm (ρ g).1) =
        (ρ g).1.trace
      rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, LinearEquiv.apply_symm_apply]
    rw [ht ρ₁, ht ρ₂, hchar]
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_character_eq (toRep ρ₁) (toRep ρ₂) hchar_rep
  -- `A := e.toLinearMap` intertwines `toRep ρ₁` and `toRep ρ₂`; both act unitarily on `E`!
  let A : E →ₗ[ℂ] E := e.toLinearMap
  have hunit (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) (g : G) :
      (toRep ρ g).adjoint ∘ₗ (toRep ρ g) = 1 ∧ (toRep ρ g) ∘ₗ (toRep ρ g).adjoint = 1 := by
    have hadj : LinearMap.toMatrix b.toBasis b.toBasis (toRep ρ g).adjoint = (ρ g).1ᴴ := by
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis,
        LinearMap.adjoint_inner_right, ← inner_conj_symm, ← OrthonormalBasis.repr_apply_apply,
        ← OrthonormalBasis.coe_toBasis_repr_apply, ← OrthonormalBasis.coe_toBasis,
        ← LinearMap.toMatrix_apply]
      simp [toRep]
    have h1 : (ρ g).1ᴴ * (ρ g).1 = 1 := Matrix.mem_unitaryGroup_iff'.mp (ρ g).2
    have h2 : (ρ g).1 * (ρ g).1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (ρ g).2
    constructor
    · apply (LinearMap.toMatrix b.toBasis b.toBasis).injective
      rw [LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis, hadj,
        LinearMap.toMatrix_one b.toBasis]
      simp only [toRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.apply_symm_apply]
      exact h1
    · apply (LinearMap.toMatrix b.toBasis b.toBasis).injective
      rw [LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis, hadj,
        LinearMap.toMatrix_one b.toBasis]
      simp only [toRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.apply_symm_apply]
      exact h2
  have hA_inter (g : G) : A ∘ₗ toRep ρ₁ g = toRep ρ₂ g ∘ₗ A := e.isIntertwining' g
  have hgram_comm (g : G) : Commute (toRep ρ₁ g) (A.adjoint ∘ₗ A) := by
    have h1 : (toRep ρ₁ g).adjoint ∘ₗ (A.adjoint ∘ₗ A) ∘ₗ (toRep ρ₁ g) = A.adjoint ∘ₗ A := by
      calc (toRep ρ₁ g).adjoint ∘ₗ (A.adjoint ∘ₗ A) ∘ₗ (toRep ρ₁ g)
          = (A ∘ₗ toRep ρ₁ g).adjoint ∘ₗ (A ∘ₗ toRep ρ₁ g) := by
            simp [LinearMap.adjoint_comp, LinearMap.comp_assoc]
        _ = (toRep ρ₂ g ∘ₗ A).adjoint ∘ₗ (toRep ρ₂ g ∘ₗ A) := by rw [hA_inter g]
        _ = A.adjoint ∘ₗ ((toRep ρ₂ g).adjoint ∘ₗ toRep ρ₂ g) ∘ₗ A := by
            simp [LinearMap.adjoint_comp, LinearMap.comp_assoc]
        _ = A.adjoint ∘ₗ A := by rw [(hunit ρ₂ g).1]; simp [Module.End.one_eq_id]
    change toRep ρ₁ g ∘ₗ (A.adjoint ∘ₗ A) = (A.adjoint ∘ₗ A) ∘ₗ toRep ρ₁ g
    calc toRep ρ₁ g ∘ₗ (A.adjoint ∘ₗ A)
        = toRep ρ₁ g ∘ₗ ((toRep ρ₁ g).adjoint ∘ₗ (A.adjoint ∘ₗ A) ∘ₗ toRep ρ₁ g) := by rw [h1]
      _ = ((toRep ρ₁ g ∘ₗ (toRep ρ₁ g).adjoint) ∘ₗ (A.adjoint ∘ₗ A)) ∘ₗ toRep ρ₁ g := by
          simp [LinearMap.comp_assoc]
      _ = (A.adjoint ∘ₗ A) ∘ₗ toRep ρ₁ g := by rw [(hunit ρ₁ g).2]; simp [Module.End.one_eq_id]
  have habs_comm (g : G) : Commute (toRep ρ₁ g) A.operatorAbs :=
    LinearMap.commute_operatorAbs_of_commute (hgram_comm g)
  have habs_inj : Function.Injective A.operatorAbs :=
    LinearMap.operatorAbs_injective_iff.mpr e.injective
  let P : E ≃ₗ[ℂ] E := LinearEquiv.ofInjectiveEndo A.operatorAbs habs_inj
  let Ulin : E →ₗ[ℂ] E := A ∘ₗ P.symm.toLinearMap
  have hU_norm (x : E) : ‖Ulin x‖ = ‖x‖ := by
    calc ‖Ulin x‖ = ‖A (P.symm x)‖ := rfl
      _ = ‖A.operatorAbs (P.symm x)‖ := (LinearMap.norm_operatorAbs_apply A _).symm
      _ = ‖P (P.symm x)‖ := rfl
      _ = ‖x‖ := by rw [P.apply_symm_apply]
  have hU_inner (x y : E) : ⟪Ulin x, Ulin y⟫_ℂ = ⟪x, y⟫_ℂ :=
    (LinearMap.norm_map_iff_inner_map_map Ulin).mp hU_norm x y
  let U : Matrix.unitaryGroup (Fin r) ℂ :=
    ⟨LinearMap.toMatrix b.toBasis b.toBasis Ulin, by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
      have hcol (k : Fin r) :
          Ulin (b k) = ∑ m : Fin r, (LinearMap.toMatrix b.toBasis b.toBasis Ulin m k) • b m := by
        simpa [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis] using
          (b.toBasis.sum_repr (Ulin (b k))).symm
      have hinner : ⟪Ulin (b i), Ulin (b j)⟫_ℂ =
          ∑ m : Fin r, star (LinearMap.toMatrix b.toBasis b.toBasis Ulin m i) *
            LinearMap.toMatrix b.toBasis b.toBasis Ulin m j := by
        rw [hcol i, hcol j, sum_inner]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single m]
        · rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal m m]
          simp only [↓reduceIte, one_mul, mul_comm, Complex.star_def]
        · intro l _ hlm
          rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal m l]
          simp only [hlm.symm, ↓reduceIte, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      rw [← hinner, hU_inner (b i) (b j), orthonormal_iff_ite.mp b.orthonormal i j]⟩
  refine ⟨U, fun g ↦ ?_⟩
  have hU_inter : Ulin ∘ₗ toRep ρ₁ g = toRep ρ₂ g ∘ₗ Ulin := by
    have hP_comm : P.symm.toLinearMap ∘ₗ toRep ρ₁ g = toRep ρ₁ g ∘ₗ P.symm.toLinearMap := by
      apply LinearMap.ext; intro x
      apply P.injective
      have h1 := LinearMap.congr_fun (habs_comm g) (P.symm x)
      change toRep ρ₁ g (P (P.symm x)) = P (toRep ρ₁ g (P.symm x)) at h1
      simpa [P.apply_symm_apply] using h1
    calc Ulin ∘ₗ toRep ρ₁ g = A ∘ₗ (P.symm.toLinearMap ∘ₗ toRep ρ₁ g) := by
          simp [Ulin, LinearMap.comp_assoc]
      _ = (A ∘ₗ toRep ρ₁ g) ∘ₗ P.symm.toLinearMap := by
          rw [hP_comm, LinearMap.comp_assoc]
      _ = toRep ρ₂ g ∘ₗ Ulin := by rw [hA_inter g]; simp [Ulin, LinearMap.comp_assoc]
  have hmat : U.1 * (ρ₁ g).1 = (ρ₂ g).1 * U.1 := by
    have h1 := LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis Ulin (toRep ρ₁ g)
    have h2 := LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis (toRep ρ₂ g) Ulin
    rw [hU_inter, h2] at h1
    simp only [toRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.apply_symm_apply] at h1
    exact h1.symm
  refine eq_mul_inv_of_mul_eq (Subtype.ext ?_)
  simpa [Submonoid.coe_mul] using hmat.symm

/-- Reindexing a unitary representation along an equality of ranks
(`\label{def:sct-bcl-unitary}`). -/
def unitaryCast {G : Type*} [Group G] {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (ρ : G →* Matrix.unitaryGroup (Fin r₁) ℂ) : G →* Matrix.unitaryGroup (Fin r₂) ℂ :=
  (Matrix.unitaryReindexContinuousMulEquiv ℂ (finCongr h)).toMulEquiv.toMonoidHom.comp ρ

@[simp] theorem unitaryChar_unitaryCast {G : Type*} [Group G] {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (ρ : G →* Matrix.unitaryGroup (Fin r₁) ℂ) (g : G) :
    unitaryChar (unitaryCast h ρ) g = unitaryChar ρ g := by
  subst h
  simp only [unitaryCast, unitaryChar, MonoidHom.comp_apply, finCongr_refl,
    Matrix.unitaryReindexContinuousMulEquiv_refl]
  rfl

@[simp] theorem unitaryCast_rfl {G : Type*} [Group G] {r : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) :
    unitaryCast rfl ρ = ρ := by
  ext g : 1; simp [unitaryCast]; rfl

/-- Explicit diagonal-torus unitary lift `T_N(Fq) →* U(N)` (`\label{def:sct-bcl-torus}`). -/
def unitaryDiagTorusLift (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ) :
    (Fin N → Fqˣ) →* Matrix.unitaryGroup (Fin N) ℂ where
  toFun u := ⟨Matrix.diagonal fun i ↦
      (brauerLiftHom Fq (Units.map (algebraMap Fq (AlgebraicClosure Fq)).toMonoidHom (u i)) : ℂ), by
    rw [Matrix.diagonal_mem_unitary]
    refine Pi.mem_unitary_iff.mpr fun i ↦ ?_
    rw [Unitary.mem_iff, Complex.star_def, Complex.conj_mul', Complex.mul_conj',
      norm_brauerLiftHom]; simp⟩
  map_one' := Subtype.ext <| by ext i j; by_cases hij : i = j <;> simp [hij]
  map_mul' u v := Subtype.ext <| by simp [Matrix.diagonal_mul_diagonal]

@[simp] theorem unitaryChar_unitaryDiagTorusLift (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ)
    (u : Fin N → Fqˣ) :
    unitaryChar (unitaryDiagTorusLift Fq N) u = brauerChar Fq N (diagonalTorusHom Fq N u) := by
  rw [brauerChar_diagonalTorusHom]
  simp [unitaryChar, unitaryDiagTorusLift, Matrix.trace_diagonal]

@[simp] theorem unitaryDiagTorusLift_apply (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ)
    (u : Fin N → Fqˣ) (i j : Fin N) :
    (unitaryDiagTorusLift Fq N u).1 i j = Matrix.diagonal (fun k ↦
      (brauerLiftHom Fq (Units.map (algebraMap Fq (AlgebraicClosure Fq)).toMonoidHom (u k)) : ℂ))
      i j := by
  unfold unitaryDiagTorusLift; rfl

/-- **Unitary Brauer Lift Pair** for `GL_N(Fq)`: genuine unitary representations
`ρPos : GL_N(Fq) →* U(rPos)` and `ρNeg : GL_N(Fq) →* U(rNeg)` realizing
`unitaryChar ρPos - unitaryChar ρNeg = brauerChar Fq N` (`\label{thm:sct-bcl-pair}`). -/
theorem exists_brauerUnitaryPair (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ) :
    ∃ (rPos rNeg : ℕ) (ρPos : GL (Fin N) Fq →* Matrix.unitaryGroup (Fin rPos) ℂ)
      (ρNeg : GL (Fin N) Fq →* Matrix.unitaryGroup (Fin rNeg) ℂ),
      rPos = rNeg + N ∧ unitaryChar ρPos - unitaryChar ρNeg = brauerChar Fq N := by
  obtain ⟨A, B, hAB⟩ := exists_eq_character_sub_character (brauerChar_mem_virtualCharacters Fq N)
  obtain ⟨ρPos, hPos⟩ := exists_unitary_of_fdRep A
  obtain ⟨ρNeg, hNeg⟩ := exists_unitary_of_fdRep B
  have hdiff : unitaryChar ρPos - unitaryChar ρNeg = brauerChar Fq N := by
    rw [hPos, hNeg, hAB]
  have h1 := congrFun hdiff 1
  simp only [Pi.sub_apply, unitaryChar_one, brauerChar_one] at h1
  have hr : (finrank ℂ A : ℂ) = ((finrank ℂ B + N : ℕ) : ℂ) := by
    push_cast; linear_combination h1
  exact ⟨finrank ℂ A, finrank ℂ B, ρPos, ρNeg, Nat.cast_injective hr, hdiff⟩

/-- **Unitary Adams–Frobenius Conjugacy** for any Brauer unitary pair `(ρPos, ρNeg)` and any
Frobenius-power endomorphism `σ : Fq →+* Fq` with `∀ x, σ x = x ^ (ringChar Fq ^ e)`
(`\label{thm:sct-bcl-adams-frob}`). -/
theorem brauerUnitaryPair_adams_frob_conj (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ)
    {rPos rNeg : ℕ} (ρPos : GL (Fin N) Fq →* Matrix.unitaryGroup (Fin rPos) ℂ)
    (ρNeg : GL (Fin N) Fq →* Matrix.unitaryGroup (Fin rNeg) ℂ)
    (hdiff : unitaryChar ρPos - unitaryChar ρNeg = brauerChar Fq N)
    (e : ℕ) {σ : Fq →+* Fq} (hσ : ∀ x : Fq, σ x = x ^ (ringChar Fq ^ e)) :
    let q' := ringChar Fq ^ e
    let lhs := unitaryDirectSum
      (unitaryDirectSum (unitaryPolyBundle (adamsPosList q') ρPos)
        (unitaryPolyBundle (adamsNegList q') ρNeg))
      (ρNeg.comp (GeneralLinearGroup.map σ))
    let rhs := unitaryDirectSum
      (unitaryDirectSum (unitaryPolyBundle (adamsNegList q') ρPos)
        (unitaryPolyBundle (adamsPosList q') ρNeg))
      (ρPos.comp (GeneralLinearGroup.map σ))
    ∃ (hdim : polyBundleRank rPos (adamsPosList q') + polyBundleRank rNeg (adamsNegList q') + rNeg =
        polyBundleRank rPos (adamsNegList q') + polyBundleRank rNeg (adamsPosList q') + rPos)
      (U : Matrix.unitaryGroup
        (Fin (polyBundleRank rPos (adamsNegList q') + polyBundleRank rNeg (adamsPosList q') + rPos))
        ℂ),
      ∀ g : GL (Fin N) Fq, rhs g = U * unitaryCast hdim lhs g * U⁻¹ := by
  intro q' lhs rhs
  have hq' : 0 < q' := pow_pos (ringChar_prime_of_finiteField Fq).pos e
  have hchar : unitaryChar lhs = unitaryChar rhs := funext fun g ↦ by
    have h1 := unitaryChar_adamsPos_sub_adamsNeg ρPos hq' g
    have h2 := unitaryChar_adamsPos_sub_adamsNeg ρNeg hq' g
    have h3 : unitaryChar ρPos (g ^ q') - unitaryChar ρNeg (g ^ q') =
        brauerChar Fq N (g ^ q') := congrFun hdiff (g ^ q')
    have h4 : unitaryChar ρPos (GeneralLinearGroup.map σ g) -
        unitaryChar ρNeg (GeneralLinearGroup.map σ g) =
        brauerChar Fq N (GeneralLinearGroup.map σ g) :=
      congrFun hdiff (GeneralLinearGroup.map σ g)
    have h5 := brauerChar_map_iterateFrobenius Fq N e hσ g
    simp only [lhs, rhs, unitaryChar_unitaryDirectSum, unitaryChar_comp]
    linear_combination h1 - h2 + h3 - h4 - h5
  have hdim_c : ((polyBundleRank rPos (adamsPosList q') + polyBundleRank rNeg (adamsNegList q') +
      rNeg : ℕ) : ℂ) =
      ((polyBundleRank rPos (adamsNegList q') + polyBundleRank rNeg (adamsPosList q') +
      rPos : ℕ) : ℂ) := by
    simpa [lhs, rhs] using congrFun hchar 1
  have hdim : polyBundleRank rPos (adamsPosList q') + polyBundleRank rNeg (adamsNegList q') + rNeg =
      polyBundleRank rPos (adamsNegList q') + polyBundleRank rNeg (adamsPosList q') + rPos :=
    Nat.cast_injective hdim_c
  have hchar' : unitaryChar (unitaryCast hdim lhs) = unitaryChar rhs := funext fun g ↦ by
    rw [unitaryChar_unitaryCast, hchar]
  obtain ⟨U, hU⟩ := exists_unitary_conj_of_unitaryChar_eq (unitaryCast hdim lhs) rhs hchar'
  exact ⟨hdim, U, hU⟩

/-- **Unitary Stabilization Conjugacy** comparing Brauer unitary pairs for `GL_N(Fq)` and
`GL_{N+1}(Fq)` (`\label{thm:sct-bcl-stab}`). -/
theorem brauerUnitaryPair_stabilize_conj (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ)
    {rPos₁ rNeg₁ rPos₂ rNeg₂ : ℕ}
    (ρPos₁ : GL (Fin N) Fq →* Matrix.unitaryGroup (Fin rPos₁) ℂ)
    (ρNeg₁ : GL (Fin N) Fq →* Matrix.unitaryGroup (Fin rNeg₁) ℂ)
    (hdiff₁ : unitaryChar ρPos₁ - unitaryChar ρNeg₁ = brauerChar Fq N)
    (ρPos₂ : GL (Fin (N + 1)) Fq →* Matrix.unitaryGroup (Fin rPos₂) ℂ)
    (ρNeg₂ : GL (Fin (N + 1)) Fq →* Matrix.unitaryGroup (Fin rNeg₂) ℂ)
    (hdiff₂ : unitaryChar ρPos₂ - unitaryChar ρNeg₂ = brauerChar Fq (N + 1)) :
    let lhs := unitaryDirectSum (ρPos₂.comp (stabilizeGLHom Fq N)) ρNeg₁
    let rhs := unitaryDirectSum (unitaryDirectSum (ρNeg₂.comp (stabilizeGLHom Fq N)) ρPos₁)
      (unitaryTrivOne (GL (Fin N) Fq))
    ∃ (hdim : rPos₂ + rNeg₁ = rNeg₂ + rPos₁ + 1)
      (U : Matrix.unitaryGroup (Fin (rNeg₂ + rPos₁ + 1)) ℂ),
      ∀ g : GL (Fin N) Fq, rhs g = U * unitaryCast hdim lhs g * U⁻¹ := by
  intro lhs rhs
  have hchar : unitaryChar lhs = unitaryChar rhs := funext fun g ↦ by
    have h1 := congrFun hdiff₁ g
    have h2 := congrFun hdiff₂ (stabilizeGLHom Fq N g)
    have h3 := brauerChar_stabilizeGLHom Fq N g
    simp only [lhs, rhs, unitaryChar_unitaryDirectSum, unitaryChar_comp, Pi.sub_apply] at h1 h2 ⊢
    have htriv : unitaryChar (unitaryTrivOne (GL (Fin N) Fq)) g = 1 := by
      simp [unitaryChar, unitaryTrivOne]
    rw [htriv]
    linear_combination h2 - h1 + h3
  have hdim : rPos₂ + rNeg₁ = rNeg₂ + rPos₁ + 1 :=
    Nat.cast_injective (by simpa [lhs, rhs] using congrFun hchar 1)
  have hchar' : unitaryChar (unitaryCast hdim lhs) = unitaryChar rhs := funext fun g ↦ by
    rw [unitaryChar_unitaryCast, hchar]
  obtain ⟨U, hU⟩ := exists_unitary_conj_of_unitaryChar_eq (unitaryCast hdim lhs) rhs hchar'
  exact ⟨hdim, U, hU⟩

/-- **Unitary Diagonal-Torus Conjugacy**: restricting a Brauer unitary pair to `T_N(Fq)` identifies
`ρPos|_{T_N}` unitarily with `ρNeg|_{T_N} ⊕ unitaryDiagTorusLift Fq N`
(`\label{thm:sct-bcl-torus}`). -/
theorem brauerUnitaryPair_torus_conj (Fq : Type*) [Field Fq] [Finite Fq] (N : ℕ)
    {rPos rNeg : ℕ} (ρPos : GL (Fin N) Fq →* Matrix.unitaryGroup (Fin rPos) ℂ)
    (ρNeg : GL (Fin N) Fq →* Matrix.unitaryGroup (Fin rNeg) ℂ)
    (hdiff : unitaryChar ρPos - unitaryChar ρNeg = brauerChar Fq N) :
    let lhs := ρPos.comp (diagonalTorusHom Fq N)
    let rhs := unitaryDirectSum (ρNeg.comp (diagonalTorusHom Fq N)) (unitaryDiagTorusLift Fq N)
    ∃ (hdim : rPos = rNeg + N) (U : Matrix.unitaryGroup (Fin (rNeg + N)) ℂ),
      ∀ u : Fin N → Fqˣ, rhs u = U * unitaryCast hdim lhs u * U⁻¹ := by
  intro lhs rhs
  have hchar : unitaryChar lhs = unitaryChar rhs := funext fun u ↦ by
    have h1 := congrFun hdiff (diagonalTorusHom Fq N u)
    simp only [lhs, rhs, unitaryChar_unitaryDirectSum, unitaryChar_comp,
      unitaryChar_unitaryDiagTorusLift, Pi.sub_apply] at h1 ⊢
    linear_combination h1
  have hdim : rPos = rNeg + N :=
    Nat.cast_injective (by simpa [lhs, rhs] using congrFun hchar 1)
  have hchar' : unitaryChar (unitaryCast hdim lhs) = unitaryChar rhs := funext fun u ↦ by
    rw [unitaryChar_unitaryCast, hchar]
  obtain ⟨U, hU⟩ := exists_unitary_conj_of_unitaryChar_eq (unitaryCast hdim lhs) rhs hchar'
  exact ⟨hdim, U, hU⟩

/-- **Unitary Block-Sum Conjugacy**: pulling back a Brauer unitary pair along `blockDirectSumHom`
splits unitarily as the sum of the two block pairs (`\label{thm:sct-bcl-block}`). -/
theorem brauerUnitaryPair_blockSum_conj (Fq : Type*) [Field Fq] [Finite Fq] (m n : ℕ)
    {rPm rNm rPn rNn rPmn rNmn : ℕ}
    (ρPm : GL (Fin m) Fq →* Matrix.unitaryGroup (Fin rPm) ℂ)
    (ρNm : GL (Fin m) Fq →* Matrix.unitaryGroup (Fin rNm) ℂ)
    (hm : unitaryChar ρPm - unitaryChar ρNm = brauerChar Fq m)
    (ρPn : GL (Fin n) Fq →* Matrix.unitaryGroup (Fin rPn) ℂ)
    (ρNn : GL (Fin n) Fq →* Matrix.unitaryGroup (Fin rNn) ℂ)
    (hn : unitaryChar ρPn - unitaryChar ρNn = brauerChar Fq n)
    (ρPmn : GL (Fin (m + n)) Fq →* Matrix.unitaryGroup (Fin rPmn) ℂ)
    (ρNmn : GL (Fin (m + n)) Fq →* Matrix.unitaryGroup (Fin rNmn) ℂ)
    (hmn : unitaryChar ρPmn - unitaryChar ρNmn = brauerChar Fq (m + n)) :
    let lhs := unitaryDirectSum (ρPmn.comp (blockDirectSumHom Fq m n))
      (unitaryDirectSum (ρNm.comp (MonoidHom.fst _ _)) (ρNn.comp (MonoidHom.snd _ _)))
    let rhs := unitaryDirectSum (ρNmn.comp (blockDirectSumHom Fq m n))
      (unitaryDirectSum (ρPm.comp (MonoidHom.fst _ _)) (ρPn.comp (MonoidHom.snd _ _)))
    ∃ (hdim : rPmn + (rNm + rNn) = rNmn + (rPm + rPn))
      (U : Matrix.unitaryGroup (Fin (rNmn + (rPm + rPn))) ℂ),
      ∀ p : GL (Fin m) Fq × GL (Fin n) Fq, rhs p = U * unitaryCast hdim lhs p * U⁻¹ := by
  intro lhs rhs
  have hchar : unitaryChar lhs = unitaryChar rhs := funext fun ⟨A, B⟩ ↦ by
    have h1 := congrFun hm A
    have h2 := congrFun hn B
    have h3 := congrFun hmn (blockDirectSumHom Fq m n (A, B))
    have h4 := brauerChar_blockDirectSumHom Fq A B
    simp only [lhs, rhs, unitaryChar_unitaryDirectSum, unitaryChar_comp, MonoidHom.coe_fst,
      MonoidHom.coe_snd, Pi.sub_apply] at h1 h2 h3 ⊢
    linear_combination h3 - h1 - h2 + h4
  have hdim : rPmn + (rNm + rNn) = rNmn + (rPm + rPn) :=
    Nat.cast_injective (by simpa [lhs, rhs] using congrFun hchar 1)
  have hchar' : unitaryChar (unitaryCast hdim lhs) = unitaryChar rhs := funext fun p ↦ by
    rw [unitaryChar_unitaryCast, hchar]
  obtain ⟨U, hU⟩ := exists_unitary_conj_of_unitaryChar_eq (unitaryCast hdim lhs) rhs hchar'
  exact ⟨hdim, U, hU⟩

/-- Ground and sharpness witnesses for `BrauerCharLift` on `GL_1(𝔽_3)` and `GL_2(𝔽_2)`
(`\label{prop:sct-bcl-witness}`). -/
theorem ground_and_sharpness_brauerCharLift :
    brauerChar (ZMod 3) 1 1 = 1 ∧
      brauerChar (ZMod 2) 2 1 = 2 ∧
      brauerChar (ZMod 3) 1 (-1 : GL (Fin 1) (ZMod 3)) = -1 := by
  refine ⟨by simp, by simp, ?_⟩
  have hneg : (-1 : GL (Fin 1) (ZMod 3)) = diagonalTorusHom (ZMod 3) 1 (fun _ ↦ -1) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, coe_diagonalTorusHom]
    simp
  rw [hneg, brauerChar_diagonalTorusHom]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  set u : (AlgebraicClosure (ZMod 3))ˣ :=
    Units.map (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))).toMonoidHom (-1)
  have hu_eq : u = -1 := Units.ext (by simp [u])
  have hu2 : u ^ 2 = 1 := by simp [hu_eq]
  have hune1 : u ≠ 1 := by
    intro h
    have hv : (-1 : AlgebraicClosure (ZMod 3)) = 1 := congrArg Units.val (hu_eq.symm.trans h)
    have h2 : (2 : AlgebraicClosure (ZMod 3)) = 0 := by
      have : (1 : AlgebraicClosure (ZMod 3)) + 1 = 0 := by linear_combination -hv
      simpa [one_add_one_eq_two] using this
    have h3 : CharP (AlgebraicClosure (ZMod 3)) 3 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))).injective 3
    have hd : 3 ∣ 2 := (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod 3)) 3 2).mp h2
    omega
  have hz2 : (brauerLiftHom (ZMod 3) u : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hu2, map_one, Units.val_one]
  have hzne1 : (brauerLiftHom (ZMod 3) u : ℂ) ≠ 1 := fun h ↦
    hune1 (brauerLiftHom_injective (ZMod 3) (Units.ext (by simpa using h)))
  exact (sq_eq_one_iff.mp hz2).resolve_left hzne1

end UnitaryBrauerLift


end PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharLift
