/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Chebotarev.Representation
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.FrobeniusTraceRationality
public import Mathlib.FieldTheory.Galois.Profinite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weakly Compatible Galois Systems and Brauer–Nesbitt Semisimplification Uniqueness

Under standard Lean axioms, this module develops the purely representation-theoretic assembly of
weakly compatible $\ell$-adic Galois systems (`PaperLib.GaloisRep.IsWeaklyCompatibleSystem`) and
profinite Chebotarev–Brauer–Nesbitt semisimplification and $\mathrm{GL}_n$-conjugacy uniqueness for
families of Galois representations sharing a finite bad-place set $S_0$ and an $i_\infty$-rational
Satake system $\alpha$, cleanly separated from any automorphic input:

1. **Profinite arithmetic Frobenius existence and Chebotarev density on $G_F$**:
   `PaperLib.GaloisRep.exists_prime_and_isArithFrobAt_algebraicClosure`,
   `PaperLib.GaloisRep.arithFrobSelector`, `PaperLib.GaloisRep.arithFrobSet`,
   `PaperLib.GaloisRep.dense_arithFrobSet_compl`, and
   `PaperLib.GaloisRep.finite_places_above_natPrime` lift finite-extension Frobenius elements via
   Krull compactness to prove unconditionally that arithmetic Frobenius elements outside any finite
   place set are dense in `Field.absoluteGaloisGroup F`.
2. **Choice-free and Serre weakly compatible Galois systems from shared Satake data**:
   `PaperLib.GaloisRep.PadicPrimeIndex`, `PaperLib.GaloisRep.IsWeaklyCompatibleSystem`,
   `PaperLib.GaloisRep.IsWeaklyCompatibleSystem.toRepresentationIsWeaklyCompatibleSystem`,
   `PaperLib.GaloisRep.HasUnramifiedSatakeFrobenius`,
   `PaperLib.GaloisRep.HasPolarizedSatakeFrobenius`,
   `PaperLib.GaloisRep.isWeaklyCompatibleSystem_of_unramifiedSatakeFrobenius`, and
   `PaperLib.GaloisRep.isWeaklyCompatibleSystem_of_polarizedSatakeFrobenius`.
3. **Brauer–Nesbitt semisimplification and $\mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ conjugacy
   uniqueness**:
   `PaperLib.GaloisRep.IsSemisimplificationOf`,
   `PaperLib.GaloisRep.trace_eq_everywhere_of_unramifiedSatakeFrobenius`,
   `PaperLib.GaloisRep.semisimplification_equiv_of_unramifiedSatakeFrobenius`,
   `PaperLib.GaloisRep.semisimplification_equiv_of_polarizedSatakeFrobenius`,
   `PaperLib.GaloisRep.exists_conj_gl_of_semisimple_unramifiedSatakeFrobenius`, and
   `PaperLib.GaloisRep.exists_conj_gl_of_semisimple_polarizedSatakeFrobenius`, together with
   rank-one non-vacuity and unipotent semisimplification sharpness witnesses.

## Main declarations

- `PaperLib.GaloisRep.exists_prime_and_isArithFrobAt_algebraicClosure`,
  `PaperLib.GaloisRep.arithFrobSelector`, `PaperLib.GaloisRep.arithFrobSet`,
  `PaperLib.GaloisRep.dense_arithFrobSet_compl`,
  `PaperLib.GaloisRep.finite_places_above_natPrime`.
- `PaperLib.GaloisRep.PadicPrimeIndex`, `PaperLib.GaloisRep.PadicPrimeIndex.CoeffField`,
  `PaperLib.GaloisRep.PadicPrimeIndex.ofPrime`, `PaperLib.GaloisRep.badPlaceSet`,
  `PaperLib.GaloisRep.IsWeaklyCompatibleSystem`,
  `PaperLib.GaloisRep.IsWeaklyCompatibleSystem.toRepresentationIsWeaklyCompatibleSystem`,
  `PaperLib.GaloisRep.HasUnramifiedSatakeFrobenius`,
  `PaperLib.GaloisRep.HasPolarizedSatakeFrobenius`,
  `PaperLib.GaloisRep.isWeaklyCompatibleSystem_of_unramifiedSatakeFrobenius`,
  `PaperLib.GaloisRep.isWeaklyCompatibleSystem_of_polarizedSatakeFrobenius`.
- `PaperLib.GaloisRep.nonempty_equiv_glRepresentation_iff_exists_conj_gl`,
  `PaperLib.GaloisRep.IsSemisimplificationOf`,
  `PaperLib.GaloisRep.trace_eq_everywhere_of_unramifiedSatakeFrobenius`,
  `PaperLib.GaloisRep.semisimplification_equiv_of_unramifiedSatakeFrobenius`,
  `PaperLib.GaloisRep.semisimplification_equiv_of_polarizedSatakeFrobenius`,
  `PaperLib.GaloisRep.exists_conj_gl_of_semisimple_unramifiedSatakeFrobenius`,
  `PaperLib.GaloisRep.exists_conj_gl_of_semisimple_polarizedSatakeFrobenius`,
  `PaperLib.GaloisRep.isWeaklyCompatibleSystem_trivial_one`,
  `PaperLib.GaloisRep.exists_unipotent_semisimplification_not_conj`.
-/

public noncomputable section

open Complex IsDedekindDomain Matrix NumberField Polynomial
open scoped BigOperators MatrixGroups NumberField nonZeroDivisors Topology

namespace PaperLib

namespace GaloisRep

/-! ### 1. Profinite Frobenius Existence and Chebotarev Density on $G_F$ -/

section ProfiniteChebotarev

private lemma nonempty_iInter_of_fip {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    (C : ι → Set X) (hclosed : ∀ i, IsClosed (C i))
    (hfip : ∀ t : Finset ι, (⋂ i ∈ t, C i).Nonempty) :
    (⋂ i, C i).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcov : (Set.univ : Set X) ⊆ ⋃ i, (C i)ᶜ := by
    rw [← Set.compl_iInter, hemp, Set.compl_empty]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ (C i)ᶜ)
    (fun i ↦ (hclosed i).isOpen_compl) hcov
  obtain ⟨x, hx⟩ := hfip t
  obtain ⟨i, hit, hxi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact hxi (Set.mem_iInter₂.mp hx i hit)

private lemma isClosed_of_right_inv_open_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (hH : IsOpen (H : Set G)) (S : Set G)
    (hS : ∀ (g h : G), h ∈ H → (g * h ∈ S ↔ g ∈ S)) :
    IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(g * ·) '' (H : Set G), ?_, (Homeomorph.mulLeft g).isOpenMap _ hH,
    ⟨1, H.one_mem, mul_one g⟩⟩
  rintro _ ⟨h, hh, rfl⟩ hgS
  exact hg ((hS g h hh).mp hgS)

private def intMap {F : Type*} [Field F] (M : IntermediateField F (AlgebraicClosure F)) :
    𝓞 M →+* 𝓞 (AlgebraicClosure F) where
  toFun x := ⟨(x : M), IsIntegral.map M.val x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma mem_ringOfIntegers_of_mem {F : Type*} [Field F]
    (M : IntermediateField F (AlgebraicClosure F)) {z : AlgebraicClosure F}
    (hz : IsIntegral ℤ z) (hzM : z ∈ M) :
    (⟨z, hzM⟩ : M) ∈ integralClosure ℤ M := by
  rw [mem_integralClosure_iff]
  obtain ⟨p, hp_mon, hp_eval⟩ := hz
  refine ⟨p, hp_mon, Subtype.ext ?_⟩
  have hhom := Polynomial.hom_eval₂ p (algebraMap ℤ M) M.val.toRingHom ⟨z, hzM⟩
  change M.val.toRingHom (Polynomial.eval₂ (algebraMap ℤ M) ⟨z, hzM⟩ p) = 0
  have halg : M.val.toRingHom.comp (algebraMap ℤ M) = algebraMap ℤ (AlgebraicClosure F) :=
    RingHom.ext fun n ↦ map_intCast M.val.toRingHom n
  rw [hhom, halg]
  exact hp_eval

private lemma intMap_comp_algebraMap {F : Type*} [Field F]
    (M : IntermediateField F (AlgebraicClosure F)) :
    (intMap M).comp (algebraMap (𝓞 F) (𝓞 M)) = algebraMap (𝓞 F) (𝓞 (AlgebraicClosure F)) := by
  ext x
  exact M.val.commutes (x : F)

private lemma smul_intMap {F : Type*} [Field F] (M : IntermediateField F (AlgebraicClosure F))
    [Normal F M] (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : 𝓞 M) :
    σ • intMap M x = intMap M ((σ.restrictNormal M) • x) :=
  Subtype.ext (AlgEquiv.restrictNormal_commutes σ M (x : M)).symm

private lemma isIntegral_intMap_ext {F : Type*} [Field F]
    (M : IntermediateField F (AlgebraicClosure F)) :
    let _ : Algebra (𝓞 M) (𝓞 (AlgebraicClosure F)) := (intMap M).toAlgebra
    Algebra.IsIntegral (𝓞 M) (𝓞 (AlgebraicClosure F)) := by
  let _ : Algebra (𝓞 M) (𝓞 (AlgebraicClosure F)) := (intMap M).toAlgebra
  have _ : IsScalarTower ℤ (𝓞 M) (𝓞 (AlgebraicClosure F)) :=
    IsScalarTower.of_algebraMap_eq fun z ↦ Subtype.ext (by simp)
  exact ⟨fun y ↦ IsIntegral.tower_top (R := ℤ) (Algebra.IsIntegral.isIntegral y)⟩

private lemma comap_intMap_liesOver_and_ne_bot {F : Type*} [Field F] [NumberField F]
    (M : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F M]
    (w : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 (AlgebraicClosure F)))
    [hQw : Q.LiesOver w.asIdeal] :
    (Q.comap (intMap M)).LiesOver w.asIdeal ∧ Q.comap (intMap M) ≠ ⊥ := by
  have hQM_lies : (Q.comap (intMap M)).LiesOver w.asIdeal := by
    refine ⟨?_⟩
    rw [hQw.over]
    ext x
    change intMap M (algebraMap (𝓞 F) (𝓞 M) x) ∈ Q ↔
      algebraMap (𝓞 F) (𝓞 (AlgebraicClosure F)) x ∈ Q
    rw [← RingHom.comp_apply, intMap_comp_algebraMap]
  refine ⟨hQM_lies, fun hbot ↦ ?_⟩
  let _ : NumberField M :=
    { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F M }
  obtain ⟨u, huw, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have hmem : algebraMap (𝓞 F) (𝓞 M) u ∈ Q.comap (intMap M) := by
    rw [hQM_lies.over] at huw
    exact huw
  rw [hbot, Ideal.mem_bot] at hmem
  exact hu0 ((FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 M)) (hmem.trans (map_zero _).symm))

private lemma algEquiv_eq_of_ringOfIntegers_eq {F L : Type*} [Field F] [Field L]
    [NumberField L] [Algebra F L] {σ₁ σ₂ : L ≃ₐ[F] L}
    (h : ∀ x : 𝓞 L, σ₁ • x = σ₂ • x) : σ₁ = σ₂ := by
  ext y
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (𝓞 L)⁰ y
  dsimp only at hab
  have hb0 : algebraMap (𝓞 L) L b.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have h_coe : ∀ x : 𝓞 L, σ₁ (algebraMap (𝓞 L) L x) = σ₂ (algebraMap (𝓞 L) L x) :=
    fun x ↦ congrArg (algebraMap (𝓞 L) L) (h x)
  have hmul : σ₁ y * σ₂ (algebraMap (𝓞 L) L b.1) = σ₂ y * σ₂ (algebraMap (𝓞 L) L b.1) := by
    rw [← h_coe b.1, ← map_mul, hab, h_coe a, ← hab, map_mul, h_coe b.1]
  exact mul_right_cancel₀ ((map_ne_zero_iff σ₂ σ₂.injective).mpr hb0) hmul

private lemma exists_lift_isArithFrobAt {F : Type*} [Field F] [NumberField F]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [Normal F L]
    (w : HeightOneSpectrum (𝓞 F))
    (hur : let _ : NumberField L :=
        { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F L }
      ∀ (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver w.asIdeal], Algebra.IsUnramifiedAt (𝓞 F) P)
    (Q_L : Ideal (𝓞 L)) [Q_L.IsPrime] [Q_L.LiesOver w.asIdeal]
    (τ₀ : L ≃ₐ[F] L) (hτ₀ : IsArithFrobAt (𝓞 F) τ₀ Q_L) :
    ∃ (Q : Ideal (𝓞 (AlgebraicClosure F))) (_ : Q.IsPrime) (_ : Q.LiesOver w.asIdeal)
      (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
      IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F) σ Q ∧
      σ.restrictNormal L = τ₀ := by
  let _ : NumberField L :=
    { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F L }
  let _ : Algebra (𝓞 L) (𝓞 (AlgebraicClosure F)) := (intMap L).toAlgebra
  have _ : Algebra.IsIntegral (𝓞 L) (𝓞 (AlgebraicClosure F)) := isIntegral_intMap_ext L
  have hbot_le : Ideal.under (𝓞 L) (⊥ : Ideal (𝓞 (AlgebraicClosure F))) ≤ Q_L := fun z hz ↦ by
    change intMap L z = 0 at hz
    have hz1 := congrArg (fun u : 𝓞 (AlgebraicClosure F) ↦ (u : AlgebraicClosure F)) hz
    have hz0 : z = 0 := Subtype.ext (Subtype.ext hz1)
    rw [hz0]
    exact Q_L.zero_mem
  obtain ⟨Q, _, hQ_prime, hQ_under_L⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral Q_L (⊥ : Ideal (𝓞 (AlgebraicClosure F))) hbot_le
  have hQ_lies_w : Q.LiesOver w.asIdeal := by
    refine ⟨?_⟩
    have hwL : w.asIdeal = Ideal.under (𝓞 F) Q_L :=
      Ideal.LiesOver.over (P := Q_L) (p := w.asIdeal)
    rw [hwL, ← hQ_under_L]
    ext x
    change intMap L (algebraMap (𝓞 F) (𝓞 L) x) ∈ Q ↔
      algebraMap (𝓞 F) (𝓞 (AlgebraicClosure F)) x ∈ Q
    rw [← RingHom.comp_apply, intMap_comp_algebraMap]
  let q := Nat.card (𝓞 F ⧸ Ideal.under (𝓞 F) Q)
  let C : 𝓞 (AlgebraicClosure F) → Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    fun x ↦ { σ | σ.restrictNormal L = τ₀ ∧ σ • x - x ^ q ∈ Q }
  have hC_closed : ∀ x, IsClosed (C x) := by
    intro x
    have hx_int : IsIntegral F (x : AlgebraicClosure F) :=
      (Algebra.IsAlgebraic.isAlgebraic (x : AlgebraicClosure F)).isIntegral
    let Ax := IntermediateField.adjoin F ({(x : AlgebraicClosure F)} : Set (AlgebraicClosure F))
    have _ : Finite ({(x : AlgebraicClosure F)} : Set (AlgebraicClosure F)) :=
      Set.finite_singleton _
    have _ : FiniteDimensional F Ax :=
      IntermediateField.finiteDimensional_adjoin fun z hz ↦ Set.mem_singleton_iff.mp hz ▸ hx_int
    let Ex : IntermediateField F (AlgebraicClosure F) := L ⊔ Ax
    have _ : FiniteDimensional F Ex := IntermediateField.finiteDimensional_sup L Ax
    let _ : TopologicalSpace (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
      krullTopology F (AlgebraicClosure F)
    refine isClosed_of_right_inv_open_subgroup Ex.fixingSubgroup
      (IntermediateField.fixingSubgroup_isOpen Ex) (C x) fun g h hh ↦ ?_
    have hhL : AlgEquiv.restrictNormalHom L h = 1 := AlgEquiv.ext fun y ↦ Subtype.ext <|
      (AlgEquiv.restrictNormal_commutes h L y).trans (hh ⟨y.1, (le_sup_left : L ≤ Ex) y.2⟩)
    have hhx : h • x = x := Subtype.ext (hh ⟨(x : AlgebraicClosure F),
      (le_sup_right : Ax ≤ Ex) (IntermediateField.subset_adjoin F _ (Set.mem_singleton _))⟩)
    have hmul_L : (g * h).restrictNormal L = g.restrictNormal L := by
      change (AlgEquiv.restrictNormalHom L) (g * h) = (AlgEquiv.restrictNormalHom L) g
      rw [map_mul, hhL, mul_one]
    change ((g * h).restrictNormal L = τ₀ ∧ (g * h) • x - x ^ q ∈ Q) ↔
      (g.restrictNormal L = τ₀ ∧ g • x - x ^ q ∈ Q)
    rw [hmul_L, mul_smul, hhx]
  have hC_fip : ∀ t : Finset (𝓞 (AlgebraicClosure F)), (⋂ x ∈ t, C x).Nonempty := by
    intro t
    let St : Set (AlgebraicClosure F) :=
      (fun x : 𝓞 (AlgebraicClosure F) ↦ (x : AlgebraicClosure F)) '' (t : Set _)
    have _ : Finite St := Set.Finite.to_subtype (t.finite_toSet.image _)
    have _ : FiniteDimensional F (IntermediateField.adjoin F St) :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦
        (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    let Et : IntermediateField F (AlgebraicClosure F) := L ⊔ IntermediateField.adjoin F St
    have _ : FiniteDimensional F Et := IntermediateField.finiteDimensional_sup L _
    let M := IntermediateField.normalClosure F Et (AlgebraicClosure F)
    have _ : FiniteDimensional F M := normalClosure.is_finiteDimensional F Et (AlgebraicClosure F)
    have _ : Normal F M := normalClosure.normal F Et (AlgebraicClosure F)
    let _ : NumberField M :=
      { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F M }
    have _ : IsGalois F M := IsGalois.mk
    have hLM : L ≤ M := (le_sup_left : L ≤ Et).trans (IntermediateField.le_normalClosure Et)
    let Q_M : Ideal (𝓞 M) := Q.comap (intMap M)
    have _ : Q_M.IsPrime := hQ_prime.comap (intMap M)
    obtain ⟨hQM_lies_w, hQM_ne_bot⟩ := comap_intMap_liesOver_and_ne_bot M w Q
    obtain ⟨σ_M, hσ_M⟩ := NumberField.exists_isArithFrobAt F Q_M hQM_ne_bot
    let σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F :=
      AlgEquiv.liftNormal σ_M (AlgebraicClosure F)
    have hσ_restrict_M : σ.restrictNormal M = σ_M := AlgEquiv.ext fun y ↦ Subtype.ext <|
      (AlgEquiv.restrictNormal_commutes σ M y).trans
        (AlgEquiv.liftNormal_commutes σ_M (AlgebraicClosure F) y)
    have hσ_frob_M : ∀ x : 𝓞 M, σ_M • x - x ^ q ∈ Q_M := fun x ↦ by
      have hcard_eq : Nat.card (𝓞 F ⧸ Ideal.under (𝓞 F) Q_M) = q := by
        dsimp only [q]
        rw [← hQM_lies_w.over, ← hQ_lies_w.over]
      rw [← hcard_eq]
      exact hσ_M x
    have hσ_restrict_L : σ.restrictNormal L = τ₀ := by
      have hfrob_L : IsArithFrobAt (𝓞 F) (σ.restrictNormal L) Q_L := fun x ↦ by
        let xM : 𝓞 M := ⟨⟨(x : L), hLM (x : L).2⟩,
          mem_ringOfIntegers_of_mem M (IsIntegral.map L.val x.2) (hLM (x : L).2)⟩
        have hmemM : intMap M (σ_M • xM - xM ^ q) ∈ Q := hσ_frob_M xM
        have hcardL : Nat.card (𝓞 F ⧸ Ideal.under (𝓞 F) Q_L) = q := by
          dsimp only [q]
          rw [← Ideal.LiesOver.over (P := Q_L) (p := w.asIdeal), ← hQ_lies_w.over]
        have hint : intMap L ((σ.restrictNormal L) • x -
            x ^ Nat.card (𝓞 F ⧸ Ideal.under (𝓞 F) Q_L)) = intMap M (σ_M • xM - xM ^ q) := by
          have hxLM : intMap L x = intMap M xM := rfl
          rw [hcardL, map_sub, map_pow, map_sub, map_pow, ← hσ_restrict_M, ← smul_intMap L,
            ← smul_intMap M, hxLM]
        have hmemL : intMap L ((σ.restrictNormal L) • x -
            x ^ Nat.card (𝓞 F ⧸ Ideal.under (𝓞 F) Q_L)) ∈ Q := by
          rw [hint]
          exact hmemM
        have hmemQL : ((σ.restrictNormal L) • x -
            x ^ Nat.card (𝓞 F ⧸ Ideal.under (𝓞 F) Q_L)) ∈ Ideal.under (𝓞 L) Q := hmemL
        rwa [hQ_under_L] at hmemQL
      have _ : Algebra.IsUnramifiedAt (𝓞 F) Q_L := hur Q_L
      have h_alg := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hfrob_L hτ₀
        (fun z hz ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hz (h0 ▸ Q_L.zero_mem))
      exact algEquiv_eq_of_ringOfIntegers_eq fun x ↦ DFunLike.congr_fun h_alg x
    refine ⟨σ, Set.mem_iInter₂.mpr fun x hxt ↦ ⟨hσ_restrict_L, ?_⟩⟩
    have hxM : (x : AlgebraicClosure F) ∈ M := IntermediateField.le_normalClosure Et
      ((le_sup_right : IntermediateField.adjoin F St ≤ Et)
        (IntermediateField.subset_adjoin F St ⟨x, hxt, rfl⟩))
    let xM : 𝓞 M := ⟨⟨(x : AlgebraicClosure F), hxM⟩, mem_ringOfIntegers_of_mem M x.2 hxM⟩
    have hx_eq : intMap M xM = x := rfl
    have hmemM : intMap M (σ_M • xM - xM ^ q) ∈ Q := hσ_frob_M xM
    rw [map_sub, map_pow, ← hσ_restrict_M, ← smul_intMap M, hx_eq] at hmemM
    exact hmemM
  let _ : TopologicalSpace (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    krullTopology F (AlgebraicClosure F)
  let _ : CompactSpace (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    inferInstanceAs (CompactSpace (Field.absoluteGaloisGroup F))
  obtain ⟨σ, hσ⟩ := nonempty_iInter_of_fip C hC_closed hC_fip
  exact ⟨Q, hQ_prime, hQ_lies_w, σ, fun x ↦ (Set.mem_iInter.mp hσ x).2,
    (Set.mem_iInter.mp hσ 0).1⟩

/-- **Existence of Arithmetic Frobenius in $G_F$ at Every Finite Place**: for every number field
$F$ and height-one prime $w$ of $\mathcal{O}_F$, there exist a prime ideal $Q$ of
$\mathcal{O}_{\overline{F}}$ lying over $w$ and an arithmetic Frobenius automorphism
$\sigma \in \mathrm{Gal}(\overline{F} / F)$ at $Q$. -/
theorem exists_prime_and_isArithFrobAt_algebraicClosure {F : Type*} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) :
    ∃ (Q : Ideal (𝓞 (AlgebraicClosure F))) (_ : Q.IsPrime) (_ : Q.LiesOver w.asIdeal)
      (σ : Field.absoluteGaloisGroup F),
      IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F) σ Q := by
  have _ : Algebra.IsIntegral (𝓞 F) (𝓞 (AlgebraicClosure F)) := by
    have _ : IsScalarTower ℤ (𝓞 F) (𝓞 (AlgebraicClosure F)) :=
      IsScalarTower.of_algebraMap_eq fun z ↦ Subtype.ext (by simp)
    exact ⟨fun y ↦ IsIntegral.tower_top (R := ℤ) (Algebra.IsIntegral.isIntegral y)⟩
  have hbot_le : Ideal.under (𝓞 F) (⊥ : Ideal (𝓞 (AlgebraicClosure F))) ≤ w.asIdeal :=
    fun z hz ↦ by
      have hz0 := (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 (AlgebraicClosure F)))
        ((Ideal.mem_bot.mp hz).trans (map_zero _).symm)
      exact hz0 ▸ w.asIdeal.zero_mem
  obtain ⟨Q, _, hQ_prime, hQ_under⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
    (⊥ : Ideal (𝓞 (AlgebraicClosure F))) hbot_le
  have hQ_lies : Q.LiesOver w.asIdeal := ⟨hQ_under.symm⟩
  let q := Nat.card (𝓞 F ⧸ Ideal.under (𝓞 F) Q)
  let C : 𝓞 (AlgebraicClosure F) → Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    fun x ↦ { σ | σ • x - x ^ q ∈ Q }
  have hC_closed : ∀ x, IsClosed (C x) := fun x ↦ by
    have hx_int : IsIntegral F (x : AlgebraicClosure F) :=
      (Algebra.IsAlgebraic.isAlgebraic (x : AlgebraicClosure F)).isIntegral
    let Ax := IntermediateField.adjoin F ({(x : AlgebraicClosure F)} : Set (AlgebraicClosure F))
    have _ : Finite ({(x : AlgebraicClosure F)} : Set (AlgebraicClosure F)) :=
      Set.finite_singleton _
    have _ : FiniteDimensional F Ax :=
      IntermediateField.finiteDimensional_adjoin fun z hz ↦ Set.mem_singleton_iff.mp hz ▸ hx_int
    let _ : TopologicalSpace (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
      krullTopology F (AlgebraicClosure F)
    refine isClosed_of_right_inv_open_subgroup Ax.fixingSubgroup
      (IntermediateField.fixingSubgroup_isOpen Ax) (C x) fun g h hh ↦ ?_
    have hhx : h • x = x := Subtype.ext (hh ⟨(x : AlgebraicClosure F),
      IntermediateField.subset_adjoin F _ (Set.mem_singleton _)⟩)
    change ((g * h) • x - x ^ q ∈ Q) ↔ (g • x - x ^ q ∈ Q)
    rw [mul_smul, hhx]
  have hC_fip : ∀ t : Finset (𝓞 (AlgebraicClosure F)), (⋂ x ∈ t, C x).Nonempty := fun t ↦ by
    let St : Set (AlgebraicClosure F) :=
      (fun x : 𝓞 (AlgebraicClosure F) ↦ (x : AlgebraicClosure F)) '' (t : Set _)
    have _ : Finite St := Set.Finite.to_subtype (t.finite_toSet.image _)
    have _ : FiniteDimensional F (IntermediateField.adjoin F St) :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦
        (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    let M := IntermediateField.normalClosure F (IntermediateField.adjoin F St) (AlgebraicClosure F)
    have _ : FiniteDimensional F M :=
      normalClosure.is_finiteDimensional F (IntermediateField.adjoin F St) (AlgebraicClosure F)
    have _ : Normal F M :=
      normalClosure.normal F (IntermediateField.adjoin F St) (AlgebraicClosure F)
    let _ : NumberField M :=
      { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F M }
    have _ : IsGalois F M := IsGalois.mk
    let Q_M : Ideal (𝓞 M) := Q.comap (intMap M)
    have _ : Q_M.IsPrime := hQ_prime.comap (intMap M)
    obtain ⟨hQM_lies_w, hQM_ne_bot⟩ := comap_intMap_liesOver_and_ne_bot M w Q
    obtain ⟨σ_M, hσ_M⟩ := NumberField.exists_isArithFrobAt F Q_M hQM_ne_bot
    let σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F :=
      AlgEquiv.liftNormal σ_M (AlgebraicClosure F)
    have hσ_restrict_M : σ.restrictNormal M = σ_M := AlgEquiv.ext fun y ↦ Subtype.ext <|
      (AlgEquiv.restrictNormal_commutes σ M y).trans
        (AlgEquiv.liftNormal_commutes σ_M (AlgebraicClosure F) y)
    refine ⟨σ, Set.mem_iInter₂.mpr fun x hxt ↦ ?_⟩
    have hxM : (x : AlgebraicClosure F) ∈ M :=
      IntermediateField.le_normalClosure (IntermediateField.adjoin F St)
        (IntermediateField.subset_adjoin F St ⟨x, hxt, rfl⟩)
    let xM : 𝓞 M := ⟨⟨(x : AlgebraicClosure F), hxM⟩, mem_ringOfIntegers_of_mem M x.2 hxM⟩
    have hx_eq : intMap M xM = x := rfl
    have hcard_eq : Nat.card (𝓞 F ⧸ Ideal.under (𝓞 F) Q_M) = q := by
      dsimp only [q]
      rw [← hQM_lies_w.over, ← hQ_lies.over]
    have hmemM : intMap M (σ_M • xM - xM ^ q) ∈ Q := hcard_eq ▸ hσ_M xM
    rw [map_sub, map_pow, ← hσ_restrict_M, ← smul_intMap M, hx_eq] at hmemM
    exact hmemM
  let _ : TopologicalSpace (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    krullTopology F (AlgebraicClosure F)
  let _ : CompactSpace (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    inferInstanceAs (CompactSpace (Field.absoluteGaloisGroup F))
  obtain ⟨σ, hσ⟩ := nonempty_iInter_of_fip C hC_closed hC_fip
  exact ⟨Q, hQ_prime, hQ_lies, σ, fun x ↦ Set.mem_iInter.mp hσ x⟩

/-- Canonical global arithmetic Frobenius selector assigning to each finite place $w$ of $F$ a
prime $Q \mid w$ of $\mathcal{O}_{\overline{F}}$ and an arithmetic Frobenius
$\sigma_w \in \mathrm{Gal}(\overline{F} / F)$ at $Q$. -/
def arithFrobSelector (F : Type*) [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) :
    { p : Ideal (𝓞 (AlgebraicClosure F)) × Field.absoluteGaloisGroup F //
      p.1.IsPrime ∧ p.1.LiesOver w.asIdeal ∧
      IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F) p.2 p.1 } :=
  let h := exists_prime_and_isArithFrobAt_algebraicClosure w
  let h1 := h.choose_spec
  let h2 := h1.choose_spec
  ⟨(h.choose, h2.choose_spec.choose), h1.choose, h2.choose, h2.choose_spec.choose_spec⟩

/-- The prime ideal selected by `arithFrobSelector F w` is prime. -/
@[simp]
theorem arithFrobSelector_isPrime {F : Type*} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) :
    (arithFrobSelector F w).1.1.IsPrime := by
  exact (arithFrobSelector F w).2.1

/-- The prime ideal selected by `arithFrobSelector F w` lies over `w.asIdeal`. -/
@[simp]
theorem arithFrobSelector_liesOver {F : Type*} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) :
    (arithFrobSelector F w).1.1.LiesOver w.asIdeal := by
  exact (arithFrobSelector F w).2.2.1

/-- The Galois element selected by `arithFrobSelector F w` is an arithmetic Frobenius at the
selected prime ideal. -/
@[simp]
theorem arithFrobSelector_isArithFrobAt {F : Type*} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) :
    IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F)
      (arithFrobSelector F w).1.2 (arithFrobSelector F w).1.1 := by
  exact (arithFrobSelector F w).2.2.2

/-- Set of all arithmetic Frobenius elements in $\mathrm{Gal}(\overline{F} / F)$ attached to
primes of $\mathcal{O}_{\overline{F}}$ above finite places $w \notin S$. -/
abbrev arithFrobSet (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Set (Field.absoluteGaloisGroup F) :=
  { σ : Field.absoluteGaloisGroup F |
    ∃ w : HeightOneSpectrum (𝓞 F), w ∉ S ∧
      ∃ (Q : Ideal (𝓞 (AlgebraicClosure F))) (_ : Q.IsPrime) (_ : Q.LiesOver w.asIdeal),
        IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F) σ Q }

/-- **Profinite Chebotarev Density of Arithmetic Frobenius Elements**: for every number field $F$
and finite set $S$ of height-one primes of $\mathcal{O}_F$, `arithFrobSet F S` is dense in the
Krull topology on `Field.absoluteGaloisGroup F`. -/
theorem dense_arithFrobSet_compl {F : Type*} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite) :
    Dense (arithFrobSet F S) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨g₀, hg₀⟩
  have h1 : (g₀ * ·) ⁻¹' U ∈ nhds (1 : Field.absoluteGaloisGroup F) := by
    refine IsOpen.mem_nhds (hU.preimage (continuous_const.mul continuous_id)) ?_
    change g₀ * 1 ∈ U
    simpa using hg₀
  obtain ⟨L, hL_fin, hL_norm, hL_sub⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F) _).mp h1
  let _ : NumberField L :=
    { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F L }
  have _ : IsGalois F L := IsGalois.mk
  let g₀_alg : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := g₀
  let τ₀ : L ≃ₐ[F] L := g₀_alg.restrictNormal L
  obtain ⟨w, hw_frob, hw_not_S⟩ :=
    NumberField.Chebotarev.nonempty_frobeniusPrimeSet_sdiff_of_finite
      (K := F) (L := L) hS (ConjClasses.mk τ₀)
  obtain ⟨hur, _⟩ := NumberField.Chebotarev.mem_frobeniusPrimeSet_iff.mp hw_frob
  obtain ⟨⟨Q_L, hQL_prime, hQL_lies⟩, hτ₀_frob⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hw_frob
  obtain ⟨Q, hQ_prime, hQ_lies, σ_alg, hσ_frob, hσ_rest⟩ :=
    exists_lift_isArithFrobAt L w hur Q_L τ₀ hτ₀_frob
  let σ : Field.absoluteGaloisGroup F := σ_alg
  have hdiff : g₀⁻¹ * σ ∈ L.fixingSubgroup := fun y ↦ by
    let δ_alg : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := g₀_alg⁻¹ * σ_alg
    have hhom : AlgEquiv.restrictNormalHom L δ_alg = 1 := by
      rw [map_mul, map_inv]
      change τ₀⁻¹ * σ_alg.restrictNormal L = 1
      rw [hσ_rest, inv_mul_cancel]
    have h1y : δ_alg.restrictNormal L y = y := by
      change (AlgEquiv.restrictNormalHom L δ_alg) y = y
      rw [hhom]
      rfl
    exact (AlgEquiv.restrictNormal_commutes δ_alg L y).symm.trans (congrArg Subtype.val h1y)
  have hσU : σ ∈ U := by
    have hmem := hL_sub hdiff
    change g₀ * (g₀⁻¹ * σ) ∈ U at hmem
    simpa using hmem
  exact ⟨σ, hσU, w, hw_not_S, Q, hQ_prime, hQ_lies, hσ_frob⟩

/-- Only finitely many height-one primes of $\mathcal{O}_F$ divide a rational prime $\ell$. -/
theorem finite_places_above_natPrime (F : Type*) [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    { w : HeightOneSpectrum (𝓞 F) | (ℓ : 𝓞 F) ∈ w.asIdeal }.Finite := by
  let I : Ideal (𝓞 F) := Ideal.span {(ℓ : 𝓞 F)}
  have hI0 : I ≠ 0 := by
    rw [Submodule.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  exact (Ideal.finite_factors hI0).subset fun _ hw ↦
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hw))

end ProfiniteChebotarev

/-! ### 2. Weak Compatible Systems and Purely Representation-Theoretic Satake Assembly -/

section CompatibleSystemPackaging

/-- Index pair $(\ell, i_\ell)$ consisting of a rational prime $\ell$ and an embedding
$i_\ell : \overline{\mathbb{Q}} \to+* \overline{\mathbb{Q}}_\ell$. -/
structure PadicPrimeIndex where
  /-- Underlying rational prime $\ell$. -/
  prime : ℕ
  /-- Primality proof for `prime`. -/
  isPrime : prime.Prime
  /-- Embedding $i_\ell : \overline{\mathbb{Q}} \to+* \overline{\mathbb{Q}}_\ell$. -/
  embedding :
    let _ : Fact prime.Prime := ⟨isPrime⟩
    AlgebraicClosure ℚ →+* PadicAlgCl prime

/-- Canonical `Fact idx.prime.Prime` instance for `idx : PadicPrimeIndex`. -/
scoped instance instFactPrimePadicPrimeIndex (idx : PadicPrimeIndex) : Fact idx.prime.Prime :=
  ⟨idx.isPrime⟩

/-- Coefficient field $\overline{\mathbb{Q}}_\ell$ at `idx : PadicPrimeIndex`. -/
abbrev PadicPrimeIndex.CoeffField (idx : PadicPrimeIndex) : Type :=
  PadicAlgCl idx.prime

/-- Canonical $\overline{\mathbb{Q}}$-algebra structure on `idx.CoeffField`. -/
instance instAlgebraPadicPrimeIndexCoeffField (idx : PadicPrimeIndex) :
    Algebra (AlgebraicClosure ℚ) idx.CoeffField :=
  idx.embedding.toAlgebra

/-- Canonical `PadicPrimeIndex` attached to any prime $\ell$ via `IsAlgClosed.lift`. -/
def PadicPrimeIndex.ofPrime (ℓ : ℕ) (hℓ : ℓ.Prime) : PadicPrimeIndex where
  prime := ℓ
  isPrime := hℓ
  embedding :=
    let _ : Fact ℓ.Prime := ⟨hℓ⟩
    (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := PadicAlgCl ℓ)).toRingHom

/-- The underlying prime of `PadicPrimeIndex.ofPrime ℓ hℓ` is `ℓ`. -/
@[simp, grind =]
theorem PadicPrimeIndex.ofPrime_prime (ℓ : ℕ) (hℓ : ℓ.Prime) :
    (PadicPrimeIndex.ofPrime ℓ hℓ).prime = ℓ := by
  rfl

/-- Exceptional place set $\{w \mid w \in S_0 \text{ or } \ell \in \mathfrak{p}_w\}$ at an index
`idx : PadicPrimeIndex`. -/
abbrev badPlaceSet {F : Type*} [Field F]
    (S₀ : Finset (HeightOneSpectrum (𝓞 F))) (idx : PadicPrimeIndex) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  { w | w ∈ S₀ ∨ (idx.prime : 𝓞 F) ∈ w.asIdeal }

/-- Every height-one prime $w$ of $\mathcal{O}_F$ excludes at least one of $2$ or $3$. -/
theorem exists_prime_two_or_three_not_mem {F : Type*} [Field F]
    (w : HeightOneSpectrum (𝓞 F)) :
    ∃ ℓ₀ : ℕ, (ℓ₀ = 2 ∨ ℓ₀ = 3) ∧ ℓ₀.Prime ∧ (ℓ₀ : 𝓞 F) ∉ w.asIdeal := by
  by_cases h2 : (2 : 𝓞 F) ∈ w.asIdeal
  · refine ⟨3, Or.inr rfl, Nat.prime_three, fun h3 ↦ ?_⟩
    have h1 : (1 : 𝓞 F) ∈ w.asIdeal := by
      have hsub : (3 : 𝓞 F) - (2 : 𝓞 F) = 1 := by norm_num
      exact hsub ▸ w.asIdeal.sub_mem h3 h2
    exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal h1 isUnit_one)
  · exact ⟨2, Or.inl rfl, Nat.prime_two, h2⟩

/-- For every place $w \notin S_0$, there exists an index `idx₀ : PadicPrimeIndex` with
`w ∉ badPlaceSet S₀ idx₀`. -/
theorem exists_padicPrimeIndex_not_mem_badPlaceSet {F : Type*} [Field F]
    {S₀ : Finset (HeightOneSpectrum (𝓞 F))} {w : HeightOneSpectrum (𝓞 F)} (hw : w ∉ S₀) :
    ∃ idx₀ : PadicPrimeIndex, w ∉ badPlaceSet S₀ idx₀ := by
  obtain ⟨ℓ₀, _, hℓ₀, hnot_mem⟩ := exists_prime_two_or_three_not_mem w
  exact ⟨PadicPrimeIndex.ofPrime ℓ₀ hℓ₀, fun h ↦ h.elim hw hnot_mem⟩

/-- **Choice-Free Weakly Compatible System of Number-Field Galois Representations over
$\overline{\mathbb{Q}}$**: a family
$\rho_{\mathrm{sys}} : \forall \mathrm{idx},\, \mathrm{Gal}(\overline{F} / F) \to
\mathrm{GL}_n(\overline{\mathbb{Q}}_{\ell_{\mathrm{idx}}})$ is weakly compatible outside a finite
place set $S_0$ if at every place $w \notin S_0$ there exists $Q_w \in \overline{\mathbb{Q}}[X]$
such that for every index `idx` with $\ell_{\mathrm{idx}} \notin \mathfrak{p}_w$ and every prime
$Q \mid w$ of $\mathcal{O}_{\overline{F}}$, inertia at $Q$ acts trivially and every arithmetic
Frobenius $\sigma$ at $Q$ has reversed characteristic polynomial `Qw.map idx.embedding`. -/
abbrev IsWeaklyCompatibleSystem {F : Type*} [Field F] {n : ℕ}
    (S₀ : Finset (HeightOneSpectrum (𝓞 F)))
    (ρ_sys : ∀ idx : PadicPrimeIndex,
      Field.absoluteGaloisGroup F →* GL (Fin n) idx.CoeffField) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 F), w ∉ S₀ →
    ∃ Qw : (AlgebraicClosure ℚ)[X],
      ∀ idx : PadicPrimeIndex, (idx.prime : 𝓞 F) ∉ w.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure F))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
          Q.inertia (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ≤ (ρ_sys idx).ker ∧
          ∀ σ : Field.absoluteGaloisGroup F,
            IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F) σ Q →
            (glRepresentation (ρ_sys idx) σ).projectiveCharpolyRev = Qw.map idx.embedding

/-- Definitional unfolding of `PaperLib.GaloisRep.IsWeaklyCompatibleSystem`. -/
theorem isWeaklyCompatibleSystem_def {F : Type*} [Field F] {n : ℕ}
    (S₀ : Finset (HeightOneSpectrum (𝓞 F)))
    (ρ_sys : ∀ idx : PadicPrimeIndex,
      Field.absoluteGaloisGroup F →* GL (Fin n) idx.CoeffField) :
    IsWeaklyCompatibleSystem S₀ ρ_sys ↔
      ∀ w : HeightOneSpectrum (𝓞 F), w ∉ S₀ →
        ∃ Qw : (AlgebraicClosure ℚ)[X],
          ∀ idx : PadicPrimeIndex, (idx.prime : 𝓞 F) ∉ w.asIdeal →
            ∀ (Q : Ideal (𝓞 (AlgebraicClosure F))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
              Q.inertia (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ≤ (ρ_sys idx).ker ∧
              ∀ σ : Field.absoluteGaloisGroup F,
                IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F) σ Q →
                (glRepresentation (ρ_sys idx) σ).projectiveCharpolyRev =
                  Qw.map idx.embedding :=
  Iff.rfl

/-- Bridge from `PaperLib.GaloisRep.IsWeaklyCompatibleSystem` to Serre's
`Representation.IsWeaklyCompatibleSystem` for any arithmetic Frobenius selector `frobOf` (such as
`arithFrobSelector F`). -/
theorem IsWeaklyCompatibleSystem.toRepresentationIsWeaklyCompatibleSystem
    {F : Type*} [Field F] {n : ℕ}
    {S₀ : Finset (HeightOneSpectrum (𝓞 F))}
    {ρ_sys : ∀ idx : PadicPrimeIndex,
      Field.absoluteGaloisGroup F →* GL (Fin n) idx.CoeffField}
    (hcompat : IsWeaklyCompatibleSystem S₀ ρ_sys)
    (frobOf : ∀ w : HeightOneSpectrum (𝓞 F),
      { p : Ideal (𝓞 (AlgebraicClosure F)) × Field.absoluteGaloisGroup F //
        p.1.IsPrime ∧ p.1.LiesOver w.asIdeal ∧
        IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F) p.2 p.1 }) :
    Representation.IsWeaklyCompatibleSystem (AlgebraicClosure ℚ)
      (fun w ↦ ConjClasses.mk (frobOf w).1.2)
      (badPlaceSet S₀)
      (fun idx ↦ glRepresentation (ρ_sys idx)) := by
  rw [Representation.isWeaklyCompatibleSystem_def]
  intro w
  by_cases hw : w ∈ S₀
  · exact ⟨1, fun _ hp ↦ absurd (Or.inl hw) hp⟩
  · obtain ⟨Qw, hQw⟩ := hcompat w hw
    refine ⟨Qw, fun idx hp ↦ ?_⟩
    have hnot_mem : (idx.prime : 𝓞 F) ∉ w.asIdeal := fun hm ↦ hp (Or.inr hm)
    obtain ⟨hQprime, hQlies, hQfrob⟩ := (frobOf w).2
    have _ : (frobOf w).1.1.IsPrime := hQprime
    have _ : (frobOf w).1.1.LiesOver w.asIdeal := hQlies
    rw [Representation.conjEulerPoly_mk]
    exact ((hQw idx hnot_mem (frobOf w).1.1).2 (frobOf w).1.2 hQfrob).symm

/-- Uniqueness of the rational Frobenius polynomial $Q_w \in \overline{\mathbb{Q}}[X]$ at every
good place $w \notin S_0$ of a weakly compatible Galois system. -/
theorem IsWeaklyCompatibleSystem.existsUnique_frobPoly
    {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {S₀ : Finset (HeightOneSpectrum (𝓞 F))}
    {ρ_sys : ∀ idx : PadicPrimeIndex,
      Field.absoluteGaloisGroup F →* GL (Fin n) idx.CoeffField}
    (hcompat : IsWeaklyCompatibleSystem S₀ ρ_sys)
    {w : HeightOneSpectrum (𝓞 F)} (hw : w ∉ S₀) :
    ∃! Qw : (AlgebraicClosure ℚ)[X],
      ∀ idx : PadicPrimeIndex, (idx.prime : 𝓞 F) ∉ w.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure F))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
          ∀ σ : Field.absoluteGaloisGroup F,
            IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F) σ Q →
            (glRepresentation (ρ_sys idx) σ).projectiveCharpolyRev = Qw.map idx.embedding := by
  obtain ⟨Qw, hQw⟩ := hcompat w hw
  obtain ⟨idx₀, hidx₀⟩ := exists_padicPrimeIndex_not_mem_badPlaceSet hw
  have hnot_mem₀ : (idx₀.prime : 𝓞 F) ∉ w.asIdeal := fun hm ↦ hidx₀ (Or.inr hm)
  obtain ⟨Q₀, _, _, σ₀, hσ₀⟩ := exists_prime_and_isArithFrobAt_algebraicClosure w
  refine ⟨Qw, fun idx hmem Q _ _ σ hσ ↦ (hQw idx hmem Q).2 σ hσ, fun Qw' hQw' ↦ ?_⟩
  apply Polynomial.map_injective idx₀.embedding idx₀.embedding.injective
  rw [← hQw' idx₀ hnot_mem₀ Q₀ σ₀ hσ₀, (hQw idx₀ hnot_mem₀ Q₀).2 σ₀ hσ₀]

/-- Uniqueness of the rational Frobenius trace $q_w \in \overline{\mathbb{Q}}$ at every good place
$w \notin S_0$ of a weakly compatible Galois system. -/
theorem IsWeaklyCompatibleSystem.existsUnique_frobTrace
    {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {S₀ : Finset (HeightOneSpectrum (𝓞 F))}
    {ρ_sys : ∀ idx : PadicPrimeIndex,
      Field.absoluteGaloisGroup F →* GL (Fin n) idx.CoeffField}
    (hcompat : IsWeaklyCompatibleSystem S₀ ρ_sys)
    {w : HeightOneSpectrum (𝓞 F)} (hw : w ∉ S₀) :
    ∃! qw : AlgebraicClosure ℚ,
      ∀ idx : PadicPrimeIndex, (idx.prime : 𝓞 F) ∉ w.asIdeal →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure F))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
          ∀ σ : Field.absoluteGaloisGroup F,
            IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F) σ Q →
            Matrix.trace (ρ_sys idx σ : Matrix (Fin n) (Fin n) idx.CoeffField) =
              idx.embedding qw := by
  obtain ⟨Qw, hQw⟩ := hcompat w hw
  obtain ⟨idx₀, hidx₀⟩ := exists_padicPrimeIndex_not_mem_badPlaceSet hw
  have hnot_mem₀ : (idx₀.prime : 𝓞 F) ∉ w.asIdeal := fun hm ↦ hidx₀ (Or.inr hm)
  obtain ⟨Q₀, _, _, σ₀, hσ₀⟩ := exists_prime_and_isArithFrobAt_algebraicClosure w
  refine ⟨-Qw.coeff 1, fun idx hmem Q _ _ σ hσ ↦ ?_, fun qw' hqw' ↦ ?_⟩
  · have hpoly := (hQw idx hmem Q).2 σ hσ
    rw [projectiveCharpolyRev_glRepresentation] at hpoly
    rw [trace_eq_neg_coeff_one_charpolyRev, hpoly, Polynomial.coeff_map, map_neg]
  · apply idx₀.embedding.injective
    rw [← hqw' idx₀ hnot_mem₀ Q₀ σ₀ hσ₀, trace_eq_neg_coeff_one_charpolyRev,
      ← projectiveCharpolyRev_glRepresentation, (hQw idx₀ hnot_mem₀ Q₀).2 σ₀ hσ₀,
      Polynomial.coeff_map, map_neg]

/-- Normalized Satake parameter tuple $k \mapsto N(w)^{(n - 1)/2} \alpha_{w, k} \in \mathbb{C}$
for polarized regular algebraic Galois representations. -/
abbrev normalizedSatakeTuple {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    (w : HeightOneSpectrum (𝓞 F)) : Fin n → ℂ :=
  fun k ↦ ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α w k : ℂ)

/-- Purely Galois-theoretic unramified Satake Frobenius compatibility outside $S_0$ for
$\rho : \mathrm{Gal}(\overline{F} / F) \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ relative to
$(i_\infty, i_\ell, \beta)$. -/
abbrev HasUnramifiedSatakeFrobenius {F : Type*} [Field F]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S₀ : Finset (HeightOneSpectrum (𝓞 F)))
    (β : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (ρ : Field.absoluteGaloisGroup F →* GL (Fin n) (PadicAlgCl ℓ)) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 F), w ∉ S₀ → (ℓ : 𝓞 F) ∉ w.asIdeal →
    ∃ Qw : (AlgebraicClosure ℚ)[X],
      Qw.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly (β w) ∧
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure F))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
        Q.inertia (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ≤ ρ.ker ∧
        ∀ σ : Field.absoluteGaloisGroup F,
          IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F) σ Q →
          (glRepresentation ρ σ).projectiveCharpolyRev = Qw.map i_ℓ

/-- Polarized Satake Frobenius compatibility outside $S_0$ with normalized weight-$n$ twist
`normalizedSatakeTuple α`. -/
abbrev HasPolarizedSatakeFrobenius {F : Type*} [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S₀ : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    (ρ : Field.absoluteGaloisGroup F →* GL (Fin n) (PadicAlgCl ℓ)) : Prop :=
  HasUnramifiedSatakeFrobenius ℓ i_inf i_ℓ S₀ (normalizedSatakeTuple α) ρ

/-- **Purely Representation-Theoretic Weak Compatible System Assembly**: any family `ρ_sys`
satisfying `HasUnramifiedSatakeFrobenius` for a common finite bad-place set `S₀` and complex tuple
system `β` forms both a choice-free `PaperLib.GaloisRep.IsWeaklyCompatibleSystem` and a Serre
`Representation.IsWeaklyCompatibleSystem`, with canonical Frobenius polynomial
`satakeRationalPoly i_inf (β w)` and trace `satakeRationalTrace i_inf (β w)`. -/
theorem isWeaklyCompatibleSystem_of_unramifiedSatakeFrobenius
    {F : Type*} [Field F] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (S₀ : Finset (HeightOneSpectrum (𝓞 F)))
    (β : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    {ρ_sys : ∀ idx : PadicPrimeIndex,
      Field.absoluteGaloisGroup F →* GL (Fin n) idx.CoeffField}
    (hsys : ∀ idx : PadicPrimeIndex,
      HasUnramifiedSatakeFrobenius idx.prime i_inf idx.embedding S₀ β (ρ_sys idx)) :
    IsWeaklyCompatibleSystem S₀ ρ_sys ∧
      (∀ frobOf : (∀ w : HeightOneSpectrum (𝓞 F),
          { p : Ideal (𝓞 (AlgebraicClosure F)) × Field.absoluteGaloisGroup F //
            p.1.IsPrime ∧ p.1.LiesOver w.asIdeal ∧
            IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F) p.2 p.1 }),
        Representation.IsWeaklyCompatibleSystem (AlgebraicClosure ℚ)
          (fun w ↦ ConjClasses.mk (frobOf w).1.2)
          (badPlaceSet S₀)
          (fun idx ↦ glRepresentation (ρ_sys idx))) ∧
      ∀ (w : HeightOneSpectrum (𝓞 F)), w ∉ S₀ →
        ∀ (idx : PadicPrimeIndex), (idx.prime : 𝓞 F) ∉ w.asIdeal →
          ∀ (Q : Ideal (𝓞 (AlgebraicClosure F))) [Q.IsPrime] [Q.LiesOver w.asIdeal]
            (σ : Field.absoluteGaloisGroup F),
            IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F) σ Q →
            Matrix.trace (ρ_sys idx σ : Matrix (Fin n) (Fin n) idx.CoeffField) =
              idx.embedding (satakeRationalTrace i_inf (β w)) := by
  have hcompat : IsWeaklyCompatibleSystem S₀ ρ_sys := fun w hw ↦ by
    refine ⟨satakeRationalPoly i_inf (β w), fun idx hnot_mem Q _ _ ↦ ?_⟩
    obtain ⟨Qw, hQw_inf, hQw_frob⟩ := hsys idx w hw hnot_mem
    have hQ_eq : Qw = satakeRationalPoly i_inf (β w) := satakeRationalPoly_eq_of_map_eq hQw_inf
    exact hQ_eq ▸ hQw_frob Q
  refine ⟨hcompat, fun frobOf ↦ hcompat.toRepresentationIsWeaklyCompatibleSystem frobOf, ?_⟩
  intro w hw idx hnot_mem Q _ _ σ hσ
  obtain ⟨Qw, hQw_inf, hQw_frob⟩ := hsys idx w hw hnot_mem
  exact arithFrob_trace_eq_map_satakeRationalTrace idx.prime i_inf idx.embedding hQw_inf
    (ρ_sys idx) Q σ hσ ((hQw_frob Q).2 σ hσ)

/-- **Polarized Satake Specialization of Weak Compatible System Assembly**: any family `ρ_sys`
satisfying `HasPolarizedSatakeFrobenius` for `(i_inf, S₀, α)` forms a weakly compatible system
without any automorphic hypothesis. -/
theorem isWeaklyCompatibleSystem_of_polarizedSatakeFrobenius
    {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (S₀ : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    {ρ_sys : ∀ idx : PadicPrimeIndex,
      Field.absoluteGaloisGroup F →* GL (Fin n) idx.CoeffField}
    (hsys : ∀ idx : PadicPrimeIndex,
      HasPolarizedSatakeFrobenius idx.prime i_inf idx.embedding S₀ α (ρ_sys idx)) :
    IsWeaklyCompatibleSystem S₀ ρ_sys ∧
      Representation.IsWeaklyCompatibleSystem (AlgebraicClosure ℚ)
        (fun w ↦ ConjClasses.mk (arithFrobSelector F w).1.2)
        (badPlaceSet S₀)
        (fun idx ↦ glRepresentation (ρ_sys idx)) := by
  have hall := isWeaklyCompatibleSystem_of_unramifiedSatakeFrobenius i_inf S₀
    (normalizedSatakeTuple α) hsys
  exact ⟨hall.1, hall.2.1 (arithFrobSelector F)⟩

end CompatibleSystemPackaging

/-! ### 3. Brauer–Nesbitt Semisimplification and $\mathrm{GL}_n$ Conjugacy Uniqueness -/

section BrauerNesbittUniqueness

/-- Entrywise continuity of $\rho : G \to \mathrm{GL}_n(k)$ implies continuity of
$g \mapsto \mathrm{tr}(\rho(g))$. -/
theorem continuous_matrixTrace_of_continuous {G k : Type*} [TopologicalSpace G] [Group G]
    [CommRing k] [TopologicalSpace k] [ContinuousAdd k] {n : ℕ}
    {ρ : G →* GL (Fin n) k}
    (hcont : Continuous (fun g : G ↦ (ρ g : Matrix (Fin n) (Fin n) k))) :
    Continuous (fun g : G ↦ Matrix.trace (ρ g : Matrix (Fin n) (Fin n) k)) := by
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun g : G ↦ ∑ i ∈ s, (ρ g : Matrix (Fin n) (Fin n) k) i i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact continuous_const
    | insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      exact (((continuous_apply a).comp (continuous_apply a)).comp hcont).add ih
  exact hsum Finset.univ

/-- Equivalence of `glRepresentation ρ₁` and `glRepresentation ρ₂` is equivalent to matrix
conjugacy in $\mathrm{GL}_n(k)$. -/
theorem nonempty_equiv_glRepresentation_iff_exists_conj_gl {G k : Type*} [Group G]
    [CommRing k] {n : ℕ} (ρ₁ ρ₂ : G →* GL (Fin n) k) :
    Nonempty ((glRepresentation ρ₁).Equiv (glRepresentation ρ₂)) ↔
      ∃ P : GL (Fin n) k, ∀ g : G, P * ρ₁ g * P⁻¹ = ρ₂ g := by
  let b := Pi.basisFun k (Fin n)
  refine ⟨?_, ?_⟩
  · rintro ⟨e⟩
    let M : Matrix (Fin n) (Fin n) k := LinearMap.toMatrix b b e.toLinearEquiv.toLinearMap
    let Minv : Matrix (Fin n) (Fin n) k := LinearMap.toMatrix b b e.toLinearEquiv.symm.toLinearMap
    have hcomp1 : e.toLinearEquiv.toLinearMap.comp e.toLinearEquiv.symm.toLinearMap =
        LinearMap.id := LinearMap.ext fun x ↦ e.toLinearEquiv.apply_symm_apply x
    have hcomp2 : e.toLinearEquiv.symm.toLinearMap.comp e.toLinearEquiv.toLinearMap =
        LinearMap.id := LinearMap.ext fun x ↦ e.toLinearEquiv.symm_apply_apply x
    have hMMinv : M * Minv = 1 := by
      rw [← LinearMap.toMatrix_comp b b b, hcomp1, LinearMap.toMatrix_id]
    have hMinvM : Minv * M = 1 := by
      rw [← LinearMap.toMatrix_comp b b b, hcomp2, LinearMap.toMatrix_id]
    let P : GL (Fin n) k := ⟨M, Minv, hMMinv, hMinvM⟩
    refine ⟨P, fun g ↦ ?_⟩
    have hint : e.toLinearEquiv.toLinearMap.comp (glRepresentation ρ₁ g) =
        (glRepresentation ρ₂ g).comp e.toLinearEquiv.toLinearMap :=
      LinearMap.ext (e.toIntertwiningMap.isIntertwining _ _ g)
    have hmat := congrArg (LinearMap.toMatrix b b) hint
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b,
      toMatrix_glRepresentation, toMatrix_glRepresentation] at hmat
    have hmul : P * ρ₁ g = ρ₂ g * P := Units.ext hmat
    rw [hmul, mul_inv_cancel_right]
  · rintro ⟨P, hP⟩
    let eLin : (Fin n → k) ≃ₗ[k] (Fin n → k) :=
      LinearEquiv.ofLinearMap (Matrix.toLin' (P : Matrix (Fin n) (Fin n) k))
        (Matrix.toLin' ((P⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))
        (LinearMap.ext fun v ↦ by
          rw [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
            Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.one_mulVec, LinearMap.id_apply])
        (LinearMap.ext fun v ↦ by
          rw [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
            Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mulVec, LinearMap.id_apply])
    have heLin : ∀ w : Fin n → k,
        eLin.toLinearMap w = (P : Matrix (Fin n) (Fin n) k).mulVec w := fun _ ↦ rfl
    refine ⟨Representation.Equiv.mk eLin fun g ↦ LinearMap.ext fun v ↦ ?_⟩
    have hmul : P * ρ₁ g = ρ₂ g * P := by rw [← hP g, inv_mul_cancel_right]
    have hval : (P : Matrix (Fin n) (Fin n) k) * (ρ₁ g : Matrix (Fin n) (Fin n) k) =
        (ρ₂ g : Matrix (Fin n) (Fin n) k) * (P : Matrix (Fin n) (Fin n) k) := by
      rw [← Units.val_mul, ← Units.val_mul, hmul]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, heLin, heLin, glRepresentation_apply,
      glRepresentation_apply, Matrix.mulVec_mulVec, hval, Matrix.mulVec_mulVec]

/-- Predicate asserting that `ρ_ss` is a semisimplification (semisimple character-equivalent model)
of `ρ` over a field `k`. -/
abbrev IsSemisimplificationOf {k G V W : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (ρ_ss : Representation k G W) : Prop :=
  ρ_ss.IsSemisimpleRepresentation ∧ ρ_ss.character = ρ.character

/-- Every semisimple representation is a semisimplification of itself. -/
theorem isSemisimplificationOf_self {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    [hss : ρ.IsSemisimpleRepresentation] :
    IsSemisimplificationOf ρ ρ :=
  ⟨hss, rfl⟩

/-- **Global Trace Equality from Shared Satake Parameters**: if two continuous representations
$\rho_1, \rho_2 : \mathrm{Gal}(\overline{F} / F) \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$
match the same $(i_\infty, \beta)$ Satake system outside finite place sets $S_1$ and $S_2$, then
$\mathrm{tr}(\rho_1(\sigma)) = \mathrm{tr}(\rho_2(\sigma))$ for *every*
$\sigma \in \mathrm{Gal}(\overline{F} / F)$ (including ramified places and places dividing $\ell$).
-/
theorem trace_eq_everywhere_of_unramifiedSatakeFrobenius
    {F : Type*} [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F)))
    (β : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup F →* GL (Fin n) (PadicAlgCl ℓ)}
    (hcont₁ : Continuous (fun σ : Field.absoluteGaloisGroup F ↦
      (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hcont₂ : Continuous (fun σ : Field.absoluteGaloisGroup F ↦
      (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hsat₁ : HasUnramifiedSatakeFrobenius ℓ i_inf i_ℓ S₁ β ρ₁)
    (hsat₂ : HasUnramifiedSatakeFrobenius ℓ i_inf i_ℓ S₂ β ρ₂) :
    ∀ σ : Field.absoluteGaloisGroup F,
      Matrix.trace (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        Matrix.trace (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := by
  let Sbad : Set (HeightOneSpectrum (𝓞 F)) :=
    (S₁ : Set (HeightOneSpectrum (𝓞 F))) ∪ (S₂ : Set (HeightOneSpectrum (𝓞 F))) ∪
      { w | (ℓ : 𝓞 F) ∈ w.asIdeal }
  have hSbad_fin : Sbad.Finite :=
    (S₁.finite_toSet.union S₂.finite_toSet).union (finite_places_above_natPrime F ℓ)
  have hD : Dense (arithFrobSet F Sbad) := dense_arithFrobSet_compl hSbad_fin
  have heq_on : Set.EqOn
      (fun σ : Field.absoluteGaloisGroup F ↦
        Matrix.trace (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
      (fun σ : Field.absoluteGaloisGroup F ↦
        Matrix.trace (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
      (arithFrobSet F Sbad) := by
    rintro σ ⟨w, hw_not_bad, Q, _, _, hσ_frob⟩
    have hw₁ : w ∉ S₁ := fun h ↦ hw_not_bad (Or.inl (Or.inl h))
    have hw₂ : w ∉ S₂ := fun h ↦ hw_not_bad (Or.inl (Or.inr h))
    have hwℓ : (ℓ : 𝓞 F) ∉ w.asIdeal := fun h ↦ hw_not_bad (Or.inr h)
    obtain ⟨Qw₁, hQw₁_inf, hQw₁_frob⟩ := hsat₁ w hw₁ hwℓ
    obtain ⟨Qw₂, hQw₂_inf, hQw₂_frob⟩ := hsat₂ w hw₂ hwℓ
    have htr₁ := arithFrob_trace_eq_map_satakeRationalTrace ℓ i_inf i_ℓ hQw₁_inf
      ρ₁ Q σ hσ_frob ((hQw₁_frob Q).2 σ hσ_frob)
    have htr₂ := arithFrob_trace_eq_map_satakeRationalTrace ℓ i_inf i_ℓ hQw₂_inf
      ρ₂ Q σ hσ_frob ((hQw₂_frob Q).2 σ hσ_frob)
    exact htr₁.trans htr₂.symm
  exact congrFun (Continuous.ext_on hD (continuous_matrixTrace_of_continuous hcont₁)
    (continuous_matrixTrace_of_continuous hcont₂) heq_on)

/-- **Brauer–Nesbitt Semisimplification Uniqueness from Shared Satake Parameters**: if two
continuous representations $\rho_1, \rho_2 : \mathrm{Gal}(\overline{F} / F) \to
\mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ share an $(i_\infty, \beta)$ Satake system outside
finite sets $S_1, S_2$, then any finite-dimensional semisimplifications `ρ₁_ss` of
`glRepresentation ρ₁` and `ρ₂_ss` of `glRepresentation ρ₂` over `PadicAlgCl ℓ` are
$\mathrm{Gal}(\overline{F} / F)$-equivariantly isomorphic. -/
theorem semisimplification_equiv_of_unramifiedSatakeFrobenius
    {F : Type*} [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F)))
    (β : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup F →* GL (Fin n) (PadicAlgCl ℓ)}
    (hcont₁ : Continuous (fun σ : Field.absoluteGaloisGroup F ↦
      (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hcont₂ : Continuous (fun σ : Field.absoluteGaloisGroup F ↦
      (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hsat₁ : HasUnramifiedSatakeFrobenius ℓ i_inf i_ℓ S₁ β ρ₁)
    (hsat₂ : HasUnramifiedSatakeFrobenius ℓ i_inf i_ℓ S₂ β ρ₂)
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module (PadicAlgCl ℓ) W₁]
    [FiniteDimensional (PadicAlgCl ℓ) W₁]
    [AddCommGroup W₂] [Module (PadicAlgCl ℓ) W₂]
    [FiniteDimensional (PadicAlgCl ℓ) W₂]
    {ρ₁_ss : Representation (PadicAlgCl ℓ) (Field.absoluteGaloisGroup F) W₁}
    {ρ₂_ss : Representation (PadicAlgCl ℓ) (Field.absoluteGaloisGroup F) W₂}
    (hss₁ : IsSemisimplificationOf (glRepresentation ρ₁) ρ₁_ss)
    (hss₂ : IsSemisimplificationOf (glRepresentation ρ₂) ρ₂_ss) :
    Nonempty (ρ₁_ss.Equiv ρ₂_ss) := by
  have _ : ρ₁_ss.IsSemisimpleRepresentation := hss₁.1
  have _ : ρ₂_ss.IsSemisimpleRepresentation := hss₂.1
  have htr := trace_eq_everywhere_of_unramifiedSatakeFrobenius ℓ i_inf i_ℓ S₁ S₂ β
    hcont₁ hcont₂ hsat₁ hsat₂
  have hchar : (glRepresentation ρ₁).character = (glRepresentation ρ₂).character := by
    ext σ
    rw [character_glRepresentation, character_glRepresentation, htr σ]
  exact Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation ρ₁_ss ρ₂_ss
    (hss₁.2.trans (hchar.trans hss₂.2.symm))

/-- **Polarized Specialization of Brauer–Nesbitt Semisimplification Uniqueness**. -/
theorem semisimplification_equiv_of_polarizedSatakeFrobenius
    {F : Type*} [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup F →* GL (Fin n) (PadicAlgCl ℓ)}
    (hcont₁ : Continuous (fun σ : Field.absoluteGaloisGroup F ↦
      (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hcont₂ : Continuous (fun σ : Field.absoluteGaloisGroup F ↦
      (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hsat₁ : HasPolarizedSatakeFrobenius ℓ i_inf i_ℓ S₁ α ρ₁)
    (hsat₂ : HasPolarizedSatakeFrobenius ℓ i_inf i_ℓ S₂ α ρ₂)
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module (PadicAlgCl ℓ) W₁]
    [FiniteDimensional (PadicAlgCl ℓ) W₁]
    [AddCommGroup W₂] [Module (PadicAlgCl ℓ) W₂]
    [FiniteDimensional (PadicAlgCl ℓ) W₂]
    {ρ₁_ss : Representation (PadicAlgCl ℓ) (Field.absoluteGaloisGroup F) W₁}
    {ρ₂_ss : Representation (PadicAlgCl ℓ) (Field.absoluteGaloisGroup F) W₂}
    (hss₁ : IsSemisimplificationOf (glRepresentation ρ₁) ρ₁_ss)
    (hss₂ : IsSemisimplificationOf (glRepresentation ρ₂) ρ₂_ss) :
    Nonempty (ρ₁_ss.Equiv ρ₂_ss) :=
  semisimplification_equiv_of_unramifiedSatakeFrobenius ℓ i_inf i_ℓ S₁ S₂
    (normalizedSatakeTuple α) hcont₁ hcont₂ hsat₁ hsat₂ hss₁ hss₂

/-- **$\mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ Conjugacy Uniqueness for Semisimple Compatible
Galois Representations**: any two continuous semisimple representations
$\rho_1, \rho_2 : \mathrm{Gal}(\overline{F} / F) \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$
matching $(i_\infty, \beta)$ outside finite place sets $S_1, S_2$ are conjugate in
$\mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ and have identical characteristic and reversed
characteristic polynomials at *every* $\sigma \in \mathrm{Gal}(\overline{F} / F)$. -/
theorem exists_conj_gl_of_semisimple_unramifiedSatakeFrobenius
    {F : Type*} [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F)))
    (β : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup F →* GL (Fin n) (PadicAlgCl ℓ)}
    (hcont₁ : Continuous (fun σ : Field.absoluteGaloisGroup F ↦
      (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hcont₂ : Continuous (fun σ : Field.absoluteGaloisGroup F ↦
      (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hsemi₁ : (glRepresentation ρ₁).IsSemisimpleRepresentation)
    (hsemi₂ : (glRepresentation ρ₂).IsSemisimpleRepresentation)
    (hsat₁ : HasUnramifiedSatakeFrobenius ℓ i_inf i_ℓ S₁ β ρ₁)
    (hsat₂ : HasUnramifiedSatakeFrobenius ℓ i_inf i_ℓ S₂ β ρ₂) :
    (∃ P : GL (Fin n) (PadicAlgCl ℓ),
      ∀ σ : Field.absoluteGaloisGroup F, P * ρ₁ σ * P⁻¹ = ρ₂ σ) ∧
    ∀ σ : Field.absoluteGaloisGroup F,
      (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpoly =
        (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpoly ∧
      (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpolyRev =
        (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpolyRev := by
  have _ := hsemi₁
  have _ := hsemi₂
  have hequiv : Nonempty ((glRepresentation ρ₁).Equiv (glRepresentation ρ₂)) :=
    semisimplification_equiv_of_unramifiedSatakeFrobenius ℓ i_inf i_ℓ S₁ S₂ β
      hcont₁ hcont₂ hsat₁ hsat₂ (isSemisimplificationOf_self _) (isSemisimplificationOf_self _)
  refine ⟨(nonempty_equiv_glRepresentation_iff_exists_conj_gl ρ₁ ρ₂).mp hequiv, fun σ ↦ ?_⟩
  obtain ⟨e⟩ := hequiv
  have hcp : (glRepresentation ρ₁ σ).charpoly = (glRepresentation ρ₂ σ).charpoly := by
    have hconj := Representation.conjCharpoly_congr e (ConjClasses.mk σ)
    rwa [Representation.conjCharpoly_mk, Representation.conjCharpoly_mk] at hconj
  rw [charpoly_glRepresentation, charpoly_glRepresentation] at hcp
  refine ⟨hcp, ?_⟩
  rw [← projectiveCharpolyRev_glRepresentation, ← projectiveCharpolyRev_glRepresentation,
    LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
    LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
    charpoly_glRepresentation, charpoly_glRepresentation, hcp]

/-- **Polarized Specialization of $\mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ Conjugacy
Uniqueness**: any two continuous semisimple Galois representations sharing $(i_\infty, \alpha)$
outside finite sets $S_1, S_2$ are $\mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$-conjugate. -/
theorem exists_conj_gl_of_semisimple_polarizedSatakeFrobenius
    {F : Type*} [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S₁ S₂ : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup F →* GL (Fin n) (PadicAlgCl ℓ)}
    (hcont₁ : Continuous (fun σ : Field.absoluteGaloisGroup F ↦
      (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hcont₂ : Continuous (fun σ : Field.absoluteGaloisGroup F ↦
      (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hsemi₁ : (glRepresentation ρ₁).IsSemisimpleRepresentation)
    (hsemi₂ : (glRepresentation ρ₂).IsSemisimpleRepresentation)
    (hsat₁ : HasPolarizedSatakeFrobenius ℓ i_inf i_ℓ S₁ α ρ₁)
    (hsat₂ : HasPolarizedSatakeFrobenius ℓ i_inf i_ℓ S₂ α ρ₂) :
    ∃ P : GL (Fin n) (PadicAlgCl ℓ),
      ∀ σ : Field.absoluteGaloisGroup F, P * ρ₁ σ * P⁻¹ = ρ₂ σ :=
  (exists_conj_gl_of_semisimple_unramifiedSatakeFrobenius ℓ i_inf i_ℓ S₁ S₂
    (normalizedSatakeTuple α) hcont₁ hcont₂ hsemi₁ hsemi₂ hsat₁ hsat₂).1

end BrauerNesbittUniqueness

/-! ### 4. Standard-Axiom Base-Case and Semisimplification Sharpness Witnesses -/

section Witnesses

/-- **Rank-One Compatible-System Non-Vacuity Witness**: over every number field $F$, the trivial
rank-one family `fun _ ↦ 1` satisfies `HasPolarizedSatakeFrobenius` for $S_0 = \emptyset$ and
$\alpha = 1$, hence forms both a `PaperLib.GaloisRep.IsWeaklyCompatibleSystem` and a
`Representation.IsWeaklyCompatibleSystem`. -/
theorem isWeaklyCompatibleSystem_trivial_one {F : Type*} [Field F] [NumberField F]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) :
    (∀ idx : PadicPrimeIndex,
      HasPolarizedSatakeFrobenius idx.prime i_inf idx.embedding ∅ (fun _ _ ↦ (1 : ℂˣ))
        (1 : Field.absoluteGaloisGroup F →* GL (Fin 1) idx.CoeffField)) ∧
    IsWeaklyCompatibleSystem ∅
      (fun idx : PadicPrimeIndex ↦
        (1 : Field.absoluteGaloisGroup F →* GL (Fin 1) idx.CoeffField)) := by
  have hsat : ∀ idx : PadicPrimeIndex,
      HasPolarizedSatakeFrobenius idx.prime i_inf idx.embedding ∅ (fun _ _ ↦ (1 : ℂˣ))
        (1 : Field.absoluteGaloisGroup F →* GL (Fin 1) idx.CoeffField) := by
    intro idx w _ _
    refine ⟨1 - X, ?_, fun Q _ _ ↦ ⟨fun _ _ ↦ rfl, fun σ _ ↦ ?_⟩⟩
    · simp [normalizedSatakeTuple, AutomorphicForm.unramifiedSatakeInvPoly_def]
    · rw [projectiveCharpolyRev_glRepresentation, MonoidHom.one_apply, Units.val_one,
        Matrix.charpolyRev, Matrix.det_fin_one]
      simp
  exact ⟨hsat, (isWeaklyCompatibleSystem_of_polarizedSatakeFrobenius i_inf ∅ _ hsat).1⟩

/-- **Sharpness of Semisimplicity for $\mathrm{GL}_n$-Conjugacy**: on $\mathrm{Multiplicative}\,
\mathbb{Z}$ over $\overline{\mathbb{Q}}_\ell$, the rank-$2$ unipotent shear representation admits
the trivial rank-$2$ representation as a semisimplification (`IsSemisimplificationOf`) and shares
all traces, yet is not $\mathrm{GL}_2(\overline{\mathbb{Q}}_\ell)$-conjugate to it. -/
theorem exists_unipotent_semisimplification_not_conj (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ ρ : Multiplicative ℤ →* GL (Fin 2) (PadicAlgCl ℓ),
      IsSemisimplificationOf (glRepresentation ρ)
        (glRepresentation (1 : Multiplicative ℤ →* GL (Fin 2) (PadicAlgCl ℓ))) ∧
      ¬∃ P : GL (Fin 2) (PadicAlgCl ℓ),
        ∀ g : Multiplicative ℤ,
          P * ρ g * P⁻¹ = (1 : Multiplicative ℤ →* GL (Fin 2) (PadicAlgCl ℓ)) g := by
  let shearMat (m : ℤ) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ) :=
    !![1, (m : PadicAlgCl ℓ); 0, 1]
  have hmul : ∀ m₁ m₂ : ℤ, shearMat m₁ * shearMat m₂ = shearMat (m₁ + m₂) := fun m₁ m₂ ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shearMat, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hone : shearMat 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shearMat]
  let ρ : Multiplicative ℤ →* GL (Fin 2) (PadicAlgCl ℓ) :=
    { toFun := fun g ↦
        ⟨shearMat (Multiplicative.toAdd g), shearMat (-Multiplicative.toAdd g),
          by rw [hmul, add_neg_cancel, hone],
          by rw [hmul, neg_add_cancel, hone]⟩
      map_one' := Units.ext hone
      map_mul' := fun _ _ ↦ Units.ext (hmul _ _).symm }
  let triv₂ : Multiplicative ℤ →* GL (Fin 2) (PadicAlgCl ℓ) := 1
  have hsemi_triv : (glRepresentation triv₂).IsSemisimpleRepresentation :=
    ⟨fun W ↦ by
      obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W.toSubmodule
      let U : Subrepresentation (glRepresentation triv₂) :=
        { toSubmodule := W'
          apply_mem_toSubmodule := fun g v hv ↦ by
            have hid : glRepresentation triv₂ g v = v :=
              funext fun i ↦ by simp [triv₂, glRepresentation_apply]
            exact hid.symm ▸ hv }
      refine ⟨U, ?_, ?_⟩
      · rw [disjoint_iff_inf_le]
        intro x hx
        exact hW'.disjoint.le_bot hx
      · rw [codisjoint_iff_le_sup]
        intro x _
        have hmem_top : x ∈ (⊤ : Submodule (PadicAlgCl ℓ) (Fin 2 → PadicAlgCl ℓ)) :=
          Submodule.mem_top
        obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hW'.codisjoint.top_le hmem_top)
        rw [← hyz]
        exact (W ⊔ U).toSubmodule.add_mem
          ((le_sup_left : W ≤ W ⊔ U) hy) ((le_sup_right : U ≤ W ⊔ U) hz)⟩
  have hchar : (glRepresentation triv₂).character = (glRepresentation ρ).character := by
    ext g
    rw [character_glRepresentation, character_glRepresentation]
    simp [triv₂, ρ, shearMat, Matrix.trace_fin_two]
    norm_num
  refine ⟨ρ, ⟨hsemi_triv, hchar⟩, ?_⟩
  rintro ⟨P, hP⟩
  have h1 := hP (Multiplicative.ofAdd 1)
  rw [MonoidHom.one_apply] at h1
  have hρ1 : ρ (Multiplicative.ofAdd 1) = 1 := by
    have hmulP : P * ρ (Multiplicative.ofAdd 1) = P * 1 := by
      calc
        P * ρ (Multiplicative.ofAdd 1) = P * ρ (Multiplicative.ofAdd 1) * P⁻¹ * P := by
          rw [inv_mul_cancel_right]
        _ = 1 * P := by rw [h1]
        _ = P * 1 := by rw [one_mul, mul_one]
    exact mul_left_cancel hmulP
  have hentry := congrArg
    (fun u : GL (Fin 2) (PadicAlgCl ℓ) ↦
      (u : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) (0 : Fin 2) (1 : Fin 2)) hρ1
  simp [ρ, shearMat] at hentry

end Witnesses

end GaloisRep

end PaperLib
