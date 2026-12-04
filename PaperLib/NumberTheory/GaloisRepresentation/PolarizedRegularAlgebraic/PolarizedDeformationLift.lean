/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroup
public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroupDeformation
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PolarizedPairingDescent
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.CaraianiLocalGlobal
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PseudorepMatrixLift
public import PaperLib.RepresentationTheory.Rep.FiniteIndexSemisimple
public import Mathlib.GroupTheory.Index

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clozel--Harris--Taylor $\mathcal{G}_n$ Polarized Group Equivalence and Residual Lifting

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module builds the
Clozel--Harris--Taylor (2008, §2.1) and BLGGT (2014, §1.1) $\mathcal{G}_n$-polarized group bridge:
index-$2$/CM Galois bridge, CHT Lemma 2.1.1 $\mathrm{GL}_n \leftrightarrow \mathcal{G}_n$
equivalence, continuity/semisimplicity/inertia/Frobenius charpoly preservation, CHT Lemma 2.1.2
sign rigidity and Schlessinger $(H_4)$ lifting, and concrete rank $1/2/3$ witnesses.
-/
public noncomputable section
open CategoryTheory GaloisDeformation PaperLib.GaloisDeformation IsLocalRing Matrix NumberField
open Polynomial PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
open PolarizedPairing SimilitudeShimura
open PaperLib.GaloisRepresentation TauCeti.Deformation
open scoped BigOperators MatrixGroups NumberField Topology
namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
private lemma gl_val_inv_mul {R : Type*} [CommRing R] {m : Type*} [DecidableEq m] [Fintype m]
    (g : GL m R) : (g⁻¹).val * g.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
private lemma gl_val_mul_inv {R : Type*} [CommRing R] {m : Type*} [DecidableEq m] [Fintype m]
    (g : GL m R) : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
private lemma val_scalar_mul_mat {R : Type*} [CommRing R] {m : Type*} [DecidableEq m] [Fintype m]
    (u : Rˣ) (M : Matrix m m R) :
    (GeneralLinearGroup.scalar m u : Matrix m m R) * M = (u : R) • M := by
  ext i j; simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
private lemma ofConnected_mat {m R : Type*} [DecidableEq m] [Fintype m] [CommRing R]
    (g : GL m R) (μ : Rˣ) : (CHTGroup.ofConnected (g, μ)).mat = g := rfl
private lemma ofConnected_mult {m R : Type*} [DecidableEq m] [Fintype m] [CommRing R]
    (g : GL m R) (μ : Rˣ) : (CHTGroup.ofConnected (g, μ)).mult = μ := rfl
private lemma ofConnected_parity {m R : Type*} [DecidableEq m] [Fintype m] [CommRing R]
    (g : GL m R) (μ : Rˣ) : (CHTGroup.ofConnected (g, μ)).parity = false := rfl

/-! ### 1. Index-2 Subgroups, Conjugation Automorphisms, and CM Galois Bridge -/
section IndexTwoAndCMBridge
variable {G : Type*} [Group G]
private lemma mk_eq_mk_one_iff {H : Subgroup G} (x : G) :
    (QuotientGroup.mk x : G ⧸ H) = QuotientGroup.mk 1 ↔ x ∈ H := by
  rw [QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff]
/-- Every index-$2$ subgroup $H \le G$ is normal. -/
theorem indexTwo_normal {H : Subgroup G} (hH : H.index = 2) : H.Normal := by
  have huniq := (Nat.card_eq_two_iff' (QuotientGroup.mk 1 : G ⧸ H)).mp
    (by rwa [← Subgroup.index_eq_card])
  refine ⟨fun n hn g ↦ ?_⟩
  by_cases hg : g ∈ H
  · exact H.mul_mem (H.mul_mem hg hn) (H.inv_mem hg)
  · by_contra hng
    have hmem : g⁻¹ * (g * n * g⁻¹) ∈ H := QuotientGroup.eq.mp
      (huniq.unique (mt (mk_eq_mk_one_iff _).mp hng) (mt (mk_eq_mk_one_iff _).mp hg)).symm
    have hginv : g⁻¹ ∈ H := by convert H.mul_mem (H.inv_mem hn) hmem using 1; group
    exact hg (by simpa using H.inv_mem hginv)
/-- Inner conjugation automorphism $\sigma \mapsto c \sigma c^{-1}$ on an index-$2$ subgroup. -/
@[expose] def conjByIndexTwo (H : Subgroup G) (hH : H.index = 2) (c : G) : H ≃* H where
  toFun σ := ⟨c * σ.1 * c⁻¹, (indexTwo_normal hH).conj_mem σ.1 σ.2 c⟩
  invFun σ := ⟨c⁻¹ * σ.1 * c, by simpa [inv_inv] using (indexTwo_normal hH).conj_mem σ.1 σ.2 c⁻¹⟩
  left_inv _ := Subtype.ext (by group)
  right_inv _ := Subtype.ext (by group)
  map_mul' _ _ := Subtype.ext (by simp only [Subgroup.coe_mul]; group)
/-- Coset dichotomy for an index-$2$ subgroup $H \le G$ and $c \in G \setminus H$. -/
theorem indexTwo_mem_or_mul_inv_mem {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H)
    (g : G) : g ∈ H ∨ g * c⁻¹ ∈ H := by
  have huniq := (Nat.card_eq_two_iff' (QuotientGroup.mk 1 : G ⧸ H)).mp
    (by rwa [← Subgroup.index_eq_card])
  by_cases hg : g ∈ H
  · exact Or.inl hg
  · right
    have hmem : c⁻¹ * g ∈ H := QuotientGroup.eq.mp
      (huniq.unique (mt (mk_eq_mk_one_iff _).mp hg) (mt (mk_eq_mk_one_iff _).mp hc)).symm
    simpa [mul_assoc] using (indexTwo_normal hH).conj_mem _ hmem c
/-- For any index-$2$ subgroup $H \le G$ and any $c \in G$, $c^2 \in H$. -/
theorem indexTwo_mul_self_mem {H : Subgroup G} (hH : H.index = 2) (c : G) : c * c ∈ H := by
  by_cases hc : c ∈ H
  · exact H.mul_mem hc hc
  · rcases indexTwo_mem_or_mul_inv_mem hH hc c⁻¹ with hinv | hmul
    · exact False.elim (hc (by simpa using H.inv_mem hinv))
    · simpa [_root_.mul_inv_rev] using H.inv_mem hmul
private lemma notMem_mul_right {H : Subgroup G} {g₁ g₂ : G} (h₁ : g₁ ∈ H) (h₂ : g₂ ∉ H) :
    g₁ * g₂ ∉ H := fun h12 ↦ h₂ (by simpa using H.mul_mem (H.inv_mem h₁) h12)
private lemma notMem_mul_left {H : Subgroup G} {g₁ g₂ : G} (h₁ : g₁ ∉ H) (h₂ : g₂ ∈ H) :
    g₁ * g₂ ∉ H := fun h12 ↦ h₁ (by simpa using H.mul_mem h12 (H.inv_mem h₂))
private lemma mem_mul_of_notMem {H : Subgroup G} (hH : H.index = 2) {g₁ g₂ : G} (h₁ : g₁ ∉ H)
    (h₂ : g₂ ∉ H) : g₁ * g₂ ∈ H := by
  simpa [mul_assoc] using H.mul_mem ((indexTwo_mem_or_mul_inv_mem hH h₂ g₁).resolve_left h₁)
    (indexTwo_mul_self_mem hH g₂)
/-- Quadratic parity character $G \to R^\times$ for index-$2$ $H \le G$ and $\varepsilon^2 = 1$. -/
def quadParityChar {R : Type*} [CommRing R] (H : Subgroup G) (hH : H.index = 2) (ε : Rˣ)
    (hε : ε * ε = 1) : G →* Rˣ where
  toFun g := by classical exact if g ∈ H then 1 else ε
  map_one' := by classical simp [H.one_mem]
  map_mul' g₁ g₂ := by
    classical by_cases h₁ : g₁ ∈ H <;> by_cases h₂ : g₂ ∈ H
    · simp [h₁, h₂, H.mul_mem h₁ h₂]
    · simp [h₁, h₂, notMem_mul_right h₁ h₂]
    · simp [h₁, h₂, notMem_mul_left h₁ h₂]
    · simp [h₁, h₂, mem_mul_of_notMem hH h₁ h₂, hε]
/-- Evaluation of `quadParityChar` on $H$. -/
@[simp] theorem quadParityChar_of_mem {R : Type*} [CommRing R] (H : Subgroup G) (hH : H.index = 2)
    (ε : Rˣ) (hε : ε * ε = 1) {g : G} (hg : g ∈ H) : quadParityChar H hH ε hε g = 1 := by
  classical simp [quadParityChar, hg]
/-- Evaluation of `quadParityChar` outside $H$. -/
@[simp] theorem quadParityChar_of_notMem {R : Type*} [CommRing R] (H : Subgroup G)
    (hH : H.index = 2) (ε : Rˣ) (hε : ε * ε = 1) {g : G} (hg : g ∉ H) :
    quadParityChar H hH ε hε g = ε := by classical simp [quadParityChar, hg]
/-- Open Galois subgroup $G_E \le G_{E^+}$ cut out by $\varphi : E \to \overline{E^+}$. -/
@[expose] def cmGaloisSubgroup (E : Type*) [Field E]
    (φ : E →ₐ[maximalRealSubfield E] AlgebraicClosure (maximalRealSubfield E)) :
    Subgroup (Field.absoluteGaloisGroup (maximalRealSubfield E)) := φ.fieldRange.fixingSubgroup
private def cmFieldRangeEquiv (E : Type*) [Field E]
    (φ : E →ₐ[maximalRealSubfield E] AlgebraicClosure (maximalRealSubfield E)) :
    E ≃ₐ[maximalRealSubfield E] φ.fieldRange :=
  AlgEquiv.ofBijective (φ.codRestrict φ.fieldRange.toSubalgebra fun x ↦ ⟨x, rfl⟩)
    ⟨fun _ _ h ↦ φ.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
private lemma cmFieldRange_finrank_and_galois (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (φ : E →ₐ[maximalRealSubfield E] AlgebraicClosure (maximalRealSubfield E)) :
    Module.finrank (maximalRealSubfield E) φ.fieldRange = 2 ∧
      FiniteDimensional (maximalRealSubfield E) φ.fieldRange ∧
      IsGalois (maximalRealSubfield E) φ.fieldRange := by
  let e := cmFieldRangeEquiv E φ
  have hfinR : Module.finrank (maximalRealSubfield E) φ.fieldRange = 2 :=
    e.toLinearEquiv.finrank_eq.symm.trans
      (Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E)
  have _ : FiniteDimensional (maximalRealSubfield E) φ.fieldRange :=
    e.toLinearEquiv.finiteDimensional
  have _ : Algebra.IsQuadraticExtension (maximalRealSubfield E) φ.fieldRange := ⟨hfinR⟩
  exact ⟨hfinR, inferInstance, inferInstance⟩
/-- Over any CM number field $E$, `cmGaloisSubgroup E φ` is open of index $2$ in $G_{E^+}$. -/
theorem cmGaloisSubgroup_index_and_isOpen (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (φ : E →ₐ[maximalRealSubfield E] AlgebraicClosure (maximalRealSubfield E)) :
    (cmGaloisSubgroup E φ).index = 2 ∧
      IsOpen (cmGaloisSubgroup E φ : Set (Field.absoluteGaloisGroup (maximalRealSubfield E))) := by
  obtain ⟨hfinR, _, _⟩ := cmFieldRange_finrank_and_galois E φ
  let res : Field.absoluteGaloisGroup (maximalRealSubfield E) →*
      (φ.fieldRange ≃ₐ[maximalRealSubfield E] φ.fieldRange) :=
    AlgEquiv.restrictNormalHom φ.fieldRange
  have hker : res.ker = cmGaloisSubgroup E φ := by
    ext σ; let σ' : AlgebraicClosure (maximalRealSubfield E) ≃ₐ[maximalRealSubfield E]
        AlgebraicClosure (maximalRealSubfield E) := σ
    change res σ' = 1 ↔ σ' ∈ φ.fieldRange.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun h x hx ↦ (AlgEquiv.restrictNormal_commutes σ' φ.fieldRange ⟨x, hx⟩).symm.trans <|
        congrArg (fun f : φ.fieldRange ≃ₐ[maximalRealSubfield E] φ.fieldRange ↦ (f ⟨x, hx⟩).1) h,
      fun h ↦ AlgEquiv.ext fun y ↦ Subtype.ext <|
        (AlgEquiv.restrictNormal_commutes σ' φ.fieldRange y).trans (h y.1 y.2)⟩
  refine ⟨?_, φ.fieldRange.fixingSubgroup_isOpen⟩
  rw [Subgroup.index_eq_card, ← hker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
    res (AlgEquiv.restrictNormalHom_surjective _)).toEquiv,
    IsGalois.card_aut_eq_finrank (maximalRealSubfield E) φ.fieldRange, hfinR]
/-- Existence of a complex conjugation lift $c \in G_{E^+} \setminus G_E$ extending `complexConj`.
-/
theorem exists_cmComplexConjLift (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (φ : E →ₐ[maximalRealSubfield E] AlgebraicClosure (maximalRealSubfield E)) :
    ∃ c : Field.absoluteGaloisGroup (maximalRealSubfield E), c ∉ cmGaloisSubgroup E φ ∧
      ∀ x : E, AlgEquiv.toRingEquiv c (φ x) = φ (IsCMField.complexConj E x) := by
  obtain ⟨_, _, _⟩ := cmFieldRange_finrank_and_galois E φ
  let e := cmFieldRangeEquiv E φ; let cR := (e.symm.trans (IsCMField.complexConj E)).trans e
  obtain ⟨c, hc⟩ :=
    AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure (maximalRealSubfield E)) cR
  have hact : ∀ x : E, AlgEquiv.toRingEquiv c (φ x) = φ (IsCMField.complexConj E x) := fun x ↦
    (AlgEquiv.restrictNormal_commutes c φ.fieldRange (e x)).symm.trans <|
      (congrArg (fun f : φ.fieldRange ≃ₐ[maximalRealSubfield E] φ.fieldRange ↦ (f (e x)).1)
        hc).trans (by
          change (e (IsCMField.complexConj E (e.symm (e x)))).1 = _; rw [e.symm_apply_apply]; rfl)
  refine ⟨c, fun hmem ↦ ?_, hact⟩
  have h1 : IsCMField.complexConj E = 1 := AlgEquiv.ext fun x ↦ φ.injective <|
    (hact x).symm.trans ((IntermediateField.mem_fixingSubgroup_iff φ.fieldRange c).mp hmem
      (φ x) ⟨x, rfl⟩)
  let emb : E →+* ℂ := Classical.choice inferInstance
  exact ((ComplexEmbedding.isConj_ne_one_iff (IsCMField.isConj_complexConj E emb)).mpr
    (IsTotallyComplex.complexEmbedding_not_isReal emb)) h1
private def absGaloisEquivFixingSubgroup {F E : Type*} [Field F] [Field E] [Algebra F E]
    (φ : E →ₐ[F] AlgebraicClosure F) :
    Field.absoluteGaloisGroup E ≃* φ.fieldRange.fixingSubgroup :=
  let _ : Algebra E (AlgebraicClosure F) := φ.toRingHom.toAlgebra
  have _ : IsScalarTower F E (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have _ : Algebra.IsAlgebraic E (AlgebraicClosure F) := Algebra.IsAlgebraic.tower_top (K := F) E
  let liftE : AlgebraicClosure E →ₐ[E] AlgebraicClosure F := IsAlgClosed.lift
  let liftBack : AlgebraicClosure F →ₐ[E] AlgebraicClosure E := IsAlgClosed.lift
  have hbij := Algebra.IsAlgebraic.algHom_bijective (liftE.comp liftBack)
  let eqE : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure F :=
    AlgEquiv.ofBijective liftE ⟨liftE.injective, fun y ↦ let ⟨z, hz⟩ := hbij.2 y; ⟨liftBack z, hz⟩⟩
  { toFun σ :=
      let σ' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ
      let g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F :=
        { (eqE.symm.trans σ').trans eqE with
          commutes' := fun r ↦ by
            have h := ((eqE.symm.trans σ').trans eqE).commutes (algebraMap F E r)
            change ((eqE.symm.trans σ').trans eqE) (φ (algebraMap F E r)) = φ (algebraMap F E r)
              at h; rwa [φ.commutes r] at h }
      ⟨g, (IntermediateField.mem_fixingSubgroup_iff φ.fieldRange g).mpr fun _ ⟨x, hx⟩ ↦ by
        subst hx; exact ((eqE.symm.trans σ').trans eqE).commutes x⟩
    invFun τ :=
      let τ' : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := τ.1
      let τE : AlgebraicClosure F ≃ₐ[E] AlgebraicClosure F :=
        { τ' with commutes' := fun x ↦
            (IntermediateField.mem_fixingSubgroup_iff φ.fieldRange τ').mp τ.2 (φ x) ⟨x, rfl⟩ }
      (eqE.trans τE).trans eqE.symm
    left_inv σ := AlgEquiv.ext fun x ↦ by
      let σ' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ
      change eqE.symm (eqE (σ' (eqE.symm (eqE x)))) = σ' x; simp
    right_inv τ := Subtype.ext <| AlgEquiv.ext fun y ↦ by
      let τ' : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := τ.1
      change eqE (eqE.symm (τ' (eqE (eqE.symm y)))) = τ' y; simp
    map_mul' σ₁ σ₂ := Subtype.ext <| AlgEquiv.ext fun y ↦ by
      let σ₁' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ₁
      let σ₂' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ₂
      change eqE (σ₁' (σ₂' (eqE.symm y))) = eqE (σ₁' (eqE.symm (eqE (σ₂' (eqE.symm y))))); simp }
/-- Canonical group isomorphism $G_E \simeq^* G_{E, \varphi} \le G_{E^+}$ for a field $E$. -/
def cmAbsoluteGaloisGroupEquiv (E : Type*) [Field E]
    (φ : E →ₐ[maximalRealSubfield E] AlgebraicClosure (maximalRealSubfield E)) :
    Field.absoluteGaloisGroup E ≃* cmGaloisSubgroup E φ := absGaloisEquivFixingSubgroup φ
end IndexTwoAndCMBridge

/-! ### 2. CHT Lemma 2.1.1: Equivalence of Polarized `GL_n`-Reps and `𝒢_n`-Homomorphisms -/
section CHTLemma211
section CommRingSetup
variable {G L : Type*} [Group G] [CommRing L] {n : ℕ}
/-- Predicate that `r : G →* CHTGroup (Fin n) L` has even subgroup equal to `H`. -/
@[expose] def IsCHTExtension (H : Subgroup G) (r : G →* CHTGroup (Fin n) L) : Prop :=
  evenSubgroup r = H
/-- For `H.index = 2` and `c ∉ H`, `evenSubgroup r = H` iff `r(H) ⊆ 𝒢_n⁰` and `r(c) ∉ 𝒢_n⁰`. -/
theorem isCHTExtension_iff {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H)
    (r : G →* CHTGroup (Fin n) L) :
    IsCHTExtension H r ↔ (∀ σ ∈ H, (r σ).parity = false) ∧ (r c).parity = true := by
  refine ⟨fun h ↦ ⟨fun σ hσ ↦ mem_evenSubgroup_iff.mp (h.symm ▸ hσ), ?_⟩, fun ⟨he, ho⟩ ↦ ?_⟩
  · by_contra hnt; exact hc (h ▸ mem_evenSubgroup_iff.mpr (Bool.eq_false_iff.mpr hnt))
  · ext g; rw [mem_evenSubgroup_iff]
    refine ⟨fun hg ↦ (indexTwo_mem_or_mul_inv_mem hH hc g).elim id fun hcos ↦ False.elim ?_, he g⟩
    have hprod : g = (g * c⁻¹) * c := by group
    exact Bool.false_ne_true (hg.symm.trans
      (by rw [hprod, map_mul, CHTGroup.mul_parity, he (g * c⁻¹) hcos, ho]; rfl))
/-- Matrix representation $H \to \mathrm{GL}_n(L)$ obtained by restricting `r` on $H$. -/
@[expose] def restrictEvenGLHom {H : Subgroup G} (r : G →* CHTGroup (Fin n) L)
    (hr : ∀ σ : H, (r σ.1).parity = false) : H →* GL (Fin n) L where
  toFun σ := (r σ.1).mat
  map_one' := by change (r 1).mat = 1; rw [map_one]; rfl
  map_mul' σ₁ σ₂ := by
    change (r (σ₁.1 * σ₂.1)).mat = (r σ₁.1).mat * (r σ₂.1).mat
    rw [map_mul, CHTGroup.mul_mat, hr σ₁]; simp
/-- CHT polarization sign $\varepsilon(r, \nu) = \nu_{\mathcal{G}_n}(r(c)) \nu(c)^{-1}$. -/
@[expose] def chtSign (c : G) (ν : G →* Lˣ) (r : G →* CHTGroup (Fin n) L) : Lˣ :=
  CHTGroup.multiplier (r c) * (ν c)⁻¹
/-- `chtSign c ν r` is independent of the choice of lift $c \in G \setminus H$. -/
theorem chtSign_indep_of_lift {H : Subgroup G} (hH : H.index = 2) {c₁ c₂ : G} (hc₁ : c₁ ∉ H)
    (hc₂ : c₂ ∉ H) (ν : G →* Lˣ) (r : G →* CHTGroup (Fin n) L)
    (hν : ∀ σ : H, CHTGroup.multiplier (r σ.1) = ν σ.1) :
    chtSign c₁ ν r = chtSign c₂ ν r := by
  have hmem : c₂ * c₁⁻¹ ∈ H := (indexTwo_mem_or_mul_inv_mem hH hc₁ c₂).resolve_left hc₂
  have hc2 : c₂ = (c₂ * c₁⁻¹) * c₁ := by group
  dsimp only [chtSign]
  rw [hc2, map_mul r, map_mul CHTGroup.multiplier, map_mul ν, hν ⟨c₂ * c₁⁻¹, hmem⟩,
    _root_.mul_inv_rev, mul_comm (ν (c₂ * c₁⁻¹)) (CHTGroup.multiplier (r c₁)), ← mul_assoc,
    mul_right_comm (CHTGroup.multiplier (r c₁)) (ν (c₂ * c₁⁻¹)), mul_inv_cancel_right]
end CommRingSetup
section FieldSetup
variable {G L : Type*} [Group G] [Field L] {n : ℕ}
/-- CHT Lemma 2.1.1 polarized matrix extension conditions for $(\rho, \nu, \varepsilon, A)$. -/
@[expose] def IsPolarizedMatrixExtension (H : Subgroup G) (hH : H.index = 2) (c : G)
    (ν : G →* Lˣ) (ε : Lˣ) (ρ : H →* GL (Fin n) L) (A : GL (Fin n) L) : Prop :=
  (ε = 1 ∨ ε = -1) ∧
  (∀ σ : H, ρ (conjByIndexTwo H hH c σ) =
    GeneralLinearGroup.scalar (Fin n) (ν σ.1) * A * glInvTranspose (Fin n) L (ρ σ) * A⁻¹) ∧
  ρ ⟨c * c, indexTwo_mul_self_mem hH c⟩ =
    GeneralLinearGroup.scalar (Fin n) (-(ε * ν c)) * A * glInvTranspose (Fin n) L A
/-- Matrix-entry characterization of `IsPolarizedMatrixExtension`. -/
theorem isPolarizedMatrixExtension_iff_matrix (H : Subgroup G) (hH : H.index = 2) (c : G)
    (ν : G →* Lˣ) (ε : Lˣ) (ρ : H →* GL (Fin n) L) (A : GL (Fin n) L) :
    IsPolarizedMatrixExtension H hH c ν ε ρ A ↔ (ε = 1 ∨ ε = -1) ∧
      (∀ σ : H, (ρ (conjByIndexTwo H hH c σ) : Matrix (Fin n) (Fin n) L) =
        (ν σ.1 : L) • (A.val * ((ρ σ)⁻¹).valᵀ * A⁻¹.val)) ∧
      ((ρ ⟨c * c, indexTwo_mul_self_mem hH c⟩ : Matrix (Fin n) (Fin n) L) * A.valᵀ =
        ((-(ε * ν c) : Lˣ) : L) • A.val) := by
  refine and_congr Iff.rfl (and_congr (forall_congr' fun σ ↦ by
    rw [Units.ext_iff]; simp only [Units.val_mul, val_glInvTranspose, Matrix.mul_assoc,
      val_scalar_mul_mat, Matrix.smul_mul]) ⟨fun h ↦ ?_, fun h ↦ Units.ext ?_⟩)
  · have hT : (A⁻¹).valᵀ * A.valᵀ = 1 := by rw [← Matrix.transpose_mul, Units.mul_inv]; simp
    simpa only [Units.val_mul, val_glInvTranspose, Matrix.mul_assoc, val_scalar_mul_mat,
      Matrix.smul_mul, hT, Matrix.mul_one] using congrArg (·.val * A.valᵀ) h
  · have hT : A.valᵀ * (A⁻¹).valᵀ = 1 := by rw [← Matrix.transpose_mul, Units.inv_mul]; simp
    simpa only [Units.val_mul, val_glInvTranspose, Matrix.mul_assoc, val_scalar_mul_mat,
      Matrix.smul_mul, hT, Matrix.mul_one] using congrArg (· * (A⁻¹).valᵀ) h
/-- For $c^2 = 1$, the square condition simplifies to $A = -\varepsilon \nu(c) A^T$. -/
theorem isPolarizedMatrixExtension_iff_of_sq_eq_one (H : Subgroup G) (hH : H.index = 2) {c : G}
    (hc2 : c * c = 1) (ν : G →* Lˣ) (ε : Lˣ) (ρ : H →* GL (Fin n) L) (A : GL (Fin n) L) :
    IsPolarizedMatrixExtension H hH c ν ε ρ A ↔ (ε = 1 ∨ ε = -1) ∧
      (∀ σ : H, (ρ (conjByIndexTwo H hH c σ) : Matrix (Fin n) (Fin n) L) =
        (ν σ.1 : L) • (A.val * ((ρ σ)⁻¹).valᵀ * A⁻¹.val)) ∧
      A.val = ((-(ε * ν c) : Lˣ) : L) • A.valᵀ := by
  rw [isPolarizedMatrixExtension_iff_matrix,
    show (⟨c * c, indexTwo_mul_self_mem hH c⟩ : H) = 1 from Subtype.ext hc2, map_one,
    Units.val_one, Matrix.one_mul]
  have hνsq : (ν c : L) * (ν c : L) = 1 := by
    have h := congrArg Units.val (map_mul ν c c); rw [hc2, map_one] at h; simpa using h.symm
  refine and_congr_right fun hε ↦ and_congr_right fun _ ↦ ?_
  have hεsq : (ε : L) * (ε : L) = 1 := by rcases hε with rfl | rfl <;> simp
  have hksq : ((-(ε * ν c) : Lˣ) : L) * ((-(ε * ν c) : Lˣ) : L) = 1 := by
    simp only [Units.val_neg, Units.val_mul, neg_mul_neg]
    rw [show (ε : L) * (ν c : L) * ((ε : L) * (ν c : L)) =
        ((ε : L) * (ε : L)) * ((ν c : L) * (ν c : L)) by ring, hεsq, hνsq, mul_one]
  exact ⟨fun h ↦ by simpa only [smul_smul, hksq, one_smul] using
      (congrArg (((-(ε * ν c) : Lˣ) : L) • ·) h).symm,
    fun h ↦ by simpa only [smul_smul, hksq, one_smul] using
      (congrArg (((-(ε * ν c) : Lˣ) : L) • ·) h).symm⟩
/-- **CHT Lemma 2.1.1 (Forward Construction)**: explicit homomorphism $r : G \to \mathcal{G}_n(L)$
extending $(\rho, \nu|_H)$ with $r(c) = (A, -\varepsilon \nu(c)) \mathfrak{j}$. -/
def chtHomOfPolarized (H : Subgroup G) (hH : H.index = 2) {c : G} (hc : c ∉ H) (ν : G →* Lˣ)
    (ε : Lˣ) (ρ : H →* GL (Fin n) L) (A : GL (Fin n) L)
    (hpol : IsPolarizedMatrixExtension H hH c ν ε ρ A) : G →* CHTGroup (Fin n) L :=
  let xc : CHTGroup (Fin n) L := ⟨A, -(ε * ν c), true⟩
  have hεsq : ε * ε = 1 := by rcases hpol.1 with rfl | rfl <;> simp
  have hof : ∀ p q : GL (Fin n) L × Lˣ,
      CHTGroup.ofConnected p * CHTGroup.ofConnected q = CHTGroup.ofConnected (p * q) :=
    fun p q ↦ (map_mul CHTGroup.ofConnected p q).symm
  have hxc_conj : ∀ σ : H, xc * CHTGroup.ofConnected (ρ σ, ν σ.1) =
      CHTGroup.ofConnected (ρ (conjByIndexTwo H hH c σ), ν (c * σ.1 * c⁻¹)) * xc := fun σ ↦
    CHTGroup.ext
      (by simp only [xc, CHTGroup.mul_mat, ofConnected_mat, ofConnected_mult, ofConnected_parity,
            ↓reduceIte, Bool.false_eq_true]
          rw [hpol.2.1 σ, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, ← mul_assoc,
            GeneralLinearGroup.scalar_commute])
      (by simp only [xc, CHTGroup.mul_mult, ofConnected_mult, map_mul, map_inv]
          rw [mul_comm (ν c) (ν σ.1), mul_assoc (ν σ.1) (ν c) (ν c)⁻¹, mul_inv_cancel, mul_one,
            mul_comm]) rfl
  have hxc_sq : xc * xc =
      CHTGroup.ofConnected (ρ ⟨c * c, indexTwo_mul_self_mem hH c⟩, ν (c * c)) :=
    CHTGroup.ext
      (by simp only [xc, CHTGroup.mul_mat, ↓reduceIte, ofConnected_mat]
          rw [hpol.2.2, ← mul_assoc A, GeneralLinearGroup.scalar_commute])
      (by simp only [xc, CHTGroup.mul_mult, neg_mul_neg, ofConnected_mult, map_mul]
          rw [mul_assoc, ← mul_assoc (ν c) ε, mul_comm (ν c) ε, mul_assoc, ← mul_assoc, hεsq,
            one_mul]) rfl
  { toFun := fun g ↦ by
      classical
      exact if hg : g ∈ H then CHTGroup.ofConnected (ρ ⟨g, hg⟩, ν g)
        else CHTGroup.ofConnected
          (ρ ⟨g * c⁻¹, (indexTwo_mem_or_mul_inv_mem hH hc g).resolve_left hg⟩, ν (g * c⁻¹)) * xc
    map_one' := by
      classical
      simp only [H.one_mem, ↓reduceDIte]
      rw [show (⟨1, H.one_mem⟩ : H) = 1 from rfl, map_one, map_one]; rfl
    map_mul' := fun g₁ g₂ ↦ by
      classical
      by_cases h₁ : g₁ ∈ H <;> by_cases h₂ : g₂ ∈ H
      · simp only [h₁, h₂, H.mul_mem h₁ h₂, ↓reduceDIte, hof, Prod.mk_mul_mk, ← map_mul ρ,
          ← map_mul ν]; rfl
      · have h12 := notMem_mul_right h₁ h₂
        have hg₂' := (indexTwo_mem_or_mul_inv_mem hH hc g₂).resolve_left h₂
        have heq : (⟨g₁ * g₂ * c⁻¹, (indexTwo_mem_or_mul_inv_mem hH hc (g₁ * g₂)).resolve_left
            h12⟩ : H) = ⟨g₁, h₁⟩ * ⟨g₂ * c⁻¹, hg₂'⟩ := Subtype.ext (by simp [mul_assoc])
        simp only [h₁, h₂, h12, ↓reduceDIte]
        rw [← mul_assoc, hof, Prod.mk_mul_mk, ← map_mul ρ, ← heq, ← map_mul ν]
        exact congrArg (fun u ↦ CHTGroup.ofConnected (ρ _, u) * xc) (congrArg ν (mul_assoc _ _ _))
      · have h12 := notMem_mul_left h₁ h₂
        have hg₁' := (indexTwo_mem_or_mul_inv_mem hH hc g₁).resolve_left h₁
        have heq : (⟨g₁ * g₂ * c⁻¹, (indexTwo_mem_or_mul_inv_mem hH hc (g₁ * g₂)).resolve_left
            h12⟩ : H) = ⟨g₁ * c⁻¹, hg₁'⟩ * conjByIndexTwo H hH c ⟨g₂, h₂⟩ := Subtype.ext (by
          simp only [Subgroup.coe_mul, conjByIndexTwo, MulEquiv.coe_mk, Equiv.coe_fn_mk]; group)
        simp only [h₁, h₂, h12, ↓reduceDIte]
        rw [mul_assoc _ xc, hxc_conj ⟨g₂, h₂⟩, ← mul_assoc, hof, Prod.mk_mul_mk, ← map_mul ρ,
          ← heq, ← map_mul ν]
        exact congrArg (fun u ↦ CHTGroup.ofConnected (ρ _, u) * xc)
          (congrArg ν (by group : g₁ * g₂ * c⁻¹ = g₁ * c⁻¹ * (c * g₂ * c⁻¹)))
      · have h12 := mem_mul_of_notMem hH h₁ h₂
        have hg₁' := (indexTwo_mem_or_mul_inv_mem hH hc g₁).resolve_left h₁
        have hg₂' := (indexTwo_mem_or_mul_inv_mem hH hc g₂).resolve_left h₂
        have heq : (⟨g₁ * g₂, h12⟩ : H) = (⟨g₁ * c⁻¹, hg₁'⟩ * conjByIndexTwo H hH c
            ⟨g₂ * c⁻¹, hg₂'⟩) * ⟨c * c, indexTwo_mul_self_mem hH c⟩ := Subtype.ext (by
          simp only [Subgroup.coe_mul, conjByIndexTwo, MulEquiv.coe_mk, Equiv.coe_fn_mk]; group)
        simp only [h₁, h₂, h12, ↓reduceDIte]
        rw [show CHTGroup.ofConnected (ρ ⟨g₁ * g₂, h12⟩, ν (g₁ * g₂)) =
            CHTGroup.ofConnected (ρ ⟨g₁ * c⁻¹, hg₁'⟩, ν (g₁ * c⁻¹)) *
              CHTGroup.ofConnected (ρ (conjByIndexTwo H hH c ⟨g₂ * c⁻¹, hg₂'⟩),
                ν (c * (g₂ * c⁻¹) * c⁻¹)) *
              CHTGroup.ofConnected (ρ ⟨c * c, indexTwo_mul_self_mem hH c⟩, ν (c * c)) by
            rw [hof, hof, Prod.mk_mul_mk, Prod.mk_mul_mk, ← map_mul ρ, ← map_mul ρ, ← heq,
              ← map_mul ν, ← map_mul ν]
            exact congrArg (fun u ↦ CHTGroup.ofConnected (ρ _, u))
              (congrArg ν (by group : g₁ * g₂ = g₁ * c⁻¹ * (c * (g₂ * c⁻¹) * c⁻¹) * (c * c))),
          ← hxc_sq, ← mul_assoc,
          mul_assoc (CHTGroup.ofConnected (ρ ⟨g₁ * c⁻¹, hg₁'⟩, ν (g₁ * c⁻¹))),
          ← hxc_conj ⟨g₂ * c⁻¹, hg₂'⟩]; group }
/-- Evaluation of `chtHomOfPolarized` on $H$. -/
@[simp] theorem chtHomOfPolarized_of_mem (H : Subgroup G) (hH : H.index = 2) {c : G} (hc : c ∉ H)
    (ν : G →* Lˣ) (ε : Lˣ) (ρ : H →* GL (Fin n) L) (A : GL (Fin n) L)
    (hpol : IsPolarizedMatrixExtension H hH c ν ε ρ A) (σ : H) :
    chtHomOfPolarized H hH hc ν ε ρ A hpol σ.1 = CHTGroup.ofConnected (ρ σ, ν σ.1) := by
  classical simp [chtHomOfPolarized, σ.2]
/-- Evaluation of `chtHomOfPolarized` at $c$: $r(c) = (A, -\varepsilon \nu(c)) \mathfrak{j}$. -/
@[simp] theorem chtHomOfPolarized_c (H : Subgroup G) (hH : H.index = 2) {c : G} (hc : c ∉ H)
    (ν : G →* Lˣ) (ε : Lˣ) (ρ : H →* GL (Fin n) L) (A : GL (Fin n) L)
    (hpol : IsPolarizedMatrixExtension H hH c ν ε ρ A) :
    chtHomOfPolarized H hH hc ν ε ρ A hpol c =
      CHTGroup.ofConnected (A, -(ε * ν c)) * CHTGroup.jElem (Fin n) L := by
  classical
  have h1 : (⟨c * c⁻¹, (indexTwo_mem_or_mul_inv_mem hH hc c).resolve_left hc⟩ : H) = 1 :=
    Subtype.ext (mul_inv_cancel c)
  simp only [chtHomOfPolarized, MonoidHom.coe_mk, OneHom.coe_mk, hc, ↓reduceDIte]
  rw [h1, map_one, mul_inv_cancel, map_one]
  exact CHTGroup.ext (by simp [ofConnected_mat, ofConnected_parity])
    (by simp [ofConnected_mult]) rfl
/-- The even subgroup of `chtHomOfPolarized` is $H$. -/
@[simp] theorem chtHomOfPolarized_evenSubgroup (H : Subgroup G) (hH : H.index = 2) {c : G}
    (hc : c ∉ H) (ν : G →* Lˣ) (ε : Lˣ) (ρ : H →* GL (Fin n) L) (A : GL (Fin n) L)
    (hpol : IsPolarizedMatrixExtension H hH c ν ε ρ A) :
    evenSubgroup (chtHomOfPolarized H hH hc ν ε ρ A hpol) = H :=
  (isCHTExtension_iff hH hc _).mpr
    ⟨fun σ hσ ↦ by rw [chtHomOfPolarized_of_mem H hH hc ν ε ρ A hpol ⟨σ, hσ⟩]; rfl,
     by rw [chtHomOfPolarized_c]; rfl⟩
/-- Multiplier character of `chtHomOfPolarized`: equals $\nu \cdot \delta_{H, \varepsilon}$. -/
theorem chtHomOfPolarized_multiplier (H : Subgroup G) (hH : H.index = 2) {c : G} (hc : c ∉ H)
    (ν : G →* Lˣ) (ε : Lˣ) (ρ : H →* GL (Fin n) L) (A : GL (Fin n) L)
    (hpol : IsPolarizedMatrixExtension H hH c ν ε ρ A) :
    let hεsq : ε * ε = 1 := by rcases hpol.1 with rfl | rfl <;> simp
    CHTGroup.multiplier.comp (chtHomOfPolarized H hH hc ν ε ρ A hpol) =
      ν * quadParityChar H hH ε hεsq := by
  intro hεsq; apply MonoidHom.ext; intro g; rw [MonoidHom.comp_apply, MonoidHom.mul_apply]
  by_cases hg : g ∈ H
  · rw [chtHomOfPolarized_of_mem H hH hc ν ε ρ A hpol ⟨g, hg⟩, CHTGroup.multiplier_ofConnected,
      quadParityChar_of_mem H hH ε hεsq hg, mul_one]
  · have hg' := (indexTwo_mem_or_mul_inv_mem hH hc g).resolve_left hg
    have hmul := map_mul (chtHomOfPolarized H hH hc ν ε ρ A hpol) (g * c⁻¹) c
    rw [show g * c⁻¹ * c = g by group, chtHomOfPolarized_of_mem H hH hc ν ε ρ A hpol ⟨g * c⁻¹, hg'⟩,
      chtHomOfPolarized_c] at hmul
    rw [hmul, map_mul CHTGroup.multiplier, map_mul CHTGroup.multiplier,
      CHTGroup.multiplier_ofConnected, CHTGroup.multiplier_ofConnected, CHTGroup.multiplier_jElem,
      quadParityChar_of_notMem H hH ε hεsq hg, mul_neg, mul_one, neg_neg, ← mul_assoc,
      mul_comm (ν (g * c⁻¹)) ε, mul_assoc, ← map_mul, show g * c⁻¹ * c = g by group, mul_comm]
/-- **CHT Lemma 2.1.1 for Involutive Conjugation ($c^2 = 1$)**. -/
@[expose] def chtHomOfInvolutionPolarized (H : Subgroup G) (hH : H.index = 2) {c : G} (hc : c ∉ H)
    (hc2 : c * c = 1) (ν : G →* Lˣ) (ε : Lˣ) (hε : ε = 1 ∨ ε = -1) (ρ : H →* GL (Fin n) L)
    (A : GL (Fin n) L)
    (hconj : ∀ σ : H, (ρ (conjByIndexTwo H hH c σ) : Matrix (Fin n) (Fin n) L) =
      (ν σ.1 : L) • (A.val * ((ρ σ)⁻¹).valᵀ * A⁻¹.val))
    (hsym : A.val = ((-(ε * ν c) : Lˣ) : L) • A.valᵀ) : G →* CHTGroup (Fin n) L :=
  chtHomOfPolarized H hH hc ν ε ρ A
    ((isPolarizedMatrixExtension_iff_of_sq_eq_one H hH hc2 ν ε ρ A).mpr ⟨hε, hconj, hsym⟩)
/-- `chtSign c ν r` is $\pm 1$ when `H.index = 2` and `multiplier ∘ r` agrees with `ν` on `H`. -/
theorem chtSign_eq_one_or_neg_one {H : Subgroup G} (hH : H.index = 2) (c : G) (ν : G →* Lˣ)
    (r : G →* CHTGroup (Fin n) L) (hν : ∀ σ : H, CHTGroup.multiplier (r σ.1) = ν σ.1) :
    chtSign c ν r = 1 ∨ chtSign c ν r = -1 := by
  have hmul : chtSign c ν r * chtSign c ν r = 1 := by
    have hc2 := hν ⟨c * c, indexTwo_mul_self_mem hH c⟩; rw [map_mul, map_mul, map_mul] at hc2
    dsimp only [chtSign]
    rw [mul_assoc, ← mul_assoc (ν c)⁻¹, mul_comm (ν c)⁻¹, mul_assoc, ← mul_assoc, hc2]; group
  rcases sq_eq_one_iff.mp (by rw [pow_two, ← Units.val_mul, hmul, Units.val_one] :
      (chtSign c ν r : L) ^ 2 = 1) with h1 | hm1
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext (by simpa using hm1))
/-- **CHT Lemma 2.1.1 (Converse)**: restricting `r` produces an `IsPolarizedMatrixExtension`. -/
theorem polarizedOfCHTHom {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H) (ν : G →* Lˣ)
    (r : G →* CHTGroup (Fin n) L) (hr : IsCHTExtension H r)
    (hν : ∀ σ : H, CHTGroup.multiplier (r σ.1) = ν σ.1) :
    let hpar : ∀ σ : H, (r σ.1).parity = false := fun σ ↦
      ((isCHTExtension_iff hH hc r).mp hr).1 σ.1 σ.2
    IsPolarizedMatrixExtension H hH c ν (chtSign c ν r) (restrictEvenGLHom r hpar) (r c).mat := by
  intro hpar
  have hc_par : (r c).parity = true := ((isCHTExtension_iff hH hc r).mp hr).2
  have hc_mult : (r c).mult = -(chtSign c ν r * ν c) := by
    rw [CHTGroup.mult_eq_of_multiplier (r c), hc_par]; simp [chtSign]
  refine ⟨chtSign_eq_one_or_neg_one hH c ν r hν, fun σ ↦ ?_, ?_⟩
  · have hσ_mult : (r σ.1).mult = ν σ.1 := by
      rw [CHTGroup.mult_eq_of_multiplier (r σ.1), hpar σ, hν σ]; rfl
    have hconj_par : (r (c * σ.1 * c⁻¹)).parity = false := hpar (conjByIndexTwo H hH c σ)
    have hmat := congrArg CHTGroup.mat (show r (c * σ.1 * c⁻¹) * r c = r c * r σ.1 by
      rw [← map_mul, ← map_mul]; congr 1; group)
    simp only [CHTGroup.mul_mat, hconj_par, hc_par, Bool.false_eq_true, ↓reduceIte, hσ_mult] at hmat
    change (r (c * σ.1 * c⁻¹)).mat = GeneralLinearGroup.scalar (Fin n) (ν σ.1) * (r c).mat *
      glInvTranspose (Fin n) L (r σ.1).mat * (r c).mat⁻¹
    rw [eq_mul_inv_of_mul_eq hmat, ← mul_assoc (r c).mat, GeneralLinearGroup.scalar_commute]
  · have hmat := congrArg CHTGroup.mat (map_mul r c c)
    simp only [CHTGroup.mul_mat, hc_par, ↓reduceIte, hc_mult] at hmat
    change (r (c * c)).mat = GeneralLinearGroup.scalar (Fin n) (-(chtSign c ν r * ν c)) *
      (r c).mat * glInvTranspose (Fin n) L (r c).mat
    rw [hmat, ← mul_assoc (r c).mat, GeneralLinearGroup.scalar_commute]
/-- **Converse Matrix Polarization**: `r` induces `IsMatrixPolarized` with matrix `(r c).mat⁻¹`. -/
theorem isMatrixPolarized_of_chtHom {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H)
    (ν : G →* Lˣ) (r : G →* CHTGroup (Fin n) L) (hr : IsCHTExtension H r)
    (hν : ∀ σ : H, CHTGroup.multiplier (r σ.1) = ν σ.1) :
    let hpar : ∀ σ : H, (r σ.1).parity = false := fun σ ↦
      ((isCHTExtension_iff hH hc r).mp hr).1 σ.1 σ.2
    IsMatrixPolarized (conjByIndexTwo H hH c).toMonoidHom (ν.comp H.subtype)
      (restrictEvenGLHom r hpar) (r c).mat⁻¹ := by
  intro hpar; rw [isMatrixPolarized_iff_conj_dual]; intro σ
  have hσ := ((isPolarizedMatrixExtension_iff_matrix H hH c ν (chtSign c ν r)
    (restrictEvenGLHom r hpar) (r c).mat).mp (polarizedOfCHTHom hH hc ν r hr hν)).2.1 σ
  simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom, inv_inv,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, gl_val_inv_mul (r c).mat, Matrix.one_mul,
    Matrix.mul_one, ← Matrix.mul_assoc (((r c).mat⁻¹).val) ((r c).mat.val)] using
      congrArg (fun M : Matrix (Fin n) (Fin n) L ↦ ((r c).mat⁻¹).val * M * (r c).mat.val) hσ
/-- Explicit nondegenerate `PolarizedBilinForm` on $L^n$ with matrix `(r c).mat⁻¹`. -/
@[expose] def polarizedBilinFormOfCHTHom {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H)
    (ν : G →* Lˣ) (r : G →* CHTGroup (Fin n) L) (hr : IsCHTExtension H r)
    (hν : ∀ σ : H, CHTGroup.multiplier (r σ.1) = ν σ.1) :
    PolarizedBilinForm (conjByIndexTwo H hH c).toMonoidHom (ν.comp H.subtype)
      (matrixToLinRep (restrictEvenGLHom r fun σ ↦
        ((isCHTExtension_iff hH hc r).mp hr).1 σ.1 σ.2)) where
  form := Matrix.toBilin' ((r c).mat⁻¹).val
  separatingLeft v hv := by
    ext i; have hw := hv ((r c).mat.val *ᵥ Pi.single i (1 : L))
    rwa [Matrix.toBilin'_apply', Matrix.mulVec_mulVec, gl_val_inv_mul, Matrix.one_mulVec,
      dotProduct_single, mul_one] at hw
  conj_equivariant σ v w := by
    have hP : (r σ.1).mat.valᵀ * ((r c).mat⁻¹).val * (r (conjByIndexTwo H hH c σ).1).mat.val =
        (ν σ.1 : L) • ((r c).mat⁻¹).val := isMatrixPolarized_of_chtHom hH hc ν r hr hν σ
    have heval := LinearMap.congr_fun (LinearMap.congr_fun (Matrix.toBilin'_comp ((r c).mat⁻¹).val
      (r σ.1).mat.val (r (conjByIndexTwo H hH c σ).1).mat.val) v) w
    change Matrix.toBilin' ((r c).mat⁻¹).val ((r σ.1).mat.val *ᵥ v)
        ((r (conjByIndexTwo H hH c σ).1).mat.val *ᵥ w) =
      (ν σ.1 : L) * Matrix.toBilin' ((r c).mat⁻¹).val v w
    rw [show Matrix.toBilin' ((r c).mat⁻¹).val ((r σ.1).mat.val *ᵥ v)
        ((r (conjByIndexTwo H hH c σ).1).mat.val *ᵥ w) =
      Matrix.toBilin' ((r σ.1).mat.valᵀ * ((r c).mat⁻¹).val *
        (r (conjByIndexTwo H hH c σ).1).mat.val) v w from heval, hP, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
/-- Signed symmetry law `IsSignedPolarized` for `polarizedBilinFormOfCHTHom`. -/
theorem isSignedPolarized_of_chtHom {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H)
    (ν : G →* Lˣ) (r : G →* CHTGroup (Fin n) L) (hr : IsCHTExtension H r)
    (hν : ∀ σ : H, CHTGroup.multiplier (r σ.1) = ν σ.1) :
    let hpar : ∀ σ : H, (r σ.1).parity = false := fun σ ↦
      ((isCHTExtension_iff hH hc r).mp hr).1 σ.1 σ.2
    IsSignedPolarized (matrixToLinRep (restrictEvenGLHom r hpar)
        ⟨c * c, indexTwo_mul_self_mem hH c⟩)
      (-(chtSign c ν r * ν c)) (polarizedBilinFormOfCHTHom hH hc ν r hr hν) := by
  intro hpar v w
  have hsq := ((isPolarizedMatrixExtension_iff_matrix H hH c ν (chtSign c ν r)
    (restrictEvenGLHom r hpar) (r c).mat).mp (polarizedOfCHTHom hH hc ν r hr hν)).2.2
  have hinvT : (r c).mat.valᵀ * ((r c).mat⁻¹).valᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  have hmat : ((r c).mat⁻¹).val * (restrictEvenGLHom r hpar
      ⟨c * c, indexTwo_mul_self_mem hH c⟩).val =
      ((-(chtSign c ν r * ν c) : Lˣ) : L) • ((r c).mat⁻¹).valᵀ := by
    simpa only [Matrix.mul_assoc, hinvT, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc (((r c).mat⁻¹).val) ((r c).mat.val), gl_val_inv_mul, Matrix.one_mul] using
        congrArg (fun M : Matrix (Fin n) (Fin n) L ↦
          ((r c).mat⁻¹).val * M * ((r c).mat⁻¹).valᵀ) hsq
  change Matrix.toBilin' ((r c).mat⁻¹).val w
      ((restrictEvenGLHom r hpar ⟨c * c, indexTwo_mul_self_mem hH c⟩).val *ᵥ v) =
    ((-(chtSign c ν r * ν c) : Lˣ) : L) * Matrix.toBilin' ((r c).mat⁻¹).val v w
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.mulVec_mulVec, hmat,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct_comm]
/-- Round-trip reconstruction: `chtHomOfPolarized` applied to `polarizedOfCHTHom` recovers `r`. -/
theorem chtHomOfPolarized_polarizedOfCHTHom {H : Subgroup G} (hH : H.index = 2) {c : G}
    (hc : c ∉ H) (ν : G →* Lˣ) (r : G →* CHTGroup (Fin n) L) (hr : IsCHTExtension H r)
    (hν : ∀ σ : H, CHTGroup.multiplier (r σ.1) = ν σ.1) :
    chtHomOfPolarized H hH hc ν (chtSign c ν r)
      (restrictEvenGLHom r fun σ ↦ ((isCHTExtension_iff hH hc r).mp hr).1 σ.1 σ.2)
      (r c).mat (polarizedOfCHTHom hH hc ν r hr hν) = r := by
  have hpar := (isCHTExtension_iff hH hc r).mp hr
  have hrc : r c = CHTGroup.ofConnected ((r c).mat, -(chtSign c ν r * ν c)) *
      CHTGroup.jElem (Fin n) L := CHTGroup.ext (by simp [ofConnected_mat, ofConnected_parity])
    (by rw [CHTGroup.mul_mult, CHTGroup.jElem_mult, mul_one, CHTGroup.mult_eq_of_multiplier (r c),
          hpar.2]; simp [ofConnected_mult, chtSign]) hpar.2
  have hev : ∀ σ : H, CHTGroup.ofConnected ((r σ.1).mat, ν σ.1) = r σ.1 := fun σ ↦
    CHTGroup.ext rfl (by rw [CHTGroup.mult_eq_of_multiplier (r σ.1), hpar.1 σ.1 σ.2, hν σ]; rfl)
      (hpar.1 σ.1 σ.2).symm
  apply MonoidHom.ext; intro g
  by_cases hg : g ∈ H
  · rw [chtHomOfPolarized_of_mem H hH hc ν _ _ _ _ ⟨g, hg⟩]; exact hev ⟨g, hg⟩
  · have hg' := (indexTwo_mem_or_mul_inv_mem hH hc g).resolve_left hg
    rw [show g = (g * c⁻¹) * c by group, map_mul, map_mul r,
      chtHomOfPolarized_of_mem H hH hc ν _ _ _ _ ⟨g * c⁻¹, hg'⟩, chtHomOfPolarized_c, ← hrc]
    exact congrArg (· * r c) (hev ⟨g * c⁻¹, hg'⟩)
/-- **Full CHT Lemma 2.1.1 Bijection** between polarized tuples and $\mathcal{G}_n$-homs. -/
def chtLemma211Equiv (H : Subgroup G) (hH : H.index = 2) {c : G} (hc : c ∉ H) (ν : G →* Lˣ) :
    { p : (H →* GL (Fin n) L) × GL (Fin n) L × Lˣ //
        IsPolarizedMatrixExtension H hH c ν p.2.2 p.1 p.2.1 } ≃
      { r : G →* CHTGroup (Fin n) L //
        IsCHTExtension H r ∧ ∀ σ : H, CHTGroup.multiplier (r σ.1) = ν σ.1 } where
  toFun p := ⟨chtHomOfPolarized H hH hc ν p.1.2.2 p.1.1 p.1.2.1 p.2,
    ⟨chtHomOfPolarized_evenSubgroup _ _ _ _ _ _ _ _,
     fun σ ↦ by rw [chtHomOfPolarized_of_mem, CHTGroup.multiplier_ofConnected]⟩⟩
  invFun r := ⟨(restrictEvenGLHom r.1 fun σ ↦ ((isCHTExtension_iff hH hc r.1).mp r.2.1).1 σ.1 σ.2,
    (r.1 c).mat, chtSign c ν r.1), polarizedOfCHTHom hH hc ν r.1 r.2.1 r.2.2⟩
  left_inv p := Subtype.ext <| Prod.ext
    (MonoidHom.ext fun σ ↦ by
      change (chtHomOfPolarized H hH hc ν p.1.2.2 p.1.1 p.1.2.1 p.2 σ.1).mat = p.1.1 σ
      rw [chtHomOfPolarized_of_mem]; rfl)
    (Prod.ext
      (by change (chtHomOfPolarized H hH hc ν p.1.2.2 p.1.1 p.1.2.1 p.2 c).mat = p.1.2.1
          rw [chtHomOfPolarized_c]; simp [ofConnected_mat, ofConnected_parity])
      (by change chtSign c ν (chtHomOfPolarized H hH hc ν p.1.2.2 p.1.1 p.1.2.1 p.2) = p.1.2.2
          dsimp only [chtSign]; rw [chtHomOfPolarized_c, map_mul, CHTGroup.multiplier_ofConnected,
            CHTGroup.multiplier_jElem]; simp))
  right_inv r := Subtype.ext (chtHomOfPolarized_polarizedOfCHTHom hH hc ν r.1 r.2.1 r.2.2)
end FieldSetup
end CHTLemma211

/-! ### 3. Preservation of Continuity, Semisimplicity, Inertia, and Frobenius Charpolys -/
section PreservationUnderCHTExtension
/-- Componentwise continuity of a $\mathcal{G}_n$-homomorphism `r : G →* CHTGroup (Fin n) L`. -/
@[expose] def IsContinuousCHTHom {G L : Type*} [Group G] [TopologicalSpace G]
    [CommRing L] [TopologicalSpace L] {n : ℕ} (r : G →* CHTGroup (Fin n) L) : Prop :=
  Continuous (fun g : G ↦ ((r g).mat : Matrix (Fin n) (Fin n) L)) ∧
  Continuous (fun g : G ↦ ((r g).mult : L)) ∧ Continuous (fun g : G ↦ (r g).parity)
/-- **Continuity Preservation**: for open index-$2$ $H \le G$, `r` is continuous iff `ρ` and `ν`
are continuous. -/
theorem isContinuousCHTHom_iff_of_isOpen {G L : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Field L] [TopologicalSpace L] [IsTopologicalRing L] {n : ℕ}
    {H : Subgroup G} (hH : H.index = 2) (hopen : IsOpen (H : Set G)) {c : G} (hc : c ∉ H)
    (ν : G →* Lˣ) (r : G →* CHTGroup (Fin n) L) (hr : IsCHTExtension H r)
    (hν : ∀ σ : H, CHTGroup.multiplier (r σ.1) = ν σ.1) :
    let hpar : ∀ σ : H, (r σ.1).parity = false := fun σ ↦
      ((isCHTExtension_iff hH hc r).mp hr).1 σ.1 σ.2
    IsContinuousCHTHom r ↔
      Continuous (fun σ : H ↦ (restrictEvenGLHom r hpar σ : Matrix (Fin n) (Fin n) L)) ∧
      Continuous (fun g : G ↦ (ν g : L)) := by
  intro hpar
  have hopenC : IsOpen ((H : Set G)ᶜ) := (H.isClosed_of_isOpen hopen).isOpen_compl
  let ε := chtSign c ν r
  have hεsq : ε * ε = 1 := by
    rcases chtSign_eq_one_or_neg_one hH c ν r hν with h | h <;> simp [ε, h]
  have hpar_odd : ∀ {x : G}, x ∉ H → (r x).parity = true := fun {x} hx ↦ by
    have hxprod : x = (x * c⁻¹) * c := by group
    rw [hxprod, map_mul, CHTGroup.mul_parity,
      hpar ⟨x * c⁻¹, (indexTwo_mem_or_mul_inv_mem hH hc x).resolve_left hx⟩,
      ((isCHTExtension_iff hH hc r).mp hr).2]; rfl
  have hmult_odd : ∀ {x : G}, x ∉ H → ((r x).mult : L) = -((ε : L) * (ν x : L)) := fun {x} hx ↦ by
    have hm := DFunLike.congr_fun
      (chtHomOfPolarized_multiplier H hH hc ν ε _ _ (polarizedOfCHTHom hH hc ν r hr hν)) x
    rw [chtHomOfPolarized_polarizedOfCHTHom hH hc ν r hr hν, MonoidHom.comp_apply,
      MonoidHom.mul_apply, quadParityChar_of_notMem H hH ε hεsq hx, CHTGroup.multiplier_apply,
      hpar_odd hx] at hm
    simpa [mul_comm] using congrArg (fun u : Lˣ ↦ -(u : L)) hm
  refine ⟨fun ⟨hmat, hmult, _⟩ ↦ ⟨hmat.comp continuous_subtype_val,
    continuous_iff_continuousAt.mpr fun g ↦ ?_⟩, fun ⟨hρ, hνc⟩ ↦ ?_⟩
  · by_cases hg : g ∈ H
    · refine hmult.continuousAt.congr (Filter.eventually_of_mem (hopen.mem_nhds hg) fun x hx ↦ ?_)
      dsimp only; rw [CHTGroup.mult_eq_of_multiplier (r x), hpar ⟨x, hx⟩, hν ⟨x, hx⟩]; rfl
    · refine ((continuous_const (y := -(ε : L))).mul hmult).continuousAt.congr
        (Filter.eventually_of_mem (hopenC.mem_nhds hg) fun x hx ↦ ?_)
      change -(ε : L) * ((r x).mult : L) = (ν x : L); rw [hmult_odd hx]
      have hε2 : (ε : L) * (ε : L) = 1 := by rw [← Units.val_mul, hεsq, Units.val_one]
      rw [neg_mul_neg, ← mul_assoc, hε2, one_mul]
  · have hpar_cont : Continuous (fun g : G ↦ (r g).parity) := by
      classical
      rw [continuous_def]; intro s _
      rw [show (fun g : G ↦ (r g).parity) ⁻¹' s = (if false ∈ s then (H : Set G) else ∅) ∪
          (if true ∈ s then (H : Set G)ᶜ else ∅) from Set.ext fun g ↦ by
            by_cases hg : g ∈ H <;> [simp [hpar ⟨g, hg⟩, hg]; simp [hpar_odd hg, hg]]]
      refine IsOpen.union ?_ ?_ <;> split_ifs <;>
        first | exact hopen | exact hopenC | exact isOpen_empty
    have hmat_on : ContinuousOn (fun g : G ↦ ((r g).mat : Matrix (Fin n) (Fin n) L)) (H : Set G) :=
      continuousOn_iff_continuous_domRestrict.mpr hρ
    refine ⟨continuous_iff_continuousAt.mpr fun g ↦ ?_, continuous_iff_continuousAt.mpr fun g ↦ ?_,
      hpar_cont⟩
    · by_cases hg : g ∈ H
      · exact hmat_on.continuousAt (hopen.mem_nhds hg)
      · have hg' := (indexTwo_mem_or_mul_inv_mem hH hc g).resolve_left hg
        refine ((ContinuousAt.comp (f := fun x : G ↦ x * c⁻¹)
          (hmat_on.continuousAt (hopen.mem_nhds hg'))
          (continuous_mul_const c⁻¹).continuousAt).mul
            (continuousAt_const (y := ((r c).mat : Matrix (Fin n) (Fin n) L)))).congr
          (Filter.eventually_of_mem ((hopen.preimage (continuous_mul_const c⁻¹)).mem_nhds hg')
            fun x hx ↦ ?_)
        have h1 : r x = r (x * c⁻¹) * r c := by rw [← map_mul]; congr 1; group
        exact (congrArg Units.val (show (r x).mat = (r (x * c⁻¹)).mat * (r c).mat by
          rw [h1, CHTGroup.mul_mat, hpar ⟨x * c⁻¹, hx⟩]; simp)).symm
    · by_cases hg : g ∈ H
      · refine hνc.continuousAt.congr (Filter.eventually_of_mem (hopen.mem_nhds hg) fun x hx ↦ ?_)
        dsimp only; rw [CHTGroup.mult_eq_of_multiplier (r x), hpar ⟨x, hx⟩, hν ⟨x, hx⟩]; rfl
      · refine ((continuous_const (y := (ε : L))).mul hνc).neg.continuousAt.congr
          (Filter.eventually_of_mem (hopenC.mem_nhds hg) fun x hx ↦ ?_)
        exact (hmult_odd hx).symm
/-- Automatic continuity transport from a finite-dimensional Hausdorff $\mathbb{Q}_\ell$-algebra
$L$ to $\overline{\mathbb{Q}}_\ell$. -/
theorem isContinuousCHTHom_scalarExtend_padicAlgCl {G L : Type*} [Group G] [TopologicalSpace G]
    (ℓ : ℕ) [Fact ℓ.Prime] [CommRing L] [Algebra ℚ_[ℓ] L] [TopologicalSpace L]
    [IsTopologicalAddGroup L] [ContinuousSMul ℚ_[ℓ] L] [T2Space L] [FiniteDimensional ℚ_[ℓ] L]
    {i_L : L →+* PadicAlgCl ℓ}
    (hi_alg : ∀ c : ℚ_[ℓ], i_L (algebraMap ℚ_[ℓ] L c) = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c)
    {n : ℕ} {r_L : G →* CHTGroup (Fin n) L} (hr : IsContinuousCHTHom r_L) :
    IsContinuousCHTHom ((CHTGroup.map i_L).comp r_L) := by
  have hi := continuous_ringHom_padicAlgCl_of_finiteDimensional ℓ i_L hi_alg
  exact ⟨(continuous_matrix_iff_continuous_entrywise _).mpr fun i j ↦
    hi.comp ((continuous_matrix_iff_continuous_entrywise _).mp hr.1 i j),
    hi.comp hr.2.1, hr.2.2⟩
private lemma fromBlocks_cht_mul {m : Type*} [DecidableEq m] [Fintype m] {R : Type*} [CommRing R]
    (x y : CHTGroup m R) :
    let toMat : CHTGroup m R → Matrix (m ⊕ m) (m ⊕ m) R := fun z ↦
      if z.parity then
        Matrix.fromBlocks 0 z.mat.val ((z.mult : R) • (glInvTranspose m R z.mat).val) 0
      else Matrix.fromBlocks z.mat.val 0 0 ((z.mult : R) • (glInvTranspose m R z.mat).val)
    toMat (x * y) = toMat x * toMat y := by
  intro toMat
  have hθ : ∀ g₁ g₂ : GL m R, (glInvTranspose m R (g₁ * g₂)).val =
      (glInvTranspose m R g₁).val * (glInvTranspose m R g₂).val := fun g₁ g₂ ↦
    congrArg Units.val (map_mul (glInvTranspose m R) g₁ g₂)
  rcases x with ⟨g₁, μ₁, b₁⟩; rcases y with ⟨g₂, μ₂, b₂⟩
  have h2 : ((μ₂ : R) * (μ₁ : R)) • ((glInvTranspose m R g₁).val *
      ((glInvTranspose m R (GeneralLinearGroup.scalar m μ₂)).val *
        (glInvTranspose m R (glInvTranspose m R g₂)).val)) =
      (μ₁ : R) • ((glInvTranspose m R g₁).val * g₂.val) := by
    simp only [glInvTranspose_scalar, glInvTranspose_glInvTranspose, val_scalar_mul_mat,
      Matrix.mul_smul, smul_smul]; congr 1
    rw [mul_comm (μ₂ : R) (μ₁ : R), mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      mul_one]
  cases b₁ <;> cases b₂ <;> simp only [toMat, CHTGroup.mul_parity, CHTGroup.mul_mat,
    CHTGroup.mul_mult, Bool.false_bne, Bool.bne_false, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Units.val_mul, hθ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero,
    mul_comm (μ₁ : R) (μ₂ : R)]
  · exact congrArg₂ (Matrix.fromBlocks 0 · · 0) (by rw [val_scalar_mul_mat, Matrix.mul_smul]) h2
  · exact congrArg₂ (Matrix.fromBlocks · 0 0 ·) (by rw [val_scalar_mul_mat, Matrix.mul_smul]) h2
/-- Canonical faithful $2n$-dimensional doubling homomorphism $\mathcal{G}_n(R) \to
\mathrm{GL}_{2n}(R)$. -/
def chtToDoubleGL (m : Type*) [DecidableEq m] [Fintype m] (R : Type*) [CommRing R] :
    CHTGroup m R →* GL (m ⊕ m) R :=
  let toMat : CHTGroup m R → Matrix (m ⊕ m) (m ⊕ m) R := fun z ↦
    if z.parity then
      Matrix.fromBlocks 0 z.mat.val ((z.mult : R) • (glInvTranspose m R z.mat).val) 0
    else Matrix.fromBlocks z.mat.val 0 0 ((z.mult : R) • (glInvTranspose m R z.mat).val)
  have h1 : toMat 1 = 1 := by simp [toMat, Matrix.fromBlocks_one]
  { toFun x := ⟨toMat x, toMat x⁻¹,
      (fromBlocks_cht_mul x x⁻¹).symm.trans (by rw [mul_inv_cancel]; exact h1),
      (fromBlocks_cht_mul x⁻¹ x).symm.trans (by rw [inv_mul_cancel]; exact h1)⟩
    map_one' := Units.ext h1, map_mul' x y := Units.ext (fromBlocks_cht_mul x y) }
/-- Block formula for `chtToDoubleGL` on even elements. -/
@[simp] theorem chtToDoubleGL_of_parity_false {m R : Type*} [DecidableEq m] [Fintype m]
    [CommRing R] {x : CHTGroup m R} (hx : x.parity = false) :
    (chtToDoubleGL m R x : Matrix (m ⊕ m) (m ⊕ m) R) =
      Matrix.fromBlocks x.mat.val 0 0 ((x.mult : R) • (glInvTranspose m R x.mat).val) := by
  simp [chtToDoubleGL, hx]
/-- Linear representation on `(ι → k)` attached to `ρ : G →* GL ι k`. -/
@[expose] def glSumToLinRep {G k ι : Type*} [Group G] [CommRing k] [DecidableEq ι] [Fintype ι]
    (ρ : G →* GL ι k) : Representation k G (ι → k) where
  toFun g := Matrix.toLin' (ρ g : Matrix ι ι k)
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Matrix.toLin'_mul]

section SemisimpleInertiaCharpoly
variable {G L : Type*} [Group G] [Field L] {n : ℕ}
/-- Semisimplicity of `ρ`, `ρ^c`, and `ρ^∨ ⊗ ν|_H` are mutually equivalent for any CHT extension. -/
theorem isSemisimple_conj_and_dual_of_chtHom {H : Subgroup G} (hH : H.index = 2) {c : G}
    (hc : c ∉ H) (ν : G →* Lˣ) (r : G →* CHTGroup (Fin n) L) (hr : IsCHTExtension H r)
    (hν : ∀ σ : H, CHTGroup.multiplier (r σ.1) = ν σ.1) :
    let hpar : ∀ σ : H, (r σ.1).parity = false := fun σ ↦
      ((isCHTExtension_iff hH hc r).mp hr).1 σ.1 σ.2
    let ρ := restrictEvenGLHom r hpar
    ((matrixToLinRep ρ).IsSemisimpleRepresentation ↔
      (matrixToLinRep (ρ.comp (conjByIndexTwo H hH c).toMonoidHom)).IsSemisimpleRepresentation) ∧
    ((matrixToLinRep ρ).IsSemisimpleRepresentation ↔
      (Representation.charTwist (ν.comp H.subtype)
        (matrixToLinRep ρ).dual).IsSemisimpleRepresentation) := by
  intro hpar ρ
  have h1 : (matrixToLinRep ρ).IsSemisimpleRepresentation ↔
      (matrixToLinRep (ρ.comp (conjByIndexTwo H hH c).toMonoidHom)).IsSemisimpleRepresentation := by
    rw [show matrixToLinRep (ρ.comp (conjByIndexTwo H hH c).toMonoidHom) =
        (matrixToLinRep ρ).comp (conjByIndexTwo H hH c).toMonoidHom by ext; rfl]
    exact (Representation.isSemisimpleRepresentation_comp_mulEquiv_iff
      (conjByIndexTwo H hH c) (matrixToLinRep ρ)).symm
  obtain ⟨e⟩ := (polarized_matrix_bilin_equiv_iff (conjByIndexTwo H hH c).toMonoidHom
    (ν.comp H.subtype) ρ).2.2.mp ⟨(r c).mat⁻¹, isMatrixPolarized_of_chtHom hH hc ν r hr hν⟩
  exact ⟨h1, h1.trans e.isSemisimpleRepresentation_iff⟩
/-- **Clifford--Maschke Semisimplicity Equivalence**: for `(2 : L) ≠ 0`, `chtToDoubleGL ∘ r` is
semisimple iff `restrictEvenGLHom r` is semisimple. -/
theorem isSemisimple_chtToDoubleGL_iff (h2 : (2 : L) ≠ 0) {H : Subgroup G} (hH : H.index = 2)
    {c : G} (hc : c ∉ H) (ν : G →* Lˣ) (r : G →* CHTGroup (Fin n) L) (hr : IsCHTExtension H r)
    (hν : ∀ σ : H, CHTGroup.multiplier (r σ.1) = ν σ.1) :
    let hpar : ∀ σ : H, (r σ.1).parity = false := fun σ ↦
      ((isCHTExtension_iff hH hc r).mp hr).1 σ.1 σ.2
    (glSumToLinRep ((chtToDoubleGL (Fin n) L).comp r)).IsSemisimpleRepresentation ↔
      (matrixToLinRep (restrictEvenGLHom r hpar)).IsSemisimpleRepresentation := by
  intro hpar; let ρ := restrictEvenGLHom r hpar
  let ρ2 := glSumToLinRep ((chtToDoubleGL (Fin n) L).comp r)
  have _ : H.Normal := indexTwo_normal hH
  let ρ_dualMat : H →* GL (Fin n) L :=
    { toFun σ := GeneralLinearGroup.scalar (Fin n) (ν σ.1) * glInvTranspose (Fin n) L (ρ σ)
      map_one' := by simp
      map_mul' σ₁ σ₂ := by
        simp only [Subgroup.coe_mul, map_mul]
        rw [mul_assoc, ← mul_assoc (GeneralLinearGroup.scalar (Fin n) (ν σ₂.1)),
          GeneralLinearGroup.scalar_commute (ν σ₂.1), mul_assoc, ← mul_assoc] }
  have hprod_equiv : ((matrixToLinRep ρ).prod (matrixToLinRep ρ_dualMat)).Equiv
      (ρ2.comp H.subtype) :=
    Representation.Equiv.mk (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) L L).symm
      fun σ ↦ LinearMap.ext fun p ↦ funext fun x ↦ by
        have hσ_mult : (r σ.1).mult = ν σ.1 := by
          rw [CHTGroup.mult_eq_of_multiplier (r σ.1), hpar σ, hν σ]; rfl
        rcases x with i | i
        · change ((r σ.1).mat.val *ᵥ p.1) i =
            ((chtToDoubleGL (Fin n) L (r σ.1)).val *ᵥ Sum.elim p.1 p.2) (Sum.inl i)
          rw [chtToDoubleGL_of_parity_false (hpar σ), Matrix.fromBlocks_mulVec]; simp
        · change ((GeneralLinearGroup.scalar (Fin n) (ν σ.1) *
              glInvTranspose (Fin n) L (r σ.1).mat).val *ᵥ p.2) i =
            ((chtToDoubleGL (Fin n) L (r σ.1)).val *ᵥ Sum.elim p.1 p.2) (Sum.inr i)
          rw [chtToDoubleGL_of_parity_false (hpar σ), Matrix.fromBlocks_mulVec, hσ_mult,
            Units.val_mul, val_scalar_mul_mat]; simp
  have hdual_conj : (matrixToLinRep ρ_dualMat).Equiv
      (matrixToLinRep (ρ.comp (conjByIndexTwo H hH c).toMonoidHom)) := by
    let eA : (Fin n → L) ≃ₗ[L] (Fin n → L) :=
      LinearEquiv.ofLinearMap (Matrix.toLin' (r c).mat.val) (Matrix.toLin' ((r c).mat⁻¹).val)
        (LinearMap.ext fun v ↦ by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec])
        (LinearMap.ext fun v ↦ by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec])
    have hpol := polarizedOfCHTHom hH hc ν r hr hν
    exact Representation.Equiv.mk eA fun σ ↦ LinearMap.ext fun v ↦ by
      change (r c).mat.val *ᵥ ((ρ_dualMat σ).val *ᵥ v) =
        (ρ (conjByIndexTwo H hH c σ)).val *ᵥ ((r c).mat.val *ᵥ v)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hpol.2.1 σ, ← Units.val_mul,
        ← Units.val_mul, inv_mul_cancel_right]
      congr 1; apply congrArg Units.val
      change (r c).mat * (GeneralLinearGroup.scalar (Fin n) (ν σ.1) *
        glInvTranspose (Fin n) L (ρ σ)) = _
      rw [← mul_assoc, GeneralLinearGroup.scalar_commute]
  refine ⟨fun hss2 ↦ ?_, fun hss ↦ ?_⟩
  · have _ : ρ2.IsSemisimpleRepresentation := hss2
    have hprod_ss := hprod_equiv.isSemisimpleRepresentation_iff.mpr
      (Representation.isSemisimpleRepresentation_comp_subtype_of_normal ρ2 H)
    let f : Representation.IntertwiningMap ((matrixToLinRep ρ).prod (matrixToLinRep ρ_dualMat))
        (matrixToLinRep ρ) := ⟨LinearMap.fst L (Fin n → L) (Fin n → L), fun _ ↦ rfl⟩
    exact hprod_ss.of_surjective f fun v ↦ ⟨(v, 0), rfl⟩
  · have hdual_ss := hdual_conj.isSemisimpleRepresentation_iff.mpr
      ((isSemisimple_conj_and_dual_of_chtHom hH hc ν r hr hν).1.mp hss)
    exact Representation.isSemisimpleRepresentation_of_comp_subtype_of_index_ne_zero ρ2 H
      (by rw [hH]; exact_mod_cast h2)
      (hprod_equiv.isSemisimpleRepresentation_iff.mp (hss.prod hdual_ss))
/-- Characteristic-zero scalar-extension semisimplicity preservation for $\mathcal{G}_n$-homs. -/
theorem isSemisimple_chtHom_scalarExtend_iff [CharZero L] {K : Type*} [Field K] (i_L : L →+* K)
    {H : Subgroup G} (r : G →* CHTGroup (Fin n) L) (hpar : ∀ σ : H, (r σ.1).parity = false) :
    (matrixToLinRep
        (restrictEvenGLHom ((CHTGroup.map i_L).comp r) hpar)).IsSemisimpleRepresentation ↔
      (matrixToLinRep (restrictEvenGLHom r hpar)).IsSemisimpleRepresentation := by
  rw [show restrictEvenGLHom ((CHTGroup.map i_L).comp r) hpar =
      scalarExtendGLRep i_L (restrictEvenGLHom r hpar) from MonoidHom.ext fun _ ↦ rfl]
  exact isSemisimpleRepresentation_scalarExtendGLRep_iff i_L (restrictEvenGLHom r hpar)
/-- **Conjugate-Self-Dual Reversed Frobenius Characteristic Polynomial Law**:
$\det(I_n - X \rho(c \sigma c^{-1})) = \det(I_n - X \nu(\sigma) \rho(\sigma)^{-1}) =
\mathrm{dualEulerPoly}_n(\nu(\sigma), \det(I_n - X \rho(\sigma)))$. -/
theorem charpolyRev_conjByIndexTwo_of_chtHom {H : Subgroup G} (hH : H.index = 2) {c : G}
    (hc : c ∉ H) (ν : G →* Lˣ) (r : G →* CHTGroup (Fin n) L) (hr : IsCHTExtension H r)
    (hν : ∀ σ : H, CHTGroup.multiplier (r σ.1) = ν σ.1) (σ : H) :
    let hpar : ∀ τ : H, (r τ.1).parity = false := fun τ ↦
      ((isCHTExtension_iff hH hc r).mp hr).1 τ.1 τ.2
    let ρ := restrictEvenGLHom r hpar
    ((ρ (conjByIndexTwo H hH c σ) : Matrix (Fin n) (Fin n) L).charpolyRev =
        ((ν σ.1 : L) • ((ρ σ)⁻¹).val).charpolyRev) ∧
    ((ρ (conjByIndexTwo H hH c σ) : Matrix (Fin n) (Fin n) L).charpolyRev =
        PaperLib.dualEulerPoly n (ν σ.1 : L) ((ρ σ : Matrix (Fin n) (Fin n) L).charpolyRev)) ∧
    ((ρ (conjByIndexTwo H hH c σ) : Matrix (Fin n) (Fin n) L).charpolyRev =
        CaraianiLocalGlobal.dualEulerPoly n (ν σ.1 : L)
          ((ρ σ : Matrix (Fin n) (Fin n) L).charpolyRev)) := by
  intro hpar ρ
  have hpol := (isPolarizedMatrixExtension_iff_matrix H hH c ν (chtSign c ν r) ρ (r c).mat).mp
    (polarizedOfCHTHom hH hc ν r hr hν)
  have hfirst : (ρ (conjByIndexTwo H hH c σ) : Matrix (Fin n) (Fin n) L).charpolyRev =
      ((ν σ.1 : L) • ((ρ σ)⁻¹).val).charpolyRev := by
    rw [hpol.2.1 σ, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.charpolyRev_mul_comm,
      ← Matrix.mul_assoc, gl_val_inv_mul, Matrix.one_mul, ← Matrix.transpose_smul,
      Matrix.charpolyRev_transpose]
  have hrhs_scale : ((ν σ.1 : L) • ((ρ σ)⁻¹).val).charpolyRev =
      (((ρ σ)⁻¹).val.charpolyRev).comp (C (ν σ.1 : L) * X) := by
    let M := ((ρ σ)⁻¹).val
    have hdet := (Polynomial.eval₂RingHom C (C (ν σ.1 : L) * X)).map_det
      (1 - (X : L[X]) • M.map C)
    change M.charpolyRev.comp (C (ν σ.1 : L) * X) =
      ((1 - (X : L[X]) • M.map C).map (Polynomial.eval₂RingHom C (C (ν σ.1 : L) * X))).det at hdet
    rw [hdet, Matrix.charpolyRev]; congr 1; refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul, coe_eval₂RingHom, eval₂_sub, eval₂_one, eval₂_mul, eval₂_X,
        eval₂_C, map_mul]; ring
    · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, zero_sub, coe_eval₂RingHom, eval₂_neg, eval₂_mul, eval₂_X, eval₂_C, map_mul]
      ring
  have hinv_refl : ((ρ σ)⁻¹).val.charpolyRev =
      C (((ρ σ : Matrix (Fin n) (Fin n) L).charpolyRev).coeff n)⁻¹ *
        ((ρ σ : Matrix (Fin n) (Fin n) L).charpolyRev).reflect n := by
    let g := ρ σ; let gX : GL (Fin n) L[X] := GeneralLinearGroup.map C g
    have hdet := congrArg Matrix.det
      (show gX.val * (1 - (X : L[X]) • (gX⁻¹).val) = gX.val - (X : L[X]) • 1 by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Units.mul_inv])
    have hdet_gX : gX.val.det = C g.val.det := (RingHom.map_det C g.val).symm
    have hrhs_det : (gX.val - (X : L[X]) • (1 : Matrix (Fin n) (Fin n) L[X])).det =
        (-1 : L[X]) ^ n * g.val.charpoly := by
      rw [show gX.val - (X : L[X]) • (1 : Matrix (Fin n) (Fin n) L[X]) =
          -(Matrix.scalar (Fin n) X - g.val.map C) from Matrix.ext fun i j ↦ by
            by_cases hij : i = j <;> simp [gX, hij], Matrix.det_neg, Fintype.card_fin]; rfl
    rw [Matrix.det_mul, hdet_gX, hrhs_det] at hdet
    have hcard := Matrix.coeff_charpolyRev_card g.val; rw [Fintype.card_fin] at hcard
    have hcoeff_mul : C (g.val.charpolyRev.coeff n) * (g⁻¹).val.charpolyRev =
        g.val.charpolyRev.reflect n := by
      rw [hcard, map_mul, map_pow, map_neg, map_one, mul_assoc]
      change (-1 : L[X]) ^ n * (C g.val.det * (1 - (X : L[X]) • (gX⁻¹).val).det) = _
      rw [hdet, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
        reflect_charpolyRev_matrix]
    have hc_ne : g.val.charpolyRev.coeff n ≠ 0 := by
      rw [hcard]; exact mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
        ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
    have hmul := congrArg (fun Q : L[X] ↦ C (g.val.charpolyRev.coeff n)⁻¹ * Q) hcoeff_mul
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at hmul
  have hsecond : (ρ (conjByIndexTwo H hH c σ) : Matrix (Fin n) (Fin n) L).charpolyRev =
      PaperLib.dualEulerPoly n (ν σ.1 : L) ((ρ σ : Matrix (Fin n) (Fin n) L).charpolyRev) := by
    rw [hfirst, hrhs_scale, hinv_refl, PaperLib.dualEulerPoly_def]
  exact ⟨hfirst, hsecond, hsecond⟩
/-- Trace, determinant, and pseudorepresentation trace conjugate-self-duality extracted from
`r : G →* CHTGroup (Fin n) L`. -/
theorem trace_det_and_pseudorep_conjByIndexTwo_of_chtHom {H : Subgroup G} (hH : H.index = 2)
    {c : G} (hc : c ∉ H) (ν : G →* Lˣ) (r : G →* CHTGroup (Fin n) L) (hr : IsCHTExtension H r)
    (hν : ∀ σ : H, CHTGroup.multiplier (r σ.1) = ν σ.1) (σ : H) :
    let hpar : ∀ τ : H, (r τ.1).parity = false := fun τ ↦
      ((isCHTExtension_iff hH hc r).mp hr).1 τ.1 τ.2
    let ρ := restrictEvenGLHom r hpar
    Matrix.trace (ρ (conjByIndexTwo H hH c σ) : Matrix (Fin n) (Fin n) L) =
        (ν σ.1 : L) * Matrix.trace ((ρ σ)⁻¹).val ∧
      Matrix.det (ρ (conjByIndexTwo H hH c σ) : Matrix (Fin n) (Fin n) L) *
          Matrix.det (ρ σ : Matrix (Fin n) (Fin n) L) = (ν σ.1 : L) ^ n ∧
      (glMonoidAlgebraPseudorep ρ).trace (MonoidAlgebra.single (conjByIndexTwo H hH c σ) 1) =
        (ν σ.1 : L) * (glMonoidAlgebraPseudorep ρ).trace (MonoidAlgebra.single σ⁻¹ 1) := by
  intro hpar ρ
  have hpol := (isPolarizedMatrixExtension_iff_matrix H hH c ν (chtSign c ν r) ρ (r c).mat).mp
    (polarizedOfCHTHom hH hc ν r hr hν)
  have hmat : (ρ (conjByIndexTwo H hH c σ) : Matrix (Fin n) (Fin n) L) =
      (r c).mat.val * ((ν σ.1 : L) • ((ρ σ)⁻¹).valᵀ) * ((r c).mat⁻¹).val := by
    rw [hpol.2.1 σ, Matrix.mul_smul, Matrix.smul_mul]
  have htr : Matrix.trace (ρ (conjByIndexTwo H hH c σ) : Matrix (Fin n) (Fin n) L) =
      (ν σ.1 : L) * Matrix.trace ((ρ σ)⁻¹).val := by
    rw [hmat, Matrix.trace_mul_comm, ← Matrix.mul_assoc, gl_val_inv_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_transpose]
  refine ⟨htr, ?_, by rw [glMonoidAlgebraPseudorep_trace_single,
    glMonoidAlgebraPseudorep_trace_single, one_mul, one_mul, map_inv]; exact htr⟩
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose]
  have hdetA : ((r c).mat).val.det * (((r c).mat⁻¹).val).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hdetρ : (((ρ σ)⁻¹).val).det * (ρ σ).val.det = 1 := by
    rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  rw [show ((r c).mat).val.det * ((ν σ.1 : L) ^ n * (((ρ σ)⁻¹).val).det) *
      (((r c).mat⁻¹).val).det * (ρ σ).val.det = (ν σ.1 : L) ^ n *
      (((r c).mat).val.det * (((r c).mat⁻¹).val).det) *
      ((((ρ σ)⁻¹).val).det * (ρ σ).val.det) by ring, hdetA, hdetρ, mul_one, mul_one]
end SemisimpleInertiaCharpoly
section InertiaPreservation
variable {G L : Type*} [Group G] [CommRing L] {n : ℕ}
/-- **Unramified Inertia Vanishing**: for $I \le H$, $I \le \ker r$ iff $I$ acts trivially on both
$\rho$ and $\nu$. -/
theorem subgroup_le_ker_chtHom_iff {H : Subgroup G} (ν : G →* Lˣ) (r : G →* CHTGroup (Fin n) L)
    (hpar : ∀ σ : H, (r σ.1).parity = false)
    (hν : ∀ σ : H, CHTGroup.multiplier (r σ.1) = ν σ.1) {I : Subgroup G} (hIH : I ≤ H) :
    I ≤ r.ker ↔ I.subgroupOf H ≤ (restrictEvenGLHom r hpar).ker ∧ I ≤ ν.ker := by
  refine ⟨fun hI ↦ ⟨fun σ hσ ↦ ?_, fun g hg ↦ ?_⟩, fun ⟨hρ, hνI⟩ g hg ↦ ?_⟩
  · have h1 : r σ.1 = 1 := hI hσ; change (r σ.1).mat = 1; rw [h1]; rfl
  · have h1 : r g = 1 := hI hg; change ν g = 1; rw [← hν ⟨g, hIH hg⟩, h1, map_one]
  · have hgH := hIH hg
    exact CHTGroup.ext (hρ (show (⟨g, hgH⟩ : H) ∈ I.subgroupOf H from hg))
      (by rw [CHTGroup.mult_eq_of_multiplier (r g), hpar ⟨g, hgH⟩, hν ⟨g, hgH⟩]; exact hνI hg)
      (hpar ⟨g, hgH⟩)
/-- **Conjugate-Place Unramified Transport**: if $I \le \ker r$, then $c I c^{-1} \le \ker r$ and
acts trivially on $\rho$. -/
theorem conj_subgroup_le_ker_of_chtHom {H : Subgroup G} (c : G) (r : G →* CHTGroup (Fin n) L)
    (hpar : ∀ σ : H, (r σ.1).parity = false) {I : Subgroup G} (hI : I ≤ r.ker) :
    I.map (MulAut.conj c).toMonoidHom ≤ r.ker ∧
      (I.map (MulAut.conj c).toMonoidHom).subgroupOf H ≤ (restrictEvenGLHom r hpar).ker := by
  have h1 : I.map (MulAut.conj c).toMonoidHom ≤ r.ker := by
    rintro _ ⟨g, hg, rfl⟩; change r (c * g * c⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hI hg, mul_one, mul_inv_cancel]
  exact ⟨h1, fun σ hσ ↦ by have hker : r σ.1 = 1 := h1 hσ; change (r σ.1).mat = 1; rw [hker]; rfl⟩
end InertiaPreservation
end PreservationUnderCHTExtension

/-! ### 4. Conjugacy Invariance, CHT Lemma 2.1.2 Sign Rigidity, and Residual Polarized Lifting -/
section SignRigidityAndDeformation
section ConjugationAPI
variable {G L : Type*} [Group G] [CommRing L] {n : ℕ}
/-- Conjugation of `r : G →* CHTGroup (Fin n) L` by `CHTGroup.ofGL g`. -/
@[expose] def conjCHTByGL (g : GL (Fin n) L) (r : G →* CHTGroup (Fin n) L) :
    G →* CHTGroup (Fin n) L := (MulAut.conj (CHTGroup.ofGL g)).toMonoidHom.comp r
/-- `conjCHTByGL` preserves `evenSubgroup`. -/
@[simp] theorem conjCHTByGL_evenSubgroup (g : GL (Fin n) L) (r : G →* CHTGroup (Fin n) L) :
    evenSubgroup (conjCHTByGL g r) = evenSubgroup r := by
  ext γ; rw [mem_evenSubgroup_iff, mem_evenSubgroup_iff]
  change (CHTGroup.ofGL g * r γ * (CHTGroup.ofGL g)⁻¹).parity = false ↔ (r γ).parity = false; simp
/-- `conjCHTByGL` preserves `CHTGroup.multiplier` identically. -/
@[simp] theorem conjCHTByGL_multiplier (g : GL (Fin n) L) (r : G →* CHTGroup (Fin n) L) (γ : G) :
    CHTGroup.multiplier (conjCHTByGL g r γ) = CHTGroup.multiplier (r γ) := by
  change CHTGroup.multiplier (CHTGroup.ofGL g * r γ * (CHTGroup.ofGL g)⁻¹) = _; simp
/-- **Unconditional `GL_n(L)`-Conjugacy Invariance of the Sign $\varepsilon$**. -/
@[simp] theorem conjCHTByGL_chtSign (c : G) (ν : G →* Lˣ) (g : GL (Fin n) L)
    (r : G →* CHTGroup (Fin n) L) : chtSign c ν (conjCHTByGL g r) = chtSign c ν r := by
  simp [chtSign]
/-- On even elements, `conjCHTByGL g r` conjugates the matrix component by $g$. -/
theorem conjCHTByGL_mat_of_mem (g : GL (Fin n) L) (r : G →* CHTGroup (Fin n) L) {γ : G}
    (hγ : (r γ).parity = false) : (conjCHTByGL g r γ).mat = g * (r γ).mat * g⁻¹ := by
  change (CHTGroup.ofGL g * r γ * (CHTGroup.ofGL g)⁻¹).mat = _
  rw [← map_inv CHTGroup.ofGL]; simp [hγ]
/-- On odd elements, `conjCHTByGL g r` sends the polarization matrix $A$ to $g A g^T$. -/
theorem conjCHTByGL_mat_of_notMem (g : GL (Fin n) L) (r : G →* CHTGroup (Fin n) L) {γ : G}
    (hγ : (r γ).parity = true) :
    ((conjCHTByGL g r γ).mat : Matrix (Fin n) (Fin n) L) = g.val * (r γ).mat.val * g.valᵀ := by
  change ((CHTGroup.ofGL g * r γ * (CHTGroup.ofGL g)⁻¹).mat : Matrix (Fin n) (Fin n) L) = _
  rw [← map_inv CHTGroup.ofGL]
  simp only [CHTGroup.mul_mat, CHTGroup.mul_parity, CHTGroup.ofGL_parity, CHTGroup.ofGL_mat,
    CHTGroup.ofGL_mult, hγ, Bool.false_bne, Bool.false_eq_true, ↓reduceIte, map_one, one_mul,
    Units.val_mul, val_glInvTranspose, inv_inv]
end ConjugationAPI
/-- **Schur's Lemma**: over algebraically closed $L$ with $0 < n$, irreducible `ρ` has scalar
centralizer. -/
theorem hasScalarCentralizer_of_isIrreducible {H L : Type*} [Group H] [Field L] [IsAlgClosed L]
    {n : ℕ} [NeZero n] {ρ : H →* GL (Fin n) L} (hirr : (matrixToLinRep ρ).IsIrreducible) :
    HasScalarCentralizer ρ := by
  have hsimp := (Representation.irreducible_iff_isSimpleModule_asModule (matrixToLinRep ρ)).mp hirr
  rw [hasScalarCentralizer_iff]; intro X hX
  let T : Module.End L (Fin n → L) := Matrix.toLin' X
  have _ : Nontrivial (Fin n → L) := Function.nontrivial
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  let K : Subrepresentation (matrixToLinRep ρ) :=
    { toSubmodule := LinearMap.ker (T - c • LinearMap.id)
      apply_mem_toSubmodule := fun g v hv ↦ by
        rw [LinearMap.mem_ker] at hv ⊢
        have hv' : X *ᵥ v = c • v := sub_eq_zero.mp hv
        change X *ᵥ ((ρ g).val *ᵥ v) - c • ((ρ g).val *ᵥ v) = 0
        rw [Matrix.mulVec_mulVec, ← hX g, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul,
          sub_self] }
  have hne : K.asSubmodule ≠ ⊥ := fun hbot ↦ hc <| (Submodule.eq_bot_iff _).mpr fun v hv ↦ by
    have hv' : (matrixToLinRep ρ).asModuleEquiv.symm v ∈ K.asSubmodule :=
      show v ∈ K.toSubmodule from LinearMap.mem_ker.mpr
        (sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hv))
    rw [hbot, Submodule.mem_bot] at hv'
    exact (matrixToLinRep ρ).asModuleEquiv.symm.injective (hv'.trans (map_zero _).symm)
  have htop : K.asSubmodule = ⊤ := (hsimp.eq_bot_or_eq_top K.asSubmodule).resolve_left hne
  refine ⟨c, Matrix.toLin'.injective <| LinearMap.ext fun v ↦ ?_⟩
  have hv : v ∈ K.toSubmodule := show (matrixToLinRep ρ).asModuleEquiv.symm v ∈ K.asSubmodule from
    htop.symm ▸ trivial
  simpa [T, Matrix.toLin'_apply, Matrix.scalar_apply] using sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
section SignRigidity
variable {G L : Type*} [Group G] [Field L] {n : ℕ} [NeZero n]
/-- **CHT Lemma 2.1.2 / Bellaïche--Chenevier Sign Rigidity** for `HasScalarCentralizer`. -/
theorem exists_scalar_mul_and_chtSign_eq_of_hasScalarCentralizer {H : Subgroup G} (hH : H.index = 2)
    {c : G} (hc : c ∉ H) (ν : G →* Lˣ) (r₁ r₂ : G →* CHTGroup (Fin n) L)
    (hr₁ : IsCHTExtension H r₁) (hr₂ : IsCHTExtension H r₂)
    (hν₁ : ∀ σ : H, CHTGroup.multiplier (r₁ σ.1) = ν σ.1)
    (hν₂ : ∀ σ : H, CHTGroup.multiplier (r₂ σ.1) = ν σ.1)
    (hmat_eq : ∀ σ : H, (r₁ σ.1).mat = (r₂ σ.1).mat)
    (hscal : HasScalarCentralizer
      (restrictEvenGLHom r₁ fun σ ↦ ((isCHTExtension_iff hH hc r₁).mp hr₁).1 σ.1 σ.2)) :
    (∃ μ : Lˣ, (r₂ c).mat = GeneralLinearGroup.scalar (Fin n) μ * (r₁ c).mat) ∧
      CHTGroup.multiplier.comp r₁ = CHTGroup.multiplier.comp r₂ ∧
      chtSign c ν r₁ = chtSign c ν r₂ := by
  have hpar₁ : ∀ σ : H, (r₁ σ.1).parity = false := fun σ ↦
    ((isCHTExtension_iff hH hc r₁).mp hr₁).1 σ.1 σ.2
  have hpar₂ : ∀ σ : H, (r₂ σ.1).parity = false := fun σ ↦
    ((isCHTExtension_iff hH hc r₂).mp hr₂).1 σ.1 σ.2
  let ρ₁ := restrictEvenGLHom r₁ hpar₁
  have hρeq : ρ₁ = restrictEvenGLHom r₂ hpar₂ := MonoidHom.ext hmat_eq
  have hpol₁ : IsPolarizedMatrixExtension H hH c ν (chtSign c ν r₁) ρ₁ (r₁ c).mat :=
    polarizedOfCHTHom hH hc ν r₁ hr₁ hν₁
  have hpol₂ : IsPolarizedMatrixExtension H hH c ν (chtSign c ν r₂) ρ₁ (r₂ c).mat := by
    have h2 := polarizedOfCHTHom hH hc ν r₂ hr₂ hν₂; dsimp only at h2; rwa [← hρeq] at h2
  let A₁ := (r₁ c).mat; let A₂ := (r₂ c).mat
  have hcomm : ∀ σ : H, (ρ₁ σ : Matrix (Fin n) (Fin n) L) * (A₂ * A₁⁻¹).val =
      (A₂ * A₁⁻¹).val * (ρ₁ σ : Matrix (Fin n) (Fin n) L) := fun σ ↦ by
    let τ := (conjByIndexTwo H hH c).symm σ; have hτ := (conjByIndexTwo H hH c).apply_symm_apply σ
    have he1 := hpol₁.2.1 τ; have he2 := hpol₂.2.1 τ; rw [hτ] at he1 he2
    have hconjA : ∀ A : GL (Fin n) L, ρ₁ σ = GeneralLinearGroup.scalar (Fin n) (ν τ.1) * A *
        glInvTranspose (Fin n) L (ρ₁ τ) * A⁻¹ → A⁻¹ * ρ₁ σ * A =
        GeneralLinearGroup.scalar (Fin n) (ν τ.1) * glInvTranspose (Fin n) L (ρ₁ τ) :=
      fun A hA ↦ by rw [hA, GeneralLinearGroup.scalar_commute (ν τ.1) A]; group
    have hm := congrArg (fun u ↦ A₂ * u * A₁⁻¹) ((hconjA A₁ he1).trans (hconjA A₂ he2).symm)
    exact congrArg Units.val ((by group : A₂ * (A₂⁻¹ * ρ₁ σ * A₂) * A₁⁻¹ = ρ₁ σ * (A₂ * A₁⁻¹)).symm
      |>.trans (hm.symm.trans (by group : A₂ * (A₁⁻¹ * ρ₁ σ * A₁) * A₁⁻¹ = (A₂ * A₁⁻¹) * ρ₁ σ)))
  obtain ⟨s, hs⟩ := hasScalarCentralizer_iff.mp hscal (A₂ * A₁⁻¹).val hcomm
  have hgl_ne0 : ∀ g : GL (Fin n) L, g.val ≠ 0 := fun g h0 ↦ by
    have h1 := g.val_inv; rw [h0, Matrix.zero_mul] at h1
    exact zero_ne_one (α := L) (by simpa using congrFun (congrFun h1 0) 0)
  let μ : Lˣ := Units.mk0 s (fun h0 ↦ hgl_ne0 (A₂ * A₁⁻¹) (by rw [hs, h0, map_zero]))
  have hA2 : A₂ = GeneralLinearGroup.scalar (Fin n) μ * A₁ := by
    rw [← (Units.ext hs : A₂ * A₁⁻¹ = GeneralLinearGroup.scalar (Fin n) μ)]; group
  have hsq1 := ((isPolarizedMatrixExtension_iff_matrix H hH c ν (chtSign c ν r₁) ρ₁ A₁).mp
    hpol₁).2.2
  have hsq2 := ((isPolarizedMatrixExtension_iff_matrix H hH c ν (chtSign c ν r₂) ρ₁ A₂).mp
    hpol₂).2.2
  have hcmp : ((-(chtSign c ν r₁ * ν c) : Lˣ) : L) • A₂.val =
      ((-(chtSign c ν r₂ * ν c) : Lˣ) : L) • A₂.val := by
    rw [← hsq2, show A₂.val = (μ : L) • A₁.val by rw [hA2, Units.val_mul, val_scalar_mul_mat],
      Matrix.transpose_smul, Matrix.mul_smul, hsq1, smul_smul, smul_smul, mul_comm]
  have hcoeff : ((-(chtSign c ν r₁ * ν c) : Lˣ) : L) = ((-(chtSign c ν r₂ * ν c) : Lˣ) : L) :=
    sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hcmp, sub_self])).resolve_right (hgl_ne0 A₂))
  have hsign : chtSign c ν r₁ = chtSign c ν r₂ := Units.ext <| mul_right_cancel₀ (ν c).ne_zero
    (by simpa [Units.val_neg, Units.val_mul] using neg_inj.mp hcoeff)
  refine ⟨⟨μ, hA2⟩, MonoidHom.ext fun g ↦ ?_, hsign⟩
  have hm1 := DFunLike.congr_fun
    (chtHomOfPolarized_multiplier H hH hc ν (chtSign c ν r₁) _ _ hpol₁) g
  have hm2 := DFunLike.congr_fun (chtHomOfPolarized_multiplier H hH hc ν (chtSign c ν r₂) _ _
    (polarizedOfCHTHom hH hc ν r₂ hr₂ hν₂)) g
  rw [chtHomOfPolarized_polarizedOfCHTHom hH hc ν r₁ hr₁ hν₁] at hm1
  rw [chtHomOfPolarized_polarizedOfCHTHom hH hc ν r₂ hr₂ hν₂] at hm2; rw [hm1, hm2]; simp [hsign]
/-- **Conjugacy-Class Sign Invariance** for `GL_n(L)`-conjugate reps with scalar centralizer. -/
theorem chtSign_eq_of_conj_hasScalarCentralizer {H : Subgroup G} (hH : H.index = 2) {c : G}
    (hc : c ∉ H) (ν : G →* Lˣ) (g : GL (Fin n) L) (r₁ r₂ : G →* CHTGroup (Fin n) L)
    (hr₁ : IsCHTExtension H r₁) (hr₂ : IsCHTExtension H r₂)
    (hν₁ : ∀ σ : H, CHTGroup.multiplier (r₁ σ.1) = ν σ.1)
    (hν₂ : ∀ σ : H, CHTGroup.multiplier (r₂ σ.1) = ν σ.1)
    (hconj : ∀ σ : H, (r₂ σ.1).mat = g * (r₁ σ.1).mat * g⁻¹)
    (hscal : HasScalarCentralizer
      (restrictEvenGLHom r₁ fun σ ↦ ((isCHTExtension_iff hH hc r₁).mp hr₁).1 σ.1 σ.2)) :
    CHTGroup.multiplier.comp r₁ = CHTGroup.multiplier.comp r₂ ∧
      chtSign c ν r₁ = chtSign c ν r₂ := by
  let r₁' := conjCHTByGL g r₁
  have hr₁' : IsCHTExtension H r₁' := by rw [IsCHTExtension, conjCHTByGL_evenSubgroup]; exact hr₁
  have hν₁' : ∀ σ : H, CHTGroup.multiplier (r₁' σ.1) = ν σ.1 := fun σ ↦ by
    rw [conjCHTByGL_multiplier]; exact hν₁ σ
  have hpar₁ : ∀ σ : H, (r₁ σ.1).parity = false := fun σ ↦
    ((isCHTExtension_iff hH hc r₁).mp hr₁).1 σ.1 σ.2
  have hscal' : HasScalarCentralizer
      (restrictEvenGLHom r₁' fun σ ↦ ((isCHTExtension_iff hH hc r₁').mp hr₁').1 σ.1 σ.2) := by
    rw [hasScalarCentralizer_iff]; intro X hX
    obtain ⟨a, ha⟩ := hasScalarCentralizer_iff.mp hscal (g⁻¹.val * X * g.val) fun σ ↦ by
      have hσ := hX σ
      rw [show (restrictEvenGLHom r₁' (fun τ ↦ ((isCHTExtension_iff hH hc r₁').mp hr₁').1 τ.1
          τ.2) σ : Matrix (Fin n) (Fin n) L) = g.val * (r₁ σ.1).mat.val * g⁻¹.val by
        change (r₁' σ.1).mat.val = _; rw [conjCHTByGL_mat_of_mem g r₁ (hpar₁ σ)]; simp] at hσ
      change (r₁ σ.1).mat.val * (g⁻¹.val * X * g.val) = (g⁻¹.val * X * g.val) * (r₁ σ.1).mat.val
      simpa only [Matrix.mul_assoc, gl_val_inv_mul g, gl_val_mul_inv g, Matrix.one_mul,
        Matrix.mul_one, ← Matrix.mul_assoc g⁻¹.val g.val] using
          congrArg (fun M ↦ g⁻¹.val * M * g.val) hσ
    refine ⟨a, (by simp only [Matrix.mul_assoc, gl_val_mul_inv, Matrix.mul_one,
      ← Matrix.mul_assoc g.val g⁻¹.val, Matrix.one_mul] : g.val * (g⁻¹.val * X * g.val) * g⁻¹.val
        = X).symm.trans ((congrArg (fun M ↦ g.val * M * g⁻¹.val) ha).trans ?_)⟩
    rw [← Matrix.scalar_comm a (Commute.all a) g.val, Matrix.mul_assoc, gl_val_mul_inv,
      Matrix.mul_one]
  have hres := exists_scalar_mul_and_chtSign_eq_of_hasScalarCentralizer hH hc ν r₁' r₂ hr₁' hr₂
    hν₁' hν₂ (fun σ ↦ by rw [conjCHTByGL_mat_of_mem g r₁ (hpar₁ σ), hconj σ]) hscal'
  exact ⟨(MonoidHom.ext (conjCHTByGL_multiplier g r₁)).symm.trans hres.2.1,
    (conjCHTByGL_chtSign c ν g r₁).symm.trans hres.2.2⟩
/-- **Uniqueness up to $\mathrm{GL}_n(L)$-Conjugation for Irreducible Reps (CHT Lemma 2.1.2)**. -/
theorem exists_conjCHTByGL_eq_of_isIrreducible [IsAlgClosed L] {H : Subgroup G} (hH : H.index = 2)
    {c : G} (hc : c ∉ H) (ν : G →* Lˣ) (r₁ r₂ : G →* CHTGroup (Fin n) L)
    (hr₁ : IsCHTExtension H r₁) (hr₂ : IsCHTExtension H r₂)
    (hν₁ : ∀ σ : H, CHTGroup.multiplier (r₁ σ.1) = ν σ.1)
    (hν₂ : ∀ σ : H, CHTGroup.multiplier (r₂ σ.1) = ν σ.1)
    (hmat_eq : ∀ σ : H, (r₁ σ.1).mat = (r₂ σ.1).mat)
    (hirr : (matrixToLinRep (restrictEvenGLHom r₁
      fun σ ↦ ((isCHTExtension_iff hH hc r₁).mp hr₁).1 σ.1 σ.2)).IsIrreducible) :
    chtSign c ν r₁ = chtSign c ν r₂ ∧ ∃ g : GL (Fin n) L, conjCHTByGL g r₁ = r₂ := by
  obtain ⟨⟨lam, hlam⟩, hmult_eq, hsign⟩ := exists_scalar_mul_and_chtSign_eq_of_hasScalarCentralizer
    hH hc ν r₁ r₂ hr₁ hr₂ hν₁ hν₂ hmat_eq (hasScalarCentralizer_of_isIrreducible hirr)
  obtain ⟨μ, hμsq⟩ := IsAlgClosed.exists_pow_nat_eq (lam : L) (by norm_num : 0 < 2)
  let μu : Lˣ := Units.mk0 μ fun h0 ↦ lam.ne_zero (by rw [← hμsq, h0]; norm_num)
  let g : GL (Fin n) L := GeneralLinearGroup.scalar (Fin n) μu
  refine ⟨hsign, g, ?_⟩
  have hpar₁ := (isCHTExtension_iff hH hc r₁).mp hr₁
  have hpar₂ := (isCHTExtension_iff hH hc r₂).mp hr₂
  have hpar_conj : ∀ γ, (conjCHTByGL g r₁ γ).parity = (r₁ γ).parity := fun _ ↦ by simp [conjCHTByGL]
  have hev_eq : ∀ σ : H, conjCHTByGL g r₁ σ.1 = r₂ σ.1 := fun σ ↦
    CHTGroup.ext (by rw [conjCHTByGL_mat_of_mem g r₁ (hpar₁.1 σ.1 σ.2),
      GeneralLinearGroup.scalar_commute μu (r₁ σ.1).mat, mul_inv_cancel_right]; exact hmat_eq σ)
      (by rw [CHTGroup.mult_eq_of_multiplier, CHTGroup.mult_eq_of_multiplier,
        conjCHTByGL_multiplier, hpar_conj, hpar₁.1 σ.1 σ.2, hpar₂.1 σ.1 σ.2, hν₁ σ, hν₂ σ])
      (by rw [hpar_conj, hpar₁.1 σ.1 σ.2, hpar₂.1 σ.1 σ.2])
  have hcg : conjCHTByGL g r₁ c = r₂ c := by
    refine CHTGroup.ext (Units.ext ?_) ?_ (by rw [hpar_conj, hpar₁.2, hpar₂.2])
    · rw [conjCHTByGL_mat_of_notMem g r₁ hpar₁.2, hlam, Units.val_mul, val_scalar_mul_mat,
        show g.valᵀ = g.val from Matrix.ext fun i j ↦ by
          by_cases h : i = j <;> simp [g, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, h,
            eq_comm], val_scalar_mul_mat, Matrix.smul_mul]
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, g,
        GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsq : (μu : L) * (μu : L) = (lam : L) := by simpa [μu, pow_two] using hμsq
      rw [← mul_assoc, mul_comm (μu : L) ((r₁ c).mat.val i j), mul_assoc, hsq, mul_comm]
    · rw [CHTGroup.mult_eq_of_multiplier, CHTGroup.mult_eq_of_multiplier, conjCHTByGL_multiplier,
        hpar_conj, hpar₁.2, hpar₂.2]; simpa using DFunLike.congr_fun hmult_eq c
  apply MonoidHom.ext; intro γ
  by_cases hγ : γ ∈ H
  · exact hev_eq ⟨γ, hγ⟩
  · have hprod : γ = (γ * c⁻¹) * c := by group
    rw [hprod, map_mul (conjCHTByGL g r₁), map_mul r₂,
      hev_eq ⟨γ * c⁻¹, (indexTwo_mem_or_mul_inv_mem hH hc γ).resolve_left hγ⟩, hcg]
end SignRigidity
/-- **Trivial Polarized Centralizer of CHT Extensions** for `HasScalarCentralizer ρ₀`. -/
theorem polarizedCentralizerTrivial_chtHomOfPolarized {G k : Type*} [Group G] [Field k]
    (h2 : (2 : k) ≠ 0) {n : ℕ} [NeZero n] {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H)
    (ν₀ : G →* kˣ) (ε : kˣ) (ρ₀ : H →* GL (Fin n) k) (A₀ : GL (Fin n) k)
    (hpol : IsPolarizedMatrixExtension H hH c ν₀ ε ρ₀ A₀) (hscal : HasScalarCentralizer ρ₀) :
    PolarizedCentralizerTrivial (chtHomOfPolarized H hH hc ν₀ ε ρ₀ A₀ hpol) := by
  let r₀ := chtHomOfPolarized H hH hc ν₀ ε ρ₀ A₀ hpol
  have hev : evenSubgroup r₀ = H := chtHomOfPolarized_evenSubgroup H hH hc ν₀ ε ρ₀ A₀ hpol
  have hscal_ev : HasScalarCentralizer (evenRep r₀) := by
    rw [hasScalarCentralizer_iff]; intro X hX
    refine hasScalarCentralizer_iff.mp hscal X fun σ ↦ ?_
    simpa [r₀, evenRep_apply, chtHomOfPolarized_of_mem H hH hc ν₀ ε ρ₀ A₀ hpol σ,
      ofConnected_mat] using hX ⟨σ.1, hev.symm ▸ σ.2⟩
  exact polarizedCentralizerTrivial_of_hasScalarCentralizer_evenRep h2 hscal_ev
    ⟨c, by rw [chtHomOfPolarized_c]; rfl⟩
/-- **Schlessinger `(H_4)` Representability Criterion** for `chtHomOfPolarized`. -/
theorem satisfiesH4_polarizedDeformationFunctor_chtHomOfPolarized {Λ k G : Type*} [CommRing Λ]
    [Field k] [Algebra Λ k] (h2 : (2 : k) ≠ 0) [Group G] {n : ℕ} [NeZero n]
    {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H)
    (ν₀ : G →* kˣ) (ε : kˣ) (ρ₀ : H →* GL (Fin n) k) (A₀ : GL (Fin n) k)
    (hpol : IsPolarizedMatrixExtension H hH c ν₀ ε ρ₀ A₀) (hscal : HasScalarCentralizer ρ₀)
    (χ : G →* Λˣ) :
    SatisfiesH4 (polarizedDeformationFunctor (Λ := Λ)
      (chtHomOfPolarized H hH hc ν₀ ε ρ₀ A₀ hpol) χ) :=
  satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial χ
    (polarizedCentralizerTrivial_chtHomOfPolarized h2 hH hc ν₀ ε ρ₀ A₀ hpol hscal)
end SignRigidityAndDeformation

/-! ### 5. Concrete Non-Vacuous Witnesses (Rank 1, Rank 2 Symplectic, Rank 3 Orthogonal) -/
section ConcreteWitnesses
/-- Standard $2 \times 2$ symplectic matrix $J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$.
-/
@[expose] def stdSymplecticJ2 (R : Type*) [CommRing R] : GL (Fin 2) R where
  val := Matrix.of ![![0, 1], ![-1, 0]]
  inv := Matrix.of ![![0, -1], ![1, 0]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private abbrev WGrp := Multiplicative ℤ × Multiplicative (ZMod 2)
private def wEven : Subgroup WGrp := (MonoidHom.snd _ _).ker
private lemma wEven_index : wEven.index = 2 := by
  rw [Subgroup.index_eq_card]
  have hsurj : Function.Surjective (MonoidHom.snd (Multiplicative ℤ) (Multiplicative (ZMod 2))) :=
    fun b ↦ ⟨(1, b), rfl⟩
  rw [show Nat.card (WGrp ⧸ wEven) = Nat.card (Multiplicative (ZMod 2)) from
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv,
    Nat.card_eq_fintype_card, ← Fintype.card_of_bijective Multiplicative.ofAdd.bijective,
    ZMod.card 2]
private def wLift : WGrp := (1, Multiplicative.ofAdd 1)
private lemma wLift_notMem : wLift ∉ wEven := fun h ↦
  (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd h)
private lemma wLift_sq : wLift * wLift = 1 := Prod.ext (by simp [wLift]) <| by
  change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = 1
  rw [show (1 : ZMod 2) + 1 = 0 from rfl, ofAdd_zero]
private lemma wConj_eq (σ : wEven) : conjByIndexTwo wEven wEven_index wLift σ = σ :=
  Subtype.ext <| Prod.ext (by simp [conjByIndexTwo, wLift])
    (by have h2 : σ.1.2 = 1 := σ.2; simp [conjByIndexTwo, wLift, h2])
private def wDiag2GL (u : ℚˣ) : GL (Fin 2) ℚ where
  val := Matrix.diagonal ![1, (u : ℚ)]
  inv := Matrix.diagonal ![1, (u⁻¹ : ℚˣ)]
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Rank-$1$ $\mathcal{G}_1(\mathbb{Q})$ witness ($A = I_1$, $\varepsilon = 1$, $\nu(c) = -1$). -/
def rankOnePolarizedCHTHom :
    Multiplicative ℤ × Multiplicative (ZMod 2) →* CHTGroup (Fin 1) ℚ :=
  let ν₁ := quadParityChar wEven wEven_index (-1 : ℚˣ) (by simp)
  let ρ₁ : wEven →* GL (Fin 1) ℚ :=
    { toFun σ := GeneralLinearGroup.scalar (Fin 1) ((-1 : ℚˣ) ^ Multiplicative.toAdd σ.1.1)
      map_one' := by simp, map_mul' _ _ := by simp [← _root_.zpow_add] }
  chtHomOfInvolutionPolarized wEven wEven_index wLift_notMem wLift_sq ν₁ 1 (Or.inl rfl) ρ₁ 1
    (fun σ ↦ by
      rw [wConj_eq, quadParityChar_of_mem _ _ _ _ σ.2]
      have hgl : (ρ₁ σ)⁻¹ = ρ₁ σ := by
        change (GeneralLinearGroup.scalar (Fin 1) ((-1 : ℚˣ) ^ _))⁻¹ = _
        rw [← map_inv, ← _root_.inv_zpow, inv_neg, inv_one]; rfl
      rw [hgl]; ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [ρ₁])
    (by rw [one_mul, quadParityChar_of_notMem _ _ _ _ wLift_notMem]; simp)
/-- Verification of the rank-$1$ witness (`PolarizedCentralizerTrivial` and `(H_4)`). -/
theorem rankOnePolarizedCHTHom_properties :
    let H := (MonoidHom.snd (Multiplicative ℤ) (Multiplicative (ZMod 2))).ker
    let c : Multiplicative ℤ × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
    evenSubgroup rankOnePolarizedCHTHom = H ∧ rankOnePolarizedCHTHom (Multiplicative.ofAdd 1, 1) ≠ 1
      ∧ (rankOnePolarizedCHTHom c).parity = true ∧ CHTGroup.multiplier (rankOnePolarizedCHTHom c)
        = -1 ∧ PolarizedCentralizerTrivial rankOnePolarizedCHTHom ∧
      SatisfiesH4 (polarizedDeformationFunctor (Λ := ℚ) rankOnePolarizedCHTHom
        (CHTGroup.multiplier.comp rankOnePolarizedCHTHom)) := by
  have hev : evenSubgroup rankOnePolarizedCHTHom = wEven := by
    rw [rankOnePolarizedCHTHom, chtHomOfInvolutionPolarized]
    exact chtHomOfPolarized_evenSubgroup _ _ _ _ _ _ _ _
  have hne : rankOnePolarizedCHTHom (Multiplicative.ofAdd 1, 1) ≠ 1 := fun h1 ↦ by
    have h00 := congrArg (fun z : CHTGroup (Fin 1) ℚ ↦ z.mat.val 0 0) h1
    rw [rankOnePolarizedCHTHom, chtHomOfInvolutionPolarized,
      chtHomOfPolarized_of_mem _ _ _ _ _ _ _ _ ⟨_, rfl⟩, ofConnected_mat] at h00
    simp at h00; norm_num at h00
  have hodd : (rankOnePolarizedCHTHom wLift).parity = true := by
    rw [rankOnePolarizedCHTHom, chtHomOfInvolutionPolarized, chtHomOfPolarized_c]; rfl
  have hmult : CHTGroup.multiplier (rankOnePolarizedCHTHom wLift) = -1 := by
    rw [rankOnePolarizedCHTHom, chtHomOfInvolutionPolarized, chtHomOfPolarized_c, map_mul,
      CHTGroup.multiplier_ofConnected, CHTGroup.multiplier_jElem, one_mul,
      quadParityChar_of_notMem _ _ _ _ wLift_notMem]; simp
  have hcent := polarizedCentralizerTrivial_of_hasScalarCentralizer_evenRep two_ne_zero
    (hasScalarCentralizer_iff.mpr fun X _ ↦ ⟨X 0 0, Matrix.ext fun i j ↦ by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp⟩) ⟨wLift, hodd⟩
  exact ⟨hev, hne, hodd, hmult, hcent,
    satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial _ hcent⟩
private def wNuTwo : WGrp →* ℚˣ :=
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  { toFun g := u2 ^ Multiplicative.toAdd g.1
    map_one' := by simp, map_mul' _ _ := by simp [_root_.zpow_add] }
/-- Rank-$2$ symplectic $\mathcal{G}_2(\mathbb{Q})$ witness ($A = J_2$, $\nu(m,b) = 2^m$,
$\varepsilon = 1$). -/
def rankTwoSymplecticCHTHom :
    Multiplicative ℤ × Multiplicative (ZMod 2) →* CHTGroup (Fin 2) ℚ :=
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  let ρ₂ : wEven →* GL (Fin 2) ℚ :=
    { toFun σ := wDiag2GL (u2 ^ Multiplicative.toAdd σ.1.1)
      map_one' := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [wDiag2GL])
      map_mul' _ _ := Units.ext (by
        rw [Units.val_mul]; change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
        rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
        fin_cases i <;> simp [_root_.zpow_add]) }
  chtHomOfInvolutionPolarized wEven wEven_index wLift_notMem wLift_sq wNuTwo 1 (Or.inl rfl) ρ₂
    (stdSymplecticJ2 ℚ)
    (fun σ ↦ by
      rw [wConj_eq]
      have hne0 : (2 : ℚ) ^ Multiplicative.toAdd σ.1.1 ≠ 0 := zpow_ne_zero _ (by norm_num)
      rw [show (ρ₂ σ)⁻¹ = wDiag2GL (u2 ^ Multiplicative.toAdd σ.1.1)⁻¹ from
        inv_eq_of_mul_eq_one_right <| Units.ext <| by
          rw [Units.val_mul]; change Matrix.diagonal _ * Matrix.diagonal _ = 1
          rw [Matrix.diagonal_mul_diagonal]; ext i j
          fin_cases i <;> fin_cases j <;> simp [u2, mul_inv_cancel₀ hne0]]
      ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₂, wDiag2GL, wNuTwo, stdSymplecticJ2,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two, u2, mul_inv_cancel₀ hne0])
    (by
      rw [show wNuTwo wLift = 1 by simp [wNuTwo, wLift], one_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [stdSymplecticJ2])
/-- Verification of `rankTwoSymplecticCHTHom`: $r(c) = (J_2, -1)\mathfrak{j}$, $\varepsilon = 1$,
and alternating form. -/
theorem rankTwoSymplecticCHTHom_properties :
    let H := (MonoidHom.snd (Multiplicative ℤ) (Multiplicative (ZMod 2))).ker
    let c : Multiplicative ℤ × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
    evenSubgroup rankTwoSymplecticCHTHom = H ∧
      rankTwoSymplecticCHTHom (Multiplicative.ofAdd 1, 1) ≠ 1 ∧
      rankTwoSymplecticCHTHom c =
        CHTGroup.ofConnected (stdSymplecticJ2 ℚ, -1) * CHTGroup.jElem (Fin 2) ℚ ∧
      (∃ ν : Multiplicative ℤ × Multiplicative (ZMod 2) →* ℚˣ,
        (∀ σ : H, CHTGroup.multiplier (rankTwoSymplecticCHTHom σ.1) = ν σ.1) ∧
        (∀ g : GL (Fin 2) ℚ, chtSign c ν (conjCHTByGL g rankTwoSymplecticCHTHom) = 1)) ∧
      (Matrix.toBilin' ((rankTwoSymplecticCHTHom c).mat⁻¹).val).IsAlt := by
  have hev : IsCHTExtension wEven rankTwoSymplecticCHTHom := by
    rw [IsCHTExtension, rankTwoSymplecticCHTHom, chtHomOfInvolutionPolarized]
    exact chtHomOfPolarized_evenSubgroup _ _ _ _ _ _ _ _
  have hne : rankTwoSymplecticCHTHom (Multiplicative.ofAdd 1, 1) ≠ 1 := fun h1 ↦ by
    have h11 := congrArg (fun z : CHTGroup (Fin 2) ℚ ↦ z.mat.val 1 1) h1
    rw [rankTwoSymplecticCHTHom, chtHomOfInvolutionPolarized,
      chtHomOfPolarized_of_mem _ _ _ _ _ _ _ _ ⟨_, rfl⟩, ofConnected_mat] at h11
    norm_num [wDiag2GL] at h11
  have hνc : wNuTwo wLift = 1 := by simp [wNuTwo, wLift]
  have hrc : rankTwoSymplecticCHTHom wLift =
      CHTGroup.ofConnected (stdSymplecticJ2 ℚ, -1) * CHTGroup.jElem (Fin 2) ℚ := by
    rw [rankTwoSymplecticCHTHom, chtHomOfInvolutionPolarized, chtHomOfPolarized_c, hνc, one_mul]
  have hsign : chtSign wLift wNuTwo rankTwoSymplecticCHTHom = 1 := by
    dsimp only [chtSign]; rw [hrc, hνc]; simp
  have hν_eq : ∀ σ : wEven, CHTGroup.multiplier (rankTwoSymplecticCHTHom σ.1) = wNuTwo σ.1 :=
    fun σ ↦ by
      rw [rankTwoSymplecticCHTHom, chtHomOfInvolutionPolarized,
        chtHomOfPolarized_of_mem _ _ _ _ _ _ _ _ σ, CHTGroup.multiplier_ofConnected]
  have hsigned := isSignedPolarized_of_chtHom wEven_index wLift_notMem wNuTwo
    rankTwoSymplecticCHTHom hev hν_eq
  dsimp only at hsigned
  rw [show (⟨wLift * wLift, indexTwo_mul_self_mem wEven_index wLift⟩ : wEven) = 1 from
    Subtype.ext wLift_sq, map_one, hsign, hνc, one_mul] at hsigned
  exact ⟨hev, hne, hrc, ⟨wNuTwo, hν_eq, fun g ↦ (conjCHTByGL_chtSign _ _ g _).trans hsign⟩,
    hsigned.isAlt_of_id_neg_one two_ne_zero⟩
private def perm3GL : GL (Fin 3) ℚ where
  val := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  inv := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
/-- Rank-$3$ orthogonal $\mathcal{G}_3(\mathbb{Q})$ witness ($A = I_3$, $\nu = 1$,
$\varepsilon = -1$). -/
def rankThreeOrthogonalCHTHom :
    Multiplicative ℤ × Multiplicative (ZMod 2) →* CHTGroup (Fin 3) ℚ :=
  let ρ₃ : wEven →* GL (Fin 3) ℚ :=
    { toFun σ := perm3GL ^ Multiplicative.toAdd σ.1.1
      map_one' := by simp, map_mul' _ _ := by simp [_root_.zpow_add] }
  chtHomOfInvolutionPolarized wEven wEven_index wLift_notMem wLift_sq 1 (-1) (Or.inr rfl) ρ₃ 1
    (fun σ ↦ by
      rw [wConj_eq]
      have hθ : glInvTranspose (Fin 3) ℚ perm3GL = perm3GL :=
        Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
      have hgl : glInvTranspose (Fin 3) ℚ (ρ₃ σ) = ρ₃ σ := by
        change glInvTranspose (Fin 3) ℚ (perm3GL ^ Multiplicative.toAdd σ.1.1) = _
        rw [map_zpow, hθ]; rfl
      simpa only [MonoidHom.one_apply, Units.val_one, one_smul, inv_one, Matrix.one_mul,
        Matrix.mul_one, val_glInvTranspose] using (congrArg Units.val hgl).symm) (by simp)
/-- Verification of `rankThreeOrthogonalCHTHom`: $r(c) = \mathfrak{j}$, $\varepsilon = -1$,
and symmetric bilinear form. -/
theorem rankThreeOrthogonalCHTHom_properties :
    let H := (MonoidHom.snd (Multiplicative ℤ) (Multiplicative (ZMod 2))).ker
    let c : Multiplicative ℤ × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
    evenSubgroup rankThreeOrthogonalCHTHom = H ∧
      rankThreeOrthogonalCHTHom (Multiplicative.ofAdd 1, 1) ≠ 1 ∧
      rankThreeOrthogonalCHTHom c = CHTGroup.jElem (Fin 3) ℚ ∧
      chtSign c 1 rankThreeOrthogonalCHTHom = -1 ∧
      (Matrix.toBilin' ((rankThreeOrthogonalCHTHom c).mat⁻¹).val).IsSymm := by
  have hev : IsCHTExtension wEven rankThreeOrthogonalCHTHom := by
    rw [IsCHTExtension, rankThreeOrthogonalCHTHom, chtHomOfInvolutionPolarized]
    exact chtHomOfPolarized_evenSubgroup _ _ _ _ _ _ _ _
  have hne : rankThreeOrthogonalCHTHom (Multiplicative.ofAdd 1, 1) ≠ 1 := fun h1 ↦ by
    have h10 := congrArg (fun z : CHTGroup (Fin 3) ℚ ↦ z.mat.val 1 0) h1
    rw [rankThreeOrthogonalCHTHom, chtHomOfInvolutionPolarized,
      chtHomOfPolarized_of_mem _ _ _ _ _ _ _ _ ⟨_, rfl⟩, ofConnected_mat] at h10
    norm_num [perm3GL] at h10
  have hrc : rankThreeOrthogonalCHTHom wLift = CHTGroup.jElem (Fin 3) ℚ := by
    rw [rankThreeOrthogonalCHTHom, chtHomOfInvolutionPolarized, chtHomOfPolarized_c]
    exact CHTGroup.ext (by simp [ofConnected_mat, ofConnected_parity])
      (by simp [ofConnected_mult]) rfl
  have hsign : chtSign wLift 1 rankThreeOrthogonalCHTHom = -1 := by
    dsimp only [chtSign]; rw [hrc, CHTGroup.multiplier_jElem]; simp
  have hν_eq : ∀ σ : wEven,
      CHTGroup.multiplier (rankThreeOrthogonalCHTHom σ.1) = (1 : WGrp →* ℚˣ) σ.1 := fun σ ↦ by
    rw [rankThreeOrthogonalCHTHom, chtHomOfInvolutionPolarized,
      chtHomOfPolarized_of_mem _ _ _ _ _ _ _ _ σ, CHTGroup.multiplier_ofConnected]
  have hsigned := isSignedPolarized_of_chtHom wEven_index wLift_notMem 1
    rankThreeOrthogonalCHTHom hev hν_eq
  dsimp only at hsigned
  rw [show (⟨wLift * wLift, indexTwo_mul_self_mem wEven_index wLift⟩ : wEven) = 1 from
    Subtype.ext wLift_sq, map_one, hsign, MonoidHom.one_apply, mul_one, neg_neg] at hsigned
  exact ⟨hev, hne, hrc, hsign, hsigned.isSymm_of_id_one⟩
/-- **Sharpness of Sign Rigidity**: without `HasScalarCentralizer`, the trivial rank-$2$ rep admits
extensions with opposite signs $\pm 1$. -/
theorem exists_opposite_chtSign_same_evenRep :
    let H := (MonoidHom.snd (Multiplicative ℤ) (Multiplicative (ZMod 2))).ker
    let c : Multiplicative ℤ × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
    ∃ r₁ r₂ : Multiplicative ℤ × Multiplicative (ZMod 2) →* CHTGroup (Fin 2) ℚ,
      IsCHTExtension H r₁ ∧ IsCHTExtension H r₂ ∧ (∀ σ : H, (r₁ σ.1).mat = (r₂ σ.1).mat) ∧
      (∀ σ : H, CHTGroup.multiplier (r₁ σ.1) = 1) ∧ (∀ σ : H, CHTGroup.multiplier (r₂ σ.1) = 1) ∧
      chtSign c 1 r₁ = 1 ∧ chtSign c 1 r₂ = -1 ∧ chtSign c 1 r₁ ≠ chtSign c 1 r₂ := by
  let r₁ := chtHomOfInvolutionPolarized wEven wEven_index wLift_notMem wLift_sq 1 1 (Or.inl rfl)
    (1 : wEven →* GL (Fin 2) ℚ) (stdSymplecticJ2 ℚ) (fun _ ↦ by simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [stdSymplecticJ2])
  let r₂ := chtHomOfInvolutionPolarized wEven wEven_index wLift_notMem wLift_sq 1 (-1) (Or.inr rfl)
    (1 : wEven →* GL (Fin 2) ℚ) 1 (fun _ ↦ by simp) (by simp)
  have hs1 : chtSign wLift 1 r₁ = 1 := by
    dsimp only [chtSign, r₁, chtHomOfInvolutionPolarized]; rw [chtHomOfPolarized_c]; simp
  have hs2 : chtSign wLift 1 r₂ = -1 := by
    dsimp only [chtSign, r₂, chtHomOfInvolutionPolarized]; rw [chtHomOfPolarized_c]; simp
  have h1m : ∀ σ : wEven, r₁ σ.1 = CHTGroup.ofConnected (1, 1) :=
    chtHomOfPolarized_of_mem _ _ _ _ _ _ _ _
  have h2m : ∀ σ : wEven, r₂ σ.1 = CHTGroup.ofConnected (1, 1) :=
    chtHomOfPolarized_of_mem _ _ _ _ _ _ _ _
  refine ⟨r₁, r₂, chtHomOfPolarized_evenSubgroup _ _ _ _ _ _ _ _,
    chtHomOfPolarized_evenSubgroup _ _ _ _ _ _ _ _,
    fun σ ↦ by change (r₁ σ.1).mat = (r₂ σ.1).mat; rw [h1m σ, h2m σ],
    fun σ ↦ by change CHTGroup.multiplier (r₁ σ.1) = 1; rw [h1m σ, CHTGroup.multiplier_ofConnected],
    fun σ ↦ by change CHTGroup.multiplier (r₂ σ.1) = 1; rw [h2m σ, CHTGroup.multiplier_ofConnected],
    hs1, hs2, by change chtSign wLift 1 r₁ ≠ chtSign wLift 1 r₂; rw [hs1, hs2]; norm_num⟩
end ConcreteWitnesses
end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
