/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Modular.BrauerQuotient.TraceAlgebra
public import PaperLib.RepresentationTheory.Modular.BroueWeight

import Mathlib.GroupTheory.Sylow

/-!
# Trace Defect Groups and Equivalence with Broué–Brauer Vertices

This module develops trace defect groups of local-corner idempotents in finite $G$-algebras and
proves their equivalence with Broué–Brauer vertices on $p$-permutation endomorphism algebras.

## Main definitions

In `PaperLib.RepresentationTheory.Modular`:
- `IsTraceDefectGroup`: trace defect group at $p$ of an invariant element $e \in A^G$.
- `endConjAction`: conjugation $G$-algebra action on $\mathrm{End}_R(M)$, scoped under
  `PaperLib.RepresentationTheory.Modular.EndConj`.
- `permFinThreeCosetTrivProj`: equivariant idempotent projection onto the trivial summand of
  $\mathbb{F}_3[\mathfrak{S}_3 / A_3]$.

## Main results

In `PaperLib.RepresentationTheory.Modular`:
- `IsTraceDefectGroup.conj_smul`, `exists_isTraceDefectGroup`, `IsTraceDefectGroup.exists_conj_eq`,
  `brauerAlgebraMk_ne_zero_of_isTraceDefectGroup`: conjugation closure, existence, $G$-conjugacy
  uniqueness, and Brauer quotient nonvanishing of trace defect groups.
- `isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top`,
  `isSubconjugate_of_mem_relativeTraceIdeal_of_brauerQuotientLinearMap_ne_zero`,
  `brauerQuotientLinearMap_eq_zero_iff_mem_relativeTraceSumIdeal`,
  `isTraceDefectGroup_end_iff_isBroueBrauerVertex`: equivariant identification with
  `FixedPoints.subalgebra`, trace subconjugacy, vanishing equivalence on $p$-permutation modules,
  and equivalence between trace defect groups and Broué–Brauer vertices.

## References

- J. Thévenaz, *G-Algebras and Modular Representation Theory*, Oxford University Press, 1995.
- M. Broué, *On Scott modules and $p$-permutation modules: an approach through the Brauer
  morphism*, Proc. Amer. Math. Soc. **93** (1985), 401–408, `doi:10.1090/s0002-9939-1985-0773988-9`.
- J. A. Green, *On the indecomposable representations of a finite group*, Math. Z. **70** (1959),
  430–445, `doi:10.1007/bf01558601`.
- M. Linckelmann, *The Block Theory of Finite Group Algebras*, Vol. I, Cambridge University Press,
  2018, `doi:10.1017/9781108349307`.
- D. J. Benson, *Representations and Cohomology*, Vol. I, Cambridge University Press, 1991,
  `doi:10.1017/cbo9780511623615`.
-/

public section
open scoped Pointwise
open MulAction

namespace PaperLib.RepresentationTheory.Modular

section TraceDefectGroups

section DefectGeneral

variable {R A G : Type*} [CommRing R] [Ring A] [Algebra R A] [Group G] [Finite G]
  [MulSemiringAction G A] [SMulCommClass G R A]

omit [Finite G] in
private lemma card_conj_smul (g : G) (D : Subgroup G) :
    Nat.card (MulAut.conj g • D : Subgroup G) = Nat.card D := by
  rw [Subgroup.pointwise_smul_def]
  exact Nat.card_congr (D.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv.symm

/-- A subgroup $D \le G$ is a **trace defect group** at $p$ of $e \in A^G$ if $D$ is a
$p$-group, $e \in \mathrm{Tr}_D^G(A^D)$, and $D \le_G Q$ whenever $e \in \mathrm{Tr}_Q^G(A^Q)$. -/
def IsTraceDefectGroup (p : ℕ) (e : FixedPoints.subalgebra R A (⊤ : Subgroup G))
    (D : Subgroup G) : Prop :=
  IsPGroup p D ∧
    (have : Fintype ((⊤ : Subgroup G) ⧸ D.subgroupOf ⊤) := Fintype.ofFinite _
     e ∈ relativeTraceIdeal R A (⊤ : Subgroup G) D le_top) ∧
    ∀ Q : Subgroup G,
      (have : Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) := Fintype.ofFinite _
       e ∈ relativeTraceIdeal R A (⊤ : Subgroup G) Q le_top) →
      ∃ g : G, MulAut.conj g • D ≤ Q

/-- Definitional unfolding of `PaperLib.RepresentationTheory.Modular.IsTraceDefectGroup`. -/
theorem isTraceDefectGroup_def (p : ℕ)
    (e : FixedPoints.subalgebra R A (⊤ : Subgroup G)) (D : Subgroup G) :
    IsTraceDefectGroup p e D =
      (IsPGroup p D ∧
        (have : Fintype ((⊤ : Subgroup G) ⧸ D.subgroupOf ⊤) := Fintype.ofFinite _
         e ∈ relativeTraceIdeal R A (⊤ : Subgroup G) D le_top) ∧
        ∀ Q : Subgroup G,
          (have : Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) := Fintype.ofFinite _
           e ∈ relativeTraceIdeal R A (⊤ : Subgroup G) Q le_top) →
          ∃ g : G, MulAut.conj g • D ≤ Q) := by rfl

/-- Characterization of `PaperLib.RepresentationTheory.Modular.IsTraceDefectGroup`. -/
lemma isTraceDefectGroup_iff (p : ℕ)
    (e : FixedPoints.subalgebra R A (⊤ : Subgroup G)) (D : Subgroup G) :
    IsTraceDefectGroup p e D ↔
      IsPGroup p D ∧
        (have : Fintype ((⊤ : Subgroup G) ⧸ D.subgroupOf ⊤) := Fintype.ofFinite _
         e ∈ relativeTraceIdeal R A (⊤ : Subgroup G) D le_top) ∧
        ∀ Q : Subgroup G,
          (have : Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) := Fintype.ofFinite _
           e ∈ relativeTraceIdeal R A (⊤ : Subgroup G) Q le_top) →
          ∃ g : G, MulAut.conj g • D ≤ Q := by rfl

/-- A trace defect group at $p$ is a $p$-group. -/
lemma IsTraceDefectGroup.isPGroup {p : ℕ} {e : FixedPoints.subalgebra R A (⊤ : Subgroup G)}
    {D : Subgroup G} (hD : IsTraceDefectGroup p e D) : IsPGroup p D := hD.1

/-- The idempotent $e$ lies in the relative trace ideal from its trace defect group $D$. -/
lemma IsTraceDefectGroup.mem_relativeTraceIdeal {p : ℕ}
    {e : FixedPoints.subalgebra R A (⊤ : Subgroup G)} {D : Subgroup G}
    (hD : IsTraceDefectGroup p e D) [Fintype ((⊤ : Subgroup G) ⧸ D.subgroupOf ⊤)] :
    e ∈ relativeTraceIdeal R A (⊤ : Subgroup G) D le_top := by convert hD.2.1

/-- Any subgroup $Q \le G$ whose relative trace ideal contains $e$ contains a $G$-conjugate of
a trace defect group $D$ of $e$. -/
lemma IsTraceDefectGroup.exists_conj_le {p : ℕ}
    {e : FixedPoints.subalgebra R A (⊤ : Subgroup G)} {D : Subgroup G}
    (hD : IsTraceDefectGroup p e D) {Q : Subgroup G}
    [Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤)]
    (hQ : e ∈ relativeTraceIdeal R A (⊤ : Subgroup G) Q le_top) :
    ∃ g : G, MulAut.conj g • D ≤ Q := hD.2.2 Q (by convert hQ)

omit [Finite G] in
private lemma subgroupRelativeTraceMap_coe_congr_left {P₁ P₂ Q : Subgroup G} (hP : P₁ = P₂)
    [Fintype (P₁ ⧸ Q.subgroupOf P₁)] [Fintype (P₂ ⧸ Q.subgroupOf P₂)]
    (a : fixedPointsSubmodule R A Q) :
    (subgroupRelativeTraceMap R A P₁ Q a : A) = (subgroupRelativeTraceMap R A P₂ Q a : A) := by
  subst hP; congr!

/-- Trace defect groups are closed under $G$-conjugation. -/
theorem IsTraceDefectGroup.conj_smul {p : ℕ} {e : FixedPoints.subalgebra R A (⊤ : Subgroup G)}
    {D : Subgroup G} (hD : IsTraceDefectGroup p e D) (g : G) :
    IsTraceDefectGroup p e (MulAut.conj g • D) := by
  refine ⟨by rw [Subgroup.pointwise_smul_def]; exact hD.isPGroup.map _, ?_, fun Q hQ ↦ ?_⟩
  · let : Fintype ((⊤ : Subgroup G) ⧸ D.subgroupOf ⊤) := Fintype.ofFinite _
    let : Fintype ((⊤ : Subgroup G) ⧸ (MulAut.conj g • D).subgroupOf ⊤) := Fintype.ofFinite _
    have htop : (MulAut.conj g • (⊤ : Subgroup G) : Subgroup G) = ⊤ := by ext; simp
    rcases (mem_relativeTraceIdeal_iff le_top e).mp hD.mem_relativeTraceIdeal with ⟨a, ha⟩
    let : Fintype ((MulAut.conj g • (⊤ : Subgroup G) : Subgroup G) ⧸
        (MulAut.conj g • D).subgroupOf (MulAut.conj g • ⊤)) := Fintype.ofFinite _
    have h2 := (show g • (subgroupRelativeTraceMap R A (⊤ : Subgroup G) D a : A) = e.1 by
      rw [ha]; exact (FixedPoints.mem_subalgebra.mp e.2) ⟨g, trivial⟩).symm.trans
      (smul_subgroupRelativeTraceMap_coe g _ D a)
    rw [subgroupRelativeTraceMap_coe_congr_left htop _] at h2
    exact (mem_relativeTraceIdeal_iff le_top e).mpr
      ⟨⟨g • a.1, conj_smul_mem_fixedPointsSubmodule g D a⟩, h2.symm⟩
  · obtain ⟨k, hk⟩ := hD.2.2 Q hQ; exact ⟨k * g⁻¹, by simpa [map_mul, mul_smul] using hk⟩

/-- Any two trace defect groups of $e$ at $p$ are $G$-conjugate. -/
theorem IsTraceDefectGroup.exists_conj_eq {p : ℕ}
    {e : FixedPoints.subalgebra R A (⊤ : Subgroup G)} {D₁ D₂ : Subgroup G}
    (hD₁ : IsTraceDefectGroup p e D₁) (hD₂ : IsTraceDefectGroup p e D₂) :
    ∃ g : G, MulAut.conj g • D₁ = D₂ := by
  let : Fintype ((⊤ : Subgroup G) ⧸ D₁.subgroupOf ⊤) := Fintype.ofFinite _
  let : Fintype ((⊤ : Subgroup G) ⧸ D₂.subgroupOf ⊤) := Fintype.ofFinite _
  obtain ⟨g₁, hg₁⟩ := hD₁.exists_conj_le hD₂.mem_relativeTraceIdeal
  obtain ⟨g₂, hg₂⟩ := hD₂.exists_conj_le hD₁.mem_relativeTraceIdeal
  exact ⟨g₁, Subgroup.eq_of_le_of_card_ge hg₁ (by
    rw [card_conj_smul]; exact (card_conj_smul g₂ D₂) ▸ Subgroup.card_le_of_le hg₂)⟩

/-- **Existence of trace defect groups**: if $G$ is finite, $p$ is prime with $(p : R) = 0$, and
$e \in A^G$ has a local corner ring $e A^G e$, then $e$ admits a trace defect group at $p$. -/
theorem exists_isTraceDefectGroup {p : ℕ} (hp : p.Prime) (hpR : (p : R) = 0)
    {e : FixedPoints.subalgebra R A (⊤ : Subgroup G)} (he : IsIdempotentElem e)
    [IsLocalRing he.Corner] :
    ∃ D : Subgroup G, IsTraceDefectGroup p e D := by
  let S : Set (Subgroup G) := {Q |
    have : Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) := Fintype.ofFinite _
    e ∈ relativeTraceIdeal R A (⊤ : Subgroup G) Q le_top}
  obtain ⟨D, hD_mem, hD_min⟩ := Set.Finite.exists_minimalFor (fun Q : Subgroup G ↦ Nat.card Q)
    S S.toFinite ⟨⊤, by
      let : Fintype ((⊤ : Subgroup G) ⧸ (⊤ : Subgroup G).subgroupOf ⊤) := Fintype.ofFinite _
      exact (mem_relativeTraceIdeal_iff le_top e).mpr
        ⟨fixedPointsSubalgebraEquivFixedPointsSubmodule R A ⊤ e, by simp⟩⟩
  refine ⟨D, ?_, hD_mem, fun K hK ↦ ?_⟩
  · let : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p D))
    let Q : Subgroup G := (P : Subgroup D).map D.subtype
    have hQD : Q ≤ D := Subgroup.map_subtype_le _
    let : Fintype ((⊤ : Subgroup G) ⧸ D.subgroupOf ⊤) := Fintype.ofFinite _
    let : Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) := Fintype.ofFinite _
    let : Fintype (D ⧸ Q.subgroupOf D) := Fintype.ofFinite _
    rcases (mem_relativeTraceIdeal_iff le_top e).mp hD_mem with ⟨a, ha⟩
    have hPQ : (P : Subgroup D) = Q.subgroupOf D := by
      ext d; rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
      exact ⟨fun hd ↦ ⟨d, hd, rfl⟩, fun ⟨d', hd', hdd'⟩ ↦ D.subtype_injective hdd' ▸ hd'⟩
    have hndvd : ¬ p ∣ Nat.card (D ⧸ Q.subgroupOf D) := by
      rw [← hPQ, ← Subgroup.index_eq_card]; exact P.not_dvd_index
    obtain ⟨m, _, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (hp.coprime_iff_not_dvd.mpr hndvd).symm hp.one_lt
    have hmR : (m : R) * (Nat.card (D ⧸ Q.subgroupOf D) : R) = 1 := by
      have hdiv := Nat.mod_add_div (Nat.card (D ⧸ Q.subgroupOf D) * m) p
      rw [hm, mul_comm (Nat.card (D ⧸ Q.subgroupOf D)) m] at hdiv
      simpa [hpR] using (congrArg (Nat.cast (R := R)) hdiv).symm
    let aQ : fixedPointsSubmodule R A Q :=
      ⟨(m : R) • a.1,
        (fixedPointsSubmodule R A Q).smul_mem _ (fixedPointsSubmodule_antitone hQD a.2)⟩
    have htr : subgroupRelativeTraceMap R A D Q aQ = a := Subtype.ext <| by
      change (subgroupRelativeTraceMap R A D Q
        ((m : R) • ⟨a.1, fixedPointsSubmodule_antitone hQD a.2⟩) : A) = a.1
      rw [map_smul, SetLike.val_smul, subgroupRelativeTraceMap_of_le hQD a, smul_smul, hmR,
        one_smul]
    exact (Subgroup.eq_of_le_of_card_ge hQD (hD_min ((mem_relativeTraceIdeal_iff le_top e).mpr
      ⟨aQ, by rw [← subgroupRelativeTraceMap_comp hQD le_top, htr, ha]⟩)
      (Subgroup.card_le_of_le hQD))) ▸ P.isPGroup.map _
  · obtain ⟨g, hg⟩ := he.mem_of_mem_iSup_ideal _ (fun g ↦ by
      let : Fintype ((⊤ : Subgroup G) ⧸ (D ⊓ MulAut.conj g • K).subgroupOf ⊤) := Fintype.ofFinite _
      exact instIsTwoSidedRelativeTraceIdeal (⊤ : Subgroup G) _ le_top)
      (relativeTraceIdeal_mul_le (R := R) (A := A) D K (he.eq ▸ Ideal.mul_mem_mul hD_mem hK))
    have heq : D ⊓ MulAut.conj g • K = D := Subgroup.eq_of_le_of_card_ge inf_le_left
      (hD_min (by convert hg) (Subgroup.card_le_of_le inf_le_left))
    refine ⟨g⁻¹, ?_⟩
    have h2 := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g⁻¹).mpr
      (heq.symm.le.trans inf_le_right)
    rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at h2

/-- If $D$ is a trace defect group of a local-corner idempotent $e \in A^G$, then the image of $e$
in the Brauer quotient algebra $A(D)$ is nonzero. -/
theorem brauerAlgebraMk_ne_zero_of_isTraceDefectGroup {p : ℕ}
    {e : FixedPoints.subalgebra R A (⊤ : Subgroup G)} (he : IsIdempotentElem e)
    [IsLocalRing he.Corner] {D : Subgroup G} (hD : IsTraceDefectGroup p e D) :
    brauerAlgebraMk R A D ⟨e.1, fixedPoints_subalgebra_antitone le_top e.2⟩ ≠ 0 := by
  intro hzero; rw [brauerAlgebraMk_eq_zero_iff] at hzero
  let : Fintype ((⊤ : Subgroup G) ⧸ D.subgroupOf ⊤) := Fintype.ofFinite _
  rcases (mem_relativeTraceIdeal_iff le_top e).mp hD.mem_relativeTraceIdeal with ⟨c, hc⟩
  let eD : FixedPoints.subalgebra R A D := ⟨e.1, fixedPoints_subalgebra_antitone le_top e.2⟩
  let cD : FixedPoints.subalgebra R A D :=
    (fixedPointsSubalgebraEquivFixedPointsSubmodule R A D).symm c
  have hec_mem := (mem_relativeTraceSumIdeal_iff_mem_properSubgroupTraceSubmodule D _).mp
    ((relativeTraceSumIdeal R A D).mul_mem_right cD hzero)
  let I : {Q : Subgroup G // Q < D} → Ideal (FixedPoints.subalgebra R A (⊤ : Subgroup G)) :=
    fun Q ↦ have : Fintype ((⊤ : Subgroup G) ⧸ Q.1.subgroupOf ⊤) := Fintype.ofFinite _
      relativeTraceIdeal R A (⊤ : Subgroup G) Q.1 le_top
  let trTop : fixedPointsSubmodule R A D →ₗ[R] fixedPointsSubmodule R A (⊤ : Subgroup G) :=
    subgroupRelativeTraceMap R A (⊤ : Subgroup G) D
  have hle_M : properSubgroupTraceSubmodule R A D ≤ (((⨆ Q, I Q).restrictScalars R).comap
      (fixedPointsSubalgebraEquivFixedPointsSubmodule R A (⊤ : Subgroup G)).symm.toLinearMap).comap
      trTop := by
    refine iSup₂_le fun Q hQD ↦ ?_
    let : Fintype (D ⧸ Q.subgroupOf D) := Fintype.ofFinite _
    let : Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) := Fintype.ofFinite _
    rintro _ ⟨a, rfl⟩
    exact Submodule.mem_iSup_of_mem ⟨Q, hQD⟩ ((mem_relativeTraceIdeal_iff le_top _).mpr
      ⟨a, by simp [trTop, ← subgroupRelativeTraceMap_comp hQD.le le_top a]⟩)
  have hec_eq : fixedPointsSubalgebraEquivFixedPointsSubmodule R A D (eD * cD) =
      ⟨(fixedPointsSubalgebraEquivFixedPointsSubmodule R A (⊤ : Subgroup G) e).1 * c.1,
        mul_mem_fixedPointsSubmodule_right le_top
          (fixedPointsSubalgebraEquivFixedPointsSubmodule R A (⊤ : Subgroup G) e) c⟩ :=
    Subtype.ext (by simp [eD, cD])
  have htr_e : (trTop (fixedPointsSubalgebraEquivFixedPointsSubmodule R A D (eD * cD)) : A) =
      e.1 := by
    rw [hec_eq]
    calc (trTop ⟨(fixedPointsSubalgebraEquivFixedPointsSubmodule R A (⊤ : Subgroup G) e).1 * c.1,
            mul_mem_fixedPointsSubmodule_right le_top
              (fixedPointsSubalgebraEquivFixedPointsSubmodule R A (⊤ : Subgroup G) e) c⟩ : A)
        = (fixedPointsSubalgebraEquivFixedPointsSubmodule R A (⊤ : Subgroup G) e : A) *
            (subgroupRelativeTraceMap R A (⊤ : Subgroup G) D c : A) :=
          (subgroupRelativeTraceMap_mul_left (R := R) (A := A) (P := ⊤) (Q := D) le_top
            (fixedPointsSubalgebraEquivFixedPointsSubmodule R A (⊤ : Subgroup G) e) c).symm
      _ = e.1 * e.1 := by rw [coe_fixedPointsSubalgebraEquivFixedPointsSubmodule_apply, hc]
      _ = e.1 := congrArg Subtype.val he.eq
  have he_eq_tr : (fixedPointsSubalgebraEquivFixedPointsSubmodule R A (⊤ : Subgroup G)).symm
      (trTop (fixedPointsSubalgebraEquivFixedPointsSubmodule R A D (eD * cD))) = e :=
    Subtype.ext (by simp [htr_e])
  obtain ⟨⟨Q, hQD⟩, heQ⟩ := he.mem_of_mem_iSup_ideal I (fun Q ↦ by
    let : Fintype ((⊤ : Subgroup G) ⧸ Q.1.subgroupOf ⊤) := Fintype.ofFinite _
    exact instIsTwoSidedRelativeTraceIdeal (⊤ : Subgroup G) Q.1 le_top)
    (he_eq_tr ▸ hle_M hec_mem)
  let : Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := hD.exists_conj_le heQ
  exact (not_le_of_gt (Subgroup.card_lt_of_lt hQD))
    ((card_conj_smul g D) ▸ Subgroup.card_le_of_le hg)

end DefectGeneral

section EndomorphismEquivalence

open scoped MulAction.PermFun

private lemma sum_quotientOut_smul_eq_sum_orbit {P α R' : Type*} [Group P] [MulAction P α]
    [Fintype α] [AddCommMonoid R'] (x₀ : α) (H : Subgroup P)
    [Fintype (P ⧸ H)] [DecidablePred (· ∈ orbit P x₀)]
    (hH : ∀ u : P, u • x₀ = x₀ ↔ u ∈ H) (f : α → R') :
    ∑ q : P ⧸ H, f (Quotient.out q • x₀) =
      ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ orbit P x₀), f x := by
  refine Finset.sum_bij (fun q _ ↦ Quotient.out q • x₀)
    (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Quotient.out q, rfl⟩⟩)
    (fun q₁ _ q₂ _ h ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · have hu : ((Quotient.out q₁)⁻¹ * Quotient.out q₂) • x₀ = x₀ := by
      rw [mul_smul, h.symm, inv_smul_smul]
    exact ((QuotientGroup.out_eq' q₁).symm.trans
      (QuotientGroup.eq.mpr ((hH _).mp hu))).trans (QuotientGroup.out_eq' q₂)
  · rcases (Finset.mem_filter.mp hx).2 with ⟨u, rfl⟩
    let q : P ⧸ H := QuotientGroup.mk u
    have hu : ((Quotient.out q)⁻¹ * u) • x₀ = x₀ :=
      (hH _).mpr (QuotientGroup.eq.mp (QuotientGroup.out_eq' q))
    rw [mul_smul] at hu
    exact ⟨q, Finset.mem_univ _, (congrArg (Quotient.out q • ·) hu).symm.trans (smul_inv_smul _ _)⟩

private lemma sum_eq_sum_orbit_quotient {P α R' : Type*} [Group P] [MulAction P α]
    [Fintype α] [Fintype (orbitRel.Quotient P α)]
    [∀ o : orbitRel.Quotient P α, DecidablePred (· ∈ orbit P o.out)] [AddCommMonoid R']
    (f : α → R') :
    ∑ x : α, f x =
      ∑ o : orbitRel.Quotient P α, ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ orbit P o.out), f x := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (orbitRel P α)) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr (by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ Quotient.exact (hx.trans (Quotient.out_eq o).symm),
      fun hx ↦ (Quotient.sound (hx : orbitRel P _ x o.out)).trans (Quotient.out_eq o)⟩)
    fun _ _ ↦ rfl

/-- Conjugation `MulSemiringAction` of $G$ on `Module.End R M`, scoped under
`PaperLib.RepresentationTheory.Modular.EndConj`. -/
@[expose, instance_reducible]
def endConjAction (R G M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Group G] [DistribMulAction G M] [SMulCommClass G R M] :
    MulSemiringAction G (Module.End R M) where
  smul g f :=
    { toFun := fun m ↦ g • f (g⁻¹ • m), map_add' := fun _ _ ↦ by rw [smul_add, map_add, smul_add],
      map_smul' := fun _ _ ↦ by rw [smul_comm, map_smul, smul_comm]; rfl }
  one_smul f := LinearMap.ext fun m ↦ by change (1 : G) • f ((1 : G)⁻¹ • m) = f m; simp
  mul_smul g₁ g₂ f := LinearMap.ext fun m ↦ by
    change (g₁ * g₂) • f ((g₁ * g₂)⁻¹ • m) = g₁ • (g₂ • f (g₂⁻¹ • g₁⁻¹ • m))
    rw [mul_inv_rev, mul_smul, mul_smul]
  smul_zero g := LinearMap.ext fun _ ↦ smul_zero _
  smul_add g _ _ := LinearMap.ext fun _ ↦ smul_add _ _ _
  smul_one g := LinearMap.ext fun m ↦ by
    change g • (1 : Module.End R M) (g⁻¹ • m) = (1 : Module.End R M) m; simp
  smul_mul g f₁ f₂ := LinearMap.ext fun m ↦ by
    change g • f₁ (f₂ (g⁻¹ • m)) = g • f₁ (g⁻¹ • (g • f₂ (g⁻¹ • m))); rw [inv_smul_smul]

scoped[PaperLib.RepresentationTheory.Modular.EndConj] attribute [instance] endConjAction
open scoped PaperLib.RepresentationTheory.Modular.EndConj

/-- Scalar multiplications by $G$ (`endConjAction`) and $R$ commute on `Module.End R M`. -/
theorem endConjSMulCommClass (R G M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Group G] [DistribMulAction G M] [SMulCommClass G R M] :
    SMulCommClass G R (Module.End R M) where
  smul_comm g r f := LinearMap.ext fun m ↦ by
    change g • (r • f (g⁻¹ • m)) = r • (g • f (g⁻¹ • m)); exact smul_comm g r _

scoped[PaperLib.RepresentationTheory.Modular.EndConj] attribute [instance] endConjSMulCommClass

/-- Evaluation of the conjugation action `PaperLib.RepresentationTheory.Modular.endConjAction`
on a vector. -/
@[simp, grind =] lemma endConjAction_smul_apply {R G M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Group G] [DistribMulAction G M] [SMulCommClass G R M]
    (g : G) (f : Module.End R M) (m : M) : (g • f) m = g • f (g⁻¹ • m) := by rfl

/-- $G$-equivariant endomorphisms of $M$ are elements of `FixedPoints.subalgebra R (End R M) ⊤`. -/
theorem isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top {R G M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [Group G] [DistribMulAction G M] [SMulCommClass G R M]
    (f : Module.End R M) :
    IsEquivariantLinearMap G f ↔
      f ∈ FixedPoints.subalgebra R (Module.End R M) (⊤ : Subgroup G) := by
  rw [isEquivariantLinearMap_iff, FixedPoints.mem_subalgebra]
  refine ⟨fun h ⟨g, _⟩ ↦ LinearMap.ext fun m ↦ ?_, fun h g m ↦ ?_⟩
  · change g • f (g⁻¹ • m) = f m; rw [← h g (g⁻¹ • m), smul_inv_smul]
  · have hg := LinearMap.congr_fun (h ⟨g, trivial⟩) (g • m)
    rw [Subgroup.smul_def, endConjAction_smul_apply, inv_smul_smul] at hg; exact hg.symm

/-- If $f \in \mathrm{End}_R(M)^G$ factors as a relative trace from $Q \le G$ and induces
$f(P) \neq 0$ on $M(P)$, then $P$ is $G$-subconjugate to $Q$. -/
theorem isSubconjugate_of_mem_relativeTraceIdeal_of_brauerQuotientLinearMap_ne_zero
    {R G M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Group G] [Finite G]
    [DistribMulAction G M] [SMulCommClass G R M] {P Q : Subgroup G}
    [Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤)]
    {f : FixedPoints.subalgebra R (Module.End R M) (⊤ : Subgroup G)}
    (hf_tr : f ∈ relativeTraceIdeal R (Module.End R M) (⊤ : Subgroup G) Q le_top)
    (hf_ne : brauerQuotientLinearMap P f.1
      ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top f.1).mpr f.2) ≠ 0) :
    ∃ g : G, P ≤ MulAut.conj g • Q := by
  classical
  by_contra hnot; push Not at hnot
  rcases (mem_relativeTraceIdeal_iff le_top f).mp hf_tr with ⟨a, ha⟩
  apply hf_ne
  refine LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun m ↦ ?_
  rw [brauerQuotientLinearMap_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  let term : ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) → M := fun x ↦
    ((Quotient.out x : (⊤ : Subgroup G)) : G) •
      a.1 (((Quotient.out x : (⊤ : Subgroup G)) : G)⁻¹ • m.1)
  have hterm_smul (u : P) (x : (⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) :
      (u : G) • term x = term ((⟨u.1, trivial⟩ : (⊤ : Subgroup G)) • x) := by
    let g := ((Quotient.out x : (⊤ : Subgroup G)) : G)
    let x' := (⟨u.1, trivial⟩ : (⊤ : Subgroup G)) • x
    let g' := ((Quotient.out x' : (⊤ : Subgroup G)) : G)
    let q₀ : Q := ⟨g'⁻¹ * (u.1 * g), Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp
      ((QuotientGroup.out_eq' x').trans
        (congrArg ((⟨u.1, trivial⟩ : (⊤ : Subgroup G)) • ·) (QuotientGroup.out_eq' x).symm)))⟩
    have ha_q : (q₀ : G) • a.1 ((q₀ : G)⁻¹ • (g'⁻¹ • m.1)) = a.1 (g'⁻¹ • m.1) := by
      simpa [endConjAction_smul_apply] using LinearMap.congr_fun (a.2 q₀) (g'⁻¹ • m.1)
    have hm_inv : (u : G)⁻¹ • m.1 = m.1 := by conv_lhs => rw [← m.2 u]; rw [inv_smul_smul]
    have hmul : (u : G) * g = g' * (q₀ : G) := by simp [q₀, g, g']
    have hgm : g⁻¹ • m.1 = (q₀ : G)⁻¹ • (g'⁻¹ • m.1) := by
      rw [← mul_smul, ← mul_inv_rev, ← hmul, mul_inv_rev, mul_smul, hm_inv]
    change (u : G) • (g • a.1 (g⁻¹ • m.1)) = g' • a.1 (g'⁻¹ • m.1)
    rw [← mul_smul, hmul, mul_smul g' (q₀ : G), hgm, ha_q]
  let : MulAction P ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) :=
    { smul := fun u x ↦ (⟨u.1, trivial⟩ : (⊤ : Subgroup G)) • x,
      one_smul := fun x ↦ one_smul (⊤ : Subgroup G) x,
      mul_smul := fun u₁ u₂ x ↦
        mul_smul (⟨u₁.1, trivial⟩ : (⊤ : Subgroup G)) (⟨u₂.1, trivial⟩ : (⊤ : Subgroup G)) x }
  let : Fintype (orbitRel.Quotient P ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤)) := Fintype.ofFinite _
  have horb_mem (o : orbitRel.Quotient P ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤)) :
      ∃ z ∈ properSubgroupTraceSubmodule R M P,
        (z : M) = ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ orbit P o.out), term x := by
    let x₀ : (⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤ := o.out
    let g₀ : G := ((Quotient.out x₀ : (⊤ : Subgroup G)) : G)
    let H : Subgroup G := P ⊓ MulAut.conj g₀ • Q
    have hH_lt : H < P := lt_of_le_of_ne inf_le_left fun heq ↦
      hnot g₀ (heq.symm.le.trans inf_le_right)
    have hstab : ∀ u : P, u • x₀ = x₀ ↔ u.1 ∈ H := fun u ↦ by
      change (⟨u.1, trivial⟩ : (⊤ : Subgroup G)) • x₀ = x₀ ↔ u.1 ∈ H
      conv_lhs => rw [← QuotientGroup.out_eq' x₀]
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf,
        Subgroup.mem_inf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      have h2 : (((⟨u.1, trivial⟩ * Quotient.out x₀ : (⊤ : Subgroup G))⁻¹ *
          Quotient.out x₀ : (⊤ : Subgroup G)) : G) = (g₀⁻¹ * u.1 * g₀)⁻¹ := by
        change (u.1 * g₀)⁻¹ * g₀ = (g₀⁻¹ * u.1 * g₀)⁻¹; group
      refine ⟨fun h ↦ ⟨u.2, ?_⟩, fun ⟨_, huQ⟩ ↦ ?_⟩
      · change g₀⁻¹ * u.1 * g₀ ∈ Q
        rw [show g₀⁻¹ * u.1 * g₀ = ((g₀⁻¹ * u.1 * g₀)⁻¹)⁻¹ from (inv_inv _).symm, ← h2]
        exact Q.inv_mem h
      · change (((⟨u.1, trivial⟩ * Quotient.out x₀ : (⊤ : Subgroup G))⁻¹ *
          Quotient.out x₀ : (⊤ : Subgroup G)) : G) ∈ Q
        rw [h2]; exact Q.inv_mem (by simpa [MulAut.inv_def, mul_assoc] using huQ)
    let : Fintype (P ⧸ H.subgroupOf P) := Fintype.ofFinite _
    let z₀ : fixedPointsSubmodule R M H := ⟨term x₀, fun u ↦ by
      rw [hterm_smul ⟨u.1, hH_lt.le u.2⟩ x₀]
      exact congrArg term ((hstab ⟨u.1, hH_lt.le u.2⟩).mpr u.2)⟩
    refine ⟨subgroupRelativeTraceMap R M P H z₀,
      subgroupRelativeTraceMap_mem_properSubgroupTraceSubmodule P hH_lt z₀, ?_⟩
    rw [subgroupRelativeTraceMap_coe_apply]
    change ∑ q : P ⧸ H.subgroupOf P, ((Quotient.out q : P) : G) • term x₀ = _
    simp_rw [hterm_smul]; exact sum_quotientOut_smul_eq_sum_orbit x₀ (H.subgroupOf P) hstab term
  have hfin : fixedPointsSubmoduleMap P f.1
        ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top f.1).mpr f.2) m =
      ∑ o, (horb_mem o).choose := Subtype.ext <| by
    rw [show (fixedPointsSubmoduleMap P f.1
          ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top f.1).mpr f.2) m : M) =
          ∑ x, term x by
        change f.1 m.1 = _; rw [← ha, subgroupRelativeTraceMap_coe_apply, LinearMap.sum_apply]; rfl,
      Submodule.coe_sum, sum_eq_sum_orbit_quotient (P := P)]
    exact Finset.sum_congr rfl fun o _ ↦ (horb_mem o).choose_spec.2.symm
  rw [hfin]; exact (properSubgroupTraceSubmodule R M P).sum_mem fun o _ ↦ (horb_mem o).choose_spec.1

private noncomputable def endFunEquivMatrixFun (R X : Type*) [CommRing R]
    [Fintype X] [DecidableEq X] :
    Module.End R (X → R) ≃ₗ[R] (X × X → R) where
  toFun f xy := f (Pi.single xy.2 1) xy.1
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun m :=
    { toFun := fun v x ↦ ∑ y : X, m (x, y) * v y,
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib],
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
  left_inv f := LinearMap.ext fun v ↦ funext fun x ↦ by
    conv_rhs => rw [show v = ∑ y : X, v y • Pi.single y (1 : R) from funext fun _ ↦ by
      simp [Pi.single_apply]]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  right_inv m := funext fun ⟨x, y⟩ ↦ by simp [Pi.single_apply]

private lemma endFunEquivMatrixFun_equivariant {R G X : Type*} [CommRing R] [Group G]
    [MulAction G X] [Fintype X] [DecidableEq X] :
    IsEquivariantLinearMap G (endFunEquivMatrixFun R X).toLinearMap := by
  rw [isEquivariantLinearMap_iff]; intro g f; funext ⟨x, y⟩
  change (g • f) (Pi.single y (1 : R)) x = (g • endFunEquivMatrixFun R X f) (x, y)
  have hsingle : (g⁻¹ • (Pi.single y (1 : R) : X → R)) = Pi.single (g⁻¹ • y) (1 : R) :=
    funext fun z ↦ by
      rw [permFun_smul_apply, inv_inv, Pi.single_apply, Pi.single_apply]; simp [eq_inv_smul_iff]
  rw [endConjAction_smul_apply, permFun_smul_apply, permFun_smul_apply, hsingle]; rfl

private lemma brauerQuotientLinearMap_eq_zero_iff_mem_relativeTraceSumIdeal_fun
    {R G X : Type*} [CommRing R] [Group G] [MulAction G X] [Finite X] {p : ℕ}
    {P : Subgroup G} [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (hpR : (p : R) = 0)
    (f : FixedPoints.subalgebra R (Module.End R (X → R)) (⊤ : Subgroup G)) :
    brauerQuotientLinearMap P f.1
        ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top f.1).mpr f.2) = 0 ↔
      (⟨f.1, fixedPoints_subalgebra_antitone le_top f.2⟩ :
        FixedPoints.subalgebra R (Module.End R (X → R)) P) ∈
        relativeTraceSumIdeal R (Module.End R (X → R)) P := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let Φ := endFunEquivMatrixFun R X
  let hΦ := endFunEquivMatrixFun_equivariant (R := R) (G := G) (X := X)
  rw [mem_relativeTraceSumIdeal_iff_mem_properSubgroupTraceSubmodule]
  have htrace : (fixedPointsSubalgebraEquivFixedPointsSubmodule R (Module.End R (X → R)) P
        ⟨f.1, fixedPoints_subalgebra_antitone le_top f.2⟩ ∈
        properSubgroupTraceSubmodule R (Module.End R (X → R)) P) ↔
      fixedPointsSubmoduleMap P Φ.toLinearMap hΦ
        (fixedPointsSubalgebraEquivFixedPointsSubmodule R (Module.End R (X → R)) P
          ⟨f.1, fixedPoints_subalgebra_antitone le_top f.2⟩) ∈
        properSubgroupTraceSubmodule R (X × X → R) P := by
    refine ⟨fun h ↦ properSubgroupTraceSubmodule_le_comap_fixedPointsSubmoduleMap P
        Φ.toLinearMap hΦ h, fun h ↦ ?_⟩
    have hback : fixedPointsSubmoduleMap P Φ.symm.toLinearMap (IsEquivariantLinearMap.symm hΦ)
        (fixedPointsSubmoduleMap P Φ.toLinearMap hΦ
          (fixedPointsSubalgebraEquivFixedPointsSubmodule R (Module.End R (X → R)) P
            ⟨f.1, fixedPoints_subalgebra_antitone le_top f.2⟩)) =
        fixedPointsSubalgebraEquivFixedPointsSubmodule R (Module.End R (X → R)) P
          ⟨f.1, fixedPoints_subalgebra_antitone le_top f.2⟩ :=
      Subtype.ext (by simp [fixedPointsSubmoduleMap_coe, Φ.symm_apply_apply f.1])
    have hm := properSubgroupTraceSubmodule_le_comap_fixedPointsSubmoduleMap P Φ.symm.toLinearMap
      (IsEquivariantLinearMap.symm hΦ) h
    rw [Submodule.mem_comap, hback] at hm; exact hm
  rw [htrace,
    properSubgroupTraceSubmodule_eq_ker_brauerFixedPointRestriction (X := X × X) hp hP hpR,
    LinearMap.mem_ker, funext_iff]
  simp_rw [Pi.zero_apply]
  have hval (x y : fixedPoints P X) :
      brauerFixedPointRestriction R G (X × X) P (fixedPointsSubmoduleMap P Φ.toLinearMap hΦ
        (fixedPointsSubalgebraEquivFixedPointsSubmodule R (Module.End R (X → R)) P
          ⟨f.1, fixedPoints_subalgebra_antitone le_top f.2⟩))
        ⟨(x.1, y.1), fun u ↦ Prod.ext (x.2 u) (y.2 u)⟩ =
        f.1 (Pi.single y.1 (1 : R)) x.1 := by
    simp [brauerFixedPointRestriction_apply, fixedPointsSubmoduleMap_coe, Φ, endFunEquivMatrixFun]
  have hker_eq : (∀ x : fixedPoints P (X × X),
      brauerFixedPointRestriction R G (X × X) P (fixedPointsSubmoduleMap P Φ.toLinearMap hΦ
        (fixedPointsSubalgebraEquivFixedPointsSubmodule R (Module.End R (X → R)) P
          ⟨f.1, fixedPoints_subalgebra_antitone le_top f.2⟩)) x = 0) ↔
      ∀ x y : fixedPoints P X, f.1 (Pi.single y.1 (1 : R)) x.1 = 0 :=
    ⟨fun h x y ↦ hval x y ▸ h ⟨(x.1, y.1), fun u ↦ Prod.ext (x.2 u) (y.2 u)⟩,
      fun h ⟨⟨x, y⟩, hxy⟩ ↦ (hval ⟨x, fun u ↦ congrArg Prod.fst (hxy u)⟩
        ⟨y, fun u ↦ congrArg Prod.snd (hxy u)⟩).trans
        (h ⟨x, fun u ↦ congrArg Prod.fst (hxy u)⟩ ⟨y, fun u ↦ congrArg Prod.snd (hxy u)⟩)⟩
  rw [hker_eq]
  refine ⟨fun hbr x y ↦ ?_, fun hzero ↦ LinearMap.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun m ↦ ?_⟩
  · have hq := LinearMap.congr_fun hbr
      (Submodule.Quotient.mk (brauerFixedPointInclusion R G X P (Pi.single y (1 : R))))
    rw [brauerQuotientLinearMap_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero,
      properSubgroupTraceSubmodule_eq_ker_brauerFixedPointRestriction (X := X) hp hP hpR,
      LinearMap.mem_ker] at hq
    have hu_eq : (brauerFixedPointInclusion R G X P (Pi.single y (1 : R)) : X → R) =
        Pi.single y.1 (1 : R) := funext fun z ↦ by
      rw [brauerFixedPointInclusion_coe_apply]
      by_cases h1 : z ∈ fixedPoints P X
      · simp [h1, Pi.single_apply, Subtype.ext_iff]
      · simp [h1, show z ≠ y.1 from fun h ↦ h1 (h ▸ y.2)]
    simpa [hu_eq, brauerFixedPointRestriction_apply, fixedPointsSubmoduleMap_coe]
      using congrFun hq x
  · rw [brauerQuotientLinearMap_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero,
      properSubgroupTraceSubmodule_eq_ker_brauerFixedPointRestriction (X := X) hp hP hpR,
      LinearMap.mem_ker]
    have hm_diff : m - brauerFixedPointInclusion R G X P
          (brauerFixedPointRestriction R G X P m) ∈
        properSubgroupTraceSubmodule R (X → R) P := by
      rw [properSubgroupTraceSubmodule_eq_ker_brauerFixedPointRestriction (X := X) hp hP hpR,
        LinearMap.mem_ker, map_sub, brauerFixedPointRestriction_inclusion, sub_self]
    have hm_tr := properSubgroupTraceSubmodule_le_comap_fixedPointsSubmoduleMap P f.1
      ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top f.1).mpr f.2) hm_diff
    rw [Submodule.mem_comap,
      properSubgroupTraceSubmodule_eq_ker_brauerFixedPointRestriction (X := X) hp hP hpR,
      LinearMap.mem_ker] at hm_tr
    funext x
    have h1 : f.1 m.1 x.1 = f.1 (brauerFixedPointInclusion R G X P
        (brauerFixedPointRestriction R G X P m) : X → R) x.1 := by
      simpa [map_sub, sub_eq_zero, brauerFixedPointRestriction_apply,
        fixedPointsSubmoduleMap_coe] using congrFun hm_tr x
    have hinc : (brauerFixedPointInclusion R G X P
          (brauerFixedPointRestriction R G X P m) : X → R) =
        ∑ y : fixedPoints P X, m.1 y.1 • Pi.single y.1 (1 : R) := funext fun z ↦ by
      rw [brauerFixedPointInclusion_coe_apply, Finset.sum_apply]
      split_ifs with hz
      · rw [Finset.sum_eq_single ⟨z, hz⟩]
        · simp [brauerFixedPointRestriction_apply]
        · intro y _ hne; simp [show z ≠ y.1 from fun h ↦ hne (Subtype.ext h.symm)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · exact (Finset.sum_eq_zero fun y _ ↦ by
          simp [show z ≠ y.1 from fun h ↦ hz (h ▸ y.2)]).symm
    rw [brauerFixedPointRestriction_apply, fixedPointsSubmoduleMap_coe, h1, hinc, map_sum,
      Finset.sum_apply]
    exact Finset.sum_eq_zero fun y _ ↦ by rw [map_smul, Pi.smul_apply, hzero x y, smul_zero]

/-- On a $p$-permutation module $M$, a $G$-equivariant endomorphism $f \in \mathrm{End}_R(M)^G$
vanishes on $M(P)$ iff it lies in $(\mathrm{End}_R(M))_{<P}^P$. -/
theorem brauerQuotientLinearMap_eq_zero_iff_mem_relativeTraceSumIdeal
    {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] {p : ℕ} {P : Subgroup G} [Finite P]
    (hp : p.Prime) (hP : IsPGroup p P) (hpR : (p : R) = 0) (hM : IsPPermutationModule R G M)
    (f : FixedPoints.subalgebra R (Module.End R M) (⊤ : Subgroup G)) :
    brauerQuotientLinearMap P f.1
        ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top f.1).mpr f.2) = 0 ↔
      (⟨f.1, fixedPoints_subalgebra_antitone le_top f.2⟩ :
        FixedPoints.subalgebra R (Module.End R M) P) ∈
        relativeTraceSumIdeal R (Module.End R M) P := by
  rcases isPPermutationModule_iff_exists_retract.mp hM with ⟨n, act, i₀, r₀, hi₀, hr₀, hri₀⟩
  let : MulAction G (Fin n) := act
  let : DistribMulAction G (Fin n →₀ R) := instDistribMulActionPermFinsupp R G (Fin n)
  let : SMulCommClass G R (Fin n → R) := instSMulCommClassPermFun R R G (Fin n)
  let eF := Finsupp.linearEquivFunOnFinite R R (Fin n)
  let i : M →ₗ[R] (Fin n → R) := eF.toLinearMap.comp i₀
  let r : (Fin n → R) →ₗ[R] M := r₀.comp eF.symm.toLinearMap
  have hi : IsEquivariantLinearMap G i := (isEquivariantLinearMap_iff).mpr fun g m ↦ by
    change eF (i₀ (g • m)) = g • eF (i₀ m)
    have h := (isEquivariantLinearMap_iff).mp hi₀ g m
    change i₀ (g • m) = permutationAction R G (Fin n) g (i₀ m) at h
    rw [h, linearEquivFunOnFinite_permutationAction_apply]
  have hr : IsEquivariantLinearMap G r := (isEquivariantLinearMap_iff).mpr fun g v ↦ by
    change r₀ (eF.symm (g • v)) = g • r₀ (eF.symm v)
    have h := (isEquivariantLinearMap_iff).mp hr₀ g (eF.symm v)
    change r₀ (permutationAction R G (Fin n) g (eF.symm v)) = g • r₀ (eF.symm v) at h
    rw [show eF.symm (g • v) = permutationAction R G (Fin n) g (eF.symm v) from eF.injective
      (by rw [eF.apply_symm_apply, linearEquivFunOnFinite_permutationAction_apply,
        eF.apply_symm_apply]), h]
  have hri_apply (m : M) : r (i m) = m := by
    change r₀ (eF.symm (eF (i₀ m))) = m; rw [eF.symm_apply_apply]; exact LinearMap.congr_fun hri₀ m
  let Ψ : Module.End R M →ₗ[R] Module.End R (Fin n → R) :=
    { toFun := fun h ↦ i.comp (h.comp r),
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add],
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul] }
  let Θ : Module.End R (Fin n → R) →ₗ[R] Module.End R M :=
    { toFun := fun k ↦ r.comp (k.comp i),
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add],
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul] }
  have hΨ : IsEquivariantLinearMap G Ψ := (isEquivariantLinearMap_iff).mpr fun g h ↦
    LinearMap.ext fun v ↦ by
      change i (g • h (g⁻¹ • r v)) = g • i (h (r (g⁻¹ • v)))
      rw [isEquivariantLinearMap_iff.mp hi g _, isEquivariantLinearMap_iff.mp hr g⁻¹ v]
  have hΘ : IsEquivariantLinearMap G Θ := (isEquivariantLinearMap_iff).mpr fun g k ↦
    LinearMap.ext fun m ↦ by
      change r (g • k (g⁻¹ • i m)) = g • r (k (i (g⁻¹ • m)))
      rw [isEquivariantLinearMap_iff.mp hr g _, isEquivariantLinearMap_iff.mp hi g⁻¹ m]
  let f' : FixedPoints.subalgebra R (Module.End R (Fin n → R)) (⊤ : Subgroup G) :=
    ⟨Ψ f.1, (isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top (Ψ f.1)).mp
      ((isEquivariantLinearMap_iff).mpr fun g v ↦ by
        change i (f.1 (r (g • v))) = g • i (f.1 (r v))
        rw [isEquivariantLinearMap_iff.mp hr g v,
          isEquivariantLinearMap_iff.mp ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top
            f.1).mpr f.2) g (r v), isEquivariantLinearMap_iff.mp hi g _])⟩
  have hbr_iff : brauerQuotientLinearMap P f.1
        ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top f.1).mpr f.2) = 0 ↔
      brauerQuotientLinearMap P f'.1
        ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top f'.1).mpr f'.2) = 0 := by
    have hcomp1 : brauerQuotientLinearMap P f'.1
          ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top f'.1).mpr f'.2) =
        (brauerQuotientLinearMap P i hi).comp ((brauerQuotientLinearMap P f.1
          ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top f.1).mpr f.2)).comp
          (brauerQuotientLinearMap P r hr)) :=
      (brauerQuotientLinearMap_comp P i hi (f.1.comp r)
        (((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top f.1).mpr f.2).comp hr)).trans
        (congrArg (LinearMap.comp _) (brauerQuotientLinearMap_comp P f.1
          ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top f.1).mpr f.2) r hr))
    refine ⟨fun h0 ↦ by rw [hcomp1, h0, LinearMap.zero_comp, LinearMap.comp_zero], fun h0 ↦ ?_⟩
    have hid : (brauerQuotientLinearMap P r hr).comp (brauerQuotientLinearMap P i hi) =
        LinearMap.id := by
      rw [← brauerQuotientLinearMap_comp P r hr i hi]
      convert brauerQuotientLinearMap_id (R := R) (G := G) (M := M) (P := P)
      exact LinearMap.ext hri_apply
    rw [show brauerQuotientLinearMap P f.1
        ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top f.1).mpr f.2) =
        (brauerQuotientLinearMap P r hr).comp ((brauerQuotientLinearMap P f'.1
          ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top f'.1).mpr f'.2)).comp
          (brauerQuotientLinearMap P i hi)) by
        rw [hcomp1, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hid, LinearMap.id_comp,
          LinearMap.comp_assoc, hid, LinearMap.comp_id],
      h0, LinearMap.zero_comp, LinearMap.comp_zero]
  have htr_iff : (⟨f.1, fixedPoints_subalgebra_antitone le_top f.2⟩ :
        FixedPoints.subalgebra R (Module.End R M) P) ∈
        relativeTraceSumIdeal R (Module.End R M) P ↔
      (⟨f'.1, fixedPoints_subalgebra_antitone le_top f'.2⟩ :
        FixedPoints.subalgebra R (Module.End R (Fin n → R)) P) ∈
        relativeTraceSumIdeal R (Module.End R (Fin n → R)) P := by
    rw [mem_relativeTraceSumIdeal_iff_mem_properSubgroupTraceSubmodule,
      mem_relativeTraceSumIdeal_iff_mem_properSubgroupTraceSubmodule]
    have hf' : fixedPointsSubalgebraEquivFixedPointsSubmodule R (Module.End R (Fin n → R)) P
          ⟨f'.1, fixedPoints_subalgebra_antitone le_top f'.2⟩ =
        fixedPointsSubmoduleMap P Ψ hΨ
          (fixedPointsSubalgebraEquivFixedPointsSubmodule R (Module.End R M) P
            ⟨f.1, fixedPoints_subalgebra_antitone le_top f.2⟩) :=
      Subtype.ext (by simp [f', Ψ])
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [hf']; exact properSubgroupTraceSubmodule_le_comap_fixedPointsSubmoduleMap P Ψ hΨ h
    · have hback : fixedPointsSubmoduleMap P Θ hΘ (fixedPointsSubmoduleMap P Ψ hΨ
          (fixedPointsSubalgebraEquivFixedPointsSubmodule R (Module.End R M) P
            ⟨f.1, fixedPoints_subalgebra_antitone le_top f.2⟩)) =
          fixedPointsSubalgebraEquivFixedPointsSubmodule R (Module.End R M) P
            ⟨f.1, fixedPoints_subalgebra_antitone le_top f.2⟩ :=
        Subtype.ext <| LinearMap.ext fun m ↦ by
          simp only [fixedPointsSubmoduleMap_coe,
            coe_fixedPointsSubalgebraEquivFixedPointsSubmodule_apply]
          dsimp [Θ, Ψ]; simp only [hri_apply]
      have hm := properSubgroupTraceSubmodule_le_comap_fixedPointsSubmoduleMap P Θ hΘ h
      rw [Submodule.mem_comap, hf', hback] at hm; exact hm
  rw [hbr_iff, htr_iff]
  exact brauerQuotientLinearMap_eq_zero_iff_mem_relativeTraceSumIdeal_fun hp hP hpR f'

/-- **Trace defect group vs. Broué–Brauer vertex equivalence**: on a $p$-permutation $RG$-module
$M$ with $p$ prime and $(p : R) = 0$, $D$ is a trace defect group of $e$ iff $D$ is a Broué–Brauer
vertex of $e$. -/
theorem isTraceDefectGroup_end_iff_isBroueBrauerVertex {R G M : Type*} [CommRing R] [Group G]
    [Finite G] [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    {p : ℕ} (hp : p.Prime) (hpR : (p : R) = 0) (hM : IsPPermutationModule R G M)
    {e : FixedPoints.subalgebra R (Module.End R M) (⊤ : Subgroup G)}
    (he : IsIdempotentElem e) [IsLocalRing he.Corner] (D : Subgroup G) :
    IsTraceDefectGroup p e D ↔
      IsBroueBrauerVertex p e.1
        ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top e.1).mpr e.2) D := by
  have hfwd : ∀ D' : Subgroup G, IsTraceDefectGroup p e D' → IsBroueBrauerVertex p e.1
      ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top e.1).mpr e.2) D' := fun D' hD' ↦ by
    let : Finite D' := inferInstance
    refine ⟨hp, hD'.isPGroup, ?_, fun Q hDQ _hQp hQne ↦ ?_⟩
    · have hmk := brauerAlgebraMk_ne_zero_of_isTraceDefectGroup he hD'
      rwa [ne_eq, brauerAlgebraMk_eq_zero_iff,
        ← brauerQuotientLinearMap_eq_zero_iff_mem_relativeTraceSumIdeal hp hD'.isPGroup hpR hM]
        at hmk
    · let : Fintype ((⊤ : Subgroup G) ⧸ D'.subgroupOf ⊤) := Fintype.ofFinite _
      obtain ⟨g, hg⟩ := isSubconjugate_of_mem_relativeTraceIdeal_of_brauerQuotientLinearMap_ne_zero
        hD'.mem_relativeTraceIdeal hQne
      exact (Subgroup.eq_of_le_of_card_ge hDQ
        ((card_conj_smul g D') ▸ Subgroup.card_le_of_le hg)).symm
  refine ⟨hfwd D, fun hV ↦ ?_⟩
  obtain ⟨D', hD'⟩ := exists_isTraceDefectGroup hp hpR he
  let : Fintype ((⊤ : Subgroup G) ⧸ D'.subgroupOf ⊤) := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := isSubconjugate_of_mem_relativeTraceIdeal_of_brauerQuotientLinearMap_ne_zero
    hD'.mem_relativeTraceIdeal hV.2.2.1
  have hDg := hD'.conj_smul g
  have hDeq : D = MulAut.conj g • D' := (hV.2.2.2 _ hg (hfwd _ hDg).2.1 (hfwd _ hDg).2.2.1).symm
  rw [hDeq]; exact hDg

end EndomorphismEquivalence

end TraceDefectGroups

section Witnesses

open scoped MulAction.BrauerAlg PaperLib.RepresentationTheory.Modular.EndConj MulAction.PermFun

private abbrev S3 := Equiv.Perm (Fin 3)

private abbrev A3 := alternatingGroup (Fin 3)

private lemma coeff_mul_eq_sum {R H : Type*} [CommRing R] [Group H] [Fintype H]
    (x y : MonoidAlgebra R H) (m : H) :
    (x * y).coeff m = ∑ m₁ : H, x.coeff m₁ * y.coeff (m₁⁻¹ * m) := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.sum_eq_single (m₁⁻¹ * m)]
  · simp
  · intro m₂ _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (eq_inv_mul_iff_mul_eq.mpr h) hne
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma monoidAlgebra_coeff_conj_eq {R G : Type*} [CommRing R] [Group G] {P : Subgroup G}
    (a : FixedPoints.subalgebra R (MonoidAlgebra R G) P) (u : P) (x : G) :
    a.1.coeff ((u : G) * x * (u : G)⁻¹) = a.1.coeff x := by
  have h := (FixedPoints.mem_subalgebra.mp a.2) u⁻¹
  rw [Subgroup.smul_def] at h
  simpa [monoidAlgebraConjAction_coeff_smul] using
    congrArg (fun z : MonoidAlgebra R G ↦ z.coeff x) h

private lemma perm_fin_three_conj_classes (g : S3) :
    g = 1 ∨ (∃ u : S3, u * Equiv.swap 0 1 * u⁻¹ = g) ∨
      (∃ u : S3, u * (Equiv.swap 0 1 * Equiv.swap 1 2) * u⁻¹ = g) := by
  revert g; decide

private lemma perm_fin_three_sub_sq_zero
    (x : FixedPoints.subalgebra (ZMod 3) (MonoidAlgebra (ZMod 3) S3) (⊤ : Subgroup S3)) :
    let c₁ := x.1.coeff (1 : S3)
    let c₃ := x.1.coeff (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)
    (x - (c₁ - c₃) • (1 : FixedPoints.subalgebra (ZMod 3) (MonoidAlgebra (ZMod 3) S3)
      (⊤ : Subgroup S3))) ^ 2 = 0 := by
  intro c₁ c₃
  let S := FixedPoints.subalgebra (ZMod 3) (MonoidAlgebra (ZMod 3) S3) (⊤ : Subgroup S3)
  let n : S := x - (c₁ - c₃) • 1; let c₂ := x.1.coeff (Equiv.swap (0 : Fin 3) 1)
  have hcoeff (g : S3) : n.1.coeff g = if g.sign = 1 then c₃ else c₂ := by
    rw [show n.1.coeff g = x.1.coeff g - (c₁ - c₃) * (1 : MonoidAlgebra (ZMod 3) S3).coeff g by
      simp [n, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_smul, smul_eq_mul]]
    rcases perm_fin_three_conj_classes g with rfl | ⟨u, hu⟩ | ⟨u, hu⟩
    · simp [c₁, c₃, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
    · have hne : g ≠ 1 := hu ▸ (by decide : ∀ u : S3, u * Equiv.swap 0 1 * u⁻¹ ≠ 1) u
      have hsign : g.sign ≠ 1 := by
        rw [← hu, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]; decide
      have hxc : x.1.coeff g = c₂ := hu ▸ monoidAlgebra_coeff_conj_eq x ⟨u, trivial⟩ _
      simp [hsign, hxc, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, hne]
    · have hne : g ≠ 1 :=
        hu ▸ (by decide : ∀ u : S3, u * (Equiv.swap 0 1 * Equiv.swap 1 2) * u⁻¹ ≠ 1) u
      have hsign : g.sign = 1 := by
        rw [← hu, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]; decide
      have hxc : x.1.coeff g = c₃ := hu ▸ monoidAlgebra_coeff_conj_eq x ⟨u, trivial⟩ _
      simp [hsign, hxc, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, hne]
  refine Subtype.ext <| MonoidAlgebra.coeff_inj.mp <| Finsupp.ext fun g ↦ ?_
  rw [sq, ZeroMemClass.coe_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  change (n * n).1.coeff g = 0; rw [Subalgebra.coe_mul, coeff_mul_eq_sum]; simp_rw [hcoeff]
  by_cases hg : g.sign = 1
  · have hsplit (h : S3) : (if h.sign = 1 then c₃ else c₂) *
        (if (h⁻¹ * g).sign = 1 then c₃ else c₂) =
        (if h.sign = 1 then c₃ * c₃ else 0) + (if h.sign ≠ 1 then c₂ * c₂ else 0) := by
      by_cases hh : h.sign = 1 <;> simp [hh, hg]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [show (Finset.univ.filter (fun h : S3 ↦ h.sign = 1)).card = 3 from by decide,
      show (Finset.univ.filter (fun h : S3 ↦ h.sign ≠ 1)).card = 3 from by decide,
      show ((3 : ℕ) : ZMod 3) = 0 from by decide, zero_mul, zero_mul, add_zero]
  · have hg' : g.sign = -1 := (Int.units_eq_one_or g.sign).resolve_left hg
    have hconst (h : S3) : (if h.sign = 1 then c₃ else c₂) *
        (if (h⁻¹ * g).sign = 1 then c₃ else c₂) = c₃ * c₂ := by
      rcases Int.units_eq_one_or h.sign with hh | hh <;> simp [hh, hg', mul_comm]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, show ((3 : ℕ).factorial : ZMod 3) = 0 from by decide, zero_mul]

/-- Positive witness: $1 \in (\mathbb{F}_3[\mathfrak{S}_3])^{\mathfrak{S}_3}$ has a local
corner ring. -/
theorem isLocalRing_one_corner_fixedPointsSubalgebra_perm_fin_three :
    IsLocalRing (IsIdempotentElem.one (M := FixedPoints.subalgebra (ZMod 3)
      (MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3)))
      (⊤ : Subgroup (Equiv.Perm (Fin 3))))).Corner := by
  let S := FixedPoints.subalgebra (ZMod 3) (MonoidAlgebra (ZMod 3) S3) (⊤ : Subgroup S3)
  have : Nontrivial (IsIdempotentElem.one (M := S)).Corner := ⟨⟨1, 0, fun h ↦ by
    have h1 := congrArg (fun z : (IsIdempotentElem.one (M := S)).Corner ↦
      (z.1.1 : MonoidAlgebra (ZMod 3) S3).coeff 1) h
    simp [IsIdempotentElem.Corner.val_one, IsIdempotentElem.Corner.val_zero] at h1⟩⟩
  refine { isUnit_or_isUnit_of_add_one := fun {a b} hab ↦ ?_ }
  let r : ZMod 3 := a.1.1.coeff 1 - a.1.1.coeff (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)
  let n : S := a.1 - r • 1
  have hn2 : n * n = 0 := by rw [← sq]; exact perm_fin_three_sub_sq_zero a.1
  by_cases hr : r = 0
  · right
    have hbn : b.1 = 1 - n := by
      have h1 := congrArg (fun z : (IsIdempotentElem.one (M := S)).Corner ↦ z.1) hab
      rw [IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_one,
        show a.1 = n from by simp [n, hr]] at h1; exact eq_sub_of_add_eq' h1
    refine ⟨⟨b, IsIdempotentElem.one.compress (1 + n), Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩ <;>
      simp [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_one,
        IsIdempotentElem.val_compress, hbn, sub_mul, mul_sub, mul_add, add_mul, hn2]
  · left
    have hr2 : r * r = 1 := (by decide : ∀ u : ZMod 3, u ≠ 0 → u * u = 1) r hr
    have hrr : (r • (1 : S)) * (r • 1) = 1 := by
      rw [smul_mul_assoc, one_mul, smul_smul, hr2, one_smul]
    have hrn : (r • (1 : S)) * n = r • n := by rw [smul_mul_assoc, one_mul]
    have hnr : n * (r • (1 : S)) = r • n := by rw [mul_smul_comm, mul_one]
    have hmul1 : (r • (1 : S) + n) * (r • 1 - n) = 1 := by
      rw [add_mul, mul_sub (r • (1 : S)), mul_sub n, hrr, hrn, hnr, hn2]; abel
    have hmul2 : (r • (1 : S) - n) * (r • 1 + n) = 1 := by
      rw [sub_mul, mul_add (r • (1 : S)), mul_add n, hrr, hrn, hnr, hn2]; abel
    have han : a.1 = r • (1 : S) + n := by simp [n]
    refine ⟨⟨a, IsIdempotentElem.one.compress (r • 1 - n), Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩ <;>
      simp [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_one,
        IsIdempotentElem.val_compress, han, hmul1, hmul2]

private lemma subgroup_eq_A3_of_isPGroup_of_ne_bot {D : Subgroup S3} (hD : IsPGroup 3 D)
    (hD_ne : D ≠ ⊥) : D = A3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).mp hD
  have hk0 : k ≠ 0 := fun h0 ↦ hD_ne (Subgroup.card_eq_one.mp (by rw [hk, h0, pow_zero]))
  have hdvd : Nat.card D ∣ 6 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial] using
      Subgroup.card_dvd_of_le (le_top : D ≤ ⊤)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hm0 : m = 0 := by
    by_contra h
    have : 9 ∣ 6 := dvd_trans (pow_dvd_pow 3 (Nat.succ_le_succ (Nat.pos_of_ne_zero h)))
      (hm ▸ hk ▸ hdvd)
    omega
  have hcard3 : Nat.card D = 3 := by rw [hk, hm, hm0, pow_one]
  let : Fintype D := Fintype.ofFinite D
  have hcardD : Fintype.card D = 3 := (Nat.card_eq_fintype_card (α := D)).symm.trans hcard3
  refine Subgroup.eq_of_le_of_card_ge (fun d hd ↦ ?_)
    (by rw [hcard3, nat_card_alternatingGroup, Nat.card_fin]; decide)
  rw [Equiv.Perm.mem_alternatingGroup]
  obtain ⟨t, ht⟩ := hcardD ▸ orderOf_dvd_card (x := (⟨d, hd⟩ : D))
  have hs : (Equiv.Perm.sign d) ^ 3 = 1 := by
    rw [← map_pow, show d ^ 3 = 1 from by
      have hdord : d ^ orderOf (⟨d, hd⟩ : D) = 1 :=
        congrArg Subtype.val (pow_orderOf_eq_one (⟨d, hd⟩ : D))
      rw [show d ^ 3 = d ^ (orderOf (⟨d, hd⟩ : D) * t) from congrArg (d ^ ·) ht,
        pow_mul, hdord, one_pow], map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign d) with h1 | h1
  · exact h1
  · rw [h1] at hs; exact absurd hs (by decide)

/-- Positive witness: $A_3$ is a trace defect group at $3$ of
$1 \in (\mathbb{F}_3[\mathfrak{S}_3])^{\mathfrak{S}_3}$. -/
theorem isTraceDefectGroup_one_alternatingGroup_fin_three :
    IsTraceDefectGroup 3 (1 : FixedPoints.subalgebra (ZMod 3)
      (MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3))) (⊤ : Subgroup (Equiv.Perm (Fin 3))))
      (alternatingGroup (Fin 3)) := by
  have := isLocalRing_one_corner_fixedPointsSubalgebra_perm_fin_three
  obtain ⟨D, hD⟩ := exists_isTraceDefectGroup (R := ZMod 3) (A := MonoidAlgebra (ZMod 3) S3)
    (G := S3) Nat.prime_three (by decide) IsIdempotentElem.one
  have hD_ne : D ≠ ⊥ := fun h0 ↦ by
    rw [h0] at hD; exact one_not_mem_relativeTraceIdeal_bot_perm_fin_three
      (by convert hD.mem_relativeTraceIdeal)
  rwa [subgroup_eq_A3_of_isPGroup_of_ne_bot hD.isPGroup hD_ne] at hD

/-- Negative witness: $\bot$ is not a trace defect group at $3$ of
$1 \in (\mathbb{F}_3[\mathfrak{S}_3])^{\mathfrak{S}_3}$. -/
theorem not_isTraceDefectGroup_one_bot_perm_fin_three :
    ¬ IsTraceDefectGroup 3 (1 : FixedPoints.subalgebra (ZMod 3)
      (MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3))) (⊤ : Subgroup (Equiv.Perm (Fin 3)))) ⊥ :=
  fun hD ↦ one_not_mem_relativeTraceIdeal_bot_perm_fin_three (by convert hD.mem_relativeTraceIdeal)

/-- Negative witness: $\top$ is not a trace defect group at $3$ of
$1 \in (\mathbb{F}_3[\mathfrak{S}_3])^{\mathfrak{S}_3}$ (since $\mathfrak{S}_3$ is not a
$3$-group). -/
theorem not_isTraceDefectGroup_one_top_perm_fin_three :
    ¬ IsTraceDefectGroup 3 (1 : FixedPoints.subalgebra (ZMod 3)
      (MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3))) (⊤ : Subgroup (Equiv.Perm (Fin 3)))) ⊤ := by
  intro hD
  have hord := hD.isPGroup ⟨Equiv.swap (0 : Fin 3) 1, trivial⟩
  rcases hord with ⟨k, hk⟩
  have hsq : (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1 := by decide
  have hk2 : (⟨Equiv.swap (0 : Fin 3) 1, trivial⟩ : (⊤ : Subgroup S3)) ^ 2 = 1 := Subtype.ext hsq
  have hdvd : orderOf (⟨Equiv.swap (0 : Fin 3) 1, trivial⟩ : (⊤ : Subgroup S3)) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one hk2
  have hdvd3 : orderOf (⟨Equiv.swap (0 : Fin 3) 1, trivial⟩ : (⊤ : Subgroup S3)) ∣ 3 ^ k :=
    orderOf_dvd_of_pow_eq_one hk
  have hne1 : orderOf (⟨Equiv.swap (0 : Fin 3) 1, trivial⟩ : (⊤ : Subgroup S3)) ≠ 1 := fun h1 ↦ by
    have hsw : Equiv.swap (0 : Fin 3) 1 = 1 :=
      congrArg Subtype.val (orderOf_eq_one_iff.mp h1)
    exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1) hsw
  have h2 : orderOf (⟨Equiv.swap (0 : Fin 3) 1, trivial⟩ : (⊤ : Subgroup S3)) = 2 :=
    (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hne1
  rw [h2] at hdvd3
  exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hdvd3)

private def permFinThreeTrivEnd : Module.End (ZMod 3) (S3 ⧸ A3 → ZMod 3) where
  toFun f _ := (2 : ZMod 3) * (f 1 + f (QuotientGroup.mk (Equiv.swap 0 1)))
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; ring
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma permFinThreeTrivEnd_equivariant : IsEquivariantLinearMap S3 permFinThreeTrivEnd := by
  rw [isEquivariantLinearMap_iff]; intro g f; funext x
  change (2 : ZMod 3) * ((g • f) 1 + (g • f) (QuotientGroup.mk (Equiv.swap 0 1))) =
    (g • permFinThreeTrivEnd f) x
  rw [permFun_smul_apply]
  change (2 : ZMod 3) * (f (g⁻¹ • 1) + f (g⁻¹ • QuotientGroup.mk (Equiv.swap 0 1))) =
    (2 : ZMod 3) * (f 1 + f (QuotientGroup.mk (Equiv.swap 0 1)))
  rcases Int.units_eq_one_or g.sign with hg | hg
  · rw [show g⁻¹ • (1 : S3 ⧸ A3) = 1 from by
        rw [show (1 : S3 ⧸ A3) = QuotientGroup.mk 1 from rfl, MulAction.Quotient.smul_mk,
          smul_eq_mul, QuotientGroup.eq, Equiv.Perm.mem_alternatingGroup]; simp [hg],
      show g⁻¹ • QuotientGroup.mk (Equiv.swap (0 : Fin 3) 1) =
        QuotientGroup.mk (Equiv.swap (0 : Fin 3) 1) from by
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq,
          Equiv.Perm.mem_alternatingGroup]; simp [hg]]
  · have hs : (Equiv.swap (0 : Fin 3) 1).sign = -1 := by decide
    rw [show g⁻¹ • (1 : S3 ⧸ A3) = QuotientGroup.mk (Equiv.swap (0 : Fin 3) 1) from by
        rw [show (1 : S3 ⧸ A3) = QuotientGroup.mk 1 from rfl, MulAction.Quotient.smul_mk,
          smul_eq_mul, mul_one, QuotientGroup.eq, Equiv.Perm.mem_alternatingGroup, map_mul,
          map_inv, map_inv, hs, hg]; decide,
      show g⁻¹ • QuotientGroup.mk (Equiv.swap (0 : Fin 3) 1) = 1 from by
        rw [MulAction.Quotient.smul_mk, smul_eq_mul,
          show (1 : S3 ⧸ A3) = QuotientGroup.mk 1 from rfl, QuotientGroup.eq,
          Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, map_mul, map_inv, hs, hg]; decide,
      add_comm]

/-- Equivariant projection onto the trivial summand of $\mathbb{F}_3[\mathfrak{S}_3 / A_3]$. -/
def permFinThreeCosetTrivProj :
    FixedPoints.subalgebra (ZMod 3)
      (Module.End (ZMod 3) (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3) → ZMod 3))
      (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
  ⟨permFinThreeTrivEnd,
    (isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top _).mp permFinThreeTrivEnd_equivariant⟩

/-- Evaluation of `PaperLib.RepresentationTheory.Modular.permFinThreeCosetTrivProj` on a
function. -/
@[simp, grind =] lemma permFinThreeCosetTrivProj_apply
    (f : Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3) → ZMod 3)
    (x : Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :
    permFinThreeCosetTrivProj.1 f x =
      (2 : ZMod 3) * (f 1 + f (QuotientGroup.mk (Equiv.swap 0 1))) := by rfl

/-- `PaperLib.RepresentationTheory.Modular.permFinThreeCosetTrivProj` is idempotent. -/
theorem isIdempotentElem_permFinThreeCosetTrivProj :
    IsIdempotentElem permFinThreeCosetTrivProj :=
  Subtype.ext <| LinearMap.ext fun f ↦ funext fun x ↦ by
    change permFinThreeCosetTrivProj.1 (permFinThreeCosetTrivProj.1 f) x =
      permFinThreeCosetTrivProj.1 f x
    simp only [permFinThreeCosetTrivProj_apply]
    calc (2 : ZMod 3) * (2 * (f 1 + f (QuotientGroup.mk (Equiv.swap 0 1))) +
          2 * (f 1 + f (QuotientGroup.mk (Equiv.swap 0 1))))
        = (2 * (2 + 2)) * (f 1 + f (QuotientGroup.mk (Equiv.swap 0 1))) := by ring
      _ = 2 * (f 1 + f (QuotientGroup.mk (Equiv.swap 0 1))) := by
          rw [show (2 : ZMod 3) * (2 + 2) = 2 from by decide]

/-- The corner ring of `PaperLib.RepresentationTheory.Modular.permFinThreeCosetTrivProj` is
local (isomorphic to $\mathbb{F}_3$). -/
theorem isLocalRing_corner_permFinThreeCosetTrivProj :
    IsLocalRing isIdempotentElem_permFinThreeCosetTrivProj.Corner := by
  have : Nontrivial isIdempotentElem_permFinThreeCosetTrivProj.Corner := ⟨⟨1, 0, fun h ↦ by
    have h1 := congrArg (fun z : isIdempotentElem_permFinThreeCosetTrivProj.Corner ↦
      z.1.1 (fun _ ↦ 1) 1) h
    simp only [IsIdempotentElem.Corner.val_one, IsIdempotentElem.Corner.val_zero,
      permFinThreeCosetTrivProj_apply] at h1
    exact (by decide : (2 : ZMod 3) * (1 + 1) ≠ 0) h1⟩⟩
  refine { isUnit_or_isUnit_of_add_one := fun {a b} hab ↦ ?_ }
  let k : ZMod 3 := a.1.1 (fun _ ↦ 1) 1
  have hak : a = k • 1 := by
    refine Subtype.ext <| Subtype.ext <| LinearMap.ext fun f ↦ funext fun x ↦ ?_
    have hf : permFinThreeCosetTrivProj.1 f =
        ((2 : ZMod 3) * (f 1 + f (QuotientGroup.mk (Equiv.swap 0 1)))) •
          (fun _ ↦ (1 : ZMod 3)) :=
      funext fun _ ↦ by simp [permFinThreeCosetTrivProj_apply]
    have h1 : (a.1.1 (fun _ ↦ 1)) x = (a.1.1 (fun _ ↦ 1)) 1 := by
      have hm := isIdempotentElem_permFinThreeCosetTrivProj.mul_corner_val a
      have hL := congrFun (LinearMap.congr_fun (congrArg Subtype.val hm) (fun _ ↦ 1)) x
      have hR := congrFun (LinearMap.congr_fun (congrArg Subtype.val hm) (fun _ ↦ 1)) 1
      change (permFinThreeCosetTrivProj.1 (a.1.1 (fun _ ↦ 1))) x = a.1.1 (fun _ ↦ 1) x at hL
      change (permFinThreeCosetTrivProj.1 (a.1.1 (fun _ ↦ 1))) 1 = a.1.1 (fun _ ↦ 1) 1 at hR
      rw [← hL, ← hR]; rfl
    have h2 : a.1.1 f x = a.1.1 (permFinThreeCosetTrivProj.1 f) x := by
      have hm := congrArg Subtype.val (isIdempotentElem_permFinThreeCosetTrivProj.corner_val_mul a)
      rw [Subalgebra.coe_mul] at hm; exact congrFun (LinearMap.congr_fun hm.symm f) x
    rw [h2, hf, map_smul, Pi.smul_apply, smul_eq_mul, h1]
    change _ = (k • (1 : isIdempotentElem_permFinThreeCosetTrivProj.Corner)).1.1 f x
    rw [IsIdempotentElem.Corner.val_smul, IsIdempotentElem.Corner.val_one]
    simp [k, smul_eq_mul, mul_comm]
  by_cases hk : k = 0
  · right
    have hb : b = 1 := Subtype.ext <| by
      have h1 := congrArg (fun z : isIdempotentElem_permFinThreeCosetTrivProj.Corner ↦ z.1) hab
      rw [IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_one, hak, hk,
        IsIdempotentElem.Corner.val_smul, zero_smul, zero_add] at h1
      exact h1
    rw [hb]; exact isUnit_one
  · left
    have hkk : k * k = 1 := (by decide : ∀ z : ZMod 3, z ≠ 0 → z * z = 1) k hk
    have hsq : (k • (1 : isIdempotentElem_permFinThreeCosetTrivProj.Corner)) * (k • 1) = 1 :=
      Subtype.ext <| by
        rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_smul,
          IsIdempotentElem.Corner.val_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          smul_smul, hkk, one_smul, isIdempotentElem_permFinThreeCosetTrivProj.eq]
    exact ⟨⟨a, k • 1, by rw [hak, hsq], by rw [hak, hsq]⟩, rfl⟩

/-- Positive witness on a $p$-permutation module: $A_3$ is a trace defect group at $3$ of
`PaperLib.RepresentationTheory.Modular.permFinThreeCosetTrivProj`. -/
theorem isTraceDefectGroup_permFinThreeCosetTrivProj :
    IsTraceDefectGroup 3 permFinThreeCosetTrivProj (alternatingGroup (Fin 3)) := by
  have := isLocalRing_corner_permFinThreeCosetTrivProj
  obtain ⟨D, hD⟩ := exists_isTraceDefectGroup Nat.prime_three (by decide)
    isIdempotentElem_permFinThreeCosetTrivProj
  have hD_ne : D ≠ ⊥ := fun h0 ↦ by
    rw [h0] at hD
    let : Fintype ((⊤ : Subgroup S3) ⧸ (⊥ : Subgroup S3).subgroupOf ⊤) := Fintype.ofFinite _
    rcases (mem_relativeTraceIdeal_iff bot_le _).mp hD.mem_relativeTraceIdeal with ⟨a, ha⟩
    have hA_fix : ∀ u : A3, (u : S3) • a.1 = a.1 := fun u ↦ by
      have hinv : ∀ v : S3 ⧸ A3 → ZMod 3, (u : S3) • v = v := fun v ↦ funext fun y ↦ by
        rw [permFun_smul_apply]
        refine QuotientGroup.induction_on y fun z ↦ ?_
        rw [show (u : S3)⁻¹ • QuotientGroup.mk z = ((u⁻¹ : S3) • QuotientGroup.mk z) from rfl,
          show ((u⁻¹ : S3) • QuotientGroup.mk z : S3 ⧸ A3) = QuotientGroup.mk z from by
            rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq,
              Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, map_mul, map_inv,
              Equiv.Perm.mem_alternatingGroup.mp u.2]; simp]
      exact LinearMap.ext fun f ↦ funext fun x ↦ by
        rw [endConjAction_smul_apply, inv_smul_eq_iff.mpr (hinv f).symm]
        exact congrFun (hinv (a.1 f)) x
    let aA : fixedPointsSubmodule (ZMod 3) (Module.End (ZMod 3) (S3 ⧸ A3 → ZMod 3)) A3 :=
      ⟨a.1, hA_fix⟩
    let : Fintype ((⊤ : Subgroup S3) ⧸ A3.subgroupOf ⊤) := Fintype.ofFinite _
    let : Fintype (A3 ⧸ (⊥ : Subgroup S3).subgroupOf A3) := Fintype.ofFinite _
    have hcomp := subgroupRelativeTraceMap_comp (R := ZMod 3)
      (A := Module.End (ZMod 3) (S3 ⧸ A3 → ZMod 3)) (P := ⊤) (D := A3) (Q := ⊥) bot_le le_top a
    have htrA : subgroupRelativeTraceMap (ZMod 3) (Module.End (ZMod 3) (S3 ⧸ A3 → ZMod 3))
        A3 ⊥ a = 0 := Subtype.ext <| by
      rw [show a = ⟨aA.1, fixedPointsSubmodule_antitone bot_le aA.2⟩ from rfl,
        subgroupRelativeTraceMap_of_le bot_le aA,
        show Nat.card (A3 ⧸ (⊥ : Subgroup S3).subgroupOf A3) = 3 from by
          rw [show ((⊥ : Subgroup S3).subgroupOf A3) = ⊥ from by ext ⟨_, _⟩; simp,
            Nat.card_congr QuotientGroup.quotientBot.toEquiv, nat_card_alternatingGroup,
            Nat.card_fin]; rfl,
        show ((3 : ℕ) : ZMod 3) = 0 from by decide, zero_smul]; rfl
    rw [htrA, map_zero, Submodule.coe_zero] at hcomp; rw [← hcomp] at ha
    have hval := congrFun (LinearMap.congr_fun ha (fun _ ↦ 1)) 1
    simp only [permFinThreeCosetTrivProj_apply] at hval
    exact (by decide : (0 : ZMod 3) ≠ 2 * (1 + 1)) hval
  rwa [subgroup_eq_A3_of_isPGroup_of_ne_bot hD.isPGroup hD_ne] at hD

/-- Positive witness matching trace defect groups and Broué–Brauer vertices on a $p$-permutation
module: $A_3$ is a Broué–Brauer vertex at $3$ of
`PaperLib.RepresentationTheory.Modular.permFinThreeCosetTrivProj`. -/
theorem isBroueBrauerVertex_permFinThreeCosetTrivProj :
    IsBroueBrauerVertex 3 permFinThreeCosetTrivProj.1
      ((isEquivariantLinearMap_iff_mem_fixedPointsSubalgebra_top _).mpr permFinThreeCosetTrivProj.2)
      (alternatingGroup (Fin 3)) := by
  have := isLocalRing_corner_permFinThreeCosetTrivProj
  exact (isTraceDefectGroup_end_iff_isBroueBrauerVertex Nat.prime_three (by decide)
    (isPPermutationModule_pi_of_finite _) isIdempotentElem_permFinThreeCosetTrivProj
    (alternatingGroup (Fin 3))).mp isTraceDefectGroup_permFinThreeCosetTrivProj

end Witnesses

end PaperLib.RepresentationTheory.Modular
