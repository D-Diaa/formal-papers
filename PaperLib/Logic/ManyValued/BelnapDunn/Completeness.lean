module

public import PaperLib.Logic.ManyValued.BelnapDunn.NormalForm
public import PaperLib.Order.Lattice.WithBotTop
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Zorn

/-!
# Belnap–Dunn Strong Completeness, Lindenbaum Algebras, and Canonical De Morgan Powerset

This module establishes soundness and strong completeness for $\mathsf{BD}$ and $\mathsf{BD}^*$ over
arbitrary variable carriers `V : Type*` and arbitrary premise sets `Γ`, constructs their
Lindenbaum–Tarski quotient algebras, proves local finiteness and upper-set duality when
`[Fintype V]`, and equips the canonical double powerset with its natural De Morgan algebra
structure:

1. **Syntactic Compactness and Prime Theories** (`BDDeriv.exists_finite`,
   `BDStarDeriv.exists_finite`, `IsPrimeTheory`, `IsPrimeStarTheory`): Zorn's Lemma extension of
   any non-entailing theory `Γ ⊬ φ` to a prime theory separating `φ`.
2. **Soundness and Strong Completeness** (`bddDeriv_iff_validConseq`,
   `bdStarDeriv_iff_validConseq`) and **Conservativity** (`bdStarDeriv_toBDStar_iff`).
3. **Lindenbaum–Tarski Algebras** (`LindenbaumBD V` with `DistribLattice` and `InvolutionLattice` —
   unbounded; `LindenbaumBDStar V` with `InvolutionLattice.DeMorganAlgebra` — bounded), syntactic
   contraposition (`BDDeriv.contrapose`, `BDStarDeriv.contrapose`), and upper-set order isomorphisms
   for finite `V`:
   - `LindenbaumBDStar.orderIsoUpperSet : LindenbaumBDStar V ≃o UpperSet (Finset (Lit V))` and
     the dual inclusion-order isomorphism `LindenbaumBDStar.orderIsoUpperSetDual` onto
     `(UpperSet (Finset (Lit V)))ᵒᵈ`,
   - `LindenbaumBD.instFintype`, `LindenbaumBDStar.instFintype`, and
     `WithBotTop (LindenbaumBD V) ≃o UpperSet (Finset (Lit V))`.
4. **Canonical De Morgan Powerset (`CanonPowerset V`)**: `canonWorldInv`, `canonPowersetNeg`,
   `CanonPowerset.instDeMorganAlgebra`, and `canonPowersetNeg (posExtFinset φ) = posExtFinset φ.neg`
   for both `BDFormula` and `BDStarFormula`.

## Main declarations

- `BDDeriv.exists_finite`, `BDStarDeriv.exists_finite`, `IsPrimeTheory`, `IsPrimeStarTheory`,
  `bddDeriv_iff_validConseq`, `bdStarDeriv_iff_validConseq`, `bdStarDeriv_toBDStar_iff`,
  `BDDeriv.contrapose`, `BDStarDeriv.contrapose`.
- `BDFormula.posExtFinset`, `BDFormula.negExtFinset`, `BDFormula.posUpperSet`,
  `BDFormula.negUpperSet`, `BDFormula.bddDeriv_singleton_iff_posExtFinset_subset`,
  `BDFormula.exists_posUpperSet_eq`, `BDStarFormula.posExtFinset`, `BDStarFormula.negExtFinset`,
  `BDStarFormula.posUpperSet`, `BDStarFormula.negUpperSet`,
  `BDStarFormula.bdStarDeriv_singleton_iff_posExtFinset_subset`,
  `BDStarFormula.exists_posUpperSet_eq`.
- `LindenbaumBD`, `LindenbaumBD.instDistribLattice`, `LindenbaumBD.instInvolutionLattice`,
  `LindenbaumBD.instFintype`, `LindenbaumBD.orderIsoSubtypeUpperSetDual`,
  `LindenbaumBD.orderIsoSubtypeUpperSet`, `LindenbaumBD.withBotTopOrderIsoUpperSet`.
- `LindenbaumBDStar`, `LindenbaumBDStar.instDeMorganAlgebra`, `LindenbaumBDStar.instFintype`,
  `LindenbaumBDStar.orderIsoUpperSetDual`, `LindenbaumBDStar.orderIsoUpperSet`.
- `canonWorldInv`, `canonSetNeg`, `canonPowersetNeg`, `CanonPowerset`,
  `CanonPowerset.instDeMorganAlgebra`, `canonPowersetNeg_posExtFinset_bd`,
  `canonPowersetNeg_posExtFinset_bdStar`.
-/

@[expose] public section

namespace BelnapDunn

/-! ### Syntactic Compactness, Prime Theories, and Strong Completeness -/

section CompletenessBD
universe u
variable {V : Type u}

/-- Syntactic compactness of `BDDeriv`: every derivation uses a finite subset of premises. -/
theorem BDDeriv.exists_finite {Γ : Set (BDFormula V)} {φ : BDFormula V} (h : BDDeriv Γ φ) :
    ∃ Δ : Set (BDFormula V), Δ.Finite ∧ Δ ⊆ Γ ∧ BDDeriv Δ φ := by
  induction h with
  | @hyp _ ψ hm =>
      exact ⟨{ψ}, Set.finite_singleton ψ, Set.singleton_subset_iff.mpr hm,
        .hyp (Set.mem_singleton ψ)⟩
  | @cut Γ₀ Δ₀ _ _ _ ihΔ ihφ =>
      obtain ⟨F₀, hF₀fin, hF₀sub, hF₀der⟩ := ihφ
      choose G hGfin hGsub hGder using fun (x : F₀) ↦ ihΔ x.1 (hF₀sub x.2)
      have hfin : Finite F₀ := hF₀fin.to_subtype
      refine ⟨⋃ x : F₀, G x, Set.finite_iUnion hGfin, Set.iUnion_subset fun x ↦ hGsub x,
        .cut (fun ψ hψ ↦ ?_) (hF₀der.mono fun _ h ↦ h)⟩
      exact (hGder ⟨ψ, hψ⟩).mono (Set.subset_iUnion G ⟨ψ, hψ⟩)
  | @orElim Γ₀ a b δ _ _ iha ihb =>
      obtain ⟨Fa, hFafin, hFasub, hFader⟩ := iha
      obtain ⟨Fb, hFbfin, hFbsub, hFbder⟩ := ihb
      let U : Set (BDFormula V) := (Fa \ {a}) ∪ (Fb \ {b})
      have hUfin : U.Finite := hFafin.sdiff.union hFbfin.sdiff
      have hUsub : U ⊆ Γ₀ := Set.union_subset
        (fun x hx ↦ (Set.mem_insert_iff.mp (hFasub hx.1)).resolve_left hx.2)
        (fun x hx ↦ (Set.mem_insert_iff.mp (hFbsub hx.1)).resolve_left hx.2)
      have hsa : Fa ⊆ insert a U := fun x hx ↦ by
        by_cases hxa : x = a
        · exact hxa ▸ Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Or.inl ⟨hx, hxa⟩)
      have hsb : Fb ⊆ insert b U := fun x hx ↦ by
        by_cases hxb : x = b
        · exact hxb ▸ Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Or.inr ⟨hx, hxb⟩)
      exact ⟨insert (a.or b) U, hUfin.insert _, Set.insert_subset_insert hUsub,
        .orElim (hFader.mono hsa) (hFbder.mono hsb)⟩
  | ax_andLeft φ χ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_andLeft φ χ⟩
  | ax_andRight φ χ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_andRight φ χ⟩
  | ax_orLeft φ χ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_orLeft φ χ⟩
  | ax_orRight φ χ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_orRight φ χ⟩
  | ax_dniOr φ ψ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_dniOr φ ψ⟩
  | ax_andIntro φ χ =>
      exact ⟨_, (Set.finite_singleton χ).insert φ, Set.Subset.rfl, .ax_andIntro φ χ⟩
  | ax_dneOr φ ψ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_dneOr φ ψ⟩
  | ax_orIdem φ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_orIdem φ⟩
  | ax_orAssoc φ χ ψ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_orAssoc φ χ ψ⟩
  | ax_andOrDistrib φ χ ψ =>
      exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_andOrDistrib φ χ ψ⟩
  | ax_orAndDistrib φ χ ψ =>
      exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_orAndDistrib φ χ ψ⟩
  | ax_deMorganAndLeft φ χ ψ =>
      exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_deMorganAndLeft φ χ ψ⟩
  | ax_deMorganAndRight φ χ ψ =>
      exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_deMorganAndRight φ χ ψ⟩
  | ax_deMorganOrLeft φ χ ψ =>
      exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_deMorganOrLeft φ χ ψ⟩
  | ax_deMorganOrRight φ χ ψ =>
      exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_deMorganOrRight φ χ ψ⟩

/-- A `BD`-theory `T` is *prime* if it is deductively closed, nontrivial (`T ≠ univ`), and has the
disjunction property (`ψ ∨ χ ∈ T → ψ ∈ T ∨ χ ∈ T`). -/
structure IsPrimeTheory (T : Set (BDFormula V)) : Prop where
  /-- Deductive closure under `BDDeriv`. -/
  closed : ∀ {ψ}, BDDeriv T ψ → ψ ∈ T
  /-- Properness: at least one formula is omitted. -/
  ne_univ : T ≠ Set.univ
  /-- Disjunction property. -/
  or_mem : ∀ {ψ χ}, ψ.or χ ∈ T → ψ ∈ T ∨ χ ∈ T

/-- Lindenbaum prime extension lemma for `BDDeriv`: if `¬ BDDeriv Γ φ`, there exists a prime theory
`T ⊇ Γ` with `φ ∉ T`. -/
theorem exists_isPrimeTheory_of_not_bddDeriv {Γ : Set (BDFormula V)} {φ : BDFormula V}
    (hnd : ¬ BDDeriv Γ φ) : ∃ T : Set (BDFormula V), Γ ⊆ T ∧ φ ∉ T ∧ IsPrimeTheory T := by
  let S : Set (Set (BDFormula V)) := {Δ | Γ ⊆ Δ ∧ ¬ BDDeriv Δ φ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ Δ ∈ c, Δ ⊆ ub := by
    intro c hcS hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun Δ hΔ ↦ Set.subset_sUnion_of_mem hΔ⟩
    · obtain ⟨Δ₀, hΔ₀⟩ := hne
      exact (hcS hΔ₀).1.trans (Set.subset_sUnion_of_mem hΔ₀)
    · intro hder
      obtain ⟨F, hFfin, hFsub, hFder⟩ := hder.exists_finite
      rw [Set.sUnion_eq_biUnion] at hFsub
      obtain ⟨Δ, hΔc, hFΔ⟩ := hch.directedOn.exists_mem_subset_of_finset_subset_biUnion
        hne (hFfin.coe_toFinset.symm ▸ hFsub)
      exact (hcS hΔc).2 (hFder.mono (hFfin.coe_toFinset ▸ hFΔ))
  obtain ⟨T, hΓT, hmax⟩ := zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, hnd⟩
  have hTnd : ¬ BDDeriv T φ := hmax.prop.2
  have hclosed : ∀ {ψ}, BDDeriv T ψ → ψ ∈ T := by
    intro ψ hψ
    have hins : insert ψ T ∈ S := ⟨hΓT.trans (Set.subset_insert _ _),
      fun hd ↦ hTnd (BDDeriv.cut1 hψ hd)⟩
    have heq := hmax.eq_of_le hins (Set.subset_insert _ _)
    rw [heq]; exact Set.mem_insert _ _
  have hφT : φ ∉ T := fun hφ ↦ hTnd (.hyp hφ)
  refine ⟨T, hΓT, hφT, ⟨hclosed, fun hu ↦ hφT (hu ▸ trivial), ?_⟩⟩
  intro ψ χ hor
  by_contra hboth
  push Not at hboth
  have hdψ : BDDeriv (insert ψ T) φ := by
    by_contra h1
    exact hboth.1 (by
      have heq := hmax.eq_of_le ⟨hΓT.trans (Set.subset_insert _ _), h1⟩ (Set.subset_insert _ _)
      rw [heq]; exact Set.mem_insert _ _)
  have hdχ : BDDeriv (insert χ T) φ := by
    by_contra h2
    exact hboth.2 (by
      have heq := hmax.eq_of_le ⟨hΓT.trans (Set.subset_insert _ _), h2⟩ (Set.subset_insert _ _)
      rw [heq]; exact Set.mem_insert _ _)
  exact hTnd (BDDeriv.orElim' (.hyp hor) hdψ hdχ)

/-- Canonical 1-world `BDModel V Unit` induced by a theory `T : Set (BDFormula V)`. -/
def primeBDModel (T : Set (BDFormula V)) : BDModel V Unit :=
  BDModel.mk (fun v ↦ Set.ofPred fun _ ↦ BDFormula.var v ∈ T)
    (fun v ↦ Set.ofPred fun _ ↦ (BDFormula.var v).neg ∈ T)

/-- Truth lemma for a prime theory `T` in `primeBDModel T`. -/
theorem IsPrimeTheory.support_primeBDModel_iff {T : Set (BDFormula V)} (hT : IsPrimeTheory T)
    (φ : BDFormula V) :
    (BDFormula.posSupport (primeBDModel T) () φ ↔ φ ∈ T) ∧
      (BDFormula.negSupport (primeBDModel T) () φ ↔ φ.neg ∈ T) := by
  induction φ with
  | var v => exact ⟨Iff.rfl, Iff.rfl⟩
  | neg ψ ih =>
      refine ⟨ih.2, ?_⟩
      rw [BDFormula.negSupport_neg, ih.1]
      exact ⟨fun h ↦ hT.closed (BDDeriv.dni (.hyp h)), fun h ↦ hT.closed (BDDeriv.dne (.hyp h))⟩
  | and ψ χ ih₁ ih₂ =>
      refine ⟨?_, ?_⟩
      · rw [BDFormula.posSupport_and, ih₁.1, ih₂.1]
        exact ⟨fun ⟨h1, h2⟩ ↦ hT.closed (BDDeriv.andIntro (.hyp h1) (.hyp h2)),
          fun h ↦ ⟨hT.closed (BDDeriv.andElimLeft (.hyp h)),
            hT.closed (BDDeriv.andElimRight (.hyp h))⟩⟩
      · rw [BDFormula.negSupport_and, ih₁.2, ih₂.2]
        exact ⟨fun h ↦ h.elim
            (fun h1 ↦ hT.closed (BDDeriv.deMorgan_and_mpr (BDDeriv.orIntroLeft (.hyp h1))))
            (fun h2 ↦ hT.closed (BDDeriv.deMorgan_and_mpr (BDDeriv.orIntroRight (.hyp h2)))),
          fun h ↦ hT.or_mem (hT.closed (BDDeriv.deMorgan_and_mp (.hyp h)))⟩
  | or ψ χ ih₁ ih₂ =>
      refine ⟨?_, ?_⟩
      · rw [BDFormula.posSupport_or, ih₁.1, ih₂.1]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ hT.closed (BDDeriv.orIntroLeft (.hyp h1)))
            (fun h2 ↦ hT.closed (BDDeriv.orIntroRight (.hyp h2))),
          fun h ↦ hT.or_mem h⟩
      · rw [BDFormula.negSupport_or, ih₁.2, ih₂.2]
        exact ⟨fun ⟨h1, h2⟩ ↦ hT.closed (BDDeriv.deMorgan_or_mpr
            (BDDeriv.andIntro (.hyp h1) (.hyp h2))),
          fun h ↦ ⟨hT.closed (BDDeriv.andElimLeft (BDDeriv.deMorgan_or_mp (.hyp h))),
            hT.closed (BDDeriv.andElimRight (BDDeriv.deMorgan_or_mp (.hyp h)))⟩⟩

/-- **Soundness and Strong Completeness of Belnap–Dunn Logic (`BD`)**: for arbitrary `V : Type u`
and `Γ : Set (BDFormula V)`, `BDDeriv Γ φ ↔ BDFormula.ValidConseq Γ φ`. -/
theorem bddDeriv_iff_validConseq (Γ : Set (BDFormula V)) (φ : BDFormula V) :
    BDDeriv Γ φ ↔ BDFormula.ValidConseq Γ φ := by
  rw [BDFormula.validConseq_iff_posConseq]
  refine ⟨fun h W _ M w hΓ ↦ BDDeriv.sound_posSupport M w h hΓ, fun hpos ↦ ?_⟩
  by_contra hnd
  obtain ⟨T, hΓT, hφT, hprime⟩ := exists_isPrimeTheory_of_not_bddDeriv hnd
  have hsat := hpos (ULift.{u} Unit) ((primeBDModel T).comap ULift.down) ⟨()⟩ fun γ hγ ↦
    (BDFormula.posSupport_comap (primeBDModel T) ULift.down ⟨()⟩ γ).mpr
      ((hprime.support_primeBDModel_iff γ).1.mpr (hΓT hγ))
  exact hφT ((hprime.support_primeBDModel_iff φ).1.mp
    ((BDFormula.posSupport_comap (primeBDModel T) ULift.down ⟨()⟩ φ).mp hsat))

/-- Syntactic contraposition rule for `BDDeriv`: `φ ⊢_{BD} ψ → ¬ψ ⊢_{BD} ¬φ`. -/
theorem BDDeriv.contrapose {φ ψ : BDFormula V} (h : BDDeriv {φ} ψ) : BDDeriv {ψ.neg} φ.neg := by
  rw [bddDeriv_iff_validConseq, BDFormula.validConseq_iff_belnapFour] at h ⊢
  intro v hv
  have hψneg : (BDFormula.evalBelnap v ψ.neg).IsDesignated := hv _ (Set.mem_singleton _)
  by_contra hφneg
  have hconf_ψ : ¬ (BDFormula.evalBelnap (BelnapFour.conf ∘ v) ψ).IsDesignated := by
    rw [BDFormula.evalBelnap_conf, BelnapFour.isDesignated_conf_iff, not_not]
    exact hψneg
  have hconf_φ : (BDFormula.evalBelnap (BelnapFour.conf ∘ v) φ).IsDesignated := by
    rw [BDFormula.evalBelnap_conf, BelnapFour.isDesignated_conf_iff]
    exact hφneg
  exact hconf_ψ (h (BelnapFour.conf ∘ v) fun γ hγ ↦ Set.mem_singleton_iff.mp hγ ▸ hconf_φ)

theorem BDEquiv.neg_congr {φ ψ : BDFormula V} (h : BDEquiv φ ψ) : BDEquiv φ.neg ψ.neg := by
  have hp := (bdEquiv_iff φ ψ).mp h
  exact (bdEquiv_iff _ _).mpr ⟨BDDeriv.contrapose hp.2, BDDeriv.contrapose hp.1⟩

end CompletenessBD

section CompletenessBDStar
universe u
variable {V : Type u}

/-- Syntactic compactness of `BDStarDeriv`. -/
theorem BDStarDeriv.exists_finite {Γ : Set (BDStarFormula V)} {φ : BDStarFormula V}
    (h : BDStarDeriv Γ φ) :
    ∃ Δ : Set (BDStarFormula V), Δ.Finite ∧ Δ ⊆ Γ ∧ BDStarDeriv Δ φ := by
  induction h with
  | @hyp _ ψ hm =>
      exact ⟨{ψ}, Set.finite_singleton ψ, Set.singleton_subset_iff.mpr hm,
        .hyp (Set.mem_singleton ψ)⟩
  | @cut Γ₀ Δ₀ _ _ _ ihΔ ihφ =>
      obtain ⟨F₀, hF₀fin, hF₀sub, hF₀der⟩ := ihφ
      choose G hGfin hGsub hGder using fun (x : F₀) ↦ ihΔ x.1 (hF₀sub x.2)
      have hfin : Finite F₀ := hF₀fin.to_subtype
      refine ⟨⋃ x : F₀, G x, Set.finite_iUnion hGfin, Set.iUnion_subset fun x ↦ hGsub x,
        .cut (fun ψ hψ ↦ ?_) hF₀der⟩
      exact (hGder ⟨ψ, hψ⟩).mono (Set.subset_iUnion G ⟨ψ, hψ⟩)
  | @orElim Γ₀ a b δ _ _ iha ihb =>
      obtain ⟨Fa, hFafin, hFasub, hFader⟩ := iha
      obtain ⟨Fb, hFbfin, hFbsub, hFbder⟩ := ihb
      let U : Set (BDStarFormula V) := (Fa \ {a}) ∪ (Fb \ {b})
      have hUfin : U.Finite := hFafin.sdiff.union hFbfin.sdiff
      have hUsub : U ⊆ Γ₀ := Set.union_subset
        (fun x hx ↦ (Set.mem_insert_iff.mp (hFasub hx.1)).resolve_left hx.2)
        (fun x hx ↦ (Set.mem_insert_iff.mp (hFbsub hx.1)).resolve_left hx.2)
      have hsa : Fa ⊆ insert a U := fun x hx ↦ by
        classical
        exact if hxa : x = a then hxa ▸ Set.mem_insert _ _
          else Set.mem_insert_of_mem _ (Or.inl ⟨hx, hxa⟩)
      have hsb : Fb ⊆ insert b U := fun x hx ↦ by
        classical
        exact if hxb : x = b then hxb ▸ Set.mem_insert _ _
          else Set.mem_insert_of_mem _ (Or.inr ⟨hx, hxb⟩)
      exact ⟨insert (a.or b) U, hUfin.insert _, Set.insert_subset_insert hUsub,
        .orElim (hFader.mono hsa) (hFbder.mono hsb)⟩
  | ax_andLeft φ χ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_andLeft φ χ⟩
  | ax_andRight φ χ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_andRight φ χ⟩
  | ax_orLeft φ χ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_orLeft φ χ⟩
  | ax_orRight φ χ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_orRight φ χ⟩
  | ax_dniOr φ ψ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_dniOr φ ψ⟩
  | ax_andIntro φ χ =>
      exact ⟨_, (Set.finite_singleton χ).insert φ, Set.Subset.rfl, .ax_andIntro φ χ⟩
  | ax_dneOr φ ψ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_dneOr φ ψ⟩
  | ax_orIdem φ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_orIdem φ⟩
  | ax_orAssoc φ χ ψ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_orAssoc φ χ ψ⟩
  | ax_andOrDistrib φ χ ψ =>
      exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_andOrDistrib φ χ ψ⟩
  | ax_orAndDistrib φ χ ψ =>
      exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_orAndDistrib φ χ ψ⟩
  | ax_deMorganAndLeft φ χ ψ =>
      exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_deMorganAndLeft φ χ ψ⟩
  | ax_deMorganAndRight φ χ ψ =>
      exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_deMorganAndRight φ χ ψ⟩
  | ax_deMorganOrLeft φ χ ψ =>
      exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_deMorganOrLeft φ χ ψ⟩
  | ax_deMorganOrRight φ χ ψ =>
      exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_deMorganOrRight φ χ ψ⟩
  | ax_topIntro => exact ⟨∅, Set.finite_empty, Set.Subset.rfl, .ax_topIntro⟩
  | ax_negTopOrElim φ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_negTopOrElim φ⟩
  | ax_negBotIntro => exact ⟨∅, Set.finite_empty, Set.Subset.rfl, .ax_negBotIntro⟩
  | ax_botOrElim φ => exact ⟨_, Set.finite_singleton _, Set.Subset.rfl, .ax_botOrElim φ⟩

/-- Prime theory predicate for `BDStarFormula V`. -/
structure IsPrimeStarTheory (T : Set (BDStarFormula V)) : Prop where
  /-- Deductive closure under `BDStarDeriv`. -/
  closed : ∀ {ψ}, BDStarDeriv T ψ → ψ ∈ T
  /-- Falsum is omitted (`⊥ ∉ T`). -/
  bot_notMem : .bot ∉ T
  /-- Disjunction property. -/
  or_mem : ∀ {ψ χ}, ψ.or χ ∈ T → ψ ∈ T ∨ χ ∈ T

/-- Lindenbaum prime extension lemma for `BDStarDeriv`. -/
theorem exists_isPrimeStarTheory_of_not_bdStarDeriv {Γ : Set (BDStarFormula V)}
    {φ : BDStarFormula V} (hnd : ¬ BDStarDeriv Γ φ) :
    ∃ T : Set (BDStarFormula V), Γ ⊆ T ∧ φ ∉ T ∧ IsPrimeStarTheory T := by
  let S : Set (Set (BDStarFormula V)) := {Δ | Γ ⊆ Δ ∧ ¬ BDStarDeriv Δ φ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ Δ ∈ c, Δ ⊆ ub := by
    intro c hcS hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun Δ hΔ ↦ Set.subset_sUnion_of_mem hΔ⟩
    · obtain ⟨Δ₀, hΔ₀⟩ := hne
      exact (hcS hΔ₀).1.trans (Set.subset_sUnion_of_mem hΔ₀)
    · intro hder
      obtain ⟨F, hFfin, hFsub, hFder⟩ := hder.exists_finite
      rw [Set.sUnion_eq_biUnion] at hFsub
      obtain ⟨Δ, hΔc, hFΔ⟩ := hch.directedOn.exists_mem_subset_of_finset_subset_biUnion
        hne (hFfin.coe_toFinset.symm ▸ hFsub)
      exact (hcS hΔc).2 (hFder.mono (hFfin.coe_toFinset ▸ hFΔ))
  obtain ⟨T, hΓT, hmax⟩ := zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, hnd⟩
  have hTnd : ¬ BDStarDeriv T φ := hmax.prop.2
  have hclosed : ∀ {ψ}, BDStarDeriv T ψ → ψ ∈ T := fun hψ ↦ by
    have heq := hmax.eq_of_le ⟨hΓT.trans (Set.subset_insert _ _),
      fun hd ↦ hTnd (BDStarDeriv.cut1 hψ hd)⟩ (Set.subset_insert _ _)
    rw [heq]; exact Set.mem_insert _ _
  have hφT : φ ∉ T := fun hφ ↦ hTnd (.hyp hφ)
  refine ⟨T, hΓT, hφT, ⟨hclosed, fun hb ↦ hTnd (BDStarDeriv.botElim (.hyp hb)), ?_⟩⟩
  intro ψ χ hor
  by_contra hboth; push Not at hboth
  have hdψ : BDStarDeriv (insert ψ T) φ := by
    by_contra h1
    exact hboth.1 (by
      have heq := hmax.eq_of_le ⟨hΓT.trans (Set.subset_insert _ _), h1⟩ (Set.subset_insert _ _)
      rw [heq]; exact Set.mem_insert _ _)
  have hdχ : BDStarDeriv (insert χ T) φ := by
    by_contra h2
    exact hboth.2 (by
      have heq := hmax.eq_of_le ⟨hΓT.trans (Set.subset_insert _ _), h2⟩ (Set.subset_insert _ _)
      rw [heq]; exact Set.mem_insert _ _)
  exact hTnd (BDStarDeriv.orElim' (.hyp hor) hdψ hdχ)

/-- Canonical 1-world `BDModel V Unit` induced by `T : Set (BDStarFormula V)`. -/
def primeBDStarModel (T : Set (BDStarFormula V)) : BDModel V Unit :=
  BDModel.mk (fun v ↦ Set.ofPred fun _ ↦ BDStarFormula.var v ∈ T)
    (fun v ↦ Set.ofPred fun _ ↦ (BDStarFormula.var v).neg ∈ T)

/-- Truth lemma for a prime `BD*`-theory `T` in `primeBDStarModel T`. -/
theorem IsPrimeStarTheory.support_primeBDStarModel_iff {T : Set (BDStarFormula V)}
    (hT : IsPrimeStarTheory T) (φ : BDStarFormula V) :
    (BDStarFormula.posSupport (primeBDStarModel T) () φ ↔ φ ∈ T) ∧
      (BDStarFormula.negSupport (primeBDStarModel T) () φ ↔ φ.neg ∈ T) := by
  induction φ with
  | var v => exact ⟨Iff.rfl, Iff.rfl⟩
  | top =>
      exact ⟨⟨fun _ ↦ hT.closed BDStarDeriv.topIntro, fun _ ↦ trivial⟩,
        ⟨False.elim, fun hn ↦ hT.bot_notMem (hT.closed (BDStarDeriv.negTopElim (.hyp hn)))⟩⟩
  | bot =>
      exact ⟨⟨False.elim, fun hb ↦ hT.bot_notMem hb⟩,
        ⟨fun _ ↦ hT.closed BDStarDeriv.negBotIntro, fun _ ↦ trivial⟩⟩
  | neg ψ ih =>
      refine ⟨ih.2, ?_⟩
      rw [BDStarFormula.negSupport_neg, ih.1]
      exact ⟨fun h ↦ hT.closed (BDStarDeriv.dni (.hyp h)),
        fun h ↦ hT.closed (BDStarDeriv.dne (.hyp h))⟩
  | and ψ χ ih₁ ih₂ =>
      refine ⟨?_, ?_⟩
      · rw [BDStarFormula.posSupport_and, ih₁.1, ih₂.1]
        exact ⟨fun ⟨h1, h2⟩ ↦ hT.closed (BDStarDeriv.andIntro (.hyp h1) (.hyp h2)),
          fun h ↦ ⟨hT.closed (BDStarDeriv.andElimLeft (.hyp h)),
            hT.closed (BDStarDeriv.andElimRight (.hyp h))⟩⟩
      · rw [BDStarFormula.negSupport_and, ih₁.2, ih₂.2]
        exact ⟨fun h ↦ h.elim
            (fun h1 ↦ hT.closed
              (BDStarDeriv.deMorgan_and_mpr (BDStarDeriv.orIntroLeft (.hyp h1))))
            (fun h2 ↦ hT.closed
              (BDStarDeriv.deMorgan_and_mpr (BDStarDeriv.orIntroRight (.hyp h2)))),
          fun h ↦ hT.or_mem (hT.closed (BDStarDeriv.deMorgan_and_mp (.hyp h)))⟩
  | or ψ χ ih₁ ih₂ =>
      refine ⟨?_, ?_⟩
      · rw [BDStarFormula.posSupport_or, ih₁.1, ih₂.1]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ hT.closed (BDStarDeriv.orIntroLeft (.hyp h1)))
            (fun h2 ↦ hT.closed (BDStarDeriv.orIntroRight (.hyp h2))),
          fun h ↦ hT.or_mem h⟩
      · rw [BDStarFormula.negSupport_or, ih₁.2, ih₂.2]
        exact ⟨fun ⟨h1, h2⟩ ↦ hT.closed (BDStarDeriv.deMorgan_or_mpr
            (BDStarDeriv.andIntro (.hyp h1) (.hyp h2))),
          fun h ↦ ⟨hT.closed (BDStarDeriv.andElimLeft (BDStarDeriv.deMorgan_or_mp (.hyp h))),
            hT.closed (BDStarDeriv.andElimRight (BDStarDeriv.deMorgan_or_mp (.hyp h)))⟩⟩

/-- **Soundness and Strong Completeness of Bounded Belnap–Dunn Logic (`BD*`)**: for arbitrary
`V : Type u` and `Γ : Set (BDStarFormula V)`, `BDStarDeriv Γ φ ↔ BDStarFormula.ValidConseq Γ φ`. -/
theorem bdStarDeriv_iff_validConseq (Γ : Set (BDStarFormula V)) (φ : BDStarFormula V) :
    BDStarDeriv Γ φ ↔ BDStarFormula.ValidConseq Γ φ := by
  rw [BDStarFormula.validConseq_iff_posConseq]
  refine ⟨fun h W _ M w hΓ ↦ BDStarDeriv.sound_posSupport M w h hΓ, fun hpos ↦ ?_⟩
  by_contra hnd
  obtain ⟨T, hΓT, hφT, hprime⟩ := exists_isPrimeStarTheory_of_not_bdStarDeriv hnd
  have hsat := hpos (ULift.{u} Unit) ((primeBDStarModel T).comap ULift.down) ⟨()⟩ fun γ hγ ↦
    (BDStarFormula.posSupport_comap (primeBDStarModel T) ULift.down ⟨()⟩ γ).mpr
      ((hprime.support_primeBDStarModel_iff γ).1.mpr (hΓT hγ))
  exact hφT ((hprime.support_primeBDStarModel_iff φ).1.mp
    ((BDStarFormula.posSupport_comap (primeBDStarModel T) ULift.down ⟨()⟩ φ).mp hsat))

/-- Syntactic conservativity of `BD*` over `BD`: `BDStarDeriv (toBDStar '' Γ) φ.toBDStar ↔
BDDeriv Γ φ`. -/
theorem bdStarDeriv_toBDStar_iff (Γ : Set (BDFormula V)) (φ : BDFormula V) :
    BDStarDeriv (BDFormula.toBDStar '' Γ) φ.toBDStar ↔ BDDeriv Γ φ := by
  rw [bdStarDeriv_iff_validConseq, bddDeriv_iff_validConseq,
    BDStarFormula.validConseq_iff_belnapFour, BDFormula.validConseq_iff_belnapFour]
  simp only [Set.forall_mem_image, BDStarFormula.evalBelnap_toBDStar]

/-- Syntactic contraposition rule for `BDStarDeriv`: `φ ⊢_{BD*} ψ → ¬ψ ⊢_{BD*} ¬φ`. -/
theorem BDStarDeriv.contrapose {φ ψ : BDStarFormula V} (h : BDStarDeriv {φ} ψ) :
    BDStarDeriv {ψ.neg} φ.neg := by
  rw [bdStarDeriv_iff_validConseq, BDStarFormula.validConseq_iff_belnapFour] at h ⊢
  intro v hv
  have hψneg : (BDStarFormula.evalBelnap v ψ.neg).IsDesignated := hv _ (Set.mem_singleton _)
  by_contra hφneg
  have hconf_ψ : ¬ (BDStarFormula.evalBelnap (BelnapFour.conf ∘ v) ψ).IsDesignated := by
    rw [BDStarFormula.evalBelnap_conf, BelnapFour.isDesignated_conf_iff, not_not]; exact hψneg
  have hconf_φ : (BDStarFormula.evalBelnap (BelnapFour.conf ∘ v) φ).IsDesignated := by
    rw [BDStarFormula.evalBelnap_conf, BelnapFour.isDesignated_conf_iff]; exact hφneg
  exact hconf_ψ (h (BelnapFour.conf ∘ v) fun γ hγ ↦ Set.mem_singleton_iff.mp hγ ▸ hconf_φ)

theorem BDStarEquiv.neg_congr {φ ψ : BDStarFormula V} (h : BDStarEquiv φ ψ) :
    BDStarEquiv φ.neg ψ.neg := by
  have hp := (bdStarEquiv_iff φ ψ).mp h
  exact (bdStarEquiv_iff _ _).mpr ⟨BDStarDeriv.contrapose hp.2, BDStarDeriv.contrapose hp.1⟩

end CompletenessBDStar

/-! ### Finite Canonical Extensions, Upper Sets, and Universal Characterization -/

namespace BDFormula
section FiniteCanonical
variable {V : Type*} [Fintype V] [DecidableEq V]

mutual
  /-- Finite set of worlds in `Finset (Lit V)` positively supporting `φ : BDFormula V`. -/
  def posExtFinset : BDFormula V → Finset (Finset (Lit V))
    | BDFormula.var v => Finset.univ.filter (Lit.pos v ∈ ·) | BDFormula.neg φ => negExtFinset φ
    | BDFormula.and φ ψ => posExtFinset φ ∩ posExtFinset ψ
    | BDFormula.or φ ψ => posExtFinset φ ∪ posExtFinset ψ

  /-- Finite set of worlds in `Finset (Lit V)` negatively supporting `φ : BDFormula V`. -/
  def negExtFinset : BDFormula V → Finset (Finset (Lit V))
    | BDFormula.var v => Finset.univ.filter (Lit.neg v ∈ ·) | BDFormula.neg φ => posExtFinset φ
    | BDFormula.and φ ψ => negExtFinset φ ∪ negExtFinset ψ
    | BDFormula.or φ ψ => negExtFinset φ ∩ negExtFinset ψ
end

@[simp, grind =] lemma posExtFinset_var (v : V) :
    posExtFinset (var v) = Finset.univ.filter (Lit.pos v ∈ ·) := rfl

@[simp, grind =] lemma posExtFinset_neg (φ : BDFormula V) :
    posExtFinset φ.neg = negExtFinset φ := rfl

@[simp, grind =] lemma posExtFinset_and (φ ψ : BDFormula V) :
    posExtFinset (φ.and ψ) = posExtFinset φ ∩ posExtFinset ψ := rfl

@[simp, grind =] lemma posExtFinset_or (φ ψ : BDFormula V) :
    posExtFinset (φ.or ψ) = posExtFinset φ ∪ posExtFinset ψ := rfl

@[simp, grind =] lemma negExtFinset_var (v : V) :
    negExtFinset (var v) = Finset.univ.filter (Lit.neg v ∈ ·) := rfl

@[simp, grind =] lemma negExtFinset_neg (φ : BDFormula V) :
    negExtFinset φ.neg = posExtFinset φ := rfl

@[simp, grind =] lemma negExtFinset_and (φ ψ : BDFormula V) :
    negExtFinset (φ.and ψ) = negExtFinset φ ∪ negExtFinset ψ := rfl

@[simp, grind =] lemma negExtFinset_or (φ ψ : BDFormula V) :
    negExtFinset (φ.or ψ) = negExtFinset φ ∩ negExtFinset ψ := rfl

theorem mem_posExtFinset_and_negExtFinset (s : Finset (Lit V)) (φ : BDFormula V) :
    (s ∈ posExtFinset φ ↔ posSupport (canonicalBDModel V) s φ) ∧
      (s ∈ negExtFinset φ ↔ negSupport (canonicalBDModel V) s φ) := by
  induction φ with
  | var _ => simp
  | neg _ ih => exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁.1, ih₂.1, ih₁.2, ih₂.2]

@[simp, grind =] lemma mem_posExtFinset_iff (s : Finset (Lit V)) (φ : BDFormula V) :
    s ∈ posExtFinset φ ↔ posSupport (canonicalBDModel V) s φ :=
  (mem_posExtFinset_and_negExtFinset s φ).1

@[simp, grind =] lemma mem_negExtFinset_iff (s : Finset (Lit V)) (φ : BDFormula V) :
    s ∈ negExtFinset φ ↔ negSupport (canonicalBDModel V) s φ :=
  (mem_posExtFinset_and_negExtFinset s φ).2

theorem empty_notMem_and_univ_mem_extFinset (φ : BDFormula V) :
    ((∅ : Finset (Lit V)) ∉ posExtFinset φ ∧ (∅ : Finset (Lit V)) ∉ negExtFinset φ) ∧
      ((Finset.univ : Finset (Lit V)) ∈ posExtFinset φ ∧
        (Finset.univ : Finset (Lit V)) ∈ negExtFinset φ) := by
  induction φ with
  | var _ => simp
  | neg _ ih => exact ⟨⟨ih.1.2, ih.1.1⟩, ⟨ih.2.2, ih.2.1⟩⟩
  | and _ _ ih₁ ih₂ =>
      exact ⟨⟨fun h ↦ ih₁.1.1 (Finset.mem_inter.mp h).1,
        fun h ↦ (Finset.mem_union.mp h).elim ih₁.1.2 ih₂.1.2⟩,
        ⟨Finset.mem_inter.mpr ⟨ih₁.2.1, ih₂.2.1⟩, Finset.mem_union_left _ ih₁.2.2⟩⟩
  | or _ _ ih₁ ih₂ =>
      exact ⟨⟨fun h ↦ (Finset.mem_union.mp h).elim ih₁.1.1 ih₂.1.1,
        fun h ↦ ih₁.1.2 (Finset.mem_inter.mp h).1⟩,
        ⟨Finset.mem_union_left _ ih₁.2.1, Finset.mem_inter.mpr ⟨ih₁.2.2, ih₂.2.2⟩⟩⟩

theorem empty_notMem_posExtFinset (φ : BDFormula V) :
    (∅ : Finset (Lit V)) ∉ posExtFinset φ := (empty_notMem_and_univ_mem_extFinset φ).1.1

theorem univ_mem_posExtFinset (φ : BDFormula V) :
    (Finset.univ : Finset (Lit V)) ∈ posExtFinset φ := (empty_notMem_and_univ_mem_extFinset φ).2.1

theorem isUpperSet_posExtFinset_and_negExtFinset (φ : BDFormula V) :
    IsUpperSet (posExtFinset φ : Set (Finset (Lit V))) ∧
      IsUpperSet (negExtFinset φ : Set (Finset (Lit V))) := by
  induction φ with
  | var _ =>
      refine ⟨fun a b hab ha ↦ ?_, fun a b hab ha ↦ ?_⟩
      · simp only [Finset.mem_coe, posExtFinset_var, Finset.mem_filter, Finset.mem_univ,
          true_and] at ha ⊢; exact hab ha
      · simp only [Finset.mem_coe, negExtFinset_var, Finset.mem_filter, Finset.mem_univ,
          true_and] at ha ⊢; exact hab ha
  | neg _ ih => exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ =>
      simpa only [posExtFinset_and, negExtFinset_and, Finset.coe_inter, Finset.coe_union] using
        ⟨ih₁.1.inter ih₂.1, ih₁.2.union ih₂.2⟩
  | or _ _ ih₁ ih₂ =>
      simpa only [posExtFinset_or, negExtFinset_or, Finset.coe_union, Finset.coe_inter] using
        ⟨ih₁.1.union ih₂.1, ih₁.2.inter ih₂.2⟩

theorem isUpperSet_posExtFinset (φ : BDFormula V) :
    IsUpperSet (posExtFinset φ : Set (Finset (Lit V))) :=
  (isUpperSet_posExtFinset_and_negExtFinset φ).1

theorem isUpperSet_negExtFinset (φ : BDFormula V) :
    IsUpperSet (negExtFinset φ : Set (Finset (Lit V))) :=
  (isUpperSet_posExtFinset_and_negExtFinset φ).2

/-- Positive extension of `φ : BDFormula V` as an `UpperSet (Finset (Lit V))`. -/
def posUpperSet (φ : BDFormula V) : UpperSet (Finset (Lit V)) :=
  ⟨posExtFinset φ, isUpperSet_posExtFinset φ⟩

/-- Negative extension of `φ : BDFormula V` as an `UpperSet (Finset (Lit V))`. -/
def negUpperSet (φ : BDFormula V) : UpperSet (Finset (Lit V)) :=
  ⟨negExtFinset φ, isUpperSet_negExtFinset φ⟩

@[simp, grind =] lemma coe_posUpperSet (φ : BDFormula V) :
    (posUpperSet φ : Set (Finset (Lit V))) = posExtFinset φ := rfl

@[simp, grind =] lemma coe_negUpperSet (φ : BDFormula V) :
    (negUpperSet φ : Set (Finset (Lit V))) = negExtFinset φ := rfl

theorem posUpperSet_ne_bot (φ : BDFormula V) : posUpperSet φ ≠ ⊥ := fun h ↦
  empty_notMem_posExtFinset φ (by
    have hm : (∅ : Finset (Lit V)) ∈ (posUpperSet φ : Set (Finset (Lit V))) := by rw [h]; trivial
    simpa using hm)

theorem posUpperSet_ne_top (φ : BDFormula V) : posUpperSet φ ≠ ⊤ := fun h ↦ by
  have hm : (Finset.univ : Finset (Lit V)) ∈ (posUpperSet φ : Set (Finset (Lit V))) := by
    simpa using univ_mem_posExtFinset φ
  rw [h] at hm; exact hm

theorem negUpperSet_ne_bot (φ : BDFormula V) : negUpperSet φ ≠ ⊥ := fun h ↦
  (empty_notMem_and_univ_mem_extFinset φ).1.2 (by
    have hm : (∅ : Finset (Lit V)) ∈ (negUpperSet φ : Set (Finset (Lit V))) := by rw [h]; trivial
    simpa using hm)

theorem negUpperSet_ne_top (φ : BDFormula V) : negUpperSet φ ≠ ⊤ := fun h ↦ by
  have hm : (Finset.univ : Finset (Lit V)) ∈ (negUpperSet φ : Set (Finset (Lit V))) := by
    simpa using (empty_notMem_and_univ_mem_extFinset φ).2.2
  rw [h] at hm; exact hm

/-- Universal characterization for finite `V`: `φ ⊢_{BD} ψ ↔ posExtFinset φ ⊆ posExtFinset ψ`. -/
theorem bddDeriv_singleton_iff_posExtFinset_subset (φ ψ : BDFormula V) :
    BDDeriv {φ} ψ ↔ posExtFinset φ ⊆ posExtFinset ψ := by
  refine ⟨fun hder s hs ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_posExtFinset_iff] at hs ⊢
    exact BDDeriv.sound_posSupport (canonicalBDModel V) s hder fun γ hγ ↦
      Set.mem_singleton_iff.mp hγ ▸ hs
  · have hfull := ((bdEquiv_iff _ _).mp (bdEquiv_fullDNF Finset.univ φ (Finset.subset_univ _))).1
    refine bddDeriv_finsetBigOr_elim' _ _ hfull fun c _ ↦ ?_
    have hc := (mem_fullDNFClauses_iff Finset.univ φ c.1).mp c.2
    have hmem_phi : c.1 ∈ posExtFinset φ := by
      rw [mem_posExtFinset_iff, posSupport_canonicalBDModel_iff_bddDeriv c.1 hc.2.1 φ]
      exact hc.2.2
    exact ((posSupport_canonicalBDModel_iff_bddDeriv c.1 hc.2.1 ψ).mp
      ((mem_posExtFinset_iff c.1 ψ).mp (hsub hmem_phi))).mono
      (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

/-- Realization of every proper nonempty upper set `U ≠ ⊥ ∧ U ≠ ⊤` in `Finset (Lit V)` by a
`BDFormula V`. -/
theorem exists_posUpperSet_eq {U : UpperSet (Finset (Lit V))} (hbot : U ≠ ⊥) (htop : U ≠ ⊤) :
    ∃ φ : BDFormula V, posUpperSet φ = U := by
  classical
  let S : Finset (Finset (Lit V)) := Finset.univ.filter (· ∈ (U : Set (Finset (Lit V))))
  have hS_ne : S.Nonempty := by
    obtain ⟨c, hc⟩ := UpperSet.coe_nonempty.mpr htop
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  have hnoempty : (∅ : Finset (Lit V)) ∉ (U : Set (Finset (Lit V))) := fun h0 ↦ hbot
    (UpperSet.coe_eq_univ.mp (Set.eq_univ_of_forall fun s ↦ U.upper (Finset.empty_subset s) h0))
  have hne_all : ∀ c ∈ S, c.Nonempty := fun c hc ↦
    Finset.nonempty_iff_ne_empty.mpr fun hce ↦ hnoempty (hce ▸ (Finset.mem_filter.mp hc).2)
  let f : {c : Finset (Lit V) // c ∈ S} → BDFormula V := fun c ↦ clause c.1 (hne_all c.1 c.2)
  refine ⟨finsetBigOr S.attach f (Finset.attach_nonempty_iff.mpr hS_ne), SetLike.coe_injective ?_⟩
  ext s
  simp only [coe_posUpperSet, Finset.mem_coe, mem_posExtFinset_iff, posSupport_finsetBigOr_iff]
  refine ⟨fun ⟨⟨c, hc⟩, _, hs⟩ ↦ U.upper
      ((posSupport_canonicalBDModel_clause_iff s c (hne_all c hc)).mp hs)
      (Finset.mem_filter.mp hc).2,
    fun hs ↦ ⟨⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩, Finset.mem_attach _ _,
      (posSupport_canonicalBDModel_clause_iff s s (hne_all s
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))).mpr Finset.Subset.rfl⟩⟩

end FiniteCanonical
end BDFormula

namespace BDStarFormula
section FiniteCanonical
variable {V : Type*} [Fintype V] [DecidableEq V]

mutual
  /-- Finite set of worlds in `Finset (Lit V)` positively supporting `φ : BDStarFormula V`. -/
  def posExtFinset : BDStarFormula V → Finset (Finset (Lit V))
    | BDStarFormula.var v => Finset.univ.filter (Lit.pos v ∈ ·)
    | BDStarFormula.top => Finset.univ | BDStarFormula.bot => ∅
    | BDStarFormula.neg φ => negExtFinset φ
    | BDStarFormula.and φ ψ => posExtFinset φ ∩ posExtFinset ψ
    | BDStarFormula.or φ ψ => posExtFinset φ ∪ posExtFinset ψ

  /-- Finite set of worlds in `Finset (Lit V)` negatively supporting `φ : BDStarFormula V`. -/
  def negExtFinset : BDStarFormula V → Finset (Finset (Lit V))
    | BDStarFormula.var v => Finset.univ.filter (Lit.neg v ∈ ·)
    | BDStarFormula.top => ∅ | BDStarFormula.bot => Finset.univ
    | BDStarFormula.neg φ => posExtFinset φ
    | BDStarFormula.and φ ψ => negExtFinset φ ∪ negExtFinset ψ
    | BDStarFormula.or φ ψ => negExtFinset φ ∩ negExtFinset ψ
end

@[simp, grind =] lemma posExtFinset_var (v : V) :
    posExtFinset (var v) = Finset.univ.filter (Lit.pos v ∈ ·) := rfl

@[simp, grind =] lemma posExtFinset_top :
    (posExtFinset (top : BDStarFormula V)) = Finset.univ := rfl

@[simp, grind =] lemma posExtFinset_bot : (posExtFinset (bot : BDStarFormula V)) = ∅ := rfl

@[simp, grind =] lemma posExtFinset_neg (φ : BDStarFormula V) :
    posExtFinset φ.neg = negExtFinset φ := rfl

@[simp, grind =] lemma posExtFinset_and (φ ψ : BDStarFormula V) :
    posExtFinset (φ.and ψ) = posExtFinset φ ∩ posExtFinset ψ := rfl

@[simp, grind =] lemma posExtFinset_or (φ ψ : BDStarFormula V) :
    posExtFinset (φ.or ψ) = posExtFinset φ ∪ posExtFinset ψ := rfl

@[simp, grind =] lemma negExtFinset_var (v : V) :
    negExtFinset (var v) = Finset.univ.filter (Lit.neg v ∈ ·) := rfl

@[simp, grind =] lemma negExtFinset_top : (negExtFinset (top : BDStarFormula V)) = ∅ := rfl

@[simp, grind =] lemma negExtFinset_bot :
    (negExtFinset (bot : BDStarFormula V)) = Finset.univ := rfl

@[simp, grind =] lemma negExtFinset_neg (φ : BDStarFormula V) :
    negExtFinset φ.neg = posExtFinset φ := rfl

@[simp, grind =] lemma negExtFinset_and (φ ψ : BDStarFormula V) :
    negExtFinset (φ.and ψ) = negExtFinset φ ∪ negExtFinset ψ := rfl

@[simp, grind =] lemma negExtFinset_or (φ ψ : BDStarFormula V) :
    negExtFinset (φ.or ψ) = negExtFinset φ ∩ negExtFinset ψ := rfl

theorem mem_posExtFinset_and_negExtFinset (s : Finset (Lit V)) (φ : BDStarFormula V) :
    (s ∈ posExtFinset φ ↔ posSupport (canonicalBDModel V) s φ) ∧
      (s ∈ negExtFinset φ ↔ negSupport (canonicalBDModel V) s φ) := by
  induction φ with
  | var _ | top | bot => simp
  | neg _ ih => exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁.1, ih₂.1, ih₁.2, ih₂.2]

@[simp, grind =] lemma mem_posExtFinset_iff (s : Finset (Lit V)) (φ : BDStarFormula V) :
    s ∈ posExtFinset φ ↔ posSupport (canonicalBDModel V) s φ :=
  (mem_posExtFinset_and_negExtFinset s φ).1

@[simp, grind =] lemma mem_negExtFinset_iff (s : Finset (Lit V)) (φ : BDStarFormula V) :
    s ∈ negExtFinset φ ↔ negSupport (canonicalBDModel V) s φ :=
  (mem_posExtFinset_and_negExtFinset s φ).2

@[simp, grind =] lemma posExtFinset_toBDStar (φ : BDFormula V) :
    posExtFinset φ.toBDStar = φ.posExtFinset := by ext s; simp

@[simp, grind =] lemma negExtFinset_toBDStar (φ : BDFormula V) :
    negExtFinset φ.toBDStar = φ.negExtFinset := by ext s; simp

theorem isUpperSet_posExtFinset_and_negExtFinset (φ : BDStarFormula V) :
    IsUpperSet (posExtFinset φ : Set (Finset (Lit V))) ∧
      IsUpperSet (negExtFinset φ : Set (Finset (Lit V))) := by
  induction φ with
  | var _ =>
      refine ⟨fun a b hab ha ↦ ?_, fun a b hab ha ↦ ?_⟩
      · simp only [Finset.mem_coe, posExtFinset_var, Finset.mem_filter, Finset.mem_univ,
          true_and] at ha ⊢; exact hab ha
      · simp only [Finset.mem_coe, negExtFinset_var, Finset.mem_filter, Finset.mem_univ,
          true_and] at ha ⊢; exact hab ha
  | top => simpa using ⟨isUpperSet_univ, isUpperSet_empty⟩
  | bot => simpa using ⟨isUpperSet_empty, isUpperSet_univ⟩
  | neg _ ih => exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ =>
      simpa only [posExtFinset_and, negExtFinset_and, Finset.coe_inter, Finset.coe_union] using
        ⟨ih₁.1.inter ih₂.1, ih₁.2.union ih₂.2⟩
  | or _ _ ih₁ ih₂ =>
      simpa only [posExtFinset_or, negExtFinset_or, Finset.coe_union, Finset.coe_inter] using
        ⟨ih₁.1.union ih₂.1, ih₁.2.inter ih₂.2⟩

theorem isUpperSet_posExtFinset (φ : BDStarFormula V) :
    IsUpperSet (posExtFinset φ : Set (Finset (Lit V))) :=
  (isUpperSet_posExtFinset_and_negExtFinset φ).1

theorem isUpperSet_negExtFinset (φ : BDStarFormula V) :
    IsUpperSet (negExtFinset φ : Set (Finset (Lit V))) :=
  (isUpperSet_posExtFinset_and_negExtFinset φ).2

/-- Positive extension of `φ : BDStarFormula V` as an `UpperSet (Finset (Lit V))`. -/
def posUpperSet (φ : BDStarFormula V) : UpperSet (Finset (Lit V)) :=
  ⟨posExtFinset φ, isUpperSet_posExtFinset φ⟩

/-- Negative extension of `φ : BDStarFormula V` as an `UpperSet (Finset (Lit V))`. -/
def negUpperSet (φ : BDStarFormula V) : UpperSet (Finset (Lit V)) :=
  ⟨negExtFinset φ, isUpperSet_negExtFinset φ⟩

@[simp, grind =] lemma coe_posUpperSet (φ : BDStarFormula V) :
    (posUpperSet φ : Set (Finset (Lit V))) = posExtFinset φ := rfl

@[simp, grind =] lemma coe_negUpperSet (φ : BDStarFormula V) :
    (negUpperSet φ : Set (Finset (Lit V))) = negExtFinset φ := rfl

@[simp, grind =] lemma posUpperSet_toBDStar (φ : BDFormula V) :
    posUpperSet φ.toBDStar = φ.posUpperSet := SetLike.coe_injective (by simp)

@[simp, grind =] lemma negUpperSet_toBDStar (φ : BDFormula V) :
    negUpperSet φ.toBDStar = φ.negUpperSet := SetLike.coe_injective (by simp)

/-- Universal characterization for finite `V`: `φ ⊢_{BD*} ψ ↔ posExtFinset φ ⊆ posExtFinset ψ`. -/
theorem bdStarDeriv_singleton_iff_posExtFinset_subset (φ ψ : BDStarFormula V) :
    BDStarDeriv {φ} ψ ↔ posExtFinset φ ⊆ posExtFinset ψ := by
  refine ⟨fun hder s hs ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_posExtFinset_iff] at hs ⊢
    exact BDStarDeriv.sound_posSupport (canonicalBDModel V) s hder fun γ hγ ↦
      Set.mem_singleton_iff.mp hγ ▸ hs
  · have hfull := ((bdStarEquiv_iff _ _).mp
      (bdStarEquiv_fullDNFStar Finset.univ φ (Finset.subset_univ _))).1
    refine bdStarDeriv_finsetBigOr_elim' clause hfull fun c hc ↦ ?_
    have hc' := (mem_fullDNFStarClauses_iff Finset.univ φ c).mp hc
    have hmem_phi : c ∈ posExtFinset φ := by
      rw [mem_posExtFinset_iff, posSupport_canonicalBDModel_iff_bdStarDeriv c φ]
      exact hc'.2
    exact ((posSupport_canonicalBDModel_iff_bdStarDeriv c ψ).mp
      ((mem_posExtFinset_iff c ψ).mp (hsub hmem_phi))).mono
      (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

/-- Realization of every upper set in `Finset (Lit V)` by a `BDStarFormula V`. -/
theorem exists_posUpperSet_eq (U : UpperSet (Finset (Lit V))) :
    ∃ φ : BDStarFormula V, posUpperSet φ = U := by
  by_cases hbot : U = ⊥
  · refine ⟨.top, SetLike.coe_injective ?_⟩; subst hbot; simp
  · by_cases htop : U = ⊤
    · refine ⟨.bot, SetLike.coe_injective ?_⟩; subst htop; simp
    · obtain ⟨φ, hφ⟩ := BDFormula.exists_posUpperSet_eq hbot htop
      exact ⟨φ.toBDStar, by simp [hφ]⟩

end FiniteCanonical
end BDStarFormula

/-! ### Lindenbaum–Tarski Quotient Algebras (`LindenbaumBD` and `LindenbaumBDStar`) -/

/-- Setoid of provably equivalent `BDFormula V` formulas. -/
def bdSetoid (V : Type*) : Setoid (BDFormula V) where
  r := BDEquiv
  iseqv := ⟨BDEquiv.refl, BDEquiv.symm, BDEquiv.trans⟩

/-- Lindenbaum–Tarski quotient algebra of constant-free Belnap–Dunn logic `BD` over `V`
(unbounded distributive involution lattice). -/
def LindenbaumBD (V : Type*) : Type _ := Quotient (bdSetoid V)

namespace LindenbaumBD
section Algebra
variable {V : Type*}

/-- Quotient projection `φ ↦ ⟦φ⟧` into `LindenbaumBD V`. -/
def mk (φ : BDFormula V) : LindenbaumBD V := Quotient.mk (bdSetoid V) φ

lemma mk_def (φ : BDFormula V) : mk φ = Quotient.mk (bdSetoid V) φ := rfl

@[simp, grind =] theorem mk_eq_iff {φ ψ : BDFormula V} : mk φ = mk ψ ↔ BDEquiv φ ψ :=
  Quotient.eq

theorem ind {P : LindenbaumBD V → Prop} (h : ∀ φ, P (mk φ)) : ∀ x, P x := Quotient.ind h

/-- Lattice order `⟦φ⟧ ≤ ⟦ψ⟧ ↔ BDDeriv {φ} ψ` and distributive operations on `LindenbaumBD V`. -/
instance instDistribLattice : DistribLattice (LindenbaumBD V) where
  le := Quotient.lift₂ (fun φ ψ ↦ BDDeriv {φ} ψ) fun _ _ _ _ h₁ h₂ ↦ propext ⟨
    fun h ↦ .cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸
      .cut (fun _ hm' ↦ Set.mem_singleton_iff.mp hm' ▸ ((bdEquiv_iff _ _).mp h₁).2) h)
      ((bdEquiv_iff _ _).mp h₂).1,
    fun h ↦ .cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸
      .cut (fun _ hm' ↦ Set.mem_singleton_iff.mp hm' ▸ ((bdEquiv_iff _ _).mp h₁).1) h)
      ((bdEquiv_iff _ _).mp h₂).2⟩
  sup := Quotient.lift₂ (fun φ ψ ↦ mk (φ.or ψ)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (BDEquiv.or_congr h₁ h₂)
  inf := Quotient.lift₂ (fun φ ψ ↦ mk (φ.and ψ)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (BDEquiv.and_congr h₁ h₂)
  le_refl x := by induction x using ind; exact .hyp (Set.mem_singleton _)
  le_trans x y z := by
    induction x using ind; induction y using ind; induction z using ind
    exact fun h₁ h₂ ↦ .cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ h₁) h₂
  le_antisymm x y := by
    induction x using ind; induction y using ind
    exact fun h₁ h₂ ↦ Quotient.sound ((bdEquiv_iff _ _).mpr ⟨h₁, h₂⟩)
  le_sup_left x y := by
    induction x using ind; induction y using ind
    exact BDDeriv.orIntroLeft (.hyp (Set.mem_singleton _))
  le_sup_right x y := by
    induction x using ind; induction y using ind
    exact BDDeriv.orIntroRight (.hyp (Set.mem_singleton _))
  sup_le x y z := by
    induction x using ind; induction y using ind; induction z using ind
    exact fun h₁ h₂ ↦ BDDeriv.orElim' (.hyp (Set.mem_singleton _))
      (h₁.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
      (h₂.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
  inf_le_left x y := by
    induction x using ind; induction y using ind
    exact BDDeriv.andElimLeft (.hyp (Set.mem_singleton _))
  inf_le_right x y := by
    induction x using ind; induction y using ind
    exact BDDeriv.andElimRight (.hyp (Set.mem_singleton _))
  le_inf x y z := by
    induction x using ind; induction y using ind; induction z using ind
    exact BDDeriv.andIntro
  le_sup_inf x y z := by
    induction x using ind with | h φ =>
    induction y using ind with | h ψ =>
    induction z using ind with | h χ =>
    exact BDDeriv.orElim' (BDDeriv.andElimLeft (.hyp (Set.mem_singleton _)))
      (BDDeriv.orIntroLeft (.hyp (Set.mem_insert _ _)))
      (BDDeriv.orElim' (BDDeriv.andElimRight (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        (BDDeriv.orIntroLeft (.hyp (Set.mem_insert _ _)))
        (BDDeriv.orIntroRight (BDDeriv.andIntro
          (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _)))))

/-- Involution lattice structure on `LindenbaumBD V` (unbounded De Morgan algebra). -/
instance instInvolutionLattice : InvolutionLattice (LindenbaumBD V) where
  inv := Quotient.lift (fun φ ↦ mk φ.neg) fun _ _ h ↦ Quotient.sound (BDEquiv.neg_congr h)
  inv_antitone x y := by
    induction x using ind; induction y using ind; exact BDDeriv.contrapose
  inv_inv x := by
    induction x using ind with | h φ =>
    exact Quotient.sound ((bdEquiv_iff _ _).mpr ⟨BDDeriv.dne (.hyp (Set.mem_singleton _)),
      BDDeriv.dni (.hyp (Set.mem_singleton _))⟩)

@[simp, grind =] theorem mk_le_mk {φ ψ : BDFormula V} : mk φ ≤ mk ψ ↔ BDDeriv {φ} ψ := Iff.rfl

@[simp, grind =] theorem mk_inf_mk (φ ψ : BDFormula V) : mk φ ⊓ mk ψ = mk (φ.and ψ) := rfl

@[simp, grind =] theorem mk_sup_mk (φ ψ : BDFormula V) : mk φ ⊔ mk ψ = mk (φ.or ψ) := rfl

@[simp, grind =] theorem inv_mk (φ : BDFormula V) : InvolutionLattice.inv (mk φ) = mk φ.neg := rfl

end Algebra

section LocalFiniteness
variable (V : Type*) [Fintype V]

/-- Dual inclusion order isomorphism between `LindenbaumBD V` and proper nonempty upper sets
`(Subtype ... )ᵒᵈ` (preserving `≤`, since `UpperSet` in Mathlib is ordered by `⊇`). -/
noncomputable def orderIsoSubtypeUpperSetDual :
    LindenbaumBD V ≃o ({U : UpperSet (Finset (Lit V)) // U ≠ ⊥ ∧ U ≠ ⊤})ᵒᵈ where
  toFun := by
    classical
    refine Quotient.lift (fun φ ↦ OrderDual.toDual
      ⟨φ.posUpperSet, φ.posUpperSet_ne_bot, φ.posUpperSet_ne_top⟩) fun φ ψ h ↦ ?_
    apply congrArg OrderDual.toDual; apply Subtype.ext; apply SetLike.coe_injective
    have hp := (bdEquiv_iff φ ψ).mp h
    exact Finset.coe_inj.mpr (Finset.Subset.antisymm
      ((BDFormula.bddDeriv_singleton_iff_posExtFinset_subset φ ψ).mp hp.1)
      ((BDFormula.bddDeriv_singleton_iff_posExtFinset_subset ψ φ).mp hp.2))
  invFun u := by
    classical
    exact mk (Classical.choose (BDFormula.exists_posUpperSet_eq (OrderDual.ofDual u).2.1
      (OrderDual.ofDual u).2.2))
  left_inv x := by
    classical
    induction x using ind with | h φ =>
    apply mk_eq_iff.mpr
    have hspec := Classical.choose_spec
      (BDFormula.exists_posUpperSet_eq φ.posUpperSet_ne_bot φ.posUpperSet_ne_top)
    have heq : (Classical.choose
        (BDFormula.exists_posUpperSet_eq φ.posUpperSet_ne_bot φ.posUpperSet_ne_top)).posExtFinset =
        φ.posExtFinset := Finset.coe_inj.mp (by simpa using congrArg SetLike.coe hspec)
    exact (bdEquiv_iff _ _).mpr
      ⟨(BDFormula.bddDeriv_singleton_iff_posExtFinset_subset _ _).mpr heq.subset,
       (BDFormula.bddDeriv_singleton_iff_posExtFinset_subset _ _).mpr heq.superset⟩
  right_inv u := by
    classical
    rcases u with ⟨U, hbot, htop⟩
    apply congrArg OrderDual.toDual; apply Subtype.ext
    exact Classical.choose_spec (BDFormula.exists_posUpperSet_eq hbot htop)
  map_rel_iff' := by
    classical
    intro x y
    induction x using ind with | h φ =>
    induction y using ind with | h ψ =>
    change ψ.posUpperSet ≤ φ.posUpperSet ↔ BDDeriv {φ} ψ
    rw [← UpperSet.coe_subset_coe, BDFormula.coe_posUpperSet, BDFormula.coe_posUpperSet,
      Finset.coe_subset, BDFormula.bddDeriv_singleton_iff_posExtFinset_subset]

/-- Order isomorphism between `LindenbaumBD V` and
`{U : UpperSet (Finset (Lit V)) // U ≠ ⊥ ∧ U ≠ ⊤}` (via involution self-duality). -/
noncomputable def orderIsoSubtypeUpperSet :
    LindenbaumBD V ≃o {U : UpperSet (Finset (Lit V)) // U ≠ ⊥ ∧ U ≠ ⊤} :=
  (InvolutionLattice.selfDualOrderIso (LindenbaumBD V)).trans
    (orderIsoSubtypeUpperSetDual V).dual

/-- Canonical `Fintype (UpperSet α)` constructor for finite posets `α`. -/
@[instance_reducible]
noncomputable def upperSetFintype {α : Type*} [Preorder α] [Fintype α] : Fintype (UpperSet α) := by
  classical
  exact Fintype.ofEquiv {s : Finset α // IsUpperSet (s : Set α)}
    { toFun := fun s ↦ ⟨s.1, s.2⟩
      invFun := fun U ↦ ⟨Finset.univ.filter (· ∈ (U : Set α)), by simp⟩
      left_inv := fun s ↦ Subtype.ext (by ext x; simp)
      right_inv := fun U ↦ SetLike.coe_injective (by ext x; simp) }

/-- Local finiteness of Belnap–Dunn logic `BD`: `LindenbaumBD V` is finite when `V` is finite. -/
noncomputable instance instFintype : Fintype (LindenbaumBD V) := by
  classical
  let instU : Fintype (UpperSet (Finset (Lit V))) := upperSetFintype
  exact @Fintype.ofEquiv _ _ (@Subtype.fintype _ _ (Classical.decPred _) instU)
    (orderIsoSubtypeUpperSet V).symm.toEquiv

omit [Fintype V] in
private lemma upperSet_bot_ne_top :
    (⊥ : UpperSet (Finset (Lit V))) ≠ (⊤ : UpperSet (Finset (Lit V))) := by
  intro h
  have : (∅ : Finset (Lit V)) ∈ ((⊤ : UpperSet (Finset (Lit V))) : Set (Finset (Lit V))) := by
    rw [← h]; exact Set.mem_univ _
  exact this

/-- Two-sided bounded completion `WithBotTop (LindenbaumBD V)` is order-isomorphic to
`UpperSet (Finset (Lit V))` when `[Fintype V]`. -/
noncomputable def withBotTopOrderIsoUpperSet :
    WithBotTop (LindenbaumBD V) ≃o UpperSet (Finset (Lit V)) where
  toFun
    | ⊥ => ⊥
    | ⊤ => ⊤
    | (x : LindenbaumBD V) => (orderIsoSubtypeUpperSet V x).1
  invFun U := by
    classical
    exact if hbot : U = ⊥ then ⊥
      else if htop : U = ⊤ then ⊤
      else ((orderIsoSubtypeUpperSet V).symm ⟨U, hbot, htop⟩ : WithBotTop (LindenbaumBD V))
  left_inv z := by
    classical
    rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨x, rfl⟩
    · simp
    · simp [(upperSet_bot_ne_top V).symm]
    · have hb := (orderIsoSubtypeUpperSet V x).2.1
      have ht := (orderIsoSubtypeUpperSet V x).2.2
      change (if hbot : (orderIsoSubtypeUpperSet V x).1 = ⊥ then ⊥
        else if htop : (orderIsoSubtypeUpperSet V x).1 = ⊤ then ⊤
        else ((orderIsoSubtypeUpperSet V).symm ⟨(orderIsoSubtypeUpperSet V x).1, hbot, htop⟩ :
          WithBotTop (LindenbaumBD V))) = x
      simp [hb, ht]
  right_inv U := by
    classical
    by_cases hb : U = ⊥
    · subst hb; simp
    · by_cases ht : U = ⊤
      · subst ht; simp [hb]
      · simp only [hb, ht, ↓reduceDIte]
        exact congrArg Subtype.val ((orderIsoSubtypeUpperSet V).apply_symm_apply ⟨U, hb, ht⟩)
  map_rel_iff' {z w} := by
    rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨x, rfl⟩ <;>
      rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe w with rfl | rfl | ⟨y, rfl⟩
    · simp
    · simp
    · exact ⟨fun _ ↦ bot_le, fun _ ↦ bot_le⟩
    · change (⊤ : UpperSet (Finset (Lit V))) ≤ ⊥ ↔ (⊤ : WithBotTop (LindenbaumBD V)) ≤ ⊥
      rw [top_le_iff, top_le_iff]
      exact ⟨fun h ↦ absurd h (upperSet_bot_ne_top V), fun h ↦ absurd h.symm top_ne_bot⟩
    · simp
    · change (⊤ : UpperSet (Finset (Lit V))) ≤ (orderIsoSubtypeUpperSet V y).1 ↔
        (⊤ : WithBotTop (LindenbaumBD V)) ≤ y
      rw [top_le_iff]
      exact ⟨fun h ↦ absurd h (orderIsoSubtypeUpperSet V y).2.2,
        fun h ↦ absurd h (WithBotTop.not_top_le_coe y)⟩
    · change (orderIsoSubtypeUpperSet V x).1 ≤ ⊥ ↔ (x : WithBotTop (LindenbaumBD V)) ≤ ⊥
      rw [le_bot_iff]
      exact ⟨fun h ↦ absurd h (orderIsoSubtypeUpperSet V x).2.1,
        fun h ↦ absurd h (WithBotTop.not_coe_le_bot x)⟩
    · exact ⟨fun _ ↦ le_top, fun _ ↦ le_top⟩
    · change (orderIsoSubtypeUpperSet V x).1 ≤ (orderIsoSubtypeUpperSet V y).1 ↔
        (x : WithBotTop (LindenbaumBD V)) ≤ y
      rw [WithBotTop.coe_le_coe]
      exact (orderIsoSubtypeUpperSet V).map_rel_iff

end LocalFiniteness
end LindenbaumBD

/-- Setoid of provably equivalent `BDStarFormula V` formulas. -/
def bdStarSetoid (V : Type*) : Setoid (BDStarFormula V) where
  r := BDStarEquiv
  iseqv := ⟨BDStarEquiv.refl, BDStarEquiv.symm, BDStarEquiv.trans⟩

/-- Lindenbaum–Tarski quotient algebra of bounded Belnap–Dunn logic `BD*` over `V`. -/
def LindenbaumBDStar (V : Type*) : Type _ := Quotient (bdStarSetoid V)

namespace LindenbaumBDStar
section Algebra
variable {V : Type*}

/-- Quotient projection `φ ↦ ⟦φ⟧` into `LindenbaumBDStar V`. -/
def mk (φ : BDStarFormula V) : LindenbaumBDStar V := Quotient.mk (bdStarSetoid V) φ

lemma mk_def (φ : BDStarFormula V) : mk φ = Quotient.mk (bdStarSetoid V) φ := rfl

@[simp, grind =] theorem mk_eq_iff {φ ψ : BDStarFormula V} : mk φ = mk ψ ↔ BDStarEquiv φ ψ :=
  Quotient.eq

theorem ind {P : LindenbaumBDStar V → Prop} (h : ∀ φ, P (mk φ)) : ∀ x, P x := Quotient.ind h

/-- Distributive lattice structure on `LindenbaumBDStar V`. -/
instance instDistribLattice : DistribLattice (LindenbaumBDStar V) where
  le := Quotient.lift₂ (fun φ ψ ↦ BDStarDeriv {φ} ψ) fun _ _ _ _ h₁ h₂ ↦ propext ⟨
    fun h ↦ .cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸
      .cut (fun _ hm' ↦ Set.mem_singleton_iff.mp hm' ▸ ((bdStarEquiv_iff _ _).mp h₁).2) h)
      ((bdStarEquiv_iff _ _).mp h₂).1,
    fun h ↦ .cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸
      .cut (fun _ hm' ↦ Set.mem_singleton_iff.mp hm' ▸ ((bdStarEquiv_iff _ _).mp h₁).1) h)
      ((bdStarEquiv_iff _ _).mp h₂).2⟩
  sup := Quotient.lift₂ (fun φ ψ ↦ mk (φ.or ψ)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (BDStarEquiv.or_congr h₁ h₂)
  inf := Quotient.lift₂ (fun φ ψ ↦ mk (φ.and ψ)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (BDStarEquiv.and_congr h₁ h₂)
  le_refl x := by induction x using ind; exact .hyp (Set.mem_singleton _)
  le_trans x y z := by
    induction x using ind; induction y using ind; induction z using ind
    exact fun h₁ h₂ ↦ .cut (fun _ hm ↦ Set.mem_singleton_iff.mp hm ▸ h₁) h₂
  le_antisymm x y := by
    induction x using ind; induction y using ind
    exact fun h₁ h₂ ↦ Quotient.sound ((bdStarEquiv_iff _ _).mpr ⟨h₁, h₂⟩)
  le_sup_left x y := by
    induction x using ind; induction y using ind
    exact BDStarDeriv.orIntroLeft (.hyp (Set.mem_singleton _))
  le_sup_right x y := by
    induction x using ind; induction y using ind
    exact BDStarDeriv.orIntroRight (.hyp (Set.mem_singleton _))
  sup_le x y z := by
    induction x using ind; induction y using ind; induction z using ind
    exact fun h₁ h₂ ↦ BDStarDeriv.orElim' (.hyp (Set.mem_singleton _))
      (h₁.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
      (h₂.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
  inf_le_left x y := by
    induction x using ind; induction y using ind
    exact BDStarDeriv.andElimLeft (.hyp (Set.mem_singleton _))
  inf_le_right x y := by
    induction x using ind; induction y using ind
    exact BDStarDeriv.andElimRight (.hyp (Set.mem_singleton _))
  le_inf x y z := by
    induction x using ind; induction y using ind; induction z using ind
    exact BDStarDeriv.andIntro
  le_sup_inf x y z := by
    induction x using ind with | h φ =>
    induction y using ind with | h ψ =>
    induction z using ind with | h χ =>
    exact BDStarDeriv.orElim' (BDStarDeriv.andElimLeft (.hyp (Set.mem_singleton _)))
      (BDStarDeriv.orIntroLeft (.hyp (Set.mem_insert _ _)))
      (BDStarDeriv.orElim'
        (BDStarDeriv.andElimRight (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        (BDStarDeriv.orIntroLeft (.hyp (Set.mem_insert _ _)))
        (BDStarDeriv.orIntroRight (BDStarDeriv.andIntro
          (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _)))))

/-- Bounded order structure on `LindenbaumBDStar V` (`⊥ = ⟦bot⟧`, `⊤ = ⟦top⟧`). -/
instance instBoundedOrder : BoundedOrder (LindenbaumBDStar V) where
  top := mk .top
  bot := mk .bot
  le_top x := by induction x using ind; exact BDStarDeriv.topIntro
  bot_le x := by induction x using ind; exact BDStarDeriv.botElim (.hyp (Set.mem_singleton _))

/-- De Morgan algebra structure on `LindenbaumBDStar V`. -/
instance instDeMorganAlgebra : InvolutionLattice.DeMorganAlgebra (LindenbaumBDStar V) where
  inv := Quotient.lift (fun φ ↦ mk φ.neg) fun _ _ h ↦ Quotient.sound (BDStarEquiv.neg_congr h)
  inv_antitone x y := by induction x using ind; induction y using ind; exact BDStarDeriv.contrapose
  inv_inv x := by
    induction x using ind with | h φ =>
    exact Quotient.sound ((bdStarEquiv_iff _ _).mpr
      ⟨BDStarDeriv.dne (.hyp (Set.mem_singleton _)),
       BDStarDeriv.dni (.hyp (Set.mem_singleton _))⟩)

@[simp, grind =] theorem mk_le_mk {φ ψ : BDStarFormula V} : mk φ ≤ mk ψ ↔ BDStarDeriv {φ} ψ :=
  Iff.rfl

@[simp, grind =] theorem mk_inf_mk (φ ψ : BDStarFormula V) : mk φ ⊓ mk ψ = mk (φ.and ψ) := rfl

@[simp, grind =] theorem mk_sup_mk (φ ψ : BDStarFormula V) : mk φ ⊔ mk ψ = mk (φ.or ψ) := rfl

@[simp, grind =] theorem inv_mk (φ : BDStarFormula V) :
    InvolutionLattice.inv (mk φ) = mk φ.neg := rfl

end Algebra

section LocalFiniteness
variable (V : Type*) [Fintype V]

/-- Inclusion-order isomorphism `LindenbaumBDStar V ≃o (UpperSet (Finset (Lit V)))ᵒᵈ` sending
`⟦φ⟧ ↦ toDual (posUpperSet φ)`. -/
noncomputable def orderIsoUpperSetDual :
    LindenbaumBDStar V ≃o (UpperSet (Finset (Lit V)))ᵒᵈ where
  toFun := by
    classical
    refine Quotient.lift (fun φ ↦ OrderDual.toDual φ.posUpperSet) fun φ ψ h ↦ ?_
    apply congrArg OrderDual.toDual; apply SetLike.coe_injective
    have hp := (bdStarEquiv_iff φ ψ).mp h
    exact Finset.coe_inj.mpr (Finset.Subset.antisymm
      ((BDStarFormula.bdStarDeriv_singleton_iff_posExtFinset_subset φ ψ).mp hp.1)
      ((BDStarFormula.bdStarDeriv_singleton_iff_posExtFinset_subset ψ φ).mp hp.2))
  invFun u := by
    classical
    exact mk (Classical.choose (BDStarFormula.exists_posUpperSet_eq (OrderDual.ofDual u)))
  left_inv x := by
    classical
    induction x using ind with | h φ =>
    apply mk_eq_iff.mpr
    have hspec := Classical.choose_spec (BDStarFormula.exists_posUpperSet_eq φ.posUpperSet)
    have heq : (Classical.choose (BDStarFormula.exists_posUpperSet_eq φ.posUpperSet)).posExtFinset =
        φ.posExtFinset := Finset.coe_inj.mp (by simpa using congrArg SetLike.coe hspec)
    exact (bdStarEquiv_iff _ _).mpr
      ⟨(BDStarFormula.bdStarDeriv_singleton_iff_posExtFinset_subset _ _).mpr heq.subset,
       (BDStarFormula.bdStarDeriv_singleton_iff_posExtFinset_subset _ _).mpr heq.superset⟩
  right_inv u := by
    classical
    apply congrArg OrderDual.toDual
    exact Classical.choose_spec (BDStarFormula.exists_posUpperSet_eq (OrderDual.ofDual u))
  map_rel_iff' := by
    classical
    intro x y
    induction x using ind with | h φ =>
    induction y using ind with | h ψ =>
    change ψ.posUpperSet ≤ φ.posUpperSet ↔ BDStarDeriv {φ} ψ
    rw [← UpperSet.coe_subset_coe, BDStarFormula.coe_posUpperSet, BDStarFormula.coe_posUpperSet,
      Finset.coe_subset, BDStarFormula.bdStarDeriv_singleton_iff_posExtFinset_subset]

/-- Order isomorphism `LindenbaumBDStar V ≃o UpperSet (Finset (Lit V))` (via De Morgan
self-duality). -/
noncomputable def orderIsoUpperSet : LindenbaumBDStar V ≃o UpperSet (Finset (Lit V)) :=
  (InvolutionLattice.selfDualOrderIso (LindenbaumBDStar V)).trans (orderIsoUpperSetDual V).dual

/-- Local finiteness of `BD*`: `LindenbaumBDStar V` is finite when `V` is finite. -/
noncomputable instance instFintype : Fintype (LindenbaumBDStar V) :=
  @Fintype.ofEquiv _ _ LindenbaumBD.upperSetFintype (orderIsoUpperSet V).symm.toEquiv

end LocalFiniteness
end LindenbaumBDStar

/-! ### Canonical De Morgan Powerset Algebra (`CanonPowerset V`) -/

section CanonPowerset
variable {V : Type*}

/-- Canonical world-level Routley–Meyer involution on `Set (Lit V)`: `l ∈ w* ↔ l.flip ∉ w`. -/
def canonSetWorldInv (w : Set (Lit V)) : Set (Lit V) := Set.ofPred (fun l ↦ l.flip ∉ w)

@[simp, grind =] lemma mem_canonSetWorldInv_iff (w : Set (Lit V)) (l : Lit V) :
    l ∈ canonSetWorldInv w ↔ l.flip ∉ w := Iff.rfl

@[simp, grind =] lemma canonSetWorldInv_inv (w : Set (Lit V)) :
    canonSetWorldInv (canonSetWorldInv w) = w := by ext l; simp

/-- Set-level De Morgan negation on `Set (Set (Lit V))`: `w ∈ ¬A ↔ w* ∉ A`. -/
def canonSetNeg (A : Set (Set (Lit V))) : Set (Set (Lit V)) :=
  Set.ofPred (fun w ↦ canonSetWorldInv w ∉ A)

@[simp, grind =] lemma mem_canonSetNeg_iff (A : Set (Set (Lit V))) (w : Set (Lit V)) :
    w ∈ canonSetNeg A ↔ canonSetWorldInv w ∉ A := Iff.rfl

@[simp, grind =] lemma canonSetNeg_inv (A : Set (Set (Lit V))) :
    canonSetNeg (canonSetNeg A) = A := by ext w; simp

section FiniteCanonPowerset
variable [Fintype V] [DecidableEq V]

/-- Canonical world involution on `Finset (Lit V)`:
`canonWorldInv w = Finset.univ.filter (fun l ↦ Lit.flip l ∉ w)`. -/
def canonWorldInv (w : Finset (Lit V)) : Finset (Lit V) :=
  Finset.univ.filter (fun l ↦ l.flip ∉ w)

lemma canonWorldInv_def (w : Finset (Lit V)) :
    canonWorldInv w = Finset.univ.filter (fun l ↦ l.flip ∉ w) := rfl

@[simp, grind =] lemma mem_canonWorldInv_iff (w : Finset (Lit V)) (l : Lit V) :
    l ∈ canonWorldInv w ↔ l.flip ∉ w := by simp [canonWorldInv]

@[simp, grind =] theorem canonWorldInv_inv (w : Finset (Lit V)) :
    canonWorldInv (canonWorldInv w) = w := by ext l; simp

theorem canonWorldInv_antitone : Antitone (canonWorldInv : Finset (Lit V) → Finset (Lit V)) :=
  fun _ _ hab _ hl ↦ mem_canonWorldInv_iff _ _ |>.mpr fun h ↦
    (mem_canonWorldInv_iff _ _ |>.mp hl) (hab h)

/-- Canonical De Morgan negation on `Finset (Finset (Lit V))`:
`canonPowersetNeg A = Finset.univ.filter (fun w ↦ canonWorldInv w ∉ A)`. -/
def canonPowersetNeg (A : Finset (Finset (Lit V))) : Finset (Finset (Lit V)) :=
  Finset.univ.filter (fun w ↦ canonWorldInv w ∉ A)

lemma canonPowersetNeg_def (A : Finset (Finset (Lit V))) :
    canonPowersetNeg A = Finset.univ.filter (fun w ↦ canonWorldInv w ∉ A) := rfl

@[simp, grind =] lemma mem_canonPowersetNeg_iff (A : Finset (Finset (Lit V)))
    (w : Finset (Lit V)) : w ∈ canonPowersetNeg A ↔ canonWorldInv w ∉ A := by
  simp [canonPowersetNeg]

@[simp, grind =] theorem canonPowersetNeg_inv (A : Finset (Finset (Lit V))) :
    canonPowersetNeg (canonPowersetNeg A) = A := by ext w; simp

@[simp, grind =] theorem canonPowersetNeg_inter (A B : Finset (Finset (Lit V))) :
    canonPowersetNeg (A ∩ B) = canonPowersetNeg A ∪ canonPowersetNeg B := by
  ext w
  simp only [mem_canonPowersetNeg_iff, Finset.mem_inter, Finset.mem_union]
  tauto

@[simp, grind =] theorem canonPowersetNeg_union (A B : Finset (Finset (Lit V))) :
    canonPowersetNeg (A ∪ B) = canonPowersetNeg A ∩ canonPowersetNeg B := by
  ext w; simp [not_or]

/-- Mutual extension identity on `Finset (Finset (Lit V))` for `BDFormula V`:
`canonPowersetNeg (posExtFinset φ) = negExtFinset φ` and vice versa. -/
theorem canonPowersetNeg_extFinset_bd (φ : BDFormula V) :
    canonPowersetNeg φ.posExtFinset = φ.negExtFinset ∧
      canonPowersetNeg φ.negExtFinset = φ.posExtFinset := by
  induction φ with
  | var v =>
      constructor <;> ext w <;> simp
  | neg _ ih => exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ =>
      simp only [BDFormula.posExtFinset_and, BDFormula.negExtFinset_and, canonPowersetNeg_inter,
        canonPowersetNeg_union, ih₁.1, ih₂.1, ih₁.2, ih₂.2, and_self]
  | or _ _ ih₁ ih₂ =>
      simp only [BDFormula.posExtFinset_or, BDFormula.negExtFinset_or, canonPowersetNeg_union,
        canonPowersetNeg_inter, ih₁.1, ih₂.1, ih₁.2, ih₂.2, and_self]

/-- On `Finset (Finset (Lit V))`, `canonPowersetNeg (posExtFinset φ) = posExtFinset φ.neg`
(matching `negExtFinset φ`) for every `φ : BDFormula V`. -/
@[simp, grind =] theorem canonPowersetNeg_posExtFinset_bd (φ : BDFormula V) :
    canonPowersetNeg φ.posExtFinset = φ.neg.posExtFinset :=
  (canonPowersetNeg_extFinset_bd φ).1

/-- Mutual extension identity on `Finset (Finset (Lit V))` for `BDStarFormula V`. -/
theorem canonPowersetNeg_extFinset_bdStar (φ : BDStarFormula V) :
    canonPowersetNeg φ.posExtFinset = φ.negExtFinset ∧
      canonPowersetNeg φ.negExtFinset = φ.posExtFinset := by
  induction φ with
  | var v => constructor <;> ext w <;> simp
  | top | bot => constructor <;> ext w <;> simp
  | neg _ ih => exact ⟨ih.2, ih.1⟩
  | and _ _ ih₁ ih₂ =>
      simp only [BDStarFormula.posExtFinset_and, BDStarFormula.negExtFinset_and,
        canonPowersetNeg_inter, canonPowersetNeg_union, ih₁.1, ih₂.1, ih₁.2, ih₂.2, and_self]
  | or _ _ ih₁ ih₂ =>
      simp only [BDStarFormula.posExtFinset_or, BDStarFormula.negExtFinset_or,
        canonPowersetNeg_union, canonPowersetNeg_inter, ih₁.1, ih₂.1, ih₁.2, ih₂.2, and_self]

/-- On `Finset (Finset (Lit V))`, `canonPowersetNeg (posExtFinset φ) = posExtFinset φ.neg`
for every `φ : BDStarFormula V`. -/
@[simp, grind =] theorem canonPowersetNeg_posExtFinset_bdStar (φ : BDStarFormula V) :
    canonPowersetNeg φ.posExtFinset = φ.neg.posExtFinset :=
  (canonPowersetNeg_extFinset_bdStar φ).1

end FiniteCanonPowerset

/-- Wrapper around `Finset (Finset (Lit V))` isolating the Routley–Meyer De Morgan algebra
structure (`canonPowersetNeg`) from `BooleanAlgebra.toKleeneLattice`. -/
@[ext]
structure CanonPowerset (V : Type*) where
  /-- Underlying finite set of canonical literal worlds. -/
  elems : Finset (Finset (Lit V))
  deriving DecidableEq

namespace CanonPowerset
section OrderAndLattice
variable [DecidableEq V]

instance instLE : LE (CanonPowerset V) := ⟨fun A B ↦ A.elems ⊆ B.elems⟩

instance instLT : LT (CanonPowerset V) := ⟨fun A B ↦ A.elems ⊂ B.elems⟩

instance instMax : Max (CanonPowerset V) := ⟨fun A B ↦ ⟨A.elems ∪ B.elems⟩⟩

instance instMin : Min (CanonPowerset V) := ⟨fun A B ↦ ⟨A.elems ∩ B.elems⟩⟩

instance instDistribLattice : DistribLattice (CanonPowerset V) :=
  Function.Injective.distribLattice elems (fun _ _ ↦ CanonPowerset.ext)
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] lemma elems_inf (A B : CanonPowerset V) : (A ⊓ B).elems = A.elems ∩ B.elems := rfl

@[simp, grind =] lemma elems_sup (A B : CanonPowerset V) : (A ⊔ B).elems = A.elems ∪ B.elems := rfl

omit [DecidableEq V] in
lemma le_iff_elems {A B : CanonPowerset V} : A ≤ B ↔ A.elems ⊆ B.elems := Iff.rfl

end OrderAndLattice

section BoundedAndDeMorgan
variable [Fintype V] [DecidableEq V]

instance instBoundedOrder : BoundedOrder (CanonPowerset V) where
  top := ⟨Finset.univ⟩
  bot := ⟨∅⟩
  le_top A := le_iff_elems.mpr (Finset.subset_univ A.elems)
  bot_le A := le_iff_elems.mpr (Finset.empty_subset A.elems)

instance instFintype : Fintype (CanonPowerset V) :=
  Fintype.ofEquiv (Finset (Finset (Lit V)))
    { toFun := CanonPowerset.mk, invFun := CanonPowerset.elems,
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_⟩ ↦ rfl }

omit [DecidableEq V] in
@[simp, grind =] lemma elems_top : (⊤ : CanonPowerset V).elems = Finset.univ := rfl

omit [DecidableEq V] in
@[simp, grind =] lemma elems_bot : (⊥ : CanonPowerset V).elems = ∅ := rfl

/-- De Morgan algebra instance on `CanonPowerset V` via `DeMorganAlgebra.ofInvInf` and
`canonPowersetNeg`. -/
instance instDeMorganAlgebra : InvolutionLattice.DeMorganAlgebra (CanonPowerset V) :=
  InvolutionLattice.DeMorganAlgebra.ofInvInf (fun A ↦ ⟨canonPowersetNeg A.elems⟩)
    (fun A ↦ CanonPowerset.ext (canonPowersetNeg_inv A.elems))
    (fun A B ↦ CanonPowerset.ext (by
      simp [elems_inf, elems_sup, canonPowersetNeg_inter]))

@[simp, grind =] lemma elems_inv (A : CanonPowerset V) :
    (InvolutionLattice.inv A).elems = canonPowersetNeg A.elems := rfl

end BoundedAndDeMorgan
end CanonPowerset
end CanonPowerset

end BelnapDunn
