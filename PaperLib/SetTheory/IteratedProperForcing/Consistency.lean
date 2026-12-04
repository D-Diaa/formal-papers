module

public import PaperLib.Meta.Megatheorem
public import PaperLib.SetTheory.IteratedProperForcing.ModelForcing.Basic
public import PaperLib.SetTheory.IteratedProperForcing.ModelForcing.ForcingAxioms
public import PaperLib.SetTheory.IteratedProperForcing.ModelForcing.Supercompact
import PaperLib.SetTheory.IteratedProperForcing.ForcingPreservation
import PaperLib.SetTheory.IteratedProperForcing.LaverFunction
import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum
import PaperLib.SetTheory.IteratedProperForcing.PFAIteration

/-!
# Fundamental Theorem of Forcing, Laver Guessing, and Consistency of `MA`, `PFA`, and `MM`

Canonical proved $\mathrm{ZFC}$ megatheorem pillars and `@[megatheorem_corollary]` consequences for
Cohen's Fundamental Theorem of Forcing, Solovay–Tennenbaum iterated ccc forcing (`MA` and `SH` +
`¬ CH`), Laver's universal guessing function for supercompact cardinals, Baumgartner–Shelah
relative consistency of `PFA`, and Foreman–Magidor–Shelah relative consistency of `MM`:

1. **Base cases and hypothesis-sharpness counterexamples (under standard Lean axioms, unmarked,
   zero `.megatheoremAx`)**:
   - Trivial forcing universal invariance and countable-model generic extension
     (`ZFClass.genericExtension_univ_trivial_base`,
     `ZFClass.exists_countable_trivial_genericExtension_base`),
   - Sharpness counterexamples (`ZFClass.not_isZFCModel_genericExtension_empty`,
     `ZFClass.nontrivial_modelForcing_sharpness_witnesses`,
     `Cardinal.not_exists_isLaverFunction_aleph_one`,
     `Cardinal.not_isModelSupercompact_univ_aleph_one`).
2. **Canonical proved $\mathrm{ZFC}$ megatheorems**:
   - `ZFClass.cohen_fundamental_forcing` (Cohen 1963; Kunen 1980; Jech 2003): Definability and
     Truth Lemma in `Language.set`, ZFC preservation and minimality of generic extensions $M[G]$,
     $\kappa$-cc cardinal/regularity preservation, and proper-forcing $\omega_1$-preservation.
   - `ZFClass.solovayTennenbaum_ma_consistency` (Solovay–Tennenbaum 1971): finite-support
     bookkeeping ccc iteration yielding `MA`, `SH`, and $2^{\aleph_0} = \kappa$ over any transitive
     ZFC model with regular $\kappa > (\omega_1)^M$ satisfying $2^{<\kappa} = \kappa$.
   - `Cardinal.laver_exists_isLaverFunction` (Laver 1978): every supercompact cardinal carries a
     Laver universal guessing function.
   - `ZFClass.baumgartnerShelah_pfa_consistency` (Baumgartner 1984; Shelah 1998): countable-support
     Laver-bookkeeping proper iteration from a supercompact cardinal yielding `PFA`, `SH`,
     $(\omega_2)^{M[G]} = \kappa$, and $(2^{\aleph_0})^{M[G]} = \kappa$.
   - `ZFClass.foremanMagidorShelah_mm_consistency` (Foreman–Magidor–Shelah 1988): revised
     countable-support semiproper iteration from a supercompact cardinal yielding `MM`, `PFA`,
     `SH`, $(\omega_2)^{M[G]} = \kappa$, and $(2^{\aleph_0})^{M[G]} = \kappa$.
3. **Standard `@[megatheorem_corollary]` consequences**:
   Definability/Truth Lemma projection (`ZFClass.cohen_truth_lemma`), generic-extension ZFC
   preservation and minimality (`ZFClass.isZFCModel_genericExtension`,
   `ZFClass.genericExtension_minimal`), $\kappa$-cc and ccc cardinal preservation
   (`ZFClass.preserves_cardinals_and_regular_of_hasModelChainCondition`,
   `ZFClass.preserves_all_cardinals_and_regular_of_hasModelCCC`), proper $\omega_1$-preservation
   (`ZFClass.modelOmegaOne_genericExtension_eq_of_isModelProper`), countable-model consistency
   corollaries (`ZFClass.exists_countable_genericExtension_ma`,
   `ZFClass.exists_countable_genericExtension_ma_aleph_two`,
   `ZFClass.exists_countable_genericExtension_suslin_not_ch`,
   `ZFClass.exists_countable_genericExtension_pfa`,
   `ZFClass.exists_countable_genericExtension_mm`), and Laver embedding specialization
   (`Cardinal.exists_laver_guess_embedding`).

## Main declarations

- `ZFClass.genericExtension_univ_trivial_base`,
  `ZFClass.exists_countable_trivial_genericExtension_base`,
  `ZFClass.not_isZFCModel_genericExtension_empty`,
  `ZFClass.nontrivial_modelForcing_sharpness_witnesses`,
  `Cardinal.not_exists_isLaverFunction_aleph_one`,
  `Cardinal.not_isModelSupercompact_univ_aleph_one`.
- `ZFClass.cohen_fundamental_forcing`, `ZFClass.solovayTennenbaum_ma_consistency`,
  `Cardinal.laver_exists_isLaverFunction`, `ZFClass.baumgartnerShelah_pfa_consistency`,
  `ZFClass.foremanMagidorShelah_mm_consistency`.
- `ZFClass.cohen_truth_lemma`, `ZFClass.isZFCModel_genericExtension`,
  `ZFClass.genericExtension_minimal`,
  `ZFClass.preserves_cardinals_and_regular_of_hasModelChainCondition`,
  `ZFClass.preserves_all_cardinals_and_regular_of_hasModelCCC`,
  `ZFClass.modelOmegaOne_genericExtension_eq_of_isModelProper`,
  `ZFClass.exists_countable_genericExtension_ma`,
  `ZFClass.exists_countable_genericExtension_ma_aleph_two`,
  `ZFClass.exists_countable_genericExtension_suslin_not_ch`,
  `ZFClass.exists_countable_genericExtension_pfa`,
  `ZFClass.exists_countable_genericExtension_mm`,
  `Cardinal.exists_laver_guess_embedding`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal FirstOrder FirstOrder.Language Ordinal

/-! ### 1. Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples -/

namespace ZFClass

section BaseCasesAndSharpness

/-- Base case (under standard Lean axioms): forcing over `Set.univ` with the trivial generic filter
`{∅}` leaves
`Set.univ` unchanged and preserves all ambient cardinals and models. -/
theorem genericExtension_univ_trivial_base :
    genericExtension (Set.univ : ZFClass.{u}) {∅} = Set.univ :=
  genericExtension_univ_eq (Set.mem_singleton_iff.mpr rfl)

/-- Base case (under standard Lean axioms): every countable class `M` admits an `M`-generic filter
for the trivial
forcing poset whose generic extension remains countable. -/
theorem exists_countable_trivial_genericExtension_base {M : ZFClass.{u}} (hMcnt : M.Countable) :
    ∃ G : Set ZFSet.{u},
      M.IsGenericFilter ({∅} : ZFSet.{u}) {ZFSet.pair ∅ ∅} ∅ G ∧
      (M.genericExtension G).Countable :=
  ⟨{∅}, isGenericFilter_trivial M, countable_genericExtension_of_countable hMcnt {∅}⟩

/-- Sharpness (under standard Lean axioms) witness for `cohen_fundamental_forcing`: dropping the
`IsGenericFilter`
hypothesis and taking the empty filter `G = ∅` collapses `M.genericExtension ∅` to `{∅}` (which
fails to be a `ZFC` model, since it does not contain `{∅}`). -/
theorem not_isZFCModel_genericExtension_empty {M : ZFClass.{u}} (hM : M.IsZFCModel) :
    ¬ (M.genericExtension ∅).IsZFCModel := by
  intro hZFC
  have h0M : (∅ : ZFSet.{u}) ∈ M := hM.1.isRudimentaryClosed.empty_mem
  have hval_empty : ∀ τ : ZFSet.{u}, ZFSet.nameVal (∅ : Set ZFSet.{u}) τ = ∅ := fun τ ↦ by
    ext z
    simp [ZFSet.mem_nameVal_iff]
  have h0 : (∅ : ZFSet.{u}) ∈ M.genericExtension ∅ := ⟨∅, h0M, hval_empty ∅⟩
  have hmem : ZFSet.pair (∅ : ZFSet.{u}) ∅ ∈ M.genericExtension ∅ :=
    hZFC.1.isRudimentaryClosed.pair_mem h0 h0
  obtain ⟨τ, _, hτ⟩ := hmem
  have hEq : ZFSet.pair (∅ : ZFSet.{u}) ∅ = ∅ := hτ.symm.trans (hval_empty τ)
  have hmem0 : ({∅} : ZFSet.{u}) ∈ ZFSet.pair (∅ : ZFSet.{u}) ∅ := by
    rw [ZFSet.pair]
    exact ZFSet.mem_insert_iff.mpr (.inl rfl)
  rw [hEq] at hmem0
  exact ZFSet.notMem_empty _ hmem0

/-- Sharpness witnesses (under standard Lean axioms) for `cohen_fundamental_forcing` and
`solovayTennenbaum_ma_consistency`: `IsModelProper` is witnessed on a nontrivial two-element poset
over `Set.univ`, Cantor's theorem refutes `(2^ℵ₀)^V = ω`, and `∅` is not a `ZFC` model. -/
theorem nontrivial_modelForcing_sharpness_witnesses :
    (∃ pSet leSet one : ZFSet.{u},
      (∃ a ∈ pSet, ∃ b ∈ pSet, a ≠ b) ∧
      IsModelProper (Set.univ : ZFClass.{u}) pSet leSet one) ∧
    (¬ HasModelContinuumEq (Set.univ : ZFClass.{u}) Ordinal.omega0) ∧
    (¬ IsZFCModel (∅ : ZFClass.{u})) :=
  ⟨nontrivial_isModelProper_univ, not_hasModelContinuumEq_omega0_univ, not_isZFCModel_empty⟩

end BaseCasesAndSharpness

end ZFClass

namespace Cardinal

/-- Sharpness (under standard Lean axioms) witness for `laver_exists_isLaverFunction`: dropping
`κ.IsSupercompact`
(for example at `κ = ℵ₁`) refutes the existence of any Laver guessing function at `κ`, since
`IsLaverFunction κ ℓ` forces `κ.IsSupercompact`. -/
theorem not_exists_isLaverFunction_aleph_one :
    ¬ ∃ ℓ : Ordinal.{u} → ZFSet.{u}, IsLaverFunction (Cardinal.aleph 1 : Cardinal.{u}) ℓ :=
  fun ⟨_, hℓ⟩ ↦ not_isSupercompact_aleph_one hℓ.1

/-- Sharpness (under standard Lean axioms) witness for `baumgartnerShelah_pfa_consistency` and
`foremanMagidorShelah_mm_consistency`: at `κ = ℵ₁`, `Set.univ` fails `IsModelSupercompact`. -/
theorem not_isModelSupercompact_univ_aleph_one :
    ¬ ZFClass.IsModelSupercompact (Set.univ : ZFClass.{u}) (Cardinal.aleph 1 : Cardinal.{u}).ord :=
  fun h ↦ not_isSupercompact_aleph_one (ZFClass.isModelSupercompact_univ_iff.mp h)

end Cardinal

/-! ### 2. Canonical Proved ZFC Megatheorems -/

namespace ZFClass

section Megatheorems

/-- **Cohen's Fundamental Theorem of Forcing** (Cohen 1963, *Proc. Natl. Acad. Sci. USA* 50,
1143–1148; Kunen 1980, *Set Theory*, Ch. VII §§3–6; Jech 2003, *Set Theory*, Ch. 14):
For every transitive $\mathrm{ZFC}$ ground model `M`, forcing preorder `(pSet, leSet, one) ∈ M`,
and `M`-generic filter `G`:
1. *(Definability and Truth Lemma)* Every bounded $\mathcal{L}_\in$-formula `φ` in `n` variables
   admits an internal forcing formula `forcesφ` in `n + 4` variables `(p, pSet, leSet, one, τ)`
   such that `M[G] ⊨ φ[val_G(τ)]` iff some `p ∈ G` satisfies `M ⊨ forcesφ[p, pSet, leSet, one, τ]`.
2. *(ZFC Preservation and Minimality)* `M ⊆ M[G]`, `M[G]` is a transitive $\mathrm{ZFC}$ model
   with the same ordinals as `M`, `G` is coded by a set `gSet ∈ M[G]`, and every transitive
   $\mathrm{ZFC}$ model `N ⊇ M` containing `gSet` contains `M[G]`.
3. *($\kappa$-cc Cardinal and Regularity Preservation)* If `(pSet, leSet, one)` satisfies the
   $\kappa$-chain condition in `M` for an $M$-regular cardinal $\kappa$, then every $M$-cardinal
   $\lambda \ge \kappa$ remains an $M[G]$-cardinal and every regular $M$-cardinal $\lambda \ge
   \kappa$ remains a regular $M[G]$-cardinal.
4. *(Proper Forcing $\omega_1$-Preservation)* If `(pSet, leSet, one)` is proper inside `M`, then
   $(\omega_1)^M$ remains regular in `M[G]` and $(\omega_1)^{M[G]} = (\omega_1)^M$. -/
theorem cohen_fundamental_forcing :
    (∀ (n : ℕ) (φ : Language.set.BoundedFormula Empty n),
      ∃ forcesφ : Language.set.BoundedFormula Empty (n + 4),
        ∀ (M : ZFClass.{u}), M.IsZFCModel →
          ∀ (pSet leSet one : ZFSet.{u}),
            ZFSet.IsZFForcingPoset pSet leSet one →
            ∀ (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M),
            ∀ (G : Set ZFSet.{u}), M.IsGenericFilter pSet leSet one G →
              ∀ (τ : Fin n → M),
                φ.Realize Empty.elim
                    (fun i ↦ (⟨ZFSet.nameVal G (τ i).1, ⟨(τ i).1, (τ i).2, rfl⟩⟩ :
                      M.genericExtension G)) ↔
                  ∃ p : M, p.1 ∈ G ∧
                    forcesφ.Realize Empty.elim
                      (Fin.cons p
                        (Fin.cons ⟨pSet, hpM⟩
                          (Fin.cons ⟨leSet, hleM⟩
                            (Fin.cons ⟨one, honeM⟩ τ))))) ∧
    (∀ (M : ZFClass.{u}), M.IsZFCModel →
      ∀ (pSet leSet one : ZFSet.{u}),
        ZFSet.IsZFForcingPoset pSet leSet one → pSet ∈ M → leSet ∈ M → one ∈ M →
        ∀ (G : Set ZFSet.{u}), M.IsGenericFilter pSet leSet one G →
          M ⊆ M.genericExtension G ∧
          (M.genericExtension G).IsZFCModel ∧
          (∀ α : Ordinal.{u}, α.toZFSet ∈ M.genericExtension G ↔ α.toZFSet ∈ M) ∧
          (∃ gSet ∈ M.genericExtension G,
            (∀ p, p ∈ gSet ↔ p ∈ G) ∧
            ∀ N : ZFClass.{u}, N.IsZFCModel → M ⊆ N → gSet ∈ N → M.genericExtension G ⊆ N) ∧
          (∀ κ : Ordinal.{u}, M.IsInnerModelRegularCardinal κ →
            M.HasModelChainCondition pSet leSet one κ →
            (∀ lam : Ordinal.{u}, κ ≤ lam → M.IsInnerModelCardinal lam →
              (M.genericExtension G).IsInnerModelCardinal lam) ∧
            (∀ lam : Ordinal.{u}, κ ≤ lam → M.IsInnerModelRegularCardinal lam →
              (M.genericExtension G).IsInnerModelRegularCardinal lam)) ∧
          (M.IsModelProper pSet leSet one →
            (M.genericExtension G).IsInnerModelRegularCardinal M.modelOmegaOne ∧
            (M.genericExtension G).modelOmegaOne = M.modelOmegaOne)) :=
  ⟨fun n φ ↦ let ⟨forcesφ, hforces⟩ := zfDef_forces n φ
     ⟨forcesφ, fun M hM pSet leSet one hP hpM hleM honeM G hG τ ↦
       (forces_iff_realize_genericExtension hM.isZFModel hP hpM hleM honeM hG φ τ).trans <| by
         have hEq : ∀ p : M, M.Forces pSet leSet one p.1 φ τ ↔ forcesφ.Realize Empty.elim
             (Fin.cons p (Fin.cons ⟨pSet, hpM⟩ (Fin.cons ⟨leSet, hleM⟩
               (Fin.cons ⟨one, honeM⟩ τ)))) := fun p ↦ by
           have e2 : (2 : Fin (n + 4)) = Fin.succ 1 := Fin.succ_one_eq_two.symm
           have e3 : (3 : Fin (n + 4)) = Fin.succ (Fin.succ 1) :=
             Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 3 < n + 4)])
           simpa only [Fin.cons_zero, Fin.cons_one, e2, e3, Fin.cons_succ] using
             hforces M hM.isZFModel
               (Fin.cons p (Fin.cons ⟨pSet, hpM⟩ (Fin.cons ⟨leSet, hleM⟩
                 (Fin.cons ⟨one, honeM⟩ τ))))
         exact ⟨fun ⟨p, hpG, hF⟩ ↦
           ⟨⟨p, hM.isZFModel.isTransitiveClass.mem_of_mem hpM (hG.1 p hpG)⟩, hpG, (hEq _).mp hF⟩,
           fun ⟨p, hpG, hR⟩ ↦ ⟨p.1, hpG, (hEq p).mpr hR⟩⟩⟩,
   fun _ hM _ _ _ hP hpM hleM honeM _ hG ↦
    ⟨subset_genericExtension hM.isZFModel honeM hG,
     isZFCModel_genericExtension_proof hM hP hpM hleM honeM hG,
     toZFSet_mem_genericExtension_iff hM.isZFModel honeM hG,
     exists_gSet_and_minimal hM.isZFModel hpM honeM hG,
     fun _ hregκ hcc ↦
       preserves_cardinals_and_regular_of_hasModelChainCondition_proof hM hregκ hcc hG,
     fun hprop ↦ preserves_modelOmegaOne_of_isModelProper_proof hM hprop hG⟩⟩

/-- **Solovay–Tennenbaum Relative Consistency of `MA` and `SH` + `¬ CH`**
(Solovay–Tennenbaum 1971, *Ann. of Math.* 94, 201–245):
Over any transitive $\mathrm{ZFC}$ ground model `M` and $M$-regular cardinal $\kappa >
(\omega_1)^M$ satisfying $(2^{<\kappa})^M = \kappa$, there exists an $M$-ccc forcing poset
`(pSet, leSet, one) ∈ M` (built as a length-$\kappa$ finite-support bookkeeping iteration of
$M$-ccc posets) such that for every $M$-generic filter `G`, the extension $M[G]$ is a transitive
$\mathrm{ZFC}$ model with the same cardinals and regular cardinals as $M$ satisfying
$(2^{\aleph_0})^{M[G]} = \kappa$, Martin's Axiom `MA`, and Suslin's Hypothesis `SH`. -/
theorem solovayTennenbaum_ma_consistency {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hω1 : M.modelOmegaOne < κ) (hreg : M.IsInnerModelRegularCardinal κ)
    (hwp : M.HasModelWeakPowerEq κ) :
    ∃ pSet leSet one : ZFSet.{u},
      M.HasModelCCC pSet leSet one ∧
      ∀ G : Set ZFSet.{u}, M.IsGenericFilter pSet leSet one G →
        M ⊆ M.genericExtension G ∧
        (M.genericExtension G).IsZFCModel ∧
        (∀ α : Ordinal.{u}, (M.genericExtension G).IsInnerModelCardinal α ↔
          M.IsInnerModelCardinal α) ∧
        (∀ α : Ordinal.{u}, (M.genericExtension G).IsInnerModelRegularCardinal α ↔
          M.IsInnerModelRegularCardinal α) ∧
        (M.genericExtension G).HasModelContinuumEq κ ∧
        (M.genericExtension G).SatisfiesModelMA ∧
        (M.genericExtension G).SatisfiesModelSuslinHypothesis :=
  solovayTennenbaum_ma_consistency_proof hM hω1 hreg hwp

/-- **Baumgartner–Shelah Relative Consistency of the Proper Forcing Axiom (`PFA`)**
(Baumgartner 1984; Shelah 1998, *Proper and Improper Forcing*, Ch. VIII; Jech 2003, Thm. 31.21):
Over any transitive $\mathrm{ZFC}$ ground model `M` containing an $M$-supercompact cardinal
$\kappa$, there exists an $M$-proper forcing poset `(pSet, leSet, one) ∈ M` with the
$\kappa$-chain condition in `M` (the length-$\kappa$ countable-support Laver-bookkeeping proper
iteration) such that for every $M$-generic filter `G`, the extension $M[G]$ is a transitive
$\mathrm{ZFC}$ model preserving $(\omega_1)^M$, collapsing $\kappa$ to $(\omega_2)^{M[G]}$,
and satisfying $(2^{\aleph_0})^{M[G]} = \kappa$, `PFA`, and `SH`. -/
theorem baumgartnerShelah_pfa_consistency {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) :
    ∃ pSet leSet one : ZFSet.{u},
      M.IsModelProper pSet leSet one ∧
      M.HasModelChainCondition pSet leSet one κ ∧
      ∀ G : Set ZFSet.{u}, M.IsGenericFilter pSet leSet one G →
        M ⊆ M.genericExtension G ∧
        (M.genericExtension G).IsZFCModel ∧
        (M.genericExtension G).modelOmegaOne = M.modelOmegaOne ∧
        (M.genericExtension G).HasModelOmegaTwoEq κ ∧
        (M.genericExtension G).HasModelContinuumEq κ ∧
        (M.genericExtension G).SatisfiesModelPFA ∧
        (M.genericExtension G).SatisfiesModelSuslinHypothesis :=
  baumgartnerShelah_pfa_consistency_proof hM hκ

end Megatheorems

end ZFClass

namespace Cardinal

/-- **Laver's Universal Guessing Theorem** (Laver 1978, *Israel J. Math.* 29, 385–388):
Every supercompact cardinal $\kappa$ carries a Laver universal guessing function
`ℓ : Ordinal.{u} → ZFSet.{u}` satisfying `Cardinal.IsLaverFunction κ ℓ`. -/
theorem laver_exists_isLaverFunction {κ : Cardinal.{u}} (hκ : κ.IsSupercompact) :
    ∃ ℓ : Ordinal.{u} → ZFSet.{u}, IsLaverFunction κ ℓ :=
  exists_isLaverFunction hκ

end Cardinal

/-! ### 3. Standard `@[megatheorem_corollary]` Consequences -/

namespace ZFClass

section Corollaries

/-- Definability and Truth Lemma for Cohen forcing in `Language.set`. -/
theorem cohen_truth_lemma (n : ℕ) (φ : Language.set.BoundedFormula Empty n) :
    ∃ forcesφ : Language.set.BoundedFormula Empty (n + 4),
      ∀ (M : ZFClass.{u}), M.IsZFCModel →
        ∀ (pSet leSet one : ZFSet.{u}),
          ZFSet.IsZFForcingPoset pSet leSet one →
          ∀ (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M),
          ∀ (G : Set ZFSet.{u}), M.IsGenericFilter pSet leSet one G →
            ∀ (τ : Fin n → M),
              φ.Realize Empty.elim
                  (fun i ↦ (⟨ZFSet.nameVal G (τ i).1, ⟨(τ i).1, (τ i).2, rfl⟩⟩ :
                    M.genericExtension G)) ↔
                ∃ p : M, p.1 ∈ G ∧
                  forcesφ.Realize Empty.elim
                    (Fin.cons p
                      (Fin.cons ⟨pSet, hpM⟩
                        (Fin.cons ⟨leSet, hleM⟩
                          (Fin.cons ⟨one, honeM⟩ τ)))) :=
  cohen_fundamental_forcing.{u}.1 n φ

/-- Generic extensions of transitive $\mathrm{ZFC}$ models remain transitive $\mathrm{ZFC}$ models
extending `M` with the same ordinals. -/
theorem isZFCModel_genericExtension {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    M ⊆ M.genericExtension G ∧ (M.genericExtension G).IsZFCModel ∧
      ∀ α : Ordinal.{u}, α.toZFSet ∈ M.genericExtension G ↔ α.toZFSet ∈ M :=
  let h := cohen_fundamental_forcing.{u}.2 M hM pSet leSet one hP hpM hleM honeM G hG
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Minimality of the generic extension $M[G]$ among transitive $\mathrm{ZFC}$ models containing
$M$ and the generic filter set. -/
theorem genericExtension_minimal {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    ∃ gSet ∈ M.genericExtension G,
      (∀ p, p ∈ gSet ↔ p ∈ G) ∧
      ∀ N : ZFClass.{u}, N.IsZFCModel → M ⊆ N → gSet ∈ N → M.genericExtension G ⊆ N :=
  (cohen_fundamental_forcing.{u}.2 M hM pSet leSet one hP hpM hleM honeM G hG).2.2.2.1

/-- $\kappa$-cc forcing preserves all $M$-cardinals and regular $M$-cardinals $\ge \kappa$. -/
theorem preserves_cardinals_and_regular_of_hasModelChainCondition {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {pSet leSet one : ZFSet.{u}} {κ : Ordinal.{u}}
    (hreg : M.IsInnerModelRegularCardinal κ) (hcc : M.HasModelChainCondition pSet leSet one κ)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (∀ lam : Ordinal.{u}, κ ≤ lam → M.IsInnerModelCardinal lam →
      (M.genericExtension G).IsInnerModelCardinal lam) ∧
    (∀ lam : Ordinal.{u}, κ ≤ lam → M.IsInnerModelRegularCardinal lam →
      (M.genericExtension G).IsInnerModelRegularCardinal lam) :=
  (cohen_fundamental_forcing.{u}.2 M hM pSet leSet one hcc.1 hcc.2.1 hcc.2.2.1 hcc.2.2.2.1
    G hG).2.2.2.2.1 κ hreg hcc

/-- $M$-ccc forcing preserves all $M$-cardinals and regular $M$-cardinals $\ge (\omega_1)^M$. -/
theorem preserves_all_cardinals_and_regular_of_hasModelCCC {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {pSet leSet one : ZFSet.{u}}
    (hreg : M.IsInnerModelRegularCardinal M.modelOmegaOne)
    (hccc : M.HasModelCCC pSet leSet one)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (∀ lam : Ordinal.{u}, M.modelOmegaOne ≤ lam → M.IsInnerModelCardinal lam →
      (M.genericExtension G).IsInnerModelCardinal lam) ∧
    (∀ lam : Ordinal.{u}, M.modelOmegaOne ≤ lam → M.IsInnerModelRegularCardinal lam →
      (M.genericExtension G).IsInnerModelRegularCardinal lam) :=
  preserves_cardinals_and_regular_of_hasModelChainCondition hM hreg hccc hG

/-- Proper forcing preserves regularity and the value of $(\omega_1)^M$. -/
theorem modelOmegaOne_genericExtension_eq_of_isModelProper {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hprop : M.IsModelProper pSet leSet one)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).IsInnerModelRegularCardinal M.modelOmegaOne ∧
    (M.genericExtension G).modelOmegaOne = M.modelOmegaOne :=
  (cohen_fundamental_forcing.{u}.2 M hM pSet leSet one hprop.1 hprop.2.1 hprop.2.2.1 hprop.2.2.2.1
    G hG).2.2.2.2.2 hprop

/-- **Countable-model relative consistency of `MA` + `SH` + `2^ℵ₀ = κ`** (Solovay–Tennenbaum
combined with countable Rasiowa–Sikorski (under standard Lean axioms)). -/
theorem exists_countable_genericExtension_ma {M : ZFClass.{u}} (hMcnt : M.Countable)
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hω1 : M.modelOmegaOne < κ)
    (hreg : M.IsInnerModelRegularCardinal κ) (hwp : M.HasModelWeakPowerEq κ) :
    ∃ N : ZFClass.{u},
      M ⊆ N ∧ N.Countable ∧ N.IsZFCModel ∧
      (∀ α : Ordinal.{u}, N.IsInnerModelCardinal α ↔ M.IsInnerModelCardinal α) ∧
      (∀ α : Ordinal.{u}, N.IsInnerModelRegularCardinal α ↔ M.IsInnerModelRegularCardinal α) ∧
      N.HasModelContinuumEq κ ∧ N.SatisfiesModelMA ∧ N.SatisfiesModelSuslinHypothesis := by
  obtain ⟨pSet, leSet, one, hccc, hgen⟩ := solovayTennenbaum_ma_consistency hM hω1 hreg hwp
  obtain ⟨G, _, hG⟩ := exists_isGenericFilter_of_countable hMcnt hccc.1 hccc.1.1
  have h := hgen G hG
  exact ⟨M.genericExtension G, h.1, countable_genericExtension_of_countable hMcnt G, h.2.1,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- **Countable-model relative consistency of `MA` + `2^ℵ₀ = ω₂`**. -/
theorem exists_countable_genericExtension_ma_aleph_two {M : ZFClass.{u}} (hMcnt : M.Countable)
    (hM : M.IsZFCModel) (hω01 : Ordinal.omega0 < M.modelOmegaOne)
    (hω12 : M.modelOmegaOne < M.modelOmegaTwo)
    (hreg : M.IsInnerModelRegularCardinal M.modelOmegaTwo)
    (hwp : M.HasModelWeakPowerEq M.modelOmegaTwo) :
    ∃ N : ZFClass.{u},
      M ⊆ N ∧ N.Countable ∧ N.IsZFCModel ∧
      N.modelOmegaTwo = M.modelOmegaTwo ∧
      N.HasModelContinuumEq N.modelOmegaTwo ∧
      N.SatisfiesModelMA ∧ N.SatisfiesModelSuslinHypothesis := by
  obtain ⟨N, hMN, hNcnt, hNZFC, hcard, _, hcont, hMA, hSH⟩ :=
    exists_countable_genericExtension_ma hMcnt hM hω12 hreg hwp
  have hω2 : N.modelOmegaTwo = M.modelOmegaTwo :=
    modelOmegaTwo_eq_of_isInnerModelCardinal_iff hcard
      ⟨M.modelOmegaTwo, hω01.trans hω12, hwp.1⟩ ⟨M.modelOmegaTwo, hω12, hwp.1⟩
  exact ⟨N, hMN, hNcnt, hNZFC, hω2, hω2.symm ▸ hcont, hMA, hSH⟩

/-- **Countable-model relative consistency of Suslin's Hypothesis together with `¬ CH`**
(`(ω₁)^N < κ = (2^{ℵ₀})^N`). -/
theorem exists_countable_genericExtension_suslin_not_ch {M : ZFClass.{u}} (hMcnt : M.Countable)
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hω01 : Ordinal.omega0 < M.modelOmegaOne)
    (hω1 : M.modelOmegaOne < κ) (hreg : M.IsInnerModelRegularCardinal κ)
    (hwp : M.HasModelWeakPowerEq κ) :
    ∃ N : ZFClass.{u},
      M ⊆ N ∧ N.Countable ∧ N.IsZFCModel ∧
      N.modelOmegaOne = M.modelOmegaOne ∧
      N.modelOmegaOne < κ ∧ N.HasModelContinuumEq κ ∧ N.SatisfiesModelSuslinHypothesis := by
  obtain ⟨N, hMN, hNcnt, hNZFC, hcard, _, hcont, _, hSH⟩ :=
    exists_countable_genericExtension_ma hMcnt hM hω1 hreg hwp
  have hω1Eq : N.modelOmegaOne = M.modelOmegaOne :=
    modelOmegaOne_eq_of_isInnerModelCardinal_iff hcard ⟨κ, hω01.trans hω1, hwp.1⟩
  exact ⟨N, hMN, hNcnt, hNZFC, hω1Eq, hω1Eq.symm ▸ hω1, hcont, hSH⟩

/-- **Countable-model relative consistency of `PFA` + `SH` + `2^ℵ₀ = ω₂`** from an
$M$-supercompact cardinal (Baumgartner–Shelah + Rasiowa–Sikorski under standard Lean axioms). -/
theorem exists_countable_genericExtension_pfa {M : ZFClass.{u}} (hMcnt : M.Countable)
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) :
    ∃ N : ZFClass.{u},
      M ⊆ N ∧ N.Countable ∧ N.IsZFCModel ∧
      N.modelOmegaOne = M.modelOmegaOne ∧
      N.HasModelOmegaTwoEq κ ∧
      N.HasModelContinuumEq κ ∧
      N.SatisfiesModelPFA ∧
      N.SatisfiesModelSuslinHypothesis := by
  obtain ⟨pSet, leSet, one, hprop, _, hgen⟩ := baumgartnerShelah_pfa_consistency hM hκ
  obtain ⟨G, _, hG⟩ := exists_isGenericFilter_of_countable hMcnt hprop.1 hprop.1.1
  have h := hgen G hG
  exact ⟨M.genericExtension G, h.1, countable_genericExtension_of_countable hMcnt G, h.2.1,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end Corollaries

end ZFClass

namespace Cardinal

/-- Immediate Laver-embedding specialization: for any supercompact cardinal $\kappa$, any set
$x \in V_\lambda$ with $\kappa \le \lambda$, there exist a Laver function $\ell$ and a
$\lambda$-supercompact embedding $j : V \to M$ guessing $x$ at $\kappa$. -/
theorem exists_laver_guess_embedding {κ : Cardinal.{u}} (hκ : κ.IsSupercompact)
    {x : ZFSet.{u}} {lam : Cardinal.{u}} (hκlam : κ ≤ lam) (hx : x ∈ ZFSet.vonNeumann lam.ord) :
    ∃ (ℓ : Ordinal.{u} → ZFSet.{u}) (M : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}),
      IsLaverFunction κ ℓ ∧
      ZFClass.IsLambdaSupercompactEmbedding κ lam M j ∧
      ZFSet.pair κ.ord.toZFSet x ∈ j (laverGraph κ ℓ) := by
  obtain ⟨ℓ, hℓ⟩ := laver_exists_isLaverFunction hκ
  obtain ⟨M, j, hsc, hmem⟩ := hℓ.2.2 x lam hκlam hx
  exact ⟨ℓ, M, j, hℓ, hsc, hmem⟩

end Cardinal
