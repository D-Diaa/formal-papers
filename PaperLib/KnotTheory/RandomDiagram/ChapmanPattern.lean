module

public import PaperLib.KnotTheory.RandomDiagram.PatternSharpness
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.KnotTheory.RandomDiagram.GrowthConstant
import PaperLib.KnotTheory.RandomDiagram.MultiSplice
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Central

/-!
# Chapman's Pattern Theorem for Random Planar Knot Diagrams

This module proves Chapman's exponential pattern theorem for rooted `1`-component planar knot
diagrams (`ChapmanDiagram mode n` for `mode ∈ {.gen, .red}`) unconditionally from standard Lean
axioms via an elementary Kesten–Madras multi-edge splicing and cut-submodularity argument over the
Fekete growth constant `chapmanGrowthConstant mode`, derives its consequences (labelled-diagram
lifting, the separated asymmetric trefoil slot tail bound, and uniform `PMF` probability bounds),
and proves hypothesis-sharpness refutations showing that dropping planarity, `1`-component
connectivity, or reducedness (in `.red`) makes the theorem's conclusion unconditionally false.

## Main declarations

* `TauCeti.PDCode.chapman_pattern_theorem`: Chapman's exponential pattern theorem on
  `ChapmanDiagram mode n`, proved unconditionally from standard Lean axioms.
* `TauCeti.PDCode.chapman_pattern_theorem_labelled`,
  `TauCeti.PDCode.chapman_trefoil_pattern_labelled`,
  `TauCeti.PDCode.chapmanDiagramPMF_occurrenceCount_lt_le`,
  `TauCeti.PDCode.labelledRootedDiagramPMF_trefoil_separated_tail`: consequences on
  `ChapmanDiagram`, `LabelledRootedDiagram`, and their uniform `PMF`s.
* `TauCeti.PDCode.not_chapman_pattern_bound_of_not_isPlanar`,
  `TauCeti.PDCode.not_chapman_pattern_bound_of_componentCount_ne_one`,
  `TauCeti.PDCode.not_chapman_pattern_bound_of_not_isReduced`: refutations of the pattern-theorem
  conclusion for concrete inadmissible patterns (`nonPlanarOneCompCode`, `hopfLinkCode`, and
  `figureEightLoopCode`).
-/

public section

open scoped Finset

namespace TauCeti.PDCode

section ChapmanPillar

open Equiv Equiv.Perm

private theorem pow_le_pow_mul_choose :
    ∀ (m n : ℕ), m ≤ n → n ^ m ≤ m ^ m * n.choose m
  | 0, _, _ => by simp
  | m + 1, 0, h => absurd h (Nat.not_succ_le_zero m)
  | m + 1, n + 1, h => by
    have hm_le : m ≤ n := Nat.le_of_succ_le_succ h
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    have hpos : 0 < m ^ m := Nat.pos_of_ne_zero (pow_ne_zero m hm_pos.ne')
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    have hbase : (n + 1) * m ≤ (m + 1) * n := by nlinarith
    have hpow : (n + 1) ^ m * m ^ m ≤ (m + 1) ^ m * n ^ m := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left hbase m
    have hih := pow_le_pow_mul_choose m n hm_le
    have hchoose : (n + 1) * n.choose m = (m + 1) * (n + 1).choose (m + 1) := by
      linarith [Nat.add_one_mul_choose_eq n m]
    calc m ^ m * (n + 1) ^ (m + 1)
        = (n + 1) * ((n + 1) ^ m * m ^ m) := by ring
      _ ≤ (n + 1) * ((m + 1) ^ m * n ^ m) := Nat.mul_le_mul_left _ hpow
      _ = (n + 1) * (m + 1) ^ m * n ^ m := by ring
      _ ≤ (n + 1) * (m + 1) ^ m * (m ^ m * n.choose m) := Nat.mul_le_mul_left _ hih
      _ = m ^ m * ((m + 1) ^ m * ((n + 1) * n.choose m)) := by ring
      _ = m ^ m * ((m + 1) ^ m * ((m + 1) * (n + 1).choose (m + 1))) := by rw [hchoose]
      _ = m ^ m * ((m + 1) ^ (m + 1) * (n + 1).choose (m + 1)) := by ring

private theorem double_counting_bound (mode : DiagramMode) {k : ℕ}
    (P : PDCode k) (rP : Fin (4 * k)) (hP : P.IsChapmanAdmissible mode rP)
    {c : ℝ} {n m : ℕ} (_hn_th : mode.threshold ≤ n) (hn4 : 4 ≤ n)
    (_hm1 : 1 ≤ m) (_hmn : m ≤ n) (hcm : c * (n : ℝ) ≤ (m : ℝ)) :
    Nat.card { D : ChapmanDiagram mode n // (D.occurrenceCount P rP : ℝ) < c * (n : ℝ) } *
        n.choose m ≤
      4 ^ m * Nat.card (ChapmanDiagram mode (n + k * m)) := by
  classical
  have hk : 1 ≤ k := (isChapmanAdmissible_iff.mp hP).1
  have hP_conn := hP.isConnected
  have hn1 : 1 ≤ n := by omega
  let Bad := { D : ChapmanDiagram mode n // (D.occurrenceCount P rP : ℝ) < c * (n : ℝ) }
  let Subsets (C : Bad) : Finset (Finset (Fin (4 * n))) :=
    (posGoodDarts (Quotient.out C.1).1.1 (Quotient.out C.1).1.2).powersetCard m
  let Src := Σ C : Bad, { S : Finset (Fin (4 * n)) // S ∈ Subsets C }
  let embOf (C : Bad) (S : { S : Finset (Fin (4 * n)) // S ∈ Subsets C }) :
      Fin m ↪ Fin (4 * n) :=
    (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2).toEmbedding
  have hdisjOf (C : Bad) (S : { S : Finset (Fin (4 * n)) // S ∈ Subsets C }) :
      ∀ i j : Fin m, (Quotient.out C.1).1.1.edgePair.val (embOf C S i) ≠ embOf C S j := by
    intro i j
    have hsub := (Finset.mem_powersetCard.mp S.2).1
    have hi : embOf C S i ∈ posGoodDarts (Quotient.out C.1).1.1 (Quotient.out C.1).1.2 :=
      hsub (Finset.orderEmbOfFin_mem S.1 _ i)
    have hj : embOf C S j ∈ posGoodDarts (Quotient.out C.1).1.1 (Quotient.out C.1).1.2 :=
      hsub (Finset.orderEmbOfFin_mem S.1 _ j)
    have hcc : (Quotient.out C.1).1.1.crossingComponentCount = 1 :=
      (((Quotient.out C.1).1.1.componentCount_eq_one_iff_of_pos hn1).mp
        (Quotient.out C.1).2.2.2.1).1
    exact edgePair_ne_of_mem_posGoodDarts hcc hi hj
  let spliceMember (p : Src) : LabelledRootedDiagram mode (n + k * m) :=
    let x := Quotient.out p.1.1
    let s := embOf p.1 p.2
    let hsd := hdisjOf p.1 p.2
    have hens := multiSplice_ensemble hn1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 hP m s hsd
    ⟨(multiSplice x.1.1 P rP s hsd, multiHalfEquiv x.1.1 m P (.inl x.1.2)),
      multiSplice_halfEdge x.1.1 P rP s hsd, hens.2.1, hens.2.2.2.1, hens.2.2.2.2⟩
  let F : Src → ChapmanDiagram mode (n + k * m) :=
    fun p ↦ toChapmanDiagram mode (n + k * m) (spliceMember p)
  have hsrc_ge : Fintype.card Bad * n.choose m ≤ Fintype.card Src := by
    rw [Fintype.card_sigma]
    have hterm : ∀ C : Bad, n.choose m ≤ Fintype.card { S // S ∈ Subsets C } := fun C ↦ by
      rw [Fintype.card_coe, Finset.card_powersetCard]
      have hcc : (Quotient.out C.1).1.1.crossingComponentCount = 1 :=
        (((Quotient.out C.1).1.1.componentCount_eq_one_iff_of_pos hn1).mp
          (Quotient.out C.1).2.2.2.1).1
      exact Nat.choose_le_choose m (card_posGoodDarts_ge hn4 hcc _)
    calc Fintype.card Bad * n.choose m
        = ∑ _C : Bad, n.choose m := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ C : Bad, Fintype.card { S // S ∈ Subsets C } :=
          Finset.sum_le_sum fun C _ ↦ hterm C
  have hfib_le : ∀ C' : ChapmanDiagram mode (n + k * m),
      (Finset.univ.filter fun p : Src ↦ F p = C').card ≤ 4 ^ m := by
    intro C'
    by_cases hne : (Finset.univ.filter fun p : Src ↦ F p = C').Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
    let ystar := Quotient.out C'
    have hystar_eq : toChapmanDiagram mode (n + k * m) ystar = C' := by
      rw [toChapmanDiagram_def]; exact Quotient.out_eq C'
    obtain ⟨p₀, hp₀_mem⟩ := hne
    have hp₀_eq : F p₀ = C' := (Finset.mem_filter.mp hp₀_mem).2
    have hiso₀ : RootedIso (spliceMember p₀).1 ystar.1 :=
      toChapmanDiagram_eq_iff.mp (hp₀_eq.trans hystar_eq.symm)
    obtain ⟨ψ₀, hψ₀⟩ := rootedIso_iff.mp hiso₀
    have hocc_ystar : P.occurrenceCount rP ystar.1.1 ystar.1.2 ≤ 2 * m := by
      rw [← hψ₀.occurrenceCount_eq]
      let x₀ := Quotient.out p₀.1.1
      have hx₀_eq : toChapmanDiagram mode n x₀ = p₀.1.1 := by
        rw [toChapmanDiagram_def]; exact Quotient.out_eq p₀.1.1
      have hx₀_cnt : P.occurrenceCount rP x₀.1.1 x₀.1.2 < m := by
        have hltR : (P.occurrenceCount rP x₀.1.1 x₀.1.2 : ℝ) < (m : ℝ) := by
          rw [← ChapmanDiagram.occurrenceCount_toChapmanDiagram P rP x₀, hx₀_eq]
          exact lt_of_lt_of_le p₀.1.2 hcm
        exact_mod_cast hltR
      dsimp only [spliceMember]
      have hle := occurrenceCount_multiSplice_le hn1 (Quotient.out p₀.1.1).2.2.1
        (Quotient.out p₀.1.1).2.2.2.1 (Quotient.out p₀.1.1).2.2.2.2 (Quotient.out p₀.1.1).1.2
        hP (embOf p₀.1 p₀.2) (hdisjOf p₀.1 p₀.2)
      dsimp only [x₀] at hx₀_cnt
      omega
    let Fib := { p : Src // p ∈ Finset.univ.filter fun p ↦ F p = C' }
    have hψ_ex : ∀ q : Fib, ∃ ψ : Perm (Fin (4 * (n + k * m))),
        IsRootedDiagramIso (spliceMember q.1).1.1 (spliceMember q.1).1.2 ystar.1.1 ystar.1.2 ψ := by
      intro q
      have hq : F q.1 = C' := (Finset.mem_filter.mp q.2).2
      exact rootedIso_iff.mp (toChapmanDiagram_eq_iff.mp (hq.trans hystar_eq.symm))
    let tag (q : Fib) :
        { T : Finset (PatternOccurrence P rP ystar.1.1 ystar.1.2) //
          T ∈ (Finset.univ :
            Finset (PatternOccurrence P rP ystar.1.1 ystar.1.2)).powersetCard m } :=
      let ψ := (hψ_ex q).choose
      let hψ := (hψ_ex q).choose_spec
      let x := Quotient.out q.1.1.1
      let f : Fin m → PatternOccurrence P rP ystar.1.1 ystar.1.2 :=
        fun j ↦ hψ.mapPatternOccurrence
          (multiSpliceOccurrence x.1.1 x.1.2 P rP (embOf q.1.1 q.1.2) (hdisjOf q.1.1 q.1.2) j)
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ h
        have hh := congrArg (fun o ↦ o.halfEdgeMap ⟨0, by omega⟩) h
        dsimp only [f] at hh
        rw [hψ.halfEdgeMap_mapPatternOccurrence, hψ.halfEdgeMap_mapPatternOccurrence] at hh
        have hocc_eq := PatternOccurrence.eq_of_halfEdgeMap_eq hP_conn (ψ.injective hh)
        have hcr := congrArg (fun o ↦ o.crossingMap ⟨0, hk⟩) hocc_eq
        simp only [multiSpliceOccurrence_crossingMap_apply] at hcr
        exact congrArg Prod.snd (finProdFinEquiv.injective (Fin.natAdd_injective (k * m) n hcr))
      ⟨Finset.univ.image f, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]⟩⟩
    have htag_inj : Function.Injective tag := by
      intro q₁ q₂ heq
      have hT : (tag q₁).1 = (tag q₂).1 := congrArg Subtype.val heq
      set ψ₁ := (hψ_ex q₁).choose
      have hψ₁ := (hψ_ex q₁).choose_spec
      set ψ₂ := (hψ_ex q₂).choose
      have hψ₂ := (hψ_ex q₂).choose_spec
      let φ : Perm (Fin (4 * (n + k * m))) := ψ₂⁻¹ * ψ₁
      have hφ : IsRootedDiagramIso (spliceMember q₁.1).1.1 (spliceMember q₁.1).1.2
          (spliceMember q₂.1).1.1 (spliceMember q₂.1).1.2 φ := by
        obtain ⟨hi1, hr1⟩ := isRootedDiagramIso_iff.mp hψ₁
        obtain ⟨hi2, hr2⟩ := isRootedDiagramIso_iff.mp hψ₂
        refine isRootedDiagramIso_iff.mpr ⟨hi1.trans hi2.symm, ?_⟩
        change ψ₂⁻¹ (ψ₁ (spliceMember q₁.1).1.2) = (spliceMember q₂.1).1.2
        rw [hr1, ← hr2]
        exact ψ₂.symm_apply_apply _
      have hmap : ∀ j₁ : Fin m, ∃ j₂ : Fin m,
          hφ.mapPatternOccurrence
            (multiSpliceOccurrence (Quotient.out q₁.1.1.1).1.1 (Quotient.out q₁.1.1.1).1.2
              P rP (embOf q₁.1.1 q₁.1.2) (hdisjOf q₁.1.1 q₁.1.2) j₁) =
            multiSpliceOccurrence (Quotient.out q₂.1.1.1).1.1 (Quotient.out q₂.1.1.1).1.2
              P rP (embOf q₂.1.1 q₂.1.2) (hdisjOf q₂.1.1 q₂.1.2) j₂ := by
        intro j₁
        have hmem1 : hψ₁.mapPatternOccurrence
            (multiSpliceOccurrence (Quotient.out q₁.1.1.1).1.1 (Quotient.out q₁.1.1.1).1.2
              P rP (embOf q₁.1.1 q₁.1.2) (hdisjOf q₁.1.1 q₁.1.2) j₁) ∈ (tag q₁).1 :=
          Finset.mem_image_of_mem _ (Finset.mem_univ j₁)
        rw [hT] at hmem1
        obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp hmem1
        refine ⟨j₂, ?_⟩
        apply PatternOccurrence.eq_of_halfEdgeMap_eq hP_conn (h₀ := ⟨0, by omega⟩)
        apply ψ₂.injective
        have h2 := hφ.halfEdgeMap_mapPatternOccurrence
          (multiSpliceOccurrence (Quotient.out q₁.1.1.1).1.1 (Quotient.out q₁.1.1.1).1.2
            P rP (embOf q₁.1.1 q₁.1.2) (hdisjOf q₁.1.1 q₁.1.2) j₁) ⟨0, by omega⟩
        have h3 := congrArg (fun o ↦ o.halfEdgeMap ⟨0, by omega⟩) hj₂.symm
        rw [hψ₁.halfEdgeMap_mapPatternOccurrence, hψ₂.halfEdgeMap_mapPatternOccurrence] at h3
        rw [h2, show ψ₂ (φ _) = ψ₁ _ by
          change (ψ₂ * (ψ₂⁻¹ * ψ₁)) _ = ψ₁ _
          rw [← mul_assoc, mul_inv_cancel, one_mul], ← h3]
      have hcl₁ := (((Quotient.out q₁.1.1.1).1.1.componentCount_eq_one_iff_of_pos hn1).mp
        (Quotient.out q₁.1.1.1).2.2.2.1).2
      have hcl₂ := (((Quotient.out q₂.1.1.1).1.1.componentCount_eq_one_iff_of_pos hn1).mp
        (Quotient.out q₂.1.1.1).2.2.2.1).2
      obtain ⟨φ₀, hφ₀_iso, hφ₀_s⟩ := multiSplice_recovery_iso (hcl₁.trans hcl₂.symm) hφ hmap
      have hC_eq_val : q₁.1.1.1 = q₂.1.1.1 := by
        have ho1 : toChapmanDiagram mode n (Quotient.out q₁.1.1.1) = q₁.1.1.1 := by
          rw [toChapmanDiagram_def]; exact Quotient.out_eq _
        have ho2 : toChapmanDiagram mode n (Quotient.out q₂.1.1.1) = q₂.1.1.1 := by
          rw [toChapmanDiagram_def]; exact Quotient.out_eq _
        rw [← ho1, ← ho2, toChapmanDiagram_eq_iff, rootedIso_iff]
        exact ⟨φ₀, hφ₀_iso⟩
      have hC_eq : q₁.1.1 = q₂.1.1 := Subtype.ext hC_eq_val
      obtain ⟨⟨C₁, S₁⟩, hq₁⟩ := q₁
      obtain ⟨⟨C₂, S₂⟩, hq₂⟩ := q₂
      dsimp only at hC_eq hφ₀_iso hφ₀_s
      subst hC_eq
      have hconn₁ : (Quotient.out C₁.1).1.1.toPermutationTriple.IsConnected :=
        isConnected_toPermutationTriple_of_crossingComponentCount_eq_one
          (((Quotient.out C₁.1).1.1.componentCount_eq_one_iff_of_pos hn1).mp
            (Quotient.out C₁.1).2.2.2.1).1
      have hid_iso : IsRootedDiagramIso (Quotient.out C₁.1).1.1 (Quotient.out C₁.1).1.2
          (Quotient.out C₁.1).1.1 (Quotient.out C₁.1).1.2 1 :=
        isRootedDiagramIso_iff.mpr ⟨IsDiagramIso.refl _, rfl⟩
      have hφ₀_one : φ₀ = 1 := IsRootedDiagramIso.unique hconn₁ hφ₀_iso hid_iso
      have hS_sub : S₁.1 ⊆ S₂.1 := by
        intro z hz
        have hrange : z ∈ Set.range (S₁.1.orderEmbOfFin (Finset.mem_powersetCard.mp S₁.2).2) := by
          rw [Finset.range_orderEmbOfFin]; exact hz
        obtain ⟨j₁, hj₁⟩ := hrange
        obtain ⟨j₂, hj₂⟩ := hφ₀_s j₁
        rw [hφ₀_one, Perm.one_apply] at hj₂
        have heq_z : z = embOf C₁ S₂ j₂ := hj₁.symm.trans hj₂
        rw [heq_z]
        exact Finset.orderEmbOfFin_mem S₂.1 _ j₂
      have hS_eq : S₁ = S₂ := Subtype.ext (Finset.eq_of_subset_of_card_le hS_sub
        (by rw [(Finset.mem_powersetCard.mp S₁.2).2, (Finset.mem_powersetCard.mp S₂.2).2]))
      subst hS_eq
      rfl
    have hfib_card_eq : (Finset.univ.filter fun p : Src ↦ F p = C').card = Fintype.card Fib :=
      (Fintype.card_coe (Finset.univ.filter fun p : Src ↦ F p = C')).symm.trans
        (Fintype.card_congr (Equiv.refl _))
    rw [hfib_card_eq]
    calc Fintype.card Fib
        ≤ Fintype.card { T //
            T ∈ (Finset.univ :
              Finset (PatternOccurrence P rP ystar.1.1 ystar.1.2)).powersetCard m } :=
          Fintype.card_le_of_injective tag htag_inj
      _ = ((Finset.univ :
            Finset (PatternOccurrence P rP ystar.1.1 ystar.1.2)).powersetCard m).card :=
          Fintype.card_coe _
      _ = (P.occurrenceCount rP ystar.1.1 ystar.1.2).choose m := by
          rw [Finset.card_powersetCard, Finset.card_univ, occurrenceCount_def]
      _ ≤ (2 * m).choose m := Nat.choose_le_choose m hocc_ystar
      _ = m.centralBinom := rfl
      _ ≤ 4 ^ m := Nat.centralBinom_le_four_pow m
  have htot : Fintype.card Src =
      ∑ C' : ChapmanDiagram mode (n + k * m),
        (Finset.univ.filter fun p : Src ↦ F p = C').card := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := F) (s := (Finset.univ : Finset Src))
      (t := (Finset.univ : Finset (ChapmanDiagram mode (n + k * m))))
      (fun _ _ ↦ Finset.mem_univ _)
    simpa using this
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc Fintype.card Bad * n.choose m
      ≤ Fintype.card Src := hsrc_ge
    _ = ∑ C' : ChapmanDiagram mode (n + k * m),
          (Finset.univ.filter fun p : Src ↦ F p = C').card := htot
    _ ≤ ∑ _C' : ChapmanDiagram mode (n + k * m), 4 ^ m :=
          Finset.sum_le_sum fun C' _ ↦ hfib_le C'
    _ = 4 ^ m * Fintype.card (ChapmanDiagram mode (n + k * m)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- **Chapman's Pattern Theorem (`\label{thm:rd-chapman-pattern-main}`)**: for `mode ∈ {.gen, .red}`
and every Chapman-admissible rooted diagram code `(P, rP)` on `k ≥ 1` crossings, there exist
positive real constants `c, C, α > 0` such that for every `n ≥ mode.threshold`, the fraction of
rooted isomorphism classes `D ∈ ChapmanDiagram mode n` with `D.occurrenceCount P rP < c * n` is
at most `C * exp (-α * n)`.

Citation: H. Chapman, *Asymptotic laws for random knot diagrams*, J. Phys. A: Math. Theor. 50
(2017), 225001, Theorem 4 and Propositions 3, 10; E. A. Bender, Z. Gao, and L. B. Richmond,
*Submaps of maps. I. General 0-1 laws*, J. Combin. Theory Ser. B 55 (1992), 104-117. -/
theorem chapman_pattern_theorem (mode : DiagramMode) {k : ℕ}
    (P : PDCode k) (rP : Fin (4 * k)) (hP : P.IsChapmanAdmissible mode rP) :
    ∃ c C α : ℝ, 0 < c ∧ 0 < C ∧ 0 < α ∧
      ∀ n : ℕ, mode.threshold ≤ n →
        (Nat.card { D : ChapmanDiagram mode n //
            (D.occurrenceCount P rP : ℝ) < c * (n : ℝ) } : ℝ) ≤
          C * Real.exp (-α * (n : ℝ)) * (Nat.card (ChapmanDiagram mode n) : ℝ) := by
  classical
  let μ : ℝ := chapmanGrowthConstant mode
  have hμ_ge1 : 1 ≤ μ := one_le_chapmanGrowthConstant mode
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ_ge1
  have hμk_ge1 : 1 ≤ μ ^ k := one_le_pow₀ hμ_ge1
  have hμk_pos : 0 < μ ^ k := lt_of_lt_of_le zero_lt_one hμk_ge1
  let δ : ℝ := 1 / (8 * μ ^ k)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 8 := by
    dsimp only [δ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let c : ℝ := δ / 2
  have hc_pos : 0 < c := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let β : ℝ := δ * Real.log 2
  have hβ_pos : 0 < β := mul_pos hδ_pos hlog2_pos
  let α : ℝ := β / 2
  have hα_pos : 0 < α := half_pos hβ_pos
  let μ₀ : ℝ := μ * Real.exp (-α)
  have hμ₀_pos : 0 < μ₀ := mul_pos hμ_pos (Real.exp_pos _)
  have hμ₀_lt : μ₀ < μ := by
    have hexp_lt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  obtain ⟨K, hK_pos, hK_bound⟩ := exists_pow_le_mul_card_chapmanDiagram mode hμ₀_pos hμ₀_lt
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ)
  let N₁ : ℕ := max (max mode.threshold 4) N₀
  let C : ℝ := max (2 * K) (Real.exp (α * (N₁ : ℝ)))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c, C, α, hc_pos, hC_pos, hα_pos, fun n hn ↦ ?_⟩
  by_cases hn_large : N₁ ≤ n
  · have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_large
    have hn_pos : 0 < n := by omega
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hδn_ge2 : 2 ≤ δ * (n : ℝ) := by
      have hgt : 2 / δ < (n : ℝ) :=
        lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn_large))
      have := (div_lt_iff₀ hδ_pos).mp hgt
      linarith
    let m : ℕ := ⌊δ * (n : ℝ)⌋₊
    have hm_le_δn : (m : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
    have hδn_lt_m1 : δ * (n : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_ge2 : 2 ≤ m := Nat.le_floor hδn_ge2
    have hm1 : 1 ≤ m := by omega
    have hmn : m ≤ n := by
      have hmR : (m : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast hmR
    have hcm : c * (n : ℝ) ≤ (m : ℝ) := by
      dsimp only [c]
      linarith
    have hdc := double_counting_bound mode P rP hP hn hn4 hm1 hmn hcm
    let b_n := Nat.card { D : ChapmanDiagram mode n //
      (D.occurrenceCount P rP : ℝ) < c * (n : ℝ) }
    let d_nm := Nat.card (ChapmanDiagram mode (n + k * m))
    have hdc_R : (b_n : ℝ) * (n.choose m : ℝ) ≤ (4 : ℝ) ^ m * (d_nm : ℝ) := by
      exact_mod_cast hdc
    have hchoose_R : (n : ℝ) ^ m ≤ (m : ℝ) ^ m * (n.choose m : ℝ) := by
      exact_mod_cast pow_le_pow_mul_choose m n hmn
    have hm_pow : (m : ℝ) ^ m ≤ δ ^ m * (n : ℝ) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_δn m
    have hbn_nm : (b_n : ℝ) * (n : ℝ) ^ m ≤
        (4 * δ) ^ m * (d_nm : ℝ) * (n : ℝ) ^ m := by
      calc (b_n : ℝ) * (n : ℝ) ^ m
          ≤ (b_n : ℝ) * ((m : ℝ) ^ m * (n.choose m : ℝ)) :=
            mul_le_mul_of_nonneg_left hchoose_R (Nat.cast_nonneg _)
        _ = (m : ℝ) ^ m * ((b_n : ℝ) * (n.choose m : ℝ)) := by ring
        _ ≤ (m : ℝ) ^ m * ((4 : ℝ) ^ m * (d_nm : ℝ)) :=
            mul_le_mul_of_nonneg_left hdc_R (by positivity)
        _ ≤ (δ ^ m * (n : ℝ) ^ m) * ((4 : ℝ) ^ m * (d_nm : ℝ)) :=
            mul_le_mul_of_nonneg_right hm_pow (by positivity)
        _ = (4 * δ) ^ m * (d_nm : ℝ) * (n : ℝ) ^ m := by rw [mul_pow]; ring
    have hbn_le1 : (b_n : ℝ) ≤ (4 * δ) ^ m * (d_nm : ℝ) :=
      le_of_mul_le_mul_right hbn_nm (pow_pos hnR_pos m)
    have hd_upper : (d_nm : ℝ) ≤ μ ^ n * (μ ^ k) ^ m := by
      have h1 := card_chapmanDiagram_le_chapmanGrowthConstant_pow mode (n + k * m)
      rwa [pow_add, pow_mul] at h1
    have hprod_half : 4 * δ * μ ^ k = 1 / 2 := by
      dsimp only [δ]
      field_simp
      ring
    have hbn_le2 : (b_n : ℝ) ≤ (1 / 2 : ℝ) ^ m * μ ^ n := by
      calc (b_n : ℝ) ≤ (4 * δ) ^ m * (μ ^ n * (μ ^ k) ^ m) :=
            le_trans hbn_le1 (mul_le_mul_of_nonneg_left hd_upper (by positivity))
        _ = (4 * δ * μ ^ k) ^ m * μ ^ n := by
            rw [mul_pow ((4 : ℝ) * δ) (μ ^ k) m]; ring
        _ = (1 / 2 : ℝ) ^ m * μ ^ n := by rw [hprod_half]
    have hhalf_pow : (1 / 2 : ℝ) ^ m ≤ 2 * Real.exp (-β * (n : ℝ)) := by
      have hhalf_exp : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [hhalf_exp, ← Real.exp_nat_mul]
      have hexp_le : (m : ℝ) * (-Real.log 2) ≤ Real.log 2 + (-β * (n : ℝ)) := by
        dsimp only [β]
        nlinarith
      calc Real.exp ((m : ℝ) * (-Real.log 2))
          ≤ Real.exp (Real.log 2 + (-β * (n : ℝ))) := Real.exp_le_exp.mpr hexp_le
        _ = 2 * Real.exp (-β * (n : ℝ)) := by
            rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hμ_dn : μ ^ n ≤ K * Real.exp (α * (n : ℝ)) *
        (Nat.card (ChapmanDiagram mode n) : ℝ) := by
      have hKb := hK_bound n hn
      have hμ0_pow : μ₀ ^ n = μ ^ n * Real.exp (-α * (n : ℝ)) := by
        dsimp only [μ₀]
        rw [mul_pow, ← Real.exp_nat_mul]
        ring_nf
      rw [hμ0_pow] at hKb
      have hmul := mul_le_mul_of_nonneg_left hKb (Real.exp_pos (α * (n : ℝ))).le
      calc μ ^ n
          = Real.exp (α * (n : ℝ)) * (μ ^ n * Real.exp (-α * (n : ℝ))) := by
              rw [mul_left_comm, ← Real.exp_add, show α * (n : ℝ) + -α * (n : ℝ) = 0 by ring,
                Real.exp_zero, mul_one]
        _ ≤ Real.exp (α * (n : ℝ)) * (K * (Nat.card (ChapmanDiagram mode n) : ℝ)) := hmul
        _ = K * Real.exp (α * (n : ℝ)) * (Nat.card (ChapmanDiagram mode n) : ℝ) := by ring
    have hC_ge : 2 * K ≤ C := le_max_left _ _
    calc (b_n : ℝ)
        ≤ (2 * Real.exp (-β * (n : ℝ))) *
            (K * Real.exp (α * (n : ℝ)) * (Nat.card (ChapmanDiagram mode n) : ℝ)) := by
          exact le_trans hbn_le2 (mul_le_mul hhalf_pow hμ_dn (by positivity) (by positivity))
      _ = (2 * K) * (Real.exp (-β * (n : ℝ)) * Real.exp (α * (n : ℝ))) *
            (Nat.card (ChapmanDiagram mode n) : ℝ) := by ring
      _ = (2 * K) * Real.exp (-α * (n : ℝ)) * (Nat.card (ChapmanDiagram mode n) : ℝ) := by
          rw [← Real.exp_add]
          have hexp_eq : -β * (n : ℝ) + α * (n : ℝ) = -α * (n : ℝ) := by
            dsimp only [α]; ring
          rw [hexp_eq]
      _ ≤ C * Real.exp (-α * (n : ℝ)) * (Nat.card (ChapmanDiagram mode n) : ℝ) := by
          gcongr
  · push Not at hn_large
    have hsub_le : Nat.card { D : ChapmanDiagram mode n //
        (D.occurrenceCount P rP : ℝ) < c * (n : ℝ) } ≤
        Nat.card (ChapmanDiagram mode n) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have h1_le : (1 : ℝ) ≤ C * Real.exp (-α * (n : ℝ)) := by
      have hn_le_N1 : (n : ℝ) ≤ (N₁ : ℝ) := Nat.cast_le.mpr hn_large.le
      have hC_exp : Real.exp (α * (N₁ : ℝ)) ≤ C := le_max_right _ _
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (α * (N₁ : ℝ) + -α * (n : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (α * (N₁ : ℝ)) * Real.exp (-α * (n : ℝ)) := Real.exp_add _ _
        _ ≤ C * Real.exp (-α * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hC_exp (Real.exp_pos _).le
    calc (Nat.card { D : ChapmanDiagram mode n //
          (D.occurrenceCount P rP : ℝ) < c * (n : ℝ) } : ℝ)
        ≤ 1 * (Nat.card (ChapmanDiagram mode n) : ℝ) := by
          rw [one_mul]; exact_mod_cast hsub_le
      _ ≤ (C * Real.exp (-α * (n : ℝ))) * (Nat.card (ChapmanDiagram mode n) : ℝ) :=
          mul_le_mul_of_nonneg_right h1_le (Nat.cast_nonneg _)

end ChapmanPillar

section PatternCorollaries

/-- **Labelled-ensemble Chapman pattern theorem (`\label{cor:rd-chapman-pattern-labelled}`)**: the
exact same exponential tail bound transfers from `ChapmanDiagram mode n` to
`LabelledRootedDiagram mode n` via the uniform `n! * 4 ^ n`-to-`1` fiber rigidity of
`toChapmanDiagram`. -/
theorem chapman_pattern_theorem_labelled (mode : DiagramMode) {k : ℕ}
    (P : PDCode k) (rP : Fin (4 * k)) (hP : P.IsChapmanAdmissible mode rP) :
    ∃ c C α : ℝ, 0 < c ∧ 0 < C ∧ 0 < α ∧
      ∀ n : ℕ, mode.threshold ≤ n →
        (Nat.card { x : LabelledRootedDiagram mode n //
            (P.occurrenceCount rP x.1.1 x.1.2 : ℝ) < c * (n : ℝ) } : ℝ) ≤
          C * Real.exp (-α * (n : ℝ)) * (Nat.card (LabelledRootedDiagram mode n) : ℝ) := by
  classical
  obtain ⟨c, C, α, hc, hC, hα, hbound⟩ := chapman_pattern_theorem mode P rP hP
  refine ⟨c, C, α, hc, hC, hα, fun n hn ↦ ?_⟩
  have hfib_card :
      Nat.card { x : LabelledRootedDiagram mode n //
          (P.occurrenceCount rP x.1.1 x.1.2 : ℝ) < c * (n : ℝ) } =
        n.factorial * 4 ^ n *
          Nat.card { D : ChapmanDiagram mode n //
            (D.occurrenceCount P rP : ℝ) < c * (n : ℝ) } := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype]
    let B : Finset (ChapmanDiagram mode n) :=
      Finset.univ.filter fun D ↦ (D.occurrenceCount P rP : ℝ) < c * (n : ℝ)
    let A : Finset (LabelledRootedDiagram mode n) :=
      Finset.univ.filter fun x ↦ (P.occurrenceCount rP x.1.1 x.1.2 : ℝ) < c * (n : ℝ)
    have hmap : ∀ x ∈ A, toChapmanDiagram mode n x ∈ B := by
      intro x hx
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and,
        ChapmanDiagram.occurrenceCount_toChapmanDiagram] at hx ⊢
      exact hx
    have hcard_eq : A.card = ∑ D ∈ B, (A.filter fun x ↦ toChapmanDiagram mode n x = D).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    have hfib_eq : ∀ D ∈ B,
        (A.filter fun x ↦ toChapmanDiagram mode n x = D).card = n.factorial * 4 ^ n := by
      intro D hD
      have hsub : (A.filter fun x ↦ toChapmanDiagram mode n x = D) =
          Finset.univ.filter fun x ↦ toChapmanDiagram mode n x = D := by
        ext x
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hD ⊢
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        rw [← ChapmanDiagram.occurrenceCount_toChapmanDiagram (P := P) (rP := rP) x, h]
        exact hD
      rw [hsub, card_fiber_eq]
    rw [show (Finset.univ.filter fun x : LabelledRootedDiagram mode n ↦
        (P.occurrenceCount rP x.1.1 x.1.2 : ℝ) < c * (n : ℝ)) = A from rfl,
      show (Finset.univ.filter fun D : ChapmanDiagram mode n ↦
        (D.occurrenceCount P rP : ℝ) < c * (n : ℝ)) = B from rfl,
      hcard_eq, Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul, mul_comm]
  have htot : Nat.card (LabelledRootedDiagram mode n) =
       n.factorial * 4 ^ n * Nat.card (ChapmanDiagram mode n) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_labelledRootedDiagram_eq]
  rw [hfib_card, htot,
    show (n.factorial * 4 ^ n *
        Nat.card { D : ChapmanDiagram mode n // (D.occurrenceCount P rP : ℝ) < c * (n : ℝ) } : ℕ) =
      (n.factorial * 4 ^ n) *
        Nat.card { D : ChapmanDiagram mode n // (D.occurrenceCount P rP : ℝ) < c * (n : ℝ) }
      from rfl,
    show (n.factorial * 4 ^ n * Nat.card (ChapmanDiagram mode n) : ℕ) =
      (n.factorial * 4 ^ n) * Nat.card (ChapmanDiagram mode n) from rfl,
    Nat.cast_mul (n.factorial * 4 ^ n), Nat.cast_mul (n.factorial * 4 ^ n)]
  have hfac_nn : (0 : ℝ) ≤ ((n.factorial * 4 ^ n : ℕ) : ℝ) := by positivity
  calc ((n.factorial * 4 ^ n : ℕ) : ℝ) *
        (Nat.card { D : ChapmanDiagram mode n //
          (D.occurrenceCount P rP : ℝ) < c * (n : ℝ) } : ℝ)
      ≤ ((n.factorial * 4 ^ n : ℕ) : ℝ) *
          (C * Real.exp (-α * (n : ℝ)) * (Nat.card (ChapmanDiagram mode n) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbound n hn) hfac_nn
    _ = C * Real.exp (-α * (n : ℝ)) *
          (((n.factorial * 4 ^ n : ℕ) : ℝ) * (Nat.card (ChapmanDiagram mode n) : ℝ)) := by ring

/-- **Separated asymmetric trefoil slot tail bound (`\label{cor:rd-chapman-pattern-trefoil}`)**: for
`mode ∈ {.gen, .red}`, there exist constants `c_sep > 0`, `C > 0`, and `α > 0` such that for all
`n ≥ mode.threshold`, outside at most a `C * exp (-α * n)` fraction of
`x : LabelledRootedDiagram mode n`, `x` contains a set `S` of at least `c_sep * n` pairwise
distance-`3` separated occurrences of `(trefoilAsymPattern, trefoilAsymRoot)^\circ`. -/
theorem chapman_trefoil_pattern_labelled (mode : DiagramMode) :
    ∃ c_sep C α : ℝ, 0 < c_sep ∧ 0 < C ∧ 0 < α ∧
      ∀ n : ℕ, mode.threshold ≤ n →
        (Nat.card { x : LabelledRootedDiagram mode n //
            ¬ ∃ S : Finset (PatternOccurrence trefoilAsymPattern trefoilAsymRoot x.1.1 x.1.2),
              (S : Set (PatternOccurrence trefoilAsymPattern trefoilAsymRoot x.1.1 x.1.2)).Pairwise
                PatternOccurrence.AreDistanceThreeSeparated ∧
              c_sep * (n : ℝ) ≤ (S.card : ℝ) } : ℝ) ≤
          C * Real.exp (-α * (n : ℝ)) * (Nat.card (LabelledRootedDiagram mode n) : ℝ) := by
  classical
  obtain ⟨c, C, α, hc, hC, hα, hbound⟩ := chapman_pattern_theorem_labelled mode
    trefoilAsymPattern trefoilAsymRoot (trefoilAsymPattern_isChapmanAdmissible mode)
  refine ⟨c / 756, C, α, by positivity, hC, hα, fun n hn ↦ ?_⟩
  have hsub :
      Nat.card { x : LabelledRootedDiagram mode n //
          ¬ ∃ S : Finset (PatternOccurrence trefoilAsymPattern trefoilAsymRoot x.1.1 x.1.2),
            (S : Set (PatternOccurrence trefoilAsymPattern trefoilAsymRoot x.1.1 x.1.2)).Pairwise
              PatternOccurrence.AreDistanceThreeSeparated ∧
            (c / 756) * (n : ℝ) ≤ (S.card : ℝ) } ≤
        Nat.card { x : LabelledRootedDiagram mode n //
          (trefoilAsymPattern.occurrenceCount trefoilAsymRoot x.1.1 x.1.2 : ℝ) <
            c * (n : ℝ) } := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype]
    refine Finset.card_le_card fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_contra hge
    push Not at hge
    obtain ⟨S, hpw, hle⟩ := exists_separated_patternOccurrences (by decide : 0 < 3)
      (trefoilAsymPattern_isChapmanAdmissible mode).isConnected x.1.1 x.1.2
    have hleR : (trefoilAsymPattern.occurrenceCount trefoilAsymRoot x.1.1 x.1.2 : ℝ) ≤
        756 * (S.card : ℝ) := by
      have : trefoilAsymPattern.occurrenceCount trefoilAsymRoot x.1.1 x.1.2 ≤ 756 * S.card := by
        simpa using hle
      exact_mod_cast this
    exact hx ⟨S, hpw, by linarith⟩
  exact le_trans (Nat.cast_le.mpr hsub) (hbound n hn)

/-- Real-valued tail bound on the uniform ensemble `chapmanDiagramPMF mode n hn` for any
Chapman-admissible pattern `(P, rP)`. -/
theorem chapmanDiagramPMF_occurrenceCount_lt_le (mode : DiagramMode) {k : ℕ}
    (P : PDCode k) (rP : Fin (4 * k)) (hP : P.IsChapmanAdmissible mode rP) :
    ∃ c C α : ℝ, 0 < c ∧ 0 < C ∧ 0 < α ∧
      ∀ (n : ℕ) (hn : mode.threshold ≤ n),
        (∑' D : ChapmanDiagram mode n,
          ({ D : ChapmanDiagram mode n |
            (D.occurrenceCount P rP : ℝ) < c * (n : ℝ) }).indicator
            (fun D ↦ (chapmanDiagramPMF mode n hn D).toReal) D) ≤
          C * Real.exp (-α * (n : ℝ)) := by
  classical
  obtain ⟨c, C, α, hc, hC, hα, hbound⟩ := chapman_pattern_theorem mode P rP hP
  refine ⟨c, C, α, hc, hC, hα, fun n hn ↦ ?_⟩
  have : Nonempty (ChapmanDiagram mode n) := (nonempty_chapmanDiagram_iff mode n).mpr hn
  have hpos : (0 : ℝ) < (Fintype.card (ChapmanDiagram mode n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsum :
      (∑' D : ChapmanDiagram mode n,
          ({ D : ChapmanDiagram mode n |
            (D.occurrenceCount P rP : ℝ) < c * (n : ℝ) }).indicator
            (fun D ↦ (chapmanDiagramPMF mode n hn D).toReal) D) =
        (Nat.card { D : ChapmanDiagram mode n //
          (D.occurrenceCount P rP : ℝ) < c * (n : ℝ) } : ℝ) /
        (Nat.card (ChapmanDiagram mode n) : ℝ) := by
    rw [tsum_fintype]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter,
      chapmanDiagramPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [hsum, div_le_iff₀ (by simpa [Nat.card_eq_fintype_card] using hpos)]
  exact hbound n hn

/-- Real-valued tail bound on `labelledRootedDiagramPMF mode n hn` for failing to contain at least
`c_sep * n` pairwise distance-`3` separated occurrences of `(trefoilAsymPattern,
trefoilAsymRoot)^\circ`. -/
theorem labelledRootedDiagramPMF_trefoil_separated_tail (mode : DiagramMode) :
    ∃ c_sep C α : ℝ, 0 < c_sep ∧ 0 < C ∧ 0 < α ∧
      ∀ (n : ℕ) (hn : mode.threshold ≤ n),
        (∑' x : LabelledRootedDiagram mode n,
          ({ x : LabelledRootedDiagram mode n |
            ¬ ∃ S : Finset (PatternOccurrence trefoilAsymPattern trefoilAsymRoot x.1.1 x.1.2),
              (S : Set (PatternOccurrence trefoilAsymPattern trefoilAsymRoot x.1.1 x.1.2)).Pairwise
                PatternOccurrence.AreDistanceThreeSeparated ∧
              c_sep * (n : ℝ) ≤ (S.card : ℝ) }).indicator
            (fun x ↦ (labelledRootedDiagramPMF mode n hn x).toReal) x) ≤
          C * Real.exp (-α * (n : ℝ)) := by
  classical
  obtain ⟨c_sep, C, α, hc, hC, hα, hbound⟩ := chapman_trefoil_pattern_labelled mode
  refine ⟨c_sep, C, α, hc, hC, hα, fun n hn ↦ ?_⟩
  have : Nonempty (LabelledRootedDiagram mode n) :=
    (nonempty_labelledRootedDiagram_iff mode n).mpr hn
  have hpos : (0 : ℝ) < (Fintype.card (LabelledRootedDiagram mode n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsum :
      (∑' x : LabelledRootedDiagram mode n,
          ({ x : LabelledRootedDiagram mode n |
            ¬ ∃ S : Finset (PatternOccurrence trefoilAsymPattern trefoilAsymRoot x.1.1 x.1.2),
              (S : Set (PatternOccurrence trefoilAsymPattern trefoilAsymRoot x.1.1 x.1.2)).Pairwise
                PatternOccurrence.AreDistanceThreeSeparated ∧
              c_sep * (n : ℝ) ≤ (S.card : ℝ) }).indicator
            (fun x ↦ (labelledRootedDiagramPMF mode n hn x).toReal) x) =
        (Nat.card { x : LabelledRootedDiagram mode n //
          ¬ ∃ S : Finset (PatternOccurrence trefoilAsymPattern trefoilAsymRoot x.1.1 x.1.2),
            (S : Set (PatternOccurrence trefoilAsymPattern trefoilAsymRoot x.1.1 x.1.2)).Pairwise
              PatternOccurrence.AreDistanceThreeSeparated ∧
            c_sep * (n : ℝ) ≤ (S.card : ℝ) } : ℝ) /
        (Nat.card (LabelledRootedDiagram mode n) : ℝ) := by
    rw [tsum_fintype]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter,
      labelledRootedDiagramPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [hsum, div_le_iff₀ (by simpa [Nat.card_eq_fintype_card] using hpos)]
  exact hbound n hn

end PatternCorollaries

section StandardLeanAxiomsSharpnessRefutations

/-- Helper: if `D.occurrenceCount P rP = 0` for all `D : ChapmanDiagram mode n`, then Chapman's
exponential pattern-theorem conclusion is unconditionally false for `(P, rP)`. -/
private theorem not_chapman_pattern_bound_of_forall_zero (mode : DiagramMode) {k : ℕ}
    (P : PDCode k) (rP : Fin (4 * k))
    (hzero : ∀ n : ℕ, mode.threshold ≤ n → ∀ D : ChapmanDiagram mode n,
      D.occurrenceCount P rP = 0) :
    ¬ ∃ c C α : ℝ, 0 < c ∧ 0 < C ∧ 0 < α ∧
      ∀ n : ℕ, mode.threshold ≤ n →
        (Nat.card { D : ChapmanDiagram mode n //
            (D.occurrenceCount P rP : ℝ) < c * (n : ℝ) } : ℝ) ≤
          C * Real.exp (-α * (n : ℝ)) * (Nat.card (ChapmanDiagram mode n) : ℝ) := by
  rintro ⟨c, C, α, hc, hC, hα, hbound⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.log C / α)
  let n : ℕ := max (max mode.threshold 1) m
  have hn_th : mode.threshold ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn_pos : 0 < n :=
    lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) (le_max_left _ _))
  have hn_m : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hall : ∀ D : ChapmanDiagram mode n, (D.occurrenceCount P rP : ℝ) < c * (n : ℝ) := by
    intro D
    rw [hzero n hn_th D, Nat.cast_zero]
    exact mul_pos hc (Nat.cast_pos.mpr hn_pos)
  have hcard_eq :
      Nat.card { D : ChapmanDiagram mode n //
          (D.occurrenceCount P rP : ℝ) < c * (n : ℝ) } =
        Nat.card (ChapmanDiagram mode n) := by
    refine Nat.card_congr
      { toFun := Subtype.val
        invFun := fun D ↦ ⟨D, hall D⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have : Nonempty (ChapmanDiagram mode n) := (nonempty_chapmanDiagram_iff mode n).mpr hn_th
  have hcard_pos : (0 : ℝ) < (Nat.card (ChapmanDiagram mode n) : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hle := hbound n hn_th
  rw [hcard_eq] at hle
  have h1 : (1 : ℝ) ≤ C * Real.exp (-α * (n : ℝ)) := by
    nlinarith
  have hlog : Real.log C < α * (n : ℝ) := by
    have hgt : Real.log C / α < (n : ℝ) := lt_of_lt_of_le hm hn_m
    linarith [(div_lt_iff₀ hα).mp hgt]
  have hexp : C * Real.exp (-α * (n : ℝ)) < 1 := by
    rw [← Real.exp_log hC, ← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- **Planarity sharpness refutation (`\label{prop:rd-chapman-pattern-sharpness-refutations}`(1))**:
the connected `1`-component non-planar code `nonPlanarOneCompCode` satisfies every hypothesis of
Chapman's pattern theorem except planarity (in `.gen`), and the pattern-theorem conclusion is
unconditionally false for it in both `.gen` and `.red`. -/
theorem not_chapman_pattern_bound_of_not_isPlanar (mode : DiagramMode) (rP : Fin 8) :
    ¬ ∃ c C α : ℝ, 0 < c ∧ 0 < C ∧ 0 < α ∧
      ∀ n : ℕ, mode.threshold ≤ n →
        (Nat.card { D : ChapmanDiagram mode n //
            (D.occurrenceCount nonPlanarOneCompCode rP : ℝ) < c * (n : ℝ) } : ℝ) ≤
          C * Real.exp (-α * (n : ℝ)) * (Nat.card (ChapmanDiagram mode n) : ℝ) :=
  not_chapman_pattern_bound_of_forall_zero mode nonPlanarOneCompCode rP fun _ _ D ↦
    D.occurrenceCount_eq_zero_of_not_isPlanar mode
      nonPlanarOneCompCode_isConnected nonPlanarOneCompCode_not_isPlanar

/-- **`1`-component sharpness refutation
(`\label{prop:rd-chapman-pattern-sharpness-refutations}`(2))**: the `2`-component Hopf link code
`hopfLinkCode` violates `componentCount = 1`, and the pattern-theorem conclusion is unconditionally
false for it in both `.gen` and `.red`. -/
theorem not_chapman_pattern_bound_of_componentCount_ne_one (mode : DiagramMode) (rP : Fin 8) :
    ¬ ∃ c C α : ℝ, 0 < c ∧ 0 < C ∧ 0 < α ∧
      ∀ n : ℕ, mode.threshold ≤ n →
        (Nat.card { D : ChapmanDiagram mode n //
            (D.occurrenceCount hopfLinkCode rP : ℝ) < c * (n : ℝ) } : ℝ) ≤
          C * Real.exp (-α * (n : ℝ)) * (Nat.card (ChapmanDiagram mode n) : ℝ) :=
  not_chapman_pattern_bound_of_forall_zero mode hopfLinkCode rP fun _ _ D ↦
    D.occurrenceCount_eq_zero_of_componentCount_ne_one mode
      hopfLinkCode_crossinglessComponentCount
      (by rw [hopfLinkCode_componentCount]; decide)

/-- **Reducedness sharpness refutation
(`\label{prop:rd-chapman-pattern-sharpness-refutations}`(3))**: the `1`-crossing curl
`figureEightLoopCode` is planar with `componentCount = 1` but not reduced, and the pattern-theorem
conclusion in `.red` is unconditionally false for it. -/
theorem not_chapman_pattern_bound_of_not_isReduced (rP : Fin 4) :
    ¬ ∃ c C α : ℝ, 0 < c ∧ 0 < C ∧ 0 < α ∧
      ∀ n : ℕ, DiagramMode.red.threshold ≤ n →
        (Nat.card { D : ChapmanDiagram .red n //
            (D.occurrenceCount figureEightLoopCode rP : ℝ) < c * (n : ℝ) } : ℝ) ≤
          C * Real.exp (-α * (n : ℝ)) * (Nat.card (ChapmanDiagram .red n) : ℝ) :=
  not_chapman_pattern_bound_of_forall_zero .red figureEightLoopCode rP fun _ _ D ↦
    D.occurrenceCount_eq_zero_of_not_isReduced
      figureEightLoopCode_isConnected figureEightLoopCode_not_isReduced

end StandardLeanAxiomsSharpnessRefutations

end TauCeti.PDCode
