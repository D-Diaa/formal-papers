module

public import PaperLib.Computability.ProofComplexity.InstantiationResolution.Restrictions
public import PaperLib.Computability.ProofComplexity.InstantiationResolution.Systems
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Size Bound and Naturalness of `IRM`

This module derives the polynomial bit-length bound `exists_restrict_irmDeriv_poly` for existential
restrictions of `IRM` refutations and deduces that `IRM` is a natural QBF proof system
(`isNatural_irm`), all under standard Lean axioms.

## Main results

* `PaperLib.PrenexQBF.exists_restrict_irmDeriv_poly`: polynomial bit-length bound for
  existential restriction of `IRM` refutations.
* `PaperLib.PrenexQBF.isNatural_irm`: `IRM` is natural (closed under existential
  restrictions).

## References

* O. Beyersdorff, L. Chew, and M. Janota, "New resolution-based QBF calculi and their proof
  complexity", *ACM Transactions on Computation Theory* 11(4):26:1–26:42, 2019,
  doi:10.1145/3352155.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

private theorem length_le_encList {α : Type*} (enc : α ↪ List Bool) :
    ∀ l : List α, l.length ≤ (encList enc l).length
  | [] => by simp
  | a :: t => by
    have ih := length_le_encList enc t
    simp only [List.length_cons, encList_cons, List.length_append, length_frame]
    omega

private theorem length_mem_le_encList {α : Type*} (enc : α ↪ List Bool) :
    ∀ {l : List α} {a : α}, a ∈ l → (enc a).length ≤ (encList enc l).length
  | [], _, h => by simp at h
  | x :: t, a, h => by
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.1 h with rfl | ht
    · omega
    · have ih := length_mem_le_encList enc ht; omega

private theorem length_flatMap_le_encList {α β : Type*} (enc : α ↪ List Bool) (f : α → List β)
    (hf : ∀ a, (f a).length ≤ (enc a).length) :
    ∀ l : List α, (l.flatMap f).length ≤ (encList enc l).length
  | [] => by simp
  | a :: t => by
    have ih := length_flatMap_le_encList enc f hf t
    have ha := hf a
    simp only [List.flatMap_cons, List.length_append, encList_cons, length_frame]
    omega

/-- Polynomial bit-length bound for existential restriction of `IRM` refutations. -/
theorem exists_restrict_irmDeriv_poly :
    ∃ q : Polynomial ℕ, ∀ Φ ∈ FalsePCNF, ∀ ls : List (IRMClause × IRMStep), ∀ ρ : ℕ → Option Bool,
      Φ.IsExistRestriction ρ → checkIRMDerivB Φ ls = true →
      ∃ ls' : List (IRMClause × IRMStep), checkIRMDerivB (Φ.restrict ρ) ls' = true ∧
        (encList encIRMEntry ls').length ≤ q.eval (encList encIRMEntry ls).length := by
  refine ⟨.C 2048 * .X ^ 5 + .C 2048 * .X ^ 4 + .C 2048 * .X ^ 3 +
      .C 2048 * .X ^ 2 + .C 2048 * .X + 128, fun Φ hΦ ls ρ hρ hls ↦ ?_⟩
  rw [checkIRMDerivB_eq_true_iff] at hls
  obtain ⟨hwf, hne, hderiv, hlast⟩ := hls
  set L := (encList encIRMEntry ls).length
  obtain ⟨out, mapIdx, hout, houtLen, houtMeta, hspec⟩ := restrict_irmDeriv hwf hρ hderiv
  have hlastIdx : ls.length - 1 < ls.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  have hlastNil : (ls[ls.length - 1]).1 = [] := by
    rw [← List.getD_eq_getElem _ _ hlastIdx]; exact hlast
  rcases hspec (ls.length - 1) hlastIdx with ⟨p, hp, _⟩ | ⟨idx, _, hidx, _, hcov, _⟩
  · rw [hlastNil] at hp; simp at hp
  · have hDnil : (out[idx]).1 = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun q hq ↦ by
        obtain ⟨p, hp, _⟩ := hcov q hq; rw [hlastNil] at hp; simp at hp
    let ls' := out ++ [([], .inst idx [])]
    have hstepLast : checkIRMStepB (Φ.restrict ρ) ls' out.length ([], .inst idx []) = true := by
      rw [checkIRMStepB_inst]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [List.getD_eq_getElem _ _ (by simp [ls']; omega), List.getElem_append_left hidx, hDnil]
      exact ⟨irmClauseWfB_nil _, ⟨hidx, irmTauWfB_nil _⟩, rfl⟩
    have hls'Ok : checkIRMDerivB (Φ.restrict ρ) ls' = true :=
      checkIRMDerivB_eq_true_iff.2 ⟨hwf.restrict ρ, by simp [ls'], hout.append_step hstepLast,
        by simp [ls']⟩
    refine ⟨ls', hls'Ok, ?_⟩
    -- Compute polynomial bit-length bound for `ls'` in terms of `L`
    have hlsLen : ls.length ≤ L := length_le_encList encIRMEntry ls
    have hls'Len : ls'.length ≤ 2 * L ^ 2 + 2 * L + 1 := by
      simp only [ls', List.length_append, List.length_singleton]
      nlinarith
    have hnatE : ∀ e₀ ∈ ls, ∀ p₀ ∈ e₀.1, (encNat p₀.1.1).length ≤ L := fun e₀ he₀ p₀ hp₀ ↦ by
      have h1 := length_mem_le_encList encIRMEntry he₀
      have h2 := length_mem_le_encIRMClause hp₀
      have h3 := length_encIRMEntry e₀
      have h4 : (encIRMLit p₀).length = 2 * (2 * (encNat p₀.1.1).length + 1 + 1) + 1 +
          (encAnn p₀.2).length := by
        rw [length_encIRMLit, length_encPair]; simp only [encBool_apply, List.length_singleton]
      omega
    have hnatU : ∀ e₀ ∈ ls, ∀ u,
        ((∃ p₀ ∈ e₀.1, ∃ v₀, (u, v₀) ∈ p₀.2) ∨
          (∃ i₀ τ₀, e₀.2 = .inst i₀ τ₀ ∧ ∃ b₀, (u, b₀) ∈ τ₀)) →
        (encNat u).length ≤ L := by
      intro e₀ he₀ u hu
      have h1 := length_mem_le_encList encIRMEntry he₀
      have h3 := length_encIRMEntry e₀
      rcases hu with ⟨p₀, hp₀, v₀, hv₀⟩ | ⟨i₀, τ₀, hst, b₀, hb₀⟩
      · have h2 := length_mem_le_encIRMClause hp₀
        have h4 := length_mem_le_encAnn hv₀
        have h5 := length_encIRMLit p₀
        have h6 : (encPair encNat encAnnVal (u, v₀)).length =
            2 * (encNat u).length + 1 + (encAnnVal v₀).length :=
          length_encPair (u, v₀)
        omega
      · have h2 := length_mem_le_encList (encPair encNat encBool) hb₀
        have h4 : (encIRMStep e₀.2).length =
            2 * (encNat i₀).length + (encList (encPair encNat encBool) τ₀).length + 3 := by
          rw [hst]; exact length_encIRMStep_inst i₀ τ₀
        have h5 : (encPair encNat encBool (u, b₀)).length = 2 * (encNat u).length + 1 + 1 := by
          simp only [length_encPair, encBool_apply, List.length_singleton]
        omega
    -- Total number of distinct `Ukeys` in `ls` is at most `L`
    let uPool : List ℕ :=
      ls.flatMap fun e₀ ↦
        (e₀.1.flatMap fun p₀ ↦ p₀.2.map Prod.fst) ++
        match e₀.2 with
        | .inst _ τ₀ => τ₀.map Prod.fst
        | _ => []
    have huPoolLen : uPool.length ≤ L :=
      length_flatMap_le_encList encIRMEntry _ (fun e₀ ↦ by
        have h1 : (e₀.1.flatMap fun p₀ ↦ p₀.2.map Prod.fst).length ≤ (encIRMClause e₀.1).length :=
          length_flatMap_le_encList encIRMLit _ (fun p₀ ↦ by
            have ha := length_le_encAnn p₀.2
            have hl := length_encIRMLit p₀
            rw [List.length_map]; omega) e₀.1
        have h2 : (match e₀.2 with | .inst _ τ₀ => τ₀.map Prod.fst | _ => []).length ≤
            (encIRMStep e₀.2).length := by
          cases hst : e₀.2 with
          | inst i₀ τ₀ =>
            rw [List.length_map, length_encIRMStep_inst]
            have := length_le_encList (encPair encNat encBool) τ₀; omega
          | axiomIdx _ | merge _ _ _ | res _ _ _ _ => simp
        have h3 := length_encIRMEntry e₀
        rw [List.length_append]; omega) ls
    have hsubU : ∀ (l : List ℕ), l.Nodup → (∀ u ∈ l, ∃ e₀ ∈ ls,
        (∃ p₀ ∈ e₀.1, ∃ v₀, (u, v₀) ∈ p₀.2) ∨
        (∃ i₀ τ₀, e₀.2 = .inst i₀ τ₀ ∧ ∃ b₀, (u, b₀) ∈ τ₀)) → l.length ≤ L := by
      intro l hnd hl
      have hsub : l.toFinset ⊆ uPool.toFinset := by
        intro u hu
        obtain ⟨e₀, he₀, hu₀⟩ := hl u (List.mem_toFinset.1 hu)
        refine List.mem_toFinset.2 (List.mem_flatMap.2 ⟨e₀, he₀, List.mem_append.2 ?_⟩)
        rcases hu₀ with ⟨p₀, hp₀, v₀, hv₀⟩ | ⟨i₀, τ₀, hst, b₀, hb₀⟩
        · exact Or.inl (List.mem_flatMap.2 ⟨p₀, hp₀, List.mem_map.2 ⟨(u, v₀), hv₀, rfl⟩⟩)
        · rw [hst]; exact Or.inr (List.mem_map.2 ⟨(u, b₀), hb₀, rfl⟩)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd] at hcard
      exact (hcard.trans (List.toFinset_card_le _)).trans huPoolLen
    have hidxBound : out.length ≤ 2 * L ^ 2 + 2 * L := by nlinarith
    have hentry : ∀ e ∈ ls', (encIRMEntry e).length ≤
        32 * L ^ 3 + 128 * L ^ 2 + 128 * L + 32 := by
      intro e he
      have hderiv' := (checkIRMDerivB_eq_true_iff.1 hls'Ok).2.2.1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hwfE := hderiv'.clauseWfB hj
      rcases List.mem_append.1 (List.getElem_mem hj) with heOut | heLast
      · obtain ⟨hClen, hCmeta, hSmeta⟩ := houtMeta _ heOut
        have hCenc : (encIRMClause (ls'[j]).1).length ≤
            2 * L * (2 * (2 * (2 * L + 2) + L * (2 * (2 * L + 3) + 1) + 1) + 1) := by
          have h1 := length_encList_le encIRMLit (ls'[j]).1
            (b := 2 * (2 * L + 2) + L * (2 * (2 * L + 3) + 1) + 1) fun q hq ↦ by
              obtain ⟨⟨e₀, he₀, p₀, hp₀, hql⟩, hqU⟩ := hCmeta q hq
              have hqwf := (annWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
                (List.all_eq_true.1 hwfE q hq)).2).2
              have hqAnnLen : q.2.length ≤ L := by
                have := hsubU (q.2.map Prod.fst) hqwf fun u hu ↦ by
                  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hu; exact hqU r hr
                simpa using this
              have hqAnnEnc : (encAnn q.2).length ≤ L * (2 * (2 * L + 3) + 1) := by
                refine (length_encList_le (encPair encNat encAnnVal) q.2 (b := 2 * L + 3)
                  fun r hr ↦ ?_).trans (Nat.mul_le_mul_right _ hqAnnLen)
                have hn := hnatU _ (hqU r hr).choose_spec.1 r.1 (hqU r hr).choose_spec.2
                have hv := length_encAnnVal_le r.2
                rw [length_encPair]; omega
              have hqLitEnc : (encPair encNat encBool q.1).length ≤ 2 * L + 2 := by
                have hn := hnatE e₀ he₀ p₀ hp₀
                rw [hql, length_encPair]; simp only [encBool_apply, List.length_singleton]; omega
              have hqTot := length_encIRMLit q
              nlinarith
          have h2 := Nat.mul_le_mul_right (2 * (2 * (2 * L + 2) + L * (2 * (2 * L + 3) + 1) + 1) +
            1) hClen
          exact h1.trans h2
        have hSenc : (encIRMStep (ls'[j]).2).length ≤ 20 * L ^ 2 + 24 * L + 16 := by
          cases hs : (ls'[j]).2 with
          | axiomIdx a =>
            rw [hs] at hSmeta
            obtain ⟨e₀, he₀, a₀, ha₀, hale⟩ := hSmeta
            have h1 := length_mem_le_encList encIRMEntry he₀
            have h2 := length_encIRMEntry e₀
            rw [length_encIRMStep_axiomIdx]
            have h3 : (encIRMStep e₀.2).length = (encNat a₀).length + 1 := by
              rw [ha₀]; exact length_encIRMStep_axiomIdx a₀
            have h4 : (encNat a).length ≤ (encNat a₀).length := by
              simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hale
            omega
          | inst i τ =>
            rw [hs] at hSmeta
            obtain ⟨hi, hndτ, hτU⟩ := hSmeta
            have hτLen : τ.length ≤ L := by
              have := hsubU (τ.map Prod.fst) hndτ fun u hu ↦ by
                obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hu; exact hτU r hr
              simpa using this
            have hτEnc : (encList (encPair encNat encBool) τ).length ≤
              L * (2 * (2 * L + 2) + 1) := by
              refine (length_encList_le (encPair encNat encBool) τ (b :=
                2 * L + 2) fun r hr ↦ ?_).trans
                (Nat.mul_le_mul_right _ hτLen)
              have hn := hnatU _ (hτU r hr).choose_spec.1 r.1 (hτU r hr).choose_spec.2
              rw [length_encPair]; simp only [encBool_apply, List.length_singleton]; omega
            have hiEnc : (encNat i).length ≤ 2 * L ^ 2 + 2 * L :=
              (length_encNat_le i).trans (by omega)
            rw [length_encIRMStep_inst]; nlinarith
          | merge i j₁ j₂ =>
            rw [hs] at hSmeta
            obtain ⟨hi, hj1, hj2⟩ := hSmeta
            have hiEnc := (length_encNat_le i).trans (by omega : i ≤ 2 * L ^ 2 + 2 * L)
            have hj1Enc := (length_encNat_le j₁).trans (by omega : j₁ ≤ 2 * L)
            have hj2Enc := (length_encNat_le j₂).trans (by omega : j₂ ≤ 2 * L)
            rw [length_encIRMStep_merge]; nlinarith
          | res i₁ i₂ j₁ j₂ =>
            rw [hs] at hSmeta
            obtain ⟨h1, h2, hj1, hj2⟩ := hSmeta
            have hi1Enc := (length_encNat_le i₁).trans (by omega : i₁ ≤ 2 * L ^ 2 + 2 * L)
            have hi2Enc := (length_encNat_le i₂).trans (by omega : i₂ ≤ 2 * L ^ 2 + 2 * L)
            have hj1Enc := (length_encNat_le j₁).trans (by omega : j₁ ≤ 2 * L)
            have hj2Enc := (length_encNat_le j₂).trans (by omega : j₂ ≤ 2 * L)
            rw [length_encIRMStep_res]; nlinarith
        have hE := length_encIRMEntry ls'[j]
        have hCexp : 2 * L * (2 * (2 * (2 * L + 2) + L * (2 * (2 * L + 3) + 1) + 1) + 1) =
            16 * L ^ 3 + 44 * L ^ 2 + 22 * L := by ring
        linarith
      · simp only [List.mem_singleton] at heLast
        have heq : ls'[j] = ([], .inst idx []) := heLast
        rw [heq]
        have hiEnc := (length_encNat_le idx).trans (by omega : idx ≤ 2 * L ^ 2 + 2 * L)
        rw [length_encIRMEntry, length_encIRMClause_nil, length_encIRMStep_inst]
        simp only [encList_nil, List.length_nil]
        nlinarith
    have htot := (length_encList_le encIRMEntry ls' hentry).trans (Nat.mul_le_mul_right _ hls'Len)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    have hpoly : (2 * L ^ 2 + 2 * L + 1) * (2 * (32 * L ^ 3 + 128 * L ^ 2 + 128 * L + 32) + 1) =
        128 * L ^ 5 + 640 * L ^ 4 + 1088 * L ^ 3 + 898 * L ^ 2 + 386 * L + 65 := by ring
    have h0 : 0 ≤ L ^ 5 ∧ 0 ≤ L ^ 4 ∧ 0 ≤ L ^ 3 ∧ 0 ≤ L ^ 2 :=
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    linarith


/-- `IRM` is natural (closed under existential restrictions). -/
theorem isNatural_irm : IsNatural irm :=
  closedUnderRestrictions_ofCertChecker (Decoder.list irmEntryDecoder) _ _ _ _
    exists_restrict_irmDeriv_poly

end PrenexQBF
end PaperLib
