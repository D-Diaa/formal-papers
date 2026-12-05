module

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.ThreePartition
public import PaperLib.Computability.Complexity.ThreePartitionReduction
public import PaperLib.Computability.Complexity.ThreePartitionSoundness

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all PaperLib.Computability.Complexity.ThreePartitionReduction
import all PaperLib.Computability.Complexity.ThreePartitionDecode

/-!
# Unconditional NP-Completeness of Restricted and 4-Restricted 3-Partition

Proves completeness and polynomial-time computability of the explicit reduction
`Computability.threeSATToRestrictedThreePartition` from canonical 3-SAT
(`Computability.threeSATLanguage` under `encodeThreeSAT`) to
`restrictedThreePartitionLanguage` (`encodeRestrictedThreePartition`), combines with
`Computability.threeSATToRestrictedThreePartition_sound` from
`PaperLib.Computability.Complexity.ThreePartitionSoundness`, and deduces unconditional
$\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness for both
`restrictedThreePartitionLanguage` and `fourRestrictedThreePartitionLanguage` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Computability.threeSATToRestrictedThreePartition_complete`,
  `Computability.threeSATToRestrictedThreePartition_mem_iff`: completeness and exact correctness of
  the 3-SAT to `Restricted-3-Partition` reduction.
- `Computability.computableInPolyTime_threeSATToRestrictedThreePartition`: deterministic
  polynomial-time computability from `encodeThreeSAT` to `encodeRestrictedThreePartition`.
- `Computability.polyTimeManyOneReducible_threeSAT_restrictedThreePartition`,
  `Computability.polyTimeManyOneReducible_threeSAT_fourRestrictedThreePartition`: Karp
  reductions from `threeSATLanguage`.
- `Computability.restrictedThreePartitionLanguage_isNPHard`,
  `Computability.restrictedThreePartitionLanguage_isNPComplete`,
  `Computability.inP_restrictedThreePartitionLanguage_iff_eq`,
  `Computability.fourRestrictedThreePartitionLanguage_isNPHard`,
  `Computability.fourRestrictedThreePartitionLanguage_isNPComplete`,
  `Computability.inP_fourRestrictedThreePartitionLanguage_iff_eq`: unconditional $\mathrm{NP}$
  hardness, completeness, and $\mathrm{P} = \mathrm{NP}$ collapse characterizations.
-/

public section

namespace Computability

/-! ### Section 1: Completeness and Exact Equivalence -/

/-- Completeness of `threeSATToRestrictedThreePartition`: if `Φ` is satisfiable, then the reduced
list belongs to `restrictedThreePartitionLanguage`. -/
theorem threeSATToRestrictedThreePartition_complete (Φ : ThreeSATInstance)
    (h : Φ ∈ threeSATLanguage) :
    threeSATToRestrictedThreePartition Φ ∈ restrictedThreePartitionLanguage := by
  rw [mem_restrictedThreePartitionLanguage_iff]
  refine ⟨threeSATToRestrictedThreePartition_wellFormed Φ, ?_⟩
  rcases Nat.eq_zero_or_pos Φ.clauses.length with hm0 | hpos
  · have hnil : threeSATToRestrictedThreePartition Φ = [10, 12, 17] := by
      rw [threeSATToRestrictedThreePartition_eq, ite_eq_left hm0]
    rw [hnil]
    refine ⟨fun _ ↦ ({10, 12, 17} : Finset ℕ),
      fun j₁ j₂ hne ↦ absurd (Fin.ext (by
        have h1 : j₁.1 < 1 := j₁.2
        have h2 : j₂.1 < 1 := j₂.2
        omega)) hne,
      fun _ ↦ ⟨by simp, by simp [RestrictedThreePartition.targetSum_def]⟩, fun a ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ha ↦ ⟨⟨0, by decide⟩, ha⟩, fun ⟨_, ha⟩ ↦ ha⟩
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff] at h
  obtain ⟨τ, hτ⟩ := h
  let V := numVerts Φ; let m := numTriples Φ; let E := edgeCnt Φ; let nE := ringHalf Φ
  have hE_eq : E = 3 * Φ.clauses.length := rfl
  have hE_pos : 0 < E := by omega
  let chosen (t : ℕ) : Bool :=
    if t < 2 * nE then
      let q := t / 2; let v := q / E; let e := q % E
      if hv : v < Φ.numVars then decide ((t % 2 = 0) ↔ τ ⟨v, hv⟩ = true) else false
    else
      let t' := t - 2 * nE; let j := t' / 16; let r := t' % 16
      if hj : j < Φ.clauses.length then
        let c := Φ.clauses[j]'hj
        decide (r ∈ clauseCover (τ c.1.1 == c.1.2) (τ c.2.1.1 == c.2.1.2) (τ c.2.2.1 == c.2.2.2))
      else false
  have hchosen_ring : ∀ v (hv : v < Φ.numVars) e (he : e < E) (b : ℕ) (hb : b < 2),
      chosen (2 * (v * E + e) + b) = decide ((b = 0) ↔ τ ⟨v, hv⟩ = true) := by
    intro v hv e he b hb
    have hq_lt : v * E + e < nE := mul_edge_lt_ringHalf hv he
    have hdiv2 : (2 * (v * E + e) + b) / 2 = v * E + e := by omega
    have hmod2 : (2 * (v * E + e) + b) % 2 = b := by omega
    have hdm := div_mod_mul_left (a := v) he
    dsimp only [chosen]; rw [ite_eq_left (by omega : 2 * (v * E + e) + b < 2 * nE)]
    rw [hdiv2, hmod2]; dsimp only [E] at hdm ⊢
    rw [hdm.1, dite_eq_left hv]
  have hchosen_cl : ∀ j (hj : j < Φ.clauses.length) r (hr : r < 16),
      let c := Φ.clauses[j]'hj
      chosen (2 * nE + 16 * j + r) =
        decide (r ∈ clauseCover (τ c.1.1 == c.1.2) (τ c.2.1.1 == c.2.1.2) (τ c.2.2.1 == c.2.2.2))
      := by
    intro j hj r hr c
    have hge : ¬(2 * nE + 16 * j + r < 2 * nE) := by omega
    have hdm := div_mod_mul_left (a := j) hr
    rw [Nat.mul_comm j 16] at hdm
    dsimp only [chosen]; rw [ite_eq_right hge]
    rw [show 2 * nE + 16 * j + r - 2 * nE = 16 * j + r by omega,
      show (16 * j + r) / 16 = j from hdm.1, show (16 * j + r) % 16 = r from hdm.2,
      dite_eq_left hj]
  have hvert_one : ∀ u < V, ((vertInc Φ u).filter fun t ↦ chosen t).length = 1 := by
    intro u hu
    by_cases h1 : u < nE
    · rw [vertInc_r0 h1]
      have hv : u / E < Φ.numVars :=
        Nat.div_lt_of_lt_mul (by
          dsimp [nE] at h1; rw [ringHalf_def] at h1; rw [Nat.mul_comm]; exact h1)
      have he : u % E < E := Nat.mod_lt u hE_pos
      have hpe : (if u % E = 0 then E - 1 else u % E - 1) < E := by split_ifs <;> omega
      have hdm := Nat.div_add_mod u E; rw [Nat.mul_comm] at hdm
      have hc0 : chosen (2 * u) = decide (τ ⟨u / E, hv⟩ = true) := by
        have := hchosen_ring (u / E) hv (u % E) he 0 (by omega); simpa [hdm] using this
      have hc1 : chosen (2 * (u / E * E + (if u % E = 0 then E - 1 else u % E - 1)) + 1) =
          decide (¬(τ ⟨u / E, hv⟩ = true)) := by
        simpa using hchosen_ring (u / E) hv _ hpe 1 (by omega)
      simp only [List.filter_cons, List.filter_nil]
      dsimp only [E] at hc0 hc1
      rw [hc0, hc1]; cases τ ⟨u / E, hv⟩ <;> simp
    · by_cases h2 : u < 2 * nE
      · rw [vertInc_r1 (by omega) h2]
        have hu' : u - nE < nE := by omega
        have hv : (u - nE) / E < Φ.numVars :=
          Nat.div_lt_of_lt_mul (by
            dsimp [nE] at hu'; rw [ringHalf_def] at hu'; rw [Nat.mul_comm]; exact hu')
        have he : (u - nE) % E < E := Nat.mod_lt _ hE_pos
        have hdm := Nat.div_add_mod (u - nE) E; rw [Nat.mul_comm] at hdm
        have hc0 : chosen (2 * (u - nE)) = decide (τ ⟨(u - nE) / E, hv⟩ = true) := by
          have := hchosen_ring _ hv _ he 0 (by omega); simpa [hdm] using this
        have hc1 : chosen (2 * (u - nE) + 1) = decide (¬(τ ⟨(u - nE) / E, hv⟩ = true)) := by
          have := hchosen_ring _ hv _ he 1 (by omega); simpa [hdm] using this
        simp only [List.filter_cons, List.filter_nil]
        dsimp only [nE] at hc0 hc1
        rw [hc0, hc1]; cases τ ⟨(u - nE) / E, hv⟩ <;> simp
      · by_cases h3 : u < 3 * nE
        · by_cases hne : (u - 2 * nE) / E ≠ slotVar Φ ((u - 2 * nE) % E)
          · rw [vertInc_r2_neq (by omega) h3 hne]
            have hu' : u - 2 * nE < nE := by omega
            have hv : (u - 2 * nE) / E < Φ.numVars :=
              Nat.div_lt_of_lt_mul (by
                dsimp only [E, nE] at hu' ⊢; rw [ringHalf_def, edgeCnt_def] at *; linarith)
            have he : (u - 2 * nE) % E < E := Nat.mod_lt _ hE_pos
            have hu_eq : u - 2 * nE = (u - 2 * nE) / E * E + (u - 2 * nE) % E := by
              have h := Nat.div_add_mod (u - 2 * nE) E; rw [Nat.mul_comm] at h; exact h.symm
            have hc0 : chosen (2 * (u - 2 * nE)) = decide (τ ⟨(u - 2 * nE) / E, hv⟩ = true) := by
              have := hchosen_ring _ hv _ he 0 (by omega); rw [← hu_eq] at this; simpa using this
            have hc1 : chosen (2 * (u - 2 * nE) + 1) =
                decide (¬(τ ⟨(u - 2 * nE) / E, hv⟩ = true)) := by
              have := hchosen_ring _ hv _ he 1 (by omega); rw [← hu_eq] at this; simpa using this
            simp only [List.filter_cons, List.filter_nil]
            dsimp only [nE] at hc0 hc1
            rw [hc0, hc1]; cases τ ⟨(u - 2 * nE) / E, hv⟩ <;> simp
          · rw [not_ne_iff] at hne; rw [vertInc_r2_eq (by omega) h3 hne]
            let u' := u - 2 * nE; let e := u' % E; let j := e / 3; let s := e % 3
            have hu' : u' < nE := by omega
            have he : e < E := Nat.mod_lt u' hE_pos
            have hj : j < Φ.clauses.length := by dsimp [j, E] at *; omega
            have hv : u' / E < Φ.numVars :=
              Nat.div_lt_of_lt_mul (by
                dsimp only [u', E, nE] at hu' ⊢; rw [ringHalf_def, edgeCnt_def] at *; linarith)
            have hu_eq : u' = u' / E * E + e := by
              have h := Nat.div_add_mod u' E; rw [Nat.mul_comm] at h; exact h.symm
            have hsat_j :=
              ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[j]'hj) (List.getElem_mem hj))
            have hb_or : ((τ (Φ.clauses[j]'hj).1.1 == (Φ.clauses[j]'hj).1.2) ||
                (τ (Φ.clauses[j]'hj).2.1.1 == (Φ.clauses[j]'hj).2.1.2) ||
                (τ (Φ.clauses[j]'hj).2.2.1 == (Φ.clauses[j]'hj).2.2.2)) = true := by
              simp only [Bool.or_eq_true, beq_iff_eq]; tauto
            have hcg := clause_gadget_complete _ _ _ hb_or
            have hre : chosen (2 * u' + (if slotPol Φ e then 0 else 1)) =
                (τ ⟨u' / E, hv⟩ == slotPol Φ e) := by
              have h0 := hchosen_ring (u' / E) hv e he (if slotPol Φ e then 0 else 1)
                (by split_ifs <;> omega)
              rw [← hu_eq] at h0
              change _ = Bool.beq (τ ⟨u' / E, hv⟩) (slotPol Φ e)
              cases hsp : slotPol Φ e <;> simp only [hsp, ↓reduceIte, Bool.false_eq_true] at h0 ⊢
              · rw [h0]; cases τ ⟨u' / E, hv⟩ <;> decide
              · rw [h0]; cases τ ⟨u' / E, hv⟩ <;> decide
            have hcl_flt : (((clauseIncLocal (2 * s)).map
                fun r ↦ 2 * nE + 16 * j + r).filter fun t ↦ chosen t).length =
                ((clauseIncLocal (2 * s)).filter fun r ↦
                  decide (r ∈ clauseCover (τ (Φ.clauses[j]'hj).1.1 == (Φ.clauses[j]'hj).1.2)
                    (τ (Φ.clauses[j]'hj).2.1.1 == (Φ.clauses[j]'hj).2.1.2)
                    (τ (Φ.clauses[j]'hj).2.2.1 == (Φ.clauses[j]'hj).2.2.2))).length := by
              rw [List.filter_map, List.length_map]; congr 1
              refine List.filter_congr fun r hr ↦ ?_
              have hr16 := (clauseIncLocal_props ⟨2 * s, by omega⟩).2.1 r hr
              simp [hchosen_cl j hj r hr16]
            rw [List.filter_cons]
            dsimp only [u', e, j, s, nE, E] at hre hcl_flt
            rw [hre]
            have hs_cases : (u - 2 * ringHalf Φ) % edgeCnt Φ % 3 = 0 ∨
                (u - 2 * ringHalf Φ) % edgeCnt Φ % 3 = 1 ∨
                (u - 2 * ringHalf Φ) % edgeCnt Φ % 3 = 2 := by omega
            rcases hs_cases with hs0 | hs1 | hs2
            · have hvar_eq : (⟨u' / E, hv⟩ : Fin Φ.numVars) = (Φ.clauses[j]'hj).1.1 := by
                ext; dsimp only [u', E, nE] at hne ⊢; rw [hne, slotVar_def, hs0]
                exact clauseLit1Var_of_lt hj
              have hpol_eq : slotPol Φ ((u - 2 * ringHalf Φ) % edgeCnt Φ) =
                  (Φ.clauses[j]'hj).1.2 := by
                rw [slotPol_def, hs0]; exact clauseLit1Pol_of_lt hj
              rw [hvar_eq, hpol_eq]; rw [hs0] at hcl_flt; rw [hs0]
              have hcg1 := hcg.2.1; dsimp only [u', e, j, nE, E] at hcg1
              cases hbeq : (τ (Φ.clauses[(u - 2 * ringHalf Φ) % edgeCnt Φ / 3]'hj).1.1 ==
                  (Φ.clauses[(u - 2 * ringHalf Φ) % edgeCnt Φ / 3]'hj).1.2)
              · simp only [hbeq, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hcg1 ⊢
                rw [hcl_flt, hbeq, show 2 * 0 = 0 by rfl, hcg1]
              · simp only [hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons] at hcg1 ⊢
                rw [hcl_flt, hbeq, show 2 * 0 = 0 by rfl, hcg1]
            · have hvar_eq : (⟨u' / E, hv⟩ : Fin Φ.numVars) = (Φ.clauses[j]'hj).2.1.1 := by
                ext; dsimp only [u', E, nE] at hne ⊢; rw [hne, slotVar_def, hs1]
                exact clauseLit2Var_of_lt hj
              have hpol_eq : slotPol Φ ((u - 2 * ringHalf Φ) % edgeCnt Φ) =
                  (Φ.clauses[j]'hj).2.1.2 := by
                rw [slotPol_def, hs1]; exact clauseLit2Pol_of_lt hj
              rw [hvar_eq, hpol_eq]; rw [hs1] at hcl_flt; rw [hs1]
              have hcg2 := hcg.2.2.2.1; dsimp only [u', e, j, nE, E] at hcg2
              cases hbeq : (τ (Φ.clauses[(u - 2 * ringHalf Φ) % edgeCnt Φ / 3]'hj).2.1.1 ==
                  (Φ.clauses[(u - 2 * ringHalf Φ) % edgeCnt Φ / 3]'hj).2.1.2)
              · simp only [hbeq, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hcg2 ⊢
                rw [hcl_flt, hbeq, show 2 * 1 = 2 by rfl, hcg2]
              · simp only [hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons] at hcg2 ⊢
                rw [hcl_flt, hbeq, show 2 * 1 = 2 by rfl, hcg2]
            · have hvar_eq : (⟨u' / E, hv⟩ : Fin Φ.numVars) = (Φ.clauses[j]'hj).2.2.1 := by
                ext; dsimp only [u', E, nE] at hne ⊢; rw [hne, slotVar_def, hs2]
                exact clauseLit3Var_of_lt hj
              have hpol_eq : slotPol Φ ((u - 2 * ringHalf Φ) % edgeCnt Φ) =
                  (Φ.clauses[j]'hj).2.2.2 := by
                rw [slotPol_def, hs2]; exact clauseLit3Pol_of_lt hj
              rw [hvar_eq, hpol_eq]; rw [hs2] at hcl_flt; rw [hs2]
              have hcg3 := hcg.2.2.2.2.2.1; dsimp only [u', e, j, nE, E] at hcg3
              cases hbeq : (τ (Φ.clauses[(u - 2 * ringHalf Φ) % edgeCnt Φ / 3]'hj).2.2.1 ==
                  (Φ.clauses[(u - 2 * ringHalf Φ) % edgeCnt Φ / 3]'hj).2.2.2)
              · simp only [hbeq, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hcg3 ⊢
                rw [hcl_flt, hbeq, show 2 * 2 = 4 by rfl, hcg3]
              · simp only [hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons] at hcg3 ⊢
                rw [hcl_flt, hbeq, show 2 * 2 = 4 by rfl, hcg3]
        · by_cases h4 : u < 3 * nE + E
          · rw [vertInc_r3 (by omega) h4]
            let e := u - 3 * nE; let j := e / 3; let s := e % 3
            have he : e < E := by omega
            have hj : j < Φ.clauses.length := by dsimp [j, E] at *; omega
            have hsat_j :=
              ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[j]'hj) (List.getElem_mem hj))
            have hb_or : ((τ (Φ.clauses[j]'hj).1.1 == (Φ.clauses[j]'hj).1.2) ||
                (τ (Φ.clauses[j]'hj).2.1.1 == (Φ.clauses[j]'hj).2.1.2) ||
                (τ (Φ.clauses[j]'hj).2.2.1 == (Φ.clauses[j]'hj).2.2.2)) = true := by
              simp only [Bool.or_eq_true, beq_iff_eq]; tauto
            have hcg := clause_gadget_complete _ _ _ hb_or
            have hre : chosen (2 * (slotVar Φ e * E + e) + (if slotPol Φ e then 1 else 0)) =
                Bool.not (τ ⟨slotVar Φ e, slotVar_lt he⟩ == slotPol Φ e) := by
              have h0 := hchosen_ring (slotVar Φ e) (slotVar_lt he) e he
                (if slotPol Φ e then 1 else 0) (by split_ifs <;> omega)
              cases hsp : slotPol Φ e <;> simp only [hsp, ↓reduceIte, Bool.false_eq_true] at h0 ⊢
              · rw [h0]; cases τ ⟨slotVar Φ e, slotVar_lt he⟩ <;> decide
              · rw [h0]; cases τ ⟨slotVar Φ e, slotVar_lt he⟩ <;> decide
            have hcl_flt : (((clauseIncLocal (2 * s + 1)).map
                fun r ↦ 2 * nE + 16 * j + r).filter fun t ↦ chosen t).length =
                ((clauseIncLocal (2 * s + 1)).filter fun r ↦
                  decide (r ∈ clauseCover (τ (Φ.clauses[j]'hj).1.1 == (Φ.clauses[j]'hj).1.2)
                    (τ (Φ.clauses[j]'hj).2.1.1 == (Φ.clauses[j]'hj).2.1.2)
                    (τ (Φ.clauses[j]'hj).2.2.1 == (Φ.clauses[j]'hj).2.2.2))).length := by
              rw [List.filter_map, List.length_map]; congr 1
              refine List.filter_congr fun r hr ↦ ?_
              have hr16 := (clauseIncLocal_props ⟨2 * s + 1, by omega⟩).2.1 r hr
              simp [hchosen_cl j hj r hr16]
            rw [List.filter_cons]
            dsimp only [e, j, s, nE, E] at hre hcl_flt
            rw [hre]
            have hs_cases : (u - 3 * ringHalf Φ) % 3 = 0 ∨
                (u - 3 * ringHalf Φ) % 3 = 1 ∨ (u - 3 * ringHalf Φ) % 3 = 2 := by omega
            rcases hs_cases with hs0 | hs1 | hs2
            · have hvar_eq : (⟨slotVar Φ (u - 3 * ringHalf Φ), slotVar_lt he⟩ : Fin Φ.numVars) =
                  (Φ.clauses[j]'hj).1.1 := by
                ext; dsimp only; rw [slotVar_def, hs0]; exact clauseLit1Var_of_lt hj
              have hpol_eq : slotPol Φ (u - 3 * ringHalf Φ) = (Φ.clauses[j]'hj).1.2 := by
                rw [slotPol_def, hs0]; exact clauseLit1Pol_of_lt hj
              rw [hvar_eq, hpol_eq]; rw [hs0] at hcl_flt; rw [hs0]
              have hcg1 := hcg.2.2.1; dsimp only [e, j, nE] at hcg1
              cases hbeq : (τ (Φ.clauses[(u - 3 * ringHalf Φ) / 3]'hj).1.1 ==
                  (Φ.clauses[(u - 3 * ringHalf Φ) / 3]'hj).1.2)
              · simp only [hbeq, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons] at hcg1 ⊢
                rw [hcl_flt, hbeq, show 2 * 0 + 1 = 1 by rfl, hcg1]
              · simp only [hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcg1 ⊢
                rw [hcl_flt, hbeq, show 2 * 0 + 1 = 1 by rfl, hcg1]
            · have hvar_eq : (⟨slotVar Φ (u - 3 * ringHalf Φ), slotVar_lt he⟩ : Fin Φ.numVars) =
                  (Φ.clauses[j]'hj).2.1.1 := by
                ext; dsimp only; rw [slotVar_def, hs1]; exact clauseLit2Var_of_lt hj
              have hpol_eq : slotPol Φ (u - 3 * ringHalf Φ) = (Φ.clauses[j]'hj).2.1.2 := by
                rw [slotPol_def, hs1]; exact clauseLit2Pol_of_lt hj
              rw [hvar_eq, hpol_eq]; rw [hs1] at hcl_flt; rw [hs1]
              have hcg2 := hcg.2.2.2.2.1; dsimp only [e, j, nE] at hcg2
              cases hbeq : (τ (Φ.clauses[(u - 3 * ringHalf Φ) / 3]'hj).2.1.1 ==
                  (Φ.clauses[(u - 3 * ringHalf Φ) / 3]'hj).2.1.2)
              · simp only [hbeq, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons] at hcg2 ⊢
                rw [hcl_flt, hbeq, show 2 * 1 + 1 = 3 by rfl, hcg2]
              · simp only [hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcg2 ⊢
                rw [hcl_flt, hbeq, show 2 * 1 + 1 = 3 by rfl, hcg2]
            · have hvar_eq : (⟨slotVar Φ (u - 3 * ringHalf Φ), slotVar_lt he⟩ : Fin Φ.numVars) =
                  (Φ.clauses[j]'hj).2.2.1 := by
                ext; dsimp only; rw [slotVar_def, hs2]; exact clauseLit3Var_of_lt hj
              have hpol_eq : slotPol Φ (u - 3 * ringHalf Φ) = (Φ.clauses[j]'hj).2.2.2 := by
                rw [slotPol_def, hs2]; exact clauseLit3Pol_of_lt hj
              rw [hvar_eq, hpol_eq]; rw [hs2] at hcl_flt; rw [hs2]
              have hcg3 := hcg.2.2.2.2.2.2; dsimp only [e, j, nE] at hcg3
              cases hbeq : (τ (Φ.clauses[(u - 3 * ringHalf Φ) / 3]'hj).2.2.1 ==
                  (Φ.clauses[(u - 3 * ringHalf Φ) / 3]'hj).2.2.2)
              · simp only [hbeq, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons] at hcg3 ⊢
                rw [hcl_flt, hbeq, show 2 * 2 + 1 = 5 by rfl, hcg3]
              · simp only [hbeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcg3 ⊢
                rw [hcl_flt, hbeq, show 2 * 2 + 1 = 5 by rfl, hcg3]
          · rw [vertInc_r4 (by omega)]
            let u' := u - (3 * nE + E); let j := u' / 15; let k0 := u' % 15
            have hj : j < Φ.clauses.length := by
              dsimp only [V] at hu; rw [numVerts_eq] at hu; dsimp [j, u', nE, E] at *; omega
            have hsat_j :=
              ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[j]'hj) (List.getElem_mem hj))
            have hb_or : ((τ (Φ.clauses[j]'hj).1.1 == (Φ.clauses[j]'hj).1.2) ||
                (τ (Φ.clauses[j]'hj).2.1.1 == (Φ.clauses[j]'hj).2.1.2) ||
                (τ (Φ.clauses[j]'hj).2.2.1 == (Φ.clauses[j]'hj).2.2.2)) = true := by
              simp only [Bool.or_eq_true, beq_iff_eq]; tauto
            have hcg := (clause_gadget_complete _ _ _ hb_or).1 ⟨6 + k0, by dsimp [k0]; omega⟩
              (by dsimp only; omega)
            rw [List.filter_map, List.length_map]; convert hcg using 2
            refine List.filter_congr fun r hr ↦ ?_
            have hr16 := (clauseIncLocal_props ⟨6 + k0, by dsimp [k0]; omega⟩).2.1 r hr
            dsimp only [Function.comp_def]
            rw [hchosen_cl j hj r hr16]
  let vertBuckets (u : ℕ) : List (Finset ℕ) :=
    let c := vcls Φ.numVars Φ.clauses.length u; let info := vertEdgeInfo Φ u
    if info.1 then
      let b0 := chosen info.2.1; let b1 := chosen info.2.2.1; let b2 := chosen info.2.2.2
      if b2 then
        [{pItem0 V m c u (if c = 0 then 2 else 0),
          qItem V m c u info.2.2.2 (if c = 0 then 2 else 4),
          lItem V m c info.2.2.2 true},
         {pItem0 V m c u (if c = 0 then 0 else 1),
          qItem V m c u info.2.1 (if c = 0 then 2 else 4),
          lItem V m c info.2.1 false},
         {pItemDiff V m c u info.2.1 info.2.2.1 (if c = 0 then 2 else 0),
          qItem V m c u info.2.1 (if c = 0 then 0 else 5),
          lItem V m c info.2.2.1 false}]
      else if b1 then
        [{pItemDiff V m c u info.2.1 info.2.2.1 (if c = 0 then 2 else 0),
          qItem V m c u info.2.1 (if c = 0 then 2 else 4),
          lItem V m c info.2.2.1 true},
         {pItem0 V m c u (if c = 0 then 2 else 0),
          qItem V m c u info.2.1 (if c = 0 then 0 else 5),
          lItem V m c info.2.1 false},
         {pItem0 V m c u (if c = 0 then 0 else 1),
          qItem V m c u info.2.2.2 (if c = 0 then 2 else 4),
          lItem V m c info.2.2.2 false}]
      else
        [{pItem0 V m c u (if c = 0 then 2 else 0),
          qItem V m c u info.2.1 (if c = 0 then 2 else 4),
          lItem V m c info.2.1 true},
         {pItemDiff V m c u info.2.1 info.2.2.1 (if c = 0 then 2 else 0),
          qItem V m c u info.2.1 (if c = 0 then 0 else 5),
          lItem V m c info.2.2.1 false},
         {pItem0 V m c u (if c = 0 then 0 else 1),
          qItem V m c u info.2.2.2 (if c = 0 then 2 else 4),
          lItem V m c info.2.2.2 false}]
    else
      let b0 := chosen info.2.1
      let p_f := if c = 0 then 0 else 3
      if b0 then
        [{pItem0 V m c u 2,
          qItem V m c u info.2.1 2,
          lItem V m c info.2.1 true},
         {pItem0 V m c u p_f,
          qItem V m c u info.2.2.1 2,
          lItem V m c info.2.2.1 false}]
      else
        [{pItem0 V m c u p_f,
          qItem V m c u info.2.1 2,
          lItem V m c info.2.1 false},
         {pItem0 V m c u 2,
          qItem V m c u info.2.2.1 2,
          lItem V m c info.2.2.1 true}]
  let allBuckets : List (Finset ℕ) :=
    ((List.range m).map fun t ↦
      {lItem V m 0 t (!chosen t), lItem V m 1 t (!chosen t), lItem V m 2 t (!chosen t)}) ++
    (List.range V).flatMap vertBuckets
  have hall_len : allBuckets.length = (threeSATToRestrictedThreePartition Φ).length / 3 := by
    rw [xs_length_eq hpos, show 12 * numTriples Φ / 3 = 4 * numTriples Φ by omega]
    have hv_len : ∀ u, (vertBuckets u).length = (vertInc Φ u).length := fun u ↦ by
      dsimp only [vertBuckets]; rw [vertInc_def]
      by_cases h1 : (vertEdgeInfo Φ u).1 = true <;>
        simp only [h1, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> rfl
    have hflat_len : ∀ n (f : ℕ → List (Finset ℕ)),
        ((List.range n).flatMap f).length = ∑ i ∈ Finset.range n, (f i).length := fun n f ↦ by
      induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]
    simp only [allBuckets, List.length_append, List.length_map, List.length_range]
    rw [hflat_len V vertBuckets]
    simp_rw [hv_len]; dsimp only [V, m]; rw [sum_vertInc_length]; ring
  have hall_props : ∀ B ∈ allBuckets,
      B ⊆ (threeSATToRestrictedThreePartition Φ).toFinset ∧
      B.card = 3 ∧ B.sum id = targetT V m := by
    intro B hB
    have hm0 : Φ.clauses.length ≠ 0 := by omega
    have hxs_mem : ∀ x, x ∈ threeSATToRestrictedThreePartition Φ ↔
        (∃ t < m, x ∈ lChunk Φ t) ∨ (∃ u < V, x ∈ vertChunk Φ u) := fun x ↦ by
      rw [threeSATToRestrictedThreePartition_eq]
      simp only [hm0, ↓reduceIte, List.mem_append, List.mem_flatMap, List.mem_range]; rfl
    have hcheck_p0_q : ∀ u < V, ∀ dtp dtq e (he : e < m) (b : Bool),
        dtp ≤ 5 → dtq ≤ 5 →
        pItem0 V m (vcls Φ.numVars Φ.clauses.length u) u dtp ∈ vertChunk Φ u →
        qItem V m (vcls Φ.numVars Φ.clauses.length u) u e dtq ∈ vertChunk Φ u →
        dtp + dtq + (if b then 2 else if vcls Φ.numVars Φ.clauses.length u = 0 then 4 else 1) = 6 →
        ({pItem0 V m (vcls Φ.numVars Φ.clauses.length u) u dtp,
          qItem V m (vcls Φ.numVars Φ.clauses.length u) u e dtq,
          lItem V m (vcls Φ.numVars Φ.clauses.length u) e b} : Finset ℕ) ⊆
          (threeSATToRestrictedThreePartition Φ).toFinset ∧
        ({pItem0 V m (vcls Φ.numVars Φ.clauses.length u) u dtp,
          qItem V m (vcls Φ.numVars Φ.clauses.length u) u e dtq,
          lItem V m (vcls Φ.numVars Φ.clauses.length u) e b} : Finset ℕ).card = 3 ∧
        ({pItem0 V m (vcls Φ.numVars Φ.clauses.length u) u dtp,
          qItem V m (vcls Φ.numVars Φ.clauses.length u) u e dtq,
          lItem V m (vcls Φ.numVars Φ.clauses.length u) e b} : Finset ℕ).sum id = targetT V m := by
      intro u hu dtp dtq e he b hdtp hdtq hpV hqV hd0
      have hpq : pItem0 V m (vcls Φ.numVars Φ.clauses.length u) u dtp ≠
          qItem V m (vcls Φ.numVars Φ.clauses.length u) u e dtq := p0_ne_q hu he hdtp hdtq
      have hpl : pItem0 V m (vcls Φ.numVars Φ.clauses.length u) u dtp ≠
          lItem V m (vcls Φ.numVars Φ.clauses.length u) e b :=
        fun h ↦ lItem_d3_ne_pq hu he b hpV h.symm
      have hql : qItem V m (vcls Φ.numVars Φ.clauses.length u) u e dtq ≠
          lItem V m (vcls Φ.numVars Φ.clauses.length u) e b :=
        fun h ↦ lItem_d3_ne_pq hu he b hqV h.symm
      have hl_mem : lItem V m (vcls Φ.numVars Φ.clauses.length u) e b ∈
          threeSATToRestrictedThreePartition Φ := by
        rw [hxs_mem]; left; refine ⟨e, he, ?_⟩
        have hc3 := vcls_lt_three Φ.numVars Φ.clauses.length u
        rw [lChunk_def]; dsimp only [V, m]
        rcases (by omega : vcls Φ.numVars Φ.clauses.length u = 0 ∨
            vcls Φ.numVars Φ.clauses.length u = 1 ∨
            vcls Φ.numVars Φ.clauses.length u = 2) with hc | hc | hc <;>
          (cases b <;> simp [hc])
      refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [List.mem_toFinset]
        rcases hx with rfl | rfl | rfl
        · rw [hxs_mem]; exact Or.inr ⟨u, hu, hpV⟩
        · rw [hxs_mem]; exact Or.inr ⟨u, hu, hqV⟩
        · exact hl_mem
      · rw [Finset.card_insert_of_notMem (by simp [hpq, hpl]),
          Finset.card_insert_of_notMem (by simp [hql]), Finset.card_singleton]
      · rw [Finset.sum_insert (by simp [hpq, hpl]),
          Finset.sum_insert (by simp [hql]), Finset.sum_singleton]
        dsimp only [id_eq]; rw [← add_assoc]
        apply Nat.cast_injective (R := ℤ); push_cast
        rw [pItem0_cast, qItem_cast hu he, lItem_cast he b, digitPackZ_add2, digitPackZ_add2]
        rw [targetT_def, natCast_digitPack]; push_cast; congr 1
        · have hc3 := vcls_lt_three Φ.numVars Φ.clauses.length u
          rcases (by omega : vcls Φ.numVars Φ.clauses.length u = 0 ∨
              vcls Φ.numVars Φ.clauses.length u = 1 ∨
              vcls Φ.numVars Φ.clauses.length u = 2) with hc | hc | hc <;>
            simp [hc, clsVal_def]
        · ring
        · ring
        · ring
        · ring
        · exact_mod_cast hd0
    have hcheck_pD_q : ∀ u < V, ∀ e0 e1 dtp dtq (he0 : e0 < m) (he1 : e1 < m) (b : Bool),
        dtp ≤ 5 → dtq ≤ 5 →
        pItemDiff V m (vcls Φ.numVars Φ.clauses.length u) u e0 e1 dtp ∈ vertChunk Φ u →
        qItem V m (vcls Φ.numVars Φ.clauses.length u) u e0 dtq ∈ vertChunk Φ u →
        dtp + dtq + (if b then 2 else if vcls Φ.numVars Φ.clauses.length u = 0 then 4 else 1) = 6 →
        ({pItemDiff V m (vcls Φ.numVars Φ.clauses.length u) u e0 e1 dtp,
          qItem V m (vcls Φ.numVars Φ.clauses.length u) u e0 dtq,
          lItem V m (vcls Φ.numVars Φ.clauses.length u) e1 b} : Finset ℕ) ⊆
          (threeSATToRestrictedThreePartition Φ).toFinset ∧
        ({pItemDiff V m (vcls Φ.numVars Φ.clauses.length u) u e0 e1 dtp,
          qItem V m (vcls Φ.numVars Φ.clauses.length u) u e0 dtq,
          lItem V m (vcls Φ.numVars Φ.clauses.length u) e1 b} : Finset ℕ).card = 3 ∧
        ({pItemDiff V m (vcls Φ.numVars Φ.clauses.length u) u e0 e1 dtp,
          qItem V m (vcls Φ.numVars Φ.clauses.length u) u e0 dtq,
          lItem V m (vcls Φ.numVars Φ.clauses.length u) e1 b} : Finset ℕ).sum id = targetT V m := by
      intro u hu e0 e1 dtp dtq he0 he1 b hdtp hdtq hpV hqV hd0
      have hpq : pItemDiff V m (vcls Φ.numVars Φ.clauses.length u) u e0 e1 dtp ≠
          qItem V m (vcls Φ.numVars Φ.clauses.length u) u e0 dtq :=
        pD_ne_q hu he0 he1 he0 hdtp hdtq
      have hpl : pItemDiff V m (vcls Φ.numVars Φ.clauses.length u) u e0 e1 dtp ≠
          lItem V m (vcls Φ.numVars Φ.clauses.length u) e1 b :=
        fun h ↦ lItem_d3_ne_pq hu he1 b hpV h.symm
      have hql : qItem V m (vcls Φ.numVars Φ.clauses.length u) u e0 dtq ≠
          lItem V m (vcls Φ.numVars Φ.clauses.length u) e1 b :=
        fun h ↦ lItem_d3_ne_pq hu he1 b hqV h.symm
      have hl_mem : lItem V m (vcls Φ.numVars Φ.clauses.length u) e1 b ∈
          threeSATToRestrictedThreePartition Φ := by
        rw [hxs_mem]; left; refine ⟨e1, he1, ?_⟩
        have hc3 := vcls_lt_three Φ.numVars Φ.clauses.length u
        rw [lChunk_def]; dsimp only [V, m]
        rcases (by omega : vcls Φ.numVars Φ.clauses.length u = 0 ∨
            vcls Φ.numVars Φ.clauses.length u = 1 ∨
            vcls Φ.numVars Φ.clauses.length u = 2) with hc | hc | hc <;>
          (cases b <;> simp [hc])
      refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [List.mem_toFinset]
        rcases hx with rfl | rfl | rfl
        · rw [hxs_mem]; exact Or.inr ⟨u, hu, hpV⟩
        · rw [hxs_mem]; exact Or.inr ⟨u, hu, hqV⟩
        · exact hl_mem
      · rw [Finset.card_insert_of_notMem (by simp [hpq, hpl]),
          Finset.card_insert_of_notMem (by simp [hql]), Finset.card_singleton]
      · rw [Finset.sum_insert (by simp [hpq, hpl]),
          Finset.sum_insert (by simp [hql]), Finset.sum_singleton]
        dsimp only [id_eq]; rw [← add_assoc]
        apply Nat.cast_injective (R := ℤ); push_cast
        rw [pItemDiff_cast he0 he1, qItem_cast hu he0, lItem_cast he1 b,
          digitPackZ_add2, digitPackZ_add2]
        rw [targetT_def, natCast_digitPack]; push_cast; congr 1
        · have hc3 := vcls_lt_three Φ.numVars Φ.clauses.length u
          rcases (by omega : vcls Φ.numVars Φ.clauses.length u = 0 ∨
              vcls Φ.numVars Φ.clauses.length u = 1 ∨
              vcls Φ.numVars Φ.clauses.length u = 2) with hc | hc | hc <;>
            simp [hc, clsVal_def]
        · ring
        · ring
        · ring
        · ring
        · exact_mod_cast hd0
    simp only [allBuckets, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hB
    rcases hB with ⟨t, ht, rfl⟩ | ⟨u, hu, hBu⟩
    · have h01 : lItem V m 0 t (!chosen t) ≠ lItem V m 1 t (!chosen t) :=
        fun h ↦ by have := (lItem_eq_iff (by omega) (by omega) ht ht).mp h; omega
      have h02 : lItem V m 0 t (!chosen t) ≠ lItem V m 2 t (!chosen t) :=
        fun h ↦ by have := (lItem_eq_iff (by omega) (by omega) ht ht).mp h; omega
      have h12 : lItem V m 1 t (!chosen t) ≠ lItem V m 2 t (!chosen t) :=
        fun h ↦ by have := (lItem_eq_iff (by omega) (by omega) ht ht).mp h; omega
      refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset, hxs_mem]; left
        rcases hx with rfl | rfl | rfl <;> refine ⟨t, ht, ?_⟩ <;>
          (rw [lChunk_def]; dsimp only [V, m]; cases chosen t <;> simp)
      · rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      · rw [Finset.sum_insert (by simp [h01, h02]),
          Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
        dsimp only [id_eq]; rw [← add_assoc]
        apply Nat.cast_injective (R := ℤ); push_cast
        rw [lItem_cast ht (!chosen t), lItem_cast ht (!chosen t), lItem_cast ht (!chosen t),
          digitPackZ_add2, digitPackZ_add2]
        rw [targetT_def, natCast_digitPack]; push_cast
        rw [clsVal_def, clsVal_def, clsVal_def,
          tSqZ_def, tSqZ_def, tSqZ_def, tValZ_def, tValZ_def, tValZ_def]
        simp only [↓reduceIte,
          show ¬(2 < 2) by decide, show (1 : ℕ) < 2 by decide, show (0 : ℕ) < 2 by decide,
          show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide]
        congr 1
        · ring
        · ring
        · ring
        · ring
        · cases chosen t <;> simp
    · have ⟨_, _, hbd_e⟩ := vertInc_props hu
      dsimp only [vertBuckets] at hBu
      rcases hinfo : (vertEdgeInfo Φ u).1 with _ | _
      · have he0 : (vertEdgeInfo Φ u).2.1 < m := hbd_e _ (by rw [vertInc_def]; simp [hinfo])
        have he1 : (vertEdgeInfo Φ u).2.2.1 < m := hbd_e _ (by rw [vertInc_def]; simp [hinfo])
        have hvc : vertChunk Φ u =
            [pItem0 V m (vcls Φ.numVars Φ.clauses.length u) u
               (if vcls Φ.numVars Φ.clauses.length u = 0 then 0 else 3),
             pItem0 V m (vcls Φ.numVars Φ.clauses.length u) u 2,
             qItem V m (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.1 2,
             qItem V m (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.2.1 2] := by
          rw [vertChunk_def]; dsimp only [V, m]; simp [hinfo]
        have hm0' : pItem0 V m (vcls Φ.numVars Φ.clauses.length u) u
            (if vcls Φ.numVars Φ.clauses.length u = 0 then 0 else 3) ∈ vertChunk Φ u := by
          rw [hvc]; exact List.mem_cons_self
        have hm1' : pItem0 V m (vcls Φ.numVars Φ.clauses.length u) u 2 ∈ vertChunk Φ u := by
          rw [hvc]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have hm2' : qItem V m (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.1 2 ∈
            vertChunk Φ u := by
          rw [hvc]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hm3' : qItem V m (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.2.1 2 ∈
            vertChunk Φ u := by
          rw [hvc]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))
        simp only [hinfo, Bool.false_eq_true, ↓reduceIte] at hBu
        by_cases hb0 : chosen (vertEdgeInfo Φ u).2.1 = true
        · rw [ite_eq_left hb0] at hBu
          rcases List.mem_cons.mp hBu with rfl | hBu
          · exact hcheck_p0_q u hu 2 2 _ he0 true (by omega) (by omega) hm1' hm2' (by simp)
          · rw [List.mem_singleton] at hBu; subst hBu
            exact hcheck_p0_q u hu _ 2 _ he1 false (by split_ifs <;> omega) (by omega) hm0' hm3'
              (by by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0])
        · rw [ite_eq_right hb0] at hBu
          rcases List.mem_cons.mp hBu with rfl | hBu
          · exact hcheck_p0_q u hu _ 2 _ he0 false (by split_ifs <;> omega) (by omega) hm0' hm2'
              (by by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0])
          · rw [List.mem_singleton] at hBu; subst hBu
            exact hcheck_p0_q u hu 2 2 _ he1 true (by omega) (by omega) hm1' hm3' (by simp)
      · have he0 : (vertEdgeInfo Φ u).2.1 < m := hbd_e _ (by rw [vertInc_def]; simp [hinfo])
        have he1 : (vertEdgeInfo Φ u).2.2.1 < m := hbd_e _ (by rw [vertInc_def]; simp [hinfo])
        have he2 : (vertEdgeInfo Φ u).2.2.2 < m := hbd_e _ (by rw [vertInc_def]; simp [hinfo])
        have hvc : vertChunk Φ u =
            [pItem0 V m (vcls Φ.numVars Φ.clauses.length u) u
               (if vcls Φ.numVars Φ.clauses.length u = 0 then 0 else 1),
             pItem0 V m (vcls Φ.numVars Φ.clauses.length u) u
               (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 0),
             pItemDiff V m (vcls Φ.numVars Φ.clauses.length u) u
               (vertEdgeInfo Φ u).2.1 (vertEdgeInfo Φ u).2.2.1
               (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 0),
             qItem V m (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.2.2
               (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 4),
             qItem V m (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.1
               (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 4),
             qItem V m (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.1
               (if vcls Φ.numVars Φ.clauses.length u = 0 then 0 else 5)] := by
          rw [vertChunk_def]; dsimp only [V, m]; simp [hinfo]
        have hm0' : pItem0 V m (vcls Φ.numVars Φ.clauses.length u) u
            (if vcls Φ.numVars Φ.clauses.length u = 0 then 0 else 1) ∈ vertChunk Φ u := by
          rw [hvc]; exact List.mem_cons_self
        have hm1' : pItem0 V m (vcls Φ.numVars Φ.clauses.length u) u
            (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 0) ∈ vertChunk Φ u := by
          rw [hvc]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have hm2' : pItemDiff V m (vcls Φ.numVars Φ.clauses.length u) u
            (vertEdgeInfo Φ u).2.1 (vertEdgeInfo Φ u).2.2.1
            (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 0) ∈ vertChunk Φ u := by
          rw [hvc]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hm3' : qItem V m (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.2.2
            (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 4) ∈ vertChunk Φ u := by
          rw [hvc]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))
        have hm4' : qItem V m (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.1
            (if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else 4) ∈ vertChunk Φ u := by
          rw [hvc]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        have hm5' : qItem V m (vcls Φ.numVars Φ.clauses.length u) u (vertEdgeInfo Φ u).2.1
            (if vcls Φ.numVars Φ.clauses.length u = 0 then 0 else 5) ∈ vertChunk Φ u := by
          rw [hvc]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self))))
        simp only [hinfo, ↓reduceIte] at hBu
        by_cases hb2 : chosen (vertEdgeInfo Φ u).2.2.2 = true
        · rw [ite_eq_left hb2] at hBu
          rcases List.mem_cons.mp hBu with rfl | hBu
          · exact hcheck_p0_q u hu _ _ _ he2 true (by split_ifs <;> omega)
              (by split_ifs <;> omega) hm1' hm3'
              (by by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0])
          · rcases List.mem_cons.mp hBu with rfl | hBu
            · exact hcheck_p0_q u hu _ _ _ he0 false (by split_ifs <;> omega)
                (by split_ifs <;> omega) hm0' hm4'
                (by by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0])
            · rw [List.mem_singleton] at hBu; subst hBu
              exact hcheck_pD_q u hu _ _ _ _ he0 he1 false (by split_ifs <;> omega)
                (by split_ifs <;> omega) hm2' hm5'
                (by by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0])
        · rw [ite_eq_right hb2] at hBu
          by_cases hb1 : chosen (vertEdgeInfo Φ u).2.2.1 = true
          · rw [ite_eq_left hb1] at hBu
            rcases List.mem_cons.mp hBu with rfl | hBu
            · exact hcheck_pD_q u hu _ _ _ _ he0 he1 true (by split_ifs <;> omega)
                (by split_ifs <;> omega) hm2' hm4'
                (by by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0])
            · rcases List.mem_cons.mp hBu with rfl | hBu
              · exact hcheck_p0_q u hu _ _ _ he0 false (by split_ifs <;> omega)
                  (by split_ifs <;> omega) hm1' hm5'
                  (by by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0])
              · rw [List.mem_singleton] at hBu; subst hBu
                exact hcheck_p0_q u hu _ _ _ he2 false (by split_ifs <;> omega)
                  (by split_ifs <;> omega) hm0' hm3'
                  (by by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0])
          · rw [ite_eq_right hb1] at hBu
            rcases List.mem_cons.mp hBu with rfl | hBu
            · exact hcheck_p0_q u hu _ _ _ he0 true (by split_ifs <;> omega)
                (by split_ifs <;> omega) hm1' hm4'
                (by by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0])
            · rcases List.mem_cons.mp hBu with rfl | hBu
              · exact hcheck_pD_q u hu _ _ _ _ he0 he1 false (by split_ifs <;> omega)
                  (by split_ifs <;> omega) hm2' hm5'
                  (by by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0])
              · rw [List.mem_singleton] at hBu; subst hBu
                exact hcheck_p0_q u hu _ _ _ he2 false (by split_ifs <;> omega)
                  (by split_ifs <;> omega) hm0' hm3'
                  (by by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0])
  have hvert_l_mem : ∀ u < V, ∀ t ∈ vertInc Φ u,
      ∃ B ∈ vertBuckets u, lItem V m (vcls Φ.numVars Φ.clauses.length u) t (chosen t) ∈ B := by
    intro u hu t ht
    have h1 := hvert_one u hu
    rw [vertInc_def] at h1 ht
    dsimp only [vertBuckets] at h1 ht ⊢
    by_cases hinfo : (vertEdgeInfo Φ u).1 = true
    · rw [ite_eq_left hinfo] at h1 ht ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      simp only [List.filter_cons, List.filter_nil] at h1
      by_cases hb2 : chosen (vertEdgeInfo Φ u).2.2.2 = true
      · rw [ite_eq_left hb2]
        have hb01 : chosen (vertEdgeInfo Φ u).2.1 = false ∧
            chosen (vertEdgeInfo Φ u).2.2.1 = false := by
          rw [hb2] at h1
          cases hc0 : chosen (vertEdgeInfo Φ u).2.1 <;>
            cases hc1 : chosen (vertEdgeInfo Φ u).2.2.1 <;>
            rw [hc0, hc1] at h1 <;> simp at h1 ⊢
        rcases ht with rfl | rfl | rfl
        · rw [hb01.1]; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
        · rw [hb01.2]
          exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp⟩
        · rw [hb2]; exact ⟨_, List.mem_cons_self, by simp⟩
      · rw [ite_eq_right hb2]
        have hb2_f : chosen (vertEdgeInfo Φ u).2.2.2 = false := Bool.eq_false_iff.mpr hb2
        by_cases hb1 : chosen (vertEdgeInfo Φ u).2.2.1 = true
        · rw [ite_eq_left hb1]
          have hb0_f : chosen (vertEdgeInfo Φ u).2.1 = false := by
            rw [hb2_f, hb1] at h1
            cases hc0 : chosen (vertEdgeInfo Φ u).2.1
            · rfl
            · rw [hc0] at h1; simp at h1
          rcases ht with rfl | rfl | rfl
          · rw [hb0_f]; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
          · rw [hb1]; exact ⟨_, List.mem_cons_self, by simp⟩
          · rw [hb2_f]
            exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp⟩
        · rw [ite_eq_right hb1]
          have hb1_f : chosen (vertEdgeInfo Φ u).2.2.1 = false := Bool.eq_false_iff.mpr hb1
          have hb0_t : chosen (vertEdgeInfo Φ u).2.1 = true := by
            rw [hb2_f, hb1_f] at h1
            cases hc0 : chosen (vertEdgeInfo Φ u).2.1
            · rw [hc0] at h1; simp at h1
            · rfl
          rcases ht with rfl | rfl | rfl
          · rw [hb0_t]; exact ⟨_, List.mem_cons_self, by simp⟩
          · rw [hb1_f]; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
          · rw [hb2_f]
            exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp⟩
    · rw [ite_eq_right hinfo] at h1 ht ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      simp only [List.filter_cons, List.filter_nil] at h1
      by_cases hb0 : chosen (vertEdgeInfo Φ u).2.1 = true
      · rw [ite_eq_left hb0]
        have hb1_f : chosen (vertEdgeInfo Φ u).2.2.1 = false := by
          rw [hb0] at h1
          cases hc1 : chosen (vertEdgeInfo Φ u).2.2.1
          · rfl
          · rw [hc1] at h1; simp at h1
        rcases ht with rfl | rfl
        · rw [hb0]; exact ⟨_, List.mem_cons_self, by simp⟩
        · rw [hb1_f]; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
      · rw [ite_eq_right hb0]
        have hb0_f : chosen (vertEdgeInfo Φ u).2.1 = false := Bool.eq_false_iff.mpr hb0
        have hb1_t : chosen (vertEdgeInfo Φ u).2.2.1 = true := by
          rw [hb0_f] at h1
          cases hc1 : chosen (vertEdgeInfo Φ u).2.2.1
          · rw [hc1] at h1; simp at h1
          · rfl
        rcases ht with rfl | rfl
        · rw [hb0_f]; exact ⟨_, List.mem_cons_self, by simp⟩
        · rw [hb1_t]; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
  have hall_cov : ∀ a ∈ threeSATToRestrictedThreePartition Φ, ∃ B ∈ allBuckets, a ∈ B := by
    intro a ha
    have hm0 : Φ.clauses.length ≠ 0 := by omega
    rw [threeSATToRestrictedThreePartition_eq] at ha
    simp only [hm0, ↓reduceIte, List.mem_append, List.mem_flatMap, List.mem_range] at ha
    rcases ha with ⟨t, ht, haL⟩ | ⟨u, hu, haV⟩
    · have hcover_l : ∀ c < 3, ∀ b : Bool, ∃ B ∈ allBuckets, lItem V m c t b ∈ B := by
        intro c hc b
        rcases eq_or_ne b (!chosen t) with rfl | hne
        · refine ⟨{lItem V m 0 t (!chosen t), lItem V m 1 t (!chosen t),
              lItem V m 2 t (!chosen t)}, ?_, ?_⟩
          · simp only [allBuckets, List.mem_append, List.mem_map, List.mem_range]
            exact Or.inl ⟨t, ht, rfl⟩
          · rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> simp
        · have hb_eq : b = chosen t := by
            revert hne; cases b <;> cases chosen t <;> decide
          subst hb_eq
          let u := tvByCls Φ t c
          have ⟨h0, h1, h2, hc0, hc1, hc2⟩ := tripleVerts_props ht
          have hu : u < V := by dsimp only [u]; rw [tvByCls_def]; split_ifs <;> assumption
          have hcu : vcls Φ.numVars Φ.clauses.length u = c := by
            rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
              (dsimp only [u]; rw [tvByCls_def]; simp [hc0, hc1, hc2])
          have ht_inc : t ∈ vertInc Φ u := (mem_vertInc_iff hu ht).mpr (by rw [hcu])
          obtain ⟨B, hBu, haB⟩ := hvert_l_mem u hu t ht_inc
          rw [hcu] at haB
          refine ⟨B, ?_, haB⟩
          simp only [allBuckets, List.mem_append, List.mem_flatMap, List.mem_range]
          exact Or.inr ⟨u, hu, hBu⟩
      rw [lChunk_def] at haL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at haL
      rcases haL with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcover_l _ (by omega) _
    · suffices ∃ B ∈ vertBuckets u, a ∈ B by
        obtain ⟨B, hBu, haB⟩ := this
        refine ⟨B, ?_, haB⟩
        simp only [allBuckets, List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inr ⟨u, hu, hBu⟩
      rw [vertChunk_def] at haV
      dsimp only [vertBuckets, V, m] at haV ⊢
      rcases hinfo : (vertEdgeInfo Φ u).1 with _ | _
      · simp only [hinfo, Bool.false_eq_true, ↓reduceIte] at haV ⊢
        by_cases hb0 : chosen (vertEdgeInfo Φ u).2.1 = true
        · rw [ite_eq_left hb0]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at haV ⊢
          rcases haV with rfl | rfl | rfl | rfl
          · exact ⟨_, Or.inr rfl, by simp⟩
          · exact ⟨_, Or.inl rfl, by simp⟩
          · exact ⟨_, Or.inl rfl, by simp⟩
          · exact ⟨_, Or.inr rfl, by simp⟩
        · rw [ite_eq_right hb0]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at haV ⊢
          rcases haV with rfl | rfl | rfl | rfl
          · exact ⟨_, Or.inl rfl, by simp⟩
          · exact ⟨_, Or.inr rfl, by simp⟩
          · exact ⟨_, Or.inl rfl, by simp⟩
          · exact ⟨_, Or.inr rfl, by simp⟩
      · simp only [hinfo, ↓reduceIte] at haV ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false] at haV
        by_cases hb2 : chosen (vertEdgeInfo Φ u).2.2.2 = true
        · rw [ite_eq_left hb2]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rcases haV with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨_, Or.inr (Or.inl rfl), by simp⟩
          · exact ⟨_, Or.inl rfl, by simp⟩
          · exact ⟨_, Or.inr (Or.inr rfl), by simp⟩
          · exact ⟨_, Or.inl rfl, by simp⟩
          · exact ⟨_, Or.inr (Or.inl rfl), by simp⟩
          · exact ⟨_, Or.inr (Or.inr rfl), by simp⟩
        · rw [ite_eq_right hb2]
          by_cases hb1 : chosen (vertEdgeInfo Φ u).2.2.1 = true
          · rw [ite_eq_left hb1]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rcases haV with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨_, Or.inr (Or.inr rfl), by simp⟩
            · exact ⟨_, Or.inr (Or.inl rfl), by simp⟩
            · exact ⟨_, Or.inl rfl, by simp⟩
            · exact ⟨_, Or.inr (Or.inr rfl), by simp⟩
            · exact ⟨_, Or.inl rfl, by simp⟩
            · exact ⟨_, Or.inr (Or.inl rfl), by simp⟩
          · rw [ite_eq_right hb1]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rcases haV with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨_, Or.inr (Or.inr rfl), by simp⟩
            · exact ⟨_, Or.inl rfl, by simp⟩
            · exact ⟨_, Or.inr (Or.inl rfl), by simp⟩
            · exact ⟨_, Or.inr (Or.inr rfl), by simp⟩
            · exact ⟨_, Or.inl rfl, by simp⟩
            · exact ⟨_, Or.inr (Or.inl rfl), by simp⟩
  let e : Fin ((threeSATToRestrictedThreePartition Φ).length / 3) ≃ Fin allBuckets.length :=
    Fintype.equivFinOfCardEq (by simp [hall_len])
  let S : Fin ((threeSATToRestrictedThreePartition Φ).length / 3) → Finset ℕ :=
    fun j ↦ allBuckets[(e j).1]'(e j).2
  have hS_mem : ∀ j, S j ∈ allBuckets := fun j ↦ List.getElem_mem (e j).2
  have hcovS : ∀ a, a ∈ threeSATToRestrictedThreePartition Φ ↔ ∃ j, a ∈ S j := by
    intro a; constructor
    · intro ha; obtain ⟨B, hB, haB⟩ := hall_cov a ha
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB
      exact ⟨e.symm ⟨k, hk⟩, by
        change a ∈ allBuckets[(e (e.symm ⟨k, hk⟩)).1]'_
        simp only [e.apply_symm_apply]; exact haB⟩
    · rintro ⟨j, haS⟩
      exact List.mem_toFinset.mp ((hall_props (S j) (hS_mem j)).1 haS)
  have hunion : Finset.univ.biUnion S = (threeSATToRestrictedThreePartition Φ).toFinset := by
    ext a; simp [hcovS]
  have hcard_eq : (Finset.univ.biUnion S).card =
      ∑ j : Fin ((threeSATToRestrictedThreePartition Φ).length / 3), (S j).card := by
    rw [hunion, List.toFinset_card_of_nodup (threeSATToRestrictedThreePartition_wellFormed Φ).2.2.1]
    have hsum3 : ∑ j : Fin ((threeSATToRestrictedThreePartition Φ).length / 3), (S j).card =
        3 * ((threeSATToRestrictedThreePartition Φ).length / 3) := by
      calc ∑ j : Fin ((threeSATToRestrictedThreePartition Φ).length / 3), (S j).card
          = ∑ _j : Fin ((threeSATToRestrictedThreePartition Φ).length / 3), 3 :=
              Finset.sum_congr rfl fun j _ ↦ (hall_props (S j) (hS_mem j)).2.1
        _ = 3 * ((threeSATToRestrictedThreePartition Φ).length / 3) := by simp [mul_comm]
    have hlen_val := xs_length_eq hpos
    rw [hsum3]; omega
  have hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hle1 := Finset.card_biUnion_le (s := Finset.univ.erase j₁) (t := S)
    have huniv_eq : Finset.univ.biUnion S = (Finset.univ.erase j₁).biUnion S ∪ S j₁ := by
      rw [Finset.union_comm, ← Finset.biUnion_insert, Finset.insert_erase (Finset.mem_univ j₁)]
    have hsub_in : S j₁ ∩ S j₂ ⊆ (Finset.univ.erase j₁).biUnion S ∩ S j₁ :=
      Finset.subset_inter
        (Finset.inter_subset_right.trans
          (Finset.subset_biUnion_of_mem S (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)))
        Finset.inter_subset_left
    have hpos_inter : 0 < ((Finset.univ.erase j₁).biUnion S ∩ S j₁).card :=
      Finset.card_pos.mpr ⟨x, hsub_in (Finset.mem_inter.mpr ⟨hx1, hx2⟩)⟩
    have hcu := Finset.card_union_add_card_inter ((Finset.univ.erase j₁).biUnion S) (S j₁)
    rw [← huniv_eq] at hcu
    have hsum_er : ∑ j ∈ Finset.univ, (S j).card =
        (∑ j ∈ Finset.univ.erase j₁, (S j).card) + (S j₁).card :=
      (Finset.sum_erase_add Finset.univ (fun j ↦ (S j).card) (Finset.mem_univ j₁)).symm
    omega
  refine ⟨S, hdisj, fun j ↦ ?_, hcovS⟩
  have hp := hall_props (S j) (hS_mem j)
  refine ⟨hp.2.1, ?_⟩
  rw [hp.2.2, RestrictedThreePartition.targetSum_def, xs_sum_eq hpos, xs_length_eq hpos]
  have hdiv : 12 * numTriples Φ / 3 = 4 * numTriples Φ := by omega
  have hpos_nt : 0 < 4 * numTriples Φ :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hpos)
  rw [hdiv, Nat.mul_div_cancel_left _ hpos_nt]

/-- Exact iff characterization of `threeSATToRestrictedThreePartition`:
`threeSATToRestrictedThreePartition Φ ∈ restrictedThreePartitionLanguage ↔ Φ ∈ threeSATLanguage`. -/
theorem threeSATToRestrictedThreePartition_mem_iff (Φ : ThreeSATInstance) :
    threeSATToRestrictedThreePartition Φ ∈ restrictedThreePartitionLanguage ↔
      Φ ∈ threeSATLanguage :=
  ⟨threeSATToRestrictedThreePartition_sound Φ, threeSATToRestrictedThreePartition_complete Φ⟩

/-! ### Section 2: Polynomial-Time Computability and Unconditional NP-Completeness -/

section PolyHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma plift [Finite αΓ] {γ γΓ : Type} {ec : γ → List γΓ} {f : α → γ}
    (hf : ComputableInPolyTime ea ec f) :
    ComputableInPolyTime (encodeProdList ea unaryUnit) ec (fun p ↦ f p.1) := pfst.comp hf

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma piteNat {c : α → Bool} {f g : α → ℕ} (hc : ComputableInPolyTime ea encodeBool c)
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ if c x then f x else g x) := hc.ite hf hg

private lemma piteBool {c f g : α → Bool} (hc : ComputableInPolyTime ea encodeBool c)
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ if c x then f x else g x) := hc.ite hf hg

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pencNat {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeUnaryNat (f x)) :=
  hf.comp computableInPolyTime_encodeUnaryNat

private lemma ptable [Finite αΓ] (tbl : List ℕ) {idx : α → ℕ}
    (hidx : ComputableInPolyTime ea unaryUnit idx) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ tbl.getD (idx x) 0) :=
  (((pconst (tbl.flatMap encodeUnaryNat)).prodMk hidx).comp
    computableInPolyTime_nthUnaryToken).of_eq fun x ↦ by
      dsimp only [Function.comp_apply]; exact nthUnaryToken_flatMap_encodeUnaryNat tbl (idx x)

private lemma ppack [Finite αΓ] {V m d5 d4 d3 d2 d1 d0 : α → ℕ}
    (hV : ComputableInPolyTime ea unaryUnit V) (hm : ComputableInPolyTime ea unaryUnit m)
    (hd5 : ComputableInPolyTime ea unaryUnit d5) (hd4 : ComputableInPolyTime ea unaryUnit d4)
    (hd3 : ComputableInPolyTime ea unaryUnit d3) (hd2 : ComputableInPolyTime ea unaryUnit d2)
    (hd1 : ComputableInPolyTime ea unaryUnit d1) (hd0 : ComputableInPolyTime ea unaryUnit d0) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ digitPack (V x) (m x) (d5 x) (d4 x) (d3 x) (d2 x) (d1 x) (d0 x)) := by
  have hm2 : ComputableInPolyTime ea unaryUnit (fun x ↦ (m x) ^ 2) :=
    (pmul hm hm).of_eq fun x ↦ by ring
  have hV2 : ComputableInPolyTime ea unaryUnit (fun x ↦ (V x) ^ 2) :=
    (pmul hV hV).of_eq fun x ↦ by ring
  have hc20 : ComputableInPolyTime ea unaryUnit (fun _ : α ↦ 20) := pconst 20
  have h1 := pmul hc20 (padd (pmul (pconst 15) hm) (pconst 5))
  have h2 := pmul h1 (padd (pmul (pconst 15) hm2) (pconst 5))
  have h3 := pmul h2 (padd (pmul (pconst 10) hV) (pconst 5))
  have h4 := pmul h3 (padd (pmul (pconst 10) hV2) (pconst 5))
  exact (padd (padd (padd (padd (padd (pmul hd5 h4) (pmul hd4 h3)) (pmul hd3 h2))
    (pmul hd2 h1)) (pmul hd1 hc20)) hd0).of_eq fun _ ↦ rfl

private lemma pclsVal [Finite αΓ] {c : α → ℕ} (hc : ComputableInPolyTime ea unaryUnit c) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ clsVal (c x)) :=
  (piteNat (peq hc (pconst 0)) (pconst 5)
    (piteNat (peq hc (pconst 1)) (pconst 6) (pconst 8))).of_eq fun x ↦ by
      rw [clsVal_def]; split_ifs <;> simp_all

end PolyHelpers

private abbrev satIdxEnc := encodeProdList encodeThreeSAT unaryUnit

private lemma p_numTriples : ComputableInPolyTime encodeThreeSAT unaryUnit numTriples :=
  pmul (padd (pmul (pconst 6) computableInPolyTime_numVars_threeSAT) (pconst 16))
    computableInPolyTime_numClauses_threeSAT

private lemma p_numVerts : ComputableInPolyTime encodeThreeSAT unaryUnit numVerts :=
  pmul (padd (pmul (pconst 9) computableInPolyTime_numVars_threeSAT) (pconst 18))
    computableInPolyTime_numClauses_threeSAT

private lemma p_edgeCnt :
    ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ edgeCnt p.1) :=
  pmul (pconst 3) (plift computableInPolyTime_numClauses_threeSAT)

private lemma p_ringHalf :
    ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ ringHalf p.1) :=
  pmul (plift computableInPolyTime_numVars_threeSAT) p_edgeCnt

private lemma p_m2 :
    ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (numTriples p.1) ^ 2) :=
  (pmul (plift p_numTriples) (plift p_numTriples)).of_eq fun _ ↦ by ring

private lemma p_V2 :
    ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (numVerts p.1) ^ 2) :=
  (pmul (plift p_numVerts) (plift p_numVerts)).of_eq fun _ ↦ by ring

private lemma p_u1_sq :
    ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (p.2 + 1) ^ 2) :=
  (pmul (padd psnd (pconst 1)) (padd psnd (pconst 1))).of_eq fun _ ↦ by ring

private lemma p_vcls :
    ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ vcls p.1.numVars p.1.clauses.length p.2) := by
  have hk := pmod (psub psnd (padd (pmul (pconst 3) p_ringHalf) p_edgeCnt)) (pconst 15)
  refine (piteNat (plt psnd p_ringHalf) (pconst 2)
    (piteNat (plt psnd (pmul (pconst 2) p_ringHalf))
      (piteNat (peq (pmod (pmod (psub psnd p_ringHalf) p_edgeCnt) (pconst 3)) (pconst 0))
        (pconst 1) (pconst 0))
      (piteNat (plt psnd (pmul (pconst 3) p_ringHalf))
        (piteNat (peq (pmod (pmod (psub psnd (pmul (pconst 2) p_ringHalf)) p_edgeCnt)
          (pconst 3)) (pconst 0)) (pconst 0) (pconst 1))
        (piteNat (plt psnd (padd (pmul (pconst 3) p_ringHalf) p_edgeCnt))
          (piteNat (peq (pmod (psub psnd (pmul (pconst 3) p_ringHalf)) (pconst 3)) (pconst 0))
            (pconst 0) (pconst 1))
          (piteNat (plt hk (pconst 5)) (pconst 0)
            (piteNat (plt hk (pconst 9)) (pconst 1) (pconst 2))))))).of_eq fun p ↦ ?_
  rw [vcls_def, ringHalf_def, edgeCnt_def]
  dsimp only
  by_cases h1 : p.2 < p.1.numVars * (3 * p.1.clauses.length)
  · simp [h1]
  · by_cases h2 : p.2 < 2 * (p.1.numVars * (3 * p.1.clauses.length))
    · simp [h1, h2]
    · by_cases h3 : p.2 < 3 * (p.1.numVars * (3 * p.1.clauses.length))
      · have hdiv : (3 : ℕ) ∣ 3 * p.1.clauses.length := ⟨p.1.clauses.length, rfl⟩
        simp [h1, h2, h3, Nat.mod_mod_of_dvd _ hdiv]
      · by_cases h4 : p.2 < 3 * (p.1.numVars * (3 * p.1.clauses.length)) + 3 * p.1.clauses.length
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4]

private lemma p_slotVar {e : ThreeSATInstance × ℕ → ℕ}
    (he : ComputableInPolyTime satIdxEnc unaryUnit e) :
    ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ slotVar p.1 (e p)) := by
  have hc := pdiv he (pconst 3)
  have h0 := (pfst.prodMk hc).comp computableInPolyTime_clauseLit1Var
  have h1 := (pfst.prodMk hc).comp computableInPolyTime_clauseLit2Var
  have h2 := (pfst.prodMk hc).comp computableInPolyTime_clauseLit3Var
  refine (piteNat (peq (pmod he (pconst 3)) (pconst 0)) h0
    (piteNat (peq (pmod he (pconst 3)) (pconst 1)) h1 h2)).of_eq fun p ↦ ?_
  rw [slotVar_def]; dsimp only [Function.comp_apply]
  rcases (by omega : e p % 3 = 0 ∨ e p % 3 = 1 ∨ e p % 3 = 2) with hm | hm | hm <;> simp [hm]

private lemma p_slotPol {e : ThreeSATInstance × ℕ → ℕ}
    (he : ComputableInPolyTime satIdxEnc unaryUnit e) :
    ComputableInPolyTime satIdxEnc encodeBool (fun p ↦ slotPol p.1 (e p)) := by
  have hc := pdiv he (pconst 3)
  have h0 := (pfst.prodMk hc).comp computableInPolyTime_clauseLit1Pol
  have h1 := (pfst.prodMk hc).comp computableInPolyTime_clauseLit2Pol
  have h2 := (pfst.prodMk hc).comp computableInPolyTime_clauseLit3Pol
  refine (piteBool (peq (pmod he (pconst 3)) (pconst 0)) h0
    (piteBool (peq (pmod he (pconst 3)) (pconst 1)) h1 h2)).of_eq fun p ↦ ?_
  rw [slotPol_def]; dsimp only [Function.comp_apply]
  rcases (by omega : e p % 3 = 0 ∨ e p % 3 = 1 ∨ e p % 3 = 2) with hm | hm | hm <;> simp [hm]

private lemma clIncList_tables (k : Fin 15) :
    let clL : List (Bool × ℕ × ℕ × ℕ) :=
      [(false,4,5,0),(false,8,10,0),(false,6,7,0),(true,9,11,12),(true,13,14,15),
       (false,4,5,0),(true,8,11,12),(false,6,7,0),(false,9,10,0),(false,0,5,0),
       (true,1,8,12),(true,2,9,11),(false,3,6,0),(true,7,10,14),(true,4,13,15)]
    let info := clL.getD k.1 (false, 0, 0, 0)
    decide ([0,0,0,1,1,0,1,0,0,0,1,1,0,1,1].getD k.1 0 = 1) = info.1 ∧
    [4,8,6,9,13,4,8,6,9,0,1,2,3,7,4].getD k.1 0 = info.2.1 ∧
    [5,10,7,11,14,5,11,7,10,5,8,9,6,10,13].getD k.1 0 = info.2.2.1 ∧
    [0,0,0,12,15,0,12,0,0,0,12,11,0,14,15].getD k.1 0 = info.2.2.2 := by
  revert k; decide

private lemma clIncList_tables_vertEdgeInfo {Φ : ThreeSATInstance} {u : ℕ}
    (h1 : ¬ u < ringHalf Φ) (h2 : ¬ u < 2 * ringHalf Φ)
    (h3 : ¬ u < 3 * ringHalf Φ) (h4 : ¬ u < 3 * ringHalf Φ + edgeCnt Φ) :
    vertEdgeInfo Φ u =
      let u' := u - (3 * ringHalf Φ + edgeCnt Φ); let cb := 2 * ringHalf Φ + 16 * (u' / 15)
      let k := u' % 15
      (decide ([0,0,0,1,1,0,1,0,0,0,1,1,0,1,1].getD k 0 = 1),
       cb + [4,8,6,9,13,4,8,6,9,0,1,2,3,7,4].getD k 0,
       cb + [5,10,7,11,14,5,11,7,10,5,8,9,6,10,13].getD k 0,
       cb + [0,0,0,12,15,0,12,0,0,0,12,11,0,14,15].getD k 0) := by
  have ht := clIncList_tables ⟨(u - (3 * ringHalf Φ + edgeCnt Φ)) % 15, Nat.mod_lt _ (by decide)⟩
  rw [vertEdgeInfo_ge_r4 h1 h2 h3 h4]
  dsimp only at ht ⊢
  rw [← ht.1, ← ht.2.1, ← ht.2.2.1, ← ht.2.2.2]

private lemma vertEdgeInfo_lt_r2_branch {α : Type*} {Φ : ThreeSATInstance} {u : ℕ}
    (f : Bool × ℕ × ℕ × ℕ → α) (fneq f0 f1 f2 : α)
    (h1 : ¬ u < ringHalf Φ) (h2 : ¬ u < 2 * ringHalf Φ) (h3 : u < 3 * ringHalf Φ)
    (hneq : f (false, 2 * (u - 2 * ringHalf Φ), 2 * (u - 2 * ringHalf Φ) + 1, 0) = fneq)
    (hm0 : ∀ re : ℕ, let cb := 2 * ringHalf Φ + 16 * ((u - 2 * ringHalf Φ) % edgeCnt Φ / 3)
      f (true, re, cb, cb + 1) = f0)
    (hm1 : ∀ re : ℕ, let cb := 2 * ringHalf Φ + 16 * ((u - 2 * ringHalf Φ) % edgeCnt Φ / 3)
      f (true, re, cb, cb + 2) = f1)
    (hm2 : ∀ re : ℕ, let cb := 2 * ringHalf Φ + 16 * ((u - 2 * ringHalf Φ) % edgeCnt Φ / 3)
      f (false, re, cb + 13, 0) = f2) :
    f (vertEdgeInfo Φ u) =
      let u' := u - 2 * ringHalf Φ; let v := u' / edgeCnt Φ; let e := u' % edgeCnt Φ
      if !decide (v = slotVar Φ e) then fneq
      else if decide (e % 3 = 0) then f0
      else if decide (e % 3 = 1) then f1 else f2 := by
  rw [vertEdgeInfo_lt_r2 h1 h2 h3]
  dsimp only []
  by_cases hne : (u - 2 * ringHalf Φ) / edgeCnt Φ =
      slotVar Φ ((u - 2 * ringHalf Φ) % edgeCnt Φ)
  · simp only [hne, decide_true, Bool.not_true, Bool.false_eq_true, ne_eq, not_true_eq_false,
      ↓reduceIte]
    by_cases he0 : (u - 2 * ringHalf Φ) % edgeCnt Φ % 3 = 0
    · simp only [he0, ↓reduceIte, decide_true]; exact hm0 _
    · by_cases he1 : (u - 2 * ringHalf Φ) % edgeCnt Φ % 3 = 1
      · simp only [he1, ↓reduceIte, decide_true]; exact hm1 _
      · simp only [he0, he1, ↓reduceIte, decide_false, Bool.false_eq_true]; exact hm2 _
  · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, decide_false, Bool.not_false]
    exact hneq

private lemma p_ve_flag :
    ComputableInPolyTime satIdxEnc encodeBool (fun p ↦ (vertEdgeInfo p.1 p.2).1) := by
  have hu2 := psub psnd (pmul (pconst 2) p_ringHalf)
  have hv2 := pdiv hu2 p_edgeCnt; have he2 := pmod hu2 p_edgeCnt
  have hr4 := pmod (psub psnd (padd (pmul (pconst 3) p_ringHalf) p_edgeCnt)) (pconst 15)
  have ht0 := peq (ptable [0,0,0,1,1,0,1,0,0,0,1,1,0,1,1] hr4) (pconst 1)
  refine (piteBool (plt psnd p_ringHalf) (pconst false)
    (piteBool (plt psnd (pmul (pconst 2) p_ringHalf)) (pconst false)
      (piteBool (plt psnd (pmul (pconst 3) p_ringHalf))
        (piteBool (peq hv2 (p_slotVar he2)).not (pconst false)
          (piteBool (peq (pmod he2 (pconst 3)) (pconst 0)) (pconst true)
            (piteBool (peq (pmod he2 (pconst 3)) (pconst 1)) (pconst true) (pconst false))))
        (piteBool (plt psnd (padd (pmul (pconst 3) p_ringHalf) p_edgeCnt))
          (pconst true) ht0)))).of_eq fun p ↦ ?_
  by_cases h1 : p.2 < ringHalf p.1
  · simp only [h1, decide_true, ↓reduceIte]; rw [vertEdgeInfo_lt_r0 h1]
  · by_cases h2 : p.2 < 2 * ringHalf p.1
    · simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
      rw [vertEdgeInfo_lt_r1 h1 h2]
    · by_cases h3 : p.2 < 3 * ringHalf p.1
      · simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (vertEdgeInfo_lt_r2_branch Prod.fst false true true false h1 h2 h3
          rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)).symm
      · by_cases h4 : p.2 < 3 * ringHalf p.1 + edgeCnt p.1
        · rw [vertEdgeInfo_lt_r3 h1 h2 h3 h4]
          simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> rfl
        · rw [clIncList_tables_vertEdgeInfo h1 h2 h3 h4]
          simp only [h1, h2, h3, h4, decide_false, Bool.false_eq_true, ↓reduceIte]

private lemma p_ve_e0 :
    ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (vertEdgeInfo p.1 p.2).2.1) := by
  have hu1 := psub psnd p_ringHalf
  have hu2 := psub psnd (pmul (pconst 2) p_ringHalf)
  have hv2 := pdiv hu2 p_edgeCnt; have he2 := pmod hu2 p_edgeCnt
  have hre2 := padd (pmul (pconst 2) hu2) (piteNat (p_slotPol he2) (pconst 0) (pconst 1))
  have he3 := psub psnd (pmul (pconst 3) p_ringHalf)
  have hre3 := padd (pmul (pconst 2) (padd (pmul (p_slotVar he3) p_edgeCnt) he3))
    (piteNat (p_slotPol he3) (pconst 1) (pconst 0))
  have hu4 := psub psnd (padd (pmul (pconst 3) p_ringHalf) p_edgeCnt)
  have hcb4 := padd (pmul (pconst 2) p_ringHalf) (pmul (pconst 16) (pdiv hu4 (pconst 15)))
  have ht1 := padd hcb4 (ptable [4,8,6,9,13,4,8,6,9,0,1,2,3,7,4] (pmod hu4 (pconst 15)))
  refine (piteNat (plt psnd p_ringHalf) (pmul (pconst 2) psnd)
    (piteNat (plt psnd (pmul (pconst 2) p_ringHalf)) (pmul (pconst 2) hu1)
      (piteNat (plt psnd (pmul (pconst 3) p_ringHalf))
        (piteNat (peq hv2 (p_slotVar he2)).not (pmul (pconst 2) hu2) hre2)
        (piteNat (plt psnd (padd (pmul (pconst 3) p_ringHalf) p_edgeCnt)) hre3 ht1)))).of_eq
    fun p ↦ ?_
  by_cases h1 : p.2 < ringHalf p.1
  · rw [vertEdgeInfo_lt_r0 h1]; simp [h1]
  · by_cases h2 : p.2 < 2 * ringHalf p.1
    · rw [vertEdgeInfo_lt_r1 h1 h2]; simp [h1, h2]
    · by_cases h3 : p.2 < 3 * ringHalf p.1
      · rw [vertEdgeInfo_lt_r2 h1 h2 h3]
        simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hne : (p.2 - 2 * ringHalf p.1) / edgeCnt p.1 =
            slotVar p.1 ((p.2 - 2 * ringHalf p.1) % edgeCnt p.1)
        · simp only [hne, decide_true, Bool.not_true, Bool.false_eq_true, ne_eq, not_true_eq_false,
            ↓reduceIte]
          split_ifs <;> rfl
        · simp [hne]
      · by_cases h4 : p.2 < 3 * ringHalf p.1 + edgeCnt p.1
        · rw [vertEdgeInfo_lt_r3 h1 h2 h3 h4]
          simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> rfl
        · rw [clIncList_tables_vertEdgeInfo h1 h2 h3 h4]
          simp only [h1, h2, h3, h4, decide_false, Bool.false_eq_true, ↓reduceIte]

private lemma p_ve_e1 :
    ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (vertEdgeInfo p.1 p.2).2.2.1) := by
  have hv0 := pdiv psnd p_edgeCnt; have he0 := pmod psnd p_edgeCnt
  have hb0 := padd (pmul (pconst 2) (padd (pmul hv0 p_edgeCnt)
    (piteNat (peq he0 (pconst 0)) (psub p_edgeCnt (pconst 1)) (psub he0 (pconst 1))))) (pconst 1)
  have hu1 := psub psnd p_ringHalf
  have hu2 := psub psnd (pmul (pconst 2) p_ringHalf)
  have hv2 := pdiv hu2 p_edgeCnt; have he2 := pmod hu2 p_edgeCnt
  have hcb2 := padd (pmul (pconst 2) p_ringHalf) (pmul (pconst 16) (pdiv he2 (pconst 3)))
  have he3 := psub psnd (pmul (pconst 3) p_ringHalf)
  have hcb3 := padd (pmul (pconst 2) p_ringHalf) (pmul (pconst 16) (pdiv he3 (pconst 3)))
  have hu4 := psub psnd (padd (pmul (pconst 3) p_ringHalf) p_edgeCnt)
  have hcb4 := padd (pmul (pconst 2) p_ringHalf) (pmul (pconst 16) (pdiv hu4 (pconst 15)))
  have ht2 := padd hcb4 (ptable [5,10,7,11,14,5,11,7,10,5,8,9,6,10,13] (pmod hu4 (pconst 15)))
  refine (piteNat (plt psnd p_ringHalf) hb0
    (piteNat (plt psnd (pmul (pconst 2) p_ringHalf)) (padd (pmul (pconst 2) hu1) (pconst 1))
      (piteNat (plt psnd (pmul (pconst 3) p_ringHalf))
        (piteNat (peq hv2 (p_slotVar he2)).not (padd (pmul (pconst 2) hu2) (pconst 1))
          (piteNat (peq (pmod he2 (pconst 3)) (pconst 0)) hcb2
            (piteNat (peq (pmod he2 (pconst 3)) (pconst 1)) hcb2 (padd hcb2 (pconst 13)))))
        (piteNat (plt psnd (padd (pmul (pconst 3) p_ringHalf) p_edgeCnt))
          (piteNat (peq (pmod he3 (pconst 3)) (pconst 0)) (padd hcb3 (pconst 2))
            (piteNat (peq (pmod he3 (pconst 3)) (pconst 1)) (padd hcb3 (pconst 1))
              (padd hcb3 (pconst 14))))
          ht2)))).of_eq fun p ↦ ?_
  by_cases h1 : p.2 < ringHalf p.1
  · rw [vertEdgeInfo_lt_r0 h1]; simp only [h1, decide_true, ↓reduceIte]
    by_cases he0' : p.2 % edgeCnt p.1 = 0 <;> simp [he0']
  · by_cases h2 : p.2 < 2 * ringHalf p.1
    · rw [vertEdgeInfo_lt_r1 h1 h2]; simp [h1, h2]
    · by_cases h3 : p.2 < 3 * ringHalf p.1
      · simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (vertEdgeInfo_lt_r2_branch (fun q ↦ q.2.2.1) _ _ _ _ h1 h2 h3
          rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)).symm
      · by_cases h4 : p.2 < 3 * ringHalf p.1 + edgeCnt p.1
        · rw [vertEdgeInfo_lt_r3 h1 h2 h3 h4]
          simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hm0 : (p.2 - 3 * ringHalf p.1) % 3 = 0
          · simp [hm0]
          · by_cases hm1 : (p.2 - 3 * ringHalf p.1) % 3 = 1 <;> simp [hm0, hm1]
        · rw [clIncList_tables_vertEdgeInfo h1 h2 h3 h4]
          simp only [h1, h2, h3, h4, decide_false, Bool.false_eq_true, ↓reduceIte]

private lemma p_ve_e2 :
    ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (vertEdgeInfo p.1 p.2).2.2.2) := by
  have hu2 := psub psnd (pmul (pconst 2) p_ringHalf)
  have hv2 := pdiv hu2 p_edgeCnt; have he2 := pmod hu2 p_edgeCnt
  have hcb2 := padd (pmul (pconst 2) p_ringHalf) (pmul (pconst 16) (pdiv he2 (pconst 3)))
  have he3 := psub psnd (pmul (pconst 3) p_ringHalf)
  have hcb3 := padd (pmul (pconst 2) p_ringHalf) (pmul (pconst 16) (pdiv he3 (pconst 3)))
  have hu4 := psub psnd (padd (pmul (pconst 3) p_ringHalf) p_edgeCnt)
  have hcb4 := padd (pmul (pconst 2) p_ringHalf) (pmul (pconst 16) (pdiv hu4 (pconst 15)))
  have ht3 := padd hcb4 (ptable [0,0,0,12,15,0,12,0,0,0,12,11,0,14,15] (pmod hu4 (pconst 15)))
  refine (piteNat (plt psnd p_ringHalf) (pconst 0)
    (piteNat (plt psnd (pmul (pconst 2) p_ringHalf)) (pconst 0)
      (piteNat (plt psnd (pmul (pconst 3) p_ringHalf))
        (piteNat (peq hv2 (p_slotVar he2)).not (pconst 0)
          (piteNat (peq (pmod he2 (pconst 3)) (pconst 0)) (padd hcb2 (pconst 1))
            (piteNat (peq (pmod he2 (pconst 3)) (pconst 1)) (padd hcb2 (pconst 2)) (pconst 0))))
        (piteNat (plt psnd (padd (pmul (pconst 3) p_ringHalf) p_edgeCnt))
          (piteNat (peq (pmod he3 (pconst 3)) (pconst 0)) (padd hcb3 (pconst 3))
            (piteNat (peq (pmod he3 (pconst 3)) (pconst 1)) (padd hcb3 (pconst 3))
              (padd hcb3 (pconst 15))))
          ht3)))).of_eq fun p ↦ ?_
  by_cases h1 : p.2 < ringHalf p.1
  · rw [vertEdgeInfo_lt_r0 h1]; simp [h1]
  · by_cases h2 : p.2 < 2 * ringHalf p.1
    · rw [vertEdgeInfo_lt_r1 h1 h2]; simp [h1, h2]
    · by_cases h3 : p.2 < 3 * ringHalf p.1
      · simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (vertEdgeInfo_lt_r2_branch (fun q ↦ q.2.2.2) _ _ _ _ h1 h2 h3
          rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)).symm
      · by_cases h4 : p.2 < 3 * ringHalf p.1 + edgeCnt p.1
        · rw [vertEdgeInfo_lt_r3 h1 h2 h3 h4]
          simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hm0 : (p.2 - 3 * ringHalf p.1) % 3 = 0
          · simp [hm0]
          · by_cases hm1 : (p.2 - 3 * ringHalf p.1) % 3 = 1 <;> simp [hm0, hm1]
        · rw [clIncList_tables_vertEdgeInfo h1 h2 h3 h4]
          simp only [h1, h2, h3, h4, decide_false, Bool.false_eq_true, ↓reduceIte]

private lemma p_lItem (c : ℕ) (isReal : Bool) :
    ComputableInPolyTime satIdxEnc (id : List Bool → List Bool)
      (fun p ↦ encodeUnaryNat (lItem (numVerts p.1) (numTriples p.1) c p.2 isReal)) := by
  have ht1 : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ p.2 + 1) := padd psnd (pconst 1)
  refine (pencNat (ppack (plift p_numVerts) (plift p_numTriples)
    (pconst (clsVal c)) (pmul (pconst 2) p_V2) (pmul (pconst 2) (plift p_numVerts))
    (piteNat (plt (pconst c) (pconst 2)) (padd (pmul (pconst 3) p_m2) p_u1_sq)
      (psub (pmul (pconst 3) p_m2) (pmul (pconst 2) p_u1_sq)))
    (piteNat (plt (pconst c) (pconst 2)) (padd (pmul (pconst 3) (plift p_numTriples)) ht1)
      (psub (pmul (pconst 3) (plift p_numTriples)) (pmul (pconst 2) ht1)))
    (pconst (if isReal then 2 else if c = 0 then 4 else 1)))).of_eq fun p ↦ ?_
  rw [lItem_def]; split_ifs <;> simp_all

private lemma p_lChunk :
    ComputableInPolyTime satIdxEnc (id : List Bool → List Bool)
      (fun p ↦ (lChunk p.1 p.2).flatMap encodeUnaryNat) := by
  refine (papp (papp (papp (papp (papp (p_lItem 0 true) (p_lItem 0 false)) (p_lItem 1 true))
    (p_lItem 1 false)) (p_lItem 2 true)) (p_lItem 2 false)).of_eq fun p ↦ ?_
  rw [lChunk_def]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private lemma p_pItem0 {dt : ThreeSATInstance × ℕ → ℕ}
    (hdt : ComputableInPolyTime satIdxEnc unaryUnit dt) :
    ComputableInPolyTime satIdxEnc (id : List Bool → List Bool)
      (fun p ↦ encodeUnaryNat (pItem0 (numVerts p.1) (numTriples p.1)
        (vcls p.1.numVars p.1.clauses.length p.2) p.2 (dt p))) := by
  have hc1 := piteNat (peq p_vcls (pconst 0)) (pconst 1) (pconst 0)
  have hu1 : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ p.2 + 1) := padd psnd (pconst 1)
  refine (pencNat (ppack (plift p_numVerts) (plift p_numTriples) (pclsVal hc1)
    (padd (pmul (pconst 2) p_V2) p_u1_sq) (padd (pmul (pconst 2) (plift p_numVerts)) hu1)
    (pmul (pconst 3) p_m2) (pmul (pconst 3) (plift p_numTriples)) hdt)).of_eq fun p ↦ ?_
  rw [pItem0_def]; split_ifs <;> simp_all

private lemma p_pItemDiff {e0 e1 dt : ThreeSATInstance × ℕ → ℕ}
    (he0 : ComputableInPolyTime satIdxEnc unaryUnit e0)
    (he1 : ComputableInPolyTime satIdxEnc unaryUnit e1)
    (hdt : ComputableInPolyTime satIdxEnc unaryUnit dt) :
    ComputableInPolyTime satIdxEnc (id : List Bool → List Bool)
      (fun p ↦ encodeUnaryNat (pItemDiff (numVerts p.1) (numTriples p.1)
        (vcls p.1.numVars p.1.clauses.length p.2) p.2 (e0 p) (e1 p) (dt p))) := by
  have hc1 := piteNat (peq p_vcls (pconst 0)) (pconst 1) (pconst 0)
  have hu1 : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ p.2 + 1) := padd psnd (pconst 1)
  have e0s : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (e0 p + 1) ^ 2) :=
    (pmul (padd he0 (pconst 1)) (padd he0 (pconst 1))).of_eq fun _ ↦ by ring
  have e1s : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (e1 p + 1) ^ 2) :=
    (pmul (padd he1 (pconst 1)) (padd he1 (pconst 1))).of_eq fun _ ↦ by ring
  refine (pencNat (ppack (plift p_numVerts) (plift p_numTriples) (pclsVal hc1)
    (padd (pmul (pconst 2) p_V2) p_u1_sq) (padd (pmul (pconst 2) (plift p_numVerts)) hu1)
    (piteNat (plt p_vcls (pconst 2)) (psub (padd (pmul (pconst 3) p_m2) e0s) e1s)
      (psub (padd (pmul (pconst 3) p_m2) (pmul (pconst 2) e1s)) (pmul (pconst 2) e0s)))
    (piteNat (plt p_vcls (pconst 2))
      (psub (padd (pmul (pconst 3) (plift p_numTriples)) (padd he0 (pconst 1)))
        (padd he1 (pconst 1)))
      (psub (padd (pmul (pconst 3) (plift p_numTriples)) (pmul (pconst 2) (padd he1 (pconst 1))))
        (pmul (pconst 2) (padd he0 (pconst 1))))) hdt)).of_eq fun p ↦ ?_
  rw [pItemDiff_def]; split_ifs <;> simp_all

private lemma p_qItem {e dt : ThreeSATInstance × ℕ → ℕ}
    (he : ComputableInPolyTime satIdxEnc unaryUnit e)
    (hdt : ComputableInPolyTime satIdxEnc unaryUnit dt) :
    ComputableInPolyTime satIdxEnc (id : List Bool → List Bool)
      (fun p ↦ encodeUnaryNat (qItem (numVerts p.1) (numTriples p.1)
        (vcls p.1.numVars p.1.clauses.length p.2) p.2 (e p) (dt p))) := by
  have hc2 := piteNat (peq p_vcls (pconst 2)) (pconst 1) (pconst 2)
  have hu1 : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ p.2 + 1) := padd psnd (pconst 1)
  have es : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (e p + 1) ^ 2) :=
    (pmul (padd he (pconst 1)) (padd he (pconst 1))).of_eq fun _ ↦ by ring
  refine (pencNat (ppack (plift p_numVerts) (plift p_numTriples) (pclsVal hc2)
    (psub (pmul (pconst 2) p_V2) p_u1_sq) (psub (pmul (pconst 2) (plift p_numVerts)) hu1)
    (piteNat (plt p_vcls (pconst 2)) (psub (pmul (pconst 3) p_m2) es)
      (padd (pmul (pconst 3) p_m2) (pmul (pconst 2) es)))
    (piteNat (plt p_vcls (pconst 2))
      (psub (pmul (pconst 3) (plift p_numTriples)) (padd he (pconst 1)))
      (padd (pmul (pconst 3) (plift p_numTriples))
        (pmul (pconst 2) (padd he (pconst 1))))) hdt)).of_eq fun p ↦ ?_
  rw [qItem_def]; split_ifs <;> simp_all

private lemma p_ite_vcls0 (a b : ℕ) :
    ComputableInPolyTime satIdxEnc unaryUnit
      (fun p ↦ if vcls p.1.numVars p.1.clauses.length p.2 = 0 then a else b) :=
  ((peq p_vcls (pconst 0)).ite (pconst a) (pconst b)).of_eq fun p ↦ by split_ifs <;> simp_all

private lemma p_vertChunk :
    ComputableInPolyTime satIdxEnc (id : List Bool → List Bool)
      (fun p ↦ (vertChunk p.1 p.2).flatMap encodeUnaryNat) := by
  have htrue := papp (papp (papp (papp (papp (p_pItem0 (p_ite_vcls0 0 1))
    (p_pItem0 (p_ite_vcls0 2 0))) (p_pItemDiff p_ve_e0 p_ve_e1 (p_ite_vcls0 2 0)))
    (p_qItem p_ve_e2 (p_ite_vcls0 2 4))) (p_qItem p_ve_e0 (p_ite_vcls0 2 4)))
    (p_qItem p_ve_e0 (p_ite_vcls0 0 5))
  have hfalse := papp (papp (papp (p_pItem0 (p_ite_vcls0 0 3)) (p_pItem0 (pconst 2)))
    (p_qItem p_ve_e0 (pconst 2))) (p_qItem p_ve_e1 (pconst 2))
  refine (p_ve_flag.ite htrue hfalse).of_eq fun p ↦ ?_
  rw [vertChunk_def]; dsimp only []
  rcases hinfo : (vertEdgeInfo p.1 p.2).1 with _ | _ <;>
    simp [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- Deterministic polynomial-time computability of `threeSATToRestrictedThreePartition` from
`encodeThreeSAT` to `encodeRestrictedThreePartition`. -/
theorem computableInPolyTime_threeSATToRestrictedThreePartition :
    ComputableInPolyTime encodeThreeSAT encodeRestrictedThreePartition
      threeSATToRestrictedThreePartition := by
  have hmcl := computableInPolyTime_numClauses_threeSAT
  have hbody := papp (papp (pencNat (pmul (pconst 12) p_numTriples))
    (p_numTriples.build_flatMap_bool p_lChunk)) (p_numVerts.build_flatMap_bool p_vertChunk)
  refine ((peq hmcl (pconst 0)).ite
    (pconst (encodeRestrictedThreePartition [10, 12, 17])) hbody).of_encode_eq fun Φ ↦ ?_
  have hflat : ∀ (L : List ℕ) (f : ℕ → List ℕ),
      (L.flatMap f).flatMap encodeUnaryNat = L.flatMap (fun i ↦ (f i).flatMap encodeUnaryNat) := by
    intro L f; induction L with
    | nil => rfl
    | cons a L ih => simp only [List.flatMap_cons, List.flatMap_append, ih]
  by_cases hm0 : Φ.clauses.length = 0
  · rw [threeSATToRestrictedThreePartition_eq]
    simp [hm0]
  · have hpos : 0 < Φ.clauses.length := Nat.pos_of_ne_zero hm0
    have hlen := xs_length_eq hpos
    rw [encodeRestrictedThreePartition_def, List.flatMap_cons, hlen,
      threeSATToRestrictedThreePartition_eq]
    simp only [hm0, ↓reduceIte, decide_false, Bool.false_eq_true, List.flatMap_append, hflat,
      List.append_assoc]

/-- Polynomial-time many-one reduction from `threeSATLanguage` to
`restrictedThreePartitionLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_restrictedThreePartition :
    PolyTimeManyOneReducible encodeThreeSAT encodeRestrictedThreePartition
      threeSATLanguage restrictedThreePartitionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToRestrictedThreePartition, computableInPolyTime_threeSATToRestrictedThreePartition,
     fun Φ ↦ (threeSATToRestrictedThreePartition_mem_iff Φ).symm⟩

/-- `restrictedThreePartitionLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeRestrictedThreePartition`. -/
theorem restrictedThreePartitionLanguage_isNPHard :
    IsNPHard encodeRestrictedThreePartition restrictedThreePartitionLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_restrictedThreePartition

/-- `restrictedThreePartitionLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeRestrictedThreePartition`. -/
theorem restrictedThreePartitionLanguage_isNPComplete :
    IsNPComplete encodeRestrictedThreePartition restrictedThreePartitionLanguage :=
  IsNPComplete.of_threeSAT_reducible restrictedThreePartitionLanguage_inNP
    polyTimeManyOneReducible_threeSAT_restrictedThreePartition

/-- $\mathrm{P} = \mathrm{NP}$ collapse characterization for `restrictedThreePartitionLanguage`. -/
theorem inP_restrictedThreePartitionLanguage_iff_eq :
    InP encodeRestrictedThreePartition restrictedThreePartitionLanguage ↔
      {S : Set (List ℕ) | InP encodeRestrictedThreePartition S} =
        {S : Set (List ℕ) | InNP encodeRestrictedThreePartition S} :=
  restrictedThreePartitionLanguage_isNPComplete.inP_iff_eq

/-- Polynomial-time many-one reduction from `threeSATLanguage` to
`fourRestrictedThreePartitionLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_fourRestrictedThreePartition :
    PolyTimeManyOneReducible encodeThreeSAT encodeRestrictedThreePartition
      threeSATLanguage fourRestrictedThreePartitionLanguage :=
  polyTimeManyOneReducible_threeSAT_restrictedThreePartition.trans
    polyTimeManyOneReducible_restrictedThreePartition_fourRestricted

/-- `fourRestrictedThreePartitionLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeRestrictedThreePartition`. -/
theorem fourRestrictedThreePartitionLanguage_isNPHard :
    IsNPHard encodeRestrictedThreePartition fourRestrictedThreePartitionLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_fourRestrictedThreePartition

/-- `fourRestrictedThreePartitionLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeRestrictedThreePartition`. -/
theorem fourRestrictedThreePartitionLanguage_isNPComplete :
    IsNPComplete encodeRestrictedThreePartition fourRestrictedThreePartitionLanguage :=
  IsNPComplete.of_threeSAT_reducible fourRestrictedThreePartitionLanguage_inNP
    polyTimeManyOneReducible_threeSAT_fourRestrictedThreePartition

/-- $\mathrm{P} = \mathrm{NP}$ collapse characterization for
`fourRestrictedThreePartitionLanguage`. -/
theorem inP_fourRestrictedThreePartitionLanguage_iff_eq :
    InP encodeRestrictedThreePartition fourRestrictedThreePartitionLanguage ↔
      {S : Set (List ℕ) | InP encodeRestrictedThreePartition S} =
        {S : Set (List ℕ) | InNP encodeRestrictedThreePartition S} :=
  fourRestrictedThreePartitionLanguage_isNPComplete.inP_iff_eq

end Computability
