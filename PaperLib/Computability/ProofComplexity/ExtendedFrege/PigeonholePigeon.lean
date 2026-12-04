module

public import PaperLib.Computability.ProofComplexity.ExtendedFrege.PigeonholeBase
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cook's `QBF-eFrege` Stage Reduction: Pigeon Clauses

This module proves Step B of Cook's stage reduction (`phpStagePigeon`): given the stage-`s`
invariant and the stage-`(s + 1)` extension variables `lsA`, it derives
`phpPigeonFormula n (s + 1) i`
for every remaining pigeon `i < n - s` without introducing new extension variables, all under
standard Lean axioms.

## Main results

* `PaperLib.PrenexQBF.phpStagePigeon`: derives all stage-`(s + 1)` pigeon formulas from
  stage-`s` formulas and extension definitions.

## References

* S. A. Cook, "A short proof of the pigeon hole principle using extended resolution",
  *ACM SIGACT News* 8(4):28–32, 1976, doi:10.1145/1008335.1008338.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula
open Turing.MultiTapeTM
open Computability.ProofComplexity.ExtendedFrege

private theorem append_clean_chunk {n s : ℕ} {a c : List (Formula ℕ × QBFeFregeStep)}
    (hva : ∀ e ∈ a, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n))
    (hsa : ∀ e ∈ a, formulaSize e.1 ≤ phpSizeBound n)
    (hnua : ∀ e ∈ a, ∀ i u b, e.2 ≠ .univRed i u b)
    (hela : ∀ e ∈ a, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1)
    (hc : ∀ e ∈ c, (∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      formulaSize e.1 ≤ phpSizeBound n ∧ (∀ i u b, e.2 ≠ .univRed i u b) ∧
      (∀ x lv θ, e.2 ≠ .ext x lv θ)) :
    (∀ e ∈ a ++ c, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
    (∀ e ∈ a ++ c, formulaSize e.1 ≤ phpSizeBound n) ∧
    (∀ e ∈ a ++ c, ∀ i u b, e.2 ≠ .univRed i u b) ∧
    (∀ e ∈ a ++ c, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
    extVarsBefore (a ++ c) (a ++ c).length = extVarsBefore a a.length :=
  ⟨fun e he ↦ (List.mem_append.1 he).elim (hva e) fun h ↦ (hc e h).1,
   fun e he ↦ (List.mem_append.1 he).elim (hsa e) fun h ↦ (hc e h).2.1,
   fun e he ↦ (List.mem_append.1 he).elim (hnua e) fun h ↦ (hc e h).2.2.1,
   fun e he x lv θ hst ↦ (List.mem_append.1 he).elim (fun h ↦ hela e h x lv θ hst)
     fun h ↦ absurd hst ((hc e h).2.2.2 x lv θ),
   extVarsBefore_append_of_no_ext (fun e he ↦ (hc e he).2.2.2)⟩

private theorem stageVar_lt_succ {n s i j : ℕ} (hi : i < n + 1) (hj : j < n) :
    stageVar n s i j < (s + 2) * ((n + 1) * n) :=
  (stageVar_lt (n := n) (s := s) hi hj).trans
    (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.succ_pos n) (by omega)))

private theorem clean_lift_of_bound {n s : ℕ} {Γ : List (Formula ℕ)}
    (hΓV : ∀ v ∈ formulaVars (imps Γ .falsum), v < (s + 2) * ((n + 1) * n))
    (hΓSz : formulaSize (imps Γ .falsum) ≤ 4 * (n + 1) + 5)
    (φ : Formula ℕ) (idx off : ℕ)
    (hφV : ∀ v ∈ formulaVars φ, v < (s + 2) * ((n + 1) * n))
    (hφS : formulaSize φ ≤ 4 * (n + 1) + 20) :
    ∀ e ∈ chunkImpsLift Γ φ idx off,
      (∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      formulaSize e.1 ≤ phpSizeBound n ∧ (∀ i' u b, e.2 ≠ .univRed i' u b) ∧
      (∀ x lv θ, e.2 ≠ .ext x lv θ) := fun e he ↦ by
  obtain ⟨hv, hsz⟩ := formulaVars_chunkImpsLift he
  obtain ⟨hnu, hne⟩ := step_clean_chunkImpsLift he
  refine ⟨fun v h ↦ ?_, ?_, hnu, hne⟩
  · have := hv v h; rw [formulaVars_imps] at this
    rcases List.mem_append.1 this with hL | hR
    · exact hΓV v (by rw [formulaVars_imps]; exact List.mem_append_left _ hL)
    · exact hφV v hR
  · rw [formulaSize_imps] at hsz hΓSz; simp only [formulaSize_falsum] at hΓSz
    exact (by omega : formulaSize e.1 ≤ 1200 * (n + 1) + 1200).trans (phpSizeBound_ge_1200 n)

private theorem clean_mp_of_bound {n s : ℕ} {Γ : List (Formula ℕ)}
    (hΓV : ∀ v ∈ formulaVars (imps Γ .falsum), v < (s + 2) * ((n + 1) * n))
    (hΓSz : formulaSize (imps Γ .falsum) ≤ 4 * (n + 1) + 5)
    (φ ψ : Formula ℕ) (i1 i2 off : ℕ)
    (hφV : ∀ v ∈ formulaVars φ, v < (s + 2) * ((n + 1) * n))
    (hψV : ∀ v ∈ formulaVars ψ, v < (s + 2) * ((n + 1) * n))
    (hφS : formulaSize φ ≤ 25) (hψS : formulaSize ψ ≤ 25) :
    ∀ e ∈ chunkImpsMp Γ φ ψ i1 i2 off,
      (∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      formulaSize e.1 ≤ phpSizeBound n ∧ (∀ i' u b, e.2 ≠ .univRed i' u b) ∧
      (∀ x lv θ, e.2 ≠ .ext x lv θ) := fun e he ↦ by
  obtain ⟨hv, hsz⟩ := formulaVars_chunkImpsMp he
  obtain ⟨hnu, hne⟩ := step_clean_chunkImpsMp he
  refine ⟨fun v h ↦ ?_, ?_, hnu, hne⟩
  · have := hv v h; rw [formulaVars_imps] at this
    rcases List.mem_append.1 this with hL | hR
    · exact hΓV v (by rw [formulaVars_imps]; exact List.mem_append_left _ hL)
    · simp only [formulaVars_imp, List.mem_append] at hR
      exact hR.elim (hφV v) (hψV v)
  · rw [formulaSize_imps] at hsz hΓSz
    simp only [formulaSize_imp, formulaSize_falsum] at hsz hΓSz
    exact (by omega : formulaSize e.1 ≤ 1200 * (n + 1) + 1200).trans (phpSizeBound_ge_1200 n)

/-- Step B.1: for a fixed pigeon `i < n - s`, derive `imps Δ (¬bF)` where `bF = stageVar n s i m'`.
-/
private theorem phpStagePigeon_negB {n s i : ℕ} (hs : s < n) (hiM : i < n - s)
    {ls cur : List (Formula ℕ × QBFeFregeStep)}
    (hSt : PHPStageState n s ls)
    (hdC : IsQBFeFregeDeriv (phpPCNF n) cur)
    (hvC : ∀ e ∈ cur, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n))
    (hsC : ∀ e ∈ cur, formulaSize e.1 ≤ phpSizeBound n)
    (hnuC : ∀ e ∈ cur, ∀ i' u b, e.2 ≠ .univRed i' u b)
    (helC : ∀ e ∈ cur, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1)
    (hcurExt : ∃ ext, cur = ls ++ ext)
    (hExtIdx : ∀ j < n - s - 1, ∃ idx < cur.length,
      (cur.getD idx (.falsum, .hyp 0)).1 =
        formulaIff (.atom (stageVar n (s + 1) i j))
          (.or (.atom (stageVar n s i j))
            (.and (.atom (stageVar n s i (n - s - 1))) (.atom (stageVar n s (n - s) j))))) :
    let m := n - s
    let m' := m - 1
    let Δ : List (Formula ℕ) :=
      (List.range m').map fun j ↦ Proposition.neg (.atom (stageVar n (s + 1) i j))
    let bF : Formula ℕ := .atom (stageVar n s i m')
    ∃ c6,
      IsQBFeFregeDeriv (phpPCNF n) c6 ∧
      (∀ e ∈ c6, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      (∀ e ∈ c6, formulaSize e.1 ≤ phpSizeBound n) ∧
      (∀ e ∈ c6, ∀ i' u b, e.2 ≠ .univRed i' u b) ∧
      (∀ e ∈ c6, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
      extVarsBefore c6 c6.length = extVarsBefore cur cur.length ∧
      (∃ ext, c6 = cur ++ ext) ∧
      (c6.getD (c6.length - 1) (.falsum, .hyp 0)).1 = imps Δ (Proposition.neg bF) ∧
      c6.length ≤ cur.length + m' * (50 * (n + 1) + 90 + phpMaxSchemaLen) +
        m * (7 + 10 * (m' + 1)) + 30 * (n + 1) + 40 := by
  set m := n - s
  have hmPos : 1 ≤ m := by omega
  set m' := m - 1
  have hmEq : m = m' + 1 := by omega
  let Δ : List (Formula ℕ) :=
    (List.range m').map fun j ↦ Proposition.neg (.atom (stageVar n (s + 1) i j))
  let bF : Formula ℕ := .atom (stageVar n s i m')
  let Δb : List (Formula ℕ) := Δ ++ [bF]
  have hΔlen : Δ.length = m' := by simp [Δ]
  have hΔbl : Δb.length = m' + 1 := by simp [Δb, hΔlen]
  have hΔV : ∀ f ∈ Δ, ∀ v ∈ formulaVars f, v < (s + 2) * ((n + 1) * n) := fun f hf v hv ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
    simp only [List.mem_range] at hj
    simp only [formulaVars_neg, formulaVars_atom, List.mem_singleton] at hv
    subst hv; exact stageVar_lt (n := n) (by omega) (by omega)
  have hΔSz : formulaSize (imps Δ .falsum) ≤ 4 * m' + 1 := by
    rw [formulaSize_imps, hΔlen]
    have hsum : (Δ.map formulaSize).sum = 3 * m' := by
      simpa [Δ] using sum_neg_stageVar n (s + 1) i m'
    rw [hsum]; simp only [formulaSize_falsum]; omega
  have hbV : ∀ v ∈ formulaVars bF, v < (s + 2) * ((n + 1) * n) := fun v hv ↦ by
    simp only [bF, formulaVars_atom, List.mem_singleton] at hv
    subst hv; exact stageVar_lt_succ (by omega) (by omega)
  have hΔbV : ∀ v ∈ formulaVars (imps Δb .falsum), v < (s + 2) * ((n + 1) * n) := fun v hv ↦ by
    rw [formulaVars_imps] at hv
    rcases List.mem_append.1 hv with hL | hR
    · obtain ⟨f, hf, hvf⟩ := List.mem_flatMap.1 hL
      rcases List.mem_append.1 hf with h1' | h2'
      · exact hΔV f h1' v hvf
      · simp only [List.mem_singleton] at h2'; subst h2'; exact hbV v hvf
    · simp at hR
  have hΔbSz : formulaSize (imps Δb .falsum) ≤ 4 * m' + 3 := by
    have h1' : formulaSize (imps Δb .falsum) = formulaSize (imps Δ (.imp bF .falsum)) := by
      simp [Δb, imps_append]
    rw [h1', formulaSize_imps]; rw [formulaSize_imps] at hΔSz
    simp only [bF, formulaSize_imp, formulaSize_atom, formulaSize_falsum] at hΔSz ⊢; omega
  have hΔbSz' : formulaSize (imps Δb .falsum) ≤ 4 * (n + 1) + 5 := by omega
  have hMemΔb : ∀ (idx : ℕ) (off : ℕ), idx < Δb.length →
      ∀ e ∈ chunkImpsMem Δb idx off,
        (∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
        formulaSize e.1 ≤ phpSizeBound n ∧ (∀ i' u b, e.2 ≠ .univRed i' u b) ∧
        (∀ x lv θ, e.2 ≠ .ext x lv θ) := fun idx off hidx e he ↦ by
    obtain ⟨hv, hsz⟩ := formulaVars_chunkImpsMem hidx he
    obtain ⟨hnu, hne⟩ := step_clean_chunkImpsMem he
    have hszG : formulaSize (Δb.getD idx .falsum) ≤ 3 := by
      rw [List.getD_eq_getElem _ _ hidx]
      rcases List.mem_append.1 (List.getElem_mem hidx) with h1' | h2'
      · obtain ⟨r, _, hreq⟩ := List.mem_map.1 h1'; rw [← hreq]; simp
      · simp only [List.mem_singleton] at h2'; rw [h2']; simp [bF]
    refine ⟨fun v h ↦ hΔbV v (hv v h), ?_, hnu, hne⟩
    exact (by omega : formulaSize e.1 ≤ 1200 * (n + 1) + 1200).trans (phpSizeBound_ge_1200 n)
  -- Build `imps Δb (¬stageVar n s m j)` for `j < m'`.
  have hNegC_loop : ∀ t ≤ m', ∃ c1,
      IsQBFeFregeDeriv (phpPCNF n) c1 ∧
      (∀ e ∈ c1, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      (∀ e ∈ c1, formulaSize e.1 ≤ phpSizeBound n) ∧
      (∀ e ∈ c1, ∀ i' u b, e.2 ≠ .univRed i' u b) ∧
      (∀ e ∈ c1, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
      extVarsBefore c1 c1.length = extVarsBefore cur cur.length ∧
      (∃ ext, c1 = cur ++ ext) ∧
      (∀ j < t, ∃ idx < c1.length,
        (c1.getD idx (.falsum, .hyp 0)).1 =
          imps Δb (Proposition.neg (.atom (stageVar n s m j)))) ∧
      c1.length ≤ cur.length + t * (50 * (n + 1) + 90 + phpMaxSchemaLen) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨cur, hdC, hvC, hsC, hnuC, helC, rfl, ⟨[], by simp⟩, fun _ h ↦ by omega, by simp⟩
    | succ j ihj =>
      obtain ⟨u0, hdu0, hvu0, hsu0, hnuu0, helu0, hExtu0, ⟨extu0, hu0Eq⟩, hPrevJ, hlenu0⟩ :=
        ihj (Nat.le_of_succ_le ht)
      have hjM' : j < m' := ht
      obtain ⟨iDef0, hiDef0, hDef0⟩ := hExtIdx j hjM'
      have hiDef : iDef0 < u0.length ∧
          (u0.getD iDef0 (.falsum, .hyp 0)).1 =
            formulaIff (.atom (stageVar n (s + 1) i j))
              (.or (.atom (stageVar n s i j)) (.and bF (.atom (stageVar n s m j)))) :=
        ⟨by rw [hu0Eq]; simp; omega, by rw [hu0Eq, getD_append_left hiDef0]; exact hDef0⟩
      set eJ : Formula ℕ := .atom (stageVar n (s + 1) i j)
      set aJ : Formula ℕ := .atom (stageVar n s i j)
      set cJ : Formula ℕ := .atom (stageVar n s m j)
      obtain ⟨hd1, h1, hv1, hs1, hnu1, hel1, hExt1⟩ :=
        append_instSchema_php (s := s + 1) hdu0 checkSchemaB_schemaExtNeg2 ![eJ, aJ, bF, cJ]
          (fun r ↦ by
            fin_cases r <;> intro v hv
            · have hv' : v = stageVar n (s + 1) i j := by simpa [eJ] using hv
              subst hv'; exact stageVar_lt (n := n) (by omega) (by omega)
            · have hv' : v = stageVar n s i j := by simpa [aJ] using hv
              subst hv'; exact stageVar_lt_succ (by omega) (by omega)
            · have hv' : v = stageVar n s i m' := by simpa [bF] using hv
              subst hv'; exact stageVar_lt_succ (by omega) (by omega)
            · have hv' : v = stageVar n s m j := by simpa [cJ] using hv
              subst hv'; exact stageVar_lt_succ (by omega) (by omega))
          (fun r ↦ by fin_cases r <;> simp [eJ, aJ, bF, cJ])
          phpTok_schemaExtNeg2_le
      simp only [SchemaFormula.inst_imp, SchemaFormula.inst_iff, SchemaFormula.inst_or,
        SchemaFormula.inst_and, SchemaFormula.inst_neg, SchemaFormula.inst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h1
      set u1 := u0 ++ instSchema schemaExtNeg2 ![eJ, aJ, bF, cJ] u0.length
      obtain ⟨hd2, hlen2, hi2, h2⟩ := isQBFeFregeDeriv_append_chunkImpsLift hd1 Δb _
        (show u1.length - 1 < u1.length by simp [u1]; omega) h1
      set u2 := u1 ++ chunkImpsLift Δb _ (u1.length - 1) u1.length
      have hiDefU1 : iDef0 < u1.length := by simp [u1]; omega
      have hiDefU2 : iDef0 < u2.length := by simp [u2, u1]; omega
      obtain ⟨hd3, hlen3, hi3, h3⟩ := isQBFeFregeDeriv_append_chunkImpsLift hd2 Δb
        (formulaIff eJ (.or aJ (.and bF cJ))) hiDefU2
        (by rw [getD_append_left hiDefU1, getD_append_left hiDef.1]; exact hiDef.2)
      set u3 := u2 ++ chunkImpsLift Δb _ iDef0 u2.length
      obtain ⟨hd4, hlen4, h4⟩ := isQBFeFregeDeriv_append_chunkImpsMp hd3 Δb _ _
        (show chunkImpsLiftIdx Δb (u1.length - 1) u1.length < u3.length by simp [u3]; omega)
        hi3 (by rw [getD_append_left hi2]; exact h2) h3
      set u4 := u3 ++ chunkImpsMp Δb _ _ _ _ u3.length
      have hjΔb : j < Δb.length := by simp [Δb, hΔlen]; omega
      obtain ⟨hd5, _, h5⟩ := isQBFeFregeDeriv_append_chunkImpsMem hd4 Δb hjΔb
      have hΔbJ : Δb[j] = Proposition.neg eJ := by
        simp [Δb, Δ, List.getElem_append_left (show j < Δ.length by simp [Δ, hjM']), eJ]
      rw [hΔbJ] at h5
      set u5 := u4 ++ chunkImpsMem Δb j u4.length
      obtain ⟨hd6, hlen6, h6⟩ := isQBFeFregeDeriv_append_chunkImpsMp hd5 Δb _ _
        (show u4.length - 1 < u5.length by simp [u5, u4]; omega)
        (show u5.length - 1 < u5.length by simp [u5]; omega)
        (by rw [getD_append_left (by simp [u4]; omega)]; exact h4) h5
      set u6 := u5 ++ chunkImpsMp Δb _ _ _ _ u5.length
      have hm'Δb : m' < Δb.length := by simp [Δb, hΔlen]
      obtain ⟨hd7, _, h7⟩ := isQBFeFregeDeriv_append_chunkImpsMem hd6 Δb hm'Δb
      have hΔbM' : Δb[m'] = bF := by simp [Δb, hΔlen]
      rw [hΔbM'] at h7
      set u7 := u6 ++ chunkImpsMem Δb m' u6.length
      obtain ⟨hd8, hlen8, h8⟩ := isQBFeFregeDeriv_append_chunkImpsMp hd7 Δb _ _
        (show u6.length - 1 < u7.length by simp [u7, u6]; omega)
        (show u7.length - 1 < u7.length by simp [u7]; omega)
        (by rw [getD_append_left (by simp [u6]; omega)]; exact h6) h7
      set u8 := u7 ++ chunkImpsMp Δb _ _ _ _ u7.length
      have hV4 : ∀ v ∈ formulaVars (Proposition.neg eJ), v < (s + 2) * ((n + 1) * n) := by
        intro v hv
        have hv' : v = stageVar n (s + 1) i j := by simpa [eJ] using hv
        subst hv'; exact stageVar_lt (n := n) (by omega) (by omega)
      have hVc : ∀ v ∈ formulaVars (Proposition.neg cJ), v < (s + 2) * ((n + 1) * n) := by
        intro v hv
        have hv' : v = stageVar n s m j := by simpa [cJ] using hv
        subst hv'; exact stageVar_lt_succ (by omega) (by omega)
      have hVbc : ∀ v ∈ formulaVars (.imp bF (Proposition.neg cJ)),
          v < (s + 2) * ((n + 1) * n) := fun v hv ↦ by
        rw [formulaVars_imp, List.mem_append] at hv
        exact hv.elim (hbV v) (hVc v)
      have hVebc : ∀ v ∈ formulaVars (.imp (Proposition.neg eJ) (.imp bF (Proposition.neg cJ))),
          v < (s + 2) * ((n + 1) * n) := fun v hv ↦ by
        rw [formulaVars_imp, List.mem_append] at hv
        exact hv.elim (hV4 v) (hVbc v)
      have hVdef : ∀ v ∈ formulaVars (formulaIff eJ (.or aJ (.and bF cJ))),
          v < (s + 2) * ((n + 1) * n) := fun v hv ↦ by
        have hVa : ∀ v ∈ formulaVars aJ, v < (s + 2) * ((n + 1) * n) := fun v h ↦ by
          have hv' : v = stageVar n s i j := by simpa [aJ] using h
          subst hv'; exact stageVar_lt_succ (by omega) (by omega)
        simp only [formulaVars_formulaIff, formulaVars_or, formulaVars_and, List.mem_append] at hv
        rcases hv with ((h | (h | h | h)) | ((h | h | h) | h)) <;>
          first
          | exact hV4 v (by simpa using h)
          | exact hVa v h
          | exact hbV v h
          | exact hVc v (by simpa using h)
      have hvU1 : ∀ e ∈ u1, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n) := fun e he ↦
        (List.mem_append.1 he).elim (hvu0 e) (hv1 e)
      have hsU1 : ∀ e ∈ u1, formulaSize e.1 ≤ phpSizeBound n := fun e he ↦
        (List.mem_append.1 he).elim (hsu0 e) (hs1 e)
      have hnuU1 : ∀ e ∈ u1, ∀ i' u b, e.2 ≠ .univRed i' u b := fun e he ↦
        (List.mem_append.1 he).elim (hnuu0 e) (hnu1 e)
      have helU1 : ∀ e ∈ u1, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1 := fun e he ↦
        (List.mem_append.1 he).elim (helu0 e) (hel1 e)
      have ⟨hvU2, hsU2, hnuU2, helU2, hExt2⟩ := append_clean_chunk hvU1 hsU1 hnuU1 helU1
        (clean_lift_of_bound hΔbV hΔbSz'
          (.imp (formulaIff eJ (.or aJ (.and bF cJ)))
            (.imp (Proposition.neg eJ) (.imp bF (Proposition.neg cJ))))
          (u1.length - 1) u1.length (fun v hv ↦ by
            rw [formulaVars_imp, List.mem_append] at hv
            exact hv.elim (hVdef v) (hVebc v))
          (by simp [eJ, aJ, bF, cJ]; omega))
      have ⟨hvU3, hsU3, hnuU3, helU3, hExt3⟩ := append_clean_chunk hvU2 hsU2 hnuU2 helU2
        (clean_lift_of_bound hΔbV hΔbSz' (formulaIff eJ (.or aJ (.and bF cJ))) iDef0 u2.length
          hVdef (by simp [eJ, aJ, bF, cJ]))
      have ⟨hvU4, hsU4, hnuU4, helU4, hExt4⟩ := append_clean_chunk hvU3 hsU3 hnuU3 helU3
        (clean_mp_of_bound hΔbV hΔbSz' (formulaIff eJ (.or aJ (.and bF cJ)))
          (.imp (Proposition.neg eJ) (.imp bF (Proposition.neg cJ)))
          (chunkImpsLiftIdx Δb (u1.length - 1) u1.length)
          (chunkImpsLiftIdx Δb iDef0 u2.length) u3.length hVdef hVebc
          (by simp [eJ, aJ, bF, cJ])
          (by simp [eJ, bF, cJ]))
      have ⟨hvU5, hsU5, hnuU5, helU5, hExt5⟩ := append_clean_chunk hvU4 hsU4 hnuU4 helU4
        (hMemΔb j u4.length hjΔb)
      have ⟨hvU6, hsU6, hnuU6, helU6, hExt6⟩ := append_clean_chunk hvU5 hsU5 hnuU5 helU5
        (clean_mp_of_bound hΔbV hΔbSz' (Proposition.neg eJ) (.imp bF (Proposition.neg cJ))
          (u4.length - 1) (u5.length - 1) u5.length hV4 hVbc
          (by simp [eJ]) (by simp [bF, cJ]))
      have ⟨hvU7, hsU7, hnuU7, helU7, hExt7⟩ := append_clean_chunk hvU6 hsU6 hnuU6 helU6
        (hMemΔb m' u6.length hm'Δb)
      have ⟨hvU8, hsU8, hnuU8, helU8, hExt8⟩ := append_clean_chunk hvU7 hsU7 hnuU7 helU7
        (clean_mp_of_bound hΔbV hΔbSz' bF (Proposition.neg cJ) (u6.length - 1) (u7.length - 1)
          u7.length hbV hVc (by simp [bF]) (by simp [cJ]))
      have hScLen : (instSchema schemaExtNeg2 ![eJ, aJ, bF, cJ] u0.length).length ≤
          phpMaxSchemaLen := length_instSchema_schemaExtNeg2_le _ _
      have hlenU8 : u8.length ≤
          cur.length + (j + 1) * (50 * (n + 1) + 90 + phpMaxSchemaLen) := by
        have hu1l : u1.length ≤ u0.length + phpMaxSchemaLen := by
          rw [List.length_append]; exact Nat.add_le_add_left hScLen _
        have hu2l : u2.length = u1.length + 2 * Δb.length := by rw [List.length_append, hlen2]
        have hu3l : u3.length = u2.length + 2 * Δb.length := by rw [List.length_append, hlen3]
        have hu4l : u4.length = u3.length + (7 + 10 * Δb.length) := by
          rw [List.length_append, hlen4]
        have hu5l : u5.length ≤ u4.length + (5 + 8 * Δb.length) := by
          rw [List.length_append]; exact Nat.add_le_add_left (length_chunkImpsMem_le _ _ _) _
        have hu6l : u6.length = u5.length + (7 + 10 * Δb.length) := by
          rw [List.length_append, hlen6]
        have hu7l : u7.length ≤ u6.length + (5 + 8 * Δb.length) := by
          rw [List.length_append]; exact Nat.add_le_add_left (length_chunkImpsMem_le _ _ _) _
        have hu8l : u8.length = u7.length + (7 + 10 * Δb.length) := by
          rw [List.length_append, hlen8]
        simp only [Nat.add_mul, Nat.one_mul] at hlenu0 ⊢
        omega
      refine ⟨u8, hd8, hvU8, hsU8, hnuU8, helU8,
        hExt8.trans (hExt7.trans (hExt6.trans (hExt5.trans (hExt4.trans (hExt3.trans
          (hExt2.trans (hExt1.trans hExtu0))))))),
        by simp only [u8, u7, u6, u5, u4, u3, u2, u1, hu0Eq, List.append_assoc]; exact ⟨_, rfl⟩,
        fun r hr ↦ ?_, hlenU8⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
      · obtain ⟨idx, hidx, hg⟩ := hPrevJ r hlt
        have hsubL : ∃ ext, u8 = u0 ++ ext := by
          simp only [u8, u7, u6, u5, u4, u3, u2, u1, List.append_assoc]; exact ⟨_, rfl⟩
        obtain ⟨ext, hex⟩ := hsubL
        exact ⟨idx, by rw [hex]; simp; omega, by rw [hex, getD_append_left hidx]; exact hg⟩
      · exact ⟨u8.length - 1, by simp [u8]; omega, h8⟩
  obtain ⟨c1, hdc1, hvc1, hsc1, hnuc1, helc1, hExtc1, ⟨extc1, hc1Eq⟩, hNegC, hlenc1⟩ :=
    hNegC_loop m' le_rfl
  -- Derive `imps Δb (¬stageVar n s m m')` from `H(s, i, m, m') : bF → ¬c_{m'}`.
  obtain ⟨iH0, hiH0, hH0⟩ := hSt.hole i m m' hiM (by omega) (by omega)
  have hiH : iH0 < c1.length ∧
      (c1.getD iH0 (.falsum, .hyp 0)).1 =
        .imp bF (Proposition.neg (.atom (stageVar n s m m'))) := by
    obtain ⟨extCur, hcurEq⟩ := hcurExt
    have hsub : ∃ ext, c1 = ls ++ ext := by
      simp only [hc1Eq, hcurEq, List.append_assoc]; exact ⟨_, rfl⟩
    obtain ⟨ext, hex⟩ := hsub
    exact ⟨by rw [hex]; simp; omega, by rw [hex, getD_append_left hiH0]; exact hH0⟩
  obtain ⟨hdL1, hlenL1, hiL1, hL1⟩ := isQBFeFregeDeriv_append_chunkImpsLift hdc1 Δb _ hiH.1 hiH.2
  set c2 := c1 ++ chunkImpsLift Δb _ iH0 c1.length
  have hm'Δb : m' < Δb.length := by simp [Δb, hΔlen]
  obtain ⟨hdM1, _, hM1⟩ := isQBFeFregeDeriv_append_chunkImpsMem hdL1 Δb hm'Δb
  have hΔbM' : Δb[m'] = bF := by simp [Δb, hΔlen]
  rw [hΔbM'] at hM1
  set c3 := c2 ++ chunkImpsMem Δb m' c2.length
  obtain ⟨hdMp1, hlenMp1, hMp1⟩ := isQBFeFregeDeriv_append_chunkImpsMp hdM1 Δb _ _
    (show chunkImpsLiftIdx Δb iH0 c1.length < c3.length by simp [c3]; omega)
    (show c3.length - 1 < c3.length by simp [c3]; omega)
    (by rw [getD_append_left hiL1]; exact hL1) hM1
  set c4 := c3 ++ chunkImpsMp Δb _ _ _ _ c3.length
  -- Detach all `m = m' + 1` antecedents of `P(s, m)` from lifted `P(s, m)`.
  obtain ⟨iPm0, hiPm0, hPm0⟩ := hSt.pigeon m (by omega)
  have hiPm : iPm0 < c4.length ∧ (c4.getD iPm0 (.falsum, .hyp 0)).1 = phpPigeonFormula n s m := by
    obtain ⟨extCur, hcurEq⟩ := hcurExt
    have hsub : ∃ ext, c4 = ls ++ ext := by
      simp only [c4, c3, c2, hc1Eq, hcurEq, List.append_assoc]; exact ⟨_, rfl⟩
    obtain ⟨ext, hex⟩ := hsub
    exact ⟨by rw [hex]; simp; omega, by rw [hex, getD_append_left hiPm0]; exact hPm0⟩
  obtain ⟨hdL2, hlenL2, hiL2, hL2⟩ := isQBFeFregeDeriv_append_chunkImpsLift hdMp1 Δb _ hiPm.1 hiPm.2
  set c5 := c4 ++ chunkImpsLift Δb _ iPm0 c4.length
  have hArgsPm : ∃ (args : List ℕ) (hlen : args.length = m),
      ∀ (j : ℕ) (hj : j < m),
        args[j]'(hlen ▸ hj) < c5.length ∧
        (c5.getD (args[j]'(hlen ▸ hj)) (.falsum, .hyp 0)).1 =
          imps Δb (Proposition.neg (.atom (stageVar n s m j))) := by
    have hchoose : ∀ j < m, ∃ idx < c5.length,
        (c5.getD idx (.falsum, .hyp 0)).1 =
          imps Δb (Proposition.neg (.atom (stageVar n s m j))) := fun j hj ↦ by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (hmEq ▸ hj)) with hlt | rfl
      · obtain ⟨idx, hidx, hg⟩ := hNegC j hlt
        have hsub : ∃ ext, c5 = c1 ++ ext := by
          simp only [c5, c4, c3, c2, List.append_assoc]; exact ⟨_, rfl⟩
        obtain ⟨ext, hex⟩ := hsub
        exact ⟨idx, by rw [hex]; simp; omega, by rw [hex, getD_append_left hidx]; exact hg⟩
      · exact ⟨c4.length - 1, by simp [c5, c4]; omega, by
          rw [getD_append_left (by simp [c4]; omega)]; exact hMp1⟩
    choose fn hfn using hchoose
    refine ⟨(List.range m).attach.map fun p ↦ fn p.1 (List.mem_range.1 p.2), by simp,
      fun j hj ↦ ?_⟩
    simp only [List.getElem_map, List.getElem_attach, List.getElem_range]
    exact hfn j hj
  obtain ⟨argsPm, hargsPmLen, hargsPm⟩ := hArgsPm
  obtain ⟨hdE1, hlenE1, _, hE1⟩ := isQBFeFregeDeriv_append_chunkImpsElim (args := argsPm) hdL2 Δb
    ((List.range m).map fun j ↦ Proposition.neg (.atom (stageVar n s m j))) .falsum
    (by simp [hargsPmLen]) hiL2 hL2 (fun j hj ↦ by
      simp only [List.length_map, List.length_range] at hj
      simpa [List.getElem_map, List.getElem_range] using hargsPm j hj)
  set c6 := c5 ++ chunkImpsElim Δb _ .falsum _ argsPm c5.length
  have hNegB : (c6.getD (c6.length - 1) (.falsum, .hyp 0)).1 = imps Δ (Proposition.neg bF) := by
    have hidxEq : chunkImpsElimIdx Δb
        ((List.range m).map fun j ↦ Proposition.neg (.atom (stageVar n s m j)))
        (chunkImpsLiftIdx Δb iPm0 c4.length) c5.length = c6.length - 1 := by
      obtain ⟨a, t, hct⟩ := List.exists_cons_of_ne_nil (show ((List.range m).map fun j ↦
          Proposition.neg (.atom (stageVar n s m j))) ≠ [] by simp [hmEq])
      simp only [c6, List.length_append]
      rw [hlenE1, hct, chunkImpsElimIdx_cons]; simp
    rw [← hidxEq, hE1]; simp only [Δb, imps_append, imps_cons, imps_nil]; rfl
  have hVcm' : ∀ v ∈ formulaVars (Proposition.neg (.atom (stageVar n s m m'))),
      v < (s + 2) * ((n + 1) * n) := fun v hv ↦ by
    simp only [formulaVars_neg, formulaVars_atom, List.mem_singleton] at hv
    subst hv; exact stageVar_lt_succ (by omega) (by omega)
  have ⟨hv2, hs2, hnu2, hel2, hExt2⟩ := append_clean_chunk hvc1 hsc1 hnuc1 helc1
    (clean_lift_of_bound hΔbV hΔbSz' (.imp bF (Proposition.neg (.atom (stageVar n s m m'))))
      iH0 c1.length (fun v hv ↦ by
        rw [formulaVars_imp, List.mem_append] at hv
        exact hv.elim (hbV v) (hVcm' v))
      (by simp [bF]))
  have ⟨hv3, hs3, hnu3, hel3, hExt3⟩ := append_clean_chunk hv2 hs2 hnu2 hel2
    (hMemΔb m' c2.length hm'Δb)
  have ⟨hv4, hs4, hnu4, hel4, hExt4⟩ := append_clean_chunk hv3 hs3 hnu3 hel3
    (clean_mp_of_bound hΔbV hΔbSz' bF (Proposition.neg (.atom (stageVar n s m m')))
      (chunkImpsLiftIdx Δb iH0 c1.length) (c3.length - 1) c3.length hbV hVcm'
      (by simp [bF]) (by simp))
  have ⟨hv5, hs5, hnu5, hel5, hExt5⟩ := append_clean_chunk hv4 hs4 hnu4 hel4
    (clean_lift_of_bound hΔbV hΔbSz' (phpPigeonFormula n s m) iPm0 c4.length
      (formulaVars_phpPigeonFormula (by omega))
      ((formulaSize_phpPigeonFormula n s m).trans (by omega)))
  have hc6Chunk : ∀ e ∈ chunkImpsElim Δb
      ((List.range m).map fun j ↦ Proposition.neg (.atom (stageVar n s m j))) .falsum
      (chunkImpsLiftIdx Δb iPm0 c4.length) argsPm c5.length,
      (∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      formulaSize e.1 ≤ phpSizeBound n ∧ (∀ i' u b, e.2 ≠ .univRed i' u b) ∧
      (∀ x lv θ, e.2 ≠ .ext x lv θ) := fun e he ↦ by
    obtain ⟨hv, hsz⟩ := formulaVars_chunkImpsElim he
    obtain ⟨hnu, hne⟩ := step_clean_chunkImpsElim he
    have hPmSz := formulaSize_phpPigeonFormula n s m
    refine ⟨fun v h ↦ ?_, ?_, hnu, hne⟩
    · have := hv v h; rw [formulaVars_imps] at this
      rcases List.mem_append.1 this with hL | hR
      · exact hΔbV v (by rw [formulaVars_imps]; exact List.mem_append_left _ hL)
      · exact formulaVars_phpPigeonFormula (i := m) (by omega) v hR
    · rw [formulaSize_imps] at hsz hΔbSz
      have hPmSz' : formulaSize (imps ((List.range m).map fun j ↦
          Proposition.neg (.atom (stageVar n s m j))) .falsum) ≤ 4 * m + 1 := hPmSz
      simp only [formulaSize_falsum] at hΔbSz
      exact (by omega : formulaSize e.1 ≤ 1200 * (n + 1) + 1200).trans (phpSizeBound_ge_1200 n)
  have ⟨hv6, hs6, hnu6, hel6, hExt6⟩ := append_clean_chunk hv5 hs5 hnu5 hel5 hc6Chunk
  have hlenC6 : c6.length ≤ cur.length + m' * (50 * (n + 1) + 90 + phpMaxSchemaLen) +
      m * (7 + 10 * (m' + 1)) + 30 * (n + 1) + 40 := by
    have hc2l : c2.length = c1.length + 2 * Δb.length := by rw [List.length_append, hlenL1]
    have hc3l : c3.length ≤ c2.length + (5 + 8 * Δb.length) := by
      rw [List.length_append]; exact Nat.add_le_add_left (length_chunkImpsMem_le _ _ _) _
    have hc4l : c4.length = c3.length + (7 + 10 * Δb.length) := by rw [List.length_append, hlenMp1]
    have hc5l : c5.length = c4.length + 2 * Δb.length := by rw [List.length_append, hlenL2]
    have hc6l : c6.length ≤ c5.length + m * (7 + 10 * Δb.length) := by
      rw [List.length_append]; refine Nat.add_le_add_left ?_ _
      simpa using length_chunkImpsElim_le Δb ((List.range m).map fun j ↦
        Proposition.neg (.atom (stageVar n s m j))) .falsum
        (chunkImpsLiftIdx Δb iPm0 c4.length) argsPm c5.length
    rw [hΔbl] at hc2l hc3l hc4l hc5l hc6l
    omega
  refine ⟨c6, hdE1, hv6, hs6, hnu6, hel6,
    hExt6.trans (hExt5.trans (hExt4.trans (hExt3.trans (hExt2.trans hExtc1)))),
    by simp only [c6, c5, c4, c3, c2, hc1Eq, List.append_assoc]; exact ⟨_, rfl⟩,
    hNegB, hlenC6⟩

/-- Step B.2: for a fixed pigeon `i < n - s`, derive `phpPigeonFormula n (s + 1) i`. -/
private theorem phpStagePigeon_one {n s i : ℕ} (hs : s < n) (hiM : i < n - s)
    {ls cur : List (Formula ℕ × QBFeFregeStep)}
    (hSt : PHPStageState n s ls)
    (hdC : IsQBFeFregeDeriv (phpPCNF n) cur)
    (hvC : ∀ e ∈ cur, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n))
    (hsC : ∀ e ∈ cur, formulaSize e.1 ≤ phpSizeBound n)
    (hnuC : ∀ e ∈ cur, ∀ i' u b, e.2 ≠ .univRed i' u b)
    (helC : ∀ e ∈ cur, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1)
    (hcurExt : ∃ ext, cur = ls ++ ext)
    (hExtIdx : ∀ j < n - s - 1, ∃ idx < cur.length,
      (cur.getD idx (.falsum, .hyp 0)).1 =
        formulaIff (.atom (stageVar n (s + 1) i j))
          (.or (.atom (stageVar n s i j))
            (.and (.atom (stageVar n s i (n - s - 1))) (.atom (stageVar n s (n - s) j))))) :
    ∃ d2,
      IsQBFeFregeDeriv (phpPCNF n) d2 ∧
      (∀ e ∈ d2, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      (∀ e ∈ d2, formulaSize e.1 ≤ phpSizeBound n) ∧
      (∀ e ∈ d2, ∀ i' u b, e.2 ≠ .univRed i' u b) ∧
      (∀ e ∈ d2, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
      extVarsBefore d2 d2.length = extVarsBefore cur cur.length ∧
      (∃ ext, d2 = cur ++ ext) ∧
      (d2.getD (d2.length - 1) (.falsum, .hyp 0)).1 = phpPigeonFormula n (s + 1) i ∧
      d2.length ≤ cur.length + phpPigeonStepBound n := by
  set m := n - s
  have hmPos : 1 ≤ m := by omega
  set m' := m - 1
  have hmEq : m = m' + 1 := by omega
  have hsubSucc : n - (s + 1) = m' := by omega
  let Δ : List (Formula ℕ) :=
    (List.range m').map fun j ↦ Proposition.neg (.atom (stageVar n (s + 1) i j))
  let bF : Formula ℕ := .atom (stageVar n s i m')
  have hΔlen : Δ.length = m' := by simp [Δ]
  have hΔV : ∀ f ∈ Δ, ∀ v ∈ formulaVars f, v < (s + 2) * ((n + 1) * n) := fun f hf v hv ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
    simp only [List.mem_range] at hj
    simp only [formulaVars_neg, formulaVars_atom, List.mem_singleton] at hv
    subst hv; exact stageVar_lt (n := n) (by omega) (by omega)
  have hΔV' : ∀ v ∈ formulaVars (imps Δ .falsum), v < (s + 2) * ((n + 1) * n) := fun v hv ↦ by
    rw [formulaVars_imps] at hv
    rcases List.mem_append.1 hv with hL | hR
    · obtain ⟨f, hf, hvf⟩ := List.mem_flatMap.1 hL; exact hΔV f hf v hvf
    · simp at hR
  have hΔSz : formulaSize (imps Δ .falsum) ≤ 4 * m' + 1 := by
    rw [formulaSize_imps, hΔlen]
    have hsum : (Δ.map formulaSize).sum = 3 * m' := by
      simpa [Δ] using sum_neg_stageVar n (s + 1) i m'
    rw [hsum]; simp only [formulaSize_falsum]; omega
  have hΔSz' : formulaSize (imps Δ .falsum) ≤ 4 * (n + 1) + 5 := by omega
  have hbV : ∀ v ∈ formulaVars bF, v < (s + 2) * ((n + 1) * n) := fun v hv ↦ by
    simp only [bF, formulaVars_atom, List.mem_singleton] at hv
    subst hv; exact stageVar_lt_succ (by omega) (by omega)
  obtain ⟨c6, hdc6, hvc6, hsc6, hnuc6, helc6, hExtc6, ⟨extc6, hc6Eq⟩, hNegB, hlenc6⟩ :=
    phpStagePigeon_negB hs hiM hSt hdC hvC hsC hnuC helC hcurExt hExtIdx
  -- Derive `imps Δ (¬stageVar n s i j)` for `j < m'` via `schemaExtNeg1`.
  have hNegA_loop : ∀ t ≤ m', ∃ d,
      IsQBFeFregeDeriv (phpPCNF n) d ∧
      (∀ e ∈ d, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      (∀ e ∈ d, formulaSize e.1 ≤ phpSizeBound n) ∧
      (∀ e ∈ d, ∀ i' u b, e.2 ≠ .univRed i' u b) ∧
      (∀ e ∈ d, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
      extVarsBefore d d.length = extVarsBefore cur cur.length ∧
      (∃ ext, d = c6 ++ ext) ∧
      (∀ j < t, ∃ idx < d.length,
        (d.getD idx (.falsum, .hyp 0)).1 =
          imps Δ (Proposition.neg (.atom (stageVar n s i j)))) ∧
      d.length ≤ c6.length + t * (35 * (n + 1) + 70 + phpMaxSchemaLen) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨c6, hdc6, hvc6, hsc6, hnuc6, helc6, hExtc6, ⟨[], by simp⟩,
        fun _ h ↦ by omega, by simp⟩
    | succ j ihj =>
      obtain ⟨u0, hdu0, hvu0, hsu0, hnuu0, helu0, hExtu0, ⟨extu0, hu0Eq⟩, hPrevJ, hlenu0⟩ :=
        ihj (Nat.le_of_succ_le ht)
      have hjM' : j < m' := ht
      obtain ⟨iDef0, hiDef0, hDef0⟩ := hExtIdx j hjM'
      have hiDef : iDef0 < u0.length ∧
          (u0.getD iDef0 (.falsum, .hyp 0)).1 =
            formulaIff (.atom (stageVar n (s + 1) i j))
              (.or (.atom (stageVar n s i j)) (.and bF (.atom (stageVar n s m j)))) := by
        have hsub : ∃ ext, u0 = cur ++ ext := by
          simp only [hu0Eq, hc6Eq, List.append_assoc]; exact ⟨_, rfl⟩
        obtain ⟨ext, hex⟩ := hsub
        exact ⟨by rw [hex]; simp; omega, by rw [hex, getD_append_left hiDef0]; exact hDef0⟩
      set eJ : Formula ℕ := .atom (stageVar n (s + 1) i j)
      set aJ : Formula ℕ := .atom (stageVar n s i j)
      set cJ : Formula ℕ := .atom (stageVar n s m j)
      obtain ⟨hd1, h1, hv1, hs1, hnu1, hel1, hExt1⟩ :=
        append_instSchema_php (s := s + 1) hdu0 checkSchemaB_schemaExtNeg1 ![eJ, aJ, bF, cJ]
          (fun r ↦ by
            fin_cases r <;> intro v hv
            · have hv' : v = stageVar n (s + 1) i j := by simpa [eJ] using hv
              subst hv'; exact stageVar_lt (n := n) (by omega) (by omega)
            · have hv' : v = stageVar n s i j := by simpa [aJ] using hv
              subst hv'; exact stageVar_lt_succ (by omega) (by omega)
            · have hv' : v = stageVar n s i m' := by simpa [bF] using hv
              subst hv'; exact stageVar_lt_succ (by omega) (by omega)
            · have hv' : v = stageVar n s m j := by simpa [cJ] using hv
              subst hv'; exact stageVar_lt_succ (by omega) (by omega))
          (fun r ↦ by fin_cases r <;> simp [eJ, aJ, bF, cJ])
          phpTok_schemaExtNeg1_le
      simp only [SchemaFormula.inst_imp, SchemaFormula.inst_iff, SchemaFormula.inst_or,
        SchemaFormula.inst_and, SchemaFormula.inst_neg, SchemaFormula.inst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h1
      set u1 := u0 ++ instSchema schemaExtNeg1 ![eJ, aJ, bF, cJ] u0.length
      obtain ⟨hd2, hlen2, hi2, h2⟩ := isQBFeFregeDeriv_append_chunkImpsLift hd1 Δ _
        (show u1.length - 1 < u1.length by simp [u1]; omega) h1
      set u2 := u1 ++ chunkImpsLift Δ _ (u1.length - 1) u1.length
      have hiDefU1 : iDef0 < u1.length := by simp [u1]; omega
      have hiDefU2 : iDef0 < u2.length := by simp [u2, u1]; omega
      obtain ⟨hd3, hlen3, hi3, h3⟩ := isQBFeFregeDeriv_append_chunkImpsLift hd2 Δ
        (formulaIff eJ (.or aJ (.and bF cJ))) hiDefU2
        (by rw [getD_append_left hiDefU1, getD_append_left hiDef.1]; exact hiDef.2)
      set u3 := u2 ++ chunkImpsLift Δ _ iDef0 u2.length
      obtain ⟨hd4, hlen4, h4⟩ := isQBFeFregeDeriv_append_chunkImpsMp hd3 Δ _ _
        (show chunkImpsLiftIdx Δ (u1.length - 1) u1.length < u3.length by simp [u3]; omega)
        hi3 (by rw [getD_append_left hi2]; exact h2) h3
      set u4 := u3 ++ chunkImpsMp Δ _ _ _ _ u3.length
      have hjΔ : j < Δ.length := by simp [Δ, hjM']
      obtain ⟨hd5, _, h5⟩ := isQBFeFregeDeriv_append_chunkImpsMem hd4 Δ hjΔ
      have hΔJ : Δ[j] = Proposition.neg eJ := by simp [Δ, eJ]
      rw [hΔJ] at h5
      set u5 := u4 ++ chunkImpsMem Δ j u4.length
      obtain ⟨hd6, hlen6, h6⟩ := isQBFeFregeDeriv_append_chunkImpsMp hd5 Δ _ _
        (show u4.length - 1 < u5.length by simp [u5, u4]; omega)
        (show u5.length - 1 < u5.length by simp [u5]; omega)
        (by rw [getD_append_left (by simp [u4]; omega)]; exact h4) h5
      set u6 := u5 ++ chunkImpsMp Δ _ _ _ _ u5.length
      have hVe : ∀ v ∈ formulaVars (Proposition.neg eJ), v < (s + 2) * ((n + 1) * n) := by
        intro v hv
        have hv' : v = stageVar n (s + 1) i j := by simpa [eJ] using hv
        subst hv'; exact stageVar_lt (n := n) (by omega) (by omega)
      have hVa : ∀ v ∈ formulaVars (Proposition.neg aJ), v < (s + 2) * ((n + 1) * n) := by
        intro v hv
        have hv' : v = stageVar n s i j := by simpa [aJ] using hv
        subst hv'; exact stageVar_lt_succ (by omega) (by omega)
      have hVea : ∀ v ∈ formulaVars (.imp (Proposition.neg eJ) (Proposition.neg aJ)),
          v < (s + 2) * ((n + 1) * n) := fun v hv ↦ by
        rw [formulaVars_imp, List.mem_append] at hv
        exact hv.elim (hVe v) (hVa v)
      have hVdef : ∀ v ∈ formulaVars (formulaIff eJ (.or aJ (.and bF cJ))),
          v < (s + 2) * ((n + 1) * n) := fun v hv ↦ by
        have hVc : ∀ v ∈ formulaVars cJ, v < (s + 2) * ((n + 1) * n) := fun v h ↦ by
          have hv' : v = stageVar n s m j := by simpa [cJ] using h
          subst hv'; exact stageVar_lt_succ (by omega) (by omega)
        simp only [formulaVars_formulaIff, formulaVars_or, formulaVars_and, List.mem_append] at hv
        rcases hv with ((h | (h | h | h)) | ((h | h | h) | h)) <;>
          first
          | exact hVe v (by simpa using h)
          | exact hVa v (by simpa using h)
          | exact hbV v h
          | exact hVc v h
      have hvU1 : ∀ e ∈ u1, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n) := fun e he ↦
        (List.mem_append.1 he).elim (hvu0 e) (hv1 e)
      have hsU1 : ∀ e ∈ u1, formulaSize e.1 ≤ phpSizeBound n := fun e he ↦
        (List.mem_append.1 he).elim (hsu0 e) (hs1 e)
      have hnuU1 : ∀ e ∈ u1, ∀ i' u b, e.2 ≠ .univRed i' u b := fun e he ↦
        (List.mem_append.1 he).elim (hnuu0 e) (hnu1 e)
      have helU1 : ∀ e ∈ u1, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1 := fun e he ↦
        (List.mem_append.1 he).elim (helu0 e) (hel1 e)
      have ⟨hv2, hs2, hnu2, hel2, hExt2⟩ := append_clean_chunk hvU1 hsU1 hnuU1 helU1
        (clean_lift_of_bound hΔV' hΔSz'
          (.imp (formulaIff eJ (.or aJ (.and bF cJ)))
            (.imp (Proposition.neg eJ) (Proposition.neg aJ)))
          (u1.length - 1) u1.length (fun v hv ↦ by
            rw [formulaVars_imp, List.mem_append] at hv
            exact hv.elim (hVdef v) (hVea v))
          (by simp [eJ, aJ, bF, cJ]; omega))
      have ⟨hv3, hs3, hnu3, hel3, hExt3⟩ := append_clean_chunk hv2 hs2 hnu2 hel2
        (clean_lift_of_bound hΔV' hΔSz' (formulaIff eJ (.or aJ (.and bF cJ))) iDef0 u2.length
          hVdef (by simp [eJ, aJ, bF, cJ]))
      have ⟨hv4, hs4, hnu4, hel4, hExt4⟩ := append_clean_chunk hv3 hs3 hnu3 hel3
        (clean_mp_of_bound hΔV' hΔSz' (formulaIff eJ (.or aJ (.and bF cJ)))
          (.imp (Proposition.neg eJ) (Proposition.neg aJ))
          (chunkImpsLiftIdx Δ (u1.length - 1) u1.length)
          (chunkImpsLiftIdx Δ iDef0 u2.length) u3.length hVdef hVea
          (by simp [eJ, aJ, bF, cJ])
          (by simp [eJ, aJ]))
      have hc5 : ∀ e ∈ chunkImpsMem Δ j u4.length,
          (∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
          formulaSize e.1 ≤ phpSizeBound n ∧ (∀ i' u b, e.2 ≠ .univRed i' u b) ∧
          (∀ x lv θ, e.2 ≠ .ext x lv θ) := fun e he ↦ by
        obtain ⟨hv, hsz⟩ := formulaVars_chunkImpsMem hjΔ he
        obtain ⟨hnu, hne⟩ := step_clean_chunkImpsMem he
        have hszG : formulaSize (Δ.getD j .falsum) ≤ 3 := by
          rw [List.getD_eq_getElem _ _ hjΔ]; simp [Δ]
        refine ⟨fun v h ↦ hΔV' v (hv v h), ?_, hnu, hne⟩
        exact (by omega : formulaSize e.1 ≤ 1200 * (n + 1) + 1200).trans (phpSizeBound_ge_1200 n)
      have ⟨hv5, hs5, hnu5, hel5, hExt5⟩ := append_clean_chunk hv4 hs4 hnu4 hel4 hc5
      have ⟨hv6, hs6, hnu6, hel6, hExt6⟩ := append_clean_chunk hv5 hs5 hnu5 hel5
        (clean_mp_of_bound hΔV' hΔSz' (Proposition.neg eJ) (Proposition.neg aJ)
          (u4.length - 1) (u5.length - 1) u5.length hVe hVa
          (by simp [eJ]) (by simp [aJ]))
      have hScLen : (instSchema schemaExtNeg1 ![eJ, aJ, bF, cJ] u0.length).length ≤
          phpMaxSchemaLen := length_instSchema_schemaExtNeg1_le _ _
      have hlenU6 : u6.length ≤
          c6.length + (j + 1) * (35 * (n + 1) + 70 + phpMaxSchemaLen) := by
        have hu1l : u1.length ≤ u0.length + phpMaxSchemaLen := by
          rw [List.length_append]; exact Nat.add_le_add_left hScLen _
        have hu2l : u2.length = u1.length + 2 * Δ.length := by rw [List.length_append, hlen2]
        have hu3l : u3.length = u2.length + 2 * Δ.length := by rw [List.length_append, hlen3]
        have hu4l : u4.length = u3.length + (7 + 10 * Δ.length) := by
          rw [List.length_append, hlen4]
        have hu5l : u5.length ≤ u4.length + (5 + 8 * Δ.length) := by
          rw [List.length_append]; exact Nat.add_le_add_left (length_chunkImpsMem_le _ _ _) _
        have hu6l : u6.length = u5.length + (7 + 10 * Δ.length) := by
          rw [List.length_append, hlen6]
        simp only [Nat.add_mul, Nat.one_mul] at hlenu0 ⊢
        omega
      refine ⟨u6, hd6, hv6, hs6, hnu6, hel6,
        hExt6.trans (hExt5.trans (hExt4.trans (hExt3.trans (hExt2.trans
          (hExt1.trans hExtu0))))),
        by simp only [u6, u5, u4, u3, u2, u1, hu0Eq, List.append_assoc]; exact ⟨_, rfl⟩,
        fun r hr ↦ ?_, hlenU6⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
      · obtain ⟨idx, hidx, hg⟩ := hPrevJ r hlt
        have hsubL : ∃ ext, u6 = u0 ++ ext := by
          simp only [u6, u5, u4, u3, u2, u1, List.append_assoc]; exact ⟨_, rfl⟩
        obtain ⟨ext, hex⟩ := hsubL
        exact ⟨idx, by rw [hex]; simp; omega, by rw [hex, getD_append_left hidx]; exact hg⟩
      · exact ⟨u6.length - 1, by simp [u6]; omega, h6⟩
  obtain ⟨d, hdd, hvd, hsd, hnud, held, hExtd, ⟨extd, hdEq⟩, hNegA, hlend⟩ := hNegA_loop m' le_rfl
  -- Lift `P(s, i)` under `Δ` and eliminate all `m = m' + 1` antecedents.
  obtain ⟨iPi0, hiPi0, hPi0⟩ := hSt.pigeon i (by omega)
  have hiPi : iPi0 < d.length ∧ (d.getD iPi0 (.falsum, .hyp 0)).1 = phpPigeonFormula n s i := by
    obtain ⟨extCur, hcurEq⟩ := hcurExt
    have hsub : ∃ ext, d = ls ++ ext := by
      simp only [hdEq, hc6Eq, hcurEq, List.append_assoc]; exact ⟨_, rfl⟩
    obtain ⟨ext, hex⟩ := hsub
    exact ⟨by rw [hex]; simp; omega, by rw [hex, getD_append_left hiPi0]; exact hPi0⟩
  obtain ⟨hdL3, hlenL3, hiL3, hL3⟩ := isQBFeFregeDeriv_append_chunkImpsLift hdd Δ _ hiPi.1 hiPi.2
  set d1 := d ++ chunkImpsLift Δ _ iPi0 d.length
  have hArgsPi : ∃ (args : List ℕ) (hlen : args.length = m),
      ∀ (j : ℕ) (hj : j < m),
        args[j]'(hlen ▸ hj) < d1.length ∧
        (d1.getD (args[j]'(hlen ▸ hj)) (.falsum, .hyp 0)).1 =
          imps Δ (Proposition.neg (.atom (stageVar n s i j))) := by
    have hchoose : ∀ j < m, ∃ idx < d1.length,
        (d1.getD idx (.falsum, .hyp 0)).1 =
          imps Δ (Proposition.neg (.atom (stageVar n s i j))) := fun j hj ↦ by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (hmEq ▸ hj)) with hlt | rfl
      · obtain ⟨idx, hidx, hg⟩ := hNegA j hlt
        exact ⟨idx, by simp [d1]; omega, by rw [getD_append_left hidx]; exact hg⟩
      · obtain ⟨_, h0, _⟩ := hSt.pigeon 0 (by omega)
        obtain ⟨extCur, hcurEq⟩ := hcurExt
        have hc6Pos : 0 < c6.length := by rw [hc6Eq, hcurEq]; simp; omega
        exact ⟨c6.length - 1, by simp [d1, hdEq]; omega, by
          rw [getD_append_left (by rw [hdEq]; simp; omega), hdEq,
            getD_append_left (by omega)]; exact hNegB⟩
    choose fn hfn using hchoose
    refine ⟨(List.range m).attach.map fun p ↦ fn p.1 (List.mem_range.1 p.2), by simp,
      fun j hj ↦ ?_⟩
    simp only [List.getElem_map, List.getElem_attach, List.getElem_range]
    exact hfn j hj
  obtain ⟨argsPi, hargsPiLen, hargsPi⟩ := hArgsPi
  obtain ⟨hdE2, hlenE2, _, hE2⟩ := isQBFeFregeDeriv_append_chunkImpsElim (args := argsPi) hdL3 Δ
    ((List.range m).map fun j ↦ Proposition.neg (.atom (stageVar n s i j))) .falsum
    (by simp [hargsPiLen]) hiL3 hL3 (fun j hj ↦ by
      simp only [List.length_map, List.length_range] at hj
      simpa [List.getElem_map, List.getElem_range] using hargsPi j hj)
  set d2 := d1 ++ chunkImpsElim Δ _ .falsum _ argsPi d1.length
  have hPiSucc : (d2.getD (d2.length - 1) (.falsum, .hyp 0)).1 = phpPigeonFormula n (s + 1) i := by
    have hidxEq : chunkImpsElimIdx Δ
        ((List.range m).map fun j ↦ Proposition.neg (.atom (stageVar n s i j)))
        (chunkImpsLiftIdx Δ iPi0 d.length) d1.length = d2.length - 1 := by
      obtain ⟨a, t, hct⟩ := List.exists_cons_of_ne_nil (show ((List.range m).map fun j ↦
          Proposition.neg (.atom (stageVar n s i j))) ≠ [] by simp [hmEq])
      simp only [d2, List.length_append]
      rw [hlenE2, hct, chunkImpsElimIdx_cons]; simp
    rw [← hidxEq, hE2, phpPigeonFormula_succ_eq]
  have hPiSz := formulaSize_phpPigeonFormula n s i
  have hPiV := formulaVars_phpPigeonFormula (n := n) (s := s) (i := i) (by omega)
  have ⟨hvd1, hsd1, hnud1, held1, hExtd1⟩ := append_clean_chunk hvd hsd hnud held
    (clean_lift_of_bound hΔV' hΔSz' (phpPigeonFormula n s i) iPi0 d.length hPiV
      (hPiSz.trans (by omega)))
  have hd2Chunk : ∀ e ∈ chunkImpsElim Δ
      ((List.range m).map fun j ↦ Proposition.neg (.atom (stageVar n s i j))) .falsum
      (chunkImpsLiftIdx Δ iPi0 d.length) argsPi d1.length,
      (∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      formulaSize e.1 ≤ phpSizeBound n ∧ (∀ i' u b, e.2 ≠ .univRed i' u b) ∧
      (∀ x lv θ, e.2 ≠ .ext x lv θ) := fun e he ↦ by
    obtain ⟨hv, hsz⟩ := formulaVars_chunkImpsElim he
    obtain ⟨hnu, hne⟩ := step_clean_chunkImpsElim he
    refine ⟨fun v h ↦ ?_, ?_, hnu, hne⟩
    · have := hv v h; rw [formulaVars_imps] at this
      rcases List.mem_append.1 this with hL | hR
      · exact hΔV' v (by rw [formulaVars_imps]; exact List.mem_append_left _ hL)
      · exact hPiV v hR
    · rw [formulaSize_imps] at hsz hΔSz
      have hPiSz' : formulaSize (imps ((List.range m).map fun j ↦
          Proposition.neg (.atom (stageVar n s i j))) .falsum) ≤ 4 * m + 1 := hPiSz
      simp only [formulaSize_falsum] at hΔSz
      exact (by omega : formulaSize e.1 ≤ 1200 * (n + 1) + 1200).trans (phpSizeBound_ge_1200 n)
  have ⟨hvd2, hsd2, hnud2, held2, hExtd2⟩ := append_clean_chunk hvd1 hsd1 hnud1 held1 hd2Chunk
  have hlenD2 : d2.length ≤ cur.length + phpPigeonStepBound n := by
    have hd1l : d1.length = d.length + 2 * Δ.length := by rw [List.length_append, hlenL3]
    have hd2l : d2.length ≤ d1.length + m * (7 + 10 * Δ.length) := by
      rw [List.length_append]; refine Nat.add_le_add_left ?_ _
      simpa using length_chunkImpsElim_le Δ ((List.range m).map fun j ↦
        Proposition.neg (.atom (stageVar n s i j))) .falsum
        (chunkImpsLiftIdx Δ iPi0 d.length) argsPi d1.length
    refine le_trans ?_ (Nat.add_le_add_left (phpPigeonStepBound_ge n) cur.length)
    have hm1 : m' ≤ n + 1 := by omega
    have hm2 : m ≤ n + 1 := by omega
    have hS1 : m' * phpMaxSchemaLen ≤ (n + 1) * phpMaxSchemaLen := Nat.mul_le_mul_right _ hm1
    generalize phpMaxSchemaLen = K at hlenc6 hlend hS1 ⊢
    nlinarith
  refine ⟨d2, hdE2, hvd2, hsd2, hnud2, held2, hExtd2.trans (hExtd1.trans hExtd),
    by simp only [d2, d1, hdEq, hc6Eq, List.append_assoc]; exact ⟨_, rfl⟩, hPiSucc, hlenD2⟩

/-- Step B of Cook's stage reduction: derive `phpPigeonFormula n (s + 1) i` for all `i < n - s`. -/
theorem phpStagePigeon {n s : ℕ} (hs : s < n) {ls lsA : List (Formula ℕ × QBFeFregeStep)}
    (hSt : PHPStageState n s ls)
    (hdA : IsQBFeFregeDeriv (phpPCNF n) lsA)
    (hvA : ∀ e ∈ lsA, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n))
    (hsA : ∀ e ∈ lsA, formulaSize e.1 ≤ phpSizeBound n)
    (hnuA : ∀ e ∈ lsA, ∀ i u b, e.2 ≠ .univRed i u b)
    (helA : ∀ e ∈ lsA, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1)
    (hlsA_ext : ∃ extA, lsA = ls ++ extA)
    (hExtIdx : ∀ i < n - s, ∀ j < n - s - 1, ∃ idx < lsA.length,
      (lsA.getD idx (.falsum, .hyp 0)).1 =
        formulaIff (.atom (stageVar n (s + 1) i j))
          (.or (.atom (stageVar n s i j))
            (.and (.atom (stageVar n s i (n - s - 1))) (.atom (stageVar n s (n - s) j))))) :
    ∃ lsB,
      IsQBFeFregeDeriv (phpPCNF n) lsB ∧
      (∀ e ∈ lsB, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      (∀ e ∈ lsB, formulaSize e.1 ≤ phpSizeBound n) ∧
      (∀ e ∈ lsB, ∀ i u b, e.2 ≠ .univRed i u b) ∧
      (∀ e ∈ lsB, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
      extVarsBefore lsB lsB.length = extVarsBefore lsA lsA.length ∧
      (∃ ext, lsB = lsA ++ ext) ∧
      (∀ i < n - s, ∃ idx < lsB.length,
        (lsB.getD idx (.falsum, .hyp 0)).1 = phpPigeonFormula n (s + 1) i) ∧
      lsB.length ≤ lsA.length + (n - s) * (phpPigeonStepBound n) := by
  obtain ⟨extA, hlsAEq⟩ := hlsA_ext
  have hloop : ∀ k ≤ n - s, ∃ lsB,
      IsQBFeFregeDeriv (phpPCNF n) lsB ∧
      (∀ e ∈ lsB, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      (∀ e ∈ lsB, formulaSize e.1 ≤ phpSizeBound n) ∧
      (∀ e ∈ lsB, ∀ i u b, e.2 ≠ .univRed i u b) ∧
      (∀ e ∈ lsB, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
      extVarsBefore lsB lsB.length = extVarsBefore lsA lsA.length ∧
      (∃ ext, lsB = lsA ++ ext) ∧
      (∀ i < k, ∃ idx < lsB.length,
        (lsB.getD idx (.falsum, .hyp 0)).1 = phpPigeonFormula n (s + 1) i) ∧
      lsB.length ≤ lsA.length + k * (phpPigeonStepBound n) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨lsA, hdA, hvA, hsA, hnuA, helA, rfl, ⟨[], by simp⟩, fun _ h ↦ by omega, by simp⟩
    | succ i ih =>
      obtain ⟨cur, hdC, hvC, hsC, hnuC, helC, hExtC, ⟨extC, hcurEq⟩, hPrev, hlenC⟩ :=
        ih (Nat.le_of_succ_le hk)
      have hcurLs : ∃ ext, cur = ls ++ ext :=
        ⟨extA ++ extC, by rw [hcurEq, hlsAEq, List.append_assoc]⟩
      have hExtC' : ∀ j < n - s - 1, ∃ idx < cur.length,
          (cur.getD idx (.falsum, .hyp 0)).1 =
            formulaIff (.atom (stageVar n (s + 1) i j))
              (.or (.atom (stageVar n s i j))
                (.and (.atom (stageVar n s i (n - s - 1))) (.atom (stageVar n s (n - s) j)))) :=
        fun j hj ↦ by
          obtain ⟨idx, hidx, hg⟩ := hExtIdx i hk j hj
          exact ⟨idx, by rw [hcurEq]; simp; omega, by rw [hcurEq, getD_append_left hidx]; exact hg⟩
      obtain ⟨d2, hd2, hvd2, hsd2, hnud2, held2, hExtd2, ⟨ext2, hd2Eq⟩, hPiSucc, hlenD2⟩ :=
        phpStagePigeon_one hs hk hSt hdC hvC hsC hnuC helC hcurLs hExtC'
      refine ⟨d2, hd2, hvd2, hsd2, hnud2, held2, hExtd2.trans hExtC,
        ⟨extC ++ ext2, by rw [hd2Eq, hcurEq, List.append_assoc]⟩, fun r hr ↦ ?_, ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
        · obtain ⟨idx, hidx, hg⟩ := hPrev r hlt
          exact ⟨idx, by rw [hd2Eq]; simp; omega, by rw [hd2Eq, getD_append_left hidx]; exact hg⟩
        · obtain ⟨_, h0, _⟩ := hSt.pigeon 0 (by omega)
          exact ⟨d2.length - 1, by rw [hd2Eq, hcurEq, hlsAEq]; simp; omega, hPiSucc⟩
      · rw [Nat.add_mul, Nat.one_mul]; omega
  exact hloop (n - s) le_rfl

end PrenexQBF
end PaperLib
