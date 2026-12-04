module

public import PaperLib.Computability.ProofComplexity.ExtendedFrege.PigeonholeBase
import PaperLib.Computability.ProofComplexity.ExtendedFrege.PigeonholePigeon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cook's Polynomial-Size `QBF-eFrege` Refutation of `PHP` and Strict Separation from `M-ResW_{∃∀}`

This module completes Cook's stage reduction (`phpStageState_succ` via hole-clause derivation),
assembles Cook's polynomial-size `QBF-eFrege` refutation of `phpPCNF n`
(`exists_qbfEFrege_refutation_phpPCNF`), and concludes that `QBF-eFrege` is strictly stronger than
`M-ResW_{∃∀}`, `M-ResW_∃`, `M-ResW_∀`, and `M-Res`, all under standard Lean axioms.

## Main results

* `PaperLib.PrenexQBF.exists_qbfEFrege_refutation_phpPCNF`: Cook's polynomial-size
  `QBF-eFrege` refutation of `phpPCNF n`.
* `PaperLib.PrenexQBF.not_simulates_mResWEU_qbfEFrege`: `M-ResW_{∃∀}` does not simulate
  `QBF-eFrege`.
* `PaperLib.PrenexQBF.strictlyStronger_qbfEFrege_mResWEU`,
  `PaperLib.PrenexQBF.strictlyStronger_qbfEFrege_mResWE`,
  `PaperLib.PrenexQBF.strictlyStronger_qbfEFrege_mResWU`,
  `PaperLib.PrenexQBF.strictlyStronger_qbfEFrege_mRes`: `QBF-eFrege` strictly p-simulates
  all four general Merge Resolution variants.

## References

* S. A. Cook, "A short proof of the pigeon hole principle using extended resolution",
  *ACM SIGACT News* 8(4):28–32, 1976, doi:10.1145/1008335.1008338.
* A. Haken, "The intractability of resolution", *Theoretical Computer Science* 39:297–308, 1985,
  doi:10.1016/0304-3975(85)90144-6.
* M. Mahajan and G. Sood, "QBF Merge Resolution is powerful but unnatural", *Logical Methods in
  Computer Science* 20(3):22:1–22:25, 2024, doi:10.46298/lmcs-20(3:22)2024.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula
open Turing.MultiTapeTM
open Computability.ProofComplexity.ExtendedFrege

private theorem formulaVars_imp_lt {B : ℕ} {φ ψ : Formula ℕ}
    (h1 : ∀ v ∈ formulaVars φ, v < B) (h2 : ∀ v ∈ formulaVars ψ, v < B) :
    ∀ v ∈ formulaVars (.imp φ ψ), v < B :=
  fun v hv ↦ (List.mem_append.1 (by rwa [formulaVars_imp] at hv)).elim (h1 v) (h2 v)

private theorem formulaVars_falsum_lt {B : ℕ} : ∀ v ∈ formulaVars .falsum, v < B :=
  fun _ hv ↦ by cases hv

private theorem php_mp_clean {n s : ℕ} {u' a : List (Formula ℕ × QBFeFregeStep)} {φ : Formula ℕ}
    {p q : ℕ} (hu : u' = a ++ [(φ, .mp p q)])
    (hφV : ∀ v ∈ formulaVars φ, v < (s + 2) * ((n + 1) * n))
    (hφS : formulaSize φ ≤ phpSizeBound n)
    (hva : ∀ e ∈ a, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n))
    (hsa : ∀ e ∈ a, formulaSize e.1 ≤ phpSizeBound n)
    (hnua : ∀ e ∈ a, ∀ i u b, e.2 ≠ .univRed i u b)
    (hela : ∀ e ∈ a, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) :
    (∀ e ∈ u', ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
    (∀ e ∈ u', formulaSize e.1 ≤ phpSizeBound n) ∧
    (∀ e ∈ u', ∀ i u b, e.2 ≠ .univRed i u b) ∧
    (∀ e ∈ u', ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
    extVarsBefore u' u'.length = extVarsBefore a a.length := by
  subst hu
  refine ⟨fun e he ↦ (List.mem_append.1 he).elim (hva e) fun h ↦ ?_,
    fun e he ↦ (List.mem_append.1 he).elim (hsa e) fun h ↦ ?_,
    fun e he ↦ (List.mem_append.1 he).elim (hnua e) fun h ↦ ?_,
    fun e he x lv θ hst ↦ (List.mem_append.1 he).elim (fun h ↦ hela e h x lv θ hst) fun h ↦ ?_,
    extVarsBefore_append_of_no_ext fun e he x lv θ ↦ ?_⟩
  · rcases List.mem_singleton.1 h with rfl; exact hφV
  · rcases List.mem_singleton.1 h with rfl; exact hφS
  · rcases List.mem_singleton.1 h with rfl; exact fun _ _ _ h ↦ by cases h
  · rcases List.mem_singleton.1 h with rfl; cases hst
  · rcases List.mem_singleton.1 he with rfl; exact fun h ↦ by cases h

private theorem php_sc_clean {n s : ℕ} {u' a c : List (Formula ℕ × QBFeFregeStep)}
    (hu : u' = a ++ c)
    (hvc : ∀ e ∈ c, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n))
    (hsc : ∀ e ∈ c, formulaSize e.1 ≤ phpSizeBound n)
    (hnuc : ∀ e ∈ c, ∀ i u b, e.2 ≠ .univRed i u b)
    (helc : ∀ e ∈ c, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1)
    (hext : extVarsBefore (a ++ c) (a ++ c).length = extVarsBefore a a.length)
    (hva : ∀ e ∈ a, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n))
    (hsa : ∀ e ∈ a, formulaSize e.1 ≤ phpSizeBound n)
    (hnua : ∀ e ∈ a, ∀ i u b, e.2 ≠ .univRed i u b)
    (hela : ∀ e ∈ a, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) :
    (∀ e ∈ u', ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
    (∀ e ∈ u', formulaSize e.1 ≤ phpSizeBound n) ∧
    (∀ e ∈ u', ∀ i u b, e.2 ≠ .univRed i u b) ∧
    (∀ e ∈ u', ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
    extVarsBefore u' u'.length = extVarsBefore a a.length := by
  subst hu
  exact ⟨fun e he ↦ (List.mem_append.1 he).elim (hva e) (hvc e),
   fun e he ↦ (List.mem_append.1 he).elim (hsa e) (hsc e),
   fun e he ↦ (List.mem_append.1 he).elim (hnua e) (hnuc e),
   fun e he ↦ (List.mem_append.1 he).elim (hela e) (helc e), hext⟩

private theorem add4_rearr (a b c d : ℕ) : ((a + d) + b) + c = a + (b + c + d) := by ring

private theorem php_stage_step_bound {n m m' K : ℕ} (hm : m ≤ n + 1) (hm' : m' ≤ n + 1) :
    m * ((80 + 2 * K) * (n + 1) ^ 2 + (120 + 2 * K) * (n + 1)) +
      m * m * m' * (140 + 6 * K) + (n + 1) ^ 2 ≤
    (400 + 10 * K) * (n + 1) ^ 3 := by
  have h1 : m * ((80 + 2 * K) * (n + 1) ^ 2) ≤ (80 + 2 * K) * (n + 1) ^ 3 := by
    have := Nat.mul_le_mul_right ((80 + 2 * K) * (n + 1) ^ 2) hm
    nlinarith
  have h2 : m * ((120 + 2 * K) * (n + 1)) ≤ (120 + 2 * K) * (n + 1) ^ 3 := by
    have hA : m * (n + 1) ≤ (n + 1) ^ 3 := by nlinarith
    have := Nat.mul_le_mul_left (120 + 2 * K) hA
    nlinarith
  have h3 : m * m * m' * (140 + 6 * K) ≤ (140 + 6 * K) * (n + 1) ^ 3 := by
    have hA : m * m * m' ≤ (n + 1) ^ 3 := calc
      m * m * m' ≤ (n + 1) * (n + 1) * (n + 1) := Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm'
      _ = (n + 1) ^ 3 := by ring
    have := Nat.mul_le_mul_right (140 + 6 * K) hA
    nlinarith
  nlinarith

/-- Steps C1–C3 of the single-triple hole-clause derivation: derive
`e₁ → (a₂ ∨ (b₂ ∧ cF)) → ⊥`. -/
private theorem phpStageHole_part1 {n s i i' j : ℕ} (hs : s < n)
    (hii' : i < i') (hi'm : i' < n - s) (hjm' : j < n - s - 1)
    {cur : List (Formula ℕ × QBFeFregeStep)}
    (hdC : IsQBFeFregeDeriv (phpPCNF n) cur)
    (hvC : ∀ e ∈ cur, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n))
    (hsC : ∀ e ∈ cur, formulaSize e.1 ≤ phpSizeBound n)
    (hnuC : ∀ e ∈ cur, ∀ i u b, e.2 ≠ .univRed i u b)
    (helC : ∀ e ∈ cur, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1)
    {id1 ih1 ih2 ih3 ih4 : ℕ}
    (hid1 : id1 < cur.length)
    (hih1 : ih1 < cur.length) (hih2 : ih2 < cur.length)
    (hih3 : ih3 < cur.length) (hih4 : ih4 < cur.length)
    (hd1eq : (cur.getD id1 (.falsum, .hyp 0)).1 =
      formulaIff (.atom (stageVar n (s + 1) i j))
        (Proposition.or (.atom (stageVar n s i j))
          (.and (.atom (stageVar n s i (n - s - 1))) (.atom (stageVar n s (n - s) j)))))
    (hh1eq : (cur.getD ih1 (.falsum, .hyp 0)).1 = phpHoleFormula n s i i' j)
    (hh2eq : (cur.getD ih2 (.falsum, .hyp 0)).1 = phpHoleFormula n s i (n - s) j)
    (hh3eq : (cur.getD ih3 (.falsum, .hyp 0)).1 = phpHoleFormula n s i' (n - s) j)
    (hh4eq : (cur.getD ih4 (.falsum, .hyp 0)).1 = phpHoleFormula n s i i' (n - s - 1)) :
    ∃ u6, IsQBFeFregeDeriv (phpPCNF n) u6 ∧
      (∀ e ∈ u6, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      (∀ e ∈ u6, formulaSize e.1 ≤ phpSizeBound n) ∧
      (∀ e ∈ u6, ∀ i u b, e.2 ≠ .univRed i u b) ∧
      (∀ e ∈ u6, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
      extVarsBefore u6 u6.length = extVarsBefore cur cur.length ∧
      (∃ ext, u6 = cur ++ ext) ∧
      (u6.getD (u6.length - 1) (.falsum, .hyp 0)).1 =
        .imp (.atom (stageVar n (s + 1) i j))
          (.imp (Proposition.or (.atom (stageVar n s i' j))
            (.and (.atom (stageVar n s i' (n - s - 1)))
              (.atom (stageVar n s (n - s) j)))) .falsum) ∧
      0 < u6.length ∧
      u6.length ≤ cur.length + (80 + 3 * phpMaxSchemaLen) := by
  set m := n - s
  set m' := m - 1
  have him : i < m := hii'.trans hi'm
  set e₁ : Formula ℕ := .atom (stageVar n (s + 1) i j)
  set a₁ : Formula ℕ := .atom (stageVar n s i j)
  set b₁ : Formula ℕ := .atom (stageVar n s i m')
  set a₂ : Formula ℕ := .atom (stageVar n s i' j)
  set b₂ : Formula ℕ := .atom (stageVar n s i' m')
  set cF : Formula ℕ := .atom (stageVar n s m j)
  set yF : Formula ℕ := .imp (.or a₂ (.and b₂ cF)) .falsum
  have hVlt : ∀ x ∈ ([e₁, a₁, b₁, a₂, b₂, cF] : List (Formula ℕ)),
      ∀ v ∈ formulaVars x, v < (s + 2) * ((n + 1) * n) := fun x hx v hv ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [e₁, a₁, b₁, a₂, b₂, cF, formulaVars_atom, List.mem_singleton] at hv <;> subst hv
    · exact stageVar_lt (n := n) (by omega) (by omega)
    · exact (stageVar_lt (n := n) (s := s) (by omega) (by omega)).trans
        (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.succ_pos n) (by omega)))
    · exact (stageVar_lt (n := n) (s := s) (by omega) (by omega)).trans
        (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.succ_pos n) (by omega)))
    · exact (stageVar_lt (n := n) (s := s) (by omega) (by omega)).trans
        (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.succ_pos n) (by omega)))
    · exact (stageVar_lt (n := n) (s := s) (by omega) (by omega)).trans
        (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.succ_pos n) (by omega)))
    · exact (stageVar_lt (n := n) (s := s) (by omega) (by omega)).trans
        (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.succ_pos n) (by omega)))
  -- Step C1: `schemaPHPHoleA` -> `a₁ → (a₂ ∨ (b₂ ∧ cF)) → ⊥`
  obtain ⟨hd1, h1, hv1, hs1, hnu1, hel1, hExt1⟩ :=
    append_instSchema_php (s := s + 1) hdC checkSchemaB_schemaPHPHoleA ![a₁, a₂, b₂, cF]
      (fun p ↦ by fin_cases p <;> exact hVlt _ (by simp))
      (fun p ↦ by fin_cases p <;> simp [a₁, a₂, b₂, cF])
      phpTok_schemaPHPHoleA_le
  simp only [SchemaFormula.inst_imp, SchemaFormula.inst_or, SchemaFormula.inst_and,
    SchemaFormula.inst_falsum, SchemaFormula.inst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h1
  set u1 := cur ++ instSchema schemaPHPHoleA ![a₁, a₂, b₂, cF] cur.length
  have hu1Len : cur.length < u1.length := by
    rw [show u1.length = cur.length + _ from List.length_append]
    exact Nat.lt_add_of_pos_right (length_pos_instSchema_of_checkSchemaB
      checkSchemaB_schemaPHPHoleA ![a₁, a₂, b₂, cF] cur.length)
  obtain ⟨hd1a, h1a⟩ := isQBFeFregeDeriv_append_mp hd1 (i := ih1) (j := u1.length - 1)
    (hih1.trans hu1Len) (by omega)
    (by rw [getD_append_left hih1]; exact hh1eq) h1
  set u1a := u1 ++ [(_, .mp ih1 (u1.length - 1))]
  have hu1aLen : u1a.length = u1.length + 1 := List.length_append
  obtain ⟨hd1b, h1b⟩ := isQBFeFregeDeriv_append_mp hd1a (i := ih2) (j := u1.length)
    (by rw [hu1aLen]; exact hih2.trans (by omega)) (by rw [hu1aLen]; omega)
    (by rw [getD_append_left (hih2.trans hu1Len), getD_append_left hih2]; exact hh2eq) h1a
  set u2 := u1a ++ [(_, .mp ih2 u1.length)]
  have hu2Len : u2.length = u1a.length + 1 := List.length_append
  -- Step C2: `schemaPHPHoleBC` -> `(b₁ ∧ cF) → (a₂ ∨ (b₂ ∧ cF)) → ⊥`
  obtain ⟨hd2, h2, hv2, hs2, hnu2, hel2, hExt2⟩ :=
    append_instSchema_php (s := s + 1) hd1b checkSchemaB_schemaPHPHoleBC ![a₂, b₁, b₂, cF]
      (fun p ↦ by fin_cases p <;> exact hVlt _ (by simp))
      (fun p ↦ by fin_cases p <;> simp [a₂, b₁, b₂, cF])
      phpTok_schemaPHPHoleBC_le
  simp only [SchemaFormula.inst_imp, SchemaFormula.inst_or, SchemaFormula.inst_and,
    SchemaFormula.inst_falsum, SchemaFormula.inst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h2
  set u3 := u2 ++ instSchema schemaPHPHoleBC ![a₂, b₁, b₂, cF] u2.length
  have hu3Len : u2.length < u3.length := by
    rw [show u3.length = u2.length + _ from List.length_append]
    exact Nat.lt_add_of_pos_right (length_pos_instSchema_of_checkSchemaB
      checkSchemaB_schemaPHPHoleBC ![a₂, b₁, b₂, cF] u2.length)
  have hsub_u2 : ∃ ext, u2 = cur ++ ext := by
    simp only [u2, u1a, u1, List.append_assoc]; exact ⟨_, rfl⟩
  obtain ⟨hd2a, h2a⟩ := isQBFeFregeDeriv_append_mp hd2 (i := ih3) (j := u3.length - 1)
    (hih3.trans (by omega)) (by omega)
    (by
      obtain ⟨ext, hex⟩ := hsub_u2
      have h := getD_append_left (ext := ext) hih3
      rw [← hex] at h
      rw [getD_append_left (hih3.trans (by omega))]
      exact h.trans hh3eq) h2
  set u3a := u3 ++ [(_, .mp ih3 (u3.length - 1))]
  have hu3aLen : u3a.length = u3.length + 1 := List.length_append
  obtain ⟨hd2b, h2b⟩ := isQBFeFregeDeriv_append_mp hd2a (i := ih4) (j := u3.length)
    (hih4.trans (by omega)) (by rw [hu3aLen]; omega)
    (by
      obtain ⟨ext, hex⟩ := hsub_u2
      have h := getD_append_left (ext := ext) hih4
      rw [← hex] at h
      rw [getD_append_left (hih4.trans (by omega)), getD_append_left (hih4.trans (by omega))]
      exact h.trans hh4eq) h2a
  set u4 := u3a ++ [(_, .mp ih4 u3.length)]
  have hu4Len : u4.length = u3a.length + 1 := List.length_append
  -- Step C3: `schemaOrElimDef` -> `e₁ → (a₂ ∨ (b₂ ∧ cF)) → ⊥`
  have hV_and1 : ∀ v ∈ formulaVars (.and b₁ cF), v < (s + 2) * ((n + 1) * n) := fun v hv ↦ by
    simp only [formulaVars_and, List.mem_append] at hv
    rcases hv with h | h <;> exact hVlt _ (by simp) v h
  have hV_or2 : ∀ v ∈ formulaVars (.or a₂ (.and b₂ cF)), v < (s + 2) * ((n + 1) * n) :=
    fun v hv ↦ by
      simp only [formulaVars_or, formulaVars_and, List.mem_append] at hv
      rcases hv with h | h | h <;> exact hVlt _ (by simp) v h
  have hV_yF : ∀ v ∈ formulaVars yF, v < (s + 2) * ((n + 1) * n) := fun v hv ↦ by
    simp only [yF, formulaVars_imp, formulaVars_falsum, List.append_nil] at hv
    exact hV_or2 v hv
  obtain ⟨hd3, h3, hv3, hs3, hnu3, hel3, hExt3⟩ :=
    append_instSchema_php (s := s + 1) hd2b checkSchemaB_schemaOrElimDef
      ![e₁, a₁, .and b₁ cF, yF]
      (fun p ↦ by
        fin_cases p
        · exact hVlt _ (by simp)
        · exact hVlt _ (by simp)
        · exact hV_and1
        · exact hV_yF)
      (fun p ↦ by fin_cases p <;> simp [e₁, a₁, b₁, cF, yF, a₂, b₂])
      phpTok_schemaOrElimDef_le
  simp only [SchemaFormula.inst_imp, SchemaFormula.inst_iff, SchemaFormula.inst_or,
    SchemaFormula.inst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue] at h3
  set u5 := u4 ++ instSchema schemaOrElimDef ![e₁, a₁, .and b₁ cF, yF] u4.length
  have hu5Len : u4.length < u5.length := by
    rw [show u5.length = u4.length + _ from List.length_append]
    exact Nat.lt_add_of_pos_right (length_pos_instSchema_of_checkSchemaB
      checkSchemaB_schemaOrElimDef ![e₁, a₁, .and b₁ cF, yF] u4.length)
  have hsub_u5 : ∃ ext, u5 = cur ++ ext := by
    simp only [u5, u4, u3a, u3, u2, u1a, u1, List.append_assoc]; exact ⟨_, rfl⟩
  obtain ⟨hd3a, h3a⟩ := isQBFeFregeDeriv_append_mp hd3 (i := id1) (j := u5.length - 1)
    (hid1.trans (by omega)) (by omega)
    (by
      obtain ⟨ext, hex⟩ := hsub_u5
      have h := getD_append_left (ext := ext) hid1
      rw [← hex] at h
      exact h.trans hd1eq) h3
  set u5a := u5 ++ [(_, .mp id1 (u5.length - 1))]
  have hu5aLen : u5a.length = u5.length + 1 := List.length_append
  obtain ⟨hd3b, h3b⟩ := isQBFeFregeDeriv_append_mp hd3a (i := u1a.length) (j := u5.length)
    (by omega) (by rw [hu5aLen]; omega)
    (by
      have hs' : ∃ ext, u5a = u2 ++ ext := by
        simp only [u5a, u5, u4, u3a, u3, List.append_assoc]; exact ⟨_, rfl⟩
      obtain ⟨ext, hex⟩ := hs'
      have h := getD_append_left (ext := ext) (show u1a.length < u2.length by omega)
      rw [← hex] at h
      exact h.trans h1b) h3a
  set u5b := u5a ++ [(_, .mp u1a.length u5.length)]
  have hu5bLen : u5b.length = u5a.length + 1 := List.length_append
  obtain ⟨hd3c, h3c⟩ := isQBFeFregeDeriv_append_mp hd3b (i := u3a.length) (j := u5a.length)
    (by omega) (by rw [hu5bLen]; omega)
    (by
      have hs' : ∃ ext, u5b = u4 ++ ext := by
        simp only [u5b, u5a, u5, List.append_assoc]; exact ⟨_, rfl⟩
      obtain ⟨ext, hex⟩ := hs'
      have h := getD_append_left (ext := ext) (show u3a.length < u4.length by omega)
      rw [← hex] at h
      exact h.trans h2b) h3b
  set u6 := u5b ++ [(_, .mp u3a.length u5a.length)]
  have hu6Len : u6.length = u5b.length + 1 := List.length_append
  have hlenU6 : u6.length ≤ cur.length + (80 + 3 * phpMaxSchemaLen) := by
    have hSc1 := length_instSchema_schemaPHPHoleA_le ![a₁, a₂, b₂, cF] cur.length
    have hSc2 := length_instSchema_schemaPHPHoleBC_le ![a₂, b₁, b₂, cF] u2.length
    have hSc3 := length_instSchema_schemaOrElimDef_le ![e₁, a₁, .and b₁ cF, yF] u4.length
    have hL1 : u1.length ≤ cur.length + phpMaxSchemaLen := by
      rw [show u1.length = cur.length + _ from List.length_append]; exact Nat.add_le_add_left hSc1 _
    have hL3 : u3.length ≤ u2.length + phpMaxSchemaLen := by
      rw [show u3.length = u2.length + _ from List.length_append]; exact Nat.add_le_add_left hSc2 _
    have hL5 : u5.length ≤ u4.length + phpMaxSchemaLen := by
      rw [show u5.length = u4.length + _ from List.length_append]; exact Nat.add_le_add_left hSc3 _
    generalize phpMaxSchemaLen = K at hL1 hL3 hL5 ⊢
    omega
  have hu6Clean :
      (∀ e ∈ u6, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      (∀ e ∈ u6, formulaSize e.1 ≤ phpSizeBound n) ∧
      (∀ e ∈ u6, ∀ i u b, e.2 ≠ .univRed i u b) ∧
      (∀ e ∈ u6, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
      extVarsBefore u6 u6.length = extVarsBefore cur cur.length := by
    have hPB := phpSizeBound_ge_500 n
    have ⟨p1, q1, r1, s1, e1⟩ :=
      php_sc_clean (u' := u1) rfl hv1 hs1 hnu1 hel1 hExt1 hvC hsC hnuC helC
    have ⟨p1a, q1a, r1a, s1a, e1a⟩ := php_mp_clean (u' := u1a) rfl
      (by repeat first | apply formulaVars_imp_lt | exact formulaVars_falsum_lt |
            exact hVlt _ (by simp))
      (by simp only [a₁, a₂, b₂, cF, formulaSize_imp, formulaSize_or, formulaSize_and,
        formulaSize_atom, formulaSize_falsum]; omega) p1 q1 r1 s1
    have ⟨p2, q2, r2, s2, e2⟩ := php_mp_clean (u' := u2) rfl
      (by repeat first | apply formulaVars_imp_lt | exact formulaVars_falsum_lt |
            exact hVlt _ (by simp))
      (by simp only [a₁, a₂, b₂, cF, formulaSize_imp, formulaSize_or, formulaSize_and,
        formulaSize_atom, formulaSize_falsum]; omega) p1a q1a r1a s1a
    have ⟨p3, q3, r3, s3, e3⟩ :=
      php_sc_clean (u' := u3) rfl hv2 hs2 hnu2 hel2 hExt2 p2 q2 r2 s2
    have ⟨p3a, q3a, r3a, s3a, e3a⟩ := php_mp_clean (u' := u3a) rfl
      (by repeat first | apply formulaVars_imp_lt | exact formulaVars_falsum_lt |
            exact hVlt _ (by simp))
      (by simp only [a₂, b₁, b₂, cF, formulaSize_imp, formulaSize_or, formulaSize_and,
        formulaSize_atom, formulaSize_falsum]; omega) p3 q3 r3 s3
    have ⟨p4, q4, r4, s4, e4⟩ := php_mp_clean (u' := u4) rfl
      (by repeat first | apply formulaVars_imp_lt | exact formulaVars_falsum_lt |
            exact hVlt _ (by simp))
      (by simp only [a₂, b₁, b₂, cF, formulaSize_imp, formulaSize_or, formulaSize_and,
        formulaSize_atom, formulaSize_falsum]; omega) p3a q3a r3a s3a
    have ⟨p5, q5, r5, s5, e5⟩ :=
      php_sc_clean (u' := u5) rfl hv3 hs3 hnu3 hel3 hExt3 p4 q4 r4 s4
    have ⟨p5a, q5a, r5a, s5a, e5a⟩ := php_mp_clean (u' := u5a) rfl
      (by dsimp only [yF]
          repeat first | apply formulaVars_imp_lt | exact formulaVars_falsum_lt |
            exact hVlt _ (by simp))
      (by simp only [e₁, a₁, b₁, cF, yF, a₂, b₂, formulaSize_imp, formulaSize_or, formulaSize_and,
        formulaSize_atom, formulaSize_falsum]; omega) p5 q5 r5 s5
    have ⟨p5b, q5b, r5b, s5b, e5b⟩ := php_mp_clean (u' := u5b) rfl
      (by dsimp only [yF]
          repeat first | apply formulaVars_imp_lt | exact formulaVars_falsum_lt |
            exact hVlt _ (by simp))
      (by simp only [e₁, b₁, cF, yF, a₂, b₂, formulaSize_imp, formulaSize_or, formulaSize_and,
        formulaSize_atom, formulaSize_falsum]; omega) p5a q5a r5a s5a
    have ⟨p6, q6, r6, s6, e6⟩ := php_mp_clean (u' := u6) rfl
      (by dsimp only [yF]
          repeat first | apply formulaVars_imp_lt | exact formulaVars_falsum_lt |
            exact hVlt _ (by simp))
      (by simp only [e₁, yF, a₂, b₂, cF, formulaSize_imp, formulaSize_or, formulaSize_and,
        formulaSize_atom, formulaSize_falsum]; omega) p5b q5b r5b s5b
    exact ⟨p6, q6, r6, s6, e6.trans (e5b.trans (e5a.trans (e5.trans (e4.trans (e3a.trans (e3.trans
      (e2.trans (e1a.trans e1))))))))⟩
  exact ⟨u6, hd3c, hu6Clean.1, hu6Clean.2.1, hu6Clean.2.2.1, hu6Clean.2.2.2.1, hu6Clean.2.2.2.2,
    by simp only [u6, u5b, u5a, u5, u4, u3a, u3, u2, u1a, u1, List.append_assoc]; exact ⟨_, rfl⟩,
    by rw [hu6Len]; simpa only [Nat.add_sub_cancel] using h3c, by omega, hlenU6⟩

/-- Steps C4–C7 of the single-triple hole-clause derivation: given `e₁ → (a₂ ∨ (b₂ ∧ cF)) → ⊥`
at the end of `u6`, derive `phpHoleFormula n (s + 1) i i' j`. -/
private theorem phpStageHole_part2 {n s i i' j : ℕ} (hs : s < n)
    (hii' : i < i') (hi'm : i' < n - s) (hjm' : j < n - s - 1)
    {u6 : List (Formula ℕ × QBFeFregeStep)}
    (hd3c : IsQBFeFregeDeriv (phpPCNF n) u6)
    (hv6 : ∀ e ∈ u6, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n))
    (hs6 : ∀ e ∈ u6, formulaSize e.1 ≤ phpSizeBound n)
    (hnu6 : ∀ e ∈ u6, ∀ i u b, e.2 ≠ .univRed i u b)
    (hel6 : ∀ e ∈ u6, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1)
    (hu6pos : 0 < u6.length)
    (h3c : (u6.getD (u6.length - 1) (.falsum, .hyp 0)).1 =
      .imp (.atom (stageVar n (s + 1) i j))
        (.imp (Proposition.or (.atom (stageVar n s i' j))
          (.and (.atom (stageVar n s i' (n - s - 1))) (.atom (stageVar n s (n - s) j)))) .falsum))
    {id2 : ℕ} (hid2 : id2 < u6.length)
    (hd2eq : (u6.getD id2 (.falsum, .hyp 0)).1 =
      formulaIff (.atom (stageVar n (s + 1) i' j))
        (Proposition.or (.atom (stageVar n s i' j))
          (.and (.atom (stageVar n s i' (n - s - 1))) (.atom (stageVar n s (n - s) j))))) :
    ∃ u13, IsQBFeFregeDeriv (phpPCNF n) u13 ∧
      (∀ e ∈ u13, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      (∀ e ∈ u13, formulaSize e.1 ≤ phpSizeBound n) ∧
      (∀ e ∈ u13, ∀ i u b, e.2 ≠ .univRed i u b) ∧
      (∀ e ∈ u13, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
      extVarsBefore u13 u13.length = extVarsBefore u6 u6.length ∧
      (∃ ext, u13 = u6 ++ ext) ∧
      (u13.getD (u13.length - 1) (.falsum, .hyp 0)).1 = phpHoleFormula n (s + 1) i i' j ∧
      0 < u13.length ∧
      u13.length ≤ u6.length + (60 + 3 * phpMaxSchemaLen) := by
  set m := n - s
  set m' := m - 1
  have him : i < m := hii'.trans hi'm
  set e₁ : Formula ℕ := .atom (stageVar n (s + 1) i j)
  set e₂ : Formula ℕ := .atom (stageVar n (s + 1) i' j)
  set a₂ : Formula ℕ := .atom (stageVar n s i' j)
  set b₂ : Formula ℕ := .atom (stageVar n s i' m')
  set cF : Formula ℕ := .atom (stageVar n s m j)
  have hVlt : ∀ x ∈ ([e₁, e₂, a₂, b₂, cF] : List (Formula ℕ)),
      ∀ v ∈ formulaVars x, v < (s + 2) * ((n + 1) * n) := fun x hx v hv ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      simp only [e₁, e₂, a₂, b₂, cF, formulaVars_atom, List.mem_singleton] at hv <;> subst hv
    · exact stageVar_lt (n := n) (by omega) (by omega)
    · exact stageVar_lt (n := n) (by omega) (by omega)
    · exact (stageVar_lt (n := n) (s := s) (by omega) (by omega)).trans
        (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.succ_pos n) (by omega)))
    · exact (stageVar_lt (n := n) (s := s) (by omega) (by omega)).trans
        (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.succ_pos n) (by omega)))
    · exact (stageVar_lt (n := n) (s := s) (by omega) (by omega)).trans
        (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.succ_pos n) (by omega)))
  have hV_or2 : ∀ v ∈ formulaVars (.or a₂ (.and b₂ cF)), v < (s + 2) * ((n + 1) * n) :=
    fun v hv ↦ by
      simp only [formulaVars_or, formulaVars_and, List.mem_append] at hv
      rcases hv with h | h | h <;> exact hVlt _ (by simp) v h
  -- Step C4: `schemaContraSymm` -> `(a₂ ∨ (b₂ ∧ cF)) → e₁ → ⊥`
  obtain ⟨hd4, h4, hv4, hs4, hnu4, hel4, hExt4⟩ :=
    append_instSchema_php (s := s + 1) hd3c checkSchemaB_schemaContraSymm
      ![e₁, .or a₂ (.and b₂ cF)]
      (fun p ↦ by
        fin_cases p
        · exact hVlt _ (by simp)
        · exact hV_or2)
      (fun p ↦ by fin_cases p <;> simp [e₁, a₂, b₂, cF])
      phpTok_schemaContraSymm_le
  simp only [SchemaFormula.inst_imp, SchemaFormula.inst_falsum, SchemaFormula.inst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h4
  set u7 := u6 ++ instSchema schemaContraSymm ![e₁, .or a₂ (.and b₂ cF)] u6.length
  have hu7Len : u6.length < u7.length := by
    rw [show u7.length = u6.length + _ from List.length_append]
    exact Nat.lt_add_of_pos_right (length_pos_instSchema_of_checkSchemaB
      checkSchemaB_schemaContraSymm ![e₁, .or a₂ (.and b₂ cF)] u6.length)
  obtain ⟨hd4a, h4a⟩ := isQBFeFregeDeriv_append_mp hd4 (i := u6.length - 1) (j := u7.length - 1)
    (by omega) (by omega) (by rw [getD_append_left (by omega)]; exact h3c) h4
  set u8 := u7 ++ [(_, .mp (u6.length - 1) (u7.length - 1))]
  have hu8Len : u8.length = u7.length + 1 := List.length_append
  -- Step C5: `schemaIffMpL` on `def(e₂)` -> `e₂ → (a₂ ∨ (b₂ ∧ cF))`
  obtain ⟨hd5, h5, hv5, hs5, hnu5, hel5, hExt5⟩ :=
    append_instSchema_php (s := s + 1) hd4a checkSchemaB_schemaIffMpL
      ![e₂, .or a₂ (.and b₂ cF)]
      (fun p ↦ by
        fin_cases p
        · exact hVlt _ (by simp)
        · exact hV_or2)
      (fun p ↦ by fin_cases p <;> simp [e₂, a₂, b₂, cF])
      phpTok_schemaIffMpL_le
  simp only [SchemaFormula.inst_imp, SchemaFormula.inst_iff, SchemaFormula.inst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h5
  set u9 := u8 ++ instSchema schemaIffMpL ![e₂, .or a₂ (.and b₂ cF)] u8.length
  have hu9Len : u8.length < u9.length := by
    rw [show u9.length = u8.length + _ from List.length_append]
    exact Nat.lt_add_of_pos_right (length_pos_instSchema_of_checkSchemaB
      checkSchemaB_schemaIffMpL ![e₂, .or a₂ (.and b₂ cF)] u8.length)
  have hsub_u9 : ∃ ext, u9 = u6 ++ ext := by
    simp only [u9, u8, u7, List.append_assoc]; exact ⟨_, rfl⟩
  obtain ⟨hd5a, h5a⟩ := isQBFeFregeDeriv_append_mp hd5 (i := id2) (j := u9.length - 1)
    (hid2.trans (by omega)) (by omega)
    (by
      obtain ⟨ext, hex⟩ := hsub_u9
      have h := getD_append_left (ext := ext) hid2
      rw [← hex] at h
      exact h.trans hd2eq) h5
  set u10 := u9 ++ [(_, .mp id2 (u9.length - 1))]
  have hu10Len : u10.length = u9.length + 1 := List.length_append
  -- Step C6: `chunkTrans` -> `e₂ → e₁ → ⊥`
  obtain ⟨hd6, hlen6, h6⟩ := isQBFeFregeDeriv_append_chunkTrans hd5a
    (iAB := u9.length) (iBC := u7.length) e₂ (.or a₂ (.and b₂ cF)) (.imp e₁ .falsum)
    (by rw [hu10Len]; omega) (by omega) h5a
    (by
      have hs' : ∃ ext, u10 = u8 ++ ext := by
        simp only [u10, u9, List.append_assoc]; exact ⟨_, rfl⟩
      obtain ⟨ext, hex⟩ := hs'
      have h := getD_append_left (ext := ext) (show u7.length < u8.length by omega)
      rw [← hex] at h
      exact h.trans h4a)
  set u11 := u10 ++ chunkTrans e₂ (.or a₂ (.and b₂ cF))
    (.imp e₁ .falsum) u9.length u7.length u10.length
  have hu11Len : u11.length = u10.length + 5 := by
    rw [show u11.length = u10.length + _ from List.length_append, hlen6]
  -- Step C7: `schemaContraSymm` -> `e₁ → e₂ → ⊥ = phpHoleFormula n (s + 1) i i' j`
  obtain ⟨hd7, h7, hv7, hs7, hnu7, hel7, hExt7⟩ :=
    append_instSchema_php (s := s + 1) hd6 checkSchemaB_schemaContraSymm ![e₂, e₁]
      (fun p ↦ by fin_cases p <;> exact hVlt _ (by simp))
      (fun p ↦ by fin_cases p <;> simp [e₁, e₂])
      phpTok_schemaContraSymm_le
  simp only [SchemaFormula.inst_imp, SchemaFormula.inst_falsum, SchemaFormula.inst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h7
  set u12 := u11 ++ instSchema schemaContraSymm ![e₂, e₁] u11.length
  have hu12Len : u11.length < u12.length := by
    rw [show u12.length = u11.length + _ from List.length_append]
    exact Nat.lt_add_of_pos_right (length_pos_instSchema_of_checkSchemaB
      checkSchemaB_schemaContraSymm ![e₂, e₁] u11.length)
  obtain ⟨hd7a, h7a⟩ := isQBFeFregeDeriv_append_mp hd7
    (i := u11.length - 1) (j := u12.length - 1)
    (by omega) (by omega)
    (by rw [getD_append_left (by omega)]; exact h6) h7
  set u13 := u12 ++ [(_, .mp (u11.length - 1) (u12.length - 1))]
  have hlenU13 : u13.length ≤ u6.length + (60 + 3 * phpMaxSchemaLen) := by
    have hSc4 := length_instSchema_schemaContraSymm_le ![e₁, .or a₂ (.and b₂ cF)] u6.length
    have hSc5 := length_instSchema_schemaIffMpL_le ![e₂, .or a₂ (.and b₂ cF)] u8.length
    have hSc7 := length_instSchema_schemaContraSymm_le ![e₂, e₁] u11.length
    have hL7 : u7.length ≤ u6.length + phpMaxSchemaLen := by
      rw [show u7.length = u6.length + _ from List.length_append]; exact Nat.add_le_add_left hSc4 _
    have hL9 : u9.length ≤ u8.length + phpMaxSchemaLen := by
      rw [show u9.length = u8.length + _ from List.length_append]; exact Nat.add_le_add_left hSc5 _
    have hL12 : u12.length ≤ u11.length + phpMaxSchemaLen := by
      rw [show u12.length = u11.length + _ from List.length_append]
      exact Nat.add_le_add_left hSc7 _
    have hL13 : u13.length = u12.length + 1 := List.length_append
    generalize phpMaxSchemaLen = K at hL7 hL9 hL12 ⊢
    omega
  have hu13Clean :
      (∀ e ∈ u13, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      (∀ e ∈ u13, formulaSize e.1 ≤ phpSizeBound n) ∧
      (∀ e ∈ u13, ∀ i u b, e.2 ≠ .univRed i u b) ∧
      (∀ e ∈ u13, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
      extVarsBefore u13 u13.length = extVarsBefore u6 u6.length := by
    have hPB := phpSizeBound_ge_500 n
    have ⟨p7, q7, r7, s7, e7⟩ :=
      php_sc_clean (u' := u7) rfl hv4 hs4 hnu4 hel4 hExt4 hv6 hs6 hnu6 hel6
    have ⟨p8, q8, r8, s8, e8⟩ := php_mp_clean (u' := u8) rfl
      (by repeat first | apply formulaVars_imp_lt | exact formulaVars_falsum_lt |
            exact hVlt _ (by simp))
      (by simp only [e₁, a₂, b₂, cF, formulaSize_imp, formulaSize_or, formulaSize_and,
        formulaSize_atom, formulaSize_falsum]; omega) p7 q7 r7 s7
    have ⟨p9, q9, r9, s9, e9⟩ :=
      php_sc_clean (u' := u9) rfl hv5 hs5 hnu5 hel5 hExt5 p8 q8 r8 s8
    have ⟨p10, q10, r10, s10, e10⟩ := php_mp_clean (u' := u10) rfl
      (by repeat first | apply formulaVars_imp_lt | exact hVlt _ (by simp))
      (by simp only [e₂, a₂, b₂, cF, formulaSize_imp, formulaSize_or, formulaSize_and,
        formulaSize_atom]; omega) p9 q9 r9 s9
    have hTrC : (∀ e ∈ chunkTrans e₂ (.or a₂ (.and b₂ cF)) (.imp e₁ .falsum)
          u9.length u7.length u10.length,
        ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
        (∀ e ∈ chunkTrans e₂ (.or a₂ (.and b₂ cF))
          (.imp e₁ .falsum) u9.length u7.length u10.length,
        formulaSize e.1 ≤ phpSizeBound n) ∧
        (∀ e ∈ chunkTrans e₂ (.or a₂ (.and b₂ cF))
          (.imp e₁ .falsum) u9.length u7.length u10.length,
        ∀ i u b, e.2 ≠ .univRed i u b) ∧
        (∀ e ∈ chunkTrans e₂ (.or a₂ (.and b₂ cF))
          (.imp e₁ .falsum) u9.length u7.length u10.length,
        ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
        extVarsBefore u11 u11.length = extVarsBefore u10 u10.length := by
      refine ⟨formulaVars_chunkTrans (hVlt _ (by simp)) hV_or2
          (formulaVars_imp_lt (hVlt _ (by simp)) formulaVars_falsum_lt),
        fun e he ↦ (formulaSize_chunkTrans he).trans (by
          simp only [e₁, e₂, a₂, b₂, cF, formulaSize_imp, formulaSize_or, formulaSize_and,
            formulaSize_atom, formulaSize_falsum]; omega),
        fun e he ↦ (step_clean_chunkTrans he).1,
        fun e he x lv θ hst ↦ absurd hst ((step_clean_chunkTrans he).2 x lv θ),
        extVarsBefore_append_of_no_ext fun e he ↦ (step_clean_chunkTrans he).2⟩
    have ⟨p11, q11, r11, s11, e11⟩ :=
      php_sc_clean (u' := u11) rfl hTrC.1 hTrC.2.1 hTrC.2.2.1 hTrC.2.2.2.1 hTrC.2.2.2.2
        p10 q10 r10 s10
    have ⟨p12, q12, r12, s12, e12⟩ :=
      php_sc_clean (u' := u12) rfl hv7 hs7 hnu7 hel7 hExt7 p11 q11 r11 s11
    have ⟨p13, q13, r13, s13, e13⟩ := php_mp_clean (u' := u13) rfl
      (by repeat first | apply formulaVars_imp_lt | exact formulaVars_falsum_lt |
            exact hVlt _ (by simp))
      (by simp only [e₁, e₂, formulaSize_imp, formulaSize_atom, formulaSize_falsum]; omega)
      p12 q12 r12 s12
    exact ⟨p13, q13, r13, s13,
      e13.trans (e12.trans (e11.trans (e10.trans (e9.trans (e8.trans e7)))))⟩
  exact ⟨u13, hd7a, hu13Clean.1, hu13Clean.2.1, hu13Clean.2.2.1, hu13Clean.2.2.2.1,
    hu13Clean.2.2.2.2,
    by simp only [u13, u12, u11, u10, u9, u8, u7, List.append_assoc]; exact ⟨_, rfl⟩,
    by rw [show u13.length = u12.length + 1 from List.length_append, Nat.add_sub_cancel]; exact h7a,
    by rw [show u13.length = u12.length + 1 from List.length_append]; omega, hlenU13⟩

/-- Single-triple hole-clause derivation for Cook's stage reduction (Step C). -/
private theorem phpStageHole_one {n s i i' j : ℕ} (hs : s < n)
    (hii' : i < i') (hi'm : i' < n - s) (hjm' : j < n - s - 1)
    {cur : List (Formula ℕ × QBFeFregeStep)}
    (hdC : IsQBFeFregeDeriv (phpPCNF n) cur)
    (hvC : ∀ e ∈ cur, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n))
    (hsC : ∀ e ∈ cur, formulaSize e.1 ≤ phpSizeBound n)
    (hnuC : ∀ e ∈ cur, ∀ i u b, e.2 ≠ .univRed i u b)
    (helC : ∀ e ∈ cur, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1)
    {id1 id2 ih1 ih2 ih3 ih4 : ℕ}
    (hid1 : id1 < cur.length) (hid2 : id2 < cur.length)
    (hih1 : ih1 < cur.length) (hih2 : ih2 < cur.length)
    (hih3 : ih3 < cur.length) (hih4 : ih4 < cur.length)
    (hd1eq : (cur.getD id1 (.falsum, .hyp 0)).1 =
      formulaIff (.atom (stageVar n (s + 1) i j))
        (Proposition.or (.atom (stageVar n s i j))
          (.and (.atom (stageVar n s i (n - s - 1))) (.atom (stageVar n s (n - s) j)))))
    (hd2eq : (cur.getD id2 (.falsum, .hyp 0)).1 =
      formulaIff (.atom (stageVar n (s + 1) i' j))
        (Proposition.or (.atom (stageVar n s i' j))
          (.and (.atom (stageVar n s i' (n - s - 1))) (.atom (stageVar n s (n - s) j)))))
    (hh1eq : (cur.getD ih1 (.falsum, .hyp 0)).1 = phpHoleFormula n s i i' j)
    (hh2eq : (cur.getD ih2 (.falsum, .hyp 0)).1 = phpHoleFormula n s i (n - s) j)
    (hh3eq : (cur.getD ih3 (.falsum, .hyp 0)).1 = phpHoleFormula n s i' (n - s) j)
    (hh4eq : (cur.getD ih4 (.falsum, .hyp 0)).1 = phpHoleFormula n s i i' (n - s - 1)) :
    ∃ u13, IsQBFeFregeDeriv (phpPCNF n) u13 ∧
      (∀ e ∈ u13, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      (∀ e ∈ u13, formulaSize e.1 ≤ phpSizeBound n) ∧
      (∀ e ∈ u13, ∀ i u b, e.2 ≠ .univRed i u b) ∧
      (∀ e ∈ u13, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
      extVarsBefore u13 u13.length = extVarsBefore cur cur.length ∧
      (∃ ext, u13 = cur ++ ext) ∧
      (u13.getD (u13.length - 1) (.falsum, .hyp 0)).1 = phpHoleFormula n (s + 1) i i' j ∧
      0 < u13.length ∧
      u13.length ≤ cur.length + phpHoleStepBound := by
  obtain ⟨u6, hd6, hv6, hs6, hnu6, hel6, hExt6, ⟨ext6, hu6Eq⟩, h3c, hu6pos, hlen6⟩ :=
    phpStageHole_part1 hs hii' hi'm hjm' hdC hvC hsC hnuC helC hid1 hih1 hih2 hih3 hih4
      hd1eq hh1eq hh2eq hh3eq hh4eq
  obtain ⟨u13, hd13, hv13, hs13, hnu13, hel13, hExt13, ⟨ext13, hu13Eq⟩, h7a, hu13pos, hlen13⟩ :=
    phpStageHole_part2 hs hii' hi'm hjm' hd6 hv6 hs6 hnu6 hel6 hu6pos h3c
      (id2 := id2) (by rw [hu6Eq, List.length_append]; omega)
      (by rw [hu6Eq, getD_append_left hid2]; exact hd2eq)
  refine ⟨u13, hd13, hv13, hs13, hnu13, hel13, hExt13.trans hExt6,
    ⟨ext6 ++ ext13, by rw [hu13Eq, hu6Eq, List.append_assoc]⟩, h7a, hu13pos, ?_⟩
  change u13.length ≤ cur.length + (140 + 6 * phpMaxSchemaLen)
  generalize phpMaxSchemaLen = K at hlen6 hlen13 ⊢
  omega

/-- Cook's stage reduction: given a `QBF-eFrege` state for stage `s < n`,
advance to stage `s + 1`. -/
private theorem phpStageState_succ {n s : ℕ} (hs : s < n) {ls : List (Formula ℕ × QBFeFregeStep)}
    (hSt : PHPStageState n s ls) :
    ∃ ls', PHPStageState n (s + 1) ls' := by
  set m := n - s
  have hmPos : 1 ≤ m := by omega
  set m' := m - 1
  have hmEq : m = m' + 1 := by omega
  have hsubSucc : n - (s + 1) = m' := by omega
  let extSpec (i j : ℕ) : Formula ℕ × QBFeFregeStep :=
    let e := stageVar n (s + 1) i j
    let θ := Proposition.or (.atom (stageVar n s i j))
      (.and (.atom (stageVar n s i m')) (.atom (stageVar n s m j)))
    (formulaIff (.atom e) θ, .ext e 1 θ)
  let extPairs : List (ℕ × ℕ) :=
    (List.range m).flatMap fun i ↦ (List.range m').map fun j ↦ (i, j)
  let lsA : List (Formula ℕ × QBFeFregeStep) := ls ++ extPairs.map fun p ↦ extSpec p.1 p.2
  obtain ⟨hdA, hvA, heA, hsA, hnuA, helA, hdefA, hExtIdx, hlenA⟩ := phpStageExt hs hSt
  obtain ⟨lsB, hdB, hvB, hsB, hnuB, helB, hExtB, ⟨extB, hlsBEq⟩, hPigeonB, hlenB⟩ :=
    phpStagePigeon hs hSt hdA hvA hsA hnuA helA ⟨_, rfl⟩ hExtIdx
  -- Step C: derive `phpHoleFormula n (s + 1) i i' j` for every `i < i' < m, j < m'`!
  let holeTriples : List ((ℕ × ℕ) × ℕ) :=
    (List.range m).flatMap fun i ↦
      (List.range m).flatMap fun i' ↦
        if i < i' then (List.range m').map fun j ↦ ((i, i'), j) else []
  have hC : ∀ (k : ℕ) (hk : k ≤ holeTriples.length), ∃ lsC,
      IsQBFeFregeDeriv (phpPCNF n) lsC ∧
      (∀ e ∈ lsC, ∀ v ∈ formulaVars e.1, v < (s + 2) * ((n + 1) * n)) ∧
      (∀ e ∈ lsC, formulaSize e.1 ≤ phpSizeBound n) ∧
      (∀ e ∈ lsC, ∀ i u b, e.2 ≠ .univRed i u b) ∧
      (∀ e ∈ lsC, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1) ∧
      extVarsBefore lsC lsC.length = extVarsBefore lsA lsA.length ∧
      (∃ ext, lsC = lsB ++ ext) ∧
      (∀ r (hr : r < k),
        let t := holeTriples[r]'(Nat.lt_of_lt_of_le hr hk)
        ∃ idx < lsC.length,
          (lsC.getD idx (.falsum, .hyp 0)).1 = phpHoleFormula n (s + 1) t.1.1 t.1.2 t.2) ∧
      lsC.length ≤ lsB.length + k * phpHoleStepBound := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨lsB, hdB, hvB, hsB, hnuB, helB, hExtB, ⟨[], by simp⟩,
        fun _ h ↦ by omega, by simp⟩
    | succ r ih =>
      obtain ⟨cur, hdC, hvC, hsC, hnuC, helC, hExtC, ⟨extC, hcurEq⟩, hPrev, hlenC⟩ :=
        ih (Nat.le_of_succ_le hk)
      have hrLt : r < holeTriples.length := hk
      set t := holeTriples[r]
      set i := t.1.1; set i' := t.1.2; set j := t.2
      have htBounds : i < i' ∧ i' < m ∧ j < m' := by
        have hm := List.getElem_mem hrLt
        simp only [holeTriples, List.mem_flatMap, List.mem_range] at hm
        obtain ⟨a, ha, b, hb, hmem⟩ := hm
        split_ifs at hmem with hab
        · obtain ⟨c, hc, heq⟩ := List.mem_map.1 hmem
          simp only [List.mem_range] at hc
          have hi1 : a = i := congrArg (fun p ↦ p.1.1) heq
          have hi2 : b = i' := congrArg (fun p ↦ p.1.2) heq
          have hj1 : c = j := congrArg Prod.snd heq
          exact ⟨hi1 ▸ hi2 ▸ hab, hi2 ▸ hb, hj1 ▸ hc⟩
        · simp at hmem
      obtain ⟨hii', hi'm, hjm'⟩ := htBounds
      have him : i < m := hii'.trans hi'm
      have hGetA : ∀ (idx : ℕ), idx < lsA.length → idx < cur.length ∧
          (cur.getD idx (.falsum, .hyp 0)).1 = (lsA.getD idx (.falsum, .hyp 0)).1 := fun idx h ↦ by
        have hsub : ∃ ext, cur = lsA ++ ext :=
          ⟨extB ++ extC, by rw [hcurEq, hlsBEq, List.append_assoc]⟩
        obtain ⟨ext, hex⟩ := hsub
        exact ⟨by rw [hex]; simp; omega, by rw [hex, getD_append_left h]⟩
      have hGetL : ∀ (idx : ℕ), idx < ls.length → idx < cur.length ∧
          (cur.getD idx (.falsum, .hyp 0)).1 = (ls.getD idx (.falsum, .hyp 0)).1 := fun idx h ↦ by
        have h1 : idx < lsA.length := by simp [lsA]; omega
        obtain ⟨hl, hg⟩ := hGetA idx h1
        exact ⟨hl, hg.trans (by simp only [lsA]; exact getD_append_left h)⟩
      obtain ⟨id1, hid1, hd1eq⟩ := hExtIdx i him j hjm'
      obtain ⟨id2, hid2, hd2eq⟩ := hExtIdx i' hi'm j hjm'
      obtain ⟨ih1, hih1, hh1eq⟩ := hSt.hole i i' j hii' (by omega) (by omega)
      obtain ⟨ih2, hih2, hh2eq⟩ := hSt.hole i m j him (by omega) (by omega)
      obtain ⟨ih3, hih3, hh3eq⟩ := hSt.hole i' m j hi'm (by omega) (by omega)
      obtain ⟨ih4, hih4, hh4eq⟩ := hSt.hole i i' m' hii' (by omega) (by omega)
      obtain ⟨u13, hd13, hv13, hs13, hnu13, hel13, hExt13,
          ⟨ext13, hu13Eq⟩, h13eq, hpos13, hlen13⟩ :=
        phpStageHole_one hs hii' hi'm hjm' hdC hvC hsC hnuC helC
          (hGetA id1 hid1).1 (hGetA id2 hid2).1
          (hGetL ih1 hih1).1 (hGetL ih2 hih2).1 (hGetL ih3 hih3).1 (hGetL ih4 hih4).1
          ((hGetA id1 hid1).2.trans hd1eq) ((hGetA id2 hid2).2.trans hd2eq)
          ((hGetL ih1 hih1).2.trans hh1eq) ((hGetL ih2 hih2).2.trans hh2eq)
          ((hGetL ih3 hih3).2.trans hh3eq) ((hGetL ih4 hih4).2.trans hh4eq)
      refine ⟨u13, hd13, hv13, hs13, hnu13, hel13, hExt13.trans hExtC,
        ⟨extC ++ ext13, by rw [hu13Eq, hcurEq, List.append_assoc]⟩,
        fun r' hr' ↦ ?_,
        by
          have hmul : (r + 1) * phpHoleStepBound = r * phpHoleStepBound + phpHoleStepBound :=
            by rw [Nat.add_mul, Nat.one_mul]
          generalize phpHoleStepBound = K at hlenC hlen13 hmul ⊢
          omega⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr') with hlt | rfl
      · obtain ⟨idx, hidx, hg⟩ := hPrev r' hlt
        exact ⟨idx, by rw [hu13Eq]; simp; omega, by rw [hu13Eq, getD_append_left hidx]; exact hg⟩
      · exact ⟨u13.length - 1, by omega, h13eq⟩
  obtain ⟨lsC, hdC, hvC, hsC, hnuC, helC, hExtC, ⟨extC, hlsCEq⟩, hHoleC, hlenC⟩ :=
    hC holeTriples.length le_rfl
  refine ⟨lsC, ⟨hdC, hvC, fun p hp ↦ by rw [hExtC] at hp; exact heA p hp, hsC, hnuC, helC,
    fun s' hs' i hi j hj ↦ by rw [hExtC]; exact hdefA s' hs' i hi j hj,
    fun i hi ↦ ?_, fun i i' j hii' hi' hj ↦ ?_, ?_⟩⟩
  · obtain ⟨idx, hidx, hg⟩ := hPigeonB i (by omega)
    exact ⟨idx, by rw [hlsCEq]; simp; omega, by rw [hlsCEq, getD_append_left hidx]; exact hg⟩
  · have hmemT : ((i, i'), j) ∈ holeTriples := by
      simp only [holeTriples, List.mem_flatMap, List.mem_range]
      exact ⟨i, by omega, i', by omega, by simp [hii', show j < m' by omega]⟩
    obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hmemT
    obtain ⟨idx, hidx, hg⟩ := hHoleC r hr
    rw [hget] at hg; exact ⟨idx, hidx, hg⟩
  · have hHTlen : holeTriples.length ≤ m * m * m' := by
      have h1 : ∀ l : List ℕ, ∀ f : ℕ → List ((ℕ × ℕ) × ℕ), (∀ x ∈ l, (f x).length ≤ m * m') →
          (l.flatMap f).length ≤ l.length * (m * m') := fun l f hf ↦ by
        induction l with
        | nil => simp
        | cons x t ih =>
          have hfx := hf x (by simp)
          have hft := ih fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
            Nat.one_mul]
          omega
      have h2 : holeTriples.length ≤ (List.range m).length * (m * m') := by
        refine h1 (List.range m) _ fun i _ ↦ ?_
        have h3 : ∀ l : List ℕ, ∀ f : ℕ → List ((ℕ × ℕ) × ℕ), (∀ x ∈ l, (f x).length ≤ m') →
            (l.flatMap f).length ≤ l.length * m' := fun l f hf ↦ by
          induction l with
          | nil => simp
          | cons x t ih =>
            have hfx := hf x (by simp)
            have hft := ih fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)
            simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
              Nat.one_mul]
            omega
        have := h3 (List.range m) (fun i' ↦ if i < i' then (List.range m').map fun j ↦ ((i, i'),
          j) else [])
          (fun i' _ ↦ by split_ifs <;> simp)
        simpa using this
      simpa [mul_assoc] using h2
    have hprevB := hSt.lenBound
    have hstep1 : m * phpPigeonStepBound n + m * m * m' * phpHoleStepBound + (n + 1) ^ 2 ≤
        phpStageStepBound * (n + 1) ^ 3 := by
      change m * ((80 + 2 * phpMaxSchemaLen) * (n + 1) ^ 2 +
          (120 + 2 * phpMaxSchemaLen) * (n + 1)) +
        m * m * m' * (140 + 6 * phpMaxSchemaLen) + (n + 1) ^ 2 ≤
        (400 + 10 * phpMaxSchemaLen) * (n + 1) ^ 3
      exact php_stage_step_bound (by omega) (by omega)
    have hmul : (s + 1) * (phpStageStepBound * (n + 1) ^ 3) =
        s * (phpStageStepBound * (n + 1) ^ 3) + phpStageStepBound * (n + 1) ^ 3 := by
      generalize phpStageStepBound = K; ring
    rw [hmul, ← Nat.add_assoc]
    have hfin1 : lsC.length ≤ lsB.length + m * m * m' * phpHoleStepBound :=
      hlenC.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hHTlen) _)
    have hfin2 : lsC.length ≤
        ls.length + (m * phpPigeonStepBound n + m * m * m' * phpHoleStepBound + (n + 1) ^ 2) :=
      calc lsC.length
          ≤ lsB.length + m * m * m' * phpHoleStepBound := hfin1
        _ ≤ (lsA.length + m * phpPigeonStepBound n) + m * m * m' * phpHoleStepBound :=
            Nat.add_le_add_right hlenB _
        _ ≤ ((ls.length + (n + 1) ^ 2) + m * phpPigeonStepBound n) +
              m * m * m' * phpHoleStepBound :=
            Nat.add_le_add_right (Nat.add_le_add_right hlenA _) _
        _ = ls.length + (m * phpPigeonStepBound n + m * m * m' * phpHoleStepBound + (n + 1) ^ 2) :=
            add4_rearr _ _ _ _
    exact hfin2.trans (Nat.add_le_add hprevB hstep1)

private noncomputable def phpRefutPoly (C B : ℕ) : Polynomial ℕ :=
  .C C * (.X + 1) ^ 4 *
    (2 * (12 * (.C B * (.X + 1) + .C B) * (2 * (.X + 1) ^ 3 + 20) +
      3 * (.C C * (.X + 1) ^ 4) + ((.X + 1) + .X * (.X + 1) ^ 2) + 40) + 1)

private theorem eval_phpRefutPoly (C B n : ℕ) :
    (phpRefutPoly C B).eval n =
      C * (n + 1) ^ 4 *
        (2 * (12 * (B * (n + 1) + B) * (2 * (n + 1) ^ 3 + 20) +
          3 * (C * (n + 1) ^ 4) + ((n + 1) + n * (n + 1) ^ 2) + 40) + 1) := by
  simp [phpRefutPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X]

private theorem phpRefut_len_bound (K n : ℕ) :
    (n + 1) ^ 3 + n * (K * (n + 1) ^ 3) + 3 ≤ (K + 10) * (n + 1) ^ 4 := by
  have hA : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hB : n * (K * (n + 1) ^ 3) ≤ K * (n + 1) ^ 4 := by
    have hM := Nat.mul_le_mul_right (K * (n + 1) ^ 3) (by omega : n ≤ n + 1)
    rw [pow_succ]; exact hM.trans (le_of_eq (by ring))
  have hOne : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hC1 : (K + 10) * (n + 1) ^ 4 = K * (n + 1) ^ 4 + 10 * (n + 1) ^ 4 := by ring
  omega

/-- Cook's polynomial-size `QBF-eFrege` refutation of `phpPCNF n`: for every `n ≥ 1`, `phpPCNF n`
has a valid `QBF-eFrege` refutation whose bit-encoding length is bounded by a fixed polynomial in
`n`. -/
theorem exists_qbfEFrege_refutation_phpPCNF :
    ∃ q : Polynomial ℕ, ∀ n ≥ 1,
      ∃ ls : List (Formula ℕ × QBFeFregeStep),
        checkQBFeFregeDerivB (phpPCNF n) ls = true ∧
        (encList encQBFeFregeEntry ls).length ≤ q.eval n := by
  refine ⟨phpRefutPoly (phpStageStepBound + 10) (500 + 7 * phpMaxSchemaTok), fun n hn ↦ ?_⟩
  have hStage : ∀ s ≤ n, ∃ ls, PHPStageState n s ls := fun s hs ↦ by
    induction s with
    | zero => exact phpStageState_zero n hn
    | succ s ih =>
      obtain ⟨ls', hSt'⟩ := ih (by omega)
      exact phpStageState_succ (by omega) hSt'
  obtain ⟨ls, hSt⟩ := hStage n le_rfl
  obtain ⟨iBot, hiBot, hBot⟩ := hSt.pigeon 0 (by simp)
  have hBotF : phpPigeonFormula n n 0 = .falsum := phpPigeonFormula_self n 0
  rw [hBotF] at hBot
  obtain ⟨hd1, hg1⟩ := isQBFeFregeDeriv_append_ax hSt.deriv (.k .falsum .falsum)
  set ls1 : List (Formula ℕ × QBFeFregeStep) :=
    ls ++ [((FregeAxiomTag.k .falsum .falsum).formula, .ax (.k .falsum .falsum))]
  have hg1' : (ls1.getD ls.length (.falsum, .hyp 0)).1 = .imp .falsum (.imp .falsum .falsum) := hg1
  obtain ⟨hd2, hg2⟩ := isQBFeFregeDeriv_append_mp hd1 (i := iBot) (j := ls.length)
    (by simp [ls1]; omega) (by simp [ls1])
    (by rw [getD_append_left hiBot]; exact hBot) hg1'
  set ls2 : List (Formula ℕ × QBFeFregeStep) := ls1 ++ [(.imp .falsum .falsum, .mp iBot ls.length)]
  have hg2' : (ls2.getD (ls.length + 1) (.falsum, .hyp 0)).1 = .imp .falsum .falsum := by
    simpa [ls1] using hg2
  obtain ⟨hd3, hg3⟩ := isQBFeFregeDeriv_append_mp hd2 (i := iBot) (j := ls.length + 1)
    (φ := .falsum) (ψ := .falsum) (by simp [ls2, ls1]; omega) (by simp [ls2, ls1])
    (by rw [getD_append_left (by simp [ls1]; omega), getD_append_left hiBot]; exact hBot) hg2'
  set lsFinal : List (Formula ℕ × QBFeFregeStep) :=
    ls2 ++ [(.falsum, .mp iBot (ls.length + 1))]
  have hValid : checkQBFeFregeDerivB (phpPCNF n) lsFinal = true := by
    rw [checkQBFeFregeDerivB_eq_true_iff]
    refine ⟨phpPCNF_wellFormed n, by simp [lsFinal], hd3, ?_⟩
    have hidx : lsFinal.length - 1 = ls2.length := by simp [lsFinal]
    rw [hidx]; exact hg3
  refine ⟨lsFinal, hValid, ?_⟩
  have hLen : lsFinal.length ≤ (phpStageStepBound + 10) * (n + 1) ^ 4 := by
    have h1 := hSt.lenBound
    have h2 : lsFinal.length = ls.length + 3 := by simp [lsFinal, ls2, ls1]
    have h3 := phpRefut_len_bound phpStageStepBound n
    omega
  have hV : ∀ e ∈ lsFinal, ∀ v ∈ formulaVars e.1, v ≤ (n + 1) ^ 3 := fun e he v hv ↦ by
    have hmem : e ∈ ls ∨ e.1 = .imp .falsum (.imp .falsum .falsum) ∨ e.1 = .imp .falsum .falsum ∨
        e.1 = .falsum := by
      simp only [lsFinal, ls2, ls1, FregeAxiomTag.formula_k, List.mem_append,
        List.mem_singleton] at he
      rcases he with ((h | rfl) | rfl) | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hmem with h | h | h | h
    · have h1 := hSt.varsLt e h v hv
      have h2 : (n + 1) * ((n + 1) * n) ≤ (n + 1) ^ 3 := by
        have hM : (n + 1) * ((n + 1) * n) ≤ (n + 1) * ((n + 1) * (n + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ n))
        exact hM.trans (le_of_eq (by ring))
      omega
    · rw [h] at hv; simp at hv
    · rw [h] at hv; simp at hv
    · rw [h] at hv; simp at hv
  have hS : ∀ e ∈ lsFinal, formulaSize e.1 ≤ phpSizeBound n := fun e he ↦ by
    have hPB := phpSizeBound_ge_500 n
    simp only [lsFinal, ls2, ls1, FregeAxiomTag.formula_k, List.mem_append,
      List.mem_singleton] at he
    rcases he with ((h | rfl) | rfl) | rfl
    · exact hSt.sizeLt e h
    · simp only [formulaSize_imp, formulaSize_falsum]; omega
    · simp only [formulaSize_imp, formulaSize_falsum]; omega
    · simp only [formulaSize_falsum]; omega
  have hNoUR : ∀ e ∈ lsFinal, ∀ i u b, e.2 ≠ .univRed i u b := fun e he i u b ↦ by
    simp only [lsFinal, ls2, ls1, List.mem_append, List.mem_singleton] at he
    rcases he with ((h | rfl) | rfl) | rfl
    · exact hSt.noUR e h i u b
    · simp
    · simp
    · simp
  have hExtLv : ∀ e ∈ lsFinal, ∀ x lv θ, e.2 = .ext x lv θ → lv ≤ 1 := fun e he x lv θ hst ↦ by
    simp only [lsFinal, ls2, ls1, List.mem_append, List.mem_singleton] at he
    rcases he with ((h | rfl) | rfl) | rfl
    · exact hSt.extLv e h x lv θ hst
    · simp at hst
    · simp at hst
    · simp at hst
  have hEnc := length_encList_of_isQBFeFregeDeriv hd3 hV hS hNoUR hExtLv
  have hMat : (phpPCNF n).matrix.length ≤ (n + 1) + n * (n + 1) ^ 2 := by
    have : (phpPCNF n).matrix.length = (CNF.pigeonhole (n + 1) n).length := by
      simp [phpPCNF_matrix, CNF.relabel]
    rw [this]; exact CNF.length_pigeonhole_le (n + 1) n
  have hSizeEq : phpSizeBound n = (500 + 7 * phpMaxSchemaTok) * (n + 1) +
      (500 + 7 * phpMaxSchemaTok) := by
    change ((500 + 7 * phpMaxSchemaTok) * (n + 1) + 500) + 7 * phpMaxSchemaTok = _
    generalize phpMaxSchemaTok = K; ring
  have hQeval : (phpRefutPoly (phpStageStepBound + 10) (500 + 7 * phpMaxSchemaTok)).eval n =
      (phpStageStepBound + 10) * (n + 1) ^ 4 *
        (2 * (12 * phpSizeBound n * (2 * (n + 1) ^ 3 + 20) +
          3 * ((phpStageStepBound + 10) * (n + 1) ^ 4) +
          ((n + 1) + n * (n + 1) ^ 2) + 40) + 1) := by
    rw [hSizeEq]
    exact eval_phpRefutPoly (phpStageStepBound + 10) (500 + 7 * phpMaxSchemaTok) n
  rw [hQeval]
  refine hEnc.trans ?_
  refine Nat.mul_le_mul hLen ?_
  have h1 : 12 * phpSizeBound n * (2 * (n + 1) ^ 3 + 20) + 3 * lsFinal.length +
      (phpPCNF n).matrix.length + 40 ≤
      12 * phpSizeBound n * (2 * (n + 1) ^ 3 + 20) +
      3 * ((phpStageStepBound + 10) * (n + 1) ^ 4) +
      ((n + 1) + n * (n + 1) ^ 2) + 40 := by omega
  omega

/-! ### Strict separation of `QBF-eFrege` over Merge Resolution -/

/-- Polynomial upper bound on `(encPCNF (phpPCNF n)).length`. -/
private theorem exists_poly_length_encPCNF_phpPCNF :
    ∃ p : Polynomial ℕ, ∀ n ≥ 1, (encPCNF (phpPCNF n)).length ≤ p.eval n := by
  let p : Polynomial ℕ := .C 50 * (.X + 1) ^ 6
  refine ⟨p, fun n hn ↦ ?_⟩
  have hB1 : ∀ b, (encBool b).length = 1 := fun _ ↦ rfl
  have hvars : (encList (encPair encBool (encList encNat)) (phpPCNF n).qprefix).length ≤
      10 * (n + 1) ^ 5 := by
    have hn0 : n ≠ 0 := by omega
    have hrl : (encList encNat (List.range ((n + 1) * n))).length ≤
        ((n + 1) * n) * (2 * ((n + 1) * n) + 1) := by
      have haux : ∀ m, (encList encNat (List.range m)).length ≤ m * (2 * m + 1) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ]
          have h1 : ∀ a b : List ℕ, (encList encNat (a ++ b)).length =
              (encList encNat a).length + (encList encNat b).length := fun a b ↦ by
            induction a with
            | nil => simp
            | cons _ _ iha =>
              simp only [List.cons_append, encList_cons, List.length_append, iha]
              omega
          rw [h1]
          have h2 : (encNat m).length ≤ m := length_encNat_le m
          simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil]
          nlinarith
      exact haux ((n + 1) * n)
    have hpre : (phpPCNF n).qprefix = [(true, List.range ((n + 1) * n))] := by
      simp [phpPCNF_qprefix, hn0]
    rw [hpre]
    simp only [encList_cons, encList_nil, List.length_append, List.length_nil, length_frame,
      length_encPair, hB1]
    have hSq : (n + 1) * n ≤ (n + 1) ^ 2 := by nlinarith
    have hrl' : (encList encNat (List.range ((n + 1) * n))).length ≤
        (n + 1) ^ 2 * (2 * (n + 1) ^ 2 + 1) :=
      hrl.trans (Nat.mul_le_mul hSq (by omega))
    have h45 : (n + 1) ^ 4 ≤ (n + 1) ^ 5 := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    have h25 : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := by
      have h24 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := by nlinarith
      exact h24.trans h45
    have h15 : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hmat : (encList (encClause encNat) (phpPCNF n).matrix).length ≤ 31 * (n + 1) ^ 6 := by
    have hcl : ∀ c ∈ (phpPCNF n).matrix, (encClause encNat c).length ≤ 15 * (n + 1) ^ 3 := by
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      have hlen : (d.relabel (fun p ↦ phpVar n p.1.val p.2.val)).length ≤ n + 1 :=
        (by simpa using CNF.length_le_of_mem_pigeonhole hd :
          (d.relabel (fun p ↦ phpVar n p.1.val p.2.val)).length ≤ max n 2).trans
          (max_le (by omega) (by omega))
      have hlit : ∀ l ∈ d.relabel (fun p ↦ phpVar n p.1.val p.2.val),
          (encPair encNat encBool l).length ≤ 2 * (n + 1) ^ 2 + 5 := fun l hl ↦ by
        obtain ⟨⟨⟨i, j⟩, b⟩, _, rfl⟩ := List.mem_map.1 hl
        have h1 : phpVar n i.val j.val ≤ (n + 1) * n := by
          have := stageVar_lt (n := n) (s := 0) i.isLt j.isLt
          rw [stageVar_zero] at this; omega
        have h2 := (length_encNat_le _).trans h1
        rw [length_encPair]; dsimp only [Prod.map]; rw [hB1]; nlinarith
      have hlist : ∀ l : Clause ℕ, (∀ x ∈ l, (encPair encNat encBool x).length ≤
        2 * (n + 1) ^ 2 + 5) →
          (encClause encNat l).length ≤ l.length * (4 * (n + 1) ^ 2 + 11) := fun l hl ↦ by
        induction l with
        | nil => simp
        | cons x t ih =>
          have hx := hl x (by simp)
          have ht := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
          simp only [encClause, encList_cons, List.length_append, length_frame, List.length_cons,
            Nat.add_mul, Nat.one_mul] at hx ht ⊢; omega
      have hle := (hlist _ hlit).trans (Nat.mul_le_mul_right _ hlen)
      nlinarith
    have hlist : ∀ m : List (Clause ℕ), (∀ c ∈ m, (encClause encNat c).length ≤
      15 * (n + 1) ^ 3) →
        (encList (encClause encNat) m).length ≤ m.length * (30 * (n + 1) ^ 3 + 1) := fun m hm ↦ by
      induction m with
      | nil => simp
      | cons c t ih =>
        have hc := hm c (by simp)
        have ht := ih fun x hx ↦ hm x (List.mem_cons_of_mem _ hx)
        simp only [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul,
          Nat.one_mul]
        omega
    have hml : (phpPCNF n).matrix.length ≤ (n + 1) ^ 3 := by
      have h1 : (phpPCNF n).matrix.length = (CNF.pigeonhole (n + 1) n).length := by
        simp [phpPCNF_matrix, CNF.relabel]
      rw [h1]; exact (CNF.length_pigeonhole_le (n + 1) n).trans (by nlinarith)
    have hle := (hlist _ hcl).trans (Nat.mul_le_mul_right _ hml)
    nlinarith
  have hpeval : p.eval n = 50 * (n + 1) ^ 6 := by
    simp [p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hpeval, length_encPCNF]
  change (encQPrefix (phpPCNF n).qprefix).length ≤ 10 * (n + 1) ^ 5 at hvars
  change (encCNF (phpPCNF n).matrix).length ≤ 31 * (n + 1) ^ 6 at hmat
  have h56 : (n + 1) ^ 5 ≤ (n + 1) ^ 6 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h16 : 1 ≤ (n + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
  nlinarith

/-- `M-ResW_{∃∀}` does not simulate `QBF-eFrege` (witnessed by `phpPCNF`). -/
theorem not_simulates_mResWEU_qbfEFrege : ¬ mResWEU.Simulates qbfEFrege := by
  obtain ⟨q, hq⟩ := exists_qbfEFrege_refutation_phpPCNF
  obtain ⟨p, hp⟩ := exists_poly_length_encPCNF_phpPCNF
  refine not_simulates_of_poly_of_exp phpPCNF 1 24 (by decide)
    (fun n _ ↦ phpPCNF_mem_FalsePCNF n)
    ⟨2 * p + 1 + q, fun n hn ↦ ?_⟩
    (fun n hn ↦ ?_)
  · obtain ⟨ls, hls, hlen⟩ := hq n hn
    have hmin : minProofSize qbfEFrege (phpPCNF n) ≤
        2 * (encPCNF (phpPCNF n)).length + 1 + (encList encQBFeFregeEntry ls).length :=
      minProofSize_ofCertChecker_le pcnfDecoder (Decoder.list qbfEFregeEntryDecoder)
        (fun p ↦ checkQBFeFregeDerivB p.1 p.2) computableInPolyTime_checkQBFeFregeDerivB
        sound_checkQBFeFregeDerivB complete_checkQBFeFregeDerivB falseEmptyPCNF_mem_FalsePCNF hls
    have hpe := hp n hn
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one]
    exact hmin.trans (by omega)
  · refine le_minProofSize_ofCertChecker_list pcnfDecoder mresEntryDecoder
      (fun p ↦ checkMResDerivB .bothWeak p.1 p.2) (computableInPolyTime_checkMResDerivB .bothWeak)
      (sound_checkMResDerivB .bothWeak) (complete_checkMResDerivB .bothWeak)
      falseEmptyPCNF_mem_FalsePCNF (phpPCNF_mem_FalsePCNF n)
      (ne_falseEmptyPCNF_of_qprefix_ne_nil (by simp [phpPCNF_qprefix, show n ≠ 0 by omega]))
      fun ls hls ↦ two_pow_le_mRes_phpPCNF .bothWeak n hls

/-- `QBF-eFrege` is strictly stronger than `M-ResW_{∃∀}`. -/
theorem strictlyStronger_qbfEFrege_mResWEU : StrictlyStronger qbfEFrege mResWEU :=
  ⟨psimulates_qbfEFrege_mResWEU, not_simulates_mResWEU_qbfEFrege⟩

/-- `QBF-eFrege` is strictly stronger than `M-ResW_∃`. -/
theorem strictlyStronger_qbfEFrege_mResWE : StrictlyStronger qbfEFrege mResWE :=
  ⟨psimulates_qbfEFrege_mResWE, fun h ↦
    not_simulates_mResWEU_qbfEFrege (psimulates_mResWEU_mResWE.simulates.trans h)⟩

/-- `QBF-eFrege` is strictly stronger than `M-ResW_∀`. -/
theorem strictlyStronger_qbfEFrege_mResWU : StrictlyStronger qbfEFrege mResWU :=
  ⟨psimulates_qbfEFrege_mResWU, fun h ↦
    not_simulates_mResWEU_qbfEFrege (psimulates_mResWEU_mResWU.simulates.trans h)⟩

/-- `QBF-eFrege` is strictly stronger than `M-Res`. -/
theorem strictlyStronger_qbfEFrege_mRes : StrictlyStronger qbfEFrege mRes :=
  ⟨psimulates_qbfEFrege_mRes, fun h ↦
    not_simulates_mResWEU_qbfEFrege
      ((psimulates_mResWEU_mResWE.trans psimulates_mResWE_mRes).simulates.trans h)⟩

end PrenexQBF
end PaperLib
