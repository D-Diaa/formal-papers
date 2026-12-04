module

public import PaperLib.Computability.TuringDegree.Basic
public import PaperLib.SetTheory.InnerModel.RealEncoding

import PaperLib.SetTheory.InnerModel.FiniteWalkDefinability
import TauCeti.Computability.SingleOracle.Universal

/-!
# Class Definability of Oracle Computations and Turing Reducibility

First-order $\mathcal{L}_{\in}$-class-definability of single-oracle Turing evaluations
(`ZFClass.isClassDefinable_oracleEval`), code-witnessed oracle equality
(`ZFClass.isClassDefinable_codeEvalEq`), Turing reducibility
(`ZFClass.isClassDefinable_turingReducible`), and Turing equivalence
(`ZFClass.isClassDefinable_turingEquivalent`) over any transitive $\mathrm{ZF}$-model
`M : ZFClass.{u}` under standard Lean axioms (following T. Jech, *Set Theory*, 3rd Millennium
ed., Springer, 2003, Chapters 13 and 25, and R. I. Soare, *Recursively Enumerable Sets and
Degrees*, Springer, 1987, Chapter III).

The definability of evaluation is proved by structural recursion on fixed single-oracle programs
`c : Code` (reducing `prec` via finite witness functions in `M` and `rfind'` via bounded search
over $\omega$), followed by specialization to the universal oracle program `Code.universal`.

## Main declarations
* `ZFClass.isClassDefinable_oracleEval`, `ZFClass.isClassDefinable_codeEvalEq`,
  `ZFClass.isClassDefinable_turingReducible`, `ZFClass.isClassDefinable_turingEquivalent`.

## Formalization notes
None.
-/

public section

universe u

/-! ### 1. Structural Definability of Fixed-Code Oracle Evaluation over `ZFModel` -/

namespace ZFClass

open Denumerable Encodable TauCeti.Oracle.Single
open scoped Computability

private lemma zfNat_mem {M : ZFClass.{u}} (hM : M.IsZFModel) (n : ℕ) : ZFSet.zfNat.{u} n ∈ M :=
  hM.isRudimentaryClosed.mem_of_mem_omega (ZFSet.zfNat_mem_omega n)

private def NatPairRel (a b c : ZFSet.{u}) : Prop :=
  ∃ x y : ℕ, a = ZFSet.zfNat.{u} x ∧ b = ZFSet.zfNat.{u} y ∧ c = ZFSet.zfNat.{u} (Nat.pair x y)

private def EvalRel (c : Code) (B n y : ZFSet.{u}) : Prop :=
  B ⊆ ZFSet.omega ∧ ∃ n' y' : ℕ,
    n = ZFSet.zfNat.{u} n' ∧ y = ZFSet.zfNat.{u} y' ∧
    y' ∈ Code.eval (ZFSet.zfSetToNatSet B).oracle c n'

private lemma evalRel_iff_zfNat {c : Code} {B : ZFSet.{u}} {n y : ℕ} :
    EvalRel c B (ZFSet.zfNat.{u} n) (ZFSet.zfNat.{u} y) ↔
      B ⊆ ZFSet.omega ∧ y ∈ Code.eval (ZFSet.zfSetToNatSet B).oracle c n := by
  simp only [EvalRel, ZFSet.zfNat_inj]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨_, _, hn, hy, h⟩ ↦ hn ▸ hy ▸ h, fun h ↦ ⟨n, y, rfl, rfl, h⟩⟩

private lemma exists_seq_of_mem_eval_prec {O : ℕ →. ℕ} {cf cg : Code} :
    ∀ {k a y : ℕ}, y ∈ Code.eval O (.prec cf cg) (Nat.pair a k) →
      ∃ f : ℕ → ℕ, f 0 ∈ Code.eval O cf a ∧
        (∀ j < k, f (j + 1) ∈ Code.eval O cg (Nat.pair a (Nat.pair j (f j)))) ∧
        f k = y
  | 0, a, y, h => by
    rw [Code.eval_prec_zero] at h
    exact ⟨fun _ ↦ y, h, fun j hj ↦ absurd hj (Nat.not_lt_zero j), rfl⟩
  | k + 1, a, y, h => by
    rw [Code.eval_prec_succ, Part.bind_eq_bind, Part.mem_bind_iff] at h
    obtain ⟨i, hi, hy⟩ := h
    obtain ⟨f, hf0, hstep, hfk⟩ := exists_seq_of_mem_eval_prec hi
    refine ⟨fun j ↦ if j = k + 1 then y else f j, by simp [hf0], fun j hj ↦ ?_, by simp⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · have hjk : j ≠ k := by omega
      have hj0 : j ≠ k + 1 := by omega
      simpa [hjk, hj0] using hstep j hlt
    · have hj0 : j ≠ j + 1 := by omega
      simpa [hj0, hfk] using hy

private lemma mem_eval_rfind'_iff {O : ℕ →. ℕ} {cf : Code} {a m y : ℕ} :
    y ∈ Code.eval O (.rfind' cf) (Nat.pair a m) ↔
      m ≤ y ∧ 0 ∈ Code.eval O cf (Nat.pair a y) ∧
        ∀ u : ℕ, m ≤ u → u < y → ∃ v : ℕ, v ≠ 0 ∧ v ∈ Code.eval O cf (Nat.pair a u) := by
  rw [Code.eval_rfind', Part.mem_map_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨hn0, hlt⟩ := Nat.mem_rfind.mp hn
    simp only [Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq,
      decide_eq_false_iff_not] at hn0 hlt
    obtain ⟨k, hk, rfl⟩ := hn0
    refine ⟨Nat.le_add_left m n, hk, fun u hmu huy ↦ ?_⟩
    obtain ⟨k', hk', hkne⟩ := hlt (m := u - m) (by omega)
    rw [Nat.sub_add_cancel hmu] at hk'
    exact ⟨k', hkne, hk'⟩
  · rintro ⟨hmy, hy0, hlt⟩
    refine ⟨y - m, Nat.mem_rfind.mpr ⟨?_, fun {j} hj ↦ ?_⟩, Nat.sub_add_cancel hmy⟩
    · simp only [Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq]
      exact ⟨0, by rwa [Nat.sub_add_cancel hmy], rfl⟩
    · simp only [Part.map_eq_map, Part.mem_map_iff, decide_eq_false_iff_not]
      obtain ⟨v, hv0, hv⟩ := hlt (j + m) (Nat.le_add_left m j) (by omega)
      exact ⟨v, hv, hv0⟩

private lemma isClassDefinable_precStep {M : ZFClass.{u}} (hM : M.IsZFModel)
    {Rg : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hRg : M.IsClassDefinable 3 fun xs ↦ Rg (xs 0).1 (xs 1).1 (xs 2).1) :
    M.IsClassDefinable 4 fun xs ↦
      ∀ j : M, j.1 ∈ (xs 2).1 → ∀ i : M, i.1 ∈ ZFSet.omega →
        ZFSet.pair j.1 i.1 ∈ (xs 3).1 →
        ∃ i' : M, i'.1 ∈ ZFSet.omega ∧ ZFSet.pair (insert j.1 j.1) i'.1 ∈ (xs 3).1 ∧
          ∃ ji : M, ji.1 ∈ ZFSet.omega ∧ ∃ p : M, p.1 ∈ ZFSet.omega ∧
            NatPairRel j.1 i.1 ji.1 ∧ NatPairRel (xs 1).1 ji.1 p.1 ∧
            Rg (xs 0).1 p.1 i'.1 := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let hω (n : ℕ) :=
    isDefTerm_const (M := M) (n := n) ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩
  have hbody9 := ((isClassDefinable_natPair hM).comp₃ (v 9 4) (v 9 3) (v 9 1)).and <|
    ((isClassDefinable_natPair hM).comp₃ (v 9 6) (v 9 1) (v 9 0)).and
      (hRg.comp₃ (v 9 5) (v 9 0) (v 9 2))
  have hbody7 := ((((v 7 2).succ hM).pair hM (v 7 0)).mem (v 7 6)).and
    ((hbody9.ex_omega hM).ex_omega hM)
  have hall := (((((v 6 1).pair hM (v 6 0)).mem (v 6 5)).imp
    (hbody7.ex_omega hM)).all_mem (hω 5)).all_mem (v 4 2)
  refine IsClassDefinable.congr (fun _ ↦ ?_) hall
  simp only [NatPairRel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma isClassDefinable_evalRel_prec {M : ZFClass.{u}} (hM : M.IsZFModel) {cf cg : Code}
    (ihf : M.IsClassDefinable 3 fun xs ↦ EvalRel cf (xs 0).1 (xs 1).1 (xs 2).1)
    (ihg : M.IsClassDefinable 3 fun xs ↦ EvalRel cg (xs 0).1 (xs 1).1 (xs 2).1) :
    M.IsClassDefinable 3 fun xs ↦ EvalRel (.prec cf cg) (xs 0).1 (xs 1).1 (xs 2).1 := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let hω (n : ℕ) :=
    isDefTerm_const (M := M) (n := n) ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩
  have hbase : M.IsClassDefinable 6 fun zs ↦
      ∃ i₀ : M, i₀.1 ∈ ZFSet.omega ∧ ZFSet.pair ∅ i₀.1 ∈ (zs 0).1 ∧
        EvalRel cf (zs 3).1 (zs 2).1 i₀.1 := by
    have h7 := (((isDefTerm_empty hM 7).pair hM (v 7 0)).mem (v 7 1)).and
      (ihf.comp₃ (v 7 4) (v 7 3) (v 7 0))
    refine IsClassDefinable.congr (fun _ ↦ ?_) (h7.ex_omega hM)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have huniq : M.IsClassDefinable 6 fun zs ↦
      ∀ j : M, j.1 ∈ insert (zs 1).1 (zs 1).1 →
        ∀ i₁ : M, i₁.1 ∈ ZFSet.omega → ∀ i₂ : M, i₂.1 ∈ ZFSet.omega →
          ZFSet.pair j.1 i₁.1 ∈ (zs 0).1 → ZFSet.pair j.1 i₂.1 ∈ (zs 0).1 → i₁.1 = i₂.1 := by
    have h9 := (((v 9 2).pair hM (v 9 1)).mem (v 9 3)).imp <|
      (((v 9 2).pair hM (v 9 0)).mem (v 9 3)).imp ((v 9 1).eq (v 9 0))
    refine IsClassDefinable.congr (fun _ ↦ ?_)
      (((h9.all_mem (hω 8)).all_mem (hω 7)).all_mem ((v 6 1).succ hM))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hbody6 : M.IsClassDefinable 6 fun zs ↦
      (zs 3).1 ⊆ ZFSet.omega ∧ NatPairRel (zs 2).1 (zs 1).1 (zs 4).1 ∧
        (zs 5).1 ∈ ZFSet.omega ∧ ZFSet.pair (zs 1).1 (zs 5).1 ∈ (zs 0).1 ∧
        (∃ i₀ : M, i₀.1 ∈ ZFSet.omega ∧ ZFSet.pair ∅ i₀.1 ∈ (zs 0).1 ∧
          EvalRel cf (zs 3).1 (zs 2).1 i₀.1) ∧
        (∀ j : M, j.1 ∈ (zs 1).1 → ∀ i : M, i.1 ∈ ZFSet.omega →
          ZFSet.pair j.1 i.1 ∈ (zs 0).1 →
          ∃ i' : M, i'.1 ∈ ZFSet.omega ∧ ZFSet.pair (insert j.1 j.1) i'.1 ∈ (zs 0).1 ∧
            ∃ ji : M, ji.1 ∈ ZFSet.omega ∧ ∃ p : M, p.1 ∈ ZFSet.omega ∧
              NatPairRel j.1 i.1 ji.1 ∧ NatPairRel (zs 2).1 ji.1 p.1 ∧
              EvalRel cg (zs 3).1 p.1 i'.1) ∧
        (∀ j : M, j.1 ∈ insert (zs 1).1 (zs 1).1 →
          ∀ i₁ : M, i₁.1 ∈ ZFSet.omega → ∀ i₂ : M, i₂.1 ∈ ZFSet.omega →
            ZFSet.pair j.1 i₁.1 ∈ (zs 0).1 → ZFSet.pair j.1 i₂.1 ∈ (zs 0).1 → i₁.1 = i₂.1) := by
    have hraw := ((v 6 3).sub hM (hω 6)).and <|
      ((isClassDefinable_natPair hM).comp₃ (v 6 2) (v 6 1) (v 6 4)).and <|
      ((v 6 5).mem (hω 6)).and <|
      (((v 6 1).pair hM (v 6 5)).mem (v 6 0)).and <|
      hbase.and <|
      ((isClassDefinable_precStep hM ihg).comp₄ (v 6 3) (v 6 2) (v 6 1) (v 6 0)).and huniq
    refine IsClassDefinable.congr (fun _ ↦ ?_) hraw
    simp only [NatPairRel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine IsClassDefinable.congr (fun xs ↦ ?_) (((hbody6.ex).ex_omega hM).ex_omega hM)
  simp only [NatPairRel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨hx0, n, y, hn, hy, hev⟩
    have hev' : y ∈ Code.eval (ZFSet.zfSetToNatSet (xs 0).1).oracle (.prec cf cg)
        (Nat.pair n.unpair.1 n.unpair.2) := by rwa [Nat.pair_unpair]
    obtain ⟨f, hf0, hstep, hfk⟩ := exists_seq_of_mem_eval_prec hev'
    set a := n.unpair.1
    set k := n.unpair.2
    let W := ZFSet.mkFnPrefix (k + 1) (fun j ↦ ZFSet.zfNat.{u} (f j))
    have hWM : W ∈ M := hM.isRudimentaryClosed.range_fin_mem fun i ↦
      hM.isRudimentaryClosed.pair_mem (zfNat_mem hM i.1) (zfNat_mem hM (f i.1))
    have hWky : ZFSet.pair (ZFSet.zfNat.{u} k) (xs 2).1 ∈ W := by
      rw [hy, ← hfk]
      exact ZFSet.pair_mem_mkFnPrefix_iff.mpr ⟨Nat.lt_succ_self k, rfl⟩
    have hW0 : ZFSet.pair ∅ (ZFSet.zfNat.{u} (f 0)) ∈ W := by
      rw [← ZFSet.zfNat_zero]
      exact ZFSet.pair_mem_mkFnPrefix_iff.mpr ⟨Nat.zero_lt_succ k, rfl⟩
    have hWuniq : ∀ j : M, j.1 ∈ insert (ZFSet.zfNat.{u} k) (ZFSet.zfNat.{u} k) →
        ∀ i₁ : M, i₁.1 ∈ ZFSet.omega → ∀ i₂ : M, i₂.1 ∈ ZFSet.omega →
          ZFSet.pair j.1 i₁.1 ∈ W → ZFSet.pair j.1 i₂.1 ∈ W → i₁.1 = i₂.1 := by
      intro j _ i₁ _ i₂ _ h₁ h₂
      obtain ⟨j₁, _, hEq₁⟩ := ZFSet.mem_mkFnPrefix_iff.mp h₁
      obtain ⟨j₂, _, hEq₂⟩ := ZFSet.mem_mkFnPrefix_iff.mp h₂
      obtain ⟨h1a, h1b⟩ := ZFSet.pair_inj.mp hEq₁
      obtain ⟨h2a, h2b⟩ := ZFSet.pair_inj.mp hEq₂
      rw [h1b, h2b, ZFSet.zfNat_injective (h1a.symm.trans h2a)]
    refine ⟨⟨ZFSet.zfNat a, zfNat_mem hM a⟩, ZFSet.zfNat_mem_omega a,
      ⟨ZFSet.zfNat k, zfNat_mem hM k⟩, ZFSet.zfNat_mem_omega k, ⟨W, hWM⟩,
      hx0, ⟨a, k, rfl, rfl, hn.trans (by rw [Nat.pair_unpair])⟩, hy ▸ ZFSet.zfNat_mem_omega y,
      hWky, ⟨⟨ZFSet.zfNat (f 0), zfNat_mem hM _⟩, ZFSet.zfNat_mem_omega _, hW0,
        evalRel_iff_zfNat.mpr ⟨hx0, hf0⟩⟩,
      fun j hj i hiω hij ↦ ?_, hWuniq⟩
    obtain ⟨j', hj', hj_eq⟩ := ZFSet.mem_zfNat_iff.mp hj
    obtain ⟨i', hi_eq⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hiω
    rw [hj_eq, hi_eq, ZFSet.pair_mem_mkFnPrefix_iff] at hij
    have hfi : i' = f j' := ZFSet.zfNat_injective hij.2
    have hWsucc : ZFSet.pair (insert j.1 j.1) (ZFSet.zfNat.{u} (f (j' + 1))) ∈ W := by
      rw [hj_eq, ← ZFSet.zfNat_succ]
      exact ZFSet.pair_mem_mkFnPrefix_iff.mpr ⟨Nat.succ_lt_succ hj', rfl⟩
    refine ⟨⟨ZFSet.zfNat (f (j' + 1)), zfNat_mem hM _⟩, ZFSet.zfNat_mem_omega _, hWsucc,
      ⟨ZFSet.zfNat (Nat.pair j' i'), zfNat_mem hM _⟩, ZFSet.zfNat_mem_omega _,
      ⟨ZFSet.zfNat (Nat.pair a (Nat.pair j' i')), zfNat_mem hM _⟩, ZFSet.zfNat_mem_omega _,
      ⟨j', i', hj_eq, hi_eq, rfl⟩, ⟨a, Nat.pair j' i', rfl, rfl, rfl⟩,
      evalRel_iff_zfNat.mpr ⟨hx0, hfi ▸ hstep j' hj'⟩⟩
  · rintro ⟨a_m, haω, k_m, hkω, W_m, hx0, ⟨a, k, ha, hk, hn⟩, hyω, hWky,
      ⟨i₀_m, hi₀ω, hW0, hf0⟩, hstep, huniq⟩
    obtain ⟨y, hy⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hyω
    obtain ⟨i₀, hi₀⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hi₀ω
    have ha' : a_m.1 = ZFSet.zfNat.{u} a := ha
    have hk' : k_m.1 = ZFSet.zfNat.{u} k := hk
    have hprefix : ∀ j ≤ k, ∃ val : ℕ,
        ZFSet.pair (ZFSet.zfNat.{u} j) (ZFSet.zfNat.{u} val) ∈ W_m.1 ∧
        val ∈ Code.eval (ZFSet.zfSetToNatSet (xs 0).1).oracle (.prec cf cg) (Nat.pair a j) := by
      intro j hj
      induction j with
      | zero =>
        rw [ha', hi₀] at hf0
        refine ⟨i₀, ?_, ?_⟩
        · rwa [ZFSet.zfNat_zero, ← hi₀]
        · rw [Code.eval_prec_zero]
          exact (evalRel_iff_zfNat.mp hf0).2
      | succ j ih =>
        have hjk : j < k := Nat.lt_of_succ_le hj
        obtain ⟨val, hWval, hval⟩ := ih hjk.le
        obtain ⟨i', hi'ω, hWsucc, ji, _, p, _, ⟨j₁, i₁, hj₁, hi₁, hji⟩,
          ⟨a₁, ji₁, ha₁, hji₁, hp⟩, hcg⟩ :=
          hstep ⟨ZFSet.zfNat j, zfNat_mem hM j⟩ (hk' ▸ ZFSet.zfNat_mem_zfNat_iff.mpr hjk)
            ⟨ZFSet.zfNat val, zfNat_mem hM val⟩ (ZFSet.zfNat_mem_omega val) hWval
        obtain ⟨i'', hi''⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hi'ω
        obtain rfl := ZFSet.zfNat_injective hj₁
        obtain rfl := ZFSet.zfNat_injective hi₁
        obtain rfl := ZFSet.zfNat_injective (ha'.symm.trans ha₁)
        have hji_eq : Nat.pair j val = ji₁ := ZFSet.zfNat_injective (hji.symm.trans hji₁)
        rw [hp, ← hji_eq, hi''] at hcg
        obtain ⟨_, hev_g⟩ := evalRel_iff_zfNat.mp hcg
        refine ⟨i'', by rwa [ZFSet.zfNat_succ, ← hi''], ?_⟩
        rw [Code.eval_prec_succ, Part.bind_eq_bind, Part.mem_bind_iff]
        exact ⟨val, hval, hev_g⟩
    obtain ⟨val, hWval, hval⟩ := hprefix k le_rfl
    have hk_in : ZFSet.zfNat.{u} k ∈ insert k_m.1 k_m.1 := by
      rw [hk', ← ZFSet.zfNat_succ]
      exact ZFSet.zfNat_mem_zfNat_iff.mpr (Nat.lt_succ_self k)
    have hEq := huniq ⟨ZFSet.zfNat k, zfNat_mem hM k⟩ hk_in
      ⟨ZFSet.zfNat y, zfNat_mem hM y⟩ (ZFSet.zfNat_mem_omega y)
      ⟨ZFSet.zfNat val, zfNat_mem hM val⟩ (ZFSet.zfNat_mem_omega val)
      (by dsimp only; rwa [← hk', ← hy]) hWval
    obtain rfl := ZFSet.zfNat_injective hEq
    exact ⟨hx0, Nat.pair a k, y, hn, hy, hval⟩

private lemma isClassDefinable_evalRel_rfind' {M : ZFClass.{u}} (hM : M.IsZFModel) {cf : Code}
    (ihf : M.IsClassDefinable 3 fun xs ↦ EvalRel cf (xs 0).1 (xs 1).1 (xs 2).1) :
    M.IsClassDefinable 3 fun xs ↦ EvalRel (.rfind' cf) (xs 0).1 (xs 1).1 (xs 2).1 := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let hω (n : ℕ) :=
    isDefTerm_const (M := M) (n := n) ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩
  have hbase : M.IsClassDefinable 5 fun zs ↦
      ∃ p : M, p.1 ∈ ZFSet.omega ∧ NatPairRel (zs 1).1 (zs 4).1 p.1 ∧
        EvalRel cf (zs 2).1 p.1 ∅ := by
    have h6 := ((isClassDefinable_natPair hM).comp₃ (v 6 2) (v 6 5) (v 6 0)).and
      (ihf.comp₃ (v 6 3) (v 6 0) (isDefTerm_empty hM 6))
    refine IsClassDefinable.congr (fun _ ↦ ?_) (h6.ex_omega hM)
    simp only [NatPairRel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hlt : M.IsClassDefinable 5 fun zs ↦
      ∀ u : M, u.1 ∈ (zs 4).1 → ((zs 0).1 = u.1 ∨ (zs 0).1 ∈ u.1) →
        ∃ v' : M, v'.1 ∈ ZFSet.omega ∧ v'.1 ≠ ∅ ∧
          ∃ p : M, p.1 ∈ ZFSet.omega ∧ NatPairRel (zs 1).1 u.1 p.1 ∧
            EvalRel cf (zs 2).1 p.1 v'.1 := by
    have h8 := ((isClassDefinable_natPair hM).comp₃ (v 8 4) (v 8 2) (v 8 0)).and
      (ihf.comp₃ (v 8 5) (v 8 0) (v 8 1))
    have h7 := ((v 7 0).eq (isDefTerm_empty hM 7)).not.and (h8.ex_omega hM)
    have h6 := (((v 6 1).eq (v 6 0)).or ((v 6 1).mem (v 6 0))).imp (h7.ex_omega hM)
    refine IsClassDefinable.congr (fun _ ↦ ?_) (h6.all_mem (v 5 4))
    simp only [NatPairRel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hbody5 := ((v 5 2).sub hM (hω 5)).and <|
    ((isClassDefinable_natPair hM).comp₃ (v 5 1) (v 5 0) (v 5 3)).and <|
    ((v 5 4).mem (hω 5)).and <|
    (((v 5 0).eq (v 5 4)).or ((v 5 0).mem (v 5 4))).and <|
    hbase.and hlt
  refine IsClassDefinable.congr (fun xs ↦ ?_) ((hbody5.ex_omega hM).ex_omega hM)
  simp only [NatPairRel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨hx0, n, y, hn, hy, hev⟩
    have hev' : y ∈ Code.eval (ZFSet.zfSetToNatSet (xs 0).1).oracle (.rfind' cf)
        (Nat.pair n.unpair.1 n.unpair.2) := by rwa [Nat.pair_unpair]
    obtain ⟨hmy, hy0, hprev⟩ := mem_eval_rfind'_iff.mp hev'
    let a := n.unpair.1
    let m := n.unpair.2
    refine ⟨⟨ZFSet.zfNat a, zfNat_mem hM a⟩, ZFSet.zfNat_mem_omega a,
      ⟨ZFSet.zfNat m, zfNat_mem hM m⟩, ZFSet.zfNat_mem_omega m,
      hx0, ⟨a, m, rfl, rfl, hn.trans (by rw [Nat.pair_unpair])⟩,
      hy ▸ ZFSet.zfNat_mem_omega y, ?_,
      ⟨⟨ZFSet.zfNat (Nat.pair a y), zfNat_mem hM _⟩, ZFSet.zfNat_mem_omega _,
        ⟨a, y, rfl, hy, rfl⟩,
        ZFSet.zfNat_zero ▸ evalRel_iff_zfNat.mpr ⟨hx0, hy0⟩⟩,
      fun u hu hmu ↦ ?_⟩
    · rcases Nat.eq_or_lt_of_le hmy with heq | hlt_my
      · exact Or.inl (hy ▸ congrArg ZFSet.zfNat heq)
      · exact Or.inr (hy ▸ ZFSet.zfNat_mem_zfNat_iff.mpr hlt_my)
    · rw [hy] at hu
      obtain ⟨u', huy, hu_eq⟩ := ZFSet.mem_zfNat_iff.mp hu
      have hmu' : m ≤ u' := by
        rcases hmu with heq | hmem
        · exact le_of_eq (ZFSet.zfNat_injective (heq.trans hu_eq))
        · rw [hu_eq, ZFSet.zfNat_mem_zfNat_iff] at hmem; exact le_of_lt hmem
      obtain ⟨v', hv0, hv⟩ := hprev u' hmu' huy
      refine ⟨⟨ZFSet.zfNat v', zfNat_mem hM v'⟩, ZFSet.zfNat_mem_omega v',
        fun h0 ↦ hv0 (ZFSet.zfNat_injective (h0.trans ZFSet.zfNat_zero.symm)),
        ⟨ZFSet.zfNat (Nat.pair a u'), zfNat_mem hM _⟩, ZFSet.zfNat_mem_omega _,
        ⟨a, u', rfl, hu_eq, rfl⟩, evalRel_iff_zfNat.mpr ⟨hx0, hv⟩⟩
  · rintro ⟨a_m, _, m_m, _, hx0, ⟨a, m, ha, hm, hn⟩, hyω, hle,
      ⟨p_m, _, ⟨a₁, y₁, ha₁, hy₁, hp₁⟩, hf0⟩, hprev⟩
    obtain ⟨y, hy⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hyω
    obtain rfl := ZFSet.zfNat_injective (hy.symm.trans hy₁)
    obtain rfl := ZFSet.zfNat_injective (ha.symm.trans ha₁)
    have hmy : m ≤ y := by
      rcases hle with heq | hmem
      · exact le_of_eq (ZFSet.zfNat_injective (hm.symm.trans (heq.trans hy)))
      · rw [hm, hy, ZFSet.zfNat_mem_zfNat_iff] at hmem; exact le_of_lt hmem
    have hy0 : 0 ∈ Code.eval (ZFSet.zfSetToNatSet (xs 0).1).oracle cf (Nat.pair a y) := by
      rw [hp₁, ← ZFSet.zfNat_zero] at hf0
      exact (evalRel_iff_zfNat.mp hf0).2
    refine ⟨hx0, Nat.pair a m, y, hn, hy, mem_eval_rfind'_iff.mpr ⟨hmy, hy0, fun u hmu huy ↦ ?_⟩⟩
    have hu_in : ZFSet.zfNat.{u} u ∈ (xs 2).1 := hy ▸ ZFSet.zfNat_mem_zfNat_iff.mpr huy
    have hmu_in : m_m.1 = ZFSet.zfNat.{u} u ∨ m_m.1 ∈ ZFSet.zfNat.{u} u := by
      rcases Nat.eq_or_lt_of_le hmu with rfl | hlt_mu
      · exact Or.inl hm
      · exact Or.inr (hm ▸ ZFSet.zfNat_mem_zfNat_iff.mpr hlt_mu)
    obtain ⟨v_m, hvω, hv0, p', _, ⟨a₂, u₂, ha₂, hu₂, hp'⟩, hev_u⟩ :=
      hprev ⟨ZFSet.zfNat u, zfNat_mem hM u⟩ hu_in hmu_in
    obtain ⟨v, hv⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hvω
    obtain rfl := ZFSet.zfNat_injective (ha.symm.trans ha₂)
    obtain rfl := ZFSet.zfNat_injective hu₂
    rw [hp', hv] at hev_u
    exact ⟨v, fun h0 ↦ hv0 (hv.trans (congrArg ZFSet.zfNat h0 |>.trans ZFSet.zfNat_zero)),
      (evalRel_iff_zfNat.mp hev_u).2⟩

private lemma isClassDefinable_evalRel {M : ZFClass.{u}} (hM : M.IsZFModel) (c : Code) :
    M.IsClassDefinable 3 fun xs ↦ EvalRel c (xs 0).1 (xs 1).1 (xs 2).1 := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let hω (n : ℕ) :=
    isDefTerm_const (M := M) (n := n) ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩
  induction c with
  | zero =>
    have h := ((v 3 0).sub hM (hω 3)).and
      (((v 3 1).mem (hω 3)).and ((v 3 2).eq (isDefTerm_empty hM 3)))
    refine IsClassDefinable.congr (fun xs ↦ ?_) h
    simp only [EvalRel, Code.eval_zero, Part.mem_some_iff]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨n, y, hn, hy, rfl⟩
      exact ⟨hn ▸ ZFSet.zfNat_mem_omega n, hy.trans ZFSet.zfNat_zero⟩
    · rintro ⟨hnω, hy0⟩
      obtain ⟨n, hn⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hnω
      exact ⟨n, 0, hn, hy0.trans ZFSet.zfNat_zero.symm, rfl⟩
  | succ =>
    have h := ((v 3 0).sub hM (hω 3)).and (((v 3 1).mem (hω 3)).and ((v 3 2).eq ((v 3 1).succ hM)))
    refine IsClassDefinable.congr (fun xs ↦ ?_) h
    simp only [EvalRel, Code.eval_succ, Part.mem_some_iff]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨n, y, hn, hy, rfl⟩
      exact ⟨hn ▸ ZFSet.zfNat_mem_omega n, by rw [hy, hn, ZFSet.zfNat_succ]⟩
    · rintro ⟨hnω, hy_eq⟩
      obtain ⟨n, hn⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hnω
      exact ⟨n, n + 1, hn, by rw [hy_eq, hn, ZFSet.zfNat_succ], rfl⟩
  | left =>
    have h := ((v 3 0).sub hM (hω 3)).and
      (((isClassDefinable_natPair hM).comp₃ (v 4 3) (v 4 0) (v 4 2)).ex_omega hM)
    refine IsClassDefinable.congr (fun xs ↦ ?_) h
    simp only [EvalRel, Code.eval_left, Part.mem_some_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨n, y, hn, hy, rfl⟩
      exact ⟨⟨ZFSet.zfNat n.unpair.2, zfNat_mem hM _⟩, ZFSet.zfNat_mem_omega _,
        n.unpair.1, n.unpair.2, hy, rfl, by rw [hn, Nat.pair_unpair]⟩
    · rintro ⟨_, _, y, b, hy, _, hn⟩
      exact ⟨Nat.pair y b, y, hn, hy, by simp⟩
  | right =>
    have h := ((v 3 0).sub hM (hω 3)).and
      (((isClassDefinable_natPair hM).comp₃ (v 4 0) (v 4 3) (v 4 2)).ex_omega hM)
    refine IsClassDefinable.congr (fun xs ↦ ?_) h
    simp only [EvalRel, Code.eval_right, Part.mem_some_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨n, y, hn, hy, rfl⟩
      exact ⟨⟨ZFSet.zfNat n.unpair.1, zfNat_mem hM _⟩, ZFSet.zfNat_mem_omega _,
        n.unpair.1, n.unpair.2, rfl, hy, by rw [hn, Nat.pair_unpair]⟩
    · rintro ⟨_, _, a, y, _, hy, hn⟩
      exact ⟨Nat.pair a y, y, hn, hy, by simp⟩
  | oracle =>
    have h := ((v 3 0).sub hM (hω 3)).and <| ((v 3 1).mem (hω 3)).and <|
      (((v 3 1).mem (v 3 0)).and ((v 3 2).eq (isDefTerm_zfNat hM 3 1))).or
      ((((v 3 1).mem (v 3 0)).not).and ((v 3 2).eq (isDefTerm_empty hM 3)))
    refine IsClassDefinable.congr (fun xs ↦ ?_) h
    simp only [EvalRel, Code.eval_oracle, Set.oracle_apply, Part.mem_some_iff]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨n, y, hn, hy, hy_eq⟩
      refine ⟨hn ▸ ZFSet.zfNat_mem_omega n, ?_⟩
      by_cases hnB : n ∈ ZFSet.zfSetToNatSet (xs 0).1
      · refine Or.inl ⟨hn ▸ ZFSet.mem_zfSetToNatSet_iff.mp hnB, ?_⟩
        rw [Set.indicator_of_mem hnB] at hy_eq
        simp [hy, hy_eq]
      · refine Or.inr ⟨fun hmem ↦ hnB (ZFSet.mem_zfSetToNatSet_iff.mpr (hn ▸ hmem)), ?_⟩
        rw [Set.indicator_of_notMem hnB] at hy_eq
        rw [hy, hy_eq, ZFSet.zfNat_zero]
    · rintro ⟨hnω, ⟨hin, hy1⟩ | ⟨hnin, hy0⟩⟩
      · obtain ⟨n, hn⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hnω
        refine ⟨n, 1, hn, hy1, ?_⟩
        have hnB : n ∈ ZFSet.zfSetToNatSet (xs 0).1 :=
          ZFSet.mem_zfSetToNatSet_iff.mpr (hn ▸ hin)
        simp [hnB]
      · obtain ⟨n, hn⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hnω
        refine ⟨n, 0, hn, hy0.trans ZFSet.zfNat_zero.symm, ?_⟩
        have hnB : n ∉ ZFSet.zfSetToNatSet (xs 0).1 := fun h ↦
          hnin (hn ▸ ZFSet.mem_zfSetToNatSet_iff.mp h)
        simp [hnB]
  | pair cf cg ihf ihg =>
    have hbody := (ihf.comp₃ (v 5 2) (v 5 3) (v 5 1)).and <|
      (ihg.comp₃ (v 5 2) (v 5 3) (v 5 0)).and
      ((isClassDefinable_natPair hM).comp₃ (v 5 1) (v 5 0) (v 5 4))
    refine IsClassDefinable.congr (fun xs ↦ ?_) ((hbody.ex_omega hM).ex_omega hM)
    simp only [EvalRel, Code.mem_eval_pair, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · rintro ⟨hx0, n, y, hn, hy, y₁, hy₁, y₂, hy₂, hpair⟩
      exact ⟨⟨ZFSet.zfNat y₁, zfNat_mem hM y₁⟩, ZFSet.zfNat_mem_omega y₁,
        ⟨ZFSet.zfNat y₂, zfNat_mem hM y₂⟩, ZFSet.zfNat_mem_omega y₂,
        ⟨hx0, n, y₁, hn, rfl, hy₁⟩, ⟨hx0, n, y₂, hn, rfl, hy₂⟩,
        y₁, y₂, rfl, rfl, hpair ▸ hy⟩
    · rintro ⟨y₁_m, _, y₂_m, _, ⟨hx0, n₁, y₁, hn₁, hy₁, hev₁⟩,
        ⟨_, n₂, y₂, hn₂, hy₂, hev₂⟩, a, b, ha, hb, hy⟩
      obtain rfl := ZFSet.zfNat_injective (hn₁.symm.trans hn₂)
      obtain rfl := ZFSet.zfNat_injective (hy₁.symm.trans ha)
      obtain rfl := ZFSet.zfNat_injective (hy₂.symm.trans hb)
      exact ⟨hx0, n₁, Nat.pair y₁ y₂, hn₁, hy, y₁, hev₁, y₂, hev₂, rfl⟩
  | comp cf cg ihf ihg =>
    have hbody := (ihg.comp₃ (v 4 1) (v 4 2) (v 4 0)).and (ihf.comp₃ (v 4 1) (v 4 0) (v 4 3))
    refine IsClassDefinable.congr (fun xs ↦ ?_) (hbody.ex_omega hM)
    simp only [EvalRel, Code.eval_comp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨hx0, n, y, hn, hy, hev⟩
      obtain ⟨z, hz, hy'⟩ := Part.mem_bind_iff.mp hev
      exact ⟨⟨ZFSet.zfNat z, zfNat_mem hM z⟩, ZFSet.zfNat_mem_omega z,
        ⟨hx0, n, z, hn, rfl, hz⟩, ⟨hx0, z, y, rfl, hy, hy'⟩⟩
    · rintro ⟨z_m, _, ⟨hx0, n, z₁, hn, hz₁, hevg⟩, ⟨_, z₂, y, hz₂, hy, hevf⟩⟩
      obtain rfl := ZFSet.zfNat_injective (hz₁.symm.trans hz₂)
      exact ⟨hx0, n, y, hn, hy, Part.mem_bind_iff.mpr ⟨z₁, hevg, hevf⟩⟩
  | prec cf cg ihf ihg => exact isClassDefinable_evalRel_prec hM ihf ihg
  | rfind' cf ihf => exact isClassDefinable_evalRel_rfind' hM ihf

/-- Single-oracle evaluation `(e, n) ↦ Code.eval B.oracle (Denumerable.ofNat Code e) n` is
class-definable over every transitive $\mathrm{ZF}$-model `M`. -/
theorem isClassDefinable_oracleEval {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 4 fun xs ↦
      (xs 0).1 ⊆ ZFSet.omega ∧ ∃ e n y : ℕ,
        (xs 1).1 = ZFSet.zfNat.{u} e ∧ (xs 2).1 = ZFSet.zfNat.{u} n ∧
        (xs 3).1 = ZFSet.zfNat.{u} y ∧
        y ∈ Code.eval (ZFSet.zfSetToNatSet (xs 0).1).oracle (Denumerable.ofNat Code e) n := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  have hbody := ((isClassDefinable_natPair hM).comp₃ (v 5 2) (v 5 3) (v 5 0)).and
    ((isClassDefinable_evalRel hM Code.universal).comp₃ (v 5 1) (v 5 0) (v 5 4))
  refine IsClassDefinable.congr (fun xs ↦ ?_) (hbody.ex_omega hM)
  simp only [EvalRel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have huniv : ∀ e n y : ℕ,
      y ∈ Code.eval (ZFSet.zfSetToNatSet (xs 0).1).oracle (Denumerable.ofNat Code e) n ↔
      y ∈ Code.eval (ZFSet.zfSetToNatSet (xs 0).1).oracle Code.universal (Nat.pair e n) := by
    intro e n y
    rw [show (ZFSet.zfSetToNatSet (xs 0).1).oracle =
        (((ZFSet.zfSetToNatSet (xs 0).1).indicator 1 : ℕ → ℕ) : ℕ →. ℕ) from
      funext (ZFSet.zfSetToNatSet (xs 0).1).oracle_apply, Code.eval_universal]
  constructor
  · rintro ⟨hx0, e, n, y, he, hn, hy, hev⟩
    exact ⟨⟨ZFSet.zfNat (Nat.pair e n), zfNat_mem hM _⟩, ZFSet.zfNat_mem_omega _,
      ⟨e, n, he, hn, rfl⟩, hx0, Nat.pair e n, y, rfl, hy, (huniv e n y).mp hev⟩
  · rintro ⟨p_m, _, ⟨e, n, he, hn, hp⟩, hx0, p', y, hp', hy, hev⟩
    obtain rfl := ZFSet.zfNat_injective (hp.symm.trans hp')
    exact ⟨hx0, e, n, y, he, hn, hy, (huniv e n y).mpr hev⟩

/-- The ternary relation expressing that program `e ∈ ω` computes the characteristic oracle of
`A ⊆ ω` relative to `B ⊆ ω` is class-definable over every transitive $\mathrm{ZF}$-model `M`. -/
theorem isClassDefinable_codeEvalEq {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 3 fun xs ↦
      (xs 0).1 ⊆ ZFSet.omega ∧ (xs 1).1 ⊆ ZFSet.omega ∧
        ∃ e : ℕ, (xs 2).1 = ZFSet.zfNat.{u} e ∧
          Code.eval (ZFSet.zfSetToNatSet (xs 1).1).oracle (Denumerable.ofNat Code e) =
            (ZFSet.zfSetToNatSet (xs 0).1).oracle := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let hω3 := isDefTerm_const (M := M) (n := 3) ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩
  have hstep : M.IsClassDefinable 4 fun zs ↦
      ((zs 0).1 ∈ (zs 1).1 →
        (zs 2).1 ⊆ ZFSet.omega ∧ ∃ e n y : ℕ,
          (zs 3).1 = ZFSet.zfNat.{u} e ∧ (zs 0).1 = ZFSet.zfNat.{u} n ∧
          ZFSet.zfNat.{u} 1 = ZFSet.zfNat.{u} y ∧
          y ∈ Code.eval (ZFSet.zfSetToNatSet (zs 2).1).oracle (Denumerable.ofNat Code e) n) ∧
      ((zs 0).1 ∉ (zs 1).1 →
        (zs 2).1 ⊆ ZFSet.omega ∧ ∃ e n y : ℕ,
          (zs 3).1 = ZFSet.zfNat.{u} e ∧ (zs 0).1 = ZFSet.zfNat.{u} n ∧
          ZFSet.zfNat.{u} 0 = ZFSet.zfNat.{u} y ∧
          y ∈ Code.eval (ZFSet.zfSetToNatSet (zs 2).1).oracle (Denumerable.ofNat Code e) n) :=
    (((v 4 0).mem (v 4 1)).imp
      ((isClassDefinable_oracleEval hM).comp₄ (v 4 2) (v 4 3) (v 4 0)
        (isDefTerm_zfNat hM 4 1))).and
    ((((v 4 0).mem (v 4 1)).not).imp
      ((isClassDefinable_oracleEval hM).comp₄ (v 4 2) (v 4 3) (v 4 0)
        (isDefTerm_zfNat hM 4 0)))
  have hfor := ((v 3 0).sub hM hω3).and <| ((v 3 1).sub hM hω3).and <|
    ((v 3 2).mem hω3).and <| hstep.all_mem hω3
  refine IsClassDefinable.congr (fun xs ↦ ?_) hfor
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun hx0 ↦ and_congr_right fun hx1 ↦ ?_
  let A := ZFSet.zfSetToNatSet (xs 0).1
  let B := ZFSet.zfSetToNatSet (xs 1).1
  have h_eq : ∀ e : ℕ,
      (∀ n_m : M, n_m.1 ∈ ZFSet.omega →
        ((n_m.1 ∈ (xs 0).1 → (xs 1).1 ⊆ ZFSet.omega ∧ ∃ e' n' y : ℕ,
          ZFSet.zfNat.{u} e = ZFSet.zfNat.{u} e' ∧ n_m.1 = ZFSet.zfNat.{u} n' ∧
          ZFSet.zfNat.{u} 1 = ZFSet.zfNat.{u} y ∧
          y ∈ Code.eval B.oracle (Denumerable.ofNat Code e') n') ∧
        (n_m.1 ∉ (xs 0).1 → (xs 1).1 ⊆ ZFSet.omega ∧ ∃ e' n' y : ℕ,
          ZFSet.zfNat.{u} e = ZFSet.zfNat.{u} e' ∧ n_m.1 = ZFSet.zfNat.{u} n' ∧
          ZFSet.zfNat.{u} 0 = ZFSet.zfNat.{u} y ∧
          y ∈ Code.eval B.oracle (Denumerable.ofNat Code e') n'))) ↔
      Code.eval B.oracle (Denumerable.ofNat Code e) = A.oracle := by
    intro e; constructor
    · intro h; ext n v; rw [Set.oracle_apply, Part.mem_some_iff]
      have hnM : ZFSet.zfNat.{u} n ∈ M :=
        hM.isRudimentaryClosed.mem_of_mem_omega (ZFSet.zfNat_mem_omega n)
      obtain ⟨h1, h0⟩ := h ⟨ZFSet.zfNat n, hnM⟩ (ZFSet.zfNat_mem_omega n)
      by_cases hnA : n ∈ A
      · obtain ⟨-, e', n', y, he', hn', hy', hev⟩ := h1 (ZFSet.mem_zfSetToNatSet_iff.mp hnA)
        obtain rfl := ZFSet.zfNat_injective he'
        obtain rfl := ZFSet.zfNat_injective hn'
        obtain rfl := ZFSet.zfNat_injective hy'
        exact ⟨fun hv ↦ Part.mem_unique hv hev ▸ by simp [hnA],
          fun hv ↦ (show v = 1 by simpa [hnA] using hv) ▸ hev⟩
      · obtain ⟨-, e', n', y, he', hn', hy', hev⟩ :=
          h0 (ZFSet.mem_zfSetToNatSet_iff.not.mp hnA)
        obtain rfl := ZFSet.zfNat_injective he'
        obtain rfl := ZFSet.zfNat_injective hn'
        obtain rfl := ZFSet.zfNat_injective hy'
        exact ⟨fun hv ↦ Part.mem_unique hv hev ▸ by simp [hnA],
          fun hv ↦ (show v = 0 by simpa [hnA] using hv) ▸ hev⟩
    · intro hev n_m hnω
      obtain ⟨n, hn⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hnω
      rw [hn]
      constructor
      · intro hnA; refine ⟨hx1, e, n, 1, rfl, rfl, rfl, ?_⟩
        have hnA' : n ∈ A := ZFSet.mem_zfSetToNatSet_iff.mpr hnA
        rw [hev, Set.oracle_apply]; simp [hnA']
      · intro hnA; refine ⟨hx1, e, n, 0, rfl, rfl, rfl, ?_⟩
        have hnA' : n ∉ A := ZFSet.mem_zfSetToNatSet_iff.not.mpr hnA
        rw [hev, Set.oracle_apply]; simp [hnA']
  constructor
  · rintro ⟨e, he, hev⟩
    refine ⟨he ▸ ZFSet.zfNat_mem_omega e, ?_⟩
    simpa [he] using (h_eq e).mpr hev
  · rintro ⟨heω, hall⟩
    obtain ⟨e, he⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp heω
    refine ⟨e, he, (h_eq e).mp ?_⟩
    simpa [he] using hall

/-- Turing reducibility `A.oracle ≤ᵀ B.oracle` between subsets of `ZFSet.omega` is
class-definable over every transitive $\mathrm{ZF}$-model `M`. -/
theorem isClassDefinable_turingReducible {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 2 fun xs ↦
      (xs 0).1 ⊆ ZFSet.omega ∧ (xs 1).1 ⊆ ZFSet.omega ∧
        (ZFSet.zfSetToNatSet (xs 0).1).oracle ≤ᵀ (ZFSet.zfSetToNatSet (xs 1).1).oracle := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  have hrel := ((isClassDefinable_codeEvalEq hM).comp₃ (v 3 1) (v 3 2) (v 3 0)).ex_zfNat hM
  refine IsClassDefinable.congr (fun xs ↦ ?_) hrel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Code.turingReducible_iff_exists_code, ZFSet.zfNat_inj]
  constructor
  · rintro ⟨hx0, hx1, c, hc⟩
    exact ⟨encode c, hx0, hx1, encode c, rfl, by rwa [ofNat_encode]⟩
  · rintro ⟨e, hx0, hx1, e', he', hev⟩
    exact ⟨hx0, hx1, Denumerable.ofNat Code e', he' ▸ hev⟩

/-- Turing equivalence `A.oracle ≡ᵀ B.oracle` between subsets of `ZFSet.omega` is
class-definable over every transitive $\mathrm{ZF}$-model `M`. -/
theorem isClassDefinable_turingEquivalent {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 2 fun xs ↦
      (xs 0).1 ⊆ ZFSet.omega ∧ (xs 1).1 ⊆ ZFSet.omega ∧
        (ZFSet.zfSetToNatSet (xs 0).1).oracle ≡ᵀ (ZFSet.zfSetToNatSet (xs 1).1).oracle := by
  refine IsClassDefinable.congr (fun xs ↦ ?_)
    ((isClassDefinable_turingReducible hM).and
      ((isClassDefinable_turingReducible hM).relabel (![1, 0] : Fin 2 → Fin 2)))
  simp only [TuringEquivalent, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    and_assoc]
  exact and_congr_right fun hx0 ↦ and_congr_right fun hx1 ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hx1, hx0, h2⟩, fun ⟨h1, _, _, h2⟩ ↦ ⟨h1, h2⟩⟩

end ZFClass
