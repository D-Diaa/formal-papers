module

public import PaperLib.Computability.TuringDegree.Basic
public import PaperLib.SetTheory.InnerModel.RealEncoding

import PaperLib.Computability.TuringDegree.SingleOracle.Substitution
import PaperLib.SetTheory.InnerModel.FiniteWalkDefinability
import PaperLib.SetTheory.InnerModel.OracleDefinability
import TauCeti.Computability.SingleOracle.Universal

/-!
# Computability Closure and Internal Turing Degrees in Transitive ZF Models

Computability-theoretic closure and internal Turing-degree structure over any transitive
$\mathrm{ZF}$-model `M : ZFClass.{u}`, proved under standard Lean axioms (cf. T. Jech,
*Set Theory*, 3rd Millennium ed., Springer, 2003, Ch. 13 and 25; R. I. Soare, *Recursively
Enumerable Sets and Degrees*, Springer, 1987, Ch. III):
1. Closure of `M.realsOf` under $\le_{\mathrm{T}}$, computable sets, complements, joins, jump,
   iterated jumps, and $\omega$-jump, with class-definability of `jump` and `omegaJump`.
2. Internal countable joins `ZFSet.zfJoinReals`, closure in `M.realsOf`, and slice reductions.
3. Internal cones `M.turingIicReals`, degrees `M.turingDegreeOfIn` and `M.turingDegreesOf`,
   definable orderings `M.turingDegreeLe`/`Lt`, upper cones `M.turingUpperCone`, suprema, jump,
   $\omega$-jump, functional graphs `M.turingDegree{Jump,OmegaJump}Fn`, and separation witnesses.

## Formalization notes
None.
-/

public section

universe u

open scoped Computability

/-! ### 1. Computability Helpers for the $\omega$-Jump -/

section ComputabilityHelpers

open Denumerable Encodable TauCeti.Oracle.Single PaperLib.Oracle.Single

private lemma turingReducible_omegaJump_omegaJump {A B : Set ℕ} (h : A.oracle ≤ᵀ B.oracle) :
    A.omegaJump.oracle ≤ᵀ B.omegaJump.oracle := by
  obtain ⟨c₀, hc₀⟩ := Code.turingReducible_iff_exists_code.mp h
  have hbind : ∀ a (f : ℕ →. ℕ), (Part.some a >>= f) = f a := fun a f ↦ Part.bind_some a f
  let fDiag : ℕ → ℕ := fun p ↦ encode (Code.comp (Code.substOracle
    (Denumerable.ofNat Code p.unpair.2) (Denumerable.ofNat Code p.unpair.1))
    (Nat.Partrec.Code.const p.unpair.2).toSingleOracleCode)
  have hfDiag : Primrec fDiag := Primrec.encode.comp <| Code.primrec₂_comp.comp
    (Code.primrec₂_substOracle.comp ((Primrec.ofNat Code).comp (Primrec.snd.comp Primrec.unpair))
      ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair)))
    (Nat.Partrec.Code.primrec_toSingleOracleCode.comp
      (Nat.Partrec.Code.primrec_const.comp (Primrec.snd.comp Primrec.unpair)))
  obtain ⟨mCode, hmCode⟩ := Nat.Partrec.Code.exists_code.1 hfDiag.to_comp.partrec
  have hmSpec : ∀ c e, mCode.eval (Nat.pair c e) = Part.some (fDiag (Nat.pair c e)) :=
    fun c e ↦ by simpa using congrFun hmCode (Nat.pair c e)
  let stepCode : Code → Code := fun c ↦
    Code.comp Code.oracle (Code.curry mCode.toSingleOracleCode (encode c))
  have hstep : Primrec stepCode := Code.primrec₂_comp.comp (Primrec.const Code.oracle)
    (Code.primrec₂_curry.comp (Primrec.const mCode.toSingleOracleCode) Primrec.encode)
  have hstep_eval : ∀ {X Y : Set ℕ} {c : Code}, Code.eval Y.oracle c = X.oracle →
      Code.eval Y.jump.oracle (stepCode c) = X.jump.oracle := fun {X Y c} hc ↦ by
    ext e; simp only [stepCode, Code.eval_comp, Code.eval_curry, Code.eval_oracle,
      Code.eval_toSingleOracleCode, hmSpec]; rw [hbind]
    have hiff : fDiag (Nat.pair (encode c) e) ∈ Y.jump ↔ e ∈ X.jump := by
      simp only [Set.mem_jump, fDiag, Nat.unpair_pair, ofNat_encode, Code.eval_comp,
        Code.eval_toSingleOracleCode, Nat.Partrec.Code.eval_const, Code.eval_substOracle, hc]
      exact Iff.of_eq (congrArg Part.Dom (hbind _ _))
    simp only [Set.oracle_apply]
    by_cases he : e ∈ X.jump <;> [simp [he, hiff.mpr he]; simp [he, mt hiff.mp he]]
  let iterCode : ℕ → Code := fun n ↦ stepCode^[n] c₀
  have hiter : Primrec iterCode :=
    Primrec.nat_iterate Primrec.id (Primrec.const c₀) (hstep.comp Primrec.snd).to₂
  have hiter_eval : ∀ n, Code.eval (Set.jump^[n] B).oracle (iterCode n) =
      (Set.jump^[n] A).oracle := fun n ↦ by
    induction n with
    | zero => simpa [iterCode] using hc₀
    | succ n ih => simp only [iterCode, Function.iterate_succ_apply'] at ih ⊢; exact hstep_eval ih
  obtain ⟨pairCode, hpairCode⟩ := Nat.Partrec.Code.exists_code.1 Primrec₂.natPair.to_comp.partrec
  have hpairSpec : ∀ n x, pairCode.eval (Nat.pair n x) = Part.some (Nat.pair n x) :=
    fun n x ↦ by simpa using congrFun hpairCode (Nat.pair n x)
  let sliceCode : ℕ → Code := fun n ↦
    Code.comp Code.oracle (Code.curry pairCode.toSingleOracleCode n)
  have hslice : Primrec sliceCode := Code.primrec₂_comp.comp (Primrec.const Code.oracle)
    (Code.primrec₂_curry.comp (Primrec.const pairCode.toSingleOracleCode) Primrec.id)
  have hslice_eval : ∀ n, Code.eval B.omegaJump.oracle (sliceCode n) =
      (Set.jump^[n] B).oracle := fun n ↦ by
    ext x; simp only [sliceCode, Code.eval_comp, Code.eval_curry, Code.eval_oracle,
      Code.eval_toSingleOracleCode, hpairSpec]; rw [hbind]
    simp only [Set.oracle_apply]; by_cases hx : x ∈ Set.jump^[n] B <;> simp [hx]
  rw [Set.omegaJump_def]
  refine Set.uniformJoin_turingReducible_of_uniform
    (Code.primrec₂_substOracle.comp hiter hslice).to_comp.computableIn fun n ↦ ?_
  rw [Code.eval_substOracle, hslice_eval, hiter_eval]

private lemma turingEquivalent_omegaJump_omegaJump {A B : Set ℕ} (h : A.oracle ≡ᵀ B.oracle) :
    A.omegaJump.oracle ≡ᵀ B.omegaJump.oracle :=
  ⟨turingReducible_omegaJump_omegaJump h.1, turingReducible_omegaJump_omegaJump h.2⟩

private lemma turingEquivalent_turingJoin {A₁ A₂ B₁ B₂ : Set ℕ}
    (hA : A₁.oracle ≡ᵀ A₂.oracle) (hB : B₁.oracle ≡ᵀ B₂.oracle) :
    (A₁.turingJoin B₁).oracle ≡ᵀ (A₂.turingJoin B₂).oracle := by
  rw [← TuringDegree.ofSet_eq_ofSet_iff, TuringDegree.ofSet_turingJoin,
    TuringDegree.ofSet_turingJoin, TuringDegree.ofSet_eq_ofSet_iff.mpr hA,
    TuringDegree.ofSet_eq_ofSet_iff.mpr hB]

end ComputabilityHelpers


/-! ### 2. Computability Closure and Definability of Real Operations inside `M.IsZFModel` -/

namespace ZFClass

open Denumerable Encodable TauCeti.Oracle.Single Computability

private lemma zfNat_mem {M : ZFClass.{u}} (hM : M.IsZFModel) (n : ℕ) : ZFSet.zfNat.{u} n ∈ M :=
  hM.isRudimentaryClosed.mem_of_mem_omega (ZFSet.zfNat_mem_omega n)

private lemma natSetToZFSet_zfSetToNatSet_mem {M : ZFClass.{u}} {x : ZFSet.{u}}
    (hx : x ∈ M.realsOf) : ZFSet.natSetToZFSet.{u} (ZFSet.zfSetToNatSet x) ∈ M := by
  obtain ⟨hxω, hxM⟩ := mem_realsOf_iff.mp hx; rwa [ZFSet.natSetToZFSet_zfSetToNatSet hxω]

private lemma sep_omega_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {P : ZFSet.{u} → Prop}
    (hP : M.IsClassDefinable 1 fun xs ↦ P (xs 0).1) : ZFSet.omega.sep P ∈ M :=
  IsClassDefinable.sep_mem hM.isTransitiveClass hM.satisfiesComprehension
    hM.isRudimentaryClosed.omega_mem hP

private lemma eval_universal_oracle (Z : Set ℕ) (e : ℕ) :
    Code.eval Z.oracle Code.universal (Nat.pair e e) =
      Code.eval Z.oracle (Denumerable.ofNat Code e) e := by
  rw [show Z.oracle = ((Z.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) from funext Z.oracle_apply,
    Code.eval_universal]

private lemma natSetToZFSet_mem_of_omegaPred {M : ZFClass.{u}} (hM : M.IsZFModel)
    {F : Set ℕ → Set ℕ}
    (hQ : M.IsClassDefinable 2 fun xs ↦
      (xs 0).1 ⊆ ZFSet.omega ∧ (xs 1).1 ∈ ZFSet.omega ∧
        ∃ n : ℕ, (xs 1).1 = ZFSet.zfNat.{u} n ∧ n ∈ F (ZFSet.zfSetToNatSet (xs 0).1))
    {Z : Set ℕ} (hZ : ZFSet.natSetToZFSet.{u} Z ∈ M) : ZFSet.natSetToZFSet.{u} (F Z) ∈ M := by
  let zZ := ZFSet.natSetToZFSet.{u} Z
  let P : ZFSet.{u} → Prop := fun x ↦ zZ ⊆ ZFSet.omega ∧ x ∈ ZFSet.omega ∧
    ∃ n : ℕ, x = ZFSet.zfNat.{u} n ∧ n ∈ F (ZFSet.zfSetToNatSet zZ)
  have hsep : ZFSet.omega.sep P ∈ M := sep_omega_mem hM (hQ.fix ⟨zZ, hZ⟩)
  suffices hEq : ZFSet.omega.sep P = ZFSet.natSetToZFSet.{u} (F Z) from hEq ▸ hsep
  ext x; simp only [ZFSet.mem_sep, ZFSet.mem_natSetToZFSet_iff, P, zZ,
    ZFSet.zfSetToNatSet_natSetToZFSet]
  constructor
  · rintro ⟨_, _, _, n, rfl, hn⟩; exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨ZFSet.zfNat_mem_omega n, ZFSet.natSetToZFSet_subset_omega Z,
      ZFSet.zfNat_mem_omega n, n, rfl, hn⟩

private lemma isClassDefinable_natSetMap {M : ZFClass.{u}} (hM : M.IsZFModel) {F : Set ℕ → Set ℕ}
    (hQ : M.IsClassDefinable 2 fun xs ↦
      (xs 0).1 ⊆ ZFSet.omega ∧ (xs 1).1 ∈ ZFSet.omega ∧
        ∃ n : ℕ, (xs 1).1 = ZFSet.zfNat.{u} n ∧ n ∈ F (ZFSet.zfSetToNatSet (xs 0).1)) :
    M.IsClassDefinable 2 fun xs ↦
      (xs 0).1 ⊆ ZFSet.omega ∧
        (xs 1).1 = ZFSet.natSetToZFSet.{u} (F (ZFSet.zfSetToNatSet (xs 0).1)) := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let hω2 := isDefTerm_const (M := M) (n := 2) ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩
  have hall := (((v 3 0).mem (v 3 2)).iff (hQ.comp₂ (v 3 1) (v 3 0))).all_mem hω2
  refine IsClassDefinable.congr (fun xs ↦ ?_)
    (((v 2 0).sub hM hω2).and <| ((v 2 1).sub hM hω2).and hall)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun hx0 ↦ ?_; constructor
  · intro hEq; refine ⟨hEq ▸ ZFSet.natSetToZFSet_subset_omega _, fun x hxω ↦ ?_⟩
    obtain ⟨n, hxn⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hxω
    rw [hEq, hxn, ZFSet.zfNat_mem_natSetToZFSet_iff]
    exact ⟨fun hn ↦ ⟨hx0, ZFSet.zfNat_mem_omega n, n, rfl, hn⟩,
      fun ⟨_, _, n', hn', hn⟩ ↦ ZFSet.zfNat_injective hn' ▸ hn⟩
  · rintro ⟨hx1, hiff⟩; ext x; rw [ZFSet.mem_natSetToZFSet_iff]; constructor
    · intro hx; obtain ⟨n, hxn⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp (hx1 hx); rw [hxn] at hx ⊢
      obtain ⟨_, _, n', hn', hn⟩ := (hiff ⟨ZFSet.zfNat n, zfNat_mem hM n⟩
        (ZFSet.zfNat_mem_omega n)).mp hx
      exact ⟨n, ZFSet.zfNat_injective hn' ▸ hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact (hiff ⟨ZFSet.zfNat n, zfNat_mem hM n⟩ (ZFSet.zfNat_mem_omega n)).mpr
        ⟨hx0, ZFSet.zfNat_mem_omega n, n, rfl, hn⟩

/-- If `B` is encoded in a transitive $\mathrm{ZF}$-model `M` and `A.oracle ≤ᵀ B.oracle`, then
`ZFSet.natSetToZFSet A ∈ M`. -/
theorem natSetToZFSet_mem_of_turingReducible {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A B : Set ℕ} (hB : ZFSet.natSetToZFSet.{u} B ∈ M) (hAB : A.oracle ≤ᵀ B.oracle) :
    ZFSet.natSetToZFSet.{u} A ∈ M := by
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.mp hAB
  let e := encode c; let zB := ZFSet.natSetToZFSet.{u} B
  let P : ZFSet.{u} → Prop := fun z ↦ zB ⊆ ZFSet.omega ∧ ∃ e' n' y' : ℕ,
    ZFSet.zfNat.{u} e = ZFSet.zfNat.{u} e' ∧ z = ZFSet.zfNat.{u} n' ∧
    ZFSet.zfNat.{u} 1 = ZFSet.zfNat.{u} y' ∧
    y' ∈ Code.eval (ZFSet.zfSetToNatSet zB).oracle (Denumerable.ofNat Code e') n'
  have hsep : ZFSet.omega.sep P ∈ M := sep_omega_mem hM
    ((isClassDefinable_oracleEval hM).comp₄ (isDefTerm_const ⟨zB, hB⟩)
      (isDefTerm_zfNat hM 1 e) (isDefTerm_var 0) (isDefTerm_zfNat hM 1 1))
  suffices hEq : ZFSet.omega.sep P = ZFSet.natSetToZFSet.{u} A from hEq ▸ hsep
  ext z; simp only [ZFSet.mem_sep, ZFSet.mem_natSetToZFSet_iff, P]; constructor
  · rintro ⟨_, _, e', n', y', he', rfl, hy', hev⟩
    obtain rfl := ZFSet.zfNat_injective he'; obtain rfl := ZFSet.zfNat_injective hy'
    simp only [zB, ZFSet.zfSetToNatSet_natSetToZFSet, e, ofNat_encode, hc,
      Set.oracle_apply, Part.mem_some_iff] at hev
    exact ⟨n', by by_contra hnA; simp [hnA] at hev, rfl⟩
  · rintro ⟨n, hnA, rfl⟩
    refine ⟨ZFSet.zfNat_mem_omega n, ZFSet.natSetToZFSet_subset_omega B, e, n, 1, rfl, rfl, rfl, ?_⟩
    simp [zB, ZFSet.zfSetToNatSet_natSetToZFSet, e, ofNat_encode, hc,
      Set.oracle_apply, hnA]

/-- Every computable `A : Set ℕ` has `ZFSet.natSetToZFSet A ∈ M`. -/
theorem natSetToZFSet_mem_of_computablePred {M : ZFClass.{u}} (hM : M.IsZFModel) {A : Set ℕ}
    (hA : ComputablePred (· ∈ A)) : ZFSet.natSetToZFSet.{u} A ∈ M :=
  natSetToZFSet_mem_of_turingReducible hM
    (ZFSet.natSetToZFSet_empty ▸ hM.isRudimentaryClosed.empty_mem)
    ((Set.turingReducible_empty_iff A).mpr hA)

/-- If `ZFSet.natSetToZFSet A ∈ M`, then `ZFSet.natSetToZFSet Aᶜ ∈ M`. -/
theorem natSetToZFSet_compl_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {A : Set ℕ}
    (hA : ZFSet.natSetToZFSet.{u} A ∈ M) : ZFSet.natSetToZFSet.{u} Aᶜ ∈ M :=
  ZFSet.natSetToZFSet_compl A ▸
    hM.isRudimentaryClosed.sdiff_mem hM.isRudimentaryClosed.omega_mem hA

/-- If `ZFSet.natSetToZFSet A ∈ M` and `ZFSet.natSetToZFSet B ∈ M`, then
`ZFSet.natSetToZFSet (A.turingJoin B) ∈ M`. -/
theorem natSetToZFSet_turingJoin_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {A B : Set ℕ}
    (hA : ZFSet.natSetToZFSet.{u} A ∈ M) (hB : ZFSet.natSetToZFSet.{u} B ∈ M) :
    ZFSet.natSetToZFSet.{u} (A.turingJoin B) ∈ M := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let zA := ZFSet.natSetToZFSet.{u} A; let zB := ZFSet.natSetToZFSet.{u} B
  let P : ZFSet.{u} → Prop := fun z ↦
    (∃ a : M, a.1 ∈ zA ∧ ∃ k : ℕ, a.1 = ZFSet.zfNat.{u} k ∧ z = ZFSet.zfNat.{u} (2 * k)) ∨
    (∃ b : M, b.1 ∈ zB ∧ ∃ w : M,
      (∃ k : ℕ, b.1 = ZFSet.zfNat.{u} k ∧ w.1 = ZFSet.zfNat.{u} (2 * k)) ∧ z = insert w.1 w.1)
  have hsep : ZFSet.omega.sep P ∈ M := sep_omega_mem hM
    ((((isClassDefinable_two_mul hM).comp₂ (v 2 0) (v 2 1)).ex_mem (isDefTerm_const ⟨zA, hA⟩)).or
      (((isClassDefinable_two_mul hM).comp₂ (v 3 1) (v 3 0) |>.and
          ((v 3 2).eq ((v 3 0).succ hM))).ex.ex_mem (isDefTerm_const ⟨zB, hB⟩)))
  suffices hEq : ZFSet.omega.sep P = ZFSet.natSetToZFSet.{u} (A.turingJoin B) from hEq ▸ hsep
  ext z; simp only [ZFSet.mem_sep, ZFSet.mem_natSetToZFSet_iff, P]; constructor
  · rintro ⟨_, ⟨a, ha, k, hak, rfl⟩ | ⟨b, hb, w, ⟨k, hbk, hw⟩, rfl⟩⟩
    · exact ⟨2 * k, Set.two_mul_mem_turingJoin.mpr (by simpa [zA, hak] using ha), rfl⟩
    · exact ⟨2 * k + 1, Set.two_mul_add_one_mem_turingJoin.mpr (by simpa [zB, hbk] using hb),
        by rw [hw, ← ZFSet.zfNat_succ]⟩
  · rintro ⟨n, hn, rfl⟩; refine ⟨ZFSet.zfNat_mem_omega n, ?_⟩
    rw [Set.turingJoin_eq_join, Set.mem_join] at hn
    rcases hn with ⟨_, hnA⟩ | ⟨_, hnB⟩
    · exact Or.inl ⟨⟨ZFSet.zfNat (n / 2), zfNat_mem hM _⟩,
        ZFSet.zfNat_mem_natSetToZFSet_iff.mpr hnA, n / 2, rfl,
        by rw [Nat.mul_div_cancel' (by omega)]⟩
    · exact Or.inr ⟨⟨ZFSet.zfNat (n / 2), zfNat_mem hM _⟩,
        ZFSet.zfNat_mem_natSetToZFSet_iff.mpr hnB, ⟨ZFSet.zfNat (2 * (n / 2)), zfNat_mem hM _⟩,
        ⟨n / 2, rfl, rfl⟩, by rw [← ZFSet.zfNat_succ, show 2 * (n / 2) + 1 = n by omega]⟩

private lemma isClassDefinable_jumpPred {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 2 fun xs ↦
      (xs 0).1 ⊆ ZFSet.omega ∧ (xs 1).1 ∈ ZFSet.omega ∧
        ∃ e : ℕ, (xs 1).1 = ZFSet.zfNat.{u} e ∧ e ∈ (ZFSet.zfSetToNatSet (xs 0).1).jump := by
  let eU := encode Code.universal; let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  have hev := ((isClassDefinable_oracleEval hM).comp₄ (v 4 2) (isDefTerm_zfNat hM 4 eU)
    (v 4 1) (v 4 0)).ex_omega hM
  have hraw := ((v 2 1).mem (isDefTerm_const ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩)).and
    ((((isClassDefinable_natPair hM).comp₃ (v 3 2) (v 3 2) (v 3 0)).and hev).ex_omega hM)
  refine IsClassDefinable.congr (fun xs ↦ ?_) hraw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; constructor
  · rintro ⟨hx0, hx1ω, e, hxe, he⟩
    rw [Set.mem_jump, ← eval_universal_oracle, Part.dom_iff_mem] at he; obtain ⟨y, hy⟩ := he
    refine ⟨hx1ω, ⟨ZFSet.zfNat (Nat.pair e e), zfNat_mem hM _⟩, ZFSet.zfNat_mem_omega _,
      ⟨e, e, hxe, hxe, rfl⟩, ⟨ZFSet.zfNat y, zfNat_mem hM y⟩, ZFSet.zfNat_mem_omega y,
      hx0, eU, Nat.pair e e, y, rfl, rfl, rfl, ?_⟩
    simpa [eU, ofNat_encode] using hy
  · rintro ⟨hx1ω, p, -, ⟨a, b, ha, hb, hp⟩, y, -, hx0, e', n', y', he', hn', _, hev⟩
    obtain ⟨e, he⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx1ω
    obtain rfl := ZFSet.zfNat_injective he'
    have hne : n' = Nat.pair e e := by
      rw [← ZFSet.zfNat_inj, ← hn', hp, ZFSet.zfNat_injective (ha.symm.trans he),
        ZFSet.zfNat_injective (hb.symm.trans he)]
    subst hne; rw [ofNat_encode, eval_universal_oracle] at hev
    exact ⟨hx0, hx1ω, e, he, Set.mem_jump.mpr (Part.dom_iff_mem.mpr ⟨y', hev⟩)⟩

/-- If `ZFSet.natSetToZFSet Z ∈ M`, then `ZFSet.natSetToZFSet Z.jump ∈ M`. -/
theorem natSetToZFSet_jump_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {Z : Set ℕ}
    (hZ : ZFSet.natSetToZFSet.{u} Z ∈ M) : ZFSet.natSetToZFSet.{u} Z.jump ∈ M :=
  natSetToZFSet_mem_of_omegaPred hM (isClassDefinable_jumpPred hM) hZ

/-- The single-jump graph on subsets of `ZFSet.omega` is class-definable over `M`. -/
theorem isClassDefinable_natSetJump {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 2 fun xs ↦
      (xs 0).1 ⊆ ZFSet.omega ∧
        (xs 1).1 = ZFSet.natSetToZFSet.{u} (ZFSet.zfSetToNatSet (xs 0).1).jump :=
  isClassDefinable_natSetMap hM (isClassDefinable_jumpPred hM)

/-- Every finite iterated jump of a real in `M` belongs to `M`. -/
theorem natSetToZFSet_iterate_jump_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {Z : Set ℕ}
    (hZ : ZFSet.natSetToZFSet.{u} Z ∈ M) :
    ∀ n : ℕ, ZFSet.natSetToZFSet.{u} (Set.jump^[n] Z) ∈ M
  | 0 => by simpa using hZ
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact natSetToZFSet_jump_mem hM (natSetToZFSet_iterate_jump_mem hM hZ n)

private lemma isClassDefinable_natSetIterJump {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 3 fun xs ↦
      (xs 0).1 ⊆ ZFSet.omega ∧
        ∃ n : ℕ, (xs 1).1 = ZFSet.zfNat.{u} n ∧
          (xs 2).1 = ZFSet.natSetToZFSet.{u} (Set.jump^[n] (ZFSet.zfSetToNatSet (xs 0).1)) := by
  let D := M.realsOf; have hD := realsOf_mem hM
  have hmemD : ∀ {z}, z ∈ D → z ∈ M := fun hz ↦ hM.isTransitiveClass.mem_of_mem hD hz
  let step : ZFSet.{u} → ZFSet.{u} := fun z ↦ ZFSet.natSetToZFSet.{u} (ZFSet.zfSetToNatSet z).jump
  have hstepD : ∀ z ∈ D, step z ∈ D := fun z hz ↦ by
    obtain ⟨A, hAM, rfl⟩ := exists_natSetToZFSet_eq_of_mem_realsOf hz
    simpa [step, D, ZFSet.zfSetToNatSet_natSetToZFSet] using
      natSetToZFSet_mem_realsOf_iff.mpr (natSetToZFSet_jump_mem hM hAM)
  have hiter_eq : ∀ z ∈ D, ∀ m : ℕ,
      step^[m] z = ZFSet.natSetToZFSet.{u} (Set.jump^[m] (ZFSet.zfSetToNatSet z)) := fun z hz m ↦ by
    induction m with
    | zero => simp [ZFSet.natSetToZFSet_zfSetToNatSet (mem_realsOf_iff.mp hz).1]
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp [step]
  have hiter_mem : ∀ z ∈ D, ∀ m : ℕ, step^[m] z ∈ D := fun z hz m ↦ by
    induction m with
    | zero => exact hz
    | succ _ ih => rw [Function.iterate_succ_apply']; exact hstepD _ ih
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let hDc (n : ℕ) := isDefTerm_const (M := M) (n := n) ⟨D, hD⟩
  have hc1 := (((v 7 2).eq ((v 7 1).pair hM (v 7 0))).ex_mem (hDc 6)
    |>.ex_mem ((v 5 3).succ hM)).all_mem (v 4 0)
  have hc2 := (((((v 7 2).pair hM (v 7 1)).mem (v 7 3)).imp <|
    (((v 7 2).pair hM (v 7 0)).mem (v 7 3)).imp ((v 7 1).eq (v 7 0)))
    |>.all_mem (hDc 6) |>.all_mem (hDc 5) |>.all_mem ((v 4 2).succ hM))
  have hc3 := ((isDefTerm_empty hM 4).pair hM (v 4 1)).mem (v 4 0)
  have hc4 := ((((v 6 1).pair hM (v 6 0) |>.mem (v 6 2)).imp
    ((((isClassDefinable_natSetJump hM).comp₂ (v 7 1) (v 7 0)).and
      ((((v 7 2).succ hM).pair hM (v 7 0)).mem (v 7 3))).ex_mem (hDc 6)))
    |>.all_mem (hDc 5) |>.all_mem (v 4 2))
  have hc5 := ((v 4 2).pair hM (v 4 3)).mem (v 4 0)
  have hgoal := ((v 3 0).mem (hDc 3)).and
    (((v 3 1).mem (isDefTerm_const ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩)).and
      (((v 3 2).mem (hDc 3)).and (IsClassDefinable.ex (hc1.and (hc2.and (hc3.and (hc4.and hc5)))))))
  refine IsClassDefinable.congr (fun xs ↦ ?_) hgoal; constructor
  · rintro ⟨hx0ω, n, hx1, hx2⟩
    have hx0D : (xs 0).1 ∈ D := mem_realsOf_iff.mpr ⟨hx0ω, (xs 0).2⟩
    have hx2D : (xs 2).1 ∈ D := hx2 ▸ hiter_eq _ hx0D n ▸ hiter_mem _ hx0D n
    refine ⟨hx0D, hx1 ▸ ZFSet.zfNat_mem_omega n, hx2D,
      ⟨ZFSet.mkFnPrefix (n + 1) fun m ↦ step^[m] (xs 0).1, hM.isRudimentaryClosed.range_fin_mem
        fun i ↦ hM.isRudimentaryClosed.pair_mem (zfNat_mem hM i.1)
          (hmemD (hiter_mem _ hx0D i.1))⟩, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hx1, hx2, ← hiter_eq _ hx0D n]
    refine ⟨fun p hp ↦ ?_, fun i _ v₁ _ v₂ _ h₁ h₂ ↦ ?_,
      ZFSet.zfNat_zero ▸ ZFSet.pair_mem_mkFnPrefix_iff.mpr ⟨Nat.zero_lt_succ n, rfl⟩,
      fun i hi v hvD hiv ↦ ?_, ZFSet.pair_mem_mkFnPrefix_iff.mpr ⟨Nat.lt_succ_self n, rfl⟩⟩
    · obtain ⟨i, hi, hp_eq⟩ := ZFSet.mem_mkFnPrefix_iff.mp hp
      exact ⟨⟨ZFSet.zfNat i, zfNat_mem hM i⟩,
        ZFSet.zfNat_succ n ▸ ZFSet.zfNat_mem_zfNat_iff.mpr hi,
        ⟨_, hmemD (hiter_mem _ hx0D i)⟩, hiter_mem _ hx0D i, hp_eq⟩
    · obtain ⟨hji, hv₁⟩ := ZFSet.pair_inj.mp (ZFSet.mem_mkFnPrefix_iff.mp h₁).choose_spec.2
      obtain ⟨hj'i, hv₂⟩ := ZFSet.pair_inj.mp (ZFSet.mem_mkFnPrefix_iff.mp h₂).choose_spec.2
      rw [hv₁, hv₂, ZFSet.zfNat_injective (hji.symm.trans hj'i)]
    · obtain ⟨m, hm, him⟩ := ZFSet.mem_zfNat_iff.mp hi; rw [him] at hiv ⊢
      have hv : v.1 = step^[m] (xs 0).1 := (ZFSet.pair_mem_mkFnPrefix_iff.mp hiv).2
      exact ⟨⟨_, hmemD (hiter_mem _ hx0D (m + 1))⟩, hiter_mem _ hx0D (m + 1),
        ⟨(mem_realsOf_iff.mp hvD).1, by dsimp only; rw [Function.iterate_succ_apply', ← hv]⟩,
        ZFSet.zfNat_succ m ▸ ZFSet.pair_mem_mkFnPrefix_iff.mpr ⟨Nat.succ_lt_succ hm, rfl⟩⟩
  · rintro ⟨hx0D, hx1ω, hx2D, ⟨w, _⟩, _, huniq, hw0, hstep, hwn⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at huniq hw0 hstep hwn
    obtain ⟨n, hn⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx1ω
    have hwalk : ∀ m ≤ n, ZFSet.pair (ZFSet.zfNat.{u} m) (step^[m] (xs 0).1) ∈ w := fun m hm ↦ by
      induction m with
      | zero => exact ZFSet.zfNat_zero ▸ hw0
      | succ m ih =>
        have hmn : m < n := Nat.lt_of_succ_le hm
        obtain ⟨v', _, ⟨_, hv'⟩, hpair⟩ := hstep ⟨ZFSet.zfNat m, zfNat_mem hM m⟩
          (hn ▸ ZFSet.zfNat_mem_zfNat_iff.mpr hmn) ⟨_, hmemD (hiter_mem _ hx0D m)⟩
          (hiter_mem _ hx0D m) (ih hmn.le)
        have hv'' : v'.1 = step (step^[m] (xs 0).1) := hv'
        rw [ZFSet.zfNat_succ, Function.iterate_succ_apply', ← hv'']; exact hpair
    have hwn' : ZFSet.pair (ZFSet.zfNat.{u} n) (xs 2).1 ∈ w := by rwa [← hn]
    have hn_in : ZFSet.zfNat.{u} n ∈ insert (xs 1).1 (xs 1).1 := by
      rw [hn, ← ZFSet.zfNat_succ]; exact ZFSet.zfNat_mem_zfNat_iff.mpr (Nat.lt_succ_self n)
    have hEq := huniq ⟨ZFSet.zfNat n, zfNat_mem hM n⟩ hn_in (xs 2) hx2D
      ⟨_, hmemD (hiter_mem _ hx0D n)⟩ (hiter_mem _ hx0D n) hwn' (hwalk n le_rfl)
    exact ⟨(mem_realsOf_iff.mp hx0D).1, n, hn, hEq.trans (hiter_eq _ hx0D n)⟩

private lemma isClassDefinable_omegaJumpPred {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 2 fun xs ↦
      (xs 0).1 ⊆ ZFSet.omega ∧ (xs 1).1 ∈ ZFSet.omega ∧
        ∃ p : ℕ, (xs 1).1 = ZFSet.zfNat.{u} p ∧
          p ∈ (ZFSet.zfSetToNatSet (xs 0).1).omegaJump := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  have hbody := ((isClassDefinable_natPair hM).comp₃ (v 4 1) (v 4 0) (v 4 3)).and
    (IsClassDefinable.ex
      (((isClassDefinable_natSetIterJump hM).comp₃ (v 5 3) (v 5 2) (v 5 0)).and
        ((v 5 1).mem (v 5 0))))
  have hraw := ((v 2 1).mem (isDefTerm_const ⟨ZFSet.omega, hM.isRudimentaryClosed.omega_mem⟩)).and
    ((hbody.ex_omega hM).ex_omega hM)
  refine IsClassDefinable.congr (fun xs ↦ ?_) hraw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; constructor
  · rintro ⟨hx0, hx1ω, m, hxm, hm⟩
    rw [← Nat.pair_unpair m, Set.pair_mem_omegaJump] at hm
    have hzZ : ZFSet.natSetToZFSet.{u} (ZFSet.zfSetToNatSet (xs 0).1) ∈ M := by
      simp [ZFSet.natSetToZFSet_zfSetToNatSet hx0]
    refine ⟨hx1ω, ⟨ZFSet.zfNat m.unpair.1, zfNat_mem hM _⟩, ZFSet.zfNat_mem_omega _,
      ⟨ZFSet.zfNat m.unpair.2, zfNat_mem hM _⟩, ZFSet.zfNat_mem_omega _,
      ⟨m.unpair.1, m.unpair.2, rfl, rfl, by rw [Nat.pair_unpair, hxm]⟩,
      ⟨_, natSetToZFSet_iterate_jump_mem hM hzZ m.unpair.1⟩,
      ⟨hx0, m.unpair.1, rfl, rfl⟩, ZFSet.zfNat_mem_natSetToZFSet_iff.mpr hm⟩
  · rintro ⟨hx1ω, n, -, x, -, ⟨a, b, hna, hxb, hpx⟩, j, ⟨hx0, k, hnk, hjk⟩, hxj⟩
    rw [hjk, ZFSet.zfNat_injective (hnk.symm.trans hna), hxb, ZFSet.zfNat_mem_natSetToZFSet_iff]
      at hxj
    exact ⟨hx0, hx1ω, Nat.pair a b, hpx, (Set.pair_mem_omegaJump _ _ _).mpr hxj⟩

/-- If `ZFSet.natSetToZFSet Z ∈ M`, then `ZFSet.natSetToZFSet Z.omegaJump ∈ M`. -/
theorem natSetToZFSet_omegaJump_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {Z : Set ℕ}
    (hZ : ZFSet.natSetToZFSet.{u} Z ∈ M) : ZFSet.natSetToZFSet.{u} Z.omegaJump ∈ M :=
  natSetToZFSet_mem_of_omegaPred hM (isClassDefinable_omegaJumpPred hM) hZ

/-- The $\omega$-jump graph on subsets of `ZFSet.omega` is class-definable over `M`. -/
theorem isClassDefinable_natSetOmegaJump {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 2 fun xs ↦
      (xs 0).1 ⊆ ZFSet.omega ∧
        (xs 1).1 = ZFSet.natSetToZFSet.{u} (ZFSet.zfSetToNatSet (xs 0).1).omegaJump :=
  isClassDefinable_natSetMap hM (isClassDefinable_omegaJumpPred hM)

end ZFClass

/-! ### 3. Internal Countable Joins of Reals -/

namespace ZFSet

/-- The `ZFSet`-level countable join of an `ω`-indexed family encoded in `g : ZFSet.{u}`. -/
noncomputable def zfJoinReals (g : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.omega.sep fun p ↦ ∃ k m : ℕ, p = zfNat.{u} (Nat.pair k m) ∧
    ∃ r, pair (zfNat.{u} k) r ∈ g ∧ zfNat.{u} m ∈ r

theorem zfJoinReals_def (g : ZFSet.{u}) :
    zfJoinReals g = ZFSet.omega.sep fun p ↦ ∃ k m : ℕ, p = zfNat.{u} (Nat.pair k m) ∧
      ∃ r, pair (zfNat.{u} k) r ∈ g ∧ zfNat.{u} m ∈ r := by rfl

@[simp] theorem zfJoinReals_subset_omega (g : ZFSet.{u}) : zfJoinReals g ⊆ ZFSet.omega := sep_subset

@[grind =] theorem mem_zfJoinReals_iff {g p : ZFSet.{u}} :
    p ∈ zfJoinReals g ↔ ∃ k m : ℕ, p = zfNat.{u} (Nat.pair k m) ∧
      ∃ r, pair (zfNat.{u} k) r ∈ g ∧ zfNat.{u} m ∈ r := by
  simp only [zfJoinReals, mem_sep]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨k, m, hp, hr⟩ ↦ ⟨hp ▸ zfNat_mem_omega _, k, m, hp, hr⟩⟩

@[simp, grind =] theorem pair_mem_zfJoinReals_iff {g : ZFSet.{u}} {k m : ℕ} :
    zfNat.{u} (Nat.pair k m) ∈ zfJoinReals g ↔ ∃ r, pair (zfNat.{u} k) r ∈ g ∧ zfNat.{u} m ∈ r := by
  rw [mem_zfJoinReals_iff]; constructor
  · rintro ⟨k', m', hEq, r, hr⟩
    have hpair := Nat.pair_eq_pair.mp (zfNat_injective hEq)
    exact ⟨r, hpair.1 ▸ hr.1, hpair.2 ▸ hr.2⟩
  · intro hr; exact ⟨k, m, rfl, hr⟩

/-- If `pair (zfNat k) r` is the unique pair in `g` with first coordinate `zfNat k`, then `r` is
Turing reducible to `zfJoinReals g`. -/
theorem turingReducible_zfJoinReals_of_pair_mem {g r : ZFSet.{u}} {k : ℕ}
    (hmem : pair (zfNat.{u} k) r ∈ g) (huniq : ∀ r', pair (zfNat.{u} k) r' ∈ g → r' = r) :
    (zfSetToNatSet r).oracle ≤ᵀ (zfSetToNatSet (zfJoinReals g)).oracle := by
  refine ManyOneReducible.turingReducible_oracle
    ⟨fun m ↦ Nat.pair k m, (Primrec₂.natPair.comp (Primrec.const k) Primrec.id).to_comp, fun m ↦ ?_⟩
  simp only [mem_zfSetToNatSet_iff, pair_mem_zfJoinReals_iff]
  exact ⟨fun hm ↦ ⟨r, hmem, hm⟩, fun ⟨r', hr', hm⟩ ↦ huniq r' hr' ▸ hm⟩

/-- Specialization of `turingReducible_zfJoinReals_of_pair_mem` to `IsFunc ZFSet.omega s g`. -/
theorem turingReducible_zfJoinReals_of_isFunc {s g r : ZFSet.{u}} {k : ℕ}
    (hg : IsFunc ZFSet.omega s g) (hmem : pair (zfNat.{u} k) r ∈ g) :
    (zfSetToNatSet r).oracle ≤ᵀ (zfSetToNatSet (zfJoinReals g)).oracle :=
  turingReducible_zfJoinReals_of_pair_mem hmem fun _ hr' ↦
    (hg.2 (zfNat.{u} k) (zfNat_mem_omega k)).unique hr' hmem

/-- Every element `r ∈ s` is Turing reducible to `zfJoinReals g` for any `IsZFSurjection`. -/
theorem turingReducible_zfJoinReals_of_isZFSurjection {s g r : ZFSet.{u}}
    (hg : IsZFSurjection ZFSet.omega s g) (hr : r ∈ s) :
    (zfSetToNatSet r).oracle ≤ᵀ (zfSetToNatSet (zfJoinReals g)).oracle := by
  have hg' := isZFSurjection_iff.mp hg
  obtain ⟨a, haω, hmem⟩ := hg'.2 r hr
  obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp haω
  exact turingReducible_zfJoinReals_of_isFunc hg'.1 hmem

end ZFSet

namespace ZFClass

open Denumerable Encodable TauCeti.Oracle.Single Computability

/-- For any parameter `g ∈ M` in a transitive $\mathrm{ZF}$-model `M`,
`ZFSet.zfJoinReals g ∈ M.realsOf`. -/
theorem zfJoinReals_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {g : ZFSet.{u}} (hg : g ∈ M) :
    ZFSet.zfJoinReals g ∈ M.realsOf := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  have hbody := ((isClassDefinable_natPair hM).comp₃ (v 3 1) (v 3 0) (v 3 2)).and
    (IsClassDefinable.ex ((isClassDefinable_pairMem_const hM.isTransitiveClass ⟨g, hg⟩ 2 0).and
      ((v 4 1).mem (v 4 0))))
  let P : ZFSet.{u} → Prop := fun p ↦
    ∃ k_z : M, k_z.1 ∈ ZFSet.omega ∧ ∃ m_z : M, m_z.1 ∈ ZFSet.omega ∧
      (∃ k m : ℕ, k_z.1 = ZFSet.zfNat.{u} k ∧ m_z.1 = ZFSet.zfNat.{u} m ∧
        p = ZFSet.zfNat.{u} (Nat.pair k m)) ∧
      ∃ r : M, ZFSet.pair k_z.1 r.1 ∈ g ∧ m_z.1 ∈ r.1
  have hsep : ZFSet.omega.sep P ∈ M := sep_omega_mem hM
    (IsClassDefinable.congr (fun _ ↦ by
      simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
      ((hbody.ex_omega hM).ex_omega hM))
  refine mem_realsOf_iff.mpr ⟨ZFSet.zfJoinReals_subset_omega g, ?_⟩
  suffices hEq : ZFSet.omega.sep P = ZFSet.zfJoinReals g from hEq ▸ hsep
  ext p; rw [ZFSet.mem_sep, ZFSet.mem_zfJoinReals_iff]; constructor
  · rintro ⟨_, k_z, _, m_z, _, ⟨k, m, hkEq, hmEq, rfl⟩, r, hgr, hmr⟩
    rw [hkEq] at hgr; rw [hmEq] at hmr; exact ⟨k, m, rfl, r.1, hgr, hmr⟩
  · rintro ⟨k, m, rfl, r, hgr, hmr⟩
    have hrM := ZFSet.pair_right_mem hM.isTransitiveClass (hM.isTransitiveClass.mem_of_mem hg hgr)
    exact ⟨ZFSet.zfNat_mem_omega _, ⟨ZFSet.zfNat k, zfNat_mem hM k⟩, ZFSet.zfNat_mem_omega k,
      ⟨ZFSet.zfNat m, zfNat_mem hM m⟩, ZFSet.zfNat_mem_omega m, ⟨k, m, rfl, rfl, rfl⟩, ⟨r, hrM⟩,
      hgr, hmr⟩


/-! ### 4. Internal Turing Cones, Degrees, and Degree Ordering inside `M` -/

private lemma sep_realsOf_binary_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (hR : M.IsClassDefinable 2 fun xs ↦ (xs 0).1 ⊆ ZFSet.omega ∧ (xs 1).1 ⊆ ZFSet.omega ∧
      R (xs 0).1 (xs 1).1) {x : ZFSet.{u}} (hx : x ∈ M.realsOf) :
    M.realsOf.sep (fun y ↦ x ⊆ ZFSet.omega ∧ R y x) ∈ M := by
  let P : ZFSet.{u} → Prop := fun y ↦ y ⊆ ZFSet.omega ∧ x ⊆ ZFSet.omega ∧ R y x
  have hdef : M.IsClassDefinable 1 fun xs ↦ P (xs 0).1 :=
    IsClassDefinable.congr (fun _ ↦ by
      simp only [P, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one])
      ((hR.relabel ![1, 0]).fix ⟨x, (mem_realsOf_iff.mp hx).2⟩)
  have hsep : M.realsOf.sep P ∈ M := IsClassDefinable.sep_mem hM.isTransitiveClass
    hM.satisfiesComprehension (realsOf_mem hM) hdef
  suffices hEq : M.realsOf.sep P = M.realsOf.sep (fun y ↦ x ⊆ ZFSet.omega ∧ R y x) from hEq ▸ hsep
  ext y; simp only [ZFSet.mem_sep, P]
  exact ⟨fun ⟨hy, _, hxω, h⟩ ↦ ⟨hy, hxω, h⟩,
    fun ⟨hy, hxω, h⟩ ↦ ⟨hy, (mem_realsOf_iff.mp hy).1, hxω, h⟩⟩

/-- The lower Turing cone of reals in `M` reducible to `x`. -/
noncomputable def turingIicReals (M : ZFClass.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  M.realsOf.sep fun y ↦ x ⊆ ZFSet.omega ∧
    (ZFSet.zfSetToNatSet y).oracle ≤ᵀ (ZFSet.zfSetToNatSet x).oracle

theorem turingIicReals_def (M : ZFClass.{u}) (x : ZFSet.{u}) :
    M.turingIicReals x = M.realsOf.sep fun y ↦ x ⊆ ZFSet.omega ∧
      (ZFSet.zfSetToNatSet y).oracle ≤ᵀ (ZFSet.zfSetToNatSet x).oracle := by rfl

@[simp, grind =] theorem mem_turingIicReals_iff {M : ZFClass.{u}} {x y : ZFSet.{u}} :
    y ∈ M.turingIicReals x ↔ y ∈ M.realsOf ∧ x ⊆ ZFSet.omega ∧
      (ZFSet.zfSetToNatSet y).oracle ≤ᵀ (ZFSet.zfSetToNatSet x).oracle := by
  simp [turingIicReals, ZFSet.mem_sep]

theorem turingIicReals_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {x : ZFSet.{u}}
    (hx : x ∈ M.realsOf) : M.turingIicReals x ∈ M :=
  sep_realsOf_binary_mem hM
    (fun y x ↦ (ZFSet.zfSetToNatSet y).oracle ≤ᵀ (ZFSet.zfSetToNatSet x).oracle)
    (isClassDefinable_turingReducible hM) hx

/-- Every lower Turing cone `M.turingIicReals x` for `x ∈ M.realsOf` is countable inside `M`. -/
theorem isOmegaCountableIn_turingIicReals {M : ZFClass.{u}} (hM : M.IsZFModel) {x : ZFSet.{u}}
    (hx : x ∈ M.realsOf) : M.IsOmegaCountableIn (M.turingIicReals x) := by
  classical
  obtain ⟨hxω, hxM⟩ := mem_realsOf_iff.mp hx
  let s := M.turingIicReals x; have hsM := turingIicReals_mem hM hx
  let Q : ZFSet.{u} → ZFSet.{u} → Prop := fun y e ↦
    y ⊆ ZFSet.omega ∧ x ⊆ ZFSet.omega ∧ ∃ n : ℕ, e = ZFSet.zfNat.{u} n ∧
      Code.eval (ZFSet.zfSetToNatSet x).oracle (Denumerable.ofNat Code n) =
        (ZFSet.zfSetToNatSet y).oracle
  have hQ : M.IsClassDefinable 2 fun ys ↦ Q (ys 0).1 (ys 1).1 :=
    IsClassDefinable.congr (fun _ ↦ by simp [Q])
      (((isClassDefinable_codeEvalEq hM).relabel ![1, 0, 2]).fix ⟨x, hxM⟩)
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  have hmin := (hQ.comp₂ (v 3 1) (v 3 0)).and ((hQ.comp₂ (v 4 2) (v 4 0)).not.all_mem (v 3 0))
  have hbody := ((v 3 2).eq ((v 3 1).pair hM (v 3 0))).and hmin
  let P : ZFSet.{u} → Prop := fun p ↦ ∃ y : M, y.1 ∈ s ∧ ∃ e : M, e.1 ∈ ZFSet.omega ∧
    p = ZFSet.pair y.1 e.1 ∧ Q y.1 e.1 ∧ ∀ e' : M, e'.1 ∈ e.1 → ¬ Q y.1 e'.1
  have hprod := hM.isRudimentaryClosed.prod_mem hsM hM.isRudimentaryClosed.omega_mem
  have hfM : (s.prod ZFSet.omega).sep P ∈ M :=
    IsClassDefinable.sep_mem hM.isTransitiveClass hM.satisfiesComprehension hprod
      (IsClassDefinable.congr (fun _ ↦ by
        simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
        ((hbody.ex_omega hM).ex_mem (isDefTerm_const ⟨s, hsM⟩)))
  refine isOmegaCountableIn_iff.mpr ⟨(s.prod ZFSet.omega).sep P, hfM,
    ZFSet.isZFInjection_iff.mpr ⟨⟨ZFSet.sep_subset, fun y hy ↦ ?_⟩, ?_⟩⟩
  · have hy_mem := mem_turingIicReals_iff.mp hy; obtain ⟨hyω, hyM⟩ := mem_realsOf_iff.mp hy_mem.1
    obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.mp hy_mem.2.2
    have hex : ∃ n : ℕ, Code.eval (ZFSet.zfSetToNatSet x).oracle (Denumerable.ofNat Code n) =
        (ZFSet.zfSetToNatSet y).oracle :=
      ⟨encode c, by rwa [ofNat_encode]⟩
    let n₀ := Nat.find hex
    refine ⟨ZFSet.zfNat n₀, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨hy, ZFSet.zfNat_mem_omega n₀⟩, ⟨y, hyM⟩, hy, ⟨ZFSet.zfNat n₀, zfNat_mem hM n₀⟩,
      ZFSet.zfNat_mem_omega n₀, rfl, ⟨hyω, hxω, n₀, rfl, Nat.find_spec hex⟩,
      fun e' he' hQe' ↦ ?_⟩, fun e₁ he₁ ↦ ?_⟩
    · obtain ⟨m, hm, hmEq⟩ := ZFSet.mem_zfNat_iff.mp he'; rw [hmEq] at hQe'
      obtain ⟨_, _, k, hk, hev⟩ := hQe'; exact Nat.find_min hex (ZFSet.zfNat_injective hk ▸ hm) hev
    · obtain ⟨_, y', _, e', _, hpair, ⟨_, _, n₁, hn₁, hev₁⟩, hmin1⟩ := ZFSet.mem_sep.mp he₁
      obtain ⟨hyy', hee'⟩ := ZFSet.pair_inj.mp hpair; rw [← hyy'] at hmin1 hev₁
      have hne1 : n₁ = n₀ := by
        refine le_antisymm ?_ (Nat.find_min' hex hev₁); by_contra hgt
        exact hmin1 ⟨ZFSet.zfNat n₀, zfNat_mem hM n₀⟩
          (hn₁ ▸ ZFSet.zfNat_mem_zfNat_iff.mpr (Nat.lt_of_not_le hgt))
          ⟨hyω, hxω, n₀, rfl, Nat.find_spec hex⟩
      rw [hee', hn₁, hne1]
  · intro y₁ _ y₂ _ e h₁ h₂
    obtain ⟨_, a₁, -, e₁, -, hp₁, ⟨hy₁ω, _, n₁, hn₁, hev₁⟩, -⟩ := ZFSet.mem_sep.mp h₁
    obtain ⟨_, a₂, -, e₂, -, hp₂, ⟨hy₂ω, _, n₂, hn₂, hev₂⟩, -⟩ := ZFSet.mem_sep.mp h₂
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp₁; obtain ⟨rfl, heeq⟩ := ZFSet.pair_inj.mp hp₂
    obtain rfl : n₁ = n₂ := ZFSet.zfNat_injective (hn₁.symm.trans (heeq.trans hn₂))
    have hset := Set.oracle_injective (hev₁.symm.trans hev₂)
    rw [← ZFSet.natSetToZFSet_zfSetToNatSet hy₁ω, ← ZFSet.natSetToZFSet_zfSetToNatSet hy₂ω, hset]

/-- The internal Turing degree of `x` in `M`. -/
noncomputable def turingDegreeOfIn (M : ZFClass.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  M.realsOf.sep fun y ↦ x ⊆ ZFSet.omega ∧
    (ZFSet.zfSetToNatSet y).oracle ≡ᵀ (ZFSet.zfSetToNatSet x).oracle

theorem turingDegreeOfIn_def (M : ZFClass.{u}) (x : ZFSet.{u}) :
    M.turingDegreeOfIn x = M.realsOf.sep fun y ↦ x ⊆ ZFSet.omega ∧
      (ZFSet.zfSetToNatSet y).oracle ≡ᵀ (ZFSet.zfSetToNatSet x).oracle := by rfl

@[simp, grind =] theorem mem_turingDegreeOfIn_iff {M : ZFClass.{u}} {x y : ZFSet.{u}} :
    y ∈ M.turingDegreeOfIn x ↔ y ∈ M.realsOf ∧ x ⊆ ZFSet.omega ∧
      (ZFSet.zfSetToNatSet y).oracle ≡ᵀ (ZFSet.zfSetToNatSet x).oracle := by
  simp [turingDegreeOfIn, ZFSet.mem_sep]

theorem self_mem_turingDegreeOfIn {M : ZFClass.{u}} {x : ZFSet.{u}} (hx : x ∈ M.realsOf) :
    x ∈ M.turingDegreeOfIn x :=
  mem_turingDegreeOfIn_iff.mpr ⟨hx, (mem_realsOf_iff.mp hx).1, TuringEquivalent.refl _⟩

theorem turingDegreeOfIn_nonempty {M : ZFClass.{u}} {x : ZFSet.{u}} (hx : x ∈ M.realsOf) :
    (M.turingDegreeOfIn x).Nonempty := ⟨x, self_mem_turingDegreeOfIn hx⟩

theorem turingDegreeOfIn_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {x : ZFSet.{u}}
    (hx : x ∈ M.realsOf) : M.turingDegreeOfIn x ∈ M :=
  sep_realsOf_binary_mem hM
    (fun y x ↦ (ZFSet.zfSetToNatSet y).oracle ≡ᵀ (ZFSet.zfSetToNatSet x).oracle)
    (isClassDefinable_turingEquivalent hM) hx

theorem turingDegreeOfIn_eq_iff {M : ZFClass.{u}} {x₁ x₂ : ZFSet.{u}}
    (hx₁ : x₁ ∈ M.realsOf) (hx₂ : x₂ ∈ M.realsOf) :
    M.turingDegreeOfIn x₁ = M.turingDegreeOfIn x₂ ↔
      (ZFSet.zfSetToNatSet x₁).oracle ≡ᵀ (ZFSet.zfSetToNatSet x₂).oracle := by
  refine ⟨fun hEq ↦ (mem_turingDegreeOfIn_iff.mp (hEq ▸ self_mem_turingDegreeOfIn hx₁)).2.2,
    fun heq ↦ ?_⟩
  ext y; simp only [mem_turingDegreeOfIn_iff]
  exact ⟨fun ⟨hy, _, h⟩ ↦ ⟨hy, (mem_realsOf_iff.mp hx₂).1, ⟨h.1.trans heq.1, heq.2.trans h.2⟩⟩,
    fun ⟨hy, _, h⟩ ↦ ⟨hy, (mem_realsOf_iff.mp hx₁).1, ⟨h.1.trans heq.2, heq.1.trans h.2⟩⟩⟩

theorem turingDegreeOfIn_natSetToZFSet_eq_iff {M : ZFClass.{u}} {A B : Set ℕ}
    (hA : ZFSet.natSetToZFSet.{u} A ∈ M) (hB : ZFSet.natSetToZFSet.{u} B ∈ M) :
    M.turingDegreeOfIn (ZFSet.natSetToZFSet.{u} A) =
        M.turingDegreeOfIn (ZFSet.natSetToZFSet.{u} B) ↔ A.oracle ≡ᵀ B.oracle := by
  rw [turingDegreeOfIn_eq_iff (natSetToZFSet_mem_realsOf_iff.mpr hA)
    (natSetToZFSet_mem_realsOf_iff.mpr hB), ZFSet.zfSetToNatSet_natSetToZFSet,
    ZFSet.zfSetToNatSet_natSetToZFSet]

theorem turingDegreeOfIn_subset_turingIicReals (M : ZFClass.{u}) (x : ZFSet.{u}) :
    M.turingDegreeOfIn x ⊆ M.turingIicReals x := fun _ hy ↦ by
  obtain ⟨hyR, hxω, heq⟩ := mem_turingDegreeOfIn_iff.mp hy
  exact mem_turingIicReals_iff.mpr ⟨hyR, hxω, heq.1⟩

theorem isOmegaCountableIn_turingDegreeOfIn {M : ZFClass.{u}} (hM : M.IsZFModel) {x : ZFSet.{u}}
    (hx : x ∈ M.realsOf) : M.IsOmegaCountableIn (M.turingDegreeOfIn x) :=
  (isOmegaCountableIn_turingIicReals hM hx).mono hM.isRudimentaryClosed
    (turingDegreeOfIn_subset_turingIicReals M x) (turingDegreeOfIn_mem hM hx)

theorem isClassDefinable_turingDegreeOfIn {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 2 fun xs ↦
      (xs 0).1 ∈ M.realsOf ∧ (xs 1).1 = M.turingDegreeOfIn (xs 0).1 := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let hR2 := isDefTerm_const (M := M) (n := 2) ⟨M.realsOf, realsOf_mem hM⟩
  have hall := (((v 3 0).mem (v 3 2)).iff
    ((isClassDefinable_turingEquivalent hM).comp₂ (v 3 0) (v 3 1))).all_mem hR2
  refine IsClassDefinable.congr (fun xs ↦ ?_)
    (((v 2 0).mem hR2).and <| ((v 2 1).sub hM hR2).and hall)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun hx0 ↦ ?_; have hx0ω := (mem_realsOf_iff.mp hx0).1
  constructor
  · intro hEq; refine ⟨hEq ▸ ZFSet.sep_subset, fun y hyR ↦ ?_⟩; rw [hEq, mem_turingDegreeOfIn_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ ⟨(mem_realsOf_iff.mp hyR).1, hx0ω, h⟩, fun ⟨_, _, h⟩ ↦ ⟨hyR, hx0ω, h⟩⟩
  · rintro ⟨hd_sub, hiff⟩; ext y; rw [mem_turingDegreeOfIn_iff]; constructor
    · intro hy; have hyM := hM.isTransitiveClass.mem_of_mem (realsOf_mem hM) (hd_sub hy)
      exact ⟨hd_sub hy, hx0ω, ((hiff ⟨y, hyM⟩ (hd_sub hy)).mp hy).2.2⟩
    · rintro ⟨hyR, _, heq⟩; have hyM := hM.isTransitiveClass.mem_of_mem (realsOf_mem hM) hyR
      exact (hiff ⟨y, hyM⟩ hyR).mpr ⟨(mem_realsOf_iff.mp hyR).1, hx0ω, heq⟩

/-- The set of all internal Turing degrees of reals in `M`. -/
noncomputable def turingDegreesOf (M : ZFClass.{u}) : ZFSet.{u} :=
  (M.realsOf.powerset.sep (· ∈ M)).sep fun d ↦ ∃ x ∈ M.realsOf, d = M.turingDegreeOfIn x

theorem turingDegreesOf_def (M : ZFClass.{u}) :
    M.turingDegreesOf =
      (M.realsOf.powerset.sep (· ∈ M)).sep fun d ↦ ∃ x ∈ M.realsOf, d = M.turingDegreeOfIn x := by
  rfl

theorem mem_turingDegreesOf_iff {M : ZFClass.{u}} (hM : M.IsZFModel) {d : ZFSet.{u}} :
    d ∈ M.turingDegreesOf ↔ ∃ x ∈ M.realsOf, d = M.turingDegreeOfIn x := by
  simp only [turingDegreesOf, ZFSet.mem_sep, ZFSet.mem_powerset]
  exact ⟨fun ⟨_, h⟩ ↦ h,
    fun ⟨x, hx, hEq⟩ ↦ ⟨⟨hEq ▸ ZFSet.sep_subset, hEq ▸ turingDegreeOfIn_mem hM hx⟩, x, hx, hEq⟩⟩

theorem turingDegreeOfIn_mem_turingDegreesOf {M : ZFClass.{u}} (hM : M.IsZFModel) {x : ZFSet.{u}}
    (hx : x ∈ M.realsOf) : M.turingDegreeOfIn x ∈ M.turingDegreesOf :=
  (mem_turingDegreesOf_iff hM).mpr ⟨x, hx, rfl⟩

theorem turingDegreesOf_mem {M : ZFClass.{u}} (hM : M.IsZFModel) : M.turingDegreesOf ∈ M := by
  let P : ZFSet.{u} → Prop := fun d ↦ ∃ x ∈ M.realsOf, d = M.turingDegreeOfIn x
  refine IsClassDefinable.sep_mem (P := P) hM.isTransitiveClass hM.satisfiesComprehension
    (hM.satisfiesPowerset.powerset_sep_mem (realsOf_mem hM))
    (IsClassDefinable.congr (fun xs ↦ ?_)
      ((isClassDefinable_turingDegreeOfIn hM).ex_mem (isDefTerm_const ⟨M.realsOf, realsOf_mem hM⟩)))
  simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one]; constructor
  · rintro ⟨x, hx, hEq⟩
    exact ⟨⟨x, hM.isTransitiveClass.mem_of_mem (realsOf_mem hM) hx⟩, hx, hx, hEq⟩
  · rintro ⟨x, hx, _, hEq⟩; exact ⟨x.1, hx, hEq⟩

theorem turingDegreesOf_nonempty {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.turingDegreesOf.Nonempty :=
  ⟨M.turingDegreeOfIn ∅, turingDegreeOfIn_mem_turingDegreesOf hM
    (empty_mem_realsOf hM.isRudimentaryClosed)⟩

private lemma mem_turingDegreesOf_elim {M : ZFClass.{u}} {d : ZFSet.{u}}
    (hd : d ∈ M.turingDegreesOf) : ∃ x ∈ M.realsOf, d = M.turingDegreeOfIn x := by
  simp only [turingDegreesOf, ZFSet.mem_sep] at hd; exact hd.2

/-- Internal Turing reducibility on `M.turingDegreesOf`. -/
def turingDegreeLe (M : ZFClass.{u}) (d₁ d₂ : ZFSet.{u}) : Prop :=
  d₁ ∈ M.turingDegreesOf ∧ d₂ ∈ M.turingDegreesOf ∧
    ∃ x₁ ∈ d₁, ∃ x₂ ∈ d₂, (ZFSet.zfSetToNatSet x₁).oracle ≤ᵀ (ZFSet.zfSetToNatSet x₂).oracle

theorem turingDegreeLe_def (M : ZFClass.{u}) (d₁ d₂ : ZFSet.{u}) :
    M.turingDegreeLe d₁ d₂ = (d₁ ∈ M.turingDegreesOf ∧ d₂ ∈ M.turingDegreesOf ∧
      ∃ x₁ ∈ d₁, ∃ x₂ ∈ d₂,
        (ZFSet.zfSetToNatSet x₁).oracle ≤ᵀ (ZFSet.zfSetToNatSet x₂).oracle) := by rfl

theorem turingDegreeLe_iff {M : ZFClass.{u}} {d₁ d₂ : ZFSet.{u}} :
    M.turingDegreeLe d₁ d₂ ↔ d₁ ∈ M.turingDegreesOf ∧ d₂ ∈ M.turingDegreesOf ∧
      ∃ x₁ ∈ d₁, ∃ x₂ ∈ d₂,
        (ZFSet.zfSetToNatSet x₁).oracle ≤ᵀ (ZFSet.zfSetToNatSet x₂).oracle := by rfl

theorem turingDegreeLe_refl {M : ZFClass.{u}} {d : ZFSet.{u}} (hd : d ∈ M.turingDegreesOf) :
    M.turingDegreeLe d d := by
  obtain ⟨x, hx, rfl⟩ := mem_turingDegreesOf_elim hd
  exact ⟨hd, hd, x, self_mem_turingDegreeOfIn hx, x, self_mem_turingDegreeOfIn hx,
    TuringReducible.refl _⟩

theorem turingDegreeLe_trans {M : ZFClass.{u}} {d₁ d₂ d₃ : ZFSet.{u}}
    (h₁₂ : M.turingDegreeLe d₁ d₂) (h₂₃ : M.turingDegreeLe d₂ d₃) : M.turingDegreeLe d₁ d₃ := by
  obtain ⟨hd₁, hd₂, x₁, hx₁, x₂, hx₂, hle₁₂⟩ := h₁₂
  obtain ⟨_, hd₃, x₂', hx₂', x₃, hx₃, hle₂₃⟩ := h₂₃
  obtain ⟨_, _, rfl⟩ := mem_turingDegreesOf_elim hd₂
  exact ⟨hd₁, hd₃, x₁, hx₁, x₃, hx₃, hle₁₂.trans
    (((mem_turingDegreeOfIn_iff.mp hx₂).2.2.1.trans
      (mem_turingDegreeOfIn_iff.mp hx₂').2.2.2).trans hle₂₃)⟩

theorem turingDegreeLe_antisymm {M : ZFClass.{u}} {d₁ d₂ : ZFSet.{u}}
    (h₁₂ : M.turingDegreeLe d₁ d₂) (h₂₁ : M.turingDegreeLe d₂ d₁) : d₁ = d₂ := by
  obtain ⟨hd₁, hd₂, x₁, hx₁, x₂, hx₂, hle₁₂⟩ := h₁₂
  obtain ⟨_, _, x₂', hx₂', x₁', hx₁', hle₂₁⟩ := h₂₁
  obtain ⟨a, ha, rfl⟩ := mem_turingDegreesOf_elim hd₁
  obtain ⟨b, hb, rfl⟩ := mem_turingDegreesOf_elim hd₂
  exact (turingDegreeOfIn_eq_iff ha hb).mpr
    ⟨(mem_turingDegreeOfIn_iff.mp hx₁).2.2.2.trans
      (hle₁₂.trans (mem_turingDegreeOfIn_iff.mp hx₂).2.2.1),
     (mem_turingDegreeOfIn_iff.mp hx₂').2.2.2.trans
      (hle₂₁.trans (mem_turingDegreeOfIn_iff.mp hx₁').2.2.1)⟩

theorem turingDegreeLe_turingDegreeOfIn_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {x₁ x₂ : ZFSet.{u}} (hx₁ : x₁ ∈ M.realsOf) (hx₂ : x₂ ∈ M.realsOf) :
    M.turingDegreeLe (M.turingDegreeOfIn x₁) (M.turingDegreeOfIn x₂) ↔
      (ZFSet.zfSetToNatSet x₁).oracle ≤ᵀ (ZFSet.zfSetToNatSet x₂).oracle :=
  ⟨fun ⟨_, _, _, hy₁, _, hy₂, hle⟩ ↦ ((mem_turingDegreeOfIn_iff.mp hy₁).2.2.2).trans
      (hle.trans (mem_turingDegreeOfIn_iff.mp hy₂).2.2.1),
   fun hle ↦ ⟨turingDegreeOfIn_mem_turingDegreesOf hM hx₁,
      turingDegreeOfIn_mem_turingDegreesOf hM hx₂,
      x₁, self_mem_turingDegreeOfIn hx₁, x₂, self_mem_turingDegreeOfIn hx₂, hle⟩⟩

theorem isClassDefinable_turingDegreeLe {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 2 fun xs ↦ M.turingDegreeLe (xs 0).1 (xs 1).1 := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let hD2 := isDefTerm_const (M := M) (n := 2) ⟨M.turingDegreesOf, turingDegreesOf_mem hM⟩
  have hred := (((isClassDefinable_turingReducible hM).comp₂ (v 4 1) (v 4 0)).ex_mem (v 3 2)).ex_mem
    (v 2 0)
  refine IsClassDefinable.congr (fun xs ↦ ?_) (((v 2 0).mem hD2).and <| ((v 2 1).mem hD2).and hred)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    turingDegreeLe_iff, and_congr_right_iff]
  intro hd₁ hd₂
  obtain ⟨_, _, ha_eq⟩ := mem_turingDegreesOf_elim hd₁
  obtain ⟨_, _, hb_eq⟩ := mem_turingDegreesOf_elim hd₂
  constructor
  · rintro ⟨x₁, hx₁, x₂, hx₂, hle⟩
    have hx₁R := (mem_turingDegreeOfIn_iff.mp (ha_eq ▸ hx₁)).1
    have hx₂R := (mem_turingDegreeOfIn_iff.mp (hb_eq ▸ hx₂)).1
    exact ⟨⟨x₁, (mem_realsOf_iff.mp hx₁R).2⟩, hx₁, ⟨x₂, (mem_realsOf_iff.mp hx₂R).2⟩, hx₂,
      (mem_realsOf_iff.mp hx₁R).1, (mem_realsOf_iff.mp hx₂R).1, hle⟩
  · rintro ⟨x₁, hx₁, x₂, hx₂, _, _, hle⟩; exact ⟨x₁.1, hx₁, x₂.1, hx₂, hle⟩

/-- Strict internal Turing reducibility on `M.turingDegreesOf`. -/
def turingDegreeLt (M : ZFClass.{u}) (d₁ d₂ : ZFSet.{u}) : Prop :=
  M.turingDegreeLe d₁ d₂ ∧ ¬ M.turingDegreeLe d₂ d₁

theorem turingDegreeLt_def (M : ZFClass.{u}) (d₁ d₂ : ZFSet.{u}) :
    M.turingDegreeLt d₁ d₂ = (M.turingDegreeLe d₁ d₂ ∧ ¬ M.turingDegreeLe d₂ d₁) := by rfl

theorem turingDegreeLt_iff {M : ZFClass.{u}} {d₁ d₂ : ZFSet.{u}} :
    M.turingDegreeLt d₁ d₂ ↔ M.turingDegreeLe d₁ d₂ ∧ ¬ M.turingDegreeLe d₂ d₁ := by rfl

theorem turingDegreeLt_irrefl {M : ZFClass.{u}} (d : ZFSet.{u}) : ¬ M.turingDegreeLt d d :=
  fun h ↦ h.2 h.1

theorem turingDegreeLt_trans {M : ZFClass.{u}} {d₁ d₂ d₃ : ZFSet.{u}}
    (h₁₂ : M.turingDegreeLt d₁ d₂) (h₂₃ : M.turingDegreeLt d₂ d₃) : M.turingDegreeLt d₁ d₃ :=
  ⟨turingDegreeLe_trans h₁₂.1 h₂₃.1, fun h₃₁ ↦ h₁₂.2 (turingDegreeLe_trans h₂₃.1 h₃₁)⟩

theorem turingDegreeLt_asymm {M : ZFClass.{u}} {d₁ d₂ : ZFSet.{u}}
    (h : M.turingDegreeLt d₁ d₂) : ¬ M.turingDegreeLt d₂ d₁ := fun h' ↦ h.2 h'.1

theorem turingDegreeLe_of_lt {M : ZFClass.{u}} {d₁ d₂ : ZFSet.{u}}
    (h : M.turingDegreeLt d₁ d₂) : M.turingDegreeLe d₁ d₂ := h.1

theorem turingDegreeLt_iff_le_and_ne {M : ZFClass.{u}} {d₁ d₂ : ZFSet.{u}} :
    M.turingDegreeLt d₁ d₂ ↔ M.turingDegreeLe d₁ d₂ ∧ d₁ ≠ d₂ :=
  ⟨fun h ↦ ⟨h.1, fun hEq ↦ h.2 (hEq ▸ h.1)⟩,
    fun ⟨hle, hne⟩ ↦ ⟨hle, fun hge ↦ hne (turingDegreeLe_antisymm hle hge)⟩⟩

theorem turingDegreeLt_turingDegreeOfIn_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {x₁ x₂ : ZFSet.{u}} (hx₁ : x₁ ∈ M.realsOf) (hx₂ : x₂ ∈ M.realsOf) :
    M.turingDegreeLt (M.turingDegreeOfIn x₁) (M.turingDegreeOfIn x₂) ↔
      (ZFSet.zfSetToNatSet x₁).oracle ≤ᵀ (ZFSet.zfSetToNatSet x₂).oracle ∧
        ¬ (ZFSet.zfSetToNatSet x₂).oracle ≤ᵀ (ZFSet.zfSetToNatSet x₁).oracle := by
  rw [turingDegreeLt_iff, turingDegreeLe_turingDegreeOfIn_iff hM hx₁ hx₂,
    turingDegreeLe_turingDegreeOfIn_iff hM hx₂ hx₁]

theorem isClassDefinable_turingDegreeLt {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 2 fun xs ↦ M.turingDegreeLt (xs 0).1 (xs 1).1 :=
  (isClassDefinable_turingDegreeLe hM).and
    ((isClassDefinable_turingDegreeLe hM).relabel ![1, 0]).not

/-- The upper Turing cone above `d` in `M.turingDegreesOf`. -/
noncomputable def turingUpperCone (M : ZFClass.{u}) (d : ZFSet.{u}) : ZFSet.{u} :=
  M.turingDegreesOf.sep fun e ↦ M.turingDegreeLe d e

theorem turingUpperCone_def (M : ZFClass.{u}) (d : ZFSet.{u}) :
    M.turingUpperCone d = M.turingDegreesOf.sep fun e ↦ M.turingDegreeLe d e := by rfl

@[simp, grind =] theorem mem_turingUpperCone_iff {M : ZFClass.{u}} {d e : ZFSet.{u}} :
    e ∈ M.turingUpperCone d ↔ M.turingDegreeLe d e := by
  simp only [turingUpperCone, ZFSet.mem_sep]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩

theorem turingUpperCone_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {d : ZFSet.{u}}
    (hd : d ∈ M.turingDegreesOf) : M.turingUpperCone d ∈ M :=
  IsClassDefinable.sep_mem hM.isTransitiveClass hM.satisfiesComprehension (turingDegreesOf_mem hM)
    ((isClassDefinable_turingDegreeLe hM).fix
      ⟨d, hM.isTransitiveClass.mem_of_mem (turingDegreesOf_mem hM) hd⟩)

theorem self_mem_turingUpperCone {M : ZFClass.{u}} {d : ZFSet.{u}} (hd : d ∈ M.turingDegreesOf) :
    d ∈ M.turingUpperCone d := mem_turingUpperCone_iff.mpr (turingDegreeLe_refl hd)

theorem turingUpperCone_subset_of_turingDegreeLe {M : ZFClass.{u}} {d₁ d₂ : ZFSet.{u}}
    (h : M.turingDegreeLe d₁ d₂) : M.turingUpperCone d₂ ⊆ M.turingUpperCone d₁ :=
  fun _ he ↦ mem_turingUpperCone_iff.mpr (turingDegreeLe_trans h (mem_turingUpperCone_iff.mp he))


/-! ### 5. Internal Joins, Turing Jump, $\omega$-Jump, and Jump Functions -/

private lemma turingJoin_mem_realsOf {M : ZFClass.{u}} (hM : M.IsZFModel) {a b : ZFSet.{u}}
    (ha : a ∈ M.realsOf) (hb : b ∈ M.realsOf) :
    ZFSet.natSetToZFSet.{u} ((ZFSet.zfSetToNatSet a).turingJoin (ZFSet.zfSetToNatSet b)) ∈
      M.realsOf :=
  natSetToZFSet_mem_realsOf_iff.mpr
    (natSetToZFSet_turingJoin_mem hM (natSetToZFSet_zfSetToNatSet_mem ha)
      (natSetToZFSet_zfSetToNatSet_mem hb))

/-- The internal join (supremum) of two internal Turing degrees in `M.turingDegreesOf`. -/
noncomputable def turingDegreeSup (M : ZFClass.{u}) (d₁ d₂ : ZFSet.{u}) : ZFSet.{u} :=
  M.realsOf.sep fun z ↦ ∃ x₁ ∈ d₁, ∃ x₂ ∈ d₂, x₁ ∈ M.realsOf ∧ x₂ ∈ M.realsOf ∧
    (ZFSet.zfSetToNatSet z).oracle ≡ᵀ
      ((ZFSet.zfSetToNatSet x₁).turingJoin (ZFSet.zfSetToNatSet x₂)).oracle

theorem turingDegreeSup_def (M : ZFClass.{u}) (d₁ d₂ : ZFSet.{u}) :
    M.turingDegreeSup d₁ d₂ = M.realsOf.sep fun z ↦ ∃ x₁ ∈ d₁, ∃ x₂ ∈ d₂,
      x₁ ∈ M.realsOf ∧ x₂ ∈ M.realsOf ∧ (ZFSet.zfSetToNatSet z).oracle ≡ᵀ
        ((ZFSet.zfSetToNatSet x₁).turingJoin (ZFSet.zfSetToNatSet x₂)).oracle := by rfl

theorem turingDegreeSup_turingDegreeOfIn (M : ZFClass.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ M.realsOf) (hb : b ∈ M.realsOf) :
    M.turingDegreeSup (M.turingDegreeOfIn a) (M.turingDegreeOfIn b) =
      M.turingDegreeOfIn (ZFSet.natSetToZFSet.{u}
        ((ZFSet.zfSetToNatSet a).turingJoin (ZFSet.zfSetToNatSet b))) := by
  ext z; simp only [turingDegreeSup, ZFSet.mem_sep, mem_turingDegreeOfIn_iff,
    ZFSet.natSetToZFSet_subset_omega, ZFSet.zfSetToNatSet_natSetToZFSet, true_and]
  constructor
  · rintro ⟨hz, _, hx₁, _, hx₂, _, _, heq⟩
    have hj := turingEquivalent_turingJoin hx₁.2.2 hx₂.2.2
    exact ⟨hz, ⟨heq.1.trans hj.1, hj.2.trans heq.2⟩⟩
  · rintro ⟨hz, heq⟩
    exact ⟨hz, a, ⟨ha, (mem_realsOf_iff.mp ha).1, TuringEquivalent.refl _⟩,
      b, ⟨hb, (mem_realsOf_iff.mp hb).1, TuringEquivalent.refl _⟩, ha, hb, heq⟩

theorem turingDegreeSup_mem_turingDegreesOf {M : ZFClass.{u}} (hM : M.IsZFModel)
    {d₁ d₂ : ZFSet.{u}} (hd₁ : d₁ ∈ M.turingDegreesOf) (hd₂ : d₂ ∈ M.turingDegreesOf) :
    M.turingDegreeSup d₁ d₂ ∈ M.turingDegreesOf := by
  obtain ⟨a, ha, rfl⟩ := mem_turingDegreesOf_elim hd₁
  obtain ⟨b, hb, rfl⟩ := mem_turingDegreesOf_elim hd₂
  rw [turingDegreeSup_turingDegreeOfIn M ha hb]
  exact turingDegreeOfIn_mem_turingDegreesOf hM (turingJoin_mem_realsOf hM ha hb)

theorem turingDegreeSup_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {d₁ d₂ : ZFSet.{u}}
    (hd₁ : d₁ ∈ M.turingDegreesOf) (hd₂ : d₂ ∈ M.turingDegreesOf) :
    M.turingDegreeSup d₁ d₂ ∈ M :=
  hM.isTransitiveClass.mem_of_mem (turingDegreesOf_mem hM)
    (turingDegreeSup_mem_turingDegreesOf hM hd₁ hd₂)

theorem le_turingDegreeSup_left {M : ZFClass.{u}} (hM : M.IsZFModel) {d₁ d₂ : ZFSet.{u}}
    (hd₁ : d₁ ∈ M.turingDegreesOf) (hd₂ : d₂ ∈ M.turingDegreesOf) :
    M.turingDegreeLe d₁ (M.turingDegreeSup d₁ d₂) := by
  obtain ⟨a, ha, rfl⟩ := mem_turingDegreesOf_elim hd₁
  obtain ⟨b, hb, rfl⟩ := mem_turingDegreesOf_elim hd₂
  rw [turingDegreeSup_turingDegreeOfIn M ha hb,
    turingDegreeLe_turingDegreeOfIn_iff hM ha (turingJoin_mem_realsOf hM ha hb),
    ZFSet.zfSetToNatSet_natSetToZFSet]
  exact Set.oracle_turingReducible_turingJoin_left _ _

theorem le_turingDegreeSup_right {M : ZFClass.{u}} (hM : M.IsZFModel) {d₁ d₂ : ZFSet.{u}}
    (hd₁ : d₁ ∈ M.turingDegreesOf) (hd₂ : d₂ ∈ M.turingDegreesOf) :
    M.turingDegreeLe d₂ (M.turingDegreeSup d₁ d₂) := by
  obtain ⟨a, ha, rfl⟩ := mem_turingDegreesOf_elim hd₁
  obtain ⟨b, hb, rfl⟩ := mem_turingDegreesOf_elim hd₂
  rw [turingDegreeSup_turingDegreeOfIn M ha hb,
    turingDegreeLe_turingDegreeOfIn_iff hM hb (turingJoin_mem_realsOf hM ha hb),
    ZFSet.zfSetToNatSet_natSetToZFSet]
  exact Set.oracle_turingReducible_turingJoin_right _ _

theorem turingDegreeSup_le {M : ZFClass.{u}} (hM : M.IsZFModel) {d₁ d₂ u : ZFSet.{u}}
    (hd₁ : d₁ ∈ M.turingDegreesOf) (hd₂ : d₂ ∈ M.turingDegreesOf)
    (h₁ : M.turingDegreeLe d₁ u) (h₂ : M.turingDegreeLe d₂ u) :
    M.turingDegreeLe (M.turingDegreeSup d₁ d₂) u := by
  obtain ⟨a, ha, rfl⟩ := mem_turingDegreesOf_elim hd₁
  obtain ⟨b, hb, rfl⟩ := mem_turingDegreesOf_elim hd₂
  obtain ⟨c, hc, rfl⟩ := mem_turingDegreesOf_elim h₁.2.1
  rw [turingDegreeSup_turingDegreeOfIn M ha hb,
    turingDegreeLe_turingDegreeOfIn_iff hM (turingJoin_mem_realsOf hM ha hb) hc,
    ZFSet.zfSetToNatSet_natSetToZFSet]
  rw [turingDegreeLe_turingDegreeOfIn_iff hM ha hc] at h₁
  rw [turingDegreeLe_turingDegreeOfIn_iff hM hb hc] at h₂
  exact Set.oracle_turingJoin_turingReducible_iff.mpr ⟨h₁, h₂⟩

theorem turingUpperCone_inter_nonempty {M : ZFClass.{u}} (hM : M.IsZFModel)
    {d₁ d₂ : ZFSet.{u}} (hd₁ : d₁ ∈ M.turingDegreesOf) (hd₂ : d₂ ∈ M.turingDegreesOf) :
    (M.turingUpperCone d₁ ∩ M.turingUpperCone d₂).Nonempty :=
  ⟨M.turingDegreeSup d₁ d₂, ZFSet.mem_inter.mpr
    ⟨mem_turingUpperCone_iff.mpr (le_turingDegreeSup_left hM hd₁ hd₂),
      mem_turingUpperCone_iff.mpr (le_turingDegreeSup_right hM hd₁ hd₂)⟩⟩

theorem isClassDefinable_turingDegreeSup {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 3 fun xs ↦
      (xs 0).1 ∈ M.turingDegreesOf ∧ (xs 1).1 ∈ M.turingDegreesOf ∧
        (xs 2).1 = M.turingDegreeSup (xs 0).1 (xs 1).1 := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let hD3 := isDefTerm_const (M := M) (n := 3) ⟨M.turingDegreesOf, turingDegreesOf_mem hM⟩
  have hle := isClassDefinable_turingDegreeLe hM
  have hmin := (((hle.comp₂ (v 4 1) (v 4 0)).imp
    ((hle.comp₂ (v 4 2) (v 4 0)).imp (hle.comp₂ (v 4 3) (v 4 0)))).all_mem hD3)
  have hraw := ((v 3 0).mem hD3).and <| ((v 3 1).mem hD3).and <| ((v 3 2).mem hD3).and <|
    (hle.comp₂ (v 3 0) (v 3 2)).and <| (hle.comp₂ (v 3 1) (v 3 2)).and hmin
  refine IsClassDefinable.congr (fun xs ↦ ?_) hraw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun hd₁ ↦ and_congr_right fun hd₂ ↦
    ⟨fun hEq ↦ ?_, fun ⟨_, h₁, h₂, hmin_e⟩ ↦ ?_⟩
  · rw [hEq]; exact ⟨turingDegreeSup_mem_turingDegreesOf hM hd₁ hd₂,
      le_turingDegreeSup_left hM hd₁ hd₂, le_turingDegreeSup_right hM hd₁ hd₂,
      fun _ _ h₁ h₂ ↦ turingDegreeSup_le hM hd₁ hd₂ h₁ h₂⟩
  · have hs := turingDegreeSup_mem_turingDegreesOf hM hd₁ hd₂
    exact turingDegreeLe_antisymm
      (hmin_e ⟨_, hM.isTransitiveClass.mem_of_mem (turingDegreesOf_mem hM) hs⟩ hs
        (le_turingDegreeSup_left hM hd₁ hd₂) (le_turingDegreeSup_right hM hd₁ hd₂))
      (turingDegreeSup_le hM hd₁ hd₂ h₁ h₂)

private lemma degreeMap_turingDegreeOfIn {M : ZFClass.{u}} {F : Set ℕ → Set ℕ}
    (hF_cong : ∀ {A B : Set ℕ}, A.oracle ≡ᵀ B.oracle → (F A).oracle ≡ᵀ (F B).oracle)
    {a : ZFSet.{u}} (ha : a ∈ M.realsOf) :
    M.realsOf.sep (fun z ↦ ∃ x ∈ M.turingDegreeOfIn a, x ∈ M.realsOf ∧
      (ZFSet.zfSetToNatSet z).oracle ≡ᵀ (F (ZFSet.zfSetToNatSet x)).oracle) =
      M.turingDegreeOfIn (ZFSet.natSetToZFSet.{u} (F (ZFSet.zfSetToNatSet a))) := by
  ext z; simp only [ZFSet.mem_sep, mem_turingDegreeOfIn_iff,
    ZFSet.natSetToZFSet_subset_omega, ZFSet.zfSetToNatSet_natSetToZFSet, true_and]
  exact ⟨fun ⟨hz, _, hx, _, heq⟩ ↦ let hfa := hF_cong hx.2.2
      ⟨hz, ⟨heq.1.trans hfa.1, hfa.2.trans heq.2⟩⟩,
    fun ⟨hz, heq⟩ ↦ ⟨hz, a, ⟨ha, (mem_realsOf_iff.mp ha).1, TuringEquivalent.refl _⟩, ha, heq⟩⟩

private lemma degreeMap_mem_turingDegreesOf {M : ZFClass.{u}} (hM : M.IsZFModel)
    {F : Set ℕ → Set ℕ} {G : ZFSet.{u} → ZFSet.{u}}
    (hG : ∀ {x}, x ∈ M.realsOf → G (M.turingDegreeOfIn x) =
      M.turingDegreeOfIn (ZFSet.natSetToZFSet.{u} (F (ZFSet.zfSetToNatSet x))))
    (hF_mem : ∀ {A : Set ℕ}, ZFSet.natSetToZFSet.{u} A ∈ M → ZFSet.natSetToZFSet.{u} (F A) ∈ M)
    {d : ZFSet.{u}} (hd : d ∈ M.turingDegreesOf) : G d ∈ M.turingDegreesOf := by
  obtain ⟨x, hx, rfl⟩ := mem_turingDegreesOf_elim hd; rw [hG hx]
  exact turingDegreeOfIn_mem_turingDegreesOf hM
    (natSetToZFSet_mem_realsOf_iff.mpr (hF_mem (natSetToZFSet_zfSetToNatSet_mem hx)))

private lemma isClassDefinable_degreeMap {M : ZFClass.{u}} (hM : M.IsZFModel) {F : Set ℕ → Set ℕ}
    (hF_cong : ∀ {A B : Set ℕ}, A.oracle ≡ᵀ B.oracle → (F A).oracle ≡ᵀ (F B).oracle)
    (hF_mem : ∀ {A : Set ℕ}, ZFSet.natSetToZFSet.{u} A ∈ M → ZFSet.natSetToZFSet.{u} (F A) ∈ M)
    (hF_def : M.IsClassDefinable 2 fun xs ↦
      (xs 0).1 ⊆ ZFSet.omega ∧
        (xs 1).1 = ZFSet.natSetToZFSet.{u} (F (ZFSet.zfSetToNatSet (xs 0).1))) :
    M.IsClassDefinable 2 fun xs ↦
      (xs 0).1 ∈ M.turingDegreesOf ∧
        (xs 1).1 = M.realsOf.sep fun z ↦ ∃ x ∈ (xs 0).1, x ∈ M.realsOf ∧
          (ZFSet.zfSetToNatSet z).oracle ≡ᵀ (F (ZFSet.zfSetToNatSet x)).oracle := by
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let hD2 := isDefTerm_const (M := M) (n := 2) ⟨M.turingDegreesOf, turingDegreesOf_mem hM⟩
  let hR3 := isDefTerm_const (M := M) (n := 3) ⟨M.realsOf, realsOf_mem hM⟩
  have hinner := ((hF_def.comp₂ (v 4 1) (v 4 0)).and
    ((isClassDefinable_turingDegreeOfIn hM).comp₂ (v 4 0) (v 4 3))).ex_mem hR3
  refine IsClassDefinable.congr (fun xs ↦ ?_) (((v 2 0).mem hD2).and (hinner.ex_mem (v 2 0)))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun hd ↦ ?_
  obtain ⟨a, ha, ha_eq⟩ := mem_turingDegreesOf_elim hd
  have hmap := degreeMap_turingDegreeOfIn hF_cong ha; rw [← ha_eq] at hmap; rw [hmap]
  have hfaR : ZFSet.natSetToZFSet.{u} (F (ZFSet.zfSetToNatSet a)) ∈ M.realsOf :=
    natSetToZFSet_mem_realsOf_iff.mpr (hF_mem (natSetToZFSet_zfSetToNatSet_mem ha))
  constructor
  · intro hEq
    exact ⟨⟨a, (mem_realsOf_iff.mp ha).2⟩, ha_eq ▸ self_mem_turingDegreeOfIn ha,
      ⟨_, (mem_realsOf_iff.mp hfaR).2⟩, hfaR, ⟨(mem_realsOf_iff.mp ha).1, rfl⟩, hfaR, hEq⟩
  · rintro ⟨x, hx, y, hyR, ⟨_, hy⟩, _, hEq⟩
    have hcong : (ZFSet.zfSetToNatSet y.1).oracle ≡ᵀ (F (ZFSet.zfSetToNatSet a)).oracle := by
      rw [hy, ZFSet.zfSetToNatSet_natSetToZFSet]
      exact hF_cong (mem_turingDegreeOfIn_iff.mp (ha_eq ▸ hx)).2.2
    exact hEq.trans ((turingDegreeOfIn_eq_iff hyR hfaR).mpr
      (by simpa [ZFSet.zfSetToNatSet_natSetToZFSet] using hcong))

/-- The internal Turing jump of an internal degree in `M.turingDegreesOf`. -/
noncomputable def turingDegreeJump (M : ZFClass.{u}) (d : ZFSet.{u}) : ZFSet.{u} :=
  M.realsOf.sep fun z ↦ ∃ x ∈ d, x ∈ M.realsOf ∧
    (ZFSet.zfSetToNatSet z).oracle ≡ᵀ (ZFSet.zfSetToNatSet x).jump.oracle

theorem turingDegreeJump_def (M : ZFClass.{u}) (d : ZFSet.{u}) :
    M.turingDegreeJump d = M.realsOf.sep fun z ↦ ∃ x ∈ d, x ∈ M.realsOf ∧
      (ZFSet.zfSetToNatSet z).oracle ≡ᵀ (ZFSet.zfSetToNatSet x).jump.oracle := by rfl

theorem turingDegreeJump_turingDegreeOfIn (M : ZFClass.{u}) {x : ZFSet.{u}} (hx : x ∈ M.realsOf) :
    M.turingDegreeJump (M.turingDegreeOfIn x) =
      M.turingDegreeOfIn (ZFSet.natSetToZFSet.{u} (ZFSet.zfSetToNatSet x).jump) :=
  degreeMap_turingDegreeOfIn Set.turingEquivalent_jump_jump hx

theorem turingDegreeJump_mem_turingDegreesOf {M : ZFClass.{u}} (hM : M.IsZFModel) {d : ZFSet.{u}}
    (hd : d ∈ M.turingDegreesOf) : M.turingDegreeJump d ∈ M.turingDegreesOf :=
  degreeMap_mem_turingDegreesOf hM (fun hx ↦ turingDegreeJump_turingDegreeOfIn M hx)
    (natSetToZFSet_jump_mem hM) hd

theorem turingDegreeJump_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {d : ZFSet.{u}}
    (hd : d ∈ M.turingDegreesOf) : M.turingDegreeJump d ∈ M :=
  hM.isTransitiveClass.mem_of_mem (turingDegreesOf_mem hM)
    (turingDegreeJump_mem_turingDegreesOf hM hd)

theorem isClassDefinable_turingDegreeJump {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 2 fun xs ↦
      (xs 0).1 ∈ M.turingDegreesOf ∧ (xs 1).1 = M.turingDegreeJump (xs 0).1 :=
  isClassDefinable_degreeMap hM Set.turingEquivalent_jump_jump (natSetToZFSet_jump_mem hM)
    (isClassDefinable_natSetJump hM)

/-- The internal $\omega$-jump of an internal degree in `M.turingDegreesOf`. -/
noncomputable def turingDegreeOmegaJump (M : ZFClass.{u}) (d : ZFSet.{u}) : ZFSet.{u} :=
  M.realsOf.sep fun z ↦ ∃ x ∈ d, x ∈ M.realsOf ∧
    (ZFSet.zfSetToNatSet z).oracle ≡ᵀ (ZFSet.zfSetToNatSet x).omegaJump.oracle

theorem turingDegreeOmegaJump_def (M : ZFClass.{u}) (d : ZFSet.{u}) :
    M.turingDegreeOmegaJump d = M.realsOf.sep fun z ↦ ∃ x ∈ d, x ∈ M.realsOf ∧
      (ZFSet.zfSetToNatSet z).oracle ≡ᵀ (ZFSet.zfSetToNatSet x).omegaJump.oracle := by rfl

theorem turingDegreeOmegaJump_turingDegreeOfIn (M : ZFClass.{u}) {x : ZFSet.{u}}
    (hx : x ∈ M.realsOf) :
    M.turingDegreeOmegaJump (M.turingDegreeOfIn x) =
      M.turingDegreeOfIn (ZFSet.natSetToZFSet.{u} (ZFSet.zfSetToNatSet x).omegaJump) :=
  degreeMap_turingDegreeOfIn turingEquivalent_omegaJump_omegaJump hx

theorem turingDegreeOmegaJump_mem_turingDegreesOf {M : ZFClass.{u}} (hM : M.IsZFModel)
    {d : ZFSet.{u}} (hd : d ∈ M.turingDegreesOf) :
    M.turingDegreeOmegaJump d ∈ M.turingDegreesOf :=
  degreeMap_mem_turingDegreesOf hM (fun hx ↦ turingDegreeOmegaJump_turingDegreeOfIn M hx)
    (natSetToZFSet_omegaJump_mem hM) hd

theorem turingDegreeOmegaJump_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {d : ZFSet.{u}}
    (hd : d ∈ M.turingDegreesOf) : M.turingDegreeOmegaJump d ∈ M :=
  hM.isTransitiveClass.mem_of_mem (turingDegreesOf_mem hM)
    (turingDegreeOmegaJump_mem_turingDegreesOf hM hd)

theorem isClassDefinable_turingDegreeOmegaJump {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsClassDefinable 2 fun xs ↦
      (xs 0).1 ∈ M.turingDegreesOf ∧ (xs 1).1 = M.turingDegreeOmegaJump (xs 0).1 :=
  isClassDefinable_degreeMap hM turingEquivalent_omegaJump_omegaJump
    (natSetToZFSet_omegaJump_mem hM) (isClassDefinable_natSetOmegaJump hM)

private lemma degreeMapFn_mem_and_isFunc {M : ZFClass.{u}} (hM : M.IsZFModel)
    {G : ZFSet.{u} → ZFSet.{u}} (hGD : ∀ d ∈ M.turingDegreesOf, G d ∈ M.turingDegreesOf)
    (hGdef : M.IsClassDefinable 2 fun xs ↦
      (xs 0).1 ∈ M.turingDegreesOf ∧ (xs 1).1 = G (xs 0).1) :
    let fn := (M.turingDegreesOf.prod M.turingDegreesOf).sep fun p ↦
      ∃ d₁ d₂, p = ZFSet.pair d₁ d₂ ∧ d₂ = G d₁
    fn ∈ M ∧ ZFSet.IsFunc M.turingDegreesOf M.turingDegreesOf fn := by
  intro fn; have hD := turingDegreesOf_mem hM
  let v (n : ℕ) (i : Fin n) := isDefTerm_var (M := M) i
  let hDc (n : ℕ) := isDefTerm_const (M := M) (n := n) ⟨M.turingDegreesOf, hD⟩
  have hdef := ((((v 3 2).eq ((v 3 1).pair hM (v 3 0))).and
    (hGdef.comp₂ (v 3 1) (v 3 0))).ex_mem (hDc 2)).ex_mem (hDc 1)
  let P : ZFSet.{u} → Prop := fun p ↦
    ∃ d₁ : M, d₁.1 ∈ M.turingDegreesOf ∧ ∃ d₂ : M, d₂.1 ∈ M.turingDegreesOf ∧
      p = ZFSet.pair d₁.1 d₂.1 ∧ d₁.1 ∈ M.turingDegreesOf ∧ d₂.1 = G d₁.1
  have hsep := IsClassDefinable.sep_mem (P := P) hM.isTransitiveClass hM.satisfiesComprehension
    (hM.isRudimentaryClosed.prod_mem hD hD)
    (IsClassDefinable.congr (fun _ ↦ by
      simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) hdef)
  have hEq : (M.turingDegreesOf.prod M.turingDegreesOf).sep P = fn := by
    ext p; simp only [ZFSet.mem_sep, ZFSet.mem_prod, P, fn]; constructor
    · rintro ⟨hp, d₁, -, d₂, -, hpair, _, hd₂⟩; exact ⟨hp, d₁.1, d₂.1, hpair, hd₂⟩
    · rintro ⟨⟨d₁, hd₁, d₂, hd₂, hpair⟩, a, b, hab, rfl⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (hpair.symm.trans hab)
      exact ⟨⟨d₁, hd₁, G d₁, hd₂, hpair⟩,
        ⟨d₁, hM.isTransitiveClass.mem_of_mem hD hd₁⟩, hd₁,
        ⟨G d₁, hM.isTransitiveClass.mem_of_mem hD hd₂⟩, hd₂, hpair, hd₁, rfl⟩
  refine ⟨hEq ▸ hsep, ZFSet.sep_subset, fun d hd ↦ ⟨G d,
    ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hd, hGD d hd⟩, d, G d, rfl, rfl⟩, fun d' hd' ↦ ?_⟩⟩
  obtain ⟨_, a, b, hpair, hb⟩ := ZFSet.mem_sep.mp hd'
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hpair; exact hb

private lemma pair_mem_degreeMapFn_iff {M : ZFClass.{u}} {G : ZFSet.{u} → ZFSet.{u}}
    (hGD : ∀ d ∈ M.turingDegreesOf, G d ∈ M.turingDegreesOf) {d₁ d₂ : ZFSet.{u}} :
    ZFSet.pair d₁ d₂ ∈ (M.turingDegreesOf.prod M.turingDegreesOf).sep
      (fun p ↦ ∃ a b, p = ZFSet.pair a b ∧ b = G a) ↔ d₁ ∈ M.turingDegreesOf ∧ d₂ = G d₁ := by
  simp only [ZFSet.mem_sep, ZFSet.pair_mem_prod]; constructor
  · rintro ⟨⟨hd₁, _⟩, _, _, hpair, rfl⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hpair; exact ⟨hd₁, rfl⟩
  · rintro ⟨hd₁, rfl⟩; exact ⟨⟨hd₁, hGD d₁ hd₁⟩, d₁, G d₁, rfl, rfl⟩

/-- The set-theoretic graph of the internal Turing jump on `M.turingDegreesOf`. -/
noncomputable def turingDegreeJumpFn (M : ZFClass.{u}) : ZFSet.{u} :=
  (M.turingDegreesOf.prod M.turingDegreesOf).sep fun p ↦
    ∃ d₁ d₂, p = ZFSet.pair d₁ d₂ ∧ d₂ = M.turingDegreeJump d₁

theorem turingDegreeJumpFn_def (M : ZFClass.{u}) :
    M.turingDegreeJumpFn = (M.turingDegreesOf.prod M.turingDegreesOf).sep fun p ↦
      ∃ d₁ d₂, p = ZFSet.pair d₁ d₂ ∧ d₂ = M.turingDegreeJump d₁ := by rfl

theorem turingDegreeJumpFn_mem {M : ZFClass.{u}} (hM : M.IsZFModel) : M.turingDegreeJumpFn ∈ M :=
  (degreeMapFn_mem_and_isFunc hM (fun _ ↦ turingDegreeJump_mem_turingDegreesOf hM)
    (isClassDefinable_turingDegreeJump hM)).1

theorem isFunc_turingDegreeJumpFn {M : ZFClass.{u}} (hM : M.IsZFModel) :
    ZFSet.IsFunc M.turingDegreesOf M.turingDegreesOf M.turingDegreeJumpFn :=
  (degreeMapFn_mem_and_isFunc hM (fun _ ↦ turingDegreeJump_mem_turingDegreesOf hM)
    (isClassDefinable_turingDegreeJump hM)).2

theorem pair_mem_turingDegreeJumpFn_iff {M : ZFClass.{u}} (hM : M.IsZFModel) {d₁ d₂ : ZFSet.{u}} :
    ZFSet.pair d₁ d₂ ∈ M.turingDegreeJumpFn ↔
      d₁ ∈ M.turingDegreesOf ∧ d₂ = M.turingDegreeJump d₁ :=
  pair_mem_degreeMapFn_iff fun _ ↦ turingDegreeJump_mem_turingDegreesOf hM

/-- The set-theoretic graph of the internal $\omega$-jump on `M.turingDegreesOf`. -/
noncomputable def turingDegreeOmegaJumpFn (M : ZFClass.{u}) : ZFSet.{u} :=
  (M.turingDegreesOf.prod M.turingDegreesOf).sep fun p ↦
    ∃ d₁ d₂, p = ZFSet.pair d₁ d₂ ∧ d₂ = M.turingDegreeOmegaJump d₁

theorem turingDegreeOmegaJumpFn_def (M : ZFClass.{u}) :
    M.turingDegreeOmegaJumpFn = (M.turingDegreesOf.prod M.turingDegreesOf).sep fun p ↦
      ∃ d₁ d₂, p = ZFSet.pair d₁ d₂ ∧ d₂ = M.turingDegreeOmegaJump d₁ := by rfl

theorem turingDegreeOmegaJumpFn_mem {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.turingDegreeOmegaJumpFn ∈ M :=
  (degreeMapFn_mem_and_isFunc hM (fun _ ↦ turingDegreeOmegaJump_mem_turingDegreesOf hM)
    (isClassDefinable_turingDegreeOmegaJump hM)).1

theorem isFunc_turingDegreeOmegaJumpFn {M : ZFClass.{u}} (hM : M.IsZFModel) :
    ZFSet.IsFunc M.turingDegreesOf M.turingDegreesOf M.turingDegreeOmegaJumpFn :=
  (degreeMapFn_mem_and_isFunc hM (fun _ ↦ turingDegreeOmegaJump_mem_turingDegreesOf hM)
    (isClassDefinable_turingDegreeOmegaJump hM)).2

theorem pair_mem_turingDegreeOmegaJumpFn_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {d₁ d₂ : ZFSet.{u}} :
    ZFSet.pair d₁ d₂ ∈ M.turingDegreeOmegaJumpFn ↔
      d₁ ∈ M.turingDegreesOf ∧ d₂ = M.turingDegreeOmegaJump d₁ :=
  pair_mem_degreeMapFn_iff fun _ ↦ turingDegreeOmegaJump_mem_turingDegreesOf hM

theorem turingDegreeLt_turingDegreeJump {M : ZFClass.{u}} (hM : M.IsZFModel) {d : ZFSet.{u}}
    (hd : d ∈ M.turingDegreesOf) : M.turingDegreeLt d (M.turingDegreeJump d) := by
  obtain ⟨x, hx, rfl⟩ := mem_turingDegreesOf_elim hd
  have hjR := natSetToZFSet_mem_realsOf_iff.mpr
    (natSetToZFSet_jump_mem hM (natSetToZFSet_zfSetToNatSet_mem hx))
  rw [turingDegreeJump_turingDegreeOfIn M hx, turingDegreeLt_turingDegreeOfIn_iff hM hx hjR,
    ZFSet.zfSetToNatSet_natSetToZFSet]
  exact ⟨Set.turingReducible_jump _, Set.not_jump_turingReducible _⟩

theorem turingDegreeLt_turingDegreeOmegaJump {M : ZFClass.{u}} (hM : M.IsZFModel) {d : ZFSet.{u}}
    (hd : d ∈ M.turingDegreesOf) : M.turingDegreeLt d (M.turingDegreeOmegaJump d) := by
  obtain ⟨x, hx, rfl⟩ := mem_turingDegreesOf_elim hd
  have hωR := natSetToZFSet_mem_realsOf_iff.mpr
    (natSetToZFSet_omegaJump_mem hM (natSetToZFSet_zfSetToNatSet_mem hx))
  rw [turingDegreeOmegaJump_turingDegreeOfIn M hx, turingDegreeLt_turingDegreeOfIn_iff hM hx hωR,
    ZFSet.zfSetToNatSet_natSetToZFSet]
  exact ⟨by simpa using Set.turingReducible_iterate_jump_omegaJump (ZFSet.zfSetToNatSet x) 0,
    by simpa using Set.not_omegaJump_turingReducible_iterate_jump (ZFSet.zfSetToNatSet x) 0⟩

theorem iterate_turingDegreeJump_turingDegreeOfIn {M : ZFClass.{u}} (hM : M.IsZFModel)
    {x : ZFSet.{u}} (hx : x ∈ M.realsOf) : ∀ n : ℕ,
    M.turingDegreeJump^[n] (M.turingDegreeOfIn x) =
      M.turingDegreeOfIn (ZFSet.natSetToZFSet.{u} (Set.jump^[n] (ZFSet.zfSetToNatSet x)))
  | 0 => by simp [ZFSet.natSetToZFSet_zfSetToNatSet (mem_realsOf_iff.mp hx).1]
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_turingDegreeJump_turingDegreeOfIn hM hx n, turingDegreeJump_turingDegreeOfIn M]
    · simp [ZFSet.zfSetToNatSet_natSetToZFSet]
    · exact natSetToZFSet_mem_realsOf_iff.mpr
        (natSetToZFSet_iterate_jump_mem hM (natSetToZFSet_zfSetToNatSet_mem hx) n)

theorem iterate_turingDegreeJump_lt_turingDegreeOmegaJump {M : ZFClass.{u}} (hM : M.IsZFModel)
    {d : ZFSet.{u}} (hd : d ∈ M.turingDegreesOf) (n : ℕ) :
    M.turingDegreeLt (M.turingDegreeJump^[n] d) (M.turingDegreeOmegaJump d) := by
  obtain ⟨x, hx, rfl⟩ := mem_turingDegreesOf_elim hd
  have hnR := natSetToZFSet_mem_realsOf_iff.mpr
    (natSetToZFSet_iterate_jump_mem hM (natSetToZFSet_zfSetToNatSet_mem hx) n)
  have hωR := natSetToZFSet_mem_realsOf_iff.mpr
    (natSetToZFSet_omegaJump_mem hM (natSetToZFSet_zfSetToNatSet_mem hx))
  rw [iterate_turingDegreeJump_turingDegreeOfIn hM hx n,
    turingDegreeOmegaJump_turingDegreeOfIn M hx, turingDegreeLt_turingDegreeOfIn_iff hM hnR hωR,
    ZFSet.zfSetToNatSet_natSetToZFSet, ZFSet.zfSetToNatSet_natSetToZFSet]
  exact ⟨Set.turingReducible_iterate_jump_omegaJump _ n,
    Set.not_omegaJump_turingReducible_iterate_jump _ n⟩

theorem iterate_turingDegreeJump_le_turingDegreeOmegaJump {M : ZFClass.{u}} (hM : M.IsZFModel)
    {d : ZFSet.{u}} (hd : d ∈ M.turingDegreesOf) (n : ℕ) :
    M.turingDegreeLe (M.turingDegreeJump^[n] d) (M.turingDegreeOmegaJump d) :=
  turingDegreeLe_of_lt (iterate_turingDegreeJump_lt_turingDegreeOmegaJump hM hd n)

/-- Non-degenerate separation witness under standard Lean axioms: in every transitive
$\mathrm{ZF}$-model `M`, `M.turingDegreeOfIn ∅ ≠ M.turingDegreeJump (M.turingDegreeOfIn ∅)`. -/
theorem turingDegreeOfIn_empty_ne_turingDegreeJump {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.turingDegreeOfIn ∅ ≠ M.turingDegreeJump (M.turingDegreeOfIn ∅) :=
  (turingDegreeLt_iff_le_and_ne.mp
    (turingDegreeLt_turingDegreeJump hM
      (turingDegreeOfIn_mem_turingDegreesOf hM (empty_mem_realsOf hM.isRudimentaryClosed)))).2

end ZFClass
