module

public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.Computability.SingleOracle.Evaln
public import TauCeti.Computability.TuringDegree
public import PaperLib.Computability.KolmogorovComplexity.PrefixCode
public import PaperLib.Computability.KolmogorovComplexity.PrefixMachine
public import PaperLib.Computability.KolmogorovComplexity.Invariance

import TauCeti.Computability.SingleOracle.Primrec

/-!
# Relativized Prefix-Free Machines and Universal Oracle Prefix-Free Machine

This module develops relativized plain and prefix-free machines over binary strings `List Bool`
with respect to an arbitrary set oracle `A : Set ℕ`, proves uniform primitive-recursive stage
compilation theorems for single-oracle codes, builds conflict-trimmed prefix-free oracle machines
`Computability.evalOraclePrefixCode`, and constructs a uniform universal oracle prefix-free
machine `Computability.univOraclePrefixMachine`.

## Main declarations

- `Computability.exists_code_of_computable_nat`, `Computability.exists_code_oracleList`,
  `Computability.exists_code_rfindOpt_of_primrec`,
  `Computability.exists_code_machine_of_primrec_stage`,
  `Computability.exists_code_selfDelimMachine`: uniform single-oracle code compilers for
  computable functions, oracle-prefix table builders, and primitive-recursive stage evaluators.
- `Computability.evalOraclePlainCode`, `Computability.IsOraclePlainMachine`,
  `Computability.IsOraclePrefixFreeMachine`: relativized plain and prefix-free machines on
  `List Bool`.
- `Computability.evalOraclePlainStep`, `Computability.OracleStageConflicts`,
  `Computability.evalOraclePrefixStage`, `Computability.evalOraclePrefixCode`,
  `Computability.exists_code_evalOraclePrefixCode`,
  `Computability.isOraclePrefixFreeMachine_evalOraclePrefixCode`,
  `Computability.evalOraclePrefixCode_eq_evalOraclePlainCode`: bounded oracle evaluation and
  conflict-trimmed prefix-free stage enumeration.
- `Computability.univOraclePrefixMachine`, `Computability.univListPrefixStage`,
  `Computability.univOraclePrefixStage`, `Computability.isPrefixFree_dom_univOraclePrefixMachine`,
  `Computability.exists_code_univOraclePrefixMachine`,
  `Computability.isOraclePrefixFreeMachine_univOraclePrefixMachine`,
  `Computability.universal_univOraclePrefixMachine`,
  `Computability.universal_univOraclePrefixMachine_of_isOraclePrefixFreeMachine`,
  `Computability.exists_univOraclePrefixMachine_eq`: uniform universal oracle prefix-free machine
  and its stage enumeration.
-/

public section

namespace Computability

open Encodable Denumerable InformationTheory

section UniformOracleHelpers

universe u

private lemma part_seq_some {α β : Type u} (f : α → β) (a : α) :
    (Part.some f <*> Part.some a) = Part.some (f a) := by
  change (Part.some f).bind (fun g ↦ (Part.some a).map g) = Part.some (f a)
  simp

private lemma part_map_some_seq_some {α β γ : Type u} (f : α → β → γ) (a : α) (b : β) :
    (f <$> Part.some a <*> Part.some b) = Part.some (f a b) := by
  rw [Part.map_eq_map, Part.map_some, part_seq_some]

private lemma mem_part_map_seq_iff {α β γ : Type u} {f : α → β → γ} {pa : Part α} {pb : Part β}
    {c : γ} :
    c ∈ (f <$> pa <*> pb) ↔ ∃ a ∈ pa, ∃ b ∈ pb, f a b = c := by
  change c ∈ (pa.map f).bind (fun g ↦ pb.map g) ↔ _
  simp only [Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, b, hb, rfl⟩

private lemma eval_comp_some (O : ℕ →. ℕ) (cf cg : TauCeti.Oracle.Single.Code) (n m : ℕ)
    (hg : TauCeti.Oracle.Single.Code.eval O cg n = Part.some m) :
    TauCeti.Oracle.Single.Code.eval O (cf.comp cg) n =
      TauCeti.Oracle.Single.Code.eval O cf m := by
  rw [TauCeti.Oracle.Single.Code.eval_comp, hg]
  exact Part.bind_some m (TauCeti.Oracle.Single.Code.eval O cf)

private lemma mem_eval_comp_iff (O : ℕ →. ℕ) (cf cg : TauCeti.Oracle.Single.Code) (n v : ℕ) :
    v ∈ TauCeti.Oracle.Single.Code.eval O (cf.comp cg) n ↔
      ∃ m ∈ TauCeti.Oracle.Single.Code.eval O cg n,
        v ∈ TauCeti.Oracle.Single.Code.eval O cf m := by
  rw [TauCeti.Oracle.Single.Code.eval_comp]
  exact Part.mem_bind_iff

private lemma eval_pair_some (O : ℕ →. ℕ) (cf cg : TauCeti.Oracle.Single.Code) (n a b : ℕ)
    (hf : TauCeti.Oracle.Single.Code.eval O cf n = Part.some a)
    (hg : TauCeti.Oracle.Single.Code.eval O cg n = Part.some b) :
    TauCeti.Oracle.Single.Code.eval O (cf.pair cg) n = Part.some (Nat.pair a b) := by
  rw [TauCeti.Oracle.Single.Code.eval_pair, hf, hg]
  exact part_map_some_seq_some Nat.pair a b

private lemma mem_eval_pair_iff (O : ℕ →. ℕ) (cf cg : TauCeti.Oracle.Single.Code) (n v : ℕ) :
    v ∈ TauCeti.Oracle.Single.Code.eval O (cf.pair cg) n ↔
      ∃ a ∈ TauCeti.Oracle.Single.Code.eval O cf n,
        ∃ b ∈ TauCeti.Oracle.Single.Code.eval O cg n, Nat.pair a b = v := by
  rw [TauCeti.Oracle.Single.Code.eval_pair]
  exact mem_part_map_seq_iff

private lemma mem_rfindOpt_iff_min {α : Type*} {f : ℕ → Option α} {a : α} :
    a ∈ Nat.rfindOpt f ↔ ∃ s, f s = some a ∧ ∀ t < s, f t = none := by
  rw [Nat.rfindOpt, Part.mem_bind_iff]
  constructor
  · rintro ⟨s, hsr, hs⟩
    refine ⟨s, Part.mem_coe.mp hs, fun t ht ↦ ?_⟩
    have hmt := Nat.rfind_min hsr ht
    cases hft : f t with
    | none => rfl
    | some x => simp [hft] at hmt
  · rintro ⟨s, hs, hmin⟩
    refine ⟨s, Nat.mem_rfind.mpr ⟨?_, fun {t} ht ↦ ?_⟩, Part.mem_coe.mpr hs⟩
    · simp [hs]
    · simp [hmin t ht]

/-- Every total computable function `f : ℕ → ℕ` is computed uniformly across all oracles by a
single-oracle code `c : TauCeti.Oracle.Single.Code`. -/
theorem exists_code_of_computable_nat {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : TauCeti.Oracle.Single.Code, ∀ O n,
      TauCeti.Oracle.Single.Code.eval O c n = Part.some (f n) := by
  have hp : Nat.Partrec (fun n ↦ Part.some (f n)) := Partrec.nat_iff.mp hf.partrec
  obtain ⟨c, hc⟩ := TauCeti.Oracle.Single.Code.exists_forall_eval_eq_of_partrec hp
  exact ⟨c, fun O n ↦ congr_fun (hc O) n⟩

/-- Given a single-oracle code `cO`, there is a single-oracle code `cL` that, whenever `cO` totals
a function `g : ℕ → ℕ` under oracle `O`, computes the encoded prefix list
`encode ((List.range k).map g)` on input `k`. -/
theorem exists_code_oracleList (cO : TauCeti.Oracle.Single.Code) :
    ∃ cL : TauCeti.Oracle.Single.Code, ∀ (O : ℕ →. ℕ) (g : ℕ → ℕ),
      (∀ z, TauCeti.Oracle.Single.Code.eval O cO z = Part.some (g z)) →
      ∀ k : ℕ, TauCeti.Oracle.Single.Code.eval O cL k =
        Part.some (encode ((List.range k).map g)) := by
  obtain ⟨cBase, hBase⟩ := exists_code_of_computable_nat (f := fun _ : ℕ ↦ encode ([] : List ℕ))
    (Computable.const _)
  have hAppP : Primrec (fun n : ℕ ↦
      encode ((decode (α := List ℕ) n.unpair.1).getD [] ++ [n.unpair.2])) :=
    Primrec.encode.comp <|
      Primrec.list_append.comp
        (Primrec.option_getD_default.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair)))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const []))
  obtain ⟨cApp, hApp⟩ := exists_code_of_computable_nat hAppP.to_comp
  obtain ⟨cId, hId⟩ := exists_code_of_computable_nat (f := id) Computable.id
  let cStep : TauCeti.Oracle.Single.Code :=
    .comp cApp (.pair (.comp .right .right) (.comp cO (.comp .left .right)))
  let cRec : TauCeti.Oracle.Single.Code := .prec cBase cStep
  let cL : TauCeti.Oracle.Single.Code := .comp cRec (.pair .zero cId)
  refine ⟨cL, fun O g hg k ↦ ?_⟩
  have hrec : ∀ m : ℕ, TauCeti.Oracle.Single.Code.eval O cRec (Nat.pair 0 m) =
      Part.some (encode ((List.range m).map g)) := by
    intro m
    induction m with
    | zero =>
      rw [TauCeti.Oracle.Single.Code.eval_prec_zero, hBase]
      simp
    | succ m ih =>
      rw [TauCeti.Oracle.Single.Code.eval_prec_succ, ih, Part.bind_eq_bind, Part.bind_some]
      have h1 : TauCeti.Oracle.Single.Code.eval O (.comp .right .right)
          (Nat.pair 0 (Nat.pair m (encode ((List.range m).map g)))) =
          Part.some (encode ((List.range m).map g)) := by
        rw [eval_comp_some _ _ _ _ (Nat.pair m (encode ((List.range m).map g)))
          (by rw [TauCeti.Oracle.Single.Code.eval_right, Nat.unpair_pair])]
        rw [TauCeti.Oracle.Single.Code.eval_right, Nat.unpair_pair]
      have h2 : TauCeti.Oracle.Single.Code.eval O (.comp cO (.comp .left .right))
          (Nat.pair 0 (Nat.pair m (encode ((List.range m).map g)))) = Part.some (g m) := by
        have h2a : TauCeti.Oracle.Single.Code.eval O (.comp .left .right)
            (Nat.pair 0 (Nat.pair m (encode ((List.range m).map g)))) = Part.some m := by
          rw [eval_comp_some _ _ _ _ (Nat.pair m (encode ((List.range m).map g)))
            (by rw [TauCeti.Oracle.Single.Code.eval_right, Nat.unpair_pair])]
          rw [TauCeti.Oracle.Single.Code.eval_left, Nat.unpair_pair]
        rw [eval_comp_some _ _ _ _ m h2a, hg m]
      rw [eval_comp_some _ _ _ _ _ (eval_pair_some _ _ _ _ _ _ h1 h2), hApp]
      simp [List.range_succ]
  rw [eval_comp_some _ _ _ _ _
    (eval_pair_some _ _ _ _ _ _ (TauCeti.Oracle.Single.Code.eval_zero k) (hId O k))]
  exact hrec k

/-- Uniform single-oracle compilation of `Nat.rfindOpt` over a primitive-recursive stage evaluator
`S` taking a finite oracle-prefix list of primitive-recursive length `bound a s`. -/
theorem exists_code_rfindOpt_of_primrec
    {S : List ℕ → ℕ → ℕ → Option ℕ}
    (hS : Primrec (fun p : List ℕ × ℕ × ℕ ↦ S p.1 p.2.1 p.2.2))
    {bound : ℕ → ℕ → ℕ} (hB : Primrec₂ bound)
    (cO : TauCeti.Oracle.Single.Code) :
    ∃ cRes : TauCeti.Oracle.Single.Code, ∀ (O : ℕ →. ℕ) (g : ℕ → ℕ),
      (∀ z, TauCeti.Oracle.Single.Code.eval O cO z = Part.some (g z)) →
      ∀ a : ℕ, TauCeti.Oracle.Single.Code.eval O cRes a =
        Nat.rfindOpt (fun s ↦ S ((List.range (bound a s)).map g) a s) := by
  obtain ⟨cL, hL⟩ := exists_code_oracleList cO
  obtain ⟨cId, hId⟩ := exists_code_of_computable_nat (f := id) Computable.id
  have hBP : Primrec (fun n : ℕ ↦ bound n.unpair.1 n.unpair.2) :=
    hB.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  obtain ⟨cBound, hBound⟩ := exists_code_of_computable_nat hBP.to_comp
  have hSP : Primrec (fun n : ℕ ↦
      encode (S ((decode (α := List ℕ) n.unpair.1).getD [])
        n.unpair.2.unpair.1 n.unpair.2.unpair.2)) :=
    Primrec.encode.comp <| hS.comp <|
      (Primrec.option_getD_default.comp
        (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))).pair
        ((Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).pair
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
  obtain ⟨cS, hcS⟩ := exists_code_of_computable_nat hSP.to_comp
  have hIsNoneP : Primrec (fun n : ℕ ↦
      if ((decode (α := Option ℕ) n).getD none).isSome then 0 else 1) :=
    Primrec.ite
      (Primrec.eq.comp
        (Primrec.option_isSome.comp (Primrec.option_getD_default.comp Primrec.decode))
        (Primrec.const true))
      (Primrec.const 0) (Primrec.const 1)
  obtain ⟨cIsNone, hcIsNone⟩ := exists_code_of_computable_nat hIsNoneP.to_comp
  have hExtP : Primrec (fun n : ℕ ↦ ((decode (α := Option ℕ) n).getD none).getD 0) :=
    Primrec.option_getD_default.comp (Primrec.option_getD_default.comp Primrec.decode)
  obtain ⟨cExt, hcExt⟩ := exists_code_of_computable_nat hExtP.to_comp
  let cStage : TauCeti.Oracle.Single.Code := .comp cS (.pair (.comp cL cBound) cId)
  let cTest : TauCeti.Oracle.Single.Code := .comp cIsNone cStage
  let cFind : TauCeti.Oracle.Single.Code := .comp (.rfind' cTest) (.pair cId .zero)
  let cRes : TauCeti.Oracle.Single.Code := .comp cExt (.comp cStage (.pair cId cFind))
  refine ⟨cRes, fun O g hg a ↦ ?_⟩
  let F : ℕ → Option ℕ := fun s ↦ S ((List.range (bound a s)).map g) a s
  have hstage : ∀ s, TauCeti.Oracle.Single.Code.eval O cStage (Nat.pair a s) =
      Part.some (encode (F s)) := by
    intro s
    have hLB : TauCeti.Oracle.Single.Code.eval O (.comp cL cBound) (Nat.pair a s) =
        Part.some (encode ((List.range (bound a s)).map g)) := by
      rw [eval_comp_some _ _ _ _ (bound a s) (by rw [hBound, Nat.unpair_pair])]
      exact hL O g hg (bound a s)
    rw [eval_comp_some _ _ _ _ _ (eval_pair_some _ _ _ _ _ _ hLB (hId O (Nat.pair a s))), hcS]
    simp [F]
  have htest : ∀ s, TauCeti.Oracle.Single.Code.eval O cTest (Nat.pair a s) =
      Part.some (if (F s).isSome then 0 else 1) := by
    intro s
    rw [eval_comp_some _ _ _ _ _ (hstage s), hcIsNone]
    simp
  have hfind : TauCeti.Oracle.Single.Code.eval O cFind a =
      Nat.rfind (fun s ↦ Part.some (F s).isSome) := by
    rw [eval_comp_some _ _ _ _ _
      (eval_pair_some _ _ _ _ _ _ (hId O a) (TauCeti.Oracle.Single.Code.eval_zero a))]
    rw [TauCeti.Oracle.Single.Code.eval_rfind', id_eq]
    simp only [add_zero]
    rw [Part.map_id' (fun _ ↦ rfl)]
    congr 1
    funext s
    rw [htest s]
    cases hFs : (F s).isSome <;> simp
  ext v
  simp only [cRes, mem_eval_comp_iff, mem_eval_pair_iff, hId, id_eq, hfind, Part.mem_some_iff]
  constructor
  · rintro ⟨w, ⟨m, ⟨_, rfl, s, hs, rfl⟩, hm⟩, hv⟩
    rw [hstage s, Part.mem_some_iff] at hm
    subst hm
    rw [hcExt, encodek, Option.getD_some, Part.mem_some_iff] at hv
    subst hv
    have hspec : (F s).isSome = true := by
      simpa using Nat.rfind_spec hs
    rcases Option.isSome_iff_exists.mp hspec with ⟨u, hu⟩
    have hvu : (F s).getD 0 = u := by simp [hu]
    rw [hvu]
    exact mem_rfindOpt_iff_min.mpr ⟨s, hu, fun t ht ↦ by
      have hmin := Nat.rfind_min hs ht
      cases hft : F t with
      | none => exact hft
      | some x => simp [hft] at hmin⟩
  · intro hv
    rcases mem_rfindOpt_iff_min.mp hv with ⟨s, hs, hmin⟩
    have hsr : s ∈ Nat.rfind (fun n ↦ Part.some (F n).isSome) := by
      refine Nat.mem_rfind.mpr ⟨by simp [F, hs], fun {t} ht ↦ ?_⟩
      simp [F, hmin t ht]
    refine ⟨encode (F s), ⟨Nat.pair a s, ⟨a, rfl, s, hsr, rfl⟩, ?_⟩, ?_⟩
    · rw [hstage s]; exact Part.mem_some _
    · rw [hcExt, encodek, Option.getD_some, Part.mem_some_iff, show F s = some v from hs]
      rfl

private lemma evaln_range_map_of_le (O : ℕ → ℕ) {k s : ℕ} (hks : k ≤ s)
    (c : TauCeti.Oracle.Single.Code) (n : ℕ) :
    TauCeti.Oracle.Single.Code.evaln (fun z ↦ ((List.range s).map O)[z]?) k c n =
      TauCeti.Oracle.Single.Code.evaln (fun z ↦ some (O z)) k c n := by
  ext d
  constructor
  · intro h
    have huse : d.use ≤ s := (TauCeti.Oracle.Single.Code.evaln_use_le h).trans hks
    refine TauCeti.Oracle.Single.Code.evaln_eq_some_of_eqOn h fun z hz ↦ ?_
    have hzs : z < s := lt_of_lt_of_le hz huse
    simp [hzs]
  · intro h
    have huse : d.use ≤ s := (TauCeti.Oracle.Single.Code.evaln_use_le h).trans hks
    refine TauCeti.Oracle.Single.Code.evaln_eq_some_of_eqOn h fun z hz ↦ ?_
    have hzs : z < s := lt_of_lt_of_le hz huse
    simp [hzs]

private lemma setAnswers_eq_some_indicator (A : Set ℕ) :
    TauCeti.Oracle.Single.Code.setAnswers A = fun z ↦ some (A.indicator 1 z) := by
  funext z
  exact TauCeti.Oracle.Single.Code.setAnswers_apply A z

private lemma primrec_ofNatCode : Primrec TauCeti.Oracle.Single.Code.ofNatCode := by
  rw [← TauCeti.Oracle.Single.Code.ofNatCode_eq]
  exact Primrec.of_equiv_symm

/-- Uniform single-oracle compilation of a conditional binary machine specified by a
primitive-recursive stage function `stage : List ℕ → List Bool → List Bool → ℕ → Option (List Bool)`
and primitive-recursive oracle-prefix length bound `bound`. -/
theorem exists_code_machine_of_primrec_stage
    {stage : List ℕ → List Bool → List Bool → ℕ → Option (List Bool)}
    (hstage : Primrec (fun p : List ℕ × (List Bool × List Bool) × ℕ ↦
      stage p.1 p.2.1.1 p.2.1.2 p.2.2))
    {bound : List Bool × List Bool → ℕ → ℕ} (hbound : Primrec₂ bound)
    (cO : TauCeti.Oracle.Single.Code) :
    ∃ c : TauCeti.Oracle.Single.Code, ∀ (A : Set ℕ) (g : ℕ → ℕ),
      (∀ z, TauCeti.Oracle.Single.Code.eval A.oracle cO z = Part.some (g z)) →
      ∀ p y : List Bool,
        (TauCeti.Oracle.Single.Code.eval A.oracle c (encode (p, y))).map
          (fun n ↦ (decode (α := List Bool) n).getD []) =
        Nat.rfindOpt (fun s ↦ stage ((List.range (bound (p, y) s)).map g) p y s) := by
  let S : List ℕ → ℕ → ℕ → Option ℕ := fun L a s ↦
    match decode (α := List Bool × List Bool) a with
    | none => none
    | some py => (stage L py.1 py.2 s).map encode
  have hSP : Primrec (fun q : List ℕ × ℕ × ℕ ↦ S q.1 q.2.1 q.2.2) := by
    have hdec : Primrec (fun q : List ℕ × ℕ × ℕ ↦ decode (α := List Bool × List Bool) q.2.1) :=
      Primrec.decode.comp (Primrec.fst.comp Primrec.snd)
    have hbody : Primrec₂ (fun (q : List ℕ × ℕ × ℕ) (py : List Bool × List Bool) ↦
        (stage q.1 py.1 py.2 q.2.2).map encode) :=
      Primrec.option_map
        (hstage.comp ((Primrec.fst.comp Primrec.fst).pair
          (Primrec.snd.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
        (Primrec.encode.comp Primrec.snd).to₂
    exact (Primrec.option_bind hdec hbody).of_eq fun q ↦ by
      simp only [S]
      cases decode (α := List Bool × List Bool) q.2.1 <;> rfl
  let B : ℕ → ℕ → ℕ := fun a s ↦
    bound ((decode (α := List Bool × List Bool) a).getD ([], [])) s
  have hBP : Primrec₂ B :=
    hbound.comp
      (Primrec.option_getD_default.comp (Primrec.decode.comp Primrec.fst))
      Primrec.snd
  obtain ⟨c, hc⟩ := exists_code_rfindOpt_of_primrec hSP hBP cO
  refine ⟨c, fun A g hg p y ↦ ?_⟩
  have hc' := hc A.oracle g hg (encode (p, y))
  have hS_eq : (fun s ↦ S ((List.range (B (encode (p, y)) s)).map g) (encode (p, y)) s) =
      fun s ↦ (stage ((List.range (bound (p, y) s)).map g) p y s).map encode := by
    funext s
    simp [S, B]
  rw [hS_eq] at hc'
  rw [hc']
  ext x
  simp only [Part.mem_map_iff, mem_rfindOpt_iff_min, Option.map_eq_some_iff,
    Option.map_eq_none_iff]
  constructor
  · rintro ⟨n, ⟨s, ⟨w, hw, rfl⟩, hmin⟩, hx⟩
    simp only [encodek, Option.getD_some] at hx
    subst hx
    exact ⟨s, hw, hmin⟩
  · rintro ⟨s, hs, hmin⟩
    exact ⟨encode x, ⟨s, ⟨x, hs, rfl⟩, hmin⟩, by simp⟩

end UniformOracleHelpers

section OracleMachinesAndStageEnumeration

/-- Evaluation of a single-oracle code `c : TauCeti.Oracle.Single.Code` relative to a set oracle
`A : Set ℕ` as a conditional plain machine on binary strings, running `c` on `encode (p, y)` and
decoding any halting output as `List Bool` with default `[]`. -/
noncomputable def evalOraclePlainCode (A : Set ℕ) (c : TauCeti.Oracle.Single.Code)
    (p y : List Bool) : Part (List Bool) :=
  (TauCeti.Oracle.Single.Code.eval A.oracle c (encode (p, y))).map
    fun n ↦ (decode (α := List Bool) n).getD []

/-- Definitional equality unfolding `Computability.evalOraclePlainCode`. -/
lemma evalOraclePlainCode_def (A : Set ℕ) (c : TauCeti.Oracle.Single.Code) (p y : List Bool) :
    evalOraclePlainCode A c p y =
      (TauCeti.Oracle.Single.Code.eval A.oracle c (encode (p, y))).map
        fun n ↦ (decode (α := List Bool) n).getD [] := by
  rfl

/-- Membership characterization for `Computability.evalOraclePlainCode`. -/
@[simp, grind =]
lemma mem_evalOraclePlainCode_iff {A : Set ℕ} {c : TauCeti.Oracle.Single.Code}
    {p y x : List Bool} :
    x ∈ evalOraclePlainCode A c p y ↔
      ∃ n ∈ TauCeti.Oracle.Single.Code.eval A.oracle c (encode (p, y)),
        (decode (α := List Bool) n).getD [] = x := by
  simp [evalOraclePlainCode]

/-- A conditional binary partial function `M : List Bool → List Bool →. List Bool` is an
`A`-oracle plain machine if it is computed by some single-oracle code relative to `A.oracle`. -/
def IsOraclePlainMachine (A : Set ℕ) (M : List Bool → List Bool →. List Bool) : Prop :=
  ∃ c : TauCeti.Oracle.Single.Code, ∀ p y : List Bool, M p y = evalOraclePlainCode A c p y

/-- Definitional equality unfolding `Computability.IsOraclePlainMachine`. -/
lemma isOraclePlainMachine_def (A : Set ℕ) (M : List Bool → List Bool →. List Bool) :
    IsOraclePlainMachine A M =
      (∃ c : TauCeti.Oracle.Single.Code,
        ∀ p y : List Bool, M p y = evalOraclePlainCode A c p y) := by
  rfl

/-- Characterization of `Computability.IsOraclePlainMachine`. -/
@[simp]
lemma isOraclePlainMachine_iff {A : Set ℕ} {M : List Bool → List Bool →. List Bool} :
    IsOraclePlainMachine A M ↔
      ∃ c : TauCeti.Oracle.Single.Code,
        ∀ p y : List Bool, M p y = evalOraclePlainCode A c p y := by
  rfl

/-- Every single-oracle code `c` defines an `A`-oracle plain machine `evalOraclePlainCode A c`. -/
lemma isOraclePlainMachine_evalOraclePlainCode (A : Set ℕ) (c : TauCeti.Oracle.Single.Code) :
    IsOraclePlainMachine A (evalOraclePlainCode A c) :=
  ⟨c, fun _ _ ↦ rfl⟩

/-- Every ordinary plain machine is an `A`-oracle plain machine for every oracle `A : Set ℕ`. -/
lemma IsPlainMachine.isOraclePlainMachine {A : Set ℕ}
    {M : List Bool → List Bool →. List Bool} (hM : IsPlainMachine M) :
    IsOraclePlainMachine A M := by
  obtain ⟨c, hc⟩ := exists_evalPlainCode_eq hM
  refine ⟨c.toSingleOracleCode, fun p y ↦ ?_⟩
  rw [← hc, evalPlainCode_def, evalOraclePlainCode_def,
    TauCeti.Oracle.Single.Code.eval_toSingleOracleCode]

/-- A conditional binary partial function `M` is an `A`-oracle prefix-free machine if it is an
`A`-oracle plain machine and for every auxiliary input `y`, its halting domain `{p | (M p y).Dom}`
is prefix-free. -/
def IsOraclePrefixFreeMachine (A : Set ℕ) (M : List Bool → List Bool →. List Bool) : Prop :=
  IsOraclePlainMachine A M ∧ ∀ y : List Bool, IsPrefixFree {p : List Bool | (M p y).Dom}

/-- Definitional equality unfolding `Computability.IsOraclePrefixFreeMachine`. -/
lemma isOraclePrefixFreeMachine_def (A : Set ℕ) (M : List Bool → List Bool →. List Bool) :
    IsOraclePrefixFreeMachine A M =
      (IsOraclePlainMachine A M ∧
        ∀ y : List Bool, IsPrefixFree {p : List Bool | (M p y).Dom}) := by
  rfl

/-- Characterization of `Computability.IsOraclePrefixFreeMachine`. -/
@[simp]
lemma isOraclePrefixFreeMachine_iff {A : Set ℕ} {M : List Bool → List Bool →. List Bool} :
    IsOraclePrefixFreeMachine A M ↔
      IsOraclePlainMachine A M ∧
        ∀ y : List Bool, IsPrefixFree {p : List Bool | (M p y).Dom} := by
  rfl

/-- Every oracle prefix-free machine is an oracle plain machine. -/
lemma IsOraclePrefixFreeMachine.isOraclePlainMachine {A : Set ℕ}
    {M : List Bool → List Bool →. List Bool} (hM : IsOraclePrefixFreeMachine A M) :
    IsOraclePlainMachine A M :=
  hM.1

/-- For every oracle prefix-free machine `M` and auxiliary input `y`, the halting domain
`{p | (M p y).Dom}` is prefix-free. -/
lemma IsOraclePrefixFreeMachine.isPrefixFree_dom {A : Set ℕ}
    {M : List Bool → List Bool →. List Bool} (hM : IsOraclePrefixFreeMachine A M) (y : List Bool) :
    IsPrefixFree {p : List Bool | (M p y).Dom} :=
  hM.2 y

/-- Every ordinary prefix-free machine is an `A`-oracle prefix-free machine for every oracle
`A`. -/
lemma IsPrefixFreeMachine.isOraclePrefixFreeMachine {A : Set ℕ}
    {M : List Bool → List Bool →. List Bool} (hM : IsPrefixFreeMachine M) :
    IsOraclePrefixFreeMachine A M :=
  ⟨hM.isPlainMachine.isOraclePlainMachine, hM.isPrefixFree_dom⟩

/-- Bounded `k`-step evaluation of a single-oracle code `c` relative to `setAnswers A` on `(p, y)`,
decoding the halting output as `List Bool` with default `[]`. -/
noncomputable def evalOraclePlainStep (A : Set ℕ) (c : TauCeti.Oracle.Single.Code)
    (p y : List Bool) (k : ℕ) : Option (List Bool) :=
  (TauCeti.Oracle.Single.Code.evaln (TauCeti.Oracle.Single.Code.setAnswers A) k c
      (encode (p, y))).map
    fun d ↦ (decode (α := List Bool) d.output).getD []

/-- Definitional equality unfolding `Computability.evalOraclePlainStep`. -/
lemma evalOraclePlainStep_def (A : Set ℕ) (c : TauCeti.Oracle.Single.Code)
    (p y : List Bool) (k : ℕ) :
    evalOraclePlainStep A c p y k =
      (TauCeti.Oracle.Single.Code.evaln (TauCeti.Oracle.Single.Code.setAnswers A) k c
          (encode (p, y))).map
        fun d ↦ (decode (α := List Bool) d.output).getD [] := by
  rfl

/-- Characterization of `evalOraclePlainStep A c p y k = some x`. -/
@[simp, grind =]
lemma evalOraclePlainStep_eq_some_iff {A : Set ℕ} {c : TauCeti.Oracle.Single.Code}
    {p y x : List Bool} {k : ℕ} :
    evalOraclePlainStep A c p y k = some x ↔
      ∃ d ∈ TauCeti.Oracle.Single.Code.evaln (TauCeti.Oracle.Single.Code.setAnswers A) k c
        (encode (p, y)), (decode (α := List Bool) d.output).getD [] = x := by
  simp [evalOraclePlainStep]

/-- Membership characterization for `Computability.evalOraclePlainStep`. -/
lemma mem_evalOraclePlainStep_iff {A : Set ℕ} {c : TauCeti.Oracle.Single.Code}
    {p y x : List Bool} {k : ℕ} :
    x ∈ evalOraclePlainStep A c p y k ↔
      ∃ d ∈ TauCeti.Oracle.Single.Code.evaln (TauCeti.Oracle.Single.Code.setAnswers A) k c
        (encode (p, y)), (decode (α := List Bool) d.output).getD [] = x := by
  simp only [Option.mem_def, evalOraclePlainStep_eq_some_iff]

/-- Soundness of `evalOraclePlainStep`: any `k`-step output belongs to `evalOraclePlainCode`. -/
lemma mem_evalOraclePlainCode_of_mem_evalOraclePlainStep {A : Set ℕ}
    {c : TauCeti.Oracle.Single.Code} {p y x : List Bool} {k : ℕ}
    (h : x ∈ evalOraclePlainStep A c p y k) : x ∈ evalOraclePlainCode A c p y := by
  rcases mem_evalOraclePlainStep_iff.mp h with ⟨d, hd, rfl⟩
  refine mem_evalOraclePlainCode_iff.mpr ⟨d.output, ?_, rfl⟩
  exact TauCeti.Oracle.Single.Code.evaln_sound hd fun z _ w hw ↦ by
    rw [TauCeti.Oracle.Single.Code.setAnswers_apply, Option.some.injEq] at hw
    subst hw
    rw [Set.oracle_apply]
    exact Part.mem_some _

/-- Completeness of `evalOraclePlainStep`: every output of `evalOraclePlainCode` appears at some
step budget `k`. -/
lemma exists_mem_evalOraclePlainStep_of_mem_evalOraclePlainCode {A : Set ℕ}
    {c : TauCeti.Oracle.Single.Code} {p y x : List Bool}
    (h : x ∈ evalOraclePlainCode A c p y) : ∃ k, x ∈ evalOraclePlainStep A c p y k := by
  rcases mem_evalOraclePlainCode_iff.mp h with ⟨n, hn, rfl⟩
  have hσ : ∀ z w, w ∈ A.oracle z → TauCeti.Oracle.Single.Code.setAnswers A z = some w := by
    intro z w hw
    rw [Set.oracle_apply, Part.mem_some_iff] at hw
    subst hw
    exact TauCeti.Oracle.Single.Code.setAnswers_apply A z
  rcases TauCeti.Oracle.Single.Code.exists_evaln_eq_some_of_mem_eval hσ hn with ⟨k, d, hd, hdo⟩
  exact ⟨k, mem_evalOraclePlainStep_iff.mpr ⟨d, hd, by rw [hdo]⟩⟩

/-- Predicate testing whether a candidate program `p` conflicts with stage `t` on auxiliary input
`y` under oracle `A` and code `c`: `evalOraclePlainStep A c (stageProg t) y t.unpair.1` halts,
`stageProg t` is comparable with `p` under `List.IsPrefix`, and `stageProg t ≠ p`. -/
def OracleStageConflicts (A : Set ℕ) (c : TauCeti.Oracle.Single.Code)
    (p y : List Bool) (t : ℕ) : Prop :=
  (evalOraclePlainStep A c (stageProg t) y t.unpair.1).isSome = true ∧
    (p <+: stageProg t ∨ stageProg t <+: p) ∧ stageProg t ≠ p

/-- Definitional equality unfolding `Computability.OracleStageConflicts`. -/
lemma oracleStageConflicts_def (A : Set ℕ) (c : TauCeti.Oracle.Single.Code)
    (p y : List Bool) (t : ℕ) :
    OracleStageConflicts A c p y t =
      ((evalOraclePlainStep A c (stageProg t) y t.unpair.1).isSome = true ∧
        (p <+: stageProg t ∨ stageProg t <+: p) ∧ stageProg t ≠ p) := by
  rfl

/-- Logical characterization of `Computability.OracleStageConflicts`. -/
@[simp, grind =]
lemma oracleStageConflicts_iff {A : Set ℕ} {c : TauCeti.Oracle.Single.Code}
    {p y : List Bool} {t : ℕ} :
    OracleStageConflicts A c p y t ↔
      (evalOraclePlainStep A c (stageProg t) y t.unpair.1).isSome = true ∧
        (p <+: stageProg t ∨ stageProg t <+: p) ∧ stageProg t ≠ p := by
  rfl

/-- Stage `s` of the conflict-trimmed oracle prefix-free machine associated to `(A, c)`. -/
noncomputable def evalOraclePrefixStage (A : Set ℕ) (c : TauCeti.Oracle.Single.Code)
    (p y : List Bool) (s : ℕ) : Option (List Bool) :=
  @ite _ (stageProg s = p ∧ ∀ t < s, ¬ OracleStageConflicts A c p y t) (Classical.propDecidable _)
    (evalOraclePlainStep A c p y s.unpair.1) none

/-- Definitional equality unfolding `Computability.evalOraclePrefixStage`. -/
lemma evalOraclePrefixStage_def (A : Set ℕ) (c : TauCeti.Oracle.Single.Code)
    (p y : List Bool) (s : ℕ) :
    evalOraclePrefixStage A c p y s =
      @ite _ (stageProg s = p ∧ ∀ t < s, ¬ OracleStageConflicts A c p y t)
        (Classical.propDecidable _) (evalOraclePlainStep A c p y s.unpair.1) none := by
  rfl

/-- Characterization of `evalOraclePrefixStage A c p y s = some x`. -/
@[simp, grind =]
lemma evalOraclePrefixStage_eq_some_iff {A : Set ℕ} {c : TauCeti.Oracle.Single.Code}
    {p y x : List Bool} {s : ℕ} :
    evalOraclePrefixStage A c p y s = some x ↔
      (stageProg s = p ∧ ∀ t < s, ¬ OracleStageConflicts A c p y t) ∧
        evalOraclePlainStep A c p y s.unpair.1 = some x := by
  simp [evalOraclePrefixStage]

/-- Membership characterization for `Computability.evalOraclePrefixStage`. -/
lemma mem_evalOraclePrefixStage_iff {A : Set ℕ} {c : TauCeti.Oracle.Single.Code}
    {p y x : List Bool} {s : ℕ} :
    x ∈ evalOraclePrefixStage A c p y s ↔
      (stageProg s = p ∧ ∀ t < s, ¬ OracleStageConflicts A c p y t) ∧
        x ∈ evalOraclePlainStep A c p y s.unpair.1 := by
  simp only [Option.mem_def, evalOraclePrefixStage_eq_some_iff]

/-- Every output of `evalOraclePrefixStage A c p y s` belongs to `evalOraclePlainCode A c p y`. -/
lemma mem_evalOraclePlainCode_of_mem_evalOraclePrefixStage {A : Set ℕ}
    {c : TauCeti.Oracle.Single.Code} {p y x : List Bool} {s : ℕ}
    (h : x ∈ evalOraclePrefixStage A c p y s) : x ∈ evalOraclePlainCode A c p y :=
  mem_evalOraclePlainCode_of_mem_evalOraclePlainStep (mem_evalOraclePrefixStage_iff.mp h).2

/-- Conflict-trimmed prefix-free evaluation of a single-oracle code `c` relative to `A : Set ℕ`. -/
noncomputable def evalOraclePrefixCode (A : Set ℕ) (c : TauCeti.Oracle.Single.Code)
    (p y : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (evalOraclePrefixStage A c p y)

/-- Definitional equality unfolding `Computability.evalOraclePrefixCode`. -/
lemma evalOraclePrefixCode_def (A : Set ℕ) (c : TauCeti.Oracle.Single.Code) (p y : List Bool) :
    evalOraclePrefixCode A c p y = Nat.rfindOpt (evalOraclePrefixStage A c p y) := by
  rfl

/-- An output `x` belongs to `evalOraclePrefixCode A c p y` iff
`x ∈ evalOraclePrefixStage A c p y s` for some stage `s : ℕ`. -/
lemma mem_evalOraclePrefixCode_iff {A : Set ℕ} {c : TauCeti.Oracle.Single.Code}
    {p y x : List Bool} :
    x ∈ evalOraclePrefixCode A c p y ↔ ∃ s, x ∈ evalOraclePrefixStage A c p y s := by
  refine ⟨Nat.rfindOpt_spec, fun ⟨s, hs⟩ ↦ ?_⟩
  have hdom : (evalOraclePrefixCode A c p y).Dom := Nat.rfindOpt_dom.mpr ⟨s, x, hs⟩
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  rw [Part.mem_unique (mem_evalOraclePlainCode_of_mem_evalOraclePrefixStage hs)
    (mem_evalOraclePlainCode_of_mem_evalOraclePrefixStage hs')]
  exact Part.get_mem hdom

/-- For every oracle `A`, code `c`, and auxiliary input `y`, the halting domain of
`evalOraclePrefixCode A c · y` is prefix-free. -/
lemma isPrefixFree_dom_evalOraclePrefixCode (A : Set ℕ) (c : TauCeti.Oracle.Single.Code)
    (y : List Bool) :
    IsPrefixFree {p : List Bool | (evalOraclePrefixCode A c p y).Dom} := by
  intro p₁ hp₁ p₂ hp₂ hpref
  rcases Part.dom_iff_mem.mp hp₁ with ⟨x₁, hx₁⟩
  rcases Part.dom_iff_mem.mp hp₂ with ⟨x₂, hx₂⟩
  rcases mem_evalOraclePrefixCode_iff.mp hx₁ with ⟨s₁, hs₁⟩
  rcases mem_evalOraclePrefixCode_iff.mp hx₂ with ⟨s₂, hs₂⟩
  rcases mem_evalOraclePrefixStage_iff.mp hs₁ with ⟨hc₁, hs₁⟩
  rcases mem_evalOraclePrefixStage_iff.mp hs₂ with ⟨hc₂, hs₂⟩
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · by_contra hne
    refine hc₂.2 s₁ hlt ⟨?_, Or.inr (hc₁.1.symm ▸ hpref), hc₁.1.symm ▸ hne⟩
    rw [hc₁.1, Option.isSome_iff_exists]
    exact ⟨x₁, hs₁⟩
  · rw [← hc₁.1, ← hc₂.1]
  · by_contra hne
    refine hc₁.2 s₂ hgt ⟨?_, Or.inl (hc₂.1.symm ▸ hpref), hc₂.1.symm ▸ Ne.symm hne⟩
    rw [hc₂.1, Option.isSome_iff_exists]
    exact ⟨x₂, hs₂⟩

/-- If `{p | (evalOraclePlainCode A c p y).Dom}` is already prefix-free, then
`evalOraclePrefixCode A c p y = evalOraclePlainCode A c p y` for all `p`. -/
lemma evalOraclePrefixCode_eq_evalOraclePlainCode {A : Set ℕ} {c : TauCeti.Oracle.Single.Code}
    {y : List Bool} (hpf : IsPrefixFree {p : List Bool | (evalOraclePlainCode A c p y).Dom})
    (p : List Bool) :
    evalOraclePrefixCode A c p y = evalOraclePlainCode A c p y := by
  ext x
  rw [mem_evalOraclePrefixCode_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ mem_evalOraclePlainCode_of_mem_evalOraclePrefixStage hs, fun hx ↦ ?_⟩
  rcases exists_mem_evalOraclePlainStep_of_mem_evalOraclePlainCode hx with ⟨k, hk⟩
  refine ⟨Nat.pair k (encode p),
    mem_evalOraclePrefixStage_iff.mpr ⟨⟨stageProg_pair_encode k p, ?_⟩, ?_⟩⟩
  · rintro t - ⟨hsome, hcomp, hne⟩
    rcases Option.isSome_iff_exists.mp hsome with ⟨x', hx'⟩
    have hx'_mem := mem_evalOraclePlainCode_of_mem_evalOraclePlainStep hx'
    rcases hcomp with h1 | h2
    · exact hne (hpf p hx.fst (stageProg t) hx'_mem.fst h1).symm
    · exact hne (hpf (stageProg t) hx'_mem.fst p hx.fst h2)
  · simpa using hk

private def evalListPlainStep (L : List ℕ) (c : TauCeti.Oracle.Single.Code)
    (p y : List Bool) (k : ℕ) : Option (List Bool) :=
  (TauCeti.Oracle.Single.Code.evaln (fun z ↦ L[z]?) k c (encode (p, y))).map
    fun d ↦ (decode (α := List Bool) d.output).getD []

private lemma primrec_evalListPlainStep :
    Primrec (fun a : (List ℕ × TauCeti.Oracle.Single.Code × List Bool × List Bool) × ℕ ↦
      evalListPlainStep a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) := by
  have hevaln : Primrec
      (fun a : (List ℕ × TauCeti.Oracle.Single.Code × List Bool × List Bool) × ℕ ↦
        TauCeti.Oracle.Single.Code.evaln (fun z ↦ a.1.1[z]?) a.2 a.1.2.1
          (encode (a.1.2.2.1, a.1.2.2.2))) :=
    TauCeti.Oracle.Single.Code.primrec_evaln_list.comp <|
      (Primrec.fst.comp Primrec.fst).pair <|
        Primrec.snd.pair <|
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
            (Primrec.encode.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  exact Primrec.option_map hevaln
    (Primrec.option_getD_default.comp
      (Primrec.decode.comp (TauCeti.Oracle.Single.Code.Halt.primrec_output.comp Primrec.snd))).to₂

private def ListStageConflicts (L : List ℕ) (c : TauCeti.Oracle.Single.Code)
    (p y : List Bool) (t : ℕ) : Prop :=
  (evalListPlainStep L c (stageProg t) y t.unpair.1).isSome = true ∧
    (p <+: stageProg t ∨ stageProg t <+: p) ∧ stageProg t ≠ p

private instance instDecidableListStageConflicts (L : List ℕ) (c : TauCeti.Oracle.Single.Code)
    (p y : List Bool) (t : ℕ) : Decidable (ListStageConflicts L c p y t) := by
  unfold ListStageConflicts
  infer_instance

private lemma primrecPred_listStageConflicts :
    PrimrecPred (fun a : (List ℕ × TauCeti.Oracle.Single.Code × List Bool × List Bool) × ℕ ↦
      ListStageConflicts a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) := by
  have hp : Primrec
      (fun a : (List ℕ × TauCeti.Oracle.Single.Code × List Bool × List Bool) × ℕ ↦
        a.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hprog : Primrec
      (fun a : (List ℕ × TauCeti.Oracle.Single.Code × List Bool × List Bool) × ℕ ↦
        stageProg a.2) :=
    primrec_stageProg.comp Primrec.snd
  have hstep : Primrec
      (fun a : (List ℕ × TauCeti.Oracle.Single.Code × List Bool × List Bool) × ℕ ↦
        evalListPlainStep a.1.1 a.1.2.1 (stageProg a.2) a.1.2.2.2 a.2.unpair.1) :=
    primrec_evalListPlainStep.comp <|
      ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          (hprog.pair
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))).pair
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have hisSome : PrimrecPred
      (fun a : (List ℕ × TauCeti.Oracle.Single.Code × List Bool × List Bool) × ℕ ↦
        (evalListPlainStep a.1.1 a.1.2.1 (stageProg a.2) a.1.2.2.2 a.2.unpair.1).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp hstep) (Primrec.const true)
  exact hisSome.and (((List.primrecRel_isPrefix.comp hp hprog).or
    (List.primrecRel_isPrefix.comp hprog hp)).and (Primrec.eq.comp hprog hp).not)

private def evalListPrefixStage (L : List ℕ) (c : TauCeti.Oracle.Single.Code)
    (p y : List Bool) (s : ℕ) : Option (List Bool) :=
  if stageProg s = p ∧ ∀ t < s, ¬ ListStageConflicts L c p y t then
    evalListPlainStep L c p y s.unpair.1
  else
    none

private lemma primrec_evalListPrefixStage :
    Primrec (fun a : (List ℕ × TauCeti.Oracle.Single.Code × List Bool × List Bool) × ℕ ↦
      evalListPrefixStage a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) := by
  have hp : Primrec
      (fun a : (List ℕ × TauCeti.Oracle.Single.Code × List Bool × List Bool) × ℕ ↦
        a.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hprog : Primrec
      (fun a : (List ℕ × TauCeti.Oracle.Single.Code × List Bool × List Bool) × ℕ ↦
        stageProg a.2) :=
    primrec_stageProg.comp Primrec.snd
  have hnoConflict : PrimrecPred
      (fun a : (List ℕ × TauCeti.Oracle.Single.Code × List Bool × List Bool) × ℕ ↦
        ∀ t < a.2, ¬ ListStageConflicts a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 t) := by
    have hR : PrimrecRel
        (fun t (b : List ℕ × TauCeti.Oracle.Single.Code × List Bool × List Bool) ↦
          ¬ ListStageConflicts b.1 b.2.1 b.2.2.1 b.2.2.2 t) :=
      primrecPred_listStageConflicts.not.comp (Primrec.snd.pair Primrec.fst)
    exact ((PrimrecRel.forall_mem_list hR).comp
      (Primrec.list_range.comp Primrec.snd) Primrec.fst).of_eq fun _ ↦ by simp
  have hstep : Primrec
      (fun a : (List ℕ × TauCeti.Oracle.Single.Code × List Bool × List Bool) × ℕ ↦
        evalListPlainStep a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2.unpair.1) :=
    primrec_evalListPlainStep.comp <|
      Primrec.fst.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  exact Primrec.ite ((Primrec.eq.comp hprog hp).and hnoConflict) hstep (Primrec.const none)

private lemma evalListPlainStep_range_map_of_le (A : Set ℕ) (c : TauCeti.Oracle.Single.Code)
    (p y : List Bool) {k m : ℕ} (hkm : k ≤ m) :
    evalListPlainStep ((List.range m).map (A.indicator 1)) c p y k =
      evalOraclePlainStep A c p y k := by
  simp only [evalListPlainStep, evalOraclePlainStep, setAnswers_eq_some_indicator]
  rw [evaln_range_map_of_le (A.indicator 1) hkm]

private lemma evalListPrefixStage_range_map_of_le (A : Set ℕ) (c : TauCeti.Oracle.Single.Code)
    (p y : List Bool) {s m : ℕ} (hsm : s ≤ m) :
    evalListPrefixStage ((List.range m).map (A.indicator 1)) c p y s =
      evalOraclePrefixStage A c p y s := by
  have hstep : evalListPlainStep ((List.range m).map (A.indicator 1)) c p y s.unpair.1 =
      evalOraclePlainStep A c p y s.unpair.1 :=
    evalListPlainStep_range_map_of_le A c p y ((Nat.unpair_left_le s).trans hsm)
  have hconf : ∀ t < s, ListStageConflicts ((List.range m).map (A.indicator 1)) c p y t ↔
      OracleStageConflicts A c p y t := by
    intro t ht
    have htm : t.unpair.1 ≤ m :=
      (Nat.unpair_left_le t).trans (le_trans (le_of_lt ht) hsm)
    simp only [ListStageConflicts, OracleStageConflicts,
      evalListPlainStep_range_map_of_le A c (stageProg t) y htm]
  have hcond :
      (stageProg s = p ∧ ∀ t < s, ¬ ListStageConflicts ((List.range m).map (A.indicator 1))
        c p y t) ↔
      (stageProg s = p ∧ ∀ t < s, ¬ OracleStageConflicts A c p y t) :=
    and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ not_congr (hconf t ht)
  simp only [evalListPrefixStage, evalOraclePrefixStage, hstep]
  split_ifs with h1 h2 h3
  · rfl
  · exact (h2 (hcond.mp h1)).elim
  · exact (h1 (hcond.mpr h3)).elim
  · rfl

/-- Uniformly in `A : Set ℕ`, there is a single oracle code computing
`evalOraclePrefixCode A c`. -/
theorem exists_code_evalOraclePrefixCode (c : TauCeti.Oracle.Single.Code) :
    ∃ c' : TauCeti.Oracle.Single.Code, ∀ (A : Set ℕ) (p y : List Bool),
      evalOraclePrefixCode A c p y = evalOraclePlainCode A c' p y := by
  have hst : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦
      evalListPrefixStage q.1 c q.2.1.1 q.2.1.2 q.2.2) :=
    primrec_evalListPrefixStage.comp <|
      ((Primrec.fst.pair
        ((Primrec.const c).pair (Primrec.fst.comp Primrec.snd))).pair
        (Primrec.snd.comp Primrec.snd))
  obtain ⟨c', hc'⟩ := exists_code_machine_of_primrec_stage
    (stage := fun L p y s ↦ evalListPrefixStage L c p y s) hst
    (bound := fun _ s ↦ s) Primrec.snd.to₂ .oracle
  refine ⟨c', fun A p y ↦ ?_⟩
  have hA : ∀ z, TauCeti.Oracle.Single.Code.eval A.oracle .oracle z =
      Part.some (A.indicator 1 z) := fun z ↦ by
    rw [TauCeti.Oracle.Single.Code.eval_oracle, Set.oracle_apply]
  have hEq := hc' A (A.indicator 1) hA p y
  rw [evalOraclePlainCode_def, hEq, evalOraclePrefixCode_def]
  congr 1
  funext s
  exact (evalListPrefixStage_range_map_of_le A c p y le_rfl).symm

/-- For every oracle `A : Set ℕ` and code `c`, `evalOraclePrefixCode A c` is an `A`-oracle
prefix-free machine. -/
theorem isOraclePrefixFreeMachine_evalOraclePrefixCode (A : Set ℕ)
    (c : TauCeti.Oracle.Single.Code) :
    IsOraclePrefixFreeMachine A (evalOraclePrefixCode A c) := by
  obtain ⟨c', hc'⟩ := exists_code_evalOraclePrefixCode c
  exact ⟨⟨c', fun p y ↦ hc' A p y⟩, isPrefixFree_dom_evalOraclePrefixCode A c⟩

end OracleMachinesAndStageEnumeration

section UniversalOracleMachine

/-- Universal oracle prefix-free machine $U^A$: parses `u` as $0^e 1 p$ via
`Computability.decodeWithIndex` and evaluates
`evalOraclePrefixCode A (TauCeti.Oracle.Single.Code.ofNatCode e) p y`. -/
noncomputable def univOraclePrefixMachine (A : Set ℕ) (u y : List Bool) : Part (List Bool) :=
  (Part.ofOption (decodeWithIndex u)).bind fun ep ↦
    evalOraclePrefixCode A (TauCeti.Oracle.Single.Code.ofNatCode ep.1) ep.2 y

/-- Definitional equality unfolding `Computability.univOraclePrefixMachine`. -/
lemma univOraclePrefixMachine_def (A : Set ℕ) (u y : List Bool) :
    univOraclePrefixMachine A u y =
      (Part.ofOption (decodeWithIndex u)).bind fun ep ↦
        evalOraclePrefixCode A (TauCeti.Oracle.Single.Code.ofNatCode ep.1) ep.2 y := by
  rfl

/-- Evaluating `univOraclePrefixMachine A` on `encodeWithIndex e p` runs the `e`-th conflict-trimmed
oracle code on `(p, y)`. -/
@[simp, grind =]
lemma univOraclePrefixMachine_encodeWithIndex_nat (A : Set ℕ) (e : ℕ) (p y : List Bool) :
    univOraclePrefixMachine A (encodeWithIndex e p) y =
      evalOraclePrefixCode A (TauCeti.Oracle.Single.Code.ofNatCode e) p y := by
  simp [univOraclePrefixMachine]

/-- Evaluating `univOraclePrefixMachine A` on `encodeWithIndex (encodeCode c) p` runs
`evalOraclePrefixCode A c p y`. -/
@[grind =]
lemma univOraclePrefixMachine_encodeWithIndex (A : Set ℕ) (c : TauCeti.Oracle.Single.Code)
    (p y : List Bool) :
    univOraclePrefixMachine A (encodeWithIndex (TauCeti.Oracle.Single.Code.encodeCode c) p) y =
      evalOraclePrefixCode A c p y := by
  simp [univOraclePrefixMachine, TauCeti.Oracle.Single.Code.ofNatCode_encodeCode]

/-- For every oracle `A : Set ℕ` and auxiliary input `y`, the halting domain of
`univOraclePrefixMachine A · y` is prefix-free. -/
theorem isPrefixFree_dom_univOraclePrefixMachine (A : Set ℕ) (y : List Bool) :
    IsPrefixFree {p : List Bool | (univOraclePrefixMachine A p y).Dom} := by
  intro u₁ hu₁ u₂ hu₂ hpref
  simp only [univOraclePrefixMachine, Set.mem_ofPred_eq, Part.bind_dom] at hu₁ hu₂
  rcases hu₁ with ⟨hopt₁, hdom₁⟩
  rcases hu₂ with ⟨hopt₂, hdom₂⟩
  rcases Option.isSome_iff_exists.mp ((Part.ofOption_dom _).mp hopt₁) with ⟨⟨e₁, p₁⟩, hd₁⟩
  rcases Option.isSome_iff_exists.mp ((Part.ofOption_dom _).mp hopt₂) with ⟨⟨e₂, p₂⟩, hd₂⟩
  have hget₁ : (Part.ofOption (decodeWithIndex u₁)).get hopt₁ = (e₁, p₁) := by
    rw [Part.get_eq_iff_mem]; simp [hd₁]
  have hget₂ : (Part.ofOption (decodeWithIndex u₂)).get hopt₂ = (e₂, p₂) := by
    rw [Part.get_eq_iff_mem]; simp [hd₂]
  rw [hget₁] at hdom₁
  rw [hget₂] at hdom₂
  have hu₁_eq : u₁ = encodeWithIndex e₁ p₁ := decodeWithIndex_eq_some_iff.mp hd₁
  have hu₂_eq : u₂ = encodeWithIndex e₂ p₂ := decodeWithIndex_eq_some_iff.mp hd₂
  rw [hu₁_eq, hu₂_eq] at hpref ⊢
  rcases encodeWithIndex_isPrefix_iff.mp hpref with ⟨rfl, hp_pref⟩
  have hp_eq := isPrefixFree_dom_evalOraclePrefixCode A
    (TauCeti.Oracle.Single.Code.ofNatCode e₁) y p₁ hdom₁ p₂ hdom₂ hp_pref
  rw [hp_eq]

/-- Finite-oracle stage evaluator for `Computability.univOraclePrefixMachine` using a finite oracle
prefix list `L : List ℕ`. -/
def univListPrefixStage (L : List ℕ) (u y : List Bool) (s : ℕ) : Option (List Bool) :=
  (decodeWithIndex u).bind fun ep ↦
    evalListPrefixStage L (TauCeti.Oracle.Single.Code.ofNatCode ep.1) ep.2 y s

/-- `Computability.univListPrefixStage` is primitive recursive in all its arguments. -/
theorem primrec_univListPrefixStage :
    Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦
      univListPrefixStage q.1 q.2.1.1 q.2.1.2 q.2.2) := by
  have hdec : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦
      decodeWithIndex q.2.1.1) :=
    primrec_decodeWithIndex.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hbody : Primrec₂
      (fun (q : List ℕ × (List Bool × List Bool) × ℕ) (ep : ℕ × List Bool) ↦
        evalListPrefixStage q.1 (TauCeti.Oracle.Single.Code.ofNatCode ep.1) ep.2 q.2.1.2 q.2.2) :=
    primrec_evalListPrefixStage.comp <|
      ((Primrec.fst.comp Primrec.fst).pair
        ((primrec_ofNatCode.comp (Primrec.fst.comp Primrec.snd)).pair
          ((Primrec.snd.comp Primrec.snd).pair
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))).pair
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  exact Primrec.option_bind hdec hbody

/-- Stage `s` of the universal oracle prefix-free machine `Computability.univOraclePrefixMachine`
relative to oracle `A : Set ℕ`. -/
noncomputable def univOraclePrefixStage (A : Set ℕ) (u y : List Bool) (s : ℕ) :
    Option (List Bool) :=
  (decodeWithIndex u).bind fun ep ↦
    evalOraclePrefixStage A (TauCeti.Oracle.Single.Code.ofNatCode ep.1) ep.2 y s

/-- Definitional equality unfolding `Computability.univOraclePrefixStage`. -/
lemma univOraclePrefixStage_def (A : Set ℕ) (u y : List Bool) (s : ℕ) :
    univOraclePrefixStage A u y s =
      (decodeWithIndex u).bind fun ep ↦
        evalOraclePrefixStage A (TauCeti.Oracle.Single.Code.ofNatCode ep.1) ep.2 y s := by
  rfl

/-- On any finite oracle prefix of length `m ≥ s`, `univListPrefixStage` agrees with
`univOraclePrefixStage A`. -/
lemma univListPrefixStage_range_map_of_le (A : Set ℕ) (u y : List Bool)
    {s m : ℕ} (hsm : s ≤ m) :
    univListPrefixStage ((List.range m).map (A.indicator 1)) u y s =
      univOraclePrefixStage A u y s := by
  simp only [univListPrefixStage, univOraclePrefixStage]
  cases decodeWithIndex u with
  | none => rfl
  | some ep => exact evalListPrefixStage_range_map_of_le A _ ep.2 y hsm

/-- `univOraclePrefixMachine A u y` equals `Nat.rfindOpt (univOraclePrefixStage A u y)`. -/
lemma univOraclePrefixMachine_eq_rfindOpt (A : Set ℕ) (u y : List Bool) :
    univOraclePrefixMachine A u y = Nat.rfindOpt (univOraclePrefixStage A u y) := by
  simp only [univOraclePrefixMachine, evalOraclePrefixCode_def]
  cases hd : decodeWithIndex u with
  | none =>
    ext x
    simp [univOraclePrefixStage, hd, mem_rfindOpt_iff_min]
  | some ep =>
    have hstage : univOraclePrefixStage A u y =
        evalOraclePrefixStage A (TauCeti.Oracle.Single.Code.ofNatCode ep.1) ep.2 y := by
      funext s
      simp [univOraclePrefixStage, hd]
    rw [hstage]
    simp

/-- Membership characterization for `Computability.univOraclePrefixMachine`: `x` is output on
`(u, y)` iff `x` appears at some stage `s` of `univOraclePrefixStage A u y`. -/
lemma mem_univOraclePrefixMachine_iff {A : Set ℕ} {u y x : List Bool} :
    x ∈ univOraclePrefixMachine A u y ↔ ∃ s, x ∈ univOraclePrefixStage A u y s := by
  simp only [univOraclePrefixMachine, univOraclePrefixStage]
  cases hd : decodeWithIndex u with
  | none => simp
  | some ep =>
    simp [mem_evalOraclePrefixCode_iff]

/-- Any output of `univOraclePrefixStage A u y s` is an output of
`univOraclePrefixMachine A u y`. -/
lemma mem_univOraclePrefixMachine_of_stage {A : Set ℕ} {u y x : List Bool} {s : ℕ}
    (h : x ∈ univOraclePrefixStage A u y s) : x ∈ univOraclePrefixMachine A u y :=
  mem_univOraclePrefixMachine_iff.mpr ⟨s, h⟩

/-- Any program `u` halting at stage `s` of `univOraclePrefixStage A u y s` has the form
`encodeWithIndex e (stageProg s)` for some code index `e : ℕ`. -/
lemma exists_eq_encodeWithIndex_stageProg_of_mem_univOraclePrefixStage
    {A : Set ℕ} {u y x : List Bool} {s : ℕ} (h : x ∈ univOraclePrefixStage A u y s) :
    ∃ e : ℕ, u = encodeWithIndex e (stageProg s) := by
  rw [univOraclePrefixStage_def, Option.mem_def, Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨e, p⟩, hd, hs⟩
  have hprog : stageProg s = p := (evalOraclePrefixStage_eq_some_iff.mp hs).1.1
  exact ⟨e, by rw [decodeWithIndex_eq_some_iff.mp hd, hprog]⟩

/-- Uniformly in `A : Set ℕ`, there is a single oracle code computing
`univOraclePrefixMachine A`. -/
theorem exists_code_univOraclePrefixMachine :
    ∃ c : TauCeti.Oracle.Single.Code, ∀ (A : Set ℕ) (p y : List Bool),
      univOraclePrefixMachine A p y = evalOraclePlainCode A c p y := by
  obtain ⟨c, hc⟩ := exists_code_machine_of_primrec_stage
    (stage := univListPrefixStage) primrec_univListPrefixStage
    (bound := fun _ s ↦ s) Primrec.snd.to₂ .oracle
  refine ⟨c, fun A p y ↦ ?_⟩
  have hA : ∀ z, TauCeti.Oracle.Single.Code.eval A.oracle .oracle z =
      Part.some (A.indicator 1 z) := fun z ↦ by
    rw [TauCeti.Oracle.Single.Code.eval_oracle, Set.oracle_apply]
  rw [evalOraclePlainCode_def, hc A (A.indicator 1) hA p y, univOraclePrefixMachine_eq_rfindOpt]
  congr 1
  funext s
  exact (univListPrefixStage_range_map_of_le A p y le_rfl).symm

/-- For every oracle `A : Set ℕ`, `univOraclePrefixMachine A` is an `A`-oracle prefix-free
machine. -/
theorem isOraclePrefixFreeMachine_univOraclePrefixMachine (A : Set ℕ) :
    IsOraclePrefixFreeMachine A (univOraclePrefixMachine A) := by
  obtain ⟨c, hc⟩ := exists_code_univOraclePrefixMachine
  exact ⟨⟨c, fun p y ↦ hc A p y⟩, isPrefixFree_dom_univOraclePrefixMachine A⟩

/-- Uniform universality of `univOraclePrefixMachine`: for every single-oracle code `c`, there is a
fixed prefix `π` independent of `A` such that whenever `evalOraclePlainCode A c` has prefix-free
halting domains, `univOraclePrefixMachine A (π ++ p) y = evalOraclePlainCode A c p y`. -/
theorem universal_univOraclePrefixMachine (c : TauCeti.Oracle.Single.Code) :
    ∃ π : List Bool, ∀ (A : Set ℕ),
      (∀ y : List Bool, IsPrefixFree {p : List Bool | (evalOraclePlainCode A c p y).Dom}) →
      ∀ p y : List Bool,
        univOraclePrefixMachine A (π ++ p) y = evalOraclePlainCode A c p y := by
  refine ⟨encodeWithIndex (TauCeti.Oracle.Single.Code.encodeCode c) [], fun A hpf p y ↦ ?_⟩
  rw [encodeWithIndex_nil_append, univOraclePrefixMachine_encodeWithIndex,
    evalOraclePrefixCode_eq_evalOraclePlainCode (hpf y)]

/-- Universality of `univOraclePrefixMachine A` over every `A`-oracle prefix-free machine `M`. -/
theorem universal_univOraclePrefixMachine_of_isOraclePrefixFreeMachine {A : Set ℕ}
    {M : List Bool → List Bool →. List Bool} (hM : IsOraclePrefixFreeMachine A M) :
    ∃ π : List Bool, ∀ p y : List Bool, univOraclePrefixMachine A (π ++ p) y = M p y := by
  obtain ⟨c, hc⟩ := hM.isOraclePlainMachine
  obtain ⟨π, hπ⟩ := universal_univOraclePrefixMachine c
  have hpf : ∀ y : List Bool, IsPrefixFree {p : List Bool | (evalOraclePlainCode A c p y).Dom} := by
    intro y
    have hset : {p : List Bool | (evalOraclePlainCode A c p y).Dom} =
        {p : List Bool | (M p y).Dom} := by
      ext p; simp [hc p y]
    rw [hset]
    exact hM.isPrefixFree_dom y
  exact ⟨π, fun p y ↦ by rw [hπ A hpf p y, hc p y]⟩

/-- There is a single oracle code computing `Computability.selfDelimMachine` uniformly across all
oracles `A : Set ℕ`. -/
theorem exists_code_selfDelimMachine :
    ∃ cSD : TauCeti.Oracle.Single.Code, ∀ (A : Set ℕ) (p y : List Bool),
      evalOraclePlainCode A cSD p y = selfDelimMachine p y := by
  obtain ⟨c, hc⟩ := exists_evalPlainCode_eq isPrefixFreeMachine_selfDelimMachine.isPlainMachine
  refine ⟨c.toSingleOracleCode, fun A p y ↦ ?_⟩
  rw [evalOraclePlainCode_def, TauCeti.Oracle.Single.Code.eval_toSingleOracleCode,
    ← evalPlainCode_def, hc]

/-- Every binary word `x` has a halting program on `univOraclePrefixMachine A · y`. -/
theorem exists_univOraclePrefixMachine_eq (A : Set ℕ) (x y : List Bool) :
    ∃ p : List Bool, x ∈ univOraclePrefixMachine A p y := by
  obtain ⟨cSD, hcSD⟩ := exists_code_selfDelimMachine
  obtain ⟨π, hπ⟩ := universal_univOraclePrefixMachine cSD
  have hpf : ∀ y' : List Bool,
      IsPrefixFree {p : List Bool | (evalOraclePlainCode A cSD p y').Dom} := by
    intro y'
    have hset : {p : List Bool | (evalOraclePlainCode A cSD p y').Dom} =
        {p : List Bool | (selfDelimMachine p y').Dom} := by
      ext p; simp [hcSD A p y']
    rw [hset]
    exact isPrefixFreeMachine_selfDelimMachine.isPrefixFree_dom y'
  refine ⟨π ++ selfDelim x, ?_⟩
  rw [hπ A hpf (selfDelim x) y, hcSD A (selfDelim x) y]
  simp

/-- For all `A`, `x`, and `y`, the set of program lengths producing `x` from `y` on
`univOraclePrefixMachine A` is nonempty. -/
lemma exists_len_univOraclePrefixMachine_eq (A : Set ℕ) (x y : List Bool) :
    ∃ n : ℕ, ∃ p : List Bool, p.length = n ∧ x ∈ univOraclePrefixMachine A p y := by
  obtain ⟨p, hp⟩ := exists_univOraclePrefixMachine_eq A x y
  exact ⟨p.length, p, rfl, hp⟩

end UniversalOracleMachine

end Computability
