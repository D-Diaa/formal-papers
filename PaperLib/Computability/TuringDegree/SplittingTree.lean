module

public import PaperLib.Computability.TuringDegree.JumpInversion

import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Recursion
import TauCeti.Data.PFun.Basic

/-!
# Binary Splitting Trees and Spector Splitting Subtrees

Formalizes order- and branching-preserving binary splitting trees `T : 2^{<ω} → 2^{<ω}`,
infinite paths `T.pathAt r`, uniform and bidirectional Turing reductions relative to
`T.treeGraph`, cone subtrees, `IsSubtreeOf`, and Spector's bounded `e`-splitting dichotomy
(`splitsAtBool`, non-`e`-splitting computation, `eSplitSubtree`, and primitive recursive code
transformers `coneCode` and `eSplitCode`) under standard Lean axioms, following M. Lerman,
*Degrees of Unsolvability*, Springer, 1983, Chapter V.

## Formalization notes

None.
-/

public section

open scoped Computability
open Encodable Denumerable TauCeti.Oracle.Single

namespace TuringDegree

private theorem prefix_or_prefix_of_prefix {α : Type*} {u₀ u₁ w : List α}
    (h₀ : u₀ <+: w) (h₁ : u₁ <+: w) : u₀ <+: u₁ ∨ u₁ <+: u₀ := by
  induction u₀ generalizing u₁ w with
  | nil => exact .inl List.nil_prefix
  | cons a u₀ ih =>
    rcases u₁ with _ | ⟨b, u₁⟩; · exact .inr List.nil_prefix
    rcases w with _ | ⟨c, w⟩; · obtain ⟨_, hw⟩ := h₀; simp at hw
    obtain ⟨rfl, h₀'⟩ := List.cons_prefix_cons.mp h₀
    obtain ⟨rfl, h₁'⟩ := List.cons_prefix_cons.mp h₁
    exact (ih h₀' h₁').imp (List.cons_prefix_cons.mpr ⟨rfl, ·⟩)
      (List.cons_prefix_cons.mpr ⟨rfl, ·⟩)

private theorem prefix_or_prefix_or_split {α : Type*} (σ τ : List α) :
    σ <+: τ ∨ τ <+: σ ∨ ∃ (ρ : List α) (b₀ b₁ : α) (r₀ r₁ : List α),
      b₀ ≠ b₁ ∧ σ = ρ ++ b₀ :: r₀ ∧ τ = ρ ++ b₁ :: r₁ := by
  induction σ generalizing τ with
  | nil => exact .inl List.nil_prefix
  | cons a σ ih =>
    rcases τ with _ | ⟨b, τ⟩; · exact .inr (.inl List.nil_prefix)
    by_cases hab : a = b
    · subst hab; rcases ih τ with h | h | ⟨ρ, b₀, b₁, r₀, r₁, hne, rfl, rfl⟩
      · exact .inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      · exact .inr (.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
      · exact .inr (.inr ⟨a :: ρ, b₀, b₁, r₀, r₁, hne, rfl, rfl⟩)
    · exact .inr (.inr ⟨[], a, b, σ, τ, hab, rfl, rfl⟩)

private theorem oraclePrefix_succ_eq_append (X : Set ℕ) (n : ℕ) :
    X.oraclePrefix (n + 1) = X.oraclePrefix n ++ [X.memBool n] := by
  simp [Set.oraclePrefix_def, List.range_succ]

private theorem prefix_or_prefix_of_extendsOraclePrefix {u₀ u₁ : List Bool} {P : Set ℕ}
    (h₀ : Set.ExtendsOraclePrefix u₀ P) (h₁ : Set.ExtendsOraclePrefix u₁ P) :
    u₀ <+: u₁ ∨ u₁ <+: u₀ :=
  prefix_or_prefix_of_prefix (h₀.isPrefix_oraclePrefix (Nat.le_max_left u₀.length u₁.length))
    (h₁.isPrefix_oraclePrefix (Nat.le_max_right u₀.length u₁.length))

private theorem primrec_bool_toNat : Primrec Bool.toNat :=
  (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b ↦ by cases b <;> rfl

private theorem primrec_evaln_boolList : Primrec (fun p : List Bool × ℕ × Code × ℕ ↦
    Code.evaln (fun z ↦ (p.1.map Bool.toNat)[z]?) p.2.1 p.2.2.1 p.2.2.2) :=
  Code.primrec_evaln_list.comp <| Primrec.pair
    (Primrec.list_map Primrec.fst (primrec_bool_toNat.comp Primrec.snd).to₂) Primrec.snd

private theorem primrec_halt_output_getD :
    Primrec (fun r : Option Code.Halt ↦ (r.map Code.Halt.output).getD 0) :=
  Primrec.option_getD.comp
    (Primrec.option_map Primrec.id (Code.Halt.primrec_output.comp Primrec.snd).to₂)
    (Primrec.const 0)

private theorem primrec_decide_isPrefix :
    Primrec (fun q : List Bool × List Bool ↦ decide (q.1 <+: q.2)) :=
  ((Primrec.eq (α := List Bool)).decide.comp Primrec.fst
    (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)).of_eq
    fun ⟨u₀, u₁⟩ ↦ by simp [List.prefix_iff_eq_take]

private theorem computableIn_find {α : Type*} [Primcodable α] [Inhabited α] {O : Set (ℕ →. ℕ)}
    {P : α → ℕ → Bool} (hP : ComputableIn₂ O P) (hEx : ∀ a, ∃ q, P a q = true) :
    ComputableIn O (fun a : α ↦ Nat.find (hEx a)) := by
  let decA (n : ℕ) : α := (decode (α := α) n).getD default
  have hdec : Primrec decA := Primrec.option_getD.comp Primrec.decode (Primrec.const default)
  have hmat : ComputableIn₂ O (fun (n : ℕ) (q : ℕ) ↦ cond (P (decA n) q) 0 1) :=
    (Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1)).computableIn.comp
      (hP.comp (ComputableIn.pair (hdec.computableIn.comp ComputableIn.fst) ComputableIn.snd))
  have hrfind : Nat.RecursiveIn O (fun n : ℕ ↦ Nat.rfind fun q ↦ Part.some (P (decA n) q)) :=
    (ComputableIn₂.iff_nat.mp hmat).rfind.of_eq fun n ↦ by
      congr 1; funext q; simp only [Nat.unpair_pair, Part.map_eq_map, Part.map_some]
      cases P (decA n) q <;> rfl
  have hnat : ComputableIn O (fun n : ℕ ↦ Nat.find (hEx (decA n))) :=
    RecursiveIn.iff_nat.mpr <| hrfind.of_eq fun n ↦ Part.eq_some_iff.mpr <| Nat.mem_rfind.mpr
      ⟨Part.mem_some_iff.mpr (Nat.find_spec (hEx (decA n))).symm, fun {_} hlt ↦
        Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (hEx (decA n)) hlt)).symm⟩
  have ha (a : α) : decA (encode a) = a := by simp [decA, Encodable.encodek]
  exact (hnat.comp Primrec.encode.computableIn).of_eq fun a ↦ by
    dsimp only [Function.comp_apply]; simp only [ha]

/-- An order- and branching-preserving binary **splitting tree** `T : 2^{<ω} → 2^{<ω}` on finite
Boolean strings: each immediate child strictly extends `T σ`, and the two immediate children
`T (σ ++ [false])` and `T (σ ++ [true])` are prefix-incomparable. -/
@[ext] structure SplittingTree where
  /-- Underlying node map `2^{<ω} → 2^{<ω}` on finite binary strings. -/
  toFun : List Bool → List Bool
  /-- Every immediate child `σ ++ [b]` maps to a proper prefix extension of `toFun σ`. -/
  prefix_append_singleton : ∀ (σ : List Bool) (b : Bool),
    toFun σ <+: toFun (σ ++ [b]) ∧ (toFun σ).length < (toFun (σ ++ [b])).length
  /-- The two immediate children `σ ++ [false]` and `σ ++ [true]` have incomparable images. -/
  incomparable_children : ∀ σ : List Bool,
    ¬ (toFun (σ ++ [false]) <+: toFun (σ ++ [true])) ∧
      ¬ (toFun (σ ++ [true]) <+: toFun (σ ++ [false]))

namespace SplittingTree

/-- Coercion of a binary splitting tree to its underlying map `List Bool → List Bool`. -/
instance instCoeFun : CoeFun SplittingTree (fun _ ↦ List Bool → List Bool) := ⟨toFun⟩

@[simp] theorem coe_mk (f : List Bool → List Bool) (h₁ h₂) :
    ((⟨f, h₁, h₂⟩ : SplittingTree) : List Bool → List Bool) = f := by rfl

theorem prefix_append_left (T : SplittingTree) (σ τ : List Bool) : T σ <+: T (σ ++ τ) := by
  induction τ using List.reverseRecOn with
  | nil => simp
  | append_singleton τ b ih =>
    rw [← List.append_assoc]; exact ih.trans (T.prefix_append_singleton (σ ++ τ) b).1

theorem length_nil_add_length_le (T : SplittingTree) (σ : List Bool) :
    (T []).length + σ.length ≤ (T σ).length := by
  induction σ using List.reverseRecOn with
  | nil => simp
  | append_singleton σ b ih =>
    have hlt := (T.prefix_append_singleton σ b).2
    simp only [List.length_append] at *; simp; omega

theorem length_le_length_apply (T : SplittingTree) (σ : List Bool) : σ.length ≤ (T σ).length := by
  have h := T.length_nil_add_length_le σ; omega

theorem length_lt_of_prefix_ne (T : SplittingTree) {σ τ : List Bool}
    (hpre : σ <+: τ) (hne : σ ≠ τ) : (T σ).length < (T τ).length := by
  obtain ⟨δ, rfl⟩ := hpre; rcases δ with _ | ⟨b, rest⟩
  · exact absurd (List.append_nil σ).symm hne
  · have h : (σ ++ [b]) ++ rest = σ ++ b :: rest := by simp
    exact (T.prefix_append_singleton σ b).2.trans_le
      (h ▸ (T.prefix_append_left (σ ++ [b]) rest).length_le)

/-- Every binary splitting tree is an order embedding with respect to `List.IsPrefix` (`<+:`). -/
@[simp, grind =] theorem prefix_iff (T : SplittingTree) {σ τ : List Bool} :
    T σ <+: T τ ↔ σ <+: τ := by
  refine ⟨fun hT ↦ ?_, fun ⟨δ, hδ⟩ ↦ hδ ▸ T.prefix_append_left σ δ⟩
  rcases prefix_or_prefix_or_split σ τ with h | h | ⟨ρ, b₀, b₁, r₀, r₁, hne, rfl, rfl⟩
  · exact h
  · exact if heq : τ = σ then heq ▸ List.prefix_rfl
      else absurd hT.length_le (not_le_of_gt (T.length_lt_of_prefix_ne h heq))
  · have h₀ : T (ρ ++ [b₀]) <+: T (ρ ++ b₁ :: r₁) :=
      ((show (ρ ++ [b₀]) ++ r₀ = ρ ++ b₀ :: r₀ by simp) ▸
        T.prefix_append_left (ρ ++ [b₀]) r₀).trans hT
    have h₁ : T (ρ ++ [b₁]) <+: T (ρ ++ b₁ :: r₁) :=
      (show (ρ ++ [b₁]) ++ r₁ = ρ ++ b₁ :: r₁ by simp) ▸ T.prefix_append_left (ρ ++ [b₁]) r₁
    have hcmp := prefix_or_prefix_of_prefix h₀ h₁
    cases b₀ <;> cases b₁
    · exact absurd rfl hne
    · exact (hcmp.elim (T.incomparable_children ρ).1 (T.incomparable_children ρ).2).elim
    · exact (hcmp.elim (T.incomparable_children ρ).2 (T.incomparable_children ρ).1).elim
    · exact absurd rfl hne

theorem apply_injective (T : SplittingTree) : Function.Injective T := fun _ _ h ↦
  let h₁ := T.prefix_iff.mp (h ▸ List.prefix_rfl)
  let h₂ := T.prefix_iff.mp (h.symm ▸ List.prefix_rfl)
  h₁.eq_of_length (le_antisymm h₁.length_le h₂.length_le)

@[simp, grind =] theorem apply_inj (T : SplittingTree) {σ τ : List Bool} : T σ = T τ ↔ σ = τ :=
  T.apply_injective.eq_iff

private def ofStepAux (step : List Bool → List Bool → Bool → List Bool) :
    List Bool → List Bool → List Bool → List Bool
  | _, u, [] => u
  | acc, u, b :: rest => ofStepAux step (acc ++ [b]) (step acc u b) rest

private theorem ofStepAux_append_singleton (step : List Bool → List Bool → Bool → List Bool)
    (acc u σ : List Bool) (b : Bool) :
    ofStepAux step acc u (σ ++ [b]) = step (acc ++ σ) (ofStepAux step acc u σ) b := by
  induction σ generalizing acc u with
  | nil => simp [ofStepAux]
  | cons a σ ih => simp [ofStepAux, ih, List.append_assoc]

/-- Constructs a binary splitting tree recursively from `root` and child-extension `step`. -/
def ofStep (root : List Bool) (step : List Bool → List Bool → Bool → List Bool)
    (hpref : ∀ (σ u : List Bool) (b : Bool), u <+: step σ u b ∧ u.length < (step σ u b).length)
    (hincomp : ∀ σ u : List Bool,
      ¬ (step σ u false <+: step σ u true) ∧ ¬ (step σ u true <+: step σ u false)) :
    SplittingTree where
  toFun σ := ofStepAux step [] root σ
  prefix_append_singleton σ b := by
    simp only [ofStepAux_append_singleton, List.nil_append]; exact hpref σ _ b
  incomparable_children σ := by
    simp only [ofStepAux_append_singleton, List.nil_append]; exact hincomp σ _

@[simp, grind =] theorem ofStep_nil (root : List Bool)
    (step : List Bool → List Bool → Bool → List Bool) (hpref hincomp) :
    ofStep root step hpref hincomp [] = root := by rfl

@[simp, grind =] theorem ofStep_append_singleton (root : List Bool)
    (step : List Bool → List Bool → Bool → List Bool) (hpref hincomp) (σ : List Bool) (b : Bool) :
    ofStep root step hpref hincomp (σ ++ [b]) = step σ (ofStep root step hpref hincomp σ) b := by
  change ofStepAux step [] root (σ ++ [b]) = _
  rw [ofStepAux_append_singleton, List.nil_append]; rfl

theorem computableIn_ofStep {O : Set (ℕ →. ℕ)} (root : List Bool)
    (step : List Bool → List Bool → Bool → List Bool) (hpref hincomp)
    (hstep : ComputableIn O (fun p : List Bool × List Bool × Bool ↦ step p.1 p.2.1 p.2.2)) :
    ComputableIn O (ofStep root step hpref hincomp).toFun := by
  let Q := List Bool × (ℕ × (List Bool × List Bool))
  let recStep (σ : List Bool) (kp : ℕ × (List Bool × List Bool)) : List Bool × List Bool :=
    (kp.2.1 ++ [σ.getD kp.1 false], step kp.2.1 kp.2.2 (σ.getD kp.1 false))
  have hb : ComputableIn O (fun q : Q ↦ q.1.getD q.2.1 false) :=
    ((Primrec.list_getD false).comp Primrec.fst (Primrec.fst.comp Primrec.snd)).computableIn
  have hp1 : ComputableIn O (fun q : Q ↦ q.2.2.1) :=
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).computableIn
  have hp2 : ComputableIn O (fun q : Q ↦ q.2.2.2) :=
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).computableIn
  have hrecStep : ComputableIn₂ O recStep := ComputableIn.pair
    (Primrec.list_concat.computableIn.comp (ComputableIn.pair hp1 hb))
    (hstep.comp (ComputableIn.pair hp1 (ComputableIn.pair hp2 hb)))
  refine (Primrec.snd.computableIn.comp <| ComputableIn.nat_rec
    Primrec.list_length.computableIn (ComputableIn.const ([], root)) hrecStep).of_eq
    fun σ ↦ congrArg Part.some ?_
  suffices ∀ k ≤ σ.length, Nat.rec (motive := fun _ ↦ List Bool × List Bool) ([], root)
      (fun j p ↦ recStep σ (j, p)) k = (σ.take k, ofStep root step hpref hincomp (σ.take k)) by
    simpa only [List.take_length] using congrArg Prod.snd (this σ.length le_rfl)
  intro k hk; induction k with
  | zero => rfl
  | succ k ih =>
    have hklt : k < σ.length := Nat.lt_of_succ_le hk
    change recStep σ (k, Nat.rec ([], root) (fun j p ↦ recStep σ (j, p)) k) = _
    rw [ih hklt.le]; dsimp only [recStep]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some,
      List.take_succ_eq_append_getElem hklt, ofStep_append_singleton]

/-- The canonical identity splitting tree `σ ↦ σ`. -/
def id : SplittingTree where
  toFun := _root_.id
  prefix_append_singleton σ b := ⟨List.prefix_append σ [b], by simp⟩
  incomparable_children σ := by
    have hne (b₀ b₁ : Bool) (h : σ ++ [b₀] <+: σ ++ [b₁]) : b₀ = b₁ := by
      simpa using h.getElem (show σ.length < (σ ++ [b₀]).length by simp)
    exact ⟨fun h ↦ Bool.false_ne_true (hne false true h),
      fun h ↦ Bool.false_ne_true (hne true false h).symm⟩

@[simp, grind =] theorem id_apply (σ : List Bool) : SplittingTree.id σ = σ := by rfl

theorem computable_id : Computable SplittingTree.id.toFun := Computable.id

/-- The base oracle-encoding splitting tree for `X : Set ℕ`, interleaving `X.memBool` at even
coordinates with branch bits of `σ` at odd coordinates. -/
noncomputable def encodeOracle (X : Set ℕ) : SplittingTree :=
  ofStep [] (fun σ u b ↦ u ++ [X.memBool σ.length, b])
    (fun _ u _ ↦ ⟨List.prefix_append u _, by simp⟩) fun σ u ↦ by
      have hne (b₀ b₁ : Bool)
          (h : u ++ [X.memBool σ.length, b₀] <+: u ++ [X.memBool σ.length, b₁]) : b₀ = b₁ := by
        simpa [List.getElem_append_right] using
          h.getElem (show u.length + 1 < (u ++ [X.memBool σ.length, b₀]).length by simp)
      exact ⟨fun h ↦ Bool.false_ne_true (hne false true h),
        fun h ↦ Bool.false_ne_true (hne true false h).symm⟩

@[simp, grind =] theorem encodeOracle_nil (X : Set ℕ) : encodeOracle X [] = [] := by rfl

@[simp, grind =] theorem encodeOracle_append_singleton (X : Set ℕ) (σ : List Bool) (b : Bool) :
    encodeOracle X (σ ++ [b]) = encodeOracle X σ ++ [X.memBool σ.length, b] :=
  ofStep_append_singleton _ _ _ _ σ b

@[simp, grind =] theorem length_encodeOracle (X : Set ℕ) (σ : List Bool) :
    (encodeOracle X σ).length = 2 * σ.length := by
  induction σ using List.reverseRecOn with
  | nil => simp
  | append_singleton σ b ih => simp [ih]; omega

private theorem getElem?_encodeOracle_two_mul (X : Set ℕ) (σ : List Bool) {k : ℕ}
    (hk : k < σ.length) : (encodeOracle X σ)[2 * k]? = some (X.memBool k) := by
  induction σ using List.reverseRecOn with
  | nil => simp at hk
  | append_singleton σ b ih =>
    have hlen := length_encodeOracle X σ; simp only [List.length_append] at hk
    simp only [encodeOracle_append_singleton]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · rw [List.getElem?_append_left (by omega)]; exact ih hlt
    · rw [List.getElem?_append_right (by omega)]
      have h0 : 2 * σ.length - (encodeOracle X σ).length = 0 := by omega
      rw [h0]; rfl

private theorem getElem?_encodeOracle_two_mul_add_one (X : Set ℕ) (σ : List Bool) {k : ℕ}
    (hk : k < σ.length) : (encodeOracle X σ)[2 * k + 1]? = σ[k]? := by
  induction σ using List.reverseRecOn with
  | nil => simp at hk
  | append_singleton σ b ih =>
    have hlen := length_encodeOracle X σ; simp only [List.length_append] at hk
    simp only [encodeOracle_append_singleton]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left hlt]; exact ih hlt
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right le_rfl]
      have h1 : 2 * σ.length + 1 - (encodeOracle X σ).length = 1 := by omega
      rw [h1, Nat.sub_self]; rfl

@[simp, grind =] theorem getElem_encodeOracle_two_mul (X : Set ℕ) (σ : List Bool) (k : ℕ)
    (hk : 2 * k < (encodeOracle X σ).length) : (encodeOracle X σ)[2 * k] = X.memBool k := by
  have h := getElem?_encodeOracle_two_mul X σ (by simp at hk; omega)
  rwa [List.getElem?_eq_getElem hk, Option.some.injEq] at h

@[simp, grind =] theorem getElem_encodeOracle_two_mul_add_one (X : Set ℕ) (σ : List Bool) (k : ℕ)
    (hk : 2 * k + 1 < (encodeOracle X σ).length) :
    (encodeOracle X σ)[2 * k + 1] = σ[k]'(by simp at hk; omega) := by
  have hk' : k < σ.length := by simp at hk; omega
  have h := getElem?_encodeOracle_two_mul_add_one X σ hk'
  rwa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', Option.some.injEq] at h

theorem computableIn_encodeOracle (X : Set ℕ) :
    ComputableIn {X.oracle} (encodeOracle X).toFun := by
  refine computableIn_ofStep [] _ _ _ ?_
  let P := List Bool × List Bool × Bool
  have hmem : ComputableIn {X.oracle} (fun p : P ↦ X.memBool p.1.length) :=
    X.computableIn_memBool.comp (Primrec.list_length.comp Primrec.fst).computableIn
  exact (Primrec.list_concat.computableIn.comp <| ComputableIn.pair
    (Primrec.list_concat.computableIn.comp
      (ComputableIn.pair (Primrec.fst.comp Primrec.snd).computableIn hmem))
    (Primrec.snd.comp Primrec.snd).computableIn).of_eq fun ⟨_, _, _⟩ ↦
    congrArg Part.some (by simp)

/-- The infinite path `T.pathAt r : Set ℕ` through `T` determined by branch real `r : Set ℕ`. -/
noncomputable def pathAt (T : SplittingTree) (r : Set ℕ) : Set ℕ :=
  {k : ℕ | (T (r.oraclePrefix (k + 1)))[k]? = some true}

theorem pathAt_def (T : SplittingTree) (r : Set ℕ) :
    T.pathAt r = {k : ℕ | (T (r.oraclePrefix (k + 1)))[k]? = some true} := by rfl

@[simp, grind =] theorem mem_pathAt_iff {T : SplittingTree} {r : Set ℕ} {k : ℕ} :
    k ∈ T.pathAt r ↔ (T (r.oraclePrefix (k + 1)))[k]? = some true := by rfl

theorem extendsOraclePrefix_apply_oraclePrefix (T : SplittingTree) (r : Set ℕ) (n : ℕ) :
    Set.ExtendsOraclePrefix (T (r.oraclePrefix n)) (T.pathAt r) := by
  rw [Set.extendsOraclePrefix_iff]; intro k hk
  have hk1 : k < (T (r.oraclePrefix (k + 1))).length := by
    have hle := T.length_le_length_apply (r.oraclePrefix (k + 1)); simp at hle; omega
  rw [mem_pathAt_iff, List.getElem?_eq_getElem hk1, Option.some.injEq]
  rcases le_total (k + 1) n with hle | hle
  · exact ((T.prefix_iff.mpr <| (r.extendsOraclePrefix_oraclePrefix (k + 1)).isPrefix_oraclePrefix
      (by simpa using hle)).getElem hk1) ▸ Iff.rfl
  · exact ((T.prefix_iff.mpr <| (r.extendsOraclePrefix_oraclePrefix n).isPrefix_oraclePrefix
      (by simpa using hle)).getElem hk) ▸ Iff.rfl

/-- The path map `T.pathAt : Set ℕ → Set ℕ` of any binary splitting tree is injective. -/
theorem pathAt_injective (T : SplittingTree) : Function.Injective T.pathAt := by
  classical
  intro r₀ r₁ heq; by_contra hne
  have hex : ∃ n : ℕ, r₀.memBool n ≠ r₁.memBool n := by
    by_contra hall; push Not at hall; apply hne; ext n
    rw [← Set.memBool_eq_true_iff, hall n, Set.memBool_eq_true_iff]
  let n := Nat.find hex
  have hn_ne : r₀.memBool n ≠ r₁.memBool n := Nat.find_spec hex
  have hpre_eq : r₀.oraclePrefix n = r₁.oraclePrefix n :=
    List.ext_getElem (by simp) fun j hj₀ _ ↦ by
      simp only [Set.length_oraclePrefix] at hj₀
      simp only [Set.getElem_oraclePrefix]; exact not_ne_iff.mp (Nat.find_min hex hj₀)
  set σ := r₀.oraclePrefix n
  have h₀ : Set.ExtendsOraclePrefix (T (σ ++ [r₀.memBool n])) (T.pathAt r₀) := by
    simpa [σ, oraclePrefix_succ_eq_append] using
      T.extendsOraclePrefix_apply_oraclePrefix r₀ (n + 1)
  have h₁ : Set.ExtendsOraclePrefix (T (σ ++ [r₁.memBool n])) (T.pathAt r₀) := by
    rw [heq]; simpa [σ, hpre_eq, oraclePrefix_succ_eq_append] using
      T.extendsOraclePrefix_apply_oraclePrefix r₁ (n + 1)
  have hcmp := prefix_or_prefix_of_extendsOraclePrefix h₀ h₁
  cases hb₀ : r₀.memBool n <;> cases hb₁ : r₁.memBool n
  · exact hn_ne (hb₀.trans hb₁.symm)
  · rw [hb₀, hb₁] at hcmp
    exact hcmp.elim (T.incomparable_children σ).1 (T.incomparable_children σ).2
  · rw [hb₀, hb₁] at hcmp
    exact hcmp.elim (T.incomparable_children σ).2 (T.incomparable_children σ).1
  · exact hn_ne (hb₀.trans hb₁.symm)

@[simp, grind =] theorem pathAt_inj (T : SplittingTree) {r₀ r₁ : Set ℕ} :
    T.pathAt r₀ = T.pathAt r₁ ↔ r₀ = r₁ := T.pathAt_injective.eq_iff

@[simp] theorem pathAt_encodeOracle_eq_turingJoin (X r : Set ℕ) :
    (encodeOracle X).pathAt r = X.turingJoin r := by
  ext m; obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · have hk : 2 * k < (encodeOracle X (r.oraclePrefix (k + 1))).length := by simp
    rw [Set.extendsOraclePrefix_iff.mp
      ((encodeOracle X).extendsOraclePrefix_apply_oraclePrefix r (k + 1)) (2 * k) hk,
      getElem_encodeOracle_two_mul, Set.memBool_eq_true_iff, Set.two_mul_mem_turingJoin]
  · have hk : 2 * k + 1 < (encodeOracle X (r.oraclePrefix (k + 1))).length := by simp; omega
    rw [Set.extendsOraclePrefix_iff.mp
      ((encodeOracle X).extendsOraclePrefix_apply_oraclePrefix r (k + 1)) (2 * k + 1) hk,
      getElem_encodeOracle_two_mul_add_one, Set.getElem_oraclePrefix, Set.memBool_eq_true_iff,
      Set.two_mul_add_one_mem_turingJoin]

@[grind =] theorem two_mul_mem_pathAt_encodeOracle_iff (X r : Set ℕ) (k : ℕ) :
    2 * k ∈ (encodeOracle X).pathAt r ↔ k ∈ X := by simp [pathAt_encodeOracle_eq_turingJoin]

@[grind =] theorem two_mul_add_one_mem_pathAt_encodeOracle_iff (X r : Set ℕ) (k : ℕ) :
    2 * k + 1 ∈ (encodeOracle X).pathAt r ↔ k ∈ r := by simp [pathAt_encodeOracle_eq_turingJoin]

theorem oracle_turingReducible_pathAt_encodeOracle (X r : Set ℕ) :
    X.oracle ≤ᵀ ((encodeOracle X).pathAt r).oracle := by
  rw [pathAt_encodeOracle_eq_turingJoin]; exact Set.oracle_turingReducible_turingJoin_left X r

/-- Set-valued function graph of `T` under canonical binary-string coding `List.ofNatBool`. -/
def treeGraph (T : SplittingTree) : Set ℕ :=
  Set.funGraph fun n ↦ encode (T (List.ofNatBool n))

theorem treeGraph_def (T : SplittingTree) :
    T.treeGraph = Set.funGraph fun n ↦ encode (T (List.ofNatBool n)) := by rfl

@[simp, grind =] theorem pair_mem_treeGraph_iff (T : SplittingTree) (n y : ℕ) :
    Nat.pair n y ∈ T.treeGraph ↔ y = encode (T (List.ofNatBool n)) := Set.pair_mem_funGraph _ n y

theorem computableIn_iff_treeGraph_turingReducible {T : SplittingTree} {O : ℕ →. ℕ} :
    ComputableIn {O} T.toFun ↔ T.treeGraph.oracle ≤ᵀ O := by
  let g (n : ℕ) : ℕ := encode (T (List.ofNatBool n))
  refine ⟨fun hT ↦ (Set.oracle_funGraph_turingReducible g).trans
    (Primrec.encode.computableIn.comp (hT.comp Primrec.list_ofNatBool.computableIn)), fun hG ↦ ?_⟩
  have hg : ComputableIn {O} g := (Set.turingReducible_oracle_funGraph g).trans hG
  exact (Primrec.list_ofNatBool.computableIn.comp (hg.comp Primrec.encode.computableIn)).of_eq
    fun σ ↦ congrArg Part.some (by simp [g])

theorem computableIn_oracle_iff_treeGraph_turingReducible {T : SplittingTree} {A : Set ℕ} :
    ComputableIn {A.oracle} T.toFun ↔ T.treeGraph.oracle ≤ᵀ A.oracle :=
  computableIn_iff_treeGraph_turingReducible

private theorem eval_comp_some {O : ℕ →. ℕ} {cf cg : Code} {x a : ℕ}
    (hg : Code.eval O cg x = Part.some a) :
    Code.eval O (Code.comp cf cg) x = Code.eval O cf a := by
  rw [Code.eval_comp, hg]; exact Part.bind_some a _

private theorem exists_code_of_primrec {g : ℕ → ℕ} (hg : Primrec g) :
    ∃ c : Code, ∀ O n, Code.eval O c n = Part.some (g n) :=
  (Code.exists_forall_eval_eq_of_partrec (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hg))).imp
    fun _ h O n ↦ by simp [h O]

private theorem exists_code_evenOraclePrefix :
    ∃ ca : Code, ∀ (O : ℕ → ℕ) (a k : ℕ), Code.eval (O : ℕ →. ℕ) ca (Nat.pair a k) =
      Part.some (encode ((List.range k).map fun i ↦ O (2 * i) == 1)) := by
  obtain ⟨c0, hc0⟩ := exists_code_of_primrec (Primrec.const (encode ([] : List Bool)))
  obtain ⟨cdbl, hcdbl⟩ := exists_code_of_primrec (g := fun m : ℕ ↦ 2 * m.unpair.2.unpair.1)
    (Primrec.nat_double.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp .unpair))))
  obtain ⟨cs, hcs⟩ := exists_code_of_primrec
    (g := fun m : ℕ ↦ encode (List.ofNatBool m.unpair.1 ++ [m.unpair.2 == 1]))
    (Primrec.encode.comp <| Primrec.list_concat.comp
      (Primrec.list_ofNatBool.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.beq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 1)))
  refine ⟨Code.prec c0 (Code.comp cs (Code.pair (Code.comp Code.right Code.right)
    (Code.comp Code.oracle cdbl))), fun O a k ↦ ?_⟩
  induction k with
  | zero => simp [hc0]
  | succ k ih =>
    let ek := encode ((List.range k).map fun i ↦ O (2 * i) == 1)
    rw [Code.eval_prec_succ, ih]; refine (Part.bind_some ek _).trans ?_
    have hq : Code.eval (O : ℕ →. ℕ) (Code.pair (Code.comp Code.right Code.right)
        (Code.comp Code.oracle cdbl)) (Nat.pair a (Nat.pair k ek)) =
        Part.some (Nat.pair ek (O (2 * k))) := by
      rw [Code.eval_pair, eval_comp_some (hcdbl _ _)]; simp [Seq.seq]
    rw [eval_comp_some hq, hcs]; simp [ek, List.range_succ]

private theorem exists_code_oddGraphLookup :
    ∃ clook : Code, ∀ (A : Set ℕ) (g : ℕ → ℕ) (x : ℕ),
      Code.eval (A.turingJoin (Set.funGraph g)).oracle clook x = Part.some (g x) := by
  obtain ⟨cq, hcq⟩ := exists_code_of_primrec (g := fun m ↦ 2 * Nat.pair m.unpair.1 m.unpair.2 + 1)
    (Primrec.nat_double_succ.comp (Primrec₂.natPair.comp
      (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)))
  obtain ⟨cinv, hcinv⟩ := exists_code_of_primrec (g := fun v : ℕ ↦ 1 - v)
    (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)
  let ctest := Code.comp cinv (Code.comp Code.oracle cq)
  refine ⟨Code.comp (Code.rfind' ctest) (Code.pair (Code.pair Code.left Code.right) Code.zero),
    fun A g x ↦ ?_⟩
  let J := A.turingJoin (Set.funGraph g)
  have htest (y : ℕ) : Code.eval J.oracle ctest (Nat.pair x y) =
      Part.some (1 - J.indicator (1 : ℕ → ℕ) (2 * Nat.pair x y + 1)) := by
    have ho : Code.eval J.oracle (Code.comp Code.oracle cq) (Nat.pair x y) =
        Part.some (J.indicator (1 : ℕ → ℕ) (2 * Nat.pair x y + 1)) := by
      rw [eval_comp_some (hcq _ _), Code.eval_oracle, Set.oracle_apply]
      simp only [Nat.unpair_pair]
    rw [eval_comp_some ho, hcinv]
  have hp : Code.eval J.oracle (Code.pair (Code.pair Code.left Code.right) Code.zero) x =
      Part.some (Nat.pair x 0) := by simp [Seq.seq]
  rw [eval_comp_some hp, Code.eval_rfind']
  have hrf : (Nat.rfind fun n ↦ (fun m ↦ (decide (m = 0) : Bool)) <$>
      Code.eval J.oracle ctest (Nat.pair x (n + 0))) = Part.some (g x) := by
    refine Part.eq_some_iff.mpr (Nat.mem_rfind.mpr ⟨?_, fun {n} hm ↦ ?_⟩)
    · rw [Nat.add_zero, htest, Set.indicator_of_mem (by simp [J])]; simp
    · rw [Nat.add_zero, htest, Set.indicator_of_notMem (by simp [J, hm.ne])]; simp
  rw [hrf]; simp

/-- **Uniform path evaluation theorem**: a single fixed oracle program `c : Code` computes
`(T.pathAt r).oracle` from `(r.turingJoin T.treeGraph).oracle` for all `T` and `r`. -/
theorem exists_code_pathAt : ∃ c : Code, ∀ (T : SplittingTree) (r : Set ℕ),
    (T.pathAt r).oracle = Code.eval (r.turingJoin T.treeGraph).oracle c := by
  obtain ⟨ca, hca⟩ := exists_code_evenOraclePrefix
  obtain ⟨clook, hclook⟩ := exists_code_oddGraphLookup
  obtain ⟨cbit, hcbit⟩ := exists_code_of_primrec
    (g := fun m : ℕ ↦ cond (decide ((List.ofNatBool m.unpair.2)[m.unpair.1]? = some true)) 1 0)
    (Primrec.cond ((Primrec.eq (α := Option Bool)).decide.comp
      (Primrec.list_getElem?.comp (Primrec.list_ofNatBool.comp (Primrec.snd.comp Primrec.unpair))
        (Primrec.fst.comp Primrec.unpair)) (Primrec.const (some true)))
      (Primrec.const 1) (Primrec.const 0))
  let cid := Code.pair Code.left Code.right
  let cpref := Code.comp ca (Code.pair Code.zero (Code.comp Code.succ cid))
  let ctval := Code.comp clook cpref
  refine ⟨Code.comp cbit (Code.pair cid ctval), fun T r ↦ funext fun k ↦ ?_⟩
  let J := r.turingJoin T.treeGraph; let O : ℕ → ℕ := J.indicator (1 : ℕ → ℕ)
  have hcid (Q : ℕ →. ℕ) : Code.eval Q cid k = Part.some k := by simp [cid, Seq.seq]
  have hsucc : Code.eval (O : ℕ →. ℕ) (Code.pair Code.zero (Code.comp Code.succ cid)) k =
      Part.some (Nat.pair 0 (k + 1)) := by
    rw [Code.eval_pair, eval_comp_some (hcid _)]; simp [Seq.seq]
  have heven : ((List.range (k + 1)).map fun i ↦ O (2 * i) == 1) = r.oraclePrefix (k + 1) := by
    rw [Set.oraclePrefix_def]; refine List.map_congr_left fun i _ ↦ ?_
    by_cases hi : i ∈ r <;> simp [O, J, Set.memBool_def, hi]
  have hpref_k : Code.eval J.oracle cpref k = Part.some (encode (r.oraclePrefix (k + 1))) := by
    rw [show J.oracle = (O : ℕ →. ℕ) from funext J.oracle_apply, eval_comp_some hsucc, hca, heven]
  have htval_k : Code.eval J.oracle ctval k = Part.some (encode (T (r.oraclePrefix (k + 1)))) :=
    (eval_comp_some hpref_k).trans
      ((hclook r (fun n ↦ encode (T (List.ofNatBool n))) _).trans (by simp))
  have hp_k : Code.eval J.oracle (Code.pair cid ctval) k =
      Part.some (Nat.pair k (encode (T (r.oraclePrefix (k + 1))))) := by
    rw [Code.eval_pair, hcid, htval_k]; simp [Seq.seq]
  rw [eval_comp_some hp_k, hcbit, Set.oracle_apply]
  simp only [Nat.unpair_pair, List.ofNatBool_encode]
  by_cases hk : k ∈ T.pathAt r
  · simp [hk, mem_pathAt_iff.mp hk]
  · simp [hk, mt mem_pathAt_iff.mpr hk]

/-- Canonical uniform oracle program computing `T.pathAt r` from `r.turingJoin T.treeGraph`. -/
noncomputable def pathAtCode : Code := exists_code_pathAt.choose

@[simp] theorem eval_pathAtCode (T : SplittingTree) (r : Set ℕ) :
    Code.eval (r.turingJoin T.treeGraph).oracle pathAtCode = (T.pathAt r).oracle :=
  (exists_code_pathAt.choose_spec T r).symm

theorem pathAt_turingReducible_turingJoin_treeGraph (T : SplittingTree) (r : Set ℕ) :
    (T.pathAt r).oracle ≤ᵀ (r.turingJoin T.treeGraph).oracle :=
  Code.turingReducible_iff_exists_code.mpr ⟨pathAtCode, eval_pathAtCode T r⟩

/-- Every branch real `r` is Turing reducible to `(T.pathAt r).turingJoin T.treeGraph`. -/
theorem turingReducible_pathAt_turingJoin_treeGraph (T : SplittingTree) (r : Set ℕ) :
    r.oracle ≤ᵀ ((T.pathAt r).turingJoin T.treeGraph).oracle := by
  let J := (T.pathAt r).turingJoin T.treeGraph
  have hP : ComputableIn {J.oracle} (T.pathAt r).memBool :=
    ComputableIn.mono_oracle (Set.oracle_turingReducible_turingJoin_left _ _)
      (T.pathAt r).computableIn_memBool
  have hT : ComputableIn {J.oracle} T.toFun :=
    computableIn_iff_treeGraph_turingReducible.mpr
      (Set.oracle_turingReducible_turingJoin_right _ _)
  have hentry : ComputableIn₂ {J.oracle} (fun (_ : ℕ) (j : ℕ) ↦ (T.pathAt r).memBool j) :=
    hP.comp (ComputableIn.snd (α := ℕ))
  have hPpref : ComputableIn {J.oracle} (T.pathAt r).oraclePrefix :=
    (hentry.list_range_map.comp (ComputableIn.pair ComputableIn.id ComputableIn.id)).of_eq
      fun n ↦ congrArg Part.some (Set.oraclePrefix_def _ _).symm
  let nextPref (σ : List Bool) : List Bool :=
    σ ++ [decide ((T.pathAt r).oraclePrefix (T (σ ++ [true])).length = T (σ ++ [true]))]
  have hu := hT.comp (Primrec.list_concat.comp Primrec.id (Primrec.const true)).computableIn
  have hnext : ComputableIn {J.oracle} nextPref :=
    Primrec.list_concat.computableIn.comp <| ComputableIn.pair ComputableIn.id <|
      (Primrec.eq (α := List Bool)).decide.computableIn.comp
        (ComputableIn.pair (hPpref.comp (Primrec.list_length.computableIn.comp hu)) hu)
  have hnext2 : ComputableIn₂ {J.oracle} (fun (_ : ℕ) (p : ℕ × List Bool) ↦ nextPref p.2) :=
    hnext.comp (ComputableIn.snd.comp ComputableIn.snd)
  let recFn : ℕ → List Bool := Nat.rec [] fun _ σ ↦ nextPref σ
  have hrec (n : ℕ) : recFn n = r.oraclePrefix n := by
    induction n with
    | zero => simp [recFn]
    | succ n ih =>
      change nextPref (recFn n) = r.oraclePrefix (n + 1)
      rw [ih, oraclePrefix_succ_eq_append]; dsimp only [nextPref]; congr 2
      set σ := r.oraclePrefix n; set u := T (σ ++ [true])
      have hext_iff : (T.pathAt r).oraclePrefix u.length = u ↔
          Set.ExtendsOraclePrefix u (T.pathAt r) := by
        rw [Set.extendsOraclePrefix_iff_memBool, List.ext_getElem_iff]; simp
      rw [Bool.eq_iff_iff, decide_eq_true_eq, hext_iff]
      refine ⟨fun hu_ext ↦ ?_, fun hrn ↦ ?_⟩
      · by_contra hfalse
        have h0_ext : Set.ExtendsOraclePrefix (T (σ ++ [false])) (T.pathAt r) := by
          simpa [σ, oraclePrefix_succ_eq_append, Bool.eq_false_iff.mpr hfalse] using
            T.extendsOraclePrefix_apply_oraclePrefix r (n + 1)
        exact (prefix_or_prefix_of_extendsOraclePrefix h0_ext hu_ext).elim
          (T.incomparable_children σ).1 (T.incomparable_children σ).2
      · simpa [u, σ, oraclePrefix_succ_eq_append, hrn] using
          T.extendsOraclePrefix_apply_oraclePrefix r (n + 1)
  have hpref : ComputableIn {J.oracle} r.oraclePrefix :=
    (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const []) hnext2).of_eq
      fun n ↦ congrArg Part.some (hrec n)
  rw [Set.turingReducible_iff_computableIn_indicator]
  refine (primrec_bool_toNat.computableIn.comp <| (Primrec.list_getD false).computableIn.comp <|
    ComputableIn.pair (hpref.comp Primrec.succ.computableIn) ComputableIn.id).of_eq
    fun n ↦ congrArg Part.some ?_
  simp [List.getD_eq_getElem?_getD, ← Set.toNat_memBool]

/-- When `T` is computable in `A.oracle`, `(T.pathAt r).turingJoin A` is Turing equivalent to
`r.turingJoin A` for every branch real `r : Set ℕ`. -/
theorem turingEquivalent_pathAt_turingJoin_of_computableIn {T : SplittingTree} {A : Set ℕ}
    (hT : ComputableIn {A.oracle} T.toFun) (r : Set ℕ) :
    ((T.pathAt r).turingJoin A).oracle ≡ᵀ (r.turingJoin A).oracle := by
  have hTA := computableIn_oracle_iff_treeGraph_turingReducible.mp hT
  refine ⟨Set.oracle_turingJoin_turingReducible_iff.mpr ⟨?_,
      Set.oracle_turingReducible_turingJoin_right r A⟩,
    Set.oracle_turingJoin_turingReducible_iff.mpr ⟨?_,
      Set.oracle_turingReducible_turingJoin_right (T.pathAt r) A⟩⟩
  · exact (T.pathAt_turingReducible_turingJoin_treeGraph r).trans <|
      Set.oracle_turingJoin_turingReducible_iff.mpr
        ⟨Set.oracle_turingReducible_turingJoin_left r A,
          hTA.trans (Set.oracle_turingReducible_turingJoin_right r A)⟩
  · exact (T.turingReducible_pathAt_turingJoin_treeGraph r).trans <|
      Set.oracle_turingJoin_turingReducible_iff.mpr
        ⟨Set.oracle_turingReducible_turingJoin_left (T.pathAt r) A,
          hTA.trans (Set.oracle_turingReducible_turingJoin_right (T.pathAt r) A)⟩

theorem ofSet_pathAt_sup_eq_of_computableIn {T : SplittingTree} {A : Set ℕ}
    (hT : ComputableIn {A.oracle} T.toFun) (r : Set ℕ) :
    ofSet (T.pathAt r) ⊔ ofSet A = ofSet r ⊔ ofSet A := by
  rw [ofSet_sup_ofSet, ofSet_sup_ofSet, ofSet_eq_ofSet_iff]
  exact turingEquivalent_pathAt_turingJoin_of_computableIn hT r

/-- Composition `T.comp S` of two binary splitting trees (`σ ↦ T (S σ)`). -/
def comp (T S : SplittingTree) : SplittingTree where
  toFun σ := T (S σ)
  prefix_append_singleton σ b := by
    obtain ⟨hpre, hlt⟩ := S.prefix_append_singleton σ b
    exact ⟨T.prefix_iff.mpr hpre, T.length_lt_of_prefix_ne hpre fun heq ↦ hlt.ne (congrArg _ heq)⟩
  incomparable_children σ := by simp only [T.prefix_iff]; exact S.incomparable_children σ

@[simp, grind =] theorem comp_apply (T S : SplittingTree) (σ : List Bool) :
    T.comp S σ = T (S σ) := by rfl

/-- The full cone subtree `T.cone τ₀` rooted at `T τ₀` (`σ ↦ T (τ₀ ++ σ)`). -/
def cone (T : SplittingTree) (τ₀ : List Bool) : SplittingTree where
  toFun σ := T (τ₀ ++ σ)
  prefix_append_singleton σ b := by
    simpa only [List.append_assoc] using T.prefix_append_singleton (τ₀ ++ σ) b
  incomparable_children σ := by
    simpa only [List.append_assoc] using T.incomparable_children (τ₀ ++ σ)

@[simp, grind =] theorem cone_apply (T : SplittingTree) (τ₀ σ : List Bool) :
    T.cone τ₀ σ = T (τ₀ ++ σ) := by rfl

theorem computableIn_cone {T : SplittingTree} {O : Set (ℕ →. ℕ)} (hT : ComputableIn O T.toFun)
    (τ₀ : List Bool) : ComputableIn O (T.cone τ₀).toFun :=
  hT.comp (Primrec.list_append.comp (Primrec.const τ₀) Primrec.id).computableIn

/-- `S` is a **subtree** of `T` (`S.IsSubtreeOf T`) if every node of `S` lies in the range of `T`.
-/
def IsSubtreeOf (S T : SplittingTree) : Prop := ∀ σ : List Bool, ∃ τ : List Bool, S σ = T τ

theorem isSubtreeOf_def (S T : SplittingTree) :
    S.IsSubtreeOf T = ∀ σ : List Bool, ∃ τ : List Bool, S σ = T τ := by rfl

@[simp, grind =] theorem isSubtreeOf_iff {S T : SplittingTree} :
    S.IsSubtreeOf T ↔ ∀ σ : List Bool, ∃ τ : List Bool, S σ = T τ := by rfl

@[refl] theorem IsSubtreeOf.refl (T : SplittingTree) : T.IsSubtreeOf T := fun σ ↦ ⟨σ, rfl⟩

theorem IsSubtreeOf.trans {R S T : SplittingTree} (h₁ : R.IsSubtreeOf S)
    (h₂ : S.IsSubtreeOf T) : R.IsSubtreeOf T := fun σ ↦
  let ⟨τ₁, hτ₁⟩ := h₁ σ; let ⟨τ₂, hτ₂⟩ := h₂ τ₁; ⟨τ₂, hτ₁.trans hτ₂⟩

theorem comp_isSubtreeOf (T S : SplittingTree) : (T.comp S).IsSubtreeOf T := fun σ ↦ ⟨S σ, rfl⟩

theorem cone_isSubtreeOf (T : SplittingTree) (τ₀ : List Bool) : (T.cone τ₀).IsSubtreeOf T :=
  fun σ ↦ ⟨τ₀ ++ σ, rfl⟩

theorem IsSubtreeOf.length_le_of_eq {S T : SplittingTree} (hST : S.IsSubtreeOf T)
    {σ τ : List Bool} (hστ : S σ = T τ) : σ.length ≤ τ.length := by
  induction σ using List.reverseRecOn generalizing τ with
  | nil => exact Nat.zero_le _
  | append_singleton σ b ih =>
    obtain ⟨τ₀, hτ₀⟩ := hST σ
    have hpre : τ₀ <+: τ := T.prefix_iff.mp (hτ₀ ▸ hστ ▸ (S.prefix_append_singleton σ b).1)
    have hne : τ₀ ≠ τ := fun heq ↦ by
      have hlen := congrArg List.length (S.apply_injective (hτ₀.trans (heq ▸ hστ.symm)))
      simp at hlen
    have hlt := lt_of_le_of_ne hpre.length_le fun hlen ↦ hne (hpre.eq_of_length hlen)
    have hle₀ := ih hτ₀; simp only [List.length_append, List.length_singleton]; omega

theorem IsSubtreeOf.forall_exists_length_extendsOraclePrefix {S T : SplittingTree} {y : Set ℕ}
    (hST : S.IsSubtreeOf T)
    (hy : ∀ n : ℕ, ∃ σ : List Bool, σ.length = n ∧ Set.ExtendsOraclePrefix (S σ) y) :
    ∀ n : ℕ, ∃ τ : List Bool, τ.length = n ∧ Set.ExtendsOraclePrefix (T τ) y := fun n ↦ by
  obtain ⟨σ, rfl, hσ⟩ := hy n; obtain ⟨τ', hτ'⟩ := hST σ
  exact ⟨τ'.take σ.length, List.length_take_of_le (hST.length_le_of_eq hτ'),
    hσ.of_isPrefix (hτ' ▸ T.prefix_iff.mpr (List.take_prefix σ.length τ'))⟩

theorem forall_exists_oraclePrefix_prefix_of_forall_exists_length {T : SplittingTree} {y : Set ℕ}
    (hy : ∀ n : ℕ, ∃ τ : List Bool, τ.length = n ∧ Set.ExtendsOraclePrefix (T τ) y) :
    ∀ k : ℕ, ∃ τ : List Bool, y.oraclePrefix k <+: T τ := fun k ↦ by
  obtain ⟨τ, rfl, hτ⟩ := hy k; have hlen := T.length_le_length_apply τ
  refine ⟨τ, List.prefix_iff_eq_take.mpr <| List.ext_getElem (by simp [hlen]) fun j hj₁ _ ↦ ?_⟩
  simp only [Set.length_oraclePrefix] at hj₁
  simp only [Set.getElem_oraclePrefix, List.getElem_take]
  exact Set.extendsOraclePrefix_iff_memBool.mp hτ j (hj₁.trans_le hlen)

theorem exists_apply_prefix_oraclePrefix_of_isSubtreeOf {S T : SplittingTree}
    (hST : S.IsSubtreeOf T) (r : Set ℕ) (m : ℕ) :
    ∃ τ : List Bool, (S.pathAt r).oraclePrefix m <+: T τ :=
  forall_exists_oraclePrefix_prefix_of_forall_exists_length
    (hST.forall_exists_length_extendsOraclePrefix fun n ↦
      ⟨r.oraclePrefix n, r.length_oraclePrefix n, S.extendsOraclePrefix_apply_oraclePrefix r n⟩) m

end SplittingTree

/-- Bounded Boolean `e`-splitting test: returns `true` iff `u₀` and `u₁` are prefix-incomparable
and `s`-step bounded oracle evaluation of `ofNat Code e` at `m` halts on both `u₀` and `u₁` with
distinct outputs. -/
def splitsAtBool (e : ℕ) (u₀ u₁ : List Bool) (m s : ℕ) : Bool :=
  !decide (u₀ <+: u₁) && !decide (u₁ <+: u₀) &&
    match Code.evaln (fun z ↦ (u₀.map Bool.toNat)[z]?) s (ofNat Code e) m,
        Code.evaln (fun z ↦ (u₁.map Bool.toNat)[z]?) s (ofNat Code e) m with
    | some d₀, some d₁ => decide (d₀.output ≠ d₁.output)
    | _, _ => false

theorem splitsAtBool_def (e : ℕ) (u₀ u₁ : List Bool) (m s : ℕ) :
    splitsAtBool e u₀ u₁ m s =
      (!decide (u₀ <+: u₁) && !decide (u₁ <+: u₀) &&
        match Code.evaln (fun z ↦ (u₀.map Bool.toNat)[z]?) s (ofNat Code e) m,
            Code.evaln (fun z ↦ (u₁.map Bool.toNat)[z]?) s (ofNat Code e) m with
        | some d₀, some d₁ => decide (d₀.output ≠ d₁.output)
        | _, _ => false) := by rfl

@[simp, grind =] theorem splitsAtBool_eq_true_iff {e : ℕ} {u₀ u₁ : List Bool} {m s : ℕ} :
    splitsAtBool e u₀ u₁ m s = true ↔
      ¬ (u₀ <+: u₁) ∧ ¬ (u₁ <+: u₀) ∧ ∃ d₀ d₁ : Code.Halt,
        Code.evaln (fun z ↦ (u₀.map Bool.toNat)[z]?) s (ofNat Code e) m = some d₀ ∧
          Code.evaln (fun z ↦ (u₁.map Bool.toNat)[z]?) s (ofNat Code e) m = some d₁ ∧
          d₀.output ≠ d₁.output := by
  rw [splitsAtBool_def]
  cases Code.evaln (fun z ↦ (u₀.map Bool.toNat)[z]?) s (ofNat Code e) m <;>
    cases Code.evaln (fun z ↦ (u₁.map Bool.toNat)[z]?) s (ofNat Code e) m <;>
    simp [Bool.and_assoc]

@[simp, grind =] theorem splitsAtBool_eq_false_iff {e : ℕ} {u₀ u₁ : List Bool} {m s : ℕ} :
    splitsAtBool e u₀ u₁ m s = false ↔ ¬ (splitsAtBool e u₀ u₁ m s = true) := Bool.eq_false_iff

/-- Uncurried `splitsAtBool` is primitive recursive. -/
theorem primrec_splitsAtBool :
    Primrec (fun p : ℕ × List Bool × List Bool × ℕ × ℕ ↦
      splitsAtBool p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let Ty := ℕ × List Bool × List Bool × ℕ × ℕ
  have hu₀ : Primrec (fun p : Ty ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  have hu₁ : Primrec (fun p : Ty ↦ p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hms : Primrec (fun p : Ty ↦ p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hsc := Primrec.pair (Primrec.snd.comp hms)
    (Primrec.pair ((Primrec.ofNat Code).comp Primrec.fst) (Primrec.fst.comp hms))
  have hr₀ := primrec_evaln_boolList.comp (Primrec.pair hu₀ hsc)
  have hr₁ := primrec_evaln_boolList.comp (Primrec.pair hu₁ hsc)
  have hincomp := Primrec.and.comp
    (Primrec.not.comp (primrec_decide_isPrefix.comp (Primrec.pair hu₀ hu₁)))
    (Primrec.not.comp (primrec_decide_isPrefix.comp (Primrec.pair hu₁ hu₀)))
  have hhalt := Primrec.and.comp
    (Primrec.and.comp (Primrec.option_isSome.comp hr₀) (Primrec.option_isSome.comp hr₁))
    (Primrec.not.comp (Primrec.eq.decide.comp (primrec_halt_output_getD.comp hr₀)
      (primrec_halt_output_getD.comp hr₁)))
  refine (Primrec.and.comp hincomp hhalt).of_eq fun ⟨e, u₀, u₁, m, s⟩ ↦ ?_
  dsimp only [splitsAtBool]
  cases Code.evaln (fun z ↦ (u₀.map Bool.toNat)[z]?) s (ofNat Code e) m <;>
    cases Code.evaln (fun z ↦ (u₁.map Bool.toNat)[z]?) s (ofNat Code e) m <;> simp [decide_not]

namespace SplittingTree

private theorem evaln_eq_of_isPrefix {u v : List Bool} {s e m : ℕ} {d : Code.Halt}
    (hpre : u <+: v) (hlen : s ≤ u.length)
    (hd : Code.evaln (fun z ↦ (u.map Bool.toNat)[z]?) s (ofNat Code e) m = some d) :
    Code.evaln (fun z ↦ (v.map Bool.toNat)[z]?) s (ofNat Code e) m = some d := by
  refine Code.evaln_eq_some_of_eqOn hd fun z hz ↦ ?_
  have hz_lt : z < u.length := lt_of_lt_of_le hz ((Code.evaln_use_le hd).trans hlen)
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hz_lt,
    List.getElem?_eq_getElem (hz_lt.trans_le hpre.length_le), hpre.getElem hz_lt]

private def nonSplitValid (T : SplittingTree) (e m q : ℕ) : Bool :=
  let u := T (List.ofNatBool q.unpair.1)
  decide (q.unpair.2 ≤ u.length) &&
    (Code.evaln (fun i ↦ (u.map Bool.toNat)[i]?) q.unpair.2 (ofNat Code e) m).isSome

private def nonSplitOut (T : SplittingTree) (e m q : ℕ) : ℕ :=
  ((Code.evaln (fun i ↦ ((T (List.ofNatBool q.unpair.1)).map Bool.toNat)[i]?)
    q.unpair.2 (ofNat Code e) m).map Code.Halt.output).getD 0

/-- **Spector's Non-`e`-Splitting Lemma**: if `T` is computable in `X.oracle`, has no
`e`-splitting pair of nodes, and every `y.oraclePrefix k` is extended by some node of `T`, then
any total `z` with `z.oracle = Code.eval y.oracle (ofNat Code e)` has `z.oracle ≤ᵀ X.oracle`. -/
theorem turingReducible_of_forall_splitsAtBool_eq_false {T : SplittingTree} {X y z : Set ℕ}
    {e : ℕ} (hT : ComputableIn {X.oracle} T.toFun)
    (hNoSplit : ∀ (τ₀ τ₁ : List Bool) (m s : ℕ), splitsAtBool e (T τ₀) (T τ₁) m s = false)
    (hy : ∀ k : ℕ, ∃ τ : List Bool, y.oraclePrefix k <+: T τ)
    (hz : z.oracle = Code.eval y.oracle (ofNat Code e)) : z.oracle ≤ᵀ X.oracle := by
  rw [Set.turingReducible_iff_computableIn_indicator]
  have hu : ComputableIn {X.oracle} (fun p : ℕ × ℕ ↦ T (List.ofNatBool p.2.unpair.1)) :=
    hT.comp (Primrec.list_ofNatBool.comp
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).computableIn
  have hsnd2 := (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd (α := ℕ)))).computableIn
    (O := {X.oracle})
  have hev := primrec_evaln_boolList.computableIn.comp <| ComputableIn.pair hu <|
    ComputableIn.pair hsnd2
      (ComputableIn.pair (ComputableIn.const (ofNat Code e)) ComputableIn.fst)
  have hvalid : ComputableIn₂ {X.oracle} (nonSplitValid T e) :=
    Primrec.and.computableIn.comp <| ComputableIn.pair
      (Primrec.nat_le.decide.computableIn.comp
        (ComputableIn.pair hsnd2 (Primrec.list_length.computableIn.comp hu)))
      (Primrec.option_isSome.computableIn.comp hev)
  have hout : ComputableIn {X.oracle} (fun p : ℕ × ℕ ↦ nonSplitOut T e p.1 p.2) :=
    primrec_halt_output_getD.computableIn.comp hev
  have hspec (m : ℕ) : (∃ q, nonSplitValid T e m q = true) ∧
      ∀ q, nonSplitValid T e m q = true → nonSplitOut T e m q = z.indicator 1 m := by
    have hzm : z.indicator (1 : ℕ → ℕ) m ∈ Code.eval y.oracle (ofNat Code e) m := by
      rw [← hz, Set.oracle_apply, Part.mem_some_iff]
    rw [show y.oracle = ((y.indicator (1 : ℕ → ℕ) : ℕ → ℕ) : ℕ →. ℕ) from funext y.oracle_apply,
      Code.mem_eval_iff_exists_evaln_range_map] at hzm
    obtain ⟨k, d, hd, hd_out⟩ := hzm
    have hd_pref : Code.evaln (fun i ↦ ((y.oraclePrefix k).map Bool.toNat)[i]?) k
        (ofNat Code e) m = some d := by rwa [Set.map_toNat_oraclePrefix]
    obtain ⟨τ_y, hτ_y⟩ := hy k
    have hk_le : k ≤ (T τ_y).length := by simpa using hτ_y.length_le
    have hd_tree := evaln_eq_of_isPrefix hτ_y (by simp) hd_pref
    refine ⟨⟨Nat.pair (encode τ_y) k, by
      simp only [nonSplitValid, Nat.unpair_pair, List.ofNatBool_encode, hk_le, hd_tree,
        decide_true, Bool.true_and, Option.isSome_some]⟩, fun q hq ↦ ?_⟩
    set τ := List.ofNatBool q.unpair.1; set s := q.unpair.2
    change decide (s ≤ (T τ).length) &&
      (Code.evaln (fun i ↦ ((T τ).map Bool.toNat)[i]?) s (ofNat Code e) m).isSome = true at hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hq
    obtain ⟨hs_le, d', hd'⟩ := hq
    have hout_eq : d'.output = d.output := by
      by_cases hp₁ : T τ <+: T τ_y
      · exact congrArg Code.Halt.output
          (Code.evaln_unique (evaln_eq_of_isPrefix hp₁ hs_le hd') hd_tree)
      · by_cases hp₂ : T τ_y <+: T τ
        · exact congrArg Code.Halt.output
            (Code.evaln_unique hd' (evaln_eq_of_isPrefix hp₂ hk_le hd_tree))
        · by_contra hne
          have hsp := splitsAtBool_eq_true_iff.mpr ⟨hp₁, hp₂, d', d,
            Code.evaln_mono (le_max_left s k) hd',
            Code.evaln_mono (le_max_right s k) hd_tree, hne⟩
          exact Bool.false_ne_true ((hNoSplit τ τ_y m (max s k)).symm.trans hsp)
    change ((Code.evaln (fun i ↦ ((T τ).map Bool.toNat)[i]?) s (ofNat Code e) m).map
      Code.Halt.output).getD 0 = _
    rw [hd']; simp [hout_eq, hd_out]
  have hEx : ∀ m, ∃ q, nonSplitValid T e m q = true := fun m ↦ (hspec m).1
  exact (hout.comp (ComputableIn.pair ComputableIn.id (computableIn_find hvalid hEx))).of_eq
    fun m ↦ congrArg Part.some ((hspec m).2 _ (Nat.find_spec (hEx m)))

private def splitWit (p : ℕ) : List Bool × List Bool × ℕ × ℕ :=
  (decode (α := List Bool × List Bool × ℕ × ℕ) p).getD ([], [], 0, 0)

private theorem primrec_splitWit : Primrec splitWit :=
  Primrec.option_getD.comp (Primrec.decode (α := List Bool × List Bool × ℕ × ℕ))
    (Primrec.const ([], [], 0, 0))

private def validESplitWitBool (e : ℕ) (τ u₀ u₁ : List Bool) (p : ℕ) : Bool :=
  let w := splitWit p
  decide (τ <+: w.1) && decide (τ <+: w.2.1) && !decide (τ = w.1) && !decide (τ = w.2.1) &&
    splitsAtBool e u₀ u₁ w.2.2.1 w.2.2.2

private theorem primrec_validESplitWitBool :
    Primrec (fun q : ℕ × List Bool × List Bool × List Bool × ℕ ↦
      validESplitWitBool q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  let Q := ℕ × List Bool × List Bool × List Bool × ℕ
  have hτ : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hw : Primrec (fun q : Q ↦ splitWit q.2.2.2.2) :=
    primrec_splitWit.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hτ₀ := Primrec.fst.comp hw; have hτ₁ := Primrec.fst.comp (Primrec.snd.comp hw)
  have hsp := primrec_splitsAtBool.comp <| Primrec.pair Primrec.fst <|
    Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) <|
      Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp hw))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (primrec_decide_isPrefix.comp (Primrec.pair hτ hτ₀))
    (primrec_decide_isPrefix.comp (Primrec.pair hτ hτ₁)))
    (Primrec.not.comp ((Primrec.eq (α := List Bool)).decide.comp hτ hτ₀)))
    (Primrec.not.comp ((Primrec.eq (α := List Bool)).decide.comp hτ hτ₁))) hsp

private theorem validESplitWitBool_eq_true_iff {e : ℕ} {τ u₀ u₁ : List Bool} {p : ℕ} :
    validESplitWitBool e τ u₀ u₁ p = true ↔
      τ <+: (splitWit p).1 ∧ τ <+: (splitWit p).2.1 ∧ τ ≠ (splitWit p).1 ∧
        τ ≠ (splitWit p).2.1 ∧
        splitsAtBool e u₀ u₁ (splitWit p).2.2.1 (splitWit p).2.2.2 = true := by
  simp [validESplitWitBool, Bool.and_assoc]

private abbrev DenseESplit (T : SplittingTree) (e : ℕ) : Prop :=
  ∀ τ : List Bool, ∃ τ₀ τ₁ m s,
    τ <+: τ₀ ∧ τ <+: τ₁ ∧ τ ≠ τ₀ ∧ τ ≠ τ₁ ∧ splitsAtBool e (T τ₀) (T τ₁) m s = true

private theorem exists_validESplitWitBool (T : SplittingTree) (e : ℕ)
    (hDense : DenseESplit T e) (τ : List Bool) :
    ∃ p : ℕ, validESplitWitBool e τ (T (splitWit p).1) (T (splitWit p).2.1) p = true := by
  obtain ⟨τ₀, τ₁, m, s, hp₀, hp₁, hn₀, hn₁, hsp⟩ := hDense τ
  exact ⟨encode (τ₀, τ₁, m, s),
    validESplitWitBool_eq_true_iff.mpr (by simp [splitWit, hp₀, hp₁, hn₀, hn₁, hsp])⟩

private noncomputable def eSplitWitness (T : SplittingTree) (e : ℕ)
    (hDense : DenseESplit T e) (τ : List Bool) : ℕ :=
  Nat.find (exists_validESplitWitBool T e hDense τ)

private noncomputable def eSplitDom (T : SplittingTree) (e : ℕ) (hDense : DenseESplit T e) :
    SplittingTree :=
  ofStep [] (fun _ τ b ↦ let w := splitWit (eSplitWitness T e hDense τ); cond b w.2.1 w.1)
    (fun _ τ b ↦ by
      obtain ⟨hp₀, hp₁, hn₀, hn₁, -⟩ := validESplitWitBool_eq_true_iff.mp
        (Nat.find_spec (exists_validESplitWitBool T e hDense τ))
      cases b
      · exact ⟨hp₀, lt_of_le_of_ne hp₀.length_le fun hl ↦ hn₀ (hp₀.eq_of_length hl)⟩
      · exact ⟨hp₁, lt_of_le_of_ne hp₁.length_le fun hl ↦ hn₁ (hp₁.eq_of_length hl)⟩)
    fun _ τ ↦ by
      obtain ⟨hi₀, hi₁, -⟩ := splitsAtBool_eq_true_iff.mp (validESplitWitBool_eq_true_iff.mp
        (Nat.find_spec (exists_validESplitWitBool T e hDense τ))).2.2.2.2
      exact ⟨fun h ↦ hi₀ (T.prefix_iff.mpr h), fun h ↦ hi₁ (T.prefix_iff.mpr h)⟩

/-- **Spector's Dense `e`-Splitting Subtree**: selects at each node the canonically least coded
`e`-splitting quadruple `(τ₀, τ₁, m, s)` via `Nat.find` to form an `e`-splitting subtree. -/
noncomputable def eSplitSubtree (T : SplittingTree) (e : ℕ)
    (hDense : ∀ τ : List Bool, ∃ τ₀ τ₁ m s,
      τ <+: τ₀ ∧ τ <+: τ₁ ∧ τ ≠ τ₀ ∧ τ ≠ τ₁ ∧ splitsAtBool e (T τ₀) (T τ₁) m s = true) :
    SplittingTree := T.comp (eSplitDom T e hDense)

theorem eSplitSubtree_isSubtreeOf (T : SplittingTree) (e : ℕ)
    (hDense : ∀ τ : List Bool, ∃ τ₀ τ₁ m s,
      τ <+: τ₀ ∧ τ <+: τ₁ ∧ τ ≠ τ₀ ∧ τ ≠ τ₁ ∧ splitsAtBool e (T τ₀) (T τ₁) m s = true) :
    (T.eSplitSubtree e hDense).IsSubtreeOf T := T.comp_isSubtreeOf _

theorem exists_splitsAtBool_eSplitSubtree_children (T : SplittingTree) (e : ℕ)
    (hDense : ∀ τ : List Bool, ∃ τ₀ τ₁ m s,
      τ <+: τ₀ ∧ τ <+: τ₁ ∧ τ ≠ τ₀ ∧ τ ≠ τ₁ ∧ splitsAtBool e (T τ₀) (T τ₁) m s = true)
    (σ : List Bool) :
    ∃ m s : ℕ, splitsAtBool e ((T.eSplitSubtree e hDense) (σ ++ [false]))
      ((T.eSplitSubtree e hDense) (σ ++ [true])) m s = true := by
  let w := splitWit (eSplitWitness T e hDense (eSplitDom T e hDense σ))
  refine ⟨w.2.2.1, w.2.2.2, ?_⟩
  rw [eSplitSubtree, comp_apply, comp_apply]
  change splitsAtBool e
    (T (ofStep [] (fun _ τ b ↦ let w := splitWit (eSplitWitness T e hDense τ); cond b w.2.1 w.1)
      _ _ (σ ++ [false])))
    (T (ofStep [] (fun _ τ b ↦ let w := splitWit (eSplitWitness T e hDense τ); cond b w.2.1 w.1)
      _ _ (σ ++ [true]))) w.2.2.1 w.2.2.2 = true
  rw [ofStep_append_singleton, ofStep_append_singleton]
  exact (validESplitWitBool_eq_true_iff.mp
    (Nat.find_spec (exists_validESplitWitBool T e hDense (eSplitDom T e hDense σ)))).2.2.2.2

/-- An oracle program `c : Code` **computes** `T` relative to `X : Set ℕ` if evaluating `c`
against `X.oracle` at `encode σ` halts with `encode (T σ)` for every `σ`. -/
def IsComputedByCode (T : SplittingTree) (X : Set ℕ) (c : Code) : Prop :=
  ∀ σ : List Bool, Code.eval X.oracle c (encode σ) = Part.some (encode (T σ))

theorem isComputedByCode_def (T : SplittingTree) (X : Set ℕ) (c : Code) :
    T.IsComputedByCode X c =
      ∀ σ : List Bool, Code.eval X.oracle c (encode σ) = Part.some (encode (T σ)) := by rfl

@[simp, grind =] theorem isComputedByCode_iff {T : SplittingTree} {X : Set ℕ} {c : Code} :
    T.IsComputedByCode X c ↔
      ∀ σ : List Bool, Code.eval X.oracle c (encode σ) = Part.some (encode (T σ)) := by rfl

theorem computableIn_iff_exists_isComputedByCode {T : SplittingTree} {X : Set ℕ} :
    ComputableIn {X.oracle} T.toFun ↔ ∃ c : Code, T.IsComputedByCode X c := by
  refine ⟨fun hT ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Code.exists_code_of_recursiveIn hT
    exact ⟨c, fun σ ↦ by simpa [Encodable.encodek] using congrFun hc (encode σ)⟩
  · have hg : ComputableIn {X.oracle} (fun n : ℕ ↦ encode (T (List.ofNatBool n))) :=
      RecursiveIn.iff_nat.mpr <| ((Code.recursiveIn_eval X.oracle c).comp_primrec
        (Primrec.nat_iff.mp (Primrec.encode.comp Primrec.list_ofNatBool))).of_eq
        fun n ↦ hc (List.ofNatBool n)
    exact (Primrec.list_ofNatBool.computableIn.comp (hg.comp Primrec.encode.computableIn)).of_eq
      fun σ ↦ congrArg Part.some (by simp)

private theorem recursiveIn_evalUniversal (X : Set ℕ) :
    Nat.RecursiveIn {X.oracle}
      (fun p : ℕ ↦ Code.eval X.oracle (ofNat Code p.unpair.1) p.unpair.2) := by
  have hXO : X.oracle = ((X.indicator (1 : ℕ → ℕ) : ℕ → ℕ) : ℕ →. ℕ) := funext X.oracle_apply
  exact (Code.recursiveIn_eval X.oracle Code.universal).of_eq fun p ↦ by
    rw [hXO, ← Nat.pair_unpair p, Code.eval_universal, Nat.unpair_pair]

private theorem exists_masterConeCode (X : Set ℕ) :
    ∃ m : Code, ∀ (c : Code) (τ₀ σ : List Bool) (T : SplittingTree), T.IsComputedByCode X c →
      Code.eval X.oracle m (Nat.pair (Nat.pair (encode c) (encode τ₀)) (encode σ)) =
        Part.some (encode ((T.cone τ₀) σ)) := by
  have u1 : Primrec (fun n : ℕ ↦ n.unpair.1) := Primrec.fst.comp Primrec.unpair
  have u2 : Primrec (fun n : ℕ ↦ n.unpair.2) := Primrec.snd.comp Primrec.unpair
  have harg := Primrec₂.natPair.comp (u1.comp u1) (Primrec.encode.comp <|
    Primrec.list_append.comp (Primrec.list_ofNatBool.comp (u2.comp u1))
      (Primrec.list_ofNatBool.comp u2))
  obtain ⟨m, hm⟩ := Code.exists_code_of_recursiveIn
    ((recursiveIn_evalUniversal X).comp_primrec (Primrec.nat_iff.mp harg))
  exact ⟨m, fun c τ₀ σ T hc ↦ by
    simpa [isComputedByCode_iff.mp hc (τ₀ ++ σ)] using
      congrFun hm (Nat.pair (Nat.pair (encode c) (encode τ₀)) (encode σ))⟩

/-- Uniform primitive recursive `X`-code transformer for `T.cone τ₀`. -/
noncomputable def coneCode (X : Set ℕ) (c : Code) (τ₀ : List Bool) : Code :=
  Code.curry (exists_masterConeCode X).choose (Nat.pair (encode c) (encode τ₀))

theorem primrec₂_coneCode (X : Set ℕ) : Primrec₂ (coneCode X) :=
  Code.primrec₂_curry.comp (Primrec.const _)
    (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd))

theorem computable₂_coneCode (X : Set ℕ) : Computable₂ (coneCode X) :=
  (primrec₂_coneCode X).to_comp

theorem isComputedByCode_coneCode {T : SplittingTree} {X : Set ℕ} {c : Code}
    (hc : T.IsComputedByCode X c) (τ₀ : List Bool) :
    (T.cone τ₀).IsComputedByCode X (coneCode X c τ₀) := fun σ ↦ by
  rw [coneCode, Code.eval_curry]; exact (exists_masterConeCode X).choose_spec c τ₀ σ T hc

private noncomputable def findWitFn (X : Set ℕ) (w : ℕ) : Part ℕ :=
  Nat.rfind fun p ↦
    (Nat.pair <$> Code.eval X.oracle (ofNat Code w.unpair.1.unpair.1) (encode (splitWit p).1) <*>
      Code.eval X.oracle (ofNat Code w.unpair.1.unpair.1) (encode (splitWit p).2.1)).map
      fun yy ↦ validESplitWitBool w.unpair.1.unpair.2 (List.ofNatBool w.unpair.2)
        (List.ofNatBool yy.unpair.1) (List.ofNatBool yy.unpair.2) p

private theorem recursiveIn_findWitFn (X : Set ℕ) : Nat.RecursiveIn {X.oracle} (findWitFn X) := by
  have u1 : Primrec (fun n : ℕ ↦ n.unpair.1) := Primrec.fst.comp Primrec.unpair
  have u2 : Primrec (fun n : ℕ ↦ n.unpair.2) := Primrec.snd.comp Primrec.unpair
  have heval := recursiveIn_evalUniversal X
  have hcidx := u1.comp (u1.comp u1); have hsw := primrec_splitWit.comp u2
  have hcands := (heval.comp_primrec (Primrec.nat_iff.mp <|
      Primrec₂.natPair.comp hcidx (Primrec.encode.comp (Primrec.fst.comp hsw)))).pair
    (heval.comp_primrec (Primrec.nat_iff.mp <| Primrec₂.natPair.comp hcidx
      (Primrec.encode.comp (Primrec.fst.comp (Primrec.snd.comp hsw)))))
  have hw := u1.comp u1
  have hchk := Primrec.cond (primrec_validESplitWitBool.comp <| Primrec.pair
    (u2.comp (u1.comp hw)) <| Primrec.pair (Primrec.list_ofNatBool.comp (u2.comp hw)) <|
      Primrec.pair (Primrec.list_ofNatBool.comp (u1.comp u2)) <|
        Primrec.pair (Primrec.list_ofNatBool.comp (u2.comp u2)) (u2.comp u1))
    (Primrec.const 0) (Primrec.const 1)
  refine (Nat.RecursiveIn.rfind
    ((Nat.Primrec.id.recursiveIn.pair hcands).map_primrec (Primrec.nat_iff.mp hchk))).of_eq
    fun w ↦ ?_
  dsimp only [findWitFn]; congr 1; funext p
  simp only [Seq.seq, Part.map_eq_map, Part.coe_some, Part.map_some, Part.bind_some, Part.map_map,
    Function.comp_def, id_eq, Nat.unpair_pair]
  congr 1; funext yy
  cases validESplitWitBool w.unpair.1.unpair.2 (List.ofNatBool w.unpair.2)
    (List.ofNatBool yy.unpair.1) (List.ofNatBool yy.unpair.2) p <;> decide

private noncomputable def iterDomFn (X : Set ℕ) (ak : ℕ) : Part ℕ :=
  Nat.rec (Part.some (encode ([] : List Bool)))
    (fun y IH ↦ IH >>= fun i ↦ (findWitFn X (Nat.pair ak.unpair.1.unpair.1 i)).map fun p ↦
      encode (cond ((List.ofNatBool ak.unpair.1.unpair.2).getD y false)
        (splitWit p).2.1 (splitWit p).1)) ak.unpair.2

private theorem recursiveIn_iterDomFn (X : Set ℕ) : Nat.RecursiveIn {X.oracle} (iterDomFn X) := by
  have u1 : Primrec (fun n : ℕ ↦ n.unpair.1) := Primrec.fst.comp Primrec.unpair
  have u2 : Primrec (fun n : ℕ ↦ n.unpair.2) := Primrec.snd.comp Primrec.unpair
  have hsw := primrec_splitWit.comp u2
  have hpick := Primrec.encode.comp <| Primrec.cond
    ((Primrec.list_getD false).comp
      (Primrec.list_ofNatBool.comp (u2.comp (u1.comp u1))) (u1.comp (u2.comp u1)))
    (Primrec.fst.comp (Primrec.snd.comp hsw)) (Primrec.fst.comp hsw)
  have hw := Primrec₂.natPair.comp (u1.comp u1) (u2.comp u2)
  have hstep := (Nat.Primrec.id.recursiveIn.pair
    ((recursiveIn_findWitFn X).comp_primrec (Primrec.nat_iff.mp hw))).map_primrec
    (Primrec.nat_iff.mp hpick)
  have hbase : Nat.RecursiveIn {X.oracle} (fun _ : ℕ ↦ Part.some (encode ([] : List Bool))) :=
    (Primrec.nat_iff.mp (Primrec.const (encode ([] : List Bool)))).recursiveIn
  refine (Nat.RecursiveIn.prec hbase hstep).of_eq fun ak ↦ ?_
  rw [← Nat.pair_unpair ak]; generalize ak.unpair.1 = a, ak.unpair.2 = k
  simp only [iterDomFn, Nat.unpair_pair]
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only; rw [ih]; congr 1; funext i
    simp [Seq.seq, Part.map_eq_map, Part.map_map, Part.bind_some, Function.comp_def]

private theorem exists_masterESplitCode (X : Set ℕ) :
    ∃ m : Code, ∀ (c : Code) (e : ℕ) (T : SplittingTree) (hDense : DenseESplit T e)
      (σ : List Bool), T.IsComputedByCode X c →
      Code.eval X.oracle m (Nat.pair (Nat.pair (encode c) e) (encode σ)) =
        Part.some (encode ((T.eSplitSubtree e hDense) σ)) := by
  have u1 : Primrec (fun n : ℕ ↦ n.unpair.1) := Primrec.fst.comp Primrec.unpair
  have u2 : Primrec (fun n : ℕ ↦ n.unpair.2) := Primrec.snd.comp Primrec.unpair
  have htop := Primrec₂.natPair.comp Primrec.id
    (Primrec.list_length.comp (Primrec.list_ofNatBool.comp u2))
  have hdom := (recursiveIn_iterDomFn X).comp_primrec (Primrec.nat_iff.mp htop)
  have hfin := Primrec₂.natPair.comp (u1.comp (u1.comp u1)) u2
  obtain ⟨m, hm⟩ := Code.exists_code_of_recursiveIn <| (recursiveIn_evalUniversal X).comp
    ((Nat.Primrec.id.recursiveIn.pair hdom).map_primrec (Primrec.nat_iff.mp hfin))
  refine ⟨m, fun c e T hDense σ hc ↦ ?_⟩
  rw [isComputedByCode_iff] at hc
  have hfind_eq (τ : List Bool) :
      findWitFn X (Nat.pair (Nat.pair (encode c) e) (encode τ)) =
        Part.some (eSplitWitness T e hDense τ) := by
    dsimp only [findWitFn]
    have hbody : (fun p ↦
        (Nat.pair <$> Code.eval X.oracle (ofNat Code (Nat.pair (Nat.pair (encode c) e)
            (encode τ)).unpair.1.unpair.1) (encode (splitWit p).1) <*>
          Code.eval X.oracle (ofNat Code (Nat.pair (Nat.pair (encode c) e)
            (encode τ)).unpair.1.unpair.1) (encode (splitWit p).2.1)).map fun yy ↦
          validESplitWitBool (Nat.pair (Nat.pair (encode c) e) (encode τ)).unpair.1.unpair.2
            (List.ofNatBool (Nat.pair (Nat.pair (encode c) e) (encode τ)).unpair.2)
            (List.ofNatBool yy.unpair.1) (List.ofNatBool yy.unpair.2) p) =
        fun p ↦ Part.some (validESplitWitBool e τ (T (splitWit p).1) (T (splitWit p).2.1) p) :=
      funext fun p ↦ by simp [hc, Seq.seq]
    rw [hbody]; have hex := exists_validESplitWitBool T e hDense τ
    exact Part.eq_some_iff.mpr (Nat.mem_rfind.mpr
      ⟨Part.mem_some_iff.mpr (Nat.find_spec hex).symm,
        fun {_} hlt ↦ Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min hex hlt)).symm⟩)
  set a := Nat.pair (Nat.pair (encode c) e) (encode σ)
  have hiter_eq (k : ℕ) (hk : k ≤ σ.length) :
      iterDomFn X (Nat.pair a k) = Part.some (encode (eSplitDom T e hDense (σ.take k))) := by
    induction k with
    | zero => simp [iterDomFn, eSplitDom]
    | succ k ih =>
      have hklt : k < σ.length := Nat.lt_of_succ_le hk; have hprev := ih hklt.le
      simp only [iterDomFn, Nat.unpair_pair] at hprev ⊢
      rw [hprev, Part.bind_eq_bind, Part.bind_some]
      simp only [a, Nat.unpair_pair, hfind_eq, Part.map_some, List.ofNatBool_encode,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some,
        List.take_succ_eq_append_getElem hklt, eSplitDom, ofStep_append_singleton]
  have hdom_top := hiter_eq σ.length le_rfl; rw [List.take_length] at hdom_top; rw [congrFun hm a]
  simp only [a, Nat.unpair_pair, List.ofNatBool_encode] at hdom_top ⊢
  simp [Seq.seq, Part.bind_eq_bind, hdom_top, hc, eSplitSubtree]

/-- Uniform primitive recursive `X`-code transformer for `T.eSplitSubtree e hDense`. -/
noncomputable def eSplitCode (X : Set ℕ) (c : Code) (e : ℕ) : Code :=
  Code.curry (exists_masterESplitCode X).choose (Nat.pair (encode c) e)

theorem primrec₂_eSplitCode (X : Set ℕ) : Primrec₂ (eSplitCode X) :=
  Code.primrec₂_curry.comp (Primrec.const _)
    (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd)

theorem computable₂_eSplitCode (X : Set ℕ) : Computable₂ (eSplitCode X) :=
  (primrec₂_eSplitCode X).to_comp

theorem isComputedByCode_eSplitCode {T : SplittingTree} {X : Set ℕ} {c : Code} {e : ℕ}
    (hc : T.IsComputedByCode X c)
    (hDense : ∀ τ : List Bool, ∃ τ₀ τ₁ m s,
      τ <+: τ₀ ∧ τ <+: τ₁ ∧ τ ≠ τ₀ ∧ τ ≠ τ₁ ∧ splitsAtBool e (T τ₀) (T τ₁) m s = true) :
    (T.eSplitSubtree e hDense).IsComputedByCode X (eSplitCode X c e) := fun σ ↦ by
  rw [eSplitCode, Code.eval_curry]
  exact (exists_masterESplitCode X).choose_spec c e T hDense σ hc

theorem computableIn_eSplitSubtree {T : SplittingTree} {X : Set ℕ} {e : ℕ}
    (hT : ComputableIn {X.oracle} T.toFun)
    (hDense : ∀ τ : List Bool, ∃ τ₀ τ₁ m s,
      τ <+: τ₀ ∧ τ <+: τ₁ ∧ τ ≠ τ₀ ∧ τ ≠ τ₁ ∧ splitsAtBool e (T τ₀) (T τ₁) m s = true) :
    ComputableIn {X.oracle} (T.eSplitSubtree e hDense).toFun :=
  let ⟨c, hc⟩ := computableIn_iff_exists_isComputedByCode.mp hT
  computableIn_iff_exists_isComputedByCode.mpr
    ⟨eSplitCode X c e, isComputedByCode_eSplitCode hc hDense⟩

private def childRightOut (S : SplittingTree) (e : ℕ) (σ : List Bool) (q : ℕ) : ℕ :=
  ((Code.evaln (fun i ↦ ((S (σ ++ [true])).map Bool.toNat)[i]?) q.unpair.2
    (ofNat Code e) q.unpair.1).map Code.Halt.output).getD 0

private def childSplitTest (S : SplittingTree) (e : ℕ) (σ : List Bool) (q : ℕ) : Bool :=
  splitsAtBool e (S (σ ++ [false])) (S (σ ++ [true])) q.unpair.1 q.unpair.2

/-- **Spector's `e`-Splitting Computation Lemma**: if `T` is computable in `X.oracle`,
`e`-splitting is dense on `T`, `y` extends nodes on `T.eSplitSubtree e hDense` of every length,
and `z.oracle = Code.eval y.oracle (ofNat Code e)`, then `y.oracle ≤ᵀ (z.turingJoin X).oracle`. -/
theorem turingReducible_turingJoin_of_eSplitSubtree {T : SplittingTree} {X y z : Set ℕ} {e : ℕ}
    (hT : ComputableIn {X.oracle} T.toFun)
    (hDense : ∀ τ : List Bool, ∃ τ₀ τ₁ m s,
      τ <+: τ₀ ∧ τ <+: τ₁ ∧ τ ≠ τ₀ ∧ τ ≠ τ₁ ∧ splitsAtBool e (T τ₀) (T τ₁) m s = true)
    (hy : ∀ n : ℕ, ∃ σ : List Bool,
      σ.length = n ∧ Set.ExtendsOraclePrefix ((T.eSplitSubtree e hDense) σ) y)
    (hz : z.oracle = Code.eval y.oracle (ofNat Code e)) :
    y.oracle ≤ᵀ (z.turingJoin X).oracle := by
  let S := T.eSplitSubtree e hDense; let J := z.turingJoin X
  have hS : ComputableIn {J.oracle} S.toFun :=
    ComputableIn.mono_oracle (Set.oracle_turingReducible_turingJoin_right z X)
      (computableIn_eSplitSubtree hT hDense)
  have hzJ : ComputableIn {J.oracle} (z.indicator (1 : ℕ → ℕ)) :=
    ComputableIn.mono_oracle (Set.oracle_turingReducible_turingJoin_left z X)
      z.computableIn_indicator
  have hsnd1 : ComputableIn {J.oracle} (fun p : List Bool × ℕ ↦ p.2.unpair.1) :=
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).computableIn
  have hsnd2 : ComputableIn {J.oracle} (fun p : List Bool × ℕ ↦ p.2.unpair.2) :=
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).computableIn
  have hcR : ComputableIn {J.oracle} (fun p : List Bool × ℕ ↦ S (p.1 ++ [true])) :=
    hS.comp (Primrec.list_concat.comp Primrec.fst (Primrec.const true)).computableIn
  have houtU1 : ComputableIn {J.oracle} (fun p : List Bool × ℕ ↦ childRightOut S e p.1 p.2) :=
    primrec_halt_output_getD.computableIn.comp <| primrec_evaln_boolList.computableIn.comp <|
      ComputableIn.pair hcR (ComputableIn.pair hsnd2
        (ComputableIn.pair (ComputableIn.const (ofNat Code e)) hsnd1))
  have hspTest : ComputableIn₂ {J.oracle} (childSplitTest S e) :=
    primrec_splitsAtBool.computableIn.comp <| ComputableIn.pair (ComputableIn.const e) <|
      ComputableIn.pair
        (hS.comp (Primrec.list_concat.comp Primrec.fst (Primrec.const false)).computableIn) <|
      ComputableIn.pair hcR (ComputableIn.pair hsnd1 hsnd2)
  have hEx (σ : List Bool) : ∃ q : ℕ, childSplitTest S e σ q = true := by
    obtain ⟨m, s, hms⟩ := exists_splitsAtBool_eSplitSubtree_children T e hDense σ
    exact ⟨Nat.pair m s, by simpa [childSplitTest, S] using hms⟩
  have hfind := computableIn_find hspTest hEx
  let stepBranch (σ : List Bool) : List Bool :=
    let q₀ := Nat.find (hEx σ)
    σ ++ [decide (z.indicator (1 : ℕ → ℕ) q₀.unpair.1 = childRightOut S e σ q₀)]
  have hbit := Primrec.eq.decide.computableIn.comp <| ComputableIn.pair
    (hzJ.comp ((Primrec.fst.comp Primrec.unpair).computableIn.comp hfind))
    (houtU1.comp (ComputableIn.pair ComputableIn.id hfind))
  have hstepBranch : ComputableIn {J.oracle} stepBranch :=
    Primrec.list_concat.computableIn.comp (ComputableIn.pair ComputableIn.id hbit)
  have hstep2 : ComputableIn₂ {J.oracle} (fun (_ : ℕ) (p : ℕ × List Bool) ↦ stepBranch p.2) :=
    hstepBranch.comp (ComputableIn.snd.comp ComputableIn.snd)
  let branchSeq : ℕ → List Bool := Nat.rec [] fun _ σ ↦ stepBranch σ
  have hbranchSeq : ComputableIn {J.oracle} branchSeq :=
    ComputableIn.nat_rec ComputableIn.id (ComputableIn.const []) hstep2
  have hbranch_spec (n : ℕ) :
      (branchSeq n).length = n ∧ Set.ExtendsOraclePrefix (S (branchSeq n)) y := by
    induction n with
    | zero =>
      obtain ⟨σ₀, hlen₀, hext₀⟩ := hy 0
      obtain rfl := List.eq_nil_of_length_eq_zero hlen₀; exact ⟨rfl, hext₀⟩
    | succ n ih =>
      obtain ⟨hlen_n, hext_n⟩ := ih; obtain ⟨σ₁, hlen₁, hext₁⟩ := hy (n + 1)
      have hne : σ₁ ≠ [] := fun h ↦ by simp [h] at hlen₁
      have hsplit := List.dropLast_append_getLast hne
      have hdrop_len : σ₁.dropLast.length = n := by simp [hlen₁]
      have hdrop_ext : Set.ExtendsOraclePrefix (S σ₁.dropLast) y := hext₁.of_isPrefix (by
        simpa only [hsplit] using (S.prefix_append_singleton σ₁.dropLast (σ₁.getLast hne)).1)
      have hdrop_eq : σ₁.dropLast = branchSeq n := by
        rcases prefix_or_prefix_of_extendsOraclePrefix hdrop_ext hext_n with hp | hp
        · exact (S.prefix_iff.mp hp).eq_of_length (hdrop_len.trans hlen_n.symm)
        · exact ((S.prefix_iff.mp hp).eq_of_length (hlen_n.trans hdrop_len.symm)).symm
      set σ := branchSeq n; set b := σ₁.getLast hne
      have hσ₁_eq : σ₁ = σ ++ [b] := by rw [← hdrop_eq, hsplit]
      have hb_ext : Set.ExtendsOraclePrefix (S (σ ++ [b])) y := hσ₁_eq ▸ hext₁
      let q₀ := Nat.find (hEx σ)
      obtain ⟨-, -, d₀, d₁, hd₀, hd₁, hd_ne⟩ :=
        splitsAtBool_eq_true_iff.mp (Nat.find_spec (hEx σ))
      have hb_eq : decide (z.indicator (1 : ℕ → ℕ) q₀.unpair.1 = childRightOut S e σ q₀) = b := by
        have hout_eq : childRightOut S e σ q₀ = d₁.output := by rw [childRightOut, hd₁]; rfl
        rw [hout_eq]; rcases hb_val : b with _ | _
        · rw [hb_val] at hb_ext
          have hs := Code.evaln_sound hd₀ fun _ _ _ hv ↦ hb_ext.mem_oracle_of_getElem?_map hv
          rw [← hz, Set.oracle_apply, Part.mem_some_iff] at hs
          dsimp only [q₀]; rw [← hs]; exact decide_eq_false hd_ne
        · rw [hb_val] at hb_ext
          have hs := Code.evaln_sound hd₁ fun _ _ _ hv ↦ hb_ext.mem_oracle_of_getElem?_map hv
          rw [← hz, Set.oracle_apply, Part.mem_some_iff] at hs
          dsimp only [q₀]; exact decide_eq_true hs.symm
      have hnext_eq : branchSeq (n + 1) = σ ++ [b] := by
        change stepBranch σ = σ ++ [b]; simp only [stepBranch, q₀, hb_eq]
      rw [hnext_eq, ← hσ₁_eq]; exact ⟨hlen₁, hext₁⟩
  rw [Set.turingReducible_iff_computableIn_indicator]
  refine (primrec_bool_toNat.computableIn.comp <| (Primrec.list_getD false).computableIn.comp <|
    ComputableIn.pair (hS.comp (hbranchSeq.comp Primrec.succ.computableIn)) ComputableIn.id).of_eq
    fun k ↦ congrArg Part.some ?_
  obtain ⟨hlen, hext⟩ := hbranch_spec (k + 1)
  have hk_lt : k < (S (branchSeq (k + 1))).length := by
    have hle := S.length_le_length_apply (branchSeq (k + 1)); omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt,
    Set.extendsOraclePrefix_iff_indicator.mp hext k hk_lt]

end SplittingTree

end TuringDegree
