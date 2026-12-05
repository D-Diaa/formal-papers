module

public import PaperLib.Logic.ReverseMathematics.KleeneS1S9

/-!
# Kleene Recursion Theorems, Primitive Recursive Combinators, and Stage Rank

Extends `KleeneS1S9` under standard Lean axioms with:
- `HasExists2Prefix` and primitive recursive `KCode` representations
  (`KTree.total_of_primrec_univ`, `primrecCode`, `kDispatch`, `kCall`, `kIfZero`, `kLet`,
  `kExists2Shift`, and `kTree_kExists2Shift_iff`);
- `kleeneFixCode`, `kleeneParamFixCode`, and uniform/parameterized Kleene Recursion Theorems;
- `kRank`, `isBaseCode`, `kRank_eq_zero_of_isBase`, `zero_lt_kRank_of_not_isBase`,
  `KStageEval_kRank`, `not_isSuccLimit_kRank`, `le_iSup_iff_exists_le_of_not_isSuccLimit`, and
  exact stage-rank equations for all `KCode` constructors.

## Main declarations

`HasExists2Prefix`, `hasExists2Prefix_iff`, `HasExists2Prefix.apply`, `exists_hasExists2Prefix`,
`exists_not_hasExists2Prefix`, `KTree.total_of_primrec_univ`, `KTree.total_of_primrec₂_univ`,
`primrecCode`, `primrecCode_def`, `kTree_primrecCode`, `kTree_primrecCode_iff`, `kDispatch`,
`kDispatch_def`, `kTree_kDispatch_iff`, `kCall`, `kCall_def`, `kTree_kCall_iff`, `kIfZero`,
`kIfZero_def`, `kTree_kIfZero_iff`, `kLet`, `kLet_def`, `kTree_kLet_iff`, `kExists2Shift`,
`kExists2Shift_def`, `kTree_kExists2Shift`, `kTree_kExists2Shift_inv`, `kTree_kExists2Shift_iff`,
`recStepEncode`, `recStepEncode_def`, `primrec₂_recStepEncode`, `kleeneRecUniv`,
`kleeneRecUniv_def`, `kleeneFixCode`, `kleeneFixCode_def`, `primrec_kleeneFixCode_encode`,
`kleene_recursion_theorem_uniform`, `kleene_recursion_theorem`, `kleene_recursion_theorem_param`,
`kleeneParamWrap`, `kleeneParamWrap_def`, `kleeneParamFixCode`, `kleeneParamFixCode_def`,
`primrec₂_kleeneParamFixCode_encode`, `kleene_recursion_theorem_param₂`, `kRank`, `kRank_def`,
`kRank_le_of_kStageEval`, `kRank_lt_omega_one`, `kRank_lt_omega_one_iff`,
`kRank_eq_omega_one_of_not_converges`, `KStageEval_kRank`, `not_isSuccLimit_kRank`,
`le_iSup_iff_exists_le_of_not_isSuccLimit`, `isBaseCode`, `isBaseCode_def`, `isBaseCode_iff_tag`,
`kRank_eq_zero_of_isBase`, `zero_lt_kRank_of_not_isBase`, `succ_lt_omega_one`,
`kRank_zero_eq_zero`, `kRank_succ_eq_zero`, `kRank_left_eq_zero`, `kRank_right_eq_zero`,
`kRank_id_eq_zero`, `kRank_const_eq_zero`, `kRank_pair`, `kRank_comp`, `kRank_prec_zero`,
`kRank_prec_succ`, `kRank_s9`, `kRank_s8Base`, `kRank_s8Inj`.

## Source correspondence

Standard recursion-theoretic foundations for Kleene's S1--S9 computation trees formalized on
`KleeneS1S9.KCode`, `KleeneS1S9.KStageEval`, `KleeneS1S9.kStageInj`, and `KleeneS1S9.KTree`.
-/

public section

namespace KleeneS1S9

open scoped Ordinal

private theorem kEncode_zero : KCode.zero.encode = Nat.pair 0 0 := rfl

private theorem kEncode_succ : KCode.succ.encode = Nat.pair 1 0 := rfl

private theorem kEncode_left : KCode.left.encode = Nat.pair 2 0 := rfl

private theorem kEncode_right : KCode.right.encode = Nat.pair 3 0 := rfl

private theorem kEncode_id : KCode.id.encode = Nat.pair 4 0 := rfl

private theorem kEncode_const (n : ℕ) : (KCode.const n).encode = Nat.pair 5 n := rfl

private theorem kEncode_pair (c₁ c₂ : KCode) :
    (KCode.pair c₁ c₂).encode = Nat.pair 6 (Nat.pair c₁.encode c₂.encode) := rfl

private theorem kEncode_comp (c₁ c₂ : KCode) :
    (KCode.comp c₁ c₂).encode = Nat.pair 7 (Nat.pair c₁.encode c₂.encode) := rfl

private theorem kEncode_prec (c₁ c₂ : KCode) :
    (KCode.prec c₁ c₂).encode = Nat.pair 8 (Nat.pair c₁.encode c₂.encode) := rfl

private theorem kEncode_s9 : KCode.s9.encode = Nat.pair 9 0 := rfl

private theorem kEncode_s8Base (c : KCode) : (KCode.s8Base c).encode = Nat.pair 10 c.encode := rfl

private theorem kEncode_s8Inj (c : KCode) : (KCode.s8Inj c).encode = Nat.pair 11 c.encode := rfl

private theorem kStageEvalStep_iff (Fbase : (ℕ → ℕ) → ℕ) (α : Ordinal.{0})
    (ih : ∀ β < α, ℕ → ℕ → ℕ → Prop) (e x y : ℕ) :
    KStageEvalStep Fbase α ih e x y ↔
      match KCode.decodeTotal e with
      | .zero => y = 0 | .succ => y = x + 1 | .left => y = x.unpair.1
      | .right => y = x.unpair.2 | .id => y = x | .const n => y = n
      | .pair c₁ c₂ =>
          ∃ (β₁ : Ordinal.{0}) (hβ₁ : β₁ < α) (β₂ : Ordinal.{0}) (hβ₂ : β₂ < α),
            ∃ y₁ y₂, ih β₁ hβ₁ c₁.encode x y₁ ∧ ih β₂ hβ₂ c₂.encode x y₂ ∧ y = Nat.pair y₁ y₂
      | .comp c₁ c₂ =>
          ∃ (β₁ : Ordinal.{0}) (hβ₁ : β₁ < α) (β₂ : Ordinal.{0}) (hβ₂ : β₂ < α),
            ∃ z, ih β₂ hβ₂ c₂.encode x z ∧ ih β₁ hβ₁ c₁.encode z y
      | .prec c₁ c₂ => match x.unpair.2 with
          | 0 => ∃ (β : Ordinal.{0}) (hβ : β < α), ih β hβ c₁.encode x.unpair.1 y
          | k + 1 =>
              ∃ (β₁ : Ordinal.{0}) (hβ₁ : β₁ < α) (β₂ : Ordinal.{0}) (hβ₂ : β₂ < α),
                ∃ r, ih β₁ hβ₁ (KCode.prec c₁ c₂).encode (Nat.pair x.unpair.1 k) r ∧
                  ih β₂ hβ₂ c₂.encode (Nat.pair x.unpair.1 (Nat.pair k r)) y
      | .s9 => ∃ (β : Ordinal.{0}) (hβ : β < α), ih β hβ x.unpair.1 x.unpair.2 y
      | .s8Base c => ∃ (β : Ordinal.{0}) (hβ : β < α) (g : ℕ → ℕ),
          (∀ k : ℕ, ih β hβ c.encode (Nat.pair x k) (g k)) ∧ y = Fbase g
      | .s8Inj c => ∃ (β : Ordinal.{0}) (hβ : β < α) (g : ℕ → ℕ),
          (∀ k : ℕ, ih β hβ c.encode (Nat.pair x k) (g k)) ∧ y = kStageMinPair α ih g :=
  Iff.rfl

section Exists2AndPrimrec

/-- A base type-2 functional `Fbase : (ℕ → ℕ) → ℕ` realizes `kleeneExists2` on `0`-prefixed
sequences if `Fbase (0 :: g) = kleeneExists2 g` for every `g : ℕ → ℕ`. -/
@[expose] def HasExists2Prefix (Fbase : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ g : ℕ → ℕ, Fbase (fun k ↦ match k with | 0 => 0 | k + 1 => g k) = kleeneExists2 g

/-- Definitional characterization of `HasExists2Prefix`. -/
@[simp, grind =] theorem hasExists2Prefix_iff {Fbase : (ℕ → ℕ) → ℕ} : HasExists2Prefix Fbase ↔
    ∀ g : ℕ → ℕ, Fbase (fun k ↦ match k with | 0 => 0 | k + 1 => g k) = kleeneExists2 g := Iff.rfl

/-- Applying a `HasExists2Prefix` base oracle to a `0`-prefixed sequence yields
`kleeneExists2 g`. -/
theorem HasExists2Prefix.apply {Fbase : (ℕ → ℕ) → ℕ} (hEx : HasExists2Prefix Fbase) (g : ℕ → ℕ) :
    Fbase (fun k ↦ match k with | 0 => 0 | k + 1 => g k) = kleeneExists2 g := hEx g

/-- Witness that `HasExists2Prefix` is satisfiable on `(ℕ → ℕ) → ℕ`. -/
theorem exists_hasExists2Prefix : ∃ Fbase : (ℕ → ℕ) → ℕ, HasExists2Prefix Fbase :=
  ⟨fun h ↦ kleeneExists2 (fun k ↦ h (k + 1)), fun _ ↦ rfl⟩

/-- Witness that `HasExists2Prefix` is nontrivial on `(ℕ → ℕ) → ℕ`. -/
theorem exists_not_hasExists2Prefix : ∃ Fbase : (ℕ → ℕ) → ℕ, ¬ HasExists2Prefix Fbase :=
  ⟨fun _ ↦ 2, fun h ↦ absurd
    ((h (fun _ ↦ 0)).trans ((kleeneExists2_eq_zero_iff _).mpr ⟨0, rfl⟩)) (by decide)⟩

private theorem kTree_total_of_natPrimrec_univ {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ c : KCode, ∀ (Fbase Finj : (ℕ → ℕ) → ℕ) (x : ℕ), KTree Fbase Finj c.encode x (f x) := by
  induction hf with
  | zero => exact ⟨.zero, fun _ _ _ ↦ KTree.zero_encode⟩
  | succ => exact ⟨.succ, fun _ _ _ ↦ KTree.succ⟩
  | left => exact ⟨.left, fun _ _ _ ↦ KTree.left⟩
  | right => exact ⟨.right, fun _ _ _ ↦ KTree.right⟩
  | pair _ _ ihf ihg =>
    let ⟨cf, hcf⟩ := ihf; let ⟨cg, hcg⟩ := ihg
    exact ⟨.pair cf cg, fun _ _ _ ↦ KTree.pair (hcf _ _ _) (hcg _ _ _)⟩
  | comp _ _ ihf ihg =>
    let ⟨cf, hcf⟩ := ihf; let ⟨cg, hcg⟩ := ihg
    exact ⟨.comp cf cg, fun _ _ _ ↦ KTree.comp (hcg _ _ _) (hcf _ _ _)⟩
  | @prec f g _ _ ihf ihg =>
    let ⟨cf, hcf⟩ := ihf; let ⟨cg, hcg⟩ := ihg
    refine ⟨.prec cf cg, fun Fbase Finj x ↦ ?_⟩
    rw [← Nat.pair_unpair x]; generalize x.unpair.1 = a; generalize x.unpair.2 = n
    induction n with
    | zero => simpa [Nat.unpaired] using KTree.prec_zero (hcf Fbase Finj a)
    | succ k ihk => simpa [Nat.unpaired] using KTree.prec_succ ihk (hcg Fbase Finj _)

/-- Every primitive recursive unary function is represented by an oracle-independent `KCode`. -/
theorem KTree.total_of_primrec_univ {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ c : KCode, ∀ (Fbase Finj : (ℕ → ℕ) → ℕ) (x : ℕ), KTree Fbase Finj c.encode x (f x) :=
  kTree_total_of_natPrimrec_univ (Primrec.nat_iff.mp hf)

/-- Every primitive recursive binary function is represented by an oracle-independent `KCode`. -/
theorem KTree.total_of_primrec₂_univ {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    ∃ c : KCode, ∀ (Fbase Finj : (ℕ → ℕ) → ℕ) (a b : ℕ),
      KTree Fbase Finj c.encode (Nat.pair a b) (f a b) :=
  let ⟨c, hc⟩ := KTree.total_of_primrec_univ (Primrec₂.unpaired.mpr hf)
  ⟨c, fun Fbase Finj a b ↦ by simpa [Nat.unpaired] using hc Fbase Finj (Nat.pair a b)⟩

/-- Canonical oracle-independent `KCode` representing a primitive recursive function `f`. -/
noncomputable def primrecCode {f : ℕ → ℕ} (hf : Primrec f) : KCode :=
  Classical.choose (KTree.total_of_primrec_univ hf)

/-- Definitional equation for `primrecCode`. -/
theorem primrecCode_def {f : ℕ → ℕ} (hf : Primrec f) :
    primrecCode hf = Classical.choose (KTree.total_of_primrec_univ hf) := by
  dsimp only [primrecCode]

/-- Evaluation of `primrecCode hf` computes `f x` for arbitrary oracles `Fbase` and `Finj`. -/
theorem kTree_primrecCode {f : ℕ → ℕ} (hf : Primrec f) {Fbase Finj : (ℕ → ℕ) → ℕ}
    (x : ℕ) : KTree Fbase Finj (primrecCode hf).encode x (f x) :=
  Classical.choose_spec (KTree.total_of_primrec_univ hf) Fbase Finj x

/-- Full characterization of `primrecCode hf` in `KTree` as `y = f x`. -/
@[simp] theorem kTree_primrecCode_iff {f : ℕ → ℕ} (hf : Primrec f) {Fbase Finj : (ℕ → ℕ) → ℕ}
    {x y : ℕ} : KTree Fbase Finj (primrecCode hf).encode x y ↔ y = f x :=
  ⟨fun h ↦ KTree.det h (kTree_primrecCode hf x), fun h ↦ h ▸ kTree_primrecCode hf x⟩

/-- Primitive recursive code-dispatch combinator evaluating `(f x).encode` on input `x`. -/
@[expose] noncomputable def kDispatch (f : ℕ → KCode)
    (hf : Primrec (fun x ↦ (f x).encode)) : KCode :=
  .comp .s9 (.pair (primrecCode hf) .id)

/-- Definitional equation for `kDispatch`. -/
theorem kDispatch_def (f : ℕ → KCode) (hf : Primrec (fun x ↦ (f x).encode)) :
    kDispatch f hf = .comp .s9 (.pair (primrecCode hf) .id) := rfl

/-- Evaluation characterization of `kDispatch` in `KTree`. -/
theorem kTree_kDispatch_iff {f : ℕ → KCode} (hf : Primrec (fun x ↦ (f x).encode))
    {Fbase Finj : (ℕ → ℕ) → ℕ} {x y : ℕ} :
    KTree Fbase Finj (kDispatch f hf).encode x y ↔ KTree Fbase Finj (f x).encode x y := by
  simp only [kDispatch_def, KTree.comp_iff, KTree.pair_iff, kTree_primrecCode_iff, KTree.id_iff,
    KTree.s9_iff]
  exact ⟨fun ⟨_, ⟨_, _, rfl, rfl, rfl⟩, h⟩ ↦ by simpa using h,
    fun h ↦ ⟨Nat.pair (f x).encode x, ⟨_, _, rfl, rfl, rfl⟩, by simpa using h⟩⟩

/-- Combinator calling the code-argument pair `(f x).unpair` via `KCode.s9`. -/
@[expose] noncomputable def kCall {f : ℕ → ℕ} (hf : Primrec f) : KCode :=
  .comp .s9 (primrecCode hf)

/-- Definitional equation for `kCall`. -/
theorem kCall_def {f : ℕ → ℕ} (hf : Primrec f) : kCall hf = .comp .s9 (primrecCode hf) := rfl

/-- Evaluation characterization of `kCall` in `KTree`. -/
theorem kTree_kCall_iff {f : ℕ → ℕ} (hf : Primrec f) {Fbase Finj : (ℕ → ℕ) → ℕ} {x y : ℕ} :
    KTree Fbase Finj (kCall hf).encode x y ↔ KTree Fbase Finj (f x).unpair.1 (f x).unpair.2 y := by
  simp only [kCall_def, KTree.comp_iff, kTree_primrecCode_iff, KTree.s9_iff]
  exact ⟨fun ⟨_, hz, h⟩ ↦ hz ▸ h, fun h ↦ ⟨f x, rfl, h⟩⟩

/-- Strict conditional combinator evaluating `cCond`, branching on whether its output is `0`. -/
@[expose] noncomputable def kIfZero (cCond cZero cNonzero : KCode) : KCode :=
  let hSel : Primrec (fun p : ℕ ↦ if p.unpair.1 = 0 then cZero.encode else cNonzero.encode) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (.const 0))
      (.const cZero.encode) (.const cNonzero.encode)
  .comp (.comp .s9 (.pair (primrecCode hSel) .right)) (.pair cCond .id)

/-- Definitional equation for `kIfZero`. -/
theorem kIfZero_def (cCond cZero cNonzero : KCode) :
    kIfZero cCond cZero cNonzero =
      let hSel : Primrec (fun p : ℕ ↦ if p.unpair.1 = 0 then cZero.encode else cNonzero.encode) :=
        Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (.const 0))
          (.const cZero.encode) (.const cNonzero.encode)
      .comp (.comp .s9 (.pair (primrecCode hSel) .right)) (.pair cCond .id) := rfl

/-- Evaluation characterization of `kIfZero` in `KTree`. -/
theorem kTree_kIfZero_iff {cCond cZero cNonzero : KCode} {Fbase Finj : (ℕ → ℕ) → ℕ}
    {x y : ℕ} : KTree Fbase Finj (kIfZero cCond cZero cNonzero).encode x y ↔
      ∃ b, KTree Fbase Finj cCond.encode x b ∧
        ((b = 0 ∧ KTree Fbase Finj cZero.encode x y) ∨
         (b ≠ 0 ∧ KTree Fbase Finj cNonzero.encode x y)) := by
  dsimp only [kIfZero]; simp only [KTree.comp_iff, KTree.pair_iff, KTree.id_iff,
    kTree_primrecCode_iff, KTree.right_iff, KTree.s9_iff]
  constructor
  · rintro ⟨_, ⟨b, _, hb, rfl, rfl⟩, ⟨_, ⟨_, _, rfl, rfl, rfl⟩, hs⟩⟩
    by_cases h0 : b = 0 <;> simp only [Nat.unpair_pair, h0, ↓reduceIte] at hs
    · exact ⟨b, hb, .inl ⟨h0, hs⟩⟩
    · exact ⟨b, hb, .inr ⟨h0, hs⟩⟩
  · rintro ⟨b, hb, (⟨rfl, h⟩ | ⟨hne, h⟩)⟩
    · exact ⟨_, ⟨0, x, hb, rfl, rfl⟩, _, ⟨cZero.encode, x, by simp, by simp, rfl⟩, by simpa using h⟩
    · exact ⟨_, ⟨b, x, hb, rfl, rfl⟩, _, ⟨cNonzero.encode, x, by simp [hne], by simp, rfl⟩,
        by simpa [hne] using h⟩

/-- Sequential binding combinator passing `(x, z)` to `cSecond` where `z` is `cFirst x`. -/
@[expose] noncomputable def kLet (cFirst cSecond : KCode) : KCode :=
  .comp cSecond (.pair .id cFirst)

/-- Definitional equation for `kLet`. -/
theorem kLet_def (cFirst cSecond : KCode) :
    kLet cFirst cSecond = .comp cSecond (.pair .id cFirst) := rfl

/-- Evaluation characterization of `kLet` in `KTree`. -/
theorem kTree_kLet_iff {cFirst cSecond : KCode} {Fbase Finj : (ℕ → ℕ) → ℕ} {x y : ℕ} :
    KTree Fbase Finj (kLet cFirst cSecond).encode x y ↔
      ∃ z, KTree Fbase Finj cFirst.encode x z ∧
        KTree Fbase Finj cSecond.encode (Nat.pair x z) y := by
  simp only [kLet_def, KTree.comp_iff, KTree.pair_iff, KTree.id_iff]
  exact ⟨fun ⟨_, ⟨_, z, rfl, hz, rfl⟩, hs⟩ ↦ ⟨z, hz, hs⟩,
    fun ⟨z, hz, hs⟩ ↦ ⟨Nat.pair x z, ⟨x, z, rfl, hz, rfl⟩, hs⟩⟩

/-- Shifted `s8Base` combinator querying `Fbase` on the `0`-prefixed sequence `k ↦ cBody (x, k)`. -/
@[expose] noncomputable def kExists2Shift (cBody : KCode) : KCode :=
  let body : KCode := .comp cBody (primrecCode <| Primrec₂.natPair.comp
    (Primrec.fst.comp Primrec.unpair)
    (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.unpair) (.const 1)))
  let hDisp : Primrec (fun p : ℕ ↦ (if p.unpair.2 = 0 then KCode.zero else body).encode) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (.const 0))
      (.const KCode.zero.encode) (.const body.encode)).of_eq fun p ↦ by split_ifs <;> rfl
  .s8Base (kDispatch (fun p ↦ if p.unpair.2 = 0 then KCode.zero else body) hDisp)

/-- Definitional equation for `kExists2Shift`. -/
theorem kExists2Shift_def (cBody : KCode) :
    kExists2Shift cBody =
      let body : KCode := .comp cBody (primrecCode <| Primrec₂.natPair.comp
        (Primrec.fst.comp Primrec.unpair)
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.unpair) (.const 1)))
      let hDisp : Primrec (fun p : ℕ ↦ (if p.unpair.2 = 0 then KCode.zero else body).encode) :=
        (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (.const 0))
          (.const KCode.zero.encode) (.const body.encode)).of_eq fun p ↦ by split_ifs <;> rfl
      .s8Base (kDispatch (fun p ↦ if p.unpair.2 = 0 then KCode.zero else body) hDisp) := rfl

/-- Forward evaluation of `kExists2Shift cBody` computes `kleeneExists2 g` under `HasExists2Prefix`
for arbitrary injective oracle `Finj`. -/
theorem kTree_kExists2Shift {cBody : KCode} {Fbase : (ℕ → ℕ) → ℕ}
    (hEx : HasExists2Prefix Fbase) {Finj : (ℕ → ℕ) → ℕ} {x : ℕ} {g : ℕ → ℕ}
    (hg : ∀ k, KTree Fbase Finj cBody.encode (Nat.pair x k) (g k)) :
    KTree Fbase Finj (kExists2Shift cBody).encode x (kleeneExists2 g) := by
  rw [kExists2Shift_def, ← hEx.apply g]
  refine KTree.s8Base fun m ↦ (kTree_kDispatch_iff _).mpr <| match m with
    | 0 => by simp [KTree.zero_iff]
    | k + 1 => by
      simp only [Nat.unpair_pair, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        KTree.comp_iff, kTree_primrecCode_iff, Nat.add_sub_cancel]; exact ⟨_, rfl, hg k⟩

/-- Inversion lemma for `kExists2Shift cBody` in `KTree` under `HasExists2Prefix` for arbitrary
injective oracle `Finj`. -/
theorem kTree_kExists2Shift_inv {cBody : KCode} {Fbase : (ℕ → ℕ) → ℕ}
    (hEx : HasExists2Prefix Fbase) {Finj : (ℕ → ℕ) → ℕ} {x y : ℕ}
    (h : KTree Fbase Finj (kExists2Shift cBody).encode x y) :
    ∃ g : ℕ → ℕ, (∀ k : ℕ, KTree Fbase Finj cBody.encode (Nat.pair x k) (g k)) ∧
      y = kleeneExists2 g := by
  rw [kExists2Shift_def, KTree.s8Base_iff] at h
  obtain ⟨hseq, hh, rfl⟩ := h
  have h0 : hseq 0 = 0 := by
    have hz := (kTree_kDispatch_iff _).mp (hh 0)
    simpa [Nat.unpair_pair, KTree.zero_iff] using hz
  refine ⟨fun k ↦ hseq (k + 1), fun k ↦ ?_,
    (congrArg Fbase <|
      (funext fun | 0 => h0 | _ + 1 => rfl :
        hseq = fun k ↦ match k with | 0 => 0 | k + 1 => hseq (k + 1))).trans
      (hEx.apply (fun k ↦ hseq (k + 1)))⟩
  have hk := (kTree_kDispatch_iff _).mp (hh (k + 1))
  simp only [Nat.unpair_pair, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    KTree.comp_iff, kTree_primrecCode_iff, Nat.add_sub_cancel] at hk
  obtain ⟨_, rfl, hc⟩ := hk
  exact hc

/-- Full characterization of `kExists2Shift cBody` in `KTree` under `HasExists2Prefix` for
arbitrary injective oracle `Finj`. -/
theorem kTree_kExists2Shift_iff {cBody : KCode} {Fbase : (ℕ → ℕ) → ℕ}
    (hEx : HasExists2Prefix Fbase) {Finj : (ℕ → ℕ) → ℕ} {x y : ℕ} :
    KTree Fbase Finj (kExists2Shift cBody).encode x y ↔
      ∃ g : ℕ → ℕ, (∀ k : ℕ, KTree Fbase Finj cBody.encode (Nat.pair x k) (g k)) ∧
        y = kleeneExists2 g :=
  ⟨kTree_kExists2Shift_inv hEx, fun ⟨_, hg, hy⟩ ↦ hy ▸ kTree_kExists2Shift hEx hg⟩

end Exists2AndPrimrec

section RecursionTheorem

/-- Diagonal self-application index transformer used in Kleene's Second Recursion Theorem. -/
@[expose] def recStepEncode (u e : ℕ) : ℕ :=
  (KCode.smn (KCode.smn (KCode.decodeTotal u) u) e).encode

/-- Definitional equation for `recStepEncode`. -/
theorem recStepEncode_def (u e : ℕ) :
    recStepEncode u e = (KCode.smn (KCode.smn (KCode.decodeTotal u) u) e).encode := rfl

/-- `recStepEncode` is binary primitive recursive. -/
theorem primrec₂_recStepEncode : Primrec₂ recStepEncode :=
  KCode.primrec_encode.comp₂ <| KCode.primrec₂_smn.comp₂
    (KCode.primrec₂_smn.comp₂ (KCode.primrec_decodeTotal.comp Primrec₂.left) Primrec₂.left)
    Primrec₂.right

/-- Universal self-referential `KCode` driving `kleeneFixCode`. -/
@[expose] noncomputable def kleeneRecUniv : KCode :=
  let hu := Primrec.fst.comp Primrec.unpair
  let he := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  let hx := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  .comp .s9 (primrecCode (Primrec₂.natPair.comp he
    (Primrec₂.natPair.comp (primrec₂_recStepEncode.comp hu he) hx)))

/-- Definitional equation for `kleeneRecUniv`. -/
theorem kleeneRecUniv_def : kleeneRecUniv =
    let hu := Primrec.fst.comp Primrec.unpair
    let he := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
    let hx := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
    .comp .s9 (primrecCode (Primrec₂.natPair.comp he
      (Primrec₂.natPair.comp (primrec₂_recStepEncode.comp hu he) hx))) := rfl

/-- Uniform fixed-point `KCode` builder for Kleene's Second Recursion Theorem, via `KCode.smn`. -/
@[expose] noncomputable def kleeneFixCode (e : ℕ) : KCode :=
  KCode.smn (KCode.smn kleeneRecUniv kleeneRecUniv.encode) e

/-- Definitional equation for `kleeneFixCode`. -/
theorem kleeneFixCode_def (e : ℕ) :
    kleeneFixCode e = KCode.smn (KCode.smn kleeneRecUniv kleeneRecUniv.encode) e := rfl

/-- The Gödel code of `kleeneFixCode e` is primitive recursive in `e`. -/
theorem primrec_kleeneFixCode_encode : Primrec (fun e : ℕ ↦ (kleeneFixCode e).encode) :=
  KCode.primrec_encode.comp <| KCode.primrec₂_smn.comp (.const _) Primrec.id

/-- Uniform Kleene Second Recursion Theorem for any raw code `e : ℕ` and arbitrary oracles. -/
theorem kleene_recursion_theorem_uniform (Fbase Finj : (ℕ → ℕ) → ℕ) (e x y : ℕ) :
    KTree Fbase Finj (kleeneFixCode e).encode x y ↔
      KTree Fbase Finj e (Nat.pair (kleeneFixCode e).encode x) y := by
  dsimp only [kleeneFixCode]; rw [KTree.smn, KTree.smn]; dsimp only [kleeneRecUniv]
  rw [KTree.comp_iff]; simp only [kTree_primrecCode_iff, KTree.s9_iff, Nat.unpair_pair,
    recStepEncode_def, KCode.decodeTotal_encode]
  exact ⟨fun ⟨_, rfl, h⟩ ↦ by simpa using h, fun h ↦ ⟨_, rfl, by simpa using h⟩⟩

/-- Kleene's Second Recursion Theorem for every `c : KCode` and arbitrary oracles. -/
theorem kleene_recursion_theorem (Fbase Finj : (ℕ → ℕ) → ℕ) (c : KCode) :
    ∃ e_fix : KCode, ∀ x y : ℕ,
      KTree Fbase Finj e_fix.encode x y ↔ KTree Fbase Finj c.encode (Nat.pair e_fix.encode x) y :=
  ⟨kleeneFixCode c.encode, kleene_recursion_theorem_uniform Fbase Finj c.encode⟩

/-- Parameterized/uniform Kleene Recursion Theorem: a primitive-recursively coded `KCode`
computes the fixed-point index `e_fix` for every input code `e`. -/
theorem kleene_recursion_theorem_param :
    ∃ rec : KCode, ∀ (Fbase Finj : (ℕ → ℕ) → ℕ) (e : ℕ),
      ∃ e_fix : ℕ, KTree Fbase Finj rec.encode e e_fix ∧
        ∀ x y : ℕ, KTree Fbase Finj e_fix x y ↔ KTree Fbase Finj e (Nat.pair e_fix x) y :=
  ⟨primrecCode primrec_kleeneFixCode_encode, fun Fbase Finj e ↦
    ⟨(kleeneFixCode e).encode, kTree_primrecCode primrec_kleeneFixCode_encode e,
      kleene_recursion_theorem_uniform Fbase Finj e⟩⟩

/-- Parameterized wrapper `KCode` re-associating `((cCode, a), (self, x))` into
`(cCode, (self, (a, x)))`. -/
@[expose] noncomputable def kleeneParamWrap : KCode :=
  let hc := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  let ha := Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  let hs := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  let hx := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  .comp .s9 (primrecCode (Primrec₂.natPair.comp hc
    (Primrec₂.natPair.comp hs (Primrec₂.natPair.comp ha hx))))

/-- Definitional equation for `kleeneParamWrap`. -/
theorem kleeneParamWrap_def : kleeneParamWrap =
    let hc := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
    let ha := Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
    let hs := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
    let hx := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
    .comp .s9 (primrecCode (Primrec₂.natPair.comp hc
      (Primrec₂.natPair.comp hs (Primrec₂.natPair.comp ha hx)))) := rfl

/-- Parameterized fixed-point `KCode` fixing an auxiliary parameter `a` in `(self, (a, x))`. -/
@[expose] noncomputable def kleeneParamFixCode (cCode a : ℕ) : KCode :=
  kleeneFixCode (KCode.smn kleeneParamWrap (Nat.pair cCode a)).encode

/-- Definitional equation for `kleeneParamFixCode`. -/
theorem kleeneParamFixCode_def (cCode a : ℕ) :
    kleeneParamFixCode cCode a =
      kleeneFixCode (KCode.smn kleeneParamWrap (Nat.pair cCode a)).encode := rfl

/-- The Gödel encoding of `kleeneParamFixCode` is binary primitive recursive. -/
theorem primrec₂_kleeneParamFixCode_encode :
    Primrec₂ (fun cCode a : ℕ ↦ (kleeneParamFixCode cCode a).encode) :=
  primrec_kleeneFixCode_encode.comp₂ <| KCode.primrec_encode.comp₂ <|
    KCode.primrec₂_smn.comp₂ (.const kleeneParamWrap) Primrec₂.natPair

/-- Parameterized Recursion Theorem with explicit parameter `a` passed as `(e_fix, (a, x))`. -/
theorem kleene_recursion_theorem_param₂ (Fbase Finj : (ℕ → ℕ) → ℕ) (cCode a x y : ℕ) :
    KTree Fbase Finj (kleeneParamFixCode cCode a).encode x y ↔
      KTree Fbase Finj cCode (Nat.pair (kleeneParamFixCode cCode a).encode (Nat.pair a x)) y := by
  dsimp only [kleeneParamFixCode]; rw [kleene_recursion_theorem_uniform, KTree.smn]
  dsimp only [kleeneParamWrap]; rw [KTree.comp_iff]
  simp only [kTree_primrecCode_iff, KTree.s9_iff, Nat.unpair_pair]
  exact ⟨fun ⟨_, rfl, h⟩ ↦ by simpa using h, fun h ↦ ⟨_, rfl, by simpa using h⟩⟩

end RecursionTheorem

section OrdinalRank

/-- Least countable ordinal stage `β < ω₁` at which `e` converges on `x` under `KStageEval Fbase`,
or `ω₁` if `(e, x)` diverges. -/
noncomputable def kRank (Fbase : (ℕ → ℕ) → ℕ) (e x : ℕ) : Ordinal.{0} := by
  classical
  exact if h : ∃ β : Ordinal.{0}, β < ω₁ ∧ ∃ y : ℕ, KStageEval Fbase β e x y then
    wellFounded_lt.min {β : Ordinal.{0} | β < ω₁ ∧ ∃ y : ℕ, KStageEval Fbase β e x y} h
  else ω₁

/-- Definitional equation for `kRank`. -/
theorem kRank_def (Fbase : (ℕ → ℕ) → ℕ) (e x : ℕ) :
    kRank Fbase e x =
      @dite _ (∃ β : Ordinal.{0}, β < ω₁ ∧ ∃ y : ℕ, KStageEval Fbase β e x y)
        (Classical.propDecidable _)
        (fun h ↦ wellFounded_lt.min
          {β : Ordinal.{0} | β < ω₁ ∧ ∃ y : ℕ, KStageEval Fbase β e x y} h)
        (fun _ ↦ ω₁) := by
  dsimp only [kRank]

/-- Any countable ordinal stage witnessing convergence of `(e, x)` bounds `kRank Fbase e x` from
above. -/
theorem kRank_le_of_kStageEval {Fbase : (ℕ → ℕ) → ℕ} {β : Ordinal.{0}} (hβ : β < ω₁)
    {e x y : ℕ} (hev : KStageEval Fbase β e x y) : kRank Fbase e x ≤ β := by
  have h : ∃ γ : Ordinal.{0}, γ < ω₁ ∧ ∃ z : ℕ, KStageEval Fbase γ e x z := ⟨β, hβ, y, hev⟩
  dsimp only [kRank]; rw [dite_eq_left h]
  exact WellFoundedLT.min_le (s := {γ : Ordinal.{0} | γ < ω₁ ∧ ∃ z : ℕ, KStageEval Fbase γ e x z})
    (x := β) ⟨hβ, y, hev⟩

/-- If `(e, x)` converges in `KEval Fbase`, then `kRank Fbase e x < ω₁`. -/
theorem kRank_lt_omega_one {Fbase : (ℕ → ℕ) → ℕ} {e x y : ℕ} (hev : KEval Fbase e x y) :
    kRank Fbase e x < ω₁ :=
  let ⟨_, hβ, hst⟩ := kEval_iff_exists_stage.mp hev
  lt_of_le_of_lt (kRank_le_of_kStageEval hβ hst) hβ

/-- Characterization of convergence in `KEval Fbase` as `kRank Fbase e x < ω₁`. -/
theorem kRank_lt_omega_one_iff {Fbase : (ℕ → ℕ) → ℕ} {e x : ℕ} :
    kRank Fbase e x < ω₁ ↔ ∃ y : ℕ, KEval Fbase e x y := by
  refine ⟨fun hlt ↦ ?_, fun ⟨_, hy⟩ ↦ kRank_lt_omega_one hy⟩
  by_cases h : ∃ β : Ordinal.{0}, β < ω₁ ∧ ∃ y : ℕ, KStageEval Fbase β e x y
  · obtain ⟨β, hβ, y, hst⟩ := h; exact ⟨y, kEval_iff_exists_stage.mpr ⟨β, hβ, hst⟩⟩
  · dsimp only [kRank] at hlt; rw [dite_eq_right h] at hlt; exact absurd hlt (lt_irrefl ω₁)

/-- If `(e, x)` diverges in `KEval Fbase`, then `kRank Fbase e x = ω₁`. -/
theorem kRank_eq_omega_one_of_not_converges {Fbase : (ℕ → ℕ) → ℕ} {e x : ℕ}
    (hdiv : ∀ y : ℕ, ¬ KEval Fbase e x y) : kRank Fbase e x = ω₁ := by
  have h : ¬ ∃ β : Ordinal.{0}, β < ω₁ ∧ ∃ y : ℕ, KStageEval Fbase β e x y :=
    fun ⟨β, hβ, y, hst⟩ ↦ hdiv y (kEval_iff_exists_stage.mpr ⟨β, hβ, hst⟩)
  dsimp only [kRank]; rw [dite_eq_right h]

/-- If `KEval Fbase e x y`, then `KStageEval Fbase (kRank Fbase e x) e x y`. -/
theorem KStageEval_kRank {Fbase : (ℕ → ℕ) → ℕ} {e x y : ℕ} (hev : KEval Fbase e x y) :
    KStageEval Fbase (kRank Fbase e x) e x y := by
  obtain ⟨β, hβ, hst⟩ := kEval_iff_exists_stage.mp hev
  have h : ∃ γ : Ordinal.{0}, γ < ω₁ ∧ ∃ z : ℕ, KStageEval Fbase γ e x z := ⟨β, hβ, y, hst⟩
  dsimp only [kRank]; rw [dite_eq_left h]
  obtain ⟨_, hz⟩ := (wellFounded_lt.min_mem
    {γ : Ordinal.{0} | γ < ω₁ ∧ ∃ z : ℕ, KStageEval Fbase γ e x z} h).2
  rwa [KStageEval.det_two hz hst] at hz

/-- The stage rank `kRank Fbase e x` of any converging computation is never a limit ordinal. -/
theorem not_isSuccLimit_kRank {Fbase : (ℕ → ℕ) → ℕ} {e x y : ℕ} (hev : KEval Fbase e x y) :
    ¬ Order.IsSuccLimit (kRank Fbase e x) := by
  intro hlim; obtain ⟨β, hβ, hstβ⟩ := (KStageEval_limit_iff hlim).mp (KStageEval_kRank hev)
  exact absurd (lt_of_le_of_lt (kRank_le_of_kStageEval
    (lt_trans hβ (kRank_lt_omega_one hev)) hstβ) hβ) (lt_irrefl _)

/-- For a non-limit ordinal `α : Ordinal.{0}` and any nonempty family `r : ι → Ordinal.{0}`,
`α ≤ ⨆ m, r m` holds if and only if `∃ m, α ≤ r m`. -/
theorem le_iSup_iff_exists_le_of_not_isSuccLimit {ι : Type*} [Nonempty ι] [Small.{0} ι]
    {α : Ordinal.{0}} (hα : ¬ Order.IsSuccLimit α) (r : ι → Ordinal.{0}) :
    α ≤ ⨆ m, r m ↔ ∃ m, α ≤ r m := by
  refine ⟨fun hle ↦ ?_, fun ⟨m, hm⟩ ↦ le_trans hm (Ordinal.le_iSup r m)⟩
  by_cases h0 : α = 0
  · subst h0; exact ⟨Classical.arbitrary ι, bot_le⟩
  · have hsucc : Order.succ (Ordinal.pred α) = α := Ordinal.succ_pred_eq_iff_not_isSuccPrelimit.mpr
      fun hp ↦ hα (Ordinal.isSuccLimit_iff.mpr ⟨h0, hp⟩)
    rw [← hsucc, Order.succ_le_iff, Ordinal.lt_iSup_iff] at hle
    obtain ⟨m, hm⟩ := hle; exact ⟨m, by rw [← hsucc, Order.succ_le_iff]; exact hm⟩

/-- Boolean predicate identifying the six base S1–S7 atomic `KCode` constructors. -/
@[expose] def isBaseCode : KCode → Bool
  | .zero | .succ | .left | .right | .id | .const _ => true | _ => false

/-- Definitional equation for `isBaseCode`. -/
theorem isBaseCode_def (c : KCode) :
    isBaseCode c = match c with
      | .zero | .succ | .left | .right | .id | .const _ => true | _ => false := rfl

/-- Characterization of `isBaseCode` by the Gödel tag `c.encode.unpair.1 ≤ 5`. -/
theorem isBaseCode_iff_tag {c : KCode} : isBaseCode c = true ↔ c.encode.unpair.1 ≤ 5 := by
  cases c <;> simp [isBaseCode, kEncode_zero, kEncode_succ, kEncode_left, kEncode_right,
    kEncode_id, kEncode_const, kEncode_pair, kEncode_comp, kEncode_prec, kEncode_s9,
    kEncode_s8Base, kEncode_s8Inj]

/-- Any base code has stage rank `0`. -/
theorem kRank_eq_zero_of_isBase {Fbase : (ℕ → ℕ) → ℕ} {e x : ℕ}
    (hb : isBaseCode (KCode.decodeTotal e) = true) : kRank Fbase e x = 0 := by
  have hstep : ∃ y, KStageEval Fbase 0 e x y := by
    cases hdec : KCode.decodeTotal e <;> simp only [hdec, isBaseCode] at hb
    all_goals try exact absurd hb Bool.false_ne_true
    · exact ⟨0, by rw [KStageEval_eq, kStageEvalStep_iff]; simp [hdec]⟩
    · exact ⟨x + 1, by rw [KStageEval_eq, kStageEvalStep_iff]; simp [hdec]⟩
    · exact ⟨x.unpair.1, by rw [KStageEval_eq, kStageEvalStep_iff]; simp [hdec]⟩
    · exact ⟨x.unpair.2, by rw [KStageEval_eq, kStageEvalStep_iff]; simp [hdec]⟩
    · exact ⟨x, by rw [KStageEval_eq, kStageEvalStep_iff]; simp [hdec]⟩
    · rename_i n; exact ⟨n, by rw [KStageEval_eq, kStageEvalStep_iff]; simp [hdec]⟩
  exact le_antisymm (kRank_le_of_kStageEval (Cardinal.isSuccLimit_omega 1).bot_lt
    hstep.choose_spec) bot_le

/-- Any non-base code has strictly positive stage rank. -/
theorem zero_lt_kRank_of_not_isBase {Fbase : (ℕ → ℕ) → ℕ} {e x : ℕ}
    (hnb : isBaseCode (KCode.decodeTotal e) = false) : 0 < kRank Fbase e x :=
  (em (∃ y, KEval Fbase e x y)).elim
    (fun hconv ↦ by
      have hst := KStageEval_kRank hconv.choose_spec
      rw [KStageEval_eq, kStageEvalStep_iff] at hst
      cases hdec : KCode.decodeTotal e <;>
          simp [hdec, isBaseCode] at hnb <;> simp only [hdec] at hst
      case prec =>
        cases hxp : x.unpair.2 <;> simp only [hxp] at hst <;>
          rcases hst with ⟨_, hβ, _⟩ <;> exact lt_of_le_of_lt bot_le hβ
      all_goals rcases hst with ⟨_, hβ, _⟩; exact lt_of_le_of_lt bot_le hβ)
    fun hconv ↦ by
      rw [kRank_eq_omega_one_of_not_converges (not_exists.mp hconv)]
      exact (Cardinal.isSuccLimit_omega 1).bot_lt

/-- Every countable ordinal has countable successor `Order.succ α < ω₁`. -/
theorem succ_lt_omega_one {α : Ordinal.{0}} (hα : α < ω₁) : Order.succ α < ω₁ :=
  (Cardinal.isSuccLimit_omega 1).succ_lt hα

/-- Base codes decoding to `.zero` always have stage rank `0`. -/
theorem kRank_zero_eq_zero {Fbase : (ℕ → ℕ) → ℕ} {e x : ℕ} (he : KCode.decodeTotal e = .zero) :
    kRank Fbase e x = 0 := kRank_eq_zero_of_isBase (by simp [he, isBaseCode])

/-- `KCode.succ` always has stage rank `0`. -/
theorem kRank_succ_eq_zero {Fbase : (ℕ → ℕ) → ℕ} (x : ℕ) :
    kRank Fbase KCode.succ.encode x = 0 := kRank_eq_zero_of_isBase (by simp [isBaseCode])

/-- `KCode.left` always has stage rank `0`. -/
theorem kRank_left_eq_zero {Fbase : (ℕ → ℕ) → ℕ} (x : ℕ) :
    kRank Fbase KCode.left.encode x = 0 := kRank_eq_zero_of_isBase (by simp [isBaseCode])

/-- `KCode.right` always has stage rank `0`. -/
theorem kRank_right_eq_zero {Fbase : (ℕ → ℕ) → ℕ} (x : ℕ) :
    kRank Fbase KCode.right.encode x = 0 := kRank_eq_zero_of_isBase (by simp [isBaseCode])

/-- `KCode.id` always has stage rank `0`. -/
theorem kRank_id_eq_zero {Fbase : (ℕ → ℕ) → ℕ} (x : ℕ) :
    kRank Fbase KCode.id.encode x = 0 := kRank_eq_zero_of_isBase (by simp [isBaseCode])

/-- `KCode.const n` always has stage rank `0`. -/
theorem kRank_const_eq_zero {Fbase : (ℕ → ℕ) → ℕ} (n x : ℕ) :
    kRank Fbase (KCode.const n).encode x = 0 := kRank_eq_zero_of_isBase (by simp [isBaseCode])

private theorem kRank_lt_of_stage {Fbase : (ℕ → ℕ) → ℕ} {β α : Ordinal.{0}}
    (hβ : β < α) (hα : α < ω₁) {e x y} (hs : KStageEval Fbase β e x y) :
    kRank Fbase e x < α := lt_of_le_of_lt (kRank_le_of_kStageEval (lt_trans hβ hα) hs) hβ

private theorem kRank_succ_one_aux {Fbase : (ℕ → ℕ) → ℕ} {e x e' x' y}
    (h' : kRank Fbase e' x' < ω₁) (hev : KEval Fbase e x y)
    (hub : KStageEvalStep Fbase (Order.succ (kRank Fbase e' x')) (fun γ _ ↦ KStageEval Fbase γ)
      e x y)
    (hlb : ∀ {β : Ordinal.{0}}, KStageEvalStep Fbase β (fun γ _ ↦ KStageEval Fbase γ) e x y →
      ∃ γ < β, KStageEval Fbase γ e' x' y) :
    kRank Fbase e x = Order.succ (kRank Fbase e' x') := by
  refine le_antisymm
    (kRank_le_of_kStageEval (succ_lt_omega_one h') (by rw [KStageEval_eq]; exact hub)) ?_
  obtain ⟨γ, hγ, hs⟩ := hlb (by rw [← KStageEval_eq]; exact KStageEval_kRank hev)
  exact Order.succ_le_iff.mpr (kRank_lt_of_stage hγ (kRank_lt_omega_one hev) hs)

private theorem kRank_succ_two_aux {Fbase : (ℕ → ℕ) → ℕ} {e x e₁ x₁ e₂ x₂ y}
    (h₁ : kRank Fbase e₁ x₁ < ω₁) (h₂ : kRank Fbase e₂ x₂ < ω₁) (hev : KEval Fbase e x y)
    (hub : KStageEvalStep Fbase (Order.succ (max (kRank Fbase e₁ x₁) (kRank Fbase e₂ x₂)))
      (fun γ _ ↦ KStageEval Fbase γ) e x y)
    (hlb : ∀ {β : Ordinal.{0}}, KStageEvalStep Fbase β (fun γ _ ↦ KStageEval Fbase γ) e x y →
      ∃ γ₁ < β, ∃ γ₂ < β, (∃ y₁, KStageEval Fbase γ₁ e₁ x₁ y₁) ∧
        (∃ y₂, KStageEval Fbase γ₂ e₂ x₂ y₂)) :
    kRank Fbase e x = Order.succ (max (kRank Fbase e₁ x₁) (kRank Fbase e₂ x₂)) := by
  refine le_antisymm
    (kRank_le_of_kStageEval (succ_lt_omega_one (max_lt h₁ h₂))
      (by rw [KStageEval_eq]; exact hub)) ?_
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, ⟨_, hs₁⟩, ⟨_, hs₂⟩⟩ :=
    hlb (by rw [← KStageEval_eq]; exact KStageEval_kRank hev)
  have hlt := kRank_lt_omega_one hev
  exact Order.succ_le_iff.mpr
    (max_lt (kRank_lt_of_stage hγ₁ hlt hs₁) (kRank_lt_of_stage hγ₂ hlt hs₂))

private theorem kRank_s8_aux {Fbase : (ℕ → ℕ) → ℕ} {c : KCode} {e x y_ub y_ev}
    (hg_lt : ∀ k, kRank Fbase c.encode (Nat.pair x k) < ω₁) (hev : KEval Fbase e x y_ev)
    (hub : KStageEvalStep Fbase (Order.succ (⨆ k, kRank Fbase c.encode (Nat.pair x k)))
      (fun γ _ ↦ KStageEval Fbase γ) e x y_ub)
    (hlb : ∀ {β : Ordinal.{0}}, KStageEvalStep Fbase β (fun γ _ ↦ KStageEval Fbase γ) e x y_ev →
      ∃ γ < β, ∃ g' : ℕ → ℕ, ∀ k, KStageEval Fbase γ c.encode (Nat.pair x k) (g' k)) :
    kRank Fbase e x = Order.succ (⨆ k, kRank Fbase c.encode (Nat.pair x k)) := by
  refine le_antisymm (kRank_le_of_kStageEval
    (succ_lt_omega_one (Ordinal.iSup_lt_omega_one hg_lt))
    (by rw [KStageEval_eq]; exact hub)) ?_
  obtain ⟨γ, hγ, g', hg'⟩ := hlb (by rw [← KStageEval_eq]; exact KStageEval_kRank hev)
  exact Order.succ_le_iff.mpr (lt_of_le_of_lt (Ordinal.iSup_le fun k ↦
    kRank_le_of_kStageEval (lt_trans hγ (kRank_lt_omega_one hev)) (hg' k)) hγ)

/-- Exact stage rank formula for a converging `KCode.pair`. -/
theorem kRank_pair {Fbase : (ℕ → ℕ) → ℕ} {c₁ c₂ : KCode} {x y₁ y₂ : ℕ}
    (h₁ : KEval Fbase c₁.encode x y₁) (h₂ : KEval Fbase c₂.encode x y₂) :
    kRank Fbase (KCode.pair c₁ c₂).encode x =
      Order.succ (max (kRank Fbase c₁.encode x) (kRank Fbase c₂.encode x)) :=
  kRank_succ_two_aux (kRank_lt_omega_one h₁) (kRank_lt_omega_one h₂)
    (kTree_iff_kEval.mp (KTree.pair (kTree_iff_kEval.mpr h₁) (kTree_iff_kEval.mpr h₂)))
    (by simp only [kStageEvalStep_iff, KCode.decodeTotal_encode]
        exact ⟨_, Order.lt_succ_of_le (le_max_left _ _), _, Order.lt_succ_of_le (le_max_right _ _),
          y₁, y₂, KStageEval_kRank h₁, KStageEval_kRank h₂, rfl⟩)
    fun hst ↦ by
      simp only [kStageEvalStep_iff, KCode.decodeTotal_encode] at hst
      obtain ⟨β₁, hβ₁, β₂, hβ₂, a, b, hs₁, hs₂, _⟩ := hst
      exact ⟨β₁, hβ₁, β₂, hβ₂, ⟨a, hs₁⟩, ⟨b, hs₂⟩⟩

/-- Exact stage rank formula for a converging `KCode.comp`. -/
theorem kRank_comp {Fbase : (ℕ → ℕ) → ℕ} {c₁ c₂ : KCode} {x z y : ℕ}
    (h₂ : KEval Fbase c₂.encode x z) (h₁ : KEval Fbase c₁.encode z y) :
    kRank Fbase (KCode.comp c₁ c₂).encode x =
      Order.succ (max (kRank Fbase c₂.encode x) (kRank Fbase c₁.encode z)) :=
  kRank_succ_two_aux (kRank_lt_omega_one h₂) (kRank_lt_omega_one h₁)
    (kTree_iff_kEval.mp (KTree.comp (kTree_iff_kEval.mpr h₂) (kTree_iff_kEval.mpr h₁)))
    (by simp only [kStageEvalStep_iff, KCode.decodeTotal_encode]
        exact ⟨_, Order.lt_succ_of_le (le_max_right _ _), _, Order.lt_succ_of_le (le_max_left _ _),
          z, KStageEval_kRank h₂, KStageEval_kRank h₁⟩)
    fun hst ↦ by
      simp only [kStageEvalStep_iff, KCode.decodeTotal_encode] at hst
      obtain ⟨β₁, hβ₁, β₂, hβ₂, z', hs₂, hs₁⟩ := hst
      obtain rfl : z' = z := KStageEval.det_two hs₂ (KStageEval_kRank h₂)
      exact ⟨β₂, hβ₂, β₁, hβ₁, ⟨z', hs₂⟩, ⟨y, hs₁⟩⟩

/-- Exact stage rank formula for a converging `KCode.prec` at `0`. -/
theorem kRank_prec_zero {Fbase : (ℕ → ℕ) → ℕ} {c₁ c₂ : KCode} {a y : ℕ}
    (h : KEval Fbase c₁.encode a y) :
    kRank Fbase (KCode.prec c₁ c₂).encode (Nat.pair a 0) = Order.succ (kRank Fbase c₁.encode a) :=
  kRank_succ_one_aux (kRank_lt_omega_one h)
    (kTree_iff_kEval.mp (KTree.prec_zero (kTree_iff_kEval.mpr h)))
    (by simp only [kStageEvalStep_iff, KCode.decodeTotal_encode, Nat.unpair_pair]
        exact ⟨_, Order.lt_succ _, KStageEval_kRank h⟩)
    fun hst ↦ by simpa [kStageEvalStep_iff, KCode.decodeTotal_encode, Nat.unpair_pair] using hst

/-- Exact stage rank formula for a converging `KCode.prec` at `k + 1`. -/
theorem kRank_prec_succ {Fbase : (ℕ → ℕ) → ℕ} {c₁ c₂ : KCode} {a k r y : ℕ}
    (h₁ : KEval Fbase (KCode.prec c₁ c₂).encode (Nat.pair a k) r)
    (h₂ : KEval Fbase c₂.encode (Nat.pair a (Nat.pair k r)) y) :
    kRank Fbase (KCode.prec c₁ c₂).encode (Nat.pair a (k + 1)) =
      Order.succ (max (kRank Fbase (KCode.prec c₁ c₂).encode (Nat.pair a k))
        (kRank Fbase c₂.encode (Nat.pair a (Nat.pair k r)))) :=
  kRank_succ_two_aux (kRank_lt_omega_one h₁) (kRank_lt_omega_one h₂)
    (kTree_iff_kEval.mp (KTree.prec_succ (kTree_iff_kEval.mpr h₁) (kTree_iff_kEval.mpr h₂)))
    (by simp only [kStageEvalStep_iff, KCode.decodeTotal_encode, Nat.unpair_pair]
        exact ⟨_, Order.lt_succ_of_le (le_max_left _ _), _, Order.lt_succ_of_le (le_max_right _ _),
          r, KStageEval_kRank h₁, KStageEval_kRank h₂⟩)
    fun hst ↦ by
      simp only [kStageEvalStep_iff, KCode.decodeTotal_encode, Nat.unpair_pair] at hst
      obtain ⟨β₁, hβ₁, β₂, hβ₂, r', hs₁, hs₂⟩ := hst
      obtain rfl : r' = r := KStageEval.det_two hs₁ (KStageEval_kRank h₁)
      exact ⟨β₁, hβ₁, β₂, hβ₂, ⟨r', hs₁⟩, ⟨y, hs₂⟩⟩

/-- Exact stage rank formula for a converging `KCode.s9`. -/
theorem kRank_s9 {Fbase : (ℕ → ℕ) → ℕ} {e' x' y : ℕ} (h : KEval Fbase e' x' y) :
    kRank Fbase KCode.s9.encode (Nat.pair e' x') = Order.succ (kRank Fbase e' x') :=
  kRank_succ_one_aux (kRank_lt_omega_one h) (kTree_iff_kEval.mp (KTree.s9 (kTree_iff_kEval.mpr h)))
    (by simp only [kStageEvalStep_iff, KCode.decodeTotal_encode, Nat.unpair_pair]
        exact ⟨_, Order.lt_succ _, KStageEval_kRank h⟩)
    fun hst ↦ by simpa [kStageEvalStep_iff, KCode.decodeTotal_encode, Nat.unpair_pair] using hst

/-- Exact stage rank formula for a converging `KCode.s8Base`. -/
theorem kRank_s8Base {Fbase : (ℕ → ℕ) → ℕ} {c : KCode} {x : ℕ} {g : ℕ → ℕ}
    (hg : ∀ k : ℕ, KEval Fbase c.encode (Nat.pair x k) (g k)) :
    kRank Fbase (KCode.s8Base c).encode x =
      Order.succ (⨆ k : ℕ, kRank Fbase c.encode (Nat.pair x k)) :=
  kRank_s8_aux (fun k ↦ kRank_lt_omega_one (hg k))
    (kTree_iff_kEval.mp (KTree.s8Base fun k ↦ kTree_iff_kEval.mpr (hg k)))
    (by simp only [kStageEvalStep_iff, KCode.decodeTotal_encode]; exact ⟨_, Order.lt_succ _, g,
          fun k ↦ KStageEval.mono (Ordinal.le_iSup _ k) (KStageEval_kRank (hg k)), rfl⟩)
    (fun hst ↦ by
      simp only [kStageEvalStep_iff, KCode.decodeTotal_encode] at hst
      obtain ⟨β, hβ, g', hg', _⟩ := hst; exact ⟨β, hβ, g', hg'⟩)

/-- Exact stage rank formula for a converging `KCode.s8Inj`. -/
theorem kRank_s8Inj {Fbase : (ℕ → ℕ) → ℕ} {c : KCode} {x : ℕ} {g : ℕ → ℕ}
    (hg : ∀ k : ℕ, KEval Fbase c.encode (Nat.pair x k) (g k)) :
    kRank Fbase (KCode.s8Inj c).encode x =
      Order.succ (⨆ k : ℕ, kRank Fbase c.encode (Nat.pair x k)) :=
  kRank_s8_aux (fun k ↦ kRank_lt_omega_one (hg k))
    (kTree_iff_kEval.mp (KTree.s8Inj fun k ↦ kTree_iff_kEval.mpr (hg k)))
    (y_ub := kStageMinPair (Order.succ (⨆ k, kRank Fbase c.encode (Nat.pair x k)))
      (fun β _ ↦ KStageEval Fbase β) g)
    (by simp only [kStageEvalStep_iff, KCode.decodeTotal_encode]; exact ⟨_, Order.lt_succ _, g,
          fun k ↦ KStageEval.mono (Ordinal.le_iSup _ k) (KStageEval_kRank (hg k)), rfl⟩)
    (fun hst ↦ by
      simp only [kStageEvalStep_iff, KCode.decodeTotal_encode] at hst
      obtain ⟨β, hβ, g', hg', _⟩ := hst; exact ⟨β, hβ, g', hg'⟩)

end OrdinalRank

end KleeneS1S9
