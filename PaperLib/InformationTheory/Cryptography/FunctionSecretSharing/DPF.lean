module

public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import Mathlib.Algebra.Ring.BooleanRing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform

/-!
# Tree-based distributed point functions

A two-party *distributed point function* (DPF) splits the point function `f_{α,β}` on `d`-bit
inputs (value `β` at `α`, zero elsewhere) into two short keys `k₀, k₁` such that
`Eval(k₀, x) ⊕ Eval(k₁, x) = f_{α,β}(x)` for every `x`, while each key alone is computationally
indistinguishable from a random key. This module formalizes the tree construction of
Boyle–Gilboa–Ishai (CCS 2016) for one-bit outputs, built from a length-doubling generator
`G : {0,1}^λ → {0,1}^{2λ+2}` whose output is parsed as `s_L ‖ t_L ‖ s_R ‖ t_R`.

Both parties walk down the binary tree along their input. On the path to `α` their control bits
differ, and the level correction words, applied exactly when the control bit is set, keep them
different on the path and make the two states equal as soon as the input leaves the path. The
output correction `cwOut = β ⊕ s₀[0] ⊕ s₁[0]` masks `β` with the leaf seeds of both parties, so in
a single key it is hidden by the other party's (pseudorandom) leaf seed bit.

## Main definitions

* `pointFn`: the point function `f_{α,β}`.
* `DPFKey`, `encDPFKey`: keys and their injective flat wire encoding.
* `dpfGen`, `dpfEval`: the BGI16 key generator and evaluator.
* `uniformDPFKeyWord`: the encoding of a uniformly random key with a given control bit.

## Main results

* `dpfEval_xor_eq_pointFn`: perfect correctness, for every generator and every `λ`.
* `dpfKey_bitLength_eq`: keys have exactly `(d + 1) λ + 2 d + 2` bits.
* `dpf_singleKey_indistinguishable`: if `G` is a pseudorandom generator, each party's key is
  computationally indistinguishable from `uniformDPFKeyWord`, by a `d`-hop hybrid argument with one
  uniform strict PPT reduction to `G` per level (`isPPT_hopReduction`).
* `dpf_keys_indistinguishable`: hence the keys of a party for any two point functions are
  computationally indistinguishable.

## Implementation notes

Seeds are lists of bits; all seed slices and seed XORs are padded or truncated to exactly `λ` bits,
so keys are well formed for an arbitrary generator. The key stores the initial control bit, which
equals the party index, so the ideal key word `uniformDPFKeyWord d λ b` carries that bit `b`; all
other fields are uniform.

## References

* E. Boyle, N. Gilboa, Y. Ishai, *Function Secret Sharing*, EUROCRYPT 2015,
  doi:10.1007/978-3-662-46803-6_12.
* E. Boyle, N. Gilboa, Y. Ishai, *Function Secret Sharing: Improvements and Extensions*,
  CCS 2016, doi:10.1145/2976749.2978429, Figure 1.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.FunctionSecretSharing

open Cslib Cslib.Crypto Cslib.Probability Cslib.BitString Turing.MultiTapeTM

/-! ### Point functions and bit-string helpers -/

/-- The point function `f_{α,β}` on `d`-bit inputs: the value `β` at `α` and zero elsewhere. -/
def pointFn {d : ℕ} {G : Type*} [Zero G] (α : Fin d → Bool) (β : G) (x : Fin d → Bool) : G :=
  if x = α then β else 0

theorem pointFn_apply {d : ℕ} {G : Type*} [Zero G] (α : Fin d → Bool) (β : G)
    (x : Fin d → Bool) : pointFn α β x = if x = α then β else 0 := by
  rw [pointFn]

/-- The `n` bits of `w` starting at position `off`, padded with `false` past the end of `w`. -/
def chunk (w : List Bool) (off n : ℕ) : List Bool :=
  (List.range n).map fun i => w.getD (off + i) false

/-- Bitwise XOR of the first `n` bits of `u` and `v`, padded with `false`. -/
def xorBits (n : ℕ) (u v : List Bool) : List Bool :=
  (List.range n).map fun i => u.getD i false ^^ v.getD i false

@[simp] theorem length_chunk (w : List Bool) (off n : ℕ) : (chunk w off n).length = n := by
  simp [chunk]

@[simp] theorem length_xorBits (n : ℕ) (u v : List Bool) : (xorBits n u v).length = n := by
  simp [xorBits]

theorem getD_chunk {w : List Bool} {off n i : ℕ} (hi : i < n) :
    (chunk w off n).getD i false = w.getD (off + i) false := by
  simp [chunk, hi]

theorem getD_xorBits {n i : ℕ} (u v : List Bool) (hi : i < n) :
    (xorBits n u v).getD i false = (u.getD i false ^^ v.getD i false) := by
  simp [xorBits, hi]

theorem xorBits_comm (n : ℕ) (u v : List Bool) : xorBits n u v = xorBits n v u := by
  simp [xorBits, Bool.xor_comm]

/-- A list of length `n` is recovered from its padded reads. -/
theorem map_range_getD {n : ℕ} {v : List Bool} (hv : v.length = n) :
    (List.range n).map (fun i => v.getD i false) = v := by
  subst hv
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.getElem?_eq_getElem h₂]

theorem xorBits_xorBits_cancel {n : ℕ} (u : List Bool) {v : List Bool} (hv : v.length = n) :
    xorBits n u (xorBits n v u) = v := by
  conv_rhs => rw [← map_range_getD hv]
  rw [xorBits]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [getD_xorBits _ _ hi]
  cases u.getD i false <;> cases v.getD i false <;> rfl

theorem chunk_append_zero {l r : List Bool} {n : ℕ} (hl : l.length = n) :
    chunk (l ++ r) 0 n = l := by
  conv_rhs => rw [← map_range_getD hl]
  unfold chunk
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp [List.getElem?_append_left (hl ▸ hi : i < l.length)]

/-! ### One level of the BGI tree -/

/-- The seed half `s_L` (`bit = false`) or `s_R` (`bit = true`) of an expansion
`s_L ‖ t_L ‖ s_R ‖ t_R` with `n`-bit seeds. -/
def expSeed (n : ℕ) (w : List Bool) (bit : Bool) : List Bool :=
  chunk w (if bit then n + 1 else 0) n

/-- The control bit `t_L` (`bit = false`) or `t_R` (`bit = true`) of an expansion. -/
def expCtrl (n : ℕ) (w : List Bool) (bit : Bool) : Bool :=
  w.getD (if bit then 2 * n + 1 else n) false

@[simp] theorem length_expSeed (n : ℕ) (w : List Bool) (bit : Bool) :
    (expSeed n w bit).length = n := by
  simp [expSeed]

/-- A level correction word: a seed correction and the left and right control corrections. -/
abbrev CorrectionWord := List Bool × Bool × Bool

/-- The control correction on the side `bit`. -/
def cwCtrl (cw : CorrectionWord) (bit : Bool) : Bool := if bit then cw.2.2 else cw.2.1

/-- The BGI16 correction word at a level whose path bit is `a`, from the two parties' expansions:
the seeds of the losing side `!a` are XORed, and the control corrections make the control bits of
the two parties differ on the kept side and agree on the losing side. -/
def levelCW (n : ℕ) (a : Bool) (w₀ w₁ : List Bool) : CorrectionWord :=
  (xorBits n (expSeed n w₀ (!a)) (expSeed n w₁ (!a)),
    expCtrl n w₀ false ^^ expCtrl n w₁ false ^^ !a,
    expCtrl n w₀ true ^^ expCtrl n w₁ true ^^ a)

theorem levelCW_comm (n : ℕ) (a : Bool) (w₀ w₁ : List Bool) :
    levelCW n a w₀ w₁ = levelCW n a w₁ w₀ := by
  simp only [levelCW, xorBits_comm n (expSeed n w₀ _), Prod.mk.injEq, true_and]
  constructor <;> cases expCtrl n w₀ _ <;> cases expCtrl n w₁ _ <;> rfl

@[simp] theorem length_levelCW (n : ℕ) (a : Bool) (w₀ w₁ : List Bool) :
    (levelCW n a w₀ w₁).1.length = n := by
  simp [levelCW]

/-- One evaluation step from an expansion `w`, control bit `t` and correction word `cw`, moving to
the child `x`: the corrections are applied exactly when `t = true`. -/
def stepW (n : ℕ) (w : List Bool) (t : Bool) (cw : CorrectionWord) (x : Bool) :
    List Bool × Bool :=
  (if t then xorBits n (expSeed n w x) cw.1 else expSeed n w x,
    expCtrl n w x ^^ (t && cwCtrl cw x))

/-- One evaluation step from a state `(seed, control bit)`, expanding the seed with `G`. -/
def step (G : List Bool → List Bool) (n : ℕ) (σ : List Bool × Bool) (cw : CorrectionWord)
    (x : Bool) : List Bool × Bool :=
  stepW n (G σ.1) σ.2 cw x

@[simp] theorem length_stepW (n : ℕ) (w : List Bool) (t : Bool) (cw : CorrectionWord) (x : Bool) :
    (stepW n w t cw x).1.length = n := by
  unfold stepW; split <;> simp

/-- On the path, the two control bits keep differing. -/
theorem stepW_ctrl_on_path (n : ℕ) (a : Bool) (w₀ w₁ : List Bool) {t₀ t₁ : Bool}
    (ht : (t₀ ^^ t₁) = true) :
    ((stepW n w₀ t₀ (levelCW n a w₀ w₁) a).2 ^^ (stepW n w₁ t₁ (levelCW n a w₀ w₁) a).2) =
      true := by
  simp only [stepW, cwCtrl, levelCW]
  cases a <;> cases t₀ <;> cases t₁ <;> cases expCtrl n w₀ false <;> cases expCtrl n w₁ false <;>
    cases expCtrl n w₀ true <;> cases expCtrl n w₁ true <;> simp_all

/-- Off the path, the two parties reach the same state. -/
theorem stepW_off_path (n : ℕ) (a : Bool) (w₀ w₁ : List Bool) {t₀ t₁ : Bool}
    (ht : (t₀ ^^ t₁) = true) :
    stepW n w₀ t₀ (levelCW n a w₀ w₁) (!a) = stepW n w₁ t₁ (levelCW n a w₀ w₁) (!a) := by
  cases t₀ <;> cases t₁ <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false,
    Bool.not_true, Bool.false_eq_true] at ht
  · simp only [stepW, levelCW, cwCtrl, Prod.mk.injEq, Bool.false_and, Bool.xor_false,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨(xorBits_xorBits_cancel _ (length_expSeed _ _ _)).symm, ?_⟩
    cases a <;> simp <;> cases expCtrl n w₀ _ <;> cases expCtrl n w₁ _ <;> rfl
  · simp only [stepW, levelCW, cwCtrl, Prod.mk.injEq, Bool.false_and, Bool.xor_false,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [xorBits_comm n (expSeed n w₀ _) (expSeed n w₁ _)]
      exact xorBits_xorBits_cancel _ (length_expSeed _ _ _)
    · cases a <;> simp

/-- The leaf output: the first seed bit, corrected by the output correction word when the
control bit is set. -/
def leafOut (σ : List Bool × Bool) (cwOut : Bool) : Bool :=
  σ.1.headD false ^^ (σ.2 && cwOut)

/-! ### Keys, generation and evaluation -/

/-- A BGI16 tree-DPF key for `d`-bit inputs: the initial seed and control bit, one correction word
per level and the output correction. All seed corrections have the length of the initial seed. -/
structure DPFKey (d : ℕ) where
  /-- The initial seed `s^{(0)}`. -/
  seed : List Bool
  /-- The initial control bit `t^{(0)}`, the party index. -/
  ctrl : Bool
  /-- The correction word of each level. -/
  cw : Fin d → CorrectionWord
  /-- The output correction word. -/
  cwOut : Bool
  /-- Every seed correction has the length of the initial seed. -/
  length_cw : ∀ ℓ, (cw ℓ).1.length = seed.length

/-- The correction words and the output correction produced by the generator, starting from the
two parties' states `σ₀` and `σ₁` and following the path `α`. -/
def genCWs (G : List Bool → List Bool) (n : ℕ) (β : Bool) :
    (d : ℕ) → (Fin d → Bool) → List Bool × Bool → List Bool × Bool →
      (Fin d → CorrectionWord) × Bool
  | 0, _, σ₀, σ₁ => (Fin.elim0, β ^^ σ₀.1.headD false ^^ σ₁.1.headD false)
  | d + 1, α, σ₀, σ₁ =>
    let cw := levelCW n (α 0) (G σ₀.1) (G σ₁.1)
    let rest := genCWs G n β d (Fin.tail α) (step G n σ₀ cw (α 0)) (step G n σ₁ cw (α 0))
    (Fin.cons cw rest.1, rest.2)

theorem length_genCWs (G : List Bool → List Bool) (n : ℕ) (β : Bool) :
    ∀ (d : ℕ) (α : Fin d → Bool) (σ₀ σ₁ : List Bool × Bool) (ℓ : Fin d),
      ((genCWs G n β d α σ₀ σ₁).1 ℓ).1.length = n
  | 0, _, _, _, ℓ => ℓ.elim0
  | d + 1, α, σ₀, σ₁, ℓ => by
    refine Fin.cases ?_ (fun ℓ => ?_) ℓ
    · simp [genCWs]
    · simpa [genCWs] using length_genCWs G n β d _ _ _ ℓ

/-- The generator is symmetric in the two parties' states. -/
theorem genCWs_comm (G : List Bool → List Bool) (n : ℕ) (β : Bool) :
    ∀ (d : ℕ) (α : Fin d → Bool) (σ₀ σ₁ : List Bool × Bool),
      genCWs G n β d α σ₀ σ₁ = genCWs G n β d α σ₁ σ₀
  | 0, _, σ₀, σ₁ => by
    simp only [genCWs, Prod.mk.injEq, true_and]
    cases σ₀.1.headD false <;> cases σ₁.1.headD false <;> rfl
  | d + 1, α, σ₀, σ₁ => by
    simp only [genCWs]
    rw [levelCW_comm n (α 0) (G σ₀.1), genCWs_comm G n β d]

/-- **The BGI16 tree-DPF key generator.** Sample two independent `lam`-bit seeds, give the control
bits `false` and `true`, and derive the correction words level by level along `α`. The output
correction `β ⊕ s₀[0] ⊕ s₁[0]` masks `β` with the leaf seeds. -/
noncomputable def dpfGen (G : List Bool → List Bool) (lam d : ℕ) (α : Fin d → Bool) (β : Bool) :
    ProbComp (DPFKey d × DPFKey d) := do
  let v₀ ← ProbComp.uniform (Fin lam → Bool)
  let v₁ ← ProbComp.uniform (Fin lam → Bool)
  let r := genCWs G lam β d α (List.ofFn v₀, false) (List.ofFn v₁, true)
  pure (⟨List.ofFn v₀, false, r.1, r.2, fun ℓ => by simp [r, length_genCWs]⟩,
    ⟨List.ofFn v₁, true, r.1, r.2, fun ℓ => by simp [r, length_genCWs]⟩)

/-- Walk down the tree along `x`, applying the correction word of each level. -/
def evalPath (G : List Bool → List Bool) (n : ℕ) :
    (d : ℕ) → (Fin d → CorrectionWord) → (Fin d → Bool) → List Bool × Bool → List Bool × Bool
  | 0, _, _, σ => σ
  | d + 1, cw, x, σ => evalPath G n d (Fin.tail cw) (Fin.tail x) (step G n σ (cw 0) (x 0))

/-- **BGI16 tree-DPF evaluation** of a key at `x`. -/
def dpfEval (G : List Bool → List Bool) (lam : ℕ) {d : ℕ} (k : DPFKey d) (x : Fin d → Bool) :
    Bool :=
  leafOut (evalPath G lam d k.cw x (k.seed, k.ctrl)) k.cwOut

private theorem pointFn_cons {d : ℕ} (α x : Fin (d + 1) → Bool) (β : Bool) (h : x 0 = α 0) :
    pointFn α β x = pointFn (Fin.tail α) β (Fin.tail x) := by
  unfold pointFn
  congr 1
  apply propext
  constructor
  · rintro rfl; rfl
  · intro ht
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail α, h, ht]

private theorem pointFn_of_ne {d : ℕ} (α x : Fin (d + 1) → Bool) (β : Bool) (h : x 0 ≠ α 0) :
    pointFn α β x = false := by
  have hx : x ≠ α := fun hx => h (by rw [hx])
  simp [pointFn, hx]
  rfl

/-- The core correctness invariant: from two states whose control bits differ, the two leaf
outputs XOR to the point function. -/
theorem leafOut_xor_eq_pointFn (G : List Bool → List Bool) (n : ℕ) (β : Bool) :
    ∀ (d : ℕ) (α x : Fin d → Bool) (σ₀ σ₁ : List Bool × Bool), (σ₀.2 ^^ σ₁.2) = true →
      (leafOut (evalPath G n d (genCWs G n β d α σ₀ σ₁).1 x σ₀) (genCWs G n β d α σ₀ σ₁).2 ^^
        leafOut (evalPath G n d (genCWs G n β d α σ₀ σ₁).1 x σ₁) (genCWs G n β d α σ₀ σ₁).2) =
        pointFn α β x
  | 0, α, x, σ₀, σ₁, ht => by
    have hx : x = α := funext fun i => i.elim0
    subst hx
    simp only [evalPath, genCWs, leafOut, pointFn, ↓reduceIte]
    revert ht
    cases σ₀.2 <;> cases σ₁.2 <;> cases σ₀.1.headD false <;> cases σ₁.1.headD false <;>
      cases β <;> simp
  | d + 1, α, x, σ₀, σ₁, ht => by
    simp only [evalPath, genCWs, Fin.tail_cons, Fin.cons_zero]
    by_cases hx : x 0 = α 0
    · rw [pointFn_cons α x β hx, hx]
      exact leafOut_xor_eq_pointFn G n β d _ _ _ _ (stepW_ctrl_on_path n (α 0) _ _ ht)
    · have hxa : x 0 = !α 0 := by cases h : x 0 <;> cases h' : α 0 <;> simp_all
      rw [pointFn_of_ne α x β hx, hxa]
      simp only [step]
      rw [stepW_off_path n (α 0) (G σ₀.1) (G σ₁.1) ht]
      exact Bool.xor_self _

/-- **BGI16 correctness.** For every pair of keys in the support of the generator and every input,
the XOR of the two evaluations is the point function `f_{α,β}`. -/
theorem dpfEval_xor_eq_pointFn (G : List Bool → List Bool) (lam d : ℕ) (α : Fin d → Bool)
    (β : Bool) {k₀ k₁ : DPFKey d} (hk : (k₀, k₁) ∈ (ProbComp.eval (dpfGen G lam d α β)).support)
    (x : Fin d → Bool) :
    (dpfEval G lam k₀ x ^^ dpfEval G lam k₁ x) = pointFn α β x := by
  simp only [dpfGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind, PMF.support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq, exists_prop] at hk
  obtain ⟨v₀, -, v₁, -, rfl, rfl⟩ := hk
  exact leafOut_xor_eq_pointFn G lam β d α x _ _ rfl

/-! ### Wire format of keys -/

/-- A correction word as `seed correction ‖ t_L correction ‖ t_R correction`. -/
def cwWord (cw : CorrectionWord) : List Bool := cw.1 ++ [cw.2.1, cw.2.2]

/-- The correction words of all levels, concatenated in level order. -/
def cwsWord : (d : ℕ) → (Fin d → CorrectionWord) → List Bool
  | 0, _ => []
  | d + 1, c => cwWord (c 0) ++ cwsWord d (Fin.tail c)

/-- The flat encoding `seed ‖ ctrl ‖ cw₀ ‖ ⋯ ‖ cw_{d-1} ‖ cwOut` of a key. -/
def encodeKey {d : ℕ} (k : DPFKey d) : List Bool :=
  k.seed ++ k.ctrl :: (cwsWord d k.cw ++ [k.cwOut])

/-- Read a correction word with `n`-bit seed correction from the front of a word. -/
def decodeCW (n : ℕ) (w : List Bool) : CorrectionWord :=
  (chunk w 0 n, w.getD n false, w.getD (n + 1) false)

/-- Read `d` consecutive correction words with `n`-bit seed corrections. -/
def decodeCWs (n : ℕ) : (d : ℕ) → List Bool → Fin d → CorrectionWord
  | 0, _ => Fin.elim0
  | d + 1, w => Fin.cons (decodeCW n w) (decodeCWs n d (w.drop (n + 2)))

theorem length_decodeCWs (n : ℕ) : ∀ (d : ℕ) (w : List Bool) (ℓ : Fin d),
    (decodeCWs n d w ℓ).1.length = n
  | 0, _, ℓ => ℓ.elim0
  | d + 1, w, ℓ => by
    refine Fin.cases ?_ (fun ℓ => ?_) ℓ
    · simp [decodeCWs, decodeCW]
    · simpa [decodeCWs] using length_decodeCWs n d _ ℓ

/-- Parse a key word with `lam`-bit seeds. -/
def decodeDPFKey (d lam : ℕ) (w : List Bool) : DPFKey d where
  seed := chunk w 0 lam
  ctrl := w.getD lam false
  cw := decodeCWs lam d (w.drop (lam + 1))
  cwOut := w.getLastD false
  length_cw ℓ := by simp [length_decodeCWs]

@[simp] theorem length_cwWord (cw : CorrectionWord) : (cwWord cw).length = cw.1.length + 2 := by
  simp [cwWord]

theorem length_cwsWord {n : ℕ} : ∀ {d : ℕ} {c : Fin d → CorrectionWord},
    (∀ ℓ, (c ℓ).1.length = n) → (cwsWord d c).length = d * (n + 2)
  | 0, _, _ => by simp [cwsWord]
  | d + 1, c, hc => by
    simp only [cwsWord, List.length_append, length_cwWord, hc 0,
      length_cwsWord (c := Fin.tail c) (fun ℓ => hc ℓ.succ)]
    ring

/-- The exact length of an encoded key: `(d + 1) · |seed| + 2 d + 2`. -/
theorem length_encodeKey {d : ℕ} (k : DPFKey d) :
    (encodeKey k).length = (d + 1) * k.seed.length + 2 * d + 2 := by
  simp only [encodeKey, List.length_append, List.length_cons, length_cwsWord k.length_cw,
    List.length_nil]
  ring

theorem decodeCW_cwWord_append {n : ℕ} {cw : CorrectionWord} (hcw : cw.1.length = n)
    (r : List Bool) : decodeCW n (cwWord cw ++ r) = cw := by
  obtain ⟨s, l, t⟩ := cw
  simp only at hcw
  subst hcw
  simp [decodeCW, cwWord, chunk_append_zero]

theorem decodeCWs_cwsWord_append {n : ℕ} : ∀ {d : ℕ} {c : Fin d → CorrectionWord},
    (∀ ℓ, (c ℓ).1.length = n) → ∀ r, decodeCWs n d (cwsWord d c ++ r) = c
  | 0, c, _, _ => funext fun ℓ => ℓ.elim0
  | d + 1, c, hc, r => by
    simp only [decodeCWs, cwsWord, List.append_assoc, decodeCW_cwWord_append (hc 0)]
    have hdrop : (cwWord (c 0) ++ (cwsWord d (Fin.tail c) ++ r)).drop (n + 2) =
        cwsWord d (Fin.tail c) ++ r := by
      rw [List.drop_append_of_le_length (by simp [hc 0]), List.drop_eq_nil_of_le (by simp [hc 0]),
        List.nil_append]
    rw [hdrop, decodeCWs_cwsWord_append (c := Fin.tail c) (fun ℓ => hc ℓ.succ)]
    exact Fin.cons_self_tail c

/-- Decoding inverts encoding for keys with `lam`-bit seeds. -/
theorem decodeDPFKey_encodeKey {d lam : ℕ} {k : DPFKey d} (hk : k.seed.length = lam) :
    decodeDPFKey d lam (encodeKey k) = k := by
  obtain ⟨seed, ctrl, cw, cwOut, hcw⟩ := k
  simp only at hk
  subst hk
  simp only [decodeDPFKey, encodeKey, DPFKey.mk.injEq]
  have hlast : seed ++ ctrl :: (cwsWord d cw ++ [cwOut]) =
      (seed ++ ctrl :: cwsWord d cw) ++ [cwOut] := by simp
  refine ⟨chunk_append_zero rfl, by simp, ?_, by rw [hlast, List.getLastD_concat]⟩
  rw [show seed ++ ctrl :: (cwsWord d cw ++ [cwOut]) = (seed ++ [ctrl]) ++ (cwsWord d cw ++ [cwOut])
    by simp, List.drop_left' (by simp)]
  exact decodeCWs_cwsWord_append hcw [cwOut]

theorem encodeKey_injective (d : ℕ) : Function.Injective (encodeKey (d := d)) := by
  intro k₁ k₂ h
  have hlen : k₁.seed.length = k₂.seed.length := by
    have := congrArg List.length h
    rw [length_encodeKey, length_encodeKey] at this
    have h' : (d + 1) * k₁.seed.length = (d + 1) * k₂.seed.length := by omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) h'
  rw [← decodeDPFKey_encodeKey (lam := k₁.seed.length) rfl, h, decodeDPFKey_encodeKey hlen.symm]

/-- The injective wire encoding of DPF keys. -/
@[expose] def encDPFKey (d : ℕ) : DPFKey d ↪ List Bool := ⟨encodeKey, encodeKey_injective d⟩

@[simp] theorem encDPFKey_apply {d : ℕ} (k : DPFKey d) : encDPFKey d k = encodeKey k := rfl

theorem seed_length_of_mem_support_dpfGen {G : List Bool → List Bool} {lam d : ℕ}
    {α : Fin d → Bool} {β : Bool} {k₀ k₁ : DPFKey d}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (dpfGen G lam d α β)).support) :
    k₀.seed.length = lam ∧ k₁.seed.length = lam := by
  simp only [dpfGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind, PMF.support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq, exists_prop] at hk
  obtain ⟨v₀, -, v₁, -, rfl, rfl⟩ := hk
  simp

/-- **Key length.** Every generated key is encoded in exactly `(d + 1) · lam + 2 d + 2` bits,
which is `O(lam · d)`. -/
theorem dpfKey_bitLength_eq {G : List Bool → List Bool} {lam d : ℕ} {α : Fin d → Bool}
    {β : Bool} {k₀ k₁ : DPFKey d}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (dpfGen G lam d α β)).support) (b : Bool) :
    (encDPFKey d (if b then k₁ else k₀)).length = (d + 1) * lam + 2 * d + 2 := by
  obtain ⟨h₀, h₁⟩ := seed_length_of_mem_support_dpfGen hk
  cases b <;> simp [length_encodeKey, h₀, h₁]

theorem dpfKey_bitLength_le {G : List Bool → List Bool} {lam d : ℕ} {α : Fin d → Bool}
    {β : Bool} {k₀ k₁ : DPFKey d}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (dpfGen G lam d α β)).support) (b : Bool) :
    (encDPFKey d (if b then k₁ else k₀)).length ≤ (d + 1) * lam + 2 * d + 2 :=
  (dpfKey_bitLength_eq hk b).le

/-! ### Uniformity of one ideal level -/

theorem chunk_append_offset (l r : List Bool) (off k : ℕ) :
    chunk (l ++ r) (l.length + off) k = chunk r off k := by
  unfold chunk
  refine List.map_congr_left fun i _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    show l.length + off + i = l.length + (off + i) by omega, List.getElem?_append_right (by omega)]
  simp

theorem xorBits_ofFn {n : ℕ} (u : List Bool) (v : Fin n → Bool) :
    xorBits n u (List.ofFn v) = List.ofFn fun i => u.getD i false ^^ v i := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.length_ofFn] at h₂
  simp [xorBits, List.getElem?_ofFn, h₂]

/-- The four fields `s_L ‖ t_L ‖ s_R ‖ t_R` of an expansion word. -/
def assembleExp {n : ℕ} (x : (Fin n → Bool) × Bool × (Fin n → Bool) × Bool) : List Bool :=
  List.ofFn x.1 ++ x.2.1 :: (List.ofFn x.2.2.1 ++ [x.2.2.2])

theorem expSeed_assembleExp {n : ℕ} (x : (Fin n → Bool) × Bool × (Fin n → Bool) × Bool)
    (bit : Bool) : expSeed n (assembleExp x) bit = List.ofFn (if bit then x.2.2.1 else x.1) := by
  cases bit
  · simp [expSeed, assembleExp, chunk_append_zero]
  · have h := chunk_append_offset (List.ofFn x.1 ++ [x.2.1]) (List.ofFn x.2.2.1 ++ [x.2.2.2]) 0 n
    simp only [List.length_append, List.length_ofFn, List.length_singleton, Nat.add_zero,
      List.append_assoc, List.singleton_append] at h
    simp [expSeed, assembleExp, h, chunk_append_zero]

theorem expCtrl_assembleExp {n : ℕ} (x : (Fin n → Bool) × Bool × (Fin n → Bool) × Bool)
    (bit : Bool) : expCtrl n (assembleExp x) bit = if bit then x.2.2.2 else x.2.1 := by
  cases bit
  · simp [expCtrl, assembleExp]
  · simp only [expCtrl, assembleExp, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp; omega)]
    simp [show 2 * n + 1 - n = (n - n) + (n + 1) by omega]

/-- The affine permutation of the expansion fields performed by one ideal level: the losing seed
is masked by `m`, the control bits by `cL` and `cR`, and the kept seed by the corrected mask. -/
def levelPerm {n : ℕ} (a t : Bool) (m : Fin n → Bool) (cL cR : Bool)
    (x : (Fin n → Bool) × Bool × (Fin n → Bool) × Bool) :
    (Fin n → Bool) × Bool × Bool × (Fin n → Bool) :=
  (fun i => m i ^^ (if a then x.1 i else x.2.2.1 i), cL ^^ x.2.1, cR ^^ x.2.2.2,
    fun i => (if a then x.2.2.1 i else x.1 i) ^^ (t && (m i ^^ (if a then x.1 i else x.2.2.1 i))))

theorem levelPerm_injective {n : ℕ} (a t : Bool) (m : Fin n → Bool) (cL cR : Bool) :
    Function.Injective (levelPerm a t m cL cR) := by
  rintro ⟨vL, tL, vR, tR⟩ ⟨vL', tL', vR', tR'⟩ h
  simp only [levelPerm, Prod.mk.injEq, funext_iff] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have hlose : ∀ i, (if a then vL i else vR i) = (if a then vL' i else vR' i) := fun i => by
    have := h₁ i
    revert this
    cases m i <;> cases (if a then vL i else vR i) <;> cases (if a then vL' i else vR' i) <;> simp
  have hkeep : ∀ i, (if a then vR i else vL i) = (if a then vR' i else vL' i) := fun i => by
    have := h₄ i
    rw [hlose i] at this
    revert this
    cases (t && (m i ^^ (if a then vL' i else vR' i))) <;>
      cases (if a then vR i else vL i) <;> cases (if a then vR' i else vL' i) <;> simp
  have htL : tL = tL' := by revert h₂; cases cL <;> cases tL <;> cases tL' <;> simp
  have htR : tR = tR' := by revert h₃; cases cR <;> cases tR <;> cases tR' <;> simp
  subst htL htR
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte] at hlose hkeep
    rw [funext hlose, funext hkeep]
  · simp only [↓reduceIte] at hlose hkeep
    rw [funext hlose, funext hkeep]

theorem levelPerm_bijective {n : ℕ} (a t : Bool) (m : Fin n → Bool) (cL cR : Bool) :
    Function.Bijective (levelPerm a t m cL cR) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨levelPerm_injective a t m cL cR, ?_⟩
  simp only [Fintype.card_prod]
  ring

/-- The output of one ideal level as a function of the expansion fields. -/
theorem levelOut_assembleExp {n : ℕ} (a t : Bool) (wb : List Bool)
    (x : (Fin n → Bool) × Bool × (Fin n → Bool) × Bool) :
    (cwWord (levelCW n a wb (assembleExp x)),
        (stepW n (assembleExp x) t (levelCW n a wb (assembleExp x)) a).1) =
      (fun y : (Fin n → Bool) × Bool × Bool × (Fin n → Bool) =>
          (List.ofFn y.1 ++ [y.2.1, y.2.2.1], List.ofFn y.2.2.2))
        (levelPerm a t (fun i => (expSeed n wb (!a)).getD i false)
          (expCtrl n wb false ^^ !a) (expCtrl n wb true ^^ a) x) := by
  obtain ⟨vL, tL, vR, tR⟩ := x
  simp only [levelCW, cwWord, stepW, levelPerm, expSeed_assembleExp, expCtrl_assembleExp,
    xorBits_ofFn, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · cases a <;> simp [Bool.xor_comm, Bool.xor_left_comm]
  · cases a <;> cases t <;> simp [Bool.xor_comm]

/-- A uniform expansion word decomposes into four independent uniform fields. -/
theorem uniformList_two_mul_add_two (n : ℕ) :
    uniformList (2 * n + 2) =
      (PMF.uniformOfFintype ((Fin n → Bool) × Bool × (Fin n → Bool) × Bool)).map assembleExp := by
  rw [show 2 * n + 2 = n + ((n + 1) + 1) by ring, uniformList_add, uniformList_succ,
    uniformList_snoc]
  simp only [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_map,
    PMF.map_comp, uniformList, Function.comp_def, assembleExp]

/-- **One ideal level is uniform.** When the other party's expansion is a uniform word, the
correction word and the other party's next seed are independent and uniform. -/
theorem uniform_level (n : ℕ) (a : Bool) (wb : List Bool) (t : Bool) :
    (uniformList (2 * n + 2)).map (fun w =>
        (cwWord (levelCW n a wb w), (stepW n w t (levelCW n a wb w) a).1)) =
      (uniformList (n + 2)).bind fun c => (uniformList n).map fun s' => (c, s') := by
  have hR : ((uniformList (n + 2)).bind fun c => (uniformList n).map fun s' => (c, s')) =
      (PMF.uniformOfFintype ((Fin n → Bool) × Bool × Bool × (Fin n → Bool))).map
        (fun y => (List.ofFn y.1 ++ [y.2.1, y.2.2.1], List.ofFn y.2.2.2)) := by
    rw [uniformList_add n 2, uniformList_succ 1, uniformList_succ 0, uniformList_zero]
    simp only [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_map,
      PMF.map_comp, uniformList, Function.comp_def, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  have hfun : (fun w => (cwWord (levelCW n a wb w), (stepW n w t (levelCW n a wb w) a).1)) ∘
      assembleExp = (fun y : (Fin n → Bool) × Bool × Bool × (Fin n → Bool) =>
          (List.ofFn y.1 ++ [y.2.1, y.2.2.1], List.ofFn y.2.2.2)) ∘
        levelPerm a t (fun i => (expSeed n wb (!a)).getD i false)
          (expCtrl n wb false ^^ !a) (expCtrl n wb true ^^ a) :=
    funext (levelOut_assembleExp a t wb)
  rw [hR, uniformList_two_mul_add_two, PMF.map_comp, hfun, ← PMF.map_comp]
  congr 1
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _
    (levelPerm_bijective a t (fun i => (expSeed n wb (!a)).getD i false)
      (expCtrl n wb false ^^ !a) (expCtrl n wb true ^^ a)))

/-! ### Hybrids for single-key privacy -/

/-- The part of a key word after the initial seed and control bit, generated from the states
`σ₀` and `σ₁` along `α`. -/
def tailWord (G : List Bool → List Bool) (n : ℕ) (β : Bool) (d : ℕ) (α : Fin d → Bool)
    (σ₀ σ₁ : List Bool × Bool) : List Bool :=
  cwsWord d (genCWs G n β d α σ₀ σ₁).1 ++ [(genCWs G n β d α σ₀ σ₁).2]

theorem tailWord_zero (G : List Bool → List Bool) (n : ℕ) (β : Bool) (α : Fin 0 → Bool)
    (σ₀ σ₁ : List Bool × Bool) :
    tailWord G n β 0 α σ₀ σ₁ = [β ^^ σ₀.1.headD false ^^ σ₁.1.headD false] := by
  simp [tailWord, genCWs, cwsWord]

theorem tailWord_succ (G : List Bool → List Bool) (n : ℕ) (β : Bool) (d : ℕ)
    (α : Fin (d + 1) → Bool) (σ₀ σ₁ : List Bool × Bool) :
    tailWord G n β (d + 1) α σ₀ σ₁ =
      cwWord (levelCW n (α 0) (G σ₀.1) (G σ₁.1)) ++
        tailWord G n β d (Fin.tail α) (step G n σ₀ (levelCW n (α 0) (G σ₀.1) (G σ₁.1)) (α 0))
          (step G n σ₁ (levelCW n (α 0) (G σ₀.1) (G σ₁.1)) (α 0)) := by
  simp [tailWord, genCWs, cwsWord, Fin.tail_cons]

theorem tailWord_comm (G : List Bool → List Bool) (n : ℕ) (β : Bool) (d : ℕ) (α : Fin d → Bool)
    (σ₀ σ₁ : List Bool × Bool) : tailWord G n β d α σ₀ σ₁ = tailWord G n β d α σ₁ σ₀ := by
  simp only [tailWord, genCWs_comm G n β d α σ₀]

/-- The law of party `b`'s key word: a uniform seed, then the tail generated against an
independent uniform seed of the other party. -/
theorem map_eval_dpfGen (G : List Bool → List Bool) (lam d : ℕ) (α : Fin d → Bool) (β b : Bool) :
    (ProbComp.eval (dpfGen G lam d α β)).map (fun p => encDPFKey d (if b then p.2 else p.1)) =
      (uniformList lam).bind fun s =>
        (uniformList lam).map fun s' => s ++ b :: tailWord G lam β d α (s, b) (s', !b) := by
  simp only [dpfGen, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map, uniformList, PMF.bind_map, PMF.map_comp, Function.comp_def, encDPFKey_apply]
  cases b
  · simp [encodeKey, tailWord, PMF.map, Function.comp_def]
  · have hc : ∀ u v : List Bool,
        genCWs G lam β d α (u, false) (v, true) = genCWs G lam β d α (v, true) (u, false) :=
      fun u v => genCWs_comm G lam β d α _ _
    rw [PMF.bind_comm]
    simp [encodeKey, PMF.map, Function.comp_def, tailWord, hc]

/-- The tail law of hybrid `j`: the first `j` levels use uniform correction words, after which the
other party's state is a fresh uniform seed and the real generation resumes. -/
noncomputable def hybTail (G : List Bool → List Bool) (n : ℕ) (β : Bool) :
    (j d : ℕ) → (Fin d → Bool) → List Bool × Bool → PMF (List Bool)
  | 0, d, α, σ => (uniformList n).map fun s' => tailWord G n β d α σ (s', !σ.2)
  | _ + 1, 0, α, σ => (uniformList n).map fun s' => tailWord G n β 0 α σ (s', !σ.2)
  | j + 1, d + 1, α, σ => (uniformList (n + 2)).bind fun c =>
      (hybTail G n β j d (Fin.tail α) (step G n σ (decodeCW n c) (α 0))).map (c ++ ·)

/-- Hybrid `j` of party `b`'s key word. -/
noncomputable def hybrid (G : List Bool → List Bool) (β : Bool) (d : ℕ) (α : Fin d → Bool)
    (b : Bool) (j n : ℕ) : PMF (List Bool) :=
  (uniformList n).bind fun s => (hybTail G n β j d α (s, b)).map (s ++ b :: ·)

/-- The ideal key word of party `b`: a uniform seed, the control bit `b`, and uniform correction
words and output correction, i.e. the encoding of a uniformly random key with control bit `b`. -/
noncomputable def uniformDPFKeyWord (d lam : ℕ) (b : Bool) : ProbComp (List Bool) := do
  let s ← BitString.sampleList lam
  let r ← BitString.sampleList (d * (lam + 2) + 1)
  pure (s ++ b :: r)

theorem hybrid_zero (G : List Bool → List Bool) (β : Bool) (d : ℕ) (α : Fin d → Bool) (b : Bool)
    (n : ℕ) :
    hybrid G β d α b 0 n =
      (ProbComp.eval (dpfGen G n d α β)).map (fun p => encDPFKey d (if b then p.2 else p.1)) := by
  rw [map_eval_dpfGen]
  simp only [hybrid, hybTail, PMF.map_comp, Function.comp_def]

private theorem uniformList_map_headD {n : ℕ} (hn : 1 ≤ n) (c : Bool) :
    (uniformList n).map (fun s' => [c ^^ s'.headD false]) = uniformList 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [uniformList_succ, uniformList_succ, uniformList_zero]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, List.headD_cons, PMF.pure_map]
  have hconst : ∀ a : Bool, (uniformList m).map (fun _ => [c ^^ a]) = PMF.pure [c ^^ a] :=
    fun a => PMF.map_const _ _
  simp only [hconst]
  have h := Cslib.Probability.PMF.uniformOfFintype_bind_add_left (G := Bool) c
    (fun x => PMF.pure [x])
  simpa only [Bool.add_eq_xor] using h

theorem hybTail_diag (G : List Bool → List Bool) {n : ℕ} (hn : 1 ≤ n) (β : Bool) :
    ∀ (d : ℕ) (α : Fin d → Bool) (σ : List Bool × Bool),
      hybTail G n β d d α σ = uniformList (d * (n + 2) + 1)
  | 0, α, σ => by
    simp only [hybTail, tailWord_zero, Nat.zero_mul, Nat.zero_add]
    exact uniformList_map_headD hn _
  | d + 1, α, σ => by
    simp only [hybTail, hybTail_diag G hn β d]
    rw [show (d + 1) * (n + 2) + 1 = (n + 2) + (d * (n + 2) + 1) by ring,
      uniformList_add (n + 2) (d * (n + 2) + 1)]

theorem hybrid_last (G : List Bool → List Bool) (β : Bool) (d : ℕ) (α : Fin d → Bool) (b : Bool)
    {n : ℕ} (hn : 1 ≤ n) :
    hybrid G β d α b d n = ProbComp.eval (uniformDPFKeyWord d n b) := by
  simp only [hybrid, hybTail_diag G hn, uniformDPFKeyWord, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbComp.eval_pure, PMF.map, Function.comp_def]

/-! ### The hop reductions -/

/-- The tail computed by the reduction for hop `j`: after `j` uniform correction words, the
challenge `w` replaces the other party's expansion at the next level, and the real generation
continues from the resulting states. -/
noncomputable def hopTail (G : List Bool → List Bool) (n : ℕ) (β : Bool) :
    (j d : ℕ) → (Fin d → Bool) → List Bool × Bool → List Bool → ProbComp (List Bool)
  | 0, 0, α, σ, _ => pure (tailWord G n β 0 α σ ([], !σ.2))
  | 0, d + 1, α, σ, w => pure (cwWord (levelCW n (α 0) (G σ.1) w) ++
      tailWord G n β d (Fin.tail α) (step G n σ (levelCW n (α 0) (G σ.1) w) (α 0))
        (stepW n w (!σ.2) (levelCW n (α 0) (G σ.1) w) (α 0)))
  | _ + 1, 0, α, σ, _ => pure (tailWord G n β 0 α σ ([], !σ.2))
  | j + 1, d + 1, α, σ, w => do
    let c ← BitString.sampleList (n + 2)
    let rest ← hopTail G n β j d (Fin.tail α) (step G n σ (decodeCW n c) (α 0)) w
    pure (c ++ rest)

/-- The reduction for hop `j`: sample party `b`'s seed and embed the challenge with `hopTail`. -/
noncomputable def hopReduction (G : List Bool → List Bool) (β : Bool) (d : ℕ) (α : Fin d → Bool)
    (b : Bool) (j : ℕ) (n : ℕ) (w : List Bool) : ProbComp (List Bool) := do
  let s ← BitString.sampleList n
  let rest ← hopTail G n β j d α (s, b) w
  pure (s ++ b :: rest)

private theorem eval_hopTail_succ (G : List Bool → List Bool) (n : ℕ) (β : Bool) (j d : ℕ)
    (α : Fin (d + 1) → Bool) (σ : List Bool × Bool) (w : List Bool) :
    ProbComp.eval (hopTail G n β (j + 1) (d + 1) α σ w) =
      (uniformList (n + 2)).bind fun c =>
        (ProbComp.eval (hopTail G n β j d (Fin.tail α) (step G n σ (decodeCW n c) (α 0)) w)).map
          (c ++ ·) := by
  simp only [hopTail, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, PMF.map,
    Function.comp_def]

/-- Commute an outer challenge draw past the uniform correction word of an ideal level. -/
private theorem bind_hopTail_succ (G : List Bool → List Bool) (n : ℕ) (β : Bool) (j d : ℕ)
    (α : Fin (d + 1) → Bool) (σ : List Bool × Bool) (p : PMF (List Bool)) :
    p.bind (fun w => ProbComp.eval (hopTail G n β (j + 1) (d + 1) α σ w)) =
      (uniformList (n + 2)).bind fun c =>
        (p.bind fun w => ProbComp.eval
          (hopTail G n β j d (Fin.tail α) (step G n σ (decodeCW n c) (α 0)) w)).map (c ++ ·) := by
  simp only [eval_hopTail_succ, PMF.map_bind]
  exact PMF.bind_comm _ _ _

/-- With a genuine generator challenge, the reduction for hop `j` realizes hybrid `j`. -/
theorem bind_generator_hopTail (G : List Bool → List Bool) (n : ℕ) (β : Bool) :
    ∀ (j d : ℕ) (α : Fin d → Bool) (σ : List Bool × Bool), j < d →
      (generatorEnsemble G n).bind (fun w => ProbComp.eval (hopTail G n β j d α σ w)) =
        hybTail G n β j d α σ
  | _, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | 0, d + 1, α, σ, _ => by
    simp only [generatorEnsemble, hopTail, ProbComp.eval_pure, hybTail,
      tailWord_succ, step, Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind]
  | j + 1, d + 1, α, σ, h => by
    rw [bind_hopTail_succ]
    simp only [hybTail]
    congr 1
    funext c
    rw [bind_generator_hopTail G n β j d _ _ (by omega)]

/-- With a uniform challenge, the reduction for hop `j` realizes hybrid `j + 1`. -/
theorem bind_uniform_hopTail (G : List Bool → List Bool) (n : ℕ) (β : Bool) :
    ∀ (j d : ℕ) (α : Fin d → Bool) (σ : List Bool × Bool), j < d →
      (uniformList (2 * n + 2)).bind (fun w => ProbComp.eval (hopTail G n β j d α σ w)) =
        hybTail G n β (j + 1) d α σ
  | _, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | 0, d + 1, α, σ, _ => by
    set F : List Bool × List Bool → List Bool := fun p => p.1 ++
      tailWord G n β d (Fin.tail α) (step G n σ (decodeCW n p.1) (α 0))
        (p.2, !(step G n σ (decodeCW n p.1) (α 0)).2) with hF
    have hpt : ∀ w, cwWord (levelCW n (α 0) (G σ.1) w) ++
        tailWord G n β d (Fin.tail α) (step G n σ (levelCW n (α 0) (G σ.1) w) (α 0))
          (stepW n w (!σ.2) (levelCW n (α 0) (G σ.1) w) (α 0)) =
        F (cwWord (levelCW n (α 0) (G σ.1) w),
          (stepW n w (!σ.2) (levelCW n (α 0) (G σ.1) w) (α 0)).1) := fun w => by
      have hdec : decodeCW n (cwWord (levelCW n (α 0) (G σ.1) w)) = levelCW n (α 0) (G σ.1) w := by
        simpa using decodeCW_cwWord_append (length_levelCW n (α 0) (G σ.1) w) []
      have hctrl := stepW_ctrl_on_path n (α 0) (G σ.1) w (t₀ := σ.2) (t₁ := !σ.2)
        (by cases σ.2 <;> rfl)
      simp only [hF, hdec, step]
      congr 2
      refine Prod.ext rfl ?_
      revert hctrl
      cases (stepW n (G σ.1) σ.2 (levelCW n (α 0) (G σ.1) w) (α 0)).2 <;>
        cases (stepW n w (!σ.2) (levelCW n (α 0) (G σ.1) w) (α 0)).2 <;> simp
    simp only [hopTail, ProbComp.eval_pure, hpt]
    have hL : ((uniformList (2 * n + 2)).bind fun w => PMF.pure (F (cwWord
        (levelCW n (α 0) (G σ.1) w), (stepW n w (!σ.2) (levelCW n (α 0) (G σ.1) w) (α 0)).1))) =
        ((uniformList (2 * n + 2)).map fun w => (cwWord (levelCW n (α 0) (G σ.1) w),
          (stepW n w (!σ.2) (levelCW n (α 0) (G σ.1) w) (α 0)).1)).map F := by
      rw [PMF.map_comp]; rfl
    rw [hL, uniform_level]
    simp only [hybTail, PMF.map_bind, PMF.map_comp, Function.comp_def, hF]
  | j + 1, d + 1, α, σ, h => by
    rw [bind_hopTail_succ]
    simp only [hybTail]
    congr 1
    funext c
    rw [bind_uniform_hopTail G n β j d _ _ (by omega)]

theorem bind_generator_hopReduction (G : List Bool → List Bool) (β : Bool) {d : ℕ}
    (α : Fin d → Bool) (b : Bool) {j : ℕ} (hj : j < d) (n : ℕ) :
    (generatorEnsemble G n).bind (fun w => ProbComp.eval (hopReduction G β d α b j n w)) =
      hybrid G β d α b j n := by
  simp only [hopReduction, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
  rw [PMF.bind_comm]
  simp only [hybrid, ← bind_generator_hopTail G n β j d α _ hj, PMF.map, PMF.bind_bind,
    Function.comp_def]

theorem bind_uniform_hopReduction (G : List Bool → List Bool) (β : Bool) {d : ℕ}
    (α : Fin d → Bool) (b : Bool) {j : ℕ} (hj : j < d) (n : ℕ) :
    (uniformList (2 * n + 2)).bind (fun w => ProbComp.eval (hopReduction G β d α b j n w)) =
      hybrid G β d α b (j + 1) n := by
  simp only [hopReduction, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
  rw [PMF.bind_comm]
  simp only [hybrid, ← bind_uniform_hopTail G n β j d α _ hj, PMF.map, PMF.bind_bind,
    Function.comp_def]

/-! ### Efficiency of the reductions -/

section PolyTime

variable {γ : Type} {input : γ ↪ List Bool}

theorem polyTime_levelCW {N : γ → ℕ} {W₀ W₁ : γ → List Bool} (a : Bool)
    (hN : ComputableInPolyTime N input encUnary) (h₀ : ComputableInPolyTime W₀ input encBits)
    (h₁ : ComputableInPolyTime W₁ input encBits) :
    ComputableInPolyTime (fun x => levelCW (N x) a (W₀ x) (W₁ x)) input
      (encPair encBits (encPair encBool encBool)) := by
  unfold levelCW expSeed expCtrl xorBits chunk
  fun_prop

theorem polyTime_cwWord {C : γ → CorrectionWord}
    (hC : ComputableInPolyTime C input (encPair encBits (encPair encBool encBool))) :
    ComputableInPolyTime (fun x => cwWord (C x)) input encBits := by
  unfold cwWord
  fun_prop

theorem polyTime_stepW {N : γ → ℕ} {W : γ → List Bool} {T : γ → Bool} {C : γ → CorrectionWord}
    (x : Bool) (hN : ComputableInPolyTime N input encUnary)
    (hW : ComputableInPolyTime W input encBits) (hT : ComputableInPolyTime T input encBool)
    (hC : ComputableInPolyTime C input (encPair encBits (encPair encBool encBool))) :
    ComputableInPolyTime (fun y => stepW (N y) (W y) (T y) (C y) x) input
      (encPair encBits encBool) := by
  unfold stepW expSeed expCtrl xorBits chunk cwCtrl
  fun_prop

theorem polyTime_decodeCW {N : γ → ℕ} {W : γ → List Bool}
    (hN : ComputableInPolyTime N input encUnary) (hW : ComputableInPolyTime W input encBits) :
    ComputableInPolyTime (fun x => decodeCW (N x) (W x)) input
      (encPair encBits (encPair encBool encBool)) := by
  unfold decodeCW chunk
  fun_prop

theorem polyTime_tailWord {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (β : Bool) :
    ∀ (d : ℕ) (α : Fin d → Bool) {γ : Type} {input : γ ↪ List Bool} {N : γ → ℕ}
      {S₀ S₁ : γ → List Bool × Bool}, ComputableInPolyTime N input encUnary →
      ComputableInPolyTime S₀ input (encPair encBits encBool) →
      ComputableInPolyTime S₁ input (encPair encBits encBool) →
      ComputableInPolyTime (fun x => tailWord G (N x) β d α (S₀ x) (S₁ x)) input encBits
  | 0, α, γ, input, N, S₀, S₁, hN, h₀, h₁ => by
    simp only [tailWord_zero]
    fun_prop
  | d + 1, α, γ, input, N, S₀, S₁, hN, h₀, h₁ => by
    simp only [tailWord_succ, step]
    have hW₀ : ComputableInPolyTime (fun x => G (S₀ x).1) input encBits := by fun_prop
    have hW₁ : ComputableInPolyTime (fun x => G (S₁ x).1) input encBits := by fun_prop
    have hT₀ : ComputableInPolyTime (fun x => (S₀ x).2) input encBool := by fun_prop
    have hT₁ : ComputableInPolyTime (fun x => (S₁ x).2) input encBool := by fun_prop
    have hC := polyTime_levelCW (α 0) hN hW₀ hW₁
    exact ComputableInPolyTime.bitsAppend (polyTime_cwWord hC)
      (polyTime_tailWord hG β d _ hN (polyTime_stepW (α 0) hN hW₀ hT₀ hC)
        (polyTime_stepW (α 0) hN hW₁ hT₁ hC))

theorem isPPTOn_hopTail {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (β : Bool) :
    ∀ (j d : ℕ) (α : Fin d → Bool) {γ : Type} {input : γ ↪ List Bool} {N : γ → ℕ}
      {S : γ → List Bool × Bool} {W : γ → List Bool}, ComputableInPolyTime N input encUnary →
      ComputableInPolyTime S input (encPair encBits encBool) →
      ComputableInPolyTime W input encBits →
      IsPPTOn input encBits (fun x => hopTail G (N x) β j d α (S x) (W x))
  | 0, 0, α, γ, input, N, S, W, hN, hS, hW => by
    simp only [hopTail]
    exact (polyTime_tailWord hG β 0 α hN hS (by fun_prop)).isPPTOn
  | _ + 1, 0, α, γ, input, N, S, W, hN, hS, hW => by
    simp only [hopTail]
    exact (polyTime_tailWord hG β 0 α hN hS (by fun_prop)).isPPTOn
  | 0, d + 1, α, γ, input, N, S, W, hN, hS, hW => by
    simp only [hopTail, step]
    have hW₀ : ComputableInPolyTime (fun x => G (S x).1) input encBits := by fun_prop
    have hT : ComputableInPolyTime (fun x => (S x).2) input encBool := by fun_prop
    have hC := polyTime_levelCW (α 0) hN hW₀ hW
    exact (ComputableInPolyTime.bitsAppend (polyTime_cwWord hC)
      (polyTime_tailWord hG β d _ hN (polyTime_stepW (α 0) hN hW₀ hT hC)
        (polyTime_stepW (α 0) hN hW (by fun_prop) hC))).isPPTOn
  | j + 1, d + 1, α, γ, input, N, S, W, hN, hS, hW => by
    simp only [hopTail]
    have hN' : ComputableInPolyTime (fun p : γ × List Bool => N p.1) (encPair input encBits)
        encUnary := by fun_prop
    have hS' : ComputableInPolyTime (fun p : γ × List Bool => step G (N p.1) (S p.1)
        (decodeCW (N p.1) p.2) (α 0)) (encPair input encBits) (encPair encBits encBool) := by
      simp only [step]
      exact polyTime_stepW (α 0) hN' (by fun_prop) (by fun_prop)
        (polyTime_decodeCW hN' (by fun_prop))
    have hW' : ComputableInPolyTime (fun p : γ × List Bool => W p.1) (encPair input encBits)
        encBits := by fun_prop
    exact (ComputableInPolyTime.sampleList (by fun_prop)).bind_with
      ((isPPTOn_hopTail hG β j d (Fin.tail α) hN' hS' hW').bind_with
        (ComputableInPolyTime.isPPTOn (by fun_prop)))

/-- The hop reductions are uniform strict PPT whenever the generator is polynomial time. -/
theorem isPPT_hopReduction {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (β : Bool) (d : ℕ) (α : Fin d → Bool)
    (b : Bool) (j : ℕ) : IsPPT encBits (hopReduction G β d α b j) := by
  apply IsPPTOn.isPPT
  have hS : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => (p.2, b))
      (encPair (encPair encUnary encBits) encBits) (encPair encBits encBool) := by fun_prop
  exact (ComputableInPolyTime.sampleList (by fun_prop)).bind_with
    ((isPPTOn_hopTail hG β j d α (by fun_prop) hS (by fun_prop)).bind_with
      (ComputableInPolyTime.isPPTOn (by fun_prop)))

end PolyTime

/-! ### Single-key privacy -/

private theorem ci_congr {X X' Y Y' : ℕ → PMF (List Bool)} (hX : ∀ n, X n = X' n)
    (hY : ∀ n, Y n = Y' n) (h : ComputationallyIndistinguishable X Y) :
    ComputationallyIndistinguishable X' Y' := by
  rwa [← funext hX, ← funext hY]

private theorem ci_of_eventually_eq {X Y : ℕ → PMF (List Bool)} (h : ∀ n, 1 ≤ n → X n = Y n) :
    ComputationallyIndistinguishable X Y := by
  intro adversary _
  refine negligible_zero.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simp [h n hn]

/-- **BGI single-key privacy.** Under a length-doubling pseudorandom generator
`G : {0,1}^λ → {0,1}^{2λ+2}`, for every depth `d`, party `b`, point `α` and value `β`, the encoded
key of party `b` is computationally indistinguishable (against uniform strict PPT distinguishers)
from the encoding of a uniformly random key with control bit `b`. The proof is a `d`-hop hybrid
argument, one PRG reduction per level, followed by the one-time pad of `β` by the other party's
leaf seed bit. -/
theorem dpf_singleKey_indistinguishable {G : List Bool → List Bool}
    (hG : PseudorandomGenerator G (fun lam => 2 * lam + 2)) (d : ℕ) (b : Bool)
    (α : Fin d → Bool) (β : Bool) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (dpfGen G lam d α β)).map
        (fun p => encDPFKey d (if b then p.2 else p.1)))
      (fun lam => ProbComp.eval (uniformDPFKeyWord d lam b)) := by
  have hprg := hG.indistinguishable
  have hop : ∀ j, j < d → ComputationallyIndistinguishable (hybrid G β d α b j)
      (hybrid G β d α b (j + 1)) := fun j hj =>
    ci_congr (bind_generator_hopReduction G β α b hj) (bind_uniform_hopReduction G β α b hj)
      (hprg.bind (isPPT_hopReduction hG.polyTime β d α b j))
  have hchain : ∀ j, j ≤ d →
      ComputationallyIndistinguishable (hybrid G β d α b 0) (hybrid G β d α b j) := by
    intro j
    induction j with
    | zero => exact fun _ => ComputationallyIndistinguishable.refl _
    | succ j ih => exact fun hj => (ih (by omega)).trans (hop j (by omega))
  exact ci_congr (hybrid_zero G β d α b) (fun _ => rfl)
    ((hchain d le_rfl).trans (ci_of_eventually_eq fun n hn => hybrid_last G β d α b hn))

/-- Any two point functions with the same domain give computationally indistinguishable keys to
each single party. -/
theorem dpf_keys_indistinguishable {G : List Bool → List Bool}
    (hG : PseudorandomGenerator G (fun lam => 2 * lam + 2)) (d : ℕ) (b : Bool)
    (α₀ α₁ : Fin d → Bool) (β₀ β₁ : Bool) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (dpfGen G lam d α₀ β₀)).map
        (fun p => encDPFKey d (if b then p.2 else p.1)))
      (fun lam => (ProbComp.eval (dpfGen G lam d α₁ β₁)).map
        (fun p => encDPFKey d (if b then p.2 else p.1))) :=
  (dpf_singleKey_indistinguishable hG d b α₀ β₀).trans
    (dpf_singleKey_indistinguishable hG d b α₁ β₁).symm

/-- The toy length-doubling map `s ↦ s ‖ s ‖ 00` (not pseudorandom). -/
def toyDoubling (s : List Bool) : List Bool := s ++ s ++ [false, false]

/-- Non-vacuity of correctness: the generator has keys, and for the toy doubling map at `λ = 4`,
`d = 3` they evaluate to the point function at every input. -/
example (α : Fin 3 → Bool) (β : Bool) : ∃ k : DPFKey 3 × DPFKey 3,
    k ∈ (ProbComp.eval (dpfGen toyDoubling 4 3 α β)).support ∧
      ∀ x, (dpfEval toyDoubling 4 k.1 x ^^ dpfEval toyDoubling 4 k.2 x) = pointFn α β x := by
  obtain ⟨k, hk⟩ := (ProbComp.eval (dpfGen toyDoubling 4 3 α β)).support_nonempty
  exact ⟨k, hk, dpfEval_xor_eq_pointFn toyDoubling 4 3 α β hk⟩

end PaperLib.InformationTheory.Cryptography.FunctionSecretSharing
