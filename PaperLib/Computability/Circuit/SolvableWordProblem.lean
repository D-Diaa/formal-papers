module

public import PaperLib.Computability.Circuit.Barrington

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Solvable Group Word Problems in $\mathsf{ACC}^0$

This module proves that the block-encoded word problem of every finite solvable group lies in
non-uniform $\mathsf{ACC}^0$, complementing `PaperLib.Computability.Circuit.Barrington`, under
standard Lean axioms:

- **Block prefix products** (`blockPrefixProd`, `blockPrefixEq`): monoid products over $b$-bit
  block prefixes, with zero, successor, and homomorphism laws.
- **Modular circuit combinators** (`ModGate.{castLE, shiftGates, toModulus}`,
  `ModCircuit.{toModulus, const, not, bank, bankWire, appendLayer, allFin, anyFin,
  appendConjModEq, modEq}`): constant-depth composition, circuit packing, and $\mathrm{MOD}_d$
  residue tests.
- **Solvable word-problem bounds** (`solvable_prefixProdEq_inACC0`,
  `solvable_groupWordProblem_inACC0`, `abelian_groupWordProblem_inACC0`,
  `zmod_wordProblem_inACC0`): induction along the derived series via Schreier cocycles and
  finite abelian cyclic decomposition.
- **Concrete separations** (`zmod2Decoder`, `zmod2_wordProblem_inACC0_and_not_inAC0`,
  `perm3_wordProblem_inACC0`, `perm5Decoder`, `perm5_wordProblem_not_inAC0`,
  `exists_solvable_and_nonsolvable_wordProblem_acc0_vs_ac0`): separating $\mathsf{ACC}^0$ from
  $\mathsf{AC}^0$ via $\mathbb{Z}/2\mathbb{Z}$ parity and $S_3$ vs. $S_5$.
-/

public section

namespace BooleanCircuit

/-! ### Block Prefix Products -/

section BlockPrefix

private def blockVal {M : Type*} {b n : ℕ} (dec : (Fin b → Bool) → M)
    (v : Fin n → Bool) (j : ℕ) (_ : j < n / b) : M :=
  dec fun k ↦ v ⟨j * b + k.val, by nlinarith [k.isLt, Nat.div_mul_le_self n b]⟩

/-- Ordered product in monoid $M$ of the first $\min(r, \lfloor n / b \rfloor)$ contiguous
$b$-bit blocks of `v : Fin n → Bool` decoded by `dec : (Fin b → Bool) → M`. -/
def blockPrefixProd {M : Type*} [Monoid M] {b : ℕ} (dec : (Fin b → Bool) → M)
    (r n : ℕ) (v : Fin n → Bool) : M :=
  ((List.range (min r (n / b))).map fun j ↦
    if hj : j < n / b then blockVal dec v j hj else 1).prod

/-- Definitional unfolding of `blockPrefixProd`. -/
lemma blockPrefixProd_def {M : Type*} [Monoid M] {b : ℕ} (dec : (Fin b → Bool) → M)
    (r n : ℕ) (v : Fin n → Bool) :
    blockPrefixProd dec r n v = ((List.range (min r (n / b))).map fun j ↦
      if hj : j < n / b then
        dec fun k ↦ v ⟨j * b + k.val, by nlinarith [k.isLt, Nat.div_mul_le_self n b]⟩
      else 1).prod := by unfold blockPrefixProd blockVal; rfl

/-- The empty prefix product equals `1`. -/
@[simp, grind =] lemma blockPrefixProd_zero {M : Type*} [Monoid M] {b : ℕ}
    (dec : (Fin b → Bool) → M) (n : ℕ) (v : Fin n → Bool) :
    blockPrefixProd dec 0 n v = 1 := by rw [blockPrefixProd_def]; simp

/-- For `n / b ≤ r`, `blockPrefixProd` agrees with `blockWordProd`. -/
lemma blockPrefixProd_eq_blockWordProd {M : Type*} [Monoid M] {b : ℕ}
    (dec : (Fin b → Bool) → M) {r n : ℕ} (hr : n / b ≤ r) (v : Fin n → Bool) :
    blockPrefixProd dec r n v = blockWordProd dec n v := by
  rw [blockPrefixProd_def, blockWordProd_def, min_eq_right hr]
  congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by
    simp only [List.length_map, List.length_range] at hi; simp [hi]

/-- At `r = n / b`, `blockPrefixProd` equals `blockWordProd`. -/
@[simp, grind =] lemma blockPrefixProd_div {M : Type*} [Monoid M] {b : ℕ}
    (dec : (Fin b → Bool) → M) (n : ℕ) (v : Fin n → Bool) :
    blockPrefixProd dec (n / b) n v = blockWordProd dec n v :=
  blockPrefixProd_eq_blockWordProd dec le_rfl v

/-- Extending the prefix by one block (`r < n / b`) right-multiplies by block `r`. -/
lemma blockPrefixProd_succ {M : Type*} [Monoid M] {b : ℕ} (dec : (Fin b → Bool) → M)
    {r n : ℕ} (hr : r < n / b) (v : Fin n → Bool) :
    blockPrefixProd dec (r + 1) n v = blockPrefixProd dec r n v *
      dec fun k ↦ v ⟨r * b + k.val, by nlinarith [k.isLt, Nat.div_mul_le_self n b]⟩ := by
  rw [blockPrefixProd_def, blockPrefixProd_def, min_eq_left hr, min_eq_left hr.le,
    List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  simp [hr]

/-- Applying a monoid homomorphism commutes with `blockPrefixProd`. -/
lemma blockPrefixProd_map {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N) {b : ℕ}
    (dec : (Fin b → Bool) → M) (r n : ℕ) (v : Fin n → Bool) :
    φ (blockPrefixProd dec r n v) = blockPrefixProd (φ ∘ dec) r n v := by
  rw [blockPrefixProd_def, blockPrefixProd_def, map_list_prod, List.map_map]
  congr 1; apply List.map_congr_left; intro j _; dsimp only [Function.comp_def]
  split_ifs <;> simp

/-- Boolean indicator deciding whether the `r`-block prefix product of `v` equals `g`. -/
noncomputable def blockPrefixEq {G : Type*} [Group G] {b : ℕ} (dec : (Fin b → Bool) → G)
    (r : ℕ) (g : G) (n : ℕ) (v : Fin n → Bool) : Bool := by
  classical exact decide (blockPrefixProd dec r n v = g)

/-- Characterization of `blockPrefixEq` returning `true`. -/
@[simp, grind =] lemma blockPrefixEq_eq_true_iff {G : Type*} [Group G] {b : ℕ}
    (dec : (Fin b → Bool) → G) (r : ℕ) (g : G) (n : ℕ) (v : Fin n → Bool) :
    blockPrefixEq dec r g n v = true ↔ blockPrefixProd dec r n v = g := by
  unfold blockPrefixEq; simp

end BlockPrefix

/-! ### Modular Circuit Combinators -/

private lemma bool_finset_inf_eq_true_iff {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    s.inf f = true ↔ ∀ i ∈ s, f i = true :=
  ⟨fun h _ hi ↦ le_antisymm (Bool.le_true _) (h ▸ Finset.inf_le hi),
   fun h ↦ le_antisymm (Bool.le_true _) (Finset.le_inf fun i hi ↦ (h i hi).symm.le)⟩

private lemma bool_finset_sup_eq_true_iff {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    s.sup f = true ↔ ∃ i ∈ s, f i = true := by
  constructor
  · intro h; by_contra hn; push Not at hn
    have hb : s.sup f = false := le_antisymm
      (Finset.sup_le fun i hi ↦ (Bool.eq_false_iff.mpr (hn i hi)).le) (Bool.false_le _)
    rw [hb] at h; exact Bool.false_ne_true h
  · rintro ⟨_, hi, hfi⟩
    exact le_antisymm (Bool.le_true _) (le_trans hfi.symm.le (Finset.le_sup hi))

namespace ModGate
section Combinators
variable {α : Type*} {m m' k k' : ℕ}

/-- Embeds a stage-$k$ modular gate into stage $k'$ when $k \le k'$. -/
def castLE (h : k ≤ k') (g : ModGate α m k) : ModGate α m k' :=
  let f : Wire α k ↪ Wire α k' :=
    ⟨Wire.castLE h, fun a b e ↦ by cases a <;> cases b <;> simp_all [Fin.ext_iff]⟩
  match g with
  | .compl w => .compl (w.castLE h) | .inf s => .inf (s.map f)
  | .sup s => .sup (s.map f) | .modZero d hd hdvd s => .modZero d hd hdvd (s.map f)

/-- Definitional unfolding of `ModGate.castLE`. -/
lemma castLE_def (h : k ≤ k') (g : ModGate α m k) : g.castLE h = match g with
    | .compl w => .compl (w.castLE h)
    | .inf s => .inf (s.map ⟨Wire.castLE h,
        fun a b e ↦ by cases a <;> cases b <;> simp_all [Fin.ext_iff]⟩)
    | .sup s => .sup (s.map ⟨Wire.castLE h,
        fun a b e ↦ by cases a <;> cases b <;> simp_all [Fin.ext_iff]⟩)
    | .modZero d hd hdvd s => .modZero d hd hdvd (s.map ⟨Wire.castLE h,
        fun a b e ↦ by cases a <;> cases b <;> simp_all [Fin.ext_iff]⟩) := by
  unfold castLE; cases g <;> rfl

/-- Stage-casting along `le_rfl` is the identity on `ModGate`. -/
@[simp, grind =] lemma castLE_rfl (g : ModGate α m k) : g.castLE le_rfl = g := by
  have hm : ∀ (f : Wire α k ↪ Wire α k), (∀ w, f w = w) → ∀ s : Finset (Wire α k),
      s.map f = s := fun f hf s ↦ by ext w; simp [hf]
  unfold castLE; cases g with
  | compl w => simp [Wire.castLE_rfl]
  | inf s | sup s | modZero _ _ _ s => dsimp only; rw [hm _ fun w ↦ Wire.castLE_rfl w]

/-- Evaluation of `g.castLE h` pulls back `prev` along `Fin.castLE h`. -/
@[simp, grind =] lemma evalVal_castLE (h : k ≤ k') (v : α → Bool) (prev : Fin k' → Bool)
    (g : ModGate α m k) :
    (g.castLE h).evalVal v prev = g.evalVal v (fun j ↦ prev (j.castLE h)) := by
  unfold castLE; cases g with
  | compl w => simp
  | inf s =>
    simp only [evalVal_inf, Finset.inf_map]
    exact Finset.inf_congr rfl fun w _ ↦ Wire.evalVal_castLE h v prev w
  | sup s =>
    simp only [evalVal_sup, Finset.sup_map]
    exact Finset.sup_congr rfl fun w _ ↦ Wire.evalVal_castLE h v prev w
  | modZero d hd hdvd s =>
    classical
    simp only [evalVal_modZero, Finset.filter_map, Finset.card_map]
    have hf : ∀ (f : Wire α k ↪ Wire α k'), (∀ w, f w = w.castLE h) →
        s.filter ((fun w ↦ Wire.evalVal v prev w = true) ∘ f) =
          s.filter (fun w ↦ Wire.evalVal v (fun j ↦ prev (j.castLE h)) w = true) :=
      fun f hf ↦ Finset.filter_congr fun w _ ↦ by simp [hf]
    rw [hf _ fun _ ↦ rfl]

/-- Depth of `g.castLE h` pulls back `prev` along `Fin.castLE h`. -/
@[simp, grind =] lemma depthVal_castLE (h : k ≤ k') (prev : Fin k' → ℕ) (g : ModGate α m k) :
    (g.castLE h).depthVal prev = g.depthVal (fun j ↦ prev (j.castLE h)) := by
  unfold castLE; cases g with
  | compl w => simp
  | inf s | sup s | modZero _ _ _ s =>
    simp only [depthVal_inf, depthVal_sup, depthVal_modZero, Finset.sup_map]
    congr 1; exact Finset.sup_congr rfl fun w _ ↦ by
      dsimp only [Function.comp_def]; exact Wire.depthVal_castLE h prev w

/-- Shifts all internal gate wire references of a stage-$k$ modular gate upward by $s$. -/
def shiftGates (s : ℕ) (g : ModGate α m k) : ModGate α m (s + k) :=
  let f : Wire α k ↪ Wire α (s + k) :=
    ⟨Wire.shiftGates s, fun a b e ↦ by cases a <;> cases b <;> simp_all [Fin.ext_iff]⟩
  match g with
  | .compl w => .compl (w.shiftGates s) | .inf S => .inf (S.map f)
  | .sup S => .sup (S.map f) | .modZero d hd hdvd S => .modZero d hd hdvd (S.map f)

/-- Definitional unfolding of `ModGate.shiftGates`. -/
lemma shiftGates_def (s : ℕ) (g : ModGate α m k) : g.shiftGates s = match g with
    | .compl w => .compl (w.shiftGates s)
    | .inf S => .inf (S.map ⟨Wire.shiftGates s,
        fun a b e ↦ by cases a <;> cases b <;> simp_all [Fin.ext_iff]⟩)
    | .sup S => .sup (S.map ⟨Wire.shiftGates s,
        fun a b e ↦ by cases a <;> cases b <;> simp_all [Fin.ext_iff]⟩)
    | .modZero d hd hdvd S => .modZero d hd hdvd (S.map ⟨Wire.shiftGates s,
        fun a b e ↦ by cases a <;> cases b <;> simp_all [Fin.ext_iff]⟩) := by
  unfold shiftGates; cases g <;> rfl

/-- Evaluation of `g.shiftGates s` pulls back `prev` by adding $s$ to gate indices. -/
@[simp, grind =] lemma evalVal_shiftGates (s : ℕ) (v : α → Bool) (prev : Fin (s + k) → Bool)
    (g : ModGate α m k) :
    (g.shiftGates s).evalVal v prev = g.evalVal v (fun j ↦ prev ⟨s + j.val, by omega⟩) := by
  unfold shiftGates; cases g with
  | compl w => simp
  | inf S =>
    simp only [evalVal_inf, Finset.inf_map]
    exact Finset.inf_congr rfl fun w _ ↦ Wire.evalVal_shiftGates s v prev w
  | sup S =>
    simp only [evalVal_sup, Finset.sup_map]
    exact Finset.sup_congr rfl fun w _ ↦ Wire.evalVal_shiftGates s v prev w
  | modZero d hd hdvd S =>
    classical
    simp only [evalVal_modZero, Finset.filter_map, Finset.card_map]
    have hf : ∀ (f : Wire α k ↪ Wire α (s + k)), (∀ w, f w = w.shiftGates s) →
        S.filter ((fun w ↦ Wire.evalVal v prev w = true) ∘ f) =
          S.filter (fun w ↦ Wire.evalVal v (fun j ↦ prev ⟨s + j.val, by omega⟩) w = true) :=
      fun f hf ↦ Finset.filter_congr fun w _ ↦ by simp [hf]
    rw [hf _ fun _ ↦ rfl]

/-- Depth of `g.shiftGates s` pulls back `prev` by adding $s$ to gate indices. -/
@[simp, grind =] lemma depthVal_shiftGates (s : ℕ) (prev : Fin (s + k) → ℕ) (g : ModGate α m k) :
    (g.shiftGates s).depthVal prev = g.depthVal (fun j ↦ prev ⟨s + j.val, by omega⟩) := by
  unfold shiftGates; cases g with
  | compl w => simp
  | inf S | sup S | modZero _ _ _ S =>
    simp only [depthVal_inf, depthVal_sup, depthVal_modZero, Finset.sup_map]
    congr 1; exact Finset.sup_congr rfl fun w _ ↦ by
      dsimp only [Function.comp_def]; exact Wire.depthVal_shiftGates s prev w

/-- Weakens the modulus bound of a `ModGate` along `m ∣ m'`. -/
def toModulus (hm : m ∣ m') : ModGate α m k → ModGate α m' k
  | .compl w => .compl w | .inf S => .inf S | .sup S => .sup S
  | .modZero d hd hdvd S => .modZero d hd (dvd_trans hdvd hm) S

/-- Definitional unfolding of `ModGate.toModulus`. -/
lemma toModulus_def (hm : m ∣ m') (g : ModGate α m k) :
    g.toModulus hm = match g with
      | .compl w => .compl w | .inf S => .inf S | .sup S => .sup S
      | .modZero d hd hdvd S => .modZero d hd (dvd_trans hdvd hm) S := by unfold toModulus; rfl

/-- `ModGate.toModulus` preserves Boolean evaluation. -/
@[simp, grind =] lemma evalVal_toModulus (hm : m ∣ m') (v : α → Bool) (prev : Fin k → Bool)
    (g : ModGate α m k) : (g.toModulus hm).evalVal v prev = g.evalVal v prev := by
  rw [toModulus_def]; cases g <;> simp

/-- `ModGate.toModulus` preserves combinational gate depth. -/
@[simp, grind =] lemma depthVal_toModulus (hm : m ∣ m') (prev : Fin k → ℕ)
    (g : ModGate α m k) : (g.toModulus hm).depthVal prev = g.depthVal prev := by
  rw [toModulus_def]; cases g <;> simp

end Combinators
end ModGate

namespace ModCircuit
section Combinators
variable {α : Type*} {m m' : ℕ}

/-- Prefix-agreement invariance of `ModCircuit.gateVal`. -/
lemma gateVal_congr_prefix {C₁ C₂ : ModCircuit α m} {s : ℕ} (hs₁ : s ≤ C₁.size)
    (hs₂ : s ≤ C₂.size)
    (hg : ∀ i (hi : i < s),
      C₁.gates ⟨i, Nat.lt_of_lt_of_le hi hs₁⟩ = C₂.gates ⟨i, Nat.lt_of_lt_of_le hi hs₂⟩)
    (v : α → Bool) : ∀ k (hk : k < s),
    C₁.gateVal v ⟨k, Nat.lt_of_lt_of_le hk hs₁⟩ = C₂.gateVal v ⟨k, Nat.lt_of_lt_of_le hk hs₂⟩
  | k, hk => by
    rw [gateVal_eq, gateVal_eq, hg k hk]
    congr 1; ext j; exact gateVal_congr_prefix hs₁ hs₂ hg v j.val (Nat.lt_trans j.isLt hk)

/-- Prefix-agreement invariance of `ModCircuit.gateDepth`. -/
lemma gateDepth_congr_prefix {C₁ C₂ : ModCircuit α m} {s : ℕ} (hs₁ : s ≤ C₁.size)
    (hs₂ : s ≤ C₂.size)
    (hg : ∀ i (hi : i < s),
      C₁.gates ⟨i, Nat.lt_of_lt_of_le hi hs₁⟩ = C₂.gates ⟨i, Nat.lt_of_lt_of_le hi hs₂⟩) :
    ∀ k (hk : k < s),
    C₁.gateDepth ⟨k, Nat.lt_of_lt_of_le hk hs₁⟩ = C₂.gateDepth ⟨k, Nat.lt_of_lt_of_le hk hs₂⟩
  | k, hk => by
    rw [gateDepth_eq, gateDepth_eq, hg k hk]
    congr 1; ext j; exact gateDepth_congr_prefix hs₁ hs₂ hg j.val (Nat.lt_trans j.isLt hk)

/-- Evaluating a stage-cast wire `w.castLE hkm` in `C` agrees with evaluating `w`. -/
@[simp, grind =] lemma wireVal_castLE (C : ModCircuit α m) (v : α → Bool) {k m₁ : ℕ}
    (hkm : k ≤ m₁) (hm : m₁ ≤ C.size) (w : Wire α k) :
    C.wireVal v hm (w.castLE hkm) = C.wireVal v (le_trans hkm hm) w := by
  rw [wireVal_def, wireVal_def, Wire.evalVal_castLE]; rfl

/-- Combinational depth of a stage-cast wire `w.castLE hkm` equals that of `w`. -/
@[simp, grind =] lemma wireDepth_castLE (C : ModCircuit α m) {k m₁ : ℕ}
    (hkm : k ≤ m₁) (hm : m₁ ≤ C.size) (w : Wire α k) :
    C.wireDepth hm (w.castLE hkm) = C.wireDepth (le_trans hkm hm) w := by
  rw [wireDepth_def, wireDepth_def, Wire.depthVal_castLE]; rfl

/-- Constant-depth zero-gate `ModCircuit` outputting constant Boolean `b`. -/
def const (m : ℕ) (b : Bool) : ModCircuit α m where
  size := 0; gates k := Fin.elim0 k; output := .const b

/-- Gate count of `ModCircuit.const` is `0`. -/
@[simp, grind =] lemma size_const (m : ℕ) (b : Bool) : (const (α := α) m b).size = 0 := by
  unfold const; rfl

/-- Output wire of `ModCircuit.const` is `.const b`. -/
lemma output_const (m : ℕ) (b : Bool) :
    (const (α := α) m b).output = (size_const (α := α) m b) ▸ .const b := by unfold const; rfl

/-- `ModCircuit.const m b` evaluates to `b` on every assignment. -/
@[simp, grind =] lemma eval_const (m : ℕ) (b : Bool) (v : α → Bool) :
    (const (α := α) m b).eval v = b := by rw [eval_def, wireVal_def]; unfold const; simp

/-- `ModCircuit.const m b` has combinational depth `0`. -/
@[simp, grind =] lemma depth_const (m : ℕ) (b : Bool) :
    (const (α := α) m b).depth = 0 := by rw [depth_def, wireDepth_def]; unfold const; simp

/-- `ModCircuit.const m b` computes the constant function `fun _ ↦ b`. -/
lemma computes_const (m : ℕ) (b : Bool) : (const (α := α) m b).Computes (fun _ ↦ b) := by
  rw [computes_iff]; intro v; exact eval_const m b v

/-- Lifts a `ModCircuit α m` to modulus bound `m'` whenever `m ∣ m'`. -/
def toModulus (hm : m ∣ m') (C : ModCircuit α m) : ModCircuit α m' where
  size := C.size; gates k := (C.gates k).toModulus hm; output := C.output

/-- `ModCircuit.toModulus` preserves circuit gate count. -/
@[simp, grind =] lemma size_toModulus (hm : m ∣ m') (C : ModCircuit α m) :
    (C.toModulus hm).size = C.size := by unfold toModulus; rfl

/-- `ModCircuit.toModulus` preserves the output wire. -/
lemma output_toModulus (hm : m ∣ m') (C : ModCircuit α m) :
    (C.toModulus hm).output = (size_toModulus hm C) ▸ C.output := by unfold toModulus; rfl

private lemma gateVal_toModulus (hm : m ∣ m') (C : ModCircuit α m) (v : α → Bool) :
    ∀ k (hk : k < C.size),
      (C.toModulus hm).gateVal v ⟨k, Nat.lt_of_lt_of_eq hk (size_toModulus hm C).symm⟩ =
        C.gateVal v ⟨k, hk⟩
  | k, hk => by
    rw [gateVal_eq, gateVal_eq, show (fun j : Fin k ↦ (C.toModulus hm).gateVal v ⟨j.val, by
        rw [size_toModulus]; exact Nat.lt_trans j.isLt hk⟩) = fun j : Fin k ↦
        C.gateVal v ⟨j.val, Nat.lt_trans j.isLt hk⟩ from
      funext fun j ↦ gateVal_toModulus hm C v j.val (Nat.lt_trans j.isLt hk)]
    unfold toModulus; exact ModGate.evalVal_toModulus hm v _ (C.gates ⟨k, hk⟩)

/-- `ModCircuit.toModulus` preserves circuit evaluation. -/
@[simp, grind =] lemma eval_toModulus (hm : m ∣ m') (C : ModCircuit α m) (v : α → Bool) :
    (C.toModulus hm).eval v = C.eval v := by
  rw [eval_def, eval_def, wireVal_def, wireVal_def, show (fun j : Fin (C.toModulus hm).size ↦
      (C.toModulus hm).gateVal v j) = fun j : Fin (C.toModulus hm).size ↦
      C.gateVal v ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (size_toModulus hm C)⟩ from funext fun j ↦
    gateVal_toModulus hm C v j.val (Nat.lt_of_lt_of_eq j.isLt (size_toModulus hm C))]
  unfold toModulus; rfl

private lemma gateDepth_toModulus (hm : m ∣ m') (C : ModCircuit α m) :
    ∀ k (hk : k < C.size),
      (C.toModulus hm).gateDepth ⟨k, Nat.lt_of_lt_of_eq hk (size_toModulus hm C).symm⟩ =
        C.gateDepth ⟨k, hk⟩
  | k, hk => by
    rw [gateDepth_eq, gateDepth_eq, show (fun j : Fin k ↦ (C.toModulus hm).gateDepth ⟨j.val, by
        rw [size_toModulus]; exact Nat.lt_trans j.isLt hk⟩) = fun j : Fin k ↦
        C.gateDepth ⟨j.val, Nat.lt_trans j.isLt hk⟩ from
      funext fun j ↦ gateDepth_toModulus hm C j.val (Nat.lt_trans j.isLt hk)]
    unfold toModulus; exact ModGate.depthVal_toModulus hm _ (C.gates ⟨k, hk⟩)

/-- `ModCircuit.toModulus` preserves combinational depth. -/
@[simp, grind =] lemma depth_toModulus (hm : m ∣ m') (C : ModCircuit α m) :
    (C.toModulus hm).depth = C.depth := by
  rw [depth_def, depth_def, wireDepth_def, wireDepth_def,
    show (fun j : Fin (C.toModulus hm).size ↦ (C.toModulus hm).gateDepth j) =
      fun j : Fin (C.toModulus hm).size ↦
      C.gateDepth ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (size_toModulus hm C)⟩ from funext fun j ↦
    gateDepth_toModulus hm C j.val (Nat.lt_of_lt_of_eq j.isLt (size_toModulus hm C))]
  unfold toModulus; rfl

/-- `ModCircuit.toModulus` preserves the computed Boolean function. -/
lemma computes_toModulus (hm : m ∣ m') {C : ModCircuit α m} {f : (α → Bool) → Bool}
    (hC : C.Computes f) : (C.toModulus hm).Computes f := by
  rw [computes_iff] at hC ⊢; intro v; rw [eval_toModulus, hC v]

/-- Appends `L` gates at stage `C.size` (all inputs at stage `C.size`) and selects `out`. -/
def appendLayer (C : ModCircuit α m) (L : ℕ) (layer : Fin L → ModGate α m C.size)
    (out : Wire α (C.size + L)) : ModCircuit α m where
  size := C.size + L
  gates k := if hk : k.val < C.size then C.gates ⟨k.val, hk⟩
    else (layer ⟨k.val - C.size, by omega⟩).castLE (Nat.not_lt.mp hk)
  output := out

/-- Gate count of `C.appendLayer L layer out` is `C.size + L`. -/
@[simp, grind =] lemma size_appendLayer (C : ModCircuit α m) (L : ℕ)
    (layer : Fin L → ModGate α m C.size) (out : Wire α (C.size + L)) :
    (C.appendLayer L layer out).size = C.size + L := by unfold appendLayer; rfl

/-- Output wire of `C.appendLayer L layer out` is `out`. -/
lemma output_appendLayer (C : ModCircuit α m) (L : ℕ)
    (layer : Fin L → ModGate α m C.size) (out : Wire α (C.size + L)) :
    (C.appendLayer L layer out).output = (size_appendLayer C L layer out) ▸ out := by
  unfold appendLayer; rfl

private lemma gates_appendLayer_lt (C : ModCircuit α m) (L : ℕ)
    (layer : Fin L → ModGate α m C.size) (out : Wire α (C.size + L)) (i : ℕ) (hi : i < C.size) :
    (C.appendLayer L layer out).gates ⟨i, by rw [size_appendLayer]; omega⟩ =
      C.gates ⟨i, hi⟩ := by unfold appendLayer; simp only [hi, ↓reduceDIte]

private lemma gates_appendLayer_add (C : ModCircuit α m) (L : ℕ)
    (layer : Fin L → ModGate α m C.size) (out : Wire α (C.size + L)) (j : Fin L) :
    (C.appendLayer L layer out).gates ⟨C.size + j.val, by rw [size_appendLayer]; omega⟩ =
      (layer j).castLE (Nat.le_add_right C.size j.val) := by
  have hnot : ¬ C.size + j.val < C.size := by omega
  unfold appendLayer; simp only [hnot, ↓reduceDIte]
  rw [show ∀ p, (⟨C.size + j.val - C.size, p⟩ : Fin L) = j from
    fun _ ↦ Fin.ext (Nat.add_sub_cancel_left _ _)]

/-- Gate evaluation at existing indices `< C.size` is unchanged by `appendLayer`. -/
lemma gateVal_appendLayer_lt (C : ModCircuit α m) (L : ℕ)
    (layer : Fin L → ModGate α m C.size) (out : Wire α (C.size + L))
    (v : α → Bool) (i : Fin C.size) :
    (C.appendLayer L layer out).gateVal v ⟨i.val, by rw [size_appendLayer]; omega⟩ =
      C.gateVal v i :=
  gateVal_congr_prefix (by rw [size_appendLayer]; omega) le_rfl
    (fun k hk ↦ gates_appendLayer_lt C L layer out k hk) v i.val i.isLt

/-- Gate evaluation at a newly appended gate `C.size + j.val`. -/
lemma gateVal_appendLayer_add (C : ModCircuit α m) (L : ℕ)
    (layer : Fin L → ModGate α m C.size) (out : Wire α (C.size + L))
    (v : α → Bool) (j : Fin L) :
    (C.appendLayer L layer out).gateVal v ⟨C.size + j.val, by rw [size_appendLayer]; omega⟩ =
      (layer j).evalVal v (C.gateVal v) := by
  rw [gateVal_eq, gates_appendLayer_add, ModGate.evalVal_castLE]
  congr 1; ext t; exact gateVal_appendLayer_lt C L layer out v t

/-- Gate depth at existing indices `< C.size` is unchanged by `appendLayer`. -/
lemma gateDepth_appendLayer_lt (C : ModCircuit α m) (L : ℕ)
    (layer : Fin L → ModGate α m C.size) (out : Wire α (C.size + L)) (i : Fin C.size) :
    (C.appendLayer L layer out).gateDepth ⟨i.val, by rw [size_appendLayer]; omega⟩ =
      C.gateDepth i :=
  gateDepth_congr_prefix (by rw [size_appendLayer]; omega) le_rfl
    (fun k hk ↦ gates_appendLayer_lt C L layer out k hk) i.val i.isLt

/-- Gate depth at a newly appended gate `C.size + j.val`. -/
lemma gateDepth_appendLayer_add (C : ModCircuit α m) (L : ℕ)
    (layer : Fin L → ModGate α m C.size) (out : Wire α (C.size + L)) (j : Fin L) :
    (C.appendLayer L layer out).gateDepth ⟨C.size + j.val, by rw [size_appendLayer]; omega⟩ =
      (layer j).depthVal C.gateDepth := by
  rw [gateDepth_eq, gates_appendLayer_add, ModGate.depthVal_castLE]
  congr 1; ext t; exact gateDepth_appendLayer_lt C L layer out t

/-- Evaluating a stage-`C.size` wire inside `C.appendLayer L layer out` agrees with `C`. -/
@[simp, grind =] lemma wireVal_appendLayer (C : ModCircuit α m) (L : ℕ)
    (layer : Fin L → ModGate α m C.size) (out : Wire α (C.size + L))
    (v : α → Bool) (w : Wire α C.size) :
    (C.appendLayer L layer out).wireVal v
        (by rw [size_appendLayer]; exact Nat.le_add_right _ _) w =
      C.wireVal v le_rfl w := by
  rw [wireVal_def, wireVal_def]; congr 1; ext t; exact gateVal_appendLayer_lt C L layer out v t

/-- Depth of a stage-`C.size` wire inside `C.appendLayer L layer out` agrees with `C`. -/
@[simp, grind =] lemma wireDepth_appendLayer (C : ModCircuit α m) (L : ℕ)
    (layer : Fin L → ModGate α m C.size) (out : Wire α (C.size + L)) (w : Wire α C.size) :
    (C.appendLayer L layer out).wireDepth
        (by rw [size_appendLayer]; exact Nat.le_add_right _ _) w =
      C.wireDepth le_rfl w := by
  rw [wireDepth_def, wireDepth_def]; congr 1; ext t
  exact gateDepth_appendLayer_lt C L layer out t

/-- Evaluating an embedded stage-`C.size` wire in `C.appendLayer L layer out` agrees with `C`. -/
lemma wireVal_appendLayer_castLE (C : ModCircuit α m) (L : ℕ)
    (layer : Fin L → ModGate α m C.size) (out : Wire α (C.size + L))
    (v : α → Bool) (h : C.size ≤ (C.appendLayer L layer out).size) (w : Wire α C.size) :
    (C.appendLayer L layer out).wireVal v le_rfl (w.castLE h) = C.wireVal v le_rfl w := by
  rw [wireVal_castLE, wireVal_appendLayer]

/-- Depth of an embedded stage-`C.size` wire in `C.appendLayer L layer out` agrees with `C`. -/
lemma wireDepth_appendLayer_castLE (C : ModCircuit α m) (L : ℕ)
    (layer : Fin L → ModGate α m C.size) (out : Wire α (C.size + L))
    (h : C.size ≤ (C.appendLayer L layer out).size) (w : Wire α C.size) :
    (C.appendLayer L layer out).wireDepth le_rfl (w.castLE h) = C.wireDepth le_rfl w := by
  rw [wireDepth_castLE, wireDepth_appendLayer]

private lemma eval_appendLayer_one (C : ModCircuit α m) (layer : Fin 1 → ModGate α m C.size)
    (v : α → Bool) :
    (C.appendLayer 1 layer (.gate ⟨C.size, by omega⟩)).eval v =
      (layer 0).evalVal v (C.gateVal v) := by
  rw [eval_def, wireVal_def, show (C.appendLayer 1 layer (.gate ⟨C.size, by omega⟩)).output =
    .gate ⟨C.size + (0 : Fin 1).val, by rw [size_appendLayer]; omega⟩ by unfold appendLayer; simp]
  rw [Wire.evalVal_gate]; exact gateVal_appendLayer_add C 1 layer _ v 0

private lemma depth_appendLayer_one (C : ModCircuit α m) (layer : Fin 1 → ModGate α m C.size) :
    (C.appendLayer 1 layer (.gate ⟨C.size, by omega⟩)).depth =
      (layer 0).depthVal C.gateDepth := by
  rw [depth_def, wireDepth_def, show (C.appendLayer 1 layer (.gate ⟨C.size, by omega⟩)).output =
    .gate ⟨C.size + (0 : Fin 1).val, by rw [size_appendLayer]; omega⟩ by unfold appendLayer; simp]
  rw [Wire.depthVal_gate]; exact gateDepth_appendLayer_add C 1 layer _ 0

/-- Unary complement of a `ModCircuit`, adding one `compl` gate. -/
def not (C : ModCircuit α m) : ModCircuit α m :=
  C.appendLayer 1 (fun _ ↦ .compl C.output) (.gate ⟨C.size, by omega⟩)

/-- `C.not` has size `C.size + 1`. -/
@[simp, grind =] lemma size_not (C : ModCircuit α m) : C.not.size = C.size + 1 := by
  unfold not; rw [size_appendLayer]

/-- `C.not` evaluates to `!(C.eval v)`. -/
@[simp, grind =] lemma eval_not (C : ModCircuit α m) (v : α → Bool) :
    C.not.eval v = !(C.eval v) := by
  unfold not; rw [eval_appendLayer_one]; simp [eval_def, wireVal_def]

/-- `C.not` has depth `C.depth + 1`. -/
@[simp, grind =] lemma depth_not (C : ModCircuit α m) : C.not.depth = C.depth + 1 := by
  unfold not; rw [depth_appendLayer_one]; simp [depth_def, wireDepth_def]

/-- `C.not` computes `fun v ↦ !(f v)` when `C` computes `f`. -/
lemma computes_not {C : ModCircuit α m} {f : (α → Bool) → Bool} (hC : C.Computes f) :
    C.not.Computes (fun v ↦ !(f v)) := by rw [computes_iff] at hC ⊢; intro v; rw [eval_not, hC v]

private def concatTwo (C₁ C₂ : ModCircuit α m) : ModCircuit α m where
  size := C₁.size + C₂.size
  gates k := if hk : k.val < C₁.size then C₁.gates ⟨k.val, hk⟩
    else ((C₂.gates ⟨k.val - C₁.size, by omega⟩).shiftGates C₁.size).castLE
      (Nat.add_sub_of_le (Nat.not_lt.mp hk)).le
  output := C₂.output.shiftGates C₁.size

private lemma size_concatTwo (C₁ C₂ : ModCircuit α m) :
    (concatTwo C₁ C₂).size = C₁.size + C₂.size := by unfold concatTwo; rfl

private lemma gateVal_concatTwo_left (C₁ C₂ : ModCircuit α m) (v : α → Bool) (i : Fin C₁.size) :
    (concatTwo C₁ C₂).gateVal v ⟨i.val, by rw [size_concatTwo]; omega⟩ = C₁.gateVal v i :=
  gateVal_congr_prefix (by rw [size_concatTwo]; omega) le_rfl
    (fun k hk ↦ by unfold concatTwo; simp only [hk, ↓reduceDIte]) v i.val i.isLt

private lemma gates_concatTwo_add (C₁ C₂ : ModCircuit α m) (j : ℕ) (hj : j < C₂.size) :
    (concatTwo C₁ C₂).gates ⟨C₁.size + j, by rw [size_concatTwo]; omega⟩ =
      (C₂.gates ⟨j, hj⟩).shiftGates C₁.size := by
  have hnot : ¬ C₁.size + j < C₁.size := by omega
  unfold concatTwo; simp only [hnot, ↓reduceDIte]; generalize_proofs h1 h2; revert h1 h2
  rw [Nat.add_sub_cancel_left]; intro _ _; exact ModGate.castLE_rfl _

private lemma gateVal_concatTwo_right (C₁ C₂ : ModCircuit α m) (v : α → Bool) :
    ∀ j (hj : j < C₂.size),
      (concatTwo C₁ C₂).gateVal v ⟨C₁.size + j, by rw [size_concatTwo]; omega⟩ =
        C₂.gateVal v ⟨j, hj⟩
  | j, hj => by
    rw [gateVal_eq, gateVal_eq, gates_concatTwo_add C₁ C₂ j hj, ModGate.evalVal_shiftGates]
    congr 1; ext t; exact gateVal_concatTwo_right C₁ C₂ v t.val (Nat.lt_trans t.isLt hj)

private lemma gateDepth_concatTwo_left (C₁ C₂ : ModCircuit α m) (i : Fin C₁.size) :
    (concatTwo C₁ C₂).gateDepth ⟨i.val, by rw [size_concatTwo]; omega⟩ = C₁.gateDepth i :=
  gateDepth_congr_prefix (by rw [size_concatTwo]; omega) le_rfl
    (fun k hk ↦ by unfold concatTwo; simp only [hk, ↓reduceDIte]) i.val i.isLt

private lemma gateDepth_concatTwo_right (C₁ C₂ : ModCircuit α m) :
    ∀ j (hj : j < C₂.size),
      (concatTwo C₁ C₂).gateDepth ⟨C₁.size + j, by rw [size_concatTwo]; omega⟩ =
        C₂.gateDepth ⟨j, hj⟩
  | j, hj => by
    rw [gateDepth_eq, gateDepth_eq, gates_concatTwo_add C₁ C₂ j hj, ModGate.depthVal_shiftGates]
    congr 1; ext t; exact gateDepth_concatTwo_right C₁ C₂ t.val (Nat.lt_trans t.isLt hj)

/-- Packs a finite family `sub : Fin K → ModCircuit α m` sequentially into one `ModCircuit`. -/
def bank : (K : ℕ) → (Fin K → ModCircuit α m) → ModCircuit α m
  | 0, _ => const m false
  | k + 1, sub => concatTwo (bank k (fun i ↦ sub i.castSucc)) (sub (Fin.last k))

private lemma size_bank_succ (k : ℕ) (sub : Fin (k + 1) → ModCircuit α m) :
    (bank (k + 1) sub).size =
      (bank k (fun i ↦ sub i.castSucc)).size + (sub (Fin.last k)).size := by
  rw [bank.eq_2, size_concatTwo]

/-- Stage wire inside `ModCircuit.bank K sub` carrying the output of `sub i`. -/
def bankWire : (K : ℕ) → (sub : Fin K → ModCircuit α m) → (i : Fin K) →
    Wire α (bank K sub).size
  | 0, _, i => Fin.elim0 i
  | k + 1, sub, i =>
    if hi : i.val < k then
      (bankWire k (fun j ↦ sub j.castSucc) ⟨i.val, hi⟩).castLE
        (by rw [size_bank_succ]; exact Nat.le_add_right _ _)
    else
      ((sub (Fin.last k)).output.shiftGates (bank k (fun j ↦ sub j.castSucc)).size).castLE
        (by rw [size_bank_succ])

/-- Gate count of `ModCircuit.bank K sub` equals `∑ i : Fin K, (sub i).size`. -/
@[simp, grind =] lemma size_bank :
    ∀ (K : ℕ) (sub : Fin K → ModCircuit α m), (bank K sub).size = ∑ i : Fin K, (sub i).size
  | 0, _ => by rw [bank.eq_1, size_const]; simp
  | k + 1, sub => by rw [size_bank_succ, size_bank k _, Fin.sum_univ_castSucc]

/-- Wire `bankWire K sub i` evaluates to `(sub i).eval v`. -/
@[simp, grind =] lemma wireVal_bankWire :
    ∀ (K : ℕ) (sub : Fin K → ModCircuit α m) (v : α → Bool) (i : Fin K),
      (bank K sub).wireVal v le_rfl (bankWire K sub i) = (sub i).eval v
  | 0, _, _, i => Fin.elim0 i
  | k + 1, sub, v, i => by
    by_cases hi : i.val < k
    · rw [show bankWire (k + 1) sub i = (bankWire k (fun j ↦ sub j.castSucc) ⟨i.val, hi⟩).castLE
          (by rw [size_bank_succ]; exact Nat.le_add_right _ _) by
        rw [bankWire.eq_2]; simp only [hi, ↓reduceDIte], wireVal_castLE, wireVal_def,
        show (fun t : Fin (bank k (fun j ↦ sub j.castSucc)).size ↦ (bank (k + 1) sub).gateVal v
          ⟨t.val, Nat.lt_of_lt_of_le t.isLt (by rw [size_bank_succ]; exact Nat.le_add_right _ _)⟩)
          = fun t ↦ (bank k (fun j ↦ sub j.castSucc)).gateVal v t from funext fun t ↦
          gateVal_concatTwo_left (bank k fun j ↦ sub j.castSucc) (sub (Fin.last k)) v t,
        ← wireVal_def]
      exact wireVal_bankWire k (fun j ↦ sub j.castSucc) v ⟨i.val, hi⟩
    · have hl : i = Fin.last k := Fin.ext (by simp; omega)
      subst hl; have hn : ¬ (Fin.last k).val < k := by simp
      rw [show bankWire (k + 1) sub (Fin.last k) = ((sub (Fin.last k)).output.shiftGates
          (bank k (fun j ↦ sub j.castSucc)).size).castLE (by rw [size_bank_succ]) by
        rw [bankWire.eq_2]; simp only [hn, ↓reduceDIte], wireVal_castLE, wireVal_def,
        Wire.evalVal_shiftGates, eval_def, wireVal_def]
      congr 1; ext t; exact gateVal_concatTwo_right
        (bank k fun j ↦ sub j.castSucc) (sub (Fin.last k)) v t.val t.isLt

/-- Depth of `bankWire K sub i` inside `bank K sub` equals `(sub i).depth`. -/
@[simp, grind =] lemma wireDepth_bankWire :
    ∀ (K : ℕ) (sub : Fin K → ModCircuit α m) (i : Fin K),
      (bank K sub).wireDepth le_rfl (bankWire K sub i) = (sub i).depth
  | 0, _, i => Fin.elim0 i
  | k + 1, sub, i => by
    by_cases hi : i.val < k
    · rw [show bankWire (k + 1) sub i = (bankWire k (fun j ↦ sub j.castSucc) ⟨i.val, hi⟩).castLE
          (by rw [size_bank_succ]; exact Nat.le_add_right _ _) by
        rw [bankWire.eq_2]; simp only [hi, ↓reduceDIte], wireDepth_castLE, wireDepth_def,
        show (fun t : Fin (bank k (fun j ↦ sub j.castSucc)).size ↦ (bank (k + 1) sub).gateDepth
          ⟨t.val, Nat.lt_of_lt_of_le t.isLt (by rw [size_bank_succ]; exact Nat.le_add_right _ _)⟩)
          = fun t ↦ (bank k (fun j ↦ sub j.castSucc)).gateDepth t from funext fun t ↦
          gateDepth_concatTwo_left (bank k fun j ↦ sub j.castSucc) (sub (Fin.last k)) t,
        ← wireDepth_def]
      exact wireDepth_bankWire k (fun j ↦ sub j.castSucc) ⟨i.val, hi⟩
    · have hl : i = Fin.last k := Fin.ext (by simp; omega)
      subst hl; have hn : ¬ (Fin.last k).val < k := by simp
      rw [show bankWire (k + 1) sub (Fin.last k) = ((sub (Fin.last k)).output.shiftGates
          (bank k (fun j ↦ sub j.castSucc)).size).castLE (by rw [size_bank_succ]) by
        rw [bankWire.eq_2]; simp only [hn, ↓reduceDIte], wireDepth_castLE, wireDepth_def,
        Wire.depthVal_shiftGates, depth_def, wireDepth_def]
      congr 1; ext t; exact gateDepth_concatTwo_right
        (bank k fun j ↦ sub j.castSucc) (sub (Fin.last k)) t.val t.isLt

/-- Constant-depth fan-in-$K$ conjunction of `sub : Fin K → ModCircuit α m`. -/
def allFin [DecidableEq α] (K : ℕ) (sub : Fin K → ModCircuit α m) : ModCircuit α m :=
  let B := bank K sub
  B.appendLayer 1 (fun _ ↦ .inf (Finset.univ.image (bankWire K sub))) (.gate ⟨B.size, by omega⟩)

/-- Gate count of `ModCircuit.allFin K sub`. -/
@[simp, grind =] lemma size_allFin [DecidableEq α] (K : ℕ) (sub : Fin K → ModCircuit α m) :
    (allFin K sub).size = (∑ i : Fin K, (sub i).size) + 1 := by
  unfold allFin; rw [size_appendLayer, size_bank]

/-- `ModCircuit.allFin K sub` returns `true` iff every subcircuit returns `true`. -/
lemma eval_allFin [DecidableEq α] (K : ℕ) (sub : Fin K → ModCircuit α m) (v : α → Bool) :
    (allFin K sub).eval v = true ↔ ∀ i : Fin K, (sub i).eval v = true := by
  unfold allFin; rw [eval_appendLayer_one, ModGate.evalVal_inf, bool_finset_inf_eq_true_iff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine forall_congr' fun i ↦ ?_; rw [← wireVal_def (hk := le_rfl), wireVal_bankWire]

/-- Combinational depth of `ModCircuit.allFin K sub` is at most `1 + max_i (sub i).depth`. -/
lemma depth_allFin_le [DecidableEq α] (K : ℕ) (sub : Fin K → ModCircuit α m) :
    (allFin K sub).depth ≤ (Finset.univ.sup fun i : Fin K ↦ (sub i).depth) + 1 := by
  unfold allFin; rw [depth_appendLayer_one, ModGate.depthVal_inf, Finset.sup_image]
  refine Nat.add_le_add_right (Finset.sup_le fun i _ ↦ ?_) 1
  dsimp only [Function.comp_def]; rw [← wireDepth_def (hk := le_rfl), wireDepth_bankWire]
  exact Finset.le_sup (f := fun j : Fin K ↦ (sub j).depth) (Finset.mem_univ i)

/-- Constant-depth fan-in-$K$ disjunction of `sub : Fin K → ModCircuit α m`. -/
def anyFin [DecidableEq α] (K : ℕ) (sub : Fin K → ModCircuit α m) : ModCircuit α m :=
  let B := bank K sub
  B.appendLayer 1 (fun _ ↦ .sup (Finset.univ.image (bankWire K sub))) (.gate ⟨B.size, by omega⟩)

/-- Gate count of `ModCircuit.anyFin K sub`. -/
@[simp, grind =] lemma size_anyFin [DecidableEq α] (K : ℕ) (sub : Fin K → ModCircuit α m) :
    (anyFin K sub).size = (∑ i : Fin K, (sub i).size) + 1 := by
  unfold anyFin; rw [size_appendLayer, size_bank]

/-- `ModCircuit.anyFin K sub` returns `true` iff at least one subcircuit returns `true`. -/
lemma eval_anyFin [DecidableEq α] (K : ℕ) (sub : Fin K → ModCircuit α m) (v : α → Bool) :
    (anyFin K sub).eval v = true ↔ ∃ i : Fin K, (sub i).eval v = true := by
  unfold anyFin; rw [eval_appendLayer_one, ModGate.evalVal_sup, bool_finset_sup_eq_true_iff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
  · rintro ⟨_, ⟨i, rfl⟩, hw⟩
    rw [← wireVal_def (hk := le_rfl), wireVal_bankWire] at hw; exact ⟨i, hw⟩
  · rintro ⟨i, hi⟩; refine ⟨bankWire K sub i, ⟨i, rfl⟩, ?_⟩
    rw [← wireVal_def (hk := le_rfl), wireVal_bankWire]; exact hi

/-- Combinational depth of `ModCircuit.anyFin K sub` is at most `1 + max_i (sub i).depth`. -/
lemma depth_anyFin_le [DecidableEq α] (K : ℕ) (sub : Fin K → ModCircuit α m) :
    (anyFin K sub).depth ≤ (Finset.univ.sup fun i : Fin K ↦ (sub i).depth) + 1 := by
  unfold anyFin; rw [depth_appendLayer_one, ModGate.depthVal_sup, Finset.sup_image]
  refine Nat.add_le_add_right (Finset.sup_le fun i _ ↦ ?_) 1
  dsimp only [Function.comp_def]; rw [← wireDepth_def (hk := le_rfl), wireDepth_bankWire]
  exact Finset.le_sup (f := fun j : Fin K ↦ (sub j).depth) (Finset.mem_univ i)

private lemma card_fin_filter_lt {D m' : ℕ} (hm : m' ≤ D) :
    ((Finset.univ : Finset (Fin D)).filter fun c ↦ c.val < m').card = m' :=
  (Finset.card_bij (fun c hc ↦ (⟨c.val, (Finset.mem_filter.mp hc).2⟩ : Fin m'))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun c _ ↦ ⟨⟨c.val, lt_of_lt_of_le c.isLt hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.isLt⟩, rfl⟩)).trans (Finset.card_fin m')

private lemma nat_mod_eq_iff_add_compl_mod_eq_zero {d : ℕ} (hd : 1 ≤ d) (a b : ℕ) :
    (a + (d - b % d) % d) % d = 0 ↔ a % d = b % d := by
  have _ : NeZero d := ⟨by omega⟩
  rw [← ZMod.natCast_eq_natCast_iff' a b d, ← Nat.dvd_iff_mod_eq_zero,
    ← ZMod.natCast_eq_zero_iff (a + (d - b % d) % d) d, Nat.cast_add]
  have hm : (((d - b % d) % d : ℕ) : ZMod d) = -(b : ZMod d) := by
    rw [← ZMod.val_natCast d (d - b % d), ZMod.natCast_zmod_val]
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← ZMod.natCast_zmod_val (b : ZMod d), ZMod.val_natCast, ← Nat.cast_add,
      Nat.sub_add_cancel (Nat.mod_lt b (by omega)).le, ZMod.natCast_self]
  rw [hm, ← sub_eq_add_neg, sub_eq_zero]

/-- Given a circuit `C`, an extra wire `extra`, and $K$ stage-`C.size` wires `wires`,
appends relay gates and $R$ modular zero-test gates testing simultaneously that `extra = true`
and `(∑ i, if wires i then wt t i else 0) % d t = target t % d t` for all `t : Fin R`. -/
def appendConjModEq [DecidableEq α] (C : ModCircuit α m) (extra : Wire α C.size)
    (R : ℕ) (d : Fin R → ℕ) (hd : ∀ t, 1 ≤ d t) (hdvd : ∀ t, d t ∣ m)
    (K : ℕ) (wt : Fin R → Fin K → ℕ) (wires : Fin K → Wire α C.size)
    (target : Fin R → ℕ) : ModCircuit α m :=
  let D := Finset.univ.sup d
  let wFun (q : Fin (K + 1)) := if hq : q.val < K then wires ⟨q.val, hq⟩ else .const true
  let C₁ := C.appendLayer (R * ((K + 1) * D))
    (fun idx ↦ .inf {wFun (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1}) (.const false)
  let emb (t : Fin R) : Fin (K + 1) × Fin D ↪ Wire α (C.size + R * ((K + 1) * D)) :=
    ⟨fun qc ↦ .gate ⟨C.size + (finProdFinEquiv (t, finProdFinEquiv qc)).val, by omega⟩,
      fun _ _ h ↦ finProdFinEquiv.injective (Prod.mk.inj (finProdFinEquiv.injective
        (Fin.ext (Nat.add_left_cancel (Fin.mk.inj (Wire.gate.inj h)))))).2⟩
  let wtFun (t : Fin R) (q : Fin (K + 1)) :=
    if hq : q.val < K then wt t ⟨q.val, hq⟩ % d t else (d t - target t % d t) % d t
  let C₂ := C₁.appendLayer R (fun t ↦ (ModGate.modZero (d t) (hd t) (hdvd t)
    ((Finset.univ.filter fun qc : Fin (K + 1) × Fin D ↦ qc.2.val < wtFun t qc.1).map
      (emb t))).castLE (le_of_eq (size_appendLayer _ _ _ _).symm)) (.const false)
  let extW := extra.castLE (by
    dsimp only [C₂, C₁]; rw [size_appendLayer (C := C₁), size_appendLayer (C := C)]; omega)
  let modWs : Finset (Wire α C₂.size) := Finset.univ.image fun t : Fin R ↦
    .gate ⟨C₁.size + t.val, by dsimp only [C₂]; rw [size_appendLayer (C := C₁)]; omega⟩
  C₂.appendLayer 1 (fun _ ↦ .inf (insert extW modWs)) (.gate ⟨C₂.size, by omega⟩)

/-- Exact gate count of `ModCircuit.appendConjModEq`. -/
@[simp, grind =] lemma size_appendConjModEq [DecidableEq α] (C : ModCircuit α m)
    (extra : Wire α C.size) (R : ℕ) (d : Fin R → ℕ) (hd : ∀ t, 1 ≤ d t) (hdvd : ∀ t, d t ∣ m)
    (K : ℕ) (wt : Fin R → Fin K → ℕ) (wires : Fin K → Wire α C.size) (target : Fin R → ℕ) :
    (C.appendConjModEq extra R d hd hdvd K wt wires target).size =
      C.size + R * ((K + 1) * Finset.univ.sup d) + R + 1 := by
  unfold appendConjModEq; simp only [size_appendLayer]

/-- Evaluation correctness of `ModCircuit.appendConjModEq`. -/
lemma eval_appendConjModEq [DecidableEq α] (C : ModCircuit α m) (extra : Wire α C.size)
    (R : ℕ) (d : Fin R → ℕ) (hd : ∀ t, 1 ≤ d t) (hdvd : ∀ t, d t ∣ m) (K : ℕ)
    (wt : Fin R → Fin K → ℕ) (wires : Fin K → Wire α C.size) (target : Fin R → ℕ)
    (v : α → Bool) :
    (C.appendConjModEq extra R d hd hdvd K wt wires target).eval v = true ↔
      C.wireVal v le_rfl extra = true ∧ ∀ t : Fin R,
        (∑ i : Fin K, if C.wireVal v le_rfl (wires i) = true then wt t i else 0) % d t =
          target t % d t := by
  unfold appendConjModEq; dsimp only; set D := Finset.univ.sup d
  let wFun (q : Fin (K + 1)) := if hq : q.val < K then wires ⟨q.val, hq⟩ else .const true
  let C₁ := C.appendLayer (R * ((K + 1) * D))
    (fun idx ↦ .inf {wFun (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1}) (.const false)
  let emb (t : Fin R) : Fin (K + 1) × Fin D ↪ Wire α (C.size + R * ((K + 1) * D)) :=
    ⟨fun qc ↦ .gate ⟨C.size + (finProdFinEquiv (t, finProdFinEquiv qc)).val, by omega⟩,
      fun _ _ h ↦ finProdFinEquiv.injective (Prod.mk.inj (finProdFinEquiv.injective
        (Fin.ext (Nat.add_left_cancel (Fin.mk.inj (Wire.gate.inj h)))))).2⟩
  let wtFun (t : Fin R) (q : Fin (K + 1)) :=
    if hq : q.val < K then wt t ⟨q.val, hq⟩ % d t else (d t - target t % d t) % d t
  let C₂ := C₁.appendLayer R (fun t ↦ (ModGate.modZero (d t) (hd t) (hdvd t)
    ((Finset.univ.filter fun qc : Fin (K + 1) × Fin D ↦ qc.2.val < wtFun t qc.1).map
      (emb t))).castLE (le_of_eq (size_appendLayer _ _ _ _).symm)) (.const false)
  have hemb : ∀ t qc, emb t qc =
      .gate ⟨C.size + (finProdFinEquiv (t, finProdFinEquiv qc)).val, by omega⟩ := fun _ _ ↦ rfl
  have h1 : ∀ (t : Fin R) (q : Fin (K + 1)) (c : Fin D),
      C₁.gateVal v ⟨C.size + (finProdFinEquiv (t, finProdFinEquiv (q, c))).val,
        by dsimp only [C₁]; rw [size_appendLayer (C := C)]; omega⟩ =
        C.wireVal v le_rfl (wFun q) := fun t q c ↦ by
    dsimp only [C₁]; rw [gateVal_appendLayer_add]
    simp [Equiv.symm_apply_apply, ModGate.evalVal_inf, wireVal_def]
  have h2 : ∀ t : Fin R, C₂.gateVal v ⟨C₁.size + t.val,
        by dsimp only [C₂]; rw [size_appendLayer (C := C₁)]; omega⟩ = true ↔
        (∑ i : Fin K, if C.wireVal v le_rfl (wires i) = true then wt t i else 0) % d t =
          target t % d t := fun t ↦ by
    dsimp only [C₂]; rw [gateVal_appendLayer_add, ModGate.evalVal_castLE,
      ModGate.evalVal_modZero, decide_eq_true_eq, Finset.filter_map, Finset.card_map]
    have hp : ((Finset.univ.filter fun qc : Fin (K + 1) × Fin D ↦
          qc.2.val < wtFun t qc.1).filter ((fun w ↦ Wire.evalVal v (fun j ↦ C₁.gateVal v
          (Fin.castLE (le_of_eq (size_appendLayer C (R * ((K + 1) * D)) _
            (.const false)).symm) j)) w = true) ∘ emb t)) = Finset.univ.filter
          fun qc : Fin (K + 1) × Fin D ↦ C.wireVal v le_rfl (wFun qc.1) = true ∧
            qc.2.val < wtFun t qc.1 := by
      ext qc; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_def]
      rw [hemb t qc, Wire.evalVal_gate, Fin.castLE_mk, h1 t qc.1 qc.2, and_comm]
    rw [hp, Finset.card_filter,
      show (Finset.univ : Finset (Fin (K + 1) × Fin D)) = Finset.univ ×ˢ Finset.univ from rfl,
      Finset.sum_product]
    have ht : ∀ q : Fin (K + 1), (∑ c : Fin D,
          if C.wireVal v le_rfl (wFun q) = true ∧ c.val < wtFun t q then (1 : ℕ) else 0) =
        if C.wireVal v le_rfl (wFun q) = true then wtFun t q else 0 := fun q ↦ by
      by_cases hq : C.wireVal v le_rfl (wFun q) = true
      · simp only [hq, true_and, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
        refine card_fin_filter_lt ?_; dsimp only [wtFun]; split_ifs <;>
          exact le_trans (Nat.mod_lt _ (hd t)).le (Finset.le_sup (Finset.mem_univ t))
      · simp [hq]
    simp_rw [ht, Fin.sum_univ_castSucc]
    rw [show (∑ i : Fin K, if C.wireVal v le_rfl (wFun i.castSucc) = true then
          wtFun t i.castSucc else 0) =
        ∑ i : Fin K, if C.wireVal v le_rfl (wires i) = true then wt t i % d t else 0 from
      Finset.sum_congr rfl fun i _ ↦ by simp [wFun, wtFun, i.isLt],
      show (if C.wireVal v le_rfl (wFun (Fin.last K)) = true then wtFun t (Fin.last K) else 0) =
        (d t - target t % d t) % d t by simp [wFun, wtFun, wireVal_const],
      nat_mod_eq_iff_add_compl_mod_eq_zero (hd t)]
    have _ : NeZero (d t) := ⟨Nat.ne_of_gt (hd t)⟩
    simp only [← ZMod.natCast_eq_natCast_iff']
    rw [show ((∑ i : Fin K, if C.wireVal v le_rfl (wires i) = true then wt t i % d t else 0 : ℕ) :
        ZMod (d t)) = ((∑ i : Fin K, if C.wireVal v le_rfl (wires i) = true then wt t i else 0 :
        ℕ) : ZMod (d t)) from by
      push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> [rw [← ZMod.val_natCast (d t) (wt t i), ZMod.natCast_zmod_val]; rfl]]
  rw [eval_appendLayer_one, ModGate.evalVal_inf, bool_finset_inf_eq_true_iff]
  have hex : (extra.castLE (by dsimp only [C₂, C₁]; rw [size_appendLayer (C := C₁),
      size_appendLayer (C := C)]; omega)).evalVal v (C₂.gateVal v) =
      C.wireVal v le_rfl extra := by
    rw [← wireVal_def (hk := le_rfl), wireVal_castLE, wireVal_def, wireVal_def]; congr 1; ext j
    exact (gateVal_appendLayer_lt C₁ R _ _ v ⟨j.val,
      by dsimp only [C₁]; rw [size_appendLayer (C := C)]; omega⟩).trans
      (gateVal_appendLayer_lt C _ _ _ v j)
  refine ⟨fun hall ↦ ⟨hex ▸ hall _ (Finset.mem_insert_self _ _), fun t ↦ (h2 t).mp ?_⟩, ?_⟩
  · have h := hall (.gate ⟨C₁.size + t.val, by rw [size_appendLayer (C := C₁)]; omega⟩)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
    rw [Wire.evalVal_gate] at h; exact h
  · rintro ⟨hx, ht⟩ w hw; rcases Finset.mem_insert.mp hw with rfl | hmem
    · exact hex.trans hx
    · rcases Finset.mem_image.mp hmem with ⟨t, _, rfl⟩
      rw [Wire.evalVal_gate]; exact (h2 t).mpr (ht t)

/-- Combinational depth of `ModCircuit.appendConjModEq` increases depth by at most `3`. -/
lemma depth_appendConjModEq_le [DecidableEq α] (C : ModCircuit α m) (extra : Wire α C.size)
    (R : ℕ) (d : Fin R → ℕ) (hd : ∀ t, 1 ≤ d t) (hdvd : ∀ t, d t ∣ m) (K : ℕ)
    (wt : Fin R → Fin K → ℕ) (wires : Fin K → Wire α C.size) (target : Fin R → ℕ) :
    (C.appendConjModEq extra R d hd hdvd K wt wires target).depth ≤
      max (C.wireDepth le_rfl extra)
        (Finset.univ.sup fun i ↦ C.wireDepth le_rfl (wires i)) + 3 := by
  unfold appendConjModEq; dsimp only; set D := Finset.univ.sup d
  let W := Finset.univ.sup fun i : Fin K ↦ C.wireDepth le_rfl (wires i)
  let wFun (q : Fin (K + 1)) := if hq : q.val < K then wires ⟨q.val, hq⟩ else .const true
  let C₁ := C.appendLayer (R * ((K + 1) * D))
    (fun idx ↦ .inf {wFun (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1}) (.const false)
  let emb (t : Fin R) : Fin (K + 1) × Fin D ↪ Wire α (C.size + R * ((K + 1) * D)) :=
    ⟨fun qc ↦ .gate ⟨C.size + (finProdFinEquiv (t, finProdFinEquiv qc)).val, by omega⟩,
      fun _ _ h ↦ finProdFinEquiv.injective (Prod.mk.inj (finProdFinEquiv.injective
        (Fin.ext (Nat.add_left_cancel (Fin.mk.inj (Wire.gate.inj h)))))).2⟩
  have hemb : ∀ t qc, emb t qc =
      .gate ⟨C.size + (finProdFinEquiv (t, finProdFinEquiv qc)).val, by omega⟩ := fun _ _ ↦ rfl
  let wtFun (t : Fin R) (q : Fin (K + 1)) :=
    if hq : q.val < K then wt t ⟨q.val, hq⟩ % d t else (d t - target t % d t) % d t
  let C₂ := C₁.appendLayer R (fun t ↦ (ModGate.modZero (d t) (hd t) (hdvd t)
    ((Finset.univ.filter fun qc : Fin (K + 1) × Fin D ↦ qc.2.val < wtFun t qc.1).map
      (emb t))).castLE (le_of_eq (size_appendLayer _ _ _ _).symm)) (.const false)
  have hd1 : ∀ idx : Fin (R * ((K + 1) * D)), C₁.gateDepth ⟨C.size + idx.val,
        by dsimp only [C₁]; rw [size_appendLayer (C := C)]; omega⟩ ≤ W + 1 := fun idx ↦ by
    dsimp only [C₁]; rw [gateDepth_appendLayer_add, ModGate.depthVal_inf, Finset.sup_singleton]
    dsimp only [wFun]; split_ifs
    · rw [← wireDepth_def (hk := le_rfl)]
      exact Nat.add_le_add_right
        (Finset.le_sup (f := fun i : Fin K ↦ C.wireDepth le_rfl (wires i)) (Finset.mem_univ _)) 1
    · rw [Wire.depthVal_const]; omega
  have hd2 : ∀ t : Fin R, C₂.gateDepth ⟨C₁.size + t.val,
        by dsimp only [C₂]; rw [size_appendLayer (C := C₁)]; omega⟩ ≤ W + 2 := fun t ↦ by
    dsimp only [C₂]; rw [gateDepth_appendLayer_add, ModGate.depthVal_castLE,
      ModGate.depthVal_modZero]
    refine Nat.add_le_add_right (Finset.sup_le fun w hw ↦ ?_) 1
    rcases Finset.mem_map.mp hw with ⟨qc, _, rfl⟩; rw [hemb, Wire.depthVal_gate]
    exact hd1 (finProdFinEquiv (t, finProdFinEquiv qc))
  rw [depth_appendLayer_one, ModGate.depthVal_inf]
  refine Nat.add_le_add_right (Finset.sup_le fun w hw ↦ ?_) 1
  rcases Finset.mem_insert.mp hw with rfl | hmem
  · have hex : (extra.castLE (by dsimp only [C₂, C₁]; rw [size_appendLayer (C := C₁),
        size_appendLayer (C := C)]; omega)).depthVal C₂.gateDepth =
        C.wireDepth le_rfl extra := by
      rw [← wireDepth_def (hk := le_rfl), wireDepth_castLE, wireDepth_def, wireDepth_def]
      congr 1; ext j
      exact (gateDepth_appendLayer_lt C₁ R _ _ ⟨j.val,
        by dsimp only [C₁]; rw [size_appendLayer (C := C)]; omega⟩).trans
        (gateDepth_appendLayer_lt C _ _ _ j)
    rw [hex]; omega
  · rcases Finset.mem_image.mp hmem with ⟨t, _, rfl⟩
    rw [Wire.depthVal_gate]; exact le_trans (hd2 t) (by omega)

/-- Constant-depth circuit testing `(∑ i, if (sub i).eval v then wt i else 0) % d = r % d`
via a single `MOD_d` gate over weighted relay copies. -/
def modEq [DecidableEq α] (m d : ℕ) (hd : 1 ≤ d) (hdvd : d ∣ m) (K : ℕ) (wt : Fin K → ℕ)
    (sub : Fin K → ModCircuit α m) (r : ℕ) : ModCircuit α m :=
  (bank K sub).appendConjModEq (.const true) 1 (fun _ ↦ d) (fun _ ↦ hd) (fun _ ↦ hdvd)
    K (fun _ ↦ wt) (bankWire K sub) (fun _ ↦ r)

/-- Exact gate count of `ModCircuit.modEq`. -/
@[simp, grind =] lemma size_modEq [DecidableEq α] (m d : ℕ) (hd : 1 ≤ d) (hdvd : d ∣ m) (K : ℕ)
    (wt : Fin K → ℕ) (sub : Fin K → ModCircuit α m) (r : ℕ) :
    (modEq m d hd hdvd K wt sub r).size = (∑ i : Fin K, (sub i).size) + (K + 1) * d + 2 := by
  have hs : (Finset.univ.sup (fun _ : Fin 1 ↦ d)) = d := le_antisymm
    (Finset.sup_le fun _ _ ↦ le_rfl)
    (Finset.le_sup (f := fun _ : Fin 1 ↦ d) (Finset.mem_univ (0 : Fin 1)))
  unfold modEq; rw [size_appendConjModEq, size_bank, hs]; ring

/-- Evaluation of `ModCircuit.modEq` matches modular weighted sum equality mod `d`. -/
lemma eval_modEq [DecidableEq α] (m d : ℕ) (hd : 1 ≤ d) (hdvd : d ∣ m) (K : ℕ) (wt : Fin K → ℕ)
    (sub : Fin K → ModCircuit α m) (r : ℕ) (v : α → Bool) :
    (modEq m d hd hdvd K wt sub r).eval v =
      decide ((∑ i : Fin K, if (sub i).eval v then wt i else 0) % d = r % d) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]; unfold modEq; rw [eval_appendConjModEq]
  simp only [wireVal_const, wireVal_bankWire, true_and]; exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- Combinational depth of `ModCircuit.modEq` is at most `3 + max_i (sub i).depth`. -/
lemma depth_modEq_le [DecidableEq α] (m d : ℕ) (hd : 1 ≤ d) (hdvd : d ∣ m) (K : ℕ)
    (wt : Fin K → ℕ) (sub : Fin K → ModCircuit α m) (r : ℕ) :
    (modEq m d hd hdvd K wt sub r).depth ≤ (Finset.univ.sup fun i : Fin K ↦ (sub i).depth) + 3 :=
  by
  unfold modEq
  have hle := depth_appendConjModEq_le (bank K sub) (.const true) 1 (fun _ ↦ d)
    (fun _ ↦ hd) (fun _ ↦ hdvd) K (fun _ ↦ wt) (bankWire K sub) (fun _ ↦ r)
  have hc : (bank K sub).wireDepth le_rfl (.const true) = 0 := by rw [wireDepth_def]; simp
  have hb : (Finset.univ.sup fun i : Fin K ↦ (bank K sub).wireDepth le_rfl (bankWire K sub i)) =
      Finset.univ.sup fun i : Fin K ↦ (sub i).depth :=
    Finset.sup_congr rfl fun i _ ↦ wireDepth_bankWire K sub i
  rw [hc, hb, Nat.zero_max] at hle; exact hle

end Combinators
end ModCircuit

/-! ### Solvable Group Word Problem in $\mathsf{ACC}^0$ -/

section SolvableWordProblem

private lemma sum_fin_eq_list_finRange {M : Type*} [AddCommMonoid M] :
    ∀ (r : ℕ) (f : Fin r → M), (∑ j : Fin r, f j) = ((List.finRange r).map f).sum
  | 0, _ => by simp
  | r + 1, f => by
    rw [Fin.sum_univ_castSucc, List.finRange_succ_last, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, sum_fin_eq_list_finRange r (fun j ↦ f j.castSucc),
      List.map_map]; rfl

private lemma prod_fin_eq_list_finRange {M : Type*} [CommMonoid M] :
    ∀ (r : ℕ) (f : Fin r → M), (∏ j : Fin r, f j) = ((List.finRange r).map f).prod
  | 0, _ => by simp
  | r + 1, f => by
    rw [Fin.prod_univ_castSucc, List.finRange_succ_last, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, prod_fin_eq_list_finRange r (fun j ↦ f j.castSucc),
      List.map_map]; rfl

private lemma toAdd_list_prod {M : Type*} [AddMonoid M] :
    ∀ l : List (Multiplicative M), l.prod.toAdd = (l.map Multiplicative.toAdd).sum
  | [] => by simp
  | x :: xs => by simp [toAdd_list_prod xs]

private lemma schreier_telescoping_prod {G Q : Type*} [Group G] [Group Q]
    (π : G →* Q) (s : Q → G) (hs1 : s 1 = 1) {b : ℕ} (dec : (Fin b → Bool) → G)
    (n : ℕ) (v : Fin n → Bool) :
    ∀ r : ℕ, r ≤ n / b →
      ((List.finRange r).map fun j ↦
        let pj := blockPrefixProd (π ∘ dec) j.val n v
        let pj1 := blockPrefixProd (π ∘ dec) (j.val + 1) n v
        let xj := if hj : j.val < n / b then blockVal dec v j.val hj else 1
        s pj * xj * (s pj1)⁻¹).prod =
          blockPrefixProd dec r n v * (s (blockPrefixProd (π ∘ dec) r n v))⁻¹
  | 0, _ => by simp [hs1]
  | r + 1, hr => by
    have hr' : r < n / b := hr
    have ih := schreier_telescoping_prod π s hs1 dec n v r (Nat.le_of_lt hr')
    rw [List.finRange_succ_last, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, List.map_map]
    dsimp only [Function.comp_def, Fin.val_castSucc, Fin.val_last] at *
    rw [ih]; simp only [hr', ↓reduceDIte, blockVal]
    rw [blockPrefixProd_succ dec hr' v]; group

private lemma solvable_prefixProdEq_step {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (hcommA : ⁅A, A⁆ = ⊥) {b : ℕ} (dec : (Fin b → Bool) → G)
    (mQ dQ CQ PQ : ℕ) (hmQ : 2 ≤ mQ)
    (ihQ : ∀ (n r : ℕ) (q : G ⧸ A), r ≤ n / b →
      ∃ c : ModCircuit (Fin n) mQ, c.depth ≤ dQ ∧ c.size ≤ CQ * (n + 1) ^ PQ ∧
        c.Computes (blockPrefixEq ((QuotientGroup.mk' A) ∘ dec) r q n)) :
    ∃ m d C P : ℕ, 2 ≤ m ∧ ∀ (n r : ℕ) (g : G), r ≤ n / b →
      ∃ c : ModCircuit (Fin n) m,
        c.depth ≤ d ∧ c.size ≤ C * (n + 1) ^ P ∧ c.Computes (blockPrefixEq dec r g n) := by
  classical
  let Q := G ⧸ A; let π : G →* Q := QuotientGroup.mk' A
  have hπSurj : Function.Surjective π := QuotientGroup.mk'_surjective A
  have hcentA := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcommA
  let _ : CommGroup ↥A :=
    { (inferInstance : Group ↥A) with mul_comm := fun x y ↦ Subtype.ext ((hcentA y.2) x.1 x.2) }
  let _ : Finite ↥A := Subtype.finite
  obtain ⟨ι, hFinI, ord, hord, ⟨eA⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite ↥A
  let MA : ℕ := Nat.card ↥A; have hMA_pos : 1 ≤ MA := Nat.card_pos
  have hMA_eq : MA = ∏ i : ι, ord i := by
    dsimp only [MA]; rw [Nat.card_congr eA.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let mG : ℕ := mQ * MA; have hmG : 2 ≤ mG := Nat.le_trans hmQ (Nat.le_mul_of_pos_right _ hMA_pos)
  have hmQmG : mQ ∣ mG := dvd_mul_right mQ MA
  let R : ℕ := Fintype.card ι; let eι : ι ≃ Fin R := Fintype.equivFin ι
  let dVec : Fin R → ℕ := fun t ↦ ord (eι.symm t)
  have hdVec : ∀ t, 1 ≤ dVec t := fun t ↦ (hord (eι.symm t)).le
  have hdvdVec : ∀ t, dVec t ∣ mG := fun t ↦
    dvd_mul_of_dvd_right (hMA_eq ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) mQ
  let D : ℕ := Finset.univ.sup dVec
  let _ : Fintype Q := Fintype.ofFinite Q; let _ : Fintype ↥A := Fintype.ofFinite ↥A
  let nQ := Fintype.card Q; let nA := Fintype.card ↥A; let nU := Fintype.card (Fin b → Bool)
  let CG : ℕ := nQ * CQ + 1 + nQ * nQ * nU + nA + R * (nA + 1) * D + R + 1
  refine ⟨mG, dQ + 6, CG, PQ + 1, hmG, fun n r g hr ↦ ?_⟩
  let s : Q → G := fun q ↦ if q = 1 then 1 else Function.surjInv hπSurj q
  have hs1 : s 1 = 1 := by simp [s]
  have hπs : ∀ q : Q, π (s q) = q := fun q ↦ by
    by_cases hq : q = 1 <;> simp [s, hq, Function.surjInv_eq hπSurj]
  have ha_mem : ∀ (q₁ q₂ : Q) (u : Fin b → Bool),
      π (s q₁ * dec u * (s q₂)⁻¹) = q₁ * π (dec u) * q₂⁻¹ := fun q₁ q₂ u ↦ by
    simp [map_mul, map_inv, hπs]
  let eQ := Fintype.equivFin Q
  let subQ : Fin ((r + 1) * nQ) → ModCircuit (Fin n) mG := fun idx ↦
    let p := finProdFinEquiv.symm idx
    (ihQ n p.1.val (eQ.symm p.2)
      (le_trans (Nat.le_of_lt_succ p.1.isLt) hr)).choose.toModulus hmQmG
  have hsubQ : ∀ (j : Fin (r + 1)) (q : Q),
      (subQ (finProdFinEquiv (j, eQ q))).depth ≤ dQ ∧
        (subQ (finProdFinEquiv (j, eQ q))).size ≤ CQ * (n + 1) ^ PQ ∧
        (subQ (finProdFinEquiv (j, eQ q))).Computes (blockPrefixEq (π ∘ dec) j.val q n) := by
    intro j q; dsimp only [subQ]; rw [Equiv.symm_apply_apply]; dsimp only
    rw [Equiv.symm_apply_apply]
    have hs := (ihQ n j.val q (le_trans (Nat.le_of_lt_succ j.isLt) hr)).choose_spec
    exact ⟨(ModCircuit.depth_toModulus hmQmG _).le.trans hs.1,
      (ModCircuit.size_toModulus hmQmG _).le.trans hs.2.1,
      ModCircuit.computes_toModulus hmQmG hs.2.2⟩
  let C₀ := ModCircuit.bank ((r + 1) * nQ) subQ
  let wPQ : Fin (r + 1) → Q → Wire (Fin n) C₀.size := fun j q ↦
    ModCircuit.bankWire ((r + 1) * nQ) subQ (finProdFinEquiv (j, eQ q))
  let C₁ := C₀.appendLayer n (fun x ↦ .compl (.input x)) (.const false)
  let wPQ₁ : Fin (r + 1) → Q → Wire (Fin n) C₁.size := fun j q ↦
    (wPQ j q).castLE (by rw [ModCircuit.size_appendLayer]; exact Nat.le_add_right _ _)
  let lit : Fin n → Bool → Wire (Fin n) C₁.size := fun x bit ↦
    if bit then .input x else .gate ⟨C₀.size + x.val, by rw [ModCircuit.size_appendLayer]; omega⟩
  let NTri := r * (nQ * (nQ * nU))
  let eTri : Fin r × Q × Q × (Fin b → Bool) ≃ Fin NTri := Fintype.equivFinOfCardEq
    (by simp only [Fintype.card_prod, Fintype.card_fin, NTri, nQ, nU])
  let C₂ := C₁.appendLayer NTri (fun idx ↦
    let (j, q₁, q₂, u) := eTri.symm idx
    let lits : Finset (Wire (Fin n) C₁.size) := Finset.univ.image fun k : Fin b ↦
      lit ⟨j.val * b + k.val, by nlinarith [j.isLt, k.isLt, hr, Nat.div_mul_le_self n b]⟩ (u k)
    .inf (insert (wPQ₁ j.castSucc q₁) (insert (wPQ₁ j.succ q₂) lits))) (.const false)
  let NA := r * nA
  let eAIdx : Fin r × ↥A ≃ Fin NA := Fintype.equivFinOfCardEq
    (by simp only [Fintype.card_prod, Fintype.card_fin, NA, nA])
  let C₃ := C₂.appendLayer NA (fun idx ↦
    let (j, a) := eAIdx.symm idx
    let valid : Finset (Q × Q × (Fin b → Bool)) :=
      Finset.univ.filter fun t ↦ s t.1 * dec t.2.2 * (s t.2.1)⁻¹ = (a : G)
    .sup (valid.image fun t ↦ .gate ⟨C₁.size + (eTri (j, t.1, t.2.1, t.2.2)).val, by
      have := (eTri (j, t.1, t.2.1, t.2.2)).isLt
      dsimp only [C₂]; rw [ModCircuit.size_appendLayer (C := C₁)]; omega⟩)) (.const false)
  let wiresA : Fin NA → Wire (Fin n) C₃.size := fun idx ↦ .gate ⟨C₂.size + idx.val,
    by have := idx.isLt; dsimp only [C₃]; rw [ModCircuit.size_appendLayer (C := C₂)]; omega⟩
  have hkC₃ : C₁.size ≤ C₃.size := by
    dsimp only [C₃, C₂]
    rw [ModCircuit.size_appendLayer (C := C₂), ModCircuit.size_appendLayer (C := C₁)]; omega
  let extra : Wire (Fin n) C₃.size := (wPQ₁ (Fin.last r) (π g)).castLE hkC₃
  let targetG : G := g * (s (π g))⁻¹
  have htarget_mem : targetG ∈ A := by
    rw [← QuotientGroup.ker_mk' A, MonoidHom.mem_ker]
    change π (g * (s (π g))⁻¹) = 1; rw [map_mul, map_inv, hπs, mul_inv_cancel]
  let targetA : ↥A := ⟨targetG, htarget_mem⟩
  let wt : Fin R → Fin NA → ℕ := fun t idx ↦ (eA (eAIdx.symm idx).2 (eι.symm t)).toAdd.val
  let targetVec : Fin R → ℕ := fun t ↦ (eA targetA (eι.symm t)).toAdd.val
  let C₄ := C₃.appendConjModEq extra R dVec hdVec hdvdVec NA wt wiresA targetVec
  refine ⟨C₄, ?_, ?_, ?_⟩
  · have hlit_d : ∀ x bit, C₁.wireDepth le_rfl (lit x bit) ≤ 1 := fun x bit ↦ by
      cases bit
      · simp only [lit, Bool.false_eq_true, ↓reduceIte, ModCircuit.wireDepth_def,
          Wire.depthVal_gate]
        dsimp only [C₁]; rw [ModCircuit.gateDepth_appendLayer_add, ModGate.depthVal_compl,
          Wire.depthVal_input]
      · simp [lit, ModCircuit.wireDepth_def, Wire.depthVal_input]
    have hwPQ₁_d : ∀ j q, C₁.wireDepth le_rfl (wPQ₁ j q) ≤ dQ := fun j q ↦ by
      dsimp only [wPQ₁]
      rw [ModCircuit.wireDepth_appendLayer_castLE, ModCircuit.wireDepth_bankWire]
      exact (hsubQ j q).1
    have hC₂_d : ∀ idx : Fin NTri, C₂.gateDepth ⟨C₁.size + idx.val,
        by dsimp only [C₂]; rw [ModCircuit.size_appendLayer (C := C₁)]; omega⟩ ≤
        max dQ 1 + 1 := fun idx ↦ by
      rw [ModCircuit.gateDepth_appendLayer_add, ModGate.depthVal_inf]
      refine Nat.add_le_add_right (Finset.sup_le fun w hw ↦ ?_) 1
      rw [← ModCircuit.wireDepth_def (hk := le_rfl)]
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hw
      rcases hw with rfl | rfl | ⟨k, rfl⟩
      · exact le_trans (hwPQ₁_d _ _) (by omega)
      · exact le_trans (hwPQ₁_d _ _) (by omega)
      · exact le_trans (hlit_d _ _) (by omega)
    have hC₃_d : ∀ idx : Fin NA, C₃.gateDepth ⟨C₂.size + idx.val,
        by dsimp only [C₃]; rw [ModCircuit.size_appendLayer (C := C₂)]; omega⟩ ≤
        max dQ 1 + 2 := fun idx ↦ by
      rw [ModCircuit.gateDepth_appendLayer_add, ModGate.depthVal_sup]
      refine Nat.add_le_add_right (Finset.sup_le fun w hw ↦ ?_) 1
      rcases Finset.mem_image.mp hw with ⟨t, _, rfl⟩; rw [Wire.depthVal_gate]; exact hC₂_d _
    have hex_d : C₃.wireDepth le_rfl extra ≤ dQ := by
      dsimp only [extra]; rw [ModCircuit.wireDepth_castLE]
      suffices C₃.wireDepth hkC₃ (wPQ₁ (Fin.last r) (π g)) =
          C₁.wireDepth le_rfl (wPQ₁ (Fin.last r) (π g)) from this ▸ hwPQ₁_d _ _
      rw [ModCircuit.wireDepth_def, ModCircuit.wireDepth_def]; congr 1; ext t
      exact (ModCircuit.gateDepth_appendLayer_lt C₂ NA _ _ ⟨t.val, by
        dsimp only [C₂]; rw [ModCircuit.size_appendLayer (C := C₁)]; omega⟩).trans
        (ModCircuit.gateDepth_appendLayer_lt C₁ NTri _ _ t)
    have hw_d : (Finset.univ.sup fun idx : Fin NA ↦ C₃.wireDepth le_rfl (wiresA idx)) ≤
        max dQ 1 + 2 := Finset.sup_le fun idx _ ↦ by
      rw [ModCircuit.wireDepth_def, Wire.depthVal_gate]; exact hC₃_d idx
    calc C₄.depth ≤ max (C₃.wireDepth le_rfl extra)
          (Finset.univ.sup fun idx ↦ C₃.wireDepth le_rfl (wiresA idx)) + 3 :=
          ModCircuit.depth_appendConjModEq_le C₃ extra R dVec hdVec hdvdVec NA wt wiresA targetVec
      _ ≤ dQ + 6 := by
          have : max (C₃.wireDepth le_rfl extra)
              (Finset.univ.sup fun idx ↦ C₃.wireDepth le_rfl (wiresA idx)) ≤ max dQ 1 + 2 :=
            max_le (le_trans hex_d (by omega)) hw_d
          omega
  · set P := (n + 1) ^ (PQ + 1)
    have h1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
    have hn : n ≤ P := le_trans (Nat.le_succ n) (Nat.le_self_pow (Nat.succ_ne_zero _) _)
    have hrP : r ≤ P := le_trans (le_trans hr (Nat.div_le_self n b)) hn
    have hr1 : r + 1 ≤ n + 1 := by have := Nat.div_le_self n b; omega
    have hC₀ : C₀.size ≤ nQ * CQ * P := by
      dsimp only [C₀]; rw [ModCircuit.size_bank]
      calc (∑ idx : Fin ((r + 1) * nQ), (subQ idx).size)
          ≤ ∑ _ : Fin ((r + 1) * nQ), CQ * (n + 1) ^ PQ := Finset.sum_le_sum fun idx _ ↦ by
            have h := hsubQ (finProdFinEquiv.symm idx).1 (eQ.symm (finProdFinEquiv.symm idx).2)
            rw [eQ.apply_symm_apply, Equiv.apply_symm_apply] at h; exact h.2.1
        _ ≤ ((n + 1) * nQ) * (CQ * (n + 1) ^ PQ) := by
            simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr1)
        _ = nQ * CQ * P := by dsimp only [P]; rw [pow_succ']; ring
    have hC₄ : C₄.size = C₀.size + n + NTri + NA + R * ((NA + 1) * D) + R + 1 := by
      dsimp only [C₄, C₃, C₂, C₁]
      simp only [ModCircuit.size_appendConjModEq, ModCircuit.size_appendLayer]; rfl
    have hR : R ≤ R * P := Nat.le_mul_of_pos_right R h1
    calc C₄.size = C₀.size + n + r * (nQ * (nQ * nU)) + r * nA +
          R * ((r * nA + 1) * D) + R + 1 := hC₄
      _ ≤ nQ * CQ * P + P + P * (nQ * (nQ * nU)) + P * nA +
          R * ((P * nA + P) * D) + R * P + P := by gcongr
      _ = CG * P := by dsimp only [CG]; ring
  · rw [ModCircuit.computes_iff]; intro v
    rw [Bool.eq_iff_iff, blockPrefixEq_eq_true_iff, ModCircuit.eval_appendConjModEq]
    have hlit_v : ∀ (x : Fin n) (bit : Bool),
        C₁.wireVal v le_rfl (lit x bit) = decide (v x = bit) := fun x bit ↦ by
      cases bit
      · simp only [lit, Bool.false_eq_true, ↓reduceIte, ModCircuit.wireVal_gate]
        rw [ModCircuit.gateVal_appendLayer_add]; simp [ModGate.evalVal_compl, Wire.evalVal_input]
      · simp [lit]
    have hwPQ₁_v : ∀ (j : Fin (r + 1)) (q : Q),
        C₁.wireVal v le_rfl (wPQ₁ j q) = true ↔ blockPrefixProd (π ∘ dec) j.val n v = q := by
      intro j q; dsimp only [wPQ₁, C₀, wPQ]
      rw [ModCircuit.wireVal_appendLayer_castLE, ModCircuit.wireVal_bankWire,
        ModCircuit.computes_iff.mp (hsubQ j q).2.2 v, blockPrefixEq_eq_true_iff]
    have hC₂_v : ∀ (j : Fin r) (q₁ q₂ : Q) (u : Fin b → Bool),
        C₂.gateVal v ⟨C₁.size + (eTri (j, q₁, q₂, u)).val,
          by dsimp only [C₂]; rw [ModCircuit.size_appendLayer (C := C₁)]; omega⟩ = true ↔
          blockPrefixProd (π ∘ dec) j.val n v = q₁ ∧
            blockPrefixProd (π ∘ dec) (j.val + 1) n v = q₂ ∧
            (fun k : Fin b ↦ v ⟨j.val * b + k.val, by
              nlinarith [j.isLt, k.isLt, hr, Nat.div_mul_le_self n b]⟩) = u := by
      intro j q₁ q₂ u; dsimp only [C₂]
      rw [ModCircuit.gateVal_appendLayer_add, Equiv.symm_apply_apply]; dsimp only
      rw [ModGate.evalVal_inf, bool_finset_inf_eq_true_iff]; constructor
      · intro hall
        have h1 := hall (wPQ₁ j.castSucc q₁) (Finset.mem_insert_self _ _)
        have h2 := hall (wPQ₁ j.succ q₂) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        rw [← ModCircuit.wireVal_def (hk := le_rfl)] at h1 h2
        refine ⟨(hwPQ₁_v _ _).mp h1, (hwPQ₁_v _ _).mp h2, funext fun k ↦ ?_⟩
        have hk := hall (lit ⟨j.val * b + k.val, _⟩ (u k)) (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)))
        rw [← ModCircuit.wireVal_def (hk := le_rfl), hlit_v, decide_eq_true_eq] at hk; exact hk
      · rintro ⟨h1, h2, h3⟩ w hw; rw [← ModCircuit.wireVal_def (hk := le_rfl)]
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hw
        rcases hw with rfl | rfl | ⟨k, rfl⟩
        · exact (hwPQ₁_v _ _).mpr h1
        · exact (hwPQ₁_v _ _).mpr h2
        · rw [hlit_v, decide_eq_true_eq]; exact congrFun h3 k
    let aBlock : Fin r → ↥A := fun j ↦
      let pj := blockPrefixProd (π ∘ dec) j.val n v
      let pj1 := blockPrefixProd (π ∘ dec) (j.val + 1) n v
      let xj := dec fun k : Fin b ↦ v ⟨j.val * b + k.val, by
        nlinarith [j.isLt, k.isLt, hr, Nat.div_mul_le_self n b]⟩
      ⟨s pj * xj * (s pj1)⁻¹, by
        rw [← QuotientGroup.ker_mk' A, MonoidHom.mem_ker]
        have hpj1 : pj1 = pj * π xj := by
          dsimp only [pj1, pj, xj]; rw [blockPrefixProd_succ (π ∘ dec) (by omega) v]; rfl
        change π (s pj * xj * (s pj1)⁻¹) = 1; rw [ha_mem, ← hpj1, mul_inv_cancel]⟩
    have hC₃_v : ∀ (j : Fin r) (a : ↥A),
        C₃.wireVal v le_rfl (wiresA (eAIdx (j, a))) = true ↔ aBlock j = a := by
      intro j a; dsimp only [wiresA, C₃]
      rw [ModCircuit.wireVal_gate, ModCircuit.gateVal_appendLayer_add, Equiv.symm_apply_apply]
      dsimp only; rw [ModGate.evalVal_sup, bool_finset_sup_eq_true_iff]; constructor
      · rintro ⟨w, hw, hwval⟩; rcases Finset.mem_image.mp hw with ⟨t, ht, rfl⟩
        rw [Finset.mem_filter] at ht; rw [Wire.evalVal_gate] at hwval
        rcases (hC₂_v j t.1 t.2.1 t.2.2).mp hwval with ⟨h1, h2, h3⟩
        apply Subtype.ext; dsimp only [aBlock]; rw [h1, h2, h3]; exact ht.2
      · intro hja; subst hja
        let t0 : Q × Q × (Fin b → Bool) :=
          (blockPrefixProd (π ∘ dec) j.val n v, blockPrefixProd (π ∘ dec) (j.val + 1) n v,
            fun k : Fin b ↦ v ⟨j.val * b + k.val, by
              nlinarith [j.isLt, k.isLt, hr, Nat.div_mul_le_self n b]⟩)
        refine ⟨.gate ⟨C₁.size + (eTri (j, t0.1, t0.2.1, t0.2.2)).val,
            by dsimp only [C₂]; rw [ModCircuit.size_appendLayer (C := C₁)]; omega⟩,
          Finset.mem_image.mpr ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩, ?_⟩
        rw [Wire.evalVal_gate]; exact (hC₂_v j t0.1 t0.2.1 t0.2.2).mpr ⟨rfl, rfl, rfl⟩
    have hex_v : C₃.wireVal v le_rfl extra = true ↔ blockPrefixProd (π ∘ dec) r n v = π g := by
      dsimp only [extra]; rw [ModCircuit.wireVal_castLE]
      suffices C₃.wireVal v hkC₃ (wPQ₁ (Fin.last r) (π g)) =
          C₁.wireVal v le_rfl (wPQ₁ (Fin.last r) (π g)) from this ▸ hwPQ₁_v (Fin.last r) (π g)
      rw [ModCircuit.wireVal_def, ModCircuit.wireVal_def]; congr 1; ext t
      exact (ModCircuit.gateVal_appendLayer_lt C₂ NA _ _ v ⟨t.val, by
        dsimp only [C₂]; rw [ModCircuit.size_appendLayer (C := C₁)]; omega⟩).trans
        (ModCircuit.gateVal_appendLayer_lt C₁ NTri _ _ v t)
    have hmod_iff : (∀ t : Fin R, (∑ idx : Fin NA,
          if C₃.wireVal v le_rfl (wiresA idx) = true then wt t idx else 0) % dVec t =
          targetVec t % dVec t) ↔ ((List.finRange r).map aBlock).prod = targetA := by
      have hsum : ∀ t : Fin R, (∑ idx : Fin NA,
          if C₃.wireVal v le_rfl (wiresA idx) = true then wt t idx else 0) =
          ∑ j : Fin r, (eA (aBlock j) (eι.symm t)).toAdd.val := fun t ↦ by
        rw [← Equiv.sum_comp eAIdx, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [wt, Equiv.symm_apply_apply, hC₃_v j]; simp
      have hzmod : (∀ t : Fin R,
          (∑ j : Fin r, (eA (aBlock j) (eι.symm t)).toAdd.val) % dVec t = targetVec t % dVec t) ↔
          ∀ i : ι, (∑ j : Fin r, (eA (aBlock j) i).toAdd) = (eA targetA i).toAdd :=
        ⟨fun h i ↦ by
          have ht := h (eι i); dsimp only [dVec, targetVec] at ht
          rw [Equiv.symm_apply_apply] at ht
          have _ : NeZero (ord i) := ⟨by have := hord i; omega⟩
          rw [← ZMod.natCast_eq_natCast_iff'] at ht; push_cast at ht
          simpa only [ZMod.natCast_zmod_val] using ht,
         fun h t ↦ by
          have _ : NeZero (dVec t) := ⟨by have := hdVec t; omega⟩
          dsimp only [dVec, targetVec]; rw [← ZMod.natCast_eq_natCast_iff']; push_cast
          simpa only [ZMod.natCast_zmod_val] using h (eι.symm t)⟩
      simp_rw [hsum, hzmod]
      let ev (i : ι) : ↥A →* Multiplicative (ZMod (ord i)) :=
        (Pi.evalMonoidHom (fun j ↦ Multiplicative (ZMod (ord j))) i).comp eA.toMonoidHom
      refine ⟨fun h ↦ eA.injective (Additive.toMul.injective ?_), fun h i ↦ ?_⟩
      · ext i; change (eA ((List.finRange r).map aBlock).prod i).toAdd = (eA targetA i).toAdd
        have hev : (eA ((List.finRange r).map aBlock).prod i).toAdd =
            ∑ j : Fin r, (eA (aBlock j) i).toAdd := by
          change (ev i ((List.finRange r).map aBlock).prod).toAdd = _
          rw [(ev i).map_list_prod, toAdd_list_prod, List.map_map, List.map_map,
            sum_fin_eq_list_finRange]; rfl
        rw [hev]; exact h i
      · have ha := congrArg (Multiplicative.toAdd ∘ ev i) h
        dsimp only [Function.comp_def] at ha
        rw [(ev i).map_list_prod, toAdd_list_prod, List.map_map, List.map_map] at ha
        rw [sum_fin_eq_list_finRange]; exact ha
    have htel : (((List.finRange r).map aBlock).prod : G) =
        blockPrefixProd dec r n v * (s (blockPrefixProd (π ∘ dec) r n v))⁻¹ := by
      change A.subtype ((List.finRange r).map aBlock).prod = _
      rw [A.subtype.map_list_prod, List.map_map, show (List.finRange r).map (A.subtype ∘ aBlock) =
          (List.finRange r).map fun j : Fin r ↦ s (blockPrefixProd (π ∘ dec) j.val n v) *
          (if hj : j.val < n / b then blockVal dec v j.val hj else 1) *
          (s (blockPrefixProd (π ∘ dec) (j.val + 1) n v))⁻¹ from
        List.map_congr_left fun j _ ↦ by
          have hj : j.val < n / b := Nat.lt_of_lt_of_le j.isLt hr; simp [aBlock, blockVal, hj]]
      exact schreier_telescoping_prod π s hs1 dec n v r hr
    rw [hex_v, hmod_iff]; constructor
    · rintro ⟨hpr, hprod⟩; have hcoe := congrArg Subtype.val hprod; rw [htel, hpr] at hcoe
      exact mul_right_cancel hcoe
    · intro hdec; have hpr : blockPrefixProd (π ∘ dec) r n v = π g := by
        rw [← blockPrefixProd_map π dec r n v, hdec]
      refine ⟨hpr, Subtype.ext ?_⟩; rw [htel, hpr, hdec]

private lemma solvable_prefixProdEq_of_derivedSeries :
    ∀ (k : ℕ) {G : Type*} [Group G] [Finite G],
      Subgroup.derivedSeries G k = ⊥ →
      ∀ {b : ℕ} (dec : (Fin b → Bool) → G) (_hb : 1 ≤ b),
        ∃ m d C P : ℕ, 2 ≤ m ∧ ∀ (n r : ℕ) (g : G), r ≤ n / b →
          ∃ c : ModCircuit (Fin n) m,
            c.depth ≤ d ∧ c.size ≤ C * (n + 1) ^ P ∧ c.Computes (blockPrefixEq dec r g n)
  | 0, G, _, _, h0, b, dec, _ => by
    have _ : Subsingleton G := ⟨fun x y ↦ by
      have hx : x ∈ (⊥ : Subgroup G) := h0 ▸ Subgroup.mem_top x
      have hy : y ∈ (⊥ : Subgroup G) := h0 ▸ Subgroup.mem_top y
      rw [Subgroup.mem_bot] at hx hy; exact hx.trans hy.symm⟩
    refine ⟨2, 0, 1, 0, by omega, fun n r g _ ↦ ⟨ModCircuit.const 2 true, by simp, by simp, ?_⟩⟩
    rw [ModCircuit.computes_iff]; intro v
    rw [ModCircuit.eval_const, eq_comm, blockPrefixEq_eq_true_iff]; exact Subsingleton.elim _ _
  | k + 1, G, _, _, hk1, b, dec, hb => by
    let A : Subgroup G := Subgroup.derivedSeries G k
    have _ : A.Normal := Subgroup.derivedSeries_normal (G := G) k
    have hQder : Subgroup.derivedSeries (G ⧸ A) k = ⊥ := by
      rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective A) k]
      change A.map (QuotientGroup.mk' A) = ⊥
      rw [Subgroup.map_eq_bot_iff]; exact (QuotientGroup.ker_mk' A).ge
    obtain ⟨mQ, dQ, CQ, PQ, hmQ, ihQ⟩ :=
      solvable_prefixProdEq_of_derivedSeries k hQder ((QuotientGroup.mk' A) ∘ dec) hb
    have hcommA : ⁅A, A⁆ = ⊥ := by rw [← Subgroup.derivedSeries_succ]; exact hk1
    exact solvable_prefixProdEq_step A hcommA dec mQ dQ CQ PQ hmQ ihQ

/-- **Solvable Group Prefix Equality Is in $\mathsf{ACC}^0$**: for any finite solvable group $G$,
$b \ge 1$, and block decoder `dec : (Fin b → Bool) → G`, every prefix-equality predicate
`blockPrefixEq dec r g n` ($r \le \lfloor n / b \rfloor$) is computable by a `ModCircuit` of
uniform modulus $m \ge 2$, uniform constant depth $d$, and polynomial size $C (n + 1)^P$. -/
theorem solvable_prefixProdEq_inACC0 {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {b : ℕ} (dec : (Fin b → Bool) → G) (hb : 1 ≤ b) :
    ∃ m d C P : ℕ, 2 ≤ m ∧ ∀ (n r : ℕ) (g : G), r ≤ n / b →
      ∃ c : ModCircuit (Fin n) m,
        c.depth ≤ d ∧ c.size ≤ C * (n + 1) ^ P ∧ c.Computes (blockPrefixEq dec r g n) := by
  obtain ⟨k, hk⟩ := ‹Group.IsSolvable G›.solvable
  exact solvable_prefixProdEq_of_derivedSeries k hk dec hb

/-- **Solvable Group Word Problem Is in $\mathsf{ACC}^0$**: for any finite solvable group $G$,
$b \ge 1$, and block decoder `dec : (Fin b → Bool) → G`, `groupWordProblem dec hb` lies in
non-uniform $\mathsf{ACC}^0$. -/
theorem solvable_groupWordProblem_inACC0 {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {b : ℕ} (dec : (Fin b → Bool) → G) (hb : 1 ≤ b) :
    InACC0 (groupWordProblem dec hb) := by
  rw [inACC0_iff]
  obtain ⟨m, d, C, P, hm, hc⟩ := solvable_prefixProdEq_inACC0 dec hb
  refine ⟨m, d, C, P, hm, fun n ↦ ?_⟩
  obtain ⟨c, hd, hs, hcomp⟩ := hc n (n / b) 1 le_rfl
  refine ⟨c, hd, hs, ?_⟩
  rw [ModCircuit.computes_iff] at hcomp ⊢; intro v
  rw [Bool.eq_iff_iff, groupWordProblem_eq_true_iff, hcomp v, blockPrefixEq_eq_true_iff,
    blockPrefixProd_div]

/-- **Abelian Group Word Problem Is in $\mathsf{ACC}^0$**: specialization of
`solvable_groupWordProblem_inACC0` to any finite commutative group. -/
theorem abelian_groupWordProblem_inACC0 {G : Type*} [CommGroup G] [Finite G]
    {b : ℕ} (dec : (Fin b → Bool) → G) (hb : 1 ≤ b) :
    InACC0 (groupWordProblem dec hb) :=
  solvable_groupWordProblem_inACC0 dec hb

/-- **Cyclic Modular Word Problem Is in $\mathsf{ACC}^0$**: specialization to
`Multiplicative (ZMod q)` for any `q ≥ 1`. -/
theorem zmod_wordProblem_inACC0 {q : ℕ} [NeZero q]
    {b : ℕ} (dec : (Fin b → Bool) → Multiplicative (ZMod q)) (hb : 1 ≤ b) :
    InACC0 (groupWordProblem dec hb) :=
  abelian_groupWordProblem_inACC0 dec hb

/-! ### Concrete Separations -/

/-- One-bit decoder into $\mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z})$ encoding Boolean
parity. -/
def zmod2Decoder (u : Fin 1 → Bool) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (if u 0 then 1 else 0)

/-- Definitional unfolding of `zmod2Decoder`. -/
lemma zmod2Decoder_def (u : Fin 1 → Bool) :
    zmod2Decoder u = Multiplicative.ofAdd (if u 0 then 1 else 0) := by
  unfold zmod2Decoder; rfl

private lemma groupWordProblem_zmod2Decoder_eq_not_parity (n : ℕ) (v : Fin n → Bool) :
    groupWordProblem zmod2Decoder (le_refl 1) n v = !(BooleanFunction.parity v) := by
  rw [Bool.eq_iff_iff, groupWordProblem_eq_true_iff, Bool.not_eq_true',
    BooleanFunction.parity_def, decide_eq_false_iff_not]
  have hprod : blockWordProd zmod2Decoder n v =
      Multiplicative.ofAdd (∑ j : Fin n, if v j then (1 : ZMod 2) else 0) := by
    rw [blockWordProd_def, ofAdd_sum, prod_fin_eq_list_finRange]
    congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp [zmod2Decoder_def]
  rw [hprod, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, Finset.sum_boole,
    BooleanFunction.boolSupport_def, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  rcases Nat.mod_two_eq_zero_or_one
      (Finset.univ.filter fun j : Fin n ↦ v j = true).card with h | h <;> simp [h]

private def unboundedCompl {α : Type*} (C : UnboundedCircuit α) : UnboundedCircuit α where
  size := C.size + 1
  gates k := if hk : k.val < C.size then C.gates ⟨k.val, hk⟩
    else .compl (C.output.castLE (Nat.not_lt.mp hk))
  output := .gate ⟨C.size, by omega⟩

private lemma size_unboundedCompl {α : Type*} (C : UnboundedCircuit α) :
    (unboundedCompl C).size = C.size + 1 := by unfold unboundedCompl; rfl

private lemma gateVal_unboundedCompl_lt {α : Type*} (C : UnboundedCircuit α) (v : α → Bool) :
    ∀ k (hk : k < C.size),
      (unboundedCompl C).gateVal v ⟨k, by rw [size_unboundedCompl]; omega⟩ = C.gateVal v ⟨k, hk⟩
  | k, hk => by
    have hg : (unboundedCompl C).gates ⟨k, by rw [size_unboundedCompl]; omega⟩ =
        C.gates ⟨k, hk⟩ := by unfold unboundedCompl; simp [hk]
    rw [UnboundedCircuit.gateVal_eq, UnboundedCircuit.gateVal_eq, hg]
    congr 1; ext t; exact gateVal_unboundedCompl_lt C v t.val (Nat.lt_trans t.isLt hk)

private lemma gateDepth_unboundedCompl_lt {α : Type*} (C : UnboundedCircuit α) :
    ∀ k (hk : k < C.size),
      (unboundedCompl C).gateDepth ⟨k, by rw [size_unboundedCompl]; omega⟩ = C.gateDepth ⟨k, hk⟩
  | k, hk => by
    have hg : (unboundedCompl C).gates ⟨k, by rw [size_unboundedCompl]; omega⟩ =
        C.gates ⟨k, hk⟩ := by unfold unboundedCompl; simp [hk]
    rw [UnboundedCircuit.gateDepth_eq, UnboundedCircuit.gateDepth_eq, hg]
    congr 1; ext t; exact gateDepth_unboundedCompl_lt C t.val (Nat.lt_trans t.isLt hk)

private lemma output_unboundedCompl {α : Type*} (C : UnboundedCircuit α) :
    (unboundedCompl C).output = .gate ⟨C.size, by rw [size_unboundedCompl]; omega⟩ := by
  unfold unboundedCompl; rfl

private lemma gates_unboundedCompl_last {α : Type*} (C : UnboundedCircuit α) :
    (unboundedCompl C).gates ⟨C.size, by rw [size_unboundedCompl]; omega⟩ =
      UnboundedGate.compl C.output := by unfold unboundedCompl; simp [Wire.castLE_rfl]

private lemma eval_unboundedCompl {α : Type*} (C : UnboundedCircuit α) (v : α → Bool) :
    (unboundedCompl C).eval v = !(C.eval v) := by
  rw [UnboundedCircuit.eval_def, UnboundedCircuit.wireVal_def, output_unboundedCompl,
    Wire.evalVal_gate, UnboundedCircuit.gateVal_eq, gates_unboundedCompl_last,
    UnboundedGate.evalVal_compl, UnboundedCircuit.eval_def, UnboundedCircuit.wireVal_def,
    Bool.compl_eq_bnot]
  congr 2; ext j; exact gateVal_unboundedCompl_lt C v j.val j.isLt

private lemma depth_unboundedCompl {α : Type*} (C : UnboundedCircuit α) :
    (unboundedCompl C).depth = C.depth + 1 := by
  rw [UnboundedCircuit.depth_def, UnboundedCircuit.wireDepth_def, output_unboundedCompl,
    Wire.depthVal_gate, UnboundedCircuit.gateDepth_eq, gates_unboundedCompl_last,
    UnboundedGate.depthVal_compl, UnboundedCircuit.depth_def, UnboundedCircuit.wireDepth_def]
  congr 2; ext j; exact gateDepth_unboundedCompl_lt C j.val j.isLt

/-- **Abelian Word Problem Separation ($\mathsf{ACC}^0 \setminus \mathsf{AC}^0$)**:
`groupWordProblem zmod2Decoder (le_refl 1)` belongs to $\mathsf{ACC}^0$ yet lies outside
$\mathsf{AC}^0$. -/
theorem zmod2_wordProblem_inACC0_and_not_inAC0 :
    InACC0 (groupWordProblem zmod2Decoder (le_refl 1)) ∧
      ¬ InAC0 (groupWordProblem zmod2Decoder (le_refl 1)) := by
  refine ⟨zmod_wordProblem_inACC0 zmod2Decoder (le_refl 1), fun hAC0 ↦ ?_⟩
  apply parity_not_in_ac0; rw [inAC0_iff] at hAC0 ⊢
  obtain ⟨d, C₀, k, hc⟩ := hAC0; refine ⟨d + 1, C₀ + 1, k, fun n ↦ ?_⟩
  obtain ⟨U, _, _, hcomp⟩ := hc n
  refine ⟨unboundedCompl U, by rw [depth_unboundedCompl]; omega, ?_, ?_⟩
  · rw [size_unboundedCompl]; have : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega); nlinarith
  · rw [UnboundedCircuit.computes_iff]; intro v
    rw [eval_unboundedCompl, UnboundedCircuit.computes_iff.mp hcomp v,
      groupWordProblem_zmod2Decoder_eq_not_parity, Bool.not_not]

/-- **Symmetric Group $S_3$ Word Problem Is in $\mathsf{ACC}^0$**: every block-encoded word
problem over `Equiv.Perm (Fin 3)` lies in $\mathsf{ACC}^0$. -/
theorem perm3_wordProblem_inACC0 {b : ℕ} (dec : (Fin b → Bool) → Equiv.Perm (Fin 3))
    (hb : 1 ≤ b) : InACC0 (groupWordProblem dec hb) := by
  have _ : Group.IsSolvable (Equiv.Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
  exact solvable_groupWordProblem_inACC0 dec hb

/-- Surjective 7-bit block decoder onto the 120-element symmetric group `Equiv.Perm (Fin 5)`. -/
noncomputable def perm5Decoder (u : Fin 7 → Bool) : Equiv.Perm (Fin 5) :=
  let i := (Fintype.equivFin (Fin 7 → Bool) u).val
  if hi : i < Fintype.card (Equiv.Perm (Fin 5)) then
    (Fintype.equivFin (Equiv.Perm (Fin 5))).symm ⟨i, hi⟩
  else 1

/-- `perm5Decoder` is surjective onto `Equiv.Perm (Fin 5)`. -/
lemma perm5Decoder_surjective : Function.Surjective perm5Decoder := by
  intro σ; let j := Fintype.equivFin (Equiv.Perm (Fin 5)) σ
  have hlt : j.val < Fintype.card (Fin 7 → Bool) := by
    have h1 : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
      rw [Fintype.card_perm, Fintype.card_fin]; decide
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; omega
  refine ⟨(Fintype.equivFin (Fin 7 → Bool)).symm ⟨j.val, hlt⟩, ?_⟩
  unfold perm5Decoder; simp [j, j.isLt]

/-- **Symmetric Group $S_5$ Word Problem Is Not in $\mathsf{AC}^0$**: the word problem over
`Equiv.Perm (Fin 5)` with `perm5Decoder` lies outside $\mathsf{AC}^0$. -/
theorem perm5_wordProblem_not_inAC0 :
    ¬ InAC0 (groupWordProblem perm5Decoder (by decide : 1 ≤ 7)) := by
  have hrg := perm5Decoder_surjective.range_eq
  exact not_inAC0_groupWordProblem Equiv.Perm.not_isSolvable_fin_5 perm5Decoder (by decide)
    (hrg ▸ Set.mem_univ 1) (hrg ▸ Subgroup.closure_univ)

/-- **Solvable vs. Nonsolvable Circuit Dichotomy Witness**: `Equiv.Perm (Fin 3)` has every word
problem in $\mathsf{ACC}^0$, while `Equiv.Perm (Fin 5)` has a generating word problem outside
$\mathsf{AC}^0$. -/
theorem exists_solvable_and_nonsolvable_wordProblem_acc0_vs_ac0 :
    (∀ {b : ℕ} (dec : (Fin b → Bool) → Equiv.Perm (Fin 3)) (hb : 1 ≤ b),
      InACC0 (groupWordProblem dec hb)) ∧
    ¬ InAC0 (groupWordProblem perm5Decoder (by decide : 1 ≤ 7)) :=
  ⟨fun dec hb ↦ perm3_wordProblem_inACC0 dec hb, perm5_wordProblem_not_inAC0⟩

end SolvableWordProblem

end BooleanCircuit
