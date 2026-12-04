module

public import PaperLib.Dynamics.Topological.Embedding

/-!
# Gliders with Reflecting Walls Cellular Automaton

This module formalizes the one-dimensional one-sided *gliders with reflecting walls* cellular
automaton on $\mathbb{N} \to \{W, L, R, \varnothing\}$ together with its single-gap phase
parametrization and exact least-period theorems.

## Main declarations

* `Dynamics.GliderSymbol`: the 4-element alphabet $\{W, L, R, \varnothing\}$ with `DecidableEq`,
  `Repr`, `Fintype`, `TopologicalSpace` (discrete `⊥`), and `DiscreteTopology` instances.
* `Dynamics.GliderSymbol.IsParticle`: predicate characterizing particles $L$ and $R$, with
  `GliderSymbol.isParticle_def`, `GliderSymbol.isParticle_iff`, decidability, and positive/negative
  witnesses.
* `Dynamics.Gliders.HasSingleParticleGaps`: the single-particle-per-gap space condition ($x_0 = W$,
  infinitely many walls, and a unique particle strictly between any two consecutive walls), with
  `Gliders.hasSingleParticleGaps_def`, `Gliders.hasSingleParticleGaps_iff`, and positive/negative
  witnesses.
* `Dynamics.gliderLocalRule`: the radius-1 local rule encoding stationary walls, glider propagation
  into empty spaces, and wall reflections, with `gliderLocalRule_def`, `gliderLocalRule_W`, and
  explicit case evaluation lemmas.
* `Dynamics.gliderCA`: the one-sided cellular automaton induced by `gliderLocalRule` with a virtual
  left boundary wall at $-1$, together with `gliderCA_def`, `gliderCA_zero`, `gliderCA_succ`,
  `continuous_gliderCA`, and `gliderCA_wall`.
* `Dynamics.gapStateNat`, `Dynamics.gapState`: natural-number and cyclic `ZMod (2 * g)` phase
  parametrizations of the $2g$ single-particle configurations inside a gap of width $g$, with
  `gapStateNat_def`, `gapState_def`, `gapState_eq_gapStateNat`, `gapStateNat_ne_W`,
  `existsUnique_isParticle_gapState`, and `injective_gapState`.
* `Dynamics.gliderCA_gapState`, `Dynamics.gliderCA_iterate_gap`: one-step and $j$-step evolution
  of a single gap between stationary walls under `gliderCA`.
* `Dynamics.hasLeastPeriod_gliderCA_gap`, `Dynamics.hasLeastPeriod_gliderCA_sq_gap_of_odd`: exact
  least positive periods $2g$ under `gliderCA` (for $g > 0$) and $g$ under `gliderCA^[2]` (for odd
  $g$), together with explicit `[Nontrivial]` witnesses for $g = 1$ and $g = 3$.
-/

@[expose] public section

namespace Dynamics

/-! ### Alphabet and particle predicate -/

section Alphabet

/-- The four-symbol alphabet $\{W, L, R, \varnothing\}$ for the gliders with reflecting walls
cellular automaton: stationary wall `W`, left-moving particle `L`, right-moving particle `R`, and
empty space `empty`. -/
inductive GliderSymbol : Type
  | W
  | L
  | R
  | empty
  deriving DecidableEq, Repr

namespace GliderSymbol

/-- `GliderSymbol` is finite with four elements. -/
instance instFintype : Fintype GliderSymbol where
  elems := {.W, .L, .R, .empty}
  complete x := by cases x <;> decide

/-- `GliderSymbol` carries the discrete topology `⊥`. -/
instance instTopologicalSpace : TopologicalSpace GliderSymbol := ⊥

/-- `GliderSymbol` has `DiscreteTopology`. -/
instance instDiscreteTopology : DiscreteTopology GliderSymbol := ⟨rfl⟩

/-- `GliderSymbol` is nontrivial (for instance `W ≠ empty`). -/
instance instNontrivial : Nontrivial GliderSymbol := ⟨.W, .empty, by decide⟩

/-- The cardinality of `GliderSymbol` is `4`. -/
@[simp]
theorem card_eq_four : Fintype.card GliderSymbol = 4 := rfl

/-- A glider symbol is a particle if it is either `L` or `R`. -/
def IsParticle (a : GliderSymbol) : Prop :=
  a = .L ∨ a = .R

/-- Definitional expansion of `GliderSymbol.IsParticle`. -/
lemma isParticle_def (a : GliderSymbol) :
    IsParticle a = (a = .L ∨ a = .R) := rfl

/-- Characterization of `GliderSymbol.IsParticle`. -/
@[simp, grind =]
lemma isParticle_iff {a : GliderSymbol} :
    IsParticle a ↔ a = .L ∨ a = .R := Iff.rfl

/-- Decidability of `GliderSymbol.IsParticle`. -/
instance instDecidablePredIsParticle : DecidablePred IsParticle :=
  fun a ↦ inferInstanceAs (Decidable (a = .L ∨ a = .R))

/-- A particle symbol is never a wall `W`. -/
theorem IsParticle.ne_W {a : GliderSymbol} (ha : a.IsParticle) : a ≠ .W := by
  rcases ha with rfl | rfl <;> decide

/-- A particle symbol is never `empty`. -/
theorem IsParticle.ne_empty {a : GliderSymbol} (ha : a.IsParticle) : a ≠ .empty := by
  rcases ha with rfl | rfl <;> decide

/-- Positive witness that `GliderSymbol.IsParticle` is satisfiable (`L` and `R`). -/
theorem exists_isParticle : ∃ a : GliderSymbol, a.IsParticle :=
  ⟨.R, Or.inr rfl⟩

/-- Negative witness that `GliderSymbol.IsParticle` is not tautological (`W` and `empty`). -/
theorem exists_not_isParticle : ∃ a : GliderSymbol, ¬ a.IsParticle :=
  ⟨.W, by decide⟩

end GliderSymbol

end Alphabet

/-! ### Single-particle-per-gap configuration space -/

namespace Gliders

/-- A one-sided configuration `x : ℕ → GliderSymbol` satisfies `HasSingleParticleGaps` if
`x 0 = W`, `x i = W` for infinitely many `i : ℕ`, and between any two consecutive walls `a < b`
there is a unique coordinate `k` with `a < k < b` carrying a particle (`L` or `R`). -/
def HasSingleParticleGaps (x : ℕ → GliderSymbol) : Prop :=
  x 0 = .W ∧
    (∀ N : ℕ, ∃ n ≥ N, x n = .W) ∧
    ∀ a b : ℕ, a < b → x a = .W → x b = .W →
      (∀ k : ℕ, a < k → k < b → x k ≠ .W) →
      ∃! k : ℕ, a < k ∧ k < b ∧ (x k).IsParticle

/-- Definitional expansion of `Gliders.HasSingleParticleGaps`. -/
lemma hasSingleParticleGaps_def (x : ℕ → GliderSymbol) :
    HasSingleParticleGaps x =
      (x 0 = .W ∧
        (∀ N : ℕ, ∃ n ≥ N, x n = .W) ∧
        ∀ a b : ℕ, a < b → x a = .W → x b = .W →
          (∀ k : ℕ, a < k → k < b → x k ≠ .W) →
          ∃! k : ℕ, a < k ∧ k < b ∧ (x k).IsParticle) := rfl

/-- Characterization of `Gliders.HasSingleParticleGaps`. -/
@[simp, grind =]
lemma hasSingleParticleGaps_iff {x : ℕ → GliderSymbol} :
    HasSingleParticleGaps x ↔
      x 0 = .W ∧
        (∀ N : ℕ, ∃ n ≥ N, x n = .W) ∧
        ∀ a b : ℕ, a < b → x a = .W → x b = .W →
          (∀ k : ℕ, a < k → k < b → x k ≠ .W) →
          ∃! k : ℕ, a < k ∧ k < b ∧ (x k).IsParticle := Iff.rfl

/-- Positive witness for `Gliders.HasSingleParticleGaps`: the periodic 3-pattern
`W, R, empty, W, R, empty, ...` has walls at multiples of `3` and a unique `R` in every gap. -/
theorem exists_hasSingleParticleGaps :
    ∃ x : ℕ → GliderSymbol, HasSingleParticleGaps x := by
  let x : ℕ → GliderSymbol := fun i ↦
    if i % 3 = 0 then .W else if i % 3 = 1 then .R else .empty
  refine ⟨x, rfl, fun N ↦ ⟨3 * (N + 1), by omega, by simp [x]⟩,
    fun a b hab ha hb hnoW ↦ ?_⟩
  have ha0 : a % 3 = 0 := by
    by_contra hne
    have h := ha
    dsimp only [x] at h
    rw [ite_eq_right hne] at h
    split_ifs at h
  have hb0 : b % 3 = 0 := by
    by_contra hne
    have h := hb
    dsimp only [x] at h
    rw [ite_eq_right hne] at h
    split_ifs at h
  have hb_eq : b = a + 3 := by
    by_contra hne
    have hgt : a + 3 < b := by omega
    have hW : x (a + 3) = .W := by
      dsimp only [x]
      exact ite_eq_left (by omega)
    exact hnoW (a + 3) (by omega) hgt hW
  refine ⟨a + 1, ⟨by omega, by omega, ?_⟩, fun k ⟨hak, hkb, hkP⟩ ↦ ?_⟩
  · dsimp only [x]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    exact Or.inr rfl
  · have hk_cases : k = a + 1 ∨ k = a + 2 := by omega
    rcases hk_cases with rfl | rfl
    · rfl
    · exfalso
      have hx2 : x (a + 2) = .empty := by
        dsimp only [x]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hx2] at hkP
      exact hkP.ne_empty rfl

/-- Negative witness: the all-walls configuration `fun _ ↦ .W` fails `HasSingleParticleGaps`
because adjacent walls at `0` and `1` contain no particle between them. -/
theorem not_hasSingleParticleGaps_const_W :
    ¬ HasSingleParticleGaps (fun _ : ℕ ↦ GliderSymbol.W) := by
  intro h
  rcases h.2.2 0 1 (by decide) rfl rfl (fun k h0 h1 ↦ by omega) with ⟨k, ⟨h0, h1, _⟩, _⟩
  omega

/-- Negative witness: the all-empty configuration `fun _ ↦ .empty` fails `HasSingleParticleGaps`
because its coordinate `0` is not `W`. -/
theorem not_hasSingleParticleGaps_const_empty :
    ¬ HasSingleParticleGaps (fun _ : ℕ ↦ GliderSymbol.empty) := by
  intro h
  exact absurd h.1 (by decide)

end Gliders

/-! ### Local rule and one-sided gliders cellular automaton -/

section LocalRuleAndCA

/-- Radius-1 local rule for the gliders with reflecting walls cellular automaton on
`(left, mid, right)`:
* walls `W` remain fixed;
* a right-moving particle `R` reflects into `L` when `right = W`, and otherwise vacates its cell
  (receiving `R` if `left = R` or `empty` otherwise);
* a left-moving particle `L` reflects into `R` when `left = W`, and otherwise vacates its cell
  (receiving `L` if `right = L` or `empty` otherwise);
* an empty cell receives `R` if `left = R` (with `right ≠ L`), receives `L` if `right = L` (with
  `left ≠ R`), and stays `empty` otherwise. -/
def gliderLocalRule (left mid right : GliderSymbol) : GliderSymbol :=
  match mid with
  | .W => .W
  | .R =>
    if right = .W then .L
    else if left = .R then .R
    else .empty
  | .L =>
    if left = .W then .R
    else if right = .L then .L
    else .empty
  | .empty =>
    if left = .R ∧ right ≠ .L then .R
    else if right = .L ∧ left ≠ .R then .L
    else .empty

/-- Definitional expansion of `gliderLocalRule`. -/
lemma gliderLocalRule_def (left mid right : GliderSymbol) :
    gliderLocalRule left mid right =
      match mid with
      | .W => .W
      | .R =>
        if right = .W then .L
        else if left = .R then .R
        else .empty
      | .L =>
        if left = .W then .R
        else if right = .L then .L
        else .empty
      | .empty =>
        if left = .R ∧ right ≠ .L then .R
        else if right = .L ∧ left ≠ .R then .L
        else .empty := rfl

/-- Walls do not move under `gliderLocalRule`. -/
@[simp, grind =]
lemma gliderLocalRule_W (left right : GliderSymbol) :
    gliderLocalRule left .W right = .W := rfl

/-- A right-moving particle immediately to the left of a wall `W` reflects to `L`. -/
@[simp, grind =]
lemma gliderLocalRule_R_W (left : GliderSymbol) :
    gliderLocalRule left .R .W = .L := rfl

/-- A right-moving particle with `empty` to its right and no `R` immediately to its left vacates
its cell to `empty`. -/
lemma gliderLocalRule_R_empty {left : GliderSymbol} (hleft : left ≠ .R) :
    gliderLocalRule left .R .empty = .empty := by
  cases left <;> first | rfl | exact absurd rfl hleft

/-- A left-moving particle immediately to the right of a wall `W` reflects to `R`. -/
@[simp, grind =]
lemma gliderLocalRule_W_L (right : GliderSymbol) :
    gliderLocalRule .W .L right = .R := rfl

/-- A left-moving particle with `empty` to its left and no `L` immediately to its right vacates
its cell to `empty`. -/
lemma gliderLocalRule_empty_L {right : GliderSymbol} (hright : right ≠ .L) :
    gliderLocalRule .empty .L right = .empty := by
  cases right <;> first | rfl | exact absurd rfl hright

/-- An empty cell immediately to the right of `R` (with no `L` on its right) receives `R`. -/
lemma gliderLocalRule_R_empty_center {right : GliderSymbol} (hright : right ≠ .L) :
    gliderLocalRule .R .empty right = .R := by
  cases right <;> first | rfl | exact absurd rfl hright

/-- An empty cell immediately to the left of `L` (with no `R` on its left) receives `L`. -/
lemma gliderLocalRule_empty_center_L {left : GliderSymbol} (hleft : left ≠ .R) :
    gliderLocalRule left .empty .L = .L := by
  cases left <;> first | rfl | exact absurd rfl hleft

/-- An empty cell with neither `R` on its left nor `L` on its right remains `empty`. -/
lemma gliderLocalRule_empty_stay {left right : GliderSymbol}
    (hleft : left ≠ .R) (hright : right ≠ .L) :
    gliderLocalRule left .empty right = .empty := by
  cases left <;> cases right <;> first | rfl | exact absurd rfl hleft | exact absurd rfl hright

/-- The one-sided gliders with reflecting walls cellular automaton on `ℕ → GliderSymbol`, using
a virtual boundary wall `W` to the left of coordinate `0`. -/
def gliderCA (x : ℕ → GliderSymbol) : ℕ → GliderSymbol
  | 0 => gliderLocalRule .W (x 0) (x 1)
  | i + 1 => gliderLocalRule (x i) (x (i + 1)) (x (i + 2))

/-- Definitional expansion of `gliderCA`. -/
lemma gliderCA_def (x : ℕ → GliderSymbol) :
    gliderCA x = fun i ↦
      match i with
      | 0 => gliderLocalRule .W (x 0) (x 1)
      | j + 1 => gliderLocalRule (x j) (x (j + 1)) (x (j + 2)) := rfl

/-- Evaluation of `gliderCA` at coordinate `0`. -/
@[simp, grind =]
lemma gliderCA_zero (x : ℕ → GliderSymbol) :
    gliderCA x 0 = gliderLocalRule .W (x 0) (x 1) := rfl

/-- Evaluation of `gliderCA` at a positive coordinate `i + 1`. -/
@[simp, grind =]
lemma gliderCA_succ (x : ℕ → GliderSymbol) (i : ℕ) :
    gliderCA x (i + 1) = gliderLocalRule (x i) (x (i + 1)) (x (i + 2)) := rfl

/-- `gliderCA` is continuous for the product topology on `ℕ → GliderSymbol`. -/
@[fun_prop]
theorem continuous_gliderCA : Continuous gliderCA := by
  refine continuous_pi fun i ↦ ?_
  cases i with
  | zero =>
    have hdisc : Continuous (fun p : GliderSymbol × GliderSymbol ↦
        gliderLocalRule .W p.1 p.2) := continuous_of_discreteTopology
    have hcoord : Continuous (fun x : ℕ → GliderSymbol ↦ (x 0, x 1)) :=
      (continuous_apply 0).prodMk (continuous_apply 1)
    exact (hdisc.comp hcoord).congr fun _ ↦ rfl
  | succ j =>
    have hdisc : Continuous (fun p : GliderSymbol × GliderSymbol × GliderSymbol ↦
        gliderLocalRule p.1 p.2.1 p.2.2) := continuous_of_discreteTopology
    have hcoord : Continuous (fun x : ℕ → GliderSymbol ↦ (x j, (x (j + 1), x (j + 2)))) :=
      (continuous_apply j).prodMk ((continuous_apply (j + 1)).prodMk (continuous_apply (j + 2)))
    exact (hdisc.comp hcoord).congr fun _ ↦ rfl

/-- Any coordinate carrying a wall `W` remains `W` after applying `gliderCA`. -/
theorem gliderCA_wall {x : ℕ → GliderSymbol} {i : ℕ} (hi : x i = .W) :
    gliderCA x i = .W := by
  cases i with
  | zero => simp [hi]
  | succ j => simp [hi]

/-- Any coordinate carrying a wall `W` remains `W` under every forward iterate of `gliderCA`. -/
theorem gliderCA_iterate_wall {x : ℕ → GliderSymbol} {i : ℕ} (hi : x i = .W) (j : ℕ) :
    (gliderCA^[j] x) i = .W := by
  induction j with
  | zero => exact hi
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact gliderCA_wall ih

end LocalRuleAndCA

/-! ### Single-gap phase parametrization -/

section SingleGapState

/-- Natural-number phase parametrization of a single-particle gap of width `g`:
for phase `p < g`, places `R` at cell `p`; for `g ≤ p < 2 * g`, places `L` at cell
`2 * g - 1 - p`; all other cells are `empty`. -/
def gapStateNat (g p i : ℕ) : GliderSymbol :=
  if p < g then
    if i = p then .R else .empty
  else
    if i = 2 * g - 1 - p then .L else .empty

/-- Definitional expansion of `gapStateNat`. -/
lemma gapStateNat_def (g p i : ℕ) :
    gapStateNat g p i =
      if p < g then
        if i = p then .R else .empty
      else
        if i = 2 * g - 1 - p then .L else .empty := rfl

/-- Cyclic `ZMod (2 * g)` phase parametrization of a single-particle gap of width `g`. -/
def gapState (g : ℕ) (z : ZMod (2 * g)) (pos : Fin g) : GliderSymbol :=
  gapStateNat g z.val pos.val

/-- Definitional expansion of `gapState`. -/
lemma gapState_def (g : ℕ) (z : ZMod (2 * g)) :
    gapState g z = fun pos : Fin g ↦ gapStateNat g z.val pos.val := rfl

/-- Pointwise bridge between `gapState` and `gapStateNat`. -/
@[simp, grind =]
lemma gapState_eq_gapStateNat (g : ℕ) (z : ZMod (2 * g)) (pos : Fin g) :
    gapState g z pos = gapStateNat g z.val pos.val := rfl

/-- `gapStateNat` never produces a wall `W`. -/
theorem gapStateNat_ne_W (g p i : ℕ) : gapStateNat g p i ≠ .W := by
  rw [gapStateNat_def]
  split_ifs <;> decide

/-- `gapState` never produces a wall `W`. -/
theorem gapState_ne_W (g : ℕ) (z : ZMod (2 * g)) (pos : Fin g) :
    gapState g z pos ≠ .W :=
  gapStateNat_ne_W g z.val pos.val

/-- Evaluation of `gapStateNat` in the rightward half-cycle `p < g`. -/
lemma gapStateNat_of_lt {g p : ℕ} (hp : p < g) (i : ℕ) :
    gapStateNat g p i = if i = p then .R else .empty :=
  ite_eq_left hp

/-- Evaluation of `gapStateNat` in the leftward half-cycle `g ≤ p`. -/
lemma gapStateNat_of_ge {g p : ℕ} (hp : g ≤ p) (i : ℕ) :
    gapStateNat g p i = if i = 2 * g - 1 - p then .L else .empty :=
  ite_eq_right (Nat.not_lt.mpr hp)

/-- At phase `p < g`, `gapStateNat g p` has `R` at `p`. -/
lemma gapStateNat_self_of_lt {g p : ℕ} (hp : p < g) :
    gapStateNat g p p = .R := by
  rw [gapStateNat_of_lt hp, ite_eq_left rfl]

/-- At phase `g ≤ p`, `gapStateNat g p` has `L` at `2 * g - 1 - p`. -/
lemma gapStateNat_self_of_ge {g p : ℕ} (hp : g ≤ p) :
    gapStateNat g p (2 * g - 1 - p) = .L := by
  rw [gapStateNat_of_ge hp, ite_eq_left rfl]

/-- In a nonempty gap (`0 < g`), every cyclic phase `z : ZMod (2 * g)` places a unique particle
inside `Fin g`. -/
theorem existsUnique_isParticle_gapState {g : ℕ} (hg : 0 < g) (z : ZMod (2 * g)) :
    ∃! pos : Fin g, (gapState g z pos).IsParticle := by
  have : NeZero (2 * g) := ⟨by omega⟩
  have hzlt : z.val < 2 * g := ZMod.val_lt z
  by_cases hlt : z.val < g
  · refine ⟨⟨z.val, hlt⟩, ?_, fun pos hpos ↦ ?_⟩
    · dsimp only
      rw [gapState_eq_gapStateNat, gapStateNat_self_of_lt hlt]
      exact Or.inr rfl
    · dsimp only at hpos
      rw [gapState_eq_gapStateNat, gapStateNat_of_lt hlt] at hpos
      by_cases heq : pos.val = z.val
      · exact Fin.ext heq
      · rw [ite_eq_right heq] at hpos
        exact absurd rfl hpos.ne_empty
  · have hge : g ≤ z.val := Nat.le_of_not_lt hlt
    have hidx : 2 * g - 1 - z.val < g := by omega
    refine ⟨⟨2 * g - 1 - z.val, hidx⟩, ?_, fun pos hpos ↦ ?_⟩
    · dsimp only
      rw [gapState_eq_gapStateNat, gapStateNat_self_of_ge hge]
      exact Or.inl rfl
    · dsimp only at hpos
      rw [gapState_eq_gapStateNat, gapStateNat_of_ge hge] at hpos
      by_cases heq : pos.val = 2 * g - 1 - z.val
      · exact Fin.ext heq
      · rw [ite_eq_right heq] at hpos
        exact absurd rfl hpos.ne_empty

/-- In a nonempty gap (`0 < g`), distinct cyclic phases `z₁ ≠ z₂` in `ZMod (2 * g)` produce
distinct gap configurations `gapState g z₁ ≠ gapState g z₂`. -/
theorem injective_gapState {g : ℕ} (hg : 0 < g) :
    Function.Injective (gapState g) := by
  have : NeZero (2 * g) := ⟨by omega⟩
  intro z₁ z₂ h
  have h1lt : z₁.val < 2 * g := ZMod.val_lt z₁
  have h2lt : z₂.val < 2 * g := ZMod.val_lt z₂
  apply ZMod.val_injective (2 * g)
  by_cases h1 : z₁.val < g
  · have hval := congrFun h ⟨z₁.val, h1⟩
    rw [gapState_eq_gapStateNat, gapState_eq_gapStateNat, gapStateNat_self_of_lt h1] at hval
    by_cases h2 : z₂.val < g
    · rw [gapStateNat_of_lt h2] at hval
      by_contra hne
      rw [ite_eq_right hne] at hval
      exact absurd hval (by decide)
    · rw [gapStateNat_of_ge (Nat.le_of_not_lt h2)] at hval
      split_ifs at hval
  · have h1ge : g ≤ z₁.val := Nat.le_of_not_lt h1
    have hidx : 2 * g - 1 - z₁.val < g := by omega
    have hval := congrFun h ⟨2 * g - 1 - z₁.val, hidx⟩
    rw [gapState_eq_gapStateNat, gapState_eq_gapStateNat, gapStateNat_self_of_ge h1ge] at hval
    by_cases h2 : z₂.val < g
    · rw [gapStateNat_of_lt h2] at hval
      split_ifs at hval
    · have h2ge : g ≤ z₂.val := Nat.le_of_not_lt h2
      rw [gapStateNat_of_ge h2ge] at hval
      by_contra hne
      have hne' : 2 * g - 1 - z₁.val ≠ 2 * g - 1 - z₂.val := by omega
      rw [ite_eq_right hne'] at hval
      exact absurd hval (by decide)

end SingleGapState

/-! ### Single-gap evolution and exact least periods -/

section SingleGapEvolution

/-- Helper computing the left neighbor of cell `pos` inside a gap `[w + 1, w + g]` bounded on the
left by a wall at `w`. -/
private lemma left_neighbor_in_gap {g w : ℕ} {x : ℕ → GliderSymbol}
    (hw0 : x w = .W) {z : ZMod (2 * g)}
    (hgap : ∀ pos : Fin g, x (w + 1 + pos.val) = gapState g z pos)
    (pos : Fin g) :
    x (w + pos.val) =
      if pos.val = 0 then .W else gapStateNat g z.val (pos.val - 1) := by
  by_cases h0 : pos.val = 0
  · rw [ite_eq_left h0, h0, add_zero, hw0]
  · rw [ite_eq_right h0]
    have hlt : pos.val - 1 < g := by omega
    have hidx : w + pos.val = w + 1 + (pos.val - 1) := by omega
    rw [hidx, hgap ⟨pos.val - 1, hlt⟩, gapState_eq_gapStateNat]

/-- Helper computing the right neighbor of cell `pos` inside a gap `[w + 1, w + g]` bounded on the
right by a wall at `w + g + 1`. -/
private lemma right_neighbor_in_gap {g w : ℕ} {x : ℕ → GliderSymbol}
    (hw1 : x (w + g + 1) = .W) {z : ZMod (2 * g)}
    (hgap : ∀ pos : Fin g, x (w + 1 + pos.val) = gapState g z pos)
    (pos : Fin g) :
    x (w + pos.val + 2) =
      if pos.val + 1 = g then .W else gapStateNat g z.val (pos.val + 1) := by
  by_cases hlast : pos.val + 1 = g
  · rw [ite_eq_left hlast]
    have hidx : w + pos.val + 2 = w + g + 1 := by omega
    rw [hidx, hw1]
  · rw [ite_eq_right hlast]
    have hlt : pos.val + 1 < g := by omega
    have hidx : w + pos.val + 2 = w + 1 + (pos.val + 1) := by omega
    rw [hidx, hgap ⟨pos.val + 1, hlt⟩, gapState_eq_gapStateNat]

/-- During a rightward phase `p < g`, no cell in the gap carries `L`. -/
private lemma gapStateNat_ne_L_of_lt {g p : ℕ} (hp : p < g) (i : ℕ) :
    gapStateNat g p i ≠ .L := by
  rw [gapStateNat_of_lt hp]
  split_ifs <;> decide

/-- During a leftward phase `g ≤ p`, no cell in the gap carries `R`. -/
private lemma gapStateNat_ne_R_of_ge {g p : ℕ} (hp : g ≤ p) (i : ℕ) :
    gapStateNat g p i ≠ .R := by
  rw [gapStateNat_of_ge hp]
  split_ifs <;> decide

/-- Purely arithmetic local-rule step on `gapStateNat` for a gap of width `g > 0`: advancing the
phase `p < 2 * g` to `(p + 1) % (2 * g)` matches applying `gliderLocalRule` to the three-cell
neighborhood of cell `i < g` (with boundary walls outside `[0, g)`). -/
private lemma gliderLocalRule_gapStateNat {g p i : ℕ} (hg : 0 < g)
    (hp : p < 2 * g) (hi : i < g) :
    gliderLocalRule
        (if i = 0 then .W else gapStateNat g p (i - 1))
        (gapStateNat g p i)
        (if i + 1 = g then .W else gapStateNat g p (i + 1)) =
      gapStateNat g ((p + 1) % (2 * g)) i := by
  by_cases hpg : p < g
  · have hright_ne_L :
        (if i + 1 = g then GliderSymbol.W else gapStateNat g p (i + 1)) ≠ .L := by
      split_ifs
      · decide
      · exact gapStateNat_ne_L_of_lt hpg (i + 1)
    by_cases hlast : p + 1 = g
    · have hmod : (p + 1) % (2 * g) = g := by
        rw [hlast]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod, gapStateNat_of_ge (le_refl g)]
      have htarget : 2 * g - 1 - g = p := by omega
      rw [htarget]
      by_cases hip : i = p
      · subst hip
        rw [gapStateNat_self_of_lt hpg, ite_eq_left hlast, ite_eq_left rfl]
        exact gliderLocalRule_R_W _
      · have hmid : gapStateNat g p i = .empty := by
          rw [gapStateNat_of_lt hpg, ite_eq_right hip]
        have hleft : (if i = 0 then GliderSymbol.W else gapStateNat g p (i - 1)) ≠ .R := by
          split_ifs with h0
          · decide
          · rw [gapStateNat_of_lt hpg, ite_eq_right (by omega)]
            decide
        rw [hmid, ite_eq_right hip]
        exact gliderLocalRule_empty_stay hleft hright_ne_L
    · have hp1g : p + 1 < g := by omega
      have hmod : (p + 1) % (2 * g) = p + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      by_cases hip : i = p
      · subst hip
        have hmid : gapStateNat g i i = .R := gapStateNat_self_of_lt hpg
        have hright : (if i + 1 = g then GliderSymbol.W else gapStateNat g i (i + 1)) = .empty := by
          rw [ite_eq_right hlast, gapStateNat_of_lt hpg, ite_eq_right (by omega)]
        have hleft : (if i = 0 then GliderSymbol.W else gapStateNat g i (i - 1)) ≠ .R := by
          split_ifs with h0
          · decide
          · rw [gapStateNat_of_lt hpg, ite_eq_right (by omega)]
            decide
        have hrhs : gapStateNat g (i + 1) i = .empty := by
          rw [gapStateNat_of_lt hp1g, ite_eq_right (by omega)]
        rw [hmid, hright, hrhs]
        exact gliderLocalRule_R_empty hleft
      · by_cases hip1 : i = p + 1
        · subst hip1
          have hmid : gapStateNat g p (p + 1) = .empty := by
            rw [gapStateNat_of_lt hpg, ite_eq_right (by omega)]
          have hleft : (if p + 1 = 0 then GliderSymbol.W
              else gapStateNat g p (p + 1 - 1)) = .R := by
            rw [ite_eq_right (by omega)]
            have hsub : p + 1 - 1 = p := by omega
            rw [hsub, gapStateNat_self_of_lt hpg]
          have hrhs : gapStateNat g (p + 1) (p + 1) = .R := gapStateNat_self_of_lt hp1g
          rw [hmid, hleft, hrhs]
          exact gliderLocalRule_R_empty_center hright_ne_L
        · have hmid : gapStateNat g p i = .empty := by
            rw [gapStateNat_of_lt hpg, ite_eq_right hip]
          have hleft : (if i = 0 then GliderSymbol.W else gapStateNat g p (i - 1)) ≠ .R := by
            split_ifs with h0
            · decide
            · rw [gapStateNat_of_lt hpg, ite_eq_right (by omega)]
              decide
          have hrhs : gapStateNat g (p + 1) i = .empty := by
            rw [gapStateNat_of_lt hp1g, ite_eq_right hip1]
          rw [hmid, hrhs]
          exact gliderLocalRule_empty_stay hleft hright_ne_L
  · have hge : g ≤ p := Nat.le_of_not_lt hpg
    have hleft_ne_R :
        (if i = 0 then GliderSymbol.W else gapStateNat g p (i - 1)) ≠ .R := by
      split_ifs
      · decide
      · exact gapStateNat_ne_R_of_ge hge (i - 1)
    by_cases hwrap : p + 1 = 2 * g
    · have hpos0 : 2 * g - 1 - p = 0 := by omega
      have hmod : (p + 1) % (2 * g) = 0 := by rw [hwrap, Nat.mod_self]
      rw [hmod]
      by_cases hi0 : i = 0
      · subst hi0
        have hmid : gapStateNat g p 0 = .L := by
          rw [gapStateNat_of_ge hge, hpos0, ite_eq_left rfl]
        have hrhs : gapStateNat g 0 0 = .R := gapStateNat_self_of_lt hg
        rw [hmid, ite_eq_left rfl, hrhs]
        exact gliderLocalRule_W_L _
      · have hmid : gapStateNat g p i = .empty := by
          rw [gapStateNat_of_ge hge, hpos0, ite_eq_right hi0]
        have hright : (if i + 1 = g then GliderSymbol.W else gapStateNat g p (i + 1)) ≠ .L := by
          split_ifs
          · decide
          · rw [gapStateNat_of_ge hge, hpos0, ite_eq_right (by omega)]
            decide
        have hrhs : gapStateNat g 0 i = .empty := by
          rw [gapStateNat_of_lt hg, ite_eq_right hi0]
        rw [hmid, hrhs]
        exact gliderLocalRule_empty_stay hleft_ne_R hright
    · have hp1lt : p + 1 < 2 * g := by omega
      have hmod : (p + 1) % (2 * g) = p + 1 := Nat.mod_eq_of_lt hp1lt
      rw [hmod]
      set q := 2 * g - 1 - (p + 1) with hq_def
      have hq1 : 2 * g - 1 - p = q + 1 := by omega
      by_cases hiq1 : i = q + 1
      · subst hiq1
        have hmid : gapStateNat g p (q + 1) = .L := by
          rw [gapStateNat_of_ge hge, hq1, ite_eq_left rfl]
        have hleft : (if q + 1 = 0 then GliderSymbol.W
            else gapStateNat g p (q + 1 - 1)) = .empty := by
          rw [ite_eq_right (by omega), gapStateNat_of_ge hge, hq1, ite_eq_right (by omega)]
        have hright : (if q + 1 + 1 = g then GliderSymbol.W
            else gapStateNat g p (q + 1 + 1)) ≠ .L := by
          split_ifs
          · decide
          · rw [gapStateNat_of_ge hge, hq1, ite_eq_right (by omega)]
            decide
        have hrhs : gapStateNat g (p + 1) (q + 1) = .empty := by
          rw [gapStateNat_of_ge (by omega), ← hq_def, ite_eq_right (by omega)]
        rw [hmid, hleft, hrhs]
        exact gliderLocalRule_empty_L hright
      · by_cases hiq : i = q
        · subst hiq
          have hmid : gapStateNat g p q = .empty := by
            rw [gapStateNat_of_ge hge, hq1, ite_eq_right (by omega)]
          have hqnotlast : q + 1 ≠ g := by omega
          have hright : (if q + 1 = g then GliderSymbol.W else gapStateNat g p (q + 1)) = .L := by
            rw [ite_eq_right hqnotlast, gapStateNat_of_ge hge, hq1, ite_eq_left rfl]
          have hrhs : gapStateNat g (p + 1) q = .L := by
            rw [gapStateNat_of_ge (by omega), ← hq_def, ite_eq_left rfl]
          rw [hmid, hright, hrhs]
          exact gliderLocalRule_empty_center_L hleft_ne_R
        · have hmid : gapStateNat g p i = .empty := by
            rw [gapStateNat_of_ge hge, hq1, ite_eq_right hiq1]
          have hright : (if i + 1 = g then GliderSymbol.W else gapStateNat g p (i + 1)) ≠ .L := by
            split_ifs
            · decide
            · rw [gapStateNat_of_ge hge, hq1, ite_eq_right (by omega)]
              decide
          have hrhs : gapStateNat g (p + 1) i = .empty := by
            rw [gapStateNat_of_ge (by omega), ← hq_def, ite_eq_right hiq]
          rw [hmid, hrhs]
          exact gliderLocalRule_empty_stay hleft_ne_R hright

/-- One-step evolution of a single gap of width `g > 0` bounded by stationary walls at `w` and
`w + g + 1`: applying `gliderCA` increments the cyclic gap phase `z : ZMod (2 * g)` by `+1`. -/
theorem gliderCA_gapState {g w : ℕ} (hg : 0 < g) {x : ℕ → GliderSymbol}
    (hw0 : x w = .W) (hw1 : x (w + g + 1) = .W)
    {z : ZMod (2 * g)} (hgap : ∀ pos : Fin g, x (w + 1 + pos.val) = gapState g z pos)
    (pos : Fin g) :
    gliderCA x (w + 1 + pos.val) = gapState g (z + 1) pos := by
  have : NeZero (2 * g) := ⟨by omega⟩
  have hidx : w + 1 + pos.val = (w + pos.val) + 1 := by omega
  rw [hidx, gliderCA_succ]
  have hmid : x (w + pos.val + 1) = gapStateNat g z.val pos.val := by
    have heq : w + pos.val + 1 = w + 1 + pos.val := by omega
    rw [heq, hgap pos, gapState_eq_gapStateNat]
  have hleft := left_neighbor_in_gap hw0 hgap pos
  have hright := right_neighbor_in_gap hw1 hgap pos
  rw [hleft, hmid, hright]
  have hstep := gliderLocalRule_gapStateNat hg (ZMod.val_lt z) pos.isLt
  have hval : (z + 1).val = (z.val + 1) % (2 * g) := by
    have hgt1 : 1 < 2 * g := by omega
    have : Fact (1 < 2 * g) := ⟨hgt1⟩
    rw [ZMod.val_add, ZMod.val_one]
  simpa [gapState_eq_gapStateNat, hval] using hstep

/-- Iterated evolution of a single gap of width `g > 0` bounded by stationary walls at `w` and
`w + g + 1`: after `j` steps of `gliderCA`, the cyclic gap phase advances from `z` to `z + j`. -/
theorem gliderCA_iterate_gap {g w : ℕ} (hg : 0 < g) {x : ℕ → GliderSymbol}
    (hw0 : x w = .W) (hw1 : x (w + g + 1) = .W)
    {z : ZMod (2 * g)} (hgap : ∀ pos : Fin g, x (w + 1 + pos.val) = gapState g z pos)
    (j : ℕ) (pos : Fin g) :
    (gliderCA^[j] x) (w + 1 + pos.val) = gapState g (z + (j : ZMod (2 * g))) pos := by
  induction j generalizing pos with
  | zero =>
    simp [hgap pos]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hw0' : (gliderCA^[j] x) w = .W := gliderCA_iterate_wall hw0 j
    have hw1' : (gliderCA^[j] x) (w + g + 1) = .W := gliderCA_iterate_wall hw1 j
    rw [gliderCA_gapState hg hw0' hw1' ih pos]
    congr 1
    push_cast
    ring

/-- The gap-slice sequence `j ↦ (pos ↦ (gliderCA^[j] x) (w + 1 + pos.val))` of a single-particle
gap of width `g > 0` has exact least positive period `2 * g`. -/
theorem hasLeastPeriod_gliderCA_gap {g w : ℕ} (hg : 0 < g) {x : ℕ → GliderSymbol}
    (hw0 : x w = .W) (hw1 : x (w + g + 1) = .W)
    {z : ZMod (2 * g)} (hgap : ∀ pos : Fin g, x (w + 1 + pos.val) = gapState g z pos) :
    HasLeastPeriod
      (fun j : ℕ ↦ fun pos : Fin g ↦ (gliderCA^[j] x) (w + 1 + pos.val)) (2 * g) := by
  have : NeZero (2 * g) := ⟨by omega⟩
  refine ⟨by omega, fun j ↦ funext fun pos ↦ ?_, fun k hk hper ↦ ?_⟩
  · dsimp only
    rw [gliderCA_iterate_gap hg hw0 hw1 hgap (j + 2 * g) pos,
      gliderCA_iterate_gap hg hw0 hw1 hgap j pos]
    congr 1
    simp
  · have h0 := hper 0
    have hfun : gapState g (z + (k : ZMod (2 * g))) = gapState g z := by
      funext pos
      have hpos := congrFun h0 pos
      dsimp only at hpos
      rw [zero_add, gliderCA_iterate_gap hg hw0 hw1 hgap k pos,
        gliderCA_iterate_gap hg hw0 hw1 hgap 0 pos, Nat.cast_zero, add_zero] at hpos
      exact hpos
    have hzk : z + (k : ZMod (2 * g)) = z := injective_gapState hg hfun
    have hk0 : (k : ZMod (2 * g)) = 0 := by
      simpa using congrArg (fun u ↦ u - z) hzk
    have hdvd : 2 * g ∣ k := (ZMod.natCast_eq_zero_iff k (2 * g)).mp hk0
    exact Nat.le_of_dvd hk hdvd

/-- Under the squared cellular automaton `gliderCA^[2]`, the gap-slice sequence of a single-particle
gap of odd width `g` has exact least positive period `g`. -/
theorem hasLeastPeriod_gliderCA_sq_gap_of_odd {g w : ℕ} (hodd : Odd g) {x : ℕ → GliderSymbol}
    (hw0 : x w = .W) (hw1 : x (w + g + 1) = .W)
    {z : ZMod (2 * g)} (hgap : ∀ pos : Fin g, x (w + 1 + pos.val) = gapState g z pos) :
    HasLeastPeriod
      (fun j : ℕ ↦ fun pos : Fin g ↦ ((gliderCA^[2])^[j] x) (w + 1 + pos.val)) g := by
  have hg : 0 < g := by
    rcases hodd with ⟨m, rfl⟩
    omega
  have : NeZero (2 * g) := ⟨by omega⟩
  have hiter : ∀ j : ℕ, ∀ pos : Fin g,
      ((gliderCA^[2])^[j] x) (w + 1 + pos.val) =
        gapState g (z + ((2 * j : ℕ) : ZMod (2 * g))) pos :=
    fun j pos ↦ by
      rw [← Function.iterate_mul, gliderCA_iterate_gap hg hw0 hw1 hgap (2 * j) pos]
  refine ⟨hg, fun j ↦ funext fun pos ↦ ?_, fun k hk hper ↦ ?_⟩
  · dsimp only
    rw [hiter (j + g) pos, hiter j pos]
    congr 1
    have hmul : 2 * (j + g) = 2 * j + 2 * g := by ring
    rw [hmul]
    simp
  · have h0 := hper 0
    have hfun : gapState g (z + ((2 * k : ℕ) : ZMod (2 * g))) = gapState g z := by
      funext pos
      have hpos := congrFun h0 pos
      dsimp only at hpos
      rw [zero_add, hiter k pos, hiter 0 pos, mul_zero, Nat.cast_zero, add_zero] at hpos
      exact hpos
    have hzk : z + ((2 * k : ℕ) : ZMod (2 * g)) = z := injective_gapState hg hfun
    have hk0 : ((2 * k : ℕ) : ZMod (2 * g)) = 0 := by
      simpa using congrArg (fun u ↦ u - z) hzk
    have hdvd2 : 2 * g ∣ 2 * k := (ZMod.natCast_eq_zero_iff (2 * k) (2 * g)).mp hk0
    have hdvd : g ∣ k := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd2
    exact Nat.le_of_dvd hk hdvd

end SingleGapEvolution

/-! ### Explicit nontrivial period witnesses -/

section Witnesses

/-- Explicit witness for `g = 1`: in the configuration `W, R, W, W, ...`, the width-`1` gap at
index `1` has exact least period `2` under `gliderCA` and exact least period `1` under
`gliderCA^[2]`. -/
theorem gliderCA_gap_witness_one :
    let x : ℕ → GliderSymbol := fun i ↦ if i = 1 then .R else .W
    HasLeastPeriod
        (fun j : ℕ ↦ fun pos : Fin 1 ↦ (gliderCA^[j] x) (0 + 1 + pos.val)) 2 ∧
      HasLeastPeriod
        (fun j : ℕ ↦ fun pos : Fin 1 ↦ ((gliderCA^[2])^[j] x) (0 + 1 + pos.val)) 1 := by
  intro x
  have hw0 : x 0 = .W := rfl
  have hw1 : x (0 + 1 + 1) = .W := rfl
  have hgap : ∀ pos : Fin 1, x (0 + 1 + pos.val) = gapState 1 0 pos := by
    intro pos
    fin_cases pos
    rfl
  exact ⟨hasLeastPeriod_gliderCA_gap (by decide : 0 < 1) hw0 hw1 hgap,
    hasLeastPeriod_gliderCA_sq_gap_of_odd ⟨0, rfl⟩ hw0 hw1 hgap⟩

/-- Explicit witness for `g = 3`: in the configuration `W, R, empty, empty, W, W, ...`, the
width-`3` gap on `{1, 2, 3}` has exact least period `6` under `gliderCA` and exact least period `3`
under `gliderCA^[2]`. -/
theorem gliderCA_gap_witness_three :
    let x : ℕ → GliderSymbol := fun i ↦
      if i = 1 then .R
      else if i = 2 ∨ i = 3 then .empty
      else .W
    HasLeastPeriod
        (fun j : ℕ ↦ fun pos : Fin 3 ↦ (gliderCA^[j] x) (0 + 1 + pos.val)) 6 ∧
      HasLeastPeriod
        (fun j : ℕ ↦ fun pos : Fin 3 ↦ ((gliderCA^[2])^[j] x) (0 + 1 + pos.val)) 3 := by
  intro x
  have hw0 : x 0 = .W := rfl
  have hw1 : x (0 + 3 + 1) = .W := rfl
  have hgap : ∀ pos : Fin 3, x (0 + 1 + pos.val) = gapState 3 0 pos := by
    intro pos
    fin_cases pos <;> rfl
  exact ⟨hasLeastPeriod_gliderCA_gap (by decide : 0 < 3) hw0 hw1 hgap,
    hasLeastPeriod_gliderCA_sq_gap_of_odd ⟨1, rfl⟩ hw0 hw1 hgap⟩

end Witnesses

end Dynamics
