module

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralStar

/-!
# Ribbon-Graph Surgery: Vertex Splitting and Face-Chord Addition

Develops the two dual genus-preserving dart-map surgery operations on `D ⊕ Bool` used in both
planar embedding induction (`PolyhedralEmbedding`) and Steinitz $\Delta$--Y reduction
(`PolyhedralReduction`):

- `SimpleGraph.liftPerm` and `SimpleGraph.splitInv`: lifting permutations and involutions from `D`
  to `D ⊕ Bool` with a fresh paired dart edge `{Sum.inr false, Sum.inr true}`.
- `SimpleGraph.chordRot`: adding a chord between two darts `a ≠ b` on the same face
  ($\Delta V = 0$, $\Delta E = +1$, $\Delta F = +1$).
- `SimpleGraph.splitRot`: splitting a vertex rotation cycle at two distinct darts `a ≠ b`
  ($\Delta V = +1$, $\Delta E = +1$, $\Delta F = 0$).
- Exact Poincaré duality `splitInv_mul_splitRot` / `splitInv_mul_chordRot`, Euler characteristic
  conservation `dartEulerChar_split` / `dartEulerChar_chord`, pretransitivity preservation,
  vertex-cycle characterizations, and `SimpleGraph.PolyhedralMap.addFaceChord`.
-/

@[expose] public section

namespace SimpleGraph

section RibbonSurgery

open Equiv Equiv.Perm TauCeti

variable {D : Type}

/-- Lift a permutation `σ : Perm D` to `D ⊕ Bool`, fixing both fresh darts `Sum.inr false` and
`Sum.inr true`. -/
def liftPerm (σ : Perm D) : Perm (D ⊕ Bool) :=
  Equiv.sumCongr σ (Equiv.refl Bool)

/-- Lift an involution `α : Perm D` to `D ⊕ Bool`, pairing `Sum.inr false ↔ Sum.inr true`. -/
def splitInv (α : Perm D) : Perm (D ⊕ Bool) :=
  Equiv.sumCongr α (Equiv.swap false true)

@[simp]
theorem liftPerm_inl (σ : Perm D) (d : D) : liftPerm σ (Sum.inl d) = Sum.inl (σ d) := rfl

@[simp]
theorem liftPerm_inr (σ : Perm D) (b : Bool) : liftPerm σ (Sum.inr b) = Sum.inr b := rfl

@[simp]
theorem splitInv_inl (α : Perm D) (d : D) : splitInv α (Sum.inl d) = Sum.inl (α d) := rfl

@[simp]
theorem splitInv_inr_false (α : Perm D) : splitInv α (Sum.inr false) = Sum.inr true := rfl

@[simp]
theorem splitInv_inr_true (α : Perm D) : splitInv α (Sum.inr true) = Sum.inr false := rfl

/-- `splitInv α` is involutive whenever `α` is involutive. -/
theorem splitInv_involutive {α : Perm D} (hα : Function.Involutive α) :
    Function.Involutive (splitInv α) := by
  rintro (d | b)
  · exact congrArg Sum.inl (hα d)
  · cases b <;> rfl

/-- `splitInv α` is fixed-point-free whenever `α` is fixed-point-free. -/
theorem splitInv_ne_self {α : Perm D} (hα : ∀ d : D, α d ≠ d) (x : D ⊕ Bool) :
    splitInv α x ≠ x := by
  rcases x with d | b
  · intro h; exact hα d (Sum.inl.inj h)
  · cases b <;> simp

/-- Adding a paired dart edge increases `involutionEdgeCount` by `1`. -/
theorem involutionEdgeCount_splitInv [Fintype D] {α : Perm D}
    (hα : Function.Involutive α) (hα_ne : ∀ d : D, α d ≠ d) :
    involutionEdgeCount (splitInv α) = involutionEdgeCount α + 1 := by
  classical
  have h1 := two_mul_involutionEdgeCount hα
  have h2 := two_mul_involutionEdgeCount (splitInv_involutive hα)
  have hc1 : Fintype.card {d : D // α d ≠ d} = Fintype.card D :=
    Fintype.card_subtype_compl (p := fun d : D ↦ α d = d) ▸ by
      have hemp : Fintype.card {d : D // α d = d} = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun ⟨d, hd⟩ ↦ hα_ne d hd⟩
      omega
  have hc2 : Fintype.card {x : D ⊕ Bool // splitInv α x ≠ x} = Fintype.card D + 2 := by
    rw [Fintype.card_subtype_compl (p := fun x : D ⊕ Bool ↦ splitInv α x = x)]
    have hemp : Fintype.card {x : D ⊕ Bool // splitInv α x = x} = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun ⟨x, hx⟩ ↦ splitInv_ne_self hα_ne x hx⟩
    rw [Fintype.card_sum, Fintype.card_bool]
    omega
  omega

/-- Iterating `liftPerm σ` on `Sum.inl d` agrees with `Sum.inl ((σ ^ n) d)`. -/
theorem liftPerm_zpow_inl (σ : Perm D) (k : ℤ) (d : D) :
    (liftPerm σ ^ k) (Sum.inl d) = Sum.inl ((σ ^ k) d) := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_one_add, Perm.mul_apply, ih, liftPerm_inl,
      zpow_one_add, Perm.mul_apply]
  | pred n ih =>
    have hinv : (liftPerm σ)⁻¹ = liftPerm σ⁻¹ := by ext (x | b) <;> rfl
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, ih, hinv, liftPerm_inl,
      zpow_add, zpow_neg_one, Perm.mul_apply]

/-- Iterating `liftPerm σ` fixes `Sum.inr b`. -/
theorem liftPerm_zpow_inr (σ : Perm D) (k : ℤ) (b : Bool) :
    (liftPerm σ ^ k) (Sum.inr b) = Sum.inr b := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_one_add, Perm.mul_apply, ih, liftPerm_inr]
  | pred n ih =>
    have hinv : (liftPerm σ)⁻¹ = liftPerm σ⁻¹ := by ext (x | c) <;> rfl
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, ih, hinv, liftPerm_inr]

/-- `liftPerm σ` preserves `SameCycle` on `Sum.inl '' D`. -/
theorem sameCycle_liftPerm_inl_iff {σ : Perm D} {x y : D} :
    (liftPerm σ).SameCycle (Sum.inl x) (Sum.inl y) ↔ σ.SameCycle x y := by
  constructor
  · rintro ⟨k, hk⟩
    rw [liftPerm_zpow_inl] at hk
    exact ⟨k, Sum.inl.inj hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [liftPerm_zpow_inl, hk]⟩

/-- No `Sum.inl x` shares a `liftPerm σ`-cycle with `Sum.inr b`. -/
theorem not_sameCycle_liftPerm_inl_inr (σ : Perm D) (x : D) (b : Bool) :
    ¬ (liftPerm σ).SameCycle (Sum.inl x) (Sum.inr b) := by
  rintro ⟨k, hk⟩
  rw [liftPerm_zpow_inl] at hk
  cases hk

/-- `Sum.inr false` and `Sum.inr true` lie in distinct `liftPerm σ`-cycles. -/
theorem not_sameCycle_liftPerm_inr (σ : Perm D) :
    ¬ (liftPerm σ).SameCycle (Sum.inr false) (Sum.inr true) := by
  rintro ⟨k, hk⟩
  rw [liftPerm_zpow_inr] at hk
  cases hk

/-- Lifting `σ` to `D ⊕ Bool` adds two fixed-point cycles, increasing `orbitCount` by `2`. -/
theorem orbitCount_liftPerm [Finite D] (σ : Perm D) :
    orbitCount (liftPerm σ) = orbitCount σ + 2 := by
  have : Finite (dartVert σ) := Finite.of_surjective _ Quotient.mk_surjective
  let e : dartVert (liftPerm σ) ≃ dartVert σ ⊕ Bool :=
    { toFun := Quotient.lift (Sum.elim (fun d ↦ Sum.inl (dartVertMk σ d)) Sum.inr) fun x y h ↦ by
        rcases x with dx | bx <;> rcases y with dy | by_
        · exact congrArg Sum.inl (dartVertMk_eq_iff.mpr (sameCycle_liftPerm_inl_iff.mp h))
        · exact absurd h (not_sameCycle_liftPerm_inl_inr σ dx by_)
        · exact absurd h.symm (not_sameCycle_liftPerm_inl_inr σ dy bx)
        · rcases h with ⟨k, hk⟩
          rw [liftPerm_zpow_inr] at hk
          exact congrArg Sum.inr (Sum.inr.inj hk)
      invFun := Sum.elim
        (Quotient.lift (fun d ↦ dartVertMk (liftPerm σ) (Sum.inl d)) fun x y h ↦
          dartVertMk_eq_iff.mpr (sameCycle_liftPerm_inl_iff.mpr h))
        (fun b ↦ dartVertMk (liftPerm σ) (Sum.inr b))
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
        rcases x with d | b <;> rfl
      right_inv := fun z ↦ by
        rcases z with q | b
        · exact Quotient.inductionOn q fun d ↦ rfl
        · rfl }
  rw [orbitCount_def, orbitCount_def]
  change Nat.card (dartVert (liftPerm σ)) = Nat.card (dartVert σ) + 2
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- **Face-chord rotation**: inserts `Sum.inr true` immediately after `Sum.inl a` and
`Sum.inr false` immediately after `Sum.inl b` in their respective `ρ`-cycles. -/
def chordRot [DecidableEq D] (ρ : Perm D) (a b : D) : Perm (D ⊕ Bool) :=
  (liftPerm ρ * Equiv.swap (Sum.inl a) (Sum.inr true)) * Equiv.swap (Sum.inl b) (Sum.inr false)

/-- **Vertex-splitting rotation**: cuts the `ρ`-cycle after `a` and `b`, redirecting `Sum.inl a`
via `Sum.inr false` to `Sum.inl (ρ b)` and `Sum.inl b` via `Sum.inr true` to `Sum.inl (ρ a)`. -/
def splitRot [DecidableEq D] (ρ : Perm D) (a b : D) : Perm (D ⊕ Bool) :=
  ((liftPerm ρ * Equiv.swap (Sum.inl a) (Sum.inr false)) *
    Equiv.swap (Sum.inl b) (Sum.inr true)) *
  Equiv.swap (Sum.inr false) (Sum.inr true)

theorem chordRot_inl_left [DecidableEq D] (ρ : Perm D) {a b : D} (hab : a ≠ b) :
    chordRot ρ a b (Sum.inl a) = Sum.inr true := by
  have h1 : (Sum.inl a : D ⊕ Bool) ≠ Sum.inl b := fun h ↦ hab (Sum.inl.inj h)
  rw [chordRot, Perm.mul_apply, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (x := Sum.inl a) h1 (by simp),
    Equiv.swap_apply_left, liftPerm_inr]

theorem chordRot_inr_true [DecidableEq D] (ρ : Perm D) (a b : D) :
    chordRot ρ a b (Sum.inr true) = Sum.inl (ρ a) := by
  rw [chordRot, Perm.mul_apply, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (x := Sum.inr true) (by simp) (by simp),
    Equiv.swap_apply_right, liftPerm_inl]

theorem chordRot_inl_right [DecidableEq D] (ρ : Perm D) (a b : D) :
    chordRot ρ a b (Sum.inl b) = Sum.inr false := by
  rw [chordRot, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (x := Sum.inr false) (by simp) (by simp), liftPerm_inr]

theorem chordRot_inr_false [DecidableEq D] (ρ : Perm D) {a b : D} (hab : a ≠ b) :
    chordRot ρ a b (Sum.inr false) = Sum.inl (ρ b) := by
  have h1 : (Sum.inl b : D ⊕ Bool) ≠ Sum.inl a := fun h ↦ hab (Sum.inl.inj h).symm
  rw [chordRot, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (x := Sum.inl b) h1 (by simp), liftPerm_inl]

theorem chordRot_inl_of_ne [DecidableEq D] (ρ : Perm D) {a b d : D}
    (ha : d ≠ a) (hb : d ≠ b) :
    chordRot ρ a b (Sum.inl d) = Sum.inl (ρ d) := by
  have h1 : (Sum.inl d : D ⊕ Bool) ≠ Sum.inl a := fun h ↦ ha (Sum.inl.inj h)
  have h2 : (Sum.inl d : D ⊕ Bool) ≠ Sum.inl b := fun h ↦ hb (Sum.inl.inj h)
  rw [chordRot, Perm.mul_apply, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (x := Sum.inl d) h2 (by simp),
    Equiv.swap_apply_of_ne_of_ne (x := Sum.inl d) h1 (by simp), liftPerm_inl]

theorem splitRot_inl_left [DecidableEq D] (ρ : Perm D) {a b : D} (hab : a ≠ b) :
    splitRot ρ a b (Sum.inl a) = Sum.inr false := by
  have h1 : (Sum.inl a : D ⊕ Bool) ≠ Sum.inl b := fun h ↦ hab (Sum.inl.inj h)
  rw [splitRot, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (x := Sum.inl a) (by simp) (by simp),
    Equiv.swap_apply_of_ne_of_ne (x := Sum.inl a) h1 (by simp),
    Equiv.swap_apply_left, liftPerm_inr]

theorem splitRot_inr_false [DecidableEq D] (ρ : Perm D) {a b : D} (hab : a ≠ b) :
    splitRot ρ a b (Sum.inr false) = Sum.inl (ρ b) := by
  have h1 : (Sum.inl b : D ⊕ Bool) ≠ Sum.inl a := fun h ↦ hab (Sum.inl.inj h).symm
  rw [splitRot, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (x := Sum.inl b) h1 (by simp), liftPerm_inl]

theorem splitRot_inl_right [DecidableEq D] (ρ : Perm D) (a b : D) :
    splitRot ρ a b (Sum.inl b) = Sum.inr true := by
  rw [splitRot, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (x := Sum.inl b) (by simp) (by simp),
    Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (x := Sum.inr true) (by simp) (by simp), liftPerm_inr]

theorem splitRot_inr_true [DecidableEq D] (ρ : Perm D) (a b : D) :
    splitRot ρ a b (Sum.inr true) = Sum.inl (ρ a) := by
  rw [splitRot, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
    Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (x := Sum.inr false) (by simp) (by simp),
    Equiv.swap_apply_right, liftPerm_inl]

theorem splitRot_inl_of_ne [DecidableEq D] (ρ : Perm D) {a b d : D}
    (ha : d ≠ a) (hb : d ≠ b) :
    splitRot ρ a b (Sum.inl d) = Sum.inl (ρ d) := by
  have h1 : (Sum.inl d : D ⊕ Bool) ≠ Sum.inl a := fun h ↦ ha (Sum.inl.inj h)
  have h2 : (Sum.inl d : D ⊕ Bool) ≠ Sum.inl b := fun h ↦ hb (Sum.inl.inj h)
  rw [splitRot, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (x := Sum.inl d) (by simp) (by simp),
    Equiv.swap_apply_of_ne_of_ne (x := Sum.inl d) h2 (by simp),
    Equiv.swap_apply_of_ne_of_ne (x := Sum.inl d) h1 (by simp), liftPerm_inl]

/-- **Exact Poincaré duality (split → chord)**: the face permutation of a vertex split is the
dual face-chord rotation. -/
theorem splitInv_mul_splitRot [DecidableEq D] (ρ α : Perm D) {a b : D} (hab : a ≠ b) :
    splitInv α * splitRot ρ a b = chordRot (α * ρ) a b := by
  ext x
  rcases x with d | c
  · by_cases hda : d = a
    · subst hda
      rw [Perm.mul_apply, splitRot_inl_left ρ hab, splitInv_inr_false,
        chordRot_inl_left (α * ρ) hab]
    · by_cases hdb : d = b
      · subst hdb
        rw [Perm.mul_apply, splitRot_inl_right ρ a d, splitInv_inr_true,
          chordRot_inl_right (α * ρ) a d]
      · rw [Perm.mul_apply, splitRot_inl_of_ne ρ hda hdb, splitInv_inl,
          chordRot_inl_of_ne (α * ρ) hda hdb, Perm.mul_apply]
  · cases c
    · rw [Perm.mul_apply, splitRot_inr_false ρ hab, splitInv_inl,
        chordRot_inr_false (α * ρ) hab, Perm.mul_apply]
    · rw [Perm.mul_apply, splitRot_inr_true ρ a b, splitInv_inl,
        chordRot_inr_true (α * ρ) a b, Perm.mul_apply]

/-- **Exact Poincaré duality (chord → split)**: the face permutation of a face-chord addition is
the dual vertex-splitting rotation. -/
theorem splitInv_mul_chordRot [DecidableEq D] (ρ α : Perm D) {a b : D} (hab : a ≠ b) :
    splitInv α * chordRot ρ a b = splitRot (α * ρ) a b := by
  ext x
  rcases x with d | c
  · by_cases hda : d = a
    · subst hda
      rw [Perm.mul_apply, chordRot_inl_left ρ hab, splitInv_inr_true,
        splitRot_inl_left (α * ρ) hab]
    · by_cases hdb : d = b
      · subst hdb
        rw [Perm.mul_apply, chordRot_inl_right ρ a d, splitInv_inr_false,
          splitRot_inl_right (α * ρ) a d]
      · rw [Perm.mul_apply, chordRot_inl_of_ne ρ hda hdb, splitInv_inl,
          splitRot_inl_of_ne (α * ρ) hda hdb, Perm.mul_apply]
  · cases c
    · rw [Perm.mul_apply, chordRot_inr_false ρ hab, splitInv_inl,
        splitRot_inr_false (α * ρ) hab, Perm.mul_apply]
    · rw [Perm.mul_apply, chordRot_inr_true ρ a b, splitInv_inl,
        splitRot_inr_true (α * ρ) a b, Perm.mul_apply]

/-- `chordRot ρ a b` preserves the number of vertex cycles (`orbitCount`). -/
theorem orbitCount_chordRot [Finite D] [DecidableEq D] (ρ : Perm D) {a b : D} (hab : a ≠ b) :
    orbitCount (chordRot ρ a b) = orbitCount ρ := by
  let ρ₁ : Perm (D ⊕ Bool) := liftPerm ρ * Equiv.swap (Sum.inl a) (Sum.inr true)
  have h1 : orbitCount ρ₁ + 1 = orbitCount (liftPerm ρ) :=
    orbitCount_mul_swap_add_one_of_not_sameCycle (not_sameCycle_liftPerm_inl_inr ρ a true)
  have hnot2 : ¬ ρ₁.SameCycle (Sum.inl b) (Sum.inr false) := by
    have hfix : ∀ k : ℕ, (ρ₁ ^ k) (Sum.inr false) = Sum.inr false := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, ih]
        change liftPerm ρ (Equiv.swap (Sum.inl a) (Sum.inr true) (Sum.inr false)) = Sum.inr false
        rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), liftPerm_inr]
    intro hsc
    obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp hsc.symm
    rw [hfix k] at hk
    cases hk
  have h2 : orbitCount (chordRot ρ a b) + 1 = orbitCount ρ₁ :=
    orbitCount_mul_swap_add_one_of_not_sameCycle hnot2
  have h0 := orbitCount_liftPerm ρ
  have _ := hab
  omega

/-- `splitRot ρ a b` splits the vertex cycle containing `a` and `b`, increasing `orbitCount` by
`1`. -/
theorem orbitCount_splitRot [Finite D] [DecidableEq D] {ρ : Perm D} {a b : D}
    (hab : a ≠ b) (hsc : ρ.SameCycle a b) :
    orbitCount (splitRot ρ a b) = orbitCount ρ + 1 := by
  let ρ₁ : Perm (D ⊕ Bool) := liftPerm ρ * Equiv.swap (Sum.inl a) (Sum.inr false)
  let ρ₂ : Perm (D ⊕ Bool) := ρ₁ * Equiv.swap (Sum.inl b) (Sum.inr true)
  have h1 : orbitCount ρ₁ + 1 = orbitCount (liftPerm ρ) :=
    orbitCount_mul_swap_add_one_of_not_sameCycle (not_sameCycle_liftPerm_inl_inr ρ a false)
  have hfix_t : ∀ k : ℕ, (ρ₁ ^ k) (Sum.inr true) = Sum.inr true := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih]
      change liftPerm ρ (Equiv.swap (Sum.inl a) (Sum.inr false) (Sum.inr true)) = Sum.inr true
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), liftPerm_inr]
  have hnot2 : ¬ ρ₁.SameCycle (Sum.inl b) (Sum.inr true) := by
    intro hsc'
    obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp hsc'.symm
    rw [hfix_t k] at hk
    cases hk
  have h2 : orbitCount ρ₂ + 1 = orbitCount ρ₁ :=
    orbitCount_mul_swap_add_one_of_not_sameCycle hnot2
  have hsc_in_ρ₁ : ρ₁.SameCycle (Sum.inr false) (Sum.inl b) := by
    have h_ab : (liftPerm ρ).SameCycle (Sum.inl b) (Sum.inl a) :=
      sameCycle_liftPerm_inl_iff.mpr hsc.symm
    exact (sameCycle_mul_swap_of_not_sameCycle (not_sameCycle_liftPerm_inl_inr ρ a false)
      h_ab Perm.SameCycle.rfl).symm
  have hsc_in_ρ₂ : ρ₂.SameCycle (Sum.inr false) (Sum.inr true) :=
    sameCycle_mul_swap_of_not_sameCycle hnot2 hsc_in_ρ₁ Perm.SameCycle.rfl
  have h3 : orbitCount (splitRot ρ a b) = orbitCount ρ₂ + 1 :=
    orbitCount_mul_swap_of_sameCycle (by simp) hsc_in_ρ₂
  have h0 := orbitCount_liftPerm ρ
  have _ := hab
  omega

/-- Vertex splitting preserves `dartEulerChar`
($\Delta V = +1$, $\Delta E = +1$, $\Delta F = 0$). -/
theorem dartEulerChar_split [Fintype D] [DecidableEq D] {ρ α : Perm D}
    (hα : Function.Involutive α) (hα_ne : ∀ d : D, α d ≠ d)
    {a b : D} (hab : a ≠ b) (hsc : ρ.SameCycle a b) :
    dartEulerChar (splitRot ρ a b) (splitInv α) = dartEulerChar ρ α := by
  rw [dartEulerChar_def, dartEulerChar_def, splitInv_mul_splitRot ρ α hab,
    orbitCount_splitRot hab hsc, orbitCount_chordRot (α * ρ) hab,
    involutionEdgeCount_splitInv hα hα_ne]
  omega

/-- Face-chord addition preserves `dartEulerChar` ($\Delta V = 0$, $\Delta E = +1$,
$\Delta F = +1$). -/
theorem dartEulerChar_chord [Fintype D] [DecidableEq D] {ρ α : Perm D}
    (hα : Function.Involutive α) (hα_ne : ∀ d : D, α d ≠ d)
    {a b : D} (hab : a ≠ b) (hsc : (α * ρ).SameCycle a b) :
    dartEulerChar (chordRot ρ a b) (splitInv α) = dartEulerChar ρ α := by
  rw [dartEulerChar_def, dartEulerChar_def, splitInv_mul_chordRot ρ α hab,
    orbitCount_chordRot ρ hab, orbitCount_splitRot hab hsc,
    involutionEdgeCount_splitInv hα hα_ne]
  omega

/-- Two original darts share a `chordRot ρ a b`-cycle iff they share a `ρ`-cycle. -/
theorem sameCycle_chordRot_inl_iff [Finite D] [DecidableEq D] {ρ : Perm D} {a b : D}
    (hab : a ≠ b) (x y : D) :
    (chordRot ρ a b).SameCycle (Sum.inl x) (Sum.inl y) ↔ ρ.SameCycle x y := by
  let τ := chordRot ρ a b
  have hstep : ∀ d : D, τ.SameCycle (Sum.inl d) (Sum.inl (ρ d)) := fun d ↦ by
    by_cases hda : d = a
    · subst hda
      exact ⟨2, by
        change τ (τ (Sum.inl d)) = Sum.inl (ρ d)
        rw [chordRot_inl_left ρ hab, chordRot_inr_true]⟩
    · by_cases hdb : d = b
      · subst hdb
        exact ⟨2, by
          change τ (τ (Sum.inl d)) = Sum.inl (ρ d)
          rw [chordRot_inl_right, chordRot_inr_false ρ hab]⟩
      · exact ⟨1, by rw [zpow_one]; exact chordRot_inl_of_ne ρ hda hdb⟩
  let proj : D ⊕ Bool → D := Sum.elim id (fun c ↦ if c then a else b)
  have hproj_step : ∀ z : D ⊕ Bool, ρ.SameCycle (proj z) (proj (τ z)) := fun z ↦ by
    rcases z with d | c
    · by_cases hda : d = a
      · subst hda; rw [chordRot_inl_left ρ hab]; exact Perm.SameCycle.rfl
      · by_cases hdb : d = b
        · subst hdb; rw [chordRot_inl_right]; exact Perm.SameCycle.rfl
        · rw [chordRot_inl_of_ne ρ hda hdb]; exact ⟨1, rfl⟩
    · cases c
      · rw [chordRot_inr_false ρ hab]; exact ⟨1, rfl⟩
      · rw [chordRot_inr_true]; exact ⟨1, rfl⟩
  constructor
  · intro hsc
    obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp hsc
    have hwalk : ∀ n : ℕ, ρ.SameCycle (proj (Sum.inl x)) (proj ((τ ^ n) (Sum.inl x))) := fun n ↦ by
      induction n with
      | zero => exact Perm.SameCycle.rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        exact ih.trans (hproj_step _)
    have hres := hwalk k
    rw [hk] at hres
    exact hres
  · intro hsc
    obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp hsc
    have hwalk : ∀ n : ℕ, τ.SameCycle (Sum.inl x) (Sum.inl ((ρ ^ n) x)) := fun n ↦ by
      induction n with
      | zero => exact Perm.SameCycle.rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        exact ih.trans (hstep _)
    have hres := hwalk k
    rw [hk] at hres
    exact hres

/-- `Sum.inr true` lies in the `chordRot ρ a b`-cycle of `Sum.inl a`. -/
theorem sameCycle_chordRot_inr_true [DecidableEq D] (ρ : Perm D) {a b : D} (hab : a ≠ b) :
    (chordRot ρ a b).SameCycle (Sum.inl a) (Sum.inr true) :=
  ⟨1, by rw [zpow_one]; exact chordRot_inl_left ρ hab⟩

/-- `Sum.inr false` lies in the `chordRot ρ a b`-cycle of `Sum.inl b`. -/
theorem sameCycle_chordRot_inr_false [DecidableEq D] (ρ : Perm D) (a b : D) :
    (chordRot ρ a b).SameCycle (Sum.inl b) (Sum.inr false) :=
  ⟨1, by rw [zpow_one]; exact chordRot_inl_right ρ a b⟩

/-- Canonical vertex bijection `dartVert ρ ≃ dartVert (chordRot ρ a b)` for face-chord addition. -/
def chordVertEquiv [Finite D] [DecidableEq D] (ρ : Perm D) {a b : D} (hab : a ≠ b) :
    dartVert ρ ≃ dartVert (chordRot ρ a b) where
  toFun := Quotient.lift (fun d ↦ dartVertMk (chordRot ρ a b) (Sum.inl d)) fun _ _ h ↦
    dartVertMk_eq_iff.mpr ((sameCycle_chordRot_inl_iff hab _ _).mpr h)
  invFun := Quotient.lift
    (Sum.elim (dartVertMk ρ) (fun c ↦ if c then dartVertMk ρ a else dartVertMk ρ b))
    fun x y h ↦ by
      let proj : D ⊕ Bool → D := Sum.elim id (fun c ↦ if c then a else b)
      have hsc_proj : ∀ z : D ⊕ Bool, (chordRot ρ a b).SameCycle z (Sum.inl (proj z)) := by
        rintro (d | c)
        · exact Perm.SameCycle.rfl
        · cases c
          · exact (sameCycle_chordRot_inr_false ρ a b).symm
          · exact (sameCycle_chordRot_inr_true ρ hab).symm
      have hxy : (chordRot ρ a b).SameCycle (Sum.inl (proj x)) (Sum.inl (proj y)) :=
        (hsc_proj x).symm.trans (h.trans (hsc_proj y))
      have hρ := (sameCycle_chordRot_inl_iff hab (proj x) (proj y)).mp hxy
      rcases x with dx | cx <;> rcases y with dy | cy
      · exact dartVertMk_eq_iff.mpr hρ
      · cases cy <;> exact dartVertMk_eq_iff.mpr hρ
      · cases cx <;> exact dartVertMk_eq_iff.mpr hρ
      · cases cx <;> cases cy <;> exact dartVertMk_eq_iff.mpr hρ
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun x ↦ by
    rcases x with d | c
    · rfl
    · cases c
      · exact dartVertMk_eq_iff.mpr (sameCycle_chordRot_inr_false ρ a b)
      · exact dartVertMk_eq_iff.mpr (sameCycle_chordRot_inr_true ρ hab)

@[simp]
theorem chordVertEquiv_mk [Finite D] [DecidableEq D] (ρ : Perm D) {a b : D} (hab : a ≠ b)
    (d : D) :
    chordVertEquiv ρ hab (dartVertMk ρ d) = dartVertMk (chordRot ρ a b) (Sum.inl d) := rfl

/-- Adjacency in `dartGraph (chordRot ρ a b) (splitInv α)` is exactly adjacency in
`dartGraph ρ α` together with the single new edge connecting `dartVertMk ρ a` and
`dartVertMk ρ b`. -/
theorem dartGraph_chord_adj_iff [Finite D] [DecidableEq D] {ρ α : Perm D}
    (hα : Function.Involutive α) {a b : D} (hab : a ≠ b) (u v : dartVert ρ) :
    (dartGraph (chordRot ρ a b) (splitInv α)).Adj
        (chordVertEquiv ρ hab u) (chordVertEquiv ρ hab v) ↔
      (dartGraph ρ α).Adj u v ∨
        (u ≠ v ∧ ((u = dartVertMk ρ a ∧ v = dartVertMk ρ b) ∨
          (u = dartVertMk ρ b ∧ v = dartVertMk ρ a))) := by
  rw [dartGraph_adj_iff (splitInv_involutive hα), dartGraph_adj_iff hα]
  constructor
  · rintro ⟨hne', x, hx1, hx2⟩
    have hne : u ≠ v := fun h ↦ hne' (congrArg (chordVertEquiv ρ hab) h)
    rcases x with d | c
    · left
      refine ⟨hne, d, ?_, ?_⟩
      · exact (chordVertEquiv ρ hab).injective hx1
      · exact (chordVertEquiv ρ hab).injective hx2
    · right
      refine ⟨hne, ?_⟩
      cases c
      · right
        have hu : u = dartVertMk ρ b := (chordVertEquiv ρ hab).injective <| by
          rw [chordVertEquiv_mk, ← hx1]
          exact dartVertMk_eq_iff.mpr (sameCycle_chordRot_inr_false ρ a b).symm
        have hv : v = dartVertMk ρ a := (chordVertEquiv ρ hab).injective <| by
          rw [chordVertEquiv_mk, ← hx2, splitInv_inr_false]
          exact dartVertMk_eq_iff.mpr (sameCycle_chordRot_inr_true ρ hab).symm
        exact ⟨hu, hv⟩
      · left
        have hu : u = dartVertMk ρ a := (chordVertEquiv ρ hab).injective <| by
          rw [chordVertEquiv_mk, ← hx1]
          exact dartVertMk_eq_iff.mpr (sameCycle_chordRot_inr_true ρ hab).symm
        have hv : v = dartVertMk ρ b := (chordVertEquiv ρ hab).injective <| by
          rw [chordVertEquiv_mk, ← hx2, splitInv_inr_true]
          exact dartVertMk_eq_iff.mpr (sameCycle_chordRot_inr_false ρ a b).symm
        exact ⟨hu, hv⟩
  · rintro (⟨hne, d, hu, hv⟩ | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · refine ⟨fun h ↦ hne ((chordVertEquiv ρ hab).injective h), Sum.inl d, ?_, ?_⟩
      · rw [← hu]; rfl
      · rw [splitInv_inl, ← hv]; rfl
    · refine ⟨fun h ↦ hne ((chordVertEquiv ρ hab).injective h), Sum.inr true, ?_, ?_⟩
      · exact dartVertMk_eq_iff.mpr (sameCycle_chordRot_inr_true ρ hab).symm
      · rw [splitInv_inr_true]
        exact dartVertMk_eq_iff.mpr (sameCycle_chordRot_inr_false ρ a b).symm
    · refine ⟨fun h ↦ hne ((chordVertEquiv ρ hab).injective h), Sum.inr false, ?_, ?_⟩
      · exact dartVertMk_eq_iff.mpr (sameCycle_chordRot_inr_false ρ a b).symm
      · rw [splitInv_inr_false]
        exact dartVertMk_eq_iff.mpr (sameCycle_chordRot_inr_true ρ hab).symm

/-- `chordRot` preserves pretransitivity of the monodromy group. -/
theorem isPretransitive_chord [DecidableEq D] {ρ α : Perm D}
    (hpre : MulAction.IsPretransitive (Subgroup.closure ({ρ, α} : Set (Perm D))) D)
    {a b : D} (hab : a ≠ b) :
    MulAction.IsPretransitive
      (Subgroup.closure ({chordRot ρ a b, splitInv α} : Set (Perm (D ⊕ Bool)))) (D ⊕ Bool) := by
  let G := Subgroup.closure ({ρ, α} : Set (Perm D))
  let G' := Subgroup.closure ({chordRot ρ a b, splitInv α} : Set (Perm (D ⊕ Bool)))
  have hτ : chordRot ρ a b ∈ G' := Subgroup.subset_closure (by simp)
  have hα' : splitInv α ∈ G' := Subgroup.subset_closure (by simp)
  have hstep_ρ : ∀ d : D, MulAction.orbitRel G' (D ⊕ Bool) (Sum.inl (ρ d)) (Sum.inl d) := by
    intro d
    by_cases hda : d = a
    · subst hda
      refine ⟨⟨chordRot ρ d b * chordRot ρ d b, mul_mem hτ hτ⟩, ?_⟩
      change chordRot ρ d b (chordRot ρ d b (Sum.inl d)) = Sum.inl (ρ d)
      rw [chordRot_inl_left ρ hab, chordRot_inr_true]
    · by_cases hdb : d = b
      · subst hdb
        refine ⟨⟨chordRot ρ a d * chordRot ρ a d, mul_mem hτ hτ⟩, ?_⟩
        change chordRot ρ a d (chordRot ρ a d (Sum.inl d)) = Sum.inl (ρ d)
        rw [chordRot_inl_right, chordRot_inr_false ρ hab]
      · exact ⟨⟨chordRot ρ a b, hτ⟩, chordRot_inl_of_ne ρ hda hdb⟩
  have hstep_α : ∀ d : D, MulAction.orbitRel G' (D ⊕ Bool) (Sum.inl (α d)) (Sum.inl d) :=
    fun d ↦ ⟨⟨splitInv α, hα'⟩, rfl⟩
  have hlift : ∀ g : Perm D, g ∈ G → ∀ d : D,
      MulAction.orbitRel G' (D ⊕ Bool) (Sum.inl (g d)) (Sum.inl d) := by
    intro g hg
    refine Subgroup.closure_induction (p := fun g _ ↦ ∀ d : D,
      MulAction.orbitRel G' (D ⊕ Bool) (Sum.inl (g d)) (Sum.inl d)) ?_ ?_ ?_ ?_ hg
    · intro k hk d
      rcases hk with rfl | rfl
      · exact hstep_ρ d
      · exact hstep_α d
    · intro d; exact (MulAction.orbitRel G' (D ⊕ Bool)).iseqv.refl _
    · intro g₁ g₂ _ _ ih₁ ih₂ d
      exact (MulAction.orbitRel G' (D ⊕ Bool)).iseqv.trans (ih₁ (g₂ d)) (ih₂ d)
    · intro g₁ _ ih d
      have h := ih (g₁⁻¹ d)
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at h
      exact (MulAction.orbitRel G' (D ⊕ Bool)).iseqv.symm h
  have hinl : ∀ x y : D, MulAction.orbitRel G' (D ⊕ Bool) (Sum.inl x) (Sum.inl y) := by
    intro x y
    obtain ⟨⟨g, hg⟩, rfl⟩ := hpre.exists_smul_eq y x
    exact hlift g hg y
  have hinr_t : MulAction.orbitRel G' (D ⊕ Bool) (Sum.inr true) (Sum.inl a) :=
    ⟨⟨chordRot ρ a b, hτ⟩, chordRot_inl_left ρ hab⟩
  have hinr_f : MulAction.orbitRel G' (D ⊕ Bool) (Sum.inr false) (Sum.inl b) :=
    ⟨⟨chordRot ρ a b, hτ⟩, chordRot_inl_right ρ a b⟩
  refine ⟨fun x y ↦ ?_⟩
  have hbase : ∀ z : D ⊕ Bool, MulAction.orbitRel G' (D ⊕ Bool) z (Sum.inl a) := by
    rintro (d | c)
    · exact hinl d a
    · cases c
      · exact (MulAction.orbitRel G' (D ⊕ Bool)).iseqv.trans hinr_f (hinl b a)
      · exact hinr_t
  obtain ⟨g, hg⟩ := (MulAction.orbitRel G' (D ⊕ Bool)).iseqv.trans
    (hbase y) ((MulAction.orbitRel G' (D ⊕ Bool)).iseqv.symm (hbase x))
  exact ⟨g, hg⟩

/-- `splitRot` preserves pretransitivity of the monodromy group. -/
theorem isPretransitive_split [DecidableEq D] {ρ α : Perm D}
    (hpre : MulAction.IsPretransitive (Subgroup.closure ({ρ, α} : Set (Perm D))) D)
    {a b : D} (hab : a ≠ b) :
    MulAction.IsPretransitive
      (Subgroup.closure ({splitRot ρ a b, splitInv α} : Set (Perm (D ⊕ Bool)))) (D ⊕ Bool) := by
  let G := Subgroup.closure ({ρ, α} : Set (Perm D))
  let G' := Subgroup.closure ({splitRot ρ a b, splitInv α} : Set (Perm (D ⊕ Bool)))
  have hτ : splitRot ρ a b ∈ G' := Subgroup.subset_closure (by simp)
  have hα' : splitInv α ∈ G' := Subgroup.subset_closure (by simp)
  have hstep_ρ : ∀ d : D, MulAction.orbitRel G' (D ⊕ Bool) (Sum.inl (ρ d)) (Sum.inl d) := by
    intro d
    by_cases hda : d = a
    · subst hda
      refine ⟨⟨splitRot ρ d b * (splitInv α * splitRot ρ d b),
        mul_mem hτ (mul_mem hα' hτ)⟩, ?_⟩
      change splitRot ρ d b (splitInv α (splitRot ρ d b (Sum.inl d))) = Sum.inl (ρ d)
      rw [splitRot_inl_left ρ hab, splitInv_inr_false, splitRot_inr_true]
    · by_cases hdb : d = b
      · subst hdb
        refine ⟨⟨splitRot ρ a d * (splitInv α * splitRot ρ a d),
          mul_mem hτ (mul_mem hα' hτ)⟩, ?_⟩
        change splitRot ρ a d (splitInv α (splitRot ρ a d (Sum.inl d))) = Sum.inl (ρ d)
        rw [splitRot_inl_right, splitInv_inr_true, splitRot_inr_false ρ hab]
      · exact ⟨⟨splitRot ρ a b, hτ⟩, splitRot_inl_of_ne ρ hda hdb⟩
  have hstep_α : ∀ d : D, MulAction.orbitRel G' (D ⊕ Bool) (Sum.inl (α d)) (Sum.inl d) :=
    fun d ↦ ⟨⟨splitInv α, hα'⟩, rfl⟩
  have hlift : ∀ g : Perm D, g ∈ G → ∀ d : D,
      MulAction.orbitRel G' (D ⊕ Bool) (Sum.inl (g d)) (Sum.inl d) := by
    intro g hg
    refine Subgroup.closure_induction (p := fun g _ ↦ ∀ d : D,
      MulAction.orbitRel G' (D ⊕ Bool) (Sum.inl (g d)) (Sum.inl d)) ?_ ?_ ?_ ?_ hg
    · intro k hk d
      rcases hk with rfl | rfl
      · exact hstep_ρ d
      · exact hstep_α d
    · intro d; exact (MulAction.orbitRel G' (D ⊕ Bool)).iseqv.refl _
    · intro g₁ g₂ _ _ ih₁ ih₂ d
      exact (MulAction.orbitRel G' (D ⊕ Bool)).iseqv.trans (ih₁ (g₂ d)) (ih₂ d)
    · intro g₁ _ ih d
      have h := ih (g₁⁻¹ d)
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at h
      exact (MulAction.orbitRel G' (D ⊕ Bool)).iseqv.symm h
  have hinl : ∀ x y : D, MulAction.orbitRel G' (D ⊕ Bool) (Sum.inl x) (Sum.inl y) := by
    intro x y
    obtain ⟨⟨g, hg⟩, rfl⟩ := hpre.exists_smul_eq y x
    exact hlift g hg y
  have hinr_f : MulAction.orbitRel G' (D ⊕ Bool) (Sum.inr false) (Sum.inl a) :=
    ⟨⟨splitRot ρ a b, hτ⟩, splitRot_inl_left ρ hab⟩
  have hinr_t : MulAction.orbitRel G' (D ⊕ Bool) (Sum.inr true) (Sum.inl b) :=
    ⟨⟨splitRot ρ a b, hτ⟩, splitRot_inl_right ρ a b⟩
  refine ⟨fun x y ↦ ?_⟩
  have hbase : ∀ z : D ⊕ Bool, MulAction.orbitRel G' (D ⊕ Bool) z (Sum.inl a) := by
    rintro (d | c)
    · exact hinl d a
    · cases c
      · exact hinr_f
      · exact (MulAction.orbitRel G' (D ⊕ Bool)).iseqv.trans hinr_t (hinl b a)
  obtain ⟨g, hg⟩ := (MulAction.orbitRel G' (D ⊕ Bool)).iseqv.trans
    (hbase y) ((MulAction.orbitRel G' (D ⊕ Bool)).iseqv.symm (hbase x))
  exact ⟨g, hg⟩

/-- **Exact Cycle Decomposition for Vertex Splitting**: given a cycle `d_0, d_1, ..., d_{k-1}` of
`ρ` (`d_j = (ρ ^ j) d_0`, `k = (permCycleList ρ d_0).length`) and `1 ≤ m < k`, splitting at
`a = d_{m-1}` and `b = d_{k-1}` separates the cycle into two disjoint cycles:
`{inl d_0, ..., inl d_{m-1}, inr false}` and `{inl d_m, ..., inl d_{k-1}, inr true}`, leaving
every other `ρ`-cycle completely untouched. -/
theorem splitRot_cycle_structure [Finite D] [DecidableEq D] (ρ : Perm D) (d₀ : D)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < (permCycleList ρ d₀).length) :
    let k := (permCycleList ρ d₀).length
    let a := (ρ ^ (m - 1)) d₀
    let b := (ρ ^ (k - 1)) d₀
    let τ := splitRot ρ a b
    a ≠ b ∧ ρ.SameCycle a b ∧
    (∀ j < m, τ.SameCycle (Sum.inl ((ρ ^ j) d₀)) (Sum.inr false)) ∧
    (∀ j, m ≤ j → j < k → τ.SameCycle (Sum.inl ((ρ ^ j) d₀)) (Sum.inr true)) ∧
    ¬ τ.SameCycle (Sum.inr false) (Sum.inr true) ∧
    (∀ x : D, ¬ ρ.SameCycle x d₀ →
      ∀ z : D ⊕ Bool, τ.SameCycle (Sum.inl x) z ↔ ∃ y : D, z = Sum.inl y ∧ ρ.SameCycle x y) := by
  intro k a b τ
  have hnodup := permCycleList_nodup ρ d₀
  have hpow_k : (ρ ^ k) d₀ = d₀ := permCycleList_pow_length ρ d₀
  have hinj : ∀ i < k, ∀ j < k, (ρ ^ i) d₀ = (ρ ^ j) d₀ → i = j := by
    intro i hi j hj hEq
    have hget : (permCycleList ρ d₀)[i]'hi = (permCycleList ρ d₀)[j]'hj := by
      simpa using hEq
    have hfin : (⟨i, hi⟩ : Fin (permCycleList ρ d₀).length) = ⟨j, hj⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) hget
    exact congrArg Fin.val hfin
  have hab : a ≠ b := fun hEq ↦ by
    have := hinj (m - 1) (by omega) (k - 1) (by omega) hEq
    omega
  have hsc_d0_a : ρ.SameCycle d₀ a := ⟨(m - 1 : ℕ), by simp [a]⟩
  have hsc_d0_b : ρ.SameCycle d₀ b := ⟨(k - 1 : ℕ), by simp [b]⟩
  have hsc_ab : ρ.SameCycle a b := hsc_d0_a.symm.trans hsc_d0_b
  have hρb : ρ b = d₀ := by
    change ρ ((ρ ^ (k - 1)) d₀) = d₀
    rw [← Perm.mul_apply, ← pow_succ', show k - 1 + 1 = k by omega, hpow_k]
  have hρa : ρ a = (ρ ^ m) d₀ := by
    change ρ ((ρ ^ (m - 1)) d₀) = (ρ ^ m) d₀
    rw [← Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega]
  -- Explicit step equations for τ on the cycle of d₀
  have hstep_A : ∀ j < m - 1, τ (Sum.inl ((ρ ^ j) d₀)) = Sum.inl ((ρ ^ (j + 1)) d₀) := by
    intro j hj
    have hnea : (ρ ^ j) d₀ ≠ a := fun h ↦ by have := hinj j (by omega) (m - 1) (by omega) h; omega
    have hneb : (ρ ^ j) d₀ ≠ b := fun h ↦ by have := hinj j (by omega) (k - 1) (by omega) h; omega
    rw [show τ = splitRot ρ a b from rfl, splitRot_inl_of_ne ρ hnea hneb, pow_succ',
      Perm.mul_apply]
  have hstep_B : ∀ j, m ≤ j → j < k - 1 →
      τ (Sum.inl ((ρ ^ j) d₀)) = Sum.inl ((ρ ^ (j + 1)) d₀) := by
    intro j hj1 hj2
    have hnea : (ρ ^ j) d₀ ≠ a := fun h ↦ by have := hinj j (by omega) (m - 1) (by omega) h; omega
    have hneb : (ρ ^ j) d₀ ≠ b := fun h ↦ by have := hinj j (by omega) (k - 1) (by omega) h; omega
    rw [show τ = splitRot ρ a b from rfl, splitRot_inl_of_ne ρ hnea hneb, pow_succ',
      Perm.mul_apply]
  have hA_reach : ∀ j < m, τ.SameCycle (Sum.inl ((ρ ^ j) d₀)) (Sum.inr false) := by
    have hdown : ∀ t ≤ m - 1,
        τ.SameCycle (Sum.inl ((ρ ^ (m - 1 - t)) d₀)) (Sum.inr false) := by
      intro t ht
      induction t with
      | zero =>
        exact ⟨1, by rw [zpow_one, Nat.sub_zero]; exact splitRot_inl_left ρ hab⟩
      | succ t ih =>
        have hstep := hstep_A (m - 1 - (t + 1)) (by omega)
        have hidx : m - 1 - (t + 1) + 1 = m - 1 - t := by omega
        rw [hidx] at hstep
        have hsc1 : τ.SameCycle (Sum.inl ((ρ ^ (m - 1 - (t + 1))) d₀))
            (Sum.inl ((ρ ^ (m - 1 - t)) d₀)) := ⟨1, by rw [zpow_one]; exact hstep⟩
        exact hsc1.trans (ih (by omega))
    intro j hj
    have := hdown (m - 1 - j) (by omega)
    rwa [show m - 1 - (m - 1 - j) = j by omega] at this
  have hB_reach : ∀ j, m ≤ j → j < k → τ.SameCycle (Sum.inl ((ρ ^ j) d₀)) (Sum.inr true) := by
    have hdown : ∀ t ≤ k - 1 - m,
        τ.SameCycle (Sum.inl ((ρ ^ (k - 1 - t)) d₀)) (Sum.inr true) := by
      intro t ht
      induction t with
      | zero =>
        exact ⟨1, by rw [zpow_one, Nat.sub_zero]; exact splitRot_inl_right ρ a b⟩
      | succ t ih =>
        have hstep := hstep_B (k - 1 - (t + 1)) (by omega) (by omega)
        have hidx : k - 1 - (t + 1) + 1 = k - 1 - t := by omega
        rw [hidx] at hstep
        have hsc1 : τ.SameCycle (Sum.inl ((ρ ^ (k - 1 - (t + 1))) d₀))
            (Sum.inl ((ρ ^ (k - 1 - t)) d₀)) := ⟨1, by rw [zpow_one]; exact hstep⟩
        exact hsc1.trans (ih (by omega))
    intro j hj1 hj2
    have := hdown (k - 1 - j) (by omega)
    rwa [show k - 1 - (k - 1 - j) = j by omega] at this
  -- Invariant set S_A = {inr false} ∪ {inl ((ρ ^ j) d₀) | j < m} is τ-closed
  let SA : Set (D ⊕ Bool) := {z | z = Sum.inr false ∨ ∃ j < m, z = Sum.inl ((ρ ^ j) d₀)}
  have hSA_closed : ∀ z ∈ SA, τ z ∈ SA := by
    intro z hz
    rcases hz with rfl | ⟨j, hj, rfl⟩
    · right
      refine ⟨0, by omega, ?_⟩
      change splitRot ρ a b (Sum.inr false) = Sum.inl d₀
      rw [splitRot_inr_false ρ hab, hρb]
    · by_cases hlast : j = m - 1
      · left; subst hlast; exact splitRot_inl_left ρ hab
      · right; exact ⟨j + 1, by omega, hstep_A j (by omega)⟩
  have hSA_pow : ∀ n : ℕ, (τ ^ n) (Sum.inr false) ∈ SA := fun n ↦ by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hSA_closed _ ih
  have hdisj_ft : ¬ τ.SameCycle (Sum.inr false) (Sum.inr true) := by
    intro hsc
    obtain ⟨n, hn⟩ := sameCycle_iff_exists_nat_pow.mp hsc
    have hmem := hSA_pow n
    rw [hn] at hmem
    rcases hmem with h | ⟨_, _, h⟩ <;> cases h
  have hout : ∀ x : D, ¬ ρ.SameCycle x d₀ →
      ∀ z : D ⊕ Bool, τ.SameCycle (Sum.inl x) z ↔ ∃ y : D, z = Sum.inl y ∧ ρ.SameCycle x y := by
    intro x hx z
    have hstep_out : ∀ y : D, ρ.SameCycle x y → τ (Sum.inl y) = Sum.inl (ρ y) := by
      intro y hxy
      have hnea : y ≠ a := fun hEq ↦ hx (hxy.trans (hEq ▸ hsc_d0_a.symm))
      have hneb : y ≠ b := fun hEq ↦ hx (hxy.trans (hEq ▸ hsc_d0_b.symm))
      exact splitRot_inl_of_ne ρ hnea hneb
    have hpow_out : ∀ n : ℕ, (τ ^ n) (Sum.inl x) = Sum.inl ((ρ ^ n) x) := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, ih, hstep_out _ ⟨n, by simp⟩, pow_succ', Perm.mul_apply]
    constructor
    · intro hsc
      obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hsc
      exact ⟨(ρ ^ n) x, hpow_out n, ⟨n, by simp⟩⟩
    · rintro ⟨y, rfl, hxy⟩
      obtain ⟨n, rfl⟩ := sameCycle_iff_exists_nat_pow.mp hxy
      exact ⟨n, by rw [zpow_natCast, hpow_out n]⟩
  exact ⟨hab, hsc_ab, hA_reach, hB_reach, hdisj_ft, hout⟩

end RibbonSurgery

section PolyhedralAddChord

open Equiv Equiv.Perm TauCeti

/-- **Face-Chord Addition on a `PolyhedralMap`**: given two darts `a, b` on the same face of `M`
belonging to distinct non-adjacent vertices, adding the chord connecting `M.vertOf a` and
`M.vertOf b` inside `M.faceOf a` yields a new `PolyhedralMap (D ⊕ Bool)` whose $1$-skeleton is
`M.graph` with that single edge added. -/
def PolyhedralMap.addFaceChord {D : Type} [Fintype D] [DecidableEq D]
    (M : PolyhedralMap D) (a b : D)
    (hface : M.faceOf a = M.faceOf b)
    (hvert : M.vertOf a ≠ M.vertOf b)
    (hnadj : ¬ M.graph.Adj (M.vertOf a) (M.vertOf b)) :
    PolyhedralMap (D ⊕ Bool) where
  rot := chordRot M.rot a b
  inv := splitInv M.inv
  inv_involutive := splitInv_involutive M.inv_involutive
  inv_ne_self := splitInv_ne_self M.inv_ne_self
  pretransitive := isPretransitive_chord M.pretransitive (fun h ↦ hvert (congrArg M.vertOf h))
  eulerChar_eq_two := by
    have hab : a ≠ b := fun h ↦ hvert (congrArg M.vertOf h)
    have hsc : (M.inv * M.rot).SameCycle a b := M.faceOf_eq_iff.mp hface
    rw [dartEulerChar_chord M.inv_involutive M.inv_ne_self hab hsc, M.eulerChar_eq_two]
  no_loops := by
    have hab : a ≠ b := fun h ↦ hvert (congrArg M.vertOf h)
    rintro (d | c) hsc
    · rw [splitInv_inl] at hsc
      exact M.no_loops d ((sameCycle_chordRot_inl_iff hab d (M.inv d)).mp hsc)
    · cases c
      · rw [splitInv_inr_false] at hsc
        have hba := (sameCycle_chordRot_inr_false M.rot a b).trans
          (hsc.trans (sameCycle_chordRot_inr_true M.rot hab).symm)
        exact hvert (M.vertOf_eq_iff.mpr ((sameCycle_chordRot_inl_iff hab b a).mp hba)).symm
      · rw [splitInv_inr_true] at hsc
        have hab' := (sameCycle_chordRot_inr_true M.rot hab).trans
          (hsc.trans (sameCycle_chordRot_inr_false M.rot a b).symm)
        exact hvert (M.vertOf_eq_iff.mpr ((sameCycle_chordRot_inl_iff hab a b).mp hab'))
  no_parallel := by
    have hab : a ≠ b := fun h ↦ hvert (congrArg M.vertOf h)
    have hproj_ne : ∀ d : D, ¬ (M.vertOf d = M.vertOf a ∧ M.vertOf (M.inv d) = M.vertOf b) :=
      fun d ⟨h1, h2⟩ ↦ hnadj (M.graph_adj_iff.mpr ⟨hvert, d, h1, h2⟩)
    have hproj_ne' : ∀ d : D, ¬ (M.vertOf d = M.vertOf b ∧ M.vertOf (M.inv d) = M.vertOf a) :=
      fun d ⟨h1, h2⟩ ↦ hnadj (M.graph_adj_iff.mpr ⟨hvert, M.inv d, h2, by rwa [M.inv_inv]⟩)
    rintro (d₁ | c₁) (d₂ | c₂) h1 h2
    · exact congrArg Sum.inl (M.no_parallel d₁ d₂
        ((sameCycle_chordRot_inl_iff hab d₁ d₂).mp h1)
        ((sameCycle_chordRot_inl_iff hab (M.inv d₁) (M.inv d₂)).mp h2))
    · exfalso
      cases c₂
      · have h1' := (sameCycle_chordRot_inl_iff hab d₁ b).mp
          (h1.trans (sameCycle_chordRot_inr_false M.rot a b).symm)
        have h2' := (sameCycle_chordRot_inl_iff hab (M.inv d₁) a).mp
          (h2.trans (sameCycle_chordRot_inr_true M.rot hab).symm)
        exact hproj_ne' d₁ ⟨M.vertOf_eq_iff.mpr h1', M.vertOf_eq_iff.mpr h2'⟩
      · have h1' := (sameCycle_chordRot_inl_iff hab d₁ a).mp
          (h1.trans (sameCycle_chordRot_inr_true M.rot hab).symm)
        have h2' := (sameCycle_chordRot_inl_iff hab (M.inv d₁) b).mp
          (h2.trans (sameCycle_chordRot_inr_false M.rot a b).symm)
        exact hproj_ne d₁ ⟨M.vertOf_eq_iff.mpr h1', M.vertOf_eq_iff.mpr h2'⟩
    · exfalso
      cases c₁
      · have h1' := (sameCycle_chordRot_inl_iff hab d₂ b).mp
          (h1.symm.trans (sameCycle_chordRot_inr_false M.rot a b).symm)
        have h2' := (sameCycle_chordRot_inl_iff hab (M.inv d₂) a).mp
          (h2.symm.trans (sameCycle_chordRot_inr_true M.rot hab).symm)
        exact hproj_ne' d₂ ⟨M.vertOf_eq_iff.mpr h1', M.vertOf_eq_iff.mpr h2'⟩
      · have h1' := (sameCycle_chordRot_inl_iff hab d₂ a).mp
          (h1.symm.trans (sameCycle_chordRot_inr_true M.rot hab).symm)
        have h2' := (sameCycle_chordRot_inl_iff hab (M.inv d₂) b).mp
          (h2.symm.trans (sameCycle_chordRot_inr_false M.rot a b).symm)
        exact hproj_ne d₂ ⟨M.vertOf_eq_iff.mpr h1', M.vertOf_eq_iff.mpr h2'⟩
    · cases c₁ <;> cases c₂
      · rfl
      · exfalso
        have hba := (sameCycle_chordRot_inr_false M.rot a b).trans
          (h1.trans (sameCycle_chordRot_inr_true M.rot hab).symm)
        exact hvert (M.vertOf_eq_iff.mpr ((sameCycle_chordRot_inl_iff hab b a).mp hba)).symm
      · exfalso
        have hab' := (sameCycle_chordRot_inr_true M.rot hab).trans
          (h1.trans (sameCycle_chordRot_inr_false M.rot a b).symm)
        exact hvert (M.vertOf_eq_iff.mpr ((sameCycle_chordRot_inl_iff hab a b).mp hab'))
      · rfl
  vertexConnected_three := by
    have hab : a ≠ b := fun h ↦ hvert (congrArg M.vertOf h)
    let e := chordVertEquiv M.rot hab
    let G₁ : SimpleGraph (dartVert (chordRot M.rot a b)) := M.graph.map e
    have hiso : M.graph ≃g G₁ := Iso.map e M.graph
    have hconn₁ : G₁.IsVertexConnected 3 := hiso.isVertexConnected_iff.mpr M.vertexConnected_three
    have hle : G₁ ≤ dartGraph (chordRot M.rot a b) (splitInv M.inv) := by
      intro x y hxy
      obtain ⟨_, u, v, huv, rfl, rfl⟩ := hxy
      exact (dartGraph_chord_adj_iff M.inv_involutive hab u v).mpr (Or.inl huv)
    exact IsVertexConnected.mono hle hconn₁

end PolyhedralAddChord

end SimpleGraph
