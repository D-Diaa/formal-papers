module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.WLOG

/-!
# Belavin–Drinfeld Triples, Adjoints, Conjugates, and Aperiodicity

This module develops the finite combinatorial theory of Belavin–Drinfeld triples and aperiodic
pairs for root systems, together with the Cremmer–Gervais family on type $A_{n-1}$:

1. Abstract Belavin–Drinfeld triples `LieAlgebra.BelavinDrinfeld.BDTriple`, isometries
   (`BDTriple.IsIsometry`), partial `Option` evaluation (`BDTriple.applyOpt`), inverse maps
   (`BDTriple.invFun`), adjoint triples (`BDTriple.adjoint`), longest-Weyl-involution conjugates
   (`BDTriple.w0Conj`), and the aperiodicity iteration (`BDTriple.aperiodicityStep`,
   `BDTriple.aperiodicityIter`, `BDTriple.IsAperiodicPair`).
2. The Cremmer–Gervais Belavin–Drinfeld triple `cremmerGervaisBDTriple n` on `Fin (n - 1)`,
   showing that its `Fin.rev`-conjugate equals its adjoint (`cremmerGervais_w0Conj_eq_adjoint`),
   that `(CG, CG^{w₀})` fails aperiodicity for `n ≥ 3` (`not_isAperiodic_cremmerGervais_w0Conj`),
   and that the diagonal pair `(CG, CG)` is always aperiodic (`isAperiodic_cremmerGervais_self`).
3. Isometry against the type $A_{n-1}$ Cartan pairing `slCartanPairing`
   (`cremmerGervaisBDTriple_isIsometry`) and positive/negative `n = 4` witnesses
   (`nonIsometryBDTriple4`, `not_isIsometry_nonIsometryBDTriple4`,
   `cremmerGervais_n4_witnesses`).

## Main declarations

* `LieAlgebra.BelavinDrinfeld.BDTriple`, `BDTriple.IsIsometry`, `BDTriple.applyOpt`,
  `BDTriple.invFun`, `BDTriple.adjoint`, `BDTriple.adjoint_adjoint`, `BDTriple.w0Conj`,
  `BDTriple.aperiodicityStep`, `BDTriple.aperiodicityIter`, `BDTriple.IsAperiodicPair`.
* `LieAlgebra.BelavinDrinfeld.cremmerGervaisBDTriple`,
  `cremmerGervais_w0Conj_eq_adjoint`, `not_isAperiodic_cremmerGervais_w0Conj`,
  `isAperiodic_cremmerGervais_self`.
* `LieAlgebra.BelavinDrinfeld.slCartanPairing`, `cremmerGervaisBDTriple_isIsometry`,
  `nonIsometryBDTriple4`, `not_isIsometry_nonIsometryBDTriple4`, `cremmerGervais_n4_witnesses`.
-/

public section

namespace LieAlgebra.BelavinDrinfeld

section BDTriples

/-- A Belavin–Drinfeld triple `(Γ₁, Γ₂, γ)` on a root/node index type `α`, consisting of
two finite subsets `Γ₁, Γ₂ : Finset α` and a bijection `γ : Γ₁ → Γ₂` that is nilpotent in the
sense that every element of `Γ₁` eventually leaves `Γ₁` under positive iterates of `γ`. -/
@[ext]
structure BDTriple (α : Type*) where
  /-- Source subset of simple nodes. -/
  Γ₁ : Finset α
  /-- Target subset of simple nodes. -/
  Γ₂ : Finset α
  /-- Underlying node map extending `γ : Γ₁ → Γ₂`. -/
  toFun : α → α
  /-- `toFun` maps `Γ₁` into `Γ₂`. -/
  mapsTo : ∀ a ∈ Γ₁, toFun a ∈ Γ₂
  /-- `toFun` is injective on `Γ₁`. -/
  injOn : Set.InjOn toFun Γ₁
  /-- `toFun` is surjective from `Γ₁` onto `Γ₂`. -/
  surjOn : Set.SurjOn toFun Γ₁ Γ₂
  /-- Every node in `Γ₁` leaves `Γ₁` after finitely many positive iterates of `toFun`. -/
  nilpotent : ∀ a ∈ Γ₁, ∃ m : ℕ, 0 < m ∧ toFun^[m] a ∉ Γ₁

/-- A Belavin–Drinfeld triple `T` is an isometry for a pairing `pairing : α → α → 𝕜` if it
preserves `pairing` on `T.Γ₁`. -/
def BDTriple.IsIsometry {α 𝕜 : Type*} (pairing : α → α → 𝕜) (T : BDTriple α) : Prop :=
  ∀ a ∈ T.Γ₁, ∀ b ∈ T.Γ₁, pairing (T.toFun a) (T.toFun b) = pairing a b

/-- Definitional unfolding of `BDTriple.IsIsometry`. -/
theorem BDTriple.isIsometry_def {α 𝕜 : Type*} (pairing : α → α → 𝕜) (T : BDTriple α) :
    T.IsIsometry pairing =
      (∀ a ∈ T.Γ₁, ∀ b ∈ T.Γ₁, pairing (T.toFun a) (T.toFun b) = pairing a b) := by rfl

@[simp, grind =]
theorem BDTriple.isIsometry_iff {α 𝕜 : Type*} (pairing : α → α → 𝕜) (T : BDTriple α) :
    T.IsIsometry pairing ↔
      ∀ a ∈ T.Γ₁, ∀ b ∈ T.Γ₁, pairing (T.toFun a) (T.toFun b) = pairing a b := by rfl

/-- Partial application of a Belavin–Drinfeld triple `T` as an `Option α` map supported on
`T.Γ₁`. -/
def BDTriple.applyOpt {α : Type*} [DecidableEq α] (T : BDTriple α) (a : α) : Option α :=
  if a ∈ T.Γ₁ then some (T.toFun a) else none

/-- Definitional expansion of `BDTriple.applyOpt`. -/
theorem BDTriple.applyOpt_def {α : Type*} [DecidableEq α] (T : BDTriple α) (a : α) :
    T.applyOpt a = if a ∈ T.Γ₁ then some (T.toFun a) else none := by rfl

@[simp, grind =]
theorem BDTriple.applyOpt_apply {α : Type*} [DecidableEq α] (T : BDTriple α) (a : α) :
    T.applyOpt a = if a ∈ T.Γ₁ then some (T.toFun a) else none := by rfl

/-- Every node in the target `T.Γ₂` of a Belavin–Drinfeld triple `T` has a unique preimage in
`T.Γ₁`. -/
theorem BDTriple.existsUnique_preimage_mem {α : Type*} (T : BDTriple α) {b : α} (hb : b ∈ T.Γ₂) :
    ∃! a, a ∈ T.Γ₁ ∧ T.toFun a = b := by
  obtain ⟨a, ha₁, ha₂⟩ := T.surjOn hb
  exact ⟨a, ⟨ha₁, ha₂⟩, fun x ⟨hx₁, hx₂⟩ ↦ T.injOn hx₁ ha₁ (hx₂.trans ha₂.symm)⟩

/-- Inverse node map `γ⁻¹ : α → α` of a Belavin–Drinfeld triple `T`, mapping `b ∈ T.Γ₂` to its
unique preimage in `T.Γ₁` and fixing elements outside `T.Γ₂`. -/
def BDTriple.invFun {α : Type*} [DecidableEq α] (T : BDTriple α) (b : α) : α :=
  if hb : b ∈ T.Γ₂ then
    Finset.choose (fun a ↦ T.toFun a = b) T.Γ₁ (T.existsUnique_preimage_mem hb)
  else b

/-- Definitional expansion of `BDTriple.invFun`. -/
theorem BDTriple.invFun_def {α : Type*} [DecidableEq α] (T : BDTriple α) (b : α) :
    T.invFun b =
      if hb : b ∈ T.Γ₂ then
        Finset.choose (fun a ↦ T.toFun a = b) T.Γ₁ (T.existsUnique_preimage_mem hb)
      else b := by rfl

private lemma invFun_mem {α : Type*} [DecidableEq α] (T : BDTriple α)
    {b : α} (hb : b ∈ T.Γ₂) : T.invFun b ∈ T.Γ₁ := by
  rw [BDTriple.invFun_def, dite_eq_left_of_eq_true (eq_true hb)]
  exact Finset.choose_mem _ T.Γ₁ _

private lemma toFun_invFun {α : Type*} [DecidableEq α] (T : BDTriple α)
    {b : α} (hb : b ∈ T.Γ₂) : T.toFun (T.invFun b) = b := by
  rw [BDTriple.invFun_def, dite_eq_left_of_eq_true (eq_true hb)]
  exact Finset.choose_property (fun a ↦ T.toFun a = b) T.Γ₁ (T.existsUnique_preimage_mem hb)

private lemma invFun_of_not_mem {α : Type*} [DecidableEq α] (T : BDTriple α)
    {b : α} (hb : b ∉ T.Γ₂) : T.invFun b = b := by
  rw [BDTriple.invFun_def, dite_eq_right_of_eq_false (eq_false hb)]

private lemma invFun_toFun {α : Type*} [DecidableEq α] (T : BDTriple α)
    {a : α} (ha : a ∈ T.Γ₁) : T.invFun (T.toFun a) = a := by
  have hb : T.toFun a ∈ T.Γ₂ := T.mapsTo a ha
  exact T.injOn (invFun_mem T hb) ha (toFun_invFun T hb)

private lemma invFun_nilpotent {α : Type*} [DecidableEq α] (T : BDTriple α) :
    ∀ b ∈ T.Γ₂, ∃ m : ℕ, 0 < m ∧ T.invFun^[m] b ∉ T.Γ₂ := by
  intro b hb
  by_contra hstay
  push Not at hstay
  have hmem : ∀ m : ℕ, T.invFun^[m] b ∈ T.Γ₂ := by
    intro m
    cases m with
    | zero => exact hb
    | succ k => exact hstay (k + 1) (Nat.succ_pos k)
  have hnotinj : ¬ Set.InjOn (fun k : ℕ ↦ T.invFun^[k] b)
      (Finset.range (T.Γ₂.card + 1) : Set ℕ) := by
    intro hinj
    have hcard : (Finset.range (T.Γ₂.card + 1)).card ≤ T.Γ₂.card :=
      Finset.card_le_card_of_injOn (fun k ↦ T.invFun^[k] b)
        (fun k _ ↦ hmem k) hinj
    rw [Finset.card_range] at hcard
    omega
  simp only [Set.InjOn, Finset.mem_coe, Finset.mem_range, not_forall] at hnotinj
  rcases hnotinj with ⟨i, hi, j, hj, heq, hne⟩
  wlog hij : i < j generalizing i j
  · exact this j hj i hi heq.symm (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm hne))
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
  have hstep : ∀ (k : ℕ) (x : α), (∀ r < k, T.invFun^[r] x ∈ T.Γ₂) →
      T.toFun^[k] (T.invFun^[k] x) = x := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro x hk
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        toFun_invFun T (by simpa using hk k (Nat.lt_succ_self k)),
        ih x (fun r hr ↦ hk r (Nat.lt_succ_of_lt hr))]
  have ha_mem : ∀ r : ℕ, 1 ≤ r → T.invFun^[i + r] b ∈ T.Γ₁ := by
    intro r hr
    obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + 1 := ⟨r - 1, by omega⟩
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact invFun_mem T (hmem (i + s))
  have ha₀ : T.invFun^[i] b ∈ T.Γ₁ := by
    have h1 := ha_mem (d + 1) (Nat.succ_pos d)
    rwa [← heq] at h1
  have hcycle : T.toFun^[d + 1] (T.invFun^[i] b) = T.invFun^[i] b := by
    have h1 := hstep (d + 1) (T.invFun^[i] b) fun r _ ↦ by
      rw [← Function.iterate_add_apply]
      exact hmem (r + i)
    rwa [← Function.iterate_add_apply, Nat.add_comm (d + 1) i, ← heq] at h1
  have hper : ∀ q : ℕ, T.toFun^[q * (d + 1)] (T.invFun^[i] b) = T.invFun^[i] b := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hcycle, ih]
  have hsmall : ∀ k : ℕ, k < d + 1 → T.toFun^[k] (T.invFun^[i] b) ∈ T.Γ₁ := by
    intro k hk
    have h1 : T.invFun^[i] b = T.invFun^[k] (T.invFun^[i + (d + 1 - k)] b) := by
      rw [← Function.iterate_add_apply, show k + (i + (d + 1 - k)) = i + (d + 1) by omega]
      exact heq
    have h2 : T.toFun^[k] (T.invFun^[k] (T.invFun^[i + (d + 1 - k)] b)) =
        T.invFun^[i + (d + 1 - k)] b :=
      hstep k _ fun r _ ↦ by
        rw [← Function.iterate_add_apply]
        exact hmem (r + (i + (d + 1 - k)))
    rw [h1, h2]
    exact ha_mem (d + 1 - k) (by omega)
  obtain ⟨m, _, hm⟩ := T.nilpotent _ ha₀
  have hmod : T.toFun^[m] (T.invFun^[i] b) = T.toFun^[m % (d + 1)] (T.invFun^[i] b) := by
    conv_lhs => rw [← Nat.div_add_mod m (d + 1), Nat.add_comm, Function.iterate_add_apply,
      Nat.mul_comm, hper (m / (d + 1))]
  rw [hmod] at hm
  exact hm (hsmall (m % (d + 1)) (Nat.mod_lt m (Nat.succ_pos d)))

/-- The adjoint Belavin–Drinfeld triple `T^* = (Γ₂, Γ₁, γ⁻¹)`, fixing elements outside
`T.Γ₂`. -/
def BDTriple.adjoint {α : Type*} [DecidableEq α] (T : BDTriple α) : BDTriple α where
  Γ₁ := T.Γ₂
  Γ₂ := T.Γ₁
  toFun := T.invFun
  mapsTo _ hb := invFun_mem T hb
  injOn x hx y hy hxy := by
    rw [← toFun_invFun T hx, ← toFun_invFun T hy, hxy]
  surjOn a ha := ⟨T.toFun a, T.mapsTo a ha, invFun_toFun T ha⟩
  nilpotent := invFun_nilpotent T

@[simp, grind =]
theorem BDTriple.adjoint_Γ₁ {α : Type*} [DecidableEq α] (T : BDTriple α) :
    T.adjoint.Γ₁ = T.Γ₂ := by rfl

@[simp, grind =]
theorem BDTriple.adjoint_Γ₂ {α : Type*} [DecidableEq α] (T : BDTriple α) :
    T.adjoint.Γ₂ = T.Γ₁ := by rfl

/-- Equality of the underlying map `T.adjoint.toFun` with `T.invFun`. -/
theorem BDTriple.adjoint_toFun_eq {α : Type*} [DecidableEq α] (T : BDTriple α) :
    T.adjoint.toFun = T.invFun := by rfl

/-- Explicit `dite` formula for `T.adjoint.toFun` in terms of `Finset.choose`. -/
theorem BDTriple.adjoint_toFun_eq_ite {α : Type*} [DecidableEq α] (T : BDTriple α) (b : α) :
    T.adjoint.toFun b =
      if hb : b ∈ T.Γ₂ then
        Finset.choose (fun a ↦ T.toFun a = b) T.Γ₁ (T.existsUnique_preimage_mem hb)
      else b := by rfl

/-- Definitional expansion of `BDTriple.adjoint`. -/
theorem BDTriple.adjoint_def {α : Type*} [DecidableEq α] (T : BDTriple α) :
    T.adjoint =
      { Γ₁ := T.Γ₂, Γ₂ := T.Γ₁, toFun := T.invFun
        mapsTo := T.adjoint_Γ₁ ▸ T.adjoint_Γ₂ ▸ T.adjoint_toFun_eq ▸ T.adjoint.mapsTo
        injOn := T.adjoint_Γ₁ ▸ T.adjoint_toFun_eq ▸ T.adjoint.injOn
        surjOn := T.adjoint_Γ₁ ▸ T.adjoint_Γ₂ ▸ T.adjoint_toFun_eq ▸ T.adjoint.surjOn
        nilpotent := T.adjoint_Γ₁ ▸ T.adjoint_toFun_eq ▸ T.adjoint.nilpotent } := by
  ext <;> rfl

@[simp, grind =]
theorem BDTriple.toFun_adjoint {α : Type*} [DecidableEq α] (T : BDTriple α)
    {b : α} (hb : b ∈ T.Γ₂) : T.toFun (T.adjoint.toFun b) = b :=
  toFun_invFun T hb

@[simp, grind =]
theorem BDTriple.adjoint_toFun {α : Type*} [DecidableEq α] (T : BDTriple α)
    {a : α} (ha : a ∈ T.Γ₁) : T.adjoint.toFun (T.toFun a) = a :=
  invFun_toFun T ha

@[simp]
theorem BDTriple.adjoint_toFun_mem {α : Type*} [DecidableEq α] (T : BDTriple α)
    {b : α} (hb : b ∈ T.Γ₂) : T.adjoint.toFun b ∈ T.Γ₁ :=
  invFun_mem T hb

@[simp, grind =]
theorem BDTriple.adjoint_toFun_of_not_mem {α : Type*} [DecidableEq α] (T : BDTriple α)
    {b : α} (hb : b ∉ T.Γ₂) : T.adjoint.toFun b = b :=
  invFun_of_not_mem T hb

/-- On `T.Γ₁`, the double adjoint `T.adjoint.adjoint.toFun` agrees with `T.toFun`. -/
theorem BDTriple.adjoint_adjoint_toFun {α : Type*} [DecidableEq α] (T : BDTriple α)
    {a : α} (ha : a ∈ T.Γ₁) : T.adjoint.adjoint.toFun a = T.toFun a := by
  have ha₂ : a ∈ T.adjoint.Γ₂ := by rwa [BDTriple.adjoint_Γ₂]
  have h1 : T.adjoint.adjoint.toFun a ∈ T.adjoint.Γ₁ := T.adjoint.adjoint_toFun_mem ha₂
  have h2 : T.toFun a ∈ T.adjoint.Γ₁ := by rw [BDTriple.adjoint_Γ₁]; exact T.mapsTo a ha
  exact T.adjoint.injOn h1 h2 ((T.adjoint.toFun_adjoint ha₂).trans (T.adjoint_toFun ha).symm)

/-- Outside `T.Γ₁`, the double adjoint `T.adjoint.adjoint.toFun` fixes elements. -/
theorem BDTriple.adjoint_adjoint_toFun_of_not_mem {α : Type*} [DecidableEq α] (T : BDTriple α)
    {a : α} (ha : a ∉ T.Γ₁) : T.adjoint.adjoint.toFun a = a :=
  T.adjoint.adjoint_toFun_of_not_mem (by rwa [BDTriple.adjoint_Γ₂])

/-- The double adjoint `T.adjoint.adjoint` equals `T` whenever `T.toFun` fixes elements outside
`T.Γ₁`. -/
theorem BDTriple.adjoint_adjoint {α : Type*} [DecidableEq α] (T : BDTriple α)
    (hfix : ∀ a ∉ T.Γ₁, T.toFun a = a) : T.adjoint.adjoint = T := by
  ext a
  · rfl
  · rfl
  · by_cases ha : a ∈ T.Γ₁
    · exact T.adjoint_adjoint_toFun ha
    · rw [T.adjoint_adjoint_toFun_of_not_mem ha, hfix a ha]

/-- Taking the adjoint three times always collapses: `T.adjoint.adjoint.adjoint = T.adjoint`. -/
theorem BDTriple.adjoint_adjoint_adjoint {α : Type*} [DecidableEq α] (T : BDTriple α) :
    T.adjoint.adjoint.adjoint = T.adjoint :=
  T.adjoint.adjoint_adjoint fun _ hb ↦ T.adjoint_toFun_of_not_mem hb

private lemma w0Conj_iterate {α : Type*} (negW0 : α → α) (hinv : Function.Involutive negW0)
    (f : α → α) (m : ℕ) (a : α) :
    (fun x ↦ negW0 (f (negW0 x)))^[m] a = negW0 (f^[m] (negW0 a)) := by
  induction m generalizing a with
  | zero => simp [hinv a]
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hinv]

/-- Conjugation `T^{w₀}` of a Belavin–Drinfeld triple `T` by the longest Weyl involution
`-w₀`. -/
def BDTriple.w0Conj {α : Type*} [DecidableEq α] (negW0 : α → α)
    (hinv : Function.Involutive negW0) (T : BDTriple α) : BDTriple α where
  Γ₁ := T.Γ₁.image negW0
  Γ₂ := T.Γ₂.image negW0
  toFun a := negW0 (T.toFun (negW0 a))
  mapsTo a ha := by
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rw [hinv x]
    exact Finset.mem_image_of_mem _ (T.mapsTo x hx)
  injOn x hx y hy hxy := by
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    dsimp only at hxy
    rw [hinv a, hinv b] at hxy
    have hab := T.injOn ha hb (hinv.injective hxy)
    rw [hab]
  surjOn b hb := by
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    obtain ⟨x, hx₁, hx₂⟩ := T.surjOn hy
    refine ⟨negW0 x, Finset.mem_image_of_mem _ hx₁, ?_⟩
    dsimp only
    rw [hinv x, hx₂]
  nilpotent a ha := by
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    obtain ⟨m, hmpos, hm⟩ := T.nilpotent x hx
    refine ⟨m, hmpos, fun hmem ↦ ?_⟩
    rw [w0Conj_iterate negW0 hinv T.toFun m (negW0 x), hinv x] at hmem
    rcases Finset.mem_image.mp hmem with ⟨z, hz, hzx⟩
    have heq := hinv.injective hzx
    exact hm (heq ▸ hz)

@[simp, grind =]
theorem BDTriple.w0Conj_Γ₁ {α : Type*} [DecidableEq α] (negW0 : α → α)
    (hinv : Function.Involutive negW0) (T : BDTriple α) :
    (T.w0Conj negW0 hinv).Γ₁ = T.Γ₁.image negW0 := by rfl

@[simp, grind =]
theorem BDTriple.w0Conj_Γ₂ {α : Type*} [DecidableEq α] (negW0 : α → α)
    (hinv : Function.Involutive negW0) (T : BDTriple α) :
    (T.w0Conj negW0 hinv).Γ₂ = T.Γ₂.image negW0 := by rfl

@[simp, grind =]
theorem BDTriple.w0Conj_toFun {α : Type*} [DecidableEq α] (negW0 : α → α)
    (hinv : Function.Involutive negW0) (T : BDTriple α) (a : α) :
    (T.w0Conj negW0 hinv).toFun a = negW0 (T.toFun (negW0 a)) := by rfl

/-- Equality of `(T.w0Conj negW0 hinv).toFun` with `fun a ↦ negW0 (T.toFun (negW0 a))`. -/
theorem BDTriple.w0Conj_toFun_eq {α : Type*} [DecidableEq α] (negW0 : α → α)
    (hinv : Function.Involutive negW0) (T : BDTriple α) :
    (T.w0Conj negW0 hinv).toFun = fun a ↦ negW0 (T.toFun (negW0 a)) := by rfl

/-- Definitional expansion of `BDTriple.w0Conj`. -/
theorem BDTriple.w0Conj_def {α : Type*} [DecidableEq α] (negW0 : α → α)
    (hinv : Function.Involutive negW0) (T : BDTriple α) :
    (T.w0Conj negW0 hinv).Γ₁ = T.Γ₁.image negW0 ∧
      (T.w0Conj negW0 hinv).Γ₂ = T.Γ₂.image negW0 ∧
      (T.w0Conj negW0 hinv).toFun = fun a ↦ negW0 (T.toFun (negW0 a)) :=
  ⟨rfl, rfl, rfl⟩

/-- One step `δ(a) = (-w₀) ∘ γ₂^* ∘ (-w₀) ∘ γ₁` of the aperiodicity operator on `Option α`. -/
def BDTriple.aperiodicityStep {α : Type*} [DecidableEq α] (negW0 : α → α)
    (T₁ T₂ : BDTriple α) (a : α) : Option α :=
  (T₁.applyOpt a).bind fun b ↦ (T₂.adjoint.applyOpt (negW0 b)).map negW0

/-- Definitional expansion of `BDTriple.aperiodicityStep`. -/
theorem BDTriple.aperiodicityStep_def {α : Type*} [DecidableEq α] (negW0 : α → α)
    (T₁ T₂ : BDTriple α) (a : α) :
    BDTriple.aperiodicityStep negW0 T₁ T₂ a =
      (T₁.applyOpt a).bind fun b ↦ (T₂.adjoint.applyOpt (negW0 b)).map negW0 := by rfl

@[simp, grind =]
theorem BDTriple.aperiodicityStep_apply {α : Type*} [DecidableEq α] (negW0 : α → α)
    (T₁ T₂ : BDTriple α) (a : α) :
    BDTriple.aperiodicityStep negW0 T₁ T₂ a =
      if a ∈ T₁.Γ₁ ∧ negW0 (T₁.toFun a) ∈ T₂.Γ₂ then
        some (negW0 (T₂.adjoint.toFun (negW0 (T₁.toFun a))))
      else none := by
  simp only [BDTriple.aperiodicityStep_def, BDTriple.applyOpt_apply, BDTriple.adjoint_Γ₁]
  by_cases ha : a ∈ T₁.Γ₁
  · simp [ha]
  · simp [ha]

/-- `m`-fold iteration of `BDTriple.aperiodicityStep` in `Option α`. -/
def BDTriple.aperiodicityIter {α : Type*} [DecidableEq α] (negW0 : α → α)
    (T₁ T₂ : BDTriple α) : ℕ → α → Option α
  | 0, a => some a
  | m + 1, a => (BDTriple.aperiodicityIter negW0 T₁ T₂ m a).bind
      (BDTriple.aperiodicityStep negW0 T₁ T₂)

/-- Definitional expansion of `BDTriple.aperiodicityIter` at `0`. -/
@[simp, grind =]
theorem BDTriple.aperiodicityIter_zero {α : Type*} [DecidableEq α] (negW0 : α → α)
    (T₁ T₂ : BDTriple α) (a : α) :
    BDTriple.aperiodicityIter negW0 T₁ T₂ 0 a = some a := by rfl

/-- Definitional expansion of `BDTriple.aperiodicityIter` at `m + 1`. -/
@[simp, grind =]
theorem BDTriple.aperiodicityIter_succ {α : Type*} [DecidableEq α] (negW0 : α → α)
    (T₁ T₂ : BDTriple α) (m : ℕ) (a : α) :
    BDTriple.aperiodicityIter negW0 T₁ T₂ (m + 1) a =
      (BDTriple.aperiodicityIter negW0 T₁ T₂ m a).bind
        (BDTriple.aperiodicityStep negW0 T₁ T₂) := by rfl

/-- A pair `(T₁, T₂)` of Belavin–Drinfeld triples is *aperiodic* with respect to `negW0` if
`δ = (-w₀) ∘ γ₂^* ∘ (-w₀) ∘ γ₁` has no periodic orbit starting in `T₁.Γ₁`. -/
def BDTriple.IsAperiodicPair {α : Type*} [DecidableEq α] (negW0 : α → α)
    (T₁ T₂ : BDTriple α) : Prop :=
  ∀ a ∈ T₁.Γ₁, ∀ m : ℕ, 0 < m → BDTriple.aperiodicityIter negW0 T₁ T₂ m a ≠ some a

/-- Definitional unfolding of `BDTriple.IsAperiodicPair`. -/
theorem BDTriple.isAperiodicPair_def {α : Type*} [DecidableEq α] (negW0 : α → α)
    (T₁ T₂ : BDTriple α) :
    BDTriple.IsAperiodicPair negW0 T₁ T₂ =
      (∀ a ∈ T₁.Γ₁, ∀ m : ℕ, 0 < m →
        BDTriple.aperiodicityIter negW0 T₁ T₂ m a ≠ some a) := by rfl

@[simp, grind =]
theorem BDTriple.isAperiodicPair_iff {α : Type*} [DecidableEq α] (negW0 : α → α)
    (T₁ T₂ : BDTriple α) :
    BDTriple.IsAperiodicPair negW0 T₁ T₂ ↔
      ∀ a ∈ T₁.Γ₁, ∀ m : ℕ, 0 < m →
        BDTriple.aperiodicityIter negW0 T₁ T₂ m a ≠ some a := by rfl

private lemma cg_iterate_add (n m : ℕ) (a : Fin (n - 1))
    (h : a.1 + m < n - 1) :
    (fun i : Fin (n - 1) ↦ if h' : i.1 + 1 < n - 1 then ⟨i.1 + 1, h'⟩ else i)^[m] a =
      ⟨a.1 + m, h⟩ := by
  induction m generalizing a with
  | zero => exact Fin.ext rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have ha : a.1 + 1 < n - 1 := by omega
    rw [dite_eq_left_of_eq_true (eq_true ha), ih ⟨a.1 + 1, ha⟩ (by dsimp; omega)]
    exact Fin.ext (by dsimp; omega)

/-- The Cremmer–Gervais Belavin–Drinfeld triple on `Fin (n - 1)` (simple roots of `sl_n`),
with `Γ₁ = {0, ..., n - 3}`, `Γ₂ = {1, ..., n - 2}`, and `γ(i) = i + 1` on `Γ₁` (fixing
`i = n - 2` outside `Γ₁`). -/
def cremmerGervaisBDTriple (n : ℕ) : BDTriple (Fin (n - 1)) where
  Γ₁ := Finset.univ.filter fun i : Fin (n - 1) ↦ i.1 + 1 < n - 1
  Γ₂ := Finset.univ.filter fun i : Fin (n - 1) ↦ 0 < i.1
  toFun i := if h : i.1 + 1 < n - 1 then ⟨i.1 + 1, h⟩ else i
  mapsTo i hi := by
    have hlt : i.1 + 1 < n - 1 := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [hlt]⟩
  injOn x hx y hy hxy := by
    have hx' : x.1 + 1 < n - 1 := (Finset.mem_filter.mp hx).2
    have hy' : y.1 + 1 < n - 1 := (Finset.mem_filter.mp hy).2
    simp only [hx', dite_true, hy'] at hxy
    exact Fin.ext (by have := congrArg Fin.val hxy; dsimp at this; omega)
  surjOn b hb := by
    have hbpos : 0 < b.1 := (Finset.mem_filter.mp hb).2
    refine ⟨⟨b.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    have hlt : (⟨b.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1 < n - 1 := by dsimp; omega
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    exact Fin.ext (by dsimp; omega)
  nilpotent a ha := by
    refine ⟨n - 1 - a.1, by omega, ?_⟩
    have h1 : a.1 + (n - 2 - a.1) < n - 1 := by omega
    rw [show n - 1 - a.1 = (n - 2 - a.1) + 1 by omega, Function.iterate_succ_apply',
      cg_iterate_add n (n - 2 - a.1) a h1]
    have hlast : ¬ (a.1 + (n - 2 - a.1) + 1 < n - 1) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hlast), Finset.mem_filter]
    intro hc
    exact hlast hc.2

@[simp, grind =]
theorem cremmerGervaisBDTriple_Γ₁ (n : ℕ) (i : Fin (n - 1)) :
    i ∈ (cremmerGervaisBDTriple n).Γ₁ ↔ i.1 + 1 < n - 1 := by
  simp [cremmerGervaisBDTriple]

@[simp, grind =]
theorem cremmerGervaisBDTriple_Γ₂ (n : ℕ) (i : Fin (n - 1)) :
    i ∈ (cremmerGervaisBDTriple n).Γ₂ ↔ 0 < i.1 := by
  simp [cremmerGervaisBDTriple]

@[simp, grind =]
theorem cremmerGervaisBDTriple_toFun (n : ℕ) (i : Fin (n - 1)) :
    (cremmerGervaisBDTriple n).toFun i =
      if h : i.1 + 1 < n - 1 then ⟨i.1 + 1, h⟩ else i := by rfl

/-- Equality of `(cremmerGervaisBDTriple n).Γ₁` with the filtered subset `{i | i.1 + 1 < n - 1}`.
-/
theorem cremmerGervaisBDTriple_Γ₁_eq (n : ℕ) :
    (cremmerGervaisBDTriple n).Γ₁ =
      Finset.univ.filter fun i : Fin (n - 1) ↦ i.1 + 1 < n - 1 := by rfl

/-- Equality of `(cremmerGervaisBDTriple n).Γ₂` with the filtered subset `{i | 0 < i.1}`. -/
theorem cremmerGervaisBDTriple_Γ₂_eq (n : ℕ) :
    (cremmerGervaisBDTriple n).Γ₂ =
      Finset.univ.filter fun i : Fin (n - 1) ↦ 0 < i.1 := by rfl

/-- Equality of `(cremmerGervaisBDTriple n).toFun` with its successor map. -/
theorem cremmerGervaisBDTriple_toFun_eq (n : ℕ) :
    (cremmerGervaisBDTriple n).toFun =
      fun i : Fin (n - 1) ↦ if h : i.1 + 1 < n - 1 then ⟨i.1 + 1, h⟩ else i := by rfl

/-- Definitional expansion of `cremmerGervaisBDTriple`. -/
theorem cremmerGervaisBDTriple_def (n : ℕ) :
    (cremmerGervaisBDTriple n).Γ₁ =
        (Finset.univ.filter fun i : Fin (n - 1) ↦ i.1 + 1 < n - 1) ∧
      (cremmerGervaisBDTriple n).Γ₂ =
        (Finset.univ.filter fun i : Fin (n - 1) ↦ 0 < i.1) ∧
      (cremmerGervaisBDTriple n).toFun =
        fun i : Fin (n - 1) ↦ if h : i.1 + 1 < n - 1 then ⟨i.1 + 1, h⟩ else i :=
  ⟨rfl, rfl, rfl⟩

/-- `cremmerGervaisBDTriple n` fixes nodes outside `Γ₁`. -/
theorem cremmerGervaisBDTriple_toFun_of_not_mem (n : ℕ) {i : Fin (n - 1)}
    (hi : i ∉ (cremmerGervaisBDTriple n).Γ₁) :
    (cremmerGervaisBDTriple n).toFun i = i := by
  rw [cremmerGervaisBDTriple_Γ₁] at hi
  rw [cremmerGervaisBDTriple_toFun, dite_eq_right_of_eq_false (eq_false hi)]

/-- The `Fin.rev`-conjugate of `cremmerGervaisBDTriple n` equals its adjoint
`(cremmerGervaisBDTriple n).adjoint`. -/
theorem cremmerGervais_w0Conj_eq_adjoint (n : ℕ) :
    (cremmerGervaisBDTriple n).w0Conj Fin.rev Fin.rev_involutive =
      (cremmerGervaisBDTriple n).adjoint := by
  ext i
  · simp only [BDTriple.w0Conj_Γ₁, BDTriple.adjoint_Γ₁, Finset.mem_image,
      cremmerGervaisBDTriple_Γ₁, cremmerGervaisBDTriple_Γ₂]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Fin.val_rev]
      omega
    · intro hi
      refine ⟨Fin.rev i, ?_, Fin.rev_rev i⟩
      rw [Fin.val_rev]
      omega
  · simp only [BDTriple.w0Conj_Γ₂, BDTriple.adjoint_Γ₂, Finset.mem_image,
      cremmerGervaisBDTriple_Γ₂, cremmerGervaisBDTriple_Γ₁]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Fin.val_rev]
      omega
    · intro hi
      refine ⟨Fin.rev i, ?_, Fin.rev_rev i⟩
      rw [Fin.val_rev]
      omega
  · simp only [BDTriple.w0Conj_toFun, cremmerGervaisBDTriple_toFun, Fin.val_rev]
    by_cases hi : 0 < i.1
    · have hrev : n - 1 - (i.1 + 1) + 1 < n - 1 := by omega
      have hi_mem : i ∈ (cremmerGervaisBDTriple n).Γ₂ :=
        (cremmerGervaisBDTriple_Γ₂ n i).mpr hi
      have hsub : ((cremmerGervaisBDTriple n).adjoint.toFun i).1 = i.1 - 1 := by
        have himg := (cremmerGervaisBDTriple n).toFun_adjoint hi_mem
        have hmem := (cremmerGervaisBDTriple n).adjoint_toFun_mem hi_mem
        rw [cremmerGervaisBDTriple_Γ₁] at hmem
        rw [cremmerGervaisBDTriple_toFun, dite_eq_left_of_eq_true (eq_true hmem)] at himg
        have hval := congrArg Fin.val himg
        dsimp at hval
        omega
      rw [dite_eq_left_of_eq_true (eq_true hrev)]
      dsimp only
      omega
    · have hrev : ¬ (n - 1 - (i.1 + 1) + 1 < n - 1) := by omega
      have hi_not : i ∉ (cremmerGervaisBDTriple n).Γ₂ := by
        rw [cremmerGervaisBDTriple_Γ₂]
        exact hi
      rw [dite_eq_right_of_eq_false (eq_false hrev), Fin.val_rev,
        (cremmerGervaisBDTriple n).adjoint_toFun_of_not_mem hi_not]
      omega

/-- For `n ≥ 3`, the pair `(CG, CG^{w₀})` is not aperiodic: the first simple root `0` is a
fixed point of `δ` at step `m = 1`. -/
theorem not_isAperiodic_cremmerGervais_w0Conj {n : ℕ} (hn : 3 ≤ n) :
    ¬ BDTriple.IsAperiodicPair Fin.rev (cremmerGervaisBDTriple n)
        ((cremmerGervaisBDTriple n).w0Conj Fin.rev Fin.rev_involutive) := by
  intro hap
  let a₀ : Fin (n - 1) := ⟨0, by omega⟩
  have ha₀ : a₀ ∈ (cremmerGervaisBDTriple n).Γ₁ :=
    (cremmerGervaisBDTriple_Γ₁ n a₀).mpr (by dsimp [a₀]; omega)
  have hfix : BDTriple.aperiodicityIter Fin.rev (cremmerGervaisBDTriple n)
      ((cremmerGervaisBDTriple n).w0Conj Fin.rev Fin.rev_involutive) 1 a₀ = some a₀ := by
    rw [BDTriple.aperiodicityIter_succ, BDTriple.aperiodicityIter_zero, Option.bind_some,
      BDTriple.aperiodicityStep_apply, cremmerGervais_w0Conj_eq_adjoint]
    have hto : (cremmerGervaisBDTriple n).toFun a₀ = ⟨1, by omega⟩ := by
      simp [a₀, cremmerGervaisBDTriple_toFun, show 0 + 1 < n - 1 by omega]
    have hrev1 : Fin.rev ((cremmerGervaisBDTriple n).toFun a₀) ∈
        (cremmerGervaisBDTriple n).adjoint.Γ₂ := by
      rw [BDTriple.adjoint_Γ₂, cremmerGervaisBDTriple_Γ₁, hto, Fin.val_rev]
      dsimp; omega
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨ha₀, hrev1⟩))]
    congr 1
    rw [BDTriple.adjoint_adjoint _ fun _ hi ↦ cremmerGervaisBDTriple_toFun_of_not_mem n hi]
    have hto2 : (cremmerGervaisBDTriple n).toFun (Fin.rev ⟨1, by omega⟩) =
        ⟨n - 2, by omega⟩ := by
      have hlt : (Fin.rev (⟨1, by omega⟩ : Fin (n - 1))).1 + 1 < n - 1 := by
        rw [Fin.val_rev]; dsimp; omega
      rw [cremmerGervaisBDTriple_toFun, dite_eq_left_of_eq_true (eq_true hlt)]
      apply Fin.ext
      dsimp only
      rw [Fin.val_rev]
      dsimp; omega
    rw [hto, hto2]
    apply Fin.ext
    rw [Fin.val_rev]
    dsimp [a₀]; omega
  exact hap a₀ ha₀ 1 Nat.one_pos hfix

private lemma cremmerGervais_self_step_val {n : ℕ} {a b : Fin (n - 1)}
    (hstep : BDTriple.aperiodicityStep Fin.rev
      (cremmerGervaisBDTriple n) (cremmerGervaisBDTriple n) a = some b) :
    b.1 = a.1 + 2 := by
  rw [BDTriple.aperiodicityStep_apply] at hstep
  split_ifs at hstep with hcond
  have hba : b = Fin.rev ((cremmerGervaisBDTriple n).adjoint.toFun
      (Fin.rev ((cremmerGervaisBDTriple n).toFun a))) :=
    (Option.some.inj hstep).symm
  rw [← cremmerGervais_w0Conj_eq_adjoint, BDTriple.w0Conj_toFun, Fin.rev_rev, Fin.rev_rev] at hba
  have ha₁ : a.1 + 1 < n - 1 := (cremmerGervaisBDTriple_Γ₁ n a).mp hcond.1
  have hto₁ : (cremmerGervaisBDTriple n).toFun a = ⟨a.1 + 1, ha₁⟩ := by
    rw [cremmerGervaisBDTriple_toFun, dite_eq_left_of_eq_true (eq_true ha₁)]
  have ha₂ : a.1 + 1 + 1 < n - 1 := by
    have hmem := (cremmerGervaisBDTriple_Γ₂ n _).mp hcond.2
    rw [hto₁, Fin.val_rev] at hmem
    dsimp at hmem
    omega
  rw [hto₁, cremmerGervaisBDTriple_toFun, dite_eq_left_of_eq_true (eq_true ha₂)] at hba
  have hval := congrArg Fin.val hba
  dsimp at hval
  omega

private lemma cremmerGervais_self_iter_val {n m : ℕ} {a b : Fin (n - 1)}
    (hiter : BDTriple.aperiodicityIter Fin.rev
      (cremmerGervaisBDTriple n) (cremmerGervaisBDTriple n) m a = some b) :
    b.1 = a.1 + 2 * m := by
  induction m generalizing b with
  | zero =>
    rw [BDTriple.aperiodicityIter_zero] at hiter
    have hba := Option.some.inj hiter
    subst hba; omega
  | succ m ih =>
    rw [BDTriple.aperiodicityIter_succ] at hiter
    rcases Option.bind_eq_some_iff.mp hiter with ⟨c, hc, hcb⟩
    have hcm := ih hc
    have hbc := cremmerGervais_self_step_val hcb
    omega

/-- For every `n : ℕ`, the diagonal Cremmer–Gervais pair `(CG, CG)` is aperiodic: each step of
`δ` advances the simple-root index by `2`. -/
theorem isAperiodic_cremmerGervais_self (n : ℕ) :
    BDTriple.IsAperiodicPair Fin.rev (cremmerGervaisBDTriple n) (cremmerGervaisBDTriple n) := by
  intro a _ m hm hiter
  have hval := cremmerGervais_self_iter_val hiter
  omega

/-- Standard type $A_{n-1}$ Cartan pairing on the simple roots `Fin (n - 1)` of $\mathfrak{sl}_n$:
`2` on the diagonal, `-1` on adjacent simple roots, and `0` otherwise. -/
def slCartanPairing (n : ℕ) (i j : Fin (n - 1)) : ℤ :=
  if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0

/-- Definitional expansion of `slCartanPairing`. -/
theorem slCartanPairing_def (n : ℕ) (i j : Fin (n - 1)) :
    slCartanPairing n i j =
      if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := by rfl

@[simp, grind =]
theorem slCartanPairing_apply (n : ℕ) (i j : Fin (n - 1)) :
    slCartanPairing n i j =
      if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := by rfl

/-- The Cremmer–Gervais triple `cremmerGervaisBDTriple n` is an isometry for the type $A_{n-1}$
Cartan pairing `slCartanPairing n`. -/
theorem cremmerGervaisBDTriple_isIsometry (n : ℕ) :
    (cremmerGervaisBDTriple n).IsIsometry (slCartanPairing n) := by
  intro a ha b hb
  rw [cremmerGervaisBDTriple_Γ₁] at ha hb
  rw [cremmerGervaisBDTriple_toFun, dite_eq_left_of_eq_true (eq_true ha),
    cremmerGervaisBDTriple_toFun, dite_eq_left_of_eq_true (eq_true hb),
    slCartanPairing_apply, slCartanPairing_apply]
  have heq : (⟨a.1 + 1, ha⟩ : Fin (n - 1)) = ⟨b.1 + 1, hb⟩ ↔ a = b := by
    simp [Fin.ext_iff]
  have hadj : ((⟨a.1 + 1, ha⟩ : Fin (n - 1)).1 + 1 = (⟨b.1 + 1, hb⟩ : Fin (n - 1)).1 ∨
      (⟨b.1 + 1, hb⟩ : Fin (n - 1)).1 + 1 = (⟨a.1 + 1, ha⟩ : Fin (n - 1)).1) ↔
      (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) := by
    dsimp; omega
  simp only [heq, hadj]

/-- Non-isometric Belavin–Drinfeld triple on `Fin 3` (type $A_3$, `n = 4`) mapping `{0, 1}` to
`{0, 2}` via `0 ↦ 2`, `1 ↦ 0` and fixing `2`. -/
def nonIsometryBDTriple4 : BDTriple (Fin 3) where
  Γ₁ := {0, 1}
  Γ₂ := {0, 2}
  toFun i := if i = 0 then 2 else if i = 1 then 0 else i
  mapsTo a ha := by
    fin_cases a
    · simp
    · simp
    · simp at ha
  injOn a ha b hb h := by
    fin_cases a <;> fin_cases b <;> simp_all
  surjOn b hb := by
    fin_cases b
    · exact ⟨1, by simp, by simp⟩
    · simp at hb
    · exact ⟨0, by simp, by simp⟩
  nilpotent a ha := by
    fin_cases a
    · exact ⟨1, Nat.one_pos, by decide⟩
    · exact ⟨2, by omega, by decide⟩
    · simp at ha

theorem nonIsometryBDTriple4_def :
    nonIsometryBDTriple4 = {
      Γ₁ := {0, 1}
      Γ₂ := {0, 2}
      toFun := fun i ↦ if i = 0 then 2 else if i = 1 then 0 else i
      mapsTo := fun a ha ↦ by fin_cases a <;> simp at ha ⊢
      injOn := fun a ha b hb h ↦ by fin_cases a <;> fin_cases b <;> simp_all
      surjOn := fun b hb ↦ by
        fin_cases b
        · exact ⟨1, by simp, by simp⟩
        · simp at hb
        · exact ⟨0, by simp, by simp⟩
      nilpotent := fun a ha ↦ by
        fin_cases a
        · exact ⟨1, Nat.one_pos, by decide⟩
        · exact ⟨2, by omega, by decide⟩
        · simp at ha
    } := by rfl

/-- `nonIsometryBDTriple4` fails to preserve `slCartanPairing 4` on `{0, 1}`. -/
theorem not_isIsometry_nonIsometryBDTriple4 :
    ¬ nonIsometryBDTriple4.IsIsometry (slCartanPairing 4) := by
  intro h
  have h01 := h 0 (by simp [nonIsometryBDTriple4]) 1 (by simp [nonIsometryBDTriple4])
  have hval : slCartanPairing 4 (nonIsometryBDTriple4.toFun 0) (nonIsometryBDTriple4.toFun 1) =
      slCartanPairing 4 0 1 := h01
  revert hval
  decide

/-- Positive and negative `n = 4` witnesses for isometry and aperiodicity of Belavin–Drinfeld
triples. -/
theorem cremmerGervais_n4_witnesses :
    (cremmerGervaisBDTriple 4).IsIsometry (slCartanPairing 4) ∧
      ¬ nonIsometryBDTriple4.IsIsometry (slCartanPairing 4) ∧
      BDTriple.IsAperiodicPair Fin.rev (cremmerGervaisBDTriple 4) (cremmerGervaisBDTriple 4) ∧
      ¬ BDTriple.IsAperiodicPair Fin.rev (cremmerGervaisBDTriple 4)
        ((cremmerGervaisBDTriple 4).w0Conj Fin.rev Fin.rev_involutive) :=
  ⟨cremmerGervaisBDTriple_isIsometry 4, not_isIsometry_nonIsometryBDTriple4,
    isAperiodic_cremmerGervais_self 4, not_isAperiodic_cremmerGervais_w0Conj (by omega)⟩

end BDTriples

end LieAlgebra.BelavinDrinfeld
