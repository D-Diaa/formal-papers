module

public import Mathlib.Algebra.Category.MonCat.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.AlgebraicTopology.SimplexCategory.GeneratorsRelations
public import TauCeti.RingTheory.CyclicCohomology.Cochain

import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Tuple.Basic

/-!
# The Cyclic Nerve of a Monoid and Connes' Cyclic Operators

For an associative monoid `M`, the cyclic nerve (or Hochschild nerve)
`PaperLib.Monoid.cyclicNerve M` is the simplicial set with `n`-simplices `(Fin (n + 1) → M)`,
wrap-around Hochschild face maps `TauCeti.hochschildFace i` contracting adjacent entries (including
`a (Fin.last (n + 1)) * a 0` at `i = Fin.last (n + 1)`), and non-initial identity-insertion
degeneracy maps `PaperLib.Monoid.cyclicDegeneracy i`.

Alongside the simplicial operators, each simplex level carries the extra initial degeneracy
`PaperLib.Monoid.cyclicExtraDegeneracy` inserting `1` at coordinate `0` and Connes' forward cyclic
rotation `PaperLib.Monoid.cyclicRotation M n` shifting `(a₀, a₁, …, aₙ)` to `(aₙ, a₀, …, aₙ₋₁)`.
Together they satisfy all simplicial, extra-degeneracy, and paracyclic commutation laws, assemble
functorially into `PaperLib.Monoid.cyclicNerveFunctor : MonCat.{u} ⥤ SSet.{u}`, and generate a
faithful action `PaperLib.Monoid.cyclicRotationHom M n` of `Multiplicative (ZMod (n + 1))` whenever
`M` is nontrivial.

## Main definitions

* `PaperLib.Monoid.cyclicDegeneracy`: the `i`-th cyclic degeneracy inserting `1` at coordinate
  `i.succ`.
* `PaperLib.Monoid.cyclicExtraDegeneracy`: the extra initial degeneracy inserting `1` at coordinate
  `0`.
* `PaperLib.Monoid.cyclicRotation`: Connes' forward cyclic rotation permutation on
  `Fin (n + 1) → M`.
* `PaperLib.Monoid.cyclicNerve`, `PaperLib.Monoid.cyclicNerveMap`,
  `PaperLib.Monoid.cyclicNerveIso`, `PaperLib.Monoid.cyclicNerveFunctor`: the cyclic nerve
  simplicial set and its functoriality on monoids.
* `PaperLib.Monoid.cyclicRotationHom`: the cyclic group action homomorphism on `n`-simplices.

## Main results

* `PaperLib.Monoid.hochschildFace_cyclicDegeneracy_of_le`,
  `PaperLib.Monoid.hochschildFace_castSucc_cyclicDegeneracy_self`,
  `PaperLib.Monoid.hochschildFace_succ_cyclicDegeneracy_self`,
  `PaperLib.Monoid.hochschildFace_cyclicDegeneracy_of_gt`,
  `PaperLib.Monoid.cyclicDegeneracy_cyclicDegeneracy`: the face-degeneracy and
  degeneracy-degeneracy simplicial identities complementing `TauCeti.hochschildFace_hochschildFace`.
* `PaperLib.Monoid.cyclicRotation_cyclicDegeneracy_last`,
  `PaperLib.Monoid.hochschildFace_zero_cyclicExtraDegeneracy`,
  `PaperLib.Monoid.hochschildFace_last_cyclicExtraDegeneracy`,
  `PaperLib.Monoid.cyclicExtraDegeneracy_cyclicDegeneracy`,
  `PaperLib.Monoid.hochschildFace_succ_castSucc_cyclicExtraDegeneracy`: extra-degeneracy identities.
* `PaperLib.Monoid.hochschildFace_zero_cyclicRotation`,
  `PaperLib.Monoid.hochschildFace_succ_cyclicRotation`,
  `PaperLib.Monoid.cyclicDegeneracy_succ_cyclicRotation`,
  `PaperLib.Monoid.cyclicDegeneracy_zero_cyclicRotation`: Connes' cyclic commutation laws.
* `PaperLib.Monoid.cyclicRotationHom_injective`, `PaperLib.Monoid.cyclicRotation_ne_one`:
  faithfulness of the cyclic group action for nontrivial carriers.

## References

* A. Connes, *Non-commutative differential geometry*, Publ. Math. IHÉS 62 (1985), 257–360.
  DOI: 10.1007/bf02698807.
* J.-L. Loday, *Cyclic Homology*, Grundlehren der mathematischen Wissenschaften, vol. 301,
  Springer-Verlag, Berlin, 1992. DOI: 10.1007/978-3-662-21739-9.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics, vol. 38, Cambridge University Press, 1994. DOI: 10.1017/cbo9781139644136.
-/

public section

universe u v

open CategoryTheory Opposite
open scoped Simplicial

namespace PaperLib.Monoid

/-! ### Cyclic degeneracies, extra degeneracy, and Connes' rotation -/

section Operators

section One

variable {M : Type u} [One M] {n : ℕ}

/-- The `i`-th cyclic degeneracy `sᵢ : (Fin (n + 1) → M) → (Fin (n + 2) → M)` inserts the identity
element `1` at coordinate `i.succ`, sending `(a₀, …, aₙ)` to `(a₀, …, aᵢ, 1, aᵢ₊₁, …, aₙ)`. -/
def cyclicDegeneracy (i : Fin (n + 1)) (a : Fin (n + 1) → M) : Fin (n + 2) → M :=
  Fin.insertNth i.succ 1 a

/-- Definitional equation for `Monoid.cyclicDegeneracy` as `Fin.insertNth i.succ 1 a`. -/
theorem cyclicDegeneracy_def (i : Fin (n + 1)) (a : Fin (n + 1) → M) :
    cyclicDegeneracy i a = Fin.insertNth i.succ 1 a :=
  (rfl)

/-- Evaluating `Monoid.cyclicDegeneracy i a` at the inserted index `i.succ` yields `1`. -/
@[simp, grind =]
theorem cyclicDegeneracy_succ_self (i : Fin (n + 1)) (a : Fin (n + 1) → M) :
    cyclicDegeneracy i a i.succ = 1 :=
  Fin.insertNth_apply_same (α := fun _ ↦ M) i.succ 1 a

/-- `Monoid.cyclicDegeneracy i a` leaves coordinate `0` unchanged. -/
@[simp, grind =]
theorem cyclicDegeneracy_zero_apply (i : Fin (n + 1)) (a : Fin (n + 1) → M) :
    cyclicDegeneracy i a 0 = a 0 :=
  Fin.insertNth_apply_zero_of_ne_zero (Fin.succ_ne_zero i) 1 a

/-- Evaluating `Monoid.cyclicDegeneracy i a` at `i.succ.succAbove j` recovers `a j`. -/
@[simp, grind =]
theorem cyclicDegeneracy_succAbove_apply (i j : Fin (n + 1)) (a : Fin (n + 1) → M) :
    cyclicDegeneracy i a (i.succ.succAbove j) = a j :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ M) i.succ 1 a j

/-- The extra initial degeneracy `s₋₁ : (Fin (n + 1) → M) → (Fin (n + 2) → M)` inserts `1` at
coordinate `0`, sending `(a₀, …, aₙ)` to `(1, a₀, …, aₙ)`. -/
def cyclicExtraDegeneracy (a : Fin (n + 1) → M) : Fin (n + 2) → M :=
  Fin.cons 1 a

/-- Definitional equation for `Monoid.cyclicExtraDegeneracy` as `Fin.cons 1 a`. -/
theorem cyclicExtraDegeneracy_def (a : Fin (n + 1) → M) :
    cyclicExtraDegeneracy a = Fin.cons 1 a :=
  (rfl)

/-- Coordinate `0` of `Monoid.cyclicExtraDegeneracy a` is `1`. -/
@[simp, grind =]
theorem cyclicExtraDegeneracy_zero (a : Fin (n + 1) → M) :
    cyclicExtraDegeneracy a 0 = 1 :=
  (rfl)

/-- Coordinate `k.succ` of `Monoid.cyclicExtraDegeneracy a` is `a k`. -/
@[simp, grind =]
theorem cyclicExtraDegeneracy_succ (a : Fin (n + 1) → M) (k : Fin (n + 1)) :
    cyclicExtraDegeneracy a k.succ = a k :=
  (rfl)

end One

section Rotation

/-- Connes' forward cyclic rotation `tₙ` on `(n + 1)`-tuples in `M`, sending `(a₀, a₁, …, aₙ)` to
`(aₙ, a₀, …, aₙ₋₁)` via precomposition with `(finRotate (n + 1)).symm`. -/
def cyclicRotation (M : Type u) (n : ℕ) : Equiv.Perm (Fin (n + 1) → M) :=
  Equiv.arrowCongr (finRotate (n + 1)) (Equiv.refl M)

/-- Definitional equation for `Monoid.cyclicRotation M n` via `Equiv.arrowCongr`. -/
theorem cyclicRotation_def (M : Type u) (n : ℕ) :
    cyclicRotation M n = Equiv.arrowCongr (finRotate (n + 1)) (Equiv.refl M) :=
  (rfl)

/-- `Monoid.cyclicRotation M n` acts by precomposition with `(finRotate (n + 1)).symm`. -/
theorem cyclicRotation_apply {M : Type u} {n : ℕ} (a : Fin (n + 1) → M) :
    cyclicRotation M n a = a ∘ (finRotate (n + 1)).symm :=
  (rfl)

/-- `(Monoid.cyclicRotation M n).symm` acts by precomposition with `finRotate (n + 1)`. -/
theorem cyclicRotation_symm_apply {M : Type u} {n : ℕ} (a : Fin (n + 1) → M) :
    (cyclicRotation M n).symm a = a ∘ finRotate (n + 1) :=
  (rfl)

/-- Coordinate `0` of `Monoid.cyclicRotation M n a` is `a (Fin.last n)`. -/
@[simp, grind =]
theorem cyclicRotation_zero_apply {M : Type u} {n : ℕ} (a : Fin (n + 1) → M) :
    cyclicRotation M n a 0 = a (Fin.last n) := by
  rw [cyclicRotation_apply, Function.comp_apply, Fin.finRotate_symm_zero]

/-- Coordinate `k.succ` of `Monoid.cyclicRotation M n a` is `a k.castSucc`. -/
@[simp, grind =]
theorem cyclicRotation_succ_apply {M : Type u} {n : ℕ} (a : Fin (n + 1) → M) (k : Fin n) :
    cyclicRotation M n a k.succ = a k.castSucc := by
  rw [cyclicRotation_apply, Function.comp_apply, Fin.finRotate_symm_succ]

/-- Coordinate `k.castSucc` of `(Monoid.cyclicRotation M n).symm a` is `a k.succ`. -/
@[simp, grind =]
theorem cyclicRotation_symm_castSucc_apply {M : Type u} {n : ℕ} (a : Fin (n + 1) → M)
    (k : Fin n) : (cyclicRotation M n).symm a k.castSucc = a k.succ := by
  rw [cyclicRotation_symm_apply, Function.comp_apply, Fin.finRotate_castSucc]

/-- Coordinate `Fin.last n` of `(Monoid.cyclicRotation M n).symm a` is `a 0`. -/
@[simp, grind =]
theorem cyclicRotation_symm_last_apply {M : Type u} {n : ℕ} (a : Fin (n + 1) → M) :
    (cyclicRotation M n).symm a (Fin.last n) = a 0 := by
  rw [cyclicRotation_symm_apply, Function.comp_apply, finRotate_last]

/-- Iterating Connes' cyclic rotation `k` times precomposes with `(finRotate (n + 1) ^ k).symm`. -/
theorem cyclicRotation_pow_apply {M : Type u} {n : ℕ} (k : ℕ) (a : Fin (n + 1) → M) :
    (cyclicRotation M n ^ k) a = a ∘ (finRotate (n + 1) ^ k).symm := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, cyclicRotation_apply, pow_succ', Equiv.Perm.mul_def,
      Equiv.symm_trans, Equiv.coe_trans, Function.comp_assoc]

/-- Connes' cyclic rotation `tₙ` on `(Fin (n + 1) → M)` has period dividing `n + 1`:
`cyclicRotation M n ^ (n + 1) = 1`. -/
@[simp, grind =]
theorem cyclicRotation_pow_self (M : Type u) (n : ℕ) :
    cyclicRotation M n ^ (n + 1) = 1 := by
  have hrot : finRotate (n + 1) ^ (n + 1) = 1 :=
    Equiv.ext fun c ↦ Fin.ext <| by
      rw [Fin.coe_finRotate_pow, Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt, Equiv.Perm.one_apply]
  ext a j
  rw [cyclicRotation_pow_apply, hrot, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.coe_refl,
    Function.comp_id, Equiv.Perm.one_apply]

end Rotation

end Operators

/-! ### Simplicial, extra-degeneracy, and Connes' cyclic identities -/

section Identities

/-- Coordinate evaluation of an interior Hochschild face `dⱼ` on a tuple induced by `b : ℕ → M`. -/
theorem hochschildFace_castSucc_comp_val {M : Type u} [Mul M] {m : ℕ} (j : Fin (m + 1))
    (b : ℕ → M) :
    TauCeti.hochschildFace j.castSucc (fun k : Fin (m + 2) ↦ b k) =
      fun k : Fin (m + 1) ↦
        if (k : ℕ) < j then b k else if (k : ℕ) = j then b k * b (k + 1) else b (k + 1) := by
  rw [TauCeti.hochschildFace_castSucc]
  funext k
  simp only [Fin.contractNth, Fin.val_castSucc, Fin.val_succ]

/-- Coordinate evaluation of the cyclic degeneracy `sᵢ` on a tuple induced by `b : ℕ → M`. -/
theorem cyclicDegeneracy_comp_val {M : Type u} [One M] {m : ℕ} (i : Fin (m + 1)) (b : ℕ → M) :
    cyclicDegeneracy i (fun k : Fin (m + 1) ↦ b k) =
      fun k : Fin (m + 2) ↦
        if (k : ℕ) < (i : ℕ) + 1 then b k
        else if (k : ℕ) = (i : ℕ) + 1 then 1 else b ((k : ℕ) - 1) := by
  funext k
  rw [cyclicDegeneracy_def]
  rcases lt_trichotomy k i.succ with h | rfl | h
  · rw [Fin.insertNth_apply_below h]
    have hlt : (k : ℕ) < (i : ℕ) + 1 := h
    simp [hlt]
  · simp
  · rw [Fin.insertNth_apply_above h]
    have h1 : ¬ (k : ℕ) < (i : ℕ) + 1 := by simp [Fin.lt_def] at h; omega
    have h2 : (k : ℕ) ≠ (i : ℕ) + 1 := by simp [Fin.lt_def] at h; omega
    simp [h1, h2]

private theorem cyclicRotation_comp_val {M : Type u} {m : ℕ} (b : ℕ → M) :
    cyclicRotation M m (fun k : Fin (m + 1) ↦ b k) =
      fun k : Fin (m + 1) ↦ if (k : ℕ) = 0 then b m else b ((k : ℕ) - 1) := by
  funext k
  cases k using Fin.cases <;> simp

/-- Lower face-degeneracy simplicial identity `dᵢ(s_{j+1}(a)) = sⱼ(dᵢ(a))` for `i ≤ j`. -/
theorem hochschildFace_cyclicDegeneracy_of_le {M : Type u} [MulOneClass M] {n : ℕ}
    {i : Fin (n + 2)} {j : Fin (n + 1)} (hij : i ≤ j.castSucc) (a : Fin (n + 2) → M) :
    TauCeti.hochschildFace i.castSucc (cyclicDegeneracy j.succ a) =
      cyclicDegeneracy j (TauCeti.hochschildFace i a) := by
  obtain ⟨b, hb⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ a 0) a
  obtain rfl : a = fun k : Fin _ ↦ b k := hb.symm
  have hi_ne : i ≠ Fin.last (n + 1) :=
    ne_of_lt (lt_of_le_of_lt hij (Fin.castSucc_lt_last j))
  obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hi_ne
  rw [cyclicDegeneracy_comp_val, hochschildFace_castSucc_comp_val]
  rw [hochschildFace_castSucc_comp_val (b := fun t ↦
      if t < (j.succ : ℕ) + 1 then b t else if t = (j.succ : ℕ) + 1 then 1 else b (t - 1)),
    cyclicDegeneracy_comp_val (b := fun t ↦
      if t < i' then b t else if t = i' then b t * b (t + 1) else b (t + 1))]
  funext k
  have hij' : (i' : ℕ) ≤ j := Fin.castSucc_le_castSucc_iff.mp hij
  simp only [Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | rfl | (exact congrArg b (by omega))

/-- Contracting adjacent entries at `j.castSucc` of `cyclicDegeneracy j a` recovers `a`. -/
@[simp]
theorem contractNth_castSucc_cyclicDegeneracy_self {M : Type u} [MulOneClass M] {n : ℕ}
    (j : Fin (n + 1)) (a : Fin (n + 1) → M) :
    Fin.contractNth j.castSucc (· * ·) (cyclicDegeneracy j a) = a := by
  rw [Fin.contractNth_castSucc_eq_update_removeNth_succ, cyclicDegeneracy_def,
    Fin.removeNth_insertNth, Fin.insertNth_succ_apply_castSucc, Fin.insertNth_apply_same,
    mul_one, Function.update_eq_self]

/-- Diagonal face-degeneracy simplicial identity `dⱼ(sⱼ(a)) = a`. -/
theorem hochschildFace_castSucc_cyclicDegeneracy_self {M : Type u} [MulOneClass M] {n : ℕ}
    (j : Fin (n + 1)) (a : Fin (n + 1) → M) :
    TauCeti.hochschildFace j.castSucc (cyclicDegeneracy j a) = a := by
  rw [TauCeti.hochschildFace_castSucc, contractNth_castSucc_cyclicDegeneracy_self]

/-- Upper-diagonal face-degeneracy simplicial identity `d_{j+1}(sⱼ(a)) = a`. -/
@[simp]
theorem hochschildFace_succ_cyclicDegeneracy_self {M : Type u} [MulOneClass M] {n : ℕ}
    (j : Fin (n + 1)) (a : Fin (n + 1) → M) :
    TauCeti.hochschildFace j.succ (cyclicDegeneracy j a) = a := by
  rw [← TauCeti.hochschildFace_castSucc_eq_succ_of_apply_succ_eq_one _ j
    (cyclicDegeneracy_succ_self j a)]
  exact hochschildFace_castSucc_cyclicDegeneracy_self j a

/-- Degeneracy-degeneracy simplicial identity `s_{j+1}(sᵢ(a)) = sᵢ(sⱼ(a))` for `i ≤ j`. -/
theorem cyclicDegeneracy_cyclicDegeneracy {M : Type u} [One M] {n : ℕ}
    {i j : Fin (n + 1)} (hij : i ≤ j) (a : Fin (n + 1) → M) :
    cyclicDegeneracy j.succ (cyclicDegeneracy i a) =
      cyclicDegeneracy i.castSucc (cyclicDegeneracy j a) := by
  rw [cyclicDegeneracy_def, cyclicDegeneracy_def, cyclicDegeneracy_def, cyclicDegeneracy_def,
    Fin.insertNth_insertNth]
  have hlt : i.succ.castSucc < j.succ.succ :=
    Fin.castSucc_lt_succ_iff.mpr (Fin.succ_le_succ_iff.mpr hij)
  rw [Fin.succAbove_of_castSucc_lt _ _ hlt, ← Fin.succ_castSucc,
    Fin.predAbove_of_castSucc_lt _ _ hlt, Fin.pred_succ]

/-- Rotating the final degeneracy `sₙ(a)` forward by one step yields the extra initial degeneracy
`s₋₁(a)`: `t_{n+1}(sₙ(a)) = s₋₁(a)`. -/
theorem cyclicRotation_cyclicDegeneracy_last {M : Type u} [One M] {n : ℕ} (a : Fin (n + 1) → M) :
    cyclicRotation M (n + 1) (cyclicDegeneracy (Fin.last n) a) = cyclicExtraDegeneracy a := by
  funext k
  cases k using Fin.cases with
  | zero =>
    rw [cyclicRotation_zero_apply, cyclicExtraDegeneracy_zero, ← Fin.succ_last,
      cyclicDegeneracy_succ_self]
  | succ k =>
    rw [cyclicRotation_succ_apply, cyclicExtraDegeneracy_succ, cyclicDegeneracy_def, Fin.succ_last,
      Fin.insertNth_last', Fin.snoc_castSucc]

/-- Contracting the initial coordinate of `s₋₁(a)` recovers `a`: `d₀(s₋₁(a)) = a`. -/
@[simp]
theorem hochschildFace_zero_cyclicExtraDegeneracy {M : Type u} [MulOneClass M] {n : ℕ}
    (a : Fin (n + 1) → M) :
    TauCeti.hochschildFace 0 (cyclicExtraDegeneracy a) = a := by
  rw [← Fin.castSucc_zero, TauCeti.hochschildFace_castSucc, Fin.castSucc_zero,
    cyclicExtraDegeneracy_def, Fin.contractNth_zero_cons, one_mul, Fin.cons_self_tail]

/-- Contracting the wrap-around face of `s₋₁(a)` rotates `a` forward by one step:
`d_{n+1}(s₋₁(a)) = tₙ(a)`. -/
theorem hochschildFace_last_cyclicExtraDegeneracy {M : Type u} [MulOneClass M] {n : ℕ}
    (a : Fin (n + 1) → M) :
    TauCeti.hochschildFace (Fin.last (n + 1)) (cyclicExtraDegeneracy a) =
      cyclicRotation M n a := by
  rw [TauCeti.hochschildFace_last, cyclicExtraDegeneracy_zero, mul_one]
  funext k
  cases k using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, cyclicRotation_zero_apply, ← Fin.succ_last, cyclicExtraDegeneracy_succ]
  | succ k =>
    rw [Fin.cons_succ, cyclicRotation_succ_apply, cyclicExtraDegeneracy_succ]

/-- The extra initial degeneracy commutes with every standard degeneracy via index shift:
`s₋₁(sᵢ(a)) = s_{i+1}(s₋₁(a))`. -/
theorem cyclicExtraDegeneracy_cyclicDegeneracy {M : Type u} [One M] {n : ℕ}
    (i : Fin (n + 1)) (a : Fin (n + 1) → M) :
    cyclicExtraDegeneracy (cyclicDegeneracy i a) =
      cyclicDegeneracy i.succ (cyclicExtraDegeneracy a) := by
  rw [cyclicExtraDegeneracy_def, cyclicExtraDegeneracy_def, cyclicDegeneracy_def,
    cyclicDegeneracy_def, Fin.insertNth_succ_cons]

/-- Non-boundary interior faces commute with the extra initial degeneracy:
`d_{k+1}(s₋₁(b)) = s₋₁(dₖ(b))` for `0 ≤ k ≤ n`. -/
theorem hochschildFace_succ_castSucc_cyclicExtraDegeneracy {M : Type u} [MulOneClass M] {n : ℕ}
    (k : Fin (n + 1)) (b : Fin (n + 2) → M) :
    TauCeti.hochschildFace k.succ.castSucc (cyclicExtraDegeneracy b) =
      cyclicExtraDegeneracy (TauCeti.hochschildFace k.castSucc b) := by
  rw [TauCeti.hochschildFace_castSucc, TauCeti.hochschildFace_castSucc,
    cyclicExtraDegeneracy_def, cyclicExtraDegeneracy_def, ← Fin.succ_castSucc,
    Fin.contractNth_succ_cons]

/-- Connes' zeroth face-rotation law `d₀(t_{n+1}(a)) = d_{n+1}(a)`. -/
theorem hochschildFace_zero_cyclicRotation {M : Type u} [Mul M] {n : ℕ}
    (a : Fin (n + 2) → M) :
    TauCeti.hochschildFace 0 (cyclicRotation M (n + 1) a) =
      TauCeti.hochschildFace (Fin.last (n + 1)) a :=
  TauCeti.hochschildFace_zero_comp_finRotate_symm a

/-- Connes' positive face-rotation commutation law `d_{i+1}(t_{n+1}(a)) = tₙ(dᵢ(a))`. -/
theorem hochschildFace_succ_cyclicRotation {M : Type u} [Mul M] {n : ℕ}
    (i : Fin (n + 1)) (a : Fin (n + 2) → M) :
    TauCeti.hochschildFace i.succ (cyclicRotation M (n + 1) a) =
      cyclicRotation M n (TauCeti.hochschildFace i.castSucc a) :=
  TauCeti.hochschildFace_succ_comp_finRotate_symm i a

/-- Connes' positive degeneracy-rotation commutation law `s_{j+1}(tₙ(b)) = t_{n+1}(sⱼ(b))` for
`0 ≤ j ≤ n - 1`. -/
theorem cyclicDegeneracy_succ_cyclicRotation {M : Type u} [One M] {n : ℕ}
    (j : Fin n) (b : Fin (n + 1) → M) :
    cyclicDegeneracy j.succ (cyclicRotation M n b) =
      cyclicRotation M (n + 1) (cyclicDegeneracy j.castSucc b) := by
  obtain ⟨c, hc⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ b 0) b
  obtain rfl : b = fun k : Fin _ ↦ c k := hc.symm
  rw [cyclicRotation_comp_val, cyclicDegeneracy_comp_val]
  rw [cyclicDegeneracy_comp_val (b := fun t ↦ if t = 0 then c n else c (t - 1)),
    cyclicRotation_comp_val (b := fun t ↦
      if t < (j.castSucc : ℕ) + 1 then c t
      else if t = (j.castSucc : ℕ) + 1 then 1 else c (t - 1))]
  funext k
  have hj : (j : ℕ) < n := j.isLt
  have _hk : (k : ℕ) < n + 2 := k.isLt
  simp only [Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | rfl

/-- Connes' initial degeneracy-rotation law `s₀(tₙ(b)) = t_{n+1}²(sₙ(b))`. -/
theorem cyclicDegeneracy_zero_cyclicRotation {M : Type u} [One M] {n : ℕ}
    (b : Fin (n + 1) → M) :
    cyclicDegeneracy 0 (cyclicRotation M n b) =
      (cyclicRotation M (n + 1) ^ 2) (cyclicDegeneracy (Fin.last n) b) := by
  rw [sq, Equiv.Perm.mul_apply, cyclicRotation_cyclicDegeneracy_last]
  funext k
  cases k using Fin.cases with
  | zero =>
    rw [cyclicDegeneracy_zero_apply, cyclicRotation_zero_apply, cyclicRotation_zero_apply,
      ← Fin.succ_last, cyclicExtraDegeneracy_succ]
  | succ k =>
    cases k using Fin.cases with
    | zero =>
      rw [cyclicDegeneracy_succ_self, cyclicRotation_succ_apply, Fin.castSucc_zero,
        cyclicExtraDegeneracy_zero]
    | succ k =>
      have hk : k.succ.succ = (0 : Fin (n + 1)).succ.succAbove k.succ := by
        rw [Fin.succAbove_succ_of_lt _ _ (Fin.succ_pos k)]
      rw [hk, cyclicDegeneracy_succAbove_apply, ← hk,
        cyclicRotation_succ_apply, cyclicRotation_succ_apply,
        Fin.castSucc_succ, cyclicExtraDegeneracy_succ]

/-- Upper face-degeneracy simplicial identity `d_{i+1}(sⱼ(a)) = sⱼ(dᵢ(a))` for `j < i`. -/
theorem hochschildFace_cyclicDegeneracy_of_gt {M : Type u} [MulOneClass M] {n : ℕ}
    {i : Fin (n + 2)} {j : Fin (n + 1)} (hij : j.castSucc < i) (a : Fin (n + 2) → M) :
    TauCeti.hochschildFace i.succ (cyclicDegeneracy j.castSucc a) =
      cyclicDegeneracy j (TauCeti.hochschildFace i a) := by
  induction i using Fin.lastCases with
  | last =>
    have hj_ne_last : j.castSucc.succ ≠ Fin.last (n + 2) := fun h ↦ by
      rw [← Fin.succ_last, Fin.succ_inj] at h
      exact (ne_of_lt hij) h
    rw [Fin.succ_last, TauCeti.hochschildFace_last, TauCeti.hochschildFace_last,
      cyclicDegeneracy_zero_apply, cyclicDegeneracy_def,
      Fin.insertNth_apply_last_of_ne_last hj_ne_last, cyclicDegeneracy_def]
    symm
    rw [Fin.insertNth_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [Fin.cons_succ, Fin.insertNth_apply_same (α := fun _ ↦ M)]
    · funext k
      cases k using Fin.cases with
      | zero =>
        rw [Fin.removeNth_apply, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j),
          Fin.cons_zero, Fin.cons_zero]
      | succ k =>
        rw [Fin.removeNth_apply, Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ]
        have hidx : (j.succAbove k).castSucc.succ =
            j.castSucc.succ.succAbove k.castSucc.succ := by
          rcases lt_or_ge k.castSucc j with hlt | hge
          · have hlt' : k.castSucc.succ.castSucc < j.castSucc.succ := by
              rw [Fin.succ_castSucc]
              exact Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hlt)
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_of_castSucc_lt _ _ hlt',
              Fin.succ_castSucc]
          · have hge' : j.castSucc.succ ≤ k.castSucc.succ.castSucc := by
              rw [Fin.succ_castSucc]
              exact Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr hge)
            rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.succAbove_of_le_castSucc _ _ hge',
              Fin.castSucc_succ]
        rw [hidx, Fin.insertNth_apply_succAbove (α := fun _ ↦ M)]
  | cast i' =>
    obtain ⟨b, hb⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ a 0) a
    obtain rfl : a = fun k : Fin _ ↦ b k := hb.symm
    rw [Fin.succ_castSucc, cyclicDegeneracy_comp_val, hochschildFace_castSucc_comp_val]
    rw [hochschildFace_castSucc_comp_val (b := fun t ↦
        if t < (j.castSucc : ℕ) + 1 then b t
        else if t = (j.castSucc : ℕ) + 1 then 1 else b (t - 1)),
      cyclicDegeneracy_comp_val (b := fun t ↦
        if t < i' then b t else if t = i' then b t * b (t + 1) else b (t + 1))]
    funext k
    have hij' : (j : ℕ) < i' := Fin.castSucc_lt_castSucc_iff.mp hij
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first
      | omega
      | rfl
      | (exact congrArg b (by omega))
      | (exact congrArg₂ (· * ·) rfl (congrArg b (by omega)))

/-- Postcomposition with any `1`-preserving map commutes with `cyclicDegeneracy`. -/
theorem comp_cyclicDegeneracy {M : Type u} {N : Type v} {F : Type*} [One M] [One N]
    [FunLike F M N] [OneHomClass F M N] (f : F) {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 1) → M) :
    f ∘ cyclicDegeneracy i a = cyclicDegeneracy i (f ∘ a) := by
  symm
  rw [cyclicDegeneracy_def, cyclicDegeneracy_def, Fin.insertNth_eq_iff]
  refine ⟨by simp [map_one], ?_⟩
  ext k
  simp [Fin.removeNth]

/-- Postcomposition with any `1`-preserving map commutes with `cyclicExtraDegeneracy`. -/
theorem comp_cyclicExtraDegeneracy {M : Type u} {N : Type v} {F : Type*} [One M] [One N]
    [FunLike F M N] [OneHomClass F M N] (f : F) {n : ℕ} (a : Fin (n + 1) → M) :
    f ∘ cyclicExtraDegeneracy a = cyclicExtraDegeneracy (f ∘ a) := by
  rw [cyclicExtraDegeneracy_def, cyclicExtraDegeneracy_def, Fin.comp_cons, map_one]

/-- Postcomposition with any map `f : M → N` commutes with Connes' cyclic rotation. -/
theorem comp_cyclicRotation {M : Type u} {N : Type v} (f : M → N) {n : ℕ} (a : Fin (n + 1) → M) :
    f ∘ cyclicRotation M n a = cyclicRotation N n (f ∘ a) :=
  (rfl)

end Identities

/-! ### The cyclic nerve simplicial set and its functoriality -/

section SimplicialNerve

/-- The `n`-th tuple functor `MonCat.{u} ⥤ Type u` sending `M` to `Fin (n + 1) → M`. Exposed so
that dependent simplex types of `Monoid.cyclicNerve` compute definitionally. -/
@[expose] def cyclicNerveStage (n : ℕ) : MonCat.{u} ⥤ Type u where
  obj M := Fin (n + 1) → M
  map f := TypeCat.ofHom (fun a ↦ f.hom ∘ a)

/-- The `i`-th Hochschild face natural transformation between cyclic nerve stages. -/
def cyclicNerveFaceNatTrans {n : ℕ} (i : Fin (n + 2)) :
    cyclicNerveStage.{u} (n + 1) ⟶ cyclicNerveStage.{u} n where
  app _ := TypeCat.ofHom (TauCeti.hochschildFace i)
  naturality _ _ f := by
    ext a
    exact (TauCeti.comp_hochschildFace f.hom i a).symm

/-- The `i`-th cyclic degeneracy natural transformation between cyclic nerve stages. -/
def cyclicNerveDegeneracyNatTrans {n : ℕ} (i : Fin (n + 1)) :
    cyclicNerveStage.{u} n ⟶ cyclicNerveStage.{u} (n + 1) where
  app _ := TypeCat.ofHom (cyclicDegeneracy i)
  naturality _ _ f := by
    ext a
    exact (comp_cyclicDegeneracy f.hom i a).symm

/-- Quiver prefunctor assigning cyclic nerve stages, faces, and degeneracies to the generating
morphisms of `FreeSimplexQuiver`. -/
@[expose] def cyclicNerveQuiver : FreeSimplexQuiver ⥤q (MonCat.{u} ⥤ Type u)ᵒᵖ where
  obj n := op (cyclicNerveStage.{u} n.len)
  map g := match g with
    | .δ i => (cyclicNerveFaceNatTrans.{u} i).op
    | .σ i => (cyclicNerveDegeneracyNatTrans.{u} i).op

private abbrev cyclicNervePaths : Paths FreeSimplexQuiver ⥤ (MonCat.{u} ⥤ Type u)ᵒᵖ :=
  Paths.lift cyclicNerveQuiver.{u}

private lemma cyclicNervePaths_map {a b : FreeSimplexQuiver} (f : a ⟶ b) :
    cyclicNervePaths.{u}.map ((Paths.of _).map f) = cyclicNerveQuiver.{u}.map f :=
  Paths.lift_toPath _ f

private lemma cyclicNervePaths_respects :
    ∀ ⦃a b : Paths FreeSimplexQuiver⦄ (f g : a ⟶ b),
      FreeSimplexQuiver.homRel f g →
        cyclicNervePaths.{u}.map f = cyclicNervePaths.{u}.map g := by
  intro _ _ _ _ h
  cases h
  all_goals simp only [Functor.map_comp, cyclicNervePaths_map]
  all_goals apply Quiver.Hom.unop_inj; ext M a
  case δ_comp_δ H => exact TauCeti.hochschildFace_hochschildFace H a
  case δ_comp_σ_of_le H => exact hochschildFace_cyclicDegeneracy_of_le H a
  case δ_comp_σ_self => exact hochschildFace_castSucc_cyclicDegeneracy_self _ a
  case δ_comp_σ_succ => exact hochschildFace_succ_cyclicDegeneracy_self _ a
  case δ_comp_σ_of_gt H => exact hochschildFace_cyclicDegeneracy_of_gt H a
  case σ_comp_σ H => exact (cyclicDegeneracy_cyclicDegeneracy H a).symm

/-- Functor on the generator-and-relation simplex category `SimplexCategoryGenRel` obtained by
lifting `Monoid.cyclicNerveQuiver` across the simplicial identities. -/
@[expose] def cyclicNervePresentation :
    SimplexCategoryGenRel ⥤ (MonCat.{u} ⥤ Type u)ᵒᵖ :=
  CategoryTheory.Quotient.lift FreeSimplexQuiver.homRel (Paths.lift cyclicNerveQuiver.{u})
    (by exact cyclicNervePaths_respects.{u})

private lemma cyclicNervePresentation_map {a b : FreeSimplexQuiver} (f : a ⟶ b) :
    cyclicNervePresentation.{u}.map
        ((CategoryTheory.Quotient.functor FreeSimplexQuiver.homRel).map ((Paths.of _).map f)) =
      cyclicNerveQuiver.{u}.map f := by
  dsimp only [cyclicNervePresentation]
  rw [CategoryTheory.Quotient.lift_map_functor_map]
  exact cyclicNervePaths_map f

private lemma cyclicNervePresentation_map_δ {n : ℕ} (i : Fin (n + 2)) :
    cyclicNervePresentation.{u}.map (SimplexCategoryGenRel.δ i) =
      (cyclicNerveFaceNatTrans.{u} i).op :=
  cyclicNervePresentation_map (FreeSimplexQuiver.δ i)

private lemma cyclicNervePresentation_map_σ {n : ℕ} (i : Fin (n + 1)) :
    cyclicNervePresentation.{u}.map (SimplexCategoryGenRel.σ i) =
      (cyclicNerveDegeneracyNatTrans.{u} i).op :=
  cyclicNervePresentation_map (FreeSimplexQuiver.σ i)

/-- The cyclic nerve functor `MonCat.{u} ⥤ SSet.{u}` sending a bundled monoid `M` to its cyclic
nerve `B^cyc_•(M)` and a monoid homomorphism `f` to postcomposition `(f ∘ ·)` in each degree. -/
@[expose] noncomputable def cyclicNerveFunctor : MonCat.{u} ⥤ SSet.{u} :=
  (SimplexCategoryGenRel.fromSimplexCategory ⋙ cyclicNervePresentation.{u}).leftOp.flip

/-- The cyclic nerve (or Hochschild nerve) `B^cyc_•(M)` of an associative monoid `M`, a simplicial
set with `n`-simplices `Fin (n + 1) → M`, face maps `TauCeti.hochschildFace i`, and degeneracy maps
`Monoid.cyclicDegeneracy i`. -/
@[expose] noncomputable def cyclicNerve (M : Type u) [Monoid M] : SSet.{u} :=
  cyclicNerveFunctor.obj (MonCat.of M)

/-- The `n`-simplices of `Monoid.cyclicNerve M` are tuples `Fin (n + 1) → M`. -/
@[simp]
theorem cyclicNerve_obj_mk (M : Type u) [Monoid M] (n : ℕ) :
    (cyclicNerve M) _⦋n⦌ = (Fin (n + 1) → M) :=
  (rfl)

/-- The `i`-th face map of `Monoid.cyclicNerve M` is `TauCeti.hochschildFace i`. -/
@[simp]
theorem cyclicNerve_δ (M : Type u) [Monoid M] {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 2) → M) :
    (cyclicNerve M).δ i a = TauCeti.hochschildFace i a := by
  have hmap : (cyclicNerve M).δ i = TypeCat.ofHom (TauCeti.hochschildFace i) := by
    simp only [SimplicialObject.δ, cyclicNerve, cyclicNerveFunctor, Functor.flip_obj_map,
      Functor.leftOp_map, Functor.comp_map, Quiver.Hom.unop_op,
      SimplexCategoryGenRel.fromSimplexCategory_map_δ]
    exact congrArg (fun φ ↦ φ.unop.app (MonCat.of M)) (cyclicNervePresentation_map_δ i)
  rw [hmap]
  rfl

/-- The `i`-th degeneracy map of `Monoid.cyclicNerve M` is `Monoid.cyclicDegeneracy i`. -/
@[simp]
theorem cyclicNerve_σ (M : Type u) [Monoid M] {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 1) → M) :
    (cyclicNerve M).σ i a = cyclicDegeneracy i a := by
  have hmap : (cyclicNerve M).σ i = TypeCat.ofHom (cyclicDegeneracy i) := by
    simp only [SimplicialObject.σ, cyclicNerve, cyclicNerveFunctor, Functor.flip_obj_map,
      Functor.leftOp_map, Functor.comp_map, Quiver.Hom.unop_op,
      SimplexCategoryGenRel.fromSimplexCategory_map_σ]
    exact congrArg (fun φ ↦ φ.unop.app (MonCat.of M)) (cyclicNervePresentation_map_σ i)
  rw [hmap]
  rfl

/-- Morphism of cyclic nerves `B^cyc_•(f) : cyclicNerve M ⟶ cyclicNerve N` induced by a monoid
homomorphism `f : M →* N`, acting in degree `n` by postcomposition `a ↦ f ∘ a`. -/
@[expose] noncomputable def cyclicNerveMap {M N : Type u} [Monoid M] [Monoid N] (f : M →* N) :
    cyclicNerve M ⟶ cyclicNerve N :=
  cyclicNerveFunctor.map (MonCat.ofHom f)

/-- In degree `n`, `Monoid.cyclicNerveMap f` acts on `a` by postcomposition `f ∘ a`. -/
@[simp]
theorem cyclicNerveMap_app_mk {M N : Type u} [Monoid M] [Monoid N] (f : M →* N) (n : ℕ)
    (a : Fin (n + 1) → M) :
    (cyclicNerveMap f).app (Opposite.op ⦋n⦌) a = f ∘ a :=
  (rfl)

/-- `Monoid.cyclicNerveMap` sends the identity monoid homomorphism to `𝟙 (cyclicNerve M)`. -/
@[simp]
theorem cyclicNerveMap_id (M : Type u) [Monoid M] :
    cyclicNerveMap (MonoidHom.id M) = 𝟙 (cyclicNerve M) := by
  rw [cyclicNerveMap, MonCat.ofHom_id, CategoryTheory.Functor.map_id]
  rfl

/-- `Monoid.cyclicNerveMap` sends composition of monoid homomorphisms to composition in `SSet`. -/
@[simp]
theorem cyclicNerveMap_comp {M N P : Type u} [Monoid M] [Monoid N] [Monoid P]
    (f : M →* N) (g : N →* P) :
    cyclicNerveMap (g.comp f) = cyclicNerveMap f ≫ cyclicNerveMap g := by
  rw [cyclicNerveMap, MonCat.ofHom_comp, CategoryTheory.Functor.map_comp]
  rfl

/-- On objects, `Monoid.cyclicNerveFunctor` sends `M` to `Monoid.cyclicNerve M`. -/
@[simp]
theorem cyclicNerveFunctor_obj (M : MonCat.{u}) :
    cyclicNerveFunctor.obj M = cyclicNerve M :=
  (rfl)

/-- On morphisms, `Monoid.cyclicNerveFunctor` sends `f` to `Monoid.cyclicNerveMap f.hom`. -/
@[simp]
theorem cyclicNerveFunctor_map {M N : MonCat.{u}} (f : M ⟶ N) :
    cyclicNerveFunctor.map f = cyclicNerveMap f.hom :=
  (rfl)

/-- Isomorphism of cyclic nerves `cyclicNerve M ≅ cyclicNerve N` induced by a multiplicative
equivalence `e : M ≃* N`. -/
noncomputable def cyclicNerveIso {M N : Type u} [Monoid M] [Monoid N] (e : M ≃* N) :
    cyclicNerve M ≅ cyclicNerve N where
  hom := cyclicNerveMap e.toMonoidHom
  inv := cyclicNerveMap e.symm.toMonoidHom
  hom_inv_id := by
    rw [← cyclicNerveMap_comp]
    have he : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id M := by ext; simp
    rw [he, cyclicNerveMap_id]
  inv_hom_id := by
    rw [← cyclicNerveMap_comp]
    have he : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id N := by ext; simp
    rw [he, cyclicNerveMap_id]

/-- The forward morphism of `Monoid.cyclicNerveIso e` is `Monoid.cyclicNerveMap e.toMonoidHom`. -/
@[simp]
theorem cyclicNerveIso_hom {M N : Type u} [Monoid M] [Monoid N] (e : M ≃* N) :
    (cyclicNerveIso e).hom = cyclicNerveMap e.toMonoidHom :=
  (rfl)

/-- The inverse morphism of `Monoid.cyclicNerveIso e` is `cyclicNerveMap e.symm.toMonoidHom`. -/
@[simp]
theorem cyclicNerveIso_inv {M N : Type u} [Monoid M] [Monoid N] (e : M ≃* N) :
    (cyclicNerveIso e).inv = cyclicNerveMap e.symm.toMonoidHom :=
  (rfl)

/-- `Monoid.cyclicNerveIso` sends `MulEquiv.refl M` to `Iso.refl (cyclicNerve M)`. -/
@[simp]
theorem cyclicNerveIso_refl (M : Type u) [Monoid M] :
    cyclicNerveIso (MulEquiv.refl M) = Iso.refl (cyclicNerve M) := by
  ext : 1
  exact cyclicNerveMap_id M

/-- Symmetry of `Monoid.cyclicNerveIso e` corresponds to `e.symm`. -/
@[simp]
theorem cyclicNerveIso_symm {M N : Type u} [Monoid M] [Monoid N] (e : M ≃* N) :
    (cyclicNerveIso e).symm = cyclicNerveIso e.symm :=
  (rfl)

/-- `Monoid.cyclicNerveIso` sends transitivity of equivalences to isomorphism composition. -/
@[simp]
theorem cyclicNerveIso_trans {M N P : Type u} [Monoid M] [Monoid N] [Monoid P]
    (e₁ : M ≃* N) (e₂ : N ≃* P) :
    cyclicNerveIso (e₁.trans e₂) = cyclicNerveIso e₁ ≪≫ cyclicNerveIso e₂ := by
  ext : 1
  exact cyclicNerveMap_comp e₁.toMonoidHom e₂.toMonoidHom

end SimplicialNerve

/-! ### Cyclic group action on `n`-simplices and faithfulness -/

section CyclicAction

/-- Group homomorphism `Multiplicative (ZMod (n + 1)) →* Equiv.Perm (Fin (n + 1) → M)` sending
`Multiplicative.ofAdd r` to the `r.val`-th iterate `cyclicRotation M n ^ r.val` of Connes' cyclic
rotation. -/
def cyclicRotationHom (M : Type u) (n : ℕ) :
    Multiplicative (ZMod (n + 1)) →* Equiv.Perm (Fin (n + 1) → M) where
  toFun g := cyclicRotation M n ^ g.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    rw [toAdd_mul, ZMod.val_add]
    have hpow : cyclicRotation M n ^
        ((x.toAdd.val + y.toAdd.val) % (n + 1) +
          (n + 1) * ((x.toAdd.val + y.toAdd.val) / (n + 1))) =
        cyclicRotation M n ^ (x.toAdd.val + y.toAdd.val) :=
      congrArg (cyclicRotation M n ^ ·) (Nat.mod_add_div (x.toAdd.val + y.toAdd.val) (n + 1))
    rw [pow_add, pow_mul, cyclicRotation_pow_self, one_pow, mul_one, pow_add] at hpow
    exact hpow

/-- Definitional evaluation of `Monoid.cyclicRotationHom M n g` as
`cyclicRotation M n ^ g.toAdd.val`. -/
theorem cyclicRotationHom_def (M : Type u) (n : ℕ) (g : Multiplicative (ZMod (n + 1))) :
    cyclicRotationHom M n g = cyclicRotation M n ^ g.toAdd.val :=
  (rfl)

/-- `Monoid.cyclicRotationHom M n` sends `Multiplicative.ofAdd r` to
`cyclicRotation M n ^ r.val`. -/
@[simp, grind =]
theorem cyclicRotationHom_ofAdd_apply (M : Type u) (n : ℕ) (r : ZMod (n + 1)) :
    cyclicRotationHom M n (Multiplicative.ofAdd r) = cyclicRotation M n ^ r.val :=
  (rfl)

/-- `Monoid.cyclicRotationHom M n` sends the generator `Multiplicative.ofAdd 1` to
`cyclicRotation M n`. -/
@[grind =]
theorem cyclicRotationHom_ofAdd_one (M : Type u) (n : ℕ) :
    cyclicRotationHom M n (Multiplicative.ofAdd 1) = cyclicRotation M n := by
  rcases n with _ | n
  · have h1 : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
    rw [h1, cyclicRotationHom_ofAdd_apply, ZMod.val_zero, pow_zero]
    ext a i
    fin_cases i
    simp [cyclicRotation_def]
  · have : Fact (1 < n + 2) := ⟨by omega⟩
    rw [cyclicRotationHom_ofAdd_apply, ZMod.val_one, pow_one]

/-- When `M` is nontrivial, the `Multiplicative (ZMod (n + 1))`-action on `(Fin (n + 1) → M)` via
Connes' cyclic rotation is faithful in every degree `n ≥ 0`. -/
theorem cyclicRotationHom_injective {M : Type u} [Nontrivial M] (n : ℕ) :
    Function.Injective (cyclicRotationHom M n) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨r, rfl⟩ : ∃ r : ZMod (n + 1), Multiplicative.ofAdd r = g := ⟨g.toAdd, rfl⟩
  rw [cyclicRotationHom_ofAdd_apply] at hg
  by_contra hr
  have hr_ne : r ≠ 0 := fun h0 ↦ hr (by simp [h0])
  have hval_pos : 0 < r.val := ZMod.val_pos.mpr hr_ne
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  let a : Fin (n + 1) → M := fun i ↦ if i = 0 then x else y
  have heval := congrArg (fun σ : Equiv.Perm (Fin (n + 1) → M) ↦ σ a ⟨r.val, r.val_lt⟩) hg
  dsimp only [Equiv.Perm.one_apply] at heval
  rw [cyclicRotation_pow_apply, Function.comp_apply] at heval
  have hidx : (finRotate (n + 1) ^ r.val).symm ⟨r.val, r.val_lt⟩ = 0 := by
    rw [Equiv.symm_apply_eq]
    ext
    rw [Fin.coe_finRotate_pow, Fin.val_zero, zero_add, Nat.mod_eq_of_lt r.val_lt]
  rw [hidx] at heval
  have hne0 : (⟨r.val, r.val_lt⟩ : Fin (n + 1)) ≠ 0 := fun h0 ↦
    hval_pos.ne' (congrArg Fin.val h0)
  simp only [a, ↓reduceIte, hne0] at heval
  exact hxy heval

/-- When `M` is nontrivial and `1 ≤ n`, Connes' cyclic rotation `cyclicRotation M n` is nontrivial
(`cyclicRotation M n ≠ 1`). -/
theorem cyclicRotation_ne_one {M : Type u} [Nontrivial M] {n : ℕ} (hn : 1 ≤ n) :
    cyclicRotation M n ≠ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_of_le' hn
  intro h
  have h1 : cyclicRotationHom M (m + 1) (.ofAdd 1) = cyclicRotationHom M (m + 1) 1 := by
    rw [cyclicRotationHom_ofAdd_one, h, map_one]
  have heq := cyclicRotationHom_injective (M := M) (m + 1) h1
  have h10 : (1 : ZMod (m + 2)) = 0 := Multiplicative.ofAdd.injective heq
  have : Fact (1 < m + 2) := ⟨by omega⟩
  exact one_ne_zero h10

/-- Concrete positive witness on the nontrivial monoid `Multiplicative ℤ` in degree `1`: constant
`1`-simplices of `cyclicNerve (Multiplicative ℤ)` are fixed by Connes' cyclic rotation. -/
theorem exists_cyclicRotation_fixed_multiplicativeInt :
    ∃ a : (cyclicNerve (Multiplicative ℤ)) _⦋1⦌,
      cyclicRotation (Multiplicative ℤ) 1 a = a :=
  ⟨fun _ ↦ Multiplicative.ofAdd (1 : ℤ), rfl⟩

/-- Concrete negative witness on the nontrivial monoid `Multiplicative ℤ` in degree `1`:
non-constant `1`-simplices of `cyclicNerve (Multiplicative ℤ)` are moved by Connes' cyclic
rotation. -/
theorem exists_cyclicRotation_moved_multiplicativeInt :
    ∃ a : (cyclicNerve (Multiplicative ℤ)) _⦋1⦌,
      cyclicRotation (Multiplicative ℤ) 1 a ≠ a := by
  let a : Fin 2 → Multiplicative ℤ :=
    Fin.cons (Multiplicative.ofAdd (0 : ℤ)) (fun _ ↦ Multiplicative.ofAdd (1 : ℤ))
  refine ⟨a, fun h ↦ ?_⟩
  have h0 : cyclicRotation (Multiplicative ℤ) 1 a 0 = a 0 := congrFun h 0
  rw [cyclicRotation_zero_apply] at h0
  exact zero_ne_one (Multiplicative.ofAdd.injective h0.symm)

end CyclicAction

end PaperLib.Monoid
