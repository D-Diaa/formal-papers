module

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Basic

/-!
# Cylindric Loops, Skew Diagrams, Horizontal Strips, and Rook Strips

Foundational combinatorics of `(k, m)`-cylindric loops (weakly decreasing integer sequences
periodic with respect to the cylinder vector `(k, -m)` of period `k + m`), their correspondence
with Young diagrams inside the `k × m` rectangle, value/row/diagonal shift actions, cylindric
skew diagrams in the fundamental strip `Fin k × ℤ`, cylindric horizontal strips, and cylindric
rook strips.

## Main definitions

- `PaperLib.CylindricLoop`: weakly decreasing maps `θ : ℤ → ℤ` satisfying `θ (i + k) = θ i - m`,
  with `DFunLike`, `@[ext]`, `PartialOrder`, `Lattice`, and (for `[NeZero k]`) constructive
  `DecidableEq`, `DecidableLE`, `LocallyFiniteOrder`, and `PaperLib.CylindricLoop.ofFin`.
- `PaperLib.CylindricLoop.ofBoxDiagram`, `PaperLib.CylindricLoop.shiftVal`,
  `PaperLib.CylindricLoop.shiftRow`, `PaperLib.CylindricLoop.shiftDiag`: periodic extension of a
  `YoungDiagram.BoxDiagram k m` shifted by `d : ℤ`, and value, row, and diagonal `(1, 1)`
  translations on cylindric loops.
- `PaperLib.CylindricLoop.skewBoxes`, `PaperLib.CylindricLoop.skewCard`,
  `PaperLib.CylindricLoop.boxContent`: fundamental-strip box finset
  `{(i, j) ∈ Fin k × ℤ | η i ≤ j < θ i}`, its cardinality, and box content.
- `PaperLib.CylindricLoop.IsCylindricHorizStrip`, `PaperLib.CylindricLoop.IsCylindricRookStrip`,
  `PaperLib.CylindricLoop.rookStripsBelow`, `PaperLib.CylindricLoop.rookStripsAbove`,
  `PaperLib.CylindricLoop.horizStripsBetween`: cylindric horizontal and rook strips and their
  enumeration finsets.

## Main results

- `PaperLib.CylindricLoop.ofBoxDiagram_injective`,
  `PaperLib.CylindricLoop.ofBoxDiagram_le_ofBoxDiagram_iff`,
  `PaperLib.CylindricLoop.mem_range_ofBoxDiagram_zero_iff`, `PaperLib.CylindricLoop.shiftRow_k`,
  `PaperLib.CylindricLoop.shiftRow_ofBoxDiagram_zero_k`: correspondence with box diagrams and shift
  identities.
- `PaperLib.CylindricLoop.skewCard_add`, `PaperLib.CylindricLoop.skewCard_shiftVal`,
  `PaperLib.CylindricLoop.skewCard_shiftRow`, `PaperLib.CylindricLoop.skewCard_shiftDiag`:
  additivity and shift invariance of skew box cardinality.
- `PaperLib.CylindricLoop.isCylindricHorizStrip_iff_fin`,
  `PaperLib.CylindricLoop.isCylindricRookStrip_iff_fin`,
  `PaperLib.CylindricLoop.skewCard_le_of_isCylindricRookStrip`: finite-strip characterizations and
  cardinality bounds for cylindric horizontal and rook strips.

## References

- A. Postnikov, *Affine approach to quantum Schubert calculus*, Duke Math. J. **128** (2005),
  no. 3, 473–509, DOI `10.1215/s0012-7094-04-12832-5`.
- P. McNamara, *Cylindric skew Schur functions*, Adv. Math. **205** (2006), no. 1, 275–312,
  DOI `10.1016/j.aim.2005.07.011`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge Univ. Press, 1999,
  DOI `10.1017/cbo9780511609589`.
-/

public section

namespace PaperLib

/-- A `(k, m)`-cylindric loop: a weakly decreasing sequence `θ : ℤ → ℤ` satisfying the cylinder
periodicity `θ (i + k) = θ i - m`. -/
@[ext]
structure CylindricLoop (k m : ℕ) where
  /-- Underlying integer sequence of the cylindric loop. -/
  toFun : ℤ → ℤ
  /-- Weakly decreasing condition along rows. -/
  antitone' : Antitone toFun
  /-- Cylinder periodicity along the period vector `(k, -m)`. -/
  periodic' : ∀ i : ℤ, toFun (i + k) = toFun i - m

namespace CylindricLoop

section Basic

variable {k m : ℕ}

/-- Function-like coercion instance for `CylindricLoop`. -/
instance instDFunLike : DFunLike (CylindricLoop k m) ℤ (fun _ ↦ ℤ) where
  coe := CylindricLoop.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =]
theorem coe_mk (f : ℤ → ℤ) (h₁ : Antitone f) (h₂ : ∀ i : ℤ, f (i + k) = f i - m) :
    ⇑(⟨f, h₁, h₂⟩ : CylindricLoop k m) = f := (rfl)

/-- Pointwise extensionality for `CylindricLoop`. -/
theorem ext_iff' {θ₁ θ₂ : CylindricLoop k m} : θ₁ = θ₂ ↔ ∀ i : ℤ, θ₁ i = θ₂ i :=
  DFunLike.ext_iff

/-- A cylindric loop is weakly decreasing. -/
theorem antitone (θ : CylindricLoop k m) : Antitone θ := θ.antitone'

/-- Cylinder periodicity: shifting the row index by `+k` decreases the value by `m`. -/
@[simp, grind =]
theorem periodic (θ : CylindricLoop k m) (i : ℤ) : θ (i + k) = θ i - m := θ.periodic' i

/-- Backward cylinder periodicity: shifting the row index by `-k` increases the value by `m`. -/
@[simp, grind =]
theorem periodic_sub (θ : CylindricLoop k m) (i : ℤ) : θ (i - k) = θ i + m := by
  have h := θ.periodic (i - k)
  rw [sub_add_cancel] at h
  omega

/-- Multi-period shift formula: `θ (i + q * k) = θ i - q * m` for all `q : ℤ`. -/
theorem periodic_add_mul (θ : CylindricLoop k m) (i q : ℤ) :
    θ (i + q * k) = θ i - q * m := by
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : i + ((n : ℤ) + 1) * k = (i + (n : ℤ) * k) + k := by ring
    rw [h1, θ.periodic, ih]; ring
  | pred n ih =>
    have h1 : i + (-(n : ℤ) - 1) * k = (i + (-(n : ℤ)) * k) - k := by ring
    rw [h1, θ.periodic_sub, ih]; ring

/-- Reduction of `θ i` to the fundamental strip `0 ≤ i % k < k`. -/
theorem periodic_emod (θ : CylindricLoop k m) (i : ℤ) :
    θ i = θ (i % k) - (i / k) * m := by
  have hdiv : i = i % k + (i / k) * k := by
    have := Int.emod_add_mul_ediv i k
    linarith
  conv_lhs => rw [hdiv]
  exact θ.periodic_add_mul (i % k) (i / k)

private def modFin [NeZero k] (i : ℤ) : Fin k :=
  ⟨(i % k).toNat, by
    have hk : (0 : ℤ) < k := Nat.cast_pos.mpr (NeZero.pos k)
    have := Int.emod_nonneg i (ne_of_gt hk)
    have := Int.emod_lt_of_pos i hk
    omega⟩

private theorem coe_modFin [NeZero k] (i : ℤ) : ((modFin (k := k) i : Fin k) : ℤ) = i % k := by
  have hk : (0 : ℤ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  exact Int.toNat_of_nonneg (Int.emod_nonneg i (ne_of_gt hk))

/-- Two cylindric loops with `k ≠ 0` are equal iff they agree on the fundamental strip `Fin k`. -/
theorem ext_fin [NeZero k] {θ₁ θ₂ : CylindricLoop k m}
    (h : ∀ i : Fin k, θ₁ i = θ₂ i) : θ₁ = θ₂ := by
  refine DFunLike.ext θ₁ θ₂ fun i ↦ ?_
  rw [θ₁.periodic_emod, θ₂.periodic_emod, ← coe_modFin (k := k) i, h (modFin i)]

/-- Pointwise partial order on `CylindricLoop k m`. -/
instance instPartialOrder : PartialOrder (CylindricLoop k m) :=
  PartialOrder.lift (fun θ : CylindricLoop k m ↦ (θ : ℤ → ℤ)) DFunLike.coe_injective

/-- Unfolds pointwise inequality on `CylindricLoop`. -/
theorem le_def {η θ : CylindricLoop k m} : (η ≤ θ) = ∀ i : ℤ, η i ≤ θ i := (rfl)

@[grind =]
theorem le_iff {η θ : CylindricLoop k m} : η ≤ θ ↔ ∀ i : ℤ, η i ≤ θ i := Iff.rfl

/-- On a `(k, m)` cylinder with `k ≠ 0`, `η ≤ θ` holds iff it holds on `Fin k`. -/
theorem le_iff_fin [NeZero k] {η θ : CylindricLoop k m} :
    η ≤ θ ↔ ∀ i : Fin k, η i ≤ θ i := by
  rw [le_iff]
  refine ⟨fun h i ↦ h i, fun h i ↦ ?_⟩
  rw [η.periodic_emod, θ.periodic_emod, ← coe_modFin (k := k) i]
  linarith [h (modFin i)]

/-- Pointwise lattice structure (max and min) on `CylindricLoop k m`. -/
instance instLattice : Lattice (CylindricLoop k m) where
  sup θ₁ θ₂ :=
    { toFun := fun i ↦ max (θ₁ i) (θ₂ i)
      antitone' := fun _ _ h ↦ max_le_max (θ₁.antitone h) (θ₂.antitone h)
      periodic' := fun i ↦ by rw [θ₁.periodic, θ₂.periodic]; omega }
  le_sup_left θ₁ θ₂ i := le_max_left (θ₁ i) (θ₂ i)
  le_sup_right θ₁ θ₂ i := le_max_right (θ₁ i) (θ₂ i)
  sup_le _ _ _ h₁ h₂ i := max_le (h₁ i) (h₂ i)
  inf θ₁ θ₂ :=
    { toFun := fun i ↦ min (θ₁ i) (θ₂ i)
      antitone' := fun _ _ h ↦ min_le_min (θ₁.antitone h) (θ₂.antitone h)
      periodic' := fun i ↦ by rw [θ₁.periodic, θ₂.periodic]; omega }
  inf_le_left θ₁ θ₂ i := min_le_left (θ₁ i) (θ₂ i)
  inf_le_right θ₁ θ₂ i := min_le_right (θ₁ i) (θ₂ i)
  le_inf _ _ _ h₁ h₂ i := le_min (h₁ i) (h₂ i)

@[simp, grind =]
theorem sup_apply (θ₁ θ₂ : CylindricLoop k m) (i : ℤ) : (θ₁ ⊔ θ₂) i = max (θ₁ i) (θ₂ i) := (rfl)

@[simp, grind =]
theorem inf_apply (θ₁ θ₂ : CylindricLoop k m) (i : ℤ) : (θ₁ ⊓ θ₂) i = min (θ₁ i) (θ₂ i) := (rfl)

/-- Constructive decidable equality on `CylindricLoop k m` when `k ≠ 0`. -/
instance instDecidableEq [NeZero k] : DecidableEq (CylindricLoop k m) := fun θ₁ θ₂ ↦
  decidable_of_iff (∀ i : Fin k, θ₁ i = θ₂ i)
    ⟨ext_fin, fun h i ↦ congrArg (fun f : CylindricLoop k m ↦ f i) h⟩

/-- Constructive decidability of `≤` on `CylindricLoop k m` when `k ≠ 0`. -/
instance instDecidableLE [NeZero k] : DecidableRel ((· ≤ ·) : CylindricLoop k m → _ → Prop) :=
  fun η θ ↦ decidable_of_iff (∀ i : Fin k, η i ≤ θ i) le_iff_fin.symm

/-! ### Construction from `Fin k` and `YoungDiagram.BoxDiagram` -/

private theorem antitone_of_step {f : ℤ → ℤ} (hstep : ∀ i : ℤ, f (i + 1) ≤ f i) : Antitone f := by
  intro i j hij
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hij)
  have hj : j = i + (n : ℤ) := by omega
  subst hj
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : i + ((n + 1 : ℕ) : ℤ) = (i + (n : ℤ)) + 1 := by push_cast; ring
    rw [h1]
    exact (hstep (i + n)).trans (ih (by omega) (by omega))

/-- Constructs a `(k, m)`-cylindric loop from its values `f : Fin k → ℤ` on the fundamental strip
`0, …, k - 1`, provided `f` is weakly decreasing and wraps across the seam (`f 0 - m ≤ f (k - 1)`).
-/
def ofFin [NeZero k] (f : Fin k → ℤ) (hanti : Antitone f)
    (hseam : f ⟨0, NeZero.pos k⟩ - m ≤ f ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩) :
    CylindricLoop k m where
  toFun i := f ⟨(i % k).toNat, by
    have hk : (0 : ℤ) < k := Nat.cast_pos.mpr (NeZero.pos k)
    have := Int.emod_nonneg i (ne_of_gt hk)
    have := Int.emod_lt_of_pos i hk
    omega⟩ - (i / k) * m
  antitone' := antitone_of_step fun i ↦ by
    have hk : (0 : ℤ) < k := Nat.cast_pos.mpr (NeZero.pos k)
    have hnonneg : 0 ≤ i % k := Int.emod_nonneg i (ne_of_gt hk)
    have hlt : i % k < k := Int.emod_lt_of_pos i hk
    by_cases hlast : i % k + 1 < k
    · have hmod : (i + 1) % k = i % k + 1 := by
        have h1 : (i + 1) % k = (i % k + 1) % k := by simp [Int.add_emod]
        rw [h1, Int.emod_eq_of_lt (by omega) hlast]
      have hdiv : (i + 1) / k = i / k := by
        have h1 := Int.emod_add_mul_ediv i k
        have h2 := Int.emod_add_mul_ediv (i + 1) k
        rw [hmod] at h2
        have h3 : (k : ℤ) * ((i + 1) / k - i / k) = 0 := by linarith
        rcases mul_eq_zero.mp h3 with hk0 | hdiff <;> omega
      rw [hdiv]
      have hle : (⟨(i % k).toNat, by omega⟩ : Fin k) ≤ ⟨((i + 1) % k).toNat, by omega⟩ := by
        rw [Fin.le_def]; dsimp only; rw [hmod]; omega
      linarith [hanti hle]
    · have hmod_eq : i % k = (k : ℤ) - 1 := by omega
      have hmod1 : (i + 1) % k = 0 := by
        have h1 : (i + 1) % k = (i % k + 1) % k := by simp [Int.add_emod]
        rw [h1, hmod_eq, sub_add_cancel, Int.emod_self]
      have hdiv1 : (i + 1) / k = i / k + 1 := by
        have h1 := Int.emod_add_mul_ediv i k
        have h2 := Int.emod_add_mul_ediv (i + 1) k
        rw [hmod_eq] at h1
        rw [hmod1] at h2
        have h3 : (k : ℤ) * ((i + 1) / k - (i / k + 1)) = 0 := by linarith
        rcases mul_eq_zero.mp h3 with hk0 | hdiff <;> omega
      have hidx0 : (⟨((i + 1) % k).toNat, by omega⟩ : Fin k) = ⟨0, NeZero.pos k⟩ := by
        apply Fin.ext; simp [hmod1]
      have hidxk : (⟨(i % k).toNat, by omega⟩ : Fin k) =
          ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ := by
        apply Fin.ext; dsimp only; rw [hmod_eq]; omega
      rw [hidx0, hidxk, hdiv1]
      linarith
  periodic' i := by
    have hk : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    have hmod : (i + k) % k = i % k := Int.add_emod_right i k
    have hdiv : (i + k) / k = i / k + 1 := by
      have h1 := Int.emod_add_mul_ediv i k
      have h2 := Int.emod_add_mul_ediv (i + k) k
      rw [hmod] at h2
      have h3 : (k : ℤ) * ((i + k) / k - (i / k + 1)) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with hk0 | hdiff
      · exact absurd hk0 hk
      · omega
    have hidx : (⟨((i + k) % k).toNat, by
        have hk' : (0 : ℤ) < k := Nat.cast_pos.mpr (NeZero.pos k)
        have := Int.emod_nonneg (i + k) (ne_of_gt hk')
        have := Int.emod_lt_of_pos (i + k) hk'
        omega⟩ : Fin k) = ⟨(i % k).toNat, by
        have hk' : (0 : ℤ) < k := Nat.cast_pos.mpr (NeZero.pos k)
        have := Int.emod_nonneg i (ne_of_gt hk')
        have := Int.emod_lt_of_pos i hk'
        omega⟩ := by
      apply Fin.ext; simp [hmod]
    rw [hidx, hdiv]
    ring

@[simp, grind =]
theorem ofFin_apply_fin [NeZero k] (f : Fin k → ℤ) (hanti : Antitone f)
    (hseam : f ⟨0, NeZero.pos k⟩ - m ≤ f ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩)
    (i : Fin k) : ofFin f hanti hseam (i : ℤ) = f i := by
  have hk : (0 : ℤ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hlt : (i : ℤ) < k := by exact_mod_cast i.isLt
  have hmod : (i : ℤ) % k = i := Int.emod_eq_of_lt (Int.natCast_nonneg i.val) hlt
  have hdiv : (i : ℤ) / k = 0 := Int.ediv_eq_zero_of_lt (Int.natCast_nonneg i.val) hlt
  change f ⟨((i : ℤ) % k).toNat, _⟩ - ((i : ℤ) / k) * m = f i
  have hidx : (⟨((i : ℤ) % k).toNat, by
      have := Int.emod_nonneg (i : ℤ) (ne_of_gt hk)
      have := Int.emod_lt_of_pos (i : ℤ) hk
      omega⟩ : Fin k) = i := by
    apply Fin.ext; simp [hmod]
  rw [hidx, hdiv]; simp

/-- Unfolds `CylindricLoop.ofFin` at any integer index. -/
theorem ofFin_def [NeZero k] (f : Fin k → ℤ) (hanti : Antitone f)
    (hseam : f ⟨0, NeZero.pos k⟩ - m ≤ f ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩)
    (i : ℤ) :
    ofFin f hanti hseam i = f ⟨(i % k).toNat, by
      have hk : (0 : ℤ) < k := Nat.cast_pos.mpr (NeZero.pos k)
      have := Int.emod_nonneg i (ne_of_gt hk)
      have := Int.emod_lt_of_pos i hk
      omega⟩ - (i / k) * m := (rfl)

/-- The `(k, m)`-cylindric loop associated to a box diagram `lam : YoungDiagram.BoxDiagram k m`
and an integer value shift `d : ℤ`, with values `lam.1.rowLen i + d` for `0 ≤ i < k`. -/
def ofBoxDiagram [NeZero k] (lam : YoungDiagram.BoxDiagram k m) (d : ℤ) : CylindricLoop k m :=
  ofFin (fun i : Fin k ↦ (lam.1.rowLen i.val : ℤ) + d)
    (fun i j hij ↦ by
      dsimp only
      have hanti := lam.1.rowLen_anti i.val j.val hij
      omega)
    (by
      dsimp only
      have hle := lam.rowLen_le 0
      omega)

/-- Evaluates `CylindricLoop.ofBoxDiagram` on `Fin k`. -/
@[simp, grind =]
theorem ofBoxDiagram_apply_fin [NeZero k] (lam : YoungDiagram.BoxDiagram k m) (d : ℤ) (i : Fin k) :
    ofBoxDiagram lam d (i : ℤ) = (lam.1.rowLen i.val : ℤ) + d :=
  ofFin_apply_fin _ _ _ i

/-- Evaluation of `ofBoxDiagram lam d` at an integer index `0 ≤ i < k`. -/
theorem ofBoxDiagram_apply_of_mem [NeZero k] (lam : YoungDiagram.BoxDiagram k m) (d : ℤ)
    {i : ℤ} (h0 : 0 ≤ i) (hk : i < k) :
    ofBoxDiagram lam d i = (lam.1.rowLen i.toNat : ℤ) + d := by
  have hfin : i.toNat < k := by omega
  have hcast : ((⟨i.toNat, hfin⟩ : Fin k) : ℤ) = i := by simp [Int.toNat_of_nonneg h0]
  have h := ofBoxDiagram_apply_fin lam d ⟨i.toNat, hfin⟩
  rw [hcast] at h
  exact h

/-- `ofBoxDiagram · d` preserves and reflects containment of Young diagrams. -/
@[grind =]
theorem ofBoxDiagram_le_ofBoxDiagram_iff [NeZero k] {lam₁ lam₂ : YoungDiagram.BoxDiagram k m}
    {d : ℤ} : ofBoxDiagram lam₁ d ≤ ofBoxDiagram lam₂ d ↔ lam₁.1 ≤ lam₂.1 := by
  rw [le_iff_fin]
  constructor
  · intro h
    refine YoungDiagram.le_of_forall_rowLen_le fun i ↦ ?_
    by_cases hi : i < k
    · have hi' := h ⟨i, hi⟩
      rw [ofBoxDiagram_apply_fin, ofBoxDiagram_apply_fin] at hi'
      dsimp only at hi'
      omega
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (lam₁.colLen_zero_le.trans (not_lt.mp hi))]
      exact Nat.zero_le _
  · intro h i
    rw [ofBoxDiagram_apply_fin, ofBoxDiagram_apply_fin]
    have hrow : lam₁.1.rowLen i.val ≤ lam₂.1.rowLen i.val := by
      by_contra hlt
      push Not at hlt
      have hmem : (i.val, lam₂.1.rowLen i.val) ∈ lam₁.1 :=
        YoungDiagram.mem_iff_lt_rowLen.mpr hlt
      exact (YoungDiagram.mem_iff_lt_rowLen.mp (h hmem)).false
    omega

/-- For fixed `d : ℤ`, `lam ↦ ofBoxDiagram lam d` is injective. -/
theorem ofBoxDiagram_injective [NeZero k] (d : ℤ) :
    Function.Injective (fun lam : YoungDiagram.BoxDiagram k m ↦ ofBoxDiagram lam d) := by
  intro lam₁ lam₂ h
  apply Subtype.ext
  exact le_antisymm (ofBoxDiagram_le_ofBoxDiagram_iff.mp h.le)
    (ofBoxDiagram_le_ofBoxDiagram_iff.mp h.ge)

/-- A cylindric loop `θ` equals `ofBoxDiagram lam 0` for some `lam : YoungDiagram.BoxDiagram k m`
iff `0 ≤ θ (k - 1)` and `θ 0 ≤ m`. -/
theorem mem_range_ofBoxDiagram_zero_iff [NeZero k] (θ : CylindricLoop k m) :
    (∃ lam : YoungDiagram.BoxDiagram k m, ofBoxDiagram lam 0 = θ) ↔
      0 ≤ θ (k - 1 : ℕ) ∧ θ 0 ≤ m := by
  constructor
  · rintro ⟨lam, rfl⟩
    have hk1 : ((⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ : Fin k) : ℤ) = (k - 1 : ℕ) := rfl
    have h0cast : ((⟨0, NeZero.pos k⟩ : Fin k) : ℤ) = 0 := rfl
    rw [← hk1, ofBoxDiagram_apply_fin, ← h0cast, ofBoxDiagram_apply_fin]
    dsimp only
    exact ⟨by omega, by have := lam.rowLen_le 0; omega⟩
  · rintro ⟨hbot, htop⟩
    have hnonneg : ∀ i : Fin k, 0 ≤ θ i := fun i ↦ by
      have hle : (i : ℤ) ≤ (k - 1 : ℕ) := by omega
      exact hbot.trans (θ.antitone hle)
    let f : Fin k → ℕ := fun i ↦ (θ i).toNat
    have hf_anti : Antitone f := fun i j hij ↦ by
      have hθ := θ.antitone (show (i : ℤ) ≤ j by exact_mod_cast hij)
      have hi := hnonneg i; have hj := hnonneg j
      dsimp only [f]; omega
    let lam : YoungDiagram.BoxDiagram k m :=
      ⟨YoungDiagram.ofRowLensFin f hf_anti,
       YoungDiagram.fitsInBox_iff.mpr
         ⟨YoungDiagram.colLen_zero_ofRowLensFin_le f hf_anti, by
            have h0 := YoungDiagram.rowLen_ofRowLensFin f hf_anti ⟨0, NeZero.pos k⟩
            change (YoungDiagram.ofRowLensFin f hf_anti).rowLen 0 ≤ m
            rw [h0]
            dsimp only [f]
            have h0nn := hnonneg ⟨0, NeZero.pos k⟩
            have h0cast : ((⟨0, NeZero.pos k⟩ : Fin k) : ℤ) = 0 := rfl
            rw [h0cast] at h0nn ⊢
            omega⟩⟩
    refine ⟨lam, ext_fin fun i ↦ ?_⟩
    rw [ofBoxDiagram_apply_fin, add_zero]
    have hrow : lam.1.rowLen i.val = (θ i).toNat :=
      YoungDiagram.rowLen_ofRowLensFin f hf_anti i
    rw [hrow, Int.toNat_of_nonneg (hnonneg i)]

/-! ### Value, row, and diagonal shifts -/

/-- Value shift `θ.shiftVal d`: adds the constant `d : ℤ` to every entry of `θ`. -/
def shiftVal (θ : CylindricLoop k m) (d : ℤ) : CylindricLoop k m where
  toFun i := θ i + d
  antitone' _ _ h := by linarith [θ.antitone h]
  periodic' i := by rw [θ.periodic]; ring

/-- Unfolds `CylindricLoop.shiftVal` at an integer index. -/
theorem shiftVal_def (θ : CylindricLoop k m) (d i : ℤ) : θ.shiftVal d i = θ i + d := (rfl)

@[simp, grind =]
theorem shiftVal_apply (θ : CylindricLoop k m) (d i : ℤ) : θ.shiftVal d i = θ i + d := (rfl)

@[simp]
theorem shiftVal_zero (θ : CylindricLoop k m) : θ.shiftVal 0 = θ :=
  DFunLike.ext _ _ fun i ↦ by rw [shiftVal_apply, add_zero]

@[simp]
theorem shiftVal_shiftVal (θ : CylindricLoop k m) (d₁ d₂ : ℤ) :
    (θ.shiftVal d₁).shiftVal d₂ = θ.shiftVal (d₁ + d₂) :=
  DFunLike.ext _ _ fun i ↦ by rw [shiftVal_apply, shiftVal_apply, shiftVal_apply, add_assoc]

@[grind =]
theorem shiftVal_le_shiftVal_iff {η θ : CylindricLoop k m} {d : ℤ} :
    η.shiftVal d ≤ θ.shiftVal d ↔ η ≤ θ := by
  simp [le_iff]

/-- Expresses `ofBoxDiagram lam d` as a value shift of `ofBoxDiagram lam 0`. -/
theorem ofBoxDiagram_eq_shiftVal [NeZero k] (lam : YoungDiagram.BoxDiagram k m) (d : ℤ) :
    ofBoxDiagram lam d = (ofBoxDiagram lam 0).shiftVal d :=
  ext_fin fun i ↦ by simp

/-- Row shift `θ.shiftRow r` (`λ^{(r)}`): shifts the row index by `r : ℤ`, sending `i ↦ θ (i - r)`.
-/
def shiftRow (θ : CylindricLoop k m) (r : ℤ) : CylindricLoop k m where
  toFun i := θ (i - r)
  antitone' _ _ h := θ.antitone (sub_le_sub_right h r)
  periodic' i := by
    have h : i + k - r = (i - r) + k := by ring
    rw [h, θ.periodic]

/-- Unfolds `CylindricLoop.shiftRow` at an integer index. -/
theorem shiftRow_def (θ : CylindricLoop k m) (r i : ℤ) : θ.shiftRow r i = θ (i - r) := (rfl)

@[simp, grind =]
theorem shiftRow_apply (θ : CylindricLoop k m) (r i : ℤ) : θ.shiftRow r i = θ (i - r) := (rfl)

@[simp]
theorem shiftRow_zero (θ : CylindricLoop k m) : θ.shiftRow 0 = θ :=
  DFunLike.ext _ _ fun i ↦ by rw [shiftRow_apply, sub_zero]

@[simp]
theorem shiftRow_shiftRow (θ : CylindricLoop k m) (r₁ r₂ : ℤ) :
    (θ.shiftRow r₁).shiftRow r₂ = θ.shiftRow (r₁ + r₂) :=
  DFunLike.ext _ _ fun i ↦ by
    rw [shiftRow_apply, shiftRow_apply, shiftRow_apply, sub_sub, add_comm]

theorem shiftRow_shiftVal_comm (θ : CylindricLoop k m) (r d : ℤ) :
    (θ.shiftRow r).shiftVal d = (θ.shiftVal d).shiftRow r :=
  DFunLike.ext _ _ fun i ↦ by rw [shiftVal_apply, shiftRow_apply, shiftRow_apply, shiftVal_apply]

@[grind =]
theorem shiftRow_le_shiftRow_iff {η θ : CylindricLoop k m} {r : ℤ} :
    η.shiftRow r ≤ θ.shiftRow r ↔ η ≤ θ := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ h (i - r)⟩
  simpa using h (i + r)

/-- Shifting rows by `k` equals shifting all values by `+m`: `θ.shiftRow k = θ.shiftVal m`. -/
@[simp]
theorem shiftRow_k (θ : CylindricLoop k m) : θ.shiftRow k = θ.shiftVal m :=
  DFunLike.ext _ _ fun i ↦ θ.periodic_sub i

/-- Shifting `ofBoxDiagram lam 0` by `k` rows produces `ofBoxDiagram lam m` (`λ^{(k)}[0] = λ̂[0]`).
-/
theorem shiftRow_ofBoxDiagram_zero_k [NeZero k] (lam : YoungDiagram.BoxDiagram k m) :
    (ofBoxDiagram lam 0).shiftRow k = ofBoxDiagram lam m := by
  rw [shiftRow_k, ← ofBoxDiagram_eq_shiftVal]

/-- Diagonal `(1, 1)` shift `θ.shiftDiag d` (Postnikov's `θ[d]`): sends `i ↦ θ (i - d) + d`. -/
def shiftDiag (θ : CylindricLoop k m) (d : ℤ) : CylindricLoop k m :=
  (θ.shiftRow d).shiftVal d

/-- Unfolds `CylindricLoop.shiftDiag`. -/
theorem shiftDiag_def (θ : CylindricLoop k m) (d : ℤ) :
    θ.shiftDiag d = (θ.shiftRow d).shiftVal d := (rfl)

@[simp, grind =]
theorem shiftDiag_apply (θ : CylindricLoop k m) (d i : ℤ) : θ.shiftDiag d i = θ (i - d) + d := (rfl)

@[simp]
theorem shiftDiag_zero (θ : CylindricLoop k m) : θ.shiftDiag 0 = θ :=
  DFunLike.ext _ _ fun i ↦ by rw [shiftDiag_apply, sub_zero, add_zero]

@[simp]
theorem shiftDiag_shiftDiag (θ : CylindricLoop k m) (d₁ d₂ : ℤ) :
    (θ.shiftDiag d₁).shiftDiag d₂ = θ.shiftDiag (d₁ + d₂) :=
  DFunLike.ext _ _ fun i ↦ by
    rw [shiftDiag_apply, shiftDiag_apply, shiftDiag_apply]
    have hsub : i - d₂ - d₁ = i - (d₁ + d₂) := by ring
    rw [hsub]; ring

@[grind =]
theorem shiftDiag_le_shiftDiag_iff {η θ : CylindricLoop k m} {d : ℤ} :
    η.shiftDiag d ≤ θ.shiftDiag d ↔ η ≤ θ := by
  rw [shiftDiag_def, shiftDiag_def, shiftVal_le_shiftVal_iff, shiftRow_le_shiftRow_iff]

/-- Shifting diagonally by `k` adds the cylinder period `k + m` to every value. -/
theorem shiftDiag_k (θ : CylindricLoop k m) : θ.shiftDiag k = θ.shiftVal (m + k) := by
  rw [shiftDiag_def, shiftRow_k, shiftVal_shiftVal]

/-! ### Locally finite order on `CylindricLoop k m` -/

/-- The finite interval finset of cylindric loops `μ` with `η ≤ μ ≤ θ`. -/
def loopIccFinset [NeZero k] (η θ : CylindricLoop k m) : Finset (CylindricLoop k m) :=
  let box : Finset (Fin k → ℤ) := Fintype.piFinset fun i : Fin k ↦ Finset.Icc (η i) (θ i)
  let valid := box.filter fun f ↦
    Antitone f ∧
      f ⟨0, NeZero.pos k⟩ - (m : ℤ) ≤ f ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩
  valid.attach.image fun x ↦
    ofFin x.1
      (Finset.mem_filter.mp x.2).2.1
      (Finset.mem_filter.mp x.2).2.2

/-- Membership characterization for `CylindricLoop.loopIccFinset`. -/
theorem mem_loopIccFinset_iff [NeZero k] {η θ μ : CylindricLoop k m} :
    μ ∈ loopIccFinset η θ ↔ η ≤ μ ∧ μ ≤ θ := by
  simp only [loopIccFinset, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    have hmem := Finset.mem_filter.mp hf
    have hbox := Fintype.mem_piFinset.mp hmem.1
    refine ⟨le_iff_fin.mpr fun i ↦ ?_, le_iff_fin.mpr fun i ↦ ?_⟩
    · rw [ofFin_apply_fin]; exact (Finset.mem_Icc.mp (hbox i)).1
    · rw [ofFin_apply_fin]; exact (Finset.mem_Icc.mp (hbox i)).2
  · rintro ⟨h1, h2⟩
    have hf_mem : (fun i : Fin k ↦ μ i) ∈
        (Fintype.piFinset fun i : Fin k ↦ Finset.Icc (η i) (θ i)).filter fun f ↦
          Antitone f ∧
            f ⟨0, NeZero.pos k⟩ - (m : ℤ) ≤ f ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ := by
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ Finset.mem_Icc.mpr ⟨h1 i, h2 i⟩,
        fun i j hij ↦ μ.antitone (by exact_mod_cast hij), ?_⟩
      dsimp only
      have hper := μ.periodic 0
      have hle : ((⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ : Fin k) : ℤ) ≤ (k : ℤ) := by
        have := NeZero.pos k; dsimp only; omega
      have hanti := μ.antitone hle
      have h0' : ((⟨0, NeZero.pos k⟩ : Fin k) : ℤ) = 0 := rfl
      rw [h0']
      rw [zero_add] at hper
      linarith
    exact ⟨⟨fun i : Fin k ↦ μ i, hf_mem⟩, ext_fin fun i ↦ ofFin_apply_fin _ _ _ i⟩

/-- Locally finite order on `CylindricLoop k m` when `k ≠ 0`, providing finite intervals
`Finset.Icc η θ`. -/
instance instLocallyFiniteOrder [NeZero k] : LocallyFiniteOrder (CylindricLoop k m) where
  finsetIcc := loopIccFinset
  finsetIco η θ := (loopIccFinset η θ).filter (· ≠ θ)
  finsetIoc η θ := (loopIccFinset η θ).filter (· ≠ η)
  finsetIoo η θ := (loopIccFinset η θ).filter (fun μ ↦ μ ≠ η ∧ μ ≠ θ)
  finset_mem_Icc η θ μ := mem_loopIccFinset_iff
  finset_mem_Ico η θ μ := by
    simp only [Finset.mem_filter, mem_loopIccFinset_iff, lt_iff_le_and_ne]
    tauto
  finset_mem_Ioc η θ μ := by
    simp only [Finset.mem_filter, mem_loopIccFinset_iff, lt_iff_le_and_ne]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne⟩; exact ⟨⟨h1, hne.symm⟩, h2⟩
    · rintro ⟨⟨h1, hne⟩, h2⟩; exact ⟨⟨h1, h2⟩, hne.symm⟩
  finset_mem_Ioo η θ μ := by
    simp only [Finset.mem_filter, mem_loopIccFinset_iff, lt_iff_le_and_ne]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne1, hne2⟩; exact ⟨⟨h1, hne1.symm⟩, ⟨h2, hne2⟩⟩
    · rintro ⟨⟨h1, hne1⟩, ⟨h2, hne2⟩⟩; exact ⟨⟨h1, h2⟩, hne1.symm, hne2⟩

/-! ### Cylindric skew diagrams, cardinality, and content -/

/-- The fundamental-strip box finset of the cylindric skew diagram `θ / η`, consisting of all
0-indexed boxes `(i, j) ∈ Fin k × ℤ` with `η i ≤ j < θ i`. -/
def skewBoxes (η θ : CylindricLoop k m) : Finset (Fin k × ℤ) :=
  Finset.univ.biUnion fun i : Fin k ↦
    (Finset.Ico (η i) (θ i)).map
      ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- Unfolds `CylindricLoop.skewBoxes`. -/
theorem skewBoxes_def (η θ : CylindricLoop k m) :
    η.skewBoxes θ = Finset.univ.biUnion fun i : Fin k ↦
      (Finset.Ico (η i) (θ i)).map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := (rfl)

@[simp, grind =]
theorem mem_skewBoxes_iff {η θ : CylindricLoop k m} {b : Fin k × ℤ} :
    b ∈ η.skewBoxes θ ↔ η b.1 ≤ b.2 ∧ b.2 < θ b.1 := by
  simp only [skewBoxes, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
    Finset.mem_Ico]
  constructor
  · rintro ⟨i, j, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨b.1, b.2, ⟨h1, h2⟩, rfl⟩

/-- Content `j - i` of a 0-indexed fundamental-strip box `(i, j) ∈ Fin k × ℤ` (which agrees
identically with 1-indexed content `(j + 1) - (i + 1)`). -/
def boxContent (b : Fin k × ℤ) : ℤ := b.2 - (b.1 : ℤ)

@[simp, grind =]
theorem boxContent_apply (i : Fin k) (j : ℤ) : boxContent (i, j) = j - (i : ℤ) := (rfl)

/-- Cardinality `|θ / η|` of the cylindric skew diagram in the fundamental strip `Fin k × ℤ`. -/
def skewCard (η θ : CylindricLoop k m) : ℕ := (η.skewBoxes θ).card

/-- Unfolds `CylindricLoop.skewCard`. -/
theorem skewCard_def (η θ : CylindricLoop k m) : η.skewCard θ = (η.skewBoxes θ).card := (rfl)

/-- Explicit row-sum formula `|θ / η| = ∑ i : Fin k, (θ i - η i).toNat`. -/
theorem skewCard_eq_sum (η θ : CylindricLoop k m) :
    η.skewCard θ = ∑ i : Fin k, (θ i - η i).toNat := by
  rw [skewCard_def, skewBoxes_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_map, Int.card_Ico]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    simp only [Finset.mem_map] at hb₁ hb₂
    obtain ⟨_, _, rfl⟩ := hb₁
    obtain ⟨_, _, heq⟩ := hb₂
    exact hij (Prod.mk.inj heq).1.symm

@[simp]
theorem skewBoxes_self (θ : CylindricLoop k m) : θ.skewBoxes θ = ∅ := by
  ext b; simp

@[simp]
theorem skewCard_self (θ : CylindricLoop k m) : θ.skewCard θ = 0 := by
  simp [skewCard_def]

/-- For `η ≤ θ`, the skew diagram `θ / η` is empty iff `η = θ` (when `k ≠ 0`). -/
theorem skewBoxes_eq_empty_iff [NeZero k] {η θ : CylindricLoop k m} (h : η ≤ θ) :
    η.skewBoxes θ = ∅ ↔ η = θ := by
  constructor
  · intro hemp
    refine ext_fin fun i ↦ le_antisymm (h i) ?_
    by_contra hlt
    push Not at hlt
    have hmem : (i, η i) ∈ η.skewBoxes θ := mem_skewBoxes_iff.mpr ⟨le_rfl, hlt⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  · rintro rfl; exact skewBoxes_self η

/-- For `η ≤ θ`, `|θ / η| = 0` iff `η = θ` (when `k ≠ 0`). -/
theorem skewCard_eq_zero_iff [NeZero k] {η θ : CylindricLoop k m} (h : η ≤ θ) :
    η.skewCard θ = 0 ↔ η = θ := by
  rw [skewCard_def, Finset.card_eq_zero, skewBoxes_eq_empty_iff h]

/-- Disjointness of `μ / η` and `θ / μ` inside the fundamental strip. -/
theorem disjoint_skewBoxes {η μ θ : CylindricLoop k m} :
    Disjoint (η.skewBoxes μ) (μ.skewBoxes θ) := by
  rw [Finset.disjoint_left]
  intro b hb₁ hb₂
  rw [mem_skewBoxes_iff] at hb₁ hb₂
  omega

/-- For `η ≤ μ ≤ θ`, the skew boxes decompose disjointly as `θ / η = (μ / η) ∪ (θ / μ)`. -/
theorem skewBoxes_union_of_le {η μ θ : CylindricLoop k m} (h₁ : η ≤ μ) (h₂ : μ ≤ θ) :
    η.skewBoxes μ ∪ μ.skewBoxes θ = η.skewBoxes θ := by
  ext b
  simp only [Finset.mem_union, mem_skewBoxes_iff]
  have h1 : η b.1 ≤ μ b.1 := h₁ b.1
  have h2 : μ b.1 ≤ θ b.1 := h₂ b.1
  omega

/-- Additivity of skew diagram cardinality: `|μ / η| + |θ / μ| = |θ / η|` for `η ≤ μ ≤ θ`. -/
theorem skewCard_add {η μ θ : CylindricLoop k m} (h₁ : η ≤ μ) (h₂ : μ ≤ θ) :
    η.skewCard μ + μ.skewCard θ = η.skewCard θ := by
  rw [skewCard_def, skewCard_def, skewCard_def, ← Finset.card_union_of_disjoint disjoint_skewBoxes,
    skewBoxes_union_of_le h₁ h₂]

/-- Monotonicity of `skewBoxes` in its endpoints. -/
theorem skewBoxes_subset_skewBoxes {η₁ η₂ θ₁ θ₂ : CylindricLoop k m}
    (hη : η₂ ≤ η₁) (hθ : θ₁ ≤ θ₂) : η₁.skewBoxes θ₁ ⊆ η₂.skewBoxes θ₂ := by
  intro b hb
  rw [mem_skewBoxes_iff] at hb ⊢
  exact ⟨(hη b.1).trans hb.1, hb.2.trans_le (hθ b.1)⟩

/-- Value shift preserves skew diagram cardinality. -/
@[simp]
theorem skewCard_shiftVal (η θ : CylindricLoop k m) (d : ℤ) :
    (η.shiftVal d).skewCard (θ.shiftVal d) = η.skewCard θ := by
  simp [skewCard_eq_sum]

/-- Row shift preserves skew diagram cardinality (when `k ≠ 0`). -/
@[simp]
theorem skewCard_shiftRow [NeZero k] (η θ : CylindricLoop k m) (r : ℤ) :
    (η.shiftRow r).skewCard (θ.shiftRow r) = η.skewCard θ := by
  rw [skewCard_eq_sum, skewCard_eq_sum]
  have hk : (0 : ℤ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  let σ : Fin k ≃ Fin k :=
    { toFun := fun i ↦ ⟨(((i : ℤ) - r) % k).toNat, by
        have := Int.emod_nonneg ((i : ℤ) - r) (ne_of_gt hk)
        have := Int.emod_lt_of_pos ((i : ℤ) - r) hk
        omega⟩
      invFun := fun i ↦ ⟨(((i : ℤ) + r) % k).toNat, by
        have := Int.emod_nonneg ((i : ℤ) + r) (ne_of_gt hk)
        have := Int.emod_lt_of_pos ((i : ℤ) + r) hk
        omega⟩
      left_inv := fun i ↦ by
        apply Fin.ext; dsimp only
        have hnn := Int.emod_nonneg ((i : ℤ) - r) (ne_of_gt hk)
        have h1 : (((((i : ℤ) - r) % k).toNat : ℤ) + r) % k =
            ((((i : ℤ) - r) % k) + r) % k := by rw [Int.toNat_of_nonneg hnn]
        rw [h1]
        have h2 : (((i : ℤ) - r) % k + r) % k = ((i : ℤ) - r + r) % k := by
          rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
        rw [h2, sub_add_cancel, Int.emod_eq_of_lt (Int.natCast_nonneg i.val)
          (by exact_mod_cast i.isLt)]
        simp
      right_inv := fun i ↦ by
        apply Fin.ext; dsimp only
        have hnn := Int.emod_nonneg ((i : ℤ) + r) (ne_of_gt hk)
        have h1 : (((((i : ℤ) + r) % k).toNat : ℤ) - r) % k =
            ((((i : ℤ) + r) % k) - r) % k := by rw [Int.toNat_of_nonneg hnn]
        rw [h1]
        have h2 : (((i : ℤ) + r) % k - r) % k = ((i : ℤ) + r - r) % k := by
          rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
        rw [h2, add_sub_cancel_right, Int.emod_eq_of_lt (Int.natCast_nonneg i.val)
          (by exact_mod_cast i.isLt)]
        simp }
  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
  rw [shiftRow_apply, shiftRow_apply, θ.periodic_emod ((i : ℤ) - r), η.periodic_emod ((i : ℤ) - r)]
  have hnn := Int.emod_nonneg ((i : ℤ) - r) (ne_of_gt hk)
  have hcast : ((σ i : Fin k) : ℤ) = ((i : ℤ) - r) % k := by
    simp [σ, Int.toNat_of_nonneg hnn]
  rw [hcast]
  congr 1; ring

/-- Diagonal shift preserves skew diagram cardinality (when `k ≠ 0`). -/
@[simp]
theorem skewCard_shiftDiag [NeZero k] (η θ : CylindricLoop k m) (d : ℤ) :
    (η.shiftDiag d).skewCard (θ.shiftDiag d) = η.skewCard θ := by
  rw [shiftDiag_def, shiftDiag_def, skewCard_shiftVal, skewCard_shiftRow]

/-! ### Cylindric horizontal strips -/

/-- `η.IsCylindricHorizStrip θ` means that `η ≤ θ` and `θ / η` contains at most one box in each
column on the cylinder, equivalently `∀ i : ℤ, θ (i + 1) ≤ η i`. -/
def IsCylindricHorizStrip (η θ : CylindricLoop k m) : Prop :=
  η ≤ θ ∧ ∀ i : ℤ, θ (i + 1) ≤ η i

/-- Unfolds `CylindricLoop.IsCylindricHorizStrip`. -/
theorem isCylindricHorizStrip_def (η θ : CylindricLoop k m) :
    η.IsCylindricHorizStrip θ = (η ≤ θ ∧ ∀ i : ℤ, θ (i + 1) ≤ η i) := (rfl)

@[grind =]
theorem isCylindricHorizStrip_iff {η θ : CylindricLoop k m} :
    η.IsCylindricHorizStrip θ ↔ η ≤ θ ∧ ∀ i : ℤ, θ (i + 1) ≤ η i := Iff.rfl

/-- Every empty skew shape `θ / θ` is a cylindric horizontal strip. -/
theorem isCylindricHorizStrip_refl (θ : CylindricLoop k m) : θ.IsCylindricHorizStrip θ :=
  ⟨le_rfl, fun i ↦ θ.antitone (by omega)⟩

/-- Any sub-diagram `μ₂ / μ₁` of a cylindric horizontal strip `θ / η` (with `η ≤ μ₁ ≤ μ₂ ≤ θ`) is
a cylindric horizontal strip. -/
theorem isCylindricHorizStrip_of_le_of_le {η μ₁ μ₂ θ : CylindricLoop k m}
    (h : η.IsCylindricHorizStrip θ) (h₁ : η ≤ μ₁) (h₁₂ : μ₁ ≤ μ₂) (h₂ : μ₂ ≤ θ) :
    μ₁.IsCylindricHorizStrip μ₂ :=
  ⟨h₁₂, fun i ↦ (h₂ (i + 1)).trans ((h.2 i).trans (h₁ i))⟩

@[grind =]
theorem isCylindricHorizStrip_shiftVal_iff {η θ : CylindricLoop k m} {d : ℤ} :
    (η.shiftVal d).IsCylindricHorizStrip (θ.shiftVal d) ↔ η.IsCylindricHorizStrip θ := by
  simp [isCylindricHorizStrip_iff, shiftVal_le_shiftVal_iff]

@[grind =]
theorem isCylindricHorizStrip_shiftRow_iff {η θ : CylindricLoop k m} {r : ℤ} :
    (η.shiftRow r).IsCylindricHorizStrip (θ.shiftRow r) ↔ η.IsCylindricHorizStrip θ := by
  simp only [isCylindricHorizStrip_iff, shiftRow_le_shiftRow_iff, shiftRow_apply,
    and_congr_right_iff]
  intro _
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have h1 := h (i + r)
    have h2 : i + r + 1 - r = i + 1 := by ring
    rw [h2, add_sub_cancel_right] at h1
    exact h1
  · have h1 : i + 1 - r = (i - r) + 1 := by ring
    rw [h1]
    exact h (i - r)

@[grind =]
theorem isCylindricHorizStrip_shiftDiag_iff {η θ : CylindricLoop k m} {d : ℤ} :
    (η.shiftDiag d).IsCylindricHorizStrip (θ.shiftDiag d) ↔ η.IsCylindricHorizStrip θ := by
  rw [shiftDiag_def, shiftDiag_def, isCylindricHorizStrip_shiftVal_iff,
    isCylindricHorizStrip_shiftRow_iff]

/-- Finite-strip characterization of cylindric horizontal strips when `k ≠ 0`. -/
theorem isCylindricHorizStrip_iff_fin [NeZero k] {η θ : CylindricLoop k m} :
    η.IsCylindricHorizStrip θ ↔ ∀ i : Fin k, η i ≤ θ i ∧ θ ((i : ℤ) + 1) ≤ η i := by
  rw [isCylindricHorizStrip_iff, le_iff_fin]
  refine ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ ?_⟩⟩
  have hstep := (h (modFin i)).2
  rw [coe_modFin] at hstep
  have hdiv : i = i % k + (i / k) * k := by linarith [Int.emod_add_mul_ediv i k]
  have hdiv1 : i + 1 = (i % k + 1) + (i / k) * k := by linarith
  conv_lhs => rw [hdiv1]
  conv_rhs => rw [hdiv]
  rw [θ.periodic_add_mul, η.periodic_add_mul]
  omega

/-- Constructive decidability of `IsCylindricHorizStrip` when `k ≠ 0`. -/
instance instDecidableIsCylindricHorizStrip [NeZero k] (η θ : CylindricLoop k m) :
    Decidable (η.IsCylindricHorizStrip θ) :=
  decidable_of_iff (∀ i : Fin k, η i ≤ θ i ∧ θ ((i : ℤ) + 1) ≤ η i)
    isCylindricHorizStrip_iff_fin.symm

/-- Finset of all cylindric loops `μ` with `η ≤ μ ≤ θ` such that `μ / η` is a cylindric horizontal
strip. -/
def horizStripsBetween [NeZero k] (η θ : CylindricLoop k m) : Finset (CylindricLoop k m) :=
  (Finset.Icc η θ).filter fun μ ↦ η.IsCylindricHorizStrip μ

/-- Unfolds `CylindricLoop.horizStripsBetween`. -/
theorem horizStripsBetween_def [NeZero k] (η θ : CylindricLoop k m) :
    η.horizStripsBetween θ = (Finset.Icc η θ).filter fun μ ↦ η.IsCylindricHorizStrip μ := (rfl)

@[simp, grind =]
theorem mem_horizStripsBetween_iff [NeZero k] {η θ μ : CylindricLoop k m} :
    μ ∈ η.horizStripsBetween θ ↔ η.IsCylindricHorizStrip μ ∧ μ ≤ θ := by
  simp only [horizStripsBetween, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, h2⟩, hh⟩ ↦ ⟨hh, h2⟩, fun ⟨hh, h2⟩ ↦ ⟨⟨hh.1, h2⟩, hh⟩⟩

/-! ### Cylindric rook strips -/

/-- `η.IsCylindricRookStrip θ` means that `θ / η` is a cylindric horizontal strip with at most one
box in each row (`∀ i : ℤ, θ i ≤ η i + 1`). -/
def IsCylindricRookStrip (η θ : CylindricLoop k m) : Prop :=
  η.IsCylindricHorizStrip θ ∧ ∀ i : ℤ, θ i ≤ η i + 1

/-- Unfolds `CylindricLoop.IsCylindricRookStrip`. -/
theorem isCylindricRookStrip_def (η θ : CylindricLoop k m) :
    η.IsCylindricRookStrip θ = (η.IsCylindricHorizStrip θ ∧ ∀ i : ℤ, θ i ≤ η i + 1) := (rfl)

@[grind =]
theorem isCylindricRookStrip_iff {η θ : CylindricLoop k m} :
    η.IsCylindricRookStrip θ ↔ η.IsCylindricHorizStrip θ ∧ ∀ i : ℤ, θ i ≤ η i + 1 := Iff.rfl

/-- Every cylindric rook strip is a cylindric horizontal strip. -/
theorem IsCylindricRookStrip.isCylindricHorizStrip {η θ : CylindricLoop k m}
    (h : η.IsCylindricRookStrip θ) : η.IsCylindricHorizStrip θ := h.1

/-- Every cylindric rook strip satisfies `η ≤ θ`. -/
theorem IsCylindricRookStrip.le {η θ : CylindricLoop k m} (h : η.IsCylindricRookStrip θ) :
    η ≤ θ := h.1.1

/-- Every empty skew shape `θ / θ` is a cylindric rook strip. -/
theorem isCylindricRookStrip_refl (θ : CylindricLoop k m) : θ.IsCylindricRookStrip θ :=
  ⟨isCylindricHorizStrip_refl θ, fun i ↦ by omega⟩

/-- Any sub-diagram `μ₂ / μ₁` of a cylindric rook strip `θ / η` is a cylindric rook strip. -/
theorem isCylindricRookStrip_of_le_of_le {η μ₁ μ₂ θ : CylindricLoop k m}
    (h : η.IsCylindricRookStrip θ) (h₁ : η ≤ μ₁) (h₁₂ : μ₁ ≤ μ₂) (h₂ : μ₂ ≤ θ) :
    μ₁.IsCylindricRookStrip μ₂ :=
  ⟨isCylindricHorizStrip_of_le_of_le h.1 h₁ h₁₂ h₂, fun i ↦ by
    have ha : η i ≤ μ₁ i := h₁ i
    have hb : μ₂ i ≤ θ i := h₂ i
    have hc : θ i ≤ η i + 1 := h.2 i
    omega⟩

@[grind =]
theorem isCylindricRookStrip_shiftVal_iff {η θ : CylindricLoop k m} {d : ℤ} :
    (η.shiftVal d).IsCylindricRookStrip (θ.shiftVal d) ↔ η.IsCylindricRookStrip θ := by
  simp only [isCylindricRookStrip_iff, isCylindricHorizStrip_shiftVal_iff, shiftVal_apply,
    and_congr_right_iff]
  intro _
  refine ⟨fun h i ↦ by have := h i; omega, fun h i ↦ by have := h i; omega⟩

@[grind =]
theorem isCylindricRookStrip_shiftRow_iff {η θ : CylindricLoop k m} {r : ℤ} :
    (η.shiftRow r).IsCylindricRookStrip (θ.shiftRow r) ↔ η.IsCylindricRookStrip θ := by
  simp only [isCylindricRookStrip_iff, isCylindricHorizStrip_shiftRow_iff, shiftRow_apply,
    and_congr_right_iff]
  intro _
  refine ⟨fun h i ↦ ?_, fun h i ↦ h (i - r)⟩
  simpa using h (i + r)

@[grind =]
theorem isCylindricRookStrip_shiftDiag_iff {η θ : CylindricLoop k m} {d : ℤ} :
    (η.shiftDiag d).IsCylindricRookStrip (θ.shiftDiag d) ↔ η.IsCylindricRookStrip θ := by
  rw [shiftDiag_def, shiftDiag_def, isCylindricRookStrip_shiftVal_iff,
    isCylindricRookStrip_shiftRow_iff]

/-- Finite-strip characterization of cylindric rook strips when `k ≠ 0`. -/
theorem isCylindricRookStrip_iff_fin [NeZero k] {η θ : CylindricLoop k m} :
    η.IsCylindricRookStrip θ ↔
      ∀ i : Fin k, η i ≤ θ i ∧ θ ((i : ℤ) + 1) ≤ η i ∧ θ i ≤ η i + 1 := by
  rw [isCylindricRookStrip_iff, isCylindricHorizStrip_iff_fin]
  constructor
  · rintro ⟨h1, h2⟩ i
    exact ⟨(h1 i).1, (h1 i).2, h2 i⟩
  · intro h
    refine ⟨fun i ↦ ⟨(h i).1, (h i).2.1⟩, fun i ↦ ?_⟩
    rw [θ.periodic_emod, η.periodic_emod, ← coe_modFin (k := k) i]
    linarith [(h (modFin i)).2.2]

/-- Constructive decidability of `IsCylindricRookStrip` when `k ≠ 0`. -/
instance instDecidableIsCylindricRookStrip [NeZero k] (η θ : CylindricLoop k m) :
    Decidable (η.IsCylindricRookStrip θ) :=
  decidable_of_iff
    (∀ i : Fin k, η i ≤ θ i ∧ θ ((i : ℤ) + 1) ≤ η i ∧ θ i ≤ η i + 1)
    isCylindricRookStrip_iff_fin.symm

/-- Finset of all cylindric loops `ρ` below `θ` such that `θ / ρ` is a cylindric rook strip. -/
def rookStripsBelow [NeZero k] (θ : CylindricLoop k m) : Finset (CylindricLoop k m) :=
  (Finset.Icc (θ.shiftVal (-1)) θ).filter fun ρ ↦ ρ.IsCylindricRookStrip θ

/-- Unfolds `CylindricLoop.rookStripsBelow`. -/
theorem rookStripsBelow_def [NeZero k] (θ : CylindricLoop k m) :
    θ.rookStripsBelow =
      (Finset.Icc (θ.shiftVal (-1)) θ).filter fun ρ ↦ ρ.IsCylindricRookStrip θ := (rfl)

@[simp, grind =]
theorem mem_rookStripsBelow_iff [NeZero k] {θ ρ : CylindricLoop k m} :
    ρ ∈ θ.rookStripsBelow ↔ ρ.IsCylindricRookStrip θ := by
  simp only [rookStripsBelow, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun i ↦ ?_, h.le⟩, h⟩⟩
  have h1 := h.2 i
  simp only [shiftVal_apply]
  omega

/-- Finset of all cylindric loops `θ` above `η` such that `θ / η` is a cylindric rook strip. -/
def rookStripsAbove [NeZero k] (η : CylindricLoop k m) : Finset (CylindricLoop k m) :=
  (Finset.Icc η (η.shiftVal 1)).filter fun θ ↦ η.IsCylindricRookStrip θ

/-- Unfolds `CylindricLoop.rookStripsAbove`. -/
theorem rookStripsAbove_def [NeZero k] (η : CylindricLoop k m) :
    η.rookStripsAbove =
      (Finset.Icc η (η.shiftVal 1)).filter fun θ ↦ η.IsCylindricRookStrip θ := (rfl)

@[simp, grind =]
theorem mem_rookStripsAbove_iff [NeZero k] {η θ : CylindricLoop k m} :
    θ ∈ η.rookStripsAbove ↔ η.IsCylindricRookStrip θ := by
  simp only [rookStripsAbove, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.le, fun i ↦ ?_⟩, h⟩⟩
  exact h.2 i

/-- Every cylindric rook strip `θ / η` has at most `k` boxes in the fundamental strip. -/
theorem skewCard_le_of_isCylindricRookStrip {η θ : CylindricLoop k m}
    (h : η.IsCylindricRookStrip θ) : η.skewCard θ ≤ k := by
  rw [skewCard_eq_sum]
  calc ∑ i : Fin k, (θ i - η i).toNat
      ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ ↦ by
        have h1 := h.le i; have h2 := h.2 i; omega
    _ = k := by simp

/-- For a cylindric rook strip `θ / η`, `|θ / η|` equals the number of rows `i : Fin k` in which
`θ i = η i + 1`. -/
theorem skewCard_eq_card_filter_of_isCylindricRookStrip {η θ : CylindricLoop k m}
    (h : η.IsCylindricRookStrip θ) :
    η.skewCard θ = (Finset.univ.filter fun i : Fin k ↦ θ i = η i + 1).card := by
  rw [skewCard_eq_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := h.le i; have h2 := h.2 i
  split_ifs with heq <;> omega

end Basic

/-! ### Non-vacuity and separation witnesses on the `(2, 2)` cylinder -/

private def loop22 (a b : ℤ) (h1 : b ≤ a) (h2 : a - 2 ≤ b) : CylindricLoop 2 2 :=
  ofFin ![a, b]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (by simpa using h2)

private theorem loop22_zero (a b : ℤ) (h1 : b ≤ a) (h2 : a - 2 ≤ b) :
    loop22 a b h1 h2 0 = a := by
  have h0 : ((0 : Fin 2) : ℤ) = 0 := rfl
  rw [← h0]; exact ofFin_apply_fin _ _ _ (0 : Fin 2)

private theorem loop22_one (a b : ℤ) (h1 : b ≤ a) (h2 : a - 2 ≤ b) :
    loop22 a b h1 h2 1 = b := by
  have h1' : ((1 : Fin 2) : ℤ) = 1 := rfl
  rw [← h1']; exact ofFin_apply_fin _ _ _ (1 : Fin 2)

private theorem loop22_two (a b : ℤ) (h1 : b ≤ a) (h2 : a - 2 ≤ b) :
    loop22 a b h1 h2 2 = a - 2 := by
  have h := (loop22 a b h1 h2).periodic 0
  rw [zero_add, loop22_zero] at h
  exact h

/-- Positive witness: there exists a nontrivial cylindric horizontal strip on the `(2, 2)` cylinder.
-/
theorem exists_isCylindricHorizStrip :
    ∃ η θ : CylindricLoop 2 2, η < θ ∧ η.IsCylindricHorizStrip θ := by
  let η := loop22 1 0 (by omega) (by omega)
  let θ := loop22 2 1 (by omega) (by omega)
  refine ⟨η, θ, lt_iff_le_and_ne.mpr ⟨le_iff_fin.mpr fun i ↦ ?_, fun heq ↦ ?_⟩,
    isCylindricHorizStrip_iff_fin.mpr fun i ↦ ?_⟩
  · fin_cases i
    · change η 0 ≤ θ 0; simp [η, θ, loop22_zero]
    · change η 1 ≤ θ 1; simp [η, θ, loop22_one]
  · have h0 := congrArg (fun f : CylindricLoop 2 2 ↦ f 0) heq
    simp [η, θ, loop22_zero] at h0
  · fin_cases i
    · change η 0 ≤ θ 0 ∧ θ 1 ≤ η 0; simp [η, θ, loop22_zero, loop22_one]
    · change η 1 ≤ θ 1 ∧ θ 2 ≤ η 1; simp [η, θ, loop22_one, loop22_two]

/-- Negative witness: there exists a pair `η ≤ θ` on the `(2, 2)` cylinder that fails to be a
cylindric horizontal strip (due to a vertical overlap of two boxes in a column). -/
theorem exists_not_isCylindricHorizStrip :
    ∃ η θ : CylindricLoop 2 2, η ≤ θ ∧ ¬ η.IsCylindricHorizStrip θ := by
  let η := loop22 1 0 (by omega) (by omega)
  let θ := loop22 3 2 (by omega) (by omega)
  refine ⟨η, θ, le_iff_fin.mpr fun i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    · change η 0 ≤ θ 0; simp [η, θ, loop22_zero]
    · change η 1 ≤ θ 1; simp [η, θ, loop22_one]
  · have hstep := h.2 0
    rw [zero_add, loop22_one, loop22_zero] at hstep
    omega

/-- Positive witness: there exists a nontrivial cylindric rook strip on the `(2, 2)` cylinder. -/
theorem exists_isCylindricRookStrip :
    ∃ η θ : CylindricLoop 2 2, η < θ ∧ η.IsCylindricRookStrip θ := by
  let η := loop22 1 0 (by omega) (by omega)
  let θ := loop22 2 1 (by omega) (by omega)
  refine ⟨η, θ, lt_iff_le_and_ne.mpr ⟨le_iff_fin.mpr fun i ↦ ?_, fun heq ↦ ?_⟩,
    isCylindricRookStrip_iff_fin.mpr fun i ↦ ?_⟩
  · fin_cases i
    · change η 0 ≤ θ 0; simp [η, θ, loop22_zero]
    · change η 1 ≤ θ 1; simp [η, θ, loop22_one]
  · have h0 := congrArg (fun f : CylindricLoop 2 2 ↦ f 0) heq
    simp [η, θ, loop22_zero] at h0
  · fin_cases i
    · change η 0 ≤ θ 0 ∧ θ 1 ≤ η 0 ∧ θ 0 ≤ η 0 + 1
      simp [η, θ, loop22_zero, loop22_one]
    · change η 1 ≤ θ 1 ∧ θ 2 ≤ η 1 ∧ θ 1 ≤ η 1 + 1
      simp [η, θ, loop22_one, loop22_two]

/-- Separating witness: there exists a cylindric horizontal strip on the `(2, 2)` cylinder that is
not a cylindric rook strip (it has two boxes in row `0`). -/
theorem exists_isCylindricHorizStrip_and_not_rook :
    ∃ η θ : CylindricLoop 2 2, η.IsCylindricHorizStrip θ ∧ ¬ η.IsCylindricRookStrip θ := by
  let η := loop22 0 0 (by omega) (by omega)
  let θ := loop22 2 0 (by omega) (by omega)
  refine ⟨η, θ, isCylindricHorizStrip_iff_fin.mpr fun i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    · change η 0 ≤ θ 0 ∧ θ 1 ≤ η 0; simp [η, θ, loop22_zero, loop22_one]
    · change η 1 ≤ θ 1 ∧ θ 2 ≤ η 1; simp [η, θ, loop22_one, loop22_two]
  · have hrow := h.2 0
    rw [loop22_zero, loop22_zero] at hrow
    omega

end CylindricLoop

end PaperLib
