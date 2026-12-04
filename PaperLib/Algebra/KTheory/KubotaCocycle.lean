module

public import PaperLib.Algebra.KTheory.SteinbergGroup.MilnorK2
public import PaperLib.Algebra.KTheory.SteinbergSymbol

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Kubota–Moore–Matsumoto Cocycles on `SL(2, F)`

Given a field `F`, a commutative group `A`, and a Steinberg symbol `s : Fˣ → Fˣ → A`
(`Algebra.KTheory.IsSteinbergSymbol s`), this module constructs the explicit rank-one central
Bruhat permutation representation of `St₂(F)` on `SL(2, F) × A` following Kubota, Moore,
Matsumoto (1969), and Milnor (1971, Section 12):

* Three-term additive Steinberg transition identity `IsSteinbergSymbol.add_neg`, left `-1`
  symmetry `IsSteinbergSymbol.map_neg_one_left`, and collapse over `𝔽₂`
  `IsSteinbergSymbol.eq_one_of_subsingleton`.
* Rank-one Bruhat permutations `sl2UpperPerm`, `sl2WeylPerm`, `sl2LowerPerm`, and the lifted
  homomorphism `sl2BruhatAct : St₂(R) →* Perm (SL(2, R) × A)`.
* Proof of the Kubota–Moore–Matsumoto Weyl relation `X₀₁(1) * X₁₀(-1) * X₀₁(1) = W₀` and symbol
  recovery `sl2BruhatAct_torusCocycle_apply` evaluating `h₀₁(u) * h₀₁(v) * (h₀₁(u * v))⁻¹` at
  `(1, 1)` to `(1, s u v)`.
* Concrete archimedean Hilbert non-splitting witness on `SL(2, ℝ)` (`W₀⁴ (1, 1) = (1, -1)`) and
  sharpness counterexample on `SL(2, ℚ)` using `Algebra.KTheory.dyadicParityPairing`.

## Main declarations

* `Algebra.KTheory.IsSteinbergSymbol.map_neg_one_left`,
  `Algebra.KTheory.IsSteinbergSymbol.add_neg`,
  `Algebra.KTheory.IsSteinbergSymbol.eq_one_of_subsingleton`: additive Bruhat transition identities.
* `Algebra.KTheory.sl2Transv01`, `Algebra.KTheory.sl2Transv10`, `Algebra.KTheory.sl2WeylS0`,
  `Algebra.KTheory.sl2Diag`, `Algebra.KTheory.sl2WeylFactor`, `Algebra.KTheory.sl2UpperPerm`,
  `Algebra.KTheory.sl2WeylPerm`, `Algebra.KTheory.sl2LowerPerm`, `Algebra.KTheory.sl2BruhatAct`:
  rank-one central Bruhat action on `SL(2, R) × A`.
* `Algebra.KTheory.sl2UpperPerm_mul_sl2LowerPerm_mul_sl2UpperPerm`,
  `Algebra.KTheory.sl2BruhatAct_torusCocycle_apply`: rank-one Weyl relation and symbol recovery.
* `Algebra.KTheory.sl2WeylPerm_pow_four_hilbertSymbol_real`,
  `Algebra.KTheory.sl2BruhatAct_hilbert_neg_one`,
  `Algebra.KTheory.dyadicParityPairing_sl2Weyl_ne`: archimedean non-splitting and dyadic sharpness.
-/

public section

noncomputable section

open scoped MatrixGroups

namespace PaperLib.Algebra.KTheory

/-! ## Additive Steinberg transition identities -/

section SymbolIdentities

variable {F : Type*} [Field F] {A : Type*} [CommGroup A] {s : Fˣ → Fˣ → A}

private lemma commGroup_cancel_sq {G : Type*} [CommGroup G] (p q r t : G) (hq : q * q = 1) :
    p * (q * r) * (t⁻¹ * q) = p * r * t⁻¹ := by
  calc
    p * (q * r) * (t⁻¹ * q) = (q * q) * (p * r * t⁻¹) := by
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = p * r * t⁻¹ := by rw [hq, one_mul]

/-- Symmetry of a Steinberg symbol with `-1`: `s (-1) a = s a (-1)` for every `a : Fˣ`. -/
theorem IsSteinbergSymbol.map_neg_one_left (hs : IsSteinbergSymbol s) (a : Fˣ) :
    s (-1) a = s a (-1) := by
  rw [hs.symm a (-1)]
  apply inv_eq_of_mul_eq_one_right
  simpa only [sq] using hs.map_neg_one_right_sq a

/-- Three-term Steinberg sum identity: whenever `a, c, a + c` are nonzero in `F`,
`s (-(a + c)) (-c) = s (-a) (-c) * s (-(a + c)) a`. -/
theorem IsSteinbergSymbol.add_neg (hs : IsSteinbergSymbol s) {a c : F}
    (ha : a ≠ 0) (hc : c ≠ 0) (hac : a + c ≠ 0) :
    s (Units.mk0 (-(a + c)) (neg_ne_zero.mpr hac)) (Units.mk0 (-c) (neg_ne_zero.mpr hc)) =
      s (Units.mk0 (-a) (neg_ne_zero.mpr ha)) (Units.mk0 (-c) (neg_ne_zero.mpr hc)) *
        s (Units.mk0 (-(a + c)) (neg_ne_zero.mpr hac)) (Units.mk0 a ha) := by
  set x : Fˣ := Units.mk0 (-a) (neg_ne_zero.mpr ha)
  set y : Fˣ := Units.mk0 (-c) (neg_ne_zero.mpr hc)
  set w : Fˣ := Units.mk0 (-(a + c)) (neg_ne_zero.mpr hac)
  have hval : (1 : F) - ↑(x * w⁻¹) = ↑(y * w⁻¹) := by
    simp only [x, y, w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    have hneg_ac : -(a + c) ≠ 0 := neg_ne_zero.mpr hac
    field_simp
    ring
  have hsub : (1 : F) - ↑(x * w⁻¹) ≠ 0 := hval ▸ (y * w⁻¹).ne_zero
  have hmk : Units.mk0 ((1 : F) - ↑(x * w⁻¹)) hsub = y * w⁻¹ :=
    Units.ext (by rw [Units.val_mk0, hval])
  have hst := hs.steinberg (x * w⁻¹) hsub
  rw [hmk, hs.map_mul_left, hs.map_mul_right, hs.map_mul_right, hs.map_inv_right x w,
    hs.map_inv_left w y, hs.map_inv_left w w⁻¹, hs.map_inv_right w w, inv_inv,
    hs.symm w x, inv_inv, hs.map_self_eq_neg_one w] at hst
  have hx_eq : x = (-1) * Units.mk0 a ha := Units.ext (by simp [x])
  rw [hx_eq, hs.map_mul_right] at hst
  have hsq : s w (-1) * s w (-1) = 1 := by simpa only [sq] using hs.map_neg_one_right_sq w
  rw [commGroup_cancel_sq _ _ _ _ hsq, ← hx_eq] at hst
  exact (mul_inv_eq_one.mp hst).symm

/-- When `Fˣ` is a subsingleton (i.e. `F ≅ 𝔽₂`), every Steinberg symbol is identically `1`. -/
theorem IsSteinbergSymbol.eq_one_of_subsingleton [Subsingleton Fˣ] (hs : IsSteinbergSymbol s)
    (a b : Fˣ) : s a b = 1 := by
  rw [Subsingleton.elim a 1]
  exact hs.map_one_left b

end SymbolIdentities

/-! ## Rank-one `SL(2, R)` central Bruhat action -/

section RankOneMatrices

variable {R : Type*} [CommRing R]

private lemma sl2_ext {g₁ g₂ : SL(2, R)}
    (h00 : g₁.1 0 0 = g₂.1 0 0) (h01 : g₁.1 0 1 = g₂.1 0 1)
    (h10 : g₁.1 1 0 = g₂.1 1 0) (h11 : g₁.1 1 1 = g₂.1 1 1) : g₁ = g₂ := by
  apply Subtype.ext
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private lemma sl2_mul_val (g₁ g₂ : SL(2, R)) (i j : Fin 2) :
    (g₁ * g₂).1 i j = g₁.1 i 0 * g₂.1 0 j + g₁.1 i 1 * g₂.1 1 j := by
  change (g₁.1 * g₂.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- Upper elementary transvection `e₀₁(t)` in `SL(2, R)`. -/
@[expose]
def sl2Transv01 (t : R) : SL(2, R) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then t else 0, by
    rw [Matrix.det_fin_two]
    simp⟩

/-- Lower elementary transvection `e₁₀(t)` in `SL(2, R)`. -/
def sl2Transv10 (t : R) : SL(2, R) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 1 ∧ j = 0 then t else 0, by
    rw [Matrix.det_fin_two]
    simp⟩

variable (R) in
/-- Standard rank-one Tits Weyl element `S₀` in `SL(2, R)`, with rows `(0, 1)` and `(-1, 0)`. -/
@[expose]
def sl2WeylS0 : SL(2, R) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0, by
    rw [Matrix.det_fin_two]
    simp⟩

/-- Diagonal torus element `diag(u, u⁻¹)` in `SL(2, R)`. -/
def sl2Diag (u : Rˣ) : SL(2, R) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then (u : R) else if i = 1 ∧ j = 1 then (↑u⁻¹ : R) else 0, by
    rw [Matrix.det_fin_two]
    simp⟩

private lemma sl2Transv01_mul_zero (t : R) (g : SL(2, R)) (j : Fin 2) :
    (sl2Transv01 t * g).1 0 j = g.1 0 j + t * g.1 1 j := by
  rw [sl2_mul_val]
  simp [sl2Transv01]

private lemma sl2Transv01_mul_one (t : R) (g : SL(2, R)) (j : Fin 2) :
    (sl2Transv01 t * g).1 1 j = g.1 1 j := by
  rw [sl2_mul_val]
  simp [sl2Transv01]

private lemma sl2Transv01_add (r t : R) : sl2Transv01 (r + t) = sl2Transv01 r * sl2Transv01 t := by
  refine sl2_ext ?_ ?_ ?_ ?_
  · rw [sl2Transv01_mul_zero]
    simp [sl2Transv01]
  · rw [sl2Transv01_mul_zero]
    simp [sl2Transv01, add_comm]
  · rw [sl2Transv01_mul_one]
    simp [sl2Transv01]
  · rw [sl2Transv01_mul_one]
    simp [sl2Transv01]

private lemma sl2Transv01_zero : sl2Transv01 (0 : R) = 1 :=
  sl2_ext (by simp [sl2Transv01]) (by simp [sl2Transv01])
    (by simp [sl2Transv01]) (by simp [sl2Transv01])

private lemma sl2WeylS0_apply_zero (g : SL(2, R)) (j : Fin 2) :
    (sl2WeylS0 R * g).1 0 j = g.1 1 j := by
  rw [sl2_mul_val]
  simp [sl2WeylS0]

private lemma sl2WeylS0_apply_one (g : SL(2, R)) (j : Fin 2) :
    (sl2WeylS0 R * g).1 1 j = -g.1 0 j := by
  rw [sl2_mul_val]
  simp [sl2WeylS0]

private lemma sl2WeylS0_inv_apply_zero (g : SL(2, R)) (j : Fin 2) :
    ((sl2WeylS0 R)⁻¹ * g).1 0 j = -g.1 1 j := by
  have hg : g = sl2WeylS0 R * ((sl2WeylS0 R)⁻¹ * g) := by group
  have h1 := sl2WeylS0_apply_one ((sl2WeylS0 R)⁻¹ * g) j
  rw [← hg] at h1
  exact (neg_neg _).symm.trans (congrArg Neg.neg h1.symm)

private lemma sl2WeylS0_inv_apply_one (g : SL(2, R)) (j : Fin 2) :
    ((sl2WeylS0 R)⁻¹ * g).1 1 j = g.1 0 j := by
  have hg : g = sl2WeylS0 R * ((sl2WeylS0 R)⁻¹ * g) := by group
  have h0 := sl2WeylS0_apply_zero ((sl2WeylS0 R)⁻¹ * g) j
  rw [← hg] at h0
  exact h0.symm

/-- Action of the upper root subgroup `X₀₁(t)` on `SL(2, R) × A` with trivial central factor. -/
@[expose]
def sl2UpperPerm {A : Type*} (t : R) : Equiv.Perm (SL(2, R) × A) where
  toFun p := (sl2Transv01 t * p.1, p.2)
  invFun p := (sl2Transv01 (-t) * p.1, p.2)
  left_inv p := by
    dsimp only
    rw [← mul_assoc, ← sl2Transv01_add, neg_add_cancel, sl2Transv01_zero, one_mul]
  right_inv p := by
    dsimp only
    rw [← mul_assoc, ← sl2Transv01_add, add_neg_cancel, sl2Transv01_zero, one_mul]

@[simp]
private lemma sl2UpperPerm_apply {A : Type*} (t : R) (p : SL(2, R) × A) :
    sl2UpperPerm t p = (sl2Transv01 t * p.1, p.2) := by rfl

private lemma sl2UpperPerm_add {A : Type*} (r t : R) :
    sl2UpperPerm (r + t) = sl2UpperPerm r * sl2UpperPerm (A := A) t := by
  ext ⟨g, z⟩ : 1
  simp [sl2Transv01_add, mul_assoc]

end RankOneMatrices

section RankOneSL2

variable {R : Type*} [CommRing R] {A : Type*} [CommGroup A]

/-- Rank-one Bruhat Weyl factor `ω_s(g) ∈ A` attached to `g ∈ SL(2, R)`. -/
@[expose]
def sl2WeylFactor (s : Rˣ → Rˣ → A) (g : SL(2, R)) : A := by
  classical
  exact if hc : IsUnit (-g.1 1 0) then
    s (if ha : IsUnit (-g.1 0 0) then ha.unit else -1) hc.unit
  else 1

/-- Action of the rank-one Weyl lift `W₀` on `SL(2, R) × A` via `sl2WeylFactor s`. -/
@[expose]
def sl2WeylPerm (s : Rˣ → Rˣ → A) : Equiv.Perm (SL(2, R) × A) where
  toFun p := (sl2WeylS0 R * p.1, p.2 * sl2WeylFactor s p.1)
  invFun p :=
    let g0 := (sl2WeylS0 R)⁻¹ * p.1
    (g0, p.2 * (sl2WeylFactor s g0)⁻¹)
  left_inv p := by
    dsimp only
    rw [inv_mul_cancel_left, mul_inv_cancel_right]
  right_inv p := by
    dsimp only
    rw [mul_inv_cancel_left, inv_mul_cancel_right]

@[simp]
private lemma sl2WeylPerm_apply (s : Rˣ → Rˣ → A) (p : SL(2, R) × A) :
    sl2WeylPerm s p = (sl2WeylS0 R * p.1, p.2 * sl2WeylFactor s p.1) := by rfl

@[simp]
private lemma sl2WeylPerm_inv_apply (s : Rˣ → Rˣ → A) (p : SL(2, R) × A) :
    (sl2WeylPerm s)⁻¹ p =
      ((sl2WeylS0 R)⁻¹ * p.1, p.2 * (sl2WeylFactor s ((sl2WeylS0 R)⁻¹ * p.1))⁻¹) := by rfl

/-- Action of the lower root subgroup `X₁₀(t) := W₀ * X₀₁(-t) * W₀⁻¹` on `SL(2, R) × A`. -/
@[expose]
def sl2LowerPerm (s : Rˣ → Rˣ → A) (t : R) : Equiv.Perm (SL(2, R) × A) :=
  sl2WeylPerm s * sl2UpperPerm (-t) * (sl2WeylPerm s)⁻¹

private lemma sl2LowerPerm_add (s : Rˣ → Rˣ → A) (r t : R) :
    sl2LowerPerm s (r + t) = sl2LowerPerm s r * sl2LowerPerm s t := by
  simp only [sl2LowerPerm, neg_add, sl2UpperPerm_add]
  group

/-- Homomorphism `St₂(R) →* Perm (SL(2, R) × A)` induced by `sl2UpperPerm` and `sl2LowerPerm`. -/
@[expose]
def sl2BruhatAct (s : Rˣ → Rˣ → A) :
    PaperLib.Algebra.KTheory.UnstableSteinbergGroup 2 R →* Equiv.Perm (SL(2, R) × A) :=
  PaperLib.Algebra.KTheory.IndexedSteinbergGroup.lift
    (fun {i j} _ t ↦ if (i : ℕ) < j then sl2UpperPerm t else sl2LowerPerm s t)
    (fun {i j} _ r t ↦ by
      split_ifs
      · exact (sl2UpperPerm_add r t).symm
      · exact (sl2LowerPerm_add s r t).symm)
    (fun {i j k l} hij hkl hjk _ r t ↦ by
      have hik : i = k := Fin.ext (by
        have := i.isLt
        have := j.isLt
        have := k.isLt
        have := Fin.val_injective.ne hij
        have := Fin.val_injective.ne hjk
        omega)
      have hjl : j = l := Fin.ext (by
        subst hik
        have := i.isLt
        have := j.isLt
        have := l.isLt
        have := Fin.val_injective.ne hij
        have := Fin.val_injective.ne hkl
        omega)
      subst hik
      subst hjl
      rw [Commute, SemiconjBy]
      split_ifs
      · rw [← sl2UpperPerm_add, ← sl2UpperPerm_add, add_comm]
      · rw [← sl2LowerPerm_add, ← sl2LowerPerm_add, add_comm])
    (fun {i j k} hij hjk hik _ _ ↦ by
      exfalso
      have := i.isLt
      have := j.isLt
      have := k.isLt
      have := Fin.val_injective.ne hij
      have := Fin.val_injective.ne hjk
      have := Fin.val_injective.ne hik
      omega)

end RankOneSL2

/-! ## Rank-one Weyl relation, symbol recovery, non-splitting, and sharpness -/

section RankOneSL2Field

variable {F : Type*} [Field F] {A : Type*} [CommGroup A]

private lemma sl2WeylFactor_eq_one_of_zero (s : Fˣ → Fˣ → A) {g : SL(2, F)} (hc : g.1 1 0 = 0) :
    sl2WeylFactor s g = 1 := by
  classical
  simp [sl2WeylFactor, hc]

private lemma sl2WeylFactor_eq_of_zero_ne (s : Fˣ → Fˣ → A) {g : SL(2, F)}
    (ha : g.1 0 0 = 0) (hc : g.1 1 0 ≠ 0) :
    sl2WeylFactor s g = s (-1) (Units.mk0 (-g.1 1 0) (neg_ne_zero.mpr hc)) := by
  classical
  have hcu : IsUnit (-g.1 1 0) := (neg_ne_zero.mpr hc).isUnit
  have hau : ¬IsUnit (-g.1 0 0) := by simp [ha]
  simp only [sl2WeylFactor, hcu, hau, ↓reduceDIte]
  exact congrArg (s (-1)) (Units.ext (by simp))

private lemma sl2WeylFactor_eq_of_ne_ne (s : Fˣ → Fˣ → A) {g : SL(2, F)}
    (ha : g.1 0 0 ≠ 0) (hc : g.1 1 0 ≠ 0) :
    sl2WeylFactor s g =
      s (Units.mk0 (-g.1 0 0) (neg_ne_zero.mpr ha))
        (Units.mk0 (-g.1 1 0) (neg_ne_zero.mpr hc)) := by
  classical
  have hcu : IsUnit (-g.1 1 0) := (neg_ne_zero.mpr hc).isUnit
  have hau : IsUnit (-g.1 0 0) := (neg_ne_zero.mpr ha).isUnit
  simp only [sl2WeylFactor, hcu, hau, ↓reduceDIte]
  exact congrArg₂ s (Units.ext (by simp)) (Units.ext (by simp))

/-- **Kubota–Moore–Matsumoto Rank-One Weyl Relation**: for every Steinberg symbol `s`,
`X₀₁(1) * X₁₀(-1) * X₀₁(1) = sl2WeylPerm s` in `Perm (SL(2, F) × A)`. -/
theorem sl2UpperPerm_mul_sl2LowerPerm_mul_sl2UpperPerm {s : Fˣ → Fˣ → A}
    (hs : IsSteinbergSymbol s) :
    sl2UpperPerm 1 * sl2LowerPerm s (-1) * sl2UpperPerm 1 = sl2WeylPerm s := by
  classical
  suffices hkey : sl2UpperPerm 1 * sl2WeylPerm s * sl2UpperPerm 1 =
      sl2WeylPerm s * sl2UpperPerm (-1) * sl2WeylPerm s by
    rw [sl2LowerPerm, neg_neg]
    calc
      sl2UpperPerm 1 * (sl2WeylPerm s * sl2UpperPerm 1 * (sl2WeylPerm s)⁻¹) * sl2UpperPerm 1
        = (sl2UpperPerm 1 * sl2WeylPerm s * sl2UpperPerm 1) *
            ((sl2WeylPerm s)⁻¹ * sl2UpperPerm 1) := by group
      _ = sl2WeylPerm s * (sl2UpperPerm (-1) * sl2UpperPerm 1) := by
            rw [hkey]
            group
      _ = sl2WeylPerm s := by
            rw [← sl2UpperPerm_add, neg_add_cancel]
            ext ⟨g, z⟩ : 1
            simp [sl2UpperPerm, sl2Transv01_zero]
  ext ⟨g, z⟩ : 1
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, sl2UpperPerm_apply, sl2WeylPerm_apply]
  refine Prod.ext ?_ ?_
  · refine sl2_ext ?_ ?_ ?_ ?_
    · rw [sl2Transv01_mul_zero, sl2WeylS0_apply_zero, sl2WeylS0_apply_one,
        sl2Transv01_mul_one, sl2Transv01_mul_zero, sl2WeylS0_apply_zero,
        sl2Transv01_mul_one, sl2WeylS0_apply_one]
      ring
    · rw [sl2Transv01_mul_zero, sl2WeylS0_apply_zero, sl2WeylS0_apply_one,
        sl2Transv01_mul_one, sl2Transv01_mul_zero, sl2WeylS0_apply_zero,
        sl2Transv01_mul_one, sl2WeylS0_apply_one]
      ring
    · rw [sl2Transv01_mul_one, sl2WeylS0_apply_one, sl2WeylS0_apply_one,
        sl2Transv01_mul_zero, sl2Transv01_mul_zero, sl2WeylS0_apply_zero, sl2WeylS0_apply_one]
      ring
    · rw [sl2Transv01_mul_one, sl2WeylS0_apply_one, sl2WeylS0_apply_one,
        sl2Transv01_mul_zero, sl2Transv01_mul_zero, sl2WeylS0_apply_zero, sl2WeylS0_apply_one]
      ring
  · rw [mul_assoc]
    refine congrArg (z * ·) ?_
    have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      have h := g.2
      rwa [Matrix.det_fin_two] at h
    set a := g.1 0 0
    set c := g.1 1 0
    have hnotboth : ¬(a = 0 ∧ c = 0) := by
      rintro ⟨ha0, hc0⟩
      change a * g.1 1 1 - g.1 0 1 * c = 1 at hd
      rw [ha0, hc0, zero_mul, mul_zero, sub_zero] at hd
      exact zero_ne_one hd
    set g1 := sl2Transv01 1 * g
    set g2 := sl2Transv01 (-1) * (sl2WeylS0 F * g)
    have hg1_00 : g1.1 0 0 = a + c := by rw [sl2Transv01_mul_zero, one_mul]
    have hg1_10 : g1.1 1 0 = c := sl2Transv01_mul_one 1 g 0
    have hg2_00 : g2.1 0 0 = a + c := by
      rw [sl2Transv01_mul_zero, sl2WeylS0_apply_zero, sl2WeylS0_apply_one]
      ring
    have hg2_10 : g2.1 1 0 = -a := by rw [sl2Transv01_mul_one, sl2WeylS0_apply_one]
    by_cases hc : c = 0
    · have ha : a ≠ 0 := fun ha0 ↦ hnotboth ⟨ha0, hc⟩
      have h20 : g2.1 0 0 ≠ 0 := by rwa [hg2_00, hc, add_zero]
      have h21 : g2.1 1 0 ≠ 0 := by
        rw [hg2_10]
        exact neg_ne_zero.mpr ha
      rw [sl2WeylFactor_eq_one_of_zero s (hg1_10.trans hc),
        sl2WeylFactor_eq_one_of_zero s hc, one_mul, sl2WeylFactor_eq_of_ne_ne s h20 h21]
      have hm1 : Units.mk0 (-g2.1 0 0) (neg_ne_zero.mpr h20) = -Units.mk0 a ha :=
        Units.ext (by simp [hg2_00, hc])
      have hm2 : Units.mk0 (-g2.1 1 0) (neg_ne_zero.mpr h21) = Units.mk0 a ha :=
        Units.ext (by simp [hg2_10])
      rw [hm1, hm2, hs.symm (Units.mk0 a ha) (-Units.mk0 a ha), hs.map_neg_self, inv_one]
    · by_cases ha : a = 0
      · have h10 : g1.1 0 0 ≠ 0 := by rwa [hg1_00, ha, zero_add]
        have h11 : g1.1 1 0 ≠ 0 := by rwa [hg1_10]
        have h21 : g2.1 1 0 = 0 := by simp [hg2_10, ha]
        rw [sl2WeylFactor_eq_of_ne_ne s h10 h11, sl2WeylFactor_eq_of_zero_ne s ha hc,
          sl2WeylFactor_eq_one_of_zero s h21, mul_one]
        have hm1 : Units.mk0 (-g1.1 0 0) (neg_ne_zero.mpr h10) =
            Units.mk0 (-c) (neg_ne_zero.mpr hc) := Units.ext (by simp [hg1_00, ha])
        have hm2 : Units.mk0 (-g1.1 1 0) (neg_ne_zero.mpr h11) =
            Units.mk0 (-c) (neg_ne_zero.mpr hc) := Units.ext (by simp [hg1_10])
        rw [hm1, hm2, hs.map_self_eq_neg_one, hs.map_neg_one_left]
      · have h11 : g1.1 1 0 ≠ 0 := by rwa [hg1_10]
        have h21 : g2.1 1 0 ≠ 0 := by
          rw [hg2_10]
          exact neg_ne_zero.mpr ha
        by_cases hac : a + c = 0
        · rw [sl2WeylFactor_eq_of_zero_ne s (hg1_00.trans hac) h11,
            sl2WeylFactor_eq_of_ne_ne s ha hc,
            sl2WeylFactor_eq_of_zero_ne s (hg2_00.trans hac) h21]
          have hc_eq : -c = a := by
            calc
              -c = a + c - c := by rw [hac, zero_sub]
              _ = a := add_sub_cancel_right a c
          have hm1 : Units.mk0 (-g1.1 1 0) (neg_ne_zero.mpr h11) = Units.mk0 a ha :=
            Units.ext (by simp [hg1_10, hc_eq])
          have hm2 : Units.mk0 (-c) (neg_ne_zero.mpr hc) = Units.mk0 a ha :=
            Units.ext (by simp [hc_eq])
          have hm3 : Units.mk0 (-a) (neg_ne_zero.mpr ha) = -Units.mk0 a ha :=
            Units.ext (by simp)
          have hm4 : Units.mk0 (-g2.1 1 0) (neg_ne_zero.mpr h21) = Units.mk0 a ha :=
            Units.ext (by simp [hg2_10])
          rw [hm1, hm2, hm3, hm4, hs.symm (Units.mk0 a ha) (-Units.mk0 a ha),
            hs.map_neg_self, inv_one, one_mul]
        · have h10 : g1.1 0 0 ≠ 0 := by rwa [hg1_00]
          have h20 : g2.1 0 0 ≠ 0 := by rwa [hg2_00]
          rw [sl2WeylFactor_eq_of_ne_ne s h10 h11, sl2WeylFactor_eq_of_ne_ne s ha hc,
            sl2WeylFactor_eq_of_ne_ne s h20 h21]
          have hm1 : Units.mk0 (-g1.1 0 0) (neg_ne_zero.mpr h10) =
              Units.mk0 (-(a + c)) (neg_ne_zero.mpr hac) := Units.ext (by simp [hg1_00])
          have hm2 : Units.mk0 (-g1.1 1 0) (neg_ne_zero.mpr h11) =
              Units.mk0 (-c) (neg_ne_zero.mpr hc) := Units.ext (by simp [hg1_10])
          have hm3 : Units.mk0 (-g2.1 0 0) (neg_ne_zero.mpr h20) =
              Units.mk0 (-(a + c)) (neg_ne_zero.mpr hac) := Units.ext (by simp [hg2_00])
          have hm4 : Units.mk0 (-g2.1 1 0) (neg_ne_zero.mpr h21) =
              Units.mk0 a ha := Units.ext (by simp [hg2_10])
          rw [hm1, hm2, hm3, hm4]
          exact hs.add_neg ha hc hac

private def sl2WeylWord (u : Fˣ) : PaperLib.Algebra.KTheory.UnstableSteinbergGroup 2 F :=
  let h01 : (0 : Fin 2) ≠ 1 := by decide
  PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01 (u : F) *
    PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01.symm (-(↑u⁻¹ : F)) *
    PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01 (u : F)

private def sl2TorusWord (u : Fˣ) : PaperLib.Algebra.KTheory.UnstableSteinbergGroup 2 F :=
  sl2WeylWord u * sl2WeylWord (-1)

private lemma sl2BruhatAct_weylWord_diag {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    (u v : Fˣ) (z : A) :
    sl2BruhatAct s (sl2WeylWord u) (sl2Diag v, z) =
      (sl2WeylS0 F * sl2Diag (u⁻¹ * v), z * s u⁻¹ (-v)) := by
  classical
  simp only [sl2WeylWord, map_mul, sl2BruhatAct, IndexedSteinbergGroup.lift_gen]
  have h01_lt : ((0 : Fin 2) : ℕ) < ((1 : Fin 2) : ℕ) := by decide
  have h10_lt : ¬(((1 : Fin 2) : ℕ) < ((0 : Fin 2) : ℕ)) := by decide
  simp only [h01_lt, h10_lt, ↓reduceIte, sl2LowerPerm, neg_neg, Equiv.Perm.coe_mul,
    Function.comp_apply, sl2UpperPerm_apply, sl2WeylPerm_inv_apply, sl2WeylPerm_apply]
  set g0 : SL(2, F) := (sl2WeylS0 F)⁻¹ * (sl2Transv01 (u : F) * sl2Diag v)
  set g2 : SL(2, F) := sl2Transv01 (↑u⁻¹ : F) * g0
  have hg0_00 : g0.1 0 0 = 0 := by
    rw [sl2WeylS0_inv_apply_zero, sl2Transv01_mul_one]
    simp [sl2Diag]
  have hg0_01 : g0.1 0 1 = -((v⁻¹ : Fˣ) : F) := by
    rw [sl2WeylS0_inv_apply_zero, sl2Transv01_mul_one]
    simp [sl2Diag]
  have hg0_10 : g0.1 1 0 = (v : F) := by
    rw [sl2WeylS0_inv_apply_one, sl2Transv01_mul_zero]
    simp [sl2Diag]
  have hg0_11 : g0.1 1 1 = (u : F) * ((v⁻¹ : Fˣ) : F) := by
    rw [sl2WeylS0_inv_apply_one, sl2Transv01_mul_zero]
    simp [sl2Diag]
  have hg2_00 : g2.1 0 0 = (↑u⁻¹ : F) * (v : F) := by
    rw [sl2Transv01_mul_zero, hg0_00, hg0_10, zero_add]
  have hg2_01 : g2.1 0 1 = 0 := by
    rw [sl2Transv01_mul_zero, hg0_01, hg0_11]
    simp only [Units.val_inv_eq_inv_val]
    have _ : (u : F) ≠ 0 := u.ne_zero
    field_simp
    ring
  have hg2_10 : g2.1 1 0 = (v : F) := (sl2Transv01_mul_one _ _ _).trans hg0_10
  have hg2_11 : g2.1 1 1 = (u : F) * ((v⁻¹ : Fˣ) : F) := (sl2Transv01_mul_one _ _ _).trans hg0_11
  refine Prod.ext ?_ ?_
  · refine sl2_ext ?_ ?_ ?_ ?_
    · rw [sl2Transv01_mul_zero, sl2WeylS0_apply_zero, sl2WeylS0_apply_one, hg2_10, hg2_00,
        sl2WeylS0_apply_zero]
      simp [sl2Diag, Units.val_inv_eq_inv_val]
    · rw [sl2Transv01_mul_zero, sl2WeylS0_apply_zero, sl2WeylS0_apply_one, hg2_11, hg2_01,
        sl2WeylS0_apply_zero]
      simp [sl2Diag, mul_comm]
    · rw [sl2Transv01_mul_one, sl2WeylS0_apply_one, hg2_00, sl2WeylS0_apply_one]
      simp [sl2Diag]
    · rw [sl2Transv01_mul_one, sl2WeylS0_apply_one, hg2_01, sl2WeylS0_apply_one]
      simp [sl2Diag]
  · have hv0 : g0.1 1 0 ≠ 0 := by
      rw [hg0_10]
      exact v.ne_zero
    have h20 : g2.1 0 0 ≠ 0 := by
      rw [hg2_00]
      exact mul_ne_zero u⁻¹.ne_zero v.ne_zero
    have h21 : g2.1 1 0 ≠ 0 := by
      rw [hg2_10]
      exact v.ne_zero
    have hf0 : sl2WeylFactor s g0 = s (-1) (-v) := by
      rw [sl2WeylFactor_eq_of_zero_ne s hg0_00 hv0]
      exact congrArg (s (-1)) (Units.ext (v := (-v : Fˣ)) (by simp [hg0_10]))
    have hf2 : sl2WeylFactor s g2 = s (u⁻¹ * (-v)) (-v) := by
      rw [sl2WeylFactor_eq_of_ne_ne s h20 h21]
      exact congrArg₂ s (Units.ext (by simp [hg2_00]))
        (Units.ext (v := (-v : Fˣ)) (by simp [hg2_10]))
    rw [hf0, hf2, hs.map_mul_left, hs.map_self_eq_neg_one (-v), ← hs.map_neg_one_left (-v)]
    calc
      z * (s (-1) (-v))⁻¹ * (s u⁻¹ (-v) * s (-1) (-v))
        = z * s u⁻¹ (-v) * ((s (-1) (-v))⁻¹ * s (-1) (-v)) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = z * s u⁻¹ (-v) := by rw [inv_mul_cancel, mul_one]

private lemma sl2BruhatAct_torusWord_diag {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    (u v : Fˣ) (z : A) :
    sl2BruhatAct s (sl2TorusWord u) (sl2Diag v, z) = (sl2Diag (u * v), z * s u (-v)) := by
  classical
  rw [sl2TorusWord, map_mul, Equiv.Perm.coe_mul, Function.comp_apply,
    sl2BruhatAct_weylWord_diag hs (-1) v z]
  have hneg1 : (-1 : Fˣ)⁻¹ = -1 := Units.ext (by simp)
  rw [hneg1]
  set h : SL(2, F) := sl2WeylS0 F * sl2Diag (-1 * v)
  set z1 : A := z * s (-1) (-v)
  simp only [sl2WeylWord, map_mul, sl2BruhatAct, IndexedSteinbergGroup.lift_gen]
  have h01_lt : ((0 : Fin 2) : ℕ) < ((1 : Fin 2) : ℕ) := by decide
  have h10_lt : ¬(((1 : Fin 2) : ℕ) < ((0 : Fin 2) : ℕ)) := by decide
  simp only [h01_lt, h10_lt, ↓reduceIte, sl2LowerPerm, neg_neg, Equiv.Perm.coe_mul,
    Function.comp_apply, sl2UpperPerm_apply, sl2WeylPerm_inv_apply, sl2WeylPerm_apply]
  set g0 : SL(2, F) := (sl2WeylS0 F)⁻¹ * (sl2Transv01 (u : F) * h)
  set g2 : SL(2, F) := sl2Transv01 (↑u⁻¹ : F) * g0
  have hh_00 : h.1 0 0 = 0 := by
    rw [sl2WeylS0_apply_zero]
    simp [sl2Diag]
  have hh_01 : h.1 0 1 = -((v⁻¹ : Fˣ) : F) := by
    rw [sl2WeylS0_apply_zero]
    simp [sl2Diag]
  have hh_10 : h.1 1 0 = (v : F) := by
    rw [sl2WeylS0_apply_one]
    simp [sl2Diag]
  have hh_11 : h.1 1 1 = 0 := by
    rw [sl2WeylS0_apply_one]
    simp [sl2Diag]
  have hg0_00 : g0.1 0 0 = -(v : F) := by
    rw [sl2WeylS0_inv_apply_zero, sl2Transv01_mul_one, hh_10]
  have hg0_01 : g0.1 0 1 = 0 := by
    rw [sl2WeylS0_inv_apply_zero, sl2Transv01_mul_one, hh_11, neg_zero]
  have hg0_10 : g0.1 1 0 = (u : F) * (v : F) := by
    rw [sl2WeylS0_inv_apply_one, sl2Transv01_mul_zero, hh_00, hh_10, zero_add]
  have hg0_11 : g0.1 1 1 = -((v⁻¹ : Fˣ) : F) := by
    rw [sl2WeylS0_inv_apply_one, sl2Transv01_mul_zero, hh_01, hh_11, mul_zero, add_zero]
  have hg2_00 : g2.1 0 0 = 0 := by
    rw [sl2Transv01_mul_zero, hg0_00, hg0_10, Units.val_inv_eq_inv_val]
    have _ : (u : F) ≠ 0 := u.ne_zero
    field_simp
    ring
  have hg2_01 : g2.1 0 1 = -(↑u⁻¹ : F) * ((v⁻¹ : Fˣ) : F) := by
    rw [sl2Transv01_mul_zero, hg0_01, hg0_11]
    ring
  have hg2_10 : g2.1 1 0 = (u : F) * (v : F) := (sl2Transv01_mul_one _ _ _).trans hg0_10
  have hg2_11 : g2.1 1 1 = -((v⁻¹ : Fˣ) : F) := (sl2Transv01_mul_one _ _ _).trans hg0_11
  refine Prod.ext ?_ ?_
  · refine sl2_ext ?_ ?_ ?_ ?_
    · rw [sl2Transv01_mul_zero, sl2WeylS0_apply_zero, sl2WeylS0_apply_one, hg2_10, hg2_00]
      simp [sl2Diag]
    · rw [sl2Transv01_mul_zero, sl2WeylS0_apply_zero, sl2WeylS0_apply_one, hg2_11, hg2_01]
      have huv_zero : -((v⁻¹ : Fˣ) : F) + (u : F) * -(-(↑u⁻¹ : F) * ((v⁻¹ : Fˣ) : F)) = 0 := by
        simp only [Units.val_inv_eq_inv_val]
        have _ : (u : F) ≠ 0 := u.ne_zero
        field_simp
        ring
      rw [huv_zero]
      simp [sl2Diag]
    · rw [sl2Transv01_mul_one, sl2WeylS0_apply_one, hg2_00]
      simp [sl2Diag]
    · rw [sl2Transv01_mul_one, sl2WeylS0_apply_one, hg2_01]
      simp [sl2Diag, mul_comm]
  · have h00 : g0.1 0 0 ≠ 0 := by
      rw [hg0_00]
      exact neg_ne_zero.mpr v.ne_zero
    have h01 : g0.1 1 0 ≠ 0 := by
      rw [hg0_10]
      exact mul_ne_zero u.ne_zero v.ne_zero
    have h21 : g2.1 1 0 ≠ 0 := by
      rw [hg2_10]
      exact mul_ne_zero u.ne_zero v.ne_zero
    have hf0 : sl2WeylFactor s g0 = s v (-(u * v)) := by
      rw [sl2WeylFactor_eq_of_ne_ne s h00 h01]
      exact congrArg₂ s (Units.ext (v := v) (by simp [hg0_00]))
        (Units.ext (v := (-(u * v) : Fˣ)) (by simp [hg0_10]))
    have hf2 : sl2WeylFactor s g2 = s (-1) (-(u * v)) := by
      rw [sl2WeylFactor_eq_of_zero_ne s hg2_00 h21]
      exact congrArg (s (-1)) (Units.ext (v := (-(u * v) : Fˣ)) (by simp [hg2_10]))
    rw [hf0, hf2]
    have hcomb : (s v (-(u * v)))⁻¹ * s (-1) (-(u * v)) = (s (-v) (-(u * v)))⁻¹ := by
      have hnv : (-v : Fˣ) = (-1 : Fˣ) * v := Units.ext (by simp)
      have hsq : (s (-1) (-(u * v)))⁻¹ = s (-1) (-(u * v)) := by
        rw [hs.map_neg_one_left]
        apply inv_eq_of_mul_eq_one_right
        simpa only [sq] using hs.map_neg_one_right_sq (-(u * v))
      rw [hnv, hs.map_mul_left, _root_.mul_inv_rev, hsq, mul_comm]
    have hexp : (s (-v) (-(u * v)))⁻¹ = (s (-1) (-v))⁻¹ * s u (-v) := by
      have huv_eq : (-(u * v) : Fˣ) = u * (-v) := Units.ext (by simp)
      rw [huv_eq, hs.map_mul_right, hs.map_self_eq_neg_one (-v), ← hs.map_neg_one_left (-v),
        _root_.mul_inv_rev, hs.symm u (-v), inv_inv, mul_comm]
    rw [mul_assoc z1, hcomb, hexp]
    simp only [z1, mul_assoc, mul_inv_cancel_left]

/-- **Rank-One Bruhat Symbol Recovery**: in `St₂(F)`, `h₀₁(u) * h₀₁(v) * (h₀₁(u * v))⁻¹` maps
`(1, 1) ∈ SL(2, F) × A` to `(1, s u v)`. -/
theorem sl2BruhatAct_torusCocycle_apply {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    (u v : Fˣ) :
    let h01 : (0 : Fin 2) ≠ 1 := by decide
    let w : Fˣ → PaperLib.Algebra.KTheory.UnstableSteinbergGroup 2 F := fun x ↦
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01 (x : F) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01.symm (-(↑x⁻¹ : F)) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01 (x : F)
    let h : Fˣ → PaperLib.Algebra.KTheory.UnstableSteinbergGroup 2 F := fun x ↦ w x * w (-1)
    sl2BruhatAct s (h u * h v * (h (u * v))⁻¹) (1, 1) = (1, s u v) := by
  change sl2BruhatAct s (sl2TorusWord u * sl2TorusWord v * (sl2TorusWord (u * v))⁻¹) (1, 1) =
    (1, s u v)
  have hd_one : sl2Diag (1 : Fˣ) = 1 :=
    sl2_ext (by simp [sl2Diag]) (by simp [sl2Diag]) (by simp [sl2Diag]) (by simp [sl2Diag])
  have hneg_inv : ∀ x : Fˣ, s x (-x⁻¹) = 1 := fun x ↦ by
    rw [show (-x⁻¹ : Fˣ) = (-1 : Fˣ) * x⁻¹ from Units.ext (by simp), hs.map_mul_right,
      hs.map_inv_right, hs.map_self_eq_neg_one, mul_inv_cancel]
  have hinv_act : (sl2BruhatAct s (sl2TorusWord (u * v)))⁻¹ (1, 1) = (sl2Diag (u * v)⁻¹, 1) := by
    apply (sl2BruhatAct s (sl2TorusWord (u * v))).injective
    change (sl2BruhatAct s (sl2TorusWord (u * v)) *
      (sl2BruhatAct s (sl2TorusWord (u * v)))⁻¹) (1, 1) = _
    rw [mul_inv_cancel, Equiv.Perm.one_apply, sl2BruhatAct_torusWord_diag hs,
      mul_inv_cancel, hd_one, hneg_inv (u * v), mul_one]
  rw [map_mul, map_mul, map_inv, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
    Function.comp_apply, hinv_act, sl2BruhatAct_torusWord_diag hs v,
    sl2BruhatAct_torusWord_diag hs u]
  have hv_eq : v * (u * v)⁻¹ = u⁻¹ := by group
  rw [hv_eq, mul_inv_cancel, hd_one, hneg_inv u, mul_one, one_mul]
  have hv1 : (-(u * v)⁻¹ : Fˣ) = (-v⁻¹) * u⁻¹ := Units.ext (by simp [mul_comm])
  rw [hv1, hs.map_mul_right, hneg_inv v, one_mul, hs.map_inv_right, hs.symm u v, inv_inv]

/-- **Archimedean Hilbert Non-Splitting Witness**: over `ℝ` with `TauCeti.hilbertSymbol`,
`sl2WeylS0 ℝ ^ 4 = 1` whereas `(sl2WeylPerm TauCeti.hilbertSymbol ^ 4) (1, 1) = (1, -1)`. -/
theorem sl2WeylPerm_pow_four_hilbertSymbol_real :
    sl2WeylS0 ℝ ^ 4 = 1 ∧
      (sl2WeylPerm (R := ℝ) TauCeti.hilbertSymbol ^ 4) (1, (1 : ℤˣ)) = (1, -1) := by
  have hS2 : sl2WeylS0 ℝ * sl2WeylS0 ℝ = sl2Diag (-1) := by
    refine sl2_ext ?_ ?_ ?_ ?_
    · rw [sl2WeylS0_apply_zero]
      simp [sl2WeylS0, sl2Diag]
    · rw [sl2WeylS0_apply_zero]
      simp [sl2WeylS0, sl2Diag]
    · rw [sl2WeylS0_apply_one]
      simp [sl2WeylS0, sl2Diag]
    · rw [sl2WeylS0_apply_one]
      simp [sl2WeylS0, sl2Diag]
  have hD2 : sl2Diag (-1 : ℝˣ) * sl2Diag (-1) = 1 := by
    refine sl2_ext ?_ ?_ ?_ ?_
    · rw [sl2_mul_val]
      simp [sl2Diag]
    · rw [sl2_mul_val]
      simp [sl2Diag]
    · rw [sl2_mul_val]
      simp [sl2Diag]
    · rw [sl2_mul_val]
      simp [sl2Diag]
  have hS4 : sl2WeylS0 ℝ ^ 4 = 1 := by
    calc
      sl2WeylS0 ℝ ^ 4 = (sl2WeylS0 ℝ * sl2WeylS0 ℝ) * (sl2WeylS0 ℝ * sl2WeylS0 ℝ) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := by rw [hS2, hD2]
  refine ⟨hS4, ?_⟩
  have hf1 : sl2WeylFactor TauCeti.hilbertSymbol (1 : SL(2, ℝ)) = 1 :=
    sl2WeylFactor_eq_one_of_zero _ (by simp)
  have hf2 : sl2WeylFactor TauCeti.hilbertSymbol (sl2WeylS0 ℝ) = 1 := by
    have h00 : (sl2WeylS0 ℝ).1 0 0 = 0 := by simp [sl2WeylS0]
    have h10 : (sl2WeylS0 ℝ).1 1 0 = -1 := by simp [sl2WeylS0]
    have hc : (sl2WeylS0 ℝ).1 1 0 ≠ 0 := by
      rw [h10]
      norm_num
    rw [sl2WeylFactor_eq_of_zero_ne _ h00 hc]
    have hmk : Units.mk0 (-(sl2WeylS0 ℝ).1 1 0) (neg_ne_zero.mpr hc) = (1 : ℝˣ) :=
      Units.ext (by simp [h10])
    rw [hmk]
    exact TauCeti.hilbertSymbol_one_right (-1)
  have hf3 : sl2WeylFactor TauCeti.hilbertSymbol (sl2Diag (-1 : ℝˣ)) = 1 :=
    sl2WeylFactor_eq_one_of_zero _ (by simp [sl2Diag])
  have hf4 : sl2WeylFactor TauCeti.hilbertSymbol (sl2WeylS0 ℝ * sl2Diag (-1 : ℝˣ)) = -1 := by
    have h00 : (sl2WeylS0 ℝ * sl2Diag (-1 : ℝˣ)).1 0 0 = 0 := by
      rw [sl2WeylS0_apply_zero]
      simp [sl2Diag]
    have h10 : (sl2WeylS0 ℝ * sl2Diag (-1 : ℝˣ)).1 1 0 = 1 := by
      rw [sl2WeylS0_apply_one]
      simp [sl2Diag]
    have hc : (sl2WeylS0 ℝ * sl2Diag (-1 : ℝˣ)).1 1 0 ≠ 0 := by
      rw [h10]
      exact one_ne_zero
    rw [sl2WeylFactor_eq_of_zero_ne _ h00 hc]
    have hmk : Units.mk0 (-(sl2WeylS0 ℝ * sl2Diag (-1 : ℝˣ)).1 1 0) (neg_ne_zero.mpr hc) =
        (-1 : ℝˣ) := Units.ext (by simp [h10])
    rw [hmk]
    exact (TauCeti.hilbertSymbol_real_eq_neg_one_iff (-1) (-1)).mpr ⟨by norm_num, by norm_num⟩
  have hp4 : sl2WeylPerm (R := ℝ) TauCeti.hilbertSymbol ^ 4 =
      sl2WeylPerm TauCeti.hilbertSymbol *
        (sl2WeylPerm TauCeti.hilbertSymbol *
          (sl2WeylPerm TauCeti.hilbertSymbol * sl2WeylPerm TauCeti.hilbertSymbol)) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [hp4]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, sl2WeylPerm_apply, mul_one, hf1, hf2, hS2,
    hf3, hf4]
  rw [← mul_assoc, hS2, hD2, one_mul]

/-- Concrete rank-one recovery witness: over `ℝ`, the Steinberg torus cocycle at `(-1, -1)` maps
`(1, 1)` to `(1, -1)` under `sl2BruhatAct TauCeti.hilbertSymbol`. -/
theorem sl2BruhatAct_hilbert_neg_one :
    let h01 : (0 : Fin 2) ≠ 1 := by decide
    let w : ℝˣ → PaperLib.Algebra.KTheory.UnstableSteinbergGroup 2 ℝ := fun x ↦
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01 (x : ℝ) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01.symm (-(↑x⁻¹ : ℝ)) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01 (x : ℝ)
    let h : ℝˣ → PaperLib.Algebra.KTheory.UnstableSteinbergGroup 2 ℝ := fun x ↦ w x * w (-1)
    sl2BruhatAct TauCeti.hilbertSymbol (h (-1) * h (-1) * (h ((-1) * (-1)))⁻¹)
      (1, (1 : ℤˣ)) = (1, -1) := by
  dsimp only
  rw [sl2BruhatAct_torusCocycle_apply isSteinbergSymbol_hilbertSymbol_real (-1) (-1)]
  exact congrArg (Prod.mk 1)
    ((TauCeti.hilbertSymbol_real_eq_neg_one_iff (-1) (-1)).mpr ⟨by norm_num, by norm_num⟩)

/-- **Sharpness of the Steinberg Hypothesis**: the symmetric bimultiplicative map
`dyadicParityPairing` on `ℚˣ` fails `X₀₁(1) * X₁₀(-1) * X₀₁(1) = W₀` on `SL(2, ℚ) × ℤˣ`. -/
theorem dyadicParityPairing_sl2Weyl_ne :
    sl2UpperPerm (R := ℚ) (A := ℤˣ) 1 *
        sl2LowerPerm dyadicParityPairing (-1) *
        sl2UpperPerm (R := ℚ) (A := ℤˣ) 1 ≠
      sl2WeylPerm dyadicParityPairing := by
  intro hEq
  have hkey : sl2UpperPerm (R := ℚ) (A := ℤˣ) 1 * sl2WeylPerm dyadicParityPairing *
      sl2UpperPerm 1 =
      sl2WeylPerm dyadicParityPairing * sl2UpperPerm (-1) * sl2WeylPerm dyadicParityPairing := by
    have hmul := congrArg (· * (sl2UpperPerm (-1) * sl2WeylPerm dyadicParityPairing)) hEq
    rw [sl2LowerPerm, neg_neg] at hmul
    have hcan : sl2UpperPerm (1 : ℚ) * sl2UpperPerm (A := ℤˣ) (-1) = 1 := by
      rw [← sl2UpperPerm_add, add_neg_cancel]
      ext ⟨g, z⟩ : 1
      simp [sl2UpperPerm, sl2Transv01_zero]
    have hlhs : sl2UpperPerm 1 *
        (sl2WeylPerm dyadicParityPairing * sl2UpperPerm 1 * (sl2WeylPerm dyadicParityPairing)⁻¹) *
        sl2UpperPerm 1 * (sl2UpperPerm (-1) * sl2WeylPerm dyadicParityPairing) =
        sl2UpperPerm 1 * sl2WeylPerm dyadicParityPairing * sl2UpperPerm 1 := by
      calc
        _ = sl2UpperPerm 1 * sl2WeylPerm dyadicParityPairing * sl2UpperPerm 1 *
              (sl2WeylPerm dyadicParityPairing)⁻¹ *
              (sl2UpperPerm 1 * sl2UpperPerm (-1)) * sl2WeylPerm dyadicParityPairing := by group
        _ = sl2UpperPerm 1 * sl2WeylPerm dyadicParityPairing * sl2UpperPerm 1 := by
              rw [hcan, mul_one, inv_mul_cancel_right]
    change sl2UpperPerm 1 *
        (sl2WeylPerm dyadicParityPairing * sl2UpperPerm 1 * (sl2WeylPerm dyadicParityPairing)⁻¹) *
        sl2UpperPerm 1 * (sl2UpperPerm (-1) * sl2WeylPerm dyadicParityPairing) =
      sl2WeylPerm dyadicParityPairing *
        (sl2UpperPerm (-1) * sl2WeylPerm dyadicParityPairing) at hmul
    rw [hlhs, ← mul_assoc] at hmul
    exact hmul
  let u : ℚˣ := Units.mk0 (2⁻¹ : ℚ) (by norm_num)
  let g : SL(2, ℚ) := sl2Transv10 1 * sl2Diag u
  have heval := congrArg (fun π : Equiv.Perm (SL(2, ℚ) × ℤˣ) ↦ (π (g, 1)).2) hkey
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, sl2UpperPerm_apply,
    sl2WeylPerm_apply] at heval
  have hg00 : g.1 0 0 = 2⁻¹ := by
    rw [sl2_mul_val]
    simp [sl2Transv10, sl2Diag, u]
  have hg10 : g.1 1 0 = 2⁻¹ := by
    rw [sl2_mul_val]
    simp [sl2Transv10, sl2Diag, u]
  set gL := sl2Transv01 1 * g
  set gR := sl2Transv01 (-1) * (sl2WeylS0 ℚ * g)
  have hgL00 : gL.1 0 0 = 1 := by
    rw [sl2Transv01_mul_zero, hg00, hg10]
    norm_num
  have hgL10 : gL.1 1 0 = 2⁻¹ := (sl2Transv01_mul_one _ _ _).trans hg10
  have hgR00 : gR.1 0 0 = 1 := by
    rw [sl2Transv01_mul_zero, sl2WeylS0_apply_zero, sl2WeylS0_apply_one, hg00, hg10]
    norm_num
  have hgR10 : gR.1 1 0 = -(2⁻¹ : ℚ) := by
    rw [sl2Transv01_mul_one, sl2WeylS0_apply_one, hg00]
  have hdyad_neg1 : ∀ x : ℚˣ, dyadicParityPairing (-1) x = 1 := fun x ↦ by
    rw [dyadicParityPairing_def]
    have hv : padicValRat 2 ((-1 : ℚˣ) : ℚ) = 0 := by simp
    rw [hv, zero_mul, zpow_zero]
  have hfL : sl2WeylFactor dyadicParityPairing gL = 1 := by
    have ha : gL.1 0 0 ≠ 0 := by
      rw [hgL00]
      norm_num
    have hc : gL.1 1 0 ≠ 0 := by
      rw [hgL10]
      norm_num
    rw [sl2WeylFactor_eq_of_ne_ne _ ha hc]
    have hm1 : Units.mk0 (-gL.1 0 0) (neg_ne_zero.mpr ha) = (-1 : ℚˣ) :=
      Units.ext (by simp [hgL00])
    rw [hm1, hdyad_neg1]
  have hfg : sl2WeylFactor dyadicParityPairing g = -1 := by
    have ha : g.1 0 0 ≠ 0 := by
      rw [hg00]
      norm_num
    have hc : g.1 1 0 ≠ 0 := by
      rw [hg10]
      norm_num
    rw [sl2WeylFactor_eq_of_ne_ne _ ha hc]
    have hm1 : Units.mk0 (-g.1 0 0) (neg_ne_zero.mpr ha) = (-1 : ℚˣ) * u :=
      Units.ext (by simp [hg00, u])
    have hm2 : Units.mk0 (-g.1 1 0) (neg_ne_zero.mpr hc) = (-1 : ℚˣ) * u :=
      Units.ext (by simp [hg10, u])
    rw [hm1, hm2, dyadicParityPairing_mul_left, dyadicParityPairing_mul_right,
      dyadicParityPairing_mul_right, hdyad_neg1, hdyad_neg1, dyadicParityPairing_symm u (-1),
      hdyad_neg1, one_mul, one_mul, one_mul, dyadicParityPairing_half_self]
  have hfR : sl2WeylFactor dyadicParityPairing gR = 1 := by
    have ha : gR.1 0 0 ≠ 0 := by
      rw [hgR00]
      norm_num
    have hc : gR.1 1 0 ≠ 0 := by
      rw [hgR10]
      norm_num
    rw [sl2WeylFactor_eq_of_ne_ne _ ha hc]
    have hm1 : Units.mk0 (-gR.1 0 0) (neg_ne_zero.mpr ha) = (-1 : ℚˣ) :=
      Units.ext (by simp [hgR00])
    rw [hm1, hdyad_neg1]
  rw [hfL, hfg, hfR] at heval
  exact absurd heval (by decide)

end RankOneSL2Field

end PaperLib.Algebra.KTheory
