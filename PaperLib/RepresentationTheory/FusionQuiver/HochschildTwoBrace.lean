module

public import PaperLib.RepresentationTheory.FusionQuiver.HochschildCochains

/-!
# Gerstenhaber–Voronov `2`-Brace Coboundary, Cup Leibniz Rule, and Cup-Circle Law

For any commutative ring `R` and associative unital `R`-algebra `A`, this module proves
Gerstenhaber–Voronov's `2`-brace coboundary homotopy identity on Hochschild cochains
`C^p(A, A)` (`p ≥ 2`), deduces that the multiplication `2`-cochain `μ` is a Hochschild
`2`-cocycle and that the cochain cup product satisfies the differential graded Leibniz rule
`δ(f ⌣ g) = (δ f) ⌣ g + (-1)^p • (f ⌣ (δ g))`, and proves the right cup-circle derivation
identity `(y ⌣ z) ∘ x = (y ∘ x) ⌣ z + (-1)^{q(p-1)} • y ⌣ (z ∘ x)` under standard Lean axioms.

## Main declarations

* `Hochschild.zero_hochschildTwoBrace`, `Hochschild.hochschildTwoBrace_zero_mid`,
  `Hochschild.hochschildTwoBrace_zero_right`.
* `Hochschild.algebraHochschildCoboundary_hochschildGerstenhaberBracket`,
  `Hochschild.algebraHochschildCoboundary_koszulGerstenhaberBracket`.
* `Hochschild.algebraHochschildCoboundary_hochschildTwoBrace`
* `Hochschild.algebraHochschildCoboundary_hochschildMul`
* `Hochschild.algebraHochschildCoboundary_hochschildCup`
* `Hochschild.hochschildCup_circle_right`
-/

public section
noncomputable section

open TauCeti
open scoped BigOperators

namespace Hochschild
universe u v

section TwoBrace
variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

private theorem neg_negOnePow (k : ℤ) : -(k.negOnePow) = (k + 1).negOnePow := by
  rw [Int.negOnePow_add, Int.negOnePow_one, mul_neg_one]

private theorem negOnePow_eq_of_even {a b : ℤ} (k : ℤ) (h : a - b = 2 * k) :
    a.negOnePow = b.negOnePow := by rw [Int.negOnePow_eq_iff]; exact ⟨k, by omega⟩

@[simp] theorem zero_hochschildTwoBrace {p q r : ℕ} (y : algebraHochschildCochains R A q)
    (z : algebraHochschildCochains R A r) :
    hochschildTwoBrace (0 : algebraHochschildCochains R A p) y z = 0 := by
  rw [hochschildTwoBrace_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs
  · have h0 : hochschildBraceAt i (0 : algebraHochschildCochains R A p) y = 0 := by
      ext a; simp [hochschildBraceAt_apply]
    rw [h0, show hochschildBraceAt _ (0 : algebraHochschildCochains R A _) z = 0 from by
      ext a; simp [hochschildBraceAt_apply], smul_zero]
  · rfl

@[simp] theorem hochschildTwoBrace_zero_mid {p q r : ℕ} (x : algebraHochschildCochains R A p)
    (z : algebraHochschildCochains R A r) :
    hochschildTwoBrace x (0 : algebraHochschildCochains R A q) z = 0 := by
  rw [hochschildTwoBrace_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs
  · have h0 : hochschildBraceAt i x (0 : algebraHochschildCochains R A q) = 0 :=
      (hochschildBraceAtLinear_apply i x 0).symm.trans
        (map_zero (hochschildBraceAtLinear R A i q x))
    rw [h0, show hochschildBraceAt _ (0 : algebraHochschildCochains R A _) z = 0 from by
      ext a; simp [hochschildBraceAt_apply], smul_zero]
  · rfl

@[simp] theorem hochschildTwoBrace_zero_right {p q r : ℕ} (x : algebraHochschildCochains R A p)
    (y : algebraHochschildCochains R A q) :
    hochschildTwoBrace x y (0 : algebraHochschildCochains R A r) = 0 := by
  rw [hochschildTwoBrace_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs
  · have h0 : hochschildBraceAt ⟨(j : ℕ) - 1 + q, by have := j.isLt; omega⟩
        (hochschildBraceAt i x y) (0 : algebraHochschildCochains R A r) = 0 :=
      (hochschildBraceAtLinear_apply _ _ 0).symm.trans
        (map_zero (hochschildBraceAtLinear R A _ r _))
    rw [h0, smul_zero]
  · rfl

/-- Differential compatibility of the Gerstenhaber bracket:
`δ[f, g]_G = (-1)^(q-1) • [δ f, g]_G + [f, δ g]_G` for `1 ≤ p + q`. -/
theorem algebraHochschildCoboundary_hochschildGerstenhaberBracket {p q : ℕ} (hpq : 1 ≤ p + q)
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q) :
    algebraHochschildCast R A (by omega : p + q - 1 + 1 = p + q)
        (algebraHochschildCoboundary R A (p + q - 1) (hochschildGerstenhaberBracket f g)) =
      ((q : ℤ) - 1).negOnePow •
        algebraHochschildCast R A (by omega : p + 1 + q - 1 = p + q)
          (hochschildGerstenhaberBracket (algebraHochschildCoboundary R A p f) g) +
      algebraHochschildCast R A (by omega : p + (q + 1) - 1 = p + q)
        (hochschildGerstenhaberBracket f (algebraHochschildCoboundary R A q g)) := by
  have h1 := algebraHochschildCoboundary_hochschildCircle hpq f g
  have h2 := congrArg ((((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow • ·)
    (congrArg (algebraHochschildCast R A (Nat.add_comm q p))
      (algebraHochschildCoboundary_hochschildCircle (by omega : 1 ≤ q + p) g f))
  have hrhs : (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow •
      algebraHochschildCast R A (Nat.add_comm q p)
        ((((q : ℤ) + 1) * (p : ℤ) - 1).negOnePow •
          (hochschildCup g f - ((q : ℤ) * (p : ℤ)).negOnePow •
            algebraHochschildCast R A (Nat.add_comm p q) (hochschildCup f g))) =
      (((p : ℤ) + 1) * (q : ℤ) - 1).negOnePow •
        (hochschildCup f g - ((p : ℤ) * (q : ℤ)).negOnePow •
          algebraHochschildCast R A (Nat.add_comm q p) (hochschildCup g f)) := by
    simp only [algebraHochschildCast_units_smul, map_sub, algebraHochschildCast_trans,
      algebraHochschildCast_refl, smul_sub, smul_smul, ← Int.negOnePow_add]
    have s1 : (((p : ℤ) - 1) * ((q : ℤ) - 1) + (((q : ℤ) + 1) * (p : ℤ) - 1 +
        (q : ℤ) * (p : ℤ))).negOnePow = -((((p : ℤ) + 1) * (q : ℤ) - 1).negOnePow) := by
      rw [neg_negOnePow]; exact negOnePow_eq_of_even ((p : ℤ) * (q : ℤ) - (q : ℤ)) (by ring)
    have s2 : (((p : ℤ) - 1) * ((q : ℤ) - 1) + (((q : ℤ) + 1) * (p : ℤ) - 1)).negOnePow =
        -((((p : ℤ) + 1) * (q : ℤ) - 1 + (p : ℤ) * (q : ℤ)).negOnePow) := by
      rw [neg_negOnePow]; exact negOnePow_eq_of_even (-(q : ℤ)) (by ring)
    rw [s1, s2]; simp only [Units.neg_smul]; abel
  have hsub := congrArg₂ (· - ·) h1 h2; rw [hrhs, sub_self] at hsub
  have hcast_gf : algebraHochschildCast R A (by omega : q + p - 1 + 1 = p + q)
      (algebraHochschildCoboundary R A (q + p - 1) (hochschildCircle g f)) =
      algebraHochschildCast R A (by omega : p + q - 1 + 1 = p + q)
        (algebraHochschildCoboundary R A (p + q - 1)
          (algebraHochschildCast R A (by omega : q + p - 1 = p + q - 1)
            (hochschildCircle g f))) := by
    rw [← algebraHochschildCast_coboundary R A (by omega : q + p - 1 = p + q - 1),
      algebraHochschildCast_trans]
  have hs_f : (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow =
      ((q : ℤ) - 1).negOnePow * (((p + 1 : ℕ) - 1 : ℤ) * ((q : ℤ) - 1)).negOnePow := by
    rw [← Int.negOnePow_add]; exact negOnePow_eq_of_even (-((q : ℤ) - 1)) (by push_cast; ring)
  have hs_g : (((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow * ((p : ℤ) - 1).negOnePow =
      (((p : ℤ) - 1) * ((q + 1 : ℕ) - 1 : ℤ)).negOnePow := by
    rw [← Int.negOnePow_add]; exact negOnePow_eq_of_even 0 (by push_cast; ring)
  simp only [map_sub, algebraHochschildCast_units_smul, algebraHochschildCast_trans,
    smul_sub, smul_smul, hcast_gf] at hsub
  simp only [hochschildGerstenhaberBracket_def, map_sub, algebraHochschildCast_units_smul,
    LinearMap.map_smul_of_tower, algebraHochschildCast_trans, smul_sub, smul_smul, ← hs_f, ← hs_g]
  exact eq_of_sub_eq_zero (by rw [← hsub]; abel)

/-- Differential compatibility of the Koszul-normalized Gerstenhaber bracket:
`δ{f, g}_G = {δ f, g}_G + (-1)^(p-1) • {f, δ g}_G` for `1 ≤ p + q`. -/
theorem algebraHochschildCoboundary_koszulGerstenhaberBracket {p q : ℕ} (hpq : 1 ≤ p + q)
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q) :
    algebraHochschildCast R A (by omega : p + q - 1 + 1 = p + q)
        (algebraHochschildCoboundary R A (p + q - 1) (koszulGerstenhaberBracket f g)) =
      algebraHochschildCast R A (by omega : p + 1 + q - 1 = p + q)
          (koszulGerstenhaberBracket (algebraHochschildCoboundary R A p f) g) +
      ((p : ℤ) - 1).negOnePow •
        algebraHochschildCast R A (by omega : p + (q + 1) - 1 = p + q)
          (koszulGerstenhaberBracket f (algebraHochschildCoboundary R A q g)) := by
  have h := congrArg ((((p : ℤ) - 1) * ((q : ℤ) - 1)).negOnePow • ·)
    (algebraHochschildCoboundary_hochschildGerstenhaberBracket hpq f g)
  simp only [koszulGerstenhaberBracket_def, LinearMap.map_smul_of_tower,
    algebraHochschildCast_units_smul, smul_add, smul_smul] at h ⊢
  rw [h]; congr 1
  · congr 1; rw [← Int.negOnePow_add]; exact negOnePow_eq_of_even 0 (by push_cast; ring)
  · congr 1; rw [← Int.negOnePow_add]; exact negOnePow_eq_of_even (1 - (p : ℤ)) (by push_cast; ring)

omit [CommRing R] [Ring A] [Algebra R A] in
private theorem sum_dite_fin_bij {M : Type*} [AddCommMonoid M] {m n : ℕ}
    {P : Fin m → Prop} [DecidablePred P] {Q : Fin n → Prop} [DecidablePred Q]
    (F : ∀ a : Fin m, P a → M) (G : ∀ b : Fin n, Q b → M)
    (toFun : ∀ a : Fin m, P a → Fin n) (invFun : ∀ b : Fin n, Q b → Fin m)
    (hQ : ∀ a ha, Q (toFun a ha)) (hP : ∀ b hb, P (invFun b hb))
    (hleft : ∀ a ha, invFun (toFun a ha) (hQ a ha) = a)
    (hright : ∀ b hb, toFun (invFun b hb) (hP b hb) = b)
    (heq : ∀ a ha, F a ha = G (toFun a ha) (hQ a ha)) :
    (∑ a : Fin m, if ha : P a then F a ha else 0) =
      ∑ b : Fin n, if hb : Q b then G b hb else 0 := by
  have h1 : (∑ a : Fin m, if ha : P a then F a ha else 0) =
      ∑ a ∈ Finset.univ.filter P, if ha : P a then F a ha else 0 :=
    (Finset.sum_filter_of_ne fun _ _ h ↦ by by_contra h'; exact h (dite_eq_right h')).symm
  have h2 : (∑ b : Fin n, if hb : Q b then G b hb else 0) =
      ∑ b ∈ Finset.univ.filter Q, if hb : Q b then G b hb else 0 :=
    (Finset.sum_filter_of_ne fun _ _ h ↦ by by_contra h'; exact h (dite_eq_right h')).symm
  rw [h1, h2]
  refine Finset.sum_bij (fun a ha ↦ toFun a (Finset.mem_filter.1 ha).2)
    (fun a ha ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ a (Finset.mem_filter.1 ha).2⟩)
    (fun a₁ ha₁ a₂ ha₂ h ↦ by
      rw [← hleft a₁ (Finset.mem_filter.1 ha₁).2, ← hleft a₂ (Finset.mem_filter.1 ha₂).2]; congr 1)
    (fun b hb ↦ ⟨invFun b (Finset.mem_filter.1 hb).2,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hP b (Finset.mem_filter.1 hb).2⟩,
      hright b (Finset.mem_filter.1 hb).2⟩)
    (fun a ha ↦ by
      have hp := (Finset.mem_filter.1 ha).2
      rw [dite_eq_left hp, dite_eq_left (hQ a hp)]; exact heq a hp)

private theorem braceAt_cast_left {p p' q : ℕ} (hp : p = p') (i : Fin p')
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q) :
    hochschildBraceAt i (algebraHochschildCast R A hp f) g =
      algebraHochschildCast R A (by omega : p + q - 1 = p' + q - 1)
        (hochschildBraceAt (finCongr hp.symm i) f g) := by subst hp; simp

private theorem braceAt_cast_right {p q q' : ℕ} (hq : q = q') (i : Fin p)
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q) :
    hochschildBraceAt i f (algebraHochschildCast R A hq g) =
      algebraHochschildCast R A (by omega : p + q - 1 = p + q' - 1)
        (hochschildBraceAt i f g) := by subst hq; simp

private theorem braceAt_usmul_l {p q : ℕ} (c : ℤˣ) (i : Fin p)
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q) :
    hochschildBraceAt i (c • f) g = c • hochschildBraceAt i f g := by
  simp only [Units.smul_def, ← hochschildBraceAtLinear_apply, map_zsmul, LinearMap.smul_apply]

private theorem braceAt_usmul_r {p q : ℕ} (c : ℤˣ) (i : Fin p)
    (f : algebraHochschildCochains R A p) (g : algebraHochschildCochains R A q) :
    hochschildBraceAt i f (c • g) = c • hochschildBraceAt i f g := by
  simp only [Units.smul_def, ← hochschildBraceAtLinear_apply, map_zsmul]

private theorem braceAt_braceAt_gt {p q r : ℕ} {i : Fin p} {k : Fin (p + q - 1)}
    (hik : (i : ℕ) + q ≤ k) (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) (h : algebraHochschildCochains R A r) :
    hochschildBraceAt k (hochschildBraceAt i f g) h =
      algebraHochschildCast R A
        (by have := i.isLt; have := k.isLt; omega : p + r - 1 + q - 1 = p + q - 1 + r - 1)
        (hochschildBraceAt ⟨i, by have := i.isLt; have := k.isLt; omega⟩
          (hochschildBraceAt
            ⟨(k : ℕ) - q + 1, by have := i.isLt; have := k.isLt; omega⟩ f h) g) := by
  let i' : Fin p := ⟨(k : ℕ) - q + 1, by have := i.isLt; have := k.isLt; omega⟩
  let k' : Fin (p + r - 1) := ⟨i, by have := i.isLt; have := k.isLt; omega⟩
  have hc := congrArg (algebraHochschildCast R A
    (by have := i.isLt; have := k.isLt; omega : p + r - 1 + q - 1 = p + q - 1 + r - 1))
    (hochschildBraceAt_comp_of_lt (by dsimp [i', k']; omega : (k' : ℕ) < i') f h g)
  rw [algebraHochschildCast_trans, algebraHochschildCast_refl] at hc
  have h1 : (⟨(i' : ℕ) - 1 + q, by have := i'.isLt; omega⟩ : Fin (p + q - 1)) = k :=
    Fin.ext (by dsimp [i']; omega)
  have h2 : (⟨(k' : ℕ), by have := i.isLt; omega⟩ : Fin p) = i := Fin.ext rfl
  rw [h1, h2] at hc; exact hc.symm

private theorem braceAt_mul_one_cup {p q r : ℕ} (j : Fin p)
    (x : algebraHochschildCochains R A p) (y : algebraHochschildCochains R A q)
    (z : algebraHochschildCochains R A r) :
    algebraHochschildCast R A
        (by have := j.isLt; omega : 2 + p - 1 + q - 1 + r - 1 = q + (p + r - 1))
      (hochschildBraceAt ⟨(j : ℕ) + q, by have := j.isLt; omega⟩
        (hochschildBraceAt ⟨0, by have := j.isLt; omega⟩
          (hochschildBraceAt (1 : Fin 2) (hochschildMul R A) x) y) z) =
      hochschildCup y (hochschildBraceAt j x z) := by
  ext a
  simp only [algebraHochschildCast_apply, hochschildBraceAt_apply, hochschildMul_apply,
    hochschildCup_apply, Fin.val_zero,
    hochschildBraceTuple_apply_of_lt (1 : Fin 2) (0 : Fin 2) Nat.zero_lt_one,
    hochschildBraceTuple_apply_of_eq 1 1 rfl]
  rw [hochschildBraceTuple_apply_of_eq (⟨0, by have := j.isLt; omega⟩ : Fin (2 + p - 1)) _
    (by simp)]
  refine congrArg₂ (· * ·) (congrArg y (funext fun u ↦ ?_)) (congrArg x (funext fun t ↦ ?_))
  · simp only [hochschildBraceSlice_apply]
    rw [hochschildBraceTuple_apply_of_lt ⟨(j : ℕ) + q, by have := j.isLt; omega⟩ _
      (by dsimp; have := u.isLt; omega)]
    exact congrArg a (Fin.ext (by simp))
  · simp only [hochschildBraceSlice_apply, Fin.val_one]
    rw [hochschildBraceTuple_apply_of_gt (⟨0, by have := j.isLt; omega⟩ : Fin (2 + p - 1))
      ⟨1 + t, by have := t.isLt; omega⟩ (by simp)]
    rcases lt_trichotomy t j with htj | rfl | hjt
    · rw [hochschildBraceTuple_apply_of_lt ⟨(j : ℕ) + q, by have := j.isLt; omega⟩ _
        (by dsimp; omega), hochschildBraceTuple_apply_of_lt j t htj]
      exact congrArg a (Fin.ext (by simp; omega))
    · rw [hochschildBraceTuple_apply_of_eq ⟨(t : ℕ) + q, by have := t.isLt; omega⟩ _ (by simp),
        hochschildBraceTuple_apply_of_eq t t rfl]
      exact congrArg z (funext fun u ↦ by
        simp only [hochschildBraceSlice_apply]; exact congrArg a (Fin.ext (by simp; omega)))
    · rw [hochschildBraceTuple_apply_of_gt ⟨(j : ℕ) + q, by have := j.isLt; omega⟩ _
        (by dsimp; omega), hochschildBraceTuple_apply_of_gt j t hjt]
      exact congrArg a (Fin.ext (by simp; omega))

private theorem twoBrace_cast_l {p p' q r : ℕ} (hp : p = p') (x : algebraHochschildCochains R A p)
    (y : algebraHochschildCochains R A q) (z : algebraHochschildCochains R A r) :
    hochschildTwoBrace (algebraHochschildCast R A hp x) y z =
      algebraHochschildCast R A (by omega : p + q - 1 + r - 1 = p' + q - 1 + r - 1)
        (hochschildTwoBrace x y z) := by subst hp; simp

private theorem twoBrace_cast_m {p q q' r : ℕ} (hq : q = q') (x : algebraHochschildCochains R A p)
    (y : algebraHochschildCochains R A q) (z : algebraHochschildCochains R A r) :
    hochschildTwoBrace x (algebraHochschildCast R A hq y) z =
      algebraHochschildCast R A (by omega : p + q - 1 + r - 1 = p + q' - 1 + r - 1)
        (hochschildTwoBrace x y z) := by subst hq; simp

private theorem twoBrace_cast_r {p q r r' : ℕ} (hr : r = r') (x : algebraHochschildCochains R A p)
    (y : algebraHochschildCochains R A q) (z : algebraHochschildCochains R A r) :
    hochschildTwoBrace x y (algebraHochschildCast R A hr z) =
      algebraHochschildCast R A (by omega : p + q - 1 + r - 1 = p + q - 1 + r' - 1)
        (hochschildTwoBrace x y z) := by subst hr; simp

private theorem twoBrace_add_l {p q r : ℕ} (x₁ x₂ : algebraHochschildCochains R A p)
    (y : algebraHochschildCochains R A q) (z : algebraHochschildCochains R A r) :
    hochschildTwoBrace (x₁ + x₂) y z = hochschildTwoBrace x₁ y z + hochschildTwoBrace x₂ y z := by
  simp only [hochschildTwoBrace_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : (i : ℕ) < j
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h, ← smul_add]; congr 1
    simp only [← hochschildBraceAtLinear_apply, map_add, LinearMap.add_apply]
  · simp [h]

private theorem twoBrace_sub_l {p q r : ℕ} (x₁ x₂ : algebraHochschildCochains R A p)
    (y : algebraHochschildCochains R A q) (z : algebraHochschildCochains R A r) :
    hochschildTwoBrace (x₁ - x₂) y z = hochschildTwoBrace x₁ y z - hochschildTwoBrace x₂ y z := by
  simp only [hochschildTwoBrace_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : (i : ℕ) < j
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h, ← smul_sub]; congr 1
    simp only [← hochschildBraceAtLinear_apply, map_sub, LinearMap.sub_apply]
  · simp [h]

private theorem twoBrace_sub_m {p q r : ℕ} (x : algebraHochschildCochains R A p)
    (y₁ y₂ : algebraHochschildCochains R A q) (z : algebraHochschildCochains R A r) :
    hochschildTwoBrace x (y₁ - y₂) z = hochschildTwoBrace x y₁ z - hochschildTwoBrace x y₂ z := by
  simp only [hochschildTwoBrace_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : (i : ℕ) < j
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h, ← smul_sub]; congr 1
    simp only [← hochschildBraceAtLinear_apply, map_sub, LinearMap.sub_apply]
  · simp [h]

private theorem twoBrace_sub_r {p q r : ℕ} (x : algebraHochschildCochains R A p)
    (y : algebraHochschildCochains R A q) (z₁ z₂ : algebraHochschildCochains R A r) :
    hochschildTwoBrace x y (z₁ - z₂) = hochschildTwoBrace x y z₁ - hochschildTwoBrace x y z₂ := by
  simp only [hochschildTwoBrace_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : (i : ℕ) < j
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h, ← smul_sub]; congr 1
    simp only [← hochschildBraceAtLinear_apply, map_sub]
  · simp [h]

private theorem twoBrace_usmul_l {p q r : ℕ} (c : ℤˣ) (x : algebraHochschildCochains R A p)
    (y : algebraHochschildCochains R A q) (z : algebraHochschildCochains R A r) :
    hochschildTwoBrace (c • x) y z = c • hochschildTwoBrace x y z := by
  simp only [hochschildTwoBrace_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs; · rw [braceAt_usmul_l, braceAt_usmul_l, smul_comm]
  · simp

private theorem twoBrace_usmul_m {p q r : ℕ} (c : ℤˣ) (x : algebraHochschildCochains R A p)
    (y : algebraHochschildCochains R A q) (z : algebraHochschildCochains R A r) :
    hochschildTwoBrace x (c • y) z = c • hochschildTwoBrace x y z := by
  simp only [hochschildTwoBrace_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs; · rw [braceAt_usmul_r, braceAt_usmul_l, smul_comm]
  · simp

private theorem twoBrace_usmul_r {p q r : ℕ} (c : ℤˣ) (x : algebraHochschildCochains R A p)
    (y : algebraHochschildCochains R A q) (z : algebraHochschildCochains R A r) :
    hochschildTwoBrace x y (c • z) = c • hochschildTwoBrace x y z := by
  simp only [hochschildTwoBrace_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs; · rw [braceAt_usmul_r, smul_comm]
  · simp

private theorem twoBrace_sum_l {ι : Type*} {p q r : ℕ} (S : Finset ι)
    (F : ι → algebraHochschildCochains R A p) (y : algebraHochschildCochains R A q)
    (z : algebraHochschildCochains R A r) :
    hochschildTwoBrace (∑ a ∈ S, F a) y z = ∑ a ∈ S, hochschildTwoBrace (F a) y z := by
  classical induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_hochschildTwoBrace]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, twoBrace_add_l, ih]

omit [CommRing R] [Ring A] [Algebra R A] in
private theorem sum_fin_succ_pairs_split {M : Type*} [AddCommMonoid M] {p : ℕ} (s : Fin p)
    (F : Fin (p + 1) → Fin (p + 1) → M)
    (h0 : ∀ i' j' : Fin (p + 1), ¬ (i' : ℕ) < j' → F i' j' = 0) :
    (∑ i' : Fin (p + 1), ∑ j' : Fin (p + 1), F i' j') =
      F s.castSucc s.succ +
      (∑ j : Fin p, if (s : ℕ) < j then F s.castSucc j.succ + F s.succ j.succ else 0) +
      (∑ i : Fin p, if (i : ℕ) < s then F i.castSucc s.castSucc + F i.castSucc s.succ else 0) +
      ∑ i : Fin p, ∑ j : Fin p,
        if (i : ℕ) < j ∧ s ≠ i ∧ s ≠ j then
          F (s.castSucc.succAbove i) (s.castSucc.succAbove j) else 0 := by
  rw [Fin.sum_univ_succAbove _ s.castSucc]
  simp only [Fin.sum_univ_succAbove _ s.castSucc, h0 s.castSucc s.castSucc (Nat.lt_irrefl _),
    zero_add, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin p, F s.castSucc (s.castSucc.succAbove j)) =
      F s.castSucc s.succ + ∑ j : Fin p, if (s : ℕ) < j then F s.castSucc j.succ else 0 := by
    have hpt : F s.castSucc s.succ = ∑ j : Fin p, if j = s then F s.castSucc s.succ else 0 := by
      simp
    rw [hpt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy (j : ℕ) s with hlt | heq | hgt
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 hlt),
        ite_eq_right (by intro h; exact (ne_of_lt hlt) (congrArg Fin.val h)),
        ite_eq_right (by omega), zero_add, h0 _ _ (by simp; omega)]
    · have hj : j = s := Fin.ext heq
      subst hj
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl, ite_eq_left rfl, ite_eq_right (by omega),
        add_zero]
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hgt.le),
        ite_eq_right (by intro h; exact (ne_of_gt hgt) (congrArg Fin.val h)),
        ite_eq_left hgt, zero_add]
  have h2 : (∑ i : Fin p, F (s.castSucc.succAbove i) s.castSucc) =
      ∑ i : Fin p, if (i : ℕ) < s then F i.castSucc s.castSucc else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hlt : (i : ℕ) < s
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 hlt), ite_eq_left hlt]
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 (by omega)),
        ite_eq_right hlt, h0 _ _ (by simp; omega)]
  have h3 : (∑ i : Fin p, ∑ j : Fin p, F (s.castSucc.succAbove i) (s.castSucc.succAbove j)) =
      (∑ j : Fin p, if (s : ℕ) < j then F s.succ j.succ else 0) +
      (∑ i : Fin p, if (i : ℕ) < s then F i.castSucc s.succ else 0) +
      ∑ i : Fin p, ∑ j : Fin p,
        if (i : ℕ) < j ∧ s ≠ i ∧ s ≠ j then
          F (s.castSucc.succAbove i) (s.castSucc.succAbove j) else 0 := by
    have ha : (∑ j : Fin p, if (s : ℕ) < j then F s.succ j.succ else 0) =
        ∑ i : Fin p, ∑ j : Fin p, if i = s ∧ (s : ℕ) < j then F s.succ j.succ else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : (s : ℕ) < j <;> simp [h]
    have hb : (∑ i : Fin p, if (i : ℕ) < s then F i.castSucc s.succ else 0) =
        ∑ i : Fin p, ∑ j : Fin p, if j = s ∧ (i : ℕ) < s then F i.castSucc s.succ else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by by_cases h : (i : ℕ) < s <;> simp [h]
    rw [ha, hb, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : (i : ℕ) < j
    · by_cases hi : i = s
      · subst hi
        rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
          Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hij.le),
          ite_eq_left ⟨rfl, hij⟩, ite_eq_right (by rintro ⟨rfl, _⟩; exact Nat.lt_irrefl _ hij),
          ite_eq_right (by rintro ⟨_, h, _⟩; exact h rfl), add_zero, add_zero]
      · by_cases hj : j = s
        · subst hj
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 hij),
            Fin.succAbove_of_le_castSucc _ _ le_rfl,
            ite_eq_right (by rintro ⟨h, _⟩; exact hi h), ite_eq_left ⟨rfl, hij⟩,
            ite_eq_right (by rintro ⟨_, _, h⟩; exact h rfl), zero_add, add_zero]
        · rw [ite_eq_right (by rintro ⟨h, _⟩; exact hi h),
            ite_eq_right (by rintro ⟨h, _⟩; exact hj h),
            ite_eq_left ⟨hij, Ne.symm hi, Ne.symm hj⟩, zero_add, zero_add]
    · have hne : ¬ ((s.castSucc.succAbove i : ℕ) < (s.castSucc.succAbove j : ℕ)) := fun h ↦
        hij ((Fin.succAbove_lt_succAbove_iff (p := s.castSucc)).1 h)
      rw [h0 _ _ hne, ite_eq_right (by rintro ⟨rfl, h⟩; exact hij h),
        ite_eq_right (by rintro ⟨rfl, h⟩; exact hij h),
        ite_eq_right (by rintro ⟨h, _⟩; exact hij h), add_zero, add_zero]
  rw [h1, h2, h3]
  have hcomb1 : (∑ j : Fin p, if (s : ℕ) < j then F s.castSucc j.succ else 0) +
      (∑ j : Fin p, if (s : ℕ) < j then F s.succ j.succ else 0) =
      ∑ j : Fin p, if (s : ℕ) < j then F s.castSucc j.succ + F s.succ j.succ else 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  have hcomb2 : (∑ i : Fin p, if (i : ℕ) < s then F i.castSucc s.castSucc else 0) +
      (∑ i : Fin p, if (i : ℕ) < s then F i.castSucc s.succ else 0) =
      ∑ i : Fin p, if (i : ℕ) < s then F i.castSucc s.castSucc + F i.castSucc s.succ else 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [← hcomb1, ← hcomb2]; ac_rfl

private theorem twoBrace_mul_left {p q r : ℕ} (hp : 2 ≤ p)
    (x : algebraHochschildCochains R A p) (y : algebraHochschildCochains R A q)
    (z : algebraHochschildCochains R A r) :
    algebraHochschildCast R A (by omega : 2 + (p + q - 1 + r - 1) - 1 = p + q + r - 1)
        (hochschildCircle (hochschildMul R A) (hochschildTwoBrace x y z)) -
      algebraHochschildCast R A (by omega : 2 + p - 1 + q - 1 + r - 1 = p + q + r - 1)
        (hochschildTwoBrace (hochschildCircle (hochschildMul R A) x) y z) =
      -((((p : ℤ) - 1 + (q : ℤ)) * ((r : ℤ) - 1)).negOnePow •
          algebraHochschildCast R A (by omega : p + q - 1 + r = p + q + r - 1)
            (hochschildCup (hochschildCircle x y) z)) -
      (((p : ℤ) - 1 + (q : ℤ) * ((r : ℤ) - 1)).negOnePow •
          algebraHochschildCast R A (by omega : q + (p + r - 1) = p + q + r - 1)
            (hochschildCup y (hochschildCircle x z))) := by
  let e1 : Fin (p + 1) ≃ Fin (2 + p - 1) := finCongr (by omega)
  have hA0 : algebraHochschildCast R A (by omega : 2 + p - 1 + q - 1 + r - 1 = p + q + r - 1)
      (hochschildTwoBrace (hochschildBraceAt (0 : Fin 2) (hochschildMul R A) x) y z) =
      algebraHochschildCast R A (by omega : 2 + (p + q - 1 + r - 1) - 1 = p + q + r - 1)
        (hochschildBraceAt (0 : Fin 2) (hochschildMul R A) (hochschildTwoBrace x y z)) +
      (((p : ℤ) - 1 + (q : ℤ)) * ((r : ℤ) - 1)).negOnePow •
        algebraHochschildCast R A (by omega : p + q - 1 + r = p + q + r - 1)
          (hochschildCup (hochschildCircle x y) z) := by
    rw [hochschildTwoBrace_def, map_sum, ← Equiv.sum_comp e1, Fin.sum_univ_castSucc]
    have hlast : algebraHochschildCast R A (by omega : 2 + p - 1 + q - 1 + r - 1 = p + q + r - 1)
        (∑ j : Fin (2 + p - 1), if h : (e1 (Fin.last p) : ℕ) < j then
          ((e1 (Fin.last p) : ℤ) * ((q : ℤ) - 1) +
            ((j : ℤ) - 1 + (q : ℤ)) * ((r : ℤ) - 1)).negOnePow •
            hochschildBraceAt ⟨(j : ℕ) - 1 + q, by have := j.isLt; omega⟩
              (hochschildBraceAt (e1 (Fin.last p))
                (hochschildBraceAt (0 : Fin 2) (hochschildMul R A) x) y) z
        else 0) = 0 := by
      rw [map_sum, Finset.sum_eq_zero]
      intro j _; rw [dite_eq_right (by have := j.isLt; simp [e1]; omega), map_zero]
    rw [hlast, add_zero]
    simp only [← Equiv.sum_comp e1, Fin.sum_univ_castSucc, map_add, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · conv_rhs => rw [hochschildTwoBrace_def, ← hochschildBraceAtLinear_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : (i : ℕ) < j
      · rw [dite_eq_left (by simpa [e1] using hij), dite_eq_left hij, LinearMap.map_smul_of_tower,
          hochschildBraceAtLinear_apply, algebraHochschildCast_units_smul,
          algebraHochschildCast_units_smul]
        refine congrArg₂ (· • ·) (by simp [e1]) ?_
        rw [hochschildBraceAt_comp_of_le_lt (by simp) (by simp [e1])
            (hochschildMul R A) x y,
          braceAt_cast_left, algebraHochschildCast_trans,
          hochschildBraceAt_comp_of_le_lt (by simp) (by simp [e1]; have := j.isLt; omega)
            (hochschildMul R A) _ z,
          algebraHochschildCast_trans]
        congr 2
      · rw [dite_eq_right (by simpa [e1] using hij), dite_eq_right hij,
          map_zero, map_zero, map_zero]
    · rw [hochschildCircle_def, ← hochschildCupLinear_apply, map_sum, LinearMap.sum_apply, map_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dite_eq_left (by simp [e1]), hochschildCupLinear_apply,
        show hochschildCup (((i : ℤ) * ((q : ℤ) - 1)).negOnePow • hochschildBraceAt i x y) z =
          ((i : ℤ) * ((q : ℤ) - 1)).negOnePow • hochschildCup (hochschildBraceAt i x y) z from by
            simp only [Units.smul_def, ← hochschildCupLinear_apply, map_zsmul,
              LinearMap.smul_apply],
        algebraHochschildCast_units_smul, algebraHochschildCast_units_smul, smul_smul,
        ← Int.negOnePow_add, add_comm (((p : ℤ) - 1 + (q : ℤ)) * ((r : ℤ) - 1))]
      refine congrArg₂ (· • ·) (by simp [e1]) ?_
      rw [hochschildBraceAt_comp_of_le_lt (by simp) (by simp [e1])
          (hochschildMul R A) x y,
        braceAt_cast_left, algebraHochschildCast_trans]
      have hfin : finCongr (by omega : 2 + (p + q - 1) - 1 = 2 + p - 1 + q - 1).symm
          ⟨(e1 (Fin.last p) : ℕ) - 1 + q, by simp [e1]; omega⟩ = ⟨p + q - 1, by omega⟩ :=
        Fin.ext (by simp [e1]; omega)
      have hi0 : (⟨(e1 i.castSucc : ℕ) - ((0 : Fin 2) : ℕ), by simp [e1]⟩ : Fin p) = i :=
        Fin.ext (by simp [e1])
      rw [hfin, hi0,
        ← algebraHochschildCast_trans R A (by omega : 2 + (p + q - 1) - 1 + r - 1 = p + q - 1 + r)
          (by omega : p + q - 1 + r = p + q + r - 1),
        hochschildBraceAt_hochschildMul_zero_last]
  have hA1 : algebraHochschildCast R A (by omega : 2 + p - 1 + q - 1 + r - 1 = p + q + r - 1)
      (hochschildTwoBrace (hochschildBraceAt (1 : Fin 2) (hochschildMul R A) x) y z) =
      ((q : ℤ) + (r : ℤ) - 2).negOnePow •
        algebraHochschildCast R A (by omega : 2 + (p + q - 1 + r - 1) - 1 = p + q + r - 1)
          (hochschildBraceAt (1 : Fin 2) (hochschildMul R A) (hochschildTwoBrace x y z)) +
      ((q : ℤ) * ((r : ℤ) - 1)).negOnePow •
        algebraHochschildCast R A (by omega : q + (p + r - 1) = p + q + r - 1)
          (hochschildCup y (hochschildCircle x z)) := by
    rw [hochschildTwoBrace_def, map_sum, ← Equiv.sum_comp e1, Fin.sum_univ_succ]
    simp only [← Equiv.sum_comp e1, Fin.sum_univ_succ, map_sum, map_add]
    have hz1 : ∀ f : (e1 0 : ℕ) < (e1 0 : ℕ) →
        algebraHochschildCochains R A (2 + p - 1 + q - 1 + r - 1),
        algebraHochschildCast R A (by omega : 2 + p - 1 + q - 1 + r - 1 = p + q + r - 1)
          (if h : (e1 0 : ℕ) < (e1 0 : ℕ) then f h else 0) = 0 := fun _ ↦ by
      rw [dite_eq_right (Nat.lt_irrefl _), map_zero]
    have hz2 : ∀ (i : Fin p) (f : (e1 i.succ : ℕ) < (e1 0 : ℕ) →
        algebraHochschildCochains R A (2 + p - 1 + q - 1 + r - 1)),
        algebraHochschildCast R A (by omega : 2 + p - 1 + q - 1 + r - 1 = p + q + r - 1)
          (if h : (e1 i.succ : ℕ) < (e1 0 : ℕ) then f h else 0) = 0 := fun i _ ↦ by
      rw [dite_eq_right (by simp [e1]), map_zero]
    simp only [hz1, hz2, zero_add]
    refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · conv_rhs =>
        rw [hochschildTwoBrace_def, ← hochschildBraceAtLinear_apply, map_sum, map_sum,
          Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : (i : ℕ) < j
      · rw [dite_eq_left (by simpa [e1] using hij), dite_eq_left hij, LinearMap.map_smul_of_tower,
          hochschildBraceAtLinear_apply, algebraHochschildCast_units_smul,
          algebraHochschildCast_units_smul, smul_smul, ← Int.negOnePow_add]
        refine congrArg₂ (· • ·) ?_ ?_
        · simp only [e1, finCongr_apply, Fin.val_cast, Fin.val_succ, Nat.cast_add, Nat.cast_one]
          exact negOnePow_eq_of_even 0 (by ring)
        rw [hochschildBraceAt_comp_of_le_lt (by simp [e1]) (by simp [e1]; have := i.isLt; omega)
            (hochschildMul R A) x y,
          braceAt_cast_left, algebraHochschildCast_trans,
          hochschildBraceAt_comp_of_le_lt (by simp [e1]; omega)
            (by simp [e1]; have := j.isLt; omega) (hochschildMul R A) _ z,
          algebraHochschildCast_trans]
        exact congrArg (algebraHochschildCast R A _)
          (congrArg (hochschildBraceAt (1 : Fin 2) (hochschildMul R A))
            (congrArg₂ (fun a b ↦ hochschildBraceAt a b z) (Fin.ext (by simp [e1]; omega))
              (congrArg (fun a ↦ hochschildBraceAt a x y) (Fin.ext (by simp [e1])))))
      · rw [dite_eq_right (by simpa [e1] using hij), dite_eq_right hij,
          map_zero, map_zero, map_zero, smul_zero]
    · rw [hochschildCircle_def, ← hochschildCupLinear_apply, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dite_eq_left (by simp [e1]), hochschildCupLinear_apply,
        show hochschildCup y (((j : ℤ) * ((r : ℤ) - 1)).negOnePow • hochschildBraceAt j x z) =
          ((j : ℤ) * ((r : ℤ) - 1)).negOnePow • hochschildCup y (hochschildBraceAt j x z) from by
            simp only [Units.smul_def, ← hochschildCupLinear_apply, map_zsmul],
        algebraHochschildCast_units_smul, algebraHochschildCast_units_smul, smul_smul,
        ← Int.negOnePow_add]
      refine congrArg₂ (· • ·) ?_ ?_
      · simp only [e1, finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_succ, Nat.cast_zero,
          zero_mul, zero_add, Nat.cast_add, Nat.cast_one]
        exact negOnePow_eq_of_even 0 (by ring)
      rw [← braceAt_mul_one_cup j x y z, algebraHochschildCast_trans]
      congr 2
  simp only [hochschildCircle_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, zero_mul, one_mul, Int.negOnePow_zero, one_smul, twoBrace_add_l,
    twoBrace_usmul_l, map_add, algebraHochschildCast_units_smul, hA0, hA1, smul_add, smul_smul,
    ← Int.negOnePow_add]
  have hdeg : (((p + q - 1 + r - 1 : ℕ) : ℤ) - 1).negOnePow =
      (((p : ℤ) - 1) + ((q : ℤ) + (r : ℤ) - 2)).negOnePow := by
    have : ((p + q - 1 + r - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) + (r : ℤ) - 2 := by omega
    exact negOnePow_eq_of_even 0 (by rw [this]; ring)
  rw [hdeg]; abel

private def twoBraceTL {p q r : ℕ} (hp : 2 ≤ p) (x : algebraHochschildCochains R A p)
    (y : algebraHochschildCochains R A q) (z : algebraHochschildCochains R A r)
    (i j : Fin p) (k : Fin (p + q - 1 + r - 1)) :
    algebraHochschildCochains R A (p + q + r - 1) :=
  ((i : ℤ) * ((q : ℤ) - 1) + ((j : ℤ) - 1 + (q : ℤ)) * ((r : ℤ) - 1) + (k : ℤ)).negOnePow •
    algebraHochschildCast R A (by omega : p + q - 1 + r - 1 + 2 - 1 = p + q + r - 1)
      (hochschildBraceAt k (hochschildBraceAt ⟨(j : ℕ) - 1 + q, by have := j.isLt; omega⟩
        (hochschildBraceAt i x y) z) (hochschildMul R A))

private def twoBraceDiag {p q r : ℕ} (hp : 2 ≤ p) (x : algebraHochschildCochains R A p)
    (y : algebraHochschildCochains R A q) (z : algebraHochschildCochains R A r)
    (i j s : Fin p) : algebraHochschildCochains R A (p + q + r - 1) :=
  if h : (i : ℕ) < j ∧ s ≠ i ∧ s ≠ j then
    twoBraceTL hp x y z i j ⟨if (s : ℕ) < i then s else if (s : ℕ) < j then (s : ℕ) - 1 + q else
      (s : ℕ) - 2 + q + r, by
      have := i.isLt; have := j.isLt; have := s.isLt
      have h1 : (s : ℕ) ≠ i := Fin.val_ne_of_ne h.2.1
      have h2 : (s : ℕ) ≠ j := Fin.val_ne_of_ne h.2.2; split_ifs <;> omega⟩
  else 0

private theorem twoBrace_mul_right_L {p q r : ℕ} (hp : 2 ≤ p)
    (x : algebraHochschildCochains R A p) (y : algebraHochschildCochains R A q)
    (z : algebraHochschildCochains R A r) :
    algebraHochschildCast R A (by omega : p + q - 1 + r - 1 + 2 - 1 = p + q + r - 1)
        (hochschildCircle (hochschildTwoBrace x y z) (hochschildMul R A)) =
      ((r : ℤ) + 1).negOnePow •
        algebraHochschildCast R A (by omega : p + (q + 2 - 1) - 1 + r - 1 = p + q + r - 1)
          (hochschildTwoBrace x (hochschildCircle y (hochschildMul R A)) z) +
      algebraHochschildCast R A (by omega : p + q - 1 + (r + 2 - 1) - 1 = p + q + r - 1)
        (hochschildTwoBrace x y (hochschildCircle z (hochschildMul R A))) +
      ∑ i : Fin p, ∑ j : Fin p, ∑ s : Fin p, twoBraceDiag hp x y z i j s := by
  let μ := hochschildMul R A
  have hLexp : algebraHochschildCast R A (by omega : p + q - 1 + r - 1 + 2 - 1 = p + q + r - 1)
      (hochschildCircle (hochschildTwoBrace x y z) μ) =
      ∑ i : Fin p, ∑ j : Fin p, if _ : (i : ℕ) < j then ∑ k, twoBraceTL hp x y z i j k else 0 := by
    conv_lhs => rw [← hochschildCircleLinear_apply, hochschildTwoBrace_def, map_sum,
      LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, LinearMap.sum_apply, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · rw [hochschildCircleLinear_apply, hochschildCircle_units_smul_left, hochschildCircle_def,
        algebraHochschildCast_units_smul, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [algebraHochschildCast_units_smul, smul_smul, ← Int.negOnePow_add]
      exact congrArg (· • _) (negOnePow_eq_of_even 0 (by ring))
    · rw [hochschildCircleLinear_apply, zero_hochschildCircle, map_zero]
  rw [hLexp, hochschildTwoBrace_def, hochschildTwoBrace_def, map_sum, Finset.smul_sum, map_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Finset.smul_sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : (i : ℕ) < j
  · rw [dite_eq_left hij, dite_eq_left hij, dite_eq_left hij]
    have hsp : (∑ k : Fin (p + q - 1 + r - 1), twoBraceTL hp x y z i j k) =
        (∑ k : Fin (p + q - 1 + r - 1),
          if _ : (i : ℕ) ≤ k ∧ (k : ℕ) < i + q then twoBraceTL hp x y z i j k else 0) +
        (∑ k : Fin (p + q - 1 + r - 1),
          if _ : (j : ℕ) - 1 + q ≤ k ∧ (k : ℕ) < (j : ℕ) - 1 + q + r then
            twoBraceTL hp x y z i j k else 0) +
        (∑ k : Fin (p + q - 1 + r - 1),
          if _ : (k : ℕ) < i ∨ ((i : ℕ) + q ≤ k ∧ (k : ℕ) < (j : ℕ) - 1 + q) ∨
            (j : ℕ) - 1 + q + r ≤ k then twoBraceTL hp x y z i j k else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases c1 : (i : ℕ) ≤ k ∧ (k : ℕ) < i + q
      · rw [dite_eq_left c1, dite_eq_right (by omega), dite_eq_right (by omega), add_zero, add_zero]
      · by_cases c2 : (j : ℕ) - 1 + q ≤ k ∧ (k : ℕ) < (j : ℕ) - 1 + q + r
        · rw [dite_eq_right c1, dite_eq_left c2, dite_eq_right (by omega), zero_add, add_zero]
        · rw [dite_eq_right c1, dite_eq_right c2, dite_eq_left (by omega), zero_add, zero_add]
    rw [hsp]; refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · by_cases hq : q = 0
      · subst hq; simp only [hochschildCircle_zero_left]
        have h0 : hochschildBraceAt i x (0 : algebraHochschildCochains R A 1) = 0 :=
          (hochschildBraceAtLinear_apply i x 0).symm.trans
            (map_zero (hochschildBraceAtLinear R A i 1 x))
        rw [h0, show hochschildBraceAt _ (0 : algebraHochschildCochains R A _) z = 0 from by
          ext a; simp [hochschildBraceAt_apply], smul_zero, map_zero, smul_zero]
        exact Finset.sum_eq_zero fun k _ ↦ dite_eq_right (by omega)
      · rw [algebraHochschildCast_units_smul, smul_smul, ← Int.negOnePow_add,
          ← hochschildBraceAtLinear_apply i x (hochschildCircle y μ), hochschildCircle_def, map_sum,
          ← hochschildBraceAtLinear_apply, map_sum, LinearMap.sum_apply, map_sum, Finset.smul_sum]
        rw [show (∑ m : Fin q, _) = ∑ m : Fin q, if _ : True then
            (((r : ℤ) + 1) + ((i : ℤ) * (((q + 2 - 1 : ℕ) : ℤ) - 1) +
              ((j : ℤ) - 1 + ((q + 2 - 1 : ℕ) : ℤ)) * ((r : ℤ) - 1))).negOnePow •
              algebraHochschildCast R A (by omega : p + (q + 2 - 1) - 1 + r - 1 = p + q + r - 1)
                (hochschildBraceAtLinear R A ⟨(j : ℕ) - 1 + (q + 2 - 1), by have := j.isLt; omega⟩ r
                  (hochschildBraceAtLinear R A i (q + 2 - 1) x
                    (((m : ℤ) * ((2 : ℕ) - 1 : ℤ)).negOnePow • hochschildBraceAt m y μ)) z) else 0
          from Finset.sum_congr rfl fun m _ ↦ (dite_eq_left trivial).symm]
        refine sum_dite_fin_bij (fun k _ ↦ twoBraceTL hp x y z i j k) _
          (fun k hk ↦ ⟨(k : ℕ) - i, by omega⟩)
          (fun m _ ↦ ⟨i + m, by have := j.isLt; have := m.isLt; omega⟩) (fun _ _ ↦ trivial)
          (fun m _ ↦ ⟨by dsimp; omega, by dsimp; have := m.isLt; omega⟩)
          (fun _ _ ↦ Fin.ext (by dsimp; omega)) (fun _ _ ↦ Fin.ext (by dsimp; omega)) fun k hk ↦ ?_
        dsimp only [twoBraceTL]
        simp only [LinearMap.map_smul_of_tower, LinearMap.smul_apply, hochschildBraceAtLinear_apply,
          algebraHochschildCast_units_smul, smul_smul, ← Int.negOnePow_add]
        rw [hochschildBraceAt_comp_of_lt (by dsimp; omega) _ z μ, algebraHochschildCast_trans,
          hochschildBraceAt_comp_of_le_lt (by dsimp; omega) (by dsimp; omega) x y μ,
          braceAt_cast_left, algebraHochschildCast_trans]
        refine congrArg₂ (· • ·) (by
          have h2 : (((k : ℕ) - i : ℕ) : ℤ) = (k : ℤ) - (i : ℤ) := by omega
          exact negOnePow_eq_of_even (-(r : ℤ)) (by dsimp; rw [h2]; ring)) ?_
        congr 2; exact Fin.ext (by simp; omega)
    · by_cases hr0 : r = 0
      · subst hr0; simp only [hochschildCircle_zero_left]
        have h0 : hochschildBraceAt ⟨(j : ℕ) - 1 + q, by have := j.isLt; omega⟩
            (hochschildBraceAt i x y) (0 : algebraHochschildCochains R A 1) = 0 :=
          (hochschildBraceAtLinear_apply _ _ 0).symm.trans
            (map_zero (hochschildBraceAtLinear R A _ 1 _))
        rw [h0, smul_zero, map_zero]
        exact Finset.sum_eq_zero fun k _ ↦ dite_eq_right (by omega)
      · rw [algebraHochschildCast_units_smul,
          ← hochschildBraceAtLinear_apply _ (hochschildBraceAt i x y) (hochschildCircle z μ),
          hochschildCircle_def, map_sum, map_sum, Finset.smul_sum]
        rw [show (∑ m : Fin r, _) = ∑ m : Fin r, if _ : True then
            ((i : ℤ) * ((q : ℤ) - 1) +
              ((j : ℤ) - 1 + (q : ℤ)) * (((r + 2 - 1 : ℕ) : ℤ) - 1)).negOnePow •
              algebraHochschildCast R A (by omega : p + q - 1 + (r + 2 - 1) - 1 = p + q + r - 1)
                (hochschildBraceAtLinear R A ⟨(j : ℕ) - 1 + q, by have := j.isLt; omega⟩
                  (r + 2 - 1) (hochschildBraceAt i x y)
                  (((m : ℤ) * ((2 : ℕ) - 1 : ℤ)).negOnePow • hochschildBraceAt m z μ)) else 0
          from Finset.sum_congr rfl fun m _ ↦ (dite_eq_left trivial).symm]
        refine sum_dite_fin_bij (fun k _ ↦ twoBraceTL hp x y z i j k) _
          (fun k hk ↦ ⟨(k : ℕ) - ((j : ℕ) - 1 + q), by omega⟩)
          (fun m _ ↦ ⟨(j : ℕ) - 1 + q + m, by have := j.isLt; have := m.isLt; omega⟩)
          (fun _ _ ↦ trivial)
          (fun m _ ↦ ⟨by dsimp; omega, by dsimp; have := m.isLt; omega⟩)
          (fun _ _ ↦ Fin.ext (by dsimp; omega)) (fun _ _ ↦ Fin.ext (by dsimp; omega)) fun k hk ↦ ?_
        dsimp only [twoBraceTL]
        simp only [LinearMap.map_smul_of_tower, hochschildBraceAtLinear_apply,
          algebraHochschildCast_units_smul, smul_smul, ← Int.negOnePow_add]
        rw [hochschildBraceAt_comp_of_le_lt (by dsimp; omega) (by dsimp; omega) _ z μ,
          algebraHochschildCast_trans]
        refine congrArg₂ (· • ·) (by
          have h2 : (((k : ℕ) - ((j : ℕ) - 1 + q) : ℕ) : ℤ) =
            (k : ℤ) - ((j : ℤ) - 1 + (q : ℤ)) := by omega
          exact negOnePow_eq_of_even 0 (by dsimp; rw [h2]; ring)) rfl
    · refine sum_dite_fin_bij (fun k _ ↦ twoBraceTL hp x y z i j k) _
        (fun k hk ↦ ⟨if (k : ℕ) < i then k else if (k : ℕ) < (j : ℕ) - 1 + q then
          (k : ℕ) + 1 - q else (k : ℕ) + 2 - q - r, by have := k.isLt; split_ifs <;> omega⟩)
        (fun s hs ↦ ⟨if (s : ℕ) < i then s else if (s : ℕ) < j then (s : ℕ) - 1 + q else
          (s : ℕ) - 2 + q + r, by
          have := i.isLt; have := j.isLt; have := s.isLt
          have h1 : (s : ℕ) ≠ i := Fin.val_ne_of_ne hs.2.1
          have h2 : (s : ℕ) ≠ j := Fin.val_ne_of_ne hs.2.2; split_ifs <;> omega⟩)
        (fun k hk ↦ ⟨hij,
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega,
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega⟩)
        (fun s hs ↦ by
          have h1 : (s : ℕ) ≠ i := Fin.val_ne_of_ne hs.2.1
          have h2 : (s : ℕ) ≠ j := Fin.val_ne_of_ne hs.2.2; dsimp; split_ifs <;> omega)
        (fun k hk ↦ Fin.ext (by dsimp; split_ifs <;> omega))
        (fun s hs ↦ Fin.ext (by
          have h1 : (s : ℕ) ≠ i := Fin.val_ne_of_ne hs.2.1
          have h2 : (s : ℕ) ≠ j := Fin.val_ne_of_ne hs.2.2; dsimp; split_ifs <;> omega))
        fun k hk ↦ by congr 1; exact Fin.ext (by dsimp; split_ifs <;> omega)
  · rw [dite_eq_right hij, dite_eq_right hij, dite_eq_right hij, map_zero, smul_zero, map_zero,
      add_zero, zero_add]
    exact (Finset.sum_eq_zero fun s _ ↦ dite_eq_right (fun h ↦ hij h.1)).symm

private theorem twoBrace_mul_right_R {p q r : ℕ} (hp : 2 ≤ p)
    (x : algebraHochschildCochains R A p) (y : algebraHochschildCochains R A q)
    (z : algebraHochschildCochains R A r) :
    ((q : ℤ) + (r : ℤ)).negOnePow •
        algebraHochschildCast R A (by omega : p + 2 - 1 + q - 1 + r - 1 = p + q + r - 1)
          (hochschildTwoBrace (hochschildCircle x (hochschildMul R A)) y z) =
      (((q : ℤ) + 1) * (r : ℤ)).negOnePow •
        algebraHochschildCast R A (by omega : p + (q + r) - 1 = p + q + r - 1)
          (hochschildCircle x (hochschildCup y z)) +
      ((q : ℤ) + (r : ℤ)).negOnePow •
        algebraHochschildCast R A (by omega : p + (2 + q - 1) - 1 + r - 1 = p + q + r - 1)
          (hochschildTwoBrace x (hochschildCircle (hochschildMul R A) y) z) +
      ((r : ℤ) - 1).negOnePow •
        algebraHochschildCast R A (by omega : p + q - 1 + (2 + r - 1) - 1 = p + q + r - 1)
          (hochschildTwoBrace x y (hochschildCircle (hochschildMul R A) z)) +
      ∑ i : Fin p, ∑ j : Fin p, ∑ s : Fin p, twoBraceDiag hp x y z i j s := by
  let μ := hochschildMul R A
  let e2 : Fin (p + 1) ≃ Fin (p + 2 - 1) := finCongr (by omega)
  let TR (s : Fin p) (i' j' : Fin (p + 1)) : algebraHochschildCochains R A (p + q + r - 1) :=
    if _ : (i' : ℕ) < j' then
      ((q : ℤ) + (r : ℤ) + (s : ℤ) + (i' : ℤ) * ((q : ℤ) - 1) +
        ((j' : ℤ) - 1 + (q : ℤ)) * ((r : ℤ) - 1)).negOnePow •
        algebraHochschildCast R A (by omega : p + 2 - 1 + q - 1 + r - 1 = p + q + r - 1)
          (hochschildBraceAt ⟨(j' : ℕ) - 1 + q, by have := j'.isLt; omega⟩
            (hochschildBraceAt (e2 i') (hochschildBraceAt s x μ) y) z)
    else 0
  have hRexp : ((q : ℤ) + (r : ℤ)).negOnePow •
      algebraHochschildCast R A (by omega : p + 2 - 1 + q - 1 + r - 1 = p + q + r - 1)
        (hochschildTwoBrace (hochschildCircle x μ) y z) =
      ∑ s : Fin p, ∑ i' : Fin (p + 1), ∑ j' : Fin (p + 1), TR s i' j' := by
    rw [hochschildCircle_def, twoBrace_sum_l, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [twoBrace_usmul_l, algebraHochschildCast_units_smul, smul_smul, hochschildTwoBrace_def,
      map_sum, Finset.smul_sum, ← Equiv.sum_comp e2]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [map_sum, Finset.smul_sum, ← Equiv.sum_comp e2]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    dsimp only [TR]; by_cases h : (i' : ℕ) < j'
    · rw [dite_eq_left (by simpa [e2] using h), dite_eq_left h, algebraHochschildCast_units_smul,
        smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
      refine congrArg₂ (· • ·) ?_ rfl
      simp only [e2, finCongr_apply, Fin.val_cast]; exact negOnePow_eq_of_even 0 (by ring)
    · rw [dite_eq_right (fun h' ↦ h (by simpa [e2] using h')), dite_eq_right h, map_zero, smul_zero]
  rw [hRexp, Finset.sum_congr rfl fun s _ ↦ sum_fin_succ_pairs_split s (TR s) (fun _ _ h ↦
      dite_eq_right h), Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · rw [hochschildCircle_def, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [TR]
    rw [dite_eq_left (by simp), algebraHochschildCast_units_smul, smul_smul, ← Int.negOnePow_add]
    refine congrArg₂ (· • ·) ?_ ?_
    · simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      exact negOnePow_eq_of_even 0 (by ring)
    rw [hochschildBraceAt_comp_of_le_lt (by simp [e2]) (by simp [e2]) x μ y, braceAt_cast_left,
      algebraHochschildCast_trans,
      hochschildBraceAt_comp_of_le_lt (by simp) (by simp) x _ z, algebraHochschildCast_trans]
    have h0 : (⟨(e2 s.castSucc : ℕ) - s, by simp [e2]⟩ : Fin 2) = 0 := Fin.ext (by simp [e2])
    have hq : (⟨(finCongr (by omega : p + (2 + q - 1) - 1 = p + 2 - 1 + q - 1).symm
        ⟨(s.succ : ℕ) - 1 + q, by have := s.isLt; omega⟩ : ℕ) - s, by simp⟩ :
        Fin (2 + q - 1)) = ⟨q, by omega⟩ := Fin.ext (by simp)
    rw [h0, hq, ← hochschildBraceAt_hochschildMul_zero_last y z, braceAt_cast_right,
      algebraHochschildCast_trans]
  · rw [hochschildTwoBrace_def, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hsj : (s : ℕ) < j
    · rw [ite_eq_left hsj, dite_eq_left hsj, algebraHochschildCast_units_smul, smul_smul,
        hochschildCircle_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, zero_mul, one_mul, Int.negOnePow_zero, one_smul,
        ← hochschildBraceAtLinear_apply s x (hochschildBraceAt _ _ _ + _),
        map_add, ← hochschildBraceAtLinear_apply, map_add, LinearMap.add_apply, map_add, smul_add]
      dsimp only [TR]
      rw [dite_eq_left (by simp; omega), dite_eq_left (by simp; omega)]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [hochschildBraceAtLinear_apply, hochschildBraceAtLinear_apply,
          ← Int.negOnePow_add,
          hochschildBraceAt_comp_of_le_lt (by simp [e2]) (by simp [e2]) x μ y,
          braceAt_cast_left, algebraHochschildCast_trans]
        refine congrArg₂ (· • ·) (by
          have h1 : ((2 + q - 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by omega
          rw [h1]; exact negOnePow_eq_of_even 0 (by simp; ring)) ?_
        congr 2; · exact Fin.ext (by simp; omega)
        · congr 2; exact Fin.ext (by simp [e2])
      · rw [hochschildBraceAtLinear_apply, hochschildBraceAtLinear_apply, braceAt_usmul_r,
          braceAt_usmul_l, algebraHochschildCast_units_smul, smul_smul, ← Int.negOnePow_add,
          ← Int.negOnePow_add,
          hochschildBraceAt_comp_of_le_lt (by simp [e2]) (by simp [e2]) x μ y,
          braceAt_cast_left, algebraHochschildCast_trans]
        refine congrArg₂ (· • ·) (by
          have h1 : ((2 + q - 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by omega
          rw [h1]; exact negOnePow_eq_of_even 0 (by simp; ring)) ?_
        congr 2; · exact Fin.ext (by simp; omega)
        · congr 2; exact Fin.ext (by simp [e2])
    · rw [ite_eq_right hsj, dite_eq_right hsj, map_zero, smul_zero]
  · conv_rhs =>
      rw [hochschildTwoBrace_def, map_sum, Finset.smul_sum]
      simp only [map_sum, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases his : (i : ℕ) < s
    · rw [ite_eq_left his, dite_eq_left his, algebraHochschildCast_units_smul, smul_smul,
        hochschildCircle_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, zero_mul, one_mul, Int.negOnePow_zero, one_smul,
        ← hochschildBraceAtLinear_apply _ (hochschildBraceAt i x y) (hochschildBraceAt _ _ _ + _),
        map_add, map_add, smul_add]
      dsimp only [TR]
      rw [dite_eq_left (by simpa using his), dite_eq_left (by simp; omega)]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [hochschildBraceAtLinear_apply, ← Int.negOnePow_add,
          hochschildBraceAt_comp_of_lt (by simpa [e2] using his) x μ y, braceAt_cast_left,
          algebraHochschildCast_trans,
          hochschildBraceAt_comp_of_le_lt (by simp) (by simp) _ μ z, algebraHochschildCast_trans]
        refine congrArg₂ (· • ·) (by
          have h1 : ((2 + r - 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by omega
          rw [h1]; exact negOnePow_eq_of_even 1 (by simp; ring)) ?_
        exact congrArg (algebraHochschildCast R A _)
          (congrArg₂ (hochschildBraceAt ⟨(s : ℕ) - 1 + q, by have := s.isLt; omega⟩)
            (congrArg (fun k ↦ hochschildBraceAt k x y) (Fin.ext (by simp [e2])))
            (congrArg (fun k ↦ hochschildBraceAt k μ z) (Fin.ext (by simp))))
      · rw [hochschildBraceAtLinear_apply, braceAt_usmul_r, algebraHochschildCast_units_smul,
          smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add,
          hochschildBraceAt_comp_of_lt (by simpa [e2] using his) x μ y, braceAt_cast_left,
          algebraHochschildCast_trans,
          hochschildBraceAt_comp_of_le_lt (by simp) (by simp; omega) _ μ z,
          algebraHochschildCast_trans]
        refine congrArg₂ (· • ·) (by
          have h1 : ((2 + r - 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by omega
          rw [h1]; exact negOnePow_eq_of_even 1 (by simp; ring)) ?_
        exact congrArg (algebraHochschildCast R A _)
          (congrArg₂ (hochschildBraceAt ⟨(s : ℕ) - 1 + q, by have := s.isLt; omega⟩)
            (congrArg (fun k ↦ hochschildBraceAt k x y) (Fin.ext (by simp [e2])))
            (congrArg (fun k ↦ hochschildBraceAt k μ z) (Fin.ext (by simp; omega))))
    · rw [ite_eq_right his, dite_eq_right his, map_zero, smul_zero]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : (i : ℕ) < j ∧ s ≠ i ∧ s ≠ j
    · rw [ite_eq_left h]; dsimp only [twoBraceDiag, TR, twoBraceTL]
      have hij' : (s.castSucc.succAbove i : ℕ) < (s.castSucc.succAbove j : ℕ) :=
        (Fin.succAbove_lt_succAbove_iff (p := s.castSucc)).2 h.1
      rw [dite_eq_left h, dite_eq_left hij']
      have hsi : (s : ℕ) ≠ i := Fin.val_ne_of_ne h.2.1
      have hsj : (s : ℕ) ≠ j := Fin.val_ne_of_ne h.2.2
      by_cases c1 : (s : ℕ) < i
      · have hi' := Fin.succAbove_of_le_castSucc s.castSucc i (Fin.castSucc_le_castSucc_iff.2 c1.le)
        have hj' := Fin.succAbove_of_le_castSucc s.castSucc j
          (Fin.castSucc_le_castSucc_iff.2 (by omega))
        simp only [hi', hj', c1, ↓reduceIte]
        rw [braceAt_braceAt_gt (by simp [e2]; omega) x μ y, braceAt_cast_left,
          algebraHochschildCast_trans, braceAt_braceAt_gt (by simp; omega) _ μ z,
          algebraHochschildCast_trans]
        refine congrArg₂ (· • ·) (by
          exact negOnePow_eq_of_even ((q : ℤ) + (r : ℤ) - 1) (by simp; ring)) ?_
        exact congrArg (algebraHochschildCast R A _)
          (congrArg₂ (fun a b ↦ hochschildBraceAt a b μ) (Fin.ext (by dsimp))
            (congrArg₂ (fun a b ↦ hochschildBraceAt a b z) (Fin.ext (by simp; omega))
              (congrArg (fun a ↦ hochschildBraceAt a x y) (Fin.ext (by simp [e2]; omega)))))
      · by_cases c2 : (s : ℕ) < j
        · have hi' := Fin.succAbove_of_castSucc_lt s.castSucc i
            (Fin.castSucc_lt_castSucc_iff.2 (by omega))
          have hj' := Fin.succAbove_of_le_castSucc s.castSucc j
            (Fin.castSucc_le_castSucc_iff.2 c2.le)
          simp only [hi', hj', c1, c2, ↓reduceIte]
          rw [hochschildBraceAt_comp_of_lt (by simp [e2]; omega) x μ y, braceAt_cast_left,
            algebraHochschildCast_trans, braceAt_braceAt_gt (by simp; omega) _ μ z,
            algebraHochschildCast_trans]
          refine congrArg₂ (· • ·) (by
            have hs : (((s : ℕ) - 1 + q : ℕ) : ℤ) = (s : ℤ) - 1 + (q : ℤ) := by omega
            rw [hs]; exact negOnePow_eq_of_even (r : ℤ) (by simp; ring)) ?_
          exact congrArg (algebraHochschildCast R A _)
            (congrArg₂ (fun a b ↦ hochschildBraceAt a b μ) (Fin.ext (by dsimp))
              (congrArg₂ (fun a b ↦ hochschildBraceAt a b z) (Fin.ext (by simp; omega))
                (congrArg (fun a ↦ hochschildBraceAt a x y) (Fin.ext (by simp [e2])))))
        · have hi' := Fin.succAbove_of_castSucc_lt s.castSucc i
            (Fin.castSucc_lt_castSucc_iff.2 (by omega))
          have hj' := Fin.succAbove_of_castSucc_lt s.castSucc j
            (Fin.castSucc_lt_castSucc_iff.2 (by omega))
          simp only [hi', hj', c1, c2, ↓reduceIte]
          rw [hochschildBraceAt_comp_of_lt (by simp [e2]; omega) x μ y, braceAt_cast_left,
            algebraHochschildCast_trans, hochschildBraceAt_comp_of_lt (by simp; omega) _ μ z,
            algebraHochschildCast_trans]
          refine congrArg₂ (· • ·) (by
            have hs : (((s : ℕ) - 2 + q + r : ℕ) : ℤ) = (s : ℤ) - 2 + (q : ℤ) + (r : ℤ) := by
              omega
            rw [hs]; exact negOnePow_eq_of_even 1 (by simp; ring)) ?_
          exact congrArg (algebraHochschildCast R A _)
            (congrArg₂ (fun a b ↦ hochschildBraceAt a b μ) (Fin.ext (by dsimp; omega))
              (congrArg₂ (fun a b ↦ hochschildBraceAt a b z) (Fin.ext (by simp))
                (congrArg (fun a ↦ hochschildBraceAt a x y) (Fin.ext (by simp [e2])))))
    · rw [ite_eq_right h]; dsimp only [twoBraceDiag]; rw [dite_eq_right h]

/-- **Gerstenhaber–Voronov `2`-brace coboundary homotopy identity**: for all `2 ≤ p` and
`q, r : ℕ`, the coboundary defect of `x{y, z}` equals the cup-circle distributor
`(-1)^((q+1)r) • (x ∘ (y ⌣ z) - (-1)^((p-1)r) • (x ∘ y) ⌣ z - y ⌣ (x ∘ z))`. -/
theorem algebraHochschildCoboundary_hochschildTwoBrace {p q r : ℕ} (hp : 2 ≤ p)
    (x : algebraHochschildCochains R A p) (y : algebraHochschildCochains R A q)
    (z : algebraHochschildCochains R A r) :
    algebraHochschildCast R A (by omega : p + q - 1 + r - 1 + 1 = p + q + r - 1)
        (algebraHochschildCoboundary R A (p + q - 1 + r - 1) (hochschildTwoBrace x y z)) -
      ((q : ℤ) + (r : ℤ)).negOnePow •
        algebraHochschildCast R A (by omega : p + 1 + q - 1 + r - 1 = p + q + r - 1)
          (hochschildTwoBrace (algebraHochschildCoboundary R A p x) y z) -
      ((r : ℤ) + 1).negOnePow •
        algebraHochschildCast R A (by omega : p + (q + 1) - 1 + r - 1 = p + q + r - 1)
          (hochschildTwoBrace x (algebraHochschildCoboundary R A q y) z) -
      algebraHochschildCast R A (by omega : p + q - 1 + (r + 1) - 1 = p + q + r - 1)
        (hochschildTwoBrace x y (algebraHochschildCoboundary R A r z)) =
      (((q : ℤ) + 1) * (r : ℤ)).negOnePow •
        (algebraHochschildCast R A (by omega : p + (q + r) - 1 = p + q + r - 1)
            (hochschildCircle x (hochschildCup y z)) -
          (((p : ℤ) - 1) * (r : ℤ)).negOnePow •
            algebraHochschildCast R A (by omega : p + q - 1 + r = p + q + r - 1)
              (hochschildCup (hochschildCircle x y) z) -
          algebraHochschildCast R A (by omega : q + (p + r - 1) = p + q + r - 1)
            (hochschildCup y (hochschildCircle x z))) := by
  rw [algebraHochschildCoboundary_eq_circle_mul (hochschildTwoBrace x y z),
    algebraHochschildCoboundary_eq_circle_mul x, algebraHochschildCoboundary_eq_circle_mul y,
    algebraHochschildCoboundary_eq_circle_mul z]
  simp only [twoBrace_sub_l, twoBrace_sub_m, twoBrace_sub_r, twoBrace_usmul_l, twoBrace_usmul_m,
    twoBrace_usmul_r, twoBrace_cast_l, twoBrace_cast_m, twoBrace_cast_r, map_sub,
    algebraHochschildCast_units_smul, algebraHochschildCast_trans, smul_sub, smul_smul]
  have hs1 : (((p + q - 1 + r - 1 : ℕ) : ℤ) - 1).negOnePow =
      ((q : ℤ) + (r : ℤ)).negOnePow * ((p : ℤ) - 1).negOnePow := by
    rw [← Int.negOnePow_add]
    have : ((p + q - 1 + r - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) + (r : ℤ) - 2 := by omega
    exact negOnePow_eq_of_even (-1) (by rw [this]; ring)
  have hs2 : ((r : ℤ) + 1).negOnePow * ((q : ℤ) - 1).negOnePow = ((q : ℤ) + (r : ℤ)).negOnePow := by
    rw [← Int.negOnePow_add]; exact negOnePow_eq_of_even 0 (by ring)
  have hA' := congrArg ((((p + q - 1 + r - 1 : ℕ) : ℤ) - 1).negOnePow • ·)
    (twoBrace_mul_left hp x y z)
  simp only [smul_sub, smul_neg, smul_smul, ← Int.negOnePow_add] at hA'
  have hAc1 : (((p + q - 1 + r - 1 : ℕ) : ℤ) - 1 +
      ((p : ℤ) - 1 + (q : ℤ)) * ((r : ℤ) - 1)).negOnePow =
      (((q : ℤ) + 1) * (r : ℤ)).negOnePow * (((p : ℤ) - 1) * (r : ℤ)).negOnePow := by
    rw [← Int.negOnePow_add]
    have : ((p + q - 1 + r - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) + (r : ℤ) - 2 := by omega
    exact negOnePow_eq_of_even (-1) (by rw [this]; ring)
  have hAc2 : (((p + q - 1 + r - 1 : ℕ) : ℤ) - 1 +
      ((p : ℤ) - 1 + (q : ℤ) * ((r : ℤ) - 1))).negOnePow =
      (((q : ℤ) + 1) * (r : ℤ)).negOnePow := by
    have : ((p + q - 1 + r - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) + (r : ℤ) - 2 := by omega
    exact negOnePow_eq_of_even ((p : ℤ) - 2) (by rw [this]; ring)
  rw [hAc1, hAc2] at hA'
  have hB' := congrArg₂ (· - ·) (twoBrace_mul_right_R hp x y z) (twoBrace_mul_right_L hp x y z)
  rw [hs1, ← smul_sub] at hA'
  rw [hs1, hs2]
  calc _ = (((q : ℤ) + (r : ℤ)).negOnePow * ((p : ℤ) - 1).negOnePow) •
            (algebraHochschildCast R A (by omega : 2 + (p + q - 1 + r - 1) - 1 = p + q + r - 1)
              (hochschildCircle (hochschildMul R A) (hochschildTwoBrace x y z)) -
            algebraHochschildCast R A (by omega : 2 + p - 1 + q - 1 + r - 1 = p + q + r - 1)
              (hochschildTwoBrace (hochschildCircle (hochschildMul R A) x) y z)) +
          (((q : ℤ) + (r : ℤ)).negOnePow •
            algebraHochschildCast R A (by omega : p + 2 - 1 + q - 1 + r - 1 = p + q + r - 1)
              (hochschildTwoBrace (hochschildCircle x (hochschildMul R A)) y z) -
          algebraHochschildCast R A (by omega : p + q - 1 + r - 1 + 2 - 1 = p + q + r - 1)
            (hochschildCircle (hochschildTwoBrace x y z) (hochschildMul R A))) -
          ((q : ℤ) + (r : ℤ)).negOnePow •
            algebraHochschildCast R A (by omega : p + (2 + q - 1) - 1 + r - 1 = p + q + r - 1)
              (hochschildTwoBrace x (hochschildCircle (hochschildMul R A) y) z) +
          ((r : ℤ) + 1).negOnePow •
            algebraHochschildCast R A (by omega : p + (q + 2 - 1) - 1 + r - 1 = p + q + r - 1)
              (hochschildTwoBrace x (hochschildCircle y (hochschildMul R A)) z) -
          ((r : ℤ) - 1).negOnePow •
            algebraHochschildCast R A (by omega : p + q - 1 + (2 + r - 1) - 1 = p + q + r - 1)
              (hochschildTwoBrace x y (hochschildCircle (hochschildMul R A) z)) +
          algebraHochschildCast R A (by omega : p + q - 1 + (r + 2 - 1) - 1 = p + q + r - 1)
            (hochschildTwoBrace x y (hochschildCircle z (hochschildMul R A))) := by
              rw [smul_sub]; abel
    _ = _ := by rw [hA', hB']; abel

variable (R A) in
/-- Associativity of `A` says the multiplication `2`-cochain `μ` is a Hochschild `2`-cocycle. -/
theorem algebraHochschildCoboundary_hochschildMul :
    algebraHochschildCoboundary R A 2 (hochschildMul R A) = 0 := by
  ext a
  simp [algebraHochschildCoboundary_apply_explicit, hochschildMul_apply, Fin.sum_univ_two,
    Fin.tail, Fin.init, Fin.contractNth, mul_assoc]

/-- **Differential graded Leibniz rule for the Hochschild cup product**:
`δ(f ⌣ g) = (δ f) ⌣ g + (-1)^p • (f ⌣ (δ g))` for all `p, q : ℕ`. -/
theorem algebraHochschildCoboundary_hochschildCup {p q : ℕ} (f : algebraHochschildCochains R A p)
    (g : algebraHochschildCochains R A q) :
    algebraHochschildCoboundary R A (p + q) (hochschildCup f g) =
      algebraHochschildCast R A (by omega : p + 1 + q = p + q + 1)
          (hochschildCup (algebraHochschildCoboundary R A p f) g) +
        (p : ℤ).negOnePow •
          algebraHochschildCast R A (by omega : p + (q + 1) = p + q + 1)
            (hochschildCup f (algebraHochschildCoboundary R A q g)) := by
  have h2b := congrArg (algebraHochschildCast R A (by omega : 2 + p + q - 1 = p + q + 1))
    (algebraHochschildCoboundary_hochschildTwoBrace (by decide : 2 ≤ 2) (hochschildMul R A) f g)
  have hrhs : algebraHochschildCast R A (by omega : 2 + (p + q) - 1 = p + q + 1)
        (hochschildCircle (hochschildMul R A) (hochschildCup f g)) -
      (((2 : ℕ) - 1 : ℤ) * (q : ℤ)).negOnePow •
        algebraHochschildCast R A (by omega : 2 + p - 1 + q = p + q + 1)
          (hochschildCup (hochschildCircle (hochschildMul R A) f) g) -
      algebraHochschildCast R A (by omega : p + (2 + q - 1) = p + q + 1)
        (hochschildCup f (hochschildCircle (hochschildMul R A) g)) = 0 := by
    ext a
    let fp0 : Fin p → A := fun i ↦ a ⟨i, by omega⟩
    let fp1 : Fin p → A := fun i ↦ a ⟨i + 1, by omega⟩
    let gq0 : Fin q → A := fun j ↦ a ⟨p + j, by omega⟩
    let gq1 : Fin q → A := fun j ↦ a ⟨p + 1 + j, by omega⟩
    have h1 : algebraHochschildCast R A (by omega : 2 + (p + q) - 1 = p + q + 1)
        (hochschildCircle (hochschildMul R A) (hochschildCup f g)) a =
        f fp0 * g gq0 * a (Fin.last (p + q)) +
          (((p + q : ℕ) : ℤ) - 1).negOnePow • (a 0 * (f fp1 * g gq1)) := by
      simp only [algebraHochschildCast_apply, hochschildCircle_def, Fin.sum_univ_two, Fin.val_zero,
        Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, Int.negOnePow_zero, one_smul,
        add_apply, smul_apply, hochschildBraceAt_hochschildMul_zero,
        hochschildBraceAt_hochschildMul_one, hochschildCup_apply]
      refine congrArg₂ (· + ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
          (congrArg f (funext fun _ ↦ congrArg a (Fin.ext (by simp))))
          (congrArg g (funext fun _ ↦ congrArg a (Fin.ext (by simp)))))
          (congrArg a (Fin.ext (by simp))))
        (congrArg (_ • ·) (congrArg₂ (· * ·) (congrArg a (Fin.ext (by simp))) (congrArg₂ (· * ·)
          (congrArg f (funext fun _ ↦ congrArg a (Fin.ext (by simp))))
          (congrArg g (funext fun _ ↦ congrArg a (Fin.ext (by simp; omega)))))))
    have h2 : algebraHochschildCast R A (by omega : 2 + p - 1 + q = p + q + 1)
        (hochschildCup (hochschildCircle (hochschildMul R A) f) g) a =
        (f fp0 * a ⟨p, by omega⟩ + ((p : ℤ) - 1).negOnePow • (a 0 * f fp1)) * g gq1 := by
      simp only [algebraHochschildCast_apply, hochschildCup_apply, hochschildCircle_def,
        Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul,
        Int.negOnePow_zero, one_smul, add_apply, smul_apply, hochschildBraceAt_hochschildMul_zero,
        hochschildBraceAt_hochschildMul_one]
      refine congrArg₂ (· * ·) (congrArg₂ (· + ·) (congrArg₂ (· * ·)
          (congrArg f (funext fun _ ↦ congrArg a (Fin.ext (by simp))))
          (congrArg a (Fin.ext (by simp))))
        (congrArg (_ • ·) (congrArg₂ (· * ·) (congrArg a (Fin.ext (by simp)))
          (congrArg f (funext fun _ ↦ congrArg a (Fin.ext (by simp)))))))
        (congrArg g (funext fun _ ↦ congrArg a (Fin.ext (by simp; omega))))
    have h3 : algebraHochschildCast R A (by omega : p + (2 + q - 1) = p + q + 1)
        (hochschildCup f (hochschildCircle (hochschildMul R A) g)) a =
        f fp0 * (g gq0 * a (Fin.last (p + q)) +
          ((q : ℤ) - 1).negOnePow • (a ⟨p, by omega⟩ * g gq1)) := by
      simp only [algebraHochschildCast_apply, hochschildCup_apply, hochschildCircle_def,
        Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul,
        Int.negOnePow_zero, one_smul, add_apply, smul_apply, hochschildBraceAt_hochschildMul_zero,
        hochschildBraceAt_hochschildMul_one]
      refine congrArg₂ (· * ·) (congrArg f (funext fun _ ↦ congrArg a (Fin.ext (by simp))))
        (congrArg₂ (· + ·) (congrArg₂ (· * ·)
          (congrArg g (funext fun _ ↦ congrArg a (Fin.ext (by simp))))
          (congrArg a (Fin.ext (by simp))))
        (congrArg (_ • ·) (congrArg₂ (· * ·) (congrArg a (Fin.ext (by simp)))
          (congrArg g (funext fun _ ↦ congrArg a (Fin.ext (by simp; omega)))))))
    simp only [sub_apply, smul_apply, zero_apply, h1, h2, h3, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_smul, mul_assoc]
    have hs_pq : ((p + q : ℕ) - 1 : ℤ).negOnePow =
        (((2 : ℕ) - 1 : ℤ) * (q : ℤ)).negOnePow * ((p : ℤ) - 1).negOnePow := by
      rw [← Int.negOnePow_add]; exact negOnePow_eq_of_even 0 (by push_cast; ring)
    have hs_q : (((2 : ℕ) - 1 : ℤ) * (q : ℤ)).negOnePow = -(((q : ℤ) - 1).negOnePow) := by
      rw [neg_negOnePow]; exact negOnePow_eq_of_even 0 (by push_cast; ring)
    rw [hs_pq, hs_q, Units.neg_smul]; abel
  have hcast_d : algebraHochschildCast R A (by omega : 2 + p - 1 + q - 1 + 1 = p + q + 1)
      (algebraHochschildCoboundary R A (2 + p - 1 + q - 1)
        (hochschildTwoBrace (hochschildMul R A) f g)) =
      algebraHochschildCoboundary R A (p + q)
        (algebraHochschildCast R A (by omega : 2 + p - 1 + q - 1 = p + q)
          (hochschildTwoBrace (hochschildMul R A) f g)) :=
    algebraHochschildCast_coboundary R A (by omega) _
  have h0μ : hochschildTwoBrace
      (algebraHochschildCoboundary R A 2 (hochschildMul R A)) f g = 0 := by
    rw [algebraHochschildCoboundary_hochschildMul, zero_hochschildTwoBrace]
  have hμfg := hochschildTwoBrace_hochschildMul f g
  have hμdfg := congrArg (algebraHochschildCast R A (by omega : p + 1 + q = p + q + 1))
    (hochschildTwoBrace_hochschildMul (algebraHochschildCoboundary R A p f) g)
  have hμfdg := congrArg (algebraHochschildCast R A (by omega : p + (q + 1) = p + q + 1))
    (hochschildTwoBrace_hochschildMul f (algebraHochschildCoboundary R A q g))
  simp only [map_sub, algebraHochschildCast_units_smul, algebraHochschildCast_trans, h0μ, map_zero,
    smul_zero, sub_zero, hcast_d, hμfg] at h2b
  simp only [algebraHochschildCast_trans, algebraHochschildCast_units_smul] at hμdfg hμfdg
  rw [hrhs, smul_zero, hμdfg, hμfdg, LinearMap.map_smul_of_tower] at h2b
  have hmul := congrArg (((p : ℤ) * ((q : ℤ) - 1)).negOnePow • ·) h2b
  simp only [smul_sub, smul_smul, Int.units_mul_self, one_smul, smul_zero,
    ← Int.negOnePow_add] at hmul
  have hs1 : ((p : ℤ) * ((q : ℤ) - 1) +
      (((q : ℤ) + 1) + ((p + 1 : ℕ) : ℤ) * ((q : ℤ) - 1))).negOnePow = 1 := by
    rw [← Int.negOnePow_zero]; exact negOnePow_eq_of_even ((p : ℤ) * ((q : ℤ) - 1) + (q : ℤ))
      (by push_cast; ring)
  have hs2 : ((p : ℤ) * ((q : ℤ) - 1) + (p : ℤ) * (((q + 1 : ℕ) : ℤ) - 1)).negOnePow =
      (p : ℤ).negOnePow := negOnePow_eq_of_even ((p : ℤ) * (q : ℤ) - (p : ℤ)) (by push_cast; ring)
  rw [hs1, hs2, one_smul] at hmul
  exact eq_of_sub_eq_zero (by rw [← hmul]; abel)

/-- Right cup-circle derivation law: `(y ⌣ z) ∘ x = (y ∘ x) ⌣ z + (-1)^(q(p-1)) • y ⌣ (z ∘ x)`
whenever `1 ≤ q + p` and `1 ≤ r + p`. -/
theorem hochschildCup_circle_right {p q r : ℕ} (hqp : 1 ≤ q + p) (hrp : 1 ≤ r + p)
    (x : algebraHochschildCochains R A p) (y : algebraHochschildCochains R A q)
    (z : algebraHochschildCochains R A r) :
    hochschildCircle (hochschildCup y z) x =
      algebraHochschildCast R A (by omega : q + p - 1 + r = q + r + p - 1)
          (hochschildCup (hochschildCircle y x) z) +
        ((q : ℤ) * ((p : ℤ) - 1)).negOnePow •
          algebraHochschildCast R A (by omega : q + (r + p - 1) = q + r + p - 1)
            (hochschildCup y (hochschildCircle z x)) := by
  conv_lhs => rw [hochschildCircle_def, Fin.sum_univ_add]
  conv_rhs =>
    rw [hochschildCircle_def, hochschildCircle_def, ← hochschildCupLinear_apply, map_sum,
      LinearMap.sum_apply, map_sum, ← hochschildCupLinear_apply, map_sum, map_sum, Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
  · rw [hochschildCupLinear_apply,
      show hochschildCup (((i : ℤ) * ((p : ℤ) - 1)).negOnePow • hochschildBraceAt i y x) z =
        ((i : ℤ) * ((p : ℤ) - 1)).negOnePow • hochschildCup (hochschildBraceAt i y x) z from by
          simp only [Units.smul_def, ← hochschildCupLinear_apply, map_zsmul, LinearMap.smul_apply],
      algebraHochschildCast_units_smul]; congr 1
    ext a; simp only [hochschildBraceAt_apply, hochschildCup_apply, algebraHochschildCast_apply]
    refine congrArg₂ (· * ·) (congrArg y (funext fun k ↦ ?_)) (congrArg z (funext fun l ↦ ?_))
    · rcases lt_trichotomy k i with hlt | rfl | hgt
      · rw [hochschildBraceTuple_apply_of_lt (Fin.castAdd r i) (Fin.castAdd r k)
          (by simpa using hlt), hochschildBraceTuple_apply_of_lt i k hlt]
        exact congrArg a (Fin.ext (by simp))
      · rw [hochschildBraceTuple_apply_of_eq (Fin.castAdd r k) (Fin.castAdd r k) rfl,
          hochschildBraceTuple_apply_of_eq k k rfl]
        exact congrArg x (funext fun u ↦ by
          simp only [hochschildBraceSlice_apply]; exact congrArg a (Fin.ext (by simp)))
      · rw [hochschildBraceTuple_apply_of_gt (Fin.castAdd r i) (Fin.castAdd r k)
          (by simpa using hgt), hochschildBraceTuple_apply_of_gt i k hgt]
        exact congrArg a (Fin.ext (by simp))
    · rw [hochschildBraceTuple_apply_of_gt (Fin.castAdd r i) (Fin.natAdd q l)
        (by simp; have := i.isLt; omega)]
      exact congrArg a (Fin.ext (by simp; have := i.isLt; omega))
  · rw [hochschildCupLinear_apply,
      show hochschildCup y (((j : ℤ) * ((p : ℤ) - 1)).negOnePow • hochschildBraceAt j z x) =
        ((j : ℤ) * ((p : ℤ) - 1)).negOnePow • hochschildCup y (hochschildBraceAt j z x) from by
          simp only [Units.smul_def, ← hochschildCupLinear_apply, map_zsmul],
      algebraHochschildCast_units_smul, smul_smul, ← Int.negOnePow_add]
    refine congrArg₂ (· • ·) (negOnePow_eq_of_even 0 (by simp; ring)) ?_
    ext a; simp only [hochschildBraceAt_apply, hochschildCup_apply, algebraHochschildCast_apply]
    refine congrArg₂ (· * ·) (congrArg y (funext fun k ↦ ?_)) (congrArg z (funext fun l ↦ ?_))
    · rw [hochschildBraceTuple_apply_of_lt (Fin.natAdd q j) (Fin.castAdd r k)
        (by simp; have := k.isLt; omega)]
      exact congrArg a (Fin.ext (by simp))
    · rcases lt_trichotomy l j with hlt | rfl | hgt
      · rw [hochschildBraceTuple_apply_of_lt (Fin.natAdd q j) (Fin.natAdd q l)
            (by simp only [Fin.val_natAdd, add_lt_add_iff_left, Fin.val_fin_lt]; exact hlt),
          hochschildBraceTuple_apply_of_lt j l hlt]; exact congrArg a (Fin.ext (by simp))
      · rw [hochschildBraceTuple_apply_of_eq (Fin.natAdd q l) (Fin.natAdd q l) rfl,
          hochschildBraceTuple_apply_of_eq l l rfl]
        exact congrArg x (funext fun u ↦ by
          simp only [hochschildBraceSlice_apply]
          exact congrArg a (Fin.ext (by simp [Nat.add_assoc])))
      · rw [hochschildBraceTuple_apply_of_gt (Fin.natAdd q j) (Fin.natAdd q l)
            (by simp only [Fin.val_natAdd, add_lt_add_iff_left, Fin.val_fin_lt]; exact hgt),
          hochschildBraceTuple_apply_of_gt j l hgt]
        exact congrArg a (Fin.ext (by simp; have := j.isLt; omega))

end TwoBrace
end Hochschild
