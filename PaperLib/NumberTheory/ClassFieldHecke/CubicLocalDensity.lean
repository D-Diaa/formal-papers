module

public import PaperLib.NumberTheory.ClassFieldHecke.CubicTorsionAlgebra
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Local Densities and `p²`-Divisibility Classification for Binary Cubic Forms

This module computes the exact local densities for Davenport–Heilbronn's counting of binary
cubic forms whose Hessian covariant is primitive with fundamental negative discriminant:
- At `p = 2`: `localCondTwo v` depends only on `v mod 4`, forces `Odd v.hessianForm.content`,
  and holds for `144 / 256 = (1 - 1/4)²` of all forms in `(ZMod 4)⁴`.
- At every odd prime `p` (uniformly including `p = 3`): `p² ∤ Δ(v)` holds for exactly
  `p⁴ (p² - 1)²` of all forms in `(ZMod (p²))⁴`, proved via `SL(2, ℤ)`-normalization of the
  Hessian covariant.
- Chinese Remainder Theorem product density modulo `localModulus Y = 4 * ∏_{3 ≤ p ≤ Y} p²`.
- Uniform 3-case classification of `p² ∣ Δ(v)` over `ℤ` for every odd prime `p` (including `3`).
-/

@[expose] public section

open scoped MatrixGroups BigOperators

namespace TauCeti.CubicLocalDensity

open TauCeti.CubicTorsionAlgebra TauCeti.CubicTorsionAlgebra.SymCubic

/-! ### Part 1: Tuple Equivalence, `Fintype`, and Elementary `SL(2, R)` Matrices -/

/-- Equivalence between `SymCubic R` and four-tuples `R × R × R × R`. -/
def symCubicEquivTuple (R : Type*) : SymCubic R ≃ R × R × R × R where
  toFun v := (v.a, v.b, v.c, v.d)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv v := by cases v; rfl
  right_inv t := by rcases t with ⟨a, b, c, d⟩; rfl

/-- Finite type instance on `SymCubic R` inherited from `R`. -/
instance instFintypeSymCubic (R : Type*) [Fintype R] : Fintype (SymCubic R) :=
  Fintype.ofEquiv (R × R × R × R) (symCubicEquivTuple R).symm

theorem card_symCubic (R : Type*) [Fintype R] :
    Fintype.card (SymCubic R) = Fintype.card R ^ 4 := by
  rw [Fintype.card_congr (symCubicEquivTuple R)]
  simp only [Fintype.card_prod]
  ring

/-- Upper-triangular shear `T(t) = [[1, t], [0, 1]] ∈ SL(2, R)`. -/
def sl2T {R : Type*} [CommRing R] (t : R) : SL(2, R) :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Standard inversion matrix `S = [[0, -1], [1, 0]] ∈ SL(2, R)`. -/
def sl2S {R : Type*} [CommRing R] : SL(2, R) :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private theorem map_id_sym {R : Type*} [CommRing R] (v : SymCubic R) :
    v.map (RingHom.id R) = v := by ext <;> simp

private theorem map_map_sym {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (v : SymCubic R) :
    (v.map f).map g = v.map (g.comp f) := by ext <;> simp

private theorem zmod_ringHom_eq {m n : ℕ} [NeZero m] (f g : ZMod m →+* ZMod n) : f = g :=
  RingHom.ext fun x ↦ by rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]

private theorem int_ringHom_eq {R : Type*} [Ring R] (f g : ℤ →+* R) : f = g :=
  RingHom.ext_int f g

@[simp] theorem sl2T_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : R) :
    (sl2T t).map φ = sl2T (φ t) := by
  ext i j
  change φ ((sl2T t) i j) = (sl2T (φ t)) i j
  fin_cases i <;> fin_cases j <;> simp [sl2T]

@[simp] theorem sl2S_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (sl2S (R := R)).map φ = sl2S (R := S) := by
  ext i j
  change φ ((sl2S (R := R)) i j) = (sl2S (R := S)) i j
  fin_cases i <;> fin_cases j <;> simp [sl2S]

@[simp] theorem sl2Act_sl2T {R : Type*} [CommRing R] (t : R) (v : SymCubic R) :
    sl2Act (sl2T t) v =
      ⟨v.a, -v.a * t + v.b, v.a * t ^ 2 - 2 * v.b * t + v.c,
        -v.a * t ^ 3 + 3 * v.b * t ^ 2 - 3 * v.c * t + v.d⟩ := by
  have h00 : (sl2T t) 0 0 = 1 := rfl
  have h01 : (sl2T t) 0 1 = t := rfl
  have h10 : (sl2T t) 1 0 = 0 := rfl
  have h11 : (sl2T t) 1 1 = 1 := rfl
  rw [sl2Act_def, h00, h01, h10, h11]
  ext <;> dsimp only <;> ring

@[simp] theorem sl2Act_sl2S {R : Type*} [CommRing R] (v : SymCubic R) :
    sl2Act sl2S v = ⟨-v.d, v.c, -v.b, v.a⟩ := by
  have h00 : (sl2S (R := R)) 0 0 = 0 := rfl
  have h01 : (sl2S (R := R)) 0 1 = -1 := rfl
  have h10 : (sl2S (R := R)) 1 0 = 1 := rfl
  have h11 : (sl2S (R := R)) 1 1 = 0 := rfl
  rw [sl2Act_def, h00, h01, h10, h11]
  ext <;> dsimp only <;> ring

theorem hessianForm_sl2T {R : Type*} [CommRing R] (t : R) (v : SymCubic R) :
    (sl2Act (sl2T t) v).hessianForm =
      ⟨v.hessianForm.a, v.hessianForm.b - 2 * t * v.hessianForm.a,
        v.hessianForm.a * t ^ 2 - v.hessianForm.b * t + v.hessianForm.c⟩ := by
  ext <;> simp only [sl2Act_sl2T, hessianForm_a, hessianForm_b, hessianForm_c] <;> ring

theorem hessianForm_sl2S {R : Type*} [CommRing R] (v : SymCubic R) :
    (sl2Act sl2S v).hessianForm =
      ⟨v.hessianForm.c, -v.hessianForm.b, v.hessianForm.a⟩ := by
  ext <;> simp only [sl2Act_sl2S, hessianForm_a, hessianForm_b, hessianForm_c] <;> ring

/-! ### Part 2: The 2-Adic Local Condition and Fundamental Discriminant Characterization -/

/-- The 2-adic fundamental discriminant condition on `-v.cubicDisc`. -/
def localCondTwo (v : SymCubic ℤ) : Prop :=
  (-v.cubicDisc) % 4 = 1 ∨ (-v.cubicDisc) % 16 = 8 ∨ (-v.cubicDisc) % 16 = 12

instance instDecidableLocalCondTwo (v : SymCubic ℤ) : Decidable (localCondTwo v) := by
  unfold localCondTwo
  infer_instance

/-- The odd-prime `p` local condition `p² ∤ v.cubicDisc`. -/
def localCondOdd (p : ℕ) (v : SymCubic ℤ) : Prop :=
  ¬ ((p : ℤ) ^ 2 ∣ v.cubicDisc)

/-- Lifting a `SymCubic (ZMod 4)` to `SymCubic ℤ` via representatives in `{0, 1, 2, 3}`. -/
def liftModFour (w : SymCubic (ZMod 4)) : SymCubic ℤ :=
  ⟨(w.a.val : ℤ), (w.b.val : ℤ), (w.c.val : ℤ), (w.d.val : ℤ)⟩

/-- The 2-adic local condition evaluated on residue classes modulo `4`. -/
def localCondTwoMod (w : SymCubic (ZMod 4)) : Prop :=
  localCondTwo (liftModFour w)

instance instDecidableLocalCondTwoMod (w : SymCubic (ZMod 4)) :
    Decidable (localCondTwoMod w) := by
  unfold localCondTwoMod
  infer_instance

/-- `localCondTwo v` depends only on `v` modulo `4`. -/
theorem localCondTwo_congr_four {v w : SymCubic ℤ}
    (ha : 4 ∣ (w.a - v.a)) (hb : 4 ∣ (w.b - v.b))
    (hc : 4 ∣ (w.c - v.c)) (hd : 4 ∣ (w.d - v.d)) :
    localCondTwo w ↔ localCondTwo v := by
  obtain ⟨da, hda⟩ := ha
  obtain ⟨db, hdb⟩ := hb
  obtain ⟨dc, hdc⟩ := hc
  obtain ⟨dd, hdd⟩ := hd
  have hwa : w.a = v.a + 4 * da := by linarith
  have hwb : w.b = v.b + 4 * db := by linarith
  have hwc : w.c = v.c + 4 * dc := by linarith
  have hwd : w.d = v.d + 4 * dd := by linarith
  set A := v.hessianForm.a
  set B := v.hessianForm.b
  set C := v.hessianForm.c
  set dA := 2 * v.b * db + 4 * db ^ 2 - v.a * dc - v.c * da - 4 * da * dc
  set dB := v.b * dc + v.c * db + 4 * db * dc - v.a * dd - v.d * da - 4 * da * dd
  set dC := 2 * v.c * dc + 4 * dc ^ 2 - v.b * dd - v.d * db - 4 * db * dd
  have hAw : w.hessianForm.a = A + 4 * dA := by
    simp only [A, dA, hessianForm_a, hwa, hwb, hwc]; ring
  have hBw : w.hessianForm.b = B + 4 * dB := by
    simp only [B, dB, hessianForm_b, hwa, hwb, hwc, hwd]; ring
  have hCw : w.hessianForm.c = C + 4 * dC := by
    simp only [C, dC, hessianForm_c, hwb, hwc, hwd]; ring
  have hdiff : -w.cubicDisc - (-v.cubicDisc) =
      8 * B * dB + 16 * (dB ^ 2 - A * dC - C * dA - 4 * dA * dC) := by
    rw [cubicDisc_eq_four_mul_sub_sq, cubicDisc_eq_four_mul_sub_sq, hAw, hBw, hCw]
    change -(4 * (A + 4 * dA) * (C + 4 * dC) - (B + 4 * dB) ^ 2) -
      -(4 * A * C - B ^ 2) = _
    ring
  rcases Int.even_or_odd B with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h16 : 16 ∣ (-w.cubicDisc - (-v.cubicDisc)) := by
      refine ⟨k * dB + (dB ^ 2 - A * dC - C * dA - 4 * dA * dC), ?_⟩
      rw [hdiff, hk]; ring
    obtain ⟨m, hm⟩ := h16
    have heq : -w.cubicDisc = -v.cubicDisc + 16 * m := by linarith
    unfold localCondTwo
    omega
  · have hv1 : (-v.cubicDisc) % 4 = 1 := by
      rw [cubicDisc_eq_four_mul_sub_sq]
      change (-(4 * A * C - B ^ 2)) % 4 = 1
      have : -(4 * A * C - B ^ 2) = 4 * (k ^ 2 + k - A * C) + 1 := by rw [hk]; ring
      omega
    have hw1 : (-w.cubicDisc) % 4 = 1 := by
      rw [cubicDisc_eq_four_mul_sub_sq, hAw, hBw, hCw]
      have : -(4 * (A + 4 * dA) * (C + 4 * dC) - (B + 4 * dB) ^ 2) =
          4 * ((k + 2 * dB) ^ 2 + (k + 2 * dB) - (A + 4 * dA) * (C + 4 * dC)) + 1 := by
        rw [hk]; ring
      omega
    exact ⟨fun _ ↦ Or.inl hv1, fun _ ↦ Or.inl hw1⟩

/-- `localCondTwo` agrees with `localCondTwoMod` on the mod-4 reduction. -/
theorem localCondTwo_iff_mod (v : SymCubic ℤ) :
    localCondTwo v ↔ localCondTwoMod (v.map (Int.castRingHom (ZMod 4))) := by
  have hdvd (x : ℤ) : (4 : ℤ) ∣ (((x : ZMod 4).val : ℤ) - x) := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (((x : ZMod 4).val : ℤ) - x) 4).mp (by simp)
    simpa using h
  unfold localCondTwoMod liftModFour
  simp only [map_a, map_b, map_c, map_d, eq_intCast]
  exact (localCondTwo_congr_four (hdvd v.a) (hdvd v.b) (hdvd v.c) (hdvd v.d)).symm

/-- `localCondTwo v` implies `v.hessianForm.content` is odd. -/
theorem odd_content_of_localCondTwo {v : SymCubic ℤ} (h2 : localCondTwo v) :
    Odd v.hessianForm.content := by
  rw [Nat.odd_iff]
  by_contra h
  have h2dvd : 2 ∣ v.hessianForm.content := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨m, hm⟩ := h2dvd
  have hD : -v.cubicDisc = 4 * ((m : ℤ) ^ 2 * v.hessianForm.primPart.discrim) := by
    rw [cubicDisc_def, neg_neg, BinaryQuadraticForm.discrim_eq_content_sq_mul, hm]
    push_cast; ring
  have hprim : v.hessianForm.primPart.discrim % 4 = 0 ∨
      v.hessianForm.primPart.discrim % 4 = 1 := by
    rw [BinaryQuadraticForm.discrim_def, discrim]
    rcases Int.even_or_odd v.hessianForm.primPart.b with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      have : v.hessianForm.primPart.b ^ 2 -
          4 * v.hessianForm.primPart.a * v.hessianForm.primPart.c =
          4 * (k ^ 2 - v.hessianForm.primPart.a * v.hessianForm.primPart.c) := by rw [hk]; ring
      omega
    · right
      have : v.hessianForm.primPart.b ^ 2 -
          4 * v.hessianForm.primPart.a * v.hessianForm.primPart.c =
          4 * (k ^ 2 + k - v.hessianForm.primPart.a * v.hessianForm.primPart.c) + 1 := by
        rw [hk]; ring
      omega
  have hm2 : ((m : ℤ) ^ 2) % 4 = 0 ∨ ((m : ℤ) ^ 2) % 4 = 1 := by
    rcases Int.even_or_odd (m : ℤ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; have : (m : ℤ) ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
      omega
    · right; have : (m : ℤ) ^ 2 = 4 * (k ^ 2 + k) + 1 := by rw [hk]; ring
      omega
  set e : ℤ := (m : ℤ) ^ 2 * v.hessianForm.primPart.discrim
  have he : e % 4 = 0 ∨ e % 4 = 1 := by
    have hmul : e % 4 = (((m : ℤ) ^ 2) % 4 * (v.hessianForm.primPart.discrim % 4)) % 4 := by
      rw [Int.mul_emod]
    rcases hm2 with h1 | h1 <;> rcases hprim with h2 | h2 <;> (rw [hmul, h1, h2]; norm_num)
  unfold localCondTwo at h2
  rw [hD] at h2
  omega

/-- For any `v : SymCubic ℤ`, `-v.cubicDisc` is a fundamental discriminant if and only if
`localCondTwo v` holds and no odd prime square divides `v.cubicDisc`. -/
theorem isFundamentalDiscr_neg_cubicDisc_iff (v : SymCubic ℤ) :
    Int.IsFundamentalDiscr (-v.cubicDisc) ↔
      localCondTwo v ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → localCondOdd p v := by
  rw [Int.isFundamentalDiscr_def]
  constructor
  · rintro ⟨hmod4, h4, hodd⟩
    refine ⟨?_, fun p hp hp2 ↦ ?_⟩
    · unfold localCondTwo
      rcases hmod4 with h0 | h1
      · obtain ⟨x, hx⟩ : 4 ∣ (-v.cubicDisc) := Int.dvd_of_emod_eq_zero h0
        have ⟨hnd4, hne1⟩ := h4 x hx
        have hx4 : x % 4 ≠ 0 := fun h0' ↦ hnd4 (Int.dvd_of_emod_eq_zero h0')
        omega
      · exact Or.inl h1
    · have hp_odd : Odd p := hp.odd_of_ne_two hp2
      have hnd := hodd p hp hp_odd
      intro hdvd
      exact hnd (dvd_neg.mpr hdvd)
  · rintro ⟨h2, hodd⟩
    refine ⟨?_, ?_, fun p hp hp_odd ↦ ?_⟩
    · unfold localCondTwo at h2; omega
    · intro x hx
      unfold localCondTwo at h2
      refine ⟨fun ⟨k, hk⟩ ↦ by omega, by omega⟩
    · have hp2 : p ≠ 2 := by
        intro h; rw [h] at hp_odd; exact Nat.not_odd_iff_even.mpr even_two hp_odd
      intro hdvd
      exact hodd p hp hp2 (dvd_neg.mp hdvd)

/-- If `-v.cubicDisc` is a fundamental discriminant, then `v.hessianForm` is primitive. -/
theorem isPrimitive_hessianForm_of_isFundamentalDiscr {v : SymCubic ℤ}
    (hfund : Int.IsFundamentalDiscr (-v.cubicDisc)) : v.hessianForm.IsPrimitive := by
  rw [BinaryQuadraticForm.isPrimitive_iff]
  have hne0 : v.hessianForm.content ≠ 0 := by
    intro h0
    have hQf : v.hessianForm = 0 := (BinaryQuadraticForm.content_eq_zero_iff _).mp h0
    have hD0 : -v.cubicDisc = 0 := by
      rw [cubicDisc_def, hQf, BinaryQuadraticForm.discrim_def, discrim]; simp
    exact hfund.ne_zero hD0
  by_contra hne1
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
  have h2 := ((isFundamentalDiscr_neg_cubicDisc_iff v).mp hfund).1
  have hodd := ((isFundamentalDiscr_neg_cubicDisc_iff v).mp hfund).2
  by_cases hp2 : p = 2
  · rw [hp2] at hpdvd
    have hoddC := odd_content_of_localCondTwo h2
    have hev : Even v.hessianForm.content := even_iff_two_dvd.mpr hpdvd
    exact (Nat.not_even_iff_odd.mpr hoddC) hev
  · obtain ⟨m, hm⟩ := hpdvd
    have hsq : (p : ℤ) ^ 2 ∣ v.cubicDisc := by
      refine ⟨-((m : ℤ) ^ 2 * v.hessianForm.primPart.discrim), ?_⟩
      have hD : -v.cubicDisc =
          (v.hessianForm.content : ℤ) ^ 2 * v.hessianForm.primPart.discrim := by
        rw [cubicDisc_def, neg_neg, BinaryQuadraticForm.discrim_eq_content_sq_mul]
      rw [hm] at hD; push_cast at hD; linarith
    exact hodd p hp hp2 hsq

/-- Fast decidable mod-16 formula matching `localCondTwoMod` on `Fin 4 × Fin 4 × Fin 4 × Fin 4`. -/
private def localCondTwoFin4 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  let a : ZMod 16 := (t.1.val : ZMod 16)
  let b : ZMod 16 := (t.2.1.val : ZMod 16)
  let c : ZMod 16 := (t.2.2.1.val : ZMod 16)
  let d : ZMod 16 := (t.2.2.2.val : ZMod 16)
  let disc : ZMod 16 := -(3 * b ^ 2 * c ^ 2 - a ^ 2 * d ^ 2 + 6 * a * b * c * d -
    4 * a * c ^ 3 - 4 * b ^ 3 * d)
  disc.val % 4 == 1 || disc.val == 8 || disc.val == 12

private theorem sum_localCondTwoFin4 :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (if localCondTwoFin4 (a, b, c, d) = true then (1 : ℕ) else 0) = 144 := by
  decide

private def zmodFourEquivFin4 : ZMod 4 ≃ Fin 4 where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun i := (i.val : ZMod 4)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

private theorem localCondTwoMod_iff_fin4 (w : SymCubic (ZMod 4)) :
    localCondTwoMod w ↔
      localCondTwoFin4 (⟨w.a.val, w.a.val_lt⟩, ⟨w.b.val, w.b.val_lt⟩,
        ⟨w.c.val, w.c.val_lt⟩, ⟨w.d.val, w.d.val_lt⟩) = true := by
  set D : ℤ := -(liftModFour w).cubicDisc
  have hcast : (D : ZMod 16) = -(3 * (w.b.val : ZMod 16) ^ 2 * (w.c.val : ZMod 16) ^ 2 -
      (w.a.val : ZMod 16) ^ 2 * (w.d.val : ZMod 16) ^ 2 +
      6 * (w.a.val : ZMod 16) * (w.b.val : ZMod 16) * (w.c.val : ZMod 16) * (w.d.val : ZMod 16) -
      4 * (w.a.val : ZMod 16) * (w.c.val : ZMod 16) ^ 3 -
      4 * (w.b.val : ZMod 16) ^ 3 * (w.d.val : ZMod 16)) := by
    simp only [D, cubicDisc_eq, liftModFour]
    push_cast
    rfl
  have hval16 : ((D : ZMod 16).val : ℤ) = D % 16 := by
    have h1 := ZMod.intCast_zmod_eq_zero_iff_dvd (D - ((D : ZMod 16).val : ℤ)) 16
    have h2 : ((D - ((D : ZMod 16).val : ℤ) : ℤ) : ZMod 16) = 0 := by simp
    have hdvd : (16 : ℤ) ∣ (D - ((D : ZMod 16).val : ℤ)) := h1.mp h2
    have hlt : ((D : ZMod 16).val : ℤ) < 16 := by exact_mod_cast (D : ZMod 16).val_lt
    have hnn : 0 ≤ ((D : ZMod 16).val : ℤ) := Nat.cast_nonneg _
    obtain ⟨q, hq⟩ := hdvd
    have : D = ((D : ZMod 16).val : ℤ) + 16 * q := by linarith
    omega
  unfold localCondTwoMod localCondTwo localCondTwoFin4
  dsimp only
  rw [← hcast]
  simp only [Bool.or_eq_true, beq_iff_eq]
  change D % 4 = 1 ∨ D % 16 = 8 ∨ D % 16 = 12 ↔
    ((D : ZMod 16).val % 4 = 1 ∨ (D : ZMod 16).val = 8) ∨ (D : ZMod 16).val = 12
  omega

/-- Exactly `144` of the `256` residue classes in `SymCubic (ZMod 4)` satisfy `localCondTwoMod`. -/
theorem card_localCondTwoMod :
    (Finset.univ.filter fun w : SymCubic (ZMod 4) ↦ localCondTwoMod w).card = 144 := by
  rw [Finset.card_filter]
  let e : SymCubic (ZMod 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
    (symCubicEquivTuple (ZMod 4)).trans
      (Equiv.prodCongr zmodFourEquivFin4
        (Equiv.prodCongr zmodFourEquivFin4
          (Equiv.prodCongr zmodFourEquivFin4 zmodFourEquivFin4)))
  have h1 : ∑ w : SymCubic (ZMod 4), (if localCondTwoMod w then (1 : ℕ) else 0) =
      ∑ t : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        (if localCondTwoFin4 t = true then (1 : ℕ) else 0) := by
    refine Fintype.sum_equiv e _ _ fun w ↦ ?_
    simp only [e, Equiv.trans_apply, symCubicEquivTuple, Equiv.coe_fn_mk,
      Equiv.prodCongr_apply, Prod.map_apply, zmodFourEquivFin4]
    by_cases h : localCondTwoMod w
    · simp [h, (localCondTwoMod_iff_fin4 w).mp h]
    · have h' : ¬ (localCondTwoFin4 (⟨w.a.val, w.a.val_lt⟩, ⟨w.b.val, w.b.val_lt⟩,
          ⟨w.c.val, w.c.val_lt⟩, ⟨w.d.val, w.d.val_lt⟩) = true) :=
        fun ht ↦ h ((localCondTwoMod_iff_fin4 w).mpr ht)
      simp [h, h']
  simp only [Fintype.sum_prod_type] at h1
  rw [h1]
  exact sum_localCondTwoFin4

/-! ### Part 3: Exact Odd-Prime Local Count Modulo `p²` (Uniformly Including `p = 3`) -/

section OddPrime

variable {p : ℕ}

/-- Projection homomorphism `ZMod (p ^ 2) →+* ZMod p`. -/
private def modPRed (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)

private theorem modPRed_natCast (n : ℕ) : modPRed p (n : ZMod (p ^ 2)) = (n : ZMod p) := by
  simp [modPRed]

private theorem modPRed_eq_zero_iff [NeZero (p ^ 2)] (x : ZMod (p ^ 2)) :
    modPRed p x = 0 ↔ p ∣ x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [modPRed_natCast, ZMod.natCast_eq_zero_iff]

private theorem p_mul_eq_zero_iff (hp : p.Prime) [NeZero (p ^ 2)] (x : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * x = 0 ↔ modPRed p x = 0 := by
  rw [modPRed_eq_zero_iff]
  have hx : (p : ZMod (p ^ 2)) * x = ((p * x.val : ℕ) : ZMod (p ^ 2)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  have hdvd : ∀ k : ℕ, p ^ 2 ∣ p * k ↔ p ∣ k := fun k ↦ by
    rw [sq]; exact Nat.mul_dvd_mul_iff_left hp.pos
  rw [hx, ZMod.natCast_eq_zero_iff]
  exact hdvd x.val

private theorem p_sq_eq_zero_zmod (p : ℕ) : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- Lifting bijection from `(Fin p)⁴` onto the `modPRed`-fiber over `v₀ : SymCubic (ZMod p)`. -/
private def liftFiber (p : ℕ) (v₀ : SymCubic (ZMod p))
    (k : Fin p × Fin p × Fin p × Fin p) : SymCubic (ZMod (p ^ 2)) :=
  ⟨((v₀.a.val + p * k.1.val : ℕ) : ZMod (p ^ 2)),
   ((v₀.b.val + p * k.2.1.val : ℕ) : ZMod (p ^ 2)),
   ((v₀.c.val + p * k.2.2.1.val : ℕ) : ZMod (p ^ 2)),
   ((v₀.d.val + p * k.2.2.2.val : ℕ) : ZMod (p ^ 2))⟩

private theorem liftFiber_map [NeZero p] (v₀ : SymCubic (ZMod p))
    (k : Fin p × Fin p × Fin p × Fin p) :
    (liftFiber p v₀ k).map (modPRed p) = v₀ := by
  ext <;> (simp only [map_a, map_b, map_c, map_d, liftFiber]; rw [modPRed_natCast]; simp)

private theorem liftFiber_coord_injective (hp : p.Prime) [NeZero p]
    (x₀ : ZMod p) {k₁ k₂ : Fin p}
    (h : ((x₀.val + p * k₁.val : ℕ) : ZMod (p ^ 2)) =
      ((x₀.val + p * k₂.val : ℕ) : ZMod (p ^ 2))) : k₁ = k₂ := by
  have h1 : x₀.val + p * k₁.val < p ^ 2 := by
    have hlt1 : x₀.val < p := x₀.val_lt
    have hlt2 : k₁.val + 1 ≤ p := k₁.isLt
    nlinarith [sq p]
  have h2 : x₀.val + p * k₂.val < p ^ 2 := by
    have hlt1 : x₀.val < p := x₀.val_lt
    have hlt2 : k₂.val + 1 ≤ p := k₂.isLt
    nlinarith [sq p]
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  have hmul : p * k₁.val = p * k₂.val := by omega
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos hmul)

private theorem liftFiber_coord_surjective (hp : p.Prime) [NeZero (p ^ 2)]
    (x₀ : ZMod p) (x : ZMod (p ^ 2)) (hx : modPRed p x = x₀) :
    ∃ k : Fin p, ((x₀.val + p * k.val : ℕ) : ZMod (p ^ 2)) = x := by
  have hdiv : x.val / p < p := by
    rw [Nat.div_lt_iff_lt_mul hp.pos, ← sq]
    exact x.val_lt
  have hmod : x.val % p = x₀.val := by
    have h1 : (x.val : ZMod p) = x₀ := by
      rw [← modPRed_natCast, ZMod.natCast_zmod_val, hx]
    rw [← h1, ZMod.val_natCast]
  refine ⟨⟨x.val / p, hdiv⟩, ?_⟩
  have heq : x₀.val + p * (x.val / p) = x.val := by
    rw [← hmod, add_comm, Nat.div_add_mod]
  rw [heq, ZMod.natCast_zmod_val]

private theorem liftFiber_surjective (hp : p.Prime) [NeZero (p ^ 2)]
    (v₀ : SymCubic (ZMod p)) (v : SymCubic (ZMod (p ^ 2)))
    (hv : v.map (modPRed p) = v₀) :
    ∃ k : Fin p × Fin p × Fin p × Fin p, liftFiber p v₀ k = v := by
  have ha : modPRed p v.a = v₀.a := by simpa only [map_a] using congrArg SymCubic.a hv
  have hb : modPRed p v.b = v₀.b := by simpa only [map_b] using congrArg SymCubic.b hv
  have hc : modPRed p v.c = v₀.c := by simpa only [map_c] using congrArg SymCubic.c hv
  have hd : modPRed p v.d = v₀.d := by simpa only [map_d] using congrArg SymCubic.d hv
  obtain ⟨ka, hka⟩ := liftFiber_coord_surjective hp v₀.a v.a ha
  obtain ⟨kb, hkb⟩ := liftFiber_coord_surjective hp v₀.b v.b hb
  obtain ⟨kc, hkc⟩ := liftFiber_coord_surjective hp v₀.c v.c hc
  obtain ⟨kd, hkd⟩ := liftFiber_coord_surjective hp v₀.d v.d hd
  exact ⟨(ka, kb, kc, kd), by ext <;> assumption⟩

private theorem liftFiber_injective (hp : p.Prime) [NeZero p]
    (v₀ : SymCubic (ZMod p)) : Function.Injective (liftFiber p v₀) := by
  rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
  have ha := liftFiber_coord_injective hp v₀.a (congrArg SymCubic.a h)
  have hb := liftFiber_coord_injective hp v₀.b (congrArg SymCubic.b h)
  have hc := liftFiber_coord_injective hp v₀.c (congrArg SymCubic.c h)
  have hd := liftFiber_coord_injective hp v₀.d (congrArg SymCubic.d h)
  exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))

/-- Fiber size of `v ↦ v.map (modPRed p)` is `p ^ 4`. -/
private theorem card_fiber_all (hp : p.Prime) [NeZero p] [NeZero (p ^ 2)]
    (v₀ : SymCubic (ZMod p)) :
    (Finset.univ.filter fun v : SymCubic (ZMod (p ^ 2)) ↦
      v.map (modPRed p) = v₀).card = p ^ 4 := by
  have hbij : (Finset.univ.filter fun v : SymCubic (ZMod (p ^ 2)) ↦
      v.map (modPRed p) = v₀).card =
      (Finset.univ : Finset (Fin p × Fin p × Fin p × Fin p)).card := by
    refine (Finset.card_bij (fun k _ ↦ liftFiber p v₀ k) (fun k _ ↦ ?_)
      (fun _ _ _ _ h ↦ liftFiber_injective hp v₀ h) (fun v hv ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact liftFiber_map v₀ k
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨k, hk⟩ := liftFiber_surjective hp v₀ v hv
      exact ⟨k, Finset.mem_univ _, hk⟩
  rw [hbij]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  ring

/-- If `v₀.hessianForm = 0` over `ZMod p`, every lift to `ZMod (p²)` has zero discriminant. -/
private theorem good_fiber_eq_zero_of_hessian_zero [NeZero (p ^ 2)]
    {v₀ : SymCubic (ZMod p)} (hQ : v₀.hessianForm = 0) :
    (Finset.univ.filter fun v : SymCubic (ZMod (p ^ 2)) ↦
      v.cubicDisc ≠ 0 ∧ v.map (modPRed p) = v₀).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ ⟨hdisc, hmap⟩
  apply hdisc
  have hQm : v.hessianForm.map (modPRed p) = 0 := by
    rw [← hessianForm_map, hmap, hQ]
  have hA : modPRed p v.hessianForm.a = 0 := by
    simpa only [BinaryQuadraticForm.map_a, BinaryQuadraticForm.zero_a] using
      congrArg BinaryQuadraticForm.a hQm
  have hB : modPRed p v.hessianForm.b = 0 := by
    simpa only [BinaryQuadraticForm.map_b, BinaryQuadraticForm.zero_b] using
      congrArg BinaryQuadraticForm.b hQm
  have hC : modPRed p v.hessianForm.c = 0 := by
    simpa only [BinaryQuadraticForm.map_c, BinaryQuadraticForm.zero_c] using
      congrArg BinaryQuadraticForm.c hQm
  obtain ⟨ka, hka⟩ := (modPRed_eq_zero_iff v.hessianForm.a).mp hA
  obtain ⟨kb, hkb⟩ := (modPRed_eq_zero_iff v.hessianForm.b).mp hB
  obtain ⟨kc, hkc⟩ := (modPRed_eq_zero_iff v.hessianForm.c).mp hC
  have hAeq : v.hessianForm.a = (p : ZMod (p ^ 2)) * (ka : ZMod (p ^ 2)) := by
    rw [← Nat.cast_mul, ← hka, ZMod.natCast_zmod_val]
  have hBeq : v.hessianForm.b = (p : ZMod (p ^ 2)) * (kb : ZMod (p ^ 2)) := by
    rw [← Nat.cast_mul, ← hkb, ZMod.natCast_zmod_val]
  have hCeq : v.hessianForm.c = (p : ZMod (p ^ 2)) * (kc : ZMod (p ^ 2)) := by
    rw [← Nat.cast_mul, ← hkc, ZMod.natCast_zmod_val]
  rw [cubicDisc_eq_four_mul_sub_sq, hAeq, hBeq, hCeq]
  have hpsq : (p : ZMod (p ^ 2)) ^ 2 = 0 := p_sq_eq_zero_zmod p
  linear_combination (4 * (ka : ZMod (p ^ 2)) * (kc : ZMod (p ^ 2)) -
    (kb : ZMod (p ^ 2)) ^ 2) * hpsq

/-- If `v₀ = ⟨0, 0, c₀, d₀⟩` with `c₀ ≠ 0`, its good lift fiber has size `(p - 1) * p ^ 3`. -/
private theorem good_fiber_canonical (hp : p.Prime) (hp2 : p ≠ 2) [NeZero p] [NeZero (p ^ 2)]
    {v₀ : SymCubic (ZMod p)} (ha0 : v₀.a = 0) (hb0 : v₀.b = 0) (hc0 : v₀.c ≠ 0) :
    (Finset.univ.filter fun v : SymCubic (ZMod (p ^ 2)) ↦
      v.cubicDisc ≠ 0 ∧ v.map (modPRed p) = v₀).card = (p - 1) * p ^ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcond : ∀ k : Fin p × Fin p × Fin p × Fin p,
      (liftFiber p v₀ k).cubicDisc ≠ 0 ↔ k.1.val ≠ 0 := by
    intro k
    have hpsq : (p : ZMod (p ^ 2)) ^ 2 = 0 := p_sq_eq_zero_zmod p
    have ha_val : v₀.a.val = 0 := by rw [ha0, ZMod.val_zero]
    have hb_val : v₀.b.val = 0 := by rw [hb0, ZMod.val_zero]
    have hdisc_eq : (liftFiber p v₀ k).cubicDisc =
        (p : ZMod (p ^ 2)) *
          (-(4 * (k.1.val : ZMod (p ^ 2)) * (v₀.c.val : ZMod (p ^ 2)) ^ 3)) := by
      simp only [liftFiber, cubicDisc_eq, ha_val, hb_val, zero_add, Nat.cast_add, Nat.cast_mul]
      linear_combination
        (3 * (k.2.1.val : ZMod (p ^ 2)) ^ 2 *
            ((v₀.c.val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (k.2.2.1.val : ZMod (p ^ 2))) ^ 2 -
          (k.1.val : ZMod (p ^ 2)) ^ 2 *
            ((v₀.d.val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (k.2.2.2.val : ZMod (p ^ 2))) ^ 2 +
          6 * (k.1.val : ZMod (p ^ 2)) * (k.2.1.val : ZMod (p ^ 2)) *
            ((v₀.c.val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (k.2.2.1.val : ZMod (p ^ 2))) *
            ((v₀.d.val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (k.2.2.2.val : ZMod (p ^ 2))) -
          12 * (k.1.val : ZMod (p ^ 2)) * (v₀.c.val : ZMod (p ^ 2)) ^ 2 *
            (k.2.2.1.val : ZMod (p ^ 2)) -
          12 * (p : ZMod (p ^ 2)) * (k.1.val : ZMod (p ^ 2)) * (v₀.c.val : ZMod (p ^ 2)) *
            (k.2.2.1.val : ZMod (p ^ 2)) ^ 2 -
          4 * (p : ZMod (p ^ 2)) ^ 2 * (k.1.val : ZMod (p ^ 2)) * (k.2.2.1.val : ZMod (p ^ 2)) ^ 3 -
          4 * (p : ZMod (p ^ 2)) * (k.2.1.val : ZMod (p ^ 2)) ^ 3 *
            ((v₀.d.val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (k.2.2.2.val : ZMod (p ^ 2)))) *
        hpsq
    rw [hdisc_eq, not_iff_not, p_mul_eq_zero_iff hp]
    simp only [map_neg, map_mul, map_pow, map_ofNat, modPRed_natCast, ZMod.natCast_zmod_val,
      neg_eq_zero, mul_eq_zero, pow_eq_zero_iff (by norm_num : 3 ≠ 0)]
    have h4 : (4 : ZMod p) ≠ 0 := by
      intro h40
      have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h40)
      have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
      have h2le : 2 ≤ p := hp.two_le
      have h3ne : p ≠ 3 := by intro h3; rw [h3] at hdvd; norm_num at hdvd
      have h4ne : p ≠ 4 := by intro h4'; rw [h4'] at hp; exact absurd hp (by decide)
      omega
    have hk_iff : (k.1.val : ZMod p) = 0 ↔ k.1.val = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      constructor
      · intro hdvd
        by_contra hne
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
        exact absurd this (not_le_of_gt k.1.isLt)
      · intro h0; rw [h0]; exact dvd_zero p
    simp [h4, hc0, hk_iff]
  have hbij : (Finset.univ.filter fun v : SymCubic (ZMod (p ^ 2)) ↦
      v.cubicDisc ≠ 0 ∧ v.map (modPRed p) = v₀).card =
      (Finset.univ.filter fun k : Fin p × Fin p × Fin p × Fin p ↦ k.1.val ≠ 0).card := by
    refine (Finset.card_bij (fun k _ ↦ liftFiber p v₀ k) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ liftFiber_injective hp v₀ h) (fun v hv ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨(hcond k).mpr hk, liftFiber_map v₀ k⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨k, hk⟩ := liftFiber_surjective hp v₀ v hv.2
      refine ⟨k, ?_, hk⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hcond k).mp (hk.symm ▸ hv.1)
  rw [hbij]
  have hprod : (Finset.univ.filter fun k : Fin p × Fin p × Fin p × Fin p ↦ k.1.val ≠ 0) =
      (Finset.univ.filter fun a : Fin p ↦ a.val ≠ 0) ×ˢ
        (Finset.univ : Finset (Fin p × Fin p × Fin p)) := by
    ext ⟨a, b, c, d⟩; simp
  rw [hprod, Finset.card_product]
  have hfilt : (Finset.univ.filter fun a : Fin p ↦ a.val ≠ 0) =
      Finset.univ.erase ⟨0, hp.pos⟩ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff, and_true]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_prod]
  ring

/-- Every `v₀` over `ZMod p` with `Δ(v₀) = 0` and `Q(v₀) ≠ 0` is `SL(2, ℤ)`-equivalent mod `p`
to a form with `a = b = 0, c ≠ 0`. -/
private theorem exists_sl2_canonical_mod_p (hp : p.Prime) (hp2 : p ≠ 2) [NeZero p]
    {v₀ : SymCubic (ZMod p)} (hdisc : v₀.cubicDisc = 0) (hQ : v₀.hessianForm ≠ 0) :
    ∃ γ : SL(2, ℤ),
      let v₁ := sl2Act (γ.map (Int.castRingHom (ZMod p))) v₀
      v₁.a = 0 ∧ v₁.b = 0 ∧ v₁.c ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have h2le : 2 ≤ p := hp.two_le
    omega
  have hreduce : ∀ w : SymCubic (ZMod p), w.cubicDisc = 0 → w.hessianForm ≠ 0 →
      w.hessianForm.a = 0 → w.a = 0 ∧ w.b = 0 ∧ w.c ≠ 0 := by
    intro w hdw hQw hAw
    have hBw : w.hessianForm.b = 0 := by
      rw [cubicDisc_eq_four_mul_sub_sq, hAw] at hdw
      have : w.hessianForm.b ^ 2 = 0 := by linear_combination -hdw
      exact sq_eq_zero_iff.mp this
    have hCw : w.hessianForm.c ≠ 0 := by
      intro h0
      apply hQw
      ext
      · exact hAw
      · exact hBw
      · exact h0
    have hsyz1 := hessian_syzygy_c w
    have hsyz2 := hessian_syzygy_d w
    rw [hAw, hBw] at hsyz1 hsyz2
    have haw : w.a = 0 := by
      have : w.hessianForm.c * w.a = 0 := by linear_combination hsyz1
      exact (mul_eq_zero.mp this).resolve_left hCw
    have hbw : w.b = 0 := by
      have : w.hessianForm.c * w.b = 0 := by linear_combination hsyz2
      exact (mul_eq_zero.mp this).resolve_left hCw
    have hcw : w.c ≠ 0 := by
      intro hc0
      apply hCw
      simp [hessianForm_c, hc0, hbw]
    exact ⟨haw, hbw, hcw⟩
  by_cases hA : v₀.hessianForm.a = 0
  · refine ⟨1, ?_⟩
    simpa only [map_one, sl2Act_one] using hreduce v₀ hdisc hQ hA
  · set t₀ : ZMod p := v₀.hessianForm.b * (2 * v₀.hessianForm.a)⁻¹
    set t : ℤ := (t₀.val : ℤ)
    refine ⟨sl2S * sl2T t, ?_⟩
    have ht_cast : (t : ZMod p) = t₀ := by simp [t]
    have h2A : (2 : ZMod p) * v₀.hessianForm.a ≠ 0 := mul_ne_zero h2ne hA
    set v₁ := sl2Act ((sl2S * sl2T t).map (Int.castRingHom (ZMod p))) v₀
    have hv1_eq : v₁ = sl2Act sl2S (sl2Act (sl2T t₀) v₀) := by
      simp only [v₁, map_mul, sl2S_map, sl2T_map, eq_intCast, ht_cast, sl2Act_mul]
    have hQ1 : v₁.hessianForm =
        ⟨v₀.hessianForm.a * t₀ ^ 2 - v₀.hessianForm.b * t₀ + v₀.hessianForm.c,
          -(v₀.hessianForm.b - 2 * t₀ * v₀.hessianForm.a), v₀.hessianForm.a⟩ := by
      rw [hv1_eq, hessianForm_sl2S, hessianForm_sl2T]
    have hQ1a : v₁.hessianForm.a = 0 := by
      rw [hQ1]
      change v₀.hessianForm.a * t₀ ^ 2 - v₀.hessianForm.b * t₀ + v₀.hessianForm.c = 0
      have h4AC : 4 * v₀.hessianForm.a * v₀.hessianForm.c - v₀.hessianForm.b ^ 2 = 0 := by
        rwa [← cubicDisc_eq_four_mul_sub_sq]
      have hinv : (2 * v₀.hessianForm.a) * (2 * v₀.hessianForm.a)⁻¹ = 1 :=
        mul_inv_cancel₀ h2A
      have hmul : (2 * v₀.hessianForm.a) ^ 2 *
          (v₀.hessianForm.a * t₀ ^ 2 - v₀.hessianForm.b * t₀ + v₀.hessianForm.c) = 0 := by
        have h2At : (2 * v₀.hessianForm.a) * t₀ = v₀.hessianForm.b := by
          simp only [t₀]
          rw [mul_comm (2 * v₀.hessianForm.a), mul_assoc, mul_comm _ (2 * v₀.hessianForm.a),
            hinv, mul_one]
        calc
          (2 * v₀.hessianForm.a) ^ 2 *
              (v₀.hessianForm.a * t₀ ^ 2 - v₀.hessianForm.b * t₀ + v₀.hessianForm.c)
              = v₀.hessianForm.a * ((2 * v₀.hessianForm.a) * t₀) ^ 2 -
                  (2 * v₀.hessianForm.a) * v₀.hessianForm.b * ((2 * v₀.hessianForm.a) * t₀) +
                  4 * v₀.hessianForm.a ^ 2 * v₀.hessianForm.c := by ring
          _ = v₀.hessianForm.a * (4 * v₀.hessianForm.a * v₀.hessianForm.c -
                v₀.hessianForm.b ^ 2) := by rw [h2At]; ring
          _ = 0 := by rw [h4AC, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 h2A)
    have hQ1ne : v₁.hessianForm ≠ 0 := by
      intro h0
      have hc0 : v₁.hessianForm.c = 0 := congrArg BinaryQuadraticForm.c h0
      rw [hQ1] at hc0
      exact hA hc0
    have hd1 : v₁.cubicDisc = 0 := by
      simp only [v₁, cubicDisc_sl2Act, hdisc]
    exact hreduce v₁ hd1 hQ1ne hQ1a

/-- Every `v₀` with `Δ(v₀) = 0` and `Q(v₀) ≠ 0` has `(p - 1) * p ^ 3` good lifts to `ZMod (p²)`. -/
private theorem good_fiber_singular (hp : p.Prime) (hp2 : p ≠ 2) [NeZero p] [NeZero (p ^ 2)]
    {v₀ : SymCubic (ZMod p)} (hdisc : v₀.cubicDisc = 0) (hQ : v₀.hessianForm ≠ 0) :
    (Finset.univ.filter fun v : SymCubic (ZMod (p ^ 2)) ↦
      v.cubicDisc ≠ 0 ∧ v.map (modPRed p) = v₀).card = (p - 1) * p ^ 3 := by
  obtain ⟨γ, ha1, hb1, hc1⟩ := exists_sl2_canonical_mod_p hp hp2 hdisc hQ
  set γp := γ.map (Int.castRingHom (ZMod p))
  set γp2 := γ.map (Int.castRingHom (ZMod (p ^ 2)))
  set v₁ := sl2Act γp v₀
  rw [← good_fiber_canonical hp hp2 ha1 hb1 hc1]
  have hcomm : ∀ v : SymCubic (ZMod (p ^ 2)),
      (sl2Act γp2 v).map (modPRed p) = sl2Act γp (v.map (modPRed p)) := by
    intro v
    rw [sl2Act_map]
    have hγ : γp2.map (modPRed p) = γp := by
      ext i j
      simp [γp2, γp, modPRed]
    rw [hγ]
  refine Finset.card_bij (fun v _ ↦ sl2Act γp2 v) (fun v hv ↦ ?_)
    (fun v₁' _ v₂' _ h ↦ ?_) (fun w hw ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨by rw [cubicDisc_sl2Act]; exact hv.1, by rw [hcomm, hv.2]⟩
  · have hinv := congrArg (sl2Act γp2⁻¹) h
    simpa only [sl2Act_inv_sl2Act] using hinv
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨sl2Act γp2⁻¹ w, ?_, sl2Act_sl2Act_inv γp2 w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rw [cubicDisc_sl2Act]; exact hw.1, ?_⟩
    have h1 := hcomm (sl2Act γp2⁻¹ w)
    rw [sl2Act_sl2Act_inv, hw.2] at h1
    have h2 := congrArg (sl2Act γp⁻¹) h1.symm
    simpa only [v₁, sl2Act_inv_sl2Act] using h2

/-- Cardinality of `{v₀ : SymCubic (ZMod p) | v₀.hessianForm = 0}` is `p ^ 2`. -/
private theorem card_hessian_zero_mod_p (hp : p.Prime) [NeZero p] :
    (Finset.univ.filter fun v₀ : SymCubic (ZMod p) ↦ v₀.hessianForm = 0).card = p ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  let f : ZMod p × ZMod p → SymCubic (ZMod p) := fun t ↦
    if t.1 = 0 then ⟨0, 0, 0, t.2⟩
    else ⟨t.1, t.2, t.2 ^ 2 * t.1⁻¹, t.2 ^ 3 * t.1⁻¹ ^ 2⟩
  have hbij : (Finset.univ.filter fun v₀ : SymCubic (ZMod p) ↦ v₀.hessianForm = 0).card =
      (Finset.univ : Finset (ZMod p × ZMod p)).card := by
    refine (Finset.card_bij (fun t _ ↦ f t) (fun t _ ↦ ?_)
      (fun t₁ _ t₂ _ h ↦ ?_) (fun v₀ hv₀ ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      split_ifs with h0
      · ext <;> simp [hessianForm_def]
      · ext
        · simp only [hessianForm_a, BinaryQuadraticForm.zero_a]
          field_simp
          ring
        · simp only [hessianForm_b, BinaryQuadraticForm.zero_b]
          field_simp
          ring
        · simp only [hessianForm_c, BinaryQuadraticForm.zero_c]
          field_simp
          ring
    · simp only [f] at h
      by_cases h1 : t₁.1 = 0 <;> by_cases h2 : t₂.1 = 0
      · simp only [h1, h2, ↓reduceIte] at h
        have hd : t₁.2 = t₂.2 := congrArg SymCubic.d h
        exact Prod.ext (h1.trans h2.symm) hd
      · simp only [h1, h2, ↓reduceIte] at h
        exact absurd (congrArg SymCubic.a h).symm h2
      · simp only [h1, h2, ↓reduceIte] at h
        exact absurd (congrArg SymCubic.a h) h1
      · simp only [h1, h2, ↓reduceIte] at h
        exact Prod.ext (congrArg SymCubic.a h) (congrArg SymCubic.b h)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
      have hA : v₀.b ^ 2 - v₀.a * v₀.c = 0 := by
        simpa only [hessianForm_a, BinaryQuadraticForm.zero_a] using
          congrArg BinaryQuadraticForm.a hv₀
      have hB : v₀.b * v₀.c - v₀.a * v₀.d = 0 := by
        simpa only [hessianForm_b, BinaryQuadraticForm.zero_b] using
          congrArg BinaryQuadraticForm.b hv₀
      have hC : v₀.c ^ 2 - v₀.b * v₀.d = 0 := by
        simpa only [hessianForm_c, BinaryQuadraticForm.zero_c] using
          congrArg BinaryQuadraticForm.c hv₀
      by_cases ha : v₀.a = 0
      · refine ⟨(0, v₀.d), Finset.mem_univ _, ?_⟩
        simp only [f, ↓reduceIte]
        have hb : v₀.b = 0 := by
          rw [ha, zero_mul, sub_zero] at hA
          exact sq_eq_zero_iff.mp hA
        have hc : v₀.c = 0 := by
          rw [hb, zero_mul, sub_zero] at hC
          exact sq_eq_zero_iff.mp hC
        ext <;> simp [ha, hb, hc]
      · refine ⟨(v₀.a, v₀.b), Finset.mem_univ _, ?_⟩
        simp only [f, ha, ↓reduceIte]
        have hc : v₀.b ^ 2 * v₀.a⁻¹ = v₀.c := by
          have : v₀.a * v₀.c = v₀.b ^ 2 := by linear_combination -hA
          rw [← this]; field_simp
        have hd : v₀.b ^ 3 * v₀.a⁻¹ ^ 2 = v₀.d := by
          have : v₀.a * v₀.d = v₀.b * v₀.c := by linear_combination -hB
          rw [← hc] at this
          have h2 : v₀.a ^ 2 * v₀.d = v₀.b ^ 3 := by
            calc v₀.a ^ 2 * v₀.d = v₀.a * (v₀.a * v₀.d) := by ring
            _ = v₀.a * (v₀.b * (v₀.b ^ 2 * v₀.a⁻¹)) := by rw [this]
            _ = v₀.b ^ 3 := by field_simp
          rw [← h2]; field_simp
        ext
        · rfl
        · rfl
        · exact hc
        · exact hd
  rw [hbij]
  simp [sq]

/-- Cardinality of `{v₀ : SymCubic (ZMod p) | Δ(v₀) = 0 ∧ Q(v₀) ≠ 0}` is `p * (p ^ 2 - 1)`. -/
private theorem card_singular_mod_p (hp : p.Prime) (hp2 : p ≠ 2) [NeZero p] :
    (Finset.univ.filter fun v₀ : SymCubic (ZMod p) ↦
      v₀.cubicDisc = 0 ∧ v₀.hessianForm ≠ 0).card = p * (p ^ 2 - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have h2le : 2 ≤ p := hp.two_le
    omega
  set S1 := Finset.univ.filter fun v₀ : SymCubic (ZMod p) ↦
    v₀.cubicDisc = 0 ∧ v₀.hessianForm ≠ 0
  set S1a := S1.filter fun v₀ ↦ v₀.hessianForm.a = 0
  set S1b := S1.filter fun v₀ ↦ v₀.hessianForm.a ≠ 0
  have hsplit : S1.card = S1a.card + S1b.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v₀; simp [S1a, S1b]; tauto
    · rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
  have hS1a : S1a.card = (p - 1) * p := by
    have hbij : S1a.card = (Finset.univ : Finset ((ZMod p)ˣ × ZMod p)).card := by
      refine (Finset.card_bij (fun t _ ↦ (⟨0, 0, (t.1 : ZMod p), t.2⟩ : SymCubic (ZMod p)))
        (fun t _ ↦ ?_) (fun t₁ _ t₂ _ h ↦ ?_) (fun v₀ hv₀ ↦ ?_)).symm
      · simp only [S1a, S1, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨by simp [cubicDisc_eq], ?_⟩, by simp [hessianForm_a]⟩
        intro h0
        have hc0 : ((t.1 : ZMod p) ^ 2) = 0 := by
          have := congrArg BinaryQuadraticForm.c h0
          simp [hessianForm_c] at this
        exact t.1.ne_zero (sq_eq_zero_iff.mp hc0)
      · exact Prod.ext (Units.ext (congrArg SymCubic.c h)) (congrArg SymCubic.d h)
      · simp only [S1a, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
        have hBw : v₀.hessianForm.b = 0 := by
          have hd := hv₀.1.1
          rw [cubicDisc_eq_four_mul_sub_sq, hv₀.2] at hd
          exact sq_eq_zero_iff.mp (by linear_combination -hd)
        have hCw : v₀.hessianForm.c ≠ 0 := by
          intro h0; apply hv₀.1.2
          ext
          · exact hv₀.2
          · exact hBw
          · exact h0
        have hsyz1 := hessian_syzygy_c v₀
        have hsyz2 := hessian_syzygy_d v₀
        rw [hv₀.2, hBw] at hsyz1 hsyz2
        have ha0 : v₀.a = 0 := (mul_eq_zero.mp (by linear_combination hsyz1)).resolve_left hCw
        have hb0 : v₀.b = 0 := (mul_eq_zero.mp (by linear_combination hsyz2)).resolve_left hCw
        have hc0 : v₀.c ≠ 0 := fun h ↦ hCw (by simp [hessianForm_c, h, hb0])
        refine ⟨(Units.mk0 v₀.c hc0, v₀.d), Finset.mem_univ _, ?_⟩
        ext <;> simp [ha0, hb0]
    rw [hbij]
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card_units, ZMod.card]
  have hS1b : S1b.card = p * ((p - 1) * p) := by
    let g : ZMod p × (ZMod p)ˣ × ZMod p → SymCubic (ZMod p) := fun t ↦
      sl2Act (sl2T (-t.1) * sl2S⁻¹) ⟨0, 0, (t.2.1 : ZMod p), t.2.2⟩
    have hg_hess : ∀ t : ZMod p × (ZMod p)ˣ × ZMod p,
        (g t).hessianForm =
          ⟨(t.2.1 : ZMod p) ^ 2, 2 * t.1 * (t.2.1 : ZMod p) ^ 2,
            t.1 ^ 2 * (t.2.1 : ZMod p) ^ 2⟩ := by
      intro t
      have hSinv_eq : sl2Act sl2S (⟨t.2.2, -(t.2.1 : ZMod p), 0, 0⟩ : SymCubic (ZMod p)) =
          ⟨0, 0, (t.2.1 : ZMod p), t.2.2⟩ := by
        simp [sl2Act_sl2S]
      have hSinv : sl2Act (sl2S (R := ZMod p))⁻¹ ⟨0, 0, (t.2.1 : ZMod p), t.2.2⟩ =
          ⟨t.2.2, -(t.2.1 : ZMod p), 0, 0⟩ := by
        have := congrArg (sl2Act sl2S⁻¹) hSinv_eq
        simpa only [sl2Act_inv_sl2Act] using this.symm
      simp only [g, sl2Act_mul, hSinv, hessianForm_sl2T]
      ext <;> simp only [hessianForm_a, hessianForm_b, hessianForm_c] <;> ring
    have hbij : S1b.card = (Finset.univ : Finset (ZMod p × (ZMod p)ˣ × ZMod p)).card := by
      refine (Finset.card_bij (fun t _ ↦ g t) (fun t _ ↦ ?_)
        (fun t₁ _ t₂ _ h ↦ ?_) (fun v₀ hv₀ ↦ ?_)).symm
      · simp only [S1b, S1, Finset.mem_filter, Finset.mem_univ, true_and]
        have hQa : (g t).hessianForm.a = (t.2.1 : ZMod p) ^ 2 := by rw [hg_hess]
        have hQne : (g t).hessianForm.a ≠ 0 := by rw [hQa]; exact pow_ne_zero 2 t.2.1.ne_zero
        refine ⟨⟨?_, fun h0 ↦ hQne (congrArg BinaryQuadraticForm.a h0)⟩, hQne⟩
        dsimp only [g]; rw [cubicDisc_sl2Act, cubicDisc_eq]; ring
      · have hQeq := congrArg SymCubic.hessianForm h
        rw [hg_hess t₁, hg_hess t₂] at hQeq
        have haeq : (t₁.2.1 : ZMod p) ^ 2 = (t₂.2.1 : ZMod p) ^ 2 :=
          congrArg BinaryQuadraticForm.a hQeq
        have hbeq : 2 * t₁.1 * (t₁.2.1 : ZMod p) ^ 2 = 2 * t₂.1 * (t₂.2.1 : ZMod p) ^ 2 :=
          congrArg BinaryQuadraticForm.b hQeq
        have ht1 : t₁.1 = t₂.1 := by
          rw [haeq] at hbeq
          have hne : 2 * (t₂.2.1 : ZMod p) ^ 2 ≠ 0 :=
            mul_ne_zero h2ne (pow_ne_zero 2 t₂.2.1.ne_zero)
          exact mul_right_cancel₀ hne (by linear_combination hbeq)
        have hrest : (⟨0, 0, (t₁.2.1 : ZMod p), t₁.2.2⟩ : SymCubic (ZMod p)) =
            ⟨0, 0, (t₂.2.1 : ZMod p), t₂.2.2⟩ := by
          have h2 := congrArg (sl2Act (sl2T (-t₁.1) * sl2S⁻¹)⁻¹) h
          simp only [g, ht1, sl2Act_inv_sl2Act] at h2
          exact h2
        exact Prod.ext ht1 (Prod.ext (Units.ext (congrArg SymCubic.c hrest))
          (congrArg SymCubic.d hrest))
      · simp only [S1b, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
        set t₀ : ZMod p := v₀.hessianForm.b * (2 * v₀.hessianForm.a)⁻¹
        set v₁ : SymCubic (ZMod p) := sl2Act (sl2S * sl2T t₀) v₀
        have h2A : (2 : ZMod p) * v₀.hessianForm.a ≠ 0 := mul_ne_zero h2ne hv₀.2
        have hQ1 : v₁.hessianForm =
            ⟨v₀.hessianForm.a * t₀ ^ 2 - v₀.hessianForm.b * t₀ + v₀.hessianForm.c,
              -(v₀.hessianForm.b - 2 * t₀ * v₀.hessianForm.a), v₀.hessianForm.a⟩ := by
          simp only [v₁, sl2Act_mul, hessianForm_sl2S, hessianForm_sl2T]
        have h2At : (2 * v₀.hessianForm.a) * t₀ = v₀.hessianForm.b := by
          simp only [t₀]
          rw [mul_comm (2 * v₀.hessianForm.a), mul_assoc, mul_comm _ (2 * v₀.hessianForm.a),
            mul_inv_cancel₀ h2A, mul_one]
        have hQ1b : v₁.hessianForm.b = 0 := by
          rw [hQ1]; change -(v₀.hessianForm.b - 2 * t₀ * v₀.hessianForm.a) = 0
          linear_combination h2At
        have hQ1a : v₁.hessianForm.a = 0 := by
          rw [hQ1]
          change v₀.hessianForm.a * t₀ ^ 2 - v₀.hessianForm.b * t₀ + v₀.hessianForm.c = 0
          have h4AC : 4 * v₀.hessianForm.a * v₀.hessianForm.c - v₀.hessianForm.b ^ 2 = 0 := by
            rw [← cubicDisc_eq_four_mul_sub_sq]; exact hv₀.1.1
          have hmul : (2 * v₀.hessianForm.a) ^ 2 *
              (v₀.hessianForm.a * t₀ ^ 2 - v₀.hessianForm.b * t₀ + v₀.hessianForm.c) = 0 := by
            calc
              (2 * v₀.hessianForm.a) ^ 2 *
                  (v₀.hessianForm.a * t₀ ^ 2 - v₀.hessianForm.b * t₀ + v₀.hessianForm.c)
                  = v₀.hessianForm.a * ((2 * v₀.hessianForm.a) * t₀) ^ 2 -
                      (2 * v₀.hessianForm.a) * v₀.hessianForm.b * ((2 * v₀.hessianForm.a) * t₀) +
                      4 * v₀.hessianForm.a ^ 2 * v₀.hessianForm.c := by ring
              _ = v₀.hessianForm.a * (4 * v₀.hessianForm.a * v₀.hessianForm.c -
                    v₀.hessianForm.b ^ 2) := by rw [h2At]; ring
              _ = 0 := by rw [h4AC, mul_zero]
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 h2A)
        have hQ1c : v₁.hessianForm.c ≠ 0 := by rw [hQ1]; exact hv₀.2
        have hsyz1 := hessian_syzygy_c v₁
        have hsyz2 := hessian_syzygy_d v₁
        rw [hQ1a, hQ1b] at hsyz1 hsyz2
        have ha1 : v₁.a = 0 := (mul_eq_zero.mp (by linear_combination hsyz1)).resolve_left hQ1c
        have hb1 : v₁.b = 0 := (mul_eq_zero.mp (by linear_combination hsyz2)).resolve_left hQ1c
        have hc1 : v₁.c ≠ 0 := fun h ↦ hQ1c (by simp [hessianForm_c, h, hb1])
        refine ⟨(t₀, Units.mk0 v₁.c hc1, v₁.d), Finset.mem_univ _, ?_⟩
        have hv1_mk : (⟨0, 0, v₁.c, v₁.d⟩ : SymCubic (ZMod p)) = v₁ := by
          ext <;> simp [ha1, hb1]
        have hTinv : sl2T (-t₀) = (sl2T t₀)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          ext i j
          change ∑ k : Fin 2, (sl2T (-t₀)) i k * (sl2T t₀) k j = (1 : Matrix (Fin 2) (Fin 2) _) i j
          fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, sl2T]
        simp only [g, Units.val_mk0, hv1_mk, hTinv, ← mul_inv_rev, v₁, sl2Act_inv_sl2Act]
    rw [hbij]
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card_units, ZMod.card]
  rw [hsplit, hS1a, hS1b]
  have hp1 : 1 ≤ p := hp.one_le
  have hp2_ge : 1 ≤ p ^ 2 := by nlinarith
  zify [hp1, hp2_ge]
  ring

/-- For EVERY odd prime `p` (including `p = 3`), exactly `p⁴ (p² - 1)²` residue classes in
`SymCubic (ZMod (p²))` have nonzero discriminant modulo `p²`. -/
theorem card_localCondOddMod (hp : p.Prime) (hp2 : p ≠ 2) [NeZero (p ^ 2)] :
    (Finset.univ.filter fun v : SymCubic (ZMod (p ^ 2)) ↦ v.cubicDisc ≠ 0).card =
      p ^ 4 * (p ^ 2 - 1) ^ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set G : Finset (SymCubic (ZMod (p ^ 2))) := Finset.univ.filter fun v ↦ v.cubicDisc ≠ 0
  have hfiber : G.card =
      ∑ v₀ : SymCubic (ZMod p), (G.filter fun v ↦ v.map (modPRed p) = v₀).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v : SymCubic (ZMod (p ^ 2)) ↦
      v.map (modPRed p)) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  set S0 : Finset (SymCubic (ZMod p)) := Finset.univ.filter fun v₀ ↦ v₀.hessianForm = 0
  set S1 : Finset (SymCubic (ZMod p)) := Finset.univ.filter fun v₀ ↦
    v₀.cubicDisc = 0 ∧ v₀.hessianForm ≠ 0
  set S2 : Finset (SymCubic (ZMod p)) := Finset.univ.filter fun v₀ ↦ v₀.cubicDisc ≠ 0
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]; intro _ _ h0 h1; exact h1.2 h0
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro v₀ hv₀ h2
    simp only [Finset.mem_union, S0, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀ h2
    rcases hv₀ with hQ | ⟨hd, _⟩
    · exact h2 (by rw [cubicDisc_def, hQ, BinaryQuadraticForm.discrim_def, discrim]; simp)
    · exact h2 hd
  have huniv : S0 ∪ S1 ∪ S2 = Finset.univ := by
    ext v₀
    simp only [Finset.mem_union, S0, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hd : v₀.cubicDisc = 0
    · by_cases hQ : v₀.hessianForm = 0
      · exact Or.inl (Or.inl hQ)
      · exact Or.inl (Or.inr ⟨hd, hQ⟩)
    · exact Or.inr hd
  have hS0 : S0.card = p ^ 2 := card_hessian_zero_mod_p hp
  have hS1 : S1.card = p * (p ^ 2 - 1) := card_singular_mod_p hp hp2
  have hS2 : S2.card = p ^ 4 - p ^ 2 - p * (p ^ 2 - 1) := by
    have htot : S0.card + S1.card + S2.card = p ^ 4 := by
      rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012, huniv,
        Finset.card_univ, card_symCubic, ZMod.card]
    omega
  rw [hfiber, ← huniv, Finset.sum_union hd012, Finset.sum_union hd01]
  have hsum0 : ∑ v₀ ∈ S0, (G.filter fun v ↦ v.map (modPRed p) = v₀).card = 0 := by
    refine Finset.sum_eq_zero fun v₀ hv₀ ↦ ?_
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
    simpa only [G, Finset.filter_filter] using good_fiber_eq_zero_of_hessian_zero hv₀
  have hsum1 : ∑ v₀ ∈ S1, (G.filter fun v ↦ v.map (modPRed p) = v₀).card =
      S1.card * ((p - 1) * p ^ 3) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v₀ hv₀ ↦ ?_
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
    simpa only [G, Finset.filter_filter] using good_fiber_singular hp hp2 hv₀.1 hv₀.2
  have hsum2 : ∑ v₀ ∈ S2, (G.filter fun v ↦ v.map (modPRed p) = v₀).card = S2.card * p ^ 4 := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v₀ hv₀ ↦ ?_
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
    have heq : G.filter (fun v ↦ v.map (modPRed p) = v₀) =
        Finset.univ.filter (fun v ↦ v.map (modPRed p) = v₀) := by
      ext v
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hmap h0
      apply hv₀
      have h1 := congrArg (modPRed p) h0
      rw [map_zero, ← cubicDisc_map, hmap] at h1
      exact h1
    rw [heq, card_fiber_all hp v₀]
  rw [hsum0, hsum1, hsum2, zero_add, hS1, hS2]
  have hp1 : 1 ≤ p := hp.one_le
  have hp2_ge : 1 ≤ p ^ 2 := by nlinarith
  have hsub0 : p ^ 2 ≤ p ^ 4 := by nlinarith
  have hsub1 : p * (p ^ 2 - 1) ≤ p ^ 4 - p ^ 2 := by
    have h2 : 2 ≤ p := hp.two_le
    have hle : p ^ 2 + p * (p ^ 2 - 1) ≤ p ^ 4 := by nlinarith [Nat.sub_le (p ^ 2) 1]
    omega
  zify [hp1, hp2_ge, hsub0, hsub1]
  ring

end OddPrime

/-! ### Part 4: Chinese Remainder Theorem Density and 3-Case `p² ∣ Δ(v)` Classification -/

/-- Odd primes up to `Y`. -/
def oddPrimesUpTo (Y : ℕ) : Finset ℕ := (Finset.Icc 3 Y).filter Nat.Prime

/-- All primes up to `Y`. -/
def primesUpTo (Y : ℕ) : Finset ℕ := (Finset.Icc 2 Y).filter Nat.Prime

/-- Modulus `4 * ∏_{p ∈ S} p²` for a finite set `S` of odd primes. -/
def primeSqModulus (S : Finset ℕ) : ℕ := 4 * ∏ p ∈ S, p ^ 2

/-- Truncated Davenport–Heilbronn modulus `4 * ∏_{3 ≤ p ≤ Y} p²`. -/
abbrev localModulus (Y : ℕ) : ℕ := primeSqModulus (oddPrimesUpTo Y)

theorem primeSqModulus_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    0 < primeSqModulus S := by
  unfold primeSqModulus
  refine Nat.mul_pos (by norm_num) (Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).1.pos 2)

theorem localModulus_pos (Y : ℕ) : 0 < localModulus Y :=
  primeSqModulus_pos fun p hp ↦ by
    simp only [oddPrimesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2, by omega⟩

instance instNeZeroPrimeSqOddPrimes (Y : ℕ) : NeZero (primeSqModulus (oddPrimesUpTo Y)) :=
  ⟨(localModulus_pos Y).ne'⟩

/-- `4` always divides `primeSqModulus S`. -/
theorem dvd_four_primeSqModulus (S : Finset ℕ) : 4 ∣ primeSqModulus S :=
  dvd_mul_right 4 _

/-- `p²` divides `primeSqModulus S` for every `p ∈ S`. -/
theorem dvd_primeSqModulus {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) :
    p ^ 2 ∣ primeSqModulus S :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r ↦ r ^ 2) hp) 4

/-- Good residue classes modulo `primeSqModulus S`. -/
def primeSqGoodSet (S : Finset ℕ) [NeZero (primeSqModulus S)] :
    Finset (SymCubic (ZMod (primeSqModulus S))) :=
  Finset.univ.filter fun v ↦
    localCondTwoMod (v.map (ZMod.castHom (dvd_four_primeSqModulus S) (ZMod 4))) ∧
      ∀ p (hp : p ∈ S), (v.map (ZMod.castHom (dvd_primeSqModulus hp) (ZMod (p ^ 2)))).cubicDisc ≠ 0

/-- Good residue classes modulo `localModulus Y`. -/
def localGoodSet (Y : ℕ) : Finset (SymCubic (ZMod (localModulus Y))) :=
  primeSqGoodSet (oddPrimesUpTo Y)

/-- An integral cubic form lies in `localGoodSet Y` iff it satisfies `localCondTwo` and
`p² ∤ v.cubicDisc` for every odd prime `p ≤ Y`. -/
theorem mem_localGoodSet_iff (Y : ℕ) (v : SymCubic ℤ) :
    v.map (Int.castRingHom (ZMod (localModulus Y))) ∈ localGoodSet Y ↔
      localCondTwo v ∧ ∀ p ∈ oddPrimesUpTo Y, localCondOdd p v := by
  simp only [localGoodSet, primeSqGoodSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcomp4 : (v.map (Int.castRingHom (ZMod (localModulus Y)))).map
      (ZMod.castHom (dvd_four_primeSqModulus (oddPrimesUpTo Y)) (ZMod 4)) =
      v.map (Int.castRingHom (ZMod 4)) := by
    rw [map_map_sym]; congr 1; exact int_ringHom_eq _ _
  rw [hcomp4, ← localCondTwo_iff_mod]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ ?_
  have hcomp : (v.map (Int.castRingHom (ZMod (localModulus Y)))).map
      (ZMod.castHom (dvd_primeSqModulus hp) (ZMod (p ^ 2))) =
      v.map (Int.castRingHom (ZMod (p ^ 2))) := by
    rw [map_map_sym]; congr 1; exact int_ringHom_eq _ _
  rw [hcomp, cubicDisc_map, eq_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [localCondOdd, Nat.cast_pow]

/-- Exact CRT cardinality of `primeSqGoodSet S` for any finite set `S` of odd primes. -/
theorem card_primeSqGoodSet : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    [NeZero (primeSqModulus S)] →
    (primeSqGoodSet S).card = 144 * ∏ p ∈ S, p ^ 4 * (p ^ 2 - 1) ^ 2 := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    have hM : primeSqModulus ∅ = 4 := by simp [primeSqModulus]
    let e4 : ZMod (primeSqModulus ∅) ≃+* ZMod 4 := ZMod.ringEquivCongr hM
    have hcast_eq : ZMod.castHom (dvd_four_primeSqModulus ∅) (ZMod 4) = e4.toRingHom :=
      zmod_ringHom_eq _ _
    have hcard : (primeSqGoodSet ∅).card =
        (Finset.univ.filter fun w : SymCubic (ZMod 4) ↦ localCondTwoMod w).card := by
      refine Finset.card_bij
        (fun v _ ↦ v.map (ZMod.castHom (dvd_four_primeSqModulus ∅) (ZMod 4)))
        (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ ?_) (fun w hw ↦ ?_)
      · simp only [primeSqGoodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hv.1
      · rw [hcast_eq] at h
        ext
        · have h' := congrArg a h; simp only [map_a] at h'; exact e4.injective h'
        · have h' := congrArg b h; simp only [map_b] at h'; exact e4.injective h'
        · have h' := congrArg c h; simp only [map_c] at h'; exact e4.injective h'
        · have h' := congrArg d h; simp only [map_d] at h'; exact e4.injective h'
      · have hcomp_w : (w.map e4.symm.toRingHom).map
            (ZMod.castHom (dvd_four_primeSqModulus ∅) (ZMod 4)) = w := by
          rw [hcast_eq, map_map_sym]
          have : e4.toRingHom.comp e4.symm.toRingHom = RingHom.id (ZMod 4) :=
            zmod_ringHom_eq _ _
          rw [this, map_id_sym]
        refine ⟨w.map e4.symm.toRingHom, ?_, hcomp_w⟩
        simp only [primeSqGoodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        refine ⟨?_, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
        rwa [hcomp_w]
    rw [hcard, card_localCondTwoMod]
    simp
  | insert p S hpS ih =>
    intro hS _
    have hS' : ∀ q ∈ S, q.Prime ∧ q ≠ 2 := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hp : p.Prime := (hS p (Finset.mem_insert_self p S)).1
    have hp2 : p ≠ 2 := (hS p (Finset.mem_insert_self p S)).2
    have : NeZero (primeSqModulus S) := ⟨(primeSqModulus_pos hS').ne'⟩
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    have hMeq : primeSqModulus (insert p S) = p ^ 2 * primeSqModulus S := by
      simp only [primeSqModulus, Finset.prod_insert hpS]
      ring
    have hcop : Nat.Coprime (p ^ 2) (primeSqModulus S) := by
      unfold primeSqModulus
      refine Nat.Coprime.mul_right ?_ ?_
      · exact (hp.coprime_iff_not_dvd.mpr (fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp
          Nat.prime_two).mp h))).pow 2 2
      · refine Nat.Coprime.prod_right fun q hq ↦ ?_
        have hq' := hS' q hq
        have hne : p ≠ q := fun h ↦ hpS (h ▸ hq)
        exact ((Nat.coprime_primes hp hq'.1).mpr hne).pow 2 2
    let eRing : ZMod (primeSqModulus (insert p S)) ≃+* ZMod (p ^ 2) × ZMod (primeSqModulus S) :=
      (ZMod.ringEquivCongr hMeq).trans (ZMod.chineseRemainder hcop)
    let eSym : SymCubic (ZMod (primeSqModulus (insert p S))) ≃
        SymCubic (ZMod (p ^ 2)) × SymCubic (ZMod (primeSqModulus S)) :=
      { toFun := fun v ↦
          (v.map ((RingHom.fst _ _).comp eRing.toRingHom),
           v.map ((RingHom.snd _ _).comp eRing.toRingHom))
        invFun := fun vw ↦
          ⟨eRing.symm (vw.1.a, vw.2.a), eRing.symm (vw.1.b, vw.2.b),
           eRing.symm (vw.1.c, vw.2.c), eRing.symm (vw.1.d, vw.2.d)⟩
        left_inv := fun v ↦ by ext <;> simp
        right_inv := fun vw ↦ by
          rcases vw with ⟨v1, v2⟩
          ext <;> simp }
    have hfst_eq : (RingHom.fst _ _).comp eRing.toRingHom =
        ZMod.castHom (dvd_primeSqModulus (Finset.mem_insert_self p S)) (ZMod (p ^ 2)) :=
      zmod_ringHom_eq _ _
    have hsnd_eq : (RingHom.snd _ _).comp eRing.toRingHom =
        ZMod.castHom (by rw [hMeq]; exact dvd_mul_left _ _) (ZMod (primeSqModulus S)) :=
      zmod_ringHom_eq _ _
    have hmem_iff : ∀ v : SymCubic (ZMod (primeSqModulus (insert p S))),
        v ∈ primeSqGoodSet (insert p S) ↔
          (eSym v).1.cubicDisc ≠ 0 ∧ (eSym v).2 ∈ primeSqGoodSet S := by
      intro v
      simp only [primeSqGoodSet, Finset.mem_filter, Finset.mem_univ, true_and, eSym,
        Equiv.coe_fn_mk, hfst_eq, hsnd_eq]
      have hcomp4 : (v.map (ZMod.castHom (by rw [hMeq]; exact dvd_mul_left _ _)
          (ZMod (primeSqModulus S)))).map (ZMod.castHom (dvd_four_primeSqModulus S) (ZMod 4)) =
          v.map (ZMod.castHom (dvd_four_primeSqModulus (insert p S)) (ZMod 4)) := by
        rw [map_map_sym]
        congr 1
        exact zmod_ringHom_eq _ _
      have hcompq : ∀ q (hq : q ∈ S),
          (v.map (ZMod.castHom (by rw [hMeq]; exact dvd_mul_left _ _)
            (ZMod (primeSqModulus S)))).map
            (ZMod.castHom (dvd_primeSqModulus hq) (ZMod (q ^ 2))) =
          v.map (ZMod.castHom (dvd_primeSqModulus (Finset.mem_insert_of_mem hq))
            (ZMod (q ^ 2))) := by
        intro q hq
        rw [map_map_sym]
        congr 1
        exact zmod_ringHom_eq _ _
      rw [hcomp4]
      constructor
      · rintro ⟨h2, hall⟩
        refine ⟨hall p (Finset.mem_insert_self p S), h2, fun q hq ↦ ?_⟩
        rw [hcompq q hq]
        exact hall q (Finset.mem_insert_of_mem hq)
      · rintro ⟨hp_ok, h2, hall⟩
        refine ⟨h2, fun q hq ↦ ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hqS
        · exact hp_ok
        · rw [← hcompq q hqS]
          exact hall q hqS
    have hbij : (primeSqGoodSet (insert p S)).card =
        ((Finset.univ.filter fun u : SymCubic (ZMod (p ^ 2)) ↦ u.cubicDisc ≠ 0) ×ˢ
          primeSqGoodSet S).card := by
      refine Finset.card_bij (fun v _ ↦ eSym v) (fun v hv ↦ ?_)
        (fun v₁ _ v₂ _ h ↦ eSym.injective h) (fun vw hvw ↦ ?_)
      · rw [Finset.mem_product, Finset.mem_filter]
        have h := (hmem_iff v).mp hv
        exact ⟨⟨Finset.mem_univ _, h.1⟩, h.2⟩
      · rw [Finset.mem_product, Finset.mem_filter] at hvw
        refine ⟨eSym.symm vw, ?_, eSym.apply_symm_apply vw⟩
        rw [hmem_iff, eSym.apply_symm_apply]
        exact ⟨hvw.1.2, hvw.2⟩
    rw [hbij, Finset.card_product, card_localCondOddMod hp hp2, ih hS', Finset.prod_insert hpS]
    ring

/-- Exact real density of `localGoodSet Y` inside `SymCubic (ZMod (localModulus Y))` for `2 ≤ Y`. -/
theorem localGoodSet_density {Y : ℕ} (hY : 2 ≤ Y) :
    ((localGoodSet Y).card : ℝ) / ((localModulus Y : ℝ) ^ 4) =
      ∏ p ∈ primesUpTo Y, (1 - 1 / (p : ℝ) ^ 2) ^ 2 := by
  have hS : ∀ p ∈ oddPrimesUpTo Y, p.Prime ∧ p ≠ 2 := fun p hp ↦ by
    simp only [oddPrimesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.2, by omega⟩
  rw [localGoodSet, card_primeSqGoodSet (oddPrimesUpTo Y) hS]
  have hprimes : primesUpTo Y = insert 2 (oddPrimesUpTo Y) := by
    ext p
    simp only [primesUpTo, oddPrimesUpTo, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h2, hpY⟩, hp⟩
      by_cases h : p = 2
      · exact Or.inl h
      · exact Or.inr ⟨⟨by omega, hpY⟩, hp⟩
    · rintro (rfl | ⟨⟨h3, hpY⟩, hp⟩)
      · exact ⟨⟨le_rfl, hY⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hpY⟩, hp⟩
  have h2not : 2 ∉ oddPrimesUpTo Y := by
    simp [oddPrimesUpTo]
  rw [hprimes, Finset.prod_insert h2not, localModulus, primeSqModulus]
  have hmod_cast : (((4 * ∏ p ∈ oddPrimesUpTo Y, p ^ 2 : ℕ) : ℝ) ^ 4) =
      (256 : ℝ) * ∏ p ∈ oddPrimesUpTo Y, (p : ℝ) ^ 8 := by
    push_cast
    rw [mul_pow, ← Finset.prod_pow]
    congr 1
    · norm_num
    · refine Finset.prod_congr rfl fun p _ ↦ by ring
  rw [hmod_cast]
  have hnum_cast : (((144 * ∏ p ∈ oddPrimesUpTo Y, p ^ 4 * (p ^ 2 - 1) ^ 2 : ℕ) : ℝ)) =
      (144 : ℝ) * ∏ p ∈ oddPrimesUpTo Y, (p : ℝ) ^ 4 * ((p : ℝ) ^ 2 - 1) ^ 2 := by
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (hS p hp).1.pos
    have hsub : ((p ^ 2 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub h1]
      push_cast
      rfl
    rw [hsub]
  rw [hnum_cast, mul_div_mul_comm, ← Finset.prod_div_distrib]
  congr 1
  · norm_num
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hS p hp).1.ne_zero
    field_simp

/-- Uniform 3-case classification of `p² ∣ v.cubicDisc` over `ℤ` for EVERY odd prime `p`
(including `p = 3`). Either:
1. `p` divides all four coordinates of `v`;
2. some `SL(2, ℤ)`-translate `v' = sl2Act γ v` satisfies `p² ∣ v'.a` and `p ∣ v'.b`; or
3. `p ∣ v.hessianForm.content` and `¬ (p² ∣ v.hessianForm.content)`. -/
theorem odd_prime_sq_dvd_cubicDisc_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {v : SymCubic ℤ} (hdvd : (p : ℤ) ^ 2 ∣ v.cubicDisc) :
    ((p : ℤ) ∣ v.a ∧ (p : ℤ) ∣ v.b ∧ (p : ℤ) ∣ v.c ∧ (p : ℤ) ∣ v.d) ∨
    (∃ γ : SL(2, ℤ), (p : ℤ) ^ 2 ∣ (sl2Act γ v).a ∧ (p : ℤ) ∣ (sl2Act γ v).b) ∨
    (p ∣ v.hessianForm.content ∧ ¬ (p ^ 2 ∣ v.hessianForm.content)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  set v₀ : SymCubic (ZMod p) := v.map (Int.castRingHom (ZMod p))
  have hdisc0 : v₀.cubicDisc = 0 := by
    rw [cubicDisc_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) hdvd
  have hcase_ab : ∀ w : SymCubic ℤ, (p : ℤ) ^ 2 ∣ w.cubicDisc →
      (p : ℤ) ∣ w.a → (p : ℤ) ∣ w.b → ¬ ((p : ℤ) ∣ w.c) → (p : ℤ) ^ 2 ∣ w.a := by
    intro w hdw hpa hpb hnpc
    obtain ⟨da, hda⟩ := hpa
    obtain ⟨db, hdb⟩ := hpb
    have hmod : (p : ℤ) ^ 2 ∣ (-4 * (p : ℤ) * da * w.c ^ 3) := by
      have hdiff : w.cubicDisc - (-4 * (p : ℤ) * da * w.c ^ 3) =
          (p : ℤ) ^ 2 * (3 * db ^ 2 * w.c ^ 2 - da ^ 2 * w.d ^ 2 +
            6 * da * db * w.c * w.d - 4 * (p : ℤ) * db ^ 3 * w.d) := by
        rw [cubicDisc_eq, hda, hdb]; ring
      have h1 : (p : ℤ) ^ 2 ∣ (w.cubicDisc - (-4 * (p : ℤ) * da * w.c ^ 3)) :=
        ⟨_, hdiff⟩
      have := dvd_sub hdw h1
      simpa using this
    have hp_dvd : (p : ℤ) ∣ (-4 * da * w.c ^ 3) := by
      rw [sq] at hmod
      have hrew : -4 * (p : ℤ) * da * w.c ^ 3 = (p : ℤ) * (-4 * da * w.c ^ 3) := by ring
      rw [hrew] at hmod
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp hmod
    have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hnot4 : ¬ ((p : ℤ) ∣ -4) := by
      intro h4
      have h4' : p ∣ 4 := Int.natCast_dvd_natCast.mp (by simpa using dvd_neg.mp h4)
      have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) h4'
      have h2le : 2 ≤ p := hp.two_le
      have h3ne : p ≠ 3 := by intro h3; rw [h3] at h4'; norm_num at h4'
      have h4ne : p ≠ 4 := by intro h4''; rw [h4''] at hp; exact absurd hp (by decide)
      omega
    have hnotc3 : ¬ ((p : ℤ) ∣ w.c ^ 3) := fun h ↦ hnpc (hp_prime.dvd_of_dvd_pow h)
    have hda_dvd : (p : ℤ) ∣ da := by
      rcases hp_prime.dvd_or_dvd hp_dvd with h1 | h2
      · rcases hp_prime.dvd_or_dvd h1 with h4 | hda'
        · exact absurd h4 hnot4
        · exact hda'
      · exact absurd h2 hnotc3
    obtain ⟨k, hk⟩ := hda_dvd
    exact ⟨k, by rw [hda, hk]; ring⟩
  by_cases hQ : v₀.hessianForm = 0
  · by_cases hall : (p : ℤ) ∣ v.a ∧ (p : ℤ) ∣ v.b ∧ (p : ℤ) ∣ v.c ∧ (p : ℤ) ∣ v.d
    · exact Or.inl hall
    · have hcontent_dvd : p ∣ v.hessianForm.content := by
        rw [BinaryQuadraticForm.dvd_content_iff]
        have hQm : v.hessianForm.map (Int.castRingHom (ZMod p)) = 0 := by
          rwa [← hessianForm_map]
        refine ⟨?_, ?_, ?_⟩
        · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
            (by simpa only [BinaryQuadraticForm.map_a, BinaryQuadraticForm.zero_a, eq_intCast] using
              congrArg BinaryQuadraticForm.a hQm)
        · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
            (by simpa only [BinaryQuadraticForm.map_b, BinaryQuadraticForm.zero_b, eq_intCast] using
              congrArg BinaryQuadraticForm.b hQm)
        · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
            (by simpa only [BinaryQuadraticForm.map_c, BinaryQuadraticForm.zero_c, eq_intCast] using
              congrArg BinaryQuadraticForm.c hQm)
      have hfinish : ∀ γ : SL(2, ℤ), let w := sl2Act γ v
          (p : ℤ) ∣ w.a → (p : ℤ) ∣ w.b → (p : ℤ) ∣ w.c → ¬ ((p : ℤ) ∣ w.d) →
          (∃ γ' : SL(2, ℤ), (p : ℤ) ^ 2 ∣ (sl2Act γ' v).a ∧ (p : ℤ) ∣ (sl2Act γ' v).b) ∨
          (p ∣ v.hessianForm.content ∧ ¬ (p ^ 2 ∣ v.hessianForm.content)) := by
        intro γ w hwa hwb hwc hnwd
        by_cases hwa2 : (p : ℤ) ^ 2 ∣ w.a
        · exact Or.inl ⟨γ, hwa2, hwb⟩
        · refine Or.inr ⟨hcontent_dvd, fun hp2c ↦ hwa2 ?_⟩
          have hp2w : p ^ 2 ∣ w.hessianForm.content := by
            simpa only [w, hessianForm_sl2Act, BinaryQuadraticForm.content_smul] using hp2c
          have hp2B : (p : ℤ) ^ 2 ∣ w.hessianForm.b := by
            have := ((BinaryQuadraticForm.dvd_content_iff w.hessianForm (p ^ 2)).mp hp2w).2.1
            simpa only [Nat.cast_pow] using this
          have hp2bc : (p : ℤ) ^ 2 ∣ w.b * w.c := by
            rw [sq]; exact mul_dvd_mul hwb hwc
          have hp2ad : (p : ℤ) ^ 2 ∣ w.a * w.d := by
            have heq : w.a * w.d = w.b * w.c - w.hessianForm.b := by simp [hessianForm_b]
            rw [heq]; exact dvd_sub hp2bc hp2B
          have hcop : IsCoprime ((p : ℤ) ^ 2) w.d := by
            have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
            exact (hp_prime.coprime_iff_not_dvd.mpr hnwd).pow_left
          exact hcop.dvd_of_dvd_mul_right hp2ad
      by_cases hva : (p : ℤ) ∣ v.a
      · have hva0 : v₀.a = 0 := by
          simp only [v₀, map_a, eq_intCast]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hva
        have hA0 : v₀.b ^ 2 - v₀.a * v₀.c = 0 := by
          simpa only [hessianForm_a, BinaryQuadraticForm.zero_a] using
            congrArg BinaryQuadraticForm.a hQ
        have hC0 : v₀.c ^ 2 - v₀.b * v₀.d = 0 := by
          simpa only [hessianForm_c, BinaryQuadraticForm.zero_c] using
            congrArg BinaryQuadraticForm.c hQ
        have hvb0 : v₀.b = 0 := by rw [hva0, zero_mul, sub_zero] at hA0; exact sq_eq_zero_iff.mp hA0
        have hvc0 : v₀.c = 0 := by rw [hvb0, zero_mul, sub_zero] at hC0; exact sq_eq_zero_iff.mp hC0
        have hvb : (p : ℤ) ∣ v.b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          (by simpa only [v₀, map_b, eq_intCast] using hvb0)
        have hvc : (p : ℤ) ∣ v.c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          (by simpa only [v₀, map_c, eq_intCast] using hvc0)
        have hnvd : ¬ ((p : ℤ) ∣ v.d) := fun hvd ↦ hall ⟨hva, hvb, hvc, hvd⟩
        exact Or.inr (hfinish 1 (by simpa using hva) (by simpa using hvb)
          (by simpa using hvc) (by simpa using hnvd))
      · have hva0 : v₀.a ≠ 0 := fun h ↦ hva ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          (by simpa only [v₀, map_a, eq_intCast] using h))
        set t₀ : ZMod p := v₀.b * v₀.a⁻¹
        set t : ℤ := (t₀.val : ℤ)
        have ht_cast : (t : ZMod p) = t₀ := by simp [t]
        set γ : SL(2, ℤ) := sl2S * sl2T t
        set w := sl2Act γ v
        have hw_map : w.map (Int.castRingHom (ZMod p)) =
            sl2Act sl2S (sl2Act (sl2T t₀) v₀) := by
          simp only [w, γ, sl2Act_map, sl2Act_mul, sl2S_map, sl2T_map]
          rw [eq_intCast, ht_cast]
        have hA0 : v₀.b ^ 2 - v₀.a * v₀.c = 0 := by
          simpa only [hessianForm_a, BinaryQuadraticForm.zero_a] using
            congrArg BinaryQuadraticForm.a hQ
        have hB0 : v₀.b * v₀.c - v₀.a * v₀.d = 0 := by
          simpa only [hessianForm_b, BinaryQuadraticForm.zero_b] using
            congrArg BinaryQuadraticForm.b hQ
        have hc0 : v₀.c = v₀.b ^ 2 * v₀.a⁻¹ := by
          have : v₀.a * v₀.c = v₀.b ^ 2 := by linear_combination -hA0
          rw [← this]; field_simp
        have hd0 : v₀.d = v₀.b ^ 3 * v₀.a⁻¹ ^ 2 := by
          have : v₀.a * v₀.d = v₀.b * v₀.c := by linear_combination -hB0
          rw [hc0] at this
          have h2 : v₀.a ^ 2 * v₀.d = v₀.b ^ 3 := by
            calc v₀.a ^ 2 * v₀.d = v₀.a * (v₀.a * v₀.d) := by ring
            _ = v₀.a * (v₀.b * (v₀.b ^ 2 * v₀.a⁻¹)) := by rw [this]
            _ = v₀.b ^ 3 := by field_simp
          rw [← h2]; field_simp
        have hT : sl2Act (sl2T t₀) v₀ = ⟨v₀.a, 0, 0, 0⟩ := by
          ext
          · simp [sl2Act_sl2T]
          · simp only [sl2Act_sl2T, t₀]; field_simp; ring
          · simp only [sl2Act_sl2T, t₀, hc0]; field_simp; ring
          · simp only [sl2Act_sl2T, t₀, hc0, hd0]; field_simp; ring
        have hw_red : w.map (Int.castRingHom (ZMod p)) = ⟨0, 0, 0, v₀.a⟩ := by
          rw [hw_map, hT, sl2Act_sl2S]
          ext <;> simp
        have hwa : (p : ℤ) ∣ w.a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          (by simpa only [map_a, eq_intCast] using congrArg SymCubic.a hw_red)
        have hwb : (p : ℤ) ∣ w.b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          (by simpa only [map_b, eq_intCast] using congrArg SymCubic.b hw_red)
        have hwc : (p : ℤ) ∣ w.c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          (by simpa only [map_c, eq_intCast] using congrArg SymCubic.c hw_red)
        have hnwd : ¬ ((p : ℤ) ∣ w.d) := fun h ↦ hva0 <| by
          have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
          have h2 : (w.d : ZMod p) = v₀.a := by
            simpa only [map_d, eq_intCast] using congrArg SymCubic.d hw_red
          exact h2.symm.trans h1
        exact Or.inr (hfinish γ hwa hwb hwc hnwd)
  · obtain ⟨γ, ha1, hb1, hc1⟩ := exists_sl2_canonical_mod_p hp hp2 hdisc0 hQ
    set w := sl2Act γ v
    have hw_map : w.map (Int.castRingHom (ZMod p)) =
        sl2Act (γ.map (Int.castRingHom (ZMod p))) v₀ := sl2Act_map _ γ v
    have hwa : (p : ℤ) ∣ w.a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp <| by
      have h := congrArg SymCubic.a hw_map
      simp only [map_a, eq_intCast] at h
      exact h.trans ha1
    have hwb : (p : ℤ) ∣ w.b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp <| by
      have h := congrArg SymCubic.b hw_map
      simp only [map_b, eq_intCast] at h
      exact h.trans hb1
    have hnwc : ¬ ((p : ℤ) ∣ w.c) := fun h ↦ hc1 <| by
      have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
      have h2 := congrArg SymCubic.c hw_map
      simp only [map_c, eq_intCast] at h2
      exact h2.symm.trans h1
    have hdw : (p : ℤ) ^ 2 ∣ w.cubicDisc := by simpa only [w, cubicDisc_sl2Act] using hdvd
    exact Or.inr (Or.inl ⟨γ, hcase_ab w hdw hwa hwb hnwc, hwb⟩)

end TauCeti.CubicLocalDensity

end
