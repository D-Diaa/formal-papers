module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Minimal Conformal Field Theories, Kac Table, Modular Data, and Coset Central Charges

Constructs the Belavin--Polyakov--Zamolodchikov (BPZ) minimal model parameters for coprime
integers `p, q ≥ 2`: central charge `c(p, q)`, Kac table labels `KacLabel p q`, conformal weights
`conformalWeight`, modular `S` and `T` matrices, normalized `S`-matrix ratios `sMatrixRatio`,
and the GKO and Blumenhagen--Flohr--Kliem coset central-charge identities.

## Main declarations

* `LieAlgebra.Virasoro.MinimalModel.centralCharge`, `centralCharge_comm`, `centralCharge_succ`:
  minimal model central charge `1 - 6 (q - p)^2 / (p q)`.
* `KacIndex`, `KacIndex.flip`, `kacSetoid`, `KacLabel`, `KacLabel.mk`, `KacLabel.vacuum`,
  `KacLabel.card_kacLabel`: Kac grid `1 ≤ r < p`, `1 ≤ s < q` modulo `(r, s) ~ (p - r, q - s)`.
* `conformalWeight`, `bulkScalingDim`, `conformalWeight_nonneg_unitary`: BPZ conformal weights and
  bulk scaling dimensions `2 h`.
* `sMatrix`, `sMatrix_symm`, `sMatrix_orthog`, `sMatrix_vacuum_ne_zero`, `tMatrix`,
  `sMatrixRatio`, `sMatrixRatio_one_two`: modular `S` and `T` matrices, exact unitarity
  `S^2 = I`, and character eigenvalue ratios `S_{α, a} / S_{I, a}`.
* `wzwSuNCentralCharge`, `gkoCosetCentralCharge_eq_centralCharge`,
  `bfkCosetCentralCharge_eq_centralCharge`: GKO and Blumenhagen--Flohr--Kliem coset central-charge
  identities.
-/

public section

namespace LieAlgebra.Virasoro.MinimalModel

/-! ### 1. Central Charge and Kac Table -/

/-- The central charge `1 - 6 (q - p)^2 / (p q)` of the minimal model `M(p, q)`. -/
@[expose] def centralCharge (p q : ℕ) : ℚ :=
  1 - 6 * ((q : ℚ) - (p : ℚ)) ^ 2 / ((p : ℚ) * (q : ℚ))

/-- Definitional formula for `centralCharge`. -/
theorem centralCharge_def (p q : ℕ) :
    centralCharge p q = 1 - 6 * ((q : ℚ) - (p : ℚ)) ^ 2 / ((p : ℚ) * (q : ℚ)) := rfl

/-- Symmetry of the minimal model central charge: `c(p, q) = c(q, p)`. -/
theorem centralCharge_comm (p q : ℕ) : centralCharge p q = centralCharge q p := by
  simp only [centralCharge_def]; ring

/-- Unitary minimal model central charge `c(p, p + 1) = 1 - 6 / (p (p + 1))`. -/
theorem centralCharge_succ (p : ℕ) :
    centralCharge p (p + 1) = 1 - 6 / ((p : ℚ) * ((p : ℚ) + 1)) := by
  simp only [centralCharge_def, Nat.cast_add, Nat.cast_one]; ring

/-- Central charge of the Ising minimal model `M(3, 4)`: `c = 1 / 2`. -/
@[simp] theorem centralCharge_three_four : centralCharge 3 4 = 1 / 2 := by
  rw [centralCharge_def]; norm_num

/-- Central charge of the tricritical Ising minimal model `M(4, 5)`: `c = 7 / 10`. -/
@[simp] theorem centralCharge_four_five : centralCharge 4 5 = 7 / 10 := by
  rw [centralCharge_def]; norm_num

/-- Central charge of the tetracritical Ising minimal model `M(5, 6)`: `c = 4 / 5`. -/
@[simp] theorem centralCharge_five_six : centralCharge 5 6 = 4 / 5 := by
  rw [centralCharge_def]; norm_num

/-- An unquotiented Kac table index `(r, s)` in the `p × q` grid (`1 ≤ r < p`, `1 ≤ s < q`). -/
@[ext]
structure KacIndex (p q : ℕ) : Type where
  /-- First Kac index `r` (`1 ≤ r < p`). -/
  r : ℕ
  /-- Second Kac index `s` (`1 ≤ s < q`). -/
  s : ℕ
  /-- Lower bound `1 ≤ r`. -/
  r_pos : 1 ≤ r
  /-- Upper bound `r < p`. -/
  r_lt : r < p
  /-- Lower bound `1 ≤ s`. -/
  s_pos : 1 ≤ s
  /-- Upper bound `s < q`. -/
  s_lt : s < q
  deriving DecidableEq

namespace KacIndex

private def equivFin (p q : ℕ) :
    KacIndex p q ≃ {r : Fin p // 1 ≤ r.1} × {s : Fin q // 1 ≤ s.1} where
  toFun x := (⟨⟨x.r, x.r_lt⟩, x.r_pos⟩, ⟨⟨x.s, x.s_lt⟩, x.s_pos⟩)
  invFun y := ⟨y.1.1.1, y.2.1.1, y.1.2, y.1.1.2, y.2.2, y.2.1.2⟩
  left_inv x := by cases x; rfl
  right_inv y := by rcases y with ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩; rfl

noncomputable instance instFintype (p q : ℕ) : Fintype (KacIndex p q) :=
  Fintype.ofEquiv ({r : Fin p // 1 ≤ r.1} × {s : Fin q // 1 ≤ s.1})
    { toFun := fun y ↦ ⟨y.1.1.1, y.2.1.1, y.1.2, y.1.1.2, y.2.2, y.2.1.2⟩
      invFun := fun x ↦ (⟨⟨x.r, x.r_lt⟩, x.r_pos⟩, ⟨⟨x.s, x.s_lt⟩, x.s_pos⟩)
      left_inv := fun y ↦ by rcases y with ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩; rfl
      right_inv := fun x ↦ by cases x; rfl }

/-- Cardinality of the unquotiented Kac grid: `(p - 1) * (q - 1)` when `1 ≤ p` and `1 ≤ q`. -/
theorem card {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Fintype.card (KacIndex p q) = (p - 1) * (q - 1) := by
  rw [Fintype.card_congr (equivFin p q), Fintype.card_prod]
  have hcard (n : ℕ) (hn : 1 ≤ n) : Fintype.card {a : Fin n // 1 ≤ a.1} = n - 1 := by
    rw [Fintype.card_subtype]
    have hbij : (Finset.univ.filter fun a : Fin n ↦ 1 ≤ a.1).card =
        (Finset.Ico 1 n).card := by
      refine Finset.card_bij (fun a _ ↦ a.1) (fun a ha ↦ ?_) (fun a _ b _ h ↦ Fin.ext h)
        (fun m hm ↦ ?_)
      · rw [Finset.mem_filter] at ha; exact Finset.mem_Ico.mpr ⟨ha.2, a.2⟩
      · rw [Finset.mem_Ico] at hm
        exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  rw [hcard p hp, hcard q hq]

/-- The Kac table involution `(r, s) ↦ (p - r, q - s)`. -/
@[expose] def flip {p q : ℕ} (x : KacIndex p q) : KacIndex p q where
  r := p - x.r
  s := q - x.s
  r_pos := by have := x.r_lt; omega
  r_lt := by have := x.r_pos; have := x.r_lt; omega
  s_pos := by have := x.s_lt; omega
  s_lt := by have := x.s_pos; have := x.s_lt; omega

@[simp] theorem flip_r {p q : ℕ} (x : KacIndex p q) : x.flip.r = p - x.r := rfl

@[simp] theorem flip_s {p q : ℕ} (x : KacIndex p q) : x.flip.s = q - x.s := rfl

/-- Applying `KacIndex.flip` twice recovers the original index. -/
@[simp] theorem flip_flip {p q : ℕ} (x : KacIndex p q) : x.flip.flip = x := by
  ext <;> dsimp [flip] <;> have := x.r_lt <;> have := x.s_lt <;> omega

/-- For coprime `p, q`, the Kac reflection `(r, s) ↦ (p - r, q - s)` has no fixed points. -/
theorem flip_ne_self {p q : ℕ} (hcop : Nat.Coprime p q) (x : KacIndex p q) : x.flip ≠ x := by
  intro h
  have hr : p - x.r = x.r := congrArg KacIndex.r h
  have hs : q - x.s = x.s := congrArg KacIndex.s h
  have hr_lt := x.r_lt
  have hs_lt := x.s_lt
  have h2p : 2 ∣ p := ⟨x.r, by omega⟩
  have h2q : 2 ∣ q := ⟨x.s, by omega⟩
  have h2g : 2 ∣ Nat.gcd p q := Nat.dvd_gcd h2p h2q
  rw [hcop] at h2g
  omega

/-- The Kac identification equivalence relation `(r₁, s₁) ~ (r₂, s₂)` or
`(r₁ + r₂ = p ∧ s₁ + s₂ = q)`. -/
@[expose] def EquivRel {p q : ℕ} (x y : KacIndex p q) : Prop :=
  (x.r = y.r ∧ x.s = y.s) ∨ (x.r + y.r = p ∧ x.s + y.s = q)

instance instDecidableRelEquivRel (p q : ℕ) : DecidableRel (EquivRel (p := p) (q := q)) :=
  fun x y ↦ inferInstanceAs (Decidable ((x.r = y.r ∧ x.s = y.s) ∨ (x.r + y.r = p ∧ x.s + y.s = q)))

theorem equivRel_equivalence (p q : ℕ) : Equivalence (EquivRel (p := p) (q := q)) where
  refl x := Or.inl ⟨rfl, rfl⟩
  symm := by
    rintro x y (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨by omega, by omega⟩
  trans := by
    rintro x y z (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact Or.inl ⟨h1.trans k1, h2.trans k2⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩

end KacIndex

/-- Setoid identifying Kac indices `(r, s)` and `(p - r, q - s)`. -/
@[expose] def kacSetoid (p q : ℕ) : Setoid (KacIndex p q) where
  r := KacIndex.EquivRel
  iseqv := KacIndex.equivRel_equivalence p q

/-- The quotient Kac label set `|r, s|` for the minimal model `M(p, q)`. -/
abbrev KacLabel (p q : ℕ) : Type := Quotient (kacSetoid p q)

noncomputable instance instDecidableEqKacLabel (p q : ℕ) : DecidableEq (KacLabel p q) :=
  @Quotient.decidableEq _ (kacSetoid p q) (KacIndex.instDecidableRelEquivRel p q)

noncomputable instance instFintypeKacLabel (p q : ℕ) : Fintype (KacLabel p q) :=
  @Quotient.fintype _ _ (kacSetoid p q) (KacIndex.instDecidableRelEquivRel p q)

namespace KacLabel

/-- Construct the Kac label `|r, s|` in `M(p, q)`. -/
@[expose] def mk (p q r s : ℕ) (hr₁ : 1 ≤ r) (hr₂ : r < p) (hs₁ : 1 ≤ s) (hs₂ : s < q) :
    KacLabel p q :=
  Quotient.mk (kacSetoid p q) ⟨r, s, hr₁, hr₂, hs₁, hs₂⟩

/-- Definitional unfolding of `KacLabel.mk`. -/
theorem mk_def (p q r s : ℕ) (hr₁ : 1 ≤ r) (hr₂ : r < p) (hs₁ : 1 ≤ s) (hs₂ : s < q) :
    mk p q r s hr₁ hr₂ hs₁ hs₂ = Quotient.mk (kacSetoid p q) ⟨r, s, hr₁, hr₂, hs₁, hs₂⟩ := rfl

/-- The Kac identification equality criterion on `KacIndex`. -/
@[simp] theorem mk'_eq_mk'_iff {p q : ℕ} (x y : KacIndex p q) :
    (⟦x⟧ : KacLabel p q) = ⟦y⟧ ↔ (x.r = y.r ∧ x.s = y.s) ∨ (x.r + y.r = p ∧ x.s + y.s = q) :=
  Quotient.eq (r := kacSetoid p q)

/-- Equality criterion comparing `⟦x⟧` against `KacLabel.mk`. -/
@[simp] theorem mk'_eq_mk_iff {p q r s : ℕ} (x : KacIndex p q)
    (hr₁ : 1 ≤ r) (hr₂ : r < p) (hs₁ : 1 ≤ s) (hs₂ : s < q) :
    (⟦x⟧ : KacLabel p q) = mk p q r s hr₁ hr₂ hs₁ hs₂ ↔
      (x.r = r ∧ x.s = s) ∨ (x.r + r = p ∧ x.s + s = q) :=
  Quotient.eq (r := kacSetoid p q)

/-- `Quotient.lift` applied to `KacLabel.mk`. -/
@[simp] theorem lift_mk {α : Type*} {p q : ℕ} (f : KacIndex p q → α)
    (hf : ∀ x y : KacIndex p q, KacIndex.EquivRel x y → f x = f y)
    (r s : ℕ) (hr₁ : 1 ≤ r) (hr₂ : r < p) (hs₁ : 1 ≤ s) (hs₂ : s < q) :
    Quotient.lift f hf (mk p q r s hr₁ hr₂ hs₁ hs₂) = f ⟨r, s, hr₁, hr₂, hs₁, hs₂⟩ := rfl

/-- `Quotient.liftOn` applied to `KacLabel.mk`. -/
@[simp] theorem liftOn_mk {α : Type*} {p q : ℕ} (r s : ℕ)
    (hr₁ : 1 ≤ r) (hr₂ : r < p) (hs₁ : 1 ≤ s) (hs₂ : s < q) (f : KacIndex p q → α)
    (hf : ∀ x y : KacIndex p q, KacIndex.EquivRel x y → f x = f y) :
    Quotient.liftOn (mk p q r s hr₁ hr₂ hs₁ hs₂) f hf = f ⟨r, s, hr₁, hr₂, hs₁, hs₂⟩ := rfl

/-- Equality criterion on explicit Kac labels `KacLabel.mk`. -/
@[simp] theorem mk_eq_mk_iff {p q r₁ s₁ r₂ s₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₁' : r₁ < p)
    (hs₁ : 1 ≤ s₁) (hs₁' : s₁ < q) (hr₂ : 1 ≤ r₂) (hr₂' : r₂ < p)
    (hs₂ : 1 ≤ s₂) (hs₂' : s₂ < q) :
    mk p q r₁ s₁ hr₁ hr₁' hs₁ hs₁' = mk p q r₂ s₂ hr₂ hr₂' hs₂ hs₂' ↔
      (r₁ = r₂ ∧ s₁ = s₂) ∨ (r₁ + r₂ = p ∧ s₁ + s₂ = q) :=
  Quotient.eq (r := kacSetoid p q)

/-- A Kac index equals its flip in `KacLabel p q`. -/
@[simp] theorem mk_flip {p q : ℕ} (x : KacIndex p q) :
    (⟦x.flip⟧ : KacLabel p q) = ⟦x⟧ := by
  rw [mk'_eq_mk'_iff]; right
  have := x.r_lt; have := x.s_lt
  exact ⟨by dsimp [KacIndex.flip]; omega, by dsimp [KacIndex.flip]; omega⟩

/-- The vacuum primary label `I = |1, 1|` of `M(p, q)` when `2 ≤ p` and `2 ≤ q`. -/
@[expose] def vacuum (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) : KacLabel p q :=
  mk p q 1 1 le_rfl (by omega) le_rfl (by omega)

/-- Definitional unfolding of `KacLabel.vacuum`. -/
theorem vacuum_def (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    vacuum p q hp hq = mk p q 1 1 le_rfl (by omega) le_rfl (by omega) := rfl

private def IsCanonicalRep {p q : ℕ} (x : KacIndex p q) : Prop :=
  2 * x.r < p ∨ (2 * x.r = p ∧ 2 * x.s < q)

private instance instDecidablePredIsCanonicalRep (p q : ℕ) :
    DecidablePred (IsCanonicalRep (p := p) (q := q)) :=
  fun x ↦ inferInstanceAs (Decidable (2 * x.r < p ∨ (2 * x.r = p ∧ 2 * x.s < q)))

private lemma isCanonicalRep_flip_iff {p q : ℕ} (hcop : Nat.Coprime p q) (x : KacIndex p q) :
    IsCanonicalRep x.flip ↔ ¬ IsCanonicalRep x := by
  have hx : 2 * x.r = p → 2 * x.s ≠ q := by
    intro hr hs
    have h2 : 2 ∣ Nat.gcd p q := Nat.dvd_gcd ⟨x.r, by omega⟩ ⟨x.s, by omega⟩
    rw [hcop] at h2; omega
  have hrlt := x.r_lt
  have hslt := x.s_lt
  simp only [IsCanonicalRep, KacIndex.flip_r, KacIndex.flip_s]
  omega

/-- For coprime `p, q`, every sum over `KacIndex p q` is twice the sum over `KacLabel p q`. -/
theorem sum_kacIndex_eq_two_mul_sum_kacLabel {M : Type*} [AddCommMonoid M]
    {p q : ℕ} (hcop : Nat.Coprime p q) (f : KacLabel p q → M) :
    ∑ x : KacIndex p q, f ⟦x⟧ = 2 • ∑ a : KacLabel p q, f a := by
  classical
  have hcan_bij : ∑ x : {x : KacIndex p q // IsCanonicalRep x}, f ⟦x.1⟧ =
      ∑ a : KacLabel p q, f a := by
    refine Fintype.sum_bijective (fun x ↦ (⟦x.1⟧ : KacLabel p q)) ⟨?_, ?_⟩ _ _ fun _ ↦ rfl
    · intro x y h
      rw [mk'_eq_mk'_iff] at h
      have hx := x.2
      have hy := y.2
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (KacIndex.ext h1 h2)
      · exfalso
        have hx_lt := x.1.r_lt
        have hy_lt := x.1.s_lt
        have hfl : x.1.flip = y.1 :=
          KacIndex.ext (by simp [KacIndex.flip_r]; omega) (by simp [KacIndex.flip_s]; omega)
        have hcan := (isCanonicalRep_flip_iff hcop x.1).mp (hfl ▸ hy)
        exact hcan hx
    · intro a
      induction a using Quotient.ind with
      | _ x =>
        by_cases hx : IsCanonicalRep x
        · exact ⟨⟨x, hx⟩, rfl⟩
        · exact ⟨⟨x.flip, (isCanonicalRep_flip_iff hcop x).mpr hx⟩, mk_flip x⟩
  have hflip_bij : ∑ x : {x : KacIndex p q // ¬ IsCanonicalRep x}, f ⟦x.1⟧ =
      ∑ x : {x : KacIndex p q // IsCanonicalRep x}, f ⟦x.1⟧ := by
    refine Fintype.sum_bijective
        (fun x : {x : KacIndex p q // ¬ IsCanonicalRep x} ↦
          (⟨x.1.flip, (isCanonicalRep_flip_iff hcop x.1).mpr x.2⟩ :
            {y : KacIndex p q // IsCanonicalRep y}))
        ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩ _ _ fun x ↦ ?_
    · have hfl : x.1.flip = y.1.flip := congrArg Subtype.val h
      exact Subtype.ext (by simpa using congrArg KacIndex.flip hfl)
    · refine ⟨⟨y.1.flip, fun h ↦ ((isCanonicalRep_flip_iff hcop y.1).mp h) y.2⟩,
        Subtype.ext (KacIndex.flip_flip y.1)⟩
    · dsimp; exact congrArg f (mk_flip x.1).symm
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (p := IsCanonicalRep (p := p) (q := q)) (fun x ↦ f ⟦x⟧)
  rw [hcan_bij, hflip_bij, hcan_bij] at hsplit
  rw [← hsplit, two_nsmul]

/-- Cardinality of the minimal model Kac table `|M(p, q)| = (p - 1) (q - 1) / 2` for coprime
`p, q ≥ 1`. -/
theorem card_kacLabel {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    Fintype.card (KacLabel p q) = (p - 1) * (q - 1) / 2 := by
  have h := sum_kacIndex_eq_two_mul_sum_kacLabel (M := ℕ) hcop (fun _ ↦ 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    KacIndex.card hp hq] at h
  omega

end KacLabel

/-! ### 2. Conformal Weights and Bulk Scaling Dimensions -/

/-- Unquotiented BPZ conformal weight formula `((q r - p s)^2 - (p - q)^2) / (4 p q)`. -/
@[expose] def conformalWeightRaw (p q : ℕ) (r s : ℤ) : ℚ :=
  (((q : ℤ) * r - (p : ℤ) * s) ^ 2 - ((p : ℤ) - (q : ℤ)) ^ 2 : ℤ) / (4 * (p : ℚ) * (q : ℚ))

/-- Definitional formula for `conformalWeightRaw`. -/
theorem conformalWeightRaw_def (p q : ℕ) (r s : ℤ) :
    conformalWeightRaw p q r s =
      (((q : ℤ) * r - (p : ℤ) * s) ^ 2 - ((p : ℤ) - (q : ℤ)) ^ 2 : ℤ) /
        (4 * (p : ℚ) * (q : ℚ)) := rfl

private lemma conformalWeightRaw_flip (p q : ℕ) (r s : ℤ) :
    conformalWeightRaw p q (p - r) (q - s) = conformalWeightRaw p q r s := by
  simp only [conformalWeightRaw_def, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_natCast]
  ring

/-- The chiral conformal weight `h_{|r, s|}` of a primary field in `M(p, q)`. -/
@[expose] def conformalWeight {p q : ℕ} (a : KacLabel p q) : ℚ :=
  Quotient.liftOn a (fun x ↦ conformalWeightRaw p q x.r x.s) (by
    rintro x y (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, h2]
    · have hr : (x.r : ℤ) = (p : ℤ) - (y.r : ℤ) := by omega
      have hs : (x.s : ℤ) = (q : ℤ) - (y.s : ℤ) := by omega
      rw [hr, hs, conformalWeightRaw_flip])

/-- Evaluation of `conformalWeight` on `KacLabel.mk`. -/
@[simp] theorem conformalWeight_mk {p q r s : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r < p)
    (hs₁ : 1 ≤ s) (hs₂ : s < q) :
    conformalWeight (KacLabel.mk p q r s hr₁ hr₂ hs₁ hs₂) = conformalWeightRaw p q r s := rfl

/-- The vacuum primary `|1, 1|` has conformal weight `0`. -/
@[simp] theorem conformalWeight_vacuum (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    conformalWeight (KacLabel.vacuum p q hp hq) = 0 := by
  have hnum : (((q : ℤ) * 1 - (p : ℤ) * 1) ^ 2 - ((p : ℤ) - (q : ℤ)) ^ 2 : ℤ) = 0 := by ring
  rw [KacLabel.vacuum_def, conformalWeight_mk, conformalWeightRaw_def]
  simp only [Nat.cast_one]
  rw [hnum, Int.cast_zero, zero_div]

/-- In the unitary series `M(p, p + 1)` (`p ≥ 2`), every Kac primary has nonnegative conformal
weight `h_{|r, s|} ≥ 0`. -/
theorem conformalWeight_nonneg_unitary {p : ℕ} (a : KacLabel p (p + 1)) :
    0 ≤ conformalWeight a := by
  induction a using Quotient.ind with
  | _ x =>
    change 0 ≤ conformalWeightRaw p (p + 1) x.r x.s
    rw [conformalWeightRaw_def]
    have hne : ((p : ℤ) + 1) * (x.r : ℤ) - (p : ℤ) * (x.s : ℤ) ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ (x.r : ℤ) := ⟨(x.s : ℤ) - (x.r : ℤ), by linarith⟩
      have hpos : (0 : ℤ) < (x.r : ℤ) := by exact_mod_cast x.r_pos
      have hlt : (x.r : ℤ) < (p : ℤ) := by exact_mod_cast x.r_lt
      have := Int.le_of_dvd hpos hdvd
      omega
    have hsq : (1 : ℤ) ≤ (((p : ℤ) + 1) * (x.r : ℤ) - (p : ℤ) * (x.s : ℤ)) ^ 2 := by
      have := sq_pos_iff.mpr hne
      omega
    have hnum : (0 : ℚ) ≤
        ((((p + 1 : ℕ) : ℤ) * (x.r : ℤ) - (p : ℤ) * (x.s : ℤ)) ^ 2 -
          ((p : ℤ) - ((p + 1 : ℕ) : ℤ)) ^ 2 : ℤ) := by
      push_cast at hsq ⊢
      have hsq' : (1 : ℚ) ≤ (((p : ℚ) + 1) * (x.r : ℚ) - (p : ℚ) * (x.s : ℚ)) ^ 2 := by
        exact_mod_cast hsq
      linarith
    exact div_nonneg hnum (by positivity)

/-- The diagonal bulk scaling dimension `Δ_a = 2 h_a` of a primary field `Φ_a = φ_a ⊠ φ̄_a`. -/
@[expose] def bulkScalingDim {p q : ℕ} (a : KacLabel p q) : ℚ := 2 * conformalWeight a

/-- Definitional formula `bulkScalingDim a = 2 * conformalWeight a`. -/
theorem bulkScalingDim_def {p q : ℕ} (a : KacLabel p q) :
    bulkScalingDim a = 2 * conformalWeight a := rfl

/-- A diagonal bulk primary field is relevant (`Δ_a < 2`) iff `h_a < 1`. -/
theorem bulkScalingDim_lt_two_iff {p q : ℕ} (a : KacLabel p q) :
    bulkScalingDim a < 2 ↔ conformalWeight a < 1 := by
  rw [bulkScalingDim_def]; constructor <;> intro h <;> linarith

/-! ### 3. Modular S-Matrix, T-Matrix, and Normalized S-Matrix Ratios -/

/-- Unquotiented BPZ modular `S`-matrix entry
`-√(8 / (p q)) (-1)^(r₁ s₂ + r₂ s₁) sin(π q r₁ r₂ / p) sin(π p s₁ s₂ / q)`. -/
@[expose] noncomputable def sMatrixRaw (p q r₁ s₁ r₂ s₂ : ℕ) : ℝ :=
  -Real.sqrt (8 / ((p : ℝ) * (q : ℝ))) * (-1 : ℝ) ^ (r₁ * s₂ + r₂ * s₁) *
    Real.sin (Real.pi * (q : ℝ) * (r₁ : ℝ) * (r₂ : ℝ) / (p : ℝ)) *
    Real.sin (Real.pi * (p : ℝ) * (s₁ : ℝ) * (s₂ : ℝ) / (q : ℝ))

/-- Definitional unfolding of `sMatrixRaw`. -/
theorem sMatrixRaw_def (p q r₁ s₁ r₂ s₂ : ℕ) :
    sMatrixRaw p q r₁ s₁ r₂ s₂ =
      -Real.sqrt (8 / ((p : ℝ) * (q : ℝ))) * (-1 : ℝ) ^ (r₁ * s₂ + r₂ * s₁) *
        Real.sin (Real.pi * (q : ℝ) * (r₁ : ℝ) * (r₂ : ℝ) / (p : ℝ)) *
        Real.sin (Real.pi * (p : ℝ) * (s₁ : ℝ) * (s₂ : ℝ) / (q : ℝ)) := rfl

private lemma neg_one_pow_add_two_mul (a b : ℕ) :
    (-1 : ℝ) ^ (a + 2 * b) = (-1 : ℝ) ^ a := by
  rw [pow_add, pow_mul]; norm_num

private lemma sin_nat_mul_pi_sub (n : ℕ) (x : ℝ) :
    Real.sin ((n : ℝ) * Real.pi - x) = -(-1 : ℝ) ^ n * Real.sin x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℝ) * Real.pi - x = ((n : ℝ) * Real.pi - x) + Real.pi := by
      push_cast; ring
    rw [h, Real.sin_add_pi, ih, pow_succ]; ring

private lemma sMatrixRaw_flip_left {p q : ℕ} (x y : KacIndex p q) :
    sMatrixRaw p q (p - x.r) (q - x.s) y.r y.s = sMatrixRaw p q x.r x.s y.r y.s := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := x.r_pos; have := x.r_lt; omega)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := x.s_pos; have := x.s_lt; omega)
  simp only [sMatrixRaw_def]
  have hsin1 :
      Real.sin (Real.pi * (q : ℝ) * ((p - x.r : ℕ) : ℝ) * (y.r : ℝ) / (p : ℝ)) =
        -(-1 : ℝ) ^ (q * y.r) * Real.sin (Real.pi * (q : ℝ) * (x.r : ℝ) * (y.r : ℝ) / (p : ℝ)) := by
    rw [Nat.cast_sub x.r_lt.le]
    have harg : Real.pi * (q : ℝ) * ((p : ℝ) - (x.r : ℝ)) * (y.r : ℝ) / (p : ℝ) =
        ((q * y.r : ℕ) : ℝ) * Real.pi -
          Real.pi * (q : ℝ) * (x.r : ℝ) * (y.r : ℝ) / (p : ℝ) := by
      push_cast; field_simp [hp0]
    rw [harg, sin_nat_mul_pi_sub]
  have hsin2 :
      Real.sin (Real.pi * (p : ℝ) * ((q - x.s : ℕ) : ℝ) * (y.s : ℝ) / (q : ℝ)) =
        -(-1 : ℝ) ^ (p * y.s) * Real.sin (Real.pi * (p : ℝ) * (x.s : ℝ) * (y.s : ℝ) / (q : ℝ)) := by
    rw [Nat.cast_sub x.s_lt.le]
    have harg : Real.pi * (p : ℝ) * ((q : ℝ) - (x.s : ℝ)) * (y.s : ℝ) / (q : ℝ) =
        ((p * y.s : ℕ) : ℝ) * Real.pi -
          Real.pi * (p : ℝ) * (x.s : ℝ) * (y.s : ℝ) / (q : ℝ) := by
      push_cast; field_simp [hq0]
    rw [harg, sin_nat_mul_pi_sub]
  have hexp : (-1 : ℝ) ^ ((p - x.r) * y.s + y.r * (q - x.s)) *
      (-(-1 : ℝ) ^ (q * y.r)) * (-(-1 : ℝ) ^ (p * y.s)) =
      (-1 : ℝ) ^ (x.r * y.s + y.r * x.s) := by
    have hrx : (p - x.r) * y.s = p * y.s - x.r * y.s := Nat.sub_mul p x.r y.s
    have hsy : y.r * (q - x.s) = q * y.r - y.r * x.s := by rw [Nat.mul_sub, Nat.mul_comm y.r q]
    have hle1 : x.r * y.s ≤ p * y.s := Nat.mul_le_mul_right _ x.r_lt.le
    have hle2 : y.r * x.s ≤ q * y.r := by
      rw [Nat.mul_comm q y.r]; exact Nat.mul_le_mul_left _ x.s_lt.le
    calc (-1 : ℝ) ^ ((p - x.r) * y.s + y.r * (q - x.s)) *
          (-(-1 : ℝ) ^ (q * y.r)) * (-(-1 : ℝ) ^ (p * y.s))
        = (-1 : ℝ) ^ (((p - x.r) * y.s + y.r * (q - x.s)) + q * y.r + p * y.s) := by
          rw [pow_add, pow_add]; ring
      _ = (-1 : ℝ) ^ ((x.r * y.s + y.r * x.s) +
            2 * (p * y.s - x.r * y.s + (q * y.r - y.r * x.s))) := by
          congr 1; omega
      _ = (-1 : ℝ) ^ (x.r * y.s + y.r * x.s) := neg_one_pow_add_two_mul _ _
  rw [hsin1, hsin2]
  calc -Real.sqrt (8 / ((p : ℝ) * (q : ℝ))) * (-1 : ℝ) ^ ((p - x.r) * y.s + y.r * (q - x.s)) *
        (-(-1 : ℝ) ^ (q * y.r) * Real.sin (Real.pi * (q : ℝ) * (x.r : ℝ) * (y.r : ℝ) / (p : ℝ))) *
        (-(-1 : ℝ) ^ (p * y.s) * Real.sin (Real.pi * (p : ℝ) * (x.s : ℝ) * (y.s : ℝ) / (q : ℝ)))
      = -Real.sqrt (8 / ((p : ℝ) * (q : ℝ))) *
          ((-1 : ℝ) ^ ((p - x.r) * y.s + y.r * (q - x.s)) *
            (-(-1 : ℝ) ^ (q * y.r)) * (-(-1 : ℝ) ^ (p * y.s))) *
          Real.sin (Real.pi * (q : ℝ) * (x.r : ℝ) * (y.r : ℝ) / (p : ℝ)) *
          Real.sin (Real.pi * (p : ℝ) * (x.s : ℝ) * (y.s : ℝ) / (q : ℝ)) := by ring
    _ = _ := by rw [hexp]

private lemma sMatrixRaw_comm (p q r₁ s₁ r₂ s₂ : ℕ) :
    sMatrixRaw p q r₁ s₁ r₂ s₂ = sMatrixRaw p q r₂ s₂ r₁ s₁ := by
  simp only [sMatrixRaw_def]
  have he : r₁ * s₂ + r₂ * s₁ = r₂ * s₁ + r₁ * s₂ := add_comm _ _
  have hr : Real.pi * (q : ℝ) * (r₁ : ℝ) * (r₂ : ℝ) / (p : ℝ) =
      Real.pi * (q : ℝ) * (r₂ : ℝ) * (r₁ : ℝ) / (p : ℝ) := by ring
  have hs : Real.pi * (p : ℝ) * (s₁ : ℝ) * (s₂ : ℝ) / (q : ℝ) =
      Real.pi * (p : ℝ) * (s₂ : ℝ) * (s₁ : ℝ) / (q : ℝ) := by ring
  rw [he, hr, hs]

private lemma sMatrixRaw_flip_right {p q : ℕ} (x y : KacIndex p q) :
    sMatrixRaw p q x.r x.s (p - y.r) (q - y.s) = sMatrixRaw p q x.r x.s y.r y.s := by
  rw [sMatrixRaw_comm, sMatrixRaw_flip_left y x, sMatrixRaw_comm]

/-- The BPZ modular `S`-matrix `S_{a, b}` on Kac labels `KacLabel p q`. -/
@[expose] noncomputable def sMatrix {p q : ℕ} (a b : KacLabel p q) : ℝ :=
  Quotient.lift₂ (fun x y : KacIndex p q ↦ sMatrixRaw p q x.r x.s y.r y.s) (by
    rintro x₁ y₁ x₂ y₂ (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩) (⟨hy1, hy2⟩ | ⟨hy1, hy2⟩)
    · rw [hx1, hx2, hy1, hy2]
    · have := y₁.r_lt; have := y₂.r_lt; have := y₁.s_lt; have := y₂.s_lt
      have hyr : y₁.r = p - y₂.r := by omega
      have hys : y₁.s = q - y₂.s := by omega
      rw [hx1, hx2, hyr, hys, sMatrixRaw_flip_right x₂ y₂]
    · have := x₁.r_lt; have := x₂.r_lt; have := x₁.s_lt; have := x₂.s_lt
      have hxr : x₁.r = p - x₂.r := by omega
      have hxs : x₁.s = q - x₂.s := by omega
      rw [hxr, hxs, hy1, hy2, sMatrixRaw_flip_left x₂ y₂]
    · have := x₁.r_lt; have := x₂.r_lt; have := x₁.s_lt; have := x₂.s_lt
      have := y₁.r_lt; have := y₂.r_lt; have := y₁.s_lt; have := y₂.s_lt
      have hxr : x₁.r = p - x₂.r := by omega
      have hxs : x₁.s = q - x₂.s := by omega
      have hyr : y₁.r = p - y₂.r := by omega
      have hys : y₁.s = q - y₂.s := by omega
      rw [hxr, hxs, hyr, hys,
        sMatrixRaw_flip_left x₂ ⟨p - y₂.r, q - y₂.s, by omega, by have := y₂.r_pos; omega,
          by omega, by have := y₂.s_pos; omega⟩,
        sMatrixRaw_flip_right x₂ y₂]) a b

/-- Evaluation of `sMatrix` on explicit Kac labels `KacLabel.mk`. -/
@[simp] theorem sMatrix_mk {p q r₁ s₁ r₂ s₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₁' : r₁ < p)
    (hs₁ : 1 ≤ s₁) (hs₁' : s₁ < q) (hr₂ : 1 ≤ r₂) (hr₂' : r₂ < p)
    (hs₂ : 1 ≤ s₂) (hs₂' : s₂ < q) :
    sMatrix (KacLabel.mk p q r₁ s₁ hr₁ hr₁' hs₁ hs₁')
        (KacLabel.mk p q r₂ s₂ hr₂ hr₂' hs₂ hs₂') =
      sMatrixRaw p q r₁ s₁ r₂ s₂ := rfl

/-- Symmetry of the minimal model modular `S`-matrix: `S_{a, b} = S_{b, a}`. -/
theorem sMatrix_symm {p q : ℕ} (a b : KacLabel p q) : sMatrix a b = sMatrix b a := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y => exact sMatrixRaw_comm p q x.r x.s y.r y.s

private lemma sin_pi_coprime_mul_ne_zero {p q r : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p q)
    (hr₁ : 1 ≤ r) (hr₂ : r < p) :
    Real.sin (Real.pi * (q : ℝ) * (r : ℝ) / (p : ℝ)) ≠ 0 := by
  intro h0
  rw [Real.sin_eq_zero_iff] at h0
  rcases h0 with ⟨k, hk⟩
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmul : (q : ℝ) * (r : ℝ) = (k : ℝ) * (p : ℝ) := by
    apply mul_left_cancel₀ hpi
    calc Real.pi * ((q : ℝ) * (r : ℝ))
        = (Real.pi * (q : ℝ) * (r : ℝ) / (p : ℝ)) * (p : ℝ) := by field_simp [hpR]
      _ = ((k : ℝ) * Real.pi) * (p : ℝ) := by rw [← hk]
      _ = Real.pi * ((k : ℝ) * (p : ℝ)) := by ring
  have hZ : (q : ℤ) * (r : ℤ) = k * (p : ℤ) := by exact_mod_cast hmul
  have hdvdZ : (p : ℤ) ∣ (q : ℤ) * (r : ℤ) := ⟨k, by linarith⟩
  have hdvd : p ∣ q * r := Int.ofNat_dvd.mp hdvdZ
  have hpr : p ∣ r := hcop.dvd_of_dvd_mul_left hdvd
  have := Nat.le_of_dvd (by omega) hpr
  omega

/-- Every vacuum entry `S_{|1, 1|, a}` of the modular `S`-matrix is nonzero whenever `p, q ≥ 2`
are coprime. -/
theorem sMatrix_vacuum_ne_zero {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (a : KacLabel p q) :
    sMatrix (KacLabel.vacuum p q hp hq) a ≠ 0 := by
  induction a using Quotient.ind with
  | _ x =>
    change sMatrixRaw p q 1 1 x.r x.s ≠ 0
    rw [sMatrixRaw_def]
    have hsq : -Real.sqrt (8 / ((p : ℝ) * (q : ℝ))) ≠ 0 := by
      have h8 : 0 < 8 / ((p : ℝ) * (q : ℝ)) := by positivity
      linarith [Real.sqrt_pos.mpr h8]
    have hsin1 := sin_pi_coprime_mul_ne_zero hp hcop x.r_pos x.r_lt
    have hsin2 := sin_pi_coprime_mul_ne_zero hq hcop.symm x.s_pos x.s_lt
    simp only [Nat.cast_one, mul_one, one_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hsq (pow_ne_zero _ (by norm_num))) hsin1) hsin2

private lemma sum_cos_ico_eq {p : ℕ} (hp : 2 ≤ p) (m : ℤ) :
    ∑ t ∈ Finset.Ico 1 p, Real.cos (Real.pi * (m : ℝ) * (t : ℝ) / (p : ℝ)) =
      if (2 * (p : ℤ)) ∣ m then (p : ℝ) - 1
      else if Even m then -1
      else 0 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases h2p : (2 * (p : ℤ)) ∣ m
  · simp only [h2p, ↓reduceIte]
    rcases h2p with ⟨k, rfl⟩
    have hcos : ∀ t ∈ Finset.Ico 1 p,
        Real.cos (Real.pi * (((2 * (p : ℤ) * k : ℤ) : ℝ)) * (t : ℝ) / (p : ℝ)) = 1 := by
      intro t _
      have harg : Real.pi * (((2 * (p : ℤ) * k : ℤ) : ℝ)) * (t : ℝ) / (p : ℝ) =
          (((k * (t : ℤ) : ℤ) : ℝ)) * (2 * Real.pi) := by push_cast; field_simp [hp0]
      rw [harg, Real.cos_int_mul_two_pi]
    rw [Finset.sum_congr rfl hcos, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega), Nat.cast_one]
  · simp only [h2p, ↓reduceIte]
    by_cases heven : Even m
    · simp only [heven, ↓reduceIte]
      rcases heven with ⟨d, rfl⟩
      have hd_eq : (d + d : ℤ) = 2 * d := by omega
      set z : ℂ := Complex.exp (2 * Real.pi * (d : ℂ) / (p : ℂ) * Complex.I)
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hz_ne : z ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨n, hn⟩
        have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hdn : (d : ℂ) / (p : ℂ) = (n : ℂ) := mul_left_cancel₀ h2piI <| by
          calc (2 * (Real.pi : ℂ) * Complex.I) * ((d : ℂ) / (p : ℂ))
              = 2 * Real.pi * (d : ℂ) / (p : ℂ) * Complex.I := by ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
            _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
        have hdZ : d = n * (p : ℤ) := by exact_mod_cast (div_eq_iff hpC).mp hdn
        exact h2p ⟨n, by rw [hdZ]; ring⟩
      have hzp : z ^ p = 1 := by
        dsimp only [z]
        rw [← Complex.exp_nat_mul]
        have harg : (p : ℂ) * (2 * Real.pi * (d : ℂ) / (p : ℂ) * Complex.I) =
            (d : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hpC]
        rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I d
      have hre : (∑ t ∈ Finset.range p, z ^ t).re = 0 := by
        rw [geom_sum_eq hz_ne, hzp, sub_self, zero_div]; rfl
      rw [Complex.re_sum] at hre
      have hsum0 : ∑ t ∈ Finset.range p,
          Real.cos (Real.pi * ((d + d : ℤ) : ℝ) * (t : ℝ) / (p : ℝ)) = 0 := by
        rw [← hre]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp only [z]
        rw [← Complex.exp_nat_mul]
        have harg : (t : ℂ) * (2 * Real.pi * (d : ℂ) / (p : ℂ) * Complex.I) =
            (((Real.pi * ((d + d : ℤ) : ℝ) * (t : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_ofReal_mul_I_re]
      have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)] at hsum0
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero] at hsum0
      linarith
    · simp only [heven, ↓reduceIte]
      have hodd : Odd m := Int.not_even_iff_odd.mp heven
      rcases hodd with ⟨k, rfl⟩
      have hneg : ∀ t ∈ Finset.Ico 1 p,
          Real.cos (Real.pi * ((2 * k + 1 : ℤ) : ℝ) * ((p - t : ℕ) : ℝ) / (p : ℝ)) =
            -Real.cos (Real.pi * ((2 * k + 1 : ℤ) : ℝ) * (t : ℝ) / (p : ℝ)) := by
        intro t ht
        rw [Nat.cast_sub (Finset.mem_Ico.mp ht).2.le]
        have harg : Real.pi * ((2 * k + 1 : ℤ) : ℝ) * ((p : ℝ) - (t : ℝ)) / (p : ℝ) =
            ((2 * k + 1 : ℤ) : ℝ) * Real.pi -
              Real.pi * ((2 * k + 1 : ℤ) : ℝ) * (t : ℝ) / (p : ℝ) := by
          field_simp [hp0]
        rw [harg, Real.cos_sub]
        have hcos_odd : Real.cos (((2 * k + 1 : ℤ) : ℝ) * Real.pi) = -1 := by
          have h1 : (((2 * k + 1 : ℤ) : ℝ) * Real.pi) =
              ((k : ℝ) * (2 * Real.pi)) + Real.pi := by push_cast; ring
          rw [h1, Real.cos_add_pi, Real.cos_int_mul_two_pi]
        have hsin_odd : Real.sin (((2 * k + 1 : ℤ) : ℝ) * Real.pi) = 0 :=
          Real.sin_int_mul_pi (2 * k + 1)
        rw [hcos_odd, hsin_odd]; ring
      have hpair : ∑ t ∈ Finset.Ico 1 p,
          Real.cos (Real.pi * ((2 * k + 1 : ℤ) : ℝ) * (t : ℝ) / (p : ℝ)) =
          -(∑ t ∈ Finset.Ico 1 p,
            Real.cos (Real.pi * ((2 * k + 1 : ℤ) : ℝ) * (t : ℝ) / (p : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun t _ ↦ p - t) (fun t ht ↦ ?_) (fun a ha b hb h ↦ ?_)
          (fun t ht ↦ ?_) (fun t ht ↦ by linarith [hneg t ht])
        · rw [Finset.mem_Ico] at ht ⊢; omega
        · rw [Finset.mem_Ico] at ha hb; omega
        · rw [Finset.mem_Ico] at ht
          exact ⟨p - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      linarith

private lemma sum_sin_coprime_orthog {p q r₁ r₂ : ℕ} (hp : 2 ≤ p) (hcop : Nat.Coprime p q)
    (hr₁ : 1 ≤ r₁) (hr₁' : r₁ < p) (hr₂ : 1 ≤ r₂) (hr₂' : r₂ < p) (ε : ℕ) :
    ∑ t ∈ Finset.Ico 1 p, (-1 : ℝ) ^ (ε * t) *
        Real.sin (Real.pi * (q : ℝ) * (r₁ : ℝ) * (t : ℝ) / (p : ℝ)) *
        Real.sin (Real.pi * (q : ℝ) * (r₂ : ℝ) * (t : ℝ) / (p : ℝ)) =
      if r₁ = r₂ ∧ Even ε then (p : ℝ) / 2
      else if r₁ + r₂ = p ∧ Even (q + ε) then -(p : ℝ) / 2
      else 0 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let m₁ : ℤ := (q : ℤ) * ((r₁ : ℤ) - (r₂ : ℤ)) + (ε : ℤ) * (p : ℤ)
  let m₂ : ℤ := (q : ℤ) * ((r₁ : ℤ) + (r₂ : ℤ)) + (ε : ℤ) * (p : ℤ)
  have hrewrite :
      ∑ t ∈ Finset.Ico 1 p, (-1 : ℝ) ^ (ε * t) *
          Real.sin (Real.pi * (q : ℝ) * (r₁ : ℝ) * (t : ℝ) / (p : ℝ)) *
          Real.sin (Real.pi * (q : ℝ) * (r₂ : ℝ) * (t : ℝ) / (p : ℝ)) =
        (1 / 2 : ℝ) *
          ((∑ t ∈ Finset.Ico 1 p, Real.cos (Real.pi * (m₁ : ℝ) * (t : ℝ) / (p : ℝ))) -
            (∑ t ∈ Finset.Ico 1 p, Real.cos (Real.pi * (m₂ : ℝ) * (t : ℝ) / (p : ℝ)))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcos_eps : (-1 : ℝ) ^ (ε * t) = Real.cos (Real.pi * (ε : ℝ) * (t : ℝ)) := by
      have harg : Real.pi * (ε : ℝ) * (t : ℝ) = ((ε * t : ℕ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg, Real.cos_nat_mul_pi]
    have h1 : Real.pi * (m₁ : ℝ) * (t : ℝ) / (p : ℝ) =
        (Real.pi * (q : ℝ) * (r₁ : ℝ) * (t : ℝ) / (p : ℝ) -
          Real.pi * (q : ℝ) * (r₂ : ℝ) * (t : ℝ) / (p : ℝ)) +
          Real.pi * (ε : ℝ) * (t : ℝ) := by
      dsimp only [m₁]; push_cast; field_simp [hp0]
    have h2 : Real.pi * (m₂ : ℝ) * (t : ℝ) / (p : ℝ) =
        (Real.pi * (q : ℝ) * (r₁ : ℝ) * (t : ℝ) / (p : ℝ) +
          Real.pi * (q : ℝ) * (r₂ : ℝ) * (t : ℝ) / (p : ℝ)) +
          Real.pi * (ε : ℝ) * (t : ℝ) := by
      dsimp only [m₂]; push_cast; field_simp [hp0]
    have hsin_eps : Real.sin (Real.pi * (ε : ℝ) * (t : ℝ)) = 0 := by
      have harg : Real.pi * (ε : ℝ) * (t : ℝ) = ((ε * t : ℕ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg, Real.sin_nat_mul_pi]
    rw [h1, h2, Real.cos_add, Real.cos_add]
    simp only [hsin_eps, mul_zero, sub_zero, ← hcos_eps, Real.cos_sub, Real.cos_add]
    ring
  rw [hrewrite, sum_cos_ico_eq hp m₁, sum_cos_ico_eq hp m₂]
  have hdvd1 : (2 * (p : ℤ)) ∣ m₁ ↔ r₁ = r₂ ∧ Even ε := by
    constructor
    · rintro ⟨k, hk⟩
      have hdvdq : p ∣ q * Int.natAbs ((r₁ : ℤ) - (r₂ : ℤ)) := by
        have hZ : (p : ℤ) ∣ (q : ℤ) * ((r₁ : ℤ) - (r₂ : ℤ)) :=
          ⟨2 * k - (ε : ℤ), by linarith⟩
        have hZ' : p ∣ Int.natAbs ((q : ℤ) * ((r₁ : ℤ) - (r₂ : ℤ))) := Int.ofNat_dvd_left.mp hZ
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at hZ'
      have hpr := hcop.dvd_of_dvd_mul_left hdvdq
      have habs_lt : Int.natAbs ((r₁ : ℤ) - (r₂ : ℤ)) < p := by omega
      have heq : r₁ = r₂ := by
        have := Nat.eq_zero_of_dvd_of_lt hpr habs_lt
        omega
      subst heq
      have h2k : (ε : ℤ) * (p : ℤ) = (2 * (p : ℤ)) * k := by linarith
      have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
      have he2 : (ε : ℤ) = 2 * k := mul_right_cancel₀ hp_pos.ne' (by linarith)
      exact ⟨rfl, ⟨Int.natAbs k, by omega⟩⟩
    · rintro ⟨rfl, ⟨k, rfl⟩⟩
      exact ⟨k, by dsimp only [m₁]; push_cast; ring⟩
  have hdvd2 : (2 * (p : ℤ)) ∣ m₂ ↔ r₁ + r₂ = p ∧ Even (q + ε) := by
    constructor
    · rintro ⟨k, hk⟩
      have hdvdq : p ∣ q * (r₁ + r₂) := by
        have hZ : (p : ℤ) ∣ (q : ℤ) * ((r₁ : ℤ) + (r₂ : ℤ)) :=
          ⟨2 * k - (ε : ℤ), by linarith⟩
        exact Int.ofNat_dvd.mp (by simpa using hZ)
      have hpr := hcop.dvd_of_dvd_mul_left hdvdq
      have hsum_eq : r₁ + r₂ = p := by
        rcases hpr with ⟨t, ht⟩
        have ht1 : t = 1 := by nlinarith
        rw [ht1, mul_one] at ht
        exact ht
      have hqep : ((q + ε : ℕ) : ℤ) * (p : ℤ) = 2 * (p : ℤ) * k := by
        dsimp only [m₂] at hk
        have hsumZ : (r₁ : ℤ) + (r₂ : ℤ) = (p : ℤ) := by exact_mod_cast hsum_eq
        rw [hsumZ] at hk; push_cast; linarith
      have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
      have he2 : ((q + ε : ℕ) : ℤ) = 2 * k := mul_right_cancel₀ hp_pos.ne' (by linarith)
      exact ⟨hsum_eq, ⟨Int.natAbs k, by omega⟩⟩
    · rintro ⟨hsum, ⟨k, hk⟩⟩
      refine ⟨k, ?_⟩
      dsimp only [m₂]
      have hsumZ : (r₁ : ℤ) + (r₂ : ℤ) = (p : ℤ) := by exact_mod_cast hsum
      have hkZ : (q : ℤ) + (ε : ℤ) = 2 * (k : ℤ) := by
        exact_mod_cast (by omega : q + ε = 2 * k)
      rw [hsumZ]
      linear_combination hkZ * (p : ℤ)
  have hdisj : ¬ ((r₁ = r₂ ∧ Even ε) ∧ (r₁ + r₂ = p ∧ Even (q + ε))) := by
    rintro ⟨⟨rfl, he⟩, ⟨hsum, hqe⟩⟩
    have h2p : 2 ∣ p := ⟨r₁, by omega⟩
    have h2q : 2 ∣ q := by rcases he with ⟨a, ha⟩; rcases hqe with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
    have h2g : 2 ∣ Nat.gcd p q := Nat.dvd_gcd h2p h2q
    rw [hcop] at h2g; omega
  have hparity : Even m₁ ↔ Even m₂ := by
    have hdiff : m₂ = m₁ + 2 * ((q : ℤ) * (r₂ : ℤ)) := by dsimp only [m₁, m₂]; ring
    rw [hdiff]
    constructor <;> rintro ⟨k, hk⟩
    · exact ⟨k + (q : ℤ) * (r₂ : ℤ), by omega⟩
    · exact ⟨k - (q : ℤ) * (r₂ : ℤ), by omega⟩
  by_cases h1 : r₁ = r₂ ∧ Even ε
  · have h2 : ¬ (r₁ + r₂ = p ∧ Even (q + ε)) := fun h ↦ hdisj ⟨h1, h⟩
    have hm1 : (2 * (p : ℤ)) ∣ m₁ := hdvd1.mpr h1
    have hm2 : ¬ ((2 * (p : ℤ)) ∣ m₂) := mt hdvd2.mp h2
    have hev1 : Even m₁ := by rcases hm1 with ⟨k, hk⟩; exact ⟨(p : ℤ) * k, by linarith⟩
    have hev2 : Even m₂ := hparity.mp hev1
    simp [hm1, hm2, hev2, h1]; ring
  · by_cases h2 : r₁ + r₂ = p ∧ Even (q + ε)
    · have hm1 : ¬ ((2 * (p : ℤ)) ∣ m₁) := mt hdvd1.mp h1
      have hm2 : (2 * (p : ℤ)) ∣ m₂ := hdvd2.mpr h2
      have hev2 : Even m₂ := by rcases hm2 with ⟨k, hk⟩; exact ⟨(p : ℤ) * k, by linarith⟩
      have hev1 : Even m₁ := hparity.mpr hev2
      simp [hm1, hm2, hev1, h1, h2]; ring
    · have hm1 : ¬ ((2 * (p : ℤ)) ∣ m₁) := mt hdvd1.mp h1
      have hm2 : ¬ ((2 * (p : ℤ)) ∣ m₂) := mt hdvd2.mp h2
      simp only [hm1, hm2, h1, h2, ↓reduceIte]
      by_cases hev1 : Even m₁
      · simp only [hev1, hparity.mp hev1, ↓reduceIte]; ring
      · simp only [hev1, mt hparity.mpr hev1, ↓reduceIte]; ring

/-- Exact orthogonality of the minimal model modular `S`-matrix (`S^2 = I`):
`∑ d, S_{a, d} * S_{b, d} = if a = b then 1 else 0` for all coprime `p, q ≥ 2`. -/
theorem sMatrix_orthog {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (a b : KacLabel p q) :
    ∑ d : KacLabel p q, sMatrix a d * sMatrix b d = if a = b then 1 else 0 := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdouble := KacLabel.sum_kacIndex_eq_two_mul_sum_kacLabel (M := ℝ) hcop
        (fun d ↦ sMatrix ⟦x⟧ d * sMatrix ⟦y⟧ d)
      rw [nsmul_eq_mul, Nat.cast_ofNat] at hdouble
      have hprod :
          ∑ z : KacIndex p q, sMatrixRaw p q x.r x.s z.r z.s * sMatrixRaw p q y.r y.s z.r z.s =
          (8 / ((p : ℝ) * (q : ℝ))) *
            (∑ r ∈ Finset.Ico 1 p, (-1 : ℝ) ^ ((x.s + y.s) * r) *
              Real.sin (Real.pi * (q : ℝ) * (x.r : ℝ) * (r : ℝ) / (p : ℝ)) *
              Real.sin (Real.pi * (q : ℝ) * (y.r : ℝ) * (r : ℝ) / (p : ℝ))) *
            (∑ s ∈ Finset.Ico 1 q, (-1 : ℝ) ^ ((x.r + y.r) * s) *
              Real.sin (Real.pi * (p : ℝ) * (x.s : ℝ) * (s : ℝ) / (q : ℝ)) *
              Real.sin (Real.pi * (p : ℝ) * (y.s : ℝ) * (s : ℝ) / (q : ℝ))) := by
        have hsqrt : Real.sqrt (8 / ((p : ℝ) * (q : ℝ))) * Real.sqrt (8 / ((p : ℝ) * (q : ℝ))) =
            8 / ((p : ℝ) * (q : ℝ)) := Real.mul_self_sqrt (by positivity)
        have hbij : ∑ z : KacIndex p q,
            sMatrixRaw p q x.r x.s z.r z.s * sMatrixRaw p q y.r y.s z.r z.s =
            ∑ rs ∈ Finset.Ico 1 p ×ˢ Finset.Ico 1 q,
              sMatrixRaw p q x.r x.s rs.1 rs.2 * sMatrixRaw p q y.r y.s rs.1 rs.2 := by
          refine Finset.sum_bij (fun z _ ↦ (z.r, z.s)) (fun z _ ↦ ?_) (fun z₁ _ z₂ _ h ↦ ?_)
            (fun rs hrs ↦ ?_) (fun _ _ ↦ rfl)
          · exact Finset.mem_product.mpr
              ⟨Finset.mem_Ico.mpr ⟨z.r_pos, z.r_lt⟩, Finset.mem_Ico.mpr ⟨z.s_pos, z.s_lt⟩⟩
          · exact KacIndex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
          · rcases Finset.mem_product.mp hrs with ⟨hr, hs⟩
            rw [Finset.mem_Ico] at hr hs
            exact ⟨⟨rs.1, rs.2, hr.1, hr.2, hs.1, hs.2⟩, Finset.mem_univ _, rfl⟩
        rw [hbij, Finset.sum_product]
        calc ∑ r ∈ Finset.Ico 1 p, ∑ s ∈ Finset.Ico 1 q,
              sMatrixRaw p q x.r x.s r s * sMatrixRaw p q y.r y.s r s
            = ∑ r ∈ Finset.Ico 1 p, ∑ s ∈ Finset.Ico 1 q,
                (8 / ((p : ℝ) * (q : ℝ))) *
                  ((-1 : ℝ) ^ ((x.s + y.s) * r) *
                    Real.sin (Real.pi * (q : ℝ) * (x.r : ℝ) * (r : ℝ) / (p : ℝ)) *
                    Real.sin (Real.pi * (q : ℝ) * (y.r : ℝ) * (r : ℝ) / (p : ℝ))) *
                  ((-1 : ℝ) ^ ((x.r + y.r) * s) *
                    Real.sin (Real.pi * (p : ℝ) * (x.s : ℝ) * (s : ℝ) / (q : ℝ)) *
                    Real.sin (Real.pi * (p : ℝ) * (y.s : ℝ) * (s : ℝ) / (q : ℝ))) := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
              simp only [sMatrixRaw_def]
              have hpow : (-1 : ℝ) ^ (x.r * s + r * x.s) * (-1 : ℝ) ^ (y.r * s + r * y.s) =
                  (-1 : ℝ) ^ ((x.s + y.s) * r) * (-1 : ℝ) ^ ((x.r + y.r) * s) := by
                rw [← pow_add, ← pow_add]
                congr 1; ring
              calc -Real.sqrt (8 / ((p : ℝ) * (q : ℝ))) * (-1 : ℝ) ^ (x.r * s + r * x.s) *
                    Real.sin (Real.pi * (q : ℝ) * (x.r : ℝ) * (r : ℝ) / (p : ℝ)) *
                    Real.sin (Real.pi * (p : ℝ) * (x.s : ℝ) * (s : ℝ) / (q : ℝ)) *
                    (-Real.sqrt (8 / ((p : ℝ) * (q : ℝ))) * (-1 : ℝ) ^ (y.r * s + r * y.s) *
                    Real.sin (Real.pi * (q : ℝ) * (y.r : ℝ) * (r : ℝ) / (p : ℝ)) *
                    Real.sin (Real.pi * (p : ℝ) * (y.s : ℝ) * (s : ℝ) / (q : ℝ)))
                  = (Real.sqrt (8 / ((p : ℝ) * (q : ℝ))) *
                      Real.sqrt (8 / ((p : ℝ) * (q : ℝ)))) *
                    ((-1 : ℝ) ^ (x.r * s + r * x.s) * (-1 : ℝ) ^ (y.r * s + r * y.s)) *
                    Real.sin (Real.pi * (q : ℝ) * (x.r : ℝ) * (r : ℝ) / (p : ℝ)) *
                    Real.sin (Real.pi * (q : ℝ) * (y.r : ℝ) * (r : ℝ) / (p : ℝ)) *
                    Real.sin (Real.pi * (p : ℝ) * (x.s : ℝ) * (s : ℝ) / (q : ℝ)) *
                    Real.sin (Real.pi * (p : ℝ) * (y.s : ℝ) * (s : ℝ) / (q : ℝ)) := by ring
                _ = _ := by rw [hsqrt, hpow]; ring
          _ = (8 / ((p : ℝ) * (q : ℝ))) *
                ((∑ r ∈ Finset.Ico 1 p, (-1 : ℝ) ^ ((x.s + y.s) * r) *
                  Real.sin (Real.pi * (q : ℝ) * (x.r : ℝ) * (r : ℝ) / (p : ℝ)) *
                  Real.sin (Real.pi * (q : ℝ) * (y.r : ℝ) * (r : ℝ) / (p : ℝ))) *
                (∑ s ∈ Finset.Ico 1 q, (-1 : ℝ) ^ ((x.r + y.r) * s) *
                  Real.sin (Real.pi * (p : ℝ) * (x.s : ℝ) * (s : ℝ) / (q : ℝ)) *
                  Real.sin (Real.pi * (p : ℝ) * (y.s : ℝ) * (s : ℝ) / (q : ℝ)))) := by
              rw [Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ by ring
          _ = (8 / ((p : ℝ) * (q : ℝ))) *
                (∑ r ∈ Finset.Ico 1 p, (-1 : ℝ) ^ ((x.s + y.s) * r) *
                  Real.sin (Real.pi * (q : ℝ) * (x.r : ℝ) * (r : ℝ) / (p : ℝ)) *
                  Real.sin (Real.pi * (q : ℝ) * (y.r : ℝ) * (r : ℝ) / (p : ℝ))) *
                (∑ s ∈ Finset.Ico 1 q, (-1 : ℝ) ^ ((x.r + y.r) * s) *
                  Real.sin (Real.pi * (p : ℝ) * (x.s : ℝ) * (s : ℝ) / (q : ℝ)) *
                  Real.sin (Real.pi * (p : ℝ) * (y.s : ℝ) * (s : ℝ) / (q : ℝ))) := by ring
      rw [sum_sin_coprime_orthog hp hcop x.r_pos x.r_lt y.r_pos y.r_lt,
        sum_sin_coprime_orthog hq hcop.symm x.s_pos x.s_lt y.s_pos y.s_lt] at hprod
      have hcross1 :
          ¬ ((x.r = y.r ∧ Even (x.s + y.s)) ∧ (x.s + y.s = q ∧ Even (p + (x.r + y.r)))) := by
        rintro ⟨⟨hr_eq, hs⟩, ⟨hsq, hp'⟩⟩
        have h2p : 2 ∣ p := by rcases hp' with ⟨k, hk⟩; exact ⟨k - x.r, by omega⟩
        have h2q : 2 ∣ q := by rcases hs with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have h2g : 2 ∣ Nat.gcd p q := Nat.dvd_gcd h2p h2q
        rw [hcop] at h2g; omega
      have hcross2 :
          ¬ ((x.r + y.r = p ∧ Even (q + (x.s + y.s))) ∧ (x.s = y.s ∧ Even (x.r + y.r))) := by
        rintro ⟨⟨hrp, hq'⟩, ⟨hs_eq, hr⟩⟩
        have h2p : 2 ∣ p := by rcases hr with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have h2q : 2 ∣ q := by rcases hq' with ⟨k, hk⟩; exact ⟨k - x.s, by omega⟩
        have h2g : 2 ∣ Nat.gcd p q := Nat.dvd_gcd h2p h2q
        rw [hcop] at h2g; omega
      have hsum_eq : ∑ z : KacIndex p q,
          sMatrixRaw p q x.r x.s z.r z.s * sMatrixRaw p q y.r y.s z.r z.s =
          if (⟦x⟧ : KacLabel p q) = ⟦y⟧ then 2 else 0 := by
        rw [hprod]
        by_cases hxy1 : x.r = y.r ∧ x.s = y.s
        · have hlbl : (⟦x⟧ : KacLabel p q) = ⟦y⟧ :=
            (KacLabel.mk'_eq_mk'_iff x y).mpr (Or.inl hxy1)
          have he1 : x.r = y.r ∧ Even (x.s + y.s) :=
            ⟨hxy1.1, ⟨x.s, by rw [hxy1.2]⟩⟩
          have he2 : x.s = y.s ∧ Even (x.r + y.r) :=
            ⟨hxy1.2, ⟨x.r, by rw [hxy1.1]⟩⟩
          simp only [eq_true hlbl, eq_true he1, eq_true he2, ite_true]
          field_simp [hp0, hq0]; norm_num
        · by_cases hxy2 : x.r + y.r = p ∧ x.s + y.s = q
          · have hlbl : (⟦x⟧ : KacLabel p q) = ⟦y⟧ :=
              (KacLabel.mk'_eq_mk'_iff x y).mpr (Or.inr hxy2)
            have hne1 : ¬ (x.r = y.r ∧ Even (x.s + y.s)) := fun h ↦ by
              have h2p : 2 ∣ p := ⟨x.r, by omega⟩
              have h2q : 2 ∣ q := by rcases h.2 with ⟨k, hk⟩; exact ⟨k, by omega⟩
              have h2g : 2 ∣ Nat.gcd p q := Nat.dvd_gcd h2p h2q
              rw [hcop] at h2g; omega
            have hne2 : ¬ (x.s = y.s ∧ Even (x.r + y.r)) := fun h ↦ by
              have h2q : 2 ∣ q := ⟨x.s, by omega⟩
              have h2p : 2 ∣ p := by rcases h.2 with ⟨k, hk⟩; exact ⟨k, by omega⟩
              have h2g : 2 ∣ Nat.gcd p q := Nat.dvd_gcd h2p h2q
              rw [hcop] at h2g; omega
            have he1 : x.r + y.r = p ∧ Even (q + (x.s + y.s)) := ⟨hxy2.1, ⟨q, by omega⟩⟩
            have he2 : x.s + y.s = q ∧ Even (p + (x.r + y.r)) := ⟨hxy2.2, ⟨p, by omega⟩⟩
            simp only [eq_true hlbl, eq_false hne1, eq_true he1, eq_false hne2, eq_true he2,
              ite_true, ite_false]
            field_simp [hp0, hq0]; norm_num
          · have hnlbl : ¬ ((⟦x⟧ : KacLabel p q) = ⟦y⟧) := by
              rw [KacLabel.mk'_eq_mk'_iff]; tauto
            simp only [eq_false hnlbl, ite_false]
            split_ifs with hA1 hA2 hA3 hA4 hA5 hA6 hA7
            · exfalso; exact hxy1 ⟨hA1.1, hA2.1⟩
            · exfalso; exact hcross1 ⟨hA1, hA3⟩
            · simp
            · exfalso; exact hcross2 ⟨hA4, hA5⟩
            · exfalso; exact hxy2 ⟨hA4.1, hA6.1⟩
            · simp
            · simp
            · simp
            · simp
      have hlhs :
          ∑ z : KacIndex p q, sMatrixRaw p q x.r x.s z.r z.s * sMatrixRaw p q y.r y.s z.r z.s =
          ∑ z : KacIndex p q, sMatrix ⟦x⟧ ⟦z⟧ * sMatrix ⟦y⟧ ⟦z⟧ := rfl
      rw [hlhs, hdouble] at hsum_eq
      linarith [show (2 : ℝ) * ∑ d : KacLabel p q, sMatrix ⟦x⟧ d * sMatrix ⟦y⟧ d =
          if (⟦x⟧ : KacLabel p q) = ⟦y⟧ then 2 else 0 from hsum_eq,
        apply_ite (fun t : ℝ ↦ t / 2) ((⟦x⟧ : KacLabel p q) = ⟦y⟧) 2 0]

/-- The modular `T`-matrix eigenvalue `exp(2 π i (h_a - c / 24))` on `KacLabel p q`. -/
@[expose] noncomputable def tMatrix {p q : ℕ} (a : KacLabel p q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((conformalWeight a - centralCharge p q / 24 : ℚ) : ℂ))

/-- Definitional formula for `tMatrix`. -/
theorem tMatrix_def {p q : ℕ} (a : KacLabel p q) :
    tMatrix a =
      Complex.exp (2 * Real.pi * Complex.I *
        ((conformalWeight a - centralCharge p q / 24 : ℚ) : ℂ)) := rfl

/-- Every modular `T`-matrix entry has unit norm. -/
@[simp] theorem norm_tMatrix {p q : ℕ} (a : KacLabel p q) : ‖tMatrix a‖ = 1 := by
  rw [tMatrix_def]
  have harg : 2 * (Real.pi : ℂ) * Complex.I *
      ((conformalWeight a - centralCharge p q / 24 : ℚ) : ℂ) =
      ((2 * Real.pi * ((conformalWeight a - centralCharge p q / 24 : ℚ) : ℝ) : ℝ) : ℂ) *
        Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- The normalized modular `S`-matrix ratio `S_{α, a} / S_{I, a}` on `KacLabel p q`. -/
@[expose] noncomputable def sMatrixRatio {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (α a : KacLabel p q) :
    ℝ :=
  sMatrix α a / sMatrix (KacLabel.vacuum p q hp hq) a

/-- Definitional formula for `sMatrixRatio`. -/
theorem sMatrixRatio_def {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (α a : KacLabel p q) :
    sMatrixRatio hp hq α a = sMatrix α a / sMatrix (KacLabel.vacuum p q hp hq) a := rfl

/-- Explicit cosine formula for `sMatrixRatio |1, 2| |r, s|` in any coprime minimal model
`M(p, q)` (`2 ≤ p`, `3 ≤ q`). -/
theorem sMatrixRatio_one_two {p q r s : ℕ} (hp : 2 ≤ p) (hq : 3 ≤ q) (hcop : Nat.Coprime p q)
    (hr₁ : 1 ≤ r) (hr₂ : r < p) (hs₁ : 1 ≤ s) (hs₂ : s < q) :
    sMatrixRatio hp (by omega) (KacLabel.mk p q 1 2 le_rfl (by omega) (by omega) (by omega))
        (KacLabel.mk p q r s hr₁ hr₂ hs₁ hs₂) =
      2 * (-1 : ℝ) ^ r * Real.cos (Real.pi * (p : ℝ) * (s : ℝ) / (q : ℝ)) := by
  rw [sMatrixRatio_def, KacLabel.vacuum_def, sMatrix_mk, sMatrix_mk, sMatrixRaw_def, sMatrixRaw_def]
  have hsq : -Real.sqrt (8 / ((p : ℝ) * (q : ℝ))) ≠ 0 := by
    have h8 : 0 < 8 / ((p : ℝ) * (q : ℝ)) := by positivity
    linarith [Real.sqrt_pos.mpr h8]
  have hsin1 : Real.sin (Real.pi * (q : ℝ) * (1 : ℝ) * (r : ℝ) / (p : ℝ)) ≠ 0 := by
    simpa [mul_one] using sin_pi_coprime_mul_ne_zero hp hcop hr₁ hr₂
  have hsin2 : Real.sin (Real.pi * (p : ℝ) * (1 : ℝ) * (s : ℝ) / (q : ℝ)) ≠ 0 := by
    simpa [mul_one] using sin_pi_coprime_mul_ne_zero (by omega) hcop.symm hs₁ hs₂
  have h2sin : Real.sin (Real.pi * (p : ℝ) * (2 : ℕ) * (s : ℝ) / (q : ℝ)) =
      2 * Real.sin (Real.pi * (p : ℝ) * (1 : ℕ) * (s : ℝ) / (q : ℝ)) *
        Real.cos (Real.pi * (p : ℝ) * (s : ℝ) / (q : ℝ)) := by
    have harg : Real.pi * (p : ℝ) * (2 : ℕ) * (s : ℝ) / (q : ℝ) =
        2 * (Real.pi * (p : ℝ) * (s : ℝ) / (q : ℝ)) := by push_cast; ring
    have harg1 : Real.pi * (p : ℝ) * (1 : ℕ) * (s : ℝ) / (q : ℝ) =
        Real.pi * (p : ℝ) * (s : ℝ) / (q : ℝ) := by push_cast; ring
    rw [harg, harg1, Real.sin_two_mul]
  have hpow : (-1 : ℝ) ^ (1 * s + r * 2) = (-1 : ℝ) ^ r * (-1 : ℝ) ^ (1 * s + r * 1) := by
    rw [← pow_add]; congr 1; omega
  rw [h2sin, hpow]
  simp only [Nat.cast_one, mul_one, one_mul] at hsin1 hsin2 ⊢
  generalize Real.sin (Real.pi * (q : ℝ) * (r : ℝ) / (p : ℝ)) = S₁ at hsin1 ⊢
  generalize Real.sin (Real.pi * (p : ℝ) * (s : ℝ) / (q : ℝ)) = S₂ at hsin2 ⊢
  field_simp [hsq, hsin1, hsin2]

/-- In the unitary minimal model `M(p - 1, p)` (`3 ≤ p`),
`sMatrixRatio |1, 2| |r, s| = 2 (-1)^(r + s) cos(π s / p)`. -/
theorem sMatrixRatio_one_two_unitary {p r s : ℕ} (hp : 3 ≤ p)
    (hr₁ : 1 ≤ r) (hr₂ : r < p - 1) (hs₁ : 1 ≤ s) (hs₂ : s < p) :
    sMatrixRatio (by omega) (by omega)
        (KacLabel.mk (p - 1) p 1 2 le_rfl (by omega) (by omega) (by omega))
        (KacLabel.mk (p - 1) p r s hr₁ hr₂ hs₁ hs₂) =
      2 * (-1 : ℝ) ^ (r + s) * Real.cos (Real.pi * (s : ℝ) / (p : ℝ)) := by
  have hcop : Nat.Coprime (p - 1) p := by
    have : p = (p - 1) + 1 := by omega
    conv_rhs => rw [this]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  rw [sMatrixRatio_one_two (by omega) hp hcop hr₁ hr₂ hs₁ hs₂]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : Real.pi * ((p - 1 : ℕ) : ℝ) * (s : ℝ) / (p : ℝ) =
      ((s : ℕ) : ℝ) * Real.pi - Real.pi * (s : ℝ) / (p : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; field_simp [hp0]
  rw [harg]
  have hcos : Real.cos (((s : ℕ) : ℝ) * Real.pi - Real.pi * (s : ℝ) / (p : ℝ)) =
      (-1 : ℝ) ^ s * Real.cos (Real.pi * (s : ℝ) / (p : ℝ)) := by
    rw [Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
  rw [hcos, pow_add]; ring

/-! ### 4. WZW, GKO, and Blumenhagen--Flohr--Kliem Coset Central Charges -/

/-- Central charge of the affine `SU(N)` level-`k` WZW model: `k (N^2 - 1) / (k + N)`. -/
@[expose] def wzwSuNCentralCharge (N k : ℕ) : ℚ :=
  (k : ℚ) * ((N : ℚ) ^ 2 - 1) / ((k : ℚ) + (N : ℚ))

/-- Definitional formula for `wzwSuNCentralCharge`. -/
theorem wzwSuNCentralCharge_def (N k : ℕ) :
    wzwSuNCentralCharge N k = (k : ℚ) * ((N : ℚ) ^ 2 - 1) / ((k : ℚ) + (N : ℚ)) := rfl

/-- Central charge of the Goddard--Kent--Olive (GKO) coset
`(SU(2)_{p - 2} ⊗ SU(2)_1) / SU(2)_{p - 1}` for `M(p, p + 1)`. -/
@[expose] def gkoCosetCentralCharge (p : ℕ) : ℚ :=
  wzwSuNCentralCharge 2 (p - 2) + wzwSuNCentralCharge 2 1 - wzwSuNCentralCharge 2 (p - 1)

/-- Central charge of the Blumenhagen--Flohr--Kliem coset
`SU(p - 1)_2 / (U(1)_{p - 2} ⊗ SU(p - 2)_2)` for `M(p, p + 1)`. -/
@[expose] def bfkCosetCentralCharge (p : ℕ) : ℚ :=
  wzwSuNCentralCharge (p - 1) 2 - 1 - wzwSuNCentralCharge (p - 2) 2

/-- GKO coset central charge identity: for every `p ≥ 3`,
`c(SU(2)_{p-2} ⊗ SU(2)_1 / SU(2)_{p-1}) = c(M(p, p + 1))`. -/
theorem gkoCosetCentralCharge_eq_centralCharge {p : ℕ} (hp : 3 ≤ p) :
    gkoCosetCentralCharge p = centralCharge p (p + 1) := by
  simp only [gkoCosetCentralCharge, wzwSuNCentralCharge_def, centralCharge_succ]
  rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_sub (by omega : 1 ≤ p)]
  push_cast
  have h2 : ((p : ℚ) - 2) + 2 = (p : ℚ) := by ring
  have h1 : ((p : ℚ) - 1) + 2 = (p : ℚ) + 1 := by ring
  rw [h2, h1]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp10 : ((p : ℚ) + 1) ≠ 0 := by exact_mod_cast (by omega : p + 1 ≠ 0)
  field_simp [hp0, hp10]; ring

/-- Blumenhagen--Flohr--Kliem coset central charge identity: for every `p ≥ 3`,
`c(SU(p-1)_2 / (U(1)_{p-2} ⊗ SU(p-2)_2)) = c(M(p, p + 1))`. -/
theorem bfkCosetCentralCharge_eq_centralCharge {p : ℕ} (hp : 3 ≤ p) :
    bfkCosetCentralCharge p = centralCharge p (p + 1) := by
  simp only [bfkCosetCentralCharge, wzwSuNCentralCharge_def, centralCharge_succ]
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 2 ≤ p)]
  push_cast
  have h1 : 2 + ((p : ℚ) - 1) = (p : ℚ) + 1 := by ring
  have h2 : 2 + ((p : ℚ) - 2) = (p : ℚ) := by ring
  rw [h1, h2]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp10 : ((p : ℚ) + 1) ≠ 0 := by exact_mod_cast (by omega : p + 1 ≠ 0)
  field_simp [hp0, hp10]; ring

/-- Coupled GKO coset central charge identity (`p ≥ 4`):
`c((SU(2)_{p-3} ⊗ SU(2)_1 ⊗ SU(2)_1) / SU(2)_{p-1}) = c(p, p + 1) + c(p - 1, p)`. -/
theorem coupledGkoCosetCentralCharge_eq_add {p : ℕ} (hp : 4 ≤ p) :
    wzwSuNCentralCharge 2 (p - 3) + wzwSuNCentralCharge 2 1 + wzwSuNCentralCharge 2 1 -
        wzwSuNCentralCharge 2 (p - 1) =
      centralCharge p (p + 1) + centralCharge (p - 1) p := by
  simp only [wzwSuNCentralCharge_def, centralCharge_def]
  rw [Nat.cast_sub (by omega : 3 ≤ p), Nat.cast_sub (by omega : 1 ≤ p)]
  push_cast
  have h3 : ((p : ℚ) - 3) + 2 = (p : ℚ) - 1 := by ring
  have h1 : ((p : ℚ) - 1) + 2 = (p : ℚ) + 1 := by ring
  rw [h3, h1]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : ((p : ℚ) - 1) ≠ 0 := by
    have : (4 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hp10 : ((p : ℚ) + 1) ≠ 0 := by exact_mod_cast (by omega : p + 1 ≠ 0)
  field_simp [hp0, hp1, hp10]; ring

/-- Coupled Blumenhagen--Flohr--Kliem / GKO coset central charge identity (`p ≥ 4`):
`c((SU(p-1)_2 ⊗ SU(2)_{p-3} ⊗ SU(2)_1) / (SU(2)_{p-2} ⊗ U(1)_{p-2} ⊗ SU(p-2)_2)) =
c(p, p + 1) + c(p - 1, p)`. -/
theorem coupledBfkCosetCentralCharge_eq_add {p : ℕ} (hp : 4 ≤ p) :
    wzwSuNCentralCharge (p - 1) 2 + wzwSuNCentralCharge 2 (p - 3) + wzwSuNCentralCharge 2 1 -
        (wzwSuNCentralCharge 2 (p - 2) + 1 + wzwSuNCentralCharge (p - 2) 2) =
      centralCharge p (p + 1) + centralCharge (p - 1) p := by
  simp only [wzwSuNCentralCharge_def, centralCharge_def]
  rw [Nat.cast_sub (by omega : 3 ≤ p), Nat.cast_sub (by omega : 2 ≤ p),
    Nat.cast_sub (by omega : 1 ≤ p)]
  push_cast
  have h1 : 2 + ((p : ℚ) - 1) = (p : ℚ) + 1 := by ring
  have h3 : ((p : ℚ) - 3) + 2 = (p : ℚ) - 1 := by ring
  have h2a : ((p : ℚ) - 2) + 2 = (p : ℚ) := by ring
  have h2b : 2 + ((p : ℚ) - 2) = (p : ℚ) := by ring
  rw [h1, h3, h2a, h2b]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : ((p : ℚ) - 1) ≠ 0 := by
    have : (4 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hp10 : ((p : ℚ) + 1) ≠ 0 := by exact_mod_cast (by omega : p + 1 ≠ 0)
  field_simp [hp0, hp1, hp10]; ring

end LieAlgebra.Virasoro.MinimalModel
