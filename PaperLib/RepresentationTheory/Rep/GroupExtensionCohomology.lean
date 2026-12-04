module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Group Extension 2-Cohomology, Alternating Bicharacters, and Etingof–Gelaki Obstructions

Under standard Lean axioms, finite group 2-cohomology with module actions, alternating
bicharacters on finite abelian
groups, symmetric 2-cocycle vanishing over algebraically closed fields, Etingof–Gelaki obstruction
cocycles, and the order-`64` rigidity threshold theorem.

## Main declarations

* `GroupCohomology.IsNormalizedTwoCocycle`, `GroupCohomology.IsTwoCoboundary`,
  `GroupCohomology.isTwoCoboundary_of_restrict_coprime`: 2-cocycles, 2-coboundaries, and
  coprime-index transfer injectivity.
* `CommGroup.IsAlternatingBicharacter`, `CommGroup.IsNondegenerateBicharacter`,
  `CommGroup.exists_twoCocycle_of_isAlternatingBicharacter`,
  `CommGroup.not_isCyclic_of_nondegenerate_alternating`,
  `CommGroup.exists_sq_eq_card_of_nondegenerate_alternating`: alternating bicharacters, lifting,
  non-cyclicity, and square-order structure (plus 2-group divisibility corollaries).
* `GroupCohomology.isTwoCoboundary_of_symm`, `GroupCohomology.IsEtingofGelakiObstructionFor`,
  `GroupCohomology.exists_coboundaryWitness_of_invariant_alternating`,
  `GroupCohomology.isCohomologous_of_same_alternating`,
  `GroupCohomology.isTwoCoboundary_of_odd_card`: symmetric 2-cocycle vanishing and
  Etingof–Gelaki obstructions.
* `GroupCohomology.isTwoCoboundary_of_card_eq_four`,
  `GroupCohomology.isTwoCoboundary_of_sylowTwo_le_two`,
  `GroupCohomology.sixty_four_dvd_of_nontrivial_obstruction`: rigidity for `|A| = 4` or
  `¬ (4 ∣ |Q|)` and the universal order-`64` threshold, plus active witnesses on `V₄` over `ℂ`.
-/

public section

section TwoCocycles
namespace GroupCohomology

variable {Q A : Type*} [Group Q] [CommGroup A]

/-- A function `b : Q → Q → A` is a *normalized 2-cocycle* for `act : Q →* MulAut A` if
`b 1 q = 1`, `b q 1 = 1`, and `act p (b q r) * b p (q * r) = b p q * b (p * q) r`. -/
def IsNormalizedTwoCocycle (act : Q →* MulAut A) (b : Q → Q → A) : Prop :=
  (∀ q, b 1 q = 1) ∧ (∀ q, b q 1 = 1) ∧
    ∀ p q r, act p (b q r) * b p (q * r) = b p q * b (p * q) r

@[simp, grind =] theorem isNormalizedTwoCocycle_iff {act : Q →* MulAut A} {b : Q → Q → A} :
    IsNormalizedTwoCocycle act b ↔
      (∀ q, b 1 q = 1) ∧ (∀ q, b q 1 = 1) ∧
        ∀ p q r, act p (b q r) * b p (q * r) = b p q * b (p * q) r := Iff.rfl

theorem IsNormalizedTwoCocycle.map_one_left {act : Q →* MulAut A} {b : Q → Q → A}
    (hb : IsNormalizedTwoCocycle act b) (q : Q) : b 1 q = 1 := hb.1 q

theorem IsNormalizedTwoCocycle.map_one_right {act : Q →* MulAut A} {b : Q → Q → A}
    (hb : IsNormalizedTwoCocycle act b) (q : Q) : b q 1 = 1 := hb.2.1 q

theorem IsNormalizedTwoCocycle.cocycle {act : Q →* MulAut A} {b : Q → Q → A}
    (hb : IsNormalizedTwoCocycle act b) (p q r : Q) :
    act p (b q r) * b p (q * r) = b p q * b (p * q) r := hb.2.2 p q r

/-- The constant-`1` function is a normalized 2-cocycle. -/
theorem IsNormalizedTwoCocycle.one (act : Q →* MulAut A) :
    IsNormalizedTwoCocycle act (fun _ _ ↦ (1 : A)) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- Pointwise product of normalized 2-cocycles is a normalized 2-cocycle. -/
theorem IsNormalizedTwoCocycle.mul {act : Q →* MulAut A} {b₁ b₂ : Q → Q → A}
    (h₁ : IsNormalizedTwoCocycle act b₁) (h₂ : IsNormalizedTwoCocycle act b₂) :
    IsNormalizedTwoCocycle act (fun p q ↦ b₁ p q * b₂ p q) :=
  ⟨fun q ↦ by simp [h₁.1, h₂.1], fun q ↦ by simp [h₁.2.1, h₂.2.1], fun p q r ↦ by
    rw [map_mul, mul_mul_mul_comm, h₁.2.2, h₂.2.2, mul_mul_mul_comm]⟩

/-- Pointwise inverse of a normalized 2-cocycle is a normalized 2-cocycle. -/
theorem IsNormalizedTwoCocycle.inv {act : Q →* MulAut A} {b : Q → Q → A}
    (hb : IsNormalizedTwoCocycle act b) : IsNormalizedTwoCocycle act (fun p q ↦ (b p q)⁻¹) :=
  ⟨fun q ↦ by simp [hb.1], fun q ↦ by simp [hb.2.1], fun p q r ↦ by
    rw [map_inv, ← mul_inv, hb.2.2, mul_inv]⟩

/-- Pointwise natural power of a normalized 2-cocycle is a normalized 2-cocycle. -/
theorem IsNormalizedTwoCocycle.pow {act : Q →* MulAut A} {b : Q → Q → A}
    (hb : IsNormalizedTwoCocycle act b) (n : ℕ) :
    IsNormalizedTwoCocycle act (fun p q ↦ b p q ^ n) :=
  ⟨fun q ↦ by simp [hb.1], fun q ↦ by simp [hb.2.1], fun p q r ↦ by
    rw [map_pow, ← mul_pow, hb.2.2, mul_pow]⟩

/-- Pullback of a normalized 2-cocycle along a group homomorphism. -/
theorem IsNormalizedTwoCocycle.comp {Q' : Type*} [Group Q'] {act : Q →* MulAut A}
    {b : Q → Q → A} (hb : IsNormalizedTwoCocycle act b) (φ : Q' →* Q) :
    IsNormalizedTwoCocycle (act.comp φ) (fun p q ↦ b (φ p) (φ q)) :=
  ⟨fun q ↦ by simp [hb.1], fun q ↦ by simp [hb.2.1], fun p q r ↦ by
    simpa [map_mul] using hb.2.2 (φ p) (φ q) (φ r)⟩

/-- A function `b : Q → Q → A` is a *(normalized) 2-coboundary* for `act : Q →* MulAut A` if
`∃ f : Q → A, f 1 = 1 ∧ ∀ p q, b p q = f p * act p (f q) * (f (p * q))⁻¹`. -/
def IsTwoCoboundary (act : Q →* MulAut A) (b : Q → Q → A) : Prop :=
  ∃ f : Q → A, f 1 = 1 ∧ ∀ p q, b p q = f p * act p (f q) * (f (p * q))⁻¹

@[simp, grind =] theorem isTwoCoboundary_iff {act : Q →* MulAut A} {b : Q → Q → A} :
    IsTwoCoboundary act b ↔
      ∃ f : Q → A, f 1 = 1 ∧ ∀ p q, b p q = f p * act p (f q) * (f (p * q))⁻¹ := Iff.rfl

/-- Every 2-coboundary is a normalized 2-cocycle. -/
theorem isNormalizedTwoCocycle_of_isTwoCoboundary {act : Q →* MulAut A} {b : Q → Q → A}
    (hb : IsTwoCoboundary act b) : IsNormalizedTwoCocycle act b := by
  rcases hb with ⟨f, hf1, hbf⟩
  refine ⟨fun q ↦ by simp [hbf, hf1], fun q ↦ by simp [hbf, hf1], fun p q r ↦ ?_⟩
  rw [hbf q r, hbf p (q * r), hbf p q, hbf (p * q) r, map_mul, map_mul, map_inv,
    ← MulAut.mul_apply, ← map_mul, mul_assoc p q r]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel

/-- The constant-`1` function is a 2-coboundary. -/
theorem IsTwoCoboundary.one (act : Q →* MulAut A) : IsTwoCoboundary act (fun _ _ ↦ (1 : A)) :=
  ⟨fun _ ↦ 1, rfl, fun _ _ ↦ by simp⟩

/-- Pointwise product of 2-coboundaries is a 2-coboundary. -/
theorem IsTwoCoboundary.mul {act : Q →* MulAut A} {b₁ b₂ : Q → Q → A}
    (h₁ : IsTwoCoboundary act b₁) (h₂ : IsTwoCoboundary act b₂) :
    IsTwoCoboundary act (fun p q ↦ b₁ p q * b₂ p q) := by
  rcases h₁ with ⟨f₁, hf₁, hb₁⟩; rcases h₂ with ⟨f₂, hf₂, hb₂⟩
  refine ⟨fun q ↦ f₁ q * f₂ q, by simp [hf₁, hf₂], fun p q ↦ ?_⟩
  dsimp only; rw [hb₁, hb₂, map_mul, mul_inv]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel

/-- Pointwise inverse of a 2-coboundary is a 2-coboundary. -/
theorem IsTwoCoboundary.inv {act : Q →* MulAut A} {b : Q → Q → A}
    (hb : IsTwoCoboundary act b) : IsTwoCoboundary act (fun p q ↦ (b p q)⁻¹) := by
  rcases hb with ⟨f, hf1, hbf⟩
  exact ⟨fun q ↦ (f q)⁻¹, by simp [hf1], fun p q ↦ by
    dsimp only; rw [hbf, map_inv, mul_inv, mul_inv, inv_inv]⟩

/-- Pointwise natural power of a 2-coboundary is a 2-coboundary. -/
theorem IsTwoCoboundary.pow {act : Q →* MulAut A} {b : Q → Q → A}
    (hb : IsTwoCoboundary act b) (n : ℕ) : IsTwoCoboundary act (fun p q ↦ b p q ^ n) := by
  rcases hb with ⟨f, hf1, hbf⟩
  exact ⟨fun q ↦ f q ^ n, by simp [hf1], fun p q ↦ by simp only [hbf, map_pow, mul_pow, inv_pow]⟩

/-- Pullback of a 2-coboundary along a group homomorphism. -/
theorem IsTwoCoboundary.comp {Q' : Type*} [Group Q'] {act : Q →* MulAut A}
    {b : Q → Q → A} (hb : IsTwoCoboundary act b) (φ : Q' →* Q) :
    IsTwoCoboundary (act.comp φ) (fun p q ↦ b (φ p) (φ q)) := by
  rcases hb with ⟨f, hf1, hbf⟩
  exact ⟨fun q ↦ f (φ q), by simp [hf1], fun p q ↦ by simpa [map_mul] using hbf (φ p) (φ q)⟩

/-- If `b₁ * b₂⁻¹` and `b₂` are 2-coboundaries, then so is `b₁`. -/
theorem IsTwoCoboundary.of_mul_inv {act : Q →* MulAut A} {b₁ b₂ : Q → Q → A}
    (hdiff : IsTwoCoboundary act (fun p q ↦ b₁ p q * (b₂ p q)⁻¹))
    (h₂ : IsTwoCoboundary act b₂) : IsTwoCoboundary act b₁ := by simpa using hdiff.mul h₂

/-- **Transfer / restriction injectivity in degree 2**: if `H ≤ Q` has index coprime to
`Nat.card A` and a normalized 2-cocycle `b : Q → Q → A` restricts to a 2-coboundary on `H`, then
`b` is a 2-coboundary on `Q`. -/
theorem isTwoCoboundary_of_restrict_coprime [Finite Q] [Finite A]
    (H : Subgroup Q) {act : Q →* MulAut A} {b : Q → Q → A}
    (hb : IsNormalizedTwoCocycle act b) (hcop : Nat.Coprime H.index (Nat.card A))
    (hH : IsTwoCoboundary (act.comp H.subtype) (fun x y : H ↦ b x y)) :
    IsTwoCoboundary act b := by
  classical
  by_cases hA1 : Nat.card A = 1
  · have := (Nat.card_eq_one_iff_unique.mp hA1).1
    exact ⟨fun _ ↦ 1, rfl, fun _ _ ↦ Subsingleton.elim _ _⟩
  have _ : Fact (1 < Nat.card A) := ⟨lt_of_le_of_ne Nat.card_pos (Ne.symm hA1)⟩
  rcases hH with ⟨g, hg1, hbg⟩
  let g' : Q → A := fun q ↦ if hq : q ∈ H then g ⟨q, hq⟩ else 1
  have hc₁ : IsTwoCoboundary act (fun p q ↦ g' p * act p (g' q) * (g' (p * q))⁻¹) :=
    ⟨g', by simp [g', H.one_mem, show (⟨1, H.one_mem⟩ : H) = 1 from rfl, hg1], fun _ _ ↦ rfl⟩
  let b₁ : Q → Q → A := fun p q ↦ b p q * (g' p * act p (g' q) * (g' (p * q))⁻¹)⁻¹
  have hb₁ : IsNormalizedTwoCocycle act b₁ :=
    hb.mul (isNormalizedTwoCocycle_of_isTwoCoboundary hc₁).inv
  have hb₁H : ∀ {x y : Q}, x ∈ H → y ∈ H → b₁ x y = 1 := fun {x y} hx hy ↦ by
    simp [b₁, g', hx, hy, H.mul_mem hx hy, hbg ⟨x, hx⟩ ⟨y, hy⟩]
  let base : Q ⧸ H := (1 : Q)
  let sec : Q ⧸ H → Q := fun x ↦ if x = base then 1 else Quotient.out x
  have hsec_base : sec base = 1 := by simp [sec]
  have hsec_mk : ∀ x : Q ⧸ H, (sec x : Q ⧸ H) = x := fun x ↦ by
    by_cases hx : x = base
    · subst hx; simp [sec, base]
    · simp [sec, hx, Quotient.out_eq]
  have hsec_mem : ∀ q : Q, (sec (q : Q ⧸ H))⁻¹ * q ∈ H := fun q ↦ by
    rw [← QuotientGroup.eq, hsec_mk]
  let f : Q → A := fun q ↦ b₁ (sec (q : Q ⧸ H)) ((sec (q : Q ⧸ H))⁻¹ * q)
  have hc₂ : IsTwoCoboundary act (fun p q ↦ f p * act p (f q) * (f (p * q))⁻¹) :=
    ⟨f, by change b₁ (sec base) ((sec base)⁻¹ * 1) = 1; simp [hsec_base, hb₁.1], fun _ _ ↦ rfl⟩
  let b₂ : Q → Q → A := fun p q ↦ b₁ p q * (f p * act p (f q) * (f (p * q))⁻¹)
  have hb₂ : IsNormalizedTwoCocycle act b₂ :=
    hb₁.mul (isNormalizedTwoCocycle_of_isTwoCoboundary hc₂)
  have hb₂_right_H : ∀ p : Q, ∀ {h : Q}, h ∈ H → b₂ p h = 1 := fun p {h} hh ↦ by
    have hmk : ((p * h : Q) : Q ⧸ H) = (p : Q ⧸ H) := by
      rw [QuotientGroup.eq]; simpa [mul_assoc] using hh
    have hmkh : ((h : Q) : Q ⧸ H) = base := by
      change ((h : Q) : Q ⧸ H) = ((1 : Q) : Q ⧸ H); rw [QuotientGroup.eq]; simpa using H.inv_mem hh
    set r : Q := sec (p : Q ⧸ H); set k : Q := r⁻¹ * p
    have hcoc := hb₁.cocycle r k h
    rw [hb₁H (hsec_mem p) hh, map_one, one_mul, mul_inv_cancel_left] at hcoc
    change b₁ p h * (f p * act p (f h) * (f (p * h))⁻¹) = 1
    rw [show f h = 1 by simp [f, hmkh, hsec_base, hb₁.1], map_one, mul_one,
      show f (p * h) = b₁ r (k * h) by simp only [f, hmk, r, k, mul_assoc],
      show f p = b₁ r k from rfl, ← mul_assoc, mul_comm (b₁ p h), ← hcoc, mul_inv_cancel]
  have hb₂_mul_H : ∀ p q : Q, ∀ {h : Q}, h ∈ H → b₂ p (q * h) = b₂ p q := fun p q {h} hh ↦ by
    have hcoc := hb₂.cocycle p q h
    rwa [hb₂_right_H q hh, map_one, one_mul, hb₂_right_H (p * q) hh, mul_one] at hcoc
  let _ : Fintype (Q ⧸ H) := Fintype.ofFinite (Q ⧸ H)
  let F : Q → A := fun p ↦ ∏ x : Q ⧸ H, b₂ p (sec x)
  have hb₂_pow : ∀ p q : Q, b₂ p q ^ H.index = F p * act p (F q) * (F (p * q))⁻¹ := fun p q ↦ by
    have hstep : ∀ x : Q ⧸ H,
        act p (b₂ q (sec x)) * b₂ p (sec (q • x)) = b₂ p q * b₂ (p * q) (sec x) := fun x ↦ by
      have hmem : (sec (q • x))⁻¹ * (q * sec x) ∈ H := by
        rw [← QuotientGroup.eq, hsec_mk,
          show ((q * sec x : Q) : Q ⧸ H) = q • ((sec x : Q) : Q ⧸ H) from rfl, hsec_mk]
      have hcoc := hb₂.cocycle p q (sec x)
      rwa [show q * sec x = sec (q • x) * ((sec (q • x))⁻¹ * (q * sec x)) by group,
        hb₂_mul_H p (sec (q • x)) hmem] at hcoc
    have hprod := Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun x _ ↦ hstep x
    simp only [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, Finset.card_univ] at hprod
    have hperm : ∏ x : Q ⧸ H, b₂ p (sec (q • x)) = F p :=
      Equiv.prod_comp (MulAction.toPerm q) (fun x ↦ b₂ p (sec x))
    rw [hperm, show Fintype.card (Q ⧸ H) = H.index from Nat.card_eq_fintype_card.symm] at hprod
    change act p (F q) * F p = b₂ p q ^ H.index * F (p * q) at hprod
    rw [mul_comm (act p (F q)) (F p)] at hprod
    exact eq_mul_inv_of_mul_eq hprod.symm
  let u : (ZMod (Nat.card A))ˣ := ZMod.unitOfCoprime H.index hcop
  let m : ℕ := (u⁻¹ : (ZMod (Nat.card A))ˣ).val.val
  have hm_mod : (H.index * m) % Nat.card A = 1 := by
    have hval := congrArg ZMod.val (show ((H.index * m : ℕ) : ZMod (Nat.card A)) = 1 by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact_mod_cast Units.mul_inv u)
    rwa [ZMod.val_natCast, ZMod.val_one] at hval
  have hmul_eq : H.index * m = (H.index * m / Nat.card A) * Nat.card A + 1 := by
    have hdiv := (Nat.div_add_mod (H.index * m) (Nat.card A)).symm
    rwa [hm_mod, mul_comm (Nat.card A)] at hdiv
  let _ : Fintype A := Fintype.ofFinite A
  have hb₂_cob : IsTwoCoboundary act b₂ := by
    refine ⟨fun p ↦ F p ^ m, by simp [F, Finset.prod_eq_one fun x _ ↦ hb₂.1 (sec x)], fun p q ↦ ?_⟩
    have hpow : b₂ p q ^ (H.index * m) = b₂ p q := by
      rw [hmul_eq, pow_succ, pow_mul', Nat.card_eq_fintype_card, pow_card_eq_one, one_pow, one_mul]
    rw [← hpow, pow_mul, hb₂_pow, mul_pow, mul_pow, map_pow, inv_pow]
  exact (show IsTwoCoboundary act b₁ by simpa [b₂, mul_assoc] using hb₂_cob.mul hc₂.inv).of_mul_inv
    hc₁

end GroupCohomology
end TwoCocycles

private theorem ofMul_eq_of_mul_inv {M : Type*} [CommGroup M] {a b c d : M}
    (h : a * b * c⁻¹ = d) :
    Additive.ofMul c = Additive.ofMul a + Additive.ofMul b - Additive.ofMul d := by
  have h' := congrArg Additive.ofMul h; simp only [ofMul_mul, ofMul_inv] at h'; rw [← h']; abel

private theorem ofMul_sub_of_mul_eq {M : Type*} [CommGroup M] {a b c d : M}
    (h : a * b = c * d) :
    Additive.ofMul d = Additive.ofMul a + Additive.ofMul b - Additive.ofMul c := by
  have h' := congrArg Additive.ofMul h; simp only [ofMul_mul] at h'; rw [h']; abel

private theorem swap_mul_inv {M : Type*} [CommGroup M] {a b c d : M}
    (h : a * b⁻¹ = c * d⁻¹) : a * c⁻¹ = b * d⁻¹ := by
  have h' := congrArg Additive.ofMul h; simp only [ofMul_mul, ofMul_inv] at h'
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]
  rw [← sub_eq_zero] at h' ⊢; convert h' using 1; abel

private theorem four_dvd_two_pow {n : ℕ} (hn : 2 ≤ n) : 4 ∣ 2 ^ n :=
  ⟨2 ^ (n - 2), by
    conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
    rw [show (2 : ℕ) ^ 2 = 4 by rfl, mul_comm]⟩

section AlternatingBicharacters
namespace CommGroup

variable {B M : Type*} [CommGroup B] [CommGroup M]

/-- An *alternating bicharacter* `R : B → B → M` on an abelian group `B` with values in an abelian
group `M` is multiplicative in both arguments and satisfies `R x x = 1`. -/
def IsAlternatingBicharacter (R : B → B → M) : Prop :=
  (∀ x₁ x₂ y, R (x₁ * x₂) y = R x₁ y * R x₂ y) ∧ (∀ x y₁ y₂, R x (y₁ * y₂) = R x y₁ * R x y₂) ∧
    ∀ x, R x x = 1

@[simp, grind =] theorem isAlternatingBicharacter_iff {R : B → B → M} :
    IsAlternatingBicharacter R ↔
      (∀ x₁ x₂ y, R (x₁ * x₂) y = R x₁ y * R x₂ y) ∧ (∀ x y₁ y₂, R x (y₁ * y₂) = R x y₁ * R x y₂) ∧
        ∀ x, R x x = 1 := Iff.rfl

theorem IsAlternatingBicharacter.map_mul_left {R : B → B → M} (hR : IsAlternatingBicharacter R)
    (x₁ x₂ y : B) : R (x₁ * x₂) y = R x₁ y * R x₂ y := hR.1 x₁ x₂ y

theorem IsAlternatingBicharacter.map_mul_right {R : B → B → M} (hR : IsAlternatingBicharacter R)
    (x y₁ y₂ : B) : R x (y₁ * y₂) = R x y₁ * R x y₂ := hR.2.1 x y₁ y₂

theorem IsAlternatingBicharacter.diag {R : B → B → M} (hR : IsAlternatingBicharacter R)
    (x : B) : R x x = 1 := hR.2.2 x

theorem IsAlternatingBicharacter.map_one_left {R : B → B → M} (hR : IsAlternatingBicharacter R)
    (y : B) : R 1 y = 1 := by simpa using (hR.1 1 1 y).symm

theorem IsAlternatingBicharacter.map_one_right {R : B → B → M} (hR : IsAlternatingBicharacter R)
    (x : B) : R x 1 = 1 := by simpa using (hR.2.1 x 1 1).symm

/-- Every alternating bicharacter is skew-symmetric: `R y x = (R x y)⁻¹`. -/
theorem IsAlternatingBicharacter.skew {R : B → B → M} (hR : IsAlternatingBicharacter R)
    (x y : B) : R y x = (R x y)⁻¹ := by
  have h := hR.2.2 (x * y)
  rw [hR.1, hR.2.1, hR.2.1, hR.2.2 x, hR.2.2 y, one_mul, mul_one] at h
  exact eq_inv_of_mul_eq_one_right h

/-- Bundled homomorphism in the second argument of an alternating bicharacter. -/
@[expose] def IsAlternatingBicharacter.toHomRight {R : B → B → M} (hR : IsAlternatingBicharacter R)
    (x : B) : B →* M :=
  { toFun := R x, map_one' := hR.map_one_right x, map_mul' := hR.map_mul_right x }

@[simp, grind =] theorem IsAlternatingBicharacter.toHomRight_apply {R : B → B → M}
    (hR : IsAlternatingBicharacter R) (x y : B) : hR.toHomRight x y = R x y := rfl

/-- Bundled homomorphism `B →* (B →* M)` associated to an alternating bicharacter. -/
@[expose] def IsAlternatingBicharacter.toDualHom {R : B → B → M}
    (hR : IsAlternatingBicharacter R) : B →* (B →* M) :=
  { toFun := hR.toHomRight, map_one' := MonoidHom.ext fun y ↦ hR.map_one_left y,
    map_mul' := fun x₁ x₂ ↦ MonoidHom.ext fun y ↦ hR.map_mul_left x₁ x₂ y }

@[simp, grind =] theorem IsAlternatingBicharacter.toDualHom_apply {R : B → B → M}
    (hR : IsAlternatingBicharacter R) (x y : B) : hR.toDualHom x y = R x y := rfl

theorem IsAlternatingBicharacter.map_inv_left {R : B → B → M} (hR : IsAlternatingBicharacter R)
    (x y : B) : R x⁻¹ y = (R x y)⁻¹ := DFunLike.congr_fun (map_inv hR.toDualHom x) y

theorem IsAlternatingBicharacter.map_inv_right {R : B → B → M} (hR : IsAlternatingBicharacter R)
    (x y : B) : R x y⁻¹ = (R x y)⁻¹ := map_inv (hR.toHomRight x) y

theorem IsAlternatingBicharacter.map_zpow_left {R : B → B → M} (hR : IsAlternatingBicharacter R)
    (x y : B) (n : ℤ) : R (x ^ n) y = R x y ^ n := DFunLike.congr_fun (map_zpow hR.toDualHom x n) y

theorem IsAlternatingBicharacter.map_zpow_right {R : B → B → M} (hR : IsAlternatingBicharacter R)
    (x y : B) (n : ℤ) : R x (y ^ n) = R x y ^ n := map_zpow (hR.toHomRight x) y n

theorem IsAlternatingBicharacter.map_pow_left {R : B → B → M} (hR : IsAlternatingBicharacter R)
    (x y : B) (n : ℕ) : R (x ^ n) y = R x y ^ n := DFunLike.congr_fun (map_pow hR.toDualHom x n) y

theorem IsAlternatingBicharacter.map_pow_right {R : B → B → M} (hR : IsAlternatingBicharacter R)
    (x y : B) (n : ℕ) : R x (y ^ n) = R x y ^ n := map_pow (hR.toHomRight x) y n

/-- The trivial bicharacter `fun _ _ ↦ 1` is alternating. -/
theorem IsAlternatingBicharacter.one : IsAlternatingBicharacter (fun _ _ : B ↦ (1 : M)) :=
  ⟨fun _ _ _ ↦ (mul_one 1).symm, fun _ _ _ ↦ (mul_one 1).symm, fun _ ↦ rfl⟩

/-- A bicharacter `R : B → B → M` is *nondegenerate* if `(∀ y, R x y = 1) → x = 1`. -/
def IsNondegenerateBicharacter (R : B → B → M) : Prop := ∀ x, (∀ y, R x y = 1) → x = 1

@[simp, grind =] theorem isNondegenerateBicharacter_iff {R : B → B → M} :
    IsNondegenerateBicharacter R ↔ ∀ x, (∀ y, R x y = 1) → x = 1 := Iff.rfl

/-- The commutator pairing `fun x y ↦ α x y * (α y x)⁻¹` of any normalized 2-cocycle `α` on an
abelian group `B` (for the trivial action on `M`) is an alternating bicharacter. -/
theorem isAlternatingBicharacter_commutator_of_twoCocycle {α : B → B → M}
    (hα : GroupCohomology.IsNormalizedTwoCocycle (1 : B →* MulAut M) α) :
    IsAlternatingBicharacter (fun x y ↦ α x y * (α y x)⁻¹) := by
  have hmul₁ : ∀ x₁ x₂ y, α (x₁ * x₂) y * (α y (x₁ * x₂))⁻¹ =
      (α x₁ y * (α y x₁)⁻¹) * (α x₂ y * (α y x₂)⁻¹) := fun x₁ x₂ y ↦ by
    have h1 := hα.cocycle x₁ x₂ y; have h2 := hα.cocycle x₁ y x₂; have h3 := hα.cocycle y x₁ x₂
    simp only [MonoidHom.one_apply, MulAut.one_apply] at h1 h2 h3
    rw [mul_comm x₂ y] at h1; rw [mul_comm y x₁] at h3
    apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]
    rw [ofMul_sub_of_mul_eq h1, ofMul_sub_of_mul_eq h3.symm, ofMul_sub_of_mul_eq h2]; abel
  refine ⟨hmul₁, fun x y₁ y₂ ↦ ?_, fun x ↦ mul_inv_cancel (α x x)⟩
  simpa [mul_inv, mul_comm] using congrArg Inv.inv (hmul₁ y₁ y₂ x)

/-- Every alternating bicharacter `R : B → B → M` on a finite abelian group `B` lifts to a
bicharacter (hence normalized 2-cocycle for the trivial action) `α : B → B → M` with
`α x y * (α y x)⁻¹ = R x y`. -/
theorem exists_twoCocycle_of_isAlternatingBicharacter [Finite B] {R : B → B → M}
    (hR : IsAlternatingBicharacter R) :
    ∃ α : B → B → M, GroupCohomology.IsNormalizedTwoCocycle (1 : B →* MulAut M) α ∧
      (∀ x₁ x₂ y, α (x₁ * x₂) y = α x₁ y * α x₂ y) ∧
      (∀ x y₁ y₂, α x (y₁ * y₂) = α x y₁ * α x y₂) ∧
      ∀ x y, α x y * (α y x)⁻¹ = R x y := by
  classical
  obtain ⟨ι, _, n, hnpos, ⟨e⟩⟩ := equiv_prod_multiplicative_zmod_of_finite B
  let eFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let m : ℕ := Fintype.card ι
  let π : Fin m → (B →* B) := fun i ↦
    { toFun := fun x ↦ e.symm (Pi.mulSingle (eFin.symm i) (e x (eFin.symm i)))
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [map_mul, Pi.mul_apply, Pi.mulSingle_mul, map_mul] }
  have hprod_π : ∀ x : B, ∏ i : Fin m, π i x = x := fun x ↦ by
    apply e.injective; rw [map_prod]; ext j
    simp only [Finset.prod_apply, π, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply]
    rw [Finset.prod_eq_single (eFin j)]
    · rw [eFin.symm_apply_apply, Pi.mulSingle_eq_same]
    · intro i _ hij
      exact Pi.mulSingle_eq_of_ne (fun h ↦ hij (eFin.symm.injective (by simpa using h.symm))) _
    · simp
  have hdiag : ∀ (i : Fin m) (x y : B), R (π i x) (π i y) = 1 := fun i x y ↦ by
    have _ : NeZero (n (eFin.symm i)) := NeZero.of_gt (hnpos _)
    let gen : B :=
      e.symm (Pi.mulSingle (eFin.symm i) (Multiplicative.ofAdd (1 : ZMod (n (eFin.symm i)))))
    have hpow : ∀ z : B, π i z = gen ^ ((e z (eFin.symm i)).toAdd.val) := fun z ↦ by
      apply e.injective; rw [map_pow]; ext j
      simp only [π, gen, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply, Pi.pow_apply]
      by_cases hj : j = eFin.symm i
      · subst hj; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      · simp [Pi.mulSingle_eq_of_ne hj]
    rw [hpow x, hpow y, hR.map_pow_left, hR.map_pow_right, hR.2.2, one_pow, one_pow]
  let α : B → B → M := fun x y ↦ ∏ i : Fin m, ∏ j : Fin m, if i < j then R (π i x) (π j y) else 1
  have hα_mul_l : ∀ x₁ x₂ y, α (x₁ * x₂) y = α x₁ y * α x₂ y := fun x₁ x₂ y ↦ by
    simp only [α, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
      split_ifs <;> simp [map_mul, hR.1]
  have hα_mul_r : ∀ x y₁ y₂, α x (y₁ * y₂) = α x y₁ * α x y₂ := fun x y₁ y₂ ↦ by
    simp only [α, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
      split_ifs <;> simp [map_mul, hR.2.1]
  refine ⟨α,
    ⟨fun y ↦ by simpa using (hα_mul_l 1 1 y).symm, fun x ↦ by simpa using (hα_mul_r x 1 1).symm,
     fun x y z ↦ by simp only [MonoidHom.one_apply, MulAut.one_apply, hα_mul_l, hα_mul_r]; ac_rfl⟩,
    hα_mul_l, hα_mul_r, fun x y ↦ ?_⟩
  have hRprodL : ∀ (s : Finset (Fin m)) (f : Fin m → B) (z : B),
      R (∏ i ∈ s, f i) z = ∏ i ∈ s, R (f i) z := fun s f z ↦ by
    induction s using Finset.induction_on with
    | empty => simp [hR.map_one_left]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, hR.1, ih]
  have hRprod : R x y = ∏ i : Fin m, ∏ j : Fin m, R (π i x) (π j y) := by
    conv_lhs => rw [← hprod_π x, ← hprod_π y]
    rw [hRprodL]
    exact Finset.prod_congr rfl fun i _ ↦ map_prod (hR.toHomRight (π i x)) (fun j ↦ π j y) _
  have hinv : (α y x)⁻¹ = ∏ i : Fin m, ∏ j : Fin m, if j < i then R (π i x) (π j y) else 1 := by
    change (∏ j : Fin m, ∏ i : Fin m, if j < i then R (π j y) (π i x) else 1)⁻¹ = _
    rw [← Finset.prod_inv_distrib, Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ ↦ by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by
        split_ifs
        · rw [hR.skew (π j x) (π i y), inv_inv]
        · exact inv_one
  rw [hinv, hRprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt.mpr hij.le]
    · simp [hdiag]
    · simp [hji, not_lt.mpr hji.le]

/-- A nontrivial abelian group admitting a nondegenerate alternating bicharacter is not cyclic. -/
theorem not_isCyclic_of_nondegenerate_alternating [Nontrivial B] {R : B → B → M}
    (hR : IsAlternatingBicharacter R) (hnd : IsNondegenerateBicharacter R) : ¬ IsCyclic B := by
  intro hcyc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hg1 : g = 1 := hnd g fun y ↦ by
    obtain ⟨n, rfl⟩ := hg y
    change R g (g ^ n) = 1; rw [hR.map_zpow_right, hR.2.2, one_zpow]
  obtain ⟨x, hx⟩ := exists_ne (1 : B); obtain ⟨n, rfl⟩ := hg x
  exact hx (by change g ^ n = 1; rw [hg1, one_zpow])

/-- Every finite abelian group admitting a nondegenerate alternating bicharacter into the units
of an algebraically closed field of characteristic zero has square order. -/
theorem exists_sq_eq_card_of_nondegenerate_alternating {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] :
    ∀ {n : ℕ} {B : Type*} [CommGroup B] [Finite B] {R : B → B → kˣ},
      Nat.card B = n → IsAlternatingBicharacter R → IsNondegenerateBicharacter R →
        ∃ m : ℕ, Nat.card B = m ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B _ _ R hcard hR hnd
    by_cases h1 : n = 1
    · exact ⟨1, by rw [hcard, h1]; norm_num⟩
    have _ : NeZero ((Monoid.exponent B : ℕ) : k) :=
      ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    set p : ℕ := n.minFac
    have hpPrime : p.Prime := Nat.minFac_prime h1
    have _ : Fact p.Prime := ⟨hpPrime⟩
    have hp_dvd : p ∣ Nat.card B := by rw [hcard]; exact Nat.minFac_dvd n
    obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' p hp_dvd
    have hx_ne : x ≠ 1 := fun hx1 ↦ hpPrime.ne_one (by simpa [hx1] using hx_ord.symm)
    let Φ : B →* (B →* kˣ) := hR.toDualHom
    have hΦ_inj : Function.Injective Φ := fun y₁ y₂ h ↦ by
      have h1' : Φ (y₁ * y₂⁻¹) = 1 := by simp [map_mul, h]
      exact mul_inv_eq_one.mp (hnd (y₁ * y₂⁻¹) fun z ↦ DFunLike.congr_fun h1' z)
    have hΦ_bij : Function.Bijective Φ :=
      (Nat.bijective_iff_injective_and_card Φ).mpr
        ⟨hΦ_inj, (card_monoidHom_of_hasEnoughRootsOfUnity B k).symm⟩
    let K : Subgroup B := (Φ x).ker
    have _ : Finite (Φ x).range := Set.finite_range (Φ x)
    have hBK_eq_range : Nat.card (B ⧸ K) = Nat.card (Φ x).range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange (Φ x)).toEquiv
    have hrange_gt : 1 < Nat.card (Φ x).range := by
      have hne : Φ x ≠ 1 := fun h0 ↦ hx_ne (hΦ_inj (by simpa using h0))
      obtain ⟨y, hy⟩ : ∃ y : B, Φ x y ≠ 1 := by
        by_contra hall; push Not at hall; exact hne (MonoidHom.ext hall)
      have _ : Nontrivial (Φ x).range :=
        ⟨⟨1, one_mem _⟩, ⟨Φ x y, ⟨y, rfl⟩⟩, fun heq ↦ hy (congrArg Subtype.val heq).symm⟩
      exact Finite.one_lt_card
    have hrange_le : Nat.card (Φ x).range ≤ p := by
      have _ : NeZero p := ⟨hpPrime.ne_zero⟩
      let emb : (Φ x).range → rootsOfUnity p k := fun u ↦ ⟨u.1, by
        rcases u.2 with ⟨y, hy⟩
        rw [mem_rootsOfUnity, ← hy, IsAlternatingBicharacter.toDualHom_apply, ← hR.map_pow_left,
          ← hx_ord, pow_orderOf_eq_one, hR.map_one_left]⟩
      exact (Nat.card_le_card_of_injective emb fun _ _ h ↦
        Subtype.ext (congrArg (fun z : rootsOfUnity p k ↦ (z : kˣ)) h)).trans
        (card_rootsOfUnity k p)
    have hBK_card : Nat.card (B ⧸ K) = p := by
      rw [hBK_eq_range]
      have hdvd : Nat.card (Φ x).range ∣ n :=
        hcard ▸ hBK_eq_range ▸ Subgroup.card_quotient_dvd_card K
      exact le_antisymm hrange_le <|
        le_trans (Nat.minFac_le_of_dvd (Nat.minFac_prime hrange_gt.ne').two_le
          ((Nat.minFac_dvd _).trans hdvd)) (Nat.minFac_le (by omega))
    let H : Subgroup B := Subgroup.zpowers x
    have hHK : H ≤ K := by rw [Subgroup.zpowers_le]; exact hR.2.2 x
    let L : Subgroup B := (MonoidHom.domRestrictHom K kˣ).ker.comap Φ
    have hmemL : ∀ y : B, y ∈ L ↔ ∀ z ∈ K, R y z = 1 := fun y ↦ by
      simp [L, MonoidHom.mem_ker, MonoidHom.ext_iff, Φ]
    have hHL : H ≤ L := by
      rintro y ⟨t, rfl⟩; rw [hmemL]; intro z hz
      change R (x ^ t) z = 1; rw [hR.map_zpow_left, show R x z = 1 from hz, one_zpow]
    have hL_card : Nat.card L = p := by
      let eΦ := Equiv.ofBijective Φ hΦ_bij
      let eL : L ≃ (MonoidHom.domRestrictHom K kˣ).ker :=
        ⟨fun y ↦ ⟨Φ y.1, y.2⟩, fun ψ ↦ ⟨eΦ.symm ψ.1, by
          change Φ (eΦ.symm ψ.1) ∈ (MonoidHom.domRestrictHom K kˣ).ker
          rw [show Φ (eΦ.symm ψ.1) = ψ.1 from eΦ.apply_symm_apply ψ.1]; exact ψ.2⟩,
         fun y ↦ Subtype.ext (eΦ.symm_apply_apply y.1),
         fun ψ ↦ Subtype.ext (eΦ.apply_symm_apply ψ.1)⟩
      rw [Nat.card_congr eL, card_domRestrictHom_ker k K, hBK_card]
    have hH_card : Nat.card H = p := by rw [Nat.card_zpowers, hx_ord]
    have hH_eq_L : H = L := Subgroup.eq_of_le_of_card_ge hHL (by rw [hL_card, hH_card])
    let HK : Subgroup K := H.subgroupOf K
    let B' := K ⧸ HK
    have hHK_card : Nat.card HK = p :=
      hH_card ▸ Nat.card_congr ⟨fun a ↦ ⟨a.1.1, a.2⟩, fun a ↦ ⟨⟨a.1, hHK a.2⟩, a.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hB_eq : Nat.card B = p ^ 2 * Nat.card B' := by
      have h1' := Subgroup.card_eq_card_quotient_mul_card_subgroup K
      rw [hBK_card, Subgroup.card_eq_card_quotient_mul_card_subgroup HK, hHK_card] at h1'
      rw [h1']; ring
    have hB'_lt : Nat.card B' < n := by
      rw [← hcard, hB_eq]; have hpos : 0 < Nat.card B' := Nat.card_pos
      have hp2 : 2 ≤ p := hpPrime.two_le
      have hp2sq : 2 ≤ p ^ 2 := by nlinarith
      nlinarith
    let R' : B' → B' → kˣ := fun u v ↦
      Quotient.liftOn₂' u v (fun a b : K ↦ R a.1 b.1) fun a₁ b₁ a₂ b₂ ha hb ↦ by
        have h1' : R (a₁.1⁻¹ * a₂.1) b₁.1 = 1 := (hmemL _).mp (hHL (by
          simpa [QuotientGroup.leftRel_apply, HK, Subgroup.mem_subgroupOf] using ha)) b₁.1 b₁.2
        have h2' : R (b₁.1⁻¹ * b₂.1) a₂.1 = 1 := (hmemL _).mp (hHL (by
          simpa [QuotientGroup.leftRel_apply, HK, Subgroup.mem_subgroupOf] using hb)) a₂.1 a₂.2
        rw [hR.1, hR.map_inv_left] at h1' h2'
        have h2'' := inv_mul_eq_one.mp h2'
        rw [hR.skew a₂.1 b₁.1, hR.skew a₂.1 b₂.1] at h2''
        exact (inv_mul_eq_one.mp h1').trans (inv_injective h2'')
    have hR'_alt : IsAlternatingBicharacter R' :=
      ⟨fun u₁ u₂ v ↦ Quotient.inductionOn₃' u₁ u₂ v fun a₁ a₂ b ↦ hR.1 a₁.1 a₂.1 b.1,
       fun u v₁ v₂ ↦ Quotient.inductionOn₃' u v₁ v₂ fun a b₁ b₂ ↦ hR.2.1 a.1 b₁.1 b₂.1,
       fun u ↦ Quotient.inductionOn' u fun a ↦ hR.2.2 a.1⟩
    have hR'_nd : IsNondegenerateBicharacter R' := fun u ↦
      Quotient.inductionOn' u fun a hu ↦ by
        rw [QuotientGroup.eq_one_iff]; change a.1 ∈ H; rw [hH_eq_L, hmemL]
        exact fun z hz ↦ hu (QuotientGroup.mk ⟨z, hz⟩)
    obtain ⟨m', hm'⟩ := ih (Nat.card B') hB'_lt rfl hR'_alt hR'_nd
    exact ⟨p * m', by rw [hB_eq, hm', mul_pow]⟩

/-- If a nontrivial finite abelian 2-group `B` admits a nondegenerate alternating bicharacter over
an algebraically closed field of characteristic zero, then `4 ∣ Nat.card B`. -/
theorem four_dvd_card_of_nondegenerate_alternating_twoGroup {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Finite B] [Nontrivial B] {R : B → B → kˣ}
    (h2 : ∃ t : ℕ, Nat.card B = 2 ^ t)
    (hR : IsAlternatingBicharacter R) (hnd : IsNondegenerateBicharacter R) : 4 ∣ Nat.card B := by
  obtain ⟨t, ht⟩ := h2
  obtain ⟨m, hm⟩ := exists_sq_eq_card_of_nondegenerate_alternating rfl hR hnd
  obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨m, by rw [← sq, ← hm, ht]⟩
  have hgt : 1 < Nat.card B := Finite.one_lt_card
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [hm, hs, h0] at hgt
  rw [hm, hs, show (4 : ℕ) = 2 ^ 2 by rfl]
  exact pow_dvd_pow_of_dvd (dvd_pow_self 2 hs0) 2

/-- If a nontrivial finite abelian 2-group `B` of order `≠ 4` admits a nondegenerate alternating
bicharacter over an algebraically closed field of characteristic zero, then `16 ∣ Nat.card B`. -/
theorem sixteen_dvd_card_of_nondegenerate_alternating_twoGroup_ne_four {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] [Finite B] [Nontrivial B] {R : B → B → kˣ}
    (h2 : ∃ t : ℕ, Nat.card B = 2 ^ t) (hne4 : Nat.card B ≠ 4)
    (hR : IsAlternatingBicharacter R) (hnd : IsNondegenerateBicharacter R) : 16 ∣ Nat.card B := by
  obtain ⟨t, ht⟩ := h2
  obtain ⟨m, hm⟩ := exists_sq_eq_card_of_nondegenerate_alternating rfl hR hnd
  obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨m, by rw [← sq, ← hm, ht]⟩
  have hgt : 1 < Nat.card B := Finite.one_lt_card
  have hs2 : 2 ≤ s := by
    by_contra hs_lt
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · simp [hm, hs] at hgt
    · exact hne4 (by rw [hm, hs]; norm_num)
  rw [hm, hs, show (16 : ℕ) = 4 ^ 2 by rfl]
  exact pow_dvd_pow_of_dvd (four_dvd_two_pow hs2) 2

end CommGroup
end AlternatingBicharacters

section SymmetricAndEtingofGelaki
namespace GroupCohomology

section SymmetricTwoCocycle

@[ext]
private structure SymmTwist {B M : Type*} [CommGroup B] [CommGroup M] (β : B → B → M) where
  u : M
  x : B

@[instance_reducible]
private def SymmTwist.commGroup {B M : Type*} [CommGroup B] [CommGroup M] {β : B → B → M}
    (hβ : IsNormalizedTwoCocycle (1 : B →* MulAut M) β) (hsymm : ∀ x y, β x y = β y x) :
    CommGroup (SymmTwist β) where
  mul a b := ⟨a.u * b.u * β a.x b.x, a.x * b.x⟩
  one := ⟨1, 1⟩
  inv a := ⟨a.u⁻¹ * (β a.x a.x⁻¹)⁻¹, a.x⁻¹⟩
  mul_assoc a b c := SymmTwist.ext (by
    have hcoc := hβ.cocycle a.x b.x c.x
    simp only [MonoidHom.one_apply, MulAut.one_apply] at hcoc
    calc a.u * b.u * β a.x b.x * c.u * β (a.x * b.x) c.x
        = a.u * b.u * c.u * (β a.x b.x * β (a.x * b.x) c.x) := by ac_rfl
      _ = a.u * b.u * c.u * (β b.x c.x * β a.x (b.x * c.x)) := by rw [← hcoc]
      _ = a.u * (b.u * c.u * β b.x c.x) * β a.x (b.x * c.x) := by ac_rfl) (mul_assoc _ _ _)
  one_mul a := SymmTwist.ext (by change 1 * a.u * β 1 a.x = a.u; simp [hβ.1]) (one_mul a.x)
  mul_one a := SymmTwist.ext (by change a.u * 1 * β a.x 1 = a.u; simp [hβ.2.1]) (mul_one a.x)
  inv_mul_cancel a := SymmTwist.ext (by
    change a.u⁻¹ * (β a.x a.x⁻¹)⁻¹ * a.u * β a.x⁻¹ a.x = 1; rw [hsymm a.x⁻¹ a.x]
    apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel)
    (inv_mul_cancel a.x)
  mul_comm a b := SymmTwist.ext (by
    change a.u * b.u * β a.x b.x = b.u * a.u * β b.x a.x; rw [hsymm a.x b.x]; ac_rfl)
    (mul_comm a.x b.x)

/-- Every symmetric normalized 2-cocycle on a finite abelian group `B` with values in the unit
group `kˣ` of an algebraically closed field `k` (for the trivial action) is a 2-coboundary. -/
theorem isTwoCoboundary_of_symm {k B : Type*} [Field k] [IsAlgClosed k]
    [CommGroup B] [Finite B] {β : B → B → kˣ}
    (hβ : IsNormalizedTwoCocycle (1 : B →* MulAut kˣ) β) (hsymm : ∀ x y, β x y = β y x) :
    IsTwoCoboundary (1 : B →* MulAut kˣ) β := by
  classical
  let _ : CommGroup (SymmTwist β) := SymmTwist.commGroup hβ hsymm
  obtain ⟨ι, _, n, hnpos, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite B
  let π₂ : SymmTwist β →* B :=
    { toFun := fun a ↦ a.x, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hlift_i : ∀ i : ι, ∃ s : SymmTwist β,
      s.x = e.symm (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i)))) ∧ s ^ n i = 1 := by
    intro i
    let gi : B := e.symm (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i))))
    have hgi_pow : gi ^ n i = 1 := by
      apply e.injective; rw [map_pow, map_one]; ext j
      by_cases hj : j = i
      · subst hj
        simp only [gi, MulEquiv.apply_symm_apply, Pi.pow_apply, Pi.mulSingle_eq_same, Pi.one_apply]
        apply Multiplicative.toAdd.injective; simp [toAdd_pow]
      · simp [gi, Pi.mulSingle_eq_of_ne hj]
    let y : SymmTwist β := ⟨1, gi⟩
    let c : kˣ := (y ^ n i).u
    have hpos : 0 < n i := lt_trans Nat.zero_lt_one (hnpos i)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (c⁻¹ : kˣ).val hpos
    have hr0 : r ≠ 0 := fun h0 ↦ (c⁻¹).ne_zero (by rw [h0, zero_pow hpos.ne'] at hr; exact hr.symm)
    let rU : kˣ := Units.mk0 r hr0
    have hrU : rU ^ n i = c⁻¹ := Units.ext (by simpa [rU] using hr)
    have hpow_u : ∀ (m : ℕ) (u : kˣ), ((⟨u, 1⟩ : SymmTwist β) ^ m) = ⟨u ^ m, 1⟩ := fun m u ↦ by
      induction m with
      | zero => exact SymmTwist.ext (pow_zero u).symm rfl
      | succ m ih =>
        rw [pow_succ, ih, pow_succ]
        exact SymmTwist.ext (by change u ^ m * u * β 1 1 = u ^ m * u; simp [hβ.1]) (one_mul 1)
    refine ⟨⟨rU, gi⟩, rfl, ?_⟩
    rw [show (⟨rU, gi⟩ : SymmTwist β) = ⟨rU, 1⟩ * y from
        SymmTwist.ext (by change rU = rU * 1 * β 1 gi; simp [hβ.1]) (one_mul gi).symm,
      mul_pow, hpow_u, show y ^ n i = ⟨c, 1⟩ from
        SymmTwist.ext rfl (by simpa [π₂, y, hgi_pow] using map_pow π₂ y (n i))]
    exact SymmTwist.ext (by change rU ^ n i * c * β 1 1 = 1; simp [hrU, hβ.1]) (one_mul 1)
  choose s hsx hspow using hlift_i
  have hhom_i : ∀ i : ι, ∃ φ : Multiplicative (ZMod (n i)) →* SymmTwist β,
      φ (Multiplicative.ofAdd 1) = s i := fun i ↦ by
    let fz : { f : ℤ →+ Additive (SymmTwist β) // f (n i) = 0 } :=
      ⟨(zmultiplesHom (Additive (SymmTwist β))) (Additive.ofMul (s i)), by
        simp only [zmultiplesHom_apply, ← ofMul_zpow, zpow_natCast, hspow i, ofMul_one]⟩
    refine ⟨AddMonoidHom.toMultiplicative (ZMod.lift (n i) fz), Additive.ofMul.injective ?_⟩
    change (ZMod.lift (n i) fz) (1 : ZMod (n i)) = Additive.ofMul (s i)
    rw [← Int.cast_one, ZMod.lift_coe]; simp [fz]
  choose φ hφ using hhom_i
  let σ₀ : ((i : ι) → Multiplicative (ZMod (n i))) →* SymmTwist β :=
    { toFun := fun v ↦ ∏ i : ι, φ i (v i), map_one' := by simp,
      map_mul' := fun v w ↦ by simp [Finset.prod_mul_distrib] }
  let σ : B →* SymmTwist β := σ₀.comp e.toMonoidHom
  have hsec : ∀ x : B, (σ x).x = x := fun x ↦ by
    change π₂ (σ x) = x
    have hsingle : ∀ (i : ι) (z : Multiplicative (ZMod (n i))),
        π₂ (φ i z) = e.symm (Pi.mulSingle i z) := fun i z ↦ by
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective z.toAdd
      have hz : z = (Multiplicative.ofAdd (1 : ZMod (n i))) ^ k :=
        Multiplicative.toAdd.injective (by simp [toAdd_zpow, hk])
      rw [hz, map_zpow, map_zpow, hφ i]
      change (s i).x ^ k = e.symm (Pi.mulSingle i ((Multiplicative.ofAdd (1 : ZMod (n i))) ^ k))
      rw [hsx i, ← map_zpow, Pi.mulSingle_zpow]
    have hv : e x = ∏ i : ι, Pi.mulSingle i (e x i) := by
      ext j; rw [Finset.prod_apply, Finset.prod_eq_single j]
      · simp
      · intro i _ hij; exact Pi.mulSingle_eq_of_ne (Ne.symm hij) _
      · simp
    calc π₂ (σ x) = ∏ i : ι, π₂ (φ i (e x i)) := map_prod π₂ _ Finset.univ
      _ = ∏ i : ι, e.symm (Pi.mulSingle i (e x i)) := Finset.prod_congr rfl fun i _ ↦ hsingle i _
      _ = e.symm (∏ i : ι, Pi.mulSingle i (e x i)) := (map_prod e.symm _ Finset.univ).symm
      _ = x := by rw [← hv, e.symm_apply_apply]
  refine ⟨fun x ↦ ((σ x).u)⁻¹, by dsimp only; rw [map_one]; exact inv_one, fun x y ↦ ?_⟩
  have hmul := congrArg SymmTwist.u (map_mul σ x y)
  change (σ (x * y)).u = (σ x).u * (σ y).u * β (σ x).x (σ y).x at hmul
  rw [hsec x, hsec y] at hmul
  simp only [MonoidHom.one_apply, MulAut.one_apply, inv_inv, hmul]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel

end SymmetricTwoCocycle

section EtingofGelaki

variable {Q A k : Type*} [Group Q] [CommGroup A]

/-- The contragredient left action of `Q` on `A →* kˣ` induced by `act : Q →* MulAut A`:
`(dualAct act q χ) a = χ ((act q)⁻¹ a)`. -/
@[expose] def dualAct [CommMonoid k] (act : Q →* MulAut A) : Q →* MulAut (A →* kˣ) where
  toFun q :=
    { toFun := fun χ ↦ χ.comp (act q).symm.toMonoidHom
      invFun := fun χ ↦ χ.comp (act q).toMonoidHom
      left_inv := fun χ ↦ MonoidHom.ext fun a ↦ by simp
      right_inv := fun χ ↦ MonoidHom.ext fun a ↦ by simp
      map_mul' := fun _ _ ↦ MonoidHom.ext fun _ ↦ rfl }
  map_one' := MulEquiv.ext fun χ ↦ MonoidHom.ext fun a ↦ by
    change χ ((act 1).symm a) = χ a; rw [map_one]; rfl
  map_mul' p q := MulEquiv.ext fun χ ↦ MonoidHom.ext fun a ↦ by
    change χ ((act (p * q)).symm a) = χ ((act q).symm ((act p).symm a)); rw [map_mul]; rfl

@[simp, grind =] theorem dualAct_apply [CommMonoid k] (act : Q →* MulAut A) (q : Q)
    (χ : A →* kˣ) (a : A) : dualAct (k := k) act q χ a = χ ((act q)⁻¹ a) := rfl

theorem dualAct_inv_apply [CommMonoid k] (act : Q →* MulAut A) (q : Q)
    (χ : A →* kˣ) (a : A) : dualAct (k := k) act q⁻¹ χ a = χ (act q a) := by
  change χ ((act q⁻¹)⁻¹ a) = χ (act q a); rw [map_inv, inv_inv]

/-- A bicharacter `R : B → B → M` is `act`-invariant if `R (act q x) (act q y) = R x y`. -/
def IsInvariantBicharacter {B M : Type*} [CommGroup B]
    (act : Q →* MulAut B) (R : B → B → M) : Prop :=
  ∀ q x y, R (act q x) (act q y) = R x y

@[simp, grind =] theorem isInvariantBicharacter_iff {B M : Type*} [CommGroup B]
    {act : Q →* MulAut B} {R : B → B → M} :
    IsInvariantBicharacter act R ↔ ∀ q x y, R (act q x) (act q y) = R x y := Iff.rfl

/-- `b : Q → Q → A` is an *Etingof–Gelaki obstruction cocycle* for a bicharacter
`R : (A →* kˣ) → (A →* kˣ) → kˣ` under `act : Q →* MulAut A` if there exist a normalized
2-cocycle `α` lifting `R` and a normalized 1-cochain family `z : Q → (A →* kˣ) → kˣ` solving
`∂(z q) = (q • α) / α` whose defect `z p φ * z q (p⁻¹ • φ) * (z (p * q) φ)⁻¹` evaluates to
`φ (b p q)`. -/
def IsEtingofGelakiObstructionFor [CommMonoid k] (act : Q →* MulAut A)
    (R : (A →* kˣ) → (A →* kˣ) → kˣ) (b : Q → Q → A) : Prop :=
  ∃ (α : (A →* kˣ) → (A →* kˣ) → kˣ) (z : Q → (A →* kˣ) → kˣ),
    IsNormalizedTwoCocycle (1 : (A →* kˣ) →* MulAut kˣ) α ∧
      (∀ φ ψ, α φ ψ * (α ψ φ)⁻¹ = R φ ψ) ∧
      z 1 = (fun _ ↦ 1) ∧ (∀ q, z q 1 = 1) ∧
      (∀ q φ ψ, z q φ * z q ψ * (z q (φ * ψ))⁻¹ =
        α (dualAct act q⁻¹ φ) (dualAct act q⁻¹ ψ) * (α φ ψ)⁻¹) ∧
      (∀ p q φ, φ (b p q) = z p φ * z q (dualAct act p⁻¹ φ) * (z (p * q) φ)⁻¹)

@[simp, grind =] theorem isEtingofGelakiObstructionFor_iff [CommMonoid k]
    {act : Q →* MulAut A} {R : (A →* kˣ) → (A →* kˣ) → kˣ} {b : Q → Q → A} :
    IsEtingofGelakiObstructionFor act R b ↔
      ∃ (α : (A →* kˣ) → (A →* kˣ) → kˣ) (z : Q → (A →* kˣ) → kˣ),
        IsNormalizedTwoCocycle (1 : (A →* kˣ) →* MulAut kˣ) α ∧
          (∀ φ ψ, α φ ψ * (α ψ φ)⁻¹ = R φ ψ) ∧
          z 1 = (fun _ ↦ 1) ∧ (∀ q, z q 1 = 1) ∧
          (∀ q φ ψ, z q φ * z q ψ * (z q (φ * ψ))⁻¹ =
            α (dualAct act q⁻¹ φ) (dualAct act q⁻¹ ψ) * (α φ ψ)⁻¹) ∧
          (∀ p q φ, φ (b p q) = z p φ * z q (dualAct act p⁻¹ φ) * (z (p * q) φ)⁻¹) := Iff.rfl

/-- `b : Q → Q → A` is an *Etingof–Gelaki obstruction* over `k` for `act : Q →* MulAut A` if it
arises from some bicharacter `R` on `A →* kˣ`. -/
def IsEtingofGelakiObstruction [CommMonoid k] (act : Q →* MulAut A) (b : Q → Q → A) : Prop :=
  ∃ R : (A →* kˣ) → (A →* kˣ) → kˣ, IsEtingofGelakiObstructionFor act R b

@[simp, grind =] theorem isEtingofGelakiObstruction_iff [CommMonoid k]
    {act : Q →* MulAut A} {b : Q → Q → A} :
    IsEtingofGelakiObstruction (k := k) act b ↔
      ∃ R : (A →* kˣ) → (A →* kˣ) → kˣ, IsEtingofGelakiObstructionFor act R b := Iff.rfl

/-- The bicharacter `R` underlying an `IsEtingofGelakiObstructionFor` witness is alternating. -/
theorem IsEtingofGelakiObstructionFor.isAlternatingBicharacter [CommMonoid k]
    {act : Q →* MulAut A} {R : (A →* kˣ) → (A →* kˣ) → kˣ} {b : Q → Q → A}
    (hb : IsEtingofGelakiObstructionFor act R b) : CommGroup.IsAlternatingBicharacter R := by
  rcases hb with ⟨α, -, hα, hR, -⟩
  rw [show R = fun φ ψ ↦ α φ ψ * (α ψ φ)⁻¹ from funext fun φ ↦ funext fun ψ ↦ (hR φ ψ).symm]
  exact CommGroup.isAlternatingBicharacter_commutator_of_twoCocycle hα

/-- The bicharacter `R` underlying an `IsEtingofGelakiObstructionFor` witness is `Q`-invariant. -/
theorem IsEtingofGelakiObstructionFor.isInvariantBicharacter [CommMonoid k]
    {act : Q →* MulAut A} {R : (A →* kˣ) → (A →* kˣ) → kˣ} {b : Q → Q → A}
    (hb : IsEtingofGelakiObstructionFor act R b) : IsInvariantBicharacter (dualAct act) R := by
  rcases hb with ⟨α, z, -, hR, -, -, hz, -⟩
  intro q φ ψ
  have h1 := hz q⁻¹ φ ψ; have h2 := hz q⁻¹ ψ φ; rw [inv_inv] at h1 h2
  have hsymm : z q⁻¹ φ * z q⁻¹ ψ * (z q⁻¹ (φ * ψ))⁻¹ =
      z q⁻¹ ψ * z q⁻¹ φ * (z q⁻¹ (ψ * φ))⁻¹ := by rw [mul_comm (z q⁻¹ φ), mul_comm φ ψ]
  rw [h1, h2] at hsymm; rw [← hR, ← hR]; exact swap_mul_inv hsymm

/-- Every `IsEtingofGelakiObstructionFor` cocycle is a normalized 2-cocycle for `act`. -/
theorem IsEtingofGelakiObstructionFor.isNormalizedTwoCocycle [Field k] [IsAlgClosed k]
    [CharZero k] [Finite A] {act : Q →* MulAut A} {R : (A →* kˣ) → (A →* kˣ) → kˣ}
    {b : Q → Q → A} (hb : IsEtingofGelakiObstructionFor act R b) :
    IsNormalizedTwoCocycle act b := by
  have _ : NeZero ((Monoid.exponent A : ℕ) : k) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  rcases hb with ⟨α, z, -, -, hz1, -, -, hzb⟩
  refine ⟨fun q ↦ (CommGroup.forall_apply_eq_apply_iff A (M := k)).mp fun φ ↦ by simp [hzb, hz1],
    fun q ↦ (CommGroup.forall_apply_eq_apply_iff A (M := k)).mp fun φ ↦ by simp [hzb, hz1],
    fun p q r ↦ (CommGroup.forall_apply_eq_apply_iff A (M := k)).mp fun φ ↦ ?_⟩
  simp only [map_mul, ← dualAct_inv_apply act p φ, hzb]
  rw [show dualAct (k := k) act q⁻¹ (dualAct act p⁻¹ φ) = dualAct act (p * q)⁻¹ φ by
    rw [mul_inv_rev, map_mul, MulAut.mul_apply], mul_assoc p q r]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel

/-- Every `IsEtingofGelakiObstruction` cocycle is a normalized 2-cocycle for `act`. -/
theorem IsEtingofGelakiObstruction.isNormalizedTwoCocycle [Field k] [IsAlgClosed k]
    [CharZero k] [Finite A] {act : Q →* MulAut A} {b : Q → Q → A}
    (hb : IsEtingofGelakiObstruction (k := k) act b) : IsNormalizedTwoCocycle act b :=
  let ⟨_, hR⟩ := hb; hR.isNormalizedTwoCocycle

/-- Pullback of an `IsEtingofGelakiObstructionFor` witness along a group homomorphism. -/
theorem IsEtingofGelakiObstructionFor.comp {Q' : Type*} [Group Q'] [CommMonoid k]
    {act : Q →* MulAut A} {R : (A →* kˣ) → (A →* kˣ) → kˣ} {b : Q → Q → A}
    (hb : IsEtingofGelakiObstructionFor act R b) (φ : Q' →* Q) :
    IsEtingofGelakiObstructionFor (act.comp φ) R (fun p q ↦ b (φ p) (φ q)) := by
  rcases hb with ⟨α, z, hα, hR, hz1, hz_one, hz, hzb⟩
  have hda : ∀ q : Q', dualAct (k := k) (act.comp φ) q = dualAct act (φ q) := fun _ ↦
    MulEquiv.ext fun _ ↦ MonoidHom.ext fun _ ↦ rfl
  refine ⟨α, fun q ↦ z (φ q), hα, hR, by simp [hz1], fun q ↦ hz_one (φ q),
    fun q χ ψ ↦ by simpa [hda, map_inv] using hz (φ q) χ ψ,
    fun p q χ ↦ by simpa [hda, map_mul, map_inv] using hzb (φ p) (φ q) χ⟩

/-- Pullback of an `IsEtingofGelakiObstruction` witness along a group homomorphism. -/
theorem IsEtingofGelakiObstruction.comp {Q' : Type*} [Group Q'] [CommMonoid k]
    {act : Q →* MulAut A} {b : Q → Q → A}
    (hb : IsEtingofGelakiObstruction (k := k) act b) (φ : Q' →* Q) :
    IsEtingofGelakiObstruction (k := k) (act.comp φ) (fun p q ↦ b (φ p) (φ q)) :=
  let ⟨R, hR⟩ := hb; ⟨R, hR.comp φ⟩

/-- Given a `Q`-invariant alternating bicharacter `R` on `A →* kˣ` and any normalized 2-cocycle
lifting `α`, there exist a normalized 1-cochain witness `z : Q → (A →* kˣ) → kˣ` and a unique
normalized 2-cocycle `b : Q → Q → A` satisfying the Etingof–Gelaki equations. -/
theorem exists_coboundaryWitness_of_invariant_alternating [Field k] [IsAlgClosed k] [CharZero k]
    [Finite A] {act : Q →* MulAut A} {R : (A →* kˣ) → (A →* kˣ) → kˣ}
    (hRinv : IsInvariantBicharacter (dualAct act) R) {α : (A →* kˣ) → (A →* kˣ) → kˣ}
    (hα : IsNormalizedTwoCocycle (1 : (A →* kˣ) →* MulAut kˣ) α)
    (hlift : ∀ φ ψ, α φ ψ * (α ψ φ)⁻¹ = R φ ψ) :
    ∃ z : Q → (A →* kˣ) → kˣ,
      z 1 = (fun _ ↦ 1) ∧ (∀ q, z q 1 = 1) ∧
      (∀ q φ ψ, z q φ * z q ψ * (z q (φ * ψ))⁻¹ =
        α (dualAct act q⁻¹ φ) (dualAct act q⁻¹ ψ) * (α φ ψ)⁻¹) ∧
      ∃! b : Q → Q → A,
        IsNormalizedTwoCocycle act b ∧ IsEtingofGelakiObstructionFor act R b ∧
        ∀ p q φ, φ (b p q) = z p φ * z q (dualAct act p⁻¹ φ) * (z (p * q) φ)⁻¹ := by
  classical
  have _ : NeZero ((Monoid.exponent A : ℕ) : k) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hβ_cob : ∀ q : Q, IsTwoCoboundary (1 : (A →* kˣ) →* MulAut kˣ)
      (fun φ ψ ↦ α (dualAct act q⁻¹ φ) (dualAct act q⁻¹ ψ) * (α φ ψ)⁻¹) := fun q ↦
    isTwoCoboundary_of_symm ((hα.comp (dualAct act q⁻¹).toMonoidHom).mul hα.inv) fun φ ψ ↦
      swap_mul_inv (by rw [hlift, hlift]; exact hRinv q⁻¹ φ ψ)
  choose z₀ hz₀1 hz₀_eq using hβ_cob
  let z : Q → (A →* kˣ) → kˣ := fun q ↦ if q = 1 then (fun _ ↦ 1) else z₀ q
  have hz1 : z 1 = fun _ ↦ 1 := by simp [z]
  have hz_one : ∀ q, z q 1 = 1 := fun q ↦ by by_cases hq : q = 1 <;> simp [z, hq, hz₀1]
  have hz_eq : ∀ q φ ψ, z q φ * z q ψ * (z q (φ * ψ))⁻¹ =
      α (dualAct act q⁻¹ φ) (dualAct act q⁻¹ ψ) * (α φ ψ)⁻¹ := fun q φ ψ ↦ by
    by_cases hq : q = 1
    · subst hq; simp [z]
    · simpa [z, hq] using (hz₀_eq q φ ψ).symm
  let η : Q → Q → ((A →* kˣ) →* kˣ) := fun p q ↦
    { toFun := fun φ ↦ z p φ * z q (dualAct act p⁻¹ φ) * (z (p * q) φ)⁻¹
      map_one' := by simp [hz_one]
      map_mul' := fun φ ψ ↦ by
        have hcomp : ∀ χ : A →* kˣ,
            dualAct (k := k) act q⁻¹ (dualAct act p⁻¹ χ) = dualAct act (p * q)⁻¹ χ := fun χ ↦ by
          rw [mul_inv_rev, map_mul, MulAut.mul_apply]
        have hp' := ofMul_eq_of_mul_inv (hz_eq p φ ψ)
        have hq := hz_eq q (dualAct act p⁻¹ φ) (dualAct act p⁻¹ ψ)
        rw [hcomp φ, hcomp ψ, ← map_mul] at hq
        have hq' := ofMul_eq_of_mul_inv hq
        have hpq' := ofMul_eq_of_mul_inv (hz_eq (p * q) φ ψ)
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv, map_mul] at hp' hq' hpq' ⊢
        rw [hp', hq', hpq']; abel }
  let b : Q → Q → A := fun p q ↦ CommGroup.monoidHomMonoidHomEquiv A k (η p q)
  have hzb : ∀ p q φ, φ (b p q) = z p φ * z q (dualAct act p⁻¹ φ) * (z (p * q) φ)⁻¹ :=
    fun p q φ ↦ CommGroup.apply_monoidHomMonoidHomEquiv k φ (η p q)
  have hEG : IsEtingofGelakiObstructionFor act R b := ⟨α, z, hα, hlift, hz1, hz_one, hz_eq, hzb⟩
  refine ⟨z, hz1, hz_one, hz_eq, b, ⟨hEG.isNormalizedTwoCocycle, hEG, hzb⟩, ?_⟩
  rintro b' ⟨-, -, hzb'⟩
  funext p q
  exact (CommGroup.forall_apply_eq_apply_iff A (M := k)).mp fun φ ↦
    (hzb' p q φ).trans (hzb p q φ).symm

/-- Any two Etingof–Gelaki obstruction cocycles arising from the same bicharacter `R` are
cohomologous: `fun p q ↦ b₁ p q * (b₂ p q)⁻¹` is a 2-coboundary. -/
theorem isCohomologous_of_same_alternating [Field k] [IsAlgClosed k] [CharZero k] [Finite A]
    {act : Q →* MulAut A} {R : (A →* kˣ) → (A →* kˣ) → kˣ} {b₁ b₂ : Q → Q → A}
    (hb₁ : IsEtingofGelakiObstructionFor act R b₁)
    (hb₂ : IsEtingofGelakiObstructionFor act R b₂) :
    IsTwoCoboundary act (fun p q ↦ b₁ p q * (b₂ p q)⁻¹) := by
  have _ : NeZero ((Monoid.exponent A : ℕ) : k) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  rcases hb₁ with ⟨α₁, z₁, hα₁, hR₁, hz₁1, hz₁_one, hz₁, hzb₁⟩
  rcases hb₂ with ⟨α₂, z₂, hα₂, hR₂, hz₂1, hz₂_one, hz₂, hzb₂⟩
  obtain ⟨f, hf1, hα_eq⟩ := isTwoCoboundary_of_symm (hα₁.mul hα₂.inv) fun φ ψ ↦
    swap_mul_inv ((hR₁ φ ψ).trans (hR₂ φ ψ).symm)
  let ζ : Q → ((A →* kˣ) →* kˣ) := fun q ↦
    { toFun := fun φ ↦ z₁ q φ * (z₂ q φ)⁻¹ * (f (dualAct act q⁻¹ φ))⁻¹ * f φ
      map_one' := by simp [hz₁_one, hz₂_one, hf1]
      map_mul' := fun φ ψ ↦ by
        have h1' := ofMul_eq_of_mul_inv (hz₁ q φ ψ)
        have h2' := ofMul_eq_of_mul_inv (hz₂ q φ ψ)
        have hf := hα_eq φ ψ; have hfq := hα_eq (dualAct act q⁻¹ φ) (dualAct act q⁻¹ ψ)
        simp only [MonoidHom.one_apply, MulAut.one_apply] at hf hfq; rw [← map_mul] at hfq
        have hf' := ofMul_eq_of_mul_inv hf.symm; have hfq' := ofMul_eq_of_mul_inv hfq.symm
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv, map_mul] at h1' h2' hf' hfq' ⊢
        rw [h1', h2', hf', hfq']; abel }
  let a : Q → A := fun q ↦ CommGroup.monoidHomMonoidHomEquiv A k (ζ q)
  have ha_eval : ∀ q φ, φ (a q) = z₁ q φ * (z₂ q φ)⁻¹ * (f (dualAct act q⁻¹ φ))⁻¹ * f φ :=
    fun q φ ↦ CommGroup.apply_monoidHomMonoidHomEquiv k φ (ζ q)
  have ha1 : a 1 = 1 :=
    (CommGroup.forall_apply_eq_apply_iff A (M := k)).mp fun φ ↦ by simp [ha_eval, hz₁1, hz₂1]
  refine ⟨a, ha1, fun p q ↦ (CommGroup.forall_apply_eq_apply_iff A (M := k)).mp fun φ ↦ ?_⟩
  simp only [map_mul, map_inv, ← dualAct_inv_apply act p φ, ha_eval, hzb₁, hzb₂]
  have hcomp : ((dualAct (k := k) act q)⁻¹) (((dualAct (k := k) act p)⁻¹) φ) =
      ((dualAct (k := k) act p * dualAct (k := k) act q)⁻¹) φ := by
    rw [mul_inv_rev, MulAut.mul_apply]
  rw [hcomp]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel

/-- If `Odd (Nat.card A)`, every Etingof–Gelaki obstruction cocycle `b : Q → Q → A` is a
2-coboundary (via the `Q`-invariant lifting `α₀ φ ψ = R φ ψ ^ ((Nat.card A + 1) / 2)`). -/
theorem isTwoCoboundary_of_odd_card [Field k] [IsAlgClosed k] [CharZero k] [Finite A]
    {act : Q →* MulAut A} {b : Q → Q → A}
    (hodd : Odd (Nat.card A)) (hb : IsEtingofGelakiObstruction (k := k) act b) :
    IsTwoCoboundary act b := by
  have _ : NeZero ((Monoid.exponent A : ℕ) : k) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  rcases hb with ⟨R, hRb⟩
  have hRalt := hRb.isAlternatingBicharacter
  have hRinv := hRb.isInvariantBicharacter
  obtain ⟨m, hm⟩ := hodd
  let α₀ : (A →* kˣ) → (A →* kˣ) → kˣ := fun φ ψ ↦ R φ ψ ^ (m + 1)
  have hα₀_coc : IsNormalizedTwoCocycle (1 : (A →* kˣ) →* MulAut kˣ) α₀ :=
    ⟨fun ψ ↦ by simp [α₀, hRalt.map_one_left], fun φ ↦ by simp [α₀, hRalt.map_one_right],
      fun φ ψ η ↦ by
        simp only [MonoidHom.one_apply, MulAut.one_apply, α₀, hRalt.1, hRalt.2.1, mul_pow]
        rw [mul_comm (R ψ η ^ (m + 1)), mul_assoc, mul_comm (R φ ψ ^ (m + 1))]⟩
  have hα₀_lift : ∀ φ ψ, α₀ φ ψ * (α₀ ψ φ)⁻¹ = R φ ψ := fun φ ψ ↦ by
    let _ : Fintype (A →* kˣ) := Fintype.ofFinite (A →* kˣ)
    have hcard : Fintype.card (A →* kˣ) = Nat.card A := by
      rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A k]
    have hpow_card : R φ ψ ^ Nat.card A = 1 := by
      rw [← hcard, ← hRalt.map_pow_left, pow_card_eq_one, hRalt.map_one_left]
    simp only [α₀, hRalt.skew φ ψ, inv_pow, inv_inv, ← pow_add]
    rw [show (m + 1) + (m + 1) = Nat.card A + 1 by omega, pow_succ, hpow_card, one_mul]
  have htriv : IsEtingofGelakiObstructionFor act R (fun _ _ ↦ (1 : A)) :=
    ⟨α₀, fun _ _ ↦ 1, hα₀_coc, hα₀_lift, rfl, fun _ ↦ rfl,
      fun q φ ψ ↦ by dsimp only [α₀]; rw [hRinv q⁻¹ φ ψ]; simp, fun _ _ _ ↦ by simp⟩
  simpa using isCohomologous_of_same_alternating hRb htriv

end EtingofGelaki
end GroupCohomology
end SymmetricAndEtingofGelaki

section RigidityThreshold
namespace GroupCohomology

private theorem exists_involution_of_card_two {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 2) : ∃ q : G, q ≠ 1 ∧ q * q = 1 ∧ ∀ x : G, x = 1 ∨ x = q := by
  classical
  have _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q, hq_ne⟩ := exists_ne (1 : G)
  have hq_sq : q * q = 1 := by
    rw [← sq]; exact orderOf_dvd_iff_pow_eq_one.mp (hG ▸ orderOf_dvd_natCard q)
  refine ⟨q, hq_ne, hq_sq, fun x ↦ ?_⟩
  let _ : Fintype G := Fintype.ofFinite G
  have huniv : ({1, q} : Finset G) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_pair hq_ne.symm, Finset.card_univ, ← Nat.card_eq_fintype_card, hG])
  simpa using (huniv ▸ Finset.mem_univ x : x ∈ ({1, q} : Finset G))

private theorem zmodTwo_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private def zmodTwoSign {k : Type*} [Field k] (c : ZMod 2) : kˣ := (-1 : kˣ) ^ c.val

private theorem zmodTwoSign_zero {k : Type*} [Field k] : zmodTwoSign (k := k) 0 = 1 := by
  simp [zmodTwoSign, ZMod.val_zero]

private theorem zmodTwoSign_one {k : Type*} [Field k] : zmodTwoSign (k := k) 1 = -1 := by
  simp [zmodTwoSign, ZMod.val_one]

private theorem zmodTwoSign_add {k : Type*} [Field k] (a b : ZMod 2) :
    zmodTwoSign (k := k) (a + b) = zmodTwoSign a * zmodTwoSign b := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;>
    simp [zmodTwoSign_zero, zmodTwoSign_one, h2]

private theorem zmodTwoSign_sq {k : Type*} [Field k] (a : ZMod 2) :
    zmodTwoSign (k := k) a * zmodTwoSign a = 1 := by
  rcases zmodTwo_cases a with rfl | rfl <;> simp [zmodTwoSign_zero, zmodTwoSign_one]

variable {Q A k : Type*} [Group Q] [CommGroup A] [Finite A]
  [Field k] [IsAlgClosed k] [CharZero k]

private theorem v4_involution_trivial_obstruction {act : Q →* MulAut A}
    {R : (A →* kˣ) → (A →* kˣ) → kˣ} (hRalt : CommGroup.IsAlternatingBicharacter R)
    (hBcard : Nat.card (A →* kˣ) = 4) (hsq : ∀ φ : A →* kˣ, φ ^ 2 = 1)
    (hR1 : ¬ ∀ φ ψ : A →* kˣ, R φ ψ = 1) {τ : MulAut (A →* kˣ)} (hτ_ne1 : τ ≠ 1)
    (hτ_sq : τ * τ = 1) (hact_dich : ∀ q : Q, dualAct (k := k) act q = 1 ∨ dualAct act q = τ) :
    IsEtingofGelakiObstructionFor act R (fun _ _ ↦ (1 : A)) := by
  classical
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  obtain ⟨e₁, he₁_ne⟩ : ∃ e₁ : A →* kˣ, τ e₁ ≠ e₁ := by
    by_contra hfix; push Not at hfix; exact hτ_ne1 (MulEquiv.ext hfix)
  let e₂ : A →* kˣ := τ e₁
  have hτe₂ : τ e₂ = e₁ := by change (τ * τ) e₁ = e₁; rw [hτ_sq]; rfl
  have he₁1 : e₁ ≠ 1 := fun h ↦ he₁_ne (by simp [h])
  have he₂1 : e₂ ≠ 1 := fun h ↦ he₁1 (τ.injective (by simpa [e₂] using h))
  have he₁₂ : e₁ * e₂ ≠ 1 := fun h ↦ he₁_ne <|
    (eq_inv_of_mul_eq_one_right h).trans (inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq e₁))
  let φV : Multiplicative (ZMod 2 × ZMod 2) →* (A →* kˣ) :=
    { toFun := fun v ↦ e₁ ^ v.toAdd.1.val * e₂ ^ v.toAdd.2.val
      map_one' := by simp [ZMod.val_zero]
      map_mul' := fun u v ↦ by
        have hadd : ∀ (a b : ZMod 2) (g : A →* kˣ), g ^ 2 = 1 →
            g ^ (a + b).val = g ^ a.val * g ^ b.val := fun a b g hg ↦ by
          rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;>
            simp [h11, ZMod.val_zero, ZMod.val_one, ← sq, hg]
        change e₁ ^ (u.toAdd.1 + v.toAdd.1).val * e₂ ^ (u.toAdd.2 + v.toAdd.2).val =
          (e₁ ^ u.toAdd.1.val * e₂ ^ u.toAdd.2.val) * (e₁ ^ v.toAdd.1.val * e₂ ^ v.toAdd.2.val)
        rw [hadd _ _ e₁ (hsq e₁), hadd _ _ e₂ (hsq e₂)]; ac_rfl }
  have hφV_inj : Function.Injective φV := (injective_iff_map_eq_one φV).mpr fun v hv ↦ by
    rcases Equiv.surjective Multiplicative.ofAdd v with ⟨⟨a, b⟩, rfl⟩
    simp only [φV, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at hv
    rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl
    · rfl
    · exact absurd (by simpa [ZMod.val_zero, ZMod.val_one] using hv) he₂1
    · exact absurd (by simpa [ZMod.val_zero, ZMod.val_one] using hv) he₁1
    · exact absurd (by simpa [ZMod.val_zero, ZMod.val_one] using hv) he₁₂
  let eV : Multiplicative (ZMod 2 × ZMod 2) ≃* (A →* kˣ) := MulEquiv.ofBijective φV <|
    (Nat.bijective_iff_injective_and_card φV).mpr
      ⟨hφV_inj, by rw [hBcard, Nat.card_eq_fintype_card]; decide⟩
  have hτ_eV : ∀ v : Multiplicative (ZMod 2 × ZMod 2),
      eV.symm (τ (eV v)) = Multiplicative.ofAdd (v.toAdd.2, v.toAdd.1) := fun v ↦ by
    apply eV.injective; rw [eV.apply_symm_apply]
    change τ (e₁ ^ v.toAdd.1.val * e₂ ^ v.toAdd.2.val) = e₁ ^ v.toAdd.2.val * e₂ ^ v.toAdd.1.val
    rw [map_mul, map_pow, map_pow, hτe₂, mul_comm]
  have hReval : ∀ a₁ b₁ a₂ b₂ : ZMod 2,
      R (e₁ ^ a₁.val * e₂ ^ b₁.val) (e₁ ^ a₂.val * e₂ ^ b₂.val) =
        (R e₁ e₂ ^ b₂.val) ^ a₁.val * ((R e₁ e₂)⁻¹ ^ a₂.val) ^ b₁.val := fun a₁ b₁ a₂ b₂ ↦ by
    rw [hRalt.1, hRalt.2.1, hRalt.2.1, hRalt.map_pow_left, hRalt.map_pow_right,
      hRalt.map_pow_left, hRalt.map_pow_right, hRalt.map_pow_left, hRalt.map_pow_right,
      hRalt.map_pow_left, hRalt.map_pow_right, hRalt.2.2 e₁, hRalt.2.2 e₂, hRalt.skew e₁ e₂]; simp
  have hRe₁₂ : R e₁ e₂ = (-1 : kˣ) := by
    have hne : R e₁ e₂ ≠ 1 := fun h1 ↦ hR1 fun φ ψ ↦ by
      obtain ⟨u, rfl⟩ := eV.surjective φ; obtain ⟨v, rfl⟩ := eV.surjective ψ
      change R (e₁ ^ u.toAdd.1.val * e₂ ^ u.toAdd.2.val)
        (e₁ ^ v.toAdd.1.val * e₂ ^ v.toAdd.2.val) = 1
      rw [hReval, h1]; simp
    have hsqR : ((R e₁ e₂ : kˣ) : k) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← hRalt.map_pow_left, hsq e₁, hRalt.map_one_left]; rfl
    rcases sq_eq_one_iff.mp hsqR with h | h
    · exact absurd (Units.ext h) hne
    · exact Units.ext h
  let α₀ : (A →* kˣ) → (A →* kˣ) → kˣ :=
    fun φ ψ ↦ zmodTwoSign ((eV.symm φ).toAdd.1 * (eV.symm ψ).toAdd.2)
  have hα₀_coc : IsNormalizedTwoCocycle (1 : (A →* kˣ) →* MulAut kˣ) α₀ :=
    ⟨fun ψ ↦ by simp [α₀, zmodTwoSign_zero], fun φ ↦ by simp [α₀, zmodTwoSign_zero],
      fun φ ψ η ↦ by
        simp only [MonoidHom.one_apply, MulAut.one_apply, α₀, map_mul, toAdd_mul, Prod.fst_add,
          Prod.snd_add, add_mul, mul_add, zmodTwoSign_add]; ac_rfl⟩
  have hα₀_lift : ∀ φ ψ : A →* kˣ, α₀ φ ψ * (α₀ ψ φ)⁻¹ = R φ ψ := fun φ ψ ↦ by
    obtain ⟨u, rfl⟩ := eV.surjective φ; obtain ⟨v, rfl⟩ := eV.surjective ψ
    rcases Equiv.surjective Multiplicative.ofAdd u with ⟨⟨a₁, b₁⟩, rfl⟩
    rcases Equiv.surjective Multiplicative.ofAdd v with ⟨⟨a₂, b₂⟩, rfl⟩
    simp only [α₀, eV.symm_apply_apply, toAdd_ofAdd]
    change zmodTwoSign (a₁ * b₂) * (zmodTwoSign (a₂ * b₁))⁻¹ =
      R (e₁ ^ a₁.val * e₂ ^ b₁.val) (e₁ ^ a₂.val * e₂ ^ b₂.val)
    rw [hReval, hRe₁₂]
    rcases zmodTwo_cases a₁ with rfl | rfl <;> rcases zmodTwo_cases b₁ with rfl | rfl <;>
      rcases zmodTwo_cases a₂ with rfl | rfl <;> rcases zmodTwo_cases b₂ with rfl | rfl <;>
      simp [zmodTwoSign_zero, zmodTwoSign_one, ZMod.val_zero, ZMod.val_one]
  let w : (A →* kˣ) → kˣ := fun φ ↦ zmodTwoSign ((eV.symm φ).toAdd.1 * (eV.symm φ).toAdd.2)
  have hw_τ : ∀ φ : A →* kˣ, w (τ φ) = w φ := fun φ ↦ by
    obtain ⟨u, rfl⟩ := eV.surjective φ; simp [w, hτ_eV, mul_comm]
  have hw_cob : ∀ φ ψ : A →* kˣ, w φ * w ψ * (w (φ * ψ))⁻¹ = α₀ (τ φ) (τ ψ) * (α₀ φ ψ)⁻¹ := by
    intro φ ψ
    obtain ⟨u, rfl⟩ := eV.surjective φ; obtain ⟨v, rfl⟩ := eV.surjective ψ
    rcases Equiv.surjective Multiplicative.ofAdd u with ⟨⟨a₁, b₁⟩, rfl⟩
    rcases Equiv.surjective Multiplicative.ofAdd v with ⟨⟨a₂, b₂⟩, rfl⟩
    simp only [w, α₀, ← map_mul, eV.symm_apply_apply, hτ_eV, toAdd_ofAdd, toAdd_mul, Prod.fst_add,
      Prod.snd_add]
    rcases zmodTwo_cases a₁ with rfl | rfl <;> rcases zmodTwo_cases b₁ with rfl | rfl <;>
      rcases zmodTwo_cases a₂ with rfl | rfl <;> rcases zmodTwo_cases b₂ with rfl | rfl <;>
      simp [zmodTwoSign_zero, zmodTwoSign_one, h11]
  let z₀ : Q → (A →* kˣ) → kˣ := fun q ↦ if dualAct (k := k) act q = 1 then (fun _ ↦ 1) else w
  have hz₀_inv_w : ∀ p q : Q, ∀ φ : A →* kˣ, z₀ q (dualAct act p⁻¹ φ) = z₀ q φ := fun p q φ ↦ by
    by_cases hq : dualAct (k := k) act q = 1
    · simp [z₀, hq]
    · simp only [z₀, hq, ↓reduceIte]; rcases hact_dich p⁻¹ with hp | hp <;> simp [hp, hw_τ]
  refine ⟨α₀, z₀, hα₀_coc, hα₀_lift, by simp [z₀], fun q ↦ by
    by_cases hq : dualAct (k := k) act q = 1 <;> simp [z₀, hq, w, zmodTwoSign], fun q φ ψ ↦ ?_,
    fun p q φ ↦ ?_⟩
  · have hqinv : dualAct (k := k) act q⁻¹ = dualAct act q := by
      rcases hact_dich q with hq | hq
      · simp [hq]
      · rw [map_inv, hq]; exact inv_eq_of_mul_eq_one_right hτ_sq
    rw [hqinv]; rcases hact_dich q with hq | hq
    · simp [z₀, hq]
    · simp only [z₀, hq, hτ_ne1, ↓reduceIte]; exact hw_cob φ ψ
  · rw [hz₀_inv_w, map_one]
    rcases hact_dich p with hp | hp <;> rcases hact_dich q with hq | hq <;>
      simp [z₀, map_mul, hp, hq, hτ_ne1, hτ_sq, w, zmodTwoSign_sq]

private theorem isTwoCoboundary_of_card_eq_four_of_isPGroup {act : Q →* MulAut A} {b : Q → Q → A}
    (hP : IsPGroup 2 Q) (hA : Nat.card A = 4) (hb : IsEtingofGelakiObstruction (k := k) act b) :
    IsTwoCoboundary act b := by
  classical
  have _ : NeZero ((Monoid.exponent A : ℕ) : k) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  rcases hb with ⟨R, hRb⟩
  have hRalt := hRb.isAlternatingBicharacter
  have hBcard : Nat.card (A →* kˣ) = 4 := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A k, hA]
  by_cases hR1 : ∀ φ ψ : A →* kˣ, R φ ψ = 1
  · have htriv : IsEtingofGelakiObstructionFor act R (fun _ _ ↦ (1 : A)) :=
      ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, IsNormalizedTwoCocycle.one _, fun φ ψ ↦ by simp [hR1],
        rfl, fun _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
    simpa using isCohomologous_of_same_alternating hRb htriv
  have hB_not_cyc : ¬ IsCyclic (A →* kˣ) := fun hcyc ↦ hR1 fun φ ψ ↦ by
    obtain ⟨g, hg⟩ := hcyc.exists_generator; obtain ⟨m, rfl⟩ := hg φ; obtain ⟨n, rfl⟩ := hg ψ
    change R (g ^ m) (g ^ n) = 1
    rw [hRalt.map_zpow_left, hRalt.map_zpow_right, hRalt.2.2, one_zpow, one_zpow]
  have hsq : ∀ φ : A →* kˣ, φ ^ 2 = 1 := fun φ ↦ by
    have hdvd : orderOf φ ∣ 4 := hBcard ▸ orderOf_dvd_natCard φ
    have hne4 : orderOf φ ≠ 4 := fun h4 ↦ hB_not_cyc <|
      isCyclic_of_orderOf_eq_card φ (h4.trans hBcard.symm)
    have hord_pos := orderOf_pos φ; have hord_le := Nat.le_of_dvd (by norm_num) hdvd
    refine orderOf_dvd_iff_pow_eq_one.mp ?_
    have : orderOf φ = 1 ∨ orderOf φ = 2 ∨ orderOf φ = 3 := by omega
    rcases this with h | h | h
    · simp [h]
    · simp [h]
    · rw [h] at hdvd; exact absurd hdvd (by decide)
  let embAut : MulAut (A →* kˣ) →* Equiv.Perm {φ : A →* kˣ // φ ≠ 1} :=
    { toFun := fun σ ↦
        ⟨fun φ ↦ ⟨σ φ.1, fun h ↦ φ.2 (σ.injective (by simpa using h))⟩,
         fun φ ↦ ⟨σ.symm φ.1, fun h ↦ φ.2 (σ.symm.injective (by simpa using h))⟩,
         fun φ ↦ Subtype.ext (σ.symm_apply_apply φ.1),
         fun φ ↦ Subtype.ext (σ.apply_symm_apply φ.1)⟩
      map_one' := Equiv.ext fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Equiv.ext fun _ ↦ Subtype.ext rfl }
  have hembAut_inj : Function.Injective embAut := fun σ₁ σ₂ h ↦ MulEquiv.ext fun φ ↦ by
    by_cases hφ : φ = 1
    · simp [hφ]
    · exact congrArg Subtype.val (Equiv.congr_fun h ⟨φ, hφ⟩)
  have hAut_dvd_six : Nat.card (MulAut (A →* kˣ)) ∣ 6 := by
    let _ : Fintype (A →* kˣ) := Fintype.ofFinite (A →* kˣ)
    let _ : Fintype {φ : A →* kˣ // φ ≠ 1} := Fintype.ofFinite _
    have hcard3 : Nat.card {φ : A →* kˣ // φ ≠ 1} = 3 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        ← Nat.card_eq_fintype_card, hBcard]
    have hperm : Nat.card (Equiv.Perm {φ : A →* kˣ // φ ≠ 1}) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hcard3]; rfl
    rw [← hperm, Nat.card_congr (Equiv.ofInjective embAut hembAut_inj)]
    exact Subgroup.card_subgroup_dvd_card embAut.range
  have hrange_pg : IsPGroup 2 (dualAct (k := k) act).range := by
    rw [MonoidHom.range_eq_map]; exact (hP.to_subgroup ⊤).map (dualAct act)
  obtain ⟨r, hr⟩ := hrange_pg.exists_card_eq
  have hr_dvd_six : 2 ^ r ∣ 6 :=
    hr ▸ (Subgroup.card_subgroup_dvd_card (dualAct (k := k) act).range).trans hAut_dvd_six
  have hr_le : r ≤ 1 := by
    by_contra hgt; exact absurd ((four_dvd_two_pow (by omega)).trans hr_dvd_six) (by decide)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr_le with rfl | rfl
  · rw [pow_zero] at hr
    have htriv_act : ∀ q : Q, dualAct (k := k) act q = 1 := fun q ↦ by
      have hsub := (Nat.card_eq_one_iff_unique.mp hr).1
      exact congrArg Subtype.val
        (@Subsingleton.elim _ hsub ⟨dualAct act q, ⟨q, rfl⟩⟩ ⟨1, one_mem _⟩)
    obtain ⟨α₀, hα₀, -, -, hlift⟩ := CommGroup.exists_twoCocycle_of_isAlternatingBicharacter hRalt
    have htriv : IsEtingofGelakiObstructionFor act R (fun _ _ ↦ (1 : A)) :=
      ⟨α₀, fun _ _ ↦ 1, hα₀, hlift, rfl, fun _ ↦ rfl,
        fun q φ ψ ↦ by simp [htriv_act q⁻¹], fun _ _ _ ↦ by simp⟩
    simpa using isCohomologous_of_same_alternating hRb htriv
  · rw [pow_one] at hr
    obtain ⟨⟨τ, _⟩, hτ_ne, hτ_sq', hdich'⟩ := exists_involution_of_card_two hr
    simpa using isCohomologous_of_same_alternating hRb
      (v4_involution_trivial_obstruction hRalt hBcard hsq hR1 (fun h ↦ hτ_ne (Subtype.ext h))
        (congrArg Subtype.val hτ_sq') fun q ↦
          (hdich' ⟨dualAct act q, ⟨q, rfl⟩⟩).imp (congrArg Subtype.val) (congrArg Subtype.val))

/-- **Theorem A (`|A| = 4` Rigidity)**: if `Nat.card A = 4`, then every Etingof–Gelaki
obstruction cocycle `b : Q → Q → A` is a 2-coboundary. -/
theorem isTwoCoboundary_of_card_eq_four [Finite Q] {act : Q →* MulAut A} {b : Q → Q → A}
    (hA : Nat.card A = 4) (hb : IsEtingofGelakiObstruction (k := k) act b) :
    IsTwoCoboundary act b := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := Q)
  have hcop : Nat.Coprime P.toSubgroup.index (Nat.card A) := by
    rw [hA, show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr P.not_dvd_index).symm.pow_right 2
  exact isTwoCoboundary_of_restrict_coprime P.toSubgroup hb.isNormalizedTwoCocycle hcop <|
    isTwoCoboundary_of_card_eq_four_of_isPGroup P.isPGroup hA (hb.comp P.toSubgroup.subtype)

/-- **Theorem B (`|Q_2| ≤ 2` Rigidity)**: if `A` is a finite abelian 2-group and
`¬ (4 ∣ Nat.card Q)`, then every Etingof–Gelaki obstruction cocycle `b : Q → Q → A` is a
2-coboundary. -/
theorem isTwoCoboundary_of_sylowTwo_le_two [Finite Q] {act : Q →* MulAut A} {b : Q → Q → A}
    (hA2 : ∃ t : ℕ, Nat.card A = 2 ^ t) (hQ4 : ¬ (4 ∣ Nat.card Q))
    (hb : IsEtingofGelakiObstruction (k := k) act b) :
    IsTwoCoboundary act b := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : NeZero ((Monoid.exponent A : ℕ) : k) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := Q)
  obtain ⟨t, ht⟩ := hA2
  have hcop : Nat.Coprime P.toSubgroup.index (Nat.card A) := by
    rw [ht]; exact (Nat.prime_two.coprime_iff_not_dvd.mpr P.not_dvd_index).symm.pow_right t
  refine isTwoCoboundary_of_restrict_coprime P.toSubgroup hb.isNormalizedTwoCocycle hcop ?_
  set actP := act.comp P.toSubgroup.subtype
  set bP : P.toSubgroup → P.toSubgroup → A := fun x y ↦ b x y
  have hbP : IsEtingofGelakiObstruction (k := k) actP bP := hb.comp P.toSubgroup.subtype
  obtain ⟨s, hs⟩ := P.isPGroup.exists_card_eq
  have hs_le : s ≤ 1 := by
    by_contra hgt
    exact hQ4 <|
      (hs ▸ four_dvd_two_pow (by omega)).trans (Subgroup.card_subgroup_dvd_card P.toSubgroup)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs_le with rfl | rfl
  · rw [pow_zero] at hs
    have hsub : Subsingleton P.toSubgroup := (Nat.card_eq_one_iff_unique.mp hs).1
    refine ⟨fun _ ↦ 1, rfl, fun x y ↦ ?_⟩
    rw [Subsingleton.elim x 1, Subsingleton.elim y 1]
    simpa [bP] using hb.isNormalizedTwoCocycle.1 1
  · rw [pow_one] at hs
    obtain ⟨q, hq_ne, hq_sq, hP_dich⟩ := exists_involution_of_card_two hs
    have hq_inv : q⁻¹ = q := inv_eq_of_mul_eq_one_right hq_sq
    let normHom : A →* A :=
      { toFun := fun a ↦ a * actP q a, map_one' := by simp,
        map_mul' := fun _ _ ↦ by rw [map_mul]; ac_rfl }
    have hmem_norm : bP q q ∈ normHom.range := by
      rw [← CommGroup.forall_monoidHom_apply_eq_one_iff k normHom.range]
      intro χ hχ
      have hχ_inv : dualAct (k := k) actP q χ = χ⁻¹ := by
        ext a
        have h1 : χ a * χ (actP q a) = 1 := by
          simpa [normHom, map_mul] using hχ (normHom a) ⟨a, rfl⟩
        have h2 : dualAct (k := k) actP q χ a = χ (actP q a) := by
          simpa [hq_inv] using dualAct_inv_apply (k := k) actP q χ a
        exact congrArg Units.val (h2.trans (eq_inv_of_mul_eq_one_right h1))
      rcases hbP with ⟨R, hRbP⟩
      have hRalt := hRbP.isAlternatingBicharacter
      rcases hRbP with ⟨α, z, -, hRlift, hz1, hz_one, hz_eq, hzb⟩
      have hval := hzb q q χ
      rw [hq_sq, hz1, hq_inv, hχ_inv, inv_one, mul_one] at hval
      have hcob := hz_eq q χ χ⁻¹
      rw [mul_inv_cancel, hz_one q, inv_one, mul_one, hq_inv, hχ_inv, map_inv, hχ_inv,
        inv_inv] at hcob
      rw [hval, hcob, hRlift, hRalt.map_inv_left, hRalt.2.2, inv_one]
    obtain ⟨a₀, ha₀⟩ := hmem_norm
    refine ⟨fun x ↦ if x = 1 then 1 else a₀, by simp, fun x y ↦ ?_⟩
    rcases hP_dich x with rfl | rfl <;> rcases hP_dich y with rfl | rfl
    · simpa [bP] using hb.isNormalizedTwoCocycle.1 1
    · simpa [bP, hq_ne] using hb.isNormalizedTwoCocycle.1 (y : Q)
    · simpa [bP, hq_ne] using hb.isNormalizedTwoCocycle.2.1 (x : Q)
    · simp only [hq_ne, ↓reduceIte, hq_sq, inv_one, mul_one]; exact ha₀.symm

/-- **Universal Order-64 Threshold Theorem**: if `A` is a finite abelian 2-group, `R` is a
nondegenerate alternating bicharacter on `A →* kˣ`, and `b : Q → Q → A` is an Etingof–Gelaki
obstruction for `R` that is not a 2-coboundary, then
`16 ∣ Nat.card A ∧ 4 ∣ Nat.card Q ∧ 64 ∣ Nat.card A * Nat.card Q`. -/
theorem sixty_four_dvd_of_nontrivial_obstruction [Finite Q] {act : Q →* MulAut A}
    {R : (A →* kˣ) → (A →* kˣ) → kˣ} {b : Q → Q → A}
    (hA2 : ∃ t : ℕ, Nat.card A = 2 ^ t) (hRnd : CommGroup.IsNondegenerateBicharacter R)
    (hb : IsEtingofGelakiObstructionFor act R b) (hnt : ¬ IsTwoCoboundary act b) :
    16 ∣ Nat.card A ∧ 4 ∣ Nat.card Q ∧ 64 ∣ Nat.card A * Nat.card Q := by
  have _ : NeZero ((Monoid.exponent A : ℕ) : k) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hEG : IsEtingofGelakiObstruction (k := k) act b := ⟨R, hb⟩
  have hQ4 : 4 ∣ Nat.card Q := by
    by_contra hQ; exact hnt (isTwoCoboundary_of_sylowTwo_le_two hA2 hQ hEG)
  have hAne4 : Nat.card A ≠ 4 := fun h4 ↦ hnt (isTwoCoboundary_of_card_eq_four h4 hEG)
  have _ : Nontrivial A := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnt ⟨fun _ ↦ 1, rfl, fun _ _ ↦ Subsingleton.elim _ _⟩
  have hBcard : Nat.card (A →* kˣ) = Nat.card A :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A k
  have _ : Nontrivial (A →* kˣ) :=
    Finite.one_lt_card_iff_nontrivial.mp (hBcard.symm ▸ Finite.one_lt_card)
  have hA16 : 16 ∣ Nat.card A := by
    rw [← hBcard]
    exact CommGroup.sixteen_dvd_card_of_nondegenerate_alternating_twoGroup_ne_four
      (hBcard.symm ▸ hA2) (hBcard.symm ▸ hAne4) hb.isAlternatingBicharacter hRnd
  exact ⟨hA16, hQ4, mul_dvd_mul hA16 hQ4⟩

end GroupCohomology
end RigidityThreshold

section ConcreteWitnesses
namespace GroupCohomology

private theorem neg_one_complex_unit_ne_one : (-1 : ℂˣ) ≠ 1 := fun h ↦ by
  have h' : (-1 : ℂ) = 1 := congrArg Units.val h; norm_num at h'

/-- Non-vacuity and non-tautology witness on `Multiplicative (ZMod 2 × ZMod 2)` over `ℂ`:
the Klein four-group admits a nondegenerate alternating bicharacter, a degenerate alternating
bicharacter, and a non-alternating pairing into `ℂˣ`. -/
theorem exists_nondegenerate_alternating_witness_v4_complex :
    (∃ R : Multiplicative (ZMod 2 × ZMod 2) → Multiplicative (ZMod 2 × ZMod 2) → ℂˣ,
      CommGroup.IsAlternatingBicharacter R ∧ CommGroup.IsNondegenerateBicharacter R) ∧
    (∃ R : Multiplicative (ZMod 2 × ZMod 2) → Multiplicative (ZMod 2 × ZMod 2) → ℂˣ,
      CommGroup.IsAlternatingBicharacter R ∧ ¬ CommGroup.IsNondegenerateBicharacter R) ∧
    (∃ R : Multiplicative (ZMod 2 × ZMod 2) → Multiplicative (ZMod 2 × ZMod 2) → ℂˣ,
      ¬ CommGroup.IsAlternatingBicharacter R) := by
  let R : Multiplicative (ZMod 2 × ZMod 2) → Multiplicative (ZMod 2 × ZMod 2) → ℂˣ :=
    fun x y ↦ zmodTwoSign (x.toAdd.1 * y.toAdd.2 + x.toAdd.2 * y.toAdd.1)
  refine ⟨⟨R, ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨c, d⟩ ↦ ?_, fun ⟨a, b⟩ ⟨c₁, d₁⟩ ⟨c₂, d₂⟩ ↦ ?_, fun x ↦ ?_⟩,
    fun x hx ↦ ?_⟩, ⟨fun _ _ ↦ 1, CommGroup.IsAlternatingBicharacter.one, fun hnd ↦ ?_⟩,
    ⟨fun _ _ ↦ -1, fun h ↦ neg_one_complex_unit_ne_one (h.2.2 1)⟩⟩
  · change zmodTwoSign ((a₁ + a₂) * d + (b₁ + b₂) * c) =
      zmodTwoSign (a₁ * d + b₁ * c) * zmodTwoSign (a₂ * d + b₂ * c)
    rw [← zmodTwoSign_add]; congr 1; ring
  · change zmodTwoSign (a * (d₁ + d₂) + b * (c₁ + c₂)) =
      zmodTwoSign (a * d₁ + b * c₁) * zmodTwoSign (a * d₂ + b * c₂)
    rw [← zmodTwoSign_add]; congr 1; ring
  · rcases Equiv.surjective Multiplicative.ofAdd x with ⟨⟨a, b⟩, rfl⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;>
      simp [R, zmodTwoSign_zero, h11]
  · rcases Equiv.surjective Multiplicative.ofAdd x with ⟨⟨a, b⟩, rfl⟩
    have hcontra : ∀ y, R (Multiplicative.ofAdd (a, b)) y = -1 → False := fun y hy ↦
      neg_one_complex_unit_ne_one (hy.symm.trans (hx y))
    rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl
    · rfl
    · exact absurd (by simp [R, zmodTwoSign_one]) (hcontra (Multiplicative.ofAdd (1, 0)))
    · exact absurd (by simp [R, zmodTwoSign_one]) (hcontra (Multiplicative.ofAdd (0, 1)))
    · exact absurd (by simp [R, zmodTwoSign_one]) (hcontra (Multiplicative.ofAdd (1, 0)))
  · have h1 := hnd (Multiplicative.ofAdd (1, 0)) (fun _ ↦ rfl)
    exact absurd (congrArg (fun x : Multiplicative (ZMod 2 × ZMod 2) ↦ x.toAdd.1) h1) (by decide)

/-- Non-vacuity and non-tautology witness on `Multiplicative (ZMod 2 × ZMod 2)` over `ℂ`:
there exist a normalized 2-cocycle that is not a 2-coboundary, a 2-coboundary, and a function
that is not a normalized 2-cocycle. -/
theorem exists_normalizedTwoCocycle_not_coboundary_v4_complex :
    (∃ α : Multiplicative (ZMod 2 × ZMod 2) → Multiplicative (ZMod 2 × ZMod 2) → ℂˣ,
      IsNormalizedTwoCocycle (1 : Multiplicative (ZMod 2 × ZMod 2) →* MulAut ℂˣ) α ∧
      ¬ IsTwoCoboundary (1 : Multiplicative (ZMod 2 × ZMod 2) →* MulAut ℂˣ) α) ∧
    (∃ α : Multiplicative (ZMod 2 × ZMod 2) → Multiplicative (ZMod 2 × ZMod 2) → ℂˣ,
      IsTwoCoboundary (1 : Multiplicative (ZMod 2 × ZMod 2) →* MulAut ℂˣ) α) ∧
    (∃ α : Multiplicative (ZMod 2 × ZMod 2) → Multiplicative (ZMod 2 × ZMod 2) → ℂˣ,
      ¬ IsNormalizedTwoCocycle (1 : Multiplicative (ZMod 2 × ZMod 2) →* MulAut ℂˣ) α) := by
  let α : Multiplicative (ZMod 2 × ZMod 2) → Multiplicative (ZMod 2 × ZMod 2) → ℂˣ :=
    fun x y ↦ zmodTwoSign (x.toAdd.1 * y.toAdd.2)
  refine ⟨⟨α, ⟨fun y ↦ by simp [α, zmodTwoSign_zero], fun x ↦ by simp [α, zmodTwoSign_zero],
      fun x y z ↦ ?_⟩, ?_⟩, ⟨fun _ _ ↦ 1, IsTwoCoboundary.one _⟩,
    ⟨fun _ _ ↦ -1, fun h ↦ neg_one_complex_unit_ne_one (h.1 1)⟩⟩
  · change zmodTwoSign (y.toAdd.1 * z.toAdd.2) * zmodTwoSign (x.toAdd.1 * (y.toAdd.2 + z.toAdd.2)) =
      zmodTwoSign (x.toAdd.1 * y.toAdd.2) * zmodTwoSign ((x.toAdd.1 + y.toAdd.1) * z.toAdd.2)
    rw [mul_add, add_mul, zmodTwoSign_add, zmodTwoSign_add]; ac_rfl
  · rintro ⟨f, -, hf⟩
    have h1 := hf (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1))
    have h2 := hf (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0))
    simp only [MonoidHom.one_apply, MulAut.one_apply] at h1 h2
    have hsymm : α (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) =
        α (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0)) := by
      rw [h1, h2, mul_comm (f _), mul_comm (Multiplicative.ofAdd (1, 0))]
    simp [α, zmodTwoSign_zero, zmodTwoSign_one] at hsymm

/-- Active positive and negative witness for `IsEtingofGelakiObstruction` on
`A = Multiplicative (ZMod 2 × ZMod 2)` with the coordinate-swap action of
`Q = Multiplicative (ZMod 2)` over `ℂ`. -/
theorem exists_etingofGelakiObstruction_witness_v4_complex :
    ∃ (act : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2 × ZMod 2))),
      (∃ b, IsEtingofGelakiObstruction (k := ℂ) act b) ∧
      (∃ b, ¬ IsEtingofGelakiObstruction (k := ℂ) act b) ∧
      (∀ b, IsEtingofGelakiObstruction (k := ℂ) act b → IsTwoCoboundary act b) := by
  let swapAut : MulAut (Multiplicative (ZMod 2 × ZMod 2)) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (x.toAdd.2, x.toAdd.1)
      invFun := fun x ↦ Multiplicative.ofAdd (x.toAdd.2, x.toAdd.1)
      left_inv := fun x ↦ by cases x; rfl
      right_inv := fun x ↦ by cases x; rfl
      map_mul' := fun x y ↦ by cases x; cases y; rfl }
  let act : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2 × ZMod 2)) :=
    { toFun := fun q ↦ if q.toAdd = 1 then swapAut else 1
      map_one' := by simp
      map_mul' := fun p q ↦ MulEquiv.ext fun x ↦ by
        rcases Equiv.surjective Multiplicative.ofAdd p with ⟨a, rfl⟩
        rcases Equiv.surjective Multiplicative.ofAdd q with ⟨b, rfl⟩
        rcases Equiv.surjective Multiplicative.ofAdd x with ⟨⟨c, d⟩, rfl⟩
        have h01 : (0 : ZMod 2) ≠ 1 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;>
          simp [swapAut, h01, h11] }
  have hA4 : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨act,
    ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, IsNormalizedTwoCocycle.one _,
      fun _ _ ↦ by simp, rfl, fun _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩,
    ⟨fun _ _ ↦ Multiplicative.ofAdd (1, 0), fun hEG ↦ ?_⟩,
    fun b hb ↦ isTwoCoboundary_of_card_eq_four hA4 hb⟩
  have h1 : (Multiplicative.ofAdd (1, 0) : Multiplicative (ZMod 2 × ZMod 2)) = 1 :=
    hEG.isNormalizedTwoCocycle.1 1
  exact absurd (congrArg (fun x : Multiplicative (ZMod 2 × ZMod 2) ↦ x.toAdd.1) h1) (by decide)

end GroupCohomology
end ConcreteWitnesses
