module

public import PaperLib.Logic.Constructive.BrouwerTree

/-!
# Constructive Ordinal Exponentiation and `ε₀` for Brouwer Trees

This module develops constructive ordinal exponentiation base `ω` (`omegaPow`) and the first
fixed point `ε₀` (`epsilonZero`) on any `Constructive.BrouwerTree`, without `Classical.choice`
(using only `propext` and `Quot.sound` via `subsingletonInd` and `le_antisymm`).

It establishes the algebraic laws of ordinal multiplication (`mul_one`, `mul_add`, `mul_assoc`),
right cancellation of left multiplication by `ω` (`omega_mul_le_cancel`), monotonicity and
homomorphism laws for `omegaPow` (`omegaPow_mono`, `omegaPow_strictMono`, `le_omegaPow`,
`omegaPow_natEmbed_eq_powNat`, `omegaPow_add`), additive principality of `ω^ β`
(`add_omegaPow_eq_of_lt`), and the `ω`-tower construction of `ε₀` (`omegaTower`, `epsilonZero`,
`omegaPow_epsilonZero`).

## Main declarations

- `Constructive.BrouwerTree.mul_one`, `Constructive.BrouwerTree.mul_add`,
  `Constructive.BrouwerTree.mul_assoc`: unit, right-distributivity, and associativity laws for
  ordinal multiplication.
- `Constructive.BrouwerTree.omega_mul_le_cancel`: cancellation of left multiplication by `ω`.
- `Constructive.BrouwerTree.omegaPow`: constructive ordinal exponentiation `α ↦ ω^ α`.
- `Constructive.BrouwerTree.omegaPow_strictMono`, `Constructive.BrouwerTree.omegaPow_add`,
  `Constructive.BrouwerTree.add_omegaPow_eq_of_lt`: order, addition-to-multiplication, and
  additive principality theorems for `omegaPow`.
- `Constructive.BrouwerTree.omegaTower`, `Constructive.BrouwerTree.epsilonZero`,
  `Constructive.BrouwerTree.omegaPow_epsilonZero`: the `ω`-tower and fixed point `ε₀ = ω^ ε₀`.
-/

public section

namespace Constructive.BrouwerTree

open scoped Constructive

universe u

section MultiplicativeAlgebra

variable {B : Type u} [BrouwerTree B]

private theorem eq_zero_or_zero_lt (α : B) : α = zero ∨ zero < α := by
  cases omegaLeOrLtOmega α with
  | inl w =>
    rcases w with ⟨_ | n, hn⟩
    · exact Or.inl (hn.down.trans natEmbed_zero)
    · exact Or.inr ((lt_def zero α).mpr (by
        rw [hn.down, natEmbed_succ]
        exact le_succ_mono (le_zero _)))
  | inr hω =>
    have hz : (zero : B) < omega B := by
      rw [← natEmbed_zero]
      exact natEmbed_lt_omega 0
    exact Or.inr (lt_of_lt_of_le hz hω.down)

private theorem isLimit_limit (f : ℕ → B) (hf : ∀ n, succ (f n) ≤ f (n + 1)) :
    (IsLimit (limit f hf)).Holds :=
  ⟨HProp.hExistsIntro ⟨f, hf⟩ ⟨⟨rfl⟩⟩⟩

private theorem isZeroOrLimit_of_eq_zero_or_isLimit {x : B}
    (h : x = zero ∨ (IsLimit x).Holds) : (IsZeroOrLimit x).Holds := by
  rcases h with rfl | hl
  · exact ⟨HProp.hOrInl ⟨⟨rfl⟩⟩⟩
  · exact hl.elim fun c ↦ ⟨HProp.hOrInr c⟩

/-- Right unit law for ordinal multiplication: `mul α (succ zero) = α`. -/
theorem mul_one (α : B) : mul α (succ zero) = α := by
  rw [mul_succ_eq, mul_zero, zero_add]

/-- Right distributivity of ordinal multiplication over addition:
`mul α (add β γ) = add (mul α β) (mul α γ)`. -/
theorem mul_add (α β γ : B) : mul α (add β γ) = add (mul α β) (mul α γ) := by
  rcases eq_zero_or_zero_lt α with rfl | hα
  · rw [zero_mul, zero_mul, zero_mul, add_zero]
  · refine propInd (P := fun x ↦ mul α (add β x) = add (mul α β) (mul α x)) ?_ ?_ ?_ γ
    · rw [add_zero, mul_zero, add_zero]
    · intro x ih
      rw [add_succ, mul_succ_eq, mul_succ_eq, ih, add_assoc]
    · intro f hf ih
      have h1 : ∀ n, succ (add β (f n)) ≤ add β (f (n + 1)) :=
        fun n ↦ (lt_def _ _).mp (add_lt_add_right β ((lt_def _ _).mpr (hf n)))
      have h2 : ∀ n, succ (mul α (add β (f n))) ≤ mul α (add β (f (n + 1))) :=
        fun n ↦ (lt_def _ _).mp (mul_lt_mul_right hα ((lt_def _ _).mpr (h1 n)))
      have h3 : ∀ n, succ (mul α (f n)) ≤ mul α (f (n + 1)) :=
        fun n ↦ (lt_def _ _).mp (mul_lt_mul_right hα ((lt_def _ _).mpr (hf n)))
      have h4 : ∀ n, succ (add (mul α β) (mul α (f n))) ≤ add (mul α β) (mul α (f (n + 1))) :=
        fun n ↦ (lt_def _ _).mp (add_lt_add_right (mul α β) ((lt_def _ _).mpr (h3 n)))
      rw [add_limit β f hf h1, mul_limit hα _ h1 h2, mul_limit hα f hf h3,
        add_limit (mul α β) _ h3 h4]
      exact bisim h2 h4 (fun n ↦ ⟨n, by rw [ih n]; exact le_refl _⟩)
        (fun n ↦ ⟨n, by rw [ih n]; exact le_refl _⟩)

/-- Associativity of ordinal multiplication:
`mul (mul α β) γ = mul α (mul β γ)`. -/
theorem mul_assoc (α β γ : B) : mul (mul α β) γ = mul α (mul β γ) := by
  rcases eq_zero_or_zero_lt α with rfl | hα
  · rw [zero_mul, zero_mul, zero_mul]
  · rcases eq_zero_or_zero_lt β with rfl | hβ
    · rw [mul_zero, zero_mul, mul_zero]
    · have hαβ : zero < mul α β := by
        have hle : α ≤ mul α β := by
          have h := mul_le_mul (le_refl α) ((lt_def _ _).mp hβ)
          rwa [mul_one] at h
        exact lt_of_lt_of_le hα hle
      refine propInd (P := fun x ↦ mul (mul α β) x = mul α (mul β x)) ?_ ?_ ?_ γ
      · rw [mul_zero, mul_zero, mul_zero]
      · intro x ih
        rw [mul_succ_eq, mul_succ_eq, mul_add, ih]
      · intro f hf ih
        have h1 : ∀ n, succ (mul (mul α β) (f n)) ≤ mul (mul α β) (f (n + 1)) :=
          fun n ↦ (lt_def _ _).mp (mul_lt_mul_right hαβ ((lt_def _ _).mpr (hf n)))
        have h2 : ∀ n, succ (mul β (f n)) ≤ mul β (f (n + 1)) :=
          fun n ↦ (lt_def _ _).mp (mul_lt_mul_right hβ ((lt_def _ _).mpr (hf n)))
        have h3 : ∀ n, succ (mul α (mul β (f n))) ≤ mul α (mul β (f (n + 1))) :=
          fun n ↦ (lt_def _ _).mp (mul_lt_mul_right hα ((lt_def _ _).mpr (h2 n)))
        rw [mul_limit hαβ f hf h1, mul_limit hβ f hf h2, mul_limit hα _ h2 h3]
        exact bisim h1 h3 (fun n ↦ ⟨n, by rw [ih n]; exact le_refl _⟩)
          (fun n ↦ ⟨n, by rw [ih n]; exact le_refl _⟩)

/-- `0` is strictly below `ω`. -/
theorem zero_lt_omega : (zero : B) < omega B := by
  rw [← natEmbed_zero]
  exact natEmbed_lt_omega 0

/-- `1` is strictly below `ω`. -/
theorem one_lt_omega : succ (zero : B) < omega B := by
  rw [← natEmbed_zero, ← natEmbed_succ 0]
  exact natEmbed_lt_omega 1

/-- Every positive finite multiple `ω * (k + 1)` is a limit ordinal. -/
theorem isLimit_omega_mul_succ (k : ℕ) :
    (IsLimit (mul (omega B) (natEmbed B (k + 1)))).Holds := by
  rw [natEmbed_succ, mul_succ_eq]
  exact isLimit_add_omega _

/-- Every left multiple `ω * x` is either obtained at `x = 0` or is a limit ordinal. -/
theorem omega_mul_isZero_or_isLimit (x : B) :
    x = zero ∨ (IsLimit (mul (omega B) x)).Holds := by
  refine propInd (P := fun z ↦ z = zero ∨ (IsLimit (mul (omega B) z)).Holds) ?_ ?_ ?_ x
  · exact Or.inl rfl
  · intro z _
    rw [mul_succ_eq]
    exact Or.inr (isLimit_add_omega _)
  · intro f hf _
    have hh : ∀ n, succ (mul (omega B) (f n)) ≤ mul (omega B) (f (n + 1)) :=
      fun n ↦ (lt_def _ _).mp (mul_lt_mul_right zero_lt_omega ((lt_def _ _).mpr (hf n)))
    rw [mul_limit zero_lt_omega f hf hh]
    exact Or.inr (isLimit_limit _ hh)

/-- Left cancellation for `ω * x ≤ ω * y`. -/
theorem omega_mul_le_cancel {x y : B} (h : mul (omega B) x ≤ mul (omega B) y) : x ≤ y := by
  suffices key : ∀ a b : B, mul (omega B) a ≤ mul (omega B) b → a ≤ b from key x y h
  refine propInd (P := fun a ↦ ∀ b : B, mul (omega B) a ≤ mul (omega B) b → a ≤ b) ?_ ?_ ?_
  · intro _ _
    exact le_zero _
  · intro a iha
    refine propInd (P := fun b ↦ mul (omega B) (succ a) ≤ mul (omega B) b → succ a ≤ b) ?_ ?_ ?_
    · intro hle
      rw [mul_succ_eq, mul_zero] at hle
      have hbad : (zero : B) < zero :=
        lt_of_lt_of_le zero_lt_omega (le_trans (le_add_left _ (omega B)) hle)
      exact False.elim (not_succ_le_zero zero ((lt_def _ _).mp hbad))
    · intro b _ hle
      rw [mul_succ_eq, mul_succ_eq] at hle
      have hzl : (IsZeroOrLimit (mul (omega B) a)).Holds :=
        isZeroOrLimit_of_eq_zero_or_isLimit
          ((omega_mul_isZero_or_isLimit a).imp (fun h0 ↦ by rw [h0, mul_zero]) id)
      exact le_succ_mono (iha b (add_omega_cancel_right hzl hle))
    · intro g hg _ hle
      have h1 : ∀ n, succ (add (mul (omega B) a) (natEmbed B n)) ≤
          add (mul (omega B) a) (natEmbed B (n + 1)) :=
        fun n ↦ (lt_def _ _).mp (add_lt_add_right _ ((lt_def _ _).mpr (natEmbed_isInc n)))
      have h2 : ∀ n, succ (mul (omega B) (g n)) ≤ mul (omega B) (g (n + 1)) :=
        fun n ↦ (lt_def _ _).mp (mul_lt_mul_right zero_lt_omega ((lt_def _ _).mpr (hg n)))
      have hL : mul (omega B) (succ a) =
          limit (fun n ↦ add (mul (omega B) a) (natEmbed B n)) h1 := by
        rw [mul_succ_eq]
        exact (congrArg (add (mul (omega B) a)) omega_def).trans
          (add_limit _ (natEmbed B) _ h1)
      have hR : mul (omega B) (limit g hg) = limit (fun n ↦ mul (omega B) (g n)) h2 :=
        mul_limit zero_lt_omega g hg h2
      rw [hL, hR] at hle
      rcases limit_le_limit_imp hle 0 with ⟨m, hm⟩
      rw [natEmbed_zero, add_zero] at hm
      exact le_trans (le_succ_mono (iha (g m) hm))
        (le_trans (hg m) (le_cocone g hg (m + 1)))
  · intro f hf ihf b hle
    refine le_limiting f hf b fun n ↦ ?_
    exact ihf n b (le_trans (mul_le_mul (le_refl (omega B)) (le_cocone f hf n)) hle)

/-- Commutativity of `ω^k` and `ω` under ordinal multiplication:
`mul (powNat (omega B) k) (omega B) = mul (omega B) (powNat (omega B) k)`. -/
theorem omega_powNat_comm (k : ℕ) :
    mul (powNat (omega B) k) (omega B) = mul (omega B) (powNat (omega B) k) := by
  induction k with
  | zero => rw [powNat_zero, one_mul, mul_one]
  | succ k ih =>
    calc
      mul (powNat (omega B) (k + 1)) (omega B)
          = mul (mul (powNat (omega B) k) (omega B)) (omega B) := by rw [powNat_succ]
      _ = mul (mul (omega B) (powNat (omega B) k)) (omega B) := by rw [ih]
      _ = mul (omega B) (mul (powNat (omega B) k) (omega B)) := mul_assoc _ _ _
      _ = mul (omega B) (powNat (omega B) (k + 1)) := by rw [← powNat_succ]

end MultiplicativeAlgebra

section OmegaExponentiation

variable {B : Type u} [BrouwerTree B]

/-- Inductive graph of constructive ordinal exponentiation `ω^ α = z`, defined without
`Classical.choice`. -/
private inductive OmegaPowRel : B → B → Prop
  | zero : OmegaPowRel zero (succ zero)
  | succ {α z : B} : OmegaPowRel α z → OmegaPowRel (succ α) (mul z (omega B))
  | limit (f h : ℕ → B)
      (hf : ∀ n, succ (f n) ≤ f (n + 1))
      (hh : ∀ n, succ (h n) ≤ h (n + 1))
      (hstep : ∀ n, mul (h n) (omega B) ≤ h (n + 1)) :
      (∀ n, OmegaPowRel (f n) (h n)) → OmegaPowRel (limit f hf) (limit h hh)

private theorem le_mul_omega (z : B) : z ≤ mul z (omega B) := by
  have h := mul_le_mul (le_refl z) ((lt_def _ _).mp zero_lt_omega)
  rwa [mul_one] at h

private theorem omega_le_mul_omega {z : B} (hz : zero < z) : omega B ≤ mul z (omega B) := by
  have h := mul_le_mul ((lt_def _ _).mp hz) (le_refl (omega B))
  rwa [one_mul] at h

private theorem lt_mul_omega {z : B} (hz : zero < z) : z < mul z (omega B) := by
  have h := mul_lt_mul_right hz one_lt_omega
  rwa [mul_one] at h

private theorem omegaPowRel_pos {α z : B} (h : OmegaPowRel α z) : zero < z := by
  induction h with
  | zero => exact lt_succ_self zero
  | succ _ ih => exact lt_of_lt_of_le zero_lt_omega (omega_le_mul_omega ih)
  | limit _ h _ hh _ _ ih => exact lt_of_lt_of_le (ih 0) (le_cocone h hh 0)

private theorem omegaPowRel_mono {α₁ α₂ z₁ z₂ : B}
    (ha : α₁ ≤ α₂) (h1 : OmegaPowRel α₁ z₁) (h2 : OmegaPowRel α₂ z₂) :
    z₁ ≤ z₂ := by
  induction h1 generalizing α₂ z₂ with
  | zero => exact (lt_def _ _).mp (omegaPowRel_pos h2)
  | succ h1' ih =>
    induction h2 with
    | zero => exact False.elim (not_succ_le_zero _ ha)
    | succ h2' _ =>
      exact mul_le_mul (ih (succ_le_succ_inv ha) h2') (le_refl (omega B))
    | limit f₂ h₂ hf₂ hh₂ hstep₂ hrel₂ _ =>
      rcases lt_limit_elim ha with ⟨n, hn⟩
      have hle := mul_le_mul (ih (le_of_lt ((lt_def _ _).mpr hn)) (hrel₂ n)) (le_refl (omega B))
      exact le_trans hle (le_trans (hstep₂ n) (le_cocone h₂ hh₂ (n + 1)))
  | limit f₁ h₁ hf₁ hh₁ _ hrel₁ ih =>
    induction h2 with
    | zero => exact False.elim (not_limit_le_zero f₁ hf₁ ha)
    | succ h2' ih₂ =>
      exact le_trans (ih₂ (limit_le_succ ha)) (le_mul_omega _)
    | limit f₂ h₂ hf₂ hh₂ _ hrel₂ _ =>
      have hsim := limit_le_limit_imp ha
      refine le_limiting h₁ hh₁ _ fun n ↦ ?_
      rcases hsim n with ⟨m, hm⟩
      exact le_trans (ih n hm (hrel₂ m)) (le_cocone h₂ hh₂ m)

private def OmegaPowPair (α : B) : Type u :=
  { z : B // OmegaPowRel α z }

private instance instSubsingletonOmegaPowPair {α : B} : Subsingleton (OmegaPowPair α) where
  allEq := by
    rintro ⟨z₁, h₁⟩ ⟨z₂, h₂⟩
    congr 1
    exact le_antisymm (omegaPowRel_mono (le_refl α) h₁ h₂)
      (omegaPowRel_mono (le_refl α) h₂ h₁)

private def omegaPowWitness (α : B) : OmegaPowPair α :=
  subsingletonInd (P := OmegaPowPair)
    ⟨succ zero, OmegaPowRel.zero⟩
    (fun _ ih ↦ ⟨mul ih.1 (omega B), OmegaPowRel.succ ih.2⟩)
    (fun f hf ih ↦
      have hstep : ∀ n, mul (ih n).1 (omega B) ≤ (ih (n + 1)).1 := fun n ↦
        omegaPowRel_mono (hf n) (OmegaPowRel.succ (ih n).2) (ih (n + 1)).2
      have hh : ∀ n, succ (ih n).1 ≤ (ih (n + 1)).1 := fun n ↦
        le_trans ((lt_def _ _).mp (lt_mul_omega (omegaPowRel_pos (ih n).2))) (hstep n)
      ⟨limit (fun n ↦ (ih n).1) hh,
        OmegaPowRel.limit f (fun n ↦ (ih n).1) hf hh hstep fun n ↦ (ih n).2⟩)
    α

/-- Constructive ordinal exponentiation base `ω`: `α ↦ ω^ α`, defined without `Classical.choice`. -/
def omegaPow (α : B) : B :=
  (omegaPowWitness α).1

private theorem omegaPow_eq_of_rel {α z : B} (h : OmegaPowRel α z) : omegaPow α = z :=
  le_antisymm (omegaPowRel_mono (le_refl α) (omegaPowWitness α).2 h)
    (omegaPowRel_mono (le_refl α) h (omegaPowWitness α).2)

/-- Base equation `omegaPow zero = succ zero`. -/
@[simp] theorem omegaPow_zero : omegaPow (zero : B) = succ zero :=
  omegaPow_eq_of_rel OmegaPowRel.zero

/-- Successor recursion law `omegaPow (succ α) = mul (omegaPow α) (omega B)`. -/
@[simp] theorem omegaPow_succ (α : B) : omegaPow (succ α) = mul (omegaPow α) (omega B) :=
  omegaPow_eq_of_rel (OmegaPowRel.succ (omegaPowWitness α).2)

/-- Limit recursion law for constructive `ω`-exponentiation:
`omegaPow (limit f hf) = limit (fun n ↦ omegaPow (f n)) hh`. -/
theorem omegaPow_limit (f : ℕ → B) (hf : ∀ n, succ (f n) ≤ f (n + 1))
    (hh : ∀ n, succ (omegaPow (f n)) ≤ omegaPow (f (n + 1))) :
    omegaPow (limit f hf) = limit (fun n ↦ omegaPow (f n)) hh := by
  have hstep : ∀ n, mul (omegaPow (f n)) (omega B) ≤ omegaPow (f (n + 1)) := fun n ↦
    omegaPowRel_mono (hf n) (OmegaPowRel.succ (omegaPowWitness (f n)).2)
      (omegaPowWitness (f (n + 1))).2
  exact omegaPow_eq_of_rel (OmegaPowRel.limit f (fun n ↦ omegaPow (f n)) hf hh hstep
    fun n ↦ (omegaPowWitness (f n)).2)

/-- Every value `omegaPow α` is strictly positive. -/
theorem zero_lt_omegaPow (α : B) : (zero : B) < omegaPow α :=
  omegaPowRel_pos (omegaPowWitness α).2

/-- Every value `omegaPow α` is at least `1`. -/
theorem one_le_omegaPow (α : B) : succ (zero : B) ≤ omegaPow α :=
  (lt_def _ _).mp (zero_lt_omegaPow α)

/-- Monotonicity of `omegaPow`. -/
theorem omegaPow_mono {α β : B} (h : α ≤ β) : omegaPow α ≤ omegaPow β :=
  omegaPowRel_mono h (omegaPowWitness α).2 (omegaPowWitness β).2

/-- Strict monotonicity of `omegaPow`. -/
theorem omegaPow_strictMono {α β : B} (h : α < β) : omegaPow α < omegaPow β := by
  have h2 : mul (omegaPow α) (omega B) ≤ omegaPow β := by
    rw [← omegaPow_succ]
    exact omegaPow_mono ((lt_def _ _).mp h)
  exact lt_of_lt_of_le (lt_mul_omega (zero_lt_omegaPow α)) h2

/-- Every ordinal lies below `omegaPow α`. -/
theorem le_omegaPow (α : B) : α ≤ omegaPow α := by
  refine propInd (P := fun x ↦ x ≤ omegaPow x) ?_ ?_ ?_ α
  · exact le_zero _
  · intro x ih
    exact (lt_def _ _).mp (lt_of_le_of_lt ih (omegaPow_strictMono (lt_succ_self x)))
  · intro f hf ih
    have hh : ∀ n, succ (omegaPow (f n)) ≤ omegaPow (f (n + 1)) :=
      fun n ↦ (lt_def _ _).mp (omegaPow_strictMono ((lt_def _ _).mpr (hf n)))
    rw [omegaPow_limit f hf hh]
    exact le_limiting f hf _ fun n ↦ le_trans (ih n) (le_cocone _ hh n)

/-- On finite ordinals, `omegaPow` agrees with `powNat (omega B)`. -/
theorem omegaPow_natEmbed_eq_powNat (k : ℕ) :
    omegaPow (natEmbed B k) = powNat (omega B) k := by
  induction k with
  | zero => rw [natEmbed_zero, omegaPow_zero, powNat_zero]
  | succ k ih => rw [natEmbed_succ, omegaPow_succ, ih, powNat_succ]

/-- Homomorphism law turning addition into multiplication:
`omegaPow (add α β) = mul (omegaPow α) (omegaPow β)`. -/
theorem omegaPow_add (α β : B) : omegaPow (add α β) = mul (omegaPow α) (omegaPow β) := by
  refine propInd (P := fun x ↦ omegaPow (add α x) = mul (omegaPow α) (omegaPow x)) ?_ ?_ ?_ β
  · rw [add_zero, omegaPow_zero, mul_one]
  · intro x ih
    rw [add_succ, omegaPow_succ, omegaPow_succ, ih, mul_assoc]
  · intro f hf ih
    have h1 : ∀ n, succ (add α (f n)) ≤ add α (f (n + 1)) :=
      fun n ↦ (lt_def _ _).mp (add_lt_add_right α ((lt_def _ _).mpr (hf n)))
    have h2 : ∀ n, succ (omegaPow (add α (f n))) ≤ omegaPow (add α (f (n + 1))) :=
      fun n ↦ (lt_def _ _).mp (omegaPow_strictMono ((lt_def _ _).mpr (h1 n)))
    have h3 : ∀ n, succ (omegaPow (f n)) ≤ omegaPow (f (n + 1)) :=
      fun n ↦ (lt_def _ _).mp (omegaPow_strictMono ((lt_def _ _).mpr (hf n)))
    have h4 : ∀ n, succ (mul (omegaPow α) (omegaPow (f n))) ≤
        mul (omegaPow α) (omegaPow (f (n + 1))) :=
      fun n ↦ (lt_def _ _).mp (mul_lt_mul_right (zero_lt_omegaPow α) ((lt_def _ _).mpr (h3 n)))
    rw [add_limit α f hf h1, omegaPow_limit _ h1 h2, omegaPow_limit f hf h3,
      mul_limit (zero_lt_omegaPow α) _ h3 h4]
    exact bisim h2 h4 (fun n ↦ ⟨n, by rw [ih n]; exact le_refl _⟩)
      (fun n ↦ ⟨n, by rw [ih n]; exact le_refl _⟩)

/-- Additive principality of `ω^ β`: any `α < omegaPow β` is absorbed on the left,
`add α (omegaPow β) = omegaPow β`. -/
theorem add_omegaPow_eq_of_lt {α β : B} (h : α < omegaPow β) :
    add α (omegaPow β) = omegaPow β := by
  suffices key : ∀ y x : B, x < omegaPow y → add x (omegaPow y) = omegaPow y from key β α h
  refine propInd (P := fun y ↦ ∀ x : B, x < omegaPow y → add x (omegaPow y) = omegaPow y) ?_ ?_ ?_
  · intro x hx
    rw [omegaPow_zero] at hx
    have hxz : x = zero := le_antisymm (succ_le_succ_inv ((lt_def _ _).mp hx)) (le_zero x)
    rw [hxz, zero_add]
  · intro y _ x hx
    have hmul : ∀ n, succ (mul (omegaPow y) (natEmbed B n)) ≤
        mul (omegaPow y) (natEmbed B (n + 1)) := fun n ↦
      (lt_def _ _).mp (mul_lt_mul_right (zero_lt_omegaPow y) ((lt_def _ _).mpr (natEmbed_isInc n)))
    rw [omegaPow_succ, mul_omega_eq_limit (zero_lt_omegaPow y) hmul] at hx
    rcases lt_limit_elim ((lt_def _ _).mp hx) with ⟨n, hn⟩
    have hle : add x (omegaPow (succ y)) ≤ omegaPow (succ y) := by
      rw [omegaPow_succ]
      calc
        add x (mul (omegaPow y) (omega B))
            ≤ add (mul (omegaPow y) (natEmbed B n)) (mul (omegaPow y) (omega B)) :=
          add_le_add (le_of_lt ((lt_def _ _).mpr hn)) (le_refl _)
        _ = mul (omegaPow y) (add (natEmbed B n) (omega B)) := (mul_add _ _ _).symm
        _ = mul (omegaPow y) (omega B) := by rw [add_natEmbed_omega]
    exact le_antisymm hle (le_add_left x (omegaPow (succ y)))
  · intro f hf ih x hx
    have hh : ∀ n, succ (omegaPow (f n)) ≤ omegaPow (f (n + 1)) :=
      fun n ↦ (lt_def _ _).mp (omegaPow_strictMono ((lt_def _ _).mpr (hf n)))
    rw [omegaPow_limit f hf hh] at hx
    rcases lt_limit_elim ((lt_def _ _).mp hx) with ⟨n, hn⟩
    have hadd : ∀ m, succ (add x (omegaPow (f m))) ≤ add x (omegaPow (f (m + 1))) :=
      fun m ↦ (lt_def _ _).mp (add_lt_add_right x ((lt_def _ _).mpr (hh m)))
    have hle : add x (omegaPow (limit f hf)) ≤ omegaPow (limit f hf) := by
      rw [omegaPow_limit f hf hh, add_limit x _ hh hadd]
      refine le_limiting _ hadd _ fun m ↦ ?_
      have h1 : omegaPow (f n) ≤ omegaPow (f (n + m)) :=
        increasing_le_of_le (fun k ↦ omegaPow (f k)) hh (Nat.le_add_right n m)
      have h2 : omegaPow (f m) ≤ omegaPow (f (n + m)) :=
        increasing_le_of_le (fun k ↦ omegaPow (f k)) hh (Nat.le_add_left m n)
      have heq : add x (omegaPow (f (n + m))) = omegaPow (f (n + m)) :=
        ih (n + m) x (lt_of_lt_of_le ((lt_def _ _).mpr hn) h1)
      refine le_trans (add_le_add (le_refl x) h2) ?_
      rw [heq]
      exact le_cocone (fun k ↦ omegaPow (f k)) hh (n + m)
    exact le_antisymm hle (le_add_left x (omegaPow (limit f hf)))

end OmegaExponentiation

/-- Iterated `ω`-tower starting at `1`: `omegaTower B 0 = 1` and
`omegaTower B (n + 1) = ω^ (omegaTower B n)`. -/
@[expose] def omegaTower (B : Type u) [BrouwerTree B] : ℕ → B
  | 0 => succ zero
  | n + 1 => omegaPow (omegaTower B n)

section EpsilonZeroProps

variable {B : Type u} [BrouwerTree B]

/-- Base value of `omegaTower`. -/
@[simp, grind =] theorem omegaTower_zero : omegaTower B 0 = succ zero := rfl

/-- Step recurrence of `omegaTower`. -/
@[simp, grind =] theorem omegaTower_succ (n : ℕ) :
    omegaTower B (n + 1) = omegaPow (omegaTower B n) := rfl

/-- `omegaTower B` is strictly increasing. -/
theorem omegaTower_isInc (n : ℕ) : succ (omegaTower B n) ≤ omegaTower B (n + 1) := by
  induction n with
  | zero =>
    rw [omegaTower_succ, omegaTower_zero, omegaPow_succ, omegaPow_zero, one_mul]
    exact (lt_def _ _).mp one_lt_omega
  | succ k ih =>
    rw [omegaTower_succ (k + 1)]
    exact (lt_def _ _).mp (omegaPow_strictMono ((lt_def _ _).mpr ih))

end EpsilonZeroProps

/-- The ordinal `ε₀`, defined constructively as the limit of the `ω`-tower. -/
@[expose] def epsilonZero (B : Type u) [BrouwerTree B] : B :=
  limit (omegaTower B) omegaTower_isInc

section EpsilonZeroTheorems

variable {B : Type u} [BrouwerTree B]

/-- Definitional equation for `epsilonZero`. -/
theorem epsilonZero_def : epsilonZero B = limit (omegaTower B) omegaTower_isInc := rfl

/-- Every finite stage of the `ω`-tower lies strictly below `ε₀`. -/
theorem omegaTower_lt_epsilonZero (n : ℕ) : omegaTower B n < epsilonZero B :=
  (lt_def _ _).mpr
    (le_trans (omegaTower_isInc n) (le_cocone (omegaTower B) omegaTower_isInc (n + 1)))

/-- `ε₀` is a fixed point of `omegaPow`: `ω^ ε₀ = ε₀`. -/
theorem omegaPow_epsilonZero : omegaPow (epsilonZero B) = epsilonZero B := by
  have hh : ∀ n, succ (omegaPow (omegaTower B n)) ≤ omegaPow (omegaTower B (n + 1)) :=
    fun n ↦ (lt_def _ _).mp (omegaPow_strictMono ((lt_def _ _).mpr (omegaTower_isInc n)))
  rw [epsilonZero_def, omegaPow_limit (omegaTower B) omegaTower_isInc hh]
  refine bisim hh omegaTower_isInc ?_ ?_
  · intro n
    exact ⟨n + 1, by rw [← omegaTower_succ n]; exact le_refl _⟩
  · intro n
    exact ⟨n, by rw [← omegaTower_succ n]; exact le_of_lt ((lt_def _ _).mpr (omegaTower_isInc n))⟩

/-- Concrete non-triviality witnesses for `omegaPow`, `epsilonZero`, and additive principality. -/
theorem omegaPow_examples_nonvacuous :
    omegaPow (natEmbed B 1) = omega B ∧
      powNat (omega B) 2 < epsilonZero B ∧
      add (omega B) (powNat (omega B) 2) = powNat (omega B) 2 := by
  have h1 : omegaPow (natEmbed B 1) = omega B := by
    rw [omegaPow_natEmbed_eq_powNat, powNat_succ, powNat_zero, one_mul]
  have hpow2 : powNat (omega B) 2 = omegaPow (natEmbed B 2) :=
    (omegaPow_natEmbed_eq_powNat 2).symm
  have h2 : powNat (omega B) 2 < epsilonZero B := by
    rw [hpow2]
    have hlt1 : omegaPow (natEmbed B 2) < omegaPow (omega B) :=
      omegaPow_strictMono (natEmbed_lt_omega 2)
    have hω1 : omega B = omegaPow (succ (zero : B)) := by
      rw [omegaPow_succ, omegaPow_zero, one_mul]
    have htower2 : omegaPow (omega B) = omegaTower B 2 := by
      rw [omegaTower_succ 1, omegaTower_succ 0, omegaTower_zero, ← hω1]
    rw [htower2] at hlt1
    exact lt_trans hlt1 (omegaTower_lt_epsilonZero 2)
  have h3 : add (omega B) (powNat (omega B) 2) = powNat (omega B) 2 := by
    rw [hpow2, ← h1]
    have hlt12 : omegaPow (natEmbed B 1) < omegaPow (natEmbed B 2) :=
      omegaPow_strictMono (natEmbed_strictMono (Nat.lt_succ_self 1))
    exact add_omegaPow_eq_of_lt hlt12
  exact ⟨h1, h2, h3⟩

end EpsilonZeroTheorems

end Constructive.BrouwerTree
