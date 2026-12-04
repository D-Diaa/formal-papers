module

public import PaperLib.Order.Domain.FixedPoint
public import Mathlib.Algebra.Module.Defs
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Positive Cones and $\omega$-Continuous Linear Maps

This module defines the foundational carriers and basic structural theory of $\omega$-complete
positive cones (in the sense of Selinger and Ehrhard--Pagani--Tasson), together with their
$\omega$-continuous linear maps, dual linear functionals, norm-contractive morphisms, and the
category of positive cones. All results are universe-polymorphic and proved under standard Lean
axioms.

## Main declarations

- `Order.Precone`: cancellative zero-sum-free $\mathbb{R}_{\ge 0}$-semimodules equipped with the
  canonical additive partial order $a \le b \iff \exists c,\, b = a + c$, with unique subtraction
  `Order.Precone.coneSub` and constructor `Order.Precone.ofAddCommMonoid`.
- `Order.PositiveCone`: precones equipped with a positively homogeneous, subadditive, monotone
  cone norm `Order.PositiveCone.coneNorm` whose unit ball `Order.unitBall` is $\omega$-chain
  complete; includes `Order.IsConeBounded`, `Order.IsOrderBounded`, `Order.coneSup`,
  `Order.IsOmegaClosed`, and bridges `Order.isOmegaContinuous_cone_iff`,
  `Order.isOmegaContinuous_omegaClosed_iff`, `Order.instOrderBotUnitBall`, and
  `Order.instIsOmegaChainCompleteUnitBall` to `PaperLib.Order.Domain.FixedPoint`.
- `Order.IsConeLinear`, `Order.ConeLinearMap`, `Order.ConeDual`, `Order.coneDualNorm`:
  $\mathbb{R}_{\ge 0}$-linear $\omega$-continuous maps between positive cones and the dual cone
  norm on functionals into $\mathbb{R}_{\ge 0}$.
- `Order.ConeHom`, `Order.PositiveConeCat`: norm-contractive $\omega$-continuous linear morphisms
  and the category of positive cones.
- `Order.instPositiveConeNNReal`, `Order.ZeroCone`, `Order.ULiftCone`, `Order.unitCone`,
  `Order.zeroCone`: canonical universe-polymorphic instances and non-degenerate witnesses.
-/

public section

open CategoryTheory
open scoped NNReal

namespace Order

universe u v w

/-! ### 1. Precones -/

/-- A precone is a cancellative, zero-sum-free `ℝ≥0`-semimodule whose partial order is the
canonical additive order `a ≤ b ↔ ∃ c, b = a + c`. -/
class Precone (P : Type u) extends AddCommMonoid P, Module ℝ≥0 P, PartialOrder P where
  /-- Left cancellation of addition. -/
  add_left_cancel' : ∀ a b c : P, a + b = a + c → b = c
  /-- Zero-sum-freeness: if `a + b = 0`, then `a = 0`. -/
  eq_zero_of_add_eq_zero : ∀ a b : P, a + b = 0 → a = 0
  /-- The partial order coincides with the additive preorder. -/
  le_iff_exists_add : ∀ a b : P, a ≤ b ↔ ∃ c : P, b = a + c

namespace Precone

section Basic
variable {P : Type u} [Precone P]

/-- Left cancellation of addition in a precone. -/
theorem add_left_cancel {a b c : P} (h : a + b = a + c) : b = c :=
  Precone.add_left_cancel' a b c h

/-- Right cancellation of addition in a precone. -/
theorem add_right_cancel {a b c : P} (h : a + c = b + c) : a = b :=
  Precone.add_left_cancel' c a b (by simpa [add_comm] using h)

/-- If `a + b = 0` in a precone, then `b = 0`. -/
theorem eq_zero_of_add_eq_zero_right {a b : P} (h : a + b = 0) : b = 0 :=
  Precone.eq_zero_of_add_eq_zero b a (by rwa [add_comm])

/-- Every element of a precone is greater than or equal to `0`. -/
@[simp]
theorem zero_le (x : P) : (0 : P) ≤ x :=
  (Precone.le_iff_exists_add 0 x).mpr ⟨x, (zero_add x).symm⟩

/-- Addition on the right increases elements in a precone. -/
theorem le_add_right (x y : P) : x ≤ x + y :=
  (Precone.le_iff_exists_add x (x + y)).mpr ⟨y, rfl⟩

/-- Addition on the left increases elements in a precone. -/
theorem le_add_left (x y : P) : y ≤ x + y :=
  (Precone.le_iff_exists_add y (x + y)).mpr ⟨x, add_comm x y⟩

/-- Addition is monotone in both arguments in a precone. -/
theorem add_le_add {x₁ x₂ y₁ y₂ : P} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    x₁ + y₁ ≤ x₂ + y₂ := by
  rcases (Precone.le_iff_exists_add x₁ x₂).mp hx with ⟨c, rfl⟩
  rcases (Precone.le_iff_exists_add y₁ y₂).mp hy with ⟨d, rfl⟩
  refine (Precone.le_iff_exists_add (x₁ + y₁) (x₁ + c + (y₁ + d))).mpr ⟨c + d, ?_⟩
  abel

/-- Scalar multiplication by `ℝ≥0` is monotone in both arguments in a precone. -/
theorem smul_le_smul {a b : ℝ≥0} {x y : P} (hab : a ≤ b) (hxy : x ≤ y) :
    a • x ≤ b • y := by
  rcases (Precone.le_iff_exists_add x y).mp hxy with ⟨z, rfl⟩
  refine (Precone.le_iff_exists_add (a • x) (b • (x + z))).mpr ⟨a • z + (b - a) • (x + z), ?_⟩
  have h1 : b • (x + z) = (a + (b - a)) • (x + z) := by rw [add_tsub_cancel_of_le hab]
  rw [h1, add_smul, smul_add, add_assoc]

/-- Scalar multiplication by a fixed `a : ℝ≥0` is monotone in a precone. -/
theorem smul_le_smul_left {a : ℝ≥0} {x y : P} (hxy : x ≤ y) : a • x ≤ a • y :=
  smul_le_smul le_rfl hxy

/-- Whenever `x ≤ y` in a precone, there is a unique `z` with `y = x + z`. -/
theorem existsUnique_add_of_le {x y : P} (h : x ≤ y) : ∃! z : P, y = x + z := by
  rcases (Precone.le_iff_exists_add x y).mp h with ⟨z, hz⟩
  refine ⟨z, hz, fun z' hz' ↦ ?_⟩
  exact add_left_cancel (hz'.symm.trans hz)

/-- The unique complement `z` satisfying `x = y + z` when `y ≤ x` in a precone. -/
noncomputable def coneSub (x y : P) (h : y ≤ x) : P :=
  (existsUnique_add_of_le h).choose

/-- Defining unfolding identity for `Precone.coneSub`. -/
theorem coneSub_def (x y : P) (h : y ≤ x) :
    coneSub x y h = (existsUnique_add_of_le h).choose := by
  rfl

/-- Adding `y` on the left cancels `Precone.coneSub x y h`. -/
@[simp]
theorem add_coneSub_cancel (x y : P) (h : y ≤ x) : y + coneSub x y h = x :=
  (existsUnique_add_of_le h).choose_spec.1.symm

/-- Adding `y` on the right cancels `Precone.coneSub x y h`. -/
@[simp]
theorem coneSub_add_cancel (x y : P) (h : y ≤ x) : coneSub x y h + y = x := by
  rw [add_comm, add_coneSub_cancel]

/-- Characterization of `Precone.coneSub x y h = z`. -/
theorem coneSub_eq_iff {x y z : P} (h : y ≤ x) : coneSub x y h = z ↔ x = y + z := by
  constructor
  · rintro rfl
    exact (add_coneSub_cancel x y h).symm
  · intro hz
    exact add_left_cancel ((add_coneSub_cancel x y h).trans hz)

/-- Subtracting an element from itself yields `0`. -/
@[simp]
theorem coneSub_self (x : P) : coneSub x x le_rfl = 0 :=
  (coneSub_eq_iff le_rfl).mpr (add_zero x).symm

/-- Subtracting `0` leaves an element unchanged. -/
@[simp]
theorem coneSub_zero (x : P) : coneSub x 0 (zero_le x) = x :=
  (coneSub_eq_iff (zero_le x)).mpr (zero_add x).symm

/-- The cone difference `coneSub x y h` is bounded above by `x`. -/
theorem coneSub_le {x y : P} (h : y ≤ x) : coneSub x y h ≤ x := by
  conv_rhs => rw [← add_coneSub_cancel x y h]
  exact le_add_left y (coneSub x y h)

/-- Scalar multiplication distributes over `Precone.coneSub`. -/
theorem coneSub_smul (a : ℝ≥0) {x y : P} (h : y ≤ x) :
    a • coneSub x y h = coneSub (a • x) (a • y) (smul_le_smul_left h) := by
  symm
  rw [coneSub_eq_iff, ← smul_add, add_coneSub_cancel]

/-- Addition distributes over `Precone.coneSub`. -/
theorem coneSub_add_coneSub {x₁ y₁ x₂ y₂ : P} (h₁ : y₁ ≤ x₁) (h₂ : y₂ ≤ x₂) :
    coneSub x₁ y₁ h₁ + coneSub x₂ y₂ h₂ =
      coneSub (x₁ + x₂) (y₁ + y₂) (add_le_add h₁ h₂) := by
  symm
  rw [coneSub_eq_iff]
  calc
    x₁ + x₂ = (y₁ + coneSub x₁ y₁ h₁) + (y₂ + coneSub x₂ y₂ h₂) := by
      rw [add_coneSub_cancel, add_coneSub_cancel]
    _ = y₁ + y₂ + (coneSub x₁ y₁ h₁ + coneSub x₂ y₂ h₂) := by abel

/-- Telescoping sum identity for `Precone.coneSub`. -/
theorem coneSub_add_coneSub_cancel {x y z : P} (hxy : x ≤ y) (hyz : y ≤ z) :
    coneSub y x hxy + coneSub z y hyz = coneSub z x (hxy.trans hyz) := by
  symm
  rw [coneSub_eq_iff, ← add_assoc, add_coneSub_cancel, add_coneSub_cancel]

end Basic

/-- Construct a `Precone P` from an `AddCommMonoid P` and `Module ℝ≥0 P` satisfying left
cancellation and zero-sum-freeness, equipping `P` with the canonical additive partial order.
Defined as a `def` rather than an `instance` to avoid `PartialOrder` diamonds. -/
@[expose, instance_reducible]
def ofAddCommMonoid {P : Type u} [AddCommMonoid P] [Module ℝ≥0 P]
    (hcancel : ∀ a b c : P, a + b = a + c → b = c)
    (hzero : ∀ a b : P, a + b = 0 → a = 0) : Precone P where
  le a b := ∃ c : P, b = a + c
  le_refl a := ⟨0, (add_zero a).symm⟩
  le_trans _ _ _ := fun ⟨c, hc⟩ ⟨d, hd⟩ ↦ ⟨c + d, by rw [hd, hc, add_assoc]⟩
  le_antisymm a b := fun ⟨c, hc⟩ ⟨d, hd⟩ ↦ by
    have hcd : a + 0 = a + (c + d) := by rw [add_zero, ← add_assoc, ← hc, ← hd]
    have hc0 : c = 0 := hzero c d (hcancel a 0 (c + d) hcd).symm
    rw [hc, hc0, add_zero]
  add_left_cancel' := hcancel
  eq_zero_of_add_eq_zero := hzero
  le_iff_exists_add _ _ := Iff.rfl

end Precone

/-! ### 2. Positive Cones and $\omega$-Completeness -/

/-- A positive cone is a precone equipped with a positively homogeneous, subadditive, monotone
`ℝ≥0`-valued norm whose closed unit ball is closed under suprema of monotone `ℕ`-chains. -/
class PositiveCone (P : Type u) extends Precone P where
  /-- The cone norm on `P`. -/
  coneNorm : P → ℝ≥0
  /-- Positive homogeneity of the cone norm. -/
  coneNorm_smul : ∀ (a : ℝ≥0) (x : P), coneNorm (a • x) = a * coneNorm x
  /-- Definiteness of the cone norm. -/
  eq_zero_of_coneNorm_eq_zero : ∀ x : P, coneNorm x = 0 → x = 0
  /-- Subadditivity of the cone norm. -/
  coneNorm_add_le : ∀ x y : P, coneNorm (x + y) ≤ coneNorm x + coneNorm y
  /-- Monotonicity of the cone norm under addition. -/
  coneNorm_le_add : ∀ x y : P, coneNorm x ≤ coneNorm (x + y)
  /-- Every monotone sequence in the closed unit ball admits a least upper bound in the unit
  ball. -/
  exists_isLUB_of_monotone_unitBall :
    ∀ (u : ℕ → P), Monotone u → (∀ n, coneNorm (u n) ≤ 1) →
      ∃ s : P, IsLUB (Set.range u) s ∧ coneNorm s ≤ 1

attribute [simp] PositiveCone.coneNorm_smul

open PositiveCone

section PositiveConeBasic
variable {P : Type u} [PositiveCone P]

/-- The cone norm of `0` is `0`. -/
@[simp]
theorem coneNorm_zero : coneNorm (0 : P) = 0 := by
  have h := coneNorm_smul (0 : ℝ≥0) (0 : P)
  simpa using h

/-- An element of a positive cone has norm `0` if and only if it is `0`. -/
@[simp]
theorem coneNorm_eq_zero_iff {x : P} : coneNorm x = 0 ↔ x = 0 :=
  ⟨eq_zero_of_coneNorm_eq_zero x, fun h ↦ h ▸ coneNorm_zero⟩

/-- An element of a positive cone has positive norm if and only if it is nonzero. -/
theorem coneNorm_pos_iff {x : P} : 0 < coneNorm x ↔ x ≠ 0 := by
  rw [pos_iff_ne_zero, ne_eq, coneNorm_eq_zero_iff]

/-- The cone norm is monotone with respect to the additive partial order. -/
theorem coneNorm_mono {x y : P} (h : x ≤ y) : coneNorm x ≤ coneNorm y := by
  rcases (Precone.le_iff_exists_add x y).mp h with ⟨c, rfl⟩
  exact coneNorm_le_add x c

end PositiveConeBasic

/-- The closed unit ball `{x : P | coneNorm x ≤ 1}` of a positive cone `P`. -/
def unitBall (P : Type u) [PositiveCone P] : Set P :=
  {x : P | coneNorm x ≤ 1}

/-- Unfolding identity for `Order.unitBall`. -/
theorem unitBall_def (P : Type u) [PositiveCone P] :
    unitBall P = {x : P | coneNorm x ≤ 1} := by
  rfl

/-- Membership characterization for `Order.unitBall`. -/
@[simp]
theorem mem_unitBall_iff {P : Type u} [PositiveCone P] {x : P} :
    x ∈ unitBall P ↔ coneNorm x ≤ 1 := Iff.rfl

/-- `0` belongs to the closed unit ball of a positive cone. -/
theorem zero_mem_unitBall (P : Type u) [PositiveCone P] : (0 : P) ∈ unitBall P := by
  simp [mem_unitBall_iff]

section PositiveConeBounded
variable {P : Type u} [PositiveCone P]

/-- A subset `A` of a positive cone is cone-bounded (norm-bounded) if `coneNorm` is bounded on
`A`. -/
def IsConeBounded (A : Set P) : Prop :=
  ∃ c : ℝ≥0, ∀ x ∈ A, coneNorm x ≤ c

/-- Unfolding identity for `Order.IsConeBounded`. -/
theorem isConeBounded_def (A : Set P) :
    IsConeBounded A = (∃ c : ℝ≥0, ∀ x ∈ A, coneNorm x ≤ c) := by
  rfl

/-- Characterization of `Order.IsConeBounded`. -/
theorem isConeBounded_iff {A : Set P} :
    IsConeBounded A ↔ ∃ c : ℝ≥0, ∀ x ∈ A, coneNorm x ≤ c := Iff.rfl

end PositiveConeBounded

/-- The closed unit ball is cone-bounded. -/
theorem isConeBounded_unitBall (P : Type u) [PositiveCone P] :
    IsConeBounded (unitBall P) :=
  ⟨1, fun _ hx ↦ hx⟩

section PositiveConeCompleteness
variable {P : Type u} [PositiveCone P]

/-- Every subset of a cone-bounded set is cone-bounded. -/
theorem IsConeBounded.subset {A B : Set P} (hB : IsConeBounded B) (hAB : A ⊆ B) :
    IsConeBounded A :=
  let ⟨c, hc⟩ := hB
  ⟨c, fun x hx ↦ hc x (hAB hx)⟩

/-- The image of a cone-bounded set under `coneNorm` is bounded above in `ℝ≥0`. -/
theorem IsConeBounded.bddAbove_coneNorm {A : Set P} (hA : IsConeBounded A) :
    BddAbove (coneNorm '' A) := by
  rcases hA with ⟨c, hc⟩
  exact ⟨c, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hc x hx⟩

/-- A subset `A` of a positive cone is order-bounded if it has an upper bound in `P`. -/
def IsOrderBounded (A : Set P) : Prop :=
  ∃ y : P, ∀ x ∈ A, x ≤ y

/-- Unfolding identity for `Order.IsOrderBounded`. -/
theorem isOrderBounded_def (A : Set P) :
    IsOrderBounded A = (∃ y : P, ∀ x ∈ A, x ≤ y) := by
  rfl

/-- Characterization of `Order.IsOrderBounded`. -/
theorem isOrderBounded_iff {A : Set P} :
    IsOrderBounded A ↔ ∃ y : P, ∀ x ∈ A, x ≤ y := Iff.rfl

/-- Every order-bounded subset of a positive cone is cone-bounded. -/
theorem IsOrderBounded.isConeBounded {A : Set P} (hA : IsOrderBounded A) :
    IsConeBounded A :=
  let ⟨y, hy⟩ := hA
  ⟨coneNorm y, fun x hx ↦ coneNorm_mono (hy x hx)⟩

/-- Every norm-bounded monotone sequence in a positive cone admits a least upper bound with the
same norm bound. -/
theorem exists_isLUB_of_monotone_bdd {u : ℕ → P} (hu : Monotone u) {c : ℝ≥0}
    (hc : ∀ n, coneNorm (u n) ≤ c) :
    ∃ s : P, IsLUB (Set.range u) s ∧ coneNorm s ≤ c := by
  by_cases hc0 : c = 0
  · subst hc0
    refine ⟨0, ⟨?_, fun y _ ↦ Precone.zero_le y⟩, by simp⟩
    rintro _ ⟨n, rfl⟩
    have hn : u n = 0 := coneNorm_eq_zero_iff.mp (le_antisymm (hc n) zero_le)
    rw [hn]
  · let v : ℕ → P := fun n ↦ c⁻¹ • u n
    have hv : Monotone v := fun _ _ hmn ↦ Precone.smul_le_smul_left (hu hmn)
    have hv1 : ∀ n, coneNorm (v n) ≤ 1 := fun n ↦ by
      change coneNorm (c⁻¹ • u n) ≤ 1
      rw [coneNorm_smul]
      calc
        c⁻¹ * coneNorm (u n) ≤ c⁻¹ * c := mul_le_mul_right (hc n) c⁻¹
        _ = 1 := inv_mul_cancel₀ hc0
    rcases exists_isLUB_of_monotone_unitBall v hv hv1 with ⟨t, ht, ht1⟩
    refine ⟨c • t, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨n, rfl⟩
      have hvn : v n ≤ t := ht.1 ⟨n, rfl⟩
      have hscale : c • v n ≤ c • t := Precone.smul_le_smul_left hvn
      simpa [v, smul_smul, mul_inv_cancel₀ hc0] using hscale
    · intro y hy
      have hvy : c⁻¹ • y ∈ upperBounds (Set.range v) := by
        rintro _ ⟨n, rfl⟩
        exact Precone.smul_le_smul_left (hy ⟨n, rfl⟩)
      have hty : t ≤ c⁻¹ • y := ht.2 hvy
      have hscale : c • t ≤ c • (c⁻¹ • y) := Precone.smul_le_smul_left hty
      simpa [smul_smul, mul_inv_cancel₀ hc0] using hscale
    · rw [coneNorm_smul]
      calc
        c * coneNorm t ≤ c * 1 := mul_le_mul_right ht1 c
        _ = c := mul_one c

/-- The least upper bound of a cone-bounded monotone sequence in a positive cone. -/
noncomputable def coneSup (u : ℕ → P) (hu : Monotone u)
    (hb : IsConeBounded (Set.range u)) : P :=
  (exists_isLUB_of_monotone_bdd hu
    (fun n ↦ (isConeBounded_iff.mp hb).choose_spec (u n) ⟨n, rfl⟩)).choose

/-- Unfolding identity for `Order.coneSup`. -/
theorem coneSup_def (u : ℕ → P) (hu : Monotone u) (hb : IsConeBounded (Set.range u)) :
    coneSup u hu hb =
      (exists_isLUB_of_monotone_bdd hu
        (fun n ↦ (isConeBounded_iff.mp hb).choose_spec (u n) ⟨n, rfl⟩)).choose := by
  rfl

/-- `Order.coneSup u hu hb` is the least upper bound of `Set.range u`. -/
theorem isLUB_coneSup (u : ℕ → P) (hu : Monotone u) (hb : IsConeBounded (Set.range u)) :
    IsLUB (Set.range u) (coneSup u hu hb) :=
  (exists_isLUB_of_monotone_bdd hu
    (fun n ↦ (isConeBounded_iff.mp hb).choose_spec (u n) ⟨n, rfl⟩)).choose_spec.1

/-- Every term of a bounded monotone sequence lies below its `Order.coneSup`. -/
theorem le_coneSup (u : ℕ → P) (hu : Monotone u) (hb : IsConeBounded (Set.range u)) (n : ℕ) :
    u n ≤ coneSup u hu hb :=
  (isLUB_coneSup u hu hb).1 ⟨n, rfl⟩

/-- `Order.coneSup` is bounded above by any upper bound of the sequence. -/
theorem coneSup_le {u : ℕ → P} (hu : Monotone u) (hb : IsConeBounded (Set.range u)) {y : P}
    (hy : ∀ n, u n ≤ y) : coneSup u hu hb ≤ y :=
  (isLUB_coneSup u hu hb).2 (by rintro _ ⟨n, rfl⟩; exact hy n)

/-- `Order.coneSup` coincides with any least upper bound of the sequence. -/
theorem coneSup_eq_of_isLUB {u : ℕ → P} (hu : Monotone u) (hb : IsConeBounded (Set.range u))
    {s : P} (hs : IsLUB (Set.range u) s) : coneSup u hu hb = s :=
  (isLUB_coneSup u hu hb).unique hs

/-- Any uniform norm bound on a monotone sequence also bounds the norm of its `Order.coneSup`. -/
theorem coneNorm_coneSup_le {u : ℕ → P} (hu : Monotone u) (hb : IsConeBounded (Set.range u))
    (c : ℝ≥0) (hc : ∀ n, coneNorm (u n) ≤ c) : coneNorm (coneSup u hu hb) ≤ c := by
  rcases exists_isLUB_of_monotone_bdd hu hc with ⟨s, hs, hsc⟩
  rwa [coneSup_eq_of_isLUB hu hb hs]

/-- A subset `A` of a positive cone is $\omega$-closed (Scott-closed in the sequential sense) if
it is downward closed and closed under least upper bounds of cone-bounded monotone sequences. -/
def IsOmegaClosed (A : Set P) : Prop :=
  (∀ x₁ x₂ : P, x₁ ≤ x₂ → x₂ ∈ A → x₁ ∈ A) ∧
    ∀ (u : ℕ → P), Monotone u → (∀ n, u n ∈ A) → IsConeBounded (Set.range u) →
      ∀ s : P, IsLUB (Set.range u) s → s ∈ A

/-- Unfolding identity for `Order.IsOmegaClosed`. -/
theorem isOmegaClosed_def (A : Set P) :
    IsOmegaClosed A =
      ((∀ x₁ x₂ : P, x₁ ≤ x₂ → x₂ ∈ A → x₁ ∈ A) ∧
        ∀ (u : ℕ → P), Monotone u → (∀ n, u n ∈ A) → IsConeBounded (Set.range u) →
          ∀ s : P, IsLUB (Set.range u) s → s ∈ A) := by
  rfl

/-- Characterization of `Order.IsOmegaClosed`. -/
theorem isOmegaClosed_iff {A : Set P} :
    IsOmegaClosed A ↔
      (∀ x₁ x₂ : P, x₁ ≤ x₂ → x₂ ∈ A → x₁ ∈ A) ∧
        ∀ (u : ℕ → P), Monotone u → (∀ n, u n ∈ A) → IsConeBounded (Set.range u) →
          ∀ s : P, IsLUB (Set.range u) s → s ∈ A := Iff.rfl

end PositiveConeCompleteness

/-- The whole positive cone `Set.univ` is $\omega$-closed. -/
theorem isOmegaClosed_univ (P : Type u) [PositiveCone P] :
    IsOmegaClosed (Set.univ : Set P) :=
  ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial⟩

/-- The closed unit ball of a positive cone is $\omega$-closed. -/
theorem isOmegaClosed_unitBall (P : Type u) [PositiveCone P] :
    IsOmegaClosed (unitBall P) := by
  refine ⟨fun x₁ x₂ hle hx₂ ↦ (coneNorm_mono hle).trans hx₂, ?_⟩
  intro u hu hmem _ s hs
  rcases exists_isLUB_of_monotone_unitBall u hu hmem with ⟨t, ht, ht1⟩
  rwa [hs.unique ht]

section PositiveConeContinuity
variable {P : Type u} [PositiveCone P]

/-- A map between positive cones is $\omega$-continuous (in the sense of
`PaperLib.Order.Domain.FixedPoint`) if and only if it is monotone and preserves least upper
bounds of cone-bounded monotone sequences. -/
theorem isOmegaContinuous_cone_iff {Q : Type v} [PositiveCone Q] {f : P → Q} :
    IsOmegaContinuous f ↔
      Monotone f ∧
        ∀ (u : ℕ → P), Monotone u → IsConeBounded (Set.range u) →
          ∀ s : P, IsLUB (Set.range u) s → IsLUB (Set.range (f ∘ u)) (f s) := by
  constructor
  · intro hf
    exact ⟨hf.monotone, fun u hu _ s hs ↦ isOmegaContinuous_iff_isLUB.mp hf hu hs⟩
  · rintro ⟨_, h_lub⟩
    rw [isOmegaContinuous_iff_isLUB]
    intro u s hu hs
    have hbdd : IsConeBounded (Set.range u) :=
      IsOrderBounded.isConeBounded ⟨s, fun _ ⟨n, hn⟩ ↦ hn ▸ hs.1 ⟨n, rfl⟩⟩
    exact h_lub u hu hbdd s hs

private theorem isLUB_subtype_of_isLUB {A : Set P} {u : ℕ → A} {s : P} (hs : s ∈ A)
    (hlub : IsLUB (Set.range (Subtype.val ∘ u)) s) :
    IsLUB (Set.range u) ⟨s, hs⟩ := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hlub.1 ⟨n, rfl⟩
  · intro y hy
    exact hlub.2 (by rintro _ ⟨n, rfl⟩; exact hy ⟨n, rfl⟩)

private theorem isLUB_val_of_isLUB_omegaClosed {A : Set P} (hA : IsOmegaClosed A)
    {u : ℕ → A} (hu : Monotone u) {s : A} (hs : IsLUB (Set.range u) s) :
    IsLUB (Set.range (Subtype.val ∘ u)) s.1 := by
  have huval : Monotone (Subtype.val ∘ u) := fun _ _ hmn ↦ hu hmn
  have hbdd : IsConeBounded (Set.range (Subtype.val ∘ u)) :=
    IsOrderBounded.isConeBounded ⟨s.1, fun _ ⟨n, hn⟩ ↦ hn ▸ hs.1 ⟨n, rfl⟩⟩
  let t : P := coneSup (Subtype.val ∘ u) huval hbdd
  have ht : IsLUB (Set.range (Subtype.val ∘ u)) t := isLUB_coneSup _ huval hbdd
  have htA : t ∈ A := hA.2 (Subtype.val ∘ u) huval (fun n ↦ (u n).2) hbdd t ht
  have hst : s ≤ ⟨t, htA⟩ := hs.2 (by rintro _ ⟨n, rfl⟩; exact ht.1 ⟨n, rfl⟩)
  have hts : t ≤ s.1 := ht.2 (by rintro _ ⟨n, rfl⟩; exact hs.1 ⟨n, rfl⟩)
  rwa [le_antisymm hts hst] at ht

/-- A map from an $\omega$-closed subset `A` of a positive cone `P` into a positive cone `Q` is
$\omega$-continuous if and only if it is monotone and preserves least upper bounds of
cone-bounded monotone sequences lying in `A`. -/
theorem isOmegaContinuous_omegaClosed_iff {Q : Type v} [PositiveCone Q]
    {A : Set P} (hA : IsOmegaClosed A) {f : A → Q} :
    IsOmegaContinuous f ↔
      Monotone f ∧
        ∀ (u : ℕ → A), Monotone u → IsConeBounded (Set.range (Subtype.val ∘ u)) →
          ∀ s : P, (hs : s ∈ A) → IsLUB (Set.range (Subtype.val ∘ u)) s →
            IsLUB (Set.range (f ∘ u)) (f ⟨s, hs⟩) := by
  constructor
  · intro hf
    refine ⟨hf.monotone, fun u hu _ s hs hlub ↦ ?_⟩
    exact isOmegaContinuous_iff_isLUB.mp hf hu (isLUB_subtype_of_isLUB hs hlub)
  · rintro ⟨_, h_lub⟩
    rw [isOmegaContinuous_iff_isLUB]
    intro u x hu hx
    have hlubP : IsLUB (Set.range (Subtype.val ∘ u)) x.1 :=
      isLUB_val_of_isLUB_omegaClosed hA hu hx
    have hbdd : IsConeBounded (Set.range (Subtype.val ∘ u)) :=
      IsOrderBounded.isConeBounded ⟨x.1, fun _ ⟨n, hn⟩ ↦ hn ▸ hlubP.1 ⟨n, rfl⟩⟩
    exact h_lub u hu hbdd x.1 x.2 hlubP

end PositiveConeContinuity

/-- The closed unit ball of a positive cone has bottom element `0`. -/
instance instOrderBotUnitBall (P : Type u) [PositiveCone P] : OrderBot (unitBall P) where
  bot := ⟨0, zero_mem_unitBall P⟩
  bot_le x := Precone.zero_le x.1

/-- The underlying element of `⊥ : unitBall P` is `0`. -/
@[simp]
theorem bot_unitBall_val (P : Type u) [PositiveCone P] :
    ((⊥ : unitBall P) : P) = 0 := rfl

/-- The closed unit ball of a positive cone is $\omega$-chain complete. -/
instance instIsOmegaChainCompleteUnitBall (P : Type u) [PositiveCone P] :
    IsOmegaChainComplete (unitBall P) where
  exists_isLUB_monotone u hu := by
    rcases exists_isLUB_of_monotone_unitBall (Subtype.val ∘ u)
      (fun _ _ hmn ↦ hu hmn) (fun n ↦ (u n).2) with ⟨s, hs, hs1⟩
    exact ⟨⟨s, hs1⟩, isLUB_subtype_of_isLUB hs1 hs⟩

/-! ### 3. Canonical Positive Cone Structure on `ℝ≥0` -/

/-- `ℝ≥0` is a positive cone with `coneNorm = id` and its standard `AddCommMonoid`,
`Module ℝ≥0`, and `PartialOrder` instances. -/
instance instPositiveConeNNReal : PositiveCone ℝ≥0 where
  add_left_cancel' _ _ _ h := add_left_cancel h
  eq_zero_of_add_eq_zero _ _ h := (add_eq_zero.mp h).1
  le_iff_exists_add a b :=
    ⟨fun h ↦ ⟨b - a, (add_tsub_cancel_of_le h).symm⟩, fun ⟨_, hc⟩ ↦ hc ▸ le_self_add⟩
  coneNorm := id
  coneNorm_smul _ _ := rfl
  eq_zero_of_coneNorm_eq_zero _ h := h
  coneNorm_add_le _ _ := le_rfl
  coneNorm_le_add _ _ := le_self_add
  exists_isLUB_of_monotone_unitBall u _ h1 := by
    have hne : (Set.range u).Nonempty := ⟨u 0, 0, rfl⟩
    have hbdd : BddAbove (Set.range u) := ⟨1, by rintro _ ⟨n, rfl⟩; exact h1 n⟩
    refine ⟨sSup (Set.range u), isLUB_csSup hne hbdd, ?_⟩
    exact csSup_le hne (by rintro _ ⟨n, rfl⟩; exact h1 n)

/-- The cone norm on `ℝ≥0` is the identity. -/
@[simp]
theorem coneNorm_nnreal (x : ℝ≥0) : coneNorm x = x := rfl

/-! ### 4. Linear Maps, Dual Cones, and Norm-Contractive Morphisms -/

section IsConeLinearSection
variable {P : Type u} {Q : Type v}
variable [PositiveCone P] [PositiveCone Q]

/-- A map between positive cones is cone-linear if it preserves addition and `ℝ≥0`-scalar
multiplication. -/
def IsConeLinear (f : P → Q) : Prop :=
  (∀ x y : P, f (x + y) = f x + f y) ∧ (∀ (a : ℝ≥0) (x : P), f (a • x) = a • f x)

/-- Unfolding identity for `Order.IsConeLinear`. -/
theorem isConeLinear_def (f : P → Q) :
    IsConeLinear f =
      ((∀ x y : P, f (x + y) = f x + f y) ∧ (∀ (a : ℝ≥0) (x : P), f (a • x) = a • f x)) := by
  rfl

/-- Characterization of `Order.IsConeLinear`. -/
theorem isConeLinear_iff {f : P → Q} :
    IsConeLinear f ↔
      (∀ x y : P, f (x + y) = f x + f y) ∧ (∀ (a : ℝ≥0) (x : P), f (a • x) = a • f x) := Iff.rfl

/-- Every cone-linear map preserves `0`. -/
theorem IsConeLinear.map_zero {f : P → Q} (hf : IsConeLinear f) : f 0 = 0 := by
  have h := hf.2 0 0
  simpa using h

/-- Every cone-linear map is monotone with respect to the additive partial orders. -/
theorem IsConeLinear.mono {f : P → Q} (hf : IsConeLinear f) : Monotone f := by
  intro x y hxy
  rcases (Precone.le_iff_exists_add x y).mp hxy with ⟨c, rfl⟩
  rw [hf.1]
  exact Precone.le_add_right (f x) (f c)

/-- Every cone-linear map preserves `Precone.coneSub`. -/
theorem IsConeLinear.map_coneSub {f : P → Q} (hf : IsConeLinear f) {x y : P} (h : y ≤ x) :
    f (Precone.coneSub x y h) = Precone.coneSub (f x) (f y) (hf.mono h) := by
  symm
  rw [Precone.coneSub_eq_iff, ← hf.1, Precone.add_coneSub_cancel]

end IsConeLinearSection

/-- An $\omega$-continuous `ℝ≥0`-linear map between positive cones. -/
structure ConeLinearMap (P : Type u) (Q : Type v) [PositiveCone P] [PositiveCone Q] where
  /-- The underlying function. -/
  toFun : P → Q
  /-- Preservation of addition. -/
  map_add' : ∀ x y : P, toFun (x + y) = toFun x + toFun y
  /-- Preservation of `ℝ≥0`-scalar multiplication. -/
  map_smul' : ∀ (a : ℝ≥0) (x : P), toFun (a • x) = a • toFun x
  /-- $\omega$-order continuity of the underlying function. -/
  omegaContinuous' : IsOmegaContinuous toFun

/-- `FunLike` instance for `Order.ConeLinearMap`. -/
instance instFunLikeConeLinearMap {P : Type u} {Q : Type v} [PositiveCone P] [PositiveCone Q] :
    FunLike (ConeLinearMap P Q) P Q where
  coe := ConeLinearMap.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

namespace ConeLinearMap

section Basic
variable {P : Type u} {Q : Type v} {R : Type w}
variable [PositiveCone P] [PositiveCone Q] [PositiveCone R]

/-- Extensionality for `Order.ConeLinearMap`. -/
@[ext]
theorem ext {f g : ConeLinearMap P Q} (h : ∀ x : P, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of a constructed `Order.ConeLinearMap`. -/
@[simp]
theorem coe_mk (f : P → Q) (hadd : ∀ x y : P, f (x + y) = f x + f y)
    (hsmul : ∀ (a : ℝ≥0) (x : P), f (a • x) = a • f x) (hcont : IsOmegaContinuous f) :
    ((⟨f, hadd, hsmul, hcont⟩ : ConeLinearMap P Q) : P → Q) = f := rfl

/-- Coercion agrees with `toFun`. -/
@[simp]
theorem toFun_eq_coe (f : ConeLinearMap P Q) : f.toFun = f := rfl

/-- A cone-linear map preserves addition. -/
@[simp]
theorem map_add (f : ConeLinearMap P Q) (x y : P) : f (x + y) = f x + f y :=
  f.map_add' x y

/-- A cone-linear map preserves `ℝ≥0`-scalar multiplication. -/
@[simp]
theorem map_smul (f : ConeLinearMap P Q) (a : ℝ≥0) (x : P) : f (a • x) = a • f x :=
  f.map_smul' a x

/-- Every `Order.ConeLinearMap` satisfies `Order.IsConeLinear`. -/
theorem isConeLinear (f : ConeLinearMap P Q) : IsConeLinear f :=
  ⟨f.map_add', f.map_smul'⟩

/-- A cone-linear map preserves `0`. -/
@[simp]
theorem map_zero (f : ConeLinearMap P Q) : f 0 = 0 :=
  f.isConeLinear.map_zero

/-- Every `Order.ConeLinearMap` is $\omega$-continuous. -/
theorem omegaContinuous (f : ConeLinearMap P Q) : IsOmegaContinuous f :=
  f.omegaContinuous'

/-- Every `Order.ConeLinearMap` is monotone. -/
theorem monotone (f : ConeLinearMap P Q) : Monotone f :=
  f.isConeLinear.mono

end Basic

/-- The identity $\omega$-continuous linear map on a positive cone `P`. -/
@[expose]
def id (P : Type u) [PositiveCone P] : ConeLinearMap P P where
  toFun := _root_.id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  omegaContinuous' := IsOmegaContinuous.id

/-- Unfolding identity for `Order.ConeLinearMap.id`. -/
theorem id_def (P : Type u) [PositiveCone P] :
    ConeLinearMap.id P = ⟨_root_.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, IsOmegaContinuous.id⟩ := rfl

section Comp
variable {P : Type u} {Q : Type v} {R : Type w}
variable [PositiveCone P] [PositiveCone Q] [PositiveCone R]

/-- Evaluation of `Order.ConeLinearMap.id`. -/
@[simp]
theorem id_apply (x : P) : ConeLinearMap.id P x = x := rfl

/-- Composition of $\omega$-continuous linear maps between positive cones. -/
@[expose]
def comp (g : ConeLinearMap Q R) (f : ConeLinearMap P Q) : ConeLinearMap P R where
  toFun := g ∘ f
  map_add' x y := by simp
  map_smul' a x := by simp
  omegaContinuous' := g.omegaContinuous.comp f.omegaContinuous

/-- Unfolding identity for `Order.ConeLinearMap.comp`. -/
theorem comp_def (g : ConeLinearMap Q R) (f : ConeLinearMap P Q) :
    g.comp f =
      ⟨g ∘ f, fun x y ↦ by simp, fun a x ↦ by simp,
        g.omegaContinuous.comp f.omegaContinuous⟩ := rfl

/-- Evaluation of `Order.ConeLinearMap.comp`. -/
@[simp]
theorem comp_apply (g : ConeLinearMap Q R) (f : ConeLinearMap P Q) (x : P) :
    g.comp f x = g (f x) := rfl

/-- Composing with `id` on the right is the identity. -/
@[simp]
theorem comp_id (f : ConeLinearMap P Q) : f.comp (ConeLinearMap.id P) = f := by
  ext x; rfl

/-- Composing with `id` on the left is the identity. -/
@[simp]
theorem id_comp (f : ConeLinearMap P Q) : (ConeLinearMap.id Q).comp f = f := by
  ext x; rfl

/-- Composition of `Order.ConeLinearMap`s is associative. -/
theorem comp_assoc {S : Type*} [PositiveCone S] (h : ConeLinearMap R S)
    (g : ConeLinearMap Q R) (f : ConeLinearMap P Q) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x; rfl

end Comp

/-- The zero $\omega$-continuous linear map between positive cones. -/
@[expose]
def zero (P : Type u) (Q : Type v) [PositiveCone P] [PositiveCone Q] :
    ConeLinearMap P Q where
  toFun := fun _ ↦ 0
  map_add' _ _ := (add_zero 0).symm
  map_smul' _ _ := (smul_zero _).symm
  omegaContinuous' := isOmegaContinuous_const 0

/-- Unfolding identity for `Order.ConeLinearMap.zero`. -/
theorem zero_def (P : Type u) (Q : Type v) [PositiveCone P] [PositiveCone Q] :
    ConeLinearMap.zero P Q =
      ⟨fun _ ↦ 0, fun _ _ ↦ (add_zero 0).symm, fun _ _ ↦ (smul_zero _).symm,
        isOmegaContinuous_const 0⟩ := rfl

section ZeroApi
variable {P : Type u} {Q : Type v} [PositiveCone P] [PositiveCone Q]

/-- Evaluation of `Order.ConeLinearMap.zero`. -/
@[simp]
theorem zero_apply (x : P) : ConeLinearMap.zero P Q x = 0 := rfl

/-- `Zero` instance on `Order.ConeLinearMap`. -/
instance instZero : Zero (ConeLinearMap P Q) :=
  ⟨ConeLinearMap.zero P Q⟩

/-- Evaluation of `0 : ConeLinearMap P Q`. -/
@[simp]
theorem zero_coe_apply (x : P) : (0 : ConeLinearMap P Q) x = 0 := rfl

end ZeroApi

end ConeLinearMap

/-- The dual cone of `P`: $\omega$-continuous `ℝ≥0`-linear functionals `P → ℝ≥0`. -/
abbrev ConeDual (P : Type u) [PositiveCone P] := ConeLinearMap P ℝ≥0

section ConeDualApi
variable {P : Type u} [PositiveCone P]

/-- The operator norm `sup_{x ∈ unitBall P} ℓ x` of a dual cone functional `ℓ : ConeDual P`. -/
noncomputable def coneDualNorm (ℓ : ConeDual P) : ℝ≥0 :=
  sSup (ℓ '' unitBall P)

/-- Unfolding identity for `Order.coneDualNorm`. -/
theorem coneDualNorm_def (ℓ : ConeDual P) :
    coneDualNorm ℓ = sSup (ℓ '' unitBall P) := by
  rfl

/-- If `ℓ x ≤ c` for every `x` in the closed unit ball, then `coneDualNorm ℓ ≤ c`. -/
theorem coneDualNorm_le_of_forall_unitBall {ℓ : ConeDual P} {c : ℝ≥0}
    (h : ∀ x ∈ unitBall P, ℓ x ≤ c) : coneDualNorm ℓ ≤ c := by
  rw [coneDualNorm_def]
  refine csSup_le ⟨ℓ 0, 0, zero_mem_unitBall P, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- For a bounded dual functional `ℓ`, `ℓ x ≤ coneDualNorm ℓ * coneNorm x` for all `x : P`. -/
theorem apply_le_coneDualNorm_mul {ℓ : ConeDual P} (hb : BddAbove (ℓ '' unitBall P)) (x : P) :
    ℓ x ≤ coneDualNorm ℓ * coneNorm x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hc0 : coneNorm x ≠ 0 := mt coneNorm_eq_zero_iff.mp hx
    let y : P := (coneNorm x)⁻¹ • x
    have hy : y ∈ unitBall P := by
      simp [y, inv_mul_cancel₀ hc0]
    have hly : ℓ y ≤ coneDualNorm ℓ := le_csSup hb ⟨y, hy, rfl⟩
    have hxy : coneNorm x • y = x := by
      simp [y, smul_smul, mul_inv_cancel₀ hc0]
    calc
      ℓ x = ℓ (coneNorm x • y) := by rw [hxy]
      _ = coneNorm x * ℓ y := ℓ.map_smul (coneNorm x) y
      _ = ℓ y * coneNorm x := mul_comm _ _
      _ ≤ coneDualNorm ℓ * coneNorm x := mul_le_mul_left hly (coneNorm x)

/-- Every nonzero bounded dual functional has strictly positive dual norm. -/
theorem coneDualNorm_pos_of_ne_zero {ℓ : ConeDual P} (hb : BddAbove (ℓ '' unitBall P))
    (hℓ : ℓ ≠ 0) : 0 < coneDualNorm ℓ := by
  have hx : ∃ x : P, ℓ x ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (ConeLinearMap.ext h)
  rcases hx with ⟨x, hx⟩
  rw [pos_iff_ne_zero]
  intro h0
  have hle := apply_le_coneDualNorm_mul hb x
  rw [h0, zero_mul] at hle
  exact hx (le_antisymm hle zero_le)

end ConeDualApi

/-- The dual norm of the zero functional is `0`. -/
@[simp]
theorem coneDualNorm_zero (P : Type u) [PositiveCone P] :
    coneDualNorm (0 : ConeDual P) = 0 :=
  le_antisymm (coneDualNorm_le_of_forall_unitBall fun _ _ ↦ by simp) zero_le

/-- A morphism of positive cones: an $\omega$-continuous linear map that is norm-contractive
(`coneNorm (f x) ≤ coneNorm x`). -/
structure ConeHom (P : Type u) (Q : Type v) [PositiveCone P] [PositiveCone Q]
    extends ConeLinearMap P Q where
  /-- Norm contractivity. -/
  coneNorm_le' : ∀ x : P, coneNorm (toFun x) ≤ coneNorm x

/-- `FunLike` instance for `Order.ConeHom`. -/
instance instFunLikeConeHom {P : Type u} {Q : Type v} [PositiveCone P] [PositiveCone Q] :
    FunLike (ConeHom P Q) P Q where
  coe f := f.toConeLinearMap.toFun
  coe_injective f g h := by
    cases f with
    | mk f' hf =>
      cases g with
      | mk g' hg =>
        have hfg : f' = g' := DFunLike.coe_injective h
        subst hfg
        rfl

namespace ConeHom

section Basic
variable {P : Type u} {Q : Type v} {R : Type w}
variable [PositiveCone P] [PositiveCone Q] [PositiveCone R]

/-- Extensionality for `Order.ConeHom`. -/
@[ext]
theorem ext {f g : ConeHom P Q} (h : ∀ x : P, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion through `toConeLinearMap` agrees with direct coercion. -/
@[simp]
theorem coe_toConeLinearMap (f : ConeHom P Q) :
    (f.toConeLinearMap : P → Q) = f := rfl

/-- Evaluation of a constructed `Order.ConeHom`. -/
@[simp]
theorem coe_mk (f : ConeLinearMap P Q) (hnorm : ∀ x : P, coneNorm (f x) ≤ coneNorm x) :
    ((⟨f, hnorm⟩ : ConeHom P Q) : P → Q) = f := rfl

/-- A cone morphism preserves `0`. -/
@[simp]
theorem map_zero (f : ConeHom P Q) : f 0 = 0 :=
  f.toConeLinearMap.map_zero

/-- A cone morphism preserves addition. -/
@[simp]
theorem map_add (f : ConeHom P Q) (x y : P) : f (x + y) = f x + f y :=
  f.toConeLinearMap.map_add x y

/-- A cone morphism preserves `ℝ≥0`-scalar multiplication. -/
@[simp]
theorem map_smul (f : ConeHom P Q) (a : ℝ≥0) (x : P) : f (a • x) = a • f x :=
  f.toConeLinearMap.map_smul a x

/-- Every `Order.ConeHom` is $\omega$-continuous. -/
theorem omegaContinuous (f : ConeHom P Q) : IsOmegaContinuous f :=
  f.toConeLinearMap.omegaContinuous

/-- Every `Order.ConeHom` is monotone. -/
theorem monotone (f : ConeHom P Q) : Monotone f :=
  f.toConeLinearMap.monotone

/-- Every `Order.ConeHom` is norm-contractive. -/
theorem coneNorm_le (f : ConeHom P Q) (x : P) : coneNorm (f x) ≤ coneNorm x :=
  f.coneNorm_le' x

/-- A `ConeLinearMap` is norm-contractive if and only if it maps the closed unit ball into the
closed unit ball. -/
theorem coneNorm_le_iff_unitBall {f : ConeLinearMap P Q} :
    (∀ x : P, coneNorm (f x) ≤ coneNorm x) ↔ ∀ x ∈ unitBall P, coneNorm (f x) ≤ 1 := by
  constructor
  · intro h x hx
    exact (h x).trans hx
  · intro h x
    by_cases hx : x = 0
    · subst hx
      simp
    · have hc0 : coneNorm x ≠ 0 := mt coneNorm_eq_zero_iff.mp hx
      let y : P := (coneNorm x)⁻¹ • x
      have hy : y ∈ unitBall P := by
        simp [y, inv_mul_cancel₀ hc0]
      have hfy : coneNorm (f y) ≤ 1 := h y hy
      have hxy : coneNorm x • y = x := by
        simp [y, smul_smul, mul_inv_cancel₀ hc0]
      calc
        coneNorm (f x) = coneNorm (f (coneNorm x • y)) := by rw [hxy]
        _ = coneNorm x * coneNorm (f y) := by rw [f.map_smul, coneNorm_smul]
        _ ≤ coneNorm x * 1 := mul_le_mul_right hfy (coneNorm x)
        _ = coneNorm x := mul_one _

end Basic

/-- The identity morphism on a positive cone `P`. -/
@[expose]
def id (P : Type u) [PositiveCone P] : ConeHom P P where
  toConeLinearMap := ConeLinearMap.id P
  coneNorm_le' _ := le_rfl

/-- Unfolding identity for `Order.ConeHom.id`. -/
theorem id_def (P : Type u) [PositiveCone P] :
    ConeHom.id P = ⟨ConeLinearMap.id P, fun _ ↦ le_rfl⟩ := rfl

section Comp
variable {P : Type u} {Q : Type v} {R : Type w}
variable [PositiveCone P] [PositiveCone Q] [PositiveCone R]

/-- Evaluation of `Order.ConeHom.id`. -/
@[simp]
theorem id_apply (x : P) : ConeHom.id P x = x := rfl

/-- Composition of morphisms of positive cones. -/
@[expose]
def comp (g : ConeHom Q R) (f : ConeHom P Q) : ConeHom P R where
  toConeLinearMap := g.toConeLinearMap.comp f.toConeLinearMap
  coneNorm_le' x := (g.coneNorm_le (f x)).trans (f.coneNorm_le x)

/-- Unfolding identity for `Order.ConeHom.comp`. -/
theorem comp_def (g : ConeHom Q R) (f : ConeHom P Q) :
    g.comp f =
      ⟨g.toConeLinearMap.comp f.toConeLinearMap,
        fun x ↦ (g.coneNorm_le (f x)).trans (f.coneNorm_le x)⟩ := rfl

/-- Evaluation of `Order.ConeHom.comp`. -/
@[simp]
theorem comp_apply (g : ConeHom Q R) (f : ConeHom P Q) (x : P) :
    g.comp f x = g (f x) := rfl

/-- Composing with `id` on the right is the identity. -/
@[simp]
theorem comp_id (f : ConeHom P Q) : f.comp (ConeHom.id P) = f := by
  ext x; rfl

/-- Composing with `id` on the left is the identity. -/
@[simp]
theorem id_comp (f : ConeHom P Q) : (ConeHom.id Q).comp f = f := by
  ext x; rfl

/-- Composition of `Order.ConeHom`s is associative. -/
theorem comp_assoc {S : Type*} [PositiveCone S] (h : ConeHom R S)
    (g : ConeHom Q R) (f : ConeHom P Q) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x; rfl

end Comp

/-- The zero morphism between positive cones. -/
@[expose]
def zero (P : Type u) (Q : Type v) [PositiveCone P] [PositiveCone Q] : ConeHom P Q where
  toConeLinearMap := ConeLinearMap.zero P Q
  coneNorm_le' x := by simp

/-- Unfolding identity for `Order.ConeHom.zero`. -/
theorem zero_def (P : Type u) (Q : Type v) [PositiveCone P] [PositiveCone Q] :
    ConeHom.zero P Q = ⟨ConeLinearMap.zero P Q, fun x ↦ by simp⟩ := rfl

section ZeroApi
variable {P : Type u} {Q : Type v} [PositiveCone P] [PositiveCone Q]

/-- Evaluation of `Order.ConeHom.zero`. -/
@[simp]
theorem zero_apply (x : P) : ConeHom.zero P Q x = 0 := rfl

/-- `Zero` instance on `Order.ConeHom`. -/
instance instZero : Zero (ConeHom P Q) :=
  ⟨ConeHom.zero P Q⟩

/-- Evaluation of `0 : ConeHom P Q`. -/
@[simp]
theorem zero_coe_apply (x : P) : (0 : ConeHom P Q) x = 0 := rfl

end ZeroApi

end ConeHom

/-! ### 5. The Category of Positive Cones -/

/-- The bundled category of positive cones and norm-contractive $\omega$-continuous linear
morphisms. -/
structure PositiveConeCat : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The positive cone structure on `carrier`. -/
  [str : PositiveCone carrier]

/-- Coercion from an object of `Order.PositiveConeCat` to its underlying type. -/
instance instCoeSortPositiveConeCat : CoeSort PositiveConeCat.{u} (Type u) :=
  ⟨PositiveConeCat.carrier⟩

/-- The `Order.PositiveCone` instance on the carrier of an object of `Order.PositiveConeCat`. -/
instance instPositiveConePositiveConeCat (P : PositiveConeCat.{u}) : PositiveCone P :=
  P.str

namespace PositiveConeCat

/-- Construct an object of `Order.PositiveConeCat` from a type equipped with `PositiveCone`. -/
@[expose]
def of (P : Type u) [PositiveCone P] : PositiveConeCat.{u} :=
  ⟨P⟩

/-- Unfolding identity for `Order.PositiveConeCat.of`. -/
theorem of_def (P : Type u) [PositiveCone P] : PositiveConeCat.of P = ⟨P⟩ := rfl

/-- The underlying type of `PositiveConeCat.of P` is `P`. -/
@[simp]
theorem coe_of (P : Type u) [PositiveCone P] : (PositiveConeCat.of P : Type u) = P := rfl

/-- Morphisms in `Order.PositiveConeCat`. -/
structure Hom (P Q : PositiveConeCat.{u}) : Type u where
  /-- The underlying norm-contractive $\omega$-continuous linear map. -/
  hom : ConeHom P Q

/-- Extensionality for `Order.PositiveConeCat.Hom`. -/
@[ext]
theorem Hom.ext {P Q : PositiveConeCat.{u}} {f g : Hom P Q} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  congr

/-- Category structure on `Order.PositiveConeCat`. -/
instance instCategory : Category.{u} PositiveConeCat.{u} where
  Hom P Q := PositiveConeCat.Hom P Q
  id P := ⟨ConeHom.id P⟩
  comp f g := ⟨g.hom.comp f.hom⟩
  id_comp _ := Hom.ext (ConeHom.comp_id _)
  comp_id _ := Hom.ext (ConeHom.id_comp _)
  assoc _ _ _ := Hom.ext (ConeHom.comp_assoc _ _ _).symm

/-- Package a `ConeHom` as a morphism in `Order.PositiveConeCat`. -/
@[expose]
def ofHom {P Q : PositiveConeCat.{u}} (f : ConeHom P Q) : P ⟶ Q :=
  ⟨f⟩

/-- Unfolding identity for `Order.PositiveConeCat.ofHom`. -/
theorem ofHom_def {P Q : PositiveConeCat.{u}} (f : ConeHom P Q) :
    PositiveConeCat.ofHom f = ⟨f⟩ := rfl

/-- Unwrapping `ofHom` recovers the underlying `ConeHom`. -/
@[simp]
theorem hom_ofHom {P Q : PositiveConeCat.{u}} (f : ConeHom P Q) :
    (PositiveConeCat.ofHom f).hom = f := rfl

/-- The underlying `ConeHom` of the identity morphism in `PositiveConeCat`. -/
@[simp]
theorem hom_id (P : PositiveConeCat.{u}) : (𝟙 P : P ⟶ P).hom = ConeHom.id P := rfl

/-- The underlying `ConeHom` of a composite morphism in `PositiveConeCat`. -/
@[simp]
theorem hom_comp {P Q R : PositiveConeCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Pointwise extensionality for morphisms in `Order.PositiveConeCat`. -/
theorem hom_ext {P Q : PositiveConeCat.{u}} {f g : P ⟶ Q}
    (h : ∀ x : P, f.hom x = g.hom x) : f = g :=
  Hom.ext (ConeHom.ext h)

end PositiveConeCat

/-! ### 6. Universe-Polymorphic Canonical Instances (`ZeroCone` and `ULiftCone`) -/

/-- The one-element (zero) positive cone in an arbitrary universe `u`. -/
structure ZeroCone : Type u where
  /-- The unique element of `ZeroCone`. -/
  of ::

/-- `ZeroCone` has a unique element. -/
instance instUniqueZeroCone : Unique ZeroCone.{u} where
  default := ZeroCone.of
  uniq x := by cases x; rfl

/-- The trivial positive cone structure on `Order.ZeroCone`. -/
instance instPositiveConeZeroCone : PositiveCone ZeroCone.{u} where
  zero := ZeroCone.of
  add _ _ := ZeroCone.of
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  nsmul _ _ := ZeroCone.of
  add_comm _ _ := rfl
  smul _ _ := ZeroCone.of
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  zero_smul _ := rfl
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  le_antisymm x y _ _ := Subsingleton.elim x y
  add_left_cancel' _ x y _ := Subsingleton.elim x y
  eq_zero_of_add_eq_zero x _ _ := Subsingleton.elim x ZeroCone.of
  le_iff_exists_add _ _ := ⟨fun _ ↦ ⟨ZeroCone.of, rfl⟩, fun _ ↦ trivial⟩
  coneNorm _ := 0
  coneNorm_smul _ _ := (mul_zero _).symm
  eq_zero_of_coneNorm_eq_zero x _ := Subsingleton.elim x ZeroCone.of
  coneNorm_add_le _ _ := by simp
  coneNorm_le_add _ _ := by simp
  exists_isLUB_of_monotone_unitBall _ _ _ :=
    ⟨ZeroCone.of, ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩, zero_le⟩

/-- The cone norm on `Order.ZeroCone` is identically `0`. -/
@[simp]
theorem coneNorm_zeroCone (x : ZeroCone.{u}) : coneNorm x = 0 := rfl

/-- Universe-lifted wrapper of a positive cone `P : Type v` into `Type (max u v)`. -/
structure ULiftCone (P : Type v) : Type (max u v) where
  /-- Lift an element of `P` into `ULiftCone P`. -/
  up ::
  /-- Extract the underlying element of `P`. -/
  down : P

namespace ULiftCone

/-- Extensionality for `Order.ULiftCone`. -/
@[ext]
theorem ext {P : Type v} {x y : ULiftCone.{u} P} (h : x.down = y.down) : x = y := by
  cases x
  cases y
  congr

/-- Transport a `PositiveCone` structure across `Order.ULiftCone`. -/
instance instPositiveCone {P : Type v} [PositiveCone P] : PositiveCone (ULiftCone.{u} P) where
  zero := up 0
  add x y := up (x.down + y.down)
  add_assoc x y z := ext (add_assoc x.down y.down z.down)
  zero_add x := ext (zero_add x.down)
  add_zero x := ext (add_zero x.down)
  nsmul n x := up (n • x.down)
  nsmul_zero x := ext (zero_nsmul x.down)
  nsmul_succ n x := ext (succ_nsmul x.down n)
  add_comm x y := ext (add_comm x.down y.down)
  smul a x := up (a • x.down)
  one_smul x := ext (one_smul ℝ≥0 x.down)
  mul_smul a b x := ext (mul_smul a b x.down)
  smul_zero a := ext (smul_zero a)
  smul_add a x y := ext (smul_add a x.down y.down)
  add_smul a b x := ext (add_smul a b x.down)
  zero_smul x := ext (zero_smul ℝ≥0 x.down)
  le x y := x.down ≤ y.down
  le_refl x := le_refl x.down
  le_trans _ _ _ := le_trans
  le_antisymm _ _ hxy hyx := ext (le_antisymm hxy hyx)
  add_left_cancel' a b c h := ext (Precone.add_left_cancel (congrArg down h))
  eq_zero_of_add_eq_zero a b h :=
    ext (Precone.eq_zero_of_add_eq_zero a.down b.down (congrArg down h))
  le_iff_exists_add a b := by
    change a.down ≤ b.down ↔ ∃ c : ULiftCone.{u} P, b = up (a.down + c.down)
    rw [Precone.le_iff_exists_add]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨up c, ext hc⟩, fun ⟨c, hc⟩ ↦ ⟨c.down, congrArg down hc⟩⟩
  coneNorm x := coneNorm x.down
  coneNorm_smul a x := coneNorm_smul a x.down
  eq_zero_of_coneNorm_eq_zero x h := ext (eq_zero_of_coneNorm_eq_zero x.down h)
  coneNorm_add_le x y := coneNorm_add_le x.down y.down
  coneNorm_le_add x y := coneNorm_le_add x.down y.down
  exists_isLUB_of_monotone_unitBall u hu h1 := by
    rcases exists_isLUB_of_monotone_unitBall (fun n ↦ (u n).down) hu h1 with ⟨s, hs, hs1⟩
    refine ⟨up s, ⟨?_, ?_⟩, hs1⟩
    · rintro _ ⟨n, rfl⟩
      exact hs.1 ⟨n, rfl⟩
    · intro y hy
      exact hs.2 (by rintro _ ⟨n, rfl⟩; exact hy ⟨n, rfl⟩)

/-- `down` of `0 : ULiftCone P` is `0`. -/
@[simp]
theorem down_zero {P : Type v} [PositiveCone P] : (0 : ULiftCone.{u} P).down = 0 := rfl

/-- `down` preserves addition in `ULiftCone P`. -/
@[simp]
theorem down_add {P : Type v} [PositiveCone P] (x y : ULiftCone.{u} P) :
    (x + y).down = x.down + y.down := rfl

/-- `down` preserves `ℝ≥0`-scalar multiplication in `ULiftCone P`. -/
@[simp]
theorem down_smul {P : Type v} [PositiveCone P] (a : ℝ≥0) (x : ULiftCone.{u} P) :
    (a • x).down = a • x.down := rfl

/-- Order characterization in `ULiftCone P`. -/
@[simp]
theorem le_iff {P : Type v} [PositiveCone P] (x y : ULiftCone.{u} P) :
    x ≤ y ↔ x.down ≤ y.down := Iff.rfl

/-- Cone norm on `ULiftCone P` is computed on `down`. -/
@[simp]
theorem coneNorm_eq {P : Type v} [PositiveCone P] (x : ULiftCone.{u} P) :
    coneNorm x = coneNorm x.down := rfl

end ULiftCone

/-- The unit positive cone `ULiftCone.{u} ℝ≥0` as an object of `Order.PositiveConeCat.{u}`. -/
@[expose]
def unitCone : PositiveConeCat.{u} :=
  PositiveConeCat.of (ULiftCone.{u} ℝ≥0)

/-- Unfolding identity for `Order.unitCone`. -/
theorem unitCone_def : unitCone.{u} = PositiveConeCat.of (ULiftCone.{u} ℝ≥0) := rfl

/-- The underlying type of `Order.unitCone.{u}` is `ULiftCone.{u} ℝ≥0`. -/
@[simp]
theorem unitCone_carrier : (unitCone.{u} : Type u) = ULiftCone.{u} ℝ≥0 := rfl

/-- The zero positive cone `ZeroCone.{u}` as an object of `Order.PositiveConeCat.{u}`. -/
@[expose]
def zeroCone : PositiveConeCat.{u} :=
  PositiveConeCat.of ZeroCone.{u}

/-- Unfolding identity for `Order.zeroCone`. -/
theorem zeroCone_def : zeroCone.{u} = PositiveConeCat.of ZeroCone.{u} := rfl

/-- The underlying type of `Order.zeroCone.{u}` is `ZeroCone.{u}`. -/
@[simp]
theorem zeroCone_carrier : (zeroCone.{u} : Type u) = ZeroCone.{u} := rfl

/-- Non-vacuity witness: `ULiftCone.up 1` is a nonzero element of `Order.unitCone.{u}`. -/
theorem unitCone_one_ne_zero : (ULiftCone.up (1 : ℝ≥0) : unitCone.{u}) ≠ 0 := by
  intro h
  have h1 : (1 : ℝ≥0) = 0 := congrArg ULiftCone.down h
  exact one_ne_zero h1

/-- Non-vacuity witness: `ULiftCone.up 1` has cone norm `1` in `Order.unitCone.{u}`. -/
theorem coneNorm_unitCone_one : coneNorm (ULiftCone.up (1 : ℝ≥0) : unitCone.{u}) = 1 := rfl

end Order
