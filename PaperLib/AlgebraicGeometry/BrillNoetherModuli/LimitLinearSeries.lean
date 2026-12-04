module

public import PaperLib.AlgebraicGeometry.Curves.BrillNoether
public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.VirtualDimension
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Cycle

/-!
# Eisenbud–Harris Limit Linear Series, Vanishing Sequences, and Compact-Type Additivity

This module formalizes vanishing sequences, ramification sequences, Riemann–Roch filtration
jumps at rational places, Eisenbud–Harris node compatibility and weight bounds, adjusted
Brill–Noether numbers, and subadditivity across clutching and compact-type dual graphs:

* **Vanishing and ramification sequences**: `AlgebraicGeometry.IsVanishingSeq`,
  `AlgebraicGeometry.IsRamificationSeq`, `AlgebraicGeometry.VanishingSeq`,
  `AlgebraicGeometry.RamificationSeq`, `AlgebraicGeometry.ramificationOfVanishing`,
  `AlgebraicGeometry.vanishingOfRamification`, `AlgebraicGeometry.ramificationWeight`, and
  bijections `AlgebraicGeometry.vanishingSeqEquivRamificationSeq` and
  `AlgebraicGeometry.vanishingSeqEquivPowersetCard` of size `(d + 1).choose (r + 1)`.
* **Riemann–Roch filtration jumps**: `TauCeti.Divisor.vanishingOrderFinset` for `V ≤ L(D)` at a
  rational place `P` (without requiring `0 ≤ D`), step drop `≤ 1`, `V ⊓ L(D - (d + 1)P) = ⊥`,
  jump count `r + 1`, and `TauCeti.Divisor.vanishingSeqOfSubspace`, with a `RatFunc` witness.
* **Node gluing and adjusted $\rho$**: `AlgebraicGeometry.IsCompatibleNodePair`,
  `AlgebraicGeometry.IsRefinedNodePair`, node weight bound `(r + 1) * (d - r) ≤ w(a) + w(b)`
  (equality iff refined), and `AlgebraicGeometry.adjustedBrillNoetherNumber`.
* **Compact-type dual graphs**: two-component clutching subadditivity,
  `TauCeti.DualGraph.IsCompactType` (`G.firstBetti = 0`), tree edge–vertex and genus identities,
  `clutch` closure, positive/negative witnesses (`singleVertex` clutch vs `cycle 3`), and global
  subadditivity of `TauCeti.DualGraph.vertexAdjustedBrillNoether`.

## Main declarations

* `AlgebraicGeometry.IsVanishingSeq`, `AlgebraicGeometry.VanishingSeq`,
  `AlgebraicGeometry.IsRamificationSeq`, `AlgebraicGeometry.RamificationSeq`,
  `AlgebraicGeometry.ramificationOfVanishing`, `AlgebraicGeometry.vanishingOfRamification`,
  `AlgebraicGeometry.ramificationWeight`, `AlgebraicGeometry.vanishingSeqEquivRamificationSeq`,
  `AlgebraicGeometry.vanishingSeqEquivPowersetCard`, `AlgebraicGeometry.card_vanishingSeq`.
* `TauCeti.Divisor.vanishingOrderFinset`, `TauCeti.Divisor.card_vanishingOrderFinset`,
  `TauCeti.Divisor.vanishingSeqOfSubspace`, `TauCeti.Divisor.isVanishingSeq_vanishingSeqOfSubspace`.
* `AlgebraicGeometry.IsCompatibleNodePair`, `AlgebraicGeometry.IsRefinedNodePair`,
  `AlgebraicGeometry.ramificationWeight_add_eq`, `AlgebraicGeometry.le_ramificationWeight_add`,
  `AlgebraicGeometry.ramificationWeight_add_eq_iff_isRefinedNodePair`,
  `AlgebraicGeometry.adjustedBrillNoetherNumber`,
  `AlgebraicGeometry.adjustedBrillNoetherNumber_clutch_le`,
  `AlgebraicGeometry.adjustedBrillNoetherNumber_clutch_eq_iff_isRefinedNodePair`.
* `TauCeti.DualGraph.IsCompactType`, `TauCeti.DualGraph.vertexAdjustedBrillNoether`,
  `TauCeti.DualGraph.sum_vertexAdjustedBrillNoether_le`,
  `TauCeti.DualGraph.sum_vertexAdjustedBrillNoether_eq_iff`,
  `TauCeti.DualGraph.brillNoetherNumber_nonneg_of_isCompactType`.
-/

@[expose] public section

/-! ### Vanishing sequences, ramification sequences, and combinatorial enumeration -/

section VanishingAndRamification

namespace AlgebraicGeometry

/-- An `(r, d)`-**vanishing sequence** is a strictly increasing tuple
$0 \le a_0 < a_1 < \dots < a_r \le d$ in $\mathbb{N}^{r + 1}$. -/
def IsVanishingSeq (r d : ℕ) (a : Fin (r + 1) → ℕ) : Prop := StrictMono a ∧ ∀ i, a i ≤ d

/-- Definitional unfolding of `IsVanishingSeq`. -/
theorem isVanishingSeq_def (r d : ℕ) (a : Fin (r + 1) → ℕ) :
    IsVanishingSeq r d a = (StrictMono a ∧ ∀ i, a i ≤ d) := rfl

/-- Characterization of `IsVanishingSeq` as strict monotonicity and degree bound. -/
@[grind =] theorem isVanishingSeq_iff {r d : ℕ} {a : Fin (r + 1) → ℕ} :
    IsVanishingSeq r d a ↔ StrictMono a ∧ ∀ i, a i ≤ d := Iff.rfl

/-- Subtype of `(r, d)`-vanishing sequences $0 \le a_0 < a_1 < \dots < a_r \le d$. -/
abbrev VanishingSeq (r d : ℕ) : Type := {a : Fin (r + 1) → ℕ // IsVanishingSeq r d a}

/-- An `(r, d)`-**ramification sequence** is a nondecreasing tuple $\alpha \in \mathbb{N}^{r + 1}$
satisfying $\alpha_i + r \le d$ for all $i$ (avoiding $\mathbb{N}$-clamping when $d < r$). -/
def IsRamificationSeq (r d : ℕ) (α : Fin (r + 1) → ℕ) : Prop := Monotone α ∧ ∀ i, α i + r ≤ d

/-- Definitional unfolding of `IsRamificationSeq`. -/
theorem isRamificationSeq_def (r d : ℕ) (α : Fin (r + 1) → ℕ) :
    IsRamificationSeq r d α = (Monotone α ∧ ∀ i, α i + r ≤ d) := rfl

/-- Characterization of `IsRamificationSeq` as monotonicity and shifted degree bound. -/
@[grind =] theorem isRamificationSeq_iff {r d : ℕ} {α : Fin (r + 1) → ℕ} :
    IsRamificationSeq r d α ↔ Monotone α ∧ ∀ i, α i + r ≤ d := Iff.rfl

/-- For $r \le d$, $\alpha_i + r \le d$ in `IsRamificationSeq` is equivalent to
$\alpha_i \le d - r$. -/
theorem isRamificationSeq_iff_le_sub {r d : ℕ} (hrd : r ≤ d) {α : Fin (r + 1) → ℕ} :
    IsRamificationSeq r d α ↔ Monotone α ∧ ∀ i, α i ≤ d - r := by
  rw [isRamificationSeq_iff]; exact and_congr_right' (forall_congr' fun _ ↦ by omega)

/-- Subtype of `(r, d)`-ramification sequences $0 \le \alpha_0 \le \dots \le \alpha_r$ with
$\alpha_i + r \le d$. -/
abbrev RamificationSeq (r d : ℕ) : Type := {α : Fin (r + 1) → ℕ // IsRamificationSeq r d α}

/-- The **ramification sequence** $\alpha_i(a) := a_i - i$ associated to $a$. -/
def ramificationOfVanishing {r : ℕ} (a : Fin (r + 1) → ℕ) (i : Fin (r + 1)) : ℕ := a i - i.val

/-- Definitional unfolding of `ramificationOfVanishing`. -/
theorem ramificationOfVanishing_def {r : ℕ} (a : Fin (r + 1) → ℕ) :
    ramificationOfVanishing a = fun i ↦ a i - i.val := rfl

/-- Pointwise evaluation of `ramificationOfVanishing`. -/
@[simp, grind =] theorem ramificationOfVanishing_apply {r : ℕ} (a : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) : ramificationOfVanishing a i = a i - i.val := rfl

/-- The **vanishing sequence** $a_i(\alpha) := \alpha_i + i$ reconstructed from $\alpha$. -/
def vanishingOfRamification {r : ℕ} (α : Fin (r + 1) → ℕ) (i : Fin (r + 1)) : ℕ := α i + i.val

/-- Definitional unfolding of `vanishingOfRamification`. -/
theorem vanishingOfRamification_def {r : ℕ} (α : Fin (r + 1) → ℕ) :
    vanishingOfRamification α = fun i ↦ α i + i.val := rfl

/-- Pointwise evaluation of `vanishingOfRamification`. -/
@[simp, grind =] theorem vanishingOfRamification_apply {r : ℕ} (α : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) : vanishingOfRamification α i = α i + i.val := rfl

/-- `ramificationOfVanishing` is a left inverse to `vanishingOfRamification`. -/
@[simp, grind =] theorem ramificationOfVanishing_vanishingOfRamification {r : ℕ}
    (α : Fin (r + 1) → ℕ) : ramificationOfVanishing (vanishingOfRamification α) = α := by
  ext i; simp

/-- The **total ramification weight** $w(a) := \sum_{i = 0}^{r} (a_i - i) \in \mathbb{N}$ of $a$. -/
def ramificationWeight {r : ℕ} (a : Fin (r + 1) → ℕ) : ℕ :=
  ∑ i : Fin (r + 1), ramificationOfVanishing a i

/-- Definitional unfolding of `ramificationWeight`. -/
theorem ramificationWeight_def {r : ℕ} (a : Fin (r + 1) → ℕ) :
    ramificationWeight a = ∑ i : Fin (r + 1), ramificationOfVanishing a i := rfl

/-- The total ramification weight of `vanishingOfRamification α` is the sum $\sum_i \alpha_i$. -/
@[simp, grind =] theorem ramificationWeight_vanishingOfRamification {r : ℕ}
    (α : Fin (r + 1) → ℕ) :
    ramificationWeight (vanishingOfRamification α) = ∑ i : Fin (r + 1), α i := by
  rw [ramificationWeight_def, ramificationOfVanishing_vanishingOfRamification]

private lemma strictMono_fin_sub_le {n : ℕ} {a : Fin n → ℕ} (ha : StrictMono a)
    {i j : Fin n} (hij : i ≤ j) : a i + (j.val - i.val) ≤ a j := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
  suffices h : ∀ m : ℕ, (hm : i.val + m < n) → a i + m ≤ a ⟨i.val + m, hm⟩ by
    rw [show j.val - i.val = k by omega, ← (Fin.ext hk.symm : (⟨i.val + k, hk ▸ j.2⟩ : Fin n) = j)]
    exact h k (hk ▸ j.2)
  intro m; induction m with
  | zero => intro hm; simp
  | succ m ih =>
    intro hm; have hm' : i.val + m < n := by omega
    have hstep := ha (Fin.mk_lt_mk.mpr (by omega) : ⟨i.val + m, hm'⟩ < ⟨i.val + (m + 1), hm⟩)
    have hprev := ih hm'; omega

/-- Every `(r, d)`-vanishing sequence satisfies $i \le a_i$ (so $a_i - i$ never clamps in
$\mathbb{N}$). -/
theorem IsVanishingSeq.val_le {r d : ℕ} {a : Fin (r + 1) → ℕ} (ha : IsVanishingSeq r d a)
    (i : Fin (r + 1)) : i.val ≤ a i := by
  have h := strictMono_fin_sub_le ha.1 (Fin.zero_le i); rw [Fin.val_zero, Nat.sub_zero] at h; omega

/-- `vanishingOfRamification` is a left inverse to `ramificationOfVanishing` on `IsVanishingSeq`. -/
theorem IsVanishingSeq.vanishingOfRamification_ramificationOfVanishing {r d : ℕ}
    {a : Fin (r + 1) → ℕ} (ha : IsVanishingSeq r d a) :
    vanishingOfRamification (ramificationOfVanishing a) = a := by
  ext i; have hi := ha.val_le i
  simp only [vanishingOfRamification_apply, ramificationOfVanishing_apply]; omega

/-- Every `(r, d)`-vanishing sequence forces $r \le d$. -/
theorem IsVanishingSeq.le_degree {r d : ℕ} {a : Fin (r + 1) → ℕ} (ha : IsVanishingSeq r d a) :
    r ≤ d := (ha.val_le ⟨r, Nat.lt_succ_self r⟩).trans (ha.2 ⟨r, Nat.lt_succ_self r⟩)

/-- Every `(r, d)`-ramification sequence forces $r \le d$. -/
theorem IsRamificationSeq.le_degree {r d : ℕ} {α : Fin (r + 1) → ℕ}
    (hα : IsRamificationSeq r d α) : r ≤ d := by have h := hα.2 0; omega

/-- The minimal `(r, d)`-vanishing sequence $i \mapsto i$ when $r \le d$. -/
theorem isVanishingSeq_val {r d : ℕ} (hrd : r ≤ d) :
    IsVanishingSeq r d (fun i : Fin (r + 1) ↦ i.val) :=
  ⟨fun _ _ h ↦ h, fun i ↦ (Nat.lt_succ_iff.mp i.2).trans hrd⟩

/-- An `(r, d)`-vanishing sequence exists if and only if $r \le d$. -/
theorem exists_isVanishingSeq_iff {r d : ℕ} :
    (∃ a : Fin (r + 1) → ℕ, IsVanishingSeq r d a) ↔ r ≤ d :=
  ⟨fun ⟨_, ha⟩ ↦ ha.le_degree, fun hrd ↦ ⟨fun i ↦ i.val, isVanishingSeq_val hrd⟩⟩

/-- An `(r, d)`-ramification sequence exists if and only if $r \le d$. -/
theorem exists_isRamificationSeq_iff {r d : ℕ} :
    (∃ α : Fin (r + 1) → ℕ, IsRamificationSeq r d α) ↔ r ≤ d :=
  ⟨fun ⟨_, hα⟩ ↦ hα.le_degree, fun hrd ↦ ⟨0, monotone_const, fun _ ↦ by simp [hrd]⟩⟩

/-- Non-tautology witness: the constant sequence $0$ fails `IsVanishingSeq r d` for $r \ge 1$. -/
theorem not_isVanishingSeq_zero_of_pos {r : ℕ} (hr : 0 < r) (d : ℕ) :
    ¬ IsVanishingSeq r d (fun _ ↦ 0) := fun ha ↦
  lt_irrefl 0 (ha.1 (show (⟨0, r.succ_pos⟩ : Fin (r + 1)) < ⟨1, Nat.succ_lt_succ hr⟩ from
    Fin.mk_lt_mk.mpr Nat.zero_lt_one))

/-- Non-tautology witness: the constant sequence $d + 1$ fails `IsRamificationSeq r d`. -/
theorem not_isRamificationSeq_succ (r d : ℕ) : ¬ IsRamificationSeq r d (fun _ ↦ d + 1) := by
  intro hα; have h : (d + 1) + r ≤ d := hα.2 0; omega

/-- For any `(r, d)`-vanishing sequence $a$, $\alpha_i(a) = a_i - i$ satisfies
`IsRamificationSeq`. -/
theorem IsVanishingSeq.isRamificationSeq_ramificationOfVanishing {r d : ℕ}
    {a : Fin (r + 1) → ℕ} (ha : IsVanishingSeq r d a) :
    IsRamificationSeq r d (ramificationOfVanishing a) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hstep := strictMono_fin_sub_le ha.1 hij; have hi := ha.val_le i
    simp only [ramificationOfVanishing_apply]; omega
  · let last : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
    have hstep := strictMono_fin_sub_le ha.1
      (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp i.2) : i ≤ last)
    have hlast : a last ≤ d := ha.2 last; have hi := ha.val_le i
    change a i + (r - i.val) ≤ a last at hstep; simp only [ramificationOfVanishing_apply]; omega

/-- For any `(r, d)`-ramification sequence $\alpha$, $a_i(\alpha) = \alpha_i + i$ satisfies
`IsVanishingSeq`. -/
theorem IsRamificationSeq.isVanishingSeq_vanishingOfRamification {r d : ℕ}
    {α : Fin (r + 1) → ℕ} (hα : IsRamificationSeq r d α) :
    IsVanishingSeq r d (vanishingOfRamification α) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hle := hα.1 hij.le; have hilt : i.val < j.val := hij
    simp only [vanishingOfRamification_apply]; omega
  · have hbound := hα.2 i; have hi := Nat.lt_succ_iff.mp i.2
    simp only [vanishingOfRamification_apply]; omega

/-- Canonical bijection `(a_0, ..., a_r) ↦ (a_0 - 0, ..., a_r - r)` between `(r, d)`-vanishing
sequences and `(r, d)`-ramification sequences. -/
def vanishingSeqEquivRamificationSeq (r d : ℕ) : VanishingSeq r d ≃ RamificationSeq r d where
  toFun a := ⟨ramificationOfVanishing a.1, a.2.isRamificationSeq_ramificationOfVanishing⟩
  invFun α := ⟨vanishingOfRamification α.1, α.2.isVanishingSeq_vanishingOfRamification⟩
  left_inv a := Subtype.ext a.2.vanishingOfRamification_ramificationOfVanishing
  right_inv α := Subtype.ext (ramificationOfVanishing_vanishingOfRamification α.1)

/-- Forward coercion of `vanishingSeqEquivRamificationSeq`. -/
@[simp, grind =] theorem vanishingSeqEquivRamificationSeq_apply_coe {r d : ℕ}
    (a : VanishingSeq r d) :
    (vanishingSeqEquivRamificationSeq r d a : Fin (r + 1) → ℕ) = ramificationOfVanishing a.1 := rfl

/-- Inverse coercion of `vanishingSeqEquivRamificationSeq`. -/
@[simp, grind =] theorem vanishingSeqEquivRamificationSeq_symm_apply_coe {r d : ℕ}
    (α : RamificationSeq r d) :
    ((vanishingSeqEquivRamificationSeq r d).symm α : Fin (r + 1) → ℕ) =
      vanishingOfRamification α.1 := rfl

/-- Canonical bijection between `(r, d)`-vanishing sequences and `(r + 1)`-subsets of
`Finset.range (d + 1)` via `Finset.orderEmbOfFin`. -/
def vanishingSeqEquivPowersetCard (r d : ℕ) :
    VanishingSeq r d ≃ Finset.powersetCard (r + 1) (Finset.range (d + 1)) where
  toFun a := ⟨Finset.univ.image a.1, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (a.2.2 i)), by
    rw [Finset.card_image_of_injective _ a.2.1.injective, Finset.card_univ, Fintype.card_fin]⟩⟩
  invFun s := ⟨fun i ↦ s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2 i,
    have hs := Finset.mem_powersetCard.mp s.2
    ⟨(s.1.orderEmbOfFin hs.2).strictMono, fun i ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (hs.1 (s.1.orderEmbOfFin_mem hs.2 i)))⟩⟩
  left_inv a := by
    ext i; have hcard : (Finset.univ.image a.1).card = r + 1 := by
      rw [Finset.card_image_of_injective _ a.2.1.injective, Finset.card_univ, Fintype.card_fin]
    exact congrFun (Finset.orderEmbOfFin_unique hcard
      (fun j ↦ Finset.mem_image_of_mem a.1 (Finset.mem_univ j)) a.2.1).symm i
  right_inv s := by ext x; dsimp only; rw [Finset.image_orderEmbOfFin_univ]

/-- Forward coercion of `vanishingSeqEquivPowersetCard`. -/
@[simp, grind =] theorem vanishingSeqEquivPowersetCard_apply_coe {r d : ℕ}
    (a : VanishingSeq r d) :
    (vanishingSeqEquivPowersetCard r d a : Finset ℕ) = Finset.univ.image a.1 := rfl

/-- Pointwise evaluation of the inverse of `vanishingSeqEquivPowersetCard`. -/
@[simp, grind =] theorem vanishingSeqEquivPowersetCard_symm_apply {r d : ℕ}
    (s : Finset.powersetCard (r + 1) (Finset.range (d + 1))) (i : Fin (r + 1)) :
    ((vanishingSeqEquivPowersetCard r d).symm s : Fin (r + 1) → ℕ) i =
      s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2 i := rfl

/-- Finite-type instance on `VanishingSeq r d` transported from `Finset.powersetCard`. -/
instance instFintypeVanishingSeq (r d : ℕ) : Fintype (VanishingSeq r d) :=
  Fintype.ofEquiv _ (vanishingSeqEquivPowersetCard r d).symm

/-- Finite-type instance on `RamificationSeq r d` transported from `VanishingSeq r d`. -/
instance instFintypeRamificationSeq (r d : ℕ) : Fintype (RamificationSeq r d) :=
  Fintype.ofEquiv (VanishingSeq r d) (vanishingSeqEquivRamificationSeq r d)

/-- There are $\binom{d + 1}{r + 1}$ `(r, d)`-vanishing sequences ($0$ when $d < r$). -/
theorem card_vanishingSeq (r d : ℕ) :
    Fintype.card (VanishingSeq r d) = (d + 1).choose (r + 1) := by
  rw [Fintype.card_congr (vanishingSeqEquivPowersetCard r d), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_range]

/-- There are $\binom{d + 1}{r + 1}$ `(r, d)`-ramification sequences. -/
theorem card_ramificationSeq (r d : ℕ) :
    Fintype.card (RamificationSeq r d) = (d + 1).choose (r + 1) := by
  rw [← Fintype.card_congr (vanishingSeqEquivRamificationSeq r d), card_vanishingSeq]

end AlgebraicGeometry

end VanishingAndRamification

/-! ### Riemann–Roch filtration jumps and section vanishing orders at a rational place -/

section FiltrationJumps

open AlgebraicGeometry

namespace TauCeti

open TauCeti.AlgebraicGeometry

section GeneralFunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Divisor

/-- The finite set $\mathrm{Ord}_{D, P, d}(V) \subseteq \{0, 1, \dots, d\}$ of **section vanishing
orders** up to $d$ of $V \subseteq F$ at a place $P$ relative to $D$, consisting of $n \le d$ with
$V \cap L(D - (n + 1)P) \subsetneq V \cap L(D - n P)$. -/
noncomputable def vanishingOrderFinset (D : Divisor k F) (P : Place k F) (d : ℕ)
    (V : Submodule k F) : Finset ℕ :=
  @Finset.filter ℕ
    (fun n ↦ V ⊓ riemannRochSpace (D - ((n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) <
      V ⊓ riemannRochSpace (D - (n : ℤ) • WeilDivisor.ofPoint P))
    (Classical.decPred _) (Finset.range (d + 1))

/-- Definitional unfolding of `vanishingOrderFinset`. -/
theorem vanishingOrderFinset_def (D : Divisor k F) (P : Place k F) (d : ℕ) (V : Submodule k F) :
    vanishingOrderFinset D P d V =
      @Finset.filter ℕ
        (fun n ↦ V ⊓ riemannRochSpace (D - ((n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) <
          V ⊓ riemannRochSpace (D - (n : ℤ) • WeilDivisor.ofPoint P))
        (Classical.decPred _) (Finset.range (d + 1)) := rfl

/-- Membership criterion for `vanishingOrderFinset`. -/
@[simp, grind =] theorem mem_vanishingOrderFinset_iff {D : Divisor k F} {P : Place k F} {d : ℕ}
    {V : Submodule k F} {n : ℕ} :
    n ∈ vanishingOrderFinset D P d V ↔ n ≤ d ∧
      V ⊓ riemannRochSpace (D - ((n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) <
        V ⊓ riemannRochSpace (D - (n : ℤ) • WeilDivisor.ofPoint P) := by
  simp only [vanishingOrderFinset_def, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

private lemma sub_succ_ofPoint_le (D : Divisor k F) (P : Place k F) (n : ℕ) :
    D - ((n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P ≤ D - (n : ℤ) • WeilDivisor.ofPoint P :=
  sub_le_sub_left (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg P) (by omega)) D

/-- **One-step filtration drop bound**: at a rational place $P$ ($\deg(P) = 1$) of $F / k$,
$\dim_k(V \cap L(D - n P)) \le \dim_k(V \cap L(D - (n + 1)P)) + 1$. -/
theorem finrank_inf_sub_ofPoint_le (hF : IsFunctionField k F) (D : Divisor k F)
    {P : Place k F} (hP : P.degree = 1) (V : Submodule k F) (n : ℕ) :
    Module.finrank k (V ⊓ riemannRochSpace (D - (n : ℤ) • WeilDivisor.ofPoint P) : Submodule k F) ≤
      Module.finrank k
        (V ⊓ riemannRochSpace
          (D - ((n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) : Submodule k F) + 1 := by
  set E : Divisor k F := D - (n : ℤ) • WeilDivisor.ofPoint P
  set E' : Divisor k F := D - ((n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P
  have hE'E : E' ≤ E := sub_succ_ofPoint_le D P n
  let := finiteDimensional_riemannRochSpace hF E
  let := finiteDimensional_riemannRochSpace hF E'
  let : FiniteDimensional k (V ⊓ riemannRochSpace E : Submodule k F) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (V ⊓ riemannRochSpace E) (riemannRochSpace E')
  rw [inf_assoc, inf_of_le_right (riemannRochSpace_mono hE'E)] at hgrass
  have hle := Submodule.finrank_mono (R := k) (sup_le inf_le_right (riemannRochSpace_mono hE'E) :
    (V ⊓ riemannRochSpace E) ⊔ riemannRochSpace E' ≤ riemannRochSpace E)
  have hdim := Divisor.dim_le_dim_add_degree_sub hF hE'E
  rw [Divisor.dim_def, Divisor.dim_def] at hdim
  have hdeg : Divisor.degree E - Divisor.degree E' = 1 := by
    simp only [E, E', Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint, hP,
      Nat.cast_one, mul_one]; omega
  omega

/-- **Telescoping count of filtration jumps**: at a rational place $P$ ($\deg(P) = 1$),
$|\mathrm{Ord}_{D, P, d}(V)| + \dim_k(V \cap L(D - (d + 1)P)) = \dim_k(V \cap L(D))$. -/
theorem card_vanishingOrderFinset_add_finrank (hF : IsFunctionField k F) (D : Divisor k F)
    {P : Place k F} (hP : P.degree = 1) (V : Submodule k F) (d : ℕ) :
    (vanishingOrderFinset D P d V).card +
        Module.finrank k
          (V ⊓ riemannRochSpace (D - ((d + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) : Submodule k F) =
      Module.finrank k (V ⊓ riemannRochSpace D : Submodule k F) := by
  classical
  let jump (n : ℕ) : Prop :=
    V ⊓ riemannRochSpace (D - ((n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) <
      V ⊓ riemannRochSpace (D - (n : ℤ) • WeilDivisor.ofPoint P)
  have hdef : vanishingOrderFinset D P d V = (Finset.range (d + 1)).filter jump := by
    rw [vanishingOrderFinset_def]
  rw [hdef]
  suffices haux : ∀ m : ℕ, ((Finset.range m).filter jump).card +
      Module.finrank k
        (V ⊓ riemannRochSpace (D - (m : ℤ) • WeilDivisor.ofPoint P) : Submodule k F) =
      Module.finrank k (V ⊓ riemannRochSpace D : Submodule k F) from haux (d + 1)
  intro m; induction m with
  | zero =>
    rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty, zero_add, Nat.cast_zero,
      zero_smul, sub_zero]
  | succ m ih =>
    let := finiteDimensional_riemannRochSpace hF (D - (m : ℤ) • WeilDivisor.ofPoint P)
    let : FiniteDimensional k
        (V ⊓ riemannRochSpace (D - (m : ℤ) • WeilDivisor.ofPoint P) : Submodule k F) :=
      Submodule.finiteDimensional_of_le inf_le_right
    have hle : V ⊓ riemannRochSpace (D - ((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) ≤
        V ⊓ riemannRochSpace (D - (m : ℤ) • WeilDivisor.ofPoint P) :=
      inf_le_inf_left V (riemannRochSpace_mono (sub_succ_ofPoint_le D P m))
    have hstep := finrank_inf_sub_ofPoint_le hF D hP V m
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hlt
    · have hnot : m ∉ (Finset.range m).filter jump :=
        fun hm ↦ (Finset.mem_range.mp (Finset.mem_of_mem_filter m hm)).ne rfl
      have hfrlt := Submodule.finrank_lt_finrank_of_lt hlt
      rw [Finset.card_insert_of_notMem hnot]; omega
    · rw [eq_of_le_of_not_lt hle hlt, ih]

/-- Beyond degree $d = \deg(D)$, $V \cap L(D - (d + 1)P) = \{0\}$ at a rational place $P$
(for arbitrary $D$, without requiring $D \ge 0$). -/
theorem inf_riemannRochSpace_sub_succ_ofPoint_eq_bot (hF : IsFunctionField k F)
    {D : Divisor k F} {d : ℕ} (hdeg : Divisor.degree D = d) {P : Place k F} (hP : P.degree = 1)
    (V : Submodule k F) :
    V ⊓ riemannRochSpace (D - ((d + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) = ⊥ := by
  have hneg : Divisor.degree (D - ((d + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) < 0 := by
    simp only [Divisor.degree_sub, hdeg, Divisor.degree_zsmul, Divisor.degree_ofPoint, hP,
      Nat.cast_one, mul_one]; omega
  rw [riemannRochSpace_eq_bot_of_degree_neg hF hneg, inf_bot_eq]

/-- **Riemann–Roch filtration jump cardinality**: for arbitrary $D$ with $\deg(D) = d$,
$\deg(P) = 1$, and $V \subseteq L(D)$ with $\dim_k V = r + 1$,
$|\mathrm{Ord}_{D, P, d}(V)| = r + 1$. -/
theorem card_vanishingOrderFinset (hF : IsFunctionField k F)
    {D : Divisor k F} {d : ℕ} (hdeg : Divisor.degree D = d) {P : Place k F} (hP : P.degree = 1)
    {V : Submodule k F} (hV : V ≤ riemannRochSpace D) {r : ℕ} (hr : Module.finrank k V = r + 1) :
    (vanishingOrderFinset D P d V).card = r + 1 := by
  have htel := card_vanishingOrderFinset_add_finrank hF D hP V d
  rw [inf_riemannRochSpace_sub_succ_ofPoint_eq_bot hF hdeg hP V, finrank_bot, add_zero,
    inf_of_le_left hV, hr] at htel; exact htel

/-- Any $(r + 1)$-dimensional $k$-subspace $V \subseteq L(D)$ with $\deg(D) = d$ and a rational
place $P$ forces $r \le d$. -/
theorem le_of_subspace_riemannRochSpace (hF : IsFunctionField k F)
    {D : Divisor k F} {d : ℕ} (hdeg : Divisor.degree D = d) {P : Place k F} (hP : P.degree = 1)
    {V : Submodule k F} (hV : V ≤ riemannRochSpace D) {r : ℕ} (hr : Module.finrank k V = r + 1) :
    r ≤ d := by
  have hcard := Finset.card_le_card (s := vanishingOrderFinset D P d V) (t := Finset.range (d + 1))
    fun _ hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_vanishingOrderFinset_iff.mp hn).1)
  rw [card_vanishingOrderFinset hF hdeg hP hV hr, Finset.card_range] at hcard; omega

/-- The canonical `(r, d)`-**vanishing sequence** $a(V, P) : \mathrm{Fin}(r + 1) \to \mathbb{N}$
enumerating $\mathrm{Ord}_{D, P, d}(V)$ in increasing order (for any $D$ with $\deg(D) = d$). -/
noncomputable def vanishingSeqOfSubspace (hF : IsFunctionField k F)
    {D : Divisor k F} {d : ℕ} (hdeg : Divisor.degree D = d) {P : Place k F} (hP : P.degree = 1)
    {V : Submodule k F} (hV : V ≤ riemannRochSpace D) {r : ℕ} (hr : Module.finrank k V = r + 1) :
    Fin (r + 1) → ℕ :=
  (vanishingOrderFinset D P d V).orderEmbOfFin (card_vanishingOrderFinset hF hdeg hP hV hr)

/-- Definitional unfolding of `vanishingSeqOfSubspace`. -/
theorem vanishingSeqOfSubspace_def (hF : IsFunctionField k F)
    {D : Divisor k F} {d : ℕ} (hdeg : Divisor.degree D = d) {P : Place k F} (hP : P.degree = 1)
    {V : Submodule k F} (hV : V ≤ riemannRochSpace D) {r : ℕ} (hr : Module.finrank k V = r + 1) :
    vanishingSeqOfSubspace hF hdeg hP hV hr =
      ⇑((vanishingOrderFinset D P d V).orderEmbOfFin
        (card_vanishingOrderFinset hF hdeg hP hV hr)) := rfl

/-- Every entry of `vanishingSeqOfSubspace` belongs to `vanishingOrderFinset`. -/
theorem vanishingSeqOfSubspace_mem (hF : IsFunctionField k F)
    {D : Divisor k F} {d : ℕ} (hdeg : Divisor.degree D = d) {P : Place k F} (hP : P.degree = 1)
    {V : Submodule k F} (hV : V ≤ riemannRochSpace D) {r : ℕ} (hr : Module.finrank k V = r + 1)
    (i : Fin (r + 1)) :
    vanishingSeqOfSubspace hF hdeg hP hV hr i ∈ vanishingOrderFinset D P d V :=
  Finset.orderEmbOfFin_mem _ _ i

/-- The image of `vanishingSeqOfSubspace` is `vanishingOrderFinset`. -/
@[simp, grind =] theorem image_vanishingSeqOfSubspace (hF : IsFunctionField k F)
    {D : Divisor k F} {d : ℕ} (hdeg : Divisor.degree D = d) {P : Place k F} (hP : P.degree = 1)
    {V : Submodule k F} (hV : V ≤ riemannRochSpace D) {r : ℕ} (hr : Module.finrank k V = r + 1) :
    Finset.univ.image (vanishingSeqOfSubspace hF hdeg hP hV hr) =
      vanishingOrderFinset D P d V := Finset.image_orderEmbOfFin_univ _ _

/-- **Riemann–Roch filtration jump theorem**: enumerating $\mathrm{Ord}_{D, P, d}(V)$ in
increasing order produces an `(r, d)`-vanishing sequence $0 \le a_0 < \dots < a_r \le d$. -/
theorem isVanishingSeq_vanishingSeqOfSubspace (hF : IsFunctionField k F)
    {D : Divisor k F} {d : ℕ} (hdeg : Divisor.degree D = d) {P : Place k F} (hP : P.degree = 1)
    {V : Submodule k F} (hV : V ≤ riemannRochSpace D) {r : ℕ} (hr : Module.finrank k V = r + 1) :
    IsVanishingSeq r d (vanishingSeqOfSubspace hF hdeg hP hV hr) :=
  ⟨((vanishingOrderFinset D P d V).orderEmbOfFin _).strictMono, fun i ↦
    (mem_vanishingOrderFinset_iff.mp (vanishingSeqOfSubspace_mem hF hdeg hP hV hr i)).1⟩

end Divisor

end GeneralFunctionField

/-- **Complete linear series witness on $k(x)$**: for $V = L(d \cdot P_\infty)$ of degree $d$ and
projective rank $r = d$ on `RatFunc k`, `vanishingSeqOfSubspace` equals $i \mapsto i$. -/
theorem vanishingSeqOfSubspace_ratFunc_infty (k : Type*) [Field k] (d : ℕ) :
    Divisor.vanishingSeqOfSubspace (IsFunctionField.ratFunc k)
      (D := (d : ℤ) • WeilDivisor.ofPoint (Place.infty k)) (d := d)
      (by simp) (Place.degree_infty k) le_rfl (r := d)
      (by rw [← Divisor.dim_def, Divisor.dim_natCast_zsmul_ofPoint_infty]) =
      fun i : Fin (d + 1) ↦ i.val := by
  have hcard := Divisor.card_vanishingOrderFinset (IsFunctionField.ratFunc k)
    (D := (d : ℤ) • WeilDivisor.ofPoint (Place.infty k)) (d := d) (by simp)
    (Place.degree_infty k) le_rfl (r := d)
    (by rw [← Divisor.dim_def, Divisor.dim_natCast_zsmul_ofPoint_infty])
  have hset := Finset.eq_of_subset_of_card_le (s := Divisor.vanishingOrderFinset _ _ d _)
    (t := Finset.range (d + 1)) (fun _ hn ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Divisor.mem_vanishingOrderFinset_iff.mp hn).1))
    (by rw [Finset.card_range, hcard])
  exact (Finset.orderEmbOfFin_unique hcard
    (fun i ↦ by rw [hset, Finset.mem_range]; exact i.2) (fun _ _ h ↦ h)).symm

end TauCeti

end FiltrationJumps

/-! ### Eisenbud–Harris node compatibility, node weight lower bound, and adjusted $\rho$ -/

section NodeCompatibilityAndAdjustedBN

namespace AlgebraicGeometry

/-- Two tuples $a, b : \mathrm{Fin}(r + 1) \to \mathbb{N}$ satisfy the **Eisenbud–Harris gluing
condition** (crude node compatibility) in degree $d$ if $a_i + b_{r - i} \ge d$ for all $i$. -/
def IsCompatibleNodePair (r d : ℕ) (a b : Fin (r + 1) → ℕ) : Prop :=
  ∀ i : Fin (r + 1), d ≤ a i + b i.rev

/-- Definitional unfolding of `IsCompatibleNodePair`. -/
theorem isCompatibleNodePair_def (r d : ℕ) (a b : Fin (r + 1) → ℕ) :
    IsCompatibleNodePair r d a b = ∀ i : Fin (r + 1), d ≤ a i + b i.rev := rfl

/-- Characterization of `IsCompatibleNodePair` via pointwise gluing inequalities. -/
@[grind =] theorem isCompatibleNodePair_iff {r d : ℕ} {a b : Fin (r + 1) → ℕ} :
    IsCompatibleNodePair r d a b ↔ ∀ i : Fin (r + 1), d ≤ a i + b i.rev := Iff.rfl

/-- Two tuples $a, b : \mathrm{Fin}(r + 1) \to \mathbb{N}$ form a **refined node pair** in degree
$d$ if $a_i + b_{r - i} = d$ for all $i$. -/
def IsRefinedNodePair (r d : ℕ) (a b : Fin (r + 1) → ℕ) : Prop :=
  ∀ i : Fin (r + 1), a i + b i.rev = d

/-- Definitional unfolding of `IsRefinedNodePair`. -/
theorem isRefinedNodePair_def (r d : ℕ) (a b : Fin (r + 1) → ℕ) :
    IsRefinedNodePair r d a b = ∀ i : Fin (r + 1), a i + b i.rev = d := rfl

/-- Characterization of `IsRefinedNodePair` via pointwise gluing equalities. -/
@[grind =] theorem isRefinedNodePair_iff {r d : ℕ} {a b : Fin (r + 1) → ℕ} :
    IsRefinedNodePair r d a b ↔ ∀ i : Fin (r + 1), a i + b i.rev = d := Iff.rfl

/-- Every refined node pair satisfies the Eisenbud–Harris gluing condition. -/
theorem IsRefinedNodePair.isCompatibleNodePair {r d : ℕ} {a b : Fin (r + 1) → ℕ}
    (h : IsRefinedNodePair r d a b) : IsCompatibleNodePair r d a b := fun i ↦ (h i).ge

/-- Symmetry of `IsCompatibleNodePair` under swapping the two branches of a node. -/
theorem IsCompatibleNodePair.symm {r d : ℕ} {a b : Fin (r + 1) → ℕ}
    (h : IsCompatibleNodePair r d a b) : IsCompatibleNodePair r d b a :=
  fun i ↦ by simpa only [Fin.rev_rev, add_comm] using h i.rev

/-- Symmetry of `IsRefinedNodePair` under swapping the two branches of a node. -/
theorem IsRefinedNodePair.symm {r d : ℕ} {a b : Fin (r + 1) → ℕ}
    (h : IsRefinedNodePair r d a b) : IsRefinedNodePair r d b a :=
  fun i ↦ by simpa only [Fin.rev_rev, add_comm] using h i.rev

/-- For any `(r, d)`-vanishing sequence $a$, $b_i := d - a_{r - i}$ is an `(r, d)`-vanishing
sequence. -/
theorem IsVanishingSeq.isVanishingSeq_dual {r d : ℕ} {a : Fin (r + 1) → ℕ}
    (ha : IsVanishingSeq r d a) : IsVanishingSeq r d (fun i ↦ d - a i.rev) := by
  refine ⟨fun i j hij ↦ ?_, fun _ ↦ Nat.sub_le _ _⟩
  have hlt := ha.1 (Fin.rev_lt_rev.mpr hij); have hbound := ha.2 i.rev; dsimp only; omega

/-- Any `(r, d)`-vanishing sequence $a$ pairs with $b_i = d - a_{r - i}$ as a refined node pair. -/
theorem IsVanishingSeq.isRefinedNodePair_dual {r d : ℕ} {a : Fin (r + 1) → ℕ}
    (ha : IsVanishingSeq r d a) : IsRefinedNodePair r d a (fun i ↦ d - a i.rev) := by
  intro i; dsimp only; rw [Fin.rev_rev]; have hi := ha.2 i; omega

/-- Non-vacuity witness separating crude compatibility from refinedness: for $r \le d$,
$b_i = d - r + i$ pairs compatibly with itself, and is unrefined when $r < d$. -/
theorem isCompatibleNodePair_shift {r d : ℕ} (hrd : r ≤ d) :
    IsCompatibleNodePair r d (fun i ↦ d - r + i.val) (fun i ↦ d - r + i.val) := by
  intro i; dsimp only; rw [Fin.val_rev]; have hi := Nat.lt_succ_iff.mp i.2; omega

/-- For $r < d$, the self-paired shifted sequence $b_i = d - r + i$ is strictly crude (not
refined). -/
theorem not_isRefinedNodePair_shift_of_lt {r d : ℕ} (hrd : r < d) :
    ¬ IsRefinedNodePair r d (fun i ↦ d - r + i.val) (fun i ↦ d - r + i.val) := by
  intro h; have h0 := h 0; simp only [Fin.val_zero, Fin.val_rev] at h0; omega

/-- Negative witness: the constant zero sequences fail `IsCompatibleNodePair` whenever $0 < d$. -/
theorem not_isCompatibleNodePair_zero_of_pos {r d : ℕ} (hd : 0 < d) :
    ¬ IsCompatibleNodePair r d (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro h; have h0 := h 0; dsimp only at h0; omega

/-- **Node weight excess identity**: for any two `(r, d)`-vanishing sequences $a, b$,
$w(a) + w(b) = (r + 1)(d - r) + \sum_{i = 0}^{r} (a_i + b_{r - i} - d)$ in $\mathbb{Z}$. -/
theorem ramificationWeight_add_eq {r d : ℕ} {a b : Fin (r + 1) → ℕ}
    (ha : IsVanishingSeq r d a) (hb : IsVanishingSeq r d b) :
    (ramificationWeight a : ℤ) + ramificationWeight b =
      ((r : ℤ) + 1) * ((d : ℤ) - r) + ∑ i : Fin (r + 1), ((a i : ℤ) + b i.rev - d) := by
  have haZ : (ramificationWeight a : ℤ) = ∑ i : Fin (r + 1), ((a i : ℤ) - i.val) := by
    rw [ramificationWeight_def, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ramificationOfVanishing_apply, Nat.cast_sub (ha.val_le i)]
  have hbZ : (ramificationWeight b : ℤ) = ∑ i : Fin (r + 1), ((b i.rev : ℤ) - i.rev.val) := by
    rw [ramificationWeight_def, Nat.cast_sum,
      ← Equiv.sum_comp Fin.revPerm (fun j : Fin (r + 1) ↦ (ramificationOfVanishing b j : ℤ))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Fin.revPerm_apply, ramificationOfVanishing_apply, Nat.cast_sub (hb.val_le i.rev)]
  have hpair : ∀ i : Fin (r + 1), ((a i : ℤ) - i.val) + ((b i.rev : ℤ) - i.rev.val) =
      ((d : ℤ) - r) + ((a i : ℤ) + b i.rev - d) := fun i ↦ by
    have hi : i.val ≤ r := Nat.lt_succ_iff.mp i.2
    rw [show i.rev.val = r - i.val by rw [Fin.val_rev]; omega, Nat.cast_sub hi]; ring
  rw [haZ, hbZ, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hpair i,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]

/-- **Node weight lower bound** (in $\mathbb{N}$, where $r \le d$ holds automatically from
`IsVanishingSeq`): $(r + 1)(d - r) \le w(a) + w(b)$. -/
theorem le_ramificationWeight_add {r d : ℕ} {a b : Fin (r + 1) → ℕ}
    (ha : IsVanishingSeq r d a) (hb : IsVanishingSeq r d b)
    (hab : IsCompatibleNodePair r d a b) :
    (r + 1) * (d - r) ≤ ramificationWeight a + ramificationWeight b := by
  have hnonneg : (0 : ℤ) ≤ ∑ i : Fin (r + 1), ((a i : ℤ) + b i.rev - d) :=
    Finset.sum_nonneg fun i _ ↦ by
      have hi : (d : ℤ) ≤ (a i : ℤ) + b i.rev := by exact_mod_cast hab i
      linarith
  have hZ : ((r : ℤ) + 1) * ((d : ℤ) - r) ≤ (ramificationWeight a : ℤ) + ramificationWeight b := by
    rw [ramificationWeight_add_eq ha hb]; linarith
  have hcast : (((r + 1) * (d - r) : ℕ) : ℤ) = ((r : ℤ) + 1) * ((d : ℤ) - r) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub ha.le_degree]
  exact_mod_cast hcast.trans_le hZ

/-- **Refined node characterization** (in $\mathbb{Z}$): for compatible `(r, d)`-vanishing
sequences $a, b$, $w(a) + w(b) = (r + 1)(d - r)$ if and only if $(a, b)$ is refined. -/
theorem ramificationWeight_add_eq_int_iff_isRefinedNodePair {r d : ℕ} {a b : Fin (r + 1) → ℕ}
    (ha : IsVanishingSeq r d a) (hb : IsVanishingSeq r d b)
    (hab : IsCompatibleNodePair r d a b) :
    (ramificationWeight a : ℤ) + ramificationWeight b = ((r : ℤ) + 1) * ((d : ℤ) - r) ↔
      IsRefinedNodePair r d a b := by
  rw [ramificationWeight_add_eq ha hb]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (r + 1))),
      (0 : ℤ) ≤ (a i : ℤ) + b i.rev - d := fun i _ ↦ by
    have hi : (d : ℤ) ≤ (a i : ℤ) + b i.rev := by exact_mod_cast hab i
    linarith
  refine ⟨fun heq i ↦ ?_, fun href ↦ ?_⟩
  · have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (by linarith) i (Finset.mem_univ i)
    omega
  · have hsum0 : ∑ i : Fin (r + 1), ((a i : ℤ) + b i.rev - d) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      have hi : (a i : ℤ) + b i.rev = d := by exact_mod_cast href i
      linarith
    linarith

/-- **Refined node characterization** (in $\mathbb{N}$): for compatible `(r, d)`-vanishing
sequences $a, b$, $w(a) + w(b) = (r + 1)(d - r)$ if and only if $(a, b)$ is refined. -/
theorem ramificationWeight_add_eq_iff_isRefinedNodePair {r d : ℕ} {a b : Fin (r + 1) → ℕ}
    (ha : IsVanishingSeq r d a) (hb : IsVanishingSeq r d b)
    (hab : IsCompatibleNodePair r d a b) :
    ramificationWeight a + ramificationWeight b = (r + 1) * (d - r) ↔
      IsRefinedNodePair r d a b := by
  rw [← ramificationWeight_add_eq_int_iff_isRefinedNodePair ha hb hab]
  have hcast : (((r + 1) * (d - r) : ℕ) : ℤ) = ((r : ℤ) + 1) * ((d : ℤ) - r) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub ha.le_degree]
  rw [← hcast, ← Nat.cast_add, Nat.cast_inj]

/-- The **adjusted Brill–Noether number**
$\rho(g, r, d; (\alpha^{(s)})_{s \in S}) := \rho(g, r, d) - \sum_{s \in S} \sum_{i = 0}^{r}
\alpha^{(s)}_i \in \mathbb{Z}$ for a component of genus $g \in \mathbb{Z}$ carrying marked
ramification sequences $\alpha : S \to \mathrm{Fin}(r + 1) \to \mathbb{N}$. -/
def adjustedBrillNoetherNumber {S : Type*} [Fintype S] (g : ℤ) (r : ℕ) (d : ℤ)
    (α : S → Fin (r + 1) → ℕ) : ℤ :=
  brillNoetherNumber g r d - ∑ s : S, ∑ i : Fin (r + 1), (α s i : ℤ)

/-- Definitional unfolding of `adjustedBrillNoetherNumber`. -/
theorem adjustedBrillNoetherNumber_def {S : Type*} [Fintype S] (g : ℤ) (r : ℕ) (d : ℤ)
    (α : S → Fin (r + 1) → ℕ) :
    adjustedBrillNoetherNumber g r d α =
      brillNoetherNumber g r d - ∑ s : S, ∑ i : Fin (r + 1), (α s i : ℤ) := rfl

/-- With no marked points, the adjusted Brill–Noether number equals `brillNoetherNumber`. -/
@[simp, grind =] theorem adjustedBrillNoetherNumber_empty {S : Type*} [Fintype S] [IsEmpty S]
    (g : ℤ) (r : ℕ) (d : ℤ) (α : S → Fin (r + 1) → ℕ) :
    adjustedBrillNoetherNumber g r d α = brillNoetherNumber g r d := by
  simp [adjustedBrillNoetherNumber_def]

/-- Adjoining one marked point with ramification $\alpha_0$ subtracts its total weight. -/
@[simp, grind =] theorem adjustedBrillNoetherNumber_option {S : Type*} [Fintype S] (g : ℤ) (r : ℕ)
    (d : ℤ) (α₀ : Fin (r + 1) → ℕ) (α : S → Fin (r + 1) → ℕ) :
    adjustedBrillNoetherNumber g r d (Option.elim' α₀ α) =
      adjustedBrillNoetherNumber g r d α - ∑ i : Fin (r + 1), (α₀ i : ℤ) := by
  rw [adjustedBrillNoetherNumber_def, adjustedBrillNoetherNumber_def, Fintype.sum_option]
  simp only [Option.elim'_none, Option.elim'_some]; ring

/-- Splitting the marked points along a disjoint union `S ⊕ T` splits the ramification sum. -/
@[simp, grind =] theorem adjustedBrillNoetherNumber_sum {S T : Type*} [Fintype S] [Fintype T]
    (g : ℤ) (r : ℕ) (d : ℤ) (α : S → Fin (r + 1) → ℕ) (β : T → Fin (r + 1) → ℕ) :
    adjustedBrillNoetherNumber g r d (Sum.elim α β) =
      brillNoetherNumber g r d - (∑ s : S, ∑ i : Fin (r + 1), (α s i : ℤ)) -
        (∑ t : T, ∑ i : Fin (r + 1), (β t i : ℤ)) := by
  rw [adjustedBrillNoetherNumber_def, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]; ring

/-- **Algebraic clutching identity for the Brill–Noether number**:
$\rho(g_1, r, d) + \rho(g_2, r, d) - (r + 1)(d - r) = \rho(g_1 + g_2, r, d)$. -/
theorem brillNoetherNumber_add_genus (g₁ g₂ r d : ℤ) :
    brillNoetherNumber g₁ r d + brillNoetherNumber g₂ r d - (r + 1) * (d - r) =
      brillNoetherNumber (g₁ + g₂) r d := by
  rw [brillNoetherNumber_def, brillNoetherNumber_def, brillNoetherNumber_def]; ring

private lemma adjustedBrillNoetherNumber_clutch_sub {S T : Type*} [Fintype S] [Fintype T]
    (g₁ g₂ : ℤ) {r d : ℕ} (α : S → Fin (r + 1) → ℕ) (β : T → Fin (r + 1) → ℕ)
    {a b : Fin (r + 1) → ℕ} (ha : IsVanishingSeq r d a) (hb : IsVanishingSeq r d b) :
    adjustedBrillNoetherNumber (g₁ + g₂) r d (Sum.elim α β) -
        (adjustedBrillNoetherNumber g₁ r d (Option.elim' (ramificationOfVanishing a) α) +
          adjustedBrillNoetherNumber g₂ r d (Option.elim' (ramificationOfVanishing b) β)) =
      ∑ i : Fin (r + 1), ((a i : ℤ) + b i.rev - d) := by
  rw [adjustedBrillNoetherNumber_sum, adjustedBrillNoetherNumber_option,
    adjustedBrillNoetherNumber_option, adjustedBrillNoetherNumber_def,
    adjustedBrillNoetherNumber_def, ← Nat.cast_sum, ← ramificationWeight_def a,
    ← Nat.cast_sum, ← ramificationWeight_def b]
  have hbn := brillNoetherNumber_add_genus g₁ g₂ r d
  have hw := ramificationWeight_add_eq ha hb; linarith

/-- **Two-component clutching subadditivity**: if two pointed components of genera $g_1, g_2$ are
clutched along a node whose branch `(r, d)`-vanishing sequences $(a, b)$ satisfy
`IsCompatibleNodePair r d a b`, then $\rho(g_1, r, d; \alpha, \alpha(a)) +
\rho(g_2, r, d; \beta, \alpha(b)) \le \rho(g_1 + g_2, r, d; \alpha, \beta)$. -/
theorem adjustedBrillNoetherNumber_clutch_le {S T : Type*} [Fintype S] [Fintype T]
    (g₁ g₂ : ℤ) {r d : ℕ} (α : S → Fin (r + 1) → ℕ) (β : T → Fin (r + 1) → ℕ)
    {a b : Fin (r + 1) → ℕ} (ha : IsVanishingSeq r d a) (hb : IsVanishingSeq r d b)
    (hab : IsCompatibleNodePair r d a b) :
    adjustedBrillNoetherNumber g₁ r d (Option.elim' (ramificationOfVanishing a) α) +
        adjustedBrillNoetherNumber g₂ r d (Option.elim' (ramificationOfVanishing b) β) ≤
      adjustedBrillNoetherNumber (g₁ + g₂) r d (Sum.elim α β) := by
  have hsub := adjustedBrillNoetherNumber_clutch_sub g₁ g₂ α β ha hb
  have hnonneg : (0 : ℤ) ≤ ∑ i : Fin (r + 1), ((a i : ℤ) + b i.rev - d) :=
    Finset.sum_nonneg fun i _ ↦ by
      have hi : (d : ℤ) ≤ (a i : ℤ) + b i.rev := by exact_mod_cast hab i
      linarith
  linarith

/-- **Equality criterion for two-component clutching**: for compatible branch `(r, d)`-vanishing
sequences $(a, b)$, equality holds in `adjustedBrillNoetherNumber_clutch_le` iff $(a, b)$ is
refined. -/
theorem adjustedBrillNoetherNumber_clutch_eq_iff_isRefinedNodePair
    {S T : Type*} [Fintype S] [Fintype T] (g₁ g₂ : ℤ) {r d : ℕ}
    (α : S → Fin (r + 1) → ℕ) (β : T → Fin (r + 1) → ℕ)
    {a b : Fin (r + 1) → ℕ} (ha : IsVanishingSeq r d a) (hb : IsVanishingSeq r d b)
    (hab : IsCompatibleNodePair r d a b) :
    adjustedBrillNoetherNumber g₁ r d (Option.elim' (ramificationOfVanishing a) α) +
        adjustedBrillNoetherNumber g₂ r d (Option.elim' (ramificationOfVanishing b) β) =
      adjustedBrillNoetherNumber (g₁ + g₂) r d (Sum.elim α β) ↔
      IsRefinedNodePair r d a b := by
  have hsub := adjustedBrillNoetherNumber_clutch_sub g₁ g₂ α β ha hb
  have hw := ramificationWeight_add_eq ha hb
  rw [← ramificationWeight_add_eq_int_iff_isRefinedNodePair ha hb hab]
  constructor <;> intro h <;> linarith

end AlgebraicGeometry

end NodeCompatibilityAndAdjustedBN

/-! ### Compact-type dual graphs and global additivity of adjusted Brill–Noether numbers -/

section CompactTypeDualGraph

open AlgebraicGeometry Finset

namespace TauCeti.DualGraph

open PaperLib.DualGraph (singleVertex firstBetti_singleVertex)

universe u u₁ u₂ v w

/-- A dual graph $G$ is of **compact type** if its first Betti number vanishes ($b_1(G) = 0$), so
that $G$ is a tree with no cycles or self-nodes and $p_a(G) = \sum_{v \in V} g(v)$. -/
def IsCompactType {ι : Type v} (G : DualGraph.{u, v} ι) : Prop := G.firstBetti = 0

/-- Definitional unfolding of `IsCompactType`. -/
theorem isCompactType_def {ι : Type v} (G : DualGraph.{u, v} ι) :
    G.IsCompactType = (G.firstBetti = 0) := rfl

/-- Characterization of `IsCompactType` as vanishing first Betti number. -/
@[simp, grind =] theorem isCompactType_iff {ι : Type v} {G : DualGraph.{u, v} ι} :
    G.IsCompactType ↔ G.firstBetti = 0 := Iff.rfl

/-- Tree edge–vertex characterization: $G$ is of compact type if and only if $|E| + 1 = |V|$. -/
theorem isCompactType_iff_card_edge_add_one_eq_card_vertex {ι : Type v} (G : DualGraph.{u, v} ι) :
    G.IsCompactType ↔ Fintype.card G.Edge + 1 = Fintype.card G.Vertex := by
  have h := G.firstBetti_add_card_vertex; rw [isCompactType_iff]; omega

/-- On a compact-type dual graph $G$, $p_a(G) = \sum_{v \in V} g(v)$. -/
theorem IsCompactType.arithmeticGenus_eq_sum_genus {ι : Type v} {G : DualGraph.{u, v} ι}
    (hG : G.IsCompactType) : G.arithmeticGenus = ∑ v : G.Vertex, G.genus v := by
  rw [arithmeticGenus_def, isCompactType_iff.mp hG, add_zero]

/-- Reindexing the markings preserves `IsCompactType`. -/
theorem isCompactType_reindex_iff {ι : Type v} {κ : Type w} (G : DualGraph.{u, v} ι)
    (e : κ → ι) : (G.reindex e).IsCompactType ↔ G.IsCompactType := by
  rw [isCompactType_iff, isCompactType_iff, firstBetti_def, firstBetti_def]

/-- External clutching of two pointed dual graphs is of compact type iff both factors are. -/
@[grind =] theorem isCompactType_clutch_iff {ι : Type v} {κ : Type w}
    (G₁ : DualGraph.{u₁} (Option ι)) (G₂ : DualGraph.{u₂} (Option κ)) :
    (G₁.clutch G₂).IsCompactType ↔ G₁.IsCompactType ∧ G₂.IsCompactType := by
  rw [isCompactType_iff, isCompactType_iff, isCompactType_iff, firstBetti_clutch]; omega

/-- Self-clutching creates a cycle and never produces a compact-type dual graph. -/
theorem not_isCompactType_selfClutch {ι : Type v} (G : DualGraph.{u, v} (ι ⊕ Fin 2)) :
    ¬ G.selfClutch.IsCompactType := by rw [isCompactType_iff, firstBetti_selfClutch]; omega

/-- A cycle of rational curves `cycle r` (`r ≥ 1`) has $b_1 = 1$ and fails `IsCompactType`; in
particular `cycle 3` has `3` vertices (`Nontrivial (ZMod 3)`). -/
theorem not_isCompactType_cycle (r : ℕ) [NeZero r] : ¬ (cycle r).IsCompactType := by
  rw [isCompactType_iff]; have h := (cycle r).arithmeticGenus_def
  rw [arithmeticGenus_cycle] at h; simp only [sum_const_zero, zero_add] at h; omega

/-- Every single-vertex smooth dual graph has first Betti number zero (`IsCompactType`). -/
theorem isCompactType_singleVertex (ι : Type v) (g : ℕ) :
    (singleVertex (ι := ι) g).IsCompactType := by
  rw [isCompactType_iff]
  exact firstBetti_singleVertex g

/-- Positive `[Nontrivial]` witness for `IsCompactType`: clutching two smooth components yields a
compact-type two-component dual graph (`Vertex = Fin 1 ⊕ Fin 1`). -/
theorem isCompactType_clutch_singleVertex (g₁ g₂ : ℕ) :
    ((singleVertex (ι := Option Empty) g₁).clutch
      (singleVertex (ι := Option Empty) g₂)).IsCompactType :=
  (isCompactType_clutch_iff _ _).mpr
    ⟨isCompactType_singleVertex _ _, isCompactType_singleVertex _ _⟩

/-- For a dual graph $G$ and half-edge vanishing sequences $a$, the **vertex-adjusted
Brill–Noether number** at $v \in V(G)$ is
$\rho_v := \rho(g(v), r, d) - \sum_{(e, j) : \mathrm{end}(e, j) = v} w(a^{(e, j)})$. -/
def vertexAdjustedBrillNoether {ι : Type v} (G : DualGraph.{u, v} ι) (r : ℕ) (d : ℤ)
    (a : G.Edge → Fin 2 → Fin (r + 1) → ℕ) (v : G.Vertex) : ℤ :=
  brillNoetherNumber (G.genus v) r d -
    ∑ h : G.Edge × Fin 2 with G.endpoint h.1 h.2 = v, (ramificationWeight (a h.1 h.2) : ℤ)

/-- Definitional unfolding of `vertexAdjustedBrillNoether`. -/
theorem vertexAdjustedBrillNoether_def {ι : Type v} (G : DualGraph.{u, v} ι) (r : ℕ) (d : ℤ)
    (a : G.Edge → Fin 2 → Fin (r + 1) → ℕ) (v : G.Vertex) :
    G.vertexAdjustedBrillNoether r d a v =
      brillNoetherNumber (G.genus v) r d -
        ∑ h : G.Edge × Fin 2 with G.endpoint h.1 h.2 = v,
          (ramificationWeight (a h.1 h.2) : ℤ) := rfl

/-- Identification of `vertexAdjustedBrillNoether` with `adjustedBrillNoetherNumber` over the
subtype of directed half-edges attached to $v$. -/
theorem vertexAdjustedBrillNoether_eq_adjustedBrillNoetherNumber {ι : Type v}
    (G : DualGraph.{u, v} ι) (r : ℕ) (d : ℤ) (a : G.Edge → Fin 2 → Fin (r + 1) → ℕ)
    (v : G.Vertex) :
    G.vertexAdjustedBrillNoether r d a v =
      adjustedBrillNoetherNumber (G.genus v) r d
        (fun h : {h : G.Edge × Fin 2 // G.endpoint h.1 h.2 = v} ↦
          ramificationOfVanishing (a h.1.1 h.1.2)) := by
  rw [vertexAdjustedBrillNoether_def, adjustedBrillNoetherNumber_def]; congr 1
  rw [Finset.sum_congr rfl fun (h : {h : G.Edge × Fin 2 // G.endpoint h.1 h.2 = v}) _ ↦
      show ∑ i : Fin (r + 1), (ramificationOfVanishing (a h.1.1 h.1.2) i : ℤ) =
          (ramificationWeight (a h.1.1 h.1.2) : ℤ) by
        rw [ramificationWeight_def, Nat.cast_sum],
    ← Finset.sum_coe_sort (univ.filter fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2 = v)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun h : G.Edge × Fin 2 ↦ by simp) _ _ fun _ ↦ rfl

private lemma brillNoetherNumber_sub_sum_vertexAdjusted {ι : Type v}
    {G : DualGraph.{u, v} ι} (hG : G.IsCompactType) {r d : ℕ}
    {a : G.Edge → Fin 2 → Fin (r + 1) → ℕ} (ha : ∀ e j, IsVanishingSeq r d (a e j)) :
    brillNoetherNumber G.arithmeticGenus r d -
        ∑ v : G.Vertex, G.vertexAdjustedBrillNoether r d a v =
      ∑ e : G.Edge, ∑ i : Fin (r + 1), ((a e 0 i : ℤ) + a e 1 i.rev - d) := by
  have htreeZ : (Fintype.card G.Vertex : ℤ) = Fintype.card G.Edge + 1 := by
    exact_mod_cast ((isCompactType_iff_card_edge_add_one_eq_card_vertex G).mp hG).symm
  have hpa : (G.arithmeticGenus : ℤ) = ∑ v : G.Vertex, (G.genus v : ℤ) := by
    rw [hG.arithmeticGenus_eq_sum_genus, Nat.cast_sum]
  have hsum_bn : ∑ v : G.Vertex, brillNoetherNumber (G.genus v) r d =
      brillNoetherNumber G.arithmeticGenus r d +
        (Fintype.card G.Edge : ℤ) * (((r : ℤ) + 1) * ((d : ℤ) - r)) := by
    rw [Finset.sum_congr rfl fun v (_ : v ∈ univ) ↦ show brillNoetherNumber (G.genus v) r d =
        (G.genus v : ℤ) - ((r : ℤ) + 1) * (G.genus v : ℤ) + ((r : ℤ) + 1) * ((d : ℤ) - r) by
      rw [brillNoetherNumber_def]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← hpa, htreeZ, brillNoetherNumber_def]
    ring
  have hsum_w : (∑ v : G.Vertex, ∑ h : G.Edge × Fin 2 with G.endpoint h.1 h.2 = v,
        (ramificationWeight (a h.1 h.2) : ℤ)) =
      (Fintype.card G.Edge : ℤ) * (((r : ℤ) + 1) * ((d : ℤ) - r)) +
        ∑ e : G.Edge, ∑ i : Fin (r + 1), ((a e 0 i : ℤ) + a e 1 i.rev - d) := by
    rw [Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (G.Edge × Fin 2)))
      (t := (univ : Finset G.Vertex)) (g := fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2)
      (fun _ _ ↦ mem_univ _) (f := fun h : G.Edge × Fin 2 ↦ (ramificationWeight (a h.1 h.2) : ℤ)),
      Fintype.sum_prod_type, Finset.sum_congr rfl fun e _ ↦
        (Fin.sum_univ_two _).trans (ramificationWeight_add_eq (ha e 0) (ha e 1)),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsplit : ∑ v : G.Vertex, G.vertexAdjustedBrillNoether r d a v =
      (∑ v : G.Vertex, brillNoetherNumber (G.genus v) r d) -
        ∑ v : G.Vertex, ∑ h : G.Edge × Fin 2 with G.endpoint h.1 h.2 = v,
          (ramificationWeight (a h.1 h.2) : ℤ) := by
    simp only [vertexAdjustedBrillNoether_def, Finset.sum_sub_distrib]
  linarith

/-- **Global compact-type Brill–Noether subadditivity**: on any compact-type dual graph $G$, if
every half-edge carries an `(r, d)`-vanishing sequence $a^{(e, j)}$ and every node $e \in E(G)$
satisfies `IsCompatibleNodePair r d (a e 0) (a e 1)`, then
$\sum_{v \in V(G)} \rho_v \le \rho(p_a(G), r, d)$. -/
theorem sum_vertexAdjustedBrillNoether_le {ι : Type v} {G : DualGraph.{u, v} ι}
    (hG : G.IsCompactType) {r d : ℕ} {a : G.Edge → Fin 2 → Fin (r + 1) → ℕ}
    (ha : ∀ e j, IsVanishingSeq r d (a e j))
    (hcompat : ∀ e, IsCompatibleNodePair r d (a e 0) (a e 1)) :
    ∑ v : G.Vertex, G.vertexAdjustedBrillNoether r d a v ≤
      brillNoetherNumber G.arithmeticGenus r d := by
  have hdef := brillNoetherNumber_sub_sum_vertexAdjusted hG ha
  have hnonneg : (0 : ℤ) ≤ ∑ e : G.Edge, ∑ i : Fin (r + 1), ((a e 0 i : ℤ) + a e 1 i.rev - d) :=
    Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun i _ ↦ by
      have hi : (d : ℤ) ≤ (a e 0 i : ℤ) + a e 1 i.rev := by exact_mod_cast hcompat e i
      linarith
  linarith

/-- **Refined equality criterion on compact-type dual graphs**: for compatible half-edge
`(r, d)`-vanishing sequences on a compact-type dual graph $G$,
$\sum_{v \in V(G)} \rho_v = \rho(p_a(G), r, d)$ holds iff every node $e \in E(G)$ is refined. -/
theorem sum_vertexAdjustedBrillNoether_eq_iff {ι : Type v} {G : DualGraph.{u, v} ι}
    (hG : G.IsCompactType) {r d : ℕ} {a : G.Edge → Fin 2 → Fin (r + 1) → ℕ}
    (ha : ∀ e j, IsVanishingSeq r d (a e j))
    (hcompat : ∀ e, IsCompatibleNodePair r d (a e 0) (a e 1)) :
    ∑ v : G.Vertex, G.vertexAdjustedBrillNoether r d a v =
        brillNoetherNumber G.arithmeticGenus r d ↔
      ∀ e : G.Edge, IsRefinedNodePair r d (a e 0) (a e 1) := by
  have hdef := brillNoetherNumber_sub_sum_vertexAdjusted hG ha
  have hedge : ∀ e ∈ (univ : Finset G.Edge),
      (0 : ℤ) ≤ ∑ i : Fin (r + 1), ((a e 0 i : ℤ) + a e 1 i.rev - d) := fun e _ ↦
    Finset.sum_nonneg fun i _ ↦ by
      have hi : (d : ℤ) ≤ (a e 0 i : ℤ) + a e 1 i.rev := by exact_mod_cast hcompat e i
      linarith
  refine ⟨fun heq e i ↦ ?_, fun href ↦ ?_⟩
  · have he := (Finset.sum_eq_zero_iff_of_nonneg hedge).mp (by linarith) e (mem_univ e)
    have hterm : ∀ j ∈ (univ : Finset (Fin (r + 1))),
        (0 : ℤ) ≤ (a e 0 j : ℤ) + a e 1 j.rev - d := fun j _ ↦ by
      have hj : (d : ℤ) ≤ (a e 0 j : ℤ) + a e 1 j.rev := by exact_mod_cast hcompat e j
      linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp he i (mem_univ i); omega
  · have hsum0 : ∑ e : G.Edge, ∑ i : Fin (r + 1), ((a e 0 i : ℤ) + a e 1 i.rev - d) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun i _ ↦ by
        have hi : (a e 0 i : ℤ) + a e 1 i.rev = d := by exact_mod_cast href e i
        linarith
    linarith

/-- **Eisenbud–Harris compact-type Brill–Noether non-negativity**: if a compact-type dual graph
$G$ admits compatible half-edge `(r, d)`-vanishing sequences whose vertex-adjusted Brill–Noether
numbers satisfy $\rho_v \ge 0$ on every component $v \in V(G)$, then $\rho(p_a(G), r, d) \ge 0$. -/
theorem brillNoetherNumber_nonneg_of_isCompactType {ι : Type v} {G : DualGraph.{u, v} ι}
    (hG : G.IsCompactType) {r d : ℕ} {a : G.Edge → Fin 2 → Fin (r + 1) → ℕ}
    (ha : ∀ e j, IsVanishingSeq r d (a e j))
    (hcompat : ∀ e, IsCompatibleNodePair r d (a e 0) (a e 1))
    (hnonneg : ∀ v : G.Vertex, 0 ≤ G.vertexAdjustedBrillNoether r d a v) :
    0 ≤ brillNoetherNumber G.arithmeticGenus r d :=
  (Finset.sum_nonneg fun v _ ↦ hnonneg v).trans
    (sum_vertexAdjustedBrillNoether_le hG ha hcompat)

end TauCeti.DualGraph

end CompactTypeDualGraph
