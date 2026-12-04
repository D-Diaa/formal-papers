module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.Switching

/-!
# Configuration Model: Pairing 2-Switch Primitive and Stage 3 / Stage 1 Ratios

This module defines the pairing 2-switch primitive and proves the Stage 3 (excess multi-edge) and
Stage 1 (self-loop) switching inequalities connecting the defect classes
`SimpleGraph.pairingClass d l p t` defined in
`PaperLib.Probability.Combinatorics.ConfigurationModel.Switching`:

1. **Pairing 2-switch primitive (`SimpleGraph.switchPairing`)**: given a pairing `σ` and two
   disjoint edges `(a, b)` (`σ a = b`) and `(x, y)` (`σ x = y`), swapping partners produces the
   pairing `σ' = switchPairing σ b x` with `σ' a = x`, `σ' b = y`, and all other pairs unchanged.
   We prove exact involution (`switchPairing_involution`), exact multiplicity update formulas, and
   exact `loopCount` / `multiPairCount` / `excessMultiCount` transitions under avoidance conditions.
2. **Stage 3 (`t → t - 1`)**: removing one excess edge from a bundle of multiplicity `≥ 3` via a
   single 2-switch yields the upper bound
   `#(C(l, p, t)) * (2 * t * (L - (2 * l + 4 * p + 2 * t + 6 * Δ ^ 2))) ≤`
   `#(C(l, p, t - 1)) * (2 * p * Δ ^ 2)` (uniformly for `t ≥ 1`).
3. **Stage 1 (`l → l - 1`, `p = 0, t = 0`)**: removing one self-loop via a single 2-switch yields
   tight two-sided bounds on `#(C(l, 0, 0))` versus `#(C(l - 1, 0, 0))` centered at
   `L₂ / (2 * l * L)`, with triangle collisions in the reverse switch absorbed cleanly into
   `C(l, 1, 0)`.

Stage 2 (`p → p - 1`, `t = 0`) is proved in
`PaperLib.Probability.Combinatorics.ConfigurationModel.DoubleSwitch`.

## Main declarations

- `SimpleGraph.switchPairing`, `SimpleGraph.isPairing_switchPairing`,
  `SimpleGraph.switchPairing_involution`, `SimpleGraph.edgeMult_switchPairing_clean`.
- `SimpleGraph.IsCleanPartner`, `SimpleGraph.card_isCleanPartner_ge`.
- `SimpleGraph.card_pairingClass_excess_mul_le`.
- `SimpleGraph.card_pairingClass_loop_mul_le`, `SimpleGraph.card_pairingClass_loop_mul_ge`.
-/

@[expose] public section

namespace SimpleGraph

open scoped Finset Nat

/-! ### 1. Pairing 2-switch primitive and multiplicity update formulas -/

section SwitchPairing

variable {α : Type*} [DecidableEq α]

/-- Single 2-switch on permutations: conjugation `(Equiv.swap b x).permCongr σ`.
When `σ` is a pairing with `σ a = b`, `σ x = y`, and `a, b, x, y` pairwise distinct,
`switchPairing σ b x` pairs `a ↔ x` and `b ↔ y` while leaving all other pairs unchanged. -/
def switchPairing (σ : Equiv.Perm α) (b x : α) : Equiv.Perm α :=
  (Equiv.swap b x).permCongr σ

/-- Definitional equality for `SimpleGraph.switchPairing`. -/
theorem switchPairing_def (σ : Equiv.Perm α) (b x : α) :
    switchPairing σ b x = (Equiv.swap b x).permCongr σ := rfl

/-- `switchPairing σ b x` is always a pairing whenever `σ` is a pairing. -/
theorem isPairing_switchPairing {σ : Equiv.Perm α} (hσ : IsPairing σ) (b x : α) :
    IsPairing (switchPairing σ b x) :=
  (isPairing_permCongr_iff (Equiv.swap b x) σ).mpr hσ

/-- `switchPairing` is an involution in `(b, x)`: switching twice with the same `(b, x)` recovers
`σ` unconditionally. -/
@[simp]
theorem switchPairing_involution (σ : Equiv.Perm α) (b x : α) :
    switchPairing (switchPairing σ b x) b x = σ := by
  ext z
  simp [switchPairing_def]

/-- Evaluation of `switchPairing σ b x` at `a` when `σ a = b` and `a ∉ {b, x}`. -/
theorem switchPairing_apply_fst {σ : Equiv.Perm α} {a b x : α}
    (hab : σ a = b) (ha_ne_b : a ≠ b) (ha_ne_x : a ≠ x) :
    switchPairing σ b x a = x := by
  simp [switchPairing_def, Equiv.swap_apply_of_ne_of_ne ha_ne_b ha_ne_x, hab]

/-- Evaluation of `switchPairing σ b x` at `x` when `σ b = a` and `a ∉ {b, x}`. -/
theorem switchPairing_apply_snd {σ : Equiv.Perm α} {a b x : α}
    (hba : σ b = a) (ha_ne_b : a ≠ b) (ha_ne_x : a ≠ x) :
    switchPairing σ b x x = a := by
  simp [switchPairing_def, hba, Equiv.swap_apply_of_ne_of_ne ha_ne_b ha_ne_x]

/-- Evaluation of `switchPairing σ b x` at `b` when `σ x = y` and `y ∉ {b, x}`. -/
theorem switchPairing_apply_thd {σ : Equiv.Perm α} {b x y : α}
    (hxy : σ x = y) (hy_ne_b : y ≠ b) (hy_ne_x : y ≠ x) :
    switchPairing σ b x b = y := by
  simp [switchPairing_def, hxy, Equiv.swap_apply_of_ne_of_ne hy_ne_b hy_ne_x]

/-- Evaluation of `switchPairing σ b x` at `y` when `σ y = x` and `y ∉ {b, x}`. -/
theorem switchPairing_apply_fth {σ : Equiv.Perm α} {b x y : α}
    (hyx : σ y = x) (hy_ne_b : y ≠ b) (hy_ne_x : y ≠ x) :
    switchPairing σ b x y = b := by
  simp [switchPairing_def, Equiv.swap_apply_of_ne_of_ne hy_ne_b hy_ne_x, hyx]

/-- Evaluation of `switchPairing σ b x` at any `z ∉ {a, b, x, y}` when `σ` is a pairing with
`σ a = b` and `σ x = y`: `switchPairing σ b x z = σ z`. -/
theorem switchPairing_apply_other {σ : Equiv.Perm α} (hσ : IsPairing σ) {a b x y z : α}
    (hab : σ a = b) (hxy : σ x = y)
    (hza : z ≠ a) (hzb : z ≠ b) (hzx : z ≠ x) (hzy : z ≠ y) :
    switchPairing σ b x z = σ z := by
  have hσzb : σ z ≠ b := fun h ↦ hza (σ.injective (h.trans hab.symm))
  have hσzx : σ z ≠ x := fun h ↦ hzy (σ.injective (h.trans (hσ.apply_eq_iff.mp hxy).symm))
  simp [switchPairing_def, Equiv.swap_apply_of_ne_of_ne hzb hzx,
    Equiv.swap_apply_of_ne_of_ne hσzb hσzx]

end SwitchPairing

/-! ### 2. Exact vertex-multiplicity update under `switchPairing` -/

section SwitchMultiplicity

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- Exact update of `edgeMult` under a 2-switch `(a, b), (x, y) ↦ (a, x), (b, y)`. -/
lemma edgeMult_switchPairing_eq_add_sub
    {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ)
    {a b x y : HalfEdge d}
    (hab : σ a = b) (hxy : σ x = y)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (u v : V) :
    edgeMult (switchPairing σ b x) u v +
        (if a.1 = u ∧ b.1 = v then 1 else 0) + (if b.1 = u ∧ a.1 = v then 1 else 0) +
        (if x.1 = u ∧ y.1 = v then 1 else 0) + (if y.1 = u ∧ x.1 = v then 1 else 0) =
      edgeMult σ u v +
        (if a.1 = u ∧ x.1 = v then 1 else 0) + (if x.1 = u ∧ a.1 = v then 1 else 0) +
        (if b.1 = u ∧ y.1 = v then 1 else 0) + (if y.1 = u ∧ b.1 = v then 1 else 0) := by
  have hab_ne : a ≠ b := hab ▸ (hσ.apply_ne a).symm
  have hxy_ne : x ≠ y := hxy ▸ (hσ.apply_ne x).symm
  have hba : σ b = a := hσ.apply_eq_iff.mp hab
  have hyx : σ y = x := hσ.apply_eq_iff.mp hxy
  set σ' := switchPairing σ b x
  have hσ'a : σ' a = x := switchPairing_apply_fst hab hab_ne hax
  have hσ'x : σ' x = a := switchPairing_apply_snd hba hab_ne hax
  have hσ'b : σ' b = y := switchPairing_apply_thd hxy hby.symm hxy_ne.symm
  have hσ'y : σ' y = b := switchPairing_apply_fth hyx hby.symm hxy_ne.symm
  have hsum (τ : Equiv.Perm (HalfEdge d)) :
      edgeMult τ u v = ∑ i : Fin (d u), if (τ ⟨u, i⟩).1 = v then 1 else 0 := by
    rw [edgeMult_def, Finset.card_filter]
  rw [hsum σ', hsum σ]
  have hind (z : HalfEdge d) (w : V) :
      (if z.1 = u ∧ w = v then 1 else 0) =
        ∑ i : Fin (d u), if (⟨u, i⟩ : HalfEdge d) = z ∧ w = v then 1 else 0 := by
    by_cases hzu : z.1 = u
    · have hz_eq : (⟨u, hzu ▸ z.2⟩ : HalfEdge d) = z := by cases z; cases hzu; rfl
      rw [Finset.sum_eq_single (hzu ▸ z.2)]
      · simp [hzu, hz_eq]
      · intro i _ hne
        have : (⟨u, i⟩ : HalfEdge d) ≠ z := fun h ↦ by
          rw [← hz_eq] at h
          exact hne (eq_of_heq (Sigma.ext_iff.mp h).2)
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hzu, false_and, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have : (⟨u, i⟩ : HalfEdge d) ≠ z := fun h ↦ hzu (congrArg Sigma.fst h).symm
      simp [this]
  rw [hind a b.1, hind b a.1, hind x y.1, hind y x.1,
      hind a x.1, hind x a.1, hind b y.1, hind y b.1]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set z : HalfEdge d := ⟨u, i⟩
  by_cases hza : z = a
  · subst hza; simp [hab, hσ'a, hab_ne, hax, hay]; omega
  · by_cases hzb : z = b
    · subst hzb; simp [hba, hσ'b, hab_ne.symm, hbx, hby]; omega
    · by_cases hzx : z = x
      · subst hzx; simp [hxy, hσ'x, hax.symm, hbx.symm, hxy_ne]; omega
      · by_cases hzy : z = y
        · subst hzy; simp [hyx, hσ'y, hay.symm, hby.symm, hxy_ne.symm]; omega
        · have hoth : σ' z = σ z := switchPairing_apply_other hσ hab hxy hza hzb hzx hzy
          simp [hoth, hza, hzb, hzx, hzy]

/-- Corollary: `loopHalfEdgeCount` update formula under a 2-switch `(a, b), (x, y)`. -/
lemma loopHalfEdgeCount_switchPairing [Fintype V]
    {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ)
    {a b x y : HalfEdge d}
    (hab : σ a = b) (hxy : σ x = y)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) :
    loopHalfEdgeCount (switchPairing σ b x) +
        (if a.1 = b.1 then 2 else 0) + (if x.1 = y.1 then 2 else 0) =
      loopHalfEdgeCount σ +
        (if a.1 = x.1 then 2 else 0) + (if b.1 = y.1 then 2 else 0) := by
  have hsum (τ : Equiv.Perm (HalfEdge d)) :
      loopHalfEdgeCount τ = ∑ u : V, edgeMult τ u u := by
    rw [loopHalfEdgeCount_def]
    simp_rw [edgeMult_eq_card_halfEdge]
    rw [← Finset.card_biUnion]
    · congr 1; ext z; simp [eq_comm]
    · intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr fun z h1 h2 ↦ hne ?_
      exact (Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1
  rw [hsum (switchPairing σ b x), hsum σ]
  have hpt : ∀ u : V,
      edgeMult (switchPairing σ b x) u u +
          (if a.1 = u ∧ b.1 = u then 1 else 0) + (if b.1 = u ∧ a.1 = u then 1 else 0) +
          (if x.1 = u ∧ y.1 = u then 1 else 0) + (if y.1 = u ∧ x.1 = u then 1 else 0) =
        edgeMult σ u u +
          (if a.1 = u ∧ x.1 = u then 1 else 0) + (if x.1 = u ∧ a.1 = u then 1 else 0) +
          (if b.1 = u ∧ y.1 = u then 1 else 0) + (if y.1 = u ∧ b.1 = u then 1 else 0) :=
    fun u ↦ edgeMult_switchPairing_eq_add_sub hσ hab hxy hax hay hbx hby u u
  have htot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun u _ ↦ hpt u
  simp only [Finset.sum_add_distrib] at htot
  have hpair (v w : V) :
      (∑ u : V, if v = u ∧ w = u then 1 else 0) = if v = w then 1 else 0 := by
    rw [Finset.sum_eq_single v]
    · by_cases h : v = w <;> simp [h, eq_comm]
    · intro u _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [hpair] at htot
  have htwo (v w : V) :
      (if v = w then 1 else 0) + (if w = v then 1 else 0) = if v = w then 2 else 0 := by
    by_cases h : v = w <;> simp [h, eq_comm]
  have hre :
      (∑ u, edgeMult (switchPairing σ b x) u u) +
          ((if a.1 = b.1 then 1 else 0) + (if b.1 = a.1 then 1 else 0)) +
          ((if x.1 = y.1 then 1 else 0) + (if y.1 = x.1 then 1 else 0)) =
        (∑ u, edgeMult σ u u) +
          ((if a.1 = x.1 then 1 else 0) + (if x.1 = a.1 then 1 else 0)) +
          ((if b.1 = y.1 then 1 else 0) + (if y.1 = b.1 then 1 else 0)) := by
    omega
  rw [htwo a.1 b.1, htwo x.1 y.1, htwo a.1 x.1, htwo b.1 y.1] at hre
  exact hre

/-- Clean summary for a **non-colliding** 2-switch `(a, b), (x, y) ↦ (a, x), (b, y)` where:
- `x.1 ≠ y.1`, `edgeMult σ x.1 y.1 = 1` (so `(x, y)` is a simple non-loop edge),
- `{a.1, b.1}` is disjoint from `{x.1, y.1}`,
- `edgeMult σ a.1 x.1 = 0` and `edgeMult σ b.1 y.1 = 0`.
Then for every distinct vertex pair `(u, v)` (`u ≠ v`):
- if `{u, v} = {a.1, b.1}` (when `a.1 ≠ b.1`), `edgeMult σ' u v = edgeMult σ u v - 1`,
- if `{u, v} = {x.1, y.1}`, `edgeMult σ' u v = 0`,
- if `{u, v} = {a.1, x.1}` or `{b.1, y.1}`, `edgeMult σ' u v = 1`,
- for all other `(u, v)`, `edgeMult σ' u v = edgeMult σ u v`.
In particular:
- Every pair `{u, v} ≠ {a.1, b.1}` with `u ≠ v` has the EXACT same indicator `2 ≤ edgeMult` and
  the EXACT same excess `edgeMult - 2` in `σ'` and `σ`! -/
lemma edgeMult_switchPairing_clean
    {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ)
    {a b x y : HalfEdge d}
    (hab : σ a = b) (hxy : σ x = y)
    (hxy_v : x.1 ≠ y.1)
    (hax_v : a.1 ≠ x.1) (hay_v : a.1 ≠ y.1) (hbx_v : b.1 ≠ x.1) (hby_v : b.1 ≠ y.1)
    (hmult_xy : edgeMult σ x.1 y.1 = 1)
    (hmult_ax : edgeMult σ a.1 x.1 = 0)
    (hmult_by : edgeMult σ b.1 y.1 = 0)
    {u v : V} (huv : u ≠ v) :
    ((u = a.1 ∧ v = b.1) ∨ (u = b.1 ∧ v = a.1) →
      edgeMult (switchPairing σ b x) u v + 1 = edgeMult σ u v) ∧
    (¬ ((u = a.1 ∧ v = b.1) ∨ (u = b.1 ∧ v = a.1)) →
      (2 ≤ edgeMult (switchPairing σ b x) u v ↔ 2 ≤ edgeMult σ u v) ∧
      edgeMult (switchPairing σ b x) u v - 2 = edgeMult σ u v - 2) := by
  have hax : a ≠ x := fun h ↦ hax_v (congrArg Sigma.fst h)
  have hay : a ≠ y := fun h ↦ hay_v (congrArg Sigma.fst h)
  have hbx : b ≠ x := fun h ↦ hbx_v (congrArg Sigma.fst h)
  have hby : b ≠ y := fun h ↦ hby_v (congrArg Sigma.fst h)
  have heq := edgeMult_switchPairing_eq_add_sub hσ hab hxy hax hay hbx hby u v
  have hmult_yx : edgeMult σ y.1 x.1 = 1 := (edgeMult_comm hσ y.1 x.1).trans hmult_xy
  have hmult_xa : edgeMult σ x.1 a.1 = 0 := (edgeMult_comm hσ x.1 a.1).trans hmult_ax
  have hmult_yb : edgeMult σ y.1 b.1 = 0 := (edgeMult_comm hσ y.1 b.1).trans hmult_by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [true_and, hax_v.symm, hay_v.symm, hbx_v.symm, hby_v.symm, huv, huv.symm,
        false_and, and_false, ↓reduceIte] at heq
      omega
    · simp only [true_and, hax_v.symm, hay_v.symm, hbx_v.symm, hby_v.symm, huv, huv.symm,
        false_and, and_false, ↓reduceIte] at heq
      omega
  · intro hnotab
    have h1 : ¬ (a.1 = u ∧ b.1 = v) := fun ⟨h1, h2⟩ ↦ hnotab (Or.inl ⟨h1.symm, h2.symm⟩)
    have h2 : ¬ (b.1 = u ∧ a.1 = v) := fun ⟨h1, h2⟩ ↦ hnotab (Or.inr ⟨h1.symm, h2.symm⟩)
    simp only [h1, h2, ↓reduceIte, add_zero] at heq
    by_cases hxy1 : x.1 = u ∧ y.1 = v
    · rcases hxy1 with ⟨rfl, rfl⟩
      simp only [true_and, hax_v, hay_v, hbx_v, hby_v, hxy_v, hxy_v.symm, false_and, and_false,
        ↓reduceIte, hmult_xy] at heq
      omega
    · by_cases hxy2 : y.1 = u ∧ x.1 = v
      · rcases hxy2 with ⟨rfl, rfl⟩
        simp only [true_and, hax_v, hay_v, hbx_v, hby_v, hxy_v, hxy_v.symm, false_and, and_false,
          ↓reduceIte, hmult_yx] at heq
        omega
      · simp only [hxy1, hxy2, ↓reduceIte, add_zero] at heq
        by_cases hax1 : a.1 = u ∧ x.1 = v
        · rcases hax1 with ⟨rfl, rfl⟩
          simp only [true_and, hax_v, hbx_v, hax_v.symm, hay_v.symm, and_false,
            ↓reduceIte, hmult_ax] at heq
          have hby0 : ¬ (b.1 = a.1 ∧ y.1 = x.1) := fun h ↦ hxy_v h.2.symm
          simp only [hby0, ↓reduceIte] at heq
          omega
        · by_cases hax2 : x.1 = u ∧ a.1 = v
          · rcases hax2 with ⟨rfl, rfl⟩
            simp only [true_and, hax_v, hbx_v, hax_v.symm, hay_v.symm, and_false,
              ↓reduceIte, hmult_xa] at heq
            have hby0 : ¬ (y.1 = x.1 ∧ b.1 = a.1) := fun h ↦ hxy_v h.1.symm
            simp only [hby0, ↓reduceIte] at heq
            omega
          · by_cases hby1 : b.1 = u ∧ y.1 = v
            · rcases hby1 with ⟨rfl, rfl⟩
              simp only [true_and, hay_v, hby_v, hbx_v.symm, hby_v.symm, and_false,
                ↓reduceIte, hmult_by] at heq
              have hax0 : ¬ (a.1 = b.1 ∧ x.1 = y.1) := fun h ↦ hxy_v h.2
              simp only [hax0, ↓reduceIte] at heq
              omega
            · by_cases hby2 : y.1 = u ∧ b.1 = v
              · rcases hby2 with ⟨rfl, rfl⟩
                simp only [true_and, hay_v, hby_v, hbx_v.symm, hby_v.symm, and_false,
                  ↓reduceIte, hmult_yb] at heq
                have hax0 : ¬ (x.1 = y.1 ∧ a.1 = b.1) := fun h ↦ hxy_v h.1
                simp only [hax0, ↓reduceIte] at heq
                omega
              · simp only [hax1, hax2, hby1, hby2, ↓reduceIte, add_zero] at heq
                rw [heq]
                exact ⟨Iff.rfl, rfl⟩

/-- **Clean 2-switch defect-count transition**:
1. If `a.1 = b.1` (switching out a self-loop): `loopCount σ' = loopCount σ - 1`,
   `multiPairCount σ' = multiPairCount σ`, `excessMultiCount σ' = excessMultiCount σ`.
2. If `a.1 ≠ b.1` and `edgeMult σ a.1 b.1 ≥ 3` (switching out an excess edge):
   `loopCount σ' = loopCount σ`, `multiPairCount σ' = multiPairCount σ`,
   `excessMultiCount σ' = excessMultiCount σ - 1`. -/
private lemma switchPairing_counts_of_clean [Fintype V]
    {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ)
    {a b x y : HalfEdge d}
    (hab : σ a = b) (hxy : σ x = y)
    (hxy_v : x.1 ≠ y.1)
    (hax_v : a.1 ≠ x.1) (hay_v : a.1 ≠ y.1) (hbx_v : b.1 ≠ x.1) (hby_v : b.1 ≠ y.1)
    (hmult_xy : edgeMult σ x.1 y.1 = 1)
    (hmult_ax : edgeMult σ a.1 x.1 = 0)
    (hmult_by : edgeMult σ b.1 y.1 = 0) :
    (a.1 = b.1 →
      loopCount (switchPairing σ b x) + 1 = loopCount σ ∧
      multiPairCount (switchPairing σ b x) = multiPairCount σ ∧
      excessMultiCount (switchPairing σ b x) = excessMultiCount σ) ∧
    (a.1 ≠ b.1 → 3 ≤ edgeMult σ a.1 b.1 →
      loopCount (switchPairing σ b x) = loopCount σ ∧
      multiPairCount (switchPairing σ b x) = multiPairCount σ ∧
      excessMultiCount (switchPairing σ b x) + 1 = excessMultiCount σ) := by
  have hax : a ≠ x := fun h ↦ hax_v (congrArg Sigma.fst h)
  have hay : a ≠ y := fun h ↦ hay_v (congrArg Sigma.fst h)
  have hbx : b ≠ x := fun h ↦ hbx_v (congrArg Sigma.fst h)
  have hby : b ≠ y := fun h ↦ hby_v (congrArg Sigma.fst h)
  set σ' := switchPairing σ b x
  have hσ' : IsPairing σ' := isPairing_switchPairing hσ b x
  have hloop : loopHalfEdgeCount σ' +
      (if a.1 = b.1 then 2 else 0) + (if x.1 = y.1 then 2 else 0) =
      loopHalfEdgeCount σ +
      (if a.1 = x.1 then 2 else 0) + (if b.1 = y.1 then 2 else 0) :=
    loopHalfEdgeCount_switchPairing hσ hab hxy hax hay hbx hby
  have h2l := two_mul_loopCount hσ
  have h2l' := two_mul_loopCount hσ'
  have h2m := two_mul_multiPairCount hσ
  have h2m' := two_mul_multiPairCount hσ'
  have h2t := two_mul_excessMultiCount hσ
  have h2t' := two_mul_excessMultiCount hσ'
  have hclean : ∀ {u v : V}, u ≠ v →
      ((u = a.1 ∧ v = b.1) ∨ (u = b.1 ∧ v = a.1) → edgeMult σ' u v + 1 = edgeMult σ u v) ∧
      (¬ ((u = a.1 ∧ v = b.1) ∨ (u = b.1 ∧ v = a.1)) →
        (2 ≤ edgeMult σ' u v ↔ 2 ≤ edgeMult σ u v) ∧
        edgeMult σ' u v - 2 = edgeMult σ u v - 2) :=
    fun {_ _} huv ↦ edgeMult_switchPairing_clean hσ hab hxy hxy_v hax_v hay_v hbx_v hby_v
      hmult_xy hmult_ax hmult_by huv
  constructor
  · intro hab_v
    have hloop_eq : loopCount σ' + 1 = loopCount σ := by
      have hab_eq : (if a.1 = b.1 then 2 else 0) = 2 := ite_eq_left hab_v
      rw [hab_eq] at hloop
      simp only [hxy_v, hax_v, hby_v, ↓reduceIte] at hloop
      omega
    have hordm : orderedMultiPairCount σ' = orderedMultiPairCount σ := by
      rw [orderedMultiPairCount_def, orderedMultiPairCount_def]
      congr 1; ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
      intro huv
      have hnotab : ¬ ((u = a.1 ∧ v = b.1) ∨ (u = b.1 ∧ v = a.1)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact huv (by rw [hab_v])
      exact (hclean huv).2 hnotab |>.1
    have hordt : orderedExcessMultiCount σ' = orderedExcessMultiCount σ := by
      rw [orderedExcessMultiCount_def, orderedExcessMultiCount_def]
      refine Finset.sum_congr rfl fun ⟨u, v⟩ hp ↦ ?_
      have huv : u ≠ v := (Finset.mem_filter.mp hp).2
      have hnotab : ¬ ((u = a.1 ∧ v = b.1) ∨ (u = b.1 ∧ v = a.1)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact huv (by rw [hab_v])
      exact (hclean huv).2 hnotab |>.2
    exact ⟨hloop_eq, by omega, by omega⟩
  · intro hab_v hge3
    have hloop_eq : loopCount σ' = loopCount σ := by
      simp only [hab_v, hxy_v, hax_v, hby_v, ↓reduceIte] at hloop
      omega
    have hba_ge3 : 3 ≤ edgeMult σ b.1 a.1 := (edgeMult_comm hσ a.1 b.1) ▸ hge3
    have hordm : orderedMultiPairCount σ' = orderedMultiPairCount σ := by
      rw [orderedMultiPairCount_def, orderedMultiPairCount_def]
      congr 1; ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
      intro huv
      by_cases habp : (u = a.1 ∧ v = b.1) ∨ (u = b.1 ∧ v = a.1)
      · have hdec := (hclean huv).1 habp
        rcases habp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · exact (hclean huv).2 habp |>.1
    have hordt : orderedExcessMultiCount σ' + 2 = orderedExcessMultiCount σ := by
      rw [orderedExcessMultiCount_def, orderedExcessMultiCount_def]
      let S : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2
      have h1 : (a.1, b.1) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_v⟩
      have h2 : (b.1, a.1) ∈ S.erase (a.1, b.1) :=
        Finset.mem_erase.mpr ⟨fun h ↦ hab_v (Prod.mk.inj h).1.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_v.symm⟩⟩
      have hsplit (τ : Equiv.Perm (HalfEdge d)) :
          ∑ p ∈ S, (edgeMult τ p.1 p.2 - 2) =
            (edgeMult τ a.1 b.1 - 2) + (edgeMult τ b.1 a.1 - 2) +
              ∑ p ∈ (S.erase (a.1, b.1)).erase (b.1, a.1), (edgeMult τ p.1 p.2 - 2) := by
        rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]; ring
      change ∑ p ∈ S, (edgeMult σ' p.1 p.2 - 2) + 2 = ∑ p ∈ S, (edgeMult σ p.1 p.2 - 2)
      rw [hsplit σ', hsplit σ]
      have hrest : ∑ p ∈ (S.erase (a.1, b.1)).erase (b.1, a.1), (edgeMult σ' p.1 p.2 - 2) =
          ∑ p ∈ (S.erase (a.1, b.1)).erase (b.1, a.1), (edgeMult σ p.1 p.2 - 2) := by
        refine Finset.sum_congr rfl fun ⟨u, v⟩ hp ↦ ?_
        have hne2 : (u, v) ≠ (b.1, a.1) := (Finset.mem_erase.mp hp).1
        have hp' := (Finset.mem_erase.mp hp).2
        have hne1 : (u, v) ≠ (a.1, b.1) := (Finset.mem_erase.mp hp').1
        have huv : u ≠ v := (Finset.mem_filter.mp (Finset.mem_erase.mp hp').2).2
        have hnotab : ¬ ((u = a.1 ∧ v = b.1) ∨ (u = b.1 ∧ v = a.1)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hne1 rfl
          · exact hne2 rfl
        exact (hclean huv).2 hnotab |>.2
      have hdec1 : edgeMult σ' a.1 b.1 + 1 = edgeMult σ a.1 b.1 :=
        (hclean hab_v).1 (Or.inl ⟨rfl, rfl⟩)
      have hdec2 : edgeMult σ' b.1 a.1 + 1 = edgeMult σ b.1 a.1 :=
        (hclean hab_v.symm).1 (Or.inr ⟨rfl, rfl⟩)
      omega
    exact ⟨hloop_eq, by omega, by omega⟩

end SwitchMultiplicity

/-! ### 3. Counting clean 2-switch partners and Stage 3 / Stage 1 switching bounds -/

section Stage3AndStage1

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- Number of half-edges at vertices incident to vertex `u` in `σ` (i.e., `edgeMult σ u x.1 ≠ 0`)
is at most `Δ ^ 2`. -/
private lemma card_halfEdge_adj_le {σ : Equiv.Perm (HalfEdge d)} (u : V) :
    #(Finset.univ.filter fun x : HalfEdge d ↦ edgeMult σ u x.1 ≠ 0) ≤
      (Finset.univ.sup d) ^ 2 := by
  set Δ := Finset.univ.sup d
  let N : Finset V := Finset.univ.filter fun w : V ↦ edgeMult σ u w ≠ 0
  have hN_le : #N ≤ d u := by
    calc #N = ∑ _w ∈ N, 1 := by simp
      _ ≤ ∑ w ∈ N, edgeMult σ u w :=
          Finset.sum_le_sum fun w hw ↦ Nat.pos_of_ne_zero (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w : V, edgeMult σ u w :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = d u := sum_edgeMult σ u
  let S := N.sigma fun w : V ↦ (Finset.univ : Finset (Fin (d w)))
  have hbij : #(Finset.univ.filter fun x : HalfEdge d ↦ edgeMult σ u x.1 ≠ 0) = #S := by
    refine Finset.card_bij (fun x _ ↦ ⟨x.1, x.2⟩)
      (fun x hx ↦ Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ h)
      (fun ⟨w, i⟩ hs ↦ ⟨⟨w, i⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2⟩, rfl⟩)
  rw [hbij, Finset.card_sigma]
  calc ∑ w ∈ N, #(Finset.univ : Finset (Fin (d w)))
      = ∑ w ∈ N, d w := by simp
    _ ≤ ∑ _w ∈ N, Δ := Finset.sum_le_sum fun w _ ↦ Finset.le_sup (Finset.mem_univ w)
    _ = #N * Δ := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ d u * Δ := Nat.mul_le_mul_right Δ hN_le
    _ ≤ Δ * Δ := Nat.mul_le_mul_right Δ (Finset.le_sup (Finset.mem_univ u))
    _ = Δ ^ 2 := (sq Δ).symm

/-- Number of half-edges at a fixed vertex `u` is `d u ≤ Δ`. -/
lemma card_halfEdge_fst_eq (u : V) :
    #(Finset.univ.filter fun x : HalfEdge d ↦ x.1 = u) = d u := by
  refine (Finset.card_bij (fun x hx ↦ (Finset.mem_filter.mp hx).2 ▸ x.2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun ⟨w₁, i₁⟩ h₁ ⟨w₂, i₂⟩ h₂ hEq ↦ by
      have hw1 : w₁ = u := (Finset.mem_filter.mp h₁).2
      have hw2 : w₂ = u := (Finset.mem_filter.mp h₂).2
      subst hw1; subst hw2; exact Sigma.ext rfl (heq_of_eq hEq))
    (fun i _ ↦ ⟨⟨u, i⟩, by simp, rfl⟩)).trans (by simp)

omit [DecidableEq V] in
/-- Number of half-edges whose partner under `σ` satisfies `P` equals the number of half-edges
satisfying `P`. -/
lemma card_halfEdge_partner (σ : Equiv.Perm (HalfEdge d))
    (P : HalfEdge d → Prop) [DecidablePred P] :
    #(Finset.univ.filter fun x : HalfEdge d ↦ P (σ x)) =
      #(Finset.univ.filter P) :=
  Finset.card_bij (fun x _ ↦ σ x)
    (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun y hy ↦ ⟨σ.symm y, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩, σ.apply_symm_apply y⟩)

/-- Number of half-edges `x` belonging to non-loop multi-edges (`(σ x).1 ≠ x.1` and
`2 ≤ edgeMult σ x.1 (σ x).1`) equals `4 * multiPairCount σ + 2 * excessMultiCount σ`. -/
lemma card_halfEdge_multi_eq {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ) :
    #(Finset.univ.filter fun x : HalfEdge d ↦
        (σ x).1 ≠ x.1 ∧ 2 ≤ edgeMult σ x.1 (σ x).1) =
      4 * multiPairCount σ + 2 * excessMultiCount σ := by
  let M : Finset (V × V) :=
    Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ 2 ≤ edgeMult σ p.1 p.2
  have h2m := two_mul_multiPairCount hσ
  have h2t := two_mul_excessMultiCount hσ
  let S := Finset.univ.filter fun x : HalfEdge d ↦ (σ x).1 ≠ x.1 ∧ 2 ≤ edgeMult σ x.1 (σ x).1
  have hmaps : Set.MapsTo (fun x : HalfEdge d ↦ (x.1, (σ x).1))
      (S : Set (HalfEdge d)) (M : Set (V × V)) := fun x hx ↦ by
    have h := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.symm, h.2⟩
  rw [show #S = ∑ p ∈ M, #(S.filter fun x ↦ (x.1, (σ x).1) = p) from
    Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ p ∈ M, #(S.filter fun x ↦ (x.1, (σ x).1) = p) = edgeMult σ p.1 p.2 := by
    intro ⟨u, v⟩ hp
    have hp' := (Finset.mem_filter.mp hp).2
    rw [edgeMult_eq_card_halfEdge]
    congr 1; ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · exact fun ⟨_, h⟩ ↦ h
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨hp'.1.symm, hp'.2⟩, rfl, rfl⟩
  rw [Finset.sum_congr rfl hfib]
  have hsum_eq : ∑ p ∈ M, edgeMult σ p.1 p.2 =
      2 * orderedMultiPairCount σ + orderedExcessMultiCount σ := by
    have hsplit : ∑ p ∈ M, edgeMult σ p.1 p.2 = ∑ p ∈ M, (2 + (edgeMult σ p.1 p.2 - 2)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have h2 := (Finset.mem_filter.mp hp).2.2
      omega
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm #M 2]
    congr 1
    rw [orderedExcessMultiCount_def]
    refine Finset.sum_subset (fun p hp ↦ by
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1) ?_
    intro p hp hnot
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hp hnot
    have : ¬ 2 ≤ edgeMult σ p.1 p.2 := fun h2 ↦ hnot ⟨hp, h2⟩
    omega
  rw [hsum_eq]; omega

/-- Predicate for a clean 2-switch partner `x` with respect to vertices `(u, v)`:
`(x, σ x)` is a simple non-loop edge disjoint from `{u, v}` with no edges `u—x` or `v—(σ x)`. -/
def IsCleanPartner (σ : Equiv.Perm (HalfEdge d)) (u v : V) (x : HalfEdge d) : Prop :=
  x.1 ≠ (σ x).1 ∧ edgeMult σ x.1 (σ x).1 = 1 ∧
    x.1 ≠ u ∧ x.1 ≠ v ∧ (σ x).1 ≠ u ∧ (σ x).1 ≠ v ∧
    edgeMult σ u x.1 = 0 ∧ edgeMult σ v (σ x).1 = 0

instance instDecidableIsCleanPartner (σ : Equiv.Perm (HalfEdge d)) (u v : V)
    (x : HalfEdge d) : Decidable (IsCleanPartner σ u v x) :=
  inferInstanceAs (Decidable (x.1 ≠ (σ x).1 ∧ edgeMult σ x.1 (σ x).1 = 1 ∧
    x.1 ≠ u ∧ x.1 ≠ v ∧ (σ x).1 ≠ u ∧ (σ x).1 ≠ v ∧
    edgeMult σ u x.1 = 0 ∧ edgeMult σ v (σ x).1 = 0))

/-- Lower bound on the number of clean 2-switch partners `x` for any vertex pair `(u, v)` in a
pairing `σ` with `1 ≤ Δ`:
`L - (2 * l + 4 * p + 2 * t + 6 * Δ ^ 2) ≤ #{x | IsCleanPartner σ u v x}`. -/
lemma card_isCleanPartner_ge {σ : Equiv.Perm (HalfEdge d)} (hσ : IsPairing σ)
    (hΔ : 1 ≤ Finset.univ.sup d) (u v : V) :
    (∑ w : V, d w) - (2 * loopCount σ + 4 * multiPairCount σ + 2 * excessMultiCount σ +
        6 * (Finset.univ.sup d) ^ 2) ≤
      #(Finset.univ.filter fun x : HalfEdge d ↦ IsCleanPartner σ u v x) := by
  set Δ := Finset.univ.sup d
  let Good := Finset.univ.filter fun x : HalfEdge d ↦ IsCleanPartner σ u v x
  let B₁ := Finset.univ.filter fun x : HalfEdge d ↦ (σ x).1 = x.1
  let B₂ := Finset.univ.filter fun x : HalfEdge d ↦ (σ x).1 ≠ x.1 ∧ 2 ≤ edgeMult σ x.1 (σ x).1
  let B₃ := Finset.univ.filter fun x : HalfEdge d ↦ x.1 = u
  let B₄ := Finset.univ.filter fun x : HalfEdge d ↦ x.1 = v
  let B₅ := Finset.univ.filter fun x : HalfEdge d ↦ (σ x).1 = u
  let B₆ := Finset.univ.filter fun x : HalfEdge d ↦ (σ x).1 = v
  let B₇ := Finset.univ.filter fun x : HalfEdge d ↦ edgeMult σ u x.1 ≠ 0
  let B₈ := Finset.univ.filter fun x : HalfEdge d ↦ edgeMult σ v (σ x).1 ≠ 0
  have hcov : (Finset.univ : Finset (HalfEdge d)) ⊆
      Good ∪ (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ ∪ B₇ ∪ B₈) := by
    intro x _
    by_cases h1 : (σ x).1 = x.1
    · exact Finset.mem_union_right _ (by simp [B₁, h1])
    · have hpos : 1 ≤ edgeMult σ x.1 (σ x).1 := by
        rw [edgeMult_eq_card_halfEdge]
        exact Finset.card_pos.mpr ⟨x, by simp⟩
      by_cases h2 : 2 ≤ edgeMult σ x.1 (σ x).1
      · exact Finset.mem_union_right _ (by simp [B₂, h1, h2])
      · by_cases h3 : x.1 = u
        · exact Finset.mem_union_right _ (by simp [B₃, h3])
        · by_cases h4 : x.1 = v
          · exact Finset.mem_union_right _ (by simp [B₄, h4])
          · by_cases h5 : (σ x).1 = u
            · exact Finset.mem_union_right _ (by simp [B₅, h5])
            · by_cases h6 : (σ x).1 = v
              · exact Finset.mem_union_right _ (by simp [B₆, h6])
              · by_cases h7 : edgeMult σ u x.1 ≠ 0
                · exact Finset.mem_union_right _ (by simp [B₇, h7])
                · by_cases h8 : edgeMult σ v (σ x).1 ≠ 0
                  · exact Finset.mem_union_right _ (by simp [B₈, h8])
                  · push Not at h7 h8
                    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      Ne.symm h1, by omega, h3, h4, h5, h6, h7, h8⟩)
  have hB1 : #B₁ = 2 * loopCount σ := (two_mul_loopCount hσ).symm
  have hB2 : #B₂ = 4 * multiPairCount σ + 2 * excessMultiCount σ := card_halfEdge_multi_eq hσ
  have hB3 : #B₃ ≤ Δ := (card_halfEdge_fst_eq u).le.trans (Finset.le_sup (Finset.mem_univ u))
  have hB4 : #B₄ ≤ Δ := (card_halfEdge_fst_eq v).le.trans (Finset.le_sup (Finset.mem_univ v))
  have hB5 : #B₅ ≤ Δ := by
    rw [show #B₅ = #(Finset.univ.filter fun x : HalfEdge d ↦ x.1 = u) from
      card_halfEdge_partner σ (fun y ↦ y.1 = u)]
    exact (card_halfEdge_fst_eq u).le.trans (Finset.le_sup (Finset.mem_univ u))
  have hB6 : #B₆ ≤ Δ := by
    rw [show #B₆ = #(Finset.univ.filter fun x : HalfEdge d ↦ x.1 = v) from
      card_halfEdge_partner σ (fun y ↦ y.1 = v)]
    exact (card_halfEdge_fst_eq v).le.trans (Finset.le_sup (Finset.mem_univ v))
  have hB7 : #B₇ ≤ Δ ^ 2 := card_halfEdge_adj_le u
  have hB8 : #B₈ ≤ Δ ^ 2 := by
    rw [show #B₈ = #(Finset.univ.filter fun x : HalfEdge d ↦ edgeMult σ v x.1 ≠ 0) from
      card_halfEdge_partner σ (fun y ↦ edgeMult σ v y.1 ≠ 0)]
    exact card_halfEdge_adj_le v
  have huniv : #(Finset.univ : Finset (HalfEdge d)) = ∑ w : V, d w := by
    rw [Finset.card_univ, card_halfEdge]
  have htot := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  rw [huniv] at htot
  have hbad : #(B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ ∪ B₇ ∪ B₈) ≤
      #B₁ + #B₂ + #B₃ + #B₄ + #B₅ + #B₆ + #B₇ + #B₈ :=
    calc _ ≤ #(B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ ∪ B₇) + #B₈ := Finset.card_union_le _ _
      _ ≤ #(B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆) + #B₇ + #B₈ := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ #(B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) + #B₆ + #B₇ + #B₈ := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ #(B₁ ∪ B₂ ∪ B₃ ∪ B₄) + #B₅ + #B₆ + #B₇ + #B₈ := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ #(B₁ ∪ B₂ ∪ B₃) + #B₄ + #B₅ + #B₆ + #B₇ + #B₈ := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ #(B₁ ∪ B₂) + #B₃ + #B₄ + #B₅ + #B₆ + #B₇ + #B₈ := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ #B₁ + #B₂ + #B₃ + #B₄ + #B₅ + #B₆ + #B₇ + #B₈ := by
          gcongr; exact Finset.card_union_le _ _
  have hΔsq : Δ ≤ Δ ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right Δ hΔ
  change (∑ w : V, d w) - (2 * loopCount σ + 4 * multiPairCount σ + 2 * excessMultiCount σ +
      6 * Δ ^ 2) ≤ #Good
  omega

/-- **Stage 3 switching bound (`t → t - 1`)**: for any `l, p, t` with `1 ≤ t` and `1 ≤ Δ`,
`#(C(l, p, t)) * (2 * t * (L - (2 * l + 4 * p + 2 * t + 6 * Δ ^ 2))) ≤`
`#(C(l, p, t - 1)) * (2 * p * Δ ^ 2)`. -/
theorem card_pairingClass_excess_mul_le (d : V → ℕ) (l p t : ℕ)
    (ht : 1 ≤ t) (hΔ : 1 ≤ Finset.univ.sup d) :
    #(pairingClass d l p t) *
        (2 * t * ((∑ w : V, d w) - (2 * l + 4 * p + 2 * t + 6 * (Finset.univ.sup d) ^ 2))) ≤
      #(pairingClass d l p (t - 1)) * (2 * p * (Finset.univ.sup d) ^ 2) := by
  set L := ∑ w : V, d w
  set Δ := Finset.univ.sup d
  let C₁ := pairingClass d l p t
  let C₀ := pairingClass d l p (t - 1)
  let Fwd (σ : Equiv.Perm (HalfEdge d)) :=
    Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦
      q.1.1 ≠ (σ q.1).1 ∧ 3 ≤ edgeMult σ q.1.1 (σ q.1).1 ∧
        IsCleanPartner σ q.1.1 (σ q.1).1 q.2
  let A := C₁.sigma Fwd
  let Rev (σ' : Equiv.Perm (HalfEdge d)) :=
    Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦
      q.1.1 ≠ q.2.1 ∧ 2 ≤ edgeMult σ' q.1.1 q.2.1
  let B := C₀.sigma Rev
  -- Every `(σ, (a, x)) ∈ A` maps injectively into `B` via `(switchPairing σ (σ a) x, (a, σ a))`!
  -- Wait: to recover `σ` from `(σ', (a, b))`, note `σ' a = x`, so `b` and `x = σ' a` are BOTH
  -- uniquely recovered from `(σ', (a, b))`!
  have hAB : #A ≤ #B := by
    refine Finset.card_le_card_of_injOn
      (fun r ↦ ⟨switchPairing r.1 (r.1 r.2.1) r.2.2, (r.2.1, r.1 r.2.1)⟩) ?_ ?_
    · intro ⟨σ, a, x⟩ hr
      simp only [A, C₁, Fwd, mem_pairingClass, Finset.mem_coe, Finset.mem_sigma,
        Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases hr with ⟨⟨hσ, hl, hp, htc⟩, hab_v, hge3, hclean⟩
      have hcnt := (switchPairing_counts_of_clean hσ rfl rfl hclean.1
        hclean.2.2.1.symm hclean.2.2.2.2.1.symm hclean.2.2.2.1.symm hclean.2.2.2.2.2.1.symm
        hclean.2.1 hclean.2.2.2.2.2.2.1 hclean.2.2.2.2.2.2.2).2 hab_v hge3
      have hdec : edgeMult (switchPairing σ (σ a) x) a.1 (σ a).1 + 1 = edgeMult σ a.1 (σ a).1 :=
        (edgeMult_switchPairing_clean hσ rfl rfl hclean.1
          hclean.2.2.1.symm hclean.2.2.2.2.1.symm hclean.2.2.2.1.symm hclean.2.2.2.2.2.1.symm
          hclean.2.1 hclean.2.2.2.2.2.2.1 hclean.2.2.2.2.2.2.2 hab_v).1 (Or.inl ⟨rfl, rfl⟩)
      simp only [B, C₀, Rev, Finset.mem_coe, Finset.mem_sigma, mem_pairingClass,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨isPairing_switchPairing hσ (σ a) x, by omega, by omega, by omega⟩, hab_v, by omega⟩
    · intro ⟨σ₁, a₁, x₁⟩ hr₁ ⟨σ₂, a₂, x₂⟩ hr₂ hEq
      have hσeq : switchPairing σ₁ (σ₁ a₁) x₁ = switchPairing σ₂ (σ₂ a₂) x₂ :=
        (Sigma.mk.inj_iff.mp hEq).1
      have hpeq : (a₁, σ₁ a₁) = (a₂, σ₂ a₂) := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      rcases Prod.mk.inj hpeq with ⟨rfl, hbeq⟩
      simp only [A, C₁, Fwd, mem_pairingClass, Finset.mem_coe, Finset.mem_sigma,
        Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      have hσ₁ := hr₁.1.1
      have hσ₂ := hr₂.1.1
      have hx₁ : switchPairing σ₁ (σ₁ a₁) x₁ a₁ = x₁ :=
        switchPairing_apply_fst rfl (hσ₁.apply_ne a₁).symm
          (fun h ↦ hr₁.2.2.2.2.2.1 (congrArg Sigma.fst h.symm))
      have hx₂ : switchPairing σ₂ (σ₂ a₁) x₂ a₁ = x₂ :=
        switchPairing_apply_fst rfl (hσ₂.apply_ne a₁).symm
          (fun h ↦ hr₂.2.2.2.2.2.1 (congrArg Sigma.fst h.symm))
      have hxeq : x₁ = x₂ := by rw [← hx₁, ← hx₂, hσeq]
      subst hxeq
      have hσ : σ₁ = σ₂ := by
        rw [← switchPairing_involution σ₁ (σ₁ a₁) x₁, hσeq, ← hbeq,
          switchPairing_involution σ₂ (σ₁ a₁) x₁]
      subst hσ; rfl
  -- Lower bound on `#A`
  have hA_ge : #C₁ * (2 * t * (L - (2 * l + 4 * p + 2 * t + 6 * Δ ^ 2))) ≤ #A := by
    rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun σ hσ ↦ ?_
    rcases mem_pairingClass.mp hσ with ⟨hσp, hl, hp, htc⟩
    let E₃ := Finset.univ.filter fun a : HalfEdge d ↦
      a.1 ≠ (σ a).1 ∧ 3 ≤ edgeMult σ a.1 (σ a).1
    have hE3_ge : 2 * t ≤ #E₃ := by
      have h2t := two_mul_excessMultiCount hσp
      rw [htc] at h2t
      have hmaps : Set.MapsTo (fun a : HalfEdge d ↦ (a.1, (σ a).1))
          (E₃ : Set (HalfEdge d))
          ((Finset.univ.filter fun q : V × V ↦ q.1 ≠ q.2 ∧ 3 ≤ edgeMult σ q.1 q.2 :
            Finset (V × V)) : Set (V × V)) := fun a ha ↦ by
        have h := (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc 2 * t = orderedExcessMultiCount σ := h2t
        _ = ∑ q ∈ Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2 ∧ 3 ≤ edgeMult σ q.1 q.2),
              (edgeMult σ q.1 q.2 - 2) := by
            rw [orderedExcessMultiCount_def]
            symm
            refine Finset.sum_subset (fun q hq ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq.1) ?_
            intro q hq hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq hnot
            have : ¬ 3 ≤ edgeMult σ q.1 q.2 := fun h3 ↦ hnot ⟨hq, h3⟩
            omega
        _ ≤ ∑ q ∈ Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2 ∧ 3 ≤ edgeMult σ q.1 q.2),
              #(E₃.filter fun a ↦ (a.1, (σ a).1) = q) := by
            refine Finset.sum_le_sum fun ⟨u, v⟩ hq ↦ ?_
            have hq' := (Finset.mem_filter.mp hq).2
            have hfib : #(E₃.filter fun a ↦ (a.1, (σ a).1) = (u, v)) = edgeMult σ u v := by
              rw [edgeMult_eq_card_halfEdge]
              congr 1; ext a
              simp only [E₃, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
              exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ⟨⟨h1 ▸ h2 ▸ hq'.1, h1 ▸ h2 ▸ hq'.2⟩, h1, h2⟩⟩
            rw [hfib]; exact Nat.sub_le _ _
    have hFwd_eq : #(Fwd σ) = ∑ a ∈ E₃,
        #(Finset.univ.filter fun x : HalfEdge d ↦ IsCleanPartner σ a.1 (σ a).1 x) := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun q _ ↦ ⟨q.1, q.2⟩)
        (fun q hq ↦ by
          simp only [Fwd, E₃, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sigma] at hq ⊢
          exact ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
          have h1 := (Sigma.mk.inj_iff.mp h).1
          have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
          exact Prod.ext h1 h2)
        (fun ⟨a, x⟩ hs ↦ by
          simp only [Fwd, E₃, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
            true_and] at hs ⊢
          exact ⟨(a, x), ⟨hs.1.1, hs.1.2, hs.2⟩, rfl⟩)
    rw [hFwd_eq]
    calc 2 * t * (L - (2 * l + 4 * p + 2 * t + 6 * Δ ^ 2))
        ≤ #E₃ * (L - (2 * l + 4 * p + 2 * t + 6 * Δ ^ 2)) := Nat.mul_le_mul_right _ hE3_ge
      _ = ∑ _a ∈ E₃, (L - (2 * l + 4 * p + 2 * t + 6 * Δ ^ 2)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ E₃, #(Finset.univ.filter fun x : HalfEdge d ↦ IsCleanPartner σ a.1 (σ a).1 x) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hcl := card_isCleanPartner_ge hσp hΔ a.1 (σ a).1
          rw [hl, hp, htc] at hcl
          exact hcl
  -- Upper bound on `#B`
  have hB_le : #B ≤ #C₀ * (2 * p * Δ ^ 2) := by
    rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun σ' hσ' ↦ ?_
    rcases mem_pairingClass.mp hσ' with ⟨hσ'p, _, hp', _⟩
    let M' := Finset.univ.filter fun q : V × V ↦ q.1 ≠ q.2 ∧ 2 ≤ edgeMult σ' q.1 q.2
    have hM'card : #M' = 2 * p := by
      rw [← hp']; exact (two_mul_multiPairCount hσ'p).symm
    have hmaps : Set.MapsTo (fun q : HalfEdge d × HalfEdge d ↦ (q.1.1, q.2.1))
        (Rev σ' : Set (HalfEdge d × HalfEdge d)) (M' : Set (V × V)) := fun q hq ↦ by
      have h := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ M', #((Rev σ').filter fun r ↦ (r.1.1, r.2.1) = q)
        ≤ ∑ _q ∈ M', Δ ^ 2 := by
          refine Finset.sum_le_sum fun ⟨u, v⟩ _ ↦ ?_
          have hsub : (Rev σ').filter (fun r ↦ (r.1.1, r.2.1) = (u, v)) ⊆
              (Finset.univ.filter fun x : HalfEdge d ↦ x.1 = u) ×ˢ
              (Finset.univ.filter fun y : HalfEdge d ↦ y.1 = v) := by
            intro ⟨a, b⟩ hab
            have h := Prod.mk.inj (Finset.mem_filter.mp hab).2
            exact Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
          calc #((Rev σ').filter fun r ↦ (r.1.1, r.2.1) = (u, v))
              ≤ #((Finset.univ.filter fun x : HalfEdge d ↦ x.1 = u) ×ˢ
                  (Finset.univ.filter fun y : HalfEdge d ↦ y.1 = v)) := Finset.card_le_card hsub
            _ = d u * d v := by rw [Finset.card_product, card_halfEdge_fst_eq, card_halfEdge_fst_eq]
            _ ≤ Δ ^ 2 := by
                rw [sq]; exact Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ u))
                  (Finset.le_sup (Finset.mem_univ v))
      _ = #M' * Δ ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * p * Δ ^ 2 := by rw [hM'card]
  exact hA_ge.trans (hAB.trans hB_le)

/-- **Stage 1 switching upper bound (`l → l - 1`, `p = 0, t = 0`)**: for `1 ≤ l` and `1 ≤ Δ`,
`#(C(l, 0, 0)) * (2 * l * (L - (2 * l + 6 * Δ ^ 2))) ≤ #(C(l - 1, 0, 0)) * L₂`. -/
theorem card_pairingClass_loop_mul_le (d : V → ℕ) (l : ℕ)
    (hl : 1 ≤ l) (hΔ : 1 ≤ Finset.univ.sup d) :
    #(pairingClass d l 0 0) *
        (2 * l * ((∑ w : V, d w) - (2 * l + 6 * (Finset.univ.sup d) ^ 2))) ≤
      #(pairingClass d (l - 1) 0 0) * degFactorialTwo d := by
  set L := ∑ w : V, d w
  set Δ := Finset.univ.sup d
  let C₁ := pairingClass d l 0 0
  let C₀ := pairingClass d (l - 1) 0 0
  let Fwd (σ : Equiv.Perm (HalfEdge d)) :=
    Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦
      (σ q.1).1 = q.1.1 ∧ IsCleanPartner σ q.1.1 (σ q.1).1 q.2
  let A := C₁.sigma Fwd
  let Same := Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦ q.1.1 = q.2.1 ∧ q.1 ≠ q.2
  let B := C₀ ×ˢ Same
  have hAB : #A ≤ #B := by
    refine Finset.card_le_card_of_injOn
      (fun r ↦ (switchPairing r.1 (r.1 r.2.1) r.2.2, (r.2.1, r.1 r.2.1))) ?_ ?_
    · intro ⟨σ, a, x⟩ hr
      simp only [A, C₁, Fwd, mem_pairingClass, Finset.mem_coe, Finset.mem_sigma,
        Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases hr with ⟨⟨hσ, hlc, hpc, htc⟩, haloop, hclean⟩
      set b := σ a
      have hcnt := (switchPairing_counts_of_clean hσ rfl rfl hclean.1
        hclean.2.2.1.symm hclean.2.2.2.2.1.symm hclean.2.2.2.1.symm hclean.2.2.2.2.2.1.symm
        hclean.2.1 hclean.2.2.2.2.2.2.1 hclean.2.2.2.2.2.2.2).1 haloop.symm
      simp only [B, C₀, Same, Finset.mem_coe, Finset.mem_product, mem_pairingClass,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨isPairing_switchPairing hσ b x, by omega, by omega, by omega⟩,
        haloop.symm, (hσ.apply_ne a).symm⟩
    · intro ⟨σ₁, a₁, x₁⟩ hr₁ ⟨σ₂, a₂, x₂⟩ hr₂ hEq
      rcases Prod.mk.inj hEq with ⟨hσeq, hpeq⟩
      rcases Prod.mk.inj hpeq with ⟨rfl, hbeq⟩
      simp only [A, C₁, Fwd, mem_pairingClass, Finset.mem_coe, Finset.mem_sigma,
        Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      have hx₁ : switchPairing σ₁ (σ₁ a₁) x₁ a₁ = x₁ :=
        switchPairing_apply_fst rfl (hr₁.1.1.apply_ne a₁).symm
          (fun h ↦ hr₁.2.2.2.2.1 (congrArg Sigma.fst h.symm))
      have hx₂ : switchPairing σ₂ (σ₂ a₁) x₂ a₁ = x₂ :=
        switchPairing_apply_fst rfl (hr₂.1.1.apply_ne a₁).symm
          (fun h ↦ hr₂.2.2.2.2.1 (congrArg Sigma.fst h.symm))
      have hxeq : x₁ = x₂ := by rw [← hx₁, ← hx₂, hσeq]
      subst hxeq
      have hσ : σ₁ = σ₂ := by
        rw [← switchPairing_involution σ₁ (σ₁ a₁) x₁, hσeq, ← hbeq,
          switchPairing_involution σ₂ (σ₁ a₁) x₁]
      subst hσ; rfl
  have hA_ge : #C₁ * (2 * l * (L - (2 * l + 6 * Δ ^ 2))) ≤ #A := by
    rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun σ hσ ↦ ?_
    rcases mem_pairingClass.mp hσ with ⟨hσp, hlc, hpc, htc⟩
    let Lset := Finset.univ.filter fun a : HalfEdge d ↦ (σ a).1 = a.1
    have hLcard : #Lset = 2 * l := by rw [← hlc]; exact (two_mul_loopCount hσp).symm
    have hFwd_eq : #(Fwd σ) = ∑ a ∈ Lset,
        #(Finset.univ.filter fun x : HalfEdge d ↦ IsCleanPartner σ a.1 (σ a).1 x) := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun q _ ↦ ⟨q.1, q.2⟩)
        (fun q hq ↦ by
          simp only [Fwd, Lset, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sigma] at hq ⊢
          exact hq)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Sigma.mk.inj_iff.mp h).1
          (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
        (fun ⟨a, x⟩ hs ↦ by
          simp only [Fwd, Lset, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
            true_and] at hs ⊢
          exact ⟨(a, x), hs, rfl⟩)
    rw [hFwd_eq, ← hLcard, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hcl := card_isCleanPartner_ge hσp hΔ a.1 (σ a).1
    rw [hlc, hpc, htc] at hcl
    simp only [mul_zero, add_zero] at hcl
    rw [hLcard]
    exact hcl
  have hB_eq : #B = #C₀ * degFactorialTwo d := by
    rw [Finset.card_product, degFactorialTwo_eq_card_sameVertex d]
  exact hA_ge.trans (hAB.trans hB_eq.le)

/-- **Stage 1 switching lower bound (`l → l - 1`, `p = 0, t = 0`)**: for `1 ≤ l`,
`#(C(l - 1, 0, 0)) * (L₂ - 4 * (l - 1) * Δ) ≤`
`#(C(l, 0, 0)) * (2 * l * L) + #(C(l, 1, 0)) * (8 * l)`.
Non-loop ordered same-vertex pairs `(a, b)` in `C(l - 1, 0, 0)` switch injectively into `C(l, 0, 0)`
when `(σ' a).1` and `(σ' b).1` are non-adjacent, and into `C(l, 1, 0)` (with at most `8 * l`
preimages per target) when they are adjacent. -/
theorem card_pairingClass_loop_mul_ge (d : V → ℕ) (l : ℕ) (hl : 1 ≤ l) :
    #(pairingClass d (l - 1) 0 0) *
        (degFactorialTwo d - 4 * (l - 1) * Finset.univ.sup d) ≤
      #(pairingClass d l 0 0) * (2 * l * ∑ w : V, d w) +
        #(pairingClass d l 1 0) * (8 * l) := by
  set L := ∑ w : V, d w
  set Δ := Finset.univ.sup d
  let C₀ := pairingClass d (l - 1) 0 0
  let C₁ := pairingClass d l 0 0
  let C₂ := pairingClass d l 1 0
  let Rev (σ' : Equiv.Perm (HalfEdge d)) :=
    Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦
      q.1.1 = q.2.1 ∧ q.1 ≠ q.2 ∧ (σ' q.1).1 ≠ q.1.1 ∧ (σ' q.2).1 ≠ q.2.1
  let A := C₀.sigma Rev
  let T₁ := C₁.sigma fun σ ↦
    (Finset.univ.filter fun a : HalfEdge d ↦ (σ a).1 = a.1) ×ˢ (Finset.univ : Finset (HalfEdge d))
  let T₂ := C₂.sigma fun σ ↦
    (Finset.univ.filter fun a : HalfEdge d ↦ (σ a).1 = a.1) ×ˢ
    (Finset.univ.filter fun x : HalfEdge d ↦ (σ x).1 ≠ x.1 ∧ 2 ≤ edgeMult σ x.1 (σ x).1)
  have hA_ge : #C₀ * (degFactorialTwo d - 4 * (l - 1) * Δ) ≤ #A := by
    rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun σ' hσ' ↦ ?_
    rcases mem_pairingClass.mp hσ' with ⟨hσ'p, hlc', _, _⟩
    let Same := Finset.univ.filter fun q : HalfEdge d × HalfEdge d ↦ q.1.1 = q.2.1 ∧ q.1 ≠ q.2
    let Bad₁ := Same.filter fun q ↦ (σ' q.1).1 = q.1.1
    let Bad₂ := Same.filter fun q ↦ (σ' q.2).1 = q.2.1
    have hcov : Same ⊆ Rev σ' ∪ (Bad₁ ∪ Bad₂) := by
      intro q hq
      have hq' := (Finset.mem_filter.mp hq).2
      by_cases h1 : (σ' q.1).1 = q.1.1
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h1⟩))
      · by_cases h2 : (σ' q.2).1 = q.2.1
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h2⟩))
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'.1, hq'.2, h1, h2⟩)
    have hBad1 : #Bad₁ ≤ 2 * (l - 1) * Δ := by
      let Lset := Finset.univ.filter fun a : HalfEdge d ↦ (σ' a).1 = a.1
      have hLcard : #Lset = 2 * (l - 1) := by rw [← hlc']; exact (two_mul_loopCount hσ'p).symm
      have hmaps : Set.MapsTo Prod.fst (Bad₁ : Set (HalfEdge d × HalfEdge d))
          (Lset : Set (HalfEdge d)) := fun q hq ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ a ∈ Lset, #(Bad₁.filter fun q ↦ q.1 = a)
          ≤ ∑ _a ∈ Lset, Δ := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have hle : #(Bad₁.filter fun q ↦ q.1 = a) ≤
                #(Finset.univ.filter fun b : HalfEdge d ↦ b.1 = a.1) :=
              Finset.card_le_card_of_injOn Prod.snd
                (fun q hq ↦ by
                  simp only [Bad₁, Same, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
                    true_and] at hq ⊢
                  exact hq.1.1.1.symm.trans (congrArg Sigma.fst hq.2))
                (fun q₁ h₁ q₂ h₂ hEq ↦ Prod.ext
                  ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hEq)
            exact hle.trans
              ((card_halfEdge_fst_eq a.1).le.trans (Finset.le_sup (Finset.mem_univ _)))
        _ = #Lset * Δ := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * (l - 1) * Δ := by rw [hLcard]
    have hBad2 : #Bad₂ = #Bad₁ :=
      Finset.card_bij (fun q _ ↦ (q.2, q.1))
        (fun q hq ↦ by
          simp only [Bad₁, Bad₂, Same, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact ⟨⟨hq.1.1.symm, hq.1.2.symm⟩, hq.2⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
        (fun ⟨a, b⟩ hq ↦ ⟨(b, a), by
          simp only [Bad₁, Bad₂, Same, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact ⟨⟨hq.1.1.symm, hq.1.2.symm⟩, hq.2⟩, rfl⟩)
    have htot := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hbu := Finset.card_union_le Bad₁ Bad₂
    have hSame : #Same = degFactorialTwo d := (degFactorialTwo_eq_card_sameVertex d).symm
    have h4 : 2 * (2 * (l - 1) * Δ) = 4 * (l - 1) * Δ := by ring
    omega
  -- Map `A` injectively into `T₁ ∪ T₂`
  have hAT : #A ≤ #(T₁ ∪ T₂) := by
    refine Finset.card_le_card_of_injOn
      (fun r ↦ ⟨switchPairing r.1 (r.1 r.2.1) r.2.2, (r.2.1, r.1 r.2.1)⟩) ?_ ?_
    · intro ⟨σ', a, b⟩ hr
      simp only [A, C₀, Rev, mem_pairingClass, Finset.mem_coe, Finset.mem_sigma,
        Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases hr with ⟨⟨hσ', hlc', hpc', htc'⟩, hab_v, hab_ne, hax_v, hby_v⟩
      set x := σ' a
      set y := σ' b
      set σ := switchPairing σ' x b
      have hσ : IsPairing σ := isPairing_switchPairing hσ' x b
      have h2m' := two_mul_multiPairCount hσ'
      have hle1 : ∀ u v : V, u ≠ v → edgeMult σ' u v ≤ 1 := fun u v huv ↦ by
        by_contra hge
        have hpos : 0 < orderedMultiPairCount σ' :=
          Finset.card_pos.mpr ⟨(u, v),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, Nat.lt_of_not_ge hge⟩⟩
        omega
      have hxy_v : x.1 ≠ y.1 := by
        intro hxy
        have hge2 : 2 ≤ edgeMult σ' a.1 x.1 := by
          rw [edgeMult_eq_card_halfEdge]
          exact Finset.one_lt_card.mpr ⟨a, by simp [x], b, by simp [hab_v.symm, y, hxy], hab_ne⟩
        have hle := hle1 a.1 x.1 hax_v.symm
        omega
      have hbx_v : b.1 ≠ x.1 := hab_v ▸ hax_v.symm
      have hay_v : a.1 ≠ y.1 := hab_v.symm ▸ hby_v.symm
      have hax_ne : a ≠ x := fun h ↦ hax_v (congrArg Sigma.fst h.symm)
      have hay_ne : a ≠ y := fun h ↦ hay_v (congrArg Sigma.fst h)
      have hbx_ne : b ≠ x := fun h ↦ hbx_v (congrArg Sigma.fst h)
      have hby_ne : b ≠ y := fun h ↦ hby_v (congrArg Sigma.fst h.symm)
      have hxy_ne : x ≠ y := fun h ↦ hxy_v (congrArg Sigma.fst h)
      have hσa : σ a = b := switchPairing_apply_fst rfl hax_ne hab_ne
      have hσx : σ x = y :=
        switchPairing_apply_thd (σ := σ') (b := x) (x := b) (y := y)
          rfl hxy_ne.symm hby_ne.symm
      have hloop_eq : loopCount σ = l := by
        have hlh : loopHalfEdgeCount σ + (if a.1 = x.1 then 2 else 0) +
            (if b.1 = y.1 then 2 else 0) =
            loopHalfEdgeCount σ' + (if a.1 = b.1 then 2 else 0) +
            (if x.1 = y.1 then 2 else 0) :=
          loopHalfEdgeCount_switchPairing hσ' (a := a) (b := x) (x := b) (y := y)
            rfl rfl hab_ne hay_ne hbx_ne.symm hxy_ne
        have h2l := two_mul_loopCount hσ
        have h2l' := two_mul_loopCount hσ'
        have hab_ite : (if a.1 = b.1 then 2 else 0) = 2 := ite_eq_left hab_v
        rw [hab_ite] at hlh
        simp only [hax_v.symm, hby_v.symm, hxy_v, ↓reduceIte] at hlh
        omega
      -- Multiplicity update for every `u ≠ v`:
      have hmult_upd : ∀ u v : V, u ≠ v →
          (((u = x.1 ∧ v = y.1) ∨ (u = y.1 ∧ v = x.1)) → edgeMult σ u v = edgeMult σ' u v + 1) ∧
          (¬ ((u = x.1 ∧ v = y.1) ∨ (u = y.1 ∧ v = x.1)) → edgeMult σ u v ≤ edgeMult σ' u v) := by
        intro u v huv
        have heq : edgeMult σ u v +
            (if a.1 = u ∧ x.1 = v then 1 else 0) + (if x.1 = u ∧ a.1 = v then 1 else 0) +
            (if b.1 = u ∧ y.1 = v then 1 else 0) + (if y.1 = u ∧ b.1 = v then 1 else 0) =
            edgeMult σ' u v +
            (if a.1 = u ∧ b.1 = v then 1 else 0) + (if b.1 = u ∧ a.1 = v then 1 else 0) +
            (if x.1 = u ∧ y.1 = v then 1 else 0) + (if y.1 = u ∧ x.1 = v then 1 else 0) :=
          edgeMult_switchPairing_eq_add_sub hσ' (a := a) (b := x) (x := b) (y := y)
            rfl rfl hab_ne hay_ne hbx_ne.symm hxy_ne u v
        have h0 : (if a.1 = u ∧ b.1 = v then 1 else 0) = 0 :=
          ite_eq_right fun ⟨h1, h2⟩ ↦ huv (h1.symm.trans (hab_v.trans h2))
        have h0' : (if b.1 = u ∧ a.1 = v then 1 else 0) = 0 :=
          ite_eq_right fun ⟨h1, h2⟩ ↦ huv (h1.symm.trans (hab_v.symm.trans h2))
        rw [h0, h0'] at heq
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · simp only [true_and, hbx_v, hay_v, hax_v.symm, hby_v.symm, hxy_v, hxy_v.symm,
              false_and, and_false, ↓reduceIte] at heq
            omega
          · simp only [true_and, hbx_v, hay_v, hax_v.symm, hby_v.symm, hxy_v, hxy_v.symm,
              false_and, and_false, ↓reduceIte] at heq
            omega
        · intro hnotxy
          have h1 : ¬ (x.1 = u ∧ y.1 = v) := fun h ↦ hnotxy (Or.inl ⟨h.1.symm, h.2.symm⟩)
          have h2 : ¬ (y.1 = u ∧ x.1 = v) := fun h ↦ hnotxy (Or.inr ⟨h.1.symm, h.2.symm⟩)
          simp only [h1, h2, ↓reduceIte] at heq
          omega
      have hm_le1 : edgeMult σ' x.1 y.1 ≤ 1 := hle1 x.1 y.1 hxy_v
      have ht0 : excessMultiCount σ = 0 := by
        have h2t := two_mul_excessMultiCount hσ
        have hord : orderedExcessMultiCount σ = 0 := by
          rw [orderedExcessMultiCount_def]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have huv : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
          have hle2 : edgeMult σ p.1 p.2 ≤ 2 := by
            by_cases hxy : (p.1 = x.1 ∧ p.2 = y.1) ∨ (p.1 = y.1 ∧ p.2 = x.1)
            · have hinc := (hmult_upd p.1 p.2 huv).1 hxy
              have hle' := hle1 p.1 p.2 huv
              omega
            · have hdec := (hmult_upd p.1 p.2 huv).2 hxy
              have hle' := hle1 p.1 p.2 huv
              omega
          exact Nat.sub_eq_zero_of_le hle2
        omega
      have h2m := two_mul_multiPairCount hσ
      by_cases hm0 : edgeMult σ' x.1 y.1 = 0
      · -- Case `m = 0`: `σ ∈ C₁`
        have hmσ : multiPairCount σ = 0 := by
          have hord : orderedMultiPairCount σ = 0 := by
            rw [orderedMultiPairCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro ⟨u, v⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            by_cases hxy : (u = x.1 ∧ v = y.1) ∨ (u = y.1 ∧ v = x.1)
            · have hinc := (hmult_upd u v hp.1).1 hxy
              have hm0' : edgeMult σ' u v = 0 := by
                rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hm0
                · exact (edgeMult_comm hσ' y.1 x.1).trans hm0
              omega
            · have hdec := (hmult_upd u v hp.1).2 hxy
              have hle' := hle1 u v hp.1
              omega
          omega
        refine Finset.mem_coe.mpr (Finset.mem_union_left _ ?_)
        simp only [T₁, C₁, Finset.mem_sigma, mem_pairingClass, Finset.mem_product,
          Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact ⟨⟨hσ, hloop_eq, hmσ, ht0⟩, by rw [hσa]; exact hab_v.symm⟩
      · -- Case `m = 1`: `σ ∈ C₂`
        have hm1 : edgeMult σ' x.1 y.1 = 1 := by omega
        have hmσ : multiPairCount σ = 1 := by
          have hord : orderedMultiPairCount σ = 2 := by
            rw [orderedMultiPairCount_def]
            have hset : (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ 2 ≤ edgeMult σ p.1 p.2) =
                {(x.1, y.1), (y.1, x.1)} := by
              ext ⟨u, v⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨huv, hge2⟩
                by_contra hnot
                have hdec := (hmult_upd u v huv).2 hnot
                have hle' := hle1 u v huv
                omega
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · have hinc := (hmult_upd x.1 y.1 hxy_v).1 (Or.inl ⟨rfl, rfl⟩)
                  exact ⟨hxy_v, by omega⟩
                · have hinc := (hmult_upd y.1 x.1 hxy_v.symm).1 (Or.inr ⟨rfl, rfl⟩)
                  have hm1' : edgeMult σ' y.1 x.1 = 1 := (edgeMult_comm hσ' y.1 x.1).trans hm1
                  exact ⟨hxy_v.symm, by omega⟩
            rw [hset, Finset.card_pair (fun h ↦ hxy_v (Prod.mk.inj h).1)]
          omega
        refine Finset.mem_coe.mpr (Finset.mem_union_right _ ?_)
        simp only [T₂, C₂, Finset.mem_sigma, mem_pairingClass, Finset.mem_product,
          Finset.mem_filter, Finset.mem_univ, true_and]
        have hinc : edgeMult σ x.1 y.1 = 2 := by
          have := (hmult_upd x.1 y.1 hxy_v).1 (Or.inl ⟨rfl, rfl⟩); omega
        refine ⟨⟨hσ, hloop_eq, hmσ, ht0⟩, by rw [hσa]; exact hab_v.symm,
          by change (σ x).1 ≠ x.1; rw [hσx]; exact hxy_v.symm,
          by change 2 ≤ edgeMult σ x.1 (σ x).1; rw [hσx, hinc]⟩
    · intro ⟨σ₁, a₁, b₁⟩ hr₁ ⟨σ₂, a₂, b₂⟩ hr₂ hEq
      have hσeq : switchPairing σ₁ (σ₁ a₁) b₁ = switchPairing σ₂ (σ₂ a₂) b₂ :=
        (Sigma.mk.inj_iff.mp hEq).1
      have hpeq : (a₁, σ₁ a₁) = (a₂, σ₂ a₂) := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      rcases Prod.mk.inj hpeq with ⟨rfl, hxeq⟩
      simp only [A, C₀, Rev, mem_pairingClass, Finset.mem_coe, Finset.mem_sigma,
        Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      have hb₁ : switchPairing σ₁ (σ₁ a₁) b₁ a₁ = b₁ :=
        switchPairing_apply_fst rfl (hr₁.1.1.apply_ne a₁).symm hr₁.2.2.1
      have hb₂ : switchPairing σ₂ (σ₂ a₁) b₂ a₁ = b₂ :=
        switchPairing_apply_fst rfl (hr₂.1.1.apply_ne a₁).symm hr₂.2.2.1
      have hbeq : b₁ = b₂ := by rw [← hb₁, ← hb₂, hσeq]
      subst hbeq
      have hσ : σ₁ = σ₂ := by
        rw [← switchPairing_involution σ₁ (σ₁ a₁) b₁, hσeq, ← hxeq,
          switchPairing_involution σ₂ (σ₁ a₁) b₁]
      subst hσ; rfl
  have hT1 : #T₁ = #C₁ * (2 * l * L) := by
    rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rcases mem_pairingClass.mp hσ with ⟨hσp, hlc, _, _⟩
    have hLcard : #(Finset.univ.filter fun a : HalfEdge d ↦ (σ a).1 = a.1) = 2 * l := by
      rw [← hlc]; exact (two_mul_loopCount hσp).symm
    rw [Finset.card_product, Finset.card_univ, card_halfEdge, hLcard]
  have hT2 : #T₂ = #C₂ * (8 * l) := by
    rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rcases mem_pairingClass.mp hσ with ⟨hσp, hlc, hpc, htc⟩
    rw [Finset.card_product, card_halfEdge_multi_eq hσp, hpc, htc]
    have hLcard : #(Finset.univ.filter fun a : HalfEdge d ↦ (σ a).1 = a.1) = 2 * l := by
      rw [← hlc]; exact (two_mul_loopCount hσp).symm
    rw [hLcard]
    ring
  calc #C₀ * (degFactorialTwo d - 4 * (l - 1) * Δ)
      ≤ #A := hA_ge
    _ ≤ #(T₁ ∪ T₂) := hAT
    _ ≤ #T₁ + #T₂ := Finset.card_union_le T₁ T₂
    _ = #C₁ * (2 * l * L) + #C₂ * (8 * l) := by rw [hT1, hT2]

end Stage3AndStage1

end SimpleGraph
