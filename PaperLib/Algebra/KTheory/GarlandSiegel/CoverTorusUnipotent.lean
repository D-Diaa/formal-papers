/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.CoverTorusSymbol

/-!
# Upper Unitriangular Filtration, Diagonal Torus Kernel, and Monomial Conjugation

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`PaperLib.Algebra.KTheory.GarlandSiegel.CoverTorusSymbol`, the unitriangular,
torus, and monomial subgroup foundations in `CentralCover (SL_N(K)) α` (`5 ≤ N`):

1. **Upper Unitriangular Distance Filtration (`upperSub`, `LevelTri`, `upper_ker_one`)**:
   filters `upperSub hN 1` by off-diagonal distance `d ≥ 1`, proves normality of
   `upperSub hN (d + 1)` under `upperSub hN 1`, and uses level-`d` row products to establish
   `upper_ker_one` (`∀ u ∈ upperSub hN 1, u.base = 1 → u = 1`).
2. **Diagonal Torus Kernel (`torusSub`, `torus_ker_one`)**:
   expresses elements of `torusSub hN` as zero-anchored diagonal products when `coverSym = 0`,
   deducing `torus_ker_one` (`∀ t ∈ torusSub hN, t.base = 1 → t = 1`).
3. **Monomial Matrix Conjugation (`MonoFor`, `mono_conj_gen`) and `weyl_norm_torus`**:
   proves that every central-cover element with `σ`-monomial base conjugates `liftGen hpq r` into
   `liftGen (σ.injective.ne hpq) r'`, and proves Weyl normalization of `torusSub hN`.
-/

public noncomputable section

open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CoverTorusSymbol
open scoped BigOperators commutatorElement

namespace PaperLib.Algebra.KTheory.GarlandSiegel.CoverTorusUnipotent

universe u

/-! ### 1. Symmetric Closure Helpers and Upper Unitriangular Distance Filtration -/

private theorem fin_ne {N : ℕ} {i j : Fin N} (h : i.1 ≠ j.1) : i ≠ j :=
  fun heq ↦ h (congrArg Fin.val heq)

/-- Induction principle on `Subgroup.closure S` for an inversion-symmetric generating set `S`
(`\label{prop:gs-ctu-upper}`). -/
theorem closure_symm_ind {G : Type u} [Group G] {S : Set G}
    (hSymm : ∀ s ∈ S, s⁻¹ ∈ S) (P : G → Prop)
    (hOne : P 1) (hGen : ∀ s ∈ S, P s) (hMul : ∀ x y : G, P x → P y → P (x * y)) :
    ∀ z ∈ Subgroup.closure S, P z := by
  let H : Subgroup G :=
    { carrier := {z | P z ∧ P z⁻¹}
      one_mem' := ⟨hOne, by rw [inv_one]; exact hOne⟩
      mul_mem' := fun {x y} hx hy ↦ ⟨hMul x y hx.1 hy.1, by
        rw [mul_inv_rev]
        exact hMul y⁻¹ x⁻¹ hy.2 hx.2⟩
      inv_mem' := fun {x} hx ↦ ⟨hx.2, by rw [inv_inv]; exact hx.1⟩ }
  have hle : Subgroup.closure S ≤ H :=
    (Subgroup.closure_le H).mpr fun s hs ↦ ⟨hGen s hs, hGen s⁻¹ (hSymm s hs)⟩
  exact fun z hz ↦ (hle hz).1

/-- Left-action orbit invariance on `Subgroup.closure S` for an inversion-symmetric set `S`
(`\label{prop:gs-ctu-upper}`). -/
theorem closure_left_act {G : Type u} [Group G] {S C : Set G}
    (hSymm : ∀ s ∈ S, s⁻¹ ∈ S) (hOne : (1 : G) ∈ C)
    (hAct : ∀ s ∈ S, ∀ y ∈ C, s * y ∈ C) :
    ∀ z ∈ Subgroup.closure S, z ∈ C := by
  let H : Subgroup G :=
    { carrier := {z | ∀ y ∈ C, z * y ∈ C ∧ z⁻¹ * y ∈ C}
      one_mem' := fun y hy ↦ by
        rw [one_mul, inv_one, one_mul]
        exact ⟨hy, hy⟩
      mul_mem' := fun {x w} hx hw y hy ↦ ⟨by
        rw [mul_assoc]
        exact (hx (w * y) (hw y hy).1).1, by
        rw [mul_inv_rev, mul_assoc]
        exact (hw (x⁻¹ * y) (hx y hy).2).2⟩
      inv_mem' := fun {x} hx y hy ↦ ⟨(hx y hy).2, by rw [inv_inv]; exact (hx y hy).1⟩ }
  have hle : Subgroup.closure S ≤ H :=
    (Subgroup.closure_le H).mpr fun s hs y hy ↦ ⟨hAct s hs y hy, hAct s⁻¹ (hSymm s hs) y hy⟩
  intro z hz
  have hzC := (hle hz 1 hOne).1
  simpa using hzC

/-- Right-action orbit invariance on `Subgroup.closure S` for an inversion-symmetric set `S`
(`\label{prop:gs-ctu-upper}`). -/
theorem closure_right_act {G : Type u} [Group G] {S C : Set G}
    (hSymm : ∀ s ∈ S, s⁻¹ ∈ S) (hOne : (1 : G) ∈ C)
    (hAct : ∀ s ∈ S, ∀ y ∈ C, y * s ∈ C) :
    ∀ z ∈ Subgroup.closure S, z ∈ C := by
  let H : Subgroup G :=
    { carrier := {z | ∀ y ∈ C, y * z ∈ C ∧ y * z⁻¹ ∈ C}
      one_mem' := fun y hy ↦ by
        rw [mul_one, inv_one, mul_one]
        exact ⟨hy, hy⟩
      mul_mem' := fun {x w} hx hw y hy ↦ ⟨by
        rw [← mul_assoc]
        exact (hw (y * x) (hx y hy).1).1, by
        rw [mul_inv_rev, ← mul_assoc]
        exact (hx (y * w⁻¹) (hw y hy).2).2⟩
      inv_mem' := fun {x} hx y hy ↦ ⟨(hx y hy).2, by rw [inv_inv]; exact (hx y hy).1⟩ }
  have hle : Subgroup.closure S ≤ H :=
    (Subgroup.closure_le H).mpr fun s hs y hy ↦ ⟨hAct s hs y hy, hAct s⁻¹ (hSymm s hs) y hy⟩
  intro z hz
  have hzC := (hle hz 1 hOne).1
  simpa using hzC

/-- Upper unitriangular central-cover subgroup at off-diagonal distance `≥ d`
(`\label{def:gs-ctu-groups}`). -/
@[expose]
def upperSub {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (d : ℕ) :
    Subgroup (CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α) :=
  Subgroup.closure
    {z | ∃ (i j : Fin N) (hij : i ≠ j) (r : K),
      i.1 + d ≤ j.1 ∧ z = liftGen hN (α := α) hij r}

/-- Symmetry under inversion of the level-`d` upper unitriangular generating set
(`\label{prop:gs-ctu-upper}`). -/
theorem upperGen_symm {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)] (d : ℕ) :
    ∀ s ∈ {z : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α |
        ∃ (i j : Fin N) (hij : i ≠ j) (r : K), i.1 + d ≤ j.1 ∧ z = liftGen hN (α := α) hij r},
      s⁻¹ ∈ {z | ∃ (i j : Fin N) (hij : i ≠ j) (r : K),
        i.1 + d ≤ j.1 ∧ z = liftGen hN (α := α) hij r} := by
  rintro _ ⟨i, j, hij, r, hd, rfl⟩
  exact ⟨i, j, hij, -r, hd, liftGen_inv hN hij r⟩

/-- Antitone inclusion `upperSub hN e ≤ upperSub hN d` for `d ≤ e`
(`\label{prop:gs-ctu-upper}`). -/
theorem upperSub_mono {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {d e : ℕ} (hde : d ≤ e) :
    upperSub hN (α := α) e ≤ upperSub hN (α := α) d := by
  refine Subgroup.closure_mono ?_
  rintro _ ⟨i, j, hij, r, he, rfl⟩
  exact ⟨i, j, hij, r, by omega, rfl⟩

private theorem upperSub_bot {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)] :
    upperSub hN (α := α) N = ⊥ := by
  rw [eq_bot_iff]
  refine (Subgroup.closure_le (⊥ : Subgroup _)).mpr ?_
  rintro _ ⟨i, j, _, _, hd, _⟩
  exact False.elim (by omega)

/-- Predicate that `A` is unitriangular with off-diagonal entries vanishing for `j < i + d`
(`\label{def:gs-ctu-groups}`). -/
@[expose]
def LevelTri {N : ℕ} {K : Type u} [Field K] (d : ℕ)
    (A : Matrix (Fin N) (Fin N) K) : Prop :=
  (∀ i : Fin N, A i i = 1) ∧ ∀ i j : Fin N, i ≠ j → j.1 < i.1 + d → A i j = 0

/-- The identity matrix satisfies `LevelTri d` (`\label{prop:gs-ctu-upper}`). -/
@[simp]
theorem levelTri_one {N : ℕ} {K : Type u} [Field K] (d : ℕ) :
    LevelTri d (1 : Matrix (Fin N) (Fin N) K) :=
  ⟨fun _ ↦ Matrix.one_apply_eq _, fun _ _ hij _ ↦ Matrix.one_apply_ne hij⟩

/-- Multiplicative closure of `LevelTri d` for `1 ≤ d` (`\label{prop:gs-ctu-upper}`). -/
theorem levelTri_mul {N : ℕ} {K : Type u} [Field K] {d : ℕ} (hd : 1 ≤ d)
    {A B : Matrix (Fin N) (Fin N) K} (hA : LevelTri d A) (hB : LevelTri d B) :
    LevelTri d (A * B) := by
  refine ⟨fun i ↦ ?_, fun i j hij hlt ↦ ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.1 i, hB.1 i, one_mul]
    · intro m _ hmi
      by_cases him : m.1 < i.1 + d
      · rw [hA.2 i m hmi.symm him, zero_mul]
      · have hmi_lt : i.1 < m.1 + d := by omega
        rw [hB.2 m i hmi hmi_lt, mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmi : m = i
    · subst hmi
      rw [hA.1 m, hB.2 m j hij hlt, one_mul]
    · by_cases hmj : m = j
      · subst hmj
        rw [hA.2 i m hij hlt, zero_mul]
      · by_cases him : m.1 < i.1 + d
        · rw [hA.2 i m (Ne.symm hmi) him, zero_mul]
        · have hmj_lt : j.1 < m.1 + d := by omega
          rw [hB.2 m j hmj hmj_lt, mul_zero]

/-- Base matrices of `upperSub hN d` (`1 ≤ d`) satisfy `LevelTri d`
(`\label{prop:gs-ctu-upper}`). -/
theorem levelTri_upper {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {d : ℕ} (hd : 1 ≤ d) {u : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (hu : u ∈ upperSub hN (α := α) d) :
    LevelTri d u.base.1 := by
  refine closure_symm_ind (upperGen_symm hN d) (fun z ↦ LevelTri d z.base.1) (levelTri_one d) ?_
    (fun x y hx hy ↦ by
      change LevelTri d ((x.base * y.base : Matrix.SpecialLinearGroup (Fin N) K) :
        Matrix (Fin N) (Fin N) K)
      rw [Matrix.SpecialLinearGroup.coe_mul]
      exact levelTri_mul hd hx hy) u hu
  rintro _ ⟨i, j, hij, r, hdist, rfl⟩
  rw [liftGen_base, slTransvec_coe, Matrix.transvection]
  refine ⟨fun m ↦ ?_, fun p q hpq hlt ↦ ?_⟩
  · by_cases him : i = m
    · subst him
      simp [hij.symm]
    · simp [him]
  · rw [Matrix.add_apply, Matrix.one_apply_ne hpq, zero_add]
    by_cases hp : i = p
    · subst hp
      have hqj : j ≠ q := fin_ne (by omega)
      simp [hqj]
    · simp [hp]

private theorem conj_mem_upper {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {d : ℕ} (hd : 1 ≤ d)
    {u v : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (hu : u ∈ upperSub hN (α := α) 1) (hv : v ∈ upperSub hN (α := α) (d + 1)) :
    u * v * u⁻¹ ∈ upperSub hN (α := α) (d + 1) := by
  have hgen_conj : ∀ {a b : Fin N} (hab : a ≠ b) (r : K), a.1 + 1 ≤ b.1 →
      ∀ w ∈ upperSub hN (α := α) (d + 1),
        liftGen hN (α := α) hab r * w * (liftGen hN (α := α) hab r)⁻¹ ∈
          upperSub hN (α := α) (d + 1) := by
    intro a b hab r hab_le w hw
    let x := liftGen hN (α := α) hab r
    refine closure_symm_ind (upperGen_symm hN (d + 1))
      (fun z ↦ x * z * x⁻¹ ∈ upperSub hN (α := α) (d + 1))
      (by rw [mul_one, mul_inv_cancel]; exact (upperSub hN (d + 1)).one_mem) ?_
      (fun w1 w2 hw1 hw2 ↦ by
        have hmul : x * (w1 * w2) * x⁻¹ = (x * w1 * x⁻¹) * (x * w2 * x⁻¹) := by group
        rw [hmul]
        exact (upperSub hN (d + 1)).mul_mem hw1 hw2) w hw
    rintro _ ⟨p, q, hpq, s, hpq_le, rfl⟩
    let y := liftGen hN (α := α) hpq s
    have hxy : x * y * x⁻¹ = ⁅x, y⁆ * y := by
      rw [commutatorElement_def]
      group
    rw [hxy]
    refine (upperSub hN (d + 1)).mul_mem ?_
      (Subgroup.subset_closure ⟨p, q, hpq, s, hpq_le, rfl⟩)
    by_cases hbp : b = p
    · subst hbp
      have haq : a ≠ q := fin_ne (by omega)
      dsimp [x, y]
      rw [liftGen_chain hN hab hpq haq r s]
      exact Subgroup.subset_closure ⟨a, q, haq, r * s, by omega, rfl⟩
    · by_cases haq : a = q
      · subst haq
        have hpb : p ≠ b := fin_ne (by omega)
        have hinv : ⁅x, y⁆ = ⁅y, x⁆⁻¹ := (commutatorElement_inv y x).symm
        rw [hinv]
        dsimp [x, y]
        rw [liftGen_chain hN hpq hab hpb s r, liftGen_inv]
        exact Subgroup.subset_closure ⟨p, b, hpb, -(s * r), by omega, rfl⟩
      · dsimp [x, y]
        rw [commutatorElement_eq_one_iff_commute.mpr (liftGen_comm hN hab hpq hbp haq r s)]
        exact (upperSub hN (d + 1)).one_mem
  refine (closure_symm_ind (upperGen_symm hN 1)
    (fun z ↦ ∀ w ∈ upperSub hN (α := α) (d + 1), z * w * z⁻¹ ∈ upperSub hN (α := α) (d + 1))
    (fun w hw ↦ by simpa using hw)
    (fun s hs w hw ↦ ?_)
    (fun x y hx hy w hw ↦ ?_) u hu) v hv
  · rcases hs with ⟨a, b, hab, r, hab_le, rfl⟩
    exact hgen_conj hab r hab_le w hw
  · have hassoc : (x * y) * w * (x * y)⁻¹ = x * (y * w * y⁻¹) * x⁻¹ := by group
    rw [hassoc]
    exact hx _ (hy w hw)

private def levelRow {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (d : ℕ) : ℕ → (Fin N → K) → CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α
  | 0, _ => 1
  | m + 1, c =>
      levelRow hN d m c *
        (if h : m + d < N ∧ 1 ≤ d then
          liftGen hN (α := α) (fin_ne (by dsimp; omega) : (⟨m, by omega⟩ : Fin N) ≠ ⟨m + d, h.1⟩)
            (c ⟨m, by omega⟩)
        else 1)

private theorem levelRow_mem {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (d m : ℕ) (c : Fin N → K) :
    levelRow hN (α := α) d m c ∈ upperSub hN (α := α) d := by
  induction m with
  | zero => exact (upperSub hN d).one_mem
  | succ m ih =>
      dsimp [levelRow]
      refine (upperSub hN d).mul_mem ih ?_
      split_ifs with h
      · exact Subgroup.subset_closure ⟨⟨m, by omega⟩, ⟨m + d, h.1⟩, _, _, le_rfl, rfl⟩
      · exact (upperSub hN d).one_mem

private theorem levelRow_congr {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (d m : ℕ) {c c' : Fin N → K} (hcc : ∀ i : Fin N, i.1 < m → c i = c' i) :
    levelRow hN (α := α) d m c = levelRow hN (α := α) d m c' := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp [levelRow]
      rw [ih fun i hi ↦ hcc i (by omega)]
      split_ifs with h
      · rw [hcc ⟨m, by omega⟩ (by dsimp; omega)]
      · rfl

private theorem levelRow_one {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (d m : ℕ) {c : Fin N → K} (hc : ∀ (i : Fin N), i.1 + d < N → c i = 0) :
    levelRow hN (α := α) d m c = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp [levelRow]
      rw [ih, one_mul]
      split_ifs with h
      · rw [hc ⟨m, by omega⟩ h.1, liftGen_zero]
      · rfl

private theorem push_level_le {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {d : ℕ} (hd : 1 ≤ d) {i j : Fin N} (hij : i ≠ j) (hjd : j.1 = i.1 + d) (r : K) :
    ∀ m : ℕ, m ≤ i.1 → ∀ c : Fin N → K,
      ∃ v ∈ upperSub hN (α := α) (d + 1),
        liftGen hN (α := α) hij r * levelRow hN d m c =
          levelRow hN d m c * liftGen hN (α := α) hij r * v := by
  intro m hmi c
  induction m with
  | zero =>
      refine ⟨1, (upperSub hN (d + 1)).one_mem, ?_⟩
      dsimp [levelRow]
      group
  | succ m ih =>
      obtain ⟨v1, hv1, heq1⟩ := ih (by omega)
      dsimp [levelRow]
      split_ifs with h
      · let im : Fin N := ⟨m, by omega⟩
        let jm : Fin N := ⟨m + d, h.1⟩
        have hne : im ≠ jm := fin_ne (by dsimp [im, jm]; omega)
        let sm := liftGen hN (α := α) hne (c im)
        let g := liftGen hN (α := α) hij r
        have hsm_mem : sm⁻¹ ∈ upperSub hN (α := α) 1 := by
          dsimp [sm]
          rw [liftGen_inv]
          exact Subgroup.subset_closure ⟨im, jm, hne, -(c im), by dsimp [im, jm]; omega, rfl⟩
        have hv1_conj : sm⁻¹ * v1 * sm ∈ upperSub hN (α := α) (d + 1) := by
          have hc := conj_mem_upper hN hd hsm_mem hv1
          simpa using hc
        have hcomm_mem : ⁅sm⁻¹, g⁻¹⁆ ∈ upperSub hN (α := α) (d + 1) := by
          dsimp [sm, g]
          rw [liftGen_inv, liftGen_inv]
          by_cases hjm_i : jm = i
          · have him_j : im ≠ j := fin_ne (by dsimp [im]; omega)
            have hch : ⁅liftGen hN (α := α) hne (-(c im)), liftGen hN (α := α) hij (-r)⁆ =
                liftGen hN (α := α) him_j ((-(c im)) * (-r)) := by
              subst hjm_i
              exact liftGen_chain (α := α) hN hne hij him_j (-(c im)) (-r)
            rw [hch]
            have hdist : im.1 + (d + 1) ≤ j.1 := by
              have hji : jm.1 = i.1 := congrArg Fin.val hjm_i
              dsimp [im, jm] at hji ⊢
              omega
            exact Subgroup.subset_closure ⟨im, j, him_j, _, hdist, rfl⟩
          · have him_j : im ≠ j := fin_ne (by dsimp [im]; omega)
            rw [commutatorElement_eq_one_iff_commute.mpr
              (liftGen_comm hN hne hij hjm_i him_j (-(c im)) (-r))]
            exact (upperSub hN (d + 1)).one_mem
        have hcomm_inv : ⁅g⁻¹, sm⁻¹⁆ ∈ upperSub hN (α := α) (d + 1) := by
          rw [← commutatorElement_inv sm⁻¹ g⁻¹]
          exact (upperSub hN (d + 1)).inv_mem hcomm_mem
        refine ⟨⁅g⁻¹, sm⁻¹⁆ * (sm⁻¹ * v1 * sm),
          (upperSub hN (d + 1)).mul_mem hcomm_inv hv1_conj, ?_⟩
        calc g * (levelRow hN d m c * sm)
            = (g * levelRow hN d m c) * sm := by group
          _ = levelRow hN d m c * g * v1 * sm := by rw [heq1]
          _ = levelRow hN d m c * sm * g * (⁅g⁻¹, sm⁻¹⁆ * (sm⁻¹ * v1 * sm)) := by
                rw [commutatorElement_def]
                group
      · refine ⟨v1, hv1, ?_⟩
        rw [mul_one, heq1]

private theorem push_level_gt {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {d : ℕ} (hd : 1 ≤ d) {i j : Fin N} (hij : i ≠ j) (hjd : j.1 = i.1 + d) (r : K) :
    ∀ m : ℕ, i.1 < m → m ≤ N → ∀ c : Fin N → K,
      ∃ v ∈ upperSub hN (α := α) (d + 1),
        liftGen hN (α := α) hij r * levelRow hN d m c =
          levelRow hN d m (Function.update c i (r + c i)) * v := by
  classical
  intro m him hmN c
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = i.1 + 1 + k := ⟨m - (i.1 + 1), by omega⟩
  induction k with
  | zero =>
      rw [Nat.add_zero]
      obtain ⟨v1, hv1, heq1⟩ := push_level_le (α := α) hN hd hij hjd r i.1 le_rfl c
      let c' := Function.update c i (r + c i)
      have hcongr : levelRow hN (α := α) d i.1 c = levelRow hN d i.1 c' :=
        levelRow_congr hN d i.1 fun p hp ↦ by
          have hne_pi : p ≠ i := fun h ↦ by
            subst h
            omega
          simp [c', Function.update_of_ne hne_pi]
      have hid_lt : i.1 + d < N ∧ 1 ≤ d := ⟨by omega, hd⟩
      have hl_lhs : levelRow hN (α := α) d (i.1 + 1) c =
          levelRow hN d i.1 c * liftGen hN hij (c i) := by
        dsimp [levelRow]
        simp only [hid_lt, and_self, ↓reduceDIte]
        congr 1
        have hi_eq : (⟨i.1, by omega⟩ : Fin N) = i := Fin.ext rfl
        have hj_eq : (⟨i.1 + d, hid_lt.1⟩ : Fin N) = j := Fin.ext hjd.symm
        congr 1
      have hl_rhs : levelRow hN (α := α) d (i.1 + 1) c' =
          levelRow hN d i.1 c' * liftGen hN hij (r + c i) := by
        dsimp [levelRow]
        simp only [hid_lt, and_self, ↓reduceDIte]
        congr 1
        have hi_eq : (⟨i.1, by omega⟩ : Fin N) = i := Fin.ext rfl
        have hj_eq : (⟨i.1 + d, hid_lt.1⟩ : Fin N) = j := Fin.ext hjd.symm
        have hval : c' ⟨i.1, by omega⟩ = r + c i := by
          rw [hi_eq]
          simp [c']
        rw [hval]
        congr 1
      have hsm_mem : (liftGen hN (α := α) hij (c i))⁻¹ ∈ upperSub hN (α := α) 1 := by
        rw [liftGen_inv]
        exact Subgroup.subset_closure ⟨i, j, hij, -(c i), by omega, rfl⟩
      have hv_conj : (liftGen hN (α := α) hij (c i))⁻¹ * v1 * liftGen hN hij (c i) ∈
          upperSub hN (α := α) (d + 1) := by
        have hc := conj_mem_upper hN hd hsm_mem hv1
        simpa using hc
      refine ⟨(liftGen hN (α := α) hij (c i))⁻¹ * v1 * liftGen hN hij (c i), hv_conj, ?_⟩
      change liftGen hN hij r * levelRow hN d (i.1 + 1) c =
        levelRow hN d (i.1 + 1) c' * _
      rw [hl_lhs, hl_rhs, ← mul_assoc, heq1, hcongr, ← liftGen_add hN hij r (c i)]
      group
  | succ k ih =>
      obtain ⟨v1, hv1, heq1⟩ := ih (by omega) (by omega)
      let m0 := i.1 + 1 + k
      have hm0_add : i.1 + 1 + (k + 1) = m0 + 1 := by omega
      rw [hm0_add]
      let c' := Function.update c i (r + c i)
      by_cases h : m0 + d < N ∧ 1 ≤ d
      · let im0 : Fin N := ⟨m0, by omega⟩
        let jm0 : Fin N := ⟨m0 + d, h.1⟩
        have hne : im0 ≠ jm0 := fin_ne (by dsimp [im0, jm0]; omega)
        have hne_i : im0 ≠ i := fin_ne (by dsimp [im0]; omega)
        have hupd : c' im0 = c im0 := Function.update_of_ne hne_i _ _
        let sm0 := liftGen hN (α := α) hne (c im0)
        have hl_c : levelRow hN (α := α) d (m0 + 1) c = levelRow hN d m0 c * sm0 := by
          dsimp [levelRow, sm0, im0, jm0]
          simp only [h, and_self, ↓reduceDIte]
        have hl_c' : levelRow hN (α := α) d (m0 + 1) c' = levelRow hN d m0 c' * sm0 := by
          dsimp [levelRow, sm0, im0, jm0]
          simp only [h, and_self, ↓reduceDIte]
          rw [show c' ⟨m0, by omega⟩ = c ⟨m0, by omega⟩ from hupd]
        have hsm_mem : sm0⁻¹ ∈ upperSub hN (α := α) 1 := by
          dsimp [sm0]
          rw [liftGen_inv]
          exact Subgroup.subset_closure ⟨im0, jm0, hne, -(c im0), by dsimp [im0, jm0]; omega, rfl⟩
        have hv_conj : sm0⁻¹ * v1 * sm0 ∈ upperSub hN (α := α) (d + 1) := by
          have hc := conj_mem_upper hN hd hsm_mem hv1
          simpa using hc
        refine ⟨sm0⁻¹ * v1 * sm0, hv_conj, ?_⟩
        change liftGen hN hij r * levelRow hN d (m0 + 1) c =
          levelRow hN d (m0 + 1) c' * (sm0⁻¹ * v1 * sm0)
        have heq_m0 : liftGen hN (α := α) hij r * levelRow hN d m0 c =
            levelRow hN d m0 c' * v1 := heq1
        rw [hl_c, hl_c', ← mul_assoc, heq_m0]
        group
      · refine ⟨v1, hv1, ?_⟩
        have hl_c : levelRow hN (α := α) d (m0 + 1) c = levelRow hN d m0 c := by
          dsimp [levelRow]
          simp [h]
        have hl_c' : levelRow hN (α := α) d (m0 + 1) c' = levelRow hN d m0 c' := by
          dsimp [levelRow]
          simp [h]
        change liftGen hN hij r * levelRow hN d (m0 + 1) c = levelRow hN d (m0 + 1) c' * v1
        rw [hl_c, hl_c', heq1]

private theorem upper_level_decomp {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {d : ℕ} (hd : 1 ≤ d) {u : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (hu : u ∈ upperSub hN (α := α) d) :
    ∃ (c : Fin N → K) (v : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α),
      v ∈ upperSub hN (α := α) (d + 1) ∧ u = levelRow hN d N c * v := by
  let C : Set (CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α) :=
    {w | ∃ (c : Fin N → K) (v : _), v ∈ upperSub hN (α := α) (d + 1) ∧
      w = levelRow hN d N c * v}
  have hOne : (1 : CentralCover _ α) ∈ C :=
    ⟨fun _ ↦ 0, 1, (upperSub hN (d + 1)).one_mem,
      by rw [levelRow_one hN d N fun _ _ ↦ rfl, mul_one]⟩
  refine closure_left_act (upperGen_symm hN d) hOne ?_ u hu
  rintro _ ⟨i, j, hij, r, hdist, rfl⟩ w ⟨c, v, hv, rfl⟩
  by_cases hgt : i.1 + (d + 1) ≤ j.1
  · have hg_mem : liftGen hN (α := α) hij r ∈ upperSub hN (α := α) (d + 1) :=
      Subgroup.subset_closure ⟨i, j, hij, r, hgt, rfl⟩
    have hl_inv : (levelRow hN (α := α) d N c)⁻¹ ∈ upperSub hN (α := α) 1 :=
      (upperSub hN 1).inv_mem (upperSub_mono hN hd (levelRow_mem hN d N c))
    have hconj : (levelRow hN (α := α) d N c)⁻¹ * liftGen hN hij r * levelRow hN d N c ∈
        upperSub hN (α := α) (d + 1) := by
      have h := conj_mem_upper hN hd hl_inv hg_mem
      simpa using h
    refine ⟨c, (levelRow hN d N c)⁻¹ * liftGen hN hij r * levelRow hN d N c * v,
      (upperSub hN (d + 1)).mul_mem hconj hv, ?_⟩
    group
  · have hjd : j.1 = i.1 + d := by omega
    obtain ⟨v1, hv1, heq1⟩ := push_level_gt (α := α) hN hd hij hjd r N i.2 le_rfl c
    refine ⟨Function.update c i (r + c i), v1 * v, (upperSub hN (d + 1)).mul_mem hv1 hv, ?_⟩
    rw [← mul_assoc, heq1, mul_assoc]

private theorem levelRow_entry {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (c : Fin N → K)
    (i : Fin N) (hid : i.1 + d < N) :
    (levelRow hN (α := α) d m c).base.1 i ⟨i.1 + d, hid⟩ =
      if i.1 < m then c i else 0 := by
  induction m with
  | zero =>
      have hne : i ≠ ⟨i.1 + d, hid⟩ := fin_ne (by dsimp; omega)
      simp only [Nat.not_lt_zero, ↓reduceIte]
      exact Matrix.one_apply_ne hne
  | succ m ih =>
      have htri : LevelTri d (levelRow hN (α := α) d m c).base.1 :=
        levelTri_upper hN hd (levelRow_mem hN d m c)
      dsimp [levelRow]
      by_cases h : m + d < N ∧ 1 ≤ d
      · simp only [h, and_self, ↓reduceDIte]
        have hmul_eq : ((levelRow hN (α := α) d m c *
            liftGen hN (α := α)
              (fin_ne (by dsimp; omega) : (⟨m, by omega⟩ : Fin N) ≠ ⟨m + d, h.1⟩)
              (c ⟨m, by omega⟩)).base.1) =
            (levelRow hN (α := α) d m c).base.1 *
              (1 + Matrix.single ⟨m, by omega⟩ ⟨m + d, h.1⟩ (c ⟨m, by omega⟩)) := by
          change (levelRow hN (α := α) d m c).base.1 *
            (liftGen hN (α := α) _ (c ⟨m, by omega⟩)).base.1 = _
          rw [liftGen_base, slTransvec_coe, Matrix.transvection]
        rw [hmul_eq, mul_add, mul_one, Matrix.add_apply, ih]
        by_cases hlt1 : i.1 < m + 1
        · simp only [hlt1, ↓reduceIte]
          by_cases him : i.1 = m
          · have hi_eq : (⟨m, by omega⟩ : Fin N) = i := Fin.ext him.symm
            have hj_eq : (⟨m + d, h.1⟩ : Fin N) = ⟨i.1 + d, hid⟩ := Fin.ext (by dsimp; omega)
            have hnlt : ¬ i.1 < m := by omega
            have hif0 : (if i.1 < m then c i else 0) = 0 := by simp [hnlt]
            rw [hif0, zero_add, hi_eq, hj_eq, Matrix.mul_apply,
              Finset.sum_eq_single i]
            · simp [htri.1 i]
            · intro q _ hqi
              simp [hqi.symm]
            · intro hi
              exact False.elim (hi (Finset.mem_univ i))
          · have hlt_m : i.1 < m := by omega
            have hif1 : (if i.1 < m then c i else 0) = c i := by simp [hlt_m]
            have hne_col : (⟨m + d, h.1⟩ : Fin N) ≠ ⟨i.1 + d, hid⟩ := fin_ne (by dsimp; omega)
            rw [hif1, Matrix.mul_apply, Finset.sum_eq_zero, add_zero]
            intro q _
            simp [hne_col]
        · have hnlt : ¬ i.1 < m := by omega
          have hne_col : (⟨m + d, h.1⟩ : Fin N) ≠ ⟨i.1 + d, hid⟩ := fin_ne (by dsimp; omega)
          simp only [hlt1, hnlt, ↓reduceIte, zero_add]
          rw [Matrix.mul_apply]
          apply Finset.sum_eq_zero
          intro q _
          simp [hne_col]
      · simp only [h, ↓reduceDIte, mul_one]
        have hm_ge : N ≤ m + d := by omega
        have hlt_m : i.1 < m := by omega
        have hlt1 : i.1 < m + 1 := by omega
        rw [ih]
        simp [hlt1, hlt_m]


private theorem upper_ker_step {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {d : ℕ} (hd : 1 ≤ d) {u : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (hu : u ∈ upperSub hN (α := α) d) (hbase : u.base = 1) :
    u ∈ upperSub hN (α := α) (d + 1) := by
  obtain ⟨c, v, hv, rfl⟩ := upper_level_decomp hN hd hu
  let A := (levelRow hN (α := α) d N c).base.1
  let B := v.base.1
  have hA : LevelTri d A := levelTri_upper hN hd (levelRow_mem hN d N c)
  have hB : LevelTri (d + 1) B := levelTri_upper hN (by omega) hv
  have hAB : A * B = 1 := by
    change ((levelRow hN (α := α) d N c).base * v.base : Matrix (Fin N) (Fin N) K) = 1
    rw [← Matrix.SpecialLinearGroup.coe_mul]
    change ((levelRow hN (α := α) d N c * v).base : Matrix (Fin N) (Fin N) K) = 1
    rw [hbase]
    rfl
  have hc_zero : ∀ i : Fin N, i.1 + d < N → c i = 0 := by
    intro i hid
    let j : Fin N := ⟨i.1 + d, hid⟩
    have hij : i ≠ j := fin_ne (by dsimp [j]; omega)
    have h0 : (A * B) i j = 0 := by
      rw [hAB]
      exact Matrix.one_apply_ne hij
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at h0
    · have hAij : A i j = c i := by
        dsimp [A, j]
        rw [levelRow_entry hN hd N c i hid]
        simp [i.2]
      rw [hAij, hB.1 j, mul_one] at h0
      exact h0
    · intro q _ hqj
      by_cases hqi : q = i
      · subst hqi
        rw [hB.2 q j hij (by dsimp [j]; omega), mul_zero]
      · by_cases hq_lt : q.1 < i.1 + d
        · rw [hA.2 i q (Ne.symm hqi) hq_lt, zero_mul]
        · have hqj_lt : j.1 < q.1 + (d + 1) := by
            have hne_val : q.1 ≠ j.1 := fun h ↦ hqj (Fin.ext h)
            dsimp [j] at hne_val ⊢
            omega
          rw [hB.2 q j hqj hqj_lt, mul_zero]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  rw [levelRow_one hN d N hc_zero, one_mul]
  exact hv

/-- Every element of `upperSub hN 1` with trivial base matrix is equal to `1`
(`\label{prop:gs-ctu-upper}`). -/
theorem upper_ker_one {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {u : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (hu : u ∈ upperSub hN (α := α) 1) (hbase : u.base = 1) :
    u = 1 := by
  have hmem : ∀ k : ℕ, u ∈ upperSub hN (α := α) (1 + k) := by
    intro k
    induction k with
    | zero => simpa using hu
    | succ k ih =>
        have hstep := upper_ker_step hN (by omega : 1 ≤ 1 + k) ih hbase
        simpa [Nat.add_assoc] using hstep
  have htop : u ∈ upperSub hN (α := α) N := by
    have hN_eq : 1 + (N - 1) = N := by omega
    have hm := hmem (N - 1)
    rw [hN_eq] at hm
    exact hm
  rw [upperSub_bot hN] at htop
  exact htop

/-! ### 2. Diagonal Torus Kernel, Monomial Conjugation, and Weyl Normalization -/

private theorem weyl_def {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j : Fin N} (hij : i ≠ j) (u : Kˣ) :
    liftWeyl hN (α := α) hij u =
      liftGen hN hij (u : K) * liftGen hN hij.symm (-((u⁻¹ : Kˣ) : K)) *
        liftGen hN hij (u : K) :=
  rfl

private theorem diag_def {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j : Fin N} (hij : i ≠ j) (u : Kˣ) :
    liftDiag hN (α := α) hij u = liftWeyl hN hij u * (liftWeyl hN hij 1)⁻¹ :=
  rfl

/-- Diagonal torus subgroup of `CentralCover (SL_N(K)) α` generated by all `liftDiag hij u`
(`\label{def:gs-ctu-groups}`). -/
@[expose]
def torusSub {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)] :
    Subgroup (CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α) :=
  Subgroup.closure
    {z | ∃ (i j : Fin N) (hij : i ≠ j) (u : Kˣ), z = liftDiag hN (α := α) hij u}

/-- Generator membership `liftDiag hN hij u ∈ torusSub hN` (`\label{prop:gs-ctu-torus}`). -/
theorem diag_mem_torus {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j : Fin N} (hij : i ≠ j) (u : Kˣ) :
    liftDiag hN (α := α) hij u ∈ torusSub hN (α := α) :=
  Subgroup.subset_closure ⟨i, j, hij, u, rfl⟩

private def torusProd {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)] :
    ℕ → (Fin N → Kˣ) → CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α
  | 0, _ => 1
  | m + 1, f =>
      torusProd hN m f *
        (if h : 1 ≤ m ∧ m < N then
          liftDiag hN (α := α)
            (fin_ne (by dsimp; omega) : (⟨0, by omega⟩ : Fin N) ≠ ⟨m, h.2⟩) (f ⟨m, h.2⟩)
        else 1)

private theorem comm_torusProd {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    {a b : Fin N} (hab : a ≠ b) (u : Kˣ) (m : ℕ) (f : Fin N → Kˣ) :
    Commute (liftDiag hN (α := α) hab u) (torusProd hN (α := α) m f) := by
  induction m with
  | zero => exact Commute.one_right _
  | succ m ih =>
      dsimp [torusProd]
      refine ih.mul_right ?_
      split_ifs with h
      · exact liftDiag_comm (α := α) hN hSym hab _ u (f ⟨m, h.2⟩)
      · exact Commute.one_right _

private theorem torusProd_mul {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    (m : ℕ) (f g : Fin N → Kˣ) :
    torusProd hN (α := α) m (f * g) =
      torusProd hN (α := α) m f * torusProd hN (α := α) m g := by
  induction m with
  | zero =>
      dsimp [torusProd]
      rw [mul_one]
  | succ m ih =>
      dsimp [torusProd]
      rw [ih]
      split_ifs with h
      · let h0m : (⟨0, by omega⟩ : Fin N) ≠ ⟨m, h.2⟩ := fin_ne (by dsimp; omega)
        change torusProd hN m f * torusProd hN m g *
            liftDiag hN (α := α) h0m (f ⟨m, h.2⟩ * g ⟨m, h.2⟩) =
          torusProd hN m f * liftDiag hN h0m (f ⟨m, h.2⟩) *
            (torusProd hN m g * liftDiag hN h0m (g ⟨m, h.2⟩))
        rw [liftDiag_mul (α := α) hN hSym h0m]
        have hcomm := (comm_torusProd (α := α) hN hSym h0m (f ⟨m, h.2⟩) m g).symm.eq
        calc torusProd hN m f * torusProd hN m g *
              (liftDiag hN h0m (f ⟨m, h.2⟩) * liftDiag hN h0m (g ⟨m, h.2⟩))
            = torusProd hN m f * (torusProd hN m g * liftDiag hN h0m (f ⟨m, h.2⟩)) *
                liftDiag hN h0m (g ⟨m, h.2⟩) := by group
          _ = torusProd hN m f * liftDiag hN h0m (f ⟨m, h.2⟩) *
                (torusProd hN m g * liftDiag hN h0m (g ⟨m, h.2⟩)) := by
                rw [hcomm]
                group
      · group

private theorem torusProd_one {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (m : ℕ) {f : Fin N → Kˣ} (hf : ∀ i : Fin N, 1 ≤ i.1 → f i = 1) :
    torusProd hN (α := α) m f = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp [torusProd]
      rw [ih, one_mul]
      split_ifs with h
      · rw [hf ⟨m, h.2⟩ h.1, liftDiag_one]
      · rfl

private theorem anchor_eq_prod {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {j : Fin N} (h0j : (⟨0, by omega⟩ : Fin N) ≠ j) (u : Kˣ) :
    liftDiag hN (α := α) h0j u =
      torusProd hN (α := α) N (Function.update 1 j u) := by
  classical
  have hj1 : 1 ≤ j.1 := by
    have hne : 0 ≠ j.1 := fun h ↦ h0j (Fin.ext h)
    omega
  have hstep : ∀ m : ℕ, m ≤ N →
      torusProd hN (α := α) m (Function.update 1 j u) =
        if j.1 < m then liftDiag hN (α := α) h0j u else 1 := by
    intro m hm
    induction m with
    | zero => simp [torusProd]
    | succ m ih =>
        dsimp [torusProd]
        rw [ih (by omega)]
        by_cases hjm : m = j.1
        · have hm_cond : 1 ≤ m ∧ m < N := ⟨by omega, by omega⟩
          have hnlt : ¬ j.1 < m := by omega
          have hlt_succ : j.1 < m + 1 := by omega
          simp only [hnlt, hlt_succ, hm_cond, and_self, ↓reduceIte, ↓reduceDIte, one_mul]
          have hj_eq : (⟨m, hm_cond.2⟩ : Fin N) = j := Fin.ext hjm
          have hval : Function.update (1 : Fin N → Kˣ) j u ⟨m, hm_cond.2⟩ = u := by
            rw [hj_eq]
            simp
          rw [hval]
          congr 1
        · have hfac : (if h : 1 ≤ m ∧ m < N then
              liftDiag hN (α := α)
                (fin_ne (by dsimp; omega) : (⟨0, by omega⟩ : Fin N) ≠ ⟨m, h.2⟩)
                (Function.update (1 : Fin N → Kˣ) j u ⟨m, h.2⟩)
              else 1) = 1 := by
            split_ifs with hcond
            · have hne : (⟨m, hcond.2⟩ : Fin N) ≠ j := fun heq ↦ hjm (congrArg Fin.val heq)
              rw [Function.update_of_ne hne, Pi.one_apply, liftDiag_one]
            · rfl
          rw [hfac, mul_one]
          by_cases hlt : j.1 < m
          · have hlt_s : j.1 < m + 1 := by omega
            simp [hlt, hlt_s]
          · have hnlt_s : ¬ j.1 < m + 1 := by omega
            simp [hlt, hnlt_s]
  rw [hstep N le_rfl]
  simp [j.2]

private theorem torus_eq_prod {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    {t : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (ht : t ∈ torusSub hN (α := α)) :
    ∃ f : Fin N → Kˣ, t = torusProd hN (α := α) N f := by
  classical
  have hSymm : ∀ s ∈ {z : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α |
      ∃ (i j : Fin N) (hij : i ≠ j) (u : Kˣ), z = liftDiag hN (α := α) hij u},
      s⁻¹ ∈ {z | ∃ (i j : Fin N) (hij : i ≠ j) (u : Kˣ),
        z = liftDiag hN (α := α) hij u} := by
    rintro _ ⟨i, j, hij, u, rfl⟩
    exact ⟨i, j, hij, u⁻¹, liftDiag_inv (α := α) hN hSym hij u⟩
  refine closure_symm_ind hSymm
    (fun z ↦ ∃ f : Fin N → Kˣ, z = torusProd hN (α := α) N f)
    ⟨1, (torusProd_one hN N fun _ _ ↦ rfl).symm⟩ ?_
    (fun x y ⟨f, hf⟩ ⟨g, hg⟩ ↦
      ⟨f * g, by rw [hf, hg, torusProd_mul (α := α) hN hSym N f g]⟩) t ht
  rintro _ ⟨i, j, hij, u, rfl⟩
  let i0 : Fin N := ⟨0, by omega⟩
  by_cases hi0 : i0 = i
  · subst hi0
    exact ⟨Function.update 1 j u, anchor_eq_prod hN hij u⟩
  · by_cases hj0 : i0 = j
    · subst hj0
      rw [liftDiag_swap (α := α) hN hSym hij.symm u,
        liftDiag_inv (α := α) hN hSym hij.symm u]
      exact ⟨Function.update 1 i u⁻¹, anchor_eq_prod hN hij.symm u⁻¹⟩
    · rw [liftDiag_split (α := α) hN hSym hi0 hj0 hij u,
        liftDiag_inv (α := α) hN hSym hi0 u,
        anchor_eq_prod hN hi0 u⁻¹, anchor_eq_prod hN hj0 u,
        ← torusProd_mul (α := α) hN hSym N]
      exact ⟨_, rfl⟩

private theorem torusProd_diag {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (m : ℕ) (f : Fin N → Kˣ) :
    ∃ d : Fin N → K,
      (torusProd hN (α := α) m f).base.1 = Matrix.diagonal d ∧
      ∀ k : Fin N, 1 ≤ k.1 →
        d k = if k.1 < m then (((f k)⁻¹ : Kˣ) : K) else 1 := by
  induction m with
  | zero =>
      refine ⟨fun _ ↦ 1, ?_, fun k _ ↦ by simp⟩
      change (1 : Matrix (Fin N) (Fin N) K) = Matrix.diagonal (fun _ ↦ 1)
      exact Matrix.diagonal_one.symm
  | succ m ih =>
      obtain ⟨d, hd_eq, hd_val⟩ := ih
      dsimp [torusProd]
      split_ifs with h
      · let i0 : Fin N := ⟨0, by omega⟩
        let jm : Fin N := ⟨m, h.2⟩
        have h0m : i0 ≠ jm := fin_ne (by dsimp [i0, jm]; omega)
        let dm : Fin N → K := fun q ↦
          if q = i0 then (f jm : K) else if q = jm then (((f jm)⁻¹ : Kˣ) : K) else 1
        have hdm : (liftDiag hN (α := α) h0m (f jm)).base.1 = Matrix.diagonal dm := by
          ext p q
          rw [diag_base hN h0m (f jm)]
          by_cases hpq : p = q
          · subst hpq
            by_cases hp0 : p = i0
            · subst hp0
              simp [dm, h0m.symm]
            · by_cases hpm : p = jm
              · subst hpm
                simp [dm, hp0, h0m]
              · simp [dm, hp0, hpm, Ne.symm hp0, Ne.symm hpm]
          · have h1 : ¬(i0 = p ∧ i0 = q) := fun ⟨a, b⟩ ↦ hpq (a.symm.trans b)
            have h2 : ¬(jm = p ∧ jm = q) := fun ⟨a, b⟩ ↦ hpq (a.symm.trans b)
            simp [dm, hpq, h1, h2]
        refine ⟨d * dm, ?_, fun k hk1 ↦ ?_⟩
        · change (torusProd hN m f).base.1 * (liftDiag hN h0m (f jm)).base.1 =
            Matrix.diagonal (d * dm)
          rw [hd_eq, hdm, Matrix.diagonal_mul_diagonal]
          rfl
        · change d k * dm k = _
          have hk0 : k ≠ i0 := fun heq ↦ by
            have hv := congrArg Fin.val heq
            dsimp [i0] at hv
            omega
          rw [hd_val k hk1]
          dsimp [dm]
          by_cases hkm : k = jm
          · subst hkm
            have hnlt : ¬ jm.1 < m := by
              dsimp [jm]
              omega
            have hlt_s : jm.1 < m + 1 := by
              dsimp [jm]
              omega
            simp [hk0, hnlt, hlt_s]
          · have hne_val : k.1 ≠ m := fun hv ↦ hkm (Fin.ext hv)
            by_cases hlt : k.1 < m
            · have hlt_s : k.1 < m + 1 := by omega
              simp [hk0, hkm, hlt, hlt_s]
            · have hnlt_s : ¬ k.1 < m + 1 := by omega
              simp [hk0, hkm, hlt, hnlt_s]
      · refine ⟨d, ?_, fun k hk1 ↦ ?_⟩
        · rw [mul_one, hd_eq]
        · rw [hd_val k hk1]
          by_cases hlt : k.1 < m
          · have hlt_s : k.1 < m + 1 := by omega
            simp [hlt, hlt_s]
          · have hnlt_s : ¬ k.1 < m + 1 := by omega
            simp [hlt, hnlt_s]

/-- When `coverSym = 0`, every element of `torusSub hN` with trivial base matrix equals `1`
(`\label{prop:gs-ctu-torus}`). -/
theorem torus_ker_one {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    {t : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (ht : t ∈ torusSub hN (α := α)) (hbase : t.base = 1) :
    t = 1 := by
  obtain ⟨f, rfl⟩ := torus_eq_prod hN hSym ht
  obtain ⟨d, hd_eq, hd_val⟩ := torusProd_diag (α := α) hN N f
  refine torusProd_one hN N fun k hk1 ↦ ?_
  have h1 : (torusProd hN (α := α) N f).base.1 k k = 1 := by
    rw [hbase]
    exact Matrix.one_apply_eq k
  rw [hd_eq, Matrix.diagonal_apply_eq, hd_val k hk1] at h1
  simp only [k.2, ↓reduceIte] at h1
  have hinv_one : (f k)⁻¹ = 1 := Units.ext h1
  exact inv_eq_one.mp hinv_one

/-! ### 3. Monomial Matrix Conjugation and Weyl Normalization of `torusSub` -/

/-- Predicate that `A` is supported on entries `(σ j, j)` (`\label{def:gs-ctu-groups}`). -/
@[expose]
def MonoFor {N : ℕ} {K : Type u} [Field K] (σ : Equiv.Perm (Fin N))
    (A : Matrix (Fin N) (Fin N) K) : Prop :=
  ∀ i j : Fin N, i ≠ σ j → A i j = 0

private theorem monoFor_diag {N : ℕ} {K : Type u} [Field K] (d : Fin N → K) :
    MonoFor 1 (Matrix.diagonal d) := by
  intro i j hij
  exact Matrix.diagonal_apply_ne _ hij

/-- Product rule `MonoFor σ₁ A → MonoFor σ₂ B → MonoFor (σ₁ * σ₂) (A * B)`
(`\label{prop:gs-ctu-mono}`). -/
theorem monoFor_mul {N : ℕ} {K : Type u} [Field K]
    {σ₁ σ₂ : Equiv.Perm (Fin N)} {A B : Matrix (Fin N) (Fin N) K}
    (hA : MonoFor σ₁ A) (hB : MonoFor σ₂ B) :
    MonoFor (σ₁ * σ₂) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  by_cases hq : q = σ₂ j
  · subst hq
    have hi : i ≠ σ₁ (σ₂ j) := hij
    rw [hA i (σ₂ j) hi, zero_mul]
  · rw [hB q j hq, mul_zero]

/-- Diagonal support `MonoFor 1 t.base.1` for `t ∈ torusSub hN` when `coverSym = 0`
(`\label{prop:gs-ctu-mono}`). -/
theorem monoFor_torus {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    {t : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (ht : t ∈ torusSub hN (α := α)) :
    MonoFor 1 t.base.1 := by
  obtain ⟨f, rfl⟩ := torus_eq_prod hN hSym ht
  obtain ⟨d, hd_eq, _⟩ := torusProd_diag (α := α) hN N f
  rw [hd_eq]
  exact monoFor_diag d

/-- Transposition support `MonoFor (Equiv.swap i j) (liftWeyl hN hij u).base.1`
(`\label{prop:gs-ctu-mono}`). -/
theorem monoFor_weyl {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j : Fin N} (hij : i ≠ j) (u : Kˣ) :
    MonoFor (Equiv.swap i j) (liftWeyl hN (α := α) hij u).base.1 := by
  intro p q hpq
  rw [weyl_base hN hij u]
  by_cases hqi : q = i
  · subst hqi
    have hpj : p ≠ j := by simpa [Equiv.swap_apply_left] using hpq
    by_cases hpi : p = q
    · subst hpi
      simp [hij.symm]
    · simp [hpi, Ne.symm hpi, Ne.symm hpj]
  · by_cases hqj : q = j
    · subst hqj
      have hpi : p ≠ i := by simpa [Equiv.swap_apply_right] using hpq
      by_cases hpj : p = q
      · subst hpj
        simp [hij]
      · simp [hpj, Ne.symm hpi, Ne.symm hpj]
    · have hpq_ne : p ≠ q := by simpa [Equiv.swap_apply_of_ne_of_ne hqi hqj] using hpq
      have h1 : ¬(i = p ∧ i = q) := fun ⟨_, h⟩ ↦ hqi h.symm
      have h2 : ¬(j = p ∧ j = q) := fun ⟨_, h⟩ ↦ hqj h.symm
      have h3 : ¬(i = p ∧ j = q) := fun ⟨_, h⟩ ↦ hqj h.symm
      have h4 : ¬(j = p ∧ i = q) := fun ⟨_, h⟩ ↦ hqi h.symm
      simp [hpq_ne, h1, h2, h3, h4]

private theorem mono_conj_sl {N : ℕ} {K : Type u} [Field K]
    {σ : Equiv.Perm (Fin N)} {g : Matrix.SpecialLinearGroup (Fin N) K}
    (hg : MonoFor σ g.1) (hgi : MonoFor σ⁻¹ (g⁻¹).1)
    {a b : Fin N} (hab : a ≠ b) (s : K) :
    g * slTransvec hab s * g⁻¹ =
      slTransvec (σ.injective.ne hab) (g.1 (σ a) a * (g⁻¹).1 b (σ b) * s) := by
  apply Subtype.ext
  change ((g * slTransvec hab s * g⁻¹ : Matrix.SpecialLinearGroup (Fin N) K) :
      Matrix (Fin N) (Fin N) K) =
    (slTransvec (σ.injective.ne hab) (g.1 (σ a) a * (g⁻¹).1 b (σ b) * s) :
      Matrix (Fin N) (Fin N) K)
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    slTransvec_coe, slTransvec_coe, Matrix.transvection, Matrix.transvection,
    mul_add, mul_one, add_mul]
  have hgg : (g : Matrix (Fin N) (Fin N) K) * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin N) K) :
      Matrix (Fin N) (Fin N) K) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
    rfl
  rw [hgg]
  congr 1
  ext p q
  rw [Matrix.mul_apply]
  have hmid : ∀ m : Fin N,
      ((g : Matrix (Fin N) (Fin N) K) * Matrix.single a b s) p m =
        if m = b then g.1 p a * s else (0 : K) := by
    intro m
    rw [Matrix.mul_apply]
    by_cases hmb : m = b
    · subst hmb
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hxa
        simp [hxa.symm]
      · intro ha
        exact False.elim (ha (Finset.mem_univ a))
    · simp only [hmb, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro x _
      have hbm : b ≠ m := Ne.symm hmb
      simp [hbm]
  simp_rw [hmid]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte]
    by_cases hp : p = σ a
    · subst hp
      by_cases hq : q = σ b
      · subst hq
        simp [mul_left_comm, mul_comm]
      · have hbq : b ≠ σ⁻¹ q := fun h ↦ hq (by rw [h]; simp)
        rw [hgi b q hbq, mul_zero]
        have hne_q : σ b ≠ q := Ne.symm hq
        simp [hne_q]
    · rw [hg p a hp, zero_mul, zero_mul]
      have hne_p : σ a ≠ p := Ne.symm hp
      simp [hne_p]
  · intro m _ hmb
    simp [hmb]
  · intro hb
    exact False.elim (hb (Finset.mem_univ b))

/-- Conjugating `liftGen hN hpq r` by any `g` with `σ`-monomial base yields a scalar multiple of
`liftGen hN (σ.injective.ne hpq)` (`\label{prop:gs-ctu-mono}`). -/
theorem mono_conj_gen {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {σ : Equiv.Perm (Fin N)} {g : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (hg : MonoFor σ g.base.1) (hgi : MonoFor σ⁻¹ (g.base⁻¹).1)
    {p q : Fin N} (hpq : p ≠ q) (r : K) :
    ∃ r' : K, g * liftGen hN (α := α) hpq r * g⁻¹ =
      liftGen hN (α := α) (σ.injective.ne hpq) r' := by
  let m := thirdIdx (by omega : 3 ≤ N) p q
  have hm := thirdIdx_ne (by omega : 3 ≤ N) p q
  have hch : liftGen hN (α := α) hpq r =
      ⁅liftGen hN (α := α) hm.1.symm (1 : K), liftGen hN (α := α) hm.2 r⁆ := by
    rw [liftGen_chain (α := α) hN hm.1.symm hm.2 hpq, one_mul]
  have hconj_comm : g * ⁅liftGen hN (α := α) hm.1.symm (1 : K),
      liftGen hN (α := α) hm.2 r⁆ * g⁻¹ =
      ⁅g * liftGen hN (α := α) hm.1.symm (1 : K) * g⁻¹,
        g * liftGen hN (α := α) hm.2 r * g⁻¹⁆ := by
    rw [commutatorElement_def, commutatorElement_def]
    group
  let c1 := g.base.1 (σ p) p * (g.base⁻¹).1 m (σ m) * (1 : K)
  let c2 := g.base.1 (σ m) m * (g.base⁻¹).1 q (σ q) * r
  refine ⟨c1 * c2, ?_⟩
  rw [hch, hconj_comm, comm_eq_lift]
  have hb1 : (g * liftGen hN (α := α) hm.1.symm (1 : K) * g⁻¹).base =
      slTransvec (σ.injective.ne hm.1.symm) c1 := by
    change g.base * (liftGen hN (α := α) hm.1.symm (1 : K)).base * g.base⁻¹ = _
    rw [liftGen_base]
    exact mono_conj_sl hg hgi hm.1.symm 1
  have hb2 : (g * liftGen hN (α := α) hm.2 r * g⁻¹).base =
      slTransvec (σ.injective.ne hm.2) c2 := by
    change g.base * (liftGen hN (α := α) hm.2 r).base * g.base⁻¹ = _
    rw [liftGen_base]
    exact mono_conj_sl hg hgi hm.2 r
  rw [hb1, hb2, ← liftGen_base hN (α := α) (σ.injective.ne hm.1.symm) c1,
    ← liftGen_base hN (α := α) (σ.injective.ne hm.2) c2, ← comm_eq_lift,
    liftGen_chain (α := α) hN (σ.injective.ne hm.1.symm) (σ.injective.ne hm.2)
      (σ.injective.ne hpq)]

/-- Weyl elements `liftWeyl hN hij v` normalize `torusSub hN` when `coverSym = 0`
(`\label{prop:gs-ctu-mono}`). -/
theorem weyl_norm_torus {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hSym : ∀ u w : Kˣ, coverSym hN (α := α) u w = 0)
    {i j : Fin N} (hij : i ≠ j) (v : Kˣ)
    {t : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α}
    (ht : t ∈ torusSub hN (α := α)) :
    liftWeyl hN (α := α) hij v * t * (liftWeyl hN (α := α) hij v)⁻¹ ∈
      torusSub hN (α := α) := by
  have hw_v : liftWeyl hN (α := α) hij v =
      liftDiag hN (α := α) hij v * liftWeyl hN (α := α) hij 1 := by
    rw [diag_def]
    group
  rw [hw_v]
  have hassoc : (liftDiag hN (α := α) hij v * liftWeyl hN hij 1) * t *
      (liftDiag hN hij v * liftWeyl hN hij 1)⁻¹ =
      liftDiag hN hij v * (liftWeyl hN hij 1 * t * (liftWeyl hN hij 1)⁻¹) *
        (liftDiag hN hij v)⁻¹ := by
    group
  rw [hassoc]
  refine (torusSub hN).mul_mem ((torusSub hN).mul_mem (diag_mem_torus hN hij v) ?_)
    ((torusSub hN).inv_mem (diag_mem_torus hN hij v))
  let w1 := liftWeyl hN (α := α) hij 1
  have hgen_p : ∀ {p q : Fin N} (hpq : p ≠ q) {x : Fin N} (hpx : p ≠ x) (s : Kˣ),
      liftWeyl hN (α := α) hpq 1 * liftDiag hN (α := α) hpx s *
        (liftWeyl hN (α := α) hpq 1)⁻¹ ∈ torusSub hN (α := α) := by
    intro p q hpq x hpx s
    let wp := liftWeyl hN (α := α) hpq 1
    by_cases hxq : x = q
    · subst hxq
      rw [weyl_diag_same (α := α) hN hSym hpq s]
      exact (torusSub hN).inv_mem (diag_mem_torus hN hpq s)
    · have hdw : liftDiag hN (α := α) hpx s * wp * (liftDiag hN hpx s)⁻¹ =
          liftDiag hN hpq s * wp := by
        dsimp [wp]
        rw [diag_weyl hN hpx hpq hxq s 1, mul_one, diag_def hN hpq s]
        group
      have hmul : liftDiag hN (α := α) hpx s * wp =
          liftDiag hN hpq s * wp * liftDiag hN hpx s := by
        calc liftDiag hN (α := α) hpx s * wp
            = (liftDiag hN hpx s * wp * (liftDiag hN hpx s)⁻¹) * liftDiag hN hpx s := by group
          _ = liftDiag hN hpq s * wp * liftDiag hN hpx s := by rw [hdw]
      have hinv_conj : wp⁻¹ * liftDiag hN (α := α) hpx s * wp =
          (wp⁻¹ * liftDiag hN hpq s * wp) * liftDiag hN hpx s := by
        calc wp⁻¹ * liftDiag hN (α := α) hpx s * wp
            = wp⁻¹ * (liftDiag hN hpx s * wp) := by group
          _ = wp⁻¹ * (liftDiag hN hpq s * wp * liftDiag hN hpx s) := by rw [hmul]
          _ = (wp⁻¹ * liftDiag hN hpq s * wp) * liftDiag hN hpx s := by group
      have hwp_sq : wp * wp = (liftDiag hN (α := α) hpq (-1))⁻¹ := by
        dsimp [wp]
        rw [diag_def hN hpq (-1), ← weyl_inv hN hpq 1, mul_inv_rev, inv_inv]
      have hwp_eq : wp = (liftDiag hN (α := α) hpq (-1))⁻¹ * wp⁻¹ := by
        calc wp = (wp * wp) * wp⁻¹ := by group
          _ = (liftDiag hN (α := α) hpq (-1))⁻¹ * wp⁻¹ := by rw [hwp_sq]
      have hsame_inv : wp⁻¹ * liftDiag hN (α := α) hpq s * wp ∈ torusSub hN (α := α) := by
        have hs := weyl_diag_same (α := α) hN hSym hpq s
        have hc : wp⁻¹ * (wp * liftDiag hN (α := α) hpq s * wp⁻¹) * wp =
            wp⁻¹ * (liftDiag hN hpq s)⁻¹ * wp :=
          congrArg (fun z ↦ wp⁻¹ * z * wp) hs
        have hsimp : wp⁻¹ * (wp * liftDiag hN (α := α) hpq s * wp⁻¹) * wp =
            liftDiag hN hpq s := by group
        rw [hsimp] at hc
        have heq : wp⁻¹ * liftDiag hN (α := α) hpq s * wp = (liftDiag hN hpq s)⁻¹ := by
          calc wp⁻¹ * liftDiag hN (α := α) hpq s * wp
              = (wp⁻¹ * (liftDiag hN hpq s)⁻¹ * wp)⁻¹ := by group
            _ = (liftDiag hN hpq s)⁻¹ := by rw [← hc]
        rw [heq]
        exact (torusSub hN).inv_mem (diag_mem_torus hN hpq s)
      have hmem_inv : wp⁻¹ * liftDiag hN (α := α) hpx s * wp ∈ torusSub hN (α := α) := by
        rw [hinv_conj]
        exact (torusSub hN).mul_mem hsame_inv (diag_mem_torus hN hpx s)
      have hrew : wp * liftDiag hN (α := α) hpx s * wp⁻¹ =
          (liftDiag hN hpq (-1))⁻¹ * (wp⁻¹ * liftDiag hN hpx s * wp) *
            liftDiag hN hpq (-1) := by
        conv_lhs => rw [hwp_eq]
        group
      rw [hrew]
      exact (torusSub hN).mul_mem
        ((torusSub hN).mul_mem ((torusSub hN).inv_mem (diag_mem_torus hN hpq (-1))) hmem_inv)
        (diag_mem_torus hN hpq (-1))
  have hw1_flip : w1 = liftDiag hN (α := α) hij.symm (-1) * liftWeyl hN hij.symm 1 := by
    have hf := weyl_flip (α := α) hN hij 1
    rw [inv_one] at hf
    dsimp [w1]
    rw [hf, diag_def hN hij.symm (-1)]
    group
  have hgen_j : ∀ {x : Fin N} (hjx : j ≠ x) (s : Kˣ),
      w1 * liftDiag hN (α := α) hjx s * w1⁻¹ ∈ torusSub hN (α := α) := by
    intro x hjx s
    rw [hw1_flip]
    have hassoc_j : (liftDiag hN (α := α) hij.symm (-1) * liftWeyl hN hij.symm 1) *
        liftDiag hN hjx s * (liftDiag hN hij.symm (-1) * liftWeyl hN hij.symm 1)⁻¹ =
        liftDiag hN hij.symm (-1) *
          (liftWeyl hN hij.symm 1 * liftDiag hN hjx s * (liftWeyl hN hij.symm 1)⁻¹) *
          (liftDiag hN hij.symm (-1))⁻¹ := by group
    rw [hassoc_j]
    exact (torusSub hN).mul_mem
      ((torusSub hN).mul_mem (diag_mem_torus hN hij.symm (-1)) (hgen_p hij.symm hjx s))
      ((torusSub hN).inv_mem (diag_mem_torus hN hij.symm (-1)))
  have hSymm : ∀ s ∈ {z : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α |
      ∃ (a b : Fin N) (hab : a ≠ b) (u : Kˣ), z = liftDiag hN (α := α) hab u},
      s⁻¹ ∈ {z | ∃ (a b : Fin N) (hij' : a ≠ b) (u : Kˣ),
        z = liftDiag hN (α := α) hij' u} := by
    rintro _ ⟨a, b, hab, u, rfl⟩
    exact ⟨a, b, hab, u⁻¹, liftDiag_inv (α := α) hN hSym hab u⟩
  refine closure_symm_ind hSymm
    (fun z ↦ w1 * z * w1⁻¹ ∈ torusSub hN (α := α))
    (by rw [mul_one, mul_inv_cancel]; exact (torusSub hN).one_mem) ?_
    (fun x y hx hy ↦ by
      have hm : w1 * (x * y) * w1⁻¹ = (w1 * x * w1⁻¹) * (w1 * y * w1⁻¹) := by group
      rw [hm]
      exact (torusSub hN).mul_mem hx hy) t ht
  rintro _ ⟨a, b, hab, u, rfl⟩
  by_cases hia : i = a
  · subst hia
    exact hgen_p hij hab u
  · by_cases hib : i = b
    · subst hib
      rw [liftDiag_swap (α := α) hN hSym hab.symm u]
      have hinv : w1 * (liftDiag hN (α := α) hab.symm u)⁻¹ * w1⁻¹ =
          (w1 * liftDiag hN hab.symm u * w1⁻¹)⁻¹ := by group
      rw [hinv]
      exact (torusSub hN).inv_mem (hgen_p hij hab.symm u)
    · by_cases hja : j = a
      · subst hja
        exact hgen_j hab u
      · by_cases hjb : j = b
        · subst hjb
          rw [liftDiag_swap (α := α) hN hSym hab.symm u]
          have hinv : w1 * (liftDiag hN (α := α) hab.symm u)⁻¹ * w1⁻¹ =
              (w1 * liftDiag hN hab.symm u * w1⁻¹)⁻¹ := by group
          rw [hinv]
          exact (torusSub hN).inv_mem (hgen_j hab.symm u)
        · have hdisj_w : ∀ s : Kˣ, w1 * liftWeyl hN (α := α) hab s * w1⁻¹ =
              liftWeyl hN hab s := fun s ↦ by
            calc w1 * liftWeyl hN hab s * w1⁻¹
                = (w1 * liftGen hN hab (s : K) * w1⁻¹) *
                    (w1 * liftGen hN hab.symm (-((s⁻¹ : Kˣ) : K)) * w1⁻¹) *
                    (w1 * liftGen hN hab (s : K) * w1⁻¹) := by
                    rw [weyl_def hN hab s]
                    group
              _ = liftWeyl hN hab s := by
                    dsimp [w1]
                    rw [weyl_disj hN hij hab hia hib hja hjb 1 (s : K),
                      weyl_disj hN hij hab.symm hib hia hjb hja 1 (-((s⁻¹ : Kˣ) : K)),
                      ← weyl_def hN hab s]
          have hfix : w1 * liftDiag hN (α := α) hab u * w1⁻¹ = liftDiag hN hab u := by
            calc w1 * (liftWeyl hN hab u * (liftWeyl hN hab 1)⁻¹) * w1⁻¹
                = (w1 * liftWeyl hN hab u * w1⁻¹) * (w1 * liftWeyl hN hab 1 * w1⁻¹)⁻¹ := by
                    group
              _ = liftDiag hN hab u := by
                    rw [hdisj_w u, hdisj_w 1, ← diag_def hN hab u]
          rw [hfix]
          exact diag_mem_torus hN hab u

/-! ### 4. Ground Realization over `ℚ` at Rank `5` -/

/-- Ground witness exercising `upper_ker_one` and `torus_ker_one` over `ℚ` at rank `5`
(`\label{prop:gs-ctu-ground}`). -/
theorem ground_torus_unipotent :
    have _ : Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin 5) ℚ) 0) :=
      ⟨⟨isCocycle_zero _, rfl⟩⟩
    (1 : CentralCover (Matrix.SpecialLinearGroup (Fin 5) ℚ) 0) ∈
        upperSub (N := 5) le_rfl (α := 0) 1 ∧
      (1 : CentralCover (Matrix.SpecialLinearGroup (Fin 5) ℚ) 0) ∈
        torusSub (N := 5) le_rfl (α := 0) := by
  have hnorm0 : NormCocycle (Matrix.SpecialLinearGroup (Fin 5) ℚ) 0 :=
    ⟨isCocycle_zero _, rfl⟩
  let _ : Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin 5) ℚ) 0) := ⟨hnorm0⟩
  exact ⟨(upperSub le_rfl 1).one_mem, (torusSub le_rfl).one_mem⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.CoverTorusUnipotent

end
