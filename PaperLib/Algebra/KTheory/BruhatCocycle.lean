module

public import PaperLib.Algebra.KTheory.BruhatSteinberg
public import PaperLib.Algebra.KTheory.MilnorSymbol
public import PaperLib.Algebra.KTheory.SteinbergSymbol

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Central Bruhat Cocycles and Matsumoto's Kernel Splitting

Given a field `F`, a commutative group `A`, and a Steinberg symbol `s : Fˣ → Fˣ → A`, this module
completes Matsumoto's central Bruhat splitting of `K₂(F)` and proves non-splitting of the universal
central extension `1 → K₂(F) → St(F) → E(F) → 1` over `ℚ` and `ℝ` (Matsumoto 1969; Milnor 1971,
Section 12):

* **Unstable Steinberg representation and stabilization**: using the Weyl conjugation lift from
  `PaperLib.Algebra.KTheory.BruhatSteinberg`, we verify Steinberg relations **(S2)** and **(S3)**
  for `Algebra.KTheory.bruhatElemPerm` when `Nontrivial Fˣ`, inducing
  `Algebra.KTheory.bruhatUnstableAct` (`St_m(F) →* Perm (GL (Fin m) F × A)`) compatible with matrix
  stabilization `m ↦ m + 1` (`Algebra.KTheory.bruhatUnstableAct_stabilize_apply_one`), and descend
  unconditionally to `Algebra.KTheory.bruhatUnstableKernelLift` recovering `s u v` on the rank-one
  torus cocycle at `m = 2` (`Algebra.KTheory.bruhatUnstableKernelLift_two_torusCocycle`).
* **Matsumoto's kernel splitting and archimedean non-splitting**: passing to the direct limit
  `St(F) ≃* lim_m St_m(F)` produces `Algebra.KTheory.bruhatK2Lift` (`K₂(F) →* A`) sending
  `milnorSym u v` to `s u v`. Specializing to `TauCeti.hilbertSymbol` over `ℝ` and its pullback to
  `ℚ` establishes nontriviality of `K₂(ℝ)` and `K₂(ℚ)` and the non-existence of a homomorphic
  section `E(F) →* St(F)` over `ℝ` and `ℚ`.

## Main declarations

* `Algebra.KTheory.bruhatElemPerm_comm`, `Algebra.KTheory.bruhatElemPerm_chevalley`: Steinberg
  relations (S2) and (S3) for `bruhatElemPerm`.
* `Algebra.KTheory.bruhatUnstableAct`, `Algebra.KTheory.bruhatUnstableAct_gen`,
  `Algebra.KTheory.isLeftCovariant_bruhatUnstableAct`,
  `Algebra.KTheory.bruhatUnstableAct_stabilize_apply_one`,
  `Algebra.KTheory.bruhatUnstableKernelLift`, `Algebra.KTheory.bruhatUnstableKernelLift_stabilize`,
  `Algebra.KTheory.bruhatUnstableKernelLift_two_torusCocycle`: unstable Steinberg Bruhat
  representation, stabilization invariance, and rank-one cocycle recovery.
* `Algebra.KTheory.bruhatK2Lift`, `Algebra.KTheory.bruhatK2Lift_milnorSym`,
  `Algebra.KTheory.bruhatK2Lift_torusCocycle`, `Algebra.KTheory.bruhatK2Lift_torusCommutator`:
  Matsumoto's kernel splitting homomorphism `K₂(F) →* A` and symbol evaluations.
* `Algebra.KTheory.hilbertK2LiftReal`, `Algebra.KTheory.hilbertK2LiftRat`,
  `Algebra.KTheory.hilbertK2LiftReal_neg_one`, `Algebra.KTheory.hilbertK2LiftRat_neg_one`,
  `Algebra.KTheory.nontrivial_algebraicK2_real`, `Algebra.KTheory.nontrivial_algebraicK2_rat`,
  `Algebra.KTheory.not_exists_section_toStableGL_real`,
  `Algebra.KTheory.not_exists_section_toStableGL_rat`: archimedean Hilbert lifts on `K₂(ℝ)` and
  `K₂(ℚ)`, nontriviality, and non-splitting of `St(F) → E(F)`.
-/

public section

noncomputable section

open scoped commutatorElement MatrixGroups

namespace PaperLib.Algebra.KTheory

/-! ## 1. Unstable Steinberg lifting, stabilization, and rank-one recovery -/

section UnstableSteinberg

variable {F A : Type*} [Field F] [CommGroup A]

private lemma pairUnits_eval {R : Type*} [Monoid R] {m : ℕ} (k k' : Fin m) (u v : Rˣ) (i : Fin m) :
    pairUnits k k' u v i = if i = k then u else if i = k' then v else 1 := by rfl

omit [CommGroup A] in
private lemma bruhatLeftUpper_one {m : ℕ} :
    bruhatLeftUpper (F := F) (A := A) (1 : TauCeti.upperUnitriangularGroup (Fin m) F) = 1 := by
  ext ⟨M, z⟩ : 1
  simp

omit [CommGroup A] in
private lemma bruhatLeftUpper_mul {m : ℕ}
    (u₁ u₂ : TauCeti.upperUnitriangularGroup (Fin m) F) :
    bruhatLeftUpper (A := A) (u₁ * u₂) = bruhatLeftUpper u₁ * bruhatLeftUpper u₂ := by
  ext ⟨M, z⟩ : 1
  simp [mul_assoc]

private lemma bruhatLeftWeyl_congr (s : Fˣ → Fˣ → A) {m : ℕ} {l₁ l₂ : ℕ} (hl : l₁ = l₂)
    (h₁ : l₁ + 1 < m) (h₂ : l₂ + 1 < m) :
    bruhatLeftWeyl s l₁ h₁ = bruhatLeftWeyl s l₂ h₂ := by
  subst hl
  rfl

omit [Field F] [CommGroup A] in
private lemma exists_perm_three {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) :
    ∃ (hm : 3 ≤ m) (w : Equiv.Perm (Fin m)),
      w a = ⟨0, by omega⟩ ∧ w b = ⟨1, by omega⟩ ∧ w c = ⟨2, by omega⟩ := by
  have hm : 3 ≤ m := by
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    have hc_lt := c.isLt
    have hab_v := Fin.val_ne_of_ne hab
    have hbc_v := Fin.val_ne_of_ne hbc
    have hac_v := Fin.val_ne_of_ne hac
    omega
  let p₀ : Fin m := ⟨0, by omega⟩
  let p₁ : Fin m := ⟨1, by omega⟩
  let p₂ : Fin m := ⟨2, by omega⟩
  let w₁ := Equiv.swap a p₀
  have hw₁a : w₁ a = p₀ := Equiv.swap_apply_left a p₀
  have hw₁b_ne0 : w₁ b ≠ p₀ := hw₁a ▸ w₁.injective.ne hab.symm
  let w₂ := Equiv.swap (w₁ b) p₁ * w₁
  have hw₂a : w₂ a = p₀ := by
    change Equiv.swap (w₁ b) p₁ (w₁ a) = p₀
    rw [hw₁a, Equiv.swap_apply_of_ne_of_ne hw₁b_ne0.symm
      (Fin.ne_of_val_ne (show 0 ≠ 1 by decide))]
  have hw₂b : w₂ b = p₁ := Equiv.swap_apply_left (w₁ b) p₁
  have hw₂c_ne0 : w₂ c ≠ p₀ := hw₂a ▸ w₂.injective.ne hac.symm
  have hw₂c_ne1 : w₂ c ≠ p₁ := hw₂b ▸ w₂.injective.ne hbc.symm
  let w := Equiv.swap (w₂ c) p₂ * w₂
  refine ⟨hm, w, ?_, ?_, Equiv.swap_apply_left (w₂ c) p₂⟩
  · change Equiv.swap (w₂ c) p₂ (w₂ a) = p₀
    rw [hw₂a, Equiv.swap_apply_of_ne_of_ne hw₂c_ne0.symm
      (Fin.ne_of_val_ne (show 0 ≠ 2 by decide))]
  · change Equiv.swap (w₂ c) p₂ (w₂ b) = p₁
    rw [hw₂b, Equiv.swap_apply_of_ne_of_ne hw₂c_ne1.symm
      (Fin.ne_of_val_ne (show 1 ≠ 2 by decide))]

omit [Field F] [CommGroup A] in
private lemma exists_perm_four {m : ℕ} {a b c d : Fin m} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ (hm : 4 ≤ m) (w : Equiv.Perm (Fin m)),
      w a = ⟨0, by omega⟩ ∧ w b = ⟨1, by omega⟩ ∧ w c = ⟨2, by omega⟩ ∧ w d = ⟨3, by omega⟩ := by
  obtain ⟨_, w₃, ha, hb, hc⟩ := exists_perm_three hab hbc hac
  have hm : 4 ≤ m := by
    have hd_lt := (w₃ d).isLt
    have h0 : (w₃ d).val ≠ 0 := Fin.val_ne_of_ne (ha ▸ w₃.injective.ne had.symm)
    have h1 : (w₃ d).val ≠ 1 := Fin.val_ne_of_ne (hb ▸ w₃.injective.ne hbd.symm)
    have h2 : (w₃ d).val ≠ 2 := Fin.val_ne_of_ne (hc ▸ w₃.injective.ne hcd.symm)
    omega
  let p₃ : Fin m := ⟨3, by omega⟩
  have hd0 : w₃ d ≠ ⟨0, by omega⟩ := ha ▸ w₃.injective.ne had.symm
  have hd1 : w₃ d ≠ ⟨1, by omega⟩ := hb ▸ w₃.injective.ne hbd.symm
  have hd2 : w₃ d ≠ ⟨2, by omega⟩ := hc ▸ w₃.injective.ne hcd.symm
  refine ⟨hm, Equiv.swap (w₃ d) p₃ * w₃, ?_, ?_, ?_, Equiv.swap_apply_left (w₃ d) p₃⟩
  · change Equiv.swap (w₃ d) p₃ (w₃ a) = _
    rw [ha, Equiv.swap_apply_of_ne_of_ne hd0.symm (Fin.ne_of_val_ne (show 0 ≠ 3 by decide))]
  · change Equiv.swap (w₃ d) p₃ (w₃ b) = _
    rw [hb, Equiv.swap_apply_of_ne_of_ne hd1.symm (Fin.ne_of_val_ne (show 1 ≠ 3 by decide))]
  · change Equiv.swap (w₃ d) p₃ (w₃ c) = _
    rw [hc, Equiv.swap_apply_of_ne_of_ne hd2.symm (Fin.ne_of_val_ne (show 2 ≠ 3 by decide))]

section NontrivialSteinberg

variable [Nontrivial Fˣ]

private lemma bruhatElemPerm_comm_of_upper {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    {i j k l : Fin m} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l)
    (w : Equiv.Perm (Fin m)) (hw1 : w i < w j) (hw2 : w k < w l) (r t : F) :
    Commute (bruhatElemPerm s hij r) (bruhatElemPerm s hkl t) := by
  obtain ⟨ε, π_w, hπ⟩ := exists_weyl_conj_bruhatElemPerm hs w
  suffices hconj :
      π_w * (bruhatElemPerm s hij r * bruhatElemPerm s hkl t) * π_w⁻¹ =
        π_w * (bruhatElemPerm s hkl t * bruhatElemPerm s hij r) * π_w⁻¹ by
    calc
      bruhatElemPerm s hij r * bruhatElemPerm s hkl t
        = π_w⁻¹ * (π_w * (bruhatElemPerm s hij r * bruhatElemPerm s hkl t) * π_w⁻¹) * π_w := by
            group
      _ = π_w⁻¹ * (π_w * (bruhatElemPerm s hkl t * bruhatElemPerm s hij r) * π_w⁻¹) * π_w := by
            rw [hconj]
      _ = bruhatElemPerm s hkl t * bruhatElemPerm s hij r := by group
  have hmulL : π_w * (bruhatElemPerm s hij r * bruhatElemPerm s hkl t) * π_w⁻¹ =
      (π_w * bruhatElemPerm s hij r * π_w⁻¹) * (π_w * bruhatElemPerm s hkl t * π_w⁻¹) := by group
  have hmulR : π_w * (bruhatElemPerm s hkl t * bruhatElemPerm s hij r) * π_w⁻¹ =
      (π_w * bruhatElemPerm s hkl t * π_w⁻¹) * (π_w * bruhatElemPerm s hij r * π_w⁻¹) := by group
  rw [hmulL, hmulR, hπ hij r, hπ hkl t, bruhatElemPerm_of_lt s hw1, bruhatElemPerm_of_lt s hw2,
    ← bruhatLeftUpper_mul, ← bruhatLeftUpper_mul]
  refine congrArg bruhatLeftUpper (Subtype.ext ?_)
  exact (TauCeti.commute_transvectionUnit hw1.ne hw2.ne (w.injective.ne hjk)
    (w.injective.ne hil).symm _ _).eq

/-- Steinberg relation **(S2)** for `bruhatElemPerm`: `X_{ij}(r)` and `X_{kl}(t)` commute whenever
`j ≠ k` and `i ≠ l` (`thm:bruhat-cocycle-unstable-action`). -/
theorem bruhatElemPerm_comm {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    {i j k l : Fin m} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) (r t : F) :
    Commute (bruhatElemPerm s hij r) (bruhatElemPerm s hkl t) := by
  by_cases hik : i = k
  · subst hik
    by_cases hjl : j = l
    · subst hjl
      rw [Commute, SemiconjBy, bruhatElemPerm_add, bruhatElemPerm_add, add_comm]
    · obtain ⟨_, w, hi, hj, hl⟩ := exists_perm_three hij hjl hil
      have hw1 : w i < w j := by
        rw [hi, hj]
        exact Fin.lt_def.mpr (show 0 < 1 by decide)
      have hw2 : w i < w l := by
        rw [hi, hl]
        exact Fin.lt_def.mpr (show 0 < 2 by decide)
      exact bruhatElemPerm_comm_of_upper hs hij hkl hjk hil w hw1 hw2 r t
  · by_cases hjl : j = l
    · subst hjl
      obtain ⟨_, w, hi, hk, hj⟩ := exists_perm_three hik hkl hij
      have hw1 : w i < w j := by
        rw [hi, hj]
        exact Fin.lt_def.mpr (show 0 < 2 by decide)
      have hw2 : w k < w j := by
        rw [hk, hj]
        exact Fin.lt_def.mpr (show 1 < 2 by decide)
      exact bruhatElemPerm_comm_of_upper hs hij hkl hjk hil w hw1 hw2 r t
    · obtain ⟨_, w, hi, hj, hk, hl⟩ := exists_perm_four hij hik hil hjk hjl hkl
      have hw1 : w i < w j := by
        rw [hi, hj]
        exact Fin.lt_def.mpr (show 0 < 1 by decide)
      have hw2 : w k < w l := by
        rw [hk, hl]
        exact Fin.lt_def.mpr (show 2 < 3 by decide)
      exact bruhatElemPerm_comm_of_upper hs hij hkl hjk hil w hw1 hw2 r t

/-- Steinberg relation **(S3)** for `bruhatElemPerm`: `⁅X_{ij}(r), X_{jk}(t)⁆ = X_{ik}(r * t)` for
pairwise distinct `i, j, k` (`thm:bruhat-cocycle-unstable-action`). -/
theorem bruhatElemPerm_chevalley {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r t : F) :
    ⁅bruhatElemPerm s hij r, bruhatElemPerm s hjk t⁆ = bruhatElemPerm s hik (r * t) := by
  obtain ⟨_, w, hi, hj, hk⟩ := exists_perm_three hij hjk hik
  have hw_ij : w i < w j := by
    rw [hi, hj]
    exact Fin.lt_def.mpr (show 0 < 1 by decide)
  have hw_jk : w j < w k := by
    rw [hj, hk]
    exact Fin.lt_def.mpr (show 1 < 2 by decide)
  have hw_ik : w i < w k := by
    rw [hi, hk]
    exact Fin.lt_def.mpr (show 0 < 2 by decide)
  obtain ⟨ε, π_w, hπ⟩ := exists_weyl_conj_bruhatElemPerm hs w
  suffices hconj :
      π_w * ⁅bruhatElemPerm s hij r, bruhatElemPerm s hjk t⁆ * π_w⁻¹ =
        π_w * bruhatElemPerm s hik (r * t) * π_w⁻¹ by
    calc
      ⁅bruhatElemPerm s hij r, bruhatElemPerm s hjk t⁆
        = π_w⁻¹ * (π_w * ⁅bruhatElemPerm s hij r, bruhatElemPerm s hjk t⁆ * π_w⁻¹) * π_w := by
            group
      _ = π_w⁻¹ * (π_w * bruhatElemPerm s hik (r * t) * π_w⁻¹) * π_w := by rw [hconj]
      _ = bruhatElemPerm s hik (r * t) := by group
  have hcomm_conj : π_w * ⁅bruhatElemPerm s hij r, bruhatElemPerm s hjk t⁆ * π_w⁻¹ =
      ⁅π_w * bruhatElemPerm s hij r * π_w⁻¹, π_w * bruhatElemPerm s hjk t * π_w⁻¹⁆ := by
    rw [commutatorElement_def, commutatorElement_def]
    group
  let u_ij : TauCeti.upperUnitriangularGroup (Fin m) F :=
    ⟨TauCeti.transvectionUnit hw_ij.ne ((ε i : F) * r * (((ε j)⁻¹ : Fˣ) : F)),
      transvectionUnit_mem_upperUnitriangular hw_ij _⟩
  let u_jk : TauCeti.upperUnitriangularGroup (Fin m) F :=
    ⟨TauCeti.transvectionUnit hw_jk.ne ((ε j : F) * t * (((ε k)⁻¹ : Fˣ) : F)),
      transvectionUnit_mem_upperUnitriangular hw_jk _⟩
  have hupper_comm : ⁅bruhatLeftUpper (A := A) u_ij, bruhatLeftUpper (A := A) u_jk⁆ =
      bruhatLeftUpper (A := A) ⁅u_ij, u_jk⁆ := by
    have hinv1 : (bruhatLeftUpper (A := A) u_ij)⁻¹ = bruhatLeftUpper u_ij⁻¹ :=
      inv_eq_of_mul_eq_one_right
        (by rw [← bruhatLeftUpper_mul, mul_inv_cancel, bruhatLeftUpper_one])
    have hinv2 : (bruhatLeftUpper (A := A) u_jk)⁻¹ = bruhatLeftUpper u_jk⁻¹ :=
      inv_eq_of_mul_eq_one_right
        (by rw [← bruhatLeftUpper_mul, mul_inv_cancel, bruhatLeftUpper_one])
    rw [commutatorElement_def, hinv1, hinv2, ← bruhatLeftUpper_mul, ← bruhatLeftUpper_mul,
      ← bruhatLeftUpper_mul, ← commutatorElement_def]
  rw [hcomm_conj, hπ hij r, hπ hjk t, hπ hik (r * t),
    bruhatElemPerm_of_lt s hw_ij, bruhatElemPerm_of_lt s hw_jk, bruhatElemPerm_of_lt s hw_ik,
    hupper_comm]
  refine congrArg bruhatLeftUpper (Subtype.ext ?_)
  change ⁅(u_ij : Matrix.GeneralLinearGroup (Fin m) F),
      (u_jk : Matrix.GeneralLinearGroup (Fin m) F)⁆ =
    TauCeti.transvectionUnit hw_ik.ne ((ε i : F) * (r * t) * (((ε k)⁻¹ : Fˣ) : F))
  dsimp only [u_ij, u_jk]
  rw [TauCeti.commutatorElement_transvectionUnit]
  refine congrArg (TauCeti.transvectionUnit hw_ik.ne) ?_
  calc
    (ε i : F) * r * (((ε j)⁻¹ : Fˣ) : F) * ((ε j : F) * t * (((ε k)⁻¹ : Fˣ) : F))
      = (ε i : F) * (r * t) * (((ε k)⁻¹ : Fˣ) : F) *
          ((((ε j)⁻¹ : Fˣ) : F) * (ε j : F)) := by ring
    _ = (ε i : F) * (r * t) * (((ε k)⁻¹ : Fˣ) : F) := by rw [Units.inv_mul, mul_one]

/-- Unstable Steinberg Bruhat representation
`Φ_m : St_m(F) →* Perm (GL (Fin m) F × A)` induced by `bruhatElemPerm` when `Nontrivial Fˣ`
(`thm:bruhat-cocycle-unstable-action`). -/
def bruhatUnstableAct {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) (m : ℕ) :
    PaperLib.Algebra.KTheory.UnstableSteinbergGroup m F →*
      Equiv.Perm (Matrix.GeneralLinearGroup (Fin m) F × A) :=
  PaperLib.Algebra.KTheory.IndexedSteinbergGroup.lift
    (fun {_ _} hij t ↦ bruhatElemPerm s hij t)
    (fun {_ _} hij r t ↦ bruhatElemPerm_add s hij r t)
    (fun {_ _ _ _} hij hkl hjk hil r t ↦ bruhatElemPerm_comm hs hij hkl hjk hil r t)
    (fun {_ _ _} hij hjk hik r t ↦ bruhatElemPerm_chevalley hs hij hjk hik r t)

/-- `bruhatUnstableAct` maps each unstable Steinberg generator `gen hij t` to
`bruhatElemPerm s hij t`. -/
@[simp]
theorem bruhatUnstableAct_gen {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    {i j : Fin m} (hij : i ≠ j) (t : F) :
    bruhatUnstableAct hs m (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij t) =
      bruhatElemPerm s hij t := by
  rw [bruhatUnstableAct, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.lift_gen]

/-- Every image `bruhatUnstableAct hs m x` is left-covariant over `unstSteinbergToGL m F x`. -/
theorem isLeftCovariant_bruhatUnstableAct {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    (x : PaperLib.Algebra.KTheory.UnstableSteinbergGroup m F) :
    IsLeftCovariant s (bruhatUnstableAct hs m x) (unstSteinbergToGL m F x) := by
  have hx : x ∈ Subgroup.closure {y : PaperLib.Algebra.KTheory.UnstableSteinbergGroup m F |
      ∃ (i j : Fin m) (hij : i ≠ j) (t : F), IndexedSteinbergGroup.gen hij t = y} := by
    rw [PaperLib.Algebra.KTheory.IndexedSteinbergGroup.closure_range_gen]
    exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem _ hy =>
      rcases hy with ⟨i, j, hij, t, rfl⟩
      rw [bruhatUnstableAct_gen, unstSteinbergToGL_gen]
      exact isLeftCovariant_bruhatElemPerm hs hij t
  | one =>
      rw [map_one, map_one]
      exact IsLeftCovariant.one s
  | mul _ _ _ _ ih₁ ih₂ =>
      rw [map_mul, map_mul]
      exact ih₁.mul ih₂
  | inv _ _ ih =>
      rw [map_inv, map_inv]
      exact ih.inv

/-- `bruhatUnstableAct` covers `unstSteinbergToGL` on the first factor `GL (Fin m) F`. -/
theorem bruhatUnstableAct_fst {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    (x : UnstableSteinbergGroup m F) (p : Matrix.GeneralLinearGroup (Fin m) F × A) :
    (bruhatUnstableAct hs m x p).1 = unstSteinbergToGL m F x * p.1 :=
  (isLeftCovariant_bruhatUnstableAct hs x).1 p

/-! ### Stabilization compatibility `m ↦ m + 1` -/

omit [Field F] [CommGroup A] [Nontrivial Fˣ] in
private def extendPermLast {m : ℕ} : Equiv.Perm (Fin m) →* Equiv.Perm (Fin (m + 1)) where
  toFun w :=
    { toFun := fun i ↦ Fin.lastCases (Fin.last m) (fun a ↦ (w a).castSucc) i
      invFun := fun i ↦ Fin.lastCases (Fin.last m) (fun a ↦ (w.symm a).castSucc) i
      left_inv := fun i ↦ Fin.lastCases (by simp) (fun a ↦ by simp) i
      right_inv := fun i ↦ Fin.lastCases (by simp) (fun a ↦ by simp) i }
  map_one' := Equiv.ext fun i ↦ Fin.lastCases (by simp) (fun a ↦ by simp) i
  map_mul' _ _ := Equiv.ext fun i ↦ Fin.lastCases (by simp) (fun a ↦ by simp) i

omit [Field F] [CommGroup A] [Nontrivial Fˣ] in
private lemma extendPermLast_castSucc {m : ℕ} (w : Equiv.Perm (Fin m)) (a : Fin m) :
    extendPermLast w a.castSucc = (w a).castSucc := by
  simp [extendPermLast]

omit [Field F] [CommGroup A] [Nontrivial Fˣ] in
private lemma extendPermLast_last {m : ℕ} (w : Equiv.Perm (Fin m)) :
    extendPermLast w (Fin.last m) = Fin.last m := by
  simp [extendPermLast]

omit [Field F] [CommGroup A] [Nontrivial Fˣ] in
private lemma extendPermLast_symm_castSucc {m : ℕ} (w : Equiv.Perm (Fin m)) (a : Fin m) :
    (extendPermLast w).symm a.castSucc = (w.symm a).castSucc := by
  simp [extendPermLast]

omit [Field F] [CommGroup A] [Nontrivial Fˣ] in
private lemma extendPermLast_swap {m : ℕ} (a b : Fin m) :
    extendPermLast (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
  refine Equiv.ext fun i ↦ Fin.lastCases ?_ (fun x ↦ ?_) i
  · rw [extendPermLast_last]
    exact (Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm
      (Fin.castSucc_ne_last b).symm).symm
  · rw [extendPermLast_castSucc]
    simp only [Equiv.swap_apply_def, Fin.castSucc_inj]
    split_ifs
    all_goals rfl

omit [Field F] [CommGroup A] [Nontrivial Fˣ] in
private lemma extendPermLast_swap_mul {m : ℕ} (a b : Fin m) (w : Equiv.Perm (Fin m)) :
    Equiv.swap a.castSucc b.castSucc * extendPermLast w =
      extendPermLast (Equiv.swap a b * w) := by
  rw [map_mul, extendPermLast_swap]

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma titsSign_extendPermLast {m : ℕ} (w : Equiv.Perm (Fin m)) :
    titsSign F (m + 1) (extendPermLast w) = Fin.snoc (titsSign F m w) 1 := by
  funext j
  refine Fin.lastCases ?_ (fun a ↦ ?_) j
  · rw [Fin.snoc_last]
    change (-1 : Fˣ) ^ ((Finset.univ : Finset (Fin (m + 1))).filter fun i ↦
        Fin.last m < i ∧ extendPermLast w i < extendPermLast w (Fin.last m)).card = 1
    have hempty : ((Finset.univ : Finset (Fin (m + 1))).filter fun i ↦
        Fin.last m < i ∧ extendPermLast w i < extendPermLast w (Fin.last m)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h ↦
        (Fin.le_last i).not_gt h.1)
    rw [hempty, pow_zero]
  · rw [Fin.snoc_castSucc]
    change (-1 : Fˣ) ^ ((Finset.univ : Finset (Fin (m + 1))).filter fun i ↦
        a.castSucc < i ∧ extendPermLast w i < extendPermLast w a.castSucc).card =
      (-1 : Fˣ) ^ ((Finset.univ : Finset (Fin m)).filter fun i ↦ a < i ∧ w i < w a).card
    refine congrArg ((-1 : Fˣ) ^ ·) ?_
    symm
    refine Finset.card_bij (fun i _ ↦ i.castSucc) ?_
      (fun _ _ _ _ h ↦ Fin.castSucc_injective m h) ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, extendPermLast_castSucc,
        Fin.castSucc_lt_castSucc_iff] at hi ⊢
      exact hi
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases Fin.eq_castSucc_or_eq_last i with ⟨b, rfl⟩ | rfl
      · refine ⟨b, ?_, rfl⟩
        simp only [extendPermLast_castSucc, Fin.castSucc_lt_castSucc_iff] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hi⟩
      · rw [extendPermLast_last, extendPermLast_castSucc] at hi
        exact absurd hi.2 (Fin.castSucc_lt_last (w a)).not_gt

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma stabilizeGL_diagGL {m : ℕ} (d : Fin m → Fˣ) :
    TauCeti.stabilizeGL F (Nat.le_succ m) (TauCeti.diagGL d) =
      TauCeti.diagGL (Fin.snoc d 1) := by
  ext i j
  rw [TauCeti.coe_stabilizeGL_apply, TauCeti.diagGL_coe]
  refine Fin.lastCases ?_ (fun a ↦ ?_) i
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp
    · simp [(Fin.castSucc_ne_last b).symm]
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [Fin.castSucc_ne_last a]
    · simp [a.isLt, b.isLt, Matrix.diagonal_apply, Fin.castSucc_inj]

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma stabilizeGL_permutationGL {m : ℕ} (w : Equiv.Perm (Fin m)) :
    TauCeti.stabilizeGL F (Nat.le_succ m) (TauCeti.permutationGL w) =
      TauCeti.permutationGL (extendPermLast w) := by
  have perm_entry : ∀ {r : ℕ} (σ : Equiv.Perm (Fin r)) (a b : Fin r),
      (TauCeti.permutationGL (k := F) σ : Matrix (Fin r) (Fin r) F) a b =
        (1 : Matrix (Fin r) (Fin r) F) a (σ b) := fun σ a b ↦ by
    have h := TauCeti.coe_mul_permutationGL_apply
      (1 : Matrix.GeneralLinearGroup (Fin _) F) σ a b
    rwa [one_mul] at h
  ext i j
  rw [TauCeti.coe_stabilizeGL_apply, perm_entry]
  refine Fin.lastCases ?_ (fun a ↦ ?_) i
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [extendPermLast_last, Matrix.one_apply]
    · simp [(Fin.castSucc_ne_last b).symm, extendPermLast_castSucc,
        (Fin.castSucc_ne_last (w b)).symm]
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp [Fin.castSucc_ne_last a, extendPermLast_last]
    · simp [a.isLt, b.isLt, perm_entry, extendPermLast_castSucc, Matrix.one_apply, Fin.ext_iff]

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma stabilizeGL_titsWeyl {m : ℕ} (w : Equiv.Perm (Fin m)) :
    TauCeti.stabilizeGL F (Nat.le_succ m) (titsWeyl F m w) =
      titsWeyl F (m + 1) (extendPermLast w) := by
  change TauCeti.stabilizeGL F (Nat.le_succ m)
      (TauCeti.permutationGL w * TauCeti.diagGL (titsSign F m w)) =
    TauCeti.permutationGL (extendPermLast w) *
      TauCeti.diagGL (titsSign F (m + 1) (extendPermLast w))
  rw [map_mul, stabilizeGL_permutationGL, stabilizeGL_diagGL, titsSign_extendPermLast]

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma stabilizeGL_mem_upperUnitriangular {m : ℕ}
    {u : Matrix.GeneralLinearGroup (Fin m) F}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin m) F) :
    TauCeti.stabilizeGL F (Nat.le_succ m) u ∈ TauCeti.upperUnitriangularGroup (Fin (m + 1)) F := by
  have huU := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [TauCeti.coe_stabilizeGL_apply]
    split_ifs with hlt
    · exact huU.isUpperTriangular (Fin.lt_def.mpr (Fin.lt_def.mp hji))
    · exact Matrix.one_apply_ne hji.ne'
  · rw [TauCeti.coe_stabilizeGL_apply]
    split_ifs with hlt
    · exact huU.apply_diag ⟨i.val, hlt.1⟩
    · exact Matrix.one_apply_eq i

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma stabilizeGL_mem_inversionGroup {m : ℕ} (w : Equiv.Perm (Fin m))
    (j : TauCeti.unitriangularInversionGroup F w) :
    TauCeti.stabilizeGL F (Nat.le_succ m) (j : Matrix.GeneralLinearGroup (Fin m) F) ∈
      TauCeti.unitriangularInversionGroup F (extendPermLast w) := by
  obtain ⟨hjU, hj0⟩ := TauCeti.mem_unitriangularInversionGroup_iff.mp j.2
  rw [TauCeti.mem_unitriangularInversionGroup_iff]
  refine ⟨TauCeti.UpperUnitriangularGroup.mem_iff.mp
    (stabilizeGL_mem_upperUnitriangular (TauCeti.UpperUnitriangularGroup.mem_iff.mpr hjU)),
    fun a b hab hw_ab ↦ ?_⟩
  rw [TauCeti.coe_stabilizeGL_apply]
  split_ifs with hlt
  · let a₀ : Fin m := ⟨a.val, hlt.1⟩
    let b₀ : Fin m := ⟨b.val, hlt.2⟩
    refine hj0 a₀ b₀ (Fin.lt_def.mpr (Fin.lt_def.mp hab)) ?_
    have h1 : (extendPermLast w).symm a = (w.symm a₀).castSucc :=
      (congrArg (extendPermLast w).symm (Fin.ext rfl : a = a₀.castSucc)).trans
        (extendPermLast_symm_castSucc w a₀)
    have h2 : (extendPermLast w).symm b = (w.symm b₀).castSucc :=
      (congrArg (extendPermLast w).symm (Fin.ext rfl : b = b₀.castSucc)).trans
        (extendPermLast_symm_castSucc w b₀)
    rw [h1, h2, Fin.castSucc_lt_castSucc_iff] at hw_ab
    exact hw_ab
  · exact Matrix.one_apply_ne hab.ne

omit [CommGroup A] in
private lemma bruhatCoords_stabilizeGL {m : ℕ} (M : Matrix.GeneralLinearGroup (Fin m) F) :
    bruhatPerm (TauCeti.stabilizeGL F (Nat.le_succ m) M) = extendPermLast (bruhatPerm M) ∧
      bruhatDiag (TauCeti.stabilizeGL F (Nat.le_succ m) M) = Fin.snoc (bruhatDiag M) 1 ∧
      (bruhatLeftUnip (TauCeti.stabilizeGL F (Nat.le_succ m) M) :
        Matrix.GeneralLinearGroup (Fin (m + 1)) F) =
        TauCeti.stabilizeGL F (Nat.le_succ m) (bruhatLeftUnip M) := by
  let j' : TauCeti.unitriangularInversionGroup F (extendPermLast (bruhatPerm M)) :=
    ⟨TauCeti.stabilizeGL F (Nat.le_succ m) (bruhatLeftUnip M),
      stabilizeGL_mem_inversionGroup (bruhatPerm M) (bruhatLeftUnip M)⟩
  let u' : TauCeti.upperUnitriangularGroup (Fin (m + 1)) F :=
    ⟨TauCeti.stabilizeGL F (Nat.le_succ m) (bruhatRightUnip M),
      stabilizeGL_mem_upperUnitriangular (bruhatRightUnip M).2⟩
  have hfac : TauCeti.stabilizeGL F (Nat.le_succ m) M =
      (j' : Matrix.GeneralLinearGroup (Fin (m + 1)) F) *
        titsWeyl F (m + 1) (extendPermLast (bruhatPerm M)) *
        TauCeti.diagGL (Fin.snoc (bruhatDiag M) 1) *
        (u' : Matrix.GeneralLinearGroup (Fin (m + 1)) F) := by
    conv_lhs => rw [bruhat_spec M]
    simp only [map_mul, stabilizeGL_titsWeyl, stabilizeGL_diagGL, j', u']
  obtain ⟨hw, hd, hj, _⟩ := bruhatCoords_eq_of_eq hfac
  exact ⟨hw, hd, hj⟩

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma pairUnits_castSucc_eq_snoc {m : ℕ} (a b : Fin m) (u₁ u₂ : Fˣ) :
    pairUnits a.castSucc b.castSucc u₁ u₂ = Fin.snoc (pairUnits a b u₁ u₂) 1 := by
  funext i
  refine Fin.lastCases ?_ (fun x ↦ ?_) i
  · rw [Fin.snoc_last, pairUnits_eval]
    simp [(Fin.castSucc_ne_last a).symm, (Fin.castSucc_ne_last b).symm]
  · rw [Fin.snoc_castSucc, pairUnits_eval, pairUnits_eval]
    simp [Fin.castSucc_inj]

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma snoc_one_comp_extendPermLast {m : ℕ} (u : Fin m → Fˣ) (w : Equiv.Perm (Fin m)) :
    Fin.snoc u 1 ∘ ⇑(extendPermLast w) = Fin.snoc (u ∘ ⇑w) 1 := by
  funext i
  refine Fin.lastCases ?_ (fun x ↦ ?_) i
  · simp [Function.comp_apply, extendPermLast_last]
  · simp [Function.comp_apply, extendPermLast_castSucc]

private lemma bruhatLeftWeylFactor_stabilizeGL {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    {m : ℕ} (l : ℕ) (hl : l + 1 < m) (M : Matrix.GeneralLinearGroup (Fin m) F) :
    bruhatLeftWeylFactor s l (Nat.lt_succ_of_lt hl) (TauCeti.stabilizeGL F (Nat.le_succ m) M) =
      bruhatLeftWeylFactor s l hl M := by
  let l₀ : Fin m := ⟨l, by omega⟩
  let l' : Fin m := ⟨l + 1, hl⟩
  have hl'1 : l + 1 < m + 1 := Nat.lt_succ_of_lt hl
  obtain ⟨hw, hd, hj⟩ := bruhatCoords_stabilizeGL M
  have hr_eq : ((bruhatLeftUnip (TauCeti.stabilizeGL F (Nat.le_succ m) M) :
      Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) F) l₀.castSucc l'.castSucc =
      ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
        Matrix (Fin m) (Fin m) F) l₀ l' := by
    rw [hj, TauCeti.coe_stabilizeGL_apply]
    simp [l₀.isLt, l'.isLt]
  have hlt_iff : (extendPermLast (bruhatPerm M)).symm l₀.castSucc <
      (extendPermLast (bruhatPerm M)).symm l'.castSucc ↔
      (bruhatPerm M).symm l₀ < (bruhatPerm M).symm l' := by
    rw [extendPermLast_symm_castSucc, extendPermLast_symm_castSucc, Fin.castSucc_lt_castSucc_iff]
  rw [bruhatLeftWeylFactor_eq s l hl'1 _ l₀.castSucc l'.castSucc rfl rfl,
    bruhatLeftWeylFactor_eq s l hl M l₀ l' rfl rfl]
  by_cases hr : ((bruhatLeftUnip M : Matrix.GeneralLinearGroup (Fin m) F) :
      Matrix (Fin m) (Fin m) F) l₀ l' = 0
  · have hr' : ((bruhatLeftUnip (TauCeti.stabilizeGL F (Nat.le_succ m) M) :
        Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) l₀.castSucc l'.castSucc = 0 := hr_eq.trans hr
    simp only [hr, hr', ↓reduceDIte, hw, hlt_iff]
    split_ifs with hlt
    · rfl
    · rw [hd, extendPermLast_swap_mul, pairUnits_castSucc_eq_snoc,
        snoc_one_comp_extendPermLast, torusCocycle_snoc_one hs,
        weylTorusCocycle_extend_snoc_one s m (Equiv.swap l₀ l' * bruhatPerm M) _
          (extendPermLast (Equiv.swap l₀ l' * bruhatPerm M))
          (extendPermLast_castSucc _) (extendPermLast_last _)]
  · have hr' : ((bruhatLeftUnip (TauCeti.stabilizeGL F (Nat.le_succ m) M) :
        Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) l₀.castSucc l'.castSucc ≠ 0 := hr_eq ▸ hr
    have hu_mk : Units.mk0 _ hr' = Units.mk0 _ hr := Units.ext hr_eq
    simp only [hr, hr', ↓reduceDIte, hw, hd, hu_mk, pairUnits_castSucc_eq_snoc,
      snoc_one_comp_extendPermLast, torusCocycle_snoc_one hs,
      weylTorusCocycle_extend_snoc_one s m (bruhatPerm M) _
        (extendPermLast (bruhatPerm M)) (extendPermLast_castSucc _) (extendPermLast_last _)]

omit [Field F] [CommGroup A] [Nontrivial Fˣ] in
private lemma perm_inv_intertwine {X Y : Type*} (f : X → Y) (πX : Equiv.Perm X)
    (πY : Equiv.Perm Y) (h : ∀ x, πY (f x) = f (πX x)) (x : X) :
    πY⁻¹ (f x) = f (πX⁻¹ x) := by
  apply πY.injective
  have hY : πY (πY⁻¹ (f x)) = f x := by
    change (πY * πY⁻¹) (f x) = f x
    simp
  have hX : πX (πX⁻¹ x) = x := by
    change (πX * πX⁻¹) x = x
    simp
  rw [hY, h, hX]

private lemma bruhatLeftWeyl_intertwine_stabilize {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    {m : ℕ} (l : ℕ) (hl : l + 1 < m) (p : Matrix.GeneralLinearGroup (Fin m) F × A) :
    bruhatLeftWeyl s l (Nat.lt_succ_of_lt hl)
        (TauCeti.stabilizeGL F (Nat.le_succ m) p.1, p.2) =
      (TauCeti.stabilizeGL F (Nat.le_succ m) (bruhatLeftWeyl s l hl p).1,
        (bruhatLeftWeyl s l hl p).2) := by
  rw [bruhatLeftWeyl_apply, bruhatLeftWeyl_apply, bruhatLeftWeylFactor_stabilizeGL hs l hl p.1]
  refine Prod.ext ?_ rfl
  rw [map_mul, stabilizeGL_titsWeyl, extendPermLast_swap]
  rfl

private lemma bruhatElemPerm_intertwine_stabilize {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    {m : ℕ} :
    ∀ (d : ℕ) {i j : Fin m} (hij : i ≠ j), i.val - j.val ≤ d → ∀ (t : F)
      (p : Matrix.GeneralLinearGroup (Fin m) F × A),
      bruhatElemPerm s ((Fin.castLE_injective (Nat.le_succ m)).ne hij) t
          (TauCeti.stabilizeGL F (Nat.le_succ m) p.1, p.2) =
        (TauCeti.stabilizeGL F (Nat.le_succ m) (bruhatElemPerm s hij t p).1,
          (bruhatElemPerm s hij t p).2)
  | 0, i, j, hij, hd, t, p => by
      have hlt : i < j := Fin.lt_def.mpr (by
        have hne := Fin.val_ne_of_ne hij
        omega)
      have hlt' : Fin.castLE (Nat.le_succ m) i < Fin.castLE (Nat.le_succ m) j := hlt
      rw [bruhatElemPerm_of_lt s hlt' t, bruhatElemPerm_of_lt s hlt t,
        bruhatLeftUpper_apply, bruhatLeftUpper_apply]
      exact Prod.ext (by rw [map_mul, TauCeti.stabilizeGL_transvectionUnit]) rfl
  | d + 1, i, j, hij, hd, t, p => by
      have hi_lt := i.isLt
      have hj_lt_m := j.isLt
      let f : Matrix.GeneralLinearGroup (Fin m) F × A →
          Matrix.GeneralLinearGroup (Fin (m + 1)) F × A :=
        fun q ↦ (TauCeti.stabilizeGL F (Nat.le_succ m) q.1, q.2)
      change bruhatElemPerm s ((Fin.castLE_injective (Nat.le_succ m)).ne hij) t (f p) =
        f (bruhatElemPerm s hij t p)
      by_cases hlt : i < j
      · exact bruhatElemPerm_intertwine_stabilize hs 0 hij (by omega) t p
      · rcases eq_or_lt_of_le (show j.val + 1 ≤ i.val by
            have hle := not_lt.mp (mt Fin.lt_def.mpr hlt)
            have hne := Fin.val_ne_of_ne hij
            omega) with hadj | hstep
        · have hj_lt : j < ⟨j.val + 1, hadj.symm ▸ i.isLt⟩ :=
            Fin.lt_def.mpr (Nat.lt_succ_self j.val)
          have hadj' : (Fin.castLE (Nat.le_succ m) i).val =
              (Fin.castLE (Nat.le_succ m) j).val + 1 := hadj.symm
          rw [bruhatElemPerm_adj_gt s ((Fin.castLE_injective (Nat.le_succ m)).ne hij) hadj' t,
            bruhatElemPerm_adj_gt s hij hadj.symm t]
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          have h1 := perm_inv_intertwine f (bruhatLeftWeyl s j.val (hadj.symm ▸ i.isLt))
            (bruhatLeftWeyl s j.val (Nat.lt_succ_of_lt (hadj.symm ▸ i.isLt)))
            (bruhatLeftWeyl_intertwine_stabilize hs j.val (hadj.symm ▸ i.isLt)) p
          have h2 := bruhatElemPerm_intertwine_stabilize hs 0 hj_lt.ne (by omega) (-t)
            ((bruhatLeftWeyl s j.val (hadj.symm ▸ i.isLt))⁻¹ p)
          have h3 := bruhatLeftWeyl_intertwine_stabilize hs j.val (hadj.symm ▸ i.isLt)
            (bruhatElemPerm s hj_lt.ne (-t) ((bruhatLeftWeyl s j.val (hadj.symm ▸ i.isLt))⁻¹ p))
          change bruhatLeftWeyl s j.val _ (bruhatElemPerm s _ (-t)
              ((bruhatLeftWeyl s j.val _)⁻¹ (f p))) = _
          rw [bruhatLeftWeyl_congr s rfl _ (Nat.lt_succ_of_lt (hadj.symm ▸ i.isLt)), h1,
            bruhatElemPerm_congr s rfl rfl _
              ((Fin.castLE_injective (Nat.le_succ m)).ne hj_lt.ne) rfl]
          exact (congrArg (bruhatLeftWeyl s j.val _) h2).trans h3
        · let i' : Fin m := ⟨i.val - 1, by omega⟩
          have hi'j : i' ≠ j := Fin.ne_of_val_ne (show i.val - 1 ≠ j.val by omega)
          have hstep' : (Fin.castLE (Nat.le_succ m) j).val + 1 <
              (Fin.castLE (Nat.le_succ m) i).val := hstep
          rw [bruhatElemPerm_step_gt s ((Fin.castLE_injective (Nat.le_succ m)).ne hij) hstep' t,
            bruhatElemPerm_step_gt s hij hstep t]
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          have hl : (i.val - 1) + 1 < m := by omega
          have hd_i' : i'.val - j.val ≤ d := show (i.val - 1) - j.val ≤ d by omega
          have h1 := perm_inv_intertwine f (bruhatLeftWeyl s (i.val - 1) hl)
            (bruhatLeftWeyl s (i.val - 1) (Nat.lt_succ_of_lt hl))
            (bruhatLeftWeyl_intertwine_stabilize hs (i.val - 1) hl) p
          have h2 := bruhatElemPerm_intertwine_stabilize hs d hi'j hd_i' (-t)
            ((bruhatLeftWeyl s (i.val - 1) hl)⁻¹ p)
          have h3 := bruhatLeftWeyl_intertwine_stabilize hs (i.val - 1) hl
            (bruhatElemPerm s hi'j (-t) ((bruhatLeftWeyl s (i.val - 1) hl)⁻¹ p))
          change bruhatLeftWeyl s (i.val - 1) _ (bruhatElemPerm s _ (-t)
              ((bruhatLeftWeyl s (i.val - 1) _)⁻¹ (f p))) = _
          rw [bruhatLeftWeyl_congr s rfl _ (Nat.lt_succ_of_lt hl), h1,
            bruhatElemPerm_congr s rfl rfl _
              ((Fin.castLE_injective (Nat.le_succ m)).ne hi'j) rfl]
          exact (congrArg (bruhatLeftWeyl s (i.val - 1) _) h2).trans h3

private lemma bruhatUnstableAct_intertwine_stabilize {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    {m : ℕ} (x : PaperLib.Algebra.KTheory.UnstableSteinbergGroup m F)
    (p : Matrix.GeneralLinearGroup (Fin m) F × A) :
    bruhatUnstableAct hs (m + 1) (UnstableSteinbergGroup.stabilize (Nat.le_succ m) x)
        (TauCeti.stabilizeGL F (Nat.le_succ m) p.1, p.2) =
      (TauCeti.stabilizeGL F (Nat.le_succ m) (bruhatUnstableAct hs m x p).1,
        (bruhatUnstableAct hs m x p).2) := by
  let f : Matrix.GeneralLinearGroup (Fin m) F × A →
      Matrix.GeneralLinearGroup (Fin (m + 1)) F × A :=
    fun q ↦ (TauCeti.stabilizeGL F (Nat.le_succ m) q.1, q.2)
  change bruhatUnstableAct hs (m + 1)
      (PaperLib.Algebra.KTheory.UnstableSteinbergGroup.stabilize (Nat.le_succ m) x) (f p) =
    f (bruhatUnstableAct hs m x p)
  have hx : x ∈ Subgroup.closure {y : PaperLib.Algebra.KTheory.UnstableSteinbergGroup m F |
      ∃ (i j : Fin m) (hij : i ≠ j) (t : F), IndexedSteinbergGroup.gen hij t = y} := by
    rw [PaperLib.Algebra.KTheory.IndexedSteinbergGroup.closure_range_gen]
    exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction generalizing p with
  | mem _ hy =>
      rcases hy with ⟨i, j, hij, t, rfl⟩
      rw [PaperLib.Algebra.KTheory.UnstableSteinbergGroup.stabilize_gen, bruhatUnstableAct_gen,
        bruhatUnstableAct_gen]
      exact bruhatElemPerm_intertwine_stabilize hs (i.val - j.val) hij le_rfl t p
  | one =>
      simp
  | mul x₁ x₂ _ _ ih₁ ih₂ =>
      simp only [map_mul, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [ih₂ p, ih₁]
  | inv x₁ _ ih =>
      simp only [map_inv]
      exact perm_inv_intertwine f (bruhatUnstableAct hs m x₁)
        (bruhatUnstableAct hs (m + 1)
          (PaperLib.Algebra.KTheory.UnstableSteinbergGroup.stabilize (Nat.le_succ m) x₁))
        (fun q ↦ ih q) p

/-- **Stabilization Invariance of `bruhatUnstableAct`** (`thm:bruhat-cocycle-unstable-action`):
evaluating `bruhatUnstableAct` at `(1, 1)` has identical `A`-coordinate before and after matrix
stabilization `m ↦ m + 1`. -/
theorem bruhatUnstableAct_stabilize_apply_one {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    (x : PaperLib.Algebra.KTheory.UnstableSteinbergGroup m F) :
    (bruhatUnstableAct hs (m + 1)
      (PaperLib.Algebra.KTheory.UnstableSteinbergGroup.stabilize (Nat.le_succ m) x) (1, 1)).2 =
      (bruhatUnstableAct hs m x (1, 1)).2 := by
  have h := congrArg Prod.snd (bruhatUnstableAct_intertwine_stabilize hs x (1, 1))
  simpa using h

/-! ### Rank-one `SL(2, F) ↪ GL (Fin 2) F` comparison -/

omit [CommGroup A] [Nontrivial Fˣ] in
private def sl2ToGL : SL(2, F) →* Matrix.GeneralLinearGroup (Fin 2) F where
  toFun g := Matrix.GeneralLinearGroup.mk'' g.1 (g.2.symm ▸ isUnit_one)
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma coe_sl2ToGL (g : SL(2, F)) :
    ((sl2ToGL g : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = g.1 := by rfl

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma gl2_ext {M N : Matrix.GeneralLinearGroup (Fin 2) F}
    (h00 : (M : Matrix (Fin 2) (Fin 2) F) 0 0 = (N : Matrix (Fin 2) (Fin 2) F) 0 0)
    (h01 : (M : Matrix (Fin 2) (Fin 2) F) 0 1 = (N : Matrix (Fin 2) (Fin 2) F) 0 1)
    (h10 : (M : Matrix (Fin 2) (Fin 2) F) 1 0 = (N : Matrix (Fin 2) (Fin 2) F) 1 0)
    (h11 : (M : Matrix (Fin 2) (Fin 2) F) 1 1 = (N : Matrix (Fin 2) (Fin 2) F) 1 1) :
    M = N := by
  apply Units.ext
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma sl2UpperPerm_eval (t : F) (p : SL(2, F) × A) :
    sl2UpperPerm t p = (sl2Transv01 t * p.1, p.2) := by rfl

omit [Nontrivial Fˣ] in
private lemma sl2WeylPerm_eval (s : Fˣ → Fˣ → A) (p : SL(2, F) × A) :
    sl2WeylPerm s p = (sl2WeylS0 F * p.1, p.2 * sl2WeylFactor s p.1) := by rfl

omit [Nontrivial Fˣ] in
private lemma sl2LowerPerm_eval (s : Fˣ → Fˣ → A) (t : F) :
    sl2LowerPerm s t = sl2WeylPerm s * sl2UpperPerm (-t) * (sl2WeylPerm s)⁻¹ := by rfl

omit [Nontrivial Fˣ] in
private lemma sl2WeylFactor_def (s : Fˣ → Fˣ → A) (g : SL(2, F)) :
    sl2WeylFactor s g = by
      classical
      exact if hc : IsUnit (-g.1 1 0) then
        s (if ha : IsUnit (-g.1 0 0) then ha.unit else -1) hc.unit
      else 1 := by rfl

omit [Nontrivial Fˣ] in
private lemma sl2BruhatAct_gen_eval (s : Fˣ → Fˣ → A) {i j : Fin 2} (hij : i ≠ j) (t : F) :
    sl2BruhatAct s (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij t) =
      if (i : ℕ) < j then sl2UpperPerm t else sl2LowerPerm s t :=
  @PaperLib.Algebra.KTheory.IndexedSteinbergGroup.lift_gen (Fin 2) F _ (Equiv.Perm (SL(2, F) × A)) _
    (fun {a b} _ r ↦ if (a : ℕ) < b then sl2UpperPerm r else sl2LowerPerm s r) _ _ _ i j hij t

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma sl2Transv01_coe (t : F) :
    (sl2Transv01 t).1 =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then t else 0 := by rfl

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma sl2WeylS0_coe :
    (sl2WeylS0 F).1 =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
        rfl

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma sl2ToGL_transv01 (t : F) :
    sl2ToGL (sl2Transv01 t) = TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) t := by
  refine gl2_ext ?_ ?_ ?_ ?_
  all_goals simp [coe_sl2ToGL, sl2Transv01_coe, TauCeti.coe_transvectionUnit_eq_one_add_single]

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma sl2ToGL_weylS0 :
    sl2ToGL (sl2WeylS0 F) = titsWeyl F 2 (Equiv.swap (0 : Fin 2) 1) := by
  rw [titsWeyl_swap_eq_transvectionWeylElement F (k := 0) (k' := 1) rfl,
    TauCeti.transvectionWeylElement_def]
  refine gl2_ext ?_ ?_ ?_ ?_
  all_goals
    simp [coe_sl2ToGL, sl2WeylS0_coe, TauCeti.coe_transvectionUnit_eq_one_add_single,
      Matrix.mul_apply, Fin.sum_univ_two]

omit [CommGroup A] [Nontrivial Fˣ] in
private lemma sl2ToGL_bruhat_swap {g : SL(2, F)} (hc : g.1 1 0 ≠ 0) :
    let uc : Fˣ := Units.mk0 (g.1 1 0) hc
    let h01 : (0 : Fin 2) ≠ 1 := by decide
    sl2ToGL g =
      TauCeti.transvectionUnit h01 (g.1 0 0 * (↑uc⁻¹ : F)) *
        titsWeyl F 2 (Equiv.swap (0 : Fin 2) 1) *
        TauCeti.diagGL (pairUnits (0 : Fin 2) 1 (-uc) (-uc⁻¹)) *
        TauCeti.transvectionUnit h01 ((↑uc⁻¹ : F) * g.1 1 1) := by
  intro uc h01
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have hd := g.2
    rwa [Matrix.det_fin_two] at hd
  have h01_eq : g.1 0 1 = g.1 0 0 * ((g.1 1 0)⁻¹ * g.1 1 1) - (g.1 1 0)⁻¹ := by
    have hprod : g.1 0 1 * g.1 1 0 = g.1 0 0 * g.1 1 1 - 1 := by
      calc
        g.1 0 1 * g.1 1 0 = g.1 0 0 * g.1 1 1 - (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) := by
          ring
        _ = g.1 0 0 * g.1 1 1 - 1 := by rw [hdet]
    apply mul_right_cancel₀ hc
    calc
      g.1 0 1 * g.1 1 0 = g.1 0 0 * g.1 1 1 - 1 := hprod
      _ = g.1 0 0 * (((g.1 1 0)⁻¹ * g.1 1 0) * g.1 1 1) - (g.1 1 0)⁻¹ * g.1 1 0 := by
          rw [inv_mul_cancel₀ hc, one_mul]
      _ = (g.1 0 0 * ((g.1 1 0)⁻¹ * g.1 1 1) - (g.1 1 0)⁻¹) * g.1 1 0 := by ring
  rw [← sl2ToGL_weylS0]
  refine gl2_ext ?_ ?_ ?_ ?_
  · simp [coe_sl2ToGL, sl2WeylS0_coe, TauCeti.diagGL_coe,
      TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.mul_apply, Fin.sum_univ_two,
      pairUnits_eval, uc, inv_mul_cancel_right₀ hc]
  · rw [coe_sl2ToGL, h01_eq]
    simp [coe_sl2ToGL, sl2WeylS0_coe, TauCeti.diagGL_coe,
      TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.mul_apply, Fin.sum_univ_two,
      pairUnits_eval, uc, inv_mul_cancel_right₀ hc, sub_eq_add_neg]
  · simp [coe_sl2ToGL, sl2WeylS0_coe, TauCeti.diagGL_coe,
      TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.mul_apply, Fin.sum_univ_two,
      pairUnits_eval, uc]
  · simp [coe_sl2ToGL, sl2WeylS0_coe, TauCeti.diagGL_coe,
      TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.mul_apply, Fin.sum_univ_two,
      pairUnits_eval, uc, mul_inv_cancel_left₀ hc]

private lemma bruhatLeftWeylFactor_sl2ToGL {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    (g : SL(2, F)) :
    bruhatLeftWeylFactor s 0 (by decide) (sl2ToGL g) = sl2WeylFactor s g := by
  classical
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have hd := g.2
    rwa [Matrix.det_fin_two] at hd
  have h01_lt : (0 : Fin 2) < 1 := by decide
  by_cases hc : g.1 1 0 = 0
  · have hae : g.1 0 0 * g.1 1 1 = 1 := by
      rw [hc, mul_zero, sub_zero] at hdet
      exact hdet
    have ha : g.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hae
    have h11 : g.1 1 1 = (g.1 0 0)⁻¹ :=
      eq_inv_of_mul_eq_one_right (mul_comm (g.1 0 0) (g.1 1 1) ▸ hae)
    let ua : Fˣ := Units.mk0 (g.1 0 0) ha
    let j₁ : TauCeti.unitriangularInversionGroup F (1 : Equiv.Perm (Fin 2)) := 1
    let u_r : TauCeti.upperUnitriangularGroup (Fin 2) F :=
      ⟨TauCeti.transvectionUnit h01_lt.ne ((↑ua⁻¹ : F) * g.1 0 1),
        transvectionUnit_mem_upperUnitriangular h01_lt _⟩
    have hfac : sl2ToGL g =
        (j₁ : Matrix.GeneralLinearGroup (Fin 2) F) *
          titsWeyl F 2 1 * TauCeti.diagGL (pairUnits 0 1 ua ua⁻¹) *
          (u_r : Matrix.GeneralLinearGroup (Fin 2) F) := by
      refine gl2_ext ?_ ?_ ?_ ?_
      · simp [j₁, u_r, coe_sl2ToGL, TauCeti.diagGL_coe,
          TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.mul_apply, Fin.sum_univ_two,
          pairUnits_eval, ua]
      · simp [j₁, u_r, coe_sl2ToGL, TauCeti.diagGL_coe,
          TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.mul_apply, Fin.sum_univ_two,
          pairUnits_eval, ua, mul_inv_cancel_left₀ ha]
      · simp [j₁, u_r, coe_sl2ToGL, TauCeti.diagGL_coe,
          TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.mul_apply, Fin.sum_univ_two,
          pairUnits_eval, hc]
      · rw [coe_sl2ToGL, h11]
        simp [j₁, u_r, TauCeti.diagGL_coe, TauCeti.coe_transvectionUnit_eq_one_add_single,
          Matrix.mul_apply, Fin.sum_univ_two, pairUnits_eval, ua]
    obtain ⟨hw, _, hj, _⟩ := bruhatCoords_eq_of_eq hfac
    have hr0 : ((bruhatLeftUnip (sl2ToGL g) : Matrix.GeneralLinearGroup (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
      rw [hj]
      exact Matrix.one_apply_ne h01_lt.ne
    have hlt1 : (1 : Equiv.Perm (Fin 2)).symm 0 < (1 : Equiv.Perm (Fin 2)).symm 1 := h01_lt
    rw [bruhatLeftWeylFactor_eq s 0 (by decide) (sl2ToGL g) 0 1 rfl rfl, sl2WeylFactor_def]
    simp [hr0, hw, hlt1, hc]
  · let uc : Fˣ := Units.mk0 (g.1 1 0) hc
    let s₀ := Equiv.swap (0 : Fin 2) 1
    let d := pairUnits (0 : Fin 2) 1 (-uc) (-uc⁻¹)
    let u_r : TauCeti.upperUnitriangularGroup (Fin 2) F :=
      ⟨TauCeti.transvectionUnit h01_lt.ne ((↑uc⁻¹ : F) * g.1 1 1),
        transvectionUnit_mem_upperUnitriangular h01_lt _⟩
    have hj_mem : ∀ r : F, TauCeti.transvectionUnit h01_lt.ne r ∈
        TauCeti.unitriangularInversionGroup F s₀ := fun r ↦ by
      rw [TauCeti.mem_unitriangularInversionGroup_iff]
      refine ⟨TauCeti.UpperUnitriangularGroup.mem_iff.mp
        (transvectionUnit_mem_upperUnitriangular h01_lt r), fun x y hxy hsw ↦ ?_⟩
      fin_cases x
      · fin_cases y
        · exact absurd hxy (lt_irrefl 0)
        · exact absurd hsw (by decide)
      · fin_cases y
        · exact absurd hxy (by decide)
        · exact absurd hxy (lt_irrefl 1)
    let j_r : TauCeti.unitriangularInversionGroup F s₀ :=
      ⟨TauCeti.transvectionUnit h01_lt.ne (g.1 0 0 * (↑uc⁻¹ : F)), hj_mem _⟩
    have hfac : sl2ToGL g =
        (j_r : Matrix.GeneralLinearGroup (Fin 2) F) *
          titsWeyl F 2 s₀ * TauCeti.diagGL d * (u_r : Matrix.GeneralLinearGroup (Fin 2) F) :=
      sl2ToGL_bruhat_swap hc
    obtain ⟨hw, hd, hj, _⟩ := bruhatCoords_eq_of_eq hfac
    have hr_eq : ((bruhatLeftUnip (sl2ToGL g) : Matrix.GeneralLinearGroup (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F) 0 1 = g.1 0 0 * (↑uc⁻¹ : F) := by
      rw [hj]
      dsimp only [j_r]
      rw [TauCeti.coe_transvectionUnit_eq_one_add_single]
      simp
    have hd0 : d 0 = -uc := by simp [d, pairUnits_eval]
    have hcu : IsUnit (-g.1 1 0) := (neg_ne_zero.mpr hc).isUnit
    by_cases ha : g.1 0 0 = 0
    · have hr0 : ((bruhatLeftUnip (sl2ToGL g) : Matrix.GeneralLinearGroup (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
        rw [hr_eq, ha, zero_mul]
      have hnot_lt : ¬((Equiv.swap (0 : Fin 2) 1).symm 0 <
          (Equiv.swap (0 : Fin 2) 1).symm 1) := by decide
      have hp_inv : (pairUnits (0 : Fin 2) 1 (-1 : Fˣ) (-1 : Fˣ) ∘ ⇑(1 : Equiv.Perm (Fin 2))) =
          pairUnits 0 1 (-1 : Fˣ) (-1 : Fˣ)⁻¹ := by
        funext x
        fin_cases x
        · simp [pairUnits_eval]
        · simp [pairUnits_eval]
      have hau : ¬IsUnit (-g.1 0 0) := by simp [ha]
      rw [bruhatLeftWeylFactor_eq s 0 (by decide) (sl2ToGL g) 0 1 rfl rfl, sl2WeylFactor_def]
      simp only [hr0, ↓reduceDIte, hw, s₀, hnot_lt, ↓reduceIte, hd, hcu, hau]
      rw [Equiv.swap_mul_self, weylTorusCocycle_one, one_mul, hp_inv,
        torusCocycle_pairUnits_left hs (k₀ := 0) (k' := 1) rfl (-1) d, hd0]
      exact congrArg (s (-1)) (Units.ext (by simp [uc]))
    · let ua : Fˣ := Units.mk0 (g.1 0 0) ha
      let ur : Fˣ := ua * uc⁻¹
      have hr_ur : ((bruhatLeftUnip (sl2ToGL g) : Matrix.GeneralLinearGroup (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F) 0 1 = (ur : F) := hr_eq
      have hr_ne : ((bruhatLeftUnip (sl2ToGL g) : Matrix.GeneralLinearGroup (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F) 0 1 ≠ 0 := hr_ur ▸ ur.ne_zero
      have hmk_ur : Units.mk0 _ hr_ne = ur := Units.ext hr_ur
      have hp_comp : (pairUnits (0 : Fin 2) 1 (-ur⁻¹) (-ur) ∘ ⇑s₀) =
          pairUnits 0 1 (-ur) (-ur)⁻¹ := by
        funext x
        fin_cases x
        · simp [s₀, pairUnits_eval]
        · simp [s₀, pairUnits_eval]
      have hw_sw : weylTorusCocycle s 2 s₀ (pairUnits 0 1 (-ur⁻¹) (-ur)) = 1 := by
        rw [weylTorusCocycle_swap s (k := 0) (k' := 1) rfl]
        have hp0 : pairUnits (0 : Fin 2) 1 (-ur⁻¹) (-ur) 0 = -ur⁻¹ := by simp [pairUnits_eval]
        have hp1 : pairUnits (0 : Fin 2) 1 (-ur⁻¹) (-ur) 1 = -ur := by simp [pairUnits_eval]
        rw [hp0, hp1, neg_neg]
        exact (steinberg_neg_inv hs ur).1
      have hau : IsUnit (-g.1 0 0) := (neg_ne_zero.mpr ha).isUnit
      rw [bruhatLeftWeylFactor_eq s 0 (by decide) (sl2ToGL g) 0 1 rfl rfl, sl2WeylFactor_def]
      simp only [hr_ne, ↓reduceDIte, hw, hd, hmk_ur, hcu, hau]
      rw [hw_sw, one_mul, hp_comp,
        torusCocycle_pairUnits_left hs (k₀ := 0) (k' := 1) rfl (-ur) d, hd0]
      have hur_split : (-ur : Fˣ) = (-ua) * uc⁻¹ := Units.ext (by simp [ur])
      rw [hur_split, hs.map_mul_left, (steinberg_neg_inv hs uc).2.2.2, mul_one]
      exact congrArg₂ s (Units.ext (by simp [ua])) (Units.ext (by simp [uc]))

private lemma bruhatUnstableAct_two_sl2 {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    (x : PaperLib.Algebra.KTheory.UnstableSteinbergGroup 2 F) (p : SL(2, F) × A) :
    bruhatUnstableAct hs 2 x (sl2ToGL p.1, p.2) =
      (sl2ToGL (sl2BruhatAct s x p).1, (sl2BruhatAct s x p).2) := by
  let f : SL(2, F) × A → Matrix.GeneralLinearGroup (Fin 2) F × A :=
    fun q ↦ (sl2ToGL q.1, q.2)
  change bruhatUnstableAct hs 2 x (f p) = f (sl2BruhatAct s x p)
  have hup : ∀ (t : F) (q : SL(2, F) × A),
      bruhatLeftUpper ⟨TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) t,
        transvectionUnit_mem_upperUnitriangular (by decide) t⟩ (f q) = f (sl2UpperPerm t q) := by
    intro t q
    rw [bruhatLeftUpper_apply, sl2UpperPerm_eval]
    refine Prod.ext ?_ rfl
    dsimp only [f]
    rw [map_mul, sl2ToGL_transv01]
  have hweyl : ∀ q : SL(2, F) × A,
      bruhatLeftWeyl s 0 (by decide) (f q) = f (sl2WeylPerm s q) := by
    intro q
    rw [bruhatLeftWeyl_apply, sl2WeylPerm_eval]
    refine Prod.ext ?_ ?_
    · dsimp only [f]
      rw [map_mul, sl2ToGL_weylS0]
      rfl
    · dsimp only [f]
      rw [bruhatLeftWeylFactor_sl2ToGL hs q.1]
  have hx : x ∈ Subgroup.closure {y : PaperLib.Algebra.KTheory.UnstableSteinbergGroup 2 F |
      ∃ (i j : Fin 2) (hij : i ≠ j) (t : F), IndexedSteinbergGroup.gen hij t = y} := by
    rw [PaperLib.Algebra.KTheory.IndexedSteinbergGroup.closure_range_gen]
    exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction generalizing p with
  | mem _ hy =>
      rcases hy with ⟨i, j, hij, t, rfl⟩
      rw [bruhatUnstableAct_gen, sl2BruhatAct_gen_eval]
      fin_cases i
      · fin_cases j
        · exact absurd rfl hij
        · dsimp only
          rw [bruhatElemPerm_of_lt s (by decide : (0 : Fin 2) < 1) t]
          exact hup t p
      · fin_cases j
        · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Nat.not_lt_zero, ↓reduceIte]
          rw [bruhatElemPerm_adj_gt s hij rfl t, sl2LowerPerm_eval]
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          have h1 := perm_inv_intertwine f (sl2WeylPerm s) (bruhatLeftWeyl s 0 (by decide)) hweyl p
          have h2 := hup (-t) ((sl2WeylPerm s)⁻¹ p)
          have h3 := hweyl (sl2UpperPerm (-t) ((sl2WeylPerm s)⁻¹ p))
          rw [bruhatElemPerm_of_lt s (by decide : (0 : Fin 2) < 1) (-t), h1, h2, h3]
        · exact absurd rfl hij
  | one =>
      simp
  | mul x₁ x₂ _ _ ih₁ ih₂ =>
      simp only [map_mul, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [ih₂ p, ih₁]
  | inv x₁ _ ih =>
      simp only [map_inv]
      exact perm_inv_intertwine f (sl2BruhatAct s x₁) (bruhatUnstableAct hs 2 x₁)
        (fun q ↦ ih q) p

end NontrivialSteinberg

/-! ### Unconditional unstable kernel homomorphism and rank-one recovery -/

/-- Unconditional central `A`-coordinate evaluated at `(1, 1)` on `St_m(F)` associated to a
Steinberg symbol `s : Fˣ → Fˣ → A` (`1` when `Fˣ` is trivial). -/
def unstCocycleCoord {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) (m : ℕ)
    (x : PaperLib.Algebra.KTheory.UnstableSteinbergGroup m F) : A := by
  classical
  exact if h : Nontrivial Fˣ then
    (@bruhatUnstableAct F A _ _ h s hs m x (1, 1)).2
  else 1

private lemma unstCocycleCoord_stabilize_succ {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    (m : ℕ) (x : PaperLib.Algebra.KTheory.UnstableSteinbergGroup m F) :
    unstCocycleCoord hs (m + 1)
      (PaperLib.Algebra.KTheory.UnstableSteinbergGroup.stabilize (Nat.le_succ m) x) =
      unstCocycleCoord hs m x := by
  classical
  by_cases h : Nontrivial Fˣ
  · simp only [unstCocycleCoord, h, ↓reduceDIte]
    exact @bruhatUnstableAct_stabilize_apply_one F A _ _ h s hs m x
  · simp [unstCocycleCoord, h]

/-- Stabilization invariance of `unstCocycleCoord hs` for all `m ≤ n`. -/
theorem unstCocycleCoord_stabilize {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    {m n : ℕ} (hmn : m ≤ n) (x : PaperLib.Algebra.KTheory.UnstableSteinbergGroup m F) :
    unstCocycleCoord hs n (PaperLib.Algebra.KTheory.UnstableSteinbergGroup.stabilize hmn x) =
      unstCocycleCoord hs m x := by
  induction hmn with
  | refl =>
      rw [PaperLib.Algebra.KTheory.UnstableSteinbergGroup.stabilize_refl, MonoidHom.id_apply]
  | @step k hmk ih =>
      rw [← UnstableSteinbergGroup.stabilize_stabilize hmk (Nat.le_succ k) x,
        unstCocycleCoord_stabilize_succ hs k, ih]

/-- Unconditional unstable kernel homomorphism `ker(St_m(F) → GL_m(F)) →* A` associated to any
Steinberg symbol `s : Fˣ → Fˣ → A` without cardinality restriction on `Fˣ`
(`thm:bruhat-cocycle-unstable-action`). -/
def bruhatUnstableKernelLift {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) (m : ℕ) :
    (unstSteinbergToGL m F).ker →* A where
  toFun x := unstCocycleCoord hs m x.1
  map_one' := by
    classical
    by_cases h : Nontrivial Fˣ
    · simp [unstCocycleCoord, h]
    · simp [unstCocycleCoord, h]
  map_mul' x y := by
    classical
    by_cases h : Nontrivial Fˣ
    · simp only [unstCocycleCoord, h, ↓reduceDIte, Subgroup.coe_mul, map_mul,
        Equiv.Perm.coe_mul, Function.comp_apply]
      have hcov_x : IsLeftCovariant s (@bruhatUnstableAct F A _ _ h s hs m x.1) 1 := by
        have hc := @isLeftCovariant_bruhatUnstableAct F A _ _ h s hs m x.1
        rwa [MonoidHom.mem_ker.mp x.2] at hc
      have hrc := DFunLike.congr_fun hcov_x.eq_rightCentral_of_one
        (@bruhatUnstableAct F A _ _ h s hs m y.1 (1, 1))
      rw [hrc, bruhatRightCentral_apply, mul_comm]
    · simp [unstCocycleCoord, h]

/-- Compatibility of `bruhatUnstableKernelLift` with stabilization `St_m(F) → St_n(F)` for all
`m ≤ n` (`thm:bruhat-cocycle-unstable-action`). -/
theorem bruhatUnstableKernelLift_stabilize {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    {m n : ℕ} (hmn : m ≤ n) (x : (unstSteinbergToGL m F).ker) :
    bruhatUnstableKernelLift hs n
      ⟨PaperLib.Algebra.KTheory.UnstableSteinbergGroup.stabilize hmn x.1,
        unstSteinbergToGL_stabilize_mem_ker hmn x.2⟩ =
      bruhatUnstableKernelLift hs m x :=
  unstCocycleCoord_stabilize hs hmn x.1

omit [Field F] [CommGroup A] in
/-- The rank-one torus cocycle word `h_{01}(u) * h_{01}(v) * (h_{01}(u * v))⁻¹` in `St₂(R)` lies in
`ker(unstSteinbergToGL 2 R)`. -/
theorem unstTwoTorusCocycle_mem_ker {R : Type*} [CommRing R] (u v : Rˣ) :
    let h01 : (0 : Fin 2) ≠ 1 := by decide
    let w : Rˣ → PaperLib.Algebra.KTheory.UnstableSteinbergGroup 2 R := fun x ↦
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01 (x : R) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01.symm (-(↑x⁻¹ : R)) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01 (x : R)
    let h : Rˣ → PaperLib.Algebra.KTheory.UnstableSteinbergGroup 2 R := fun x ↦ w x * w (-1)
    h u * h v * (h (u * v))⁻¹ ∈ (unstSteinbergToGL 2 R).ker := by
  intro h01 w h
  apply (TauCeti.StableGeneralLinearGroup.of_injective (A := R) 2)
  rw [← toStableGL_ofUnstable, map_one]
  have hof_w : ∀ x : Rˣ, PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R 2 (w x) =
      steinbergWeyl Nat.zero_ne_one x := fun x ↦ by
    simp only [w, map_mul, SteinbergGroup.ofUnstable_gen, steinbergWeyl_def]
  have hof_h : ∀ x : Rˣ, PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R 2 (h x) =
      steinbergTorus Nat.zero_ne_one x := fun x ↦ by
    simp only [h, map_mul, hof_w, steinbergTorus_def]
  rw [map_mul (PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R 2),
    map_mul (PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R 2),
    map_inv (PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R 2), hof_h, hof_h, hof_h]
  exact MonoidHom.mem_ker.mp (milnorSym_mem_ker u v)

/-- **Rank-One Torus Cocycle Evaluation at `m = 2`** (`thm:bruhat-cocycle-unstable-action`):
for every Steinberg symbol `s : Fˣ → Fˣ → A`, `bruhatUnstableKernelLift hs 2` sends the rank-one
torus cocycle word `h_{01}(u) * h_{01}(v) * (h_{01}(u * v))⁻¹` in `ker(St₂(F) → GL₂(F))` to
`s u v`. -/
theorem bruhatUnstableKernelLift_two_torusCocycle {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    (u v : Fˣ) :
    let h01 : (0 : Fin 2) ≠ 1 := by decide
    let w : Fˣ → PaperLib.Algebra.KTheory.UnstableSteinbergGroup 2 F := fun x ↦
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01 (x : F) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01.symm (-(↑x⁻¹ : F)) *
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01 (x : F)
    let h : Fˣ → PaperLib.Algebra.KTheory.UnstableSteinbergGroup 2 F := fun x ↦ w x * w (-1)
    bruhatUnstableKernelLift hs 2
      ⟨h u * h v * (h (u * v))⁻¹, unstTwoTorusCocycle_mem_ker u v⟩ = s u v := by
  classical
  intro h01 w h
  change unstCocycleCoord hs 2 (h u * h v * (h (u * v))⁻¹) = s u v
  by_cases hnt : Nontrivial Fˣ
  · simp only [unstCocycleCoord, hnt, ↓reduceDIte]
    have h1 : ((1 : Matrix.GeneralLinearGroup (Fin 2) F), (1 : A)) = (sl2ToGL 1, 1) :=
      Prod.ext (map_one sl2ToGL).symm rfl
    rw [h1]
    have heq := @bruhatUnstableAct_two_sl2 F A _ _ hnt s hs (h u * h v * (h (u * v))⁻¹) (1, 1)
    rw [heq, sl2BruhatAct_torusCocycle_apply hs u v]
  · have hsub : Subsingleton Fˣ := not_nontrivial_iff_subsingleton.mp hnt
    simp only [unstCocycleCoord, hnt, ↓reduceDIte]
    exact (hs.eq_one_of_subsingleton u v).symm

/-! ## 2. Matsumoto's kernel splitting and non-splitting over `ℚ` and `ℝ` -/

/-- Stable central `A`-coordinate on `St(F)` descended from `unstCocycleCoord hs`. -/
def stCocycleCoord {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    (g : PaperLib.Algebra.KTheory.SteinbergGroup F) : A :=
  _root_.DirectLimit.lift (fun _ _ h ↦ PaperLib.Algebra.KTheory.UnstableSteinbergGroup.stabilize h)
    (unstCocycleCoord hs) (fun _ _ h x ↦ (unstCocycleCoord_stabilize hs h x).symm)
    (PaperLib.Algebra.KTheory.SteinbergGroup.toDirectLimit F g)

private lemma stCocycleCoord_ofUnstable {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) (m : ℕ)
    (x : PaperLib.Algebra.KTheory.UnstableSteinbergGroup m F) :
    stCocycleCoord hs (SteinbergGroup.ofUnstable F m x) = unstCocycleCoord hs m x := by
  have hmk : PaperLib.Algebra.KTheory.SteinbergGroup.toDirectLimit F
      (PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable F m x) = ⟦⟨m, x⟩⟧ := by
    apply (PaperLib.Algebra.KTheory.SteinbergGroup.directLimitEquiv F).injective
    rw [← SteinbergGroup.directLimitEquiv_symm_apply, MulEquiv.apply_symm_apply,
      PaperLib.Algebra.KTheory.SteinbergGroup.directLimitEquiv_mk]
  rw [stCocycleCoord, hmk]
  rfl

omit [CommGroup A] in
private lemma mem_unstKer_of_ofUnstable_mem_ker {m : ℕ} {x : UnstableSteinbergGroup m F}
    (hx : PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable F m x ∈
      (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL F).ker) :
    x ∈ (unstSteinbergToGL m F).ker := by
  rw [MonoidHom.mem_ker] at hx ⊢
  apply TauCeti.StableGeneralLinearGroup.of_injective m
  rw [← toStableGL_ofUnstable, hx, map_one]

end UnstableSteinberg

section MatsumotoLift

/-- **Matsumoto's Kernel Splitting Homomorphism** (`thm:bruhat-cocycle-matsumoto-lift`):
for every field `F`, commutative group `A`, and Steinberg symbol `s : Fˣ → Fˣ → A`, descending the
stabilization-invariant family `bruhatUnstableKernelLift hs` along `St(F) ≃* lim_m St_m(F)` yields a
group homomorphism `Ψ_s : K₂(F) →* A`. -/
def bruhatK2Lift {F A : Type*} [Field F] [CommGroup A] {s : Fˣ → Fˣ → A}
    (hs : IsSteinbergSymbol s) : PaperLib.Algebra.KTheory.AlgebraicK2 F →* A where
  toFun z := stCocycleCoord hs z.1
  map_one' := by
    have h1 : ((1 : AlgebraicK2 F).1 : SteinbergGroup F) =
        PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable F 0 1 := (map_one _).symm
    rw [h1, stCocycleCoord_ofUnstable]
    exact map_one (bruhatUnstableKernelLift hs 0)
  map_mul' z₁ z₂ := by
    obtain ⟨m, x₁, x₂, hx₁, hx₂⟩ := _root_.DirectLimit.exists_eq_mk₂
      (fun _ _ h ↦ PaperLib.Algebra.KTheory.UnstableSteinbergGroup.stabilize h)
      (PaperLib.Algebra.KTheory.SteinbergGroup.toDirectLimit F z₁.1)
      (PaperLib.Algebra.KTheory.SteinbergGroup.toDirectLimit F z₂.1)
    have hz₁ : z₁.1 = PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable F m x₁ := by
      have h := congrArg (PaperLib.Algebra.KTheory.SteinbergGroup.directLimitEquiv F) hx₁
      rwa [← SteinbergGroup.directLimitEquiv_symm_apply, MulEquiv.apply_symm_apply,
        PaperLib.Algebra.KTheory.SteinbergGroup.directLimitEquiv_mk] at h
    have hz₂ : z₂.1 = PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable F m x₂ := by
      have h := congrArg (PaperLib.Algebra.KTheory.SteinbergGroup.directLimitEquiv F) hx₂
      rwa [← SteinbergGroup.directLimitEquiv_symm_apply, MulEquiv.apply_symm_apply,
        PaperLib.Algebra.KTheory.SteinbergGroup.directLimitEquiv_mk] at h
    have hk₁ : x₁ ∈ (unstSteinbergToGL m F).ker :=
      mem_unstKer_of_ofUnstable_mem_ker (hz₁ ▸ z₁.2)
    have hk₂ : x₂ ∈ (unstSteinbergToGL m F).ker :=
      mem_unstKer_of_ofUnstable_mem_ker (hz₂ ▸ z₂.2)
    change stCocycleCoord hs (z₁.1 * z₂.1) = stCocycleCoord hs z₁.1 * stCocycleCoord hs z₂.1
    rw [hz₁, hz₂, ← map_mul, stCocycleCoord_ofUnstable, stCocycleCoord_ofUnstable,
      stCocycleCoord_ofUnstable]
    exact map_mul (bruhatUnstableKernelLift hs m) ⟨x₁, hk₁⟩ ⟨x₂, hk₂⟩

/-- `bruhatK2Lift hs` evaluates to `s u v` on every Milnor symbol `milnorSym u v`
(`thm:bruhat-cocycle-matsumoto-lift`). -/
@[simp]
theorem bruhatK2Lift_milnorSym {F A : Type*} [Field F] [CommGroup A] {s : Fˣ → Fˣ → A}
    (hs : IsSteinbergSymbol s) (u v : Fˣ) :
    bruhatK2Lift hs (milnorSym u v) = s u v := by
  let h01 : (0 : Fin 2) ≠ 1 := by decide
  let w : Fˣ → PaperLib.Algebra.KTheory.UnstableSteinbergGroup 2 F := fun x ↦
    PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01 (x : F) *
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01.symm (-(↑x⁻¹ : F)) *
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen h01 (x : F)
  let h : Fˣ → PaperLib.Algebra.KTheory.UnstableSteinbergGroup 2 F := fun x ↦ w x * w (-1)
  have hof_w : ∀ x : Fˣ, PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable F 2 (w x) =
      steinbergWeyl Nat.zero_ne_one x := fun x ↦ by
    simp only [w, map_mul, SteinbergGroup.ofUnstable_gen, steinbergWeyl_def]
  have hof_h : ∀ x : Fˣ, PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable F 2 (h x) =
      steinbergTorus Nat.zero_ne_one x := fun x ↦ by
    simp only [h, map_mul, hof_w, steinbergTorus_def]
  have hmil : (milnorSym u v : PaperLib.Algebra.KTheory.SteinbergGroup F) =
      PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable F 2 (h u * h v * (h (u * v))⁻¹) := by
    rw [coe_milnorSym, map_mul, map_mul, map_inv, hof_h, hof_h, hof_h]
  change stCocycleCoord hs (milnorSym u v : PaperLib.Algebra.KTheory.SteinbergGroup F) = s u v
  rw [hmil, stCocycleCoord_ofUnstable]
  exact bruhatUnstableKernelLift_two_torusCocycle hs u v

/-- Evaluation of `bruhatK2Lift hs` on the torus cocycle element
`h_{ij}(u) * h_{ij}(v) * (h_{ij}(u * v))⁻¹` in `K₂(F)` (`thm:bruhat-cocycle-matsumoto-lift`). -/
theorem bruhatK2Lift_torusCocycle {F A : Type*} [Field F] [CommGroup A] {s : Fˣ → Fˣ → A}
    (hs : IsSteinbergSymbol s) {i j : ℕ} (hij : i ≠ j) (u v : Fˣ) :
    bruhatK2Lift hs
      ⟨steinbergTorus hij u * steinbergTorus hij v * (steinbergTorus hij (u * v))⁻¹, by
        rw [steinbergTorus_mul_mul_inv_eq_milnorSym hij u v]
        exact (milnorSym u v).2⟩ = s u v := by
  have heq : (⟨steinbergTorus hij u * steinbergTorus hij v * (steinbergTorus hij (u * v))⁻¹, by
        rw [steinbergTorus_mul_mul_inv_eq_milnorSym hij u v]
        exact (milnorSym u v).2⟩ : PaperLib.Algebra.KTheory.AlgebraicK2 F) = milnorSym u v :=
    Subtype.ext (steinbergTorus_mul_mul_inv_eq_milnorSym hij u v)
  rw [heq, bruhatK2Lift_milnorSym]

/-- Evaluation of `bruhatK2Lift hs` on the torus commutator `⁅h_{ij}(u), h_{ik}(v)⁆` in `K₂(F)`
(specializing at `(0, 1, 2)` to `⁅h_{01}(u), h_{02}(v)⁆`, `thm:bruhat-cocycle-matsumoto-lift`). -/
theorem bruhatK2Lift_torusCommutator {F A : Type*} [Field F] [CommGroup A] {s : Fˣ → Fˣ → A}
    (hs : IsSteinbergSymbol s) {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u v : Fˣ) :
    bruhatK2Lift hs
      ⟨⁅steinbergTorus hij u, steinbergTorus hik v⁆, by
        rw [commutatorElement_steinbergTorus_eq_milnorSym hij hik hjk u v]
        exact (milnorSym u v).2⟩ = s u v := by
  have heq : (⟨⁅steinbergTorus hij u, steinbergTorus hik v⁆, by
        rw [commutatorElement_steinbergTorus_eq_milnorSym hij hik hjk u v]
        exact (milnorSym u v).2⟩ : PaperLib.Algebra.KTheory.AlgebraicK2 F) = milnorSym u v :=
    Subtype.ext (commutatorElement_steinbergTorus_eq_milnorSym hij hik hjk u v)
  rw [heq, bruhatK2Lift_milnorSym]

end MatsumotoLift

/-! ### Archimedean Hilbert symbol homomorphisms and non-splitting over `ℚ` and `ℝ` -/

section HilbertNonSplitting

/-- Archimedean Hilbert symbol homomorphism `K₂(ℝ) →* ℤˣ` obtained by applying `bruhatK2Lift` to
`TauCeti.hilbertSymbol (K := ℝ)` (`cor:bruhat-cocycle-hilbert-nonsplit`). -/
def hilbertK2LiftReal : PaperLib.Algebra.KTheory.AlgebraicK2 ℝ →* ℤˣ :=
  bruhatK2Lift isSteinbergSymbol_hilbertSymbol_real

/-- `hilbertK2LiftReal` sends `milnorSym u v` to `TauCeti.hilbertSymbol u v`. -/
@[simp]
theorem hilbertK2LiftReal_milnorSym (u v : ℝˣ) :
    hilbertK2LiftReal (milnorSym u v) = TauCeti.hilbertSymbol u v :=
  bruhatK2Lift_milnorSym isSteinbergSymbol_hilbertSymbol_real u v

/-- Rational archimedean sign homomorphism `K₂(ℚ) →* ℤˣ` obtained by applying `bruhatK2Lift` to
the rational restriction of `TauCeti.hilbertSymbol` (`cor:bruhat-cocycle-hilbert-nonsplit`). -/
def hilbertK2LiftRat : PaperLib.Algebra.KTheory.AlgebraicK2 ℚ →* ℤˣ :=
  bruhatK2Lift isSteinbergSymbol_archimedeanSignSymbol_rat

/-- `hilbertK2LiftRat` sends `milnorSym u v` to the real Hilbert symbol of the embedded units. -/
@[simp]
theorem hilbertK2LiftRat_milnorSym (u v : ℚˣ) :
    hilbertK2LiftRat (milnorSym u v) =
      TauCeti.hilbertSymbol
        (Units.map (algebraMap ℚ ℝ).toMonoidHom u)
        (Units.map (algebraMap ℚ ℝ).toMonoidHom v) :=
  bruhatK2Lift_milnorSym isSteinbergSymbol_archimedeanSignSymbol_rat u v

/-- Over `ℝ`, `hilbertK2LiftReal` sends `{-1, -1}` to `-1 ∈ ℤˣ`. -/
theorem hilbertK2LiftReal_neg_one :
    hilbertK2LiftReal (milnorSym (-1 : ℝˣ) (-1 : ℝˣ)) = -1 := by
  rw [hilbertK2LiftReal_milnorSym]
  exact (TauCeti.hilbertSymbol_real_eq_neg_one_iff (-1) (-1)).mpr ⟨by norm_num, by norm_num⟩

/-- Over `ℚ`, `hilbertK2LiftRat` sends `{-1, -1}` to `-1 ∈ ℤˣ`. -/
theorem hilbertK2LiftRat_neg_one :
    hilbertK2LiftRat (milnorSym (-1 : ℚˣ) (-1 : ℚˣ)) = -1 := by
  rw [hilbertK2LiftRat_milnorSym,
    show Units.map (algebraMap ℚ ℝ).toMonoidHom (-1 : ℚˣ) = (-1 : ℝˣ) from Units.ext (by simp)]
  exact (TauCeti.hilbertSymbol_real_eq_neg_one_iff (-1) (-1)).mpr ⟨by norm_num, by norm_num⟩

/-- `hilbertK2LiftReal : K₂(ℝ) →* ℤˣ` is surjective (`cor:bruhat-cocycle-hilbert-nonsplit`). -/
theorem hilbertK2LiftReal_surjective : Function.Surjective hilbertK2LiftReal := fun u ↦ by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one hilbertK2LiftReal⟩
  · exact ⟨milnorSym (-1 : ℝˣ) (-1 : ℝˣ), hilbertK2LiftReal_neg_one⟩

/-- `hilbertK2LiftRat : K₂(ℚ) →* ℤˣ` is surjective (`cor:bruhat-cocycle-hilbert-nonsplit`). -/
theorem hilbertK2LiftRat_surjective : Function.Surjective hilbertK2LiftRat := fun u ↦ by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one hilbertK2LiftRat⟩
  · exact ⟨milnorSym (-1 : ℚˣ) (-1 : ℚˣ), hilbertK2LiftRat_neg_one⟩

/-- `AlgebraicK2 ℝ` is nontrivial (`cor:bruhat-cocycle-hilbert-nonsplit`). -/
theorem nontrivial_algebraicK2_real : Nontrivial (PaperLib.Algebra.KTheory.AlgebraicK2 ℝ) :=
  ⟨⟨milnorSym (-1 : ℝˣ) (-1 : ℝˣ), 1, fun h ↦ absurd
    (hilbertK2LiftReal_neg_one.symm.trans ((congrArg hilbertK2LiftReal h).trans (map_one _)))
    (by decide)⟩⟩

/-- `AlgebraicK2 ℚ` is nontrivial (`cor:bruhat-cocycle-hilbert-nonsplit`). -/
theorem nontrivial_algebraicK2_rat : Nontrivial (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ) :=
  ⟨⟨milnorSym (-1 : ℚˣ) (-1 : ℚˣ), 1, fun h ↦ absurd
    (hilbertK2LiftRat_neg_one.symm.trans ((congrArg hilbertK2LiftRat h).trans (map_one _)))
    (by decide)⟩⟩

private lemma not_exists_section_of_sign_hom {F : Type*} [Field F]
    (Ψ : AlgebraicK2 F →* ℤˣ) (hΨ : Ψ (milnorSym (-1 : Fˣ) (-1 : Fˣ)) = -1) :
    ¬ ∃ σ : TauCeti.StableGeneralLinearGroup.elementarySubgroup F →* SteinbergGroup F,
      ∀ e : TauCeti.StableGeneralLinearGroup.elementarySubgroup F,
        PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL F (σ e) = e.1 := by
  rintro ⟨σ, hσ⟩
  let w : PaperLib.Algebra.KTheory.SteinbergGroup F := steinbergWeyl Nat.zero_ne_one (1 : Fˣ)
  have hmil_w : (milnorSym (-1 : Fˣ) (-1 : Fˣ) : SteinbergGroup F) = (w ^ 4)⁻¹ := by
    have hneg_sq : (-1 : Fˣ) * (-1 : Fˣ) = 1 := Units.ext (by simp)
    have hw_inv : steinbergWeyl Nat.zero_ne_one (-1 : Fˣ) = w⁻¹ :=
      (steinbergWeyl_inv Nat.zero_ne_one (1 : Fˣ)).symm
    rw [coe_milnorSym, hneg_sq, steinbergTorus_one, inv_one, mul_one,
      steinbergTorus_def, hw_inv]
    group
  have hw4_eq : w ^ 4 = ((milnorSym (-1 : Fˣ) (-1 : Fˣ) : SteinbergGroup F))⁻¹ := by
    rw [hmil_w, inv_inv]
  have hw4_ker : w ^ 4 ∈ (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL F).ker := by
    rw [hw4_eq]
    exact Subgroup.inv_mem _ (milnorSym (-1 : Fˣ) (-1 : Fˣ)).2
  have he_mem : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL F w ∈
      TauCeti.StableGeneralLinearGroup.elementarySubgroup F := by
    rw [← PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL]
    exact ⟨w, rfl⟩
  let ew : TauCeti.StableGeneralLinearGroup.elementarySubgroup F :=
    ⟨PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL F w, he_mem⟩
  have hew4 : ew ^ 4 = 1 := Subtype.ext <| by
    change (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL F w) ^ 4 = 1
    rw [← map_pow]
    exact MonoidHom.mem_ker.mp hw4_ker
  let z₀ : PaperLib.Algebra.KTheory.SteinbergGroup F := σ ew * w⁻¹
  have hz₀_ker : z₀ ∈ (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL F).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hσ ew]
    exact mul_inv_cancel (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL F w)
  have hz₀_cent : z₀ ∈ Subgroup.center (PaperLib.Algebra.KTheory.SteinbergGroup F) :=
    PaperLib.Algebra.KTheory.SteinbergGroup.ker_toStableGL_eq_center F ▸ hz₀_ker
  have hcomm_zw : Commute z₀ w := (Subgroup.mem_center_iff.mp hz₀_cent w).symm
  have hσ_eq : σ ew = z₀ * w := by
    dsimp [z₀]
    group
  have hpow4 : z₀ ^ 4 * w ^ 4 = 1 := by
    calc
      z₀ ^ 4 * w ^ 4 = (z₀ * w) ^ 4 := (hcomm_zw.mul_pow 4).symm
      _ = (σ ew) ^ 4 := by rw [← hσ_eq]
      _ = σ (ew ^ 4) := (map_pow σ ew 4).symm
      _ = 1 := by rw [hew4, map_one]
  let kz : PaperLib.Algebra.KTheory.AlgebraicK2 F := ⟨z₀, hz₀_ker⟩
  let kw : PaperLib.Algebra.KTheory.AlgebraicK2 F := ⟨w ^ 4, hw4_ker⟩
  have hk_mul : kz ^ 4 * kw = 1 := Subtype.ext hpow4
  have hkw_mil : kw = (milnorSym (-1 : Fˣ) (-1 : Fˣ))⁻¹ := Subtype.ext hw4_eq
  have hΨ_kw : Ψ kw = -1 := by
    rw [hkw_mil, map_inv, hΨ]
    decide
  have hΨ_kz4 : (Ψ kz) ^ 4 = 1 := by
    rcases Int.units_eq_one_or (Ψ kz) with h1 | h1
    · rw [h1]
      decide
    · rw [h1]
      decide
  have h1 : Ψ (kz ^ 4 * kw) = 1 := by rw [hk_mul, map_one]
  rw [map_mul, map_pow, hΨ_kz4, hΨ_kw, one_mul] at h1
  exact absurd h1 (by decide)

/-- The universal central extension `1 → K₂(ℝ) → St(ℝ) → E(ℝ) → 1` admits no homomorphic section
`E(ℝ) →* St(ℝ)` (`cor:bruhat-cocycle-hilbert-nonsplit`). -/
theorem not_exists_section_toStableGL_real :
    ¬ ∃ σ : TauCeti.StableGeneralLinearGroup.elementarySubgroup ℝ →* SteinbergGroup ℝ,
      ∀ e : TauCeti.StableGeneralLinearGroup.elementarySubgroup ℝ,
        PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL ℝ (σ e) = e.1 :=
  not_exists_section_of_sign_hom hilbertK2LiftReal hilbertK2LiftReal_neg_one

/-- The universal central extension `1 → K₂(ℚ) → St(ℚ) → E(ℚ) → 1` admits no homomorphic section
`E(ℚ) →* St(ℚ)` (`cor:bruhat-cocycle-hilbert-nonsplit`). -/
theorem not_exists_section_toStableGL_rat :
    ¬ ∃ σ : TauCeti.StableGeneralLinearGroup.elementarySubgroup ℚ →* SteinbergGroup ℚ,
      ∀ e : TauCeti.StableGeneralLinearGroup.elementarySubgroup ℚ,
        PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL ℚ (σ e) = e.1 :=
  not_exists_section_of_sign_hom hilbertK2LiftRat hilbertK2LiftRat_neg_one

end HilbertNonSplitting

end PaperLib.Algebra.KTheory
