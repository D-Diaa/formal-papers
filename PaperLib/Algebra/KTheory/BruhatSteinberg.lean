module

public import PaperLib.Algebra.KTheory.BruhatCommute

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Commutator

/-!
# Unstable Elementary Bruhat Permutations and Weyl Conjugation

Building on `PaperLib.Algebra.KTheory.BruhatBimodule` and
`PaperLib.Algebra.KTheory.BruhatCommute`, this module constructs the canonical unstable matrix
projection `unstSteinbergToGL : St_m(R) →* GL (Fin m) R`, defines the elementary Bruhat permutations
`bruhatElemPerm s hij t` on `GL (Fin m) F × A` (`i ≠ j` in `Fin m`), proves additivity (S1) and
left-covariance when `Nontrivial Fˣ`, and establishes the signed Weyl conjugation law lifting every
permutation `w ∈ Perm (Fin m)` to an operator conjugating all `X_{ij}(t)` to `X_{w i, w j}(± t)`
(Matsumoto 1969; Milnor 1971, Section 12).

## Main declarations

* `Algebra.KTheory.unstSteinbergToGL`, `Algebra.KTheory.unstSteinbergToGL_gen`,
  `Algebra.KTheory.unstSteinbergToGL_stabilize`,
  `Algebra.KTheory.unstSteinbergToGL_stabilize_mem_ker`,
  `Algebra.KTheory.toStableGL_ofUnstable`: canonical unstable matrix homomorphism
  `St_m(R) →* GL (Fin m) R` and compatibility with finite and stable matrix stabilization.
* `Algebra.KTheory.bruhatLowerPerm`, `Algebra.KTheory.bruhatElemPerm`,
  `Algebra.KTheory.bruhatElemPerm_of_lt`, `Algebra.KTheory.bruhatElemPerm_adj_gt`,
  `Algebra.KTheory.bruhatElemPerm_step_gt`, `Algebra.KTheory.bruhatElemPerm_add`: elementary Bruhat
  permutations `X_{ij}(t)` on `GL (Fin m) F × A` and Steinberg additivity (S1).
* `Algebra.KTheory.isLeftCovariant_bruhatElemPerm`,
  `Algebra.KTheory.bruhatLeftWeyl_conj_elemPerm`,
  `Algebra.KTheory.exists_weyl_conj_bruhatElemPerm`: left-covariance over `transvectionUnit`,
  simple-reflection root conjugation, and permutation-group lifting for `bruhatElemPerm`.
-/

public section

noncomputable section

open scoped MatrixGroups commutatorElement

namespace PaperLib.Algebra.KTheory

/-! ## Canonical unstable Steinberg projection to `GL (Fin m) R` -/

section UnstableToGL

/-- Canonical matrix projection `St_m(R) →* GL (Fin m) R` sending each unstable Steinberg
generator `x_{ij}(r)` to `TauCeti.transvectionUnit hij r` (`thm:bruhat-steinberg-weyl-conj`). -/
def unstSteinbergToGL (m : ℕ) (R : Type*) [Ring R] :
    PaperLib.Algebra.KTheory.UnstableSteinbergGroup m R →* Matrix.GeneralLinearGroup (Fin m) R :=
  PaperLib.Algebra.KTheory.IndexedSteinbergGroup.lift
    (fun {_ _} hij r ↦ TauCeti.transvectionUnit hij r)
    (fun {_ _} hij r t ↦ (TauCeti.transvectionUnit_add hij r t).symm)
    (fun {_ _ _ _} hij hkl hjk hil r t ↦
      TauCeti.commute_transvectionUnit hij hkl hjk hil.symm r t)
    (fun {_ _ _} hij hjk hik r t ↦ TauCeti.commutatorElement_transvectionUnit hij hjk hik r t)

/-- `unstSteinbergToGL` maps each elementary generator `gen hij r` to `transvectionUnit hij r`. -/
@[simp]
theorem unstSteinbergToGL_gen {R : Type*} [Ring R] {m : ℕ} {i j : Fin m} (hij : i ≠ j) (r : R) :
    unstSteinbergToGL m R (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij r) =
      TauCeti.transvectionUnit hij r := by
  rw [unstSteinbergToGL, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.lift_gen]
  · exact fun {_ _} hij r s ↦ (TauCeti.transvectionUnit_add hij r s).symm
  · exact fun {_ _ _ _} hij hkl hjk hil r s ↦
      TauCeti.commute_transvectionUnit hij hkl hjk hil.symm r s
  · exact fun {_ _ _} hij hjk hik r s ↦ TauCeti.commutatorElement_transvectionUnit hij hjk hik r s

/-- `unstSteinbergToGL` intertwines `UnstableSteinbergGroup.stabilize` with `stabilizeGL`. -/
theorem unstSteinbergToGL_stabilize {R : Type*} [Ring R] {m n : ℕ} (h : m ≤ n)
    (x : PaperLib.Algebra.KTheory.UnstableSteinbergGroup m R) :
    unstSteinbergToGL n R (PaperLib.Algebra.KTheory.UnstableSteinbergGroup.stabilize h x) =
      TauCeti.stabilizeGL R h (unstSteinbergToGL m R x) := by
  suffices hcomp : (unstSteinbergToGL n R).comp (UnstableSteinbergGroup.stabilize h) =
      (TauCeti.stabilizeGL R h).comp (unstSteinbergToGL m R) from
    DFunLike.congr_fun hcomp x
  ext i j hij r
  simp only [MonoidHom.comp_apply, PaperLib.Algebra.KTheory.UnstableSteinbergGroup.stabilize_gen,
    unstSteinbergToGL_gen, TauCeti.stabilizeGL_transvectionUnit]

/-- Stabilization `St_m(R) → St_n(R)` maps `ker(unstSteinbergToGL m R)` into
`ker(unstSteinbergToGL n R)`. -/
theorem unstSteinbergToGL_stabilize_mem_ker {R : Type*} [Ring R] {m n : ℕ} (h : m ≤ n)
    {x : UnstableSteinbergGroup m R} (hx : x ∈ (unstSteinbergToGL m R).ker) :
    UnstableSteinbergGroup.stabilize h x ∈ (unstSteinbergToGL n R).ker := by
  rw [MonoidHom.mem_ker] at hx ⊢
  rw [unstSteinbergToGL_stabilize, hx, map_one]

/-- Compatibility of `SteinbergGroup.toStableGL` with `SteinbergGroup.ofUnstable` and
`unstSteinbergToGL`. -/
theorem toStableGL_ofUnstable {R : Type*} [Ring R] (m : ℕ)
    (x : PaperLib.Algebra.KTheory.UnstableSteinbergGroup m R) :
    SteinbergGroup.toStableGL R (SteinbergGroup.ofUnstable R m x) =
      TauCeti.StableGeneralLinearGroup.of R m (unstSteinbergToGL m R x) := by
  suffices hcomp :
      (SteinbergGroup.toStableGL R).comp (SteinbergGroup.ofUnstable R m) =
        (TauCeti.StableGeneralLinearGroup.of R m).comp (unstSteinbergToGL m R) from
    DFunLike.congr_fun hcomp x
  ext i j hij r
  simp only [MonoidHom.comp_apply, SteinbergGroup.ofUnstable_gen, unstSteinbergToGL_gen,
    SteinbergGroup.toStableGL_gen_of_lt i.isLt j.isLt (Fin.val_injective.ne hij) r]

end UnstableToGL

/-! ## Left Weyl braid, distant commutation, and square conjugation relations -/

section LeftWeylRelations

variable {F A : Type*} [Field F] [CommGroup A]

private lemma fin_mk_ne {m a b : ℕ} (ha : a < m) (hb : b < m) (hab : a ≠ b) :
    (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ :=
  Fin.ne_of_val_ne hab

private lemma pairUnits_eval {R : Type*} [Monoid R] {m : ℕ} (k k' : Fin m) (u v : Rˣ) (i : Fin m) :
    pairUnits k k' u v i = if i = k then u else if i = k' then v else 1 := by rfl

omit [Field F] [CommGroup A] in
private lemma transvectionUnit_congr_idx {R : Type*} [Ring R] {m : ℕ} {i₁ i₂ j₁ j₂ : Fin m}
    (hi : i₁ = i₂) (hj : j₁ = j₂) (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) {t₁ t₂ : R} (ht : t₁ = t₂) :
    TauCeti.transvectionUnit h₁ t₁ = TauCeti.transvectionUnit h₂ t₂ := by
  subst hi
  subst hj
  subst ht
  rfl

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
private lemma swap_comm_disjoint {m : ℕ} {a b c d : Fin m} (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
  split_ifs
  all_goals
    try subst_vars
    tauto

omit [Field F] [CommGroup A] in
private lemma swap_braid_fin {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap a b * (Equiv.swap b c * Equiv.swap a b) =
      Equiv.swap b c * (Equiv.swap a b * Equiv.swap b c) := by
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
  split_ifs
  all_goals
    try subst_vars
    tauto

omit [CommGroup A] in
private lemma conj_diagGL_upper {m : ℕ} (d : Fin m → Fˣ)
    (u : TauCeti.upperUnitriangularGroup (Fin m) F) :
    TauCeti.diagGL d * (u : Matrix.GeneralLinearGroup (Fin m) F) * (TauCeti.diagGL d)⁻¹ ∈
      TauCeti.upperUnitriangularGroup (Fin m) F := by
  have hu := TauCeti.UpperUnitriangularGroup.mem_iff.mp u.2
  have hentry : ∀ i j : Fin m,
      ((TauCeti.diagGL d * (u : Matrix.GeneralLinearGroup (Fin m) F) * (TauCeti.diagGL d)⁻¹ :
        Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) i j =
        (d i : F) * ((u : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) i j *
          (((d j)⁻¹ : Fˣ) : F) := fun i j ↦ by
    rw [← map_inv TauCeti.diagGL d, Units.val_mul, Units.val_mul, TauCeti.diagGL_coe,
      TauCeti.diagGL_coe, Matrix.mul_apply, Finset.sum_eq_single j, Matrix.mul_apply,
      Finset.sum_eq_single i]
    · simp
    · intro x _ hxi
      rw [Matrix.diagonal_apply_ne _ hxi.symm, zero_mul]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
    · intro x _ hxj
      rw [Matrix.diagonal_apply_ne _ hxj, mul_zero]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ (hentry i j).trans ?_, fun i ↦ (hentry i i).trans ?_⟩
  · rw [hu.isUpperTriangular hji, mul_zero, zero_mul]
  · rw [hu.apply_diag i, mul_one, Units.mul_inv]

section NontrivialWeyl

variable [Nontrivial Fˣ]

omit [CommGroup A] in
private lemma bruhatCoords_titsWeyl_mul_upper {m : ℕ} (w : Equiv.Perm (Fin m))
    (u : TauCeti.upperUnitriangularGroup (Fin m) F) :
    bruhatPerm (titsWeyl F m w * (u : Matrix.GeneralLinearGroup (Fin m) F)) = w ∧
      bruhatDiag (titsWeyl F m w * (u : Matrix.GeneralLinearGroup (Fin m) F)) = 1 ∧
      (bruhatLeftUnip (titsWeyl F m w * (u : Matrix.GeneralLinearGroup (Fin m) F)) :
        Matrix.GeneralLinearGroup (Fin m) F) = 1 ∧
      bruhatRightUnip (titsWeyl F m w * (u : Matrix.GeneralLinearGroup (Fin m) F)) = u :=
  bruhatCoords_eq_of_eq (j := 1) (d := 1) (by simp)

private lemma bruhatLeftWeyl_apply_titsWeyl_of_lt (s : Fˣ → Fˣ → A) {m : ℕ} (l : ℕ)
    (hl : l + 1 < m) (w : Equiv.Perm (Fin m))
    (hw : w.symm ⟨l, by omega⟩ < w.symm ⟨l + 1, hl⟩) :
    bruhatLeftWeyl s l hl (titsWeyl F m w, (1 : A)) =
      (titsWeyl F m (Equiv.swap ⟨l, by omega⟩ ⟨l + 1, hl⟩ * w), 1) := by
  have hne : (⟨l, by omega⟩ : Fin m) ≠ ⟨l + 1, hl⟩ := fin_mk_ne _ _ (by omega)
  have hM : titsWeyl F m w = titsWeyl F m w *
      ((1 : TauCeti.upperUnitriangularGroup (Fin m) F) : Matrix.GeneralLinearGroup (Fin m) F) := by
    simp
  obtain ⟨hp, _, hj, _⟩ := bruhatCoords_titsWeyl_mul_upper (F := F) w 1
  rw [← hM] at hp hj
  have hr0 : ((bruhatLeftUnip (titsWeyl F m w) : Matrix.GeneralLinearGroup (Fin m) F) :
      Matrix (Fin m) (Fin m) F) ⟨l, by omega⟩ ⟨l + 1, hl⟩ = 0 := by
    rw [hj]
    exact Matrix.one_apply_ne hne
  have hfac : bruhatLeftWeylFactor s l hl (titsWeyl F m w) = 1 := by
    rw [bruhatLeftWeylFactor_eq s l hl (titsWeyl F m w) ⟨l, by omega⟩ ⟨l + 1, hl⟩ rfl rfl]
    simp only [hr0, ↓reduceDIte, hp, hw, ↓reduceIte]
  rw [bruhatLeftWeyl_apply, hfac, mul_one]
  exact Prod.ext (titsWeyl_swap_mul_of_lt F rfl hw) rfl

private lemma bruhatLeftWeyl_comm_of_lt {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    {k l : ℕ} (hkl : k + 1 < l) (hl : l + 1 < m) :
    Commute (bruhatLeftWeyl s k (by omega)) (bruhatLeftWeyl s l hl) := by
  have hk : k + 1 < m := by omega
  let k₀ : Fin m := ⟨k, by omega⟩
  let k' : Fin m := ⟨k + 1, hk⟩
  let l₀ : Fin m := ⟨l, by omega⟩
  let l' : Fin m := ⟨l + 1, hl⟩
  let s_k := Equiv.swap k₀ k'
  let s_l := Equiv.swap l₀ l'
  have hcovL := (isLeftCovariant_bruhatLeftWeyl hs k hk).mul
    (isLeftCovariant_bruhatLeftWeyl hs l hl)
  have hcovR := (isLeftCovariant_bruhatLeftWeyl hs l hl).mul
    (isLeftCovariant_bruhatLeftWeyl hs k hk)
  refine hcovL.ext_at_one hcovR ?_
  have h1_eq : ((1 : Matrix.GeneralLinearGroup (Fin m) F), (1 : A)) =
      (titsWeyl F m 1, (1 : A)) := by simp
  have hlt_l1 : (1 : Equiv.Perm (Fin m)).symm l₀ < (1 : Equiv.Perm (Fin m)).symm l' :=
    Fin.lt_def.mpr (Nat.lt_succ_self l)
  have hlt_k1 : (1 : Equiv.Perm (Fin m)).symm k₀ < (1 : Equiv.Perm (Fin m)).symm k' :=
    Fin.lt_def.mpr (Nat.lt_succ_self k)
  have hlt_k_sl : s_l.symm k₀ < s_l.symm k' := by
    change (Equiv.swap l₀ l').symm k₀ < (Equiv.swap l₀ l').symm k'
    rw [Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)),
      Equiv.swap_apply_of_ne_of_ne (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))]
    exact Fin.lt_def.mpr (Nat.lt_succ_self k)
  have hlt_l_sk : s_k.symm l₀ < s_k.symm l' := by
    change (Equiv.swap k₀ k').symm l₀ < (Equiv.swap k₀ k').symm l'
    rw [Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)),
      Equiv.swap_apply_of_ne_of_ne (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))]
    exact Fin.lt_def.mpr (Nat.lt_succ_self l)
  have hcomm_sw : s_k * s_l = s_l * s_k :=
    swap_comm_disjoint (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
      (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
  change bruhatLeftWeyl s k hk (bruhatLeftWeyl s l hl (1, 1)) =
    bruhatLeftWeyl s l hl (bruhatLeftWeyl s k hk (1, 1))
  rw [h1_eq, bruhatLeftWeyl_apply_titsWeyl_of_lt s l hl 1 hlt_l1,
    bruhatLeftWeyl_apply_titsWeyl_of_lt s k hk 1 hlt_k1, mul_one, mul_one,
    bruhatLeftWeyl_apply_titsWeyl_of_lt s k hk s_l hlt_k_sl,
    bruhatLeftWeyl_apply_titsWeyl_of_lt s l hl s_k hlt_l_sk]
  exact Prod.ext (congrArg (titsWeyl F m) hcomm_sw) rfl

private lemma bruhatLeftWeyl_comm_distant {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    {k l : ℕ} (hk : k + 1 < m) (hl : l + 1 < m) (hdist : k + 1 < l ∨ l + 1 < k) :
    Commute (bruhatLeftWeyl s k hk) (bruhatLeftWeyl s l hl) := by
  rcases hdist with hkl | hlk
  · exact bruhatLeftWeyl_comm_of_lt hs hkl hl
  · exact (bruhatLeftWeyl_comm_of_lt hs hlk hk).symm

private lemma bruhatLeftWeyl_braid {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    (k : ℕ) (hk : k + 1 < m) (hl : k + 2 < m) :
    bruhatLeftWeyl s k hk * bruhatLeftWeyl s (k + 1) hl * bruhatLeftWeyl s k hk =
      bruhatLeftWeyl s (k + 1) hl * bruhatLeftWeyl s k hk * bruhatLeftWeyl s (k + 1) hl := by
  let a : Fin m := ⟨k, by omega⟩
  let b : Fin m := ⟨k + 1, hk⟩
  let c : Fin m := ⟨k + 2, hl⟩
  have hab : a ≠ b := fin_mk_ne _ _ (by omega)
  have hbc : b ≠ c := fin_mk_ne _ _ (by omega)
  have hac : a ≠ c := fin_mk_ne _ _ (by omega)
  let s₁ := Equiv.swap a b
  let s₂ := Equiv.swap b c
  have hcov1 := ((isLeftCovariant_bruhatLeftWeyl hs k hk).mul
    (isLeftCovariant_bruhatLeftWeyl hs (k + 1) hl)).mul (isLeftCovariant_bruhatLeftWeyl hs k hk)
  have hcov2 := ((isLeftCovariant_bruhatLeftWeyl hs (k + 1) hl).mul
    (isLeftCovariant_bruhatLeftWeyl hs k hk)).mul (isLeftCovariant_bruhatLeftWeyl hs (k + 1) hl)
  refine hcov1.ext_at_one hcov2 ?_
  have h1_eq : ((1 : Matrix.GeneralLinearGroup (Fin m) F), (1 : A)) =
      (titsWeyl F m 1, (1 : A)) := by simp
  have h_k1 : (1 : Equiv.Perm (Fin m)).symm a < (1 : Equiv.Perm (Fin m)).symm b :=
    Fin.lt_def.mpr (Nat.lt_succ_self k)
  have h_l1 : (1 : Equiv.Perm (Fin m)).symm b < (1 : Equiv.Perm (Fin m)).symm c :=
    Fin.lt_def.mpr (Nat.lt_succ_self (k + 1))
  have h_ls1 : s₁.symm b < s₁.symm c := by
    change (Equiv.swap a b).symm b < (Equiv.swap a b).symm c
    rw [Equiv.symm_swap, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    exact Fin.lt_def.mpr (show k < k + 2 by omega)
  have h_ks21 : (s₂ * s₁).symm a < (s₂ * s₁).symm b := by
    have ha : (s₂ * s₁).symm a = b := (s₂ * s₁).injective (by
      simp [s₁, s₂, Equiv.swap_apply_of_ne_of_ne hab hac])
    have hb : (s₂ * s₁).symm b = c := (s₂ * s₁).injective (by
      simp [s₁, s₂, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm])
    rw [ha, hb]
    exact Fin.lt_def.mpr (Nat.lt_succ_self (k + 1))
  have h_ks2 : s₂.symm a < s₂.symm b := by
    change (Equiv.swap b c).symm a < (Equiv.swap b c).symm b
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
    exact Fin.lt_def.mpr (show k < k + 2 by omega)
  have h_ls12 : (s₁ * s₂).symm b < (s₁ * s₂).symm c := by
    have hb : (s₁ * s₂).symm b = a := (s₁ * s₂).injective (by
      simp [s₁, s₂, Equiv.swap_apply_of_ne_of_ne hab hac])
    have hc : (s₁ * s₂).symm c = b := (s₁ * s₂).injective (by
      simp [s₁, s₂, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm])
    rw [hb, hc]
    exact Fin.lt_def.mpr (Nat.lt_succ_self k)
  change bruhatLeftWeyl s k hk (bruhatLeftWeyl s (k + 1) hl (bruhatLeftWeyl s k hk (1, 1))) =
    bruhatLeftWeyl s (k + 1) hl (bruhatLeftWeyl s k hk (bruhatLeftWeyl s (k + 1) hl (1, 1)))
  rw [h1_eq, bruhatLeftWeyl_apply_titsWeyl_of_lt s k hk 1 h_k1,
    bruhatLeftWeyl_apply_titsWeyl_of_lt s (k + 1) hl 1 h_l1, mul_one, mul_one,
    bruhatLeftWeyl_apply_titsWeyl_of_lt s (k + 1) hl s₁ h_ls1,
    bruhatLeftWeyl_apply_titsWeyl_of_lt s k hk (s₂ * s₁) h_ks21,
    bruhatLeftWeyl_apply_titsWeyl_of_lt s k hk s₂ h_ks2,
    bruhatLeftWeyl_apply_titsWeyl_of_lt s (k + 1) hl (s₁ * s₂) h_ls12]
  exact Prod.ext (congrArg (titsWeyl F m) (swap_braid_fin hab hbc hac)) rfl

private lemma bruhatLeftWeyl_sq_conj_upper {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    (l : ℕ) (hl : l + 1 < m) (u : TauCeti.upperUnitriangularGroup (Fin m) F) :
    bruhatLeftWeyl s l hl * (bruhatLeftWeyl s l hl * bruhatLeftUpper u *
        (bruhatLeftWeyl s l hl)⁻¹) * (bruhatLeftWeyl s l hl)⁻¹ =
      bruhatLeftUpper
        ⟨TauCeti.diagGL (pairUnits ⟨l, by omega⟩ ⟨l + 1, hl⟩ (-1 : Fˣ) (-1 : Fˣ)) *
            (u : Matrix.GeneralLinearGroup (Fin m) F) *
            (TauCeti.diagGL (pairUnits ⟨l, by omega⟩ ⟨l + 1, hl⟩ (-1 : Fˣ) (-1 : Fˣ)))⁻¹,
          conj_diagGL_upper _ u⟩ := by
  let l₀ : Fin m := ⟨l, by omega⟩
  let l' : Fin m := ⟨l + 1, hl⟩
  have hne : l₀ ≠ l' := fin_mk_ne _ _ (by omega)
  let s_l := Equiv.swap l₀ l'
  let d_l := pairUnits l₀ l' (-1 : Fˣ) (-1 : Fˣ)
  let u' : TauCeti.upperUnitriangularGroup (Fin m) F :=
    ⟨TauCeti.diagGL d_l * (u : Matrix.GeneralLinearGroup (Fin m) F) * (TauCeti.diagGL d_l)⁻¹,
      conj_diagGL_upper d_l u⟩
  suffices hcomm : bruhatLeftWeyl s l hl * bruhatLeftWeyl s l hl * bruhatLeftUpper u =
      bruhatLeftUpper u' * bruhatLeftWeyl s l hl * bruhatLeftWeyl s l hl by
    calc
      bruhatLeftWeyl s l hl * (bruhatLeftWeyl s l hl * bruhatLeftUpper u *
          (bruhatLeftWeyl s l hl)⁻¹) * (bruhatLeftWeyl s l hl)⁻¹
        = (bruhatLeftWeyl s l hl * bruhatLeftWeyl s l hl * bruhatLeftUpper u) *
            (bruhatLeftWeyl s l hl)⁻¹ * (bruhatLeftWeyl s l hl)⁻¹ := by group
      _ = bruhatLeftUpper u' := by
          rw [hcomm]
          group
  have hcov1 := ((isLeftCovariant_bruhatLeftWeyl hs l hl).mul
    (isLeftCovariant_bruhatLeftWeyl hs l hl)).mul (isLeftCovariant_bruhatLeftUpper s u)
  have hcov2 := ((isLeftCovariant_bruhatLeftUpper s u').mul
    (isLeftCovariant_bruhatLeftWeyl hs l hl)).mul (isLeftCovariant_bruhatLeftWeyl hs l hl)
  refine hcov1.ext_at_one hcov2 ?_
  have heval : ∀ v : TauCeti.upperUnitriangularGroup (Fin m) F,
      bruhatLeftWeyl s l hl (bruhatLeftWeyl s l hl
        ((v : Matrix.GeneralLinearGroup (Fin m) F), (1 : A))) =
        (TauCeti.diagGL d_l * (v : Matrix.GeneralLinearGroup (Fin m) F), (1 : A)) := by
    intro v
    have hv_eq : (v : Matrix.GeneralLinearGroup (Fin m) F) =
        titsWeyl F m 1 * (v : Matrix.GeneralLinearGroup (Fin m) F) := by simp
    obtain ⟨hp1, _, hj1, _⟩ := bruhatCoords_titsWeyl_mul_upper (F := F) 1 v
    rw [← hv_eq] at hp1 hj1
    have hr1 : ((bruhatLeftUnip (v : Matrix.GeneralLinearGroup (Fin m) F) :
        Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' = 0 := by
      rw [hj1]
      exact Matrix.one_apply_ne hne
    have hlt1 : (1 : Equiv.Perm (Fin m)).symm l₀ < (1 : Equiv.Perm (Fin m)).symm l' :=
      Fin.lt_def.mpr (Nat.lt_succ_self l)
    have hfac1 : bruhatLeftWeylFactor s l hl (v : Matrix.GeneralLinearGroup (Fin m) F) = 1 := by
      rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' rfl rfl]
      simp only [hr1, ↓reduceDIte, hp1, hlt1, ↓reduceIte]
    have hstep1 : bruhatLeftWeyl s l hl ((v : Matrix.GeneralLinearGroup (Fin m) F), (1 : A)) =
        (titsWeyl F m s_l * (v : Matrix.GeneralLinearGroup (Fin m) F), (1 : A)) := by
      rw [bruhatLeftWeyl_apply, hfac1, mul_one]
    obtain ⟨hp2, hd2, hj2, _⟩ := bruhatCoords_titsWeyl_mul_upper (F := F) s_l v
    have hr2 : ((bruhatLeftUnip (titsWeyl F m s_l * (v : Matrix.GeneralLinearGroup (Fin m) F)) :
        Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) l₀ l' = 0 := by
      rw [hj2]
      exact Matrix.one_apply_ne hne
    have hnot2 : ¬(s_l.symm l₀ < s_l.symm l') := by
      change ¬((Equiv.swap l₀ l').symm l₀ < (Equiv.swap l₀ l').symm l')
      rw [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact (Fin.lt_def.mpr (Nat.lt_succ_self l)).not_gt
    have hfac2 : bruhatLeftWeylFactor s l hl
        (titsWeyl F m s_l * (v : Matrix.GeneralLinearGroup (Fin m) F)) = 1 := by
      rw [bruhatLeftWeylFactor_eq s l hl _ l₀ l' rfl rfl]
      simp only [hr2, ↓reduceDIte, hp2, hnot2, ↓reduceIte, hd2]
      rw [show Equiv.swap l₀ l' * s_l = 1 from Equiv.swap_mul_self l₀ l',
        weylTorusCocycle_one, torusCocycle_one_right hs, mul_one]
    rw [hstep1, bruhatLeftWeyl_apply, hfac2, mul_one]
    exact Prod.ext (by rw [← mul_assoc, titsWeyl_swap_sq F (k := l₀) (k' := l') rfl]) rfl
  change bruhatLeftWeyl s l hl (bruhatLeftWeyl s l hl (bruhatLeftUpper u (1, 1))) =
    bruhatLeftUpper u' (bruhatLeftWeyl s l hl (bruhatLeftWeyl s l hl (1, 1)))
  rw [bruhatLeftUpper_apply, mul_one, heval u]
  have h1 := heval 1
  simp only [OneMemClass.coe_one, mul_one] at h1
  rw [h1, bruhatLeftUpper_apply]
  refine Prod.ext ?_ rfl
  change TauCeti.diagGL d_l * (u : Matrix.GeneralLinearGroup (Fin m) F) =
    (TauCeti.diagGL d_l * (u : Matrix.GeneralLinearGroup (Fin m) F) * (TauCeti.diagGL d_l)⁻¹) *
      TauCeti.diagGL d_l
  group

end NontrivialWeyl

/-! ## Elementary Bruhat permutations `X_{ij}(t)` and Weyl conjugation -/

/-- Auxiliary lower-root recursion defining `X_{j + 1 + d, j}(t)` by repeated conjugation with
adjacent left Weyl operators `bruhatLeftWeyl`. -/
def bruhatLowerPerm (s : Fˣ → Fˣ → A) {m : ℕ} (j : Fin m) :
    ∀ (d : ℕ), j.val + 1 + d < m → F → Equiv.Perm (Matrix.GeneralLinearGroup (Fin m) F × A)
  | 0, hd, t =>
      have hlt : j < ⟨j.val + 1, hd⟩ := Fin.lt_def.mpr (Nat.lt_succ_self j.val)
      bruhatLeftWeyl s j.val hd *
        bruhatLeftUpper ⟨TauCeti.transvectionUnit hlt.ne (-t),
          transvectionUnit_mem_upperUnitriangular hlt (-t)⟩ *
        (bruhatLeftWeyl s j.val hd)⁻¹
  | d + 1, hd, t =>
      bruhatLeftWeyl s (j.val + 1 + d) (by omega) *
        bruhatLowerPerm s j d (by omega) (-t) *
        (bruhatLeftWeyl s (j.val + 1 + d) (by omega))⁻¹

private lemma bruhatLowerPerm_congr (s : Fˣ → Fˣ → A) {m : ℕ} (j : Fin m) {d₁ d₂ : ℕ}
    (hd : d₁ = d₂) (h₁ : j.val + 1 + d₁ < m) (h₂ : j.val + 1 + d₂ < m) (t : F) :
    bruhatLowerPerm s j d₁ h₁ t = bruhatLowerPerm s j d₂ h₂ t := by
  subst hd
  rfl

/-- Elementary Bruhat permutation `X_{ij}(t) ∈ Perm (GL (Fin m) F × A)` associated to distinct
indices `i ≠ j` in `Fin m` and `t : F`, defined as `L_{e_{ij}(t)}` for `i < j`,
`L_j * X_{j, j+1}(-t) * L_j⁻¹` for `i = j + 1`, and inductively
`L_{i-1} * X_{i-1, j}(-t) * L_{i-1}⁻¹` for `i > j + 1` (`thm:bruhat-steinberg-weyl-conj`). -/
def bruhatElemPerm (s : Fˣ → Fˣ → A) {m : ℕ} {i j : Fin m} (hij : i ≠ j) (t : F) :
    Equiv.Perm (Matrix.GeneralLinearGroup (Fin m) F × A) :=
  if hlt : i < j then
    bruhatLeftUpper ⟨TauCeti.transvectionUnit hij t, transvectionUnit_mem_upperUnitriangular hlt t⟩
  else
    bruhatLowerPerm s j (i.val - j.val - 1) (by
      have hgt : j.val < i.val := Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
      have hi_lt := i.isLt
      omega) t

/-- Index and parameter congruence for `bruhatElemPerm`. -/
theorem bruhatElemPerm_congr (s : Fˣ → Fˣ → A) {m : ℕ} {i₁ i₂ j₁ j₂ : Fin m}
    (hi : i₁ = i₂) (hj : j₁ = j₂) (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) {t₁ t₂ : F} (ht : t₁ = t₂) :
    bruhatElemPerm s h₁ t₁ = bruhatElemPerm s h₂ t₂ := by
  subst hi
  subst hj
  subst ht
  rfl

/-- On upper root pairs `i < j`, `bruhatElemPerm s hij t` acts by `bruhatLeftUpper` of
`transvectionUnit hij t`. -/
theorem bruhatElemPerm_of_lt (s : Fˣ → Fˣ → A) {m : ℕ} {i j : Fin m} (hlt : i < j) (t : F) :
    bruhatElemPerm s hlt.ne t =
      bruhatLeftUpper
        ⟨TauCeti.transvectionUnit hlt.ne t, transvectionUnit_mem_upperUnitriangular hlt t⟩ := by
  simp [bruhatElemPerm, hlt]

/-- On adjacent lower root pairs `i = j + 1`, `X_{j+1, j}(t) = L_j * X_{j, j+1}(-t) * L_j⁻¹`. -/
theorem bruhatElemPerm_adj_gt (s : Fˣ → Fˣ → A) {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (hi : i.val = j.val + 1) (t : F) :
    bruhatElemPerm s hij t =
      bruhatLeftWeyl s j.val (hi ▸ i.isLt) *
        bruhatElemPerm s
          (Fin.ne_of_val_ne (show j.val ≠ j.val + 1 by omega) :
            j ≠ ⟨j.val + 1, hi ▸ i.isLt⟩) (-t) *
        (bruhatLeftWeyl s j.val (hi ▸ i.isLt))⁻¹ := by
  have hnot : ¬(i < j) := by
    rw [Fin.lt_def]
    omega
  have hlt : j < ⟨j.val + 1, hi ▸ i.isLt⟩ := Fin.lt_def.mpr (Nat.lt_succ_self j.val)
  have hlhs : bruhatElemPerm s hij t = bruhatLowerPerm s j 0 (hi ▸ i.isLt) t := by
    rw [bruhatElemPerm]
    simp only [hnot, ↓reduceDIte]
    exact bruhatLowerPerm_congr s j (by omega) _ (hi ▸ i.isLt) t
  rw [hlhs, bruhatLowerPerm, bruhatElemPerm_of_lt s hlt (-t)]

/-- Inductive step for non-adjacent lower root pairs `j + 1 < i`:
`X_{i, j}(t) = L_{i-1} * X_{i-1, j}(-t) * L_{i-1}⁻¹`. -/
theorem bruhatElemPerm_step_gt (s : Fˣ → Fˣ → A) {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (hgt : j.val + 1 < i.val) (t : F) :
    bruhatElemPerm s hij t =
      bruhatLeftWeyl s (i.val - 1) (Nat.sub_add_cancel (by omega : 1 ≤ i.val) ▸ i.isLt) *
        bruhatElemPerm s
          (Fin.ne_of_val_ne (show i.val - 1 ≠ j.val by omega) :
            (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ : Fin m) ≠ j) (-t) *
        (bruhatLeftWeyl s (i.val - 1)
          (Nat.sub_add_cancel (by omega : 1 ≤ i.val) ▸ i.isLt))⁻¹ := by
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  have hnot : ¬(i < j) := by
    rw [Fin.lt_def]
    omega
  have hnot' : ¬((⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ : Fin m) < j) := by
    rw [Fin.lt_def]
    exact not_lt.mpr (by omega : j.val ≤ i.val - 1)
  let d : ℕ := i.val - 1 - j.val - 1
  have hd_succ : i.val - j.val - 1 = d + 1 := by omega
  have hd_i' : (i.val - 1) - j.val - 1 = d := by omega
  have hl_eq : j.val + 1 + d = i.val - 1 := by omega
  have hlhs : bruhatElemPerm s hij t =
      bruhatLowerPerm s j (d + 1) (by omega) t := by
    rw [bruhatElemPerm]
    simp only [hnot, ↓reduceDIte]
    exact bruhatLowerPerm_congr s j hd_succ _ (by omega) t
  have hrhs :
      bruhatElemPerm s
        (Fin.ne_of_val_ne (show i.val - 1 ≠ j.val by omega) :
          (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ : Fin m) ≠ j) (-t) =
      bruhatLowerPerm s j d (by omega) (-t) := by
    rw [bruhatElemPerm]
    simp only [hnot', ↓reduceDIte]
    exact bruhatLowerPerm_congr s j hd_i' _ (by omega) (-t)
  rw [hlhs, bruhatLowerPerm, hrhs, bruhatLeftWeyl_congr s hl_eq]

/-- Steinberg relation **(S1)** for `bruhatElemPerm`: `X_{ij}(r) * X_{ij}(t) = X_{ij}(r + t)`
(`thm:bruhat-steinberg-weyl-conj`). -/
theorem bruhatElemPerm_add (s : Fˣ → Fˣ → A) {m : ℕ} {i j : Fin m} (hij : i ≠ j) (r t : F) :
    bruhatElemPerm s hij r * bruhatElemPerm s hij t = bruhatElemPerm s hij (r + t) := by
  by_cases hlt : i < j
  · rw [bruhatElemPerm_of_lt s hlt r, bruhatElemPerm_of_lt s hlt t,
      bruhatElemPerm_of_lt s hlt (r + t), ← bruhatLeftUpper_mul]
    exact congrArg bruhatLeftUpper (Subtype.ext (TauCeti.transvectionUnit_add hlt.ne r t).symm)
  · have haux : ∀ (d : ℕ) (hd : j.val + 1 + d < m) (x y : F),
        bruhatLowerPerm s j d hd x * bruhatLowerPerm s j d hd y =
          bruhatLowerPerm s j d hd (x + y) := by
      intro d
      induction d with
      | zero =>
          intro hd x y
          have hlt' : j < ⟨j.val + 1, hd⟩ := Fin.lt_def.mpr (Nat.lt_succ_self j.val)
          let ux : TauCeti.upperUnitriangularGroup (Fin m) F :=
            ⟨TauCeti.transvectionUnit hlt'.ne (-x),
              transvectionUnit_mem_upperUnitriangular hlt' (-x)⟩
          let uy : TauCeti.upperUnitriangularGroup (Fin m) F :=
            ⟨TauCeti.transvectionUnit hlt'.ne (-y),
              transvectionUnit_mem_upperUnitriangular hlt' (-y)⟩
          let uxy : TauCeti.upperUnitriangularGroup (Fin m) F :=
            ⟨TauCeti.transvectionUnit hlt'.ne (-(x + y)),
              transvectionUnit_mem_upperUnitriangular hlt' (-(x + y))⟩
          have hmid : bruhatLeftUpper (A := A) ux * bruhatLeftUpper uy = bruhatLeftUpper uxy := by
            rw [← bruhatLeftUpper_mul]
            refine congrArg bruhatLeftUpper (Subtype.ext ?_)
            change TauCeti.transvectionUnit hlt'.ne (-x) * TauCeti.transvectionUnit hlt'.ne (-y) =
              TauCeti.transvectionUnit hlt'.ne (-(x + y))
            rw [← TauCeti.transvectionUnit_add]
            exact congrArg (TauCeti.transvectionUnit hlt'.ne) (by ring)
          change (bruhatLeftWeyl s j.val hd * bruhatLeftUpper ux * (bruhatLeftWeyl s j.val hd)⁻¹) *
              (bruhatLeftWeyl s j.val hd * bruhatLeftUpper uy * (bruhatLeftWeyl s j.val hd)⁻¹) =
            bruhatLeftWeyl s j.val hd * bruhatLeftUpper uxy * (bruhatLeftWeyl s j.val hd)⁻¹
          calc
            (bruhatLeftWeyl s j.val hd * bruhatLeftUpper ux * (bruhatLeftWeyl s j.val hd)⁻¹) *
                (bruhatLeftWeyl s j.val hd * bruhatLeftUpper uy * (bruhatLeftWeyl s j.val hd)⁻¹)
              = bruhatLeftWeyl s j.val hd * (bruhatLeftUpper ux * bruhatLeftUpper uy) *
                  (bruhatLeftWeyl s j.val hd)⁻¹ := by group
            _ = bruhatLeftWeyl s j.val hd * bruhatLeftUpper uxy *
                  (bruhatLeftWeyl s j.val hd)⁻¹ := by rw [hmid]
      | succ d ih =>
          intro hd x y
          simp only [bruhatLowerPerm]
          have hneg : -(x + y) = -x + -y := by ring
          calc
            bruhatLeftWeyl s (j.val + 1 + d) _ * bruhatLowerPerm s j d _ (-x) *
                (bruhatLeftWeyl s (j.val + 1 + d) _)⁻¹ *
                (bruhatLeftWeyl s (j.val + 1 + d) _ * bruhatLowerPerm s j d _ (-y) *
                  (bruhatLeftWeyl s (j.val + 1 + d) _)⁻¹)
              = bruhatLeftWeyl s (j.val + 1 + d) _ *
                  (bruhatLowerPerm s j d _ (-x) * bruhatLowerPerm s j d _ (-y)) *
                  (bruhatLeftWeyl s (j.val + 1 + d) _)⁻¹ := by group
            _ = _ := by rw [ih _ (-x) (-y), hneg]
    simp only [bruhatElemPerm, hlt, ↓reduceDIte]
    exact haux _ _ r t

section NontrivialSteinberg

omit [CommGroup A] in
private lemma titsSign_swap_eval {m : ℕ} (k : ℕ) (hk : k + 1 < m) (x : Fin m) :
    titsSign F m (Equiv.swap (⟨k, by omega⟩ : Fin m) ⟨k + 1, hk⟩) x =
      if x = ⟨k, by omega⟩ then -1 else 1 := by
  rw [titsSign_adj_swap F (k := ⟨k, by omega⟩) (k' := ⟨k + 1, hk⟩) rfl, pairUnits_eval]
  split_ifs
  all_goals rfl

omit [CommGroup A] in
private lemma titsSign_swap_scale_neg {m : ℕ} (k : ℕ) (hk : k + 1 < m) {a b : Fin m} (hab : a ≠ b)
    (h : a.val = k ∨ b.val = k) (t : F) :
    ((titsSign F m (Equiv.swap (⟨k, by omega⟩ : Fin m) ⟨k + 1, hk⟩) a : Fˣ) : F) * t *
      (((titsSign F m (Equiv.swap (⟨k, by omega⟩ : Fin m) ⟨k + 1, hk⟩) b)⁻¹ : Fˣ) : F) = -t := by
  rw [titsSign_swap_eval k hk a, titsSign_swap_eval k hk b]
  rcases h with ha | hb
  · have ha' : a = ⟨k, by omega⟩ := Fin.ext ha
    have hb' : b ≠ ⟨k, by omega⟩ := fun hbeq ↦ hab (ha'.trans hbeq.symm)
    simp [ha', hb']
  · have hb' : b = ⟨k, by omega⟩ := Fin.ext hb
    have ha' : a ≠ ⟨k, by omega⟩ := fun haeq ↦ hab (haeq.trans hb'.symm)
    simp [ha', hb']

omit [CommGroup A] in
private lemma titsSign_swap_scale_pos {m : ℕ} (k : ℕ) (hk : k + 1 < m) {a b : Fin m}
    (ha : a.val ≠ k) (hb : b.val ≠ k) (t : F) :
    ((titsSign F m (Equiv.swap (⟨k, by omega⟩ : Fin m) ⟨k + 1, hk⟩) a : Fˣ) : F) * t *
      (((titsSign F m (Equiv.swap (⟨k, by omega⟩ : Fin m) ⟨k + 1, hk⟩) b)⁻¹ : Fˣ) : F) = t := by
  have ha' : a ≠ ⟨k, by omega⟩ := Fin.ne_of_val_ne ha
  have hb' : b ≠ ⟨k, by omega⟩ := Fin.ne_of_val_ne hb
  rw [titsSign_swap_eval k hk a, titsSign_swap_eval k hk b]
  simp [ha', hb']

variable [Nontrivial Fˣ]

private lemma isLeftCovariant_bruhatElemPerm_aux {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    {m : ℕ} :
    ∀ (d : ℕ) {i j : Fin m} (hij : i ≠ j), i.val - j.val ≤ d → ∀ (t : F),
      IsLeftCovariant s (bruhatElemPerm s hij t) (TauCeti.transvectionUnit hij t)
  | 0, i, j, hij, hd, t => by
      have hlt : i < j := Fin.lt_def.mpr (by
        have hne := Fin.val_ne_of_ne hij
        omega)
      rw [bruhatElemPerm_of_lt s hlt t]
      exact isLeftCovariant_bruhatLeftUpper s _
  | d + 1, i, j, hij, hd, t => by
      have hi_lt := i.isLt
      have hj_lt_m := j.isLt
      by_cases hlt : i < j
      · rw [bruhatElemPerm_of_lt s hlt t]
        exact isLeftCovariant_bruhatLeftUpper s _
      · rcases eq_or_lt_of_le (show j.val + 1 ≤ i.val by
            have hle := not_lt.mp (mt Fin.lt_def.mpr hlt)
            have hne := Fin.val_ne_of_ne hij
            omega) with h_adj | h_step
        · rw [bruhatElemPerm_adj_gt s hij h_adj.symm t]
          have hj_lt : j < ⟨j.val + 1, h_adj.symm ▸ i.isLt⟩ :=
            Fin.lt_def.mpr (Nat.lt_succ_self j.val)
          have hcov_mid := isLeftCovariant_bruhatElemPerm_aux hs 0 hj_lt.ne (by omega) (-t)
          have hcov_w := isLeftCovariant_bruhatLeftWeyl hs j.val (h_adj.symm ▸ i.isLt)
          have hcov := (hcov_w.mul hcov_mid).mul hcov_w.inv
          have hmat : titsWeyl F m (Equiv.swap ⟨j.val, by omega⟩ ⟨j.val + 1, h_adj.symm ▸ i.isLt⟩) *
              TauCeti.transvectionUnit hj_lt.ne (-t) *
              (titsWeyl F m (Equiv.swap ⟨j.val, by omega⟩ ⟨j.val + 1, h_adj.symm ▸ i.isLt⟩))⁻¹ =
              TauCeti.transvectionUnit hij t := by
            rw [titsWeyl_conj_transvectionUnit,
              titsSign_swap_scale_neg j.val (h_adj.symm ▸ i.isLt) hj_lt.ne (Or.inl rfl) (-t),
              neg_neg]
            have hsw1 : Equiv.swap (⟨j.val, by omega⟩ : Fin m) ⟨j.val + 1, h_adj.symm ▸ i.isLt⟩ j =
                i := by
              rw [show (⟨j.val, by omega⟩ : Fin m) = j from rfl, Equiv.swap_apply_left]
              exact Fin.ext h_adj
            have hsw2 : Equiv.swap (⟨j.val, by omega⟩ : Fin m) ⟨j.val + 1, h_adj.symm ▸ i.isLt⟩
                ⟨j.val + 1, h_adj.symm ▸ i.isLt⟩ = j := Equiv.swap_apply_right _ _
            exact transvectionUnit_congr_idx hsw1 hsw2 _ hij rfl
          rwa [hmat] at hcov
        · rw [bruhatElemPerm_step_gt s hij h_step t]
          have hi1_lt : i.val - 1 < m := Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt
          have hi'j : (⟨i.val - 1, hi1_lt⟩ : Fin m) ≠ j := fin_mk_ne _ _ (by omega)
          have hcov_mid := isLeftCovariant_bruhatElemPerm_aux hs d hi'j
            (show (i.val - 1) - j.val ≤ d by omega) (-t)
          have hl : (i.val - 1) + 1 < m := Nat.sub_add_cancel (by omega : 1 ≤ i.val) ▸ i.isLt
          have hcov_w := isLeftCovariant_bruhatLeftWeyl hs (i.val - 1) hl
          have hcov := (hcov_w.mul hcov_mid).mul hcov_w.inv
          have hmat : titsWeyl F m (Equiv.swap ⟨i.val - 1, by omega⟩ ⟨(i.val - 1) + 1, hl⟩) *
              TauCeti.transvectionUnit hi'j (-t) *
              (titsWeyl F m (Equiv.swap ⟨i.val - 1, by omega⟩ ⟨(i.val - 1) + 1, hl⟩))⁻¹ =
              TauCeti.transvectionUnit hij t := by
            rw [titsWeyl_conj_transvectionUnit,
              titsSign_swap_scale_neg (i.val - 1) hl hi'j (Or.inl rfl) (-t), neg_neg]
            have hsw1 : Equiv.swap (⟨i.val - 1, by omega⟩ : Fin m) ⟨(i.val - 1) + 1, hl⟩
                ⟨i.val - 1, hi1_lt⟩ = i := by
              rw [Equiv.swap_apply_left]
              exact Fin.ext (show (i.val - 1) + 1 = i.val by omega)
            have hsw2 : Equiv.swap (⟨i.val - 1, by omega⟩ : Fin m) ⟨(i.val - 1) + 1, hl⟩ j = j :=
              Equiv.swap_apply_of_ne_of_ne (fin_mk_ne hj_lt_m _ (by omega))
                (fin_mk_ne hj_lt_m _ (by omega))
            exact transvectionUnit_congr_idx hsw1 hsw2 _ hij rfl
          rwa [hmat] at hcov

/-- Every elementary Bruhat permutation `bruhatElemPerm s hij t` is left-covariant over
`TauCeti.transvectionUnit hij t` when `Nontrivial Fˣ` (`thm:bruhat-steinberg-weyl-conj`). -/
theorem isLeftCovariant_bruhatElemPerm {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    {i j : Fin m} (hij : i ≠ j) (t : F) :
    IsLeftCovariant s (bruhatElemPerm s hij t) (TauCeti.transvectionUnit hij t) :=
  isLeftCovariant_bruhatElemPerm_aux hs (i.val - j.val) hij le_rfl t

private lemma braid_sq_conj {G : Type*} [Group G] {a b z : G} (hbr : a * b * a = b * a * b) :
    a * (a * (b * (a * z * a⁻¹) * b⁻¹) * a⁻¹) * a⁻¹ =
      b * (a * (b * (b * z * b⁻¹) * b⁻¹) * a⁻¹) * b⁻¹ := by
  have hsq : a * a * b * a = b * a * b * b := by
    calc
      a * a * b * a = a * (a * b * a) := by group
      _ = a * (b * a * b) := by rw [hbr]
      _ = (a * b * a) * b := by group
      _ = b * a * b * b := by rw [hbr]
  calc
    a * (a * (b * (a * z * a⁻¹) * b⁻¹) * a⁻¹) * a⁻¹
      = (a * a * b * a) * z * (a * a * b * a)⁻¹ := by group
    _ = (b * a * b * b) * z * (b * a * b * b)⁻¹ := by rw [hsq]
    _ = b * (a * (b * (b * z * b⁻¹) * b⁻¹) * a⁻¹) * b⁻¹ := by group

private lemma braid_inv_conj {G : Type*} [Group G] {a b z : G} (hbr : b * a * b = a * b * a) :
    b * (a * z * a⁻¹) * b⁻¹ = a * (b * (a * (b⁻¹ * z * b) * a⁻¹) * b⁻¹) * a⁻¹ := by
  calc
    b * (a * z * a⁻¹) * b⁻¹
      = (b * a * b) * (b⁻¹ * z * b) * (b * a * b)⁻¹ := by group
    _ = (a * b * a) * (b⁻¹ * z * b) * (a * b * a)⁻¹ := by rw [hbr]
    _ = a * (b * (a * (b⁻¹ * z * b) * a⁻¹) * b⁻¹) * a⁻¹ := by group

private lemma bruhatLeftWeyl_conj_elemPerm_upper (s : Fˣ → Fˣ → A) {m : ℕ}
    (k : ℕ) (hk : k + 1 < m) {i j : Fin m} (hlt : i < j) (t : F) :
    let s_k := Equiv.swap (⟨k, by omega⟩ : Fin m) ⟨k + 1, hk⟩
    bruhatLeftWeyl s k hk * bruhatElemPerm s hlt.ne t * (bruhatLeftWeyl s k hk)⁻¹ =
      bruhatElemPerm s (s_k.injective.ne hlt.ne)
        ((titsSign F m s_k i : F) * t * (((titsSign F m s_k j)⁻¹ : Fˣ) : F)) := by
  let k₀ : Fin m := ⟨k, by omega⟩
  let k' : Fin m := ⟨k + 1, hk⟩
  have hkk' : k₀ < k' := Fin.lt_def.mpr (Nat.lt_succ_self k)
  let s_k := Equiv.swap k₀ k'
  change bruhatLeftWeyl s k hk * bruhatElemPerm s hlt.ne t * (bruhatLeftWeyl s k hk)⁻¹ =
    bruhatElemPerm s (s_k.injective.ne hlt.ne)
      ((titsSign F m s_k i : F) * t * (((titsSign F m s_k j)⁻¹ : Fˣ) : F))
  by_cases hsame : i = k₀ ∧ j = k'
  · obtain ⟨hik₀, hjk'⟩ := hsame
    have hik_val : i.val = k := congrArg Fin.val hik₀
    rw [titsSign_swap_scale_neg k hk hlt.ne (Or.inl hik_val) t]
    have hji_eq : s_k i = j := by rw [hik₀, hjk', Equiv.swap_apply_left]
    have hij_eq : s_k j = i := by rw [hik₀, hjk', Equiv.swap_apply_right]
    have hj_adj : j.val = i.val + 1 := by
      rw [hjk', hik₀]
    have hj_mk : (⟨i.val + 1, hj_adj ▸ j.isLt⟩ : Fin m) = j := Fin.ext hj_adj.symm
    rw [bruhatElemPerm_congr s hji_eq hij_eq (s_k.injective.ne hlt.ne) hlt.ne' rfl,
      bruhatElemPerm_adj_gt s hlt.ne' hj_adj (-t), neg_neg,
      bruhatLeftWeyl_congr s hik_val _ hk,
      bruhatElemPerm_congr s rfl hj_mk _ hlt.ne rfl]
  · have hnot_opp : ¬(i = k' ∧ j = k₀) := fun ⟨hik', hjk₀⟩ ↦ by
      rw [hik', hjk₀] at hlt
      exact hlt.not_gt hkk'
    have hlt' : s_k i < s_k j :=
      (adj_swap_lt_iff (k := k₀) (k' := k') rfl hsame hnot_opp).mpr hlt
    have hu0 : ((TauCeti.transvectionUnit hlt.ne t : Matrix.GeneralLinearGroup (Fin m) F) :
        Matrix (Fin m) (Fin m) F) k₀ k' = 0 := by
      rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
        Matrix.one_apply_ne hkk'.ne, zero_add, Matrix.single_apply,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hsame h)]
    have hpeel := bruhatLeftWeyl_comp_leftUpper_of_zero s k hk
      ⟨TauCeti.transvectionUnit hlt.ne t, transvectionUnit_mem_upperUnitriangular hlt t⟩ hu0
    rw [bruhatElemPerm_of_lt s hlt t, bruhatElemPerm_of_lt s hlt',
      mul_inv_eq_iff_eq_mul, hpeel]
    refine congrArg (· * bruhatLeftWeyl s k hk) (congrArg bruhatLeftUpper (Subtype.ext ?_))
    exact titsWeyl_conj_transvectionUnit F s_k hlt.ne t

private lemma bruhatLeftWeyl_conj_elemPerm_adj {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    {m : ℕ} (k : ℕ) (hk : k + 1 < m) {i j : Fin m} (hij : i ≠ j) (hi : i.val = j.val + 1)
    (t : F) :
    let s_k := Equiv.swap (⟨k, by omega⟩ : Fin m) ⟨k + 1, hk⟩
    bruhatLeftWeyl s k hk * bruhatElemPerm s hij t * (bruhatLeftWeyl s k hk)⁻¹ =
      bruhatElemPerm s (s_k.injective.ne hij)
        ((titsSign F m s_k i : F) * t * (((titsSign F m s_k j)⁻¹ : Fˣ) : F)) := by
  have hi_lt := i.isLt
  have hj_lt_m := j.isLt
  let k₀ : Fin m := ⟨k, by omega⟩
  let k' : Fin m := ⟨k + 1, hk⟩
  let s_k := Equiv.swap k₀ k'
  have hj_lt : j < i := Fin.lt_def.mpr (by omega)
  have hi_eq : (⟨j.val + 1, hi ▸ i.isLt⟩ : Fin m) = i := Fin.ext hi.symm
  change bruhatLeftWeyl s k hk * bruhatElemPerm s hij t * (bruhatLeftWeyl s k hk)⁻¹ =
    bruhatElemPerm s (s_k.injective.ne hij)
      ((titsSign F m s_k i : F) * t * (((titsSign F m s_k j)⁻¹ : Fˣ) : F))
  by_cases hkj : k = j.val
  · rw [titsSign_swap_scale_neg k hk hij (Or.inr hkj.symm) t]
    have hik' : i = k' := Fin.ext (show i.val = k + 1 by omega)
    have hjk₀ : j = k₀ := Fin.ext hkj.symm
    rw [bruhatElemPerm_adj_gt s hij hi t,
      bruhatElemPerm_congr s rfl hi_eq _ hj_lt.ne rfl,
      bruhatLeftWeyl_congr s hkj.symm (hi ▸ i.isLt) hk,
      bruhatElemPerm_of_lt s hj_lt (-t), bruhatLeftWeyl_sq_conj_upper hs k hk]
    have hsw_i : s_k i = j := by rw [hik', hjk₀, Equiv.swap_apply_right]
    have hsw_j : s_k j = i := by rw [hjk₀, hik', Equiv.swap_apply_left]
    rw [bruhatElemPerm_congr s hsw_i hsw_j _ hj_lt.ne rfl, bruhatElemPerm_of_lt s hj_lt (-t)]
    refine congrArg bruhatLeftUpper (Subtype.ext ?_)
    change TauCeti.diagGL (pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ)) *
        TauCeti.transvectionUnit hj_lt.ne (-t) *
        (TauCeti.diagGL (pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ)))⁻¹ =
      TauCeti.transvectionUnit hj_lt.ne (-t)
    rw [TauCeti.diagGL_mul_transvectionUnit_mul_inv]
    have hp1 : pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ) j = -1 := by
      rw [pairUnits_eval]
      simp [hjk₀]
    have hp2 : pairUnits k₀ k' (-1 : Fˣ) (-1 : Fˣ) i = -1 := by
      rw [pairUnits_eval]
      simp [hik']
    rw [hp1, hp2]
    exact congrArg (TauCeti.transvectionUnit hj_lt.ne) (by simp)
  · by_cases hki : k = j.val + 1
    · have hik : i.val = k := hi.trans hki.symm
      rw [titsSign_swap_scale_neg k hk hij (Or.inl hik) t]
      have hik₀ : i = k₀ := Fin.ext hik
      have hjk_ne : j ≠ k₀ := fin_mk_ne hj_lt_m _ (by omega)
      have hjk'_ne : j ≠ k' := fin_mk_ne hj_lt_m hk (by omega)
      have hsw_i : s_k i = k' := by rw [hik₀, Equiv.swap_apply_left]
      have hsw_j : s_k j = j := Equiv.swap_apply_of_ne_of_ne hjk_ne hjk'_ne
      have hk'_gt : j.val + 1 < k'.val := show j.val + 1 < k + 1 by omega
      have hk'_ne : k' ≠ j := fin_mk_ne hk hj_lt_m (by omega)
      rw [bruhatElemPerm_congr s hsw_i hsw_j _ hk'_ne rfl,
        bruhatElemPerm_step_gt s hk'_ne hk'_gt (-t), neg_neg]
      have hi_pred : (⟨k'.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k'.val 1) hk⟩ : Fin m) = i :=
        Fin.ext (show (k + 1) - 1 = i.val by omega)
      rw [bruhatElemPerm_congr s hi_pred rfl _ hij rfl,
        bruhatLeftWeyl_congr s (show (k + 1) - 1 = k by omega) _ hk]
    · by_cases hjk1 : j.val = k + 1
      · rw [titsSign_swap_scale_pos k hk (by omega) (by omega) t]
        have hjb : j = k' := Fin.ext hjk1
        have hl : k + 2 < m := by omega
        let c : Fin m := ⟨k + 2, hl⟩
        have hic : i = c := Fin.ext (show i.val = k + 2 by omega)
        have hsw_i : s_k i = c := by
          rw [hic]
          exact Equiv.swap_apply_of_ne_of_ne (fin_mk_ne hl _ (by omega))
            (fin_mk_ne hl hk (by omega))
        have hsw_j : s_k j = k₀ := by rw [hjb, Equiv.swap_apply_right]
        have hck₀ : c ≠ k₀ := fin_mk_ne hl _ (by omega)
        rw [bruhatElemPerm_adj_gt s hij hi t,
          bruhatElemPerm_congr s rfl hi_eq _ hj_lt.ne rfl,
          bruhatElemPerm_congr s hsw_i hsw_j _ hck₀ rfl,
          bruhatLeftWeyl_congr s hjk1 (hi ▸ i.isLt) hl,
          braid_inv_conj (bruhatLeftWeyl_braid hs k hk hl)]
        have hk₀c : k₀ < c := Fin.lt_def.mpr (show k < k + 2 by omega)
        have hc1 : bruhatLeftWeyl s k hk * bruhatElemPerm s hk₀c.ne t *
            (bruhatLeftWeyl s k hk)⁻¹ = bruhatElemPerm s hj_lt.ne (-t) := by
          rw [bruhatLeftWeyl_conj_elemPerm_upper s k hk hk₀c t,
            titsSign_swap_scale_neg k hk hk₀c.ne (Or.inl rfl) t]
          have hs1 : s_k k₀ = j := by rw [hjb, Equiv.swap_apply_left]
          have hs2 : s_k c = i := by
            rw [← hic, hsw_i]
            exact hic.symm
          exact bruhatElemPerm_congr s hs1 hs2 _ hj_lt.ne rfl
        have hinv1 : (bruhatLeftWeyl s k hk)⁻¹ * bruhatElemPerm s hj_lt.ne (-t) *
            bruhatLeftWeyl s k hk = bruhatElemPerm s hk₀c.ne t := by
          rw [← hc1]
          group
        have hk₀k' : k₀ < k' := Fin.lt_def.mpr (Nat.lt_succ_self k)
        have hc2 : bruhatLeftWeyl s (k + 1) hl * bruhatElemPerm s hk₀c.ne t *
            (bruhatLeftWeyl s (k + 1) hl)⁻¹ = bruhatElemPerm s hk₀k'.ne t := by
          rw [bruhatLeftWeyl_conj_elemPerm_upper s (k + 1) hl hk₀c t,
            titsSign_swap_scale_pos (k + 1) hl (show k ≠ k + 1 by omega)
              (show k + 2 ≠ k + 1 by omega) t]
          have hs1 : Equiv.swap (⟨k + 1, by omega⟩ : Fin m) c k₀ = k₀ :=
            Equiv.swap_apply_of_ne_of_ne (fin_mk_ne _ _ (by omega))
              (fin_mk_ne _ hl (by omega))
          have hs2 : Equiv.swap (⟨k + 1, by omega⟩ : Fin m) c c = k' := Equiv.swap_apply_right _ _
          exact bruhatElemPerm_congr s hs1 hs2 _ hk₀k'.ne rfl
        have hk'k₀ : k' ≠ k₀ := hk₀k'.ne'
        have hc3 : bruhatLeftWeyl s k hk * bruhatElemPerm s hk₀k'.ne t *
            (bruhatLeftWeyl s k hk)⁻¹ = bruhatElemPerm s hk'k₀ (-t) := by
          rw [bruhatElemPerm_adj_gt s hk'k₀ rfl (-t), neg_neg]
        rw [hinv1, hc2, hc3, bruhatElemPerm_step_gt s hck₀ (show k + 1 < k + 2 by omega) t]
        have hc_pred : (⟨c.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le c.val 1) hl⟩ : Fin m) = k' :=
          Fin.ext (show (k + 2) - 1 = k + 1 by omega)
        rw [bruhatElemPerm_congr s hc_pred rfl _ hk'k₀ rfl,
          bruhatLeftWeyl_congr s (show (k + 2) - 1 = k + 1 by omega) _ hl]
      · rw [titsSign_swap_scale_pos k hk (by omega) (by omega) t]
        have hdist : k + 1 < j.val ∨ j.val + 1 < k := by omega
        have hcomm := bruhatLeftWeyl_comm_distant hs hk (hi ▸ i.isLt) hdist
        have hik_ne : i ≠ k₀ := fin_mk_ne hi_lt _ (by omega)
        have hik'_ne : i ≠ k' := fin_mk_ne hi_lt hk (by omega)
        have hjk_ne : j ≠ k₀ := fin_mk_ne hj_lt_m _ (by omega)
        have hjk'_ne : j ≠ k' := fin_mk_ne hj_lt_m hk (by omega)
        have hsw_i : s_k i = i := Equiv.swap_apply_of_ne_of_ne hik_ne hik'_ne
        have hsw_j : s_k j = j := Equiv.swap_apply_of_ne_of_ne hjk_ne hjk'_ne
        have hc_up : bruhatLeftWeyl s k hk * bruhatElemPerm s hj_lt.ne (-t) *
            (bruhatLeftWeyl s k hk)⁻¹ = bruhatElemPerm s hj_lt.ne (-t) := by
          rw [bruhatLeftWeyl_conj_elemPerm_upper s k hk hj_lt (-t),
            titsSign_swap_scale_pos k hk (by omega) (by omega) (-t)]
          exact bruhatElemPerm_congr s hsw_j hsw_i _ hj_lt.ne rfl
        rw [bruhatElemPerm_congr s hsw_i hsw_j _ hij rfl,
          bruhatElemPerm_adj_gt s hij hi t,
          bruhatElemPerm_congr s rfl hi_eq _ hj_lt.ne rfl]
        calc
          bruhatLeftWeyl s k hk *
              (bruhatLeftWeyl s j.val (hi ▸ i.isLt) * bruhatElemPerm s hj_lt.ne (-t) *
                (bruhatLeftWeyl s j.val (hi ▸ i.isLt))⁻¹) *
              (bruhatLeftWeyl s k hk)⁻¹
            = (bruhatLeftWeyl s k hk * bruhatLeftWeyl s j.val (hi ▸ i.isLt)) *
                bruhatElemPerm s hj_lt.ne (-t) *
                (bruhatLeftWeyl s k hk * bruhatLeftWeyl s j.val (hi ▸ i.isLt))⁻¹ := by group
          _ = (bruhatLeftWeyl s j.val (hi ▸ i.isLt) * bruhatLeftWeyl s k hk) *
                bruhatElemPerm s hj_lt.ne (-t) *
                (bruhatLeftWeyl s j.val (hi ▸ i.isLt) * bruhatLeftWeyl s k hk)⁻¹ := by
              rw [hcomm.eq]
          _ = bruhatLeftWeyl s j.val (hi ▸ i.isLt) *
                (bruhatLeftWeyl s k hk * bruhatElemPerm s hj_lt.ne (-t) *
                  (bruhatLeftWeyl s k hk)⁻¹) *
                (bruhatLeftWeyl s j.val (hi ▸ i.isLt))⁻¹ := by group
          _ = _ := by rw [hc_up]

private lemma bruhatLeftWeyl_conj_elemPerm_aux {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s)
    {m : ℕ} :
    ∀ (D : ℕ) (k : ℕ) (hk : k + 1 < m) {i j : Fin m} (hij : i ≠ j),
      i.val - j.val ≤ D → ∀ (t : F),
        let s_k := Equiv.swap (⟨k, by omega⟩ : Fin m) ⟨k + 1, hk⟩
        bruhatLeftWeyl s k hk * bruhatElemPerm s hij t * (bruhatLeftWeyl s k hk)⁻¹ =
          bruhatElemPerm s (s_k.injective.ne hij)
            ((titsSign F m s_k i : F) * t * (((titsSign F m s_k j)⁻¹ : Fˣ) : F))
  | 0, k, hk, i, j, hij, hD, t => by
      have hlt : i < j := Fin.lt_def.mpr (by
        have hne := Fin.val_ne_of_ne hij
        omega)
      exact bruhatLeftWeyl_conj_elemPerm_upper s k hk hlt t
  | 1, k, hk, i, j, hij, hD, t => by
      by_cases hlt : i < j
      · exact bruhatLeftWeyl_conj_elemPerm_upper s k hk hlt t
      · have hi : i.val = j.val + 1 := by
          have hle := not_lt.mp (mt Fin.lt_def.mpr hlt)
          have hne := Fin.val_ne_of_ne hij
          omega
        exact bruhatLeftWeyl_conj_elemPerm_adj hs k hk hij hi t
  | D + 2, k, hk, i, j, hij, hD, t => by
      by_cases hle1 : i.val - j.val ≤ D + 1
      · exact bruhatLeftWeyl_conj_elemPerm_aux hs (D + 1) k hk hij hle1 t
      · have hi_lt := i.isLt
        have hj_lt_m := j.isLt
        have hgt : j.val + 1 < i.val := by omega
        let k₀ : Fin m := ⟨k, by omega⟩
        let k' : Fin m := ⟨k + 1, hk⟩
        let s_k := Equiv.swap k₀ k'
        have hi₁_lt : i.val - 1 < m := Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt
        let i₁ : Fin m := ⟨i.val - 1, hi₁_lt⟩
        have hi₁_val : i₁.val = i.val - 1 := by rfl
        have hi₁j : i₁ ≠ j := fin_mk_ne hi₁_lt hj_lt_m (by omega)
        have hD1 : i₁.val - j.val ≤ D + 1 := by omega
        change bruhatLeftWeyl s k hk * bruhatElemPerm s hij t * (bruhatLeftWeyl s k hk)⁻¹ =
          bruhatElemPerm s (s_k.injective.ne hij)
            ((titsSign F m s_k i : F) * t * (((titsSign F m s_k j)⁻¹ : Fˣ) : F))
        by_cases hki : k = i.val
        · rw [titsSign_swap_scale_neg k hk hij (Or.inl hki.symm) t]
          have hik₀ : i = k₀ := Fin.ext hki.symm
          have hjk_ne : j ≠ k₀ := fin_mk_ne hj_lt_m _ (by omega)
          have hjk'_ne : j ≠ k' := fin_mk_ne hj_lt_m hk (by omega)
          have hsw_i : s_k i = k' := by rw [hik₀, Equiv.swap_apply_left]
          have hsw_j : s_k j = j := Equiv.swap_apply_of_ne_of_ne hjk_ne hjk'_ne
          have hk'j : k' ≠ j := fin_mk_ne hk hj_lt_m (by omega)
          rw [bruhatElemPerm_congr s hsw_i hsw_j _ hk'j rfl,
            bruhatElemPerm_step_gt s hk'j (show j.val + 1 < k + 1 by omega) (-t), neg_neg]
          have hk'_pred : (⟨k'.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k'.val 1) hk⟩ : Fin m) = i :=
            Fin.ext (show (k + 1) - 1 = i.val by omega)
          rw [bruhatElemPerm_congr s hk'_pred rfl _ hij rfl,
            bruhatLeftWeyl_congr s (show (k + 1) - 1 = k by omega) _ hk]
        · by_cases hki1 : k = i.val - 1
          · rw [titsSign_swap_scale_pos k hk (by omega) (by omega) t]
            have hik_ne : i ≠ k₀ := fin_mk_ne hi_lt _ (by omega)
            have hjk_ne : j ≠ k₀ := fin_mk_ne hj_lt_m _ (by omega)
            have hik' : i = k' := Fin.ext (show i.val = k + 1 by omega)
            have hsw_i : s_k i = i₁ := by
              rw [hik', Equiv.swap_apply_right]
              exact Fin.ext hki1
            have hsw_j : s_k j = j :=
              Equiv.swap_apply_of_ne_of_ne hjk_ne (fin_mk_ne hj_lt_m hk (by omega))
            rw [bruhatElemPerm_congr s hsw_i hsw_j _ hi₁j rfl,
              bruhatElemPerm_step_gt s hij hgt t,
              bruhatLeftWeyl_congr s hki1.symm _ hk]
            rcases eq_or_lt_of_le (show j.val + 1 ≤ i₁.val by omega) with hadj1 | hgt1
            · have hi2 : i.val = j.val + 2 := by omega
              have hj_lt : j < i₁ := Fin.lt_def.mpr (show j.val < i₁.val by omega)
              have hj_i : j < i := Fin.lt_def.mpr (by omega)
              have hc_z : bruhatLeftWeyl s k hk * bruhatElemPerm s hj_i.ne t *
                  (bruhatLeftWeyl s k hk)⁻¹ = bruhatElemPerm s hj_lt.ne t := by
                rw [bruhatLeftWeyl_conj_elemPerm_upper s k hk hj_i t,
                  titsSign_swap_scale_pos k hk (by omega) (by omega) t]
                exact bruhatElemPerm_congr s hsw_j hsw_i _ hj_lt.ne rfl
              have hc_z' : bruhatLeftWeyl s k hk * bruhatElemPerm s hj_i.ne (-t) *
                  (bruhatLeftWeyl s k hk)⁻¹ = bruhatElemPerm s hj_lt.ne (-t) := by
                rw [bruhatLeftWeyl_conj_elemPerm_upper s k hk hj_i (-t),
                  titsSign_swap_scale_pos k hk (by omega) (by omega) (-t)]
                exact bruhatElemPerm_congr s hsw_j hsw_i _ hj_lt.ne rfl
              have hj_hk : j.val + 1 < m := by omega
              have hbr := (bruhatLeftWeyl_braid hs j.val hj_hk
                (by omega : j.val + 2 < m)).symm
              have hk_eq : j.val + 1 = k := by omega
              rw [bruhatLeftWeyl_congr s hk_eq _ hk] at hbr
              have hsq_j : bruhatLeftWeyl s j.val hj_hk *
                  (bruhatLeftWeyl s j.val hj_hk * bruhatElemPerm s hj_i.ne t *
                    (bruhatLeftWeyl s j.val hj_hk)⁻¹) *
                  (bruhatLeftWeyl s j.val hj_hk)⁻¹ = bruhatElemPerm s hj_i.ne (-t) := by
                rw [bruhatElemPerm_of_lt s hj_i t, bruhatElemPerm_of_lt s hj_i (-t),
                  bruhatLeftWeyl_sq_conj_upper hs j.val hj_hk]
                refine congrArg bruhatLeftUpper (Subtype.ext ?_)
                change TauCeti.diagGL (pairUnits (⟨j.val, by omega⟩ : Fin m) ⟨j.val + 1, hj_hk⟩
                    (-1 : Fˣ) (-1 : Fˣ)) * TauCeti.transvectionUnit hj_i.ne t *
                  (TauCeti.diagGL (pairUnits (⟨j.val, by omega⟩ : Fin m) ⟨j.val + 1, hj_hk⟩
                    (-1 : Fˣ) (-1 : Fˣ)))⁻¹ = TauCeti.transvectionUnit hj_i.ne (-t)
                rw [TauCeti.diagGL_mul_transvectionUnit_mul_inv]
                have hp1 : pairUnits (⟨j.val, by omega⟩ : Fin m) ⟨j.val + 1, hj_hk⟩
                    (-1 : Fˣ) (-1 : Fˣ) j = -1 := by
                  rw [pairUnits_eval]
                  simp
                have hp2 : pairUnits (⟨j.val, by omega⟩ : Fin m) ⟨j.val + 1, hj_hk⟩
                    (-1 : Fˣ) (-1 : Fˣ) i = 1 := by
                  rw [pairUnits_eval]
                  simp [hj_i.ne', fin_mk_ne hi_lt hj_hk (by omega)]
                rw [hp1, hp2]
                exact congrArg (TauCeti.transvectionUnit hj_i.ne) (by simp)
              rw [bruhatElemPerm_adj_gt s hi₁j hadj1.symm (-t), neg_neg,
                bruhatElemPerm_congr s rfl
                  (Fin.ext hadj1 : (⟨j.val + 1, _⟩ : Fin m) = i₁) _ hj_lt.ne rfl,
                bruhatLeftWeyl_congr s rfl _ hj_hk, ← hc_z, braid_sq_conj hbr, hsq_j, hc_z',
                bruhatElemPerm_adj_gt s hi₁j hadj1.symm t,
                bruhatElemPerm_congr s rfl
                  (Fin.ext hadj1 : (⟨j.val + 1, _⟩ : Fin m) = i₁) _ hj_lt.ne rfl,
                bruhatLeftWeyl_congr s rfl _ hj_hk]
            · have hi₂_lt : i₁.val - 1 < m := Nat.lt_of_le_of_lt (Nat.sub_le i₁.val 1) hi₁_lt
              let i₂ : Fin m := ⟨i₁.val - 1, hi₂_lt⟩
              have hi₂_val : i₂.val = i₁.val - 1 := by rfl
              have hi₂j : i₂ ≠ j := fin_mk_ne hi₂_lt hj_lt_m (by omega)
              have hD2 : i₂.val - j.val ≤ D := by omega
              have hc_comm : ∀ u : F,
                  bruhatLeftWeyl s k hk * bruhatElemPerm s hi₂j u *
                    (bruhatLeftWeyl s k hk)⁻¹ = bruhatElemPerm s hi₂j u := by
                intro u
                rw [bruhatLeftWeyl_conj_elemPerm_aux hs D k hk hi₂j hD2 u,
                  titsSign_swap_scale_pos k hk (by omega) (by omega) u]
                have hs1 : s_k i₂ = i₂ := Equiv.swap_apply_of_ne_of_ne
                  (fin_mk_ne hi₂_lt _ (by omega)) (fin_mk_ne hi₂_lt hk (by omega))
                exact bruhatElemPerm_congr s hs1 hsw_j _ hi₂j rfl
              have hk2 : (i₁.val - 1) + 1 < m := by omega
              have hbr := (bruhatLeftWeyl_braid hs (i₁.val - 1) hk2
                (by omega : (i₁.val - 1) + 2 < m)).symm
              have hk2_eq : (i₁.val - 1) + 1 = k := by omega
              rw [bruhatLeftWeyl_congr s hk2_eq _ hk] at hbr
              have hsq_2 : bruhatLeftWeyl s (i₁.val - 1) hk2 *
                  (bruhatLeftWeyl s (i₁.val - 1) hk2 * bruhatElemPerm s hi₂j t *
                    (bruhatLeftWeyl s (i₁.val - 1) hk2)⁻¹) *
                  (bruhatLeftWeyl s (i₁.val - 1) hk2)⁻¹ = bruhatElemPerm s hi₂j (-t) := by
                have hstep_a : bruhatLeftWeyl s (i₁.val - 1) hk2 * bruhatElemPerm s hi₂j t *
                    (bruhatLeftWeyl s (i₁.val - 1) hk2)⁻¹ = bruhatElemPerm s hi₁j (-t) := by
                  rw [bruhatElemPerm_step_gt s hi₁j hgt1 (-t), neg_neg]
                rw [hstep_a, bruhatLeftWeyl_conj_elemPerm_aux hs (D + 1) (i₁.val - 1) hk2
                  hi₁j hD1 (-t),
                  titsSign_swap_scale_pos (i₁.val - 1) hk2 (by omega) (by omega) (-t)]
                have hs1 : Equiv.swap (⟨i₁.val - 1, by omega⟩ : Fin m)
                    ⟨(i₁.val - 1) + 1, hk2⟩ i₁ = i₂ := by
                  change Equiv.swap i₂ ⟨(i₁.val - 1) + 1, hk2⟩ i₁ = i₂
                  have hb₁ : (⟨(i₁.val - 1) + 1, hk2⟩ : Fin m) = i₁ :=
                    Fin.ext (show (i₁.val - 1) + 1 = i₁.val by omega)
                  rw [hb₁, Equiv.swap_apply_right]
                have hs2 : Equiv.swap (⟨i₁.val - 1, by omega⟩ : Fin m)
                    ⟨(i₁.val - 1) + 1, hk2⟩ j = j :=
                  Equiv.swap_apply_of_ne_of_ne (fin_mk_ne hj_lt_m _ (by omega))
                    (fin_mk_ne hj_lt_m hk2 (by omega))
                exact bruhatElemPerm_congr s hs1 hs2 _ hi₂j rfl
              rw [bruhatElemPerm_step_gt s hi₁j hgt1 (-t), neg_neg,
                ← hc_comm t, braid_sq_conj hbr, hsq_2, hc_comm (-t),
                bruhatElemPerm_step_gt s hi₁j hgt1 t]
          · by_cases hki2 : k = i.val - 2
            · have hl : k + 2 < m := by omega
              have hbr := bruhatLeftWeyl_braid hs k hk hl
              have hk1_eq : i.val - 1 = k + 1 := by omega
              rw [bruhatElemPerm_step_gt s hij hgt t,
                bruhatLeftWeyl_congr s hk1_eq _ hl, braid_inv_conj hbr]
              by_cases hjk : j.val = k
              · rw [titsSign_swap_scale_neg k hk hij (Or.inr hjk) t]
                have hjk₀ : j = k₀ := Fin.ext hjk
                have hik_ne : i ≠ k₀ := fin_mk_ne hi_lt _ (by omega)
                have hik'_ne : i ≠ k' := fin_mk_ne hi_lt hk (by omega)
                have hsw_i : s_k i = i := Equiv.swap_apply_of_ne_of_ne hik_ne hik'_ne
                have hsw_j : s_k j = k' := by rw [hjk₀, Equiv.swap_apply_left]
                have hk₀k' : k₀ < k' := Fin.lt_def.mpr (Nat.lt_succ_self k)
                have hk₀i : k₀ < i := Fin.lt_def.mpr (show k < i.val by omega)
                have hk'i : k' < i := Fin.lt_def.mpr (show k + 1 < i.val by omega)
                have hinv1 : (bruhatLeftWeyl s k hk)⁻¹ * bruhatElemPerm s hi₁j (-t) *
                    bruhatLeftWeyl s k hk = bruhatElemPerm s hk₀k'.ne t := by
                  have hadj_k : i₁.val = j.val + 1 := by omega
                  have hi₁_k' : (⟨j.val + 1, hadj_k ▸ hi₁_lt⟩ : Fin m) = k' :=
                    Fin.ext (show j.val + 1 = k + 1 by omega)
                  rw [bruhatElemPerm_adj_gt s hi₁j hadj_k (-t), neg_neg,
                    bruhatLeftWeyl_congr s hjk _ hk,
                    bruhatElemPerm_congr s hjk₀ hi₁_k' _ hk₀k'.ne rfl]
                  group
                have hc2 : bruhatLeftWeyl s (k + 1) hl * bruhatElemPerm s hk₀k'.ne t *
                    (bruhatLeftWeyl s (k + 1) hl)⁻¹ = bruhatElemPerm s hk₀i.ne (-t) := by
                  rw [bruhatLeftWeyl_conj_elemPerm_upper s (k + 1) hl hk₀k' t,
                    titsSign_swap_scale_neg (k + 1) hl hk₀k'.ne (Or.inr rfl) t]
                  have hs1 : Equiv.swap (⟨k + 1, by omega⟩ : Fin m) ⟨k + 2, hl⟩ k₀ = k₀ :=
                    Equiv.swap_apply_of_ne_of_ne (fin_mk_ne _ _ (by omega))
                      (fin_mk_ne _ hl (by omega))
                  have hs2 : Equiv.swap (⟨k + 1, by omega⟩ : Fin m) ⟨k + 2, hl⟩ k' = i := by
                    change Equiv.swap k' ⟨k + 2, hl⟩ k' = i
                    rw [Equiv.swap_apply_left]
                    exact Fin.ext (show k + 2 = i.val by omega)
                  exact bruhatElemPerm_congr s hs1 hs2 _ hk₀i.ne rfl
                have hc3 : bruhatLeftWeyl s k hk * bruhatElemPerm s hk₀i.ne (-t) *
                    (bruhatLeftWeyl s k hk)⁻¹ = bruhatElemPerm s hk'i.ne t := by
                  rw [bruhatLeftWeyl_conj_elemPerm_upper s k hk hk₀i (-t),
                    titsSign_swap_scale_neg k hk hk₀i.ne (Or.inl rfl) (-t), neg_neg]
                  have hs1 : s_k k₀ = k' := Equiv.swap_apply_left k₀ k'
                  exact bruhatElemPerm_congr s hs1 hsw_i _ hk'i.ne rfl
                have hc4 : bruhatLeftWeyl s (k + 1) hl * bruhatElemPerm s hk'i.ne t *
                    (bruhatLeftWeyl s (k + 1) hl)⁻¹ = bruhatElemPerm s hik'_ne (-t) := by
                  have hi_k'1 : i.val = k'.val + 1 := show i.val = (k + 1) + 1 by omega
                  have hk'1_i : (⟨k'.val + 1, hi_k'1 ▸ hi_lt⟩ : Fin m) = i :=
                    Fin.ext hi_k'1.symm
                  rw [bruhatElemPerm_adj_gt s hik'_ne hi_k'1 (-t), neg_neg,
                    bruhatLeftWeyl_congr s (rfl : k'.val = k + 1) _ hl,
                    bruhatElemPerm_congr s rfl hk'1_i _ hk'i.ne rfl]
                rw [bruhatElemPerm_congr s hsw_i hsw_j _ hik'_ne rfl, hinv1, hc2, hc3, hc4]
              · rw [titsSign_swap_scale_pos k hk (by omega) hjk t]
                have hik_ne : i ≠ k₀ := fin_mk_ne hi_lt _ (by omega)
                have hik'_ne : i ≠ k' := fin_mk_ne hi_lt hk (by omega)
                have hjk_ne : j ≠ k₀ := fin_mk_ne hj_lt_m _ hjk
                have hjk'_ne : j ≠ k' := fin_mk_ne hj_lt_m hk (by omega)
                have hsw_i : s_k i = i := Equiv.swap_apply_of_ne_of_ne hik_ne hik'_ne
                have hsw_j : s_k j = j := Equiv.swap_apply_of_ne_of_ne hjk_ne hjk'_ne
                have hk₀j : k₀ ≠ j := hjk_ne.symm
                have hD2 : k₀.val - j.val ≤ D := show k - j.val ≤ D by omega
                have hc_step : bruhatLeftWeyl s k hk * bruhatElemPerm s hk₀j t *
                    (bruhatLeftWeyl s k hk)⁻¹ = bruhatElemPerm s hi₁j (-t) := by
                  rw [bruhatLeftWeyl_conj_elemPerm_aux hs D k hk hk₀j hD2 t,
                    titsSign_swap_scale_neg k hk hk₀j (Or.inl rfl) t]
                  have hs1 : s_k k₀ = i₁ := by
                    rw [Equiv.swap_apply_left]
                    exact Fin.ext (show k + 1 = i₁.val by omega)
                  exact bruhatElemPerm_congr s hs1 hsw_j _ hi₁j rfl
                have hinv1 : (bruhatLeftWeyl s k hk)⁻¹ * bruhatElemPerm s hi₁j (-t) *
                    bruhatLeftWeyl s k hk = bruhatElemPerm s hk₀j t := by
                  rw [← hc_step]
                  group
                have hc2 : bruhatLeftWeyl s (k + 1) hl * bruhatElemPerm s hk₀j t *
                    (bruhatLeftWeyl s (k + 1) hl)⁻¹ = bruhatElemPerm s hk₀j t := by
                  rw [bruhatLeftWeyl_conj_elemPerm_aux hs D (k + 1) hl hk₀j hD2 t,
                    titsSign_swap_scale_pos (k + 1) hl (show k ≠ k + 1 by omega)
                      (show j.val ≠ k + 1 by omega) t]
                  have hs1 : Equiv.swap (⟨k + 1, by omega⟩ : Fin m) ⟨k + 2, hl⟩ k₀ = k₀ :=
                    Equiv.swap_apply_of_ne_of_ne (fin_mk_ne _ _ (by omega))
                      (fin_mk_ne _ hl (by omega))
                  have hs2 : Equiv.swap (⟨k + 1, by omega⟩ : Fin m) ⟨k + 2, hl⟩ j = j :=
                    Equiv.swap_apply_of_ne_of_ne hjk'_ne (fin_mk_ne hj_lt_m hl (by omega))
                  exact bruhatElemPerm_congr s hs1 hs2 _ hk₀j rfl
                rw [bruhatElemPerm_congr s hsw_i hsw_j _ hij rfl,
                  hinv1, hc2, hc_step, bruhatElemPerm_step_gt s hij hgt t,
                  bruhatLeftWeyl_congr s hk1_eq _ hl]
            · have hdist : k + 1 < i.val - 1 ∨ (i.val - 1) + 1 < k := by omega
              have hcomm := bruhatLeftWeyl_comm_distant hs hk (by omega) hdist
              have hik_ne : i ≠ k₀ := fin_mk_ne hi_lt _ (by omega)
              have hik'_ne : i ≠ k' := fin_mk_ne hi_lt hk (by omega)
              have hi₁k_ne : i₁ ≠ k₀ := fin_mk_ne hi₁_lt _ (by omega)
              have hi₁k'_ne : i₁ ≠ k' := fin_mk_ne hi₁_lt hk (by omega)
              have hsw_i : s_k i = i := Equiv.swap_apply_of_ne_of_ne hik_ne hik'_ne
              have hsw_i₁ : s_k i₁ = i₁ := Equiv.swap_apply_of_ne_of_ne hi₁k_ne hi₁k'_ne
              have hsj_lt : (s_k j).val + 1 < i.val := by
                by_cases hjk : j = k₀
                · have hjk_val : j.val = k := congrArg Fin.val hjk
                  rw [hjk, Equiv.swap_apply_left]
                  change (k + 1) + 1 < i.val
                  omega
                · by_cases hjk' : j = k'
                  · have hjk'_val : j.val = k + 1 := congrArg Fin.val hjk'
                    rw [hjk', Equiv.swap_apply_right]
                    change k + 1 < i.val
                    omega
                  · rw [Equiv.swap_apply_of_ne_of_ne hjk hjk']
                    exact hgt
              have hc_ih := bruhatLeftWeyl_conj_elemPerm_aux hs (D + 1) k hk hi₁j hD1 (-t)
              dsimp only at hc_ih
              have hsj_lt_m := (s_k j).isLt
              have hi_ne_sj : i ≠ s_k j := fin_mk_ne hi_lt hsj_lt_m (by omega)
              have hi₁_ne_sj : i₁ ≠ s_k j := fin_mk_ne hi₁_lt hsj_lt_m (by omega)
              have hscale_eq :
                  ((titsSign F m s_k i₁ : F) * -t * (((titsSign F m s_k j)⁻¹ : Fˣ) : F)) =
                  -((titsSign F m s_k i : F) * t * (((titsSign F m s_k j)⁻¹ : Fˣ) : F)) := by
                by_cases hjk : j.val = k
                · rw [titsSign_swap_scale_neg k hk hi₁j (Or.inr hjk) (-t),
                    titsSign_swap_scale_neg k hk hij (Or.inr hjk) t]
                · rw [titsSign_swap_scale_pos k hk (by omega) hjk (-t),
                    titsSign_swap_scale_pos k hk (by omega) hjk t]
              rw [hscale_eq] at hc_ih
              rw [bruhatElemPerm_congr s hsw_i rfl (s_k.injective.ne hij) hi_ne_sj rfl,
                bruhatElemPerm_step_gt s hi_ne_sj hsj_lt _,
                bruhatElemPerm_step_gt s hij hgt t]
              calc
                bruhatLeftWeyl s k hk *
                    (bruhatLeftWeyl s (i.val - 1) _ * bruhatElemPerm s hi₁j (-t) *
                      (bruhatLeftWeyl s (i.val - 1) _)⁻¹) *
                    (bruhatLeftWeyl s k hk)⁻¹
                  = (bruhatLeftWeyl s k hk * bruhatLeftWeyl s (i.val - 1) _) *
                      bruhatElemPerm s hi₁j (-t) *
                      (bruhatLeftWeyl s k hk * bruhatLeftWeyl s (i.val - 1) _)⁻¹ := by group
                _ = (bruhatLeftWeyl s (i.val - 1) _ * bruhatLeftWeyl s k hk) *
                      bruhatElemPerm s hi₁j (-t) *
                      (bruhatLeftWeyl s (i.val - 1) _ * bruhatLeftWeyl s k hk)⁻¹ := by
                    rw [hcomm.eq]
                _ = bruhatLeftWeyl s (i.val - 1) _ *
                      (bruhatLeftWeyl s k hk * bruhatElemPerm s hi₁j (-t) *
                        (bruhatLeftWeyl s k hk)⁻¹) *
                      (bruhatLeftWeyl s (i.val - 1) _)⁻¹ := by group
                _ = _ := by
                    rw [hc_ih, bruhatElemPerm_congr s hsw_i₁ rfl _ hi₁_ne_sj rfl]

/-- **Simple-Reflection Conjugation of Elementary Bruhat Permutations**
(`thm:bruhat-steinberg-weyl-conj`): every left Weyl operator `bruhatLeftWeyl s k hk` conjugates
`bruhatElemPerm s hij t` to `X_{s_k i, s_k j}(ε_{s_k}(i) * t * ε_{s_k}(j)⁻¹)`. -/
theorem bruhatLeftWeyl_conj_elemPerm {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    (k : ℕ) (hk : k + 1 < m) {i j : Fin m} (hij : i ≠ j) (t : F) :
    let s_k := Equiv.swap (⟨k, by omega⟩ : Fin m) ⟨k + 1, hk⟩
    bruhatLeftWeyl s k hk * bruhatElemPerm s hij t * (bruhatLeftWeyl s k hk)⁻¹ =
      bruhatElemPerm s (s_k.injective.ne hij)
        ((titsSign F m s_k i : F) * t * (((titsSign F m s_k j)⁻¹ : Fˣ) : F)) :=
  bruhatLeftWeyl_conj_elemPerm_aux hs (i.val - j.val) k hk hij le_rfl t

/-- **Weyl Conjugation Lift for `Perm (Fin m)`** (`thm:bruhat-steinberg-weyl-conj`): for every
permutation `w ∈ Perm (Fin m)`, there exist a unit vector `ε : Fin m → Fˣ` and a permutation
`π_w ∈ Perm (GL (Fin m) F × A)` conjugating every `bruhatElemPerm s hij t` to
`bruhatElemPerm s (w.injective.ne hij) (ε i * t * (ε j)⁻¹)`. -/
theorem exists_weyl_conj_bruhatElemPerm {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) {m : ℕ}
    (w : Equiv.Perm (Fin m)) :
    ∃ (ε : Fin m → Fˣ) (π_w : Equiv.Perm (Matrix.GeneralLinearGroup (Fin m) F × A)),
      ∀ {i j : Fin m} (hij : i ≠ j) (t : F),
        π_w * bruhatElemPerm s hij t * π_w⁻¹ =
          bruhatElemPerm s (w.injective.ne hij) ((ε i : F) * t * (((ε j)⁻¹ : Fˣ) : F)) := by
  obtain _ | n := m
  · exact ⟨1, 1, fun {i _} _ _ ↦ i.elim0⟩
  · have hw : w ∈ Submonoid.closure
        (Set.range fun k : Fin n ↦ Equiv.swap k.castSucc k.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top w
    induction hw using Submonoid.closure_induction with
    | mem _ hx =>
        obtain ⟨k, rfl⟩ := hx
        have hk : k.val + 1 < n + 1 := Nat.succ_lt_succ k.isLt
        exact ⟨titsSign F (n + 1) (Equiv.swap k.castSucc k.succ),
          bruhatLeftWeyl s k.val hk,
          fun hij t ↦ bruhatLeftWeyl_conj_elemPerm hs k.val hk hij t⟩
    | one =>
        refine ⟨1, 1, fun hij t ↦ ?_⟩
        simp
    | mul w₁ w₂ _ _ ih₁ ih₂ =>
        obtain ⟨ε₁, π₁, h₁⟩ := ih₁
        obtain ⟨ε₂, π₂, h₂⟩ := ih₂
        refine ⟨fun a ↦ ε₁ (w₂ a) * ε₂ a, π₁ * π₂, fun {i j} hij t ↦ ?_⟩
        have hmul : (π₁ * π₂) * bruhatElemPerm s hij t * (π₁ * π₂)⁻¹ =
            π₁ * (π₂ * bruhatElemPerm s hij t * π₂⁻¹) * π₁⁻¹ := by group
        rw [hmul, h₂ hij t, h₁ (w₂.injective.ne hij)]
        refine bruhatElemPerm_congr s rfl rfl _ _ ?_
        simp only [Units.val_mul, mul_inv_rev]
        ring

end NontrivialSteinberg

end LeftWeylRelations

end PaperLib.Algebra.KTheory
