module

public import PaperLib.CategoryTheory.Monoidal.Semiadditive
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Unshuffles, Categorical Unshuffle Endomorphisms, and Multi-Index Falling Factorials

This module develops three reusable enumerative and categorical constructions underlying
higher-order Leibniz product rules and multivariate Taylor expansions:

1. **Unshuffles and recursive block-shift decomposition** (`Equiv.Perm`):
   `(k, n - k)`-unshuffles `Equiv.Perm.IsUnshuffle` and `Equiv.Perm.unshuffleFinset`, right-slot
   extension `Equiv.Perm.permAppendLast`, cyclic right-shift `Equiv.Perm.unshuffleCycleRight`,
   the disjoint-union Pascal recurrence `Equiv.Perm.unshuffleFinset_succ_succ`, and the binomial
   cardinality formula `#(unshuffleFinset n k) = n.choose k`.
2. **Categorical unshuffle endomorphisms** (`CategoryTheory`):
   `CategoryTheory.tensorPowWhiskerRight`, `CategoryTheory.unshuffleEndo` on `tensorPowObj A n`
   in any symmetric monoidal semiadditive category, together with boundary values, naturality,
   compatibility of `permBraidingPow` with `permAppendLast` and `unshuffleCycleRight`, and the
   inductive decomposition `CategoryTheory.unshuffleEndo_succ_succ`.
3. **Multi-index falling factorials** (`Finsupp`):
   `Finsupp.multiDescFactorial` on `ι →₀ ℕ`, together with evaluation on `0` and `Finsupp.single`,
   positivity/vanishing characterization via componentwise `≤`, and the diagonal factorial identity.

## Main declarations

- `Equiv.Perm.IsUnshuffle`, `Equiv.Perm.unshuffleFinset`, `Equiv.Perm.permAppendLast`,
  `Equiv.Perm.unshuffleCycleRight`, `Equiv.Perm.unshuffleFinset_succ_succ`,
  `Equiv.Perm.card_unshuffleFinset`.
- `CategoryTheory.tensorPowWhiskerRight`, `CategoryTheory.unshuffleEndo`,
  `CategoryTheory.tensorPowMap_unshuffleEndo`,
  `CategoryTheory.permBraidingPow_permAppendLast`,
  `CategoryTheory.permBraidingPow_unshuffleCycleRight_mul_permAppendLast`,
  `CategoryTheory.unshuffleEndo_succ_succ`.
- `Finsupp.multiDescFactorial`, `Finsupp.multiDescFactorial_pos_iff`,
  `Finsupp.multiDescFactorial_eq_zero_of_not_le`, `Finsupp.multiDescFactorial_self`.
-/

@[expose] public section

open Finset

universe v u

/-! ### 1. `(k, n - k)`-Unshuffles and recursive Pascal decomposition -/

namespace Equiv.Perm

private lemma perm_mul_symm_apply {α : Type*} (σ τ : Equiv.Perm α) (x : α) :
    (σ * τ).symm x = τ.symm (σ.symm x) :=
  rfl

/-- A permutation `σ : Equiv.Perm (Fin n)` is a `(k, n - k)`-unshuffle if `k ≤ n` and `σ.symm` is
strictly monotone on `{0, …, k - 1}` and strictly monotone on `{k, …, n - 1}`. -/
def IsUnshuffle (k : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  k ≤ n ∧
    (∀ i j : Fin n, i < j → j.1 < k → σ.symm i < σ.symm j) ∧
    (∀ i j : Fin n, i < j → k ≤ i.1 → σ.symm i < σ.symm j)

/-- Decidability of `Equiv.Perm.IsUnshuffle`. -/
instance instDecidableIsUnshuffle (k : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Decidable (IsUnshuffle k σ) := by
  unfold IsUnshuffle
  infer_instance

/-- Definitional characterization of `IsUnshuffle`. -/
theorem isUnshuffle_iff (k : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsUnshuffle k σ ↔
      k ≤ n ∧
        (∀ i j : Fin n, i < j → j.1 < k → σ.symm i < σ.symm j) ∧
        (∀ i j : Fin n, i < j → k ≤ i.1 → σ.symm i < σ.symm j) :=
  Iff.rfl

/-- Finite set `Unsh(n, k)` of all `(k, n - k)`-unshuffles in `Equiv.Perm (Fin n)`. -/
def unshuffleFinset (n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (IsUnshuffle k)

@[simp, grind =]
theorem mem_unshuffleFinset {n k : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ unshuffleFinset n k ↔ IsUnshuffle k σ := by
  simp [unshuffleFinset]

/-- When `n < k`, there are no `(k, n - k)`-unshuffles in `Equiv.Perm (Fin n)`. -/
@[simp]
theorem unshuffleFinset_eq_empty_of_lt {n k : ℕ} (h : n < k) :
    unshuffleFinset n k = ∅ := by
  ext σ
  simp only [mem_unshuffleFinset, isUnshuffle_iff, Finset.notMem_empty, iff_false, not_and]
  omega

private lemma strictMono_fin_eq_id {n : ℕ} (f : Fin n → Fin n) (hf : StrictMono f) :
    ∀ i : Fin n, f i = i := by
  have hge : ∀ m : ℕ, (hm : m < n) → m ≤ (f ⟨m, hm⟩).1 := by
    intro m
    induction m with
    | zero => intro _; omega
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 : (f ⟨m, by omega⟩).1 < (f ⟨m + 1, hm⟩).1 := hf (Fin.mk_lt_mk.mpr (by omega))
      omega
  have hle : ∀ d : ℕ, ∀ m : ℕ, (hm : m < n) → n - 1 - m = d → (f ⟨m, hm⟩).1 ≤ m := by
    intro d
    induction d with
    | zero =>
      intro m hm _
      have hlt := (f ⟨m, hm⟩).isLt
      omega
    | succ d ih =>
      intro m hm _
      have hm1 : m + 1 < n := by omega
      have h1 := ih (m + 1) hm1 (by omega)
      have h2 : (f ⟨m, hm⟩).1 < (f ⟨m + 1, hm1⟩).1 := hf (Fin.mk_lt_mk.mpr (by omega))
      omega
  intro i
  have h1 := hge i.1 i.isLt
  have h2 := hle (n - 1 - i.1) i.1 i.isLt rfl
  simp only [Fin.eta] at h1 h2
  ext
  omega

/-- The `(0, n)`-unshuffles consist solely of the identity permutation `1`. -/
@[simp]
theorem unshuffleFinset_zero_right (n : ℕ) : unshuffleFinset n 0 = {1} := by
  ext σ
  rw [mem_unshuffleFinset, Finset.mem_singleton, isUnshuffle_iff]
  constructor
  · rintro ⟨_, _, h2⟩
    have hsm : StrictMono σ.symm := fun i j hij ↦ h2 i j hij (Nat.zero_le _)
    refine Equiv.ext fun i ↦ ?_
    exact (strictMono_fin_eq_id σ.symm hsm (σ i)).symm.trans (σ.symm_apply_apply i)
  · rintro rfl
    exact ⟨Nat.zero_le n, fun _ _ _ hj ↦ absurd hj (Nat.not_lt_zero _), fun _ _ hij _ ↦ hij⟩

/-- The `(n, 0)`-unshuffles consist solely of the identity permutation `1`. -/
@[simp]
theorem unshuffleFinset_self (n : ℕ) : unshuffleFinset n n = {1} := by
  ext σ
  rw [mem_unshuffleFinset, Finset.mem_singleton, isUnshuffle_iff]
  constructor
  · rintro ⟨_, h1, _⟩
    have hsm : StrictMono σ.symm := fun i j hij ↦ h1 i j hij j.isLt
    refine Equiv.ext fun i ↦ ?_
    exact (strictMono_fin_eq_id σ.symm hsm (σ i)).symm.trans (σ.symm_apply_apply i)
  · rintro rfl
    refine ⟨le_rfl, fun _ _ hij _ ↦ hij, fun i j hij hi ↦ ?_⟩
    have := j.isLt
    have : i.1 < j.1 := hij
    omega

/-- Extension `a ⊗ 1_1 : Equiv.Perm (Fin (n + 1))` of `a : Equiv.Perm (Fin n)` acting as `a` on
`Fin.castSucc` and fixing `Fin.last n`. -/
def permAppendLast {n : ℕ} (a : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := i.lastCases (Fin.last n) (fun j ↦ (a j).castSucc)
  invFun i := i.lastCases (Fin.last n) (fun j ↦ (a.symm j).castSucc)
  left_inv i := by
    refine i.lastCases ?_ (fun _ ↦ ?_)
    · simp
    · simp
  right_inv i := by
    refine i.lastCases ?_ (fun _ ↦ ?_)
    · simp
    · simp

@[simp]
theorem permAppendLast_castSucc {n : ℕ} (a : Equiv.Perm (Fin n)) (j : Fin n) :
    permAppendLast a j.castSucc = (a j).castSucc := by
  simp [permAppendLast]

@[simp]
theorem permAppendLast_last {n : ℕ} (a : Equiv.Perm (Fin n)) :
    permAppendLast a (Fin.last n) = Fin.last n := by
  simp [permAppendLast]

@[simp]
theorem permAppendLast_symm {n : ℕ} (a : Equiv.Perm (Fin n)) :
    (permAppendLast a).symm = permAppendLast a.symm :=
  rfl

/-- `permAppendLast` is injective on `Equiv.Perm (Fin n)`. -/
theorem permAppendLast_injective (n : ℕ) :
    Function.Injective (permAppendLast (n := n)) := by
  intro a₁ a₂ h
  ext j
  have hj := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) ↦ σ j.castSucc) h
  simp only [permAppendLast_castSucc] at hj
  exact congrArg Fin.val (Fin.castSucc_injective n hj)

/-- Cyclic right-shift permutation `1_k ⊗ γ_{n - k, 1}` on `Fin (n + 1)` for `k ≤ n`, fixing
`{0, …, k - 1}`, sending `Fin.last n` to `⟨k, _⟩`, and shifting `{k, …, n - 1}` right by `1`. -/
def unshuffleCycleRight (k : ℕ) {n : ℕ} (hk : k ≤ n) : Equiv.Perm (Fin (n + 1)) where
  toFun i :=
    if hlast : i.1 = n then ⟨k, by omega⟩
    else if hlt : i.1 < k then i
    else ⟨i.1 + 1, by have := i.isLt; omega⟩
  invFun j :=
    if hjk : j.1 = k then Fin.last n
    else if hlt : j.1 < k then j
    else ⟨j.1 - 1, by have := j.isLt; omega⟩
  left_inv := fun ⟨iv, hiv⟩ ↦ by
    apply Fin.ext
    dsimp only [Fin.val_last]
    split_ifs <;> dsimp only [Fin.val_last] at * <;> omega
  right_inv := fun ⟨jv, hjv⟩ ↦ by
    apply Fin.ext
    by_cases hjk : jv = k
    · subst hjk
      simp [Fin.val_last]
    · by_cases hlt : jv < k
      · have hjn : jv ≠ n := by omega
        simp [hjk, hlt, hjn]
      · have hj1 : jv - 1 ≠ n := by omega
        have hj2 : ¬ jv - 1 < k := by omega
        simp only [hjk, dite_false, hlt, hj1, hj2]
        omega

@[simp]
theorem unshuffleCycleRight_apply_last (k : ℕ) {n : ℕ} (hk : k ≤ n) :
    unshuffleCycleRight k hk (Fin.last n) = ⟨k, by omega⟩ := by
  ext
  simp [unshuffleCycleRight]

@[simp]
theorem unshuffleCycleRight_symm_apply_pivot (k : ℕ) {n : ℕ} (hk : k ≤ n) :
    (unshuffleCycleRight k hk).symm ⟨k, by omega⟩ = Fin.last n := by
  ext
  simp [unshuffleCycleRight]

private lemma unshuffleCycleRight_symm_lt {k n : ℕ} (hk : k ≤ n) (x : Fin (n + 1))
    (hx : x.1 < k) :
    (unshuffleCycleRight k hk).symm x = (⟨x.1, by omega⟩ : Fin n).castSucc := by
  have hne : x.1 ≠ k := by omega
  apply Fin.ext
  change (if hjk : x.1 = k then Fin.last n
    else if hlt : x.1 < k then x else ⟨x.1 - 1, _⟩).1 = x.1
  simp [hne, hx]

private lemma unshuffleCycleRight_symm_gt {k n : ℕ} (hk : k ≤ n) (x : Fin (n + 1))
    (hx : k < x.1) :
    (unshuffleCycleRight k hk).symm x =
      (⟨x.1 - 1, by have := x.isLt; omega⟩ : Fin n).castSucc := by
  have hne : x.1 ≠ k := by omega
  have hnlt : ¬ x.1 < k := by omega
  apply Fin.ext
  change (if hjk : x.1 = k then Fin.last n
    else if hlt : x.1 < k then x else ⟨x.1 - 1, _⟩).1 = x.1 - 1
  simp [hne, hnlt]

/-- Disjointness of the two Pascal branches inside `Equiv.Perm (Fin (n + 1))`. -/
theorem disjoint_unshuffleFinset_succ_succ {n k : ℕ} (hk : k ≤ n) :
    _root_.Disjoint ((unshuffleFinset n (k + 1)).image permAppendLast)
      ((unshuffleFinset n k).image (fun b ↦ unshuffleCycleRight k hk * permAppendLast b)) := by
  rw [Finset.disjoint_left]
  intro σ h₁ h₂
  rcases Finset.mem_image.mp h₁ with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨b, _, hb_eq⟩
  have hk1 : k + 1 ≤ n := (mem_unshuffleFinset.mp ha).1
  have hval := congrArg (fun τ : Equiv.Perm (Fin (n + 1)) ↦ (τ (Fin.last n)).1) hb_eq
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, permAppendLast_last,
    unshuffleCycleRight_apply_last, Fin.val_last] at hval
  omega

private lemma perm_fix_last_exists {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (hlast : τ (Fin.last n) = Fin.last n) :
    ∃ a : Equiv.Perm (Fin n), τ = permAppendLast a := by
  have hsymm : τ.symm (Fin.last n) = Fin.last n :=
    τ.injective (by rw [τ.apply_symm_apply, hlast])
  have hlt : ∀ j : Fin n, (τ j.castSucc).1 < n := fun j ↦ by
    have hne : τ j.castSucc ≠ Fin.last n := fun he ↦
      Fin.castSucc_ne_last j (τ.injective (he.trans hlast.symm))
    have h1 := (τ j.castSucc).isLt
    have h2 : (τ j.castSucc).1 ≠ n := fun hv ↦ hne (Fin.ext hv)
    omega
  have hslt : ∀ j : Fin n, (τ.symm j.castSucc).1 < n := fun j ↦ by
    have hne : τ.symm j.castSucc ≠ Fin.last n := fun he ↦
      Fin.castSucc_ne_last j (τ.symm.injective (he.trans hsymm.symm))
    have h1 := (τ.symm j.castSucc).isLt
    have h2 : (τ.symm j.castSucc).1 ≠ n := fun hv ↦ hne (Fin.ext hv)
    omega
  refine ⟨
    { toFun := fun j ↦ ⟨(τ j.castSucc).1, hlt j⟩
      invFun := fun j ↦ ⟨(τ.symm j.castSucc).1, hslt j⟩
      left_inv := fun j ↦ by
        ext
        have : (⟨(τ j.castSucc).1, hlt j⟩ : Fin n).castSucc = τ j.castSucc :=
          Fin.ext rfl
        simp [this]
      right_inv := fun j ↦ by
        ext
        have : (⟨(τ.symm j.castSucc).1, hslt j⟩ : Fin n).castSucc = τ.symm j.castSucc :=
          Fin.ext rfl
        simp [this] }, ?_⟩
  ext i
  refine i.lastCases ?_ (fun _ ↦ ?_)
  · simp [hlast]
  · simp

/-- Recursive disjoint-union decomposition of `unshuffleFinset (n + 1) (k + 1)` for `k ≤ n`. -/
theorem unshuffleFinset_succ_succ {n k : ℕ} (hk : k ≤ n) :
    unshuffleFinset (n + 1) (k + 1) =
      (unshuffleFinset n (k + 1)).image permAppendLast ∪
        (unshuffleFinset n k).image (fun b ↦ unshuffleCycleRight k hk * permAppendLast b) := by
  ext σ
  rw [mem_unshuffleFinset, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · intro hσ
    rcases hσ with ⟨_, h1, h2⟩
    have hsymm_m : σ.symm (σ (Fin.last n)) = Fin.last n := σ.symm_apply_apply (Fin.last n)
    by_cases hm : (σ (Fin.last n)).1 < k + 1
    · have hmk : σ (Fin.last n) = ⟨k, by omega⟩ := by
        by_contra hne
        have hval_ne : (σ (Fin.last n)).1 ≠ k := fun hv ↦ hne (Fin.ext hv)
        have hlt : σ (Fin.last n) < ⟨k, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
        have hbad := h1 (σ (Fin.last n)) ⟨k, by omega⟩ hlt (by dsimp; omega)
        rw [hsymm_m] at hbad
        exact absurd hbad (not_lt.mpr (Fin.le_last _))
      right
      let τ := (unshuffleCycleRight k hk).symm * σ
      have hτ_last : τ (Fin.last n) = Fin.last n := by
        change (unshuffleCycleRight k hk).symm (σ (Fin.last n)) = Fin.last n
        rw [hmk, unshuffleCycleRight_symm_apply_pivot]
      rcases perm_fix_last_exists τ hτ_last with ⟨b, hb⟩
      have hσ_eq : unshuffleCycleRight k hk * permAppendLast b = σ := by
        refine Equiv.ext fun x ↦ ?_
        simp [← hb, τ]
      refine ⟨b, mem_unshuffleFinset.mpr ⟨hk, ?_, ?_⟩, hσ_eq⟩
      · intro i j hij hj
        have hi : i.1 < k := lt_trans hij hj
        let xi : Fin (n + 1) := ⟨i.1, by omega⟩
        let xj : Fin (n + 1) := ⟨j.1, by omega⟩
        have hlt' : xi < xj := hij
        have hstep := h1 xi xj hlt' (by dsimp [xj]; omega)
        rw [← hσ_eq, perm_mul_symm_apply, perm_mul_symm_apply,
          unshuffleCycleRight_symm_lt hk xi hi, unshuffleCycleRight_symm_lt hk xj hj,
          permAppendLast_symm, permAppendLast_castSucc, permAppendLast_castSucc] at hstep
        exact Fin.castSucc_lt_castSucc_iff.mp hstep
      · intro i j hij hi
        let xi : Fin (n + 1) := ⟨i.1 + 1, by have := i.isLt; omega⟩
        let xj : Fin (n + 1) := ⟨j.1 + 1, by have := j.isLt; omega⟩
        have hlt' : xi < xj := by
          simp [xi, xj, Fin.lt_def, show i.1 < j.1 from hij]
        have hstep := h2 xi xj hlt' (by dsimp [xi]; omega)
        have hi' : k < xi.1 := by dsimp [xi]; omega
        have hj' : k < xj.1 := by have : i.1 < j.1 := hij; dsimp [xj]; omega
        rw [← hσ_eq, perm_mul_symm_apply, perm_mul_symm_apply,
          unshuffleCycleRight_symm_gt hk xi hi', unshuffleCycleRight_symm_gt hk xj hj',
          permAppendLast_symm, permAppendLast_castSucc, permAppendLast_castSucc] at hstep
        have heqi : (⟨xi.1 - 1, by have := xi.isLt; omega⟩ : Fin n) = i := by
          ext; dsimp [xi]
        have heqj : (⟨xj.1 - 1, by have := xj.isLt; omega⟩ : Fin n) = j := by
          ext; dsimp [xj]
        rw [heqi, heqj] at hstep
        exact Fin.castSucc_lt_castSucc_iff.mp hstep
    · have hm_lt : (σ (Fin.last n)).1 < n + 1 := (σ (Fin.last n)).isLt
      have hk_lt_n : k + 1 ≤ n := by omega
      have hmn : σ (Fin.last n) = Fin.last n := by
        by_contra hne
        have hval_ne : (σ (Fin.last n)).1 ≠ n := fun hv ↦ hne (Fin.ext hv)
        have hlt : σ (Fin.last n) < Fin.last n :=
          Fin.lt_def.mpr (by dsimp [Fin.val_last]; omega)
        have hbad := h2 (σ (Fin.last n)) (Fin.last n) hlt (by omega)
        rw [hsymm_m] at hbad
        exact absurd hbad (not_lt.mpr (Fin.le_last _))
      left
      rcases perm_fix_last_exists σ hmn with ⟨a, rfl⟩
      refine ⟨a, mem_unshuffleFinset.mpr ⟨hk_lt_n, ?_, ?_⟩, rfl⟩
      · intro i j hij hj
        have hstep := h1 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij) hj
        simp only [permAppendLast_symm, permAppendLast_castSucc,
          Fin.castSucc_lt_castSucc_iff] at hstep
        exact hstep
      · intro i j hij hi
        have hstep := h2 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij) hi
        simp only [permAppendLast_symm, permAppendLast_castSucc,
          Fin.castSucc_lt_castSucc_iff] at hstep
        exact hstep
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · rcases mem_unshuffleFinset.mp ha with ⟨hak, ha1, ha2⟩
      refine ⟨by omega, ?_, ?_⟩
      · intro i j hij hj
        have hj' : j.1 < n := by omega
        have hi' : i.1 < n := lt_trans hij hj'
        have hstep := ha1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hij hj
        have hi_eq : (⟨i.1, hi'⟩ : Fin n).castSucc = i := Fin.ext rfl
        have hj_eq : (⟨j.1, hj'⟩ : Fin n).castSucc = j := Fin.ext rfl
        rw [← hi_eq, ← hj_eq]
        simp only [permAppendLast_symm, permAppendLast_castSucc, Fin.castSucc_lt_castSucc_iff]
        exact hstep
      · intro i j hij hi
        have hi' : i.1 < n := by have := j.isLt; have : i.1 < j.1 := hij; omega
        have hi_eq : (⟨i.1, hi'⟩ : Fin n).castSucc = i := Fin.ext rfl
        by_cases hj' : j.1 = n
        · have hj_eq : j = Fin.last n := Fin.ext hj'
          rw [← hi_eq, hj_eq]
          simp only [permAppendLast_symm, permAppendLast_castSucc, permAppendLast_last]
          exact Fin.castSucc_lt_last _
        · have hj_lt : j.1 < n := by have := j.isLt; omega
          have hj_eq : (⟨j.1, hj_lt⟩ : Fin n).castSucc = j := Fin.ext rfl
          rw [← hi_eq, ← hj_eq]
          simp only [permAppendLast_symm, permAppendLast_castSucc, Fin.castSucc_lt_castSucc_iff]
          exact ha2 ⟨i.1, hi'⟩ ⟨j.1, hj_lt⟩ hij hi
    · rcases mem_unshuffleFinset.mp hb with ⟨_, hb1, hb2⟩
      refine ⟨by omega, ?_, ?_⟩
      · intro i j hij hj
        rw [perm_mul_symm_apply, perm_mul_symm_apply, permAppendLast_symm]
        have hi_lt_k : i.1 < k := by have : i.1 < j.1 := hij; omega
        rw [unshuffleCycleRight_symm_lt hk i hi_lt_k, permAppendLast_castSucc]
        by_cases hjk : j.1 = k
        · have hj_eq : j = ⟨k, by omega⟩ := Fin.ext hjk
          rw [hj_eq, unshuffleCycleRight_symm_apply_pivot, permAppendLast_last]
          exact Fin.castSucc_lt_last _
        · have hj_lt_k : j.1 < k := by omega
          rw [unshuffleCycleRight_symm_lt hk j hj_lt_k, permAppendLast_castSucc]
          exact Fin.castSucc_lt_castSucc_iff.mpr (hb1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij hj_lt_k)
      · intro i j hij hi
        rw [perm_mul_symm_apply, perm_mul_symm_apply, permAppendLast_symm]
        have hi_gt : k < i.1 := by omega
        have hj_gt : k < j.1 := lt_trans hi_gt hij
        rw [unshuffleCycleRight_symm_gt hk i hi_gt, unshuffleCycleRight_symm_gt hk j hj_gt,
          permAppendLast_castSucc, permAppendLast_castSucc]
        refine Fin.castSucc_lt_castSucc_iff.mpr
          (hb2 ⟨i.1 - 1, by have := i.isLt; omega⟩ ⟨j.1 - 1, by have := j.isLt; omega⟩ ?_ ?_)
        · simp only [Fin.lt_def]
          have : i.1 < j.1 := hij
          omega
        · dsimp; omega

/-- The number of `(k, n - k)`-unshuffles in `Equiv.Perm (Fin n)` is `n.choose k`. -/
@[simp]
theorem card_unshuffleFinset : ∀ n k : ℕ, #(unshuffleFinset n k) = n.choose k
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | _ + 1, 0 => by simp
  | n + 1, k + 1 => by
    by_cases hk : k ≤ n
    · rw [unshuffleFinset_succ_succ hk,
        Finset.card_union_of_disjoint (disjoint_unshuffleFinset_succ_succ hk),
        Finset.card_image_of_injective _ (permAppendLast_injective n),
        Finset.card_image_of_injective _ (fun b₁ b₂ h ↦
          permAppendLast_injective n (mul_left_cancel h)),
        card_unshuffleFinset n (k + 1), card_unshuffleFinset n k,
        add_comm, Nat.choose_succ_succ]
    · have hlt : n + 1 < k + 1 := by omega
      rw [unshuffleFinset_eq_empty_of_lt hlt, Finset.card_empty, Nat.choose_eq_zero_of_lt hlt]

end Equiv.Perm

/-! ### 2. Categorical unshuffle endomorphisms and inductive decomposition -/

namespace CategoryTheory

open Category MonoidalCategory

section PermBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Right-whiskering `f ▷ A` of an endomorphism of `tensorPowObj A n`, typed directly on
`tensorPowObj A (n + 1)` (`= tensorPowObj A n ⊗ A`). -/
def tensorPowWhiskerRight {n : ℕ} {A : C}
    (f : tensorPowObj A n ⟶ tensorPowObj A n) :
    tensorPowObj A (n + 1) ⟶ tensorPowObj A (n + 1) :=
  f ▷ A

omit [SymmetricCategory C] in
/-- Definitional unfolding of `tensorPowWhiskerRight`. -/
theorem tensorPowWhiskerRight_def {n : ℕ} {A : C}
    (f : tensorPowObj A n ⟶ tensorPowObj A n) :
    tensorPowWhiskerRight f = (f ▷ A : tensorPowObj A n ⊗ A ⟶ tensorPowObj A n ⊗ A) :=
  rfl

omit [SymmetricCategory C] in
/-- `tensorPowWhiskerRight` preserves identities. -/
@[simp]
theorem tensorPowWhiskerRight_id (n : ℕ) (A : C) :
    tensorPowWhiskerRight (𝟙 (tensorPowObj A n)) = 𝟙 (tensorPowObj A (n + 1)) :=
  id_whiskerRight (tensorPowObj A n) A

omit [SymmetricCategory C] in
/-- `tensorPowWhiskerRight` preserves composition. -/
@[simp]
theorem tensorPowWhiskerRight_comp {n : ℕ} {A : C}
    (f g : tensorPowObj A n ⟶ tensorPowObj A n) :
    tensorPowWhiskerRight (f ≫ g) = tensorPowWhiskerRight f ≫ tensorPowWhiskerRight g :=
  comp_whiskerRight f g A

private def extractPowHom {n : ℕ} (j : Fin (n + 1)) (A : C) :
    tensorPowObj A (n + 1) ⟶ tensorPowObj A (n + 1) :=
  (tensorExtractLast j (fun _ : Fin (n + 1) ↦ A)).hom

private lemma extractPowHom_last (n : ℕ) (A : C) :
    extractPowHom (Fin.last n) A = 𝟙 (tensorPowObj A (n + 1)) :=
  (tensorExtractLast_last (fun _ : Fin (n + 1) ↦ A)).trans (eqToHom_refl _ _)

private lemma permRestrictLast_permAppendLast {n : ℕ} (a : Equiv.Perm (Fin n)) :
    permRestrictLast (Equiv.Perm.permAppendLast a) = a := by
  apply Equiv.symm_bijective.injective
  ext j
  have h := succAbove_permRestrictLast_symm (Equiv.Perm.permAppendLast a) j
  simp only [Equiv.Perm.permAppendLast_symm, Equiv.Perm.permAppendLast_last,
    Equiv.Perm.permAppendLast_castSucc, Fin.succAbove_last] at h
  exact congrArg Fin.val (Fin.castSucc_injective n h)

private lemma permBraidingPow_succ_eq {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (A : C) :
    permBraidingPow σ A =
      extractPowHom (σ.symm (Fin.last n)) A ≫
        tensorPowWhiskerRight (permBraidingPow (permRestrictLast σ) A) := by
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (comp_id _))
  change ((tensorExtractLast (σ.symm (Fin.last n)) (fun _ : Fin (n + 1) ↦ A)).hom ≫
      (permBraidingPow (permRestrictLast σ) A ⊗ₘ 𝟙 A) ≫ eqToHom rfl) = _
  rw [tensorHom_id]
  exact congrArg₂ CategoryStruct.comp rfl
    (congrArg₂ CategoryStruct.comp rfl (eqToHom_refl _ _))

/-- Compatibility of `permBraidingPow` with `Equiv.Perm.permAppendLast`:
`permBraidingPow (permAppendLast a) A = tensorPowWhiskerRight (permBraidingPow a A)`. -/
theorem permBraidingPow_permAppendLast {n : ℕ} (a : Equiv.Perm (Fin n)) (A : C) :
    permBraidingPow (Equiv.Perm.permAppendLast a) A =
      tensorPowWhiskerRight (permBraidingPow a A) := by
  rw [permBraidingPow_succ_eq, permRestrictLast_permAppendLast]
  have hlast : (Equiv.Perm.permAppendLast a).symm (Fin.last n) = Fin.last n := by simp
  rw [hlast, extractPowHom_last, id_comp]

private lemma permRestrictLast_cycle_mul_append {n k : ℕ} (hk' : k ≤ n) (hk : k ≤ n + 1)
    (b : Equiv.Perm (Fin (n + 1))) :
    permRestrictLast (Equiv.Perm.unshuffleCycleRight k hk * Equiv.Perm.permAppendLast b) =
      Equiv.Perm.unshuffleCycleRight k hk' * Equiv.Perm.permAppendLast (permRestrictLast b) := by
  let σ := Equiv.Perm.unshuffleCycleRight k hk * Equiv.Perm.permAppendLast b
  let τ := Equiv.Perm.unshuffleCycleRight k hk' * Equiv.Perm.permAppendLast (permRestrictLast b)
  have hlast_σ : σ.symm (Fin.last (n + 1)) = (b.symm (Fin.last n)).castSucc := by
    have hgt : k < (Fin.last (n + 1)).1 := by simp; omega
    change (Equiv.Perm.permAppendLast b).symm
        ((Equiv.Perm.unshuffleCycleRight k hk).symm (Fin.last (n + 1))) = _
    rw [Equiv.Perm.unshuffleCycleRight_symm_gt hk (Fin.last (n + 1)) hgt,
      Equiv.Perm.permAppendLast_symm]
    have hln : (⟨(Fin.last (n + 1)).1 - 1, by simp⟩ : Fin (n + 1)) = Fin.last n := by
      ext; simp
    rw [hln, Equiv.Perm.permAppendLast_castSucc]
  apply Equiv.symm_bijective.injective
  ext r
  have h1 := succAbove_permRestrictLast_symm σ r
  rw [hlast_σ] at h1
  suffices h2 : (b.symm (Fin.last n)).castSucc.succAbove (τ.symm r) = σ.symm r.castSucc by
    exact congrArg Fin.val
      ((b.symm (Fin.last n)).castSucc.succAbove_right_injective (h1.trans h2.symm))
  have hsucc_cast : ∀ (p : Fin (n + 1)) (u : Fin n),
      p.castSucc.succAbove u.castSucc = (p.succAbove u).castSucc := fun p u ↦ by
    ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> rfl
  obtain ⟨rv, hrv⟩ := r
  by_cases hrk : rv = k
  · subst hrk
    change (b.symm (Fin.last n)).castSucc.succAbove
        ((Equiv.Perm.permAppendLast (permRestrictLast b)).symm
          ((Equiv.Perm.unshuffleCycleRight rv hk').symm ⟨rv, hrv⟩)) =
      (Equiv.Perm.permAppendLast b).symm
        ((Equiv.Perm.unshuffleCycleRight rv hk).symm ⟨rv, by omega⟩)
    rw [Equiv.Perm.unshuffleCycleRight_symm_apply_pivot,
      Equiv.Perm.unshuffleCycleRight_symm_apply_pivot,
      Equiv.Perm.permAppendLast_symm, Equiv.Perm.permAppendLast_symm,
      Equiv.Perm.permAppendLast_last, Equiv.Perm.permAppendLast_last]
    ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
    have := (b.symm (Fin.last n)).isLt
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at *; omega
  · by_cases hrlt : rv < k
    · let u : Fin n := ⟨rv, by omega⟩
      have hu_eq : u.castSucc = ⟨rv, hrv⟩ := Fin.ext rfl
      have huc_lt : (⟨rv, hrv⟩ : Fin (n + 1)).castSucc.1 < k := hrlt
      change (b.symm (Fin.last n)).castSucc.succAbove
          ((Equiv.Perm.permAppendLast (permRestrictLast b)).symm
            ((Equiv.Perm.unshuffleCycleRight k hk').symm ⟨rv, hrv⟩)) =
        (Equiv.Perm.permAppendLast b).symm
          ((Equiv.Perm.unshuffleCycleRight k hk).symm (⟨rv, hrv⟩ : Fin (n + 1)).castSucc)
      rw [Equiv.Perm.unshuffleCycleRight_symm_lt hk' ⟨rv, hrv⟩ hrlt,
        Equiv.Perm.unshuffleCycleRight_symm_lt hk (⟨rv, hrv⟩ : Fin (n + 1)).castSucc huc_lt,
        Equiv.Perm.permAppendLast_symm, Equiv.Perm.permAppendLast_symm,
        Equiv.Perm.permAppendLast_castSucc, Equiv.Perm.permAppendLast_castSucc,
        hsucc_cast, succAbove_permRestrictLast_symm b u, hu_eq]
      rfl
    · have hrgt : k < rv := by omega
      let u : Fin n := ⟨rv - 1, by omega⟩
      have hu_eq : u.castSucc = ⟨rv - 1, by omega⟩ := Fin.ext rfl
      have huc_gt : k < (⟨rv, hrv⟩ : Fin (n + 1)).castSucc.1 := hrgt
      change (b.symm (Fin.last n)).castSucc.succAbove
          ((Equiv.Perm.permAppendLast (permRestrictLast b)).symm
            ((Equiv.Perm.unshuffleCycleRight k hk').symm ⟨rv, hrv⟩)) =
        (Equiv.Perm.permAppendLast b).symm
          ((Equiv.Perm.unshuffleCycleRight k hk).symm (⟨rv, hrv⟩ : Fin (n + 1)).castSucc)
      rw [Equiv.Perm.unshuffleCycleRight_symm_gt hk' ⟨rv, hrv⟩ hrgt,
        Equiv.Perm.unshuffleCycleRight_symm_gt hk (⟨rv, hrv⟩ : Fin (n + 1)).castSucc huc_gt,
        Equiv.Perm.permAppendLast_symm, Equiv.Perm.permAppendLast_symm,
        Equiv.Perm.permAppendLast_castSucc, Equiv.Perm.permAppendLast_castSucc,
        hsucc_cast, succAbove_permRestrictLast_symm b u, hu_eq]
      rfl

private def swapLastTwoPow (n : ℕ) (A : C) :
    tensorPowObj A (n + 2) ⟶ tensorPowObj A (n + 2) :=
  (α_ (tensorPowObj A n) A A).hom ≫
    (tensorPowObj A n ◁ (β_ A A).hom) ≫
    (α_ (tensorPowObj A n) A A).inv

private lemma extractPowHom_castSucc {n : ℕ} (j : Fin (n + 1)) (A : C) :
    extractPowHom j.castSucc A =
      tensorPowWhiskerRight (extractPowHom j A) ≫ swapLastTwoPow n A := by
  have hunf : tensorExtractLast j.castSucc (fun _ : Fin (n + 2) ↦ A) =
      (j.castSucc).lastCases _ _ := rfl
  change (tensorExtractLast j.castSucc (fun _ : Fin (n + 2) ↦ A)).hom = _
  rw [hunf, Fin.lastCases_castSucc]
  change ((tensorExtractLast j (fun _ : Fin (n + 1) ↦ A)).hom ⊗ₘ 𝟙 A) ≫
      (α_ (tensorPowObj A n) A A).hom ≫
      (tensorPowObj A n ◁ (β_ A A).hom) ≫
      (α_ (tensorPowObj A n) A A).inv ≫
      (eqToHom rfl ⊗ₘ 𝟙 A) =
    ((tensorExtractLast j (fun _ : Fin (n + 1) ↦ A)).hom ▷ A) ≫
      (α_ (tensorPowObj A n) A A).hom ≫
      (tensorPowObj A n ◁ (β_ A A).hom) ≫
      (α_ (tensorPowObj A n) A A).inv
  rw [tensorHom_id, eqToHom_refl, id_tensorHom_id, comp_id]

private lemma swapLastTwoPow_comm_whisker {n : ℕ} {A : C}
    (f : tensorPowObj A n ⟶ tensorPowObj A n) :
    swapLastTwoPow n A ≫ tensorPowWhiskerRight (tensorPowWhiskerRight f) =
      tensorPowWhiskerRight (tensorPowWhiskerRight f) ≫ swapLastTwoPow n A := by
  change ((α_ (tensorPowObj A n) A A).hom ≫
      (tensorPowObj A n ◁ (β_ A A).hom) ≫
      (α_ (tensorPowObj A n) A A).inv) ≫ ((f ▷ A) ▷ A) =
    ((f ▷ A) ▷ A) ≫ ((α_ (tensorPowObj A n) A A).hom ≫
      (tensorPowObj A n ◁ (β_ A A).hom) ≫ (α_ (tensorPowObj A n) A A).inv)
  simp only [assoc]
  have hnat_inv :
      (α_ (tensorPowObj A n) A A).inv ≫ ((f ▷ A) ▷ A) =
        (f ▷ (A ⊗ A)) ≫ (α_ (tensorPowObj A n) A A).inv := by
    simp
  have hnat_hom :
      ((f ▷ A) ▷ A) ≫ (α_ (tensorPowObj A n) A A).hom =
        (α_ (tensorPowObj A n) A A).hom ≫ (f ▷ (A ⊗ A)) := by
    simp
  rw [hnat_inv, whisker_exchange_assoc f (β_ A A).hom, ← reassoc_of% hnat_hom]

/-- Factorization of `permBraidingPow` on `unshuffleCycleRight k hk * permAppendLast b`. -/
theorem permBraidingPow_unshuffleCycleRight_mul_permAppendLast :
    ∀ {n k : ℕ} (hk : k ≤ n) (b : Equiv.Perm (Fin n)) (A : C),
      permBraidingPow (Equiv.Perm.unshuffleCycleRight k hk * Equiv.Perm.permAppendLast b) A =
        tensorPowWhiskerRight (permBraidingPow b A) ≫
          permBraidingPow (Equiv.Perm.unshuffleCycleRight k hk) A
  | 0, k, hk, b, A => by
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    have hsub : Subsingleton (Equiv.Perm (Fin 1)) := inferInstance
    rw [Subsingleton.elim (Equiv.Perm.unshuffleCycleRight 0 hk * Equiv.Perm.permAppendLast b) 1,
      Subsingleton.elim (Equiv.Perm.unshuffleCycleRight 0 hk) 1,
      Subsingleton.elim b 1, permBraidingPow_one, permBraidingPow_one,
      tensorPowWhiskerRight_id, id_comp]
  | n + 1, k, hk, b, A => by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have hcyc : Equiv.Perm.unshuffleCycleRight (n + 1) hk = 1 := by
        ext i
        change (if hlast : i.1 = n + 1 then (⟨n + 1, _⟩ : Fin (n + 2))
          else if hlt : i.1 < n + 1 then i else ⟨i.1 + 1, _⟩).1 = i.1
        by_cases hlast : i.1 = n + 1
        · simp [hlast]
        · have hlt : i.1 < n + 1 := by have := i.isLt; omega
          simp [hlast, hlt]
      rw [hcyc, one_mul, permBraidingPow_one, comp_id, permBraidingPow_permAppendLast]
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp hlt
      let σ := Equiv.Perm.unshuffleCycleRight k hk * Equiv.Perm.permAppendLast b
      let γ := Equiv.Perm.unshuffleCycleRight k hk
      have hlast_σ : σ.symm (Fin.last (n + 1)) = (b.symm (Fin.last n)).castSucc := by
        have hgt : k < (Fin.last (n + 1)).1 := by simp; omega
        change (Equiv.Perm.permAppendLast b).symm
            ((Equiv.Perm.unshuffleCycleRight k hk).symm (Fin.last (n + 1))) = _
        rw [Equiv.Perm.unshuffleCycleRight_symm_gt hk (Fin.last (n + 1)) hgt,
          Equiv.Perm.permAppendLast_symm]
        have hln : (⟨(Fin.last (n + 1)).1 - 1, by simp⟩ : Fin (n + 1)) = Fin.last n := by
          ext; simp
        rw [hln, Equiv.Perm.permAppendLast_castSucc]
      have hlast_γ : γ.symm (Fin.last (n + 1)) = (Fin.last n).castSucc := by
        have hgt : k < (Fin.last (n + 1)).1 := by simp; omega
        rw [Equiv.Perm.unshuffleCycleRight_symm_gt hk (Fin.last (n + 1)) hgt]
        ext; simp
      have hrest_γ : permRestrictLast γ = Equiv.Perm.unshuffleCycleRight k hk' := by
        have h1 : γ = Equiv.Perm.unshuffleCycleRight k hk *
            Equiv.Perm.permAppendLast (1 : Equiv.Perm (Fin (n + 1))) := by
          have hp1 : Equiv.Perm.permAppendLast (1 : Equiv.Perm (Fin (n + 1))) = 1 := by
            ext x; refine x.lastCases (by simp) (fun _ ↦ by simp)
          rw [hp1, mul_one]
        rw [h1, permRestrictLast_cycle_mul_append hk' hk 1, permRestrictLast_one]
        have hp0 : Equiv.Perm.permAppendLast (1 : Equiv.Perm (Fin n)) = 1 := by
          ext x; refine x.lastCases (by simp) (fun _ ↦ by simp)
        rw [hp0, mul_one]
      have hih :
          permBraidingPow (permRestrictLast σ) A =
            tensorPowWhiskerRight (permBraidingPow (permRestrictLast b) A) ≫
              permBraidingPow (Equiv.Perm.unshuffleCycleRight k hk') A := by
        rw [permRestrictLast_cycle_mul_append hk' hk b]
        exact permBraidingPow_unshuffleCycleRight_mul_permAppendLast hk' (permRestrictLast b) A
      have hstep_σ :
          permBraidingPow σ A =
            tensorPowWhiskerRight (extractPowHom (b.symm (Fin.last n)) A) ≫
              swapLastTwoPow n A ≫
              tensorPowWhiskerRight
                (tensorPowWhiskerRight (permBraidingPow (permRestrictLast b) A)) ≫
              tensorPowWhiskerRight
                (permBraidingPow (Equiv.Perm.unshuffleCycleRight k hk') A) := by
        rw [permBraidingPow_succ_eq σ A, hlast_σ, extractPowHom_castSucc, hih,
          tensorPowWhiskerRight_comp, assoc]
      have hstep_γ :
          permBraidingPow γ A =
            swapLastTwoPow n A ≫
              tensorPowWhiskerRight
                (permBraidingPow (Equiv.Perm.unshuffleCycleRight k hk') A) := by
        rw [permBraidingPow_succ_eq γ A, hlast_γ, extractPowHom_castSucc, hrest_γ,
          extractPowHom_last, tensorPowWhiskerRight_id, id_comp]
      rw [hstep_σ,
        reassoc_of% (swapLastTwoPow_comm_whisker (permBraidingPow (permRestrictLast b) A)),
        ← hstep_γ, ← reassoc_of% tensorPowWhiskerRight_comp, ← permBraidingPow_succ_eq b A]

end PermBraiding

section UnshuffleEndo

variable {C : Type u} [Category.{v} C] [SemiadditiveCategory C] [MonoidalCategory C]
  [SymmetricCategory C]

/-- Categorical unshuffle endomorphism `unsh(n, k)_A = ∑_{σ ∈ Unsh(n, k)} permBraidingPow σ A` on
`tensorPowObj A n`. -/
noncomputable def unshuffleEndo (n k : ℕ) (A : C) : tensorPowObj A n ⟶ tensorPowObj A n :=
  ∑ σ ∈ Equiv.Perm.unshuffleFinset n k, permBraidingPow σ A

/-- Definitional unfolding of `unshuffleEndo`. -/
theorem unshuffleEndo_def (n k : ℕ) (A : C) :
    unshuffleEndo n k A = ∑ σ ∈ Equiv.Perm.unshuffleFinset n k, permBraidingPow σ A :=
  rfl

/-- For `n < k`, `unshuffleEndo n k A = 0`. -/
@[simp]
theorem unshuffleEndo_eq_zero_of_lt {n k : ℕ} (h : n < k) (A : C) :
    unshuffleEndo n k A = 0 := by
  simp [unshuffleEndo, Equiv.Perm.unshuffleFinset_eq_empty_of_lt h]

/-- At `k = 0`, `unshuffleEndo n 0 A = 𝟙 (tensorPowObj A n)`. -/
@[simp]
theorem unshuffleEndo_zero_right (n : ℕ) (A : C) :
    unshuffleEndo n 0 A = 𝟙 (tensorPowObj A n) := by
  simp [unshuffleEndo]

/-- At `k = n`, `unshuffleEndo n n A = 𝟙 (tensorPowObj A n)`. -/
@[simp]
theorem unshuffleEndo_self (n : ℕ) (A : C) :
    unshuffleEndo n n A = 𝟙 (tensorPowObj A n) := by
  simp [unshuffleEndo]

/-- Naturality of `unshuffleEndo n k` with respect to any morphism `f : A ⟶ B`. -/
@[reassoc, simp]
theorem tensorPowMap_unshuffleEndo (n k : ℕ) {A B : C} (f : A ⟶ B) :
    tensorPowMap f n ≫ unshuffleEndo n k B = unshuffleEndo n k A ≫ tensorPowMap f n := by
  simp only [unshuffleEndo, SemiadditiveCategory.comp_sum, SemiadditiveCategory.sum_comp,
    tensorPowMap_permBraidingPow]

variable [MonoidalSemiadditive C]

omit [SymmetricCategory C] in
/-- `tensorPowWhiskerRight` commutes with finite sums. -/
theorem tensorPowWhiskerRight_sum {n : ℕ} {A : C} {ι : Type*} (s : Finset ι)
    (f : ι → (tensorPowObj A n ⟶ tensorPowObj A n)) :
    tensorPowWhiskerRight (∑ i ∈ s, f i) = ∑ i ∈ s, tensorPowWhiskerRight (f i) :=
  MonoidalSemiadditive.sum_whiskerRight s f A

/-- Inductive Pascal decomposition of `unshuffleEndo (n + 1) (k + 1) A` for `k ≤ n`. -/
theorem unshuffleEndo_succ_succ {n k : ℕ} (hk : k ≤ n) (A : C) :
    unshuffleEndo (n + 1) (k + 1) A =
      tensorPowWhiskerRight (unshuffleEndo n (k + 1) A) +
        tensorPowWhiskerRight (unshuffleEndo n k A) ≫
          permBraidingPow (Equiv.Perm.unshuffleCycleRight k hk) A := by
  rw [unshuffleEndo_def, Equiv.Perm.unshuffleFinset_succ_succ hk,
    Finset.sum_union (Equiv.Perm.disjoint_unshuffleFinset_succ_succ hk),
    Finset.sum_image (fun _ _ _ _ h ↦ Equiv.Perm.permAppendLast_injective n h),
    Finset.sum_image (fun _ _ _ _ h ↦
      Equiv.Perm.permAppendLast_injective n (mul_left_cancel h))]
  simp only [permBraidingPow_permAppendLast,
    permBraidingPow_unshuffleCycleRight_mul_permAppendLast]
  rw [← tensorPowWhiskerRight_sum, ← SemiadditiveCategory.sum_comp,
    ← tensorPowWhiskerRight_sum, ← unshuffleEndo_def, ← unshuffleEndo_def]

end UnshuffleEndo

end CategoryTheory

/-! ### 3. Multi-index falling factorials on `ι →₀ ℕ` -/

namespace Finsupp

/-- Multi-index falling factorial `β^{\underline{α}} = ∏_{i ∈ supp(α)} (β i).descFactorial (α i)`
for finitely supported multi-indices `β, α : ι →₀ ℕ`. -/
def multiDescFactorial {ι : Type*} (β α : ι →₀ ℕ) : ℕ :=
  α.prod fun i k ↦ (β i).descFactorial k

/-- Definitional expansion of `Finsupp.multiDescFactorial`. -/
theorem multiDescFactorial_def {ι : Type*} (β α : ι →₀ ℕ) :
    multiDescFactorial β α = α.prod fun i k ↦ (β i).descFactorial k :=
  rfl

/-- `multiDescFactorial β 0 = 1`. -/
@[simp, grind =]
theorem multiDescFactorial_zero_right {ι : Type*} (β : ι →₀ ℕ) :
    multiDescFactorial β 0 = 1 :=
  rfl

/-- Evaluation of `multiDescFactorial` on a single-coordinate multi-index `Finsupp.single i k`. -/
@[simp, grind =]
theorem multiDescFactorial_single_right {ι : Type*} (β : ι →₀ ℕ) (i : ι) (k : ℕ) :
    multiDescFactorial β (Finsupp.single i k) = (β i).descFactorial k :=
  Finsupp.prod_single_index (Nat.descFactorial_zero _)

/-- `multiDescFactorial β α` is strictly positive if and only if `α ≤ β` componentwise. -/
theorem multiDescFactorial_pos_iff {ι : Type*} {β α : ι →₀ ℕ} :
    0 < multiDescFactorial β α ↔ α ≤ β := by
  rw [multiDescFactorial_def, Finsupp.prod, Nat.pos_iff_ne_zero, Finset.prod_ne_zero_iff,
    Finsupp.le_def]
  constructor
  · intro h i
    by_cases hi : i ∈ α.support
    · exact Nat.descFactorial_pos.mp (Nat.pos_iff_ne_zero.mpr (h i hi))
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact Nat.zero_le _
  · intro h i _
    exact Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr (h i))

/-- Whenever `¬ α ≤ β`, the multi-index falling factorial `multiDescFactorial β α` vanishes. -/
theorem multiDescFactorial_eq_zero_of_not_le {ι : Type*} {β α : ι →₀ ℕ} (h : ¬ α ≤ β) :
    multiDescFactorial β α = 0 := by
  by_contra hne
  exact h (multiDescFactorial_pos_iff.mp (Nat.pos_of_ne_zero hne))

/-- Diagonal identity `α^{\underline{α}} = ∏_{i ∈ supp(α)} (α i)!`. -/
@[simp]
theorem multiDescFactorial_self {ι : Type*} (α : ι →₀ ℕ) :
    multiDescFactorial α α = α.prod fun _ k ↦ k.factorial := by
  rw [multiDescFactorial_def]
  exact Finset.prod_congr rfl fun i _ ↦ Nat.descFactorial_self (α i)

end Finsupp
