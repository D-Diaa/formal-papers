module

public import PaperLib.RingTheory.GradedAlgebra.GolodShafarevich.Inequality

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity
import TauCeti.RingTheory.TwoSidedIdeal.Quotient

/-!
# Nilpotent Non-Unital Algebras and Golod's Counterexample to the Kurosh Problem

This module develops nilpotent subsets and power submodules of non-unital associative algebras and
constructs Golod's counterexample `PaperLib.GolodAlgebra k m` to the Kurosh problem over an
arbitrary field `k` and integer `m ≥ 2` using
`PaperLib.RingTheory.GradedAlgebra.GolodShafarevich.Inequality`.

## Main declarations

- `PaperLib.nonUnitalWordProd`, `PaperLib.nonUnitalWordProd_zero`,
  `PaperLib.nonUnitalWordProd_succ`, `PaperLib.nonUnitalWordProd_map`, `PaperLib.IsNilpotentSet`,
  `PaperLib.isNilpotentSet_def`, `PaperLib.isNilpotentSet_iff`, `PaperLib.isNilpotentSet_empty`,
  `PaperLib.IsNilpotentSet.mono`, `PaperLib.nonUnitalWordProd_eq_zero_adjoin`,
  `PaperLib.IsNilpotentSet.adjoin`, `PaperLib.powSubmodule`, `PaperLib.powSubmodule_def`,
  `PaperLib.powSubmodule_zero`, `PaperLib.nonUnitalWordProd_mem_powSubmodule`,
  `PaperLib.powSubmodule_succ_le`, `PaperLib.powSubmodule_antitone`.
- `PaperLib.GolodAlgebra`, `PaperLib.GolodAlgebra.gen`, `PaperLib.GolodAlgebra.adjoin_range_gen`,
  `PaperLib.GolodAlgebra.not_finiteDimensional`, `PaperLib.GolodAlgebra.rank_eq_aleph0`,
  `PaperLib.GolodAlgebra.isNilpotentSet_range`, `PaperLib.GolodAlgebra.isNilpotentSet_of_ncard_le`,
  `PaperLib.GolodAlgebra.iInf_powSubmodule_succ`, `PaperLib.exists_kuroshCounterexample`.
-/

public section

open scoped BigOperators Cardinal

universe u

namespace PaperLib

/-! ### 1. Nilpotent Subsets and Power Submodules of Non-Unital Algebras -/

section NonUnitalNilpotency

/-- The left-associated `(n + 1)`-fold product `((f 0 * f 1) * ⋯) * f n` in a multiplicative
structure. -/
def nonUnitalWordProd {A : Type*} [Mul A] : (n : ℕ) → (Fin (n + 1) → A) → A
  | 0, f => f 0
  | n + 1, f => nonUnitalWordProd n (fun i ↦ f i.castSucc) * f (Fin.last (n + 1))

@[simp]
theorem nonUnitalWordProd_zero {A : Type*} [Mul A] (f : Fin 1 → A) :
    nonUnitalWordProd 0 f = f 0 := by
  rfl

@[simp]
theorem nonUnitalWordProd_succ {A : Type*} [Mul A] (n : ℕ) (f : Fin (n + 2) → A) :
    nonUnitalWordProd (n + 1) f =
      nonUnitalWordProd n (fun i ↦ f i.castSucc) * f (Fin.last (n + 1)) := by
  rfl

/-- Compatibility of `nonUnitalWordProd` with multiplicative homomorphisms. -/
theorem nonUnitalWordProd_map {A B F : Type*} [Mul A] [Mul B] [FunLike F A B] [MulHomClass F A B]
    (φ : F) (n : ℕ) (f : Fin (n + 1) → A) :
    φ (nonUnitalWordProd n f) = nonUnitalWordProd n (fun i ↦ φ (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nonUnitalWordProd_succ, map_mul, ih, nonUnitalWordProd_succ]

private theorem nonUnitalWordProd_eq_list_prod {R : Type*} [Monoid R] (n : ℕ)
    (f : Fin (n + 1) → R) : nonUnitalWordProd n f = (List.ofFn f).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nonUnitalWordProd_succ, ih (fun i ↦ f i.castSucc)]
    conv_rhs => rw [List.ofFn_succ', List.prod_concat]

private theorem foldl_mul_assoc {A : Type*} [Semigroup A] (a b : A) (l : List A) :
    l.foldl (· * ·) (a * b) = a * l.foldl (· * ·) b := by
  induction l generalizing a b with
  | nil => rfl
  | cons c cs ih => simp only [List.foldl_cons, mul_assoc]; exact ih a (b * c)

private theorem foldl_zero_eq_zero {A : Type*} [NonUnitalSemiring A] (l : List A) :
    l.foldl (· * ·) (0 : A) = 0 := by
  induction l with | nil => rfl | cons _ _ ih => simpa [List.foldl_cons] using ih

private theorem nonUnitalWordProd_eq_foldl {A : Type*} [Mul A] (n : ℕ) (f : Fin (n + 1) → A) :
    nonUnitalWordProd n f = (List.ofFn (fun i : Fin n ↦ f i.succ)).foldl (· * ·) (f 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nonUnitalWordProd_succ, ih (fun i ↦ f i.castSucc)]
    conv_rhs => rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rfl

private theorem foldl_eq_nonUnitalWordProd_of_len {A : Type*} [Mul A] {n : ℕ} (a : A)
    (l : List A) (hl : l.length = n) :
    l.foldl (· * ·) a =
      nonUnitalWordProd n (fun i ↦ (a :: l)[i.1]'(by simpa [hl] using i.2)) := by
  subst hl; rw [nonUnitalWordProd_eq_foldl]; congr 1
  exact List.ext_getElem (by simp) fun k _ _ ↦ by simp

private theorem mem_subsemigroup_closure_iff_foldl {A : Type*} [Semigroup A] {H : Set A} {x : A} :
    x ∈ Subsemigroup.closure H ↔
      ∃ (a : A) (l : List A), a ∈ H ∧ (∀ y ∈ l, y ∈ H) ∧ x = l.foldl (· * ·) a := by
  constructor
  · intro hx; induction hx using Subsemigroup.closure_induction with
    | mem y hy => exact ⟨y, [], hy, fun _ h ↦ absurd h (List.not_mem_nil), rfl⟩
    | mul _ _ _ _ ih₁ ih₂ =>
      obtain ⟨a, l₁, ha, hl₁, rfl⟩ := ih₁; obtain ⟨b, l₂, hb, hl₂, rfl⟩ := ih₂
      refine ⟨a, l₁ ++ b :: l₂, ha, fun y hy ↦ ?_,
        by rw [List.foldl_append, List.foldl_cons, foldl_mul_assoc]⟩
      rcases List.mem_append.mp hy with h | h
      · exact hl₁ y h
      · rcases List.mem_cons.mp h with rfl | h
        · exact hb
        · exact hl₂ y h
  · rintro ⟨a, l, ha, hl, rfl⟩
    have hmem : ∀ a ∈ Subsemigroup.closure H, ∀ l : List A, (∀ y ∈ l, y ∈ H) →
        l.foldl (· * ·) a ∈ Subsemigroup.closure H := fun a ha l hl ↦ by
      induction l generalizing a with
      | nil => exact ha
      | cons b bs ih => exact ih _ (mul_mem ha (Subsemigroup.subset_closure
          (hl b List.mem_cons_self))) fun y hy ↦ hl y (List.mem_cons_of_mem b hy)
    exact hmem a (Subsemigroup.subset_closure ha) l hl

private lemma nonUnitalWordProd_linear_slot {k A : Type*} [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (n : ℕ) (f : Fin (n + 1) → A) (idx : Fin (n + 1)) :
    ∃ L : A →ₗ[k] A, ∀ x : A, nonUnitalWordProd n (Function.update f idx x) = L x := by
  induction n with
  | zero =>
    obtain rfl : idx = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ idx.2))
    exact ⟨LinearMap.id, fun x ↦ by simp⟩
  | succ n ih =>
    by_cases hlast : idx = Fin.last (n + 1)
    · subst hlast
      exact ⟨LinearMap.mulLeft k (nonUnitalWordProd n (fun i ↦ f i.castSucc)),
        fun x ↦ by rw [nonUnitalWordProd_succ]; simp⟩
    · have hlt : idx.1 < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp idx.2)
        (fun h ↦ hlast (Fin.ext h))
      obtain ⟨L₀, hL₀⟩ := ih (fun i ↦ f i.castSucc) ⟨idx.1, hlt⟩
      refine ⟨(LinearMap.mulRight k (f (Fin.last (n + 1)))).comp L₀, fun x ↦ ?_⟩
      have hfun : (fun i : Fin (n + 1) ↦ Function.update f idx x i.castSucc) =
          Function.update (fun i : Fin (n + 1) ↦ f i.castSucc) ⟨idx.1, hlt⟩ x := by
        ext i; by_cases hi : i.1 = idx.1
        · rw [show i.castSucc = idx from Fin.ext hi, show i = ⟨idx.1, hlt⟩ from Fin.ext hi,
            Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h ↦ hi (congrArg Fin.val h)),
            Function.update_of_ne (fun h ↦ hi (congrArg Fin.val h))]
      rw [nonUnitalWordProd_succ, hfun, hL₀, Function.update_of_ne (Ne.symm hlast)]; rfl

/-- A subset `H` of a multiplicative structure with zero is nilpotent if there exists `n : ℕ`
such that every left-associated `(n + 1)`-fold product of elements of `H` vanishes. When
multiplication is associative, this coincides with vanishing of all `(n + 1)`-fold products. -/
def IsNilpotentSet {A : Type*} [Mul A] [Zero A] (H : Set A) : Prop :=
  ∃ n : ℕ, ∀ f : Fin (n + 1) → A, (∀ i, f i ∈ H) → nonUnitalWordProd n f = 0

theorem isNilpotentSet_def {A : Type*} [Mul A] [Zero A] (H : Set A) :
    IsNilpotentSet H =
      (∃ n : ℕ, ∀ f : Fin (n + 1) → A, (∀ i, f i ∈ H) → nonUnitalWordProd n f = 0) := by
  rfl

theorem isNilpotentSet_iff {A : Type*} [Mul A] [Zero A] (H : Set A) :
    IsNilpotentSet H ↔
      ∃ n : ℕ, ∀ f : Fin (n + 1) → A, (∀ i, f i ∈ H) → nonUnitalWordProd n f = 0 := by
  rfl

/-- The empty subset is nilpotent. -/
theorem isNilpotentSet_empty {A : Type*} [Mul A] [Zero A] : IsNilpotentSet (∅ : Set A) :=
  ⟨0, fun _ hf ↦ absurd (hf 0) (Set.notMem_empty _)⟩

/-- Any subset of a nilpotent set is nilpotent. -/
theorem IsNilpotentSet.mono {A : Type*} [Mul A] [Zero A] {H₁ H₂ : Set A}
    (hsub : H₁ ⊆ H₂) (h : IsNilpotentSet H₂) : IsNilpotentSet H₁ := by
  obtain ⟨n, hn⟩ := h; exact ⟨n, fun f hf ↦ hn f fun i ↦ hsub (hf i)⟩

/-- If every `(n + 1)`-fold product of elements of `H` vanishes, then every `(n + 1)`-fold product
of elements of the non-unital `k`-subalgebra generated by `H` also vanishes. -/
theorem nonUnitalWordProd_eq_zero_adjoin {k A : Type*} [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] {H : Set A} {n : ℕ}
    (hH : ∀ f : Fin (n + 1) → A, (∀ i, f i ∈ H) → nonUnitalWordProd n f = 0)
    (f : Fin (n + 1) → A) (hf : ∀ i, f i ∈ NonUnitalAlgebra.adjoin k H) :
    nonUnitalWordProd n f = 0 := by
  have hsemi : ∀ g : Fin (n + 1) → A,
      (∀ i, g i ∈ (Subsemigroup.closure H : Set A)) → nonUnitalWordProd n g = 0 := by
    intro g hg
    have hex : ∀ i : Fin (n + 1), ∃ p : A × List A,
        p.1 ∈ H ∧ (∀ y ∈ p.2, y ∈ H) ∧ g i = p.2.foldl (· * ·) p.1 := fun i ↦ by
      obtain ⟨a, l, ha, hl, heq⟩ := mem_subsemigroup_closure_iff_foldl.mp (hg i)
      exact ⟨(a, l), ha, hl, heq⟩
    choose p hp1 hp2 hp_eq using hex
    have hfull : ∀ (m : ℕ) (hm : m ≤ n), ∃ (a : A) (l : List A), a ∈ H ∧ (∀ y ∈ l, y ∈ H) ∧
        m ≤ l.length ∧
        nonUnitalWordProd m (fun i ↦ g (Fin.castLE (Nat.succ_le_succ hm) i)) =
          l.foldl (· * ·) a := by
      intro m hm; induction m with
      | zero => exact ⟨(p 0).1, (p 0).2, hp1 0, hp2 0, Nat.zero_le _, hp_eq 0⟩
      | succ m ih =>
        obtain ⟨a, l, ha, hl, _, heq⟩ := ih (Nat.le_of_succ_le hm)
        let q := p (Fin.castLE (Nat.succ_le_succ hm) (Fin.last (m + 1)))
        refine ⟨a, l ++ q.1 :: q.2, ha, fun y hy ↦ ?_, by simp; omega, ?_⟩
        · rcases List.mem_append.mp hy with h | h
          · exact hl y h
          · rcases List.mem_cons.mp h with rfl | h <;> [exact hp1 _; exact hp2 _ _ h]
        · rw [nonUnitalWordProd_succ]; change nonUnitalWordProd m (fun i ↦ g (Fin.castLE
            (Nat.succ_le_succ (Nat.le_of_succ_le hm)) i)) * g (Fin.castLE (Nat.succ_le_succ hm)
            (Fin.last (m + 1))) = _
          rw [heq, hp_eq _, List.foldl_append, List.foldl_cons, foldl_mul_assoc]
    obtain ⟨a, l, ha, hl, hlen, hprod⟩ := hfull n le_rfl
    have hgn : nonUnitalWordProd n g = l.foldl (· * ·) a := by simpa [Fin.castLE_refl] using hprod
    rw [hgn, ← List.take_append_drop n l, List.foldl_append]
    have htake_len : (l.take n).length = n := List.length_take_of_le hlen
    have hprefix : (l.take n).foldl (· * ·) a = 0 := by
      rw [foldl_eq_nonUnitalWordProd_of_len a (l.take n) htake_len]; refine hH _ fun i ↦ ?_
      rcases List.mem_cons.mp (List.getElem_mem (l := a :: l.take n) (n := i.1)
          (by simpa [htake_len] using i.2)) with heq | hmem
      · exact heq.symm ▸ ha
      · exact hl _ (List.mem_of_mem_take hmem)
    rw [hprefix, foldl_zero_eq_zero]
  have hspan : ∀ j ≤ n + 1, ∀ g : Fin (n + 1) → A,
      (∀ i : Fin (n + 1), i.1 < j → g i ∈ Submodule.span k (Subsemigroup.closure H : Set A)) →
      (∀ i : Fin (n + 1), j ≤ i.1 → g i ∈ (Subsemigroup.closure H : Set A)) →
      nonUnitalWordProd n g = 0 := by
    intro j hj; induction j with
    | zero => exact fun g _ h2 ↦ hsemi g fun i ↦ h2 i (Nat.zero_le _)
    | succ j ih =>
      intro g h1 h2; obtain ⟨L, hL⟩ := nonUnitalWordProd_linear_slot (k := k) n g ⟨j, hj⟩
      have hL0 : L (g ⟨j, hj⟩) = 0 := by
        refine Submodule.span_induction (p := fun y _ ↦ L y = 0) ?_ (map_zero L)
          (fun _ _ _ _ iha ihb ↦ by rw [map_add, iha, ihb, add_zero])
          (fun c _ _ iha ↦ by rw [map_smul, iha, smul_zero]) (h1 ⟨j, hj⟩ (Nat.lt_succ_self j))
        intro y hy; rw [← hL y]; refine ih (Nat.le_of_succ_le hj) _ (fun i hi ↦ ?_) (fun i _ ↦ ?_)
        · rw [Function.update_of_ne (fun h ↦ by simp [h] at hi)]; exact h1 i (Nat.lt_succ_of_lt hi)
        · by_cases hij : i = ⟨j, hj⟩
          · subst hij; simpa using hy
          · rw [Function.update_of_ne hij]
            exact h2 i (by have : i.1 ≠ j := fun h ↦ hij (Fin.ext h); omega)
      rw [← hL (g ⟨j, hj⟩), Function.update_eq_self] at hL0; exact hL0
  refine hspan (n + 1) le_rfl f (fun i _ ↦ ?_) (fun i hi ↦ absurd hi (not_le_of_gt i.2))
  rw [← NonUnitalAlgebra.adjoin_eq_span]; exact hf i

/-- If a subset `H` of a non-unital associative `k`-algebra `A` is nilpotent, then the non-unital
`k`-subalgebra generated by `H` is nilpotent. -/
theorem IsNilpotentSet.adjoin {k A : Type*} [CommSemiring k] [NonUnitalSemiring A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] {H : Set A} (hH : IsNilpotentSet H) :
    IsNilpotentSet (NonUnitalAlgebra.adjoin k H : Set A) := by
  obtain ⟨n, hn⟩ := hH
  exact ⟨n, fun f hf ↦ nonUnitalWordProd_eq_zero_adjoin hn f hf⟩

/-- The `n`-th power `k`-submodule `A^n` of a non-unital `k`-algebra `A`: for `n = m + 1 ≥ 1`, this
is the `k`-linear span of all left-associated `(m + 1)`-fold products `nonUnitalWordProd m f` of
elements of `A` (with `powSubmodule k A 0 = ⊤`). When `A` is associative, this is the usual `n`-th
power submodule. -/
def powSubmodule (k A : Type*) [CommSemiring k] [NonUnitalNonAssocSemiring A] [Module k A] :
    ℕ → Submodule k A
  | 0 => ⊤
  | n + 1 => Submodule.span k {x : A | ∃ f : Fin (n + 1) → A, x = nonUnitalWordProd n f}

theorem powSubmodule_def (k A : Type*) [CommSemiring k] [NonUnitalNonAssocSemiring A] [Module k A]
    (n : ℕ) :
    powSubmodule k A (n + 1) =
      Submodule.span k {x : A | ∃ f : Fin (n + 1) → A, x = nonUnitalWordProd n f} := by
  rfl

@[simp]
theorem powSubmodule_zero (k A : Type*) [CommSemiring k] [NonUnitalNonAssocSemiring A]
    [Module k A] :
    powSubmodule k A 0 = ⊤ := by
  rfl

/-- Every left-associated `(n + 1)`-fold product belongs to `powSubmodule k A (n + 1)`. -/
theorem nonUnitalWordProd_mem_powSubmodule (k : Type*) {A : Type*} [CommSemiring k]
    [NonUnitalNonAssocSemiring A] [Module k A] (n : ℕ) (f : Fin (n + 1) → A) :
    nonUnitalWordProd n f ∈ powSubmodule k A (n + 1) := by
  rw [powSubmodule_def]
  exact Submodule.subset_span ⟨f, rfl⟩

private lemma nonUnitalWordProd_mul_last {A : Type*} [Semigroup A] (n : ℕ)
    (g : Fin (n + 1) → A) (y : A) :
    nonUnitalWordProd n g * y =
      nonUnitalWordProd n (Function.update g (Fin.last n) (g (Fin.last n) * y)) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [nonUnitalWordProd_succ, nonUnitalWordProd_succ, Function.update_self, mul_assoc]
    simp

/-- `powSubmodule k A (n + 1) ≤ powSubmodule k A n` in an associative non-unital algebra. -/
theorem powSubmodule_succ_le (k A : Type*) [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] (n : ℕ) :
    powSubmodule k A (n + 1) ≤ powSubmodule k A n := by
  cases n with
  | zero => exact le_top
  | succ n =>
    rw [powSubmodule_def, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    rw [nonUnitalWordProd_succ, nonUnitalWordProd_mul_last]
    exact nonUnitalWordProd_mem_powSubmodule k n _

/-- The power submodules `powSubmodule k A n` form a decreasing chain in `n`. -/
theorem powSubmodule_antitone (k A : Type*) [CommSemiring k] [NonUnitalSemiring A]
    [Module k A] :
    Antitone (powSubmodule k A) :=
  antitone_nat_of_succ_le (powSubmodule_succ_le k A)

end NonUnitalNilpotency

/-! ### 2. Golod's Counterexample to the Kurosh Problem -/

section GolodCounterexample

private def golodParam (m : ℕ) : ℚ :=
  2 / (2 * (m : ℚ) - 1)

private lemma golodParam_bounds {m : ℕ} (hm : 2 ≤ m) : 0 < golodParam m ∧ golodParam m < 1 := by
  have hm_q : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  rw [golodParam]
  exact ⟨div_pos (by norm_num) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma mul_golodParam_sub_one {m : ℕ} (hm : 2 ≤ m) :
    (m : ℚ) * golodParam m - 1 = 1 / (2 * (m : ℚ) - 1) := by
  have hm_q : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hden : 2 * (m : ℚ) - 1 ≠ 0 := by linarith
  calc (m : ℚ) * golodParam m - 1
      = (2 * (m : ℚ)) / (2 * (m : ℚ) - 1) - (2 * (m : ℚ) - 1) / (2 * (m : ℚ) - 1) := by
          rw [golodParam, div_self hden]; ring
    _ = 1 / (2 * (m : ℚ) - 1) := by rw [← sub_div]; ring

private lemma pred_mul_golodParam_bounds {m : ℕ} (hm : 2 ≤ m) :
    0 < ((m - 1 : ℕ) : ℚ) * golodParam m ∧ ((m - 1 : ℕ) : ℚ) * golodParam m < 1 := by
  have hm_q : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hm1 : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hden : 0 < 2 * (m : ℚ) - 1 := by linarith
  refine ⟨by rw [hm1]; exact mul_pos (by linarith) (golodParam_bounds hm).1, ?_⟩
  rw [hm1, golodParam, ← sub_pos]
  calc 1 - ((m : ℚ) - 1) * (2 / (2 * (m : ℚ) - 1))
      = (2 * (m : ℚ) - 1) / (2 * (m : ℚ) - 1) - (2 * (m : ℚ) - 2) / (2 * (m : ℚ) - 1) := by
          rw [div_self hden.ne']; ring
    _ = 1 / (2 * (m : ℚ) - 1) := by rw [← sub_div]; ring
    _ > 0 := div_pos one_pos hden

private abbrev PosWords (m D : ℕ) :=
  {w : FreeMonoid (Fin m) // 1 ≤ w.toList.length ∧ w.toList.length ≤ D}

private lemma posWords_injective (m D : ℕ) :
    Function.Injective (fun (w : PosWords m D) (i : Fin D) ↦ w.1.toList[i.1]?) := fun w₁ w₂ h ↦ by
  refine Subtype.ext (FreeMonoid.ext (List.ext_getElem? fun i ↦ ?_))
  by_cases hi : i < D
  · exact congrFun h ⟨i, hi⟩
  · rw [List.getElem?_eq_none (w₁.2.2.trans (not_lt.mp hi)),
      List.getElem?_eq_none (w₂.2.2.trans (not_lt.mp hi))]

private noncomputable instance instFinitePosWords (m D : ℕ) : Finite (PosWords m D) :=
  Finite.of_injective _ (posWords_injective m D)

private noncomputable instance instFintypePosWords (m D : ℕ) : Fintype (PosWords m D) :=
  Fintype.ofFinite _

private abbrev HistType (m D N : ℕ) := (Fin (m - 1) × PosWords m D) → Fin (N + 1)

private noncomputable def golodWordBound (m D N : ℕ) : ℕ :=
  (m - 1) ^ N * (N + 1) ^ ((m - 1) * Fintype.card (PosWords m (D + 1)))

private lemma exists_pow_mul_add_one_pow_le {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1)
    (K : ℕ) {ε : ℚ} (hε : 0 < ε) (a : ℕ) :
    ∃ N : ℕ, a ≤ N ∧ q ^ N * ((N : ℚ) + 1) ^ K ≤ ε := by
  let δ : ℚ := q⁻¹ - 1; have hδ : 0 < δ := by rw [sub_pos, one_lt_inv₀ hq0]; exact hq1
  let C : ℚ := (2 : ℚ) ^ (K + 1) * ((K + 1).factorial : ℚ) / δ ^ (K + 1)
  have hC : 0 < C := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (C / ε) ((max a (2 * K + 1) : ℕ) : ℚ))
  have hN₀_gt1 : C / ε < (N₀ : ℚ) := lt_of_le_of_lt (le_max_left _ _) hN₀
  have hN₀_nat : max a (2 * K + 1) < N₀ := by
    exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hN₀
  have hK : 2 * K + 1 ≤ N₀ := le_trans (le_max_right _ _) hN₀_nat.le
  have hdesc : (N₀ + 1) ^ (K + 1) ≤ 2 ^ (K + 1) * ((K + 1).factorial * N₀.choose (K + 1)) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      show (N₀ + 1) ^ (K + 1) = ∏ _i ∈ Finset.range (K + 1), (N₀ + 1) from by simp,
      show 2 ^ (K + 1) = ∏ _i ∈ Finset.range (K + 1), 2 from by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i hi ↦ by rw [Finset.mem_range] at hi; omega
  have hdesc_q : ((N₀ : ℚ) + 1) ^ (K + 1) ≤
      (2 : ℚ) ^ (K + 1) * ((K + 1).factorial : ℚ) * (N₀.choose (K + 1) : ℚ) := by
    rw [← mul_assoc] at hdesc; exact_mod_cast hdesc
  have hbinom : (N₀.choose (K + 1) : ℚ) * δ ^ (K + 1) ≤ (1 + δ) ^ N₀ := by
    have hsum := add_pow δ (1 : ℚ) N₀; rw [add_comm δ 1] at hsum
    have hle : δ ^ (K + 1) * (1 : ℚ) ^ (N₀ - (K + 1)) * (N₀.choose (K + 1) : ℚ) ≤
        ∑ i ∈ Finset.range (N₀ + 1), δ ^ i * (1 : ℚ) ^ (N₀ - i) * (N₀.choose i : ℚ) :=
      Finset.single_le_sum (f := fun i ↦ δ ^ i * (1 : ℚ) ^ (N₀ - i) * (N₀.choose i : ℚ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le (by omega)))
    rw [← hsum] at hle; simpa [mul_comm] using hle
  have hqN : 0 < q ^ N₀ := pow_pos hq0 N₀; have h1δ : 1 + δ = q⁻¹ := by dsimp [δ]; ring
  have hmul : q ^ N₀ * ((N₀ : ℚ) + 1) ^ (K + 1) ≤ C := by
    calc q ^ N₀ * ((N₀ : ℚ) + 1) ^ (K + 1)
        ≤ q ^ N₀ * ((2 : ℚ) ^ (K + 1) * ((K + 1).factorial : ℚ) * (N₀.choose (K + 1) : ℚ)) :=
          mul_le_mul_of_nonneg_left hdesc_q hqN.le
      _ = q ^ N₀ * (C * ((N₀.choose (K + 1) : ℚ) * δ ^ (K + 1))) := by
          simp only [C]; field_simp [hδ.ne']
      _ ≤ q ^ N₀ * (C * (1 + δ) ^ N₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbinom hC.le) hqN.le
      _ = C := by rw [h1δ, inv_pow]; field_simp [hqN.ne']
  have hdiv : q ^ N₀ * ((N₀ : ℚ) + 1) ^ K ≤ C / ((N₀ : ℚ) + 1) := by
    rw [le_div_iff₀ (by positivity)]; simpa [pow_succ, mul_assoc] using hmul
  have hN₀_pos : (0 : ℚ) < (N₀ : ℚ) := lt_trans (by positivity) hN₀_gt1
  refine ⟨N₀, le_trans (le_max_left _ _) hN₀_nat.le,
    hdiv.trans ((div_le_div_of_nonneg_left hC.le hN₀_pos (by linarith)).trans ?_)⟩
  rw [div_le_iff₀ hN₀_pos]; rw [div_lt_iff₀ hε] at hN₀_gt1; linarith

private lemma exists_golod_step {m : ℕ} (hm : 2 ≤ m) (D prev : ℕ) :
    ∃ N : ℕ, prev < N ∧ 2 ≤ N ∧
      ((golodWordBound m D N : ℚ) * (golodParam m) ^ N / (1 - golodParam m) ≤
        1 / ((2 * (m : ℚ) - 1) * 2 ^ (D + 1))) := by
  let q : ℚ := ((m - 1 : ℕ) : ℚ) * golodParam m
  let K : ℕ := (m - 1) * Fintype.card (PosWords m (D + 1))
  let ε : ℚ := (1 - golodParam m) / ((2 * (m : ℚ) - 1) * 2 ^ (D + 1))
  have hm_q : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have h2m : 0 < 2 * (m : ℚ) - 1 := by linarith
  have h1t : 0 < 1 - golodParam m := sub_pos.mpr (golodParam_bounds hm).2
  have hε : 0 < ε := div_pos h1t (by positivity)
  obtain ⟨N, hN_ge, hN_le⟩ := exists_pow_mul_add_one_pow_le
    (pred_mul_golodParam_bounds hm).1 (pred_mul_golodParam_bounds hm).2 K hε (max 2 (prev + 1))
  refine ⟨N, lt_of_lt_of_le (Nat.lt_succ_self prev) (le_trans (le_max_right _ _) hN_ge),
    le_trans (le_max_left _ _) hN_ge, ?_⟩
  rw [div_le_iff₀ h1t]
  have hcast : (golodWordBound m D N : ℚ) * (golodParam m) ^ N = q ^ N * ((N : ℚ) + 1) ^ K := by
    simp only [golodWordBound, q, K, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    rw [mul_pow]; ring
  rw [hcast]; exact hN_le.trans_eq (by dsimp only [ε]; ring)

private noncomputable def golodSeq (m : ℕ) : ℕ → ℕ
  | 0 => if hm : 2 ≤ m then Classical.choose (exists_golod_step hm 0 1) else 2
  | D + 1 => if hm : 2 ≤ m then
      Classical.choose (exists_golod_step hm (D + 1) ((D + 1) * golodSeq m D))
    else (D + 1) * golodSeq m D + 1

private lemma golodSeq_two_le (m D : ℕ) : 2 ≤ golodSeq m D := by
  induction D with
  | zero =>
    rw [golodSeq]; split_ifs with hm
    · exact (Classical.choose_spec (exists_golod_step hm 0 1)).2.1
    · exact le_rfl
  | succ D =>
    rw [golodSeq]; split_ifs with hm
    · exact (Classical.choose_spec (exists_golod_step hm (D + 1) ((D + 1) * golodSeq m D))).2.1
    · have : golodSeq m D ≤ (D + 1) * golodSeq m D :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos D)
      omega

private lemma golodSeq_succ_gt (m D : ℕ) : (D + 1) * golodSeq m D < golodSeq m (D + 1) := by
  rw [golodSeq]; split_ifs with hm
  · exact (Classical.choose_spec (exists_golod_step hm (D + 1) ((D + 1) * golodSeq m D))).1
  · exact Nat.lt_succ_self _

private lemma golodSeq_strictMono (m : ℕ) : StrictMono (golodSeq m) :=
  strictMono_nat_of_lt_succ fun D ↦ lt_of_le_of_lt
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos D)) (golodSeq_succ_gt m D)

private lemma golodSeq_ge_add_two (m D : ℕ) : D + 2 ≤ golodSeq m D := by
  induction D with
  | zero => exact golodSeq_two_le m 0
  | succ D ih =>
    have hlt : golodSeq m D < golodSeq m (D + 1) := golodSeq_strictMono m (Nat.lt_succ_self D)
    omega

private lemma golodSeq_bound {m : ℕ} (hm : 2 ≤ m) (D : ℕ) :
    (golodWordBound m D (golodSeq m D) : ℚ) * (golodParam m) ^ (golodSeq m D) /
        (1 - golodParam m) ≤ 1 / ((2 * (m : ℚ) - 1) * 2 ^ (D + 1)) := by
  cases D with
  | zero =>
    rw [golodSeq, dite_eq_left hm]
    exact (Classical.choose_spec (exists_golod_step hm 0 1)).2.2
  | succ D =>
    rw [golodSeq, dite_eq_left hm]
    exact (Classical.choose_spec (exists_golod_step hm (D + 1) ((D + 1) * golodSeq m D))).2.2

private structure GolodRelIdx (m : ℕ) where
  hm : 2 ≤ m
  degIdx : ℕ
  choice : Fin (golodSeq m degIdx) → Fin (m - 1)
  hist : HistType m (degIdx + 1) (golodSeq m degIdx)
  deg : ℕ
  deg_ge : golodSeq m degIdx ≤ deg
  deg_le : deg ≤ (degIdx + 1) * golodSeq m degIdx

private noncomputable def golodHist {m D N : ℕ} (σ : Fin N → Fin (m - 1))
    (r : Fin N → PosWords m D) : HistType m D N := by
  classical
  exact fun p ↦ ⟨(Finset.univ.filter (fun a : Fin N ↦ (σ a, r a) = p)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

private noncomputable def golodRel (k : Type u) [Field k] (m : ℕ) (idx : GolodRelIdx m) :
    FreeAlgebra k (Fin m) := by
  classical
  exact FreeAlgebra.proj k m idx.deg
    (∑ r ∈ Finset.univ.filter
        (fun r : Fin (golodSeq m idx.degIdx) → PosWords m (idx.degIdx + 1) ↦
          golodHist idx.choice r = idx.hist),
      (List.ofFn (fun a : Fin (golodSeq m idx.degIdx) ↦
        FreeAlgebra.basisFreeMonoid k (Fin m) (r a).1)).prod)

private noncomputable def golodIdeal (k : Type u) [Field k] (m : ℕ) :
    TwoSidedIdeal (FreeAlgebra k (Fin m)) :=
  TwoSidedIdeal.span (Set.range (golodRel k m))

private noncomputable def augFree (k : Type u) [Field k] (m : ℕ) :
    FreeAlgebra k (Fin m) →ₐ[k] k :=
  FreeAlgebra.lift k (fun _ : Fin m ↦ (0 : k))

private lemma augFree_mem_grade_eq_zero {k : Type u} [Field k] {m d : ℕ} (hd : 1 ≤ d)
    {x : FreeAlgebra k (Fin m)} (hx : x ∈ FreeAlgebra.grade k m d) : augFree k m x = 0 := by
  rw [show d = (d - 1) + 1 by omega, FreeAlgebra.grade_succ_eq_iSup_mulRight] at hx
  refine Submodule.iSup_induction (fun i ↦
    (FreeAlgebra.grade k m (d - 1)).map (LinearMap.mulRight k (FreeAlgebra.ι k i)))
    (motive := fun z ↦ augFree k m z = 0) hx ?_ (map_zero _)
    (fun _ _ ih₁ ih₂ ↦ by rw [map_add, ih₁, ih₂, add_zero])
  rintro i _ ⟨g, _, rfl⟩
  rw [LinearMap.mulRight_apply, map_mul, augFree, FreeAlgebra.lift_ι_apply, mul_zero]

private lemma proj_zero_eq_smul_one {k : Type u} [Field k] {m : ℕ} (x : FreeAlgebra k (Fin m)) :
    FreeAlgebra.proj k m 0 x = (augFree k m x) • (1 : FreeAlgebra k (Fin m)) := by
  have hne_one : (1 : FreeAlgebra k (Fin m)) ≠ 0 := fun h ↦ by
    have h1 := congrArg (augFree k m) h; simp only [map_one, map_zero, one_ne_zero] at h1
  let v₀ : FreeAlgebra.grade k m 0 := ⟨1, FreeAlgebra.one_mem_grade_zero k m⟩
  have hspan : Submodule.span k {v₀} = ⊤ := Submodule.eq_top_of_finrank_eq
    ((finrank_span_singleton (fun h ↦ hne_one (congrArg Subtype.val h))).trans
      (by rw [FreeAlgebra.finrank_grade, pow_zero]))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top :
    (⟨FreeAlgebra.proj k m 0 x, FreeAlgebra.proj_mem_grade k m 0 x⟩ :
      FreeAlgebra.grade k m 0) ∈ Submodule.span k {v₀})
  have hpc : FreeAlgebra.proj k m 0 x = c • (1 : FreeAlgebra k (Fin m)) :=
    (congrArg Subtype.val hc).symm
  obtain ⟨N, _, hsum⟩ := FreeAlgebra.exists_deg_bound_and_sum_proj k m x
  have haug : augFree k m x = c := by
    conv_lhs => rw [← hsum]
    rw [map_sum, Finset.sum_range_succ', Finset.sum_eq_zero (fun j _ ↦
      augFree_mem_grade_eq_zero (Nat.succ_pos j) (FreeAlgebra.proj_mem_grade k m (j + 1) x)),
      zero_add, hpc, map_smul, map_one, smul_eq_mul, mul_one]
  rw [hpc, haug]

private lemma augFree_eq_zero_iff_proj_zero {k : Type u} [Field k] {m : ℕ}
    {x : FreeAlgebra k (Fin m)} : augFree k m x = 0 ↔ FreeAlgebra.proj k m 0 x = 0 := by
  refine ⟨fun h ↦ by rw [proj_zero_eq_smul_one, h, zero_smul], fun h ↦ ?_⟩
  have h1 := congrArg (augFree k m) (proj_zero_eq_smul_one x)
  rw [h, map_zero, map_smul, map_one, smul_eq_mul, mul_one] at h1; exact h1.symm

private lemma golodRel_mem_grade {k : Type u} [Field k] {m : ℕ} (idx : GolodRelIdx m) :
    golodRel k m idx ∈ FreeAlgebra.grade k m idx.deg := by
  rw [golodRel]; exact FreeAlgebra.proj_mem_grade k m idx.deg _

private lemma augFree_eq_zero_of_mem_golodIdeal {k : Type u} [Field k] {m : ℕ}
    {x : FreeAlgebra k (Fin m)} (hx : x ∈ golodIdeal k m) : augFree k m x = 0 := by
  rw [golodIdeal] at hx; induction hx using TwoSidedIdeal.span_induction with
  | mem y hy =>
    obtain ⟨idx, rfl⟩ := hy
    exact augFree_mem_grade_eq_zero (le_trans (by omega)
      (le_trans (golodSeq_two_le m idx.degIdx) idx.deg_ge)) (golodRel_mem_grade idx)
  | zero => exact map_zero _
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | neg _ _ ih => rw [map_neg, ih, neg_zero]
  | left_absorb _ _ _ ih => rw [map_mul, ih, mul_zero]
  | right_absorb _ _ _ ih => rw [map_mul, ih, zero_mul]

private lemma mk_algebraMap_quot {k : Type u} [Field k] {m : ℕ} (c : k) :
    TwoSidedIdeal.Quotient.mk (golodIdeal k m) (algebraMap k (FreeAlgebra k (Fin m)) c) =
      algebraMap k (FreeAlgebra k (Fin m) ⧸ golodIdeal k m) c := by
  rw [← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk,
    ← Ideal.Quotient.mkₐ_eq_mk k (golodIdeal k m).asIdeal]
  exact (Ideal.Quotient.mkₐ k (golodIdeal k m).asIdeal).commutes c

private lemma mk_smul_quot {k : Type u} [Field k] {m : ℕ} (c : k) (x : FreeAlgebra k (Fin m)) :
    TwoSidedIdeal.Quotient.mk (golodIdeal k m) (c • x) =
      c • TwoSidedIdeal.Quotient.mk (golodIdeal k m) x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, mk_algebraMap_quot]

private noncomputable def augQuot (k : Type u) [Field k] (m : ℕ) :
    (FreeAlgebra k (Fin m) ⧸ golodIdeal k m) →ₐ[k] k :=
  let f : FreeAlgebra k (Fin m) →ₙ+* k := (augFree k m).toRingHom.toNonUnitalRingHom
  { toNonUnitalRingHom :=
      TwoSidedIdeal.Quotient.lift (golodIdeal k m) f fun _ ha ↦ augFree_eq_zero_of_mem_golodIdeal ha
    map_one' := by
      change TwoSidedIdeal.Quotient.lift (golodIdeal k m) f _ 1 = 1
      rw [← TwoSidedIdeal.Quotient.mk_one (golodIdeal k m), TwoSidedIdeal.Quotient.lift_mk]
      exact map_one (augFree k m)
    commutes' := fun c ↦ by
      change TwoSidedIdeal.Quotient.lift (golodIdeal k m) f _
        (algebraMap k (FreeAlgebra k (Fin m) ⧸ golodIdeal k m) c) = c
      rw [← mk_algebraMap_quot, TwoSidedIdeal.Quotient.lift_mk]; exact (augFree k m).commutes c }

private lemma augQuot_mk {k : Type u} [Field k] {m : ℕ} (x : FreeAlgebra k (Fin m)) :
    augQuot k m (TwoSidedIdeal.Quotient.mk (golodIdeal k m) x) = augFree k m x := by
  change TwoSidedIdeal.Quotient.lift (golodIdeal k m)
    ((augFree k m).toRingHom.toNonUnitalRingHom) _
    (TwoSidedIdeal.Quotient.mk (golodIdeal k m) x) = augFree k m x
  rw [TwoSidedIdeal.Quotient.lift_mk]; rfl

private structure GolodAlgebraCarrier (k : Type u) [Field k] (m : ℕ) where
  val : FreeAlgebra k (Fin m) ⧸ golodIdeal k m
  prop : augQuot k m val = 0

/-- Golod's counterexample algebra `GolodAlgebra k m`: the augmentation ideal of the graded
quotient `FreeAlgebra k (Fin m) ⧸ I` modulo the homogeneous multiset-fiber relations. -/
def GolodAlgebra (k : Type u) [Field k] (m : ℕ) : Type u :=
  GolodAlgebraCarrier k m

namespace GolodAlgebra

section StructureInstances

variable {k : Type u} [Field k] {m : ℕ}

private lemma ext {x y : GolodAlgebra k m} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Non-unital associative ring structure on `GolodAlgebra k m`. -/
@[no_expose]
noncomputable instance instNonUnitalRing : NonUnitalRing (GolodAlgebra k m) where
  zero := ⟨0, map_zero _⟩
  add x y := ⟨x.val + y.val, by rw [map_add, x.prop, y.prop, add_zero]⟩
  neg x := ⟨-x.val, by rw [map_neg, x.prop, neg_zero]⟩
  sub x y := ⟨x.val - y.val, by rw [map_sub, x.prop, y.prop, sub_zero]⟩
  mul x y := ⟨x.val * y.val, by rw [map_mul, x.prop, zero_mul]⟩
  nsmul n x := ⟨n • x.val, by rw [map_nsmul, x.prop, smul_zero]⟩
  zsmul n x := ⟨n • x.val, by rw [map_zsmul, x.prop, smul_zero]⟩
  add_assoc a b c := by apply ext; exact add_assoc a.val b.val c.val
  zero_add a := by apply ext; exact zero_add a.val
  add_zero a := by apply ext; exact add_zero a.val
  nsmul_zero a := by apply ext; exact zero_nsmul a.val
  nsmul_succ n a := by apply ext; exact succ_nsmul a.val n
  neg_add_cancel a := by apply ext; exact neg_add_cancel a.val
  sub_eq_add_neg a b := by apply ext; exact sub_eq_add_neg a.val b.val
  zsmul_zero' a := by apply ext; exact zero_zsmul a.val
  zsmul_succ' n a := by
    apply ext; change ((n.succ : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul]
  zsmul_neg' n a := by
    apply ext; change (Int.negSucc n) • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [negSucc_zsmul, natCast_zsmul]
  add_comm a b := by apply ext; exact add_comm a.val b.val
  mul_assoc a b c := by apply ext; exact mul_assoc a.val b.val c.val
  zero_mul a := by apply ext; exact zero_mul a.val
  mul_zero a := by apply ext; exact mul_zero a.val
  left_distrib a b c := by apply ext; exact left_distrib a.val b.val c.val
  right_distrib a b c := by apply ext; exact right_distrib a.val b.val c.val

/-- `k`-module structure on `GolodAlgebra k m`. -/
@[no_expose]
noncomputable instance instModule : Module k (GolodAlgebra k m) where
  smul c x := ⟨c • x.val, by rw [map_smul, x.prop, smul_zero]⟩
  one_smul a := by apply ext; exact one_smul k a.val
  mul_smul c d a := by apply ext; exact mul_smul c d a.val
  smul_zero c := by apply ext; exact smul_zero c
  smul_add c a b := by apply ext; exact smul_add c a.val b.val
  add_smul c d a := by apply ext; exact add_smul c d a.val
  zero_smul a := by apply ext; exact zero_smul k a.val

/-- Right scalar-multiplication compatibility on `GolodAlgebra k m`. -/
instance instSMulCommClass : SMulCommClass k (GolodAlgebra k m) (GolodAlgebra k m) where
  smul_comm c a b := by apply ext; exact smul_comm c a.val b.val

/-- Left scalar-multiplication compatibility on `GolodAlgebra k m`. -/
instance instIsScalarTower : IsScalarTower k (GolodAlgebra k m) (GolodAlgebra k m) where
  smul_assoc c a b := by apply ext; exact smul_assoc c a.val b.val

private noncomputable def toQuot :
    GolodAlgebra k m →ₙₐ[k] (FreeAlgebra k (Fin m) ⧸ golodIdeal k m) where
  toFun := GolodAlgebraCarrier.val; map_zero' := rfl; map_add' _ _ := rfl
  map_mul' _ _ := rfl; map_smul' _ _ := rfl

private lemma toQuot_injective : Function.Injective (toQuot (k := k) (m := m)) :=
  fun _ _ h ↦ ext h

end StructureInstances

section Generators

variable {k : Type u} [Field k] {m : ℕ}

private noncomputable def mkAlg (x : FreeAlgebra k (Fin m))
    (hx : FreeAlgebra.proj k m 0 x = 0) : GolodAlgebra k m :=
  ⟨TwoSidedIdeal.Quotient.mk (golodIdeal k m) x,
    by rw [augQuot_mk]; exact augFree_eq_zero_iff_proj_zero.mpr hx⟩

private lemma exists_lift_proj_zero (y : GolodAlgebra k m) :
    ∃ a : FreeAlgebra k (Fin m),
      TwoSidedIdeal.Quotient.mk (golodIdeal k m) a = y.val ∧ FreeAlgebra.proj k m 0 a = 0 := by
  obtain ⟨a, ha⟩ := TwoSidedIdeal.Quotient.mk_surjective (golodIdeal k m) y.val
  exact ⟨a, ha, by rw [← augFree_eq_zero_iff_proj_zero, ← augQuot_mk, ha]; exact y.prop⟩

/-- The `i`-th canonical generator of `GolodAlgebra k m`. -/
noncomputable def gen (i : Fin m) : GolodAlgebra k m :=
  mkAlg (FreeAlgebra.ι k i)
    (FreeAlgebra.proj_eq_zero_of_mem_grade_ne k m (FreeAlgebra.ι_mem_grade_one k m i) (by decide))

private lemma basisFreeMonoid_eq_prod (w : FreeMonoid (Fin m)) :
    FreeAlgebra.basisFreeMonoid k (Fin m) w = (w.toList.map (FreeAlgebra.ι k)).prod := by
  simp [FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid,
    FreeMonoid.lift_apply]

private lemma word_mem_adjoin_gen (l : List (Fin m)) (hl : l ≠ []) :
    ∃ hx : FreeAlgebra.proj k m 0 (l.map (FreeAlgebra.ι k)).prod = 0,
      mkAlg (l.map (FreeAlgebra.ι k)).prod hx ∈
        NonUnitalAlgebra.adjoin k (Set.range (gen (k := k) (m := m))) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons i is ih =>
    cases is with
    | nil =>
      have h0 : FreeAlgebra.proj k m 0 ([i].map (FreeAlgebra.ι k)).prod = 0 := by
        simpa using FreeAlgebra.proj_eq_zero_of_mem_grade_ne k m
          (FreeAlgebra.ι_mem_grade_one k m i) (by decide)
      exact ⟨h0, (toQuot_injective (by simp [toQuot, mkAlg, gen]) :
        mkAlg ([i].map (FreeAlgebra.ι k)).prod h0 = gen i) ▸
        NonUnitalAlgebra.subset_adjoin k ⟨i, rfl⟩⟩
    | cons j js =>
      obtain ⟨h0_tail, hmem_tail⟩ := ih (List.cons_ne_nil j js)
      have h0_full : FreeAlgebra.proj k m 0 ((i :: j :: js).map (FreeAlgebra.ι k)).prod = 0 :=
        FreeAlgebra.proj_eq_zero_of_mem_grade_ne k m
          ((show FreeAlgebra.basisFreeMonoid k (Fin m) (FreeMonoid.ofList (i :: j :: js)) =
            ((i :: j :: js).map (FreeAlgebra.ι k)).prod from by
              rw [basisFreeMonoid_eq_prod, FreeMonoid.toList_ofList]) ▸
            FreeAlgebra.basisFreeMonoid_mem_grade k m (by simp))
          (Nat.succ_ne_zero (j :: js).length)
      refine ⟨h0_full, ?_⟩
      have heq : mkAlg ((i :: j :: js).map (FreeAlgebra.ι k)).prod h0_full =
          gen i * mkAlg ((j :: js).map (FreeAlgebra.ι k)).prod h0_tail := toQuot_injective (by
        change TwoSidedIdeal.Quotient.mk (golodIdeal k m)
            ((i :: j :: js).map (FreeAlgebra.ι k)).prod =
          TwoSidedIdeal.Quotient.mk (golodIdeal k m) (FreeAlgebra.ι k i) *
            TwoSidedIdeal.Quotient.mk (golodIdeal k m) ((j :: js).map (FreeAlgebra.ι k)).prod
        rw [← map_mul, List.map_cons, List.prod_cons])
      exact heq ▸ mul_mem (NonUnitalAlgebra.subset_adjoin k ⟨i, rfl⟩) hmem_tail

private lemma repr_proj (j : ℕ) (a : FreeAlgebra k (Fin m)) (w : FreeMonoid (Fin m)) :
    (FreeAlgebra.basisFreeMonoid k (Fin m)).repr (FreeAlgebra.proj k m j a) w =
      if w.toList.length = j then (FreeAlgebra.basisFreeMonoid k (Fin m)).repr a w else 0 := by
  let b := FreeAlgebra.basisFreeMonoid k (Fin m)
  let L : FreeAlgebra k (Fin m) →ₗ[k] k := (Finsupp.lapply w).comp
    ((b.repr : FreeAlgebra k (Fin m) →ₗ[k] (FreeMonoid (Fin m) →₀ k)).comp
      (FreeAlgebra.proj k m j))
  split_ifs with hj
  · suffices heq : L = (Finsupp.lapply w).comp
        (b.repr : FreeAlgebra k (Fin m) →ₗ[k] (FreeMonoid (Fin m) →₀ k)) from
      LinearMap.congr_fun heq a
    refine b.ext fun w' ↦ ?_
    change (b.repr (FreeAlgebra.proj k m j (b w'))) w = (b.repr (b w')) w
    rw [FreeAlgebra.proj_basisFreeMonoid]; split_ifs with hw'
    · rfl
    · rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (fun (heq : w = w') ↦ hw' (heq ▸ hj))]
  · suffices heq : L = 0 from by simpa [L] using LinearMap.congr_fun heq a
    refine b.ext fun w' ↦ ?_
    change (b.repr (FreeAlgebra.proj k m j (b w'))) w = 0
    rw [FreeAlgebra.proj_basisFreeMonoid]; split_ifs with hw'
    · change (b.repr (b w')) w = 0
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (fun (heq : w = w') ↦ hj (heq ▸ hw'))]
    · simp

/-- `GolodAlgebra k m` is generated as a non-unital `k`-algebra by its `m` canonical generators
`GolodAlgebra.gen i`. -/
theorem adjoin_range_gen :
    NonUnitalAlgebra.adjoin k (Set.range (GolodAlgebra.gen (k := k) (m := m))) = ⊤ := by
  classical
  rw [eq_top_iff]; intro y _
  obtain ⟨a, ha_eq, ha_proj⟩ := exists_lift_proj_zero y
  let b := FreeAlgebra.basisFreeMonoid k (Fin m)
  have ha_sum : a = ∑ w ∈ (b.repr a).support, (b.repr a w) • b w := by
    conv_lhs => rw [← b.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum]
  have h1_not : (1 : FreeMonoid (Fin m)) ∉ (b.repr a).support := fun hmem ↦ by
    have h0 := repr_proj 0 a 1; rw [ha_proj, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
    exact (Finsupp.mem_support_iff.mp hmem) (by simpa using h0.symm)
  have ha_sub : ∀ w ∈ (b.repr a).support, w.toList ≠ [] := fun w hw heq ↦
    h1_not ((FreeMonoid.ext heq : w = 1) ▸ hw)
  let term : FreeMonoid (Fin m) → GolodAlgebra k m := fun w ↦
    if h : FreeAlgebra.proj k m 0 (b w) = 0 then (b.repr a w) • mkAlg (b w) h else 0
  have hmk_w : ∀ w ∈ (b.repr a).support, FreeAlgebra.proj k m 0 (b w) = 0 := fun w hw ↦ by
    rw [FreeAlgebra.proj_basisFreeMonoid, ite_eq_right_iff]
    exact fun h0 ↦ absurd (List.eq_nil_of_length_eq_zero h0) (ha_sub w hw)
  have hy_eq : y = ∑ w ∈ (b.repr a).support, term w := toQuot_injective (by
    rw [map_sum, show toQuot y = y.val from rfl, ← ha_eq]; conv_lhs => rw [ha_sum, map_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    dsimp only [term]; rw [dite_eq_left (hmk_w w hw), mk_smul_quot, map_smul]; rfl)
  rw [hy_eq]; refine sum_mem fun w hw ↦ ?_; dsimp only [term]; rw [dite_eq_left (hmk_w w hw)]
  refine SMulMemClass.smul_mem _ ?_
  obtain ⟨h0, hmem⟩ := word_mem_adjoin_gen (k := k) (m := m) w.toList (ha_sub w hw)
  exact (toQuot_injective (by simp [toQuot, mkAlg, b, basisFreeMonoid_eq_prod]) :
    mkAlg (b w) (hmk_w w hw) = mkAlg (w.toList.map (FreeAlgebra.ι k)).prod h0) ▸ hmem

end Generators

section InfiniteDimension

private lemma sum_Icc_pow_le {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t < 1) (N M : ℕ) :
    ∑ j ∈ Finset.Icc N M, t ^ j ≤ t ^ N / (1 - t) := by
  rw [le_div_iff₀ (sub_pos.mpr ht1)]
  have hid : (∑ j ∈ Finset.Icc N M, t ^ j) * (1 - t) =
      if N ≤ M then t ^ N - t ^ (M + 1) else 0 := by
    induction M with
    | zero =>
      by_cases hN : N ≤ 0
      · obtain rfl := Nat.le_zero.mp hN; simp [mul_sub]
      · simp [Finset.Icc_eq_empty (by omega), hN]
    | succ M ih =>
      by_cases hN : N ≤ M + 1
      · by_cases hNM : N ≤ M
        · rw [Finset.sum_Icc_succ_top hN, add_mul, ih, ite_eq_left_iff.mpr (fun h ↦ absurd hNM h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hN h)]; ring
        · obtain rfl : N = M + 1 := by omega
          simp only [Finset.Icc_self, Finset.sum_singleton, le_refl, ↓reduceIte]; ring
      · simp [Finset.Icc_eq_empty (by omega), hN]
  rw [hid]; split_ifs
  · linarith [pow_nonneg ht0 (M + 1)]
  · exact pow_nonneg ht0 N

private lemma sum_range_half_pow_le (K : ℕ) :
    ∑ D ∈ Finset.range K, (1 / 2 : ℚ) ^ (D + 1) ≤ 1 := by
  have hid : ∑ D ∈ Finset.range K, (1 / 2 : ℚ) ^ (D + 1) = 1 - (1 / 2 : ℚ) ^ K := by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hid]; linarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2) K]

private lemma golodRelIdx_unique_degIdx {m j D₁ D₂ : ℕ}
    (h1a : golodSeq m D₁ ≤ j) (h1b : j ≤ (D₁ + 1) * golodSeq m D₁)
    (h2a : golodSeq m D₂ ≤ j) (h2b : j ≤ (D₂ + 1) * golodSeq m D₂) : D₁ = D₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := golodSeq_succ_gt m D₁
    have := (golodSeq_strictMono m).monotone (by omega : D₁ + 1 ≤ D₂); omega
  · have := golodSeq_succ_gt m D₂
    have := (golodSeq_strictMono m).monotone (by omega : D₂ + 1 ≤ D₁); omega

private lemma golodRelIdx_fiber_finite {m : ℕ} (j : ℕ) :
    Set.Finite {idx : GolodRelIdx m | idx.deg = j} := by
  classical
  let T := Σ D : Fin (j + 1),
    (Fin (golodSeq m D.1) → Fin (m - 1)) × HistType m (D.1 + 1) (golodSeq m D.1)
  have _ : Fintype T := inferInstance
  let φ : {idx : GolodRelIdx m // idx.deg = j} → T := fun idx ↦
    ⟨⟨idx.1.degIdx, by
      have := golodSeq_ge_add_two m idx.1.degIdx
      have := idx.1.deg_ge; have := idx.2; omega⟩, idx.1.choice, idx.1.hist⟩
  have hinj : Function.Injective φ := by
    rintro ⟨⟨_, d₁, _, _, deg₁, _, _⟩, hd₁⟩ ⟨⟨_, d₂, _, _, deg₂, _, _⟩, hd₂⟩ heq
    have hd_eq : d₁ = d₂ := congrArg Fin.val (congrArg Sigma.fst heq); subst hd_eq
    rcases Prod.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp heq).2) with ⟨rfl, rfl⟩
    obtain rfl : deg₁ = deg₂ := hd₁.trans hd₂.symm; rfl
  have _ : Finite {idx : GolodRelIdx m // idx.deg = j} := Finite.of_injective φ hinj
  exact Set.toFinite _

private lemma golodRelIdx_fiber_card_le {m j : ℕ} :
    Nat.card {idx : GolodRelIdx m // idx.deg = j} ≤
      ∑ D ∈ Finset.range (j + 1),
        if golodSeq m D ≤ j ∧ j ≤ (D + 1) * golodSeq m D then golodWordBound m D (golodSeq m D)
        else 0 := by
  classical
  by_cases hex : ∃ D : ℕ, golodSeq m D ≤ j ∧ j ≤ (D + 1) * golodSeq m D
  · obtain ⟨D, hD1, hD2⟩ := hex
    have hD_le : D ≤ j := le_trans (by omega) (le_trans (golodSeq_ge_add_two m D) hD1)
    let T := (Fin (golodSeq m D) → Fin (m - 1)) × HistType m (D + 1) (golodSeq m D)
    let φ : {idx : GolodRelIdx m // idx.deg = j} → T := fun idx ↦
      have hD_eq := golodRelIdx_unique_degIdx
        (idx.1.deg_ge.trans_eq idx.2) (idx.2.symm.trans_le idx.1.deg_le) hD1 hD2
      (hD_eq ▸ idx.1.choice, hD_eq ▸ idx.1.hist)
    have hinj : Function.Injective φ := by
      rintro ⟨⟨_, d₁, _, _, deg₁, hg₁, hl₁⟩, hd₁⟩ ⟨⟨_, d₂, _, _, deg₂, hg₂, hl₂⟩, hd₂⟩ heq
      have hd1_eq := golodRelIdx_unique_degIdx (hg₁.trans_eq hd₁) (hd₁.symm.trans_le hl₁) hD1 hD2
      have hd2_eq := golodRelIdx_unique_degIdx (hg₂.trans_eq hd₂) (hd₂.symm.trans_le hl₂) hD1 hD2
      subst hd1_eq; subst hd2_eq; rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      obtain rfl : deg₁ = deg₂ := hd₁.trans hd₂.symm; rfl
    have hcard_le : Nat.card {idx : GolodRelIdx m // idx.deg = j} ≤ Fintype.card T := by
      rw [← Nat.card_eq_fintype_card (α := T)]; exact Nat.card_le_card_of_injective φ hinj
    have hcardT : Fintype.card T = golodWordBound m D (golodSeq m D) := by
      simp only [T, HistType, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; rfl
    have hterm := Finset.single_le_sum (f := fun D' ↦ if golodSeq m D' ≤ j ∧
      j ≤ (D' + 1) * golodSeq m D' then golodWordBound m D' (golodSeq m D') else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hD_le))
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hD1, hD2⟩ h)] at hterm
    exact hcard_le.trans (hcardT.le.trans hterm)
  · have hemp : IsEmpty {idx : GolodRelIdx m // idx.deg = j} := ⟨fun idx ↦
      hex ⟨idx.1.degIdx, idx.1.deg_ge.trans_eq idx.2, idx.2.symm.trans_le idx.1.deg_le⟩⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hemp)]; exact Nat.zero_le _

private lemma golod_one_le_homogQuotDim {k : Type u} [Field k] {m : ℕ} (hm : 2 ≤ m) :
    ∀ n : ℕ, 1 ≤ FreeAlgebra.homogQuotDim (k := k) (m := m) (golodIdeal k m) n := by
  refine FreeAlgebra.one_le_homogQuotDim_of_golodShafarevich (k := k) (m := m)
    (f := golodRel k m) (d := fun idx ↦ idx.deg)
    (fun idx ↦ le_trans (golodSeq_two_le m idx.degIdx) idx.deg_ge)
    (fun idx ↦ golodRel_mem_grade idx) golodRelIdx_fiber_finite
    (golodParam_bounds hm).1 (golodParam_bounds hm).2.le fun n _ ↦ ?_
  have hm_q : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have ht0 : 0 ≤ golodParam m := (golodParam_bounds hm).1.le
  have ht1 : golodParam m < 1 := (golodParam_bounds hm).2
  let B := fun D ↦ golodWordBound m D (golodSeq m D)
  have hsum1 : ∑ j ∈ Finset.Icc 2 n,
      (Nat.card {s : GolodRelIdx m // s.deg = j} : ℚ) * (golodParam m) ^ j ≤
      ∑ j ∈ Finset.Icc 2 n, ∑ D ∈ Finset.range (n + 1),
        if golodSeq m D ≤ j ∧ j ≤ (D + 1) * golodSeq m D then (B D : ℚ) * (golodParam m) ^ j
        else 0 := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hcard_j : (Nat.card {s : GolodRelIdx m // s.deg = j} : ℚ) ≤
        ∑ D ∈ Finset.range (j + 1),
          if golodSeq m D ≤ j ∧ j ≤ (D + 1) * golodSeq m D then (B D : ℚ) else 0 := by
      exact_mod_cast golodRelIdx_fiber_card_le (m := m) (j := j)
    have hmul := mul_le_mul_of_nonneg_right (hcard_j.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ (Finset.mem_Icc.mp hj).2))
      (fun _ _ _ ↦ by split_ifs <;> positivity))) (pow_nonneg ht0 j)
    rw [Finset.sum_mul] at hmul
    exact hmul.trans_eq (Finset.sum_congr rfl fun D _ ↦ by split_ifs <;> simp)
  have hsum2 : (∑ j ∈ Finset.Icc 2 n, ∑ D ∈ Finset.range (n + 1),
      if golodSeq m D ≤ j ∧ j ≤ (D + 1) * golodSeq m D then (B D : ℚ) * (golodParam m) ^ j
      else 0) ≤
      ∑ D ∈ Finset.range (n + 1), (B D : ℚ) *
        ∑ j ∈ Finset.Icc (golodSeq m D) ((D + 1) * golodSeq m D), (golodParam m) ^ j := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun D _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ ↦ by positivity)
  have hsum3 : ∑ D ∈ Finset.range (n + 1),
      (B D : ℚ) * ∑ j ∈ Finset.Icc (golodSeq m D) ((D + 1) * golodSeq m D), (golodParam m) ^ j ≤
      ∑ D ∈ Finset.range (n + 1), 1 / ((2 * (m : ℚ) - 1) * 2 ^ (D + 1)) := by
    refine Finset.sum_le_sum fun D _ ↦ (mul_le_mul_of_nonneg_left
      (sum_Icc_pow_le ht0 ht1 (golodSeq m D) ((D + 1) * golodSeq m D))
      (Nat.cast_nonneg (B D))).trans ?_
    rw [show (B D : ℚ) * ((golodParam m) ^ (golodSeq m D) / (1 - golodParam m)) =
      (B D : ℚ) * (golodParam m) ^ (golodSeq m D) / (1 - golodParam m) by ring]
    exact golodSeq_bound hm D
  have hsum4 : ∑ D ∈ Finset.range (n + 1), 1 / ((2 * (m : ℚ) - 1) * 2 ^ (D + 1)) ≤
      (m : ℚ) * golodParam m - 1 := by
    rw [mul_golodParam_sub_one hm]
    simp_rw [show ∀ D : ℕ, 1 / ((2 * (m : ℚ) - 1) * 2 ^ (D + 1)) =
      (1 / (2 * (m : ℚ) - 1)) * (1 / 2 : ℚ) ^ (D + 1) from fun D ↦ by
      rw [one_div, one_div, one_div, inv_pow, ← mul_inv], ← Finset.mul_sum]
    have h2m : 0 < 2 * (m : ℚ) - 1 := by linarith
    simpa using mul_le_mul_of_nonneg_left (sum_range_half_pow_le (n + 1)) (by positivity)
  exact hsum1.trans (hsum2.trans (hsum3.trans hsum4))

/-- The `k`-rank (vector space dimension) of `GolodAlgebra k m` is `ℵ₀` whenever `2 ≤ m`. -/
theorem rank_eq_aleph0 {k : Type u} [Field k] {m : ℕ} (hm : 2 ≤ m) :
    Module.rank k (GolodAlgebra k m) = Cardinal.aleph0 := by
  apply le_antisymm
  · let φ : (Σ n : ℕ, Fin (n + 1) → Fin m) → GolodAlgebra k m :=
      fun p ↦ nonUnitalWordProd p.1 (fun i ↦ gen (p.2 i))
    have hspan : Submodule.span k (Set.range φ) = ⊤ := by
      rw [eq_top_iff, ← NonUnitalAlgebra.top_toSubmodule, ← adjoin_range_gen (k := k) (m := m),
        NonUnitalAlgebra.adjoin_eq_span, Submodule.span_le]
      intro y hy; refine Submodule.subset_span ?_
      rw [SetLike.mem_coe, mem_subsemigroup_closure_iff_foldl] at hy
      obtain ⟨a, l, ⟨i₀, rfl⟩, hl, rfl⟩ := hy
      choose g' hg' using fun j : Fin l.length ↦ hl l[j.1] (List.getElem_mem _)
      refine ⟨⟨l.length, Fin.cons (α := fun _ ↦ Fin m) i₀ g'⟩, ?_⟩
      change nonUnitalWordProd l.length (fun i ↦ gen (Fin.cons (α := fun _ ↦ Fin m) i₀ g' i)) =
        l.foldl (· * ·) (gen i₀)
      rw [foldl_eq_nonUnitalWordProd_of_len _ l rfl]
      exact congrArg (nonUnitalWordProd l.length) (funext (Fin.cases rfl fun j ↦ by simp [hg']))
    have _ : Countable (Set.range φ) := Set.countable_range φ
    calc Module.rank k (GolodAlgebra k m)
        = Module.rank k (⊤ : Submodule k (GolodAlgebra k m)) := (rank_top _ _).symm
      _ = Module.rank k (Submodule.span k (Set.range φ)) := by rw [hspan]
      _ ≤ #(Set.range φ) := rank_span_le _
      _ ≤ ℵ₀ := Cardinal.mk_le_aleph0
  · have hex_v : ∀ n : ℕ, ∃ v ∈ FreeAlgebra.grade k m (n + 1), v ∉ golodIdeal k m := by
      intro n; have hdim := golod_one_le_homogQuotDim (k := k) hm (n + 1)
      by_contra hnone; push Not at hnone
      let q := (FreeAlgebra.homogRelIdealPiece (k := k) (m := m) (golodIdeal k m)
        (n + 1)).comap (FreeAlgebra.grade k m (n + 1)).subtype
      have _ : Subsingleton (FreeAlgebra.grade k m (n + 1) ⧸ q) := by
        rw [(eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ (FreeAlgebra.mem_homogRelIdealPiece).mpr
          ⟨hx, hnone x hx⟩ : q = ⊤)]
        infer_instance
      have hzero : FreeAlgebra.homogQuotDim (k := k) (m := m) (golodIdeal k m) (n + 1) = 0 := by
        rw [FreeAlgebra.homogQuotDim_def]; exact Module.finrank_zero_of_subsingleton
      omega
    choose v hv_grade hv_not using hex_v
    let w : ℕ → GolodAlgebra k m := fun n ↦
      mkAlg (v n) (FreeAlgebra.proj_eq_zero_of_mem_grade_ne k m (hv_grade n) (Nat.succ_ne_zero n))
    have hw_ind : LinearIndependent k w := by
      rw [linearIndependent_iff']; intro s c hsum n hn
      have hmk_sum : TwoSidedIdeal.Quotient.mk (golodIdeal k m) (∑ r ∈ s, c r • v r) = 0 := by
        have h1 := congrArg (toQuot (k := k) (m := m)) hsum
        rw [map_sum, map_zero] at h1; rw [map_sum, ← h1]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [mk_smul_quot]; rfl
      have hproj_mem := FreeAlgebra.proj_mem_span_of_homog (fun t ↦ golodRel_mem_grade t)
        ((TwoSidedIdeal.Quotient.eq_zero_iff_mem).mp hmk_sum) (n + 1)
      have hproj_eq : FreeAlgebra.proj k m (n + 1) (∑ r ∈ s, c r • v r) = c n • v n := by
        rw [map_sum, Finset.sum_eq_single n]
        · rw [map_smul, FreeAlgebra.proj_eq_self_of_mem_grade k m (hv_grade n)]
        · intro r _ hrn; rw [map_smul, FreeAlgebra.proj_eq_zero_of_mem_grade_ne k m (hv_grade r)
            (by omega), smul_zero]
        · exact fun hnot ↦ absurd hn hnot
      rw [hproj_eq] at hproj_mem; by_contra hcn
      have hsmul := (golodIdeal k m).asIdeal.smul_mem
        (algebraMap k (FreeAlgebra k (Fin m)) (c n)⁻¹) ((TwoSidedIdeal.mem_asIdeal).mpr hproj_mem)
      exact hv_not n (by simpa [Algebra.smul_def, smul_smul, hcn] using hsmul)
    exact hw_ind.aleph0_le_rank

/-- `GolodAlgebra k m` is infinite-dimensional over `k` whenever `2 ≤ m`. -/
theorem not_finiteDimensional {k : Type u} [Field k] {m : ℕ} (hm : 2 ≤ m) :
    ¬ FiniteDimensional k (GolodAlgebra k m) := by
  rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff, rank_eq_aleph0 hm]; exact lt_irrefl _

end InfiniteDimension

section NilpotencyCounterexample

private lemma list_prod_ofFn_sum {R : Type*} [Semiring R] {α : Type*} [Fintype α]
    (n : ℕ) (g : Fin n → α → R) :
    (List.ofFn (fun i : Fin n ↦ ∑ w : α, g i w)).prod =
      ∑ r : Fin n → α, (List.ofFn (fun i : Fin n ↦ g i (r i))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.prod_concat, ih (fun i ↦ g i.castSucc), Finset.sum_mul_sum,
      Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ α))
      (fun p ↦ (List.ofFn fun i : Fin n ↦ g i.castSucc (p.2 i)).prod * g (Fin.last n) p.1)
      (fun r ↦ (List.ofFn fun i : Fin (n + 1) ↦ g i (r i)).prod) ?_
    rintro ⟨w, r'⟩; rw [List.ofFn_succ', List.prod_concat]
    congr 1; · congr 1; exact List.ext_getElem (by simp) fun i _ _ ↦ by simp [Fin.snocEquiv]
    · simp [Fin.snocEquiv]

private lemma list_prod_ofFn_smul {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    (n : ℕ) (s : Fin n → k) (x : Fin n → R) :
    (List.ofFn (fun i : Fin n ↦ s i • x i)).prod = (∏ i : Fin n, s i) • (List.ofFn x).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.prod_concat, ih (fun i ↦ s i.castSucc) (fun i ↦ x i.castSucc),
      smul_mul_smul_comm, Fin.prod_univ_castSucc]
    conv_rhs => rw [List.ofFn_succ', List.prod_concat]

private lemma basisFreeMonoid_list_prod_mem_grade {k : Type u} [Field k] {m n : ℕ}
    (w : Fin n → FreeMonoid (Fin m)) :
    (List.ofFn (fun i : Fin n ↦ FreeAlgebra.basisFreeMonoid k (Fin m) (w i))).prod ∈
      FreeAlgebra.grade k m (∑ i : Fin n, (w i).toList.length) := by
  induction n with
  | zero => simpa using FreeAlgebra.one_mem_grade_zero k m
  | succ n ih =>
    rw [List.ofFn_succ', List.prod_concat, Fin.sum_univ_castSucc]
    exact FreeAlgebra.mul_mem_grade k m (ih (fun i ↦ w i.castSucc))
      (FreeAlgebra.basisFreeMonoid_mem_grade k m rfl)

private lemma expand_posWords_of_proj_zero {k : Type u} [Field k] {m D : ℕ}
    {a : FreeAlgebra k (Fin m)} (ha0 : FreeAlgebra.proj k m 0 a = 0)
    (haD : ∀ j : ℕ, D < j → FreeAlgebra.proj k m j a = 0) :
    a = ∑ w : PosWords m (D + 1),
      ((FreeAlgebra.basisFreeMonoid k (Fin m)).repr a w.1) •
        FreeAlgebra.basisFreeMonoid k (Fin m) w.1 := by
  classical
  let b := FreeAlgebra.basisFreeMonoid k (Fin m)
  have hsum : a = ∑ w ∈ (b.repr a).support, (b.repr a w) • b w := by
    conv_lhs => rw [← b.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum]
  have hsub : (b.repr a).support ⊆
      (Finset.univ : Finset (PosWords m (D + 1))).image Subtype.val := by
    intro w hw; have hne : b.repr a w ≠ 0 := Finsupp.mem_support_iff.mp hw
    have hproj_eq : b.repr (FreeAlgebra.proj k m w.toList.length a) w = b.repr a w := by
      simpa [b] using repr_proj w.toList.length a w
    have hproj_ne : FreeAlgebra.proj k m w.toList.length a ≠ 0 := fun hz ↦ by
      rw [hz, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hproj_eq; exact hne hproj_eq.symm
    have hpos : 1 ≤ w.toList.length := by
      by_contra hlt; exact hproj_ne ((by omega : w.toList.length = 0) ▸ ha0)
    have hle : w.toList.length ≤ D + 1 := by
      by_contra hgt; exact hproj_ne (haD w.toList.length (by omega))
    exact Finset.mem_image.mpr ⟨⟨w, ⟨hpos, hle⟩⟩, Finset.mem_univ _, rfl⟩
  conv_lhs => rw [hsum]
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ hxy ↦ Subtype.ext hxy)]
  · intro w _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]

/-- Every `(m - 1)`-tuple of elements in `GolodAlgebra k m` generates a nilpotent subset
whenever `2 ≤ m`. -/
theorem isNilpotentSet_range {k : Type u} [Field k] {m : ℕ} (hm : 2 ≤ m)
    (u : Fin (m - 1) → GolodAlgebra k m) : IsNilpotentSet (Set.range u) := by
  classical
  choose a ha_mk ha_proj using fun γ : Fin (m - 1) ↦ exists_lift_proj_zero (u γ)
  have hex_bound : ∀ γ : Fin (m - 1), ∃ D : ℕ,
      ∀ j : ℕ, D < j → FreeAlgebra.proj k m j (a γ) = 0 := fun γ ↦ by
    obtain ⟨D, hD, _⟩ := FreeAlgebra.exists_deg_bound_and_sum_proj k m (a γ); exact ⟨D, hD⟩
  choose Dγ hDγ using hex_bound
  let D : ℕ := Finset.univ.sup Dγ
  let c : Fin (m - 1) → PosWords m (D + 1) → k := fun γ w ↦
    (FreeAlgebra.basisFreeMonoid k (Fin m)).repr (a γ) w.1
  have ha_exp : ∀ γ : Fin (m - 1), a γ = ∑ w : PosWords m (D + 1),
      c γ w • FreeAlgebra.basisFreeMonoid k (Fin m) w.1 := fun γ ↦
    expand_posWords_of_proj_zero (ha_proj γ)
      (fun j hj ↦ hDγ γ j (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ γ)) hj))
  let N : ℕ := golodSeq m D; have hN2 : 2 ≤ N := golodSeq_two_le m D
  refine ⟨N - 1, fun f hf ↦ ?_⟩
  choose σ hσ using fun i : Fin N ↦ hf ⟨i.1, by omega⟩
  let Z : FreeAlgebra k (Fin m) := (List.ofFn (fun i : Fin N ↦ a (σ i))).prod
  have hmk_prod : toQuot (nonUnitalWordProd (N - 1) f) =
      TwoSidedIdeal.Quotient.mk (golodIdeal k m) Z := by
    rw [nonUnitalWordProd_map toQuot (N - 1) f, nonUnitalWordProd_eq_list_prod]
    have hlist : List.ofFn (fun i : Fin (N - 1 + 1) ↦ toQuot (f i)) =
        List.ofFn (fun i : Fin N ↦ TwoSidedIdeal.Quotient.mk (golodIdeal k m) (a (σ i))) := by
      refine List.ext_getElem (by simp; omega) fun idx _ hi₂ ↦ ?_
      simp only [List.getElem_ofFn]
      rw [ha_mk, hσ ⟨idx, by simpa using hi₂⟩]
      rfl
    rw [hlist]; simp_rw [← TwoSidedIdeal.Quotient.coe_mkRingHom]
    have hmap : List.ofFn (fun i : Fin N ↦
        (TwoSidedIdeal.Quotient.mkRingHom (golodIdeal k m)) (a (σ i))) =
        List.map (TwoSidedIdeal.Quotient.mkRingHom (golodIdeal k m))
          (List.ofFn fun i : Fin N ↦ a (σ i)) := List.map_ofFn.symm
    rw [hmap, map_list_prod]
  have hZ_exp : Z = ∑ r : Fin N → PosWords m (D + 1), (∏ i : Fin N, c (σ i) (r i)) •
      (List.ofFn (fun i : Fin N ↦ FreeAlgebra.basisFreeMonoid k (Fin m) (r i).1)).prod := by
    have hZ_eq : Z = (List.ofFn (fun i : Fin N ↦ ∑ w : PosWords m (D + 1),
        c (σ i) w • FreeAlgebra.basisFreeMonoid k (Fin m) w.1)).prod := by
      dsimp only [Z]; congr 1; refine List.ext_getElem (by simp) fun idx hi₁ _ ↦ ?_
      have hidx : idx < N := by simpa using hi₁
      simp only [List.getElem_ofFn]; exact ha_exp (σ ⟨idx, hidx⟩)
    rw [hZ_eq, list_prod_ofFn_sum]
    exact Finset.sum_congr rfl fun r _ ↦ list_prod_ofFn_smul N (fun i ↦ c (σ i) (r i))
      (fun i ↦ FreeAlgebra.basisFreeMonoid k (Fin m) (r i).1)
  let coeffHist : HistType m (D + 1) N → k := fun μ ↦
    ∏ p : Fin (m - 1) × PosWords m (D + 1), (c p.1 p.2) ^ (μ p).1
  have hcoeff_eq : ∀ r : Fin N → PosWords m (D + 1),
      (∏ i : Fin N, c (σ i) (r i)) = coeffHist (golodHist σ r) := fun r ↦ by
    calc ∏ i : Fin N, c (σ i) (r i)
        = ∏ p ∈ Finset.univ, ∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ (σ i, r i) = p),
            c (σ i) (r i) :=
          (Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      _ = ∏ p ∈ Finset.univ, ∏ _i ∈ Finset.univ.filter (fun i : Fin N ↦ (σ i, r i) = p),
            c p.1 p.2 := Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i hi ↦ by
            rw [← (Finset.mem_filter.mp hi).2]
      _ = coeffHist (golodHist σ r) :=
          Finset.prod_congr rfl fun p _ ↦ by rw [Finset.prod_const]; rfl
  have hZ_group : Z = ∑ μ : HistType m (D + 1) N, coeffHist μ •
      ∑ r ∈ Finset.univ.filter (fun r : Fin N → PosWords m (D + 1) ↦ golodHist σ r = μ),
        (List.ofFn (fun i : Fin N ↦ FreeAlgebra.basisFreeMonoid k (Fin m) (r i).1)).prod := by
    rw [hZ_exp, ← Finset.sum_fiberwise_of_maps_to (g := golodHist σ)
      (t := (Finset.univ : Finset (HistType m (D + 1) N))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [hcoeff_eq r, (Finset.mem_filter.mp hr).2]
  have hZ_mem : Z ∈ golodIdeal k m := by
    rw [golodIdeal, FreeAlgebra.mem_homogRelIdeal_iff_forall_proj_mem
      (fun idx ↦ golodRel_mem_grade idx)]
    intro j; by_cases hj : N ≤ j ∧ j ≤ (D + 1) * N
    · rw [hZ_group, map_sum]; refine sum_mem fun μ _ ↦ ?_; rw [map_smul, Algebra.smul_def]
      exact TwoSidedIdeal.mul_mem_left _ _ _
        (TwoSidedIdeal.subset_span ⟨⟨hm, D, σ, μ, j, hj.1, hj.2⟩, rfl⟩)
    · rw [hZ_exp, map_sum]; refine sum_mem fun r _ ↦ ?_
      have hdeg1 : N ≤ ∑ i : Fin N, (r i).1.toList.length := by
        simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (r i).2.1
      have hdeg2 : ∑ i : Fin N, (r i).1.toList.length ≤ (D + 1) * N := by
        simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (r i).2.2
      have hne : ∑ i : Fin N, (r i).1.toList.length ≠ j := fun h ↦ hj ⟨h ▸ hdeg1, h ▸ hdeg2⟩
      rw [map_smul, FreeAlgebra.proj_eq_zero_of_mem_grade_ne k m
        (basisFreeMonoid_list_prod_mem_grade (fun i ↦ (r i).1)) hne, smul_zero]
      exact TwoSidedIdeal.zero_mem _
  exact toQuot_injective (by
    rw [hmk_prod, map_zero]; exact (TwoSidedIdeal.Quotient.eq_zero_iff_mem).mpr hZ_mem)

/-- Every finite subset of `GolodAlgebra k m` of cardinality at most `m - 1` is nilpotent whenever
`2 ≤ m`. -/
theorem isNilpotentSet_of_ncard_le {k : Type u} [Field k] {m : ℕ} (hm : 2 ≤ m)
    {H : Set (GolodAlgebra k m)} (hfin : H.Finite) (hcard : H.ncard ≤ m - 1) :
    IsNilpotentSet H := by
  classical
  by_cases hemp : H = ∅
  · exact hemp ▸ isNilpotentSet_empty
  · obtain ⟨x₀, _⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    let s : Finset (GolodAlgebra k m) := hfin.toFinset
    have hs_card : s.card ≤ m - 1 := by rwa [← Set.ncard_eq_toFinset_card H hfin]
    let e := s.equivFin
    let u : Fin (m - 1) → GolodAlgebra k m := fun i ↦
      if hi : i.1 < s.card then (e.symm ⟨i.1, hi⟩).1 else x₀
    exact (isNilpotentSet_range hm u).mono fun y hy ↦ by
      let j := e ⟨y, hfin.mem_toFinset.mpr hy⟩
      exact ⟨⟨j.1, lt_of_lt_of_le j.2 hs_card⟩, by simp [u, j.2, j]⟩

/-- The power submodules of `GolodAlgebra k m` have trivial intersection:
`⨅ n : ℕ, powSubmodule k (GolodAlgebra k m) (n + 1) = ⊥`. -/
theorem iInf_powSubmodule_succ {k : Type u} [Field k] {m : ℕ} :
    (⨅ n : ℕ, powSubmodule k (GolodAlgebra k m) (n + 1)) = ⊥ := by
  have hproj_word : ∀ (n : ℕ) (b : Fin (n + 1) → FreeAlgebra k (Fin m)),
      (∀ i, FreeAlgebra.proj k m 0 (b i) = 0) →
      ∀ j ≤ n, FreeAlgebra.proj k m j (nonUnitalWordProd n b) = 0 := by
    intro n; induction n with
    | zero => intro b hb j hj; rw [Nat.le_zero.mp hj, nonUnitalWordProd_zero]; exact hb 0
    | succ n ih =>
      intro b hb j hj; rw [nonUnitalWordProd_succ, FreeAlgebra.proj_mul_eq_sum]
      refine Finset.sum_eq_zero fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
      by_cases hp2 : p.2 = 0
      · rw [hp2, hb (Fin.last (n + 1)), mul_zero]
      · rw [ih (fun i ↦ b i.castSucc) (fun i ↦ hb i.castSucc) p.1 (by omega), zero_mul]
  have hpow_lift : ∀ (N : ℕ) (z : GolodAlgebra k m),
      z ∈ powSubmodule k (GolodAlgebra k m) (N + 1) →
      ∃ u : FreeAlgebra k (Fin m), TwoSidedIdeal.Quotient.mk (golodIdeal k m) u = z.val ∧
        ∀ j ≤ N, FreeAlgebra.proj k m j u = 0 := by
    intro N z hz; rw [powSubmodule_def] at hz
    refine Submodule.span_induction (p := fun z _ ↦ ∃ u : FreeAlgebra k (Fin m),
      TwoSidedIdeal.Quotient.mk (golodIdeal k m) u = z.val ∧
      ∀ j ≤ N, FreeAlgebra.proj k m j u = 0) ?_ ⟨0, map_zero _, fun _ _ ↦ map_zero _⟩ ?_ ?_ hz
    · rintro _ ⟨f, rfl⟩
      choose b hb_mk hb_proj using fun i : Fin (N + 1) ↦ exists_lift_proj_zero (f i)
      refine ⟨nonUnitalWordProd N b, ?_, hproj_word N b hb_proj⟩
      rw [nonUnitalWordProd_map (TwoSidedIdeal.Quotient.mk (golodIdeal k m)),
        show (nonUnitalWordProd N f).val = toQuot (nonUnitalWordProd N f) from rfl,
        nonUnitalWordProd_map toQuot]
      exact congrArg (nonUnitalWordProd N) (funext hb_mk)
    · rintro _ _ _ _ ⟨u₁, hu₁, hp₁⟩ ⟨u₂, hu₂, hp₂⟩
      exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂]; rfl,
        fun j hj ↦ by rw [map_add, hp₁ j hj, hp₂ j hj, add_zero]⟩
    · rintro c _ _ ⟨u, hu, hp⟩
      exact ⟨c • u, by rw [mk_smul_quot, hu]; rfl,
        fun j hj ↦ by rw [map_smul, hp j hj, smul_zero]⟩
  rw [eq_bot_iff]; intro y hy; rw [Submodule.mem_iInf] at hy
  obtain ⟨a, ha_eq, _⟩ := exists_lift_proj_zero y
  obtain ⟨N, hdeg, _⟩ := FreeAlgebra.exists_deg_bound_and_sum_proj k m a
  obtain ⟨u, hu_eq, hu_proj⟩ := hpow_lift N y (hy N)
  have hsub_mem : a - u ∈ golodIdeal k m := by
    rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem, map_sub, ha_eq, hu_eq, sub_self]
  have ha_mem : a ∈ golodIdeal k m := by
    rw [golodIdeal, FreeAlgebra.mem_homogRelIdeal_iff_forall_proj_mem
      (fun idx ↦ golodRel_mem_grade idx)]
    intro j; by_cases hj : j ≤ N
    · have hproj_sub := FreeAlgebra.proj_mem_span_of_homog
        (fun idx ↦ golodRel_mem_grade idx) hsub_mem j
      rwa [map_sub, hu_proj j hj, sub_zero] at hproj_sub
    · rw [hdeg j (by omega)]; exact TwoSidedIdeal.zero_mem _
  rw [Submodule.mem_bot]
  exact toQuot_injective (by
    rw [map_zero, show toQuot y = y.val from rfl, ← ha_eq]
    exact (TwoSidedIdeal.Quotient.eq_zero_iff_mem).mpr ha_mem)

end NilpotencyCounterexample

end GolodAlgebra

/-- **Golod's counterexample to the Kurosh problem**: over any field `k` and for every integer
`m ≥ 2`, there exists an `m`-generated infinite-dimensional non-unital associative `k`-algebra `A`
of dimension `ℵ₀` in which every finite subset of cardinality at most `m - 1` is nilpotent (and
in particular generates a nilpotent subalgebra), and whose power submodules have trivial
intersection. -/
theorem exists_kuroshCounterexample (k : Type u) [Field k] {m : ℕ} (hm : 2 ≤ m) :
    ∃ (A : Type u) (_ : NonUnitalRing A) (_ : Module k A) (_ : SMulCommClass k A A)
      (_ : IsScalarTower k A A) (g : Fin m → A),
      NonUnitalAlgebra.adjoin k (Set.range g) = ⊤ ∧
      ¬ FiniteDimensional k A ∧
      Module.rank k A = Cardinal.aleph0 ∧
      (∀ (H : Set A), H.Finite → H.ncard ≤ m - 1 → IsNilpotentSet H) ∧
      (⨅ n : ℕ, powSubmodule k A (n + 1)) = ⊥ :=
  ⟨GolodAlgebra k m, inferInstance, inferInstance, inferInstance, inferInstance,
    GolodAlgebra.gen,
    GolodAlgebra.adjoin_range_gen,
    GolodAlgebra.not_finiteDimensional hm,
    GolodAlgebra.rank_eq_aleph0 hm,
    fun _ hfin hcard ↦ GolodAlgebra.isNilpotentSet_of_ncard_le hm hfin hcard,
    GolodAlgebra.iInf_powSubmodule_succ⟩

end GolodCounterexample

end PaperLib
