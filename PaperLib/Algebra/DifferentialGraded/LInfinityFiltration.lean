module

public import PaperLib.Algebra.DifferentialGraded.LInfinity
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Weak Filtrations, Inverse-Limit Series, and Maurer--Cartan Curvature

This module equips shifted $L_\infty[1]$-algebras with weak filtrations (Getzler 2009),
convergent inverse-limit series, Maurer--Cartan curvature and Maurer--Cartan elements, together
with the homogeneous components and Koszul symmetry of Getzler's twisted operations.

## Main declarations

* `LInfinity.invLimSubmodule`, `LInfinity.toInvLim`, `LInfinity.WeakFiltration`,
  `LInfinity.WeakFiltration.ofEventuallyBot`.
* `LInfinity.WeakFiltration.evalSeries`, `LInfinity.WeakFiltration.evalSeries_sub_sum_mem`,
  `LInfinity.WeakFiltration.evalSeries_eq_sum_of_eventually_zero`, `LInfinity.evalSeries_add`,
  `LInfinity.evalSeries_smul`, `LInfinity.evalSeries_mem_fil`.
* `LInfinity.WeakFiltration.maurerCartanCurvature`, `LInfinity.WeakFiltration.IsMaurerCartan`.
* `LInfinity.thetaPrefix`, `LInfinity.twistHomOp`, `LInfinity.twistOp`, `LInfinity.twist_symm`,
  `LInfinity.twistHomOp_sub_sum_mem`.
-/

public section

open scoped BigOperators DirectSum

namespace LInfinity

universe u v w

section WeakFiltration

variable {R : Type u} [CommRing R] {L : ℤ → Type v}
  [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]

/-- Inverse-limit $R$-submodule of coherent quotient sequences in $\prod_n L_i / F_{n+1} L_i$. -/
def invLimSubmodule (fil : ℕ → ∀ i : ℤ, Submodule R (L i))
    (hant : ∀ i : ℤ, Antitone (fun n : ℕ ↦ fil (n + 1) i)) (i : ℤ) :
    Submodule R (∀ n : ℕ, L i ⧸ fil (n + 1) i) where
  carrier := { s | ∀ n : ℕ, Submodule.factor (hant i (Nat.le_succ n)) (s (n + 1)) = s n }
  zero_mem' _ := map_zero _
  add_mem' ha hb n := by rw [Pi.add_apply, map_add, ha n, hb n, Pi.add_apply]
  smul_mem' c _ ha n := by rw [Pi.smul_apply, map_smul, ha n, Pi.smul_apply]

/-- Canonical $R$-linear completion map $L_i \to \varprojlim_n L_i / F_{n+1} L_i$. -/
def toInvLim (fil : ℕ → ∀ i : ℤ, Submodule R (L i))
    (hant : ∀ i : ℤ, Antitone (fun n : ℕ ↦ fil (n + 1) i)) (i : ℤ) :
    L i →ₗ[R] invLimSubmodule fil hant i where
  toFun x := ⟨fun _ ↦ Submodule.Quotient.mk x, fun _ ↦ rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A **weak filtration** of index $N$ on an $L_\infty[1]$-algebra `A`. -/
structure WeakFiltration (A : Algebra R L) where
  /-- Descending filtration pieces $F_n L_i \le L_i$ (indexed from $n = 1$). -/
  fil : ℕ → ∀ i : ℤ, Submodule R (L i)
  /-- Exhaustiveness $F_1 L_i = \top$. -/
  fil_one : ∀ i : ℤ, fil 1 i = ⊤
  /-- Monotonicity $F_{n+2} L_i \le F_{n+1} L_i$ for all $n \in \mathbb{N}$. -/
  antitone_succ : ∀ i : ℤ, Antitone (fun n : ℕ ↦ fil (n + 1) i)
  /-- Threshold arity $N$ above which $l_k$ lands in $F_k L$. -/
  index : ℕ
  /-- Completeness and separatedness: `toInvLim` is bijective in every degree $i \in \mathbb{Z}$. -/
  complete : ∀ i : ℤ, Function.Bijective (toInvLim fil antitone_succ i)
  /-- High-arity filtration bound: for $k \ge \mathrm{index}$, $l_k$ maps into $F_k L$. -/
  op_mem_fil : ∀ ⦃k : ℕ⦄, index ≤ k → ∀ (d : Fin k → ℤ) (x : ∀ r, L (d r)) (m : ℤ),
    (A.op k (fun r ↦ DirectSum.of L (d r) (x r))) m ∈ fil k m
  /-- Slotwise filtration continuity of $l_k$ with respect to $F_\bullet L$. -/
  op_continuous : ∀ (k : ℕ) (d : Fin k → ℤ) (x : ∀ r, L (d r)) (r : Fin k) (m : ℤ) (n : ℕ),
    ∃ M : ℕ, ∀ v ∈ fil (M + 1) (d r),
      (A.op k (Function.update (fun s ↦ DirectSum.of L (d s) (x s)) r
        (DirectSum.of L (d r) v))) m ∈ fil (n + 1) m

/-- Bounded/discrete-degree constructor for `WeakFiltration`. -/
def WeakFiltration.ofEventuallyBot {A : Algebra R L}
    (fil : ℕ → ∀ i : ℤ, Submodule R (L i)) (fil_one : ∀ i : ℤ, fil 1 i = ⊤)
    (antitone_succ : ∀ i : ℤ, Antitone (fun n : ℕ ↦ fil (n + 1) i))
    (eventually_bot : ∀ i : ℤ, ∃ M : ℕ, ∀ n ≥ M, fil (n + 1) i = ⊥) (index : ℕ)
    (op_mem_fil : ∀ ⦃k : ℕ⦄, index ≤ k → ∀ (d : Fin k → ℤ) (x : ∀ r, L (d r)) (m : ℤ),
      (A.op k (fun r ↦ DirectSum.of L (d r) (x r))) m ∈ fil k m) : WeakFiltration A where
  fil := fil
  fil_one := fil_one
  antitone_succ := antitone_succ
  index := index
  complete i := by
    obtain ⟨M, hM⟩ := eventually_bot i
    refine ⟨fun x y hxy ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · have hmem := (Submodule.Quotient.eq (fil (M + 1) i)).mp
        (congrFun (congrArg Subtype.val hxy) M)
      rw [hM M le_rfl, Submodule.mem_bot] at hmem; exact sub_eq_zero.mp hmem
    · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (fil (M + 1) i) (s M)
      refine ⟨x, Subtype.ext (funext fun n ↦ ?_)⟩
      change Submodule.Quotient.mk x = s n
      have hfac : ∀ {a b : ℕ} (hab : a ≤ b),
          Submodule.factor (antitone_succ i hab) (s b) = s a := fun hab ↦ by
        induction hab with
        | refl => simp
        | @step m _ ih =>
          obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (fil (m + 2) i) (s (m + 1))
          rw [← ih, ← hs m, ← hz]; rfl
      rcases le_or_gt n M with hnM | hMn
      · rw [← hfac hnM, ← hx]; rfl
      · obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective (fil (n + 1) i) (s n)
        have heq : (Submodule.Quotient.mk y : L i ⧸ fil (M + 1) i) = Submodule.Quotient.mk x := by
          change Submodule.factor (antitone_succ i hMn.le) (Submodule.Quotient.mk y) = _
          rw [hy, hfac hMn.le, hx]
        have hmem := (Submodule.Quotient.eq (fil (M + 1) i)).mp heq.symm
        rw [hM M le_rfl, Submodule.mem_bot] at hmem; rw [sub_eq_zero.mp hmem, hy]
  op_mem_fil := op_mem_fil
  op_continuous k d _ r _ _ := by
    obtain ⟨M, hM⟩ := eventually_bot (d r)
    refine ⟨M, fun v hv ↦ ?_⟩
    rw [hM M le_rfl, Submodule.mem_bot] at hv; subst hv
    rw [MultilinearMap.map_coord_zero _ r (by simp)]; simp

theorem WeakFiltration.fil_le_of_le {A : Algebra R L} (F : WeakFiltration A)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (i : ℤ) : F.fil b i ≤ F.fil a i := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  exact F.antitone_succ i (by omega)

theorem WeakFiltration.ext_mod_fil {A : Algebra R L} (F : WeakFiltration A)
    {i : ℤ} {x y : L i} (h : ∀ n : ℕ, x - y ∈ F.fil (n + 1) i) : x = y :=
  (F.complete i).1 <| Subtype.ext <| funext fun n ↦ (Submodule.Quotient.eq _).mpr (h n)

private lemma range_sum_sub_mem {M : Type*} [AddCommGroup M] [Module R M] (P : Submodule R M)
    (term : ℕ → M) {B K : ℕ} (hB : ∀ k ≥ B, term k ∈ P) (hBK : B ≤ K) :
    (∑ k ∈ Finset.range K, term k) - ∑ k ∈ Finset.range B, term k ∈ P := by
  rw [← Nat.add_sub_of_le hBK, Finset.sum_range_add, add_sub_cancel_left]
  exact Submodule.sum_mem P fun j _ ↦ hB (B + j) (Nat.le_add_right B j)

/-- Inverse-limit series sum $\sum_{k=0}^\infty t_k \in L_i$. -/
noncomputable def WeakFiltration.evalSeries {A : Algebra R L} (F : WeakFiltration A) (i : ℤ)
    (term : ℕ → L i) (hterm : ∀ n : ℕ, ∃ B : ℕ, ∀ k ≥ B, term k ∈ F.fil (n + 1) i) : L i :=
  let S : ℕ → L i := fun M ↦ ∑ k ∈ Finset.range M, term k
  (LinearEquiv.ofBijective (toInvLim F.fil F.antitone_succ i) (F.complete i)).symm
    ⟨fun n ↦ Submodule.Quotient.mk (S (Classical.choose (hterm n))), fun n ↦ by
      let B₁ := Classical.choose (hterm n); let B₂ := Classical.choose (hterm (n + 1))
      have h2 : (Submodule.Quotient.mk (S B₂) : L i ⧸ F.fil (n + 2) i) =
          Submodule.Quotient.mk (S (max B₁ B₂)) :=
        ((Submodule.Quotient.eq _).mpr (range_sum_sub_mem _ term
          (Classical.choose_spec (hterm (n + 1))) (le_max_right B₁ B₂))).symm
      exact (congrArg (Submodule.factor _) h2).trans <| (Submodule.Quotient.eq _).mpr
        (range_sum_sub_mem _ term (Classical.choose_spec (hterm n)) (le_max_left B₁ B₂))⟩

theorem WeakFiltration.evalSeries_sub_sum_mem {A : Algebra R L} (F : WeakFiltration A) (i : ℤ)
    (term : ℕ → L i) (hterm : ∀ n : ℕ, ∃ B : ℕ, ∀ k ≥ B, term k ∈ F.fil (n + 1) i)
    (n M : ℕ) (hM : ∀ k ≥ M, term k ∈ F.fil (n + 1) i) :
    F.evalSeries i term hterm - ∑ k ∈ Finset.range M, term k ∈ F.fil (n + 1) i := by
  let e := LinearEquiv.ofBijective (toInvLim F.fil F.antitone_succ i) (F.complete i)
  let B := Classical.choose (hterm n)
  have he : (Submodule.Quotient.mk (F.evalSeries i term hterm) : L i ⧸ F.fil (n + 1) i) =
      Submodule.Quotient.mk (∑ k ∈ Finset.range B, term k) :=
    congrFun (congrArg Subtype.val (e.apply_symm_apply _)) n
  have h1 := (Submodule.Quotient.eq (F.fil (n + 1) i)).mp he
  have hKM := range_sum_sub_mem (F.fil (n + 1) i) term hM (le_max_left M B)
  have hKB := range_sum_sub_mem (F.fil (n + 1) i) term (Classical.choose_spec (hterm n))
    (le_max_right M B)
  have heq : F.evalSeries i term hterm - ∑ k ∈ Finset.range M, term k =
      (F.evalSeries i term hterm - ∑ k ∈ Finset.range B, term k) +
      ((∑ k ∈ Finset.range (max M B), term k) - ∑ k ∈ Finset.range M, term k) -
      ((∑ k ∈ Finset.range (max M B), term k) - ∑ k ∈ Finset.range B, term k) := by abel
  rw [heq]; exact sub_mem (add_mem h1 hKM) hKB

theorem WeakFiltration.evalSeries_eq_sum_of_eventually_zero {A : Algebra R L}
    (F : WeakFiltration A) (i : ℤ) (term : ℕ → L i)
    (hterm : ∀ n : ℕ, ∃ B : ℕ, ∀ k ≥ B, term k ∈ F.fil (n + 1) i)
    (M : ℕ) (hz : ∀ k ≥ M, term k = 0) :
    F.evalSeries i term hterm = ∑ k ∈ Finset.range M, term k :=
  F.ext_mod_fil fun n ↦ F.evalSeries_sub_sum_mem i term hterm n M fun k hk ↦ by simp [hz k hk]

/-- Additivity of `WeakFiltration.evalSeries` on convergent term sequences. -/
theorem evalSeries_add {A : Algebra R L} (F : WeakFiltration A) (i : ℤ)
    (t₁ t₂ : ℕ → L i) (h₁ h₂ h₁₂) :
    F.evalSeries i (fun k ↦ t₁ k + t₂ k) h₁₂ = F.evalSeries i t₁ h₁ + F.evalSeries i t₂ h₂ := by
  refine F.ext_mod_fil fun n ↦ ?_
  obtain ⟨B₁, hB₁⟩ := h₁ n; obtain ⟨B₂, hB₂⟩ := h₂ n; let B := max B₁ B₂
  have m₁ := F.evalSeries_sub_sum_mem i t₁ h₁ n B fun k hk ↦ hB₁ k (le_of_max_le_left hk)
  have m₂ := F.evalSeries_sub_sum_mem i t₂ h₂ n B fun k hk ↦ hB₂ k (le_of_max_le_right hk)
  have m₁₂ := F.evalSeries_sub_sum_mem i _ h₁₂ n B fun k hk ↦
    add_mem (hB₁ k (le_of_max_le_left hk)) (hB₂ k (le_of_max_le_right hk))
  have heq : F.evalSeries i (fun k ↦ t₁ k + t₂ k) h₁₂ -
        (F.evalSeries i t₁ h₁ + F.evalSeries i t₂ h₂) =
      (F.evalSeries i (fun k ↦ t₁ k + t₂ k) h₁₂ - ∑ k ∈ Finset.range B, (t₁ k + t₂ k)) -
      ((F.evalSeries i t₁ h₁ - ∑ k ∈ Finset.range B, t₁ k) +
        (F.evalSeries i t₂ h₂ - ∑ k ∈ Finset.range B, t₂ k)) := by
    rw [Finset.sum_add_distrib]; abel
  rw [heq]; exact sub_mem m₁₂ (add_mem m₁ m₂)

/-- Scalar homogeneity of `WeakFiltration.evalSeries` on convergent term sequences. -/
theorem evalSeries_smul {A : Algebra R L} (F : WeakFiltration A) (i : ℤ)
    (c : R) (t : ℕ → L i) (ht hct) :
    F.evalSeries i (fun k ↦ c • t k) hct = c • F.evalSeries i t ht := by
  refine F.ext_mod_fil fun n ↦ ?_
  obtain ⟨B, hB⟩ := ht n
  have m₁ := F.evalSeries_sub_sum_mem i t ht n B hB
  have m₂ := F.evalSeries_sub_sum_mem i _ hct n B fun k hk ↦ Submodule.smul_mem _ c (hB k hk)
  have heq : F.evalSeries i (fun k ↦ c • t k) hct - c • F.evalSeries i t ht =
      (F.evalSeries i (fun k ↦ c • t k) hct - ∑ k ∈ Finset.range B, c • t k) -
      c • (F.evalSeries i t ht - ∑ k ∈ Finset.range B, t k) := by
    rw [← Finset.smul_sum, smul_sub]; abel
  rw [heq]; exact sub_mem m₂ (Submodule.smul_mem _ c m₁)


/-- A convergent series whose terms all lie in $F_{m+1} L_i$ converges in $F_{m+1} L_i$. -/
theorem evalSeries_mem_fil {A : Algebra R L} (F : WeakFiltration A) (i : ℤ)
    (term : ℕ → L i) (hterm : ∀ n : ℕ, ∃ B : ℕ, ∀ k ≥ B, term k ∈ F.fil (n + 1) i)
    (m : ℕ) (hm : ∀ k : ℕ, term k ∈ F.fil (m + 1) i) :
    F.evalSeries i term hterm ∈ F.fil (m + 1) i := by
  let B := Classical.choose (hterm m)
  have h1 := F.evalSeries_sub_sum_mem i term hterm m B (Classical.choose_spec (hterm m))
  have h2 : (∑ k ∈ Finset.range B, term k) ∈ F.fil (m + 1) i := Submodule.sum_mem _ fun k _ ↦ hm k
  have h3 := add_mem h1 h2
  rwa [sub_add_cancel] at h3

/-- The **Maurer--Cartan curvature** $\mathcal{MC}(\theta) = \sum_{k \ge 1} \frac{1}{k!}
l_k(\theta, \dots, \theta) \in L_1$ of $\theta \in L_0$. -/
noncomputable def WeakFiltration.maurerCartanCurvature [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) : L 1 :=
  F.evalSeries 1
    (fun k ↦ algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (A.op k (fun _ ↦ DirectSum.of L 0 θ)) 1)
    fun n ↦ ⟨max F.index (n + 1), fun _ hk ↦ Submodule.smul_mem _ _ <|
      F.fil_le_of_le (Nat.succ_pos n) (le_of_max_le_right hk) 1 <|
        F.op_mem_fil (le_of_max_le_left hk) (fun _ ↦ 0) (fun _ ↦ θ) 1⟩

theorem WeakFiltration.maurerCartanCurvature_def [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) :
    F.maurerCartanCurvature θ = F.evalSeries 1
      (fun k ↦ algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (A.op k (fun _ ↦ DirectSum.of L 0 θ)) 1)
      fun n ↦ ⟨max F.index (n + 1), fun _ hk ↦ Submodule.smul_mem _ _ <|
        F.fil_le_of_le (Nat.succ_pos n) (le_of_max_le_right hk) 1 <|
          F.op_mem_fil (le_of_max_le_left hk) (fun _ ↦ 0) (fun _ ↦ θ) 1⟩ := by rfl

theorem WeakFiltration.maurerCartanCurvature_eq_sum_of_eventually_zero [_root_.Algebra ℚ R]
    {A : Algebra R L} (F : WeakFiltration A) (θ : L 0) (K : ℕ)
    (hz : ∀ k > K, A.op k (fun _ ↦ DirectSum.of L 0 θ) = 0) :
    F.maurerCartanCurvature θ = ∑ k ∈ Finset.Icc 1 K,
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (A.op k (fun _ ↦ DirectSum.of L 0 θ)) 1 := by
  rw [WeakFiltration.maurerCartanCurvature,
    F.evalSeries_eq_sum_of_eventually_zero _ _ _ (K + 1) fun k hk ↦ by simp [hz k (by omega)]]
  have hrange : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), A.op_zero]; simp

/-- A degree-$0$ element $\theta \in L_0$ is a **Maurer--Cartan element** of `(A, F)`. -/
def WeakFiltration.IsMaurerCartan [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) : Prop :=
  F.maurerCartanCurvature θ = 0

theorem WeakFiltration.isMaurerCartan_def [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) :
    F.IsMaurerCartan θ = (F.maurerCartanCurvature θ = 0) := by rfl

@[simp]
theorem WeakFiltration.isMaurerCartan_iff [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) :
    F.IsMaurerCartan θ ↔ F.maurerCartanCurvature θ = 0 := by rw [isMaurerCartan_def]

theorem WeakFiltration.isMaurerCartan_zero [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) : F.IsMaurerCartan 0 := by
  rw [WeakFiltration.isMaurerCartan_iff,
    F.maurerCartanCurvature_eq_sum_of_eventually_zero 0 0 fun k hk ↦ ?_]
  · simp
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact MultilinearMap.map_coord_zero _ (0 : Fin (k' + 1)) (by simp)


/-- Prefixing $a$ copies of $\theta \in L_0$ before a $k$-tuple of graded inputs. -/
def thetaPrefix (θ : L 0) {k : ℕ} (a : ℕ) (z : Fin k → ⨁ i : ℤ, L i) :
    Fin (a + k) → ⨁ i : ℤ, L i :=
  Fin.addCases (fun _ ↦ DirectSum.of L 0 θ) z

theorem thetaPrefix_def (θ : L 0) {k : ℕ} (a : ℕ) (z : Fin k → ⨁ i : ℤ, L i) :
    thetaPrefix θ a z = Fin.addCases (fun _ ↦ DirectSum.of L 0 θ) z := by rfl

@[simp]
theorem thetaPrefix_castAdd (θ : L 0) {k : ℕ} (a : ℕ) (z : Fin k → ⨁ i : ℤ, L i)
    (i : Fin a) : thetaPrefix θ a z (Fin.castAdd k i) = DirectSum.of L 0 θ :=
  Fin.addCases_left i

@[simp]
theorem thetaPrefix_natAdd (θ : L 0) {k : ℕ} (a : ℕ) (z : Fin k → ⨁ i : ℤ, L i)
    (r : Fin k) : thetaPrefix θ a z (Fin.natAdd a r) = z r :=
  Fin.addCases_right r

/-- Updating a non-prefix slot commutes with `thetaPrefix`. -/
theorem thetaPrefix_update (θ : L 0) {k : ℕ} [DecidableEq (Fin k)] (a : ℕ)
    (z : Fin k → ⨁ i : ℤ, L i) (r : Fin k) (v : ⨁ i : ℤ, L i) :
    thetaPrefix θ a (Function.update z r v) =
      Function.update (thetaPrefix θ a z) (Fin.natAdd a r) v := by
  ext u; refine Fin.addCases (fun i ↦ ?_) (fun s ↦ ?_) u
  · have hne : Fin.castAdd k i ≠ Fin.natAdd a r := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    simp [thetaPrefix, Function.update_of_ne hne]
  · by_cases hsr : s = r
    · subst hsr; simp [thetaPrefix]
    · simp [thetaPrefix, Function.update_of_ne hsr, Function.update_of_ne
        (show Fin.natAdd a s ≠ Fin.natAdd a r from fun h ↦ hsr <|
          Fin.ext (by simpa using congrArg Fin.val h))]

/-- Filtration membership for $\theta$-prefixed operations $l_{a+k}(\theta, \dots, \theta, x)$. -/
theorem thetaPrefix_mem_fil [_root_.Algebra ℚ R] {A : Algebra R L} (F : WeakFiltration A)
    (θ : L 0) {k : ℕ} (a : ℕ) (d : Fin k → ℤ) (x : ∀ r, L (d r)) (m : ℤ) {n : ℕ}
    (ha : max F.index (n + 1) ≤ a + k) :
    algebraMap ℚ R (a.factorial : ℚ)⁻¹ • (A.op (a + k)
      (thetaPrefix θ a (fun r ↦ DirectSum.of L (d r) (x r)))) m ∈ F.fil (n + 1) m := by
  let dx : Fin (a + k) → Σ i : ℤ, L i := Fin.addCases (fun _ ↦ ⟨0, θ⟩) (fun r ↦ ⟨d r, x r⟩)
  have hdxL : ∀ i : Fin a, dx (Fin.castAdd k i) = ⟨0, θ⟩ := Fin.addCases_left
  have hdxR : ∀ r : Fin k, dx (Fin.natAdd a r) = ⟨d r, x r⟩ := Fin.addCases_right
  have harg : thetaPrefix θ a (fun r ↦ DirectSum.of L (d r) (x r)) =
      fun u ↦ DirectSum.of L (dx u).1 (dx u).2 := by
    funext u; refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) u
    · rw [thetaPrefix, Fin.addCases_left, hdxL i]
    · rw [thetaPrefix, Fin.addCases_right, hdxR r]
  rw [harg]
  exact Submodule.smul_mem _ _ <| F.fil_le_of_le (Nat.succ_pos n) (le_of_max_le_right ha) m <|
    F.op_mem_fil (le_of_max_le_left ha) _ _ m

/-- Homogeneous degree-$1$-shifted component of Getzler's twisted $k$-ary operation. -/
noncomputable def twistHomOp [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) :
    ∀ (k : ℕ) (d : Fin k → ℤ),
      MultilinearMap (RingHom.id R) (fun r : Fin k ↦ L (d r)) (L ((∑ r, d r) + 1))
  | 0, _ => 0
  | k + 1, d =>
    { toFun := fun x ↦ F.evalSeries ((∑ r, d r) + 1)
        (fun a ↦ algebraMap ℚ R (a.factorial : ℚ)⁻¹ • (A.op (a + (k + 1))
          (thetaPrefix θ a (fun r ↦ DirectSum.of L (d r) (x r)))) ((∑ r, d r) + 1))
        fun n ↦ ⟨max F.index (n + 1), fun a ha ↦ thetaPrefix_mem_fil F θ a d x _ (by omega)⟩
      map_update_add' := fun x r y₁ y₂ ↦ by
        rw [← evalSeries_add (h₁₂ := fun n ↦ ⟨max F.index (n + 1), fun a ha ↦
          add_mem (thetaPrefix_mem_fil F θ a d _ _ (by omega))
            (thetaPrefix_mem_fil F θ a d _ _ (by omega))⟩)]; congr 1; ext a
        have hupd : ∀ y : L (d r), (fun s ↦ DirectSum.of L (d s) (Function.update x r y s)) =
            Function.update (fun s ↦ DirectSum.of L (d s) (x s)) r (DirectSum.of L (d r) y) :=
          fun y ↦ funext fun s ↦ by by_cases h : s = r <;> [subst h; skip] <;> simp [*]
        rw [hupd (y₁ + y₂), hupd y₁, hupd y₂, thetaPrefix_update, thetaPrefix_update,
          thetaPrefix_update, (DirectSum.of L (d r)).map_add, MultilinearMap.map_update_add,
          DirectSum.add_apply, smul_add]
      map_update_smul' := fun x r c y ↦ by
        rw [RingHom.id_apply, ← evalSeries_smul (hct := fun n ↦ ⟨max F.index (n + 1), fun a ha ↦
          Submodule.smul_mem _ c (thetaPrefix_mem_fil F θ a d _ _ (by omega))⟩)]; congr 1; ext a
        have hupd : ∀ v : L (d r), (fun s ↦ DirectSum.of L (d s) (Function.update x r v s)) =
            Function.update (fun s ↦ DirectSum.of L (d s) (x s)) r (DirectSum.of L (d r) v) :=
          fun v ↦ funext fun s ↦ by by_cases h : s = r <;> [subst h; skip] <;> simp [*]
        have hsm : DirectSum.of L (d r) (c • y) = c • DirectSum.of L (d r) y := by
          rw [← DirectSum.lof_eq_of R ℤ L (d r), map_smul, DirectSum.lof_eq_of]
        rw [hupd (c • y), hupd y, thetaPrefix_update, thetaPrefix_update, hsm,
          MultilinearMap.map_update_smul, RingHom.id_apply, DirectSum.smul_apply, smul_comm] }

@[simp]
theorem twistHomOp_zero [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) (d : Fin 0 → ℤ) : twistHomOp F θ 0 d = 0 := by rfl

theorem twistHomOp_succ_apply [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) (k : ℕ) (d : Fin (k + 1) → ℤ) (x : ∀ r, L (d r)) :
    twistHomOp F θ (k + 1) d x = F.evalSeries ((∑ r, d r) + 1)
      (fun a ↦ algebraMap ℚ R (a.factorial : ℚ)⁻¹ • (A.op (a + (k + 1))
        (thetaPrefix θ a (fun r ↦ DirectSum.of L (d r) (x r)))) ((∑ r, d r) + 1))
      fun n ↦ ⟨max F.index (n + 1), fun a ha ↦ thetaPrefix_mem_fil F θ a d x _ (by omega)⟩ := by rfl

/-- Getzler's twisted $k$-ary multilinear operation $l_k^\theta$ on `⨁ i : ℤ, L i`. -/
noncomputable def twistOp [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) (k : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ ⨁ i : ℤ, L i) (⨁ i : ℤ, L i) :=
  liftMultilinear fun d ↦
    (DirectSum.lof R ℤ L ((∑ r, d r) + 1)).compMultilinearMap (twistHomOp F θ k d)

theorem twistOp_def [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) (k : ℕ) :
    twistOp F θ k = liftMultilinear fun d ↦
      (DirectSum.lof R ℤ L ((∑ r, d r) + 1)).compMultilinearMap (twistHomOp F θ k d) := by rfl

@[simp]
theorem twistOp_zero [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) : twistOp F θ 0 = 0 :=
  multilinearMap_ext_of fun d _ ↦ by simp [twistOp_def]

@[simp]
theorem twistOp_of [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) {k : ℕ} (d : Fin k → ℤ) (x : ∀ r, L (d r)) :
    twistOp F θ k (fun r ↦ DirectSum.of L (d r) (x r)) =
      DirectSum.of L ((∑ r, d r) + 1) (twistHomOp F θ k d x) := by
  simp [twistOp_def, DirectSum.lof_eq_of]

/-- Graded Koszul symmetry of `twistHomOp`. -/
theorem twist_symm [_root_.Algebra ℚ R] {A : Algebra R L} (F : WeakFiltration A) (θ : L 0)
    (k : ℕ) (d : Fin k → ℤ) (x : ∀ r, L (d r)) (σ : Equiv.Perm (Fin k)) :
    DirectSum.of L ((∑ r, d (σ r)) + 1) (twistHomOp F θ k (d ∘ σ) (fun r ↦ x (σ r))) =
      koszulPermSign d σ • DirectSum.of L ((∑ r, d r) + 1) (twistHomOp F θ k d x) := by
  cases k with
  | zero => simp [twistHomOp]
  | succ k' =>
    have hterm : ∀ a : ℕ,
        A.op (a + (k' + 1)) (thetaPrefix θ a (fun r ↦ DirectSum.of L (d (σ r)) (x (σ r)))) =
          koszulPermSign d σ •
            A.op (a + (k' + 1)) (thetaPrefix θ a (fun r ↦ DirectSum.of L (d r) (x r))) := by
      intro a
      let dx : Fin (a + (k' + 1)) → Σ i : ℤ, L i :=
        Fin.addCases (fun _ ↦ ⟨0, θ⟩) (fun r ↦ ⟨d r, x r⟩)
      have hdxL : ∀ i : Fin a, dx (Fin.castAdd (k' + 1) i) = ⟨0, θ⟩ := Fin.addCases_left
      have hdxR : ∀ r : Fin (k' + 1), dx (Fin.natAdd a r) = ⟨d r, x r⟩ := Fin.addCases_right
      let π : Equiv.Perm (Fin (a + (k' + 1))) :=
        { toFun := Fin.addCases (Fin.castAdd (k' + 1)) (fun r ↦ Fin.natAdd a (σ r))
          invFun := Fin.addCases (Fin.castAdd (k' + 1)) (fun r ↦ Fin.natAdd a (σ.symm r))
          left_inv := fun u ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) u
          right_inv := fun u ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) u }
      have hpL : ∀ i : Fin a, π (Fin.castAdd (k' + 1) i) = Fin.castAdd (k' + 1) i :=
        fun i ↦ by dsimp [π]; rw [Fin.addCases_left]
      have hpR : ∀ r : Fin (k' + 1), π (Fin.natAdd a r) = Fin.natAdd a (σ r) :=
        fun r ↦ by dsimp [π]; rw [Fin.addCases_right]
      have hsign : koszulPermSign (fun u ↦ (dx u).1) π = koszulPermSign d σ := by
        rw [koszulPermSign_def, Fin.prod_univ_add (a := a) (b := k' + 1)]
        have h1 : ∀ i : Fin a, (∏ v : Fin (a + (k' + 1)),
            if Fin.castAdd (k' + 1) i < v ∧ π v < π (Fin.castAdd (k' + 1) i)
            then ((dx (π (Fin.castAdd (k' + 1) i))).1 * (dx (π v)).1).negOnePow else 1) = 1 :=
          fun i ↦ Finset.prod_eq_one fun v _ ↦ by rw [hpL i, hdxL i]; simp
        rw [Finset.prod_eq_one (fun i _ ↦ h1 i), one_mul]
        simp_rw [Fin.prod_univ_add (a := a) (b := k' + 1)]
        rw [Finset.prod_mul_distrib,
          Finset.prod_eq_one fun r _ ↦ Finset.prod_eq_one fun i _ ↦ by rw [hpL i, hdxL i]; simp,
          one_mul, koszulPermSign_def]
        refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun s _ ↦ ?_
        rw [hpR r, hpR s, hdxR (σ r), hdxR (σ s)]
        simp only [Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left]
      have hL : thetaPrefix θ a (fun r ↦ DirectSum.of L (d (σ r)) (x (σ r))) =
          fun u ↦ DirectSum.of L (dx (π u)).1 (dx (π u)).2 := by
        funext u; refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) u
        · rw [thetaPrefix, Fin.addCases_left, hpL i, hdxL i]
        · rw [thetaPrefix, Fin.addCases_right, hpR r, hdxR (σ r)]
      have hR : thetaPrefix θ a (fun r ↦ DirectSum.of L (d r) (x r)) =
          fun u ↦ DirectSum.of L (dx u).1 (dx u).2 := by
        funext u; refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) u
        · rw [thetaPrefix, Fin.addCases_left, hdxL i]
        · rw [thetaPrefix, Fin.addCases_right, hdxR r]
      rw [hL, hR, A.op_symm _ (fun u ↦ (dx u).1) (fun u ↦ (dx u).2) π, hsign]
    have hcast : ∀ (s₁ s₂ : ℤ) (hs : s₁ = s₂) (t₁ : ℕ → L s₁) (hp₁),
        DirectSum.of L s₁ (F.evalSeries s₁ t₁ hp₁) =
          DirectSum.of L s₂ (F.evalSeries s₂ (fun a ↦ hs ▸ (t₁ a))
            (by subst hs; exact hp₁)) := by intros _ _ hs _ _; subst hs; rfl
    rw [Units.smul_def, ← (DirectSum.of L ((∑ r, d r) + 1)).map_zsmul]
    dsimp only [twistHomOp, MultilinearMap.coe_mk, Function.comp_apply]
    rw [hcast _ _ (congrArg (· + 1) (Equiv.sum_comp σ d))]; congr 1
    rw [← Int.cast_smul_eq_zsmul R (koszulPermSign d σ : ℤ),
      ← evalSeries_smul (hct := fun n ↦ ⟨max F.index (n + 1), fun a ha ↦
        Submodule.smul_mem _ _ (thetaPrefix_mem_fil F θ a d x _ (by omega))⟩)]
    congr 1; ext a
    have hsub : ∀ (s₁ s₂ : ℤ) (hs : s₁ = s₂) (v : ⨁ i : ℤ, L i) (c : R),
        hs ▸ (c • v s₁) = c • v s₂ := by intros _ _ hs _ _; subst hs; rfl
    rw [hsub _ _ (congrArg (· + 1) (Equiv.sum_comp σ d)), hterm a, Units.smul_def,
      ← Int.cast_smul_eq_zsmul R (koszulPermSign d σ : ℤ), DirectSum.smul_apply, smul_comm]


/-- Degree homogeneity of $l_{a+p}(\theta, \dots, \theta, x_1, \dots, x_p)$. -/
theorem op_thetaPrefix_homogeneous {A : Algebra R L} (θ : L 0) {a p : ℕ}
    (d : Fin p → ℤ) (x : ∀ r, L (d r)) (m : ℤ) (hm : m ≠ (∑ r, d r) + 1) :
    (A.op (a + p) (thetaPrefix θ a (fun r ↦ DirectSum.of L (d r) (x r)))) m = 0 := by
  let dx : Fin (a + p) → Σ i : ℤ, L i := Fin.addCases (fun _ ↦ ⟨0, θ⟩) (fun r ↦ ⟨d r, x r⟩)
  have hdxL : ∀ i : Fin a, dx (Fin.castAdd p i) = ⟨0, θ⟩ := Fin.addCases_left
  have hdxR : ∀ r : Fin p, dx (Fin.natAdd a r) = ⟨d r, x r⟩ := Fin.addCases_right
  have harg : thetaPrefix θ a (fun r ↦ DirectSum.of L (d r) (x r)) =
      fun u ↦ DirectSum.of L (dx u).1 (dx u).2 := by
    funext u; refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) u
    · rw [thetaPrefix, Fin.addCases_left, hdxL i]
    · rw [thetaPrefix, Fin.addCases_right, hdxR r]
  have hsum : (∑ u : Fin (a + p), (dx u).1) = ∑ r : Fin p, d r := by
    rw [Fin.sum_univ_add]; simp [hdxL, hdxR]
  rw [harg]; exact A.op_homogeneous (a + p) _ _ m (by rwa [hsum])


/-- Filtration remainder bound for finite partial sums of `twistHomOp`. -/
theorem twistHomOp_sub_sum_mem [_root_.Algebra ℚ R] {A : Algebra R L}
    (F : WeakFiltration A) (θ : L 0) {k : ℕ} (hk : 1 ≤ k) (d : Fin k → ℤ)
    (x : ∀ r, L (d r)) (M K : ℕ)
    (hK : ∀ a ≥ K, algebraMap ℚ R (a.factorial : ℚ)⁻¹ • (A.op (a + k)
      (thetaPrefix θ a (fun r ↦ DirectSum.of L (d r) (x r)))) ((∑ r, d r) + 1) ∈
      F.fil (M + 1) ((∑ r, d r) + 1)) :
    twistHomOp F θ k d x - ∑ a ∈ Finset.range K,
      algebraMap ℚ R (a.factorial : ℚ)⁻¹ • (A.op (a + k)
        (thetaPrefix θ a (fun r ↦ DirectSum.of L (d r) (x r)))) ((∑ r, d r) + 1) ∈
      F.fil (M + 1) ((∑ r, d r) + 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact F.evalSeries_sub_sum_mem ((∑ r, d r) + 1)
    (fun a ↦ algebraMap ℚ R (a.factorial : ℚ)⁻¹ • (A.op (a + (k' + 1))
      (thetaPrefix θ a (fun r ↦ DirectSum.of L (d r) (x r)))) ((∑ r, d r) + 1))
    (fun m' ↦ ⟨max F.index (m' + 1), fun a ha ↦
      thetaPrefix_mem_fil (n := m') F θ a d x _ (by
        have := le_of_max_le_left ha; have := le_of_max_le_right ha; omega)⟩)
    M K hK

end WeakFiltration

end LInfinity
