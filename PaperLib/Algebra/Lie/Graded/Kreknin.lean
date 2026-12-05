module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.Tactic.FinCases
import TauCeti.Algebra.DirectSum.Internal

/-!
# Kreknin's Theorem on $\mathbb{Z}/n\mathbb{Z}$-Graded Lie Algebras

Proves Kreknin's theorem (1963) on solvability of $\mathbb{Z}/n\mathbb{Z}$-graded Lie algebras
with trivial degree-`0` component, its finite-order automorphism corollary, and illustrative
examples using the 3-dimensional Heisenberg Lie algebra and $\mathfrak{sl}_2(\mathbb{Q})$.
Key declarations: `krekninBound`, `bracketSpan`, `upperBracket`,
`isHomogeneous_derivedSeriesOfIdeal`, `derivedSeriesOfIdeal_inf_le_upperBracket`,
`derivedSeries_eq_bot_of_graded_zmod_zero_eq_bot`, `isSolvable_of_graded_zmod_zero_eq_bot`,
`isSolvable_of_lieEquiv_eigenspace_eq_top`, `heisenbergMod3Grading`, `slFinTwoMod2Grading`, and
`not_isSolvable_slFinTwo_rat`.
-/

public section

namespace LieAlgebra

open DirectSum

/-! ### 1. Kreknin's derived-length bound and arithmetic helpers -/

/-- Kreknin's derived-length upper bound `2 ^ (n - 1) - 1` for a `ZMod n`-graded Lie algebra
with trivial degree-`0` component. -/
def krekninBound (n : ℕ) : ℕ := 2 ^ (n - 1) - 1

/-- Definitional unfolding of `LieAlgebra.krekninBound`. -/
theorem krekninBound_def (n : ℕ) : krekninBound n = 2 ^ (n - 1) - 1 := by rfl

@[simp] theorem krekninBound_zero : krekninBound 0 = 0 := by rfl

@[simp] theorem krekninBound_one : krekninBound 1 = 0 := by rfl

@[simp] theorem krekninBound_two : krekninBound 2 = 1 := by rfl

private def krekninInner (k a : ℕ) : ℕ := ∑ j ∈ Finset.Ico (k - a) k, 2 ^ (j - 1)

private lemma krekninInner_mono {k a₁ a₂ : ℕ} (h : a₁ ≤ a₂) :
    krekninInner k a₁ ≤ krekninInner k a₂ :=
  Finset.sum_le_sum_of_subset fun _ hj ↦ by
    simp only [Finset.mem_Ico] at hj ⊢; exact ⟨by omega, hj.2⟩

private lemma krekninInner_eq_add {k a : ℕ} (ha1 : 1 ≤ a) (hak : a < k) :
    krekninInner k a = 2 ^ (k - a - 1) + krekninInner k (a - 1) := by
  rw [krekninInner, Finset.sum_eq_sum_Ico_succ_bot (by omega : k - a < k), krekninInner,
    show k - (a - 1) = k - a + 1 by omega]

private lemma sum_Ico_one_pow_two_sub_one (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Ico 1 n, 2 ^ (j - 1) = krekninBound n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn; rw [krekninBound_def, Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Finset.sum_Ico_succ_top (Nat.le_add_left 1 m), ih, Nat.add_sub_cancel, pow_succ,
      Nat.mul_two]; omega

private lemma krekninInner_pred_add_one {k : ℕ} (hk : 1 ≤ k) :
    krekninInner k (k - 1) + 1 = 2 ^ (k - 1) := by
  have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  rw [krekninInner, show k - (k - 1) = 1 by omega, sum_Ico_one_pow_two_sub_one k hk,
    krekninBound_def]; omega

/-! ### 2. Bracket spans and homogeneity of the derived series -/

section Homogeneity

variable {ι R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

private def homProj [DecidableEq ι] (ℒ : ι → Submodule R L)
    [DirectSum.Decomposition ℒ] (i : ι) : L →ₗ[R] L where
  toFun x := (DirectSum.decompose ℒ x i : L)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [DirectSum.smul_apply]

/-- The `R`-linear span of all Lie brackets `⁅x, y⁆` with `x ∈ A` and `y ∈ B`. -/
def bracketSpan (A B : Submodule R L) : Submodule R L :=
  Submodule.span R {z | ∃ x ∈ A, ∃ y ∈ B, ⁅x, y⁆ = z}

/-- Definitional unfolding of `LieAlgebra.bracketSpan`. -/
theorem bracketSpan_def (A B : Submodule R L) :
    bracketSpan A B = Submodule.span R {z | ∃ x ∈ A, ∃ y ∈ B, ⁅x, y⁆ = z} := by rfl

/-- Membership of a Lie bracket `⁅x, y⁆` in `bracketSpan A B`. -/
theorem lie_mem_bracketSpan {A B : Submodule R L} {x y : L} (hx : x ∈ A) (hy : y ∈ B) :
    ⁅x, y⁆ ∈ bracketSpan A B := Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- Inclusion out of `bracketSpan A B` characterized on generators. -/
theorem bracketSpan_le_iff {A B C : Submodule R L} :
    bracketSpan A B ≤ C ↔ ∀ x ∈ A, ∀ y ∈ B, ⁅x, y⁆ ∈ C := by
  rw [bracketSpan_def, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ @h ⁅x, y⁆ ⟨x, hx, y, hy, rfl⟩,
    fun h _ ⟨x, hx, y, hy, hxy⟩ ↦ hxy ▸ h x hx y hy⟩

@[simp] theorem bracketSpan_bot_left (B : Submodule R L) :
    bracketSpan (⊥ : Submodule R L) B = ⊥ := by
  rw [eq_bot_iff, bracketSpan_le_iff]; intro x hx y _
  rw [(Submodule.mem_bot R).mp hx, zero_lie]; exact Submodule.zero_mem _

@[simp] theorem bracketSpan_bot_right (A : Submodule R L) :
    bracketSpan A (⊥ : Submodule R L) = ⊥ := by
  rw [eq_bot_iff, bracketSpan_le_iff]; intro x _ y hy
  rw [(Submodule.mem_bot R).mp hy, lie_zero]; exact Submodule.zero_mem _

private lemma lieIdeal_bracket_toSubmodule_eq_bracketSpan (I J : LieIdeal R L) :
    ((⁅I, J⁆ : LieIdeal R L) : Submodule R L) =
      bracketSpan (I : Submodule R L) (J : Submodule R L) := by
  rw [LieIdeal.toLieSubalgebra_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span',
    bracketSpan_def]; rfl

/-- The Lie bracket of two homogeneous ideals is homogeneous. -/
theorem isHomogeneous_lie_of_isHomogeneous [DecidableEq ι] [AddCommMonoid ι]
    (ℒ : ι → Submodule R L) [GradedLieAlgebra ℒ] {I J : LieIdeal R L}
    (hI : DirectSum.SetLike.IsHomogeneous ℒ (I : Submodule R L))
    (hJ : DirectSum.SetLike.IsHomogeneous ℒ (J : Submodule R L)) :
    DirectSum.SetLike.IsHomogeneous ℒ ((⁅I, J⁆ : LieIdeal R L) : Submodule R L) := by
  classical
  intro k z hz
  change homProj ℒ k z ∈ ((⁅I, J⁆ : LieIdeal R L) : Submodule R L)
  have hsub : ((⁅I, J⁆ : LieIdeal R L) : Submodule R L) ≤
      (((⁅I, J⁆ : LieIdeal R L) : Submodule R L).comap (homProj ℒ k)) := by
    rw [lieIdeal_bracket_toSubmodule_eq_bracketSpan, bracketSpan_le_iff]; intro x hx y hy
    rw [Submodule.mem_comap, ← DirectSum.sum_support_decompose ℒ x,
      ← DirectSum.sum_support_decompose ℒ y, sum_lie, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [lie_sum, map_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hbr_deg : ⁅(DirectSum.decompose ℒ x i : L), (DirectSum.decompose ℒ y j : L)⁆ ∈
        ℒ (i + j) := by
      simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem
        (DirectSum.decompose ℒ x i).2 (DirectSum.decompose ℒ y j).2
    by_cases hijk : i + j = k
    · rw [show homProj ℒ k _ = _ from DirectSum.decompose_of_mem_same ℒ (hijk ▸ hbr_deg)]
      exact lie_mem_bracketSpan (hI i hx) (hJ j hy)
    · rw [show homProj ℒ k _ = 0 from DirectSum.decompose_of_mem_ne ℒ hbr_deg hijk]
      exact Submodule.zero_mem _
  exact hsub hz

/-- Every term of `derivedSeriesOfIdeal R L s I` of a homogeneous ideal `I` is homogeneous. -/
theorem isHomogeneous_derivedSeriesOfIdeal [DecidableEq ι] [AddCommMonoid ι]
    (ℒ : ι → Submodule R L) [GradedLieAlgebra ℒ] {I : LieIdeal R L}
    (hI : DirectSum.SetLike.IsHomogeneous ℒ (I : Submodule R L)) (s : ℕ) :
    DirectSum.SetLike.IsHomogeneous ℒ
      ((derivedSeriesOfIdeal R L s I : LieIdeal R L) : Submodule R L) := by
  induction s with
  | zero => simpa using hI
  | succ s ih => rw [derivedSeriesOfIdeal_succ]; exact isHomogeneous_lie_of_isHomogeneous ℒ ih ih

/-- Every term of the derived series of a graded Lie algebra is homogeneous. -/
theorem isHomogeneous_derivedSeries [DecidableEq ι] [AddCommMonoid ι]
    (ℒ : ι → Submodule R L) [GradedLieAlgebra ℒ] (s : ℕ) :
    DirectSum.SetLike.IsHomogeneous ℒ ((derivedSeries R L s : LieIdeal R L) : Submodule R L) :=
  isHomogeneous_derivedSeriesOfIdeal ℒ (fun _ _ _ ↦ Submodule.mem_top) s

end Homogeneity

/-! ### 3. Upper-bracket submodules and Kreknin's reduction -/

section UpperBracket

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The submodule of `L` spanned by brackets `⁅x, y⁆` with `x ∈ I ⊓ ℒ a`, `y ∈ I ⊓ ℒ b`,
`1 ≤ a, b < n`, and `a + b = n + k`. -/
def upperBracket {n : ℕ} (ℒ : ZMod n → Submodule R L) (I : LieIdeal R L) (k : ℕ) :
    Submodule R L :=
  ⨆ (a ∈ Finset.Ico 1 n) (b ∈ Finset.Ico 1 n) (_ : a + b = n + k),
    bracketSpan ((I : Submodule R L) ⊓ ℒ (a : ZMod n)) ((I : Submodule R L) ⊓ ℒ (b : ZMod n))

/-- Definitional unfolding of `LieAlgebra.upperBracket`. -/
theorem upperBracket_def {n : ℕ} (ℒ : ZMod n → Submodule R L) (I : LieIdeal R L) (k : ℕ) :
    upperBracket ℒ I k =
      ⨆ (a ∈ Finset.Ico 1 n) (b ∈ Finset.Ico 1 n) (_ : a + b = n + k),
        bracketSpan ((I : Submodule R L) ⊓ ℒ (a : ZMod n))
          ((I : Submodule R L) ⊓ ℒ (b : ZMod n)) := by rfl

/-- A bracket `⁅x, y⁆` of homogeneous elements in `I` with `1 ≤ a, b < n` and `a + b = n + k`
lies in `upperBracket ℒ I k`. -/
theorem lie_mem_upperBracket {n : ℕ} (ℒ : ZMod n → Submodule R L) (I : LieIdeal R L)
    {k a b : ℕ} (ha1 : 1 ≤ a) (han : a < n) (hb1 : 1 ≤ b) (hbn : b < n) (hab : a + b = n + k)
    {x y : L} (hx : x ∈ (I : Submodule R L) ⊓ ℒ (a : ZMod n))
    (hy : y ∈ (I : Submodule R L) ⊓ ℒ (b : ZMod n)) : ⁅x, y⁆ ∈ upperBracket ℒ I k := by
  rw [upperBracket_def]
  exact Submodule.mem_iSup_of_mem a <| Submodule.mem_iSup_of_mem (Finset.mem_Ico.mpr ⟨ha1, han⟩) <|
    Submodule.mem_iSup_of_mem b <| Submodule.mem_iSup_of_mem (Finset.mem_Ico.mpr ⟨hb1, hbn⟩) <|
    Submodule.mem_iSup_of_mem hab (lie_mem_bracketSpan hx hy)

/-- If all degree-`j` components of `I` vanish for `k < j < n`, then `upperBracket ℒ I k = ⊥`. -/
theorem upperBracket_eq_bot_of_forall_inf_eq_bot {n : ℕ} (ℒ : ZMod n → Submodule R L)
    (I : LieIdeal R L) (k : ℕ)
    (h : ∀ j ∈ Finset.Ico (k + 1) n, (I : Submodule R L) ⊓ ℒ (j : ZMod n) = ⊥) :
    upperBracket ℒ I k = ⊥ := by
  simp only [upperBracket_def, iSup_eq_bot]; intro a ha b hb _
  rw [Finset.mem_Ico] at ha hb
  rw [h a (Finset.mem_Ico.mpr ⟨by omega, ha.2⟩), bracketSpan_bot_left]

private lemma zmod_add_eq_iff {n a b k : ℕ}
    (ha : a < n) (hb : b < n) (hk : k < n) (h : ((a + b : ℕ) : ZMod n) = (k : ZMod n)) :
    a + b = k ∨ a + b = n + k := by
  rw [ZMod.natCast_eq_natCast_iff] at h
  change (a + b) % n = k % n at h; rw [Nat.mod_eq_of_lt hk] at h
  by_cases hlt : a + b < n
  · left; rwa [Nat.mod_eq_of_lt hlt] at h
  · right; rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt), Nat.mod_eq_of_lt (by omega)] at h; omega

private lemma kreknin_jacobi_step {n : ℕ} (ℒ : ZMod n → Submodule R L)
    [GradedLieAlgebra ℒ] (h0 : ℒ 0 = ⊥) {k a : ℕ} (ha1 : 1 ≤ a) (hak : a < k) (I : LieIdeal R L)
    (ihInner : ∀ a' < a, 1 ≤ a' →
      ∀ u ∈ (derivedSeriesOfIdeal R L (krekninInner k a') I : Submodule R L) ⊓ ℒ (a' : ZMod n),
      ∀ v ∈ (derivedSeriesOfIdeal R L (krekninInner k a') I : Submodule R L) ⊓
        ℒ ((k - a' : ℕ) : ZMod n), ⁅u, v⁆ ∈ upperBracket ℒ I k)
    {u : L} (huJ : u ∈ derivedSeriesOfIdeal R L (krekninInner k (a - 1)) I)
    (huDeg : u ∈ ℒ (a : ZMod n)) {p q : ℕ} (hpn : p < n) (hq1 : 1 ≤ q) (hqn : q < n)
    (hpq : p + q = n + (k - a)) {y r : L} (hyDeg : y ∈ ℒ (p : ZMod n))
    (hrJ : r ∈ derivedSeriesOfIdeal R L (krekninInner k (a - 1)) I)
    (hrDeg : r ∈ ℒ (q : ZMod n)) : ⁅⁅u, y⁆, r⁆ ∈ upperBracket ℒ I k := by
  set t := krekninInner k (a - 1); set J := derivedSeriesOfIdeal R L t I
  have huyJ : ⁅u, y⁆ ∈ J := lie_mem_left R L J u y huJ
  have huyDeg : ⁅u, y⁆ ∈ ℒ ((a + p : ℕ) : ZMod n) := by
    rw [Nat.cast_add, ← vadd_eq_add]; exact SetLike.GradedBracket.bracket_mem huDeg hyDeg
  rcases lt_trichotomy (a + p) n with hap_lt | hap_eq | hap_gt
  · exact lie_mem_upperBracket ℒ I (by omega) hap_lt hq1 hqn (by omega)
      ⟨derivedSeriesOfIdeal_le_self I t huyJ, huyDeg⟩
      ⟨derivedSeriesOfIdeal_le_self I t hrJ, hrDeg⟩
  · have huy0 : ⁅u, y⁆ = 0 := by
      rw [← Submodule.mem_bot (R := R), ← h0]; rwa [hap_eq, ZMod.natCast_self] at huyDeg
    rw [huy0, zero_lie]; exact Submodule.zero_mem _
  · set a' := a + p - n
    have hJt : J ≤ derivedSeriesOfIdeal R L (krekninInner k a') I :=
      derivedSeriesOfIdeal_antitone I (krekninInner_mono (by omega))
    have huyDeg' : ⁅u, y⁆ ∈ ℒ (a' : ZMod n) := by
      rwa [show ((a + p : ℕ) : ZMod n) = (a' : ZMod n) by
        rw [show a + p = a' + n by omega, Nat.cast_add, ZMod.natCast_self, add_zero]] at huyDeg
    have hrDeg' : r ∈ ℒ ((k - a' : ℕ) : ZMod n) := by rwa [← show q = k - a' by omega]
    exact ihInner a' (by omega) (by omega) ⁅u, y⁆ ⟨hJt huyJ, huyDeg'⟩ r ⟨hJt hrJ, hrDeg'⟩

private lemma kreknin_inner_pair {n : ℕ} (ℒ : ZMod n → Submodule R L)
    [GradedLieAlgebra ℒ] (h0 : ℒ 0 = ⊥) {k : ℕ}
    (ihOuter : ∀ b < k, 1 ≤ b → ∀ J : LieIdeal R L,
      DirectSum.SetLike.IsHomogeneous ℒ (J : Submodule R L) →
      (derivedSeriesOfIdeal R L (2 ^ (b - 1)) J : Submodule R L) ⊓ ℒ (b : ZMod n) ≤
        upperBracket ℒ J b)
    (I : LieIdeal R L) (hI : DirectSum.SetLike.IsHomogeneous ℒ (I : Submodule R L)) :
    ∀ a : ℕ, a < k → 1 ≤ a →
      ∀ u ∈ (derivedSeriesOfIdeal R L (krekninInner k a) I : Submodule R L) ⊓ ℒ (a : ZMod n),
      ∀ v ∈ (derivedSeriesOfIdeal R L (krekninInner k a) I : Submodule R L) ⊓
        ℒ ((k - a : ℕ) : ZMod n), ⁅u, v⁆ ∈ upperBracket ℒ I k := by
  intro a; induction a using Nat.strong_induction_on with
  | ind a ihInner =>
    intro hak ha1 u hu v hv
    set b := k - a; set t := krekninInner k (a - 1); set J := derivedSeriesOfIdeal R L t I
    have hka_eq : krekninInner k a = 2 ^ (b - 1) + t := by
      simpa [b, t] using krekninInner_eq_add ha1 hak
    have hle_J : derivedSeriesOfIdeal R L (krekninInner k a) I ≤ J :=
      derivedSeriesOfIdeal_antitone I (by rw [hka_eq]; exact Nat.le_add_left t _)
    have hv_upper : v ∈ upperBracket ℒ J b := by
      refine ihOuter b (by omega) (by omega) J
        (isHomogeneous_derivedSeriesOfIdeal ℒ hI t) ⟨?_, hv.2⟩
      rw [← derivedSeriesOfIdeal_add I (2 ^ (b - 1)) t, ← hka_eq]; exact hv.1
    have had_le : upperBracket ℒ J b ≤ (upperBracket ℒ I k).comap (LieAlgebra.ad R L u) := by
      rw [upperBracket_def]
      refine iSup₂_le fun c hc ↦ iSup₂_le fun d hd ↦ iSup_le fun hcd ↦ ?_
      rw [bracketSpan_le_iff]; intro z hz w hw; rw [Finset.mem_Ico] at hc hd
      rw [Submodule.mem_comap, LieAlgebra.ad_apply, leibniz_lie]
      refine Submodule.add_mem _ ?_ ?_
      · exact kreknin_jacobi_step ℒ h0 ha1 hak I (fun a' ha' ↦ ihInner a' ha' (by omega))
          (hle_J hu.1) hu.2 hc.2 hd.1 hd.2 hcd hz.2 hw.1 hw.2
      · rw [← lie_skew, neg_mem_iff]
        exact kreknin_jacobi_step ℒ h0 ha1 hak I (fun a' ha' ↦ ihInner a' ha' (by omega))
          (hle_J hu.1) hu.2 hd.2 hc.1 hc.2 (by omega) hw.2 hz.1 hz.2
    exact had_le hv_upper

/-- **Kreknin's upper-bracket reduction**: for `n ≥ 1`, `[GradedLieAlgebra ℒ]` with
`ℒ 0 = ⊥`, any `1 ≤ k < n`, and any homogeneous ideal `I`, the `(2 ^ (k - 1))`-th derived ideal
of `I` meets `ℒ k` inside `upperBracket ℒ I k`. -/
theorem derivedSeriesOfIdeal_inf_le_upperBracket {n : ℕ} [NeZero n]
    (ℒ : ZMod n → Submodule R L) [GradedLieAlgebra ℒ] (h0 : ℒ 0 = ⊥)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (I : LieIdeal R L)
    (hI : DirectSum.SetLike.IsHomogeneous ℒ (I : Submodule R L)) :
    (derivedSeriesOfIdeal R L (2 ^ (k - 1)) I : Submodule R L) ⊓ ℒ (k : ZMod n) ≤
      upperBracket ℒ I k := by
  classical
  revert I hI k; intro k; induction k using Nat.strong_induction_on with
  | ind k ihOuter =>
    intro hk1 hkn I hI w hw
    set m := krekninInner k (k - 1); set K := derivedSeriesOfIdeal R L m I
    have hK_hom := isHomogeneous_derivedSeriesOfIdeal ℒ hI m
    have hw_comm : w ∈ ((⁅K, K⁆ : LieIdeal R L) : Submodule R L) := by
      have hw1 := hw.1
      rwa [← krekninInner_pred_add_one hk1, Nat.add_comm, derivedSeriesOfIdeal_add,
        derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero] at hw1
    rw [← show homProj ℒ (k : ZMod n) w = w from DirectSum.decompose_of_mem_same ℒ hw.2]
    have hmap : ((⁅K, K⁆ : LieIdeal R L) : Submodule R L) ≤
        (upperBracket ℒ I k).comap (homProj ℒ (k : ZMod n)) := by
      rw [lieIdeal_bracket_toSubmodule_eq_bracketSpan, bracketSpan_le_iff]; intro x hx y hy
      rw [Submodule.mem_comap, ← DirectSum.sum_support_decompose ℒ x,
        ← DirectSum.sum_support_decompose ℒ y, sum_lie, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [lie_sum, map_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
      set u := (DirectSum.decompose ℒ x i : L); set v := (DirectSum.decompose ℒ y j : L)
      by_cases hi0 : i = 0
      · rw [show u = 0 from by
          rw [← Submodule.mem_bot (R := R), ← h0, ← hi0]; exact (DirectSum.decompose ℒ x i).2,
          zero_lie, map_zero]; exact Submodule.zero_mem _
      by_cases hj0 : j = 0
      · rw [show v = 0 from by
          rw [← Submodule.mem_bot (R := R), ← h0, ← hj0]; exact (DirectSum.decompose ℒ y j).2,
          lie_zero, map_zero]; exact Submodule.zero_mem _
      set a := i.val; set b := j.val
      have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h ↦ hi0 ((ZMod.val_eq_zero i).mp h)
      have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h ↦ hj0 ((ZMod.val_eq_zero j).mp h)
      have huDeg : u ∈ ℒ (a : ZMod n) :=
        (ZMod.natCast_zmod_val i).symm ▸ (DirectSum.decompose ℒ x i).2
      have hvDeg : v ∈ ℒ (b : ZMod n) :=
        (ZMod.natCast_zmod_val j).symm ▸ (DirectSum.decompose ℒ y j).2
      have hbrDeg : ⁅u, v⁆ ∈ ℒ ((a + b : ℕ) : ZMod n) := by
        rw [Nat.cast_add, ← vadd_eq_add]; exact SetLike.GradedBracket.bracket_mem huDeg hvDeg
      by_cases hmod : ((a + b : ℕ) : ZMod n) = (k : ZMod n)
      · rw [show homProj ℒ (k : ZMod n) ⁅u, v⁆ = ⁅u, v⁆ from
          DirectSum.decompose_of_mem_same ℒ (hmod ▸ hbrDeg)]
        rcases zmod_add_eq_iff (ZMod.val_lt i) (ZMod.val_lt j) hkn hmod with hab_eq | hab_eq
        · have hle_a : K ≤ derivedSeriesOfIdeal R L (krekninInner k a) I :=
            derivedSeriesOfIdeal_antitone I (krekninInner_mono (by omega))
          exact kreknin_inner_pair ℒ h0 (fun b hbk hb1 ↦ ihOuter b hbk hb1 (by omega)) I hI
            a (by omega) ha1 u ⟨hle_a (hK_hom i hx), huDeg⟩
            v ⟨hle_a (hK_hom j hy), by rwa [show k - a = b by omega]⟩
        · exact lie_mem_upperBracket ℒ I ha1 (ZMod.val_lt i) hb1 (ZMod.val_lt j) hab_eq
            ⟨derivedSeriesOfIdeal_le_self I m (hK_hom i hx), huDeg⟩
            ⟨derivedSeriesOfIdeal_le_self I m (hK_hom j hy), hvDeg⟩
      · rw [show homProj ℒ (k : ZMod n) ⁅u, v⁆ = 0 from
          DirectSum.decompose_of_mem_ne ℒ hbrDeg hmod]; exact Submodule.zero_mem _
    exact hmap hw_comm

end UpperBracket

/-! ### 4. Kreknin's theorem and finite-order automorphism corollary -/

private lemma derivedSeries_elim_upper {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {n : ℕ} [NeZero n] (ℒ : ZMod n → Submodule R L) [GradedLieAlgebra ℒ] (h0 : ℒ 0 = ⊥) :
    ∀ d : ℕ, d ≤ n - 1 → ∀ j ∈ Finset.Ico (n - d) n,
      (derivedSeries R L (∑ i ∈ Finset.Ico (n - d) n, 2 ^ (i - 1)) : Submodule R L) ⊓
        ℒ (j : ZMod n) = ⊥ := by
  intro d; induction d with
  | zero => intro _ j hj; simp at hj
  | succ d ih =>
    intro hd; have hn1 : 1 ≤ n := NeZero.one_le; have hdn : d ≤ n - 1 := by omega
    set m := n - (d + 1); have hm1 : 1 ≤ m := by omega
    have hmn : m < n := Nat.sub_lt hn1 (Nat.succ_pos d); have hm_succ : m + 1 = n - d := by omega
    set s' := ∑ i ∈ Finset.Ico (n - d) n, 2 ^ (i - 1)
    set s := ∑ i ∈ Finset.Ico m n, 2 ^ (i - 1)
    have hs_eq : s = 2 ^ (m - 1) + s' := by
      rw [show s = ∑ i ∈ Finset.Ico m n, 2 ^ (i - 1) from rfl,
        Finset.sum_eq_sum_Ico_succ_bot hmn, hm_succ]
    set I' := derivedSeries R L s'
    have hupper : upperBracket ℒ I' m = ⊥ :=
      upperBracket_eq_bot_of_forall_inf_eq_bot ℒ I' m fun j hj ↦ ih hdn j (hm_succ ▸ hj)
    have hstep : (derivedSeries R L s : Submodule R L) ⊓ ℒ (m : ZMod n) = ⊥ := by
      rw [eq_bot_iff, hs_eq, derivedSeries_def, derivedSeriesOfIdeal_add, ← derivedSeries_def]
      exact (derivedSeriesOfIdeal_inf_le_upperBracket ℒ h0 hm1 hmn I'
        (isHomogeneous_derivedSeries ℒ s')).trans hupper.le
    intro j hj; rw [Finset.mem_Ico] at hj
    rcases eq_or_lt_of_le hj.1 with rfl | hmj
    · exact hstep
    · have hle : (derivedSeries R L s : Submodule R L) ≤ (I' : Submodule R L) :=
        derivedSeriesOfIdeal_antitone (R := R) (L := L) ⊤
          (by rw [hs_eq]; exact Nat.le_add_left s' _)
      rw [eq_bot_iff]
      exact (inf_le_inf_right _ hle).trans_eq (ih hdn j (Finset.mem_Ico.mpr ⟨by omega, hj.2⟩))

/-- **Kreknin's Theorem (derived-series bound)**: if `L` is `ZMod n`-graded (`n ≥ 1`) with
trivial degree-`0` component `ℒ 0 = ⊥`, then `derivedSeries R L (krekninBound n) = ⊥`. -/
theorem derivedSeries_eq_bot_of_graded_zmod_zero_eq_bot
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {n : ℕ} [NeZero n] (ℒ : ZMod n → Submodule R L) [GradedLieAlgebra ℒ] (h0 : ℒ 0 = ⊥) :
    derivedSeries R L (krekninBound n) = ⊥ := by
  classical
  have hn1 : 1 ≤ n := NeZero.one_le
  have helim := derivedSeries_elim_upper ℒ h0 (n - 1) le_rfl
  rw [show n - (n - 1) = 1 by omega, sum_Ico_one_pow_two_sub_one n hn1] at helim
  set D := derivedSeries R L (krekninBound n)
  have hD_hom := isHomogeneous_derivedSeries ℒ (krekninBound n)
  rw [LieSubmodule.eq_bot_iff]; intro x hx; rw [← DirectSum.sum_support_decompose ℒ x]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi0 : i = 0
  · subst hi0; exact (Submodule.mem_bot R).mp (h0 ▸ (DirectSum.decompose ℒ x 0).2)
  · have hi_pos : 1 ≤ i.val := Nat.pos_of_ne_zero fun h ↦ hi0 ((ZMod.val_eq_zero i).mp h)
    have hinf := helim i.val (Finset.mem_Ico.mpr ⟨hi_pos, ZMod.val_lt i⟩)
    rw [ZMod.natCast_zmod_val i] at hinf
    have hi_mem : (DirectSum.decompose ℒ x i : L) ∈ (D : Submodule R L) ⊓ ℒ i :=
      ⟨hD_hom i hx, (DirectSum.decompose ℒ x i).2⟩
    rw [hinf] at hi_mem; exact (Submodule.mem_bot R).mp hi_mem

/-- **Kreknin's Theorem (solvability)**: every `ZMod n`-graded Lie algebra (`n ≥ 1`) with
trivial degree-`0` component `ℒ 0 = ⊥` is solvable. -/
theorem isSolvable_of_graded_zmod_zero_eq_bot
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {n : ℕ} [NeZero n] (ℒ : ZMod n → Submodule R L) [GradedLieAlgebra ℒ] (h0 : ℒ 0 = ⊥) :
    LieAlgebra.IsSolvable L :=
  IsSolvable.mk (derivedSeries_eq_bot_of_graded_zmod_zero_eq_bot ℒ h0)

/-- **Kreknin's Theorem for finite-order automorphisms (derived-series bound)**: if `φ` is an
automorphism of order dividing `n ≥ 1` whose `ζ ^ m`-eigenspaces (`m : Fin n`) span `L`, with
`1`-eigenspace `⊥`, then `derivedSeries K L (krekninBound n) = ⊥`. -/
theorem derivedSeries_eq_bot_of_lieEquiv_eigenspace_eq_top
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {n : ℕ} (hn : 1 ≤ n)
    (φ : L ≃ₗ⁅K⁆ L) (ζ : K) (hζ : ζ ^ n = 1)
    (hinj : Function.Injective (fun m : Fin n ↦ ζ ^ (m : ℕ)))
    (hspan : ⨆ m : Fin n, Module.End.eigenspace (φ : L →ₗ[K] L) (ζ ^ (m : ℕ)) = ⊤)
    (h0 : Module.End.eigenspace (φ : L →ₗ[K] L) 1 = ⊥) :
    derivedSeries K L (krekninBound n) = ⊥ := by
  have : NeZero n := ⟨by omega⟩
  let f : Module.End K L := (φ : L →ₗ[K] L)
  let ℒ : ZMod n → Submodule K L := fun i ↦ Module.End.eigenspace f (ζ ^ i.val)
  have hdeg0 : ℒ 0 = ⊥ := by simpa only [ℒ, ZMod.val_zero, pow_zero] using h0
  have hgb : SetLike.GradedBracket ℒ ℒ := ⟨fun i j x y hx hy ↦ by
    rw [vadd_eq_add]; simp only [ℒ, Module.End.mem_eigenspace_iff] at hx hy ⊢
    rw [show f ⁅x, y⁆ = ⁅f x, f y⁆ from φ.map_lie x y, hx, hy, smul_lie, lie_smul, smul_smul,
      ← pow_add]
    conv_lhs =>
      rw [← Nat.div_add_mod (i.val + j.val) n, pow_add, pow_mul, hζ, one_pow, one_mul,
        ← ZMod.val_add]⟩
  have hsup : ⨆ i : ZMod n, ℒ i = ⊤ := by
    rw [eq_top_iff, ← hspan]; refine iSup_le fun m ↦ ?_
    simpa only [ℒ, f, ZMod.val_natCast_of_lt m.isLt] using le_iSup ℒ ((m : ℕ) : ZMod n)
  have hfinj : Function.Injective (fun i : ZMod n ↦ ζ ^ i.val) := fun i j hij ↦ by
    have hv : i.val = j.val :=
      congrArg Fin.val (@hinj ⟨i.val, ZMod.val_lt i⟩ ⟨j.val, ZMod.val_lt j⟩ hij)
    rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, hv]
  let dec : DirectSum.Decomposition ℒ :=
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (f.eigenspaces_iSupIndep.comp hfinj) hsup).chooseDecomposition
  exact @derivedSeries_eq_bot_of_graded_zmod_zero_eq_bot K L _ _ _ n _
    ℒ { toDecomposition := dec, toGradedBracket := hgb } hdeg0

/-- **Kreknin's Theorem for finite-order automorphisms (solvability)**: a Lie algebra over a field
`K` admitting a fixed-point-free diagonalizable automorphism of finite order `n ≥ 1` is solvable. -/
theorem isSolvable_of_lieEquiv_eigenspace_eq_top
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {n : ℕ} (hn : 1 ≤ n)
    (φ : L ≃ₗ⁅K⁆ L) (ζ : K) (hζ : ζ ^ n = 1)
    (hinj : Function.Injective (fun m : Fin n ↦ ζ ^ (m : ℕ)))
    (hspan : ⨆ m : Fin n, Module.End.eigenspace (φ : L →ₗ[K] L) (ζ ^ (m : ℕ)) = ⊤)
    (h0 : Module.End.eigenspace (φ : L →ₗ[K] L) 1 = ⊥) :
    LieAlgebra.IsSolvable L :=
  IsSolvable.mk (derivedSeries_eq_bot_of_lieEquiv_eigenspace_eq_top hn φ ζ hζ hinj hspan h0)

/-! ### 5. Examples: the Heisenberg Lie algebra and $\mathfrak{sl}_2(\mathbb{Q})$ -/

private lemma fin_three_cases (p : Fin 3) : p = 0 ∨ p = 1 ∨ p = 2 := by fin_cases p <;> simp

@[instance_reducible]
private noncomputable def gradedLieAlgebraOfBasis {ι R L κ : Type*} [DecidableEq ι]
    [AddCommMonoid ι] [CommRing R] [LieRing L] [LieAlgebra R L]
    (b : Module.Basis κ R L) (w : κ → ι)
    (hbr : ∀ p q : κ, ⁅b p, b q⁆ ∈ Submodule.span R (b '' {i | w i = w p + w q})) :
    GradedLieAlgebra (fun c : ι ↦ Submodule.span R (b '' {i | w i = c})) where
  toDecomposition := (b.isInternal_span_image_fiber w).chooseDecomposition
  bracket_mem {i j} gi hj hgi hhj := by
    rw [vadd_eq_add]
    refine Submodule.span_induction (R := R)
      (p := fun x _ ↦ ⁅x, hj⁆ ∈ Submodule.span R (b '' {k | w k = i + j})) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by simpa only [add_lie] using Submodule.add_mem _ hx hy)
      (fun r x _ hx ↦ by simpa only [smul_lie] using Submodule.smul_mem _ r hx) hgi
    rintro _ ⟨p, hp, rfl⟩
    refine Submodule.span_induction (R := R)
      (p := fun y _ ↦ ⁅b p, y⁆ ∈ Submodule.span R (b '' {k | w k = i + j})) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by simpa only [lie_add] using Submodule.add_mem _ hx hy)
      (fun r x _ hx ↦ by simpa only [lie_smul] using Submodule.smul_mem _ r hx) hhj
    rintro _ ⟨q, hq, rfl⟩; rw [← show w p = i from hp, ← show w q = j from hq]; exact hbr p q

/-- `ZMod 3`-grading of `TauCeti.heisenberg R` (`deg x = deg y = 1`, `deg z = 2`, `ℒ 0 = ⊥`). -/
noncomputable def heisenbergMod3Grading (R : Type*) [CommRing R] :
    ZMod 3 → Submodule R (TauCeti.heisenberg R) :=
  fun c ↦ Submodule.span R (TauCeti.heisenbergBasis R ''
    {i : Fin 3 | (if i = 2 then (2 : ZMod 3) else 1) = c})

/-- Definitional unfolding of `LieAlgebra.heisenbergMod3Grading`. -/
theorem heisenbergMod3Grading_def (R : Type*) [CommRing R] (c : ZMod 3) :
    heisenbergMod3Grading R c = Submodule.span R (TauCeti.heisenbergBasis R ''
      {i : Fin 3 | (if i = 2 then (2 : ZMod 3) else 1) = c}) := by rfl

/-- The degree-`0` piece of `LieAlgebra.heisenbergMod3Grading R` is trivial. -/
@[simp] theorem heisenbergMod3Grading_zero (R : Type*) [CommRing R] :
    heisenbergMod3Grading R 0 = ⊥ := by
  have hempty : {i : Fin 3 | (if i = 2 then (2 : ZMod 3) else 1) = 0} = ∅ := by
    ext i; fin_cases i <;> decide
  rw [heisenbergMod3Grading_def, hempty, Set.image_empty, Submodule.span_empty]

/-- `LieAlgebra.heisenbergMod3Grading R` gives a `ZMod 3`-graded Lie algebra structure. -/
@[instance_reducible]
noncomputable def heisenbergMod3GradedLieAlgebra (R : Type*) [CommRing R] :
    GradedLieAlgebra (heisenbergMod3Grading R) :=
  gradedLieAlgebraOfBasis (TauCeti.heisenbergBasis R)
    (fun i : Fin 3 ↦ if i = 2 then (2 : ZMod 3) else 1) fun p q ↦ by
    rcases fin_three_cases p with rfl | rfl | rfl <;>
      rcases fin_three_cases q with rfl | rfl | rfl <;>
      simp only [TauCeti.heisenbergBasis_zero, TauCeti.heisenbergBasis_one,
        TauCeti.heisenbergBasis_two, lie_self, TauCeti.lie_heisenbergX_heisenbergY,
        TauCeti.lie_heisenbergY_heisenbergX, TauCeti.heisenbergZ_lie, TauCeti.lie_heisenbergZ,
        Submodule.zero_mem]
    · exact Submodule.subset_span ⟨2, by decide, TauCeti.heisenbergBasis_two R⟩
    · rw [neg_mem_iff]; exact Submodule.subset_span ⟨2, by decide, TauCeti.heisenbergBasis_two R⟩

/-- Kreknin's theorem gives `derivedSeries R (TauCeti.heisenberg R) (krekninBound 3) = ⊥`. -/
theorem derivedSeries_krekninBound_heisenberg (R : Type*) [CommRing R] :
    derivedSeries R (TauCeti.heisenberg R) (krekninBound 3) = ⊥ :=
  @derivedSeries_eq_bot_of_graded_zmod_zero_eq_bot R (TauCeti.heisenberg R) _ _ _ 3 _
    (heisenbergMod3Grading R) (heisenbergMod3GradedLieAlgebra R) (heisenbergMod3Grading_zero R)

/-- Solvability of `TauCeti.heisenberg R` deduced from Kreknin's theorem. -/
theorem isSolvable_heisenberg_of_kreknin (R : Type*) [CommRing R] :
    LieAlgebra.IsSolvable (TauCeti.heisenberg R) :=
  IsSolvable.mk (derivedSeries_krekninBound_heisenberg R)

/-- Over any nontrivial commutative ring `R`, `TauCeti.heisenberg R` is not abelian. -/
theorem not_isLieAbelian_heisenberg (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsLieAbelian (TauCeti.heisenberg R) := TauCeti.not_isLieAbelian_heisenberg R

/-- `ZMod 2`-grading of `sl₂(ℚ) = SpecialLinear.sl (Fin 2) ℚ` (`deg e = deg f = 1`, `deg h = 0`). -/
noncomputable def slFinTwoMod2Grading : ZMod 2 → Submodule ℚ (SpecialLinear.sl (Fin 2) ℚ) :=
  fun c ↦ Submodule.span ℚ (TauCeti.slFinTwoBasis ℚ ''
    {i : Fin 3 | (if i = 2 then (0 : ZMod 2) else 1) = c})

/-- Definitional unfolding of `LieAlgebra.slFinTwoMod2Grading`. -/
theorem slFinTwoMod2Grading_def (c : ZMod 2) :
    slFinTwoMod2Grading c = Submodule.span ℚ (TauCeti.slFinTwoBasis ℚ ''
      {i : Fin 3 | (if i = 2 then (0 : ZMod 2) else 1) = c}) := by rfl

/-- The degree-`0` component of `LieAlgebra.slFinTwoMod2Grading` is nontrivial. -/
theorem slFinTwoMod2Grading_zero_ne_bot : slFinTwoMod2Grading 0 ≠ ⊥ := by
  intro hbot
  have hmem : TauCeti.slFinTwoBasis ℚ 2 ∈ slFinTwoMod2Grading 0 := by
    rw [slFinTwoMod2Grading_def]; exact Submodule.subset_span ⟨2, by decide, rfl⟩
  rw [hbot, Submodule.mem_bot, TauCeti.slFinTwoBasis_two] at hmem
  exact TauCeti.singleSubSingle_ne_zero (zero_ne_one : (0 : Fin 2) ≠ 1)
    (one_ne_zero : (1 : ℚ) ≠ 0) hmem

/-- `LieAlgebra.slFinTwoMod2Grading` equips `SpecialLinear.sl (Fin 2) ℚ` with a `ZMod 2`-graded
Lie algebra structure. -/
@[instance_reducible]
noncomputable def slFinTwoMod2GradedLieAlgebra : GradedLieAlgebra slFinTwoMod2Grading :=
  gradedLieAlgebraOfBasis (TauCeti.slFinTwoBasis ℚ)
    (fun i : Fin 3 ↦ if i = 2 then (0 : ZMod 2) else 1) fun p q ↦ by
    rcases fin_three_cases p with rfl | rfl | rfl <;>
      rcases fin_three_cases q with rfl | rfl | rfl <;>
      try exact (by rw [lie_self]; exact Submodule.zero_mem _)
    · rw [TauCeti.lie_slFinTwoBasis_zero_one]; exact Submodule.subset_span ⟨2, by decide, rfl⟩
    · rw [← lie_skew, TauCeti.lie_slFinTwoBasis_two_zero, neg_mem_iff]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by decide, rfl⟩)
    · rw [← lie_skew, TauCeti.lie_slFinTwoBasis_zero_one, neg_mem_iff]
      exact Submodule.subset_span ⟨2, by decide, rfl⟩
    · rw [← lie_skew, TauCeti.lie_slFinTwoBasis_two_one, neg_neg]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by decide, rfl⟩)
    · rw [TauCeti.lie_slFinTwoBasis_two_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by decide, rfl⟩)
    · rw [TauCeti.lie_slFinTwoBasis_two_one, neg_mem_iff]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by decide, rfl⟩)

/-- `sl₂(ℚ)` is perfect: `derivedSeries ℚ (SpecialLinear.sl (Fin 2) ℚ) 1 = ⊤`. -/
theorem derivedSeries_one_slFinTwo_rat_eq_top :
    derivedSeries ℚ (SpecialLinear.sl (Fin 2) ℚ) 1 = ⊤ := by
  rw [eq_top_iff]; intro A _
  have h1 (x y : SpecialLinear.sl (Fin 2) ℚ) :
      ⁅x, y⁆ ∈ derivedSeries ℚ (SpecialLinear.sl (Fin 2) ℚ) 1 := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have he := SMulMemClass.smul_mem (2⁻¹ : ℚ)
    (h1 (TauCeti.slFinTwoBasis ℚ 2) (TauCeti.slFinTwoBasis ℚ 0))
  have hf := SMulMemClass.smul_mem (2⁻¹ : ℚ)
    (h1 (TauCeti.slFinTwoBasis ℚ 2) (TauCeti.slFinTwoBasis ℚ 1))
  have hh := h1 (TauCeti.slFinTwoBasis ℚ 0) (TauCeti.slFinTwoBasis ℚ 1)
  rw [TauCeti.lie_slFinTwoBasis_two_zero, TauCeti.slFinTwoBasis_zero, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul] at he
  rw [TauCeti.lie_slFinTwoBasis_two_one, smul_neg, neg_mem_iff, TauCeti.slFinTwoBasis_one,
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hf
  rw [TauCeti.lie_slFinTwoBasis_zero_one, TauCeti.slFinTwoBasis_two] at hh
  rw [TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle A zero_ne_one]
  exact add_mem (add_mem (SMulMemClass.smul_mem _ he) (SMulMemClass.smul_mem _ hf))
    (SMulMemClass.smul_mem _ hh)

/-- `sl₂(ℚ)` is not solvable, showing that `ℒ 0 = ⊥` in Kreknin's theorem cannot be omitted. -/
theorem not_isSolvable_slFinTwo_rat : ¬ LieAlgebra.IsSolvable (SpecialLinear.sl (Fin 2) ℚ) := by
  intro hsol
  have hnt : Nontrivial (SpecialLinear.sl (Fin 2) ℚ) :=
    ⟨⟨SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℚ), 0,
      TauCeti.singleSubSingle_ne_zero (zero_ne_one : (0 : Fin 2) ≠ 1) (one_ne_zero : (1 : ℚ) ≠ 0)⟩⟩
  have hlt := derivedSeries_lt_top_of_solvable (R := ℚ) (L := SpecialLinear.sl (Fin 2) ℚ)
  rw [derivedSeries_one_slFinTwo_rat_eq_top] at hlt; exact lt_irrefl ⊤ hlt

end LieAlgebra
