module

public import PaperLib.NumberTheory.LocalField.IwahoriOrbitMeasure

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Modulo-$\mathfrak{m}_F^l$ Block LDU Decomposition and Non-Dyadic Hensel Lifting

Over a nonarchimedean local field $F$ with valuation ring $\mathcal{O}_F$, maximal ideal
$\mathfrak{m}_F$, and finite residue field $\kappa_F$, this module establishes the modulo-
$\mathfrak{m}_F^l$ block algebraic machinery underlying the Hironaka--Sato local stabilizer
density formula:

1. **Quotient ring and nilpotency**: the quotient $\mathcal{O}_F / \mathfrak{m}_F^l$, its maximal
   ideal $\mathfrak{m}_F / \mathfrak{m}_F^l$ (nilpotent of index $l$), entrywise characterization
   of $\Gamma_0 \bmod \mathfrak{m}_F^l$, and nilpotency of matrices upper-triangular modulo
   $\mathfrak{m}_F / \mathfrak{m}_F^l$ with zero mod-$\mathfrak{m}_F$ lower-triangular part.
2. **Catalan nilpotent square-root lifting**: finite Catalan series $S = \sum_{r < N} C_r t^r$
   solving $1 + t S^2 = S$ whenever $t^N = 0$ in any ring, yielding explicit square roots of
   $1 - x$ in non-dyadic $R$-algebras.
3. **Hyperbolic plane and empty base cases**: $\alpha(\Gamma_0; Y) = 1$ for $n = 0$ and
   $\alpha(\Gamma_0; J_2) = 1 - q^{-1}$ when $2 \in \mathcal{O}_F^\times$.
4. **Block LDU congruence factorization**: decomposing $\Gamma_0 \bmod \mathfrak{m}_F^l$ along a
   partition $\mathrm{Fin}\,n = U \sqcup P$, splitting $\Gamma_0 \cdot S_{\mathrm{blk}} =
   S_{\mathrm{blk}}$ into $(U_0, M_{PP}, V, \gamma_U)$ equations, and counting stabilizers.

All results are proved under standard Lean axioms.
-/

public section

open Filter IsLocalRing MeasureTheory Measure Multiplicative Set Topology ValuativeRel
open scoped ENNReal Matrix NNRat NNReal Pointwise WithZero

namespace IsNonarchimedeanLocalField

section ModIdeal

variable {F : Type*} [Field F] [ValuativeRel F]

variable (F) in
/-- Quotient ring $\mathcal{O}_F / \mathfrak{m}_F^l$. -/
abbrev modRing (l : ℕ) := 𝒪[F] ⧸ (𝓂[F] ^ l)

variable (F) in
/-- $a \times b$ matrices over $\mathcal{O}_F / \mathfrak{m}_F^l$. -/
abbrev modMat (a b l : ℕ) := Matrix (Fin a) (Fin b) (modRing F l)

variable (F) in
/-- Maximal ideal $\mathfrak{m}_F / \mathfrak{m}_F^l$ of $\mathcal{O}_F / \mathfrak{m}_F^l$. -/
noncomputable def modMaxIdeal (l : ℕ) : Ideal (modRing F l) :=
  Ideal.map (Ideal.Quotient.mk (𝓂[F] ^ l)) 𝓂[F]

theorem mem_modMaxIdeal_mk_iff {l : ℕ} (hl : 1 ≤ l) (x : 𝒪[F]) :
    Ideal.Quotient.mk (𝓂[F] ^ l) x ∈ modMaxIdeal F l ↔ x ∈ 𝓂[F] := by
  rw [modMaxIdeal, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hsub : x - y ∈ 𝓂[F] ^ l := Ideal.Quotient.eq.mp hyx.symm
  rw [show x = y + (x - y) by abel]
  exact Ideal.add_mem _ hy (Ideal.pow_le_self (by omega : l ≠ 0) hsub)

theorem isUnit_mk_iff_notMem_maximalIdeal {l : ℕ} (hl : 1 ≤ l) (x : 𝒪[F]) :
    IsUnit (Ideal.Quotient.mk (𝓂[F] ^ l) x) ↔ x ∉ 𝓂[F] := by
  refine ⟨fun hu hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hu with ⟨u, hu⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (modRing F l)ˣ).val
    have hmul : Ideal.Quotient.mk (𝓂[F] ^ l) (x * y) = 1 := by
      rw [map_mul, ← hu, hy]
      exact_mod_cast u.mul_inv
    have hmem : x * y - 1 ∈ 𝓂[F] := Ideal.pow_le_self (by omega : l ≠ 0)
      (Ideal.Quotient.eq.mp (by rw [hmul, map_one]))
    exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one
      (by rw [show (1 : 𝒪[F]) = x * y - (x * y - 1) by abel]
          exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hx) hmem)
  · exact (IsLocalRing.notMem_maximalIdeal.mp hx).map _

theorem mem_modMaxIdeal_iff_not_isUnit {l : ℕ} (hl : 1 ≤ l) (r : modRing F l) :
    r ∈ modMaxIdeal F l ↔ ¬ IsUnit r := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [mem_modMaxIdeal_mk_iff hl, isUnit_mk_iff_notMem_maximalIdeal hl, not_not]

theorem pow_eq_zero_of_mem_modMaxIdeal {l : ℕ} {r : modRing F l} (hr : r ∈ modMaxIdeal F l) :
    r ^ l = 0 := by
  have hpow : r ^ l ∈ (modMaxIdeal F l) ^ l := Ideal.pow_mem_pow hr l
  have hbot : (modMaxIdeal F l) ^ l = ⊥ := by
    rw [modMaxIdeal, ← Ideal.map_pow, eq_bot_iff]
    rintro s hs
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hs
    obtain ⟨y, hy, rfl⟩ := hs
    exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hy)
  rwa [hbot, Ideal.mem_bot] at hpow

theorem isUnit_one_add_of_mem_modMaxIdeal {l : ℕ} (hl : 1 ≤ l) {a : modRing F l}
    (ha : a ∈ modMaxIdeal F l) : IsUnit (1 + a) := by
  rw [← not_not (a := IsUnit (1 + a)), ← mem_modMaxIdeal_iff_not_isUnit hl]; intro h1
  exact (mem_modMaxIdeal_iff_not_isUnit hl 1).mp
    (by rw [show (1 : modRing F l) = (1 + a) - a by abel]
        exact (modMaxIdeal F l).sub_mem h1 ha)
    isUnit_one

theorem isUnit_sub_of_isUnit_of_mem_modMaxIdeal {l : ℕ} (hl : 1 ≤ l) {a b : modRing F l}
    (ha : IsUnit a) (hb : b ∈ modMaxIdeal F l) : IsUnit (a - b) := by
  by_contra hnu
  exact (mem_modMaxIdeal_iff_not_isUnit hl a).mp
    (by rw [show a = (a - b) + b by abel]
        exact (modMaxIdeal F l).add_mem ((mem_modMaxIdeal_iff_not_isUnit hl _).mpr hnu) hb) ha

theorem isUnit_add_of_isUnit_of_mem_modMaxIdeal {l : ℕ} (hl : 1 ≤ l) {a b : modRing F l}
    (ha : IsUnit a) (hb : b ∈ modMaxIdeal F l) : IsUnit (a + b) := by
  simpa [sub_neg_eq_add] using
    isUnit_sub_of_isUnit_of_mem_modMaxIdeal hl ha ((modMaxIdeal F l).neg_mem hb)

theorem upperTriMod_pow_mem_modMaxIdeal {m l k : ℕ} {M : modMat F m m l}
    (hM : ∀ i j : Fin m, j ≤ i → M i j ∈ modMaxIdeal F l)
    {i j : Fin m} (hij : j.val < i.val + k) :
    (M ^ k) i j ∈ modMaxIdeal F l := by
  induction k generalizing i j with
  | zero =>
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [Matrix.one_apply_ne hne]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    by_cases hxk : x.val < i.val + k
    · exact (modMaxIdeal F l).mul_mem_right _ (ih hxk)
    · exact (modMaxIdeal F l).mul_mem_left _ (hM x j (Fin.le_def.mpr (by omega)))

theorem upperTriMod_pow_add_one_eq_zero {m l : ℕ} {M : modMat F m m l}
    (hM : ∀ i j : Fin m, j ≤ i → M i j ∈ modMaxIdeal F l) :
    M ^ (m * l + 1) = 0 := by
  have hMm : ∀ i j : Fin m, (M ^ m) i j ∈ modMaxIdeal F l := fun i j ↦
    upperTriMod_pow_mem_modMaxIdeal hM (by have := j.isLt; omega)
  have hpow : ∀ d : ℕ, ∀ i j : Fin m, ((M ^ m) ^ d) i j ∈ (modMaxIdeal F l) ^ d := by
    intro d; induction d with
    | zero => intro i j; simp
    | succ d ih =>
      intro i j
      rw [pow_succ]
      change ((M ^ m) ^ d * M ^ m) i j ∈ _
      rw [Matrix.mul_apply]
      refine Submodule.sum_mem _ fun x _ ↦ ?_
      exact Ideal.mul_mem_mul (ih i x) (hMm x j)
  have hbot : (modMaxIdeal F l) ^ l = ⊥ := by
    rw [modMaxIdeal, ← Ideal.map_pow, eq_bot_iff]
    rintro s hs
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hs
    obtain ⟨y, hy, rfl⟩ := hs
    exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hy)
  have hml : M ^ (m * l) = 0 := by
    rw [pow_mul]; ext i j
    have hij := hpow l i j
    rwa [hbot, Ideal.mem_bot] at hij
  rw [pow_succ, hml, Matrix.zero_mul]

theorem upperTriMod_pow_mem_of_le {m l k : ℕ} (hk : 1 ≤ k) {M : modMat F m m l}
    (hM : ∀ i j : Fin m, j ≤ i → M i j ∈ modMaxIdeal F l)
    {i j : Fin m} (hji : j ≤ i) : (M ^ k) i j ∈ modMaxIdeal F l :=
  upperTriMod_pow_mem_modMaxIdeal hM (Nat.lt_add_of_pos_right hk |>.trans_le' (by omega))

end ModIdeal

section CatalanHensel

/-- Catalan numbers $C_0 = 1$, $C_{n+1} = \sum_{i=0}^n C_i C_{n-i}$. -/
def catalanNum : ℕ → ℕ
  | 0 => 1
  | n + 1 => (Finset.range (n + 1)).attach.sum fun i ↦
      catalanNum i.1 * catalanNum (n - i.1)
decreasing_by all_goals (have := Finset.mem_range.mp i.2; omega)

@[simp]
theorem catalanNum_zero : catalanNum 0 = 1 := by simp [catalanNum]

theorem catalanNum_succ (n : ℕ) :
    catalanNum (n + 1) = ∑ i ∈ Finset.range (n + 1), catalanNum i * catalanNum (n - i) := by
  rw [catalanNum]
  exact Finset.sum_attach _ (fun i ↦ catalanNum i * catalanNum (n - i))

/-- Finite truncated Catalan series $\sum_{r=0}^{N-1} C_r t^r$ in a ring $A$. -/
def catalanSum {A : Type*} [Ring A] (t : A) (N : ℕ) : A :=
  ∑ r ∈ Finset.range N, catalanNum r • t ^ r

theorem catalanSum_def {A : Type*} [Ring A] (t : A) (N : ℕ) :
    catalanSum t N = ∑ r ∈ Finset.range N, catalanNum r • t ^ r := by rfl

theorem mul_catalanSum_sq_add_one {A : Type*} [Ring A] {t : A} {N : ℕ} (hN : 1 ≤ N)
    (ht : t ^ N = 0) : 1 + t * catalanSum t N ^ 2 = catalanSum t N := by
  have ht_ge : ∀ k : ℕ, N ≤ k → t ^ k = 0 := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, ht, zero_mul]
  let f : ℕ × ℕ → A := fun p ↦ (catalanNum p.1 * catalanNum p.2) • t ^ (p.1 + p.2 + 1)
  have hmul : t * catalanSum t N ^ 2 = ∑ p ∈ Finset.range N ×ˢ Finset.range N, f p := by
    rw [sq, catalanSum_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product' (s := Finset.range N) (t := Finset.range N)
      (f := fun i j ↦ t * (catalanNum i • t ^ i * (catalanNum j • t ^ j)))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [f]
    rw [smul_mul_assoc, mul_smul_comm (catalanNum p.1), mul_smul_comm (catalanNum p.2) (t ^ p.1),
      mul_smul_comm (catalanNum p.2) t, smul_smul, ← mul_assoc, ← pow_succ', ← pow_add,
      Nat.add_right_comm]
  have hsplit : ∑ p ∈ Finset.range N ×ˢ Finset.range N, f p =
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ p.1 + p.2 + 1 < N), f p := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot ↦ ?_
    have hge : N ≤ p.1 + p.2 + 1 := by
      by_contra hlt; exact hpnot (Finset.mem_filter.mpr ⟨hp, Nat.lt_of_not_ge hlt⟩)
    dsimp only [f]; rw [ht_ge _ hge, smul_zero]
  let diag : ℕ → Finset (ℕ × ℕ) := fun k ↦ (Finset.range (k + 1)).image (fun i ↦ (i, k - i))
  have hfilt : (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ p.1 + p.2 + 1 < N) =
      (Finset.range (N - 1)).biUnion diag := by
    ext ⟨i, j⟩
    simp only [diag, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_image]
    refine ⟨fun ⟨_, hlt⟩ ↦ ⟨i + j, by omega, i, by omega, Prod.ext rfl (by omega)⟩,
      fun ⟨k, hk, a, ha, heq⟩ ↦ ?_⟩
    have hi : i = a := congrArg Prod.fst heq.symm
    have hj : j = k - a := congrArg Prod.snd heq.symm
    subst hi; subst hj; exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (N - 1) : Set ℕ) diag := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun p ha hb ↦ ?_
    obtain ⟨ia, hia, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨ib, hib, heq⟩ := Finset.mem_image.mp hb
    have hia' := Finset.mem_range.mp hia
    have hib' := Finset.mem_range.mp hib
    have h1 : ib = ia := congrArg Prod.fst heq
    have h2 : b - ib = ia + (a - ia) - ia := by
      have := congrArg Prod.snd heq
      omega
    omega
  have hbi : ∑ p ∈ (Finset.range (N - 1)).biUnion diag, f p =
      ∑ k ∈ Finset.range (N - 1), catalanNum (k + 1) • t ^ (k + 1) := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_image fun a ha b hb heq ↦ congrArg Prod.fst heq]
    have hcongr : ∀ i ∈ Finset.range (k + 1),
        f (i, k - i) = (catalanNum i * catalanNum (k - i)) • t ^ (k + 1) := fun i hi ↦ by
      have hi' := Finset.mem_range.mp hi
      simp only [f, show i + (k - i) = k by omega]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_smul, ← catalanNum_succ]
  have hrhs : catalanSum t N =
      1 + ∑ k ∈ Finset.range (N - 1), catalanNum (k + 1) • t ^ (k + 1) := by
    rw [catalanSum_def, show N = (N - 1) + 1 by omega, Finset.sum_range_succ']
    simp [add_comm]
  rw [hmul, hsplit, hfilt, hbi, ← hrhs]

theorem catalan_nilpotent_sqrt {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {inv2 : R} (h2 : (2 : R) * inv2 = 1) {x : A} {N : ℕ} (hN : 1 ≤ N) (hx : x ^ N = 0) :
    let S := catalanSum (inv2 ^ 2 • x) N
    let q := 1 - inv2 • (x * S)
    q ^ 2 = 1 - x ∧ 1 - q = inv2 • (x * S) ∧ x * S = S * x := by
  intro S q
  have htN : (inv2 ^ 2 • x) ^ N = 0 := by rw [smul_pow, hx, smul_zero]
  have hcat : 1 + (inv2 ^ 2 • x) * S ^ 2 = S := mul_catalanSum_sq_add_one hN htN
  have hcomm : x * S = S * x := by
    dsimp only [S]
    rw [catalanSum_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_pow, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      Commute.pow_self x r |>.eq]
  have h2smul : ∀ y : A, (2 : ℕ) • (inv2 • y) = y := fun y ↦ by
    rw [← Nat.cast_smul_eq_nsmul R 2, smul_smul, Nat.cast_ofNat, h2, one_smul]
  have hmid : (inv2 • (x * S)) * (inv2 • (x * S)) = x * ((inv2 ^ 2 • x) * S ^ 2) :=
    calc (inv2 • (x * S)) * (inv2 • (x * S))
        = inv2 ^ 2 • ((x * S) * (x * S)) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq]
      _ = inv2 ^ 2 • (x * (x * S * S)) := by
          rw [mul_assoc x S (x * S), ← mul_assoc S x S, ← hcomm]
      _ = x * ((inv2 ^ 2 • x) * S ^ 2) := by
          symm; rw [smul_mul_assoc, mul_smul_comm, sq S, ← mul_assoc x S S]
  have h2xs : inv2 • (x * S) + inv2 • (x * S) = x * S := by
    rw [← two_smul ℕ, h2smul]
  have hsq : q ^ 2 = 1 - x := by
    dsimp only [q]
    have hexp : (1 - inv2 • (x * S)) ^ 2 =
        1 - (inv2 • (x * S) + inv2 • (x * S)) +
          (inv2 • (x * S)) * (inv2 • (x * S)) := by
      rw [sq, sub_mul, one_mul, mul_sub, mul_one, ← sub_add, sub_sub]
    rw [hexp, h2xs, hmid, sub_add, ← mul_sub]
    have hs : S - (inv2 ^ 2 • x) * S ^ 2 = 1 := by
      nth_rw 1 [← hcat]
      rw [add_sub_cancel_right]
    rw [hs, mul_one]
  exact ⟨hsq, by simp [q], hcomm⟩

end CatalanHensel

section ModQuotientAndHyperbolicBase

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem natCard_modMaxIdeal {l : ℕ} (hl : 1 ≤ l) :
    Nat.card (modMaxIdeal F l) = Nat.card 𝓀[F] ^ (l - 1) := by
  have := finite_quotient_maximalIdeal_pow (F := F) l
  let f : modRing F l →+* 𝓀[F] := Ideal.Quotient.factor (Ideal.pow_le_self (by omega : l ≠ 0))
  have hf_surj : Function.Surjective f :=
    Ideal.Quotient.factor_surjective (Ideal.pow_le_self (by omega : l ≠ 0))
  have hker : RingHom.ker f = modMaxIdeal F l := by
    ext r; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [RingHom.mem_ker, mem_modMaxIdeal_mk_iff hl]
    exact Ideal.Quotient.eq_zero_iff_mem
  let e : (modRing F l ⧸ modMaxIdeal F l) ≃+* 𝓀[F] :=
    (hker ▸ RingHom.quotientKerEquivOfSurjective hf_surj)
  have hcard_mul := Submodule.card_eq_card_quotient_mul_card (modMaxIdeal F l)
  rw [natCard_quotient_maximalIdeal_pow, Nat.card_congr e.toEquiv,
    show Nat.card 𝓀[F] ^ l = Nat.card 𝓀[F] ^ (l - 1) * Nat.card 𝓀[F] by
      conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ]] at hcard_mul
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hcard_mul.symm

theorem mem_iwahoriModSet_iff_entries {n l : ℕ} (hl : 1 ≤ l) {M : modMat F n n l} :
    M ∈ iwahoriModSet F n l ↔
      (∀ i j : Fin n, j < i → M i j ∈ modMaxIdeal F l) ∧ (∀ i : Fin n, IsUnit (M i i)) := by
  let modQ := Ideal.Quotient.mk (𝓂[F] ^ l)
  rw [mem_iwahoriModSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨fun i j hji ↦ by rw [Matrix.map_apply, mem_modMaxIdeal_mk_iff hl]; exact
      mem_iwahoriSubgroup_iff.mp hg i j hji,
      fun i ↦ by rw [Matrix.map_apply]; exact (isUnit_diag_of_mem_iwahoriSubgroup hg i).map modQ⟩
  · rintro ⟨hlow, hdiag⟩
    let A₀ : Matrix (Fin n) (Fin n) 𝒪[F] := fun i j ↦ (M i j).out
    have hA₀_map : A₀.map modQ = M := by ext i j; exact Ideal.Quotient.mk_out (M i j)
    have hA₀_low : ∀ i j : Fin n, j < i → A₀ i j ∈ 𝓂[F] := fun i j hji ↦ by
      rw [← mem_modMaxIdeal_mk_iff hl]; change modQ (A₀ i j) ∈ modMaxIdeal F l
      rw [Ideal.Quotient.mk_out]; exact hlow i j hji
    have hA₀_diag : ∀ i : Fin n, IsUnit (A₀ i i) := fun i ↦
      IsLocalRing.notMem_maximalIdeal.mp ((isUnit_mk_iff_notMem_maximalIdeal hl (A₀ i i)).mp (by
        change IsUnit (modQ (M i i).out); rw [Ideal.Quotient.mk_out]; exact hdiag i))
    have hdet : IsUnit A₀.det := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
      have htri : (A₀.map (residue 𝒪[F])).BlockTriangular id := fun i j hij ↦
        (IsLocalRing.residue_eq_zero_iff (A₀ i j)).mpr (hA₀_low i j hij)
      change (A₀.map (residue 𝒪[F])).det ≠ 0; rw [Matrix.det_of_isUpperTriangular htri]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
        (IsLocalRing.residue_ne_zero_iff_isUnit (A₀ i i)).mpr (hA₀_diag i)
    exact ⟨Matrix.GeneralLinearGroup.mk'' A₀ hdet, mem_iwahoriSubgroup_iff.mpr hA₀_low, hA₀_map⟩

theorem mul_mem_iwahoriModSet {n l : ℕ} {A B : modMat F n n l}
    (hA : A ∈ iwahoriModSet F n l) (hB : B ∈ iwahoriModSet F n l) :
    A * B ∈ iwahoriModSet F n l := by
  obtain ⟨g₁, hg₁, rfl⟩ := mem_iwahoriModSet_iff.mp hA
  obtain ⟨g₂, hg₂, rfl⟩ := mem_iwahoriModSet_iff.mp hB
  refine mem_iwahoriModSet_iff.mpr ⟨g₁ * g₂, (iwahoriSubgroup F n).mul_mem hg₁ hg₂, ?_⟩
  rw [Units.val_mul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    ← RingHom.mapMatrix_apply, map_mul]

theorem inv_mem_iwahoriModSet {n l : ℕ} {A : modMat F n n l} (hA : A ∈ iwahoriModSet F n l) :
    A⁻¹ ∈ iwahoriModSet F n l ∧ IsUnit A.det := by
  obtain ⟨g, hg, rfl⟩ := mem_iwahoriModSet_iff.mp hA
  let modQ := Ideal.Quotient.mk (𝓂[F] ^ l)
  have hmul : (g⁻¹).val.map modQ * g.val.map modQ = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, g.inv_mul, map_one]
  refine ⟨?_, by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact g.det.isUnit.map modQ⟩
  rw [Matrix.inv_eq_left_inv hmul]
  exact mem_iwahoriModSet_iff.mpr ⟨g⁻¹, (iwahoriSubgroup F n).inv_mem hg, rfl⟩

/-- Local stabilizer density for $n = 0$ is $1$. -/
theorem iwahoriLocalDensity_zero [MeasurableSpace F] [BorelSpace F]
    (Y : symSubmodule F 0) : iwahoriLocalDensity F 0 Y = 1 := by
  have hseq : ∀ l : ℕ, iwahoriLocalDensitySeq F 0 Y l = 1 := fun l ↦ by
    rw [iwahoriLocalDensitySeq_def, show l * (0 * (0 + 1) / 2) = 0 by simp, pow_zero, one_mul]
    have hset : iwahoriStabSet F 0 Y l = iwahoriSet F 0 :=
      Set.ext fun _ ↦ ⟨fun h ↦ (mem_iwahoriStabSet_iff.mp h).1,
        fun h ↦ mem_iwahoriStabSet_iff.mpr ⟨h, fun i ↦ Fin.elim0 i⟩⟩
    rw [hset]; simpa using matrixAddHaar_real_iwahoriSet F 0
  rw [iwahoriLocalDensity_def, funext hseq]; exact tendsto_const_nhds.limUnder_eq

private noncomputable def hypTwoEquiv {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) :
    {M : Matrix (Fin 2) (Fin 2) R // M 1 0 = 0 ∧ IsUnit (M 0 0) ∧ IsUnit (M 1 1) ∧
      M * !![0, 1; 1, 0] * Mᵀ = !![0, 1; 1, 0]} ≃ Rˣ where
  toFun M := M.2.2.1.unit
  invFun u := ⟨Matrix.diagonal ![(u : R), ((u⁻¹ : Rˣ) : R)],
    ⟨by simp, by simp [Units.isUnit], by simp [Units.isUnit], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
  left_inv M := by
    obtain ⟨h10, hu0, _, hc⟩ := M.2
    have h01 : M.1 0 0 * M.1 1 1 = 1 := by
      have h := congrFun (congrFun hc 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [Matrix.transpose_apply, h10] using h
    have h00 : 2 * M.1 0 0 * M.1 0 1 = 0 := by
      have h := congrFun (congrFun hc 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two] at h
      simp only [Matrix.transpose_apply] at h
      have h' : M.1 0 1 * M.1 0 0 + M.1 0 0 * M.1 0 1 = 0 := by simpa [add_comm, mul_comm] using h
      rwa [mul_comm (M.1 0 1), ← two_mul, ← mul_assoc] at h'
    have hM01 : M.1 0 1 = 0 := (h2.mul hu0).mul_left_cancel (by simpa [mul_assoc] using h00)
    have hM11 : (hu0.unit⁻¹ : Rˣ).val = M.1 1 1 := hu0.unit.isUnit.mul_left_cancel (by
      rw [Units.mul_inv, hu0.unit_spec, h01])
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> dsimp only
    · rw [Matrix.diagonal_apply_eq]; exact hu0.unit_spec
    · simpa using hM01.symm
    · simpa using h10.symm
    · simpa using hM11
  right_inv u := by ext; exact IsUnit.unit_spec _

private theorem natCard_iwahoriStabModSet_hyperbolicTwo_one (h2u : IsUnit (2 : 𝒪[F])) :
    Nat.card (iwahoriStabModSet F 2 1 (!![(0 : 𝒪[F]), 1; 1, 0])) = Nat.card 𝓀[F] - 1 := by
  let R₁ := modRing F 1
  let J₂_O : Matrix (Fin 2) (Fin 2) 𝒪[F] := !![0, 1; 1, 0]
  have hmax_bot : modMaxIdeal F 1 = ⊥ := by
    rw [eq_bot_iff]; rintro r hr; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [mem_modMaxIdeal_mk_iff le_rfl] at hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rwa [pow_one])
  have h2_unit : IsUnit (2 : R₁) := by
    simpa [map_ofNat] using h2u.map (Ideal.Quotient.mk (𝓂[F] ^ 1))
  have hJ₂_mod_eq : J₂_O.map (Ideal.Quotient.mk (𝓂[F] ^ 1)) = !![0, 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J₂_O]
  have hset : iwahoriStabModSet F 2 1 J₂_O ≃
      {M : Matrix (Fin 2) (Fin 2) R₁ // M 1 0 = 0 ∧ IsUnit (M 0 0) ∧ IsUnit (M 1 1) ∧
        M * !![0, 1; 1, 0] * Mᵀ = !![0, 1; 1, 0]} :=
    { toFun := fun M ↦
        let hM := mem_iwahoriStabModSet_iff.mp M.2
        let he := (mem_iwahoriModSet_iff_entries (F := F) le_rfl).mp hM.1
        ⟨M.1, Ideal.mem_bot.mp (hmax_bot ▸ he.1 1 0 (by decide)), he.2 0, he.2 1,
          by simpa [hJ₂_mod_eq] using hM.2⟩
      invFun := fun M ↦ ⟨M.1, mem_iwahoriStabModSet_iff.mpr
        ⟨(mem_iwahoriModSet_iff_entries (F := F) le_rfl).mpr
          ⟨fun i j hji ↦ by
            fin_cases i <;> fin_cases j <;> simp at hji
            dsimp only; rw [hmax_bot, Ideal.mem_bot]; exact M.2.1,
          fun i ↦ by fin_cases i <;> [exact M.2.2.1; exact M.2.2.2.1]⟩,
        by simpa [hJ₂_mod_eq] using M.2.2.2.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  let e_res : R₁ ≃+* 𝓀[F] := Ideal.quotEquivOfEq (pow_one 𝓂[F])
  rw [Nat.card_congr (hset.trans (hypTwoEquiv h2_unit)),
    Nat.card_congr (Units.mapEquiv e_res.toMulEquiv).toEquiv, Nat.card_units]

private theorem hyperbolicTwo_density_eq_mod [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {l : ℕ} (hl : 1 ≤ l) :
    iwahoriLocalDensity F 2
      (mkSym !![(0 : F), 1; 1, 0] (by ext i j; fin_cases i <;> fin_cases j <;> rfl)) =
      (Nat.card 𝓀[F] : ℝ) ^ (-(l : ℤ)) *
        (Nat.card (iwahoriStabModSet F 2 l (!![(0 : 𝒪[F]), 1; 1, 0])) : ℝ) := by
  let J₂_F : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, 0]
  let J₂_sym : symSubmodule F 2 := mkSym J₂_F (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  let J₂_O : Matrix (Fin 2) (Fin 2) 𝒪[F] := !![0, 1; 1, 0]
  have hJ₂_coe : (J₂_sym : Matrix (Fin 2) (Fin 2) F) = J₂_F := coe_mkSym _ _
  have hJ₂_nondeg : J₂_sym ∈ nondegSymSet F 2 := by
    rw [mem_nondegSymSet_iff, hJ₂_coe]; simp [J₂_F, Matrix.det_fin_two]
  have hJ₂_sq : J₂_F * J₂_F = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J₂_F, Matrix.mul_apply, Fin.sum_univ_two]
  have hJ₂_int : ∀ i j : Fin 2, (J₂_sym : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F] := by
    rw [hJ₂_coe]; intro i j; fin_cases i <;> fin_cases j <;> simp [J₂_F, zero_mem, one_mem]
  have hJ₂_inv : ∀ i j : Fin 2,
      (J₂_sym : Matrix (Fin 2) (Fin 2) F)⁻¹ i j ∈ TauCeti.valuationBall F (-(0 : ℤ)) := by
    rw [hJ₂_coe, Matrix.inv_eq_left_inv hJ₂_sq, neg_zero, TauCeti.valuationBall_zero]
    intro i j; fin_cases i <;> fin_cases j <;> simp [J₂_F, zero_mem, one_mem]
  have hstab := iwahoriLocalDensity_eq_seq_of_inv_mem_valuationBall h2u hJ₂_nondeg hJ₂_inv hl
  have hmod := iwahoriLocalDensitySeq_eq_mod_count (F := F) (n := 2) (l := l) hl
    (Y := J₂_sym) hJ₂_int
  dsimp only at hmod
  have hJ₂_O_eq : (fun i j : Fin 2 ↦
      (⟨(J₂_sym : Matrix (Fin 2) (Fin 2) F) i j, hJ₂_int i j⟩ : 𝒪[F])) = J₂_O := by
    ext i j; change (J₂_sym : Matrix (Fin 2) (Fin 2) F) i j = (J₂_O i j : F)
    rw [hJ₂_coe]; fin_cases i <;> fin_cases j <;> rfl
  rw [hJ₂_O_eq] at hmod; rw [hstab, hmod]; dsimp only [J₂_O]; congr 2; norm_num

/-- **Base case $n = 2$ (hyperbolic plane $J_2$).** When $2 \in \mathcal{O}_F^\times$, the local
stabilizer density of $J_2 = \begin{psmallmatrix} 0 & 1 \\ 1 & 0 \end{psmallmatrix}$ equals
$1 - q^{-1}$. -/
theorem iwahoriLocalDensity_hyperbolicTwo [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) :
    iwahoriLocalDensity F 2
      (mkSym !![(0 : F), 1; 1, 0] (by ext i j; fin_cases i <;> fin_cases j <;> rfl)) =
      1 - (Nat.card 𝓀[F] : ℝ)⁻¹ := by
  rw [hyperbolicTwo_density_eq_mod h2u le_rfl, natCard_iwahoriStabModSet_hyperbolicTwo_one h2u]
  have hq1 : 1 ≤ Nat.card 𝓀[F] := Nat.card_pos
  have hq0 : (Nat.card 𝓀[F] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  push_cast; rw [Nat.cast_sub hq1, Nat.cast_one, zpow_neg_one]; field_simp [hq0]

theorem natCard_iwahoriStabModSet_hyperbolicTwo [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {l : ℕ} (hl : 1 ≤ l) :
    (Nat.card 𝓀[F] : ℝ) ^ (-(l : ℤ)) *
      (Nat.card (iwahoriStabModSet F 2 l (!![(0 : 𝒪[F]), 1; 1, 0])) : ℝ) =
      1 - (Nat.card 𝓀[F] : ℝ)⁻¹ :=
  (hyperbolicTwo_density_eq_mod h2u hl).symm.trans (iwahoriLocalDensity_hyperbolicTwo h2u)

end ModQuotientAndHyperbolicBase

section BlockLDU

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

variable (F) in
/-- Lower-left block entries $U_0 \in M_{k \times m}(\mathcal{O}_F / \mathfrak{m}_F^l)$
with $(U_0)_{a, j} \in \mathfrak{m}_F / \mathfrak{m}_F^l$ whenever $e_U(j) < e_P(a)$. -/
abbrev iwahoriU0Set {n m k : ℕ} {U P : Finset (Fin n)} (eU : Fin m ≃o U) (eP : Fin k ≃o P)
    (l : ℕ) :=
  {U₀ : modMat F k m l // ∀ a j, (eU j).1 < (eP a).1 → U₀ a j ∈ modMaxIdeal F l}

variable (F) in
/-- Upper-right block entries $V \in M_{m \times k}(\mathcal{O}_F / \mathfrak{m}_F^l)$
with $V_{i, b} \in \mathfrak{m}_F / \mathfrak{m}_F^l$ whenever $e_P(b) < e_U(i)$. -/
abbrev iwahoriV0Set {n m k : ℕ} {U P : Finset (Fin n)} (eU : Fin m ≃o U) (eP : Fin k ≃o P)
    (l : ℕ) :=
  {V : modMat F m k l // ∀ i b, (eP b).1 < (eU i).1 → V i b ∈ modMaxIdeal F l}

/-- Equivalence `Fin m ⊕ Fin k ≃ Fin n` decomposing `Fin n` into disjoint blocks `U ∪ P`. -/
def blockPartitionEquiv {n m k : ℕ} {U P : Finset (Fin n)}
    (hdisj : Disjoint U P) (hcov : U ∪ P = Finset.univ)
    (eU : Fin m ≃o U) (eP : Fin k ≃o P) : Fin m ⊕ Fin k ≃ Fin n where
  toFun := Sum.elim (fun i ↦ (eU i).1) (fun a ↦ (eP a).1)
  invFun x :=
    if hx : x ∈ U then Sum.inl (eU.symm ⟨x, hx⟩)
    else Sum.inr (eP.symm ⟨x, (Finset.mem_union.mp (hcov ▸ Finset.mem_univ x)).resolve_left hx⟩)
  left_inv z := by
    rcases z with i | a <;> [simp [(eU i).2]; simp [Finset.disjoint_right.mp hdisj (eP a).2]]
  right_inv x := by by_cases hx : x ∈ U <;> simp [hx]

@[simp]
theorem blockPartitionEquiv_inl {n m k : ℕ} {U P : Finset (Fin n)}
    (hdisj : Disjoint U P) (hcov : U ∪ P = Finset.univ)
    (eU : Fin m ≃o U) (eP : Fin k ≃o P) (i : Fin m) :
    blockPartitionEquiv hdisj hcov eU eP (.inl i) = (eU i).1 := by rfl

@[simp]
theorem blockPartitionEquiv_inr {n m k : ℕ} {U P : Finset (Fin n)}
    (hdisj : Disjoint U P) (hcov : U ∪ P = Finset.univ)
    (eU : Fin m ≃o U) (eP : Fin k ≃o P) (a : Fin k) :
    blockPartitionEquiv hdisj hcov eU eP (.inr a) = (eP a).1 := by rfl

private theorem submatrix_mul_submatrix {α : Type*} [CommRing α] {n m k : ℕ}
    (e : Fin m ⊕ Fin k ≃ Fin n) (A B : Matrix (Fin n) (Fin n) α) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext a b; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e (fun x ↦ A (e a) x * B x (e b))).symm

private theorem mul_U0_mem_modMaxIdeal {n m k l : ℕ} {U P : Finset (Fin n)}
    (eU : Fin m ≃o U) (eP : Fin k ≃o P) {A : modMat F k k l} (hA : A ∈ iwahoriModSet F k l)
    (hl : 1 ≤ l) {U₀ : modMat F k m l}
    (hU₀ : ∀ a j, (eU j).1 < (eP a).1 → U₀ a j ∈ modMaxIdeal F l)
    {a : Fin k} {j : Fin m} (hja : (eU j).1 < (eP a).1) :
    (A * U₀) a j ∈ modMaxIdeal F l := by
  have hA' := (mem_iwahoriModSet_iff_entries hl).mp hA
  rw [Matrix.mul_apply]; refine Submodule.sum_mem _ fun c _ ↦ ?_
  rcases lt_or_ge c a with hca | hac
  · exact (modMaxIdeal F l).mul_mem_right _ (hA'.1 a c hca)
  · exact (modMaxIdeal F l).mul_mem_left _ (hU₀ c j (lt_of_lt_of_le hja (eP.monotone hac)))

private theorem V_mul_mem_modMaxIdeal {n m k l : ℕ} {U P : Finset (Fin n)}
    (eU : Fin m ≃o U) (eP : Fin k ≃o P) {V : modMat F m k l}
    (hV : ∀ i b, (eP b).1 < (eU i).1 → V i b ∈ modMaxIdeal F l) {A : modMat F k k l}
    (hA : A ∈ iwahoriModSet F k l) (hl : 1 ≤ l) {i : Fin m} {b : Fin k}
    (hbi : (eP b).1 < (eU i).1) : (V * A) i b ∈ modMaxIdeal F l := by
  have hA' := (mem_iwahoriModSet_iff_entries hl).mp hA
  rw [Matrix.mul_apply]; refine Submodule.sum_mem _ fun c _ ↦ ?_
  rcases le_or_gt c b with hcb | hbc
  · exact (modMaxIdeal F l).mul_mem_right _ (hV i c (lt_of_le_of_lt (eP.monotone hcb) hbi))
  · exact (modMaxIdeal F l).mul_mem_left _ (hA'.1 c b hbc)

private theorem vmu_mem_modMaxIdeal {n m k l : ℕ} {U P : Finset (Fin n)}
    (hdisj : Disjoint U P) (eU : Fin m ≃o U) (eP : Fin k ≃o P) {V : modMat F m k l}
    (hV : ∀ i b, (eP b).1 < (eU i).1 → V i b ∈ modMaxIdeal F l) {M_PP : modMat F k k l}
    (hM_PP : M_PP ∈ iwahoriModSet F k l) (hl : 1 ≤ l) {U₀ : modMat F k m l}
    (hU₀ : ∀ a j, (eU j).1 < (eP a).1 → U₀ a j ∈ modMaxIdeal F l) {i j : Fin m} (hji : j ≤ i) :
    (V * M_PP * U₀) i j ∈ modMaxIdeal F l := by
  rw [Matrix.mul_apply]; refine Submodule.sum_mem _ fun a _ ↦ ?_
  have hne : (eP a).1 ≠ (eU i).1 :=
    fun h ↦ Finset.disjoint_right.mp hdisj (eP a).2 (h ▸ (eU i).2)
  rcases lt_or_gt_of_ne hne with hpi | hip
  · exact (modMaxIdeal F l).mul_mem_right _ (V_mul_mem_modMaxIdeal eU eP hV hM_PP hl hpi)
  · exact (modMaxIdeal F l).mul_mem_left _ (hU₀ a j (lt_of_le_of_lt (eU.monotone hji) hip))

private theorem block_ldu_decomp_eq {α : Type*} [CommRing α] {m k : ℕ}
    (Mb : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) α) (hdet : IsUnit Mb.toBlocks₂₂.det) :
    let U₀ := Mb.toBlocks₂₂⁻¹ * Mb.toBlocks₂₁
    let V := Mb.toBlocks₁₂ * Mb.toBlocks₂₂⁻¹
    let gammaU := Mb.toBlocks₁₁ - V * Mb.toBlocks₂₂ * U₀
    Matrix.fromBlocks (gammaU + V * Mb.toBlocks₂₂ * U₀) (V * Mb.toBlocks₂₂)
      (Mb.toBlocks₂₂ * U₀) Mb.toBlocks₂₂ = Mb := by
  dsimp only
  rw [Matrix.mul_assoc Mb.toBlocks₁₂ _ Mb.toBlocks₂₂, Matrix.nonsing_inv_mul _ hdet,
    Matrix.mul_one, sub_add_cancel, ← Matrix.mul_assoc Mb.toBlocks₂₂,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.fromBlocks_toBlocks]

/-- Block LDU decomposition equivalence on `iwahoriModSet F n l` for `Fin n = U ∪ P`. -/
noncomputable def blockLDUEquiv {n m k l : ℕ} (hl : 1 ≤ l)
    {U P : Finset (Fin n)} (hdisj : Disjoint U P) (hcov : U ∪ P = Finset.univ)
    (eU : Fin m ≃o U) (eP : Fin k ≃o P) :
    {M : modMat F n n l // M ∈ iwahoriModSet F n l} ≃
      iwahoriU0Set F eU eP l × {M_PP : modMat F k k l // M_PP ∈ iwahoriModSet F k l} ×
        iwahoriV0Set F eU eP l × {gammaU : modMat F m m l // gammaU ∈ iwahoriModSet F m l} := by
  let e := blockPartitionEquiv hdisj hcov eU eP
  refine ⟨fun M ↦ ?_, fun ⟨U₀, M_PP, V, gammaU⟩ ↦ ?_, fun M ↦ ?_, fun ⟨U₀, M_PP, V, gammaU⟩ ↦ ?_⟩
  · have hM := (mem_iwahoriModSet_iff_entries hl).mp M.2
    let Mb := M.1.submatrix e e
    have hM₂₂ : Mb.toBlocks₂₂ ∈ iwahoriModSet F k l := (mem_iwahoriModSet_iff_entries hl).mpr
      ⟨fun a b hba ↦ hM.1 _ _ (eP.strictMono hba), fun a ↦ hM.2 _⟩
    have hM₂₂_inv := (inv_mem_iwahoriModSet hM₂₂).1
    let U₀ := Mb.toBlocks₂₂⁻¹ * Mb.toBlocks₂₁; let V := Mb.toBlocks₁₂ * Mb.toBlocks₂₂⁻¹
    let gammaU := Mb.toBlocks₁₁ - V * Mb.toBlocks₂₂ * U₀
    have hU₀ : ∀ a j, (eU j).1 < (eP a).1 → U₀ a j ∈ modMaxIdeal F l := fun _ _ hja ↦
      mul_U0_mem_modMaxIdeal eU eP hM₂₂_inv hl (fun _ _ hjc ↦ hM.1 _ _ hjc) hja
    have hV : ∀ i b, (eP b).1 < (eU i).1 → V i b ∈ modMaxIdeal F l := fun _ _ hbi ↦
      V_mul_mem_modMaxIdeal eU eP (fun _ _ hci ↦ hM.1 _ _ hci) hM₂₂_inv hl hbi
    have hgammaU : gammaU ∈ iwahoriModSet F m l := (mem_iwahoriModSet_iff_entries hl).mpr
      ⟨fun i j hji ↦ (modMaxIdeal F l).sub_mem (hM.1 _ _ (eU.strictMono hji))
        (vmu_mem_modMaxIdeal hdisj eU eP hV hM₂₂ hl hU₀ hji.le),
       fun i ↦ isUnit_sub_of_isUnit_of_mem_modMaxIdeal hl (hM.2 _)
        (vmu_mem_modMaxIdeal hdisj eU eP hV hM₂₂ hl hU₀ le_rfl)⟩
    exact ⟨⟨U₀, hU₀⟩, ⟨Mb.toBlocks₂₂, hM₂₂⟩, ⟨V, hV⟩, ⟨gammaU, hgammaU⟩⟩
  · let Mb := Matrix.fromBlocks (gammaU.1 + V.1 * M_PP.1 * U₀.1) (V.1 * M_PP.1)
      (M_PP.1 * U₀.1) M_PP.1
    have hM_PP := (mem_iwahoriModSet_iff_entries hl).mp M_PP.2
    have hgammaU := (mem_iwahoriModSet_iff_entries hl).mp gammaU.2
    refine ⟨Mb.submatrix e.symm e.symm, (mem_iwahoriModSet_iff_entries hl).mpr ⟨?_, ?_⟩⟩
    · intro x y hyx; simp only [Matrix.submatrix_apply]
      have hlt : e (e.symm y) < e (e.symm x) := by simpa using hyx
      rcases hx : e.symm x with i | a <;> rcases hy : e.symm y with j | b <;>
        rw [hx, hy] at hlt
      · have hji : j < i := eU.strictMono.lt_iff_lt.mp hlt
        simpa [Mb] using (modMaxIdeal F l).add_mem (hgammaU.1 i j hji)
          (vmu_mem_modMaxIdeal hdisj eU eP V.2 M_PP.2 hl U₀.2 hji.le)
      · simpa [Mb] using V_mul_mem_modMaxIdeal eU eP V.2 M_PP.2 hl hlt
      · simpa [Mb] using mul_U0_mem_modMaxIdeal eU eP M_PP.2 hl U₀.2 hlt
      · simpa [Mb] using hM_PP.1 a b (eP.strictMono.lt_iff_lt.mp hlt)
    · intro x; simp only [Matrix.submatrix_apply]
      rcases hx : e.symm x with i | a
      · simpa [Mb] using isUnit_add_of_isUnit_of_mem_modMaxIdeal hl (hgammaU.2 i)
          (vmu_mem_modMaxIdeal hdisj eU eP V.2 M_PP.2 hl U₀.2 le_rfl)
      · simpa [Mb] using hM_PP.2 a
  · apply Subtype.ext; dsimp only
    have hM := (mem_iwahoriModSet_iff_entries hl).mp M.2
    have hM₂₂ : (M.1.submatrix e e).toBlocks₂₂ ∈ iwahoriModSet F k l :=
      (mem_iwahoriModSet_iff_entries hl).mpr
        ⟨fun a b hba ↦ hM.1 _ _ (eP.strictMono hba), fun a ↦ hM.2 _⟩
    rw [block_ldu_decomp_eq _ (inv_mem_iwahoriModSet hM₂₂).2]; ext x y; simp
  · rcases U₀ with ⟨U₀, hU₀⟩; rcases M_PP with ⟨M_PP, hM_PP⟩
    rcases V with ⟨V, hV⟩; rcases gammaU with ⟨gammaU, hgammaU⟩
    have hdet := (inv_mem_iwahoriModSet hM_PP).2
    let Mb := Matrix.fromBlocks (gammaU + V * M_PP * U₀) (V * M_PP) (M_PP * U₀) M_PP
    have hsub : (Mb.submatrix e.symm e.symm).submatrix e e = Mb := by ext a b; simp
    simp only [Prod.mk.injEq, Subtype.ext_iff]; refine ⟨?_, ?_, ?_, ?_⟩
    · change ((Mb.submatrix e.symm e.symm).submatrix e e).toBlocks₂₂⁻¹ *
        ((Mb.submatrix e.symm e.symm).submatrix e e).toBlocks₂₁ = U₀
      rw [hsub]; simp only [Mb, Matrix.toBlocks_fromBlocks₂₂, Matrix.toBlocks_fromBlocks₂₁,
        ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    · change ((Mb.submatrix e.symm e.symm).submatrix e e).toBlocks₂₂ = M_PP; rw [hsub]; rfl
    · change ((Mb.submatrix e.symm e.symm).submatrix e e).toBlocks₁₂ *
        ((Mb.submatrix e.symm e.symm).submatrix e e).toBlocks₂₂⁻¹ = V
      rw [hsub]; simp only [Mb, Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    · change ((Mb.submatrix e.symm e.symm).submatrix e e).toBlocks₁₁ - _ = gammaU
      rw [hsub]; simp only [Mb, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
        Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc M_PP M_PP⁻¹, Matrix.mul_nonsing_inv M_PP hdet, Matrix.one_mul,
        ← Matrix.mul_assoc M_PP M_PP⁻¹, Matrix.mul_nonsing_inv M_PP hdet, Matrix.one_mul,
        add_sub_cancel_right]

theorem block_congr_iff {n m k l : ℕ} (hl : 1 ≤ l)
    {U P : Finset (Fin n)} (hdisj : Disjoint U P) (hcov : U ∪ P = Finset.univ)
    (eU : Fin m ≃o U) (eP : Fin k ≃o P)
    {Sbar : modMat F n n l} {SUbar : modMat F m m l} {SPbar : modMat F k k l}
    (hS_blk : Sbar.submatrix (blockPartitionEquiv hdisj hcov eU eP)
        (blockPartitionEquiv hdisj hcov eU eP) = Matrix.fromBlocks SUbar 0 0 SPbar)
    (hSU_sym : SUbarᵀ = SUbar) (hSP_sym : SPbarᵀ = SPbar) (hSP_unit : IsUnit SPbar.det)
    (M : {M : modMat F n n l // M ∈ iwahoriModSet F n l}) :
    let d := blockLDUEquiv hl hdisj hcov eU eP M
    let U₀ := d.1.1; let M_PP := d.2.1.1; let V := d.2.2.1.1; let gammaU := d.2.2.2.1
    M.1 * Sbar * M.1ᵀ = Sbar ↔
      M_PP * (SPbar + U₀ * SUbar * U₀ᵀ) * M_PPᵀ = SPbar ∧
      V = -(gammaU * SUbar * U₀ᵀ * M_PPᵀ * SPbar⁻¹) ∧
      gammaU * (SUbar - SUbar * U₀ᵀ * (SPbar + U₀ * SUbar * U₀ᵀ)⁻¹ * U₀ * SUbar) * gammaUᵀ =
        SUbar := by
  intro d U₀ M_PP V gammaU; let e := blockPartitionEquiv hdisj hcov eU eP
  let Sblk := Matrix.fromBlocks SUbar 0 0 SPbar
  have hM_PP_det : IsUnit M_PP.det := (inv_mem_iwahoriModSet d.2.1.2).2
  have hMb : M.1.submatrix e e =
      Matrix.fromBlocks (gammaU + V * M_PP * U₀) (V * M_PP) (M_PP * U₀) M_PP :=
    (block_ldu_decomp_eq (M.1.submatrix e e) hM_PP_det).symm
  have hSP_inv_sym : (SPbar⁻¹)ᵀ = SPbar⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSP_sym]
  let LV : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) (modRing F l) := Matrix.fromBlocks 1 V 0 1
  let LnegV : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) (modRing F l) :=
    Matrix.fromBlocks 1 (-V) 0 1
  have hLV_mul' : LV * LnegV = 1 := by
    simp [LnegV, LV, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hLnegV_M : LnegV * M.1.submatrix e e = Matrix.fromBlocks gammaU 0 (M_PP * U₀) M_PP := by
    rw [hMb]; simp only [LnegV, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul,
      Matrix.neg_mul, zero_add]
    congr 1; · simp only [Matrix.mul_assoc, add_neg_cancel_right]
    · exact add_neg_cancel _
  have hLHS : LnegV * (M.1.submatrix e e * Sblk * (M.1.submatrix e e)ᵀ) * LnegVᵀ =
      Matrix.fromBlocks (gammaU * SUbar * gammaUᵀ) (gammaU * SUbar * U₀ᵀ * M_PPᵀ)
        (M_PP * U₀ * SUbar * gammaUᵀ) (M_PP * (SPbar + U₀ * SUbar * U₀ᵀ) * M_PPᵀ) := by
    have htrans : (M.1.submatrix e e)ᵀ * LnegVᵀ =
        Matrix.fromBlocks gammaUᵀ (U₀ᵀ * M_PPᵀ) 0 M_PPᵀ := by
      rw [← Matrix.transpose_mul, hLnegV_M, Matrix.fromBlocks_transpose, Matrix.transpose_mul,
        Matrix.transpose_zero]
    have h12 : Matrix.fromBlocks gammaU 0 (M_PP * U₀) M_PP * Sblk =
        Matrix.fromBlocks (gammaU * SUbar) 0 (M_PP * U₀ * SUbar) (M_PP * SPbar) := by
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [show LnegV * (M.1.submatrix e e * Sblk * (M.1.submatrix e e)ᵀ) * LnegVᵀ =
        (LnegV * M.1.submatrix e e) * Sblk * ((M.1.submatrix e e)ᵀ * LnegVᵀ) by
        simp only [Matrix.mul_assoc], hLnegV_M, h12, htrans, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_add, Matrix.add_mul]
    congr 1 <;> simp only [Matrix.mul_assoc]; rw [add_comm]
  have hRHS : LnegV * Sblk * LnegVᵀ =
      Matrix.fromBlocks (SUbar + V * SPbar * Vᵀ) (-V * SPbar) (-SPbar * Vᵀ) SPbar := by
    simp only [LnegV, Sblk, Matrix.fromBlocks_transpose, Matrix.transpose_one,
      Matrix.transpose_zero, Matrix.transpose_neg, Matrix.fromBlocks_multiply, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg]
  have hBinv : M_PP * (SPbar + U₀ * SUbar * U₀ᵀ) * M_PPᵀ = SPbar →
      (SPbar + U₀ * SUbar * U₀ᵀ)⁻¹ = M_PPᵀ * SPbar⁻¹ * M_PP := fun h11 ↦ by
    apply Matrix.inv_eq_right_inv
    have hmul : (SPbar + U₀ * SUbar * U₀ᵀ) * M_PPᵀ = M_PP⁻¹ * SPbar := by
      have h1 := congrArg (M_PP⁻¹ * ·) h11
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc M_PP⁻¹, Matrix.nonsing_inv_mul _ hM_PP_det,
        Matrix.one_mul] at h1; exact h1
    calc (SPbar + U₀ * SUbar * U₀ᵀ) * (M_PPᵀ * SPbar⁻¹ * M_PP)
        = ((SPbar + U₀ * SUbar * U₀ᵀ) * M_PPᵀ) * SPbar⁻¹ * M_PP := by simp only [Matrix.mul_assoc]
      _ = M_PP⁻¹ * SPbar * SPbar⁻¹ * M_PP := by rw [hmul]
      _ = M_PP⁻¹ * (SPbar * SPbar⁻¹) * M_PP := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hSP_unit, Matrix.mul_one, Matrix.nonsing_inv_mul _ hM_PP_det]
  have hVSV_eq (h11 : M_PP * (SPbar + U₀ * SUbar * U₀ᵀ) * M_PPᵀ = SPbar)
      (hV_eq : V = -(gammaU * SUbar * U₀ᵀ * M_PPᵀ * SPbar⁻¹)) :
      V * SPbar * Vᵀ = gammaU * SUbar * U₀ᵀ * (SPbar + U₀ * SUbar * U₀ᵀ)⁻¹ * U₀ * SUbar *
        gammaUᵀ := by
    rw [hBinv h11]; simp only [hV_eq, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.transpose_mul, Matrix.transpose_transpose, hSU_sym, hSP_inv_sym, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc SPbar⁻¹ SPbar, Matrix.nonsing_inv_mul _ hSP_unit, Matrix.one_mul]
  have hcongr_sub : M.1 * Sbar * M.1ᵀ = Sbar ↔
      M.1.submatrix e e * Sblk * (M.1.submatrix e e)ᵀ = Sblk := by
    dsimp only [Sblk]; rw [← hS_blk]; have ht : (M.1.submatrix e e)ᵀ = M.1ᵀ.submatrix e e := rfl
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := congrArg (fun X ↦ X.submatrix e e) h
      rwa [submatrix_mul_submatrix, submatrix_mul_submatrix, ← ht] at h1
    · have h1 := congrArg (fun X ↦ X.submatrix e.symm e.symm) h
      rw [ht, ← submatrix_mul_submatrix, ← submatrix_mul_submatrix] at h1
      dsimp only [e] at h1; simpa using h1
  rw [hcongr_sub]; refine ⟨fun h ↦ ?_, fun ⟨h11, hV_eq, h00'⟩ ↦ ?_⟩
  · have hconj := congrArg (fun X ↦ LnegV * X * LnegVᵀ) h; rw [hLHS, hRHS] at hconj
    have h11 : M_PP * (SPbar + U₀ * SUbar * U₀ᵀ) * M_PPᵀ = SPbar := congrArg Matrix.toBlocks₂₂ hconj
    have h01 : gammaU * SUbar * U₀ᵀ * M_PPᵀ = -V * SPbar := congrArg Matrix.toBlocks₁₂ hconj
    have h00 : gammaU * SUbar * gammaUᵀ = SUbar + V * SPbar * Vᵀ := congrArg Matrix.toBlocks₁₁ hconj
    have hV_eq : V = -(gammaU * SUbar * U₀ᵀ * M_PPᵀ * SPbar⁻¹) := neg_eq_iff_eq_neg.mp (by
      calc -V = (-V * SPbar) * SPbar⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSP_unit, Matrix.mul_one]
        _ = (gammaU * SUbar * U₀ᵀ * M_PPᵀ) * SPbar⁻¹ := by rw [← h01])
    refine ⟨h11, hV_eq, ?_⟩
    rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
    have hv := hVSV_eq h11 hV_eq; simp only [Matrix.mul_assoc] at hv
    rw [← hv, show gammaU * (SUbar * gammaUᵀ) = gammaU * SUbar * gammaUᵀ from
      (Matrix.mul_assoc _ _ _).symm, h00, ← Matrix.mul_assoc V SPbar Vᵀ, add_sub_cancel_right]
  · have h01 : gammaU * SUbar * U₀ᵀ * M_PPᵀ = -V * SPbar := by
      rw [hV_eq, neg_neg, Matrix.mul_assoc _ SPbar⁻¹ SPbar, Matrix.nonsing_inv_mul _ hSP_unit,
        Matrix.mul_one]
    have h10 : M_PP * U₀ * SUbar * gammaUᵀ = -SPbar * Vᵀ := by
      have h01T := congrArg Matrix.transpose h01
      simp only [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose,
        hSU_sym, hSP_sym] at h01T; simpa [Matrix.mul_assoc] using h01T
    have h00 : gammaU * SUbar * gammaUᵀ = SUbar + V * SPbar * Vᵀ := by
      have h00'' : gammaU * (SUbar * gammaUᵀ) - V * (SPbar * Vᵀ) = SUbar := by
        rw [← Matrix.mul_assoc V, hVSV_eq h11 hV_eq]
        simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using h00'
      exact eq_add_of_sub_eq (by simpa [Matrix.mul_assoc] using h00'')
    have hconj : LnegV * (M.1.submatrix e e * Sblk * (M.1.submatrix e e)ᵀ) * LnegVᵀ =
        LnegV * Sblk * LnegVᵀ := by rw [hLHS, hRHS, h00, h01, h10, h11]
    have hLnegT : LnegVᵀ * LVᵀ = 1 := by rw [← Matrix.transpose_mul, hLV_mul', Matrix.transpose_one]
    calc M.1.submatrix e e * Sblk * (M.1.submatrix e e)ᵀ
        = (LV * LnegV) * (M.1.submatrix e e * Sblk * (M.1.submatrix e e)ᵀ) * (LnegVᵀ * LVᵀ) := by
          rw [hLV_mul', hLnegT, Matrix.one_mul, Matrix.mul_one]
      _ = LV * (LnegV * (M.1.submatrix e e * Sblk * (M.1.submatrix e e)ᵀ) * LnegVᵀ) * LVᵀ := by
          simp only [Matrix.mul_assoc]
      _ = LV * (LnegV * Sblk * LnegVᵀ) * LVᵀ := by rw [hconj]
      _ = (LV * LnegV) * Sblk * (LnegVᵀ * LVᵀ) := by simp only [Matrix.mul_assoc]
      _ = Sblk := by rw [hLV_mul', hLnegT, Matrix.one_mul, Matrix.mul_one]

variable (F) in
/-- $P \times P$ block congruence stabilizer fiber for fixed `U₀`. -/
abbrev iwahoriPPStabSet {m k l : ℕ} (SUbar : modMat F m m l) (SPbar : modMat F k k l)
    (U₀ : modMat F k m l) :=
  {M_PP : modMat F k k l //
    M_PP ∈ iwahoriModSet F k l ∧ M_PP * (SPbar + U₀ * SUbar * U₀ᵀ) * M_PPᵀ = SPbar}

variable (F) in
/-- $U \times U$ Schur-complement congruence stabilizer fiber for fixed `U₀`. -/
abbrev iwahoriUUStabSet {m k l : ℕ} (SUbar : modMat F m m l) (SPbar : modMat F k k l)
    (U₀ : modMat F k m l) :=
  {gammaU : modMat F m m l // gammaU ∈ iwahoriModSet F m l ∧
    gammaU * (SUbar - SUbar * U₀ᵀ * (SPbar + U₀ * SUbar * U₀ᵀ)⁻¹ * U₀ * SUbar) * gammaUᵀ =
      SUbar}

private theorem sigma_mk_eq_of_eq {α β γ : Type*} {P : α → β → Prop} {Q : α → γ → Prop}
    {x x' : α} {y y' : β} {z z' : γ} (hx : x = x') (hy : y = y') (hz : z = z')
    (hp : P x y) (hp' : P x' y') (hq : Q x z) (hq' : Q x' z') :
    (⟨x, ⟨y, hp⟩, ⟨z, hq⟩⟩ : Σ a : α, {b : β // P a b} × {c : γ // Q a c}) =
      ⟨x', ⟨y', hp'⟩, ⟨z', hq'⟩⟩ := by
  subst hx hy hz; rfl

theorem card_iwahoriStabModSet_block {n m k l : ℕ} (hl : 1 ≤ l)
    {U P : Finset (Fin n)} (hdisj : Disjoint U P) (hcov : U ∪ P = Finset.univ)
    (eU : Fin m ≃o U) (eP : Fin k ≃o P)
    (S_mat : Matrix (Fin n) (Fin n) 𝒪[F]) (S_U_mat : Matrix (Fin m) (Fin m) 𝒪[F])
    (S_P_mat : Matrix (Fin k) (Fin k) 𝒪[F])
    (hS_blk : (S_mat.map (Ideal.Quotient.mk (𝓂[F] ^ l))).submatrix
        (blockPartitionEquiv hdisj hcov eU eP) (blockPartitionEquiv hdisj hcov eU eP) =
      Matrix.fromBlocks (S_U_mat.map (Ideal.Quotient.mk (𝓂[F] ^ l))) 0 0
        (S_P_mat.map (Ideal.Quotient.mk (𝓂[F] ^ l))))
    (hS_U_sym : S_U_matᵀ = S_U_mat) (hS_P_sym : S_P_matᵀ = S_P_mat)
    (hS_P_unit : IsUnit (S_P_mat.map (Ideal.Quotient.mk (𝓂[F] ^ l))).det)
    (hV_auto : ∀ (U₀ : iwahoriU0Set F eU eP l)
      (M_PP : iwahoriPPStabSet F (S_U_mat.map (Ideal.Quotient.mk (𝓂[F] ^ l)))
        (S_P_mat.map (Ideal.Quotient.mk (𝓂[F] ^ l))) U₀.1)
      (gammaU : iwahoriUUStabSet F (S_U_mat.map (Ideal.Quotient.mk (𝓂[F] ^ l)))
        (S_P_mat.map (Ideal.Quotient.mk (𝓂[F] ^ l))) U₀.1),
      ∀ i b, (eP b).1 < (eU i).1 →
        (-(gammaU.1 * S_U_mat.map (Ideal.Quotient.mk (𝓂[F] ^ l)) * U₀.1ᵀ * M_PP.1ᵀ *
          (S_P_mat.map (Ideal.Quotient.mk (𝓂[F] ^ l)))⁻¹)) i b ∈ modMaxIdeal F l)
    {K_P : ℕ}
    (h_card_PP : ∀ U₀ : iwahoriU0Set F eU eP l,
      Nat.card (iwahoriPPStabSet F (S_U_mat.map (Ideal.Quotient.mk (𝓂[F] ^ l)))
        (S_P_mat.map (Ideal.Quotient.mk (𝓂[F] ^ l))) U₀.1) = K_P)
    (h_card_UU : ∀ U₀ : iwahoriU0Set F eU eP l,
      Nat.card (iwahoriUUStabSet F (S_U_mat.map (Ideal.Quotient.mk (𝓂[F] ^ l)))
        (S_P_mat.map (Ideal.Quotient.mk (𝓂[F] ^ l))) U₀.1) =
      Nat.card (iwahoriStabModSet F m l S_U_mat)) :
    Nat.card (iwahoriStabModSet F n l S_mat) =
      Nat.card (iwahoriU0Set F eU eP l) * K_P * Nat.card (iwahoriStabModSet F m l S_U_mat) := by
  have := finite_quotient_maximalIdeal_pow (F := F) l
  let modQ := Ideal.Quotient.mk (𝓂[F] ^ l)
  let SUbar := S_U_mat.map modQ; let SPbar := S_P_mat.map modQ
  have hSU_sym : SUbarᵀ = SUbar := by rw [← Matrix.transpose_map, hS_U_sym]
  have hSP_sym : SPbarᵀ = SPbar := by rw [← Matrix.transpose_map, hS_P_sym]
  generalize hld : blockLDUEquiv (F := F) hl hdisj hcov eU eP = ld
  let SigT := Σ U₀ : iwahoriU0Set F eU eP l,
    iwahoriPPStabSet F SUbar SPbar U₀.1 × iwahoriUUStabSet F SUbar SPbar U₀.1
  have hequiv : iwahoriStabModSet F n l S_mat ≃ SigT :=
    { toFun := fun M ↦
        let hM2 := mem_iwahoriStabModSet_iff.mp M.2; let d := ld ⟨M.1, hM2.1⟩
        have hc : d.2.1.1 * (SPbar + d.1.1 * SUbar * d.1.1ᵀ) * d.2.1.1ᵀ = SPbar ∧
            d.2.2.1.1 = -(d.2.2.2.1 * SUbar * d.1.1ᵀ * d.2.1.1ᵀ * SPbar⁻¹) ∧
            d.2.2.2.1 * (SUbar - SUbar * d.1.1ᵀ * (SPbar + d.1.1 * SUbar * d.1.1ᵀ)⁻¹ *
              d.1.1 * SUbar) * d.2.2.2.1ᵀ = SUbar := by
          simpa only [d, ← hld, modQ, SUbar, SPbar] using
            (block_congr_iff hl hdisj hcov eU eP hS_blk hSU_sym hSP_sym hS_P_unit
              ⟨M.1, hM2.1⟩).mp hM2.2
        ⟨d.1, ⟨d.2.1.1, d.2.1.2, hc.1⟩, ⟨d.2.2.2.1, d.2.2.2.2, hc.2.2⟩⟩
      invFun := fun ⟨U₀, M_PP, gammaU⟩ ↦
        let tup := (U₀, ⟨M_PP.1, M_PP.2.1⟩, ⟨_, hV_auto U₀ M_PP gammaU⟩, ⟨gammaU.1, gammaU.2.1⟩)
        let M := ld.symm tup
        ⟨M.1, mem_iwahoriStabModSet_iff.mpr ⟨M.2,
          (block_congr_iff hl hdisj hcov eU eP hS_blk hSU_sym hSP_sym hS_P_unit M).mpr (by
            have hr : ld M = tup := ld.right_inv tup
            rw [hld, hr]; exact ⟨M_PP.2.2, rfl, gammaU.2.2⟩)⟩⟩
      left_inv := fun M ↦ by
        apply Subtype.ext; dsimp only
        let hM2 := mem_iwahoriStabModSet_iff.mp M.2; let d := ld ⟨M.1, hM2.1⟩
        have hc : d.2.1.1 * (SPbar + d.1.1 * SUbar * d.1.1ᵀ) * d.2.1.1ᵀ = SPbar ∧
            d.2.2.1.1 = -(d.2.2.2.1 * SUbar * d.1.1ᵀ * d.2.1.1ᵀ * SPbar⁻¹) ∧
            d.2.2.2.1 * (SUbar - SUbar * d.1.1ᵀ * (SPbar + d.1.1 * SUbar * d.1.1ᵀ)⁻¹ *
              d.1.1 * SUbar) * d.2.2.2.1ᵀ = SUbar := by
          simpa only [d, ← hld, modQ, SUbar, SPbar] using
            (block_congr_iff hl hdisj hcov eU eP hS_blk hSU_sym hSP_sym hS_P_unit
              ⟨M.1, hM2.1⟩).mp hM2.2
        have hVeq : d.2.2.1 = ⟨-(d.2.2.2.1 * SUbar * d.1.1ᵀ * d.2.1.1ᵀ * SPbar⁻¹),
            hV_auto d.1 ⟨d.2.1.1, d.2.1.2, hc.1⟩ ⟨d.2.2.2.1, d.2.2.2.2, hc.2.2⟩⟩ :=
          Subtype.ext hc.2.1
        change (ld.symm (d.1, ⟨d.2.1.1, d.2.1.2⟩, ⟨_, _⟩, ⟨d.2.2.2.1, d.2.2.2.2⟩)).1 = M.1
        rw [← hVeq]; exact congrArg Subtype.val (ld.left_inv ⟨M.1, hM2.1⟩)
      right_inv := fun ⟨U₀, M_PP, gammaU⟩ ↦ by
        let tup : iwahoriU0Set F eU eP l × { M // M ∈ iwahoriModSet F k l } ×
            iwahoriV0Set F eU eP l × { M // M ∈ iwahoriModSet F m l } :=
          (U₀, ⟨M_PP.1, M_PP.2.1⟩, ⟨_, hV_auto U₀ M_PP gammaU⟩, ⟨gammaU.1, gammaU.2.1⟩)
        have hr : ∀ (hM : (ld.symm tup).1 ∈ iwahoriModSet F n l),
            ld ⟨(ld.symm tup).1, hM⟩ = tup := fun _ ↦
          (congrArg ld (Subtype.ext rfl)).trans (ld.right_inv tup)
        dsimp only
        refine sigma_mk_eq_of_eq
          (P := fun (x : iwahoriU0Set F eU eP l) (y : modMat F k k l) ↦
            y ∈ iwahoriModSet F k l ∧ y * (SPbar + x.1 * SUbar * x.1ᵀ) * yᵀ = SPbar)
          (Q := fun (x : iwahoriU0Set F eU eP l) (z : modMat F m m l) ↦
            z ∈ iwahoriModSet F m l ∧
              z * (SUbar - SUbar * x.1ᵀ * (SPbar + x.1 * SUbar * x.1ᵀ)⁻¹ * x.1 * SUbar) * zᵀ =
                SUbar)
          ?_ ?_ ?_ _ M_PP.2 _ gammaU.2
        · exact congrArg Prod.fst (hr _)
        · exact congrArg (fun p ↦ p.2.1.1) (hr _)
        · exact congrArg (fun p ↦ p.2.2.2.1) (hr _) }
  have : Fintype (iwahoriU0Set F eU eP l) := Fintype.ofFinite _
  rw [Nat.card_congr hequiv, Nat.card_sigma (β := fun U₀ : iwahoriU0Set F eU eP l ↦
    iwahoriPPStabSet F SUbar SPbar U₀.1 × iwahoriUUStabSet F SUbar SPbar U₀.1)]
  have hfib : ∀ U₀ : iwahoriU0Set F eU eP l,
      Nat.card (iwahoriPPStabSet F SUbar SPbar U₀.1 × iwahoriUUStabSet F SUbar SPbar U₀.1) =
        K_P * Nat.card (iwahoriStabModSet F m l S_U_mat) := fun U₀ ↦ by
    rw [Nat.card_prod, h_card_PP U₀, h_card_UU U₀]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]; ring

theorem natCard_iwahoriU0Set {n m k l : ℕ} (hl : 1 ≤ l)
    {U P : Finset (Fin n)} (eU : Fin m ≃o U) (eP : Fin k ≃o P) :
    Nat.card (iwahoriU0Set F eU eP l) =
      Nat.card 𝓀[F] ^ (l * (k * m) -
        (Finset.univ.filter fun p : Fin k × Fin m ↦ (eU p.2).1 < (eP p.1).1).card) := by
  have := finite_quotient_maximalIdeal_pow (F := F) l
  let Fiber (p : Fin k × Fin m) :=
    {r : modRing F l // (eU p.2).1 < (eP p.1).1 → r ∈ modMaxIdeal F l}
  let eMat : iwahoriU0Set F eU eP l ≃ (∀ p : Fin k × Fin m, Fiber p) :=
    { toFun := fun ⟨U₀, hU₀⟩ p ↦ ⟨U₀ p.1 p.2, fun hp ↦ hU₀ p.1 p.2 hp⟩
      invFun := fun f ↦ ⟨Matrix.of fun a j ↦ (f (a, j)).1, fun a j h ↦ (f (a, j)).2 h⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun f ↦ by ext p; rfl }
  have hfib_card : ∀ p : Fin k × Fin m, Nat.card (Fiber p) =
      Nat.card 𝓀[F] ^ (if (eU p.2).1 < (eP p.1).1 then l - 1 else l) := fun p ↦ by
    by_cases hp : (eU p.2).1 < (eP p.1).1 <;> simp only [hp, ↓reduceIte]
    · exact (Nat.card_congr (⟨fun x ↦ ⟨x.1, x.2 hp⟩, fun x ↦ ⟨x.1, fun _ ↦ x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ : Fiber p ≃ modMaxIdeal F l)).trans (natCard_modMaxIdeal hl)
    · exact (Nat.card_congr (⟨fun x ↦ x.1, fun r ↦ ⟨r, fun h ↦ (hp h).elim⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ : Fiber p ≃ modRing F l)).trans
        (natCard_quotient_maximalIdeal_pow l)
  have : ∀ p, Fintype (Fiber p) := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_congr eMat, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp_rw [← Nat.card_eq_fintype_card, hfib_card, Finset.prod_pow_eq_pow_sum]; congr 1
  have hsum : (∑ p : Fin k × Fin m, if (eU p.2).1 < (eP p.1).1 then l - 1 else l) +
      (Finset.univ.filter fun p : Fin k × Fin m ↦ (eU p.2).1 < (eP p.1).1).card = l * (k * m) := by
    calc _ = ∑ p : Fin k × Fin m, ((if (eU p.2).1 < (eP p.1).1 then l - 1 else l) +
          (if (eU p.2).1 < (eP p.1).1 then 1 else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
      _ = ∑ _p : Fin k × Fin m, l := Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> omega
      _ = l * (k * m) := by simp [Finset.sum_const, Fintype.card_prod, mul_comm]
  omega

theorem card_stab_congr_right {n l : ℕ} {Y₁bar Y₂bar Rbar : modMat F n n l}
    (hR : Rbar ∈ iwahoriModSet F n l) (hconj : Rbar * Y₂bar * Rbarᵀ = Y₁bar) :
    Nat.card {M : modMat F n n l // M ∈ iwahoriModSet F n l ∧ M * Y₁bar * Mᵀ = Y₂bar} =
      Nat.card {M : modMat F n n l // M ∈ iwahoriModSet F n l ∧ M * Y₂bar * Mᵀ = Y₂bar} := by
  have ⟨hRinv, hRdet⟩ := inv_mem_iwahoriModSet hR
  have hRmul : Rbar * Rbar⁻¹ = 1 := Matrix.mul_nonsing_inv _ hRdet
  have hRinv_mul : Rbar⁻¹ * Rbar = 1 := Matrix.nonsing_inv_mul _ hRdet
  have hRT : Rbarᵀ * (Rbar⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hRinv_mul, Matrix.transpose_one]
  have hinv_conj : Rbar⁻¹ * Y₁bar * (Rbar⁻¹)ᵀ = Y₂bar := by
    rw [← hconj]
    calc Rbar⁻¹ * (Rbar * Y₂bar * Rbarᵀ) * (Rbar⁻¹)ᵀ
        = (Rbar⁻¹ * Rbar) * Y₂bar * (Rbarᵀ * (Rbar⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = Y₂bar := by rw [hRinv_mul, hRT, Matrix.one_mul, Matrix.mul_one]
  refine Nat.card_congr
    ⟨fun M ↦ ⟨M.1 * Rbar, mul_mem_iwahoriModSet M.2.1 hR, by
        calc M.1 * Rbar * Y₂bar * (M.1 * Rbar)ᵀ
            = M.1 * (Rbar * Y₂bar * Rbarᵀ) * M.1ᵀ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = Y₂bar := hconj.symm ▸ M.2.2⟩,
     fun M ↦ ⟨M.1 * Rbar⁻¹, mul_mem_iwahoriModSet M.2.1 hRinv, by
        calc M.1 * Rbar⁻¹ * Y₁bar * (M.1 * Rbar⁻¹)ᵀ
            = M.1 * (Rbar⁻¹ * Y₁bar * (Rbar⁻¹)ᵀ) * M.1ᵀ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = Y₂bar := hinv_conj.symm ▸ M.2.2⟩,
     fun M ↦ Subtype.ext (by dsimp only; rw [Matrix.mul_assoc, hRmul, Matrix.mul_one]),
     fun M ↦ Subtype.ext (by dsimp only; rw [Matrix.mul_assoc, hRinv_mul, Matrix.mul_one])⟩

end BlockLDU

end IsNonarchimedeanLocalField
