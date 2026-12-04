module

public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import TauCeti.Algebra.Colimit.DirectLimit
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular

/-!
# Orderability of Upper-Unitriangular Matrix Groups and Direct Limits

This file develops bi-orderability, left-orderability, commutator witnesses, and direct-limit
orderability for upper-unitriangular matrix groups $U_n(R)$ over linearly ordered rings:

1. **Superdiagonal bi-order (`superdiagBiPositiveCone`)**: ordering non-identity elements of
   $U_n(R)$ by the sign of the nonzero strictly upper-triangular entry at the lexicographically
   minimal pair $(j - i, i)$ produces a genuine conjugation-invariant bi-positive cone on
   `upperUnitriangularGroup (Fin n) R`, yielding bi-orderability for all finite linearly ordered
   index types (`isBiOrderable`, `isBiOrderable_order`).
2. **Antidiagonal left-order and conjugation failure (`antidiagLeftPositiveCone`)**: ordering by
   the lexicographically minimal pair $(i + j, i)$ yields a genuine left-positive cone
   (`isLeftOrderable_antidiag`), which already fails conjugation invariance at $n = 3$
   (`not_conj_invariant_antidiagLeftPositiveCone_three`,
   `not_exists_biPositiveCone_antidiag_three`).
3. **Elementary transvections and $U_4$ commutator witnesses (`elemTransvection`)**: upper-
   triangular elementary matrices $I + r E_{ij}$ ($i < j$) satisfy additivity, inversion,
   disjoint commutation, adjacent Chevalley commutator formulas, and commuting adjacent
   commutators in $U_4(R)$ (`commute_commutator_elemTransvection_four`).
4. **Infinite upper-unitriangular group (`InfiniteUpperUnitriangular`)**: the direct limit of
   $U_{2n+1}(R)$ under centered block embeddings $A \mapsto \mathrm{diag}(I, A, I)$ admits a
   compatible bi-positive cone (`InfiniteUpperUnitriangular.biPositiveCone`) and is therefore
   bi-orderable (`InfiniteUpperUnitriangular.isBiOrderable`).

## Main declarations

- `PaperLib.UpperUnitriangularGroup.superdiagBiPositiveCone`, `superdiagBiPositiveCone_def`,
  `mem_superdiagBiPositiveCone_iff`, `isBiOrderable`, `isBiOrderable_order`,
  `antidiagLeftPositiveCone`, `antidiagLeftPositiveCone_def`, `mem_antidiagLeftPositiveCone_iff`,
  `isLeftOrderable_antidiag`, `not_conj_invariant_antidiagLeftPositiveCone_three`,
  `exists_conj_notMem_antidiagLeftPositiveCone_three`, `not_exists_biPositiveCone_antidiag_three`.
- `PaperLib.UpperUnitriangularGroup.elemTransvection`, `coe_elemTransvection`,
  `coe_elemTransvection_apply`, `elemTransvection_zero`, `elemTransvection_add`,
  `elemTransvection_inv`, `commute_elemTransvection`, `elemTransvection_one_comm`,
  `commutator_elemTransvection_adjacent`, `elemTransvection_mem_superdiagBiPositiveCone`,
  `elemTransvection_notMem_superdiagBiPositiveCone`, `commute_commutator_elemTransvection_four`,
  `commutator_elemTransvection_four_ne_one`.
- `PaperLib.UpperUnitriangularGroup.embedOddStep`, `embedOddStep_def`, `coe_embedOddStep_apply`,
  `embedOddStep_injective`, `mem_superdiagBiPositiveCone_embedOddStep_iff`, `embedOddSystem`,
  `coe_embedOddSystem_apply`, `embedOddSystem_injective`,
  `mem_superdiagBiPositiveCone_embedOddSystem_iff`, `instDirectedSystemEmbedOddSystem`,
  `InfiniteUpperUnitriangular`, `ofOdd`, `ofOdd_embedOddSystem`, `ofOdd_embedOddStep`,
  `ofOdd_injective`, `InfiniteUpperUnitriangular.biPositiveCone`,
  `InfiniteUpperUnitriangular.biPositiveCone_def`,
  `InfiniteUpperUnitriangular.mem_biPositiveCone_ofOdd_iff`,
  `InfiniteUpperUnitriangular.isBiOrderable`, `InfiniteUpperUnitriangular.instNontrivial`.

## References

- A. Clay and D. Rolfsen, *Ordered Groups and Topology*, Graduate Studies in Mathematics 176,
  American Mathematical Society, Providence, RI, 2016, doi:10.1090/gsm/176.
- A. M. W. Glass, *Partially Ordered Groups*, Series in Algebra 7, World Scientific,
  River Edge, NJ, 1999, doi:10.1142/3811.
-/

public section

open Matrix TauCeti
open scoped commutatorElement

namespace PaperLib.UpperUnitriangularGroup

/-! ### Private matrix-entry and lexicographic-cone helpers -/

private lemma mul_apply_of_lt {n : ℕ} {R : Type*} [Ring R]
    (g h : upperUnitriangularGroup (Fin n) R) {p q : Fin n} (hpq : p < q) :
    (((g * h : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R) p q =
      ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p q +
      ((h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p q +
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ p < k ∧ k < q),
        ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p k *
        ((h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) k q := by
  have hg_tri := UpperUnitriangularGroup.isUpperTriangular g
  have hh_tri := UpperUnitriangularGroup.isUpperTriangular h
  change (((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
      ((h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) p q = _
  rw [Matrix.mul_apply]
  have hsum : ∀ k : Fin n, ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p k *
        ((h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) k q =
      (if k = q then ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p q else 0) +
      (if k = p then ((h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p q else 0) +
      (if p < k ∧ k < q then ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p k *
        ((h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) k q else 0) := by
    intro k; rcases lt_trichotomy k p with hkp | rfl | hpk
    · simp [hg_tri hkp, (hkp.trans hpq).ne, hkp.ne, not_lt.mpr hkp.le]
    · simp [hpq.ne]
    · rcases lt_trichotomy k q with hkq | rfl | hqk
      · simp [hkq.ne, hpk.ne', hpk, hkq]
      · simp [hpq.ne']
      · simp [hh_tri hqk, hqk.ne', (hpq.trans hqk).ne', not_lt.mpr hqk.le]
  rw [Finset.sum_congr rfl fun k _ ↦ hsum k]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_filter]

private lemma exists_min_entry {n : ℕ} {R : Type*} [Ring R]
    {g : upperUnitriangularGroup (Fin n) R} (hg : g ≠ 1) (key : Fin n × Fin n → ℕ ×ₗ ℕ) :
    ∃ i j : Fin n, i < j ∧ ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j ≠ 0 ∧
      ∀ a b : Fin n, a < b → key (a, b) < key (i, j) →
        ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b = 0 := by
  classical
  have hex : ∃ p : Fin n × Fin n, p.1 < p.2 ∧
      ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p.1 p.2 ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hg (UpperUnitriangularGroup.ext fun i j hij ↦
      by simpa [Matrix.one_apply, hij.ne] using hnone ⟨i, j⟩ hij)
  let S := Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p.1 p.2 ≠ 0
  have hS : S.Nonempty := let ⟨p, hp1, hp2⟩ := hex
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp1, hp2⟩⟩
  obtain ⟨⟨i, j⟩, hijS, hmin⟩ := Finset.exists_min_image S key hS
  obtain ⟨hij, hij_ne⟩ := (Finset.mem_filter.mp hijS).2
  refine ⟨i, j, hij, hij_ne, fun a b hab hlt ↦ ?_⟩; by_contra hne
  exact (hmin ⟨a, b⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hne⟩)).not_gt hlt

private lemma inv_apply_eq_neg_of_forall_lt {n : ℕ} {R : Type*} [Ring R]
    {g : upperUnitriangularGroup (Fin n) R} {a b : Fin n} (hab : a < b)
    (hzero : ∀ k : Fin n, a < k → k < b →
      ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a k = 0) :
    (((g⁻¹ : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b =
      -((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b := by
  have h1 : (((g * g⁻¹ : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R) a b = 0 := by
    rw [mul_inv_cancel]; change (1 : Matrix (Fin n) (Fin n) R) a b = 0; simp [hab.ne]
  rw [mul_apply_of_lt g g⁻¹ hab] at h1
  have hsum0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a < k ∧ k < b),
      ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a k *
      (((g⁻¹ : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R) k b = 0 := Finset.sum_eq_zero fun k hk ↦ by
    obtain ⟨hak, hkb⟩ := (Finset.mem_filter.mp hk).2; rw [hzero k hak hkb, zero_mul]
  rw [hsum0, add_zero] at h1; exact eq_neg_of_add_eq_zero_right h1

private lemma lexKey_mul_mem {n : ℕ} {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (key : Fin n × Fin n → ℕ ×ₗ ℕ)
    (hmono : ∀ {a b i j k : Fin n}, a < k → k < b → i < j →
      key (a, b) ≤ key (i, j) → key (a, k) < key (i, j))
    (huniq : ∀ {i₁ j₁ i₂ j₂ : Fin n}, i₁ < j₁ → i₂ < j₂ →
      key (i₁, j₁) = key (i₂, j₂) → i₁ = i₂ ∧ j₁ = j₂)
    {a b : upperUnitriangularGroup (Fin n) R}
    (ha : ∃ i j : Fin n, i < j ∧ 0 < ((a : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j ∧
      ∀ p q : Fin n, p < q → key (p, q) < key (i, j) →
        ((a : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p q = 0)
    (hb : ∃ i j : Fin n, i < j ∧ 0 < ((b : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j ∧
      ∀ p q : Fin n, p < q → key (p, q) < key (i, j) →
        ((b : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p q = 0) :
    ∃ i j : Fin n, i < j ∧ 0 < (((a * b : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R) i j ∧ ∀ p q : Fin n, p < q → key (p, q) < key (i, j) →
        (((a * b : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
          Matrix (Fin n) (Fin n) R) p q = 0 := by
  obtain ⟨i₁, j₁, hij₁, ha_pos, ha_min⟩ := ha; obtain ⟨i₂, j₂, hij₂, hb_pos, hb_min⟩ := hb
  have hsum0 : ∀ p q : Fin n, p < q → key (p, q) ≤ key (i₁, j₁) →
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ p < k ∧ k < q),
        ((a : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p k *
        ((b : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) k q = 0 := fun p q _ hle ↦
    Finset.sum_eq_zero fun k hk ↦ by
      obtain ⟨hpk, hkq⟩ := (Finset.mem_filter.mp hk).2
      rw [ha_min p k hpk (hmono hpk hkq hij₁ hle), zero_mul]
  rcases lt_trichotomy (key (i₁, j₁)) (key (i₂, j₂)) with h12 | heq | h21
  · refine ⟨i₁, j₁, hij₁, ?_, fun p q hpq hlt ↦ ?_⟩
    · rw [mul_apply_of_lt a b hij₁, hb_min i₁ j₁ hij₁ h12, hsum0 i₁ j₁ hij₁ le_rfl,
        add_zero, add_zero]; exact ha_pos
    · rw [mul_apply_of_lt a b hpq, ha_min p q hpq hlt, hb_min p q hpq (hlt.trans h12),
        hsum0 p q hpq hlt.le, zero_add, zero_add]
  · obtain ⟨rfl, rfl⟩ := huniq hij₁ hij₂ heq
    refine ⟨i₁, j₁, hij₁, ?_, fun p q hpq hlt ↦ ?_⟩
    · rw [mul_apply_of_lt a b hij₁, hsum0 i₁ j₁ hij₁ le_rfl, add_zero]; exact add_pos ha_pos hb_pos
    · rw [mul_apply_of_lt a b hpq, ha_min p q hpq hlt, hb_min p q hpq hlt,
        hsum0 p q hpq hlt.le, zero_add, zero_add]
  · refine ⟨i₂, j₂, hij₂, ?_, fun p q hpq hlt ↦ ?_⟩
    · rw [mul_apply_of_lt a b hij₂, ha_min i₂ j₂ hij₂ h21, hsum0 i₂ j₂ hij₂ h21.le,
        zero_add, add_zero]; exact hb_pos
    · rw [mul_apply_of_lt a b hpq, ha_min p q hpq (hlt.trans h21), hb_min p q hpq hlt,
        hsum0 p q hpq (hlt.trans h21).le, zero_add, zero_add]

private lemma lexKey_trichotomy {n : ℕ} {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (key : Fin n × Fin n → ℕ ×ₗ ℕ)
    (hmono : ∀ {a b i j k : Fin n}, a < k → k < b → i < j →
      key (a, b) ≤ key (i, j) → key (a, k) < key (i, j))
    (g : upperUnitriangularGroup (Fin n) R) :
    g = 1 ∨ (∃ i j : Fin n, i < j ∧ 0 < ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j ∧
        ∀ a b : Fin n, a < b → key (a, b) < key (i, j) →
          ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b = 0) ∨
      (∃ i j : Fin n, i < j ∧ 0 < (((g⁻¹ : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
          Matrix (Fin n) (Fin n) R) i j ∧ ∀ a b : Fin n, a < b → key (a, b) < key (i, j) →
          (((g⁻¹ : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
            Matrix (Fin n) (Fin n) R) a b = 0) := by
  by_cases hg1 : g = 1; · exact Or.inl hg1
  right; obtain ⟨i, j, hij, hij_ne, hmin⟩ := exists_min_entry hg1 key
  rcases lt_trichotomy (0 : R)
      (((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j) with hpos | heq0 | hneg
  · exact Or.inl ⟨i, j, hij, hpos, hmin⟩
  · exact (hij_ne heq0.symm).elim
  · have hinv : ∀ a b : Fin n, a < b → key (a, b) ≤ key (i, j) →
        (((g⁻¹ : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
          Matrix (Fin n) (Fin n) R) a b = -((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b :=
      fun a b hab hle ↦ inv_apply_eq_neg_of_forall_lt hab fun k hak hkb ↦
        hmin a k hak (hmono hak hkb hij hle)
    refine Or.inr ⟨i, j, hij, ?_, fun a b hab hlt ↦ ?_⟩
    · rw [hinv i j hij le_rfl]; exact neg_pos.mpr hneg
    · rw [hinv a b hab hlt.le, hmin a b hab hlt, neg_zero]

private lemma superdiagKey_lt_iff {n : ℕ} {a b i j : Fin n} :
    toLex (b.1 - a.1, a.1) < toLex (j.1 - i.1, i.1) ↔
      b.1 - a.1 < j.1 - i.1 ∨ (b.1 - a.1 = j.1 - i.1 ∧ a.1 < i.1) := Prod.Lex.lt_iff

private lemma antidiagKey_lt_iff {n : ℕ} {a b i j : Fin n} :
    toLex (a.1 + b.1, a.1) < toLex (i.1 + j.1, i.1) ↔
      a.1 + b.1 < i.1 + j.1 ∨ (a.1 + b.1 = i.1 + j.1 ∧ a.1 < i.1) := Prod.Lex.lt_iff

/-! ### 1. Superdiagonal bi-orderability of `Uₙ(R)` -/

section SuperdiagBiOrder

private lemma superdiag_conj_mem {n : ℕ} {R : Type*} [Ring R] [LinearOrder R]
    (x : upperUnitriangularGroup (Fin n) R)
    {a : upperUnitriangularGroup (Fin n) R}
    (ha : ∃ i j : Fin n, i < j ∧ 0 < ((a : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j ∧
      ∀ p q : Fin n, p < q → (q.1 - p.1 < j.1 - i.1 ∨ (q.1 - p.1 = j.1 - i.1 ∧ p.1 < i.1)) →
        ((a : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p q = 0) :
    ∃ i j : Fin n, i < j ∧
      0 < (((x * a * x⁻¹ : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R) i j ∧
      ∀ p q : Fin n, p < q → (q.1 - p.1 < j.1 - i.1 ∨ (q.1 - p.1 = j.1 - i.1 ∧ p.1 < i.1)) →
        (((x * a * x⁻¹ : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
          Matrix (Fin n) (Fin n) R) p q = 0 := by
  obtain ⟨i, j, hij, ha_pos, ha_min⟩ := ha
  have hxa : ∀ r s : Fin n, r < s → s.1 - r.1 ≤ j.1 - i.1 →
      (((x * a : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R) r s =
        ((x : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) r s +
        ((a : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) r s := fun r s hrs hsle ↦ by
    rw [mul_apply_of_lt x a hrs]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r < k ∧ k < s),
        ((x : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) r k *
        ((a : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) k s = 0 := Finset.sum_eq_zero fun k hk ↦ by
      obtain ⟨_, hks⟩ := (Finset.mem_filter.mp hk).2
      rw [ha_min k s hks (Or.inl (by omega)), mul_zero]
    rw [h0, add_zero]
  have hconj : ∀ p q : Fin n, p < q → q.1 - p.1 ≤ j.1 - i.1 →
      (((x * a * x⁻¹ : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R) p q =
        ((a : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p q := fun p q hpq hqle ↦ by
    rw [mul_apply_of_lt (x * a) x⁻¹ hpq, hxa p q hpq hqle]
    have hsum_eq : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ p < k ∧ k < q),
        (((x * a : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
          Matrix (Fin n) (Fin n) R) p k * (((x⁻¹ : upperUnitriangularGroup (Fin n) R) :
            GL (Fin n) R) : Matrix (Fin n) (Fin n) R) k q =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ p < k ∧ k < q),
        ((x : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) p k *
        (((x⁻¹ : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
          Matrix (Fin n) (Fin n) R) k q := Finset.sum_congr rfl fun k hk ↦ by
      obtain ⟨hpk, _⟩ := (Finset.mem_filter.mp hk).2
      rw [hxa p k hpk (by omega), ha_min p k hpk (Or.inl (by omega)), add_zero]
    have hxxinv : (((x * x⁻¹ : upperUnitriangularGroup (Fin n) R) : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R) p q = 0 := by
      rw [mul_inv_cancel]; change (1 : Matrix (Fin n) (Fin n) R) p q = 0; simp [hpq.ne]
    rw [mul_apply_of_lt x x⁻¹ hpq] at hxxinv
    have hswap (u v w z : R) (h : u + w + z = 0) : u + v + w + z = v := by
      calc u + v + w + z = v + (u + w + z) := by abel
        _ = v := by rw [h, add_zero]
    rw [hsum_eq]; exact hswap _ _ _ _ hxxinv
  refine ⟨i, j, hij, ?_, fun p q hpq hlt ↦ ?_⟩
  · rw [hconj i j hij le_rfl]; exact ha_pos
  · rw [hconj p q hpq (by rcases hlt with h | ⟨h, _⟩ <;> omega)]; exact ha_min p q hpq hlt

private lemma superdiagKey_mono {n : ℕ} {a b i j k : Fin n} (_hak : a < k) (_hkb : k < b)
    (_hij : i < j) (hle : toLex (b.1 - a.1, a.1) ≤ toLex (j.1 - i.1, i.1)) :
    toLex (k.1 - a.1, a.1) < toLex (j.1 - i.1, i.1) :=
  superdiagKey_lt_iff.mpr <| Or.inl <| by
    rcases Prod.Lex.toLex_le_toLex.mp hle with h | ⟨h, _⟩ <;> (dsimp only at h ⊢; omega)

private lemma antidiagKey_mono {n : ℕ} {a b i j k : Fin n} (_hak : a < k) (_hkb : k < b)
    (_hij : i < j) (hle : toLex (a.1 + b.1, a.1) ≤ toLex (i.1 + j.1, i.1)) :
    toLex (a.1 + k.1, a.1) < toLex (i.1 + j.1, i.1) :=
  antidiagKey_lt_iff.mpr <| Or.inl <| by
    rcases Prod.Lex.toLex_le_toLex.mp hle with h | ⟨h, _⟩ <;> (dsimp only at h ⊢; omega)

/-- The superdiagonal-distance bi-positive cone on `upperUnitriangularGroup (Fin n) R`: an element
belongs to the cone iff it has a nonzero strictly upper-triangular entry and the entry at the
lexicographically smallest `(j - i, i)` among nonzero entries above the diagonal is positive. -/
def superdiagBiPositiveCone (n : ℕ) (R : Type*) [Ring R] [LinearOrder R] [IsStrictOrderedRing R] :
    Group.BiPositiveCone (upperUnitriangularGroup (Fin n) R) where
  carrier := {g : upperUnitriangularGroup (Fin n) R | ∃ i j : Fin n, i < j ∧
    0 < ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j ∧
    ∀ a b : Fin n, a < b → (b.1 - a.1 < j.1 - i.1 ∨ (b.1 - a.1 = j.1 - i.1 ∧ a.1 < i.1)) →
      ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, ← superdiagKey_lt_iff] at ha hb ⊢
    exact lexKey_mul_mem (fun p : Fin n × Fin n ↦ toLex (p.2.1 - p.1.1, p.1.1))
      superdiagKey_mono (fun {i₁ j₁ i₂ j₂} h₁ h₂ heq ↦ by
        have h1 : i₁.1 = i₂.1 := congrArg (fun x ↦ (ofLex x).2) heq
        have h2 : j₁.1 - i₁.1 = j₂.1 - i₂.1 := congrArg (fun x ↦ (ofLex x).1) heq
        exact ⟨Fin.ext h1, Fin.ext (by have : i₁.1 < j₁.1 := h₁; have : i₂.1 < j₂.1 := h₂; omega)⟩)
      ha hb
  one_notMem' := by
    rintro ⟨i, j, hij, hpos, -⟩
    change (0 : R) < (1 : Matrix (Fin n) (Fin n) R) i j at hpos; simp [hij.ne] at hpos
  trichotomy' g := by
    simp only [Set.mem_ofPred_eq, ← superdiagKey_lt_iff]
    exact lexKey_trichotomy (fun p : Fin n × Fin n ↦ toLex (p.2.1 - p.1.1, p.1.1))
      superdiagKey_mono g
  conj_mem' := superdiag_conj_mem

/-- Definitional unfolding of `superdiagBiPositiveCone`. -/
theorem superdiagBiPositiveCone_def (n : ℕ) (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    (superdiagBiPositiveCone n R : Set (upperUnitriangularGroup (Fin n) R)) =
      {g : upperUnitriangularGroup (Fin n) R | ∃ i j : Fin n, i < j ∧
        0 < ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j ∧
        ∀ a b : Fin n, a < b → (b.1 - a.1 < j.1 - i.1 ∨ (b.1 - a.1 = j.1 - i.1 ∧ a.1 < i.1)) →
          ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b = 0} := by rfl

/-- Membership characterization for `superdiagBiPositiveCone`. -/
@[grind =]
theorem mem_superdiagBiPositiveCone_iff {n : ℕ} {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {g : upperUnitriangularGroup (Fin n) R} :
    g ∈ superdiagBiPositiveCone n R ↔
      ∃ i j : Fin n, i < j ∧ 0 < ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j ∧
        ∀ a b : Fin n, a < b → (b.1 - a.1 < j.1 - i.1 ∨ (b.1 - a.1 = j.1 - i.1 ∧ a.1 < i.1)) →
          ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b = 0 := by exact Iff.rfl

/-- For every `n : ℕ` and strictly ordered ring `R`, `upperUnitriangularGroup (Fin n) R` is
bi-orderable. -/
theorem isBiOrderable (n : ℕ) (R : Type*) [Ring R] [LinearOrder R] [IsStrictOrderedRing R] :
    Group.IsBiOrderable (upperUnitriangularGroup (Fin n) R) :=
  Group.isBiOrderable_iff_nonempty_biPositiveCone.mpr ⟨superdiagBiPositiveCone n R⟩

/-- For every finite linearly ordered index type `m` and strictly ordered ring `R`,
`upperUnitriangularGroup m R` is bi-orderable. -/
theorem isBiOrderable_order {m : Type*} [Fintype m] [LinearOrder m] (R : Type*) [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] : Group.IsBiOrderable (upperUnitriangularGroup m R) :=
  let e : Fin (Fintype.card m) ≃o m := Fintype.orderIsoFinOfCardEq m rfl
  (e.reindexUpperUnitriangularGroup R).isBiOrderable_iff.mp (isBiOrderable (Fintype.card m) R)

end SuperdiagBiOrder

/-! ### 2. Antidiagonal (`i + j`) left-positive cone -/

section AntidiagLeftOrder

/-- The antidiagonal left-positive cone on `upperUnitriangularGroup (Fin n) R`: an element
belongs to the cone iff it has a nonzero strictly upper-triangular entry and the entry at the
lexicographically smallest `(i + j, i)` among nonzero entries above the diagonal is positive.
This gives a genuine left-positive cone for every `n`, though for `n ≥ 3` it is not invariant
under conjugation. -/
def antidiagLeftPositiveCone (n : ℕ) (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] : Group.LeftPositiveCone (upperUnitriangularGroup (Fin n) R) where
  carrier := {g : upperUnitriangularGroup (Fin n) R | ∃ i j : Fin n, i < j ∧
    0 < ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j ∧
    ∀ a b : Fin n, a < b → (a.1 + b.1 < i.1 + j.1 ∨ (a.1 + b.1 = i.1 + j.1 ∧ a.1 < i.1)) →
      ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, ← antidiagKey_lt_iff] at ha hb ⊢
    exact lexKey_mul_mem (fun p : Fin n × Fin n ↦ toLex (p.1.1 + p.2.1, p.1.1))
      antidiagKey_mono (fun {i₁ j₁ i₂ j₂} _ _ heq ↦ by
        have h1 : i₁.1 = i₂.1 := congrArg (fun x ↦ (ofLex x).2) heq
        have h2 : i₁.1 + j₁.1 = i₂.1 + j₂.1 := congrArg (fun x ↦ (ofLex x).1) heq
        exact ⟨Fin.ext h1, Fin.ext (by omega)⟩) ha hb
  one_notMem' := by
    rintro ⟨i, j, hij, hpos, -⟩
    change (0 : R) < (1 : Matrix (Fin n) (Fin n) R) i j at hpos; simp [hij.ne] at hpos
  trichotomy' g := by
    simp only [Set.mem_ofPred_eq, ← antidiagKey_lt_iff]
    exact lexKey_trichotomy (fun p : Fin n × Fin n ↦ toLex (p.1.1 + p.2.1, p.1.1))
      antidiagKey_mono g

/-- Definitional unfolding of `antidiagLeftPositiveCone`. -/
theorem antidiagLeftPositiveCone_def (n : ℕ) (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    (antidiagLeftPositiveCone n R : Set (upperUnitriangularGroup (Fin n) R)) =
      {g : upperUnitriangularGroup (Fin n) R | ∃ i j : Fin n, i < j ∧
        0 < ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j ∧
        ∀ a b : Fin n, a < b → (a.1 + b.1 < i.1 + j.1 ∨ (a.1 + b.1 = i.1 + j.1 ∧ a.1 < i.1)) →
          ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b = 0} := by rfl

/-- Membership characterization for `antidiagLeftPositiveCone`. -/
@[grind =]
theorem mem_antidiagLeftPositiveCone_iff {n : ℕ} {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {g : upperUnitriangularGroup (Fin n) R} :
    g ∈ antidiagLeftPositiveCone n R ↔
      ∃ i j : Fin n, i < j ∧ 0 < ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j ∧
        ∀ a b : Fin n, a < b → (a.1 + b.1 < i.1 + j.1 ∨ (a.1 + b.1 = i.1 + j.1 ∧ a.1 < i.1)) →
          ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b = 0 := by exact Iff.rfl

/-- Left-orderability of `upperUnitriangularGroup (Fin n) R` witnessed by
`antidiagLeftPositiveCone`. -/
theorem isLeftOrderable_antidiag (n : ℕ) (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] : Group.IsLeftOrderable (upperUnitriangularGroup (Fin n) R) :=
  Group.isLeftOrderable_iff_nonempty_leftPositiveCone.mpr ⟨antidiagLeftPositiveCone n R⟩

end AntidiagLeftOrder

/-! ### 3. Elementary transvections and commutator witnesses -/

section ElemTransvection

private lemma single_mul_single_zero {n : ℕ} {R : Type*} [Ring R] {i j k l : Fin n}
    (h : j ≠ k) (r s : R) : Matrix.single i j r * Matrix.single k l s = 0 := by simp [h]

private lemma isUpperUnitriangular_one_add_single {n : ℕ} {R : Type*} [Ring R]
    {i j : Fin n} (hij : i < j) (r : R) :
    (1 + Matrix.single i j r : Matrix (Fin n) (Fin n) R).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun a b hba ↦ ?_, fun a ↦ ?_⟩
  · have hab : a ≠ b := hba.ne'
    have hnot : ¬ (i = a ∧ j = b) := fun ⟨hia, hjb⟩ ↦ lt_asymm hij (hia ▸ hjb ▸ hba)
    rw [Matrix.add_apply, Matrix.one_apply_ne hab, Matrix.single_apply]; simp [hnot]
  · have hnot : ¬ (i = a ∧ j = a) := fun ⟨hia, hja⟩ ↦ hij.ne (hia.trans hja.symm)
    simp [Matrix.add_apply, hnot]

/-- Elementary upper-triangular transvection `I + r • Eᵢⱼ` (`i < j`) as an element of
`upperUnitriangularGroup (Fin n) R`. -/
noncomputable def elemTransvection {n : ℕ} {R : Type*} [Ring R] (i j : Fin n) (hij : i < j)
    (r : R) : upperUnitriangularGroup (Fin n) R :=
  ⟨(isUpperUnitriangular_one_add_single hij r).toGL,
    UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup
      (isUpperUnitriangular_one_add_single hij r)⟩

/-- Underlying matrix of `elemTransvection i j hij r` is `1 + Matrix.single i j r`. -/
theorem coe_elemTransvection {n : ℕ} {R : Type*} [Ring R] (i j : Fin n) (hij : i < j) (r : R) :
    ((elemTransvection i j hij r : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      1 + Matrix.single i j r := by
  change ((isUpperUnitriangular_one_add_single hij r).toGL : Matrix (Fin n) (Fin n) R) = _
  exact IsUpperUnitriangular.coe_toGL (isUpperUnitriangular_one_add_single hij r)

/-- Entrywise evaluation of `elemTransvection i j hij r`. -/
@[simp, grind =]
theorem coe_elemTransvection_apply {n : ℕ} {R : Type*} [Ring R] (i j : Fin n) (hij : i < j)
    (r : R) (a b : Fin n) :
    ((elemTransvection i j hij r : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b =
      if a = i ∧ b = j then r else if a = b then 1 else 0 := by
  rw [coe_elemTransvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases ha : a = i <;> by_cases hb : b = j
  · subst ha hb; simp [hij.ne]
  · simp [ha, hb, Ne.symm hb]
  · simp [ha, hb, Ne.symm ha]
  · simp [ha, hb, Ne.symm ha]

/-- The elementary transvection with parameter `0` is the identity. -/
@[simp]
theorem elemTransvection_zero {n : ℕ} {R : Type*} [Ring R] (i j : Fin n) (hij : i < j) :
    elemTransvection i j hij (0 : R) = 1 :=
  Subtype.ext (Units.ext (by rw [coe_elemTransvection]; simp))

/-- Elementary transvections at a fixed position `(i, j)` are additive in the parameter. -/
@[simp]
theorem elemTransvection_add {n : ℕ} {R : Type*} [Ring R] (i j : Fin n) (hij : i < j)
    (r s : R) :
    elemTransvection i j hij (r + s) = elemTransvection i j hij r * elemTransvection i j hij s := by
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, coe_elemTransvection]
  simp [add_mul, mul_add, hij.ne', Matrix.single_add, add_assoc]

/-- The inverse of `elemTransvection i j hij r` is `elemTransvection i j hij (-r)`. -/
@[simp]
theorem elemTransvection_inv {n : ℕ} {R : Type*} [Ring R] (i j : Fin n) (hij : i < j) (r : R) :
    (elemTransvection i j hij r)⁻¹ = elemTransvection i j hij (-r) := by
  symm; rw [eq_inv_iff_mul_eq_one, ← elemTransvection_add, neg_add_cancel, elemTransvection_zero]

/-- Elementary transvections at non-chaining pairs (`j ≠ k` and `l ≠ i`) commute for arbitrary
parameters. -/
theorem commute_elemTransvection {n : ℕ} {R : Type*} [Ring R] {i j k l : Fin n}
    (hij : i < j) (hkl : k < l) (hjk : j ≠ k) (hli : l ≠ i) (r s : R) :
    Commute (elemTransvection i j hij r) (elemTransvection k l hkl s) := by
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, coe_elemTransvection, add_mul, mul_add, one_mul,
    mul_one, single_mul_single_zero hjk, single_mul_single_zero hli, add_zero]
  abel

/-- Unit-parameter elementary transvections at non-chaining pairs (`j ≠ k` and `l ≠ i`) commute. -/
theorem elemTransvection_one_comm {n : ℕ} {R : Type*} [Ring R] {i j k l : Fin n}
    (hij : i < j) (hkl : k < l) (hjk : j ≠ k) (hli : l ≠ i) :
    Commute (elemTransvection i j hij (1 : R)) (elemTransvection k l hkl (1 : R)) :=
  commute_elemTransvection hij hkl hjk hli 1 1

/-- Chevalley commutator formula for chaining upper-triangular elementary transvections
`i < j < k`: `⁅E_{ij}(r), E_{jk}(s)⁆ = E_{ik}(r * s)`. -/
theorem commutator_elemTransvection_adjacent {n : ℕ} {R : Type*} [Ring R] {i j k : Fin n}
    (hij : i < j) (hjk : j < k) (r s : R) :
    ⁅elemTransvection i j hij r, elemTransvection j k hjk s⁆ =
      elemTransvection i k (hij.trans hjk) (r * s) := by
  refine Subtype.ext (Units.ext ?_)
  rw [commutatorElement_def, elemTransvection_inv, elemTransvection_inv]
  simp only [Subgroup.coe_mul, Units.val_mul, coe_elemTransvection]
  have hki : k ≠ i := (hij.trans hjk).ne'
  have hji : j ≠ i := hij.ne'
  have hkj : k ≠ j := hjk.ne'
  have hstep1 : (1 + Matrix.single i j r : Matrix (Fin n) (Fin n) R) *
      (1 + Matrix.single j k s) * (1 + Matrix.single i j (-r)) =
        1 + Matrix.single j k s + Matrix.single i k (r * s) := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
      single_mul_single_zero hji, single_mul_single_zero hki, add_zero]
    have hr : Matrix.single i j r + Matrix.single i j (-r) = (0 : Matrix (Fin n) (Fin n) R) := by
      rw [← Matrix.single_add, add_neg_cancel, Matrix.single_zero]
    calc 1 + Matrix.single i j r + (Matrix.single j k s + Matrix.single i k (r * s)) +
          Matrix.single i j (-r)
        = 1 + (Matrix.single i j r + Matrix.single i j (-r)) + Matrix.single j k s +
            Matrix.single i k (r * s) := by abel
      _ = 1 + Matrix.single j k s + Matrix.single i k (r * s) := by rw [hr, add_zero]
  rw [hstep1]
  simp only [add_mul, mul_add, one_mul, mul_one, single_mul_single_zero hkj, add_zero]
  have hs : Matrix.single j k s + Matrix.single j k (-s) = (0 : Matrix (Fin n) (Fin n) R) := by
    rw [← Matrix.single_add, add_neg_cancel, Matrix.single_zero]
  calc 1 + Matrix.single j k s + Matrix.single i k (r * s) + Matrix.single j k (-s)
      = 1 + (Matrix.single j k s + Matrix.single j k (-s)) + Matrix.single i k (r * s) := by abel
    _ = 1 + Matrix.single i k (r * s) := by rw [hs, add_zero]

/-- Positive benchmark witness: an elementary transvection `E_{ij}(r)` with `0 < r` lies in
`superdiagBiPositiveCone n R`. -/
theorem elemTransvection_mem_superdiagBiPositiveCone {n : ℕ} {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {i j : Fin n} (hij : i < j) {r : R} (hr : 0 < r) :
    elemTransvection i j hij r ∈ superdiagBiPositiveCone n R := by
  refine mem_superdiagBiPositiveCone_iff.mpr ⟨i, j, hij, by simpa using hr, fun a b hab hlt ↦ ?_⟩
  have hne : ¬ (a = i ∧ b = j) := by
    rintro ⟨rfl, rfl⟩; rcases hlt with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  simp [hne, hab.ne]

/-- Negative benchmark witness: an elementary transvection `E_{ij}(r)` with `r ≤ 0` does not lie
in `superdiagBiPositiveCone n R`. -/
theorem elemTransvection_notMem_superdiagBiPositiveCone {n : ℕ} {R : Type*} [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] {i j : Fin n} (hij : i < j) {r : R} (hr : r ≤ 0) :
    elemTransvection i j hij r ∉ superdiagBiPositiveCone n R := by
  rintro ⟨a, b, hab, hpos, -⟩
  by_cases h : a = i ∧ b = j
  · have hpos' : (0 : R) < r := by
      simpa only [coe_elemTransvection_apply, h.1, h.2, and_self, ite_true] using hpos
    exact not_lt_of_ge hr hpos'
  · simp [h, hab.ne] at hpos

/-- In `U₄(R)`, the adjacent commutators `⁅x₀, x₁⁆` and `⁅x₁, x₂⁆` of the unit elementary
transvections `xᵢ = E_{i, i+1}(1)` commute. -/
theorem commute_commutator_elemTransvection_four (R : Type*) [Ring R] :
    Commute
      ⁅elemTransvection (0 : Fin 4) 1 (by decide) (1 : R),
        elemTransvection (1 : Fin 4) 2 (by decide) (1 : R)⁆
      ⁅elemTransvection (1 : Fin 4) 2 (by decide) (1 : R),
        elemTransvection (2 : Fin 4) 3 (by decide) (1 : R)⁆ := by
  rw [commutator_elemTransvection_adjacent (by decide : (0 : Fin 4) < 1)
      (by decide : (1 : Fin 4) < 2),
    commutator_elemTransvection_adjacent (by decide : (1 : Fin 4) < 2)
      (by decide : (2 : Fin 4) < 3), one_mul]
  exact elemTransvection_one_comm (by decide : (0 : Fin 4) < 2) (by decide : (1 : Fin 4) < 3)
    (by decide) (by decide)

/-- In `U₄(R)` over any nontrivial ring `R`, the adjacent commutator `⁅x₀, x₁⁆` is nontrivial. -/
theorem commutator_elemTransvection_four_ne_one (R : Type*) [Ring R] [Nontrivial R] :
    ⁅elemTransvection (0 : Fin 4) 1 (by decide) (1 : R),
      elemTransvection (1 : Fin 4) 2 (by decide) (1 : R)⁆ ≠ 1 := by
  rw [commutator_elemTransvection_adjacent (by decide : (0 : Fin 4) < 1)
      (by decide : (1 : Fin 4) < 2), one_mul]
  intro h
  have hentry := congrArg (fun g : upperUnitriangularGroup (Fin 4) R ↦
    ((g : GL (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) 0 2) h
  simp at hentry

end ElemTransvection

/-! ### 4. Conjugation non-invariance of the antidiagonal left-order at `n = 3` -/

section AntidiagCounterexample

/-- Explicit witness showing `antidiagLeftPositiveCone 3 R` is not closed under conjugation:
for `A = E₀₂(1) * E₁₂(1) = I + E₀₂ + E₁₂` and `X = E₀₁(-2) = I - 2 • E₀₁`, we have
`A ∈ antidiagLeftPositiveCone 3 R` while `X * A * X⁻¹ ∉ antidiagLeftPositiveCone 3 R`. -/
theorem exists_conj_notMem_antidiagLeftPositiveCone_three (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ∃ X A : upperUnitriangularGroup (Fin 3) R,
      A ∈ antidiagLeftPositiveCone 3 R ∧ X * A * X⁻¹ ∉ antidiagLeftPositiveCone 3 R := by
  let A := elemTransvection (0 : Fin 3) 2 (by decide) (1 : R) *
    elemTransvection (1 : Fin 3) 2 (by decide) 1
  let X := elemTransvection (0 : Fin 3) 1 (by decide) (-2 : R)
  have hf01 : Finset.univ.filter (fun k : Fin 3 ↦ (0 : Fin 3) < k ∧ k < 1) = ∅ := by decide
  have hf02 : Finset.univ.filter (fun k : Fin 3 ↦ (0 : Fin 3) < k ∧ k < 2) = {1} := by decide
  have hf12 : Finset.univ.filter (fun k : Fin 3 ↦ (1 : Fin 3) < k ∧ k < 2) = ∅ := by decide
  have hA01 : ((A : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 0 1 = 0 := by
    rw [mul_apply_of_lt _ _ (by decide : (0 : Fin 3) < 1), hf01]; simp
  have hA02 : ((A : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 0 2 = 1 := by
    rw [mul_apply_of_lt _ _ (by decide : (0 : Fin 3) < 2), hf02]; simp
  have hA12 : ((A : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 1 2 = 1 := by
    rw [mul_apply_of_lt _ _ (by decide : (1 : Fin 3) < 2), hf12]; simp
  refine ⟨X, A, mem_antidiagLeftPositiveCone_iff.mpr ⟨0, 2, by decide, hA02 ▸ zero_lt_one,
      fun a b hab hlt ↦ ?_⟩, ?_⟩
  · have ha0 : a = 0 := by fin_cases a <;> fin_cases b <;> simp_all
    have hb1 : b = 1 := by fin_cases a <;> fin_cases b <;> simp_all
    subst ha0 hb1; exact hA01
  · have hXinv : X⁻¹ = elemTransvection (0 : Fin 3) 1 (by decide) 2 := by simp [X]
    have hXA01 : (((X * A : upperUnitriangularGroup (Fin 3) R) : GL (Fin 3) R) :
        Matrix (Fin 3) (Fin 3) R) 0 1 = -2 := by
      rw [mul_apply_of_lt _ _ (by decide : (0 : Fin 3) < 1), hf01, hA01]; simp [X]
    have hXA02 : (((X * A : upperUnitriangularGroup (Fin 3) R) : GL (Fin 3) R) :
        Matrix (Fin 3) (Fin 3) R) 0 2 = -1 := by
      rw [mul_apply_of_lt _ _ (by decide : (0 : Fin 3) < 2), hf02, Finset.sum_singleton, hA02,
        hA12]; simp [X]; norm_num
    have hC01 : (((X * A * X⁻¹ : upperUnitriangularGroup (Fin 3) R) : GL (Fin 3) R) :
        Matrix (Fin 3) (Fin 3) R) 0 1 = 0 := by
      rw [mul_apply_of_lt (X * A) X⁻¹ (by decide : (0 : Fin 3) < 1), hf01, hXA01, hXinv]; simp
    have hC02 : (((X * A * X⁻¹ : upperUnitriangularGroup (Fin 3) R) : GL (Fin 3) R) :
        Matrix (Fin 3) (Fin 3) R) 0 2 = -1 := by
      rw [mul_apply_of_lt (X * A) X⁻¹ (by decide : (0 : Fin 3) < 2), hf02, Finset.sum_singleton,
        hXA02, hXinv]; simp
    rw [mem_antidiagLeftPositiveCone_iff]; rintro ⟨i, j, hij, hpos, hmin⟩
    fin_cases i <;> fin_cases j <;> dsimp only at hij <;> try exact absurd hij (by decide)
    · have hp : (0 : R) < (((X * A * X⁻¹ : upperUnitriangularGroup (Fin 3) R) : GL (Fin 3) R) :
          Matrix (Fin 3) (Fin 3) R) 0 1 := hpos
      rw [hC01] at hp; exact lt_irrefl 0 hp
    · have hp : (0 : R) < (((X * A * X⁻¹ : upperUnitriangularGroup (Fin 3) R) : GL (Fin 3) R) :
          Matrix (Fin 3) (Fin 3) R) 0 2 := hpos
      rw [hC02] at hp; exact not_lt_of_ge (neg_nonpos.mpr zero_le_one) hp
    · have h02 := hmin 0 2 (by decide) (Or.inl (by decide))
      rw [hC02] at h02; exact neg_ne_zero.mpr (one_ne_zero (α := R)) h02

/-- For any strictly ordered ring `R`, `antidiagLeftPositiveCone 3 R` is not conjugation-
invariant. -/
theorem not_conj_invariant_antidiagLeftPositiveCone_three (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] : ¬ ∀ (X A : upperUnitriangularGroup (Fin 3) R),
      A ∈ antidiagLeftPositiveCone 3 R → X * A * X⁻¹ ∈ antidiagLeftPositiveCone 3 R := fun h ↦
  let ⟨X, A, hA, hnot⟩ := exists_conj_notMem_antidiagLeftPositiveCone_three R
  hnot (h X A hA)

/-- Consequently, `antidiagLeftPositiveCone 3 R` is not the underlying left-positive cone of any
bi-positive cone on `upperUnitriangularGroup (Fin 3) R`. -/
theorem not_exists_biPositiveCone_antidiag_three (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] : ¬ ∃ B : Group.BiPositiveCone (upperUnitriangularGroup (Fin 3) R),
      B.toLeftPositiveCone = antidiagLeftPositiveCone 3 R := by
  rintro ⟨B, hB⟩; apply not_conj_invariant_antidiagLeftPositiveCone_three R
  intro X A hA; rw [← hB] at hA ⊢; exact B.conj_mem X hA

end AntidiagCounterexample

/-! ### 5. Directed system of odd-size upper-unitriangular groups and `U_∞(R)` -/

section InfiniteUnipotent

private def embedOddMatrix {R : Type*} [Ring R] (i j : ℕ) (h : i ≤ j)
    (M : Matrix (Fin (2 * i + 1)) (Fin (2 * i + 1)) R) :
    Matrix (Fin (2 * j + 1)) (Fin (2 * j + 1)) R :=
  Matrix.of fun p q ↦
    if hp : j - i ≤ p.1 ∧ p.1 ≤ i + j then
      if hq : j - i ≤ q.1 ∧ q.1 ≤ i + j then
        M ⟨p.1 - (j - i), by omega⟩ ⟨q.1 - (j - i), by omega⟩
      else 0
    else if p = q then 1 else 0

private lemma embedOddMatrix_apply_of_mem {R : Type*} [Ring R] {i j : ℕ} (h : i ≤ j)
    (M : Matrix (Fin (2 * i + 1)) (Fin (2 * i + 1)) R) {p q : Fin (2 * j + 1)}
    (hp : j - i ≤ p.1 ∧ p.1 ≤ i + j) (hq : j - i ≤ q.1 ∧ q.1 ≤ i + j) :
    embedOddMatrix i j h M p q = M ⟨p.1 - (j - i), by omega⟩ ⟨q.1 - (j - i), by omega⟩ := by
  simp only [embedOddMatrix, Matrix.of_apply]; split_ifs; rfl

private lemma embedOddMatrix_apply_of_not_left {R : Type*} [Ring R] {i j : ℕ} (h : i ≤ j)
    (M : Matrix (Fin (2 * i + 1)) (Fin (2 * i + 1)) R) {p q : Fin (2 * j + 1)}
    (hp : ¬ (j - i ≤ p.1 ∧ p.1 ≤ i + j)) :
    embedOddMatrix i j h M p q = if p = q then 1 else 0 := by
  simp only [embedOddMatrix, Matrix.of_apply]; split_ifs <;> rfl

private lemma embedOddMatrix_apply_of_not_right {R : Type*} [Ring R] {i j : ℕ} (h : i ≤ j)
    (M : Matrix (Fin (2 * i + 1)) (Fin (2 * i + 1)) R) {p q : Fin (2 * j + 1)}
    (hp : j - i ≤ p.1 ∧ p.1 ≤ i + j) (hq : ¬ (j - i ≤ q.1 ∧ q.1 ≤ i + j)) :
    embedOddMatrix i j h M p q = 0 := by
  simp only [embedOddMatrix, Matrix.of_apply]; split_ifs; rfl

private lemma embedOddMatrix_one {R : Type*} [Ring R] (i j : ℕ) (h : i ≤ j) :
    embedOddMatrix i j h (1 : Matrix (Fin (2 * i + 1)) (Fin (2 * i + 1)) R) = 1 := by
  ext p q; simp only [embedOddMatrix, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs with hp hq h1 h2 <;> first | rfl | omega

private lemma embedOddMatrix_mul {R : Type*} [Ring R] (i j : ℕ) (h : i ≤ j)
    (M N : Matrix (Fin (2 * i + 1)) (Fin (2 * i + 1)) R) :
    embedOddMatrix i j h (M * N) = embedOddMatrix i j h M * embedOddMatrix i j h N := by
  ext p q; rw [Matrix.mul_apply]
  by_cases hp : j - i ≤ p.1 ∧ p.1 ≤ i + j
  · by_cases hq : j - i ≤ q.1 ∧ q.1 ≤ i + j
    · rw [embedOddMatrix_apply_of_mem h (M * N) hp hq, Matrix.mul_apply]
      refine Fintype.sum_of_injective (fun k : Fin (2 * i + 1) ↦ (⟨k.1 + (j - i), by omega⟩ :
          Fin (2 * j + 1))) (fun a b hab ↦ Fin.ext (by
          have := congrArg Fin.val hab; dsimp at this; omega))
        (fun k ↦ M ⟨p.1 - (j - i), by omega⟩ k * N k ⟨q.1 - (j - i), by omega⟩)
        (fun k ↦ embedOddMatrix i j h M p k * embedOddMatrix i j h N k q) (fun k hk ↦ by
          have hnot : ¬ (j - i ≤ k.1 ∧ k.1 ≤ i + j) := fun ⟨_hk1, _hk2⟩ ↦
            hk ⟨⟨k.1 - (j - i), by omega⟩, Fin.ext (by dsimp; omega)⟩
          rw [embedOddMatrix_apply_of_not_right h M hp hnot, zero_mul]) fun k ↦ by
        have hk : j - i ≤ k.1 + (j - i) ∧ k.1 + (j - i) ≤ i + j := by omega
        rw [embedOddMatrix_apply_of_mem h M hp hk, embedOddMatrix_apply_of_mem h N hk hq]
        congr 2 <;> exact Fin.ext (by dsimp; omega)
    · rw [embedOddMatrix_apply_of_not_right h (M * N) hp hq]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_; by_cases hk : j - i ≤ k.1 ∧ k.1 ≤ i + j
      · rw [embedOddMatrix_apply_of_not_right h N hk hq, mul_zero]
      · rw [embedOddMatrix_apply_of_not_right h M hp hk, zero_mul]
  · rw [embedOddMatrix_apply_of_not_left h (M * N) hp]; symm; rw [Finset.sum_eq_single p]
    · simp only [embedOddMatrix_apply_of_not_left h M hp, ite_true, one_mul,
        embedOddMatrix_apply_of_not_left h N hp]
    · intro k _ hkp; rw [embedOddMatrix_apply_of_not_left h M hp,
        ite_eq_right_iff.mpr fun heq ↦ False.elim (hkp heq.symm), zero_mul]
    · intro hp_mem; exact absurd (Finset.mem_univ p) hp_mem

private lemma embedOddMatrix_isUpperUnitriangular {R : Type*} [Ring R] (i j : ℕ) (h : i ≤ j)
    {M : Matrix (Fin (2 * i + 1)) (Fin (2 * i + 1)) R} (hM : M.IsUpperUnitriangular) :
    (embedOddMatrix i j h M).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]; refine ⟨fun p q hqp ↦ ?_, fun p ↦ ?_⟩
  · have hqp' : q.1 < p.1 := hqp; simp only [embedOddMatrix, Matrix.of_apply]
    split_ifs with hp hq heq
    · exact hM.isUpperTriangular (Fin.mk_lt_mk.mpr (by omega))
    · rfl
    · exact (hqp.ne' heq).elim
    · rfl
  · simp only [embedOddMatrix, Matrix.of_apply]; split_ifs with hp <;> [exact hM.apply_diag _; rfl]

/-- Transition homomorphism `embedOddSystem R i j h` for `i ≤ j`, placing an element `A` of
`U_{2i+1}(R)` in the centered `(j - i) .. (i + j)` block of `U_{2j+1}(R)` with `1`s on the outer
diagonal entries and `0`s elsewhere. -/
def embedOddSystem (R : Type*) [Ring R] (i j : ℕ) (h : i ≤ j) :
    upperUnitriangularGroup (Fin (2 * i + 1)) R →*
      upperUnitriangularGroup (Fin (2 * j + 1)) R where
  toFun A :=
    let g : GL (Fin (2 * j + 1)) R :=
      { val := embedOddMatrix i j h ((A : GL (Fin (2 * i + 1)) R) :
          Matrix (Fin (2 * i + 1)) (Fin (2 * i + 1)) R)
        inv := embedOddMatrix i j h ((((A : GL (Fin (2 * i + 1)) R)⁻¹ : GL (Fin (2 * i + 1)) R)) :
          Matrix (Fin (2 * i + 1)) (Fin (2 * i + 1)) R)
        val_inv := by rw [← embedOddMatrix_mul, Units.mul_inv, embedOddMatrix_one]
        inv_val := by rw [← embedOddMatrix_mul, Units.inv_mul, embedOddMatrix_one] }
    ⟨g, UpperUnitriangularGroup.mem_iff.mpr
      (embedOddMatrix_isUpperUnitriangular i j h (UpperUnitriangularGroup.isUpperUnitriangular A))⟩
  map_one' := Subtype.ext (Units.ext (embedOddMatrix_one i j h))
  map_mul' A B := Subtype.ext (Units.ext (embedOddMatrix_mul i j h _ _))

/-- Entrywise evaluation of `embedOddSystem R i j h`. -/
@[simp, grind =]
theorem coe_embedOddSystem_apply {R : Type*} [Ring R] {i j : ℕ} (h : i ≤ j)
    (A : upperUnitriangularGroup (Fin (2 * i + 1)) R) (p q : Fin (2 * j + 1)) :
    ((embedOddSystem R i j h A : GL (Fin (2 * j + 1)) R) :
        Matrix (Fin (2 * j + 1)) (Fin (2 * j + 1)) R) p q =
      if hp : j - i ≤ p.1 ∧ p.1 ≤ i + j then
        if hq : j - i ≤ q.1 ∧ q.1 ≤ i + j then
          ((A : GL (Fin (2 * i + 1)) R) : Matrix (Fin (2 * i + 1)) (Fin (2 * i + 1)) R)
            ⟨p.1 - (j - i), by omega⟩ ⟨q.1 - (j - i), by omega⟩
        else 0
      else if p = q then 1 else 0 := by rfl

private lemma embedOddSystem_refl (R : Type*) [Ring R] (i : ℕ)
    (A : upperUnitriangularGroup (Fin (2 * i + 1)) R) : embedOddSystem R i i le_rfl A = A := by
  refine Subtype.ext (Units.ext (Matrix.ext fun p q ↦ ?_))
  change embedOddMatrix i i le_rfl _ p q = _
  rw [embedOddMatrix_apply_of_mem le_rfl _ (by omega) (by omega)]
  exact congr_arg₂ ((A : GL (Fin (2 * i + 1)) R) : Matrix (Fin (2 * i + 1)) (Fin (2 * i + 1)) R)
    (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

private lemma embedOddSystem_trans (R : Type*) [Ring R] {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (A : upperUnitriangularGroup (Fin (2 * i + 1)) R) :
    embedOddSystem R j k hjk (embedOddSystem R i j hij A) =
      embedOddSystem R i k (hij.trans hjk) A := by
  refine Subtype.ext (Units.ext (Matrix.ext fun p q ↦ ?_))
  change embedOddMatrix j k hjk _ p q = embedOddMatrix i k (hij.trans hjk) _ p q
  by_cases hp1 : k - j ≤ p.1 ∧ p.1 ≤ j + k
  · by_cases hq1 : k - j ≤ q.1 ∧ q.1 ≤ j + k
    · rw [embedOddMatrix_apply_of_mem hjk _ hp1 hq1]
      change embedOddMatrix i j hij _ _ _ = _
      by_cases hp2 : j - i ≤ p.1 - (k - j) ∧ p.1 - (k - j) ≤ i + j
      · have hp3 : k - i ≤ p.1 ∧ p.1 ≤ i + k := by omega
        by_cases hq2 : j - i ≤ q.1 - (k - j) ∧ q.1 - (k - j) ≤ i + j
        · rw [embedOddMatrix_apply_of_mem hij _ hp2 hq2,
            embedOddMatrix_apply_of_mem (hij.trans hjk) _ hp3 (by omega)]
          exact congr_arg₂ ((A : GL (Fin (2 * i + 1)) R) : Matrix (Fin (2 * i + 1))
            (Fin (2 * i + 1)) R) (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
        · rw [embedOddMatrix_apply_of_not_right hij _ hp2 hq2,
            embedOddMatrix_apply_of_not_right (hij.trans hjk) _ hp3 (by omega)]
      · rw [embedOddMatrix_apply_of_not_left hij _ hp2,
          embedOddMatrix_apply_of_not_left (hij.trans hjk) _ (by omega)]
        by_cases hpq : p = q; · subst hpq; simp
        · have hne : (⟨p.1 - (k - j), by omega⟩ : Fin (2 * j + 1)) ≠ ⟨q.1 - (k - j), by omega⟩ :=
            fun h ↦ hpq (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          simp [hpq, hne]
    · rw [embedOddMatrix_apply_of_not_right hjk _ hp1 hq1]
      by_cases hp3 : k - i ≤ p.1 ∧ p.1 ≤ i + k
      · rw [embedOddMatrix_apply_of_not_right (hij.trans hjk) _ hp3 (by omega)]
      · have hpq : p ≠ q := fun h ↦ by subst h; exact hq1 hp1
        rw [embedOddMatrix_apply_of_not_left (hij.trans hjk) _ hp3]; simp [hpq]
  · rw [embedOddMatrix_apply_of_not_left hjk _ hp1,
      embedOddMatrix_apply_of_not_left (hij.trans hjk) _ (by omega)]

private lemma embedOdd_sub_cancel {i j : ℕ} (h : i ≤ j) (x : Fin (2 * i + 1)) :
    (⟨(⟨x.1 + (j - i), by omega⟩ : Fin (2 * j + 1)).1 - (j - i),
      by dsimp only; omega⟩ : Fin (2 * i + 1)) = x := Fin.ext (Nat.add_sub_cancel _ _)

/-- Every transition map `embedOddSystem R i j h` is injective. -/
theorem embedOddSystem_injective (R : Type*) [Ring R] {i j : ℕ} (h : i ≤ j) :
    Function.Injective (embedOddSystem R i j h) := by
  intro A B hAB; apply UpperUnitriangularGroup.ext; intro a b _
  have hentry := congrArg (fun g : upperUnitriangularGroup (Fin (2 * j + 1)) R ↦
      ((g : GL (Fin (2 * j + 1)) R) : Matrix (Fin (2 * j + 1)) (Fin (2 * j + 1)) R)
        ⟨a.1 + (j - i), by omega⟩ ⟨b.1 + (j - i), by omega⟩) hAB
  change embedOddMatrix i j h _ _ _ = embedOddMatrix i j h _ _ _ at hentry
  rw [embedOddMatrix_apply_of_mem h _ (by dsimp; omega) (by dsimp; omega),
    embedOddMatrix_apply_of_mem h _ (by dsimp; omega) (by dsimp; omega),
    embedOdd_sub_cancel h a, embedOdd_sub_cancel h b] at hentry; exact hentry

/-- The transition maps `embedOddSystem R i j h` preserve and reflect `superdiagBiPositiveCone`. -/
theorem mem_superdiagBiPositiveCone_embedOddSystem_iff (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {i j : ℕ} (h : i ≤ j)
    (A : upperUnitriangularGroup (Fin (2 * i + 1)) R) :
    A ∈ superdiagBiPositiveCone (2 * i + 1) R ↔
      embedOddSystem R i j h A ∈ superdiagBiPositiveCone (2 * j + 1) R := by
  rw [mem_superdiagBiPositiveCone_iff, mem_superdiagBiPositiveCone_iff]; constructor
  · rintro ⟨a₀, b₀, hab₀, hpos, hmin⟩
    let a₀' : Fin (2 * j + 1) := ⟨a₀.1 + (j - i), by omega⟩
    let b₀' : Fin (2 * j + 1) := ⟨b₀.1 + (j - i), by omega⟩
    refine ⟨a₀', b₀', Fin.mk_lt_mk.mpr (by omega), ?_, fun p q hpq hlt ↦ ?_⟩
    · change 0 < embedOddMatrix i j h _ a₀' b₀'
      rw [embedOddMatrix_apply_of_mem h _ (by dsimp [a₀']; omega) (by dsimp [b₀']; omega),
        embedOdd_sub_cancel h a₀, embedOdd_sub_cancel h b₀]; exact hpos
    · change embedOddMatrix i j h _ p q = 0
      by_cases hp : j - i ≤ p.1 ∧ p.1 ≤ i + j
      · by_cases hq : j - i ≤ q.1 ∧ q.1 ≤ i + j
        · rw [embedOddMatrix_apply_of_mem h _ hp hq]; have _hpq_lt : p.1 < q.1 := hpq
          refine hmin _ _ (Fin.mk_lt_mk.mpr (by omega)) ?_
          rcases hlt with hlt | ⟨heq, hlt⟩
          · exact Or.inl (by dsimp only [a₀', b₀'] at hlt ⊢; omega)
          · exact Or.inr ⟨by dsimp only [a₀', b₀'] at heq ⊢; omega,
              by dsimp only [a₀'] at hlt ⊢; omega⟩
        · exact embedOddMatrix_apply_of_not_right h _ hp hq
      · rw [embedOddMatrix_apply_of_not_left h _ hp]; simp [hpq.ne]
  · rintro ⟨p₀, q₀, hpq₀, hpos, hmin⟩
    change 0 < embedOddMatrix i j h _ p₀ q₀ at hpos
    have hp₀ : j - i ≤ p₀.1 ∧ p₀.1 ≤ i + j := by
      by_contra hnot; rw [embedOddMatrix_apply_of_not_left h _ hnot] at hpos; simp [hpq₀.ne] at hpos
    have hq₀ : j - i ≤ q₀.1 ∧ q₀.1 ≤ i + j := by
      by_contra hnot
      rw [embedOddMatrix_apply_of_not_right h _ hp₀ hnot] at hpos; exact lt_irrefl (0 : R) hpos
    refine ⟨⟨p₀.1 - (j - i), by omega⟩, ⟨q₀.1 - (j - i), by omega⟩, Fin.mk_lt_mk.mpr (by omega),
      by rwa [embedOddMatrix_apply_of_mem h _ hp₀ hq₀] at hpos, fun a b hab hlt ↦ ?_⟩
    let a' : Fin (2 * j + 1) := ⟨a.1 + (j - i), by omega⟩
    let b' : Fin (2 * j + 1) := ⟨b.1 + (j - i), by omega⟩
    have _hpq₀_lt : p₀.1 < q₀.1 := hpq₀; have _hab_lt : a.1 < b.1 := hab
    have h0 := hmin a' b' (Fin.mk_lt_mk.mpr (by omega)) (by
      rcases hlt with hlt | ⟨heq, hlt⟩
      · exact Or.inl (by dsimp only [a', b'] at hlt ⊢; omega)
      · exact Or.inr ⟨by dsimp only [a', b'] at heq ⊢; omega, by dsimp only [a'] at hlt ⊢; omega⟩)
    change embedOddMatrix i j h _ a' b' = 0 at h0
    rw [embedOddMatrix_apply_of_mem h _ (by dsimp [a']; omega) (by dsimp [b']; omega),
      embedOdd_sub_cancel h a, embedOdd_sub_cancel h b] at h0; exact h0

/-- Single-step centered block embedding `A ↦ diag(1, A, 1)` from `U_{2n+1}(R)` into
`U_{2(n+1)+1}(R)`. -/
def embedOddStep (n : ℕ) (R : Type*) [Ring R] :
    upperUnitriangularGroup (Fin (2 * n + 1)) R →*
      upperUnitriangularGroup (Fin (2 * (n + 1) + 1)) R :=
  embedOddSystem R n (n + 1) (Nat.le_succ n)

/-- Definitional formula for `embedOddStep`. -/
theorem embedOddStep_def (n : ℕ) (R : Type*) [Ring R] :
    embedOddStep n R = embedOddSystem R n (n + 1) (Nat.le_succ n) := by rfl

/-- Entrywise evaluation of `embedOddStep n R`: `diag(1, A, 1)`. -/
@[simp, grind =]
theorem coe_embedOddStep_apply (n : ℕ) (R : Type*) [Ring R]
    (A : upperUnitriangularGroup (Fin (2 * n + 1)) R) (p q : Fin (2 * (n + 1) + 1)) :
    ((embedOddStep n R A : GL (Fin (2 * (n + 1) + 1)) R) :
        Matrix (Fin (2 * (n + 1) + 1)) (Fin (2 * (n + 1) + 1)) R) p q =
      if hp : 1 ≤ p.1 ∧ p.1 ≤ 2 * n + 1 then
        if hq : 1 ≤ q.1 ∧ q.1 ≤ 2 * n + 1 then
          ((A : GL (Fin (2 * n + 1)) R) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R)
            ⟨p.1 - 1, by omega⟩ ⟨q.1 - 1, by omega⟩
        else 0
      else if p = q then 1 else 0 := by
  rw [embedOddStep_def, coe_embedOddSystem_apply]
  simp only [show n + 1 - n = 1 by omega, show n + (n + 1) = 2 * n + 1 by omega]

/-- The single-step centered embedding `embedOddStep n R` is injective. -/
theorem embedOddStep_injective (n : ℕ) (R : Type*) [Ring R] :
    Function.Injective (embedOddStep n R) := embedOddSystem_injective R (Nat.le_succ n)

/-- `embedOddStep n R` preserves and reflects `superdiagBiPositiveCone`. -/
theorem mem_superdiagBiPositiveCone_embedOddStep_iff (n : ℕ) (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (A : upperUnitriangularGroup (Fin (2 * n + 1)) R) :
    A ∈ superdiagBiPositiveCone (2 * n + 1) R ↔
      embedOddStep n R A ∈ superdiagBiPositiveCone (2 * (n + 1) + 1) R :=
  mem_superdiagBiPositiveCone_embedOddSystem_iff R (Nat.le_succ n) A

/-- The centered block embeddings `embedOddSystem R` form a directed system over `ℕ`. -/
instance instDirectedSystemEmbedOddSystem (R : Type*) [Ring R] :
    DirectedSystem (fun n ↦ upperUnitriangularGroup (Fin (2 * n + 1)) R)
      (fun i j h ↦ embedOddSystem R i j h) where
  map_self {_} A := embedOddSystem_refl R _ A
  map_map {_ _ _} hij hjk A := embedOddSystem_trans R hij hjk A

/-- The infinite upper-unitriangular group `U_∞(R)` as the direct limit of `U_{2n+1}(R)` along the
centered block embeddings `embedOddSystem R`. -/
abbrev InfiniteUpperUnitriangular (R : Type*) [Ring R] : Type _ :=
  DirectLimit (fun n ↦ upperUnitriangularGroup (Fin (2 * n + 1)) R)
    (fun i j h ↦ embedOddSystem R i j h)

/-- The canonical embedding `U_{2n+1}(R) →* U_∞(R)` into the infinite upper-unitriangular group. -/
def ofOdd (R : Type*) [Ring R] (n : ℕ) :
    upperUnitriangularGroup (Fin (2 * n + 1)) R →* InfiniteUpperUnitriangular R :=
  DirectLimit.Monoid.of _ (fun i j h ↦ embedOddSystem R i j h) n

private theorem ofOdd_apply (R : Type*) [Ring R] (n : ℕ)
    (A : upperUnitriangularGroup (Fin (2 * n + 1)) R) : ofOdd R n A = ⟦⟨n, A⟩⟧ :=
  DirectLimit.Monoid.of_apply (f := fun i j h ↦ embedOddSystem R i j h) n A

/-- The canonical maps `ofOdd` are compatible with `embedOddSystem`. -/
@[simp]
theorem ofOdd_embedOddSystem {R : Type*} [Ring R] {i j : ℕ} (h : i ≤ j)
    (A : upperUnitriangularGroup (Fin (2 * i + 1)) R) :
    ofOdd R j (embedOddSystem R i j h A) = ofOdd R i A :=
  DirectLimit.Monoid.of_f (f := fun i j h ↦ embedOddSystem R i j h) h A

/-- The canonical maps `ofOdd` are compatible with `embedOddStep`. -/
@[simp]
theorem ofOdd_embedOddStep {R : Type*} [Ring R] (n : ℕ)
    (A : upperUnitriangularGroup (Fin (2 * n + 1)) R) :
    ofOdd R (n + 1) (embedOddStep n R A) = ofOdd R n A := ofOdd_embedOddSystem (Nat.le_succ n) A

/-- Every canonical homomorphism `ofOdd R n : U_{2n+1}(R) →* U_∞(R)` is injective. -/
theorem ofOdd_injective (R : Type*) [Ring R] (n : ℕ) : Function.Injective (ofOdd R n) := by
  intro A B hAB; rw [ofOdd_apply, ofOdd_apply] at hAB
  exact DirectLimit.mk_injective _ (fun _ _ h ↦ embedOddSystem_injective R h) n hAB

private lemma exists_ofOdd {R : Type*} [Ring R] (x : InfiniteUpperUnitriangular R) :
    ∃ n A, ofOdd R n A = x :=
  let ⟨n, A, hx⟩ := DirectLimit.exists_eq_mk (fun i j h ↦ embedOddSystem R i j h) x
  ⟨n, A, hx ▸ ofOdd_apply R n A⟩

/-- Canonical bi-positive cone on `InfiniteUpperUnitriangular R`, assembled from the compatible
superdiagonal bi-positive cones `superdiagBiPositiveCone (2 * n + 1) R`. -/
def InfiniteUpperUnitriangular.biPositiveCone (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] : Group.BiPositiveCone (InfiniteUpperUnitriangular R) where
  carrier := {x : InfiniteUpperUnitriangular R |
    ∃ n A, ofOdd R n A = x ∧ A ∈ superdiagBiPositiveCone (2 * n + 1) R}
  mul_mem' {x y} := by
    rintro ⟨m, A, rfl, hA⟩ ⟨n, B, rfl, hB⟩; let k := max m n
    exact ⟨k, embedOddSystem R m k (le_max_left m n) A * embedOddSystem R n k (le_max_right m n) B,
      by rw [map_mul, ofOdd_embedOddSystem, ofOdd_embedOddSystem],
      (superdiagBiPositiveCone (2 * k + 1) R).mul_mem
        ((mem_superdiagBiPositiveCone_embedOddSystem_iff R (le_max_left m n) A).mp hA)
        ((mem_superdiagBiPositiveCone_embedOddSystem_iff R (le_max_right m n) B).mp hB)⟩
  one_notMem' := by
    rintro ⟨n, A, h1, hA⟩; rw [← map_one (ofOdd R n)] at h1; rw [ofOdd_injective R n h1] at hA
    exact (superdiagBiPositiveCone (2 * n + 1) R).one_notMem hA
  trichotomy' x := by
    obtain ⟨n, A, rfl⟩ := exists_ofOdd x
    rcases (superdiagBiPositiveCone (2 * n + 1) R).trichotomy A with rfl | hpos | hneg
    · exact Or.inl (map_one _)
    · exact Or.inr (Or.inl ⟨n, A, rfl, hpos⟩)
    · exact Or.inr (Or.inr ⟨n, A⁻¹, map_inv _ _, hneg⟩)
  conj_mem' g {x} := by
    rintro ⟨n, A, rfl, hA⟩; obtain ⟨m, X, rfl⟩ := exists_ofOdd g; let k := max m n
    exact ⟨k, embedOddSystem R m k (le_max_left m n) X * embedOddSystem R n k (le_max_right m n) A *
        (embedOddSystem R m k (le_max_left m n) X)⁻¹,
      by rw [map_mul, map_mul, map_inv, ofOdd_embedOddSystem, ofOdd_embedOddSystem],
      (superdiagBiPositiveCone (2 * k + 1) R).conj_mem _
        ((mem_superdiagBiPositiveCone_embedOddSystem_iff R (le_max_right m n) A).mp hA)⟩

/-- Definitional unfolding of `InfiniteUpperUnitriangular.biPositiveCone`. -/
theorem InfiniteUpperUnitriangular.biPositiveCone_def (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    (InfiniteUpperUnitriangular.biPositiveCone R : Set (InfiniteUpperUnitriangular R)) =
      {x : InfiniteUpperUnitriangular R |
        ∃ n A, ofOdd R n A = x ∧ A ∈ superdiagBiPositiveCone (2 * n + 1) R} := by rfl

/-- An element `ofOdd R n A` lies in `InfiniteUpperUnitriangular.biPositiveCone R` if and only if
`A ∈ superdiagBiPositiveCone (2 * n + 1) R`. -/
@[simp, grind =]
theorem InfiniteUpperUnitriangular.mem_biPositiveCone_ofOdd_iff {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {A : upperUnitriangularGroup (Fin (2 * n + 1)) R} :
    ofOdd R n A ∈ InfiniteUpperUnitriangular.biPositiveCone R ↔
      A ∈ superdiagBiPositiveCone (2 * n + 1) R := by
  change (∃ m B, ofOdd R m B = ofOdd R n A ∧ B ∈ superdiagBiPositiveCone (2 * m + 1) R) ↔ _
  refine ⟨?_, fun hA ↦ ⟨n, A, rfl, hA⟩⟩; rintro ⟨m, B, hmB, hB⟩; let k := max m n
  have hk : embedOddSystem R m k (le_max_left m n) B = embedOddSystem R n k (le_max_right m n) A :=
    ofOdd_injective R k (by rw [ofOdd_embedOddSystem, ofOdd_embedOddSystem, hmB])
  have hBk := (mem_superdiagBiPositiveCone_embedOddSystem_iff R (le_max_left m n) B).mp hB
  rw [hk] at hBk
  exact (mem_superdiagBiPositiveCone_embedOddSystem_iff R (le_max_right m n) A).mpr hBk

/-- Over any strictly ordered ring `R`, the infinite upper-unitriangular group
`InfiniteUpperUnitriangular R` is bi-orderable. -/
theorem InfiniteUpperUnitriangular.isBiOrderable (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] : Group.IsBiOrderable (InfiniteUpperUnitriangular R) :=
  Group.isBiOrderable_iff_nonempty_biPositiveCone.mpr ⟨InfiniteUpperUnitriangular.biPositiveCone R⟩

/-- Over any nontrivial ring `R`, `InfiniteUpperUnitriangular R` is nontrivial. -/
instance InfiniteUpperUnitriangular.instNontrivial (R : Type*) [Ring R] [Nontrivial R] :
    Nontrivial (InfiniteUpperUnitriangular R) := by
  let x : upperUnitriangularGroup (Fin 3) R := elemTransvection 0 1 (by decide) 1
  refine ⟨⟨ofOdd R 1 x, 1, fun h ↦ ?_⟩⟩; rw [← map_one (ofOdd R 1)] at h
  have hentry := congrArg (fun g : upperUnitriangularGroup (Fin 3) R ↦
    ((g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 0 1) (ofOdd_injective R 1 h)
  simp [x] at hentry

end InfiniteUnipotent

end PaperLib.UpperUnitriangularGroup
