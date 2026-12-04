/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChordDiagram.PartialMatching

/-!
# Prefix-Free Partial Matchings and Refined $q$-Enumeration

Combinatorial and $q$-enumerative theory of prefix-free partial matchings
$\mathrm{Mat}_{2p+j,p}^{>j}$ (`PrefixFreePartialMatching p j`: partial matchings on
`Fin (2 * p + j)` with `p` arcs having no closers in `{0, ..., j - 1}`) and their refinement
$\mathrm{Mat}_{2p+j,p}^{>j}(i)$ (`RefinedPrefixFreePartialMatching p j i`: exact `i` openers
among the first `j` vertices), culminating in their polynomial $q$-enumeration formulas over any
commutative ring and unweighted cardinalities at $q = 1$ (under standard Lean axioms).

## Main declarations

- `TauCeti.IsPrefixFreePartialMatching`, `TauCeti.isPrefixFreePartialMatching_iff`,
  `TauCeti.PrefixFreePartialMatching`, `TauCeti.PrefixFreePartialMatching.ext`,
  `TauCeti.RefinedPrefixFreePartialMatching`, `TauCeti.RefinedPrefixFreePartialMatching.ext`:
  prefix-free and refined partial matchings and their extensionality characterizations.
- `TauCeti.sum_q_pow_stat_refinedPrefixFreePartialMatching`,
  `TauCeti.sum_q_pow_stat_prefixFreePartialMatching`: exact $q$-enumeration formulas for
  $\mathrm{Mat}_{2p+j,p}^{>j}(i)$ and $\mathrm{Mat}_{2p+j,p}^{>j}$ over any commutative ring.
- `TauCeti.card_refinedPrefixFreePartialMatching`, `TauCeti.card_prefixFreePartialMatching`:
  unweighted cardinalities obtained by specializing $q = 1$.
- `TauCeti.prefixFreeWitness`, `TauCeti.refinedPrefixFreeWitness`,
  `TauCeti.not_isPrefixFreePartialMatching_witness`: non-vacuity and sharpness witnesses.
-/

public section

open scoped Nat

namespace TauCeti

/-! ### Prefix-free partial matchings $\mathrm{Mat}_{2p+j,p}^{>j}$ -/

section PrefixFreePartialMatching

/-- A partial matching on `Fin (2 * p + j)` with `p` arcs is **prefix-free** (with respect to
the first `j` vertices) when no arc has its closer in `{0, ..., j - 1}`. -/
@[expose]
def IsPrefixFreePartialMatching (p j : ℕ) (M : PartialMatching (2 * p + j) p) : Prop :=
  ∀ x : Fin (2 * p + j), M.val x < x → j ≤ (x : ℕ)

/-- Definitional characterization of `IsPrefixFreePartialMatching`. -/
@[grind =]
theorem isPrefixFreePartialMatching_iff {p j : ℕ} (M : PartialMatching (2 * p + j) p) :
    IsPrefixFreePartialMatching p j M ↔ ∀ x : Fin (2 * p + j), M.val x < x → j ≤ (x : ℕ) :=
  Iff.rfl

instance instDecidableIsPrefixFreePartialMatching (p j : ℕ)
    (M : PartialMatching (2 * p + j) p) :
    Decidable (IsPrefixFreePartialMatching p j M) :=
  inferInstanceAs (Decidable (∀ x : Fin (2 * p + j), M.val x < x → j ≤ (x : ℕ)))

/-- Prefix-free partial matchings $\mathrm{Mat}_{2p+j,p}^{>j}$: elements of
`PartialMatching (2 * p + j) p` having no closers among the first `j` vertices. -/
@[expose]
def PrefixFreePartialMatching (p j : ℕ) : Type :=
  {M : PartialMatching (2 * p + j) p // IsPrefixFreePartialMatching p j M}

instance instFintypePrefixFreePartialMatching (p j : ℕ) :
    Fintype (PrefixFreePartialMatching p j) :=
  inferInstanceAs (Fintype {M : PartialMatching (2 * p + j) p //
    IsPrefixFreePartialMatching p j M})

instance instDecidableEqPrefixFreePartialMatching (p j : ℕ) :
    DecidableEq (PrefixFreePartialMatching p j) :=
  inferInstanceAs (DecidableEq {M : PartialMatching (2 * p + j) p //
    IsPrefixFreePartialMatching p j M})

/-- Extensionality for `PrefixFreePartialMatching`. -/
@[ext]
theorem PrefixFreePartialMatching.ext {p j : ℕ} {M₁ M₂ : PrefixFreePartialMatching p j}
    (h : M₁.1 = M₂.1) : M₁ = M₂ :=
  Subtype.ext h

/-- Refined prefix-free partial matchings $\mathrm{Mat}_{2p+j,p}^{>j}(i)$: prefix-free
partial matchings having exactly `i` openers among the first `j` vertices. -/
@[expose]
def RefinedPrefixFreePartialMatching (p j i : ℕ) : Type :=
  {M : PrefixFreePartialMatching p j //
    (M.1.openers.filter fun x : Fin (2 * p + j) ↦ (x : ℕ) < j).card = i}

instance instFintypeRefinedPrefixFreePartialMatching (p j i : ℕ) :
    Fintype (RefinedPrefixFreePartialMatching p j i) :=
  inferInstanceAs (Fintype {M : PrefixFreePartialMatching p j //
    (M.1.openers.filter fun x : Fin (2 * p + j) ↦ (x : ℕ) < j).card = i})

instance instDecidableEqRefinedPrefixFreePartialMatching (p j i : ℕ) :
    DecidableEq (RefinedPrefixFreePartialMatching p j i) :=
  inferInstanceAs (DecidableEq {M : PrefixFreePartialMatching p j //
    (M.1.openers.filter fun x : Fin (2 * p + j) ↦ (x : ℕ) < j).card = i})

/-- Extensionality for `RefinedPrefixFreePartialMatching`. -/
@[ext]
theorem RefinedPrefixFreePartialMatching.ext {p j i : ℕ}
    {M₁ M₂ : RefinedPrefixFreePartialMatching p j i} (h : M₁.1 = M₂.1) : M₁ = M₂ :=
  Subtype.ext h

private def AllOpenersPartialMatching (n b i : ℕ) : Type :=
  {M : PartialMatching n b // ∀ x : Fin n, (x : ℕ) < i → x < M.val x}

private noncomputable instance (n b i : ℕ) : Fintype (AllOpenersPartialMatching n b i) := by
  classical exact inferInstanceAs (Fintype {M : PartialMatching n b // _})

private noncomputable def allOpenersArcZeroEquiv {a b i : ℕ} (k : Fin (a + 1)) (hk : i ≤ k.1) :
    {M : AllOpenersPartialMatching (a + 2) (b + 1) (i + 1) // M.1.val 0 = k.succ} ≃
      AllOpenersPartialMatching a b i where
  toFun M :=
    let M₀ := M.1.1.deleteArcZero k M.2
    ⟨M₀, fun x hx ↦ by
      have hxlt : x.castSucc < k := Fin.lt_def.mpr (lt_of_lt_of_le hx hk)
      have he : PartialMatching.complZeroSuccOrderEmb k x = ⟨x.1 + 1, by omega⟩ := by
        ext; simp [Fin.succAbove_of_castSucc_lt _ _ hxlt]
      rw [← (PartialMatching.complZeroSuccOrderEmb k).lt_iff_lt,
        PartialMatching.deleteArcZero_apply, he]
      exact M.1.2 ⟨x.1 + 1, by omega⟩ (Nat.succ_lt_succ hx)⟩
  invFun M₀ :=
    let M' := M₀.1.insertArcZero k
    ⟨⟨M'.1, fun y hy ↦ by
      rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨x, rfl⟩
      · rw [M'.2]; exact Fin.succ_pos _
      · have hx : (x : ℕ) < i := by simpa [Fin.val_succ] using hy
        let x' : Fin a := ⟨x.1, by omega⟩
        have hxlt : x'.castSucc < k := Fin.lt_def.mpr (lt_of_lt_of_le hx hk)
        have he : PartialMatching.complZeroSuccOrderEmb k x' = x.succ := by
          ext; simp [Fin.succAbove_of_castSucc_lt _ _ hxlt, x']
        rw [← he, PartialMatching.insertArcZero_val_apply_mem,
          (PartialMatching.complZeroSuccOrderEmb k).lt_iff_lt]
        exact M₀.2 x' hx⟩, M'.2⟩
  left_inv M := by
    apply Subtype.ext; apply Subtype.ext; apply PartialMatching.ext; apply Equiv.ext; intro y
    dsimp only
    exact congrArg (fun P ↦ P.1.val y) ((PartialMatching.arcZeroEquiv k).left_inv ⟨M.1.1, M.2⟩)
  right_inv M₀ := Subtype.ext ((PartialMatching.arcZeroEquiv k).right_inv M₀.1)

private lemma sum_q_pow_stat_allOpeners {R : Type*} [CommRing R] (q : R)
    (n b i : ℕ) (hib : i ≤ b) (h2i : 2 * i ≤ n) :
    ∑ M : AllOpenersPartialMatching n b i, q ^ M.1.stat =
      q ^ (i * (i - 1) / 2) * (∏ t ∈ Finset.range i, QAnalogue.qInt q (n - i - t)) *
        QAnalogue.qBinom q (n - 2 * i) (2 * (b - i)) *
        QCalculus.qDoubleFactorialOdd q (b - i) := by
  induction i generalizing n b with
  | zero =>
    simp only [Nat.zero_sub, Nat.zero_mul, Nat.zero_div, pow_zero, one_mul, Finset.prod_range_zero,
      Nat.sub_zero]
    let e0 : AllOpenersPartialMatching n b 0 ≃ PartialMatching n b :=
      ⟨fun M ↦ M.1, fun M ↦ ⟨M, fun _ hx ↦ absurd hx (Nat.not_lt_zero _)⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.sum_equiv e0 (fun M ↦ q ^ M.1.stat) (fun M ↦ q ^ M.stat) fun _ ↦ rfl]
    exact sum_q_pow_stat_partialMatching q n b
  | succ i ih =>
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 2 := ⟨n - 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hfib :
        ∑ M : AllOpenersPartialMatching (a + 2) (b' + 1) (i + 1), q ^ M.1.stat =
          ∑ k : Fin (a + 1),
            ∑ M : {M : AllOpenersPartialMatching (a + 2) (b' + 1) (i + 1) //
                M.1.val 0 = k.succ},
              q ^ M.1.1.stat := by
      rw [← Finset.sum_fiberwise
        (Finset.univ : Finset (AllOpenersPartialMatching (a + 2) (b' + 1) (i + 1)))
        (fun M ↦ M.1.val 0) (fun M ↦ q ^ M.1.stat), Fin.sum_univ_succ]
      have h0 : (Finset.univ.filter fun M : AllOpenersPartialMatching (a + 2) (b' + 1) (i + 1) ↦
          M.1.val 0 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro M _ h
        have hlt := M.2 0 (Nat.succ_pos _)
        rw [h] at hlt
        exact lt_irrefl _ hlt
      rw [h0, Finset.sum_empty, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_coe_sort]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl
    let tailVal : R :=
      q ^ (i * (i - 1) / 2) * (∏ t ∈ Finset.range i, QAnalogue.qInt q (a - i - t)) *
        QAnalogue.qBinom q (a - 2 * i) (2 * (b' - i)) *
        QCalculus.qDoubleFactorialOdd q (b' - i)
    have hterm : ∀ k : Fin (a + 1),
        ∑ M : {M : AllOpenersPartialMatching (a + 2) (b' + 1) (i + 1) // M.1.val 0 = k.succ},
          q ^ M.1.1.stat = (if i ≤ k.1 then q ^ k.1 else 0) * tailVal := by
      intro k
      split_ifs with hk
      · rw [← Equiv.sum_comp (allOpenersArcZeroEquiv k hk).symm]
        have hs : ∀ M₀ : AllOpenersPartialMatching a b' i,
            ((allOpenersArcZeroEquiv k hk).symm M₀).1.1.stat = M₀.1.stat + k.1 :=
          fun M₀ ↦ PartialMatching.stat_insertArcZero M₀.1 k
        simp_rw [hs, add_comm _ k.1, pow_add, ← Finset.mul_sum, ih a b' (by omega) (by omega)]
        rfl
      · have hempty : IsEmpty
            {M : AllOpenersPartialMatching (a + 2) (b' + 1) (i + 1) // M.1.val 0 = k.succ} :=
          ⟨fun ⟨M, hM⟩ ↦ by
            have hk1 := M.2 k.succ (by simpa [Fin.val_succ] using Nat.not_le.mp hk)
            rw [M.1.apply_eq_of_apply_eq hM] at hk1
            exact Nat.not_lt_zero _ hk1⟩
        simp
    have hksum : (∑ k : Fin (a + 1), if i ≤ k.1 then q ^ k.1 else 0) =
        q ^ i * QAnalogue.qInt q (a + 1 - i) := by
      rw [← Finset.sum_filter, QAnalogue.qInt_def, Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k.1 - i) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_range]; omega
      · intro k₁ h₁ k₂ h₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Fin.ext (by omega)
      · intro t ht
        simp only [Finset.mem_range] at ht
        exact ⟨⟨i + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [← pow_add, Nat.add_sub_cancel' hk]
    have hpow : (i + 1) * (i + 1 - 1) / 2 = i + i * (i - 1) / 2 := by
      cases i with
      | zero => simp
      | succ m =>
        have h2 : (m + 2) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by ring
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel, h2, Nat.mul_add_div (by omega)]
    have hprod : ∏ t ∈ Finset.range (i + 1), QAnalogue.qInt q (a + 2 - (i + 1) - t) =
        QAnalogue.qInt q (a + 1 - i) * ∏ t ∈ Finset.range i, QAnalogue.qInt q (a - i - t) := by
      rw [Finset.prod_range_succ']
      have h0 : a + 2 - (i + 1) - 0 = a + 1 - i := by omega
      have hsub : ∀ t, a + 2 - (i + 1) - (t + 1) = a - i - t := fun t ↦ by omega
      simp_rw [h0, hsub, mul_comm]
    rw [hfib]
    simp_rw [hterm, ← Finset.sum_mul, hksum]
    dsimp only [tailVal]
    rw [show a + 2 - 2 * (i + 1) = a - 2 * i by omega, show b' + 1 - (i + 1) = b' - i by omega,
      hpow, hprod, pow_add]
    ring

private lemma card_filter_map {α β : Type*} (s : Finset α) (e : α ↪ β)
    (P : β → Prop) [DecidablePred P] (Q : α → Prop) [DecidablePred Q]
    (h : ∀ x ∈ s, P (e x) ↔ Q x) : ((s.map e).filter P).card = (s.filter Q).card := by
  symm
  exact Finset.card_bij (fun x _ ↦ e x)
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_map] at hx ⊢
      exact ⟨⟨x, hx.1, rfl⟩, (h x hx.1).mpr hx.2⟩)
    (fun _ _ _ _ hxy ↦ e.injective hxy)
    (fun y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_map] at hy ⊢
      rcases hy.1 with ⟨x, hx, rfl⟩; exact ⟨x, ⟨hx, (h x hx).mp hy.2⟩, rfl⟩)

private lemma qBinom_eq_sum_powersetCard {R : Type*} [CommSemiring R] (q : R) (j i : ℕ) :
    ∑ A ∈ (Finset.univ : Finset (Fin j)).powersetCard i,
      q ^ (∑ c ∈ (Finset.univ : Finset (Fin j)) \ A, (A.filter fun a ↦ c < a).card) =
      QAnalogue.qBinom q j i := by
  induction j generalizing i with
  | zero => cases i <;> simp
  | succ j ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [QAnalogue.qBinom_succ_succ]
      let p0 := ((Finset.univ : Finset (Fin (j + 1))).powersetCard (i + 1)).filter
        fun A : Finset (Fin (j + 1)) ↦ (0 : Fin (j + 1)) ∉ A
      let p1 := ((Finset.univ : Finset (Fin (j + 1))).powersetCard (i + 1)).filter
        fun A : Finset (Fin (j + 1)) ↦ (0 : Fin (j + 1)) ∈ A
      have hsplit : (Finset.univ : Finset (Fin (j + 1))).powersetCard (i + 1) = p0 ∪ p1 := by
        ext A; simp only [p0, p1, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint p0 p1 := Finset.disjoint_left.mpr fun A h1 h2 ↦
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      let invWt : ∀ {n : ℕ}, Finset (Fin n) → ℕ := fun {n} A ↦
        ∑ c ∈ (Finset.univ : Finset (Fin n)) \ A, (A.filter fun a ↦ c < a).card
      have hp0 : q ^ (i + 1) * QAnalogue.qBinom q j (i + 1) = ∑ A ∈ p0, q ^ invWt A := by
        rw [← ih (i + 1), Finset.mul_sum]
        refine Finset.sum_bij (fun A _ ↦ A.map (Fin.succOrderEmb j).toEmbedding) ?_ ?_ ?_ ?_
        · intro A hA
          rcases Finset.mem_powersetCard.mp hA with ⟨_, hcard⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            simpa using hcard⟩, ?_⟩
          simp [Finset.mem_map]
        · intro A₁ _ A₂ _ h
          exact Finset.map_injective (Fin.succOrderEmb j).toEmbedding h
        · intro B hB
          rcases Finset.mem_filter.mp hB with ⟨hBp, h0B⟩
          rcases Finset.mem_powersetCard.mp hBp with ⟨_, hcard⟩
          let A : Finset (Fin j) := Finset.univ.filter fun x ↦ x.succ ∈ B
          have hAB : A.map (Fin.succOrderEmb j).toEmbedding = B := by
            ext y; refine Fin.cases (by simp [h0B]) (fun x ↦ by simp [A]) y
          refine ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hAB⟩
          rw [← Finset.card_map (Fin.succOrderEmb j).toEmbedding, hAB, hcard]
        · intro A hA
          rcases Finset.mem_powersetCard.mp hA with ⟨_, hcard⟩
          let B := A.map (Fin.succOrderEmb j).toEmbedding
          have h0in : (0 : Fin (j + 1)) ∈ (Finset.univ : Finset (Fin (j + 1))) \ B := by simp [B]
          have hrest : ((Finset.univ : Finset (Fin (j + 1))) \ B).erase 0 =
              ((Finset.univ : Finset (Fin j)) \ A).map (Fin.succOrderEmb j).toEmbedding := by
            ext y; refine Fin.cases (by simp) (fun x ↦ by simp [B]) y
          have h0wt : (B.filter fun a ↦ (0 : Fin (j + 1)) < a).card = i + 1 := by
            have hf : B.filter (fun a ↦ (0 : Fin (j + 1)) < a) = B := by
              ext y
              simp only [Finset.mem_filter, B, Finset.mem_map, RelEmbedding.coe_toEmbedding,
                Fin.coe_succOrderEmb, and_iff_left_iff_imp]
              rintro ⟨x, _, rfl⟩; exact Fin.succ_pos x
            rw [hf, Finset.card_map, hcard]
          have hsum : invWt B = (i + 1) + invWt A := by
            dsimp [invWt]
            rw [← Finset.add_sum_erase _ _ h0in, h0wt, hrest, Finset.sum_map]
            congr 1
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            exact card_filter_map A (Fin.succOrderEmb j).toEmbedding
              (fun a ↦ (Fin.succOrderEmb j c) < a) (fun a ↦ c < a) fun _ _ ↦ by simp
          rw [hsum, pow_add, pow_add]; ring
      have hp1 : QAnalogue.qBinom q j i = ∑ A ∈ p1, q ^ invWt A := by
        rw [← ih i]
        refine Finset.sum_bij (fun A _ ↦ insert 0 (A.map (Fin.succOrderEmb j).toEmbedding))
          ?_ ?_ ?_ ?_
        · intro A hA
          rcases Finset.mem_powersetCard.mp hA with ⟨_, hcard⟩
          have h0not : (0 : Fin (j + 1)) ∉ A.map (Fin.succOrderEmb j).toEmbedding := by simp
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
            Finset.mem_insert_self _ _⟩
          rw [Finset.card_insert_of_notMem h0not, Finset.card_map, hcard]
        · intro A₁ _ A₂ _ h
          have h01 : (0 : Fin (j + 1)) ∉ A₁.map (Fin.succOrderEmb j).toEmbedding := by simp
          have h02 : (0 : Fin (j + 1)) ∉ A₂.map (Fin.succOrderEmb j).toEmbedding := by simp
          have h' := congrArg (fun s ↦ Finset.erase s 0) h
          rw [Finset.erase_insert h01, Finset.erase_insert h02] at h'
          exact Finset.map_injective (Fin.succOrderEmb j).toEmbedding h'
        · intro B hB
          rcases Finset.mem_filter.mp hB with ⟨hBp, h0B⟩
          rcases Finset.mem_powersetCard.mp hBp with ⟨_, hcard⟩
          let A : Finset (Fin j) := Finset.univ.filter fun x ↦ x.succ ∈ B
          have hAB : insert 0 (A.map (Fin.succOrderEmb j).toEmbedding) = B := by
            ext y; refine Fin.cases (by simp [h0B]) (fun x ↦ by simp [A]) y
          have h0not : (0 : Fin (j + 1)) ∉ A.map (Fin.succOrderEmb j).toEmbedding := by simp
          refine ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hAB⟩
          have hc := congrArg Finset.card hAB
          rw [Finset.card_insert_of_notMem h0not, Finset.card_map, hcard] at hc; omega
        · intro A _
          let B := insert 0 (A.map (Fin.succOrderEmb j).toEmbedding)
          have hcomp : (Finset.univ : Finset (Fin (j + 1))) \ B =
              ((Finset.univ : Finset (Fin j)) \ A).map (Fin.succOrderEmb j).toEmbedding := by
            ext y; refine Fin.cases (by simp [B]) (fun x ↦ by simp [B]) y
          have hwt : invWt B = invWt A := by
            dsimp [invWt]
            rw [hcomp, Finset.sum_map]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            have hfilt : B.filter (fun a ↦ (Fin.succOrderEmb j).toEmbedding c < a) =
                (A.map (Fin.succOrderEmb j).toEmbedding).filter
                  (fun a ↦ (Fin.succOrderEmb j).toEmbedding c < a) := by
              ext y; simp only [Finset.mem_filter, B, Finset.mem_insert, Finset.mem_map,
                RelEmbedding.coe_toEmbedding]
              exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h.resolve_left (fun h0 ↦ absurd (h0 ▸ hlt)
                (Fin.not_lt_zero _)), hlt⟩, fun ⟨h, hlt⟩ ↦ ⟨Or.inr h, hlt⟩⟩
            rw [hfilt]
            exact card_filter_map A (Fin.succOrderEmb j).toEmbedding
              (fun a ↦ (Fin.succOrderEmb j).toEmbedding c < a) (fun a ↦ c < a) fun _ _ ↦ by simp
          rw [hwt]
      rw [hsplit, Finset.sum_union hdisj, hp0, hp1]

private noncomputable def subsetPrefixFun {p j i : ℕ} (A : Finset (Fin j))
    (hA : A.card = i) (x : Fin (2 * p + i)) : Fin (2 * p + j) :=
  if hx : (x : ℕ) < i then
    ⟨(A.orderEmbOfFin hA ⟨x.1, hx⟩ : ℕ), by have := (A.orderEmbOfFin hA ⟨x.1, hx⟩).isLt; omega⟩
  else ⟨x.1 + j - i, by have := x.isLt; omega⟩

@[simp]
private lemma subsetPrefixFun_lt {p j i : ℕ} (A : Finset (Fin j)) (hA : A.card = i)
    (x : Fin (2 * p + i)) (hx : (x : ℕ) < i) :
    (subsetPrefixFun (p := p) A hA x : ℕ) = (A.orderEmbOfFin hA ⟨x.1, hx⟩ : ℕ) := by
  simp [subsetPrefixFun, hx]

@[simp]
private lemma subsetPrefixFun_ge {p j i : ℕ} (A : Finset (Fin j)) (hA : A.card = i)
    (x : Fin (2 * p + i)) (hx : ¬ (x : ℕ) < i) :
    (subsetPrefixFun (p := p) A hA x : ℕ) = x.1 + j - i := by
  simp [subsetPrefixFun, hx]

private noncomputable def subsetPrefixEmb {p j i : ℕ} (A : Finset (Fin j))
    (hA : A.card = i) : Fin (2 * p + i) ↪o Fin (2 * p + j) := by
  have hlt : ∀ u v : Fin (2 * p + i), u < v →
      subsetPrefixFun (p := p) A hA u < subsetPrefixFun (p := p) A hA v := fun u v huv ↦ by
    change (subsetPrefixFun (p := p) A hA u : ℕ) < (subsetPrefixFun (p := p) A hA v : ℕ)
    by_cases hu : (u : ℕ) < i <;> by_cases hv : (v : ℕ) < i
    · rw [subsetPrefixFun_lt A hA u hu, subsetPrefixFun_lt A hA v hv]
      exact (A.orderEmbOfFin hA).lt_iff_lt.mpr (Fin.mk_lt_mk.mpr huv)
    · have := (A.orderEmbOfFin hA ⟨u.1, hu⟩).isLt
      rw [subsetPrefixFun_lt A hA u hu, subsetPrefixFun_ge A hA v hv]; omega
    · exact absurd huv (not_lt.mpr (by omega))
    · rw [subsetPrefixFun_ge A hA u hu, subsetPrefixFun_ge A hA v hv]; omega
  refine ⟨⟨subsetPrefixFun A hA, fun x y hxy ↦ ?_⟩, ?_⟩
  · rcases lt_trichotomy x y with h | rfl | h
    · exact absurd hxy (ne_of_lt (hlt x y h))
    · rfl
    · exact absurd hxy.symm (ne_of_lt (hlt y x h))
  · intro u v
    change subsetPrefixFun A hA u ≤ subsetPrefixFun A hA v ↔ u ≤ v
    refine ⟨fun h ↦ not_lt.mp fun hvu ↦ not_le.mpr (hlt v u hvu) h, fun h ↦ ?_⟩
    rcases eq_or_lt_of_le h with rfl | huv
    · exact le_rfl
    · exact le_of_lt (hlt u v huv)

private lemma subsetPrefixEmb_lt {p j i : ℕ} (A : Finset (Fin j)) (hA : A.card = i)
    (x : Fin (2 * p + i)) (hx : (x : ℕ) < i) :
    (subsetPrefixEmb (p := p) A hA x : ℕ) = (A.orderEmbOfFin hA ⟨x.1, hx⟩ : ℕ) :=
  subsetPrefixFun_lt (p := p) A hA x hx

private lemma subsetPrefixEmb_ge {p j i : ℕ} (A : Finset (Fin j)) (hA : A.card = i)
    (x : Fin (2 * p + i)) (hx : ¬ (x : ℕ) < i) :
    (subsetPrefixEmb (p := p) A hA x : ℕ) = x.1 + j - i :=
  subsetPrefixFun_ge (p := p) A hA x hx

private lemma subsetPrefixEmb_range {p j i : ℕ} (A : Finset (Fin j)) (hA : A.card = i)
    (y : Fin (2 * p + j)) :
    y ∈ Set.range (subsetPrefixEmb (p := p) A hA) ↔
      (∃ hy : (y : ℕ) < j, (⟨y.1, hy⟩ : Fin j) ∈ A) ∨ j ≤ (y : ℕ) := by
  classical
  let e := subsetPrefixEmb (p := p) A hA
  change y ∈ Set.range e ↔ _
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : (x : ℕ) < i
    · have he := subsetPrefixEmb_lt (p := p) A hA x hx
      have hy : (e x : ℕ) < j := by rw [he]; exact (A.orderEmbOfFin hA ⟨x.1, hx⟩).isLt
      refine Or.inl ⟨hy, ?_⟩
      have hmem : (⟨(e x : ℕ), hy⟩ : Fin j) = A.orderEmbOfFin hA ⟨x.1, hx⟩ := Fin.ext he
      rw [hmem]; exact Finset.orderEmbOfFin_mem A hA ⟨x.1, hx⟩
    · refine Or.inr ?_; rw [subsetPrefixEmb_ge (p := p) A hA x hx]; omega
  · rintro (⟨hy, hyA⟩ | hj)
    · have hmem : (⟨y.1, hy⟩ : Fin j) ∈ Set.range (A.orderEmbOfFin hA) := by
        rw [Finset.range_orderEmbOfFin]; exact hyA
      obtain ⟨k, hk⟩ := hmem
      refine ⟨⟨k.1, by omega⟩, Fin.ext ?_⟩
      rw [subsetPrefixEmb_lt (p := p) A hA ⟨k.1, by omega⟩ k.isLt, hk]
    · refine ⟨⟨y.1 - j + i, by omega⟩, Fin.ext ?_⟩
      rw [subsetPrefixEmb_ge (p := p) A hA ⟨y.1 - j + i, by omega⟩ (by simp)]
      simp only; omega

private lemma subsetPrefixEmb_lt_j_iff {p j i : ℕ} (A : Finset (Fin j)) (hA : A.card = i)
    (x : Fin (2 * p + i)) :
    ((subsetPrefixEmb (p := p) A hA x : Fin (2 * p + j)) : ℕ) < j ↔ (x : ℕ) < i := by
  by_cases hx : (x : ℕ) < i
  · rw [subsetPrefixEmb_lt (p := p) A hA x hx]
    exact iff_of_true (A.orderEmbOfFin hA ⟨x.1, hx⟩).isLt hx
  · rw [subsetPrefixEmb_ge (p := p) A hA x hx]; omega

private noncomputable def prefixOpenerSet {p j : ℕ} (M : PrefixFreePartialMatching p j) :
    Finset (Fin j) :=
  Finset.univ.filter fun u : Fin j ↦ ⟨u.1, by omega⟩ ∈ M.1.openers

private lemma card_prefixOpenerSet {p j i : ℕ} (M : RefinedPrefixFreePartialMatching p j i) :
    (prefixOpenerSet M.1).card = i := by
  have hbij : (prefixOpenerSet M.1).card =
      (M.1.1.openers.filter fun x : Fin (2 * p + j) ↦ (x : ℕ) < j).card :=
    Finset.card_bij (fun u _ ↦ ⟨u.1, by omega⟩)
      (fun u hu ↦ by
        simp only [prefixOpenerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_filter.mpr ⟨hu, u.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun x hx ↦ by
        simp only [Finset.mem_filter] at hx
        exact ⟨⟨x.1, hx.2⟩, by simpa [prefixOpenerSet] using hx.1, Fin.ext rfl⟩)
  rw [hbij, M.2]

private lemma prefixFree_fix_outside {p j i : ℕ} (M : RefinedPrefixFreePartialMatching p j i)
    {y : Fin (2 * p + j)}
    (hy : y ∉ Set.range (subsetPrefixEmb (p := p) (prefixOpenerSet M.1) (card_prefixOpenerSet M))) :
    M.1.1.val y = y := by
  rw [subsetPrefixEmb_range] at hy; push Not at hy
  have hyj : (y : ℕ) < j := hy.2
  rcases lt_trichotomy y (M.1.1.val y) with h | h | h
  · exact absurd (by simpa [prefixOpenerSet, Fin.ext_iff] using h) (hy.1 hyj)
  · exact h.symm
  · exact absurd (M.1.2 y h) (not_le.mpr hyj)

private noncomputable def refinedPrefixFreeToFun (p j i : ℕ)
    (M : RefinedPrefixFreePartialMatching p j i) :
    Σ _A : {A : Finset (Fin j) // A.card = i}, AllOpenersPartialMatching (2 * p + i) p i :=
  let e := subsetPrefixEmb (p := p) (prefixOpenerSet M.1) (card_prefixOpenerSet M)
  let M₀ : PartialMatching (2 * p + i) p :=
    M.1.1.restrict e (fun _ hy ↦ prefixFree_fix_outside M hy)
  have hopen : ∀ x : Fin (2 * p + i), (x : ℕ) < i → x < M₀.val x := fun x hx ↦ by
    rw [← e.lt_iff_lt, PartialMatching.restrict_apply]
    have hey : (e x : ℕ) < j :=
      (subsetPrefixEmb_lt_j_iff (prefixOpenerSet M.1) (card_prefixOpenerSet M) x).mpr hx
    have hemem : ⟨(e x : ℕ), hey⟩ ∈ prefixOpenerSet M.1 := by
      rcases (subsetPrefixEmb_range (prefixOpenerSet M.1) (card_prefixOpenerSet M) (e x)).mp
          ⟨x, rfl⟩ with ⟨_, hmem⟩ | hj
      · exact hmem
      · exact absurd hj (not_le.mpr hey)
    simp only [prefixOpenerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hemem
    exact (M.1.1.mem_openers_iff _).mp hemem
  ⟨⟨prefixOpenerSet M.1, card_prefixOpenerSet M⟩, ⟨M₀, hopen⟩⟩

private noncomputable def refinedPrefixFreeInvFun (p j i : ℕ)
    (x : Σ _A : {A : Finset (Fin j) // A.card = i}, AllOpenersPartialMatching (2 * p + i) p i) :
    RefinedPrefixFreePartialMatching p j i :=
  let e := subsetPrefixEmb (p := p) x.1.1 x.1.2
  let M' : PartialMatching (2 * p + j) p := x.2.1.embed e
  have hpf : IsPrefixFreePartialMatching p j M' := fun y hy ↦ by
    by_contra hlt
    have hyj : (y : ℕ) < j := not_le.mp hlt
    by_cases hyr : y ∈ Set.range e
    · obtain ⟨u, rfl⟩ := hyr
      rw [PartialMatching.embed_apply_mem] at hy
      have hu : (u : ℕ) < i := (subsetPrefixEmb_lt_j_iff x.1.1 x.1.2 u).mp hyj
      exact lt_irrefl _ (lt_trans (e.lt_iff_lt.mpr (x.2.2 u hu)) hy)
    · rw [PartialMatching.embed_apply_notMem _ _ hyr] at hy; exact lt_irrefl _ hy
  have hcard : (M'.openers.filter fun y : Fin (2 * p + j) ↦ (y : ℕ) < j).card = i := by
    let f : Fin i ↪ Fin (2 * p + j) :=
      ⟨fun k ↦ e ⟨k.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj (e.injective h))⟩
    have heq : (M'.openers.filter fun y : Fin (2 * p + j) ↦ (y : ℕ) < j) =
        (Finset.univ : Finset (Fin i)).map f := by
      ext y
      simp only [Finset.mem_filter, PartialMatching.mem_openers_iff, Finset.mem_map,
        Finset.mem_univ, true_and, f]
      refine ⟨?_, ?_⟩
      · rintro ⟨hy, hyj⟩
        by_cases hyr : y ∈ Set.range e
        · obtain ⟨u, rfl⟩ := hyr
          exact ⟨⟨u.1, (subsetPrefixEmb_lt_j_iff x.1.1 x.1.2 u).mp hyj⟩, rfl⟩
        · rw [PartialMatching.embed_apply_notMem _ _ hyr] at hy; exact absurd hy (lt_irrefl y)
      · rintro ⟨k, rfl⟩
        refine ⟨?_, (subsetPrefixEmb_lt_j_iff x.1.1 x.1.2 ⟨k.1, by omega⟩).mpr k.isLt⟩
        change e ⟨k.1, by omega⟩ < M'.val (e ⟨k.1, by omega⟩)
        rw [PartialMatching.embed_apply_mem, e.lt_iff_lt]
        exact x.2.2 ⟨k.1, by omega⟩ k.isLt
    rw [heq, Finset.card_map, Finset.card_fin]
  ⟨⟨M', hpf⟩, hcard⟩

private lemma refinedPrefixFree_left_inv (p j i : ℕ)
    (M : RefinedPrefixFreePartialMatching p j i) :
    refinedPrefixFreeInvFun p j i (refinedPrefixFreeToFun p j i M) = M := by
  ext y
  dsimp only [refinedPrefixFreeInvFun, refinedPrefixFreeToFun]
  let e := subsetPrefixEmb (p := p) (prefixOpenerSet M.1) (card_prefixOpenerSet M)
  by_cases hyr : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hyr
    rw [PartialMatching.embed_apply_mem, PartialMatching.restrict_apply]
  · rw [PartialMatching.embed_apply_notMem _ _ hyr, prefixFree_fix_outside M hyr]

private lemma refinedPrefixFree_right_inv (p j i : ℕ)
    (x : Σ _A : {A : Finset (Fin j) // A.card = i}, AllOpenersPartialMatching (2 * p + i) p i) :
    refinedPrefixFreeToFun p j i (refinedPrefixFreeInvFun p j i x) = x := by
  rcases x with ⟨⟨A, hA⟩, ⟨M₀, hM₀⟩⟩
  let M' := refinedPrefixFreeInvFun p j i ⟨⟨A, hA⟩, ⟨M₀, hM₀⟩⟩
  let e := subsetPrefixEmb (p := p) A hA
  have hA_eq : prefixOpenerSet M'.1 = A := by
    ext u
    simp only [prefixOpenerSet, Finset.mem_filter, Finset.mem_univ, true_and,
      PartialMatching.mem_openers_iff]
    by_cases huA : u ∈ A
    · obtain ⟨k, hk⟩ := (subsetPrefixEmb_range A hA ⟨u.1, by omega⟩).mpr (Or.inl ⟨u.isLt, huA⟩)
      have hklt : (e k : ℕ) < j := by rw [hk]; exact u.isLt
      have hki : (k : ℕ) < i := (subsetPrefixEmb_lt_j_iff A hA k).mp hklt
      change (⟨u.1, by omega⟩ : Fin (2 * p + j)) < (M₀.embed e).val ⟨u.1, by omega⟩ ↔ u ∈ A
      rw [← hk, PartialMatching.embed_apply_mem, e.lt_iff_lt]
      exact iff_of_true (hM₀ k hki) huA
    · have hnotr : (⟨u.1, by omega⟩ : Fin (2 * p + j)) ∉ Set.range e := by
        rw [subsetPrefixEmb_range]; push Not
        exact ⟨fun _ ↦ huA, u.isLt⟩
      change (⟨u.1, by omega⟩ : Fin (2 * p + j)) < (M₀.embed e).val ⟨u.1, by omega⟩ ↔ u ∈ A
      rw [PartialMatching.embed_apply_notMem _ _ hnotr]
      exact iff_of_false (lt_irrefl _) huA
  refine Sigma.ext (Subtype.ext hA_eq)
    (heq_of_eq (Subtype.ext (PartialMatching.ext (Equiv.ext ?_))))
  intro t
  have hE : ∀ (B₁ B₂ : Finset (Fin j)) (hB : B₁ = B₂) (h₁ : B₁.card = i) (h₂ : B₂.card = i),
      subsetPrefixEmb (p := p) B₁ h₁ = subsetPrefixEmb (p := p) B₂ h₂ := by
    rintro B _ rfl _ _; rfl
  let e' := subsetPrefixEmb (p := p) (prefixOpenerSet M'.1) (card_prefixOpenerSet M')
  have hee' : e' = e := hE _ A hA_eq (card_prefixOpenerSet M') hA
  apply e.injective
  have h1 : e ((refinedPrefixFreeToFun p j i M').2.1.val t) =
      e' ((M'.1.1.restrict e' (fun _ hy ↦ prefixFree_fix_outside M' hy)).val t) :=
    congrArg (fun emb ↦ emb ((refinedPrefixFreeToFun p j i M').2.1.val t)) hee'.symm
  have h2 : e' ((M'.1.1.restrict e' (fun _ hy ↦ prefixFree_fix_outside M' hy)).val t) =
      M'.1.1.val (e' t) :=
    PartialMatching.restrict_apply M'.1.1 e' _ t
  have h3 : M'.1.1.val (e' t) = (M₀.embed e).val (e t) :=
    congrArg (fun emb ↦ M'.1.1.val (emb t)) hee'
  have h4 : (M₀.embed e).val (e t) = e (M₀.val t) :=
    PartialMatching.embed_apply_mem M₀ e t
  exact h1.trans (h2.trans (h3.trans h4))

private noncomputable def refinedPrefixFreeEquiv (p j i : ℕ) :
    RefinedPrefixFreePartialMatching p j i ≃
      Σ _A : {A : Finset (Fin j) // A.card = i},
        AllOpenersPartialMatching (2 * p + i) p i where
  toFun := refinedPrefixFreeToFun p j i
  invFun := refinedPrefixFreeInvFun p j i
  left_inv := refinedPrefixFree_left_inv p j i
  right_inv := refinedPrefixFree_right_inv p j i

private lemma stat_refinedPrefixFreeEquiv_symm {p j i : ℕ}
    (A : {A : Finset (Fin j) // A.card = i}) (M₀ : AllOpenersPartialMatching (2 * p + i) p i) :
    ((refinedPrefixFreeEquiv p j i).symm ⟨A, M₀⟩).1.1.stat =
      M₀.1.stat + (j - i) * (2 * p - i) +
        ∑ c ∈ (Finset.univ : Finset (Fin j)) \ A.1, (A.1.filter fun a ↦ c < a).card := by
  classical
  let e := subsetPrefixEmb (p := p) A.1 A.2
  change (M₀.1.embed e).stat = _
  rw [PartialMatching.stat_embed]
  have hout : (Finset.univ.filter fun y : Fin (2 * p + j) ↦ y ∉ Set.range e) =
      ((Finset.univ : Finset (Fin j)) \ A.1).map ⟨fun c ↦ ⟨c.1, by omega⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sdiff]
    rw [subsetPrefixEmb_range]; push Not
    exact ⟨fun ⟨hy1, hy2⟩ ↦ ⟨⟨y.1, hy2⟩, hy1 hy2, Fin.ext rfl⟩,
      fun ⟨c, hc, hcy⟩ ↦ by subst hcy; exact ⟨fun _ ↦ hc, c.isLt⟩⟩
  have hip : i ≤ p := by
    have hcard : (M₀.1.openers.filter fun x : Fin (2 * p + i) ↦ (x : ℕ) < i).card = i := by
      have hcard' : (M₀.1.openers.filter fun x : Fin (2 * p + i) ↦ (x : ℕ) < i).card =
          (Finset.univ : Finset (Fin i)).card := by
        refine Finset.card_bij
          (fun x hx ↦ (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin i))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun k _ ↦ ?_)
        have hklt : k.1 < 2 * p + i := by omega
        exact ⟨⟨k.1, hklt⟩, Finset.mem_filter.mpr
          ⟨(M₀.1.mem_openers_iff _).mpr (M₀.2 ⟨k.1, hklt⟩ k.isLt), k.isLt⟩, Fin.ext rfl⟩
      exact hcard'.trans (Finset.card_fin i)
    have hle := Finset.card_filter_le M₀.1.openers (fun x : Fin (2 * p + i) ↦ (x : ℕ) < i)
    rw [hcard, M₀.1.card_openers_eq] at hle
    exact hle
  have hterm : ∀ c ∈ (Finset.univ : Finset (Fin j)) \ A.1,
      (M₀.1.arcs.filter fun q ↦ e q.1 < ⟨c.1, by omega⟩ ∧ ⟨c.1, by omega⟩ < e q.2).card +
        2 * (M₀.1.arcs.filter fun q ↦ ⟨c.1, by omega⟩ < e q.1).card =
      (2 * p - i) + (A.1.filter fun a ↦ c < a).card := by
    intro c hc
    have hc_not : c ∉ A.1 := (Finset.mem_sdiff.mp hc).2
    have harcs_card : M₀.1.arcs.card = p := M₀.1.card_arcs_eq
    have hno_closer_lt_i : ∀ q ∈ M₀.1.arcs, ¬ ((q.2 : ℕ) < i) := fun q hq hq2 ↦ by
      have hval := (M₀.1.mem_arcs_iff q).mp hq
      have h1 := M₀.2 q.2 hq2
      rw [M₀.1.apply_eq_of_apply_eq hval.2] at h1
      exact lt_irrefl _ (lt_trans hval.1 h1)
    have hsplit1 : (M₀.1.arcs.filter fun q ↦ e q.1 < ⟨c.1, by omega⟩ ∧
          ⟨c.1, by omega⟩ < e q.2).card +
        (M₀.1.arcs.filter fun q ↦ ⟨c.1, by omega⟩ < e q.1).card = p := by
      refine Eq.trans ?_ harcs_card
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext q
        simp only [Finset.mem_union, Finset.mem_filter]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hq ↦ ?_⟩
        have hq2 : j ≤ (e q.2 : ℕ) := by
          have hnot := hno_closer_lt_i q hq
          have : ¬ ((e q.2 : ℕ) < j) := fun h ↦ hnot ((subsetPrefixEmb_lt_j_iff A.1 A.2 q.2).mp h)
          omega
        have hne : e q.1 ≠ ⟨c.1, by omega⟩ := fun h ↦ by
          have hmem : ⟨c.1, by omega⟩ ∈ Set.range e := ⟨q.1, h⟩
          rw [subsetPrefixEmb_range] at hmem
          rcases hmem with ⟨_, hcA⟩ | hj
          · exact hc_not (by convert hcA)
          · exact absurd hj (not_le.mpr c.isLt)
        rcases lt_trichotomy (e q.1) ⟨c.1, by omega⟩ with hlt | heq | hgt
        · refine Or.inl ⟨hq, hlt, Fin.lt_def.mpr ?_⟩
          change c.1 < (e q.2 : ℕ); exact lt_of_lt_of_le c.isLt hq2
        · exact absurd heq hne
        · exact Or.inr ⟨hq, hgt⟩
      · exact Finset.disjoint_left.mpr fun q h1 h2 ↦
          lt_irrefl _ (lt_trans (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2)
    have hgt_eq : (M₀.1.arcs.filter fun q ↦ ⟨c.1, by omega⟩ < e q.1).card =
        (p - i) + (A.1.filter fun a ↦ c < a).card := by
      have hdisj : Disjoint
          (M₀.1.arcs.filter fun q ↦ (q.1 : ℕ) < i ∧ ⟨c.1, by omega⟩ < e q.1)
          (M₀.1.arcs.filter fun q ↦ i ≤ (q.1 : ℕ)) :=
        Finset.disjoint_left.mpr fun q h1 h2 ↦
          not_le.mpr (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2
      have hunion : (M₀.1.arcs.filter fun q ↦ ⟨c.1, by omega⟩ < e q.1) =
          (M₀.1.arcs.filter fun q ↦ (q.1 : ℕ) < i ∧ ⟨c.1, by omega⟩ < e q.1) ∪
            (M₀.1.arcs.filter fun q ↦ i ≤ (q.1 : ℕ)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_union]
        refine ⟨fun ⟨hq, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
        · by_cases hqi : (q.1 : ℕ) < i
          · exact Or.inl ⟨hq, hqi, hlt⟩
          · exact Or.inr ⟨hq, not_lt.mp hqi⟩
        · rcases h with ⟨hq, _, hlt⟩ | ⟨hq, hge⟩
          · exact ⟨hq, hlt⟩
          · refine ⟨hq, ?_⟩
            have hgej : j ≤ (e q.1 : ℕ) := by
              by_contra hltj
              exact absurd ((subsetPrefixEmb_lt_j_iff A.1 A.2 q.1).mp (not_le.mp hltj))
                (not_lt.mpr hge)
            change c.1 < (e q.1 : ℕ); omega
      have hcard_lt : (M₀.1.arcs.filter fun q ↦ (q.1 : ℕ) < i ∧ ⟨c.1, by omega⟩ < e q.1).card =
          (A.1.filter fun a ↦ c < a).card := by
        refine Finset.card_bij
          (fun q hq ↦ A.1.orderEmbOfFin A.2 ⟨q.1.1, (Finset.mem_filter.mp hq).2.1⟩) ?_ ?_ ?_
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨_, hqi, hlt⟩
          refine Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem A.1 A.2 _, ?_⟩
          change c.1 < (A.1.orderEmbOfFin A.2 ⟨q.1.1, hqi⟩ : ℕ)
          rw [← subsetPrefixEmb_lt (p := p) A.1 A.2 q.1 hqi]
          exact hlt
        · intro q₁ h₁ q₂ h₂ h
          have h1 := (Finset.mem_filter.mp h₁).1
          have h2 := (Finset.mem_filter.mp h₂).1
          have hinj := congrArg Fin.val ((A.1.orderEmbOfFin A.2).injective h)
          have hq1 : q₁.1 = q₂.1 := Fin.ext (by simpa using hinj)
          exact Prod.ext hq1 (by rw [← ((M₀.1.mem_arcs_iff q₁).mp h1).2,
            ← ((M₀.1.mem_arcs_iff q₂).mp h2).2, hq1])
        · intro a ha
          rcases Finset.mem_filter.mp ha with ⟨haA, hca⟩
          have hmem : a ∈ Set.range (A.1.orderEmbOfFin A.2) := by
            rw [Finset.range_orderEmbOfFin]; exact haA
          obtain ⟨k, rfl⟩ := hmem
          let x : Fin (2 * p + i) := ⟨k.1, by omega⟩
          refine ⟨(x, M₀.1.val x), Finset.mem_filter.mpr ⟨(M₀.1.mem_arcs_iff _).mpr
            ⟨M₀.2 x k.isLt, rfl⟩, k.isLt, ?_⟩, rfl⟩
          change c.1 < (e x : ℕ)
          rw [show (e x : ℕ) = (A.1.orderEmbOfFin A.2 k : ℕ) from
            subsetPrefixEmb_lt (p := p) A.1 A.2 x k.isLt]
          exact hca
      have hcard_ge : (M₀.1.arcs.filter fun q ↦ i ≤ (q.1 : ℕ)).card = p - i := by
        have hlt_card : (M₀.1.arcs.filter fun q ↦ (q.1 : ℕ) < i).card = i := by
          have hlt_card' : (M₀.1.arcs.filter fun q ↦ (q.1 : ℕ) < i).card =
              (Finset.univ : Finset (Fin i)).card := by
            refine Finset.card_bij
              (fun (q : Fin (2 * p + i) × Fin (2 * p + i)) hq ↦
                (⟨q.1.1, (Finset.mem_filter.mp hq).2⟩ : Fin i))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun q₁ h₁ q₂ h₂ h ↦ by
                have h1 := (Finset.mem_filter.mp h₁).1
                have h2 := (Finset.mem_filter.mp h₂).1
                have hq1 : q₁.1 = q₂.1 := Fin.ext (Fin.mk.inj h)
                exact Prod.ext hq1 (by rw [← ((M₀.1.mem_arcs_iff q₁).mp h1).2,
                  ← ((M₀.1.mem_arcs_iff q₂).mp h2).2, hq1]))
              (fun k _ ↦ by
                let x : Fin (2 * p + i) := ⟨k.1, by omega⟩
                exact ⟨(x, M₀.1.val x), Finset.mem_filter.mpr ⟨(M₀.1.mem_arcs_iff _).mpr
                  ⟨M₀.2 x k.isLt, rfl⟩, k.isLt⟩, Fin.ext rfl⟩)
          exact hlt_card'.trans (Finset.card_fin i)
        have hpart : M₀.1.arcs.card = (M₀.1.arcs.filter fun q ↦ (q.1 : ℕ) < i).card +
            (M₀.1.arcs.filter fun q ↦ i ≤ (q.1 : ℕ)).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun q h1 h2 ↦
            not_le.mpr (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]
          congr 1; ext q
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hq
            by_cases hqi : (q.1 : ℕ) < i
            · exact Or.inl ⟨hq, hqi⟩
            · exact Or.inr ⟨hq, not_lt.mp hqi⟩
          · exact fun h ↦ h.elim And.left And.left
        omega
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_lt, hcard_ge]
      omega
    omega
  rw [hout, Finset.sum_map]
  have hsum_eq :
      ∑ x ∈ (Finset.univ : Finset (Fin j)) \ A.1,
        ((M₀.1.arcs.filter fun p_1 ↦ e p_1.1 < ⟨x.1, by omega⟩ ∧ ⟨x.1, by omega⟩ < e p_1.2).card +
          2 * (M₀.1.arcs.filter fun p_1 ↦ ⟨x.1, by omega⟩ < e p_1.1).card) =
        ∑ x ∈ (Finset.univ : Finset (Fin j)) \ A.1,
          ((2 * p - i) + (A.1.filter fun a ↦ x < a).card) :=
    Finset.sum_congr rfl fun c hc ↦ hterm c hc
  calc
    M₀.1.stat +
        ∑ x ∈ (Finset.univ : Finset (Fin j)) \ A.1,
          ((M₀.1.arcs.filter fun p_1 ↦
              e p_1.1 < (⟨x.1, by omega⟩ : Fin (2 * p + j)) ∧
                (⟨x.1, by omega⟩ : Fin (2 * p + j)) < e p_1.2).card +
            2 * (M₀.1.arcs.filter fun p_1 ↦
              (⟨x.1, by omega⟩ : Fin (2 * p + j)) < e p_1.1).card)
      = M₀.1.stat + ∑ x ∈ (Finset.univ : Finset (Fin j)) \ A.1,
          ((2 * p - i) + (A.1.filter fun a ↦ x < a).card) := by
          rw [hsum_eq]
    _ = M₀.1.stat + (j - i) * (2 * p - i) +
          ∑ c ∈ (Finset.univ : Finset (Fin j)) \ A.1, (A.1.filter fun a ↦ c < a).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
            Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, A.2,
            ← add_assoc]

private lemma qFactorial_two_mul {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    QAnalogue.qFactorial q (2 * n) =
      QCalculus.qDoubleFactorialOdd q n * QAnalogue.qFactorial q n *
        ∏ m ∈ Finset.range n, (1 + q ^ (m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    have h2n2 : QAnalogue.qInt q (2 * (n + 1)) = QAnalogue.qInt q (n + 1) * (1 + q ^ (n + 1)) := by
      have hm : 2 * (n + 1) = (n + 1) * 2 := by ring
      rw [hm, QAnalogue.qInt_mul]
      simp [QAnalogue.qInt_def, Finset.sum_range_succ]
    rw [h2, QAnalogue.qFactorial_succ, QAnalogue.qFactorial_succ, ih,
      QCalculus.qDoubleFactorialOdd_succ, QAnalogue.qFactorial_succ, Finset.prod_range_succ,
      ← h2, h2n2]
    ring

private lemma prod_one_add_split {R : Type*} [CommSemiring R] (q : R) (p i : ℕ) (hip : i ≤ p) :
    (∏ m ∈ Finset.range (p - i), (1 + q ^ (m + 1))) * (∏ m ∈ Finset.range i, (1 + q ^ (p - m))) =
      ∏ m ∈ Finset.range p, (1 + q ^ (m + 1)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hsub : p - i = p - (i + 1) + 1 := by omega
    rw [Finset.prod_range_succ, mul_comm (∏ _ ∈ Finset.range i, _), ← mul_assoc]
    rw [show p - i = p - (i + 1) + 1 from hsub]
    rw [← Finset.prod_range_succ (fun m ↦ 1 + q ^ (m + 1)) (p - (i + 1))]
    rw [← hsub]
    exact ih (Nat.le_of_succ_le hip)

private lemma poly_refinedPrefixFree_identity (p i : ℕ) (hip : i ≤ p) :
    let X : Polynomial ℤ := Polynomial.X
    QCalculus.qDoubleFactorialOdd X (p - i) *
        (∏ t ∈ Finset.range i, QAnalogue.polyQInt ℤ (2 * p - t)) *
        QAnalogue.polyQBinom ℤ (2 * p - i) (2 * (p - i)) =
      QCalculus.qDoubleFactorialOdd X p * QAnalogue.polyQBinom ℤ p i *
        ∏ m ∈ Finset.range i, (1 + X ^ (p - m)) := by
  let X : Polynomial ℤ := Polynomial.X
  apply (QAnalogue.isRegular_polyQFactorial ℤ i).right
  apply (QAnalogue.isRegular_polyQFactorial ℤ (2 * (p - i))).right
  apply (QAnalogue.isRegular_polyQFactorial ℤ (p - i)).right
  dsimp only
  have h2pi : 2 * p - i - 2 * (p - i) = i := by omega
  have hfac_prod : (∏ t ∈ Finset.range i, QAnalogue.polyQInt ℤ (2 * p - t)) *
      QAnalogue.polyQFactorial ℤ (2 * p - i) = QAnalogue.polyQFactorial ℤ (2 * p) := by
    have hsplit : ∀ k ≤ 2 * p,
        (∏ t ∈ Finset.range k, QAnalogue.polyQInt ℤ (2 * p - t)) *
          QAnalogue.polyQFactorial ℤ (2 * p - k) = QAnalogue.polyQFactorial ℤ (2 * p) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        have hsub : 2 * p - k = (2 * p - (k + 1)) + 1 := by omega
        have hstep :
            QAnalogue.polyQInt ℤ (2 * p - k) * QAnalogue.polyQFactorial ℤ (2 * p - (k + 1)) =
              QAnalogue.polyQFactorial ℤ (2 * p - k) := by
          rw [mul_comm, hsub, QAnalogue.polyQFactorial_succ]
        rw [Finset.prod_range_succ, mul_assoc, hstep]
        exact ihk (by omega)
    exact hsplit i (by omega)
  have hbin_2p : QAnalogue.polyQBinom ℤ (2 * p - i) (2 * (p - i)) *
      (QAnalogue.polyQFactorial ℤ (2 * (p - i)) * QAnalogue.polyQFactorial ℤ i) =
      QAnalogue.polyQFactorial ℤ (2 * p - i) := by
    simpa [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def, h2pi] using
      QAnalogue.qBinom_mul_qFactorial X (n := 2 * p - i) (k := 2 * (p - i)) (by omega)
  have hbin_p : QAnalogue.polyQBinom ℤ p i *
      (QAnalogue.polyQFactorial ℤ i * QAnalogue.polyQFactorial ℤ (p - i)) =
      QAnalogue.polyQFactorial ℤ p := by
    simpa [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def] using
      QAnalogue.qBinom_mul_qFactorial X (n := p) (k := i) hip
  have hL :
      QCalculus.qDoubleFactorialOdd X (p - i) *
          (∏ t ∈ Finset.range i, QAnalogue.polyQInt ℤ (2 * p - t)) *
          QAnalogue.polyQBinom ℤ (2 * p - i) (2 * (p - i)) *
          QAnalogue.polyQFactorial ℤ i *
          QAnalogue.polyQFactorial ℤ (2 * (p - i)) *
          QAnalogue.polyQFactorial ℤ (p - i) =
      QCalculus.qDoubleFactorialOdd X (p - i) * QAnalogue.polyQFactorial ℤ (2 * p) *
        QAnalogue.polyQFactorial ℤ (p - i) := by
    calc
      _ = QCalculus.qDoubleFactorialOdd X (p - i) * QAnalogue.polyQFactorial ℤ (p - i) *
            ((∏ t ∈ Finset.range i, QAnalogue.polyQInt ℤ (2 * p - t)) *
              (QAnalogue.polyQBinom ℤ (2 * p - i) (2 * (p - i)) *
                (QAnalogue.polyQFactorial ℤ (2 * (p - i)) * QAnalogue.polyQFactorial ℤ i))) := by
            ring
      _ = QCalculus.qDoubleFactorialOdd X (p - i) * QAnalogue.polyQFactorial ℤ (p - i) *
            QAnalogue.polyQFactorial ℤ (2 * p) := by rw [hbin_2p, hfac_prod]
      _ = _ := by ring
  have hR :
      QCalculus.qDoubleFactorialOdd X p * QAnalogue.polyQBinom ℤ p i *
          (∏ m ∈ Finset.range i, (1 + X ^ (p - m))) *
          QAnalogue.polyQFactorial ℤ i *
          QAnalogue.polyQFactorial ℤ (2 * (p - i)) *
          QAnalogue.polyQFactorial ℤ (p - i) =
      QCalculus.qDoubleFactorialOdd X p * QAnalogue.polyQFactorial ℤ p *
        QAnalogue.polyQFactorial ℤ (2 * (p - i)) * ∏ m ∈ Finset.range i, (1 + X ^ (p - m)) := by
    calc
      _ = QCalculus.qDoubleFactorialOdd X p *
            (QAnalogue.polyQBinom ℤ p i *
              (QAnalogue.polyQFactorial ℤ i * QAnalogue.polyQFactorial ℤ (p - i))) *
            QAnalogue.polyQFactorial ℤ (2 * (p - i)) *
            ∏ m ∈ Finset.range i, (1 + X ^ (p - m)) := by ring
      _ = _ := by rw [hbin_p]
  change _ = _ at hL hR
  rw [hL, hR]
  simp only [QAnalogue.polyQFactorial_def]
  rw [qFactorial_two_mul X p, qFactorial_two_mul X (p - i)]
  have hprod := prod_one_add_split X p i hip
  calc
    QCalculus.qDoubleFactorialOdd X (p - i) *
        (QCalculus.qDoubleFactorialOdd X p * QAnalogue.qFactorial X p *
          ∏ m ∈ Finset.range p, (1 + X ^ (m + 1))) *
        QAnalogue.qFactorial X (p - i)
      = QCalculus.qDoubleFactorialOdd X p * QAnalogue.qFactorial X p *
          QCalculus.qDoubleFactorialOdd X (p - i) * QAnalogue.qFactorial X (p - i) *
          ((∏ m ∈ Finset.range (p - i), (1 + X ^ (m + 1))) *
            ∏ m ∈ Finset.range i, (1 + X ^ (p - m))) := by rw [hprod]; ring
    _ = _ := by ring

private lemma refinedPrefixFree_bounds {p j i : ℕ} (M : RefinedPrefixFreePartialMatching p j i) :
    i ≤ p ∧ i ≤ j := by
  have hip : i ≤ p := by
    have hle := Finset.card_filter_le M.1.1.openers (fun x : Fin (2 * p + j) ↦ (x : ℕ) < j)
    rw [M.2, M.1.1.card_openers_eq] at hle
    exact hle
  have hij : i ≤ j := by
    let A : Finset (Fin j) := Finset.univ.filter fun u : Fin j ↦ ⟨u.1, by omega⟩ ∈ M.1.1.openers
    have hbij : (M.1.1.openers.filter fun x : Fin (2 * p + j) ↦ (x : ℕ) < j).card = A.card :=
      Finset.card_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
        (fun x hx ↦ by simpa [A] using (Finset.mem_filter.mp hx).1)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun u hu ↦ by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact ⟨⟨u.1, by omega⟩, Finset.mem_filter.mpr ⟨hu, u.isLt⟩, Fin.ext rfl⟩)
    rw [← M.2, hbij]
    exact (Finset.card_le_univ A).trans_eq (Fintype.card_fin j)
  exact ⟨hip, hij⟩

/-- Exact polynomial $q$-enumeration of refined prefix-free partial matchings
$\mathrm{Mat}_{2p+j,p}^{>j}(i)$ over any commutative ring `R`:
$$\sum_{M \in \mathrm{Mat}_{2p+j,p}^{>j}(i)} q^{\mathrm{stat}(M)} =
q^{(j-i)(2p-i) + i(i-1)/2} [2p-1]_q!! \begin{bmatrix} j \\ i \end{bmatrix}_q
\begin{bmatrix} p \\ i \end{bmatrix}_q \prod_{m=0}^{i-1} (1 + q^{p-m}).$$ -/
theorem sum_q_pow_stat_refinedPrefixFreePartialMatching {R : Type*} [CommRing R] (q : R)
    (p j i : ℕ) :
    ∑ M : RefinedPrefixFreePartialMatching p j i, q ^ M.1.1.stat =
      q ^ ((j - i) * (2 * p - i) + i * (i - 1) / 2) *
        QCalculus.qDoubleFactorialOdd q p * QAnalogue.qBinom q j i * QAnalogue.qBinom q p i *
        ∏ m ∈ Finset.range i, (1 + q ^ (p - m)) := by
  by_cases hb : i ≤ p ∧ i ≤ j
  · rcases hb with ⟨hip, _hij⟩
    rw [Fintype.sum_equiv (refinedPrefixFreeEquiv p j i) (fun M ↦ q ^ M.1.1.stat)
      (fun x ↦ q ^ (((refinedPrefixFreeEquiv p j i).symm x).1.1.stat))
      fun M ↦ by simp]
    rw [Fintype.sum_sigma]
    have hinner : ∀ A : {A : Finset (Fin j) // A.card = i},
        ∑ M₀ : AllOpenersPartialMatching (2 * p + i) p i,
          q ^ ((refinedPrefixFreeEquiv p j i).symm ⟨A, M₀⟩).1.1.stat =
        q ^ ((j - i) * (2 * p - i)) *
          q ^ (∑ c ∈ (Finset.univ : Finset (Fin j)) \ A.1, (A.1.filter fun a ↦ c < a).card) *
          (q ^ (i * (i - 1) / 2) * (∏ t ∈ Finset.range i, QAnalogue.qInt q (2 * p - t)) *
            QAnalogue.qBinom q (2 * p - i) (2 * (p - i)) *
            QCalculus.qDoubleFactorialOdd q (p - i)) := by
      intro A
      have hst : ∀ M₀ : AllOpenersPartialMatching (2 * p + i) p i,
          q ^ ((refinedPrefixFreeEquiv p j i).symm ⟨A, M₀⟩).1.1.stat =
            q ^ ((j - i) * (2 * p - i) +
              ∑ c ∈ (Finset.univ : Finset (Fin j)) \ A.1, (A.1.filter fun a ↦ c < a).card) *
              q ^ M₀.1.stat := fun M₀ ↦ by
        rw [stat_refinedPrefixFreeEquiv_symm, ← pow_add]; congr 1; omega
      simp_rw [hst, ← Finset.mul_sum]
      have hs := sum_q_pow_stat_allOpeners q (2 * p + i) p i hip (by omega)
      simp only [Nat.add_sub_cancel] at hs
      have h2pi : 2 * p + i - 2 * i = 2 * p - i := by omega
      rw [h2pi] at hs
      rw [hs, pow_add]
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
    have hA_sum :
        (∑ A : {A : Finset (Fin j) // A.card = i},
          q ^ (∑ c ∈ (Finset.univ : Finset (Fin j)) \ A.1, (A.1.filter fun a ↦ c < a).card)) =
          QAnalogue.qBinom q j i := by
      rw [← qBinom_eq_sum_powersetCard q j i]
      refine Finset.sum_bij (fun (A : {A : Finset (Fin j) // A.card = i}) _ ↦ A.1)
        (fun A _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun A hA ↦ ⟨⟨A, (Finset.mem_powersetCard.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hA_sum]
    have hid := congrArg (Polynomial.aeval q) (poly_refinedPrefixFree_identity p i hip)
    have hae_qdf : ∀ n,
        Polynomial.aeval q (QCalculus.qDoubleFactorialOdd (Polynomial.X : Polynomial ℤ) n) =
          QCalculus.qDoubleFactorialOdd q n := fun n ↦ by
      simp only [QCalculus.qDoubleFactorialOdd_def, map_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simpa using QAnalogue.map_qInt (Polynomial.aeval q).toRingHom
        (Polynomial.X : Polynomial ℤ) (2 * k + 1)
    simp only [map_mul, map_prod, map_add, map_one, map_pow, Polynomial.aeval_X,
      QAnalogue.aeval_polyQInt, QAnalogue.aeval_polyQBinom, hae_qdf] at hid
    calc
      q ^ ((j - i) * (2 * p - i)) * QAnalogue.qBinom q j i *
          (q ^ (i * (i - 1) / 2) * (∏ t ∈ Finset.range i, QAnalogue.qInt q (2 * p - t)) *
            QAnalogue.qBinom q (2 * p - i) (2 * (p - i)) *
            QCalculus.qDoubleFactorialOdd q (p - i))
        = q ^ ((j - i) * (2 * p - i) + i * (i - 1) / 2) * QAnalogue.qBinom q j i *
            (QCalculus.qDoubleFactorialOdd q (p - i) *
              (∏ t ∈ Finset.range i, QAnalogue.qInt q (2 * p - t)) *
              QAnalogue.qBinom q (2 * p - i) (2 * (p - i))) := by rw [pow_add]; ring
      _ = q ^ ((j - i) * (2 * p - i) + i * (i - 1) / 2) * QAnalogue.qBinom q j i *
            (QCalculus.qDoubleFactorialOdd q p * QAnalogue.qBinom q p i *
              ∏ m ∈ Finset.range i, (1 + q ^ (p - m))) := by rw [hid]
      _ = _ := by ring
  · have hempty : IsEmpty (RefinedPrefixFreePartialMatching p j i) :=
      ⟨fun M ↦ hb (refinedPrefixFree_bounds M)⟩
    rcases not_and_or.mp hb with hpi | hji
    · have hlt : p < i := Nat.lt_of_not_le hpi
      simp [QAnalogue.qBinom_eq_zero_of_lt q hlt]
    · have hlt : j < i := Nat.lt_of_not_le hji
      simp [QAnalogue.qBinom_eq_zero_of_lt q hlt]

/-- Exact $q$-enumeration of prefix-free partial matchings $\mathrm{Mat}_{2p+j,p}^{>j}$ over any
commutative ring `R`, summed over the number `i` of arcs starting in `{0, ..., j - 1}`:
$$\sum_{M \in \mathrm{Mat}_{2p+j,p}^{>j}} q^{\mathrm{stat}(M)} =
\sum_{i = 0}^{p} q^{(j-i)(2p-i) + i(i-1)/2} [2p-1]_q!! \begin{bmatrix} j \\ i \end{bmatrix}_q
\begin{bmatrix} p \\ i \end{bmatrix}_q \prod_{m=0}^{i-1} (1 + q^{p-m}).$$ -/
theorem sum_q_pow_stat_prefixFreePartialMatching {R : Type*} [CommRing R] (q : R) (p j : ℕ) :
    ∑ M : PrefixFreePartialMatching p j, q ^ M.1.stat =
      ∑ i ∈ Finset.range (p + 1),
        q ^ ((j - i) * (2 * p - i) + i * (i - 1) / 2) *
          QCalculus.qDoubleFactorialOdd q p * QAnalogue.qBinom q j i * QAnalogue.qBinom q p i *
          ∏ m ∈ Finset.range i, (1 + q ^ (p - m)) := by
  classical
  let f : PrefixFreePartialMatching p j → ℕ :=
    fun M ↦ (M.1.openers.filter fun x : Fin (2 * p + j) ↦ (x : ℕ) < j).card
  have hmaps : ∀ M ∈ (Finset.univ : Finset (PrefixFreePartialMatching p j)),
      f M ∈ Finset.range (p + 1) := fun M _ ↦ by
    have hle := Finset.card_filter_le M.1.openers (fun x : Fin (2 * p + j) ↦ (x : ℕ) < j)
    rw [M.1.card_openers_eq] at hle
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun M ↦ q ^ M.1.stat)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_coe_sort, ← sum_q_pow_stat_refinedPrefixFreePartialMatching q p j i]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp [f]) _ _ fun _ ↦ rfl

/-- Unweighted cardinality of $\mathrm{Mat}_{2p+j,p}^{>j}(i)$ (at $q = 1$). -/
theorem card_refinedPrefixFreePartialMatching (p j i : ℕ) :
    Fintype.card (RefinedPrefixFreePartialMatching p j i) =
      (2 * p - 1)‼ * Nat.choose j i * Nat.choose p i * 2 ^ i := by
  have h := sum_q_pow_stat_refinedPrefixFreePartialMatching (1 : ℤ) p j i
  cases p with
  | zero =>
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul,
      QCalculus.qDoubleFactorialOdd_one_left, ↓reduceIte, QAnalogue.qBinom_one_left,
      one_add_one_eq_two, Finset.prod_const, Finset.card_range] at h
    have h' : Fintype.card (RefinedPrefixFreePartialMatching 0 j i) =
        Nat.choose j i * Nat.choose 0 i * 2 ^ i := by exact_mod_cast h
    rw [show (2 * 0 - 1)‼ = 1 by decide, one_mul]
    exact h'
  | succ p =>
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul,
      QCalculus.qDoubleFactorialOdd_one_left, Nat.succ_ne_zero, ↓reduceIte,
      QAnalogue.qBinom_one_left, one_add_one_eq_two, Finset.prod_const, Finset.card_range] at h
    exact_mod_cast h

/-- Unweighted cardinality of $\mathrm{Mat}_{2p+j,p}^{>j}$ (at $q = 1$). -/
theorem card_prefixFreePartialMatching (p j : ℕ) :
    Fintype.card (PrefixFreePartialMatching p j) =
      ∑ i ∈ Finset.range (p + 1), (2 * p - 1)‼ * Nat.choose j i * Nat.choose p i * 2 ^ i := by
  have h := sum_q_pow_stat_prefixFreePartialMatching (1 : ℤ) p j
  cases p with
  | zero =>
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul,
      QCalculus.qDoubleFactorialOdd_one_left, ↓reduceIte, QAnalogue.qBinom_one_left,
      one_add_one_eq_two, Finset.prod_const, Finset.card_range] at h
    have h' : Fintype.card (PrefixFreePartialMatching 0 j) =
        ∑ i ∈ Finset.range (0 + 1), Nat.choose j i * Nat.choose 0 i * 2 ^ i := by
      exact_mod_cast h
    rw [show (2 * 0 - 1)‼ = 1 by decide]
    simp_rw [one_mul]
    exact h'
  | succ p =>
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul,
      QCalculus.qDoubleFactorialOdd_one_left, Nat.succ_ne_zero, ↓reduceIte,
      QAnalogue.qBinom_one_left, one_add_one_eq_two, Finset.prod_const, Finset.card_range] at h
    exact_mod_cast h

end PrefixFreePartialMatching

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete prefix-free partial matching in `PrefixFreePartialMatching 1 1` with arc `(0, 1)`
and isolated vertex `2`, witnessing non-vacuity of prefix-free partial matchings. -/
@[expose]
def prefixFreeWitness : PrefixFreePartialMatching 1 1 :=
  ⟨⟨Equiv.swap (0 : Fin 3) 1, fun x ↦ by fin_cases x <;> rfl, by
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext x; fin_cases x <;> decide⟩,
    fun x hx ↦ by fin_cases x <;> simp_all⟩

/-- Concrete refined prefix-free partial matching in `RefinedPrefixFreePartialMatching 1 1 1`,
witnessing non-vacuity of the refined class. -/
@[expose]
def refinedPrefixFreeWitness : RefinedPrefixFreePartialMatching 1 1 1 :=
  ⟨prefixFreeWitness, by
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext x; fin_cases x <;> decide⟩

/-- Sharpness witness: the partial matching `0 ↔ 1` on `Fin 4` has `1` arc and closer at `1 < 2`,
showing `IsPrefixFreePartialMatching 1 2` does not hold automatically on `PartialMatching 4 1`. -/
theorem not_isPrefixFreePartialMatching_witness :
    ∃ M : PartialMatching (2 * 1 + 2) 1, ¬ IsPrefixFreePartialMatching 1 2 M :=
  ⟨⟨Equiv.swap (0 : Fin 4) 1, fun x ↦ by fin_cases x <;> rfl, by
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext x; fin_cases x <;> decide⟩,
    fun h ↦ by have := h 1 (by decide); exact absurd this (by decide)⟩

end Witnesses

end TauCeti
