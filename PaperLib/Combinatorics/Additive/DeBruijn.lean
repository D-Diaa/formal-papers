module

public import PaperLib.Combinatorics.Additive.AdditiveSystem

import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# British Number Systems and de Bruijn's Characterization Theorem

This module develops mixed-radix British number systems and constant-base numeral systems on `ℕ`,
proves de Bruijn's 1956 characterization theorem showing that additive systems for `ℕ` are
precisely partition contractions of British number systems, and constructs the base-`4` parity
sharpness witness separating partition contractions from single-subset contractions.

## Main declarations

- `Nat.britishRadixProd`, `Nat.britishSet`, `Nat.IsBritishNumberSystem`, `Nat.IsNumeralSystem`,
  `Nat.IsNumeralSystem.isBritishNumberSystem`, `Nat.isDirectIndexedSumset_britishSet`,
  `Nat.indexedSumset_britishSet_eq_univ`, `Nat.IsBritishNumberSystem.isAdditiveSystem`,
  `Nat.IsBritishNumberSystem.isAdditiveSystem_of_isPartitionContraction`,
  `Nat.IsBritishNumberSystem.isAdditiveSystem_of_contraction`: mixed-radix British number systems.
- `Nat.isAdditiveSystem_iff_exists_isPartitionContraction_british`: de Bruijn's theorem.
- `Nat.evenQuadSet`, `Nat.oddQuadSet`, `Nat.isAdditiveSystem_evenQuadSet_oddQuadSet`,
  `Nat.not_exists_contraction_evenQuadSet_oddQuadSet`,
  `Nat.exists_isAdditiveSystem_not_contraction_british`: base-`4` parity sharpness witness.
-/

@[expose] public section

private def subEmb {α : Type*} {s t : Set α} (h : s ⊆ t) : s ↪ t :=
  ⟨fun x ↦ ⟨x.1, h x.2⟩, fun x y hxy ↦ by cases x; cases y; simpa using hxy⟩

namespace Nat

/-! ### 4. British number systems and numeral systems on `ℕ` -/

section BritishSystems

/-- The `i`-th mixed-radix product `∏ j < i, b j` associated to a base sequence `b : ℕ → ℕ`. -/
def britishRadixProd (b : ℕ → ℕ) (i : ℕ) : ℕ := ∏ j ∈ Finset.range i, b j

/-- The `0`-th mixed-radix product is `1`. -/
@[simp]
theorem britishRadixProd_zero (b : ℕ → ℕ) : britishRadixProd b 0 = 1 := by simp [britishRadixProd]

/-- Right step recurrence `britishRadixProd b (i + 1) = britishRadixProd b i * b i`. -/
@[simp]
theorem britishRadixProd_succ (b : ℕ → ℕ) (i : ℕ) :
    britishRadixProd b (i + 1) = britishRadixProd b i * b i := by
  simp [britishRadixProd, Finset.prod_range_succ]

/-- Left-shift recurrence factoring out `b 0` from `britishRadixProd b (i + 1)`. -/
theorem britishRadixProd_succ' (b : ℕ → ℕ) (i : ℕ) :
    britishRadixProd b (i + 1) = b 0 * britishRadixProd (fun j ↦ b (j + 1)) i := by
  simp only [britishRadixProd, Finset.prod_range_succ', mul_comm]

/-- Every mixed-radix product is positive when all bases satisfy `1 < b i`. -/
theorem britishRadixProd_pos {b : ℕ → ℕ} (hb : ∀ i, 1 < b i) (i : ℕ) :
    0 < britishRadixProd b i := by
  induction i with
  | zero => simp
  | succ i ih => rw [britishRadixProd_succ]; exact Nat.mul_pos ih (Nat.zero_lt_of_lt (hb i))

/-- Strict lower bound `i < britishRadixProd b i` when all bases satisfy `1 < b i`. -/
theorem lt_britishRadixProd {b : ℕ → ℕ} (hb : ∀ i, 1 < b i) (i : ℕ) :
    i < britishRadixProd b i := by
  induction i with
  | zero => simp
  | succ i ih => rw [britishRadixProd_succ]; have hbi := hb i; nlinarith

/-- `britishRadixProd b` is strictly increasing when all bases satisfy `1 < b i`. -/
theorem britishRadixProd_strictMono {b : ℕ → ℕ} (hb : ∀ i, 1 < b i) :
    StrictMono (britishRadixProd b) :=
  strictMono_nat_of_lt_succ fun i ↦ by
    rw [britishRadixProd_succ]; have := britishRadixProd_pos hb i; have := hb i; nlinarith

/-- The `i`-th digit set `{ britishRadixProd b i * r | r < b i }` of a British number system. -/
def britishSet (b : ℕ → ℕ) (i : ℕ) : Set ℕ := { britishRadixProd b i * r | r < b i }

/-- Unfolding equation for `britishSet b i`. -/
theorem britishSet_def (b : ℕ → ℕ) (i : ℕ) :
    britishSet b i = { britishRadixProd b i * r | r < b i } := rfl

/-- Membership characterization for `britishSet b i`. -/
@[simp]
theorem mem_britishSet_iff {b : ℕ → ℕ} {i n : ℕ} :
    n ∈ britishSet b i ↔ ∃ r < b i, britishRadixProd b i * r = n := Iff.rfl

/-- Zero belongs to every digit set `britishSet b i` when all bases exceed `1`. -/
theorem zero_mem_britishSet {b : ℕ → ℕ} (hb : ∀ k, 1 < b k) (i : ℕ) :
    0 ∈ britishSet b i := ⟨0, Nat.zero_lt_of_lt (hb i), mul_zero _⟩

/-- The radix product `britishRadixProd b i` belongs to `britishSet b i` when `1 < b i`. -/
theorem britishRadixProd_mem_britishSet {b : ℕ → ℕ} (hb : ∀ k, 1 < b k) (i : ℕ) :
    britishRadixProd b i ∈ britishSet b i := ⟨1, hb i, mul_one _⟩

/-- Every digit set `britishSet b i` is finite. -/
theorem britishSet_finite (b : ℕ → ℕ) (i : ℕ) : (britishSet b i).Finite := by
  have hsub : britishSet b i = (fun r ↦ britishRadixProd b i * r) '' Set.Iio (b i) := by
    ext n; simp [britishSet]
  rw [hsub]; exact (Set.finite_Iio (b i)).image _

/-- Shift recurrence expressing `britishSet b (i + 1)` via multiplication by `b 0`. -/
theorem britishSet_succ (b : ℕ → ℕ) (i : ℕ) :
    britishSet b (i + 1) = (fun x ↦ b 0 * x) '' britishSet (fun j ↦ b (j + 1)) i := by
  ext n; simp only [mem_britishSet_iff, Set.mem_image]
  refine ⟨fun ⟨r, hr, hreq⟩ ↦ ⟨britishRadixProd (fun j ↦ b (j + 1)) i * r, ⟨r, hr, rfl⟩, ?_⟩,
    fun ⟨x, ⟨r, hr, hxr⟩, hxn⟩ ↦ ⟨r, hr, ?_⟩⟩
  · rw [← hreq, britishRadixProd_succ', mul_assoc]
  · rw [← hxn, ← hxr, britishRadixProd_succ', mul_assoc]

/-- Distinct indices yield distinct digit sets `britishSet b i` when all bases exceed `1`. -/
theorem britishSet_injective {b : ℕ → ℕ} (hb : ∀ k, 1 < b k) :
    Function.Injective (britishSet b) := by
  intro i j hij
  wlog hle : i ≤ j generalizing i j
  · exact (this hij.symm (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exfalso
    rcases hij ▸ britishRadixProd_mem_britishSet hb i with ⟨r, _, heq⟩
    have hpos_i := britishRadixProd_pos hb i
    have hlt_prod := britishRadixProd_strictMono hb hlt
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [mul_zero] at heq; omega
    · have hge := Nat.le_mul_of_pos_right (britishRadixProd b j) (Nat.pos_of_ne_zero hr0); omega

/-- A collection `𝒜 : Set (Set ℕ)` is a *British number system* if `𝒜 = Set.range (britishSet b)`
with `1 < b i` for all `i`. -/
def IsBritishNumberSystem (𝒜 : Set (Set ℕ)) : Prop :=
  ∃ b : ℕ → ℕ, (∀ i, 1 < b i) ∧ 𝒜 = Set.range (britishSet b)

/-- Unfolding characterization of `IsBritishNumberSystem`. -/
theorem isBritishNumberSystem_def (𝒜 : Set (Set ℕ)) :
    IsBritishNumberSystem 𝒜 ↔ ∃ b : ℕ → ℕ, (∀ i, 1 < b i) ∧ 𝒜 = Set.range (britishSet b) :=
  Iff.rfl

/-- A collection `𝒜 : Set (Set ℕ)` is a *numeral system* if it is a constant-base British system. -/
def IsNumeralSystem (𝒜 : Set (Set ℕ)) : Prop :=
  ∃ b : ℕ, 1 < b ∧ 𝒜 = Set.range (britishSet (fun _ ↦ b))

/-- Unfolding characterization of `IsNumeralSystem`. -/
theorem isNumeralSystem_def (𝒜 : Set (Set ℕ)) :
    IsNumeralSystem 𝒜 ↔ ∃ b : ℕ, 1 < b ∧ 𝒜 = Set.range (britishSet (fun _ ↦ b)) := Iff.rfl

/-- Every constant-base numeral system is a British number system. -/
theorem IsNumeralSystem.isBritishNumberSystem {𝒜 : Set (Set ℕ)} (h : IsNumeralSystem 𝒜) :
    IsBritishNumberSystem 𝒜 :=
  let ⟨b, hb, h𝒜⟩ := h; ⟨fun _ ↦ b, fun _ ↦ hb, h𝒜⟩

private lemma british_finsupp_split {b : ℕ → ℕ} (hb : ∀ i, 1 < b i) (f : ℕ →₀ ℕ)
    (hf : ∀ i, f i ∈ britishSet b i) :
    let b' : ℕ → ℕ := fun j ↦ b (j + 1)
    let g : ℕ →₀ ℕ := (f.comapDomain (· + 1) (add_left_injective 1).injOn).mapRange (· / b 0)
      (Nat.zero_div _)
    f 0 < b 0 ∧ (∀ i, g i ∈ britishSet b' i) ∧
      f.sum (fun _ x ↦ x) = f 0 + b 0 * g.sum (fun _ x ↦ x) := by
  intro b' g
  have hf0 : f 0 < b 0 := by
    rcases hf 0 with ⟨r, hr, hreq⟩
    rw [britishRadixProd_zero, one_mul] at hreq
    omega
  have hg_mem : ∀ i, g i ∈ britishSet b' i := fun i ↦ by
    simp only [g, Finsupp.mapRange_apply, Finsupp.comapDomain_apply]
    have hfi := hf (i + 1); rw [britishSet_succ] at hfi
    rcases hfi with ⟨x, hx, hxeq⟩
    rwa [← hxeq, Nat.mul_div_right _ (Nat.zero_lt_of_lt (hb 0))]
  have hsum : f.sum (fun _ x ↦ x) = f 0 + b 0 * g.sum (fun _ x ↦ x) := by
    rw [← Finsupp.add_sum_erase' f 0 (fun _ x ↦ x) (fun _ ↦ rfl)]; congr 1
    rw [← Finsupp.mapDomain_comapDomain_nat_add_one f,
      Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    have hmul : g.mapRange (b 0 * ·) (mul_zero _) =
        f.comapDomain (· + 1) (add_left_injective 1).injOn := by
      ext i; simp only [g, Finsupp.mapRange_apply, Finsupp.comapDomain_apply]
      have hfi := hf (i + 1); rw [britishSet_succ] at hfi
      rcases hfi with ⟨x, _, hxeq⟩
      rw [← hxeq, Nat.mul_div_right _ (Nat.zero_lt_of_lt (hb 0))]
    change ((f.comapDomain (· + 1) (add_left_injective 1).injOn).sum fun _ x ↦ x) = _
    rw [← hmul, Finsupp.sum_mapRange_index (fun _ ↦ rfl), Finsupp.mul_sum]
  exact ⟨hf0, hg_mem, hsum⟩

/-- Uniqueness of mixed-radix representations: `britishSet b` forms a direct indexed sumset. -/
theorem isDirectIndexedSumset_britishSet {b : ℕ → ℕ} (hb : ∀ i, 1 < b i) :
    Set.IsDirectIndexedSumset (britishSet b) := by
  intro f₁ hf₁ f₂ hf₂ hsum
  suffices hcoord : ∀ (k : ℕ) (b : ℕ → ℕ), (∀ i, 1 < b i) →
      ∀ f₁ f₂ : ℕ →₀ ℕ, (∀ i, f₁ i ∈ britishSet b i) → (∀ i, f₂ i ∈ britishSet b i) →
        f₁.sum (fun _ x ↦ x) = f₂.sum (fun _ x ↦ x) → f₁ k = f₂ k by
    ext k; exact hcoord k b hb f₁ f₂ hf₁ hf₂ hsum
  intro k
  induction k with
  | zero =>
    intro b' hb' f₁' f₂' hf₁' hf₂' hsum'
    obtain ⟨h10, _, hs1⟩ := british_finsupp_split hb' f₁' hf₁'
    obtain ⟨h20, _, hs2⟩ := british_finsupp_split hb' f₂' hf₂'
    rw [hs1, hs2] at hsum'
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h10, Nat.mod_eq_of_lt h20] using
      congrArg (· % b' 0) hsum'
  | succ k ih =>
    intro b' hb' f₁' f₂' hf₁' hf₂' hsum'
    obtain ⟨h10, hg1, hs1⟩ := british_finsupp_split hb' f₁' hf₁'
    obtain ⟨h20, hg2, hs2⟩ := british_finsupp_split hb' f₂' hf₂'
    rw [hs1, hs2] at hsum'
    have h0_eq : f₁' 0 = f₂' 0 := by
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h10, Nat.mod_eq_of_lt h20] using
        congrArg (· % b' 0) hsum'
    have hdiv : ((f₁'.comapDomain (· + 1) (add_left_injective 1).injOn).mapRange (· / b' 0)
        (Nat.zero_div _)).sum (fun _ x ↦ x) =
        ((f₂'.comapDomain (· + 1) (add_left_injective 1).injOn).mapRange (· / b' 0)
        (Nat.zero_div _)).sum (fun _ x ↦ x) := by
      rw [h0_eq] at hsum'
      exact Nat.mul_left_cancel (Nat.zero_lt_of_lt (hb' 0)) (add_left_cancel hsum')
    have hk_eq := ih (fun j ↦ b' (j + 1)) (fun j ↦ hb' (j + 1)) _ _ hg1 hg2 hdiv
    simp only [Finsupp.mapRange_apply, Finsupp.comapDomain_apply] at hk_eq
    rcases hf₁' (k + 1) with ⟨r₁, _, h1eq⟩
    rcases hf₂' (k + 1) with ⟨r₂, _, h2eq⟩
    rw [britishRadixProd_succ', mul_assoc] at h1eq h2eq
    rw [← h1eq, ← h2eq, Nat.mul_div_right _ (Nat.zero_lt_of_lt (hb' 0)),
      Nat.mul_div_right _ (Nat.zero_lt_of_lt (hb' 0))] at hk_eq
    rw [← h1eq, ← h2eq, hk_eq]

/-- Existence of mixed-radix representations: the indexed sumset of `britishSet b` covers `ℕ`. -/
theorem indexedSumset_britishSet_eq_univ {b : ℕ → ℕ} (hb : ∀ i, 1 < b i) :
    Set.indexedSumset (britishSet b) = Set.univ := by
  ext n; simp only [Set.mem_indexedSumset_iff, Set.mem_univ, iff_true]
  suffices hex : ∀ (m : ℕ) (b : ℕ → ℕ), (∀ i, 1 < b i) →
      ∃ f : ℕ →₀ ℕ, (∀ i, f i ∈ britishSet b i) ∧ f.sum (fun _ x ↦ x) = m from hex n b hb
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro b' hb'
    rcases eq_or_ne m 0 with rfl | hm0
    · exact ⟨0, fun i ↦ zero_mem_britishSet hb' i, Finsupp.sum_zero_index⟩
    · have hdiv_lt : m / b' 0 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (hb' 0)
      obtain ⟨g, hg, hgs⟩ := ih (m / b' 0) hdiv_lt (fun j ↦ b' (j + 1)) (fun j ↦ hb' (j + 1))
      let f : ℕ →₀ ℕ :=
        Finsupp.single 0 (m % b' 0) + (g.mapRange (b' 0 * ·) (mul_zero _)).mapDomain (· + 1)
      refine ⟨f, fun i ↦ ?_, ?_⟩
      · cases i with
        | zero =>
          simp only [f, Finsupp.add_apply, Finsupp.single_eq_same]
          rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
          exact ⟨m % b' 0, Nat.mod_lt m (Nat.zero_lt_of_lt (hb' 0)), by simp⟩
        | succ i =>
          simp only [f, Finsupp.add_apply, Finsupp.single_eq_of_ne (Nat.succ_ne_zero i),
            zero_add, Finsupp.mapDomain_apply_of_injective (add_left_injective 1),
            Finsupp.mapRange_apply]
          rw [britishSet_succ]; exact ⟨g i, hg i, rfl⟩
      · change (Finsupp.single 0 (m % b' 0) +
          (g.mapRange (b' 0 * ·) (mul_zero _)).mapDomain (· + 1)).sum (fun _ x ↦ x) = m
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl,
          Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_mapRange_index (fun _ ↦ rfl), ← Finsupp.mul_sum, hgs]
        exact Nat.mod_add_div m (b' 0)

/-- Every British number system is an additive system for `ℕ`. -/
theorem IsBritishNumberSystem.isAdditiveSystem {𝒜 : Set (Set ℕ)} (h : IsBritishNumberSystem 𝒜) :
    Set.IsAdditiveSystem 𝒜 := by
  obtain ⟨b, hb, rfl⟩ := h
  refine Set.isAdditiveSystem_range_of_indexed (fun i ↦ ?_) (isDirectIndexedSumset_britishSet hb)
    (indexedSumset_britishSet_eq_univ hb)
  exact ⟨zero_mem_britishSet hb i, britishRadixProd b i,
    britishRadixProd_mem_britishSet hb i, (britishRadixProd_pos hb i).ne'⟩

/-- Every partition contraction of a British number system is an additive system for `ℕ`. -/
theorem IsBritishNumberSystem.isAdditiveSystem_of_isPartitionContraction {𝒞 𝒜 : Set (Set ℕ)}
    (hC : IsBritishNumberSystem 𝒞) (hpart : Set.IsPartitionContraction 𝒞 𝒜) :
    Set.IsAdditiveSystem 𝒜 := hpart.isAdditiveSystem hC.isAdditiveSystem

/-- Contracting any nonempty subcollection of a British number system yields an additive system. -/
theorem IsBritishNumberSystem.isAdditiveSystem_of_contraction {𝒞 ℬ : Set (Set ℕ)}
    (hC : IsBritishNumberSystem 𝒞) (hℬ : ℬ ⊆ 𝒞) (hℬne : ℬ.Nonempty) :
    Set.IsAdditiveSystem (Set.contraction 𝒞 ℬ) := hC.isAdditiveSystem.contraction hℬ hℬne

end BritishSystems

/-! ### 5. de Bruijn's characterization theorem -/

section DeBruijn

private lemma debruijn_unique_one {𝒜 : Set (Set ℕ)} (hsys : Set.IsAdditiveSystem 𝒜) :
    ∃! A₀ : Set ℕ, A₀ ∈ 𝒜 ∧ 1 ∈ A₀ := by
  obtain ⟨f, hf, hsum⟩ := Set.mem_sumset_iff.mp (hsys.2.2 ▸ Set.mem_univ 1)
  obtain ⟨A₀, rfl⟩ := (Finsupp.sum_eq_one_iff f).mp hsum
  refine ⟨A₀.1, ⟨A₀.2, by simpa using hf A₀⟩, fun B ⟨hB𝒜, hB1⟩ ↦ ?_⟩
  have hfB : ∀ C : 𝒜, (Finsupp.single ⟨B, hB𝒜⟩ 1) C ∈ C.1 := fun C ↦ by
    classical
    rcases eq_or_ne C ⟨B, hB𝒜⟩ with rfl | hC
    · simpa using hB1
    · rw [Finsupp.single_eq_of_ne hC]; exact hsys.1.zero_mem C.2
  have heq := hsys.2.1 hf hfB (by simp [Finsupp.sum_single_index])
  by_contra hne
  have hne_sub : (⟨B, hB𝒜⟩ : 𝒜) ≠ A₀ := fun h ↦ hne (congrArg Subtype.val h)
  have hB_eval := DFunLike.congr_fun heq ⟨B, hB𝒜⟩
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne_sub] at hB_eval; omega

private lemma debruijn_modular_decomp {𝒜 : Set (Set ℕ)} (hsys : Set.IsAdditiveSystem 𝒜)
    (hne_univ : 𝒜 ≠ {Set.univ}) {A₀ : Set ℕ} (hA₀ : A₀ ∈ 𝒜) (h1 : 1 ∈ A₀) :
    let b : ℕ := sInf (Set.univ \ A₀)
    let Bstar : Set ℕ := Set.sumset (𝒜 \ {A₀})
    (A₀ ≠ Set.univ) ∧ (1 < b) ∧ (Set.Iio b ⊆ A₀) ∧ (b ∈ Bstar) ∧
      (∀ n : ℕ, ∃ a ∈ A₀, ∃ y ∈ Bstar, a + y = n) ∧
      (∀ a₁ ∈ A₀, ∀ y₁ ∈ Bstar, ∀ a₂ ∈ A₀, ∀ y₂ ∈ Bstar,
        a₁ + y₁ = a₂ + y₂ → a₁ = a₂ ∧ y₁ = y₂) ∧
      (∀ k r : ℕ, r < b → (k * b + r ∈ A₀ ↔ k * b ∈ A₀) ∧
        (k * b + r ∈ Bstar ↔ r = 0 ∧ k * b ∈ Bstar)) := by
  intro b Bstar
  have hA₀_ne_univ : A₀ ≠ Set.univ := by
    intro heq
    have hdiff_ne : (𝒜 \ {A₀}).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro hemp; apply hne_univ
      ext X; simp only [Set.mem_singleton_iff]
      exact ⟨fun hX ↦ by_contra fun hne ↦ by
        have hx : X ∈ 𝒜 \ {A₀} := ⟨hX, by simpa [heq] using hne⟩
        rw [hemp] at hx; exact hx, fun h ↦ h ▸ heq ▸ hA₀⟩
    obtain ⟨B, hB𝒜, hBA₀⟩ := hdiff_ne
    obtain ⟨x, hxB, hx0⟩ := hsys.1.exists_ne_zero hB𝒜
    have hdir_pair := hsys.2.1.mono (by
      intro X (hX : X ∈ ({A₀, B} : Set (Set ℕ)))
      rcases hX with rfl | hX
      · exact hA₀
      · rw [Set.mem_singleton_iff] at hX; subst hX; exact hB𝒜) (fun _ hX ↦ hsys.1.zero_mem hX)
    have hinter := Set.inter_eq_singleton_zero_of_isDirectSumset_pair hdir_pair
      (Ne.symm (by simpa using hBA₀)) (hsys.1.zero_mem hA₀) (hsys.1.zero_mem hB𝒜)
    have hx_in : x ∈ A₀ ∩ B := ⟨heq ▸ Set.mem_univ x, hxB⟩
    rw [hinter, Set.mem_singleton_iff] at hx_in; exact hx0 hx_in
  have hcomp_ne : (Set.univ \ A₀).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro hemp; apply hA₀_ne_univ
    ext x; simp only [Set.mem_univ, iff_true]; by_contra hx
    have hmem : x ∈ Set.univ \ A₀ := ⟨trivial, hx⟩; rw [hemp] at hmem; exact hmem
  have hb_not : b ∉ A₀ := (Nat.sInf_mem hcomp_ne).2
  have hIio : Set.Iio b ⊆ A₀ := fun r hr ↦ by
    by_contra hr_not; exact Nat.notMem_of_lt_sInf hr ⟨trivial, hr_not⟩
  have hb_gt1 : 1 < b := by
    by_contra hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (le_of_not_gt hle) with hb0 | hb1
    · exact hb_not (hb0 ▸ hsys.1.zero_mem hA₀)
    · exact hb_not (hb1 ▸ h1)
  have hdecomp : 𝒜 = insert A₀ (𝒜 \ {A₀}) := by
    ext X; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by by_cases hX : X = A₀; exacts [Or.inl hX, Or.inr ⟨h, hX⟩],
      fun h ↦ by rcases h with rfl | h; exacts [hA₀, h.1]⟩
  have h0_diff : ∀ B ∈ 𝒜 \ {A₀}, 0 ∈ B := fun _ hB ↦ hsys.1.zero_mem hB.1
  have hcov_split : ∀ n : ℕ, ∃ a ∈ A₀, ∃ y ∈ Bstar, a + y = n := fun n ↦ by
    have hn : n ∈ Set.sumset (insert A₀ (𝒜 \ {A₀})) := hdecomp ▸ hsys.2.2 ▸ Set.mem_univ n
    rwa [Set.sumset_insert_of_notMem (hsys.1.zero_mem hA₀) h0_diff (by simp)] at hn
  have huniq_split : ∀ a₁ ∈ A₀, ∀ y₁ ∈ Bstar, ∀ a₂ ∈ A₀, ∀ y₂ ∈ Bstar,
      a₁ + y₁ = a₂ + y₂ → a₁ = a₂ ∧ y₁ = y₂ := by
    have hdir' : Set.IsDirectSumset (insert A₀ (𝒜 \ {A₀})) := hdecomp ▸ hsys.2.1
    rw [Set.isDirectSumset_insert_of_notMem (hsys.1.zero_mem hA₀) h0_diff (by simp)] at hdir'
    exact hdir'.2
  have h0B : 0 ∈ Bstar := Set.zero_mem_sumset h0_diff
  have hbB : b ∈ Bstar := by
    obtain ⟨a, ha, y, hy, hay⟩ := hcov_split b
    by_cases hyb : y < b
    · have heq := (huniq_split 0 (hsys.1.zero_mem hA₀) y hy y (hIio hyb) 0 h0B (by omega)).1
      exact (hb_not ((heq ▸ hay) ▸ ha)).elim
    · exact (show y = b by omega) ▸ hy
  have hstep : ∀ k r : ℕ, r < b → (k * b + r ∈ A₀ ↔ k * b ∈ A₀) ∧
      (k * b + r ∈ Bstar ↔ r = 0 ∧ k * b ∈ Bstar) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hy_dvd_lt : ∀ y, y ∈ Bstar → y < k * b → b ∣ y := fun y hy hylt ↦ by
        have hlt_j : y / b < k := by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hylt
        have hdiv := (ih (y / b) hlt_j (y % b) (Nat.mod_lt y (by omega))).2
        rw [mul_comm (y / b) b, Nat.div_add_mod] at hdiv
        exact Nat.dvd_of_mod_eq_zero (hdiv.mp hy).1
      have hb_not_pos : ∀ r : ℕ, 0 < r → r < b → k * b + r ∉ Bstar := by
        intro r hr0 hrb hmem
        obtain ⟨a, ha, y, hy, hay⟩ := hcov_split (k * b)
        rcases eq_or_lt_of_le (show y ≤ k * b by omega) with hy_eq | hy_lt
        · have hyB : k * b ∈ Bstar := hy_eq ▸ hy
          have hcontra := (huniq_split r (hIio hrb) (k * b) hyB 0 (hsys.1.zero_mem hA₀)
            (k * b + r) hmem (by omega)).1
          omega
        · rcases eq_or_ne y 0 with rfl | hy0
          · rw [add_zero] at hay
            have hbr_lt : b - r < b := Nat.sub_lt (by omega) hr0
            have hcontra := (huniq_split (k * b) (hay ▸ ha) b hbB (b - r) (hIio hbr_lt)
              (k * b + r) hmem (by omega)).2
            rcases eq_or_ne k 0 with rfl | hk0
            · rw [zero_mul, zero_add] at hcontra; omega
            · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0; nlinarith
          · obtain ⟨j, hj⟩ := hy_dvd_lt y hy hy_lt
            have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ hy0 (by rw [hj, hj0, mul_zero])
            have hj_lt : j < k := by nlinarith
            have hsub : (k - j) * b + j * b = k * b := by
              rw [← add_mul, Nat.sub_add_cancel hj_lt.le]
            have ha_eq : a = (k - j) * b := by nlinarith
            have harA : a + r ∈ A₀ := by
              have hih := (ih (k - j) (by omega) r hrb).1
              rw [← ha_eq] at hih; exact hih.mpr ha
            have hcontra := (huniq_split (a + r) harA y hy 0 (hsys.1.zero_mem hA₀) (k * b + r)
              hmem (by omega)).1
            omega
      have hy_dvd_le : ∀ y, y ∈ Bstar → y < (k + 1) * b → b ∣ y := fun y hy hylt ↦ by
        rcases lt_or_ge y (k * b) with hlt | hge
        · exact hy_dvd_lt y hy hlt
        · have hy_sub : y - k * b < b := Nat.sub_lt_left_of_lt_add hge (by nlinarith)
          rcases eq_or_ne (y - k * b) 0 with h0 | hpos
          · have hyk : y = k * b := by omega
            exact ⟨k, by rw [hyk, mul_comm]⟩
          · exfalso
            have hym : k * b + (y - k * b) ∈ Bstar := by rwa [Nat.add_sub_cancel' hge]
            exact hb_not_pos (y - k * b) (Nat.pos_of_ne_zero hpos) hy_sub hym
      intro r hrb
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hkbrA
        obtain ⟨a, ha, y, hy, hay⟩ := hcov_split (k * b)
        rcases eq_or_ne y 0 with rfl | hy0
        · simpa using hay ▸ ha
        · exfalso
          obtain ⟨j, hj⟩ := hy_dvd_le y hy (by nlinarith)
          have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ hy0 (by rw [hj, hj0, mul_zero])
          have hj_le : j ≤ k := by nlinarith
          have hsub : (k - j) * b + j * b = k * b := by rw [← add_mul, Nat.sub_add_cancel hj_le]
          have ha_eq : a = (k - j) * b := by nlinarith
          have harA : a + r ∈ A₀ := by
            have hih := (ih (k - j) (by omega) r hrb).1
            rw [← ha_eq] at hih; exact hih.mpr ha
          have hcontra := (huniq_split (k * b + r) hkbrA 0 h0B (a + r) harA y hy (by omega)).2
          exact hy0 hcontra.symm
      · intro hkbA
        obtain ⟨a, ha, y, hy, hay⟩ := hcov_split (k * b + r)
        rcases eq_or_ne y 0 with rfl | hy0
        · simpa using hay ▸ ha
        · exfalso
          obtain ⟨j, hj⟩ := hy_dvd_le y hy (by nlinarith)
          have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ hy0 (by rw [hj, hj0, mul_zero])
          have hj_le : j ≤ k := by
            by_contra hgt; have hge : k + 1 ≤ j := Nat.lt_of_not_ge hgt; nlinarith
          have hsub : (k - j) * b + j * b = k * b := by rw [← add_mul, Nat.sub_add_cancel hj_le]
          have ha_eq : a = (k - j) * b + r := by nlinarith
          have hkjA : (k - j) * b ∈ A₀ := by
            have hih := (ih (k - j) (by omega) r hrb).1
            rw [← ha_eq] at hih; exact hih.mp ha
          have hcontra := (huniq_split (k * b) hkbA 0 h0B ((k - j) * b) hkjA y hy (by nlinarith)).2
          exact hy0 hcontra.symm
      · refine ⟨fun hmem ↦ ?_, fun ⟨hr0, hmem⟩ ↦ by simpa [hr0] using hmem⟩
        rcases eq_or_ne r 0 with rfl | hr0
        · exact ⟨rfl, by simpa using hmem⟩
        · exact (hb_not_pos r (Nat.pos_of_ne_zero hr0) hrb hmem).elim
  exact ⟨hA₀_ne_univ, hb_gt1, hIio, hbB, hcov_split, huniq_split, hstep⟩

private structure DeBruijnState (𝒜₀ : Set (Set ℕ)) where
  col : Set (Set ℕ)
  isAdd : Set.IsAdditiveSystem col
  anc : col → 𝒜₀
  anc_inj : Function.Injective anc

private structure DeBruijnNext (𝒜₀ : Set (Set ℕ)) (s : DeBruijnState 𝒜₀) where
  base : ℕ
  base_gt1 : 1 < base
  a0 : s.col
  next : DeBruijnState 𝒜₀
  iio_sub : Set.Iio base ⊆ a0.1
  a0_char : a0.1 = { n : ℕ | (n / base) * base ∈ a0.1 }
  div_mem : ∀ A ∈ s.col, A ≠ a0.1 → ∀ x ∈ A, base ∣ x
  next_char : ∀ B : next.col, ∃ A : s.col,
    next.anc B = s.anc A ∧ B.1 = { q : ℕ | q * base ∈ A.1 }
  other_lift : ∀ A : s.col, A ≠ a0 → ∃ B : next.col, next.anc B = s.anc A
  a0_lift_iff : (∃ B : next.col, next.anc B = s.anc a0) ↔ { q : ℕ | q * base ∈ a0.1 } ≠ {0}

private lemma debruijn_step_aux {𝒜₀ : Set (Set ℕ)} (s : DeBruijnState 𝒜₀)
    (hne_univ : s.col ≠ {Set.univ}) : Nonempty (DeBruijnNext 𝒜₀ s) := by
  classical
  obtain ⟨A₀, ⟨hA₀, h1⟩, _⟩ := debruijn_unique_one s.isAdd
  obtain ⟨_, hb_gt1, hIio, _, _, _, hstep⟩ := debruijn_modular_decomp s.isAdd hne_univ hA₀ h1
  let b : ℕ := sInf (Set.univ \ A₀)
  let ψ : Set ℕ → Set ℕ := fun A ↦ { q : ℕ | q * b ∈ A }
  have hdiv : ∀ A ∈ s.col, A ≠ A₀ → ∀ x ∈ A, b ∣ x := fun A hA hAA₀ x hx ↦ by
    have hB := Set.subset_sumset_of_mem (fun _ (hC : _ ∈ s.col \ {A₀}) ↦ s.isAdd.1.zero_mem hC.1)
      ⟨hA, hAA₀⟩ hx
    have hmod := (hstep (x / b) (x % b) (Nat.mod_lt x (by omega))).2
    rw [mul_comm (x / b) b, Nat.div_add_mod] at hmod
    exact Nat.dvd_of_mod_eq_zero (hmod.mp hB).1
  have hother_eq : ∀ A ∈ s.col, A ≠ A₀ → A = (· * b) '' ψ A := fun A hA hAA₀ ↦ by
    ext x; simp only [Set.mem_image, ψ, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun ⟨q, hq, hqx⟩ ↦ hqx ▸ hq⟩
    obtain ⟨q, hqx⟩ := hdiv A hA hAA₀ x hx
    exact ⟨q, by simpa [mul_comm q b, hqx] using hx, (mul_comm q b).trans hqx.symm⟩
  have h_not_a0 : ∀ A ∈ s.col, A ≠ A₀ → ψ A ≠ ψ A₀ := fun A hA hAA₀ heq ↦ by
    obtain ⟨x, hx, hx0⟩ := s.isAdd.1.exists_ne_zero hA
    have hx' := hx; rw [hother_eq A hA hAA₀] at hx'
    rcases hx' with ⟨q, hq, hqx⟩
    have hq0 : q ≠ 0 := fun hq0 ↦ hx0 (by simp [← hqx, hq0])
    have hdir_pair := s.isAdd.2.1.mono (by
      intro X (hX : X ∈ ({A₀, A} : Set (Set ℕ)))
      rcases hX with rfl | hX
      · exact hA₀
      · rw [Set.mem_singleton_iff] at hX; subst hX; exact hA) (fun _ hX ↦ s.isAdd.1.zero_mem hX)
    have hinter := Set.inter_eq_singleton_zero_of_isDirectSumset_pair hdir_pair hAA₀.symm
      (s.isAdd.1.zero_mem hA₀) (s.isAdd.1.zero_mem hA)
    have hq_a0 : q * b ∈ A₀ := by rw [heq] at hq; exact hq
    have hqb_in : q * b ∈ A₀ ∩ A := ⟨hq_a0, (show q * b = x from hqx) ▸ hx⟩
    rw [hinter, Set.mem_singleton_iff] at hqb_in
    exact hq0 ((Nat.mul_eq_zero.mp hqb_in).resolve_right (by omega))
  have hψ_inj : Set.InjOn ψ s.col := fun A₁ hA₁ A₂ hA₂ heq ↦ by
    by_cases h10 : A₁ = A₀
    · subst h10; by_contra h20; exact h_not_a0 A₂ hA₂ (Ne.symm h20) heq.symm
    · by_cases h20 : A₂ = A₀
      · subst h20; exact (h_not_a0 A₁ hA₁ h10 heq).elim
      · rw [hother_eq A₁ hA₁ h10, hother_eq A₂ hA₂ h20, heq]
  let S : Set (Set ℕ) := { A ∈ s.col | A ≠ A₀ ∨ ψ A₀ ≠ {0} }
  let col' : Set (Set ℕ) := ψ '' S
  have hcol'_col : Set.IsAdditiveCollection col' := by
    refine ⟨(s.isAdd.1.1.mono fun _ (hA : _ ∈ S) ↦ hA.1).image ψ, ?_⟩
    rintro B ⟨A, ⟨hA, hA_cond⟩, rfl⟩
    refine ⟨by simp [ψ, s.isAdd.1.zero_mem hA], ?_⟩
    by_cases hAA₀ : A = A₀
    · subst hAA₀
      have hne0 := hA_cond.resolve_left (fun h ↦ h rfl)
      by_contra h_none; push Not at h_none; apply hne0
      ext q; simp only [Set.mem_singleton_iff]
      exact ⟨h_none q, fun hq ↦ by simp [ψ, hq, s.isAdd.1.zero_mem hA]⟩
    · obtain ⟨x, hx, hx0⟩ := s.isAdd.1.exists_ne_zero hA
      have hx' := hx; rw [hother_eq A hA hAA₀] at hx'
      rcases hx' with ⟨q, hq, hqx⟩
      exact ⟨q, hq, fun hq0 ↦ hx0 (by simp [← hqx, hq0])⟩
  let e : S ≃ col' := Equiv.Set.imageOfInjOn ψ S (hψ_inj.mono fun _ h ↦ h.1)
  let emb : S ↪ s.col := subEmb (fun _ h ↦ h.1)
  have hlift_div : ∀ g : col' →₀ ℕ, (∀ B : col', g B ∈ B.1) →
      ∃ f : s.col →₀ ℕ, (∀ A : s.col, f A ∈ A.1) ∧
        f.sum (fun _ x ↦ x) = g.sum (fun _ x ↦ x) * b ∧
        ∀ A : S, f (emb A) = g (e A) * b := fun g hg ↦ by
    let g₀ : S →₀ ℕ := (g.equivMapDomain e.symm).mapRange (· * b) (zero_mul _)
    refine ⟨g₀.embDomain emb, fun A ↦ ?_, ?_, fun A ↦ ?_⟩
    · by_cases hAS : A ∈ Set.range emb
      · rcases hAS with ⟨A', rfl⟩
        rw [Finsupp.embDomain_apply_self]
        have hmem : g (e A') ∈ ψ A'.1 := hg (e A')
        dsimp only [g₀, ψ, Finsupp.mapRange_apply, Finsupp.equivMapDomain_apply,
          Equiv.symm_apply_apply, Set.mem_ofPred_eq] at hmem ⊢
        exact hmem
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ hAS]; exact s.isAdd.1.zero_mem A.2
    · rw [Finsupp.sum_embDomain, Finsupp.sum_mapRange_index (fun _ ↦ rfl),
        ← Finsupp.sum_mul, Finsupp.sum_equivMapDomain]
    · rw [Finsupp.embDomain_apply_self]; simp [g₀]
  have hcol'_dir : Set.IsDirectSumset col' := fun g₁ hg₁ g₂ hg₂ hsum ↦ by
    obtain ⟨f₁, hf₁, hfs₁, hfe₁⟩ := hlift_div g₁ hg₁
    obtain ⟨f₂, hf₂, hfs₂, hfe₂⟩ := hlift_div g₂ hg₂
    have heq := s.isAdd.2.1 hf₁ hf₂ (by dsimp only; rw [hfs₁, hfs₂]; exact congrArg (· * b) hsum)
    ext B; obtain ⟨A, rfl⟩ := e.surjective B
    have hA_eval := DFunLike.congr_fun heq (emb A); rw [hfe₁ A, hfe₂ A] at hA_eval
    exact mul_right_cancel₀ (by omega : b ≠ 0) hA_eval
  have hcol'_cov : Set.sumset col' = Set.univ := by
    ext q; simp only [Set.mem_sumset_iff, Set.mem_univ, iff_true]
    obtain ⟨f, hf, hsum⟩ := Set.mem_sumset_iff.mp (s.isAdd.2.2 ▸ Set.mem_univ (q * b))
    have hdiv_all : ∀ A : s.col, b ∣ f A := fun A ↦ by
      by_cases hAA₀ : A.1 = A₀
      · have hrest : b ∣ (f.erase ⟨A₀, hA₀⟩).sum (fun _ x ↦ x) := by
          rw [Finsupp.sum]; refine Finset.dvd_sum fun C hC ↦ ?_
          have hCne : C ≠ ⟨A₀, hA₀⟩ := fun h ↦ by
            have := Finsupp.mem_support_iff.mp hC; simp [h] at this
          rw [Finsupp.erase_ne hCne]
          exact hdiv C.1 C.2 (fun h ↦ hCne (Subtype.ext h)) (f C) (hf C)
        have hsum_eq := Finsupp.add_sum_erase' f ⟨A₀, hA₀⟩ (fun _ x ↦ x) (fun _ ↦ rfl)
        rw [hsum] at hsum_eq; rcases hrest with ⟨m, hm⟩; rw [hm] at hsum_eq
        exact (Subtype.ext hAA₀ : A = ⟨A₀, hA₀⟩) ▸
          (Nat.dvd_add_left ⟨m, rfl⟩).mp ⟨q, hsum_eq.trans (mul_comm q b)⟩
      · exact hdiv A.1 A.2 hAA₀ (f A) (hf A)
    have hsupp_S : ∀ A ∈ f.support, A.1 ∈ S := fun A hA ↦ ⟨A.2, by
      by_cases hAA₀ : A.1 = A₀
      · right; intro h0_only; obtain ⟨m, hm⟩ := hdiv_all A
        have hm_mem : m ∈ ψ A₀ := by
          dsimp only [ψ, Set.mem_ofPred_eq]
          rw [mul_comm m b, ← hm, ← hAA₀]
          exact hf A
        rw [h0_only, Set.mem_singleton_iff] at hm_mem
        exact Finsupp.mem_support_iff.mp hA (by rw [hm, hm_mem, mul_zero])
      · exact Or.inl hAA₀⟩
    let fS : S →₀ ℕ := (f.comapDomain emb emb.injective.injOn).mapRange (· / b) (Nat.zero_div _)
    refine ⟨fS.equivMapDomain e, fun B ↦ ?_, mul_right_cancel₀ (by omega : b ≠ 0) ?_⟩
    · obtain ⟨A, rfl⟩ := e.surjective B
      simp only [fS, Finsupp.equivMapDomain_apply, e.symm_apply_apply, Finsupp.mapRange_apply,
        Finsupp.comapDomain_apply]
      obtain ⟨m, hm⟩ := hdiv_all (emb A); rw [hm, Nat.mul_div_right _ (by omega)]
      have hm_mem : m ∈ (e A).1 := by
        change m ∈ ψ A.1
        dsimp only [ψ, Set.mem_ofPred_eq]
        rw [mul_comm m b, ← hm]
        exact hf (emb A)
      exact hm_mem
    · rw [Finsupp.sum_equivMapDomain, Finsupp.sum_mapRange_index (fun _ ↦ rfl), Finsupp.sum_mul]
      let fC : S →₀ ℕ := f.comapDomain emb emb.injective.injOn
      have hcomb : (fC.sum fun _ m ↦ m / b * b) = fC.sum fun _ m ↦ m :=
        Finsupp.sum_congr (f := fC) fun A _ ↦ by
          dsimp only [fC, Finsupp.comapDomain_apply]
          obtain ⟨m, hm⟩ := hdiv_all (emb A); rw [hm, Nat.mul_div_right _ (by omega), mul_comm]
      rw [hcomb, ← Finsupp.sum_embDomain (f := emb) (g := fun _ m ↦ m),
        Finsupp.embDomain_comapDomain fun A hA ↦ ⟨⟨A.1, hsupp_S A (Finset.mem_coe.mp hA)⟩, rfl⟩]
      exact hsum
  let nextS : DeBruijnState 𝒜₀ := ⟨col', ⟨hcol'_col, hcol'_dir, hcol'_cov⟩,
    fun B ↦ s.anc (emb (e.symm B)), fun _ _ heq ↦ e.symm.injective (emb.injective (s.anc_inj heq))⟩
  refine ⟨⟨b, hb_gt1, ⟨A₀, hA₀⟩, nextS, hIio, ?_, hdiv, ?_, ?_, ?_⟩⟩
  · ext n; simp only [Set.mem_ofPred_eq]
    have hmod := (hstep (n / b) (n % b) (Nat.mod_lt n (by omega))).1
    rw [mul_comm (n / b) b, Nat.div_add_mod] at hmod
    rw [mul_comm (n / b) b]
    exact hmod
  · intro B; refine ⟨emb (e.symm B), rfl, ?_⟩
    have hB : B = e (e.symm B) := (e.apply_symm_apply B).symm
    conv_lhs => rw [hB]
    rfl
  · intro A hAne
    refine ⟨e ⟨A.1, ⟨A.2, Or.inl (fun h ↦ hAne (Subtype.ext h))⟩⟩, ?_⟩
    change s.anc (emb (e.symm (e ⟨A.1, _⟩))) = s.anc A
    rw [e.symm_apply_apply]; rfl
  · constructor
    · rintro ⟨B, hB⟩
      have hBA0 : (e.symm B).1 = A₀ := congrArg Subtype.val (s.anc_inj hB)
      have hA₀S : A₀ ∈ S := hBA0 ▸ (e.symm B).2
      exact hA₀S.2.resolve_left (fun h ↦ h rfl)
    · intro hne0
      refine ⟨e ⟨A₀, ⟨hA₀, Or.inr hne0⟩⟩, ?_⟩
      change s.anc (emb (e.symm (e ⟨A₀, _⟩))) = s.anc ⟨A₀, hA₀⟩
      rw [e.symm_apply_apply]; rfl

private noncomputable def stepDeBruijn {𝒜₀ : Set (Set ℕ)} (s : DeBruijnState 𝒜₀) :
    DeBruijnNext 𝒜₀ s := by
  classical
  by_cases h_univ : s.col = {Set.univ}
  · have h_mem : (Set.univ : Set ℕ) ∈ s.col := h_univ ▸ rfl
    have hψ_univ : { q : ℕ | q * 2 ∈ (Set.univ : Set ℕ) } ≠ {0} := by
      intro h; have h1 : 1 ∈ ({0} : Set ℕ) := h ▸ Set.mem_univ _; simp at h1
    exact ⟨2, by omega, ⟨Set.univ, h_mem⟩,
      ⟨{Set.univ}, Set.isAdditiveSystem_univ_singleton,
        fun _ ↦ s.anc ⟨Set.univ, h_mem⟩,
        fun B₁ B₂ _ ↦ Subtype.ext
          ((Set.mem_singleton_iff.mp B₁.2).trans (Set.mem_singleton_iff.mp B₂.2).symm)⟩,
      Set.subset_univ _, by ext n; simp,
      fun A hA hne ↦ by rw [h_univ, Set.mem_singleton_iff] at hA; exact (hne hA).elim,
      fun B ↦ ⟨⟨Set.univ, h_mem⟩, rfl, by
        have hB : B.1 = Set.univ := Set.mem_singleton_iff.mp B.2
        rw [hB]; ext q; simp⟩,
      fun A hAne ↦ by exfalso; apply hAne; apply Subtype.ext; simpa [h_univ] using A.2,
      ⟨fun _ ↦ hψ_univ, fun _ ↦ ⟨⟨Set.univ, Set.mem_singleton _⟩, rfl⟩⟩⟩
  · exact Classical.choice (debruijn_step_aux s h_univ)

/-- **de Bruijn's theorem**: a collection `𝒜` of subsets of `ℕ` is an additive system if and only
if `𝒜` is a partition contraction of a British number system. -/
theorem isAdditiveSystem_iff_exists_isPartitionContraction_british (𝒜 : Set (Set ℕ)) :
    Set.IsAdditiveSystem 𝒜 ↔
      ∃ 𝒞 : Set (Set ℕ), IsBritishNumberSystem 𝒞 ∧ Set.IsPartitionContraction 𝒞 𝒜 := by
  classical
  refine ⟨fun hsys ↦ ?_, fun ⟨𝒞, hC, hpart⟩ ↦ hC.isAdditiveSystem_of_isPartitionContraction hpart⟩
  let stepSeq : (k : ℕ) → Σ s : DeBruijnState 𝒜, DeBruijnNext 𝒜 s :=
    Nat.rec ⟨⟨𝒜, hsys, id, Function.injective_id⟩, stepDeBruijn _⟩
      fun _ prev ↦ ⟨prev.2.next, stepDeBruijn _⟩
  let state : ℕ → DeBruijnState 𝒜 := fun k ↦ (stepSeq k).1
  let nextOf : (k : ℕ) → DeBruijnNext 𝒜 (state k) := fun k ↦ (stepSeq k).2
  let b : ℕ → ℕ := fun k ↦ (nextOf k).base
  have hb : ∀ k, 1 < b k := fun k ↦ (nextOf k).base_gt1
  let owner : ℕ → 𝒜 := fun k ↦ (state k).anc (nextOf k).a0
  have h_all_owned : ∀ A : 𝒜, ∃ k : ℕ, owner k = A := fun A ↦ by
    by_contra hnone; push Not at hnone
    have hseq : ∀ k : ℕ, ∃ B : (state k).col, (state k).anc B = A := fun k ↦ by
      induction k with
      | zero => exact ⟨A, rfl⟩
      | succ k ih =>
        obtain ⟨B, hB⟩ := ih
        obtain ⟨B', hB'⟩ := (nextOf k).other_lift B (fun heq ↦ hnone k (by rw [← hB, heq]))
        exact ⟨B', hB'.trans hB⟩
    let Bseq : (k : ℕ) → (state k).col := fun k ↦ Classical.choose (hseq k)
    have hB_anc : ∀ k, (state k).anc (Bseq k) = A := fun k ↦ Classical.choose_spec (hseq k)
    have hB_next : ∀ k, (Bseq (k + 1)).1 = { q : ℕ | q * b k ∈ (Bseq k).1 } := fun k ↦ by
      obtain ⟨Bprev, hBp_anc, hBp_eq⟩ := (nextOf k).next_char (Bseq (k + 1))
      have heq_B := (state k).anc_inj (hBp_anc.symm.trans ((hB_anc (k + 1)).trans (hB_anc k).symm))
      simpa [heq_B] using hBp_eq
    let m : ℕ → ℕ := fun k ↦ sInf ((Bseq k).1 \ {0})
    have hm_mem : ∀ k, m k ∈ (Bseq k).1 \ {0} := fun k ↦ Nat.sInf_mem (by
      obtain ⟨x, hx, hx0⟩ := (state k).isAdd.1.exists_ne_zero (Bseq k).2
      exact ⟨x, hx, by simpa using hx0⟩)
    have hm_drop : ∀ k, m (k + 1) + 1 ≤ m k := fun k ↦ by
      have hm_pos : 0 < m k := Nat.pos_of_ne_zero (by simpa using (hm_mem k).2)
      have hBne : Bseq k ≠ (nextOf k).a0 := fun heq ↦ hnone k (by rw [← hB_anc k, heq])
      obtain ⟨q, hq⟩ := (nextOf k).div_mem (Bseq k).1 (Bseq k).2
        (fun h ↦ hBne (Subtype.ext h)) (m k) (hm_mem k).1
      have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ hm_pos.ne' (by rw [hq, hq0, mul_zero])
      have hq_mem : q ∈ (Bseq (k + 1)).1 \ {0} := by
        rw [hB_next k]
        refine ⟨?_, by simpa using hq_pos.ne'⟩
        dsimp only [Set.mem_ofPred_eq]
        rw [mul_comm q (b k), ← hq]; exact (hm_mem k).1
      have hm_le_q : m (k + 1) ≤ q := Nat.sInf_le hq_mem
      have hbk2 : 2 ≤ b k := hb k; nlinarith
    have hm_bound : ∀ k, m k + k ≤ m 0 := fun k ↦ by
      induction k with
      | zero => omega
      | succ k ih => have := hm_drop k; omega
    have := hm_bound (m 0 + 1); omega
  let fiberBefore : ℕ → Set ℕ → Set (Set ℕ) := fun k A ↦
    britishSet b '' { i : ℕ | i < k ∧ (owner i).1 = A }
  let S : ℕ → Set ℕ → Set ℕ := fun k A ↦ Set.sumset (fiberBefore k A)
  have hS_step_ne : ∀ k A, (owner k).1 ≠ A → S (k + 1) A = S k A := fun k A hne ↦ by
    have hfib : fiberBefore (k + 1) A = fiberBefore k A := by
      ext C; simp only [fiberBefore, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨fun ⟨i, ⟨hik, hiA⟩, hiC⟩ ↦ ⟨i, ⟨(Nat.lt_succ_iff_lt_or_eq.mp hik).resolve_right
          (fun heq ↦ hne (heq ▸ hiA)), hiA⟩, hiC⟩,
        fun ⟨i, ⟨hik, hiA⟩, hiC⟩ ↦ ⟨i, ⟨Nat.lt_succ_of_lt hik, hiA⟩, hiC⟩⟩
    simp [S, hfib]
  have hS_step_eq : ∀ k, S (k + 1) (owner k).1 =
      { x : ℕ | ∃ r < b k, ∃ s ∈ S k (owner k).1, britishRadixProd b k * r + s = x } := fun k ↦ by
    have hfib : fiberBefore (k + 1) (owner k).1 =
        insert (britishSet b k) (fiberBefore k (owner k).1) := by
      ext C; simp only [fiberBefore, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨fun ⟨i, ⟨hik, hiA⟩, hiC⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | rfl
        · exact Or.inr ⟨i, ⟨hlt, hiA⟩, hiC⟩
        · exact Or.inl hiC.symm
      · rcases h with rfl | ⟨i, ⟨hik, hiA⟩, hiC⟩
        · exact ⟨k, ⟨Nat.lt_succ_self k, rfl⟩, rfl⟩
        · exact ⟨i, ⟨Nat.lt_succ_of_lt hik, hiA⟩, hiC⟩
    have hnot : britishSet b k ∉ fiberBefore k (owner k).1 := by
      rintro ⟨i, ⟨hik, _⟩, heq⟩; have := britishSet_injective hb heq; omega
    simp only [S, hfib]
    rw [Set.sumset_insert_of_notMem (zero_mem_britishSet hb k)
      (by rintro C ⟨i, _, rfl⟩; exact zero_mem_britishSet hb i) hnot]
    ext x; simp only [Set.mem_ofPred_eq, mem_britishSet_iff]
    refine ⟨fun ⟨_, ⟨r, hr, rfl⟩, s, hs, hsum⟩ ↦ ⟨r, hr, s, hs, hsum⟩,
      fun ⟨r, hr, s, hs, hsum⟩ ↦ ⟨britishRadixProd b k * r, ⟨r, hr, rfl⟩, s, hs, hsum⟩⟩
  have hinv : ∀ k : ℕ,
      (∀ A : 𝒜, S k A.1 ⊆ Set.Iio (britishRadixProd b k)) ∧
      (∀ B : (state k).col, ((state k).anc B).1 =
        { x : ℕ | ∃ q ∈ B.1, ∃ s ∈ S k ((state k).anc B).1, q * britishRadixProd b k + s = x }) ∧
      (∀ A : 𝒜, A ∉ Set.range (state k).anc → A.1 = S k A.1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun A x hx ↦ ?_, fun B ↦ ?_, fun A hnot ↦ (hnot ⟨A, rfl⟩).elim⟩
      · have hfib0 : fiberBefore 0 A.1 = ∅ := by ext C; simp [fiberBefore]
        simp only [S, hfib0, Set.sumset_empty, Set.mem_singleton_iff] at hx
        rw [hx, britishRadixProd_zero]; exact Set.mem_Iio.mpr one_pos
      · have hfib0 : fiberBefore 0 ((state 0).anc B).1 = ∅ := by ext C; simp [fiberBefore]
        ext x; simp only [S, hfib0, Set.sumset_empty, Set.mem_singleton_iff, britishRadixProd_zero,
          mul_one, Set.mem_ofPred_eq]
        exact ⟨fun hx ↦ ⟨x, hx, 0, rfl, add_zero x⟩,
          fun ⟨_, hq, _, hs, hqs⟩ ↦ by rw [← hqs, hs, add_zero]; exact hq⟩
    | succ k ih =>
      obtain ⟨ih_lt, ih_in, ih_out⟩ := ih
      refine ⟨fun A x hx ↦ ?_, fun B' ↦ ?_, fun A hnot ↦ ?_⟩
      · by_cases hA : (owner k).1 = A.1
        · rw [← hA, hS_step_eq k] at hx; rcases hx with ⟨r, hr, s, hs, rfl⟩
          have hs_lt : s < britishRadixProd b k := Set.mem_Iio.mp (ih_lt (owner k) hs)
          rw [Set.mem_Iio, britishRadixProd_succ]
          have hmul := Nat.mul_le_mul_left (britishRadixProd b k) hr; linarith
        · rw [hS_step_ne k A.1 hA] at hx
          have hx_lt : x < britishRadixProd b k := ih_lt A hx
          rw [Set.mem_Iio, britishRadixProd_succ]
          have hbk := hb k; have hpos := britishRadixProd_pos hb k; nlinarith
      · obtain ⟨B, hBA, hB'⟩ := (nextOf k).next_char B'
        have hanc_eq : (state (k + 1)).anc B' = (state k).anc B := hBA
        rw [hanc_eq]
        by_cases hBa0 : B = (nextOf k).a0
        · have hB_in := ih_in B
          have hown : (state k).anc B = owner k := by rw [hBa0]
          rw [hown] at hB_in ⊢
          have hB'_a0 : B'.1 = { q : ℕ | q * b k ∈ (nextOf k).a0.1 } := by rw [hB', hBa0]
          have hb_pos : 0 < b k := Nat.zero_lt_of_lt (hb k)
          ext x; rw [hS_step_eq k]; nth_rw 1 [hB_in]; simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨y, hy, s, hs, rfl⟩
            have hy_a0 : y ∈ (nextOf k).a0.1 := hBa0 ▸ hy
            rw [(nextOf k).a0_char] at hy_a0
            have hdiv_mod := Nat.div_add_mod y (b k)
            refine ⟨y / b k, ?_, britishRadixProd b k * (y % b k) + s,
              ⟨y % b k, Nat.mod_lt y hb_pos, s, hs, rfl⟩, ?_⟩
            · rw [hB'_a0]; exact hy_a0
            · rw [britishRadixProd_succ]
              calc (y / b k) * (britishRadixProd b k * b k) +
                    (britishRadixProd b k * (y % b k) + s)
                  = (b k * (y / b k) + y % b k) * britishRadixProd b k + s := by ring
                _ = y * britishRadixProd b k + s := by rw [hdiv_mod]
          · rintro ⟨q, hq, t, ⟨r, hr, s, hs, rfl⟩, rfl⟩
            have hqb : q * b k ∈ B.1 := by
              rw [hB'_a0] at hq
              exact hBa0.symm ▸ hq
            have hqbr : q * b k + r ∈ B.1 := by
              rw [hBa0, (nextOf k).a0_char]
              change ((q * b k + r) / b k) * b k ∈ (nextOf k).a0.1
              have hdiv_eq : (q * b k + r) / b k = q := by
                rw [Nat.add_div hb_pos, Nat.mul_div_left q hb_pos,
                  Nat.mul_mod_left, zero_add, Nat.div_eq_of_lt hr]
                split_ifs with hcond
                · exfalso; have hlt := Nat.mod_lt r hb_pos; omega
                · omega
              rw [hdiv_eq]; exact hBa0 ▸ hqb
            refine ⟨q * b k + r, hqbr, s, hs, ?_⟩; rw [britishRadixProd_succ]; ring
        · have hne_own : (owner k).1 ≠ ((state k).anc B).1 := fun h ↦
            hBa0 ((state k).anc_inj (Subtype.ext h.symm))
          rw [hS_step_ne k _ hne_own]; ext x; nth_rw 1 [ih_in B]; simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨y, hy, s, hs, rfl⟩
            obtain ⟨q, hqy⟩ := (nextOf k).div_mem B.1 B.2 (fun h ↦ hBa0 (Subtype.ext h)) y hy
            refine ⟨q, hB'.symm ▸ (show q * b k ∈ B.1 by rw [mul_comm q (b k), ← hqy]; exact hy),
              s, hs, by rw [britishRadixProd_succ, hqy]; ring⟩
          · rintro ⟨q, hq, s, hs, rfl⟩
            have hq_mem : q * (nextOf k).base ∈ B.1 := by rw [hB'] at hq; exact hq
            refine ⟨q * b k, hq_mem, s, hs, by rw [britishRadixProd_succ]; ring⟩
      · by_cases h_in_k : A ∈ Set.range (state k).anc
        · rcases h_in_k with ⟨B, rfl⟩
          have hBa0 : B = (nextOf k).a0 := by
            by_contra hne; obtain ⟨B', hB'⟩ := (nextOf k).other_lift B hne; exact hnot ⟨B', hB'⟩
          subst hBa0
          have hzero_only : { q : ℕ | q * b k ∈ (nextOf k).a0.1 } = {0} := by
            by_contra hne0
            obtain ⟨B', hB'⟩ := (nextOf k).a0_lift_iff.mpr hne0; exact hnot ⟨B', hB'⟩
          have hb_pos : 0 < b k := Nat.zero_lt_of_lt (hb k)
          have ha0_eq : (nextOf k).a0.1 = Set.Iio (b k) := by
            ext n; refine ⟨fun hn ↦ ?_, fun hn ↦ (nextOf k).iio_sub hn⟩
            rw [(nextOf k).a0_char] at hn
            have hdiv0 : n / b k ∈ ({0} : Set ℕ) := hzero_only ▸ hn
            rw [Set.mem_singleton_iff] at hdiv0
            exact Set.mem_Iio.mpr ((Nat.div_eq_zero_iff_lt hb_pos).mp hdiv0)
          have h_in_a0 : ((state k).anc (nextOf k).a0).1 =
              { x : ℕ | ∃ q ∈ (nextOf k).a0.1,
                ∃ s ∈ S k ((state k).anc (nextOf k).a0).1,
                q * britishRadixProd b k + s = x } := ih_in (nextOf k).a0
          rw [hS_step_eq k]; ext x; simp only [Set.mem_ofPred_eq]
          nth_rw 1 [h_in_a0, ha0_eq]; simp only [Set.mem_ofPred_eq, Set.mem_Iio]
          exact ⟨fun ⟨r, hr, s, hs, hsum⟩ ↦ ⟨r, hr, s, hs, by rw [mul_comm]; exact hsum⟩,
            fun ⟨r, hr, s, hs, hsum⟩ ↦ ⟨r, hr, s, hs, by rw [mul_comm]; exact hsum⟩⟩
        · have hne_own : (owner k).1 ≠ A.1 := fun h ↦ h_in_k ⟨(nextOf k).a0, Subtype.ext h⟩
          rw [hS_step_ne k A.1 hne_own]; exact ih_out A h_in_k
  let 𝒞 : Set (Set ℕ) := Set.range (britishSet b)
  refine ⟨𝒞, ⟨b, hb, rfl⟩, ?_⟩
  let f : 𝒞 → Set ℕ := fun C ↦ (owner (Classical.choose C.2)).1
  refine ⟨f, ?_, fun A hA ↦ ?_⟩
  · ext A; simp only [Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨C, ⟨k, rfl⟩, rfl⟩; exact (owner (Classical.choose (⟨k, rfl⟩ : britishSet b k ∈ 𝒞))).2
    · intro hA; obtain ⟨k, hk⟩ := h_all_owned ⟨A, hA⟩
      have hC : britishSet b k ∈ 𝒞 := ⟨k, rfl⟩
      have hidx := britishSet_injective hb (Classical.choose_spec hC)
      exact ⟨britishSet b k, hC, by change (owner (Classical.choose hC)).1 = A; rw [hidx, hk]⟩
  · have hfib : { C : Set ℕ | ∃ hC : C ∈ 𝒞, f ⟨C, hC⟩ = A } =
        britishSet b '' { i : ℕ | (owner i).1 = A } := by
      ext C; simp only [Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨fun ⟨hC, hfc⟩ ↦ ⟨Classical.choose hC, hfc, Classical.choose_spec hC⟩,
        fun ⟨i, hiA, hiC⟩ ↦ ?_⟩
      subst hiC
      have hC : britishSet b i ∈ 𝒞 := ⟨i, rfl⟩
      have hidx := britishSet_injective hb (Classical.choose_spec hC)
      refine ⟨hC, ?_⟩
      change (owner (Classical.choose hC)).1 = A
      rw [hidx]; exact hiA
    rw [hfib]; ext x; simp only [Set.mem_sumset_iff]
    constructor
    · intro hx
      let k := x + 1
      have hxk := lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_of_lt (lt_britishRadixProd hb k))
      have hxS : x ∈ S k A := by
        by_cases hk : (⟨A, hA⟩ : 𝒜) ∈ Set.range (state k).anc
        · rcases hk with ⟨B, hB⟩
          have hmem := (hinv k).2.1 B; rw [hB] at hmem
          have hx_in : x ∈ ((⟨A, hA⟩ : 𝒜)).1 := hx; rw [hmem] at hx_in
          rcases hx_in with ⟨q, _, s, hs, hqs⟩
          rcases eq_or_ne q 0 with rfl | hq0
          · simpa [← hqs] using hs
          · have hge := Nat.le_mul_of_pos_left (britishRadixProd b k) (Nat.pos_of_ne_zero hq0)
            omega
        · rw [← (hinv k).2.2 ⟨A, hA⟩ hk]; exact hx
      exact Set.sumset_mono (by rintro C ⟨i, ⟨_, hiA⟩, rfl⟩; exact ⟨i, hiA, rfl⟩)
        (by rintro C ⟨i, _, rfl⟩; exact zero_mem_britishSet hb i) hxS
    · rintro ⟨g, hg, rfl⟩
      have h_idx : ∀ C : britishSet b '' { i : ℕ | (owner i).1 = A },
          ∃ i : ℕ, (owner i).1 = A ∧ britishSet b i = C.1 := fun C ↦ C.2
      let k := 1 + g.support.sup fun C ↦ Classical.choose (h_idx C)
      have hk : ∀ C ∈ g.support, (C : Set ℕ) ∈ fiberBefore k A := fun C hC ↦
        ⟨Classical.choose (h_idx C),
          ⟨Nat.lt_of_le_of_lt (Finset.le_sup (f := fun C ↦ Classical.choose (h_idx C)) hC)
            (by omega), (Classical.choose_spec (h_idx C)).1⟩,
          (Classical.choose_spec (h_idx C)).2⟩
      let inc := subEmb (by rintro C ⟨i, ⟨_, hiA⟩, rfl⟩; exact ⟨i, hiA, rfl⟩ :
        fiberBefore k A ⊆ britishSet b '' { i : ℕ | (owner i).1 = A })
      let g' : fiberBefore k A →₀ ℕ := g.comapDomain inc inc.injective.injOn
      have hsum_eq : g'.sum (fun _ y ↦ y) = g.sum (fun _ y ↦ y) := by
        rw [← Finsupp.sum_embDomain (f := inc) (g := fun _ y ↦ y), Finsupp.embDomain_comapDomain]
        intro C hC; exact ⟨⟨C.1, hk C (Finset.mem_coe.mp hC)⟩, rfl⟩
      have hxS : g.sum (fun _ y ↦ y) ∈ S k A := ⟨g', fun C ↦ hg (inc C), hsum_eq⟩
      by_cases hin : (⟨A, hA⟩ : 𝒜) ∈ Set.range (state k).anc
      · rcases hin with ⟨B, hB⟩
        have hmem := (hinv k).2.1 B; rw [hB] at hmem
        change g.sum (fun _ y ↦ y) ∈ ((⟨A, hA⟩ : 𝒜)).1; rw [hmem]
        exact ⟨0, (state k).isAdd.1.zero_mem B.2, g.sum (fun _ y ↦ y), hxS, by ring⟩
      · change g.sum (fun _ y ↦ y) ∈ ((⟨A, hA⟩ : 𝒜)).1
        rw [(hinv k).2.2 ⟨A, hA⟩ hin]; exact hxS

end DeBruijn

/-! ### 6. Sharpness: partition contractions strictly extend single-subset contractions -/

section Sharpness

/-- Numbers whose base-`4` digits all lie in `{0, 1}`. -/
def evenQuadSet : Set ℕ := { n : ℕ | ∀ k : ℕ, (n / 4 ^ k) % 4 < 2 }

/-- `2 * evenQuadSet`: numbers whose base-`4` digits all lie in `{0, 2}`. -/
def oddQuadSet : Set ℕ := (fun n ↦ 2 * n) '' evenQuadSet

/-- Zero belongs to `evenQuadSet`. -/
@[simp]
theorem zero_mem_evenQuadSet : 0 ∈ evenQuadSet := fun _ ↦ by simp

/-- One belongs to `evenQuadSet`. -/
theorem one_mem_evenQuadSet : 1 ∈ evenQuadSet := fun k ↦ by
  cases k with
  | zero => simp
  | succ k => simp [Nat.div_eq_of_lt (one_lt_pow₀ (by omega : 1 < 4) (Nat.succ_ne_zero k))]

/-- Zero belongs to `oddQuadSet`. -/
@[simp]
theorem zero_mem_oddQuadSet : 0 ∈ oddQuadSet := ⟨0, zero_mem_evenQuadSet, mul_zero 2⟩

/-- Two belongs to `oddQuadSet`. -/
theorem two_mem_oddQuadSet : 2 ∈ oddQuadSet := ⟨1, one_mem_evenQuadSet, rfl⟩

private lemma mem_evenQuadSet_iff {n : ℕ} :
    n ∈ evenQuadSet ↔ n % 4 < 2 ∧ n / 4 ∈ evenQuadSet := by
  constructor
  · intro hn; refine ⟨by simpa using hn 0, fun k ↦ ?_⟩
    rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hn (k + 1)
  · rintro ⟨h0, hdiv⟩ k; cases k with
    | zero => simpa using h0
    | succ k => rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact hdiv k

/-- `evenQuadSet` is infinite. -/
theorem evenQuadSet_infinite : evenQuadSet.Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro n
  refine ⟨4 ^ n, fun k ↦ ?_, Nat.lt_pow_self (by omega)⟩
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · have hpow : 4 ^ n / 4 ^ k = 4 ^ (n - k) := by
      rw [← Nat.pow_sub_mul_pow 4 hlt.le, Nat.mul_div_left _ (pow_pos (by omega : 0 < 4) k)]
    rw [hpow, Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 4 (Nat.sub_ne_zero_of_lt hlt))]; omega
  · simp [Nat.div_self (pow_pos (by omega : 0 < 4) k)]
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) hgt)]; omega

/-- `oddQuadSet` is infinite. -/
theorem oddQuadSet_infinite : oddQuadSet.Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro n
  obtain ⟨m, hm, hmn⟩ := (Set.infinite_iff_exists_gt.mp evenQuadSet_infinite) n
  exact ⟨2 * m, ⟨m, hm, rfl⟩, by omega⟩

private lemma evenQuadSet_ne_oddQuadSet : evenQuadSet ≠ oddQuadSet := by
  intro h; have h1 : 1 ∈ oddQuadSet := h ▸ one_mem_evenQuadSet
  rw [oddQuadSet] at h1; rcases h1 with ⟨n, _, hn⟩; dsimp only at hn; omega

/-- The two-set collection `{evenQuadSet, oddQuadSet}` is an additive system for `ℕ`. -/
theorem isAdditiveSystem_evenQuadSet_oddQuadSet :
    Set.IsAdditiveSystem {evenQuadSet, oddQuadSet} := by
  have hne := evenQuadSet_ne_oddQuadSet
  refine ⟨⟨Set.countable_insert.mpr (Set.countable_singleton _), fun A hA ↦ ?_⟩, ?_, ?_⟩
  · rcases hA with rfl | hA
    · exact ⟨zero_mem_evenQuadSet, 1, one_mem_evenQuadSet, one_ne_zero⟩
    · rw [Set.mem_singleton_iff] at hA; subst hA
      exact ⟨zero_mem_oddQuadSet, 2, two_mem_oddQuadSet, by omega⟩
  · rw [Set.isDirectSumset_pair_iff hne]
    suffices huniq : ∀ m a₁ n₁ a₂ n₂, a₁ ∈ evenQuadSet → n₁ ∈ evenQuadSet →
        a₂ ∈ evenQuadSet → n₂ ∈ evenQuadSet → a₁ + 2 * n₁ = m → a₂ + 2 * n₂ = m →
        a₁ = a₂ ∧ 2 * n₁ = 2 * n₂ from
      fun a₁ ha₁ b₁ ⟨n₁, hn₁, hb₁⟩ a₂ ha₂ b₂ ⟨n₂, hn₂, hb₂⟩ heq ↦ by
        subst hb₁; subst hb₂
        exact huniq (a₁ + 2 * n₁) a₁ n₁ a₂ n₂ ha₁ hn₁ ha₂ hn₂ rfl heq.symm
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      rintro a₁ n₁ a₂ n₂ ha₁ hn₁ ha₂ hn₂ h1 h2
      rcases eq_or_ne m 0 with rfl | hm0
      · omega
      · obtain ⟨ha₁_m, ha₁_d⟩ := mem_evenQuadSet_iff.mp ha₁
        obtain ⟨hn₁_m, hn₁_d⟩ := mem_evenQuadSet_iff.mp hn₁
        obtain ⟨ha₂_m, ha₂_d⟩ := mem_evenQuadSet_iff.mp ha₂
        obtain ⟨hn₂_m, hn₂_d⟩ := mem_evenQuadSet_iff.mp hn₂
        have ha1 := Nat.div_add_mod a₁ 4; have hn1 := Nat.div_add_mod n₁ 4
        have ha2 := Nat.div_add_mod a₂ 4; have hn2 := Nat.div_add_mod n₂ 4
        have hm_dm := Nat.div_add_mod m 4; have hm_mlt := Nat.mod_lt m (by omega : 0 < 4)
        have hdiv_lt : m / 4 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by omega)
        obtain ⟨hda, hdb⟩ := ih (m / 4) hdiv_lt (a₁ / 4) (n₁ / 4) (a₂ / 4) (n₂ / 4)
          ha₁_d hn₁_d ha₂_d hn₂_d (by omega) (by omega)
        omega
  · rw [Set.sumset_pair hne]; ext m; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · exact ⟨0, zero_mem_evenQuadSet, 0, zero_mem_oddQuadSet, rfl⟩
      · have hdiv_lt : m / 4 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by omega)
        obtain ⟨a', ha', _, ⟨n', hn', rfl⟩, hsum⟩ := ih (m / 4) hdiv_lt
        dsimp only at hsum
        have ha_div : (4 * a' + m % 2) / 4 = a' := by omega
        have hn_div : (4 * n' + (m % 4) / 2) / 4 = n' := by omega
        have ha_mem : (4 * a' + m % 2) / 4 ∈ evenQuadSet := by rw [ha_div]; exact ha'
        have hn_mem : (4 * n' + (m % 4) / 2) / 4 ∈ evenQuadSet := by rw [hn_div]; exact hn'
        refine ⟨4 * a' + m % 2, mem_evenQuadSet_iff.mpr ⟨by omega, ha_mem⟩,
          2 * (4 * n' + (m % 4) / 2), ⟨4 * n' + (m % 4) / 2,
          mem_evenQuadSet_iff.mpr ⟨by omega, hn_mem⟩, rfl⟩, ?_⟩
        omega

/-- `{evenQuadSet, oddQuadSet}` is not a single-subset contraction of any British number system. -/
theorem not_exists_contraction_evenQuadSet_oddQuadSet :
    ¬ ∃ 𝒞 ℬ : Set (Set ℕ), IsBritishNumberSystem 𝒞 ∧ ℬ ⊆ 𝒞 ∧
      ({evenQuadSet, oddQuadSet} : Set (Set ℕ)) = Set.contraction 𝒞 ℬ := by
  rintro ⟨𝒞, ℬ, ⟨b, _, rfl⟩, _, heq⟩
  have hfin_C : ∀ C ∈ Set.range (britishSet b), C.Finite := by
    rintro C ⟨i, rfl⟩; exact britishSet_finite b i
  have hE : evenQuadSet ∈ Set.contraction (Set.range (britishSet b)) ℬ := heq ▸ by simp
  have hO : oddQuadSet ∈ Set.contraction (Set.range (britishSet b)) ℬ := heq ▸ by simp
  rcases hE with ⟨hEC, _⟩ | hEs
  · exact evenQuadSet_infinite (hfin_C evenQuadSet hEC)
  · rcases hO with ⟨hOC, _⟩ | hOs
    · exact oddQuadSet_infinite (hfin_C oddQuadSet hOC)
    · exact evenQuadSet_ne_oddQuadSet (hEs.trans hOs.symm)

/-- There exists an additive system for `ℕ` that cannot be obtained as a single-subset contraction
of any British number system. -/
theorem exists_isAdditiveSystem_not_contraction_british :
    ∃ 𝒜 : Set (Set ℕ), Set.IsAdditiveSystem 𝒜 ∧
      ¬ ∃ 𝒞 ℬ : Set (Set ℕ), IsBritishNumberSystem 𝒞 ∧ ℬ ⊆ 𝒞 ∧ 𝒜 = Set.contraction 𝒞 ℬ :=
  ⟨{evenQuadSet, oddQuadSet}, isAdditiveSystem_evenQuadSet_oddQuadSet,
    not_exists_contraction_evenQuadSet_oddQuadSet⟩

end Sharpness

end Nat
