module

public import PaperLib.RepresentationTheory.PadicGroups.SatakeHecke.DoubleCosetDecomposition

/-!
# Weyl Coweight Pairings and Unipotent Orbital Minor Bounds

For a discrete valuation ring `𝒪` with finite residue field of cardinality `q ≥ 2`, fraction field
`F`, and uniformizer `ϖ`, this module defines the half-sum Weyl pairing `weylDoubleSum`, miniscule
and subset-indicator coweights, and unipotent orbital fibers `unipotentOrbitalSet`, and proves the
Cauchy–Binet dominance upper-triangularity bound on Cartan orbital fibers together with the exact
conjugation characterization of the diagonal Cartan orbital fiber under standard Lean axioms.

## Main declarations

* `SphericalHecke.weylDoubleSum`, `SphericalHecke.weylDoubleSum_eq_linear`,
  `SphericalHecke.weylDoubleSum_succ`
* `SphericalHecke.minisculeCoweight`, `SphericalHecke.indicatorCoweight`,
  `SphericalHecke.subsetInversionCount`, `SphericalHecke.subsetCoinversionCount`,
  `SphericalHecke.subsetInversion_add_coinversion`, `SphericalHecke.weylDoubleSum_indicatorCoweight`
* `SphericalHecke.unipotentOrbitalSet`, `SphericalHecke.mem_unipotentOrbitalSet_mk`,
  `SphericalHecke.finite_unipotentOrbitalSet`
* `SphericalHecke.coweightDominates_of_uniformizerDiag_mul_unipotent_mem`,
  `SphericalHecke.uniformizerDiag_mul_unipotent_mem_cartan_iff`
* `SphericalHecke.padicTwo_one_mem_unipotentOrbitalSet`,
  `SphericalHecke.padicThree_one_mem_unipotentOrbitalSet`
-/

@[expose] public section

noncomputable section

open Finset Pointwise

namespace SphericalHecke

/-! ### 1. Weyl Half-Sum Pairing, Miniscule Coweights, and Subset Inversions -/

section WeylAndMiniscule

/-- Half-sum Weyl pairing `τ(μ) = ∑_{i < j} (μ_i - μ_j)` on coweights `μ : Fin n → ℤ`. -/
def weylDoubleSum {n : ℕ} (μ : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (μ i - μ j)

/-- Definitional formula for `weylDoubleSum`. -/
theorem weylDoubleSum_def {n : ℕ} (μ : Fin n → ℤ) :
    weylDoubleSum μ = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (μ i - μ j) :=
  rfl

/-- Cardinality of `{j : Fin n | i < j}` equals `n - 1 - i`. -/
theorem card_filter_gt_fin {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n ↦ i < j)).card = n - 1 - i.val := by
  let f : Fin (n - 1 - i.val) → Fin n := fun k ↦
    ⟨i.val + 1 + k.val, by omega⟩
  have hbij :
      ∀ k ∈ (Finset.univ : Finset (Fin (n - 1 - i.val))),
        f k ∈ Finset.univ.filter (fun j : Fin n ↦ i < j) := by
    intro k _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, f]
    omega
  symm
  rw [← Finset.card_fin (n - 1 - i.val)]
  refine Finset.card_bij (fun k _ ↦ f k) hbij ?_ ?_
  · intro k₁ _ k₂ _ h
    have hv : (f k₁).val = (f k₂).val := congrArg Fin.val h
    dsimp only [f] at hv
    exact Fin.ext (by omega)
  · intro j hj
    have hij : i.val < j.val := Fin.lt_def.mp (Finset.mem_filter.mp hj).2
    have hk_lt : j.val - 1 - i.val < n - 1 - i.val := by omega
    refine ⟨⟨j.val - 1 - i.val, hk_lt⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    dsimp only [f]
    omega

/-- Cardinality of `{i : Fin n | i < j}` equals `j`. -/
theorem card_filter_lt_fin {n : ℕ} (j : Fin n) :
    (Finset.univ.filter (fun i : Fin n ↦ i < j)).card = j.val := by
  let f : Fin j.val → Fin n := fun k ↦ ⟨k.val, Nat.lt_trans k.isLt j.isLt⟩
  symm
  rw [← Finset.card_fin j.val]
  refine Finset.card_bij (fun k _ ↦ f k) ?_ ?_ ?_
  · intro k _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, f]
    exact k.isLt
  · intro k₁ _ k₂ _ h
    exact Fin.ext (by simpa [f] using congrArg Fin.val h)
  · intro i hi
    have hij : i.val < j.val := Fin.lt_def.mp (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.val, hij⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Linear-form representation `τ(μ) = ∑_{i=0}^{n-1} (n - 1 - 2i) μ_i`. -/
theorem weylDoubleSum_eq_linear {n : ℕ} (μ : Fin n → ℤ) :
    weylDoubleSum μ = ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i.val : ℤ)) * μ i := by
  unfold weylDoubleSum
  have hsub :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), (μ i - μ j)) =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), μ i) -
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), μ j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_sub_distrib]
  have hswap :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), μ j) =
        ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i ↦ i < j), μ j := by
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hsub, hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_const, Finset.sum_const, card_filter_gt_fin, card_filter_lt_fin,
    nsmul_eq_mul, nsmul_eq_mul]
  have hi_lt : i.val < n := i.isLt
  have hcast : ((n - 1 - i.val : ℕ) : ℤ) = (n : ℤ) - 1 - (i.val : ℤ) := by omega
  rw [hcast]
  ring

@[scoped simp]
theorem weylDoubleSum_zero (n : ℕ) : weylDoubleSum (0 : Fin n → ℤ) = 0 := by
  simp [weylDoubleSum]

/-- Additivity of `weylDoubleSum` on coweights. -/
theorem weylDoubleSum_add {n : ℕ} (μ ν : Fin n → ℤ) :
    weylDoubleSum (μ + ν) = weylDoubleSum μ + weylDoubleSum ν := by
  rw [weylDoubleSum_eq_linear, weylDoubleSum_eq_linear, weylDoubleSum_eq_linear,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply]
  ring

@[scoped simp]
theorem weylDoubleSum_neg {n : ℕ} (μ : Fin n → ℤ) :
    weylDoubleSum (-μ) = -weylDoubleSum μ := by
  rw [weylDoubleSum_eq_linear, weylDoubleSum_eq_linear, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.neg_apply]
  ring

@[scoped simp]
theorem weylDoubleSum_const {n : ℕ} (m : ℤ) :
    weylDoubleSum (fun _ : Fin n ↦ m) = 0 := by
  simp [weylDoubleSum]

/-- Nonnegativity of `weylDoubleSum` on antitone coweights. -/
theorem weylDoubleSum_nonneg_of_antitone {n : ℕ} {lam : Fin n → ℤ} (hlam : Antitone lam) :
    0 ≤ weylDoubleSum lam := by
  unfold weylDoubleSum
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
  have hij : i ≤ j := (Finset.mem_filter.mp hj).2.le
  have hle : lam j ≤ lam i := hlam hij
  omega

/-- Inductive step peeling off the last coordinate of `weylDoubleSum` on `Fin (m + 1)`. -/
theorem weylDoubleSum_succ {m : ℕ} (lam : Fin (m + 1) → ℤ) :
    weylDoubleSum lam =
      weylDoubleSum (lam ∘ Fin.castSucc) +
        ∑ i : Fin m, (lam i.castSucc - lam (Fin.last m)) := by
  unfold weylDoubleSum
  rw [Fin.sum_univ_castSucc]
  have hlast_empty :
      Finset.univ.filter (fun j : Fin (m + 1) ↦ Fin.last m < j) = ∅ := by
    ext j
    simp [(Fin.le_last j).not_gt]
  rw [hlast_empty, Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last]

/-- The `k`-th miniscule coweight `ω_k = (1, ..., 1, 0, ..., 0)` (`k` ones followed by `n - k`
zeros). -/
def minisculeCoweight (n k : ℕ) : Fin n → ℤ :=
  fun i ↦ if i.val < k then 1 else 0

/-- Definitional formula for `minisculeCoweight`. -/
theorem minisculeCoweight_def (n k : ℕ) :
    minisculeCoweight n k = fun i ↦ if i.val < k then 1 else 0 :=
  rfl

/-- Every miniscule coweight is antitone. -/
theorem antitone_minisculeCoweight (n k : ℕ) : Antitone (minisculeCoweight n k) := by
  intro i j hij
  dsimp only [minisculeCoweight]
  have hij_val : i.val ≤ j.val := Fin.le_iff_val_le_val.mp hij
  by_cases hi : i.val < k
  · by_cases hj : j.val < k
    · simp [hi, hj]
    · simp [hi, hj]
  · have hj : ¬ j.val < k := by omega
    simp [hi, hj]

@[scoped simp]
theorem minisculeCoweight_zero (n : ℕ) : minisculeCoweight n 0 = 0 := by
  funext i
  simp [minisculeCoweight]

/-- At `k = n`, `minisculeCoweight n n` is the constant central coweight `(1, ..., 1)`. -/
theorem minisculeCoweight_self (n : ℕ) : minisculeCoweight n n = fun _ ↦ 1 := by
  funext i
  simp [minisculeCoweight, i.isLt]

/-- Subset indicator coweight `1_S : Fin n → ℤ` of a finite subset `S ⊆ Fin n`. -/
def indicatorCoweight {n : ℕ} (S : Finset (Fin n)) : Fin n → ℤ :=
  fun i ↦ if i ∈ S then 1 else 0

/-- Definitional formula for `indicatorCoweight`. -/
theorem indicatorCoweight_def {n : ℕ} (S : Finset (Fin n)) :
    indicatorCoweight S = fun i ↦ if i ∈ S then 1 else 0 :=
  rfl

/-- Number of ordered inversions `A(S) = |{(i, j) | i < j, i ∈ S, j ∉ S}|`. -/
def subsetInversionCount {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S)).card

/-- Definitional formula for `subsetInversionCount`. -/
theorem subsetInversionCount_def {n : ℕ} (S : Finset (Fin n)) :
    subsetInversionCount S =
      ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S)).card :=
  rfl

/-- Number of ordered coinversions `B(S) = |{(i, j) | i < j, i ∉ S, j ∈ S}|`. -/
def subsetCoinversionCount {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S)).card

/-- Partition identity `A(S) + B(S) = |S| · (n - |S|)`. -/
theorem subsetInversion_add_coinversion {n : ℕ} (S : Finset (Fin n)) :
    subsetInversionCount S + subsetCoinversionCount S = S.card * (n - S.card) := by
  let P : Finset (Fin n × Fin n) := S ×ˢ (Finset.univ \ S)
  have hP_card : P.card = S.card * (n - S.card) := by
    rw [Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin]
  rw [← hP_card]
  have hpart :
      (P.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card +
        (P.filter (fun p : Fin n × Fin n ↦ ¬ p.1 < p.2)).card = P.card :=
    Finset.card_filter_add_card_filter_not (s := P) (fun p : Fin n × Fin n ↦ p.1 < p.2)
  rw [← hpart]
  congr 1
  · apply congrArg Finset.card
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_sdiff,
      true_and, P]
    tauto
  · refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_sdiff,
        true_and, P] at hp ⊢
      exact ⟨⟨hp.2.2, hp.2.1⟩, not_lt_of_gt hp.1⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · rintro ⟨b, a⟩ hba
      simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hba
      have hne : b ≠ a := fun h ↦ hba.1.2 (h ▸ hba.1.1)
      have hab : a < b := lt_of_le_of_ne (not_lt.mp hba.2) hne.symm
      refine ⟨(a, b), ?_, rfl⟩
      simp [hab, hba.1.1, hba.1.2]

/-- Weyl pairing on a subset indicator coweight: `τ(1_S) = A(S) - B(S)`. -/
theorem weylDoubleSum_indicatorCoweight {n : ℕ} (S : Finset (Fin n)) :
    weylDoubleSum (indicatorCoweight S) =
      (subsetInversionCount S : ℤ) - (subsetCoinversionCount S : ℤ) := by
  let U : Finset (Fin n × Fin n) := Finset.univ ×ˢ Finset.univ
  have hlhs :
      weylDoubleSum (indicatorCoweight S) =
        ∑ p ∈ U, if p.1 < p.2 then indicatorCoweight S p.1 - indicatorCoweight S p.2 else 0 := by
    unfold weylDoubleSum
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hlhs]
  have hsplit :
      ∀ p : Fin n × Fin n,
        (if p.1 < p.2 then indicatorCoweight S p.1 - indicatorCoweight S p.2 else 0) =
          (if p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S then (1 : ℤ) else 0) -
            (if p.1 < p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S then (1 : ℤ) else 0) := by
    rintro ⟨i, j⟩
    dsimp only [indicatorCoweight]
    by_cases hij : i < j
    · by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · simp [hij, hi, hj]
        · simp [hij, hi, hj]
      · by_cases hj : j ∈ S
        · simp [hij, hi, hj]
        · simp [hij, hi, hj]
    · simp [hij]
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, U, subsetInversionCount,
    subsetCoinversionCount]

end WeylAndMiniscule

/-! ### 2. Unipotent Orbital Fibers and Upper-Triangular Minor Dominance -/

section OrbitalDominance

/-- Unipotent orbital fiber `𝒪_μ(g) = {q ∈ N_n(F) ⧸ N_n(𝒪) | ϖ^μ · q ∈ K_n g K_n}`. -/
def unipotentOrbitalSet (𝒪 F : Type*) [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (g : GL (Fin n) F) (μ : Fin n → ℤ) :
    Set (unipotentGL F n ⧸ integralUnipotentGL 𝒪 F n) :=
  {q | uniformizerDiag F hϖ μ * (Quotient.out q).1 ∈ glDoubleCoset 𝒪 F g}

/-- Membership of a coset `QuotientGroup.mk u` in `unipotentOrbitalSet` is independent of the
chosen representative `u : unipotentGL F n`. -/
theorem mem_unipotentOrbitalSet_mk {𝒪 F : Type*} [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (g : GL (Fin n) F) (μ : Fin n → ℤ)
    (u : unipotentGL F n) :
    (QuotientGroup.mk u : unipotentGL F n ⧸ integralUnipotentGL 𝒪 F n) ∈
        unipotentOrbitalSet 𝒪 F hϖ g μ ↔
      uniformizerDiag F hϖ μ * u.1 ∈ glDoubleCoset 𝒪 F g := by
  let q : unipotentGL F n ⧸ integralUnipotentGL 𝒪 F n := QuotientGroup.mk u
  have hrel : (Quotient.out q)⁻¹ * u ∈ integralUnipotentGL 𝒪 F n :=
    QuotientGroup.eq.mp (Quotient.out_eq q)
  have hk : ((Quotient.out q).1)⁻¹ * u.1 ∈ integralGL 𝒪 F n := hrel
  change uniformizerDiag F hϖ μ * (Quotient.out q).1 ∈ glDoubleCoset 𝒪 F g ↔
    uniformizerDiag F hϖ μ * u.1 ∈ glDoubleCoset 𝒪 F g
  constructor
  · intro hmem
    obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hmem
    refine DoubleCoset.mem_doubleCoset.mpr
      ⟨k₁, hk₁, k₂ * (((Quotient.out q).1)⁻¹ * u.1), (integralGL 𝒪 F n).mul_mem hk₂ hk, ?_⟩
    calc
      uniformizerDiag F hϖ μ * u.1
        = (uniformizerDiag F hϖ μ * (Quotient.out q).1) * (((Quotient.out q).1)⁻¹ * u.1) := by
          simp [mul_assoc]
      _ = (k₁ * g * k₂) * (((Quotient.out q).1)⁻¹ * u.1) := by rw [heq]
      _ = k₁ * g * (k₂ * (((Quotient.out q).1)⁻¹ * u.1)) := by simp [mul_assoc]
  · intro hmem
    obtain ⟨k₁, hk₁, k₂, hk₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hmem
    have hk_inv : (u.1)⁻¹ * (Quotient.out q).1 ∈ integralGL 𝒪 F n := by
      have hinv : (((Quotient.out q).1)⁻¹ * u.1)⁻¹ ∈ integralGL 𝒪 F n :=
        (integralGL 𝒪 F n).inv_mem hk
      simpa using hinv
    refine DoubleCoset.mem_doubleCoset.mpr
      ⟨k₁, hk₁, k₂ * ((u.1)⁻¹ * (Quotient.out q).1), (integralGL 𝒪 F n).mul_mem hk₂ hk_inv, ?_⟩
    calc
      uniformizerDiag F hϖ μ * (Quotient.out q).1
        = (uniformizerDiag F hϖ μ * u.1) * ((u.1)⁻¹ * (Quotient.out q).1) := by
          simp [mul_assoc]
      _ = (k₁ * g * k₂) * ((u.1)⁻¹ * (Quotient.out q).1) := by rw [heq]
      _ = k₁ * g * (k₂ * ((u.1)⁻¹ * (Quotient.out q).1)) := by simp [mul_assoc]

/-- Every unipotent orbital fiber `𝒪_μ(g)` is finite when the residue field of `𝒪` is finite. -/
theorem finite_unipotentOrbitalSet {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (g : GL (Fin n) F) (μ : Fin n → ℤ) :
    (unipotentOrbitalSet 𝒪 F hϖ g μ).Finite := by
  let S_dc : Set (GL (Fin n) F ⧸ integralGL 𝒪 F n) :=
    {q | ∃ x : GL (Fin n) F, QuotientGroup.mk x = q ∧ x ∈ glDoubleCoset 𝒪 F g}
  have hfin_dc : S_dc.Finite := finite_leftCosets_of_doubleCoset g
  let emb : (unipotentGL F n ⧸ integralUnipotentGL 𝒪 F n) →
      (GL (Fin n) F ⧸ integralGL 𝒪 F n) :=
    fun q ↦ (unipotentFiberEquiv hϖ μ q).1
  have hinj : Function.Injective emb :=
    Subtype.val_injective.comp (unipotentFiberEquiv hϖ μ).injective
  refine Set.Finite.of_finite_image (hfin_dc.subset ?_) hinj.injOn
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  have hu_mem : uniformizerDiag F hϖ μ * u.1 ∈ glDoubleCoset 𝒪 F g :=
    (mem_unipotentOrbitalSet_mk hϖ g μ u).mp hq
  exact ⟨uniformizerDiag F hϖ μ * u.1, rfl, hu_mem⟩

/-- Every upper-unitriangular matrix in `GL_n(F)` has determinant valuation zero. -/
theorem dvrValuation_det_unipotent {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {n : ℕ} {u : GL (Fin n) F} (hu : u ∈ unipotentGL F n) :
    dvrValuation 𝒪 (Matrix.GeneralLinearGroup.det u) = 0 := by
  have hdet1 : Matrix.GeneralLinearGroup.det u = 1 := by
    apply Units.ext
    exact (mem_unipotentGL_iff.mp hu).det_eq_one
  rw [hdet1, dvrValuation_one]

/-- Dominance upper-triangularity: if `ϖ^μ u ∈ K_n ϖ^λ K_n` with `λ` antitone and `u ∈ N_n(F)`,
then `μ ⊴ λ`. -/
theorem coweightDominates_of_uniformizerDiag_mul_unipotent_mem {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} {μ lam : Fin n → ℤ}
    (hlam : Antitone lam) {u : GL (Fin n) F} (hu : u ∈ unipotentGL F n)
    (hmem : uniformizerDiag F hϖ μ * u ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ lam)) :
    CoweightDominates μ lam := by
  obtain ⟨k₁, ⟨L₁, rfl⟩, k₂, ⟨Q₁, rfl⟩, heq⟩ := DoubleCoset.mem_doubleCoset.mp hmem
  have hsum : ∑ i : Fin n, μ i = ∑ i : Fin n, lam i := by
    have hdet :
        dvrValuation 𝒪 (Matrix.GeneralLinearGroup.det (uniformizerDiag F hϖ μ * u)) =
          dvrValuation 𝒪 (Matrix.GeneralLinearGroup.det
            (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁ *
              uniformizerDiag F hϖ lam *
              Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁)) :=
      congrArg (fun g ↦ dvrValuation 𝒪 (Matrix.GeneralLinearGroup.det g)) heq
    rw [map_mul, dvrValuation_mul, dvrValuation_det_uniformizerDiag,
      dvrValuation_det_unipotent hu, add_zero, map_mul, map_mul, dvrValuation_mul,
      dvrValuation_mul, dvrValuation_det_eq_zero_of_mem_integralGL ⟨L₁, rfl⟩,
      dvrValuation_det_eq_zero_of_mem_integralGL ⟨Q₁, rfl⟩,
      dvrValuation_det_uniformizerDiag, zero_add, add_zero] at hdet
    exact hdet
  refine ⟨hsum, fun r hr ↦ ?_⟩
  by_cases hr0 : r = 0
  · subst hr0
    simp
  let w : GL (Fin n) F := u⁻¹
  have hw : w ∈ unipotentGL F n := (unipotentGL F n).inv_mem hu
  obtain ⟨m_w, W_O, hW_O⟩ :=
    exists_pow_uniformizer_smul_integral hϖ (w : Matrix (Fin n) (Fin n) F)
  let M_lam : ℕ := Finset.univ.sup (fun i : Fin n ↦ (lam i).toNat)
  let M_mu : ℕ := Finset.univ.sup (fun i : Fin n ↦ (μ i).toNat)
  let M : ℕ := m_w + max M_lam M_mu
  have hlam_M : ∀ i : Fin n, 0 ≤ -lam i + (M : ℤ) := by
    intro i
    have hle1 : (lam i).toNat ≤ M_lam :=
      Finset.le_sup (f := fun j : Fin n ↦ (lam j).toNat) (Finset.mem_univ i)
    have hle2 : M_lam ≤ max M_lam M_mu := le_max_left M_lam M_mu
    omega
  have hmu_M : ∀ i : Fin n, m_w ≤ (-μ i + (M : ℤ)).toNat ∧ 0 ≤ -μ i + (M : ℤ) := by
    intro i
    have hle1 : (μ i).toNat ≤ M_mu :=
      Finset.le_sup (f := fun j : Fin n ↦ (μ j).toNat) (Finset.mem_univ i)
    have hle2 : M_mu ≤ max M_lam M_mu := le_max_right M_lam M_mu
    omega
  let d : Fin n → ℕ := fun i ↦ (-lam i + (M : ℤ)).toNat
  let e : Fin n → ℕ := fun i ↦ (-μ i + (M : ℤ)).toNat
  have hd_mono : Monotone d := by
    intro i j hij
    have hrev : lam j ≤ lam i := hlam hij
    dsimp only [d]
    omega
  let B_O : Matrix (Fin n) (Fin n) 𝒪 :=
    W_O * Matrix.diagonal (fun i ↦ ϖ ^ (e i - m_w))
  have hB_F :
      B_O.map (algebraMap 𝒪 F) =
        (w : Matrix (Fin n) (Fin n) F) *
          Matrix.diagonal (fun i ↦ (algebraMap 𝒪 F ϖ) ^ e i) := by
    have hdiag_e :
        (Matrix.diagonal fun i ↦ ϖ ^ (e i - m_w)).map (algebraMap 𝒪 F) =
          Matrix.diagonal fun i ↦ (algebraMap 𝒪 F ϖ) ^ (e i - m_w) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab]
    rw [show B_O = W_O * Matrix.diagonal (fun i ↦ ϖ ^ (e i - m_w)) from rfl,
      matrix_map_mul, ← hW_O, hdiag_e]
    ext x y
    simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, map_pow]
    rw [mul_assoc, mul_left_comm, ← pow_add, Nat.add_sub_of_le (hmu_M y).1]
  have hB_map :
      B_O.map (algebraMap 𝒪 F) =
        ((Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁⁻¹ *
          uniformizerDiag F hϖ (fun i ↦ (d i : ℤ)) *
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁⁻¹ : GL (Fin n) F) :
          Matrix (Fin n) (Fin n) F) := by
    have hinv_eq : w * uniformizerDiag F hϖ (-μ) =
        Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁⁻¹ *
          uniformizerDiag F hϖ (-lam) *
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁⁻¹ := by
      have hinv := congrArg Inv.inv heq
      rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, ← map_inv, ← map_inv,
        uniformizerDiag_neg, uniformizerDiag_neg] at hinv
      simpa [w, mul_assoc] using hinv
    have hshift := congrArg (fun g ↦ g * uniformizerDiag F hϖ (fun _ ↦ (M : ℤ))) hinv_eq
    have hcomm := uniformizerDiag_const_mul_comm F hϖ (M : ℤ)
      (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁⁻¹)
    have hd_eq : -lam + (fun _ ↦ (M : ℤ)) = fun i ↦ (d i : ℤ) := by
      funext i
      exact (Int.toNat_of_nonneg (hlam_M i)).symm
    have hrhs_shift :
        Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁⁻¹ *
          uniformizerDiag F hϖ (-lam) *
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁⁻¹ *
          uniformizerDiag F hϖ (fun _ ↦ (M : ℤ)) =
        Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁⁻¹ *
          uniformizerDiag F hϖ (fun i ↦ (d i : ℤ)) *
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁⁻¹ := by
      simp only [mul_assoc]
      rw [← hcomm, ← mul_assoc (uniformizerDiag F hϖ (-lam)), ← uniformizerDiag_add, hd_eq]
    have hlhs_shift :
        w * uniformizerDiag F hϖ (-μ) * uniformizerDiag F hϖ (fun _ ↦ (M : ℤ)) =
          w * uniformizerDiag F hϖ (fun i ↦ (e i : ℤ)) := by
      rw [mul_assoc, ← uniformizerDiag_add]
      exact congrArg (fun g ↦ w * uniformizerDiag F hϖ g)
        (funext fun i ↦ (Int.toNat_of_nonneg (hmu_M i).2).symm)
    have hshift_clean :
        w * uniformizerDiag F hϖ (fun i ↦ (e i : ℤ)) =
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁⁻¹ *
            uniformizerDiag F hϖ (fun i ↦ (d i : ℤ)) *
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁⁻¹ :=
      hlhs_shift.symm.trans (hshift.trans hrhs_shift)
    rw [hB_F, ← congrArg Units.val hshift_clean, Units.val_mul, uniformizerDiag_def,
      TauCeti.diagGL_coe]
    congr 2
  have hmat_O :
      (Q₁ : Matrix (Fin n) (Fin n) 𝒪) * B_O * (L₁ : Matrix (Fin n) (Fin n) 𝒪) =
        Matrix.diagonal (fun i ↦ ϖ ^ d i) := by
    apply Matrix.map_injective (f := algebraMap 𝒪 F) (IsFractionRing.injective 𝒪 F)
    dsimp only
    rw [matrix_map_mul, matrix_map_mul, hB_map]
    have hcancel :
        Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁ *
          (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁⁻¹ *
            uniformizerDiag F hϖ (fun i ↦ (d i : ℤ)) *
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁⁻¹) *
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁ =
        uniformizerDiag F hϖ (fun i ↦ (d i : ℤ)) := by
      rw [map_inv, map_inv]
      simp [mul_assoc]
    have hval := congrArg Units.val hcancel
    rw [Units.val_mul, Units.val_mul, uniformizerDiag_def, TauCeti.diagGL_coe] at hval
    ext i j
    have hij := congrFun (congrFun hval i) j
    change ((Q₁ : Matrix (Fin n) (Fin n) 𝒪).map (algebraMap 𝒪 F) *
        ((Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁⁻¹ *
          uniformizerDiag F hϖ (fun i ↦ (d i : ℤ)) *
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁⁻¹ : GL (Fin n) F) :
          Matrix (Fin n) (Fin n) F) *
        (L₁ : Matrix (Fin n) (Fin n) 𝒪).map (algebraMap 𝒪 F)) i j =
      (Matrix.diagonal fun i ↦ ϖ ^ d i).map (algebraMap 𝒪 F) i j
    have hij' :
        ((Q₁ : Matrix (Fin n) (Fin n) 𝒪).map (algebraMap 𝒪 F) *
          ((Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁⁻¹ *
            uniformizerDiag F hϖ (fun i ↦ (d i : ℤ)) *
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁⁻¹ : GL (Fin n) F) :
            Matrix (Fin n) (Fin n) F) *
          (L₁ : Matrix (Fin n) (Fin n) 𝒪).map (algebraMap 𝒪 F)) i j =
        Matrix.diagonal (fun a ↦ ((uniformizerUnit F hϖ ^ (d a : ℤ) : Fˣ) : F)) i j := hij
    rw [hij']
    by_cases heq_ij : i = j
    · subst heq_ij
      simp [val_uniformizerUnit]
    · simp [heq_ij]
  have hdet_sub :
      (B_O.submatrix (Fin.castLE hr) (Fin.castLE hr)).det =
        ∏ j : Fin r, ϖ ^ e (Fin.castLE hr j) := by
    apply IsFractionRing.injective 𝒪 F
    rw [RingHom.map_det]
    have hsub_ut :
        (((algebraMap 𝒪 F).mapMatrix
          (B_O.submatrix (Fin.castLE hr) (Fin.castLE hr)))).IsUpperTriangular := by
      intro a b hab
      change b < a at hab
      have hab_n : Fin.castLE hr b < Fin.castLE hr a := by simpa using hab
      have hw0 : (w : Matrix (Fin n) (Fin n) F) (Fin.castLE hr a) (Fin.castLE hr b) = 0 :=
        (mem_unipotentGL_iff.mp hw).isUpperTriangular hab_n
      have h0 : (B_O.map (algebraMap 𝒪 F)) (Fin.castLE hr a) (Fin.castLE hr b) = 0 := by
        rw [hB_F, Matrix.mul_diagonal, hw0, zero_mul]
      simpa [Matrix.map_apply] using h0
    rw [Matrix.BlockTriangular.det_eq_prod_diag hsub_ut Function.injective_id, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hw_diag : (w : Matrix (Fin n) (Fin n) F) (Fin.castLE hr j) (Fin.castLE hr j) = 1 :=
      (mem_unipotentGL_iff.mp hw).apply_diag (Fin.castLE hr j)
    have h_em : m_w + (e (Fin.castLE hr j) - m_w) = e (Fin.castLE hr j) :=
      Nat.add_sub_of_le (hmu_M (Fin.castLE hr j)).1
    have hW_jj : algebraMap 𝒪 F (W_O (Fin.castLE hr j) (Fin.castLE hr j)) =
        algebraMap 𝒪 F (ϖ ^ m_w) := by
      have h1 := congrFun (congrFun hW_O (Fin.castLE hr j)) (Fin.castLE hr j)
      simpa [hw_diag] using h1.symm
    have hB_jj : B_O (Fin.castLE hr j) (Fin.castLE hr j) =
        W_O (Fin.castLE hr j) (Fin.castLE hr j) * ϖ ^ (e (Fin.castLE hr j) - m_w) := by
      simp [B_O, Matrix.mul_diagonal]
    change algebraMap 𝒪 F (B_O (Fin.castLE hr j) (Fin.castLE hr j)) =
      algebraMap 𝒪 F (ϖ ^ e (Fin.castLE hr j))
    rw [hB_jj, map_mul, hW_jj, ← map_mul, ← pow_add, h_em]
  have hdvd_d : ∀ ⦃i j : Fin n⦄, i ≤ j → (ϖ ^ d i : 𝒪) ∣ ϖ ^ d j :=
    fun _ _ hij ↦ pow_dvd_pow ϖ (hd_mono hij)
  have hv_nonneg : ∀ x : 𝒪, 0 ≤ IsDiscreteValuationRing.addVal 𝒪 x :=
    fun _ ↦ bot_le
  have hle_val :=
    Matrix.prefixSum_le_valuation_det_submatrix_of_mul_mul_eq_diagonal
      hv_nonneg (gl_isUnit_det Q₁) (gl_isUnit_det L₁) hdvd_d hmat_O hr (Fin.castLE hr)
      (Fin.castLE hr)
  rw [hdet_sub] at hle_val
  have hv_rhs :
      IsDiscreteValuationRing.addVal 𝒪 (∏ j : Fin r, ϖ ^ e (Fin.castLE hr j)) =
        ((∑ j : Fin r, e (Fin.castLE hr j) : ℕ) : ℕ∞) := by
    have hmap : ∀ s : Finset (Fin r),
        IsDiscreteValuationRing.addVal 𝒪 (∏ j ∈ s, ϖ ^ e (Fin.castLE hr j)) =
          ∑ j ∈ s, ((e (Fin.castLE hr j) : ℕ) : ℕ∞) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          (IsDiscreteValuationRing.addVal 𝒪).map_mul, ihs,
          (IsDiscreteValuationRing.addVal 𝒪).map_pow,
          IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_one]
    simpa using hmap Finset.univ
  have hv_pref :
      TauCeti.prefixSum r (fun i ↦ IsDiscreteValuationRing.addVal 𝒪 (ϖ ^ d i)) =
        ((∑ j : Fin r, d (Fin.castLE hr j) : ℕ) : ℕ∞) := by
    rw [← (IsDiscreteValuationRing.addVal 𝒪).map_prod_castLE hr]
    have hmap : ∀ s : Finset (Fin r),
        IsDiscreteValuationRing.addVal 𝒪 (∏ j ∈ s, ϖ ^ d (Fin.castLE hr j)) =
          ∑ j ∈ s, ((d (Fin.castLE hr j) : ℕ) : ℕ∞) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          (IsDiscreteValuationRing.addVal 𝒪).map_mul, ihs,
          (IsDiscreteValuationRing.addVal 𝒪).map_pow,
          IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_one]
    simpa using hmap Finset.univ
  rw [hv_pref, hv_rhs] at hle_val
  have hle_nat : ∑ j : Fin r, d (Fin.castLE hr j) ≤ ∑ j : Fin r, e (Fin.castLE hr j) :=
    Nat.cast_le.mp hle_val
  have hle_z :
      ((∑ j : Fin r, d (Fin.castLE hr j) : ℕ) : ℤ) ≤
        ((∑ j : Fin r, e (Fin.castLE hr j) : ℕ) : ℤ) :=
    Nat.cast_le.mpr hle_nat
  have hd_z : ∀ j : Fin r, (d (Fin.castLE hr j) : ℤ) = -lam (Fin.castLE hr j) + M :=
    fun j ↦ Int.toNat_of_nonneg (hlam_M (Fin.castLE hr j))
  have he_z : ∀ j : Fin r, (e (Fin.castLE hr j) : ℤ) = -μ (Fin.castLE hr j) + M :=
    fun j ↦ Int.toNat_of_nonneg (hmu_M (Fin.castLE hr j)).2
  push_cast at hle_z
  simp only [hd_z, he_z, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hle_z
  linarith

/-- Criterion for an upper-unitriangular matrix in `GL_n(F)` to lie in `GL_n(𝒪)`: its strictly
superdiagonal entries lie in `𝒪`. -/
theorem mem_integralGL_of_mem_unipotentGL_iff {𝒪 F : Type*} [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] {n : ℕ}
    {v : GL (Fin n) F} (hv : v ∈ unipotentGL F n) :
    v ∈ integralGL 𝒪 F n ↔
      ∀ i j : Fin n, i < j → (v : Matrix (Fin n) (Fin n) F) i j ∈ Set.range (algebraMap 𝒪 F) := by
  constructor
  · rintro ⟨k, rfl⟩ i j _
    exact ⟨(k : Matrix (Fin n) (Fin n) 𝒪) i j, rfl⟩
  · intro hentry
    let A : Matrix (Fin n) (Fin n) 𝒪 := Matrix.of fun i j ↦
      if hij : i < j then Classical.choose (hentry i j hij)
      else if i = j then 1 else 0
    have hA_ut : A.IsUpperUnitriangular := by
      rw [Matrix.isUpperUnitriangular_def]
      refine ⟨?_, fun i ↦ ?_⟩
      · intro i j hij
        change j < i at hij
        have hnot_lt : ¬ i < j := hij.not_gt
        have hne : i ≠ j := hij.ne'
        simp [A, hnot_lt, hne]
      · simp [A]
    refine ⟨hA_ut.toGL, Units.ext ?_⟩
    ext i j
    have hcoe :
        ((Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) hA_ut.toGL : GL (Fin n) F) :
          Matrix (Fin n) (Fin n) F) i j = algebraMap 𝒪 F (A i j) := by
      simp [Matrix.GeneralLinearGroup.map_apply]
    rw [hcoe]
    by_cases hij : i < j
    · simp only [A, Matrix.of_apply, hij, dite_true]
      exact Classical.choose_spec (hentry i j hij)
    · by_cases heq : i = j
      · subst heq
        simp [A, (mem_unipotentGL_iff.mp hv).apply_diag i]
      · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hij) (Ne.symm heq)
        have hv0 : (v : Matrix (Fin n) (Fin n) F) i j = 0 :=
          (mem_unipotentGL_iff.mp hv).isUpperTriangular hgt
        simp [A, hij, heq, hv0]

/-- Diagonal Cartan orbital characterization: for antitone `λ` and `u ∈ N_n(F)`,
`ϖ^λ u ∈ K_n ϖ^λ K_n` holds if and only if `ϖ^λ u ϖ^(-λ) ∈ K_n`. -/
theorem uniformizerDiag_mul_unipotent_mem_cartan_iff {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} {lam : Fin n → ℤ}
    (hlam : Antitone lam) {u : GL (Fin n) F} (hu : u ∈ unipotentGL F n) :
    uniformizerDiag F hϖ lam * u ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ lam) ↔
      uniformizerDiag F hϖ lam * u * (uniformizerDiag F hϖ lam)⁻¹ ∈ integralGL 𝒪 F n := by
  constructor
  · intro hmem
    let w : GL (Fin n) F := u⁻¹
    have hw : w ∈ unipotentGL F n := (unipotentGL F n).inv_mem hu
    let v_inv : GL (Fin n) F := uniformizerDiag F hϖ lam * w * (uniformizerDiag F hϖ lam)⁻¹
    have hv_mat : ∀ a b : Fin n,
        (v_inv : Matrix (Fin n) (Fin n) F) a b =
          (uniformizerUnit F hϖ : F) ^ lam a * (w : Matrix (Fin n) (Fin n) F) a b *
            (uniformizerUnit F hϖ : F) ^ (-lam b) := by
      intro a b
      change ((uniformizerDiag F hϖ lam).val * (w : Matrix (Fin n) (Fin n) F) *
        (uniformizerDiag F hϖ lam)⁻¹.val) a b = _
      rw [uniformizerDiag_neg, uniformizerDiag_def, uniformizerDiag_def, TauCeti.diagGL_coe,
        TauCeti.diagGL_coe, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp [Units.val_zpow_eq_zpow_val]
    have hv_inv_unip : v_inv ∈ unipotentGL F n := by
      rw [mem_unipotentGL_iff, Matrix.isUpperUnitriangular_def]
      refine ⟨?_, fun i ↦ ?_⟩
      · exact mem_borelGL_iff.mp ((borelGL F n).mul_mem
          ((borelGL F n).mul_mem (uniformizerDiag_mem_borelGL F hϖ lam)
            (unipotentGL_le_borelGL F n hw))
          ((borelGL F n).inv_mem (uniformizerDiag_mem_borelGL F hϖ lam)))
      · rw [hv_mat i i, (mem_unipotentGL_iff.mp hw).apply_diag i, mul_one, zpow_neg,
          mul_inv_cancel₀ (zpow_ne_zero (lam i) (Units.ne_zero (uniformizerUnit F hϖ)))]
    suffices hv_int : v_inv ∈ integralGL 𝒪 F n by
      have hinv : v_inv⁻¹ ∈ integralGL 𝒪 F n := (integralGL 𝒪 F n).inv_mem hv_int
      have heq_v : v_inv⁻¹ = uniformizerDiag F hϖ lam * u * (uniformizerDiag F hϖ lam)⁻¹ := by
        simp [v_inv, w, mul_assoc]
      rwa [heq_v] at hinv
    rw [mem_integralGL_of_mem_unipotentGL_iff hv_inv_unip]
    intro i j hij
    have hv_ij :
        (v_inv : Matrix (Fin n) (Fin n) F) i j =
          (uniformizerUnit F hϖ : F) ^ (lam i - lam j) * (w : Matrix (Fin n) (Fin n) F) i j := by
      rw [hv_mat i j, mul_right_comm, ← zpow_add₀ (Units.ne_zero (uniformizerUnit F hϖ)),
        sub_eq_add_neg]
    rw [hv_ij]
    by_cases hwij : (w : Matrix (Fin n) (Fin n) F) i j = 0
    · exact ⟨0, by simp [hwij]⟩
    obtain ⟨k₁, ⟨L₁, rfl⟩, k₂, ⟨Q₁, rfl⟩, heq⟩ := DoubleCoset.mem_doubleCoset.mp hmem
    obtain ⟨m_w, W_O, hW_O⟩ :=
      exists_pow_uniformizer_smul_integral hϖ (w : Matrix (Fin n) (Fin n) F)
    let M_lam : ℕ := Finset.univ.sup (fun a : Fin n ↦ (lam a).toNat)
    let M : ℕ := m_w + M_lam
    have hlam_M : ∀ a : Fin n, m_w ≤ (-lam a + (M : ℤ)).toNat ∧ 0 ≤ -lam a + (M : ℤ) := by
      intro a
      have hle : (lam a).toNat ≤ M_lam :=
        Finset.le_sup (f := fun b : Fin n ↦ (lam b).toNat) (Finset.mem_univ a)
      omega
    let d : Fin n → ℕ := fun a ↦ (-lam a + (M : ℤ)).toNat
    have hd_mono : Monotone d := by
      intro a b hab
      have hrev : lam b ≤ lam a := hlam hab
      dsimp only [d]
      omega
    let B_O : Matrix (Fin n) (Fin n) 𝒪 :=
      W_O * Matrix.diagonal (fun a ↦ ϖ ^ (d a - m_w))
    have hB_F :
        B_O.map (algebraMap 𝒪 F) =
          (w : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun a ↦ (algebraMap 𝒪 F ϖ) ^ d a) := by
      have hdiag_d :
          (Matrix.diagonal fun a ↦ ϖ ^ (d a - m_w)).map (algebraMap 𝒪 F) =
            Matrix.diagonal fun a ↦ (algebraMap 𝒪 F ϖ) ^ (d a - m_w) := by
        ext a b
        by_cases hab : a = b
        · subst hab
          simp
        · simp [hab]
      rw [show B_O = W_O * Matrix.diagonal (fun a ↦ ϖ ^ (d a - m_w)) from rfl,
        matrix_map_mul, ← hW_O, hdiag_d]
      ext x y
      simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, map_pow]
      rw [mul_assoc, mul_left_comm, ← pow_add, Nat.add_sub_of_le (hlam_M y).1]
    have hmat_O :
        (Q₁ : Matrix (Fin n) (Fin n) 𝒪) * B_O * (L₁ : Matrix (Fin n) (Fin n) 𝒪) =
          Matrix.diagonal (fun a ↦ ϖ ^ d a) := by
      apply Matrix.map_injective (f := algebraMap 𝒪 F) (IsFractionRing.injective 𝒪 F)
      dsimp only
      rw [matrix_map_mul, matrix_map_mul, hB_F]
      have hinv_eq :
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁ *
            (w * uniformizerDiag F hϖ (-lam)) *
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁ =
          uniformizerDiag F hϖ (-lam) := by
        have h1 : w * uniformizerDiag F hϖ (-lam) = (uniformizerDiag F hϖ lam * u)⁻¹ := by
          rw [mul_inv_rev, uniformizerDiag_neg]
        rw [h1, heq, mul_inv_rev, mul_inv_rev, ← map_inv, ← map_inv, uniformizerDiag_neg]
        simp [mul_assoc]
      have hshift := congrArg (fun g ↦ g * uniformizerDiag F hϖ (fun _ ↦ (M : ℤ))) hinv_eq
      have hcomm := uniformizerDiag_const_mul_comm F hϖ (M : ℤ)
        (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁)
      have hd_eq : -lam + (fun _ ↦ (M : ℤ)) = fun a ↦ (d a : ℤ) := by
        funext a
        exact (Int.toNat_of_nonneg (hlam_M a).2).symm
      have hlhs :
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁ *
            (w * uniformizerDiag F hϖ (-lam)) *
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁ *
            uniformizerDiag F hϖ (fun _ ↦ (M : ℤ)) =
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁ *
            (w * uniformizerDiag F hϖ (fun a ↦ (d a : ℤ))) *
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁ := by
        simp only [mul_assoc]
        rw [← hcomm, ← mul_assoc (uniformizerDiag F hϖ (-lam)), ← uniformizerDiag_add, hd_eq]
      have hrhs :
          uniformizerDiag F hϖ (-lam) * uniformizerDiag F hϖ (fun _ ↦ (M : ℤ)) =
            uniformizerDiag F hϖ (fun a ↦ (d a : ℤ)) := by
        rw [← uniformizerDiag_add, hd_eq]
      have hshift_clean :
          Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁ *
            (w * uniformizerDiag F hϖ (fun a ↦ (d a : ℤ))) *
            Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁ =
          uniformizerDiag F hϖ (fun a ↦ (d a : ℤ)) :=
        hlhs.symm.trans (hshift.trans hrhs)
      have hval := congrArg Units.val hshift_clean
      have hdiag_F :
          (uniformizerDiag F hϖ (fun a ↦ (d a : ℤ)) : Matrix (Fin n) (Fin n) F) =
            Matrix.diagonal (fun a ↦ (algebraMap 𝒪 F ϖ) ^ d a) := by
        rw [uniformizerDiag_def, TauCeti.diagGL_coe]
        congr 1
      rw [Units.val_mul, Units.val_mul, Units.val_mul, hdiag_F] at hval
      ext x y
      have hxy := congrFun (congrFun hval x) y
      have hxy' :
          ((Q₁ : Matrix (Fin n) (Fin n) 𝒪).map (algebraMap 𝒪 F) *
            ((w : Matrix (Fin n) (Fin n) F) *
              Matrix.diagonal (fun a ↦ (algebraMap 𝒪 F ϖ) ^ d a)) *
            (L₁ : Matrix (Fin n) (Fin n) 𝒪).map (algebraMap 𝒪 F)) x y =
          Matrix.diagonal (fun a ↦ (algebraMap 𝒪 F ϖ) ^ d a) x y := by
        simpa [Matrix.mul_assoc] using hxy
      change ((Q₁ : Matrix (Fin n) (Fin n) 𝒪).map (algebraMap 𝒪 F) *
          ((w : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun a ↦ (algebraMap 𝒪 F ϖ) ^ d a)) *
          (L₁ : Matrix (Fin n) (Fin n) 𝒪).map (algebraMap 𝒪 F)) x y =
        (Matrix.diagonal fun a ↦ ϖ ^ d a).map (algebraMap 𝒪 F) x y
      rw [hxy']
      by_cases heq_xy : x = y
      · subst heq_xy
        simp
      · simp [heq_xy]
    have hi1 : i.val + 1 ≤ n := by
      have hlt : i.val < j.val := hij
      omega
    let rowSel : Fin (i.val + 1) → Fin n := Fin.castLE hi1
    let colSel : Fin (i.val + 1) → Fin n :=
      Fin.lastCases j (fun c : Fin i.val ↦ ⟨c.val, c.isLt.trans i.isLt⟩)
    have hdet_sub :
        algebraMap 𝒪 F (B_O.submatrix rowSel colSel).det =
          (∏ c : Fin i.val, (algebraMap 𝒪 F ϖ) ^ d ⟨c.val, c.isLt.trans i.isLt⟩) *
            ((w : Matrix (Fin n) (Fin n) F) i j * (algebraMap 𝒪 F ϖ) ^ d j) := by
      rw [RingHom.map_det]
      have hsub_ut :
          (((algebraMap 𝒪 F).mapMatrix (B_O.submatrix rowSel colSel))).IsUpperTriangular := by
        intro a b hab
        change b < a at hab
        have hb_lt_i : b.val < i.val := lt_of_lt_of_le hab (Nat.le_of_lt_succ a.isLt)
        let b' : Fin i.val := ⟨b.val, hb_lt_i⟩
        have hb_eq : b = b'.castSucc := Fin.ext rfl
        have hcol_b : colSel b = ⟨b'.val, b'.isLt.trans i.isLt⟩ := by
          rw [hb_eq]
          simp [colSel]
        have hlt_n : colSel b < rowSel a := by
          rw [hcol_b]
          exact Fin.lt_def.mpr hab
        have hw0 : (w : Matrix (Fin n) (Fin n) F) (rowSel a) (colSel b) = 0 :=
          (mem_unipotentGL_iff.mp hw).isUpperTriangular hlt_n
        have h0 : (B_O.map (algebraMap 𝒪 F)) (rowSel a) (colSel b) = 0 := by
          rw [hB_F, Matrix.mul_diagonal, hw0, zero_mul]
        simpa [Matrix.map_apply] using h0
      rw [Matrix.BlockTriangular.det_eq_prod_diag hsub_ut Function.injective_id,
        Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun c _ ↦ ?_
        have hrc : rowSel c.castSucc = ⟨c.val, c.isLt.trans i.isLt⟩ := Fin.ext rfl
        have hcc : colSel c.castSucc = ⟨c.val, c.isLt.trans i.isLt⟩ := by simp [colSel]
        have hw_cc :
            (w : Matrix (Fin n) (Fin n) F) ⟨c.val, c.isLt.trans i.isLt⟩
              ⟨c.val, c.isLt.trans i.isLt⟩ = 1 :=
          (mem_unipotentGL_iff.mp hw).apply_diag _
        have hentry :
            (B_O.map (algebraMap 𝒪 F)) (rowSel c.castSucc) (colSel c.castSucc) =
              (algebraMap 𝒪 F ϖ) ^ d ⟨c.val, c.isLt.trans i.isLt⟩ := by
          rw [hrc, hcc, hB_F, Matrix.mul_diagonal, hw_cc, one_mul]
        simpa [Matrix.map_apply] using hentry
      · have hrl : rowSel (Fin.last i.val) = i := Fin.ext rfl
        have hcl : colSel (Fin.last i.val) = j := by simp [colSel]
        have hentry :
            (B_O.map (algebraMap 𝒪 F)) (rowSel (Fin.last i.val)) (colSel (Fin.last i.val)) =
              (w : Matrix (Fin n) (Fin n) F) i j * (algebraMap 𝒪 F ϖ) ^ d j := by
          rw [hrl, hcl, hB_F, Matrix.mul_diagonal]
        simpa [Matrix.map_apply] using hentry
    have hdet_ne : (B_O.submatrix rowSel colSel).det ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hdet_sub
      have hϖ_ne : algebraMap 𝒪 F ϖ ≠ 0 :=
        (map_ne_zero_iff (algebraMap 𝒪 F) (IsFractionRing.injective 𝒪 F)).mpr hϖ.ne_zero
      have hprod_ne :
          (∏ c : Fin i.val, (algebraMap 𝒪 F ϖ) ^ d ⟨c.val, c.isLt.trans i.isLt⟩) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun c _ ↦ pow_ne_zero _ hϖ_ne
      exact mul_ne_zero hprod_ne (mul_ne_zero hwij (pow_ne_zero (d j) hϖ_ne)) hdet_sub.symm
    obtain ⟨r_det, u_det, hdet_fac⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hdet_ne hϖ
    have hdvd_d : ∀ ⦃a b : Fin n⦄, a ≤ b → (ϖ ^ d a : 𝒪) ∣ ϖ ^ d b :=
      fun _ _ hab ↦ pow_dvd_pow ϖ (hd_mono hab)
    have hv_nonneg : ∀ x : 𝒪, 0 ≤ IsDiscreteValuationRing.addVal 𝒪 x :=
      fun _ ↦ bot_le
    have hle_val :=
      Matrix.prefixSum_le_valuation_det_submatrix_of_mul_mul_eq_diagonal
        hv_nonneg (gl_isUnit_det Q₁) (gl_isUnit_det L₁) hdvd_d hmat_O hi1 rowSel colSel
    have hv_pref :
        TauCeti.prefixSum (i.val + 1) (fun a ↦ IsDiscreteValuationRing.addVal 𝒪 (ϖ ^ d a)) =
          (((∑ c : Fin i.val, d ⟨c.val, c.isLt.trans i.isLt⟩) + d i : ℕ) : ℕ∞) := by
      rw [← (IsDiscreteValuationRing.addVal 𝒪).map_prod_castLE hi1, Fin.prod_univ_castSucc,
        (IsDiscreteValuationRing.addVal 𝒪).map_mul]
      have hlast : Fin.castLE hi1 (Fin.last i.val) = i := Fin.ext rfl
      have hcast : ∀ c : Fin i.val,
          Fin.castLE hi1 c.castSucc = ⟨c.val, c.isLt.trans i.isLt⟩ := fun _ ↦ Fin.ext rfl
      have hmap : ∀ s : Finset (Fin i.val),
          IsDiscreteValuationRing.addVal 𝒪
            (∏ c ∈ s, ϖ ^ d (Fin.castLE hi1 c.castSucc)) =
          ∑ c ∈ s, ((d ⟨c.val, c.isLt.trans i.isLt⟩ : ℕ) : ℕ∞) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha,
            (IsDiscreteValuationRing.addVal 𝒪).map_mul, ihs, hcast a,
            (IsDiscreteValuationRing.addVal 𝒪).map_pow,
            IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_one]
      have h1 := hmap Finset.univ
      rw [h1, hlast, (IsDiscreteValuationRing.addVal 𝒪).map_pow,
        IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_one, Nat.cast_add]
      push_cast
      rfl
    have hv_det :
        IsDiscreteValuationRing.addVal 𝒪 (B_O.submatrix rowSel colSel).det = (r_det : ℕ∞) := by
      rw [hdet_fac, (IsDiscreteValuationRing.addVal 𝒪).map_mul,
        IsDiscreteValuationRing.addVal_eq_zero_of_unit u_det, zero_add,
        (IsDiscreteValuationRing.addVal 𝒪).map_pow,
        IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_one]
    rw [hv_pref, hv_det] at hle_val
    have hr_le : (∑ c : Fin i.val, d ⟨c.val, c.isLt.trans i.isLt⟩) + d i ≤ r_det :=
      Nat.cast_le.mp hle_val
    let wUnit : Fˣ := Units.mk0 ((w : Matrix (Fin n) (Fin n) F) i j) hwij
    let detUnit : Fˣ :=
      (∏ c : Fin i.val, uniformizerUnit F hϖ ^ (d ⟨c.val, c.isLt.trans i.isLt⟩ : ℤ)) *
        (wUnit * uniformizerUnit F hϖ ^ (d j : ℤ))
    have hdet_val_z : dvrValuation 𝒪 detUnit = (r_det : ℤ) := by
      refine eq_dvrValuation_of_eq_unit_mul_zpow hϖ (u := u_det) ?_
      have hmap_fac :
          algebraMap 𝒪 F (B_O.submatrix rowSel colSel).det =
            algebraMap 𝒪 F u_det * (uniformizerUnit F hϖ : F) ^ (r_det : ℤ) := by
        rw [hdet_fac, map_mul, map_pow, zpow_natCast, val_uniformizerUnit]
      have hdet_coe : (detUnit : F) = algebraMap 𝒪 F (B_O.submatrix rowSel colSel).det := by
        rw [hdet_sub]
        simp [detUnit, wUnit, val_uniformizerUnit]
      exact hdet_coe.trans hmap_fac
    have hdet_expand :
        dvrValuation 𝒪 detUnit =
          (∑ c : Fin i.val, (d ⟨c.val, c.isLt.trans i.isLt⟩ : ℤ)) +
            (dvrValuation 𝒪 wUnit + (d j : ℤ)) := by
      rw [dvrValuation_mul, dvrValuation_prod, dvrValuation_mul]
      congr 1
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [dvrValuation_zpow, dvrValuation_uniformizerUnit, mul_one]
      · rw [dvrValuation_zpow, dvrValuation_uniformizerUnit, mul_one]
    have hdi_z : (d i : ℤ) = -lam i + M := Int.toNat_of_nonneg (hlam_M i).2
    have hdj_z : (d j : ℤ) = -lam j + M := Int.toNat_of_nonneg (hlam_M j).2
    have hnonneg_target :
        0 ≤ dvrValuation 𝒪 (uniformizerUnit F hϖ ^ (lam i - lam j) * wUnit) := by
      rw [dvrValuation_mul, dvrValuation_zpow, dvrValuation_uniformizerUnit, mul_one]
      have hr_z :
          ((∑ c : Fin i.val, (d ⟨c.val, c.isLt.trans i.isLt⟩ : ℤ)) + (d i : ℤ)) ≤ (r_det : ℤ) := by
        exact_mod_cast hr_le
      omega
    simpa [wUnit] using (nonneg_dvrValuation_iff_mem_range _).mp hnonneg_target
  · intro hv_int
    refine DoubleCoset.mem_doubleCoset.mpr
      ⟨uniformizerDiag F hϖ lam * u * (uniformizerDiag F hϖ lam)⁻¹, hv_int,
        1, (integralGL 𝒪 F n).one_mem, ?_⟩
    simp [mul_assoc]

/-- Concrete `2`-adic rank-`2` orbital ground check: the identity unipotent coset belongs to the
first miniscule orbital fiber of `GL_2(ℚ_[2])` and `weylDoubleSum (minisculeCoweight 2 1) = 1`. -/
theorem padicTwo_one_mem_unipotentOrbitalSet :
    (QuotientGroup.mk 1 : unipotentGL ℚ_[2] 2 ⧸ integralUnipotentGL ℤ_[2] ℚ_[2] 2) ∈
        unipotentOrbitalSet ℤ_[2] ℚ_[2] (@PadicInt.irreducible_p 2 ⟨Nat.prime_two⟩)
          (uniformizerDiag ℚ_[2] (@PadicInt.irreducible_p 2 ⟨Nat.prime_two⟩)
            (minisculeCoweight 2 1))
          (minisculeCoweight 2 1) ∧
      weylDoubleSum (minisculeCoweight 2 1) = 1 := by
  refine ⟨?_, by decide⟩
  rw [mem_unipotentOrbitalSet_mk]
  simp only [Subgroup.coe_one, mul_one]
  exact DoubleCoset.mem_doubleCoset_self _ _ _

/-- Concrete `3`-adic rank-`2` orbital ground check: the identity unipotent coset belongs to the
Cartan `(2, 0)` orbital fiber of `GL_2(ℚ_[3])` and
`weylDoubleSum (2 • minisculeCoweight 2 1) = 2`. -/
theorem padicThree_one_mem_unipotentOrbitalSet :
    (QuotientGroup.mk 1 : unipotentGL ℚ_[3] 2 ⧸ integralUnipotentGL ℤ_[3] ℚ_[3] 2) ∈
        unipotentOrbitalSet ℤ_[3] ℚ_[3] (@PadicInt.irreducible_p 3 ⟨Nat.prime_three⟩)
          (uniformizerDiag ℚ_[3] (@PadicInt.irreducible_p 3 ⟨Nat.prime_three⟩)
            (2 • minisculeCoweight 2 1))
          (2 • minisculeCoweight 2 1) ∧
      weylDoubleSum (2 • minisculeCoweight 2 1) = 2 := by
  refine ⟨?_, by decide⟩
  rw [mem_unipotentOrbitalSet_mk]
  simp only [Subgroup.coe_one, mul_one]
  exact DoubleCoset.mem_doubleCoset_self _ _ _

end OrbitalDominance

end SphericalHecke
