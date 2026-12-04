module

public import PaperLib.Dynamics.NilfactorGowers.DiscreteFourier
public import PaperLib.Dynamics.NilfactorGowers.MultiFreqOrtho
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Ionescu–Wainger Frequency Sets, Prime-Power Blocks, and Arithmetic Orthogonality

Arithmetic and combinatorial infrastructure for the Ionescu–Wainger multi-frequency multiplier
theorem:

1. **Multi-frequency symbols** (`multiFreqMult`) and exact decomposition of `periodize Q m` over
   the rational grid `unitFracSet d Q = ({0, ..., Q-1} / Q)^d`.
2. **Prime-power block systems** (`PrimeGrid`, `blockMod`, `blockFreqs`): pairwise disjoint
   decomposition of `unitFracSet d (blockMod S)` indexed by subsets `S ⊆ P` of large primes,
   Möbius inclusion–exclusion (`multiFreqMult_blockFreqs`), and `2r`-fold arithmetic orthogonality
   (`isPairedTuple_of_sum_sub_int`).
3. **Explicit Ionescu–Wainger frequency sets** (`iwPrimeSystem`, `iwSet`): containment of all
   rationals with common denominator `≤ N` (`mem_iwSet_of_denom_le`), negation symmetry
   (`iwSet_symm`), and subexponential denominator bound (`exists_iwSet_denom_bound`).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory

namespace MeasureTheory.IonescuWainger

/-! ### 1. Multi-Frequency Multipliers and Rational Grids -/

/-- The multi-frequency periodic multiplier `∑ θ ∈ Θ, periodize 1 m (ξ - θ)`. -/
noncomputable def multiFreqMult {d : ℕ} (Θ : Finset (Fin d → ℚ))
    (m : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) : ℂ :=
  ∑ θ ∈ Θ, periodize 1 m (fun i ↦ ξ i - (θ i : ℝ))

lemma multiFreqMult_empty {d : ℕ} (m : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) :
    multiFreqMult (∅ : Finset (Fin d → ℚ)) m ξ = 0 := by
  simp [multiFreqMult]

lemma multiFreqMult_union_disjoint {d : ℕ} {Θ₁ Θ₂ : Finset (Fin d → ℚ)}
    (hdisj : Disjoint Θ₁ Θ₂) (m : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) :
    multiFreqMult (Θ₁ ∪ Θ₂) m ξ = multiFreqMult Θ₁ m ξ + multiFreqMult Θ₂ m ξ :=
  Finset.sum_union hdisj

lemma multiFreqMult_biUnion_disjoint {d : ℕ} {ι : Type*} {s : Finset ι}
    {F : ι → Finset (Fin d → ℚ)}
    (hdisj : Set.PairwiseDisjoint (s : Set ι) F)
    (m : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) :
    multiFreqMult (s.biUnion F) m ξ = ∑ a ∈ s, multiFreqMult (F a) m ξ :=
  Finset.sum_biUnion hdisj

/-- The rational grid `({0, ..., Q-1} / Q)^d ⊆ [0, 1)^d`. -/
def unitFracSet (d Q : ℕ) : Finset (Fin d → ℚ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range Q).image fun a i ↦ (a i : ℚ) / (Q : ℚ)

lemma mem_unitFracSet {d Q : ℕ} (hQ : 0 < Q) {θ : Fin d → ℚ} :
    θ ∈ unitFracSet d Q ↔ ∀ i : Fin d, 0 ≤ θ i ∧ θ i < 1 ∧ (θ i).den ∣ Q := by
  have hQpos : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ
  constructor
  · intro hθ i
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hθ
    have hai : a i < Q := Finset.mem_range.mp (Fintype.mem_piFinset.mp ha i)
    refine ⟨by positivity, (div_lt_one hQpos).mpr (Nat.cast_lt.mpr hai), ?_⟩
    have hmul : (((a i : ℚ) / (Q : ℚ)) * (Q : ℚ)) = (a i : ℚ) :=
      div_mul_cancel₀ _ hQpos.ne'
    have hden_dvd : ((a i : ℚ) / (Q : ℚ)).den ∣ Q := by
      have hrat := Rat.mul_den_eq_num ((a i : ℚ) / (Q : ℚ))
      have hEq : (((a i : ℚ) / (Q : ℚ)).num : ℤ) * (Q : ℤ) =
          (a i : ℤ) * (((a i : ℚ) / (Q : ℚ)).den : ℤ) := by
        have hq : (((a i : ℚ) / (Q : ℚ)).num : ℚ) * (Q : ℚ) =
            (a i : ℚ) * (((a i : ℚ) / (Q : ℚ)).den : ℚ) := by
          calc (((a i : ℚ) / (Q : ℚ)).num : ℚ) * (Q : ℚ)
              = (((a i : ℚ) / (Q : ℚ)) * (((a i : ℚ) / (Q : ℚ)).den : ℚ)) * (Q : ℚ) := by
                rw [hrat]
            _ = (((a i : ℚ) / (Q : ℚ)) * (Q : ℚ)) * (((a i : ℚ) / (Q : ℚ)).den : ℚ) := by ring
            _ = (a i : ℚ) * (((a i : ℚ) / (Q : ℚ)).den : ℚ) := by rw [hmul]
        exact_mod_cast hq
      have hcop : IsCoprime (((a i : ℚ) / (Q : ℚ)).den : ℤ) ((a i : ℚ) / (Q : ℚ)).num :=
        Int.isCoprime_iff_gcd_eq_one.mpr
          (by simpa [Int.gcd] using ((a i : ℚ) / (Q : ℚ)).reduced.symm)
      have hdvd_int : (((a i : ℚ) / (Q : ℚ)).den : ℤ) ∣ (Q : ℤ) :=
        hcop.dvd_of_dvd_mul_left ⟨(a i : ℤ), by linarith⟩
      exact Int.natCast_dvd_natCast.mp hdvd_int
    exact hden_dvd
  · intro hθ
    let a : Fin d → ℕ := fun i ↦ (θ i).num.toNat * (Q / (θ i).den)
    refine Finset.mem_image.mpr ⟨a, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_, ?_⟩
    · obtain ⟨h0, hlt, hdvd⟩ := hθ i
      have hnum_nn : 0 ≤ (θ i).num := Rat.num_nonneg.mpr h0
      have hnum_lt : (θ i).num < ((θ i).den : ℤ) := by
        have hden_pos : (0 : ℚ) < ((θ i).den : ℚ) := Nat.cast_pos.mpr (θ i).pos
        have hmul := (mul_lt_mul_iff_left₀ hden_pos).mpr hlt
        rw [Rat.mul_den_eq_num, one_mul] at hmul
        exact_mod_cast hmul
      have htoNat_lt : (θ i).num.toNat < (θ i).den := by omega
      have hdiv_pos : 0 < Q / (θ i).den := Nat.div_pos (Nat.le_of_dvd hQ hdvd) (θ i).pos
      calc a i = (θ i).num.toNat * (Q / (θ i).den) := rfl
        _ < (θ i).den * (Q / (θ i).den) := Nat.mul_lt_mul_of_pos_right htoNat_lt hdiv_pos
        _ = Q := Nat.mul_div_cancel' hdvd
    · funext i
      obtain ⟨h0, _, hdvd⟩ := hθ i
      have hnum_nn : 0 ≤ (θ i).num := Rat.num_nonneg.mpr h0
      have hden_ne : ((θ i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (θ i).den_nz
      have hQ_eq : (Q : ℚ) = ((θ i).den : ℚ) * ((Q / (θ i).den : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      have htoNat : ((θ i).num.toNat : ℚ) = ((θ i).num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum_nn
      dsimp only [a]
      rw [Nat.cast_mul, htoNat, hQ_eq]
      have hdiv_ne : ((Q / (θ i).den : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hQ hdvd) (θ i).pos).ne'
      rw [mul_div_mul_right _ _ hdiv_ne, Rat.num_div_den]

lemma unitFracSet_subset_of_dvd {d Q₁ Q₂ : ℕ} (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂) (hdvd : Q₁ ∣ Q₂) :
    unitFracSet d Q₁ ⊆ unitFracSet d Q₂ := fun _ hθ ↦ by
  rw [mem_unitFracSet hQ₂]
  intro i
  obtain ⟨h0, hlt, hd⟩ := (mem_unitFracSet hQ₁).mp hθ i
  exact ⟨h0, hlt, hd.trans hdvd⟩

/-- Distinct points on `unitFracSet d Q` are separated modulo `ℤ^d` by at least `1 / Q`. -/
public theorem unitFracSet_separated {d Q : ℕ} (hQ : 0 < Q)
    {θ₁ θ₂ : Fin d → ℚ} (h₁ : θ₁ ∈ unitFracSet d Q) (h₂ : θ₂ ∈ unitFracSet d Q)
    (hne : θ₁ ≠ θ₂) (k : Fin d → ℤ) :
    ∃ i : Fin d, (1 : ℝ) / (Q : ℝ) ≤ |(θ₁ i : ℝ) - (θ₂ i : ℝ) - (k i : ℝ)| := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  obtain ⟨i, hi⟩ : ∃ i : Fin d, θ₁ i ≠ θ₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  refine ⟨i, ?_⟩
  obtain ⟨h0₁, hlt₁, hd₁⟩ := (mem_unitFracSet hQ).mp h₁ i
  obtain ⟨h0₂, hlt₂, hd₂⟩ := (mem_unitFracSet hQ).mp h₂ i
  let m₁ : ℤ := (θ₁ i).num * ((Q / (θ₁ i).den : ℕ) : ℤ)
  let m₂ : ℤ := (θ₂ i).num * ((Q / (θ₂ i).den : ℕ) : ℤ)
  have hq₁ : (θ₁ i : ℝ) * (Q : ℝ) = (m₁ : ℝ) := by
    have hQeq : (Q : ℚ) = ((θ₁ i).den : ℚ) * ((Q / (θ₁ i).den : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd₁).symm
    have hrat : θ₁ i * (Q : ℚ) = (m₁ : ℚ) := by
      calc θ₁ i * (Q : ℚ)
          = (θ₁ i * ((θ₁ i).den : ℚ)) * ((Q / (θ₁ i).den : ℕ) : ℚ) := by rw [hQeq]; ring
        _ = ((θ₁ i).num : ℚ) * ((Q / (θ₁ i).den : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (m₁ : ℚ) := by dsimp only [m₁]; push_cast; rfl
    exact_mod_cast hrat
  have hq₂ : (θ₂ i : ℝ) * (Q : ℝ) = (m₂ : ℝ) := by
    have hQeq : (Q : ℚ) = ((θ₂ i).den : ℚ) * ((Q / (θ₂ i).den : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd₂).symm
    have hrat : θ₂ i * (Q : ℚ) = (m₂ : ℚ) := by
      calc θ₂ i * (Q : ℚ)
          = (θ₂ i * ((θ₂ i).den : ℚ)) * ((Q / (θ₂ i).den : ℕ) : ℚ) := by rw [hQeq]; ring
        _ = ((θ₂ i).num : ℚ) * ((Q / (θ₂ i).den : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (m₂ : ℚ) := by dsimp only [m₂]; push_cast; rfl
    exact_mod_cast hrat
  have hdiff_ne : m₁ - m₂ - k i * (Q : ℤ) ≠ 0 := by
    intro h0
    have hdiv : (Q : ℤ) ∣ (m₁ - m₂) := ⟨k i, by linarith⟩
    have hlt_abs : |m₁ - m₂| < (Q : ℤ) := by
      have hm₁_nn : 0 ≤ m₁ := by
        have h1 : (0 : ℝ) ≤ (m₁ : ℝ) := hq₁ ▸ mul_nonneg (Rat.cast_nonneg.mpr h0₁) hQpos.le
        exact_mod_cast h1
      have hm₂_nn : 0 ≤ m₂ := by
        have h2 : (0 : ℝ) ≤ (m₂ : ℝ) := hq₂ ▸ mul_nonneg (Rat.cast_nonneg.mpr h0₂) hQpos.le
        exact_mod_cast h2
      have hm₁_lt : m₁ < (Q : ℤ) := by
        have h1 : (m₁ : ℝ) < (Q : ℝ) := by
          rw [← hq₁]; exact (mul_lt_iff_lt_one_left hQpos).mpr (by exact_mod_cast hlt₁)
        exact_mod_cast h1
      have hm₂_lt : m₂ < (Q : ℤ) := by
        have h2 : (m₂ : ℝ) < (Q : ℝ) := by
          rw [← hq₂]; exact (mul_lt_iff_lt_one_left hQpos).mpr (by exact_mod_cast hlt₂)
        exact_mod_cast h2
      rw [abs_lt]; constructor <;> omega
    have hmEq : m₁ = m₂ := by
      obtain ⟨c, hc⟩ := hdiv
      have hc0 : c = 0 := by
        by_contra hne0
        have habs : (Q : ℤ) ≤ |m₁ - m₂| := by
          rw [hc, abs_mul, abs_of_pos (Int.natCast_pos.mpr hQ)]
          have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hne0
          nlinarith
        linarith
      rw [hc0, mul_zero] at hc
      linarith
    have hθEq : (θ₁ i : ℝ) = (θ₂ i : ℝ) := by
      have : (θ₁ i : ℝ) * (Q : ℝ) = (θ₂ i : ℝ) * (Q : ℝ) := by rw [hq₁, hq₂, hmEq]
      exact mul_right_cancel₀ hQpos.ne' this
    exact hi (Rat.cast_injective hθEq)
  have h1_le : (1 : ℝ) ≤ |((m₁ - m₂ - k i * (Q : ℤ) : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |m₁ - m₂ - k i * (Q : ℤ)| := Int.one_le_abs hdiff_ne
    exact_mod_cast this
  rw [div_le_iff₀ hQpos]
  calc (1 : ℝ) ≤ |((m₁ - m₂ - k i * (Q : ℤ) : ℤ) : ℝ)| := h1_le
    _ = |((θ₁ i : ℝ) - (θ₂ i : ℝ) - (k i : ℝ)) * (Q : ℝ)| := by
        congr 1; push_cast; linarith
    _ = |(θ₁ i : ℝ) - (θ₂ i : ℝ) - (k i : ℝ)| * (Q : ℝ) := by
        rw [abs_mul, abs_of_pos hQpos]

/-- Exact identification of `periodize Q m` with `multiFreqMult (unitFracSet d Q) m` whenever `m`
vanishes outside `(-1/2, 1/2)^d`. -/
public theorem periodize_eq_multiFreqMult_unitFracSet {d Q : ℕ} (hQ : 0 < Q)
    {m : (Fin d → ℝ) → ℂ}
    (hsupp : ∀ ξ : Fin d → ℝ, (∃ i : Fin d, (1 / 2 : ℝ) ≤ |ξ i|) → m ξ = 0)
    (ξ : Fin d → ℝ) :
    periodize Q m ξ = multiFreqMult (unitFracSet d Q) m ξ := by
  classical
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hQpos_q : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ
  -- First show `periodize 1 m` has finite support on `ℤ^d` (at most `2^d` nonzero terms)
  have hfin_per1 : ∀ y : Fin d → ℝ,
      (Function.support fun k : Fin d → ℤ ↦ m fun i ↦ y i - (k i : ℝ) / (1 : ℝ)).Finite := by
    intro y
    refine Set.Finite.subset (Set.Finite.pi fun i : Fin d ↦
      (Set.finite_Icc (⌈y i - 1 / 2⌉ - 1) (⌊y i + 1 / 2⌋ + 1))) fun k hk ↦ ?_
    intro i _
    have hlt : |y i - (k i : ℝ)| < 1 / 2 := by
      by_contra hge
      push Not at hge
      have h0 : m (fun j ↦ y j - (k j : ℝ) / (1 : ℝ)) = 0 :=
        hsupp _ ⟨i, by simpa using hge⟩
      exact hk h0
    rw [abs_lt] at hlt
    rw [Set.mem_Icc]
    constructor
    · have h1 : y i - 1 / 2 < (k i : ℝ) := by linarith
      have h2 : ⌈y i - 1 / 2⌉ ≤ k i := Int.ceil_le.mpr h1.le
      linarith
    · have h1 : (k i : ℝ) < y i + 1 / 2 := by linarith
      have h2 : k i ≤ ⌊y i + 1 / 2⌋ := Int.le_floor.mpr h1.le
      linarith
  have hfin_perQ :
      (Function.support fun ℓ : Fin d → ℤ ↦ m fun i ↦ ξ i - (ℓ i : ℝ) / (Q : ℝ)).Finite := by
    refine Set.Finite.subset (Set.Finite.pi fun i : Fin d ↦
      (Set.finite_Icc (⌈(Q : ℝ) * (ξ i - 1 / 2)⌉ - 1) (⌊(Q : ℝ) * (ξ i + 1 / 2)⌋ + 1)))
      fun ℓ hℓ ↦ ?_
    intro i _
    have hlt : |ξ i - (ℓ i : ℝ) / (Q : ℝ)| < 1 / 2 := by
      by_contra hge
      push Not at hge
      exact hℓ (hsupp _ ⟨i, hge⟩)
    rw [abs_lt] at hlt
    rw [Set.mem_Icc]
    have hmul1 : (Q : ℝ) * (ξ i - 1 / 2) < (ℓ i : ℝ) := by
      have := (mul_lt_mul_iff_right₀ hQpos).mpr (by linarith : ξ i - 1 / 2 < (ℓ i : ℝ) / (Q : ℝ))
      rwa [mul_div_cancel₀ _ hQpos.ne'] at this
    have hmul2 : (ℓ i : ℝ) < (Q : ℝ) * (ξ i + 1 / 2) := by
      have := (mul_lt_mul_iff_right₀ hQpos).mpr (by linarith : (ℓ i : ℝ) / (Q : ℝ) < ξ i + 1 / 2)
      rwa [mul_div_cancel₀ _ hQpos.ne'] at this
    exact ⟨by have := Int.ceil_le.mpr hmul1.le; linarith,
      by have := Int.le_floor.mpr hmul2.le; linarith⟩
  -- Decompose `ℓ : Fin d → ℤ` via Euclidean division by `Q` into `(Fin d → Fin Q) × (Fin d → ℤ)`
  let eDiv : (Fin d → ℤ) ≃ (Fin d → Fin Q) × (Fin d → ℤ) :=
    { toFun := fun ℓ ↦ (fun i ↦ ⟨(ℓ i % (Q : ℤ)).toNat, by
          have hmod_nn : 0 ≤ ℓ i % (Q : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hQ.ne')
          have hmod_lt : ℓ i % (Q : ℤ) < (Q : ℤ) :=
            Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hQ)
          omega⟩,
        fun i ↦ ℓ i / (Q : ℤ))
      invFun := fun ⟨a, k⟩ i ↦ (Q : ℤ) * k i + (a i : ℤ)
      left_inv := fun ℓ ↦ by
        funext i
        have hmod_nn : 0 ≤ ℓ i % (Q : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hQ.ne')
        have htoNat : ((ℓ i % (Q : ℤ)).toNat : ℤ) = ℓ i % (Q : ℤ) := Int.toNat_of_nonneg hmod_nn
        dsimp only
        rw [htoNat]
        exact Int.mul_ediv_add_emod (ℓ i) (Q : ℤ)
      right_inv := fun ⟨a, k⟩ ↦ by
        refine Prod.ext (funext fun i ↦ Fin.ext ?_) (funext fun i ↦ ?_)
        · have hmod : ((Q : ℤ) * k i + (a i : ℤ)) % (Q : ℤ) = (a i : ℤ) := by
            rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _)
              (Int.ofNat_lt.mpr (a i).2)]
          dsimp only
          rw [hmod]
          exact Int.toNat_natCast (a i).1
        · dsimp only
          rw [Int.mul_add_ediv_left _ _ (Int.natCast_ne_zero.mpr hQ.ne'),
            Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Int.ofNat_lt.mpr (a i).2), add_zero] }
  have hsum_eDiv :
      periodize Q m ξ =
        ∑ a : Fin d → Fin Q,
          periodize 1 m (fun i ↦ ξ i - ((a i : ℕ) : ℝ) / (Q : ℝ)) := by
    set sQ : Finset (Fin d → ℤ) := hfin_perQ.toFinset
    set sK : Finset (Fin d → ℤ) := sQ.image (fun ℓ ↦ (eDiv ℓ).2)
    have hper_def : ∀ (Q' : ℕ) (η : Fin d → ℝ),
        periodize Q' m η = ∑' ℓ : Fin d → ℤ, m fun i ↦ η i - (ℓ i : ℝ) / (Q' : ℝ) :=
      fun _ _ ↦ rfl
    have hperQ_eq : periodize Q m ξ = ∑ ℓ ∈ sQ, m (fun i ↦ ξ i - (ℓ i : ℝ) / (Q : ℝ)) := by
      rw [hper_def]
      exact tsum_eq_sum fun ℓ hℓ ↦ by
        by_contra hne
        exact hℓ (hfin_perQ.mem_toFinset.mpr hne)
    have hper1_eq : ∀ a : Fin d → Fin Q,
        periodize 1 m (fun i ↦ ξ i - ((a i : ℕ) : ℝ) / (Q : ℝ)) =
          ∑ k ∈ sK, m (fun i ↦ ξ i - ((eDiv.symm (a, k) i : ℤ) : ℝ) / (Q : ℝ)) := by
      intro a
      have harg : ∀ k : Fin d → ℤ,
          (fun i ↦ ξ i - ((a i : ℕ) : ℝ) / (Q : ℝ) - (k i : ℝ) / ((1 : ℕ) : ℝ)) =
          (fun i ↦ ξ i - ((eDiv.symm (a, k) i : ℤ) : ℝ) / (Q : ℝ)) := fun k ↦ by
        funext i
        change ξ i - ((a i : ℕ) : ℝ) / (Q : ℝ) - (k i : ℝ) / ((1 : ℕ) : ℝ) =
          ξ i - (((Q : ℤ) * k i + (a i : ℤ) : ℤ) : ℝ) / (Q : ℝ)
        push_cast
        field_simp [hQpos.ne']
        ring
      rw [hper_def]
      simp_rw [harg]
      refine tsum_eq_sum fun k hk ↦ ?_
      by_contra hne
      have hmemQ : eDiv.symm (a, k) ∈ sQ := hfin_perQ.mem_toFinset.mpr hne
      have hmemK : k ∈ sK := Finset.mem_image.mpr ⟨eDiv.symm (a, k), hmemQ, by
        rw [eDiv.apply_symm_apply]⟩
      exact hk hmemK
    rw [hperQ_eq]
    simp_rw [hper1_eq]
    rw [← Finset.sum_product']
    refine Finset.sum_bij_ne_zero (fun ℓ _ _ ↦ eDiv ℓ) ?_ ?_ ?_ ?_
    · intro ℓ hℓ _
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ℓ, hℓ, rfl⟩⟩
    · intro ℓ₁ _ _ ℓ₂ _ _ hEq
      exact eDiv.injective hEq
    · intro ⟨a, k⟩ _ hne
      refine ⟨eDiv.symm (a, k), hfin_perQ.mem_toFinset.mpr hne, hne, eDiv.apply_symm_apply _⟩
    · intro ℓ _ _
      rw [eDiv.symm_apply_apply]
  rw [hsum_eDiv, multiFreqMult]
  -- Biject `Fin d → Fin Q` with `unitFracSet d Q`
  refine Finset.sum_bij (fun (a : Fin d → Fin Q) _ i ↦ ((a i : ℕ) : ℚ) / (Q : ℚ)) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_image.mpr ⟨fun i ↦ (a i).1,
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (a i).2, rfl⟩
  · intro a₁ _ a₂ _ hEq
    funext i
    have hi := congrFun hEq i
    have hnum : ((a₁ i : ℕ) : ℚ) = ((a₂ i : ℕ) : ℚ) :=
      (div_left_inj₀ hQpos_q.ne').mp hi
    exact Fin.ext (Nat.cast_injective hnum)
  · intro θ hθ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hθ
    exact ⟨fun i ↦ ⟨a i, Finset.mem_range.mp (Fintype.mem_piFinset.mp ha i)⟩,
      Finset.mem_univ _, rfl⟩
  · intro a _
    congr 1; funext i; simp

/-! ### 2. Prime-Power Block Systems and Arithmetic Orthogonality -/

/-- A finite prime-power grid consisting of a base modulus `Q₀ > 0` and a finite set `P` of
primes not dividing `Q₀`, each assigned a prime-power modulus `q p = p ^ e_p` (`e_p ≥ 1`). -/
structure PrimeGrid where
  /-- Positive base modulus coprime to every prime in `P`. -/
  Q₀ : ℕ
  hQ₀ : 0 < Q₀
  /-- Finite set of primes not dividing `Q₀`. -/
  P : Finset ℕ
  /-- Prime-power modulus assignment `p ↦ p ^ e_p` (`e_p ≥ 1`) for `p ∈ P`. -/
  q : ℕ → ℕ
  hprime : ∀ p ∈ P, Nat.Prime p
  hcop₀ : ∀ p ∈ P, ¬ p ∣ Q₀
  hq_pow : ∀ p ∈ P, ∃ e : ℕ, 1 ≤ e ∧ q p = p ^ e

/-- The modulus `Q₀ * ∏ p ∈ S, q p` attached to a subset `S ⊆ ps.P`. -/
def PrimeGrid.blockMod (ps : PrimeGrid) (S : Finset ℕ) : ℕ :=
  ps.Q₀ * ∏ p ∈ S, ps.q p

@[simp]
lemma PrimeGrid.blockMod_empty (ps : PrimeGrid) : ps.blockMod ∅ = ps.Q₀ := by
  simp [PrimeGrid.blockMod]

lemma PrimeGrid.q_pos (ps : PrimeGrid) {p : ℕ} (hp : p ∈ ps.P) : 0 < ps.q p := by
  obtain ⟨e, _, heq⟩ := ps.hq_pow p hp
  rw [heq]
  exact pow_pos (ps.hprime p hp).pos e

lemma PrimeGrid.blockMod_pos (ps : PrimeGrid) {S : Finset ℕ} (hSP : S ⊆ ps.P) :
    0 < ps.blockMod S :=
  Nat.mul_pos ps.hQ₀ (Finset.prod_pos fun _ hp ↦ ps.q_pos (hSP hp))

lemma PrimeGrid.blockMod_dvd_of_subset (ps : PrimeGrid) {S₁ S₂ : Finset ℕ} (hsub : S₁ ⊆ S₂) :
    ps.blockMod S₁ ∣ ps.blockMod S₂ :=
  Nat.mul_dvd_mul_left ps.Q₀ (Finset.prod_dvd_prod_of_subset S₁ S₂ ps.q hsub)

lemma PrimeGrid.prime_dvd_q (ps : PrimeGrid) {p : ℕ} (hp : p ∈ ps.P) : p ∣ ps.q p := by
  obtain ⟨e, he1, heq⟩ := ps.hq_pow p hp
  rw [heq]
  exact dvd_pow_self p (by omega)

lemma PrimeGrid.not_prime_dvd_q_of_ne (ps : PrimeGrid) {p p' : ℕ}
    (hp : p ∈ ps.P) (hp' : p' ∈ ps.P) (hne : p ≠ p') : ¬ p ∣ ps.q p' := by
  obtain ⟨e, _, heq⟩ := ps.hq_pow p' hp'
  rw [heq]
  intro hdvd
  have hp_dvd_p' : p ∣ p' := (ps.hprime p hp).dvd_of_dvd_pow hdvd
  exact hne (((Nat.prime_dvd_prime_iff_eq (ps.hprime p hp) (ps.hprime p' hp')).mp hp_dvd_p'))

private lemma nat_prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    {p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hdi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩

lemma PrimeGrid.not_prime_dvd_blockMod_of_notMem (ps : PrimeGrid)
    {S : Finset ℕ} (hSP : S ⊆ ps.P) {p : ℕ} (hp : p ∈ ps.P) (hpS : p ∉ S) :
    ¬ p ∣ ps.blockMod S := by
  intro hdvd
  have hpr := ps.hprime p hp
  rcases hpr.dvd_mul.mp hdvd with h0 | hprod
  · exact ps.hcop₀ p hp h0
  · obtain ⟨p', hp'S, hdvd'⟩ := nat_prime_dvd_finset_prod hpr hprod
    have hne : p ≠ p' := fun h ↦ hpS (h ▸ hp'S)
    exact ps.not_prime_dvd_q_of_ne hp (hSP hp'S) hne hdvd'

/-- The subset of primes `p ∈ P` dividing the reduced denominator of at least one coordinate of
`θ : Fin d → ℚ`. -/
def suppPrimes {d : ℕ} (P : Finset ℕ) (θ : Fin d → ℚ) : Finset ℕ :=
  P.filter fun p ↦ ∃ i : Fin d, p ∣ (θ i).den

/-- The frequency block `blockFreqs d ps S` consisting of rational points in
`unitFracSet d (ps.blockMod S)` whose prime support inside `ps.P` is exact equal to `S`. -/
def blockFreqs (d : ℕ) (ps : PrimeGrid) (S : Finset ℕ) : Finset (Fin d → ℚ) :=
  (unitFracSet d (ps.blockMod S)).filter fun θ ↦ suppPrimes ps.P θ = S

lemma mem_blockFreqs {d : ℕ} {ps : PrimeGrid} {S : Finset ℕ} (hSP : S ⊆ ps.P)
    {θ : Fin d → ℚ} :
    θ ∈ blockFreqs d ps S ↔
      θ ∈ unitFracSet d (ps.blockMod ps.P) ∧ suppPrimes ps.P θ = S := by
  simp only [blockFreqs, Finset.mem_filter]
  constructor
  · rintro ⟨hθ, hsupp⟩
    exact ⟨unitFracSet_subset_of_dvd (ps.blockMod_pos hSP)
      (ps.blockMod_pos Finset.Subset.rfl) (ps.blockMod_dvd_of_subset hSP) hθ, hsupp⟩
  · rintro ⟨hθP, hsupp⟩
    refine ⟨(mem_unitFracSet (ps.blockMod_pos hSP)).mpr fun i ↦ ?_, hsupp⟩
    obtain ⟨h0, hlt, hdP⟩ := (mem_unitFracSet (ps.blockMod_pos Finset.Subset.rfl)).mp hθP i
    refine ⟨h0, hlt, ?_⟩
    have hsplit : ps.blockMod ps.P = ps.blockMod S * ∏ p ∈ ps.P \ S, ps.q p := by
      rw [PrimeGrid.blockMod, PrimeGrid.blockMod, mul_assoc,
        mul_comm (∏ p ∈ S, ps.q p), Finset.prod_sdiff hSP]
    rw [hsplit] at hdP
    have hcop : Nat.Coprime (θ i).den (∏ p ∈ ps.P \ S, ps.q p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      have hpP : p ∈ ps.P := (Finset.mem_sdiff.mp hp).1
      have hpS : p ∉ S := (Finset.mem_sdiff.mp hp).2
      obtain ⟨e, _, heq⟩ := ps.hq_pow p hpP
      rw [heq]
      refine Nat.Coprime.pow_right e ?_
      refine Nat.Coprime.symm ((ps.hprime p hpP).coprime_iff_not_dvd.mpr fun hp_den ↦ ?_)
      have hmem : p ∈ suppPrimes ps.P θ :=
        Finset.mem_filter.mpr ⟨hpP, i, hp_den⟩
      rw [hsupp] at hmem
      exact hpS hmem
    exact hcop.dvd_of_dvd_mul_right hdP

lemma disjoint_blockFreqs {d : ℕ} {ps : PrimeGrid} {S₁ S₂ : Finset ℕ}
    (h₁ : S₁ ⊆ ps.P) (h₂ : S₂ ⊆ ps.P) (hne : S₁ ≠ S₂) :
    Disjoint (blockFreqs d ps S₁) (blockFreqs d ps S₂) := by
  rw [Finset.disjoint_left]
  intro θ hθ₁ hθ₂
  exact hne (((mem_blockFreqs h₁).mp hθ₁).2.symm.trans ((mem_blockFreqs h₂).mp hθ₂).2)

lemma unitFracSet_blockMod_eq_biUnion {d : ℕ} (ps : PrimeGrid)
    {S : Finset ℕ} (hSP : S ⊆ ps.P) :
    unitFracSet d (ps.blockMod S) = S.powerset.biUnion (blockFreqs d ps) := by
  ext θ
  simp only [Finset.mem_biUnion, Finset.mem_powerset]
  constructor
  · intro hθ
    refine ⟨suppPrimes ps.P θ, fun p hp ↦ ?_, ?_⟩
    · obtain ⟨hpP, i, hpdvd⟩ := Finset.mem_filter.mp hp
      by_contra hpS
      have hden_dvd : (θ i).den ∣ ps.blockMod S :=
        ((mem_unitFracSet (ps.blockMod_pos hSP)).mp hθ i).2.2
      exact ps.not_prime_dvd_blockMod_of_notMem hSP hpP hpS (hpdvd.trans hden_dvd)
    · have hsub : suppPrimes ps.P θ ⊆ ps.P := Finset.filter_subset _ _
      exact (mem_blockFreqs hsub).mpr ⟨unitFracSet_subset_of_dvd (ps.blockMod_pos hSP)
        (ps.blockMod_pos Finset.Subset.rfl) (ps.blockMod_dvd_of_subset hSP) hθ, rfl⟩
  · rintro ⟨T, hTS, hθT⟩
    have hTP : T ⊆ ps.P := hTS.trans hSP
    have hθu : θ ∈ unitFracSet d (ps.blockMod T) := (Finset.mem_filter.mp hθT).1
    exact unitFracSet_subset_of_dvd (ps.blockMod_pos hTP) (ps.blockMod_pos hSP)
      (ps.blockMod_dvd_of_subset hTS) hθu

/-- **Möbius inclusion–exclusion** for `blockFreqs d ps S`:
`multiFreqMult (blockFreqs d ps S) m ξ` as an alternating sum of `periodize (blockMod S') m ξ`. -/
public theorem multiFreqMult_blockFreqs {d : ℕ} (ps : PrimeGrid)
    {S : Finset ℕ} (hSP : S ⊆ ps.P) {m : (Fin d → ℝ) → ℂ}
    (hsupp : ∀ ξ : Fin d → ℝ, (∃ i : Fin d, (1 / 2 : ℝ) ≤ |ξ i|) → m ξ = 0)
    (ξ : Fin d → ℝ) :
    multiFreqMult (blockFreqs d ps S) m ξ =
      ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) *
        periodize (ps.blockMod S') m ξ := by
  have hper : ∀ S' ∈ S.powerset,
      periodize (ps.blockMod S') m ξ =
        ∑ T ∈ S'.powerset, multiFreqMult (blockFreqs d ps T) m ξ := by
    intro S' hS'
    have hS'P : S' ⊆ ps.P := (Finset.mem_powerset.mp hS').trans hSP
    rw [periodize_eq_multiFreqMult_unitFracSet (ps.blockMod_pos hS'P) hsupp,
      unitFracSet_blockMod_eq_biUnion ps hS'P, multiFreqMult_biUnion_disjoint]
    intro T₁ hT₁ T₂ hT₂ hne
    exact disjoint_blockFreqs ((Finset.mem_powerset.mp hT₁).trans hS'P)
      ((Finset.mem_powerset.mp hT₂).trans hS'P) hne
  symm
  calc ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) * periodize (ps.blockMod S') m ξ
      = ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) *
          ∑ T ∈ S'.powerset, multiFreqMult (blockFreqs d ps T) m ξ :=
        Finset.sum_congr rfl fun S' hS' ↦ by rw [hper S' hS']
    _ = ∑ S' ∈ S.powerset, ∑ T ∈ S.powerset,
          if T ⊆ S' then ((-1 : ℂ) ^ (S.card - S'.card)) *
            multiFreqMult (blockFreqs d ps T) m ξ else 0 := by
        refine Finset.sum_congr rfl fun S' hS' ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext T
        simp only [Finset.mem_powerset, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.trans (Finset.mem_powerset.mp hS'), h⟩, fun h ↦ h.2⟩
    _ = ∑ T ∈ S.powerset,
          (∑ S' ∈ S.powerset.filter (fun S' ↦ T ⊆ S'), (-1 : ℂ) ^ (S.card - S'.card)) *
            multiFreqMult (blockFreqs d ps T) m ξ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_mul]
    _ = ∑ T ∈ S.powerset,
          (if T = S then (1 : ℂ) else 0) * multiFreqMult (blockFreqs d ps T) m ξ := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        congr 1
        have hTS : T ⊆ S := Finset.mem_powerset.mp hT
        by_cases hEq : T = S
        · subst hEq
          have hfilt : T.powerset.filter (fun S' ↦ T ⊆ S') = {T} := by
            ext S'
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
            exact ⟨fun h ↦ Finset.Subset.antisymm h.1 h.2, fun h ↦ by simp [h]⟩
          rw [hfilt, Finset.sum_singleton]
          simp
        · simp only [hEq, ↓reduceIte]
          have hcard_pos : 0 < (S \ T).card := by
            rw [Finset.card_pos, Finset.sdiff_nonempty]
            intro hST
            exact hEq (Finset.Subset.antisymm hTS hST)
          have hsum_alt :
              ∑ S' ∈ S.powerset.filter (fun S' ↦ T ⊆ S'), (-1 : ℂ) ^ (S.card - S'.card) =
                ∑ U ∈ (S \ T).powerset, (-1 : ℂ) ^ U.card := by
            refine Finset.sum_bij (fun S' _ ↦ S \ S') ?_ ?_ ?_ ?_
            · intro S' hS'
              have h := Finset.mem_filter.mp hS'
              rw [Finset.mem_powerset] at h ⊢
              exact Finset.sdiff_subset_sdiff Finset.Subset.rfl h.2
            · intro S₁ h₁ S₂ h₂ hEq'
              have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp h₁).1
              have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp h₂).1
              rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, hEq']
            · intro U hU
              have hUsub : U ⊆ S \ T := Finset.mem_powerset.mp hU
              have hUS : U ⊆ S := hUsub.trans Finset.sdiff_subset
              refine ⟨S \ U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
                fun p hpT ↦ Finset.mem_sdiff.mpr ⟨hTS hpT,
                  fun hpU ↦ (Finset.mem_sdiff.mp (hUsub hpU)).2 hpT⟩⟩,
                Finset.sdiff_sdiff_eq_self hUS⟩
            · intro S' hS'
              have hS'S : S' ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1
              rw [Finset.card_sdiff_of_subset hS'S]
          rw [hsum_alt]
          obtain ⟨p₀, hp₀⟩ : (S \ T).Nonempty := Finset.card_pos.mp hcard_pos
          let R := (S \ T).erase p₀
          have hp₀_notR : p₀ ∉ R := Finset.notMem_erase p₀ _
          have hpow_eq : (S \ T).powerset = R.powerset ∪ R.powerset.image (insert p₀) := by
            rw [← Finset.insert_erase hp₀, Finset.powerset_insert]
          have hpow_disj : Disjoint R.powerset (R.powerset.image (insert p₀)) := by
            rw [Finset.disjoint_left]
            intro U hU hU'
            obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU'
            exact hp₀_notR (Finset.mem_powerset.mp hU (Finset.mem_insert_self p₀ V))
          have hinj : Set.InjOn (insert p₀) (R.powerset : Set (Finset ℕ)) := by
            intro U₁ hU₁ U₂ hU₂ hEq'
            have h1 : p₀ ∉ U₁ := fun h ↦ hp₀_notR (Finset.mem_powerset.mp hU₁ h)
            have h2 : p₀ ∉ U₂ := fun h ↦ hp₀_notR (Finset.mem_powerset.mp hU₂ h)
            have := congrArg (fun W : Finset ℕ ↦ W.erase p₀) hEq'
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
          rw [hpow_eq, Finset.sum_union hpow_disj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun U hU ↦ ?_
          have hp₀_notU : p₀ ∉ U := fun h ↦ hp₀_notR (Finset.mem_powerset.mp hU h)
          rw [Finset.card_insert_of_notMem hp₀_notU, pow_succ]
          ring
    _ = multiFreqMult (blockFreqs d ps S) m ξ := by simp

/-- **Arithmetic orthogonality for `blockFreqs`**:
If `θ t ∈ blockFreqs d ps (S t)` (`t : Fin (2 * r)`) and the signed sum
`∑ j : Fin r, (θ (2j) - θ (2j+1))` lies in `ℤ^d`, then every prime appearing in some `S t`
appears in at least two of the `2r` sets `S t` (`isPairedTuple S`). -/
public theorem isPairedTuple_of_sum_sub_int {d r : ℕ} (ps : PrimeGrid)
    {S : Fin (2 * r) → Finset ℕ} (hSP : ∀ t, S t ⊆ ps.P)
    {θ : Fin (2 * r) → Fin d → ℚ} (hθ : ∀ t, θ t ∈ blockFreqs d ps (S t))
    (hint : ∀ i : Fin d, ∃ k : ℤ,
      ∑ j : Fin r, (θ ⟨2 * j.1, by omega⟩ i - θ ⟨2 * j.1 + 1, by omega⟩ i) = (k : ℚ)) :
    isPairedTuple S := by
  classical
  intro p hp
  obtain ⟨t₀, _, hpt₀⟩ := Finset.mem_biUnion.mp hp
  have hpP : p ∈ ps.P := hSP t₀ hpt₀
  have hpr : Nat.Prime p := ps.hprime p hpP
  by_contra hlt
  have hcard_eq1 : (Finset.univ.filter (fun t : Fin (2 * r) ↦ p ∈ S t)).card = 1 := by
    have hpos : 0 < (Finset.univ.filter (fun t : Fin (2 * r) ↦ p ∈ S t)).card :=
      Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, hpt₀⟩⟩
    omega
  -- Hence `p ∉ S t` for all `t ≠ t₀`
  have hp_unique : ∀ t : Fin (2 * r), t ≠ t₀ → p ∉ S t := by
    intro t hne hpt
    have hsub : ({t₀, t} : Finset (Fin (2 * r))) ⊆
        Finset.univ.filter (fun u : Fin (2 * r) ↦ p ∈ S u) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpt₀⟩
      · obtain rfl := Finset.mem_singleton.mp hu'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpt⟩
    have h2 : 2 ≤ (Finset.univ.filter (fun u : Fin (2 * r) ↦ p ∈ S u)).card := by
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_pair hne.symm] at hc
    omega
  -- Since `p ∈ S t₀ = suppPrimes ps.P (θ t₀)`, pick coordinate `i` with `p ∣ (θ t₀ i).den`.
  have hsupp₀ : suppPrimes ps.P (θ t₀) = S t₀ := ((mem_blockFreqs (hSP t₀)).mp (hθ t₀)).2
  have hp_supp : p ∈ suppPrimes ps.P (θ t₀) := hsupp₀.symm ▸ hpt₀
  obtain ⟨_, i, hpdvd₀⟩ := Finset.mem_filter.mp hp_supp
  -- For every `t ≠ t₀`, `p ∤ (θ t i).den`
  have hp_ndvd : ∀ t : Fin (2 * r), t ≠ t₀ → ¬ p ∣ (θ t i).den := by
    intro t hne hpd
    have hmem : p ∈ suppPrimes ps.P (θ t) := Finset.mem_filter.mpr ⟨hpP, i, hpd⟩
    have hsuppt : suppPrimes ps.P (θ t) = S t := ((mem_blockFreqs (hSP t)).mp (hθ t)).2
    exact hp_unique t hne (hsuppt ▸ hmem)
  -- Clear denominators of all `t ≠ t₀` by multiplying by `M := ∏ t ∈ univ.erase t₀, (θ t i).den`
  let M : ℕ := ∏ t ∈ (Finset.univ : Finset (Fin (2 * r))).erase t₀, (θ t i).den
  have hp_ndvdM : ¬ p ∣ M := by
    intro hdvd
    obtain ⟨t, ht, hpt⟩ := nat_prime_dvd_finset_prod hpr hdvd
    exact hp_ndvd t (Finset.mem_erase.mp ht).1 hpt
  obtain ⟨k, hk⟩ := hint i
  -- Rewrite the signed sum as `∑ t : Fin (2 * r), sign(t) * θ t i = k`
  let sgn (t : Fin (2 * r)) : ℤ := if t.1 % 2 = 0 then 1 else -1
  have hsum_sgn : ∑ t : Fin (2 * r), (sgn t : ℚ) * θ t i = (k : ℚ) := by
    rw [← hk]
    let e2 : Fin r × Fin 2 ≃ Fin (2 * r) :=
      { toFun := fun ⟨j, b⟩ ↦ ⟨2 * j.1 + b.1, by omega⟩
        invFun := fun t ↦ (⟨t.1 / 2, by omega⟩, ⟨t.1 % 2, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun ⟨j, b⟩ ↦ by ext <;> dsimp <;> omega
        right_inv := fun t ↦ by apply Fin.ext; dsimp; omega }
    rw [← e2.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp only [e2, Equiv.coe_fn_mk, Fin.val_zero, add_zero, Fin.val_one, sgn]
    have hmod0 : (2 * j.1) % 2 = 0 := by omega
    have hmod1 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
    simp only [hmod0, hmod1, ↓reduceIte, Int.cast_one, one_mul, Int.cast_neg, neg_one_mul]
    ring
  -- Every term `t ≠ t₀` becomes an integer after multiplying by `M`
  have hterm_int : ∀ t ∈ (Finset.univ : Finset (Fin (2 * r))).erase t₀,
      ∃ z : ℤ, (M : ℚ) * ((sgn t : ℚ) * θ t i) = (z : ℚ) := by
    intro t ht
    have hdvd_t : (θ t i).den ∣ M := Finset.dvd_prod_of_mem _ ht
    obtain ⟨c, hc⟩ := hdvd_t
    refine ⟨(c : ℤ) * sgn t * (θ t i).num, ?_⟩
    have hMq : (M : ℚ) = ((θ t i).den : ℚ) * (c : ℚ) := by exact_mod_cast hc
    calc (M : ℚ) * ((sgn t : ℚ) * θ t i)
        = (c : ℚ) * (sgn t : ℚ) * (θ t i * ((θ t i).den : ℚ)) := by rw [hMq]; ring
      _ = (c : ℚ) * (sgn t : ℚ) * ((θ t i).num : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (((c : ℤ) * sgn t * (θ t i).num : ℤ) : ℚ) := by push_cast; ring
  choose zf hzf using hterm_int
  have hsum_rest : ∃ Z : ℤ,
      ∑ t ∈ (Finset.univ : Finset (Fin (2 * r))).erase t₀,
        (M : ℚ) * ((sgn t : ℚ) * θ t i) = (Z : ℚ) := by
    refine ⟨∑ t ∈ ((Finset.univ : Finset (Fin (2 * r))).erase t₀).attach, zf t.1 t.2, ?_⟩
    rw [← Finset.sum_attach ((Finset.univ : Finset (Fin (2 * r))).erase t₀)]
    push_cast
    exact Finset.sum_congr rfl fun t _ ↦ hzf t.1 t.2
  obtain ⟨Z, hZ⟩ := hsum_rest
  -- Therefore `(M : ℚ) * (sgn t₀ : ℚ) * θ t₀ i = ((M : ℤ) * k - Z : ℤ)`, so `(θ t₀ i).den ∣ M`!
  have hM_mul : (M : ℚ) * ((sgn t₀ : ℚ) * θ t₀ i) = (((M : ℤ) * k - Z : ℤ) : ℚ) := by
    have hmul := congrArg (fun x : ℚ ↦ (M : ℚ) * x) hsum_sgn
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₀), hZ] at hmul
    push_cast
    linarith
  have hsgn_sq : (sgn t₀ : ℤ) * (sgn t₀ : ℤ) = 1 := by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hθ₀_int : (M : ℚ) * θ t₀ i = ((sgn t₀ * ((M : ℤ) * k - Z) : ℤ) : ℚ) := by
    have hmul := congrArg (fun x : ℚ ↦ (sgn t₀ : ℚ) * x) hM_mul
    have hsgn_q : (sgn t₀ : ℚ) * (sgn t₀ : ℚ) = 1 := by exact_mod_cast hsgn_sq
    calc (M : ℚ) * θ t₀ i = ((sgn t₀ : ℚ) * (sgn t₀ : ℚ)) * ((M : ℚ) * θ t₀ i) := by
          rw [hsgn_q, one_mul]
      _ = (sgn t₀ : ℚ) * ((M : ℚ) * ((sgn t₀ : ℚ) * θ t₀ i)) := by ring
      _ = (sgn t₀ : ℚ) * (((M : ℤ) * k - Z : ℤ) : ℚ) := hmul
      _ = ((sgn t₀ * ((M : ℤ) * k - Z) : ℤ) : ℚ) := by push_cast; ring
  -- Deduce `(θ t₀ i).den ∣ M`, contradicting `p ∣ (θ t₀ i).den` and `¬ p ∣ M`!
  have hdvd_M : (θ t₀ i).den ∣ M := by
    set W : ℤ := sgn t₀ * ((M : ℤ) * k - Z)
    have hnum_eq : (M : ℤ) * (θ t₀ i).num = W * ((θ t₀ i).den : ℤ) := by
      have hq : (M : ℚ) * ((θ t₀ i).num : ℚ) = (W : ℚ) * ((θ t₀ i).den : ℚ) := by
        calc (M : ℚ) * ((θ t₀ i).num : ℚ)
            = (M : ℚ) * (θ t₀ i * ((θ t₀ i).den : ℚ)) := by rw [Rat.mul_den_eq_num]
          _ = ((M : ℚ) * θ t₀ i) * ((θ t₀ i).den : ℚ) := by ring
          _ = (W : ℚ) * ((θ t₀ i).den : ℚ) := by rw [hθ₀_int]
      exact_mod_cast hq
    have hcop : IsCoprime ((θ t₀ i).den : ℤ) (θ t₀ i).num :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using (θ t₀ i).reduced.symm)
    have hdvd_int : ((θ t₀ i).den : ℤ) ∣ (M : ℤ) :=
      hcop.dvd_of_dvd_mul_right ⟨W, by linarith⟩
    exact Int.natCast_dvd_natCast.mp hdvd_int
  exact hp_ndvdM (hpdvd₀.trans hdvd_M)

/-! ### 3. Explicit Ionescu–Wainger Frequency Sets -/

/-- Maximum number of large prime factors in the Ionescu–Wainger set for parameter `ρ > 0`. -/
noncomputable def iwMaxLayer (ρ : ℝ) : ℕ :=
  Nat.ceil (4 / ρ) + 1

/-- Prime-size cutoff `⌊N^(ρ/4)⌋` separating small primes from large primes. -/
noncomputable def iwCutoff (N : ℕ) (ρ : ℝ) : ℕ :=
  Nat.floor ((N : ℝ) ^ (ρ / 4))

/-- Small-prime product modulus `Q₀(N, ρ) = ∏_{p ≤ ⌊N^(ρ/4)⌋, p prime} p^(⌊log_p N⌋)`. -/
noncomputable def smallPrimeMod (N : ℕ) (ρ : ℝ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 (iwCutoff N ρ)).filter Nat.Prime, p ^ (Nat.log p N)

/-- Set of large primes `p ∈ (⌊N^(ρ/4)⌋, N]`. -/
noncomputable def largePrimes (N : ℕ) (ρ : ℝ) : Finset ℕ :=
  (Finset.Icc (iwCutoff N ρ + 1) N).filter Nat.Prime

/-- Prime-power modulus `p^(max 1 ⌊log_p N⌋)` assigned to a large prime `p ≤ N`. -/
def primePowMod (N p : ℕ) : ℕ :=
  p ^ max 1 (Nat.log p N)

/-- The canonical Ionescu–Wainger prime-power system at scale `N` and parameter `ρ > 0`. -/
noncomputable def iwPrimeSystem (N : ℕ) (ρ : ℝ) : PrimeGrid where
  Q₀ := smallPrimeMod N ρ
  hQ₀ := Finset.prod_pos fun p hp ↦ pow_pos (Finset.mem_filter.mp hp).2.pos _
  P := largePrimes N ρ
  q := primePowMod N
  hprime := fun _ hp ↦ (Finset.mem_filter.mp hp).2
  hcop₀ := fun p hp hdvd ↦ by
    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp_gt : iwCutoff N ρ < p := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega
    obtain ⟨p', hp', hpdvd'⟩ := nat_prime_dvd_finset_prod hpr hdvd
    have hp'_le : p' ≤ iwCutoff N ρ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp').1).2
    have hpr' : Nat.Prime p' := (Finset.mem_filter.mp hp').2
    have hpeq : p = p' :=
      (Nat.prime_dvd_prime_iff_eq hpr hpr').mp (hpr.dvd_of_dvd_pow hpdvd')
    omega
  hq_pow := fun _ _ ↦ ⟨max 1 (Nat.log _ N), le_max_left _ _, rfl⟩

/-- The `k`-th layer of the Ionescu–Wainger frequency set: union of `blockFreqs` over all
`k`-element subsets of `largePrimes N ρ`. -/
noncomputable def iwLayer (d N : ℕ) (ρ : ℝ) (k : ℕ) : Finset (Fin d → ℚ) :=
  ((largePrimes N ρ).powersetCard k).biUnion (blockFreqs d (iwPrimeSystem N ρ))

/-- The explicit Ionescu–Wainger frequency set `U_N^ρ ⊆ [0, 1)^d`. -/
noncomputable def iwSet (d N : ℕ) (ρ : ℝ) : Finset (Fin d → ℚ) :=
  (Finset.range (iwMaxLayer ρ + 1)).biUnion (iwLayer d N ρ)

/-- Every rational `θ ∈ [0, 1)^d` whose coordinates have a common denominator `1 ≤ q ≤ N`
belongs to `iwSet d N ρ`. -/
public theorem mem_iwSet_of_denom_le {d N : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {θ : Fin d → ℚ} (h0 : ∀ i, 0 ≤ θ i) (hlt : ∀ i, θ i < 1)
    {q : ℕ} (hq1 : 1 ≤ q) (hqN : q ≤ N) (hden : ∀ i, (θ i).den ∣ q) :
    θ ∈ iwSet d N ρ := by
  classical
  let S : Finset ℕ := (largePrimes N ρ).filter fun p ↦ p ∣ q
  have hSP : S ⊆ (iwPrimeSystem N ρ).P := Finset.filter_subset _ _
  have hmod_pos : 0 < (iwPrimeSystem N ρ).blockMod S := (iwPrimeSystem N ρ).blockMod_pos hSP
  have hq_dvd : q ∣ (iwPrimeSystem N ρ).blockMod S := by
    rw [← Nat.factorization_le_iff_dvd (by omega) hmod_pos.ne']
    intro p
    by_cases hp : p ∈ q.primeFactors
    · have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
      have hp_leN : p ≤ N := (Nat.le_of_dvd (by omega) hpdvd).trans hqN
      have hpow_le : p ^ (q.factorization p) ≤ N :=
        (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd q p)).trans hqN
      have hfac_le : q.factorization p ≤ Nat.log p N :=
        Nat.le_log_of_pow_le hpr.one_lt hpow_le
      have hpow_dvd : p ^ (q.factorization p) ∣ (iwPrimeSystem N ρ).blockMod S := by
        by_cases hcut : p ≤ iwCutoff N ρ
        · have hp_small : p ∈ (Finset.Icc 1 (iwCutoff N ρ)).filter Nat.Prime :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hcut⟩, hpr⟩
          have hd1 : p ^ (q.factorization p) ∣ p ^ (Nat.log p N) :=
            Nat.pow_dvd_pow p hfac_le
          have hd2 : p ^ (Nat.log p N) ∣ smallPrimeMod N ρ :=
            Finset.dvd_prod_of_mem _ hp_small
          exact (hd1.trans hd2).trans (dvd_mul_right _ _)
        · have hpS : p ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_leN⟩, hpr⟩, hpdvd⟩
          have hd1 : p ^ (q.factorization p) ∣ primePowMod N p :=
            Nat.pow_dvd_pow p (hfac_le.trans (le_max_right _ _))
          have hd2 : primePowMod N p ∣ ∏ p' ∈ S, primePowMod N p' :=
            Finset.dvd_prod_of_mem _ hpS
          exact (hd1.trans hd2).trans (dvd_mul_left _ _)
      have hle_fac :=
        (Nat.factorization_le_iff_dvd (pow_pos hpr.pos _).ne' hmod_pos.ne').mpr hpow_dvd p
      simpa [hpr.factorization_pow] using hle_fac
    · have h0fac : q.factorization p = 0 := by
        by_contra hne
        exact hp (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors
          (Finsupp.mem_support_iff.mpr hne), Nat.dvd_of_mem_primeFactors
          (Finsupp.mem_support_iff.mpr hne), by omega⟩)
      rw [h0fac]
      exact Nat.zero_le _
  have hScard : S.card ≤ iwMaxLayer ρ := by
    have hprod_dvd : ∏ p ∈ S, p ∣ q :=
      Finset.prod_primes_dvd q
        (fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.prime)
        fun p hp ↦ (Finset.mem_filter.mp hp).2
    have hprod_le : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.le_of_dvd (by omega) hprod_dvd).trans hqN
    by_cases hN2 : N = 1
    · subst hN2
      have hSempty : S = ∅ := by
        ext p
        simp only [S, largePrimes, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
          iff_false, not_and]
        intro h _
        have hcut1 : 1 ≤ iwCutoff 1 ρ := by
          simp [iwCutoff]
        omega
      simp [hSempty]
    · have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
      have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
      have hbase_le : ((N : ℝ) ^ (ρ / 4)) ^ S.card ≤ (N : ℝ) := by
        calc ((N : ℝ) ^ (ρ / 4)) ^ S.card
            = ∏ _p ∈ S, (N : ℝ) ^ (ρ / 4) := by rw [Finset.prod_const]
          _ ≤ ∏ p ∈ S, (p : ℝ) := by
              gcongr with p hp
              have hp_gt : iwCutoff N ρ + 1 ≤ p :=
                (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
              have hfl : (N : ℝ) ^ (ρ / 4) < (iwCutoff N ρ : ℝ) + 1 :=
                Nat.lt_floor_add_one _
              exact hfl.le.trans (by exact_mod_cast hp_gt)
          _ = ((∏ p ∈ S, p : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (N : ℝ) := hprod_le
      have hlog_ineq : (S.card : ℝ) * ((ρ / 4) * Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
        have h1 := Real.log_le_log (pow_pos (Real.rpow_pos_of_pos (by positivity) _) _) hbase_le
        rwa [Real.log_pow, Real.log_rpow (by positivity)] at h1
      have hcard_real : (S.card : ℝ) ≤ 4 / ρ := by
        have h2 : (S.card : ℝ) * (ρ / 4) ≤ 1 := by
          nlinarith
        rw [le_div_iff₀ hρ]
        linarith
      have hceil : (S.card : ℝ) ≤ (Nat.ceil (4 / ρ) : ℝ) := hcard_real.trans (Nat.le_ceil _)
      have hnat : S.card ≤ Nat.ceil (4 / ρ) := by exact_mod_cast hceil
      exact hnat.trans (Nat.le_succ _)
  have hθ_u : θ ∈ unitFracSet d ((iwPrimeSystem N ρ).blockMod S) :=
    (mem_unitFracSet hmod_pos).mpr fun i ↦ ⟨h0 i, hlt i, (hden i).trans hq_dvd⟩
  rw [unitFracSet_blockMod_eq_biUnion (iwPrimeSystem N ρ) hSP] at hθ_u
  obtain ⟨T, hTS, hθT⟩ := Finset.mem_biUnion.mp hθ_u
  have hTS' : T ⊆ S := Finset.mem_powerset.mp hTS
  have hTcard : T.card ≤ iwMaxLayer ρ := (Finset.card_le_card hTS').trans hScard
  refine Finset.mem_biUnion.mpr ⟨T.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hTcard), ?_⟩
  exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨hTS'.trans hSP, rfl⟩, hθT⟩

/-- Negation symmetry modulo `ℤ^d` of `iwSet d N ρ`. -/
public theorem iwSet_symm {d N : ℕ} {ρ : ℝ} {θ : Fin d → ℚ} (hθ : θ ∈ iwSet d N ρ) :
    (fun i ↦ if θ i = 0 then 0 else 1 - θ i) ∈ iwSet d N ρ := by
  obtain ⟨k, hk, hθk⟩ := Finset.mem_biUnion.mp hθ
  obtain ⟨S, hS, hθS⟩ := Finset.mem_biUnion.mp hθk
  have hSP : S ⊆ (iwPrimeSystem N ρ).P := (Finset.mem_powersetCard.mp hS).1
  refine Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_biUnion.mpr ⟨S, hS, ?_⟩⟩
  let θ' : Fin d → ℚ := fun i ↦ if θ i = 0 then 0 else 1 - θ i
  have hden_sub : ∀ x : ℚ, (1 - x).den ∣ x.den := by
    intro x
    have hmul : (x.den : ℚ) * (1 - x) = (((x.den : ℤ) - x.num : ℤ) : ℚ) := by
      calc (x.den : ℚ) * (1 - x) = (x.den : ℚ) - x * (x.den : ℚ) := by ring
        _ = (x.den : ℚ) - (x.num : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (((x.den : ℤ) - x.num : ℤ) : ℚ) := by push_cast; ring
    have hnum_eq : (x.den : ℤ) * (1 - x).num = ((x.den : ℤ) - x.num) * ((1 - x).den : ℤ) := by
      have hq : (x.den : ℚ) * ((1 - x).num : ℚ) =
          (((x.den : ℤ) - x.num : ℤ) : ℚ) * ((1 - x).den : ℚ) := by
        calc (x.den : ℚ) * ((1 - x).num : ℚ)
            = (x.den : ℚ) * ((1 - x) * ((1 - x).den : ℚ)) := by rw [Rat.mul_den_eq_num]
          _ = ((x.den : ℚ) * (1 - x)) * ((1 - x).den : ℚ) := by ring
          _ = (((x.den : ℤ) - x.num : ℤ) : ℚ) * ((1 - x).den : ℚ) := by rw [hmul]
      exact_mod_cast hq
    have hcop : IsCoprime ((1 - x).den : ℤ) (1 - x).num :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using (1 - x).reduced.symm)
    exact Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_right ⟨(x.den : ℤ) - x.num, by linarith⟩)
  have hden_eq : ∀ i : Fin d, (θ' i).den = (θ i).den := by
    intro i
    dsimp only [θ']
    split_ifs with h0
    · simp [h0]
    · exact Nat.dvd_antisymm (hden_sub (θ i))
        (by have h := hden_sub (1 - θ i); rwa [sub_sub_cancel] at h)
  have hmem_u : θ ∈ unitFracSet d ((iwPrimeSystem N ρ).blockMod S) :=
    (Finset.mem_filter.mp hθS).1
  have hsupp_eq : suppPrimes (iwPrimeSystem N ρ).P θ' = suppPrimes (iwPrimeSystem N ρ).P θ := by
    ext p
    simp only [suppPrimes, Finset.mem_filter, hden_eq]
  refine Finset.mem_filter.mpr ⟨(mem_unitFracSet ((iwPrimeSystem N ρ).blockMod_pos hSP)).mpr
    fun i ↦ ?_, hsupp_eq.trans (Finset.mem_filter.mp hθS).2⟩
  obtain ⟨h0, hlt, hdvd⟩ := (mem_unitFracSet ((iwPrimeSystem N ρ).blockMod_pos hSP)).mp hmem_u i
  refine ⟨?_, ?_, (hden_eq i).symm ▸ hdvd⟩
  · split_ifs <;> linarith
  · split_ifs with hzero
    · norm_num
    · have hpos : 0 < θ i := lt_of_le_of_ne h0 (Ne.symm hzero)
      linarith

/-- Subexponential modulus bound for blocks `S ⊆ largePrimes N ρ` with `S.card ≤ iwMaxLayer ρ`. -/
public theorem exists_iwSet_denom_bound {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C_exp : ℝ≥0, 0 < C_exp ∧
      ∀ (N : ℕ), 1 ≤ N →
        ∀ S ⊆ largePrimes N ρ, S.card ≤ iwMaxLayer ρ →
          ((iwPrimeSystem N ρ).blockMod S : ℝ) ≤ Real.exp ((C_exp : ℝ) * (N : ℝ) ^ ρ) := by
  let D : ℕ := iwMaxLayer ρ
  let C_val : ℝ := 4 / ρ + (D : ℝ) / ρ + 1
  have hC_pos : 0 < C_val := by positivity
  refine ⟨⟨C_val, hC_pos.le⟩, hC_pos, fun N hN S hSP hScard ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_le : ∀ (α : ℝ), 0 < α → Real.log (N : ℝ) ≤ (N : ℝ) ^ α / α := by
    intro α hα
    have h1 : Real.log ((N : ℝ) ^ α) ≤ (N : ℝ) ^ α - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos α)
    rw [Real.log_rpow hNpos] at h1
    rw [le_div_iff₀ hα]
    linarith
  have hsmall_le : (smallPrimeMod N ρ : ℝ) ≤ (N : ℝ) ^ (iwCutoff N ρ) := by
    have hterm : ∀ p ∈ (Finset.Icc 1 (iwCutoff N ρ)).filter Nat.Prime, p ^ (Nat.log p N) ≤ N := by
      intro p _
      exact Nat.pow_log_le_self p (by omega)
    have hprod_le : smallPrimeMod N ρ ≤
        N ^ ((Finset.Icc 1 (iwCutoff N ρ)).filter Nat.Prime).card := by
      calc smallPrimeMod N ρ
          = ∏ p ∈ (Finset.Icc 1 (iwCutoff N ρ)).filter Nat.Prime, p ^ (Nat.log p N) := rfl
        _ ≤ ∏ _p ∈ (Finset.Icc 1 (iwCutoff N ρ)).filter Nat.Prime, N :=
            Finset.prod_le_prod fun p hp ↦ hterm p hp
        _ = N ^ ((Finset.Icc 1 (iwCutoff N ρ)).filter Nat.Prime).card := by rw [Finset.prod_const]
    have hcard_le : ((Finset.Icc 1 (iwCutoff N ρ)).filter Nat.Prime).card ≤ iwCutoff N ρ := by
      calc ((Finset.Icc 1 (iwCutoff N ρ)).filter Nat.Prime).card
          ≤ (Finset.Icc 1 (iwCutoff N ρ)).card := Finset.card_filter_le _ _
        _ = iwCutoff N ρ := by simp
    have hnat : smallPrimeMod N ρ ≤ N ^ iwCutoff N ρ :=
      hprod_le.trans (Nat.pow_le_pow_right (by omega) hcard_le)
    exact_mod_cast hnat
  have hlarge_le : ((∏ p ∈ S, primePowMod N p : ℕ) : ℝ) ≤ (N : ℝ) ^ D := by
    have hterm : ∀ p ∈ S, primePowMod N p ≤ N := by
      intro p hp
      have hpL := hSP hp
      have hp_leN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpL).1).2
      dsimp only [primePowMod]
      rcases le_total 1 (Nat.log p N) with h1 | h1
      · rw [max_eq_right h1]
        exact Nat.pow_log_le_self p (by omega)
      · rw [max_eq_left h1, pow_one]
        exact hp_leN
    have hprod_le : ∏ p ∈ S, primePowMod N p ≤ N ^ S.card := by
      calc ∏ p ∈ S, primePowMod N p
          ≤ ∏ _p ∈ S, N := Finset.prod_le_prod fun p hp ↦ hterm p hp
        _ = N ^ S.card := by rw [Finset.prod_const]
    have hnat : ∏ p ∈ S, primePowMod N p ≤ N ^ D :=
      hprod_le.trans (Nat.pow_le_pow_right (by omega) hScard)
    exact_mod_cast hnat
  have hblock_le : ((iwPrimeSystem N ρ).blockMod S : ℝ) ≤ (N : ℝ) ^ (iwCutoff N ρ + D) := by
    change ((smallPrimeMod N ρ * ∏ p ∈ S, primePowMod N p : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul, pow_add]
    exact mul_le_mul hsmall_le hlarge_le (by positivity) (by positivity)
  have hpow_exp : (N : ℝ) ^ (iwCutoff N ρ + D) =
      Real.exp (((iwCutoff N ρ : ℝ) + (D : ℝ)) * Real.log (N : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hNpos]
    congr 1; push_cast; ring
  refine hblock_le.trans (hpow_exp ▸ Real.exp_le_exp.mpr ?_)
  have hcut_le : (iwCutoff N ρ : ℝ) ≤ (N : ℝ) ^ (ρ / 4) :=
    Nat.floor_le (Real.rpow_nonneg hNpos.le _)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have h1 : (iwCutoff N ρ : ℝ) * Real.log (N : ℝ) ≤ (4 / ρ) * (N : ℝ) ^ ρ := by
    have hlog4 := hlog_le (ρ / 4) (by positivity)
    have hhalf : (N : ℝ) ^ (ρ / 4) * (N : ℝ) ^ (ρ / 4) ≤ (N : ℝ) ^ ρ := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    calc (iwCutoff N ρ : ℝ) * Real.log (N : ℝ)
        ≤ (N : ℝ) ^ (ρ / 4) * ((N : ℝ) ^ (ρ / 4) / (ρ / 4)) :=
          mul_le_mul hcut_le hlog4 hlog_nn (Real.rpow_nonneg hNpos.le _)
      _ = (4 / ρ) * ((N : ℝ) ^ (ρ / 4) * (N : ℝ) ^ (ρ / 4)) := by ring
      _ ≤ (4 / ρ) * (N : ℝ) ^ ρ :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
  have h2 : (D : ℝ) * Real.log (N : ℝ) ≤ ((D : ℝ) / ρ) * (N : ℝ) ^ ρ := by
    have hlogρ := hlog_le ρ hρ
    calc (D : ℝ) * Real.log (N : ℝ)
        ≤ (D : ℝ) * ((N : ℝ) ^ ρ / ρ) :=
          mul_le_mul_of_nonneg_left hlogρ (Nat.cast_nonneg _)
      _ = ((D : ℝ) / ρ) * (N : ℝ) ^ ρ := by ring
  change ((iwCutoff N ρ : ℝ) + (D : ℝ)) * Real.log (N : ℝ) ≤ C_val * (N : ℝ) ^ ρ
  dsimp only [C_val]
  nlinarith [Real.rpow_nonneg hNpos.le ρ]

end MeasureTheory.IonescuWainger

