module

public import PaperLib.InformationTheory.ListDecodableDeletionCode.MaskedConcentration

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Large-Alphabet Random-Word LCS Concentration and High-Noise Deletion Codes

This module completes the monotone corridor covering upper-tail bound and establishes exponential
concentration around `2 * m / √k` for the longest common subsequence length `wordLcsLen u v` of two
independent uniformly random words `u, v : Fin m → α` over a large alphabet `α`
(`k = Fintype.card α`) when `√k` and `m / √k` are sufficiently large (Kiwi, Loebl, and Matoušek
2004, Theorem 1), together with its probabilistic consequence for high-noise `(1 - ε)`-deletion
codes of positive rate `Ω(ε / log₂(1 / ε))` over alphabets of size `Θ(1 / ε ^ 2)`.

## Main declarations

* `TauCeti.kiwi_loebl_matousek_wordLcsLen`: exponential concentration
  `Pr[|wordLcsLen u v - 2 * m / √k| ≥ γ * m / √k] ≤ exp (- c * m / √k)` for independent uniform
  words `u, v : Fin m → α`.
* `TauCeti.exists_highNoise_fracDeletionCode_sqrt_alphabet`: existence of `(1 - ε)`-deletion codes
  over alphabets of size in `[(4 / ε) ^ 2, 2 * (4 / ε) ^ 2]` achieving normalized rate at least
  `c₀ * (ε / log₂(1 / ε))` for every `m ≥ 1`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Monotone Corridor Covering and Upper Tail -/

section CorridorUpperTail

private abbrev CorridorTuple (K P : ℕ) :=
  (Fin K → Bool) × (Fin K → Fin P) × (Fin K → Fin P) × (Fin K → Fin P) × (Fin K → Fin P)

private def IsValidCorridor {K P : ℕ} (R : ℕ) (q : CorridorTuple K P) : Prop :=
  Monotone q.2.1 ∧ Monotone q.2.2.1 ∧ Monotone q.2.2.2.1 ∧ Monotone q.2.2.2.2 ∧
  (∀ s : Fin K, q.1 s = true →
    (q.2.1 s).1 ≤ (q.2.2.1 s).1 ∧ (q.2.2.1 s).1 < (q.2.1 s).1 + R ∧
    (q.2.2.2.1 s).1 ≤ (q.2.2.2.2 s).1 ∧ (q.2.2.2.2 s).1 < (q.2.2.2.1 s).1 + R) ∧
  (∀ s₁ s₂ : Fin K, s₁ < s₂ → q.1 s₁ = true → q.1 s₂ = true →
    (q.2.2.1 s₁).1 ≤ (q.2.1 s₂).1 ∧ (q.2.2.2.2 s₁).1 ≤ (q.2.2.2.1 s₂).1)

private def corridorMask {m K P : ℕ} (d : ℕ) (q : CorridorTuple K P) :
    Fin m → Fin m → Bool :=
  fun i j ↦ decide (∃ s : Fin K, q.1 s = true ∧
    (q.2.1 s).1 * d ≤ i.1 ∧ i.1 < ((q.2.2.1 s).1 + 1) * d ∧
    (q.2.2.2.1 s).1 * d ≤ j.1 ∧ j.1 < ((q.2.2.2.2 s).1 + 1) * d)

private lemma card_monotone_fin_le (K P : ℕ) :
    (Finset.univ.filter (fun f : Fin K → Fin P ↦ Monotone f)).card ≤ 2 ^ (P + K) := by
  let enc (f : Fin K → Fin P) : Finset (Fin (P + K)) :=
    Finset.univ.image (fun s : Fin K ↦ (⟨(f s).1 + s.1, by omega⟩ : Fin (P + K)))
  have hinj : Set.InjOn enc (Finset.univ.filter (fun f : Fin K → Fin P ↦ Monotone f) : Set _) := by
    intro f₁ hf₁ f₂ hf₂ heq
    have hm₁ : Monotone f₁ := (Finset.mem_filter.mp hf₁).2
    have hm₂ : Monotone f₂ := (Finset.mem_filter.mp hf₂).2
    by_contra hne
    have hdiff : (Finset.univ.filter (fun s : Fin K ↦ f₁ s ≠ f₂ s)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne; funext s
      by_contra hs
      have : s ∈ (∅ : Finset (Fin K)) := hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
      exact Finset.notMem_empty s this
    let s₀ := (Finset.univ.filter (fun s : Fin K ↦ f₁ s ≠ f₂ s)).min' hdiff
    have hs₀_ne : f₁ s₀ ≠ f₂ s₀ :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hdiff)).2
    have hmin_eq : ∀ s < s₀, f₁ s = f₂ s := by
      intro s hs
      by_contra hns
      exact not_le.mpr hs (Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hns⟩))
    rcases lt_or_gt_of_ne hs₀_ne with hlt | hgt
    · have hmem : (⟨(f₁ s₀).1 + s₀.1, by omega⟩ : Fin (P + K)) ∈ enc f₂ := by
        rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ s₀)
      rcases Finset.mem_image.mp hmem with ⟨s, _, hs_eq⟩
      have hval : (f₂ s).1 + s.1 = (f₁ s₀).1 + s₀.1 := congrArg Fin.val hs_eq
      rcases lt_or_ge s s₀ with hslt | hsge
      · have heq_s : (f₂ s).1 = (f₁ s).1 := congrArg Fin.val (hmin_eq s hslt).symm
        have hle_s : (f₁ s).1 ≤ (f₁ s₀).1 := hm₁ hslt.le
        omega
      · have hle_s : (f₂ s₀).1 ≤ (f₂ s).1 := hm₂ hsge
        have hlt_val : (f₁ s₀).1 < (f₂ s₀).1 := hlt
        omega
    · have hmem : (⟨(f₂ s₀).1 + s₀.1, by omega⟩ : Fin (P + K)) ∈ enc f₁ := by
        rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ s₀)
      rcases Finset.mem_image.mp hmem with ⟨s, _, hs_eq⟩
      have hval : (f₁ s).1 + s.1 = (f₂ s₀).1 + s₀.1 := congrArg Fin.val hs_eq
      rcases lt_or_ge s s₀ with hslt | hsge
      · have heq_s : (f₁ s).1 = (f₂ s).1 := congrArg Fin.val (hmin_eq s hslt)
        have hle_s : (f₂ s).1 ≤ (f₂ s₀).1 := hm₂ hslt.le
        omega
      · have hle_s : (f₁ s₀).1 ≤ (f₁ s).1 := hm₁ hsge
        have hlt_val : (f₂ s₀).1 < (f₁ s₀).1 := hgt
        omega
  exact (Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq (by simp)

private lemma card_validCorridor_le (K P R : ℕ)
    [DecidablePred (IsValidCorridor (K := K) (P := P) R)] :
    (Finset.univ.filter (IsValidCorridor (K := K) (P := P) R)).card ≤ 2 ^ (4 * P + 5 * K) := by
  let M : Finset (Fin K → Fin P) := Finset.univ.filter (fun f : Fin K → Fin P ↦ Monotone f)
  let B : Finset (Fin K → Bool) := Finset.univ
  have hsub : Finset.univ.filter (IsValidCorridor (K := K) (P := P) R) ⊆
      B ×ˢ (M ×ˢ (M ×ˢ (M ×ˢ M))) := by
    intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2, h3, h4, _, _⟩
    simp [B, M, h1, h2, h3, h4]
  calc
    (Finset.univ.filter (IsValidCorridor (K := K) (P := P) R)).card
      ≤ (B ×ˢ (M ×ˢ (M ×ˢ (M ×ˢ M)))).card := Finset.card_le_card hsub
    _ = 2 ^ K * (M.card * (M.card * (M.card * M.card))) := by simp [B]
    _ ≤ 2 ^ K * (2 ^ (P + K) * (2 ^ (P + K) * (2 ^ (P + K) * 2 ^ (P + K)))) := by
        gcongr; exacts [card_monotone_fin_le K P, card_monotone_fin_le K P,
          card_monotone_fin_le K P, card_monotone_fin_le K P]
    _ = 2 ^ (4 * P + 5 * K) := by
        simp only [← pow_add]; congr 1; omega

private lemma sum_active_span_le {K P : ℕ} (act : Fin K → Bool) (a uM : Fin K → Fin P)
    (hle : ∀ s : Fin K, act s = true → (a s).1 ≤ (uM s).1)
    (hstep : ∀ s₁ s₂ : Fin K, s₁ < s₂ → act s₁ = true → act s₂ = true → (uM s₁).1 ≤ (a s₂).1) :
    (∑ s ∈ Finset.univ.filter (fun s ↦ act s = true), ((uM s).1 - (a s).1 + 1)) ≤ P + K := by
  let A : Finset (Fin K) := Finset.univ.filter (fun s ↦ act s = true)
  have hind : ∀ n : ℕ, ∀ S : Finset (Fin K), S.card = n → S ⊆ A →
      ∀ hS : S.Nonempty, (∑ s ∈ S, ((uM s).1 - (a s).1)) ≤ (uM (S.max' hS)).1 := by
    intro n
    induction n with
    | zero =>
      intro S hcard _ hS
      exact absurd hcard (Finset.Nonempty.card_pos hS).ne'
    | succ n ih =>
      intro S hcard hSA hS
      let mStar := S.max' hS
      have hmStar_mem : mStar ∈ S := Finset.max'_mem S hS
      have hmStar_act : act mStar = true := (Finset.mem_filter.mp (hSA hmStar_mem)).2
      rw [← Finset.add_sum_erase S _ hmStar_mem]
      set S' := S.erase mStar
      rcases S'.eq_empty_or_nonempty with hS'0 | hS'ne
      · rw [hS'0, Finset.sum_empty, add_zero]
        dsimp [mStar]; omega
      · have hcard' : S'.card = n := by
          have hc : S'.card = S.card - 1 := Finset.card_erase_of_mem hmStar_mem
          omega
        have hS'A : S' ⊆ A := (Finset.erase_subset _ _).trans hSA
        let m' := S'.max' hS'ne
        have h1 : (∑ s ∈ S', ((uM s).1 - (a s).1)) ≤ (uM m').1 := ih S' hcard' hS'A hS'ne
        have hm'_mem : m' ∈ S' := Finset.max'_mem S' hS'ne
        have hm'_ne : m' ≠ mStar := (Finset.mem_erase.mp hm'_mem).1
        have hm'_le : m' ≤ mStar := Finset.le_max' S m' (Finset.mem_erase.mp hm'_mem).2
        have hm'_lt : m' < mStar := lt_of_le_of_ne hm'_le hm'_ne
        have hm'_act : act m' = true := (Finset.mem_filter.mp (hS'A hm'_mem)).2
        have hlink : (uM m').1 ≤ (a mStar).1 := hstep m' mStar hm'_lt hm'_act hmStar_act
        have ha_le : (a mStar).1 ≤ (uM mStar).1 := hle mStar hmStar_act
        have hgoal : (uM mStar).1 - (a mStar).1 + ∑ x ∈ S', ((uM x).1 - (a x).1) ≤
            (uM mStar).1 := by omega
        exact hgoal
  have hsum_diff : (∑ s ∈ A, ((uM s).1 - (a s).1)) ≤ P := by
    rcases A.eq_empty_or_nonempty with hA0 | hAne
    · rw [hA0, Finset.sum_empty]; exact Nat.zero_le P
    · exact (hind A.card A rfl Subset.rfl hAne).trans (uM (A.max' hAne)).2.le
  have hsum_one : (∑ _ ∈ A, 1) ≤ K := by
    simpa using (Finset.card_le_univ A).trans_eq (Fintype.card_fin K)
  rw [Finset.sum_add_distrib]
  exact Nat.add_le_add hsum_diff hsum_one

private lemma slab_endpoints_monotone {ℓ K P R : ℕ} (hP : 0 < P)
    {u v : Fin ℓ → ℕ} (hu_lt : ∀ t, u t < P) (hu_mono : Monotone u) :
    Monotone (fun s : Fin K ↦
      if h : (Finset.univ.filter (fun t : Fin ℓ ↦ s.1 * R ≤ u t + v t)).Nonempty then
        (⟨u ((Finset.univ.filter (fun t : Fin ℓ ↦ s.1 * R ≤ u t + v t)).min' h), hu_lt _⟩ : Fin P)
      else ⟨P - 1, by omega⟩) ∧
    Monotone (fun s : Fin K ↦
      if h : (Finset.univ.filter (fun t : Fin ℓ ↦ u t + v t < (s.1 + 1) * R)).Nonempty then
        (⟨u ((Finset.univ.filter (fun t : Fin ℓ ↦ u t + v t < (s.1 + 1) * R)).max' h),
          hu_lt _⟩ : Fin P)
      else ⟨0, hP⟩) := by
  let Sge (s : Fin K) : Finset (Fin ℓ) := Finset.univ.filter (fun t ↦ s.1 * R ≤ u t + v t)
  let Tlt (s : Fin K) : Finset (Fin ℓ) := Finset.univ.filter (fun t ↦ u t + v t < (s.1 + 1) * R)
  have hSge_anti : ∀ {s₁ s₂ : Fin K}, s₁ ≤ s₂ → Sge s₂ ⊆ Sge s₁ := by
    intro s₁ s₂ hs t ht
    have h1 : s₁.1 * R ≤ s₂.1 * R := Nat.mul_le_mul_right R hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1.trans (Finset.mem_filter.mp ht).2⟩
  have hTlt_mono : ∀ {s₁ s₂ : Fin K}, s₁ ≤ s₂ → Tlt s₁ ⊆ Tlt s₂ := by
    intro s₁ s₂ hs t ht
    have h1 : (s₁.1 + 1) * R ≤ (s₂.1 + 1) * R :=
      Nat.mul_le_mul_right R (Nat.add_le_add_right hs 1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, (Finset.mem_filter.mp ht).2.trans_le h1⟩
  constructor
  · intro s₁ s₂ hs
    change (if h : (Sge s₁).Nonempty then (⟨u ((Sge s₁).min' h), hu_lt _⟩ : Fin P)
        else ⟨P - 1, by omega⟩) ≤
      (if h : (Sge s₂).Nonempty then ⟨u ((Sge s₂).min' h), hu_lt _⟩ else ⟨P - 1, by omega⟩)
    by_cases h2 : (Sge s₂).Nonempty
    · have h1 : (Sge s₁).Nonempty := h2.mono (hSge_anti hs)
      simp only [h1, h2, ↓reduceDIte, Fin.mk_le_mk]
      exact hu_mono (Finset.min'_le _ _ (hSge_anti hs (Finset.min'_mem _ h2)))
    · by_cases h1 : (Sge s₁).Nonempty <;> simp only [h1, h2, ↓reduceDIte, Fin.mk_le_mk]
      · have := hu_lt ((Sge s₁).min' h1); omega
      · exact le_rfl
  · intro s₁ s₂ hs
    change (if h : (Tlt s₁).Nonempty then (⟨u ((Tlt s₁).max' h), hu_lt _⟩ : Fin P)
        else ⟨0, hP⟩) ≤
      (if h : (Tlt s₂).Nonempty then ⟨u ((Tlt s₂).max' h), hu_lt _⟩ else ⟨0, hP⟩)
    by_cases h1 : (Tlt s₁).Nonempty
    · have h2 : (Tlt s₂).Nonempty := h1.mono (hTlt_mono hs)
      simp only [h1, h2, ↓reduceDIte, Fin.mk_le_mk]
      exact hu_mono (Finset.le_max' _ _ (hTlt_mono hs (Finset.max'_mem _ h1)))
    · by_cases h2 : (Tlt s₂).Nonempty <;> simp [h1, h2]

private lemma exists_validCorridor_ge {m k d R : ℕ} (hd : 1 ≤ d) (hR : 1 ≤ R)
    (ω : Fin m ⊕ Fin m → Fin k) :
    ∃ q : CorridorTuple ((2 * (m / d + 1)) / R + 1) (m / d + 1),
      IsValidCorridor R q ∧
      maskedWordLcs (fun _ _ ↦ true) ω ≤ maskedWordLcs (corridorMask d q) ω := by
  set P : ℕ := m / d + 1
  set K : ℕ := (2 * P) / R + 1
  have hP_pos : 0 < P := Nat.succ_pos _
  set ℓ : ℕ := maskedWordLcs (fun _ _ ↦ true) ω
  have hℓ_grid : ℓ ≤ gridLcsLen (fun i j ↦ true && decide (ω (Sum.inl i) = ω (Sum.inr j))) := by
    dsimp [ℓ]; rw [maskedWordLcs_def]
  rcases le_gridLcsLen_iff.mp hℓ_grid with ⟨f, g, hf, hg, hfg⟩
  let u (t : Fin ℓ) : ℕ := (f t).1 / d
  let v (t : Fin ℓ) : ℕ := (g t).1 / d
  have hu_lt : ∀ t : Fin ℓ, u t < P := fun t ↦
    Nat.lt_succ_of_le (Nat.div_le_div_right (f t).2.le)
  have hv_lt : ∀ t : Fin ℓ, v t < P := fun t ↦
    Nat.lt_succ_of_le (Nat.div_le_div_right (g t).2.le)
  have hslab_lt : ∀ t : Fin ℓ, (u t + v t) / R < K := fun t ↦ by
    have hsum_lt : u t + v t < 2 * P := by have := hu_lt t; have := hv_lt t; omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hsum_lt.le)
  let Sge (s : Fin K) : Finset (Fin ℓ) := Finset.univ.filter (fun t ↦ s.1 * R ≤ u t + v t)
  let Tlt (s : Fin K) : Finset (Fin ℓ) := Finset.univ.filter (fun t ↦ u t + v t < (s.1 + 1) * R)
  let act (s : Fin K) : Bool := decide (∃ t : Fin ℓ, (u t + v t) / R = s.1)
  let a (s : Fin K) : Fin P :=
    if h : (Sge s).Nonempty then ⟨u ((Sge s).min' h), hu_lt _⟩ else ⟨P - 1, by omega⟩
  let uM (s : Fin K) : Fin P :=
    if h : (Tlt s).Nonempty then ⟨u ((Tlt s).max' h), hu_lt _⟩ else ⟨0, hP_pos⟩
  let c (s : Fin K) : Fin P :=
    if h : (Sge s).Nonempty then ⟨v ((Sge s).min' h), hv_lt _⟩ else ⟨P - 1, by omega⟩
  let vM (s : Fin K) : Fin P :=
    if h : (Tlt s).Nonempty then ⟨v ((Tlt s).max' h), hv_lt _⟩ else ⟨0, hP_pos⟩
  have hu_mono : Monotone u := fun x y hxy ↦ Nat.div_le_div_right (hf.monotone hxy)
  have hv_mono : Monotone v := fun x y hxy ↦ Nat.div_le_div_right (hg.monotone hxy)
  rcases slab_endpoints_monotone (K := K) (R := R) hP_pos (v := v) hu_lt hu_mono with
    ⟨ha_mono, huM_mono⟩
  rcases slab_endpoints_monotone (K := K) (R := R) hP_pos (v := fun t ↦ u t) hv_lt hv_mono with
    ⟨hc_mono', hvM_mono'⟩
  have hc_mono : Monotone c := by
    simpa [c, Sge, add_comm] using hc_mono'
  have hvM_mono : Monotone vM := by
    simpa [vM, Tlt, add_comm] using hvM_mono'
  let q : CorridorTuple K P := (act, a, uM, c, vM)
  refine ⟨q, ⟨ha_mono, huM_mono, hc_mono, hvM_mono, ?_, ?_⟩, ?_⟩
  · intro s hs_act
    rcases of_decide_eq_true hs_act with ⟨t, ht⟩
    have ht_lo : s.1 * R ≤ u t + v t := by rw [← ht, mul_comm]; exact Nat.mul_div_le _ _
    have ht_hi : u t + v t < (s.1 + 1) * R := by
      rw [← ht, add_comm, mul_comm]; exact Nat.lt_mul_div_succ _ hR
    have hS_ne : (Sge s).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_lo⟩⟩
    have hT_ne : (Tlt s).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_hi⟩⟩
    let tMin := (Sge s).min' hS_ne
    let tMax := (Tlt s).max' hT_ne
    have htMin_le_tMax : tMin ≤ tMax :=
      (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_lo⟩)).trans
        (Finset.le_max' _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_hi⟩))
    have hlo_min : s.1 * R ≤ u tMin + v tMin :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hS_ne)).2
    have hhi_max : u tMax + v tMax < (s.1 + 1) * R :=
      (Finset.mem_filter.mp (Finset.max'_mem _ hT_ne)).2
    have hu_le : u tMin ≤ u tMax := hu_mono htMin_le_tMax
    have hv_le : v tMin ≤ v tMax := hv_mono htMin_le_tMax
    dsimp [q, a, uM, c, vM]; simp only [hS_ne, hT_ne, ↓reduceDIte]
    change u tMin ≤ u tMax ∧ u tMax < u tMin + R ∧ v tMin ≤ v tMax ∧ v tMax < v tMin + R
    have hR_add : (s.1 + 1) * R = s.1 * R + R := by ring
    omega
  · intro s₁ s₂ hs_lt hs₁ hs₂
    rcases of_decide_eq_true hs₁ with ⟨t₁, ht₁⟩
    rcases of_decide_eq_true hs₂ with ⟨t₂, ht₂⟩
    have hT₁_ne : (Tlt s₁).Nonempty := ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_univ t₁, by
      rw [← ht₁, add_comm, mul_comm]; exact Nat.lt_mul_div_succ _ hR⟩⟩
    have hS₂_ne : (Sge s₂).Nonempty := ⟨t₂, Finset.mem_filter.mpr ⟨Finset.mem_univ t₂, by
      rw [← ht₂, mul_comm]; exact Nat.mul_div_le _ _⟩⟩
    let tMax₁ := (Tlt s₁).max' hT₁_ne
    let tMin₂ := (Sge s₂).min' hS₂_ne
    have hhi₁ : u tMax₁ + v tMax₁ < (s₁.1 + 1) * R :=
      (Finset.mem_filter.mp (Finset.max'_mem _ hT₁_ne)).2
    have hlo₂ : s₂.1 * R ≤ u tMin₂ + v tMin₂ :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hS₂_ne)).2
    have hslab_le : (s₁.1 + 1) * R ≤ s₂.1 * R := Nat.mul_le_mul_right R hs_lt
    have ht_lt : tMax₁ ≤ tMin₂ := by
      by_contra hgt; push Not at hgt
      have := hu_mono hgt.le; have := hv_mono hgt.le; omega
    dsimp [q, uM, a, vM, c]; simp only [hT₁_ne, hS₂_ne, ↓reduceDIte]
    exact ⟨hu_mono ht_lt, hv_mono ht_lt⟩
  · rw [maskedWordLcs_def, le_gridLcsLen_iff]
    refine ⟨f, g, hf, hg, fun t ↦ ?_⟩
    have hmatch := hfg t
    simp only [Bool.true_and, decide_eq_true_eq] at hmatch
    simp only [corridorMask, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, hmatch⟩
    let s : Fin K := ⟨(u t + v t) / R, hslab_lt t⟩
    have hs_act : act s = true := decide_eq_true ⟨t, rfl⟩
    have ht_lo : s.1 * R ≤ u t + v t := by dsimp [s]; rw [mul_comm]; exact Nat.mul_div_le _ _
    have ht_hi : u t + v t < (s.1 + 1) * R := by
      dsimp [s]; rw [add_comm, mul_comm]; exact Nat.lt_mul_div_succ _ hR
    have hS_ne : (Sge s).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_lo⟩⟩
    have hT_ne : (Tlt s).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_hi⟩⟩
    have hmin_le : (Sge s).min' hS_ne ≤ t :=
      Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_lo⟩)
    have hle_max : t ≤ (Tlt s).max' hT_ne :=
      Finset.le_max' _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_hi⟩)
    refine ⟨s, hs_act, ?_, ?_, ?_, ?_⟩
    · dsimp [q, a]; simp only [hS_ne, ↓reduceDIte]
      exact (Nat.mul_le_mul_right d (hu_mono hmin_le)).trans
        (by dsimp [u]; rw [mul_comm]; exact Nat.mul_div_le _ _)
    · dsimp [q, uM]; simp only [hT_ne, ↓reduceDIte]
      have hlt1 : (f t).1 < (u t + 1) * d := by
        dsimp [u]; rw [mul_comm]; exact Nat.lt_mul_div_succ (f t).1 hd
      exact hlt1.trans_le (Nat.mul_le_mul_right d (Nat.add_le_add_right (hu_mono hle_max) 1))
    · dsimp [q, c]; simp only [hS_ne, ↓reduceDIte]
      exact (Nat.mul_le_mul_right d (hv_mono hmin_le)).trans
        (by dsimp [v]; rw [mul_comm]; exact Nat.mul_div_le _ _)
    · dsimp [q, vM]; simp only [hT_ne, ↓reduceDIte]
      have hlt2 : (g t).1 < (v t + 1) * d := by
        dsimp [v]; rw [mul_comm]; exact Nat.lt_mul_div_succ (g t).1 hd
      exact hlt2.trans_le (Nat.mul_le_mul_right d (Nat.add_le_add_right (hv_mono hle_max) 1))

private def boxStart (m d x : ℕ) : ℕ := min m (x * d)

private def boxLen (m d x y : ℕ) : ℕ := min m ((y + 1) * d) - min m (x * d)

private lemma boxStart_add_boxLen_le (m d x y : ℕ) :
    boxStart m d x + boxLen m d x y ≤ m := by
  dsimp [boxStart, boxLen]; omega

private lemma boxLen_le_span (m d x y : ℕ) (hxy : x ≤ y) :
    boxLen m d x y ≤ (y - x + 1) * d := by
  dsimp [boxLen]
  have h1 : (y + 1) * d - x * d = (y - x + 1) * d := by
    have : y + 1 - x = y - x + 1 := by omega
    rw [← Nat.sub_mul, this]
  omega

private lemma maskedWordLcs_corridorMask_le_sum {m k K P d : ℕ} (q : CorridorTuple K P)
    (ω : Fin m ⊕ Fin m → Fin k) :
    maskedWordLcs (corridorMask d q) ω ≤
      ∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ q.1 s = true),
        wordLcsLen
          (subwordSlice (boxStart m d (q.2.1 s).1) (boxLen m d (q.2.1 s).1 (q.2.2.1 s).1)
            (boxStart_add_boxLen_le _ _ _ _) (ω ∘ Sum.inl))
          (subwordSlice (boxStart m d (q.2.2.2.1 s).1) (boxLen m d (q.2.2.2.1 s).1 (q.2.2.2.2 s).1)
            (boxStart_add_boxLen_le _ _ _ _) (ω ∘ Sum.inr)) := by
  set ℓ : ℕ := maskedWordLcs (corridorMask d q) ω
  have hℓ_grid : ℓ ≤ gridLcsLen
      (fun i j ↦ corridorMask d q i j && decide (ω (Sum.inl i) = ω (Sum.inr j))) := by
    dsimp [ℓ]; rw [maskedWordLcs_def]
  rcases le_gridLcsLen_iff.mp hℓ_grid with ⟨f, g, hf, hg, hfg⟩
  let A : Finset (Fin K) := Finset.univ.filter (fun s : Fin K ↦ q.1 s = true)
  let inBox (s : Fin K) (t : Fin ℓ) : Prop :=
    (q.2.1 s).1 * d ≤ (f t).1 ∧ (f t).1 < ((q.2.2.1 s).1 + 1) * d ∧
    (q.2.2.2.1 s).1 * d ≤ (g t).1 ∧ (g t).1 < ((q.2.2.2.2 s).1 + 1) * d
  let F (s : Fin K) : Finset (Fin ℓ) := Finset.univ.filter (inBox s)
  have hcover : (Finset.univ : Finset (Fin ℓ)) ⊆ A.biUnion F := by
    intro t _
    have ht := hfg t
    simp only [corridorMask, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht.1 with ⟨s, hs_act, h1, h2, h3, h4⟩
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_act⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1, h2, h3, h4⟩⟩
  have hcard_le : ℓ ≤ ∑ s ∈ A, (F s).card := by
    simpa using (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  refine hcard_le.trans (Finset.sum_le_sum fun s _ ↦ ?_)
  rw [wordLcsLen_eq_gridLcsLen, le_gridLcsLen_iff]
  let emb := (F s).orderEmbOfFin rfl
  have hmem_F : ∀ r : Fin (F s).card, inBox s (emb r) := fun r ↦
    (Finset.mem_filter.mp ((F s).orderEmbOfFin_mem rfl r)).2
  let fS (r : Fin (F s).card) : Fin (boxLen m d (q.2.1 s).1 (q.2.2.1 s).1) :=
    ⟨(f (emb r)).1 - boxStart m d (q.2.1 s).1, by
      rcases hmem_F r with ⟨h1, h2, _, _⟩
      have hfm := (f (emb r)).2; dsimp [boxLen, boxStart]; omega⟩
  let gS (r : Fin (F s).card) : Fin (boxLen m d (q.2.2.2.1 s).1 (q.2.2.2.2 s).1) :=
    ⟨(g (emb r)).1 - boxStart m d (q.2.2.2.1 s).1, by
      rcases hmem_F r with ⟨_, _, h3, h4⟩
      have hgm := (g (emb r)).2; dsimp [boxLen, boxStart]; omega⟩
  have hfS : StrictMono fS := by
    intro r₁ r₂ hr; dsimp [fS]; rw [Fin.mk_lt_mk]
    have hlt : (f (emb r₁)).1 < (f (emb r₂)).1 := (hf.comp emb.strictMono) hr
    rcases hmem_F r₁ with ⟨h1, _, _, _⟩
    have hfm := (f (emb r₁)).2; dsimp [boxStart]; omega
  have hgS : StrictMono gS := by
    intro r₁ r₂ hr; dsimp [gS]; rw [Fin.mk_lt_mk]
    have hlt : (g (emb r₁)).1 < (g (emb r₂)).1 := (hg.comp emb.strictMono) hr
    rcases hmem_F r₁ with ⟨_, _, h3, _⟩
    have hgm := (g (emb r₁)).2; dsimp [boxStart]; omega
  refine ⟨fS, gS, hfS, hgS, fun r ↦ ?_⟩
  simp only [matchGrid_def, decide_eq_true_eq, subwordSlice_def, Function.comp_apply, fS, gS]
  rcases hmem_F r with ⟨h1, _, h3, _⟩
  have hfm := (f (emb r)).2; have hgm := (g (emb r)).2
  have hi_eq : (⟨boxStart m d (q.2.1 s).1 + ((f (emb r)).1 - boxStart m d (q.2.1 s).1),
      by dsimp [boxStart]; omega⟩ : Fin m) = f (emb r) := by
    ext; dsimp [boxStart]; omega
  have hj_eq : (⟨boxStart m d (q.2.2.2.1 s).1 + ((g (emb r)).1 - boxStart m d (q.2.2.2.1 s).1),
      by dsimp [boxStart]; omega⟩ : Fin m) = g (emb r) := by
    ext; dsimp [boxStart]; omega
  rw [hi_eq, hj_eq]
  have hm_eq := hfg (emb r)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm_eq
  exact hm_eq.2

private lemma corridor_box_avg_le {γ₀ C_ε B : ℝ} (hγ₀_pos : 0 < γ₀) (hB_pos : 0 < B) {R : ℕ}
    (hblk : ∀ {α : Type} [Fintype α] [Nonempty α] (H W : ℕ),
      (∑ u : Fin H → α, ∑ v : Fin W → α, (wordLcsLen u v : ℝ)) /
          ((Fintype.card α : ℝ) ^ H * (Fintype.card α : ℝ) ^ W) ≤
        (2 + γ₀ / 16) * Real.sqrt ((H : ℝ) * (W : ℝ) / (Fintype.card α : ℝ)) + C_ε +
          (H : ℝ) * (W : ℝ) * ((H : ℝ) + (W : ℝ)) / (Fintype.card α : ℝ) ^ 2 +
          (H : ℝ) ^ 2 * (W : ℝ) ^ 2 * ((H : ℝ) + (W : ℝ)) / (Fintype.card α : ℝ) ^ 3)
    {k H W : ℕ} (hk_pos : 0 < k)
    (hH_le : (H : ℝ) ≤ (R : ℝ) * B * Real.sqrt (k : ℝ))
    (hW_le : (W : ℝ) ≤ (R : ℝ) * B * Real.sqrt (k : ℝ)) :
    (∑ u : Fin H → Fin k, ∑ v : Fin W → Fin k, (wordLcsLen u v : ℝ)) /
      ((k : ℝ) ^ H * (k : ℝ) ^ W) ≤
      ((2 + γ₀ / 16) / (2 * Real.sqrt (k : ℝ))) * ((H : ℝ) + (W : ℝ)) + C_ε +
        (2 * ((R : ℝ) * B) ^ 3 + 2 * ((R : ℝ) * B) ^ 5) / Real.sqrt (k : ℝ) := by
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk_pos)
  have hne : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk_pos
  have hb1 := @hblk (Fin k) _ hne H W
  simp only [Fintype.card_fin] at hb1
  have hamgm : (2 + γ₀ / 16) * Real.sqrt ((H : ℝ) * (W : ℝ) / (k : ℝ)) ≤
      ((2 + γ₀ / 16) / (2 * Real.sqrt (k : ℝ))) * ((H : ℝ) + (W : ℝ)) := by
    rw [Real.sqrt_div (by positivity)]
    have h2s : 2 * Real.sqrt ((H : ℝ) * (W : ℝ)) ≤ (H : ℝ) + (W : ℝ) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      nlinarith [sq_nonneg (Real.sqrt (H : ℝ) - Real.sqrt (W : ℝ)),
        Real.sq_sqrt (Nat.cast_nonneg H), Real.sq_sqrt (Nat.cast_nonneg W)]
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ hsk_pos (by positivity)]
    have hm1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2s (by positivity : 0 ≤ 2 + γ₀ / 16)) hsk_pos.le
    linarith [show (2 + γ₀ / 16) * (2 * Real.sqrt ((H : ℝ) * (W : ℝ))) * Real.sqrt (k : ℝ) =
      (2 + γ₀ / 16) * Real.sqrt ((H : ℝ) * (W : ℝ)) * (2 * Real.sqrt (k : ℝ)) by ring]
  set M_box : ℝ := (R : ℝ) * B * Real.sqrt (k : ℝ)
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hM0 : 0 ≤ M_box := by positivity
  have ht1 : (H : ℝ) * (W : ℝ) * ((H : ℝ) + (W : ℝ)) ≤ 2 * M_box ^ 3 := by
    have hHW : (H : ℝ) * (W : ℝ) ≤ M_box ^ 2 := by nlinarith
    have hsum : (H : ℝ) + (W : ℝ) ≤ 2 * M_box := by linarith
    have hm := mul_le_mul hHW hsum (by positivity) (by positivity)
    linarith [show M_box ^ 2 * (2 * M_box) = 2 * M_box ^ 3 by ring]
  have ht2 : (H : ℝ) ^ 2 * (W : ℝ) ^ 2 * ((H : ℝ) + (W : ℝ)) ≤ 2 * M_box ^ 5 := by
    have hH2 : (H : ℝ) ^ 2 ≤ M_box ^ 2 := by nlinarith
    have hW2 : (W : ℝ) ^ 2 ≤ M_box ^ 2 := by nlinarith
    have hHW2 : (H : ℝ) ^ 2 * (W : ℝ) ^ 2 ≤ M_box ^ 4 := by
      have := mul_le_mul hH2 hW2 (sq_nonneg _) (by positivity)
      linarith [show M_box ^ 2 * M_box ^ 2 = M_box ^ 4 by ring]
    have hsum : (H : ℝ) + (W : ℝ) ≤ 2 * M_box := by linarith
    have hm := mul_le_mul hHW2 hsum (by positivity) (by positivity)
    linarith [show M_box ^ 4 * (2 * M_box) = 2 * M_box ^ 5 by ring]
  have hk_sq : (k : ℝ) = Real.sqrt (k : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg k)).symm
  have heq_nr : 2 * M_box ^ 3 / (k : ℝ) ^ 2 + 2 * M_box ^ 5 / (k : ℝ) ^ 3 =
      (2 * ((R : ℝ) * B) ^ 3 + 2 * ((R : ℝ) * B) ^ 5) / Real.sqrt (k : ℝ) := by
    dsimp [M_box]
    rw [show (k : ℝ) ^ 2 = (Real.sqrt (k : ℝ) ^ 2) ^ 2 by rw [← hk_sq],
      show (k : ℝ) ^ 3 = (Real.sqrt (k : ℝ) ^ 2) ^ 3 by rw [← hk_sq]]
    field_simp [hsk_pos.ne']
  have hnr_s := (add_le_add (div_le_div_of_nonneg_right ht1 (by positivity))
    (div_le_div_of_nonneg_right ht2 (by positivity))).trans_eq heq_nr
  linarith

private lemma corridor_mean_le_box_sum {m k K P d : ℕ} (hk_pos : 0 < k)
    (q : CorridorTuple K P) :
    maskedWordLcsMean (corridorMask (m := m) d q) k ≤
      ∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ q.1 s = true),
        (∑ u : Fin (boxLen m d (q.2.1 s).1 (q.2.2.1 s).1) → Fin k,
          ∑ v : Fin (boxLen m d (q.2.2.2.1 s).1 (q.2.2.2.2 s).1) → Fin k,
            (wordLcsLen u v : ℝ)) /
          ((k : ℝ) ^ boxLen m d (q.2.1 s).1 (q.2.2.1 s).1 *
            (k : ℝ) ^ boxLen m d (q.2.2.2.1 s).1 (q.2.2.2.2 s).1) := by
  rw [maskedWordLcsMean_def]
  have hpt : ∀ ω : Fin m ⊕ Fin m → Fin k,
      (maskedWordLcs (corridorMask d q) ω : ℝ) ≤
        ∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ q.1 s = true), (wordLcsLen
          (subwordSlice (boxStart m d (q.2.1 s).1) (boxLen m d (q.2.1 s).1 (q.2.2.1 s).1)
            (boxStart_add_boxLen_le _ _ _ _) (ω ∘ Sum.inl))
          (subwordSlice (boxStart m d (q.2.2.2.1 s).1) (boxLen m d (q.2.2.2.1 s).1 (q.2.2.2.2 s).1)
            (boxStart_add_boxLen_le _ _ _ _) (ω ∘ Sum.inr)) : ℝ) := by
    intro ω; rw [← Nat.cast_sum]; exact_mod_cast maskedWordLcs_corridorMask_le_sum q ω
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ ↦ hpt ω)
    (by positivity)).trans_eq ?_
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← div_eq_mul_inv, avg_subword_wordLcsLen_eq hk_pos]

private lemma corridor_active_sum_hw_le {m K P d R : ℕ} {q : CorridorTuple K P}
    (hq : IsValidCorridor R q) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ q.1 s = true),
      ((boxLen m d (q.2.1 s).1 (q.2.2.1 s).1 : ℝ) +
        (boxLen m d (q.2.2.2.1 s).1 (q.2.2.2.2 s).1 : ℝ))) ≤
      2 * ((P : ℝ) + (K : ℝ)) * (d : ℝ) := by
  let A : Finset (Fin K) := Finset.univ.filter (fun s : Fin K ↦ q.1 s = true)
  have hH_sum : (∑ s ∈ A, boxLen m d (q.2.1 s).1 (q.2.2.1 s).1) ≤ (P + K) * d := by
    refine (Finset.sum_le_sum fun s hs ↦ boxLen_le_span m d _ _
      (hq.2.2.2.2.1 s (Finset.mem_filter.mp hs).2).1).trans ?_
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right d (sum_active_span_le q.1 q.2.1 q.2.2.1
      (fun s hs ↦ (hq.2.2.2.2.1 s hs).1)
      (fun s₁ s₂ hlt h1 h2 ↦ (hq.2.2.2.2.2 s₁ s₂ hlt h1 h2).1))
  have hW_sum : (∑ s ∈ A, boxLen m d (q.2.2.2.1 s).1 (q.2.2.2.2 s).1) ≤ (P + K) * d := by
    refine (Finset.sum_le_sum fun s hs ↦ boxLen_le_span m d _ _
      (hq.2.2.2.2.1 s (Finset.mem_filter.mp hs).2).2.2.1).trans ?_
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right d (sum_active_span_le q.1 q.2.2.2.1 q.2.2.2.2
      (fun s hs ↦ (hq.2.2.2.2.1 s hs).2.2.1)
      (fun s₁ s₂ hlt h1 h2 ↦ (hq.2.2.2.2.2 s₁ s₂ hlt h1 h2).2))
  have hnat : (∑ s ∈ A, (boxLen m d (q.2.1 s).1 (q.2.2.1 s).1 +
      boxLen m d (q.2.2.2.1 s).1 (q.2.2.2.2 s).1)) ≤ 2 * (P + K) * d := by
    rw [Finset.sum_add_distrib, show 2 * (P + K) * d = (P + K) * d + (P + K) * d by ring]
    exact Nat.add_le_add hH_sum hW_sum
  exact_mod_cast hnat

private lemma corridor_mean_final_combine {γ₀ C_ε B E_nr S_hw A_c X sk R_r m_r P_r K_r d_r : ℝ}
    (hγ₀_pos : 0 < γ₀) (hγ₀_le1 : γ₀ ≤ 1) (hC_pos : 0 < C_ε) (hB_ge4 : 4 ≤ B)
    (hB_C : 64 * C_ε / γ₀ ≤ B) (hsk_pos : 0 < sk) (hR2 : 2 ≤ R_r)
    (hd_hi : d_r ≤ B * sk) (hX_eq : X = m_r / sk) (hX_nn : 0 ≤ X)
    (hM_ge : (256 * B + 64 * C_ε + 64) / γ₀ ≤ X)
    (hEnr_nn : 0 ≤ E_nr) (hEnr_small : E_nr ≤ γ₀ / 128)
    (hsum_HW : S_hw ≤ 2 * (P_r + K_r) * d_r)
    (hPd : P_r * d_r ≤ m_r + d_r)
    (hKd : K_r * d_r ≤ (γ₀ / 16) * m_r + 3 * d_r)
    (hAK : A_c ≤ (4 / (R_r * B)) * X + 3) :
    ((2 + γ₀ / 16) / (2 * sk)) * S_hw + A_c * C_ε + A_c * E_nr ≤ (2 + γ₀ / 2) * X := by
  have hmain : ((2 + γ₀ / 16) / (2 * sk)) * S_hw ≤ (2 + 4 * γ₀ / 16) * X + 12 * B := by
    refine (mul_le_mul_of_nonneg_left hsum_HW (by positivity)).trans ?_
    have hPKd : 2 * (P_r + K_r) * d_r ≤
        2 * (1 + γ₀ / 16) * m_r + 8 * B * sk := by nlinarith [hPd, hKd, hd_hi]
    refine (mul_le_mul_of_nonneg_left hPKd (by positivity)).trans ?_
    have hid : ((2 + γ₀ / 16) / (2 * sk)) * (2 * (1 + γ₀ / 16) * m_r + 8 * B * sk) =
        (2 + γ₀ / 16) * (1 + γ₀ / 16) * X + 4 * (2 + γ₀ / 16) * B := by
      rw [hX_eq, mul_add, div_mul_eq_mul_div, div_mul_eq_mul_div]
      have ht1 : (2 + γ₀ / 16) * (2 * (1 + γ₀ / 16) * m_r) / (2 * sk) =
          (2 * ((2 + γ₀ / 16) * (1 + γ₀ / 16) * m_r)) / (2 * sk) := by ring
      have ht2 : (2 + γ₀ / 16) * (8 * B * sk) / (2 * sk) =
          (4 * (2 + γ₀ / 16) * B * (2 * sk)) / (2 * sk) := by ring
      rw [ht1, ht2, mul_div_mul_left _ _ two_ne_zero,
        mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero hsk_pos.ne')]
      ring
    rw [hid]
    have hquad_g : (2 + γ₀ / 16) * (1 + γ₀ / 16) ≤ 2 + 4 * γ₀ / 16 := by nlinarith
    have hB_term : 4 * (2 + γ₀ / 16) * B ≤ 12 * B :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_right hquad_g hX_nn]
  have hKE : A_c * C_ε + A_c * E_nr ≤ (γ₀ / 16 + γ₀ / 128) * X + 3 * C_ε + 1 := by
    have hC_term : (4 / (R_r * B)) * C_ε ≤ γ₀ / 16 := by
      have hBC : 64 * C_ε ≤ B * γ₀ := (div_le_iff₀ hγ₀_pos).mp hB_C
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hE_term : (4 / (R_r * B)) * E_nr ≤ γ₀ / 128 := by
      have hle4 : 4 / (R_r * B) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
      exact (mul_le_mul hle4 hEnr_small hEnr_nn zero_le_one).trans_eq (one_mul _)
    have h1 : A_c * C_ε + A_c * E_nr ≤
        (4 / (R_r * B)) * (C_ε + E_nr) * X + 3 * C_ε + 3 * E_nr :=
      calc A_c * C_ε + A_c * E_nr
        _ = A_c * (C_ε + E_nr) := by ring
        _ ≤ ((4 / (R_r * B)) * X + 3) * (C_ε + E_nr) :=
            mul_le_mul_of_nonneg_right hAK (by positivity)
        _ = (4 / (R_r * B)) * (C_ε + E_nr) * X + 3 * C_ε + 3 * E_nr := by ring
    have h2 : (4 / (R_r * B)) * (C_ε + E_nr) * X ≤ (γ₀ / 16 + γ₀ / 128) * X := by
      have hsum_ce : (4 / (R_r * B)) * (C_ε + E_nr) ≤ γ₀ / 16 + γ₀ / 128 := by
        linarith [show (4 / (R_r * B)) * (C_ε + E_nr) =
          (4 / (R_r * B)) * C_ε + (4 / (R_r * B)) * E_nr by ring]
      exact mul_le_mul_of_nonneg_right hsum_ce hX_nn
    linarith [h1, h2, hEnr_small, hγ₀_le1]
  have hconst_X : 12 * B + 3 * C_ε + 1 ≤ (2 * γ₀ / 16) * X := by
    have := (div_le_iff₀ hγ₀_pos).mp hM_ge; linarith
  linarith

private lemma corridor_mean_le {γ₀ C_ε B : ℝ} (hγ₀_pos : 0 < γ₀) (hγ₀_le1 : γ₀ ≤ 1)
    (hC_pos : 0 < C_ε) {R : ℕ} (hR_ge : 32 / γ₀ ≤ (R : ℝ)) (hR_pos : 2 ≤ R)
    (hB_ge4 : 4 ≤ B) (hB_C : 64 * C_ε / γ₀ ≤ B)
    (hblk : ∀ {α : Type} [Fintype α] [Nonempty α] (H W : ℕ),
      (∑ u : Fin H → α, ∑ v : Fin W → α, (wordLcsLen u v : ℝ)) /
          ((Fintype.card α : ℝ) ^ H * (Fintype.card α : ℝ) ^ W) ≤
        (2 + γ₀ / 16) * Real.sqrt ((H : ℝ) * (W : ℝ) / (Fintype.card α : ℝ)) + C_ε +
          (H : ℝ) * (W : ℝ) * ((H : ℝ) + (W : ℝ)) / (Fintype.card α : ℝ) ^ 2 +
          (H : ℝ) ^ 2 * (W : ℝ) ^ 2 * ((H : ℝ) + (W : ℝ)) / (Fintype.card α : ℝ) ^ 3)
    {m k d P K : ℕ} (hk_pos : 0 < k)
    (hsk_ge : max (4 / B + 2) (128 * (2 * ((R : ℝ) * B) ^ 3 + 2 * ((R : ℝ) * B) ^ 5) / γ₀ + 2) ≤
      Real.sqrt (k : ℝ))
    (hM_ge : (256 * B + 64 * C_ε + 64) / γ₀ ≤ (m : ℝ) / Real.sqrt (k : ℝ))
    (hd_eq : d = Nat.floor (B * Real.sqrt (k : ℝ)))
    (hP_eq : P = m / d + 1) (hK_eq : K = (2 * P) / R + 1)
    {q : CorridorTuple K P} (hq : IsValidCorridor R q) :
    maskedWordLcsMean (corridorMask (m := m) d q) k ≤
      (2 + γ₀ / 2) * ((m : ℝ) / Real.sqrt (k : ℝ)) := by
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk_pos)
  have hd_hi : (d : ℝ) ≤ B * Real.sqrt (k : ℝ) := hd_eq ▸ Nat.floor_le (by positivity)
  have hd_lo : (B / 2) * Real.sqrt (k : ℝ) ≤ (d : ℝ) := by
    have hgt : B * Real.sqrt (k : ℝ) - 1 < (d : ℝ) := hd_eq ▸ Nat.sub_one_lt_floor _
    have h1 : 4 / B ≤ Real.sqrt (k : ℝ) := by linarith [(le_max_left _ _).trans hsk_ge]
    have := (div_le_iff₀ (by positivity : 0 < B)).mp h1
    nlinarith
  have hd_pos_r : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd_lo
  let A : Finset (Fin K) := Finset.univ.filter (fun s : Fin K ↦ q.1 s = true)
  let Hs (s : Fin K) : ℕ := boxLen m d (q.2.1 s).1 (q.2.2.1 s).1
  let Ws (s : Fin K) : ℕ := boxLen m d (q.2.2.2.1 s).1 (q.2.2.2.2 s).1
  have hmean_sum := corridor_mean_le_box_sum (m := m) hk_pos (d := d) q
  set E_nr : ℝ := (2 * ((R : ℝ) * B) ^ 3 + 2 * ((R : ℝ) * B) ^ 5) / Real.sqrt (k : ℝ)
  have hbox_ub : ∀ s ∈ A,
      (∑ u : Fin (Hs s) → Fin k, ∑ v : Fin (Ws s) → Fin k, (wordLcsLen u v : ℝ)) /
        ((k : ℝ) ^ Hs s * (k : ℝ) ^ Ws s) ≤
      ((2 + γ₀ / 16) / (2 * Real.sqrt (k : ℝ))) * ((Hs s : ℝ) + (Ws s : ℝ)) + C_ε + E_nr := by
    intro s hs
    rcases hq.2.2.2.2.1 s (Finset.mem_filter.mp hs).2 with ⟨ha_le, hu_lt_R, hc_le, hv_lt_R⟩
    have hH_le : (Hs s : ℝ) ≤ (R : ℝ) * B * Real.sqrt (k : ℝ) := by
      have hnat : Hs s ≤ R * d := (boxLen_le_span m d _ _ ha_le).trans
        (Nat.mul_le_mul_right d (by omega))
      exact (show (Hs s : ℝ) ≤ (R : ℝ) * (d : ℝ) by exact_mod_cast hnat).trans (by nlinarith)
    have hW_le : (Ws s : ℝ) ≤ (R : ℝ) * B * Real.sqrt (k : ℝ) := by
      have hnat : Ws s ≤ R * d := (boxLen_le_span m d _ _ hc_le).trans
        (Nat.mul_le_mul_right d (by omega))
      exact (show (Ws s : ℝ) ≤ (R : ℝ) * (d : ℝ) by exact_mod_cast hnat).trans (by nlinarith)
    exact corridor_box_avg_le hγ₀_pos (by positivity) hblk hk_pos hH_le hW_le
  have hsum_HW : (∑ s ∈ A, ((Hs s : ℝ) + (Ws s : ℝ))) ≤ 2 * ((P : ℝ) + (K : ℝ)) * (d : ℝ) :=
    corridor_active_sum_hw_le hq
  set X : ℝ := (m : ℝ) / Real.sqrt (k : ℝ)
  have hPd : (P : ℝ) * (d : ℝ) ≤ (m : ℝ) + (d : ℝ) := by
    have hnat : P * d ≤ m + d := by
      rw [hP_eq, add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self m d) d
    exact_mod_cast hnat
  have hKR : (K : ℝ) ≤ 2 * (P : ℝ) / (R : ℝ) + 1 := by
    have hdiv : ((2 * P) / R) * R ≤ 2 * P := Nat.div_mul_le_self (2 * P) R
    have hcast : ((((2 * P) / R : ℕ) * R : ℕ) : ℝ) ≤ ((2 * P : ℕ) : ℝ) := by exact_mod_cast hdiv
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← le_div_iff₀ (by positivity)] at hcast
    rw [hK_eq]; push_cast; linarith
  have hKd : (K : ℝ) * (d : ℝ) ≤ (γ₀ / 16) * (m : ℝ) + 3 * (d : ℝ) := by
    have h1 : (K : ℝ) * (d : ℝ) ≤ (2 / (R : ℝ)) * ((m : ℝ) + (d : ℝ)) + (d : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_right hKR (Nat.cast_nonneg d)
      have hm2 : (2 * (P : ℝ) / (R : ℝ) + 1) * (d : ℝ) =
          (2 / (R : ℝ)) * ((P : ℝ) * (d : ℝ)) + (d : ℝ) := by ring
      have hm3 := mul_le_mul_of_nonneg_left hPd (by positivity : 0 ≤ 2 / (R : ℝ))
      linarith
    have hR_inv : 2 / (R : ℝ) ≤ γ₀ / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := (div_le_iff₀ hγ₀_pos).mp hR_ge; linarith
    have hR_le1 : 2 / (R : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hR_pos
    have hm_m := mul_le_mul_of_nonneg_right hR_inv (Nat.cast_nonneg m)
    have hm_d := mul_le_mul_of_nonneg_right hR_le1 (Nat.cast_nonneg d)
    have hid_add : (2 / (R : ℝ)) * ((m : ℝ) + (d : ℝ)) =
        (2 / (R : ℝ)) * (m : ℝ) + (2 / (R : ℝ)) * (d : ℝ) := by ring
    linarith
  have hK_ub : (K : ℝ) ≤ (4 / ((R : ℝ) * B)) * X + 3 := by
    have hmd : (m : ℝ) / (d : ℝ) ≤ (2 / B) * X := by
      dsimp [X]; rw [div_le_iff₀ hd_pos_r]
      have hm := mul_le_mul_of_nonneg_left hd_lo
        (by positivity : 0 ≤ (2 / B) * ((m : ℝ) / Real.sqrt (k : ℝ)))
      have hid : (2 / B) * ((m : ℝ) / Real.sqrt (k : ℝ)) * ((B / 2) * Real.sqrt (k : ℝ)) = m := by
        field_simp [hsk_pos.ne', (show B ≠ 0 by positivity)]
      linarith
    have hP_ub : (P : ℝ) ≤ (2 / B) * X + 1 := by
      have : ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / (d : ℝ) := Nat.cast_div_le
      rw [hP_eq]; push_cast; linarith
    have h2R : 2 / (R : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hR_pos)
    have hm1 := mul_le_mul_of_nonneg_right hP_ub (by positivity : 0 ≤ 2 / (R : ℝ))
    have hid1 : 2 * (P : ℝ) / (R : ℝ) = (P : ℝ) * (2 / (R : ℝ)) := by ring
    have hid2 : ((2 / B) * X + 1) * (2 / (R : ℝ)) =
        (4 / ((R : ℝ) * B)) * X + 2 / (R : ℝ) := by ring
    linarith
  have hcard_A : (A.card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (Finset.card_le_univ A).trans_eq (Fintype.card_fin K)
  have hEnr_small : E_nr ≤ γ₀ / 128 := by
    dsimp [E_nr]; rw [div_le_iff₀ hsk_pos]
    have h1 : 128 * (2 * ((R : ℝ) * B) ^ 3 + 2 * ((R : ℝ) * B) ^ 5) / γ₀ ≤ Real.sqrt (k : ℝ) := by
      linarith [(le_max_right _ _).trans hsk_ge]
    linarith [(div_le_iff₀ hγ₀_pos).mp h1]
  refine hmean_sum.trans ((Finset.sum_le_sum hbox_ub).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact corridor_mean_final_combine hγ₀_pos hγ₀_le1 hC_pos hB_ge4 hB_C hsk_pos
    (by exact_mod_cast hR_pos) hd_hi rfl (by dsimp [X]; positivity) hM_ge
    (by dsimp [E_nr]; positivity) hEnr_small hsum_HW hPd hKd (hcard_A.trans hK_ub)

private lemma single_mask_upper_tail_le {m k : ℕ} (hk_pos : 0 < k)
    (mask : Fin m → Fin m → Bool) {γ₀ X : ℝ} (hγ₀_pos : 0 < γ₀) (hγ₀_le1 : γ₀ ≤ 1)
    (hX_big : 2 ^ 20 / γ₀ ^ 2 + 16 ≤ X)
    (hμ_le : maskedWordLcsMean mask k ≤ (2 + γ₀ / 2) * X) :
    (uniformWordPairMeasure m k).real
      {ω | (2 + γ₀) * X ≤ (maskedWordLcs mask ω : ℝ)} ≤
      2 * Real.exp (-(γ₀ ^ 2 / 1024) * X) := by
  set μq : ℝ := maskedWordLcsMean mask k
  set s : ℝ := (2 + γ₀) * X - μq
  have hX_ge16 : 16 ≤ X := by
    have : (0 : ℝ) ≤ 2 ^ 20 / γ₀ ^ 2 := by positivity
    linarith
  have hX_pos : 0 < X := by linarith
  have hs_ge_X : (γ₀ / 2) * X ≤ s := by dsimp [s]; linarith
  have hs_thresh : 32 * Real.sqrt (μq + 1) + 6000 ≤ s := by
    have hμq_3 : μq + 1 ≤ 4 * X := by nlinarith [hμ_le, hγ₀_le1, hX_ge16]
    have hsq_X : 32 * Real.sqrt (4 * X) ≤ (γ₀ / 4) * X + 16384 / γ₀ := by
      have hpos : 0 < γ₀ / 16 := by positivity
      have hsq : 0 ≤ (Real.sqrt (4 * X) - 256 / γ₀) ^ 2 := sq_nonneg _
      have hexp : 2 * (256 / γ₀) * Real.sqrt (4 * X) ≤ 4 * X + (256 / γ₀) ^ 2 := by
        nlinarith [hsq, Real.sq_sqrt (by positivity : 0 ≤ 4 * X)]
      have hm := mul_le_mul_of_nonneg_left hexp hpos.le
      have hl : (γ₀ / 16) * (2 * (256 / γ₀) * Real.sqrt (4 * X)) =
          32 * Real.sqrt (4 * X) := by field_simp [hγ₀_pos.ne']; ring
      have hr : (γ₀ / 16) * (4 * X + (256 / γ₀) ^ 2) = (γ₀ / 4) * X + 4096 / γ₀ := by
        field_simp [hγ₀_pos.ne']; ring
      have h4096 : 4096 / γ₀ ≤ 16384 / γ₀ :=
        div_le_div_of_nonneg_right (by norm_num) hγ₀_pos.le
      linarith
    have hs_mono : 32 * Real.sqrt (μq + 1) ≤ 32 * Real.sqrt (4 * X) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hμq_3) (by norm_num)
    have hconst : 16384 / γ₀ + 6000 ≤ (γ₀ / 4) * X := by
      have hm1 := mul_le_mul_of_nonneg_right hX_big (sq_nonneg γ₀)
      have hc1 : (2 ^ 20 / γ₀ ^ 2 + 16) * γ₀ ^ 2 = 2 ^ 20 + 16 * γ₀ ^ 2 := by
        field_simp [hγ₀_pos.ne']
      have hprod : 2 ^ 20 ≤ X * γ₀ ^ 2 := by nlinarith
      have hlhs : (16384 / γ₀ + 6000) * γ₀ = 16384 + 6000 * γ₀ := by
        rw [add_mul, div_mul_cancel₀ _ hγ₀_pos.ne']
      have hub : 16384 + 6000 * γ₀ ≤ (γ₀ / 4) * X * γ₀ := by nlinarith [hγ₀_le1, hprod]
      exact le_of_mul_le_mul_right (by linarith) hγ₀_pos
    linarith
  have htail := (maskedWordLcs_mean_tails hk_pos mask hs_thresh).1
  have hadd_eq : μq + s = (2 + γ₀) * X := by dsimp [s]; ring
  rw [hadd_eq] at htail
  refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hden : 64 * ((2 + γ₀) * X + 1) ≤ 256 * X := by nlinarith [hγ₀_le1, hX_ge16]
  have hexp_ge : (γ₀ ^ 2 / 1024) * X ≤ s ^ 2 / (64 * ((2 + γ₀) * X + 1)) := by
    have h1 : s ^ 2 / (256 * X) ≤ s ^ 2 / (64 * ((2 + γ₀) * X + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hs_sq : ((γ₀ / 2) * X) ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs_ge_X 2
    have h2 : (γ₀ ^ 2 / 1024) * X ≤ s ^ 2 / (256 * X) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  rw [neg_div]
  linarith [hexp_ge]

private lemma wordLcs_upper_tail_fin {γ₀ : ℝ} (hγ₀_pos : 0 < γ₀) (hγ₀_le1 : γ₀ ≤ 1) :
    ∃ (c₂ K₂ M₂ : ℝ), 0 < c₂ ∧ 0 < K₂ ∧ 0 < M₂ ∧
      ∀ {m k : ℕ}, K₂ ≤ Real.sqrt (k : ℝ) → M₂ ≤ (m : ℝ) / Real.sqrt (k : ℝ) →
        (uniformWordPairMeasure m k).real
          {ω | (2 + γ₀) * ((m : ℝ) / Real.sqrt (k : ℝ)) ≤
            (maskedWordLcs (fun _ _ ↦ true) ω : ℝ)} ≤
          2 * Real.exp (-c₂ * ((m : ℝ) / Real.sqrt (k : ℝ))) := by
  rcases wordLcs_block_expected_le.{0} (by positivity : 0 < γ₀ / 16) with ⟨C_ε, hC_pos, hblk⟩
  set R : ℕ := Nat.ceil (32 / γ₀) + 2
  have hR_pos : 2 ≤ R := by omega
  have hR_ge : 32 / γ₀ ≤ (R : ℝ) := by
    have := Nat.le_ceil (32 / γ₀)
    have hR_eq : (R : ℝ) = (Nat.ceil (32 / γ₀) : ℝ) + 2 := by dsimp [R]; push_cast; ring
    linarith
  set B : ℝ := max 4 (max (64 * C_ε / γ₀) (73728 / γ₀ ^ 2))
  have hB_ge4 : 4 ≤ B := le_max_left _ _
  have hB_C : 64 * C_ε / γ₀ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB_g2 : 73728 / γ₀ ^ 2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  set K₂ : ℝ := max (4 / B + 2)
    (128 * (2 * ((R : ℝ) * B) ^ 3 + 2 * ((R : ℝ) * B) ^ 5) / γ₀ + 2)
  set M₂ : ℝ := max ((256 * B + 64 * C_ε + 64) / γ₀ + 1) (2 ^ 20 / γ₀ ^ 2 + 16)
  set c₂ : ℝ := γ₀ ^ 2 / 2048
  refine ⟨c₂, K₂, M₂, by positivity, by positivity, by positivity, ?_⟩
  intro m k hK₂ hM₂
  have hsk_ge1 : 2 ≤ Real.sqrt (k : ℝ) := by
    have : 0 ≤ 4 / B := by positivity
    linarith [(le_max_left _ _).trans hK₂]
  have hk_pos : 0 < k := by
    by_contra hk0; push Not at hk0; interval_cases k
    simp at hsk_ge1; linarith
  have := isProbabilityMeasure_uniformWordPairMeasure m hk_pos
  set X : ℝ := (m : ℝ) / Real.sqrt (k : ℝ)
  have hX_big : 2 ^ 20 / γ₀ ^ 2 + 16 ≤ X := (le_max_right _ _).trans hM₂
  set d : ℕ := Nat.floor (B * Real.sqrt (k : ℝ))
  have hd_lo : (B / 2) * Real.sqrt (k : ℝ) ≤ (d : ℝ) := by
    have hgt : B * Real.sqrt (k : ℝ) - 1 < (d : ℝ) := Nat.sub_one_lt_floor _
    have h1 : 4 / B ≤ Real.sqrt (k : ℝ) := by linarith [(le_max_left _ _).trans hK₂]
    have := (div_le_iff₀ (by positivity : 0 < B)).mp h1
    nlinarith
  have hd_pos : 1 ≤ d := by
    have : (2 : ℝ) ≤ d := by
      have h1 : 4 / B ≤ Real.sqrt (k : ℝ) := by linarith [(le_max_left _ _).trans hK₂]
      have := (div_le_iff₀ (by positivity : 0 < B)).mp h1
      nlinarith [hd_lo]
    exact_mod_cast (by linarith : (1 : ℝ) ≤ d)
  set P : ℕ := m / d + 1
  set K : ℕ := (2 * P) / R + 1
  let decV : DecidablePred (IsValidCorridor (K := K) (P := P) R) := Classical.decPred _
  let V : Finset (CorridorTuple K P) := @Finset.filter _ (IsValidCorridor R) decV Finset.univ
  have hcover : {ω : Fin m ⊕ Fin m → Fin k |
        (2 + γ₀) * X ≤ (maskedWordLcs (fun _ _ ↦ true) ω : ℝ)} ⊆
      ⋃ q ∈ V, {ω | (2 + γ₀) * X ≤ (maskedWordLcs (corridorMask d q) ω : ℝ)} := by
    intro ω hω
    rcases exists_validCorridor_ge hd_pos (by omega : 1 ≤ R) ω with ⟨q, hq, hle⟩
    have hqV : q ∈ V := @Finset.mem_filter _ _ decV _ q |>.mpr ⟨Finset.mem_univ q, hq⟩
    refine Set.mem_iUnion₂.mpr ⟨q, hqV, ?_⟩
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.trans (by exact_mod_cast hle)
  have hper_q : ∀ q ∈ V,
      (uniformWordPairMeasure m k).real
        {ω | (2 + γ₀) * X ≤ (maskedWordLcs (corridorMask d q) ω : ℝ)} ≤
      2 * Real.exp (-(γ₀ ^ 2 / 1024) * X) := fun q hqV ↦
    single_mask_upper_tail_le hk_pos (corridorMask d q) hγ₀_pos hγ₀_le1 hX_big
      (corridor_mean_le hγ₀_pos hγ₀_le1 hC_pos hR_ge hR_pos hB_ge4 hB_C hblk hk_pos hK₂
        (by linarith [(le_max_left _ _).trans hM₂]) rfl rfl rfl
        ((@Finset.mem_filter _ _ decV _ q |>.mp hqV).2))
  have hunion : (uniformWordPairMeasure m k).real
        {ω | (2 + γ₀) * X ≤ (maskedWordLcs (fun _ _ ↦ true) ω : ℝ)} ≤
      (V.card : ℝ) * (2 * Real.exp (-(γ₀ ^ 2 / 1024) * X)) := by
    refine ((measureReal_mono hcover (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le V _)).trans ?_
    simpa using Finset.sum_le_card_nsmul V _ _ hper_q
  have hcard_V : (V.card : ℝ) ≤ Real.exp (4 * (P : ℝ) + 5 * (K : ℝ)) := by
    have hnat : V.card ≤ 2 ^ (4 * P + 5 * K) := @card_validCorridor_le K P R decV
    have hpow : ((2 : ℝ) ^ (4 * P + 5 * K)) ≤ Real.exp ((4 * P + 5 * K : ℕ) : ℝ) := by
      have hexp1 : Real.exp ((4 * P + 5 * K : ℕ) : ℝ) = Real.exp 1 ^ (4 * P + 5 * K) := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [hexp1]
      exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (by linarith [Real.add_one_le_exp 1] : (2 : ℝ) ≤ Real.exp 1) (4 * P + 5 * K)
    exact (show (V.card : ℝ) ≤ (2 : ℝ) ^ (4 * P + 5 * K) by exact_mod_cast hnat).trans
      (by simpa using hpow)
  have hPK_small : 4 * (P : ℝ) + 5 * (K : ℝ) ≤ (γ₀ ^ 2 / 2048) * X := by
    have hd_pos_r : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk_pos)
    have hmd : (m : ℝ) / (d : ℝ) ≤ (2 / B) * X := by
      dsimp [X]; rw [div_le_iff₀ hd_pos_r]
      have hm := mul_le_mul_of_nonneg_left hd_lo
        (by positivity : 0 ≤ (2 / B) * ((m : ℝ) / Real.sqrt (k : ℝ)))
      have hid : (2 / B) * ((m : ℝ) / Real.sqrt (k : ℝ)) * ((B / 2) * Real.sqrt (k : ℝ)) = m := by
        field_simp [hsk_pos.ne', (show B ≠ 0 by positivity)]
      linarith
    have hP_ub : (P : ℝ) ≤ (2 / B) * X + 1 := by
      have : ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / (d : ℝ) := Nat.cast_div_le
      dsimp [P]; push_cast; linarith
    have hK_ub : (K : ℝ) ≤ (P : ℝ) + 1 := by
      have : (2 * P) / R ≤ P := by
        have h2 : 2 * P ≤ P * R := Nat.mul_comm P 2 ▸ Nat.mul_le_mul_left P hR_pos
        exact Nat.div_le_of_le_mul (by linarith)
      dsimp [K]; exact_mod_cast Nat.add_le_add_right this 1
    have h18B : 18 / B ≤ γ₀ ^ 2 / 4096 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [(div_le_iff₀ (by positivity : 0 < γ₀ ^ 2)).mp hB_g2]
    have h14 : (14 : ℝ) ≤ (γ₀ ^ 2 / 4096) * X := by
      have hm := mul_le_mul_of_nonneg_right hX_big (sq_nonneg γ₀)
      have hc : (2 ^ 20 / γ₀ ^ 2 + 16) * γ₀ ^ 2 = 2 ^ 20 + 16 * γ₀ ^ 2 := by
        field_simp [hγ₀_pos.ne']
      nlinarith
    have hPK_lin : 4 * (P : ℝ) + 5 * (K : ℝ) ≤ (18 / B) * X + 14 :=
      calc 4 * (P : ℝ) + 5 * (K : ℝ)
        _ ≤ 4 * ((2 / B) * X + 1) + 5 * (((2 / B) * X + 1) + 1) := by linarith
        _ = (18 / B) * X + 14 := by ring
    have hX_nn : 0 ≤ X := by dsimp [X]; positivity
    linarith [mul_le_mul_of_nonneg_right h18B hX_nn]
  calc
    (uniformWordPairMeasure m k).real
        {ω | (2 + γ₀) * X ≤ (maskedWordLcs (fun _ _ ↦ true) ω : ℝ)}
      ≤ Real.exp (4 * (P : ℝ) + 5 * (K : ℝ)) * (2 * Real.exp (-(γ₀ ^ 2 / 1024) * X)) :=
        hunion.trans (mul_le_mul_of_nonneg_right hcard_V (by positivity))
    _ = 2 * Real.exp ((4 * (P : ℝ) + 5 * (K : ℝ)) - (γ₀ ^ 2 / 1024) * X) := by
        rw [← mul_left_comm 2, ← Real.exp_add]; congr 2; ring
    _ ≤ 2 * Real.exp (-c₂ * X) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        dsimp [c₂]; linarith

end CorridorUpperTail

/-! ### Kiwi–Loebl–Matoušek Concentration and High-Noise Deletion Codes -/

section MainTheorems

/-- **Kiwi–Loebl–Matoušek Random-Word LCS Concentration** (Kiwi, Loebl, and Matoušek 2004):
for every `γ > 0`, there exist `c, K₀, M₀ > 0` such that for every finite nonempty
alphabet `α` (`k = Fintype.card α`) and block length `m : ℕ` with `K₀ ≤ √k` and `M₀ ≤ m / √k`,
the uniform fraction of word pairs `(u, v) ∈ (Fin m → α) × (Fin m → α)` satisfying
`γ * (m / √k) ≤ |wordLcsLen u v - 2 * (m / √k)|` is at most `exp (- c * (m / √k))`. -/
theorem kiwi_loebl_matousek_wordLcsLen {γ : ℝ} (hγ : 0 < γ) :
    ∃ (c K₀ M₀ : ℝ), 0 < c ∧ 0 < K₀ ∧ 0 < M₀ ∧
      ∀ {α : Type*} [Fintype α] [Nonempty α] (m : ℕ),
        K₀ ≤ Real.sqrt (Fintype.card α : ℝ) →
        M₀ ≤ (m : ℝ) / Real.sqrt (Fintype.card α : ℝ) →
        ((Set.ncard {uv : (Fin m → α) × (Fin m → α) |
            γ * ((m : ℝ) / Real.sqrt (Fintype.card α : ℝ)) ≤
              |(wordLcsLen uv.1 uv.2 : ℝ) -
                2 * ((m : ℝ) / Real.sqrt (Fintype.card α : ℝ))|} : ℝ) /
          ((Fintype.card α : ℝ) ^ m * (Fintype.card α : ℝ) ^ m)) ≤
          Real.exp (-c * ((m : ℝ) / Real.sqrt (Fintype.card α : ℝ))) := by
  set γ₀ : ℝ := min γ 1
  have hγ₀_pos : 0 < γ₀ := lt_min hγ zero_lt_one
  have hγ₀_le1 : γ₀ ≤ 1 := min_le_right _ _
  have hγ₀_le : γ₀ ≤ γ := min_le_left _ _
  rcases wordLcs_lower_tail_fin hγ₀_pos hγ₀_le1 with ⟨c₁, K₁, M₁, hc₁, hK₁, hM₁, hlo⟩
  rcases wordLcs_upper_tail_fin hγ₀_pos hγ₀_le1 with ⟨c₂, K₂, M₂, hc₂, hK₂, hM₂, hup⟩
  set c₀ : ℝ := min c₁ c₂
  have hc₀_pos : 0 < c₀ := lt_min hc₁ hc₂
  set c : ℝ := c₀ / 2
  set K₀ : ℝ := max K₁ K₂
  set M₀ : ℝ := max (max M₁ M₂) (4 / c₀)
  refine ⟨c, K₀, M₀, by positivity, by positivity, by positivity, ?_⟩
  intro α _ _ m hK₀ hM₀
  set k : ℕ := Fintype.card α
  have hk_pos : 0 < k := Fintype.card_pos
  have := isProbabilityMeasure_uniformWordPairMeasure m hk_pos
  set X : ℝ := (m : ℝ) / Real.sqrt (k : ℝ)
  let eα : Fin k ≃ α := (Fintype.equivFin α).symm
  let ePair : (Fin m ⊕ Fin m → Fin k) ≃ (Fin m → α) × (Fin m → α) :=
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) (Fin k)).trans
      (Equiv.prodCongr (Equiv.piCongrRight fun _ ↦ eα) (Equiv.piCongrRight fun _ ↦ eα))
  let Badα : Set ((Fin m → α) × (Fin m → α)) :=
    {uv | γ * X ≤ |(wordLcsLen uv.1 uv.2 : ℝ) - 2 * X|}
  let BadFin : Set (Fin m ⊕ Fin m → Fin k) :=
    {ω | γ₀ * X ≤ |(maskedWordLcs (fun _ _ ↦ true) ω : ℝ) - 2 * X|}
  have hncard_le : Set.ncard Badα ≤ Set.ncard BadFin := by
    have himg : ePair.symm '' Badα ⊆ BadFin := by
      rintro ω ⟨⟨u, v⟩, huv, rfl⟩
      dsimp [Badα] at huv
      dsimp [BadFin]
      have heq_lcs : maskedWordLcs (fun _ _ ↦ true) (ePair.symm (u, v)) = wordLcsLen u v := by
        rw [maskedWordLcs_true_eq]
        have hu : ePair.symm (u, v) ∘ Sum.inl = eα.symm ∘ u := rfl
        have hv : ePair.symm (u, v) ∘ Sum.inr = eα.symm ∘ v := rfl
        rw [hu, hv, wordLcsLen_comp_equiv eα.symm]
      rw [heq_lcs]
      exact (mul_le_mul_of_nonneg_right hγ₀_le (by positivity)).trans huv
    rw [← Set.ncard_image_of_injective Badα ePair.symm.injective]
    exact Set.ncard_le_ncard himg (Set.toFinite BadFin)
  let decBad : DecidablePred (· ∈ BadFin) := Classical.decPred _
  have hfin_prob : (Set.ncard BadFin : ℝ) / ((k : ℝ) ^ m * (k : ℝ) ^ m) =
      (uniformWordPairMeasure m k).real BadFin := by
    have h1 := @uniformWordPairMeasure_real_eq m k hk_pos (· ∈ BadFin) decBad
    have h2 : Set.ncard BadFin = (@Finset.filter _ (· ∈ BadFin) decBad Finset.univ).card := by
      have hcoe : ((@Finset.filter _ (· ∈ BadFin) decBad Finset.univ : Finset _) : Set _) =
          BadFin := by ext ω; simp
      exact (congrArg Set.ncard hcoe.symm).trans (Set.ncard_coe_finset _)
    rw [h2, show (k : ℝ) ^ m * (k : ℝ) ^ m = (k : ℝ) ^ (2 * m) by rw [two_mul, pow_add]]
    exact h1.symm
  have hsub_tails : BadFin ⊆
      {ω | (maskedWordLcs (fun _ _ ↦ true) ω : ℝ) ≤ (2 - γ₀) * X} ∪
        {ω | (2 + γ₀) * X ≤ (maskedWordLcs (fun _ _ ↦ true) ω : ℝ)} := by
    intro ω hω
    dsimp [BadFin] at hω
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inr (show (2 + γ₀) * X ≤ (maskedWordLcs (fun _ _ ↦ true) ω : ℝ) by linarith)
    · exact Or.inl (show (maskedWordLcs (fun _ _ ↦ true) ω : ℝ) ≤ (2 - γ₀) * X by linarith)
  have hprob_ub : (uniformWordPairMeasure m k).real BadFin ≤ 4 * Real.exp (-c₀ * X) := by
    have h1 := hlo ((le_max_left _ _).trans hK₀)
      ((le_max_left _ _).trans ((le_max_left _ _).trans hM₀))
    have h2 := hup ((le_max_right _ _).trans hK₀)
      ((le_max_right _ _).trans ((le_max_left _ _).trans hM₀))
    have he1 : Real.exp (-c₁ * X) ≤ Real.exp (-c₀ * X) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left c₁ c₂, show 0 ≤ X by positivity])
    have he2 : Real.exp (-c₂ * X) ≤ Real.exp (-c₀ * X) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right c₁ c₂, show 0 ≤ X by positivity])
    have hun := (measureReal_mono hsub_tails
      (measure_ne_top (uniformWordPairMeasure m k) _)).trans (measureReal_union_le _ _)
    linarith
  have h4exp : 4 * Real.exp (-c₀ * X) ≤ Real.exp (-c * X) := by
    have hX_c₀ : 4 / c₀ ≤ X := (le_max_right _ _).trans hM₀
    have hcX : 2 ≤ c * X := by
      dsimp [c]; have := (div_le_iff₀ hc₀_pos).mp hX_c₀; linarith
    have h4_le : (4 : ℝ) ≤ Real.exp (c * X) := by
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h := Real.add_one_le_exp 1
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      exact he2.trans (Real.exp_le_exp.mpr hcX)
    calc
      4 * Real.exp (-c₀ * X) ≤ Real.exp (c * X) * Real.exp (-c₀ * X) :=
        mul_le_mul_of_nonneg_right h4_le (Real.exp_pos _).le
      _ = Real.exp (-c * X) := by rw [← Real.exp_add]; congr 1; dsimp [c]; ring
  calc
    (Set.ncard Badα : ℝ) / ((k : ℝ) ^ m * (k : ℝ) ^ m)
      ≤ (Set.ncard BadFin : ℝ) / ((k : ℝ) ^ m * (k : ℝ) ^ m) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hncard_le) (by positivity)
    _ = (uniformWordPairMeasure m k).real BadFin := hfin_prob
    _ ≤ 4 * Real.exp (-c₀ * X) := hprob_ub
    _ ≤ Real.exp (-c * X) := h4exp

private lemma card_tuple_pair_eq {W : Type*} [Fintype W] {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (P : W × W → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun f : Fin N → W ↦ P (f i, f j))).card * (Fintype.card W) ^ 2 =
      (Finset.univ.filter P).card * (Fintype.card W) ^ N := by
  classical
  let S := Finset.univ.filter (fun f : Fin N → W ↦ P (f i, f j))
  let T := Finset.univ.filter P
  let e1 : S × (W × W) ≃ T × (Fin N → W) :=
    { toFun := fun ⟨⟨f, hf⟩, ⟨a, b⟩⟩ ↦
        (⟨(f i, f j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩⟩,
          Function.update (Function.update f i a) j b)
      invFun := fun ⟨⟨⟨u, v⟩, huv⟩, g⟩ ↦
        (⟨Function.update (Function.update g i u) j v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [Function.update_of_ne hij] using (Finset.mem_filter.mp huv).2⟩⟩,
          (g i, g j))
      left_inv := fun ⟨⟨f, _⟩, ⟨a, b⟩⟩ ↦ by
        ext1
        · apply Subtype.ext; ext idx
          by_cases h1 : idx = j
          · subst h1; simp
          · by_cases h2 : idx = i
            · subst h2; simp [Function.update_of_ne hij]
            · simp [h1, h2]
        · simp [Function.update_of_ne hij]
      right_inv := fun ⟨⟨⟨u, v⟩, _⟩, g⟩ ↦ by
        ext1
        · apply Subtype.ext; simp [Function.update_of_ne hij]
        · ext idx
          by_cases h1 : idx = j
          · subst h1; simp
          · by_cases h2 : idx = i
            · subst h2; simp [Function.update_of_ne hij]
            · simp [h1, h2] }
  have hc := Fintype.card_congr e1
  simpa only [sq, mul_assoc, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
    Fintype.card_fin] using hc

private lemma exists_fin_fracDeletionCode_of_klm {m k N : ℕ} {ε c : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hm : 1 ≤ m) (hk : 2 ≤ k) (hN : 2 ≤ N)
    (h4k : 4 / Real.sqrt (k : ℝ) ≤ ε)
    (hklm : ((Set.ncard {uv : (Fin m → Fin k) × (Fin m → Fin k) |
        1 * ((m : ℝ) / Real.sqrt (k : ℝ)) ≤
          |(wordLcsLen uv.1 uv.2 : ℝ) - 2 * ((m : ℝ) / Real.sqrt (k : ℝ))|} : ℝ) /
        ((k : ℝ) ^ m * (k : ℝ) ^ m)) ≤ Real.exp (-c * ((m : ℝ) / Real.sqrt (k : ℝ))))
    (hunion : (N : ℝ) ^ 2 * Real.exp (-c * ((m : ℝ) / Real.sqrt (k : ℝ))) ≤ 1) :
    ∃ C : Finset (Fin m → Fin k),
      C.card = N ∧ IsFracDeletionCode (1 - ε) (C : Set (Fin m → Fin k)) := by
  let P (uv : (Fin m → Fin k) × (Fin m → Fin k)) : Prop :=
    Nat.ceil (ε * (m : ℝ)) ≤ wordLcsLen uv.1 uv.2
  let decP : DecidablePred P := Classical.decPred P
  set X : ℝ := (m : ℝ) / Real.sqrt (k : ℝ)
  have hX_pos : 0 < X := by dsimp [X]; positivity
  have h3X_lt : 3 * X < (Nat.ceil (ε * (m : ℝ)) : ℝ) := by
    have h4X_le : 4 * X ≤ ε * (m : ℝ) := by
      dsimp [X]
      rw [show 4 * ((m : ℝ) / Real.sqrt (k : ℝ)) =
        (4 / Real.sqrt (k : ℝ)) * (m : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right h4k (Nat.cast_nonneg m)
    linarith [Nat.le_ceil (ε * (m : ℝ))]
  have hP_sub : (@Finset.filter _ P decP Finset.univ).card ≤
      Set.ncard {uv : (Fin m → Fin k) × (Fin m → Fin k) |
        1 * X ≤ |(wordLcsLen uv.1 uv.2 : ℝ) - 2 * X|} := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun uv huv ↦ ?_) (Set.toFinite _)
    have hp : Nat.ceil (ε * (m : ℝ)) ≤ wordLcsLen uv.1 uv.2 :=
      (@Finset.mem_filter _ P decP _ uv |>.mp huv).2
    dsimp only [Set.mem_ofPred_eq]
    have hge : (Nat.ceil (ε * (m : ℝ)) : ℝ) ≤ (wordLcsLen uv.1 uv.2 : ℝ) := by exact_mod_cast hp
    exact le_trans (by linarith) (le_abs_self _)
  let Pairs : Finset (Fin N × Fin N) := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)
  let BadF (p : Fin N × Fin N) : Finset (Fin N → (Fin m → Fin k)) :=
    @Finset.filter _ (fun f : Fin N → (Fin m → Fin k) ↦ P (f p.1, f p.2)) (Classical.decPred _)
      Finset.univ
  have hbad_lt : (Pairs.biUnion BadF).card <
      (Finset.univ : Finset (Fin N → (Fin m → Fin k))).card := by
    have hcard_W : (Fintype.card (Fin m → Fin k) : ℝ) = (k : ℝ) ^ m := by simp
    have hW_pos : (0 : ℝ) < ((k : ℝ) ^ m) ^ 2 := by positivity
    have hper_p : ∀ p ∈ Pairs, ((BadF p).card : ℝ) ≤
        Real.exp (-c * X) * ((k : ℝ) ^ m) ^ N := by
      intro p hp
      have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hcard_eq : ((BadF p).card : ℝ) * ((k : ℝ) ^ m) ^ 2 =
          ((@Finset.filter _ P decP Finset.univ).card : ℝ) * ((k : ℝ) ^ m) ^ N := by
        have hnat := @card_tuple_pair_eq (Fin m → Fin k) _ N p.1 p.2 hij P decP
        have hcast : (((BadF p).card * (Fintype.card (Fin m → Fin k)) ^ 2 : ℕ) : ℝ) =
            (((@Finset.filter _ P decP Finset.univ).card *
              (Fintype.card (Fin m → Fin k)) ^ N : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [hcard_W] using hcast
      have hdiv_le : ((@Finset.filter _ P decP Finset.univ).card : ℝ) / ((k : ℝ) ^ m) ^ 2 ≤
          Real.exp (-c * X) := by
        rw [sq]
        have hsub_r : ((@Finset.filter _ P decP Finset.univ).card : ℝ) ≤
            (Set.ncard {uv : (Fin m → Fin k) × (Fin m → Fin k) |
              1 * X ≤ |(wordLcsLen uv.1 uv.2 : ℝ) - 2 * X|} : ℝ) := Nat.cast_le.mpr hP_sub
        exact (div_le_div_of_nonneg_right hsub_r (by positivity)).trans hklm
      rw [← div_le_iff₀ (by positivity : (0 : ℝ) < ((k : ℝ) ^ m) ^ N)]
      have h1 : ((BadF p).card : ℝ) / ((k : ℝ) ^ m) ^ N =
          ((@Finset.filter _ P decP Finset.univ).card : ℝ) / ((k : ℝ) ^ m) ^ 2 := by
        rw [div_eq_div_iff (by positivity : ((k : ℝ) ^ m) ^ N ≠ 0) hW_pos.ne']
        linarith [hcard_eq]
      rwa [h1]
    have hPairs_lt : (Pairs.card : ℝ) < (N : ℝ) ^ 2 := by
      have hlt_nat : Pairs.card < N ^ 2 := by
        let diagPt : Fin N × Fin N := (⟨0, by omega⟩, ⟨0, by omega⟩)
        have hnot : diagPt ∉ Pairs := by simp [Pairs, diagPt]
        have hlt_u : Pairs.card < (Finset.univ : Finset (Fin N × Fin N)).card :=
          Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h ↦ hnot (h (Finset.mem_univ _))⟩
        simpa [sq] using hlt_u
      exact_mod_cast hlt_nat
    have hsum_lt : ((Pairs.biUnion BadF).card : ℝ) < ((k : ℝ) ^ m) ^ N := by
      have h1 : ((Pairs.biUnion BadF).card : ℝ) ≤ ∑ p ∈ Pairs, ((BadF p).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : (∑ p ∈ Pairs, ((BadF p).card : ℝ)) ≤
          (Pairs.card : ℝ) * (Real.exp (-c * X) * ((k : ℝ) ^ m) ^ N) := by
        simpa using Finset.sum_le_card_nsmul Pairs _ _ hper_p
      have h3 : (Pairs.card : ℝ) * (Real.exp (-c * X) * ((k : ℝ) ^ m) ^ N) <
          (N : ℝ) ^ 2 * (Real.exp (-c * X) * ((k : ℝ) ^ m) ^ N) :=
        mul_lt_mul_of_pos_right hPairs_lt (by positivity)
      have h4 : (N : ℝ) ^ 2 * (Real.exp (-c * X) * ((k : ℝ) ^ m) ^ N) ≤ ((k : ℝ) ^ m) ^ N := by
        have hm := mul_le_mul_of_nonneg_right hunion (by positivity : (0 : ℝ) ≤ ((k : ℝ) ^ m) ^ N)
        linarith
      linarith
    have huniv : ((Finset.univ : Finset (Fin N → (Fin m → Fin k))).card : ℝ) =
        ((k : ℝ) ^ m) ^ N := by simp
    rw [← huniv] at hsum_lt
    exact_mod_cast hsum_lt
  obtain ⟨f, _, hf_good⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  have hgood_pair : ∀ i j : Fin N, i ≠ j → wordLcsLen (f i) (f j) < Nat.ceil (ε * (m : ℝ)) := by
    intro i j hij
    by_contra hge; push Not at hge
    have hp : (i, j) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hfB : f ∈ BadF (i, j) :=
      @Finset.mem_filter _ _ _ _ f |>.mpr ⟨Finset.mem_univ f, hge⟩
    exact hf_good (Finset.mem_biUnion.mpr ⟨(i, j), hp, hfB⟩)
  have hinj_f : Function.Injective f := by
    intro i j heq
    by_contra hij
    have hlt := hgood_pair i j hij
    rw [heq, wordLcsLen_self] at hlt
    have hceil_le : Nat.ceil (ε * (m : ℝ)) ≤ m := Nat.ceil_le.mpr (by nlinarith)
    omega
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj_f, Finset.card_univ, Fintype.card_fin]
  · rw [isFracDeletionCode_iff_forall_wordLcsLen_lt_ceil (by linarith)]
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      show 1 - (1 - ε) = ε by ring]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hgood_pair i j fun hij ↦ hne (congrArg f hij)

private lemma exists_diag_fracDeletionCode_fin {m k : ℕ} {ε : ℝ} (hε : 0 < ε) (hm : 1 ≤ m) :
    ∃ C₀ : Finset (Fin m → Fin k),
      C₀.card = k ∧ IsFracDeletionCode (1 - ε) (C₀ : Set (Fin m → Fin k)) := by
  let rep : Fin k ↪ (Fin m → Fin k) :=
    ⟨fun a _ ↦ a, fun a b h ↦ congrFun h ⟨0, by omega⟩⟩
  let C₀ : Finset (Fin m → Fin k) := Finset.univ.map rep
  refine ⟨C₀, by simp [C₀], ?_⟩
  rw [isFracDeletionCode_iff_forall_wordLcsLen_lt]
  intro u hu v hv hne
  rcases Finset.mem_map.mp hu with ⟨a, _, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨b, _, rfl⟩
  have hab : a ≠ b := fun h ↦ hne (congrArg rep h)
  have hlcs0 : wordLcsLen (rep a) (rep b) = 0 := by
    by_contra hpos
    have h1 : 1 ≤ wordLcsLen (rep a) (rep b) := Nat.pos_of_ne_zero hpos
    rw [wordLcsLen_eq_gridLcsLen, le_gridLcsLen_iff] at h1
    rcases h1 with ⟨f, g, _, _, hfg⟩
    have hm0 := hfg ⟨0, by omega⟩
    rw [matchGrid_def] at hm0
    exact hab (of_decide_eq_true hm0)
  rw [hlcs0, Nat.cast_zero, show 1 - (1 - ε) = ε by ring]
  exact mul_pos hε (by exact_mod_cast hm)

private lemma transfer_fin_fracDeletionCode {α : Type*} [Fintype α] {m : ℕ} {δ : ℝ}
    (C₀ : Finset (Fin m → Fin (Fintype.card α)))
    (hC₀ : IsFracDeletionCode δ (C₀ : Set (Fin m → Fin (Fintype.card α)))) :
    ∃ C : Finset (Fin m → α),
      IsFracDeletionCode δ (C : Set (Fin m → α)) ∧ C.card = C₀.card := by
  let eWord : (Fin m → Fin (Fintype.card α)) ≃ (Fin m → α) :=
    Equiv.piCongrRight fun _ ↦ (Fintype.equivFin α).symm
  let C := C₀.map eWord.toEmbedding
  refine ⟨C, ?_, Finset.card_map _⟩
  rw [isFracDeletionCode_iff_forall_wordLcsLen_lt] at hC₀ ⊢
  intro u hu v hv hne
  rcases Finset.mem_map.mp hu with ⟨u₀, hu₀, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨v₀, hv₀, rfl⟩
  have hne₀ : u₀ ≠ v₀ := fun h ↦ hne (congrArg eWord.toEmbedding h)
  have hlcs : wordLcsLen (eWord.toEmbedding u₀) (eWord.toEmbedding v₀) = wordLcsLen u₀ v₀ :=
    wordLcsLen_comp_equiv (Fintype.equivFin α).symm u₀ v₀
  rw [hlcs]
  exact hC₀ hu₀ hv₀ hne₀

/-- **High-Noise Deletion Codes over `Θ(1 / ε ^ 2)` Alphabets**:
there exist constants `c₀ > 0` and `ε₀ ∈ (0, 1 / 2]` such that for every `ε ∈ (0, ε₀]`, every
finite alphabet `α` satisfying `(4 / ε) ^ 2 ≤ Fintype.card α ≤ 2 * (4 / ε) ^ 2`, and every positive
block length `m ≥ 1`, there exists a `(1 - ε)`-deletion code `C : Finset (Fin m → α)` of normalized
rate `blockCodeRate C ≥ c₀ * (ε / log₂(1 / ε))`. -/
theorem exists_highNoise_fracDeletionCode_sqrt_alphabet :
    ∃ (c₀ ε₀ : ℝ), 0 < c₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ {α : Type*} [Fintype α] {m : ℕ},
          (4 / ε) ^ 2 ≤ (Fintype.card α : ℝ) →
          (Fintype.card α : ℝ) ≤ 2 * (4 / ε) ^ 2 →
          1 ≤ m →
          ∃ C : Finset (Fin m → α),
            IsFracDeletionCode (1 - ε) (C : Set (Fin m → α)) ∧
            c₀ * (ε / Real.logb 2 (1 / ε)) ≤ blockCodeRate C := by
  rcases kiwi_loebl_matousek_wordLcsLen.{0} zero_lt_one with ⟨c, K₀, M₀, hc, hK₀, hM₀, hklm⟩
  set M_thr : ℝ := max M₀ (12 / c)
  have hM_thr_pos : 0 < M_thr := by positivity
  set ε₀ : ℝ := min (1 / 4) (4 / K₀)
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_half : ε₀ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  set c₀ : ℝ := min (1 / (6 * M_thr)) (c / (288 * Real.log 2))
  refine ⟨c₀, ε₀, by positivity, hε₀_pos, hε₀_half, ?_⟩
  intro ε hε_pos hε_le α _ m hk_lo hk_hi hm
  set k : ℕ := Fintype.card α
  have hε_le_q : ε ≤ 1 / 4 := hε_le.trans (min_le_left _ _)
  have hk_ge_256 : (256 : ℝ) ≤ k := by
    have h4 : (16 : ℝ) ≤ 4 / ε := by rw [le_div_iff₀ hε_pos]; linarith
    linarith [show (256 : ℝ) ≤ (4 / ε) ^ 2 by nlinarith]
  have hk_ge2 : 2 ≤ k := by exact_mod_cast (by linarith : (2 : ℝ) ≤ k)
  have hsk_lo : 4 / ε ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / ε)]; exact Real.sqrt_le_sqrt hk_lo
  have hsk_hi : Real.sqrt (k : ℝ) ≤ 6 / ε := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 / ε)]
    refine Real.sqrt_le_sqrt (hk_hi.trans ?_)
    rw [show 2 * (4 / ε) ^ 2 = 32 / ε ^ 2 by ring, show (6 / ε) ^ 2 = 36 / ε ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
  have h4_sk : 4 / Real.sqrt (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hε_pos).mp hsk_lo]
  have hlog_inv_ge2 : 2 ≤ Real.logb 2 (1 / ε) := by
    have h4 : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε_pos]; linarith
    have hlog4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h4]
  by_cases hm_small : (m : ℝ) / Real.sqrt (k : ℝ) < M_thr
  · rcases exists_diag_fracDeletionCode_fin (m := m) (k := k) hε_pos hm with
      ⟨C₀, hC₀_card, hC₀_code⟩
    rcases transfer_fin_fracDeletionCode C₀ hC₀_code with ⟨C, hC_code, hC_card⟩
    refine ⟨C, hC_code, ?_⟩
    have hlogk_pos : 0 < Real.logb 2 (k : ℝ) := Real.logb_pos (by norm_num) (by linarith)
    have hrate : blockCodeRate C = 1 / (m : ℝ) := by
      rw [blockCodeRate_def, hC_card.trans hC₀_card]
      dsimp [k] at hlogk_pos ⊢
      field_simp [hlogk_pos.ne', (show (m : ℝ) ≠ 0 by positivity)]
    rw [hrate]
    have hm_ub : (m : ℝ) ≤ (6 * M_thr) / ε := by
      have h1 : (m : ℝ) ≤ M_thr * Real.sqrt (k : ℝ) :=
        ((div_lt_iff₀ (by positivity)).mp hm_small).le
      have h2 : M_thr * Real.sqrt (k : ℝ) ≤ M_thr * (6 / ε) :=
        mul_le_mul_of_nonneg_left hsk_hi hM_thr_pos.le
      linarith [show M_thr * (6 / ε) = (6 * M_thr) / ε by ring]
    have hinv_m : ε / (6 * M_thr) ≤ 1 / (m : ℝ) := by
      simpa [one_div_div] using one_div_le_one_div_of_le (by positivity : (0 : ℝ) < m) hm_ub
    have hdiv_le : ε / Real.logb 2 (1 / ε) ≤ ε := div_le_self hε_pos.le (by linarith)
    exact ((mul_le_mul (min_le_left _ _) hdiv_le (by positivity) (by positivity)).trans_eq
      (by ring)).trans hinv_m
  · push Not at hm_small
    set X : ℝ := (m : ℝ) / Real.sqrt (k : ℝ)
    have hK₀_le : K₀ ≤ Real.sqrt (k : ℝ) := by
      have h1 : ε ≤ 4 / K₀ := hε_le.trans (min_le_right _ _)
      have h2 : K₀ ≤ 4 / ε := by
        rw [le_div_iff₀ hε_pos]; linarith [(le_div_iff₀ hK₀).mp h1]
      exact h2.trans hsk_lo
    have hcX_ge4 : 4 ≤ (c / 3) * X := by
      have := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hm_small); linarith
    have he4 : (4 : ℝ) ≤ Real.exp ((c / 3) * X) := by
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h := Real.add_one_le_exp 1
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      exact he2.trans (Real.exp_le_exp.mpr (by linarith))
    set N : ℕ := Nat.floor (Real.exp ((c / 3) * X))
    have hN_hi : (N : ℝ) ≤ Real.exp ((c / 3) * X) := Nat.floor_le (Real.exp_pos _).le
    have hN_lo : (1 / 2) * Real.exp ((c / 3) * X) ≤ (N : ℝ) := by
      linarith [Nat.sub_one_lt_floor (Real.exp ((c / 3) * X)), he4]
    have hN_ge2 : 2 ≤ N := by exact_mod_cast (by linarith : (2 : ℝ) ≤ N)
    have hunion : (N : ℝ) ^ 2 * Real.exp (-c * X) ≤ 1 := by
      have hsq : (N : ℝ) ^ 2 ≤ Real.exp ((2 * c / 3) * X) := by
        have hm1 := mul_self_le_mul_self (Nat.cast_nonneg N) hN_hi
        have h2c : (c / 3) * X + (c / 3) * X = (2 * c / 3) * X := by ring
        simpa [sq, ← Real.exp_add, h2c] using hm1
      calc
        (N : ℝ) ^ 2 * Real.exp (-c * X) ≤ Real.exp ((2 * c / 3) * X) * Real.exp (-c * X) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
        _ = Real.exp (-(c / 3) * X) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hne_fin : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (by omega)
    have hklm_fin := @hklm (Fin k) _ hne_fin m (by simpa using hK₀_le)
      (by simpa using (le_max_left _ _).trans hm_small)
    simp only [Fintype.card_fin] at hklm_fin
    rcases exists_fin_fracDeletionCode_of_klm hε_pos (by linarith) hm hk_ge2 hN_ge2 h4_sk
      hklm_fin hunion with ⟨C₀, hC₀_card, hC₀_code⟩
    rcases transfer_fin_fracDeletionCode C₀ hC₀_code with ⟨C, hC_code, hC_card⟩
    refine ⟨C, hC_code, ?_⟩
    have hlogN_ge : (c / 6) * X ≤ Real.log (N : ℝ) := by
      have h1 : Real.exp ((c / 6) * X) ≤ (1 / 2) * Real.exp ((c / 3) * X) := by
        have h2e : (2 : ℝ) ≤ Real.exp ((c / 6) * X) :=
          (by linarith [Real.add_one_le_exp 1] : (2 : ℝ) ≤ Real.exp 1).trans
            (Real.exp_le_exp.mpr (by linarith))
        have hexp_split : Real.exp ((c / 3) * X) =
            Real.exp ((c / 6) * X) * Real.exp ((c / 6) * X) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_split]; nlinarith [Real.exp_pos ((c / 6) * X)]
      rw [← Real.log_exp ((c / 6) * X)]
      exact Real.log_le_log (Real.exp_pos _) (h1.trans hN_lo)
    have hlogk_ub : Real.logb 2 (k : ℝ) ≤ 8 * Real.logb 2 (1 / ε) := by
      have hk_inv : (k : ℝ) ≤ (1 / ε) ^ (8 : ℕ) := by
        have h4 : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε_pos]; linarith
        have h32 : (32 : ℝ) ≤ (1 / ε) ^ (6 : ℕ) := by
          have : (4 : ℝ) ^ (6 : ℕ) ≤ (1 / ε) ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) h4 6
          linarith [show (4 : ℝ) ^ (6 : ℕ) = 4096 by norm_num]
        have hk32 : (k : ℝ) ≤ 32 * (1 / ε) ^ (2 : ℕ) := by
          linarith [show 2 * (4 / ε) ^ 2 = 32 * (1 / ε) ^ 2 by ring]
        exact hk32.trans ((mul_le_mul_of_nonneg_right h32 (by positivity)).trans_eq
          (by rw [← pow_add]))
      exact (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hk_inv).trans_eq
        (by rw [Real.logb_pow]; norm_num)
    rw [blockCodeRate_def, hC_card.trans hC₀_card, Real.logb]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_eps_pos : 0 < Real.logb 2 (1 / ε) := by linarith
    have hlogk_pos : 0 < Real.logb 2 (k : ℝ) := Real.logb_pos (by norm_num) (by linarith)
    dsimp [k] at hlogk_pos hlogk_ub
    have h1 : (((c / 6) * X) / Real.log 2) / ((m : ℝ) * (8 * Real.logb 2 (1 / ε))) ≤
        (Real.log (N : ℝ) / Real.log 2) / ((m : ℝ) * Real.logb 2 (Fintype.card α : ℝ)) :=
      div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hlogN_ge hlog2_pos.le)
        (mul_pos (by positivity) hlogk_pos)
        (mul_le_mul_of_nonneg_left hlogk_ub (by positivity))
    have hsk_inv : ε / 6 ≤ 1 / Real.sqrt (k : ℝ) := by
      simpa [one_div_div] using
        one_div_le_one_div_of_le (by positivity : 0 < Real.sqrt (k : ℝ)) hsk_hi
    have hid : (((c / 6) * ((m : ℝ) / Real.sqrt (k : ℝ))) / Real.log 2) /
          ((m : ℝ) * (8 * Real.logb 2 (1 / ε))) =
        (c / (48 * Real.log 2 * Real.logb 2 (1 / ε))) * (1 / Real.sqrt (k : ℝ)) := by
      field_simp [hlog2_pos.ne', (show (m : ℝ) ≠ 0 by positivity),
        hlog_eps_pos.ne', (show Real.sqrt (k : ℝ) ≠ 0 by positivity)]
      ring
    have hcoef_nn : 0 ≤ c / (48 * Real.log 2 * Real.logb 2 (1 / ε)) :=
      div_nonneg hc.le (mul_nonneg (mul_nonneg (by norm_num) hlog2_pos.le) hlog_eps_pos.le)
    have hm2 := mul_le_mul_of_nonneg_left hsk_inv hcoef_nn
    have hrate_ge : (c / (288 * Real.log 2)) * (ε / Real.logb 2 (1 / ε)) ≤
        (((c / 6) * X) / Real.log 2) / ((m : ℝ) * (8 * Real.logb 2 (1 / ε))) := by
      dsimp [X]; rw [hid]
      refine le_trans ?_ hm2
      field_simp [hlog2_pos.ne', hlog_eps_pos.ne']
      norm_num
    have hdiv_nn : 0 ≤ ε / Real.logb 2 (1 / ε) := div_nonneg hε_pos.le hlog_eps_pos.le
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hdiv_nn).trans (hrate_ge.trans h1)

end MainTheorems

end TauCeti
