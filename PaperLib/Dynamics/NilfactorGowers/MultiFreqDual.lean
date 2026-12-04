module

public import PaperLib.Dynamics.NilfactorGowers.MultiFreqBand
public import PaperLib.Dynamics.NilfactorGowers.MultiFreqBump
public import PaperLib.Dynamics.NilfactorGowers.MultiFreqOrtho

/-!
# Multi-Frequency Arithmetic Orthogonality and Dual Lifting

Discrete-to-continuous arithmetic orthogonality and dual lifting for the Ionescu–Wainger
multi-frequency multiplier theorem:

1. **Block-function zero mean & `2r`-fold arithmetic orthogonality**
   (`tsum_prod_discMult_blockFreqs_eq_zero_of_unpaired`, `exists_layer_ortho_vec_le`,
   `exists_layer_ortho_dual_le`).
2. **Dual lattice-to-integral transfer** (`tsum_prod_dual_blockFreqs_eq_avg_integral`).
3. **Vector-valued `iwBump` Khintchine lift** (`exists_layer_iwBump_cont_vec_bound`).
-/

open MeasureTheory Complex
open scoped BigOperators NNReal ENNReal

namespace MeasureTheory.IonescuWainger

noncomputable section

private lemma norm_exp_phase_dual {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    ‖Complex.exp ((c : ℂ) * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ))‖ = 1 := by
  have harg : (c : ℂ) * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ) =
      (((c * ∑ i : Fin d, u i * v i : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_of_bdd_supp_dual {d : ℕ} {R B : ℝ}
    {h : (Fin d → ℝ) → ℂ} (hmeas : AEStronglyMeasurable h volume)
    (hbdd : ∀ ξ, ‖h ξ‖ ≤ B) (hsupp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → h ξ = 0) :
    Integrable h volume := by
  have hvol : volume (symmCube d R) ≠ ⊤ := by
    have hv : (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ) :=
      rfl
    change volume (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-R) R) ≠ ⊤
    rw [hv, Measure.pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hdom : Integrable (Set.indicator (symmCube d R) (fun _ : Fin d → ℝ ↦ max B 0)) volume :=
    (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
      (integrableOn_const hvol)
  refine hdom.mono' hmeas (ae_of_all _ fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ symmCube d R
  · rw [Set.indicator_of_mem hξ]; exact (hbdd ξ).trans (le_max_left B 0)
  · have hex : ∃ i, R ≤ |ξ i| := by
      by_contra hall; push Not at hall
      exact hξ fun i _ ↦ abs_le.mp (hall i).le
    rw [Set.indicator_of_notMem hξ, hsupp ξ hex, norm_zero]

private lemma hasSum_prod_of_fintype_left_dual {ι β E : Type*} [Fintype ι] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {f : ι × β → E} {s : ι → E}
    (h : ∀ i : ι, HasSum (fun b : β ↦ f (i, b)) (s i)) :
    HasSum f (∑ i : ι, s i) := by
  classical
  have hfib : ∀ i : ι, HasSum (fun p : ι × β ↦ if p.1 = i then f p else 0) (s i) := fun i ↦ by
    have hinj : Function.Injective (fun b : β ↦ (i, b)) := fun _ _ hEq ↦ (Prod.mk.inj hEq).2
    refine (hinj.hasSum_iff (f := fun p : ι × β ↦ if p.1 = i then f p else 0) fun p hp ↦ ?_).mp ?_
    · have hne : p.1 ≠ i := fun hEq ↦ hp ⟨p.2, Prod.ext hEq.symm rfl⟩
      simp [hne]
    · simpa only [Function.comp_def, ↓reduceIte] using h i
  have hsum := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ hfib i
  refine hsum.congr_fun fun p ↦ ?_
  simp

private def fin2rProdEquiv (r : ℕ) : Fin r × Fin 2 ≃ Fin (2 * r) where
  toFun := fun ⟨j, b⟩ ↦ ⟨2 * j.1 + b.1, by omega⟩
  invFun := fun t ↦ (⟨t.1 / 2, by omega⟩, ⟨t.1 % 2, Nat.mod_lt _ (by decide)⟩)
  left_inv := fun ⟨j, b⟩ ↦ by ext <;> dsimp <;> omega
  right_inv := fun t ↦ Fin.ext (by dsimp; omega)

private def fin2rPairFunEquiv {α : Type*} (r : ℕ) :
    (Fin r → α × α) ≃ (Fin (2 * r) → α) where
  toFun := fun P t ↦ if t.1 % 2 = 0 then (P ⟨t.1 / 2, by omega⟩).1 else (P ⟨t.1 / 2, by omega⟩).2
  invFun := fun S j ↦ (S ⟨2 * j.1, by omega⟩, S ⟨2 * j.1 + 1, by omega⟩)
  left_inv := fun P ↦ funext fun j ↦ Prod.ext (by simp) (by
    have h2 : (2 * j.1 + 1) / 2 = j.1 := by omega
    simp [h2])
  right_inv := fun S ↦ funext fun t ↦ by
    by_cases h : t.1 % 2 = 0
    · simp only [h, ↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega)
    · simp only [h, ↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega)

/-! ### 1. Block-Function Zero Mean & `2r`-Fold Arithmetic Orthogonality -/

private lemma sum_primeRes_blockContFunc_eq_zero {d : ℕ} (ps : PrimeGrid)
    {S : Finset ℕ} (hSP : S ⊆ ps.P) {p : ℕ} (hpS : p ∈ S)
    {R B : ℝ} {m : (Fin d → ℝ) → ℂ}
    (hm_meas : AEStronglyMeasurable m volume) (hm_bdd : ∀ ξ, ‖m ξ‖ ≤ B)
    (hm_supp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → m ξ = 0)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (g₀ : BaseRes d ps) (g : ∀ q, PrimeRes d ps q) (x : Fin d → ℝ) :
    ∑ gp : PrimeRes d ps p,
      blockContFunc ps S m f g₀ (fun q ↦ if hq : q = p then hq ▸ gp else g q) x = 0 := by
  classical
  let upd (gp : PrimeRes d ps p) : ∀ q, PrimeRes d ps q :=
    fun q ↦ if hq : q = p then hq ▸ gp else g q
  have hS_split : S.powerset =
      (S.erase p).powerset ∪ ((S.erase p).powerset.image (insert p)) := by
    ext T
    simp only [Finset.mem_union, Finset.mem_powerset, Finset.mem_image]
    constructor
    · intro hTS
      by_cases hpT : p ∈ T
      · right; exact ⟨T.erase p, Finset.erase_subset_erase p hTS, Finset.insert_erase hpT⟩
      · left; exact Finset.subset_erase.mpr ⟨hTS, hpT⟩
    · rintro (hT | ⟨T', hT', rfl⟩)
      · exact hT.trans (Finset.erase_subset p S)
      · exact Finset.insert_subset_iff.mpr ⟨hpS, hT'.trans (Finset.erase_subset p S)⟩
  have hS_disj : Disjoint (S.erase p).powerset ((S.erase p).powerset.image (insert p)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hT2
    exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self p T'))).1 rfl
  have hspec_eq : ∀ gp : PrimeRes d ps p,
      blockContFunc ps S m f g₀ (upd gp) x =
        ∑ S' ∈ (S.erase p).powerset,
          ((-1 : ℂ) ^ (S.card - S'.card)) *
            (resContFunc ps S' m f g₀ (upd gp) x -
              resContFunc ps (insert p S') m f g₀ (upd gp) x) := by
    intro gp
    change ∑ T ∈ S.powerset, ((-1 : ℂ) ^ (S.card - T.card)) *
        resContFunc ps T m f g₀ (upd gp) x = _
    rw [hS_split, Finset.sum_union hS_disj, Finset.sum_image (by
      intro T₁ h₁ T₂ h₂ hEq
      have h1 : p ∉ T₁ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp h₁ h)).1 rfl
      have h2 : p ∉ T₂ := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp h₂ h)).1 rfl
      rw [← Finset.erase_insert h1, hEq, Finset.erase_insert h2]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S' hS' ↦ ?_
    have hsub : S' ⊆ S.erase p := Finset.mem_powerset.mp hS'
    have hpnot : p ∉ S' := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
    have hcard_lt : S'.card < S.card :=
      (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hpS)
    rw [Finset.card_insert_of_notMem hpnot]
    have hpow : (-1 : ℂ) ^ (S.card - (S'.card + 1)) = -((-1 : ℂ) ^ (S.card - S'.card)) := by
      have hsub1 : S.card - S'.card = (S.card - (S'.card + 1)) + 1 := by omega
      rw [hsub1, pow_succ]; ring
    rw [hpow]; ring
  change ∑ gp : PrimeRes d ps p, blockContFunc ps S m f g₀ (upd gp) x = 0
  simp_rw [hspec_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S' hS' ↦ ?_
  rw [← Finset.mul_sum]
  suffices hcancel : ∑ gp : PrimeRes d ps p,
      (resContFunc ps S' m f g₀ (upd gp) x -
        resContFunc ps (insert p S') m f g₀ (upd gp) x) = 0 by
    rw [hcancel, mul_zero]
  have hsub : S' ⊆ S.erase p := Finset.mem_powerset.mp hS'
  have hpnot : p ∉ S' := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  have hQ_ins : ps.blockMod (insert p S') = ps.q p * ps.blockMod S' := by
    change ps.Q₀ * (insert p S').prod ps.q = ps.q p * (ps.Q₀ * S'.prod ps.q)
    rw [Finset.prod_insert hpnot]; ring
  have hcard_p : (Fintype.card (PrimeRes d ps p) : ℂ) = (ps.q p : ℂ) ^ d := by
    have hpm : primeMod ps p = ps.q p := by
      change (if p ∈ ps.P then ps.q p else 1) = ps.q p
      exact ite_eq_left_iff.mpr fun h ↦ absurd (hSP hpS) h
    have hcard_nat : Fintype.card (PrimeRes d ps p) = (ps.q p) ^ d := by
      change Fintype.card (Fin d → ZMod (primeMod ps p)) = (ps.q p) ^ d
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ZMod.card (primeMod ps p), hpm]
    exact_mod_cast hcard_nat
  have hdep_S' : ∀ gp : PrimeRes d ps p,
      resContFunc ps S' m f g₀ (upd gp) x = resContFunc ps S' m f g₀ g x := fun gp ↦
    resContFunc_dep ps S' m f g₀ (fun q hq ↦ by
      have hne : q ≠ p := fun h ↦ hpnot (h ▸ hq)
      simp [upd, hne]) x
  simp_rw [hdep_S', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p]
  have hres_eq : ∀ (T : Finset ℕ) (g' : ∀ q, PrimeRes d ps q),
      resContFunc ps T m f g₀ g' x = ((ps.blockMod T : ℂ) ^ d) *
        ∫ ξ : Fin d → ℝ, (m ξ * ∑ y ∈ hf.toFinset,
          Set.indicator {z | matchesBlock ps T g₀ g' z} f y *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by
    intro T g'
    change ((ps.blockMod T : ℂ) ^ d) * ∫ ξ : Fin d → ℝ,
        (m ξ * ∑' y : Fin d → ℤ,
          (if matchesBlock ps T g₀ g' y then f y else 0) *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) = _
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; congr 2
    rw [tsum_eq_sum (s := hf.toFinset) fun y hy ↦ by
      have h0 : f y = 0 := by by_contra hne; exact hy (hf.mem_toFinset.mpr hne)
      simp [h0]]
    refine Finset.sum_congr rfl fun y _ ↦ congrArg (· * _) ?_
    by_cases hy : y ∈ {z | matchesBlock ps T g₀ g' z}
    · rw [Set.indicator_of_mem hy]; exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
    · rw [Set.indicator_of_notMem hy]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hy
  have hB0 : 0 ≤ max B 0 := le_max_right B 0
  have hint_gp : ∀ gp : PrimeRes d ps p,
      Integrable (fun ξ : Fin d → ℝ ↦
        (m ξ * ∑ y ∈ hf.toFinset,
          Set.indicator {z | matchesBlock ps (insert p S') g₀ (upd gp) z} f y *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) volume := by
    intro gp
    have hE : Continuous fun ξ : Fin d → ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by fun_prop
    have hE1 : ∀ ξ : Fin d → ℝ,
        ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ = 1 :=
      fun ξ ↦ by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
          norm_exp_phase_dual (2 * Real.pi) x ξ
    have hsum_c : Continuous fun ξ : Fin d → ℝ ↦ ∑ y ∈ hf.toFinset,
        Set.indicator {z | matchesBlock ps (insert p S') g₀ (upd gp) z} f y *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) :=
      continuous_finsetSum hf.toFinset fun y _ ↦ continuous_const.mul (by fun_prop)
    refine integrable_of_bdd_supp_dual (R := R) (B := max B 0 * ∑ y ∈ hf.toFinset, ‖f y‖)
      ((hm_meas.mul hsum_c.aestronglyMeasurable).mul hE.aestronglyMeasurable)
      (fun ξ ↦ ?_) (fun ξ hξ ↦ by rw [hm_supp ξ hξ, zero_mul, zero_mul])
    rw [norm_mul, hE1, mul_one, norm_mul]
    refine mul_le_mul ((hm_bdd ξ).trans (le_max_left B 0)) ?_ (norm_nonneg _) hB0
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
    rw [norm_mul]
    have h1 : ‖Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))‖ = 1 := by
      simpa [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul] using
        norm_exp_phase_dual (-2 * Real.pi) (fun i ↦ (y i : ℝ)) ξ
    rw [h1, mul_one]
    by_cases hy : y ∈ {z | matchesBlock ps (insert p S') g₀ (upd gp) z}
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, norm_zero]; exact norm_nonneg _
  rw [hres_eq S' g]
  simp_rw [hres_eq (insert p S')]
  rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun gp _ ↦ hint_gp gp,
    hQ_ins, Nat.cast_mul, mul_pow]
  simp only [mul_assoc]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  by_cases hy : y ∈ {z | matchesBlock ps S' g₀ g z}
  · rw [Set.indicator_of_mem hy]
    rw [Finset.sum_eq_single (primeProj ps y p)]
    · have hmem : y ∈ {z | matchesBlock ps (insert p S') g₀ (upd (primeProj ps y p)) z} := by
        refine ⟨hy.1, fun q hq ↦ ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · intro i; simp only [upd, ↓reduceDIte]; rfl
        · have hne : q ≠ p := fun h ↦ hpnot (h ▸ hq')
          simpa [upd, hne] using hy.2 q hq'
      rw [Set.indicator_of_mem hmem]
    · intro gp _ hne
      have hnot : y ∉ {z | matchesBlock ps (insert p S') g₀ (upd gp) z} := fun h ↦ by
        have hqp := h.2 p (Finset.mem_insert_self p S')
        simp only [upd, ↓reduceDIte] at hqp
        exact hne (funext hqp).symm
      rw [Set.indicator_of_notMem hnot]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rw [Set.indicator_of_notMem hy]
    symm; refine Finset.sum_eq_zero fun gp _ ↦ ?_
    have hnot : y ∉ {z | matchesBlock ps (insert p S') g₀ (upd gp) z} := fun h ↦
      hy ⟨h.1, fun q hq ↦ by
        have hne : q ≠ p := fun hqp ↦ hpnot (hqp ▸ hq)
        simpa [upd, hne] using h.2 q (Finset.mem_insert_of_mem hq)⟩
    rw [Set.indicator_of_notMem hnot]

public section

/-- **`2r`-fold arithmetic orthogonality on `ℤ^d`**: if `S : Fin (2 * r) → Finset ℕ` is not a
paired tuple (some prime `p` appears in exactly one `S t₀`), then the `2r`-fold product of
`blockFreqs` multipliers has exact `ℤ^d`-sum equal to `0`. -/
public theorem tsum_prod_discMult_blockFreqs_eq_zero_of_unpaired {d r : ℕ} (hr : 1 ≤ r)
    (ps : PrimeGrid) {S : Fin (2 * r) → Finset ℕ} (hSP : ∀ t, S t ⊆ ps.P)
    (hunp : ¬ isPairedTuple S) {R B : ℝ} (hR : 0 < R)
    (hRU : (r : ℝ) * R ≤ 1 / (2 * (ps.blockMod (Finset.univ.biUnion S) : ℝ)))
    {m : Fin (2 * r) → (Fin d → ℝ) → ℂ}
    (hm_meas : ∀ t, AEStronglyMeasurable (m t) volume)
    (hm_bdd : ∀ t ξ, ‖m t ξ‖ ≤ B)
    (hm_supp : ∀ t ξ, (∃ i : Fin d, R ≤ |ξ i|) → m t ξ = 0)
    {f : Fin (2 * r) → (Fin d → ℤ) → ℂ}
    (hf : ∀ t, (Function.support (f t)).Finite) :
    HasSum (fun n : Fin d → ℤ ↦
      ∏ j : Fin r,
        (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1, by omega⟩))
            (m ⟨2 * j.1, by omega⟩)) (f ⟨2 * j.1, by omega⟩) n *
          starRingEnd ℂ
            (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1 + 1, by omega⟩))
              (m ⟨2 * j.1 + 1, by omega⟩)) (f ⟨2 * j.1 + 1, by omega⟩) n))) 0 := by
  classical
  set U : Finset ℕ := Finset.univ.biUnion S
  have hUP : U ⊆ ps.P := Finset.biUnion_subset.mpr fun t _ ↦ hSP t
  set Q : ℕ := ps.blockMod U
  have hQ : 0 < Q := ps.blockMod_pos hUP
  have hS_sub_U : ∀ t : Fin (2 * r), S t ⊆ U := fun t ↦
    Finset.subset_biUnion_of_mem S (Finset.mem_univ t)
  let base : ∀ p, PrimeRes d ps p := primeProj ps 0
  have hex_p : ∃ p₀ ∈ U, ∃ t₀ : Fin (2 * r), p₀ ∈ S t₀ ∧ ∀ t : Fin (2 * r), t ≠ t₀ → p₀ ∉ S t := by
    change ¬ ∀ p ∈ U, 2 ≤ (Finset.univ.filter (fun t : Fin (2 * r) ↦ p ∈ S t)).card at hunp
    push Not at hunp
    obtain ⟨p₀, hp₀U, hlt2⟩ := hunp
    obtain ⟨t₀, _, hpt₀⟩ := Finset.mem_biUnion.mp hp₀U
    refine ⟨p₀, hp₀U, t₀, hpt₀, fun t hne hpt ↦ ?_⟩
    have hsub : ({t₀, t} : Finset (Fin (2 * r))) ⊆
        Finset.univ.filter (fun u : Fin (2 * r) ↦ p₀ ∈ S u) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpt₀⟩
      · obtain rfl := Finset.mem_singleton.mp hu'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpt⟩
    have h2 : 2 ≤ (Finset.univ.filter (fun u : Fin (2 * r) ↦ p₀ ∈ S u)).card := by
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_pair hne.symm] at hc
    omega
  obtain ⟨p₀, hp₀U, t₀, hp₀t₀, hp₀_uniq⟩ := hex_p
  let eDiv : (Fin d → ℤ) ≃ (Fin d → Fin Q) × (Fin d → ℤ) :=
    { toFun := fun n ↦ (fun i ↦ ⟨(n i % (Q : ℤ)).toNat, by
          have h0 : 0 ≤ n i % (Q : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hQ.ne')
          have hlt : n i % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hQ)
          omega⟩, fun i ↦ n i / (Q : ℤ))
      invFun := fun ⟨res, b⟩ i ↦ (Q : ℤ) * b i + ((res i : ℕ) : ℤ)
      left_inv := fun n ↦ funext fun i ↦ by
        have h0 : 0 ≤ n i % (Q : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hQ.ne')
        dsimp only; rw [Int.toNat_of_nonneg h0]; exact Int.mul_ediv_add_emod (n i) (Q : ℤ)
      right_inv := fun ⟨res, b⟩ ↦ Prod.ext (funext fun i ↦ Fin.ext <| by
        have hmod : ((Q : ℤ) * b i + ((res i : ℕ) : ℤ)) % (Q : ℤ) = ((res i : ℕ) : ℤ) := by
          rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _)
            (Int.ofNat_lt.mpr (res i).2)]
        dsimp only; rw [hmod]; exact Int.toNat_natCast (res i).1) (funext fun i ↦ by
        dsimp only
        rw [Int.mul_add_ediv_left _ _ (Int.natCast_ne_zero.mpr hQ.ne'),
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Int.ofNat_lt.mpr (res i).2), add_zero]) }
  let liftG (res : Fin d → Fin Q) : ∀ p, PrimeRes d ps p := fun p ↦
    if h : p ∈ U then (crtBlockEquiv ps hUP res).2 ⟨p, h⟩ else base p
  have hsupp_t : ∀ t : Fin (2 * r),
      ∀ ξ : Fin d → ℝ, (∃ i : Fin d, 1 / (2 * (ps.blockMod (S t) : ℝ)) ≤ |ξ i|) → m t ξ = 0 := by
    intro t ξ ⟨i, hi⟩
    have hdvd : ps.blockMod (S t) ∣ Q := ps.blockMod_dvd_of_subset (hS_sub_U t)
    have hle : (ps.blockMod (S t) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.le_of_dvd hQ hdvd
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hpos_t : (0 : ℝ) < (ps.blockMod (S t) : ℝ) := Nat.cast_pos.mpr (ps.blockMod_pos (hSP t))
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hRle : R ≤ 1 / (2 * (Q : ℝ)) := (le_mul_of_one_le_left hR.le hr1).trans hRU
    have hdiv : 1 / (2 * (Q : ℝ)) ≤ 1 / (2 * (ps.blockMod (S t) : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    exact hm_supp t ξ ⟨i, (hRle.trans hdiv).trans hi⟩
  have hspec_all : ∀ (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p),
      Integrable (fun x : Fin d → ℝ ↦
        ∏ j : Fin r, (blockContFunc ps (S ⟨2 * j.1, by omega⟩) (m ⟨2 * j.1, by omega⟩)
            (f ⟨2 * j.1, by omega⟩) g₀ g x *
          starRingEnd ℂ (blockContFunc ps (S ⟨2 * j.1 + 1, by omega⟩)
            (m ⟨2 * j.1 + 1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩) g₀ g x))) volume ∧
      ∀ c : Fin d → ℝ,
        HasSum (fun b : Fin d → ℤ ↦
            ∏ j : Fin r,
              (blockContFunc ps (S ⟨2 * j.1, by omega⟩) (m ⟨2 * j.1, by omega⟩)
                  (f ⟨2 * j.1, by omega⟩) g₀ g (fun i ↦ (Q : ℝ) * (b i : ℝ) + c i) *
                starRingEnd ℂ (blockContFunc ps (S ⟨2 * j.1 + 1, by omega⟩)
                  (m ⟨2 * j.1 + 1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩) g₀ g
                  (fun i ↦ (Q : ℝ) * (b i : ℝ) + c i))))
          (((Q : ℂ)⁻¹ ^ d) * ∫ x : Fin d → ℝ,
            ∏ j : Fin r, (blockContFunc ps (S ⟨2 * j.1, by omega⟩) (m ⟨2 * j.1, by omega⟩)
                (f ⟨2 * j.1, by omega⟩) g₀ g x *
              starRingEnd ℂ (blockContFunc ps (S ⟨2 * j.1 + 1, by omega⟩)
                (m ⟨2 * j.1 + 1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩) g₀ g x))) := by
    intro g₀ g
    have hprops := fun t : Fin (2 * r) ↦
      blockContSpec_meas_bdd_supp ps (S t) (hm_meas t) (hm_bdd t) (hm_supp t) (hf t) g₀ g
    choose Ct hCt using fun t ↦ (hprops t).2.1
    set Bmax : ℝ := ∑ t : Fin (2 * r), max (Ct t) 0
    have hBmax : ∀ t ξ, ‖blockContSpec ps (S t) (m t) (f t) g₀ g ξ‖ ≤ Bmax := fun t ξ ↦
      ((hCt t ξ).trans (le_max_left _ _)).trans
        (Finset.single_le_sum (fun u _ ↦ le_max_right (Ct u) 0) (Finset.mem_univ t))
    have hfun_eq : ∀ t x, blockContFunc ps (S t) (m t) (f t) g₀ g x =
        contFourierInv (blockContSpec ps (S t) (m t) (f t) g₀ g) x := fun t x ↦
      blockContFunc_eq_contFourierInv ps (S t) hR (hm_meas t) (hm_bdd t) (hm_supp t) (hf t) g₀ g x
    have h0 := hasSum_prod_conj_contFourierInv_lattice hr hQ hR hRU
      (fun t ↦ (hprops t).1) hBmax (fun t ↦ (hprops t).2.2) 0
    refine ⟨by simpa only [← hfun_eq] using h0.1, fun c ↦ ?_⟩
    have hc := hasSum_prod_conj_contFourierInv_lattice hr hQ hR hRU
      (fun t ↦ (hprops t).1) hBmax (fun t ↦ (hprops t).2.2) c
    simpa only [← hfun_eq] using hc.2
  have hres_sum : ∀ res : Fin d → Fin Q,
      HasSum (fun b : Fin d → ℤ ↦
          ∏ j : Fin r,
            (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1, by omega⟩))
                (m ⟨2 * j.1, by omega⟩)) (f ⟨2 * j.1, by omega⟩) (eDiv.symm (res, b)) *
              starRingEnd ℂ
                (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1 + 1, by omega⟩))
                  (m ⟨2 * j.1 + 1, by omega⟩)) (f ⟨2 * j.1 + 1, by omega⟩)
                  (eDiv.symm (res, b)))))
        (((Q : ℂ)⁻¹ ^ d) * ∫ x : Fin d → ℝ,
          ∏ j : Fin r,
            (blockContFunc ps (S ⟨2 * j.1, by omega⟩) (m ⟨2 * j.1, by omega⟩)
                (f ⟨2 * j.1, by omega⟩) (crtBlockEquiv ps hUP res).1 (liftG res) x *
              starRingEnd ℂ
                (blockContFunc ps (S ⟨2 * j.1 + 1, by omega⟩) (m ⟨2 * j.1 + 1, by omega⟩)
                  (f ⟨2 * j.1 + 1, by omega⟩) (crtBlockEquiv ps hUP res).1 (liftG res) x))) := by
    intro res
    have hmatch_b : ∀ b : Fin d → ℤ,
        baseProj ps (eDiv.symm (res, b)) = (crtBlockEquiv ps hUP res).1 ∧
        ∀ p ∈ U, primeProj ps (eDiv.symm (res, b)) p = liftG res p := by
      intro b
      have hm := (matchesBlock_iff_crt ps hUP (crtBlockEquiv ps hUP res).1 (liftG res)
        (eDiv.symm (res, b))).mpr ⟨b, funext fun i ↦ by
          have hsymm : (crtBlockEquiv ps hUP).symm
              ((crtBlockEquiv ps hUP res).1, fun p : U ↦ liftG res p.1) = res := by
            have heq : ((crtBlockEquiv ps hUP res).1, fun p : U ↦ liftG res p.1) =
                crtBlockEquiv ps hUP res := Prod.ext rfl (funext fun p ↦ by simp [liftG, p.2])
            rw [heq, Equiv.symm_apply_apply]
          simp [eDiv, hsymm, Q]⟩
      exact ⟨funext fun i ↦ hm.1 i, fun p hp ↦ funext fun i ↦ hm.2 p hp i⟩
    have hterm_eq : ∀ b : Fin d → ℤ,
        (∏ j : Fin r,
          (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1, by omega⟩))
              (m ⟨2 * j.1, by omega⟩)) (f ⟨2 * j.1, by omega⟩) (eDiv.symm (res, b)) *
            starRingEnd ℂ
              (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1 + 1, by omega⟩))
                (m ⟨2 * j.1 + 1, by omega⟩)) (f ⟨2 * j.1 + 1, by omega⟩)
                (eDiv.symm (res, b))))) =
        ∏ j : Fin r,
          (blockContFunc ps (S ⟨2 * j.1, by omega⟩) (m ⟨2 * j.1, by omega⟩)
              (f ⟨2 * j.1, by omega⟩) (crtBlockEquiv ps hUP res).1 (liftG res)
              (fun i ↦ (Q : ℝ) * (b i : ℝ) + ((res i : ℕ) : ℝ)) *
            starRingEnd ℂ
              (blockContFunc ps (S ⟨2 * j.1 + 1, by omega⟩) (m ⟨2 * j.1 + 1, by omega⟩)
                (f ⟨2 * j.1 + 1, by omega⟩) (crtBlockEquiv ps hUP res).1 (liftG res)
                (fun i ↦ (Q : ℝ) * (b i : ℝ) + ((res i : ℕ) : ℝ)))) := by
      intro b
      have heval : ∀ t : Fin (2 * r),
          discMult (multiFreqMult (blockFreqs d ps (S t)) (m t)) (f t) (eDiv.symm (res, b)) =
          blockContFunc ps (S t) (m t) (f t) (crtBlockEquiv ps hUP res).1 (liftG res)
            (fun i ↦ (Q : ℝ) * (b i : ℝ) + ((res i : ℕ) : ℝ)) := fun t ↦ by
        have hcast : (fun i : Fin d ↦ ((eDiv.symm (res, b) i : ℤ) : ℝ)) =
            fun i ↦ (Q : ℝ) * (b i : ℝ) + ((res i : ℕ) : ℝ) := funext fun i ↦ by
          dsimp only [eDiv, Equiv.coe_fn_symm_mk]; push_cast; rfl
        rw [← hcast, ← blockContFunc_eq_discMult_blockFreqs ps (hSP t) (hm_meas t) ⟨B, hm_bdd t⟩
          (hsupp_t t) (hf t) (eDiv.symm (res, b)), (hmatch_b b).1]
        exact blockContFunc_dep ps (S t) (m t) (f t) (crtBlockEquiv ps hUP res).1
          (fun p hp ↦ (hmatch_b b).2 p (hS_sub_U t hp)) _
      exact Finset.prod_congr rfl fun j _ ↦ by rw [heval, heval]
    simp_rw [hterm_eq]
    exact (hspec_all _ _).2 (fun i ↦ ((res i : ℕ) : ℝ))
  let Fn (n : Fin d → ℤ) : ℂ :=
    ∏ j : Fin r,
      (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1, by omega⟩))
          (m ⟨2 * j.1, by omega⟩)) (f ⟨2 * j.1, by omega⟩) n *
        starRingEnd ℂ
          (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1 + 1, by omega⟩))
            (m ⟨2 * j.1 + 1, by omega⟩)) (f ⟨2 * j.1 + 1, by omega⟩) n))
  have hsum_n : HasSum Fn _ :=
    (eDiv.symm.hasSum_iff (f := Fn)).mp
      (hasSum_prod_of_fintype_left_dual (f := fun p ↦ Fn (eDiv.symm p)) hres_sum)
  suffices hzero : (∑ res : Fin d → Fin Q, ((Q : ℂ)⁻¹ ^ d) * ∫ x : Fin d → ℝ,
      ∏ j : Fin r,
        (blockContFunc ps (S ⟨2 * j.1, by omega⟩) (m ⟨2 * j.1, by omega⟩)
            (f ⟨2 * j.1, by omega⟩) (crtBlockEquiv ps hUP res).1 (liftG res) x *
          starRingEnd ℂ
            (blockContFunc ps (S ⟨2 * j.1 + 1, by omega⟩) (m ⟨2 * j.1 + 1, by omega⟩)
              (f ⟨2 * j.1 + 1, by omega⟩) (crtBlockEquiv ps hUP res).1 (liftG res) x))) = 0 by
    rwa [hzero] at hsum_n
  rw [← Finset.mul_sum]
  suffices hinner0 : (∑ res : Fin d → Fin Q, ∫ x : Fin d → ℝ,
      ∏ j : Fin r,
        (blockContFunc ps (S ⟨2 * j.1, by omega⟩) (m ⟨2 * j.1, by omega⟩)
            (f ⟨2 * j.1, by omega⟩) (crtBlockEquiv ps hUP res).1 (liftG res) x *
          starRingEnd ℂ
            (blockContFunc ps (S ⟨2 * j.1 + 1, by omega⟩) (m ⟨2 * j.1 + 1, by omega⟩)
              (f ⟨2 * j.1 + 1, by omega⟩) (crtBlockEquiv ps hUP res).1 (liftG res) x))) = 0 by
    rw [hinner0, mul_zero]
  rw [← (crtBlockEquiv ps hUP).symm.sum_comp]
  have hsymm_eq : ∀ pair : BaseRes d ps × ((p : U) → PrimeRes d ps p.1),
      (crtBlockEquiv ps hUP ((crtBlockEquiv ps hUP).symm pair)).1 = pair.1 ∧
      liftG ((crtBlockEquiv ps hUP).symm pair) =
        fun p ↦ if h : p ∈ U then pair.2 ⟨p, h⟩ else base p := fun pair ↦ by
    rw [Equiv.apply_symm_apply]; exact ⟨rfl, funext fun p ↦ by simp [liftG]⟩
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun g₀ _ ↦ ?_
  let eSplit : PrimeRes d ps p₀ × ((p : U.erase p₀) → PrimeRes d ps p.1) ≃
      ((p : U) → PrimeRes d ps p.1) :=
    { toFun := fun ⟨gp, grest⟩ q ↦
        if hq : q.1 = p₀ then hq ▸ gp
        else grest ⟨q.1, Finset.mem_erase.mpr ⟨hq, q.2⟩⟩
      invFun := fun gU ↦ (gU ⟨p₀, hp₀U⟩, fun q ↦ gU ⟨q.1, (Finset.mem_erase.mp q.2).2⟩)
      left_inv := fun ⟨gp, grest⟩ ↦ Prod.ext (by simp) (funext fun q ↦ by
        have hne : q.1 ≠ p₀ := (Finset.mem_erase.mp q.2).1; simp [hne])
      right_inv := fun gU ↦ funext fun q ↦ by
        by_cases hq : q.1 = p₀
        · subst hq; simp
        · simp [hq] }
  rw [← eSplit.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun grest _ ↦ ?_
  let gBase : ∀ q, PrimeRes d ps q := fun q ↦
    if h : q ∈ U.erase p₀ then grest ⟨q, h⟩ else base q
  let upd (gp : PrimeRes d ps p₀) : ∀ q, PrimeRes d ps q :=
    fun q ↦ if hq : q = p₀ then hq ▸ gp else gBase q
  have hlift_eq : ∀ gp : PrimeRes d ps p₀,
      liftG ((crtBlockEquiv ps hUP).symm (g₀, eSplit (gp, grest))) = upd gp := fun gp ↦ by
    rw [(hsymm_eq _).2]; funext q
    by_cases hqp : q = p₀
    · subst hqp; simp [upd, eSplit, hp₀U]
    · by_cases hqU : q ∈ U
      · simp [upd, gBase, eSplit, hqp, hqU]
      · simp [upd, gBase, hqp, hqU]
  have hfirst_eq : ∀ gp : PrimeRes d ps p₀,
      (crtBlockEquiv ps hUP ((crtBlockEquiv ps hUP).symm (g₀, eSplit (gp, grest)))).1 = g₀ :=
    fun gp ↦ (hsymm_eq _).1
  simp_rw [hfirst_eq, hlift_eq]
  rw [← integral_finsetSum Finset.univ fun gp _ ↦ (hspec_all g₀ (upd gp)).1]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  let j₀ : Fin r := ⟨t₀.1 / 2, by omega⟩
  have hdep_ne : ∀ t : Fin (2 * r), t ≠ t₀ → ∀ gp : PrimeRes d ps p₀,
      blockContFunc ps (S t) (m t) (f t) g₀ (upd gp) x =
        blockContFunc ps (S t) (m t) (f t) g₀ gBase x := fun t hne gp ↦
    blockContFunc_dep ps (S t) (m t) (f t) g₀
      (g₁ := upd gp) (g₂ := gBase) (fun q hq ↦ by
        have hqp : q ≠ p₀ := fun h ↦ hp₀_uniq t hne (h ▸ hq)
        simp [upd, hqp]) x
  have hprod_split : ∀ gp : PrimeRes d ps p₀,
      (∏ j : Fin r, (blockContFunc ps (S ⟨2 * j.1, by omega⟩) (m ⟨2 * j.1, by omega⟩)
          (f ⟨2 * j.1, by omega⟩) g₀ (upd gp) x *
        starRingEnd ℂ (blockContFunc ps (S ⟨2 * j.1 + 1, by omega⟩)
          (m ⟨2 * j.1 + 1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩) g₀ (upd gp) x))) =
      (blockContFunc ps (S ⟨2 * j₀.1, by omega⟩) (m ⟨2 * j₀.1, by omega⟩)
          (f ⟨2 * j₀.1, by omega⟩) g₀ (upd gp) x *
        starRingEnd ℂ (blockContFunc ps (S ⟨2 * j₀.1 + 1, by omega⟩)
          (m ⟨2 * j₀.1 + 1, by omega⟩) (f ⟨2 * j₀.1 + 1, by omega⟩) g₀ (upd gp) x)) *
      ∏ j ∈ Finset.univ.erase j₀,
        (blockContFunc ps (S ⟨2 * j.1, by omega⟩) (m ⟨2 * j.1, by omega⟩)
            (f ⟨2 * j.1, by omega⟩) g₀ gBase x *
          starRingEnd ℂ (blockContFunc ps (S ⟨2 * j.1 + 1, by omega⟩)
            (m ⟨2 * j.1 + 1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩) g₀ gBase x)) := fun gp ↦ by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have hne0 : (⟨2 * j.1, by omega⟩ : Fin (2 * r)) ≠ t₀ := fun h ↦
      hjne (Fin.ext (by have := congrArg Fin.val h; dsimp [j₀] at this ⊢; omega))
    have hne1 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * r)) ≠ t₀ := fun h ↦
      hjne (Fin.ext (by have := congrArg Fin.val h; dsimp [j₀] at this ⊢; omega))
    rw [hdep_ne _ hne0 gp, hdep_ne _ hne1 gp]
  simp_rw [hprod_split, ← Finset.sum_mul]
  suffices hj0 : ∑ gp : PrimeRes d ps p₀,
      (blockContFunc ps (S ⟨2 * j₀.1, by omega⟩) (m ⟨2 * j₀.1, by omega⟩)
          (f ⟨2 * j₀.1, by omega⟩) g₀ (upd gp) x *
        starRingEnd ℂ (blockContFunc ps (S ⟨2 * j₀.1 + 1, by omega⟩)
          (m ⟨2 * j₀.1 + 1, by omega⟩) (f ⟨2 * j₀.1 + 1, by omega⟩) g₀ (upd gp) x)) = 0 by
    rw [hj0, zero_mul]; rfl
  have hsum_t0 : ∑ gp : PrimeRes d ps p₀,
      blockContFunc ps (S t₀) (m t₀) (f t₀) g₀ (upd gp) x = 0 :=
    sum_primeRes_blockContFunc_eq_zero ps (hSP t₀) hp₀t₀ (hm_meas t₀) (hm_bdd t₀)
      (hm_supp t₀) (hf t₀) g₀ gBase x
  by_cases heven : t₀.1 % 2 = 0
  · have ht0 : (⟨2 * j₀.1, by omega⟩ : Fin (2 * r)) = t₀ := Fin.ext (by dsimp [j₀]; omega)
    have hne1 : (⟨2 * j₀.1 + 1, by omega⟩ : Fin (2 * r)) ≠ t₀ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [j₀] at this; omega
    simp_rw [hdep_ne _ hne1, ← Finset.sum_mul, ht0]
    rw [hsum_t0, zero_mul]
  · have ht1 : (⟨2 * j₀.1 + 1, by omega⟩ : Fin (2 * r)) = t₀ := Fin.ext (by dsimp [j₀]; omega)
    have hne0 : (⟨2 * j₀.1, by omega⟩ : Fin (2 * r)) ≠ t₀ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [j₀] at this; omega
    simp_rw [hdep_ne _ hne0, ← Finset.mul_sum, ht1, ← map_sum]
    rw [hsum_t0, map_zero, mul_zero]

private lemma ortho_vec_sum_2r_le {d M l r : ℕ} (P : Finset ℕ) (Cve : ℝ≥0)
    (hCve : ∀ w : Finset ℕ → ℝ, (∀ A, 0 ≤ w A) →
      ∑ S ∈ (Fintype.piFinset fun _ : Fin (2 * r) ↦ P.powersetCard l).filter isPairedTuple,
        ∏ t : Fin (2 * r), w (S t) ≤ (Cve : ℝ) * (∑ A ∈ P.powersetCard l, w A ^ 2) ^ r)
    (hB : Finset ℕ → Fin M → (Fin d → ℤ) → ℂ)
    (hsumm_rhs : Summable fun n : Fin d → ℤ ↦
      (∑ A ∈ P.powersetCard l, ∑ k : Fin M, ‖hB A k n‖ ^ 2) ^ r)
    (hunp_zero : ∀ S ∈ Fintype.piFinset (fun _ : Fin (2 * r) ↦ P.powersetCard l),
      ¬ isPairedTuple S →
      ∑' n : Fin d → ℤ,
        (∏ j : Fin r, ∑ k : Fin M,
          hB (S ⟨2 * j.1, by omega⟩) k n * starRingEnd ℂ (hB (S ⟨2 * j.1 + 1, by omega⟩) k n)) =
        0) :
    ∑' n : Fin d → ℤ, (∑ k : Fin M, ‖∑ S ∈ P.powersetCard l, hB S k n‖ ^ 2) ^ r ≤
      (Cve : ℝ) * ∑' n : Fin d → ℤ, (∑ A ∈ P.powersetCard l, ∑ k : Fin M, ‖hB A k n‖ ^ 2) ^ r := by
  classical
  let allS := Fintype.piFinset fun _ : Fin (2 * r) ↦ P.powersetCard l
  let goodS := allS.filter isPairedTuple
  let termS (S : Fin (2 * r) → Finset ℕ) (n : Fin d → ℤ) : ℂ :=
    ∏ j : Fin r, ∑ k : Fin M,
      hB (S ⟨2 * j.1, by omega⟩) k n * starRingEnd ℂ (hB (S ⟨2 * j.1 + 1, by omega⟩) k n)
  have hterm_le : ∀ S ∈ allS, ∀ n : Fin d → ℤ,
      ‖termS S n‖ ≤ ∏ t : Fin (2 * r), Real.sqrt (∑ k : Fin M, ‖hB (S t) k n‖ ^ 2) := by
    intro S _ n
    let w : Finset ℕ → ℝ := fun A ↦ Real.sqrt (∑ k : Fin M, ‖hB A k n‖ ^ 2)
    have hpair_prod : ∏ t : Fin (2 * r), w (S t) =
        ∏ j : Fin r, (w (S ⟨2 * j.1, by omega⟩) * w (S ⟨2 * j.1 + 1, by omega⟩)) := by
      rw [← (fin2rProdEquiv r).prod_comp, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Fin.prod_univ_two]; rfl
    change ‖termS S n‖ ≤ ∏ t : Fin (2 * r), w (S t)
    rw [hpair_prod, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    calc ‖∑ k : Fin M, hB (S ⟨2 * j.1, by omega⟩) k n *
            starRingEnd ℂ (hB (S ⟨2 * j.1 + 1, by omega⟩) k n)‖
        ≤ ∑ k : Fin M, ‖hB (S ⟨2 * j.1, by omega⟩) k n‖ *
            ‖hB (S ⟨2 * j.1 + 1, by omega⟩) k n‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, Complex.norm_conj])
      _ ≤ w (S ⟨2 * j.1, by omega⟩) * w (S ⟨2 * j.1 + 1, by omega⟩) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
            (fun k ↦ ‖hB (S ⟨2 * j.1, by omega⟩) k n‖)
            (fun k ↦ ‖hB (S ⟨2 * j.1 + 1, by omega⟩) k n‖)
  have hS_summ : ∀ S ∈ allS, Summable (termS S) := fun S hS ↦ by
    refine Summable.of_norm_bounded (g := fun n : Fin d → ℤ ↦
        (∑ A ∈ P.powersetCard l, ∑ k : Fin M, ‖hB A k n‖ ^ 2) ^ r) hsumm_rhs fun n ↦ ?_
    refine (hterm_le S hS n).trans ?_
    let tot := ∑ A ∈ P.powersetCard l, ∑ k : Fin M, ‖hB A k n‖ ^ 2
    have hprod_le : ∏ t : Fin (2 * r), Real.sqrt (∑ k : Fin M, ‖hB (S t) k n‖ ^ 2) ≤
        ∏ _t : Fin (2 * r), Real.sqrt tot :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun t _ ↦
        Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun A ↦ ∑ k : Fin M, ‖hB A k n‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Fintype.mem_piFinset.mp hS t))
    refine hprod_le.trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hexpand : ∀ n : Fin d → ℤ,
      (((∑ k : Fin M, ‖∑ S ∈ P.powersetCard l, hB S k n‖ ^ 2) ^ r : ℝ) : ℂ) =
        ∑ S ∈ allS, termS S n := by
    intro n
    have hpair : ∀ k : Fin M,
        ((‖∑ S ∈ P.powersetCard l, hB S k n‖ ^ 2 : ℝ) : ℂ) =
          ∑ p ∈ (P.powersetCard l) ×ˢ (P.powersetCard l),
            hB p.1 k n * starRingEnd ℂ (hB p.2 k n) := fun k ↦ by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
        map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    have hinner : (((∑ k : Fin M, ‖∑ S ∈ P.powersetCard l, hB S k n‖ ^ 2 : ℝ) : ℂ)) =
        ∑ p ∈ (P.powersetCard l) ×ˢ (P.powersetCard l),
          ∑ k : Fin M, hB p.1 k n * starRingEnd ℂ (hB p.2 k n) := by
      rw [Complex.ofReal_sum]; simp_rw [hpair]; exact Finset.sum_comm
    rw [Complex.ofReal_pow, hinner, Finset.sum_pow']
    refine Finset.sum_bij (fun Q _ ↦ fin2rPairFunEquiv r Q) ?_
      (fun _ _ _ _ h ↦ (fin2rPairFunEquiv r).injective h) ?_ ?_
    · intro Q hQ
      refine Fintype.mem_piFinset.mpr fun t ↦ ?_
      have ht := Finset.mem_product.mp (Fintype.mem_piFinset.mp hQ ⟨t.1 / 2, by omega⟩)
      dsimp only [fin2rPairFunEquiv, Equiv.coe_fn_mk]; split_ifs
      · exact ht.1
      · exact ht.2
    · intro S hS
      refine ⟨(fin2rPairFunEquiv r).symm S, Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hS _, Fintype.mem_piFinset.mp hS _⟩,
        (fin2rPairFunEquiv r).apply_symm_apply S⟩
    · intro Q _
      refine Finset.prod_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have h2 : (2 * j.1 + 1) / 2 = j.1 := by omega
      simp [fin2rPairFunEquiv, h2]
  have hpt_good : ∀ n : Fin d → ℤ,
      ∑ S ∈ goodS, ‖termS S n‖ ≤
        (Cve : ℝ) * (∑ A ∈ P.powersetCard l, ∑ k : Fin M, ‖hB A k n‖ ^ 2) ^ r := by
    intro n
    let w : Finset ℕ → ℝ := fun A ↦ Real.sqrt (∑ k : Fin M, ‖hB A k n‖ ^ 2)
    calc ∑ S ∈ goodS, ‖termS S n‖
        ≤ ∑ S ∈ goodS, ∏ t : Fin (2 * r), w (S t) :=
          Finset.sum_le_sum fun S hS ↦ hterm_le S (Finset.mem_filter.mp hS).1 n
      _ ≤ (Cve : ℝ) * (∑ A ∈ P.powersetCard l, w A ^ 2) ^ r :=
          hCve w fun _ ↦ Real.sqrt_nonneg _
      _ = (Cve : ℝ) * (∑ A ∈ P.powersetCard l, ∑ k : Fin M, ‖hB A k n‖ ^ 2) ^ r := by
          congr 2; exact Finset.sum_congr rfl fun A _ ↦
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have htsum_eq : (((∑' n : Fin d → ℤ,
      (∑ k : Fin M, ‖∑ S ∈ P.powersetCard l, hB S k n‖ ^ 2) ^ r : ℝ) : ℂ)) =
      ∑ S ∈ goodS, ∑' n : Fin d → ℤ, termS S n := by
    rw [Complex.ofReal_tsum]
    simp_rw [hexpand]
    rw [Summable.tsum_finsetSum fun S hS ↦ hS_summ S hS,
      ← Finset.sum_filter_add_sum_filter_not allS isPairedTuple]
    have h0 : ∑ S ∈ allS.filter (fun S ↦ ¬ isPairedTuple S), ∑' n : Fin d → ℤ, termS S n = 0 :=
      Finset.sum_eq_zero fun S hS ↦
        hunp_zero S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2
    rw [h0, add_zero]
  have hsumm_norm_S : ∀ S ∈ goodS, Summable fun n : Fin d → ℤ ↦ ‖termS S n‖ := fun S hS ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ (Finset.single_le_sum (f := fun S ↦ ‖termS S n‖)
        (fun _ _ ↦ norm_nonneg _) hS).trans (hpt_good n))
      (hsumm_rhs.mul_left (Cve : ℝ))
  calc ∑' n : Fin d → ℤ, (∑ k : Fin M, ‖∑ S ∈ P.powersetCard l, hB S k n‖ ^ 2) ^ r
      = ‖(((∑' n : Fin d → ℤ, (∑ k : Fin M,
            ‖∑ S ∈ P.powersetCard l, hB S k n‖ ^ 2) ^ r : ℝ) : ℂ))‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ ↦
          pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)]
    _ = ‖∑ S ∈ goodS, ∑' n : Fin d → ℤ, termS S n‖ := by rw [htsum_eq]
    _ ≤ ∑ S ∈ goodS, ‖∑' n : Fin d → ℤ, termS S n‖ := norm_sum_le _ _
    _ ≤ ∑ S ∈ goodS, ∑' n : Fin d → ℤ, ‖termS S n‖ :=
        Finset.sum_le_sum fun S hS ↦ norm_tsum_le_tsum_norm (hsumm_norm_S S hS)
    _ = ∑' n : Fin d → ℤ, ∑ S ∈ goodS, ‖termS S n‖ :=
        (Summable.tsum_finsetSum hsumm_norm_S).symm
    _ ≤ ∑' n : Fin d → ℤ, (Cve : ℝ) *
          (∑ A ∈ P.powersetCard l, ∑ k : Fin M, ‖hB A k n‖ ^ 2) ^ r :=
        Summable.tsum_le_tsum hpt_good (summable_sum hsumm_norm_S)
          (hsumm_rhs.mul_left (Cve : ℝ))
    _ = (Cve : ℝ) * ∑' n : Fin d → ℤ,
          (∑ A ∈ P.powersetCard l, ∑ k : Fin M, ‖hB A k n‖ ^ 2) ^ r := tsum_mul_left

/-- **Layerwise vector-valued orthogonality + vertex elimination** (`2r`-th moment):
for fixed layer `l` and `r ≥ 1`, `‖∑_{S ∈ P.powersetCard l} hBlock S k n‖_{ℓ²(Fin M)}` in
`L^{2r}(ℤ^d)` is bounded by `C(l, r)` times the `ℓ²(S, k)` square function. -/
public theorem exists_layer_ortho_vec_le (l r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ≥0, ∀ {d : ℕ} (ps : PrimeGrid) {R B : ℝ}, 0 < R →
      (∀ U ⊆ ps.P, U.card ≤ 2 * r * l →
        (r : ℝ) * R ≤ 1 / (2 * (ps.blockMod U : ℝ))) →
      ∀ {M : ℕ} {m : Fin M → (Fin d → ℝ) → ℂ},
        (∀ k, AEStronglyMeasurable (m k) volume) →
        (∀ k ξ, ‖m k ξ‖ ≤ B) →
        (∀ k ξ, (∃ i : Fin d, R ≤ |ξ i|) → m k ξ = 0) →
      ∀ {f : (Fin d → ℤ) → ℂ}, (Function.support f).Finite →
        Summable (fun n : Fin d → ℤ ↦
          (∑ S ∈ ps.P.powersetCard l, ∑ k : Fin M,
            ‖discMult (multiFreqMult (blockFreqs d ps S) (m k)) f n‖ ^ 2) ^ r) →
        ∑' n : Fin d → ℤ,
          (∑ k : Fin M,
            ‖∑ S ∈ ps.P.powersetCard l,
              discMult (multiFreqMult (blockFreqs d ps S) (m k)) f n‖ ^ 2) ^ r ≤
        (C : ℝ) * ∑' n : Fin d → ℤ,
          (∑ S ∈ ps.P.powersetCard l, ∑ k : Fin M,
            ‖discMult (multiFreqMult (blockFreqs d ps S) (m k)) f n‖ ^ 2) ^ r := by
  classical
  obtain ⟨Cve, hCve⟩ := exists_vertex_elim_sum_le l r
  refine ⟨Cve, fun {d} ps {R B} hR hR_mod {M} {m} hm_meas hm_bdd hm_supp {f} hf hsumm_rhs ↦
    ortho_vec_sum_2r_le ps.P Cve (hCve ps.P)
      (fun S k n ↦ discMult (multiFreqMult (blockFreqs d ps S) (m k)) f n) hsumm_rhs ?_⟩
  intro S hS hunp
  have hS_sub : ∀ t, S t ⊆ ps.P := fun t ↦
    (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS t)).1
  have hS_card : (Finset.univ.biUnion S).card ≤ 2 * r * l := by
    calc (Finset.univ.biUnion S).card
        ≤ ∑ t : Fin (2 * r), (S t).card := Finset.card_biUnion_le
      _ = ∑ _t : Fin (2 * r), l := Finset.sum_congr rfl fun t _ ↦
          (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS t)).2
      _ = 2 * r * l := by simp
  have hrew : (fun n : Fin d → ℤ ↦ ∏ j : Fin r, ∑ k : Fin M,
      discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1, by omega⟩)) (m k)) f n *
      starRingEnd ℂ
        (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1 + 1, by omega⟩)) (m k)) f n)) =
      fun n ↦ ∑ k : Fin r → Fin M, ∏ j : Fin r,
        (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1, by omega⟩)) (m (k j))) f n *
          starRingEnd ℂ (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1 + 1, by omega⟩))
            (m (k j))) f n)) :=
    funext fun n ↦ Fintype.prod_sum _
  rw [hrew]
  have hzero_k : ∀ k : Fin r → Fin M,
      HasSum (fun n : Fin d → ℤ ↦ ∏ j : Fin r,
        (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1, by omega⟩)) (m (k j))) f n *
          starRingEnd ℂ (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1 + 1, by omega⟩))
            (m (k j))) f n))) 0 := fun k ↦ by
    have h0 := tsum_prod_discMult_blockFreqs_eq_zero_of_unpaired hr ps hS_sub hunp hR
      (hR_mod _ (Finset.biUnion_subset.mpr fun t _ ↦ hS_sub t) hS_card)
      (m := fun t ↦ m (k ⟨t.1 / 2, by omega⟩)) (fun _ ↦ hm_meas _) (fun _ ↦ hm_bdd _)
      (fun _ ↦ hm_supp _) (f := fun _ ↦ f) (fun _ ↦ hf)
    refine h0.congr_fun fun n ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have hj0 : (⟨(2 * j.1) / 2, by omega⟩ : Fin r) = j := Fin.ext (by dsimp only; omega)
    have hj1 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin r) = j := Fin.ext (by dsimp only; omega)
    rw [hj0, hj1]
  simpa only [Finset.sum_const_zero] using (hasSum_sum fun k _ ↦ hzero_k k).tsum_eq

/-- **Layerwise dual orthogonality + vertex elimination** (`2r`-th moment):
for the dual operator `H S n = ∑ k, discMult (multiFreqMult (blockFreqs d ps S) (m k)) (g k) n`,
summing over `S ∈ ps.P.powersetCard l` is controlled by the `ℓ²(S)` square function. -/
public theorem exists_layer_ortho_dual_le (l r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ≥0, ∀ {d : ℕ} (ps : PrimeGrid) {R B : ℝ}, 0 < R →
      (∀ U ⊆ ps.P, U.card ≤ 2 * r * l →
        (r : ℝ) * R ≤ 1 / (2 * (ps.blockMod U : ℝ))) →
      ∀ {M : ℕ} {m : Fin M → (Fin d → ℝ) → ℂ},
        (∀ k, AEStronglyMeasurable (m k) volume) →
        (∀ k ξ, ‖m k ξ‖ ≤ B) →
        (∀ k ξ, (∃ i : Fin d, R ≤ |ξ i|) → m k ξ = 0) →
      ∀ {g : Fin M → (Fin d → ℤ) → ℂ}, (∀ k, (Function.support (g k)).Finite) →
        Summable (fun n : Fin d → ℤ ↦
          (∑ S ∈ ps.P.powersetCard l,
            ‖∑ k : Fin M, discMult (multiFreqMult (blockFreqs d ps S) (m k)) (g k) n‖ ^ 2) ^ r) →
        ∑' n : Fin d → ℤ,
          ‖∑ S ∈ ps.P.powersetCard l,
            ∑ k : Fin M, discMult (multiFreqMult (blockFreqs d ps S) (m k)) (g k) n‖ ^ (2 * r) ≤
        (C : ℝ) * ∑' n : Fin d → ℤ,
          (∑ S ∈ ps.P.powersetCard l,
            ‖∑ k : Fin M, discMult (multiFreqMult (blockFreqs d ps S) (m k)) (g k) n‖ ^ 2) ^ r := by
  classical
  obtain ⟨Cve, hCve⟩ := exists_vertex_elim_sum_le l r
  refine ⟨Cve, fun {d} ps {R B} hR hR_mod {M} {m} hm_meas hm_bdd hm_supp {g} hg hsumm_rhs ↦ ?_⟩
  let H (S : Finset ℕ) (n : Fin d → ℤ) : ℂ :=
    ∑ k : Fin M, discMult (multiFreqMult (blockFreqs d ps S) (m k)) (g k) n
  have hmain := ortho_vec_sum_2r_le (M := 1) ps.P Cve (hCve ps.P)
    (fun S _ n ↦ H S n) (by simpa only [Fin.sum_univ_one] using hsumm_rhs) ?_
  · simpa only [Fin.sum_univ_one, pow_mul] using hmain
  · intro S hS hunp
    have hS_sub : ∀ t, S t ⊆ ps.P := fun t ↦
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS t)).1
    have hS_card : (Finset.univ.biUnion S).card ≤ 2 * r * l := by
      calc (Finset.univ.biUnion S).card
          ≤ ∑ t : Fin (2 * r), (S t).card := Finset.card_biUnion_le
        _ = ∑ _t : Fin (2 * r), l := Finset.sum_congr rfl fun t _ ↦
            (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS t)).2
        _ = 2 * r * l := by simp
    have hrew : (fun n : Fin d → ℤ ↦ ∏ j : Fin r, ∑ _ : Fin 1,
        H (S ⟨2 * j.1, by omega⟩) n * starRingEnd ℂ (H (S ⟨2 * j.1 + 1, by omega⟩) n)) =
        fun n ↦ ∑ k : Fin (2 * r) → Fin M, ∏ j : Fin r,
          (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1, by omega⟩))
              (m (k ⟨2 * j.1, by omega⟩))) (g (k ⟨2 * j.1, by omega⟩)) n *
            starRingEnd ℂ (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1 + 1, by omega⟩))
              (m (k ⟨2 * j.1 + 1, by omega⟩))) (g (k ⟨2 * j.1 + 1, by omega⟩)) n)) := by
      funext n
      simp only [Fin.sum_univ_one]
      rw [← (fin2rPairFunEquiv r).sum_comp]
      have hpair : ∀ j : Fin r,
          H (S ⟨2 * j.1, by omega⟩) n * starRingEnd ℂ (H (S ⟨2 * j.1 + 1, by omega⟩) n) =
            ∑ p : Fin M × Fin M,
              discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1, by omega⟩)) (m p.1))
                (g p.1) n *
              starRingEnd ℂ (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1 + 1, by omega⟩))
                (m p.2)) (g p.2) n) := fun j ↦ by
        dsimp only [H]; rw [map_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
      simp_rw [hpair, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun P _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      have h2 : (2 * j.1 + 1) / 2 = j.1 := by omega
      simp [fin2rPairFunEquiv, h2]
    rw [hrew]
    have hzero_k : ∀ k : Fin (2 * r) → Fin M,
        HasSum (fun n : Fin d → ℤ ↦ ∏ j : Fin r,
          (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1, by omega⟩))
              (m (k ⟨2 * j.1, by omega⟩))) (g (k ⟨2 * j.1, by omega⟩)) n *
            starRingEnd ℂ (discMult (multiFreqMult (blockFreqs d ps (S ⟨2 * j.1 + 1, by omega⟩))
              (m (k ⟨2 * j.1 + 1, by omega⟩))) (g (k ⟨2 * j.1 + 1, by omega⟩)) n))) 0 :=
      fun k ↦ tsum_prod_discMult_blockFreqs_eq_zero_of_unpaired hr ps hS_sub hunp hR
        (hR_mod _ (Finset.biUnion_subset.mpr fun t _ ↦ hS_sub t) hS_card)
        (m := fun t ↦ m (k t)) (fun _ ↦ hm_meas _) (fun _ ↦ hm_bdd _)
        (fun _ ↦ hm_supp _) (f := fun t ↦ g (k t)) (fun _ ↦ hg _)
    simpa only [Finset.sum_const_zero] using (hasSum_sum fun k _ ↦ hzero_k k).tsum_eq

/-! ### 2. Dual Lattice-to-Integral Transfer & Vector-Valued `iwBump` Khintchine Lift -/

/-- **Dual lattice-to-integral transfer**: lifts `r`-fold products of
`‖∑ k, discMult (multiFreqMult (blockFreqs d ps (S j)) (m k)) (g k) n‖²` on `ℤ^d` to the exact
residue-averaged `ℝ^d` integral of `blockContFunc`. -/
public theorem tsum_prod_dual_blockFreqs_eq_avg_integral {d r M : ℕ} (hr : 1 ≤ r)
    (ps : PrimeGrid) {S : Fin r → Finset ℕ} (hSP : ∀ j, S j ⊆ ps.P)
    {R B : ℝ} (hR : 0 < R)
    (hRU : (r : ℝ) * R ≤ 1 / (2 * (ps.blockMod (Finset.univ.biUnion S) : ℝ)))
    {m : Fin M → (Fin d → ℝ) → ℂ}
    (hm_meas : ∀ k, AEStronglyMeasurable (m k) volume)
    (hm_bdd : ∀ k ξ, ‖m k ξ‖ ≤ B)
    (hm_supp : ∀ k ξ, (∃ i : Fin d, R ≤ |ξ i|) → m k ξ = 0)
    {g : Fin M → (Fin d → ℤ) → ℂ} (hg : ∀ k, (Function.support (g k)).Finite)
    (base : ∀ p, PrimeRes d ps p) :
    (∀ g₀ g', Integrable (fun x : Fin d → ℝ ↦
        ∏ j : Fin r, ‖∑ k : Fin M, blockContFunc ps (S j) (m k) (g k) g₀ g' x‖ ^ 2) volume) ∧
    HasSum (fun n : Fin d → ℤ ↦
        ∏ j : Fin r, ‖∑ k : Fin M,
          discMult (multiFreqMult (blockFreqs d ps (S j)) (m k)) (g k) n‖ ^ 2)
      (finAvg fun g₀ : BaseRes d ps ↦
        finAvgOn ps.P base fun g' ↦
          ∫ x : Fin d → ℝ, ∏ j : Fin r,
            ‖∑ k : Fin M, blockContFunc ps (S j) (m k) (g k) g₀ g' x‖ ^ 2) := by
  classical
  set U : Finset ℕ := Finset.univ.biUnion S
  have hUP : U ⊆ ps.P := Finset.biUnion_subset.mpr fun j _ ↦ hSP j
  set Q : ℕ := ps.blockMod U
  have hQ : 0 < Q := ps.blockMod_pos hUP
  have hS_sub_U : ∀ j : Fin r, S j ⊆ U := fun j ↦ Finset.subset_biUnion_of_mem S (Finset.mem_univ j)
  have hspec_all : ∀ (g₀ : BaseRes d ps) (g' : ∀ p, PrimeRes d ps p),
      Integrable (fun x : Fin d → ℝ ↦
        ∏ j : Fin r, ‖∑ k : Fin M, blockContFunc ps (S j) (m k) (g k) g₀ g' x‖ ^ 2) volume ∧
      ∀ c : Fin d → ℝ,
        HasSum (fun b : Fin d → ℤ ↦
            ∏ j : Fin r, ‖∑ k : Fin M, blockContFunc ps (S j) (m k) (g k) g₀ g'
              (fun i ↦ (Q : ℝ) * (b i : ℝ) + c i)‖ ^ 2)
          ((Q : ℝ)⁻¹ ^ d * ∫ x : Fin d → ℝ,
            ∏ j : Fin r, ‖∑ k : Fin M, blockContFunc ps (S j) (m k) (g k) g₀ g' x‖ ^ 2) := by
    intro g₀ g'
    let spec (j : Fin r) (ξ : Fin d → ℝ) : ℂ :=
      ∑ k : Fin M, blockContSpec ps (S j) (m k) (g k) g₀ g' ξ
    have hprops := fun (j : Fin r) (k : Fin M) ↦
      blockContSpec_meas_bdd_supp ps (S j) (hm_meas k) (hm_bdd k) (hm_supp k) (hg k) g₀ g'
    choose Cjk hCjk using fun j k ↦ (hprops j k).2.1
    set Bmax : ℝ := ∑ j : Fin r, ∑ k : Fin M, max (Cjk j k) 0
    have hspec_meas : ∀ j, AEStronglyMeasurable (spec j) volume := fun j ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hprops j k).1
    have hspec_bdd : ∀ j ξ, ‖spec j ξ‖ ≤ Bmax := fun j ξ ↦
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
        (hCjk j k ξ).trans (le_max_left _ _)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0)
          (Finset.mem_univ j)))
    have hspec_supp : ∀ j ξ, (∃ i : Fin d, R ≤ |ξ i|) → spec j ξ = 0 := fun j ξ hξ ↦
      Finset.sum_eq_zero fun k _ ↦ (hprops j k).2.2 ξ hξ
    have hfun_eq : ∀ j x, ∑ k : Fin M, blockContFunc ps (S j) (m k) (g k) g₀ g' x =
        contFourierInv (spec j) x := fun j x ↦ by
      simp_rw [fun k ↦ blockContFunc_eq_contFourierInv ps (S j) hR (hm_meas k) (hm_bdd k)
        (hm_supp k) (hg k) g₀ g' x]
      change ∑ k : Fin M, ∫ ξ : Fin d → ℝ,
          blockContSpec ps (S j) (m k) (g k) g₀ g' ξ *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
        ∫ ξ : Fin d → ℝ, (∑ k : Fin M, blockContSpec ps (S j) (m k) (g k) g₀ g' ξ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
      simp_rw [Finset.sum_mul]
      refine (integral_finsetSum Finset.univ fun k _ ↦ ?_).symm
      have hEc : Continuous fun ξ : Fin d → ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by
        fun_prop
      have hE1 : ∀ ξ : Fin d → ℝ, ‖Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ = 1 := fun ξ ↦ by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
          norm_exp_phase_dual (2 * Real.pi) x ξ
      exact integrable_of_bdd_supp_dual (R := R) (B := max (Cjk j k) 0)
        ((hprops j k).1.mul hEc.aestronglyMeasurable)
        (fun ξ ↦ by rw [norm_mul, hE1, mul_one]; exact (hCjk j k ξ).trans (le_max_left _ _))
        (fun ξ hξ ↦ by rw [(hprops j k).2.2 ξ hξ, zero_mul])
    have h0 := hasSum_prod_sq_contFourierInv_lattice hr hQ hR hRU hspec_meas hspec_bdd hspec_supp 0
    refine ⟨by simpa only [← hfun_eq] using h0.1, fun c ↦ ?_⟩
    have hc := hasSum_prod_sq_contFourierInv_lattice hr hQ hR hRU hspec_meas hspec_bdd hspec_supp c
    simpa only [← hfun_eq] using hc.2
  refine ⟨fun g₀ g' ↦ (hspec_all g₀ g').1, ?_⟩
  let eDiv : (Fin d → ℤ) ≃ (Fin d → Fin Q) × (Fin d → ℤ) :=
    { toFun := fun n ↦ (fun i ↦ ⟨(n i % (Q : ℤ)).toNat, by
          have h0 : 0 ≤ n i % (Q : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hQ.ne')
          have hlt : n i % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hQ)
          omega⟩, fun i ↦ n i / (Q : ℤ))
      invFun := fun ⟨res, b⟩ i ↦ (Q : ℤ) * b i + ((res i : ℕ) : ℤ)
      left_inv := fun n ↦ funext fun i ↦ by
        have h0 : 0 ≤ n i % (Q : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hQ.ne')
        dsimp only; rw [Int.toNat_of_nonneg h0]; exact Int.mul_ediv_add_emod (n i) (Q : ℤ)
      right_inv := fun ⟨res, b⟩ ↦ Prod.ext (funext fun i ↦ Fin.ext <| by
        have hmod : ((Q : ℤ) * b i + ((res i : ℕ) : ℤ)) % (Q : ℤ) = ((res i : ℕ) : ℤ) := by
          rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _)
            (Int.ofNat_lt.mpr (res i).2)]
        dsimp only; rw [hmod]; exact Int.toNat_natCast (res i).1) (funext fun i ↦ by
        dsimp only
        rw [Int.mul_add_ediv_left _ _ (Int.natCast_ne_zero.mpr hQ.ne'),
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Int.ofNat_lt.mpr (res i).2), add_zero]) }
  let liftG (res : Fin d → Fin Q) : ∀ p, PrimeRes d ps p := fun p ↦
    if h : p ∈ U then (crtBlockEquiv ps hUP res).2 ⟨p, h⟩ else base p
  have hsupp_jk : ∀ (j : Fin r) (k : Fin M) (ξ : Fin d → ℝ),
      (∃ i : Fin d, 1 / (2 * (ps.blockMod (S j) : ℝ)) ≤ |ξ i|) → m k ξ = 0 := by
    intro j k ξ ⟨i, hi⟩
    have hdvd : ps.blockMod (S j) ∣ Q := ps.blockMod_dvd_of_subset (hS_sub_U j)
    have hle : (ps.blockMod (S j) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.le_of_dvd hQ hdvd
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hpos_j : (0 : ℝ) < (ps.blockMod (S j) : ℝ) := Nat.cast_pos.mpr (ps.blockMod_pos (hSP j))
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hRle : R ≤ 1 / (2 * (Q : ℝ)) := (le_mul_of_one_le_left hR.le hr1).trans hRU
    have hdiv : 1 / (2 * (Q : ℝ)) ≤ 1 / (2 * (ps.blockMod (S j) : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    exact hm_supp k ξ ⟨i, (hRle.trans hdiv).trans hi⟩
  have hres_sum : ∀ res : Fin d → Fin Q,
      HasSum (fun b : Fin d → ℤ ↦
          ∏ j : Fin r, ‖∑ k : Fin M,
            discMult (multiFreqMult (blockFreqs d ps (S j)) (m k)) (g k)
              (eDiv.symm (res, b))‖ ^ 2)
        ((Q : ℝ)⁻¹ ^ d * ∫ x : Fin d → ℝ,
          ∏ j : Fin r, ‖∑ k : Fin M, blockContFunc ps (S j) (m k) (g k)
            (crtBlockEquiv ps hUP res).1 (liftG res) x‖ ^ 2) := by
    intro res
    have hmatch_b : ∀ b : Fin d → ℤ,
        baseProj ps (eDiv.symm (res, b)) = (crtBlockEquiv ps hUP res).1 ∧
        ∀ p ∈ U, primeProj ps (eDiv.symm (res, b)) p = liftG res p := by
      intro b
      have hm := (matchesBlock_iff_crt ps hUP (crtBlockEquiv ps hUP res).1 (liftG res)
        (eDiv.symm (res, b))).mpr ⟨b, funext fun i ↦ by
          have hsymm : (crtBlockEquiv ps hUP).symm
              ((crtBlockEquiv ps hUP res).1, fun p : U ↦ liftG res p.1) = res := by
            have heq : ((crtBlockEquiv ps hUP res).1, fun p : U ↦ liftG res p.1) =
                crtBlockEquiv ps hUP res := Prod.ext rfl (funext fun p ↦ by simp [liftG, p.2])
            rw [heq, Equiv.symm_apply_apply]
          simp [eDiv, hsymm, Q]⟩
      exact ⟨funext fun i ↦ hm.1 i, fun p hp ↦ funext fun i ↦ hm.2 p hp i⟩
    have hterm_eq : ∀ b : Fin d → ℤ,
        (∏ j : Fin r, ‖∑ k : Fin M,
            discMult (multiFreqMult (blockFreqs d ps (S j)) (m k)) (g k)
              (eDiv.symm (res, b))‖ ^ 2) =
        ∏ j : Fin r, ‖∑ k : Fin M, blockContFunc ps (S j) (m k) (g k)
            (crtBlockEquiv ps hUP res).1 (liftG res)
            (fun i ↦ (Q : ℝ) * (b i : ℝ) + ((res i : ℕ) : ℝ))‖ ^ 2 := fun b ↦
      Finset.prod_congr rfl fun j _ ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
        (Finset.sum_congr rfl fun k _ ↦ by
          have hcast : (fun i : Fin d ↦ ((eDiv.symm (res, b) i : ℤ) : ℝ)) =
              fun i ↦ (Q : ℝ) * (b i : ℝ) + ((res i : ℕ) : ℝ) := funext fun i ↦ by
            dsimp only [eDiv, Equiv.coe_fn_symm_mk]; push_cast; rfl
          rw [← hcast, ← blockContFunc_eq_discMult_blockFreqs ps (hSP j) (hm_meas k) ⟨B, hm_bdd k⟩
            (hsupp_jk j k) (hg k) (eDiv.symm (res, b)), (hmatch_b b).1]
          exact blockContFunc_dep ps (S j) (m k) (g k) (crtBlockEquiv ps hUP res).1
            (fun p hp ↦ (hmatch_b b).2 p (hS_sub_U j hp)) _)
    simp_rw [hterm_eq]
    exact (hspec_all _ _).2 (fun i ↦ ((res i : ℕ) : ℝ))
  let Fn (n : Fin d → ℤ) : ℝ :=
    ∏ j : Fin r, ‖∑ k : Fin M,
      discMult (multiFreqMult (blockFreqs d ps (S j)) (m k)) (g k) n‖ ^ 2
  have hsum_n : HasSum Fn _ :=
    (eDiv.symm.hasSum_iff (f := Fn)).mp
      (hasSum_prod_of_fintype_left_dual (f := fun p ↦ Fn (eDiv.symm p)) hres_sum)
  have hrhs : (∑ res : Fin d → Fin Q, (Q : ℝ)⁻¹ ^ d * ∫ x : Fin d → ℝ,
      ∏ j : Fin r, ‖∑ k : Fin M, blockContFunc ps (S j) (m k) (g k)
        (crtBlockEquiv ps hUP res).1 (liftG res) x‖ ^ 2) =
      finAvg fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g' ↦
        ∫ x : Fin d → ℝ, ∏ j : Fin r,
          ‖∑ k : Fin M, blockContFunc ps (S j) (m k) (g k) g₀ g' x‖ ^ 2 := by
    have hcard_Q : (Fintype.card (BaseRes d ps) : ℝ) *
        (Fintype.card ((p : U) → PrimeRes d ps p.1) : ℝ) = (Q : ℝ) ^ d := by
      have h1 : Fintype.card (BaseRes d ps × ((p : U) → PrimeRes d ps p.1)) =
          Fintype.card (Fin d → Fin Q) := Fintype.card_congr (crtBlockEquiv ps hUP).symm
      have h2 : Fintype.card (Fin d → Fin Q) = Q ^ d := by simp
      rw [Fintype.card_prod, h2] at h1
      exact_mod_cast h1
    rw [← Finset.mul_sum, ← (crtBlockEquiv ps hUP).symm.sum_comp, Fintype.sum_prod_type]
    have hinv : (Q : ℝ)⁻¹ ^ d = (Fintype.card (BaseRes d ps) : ℝ)⁻¹ *
        (Fintype.card ((p : U) → PrimeRes d ps p.1) : ℝ)⁻¹ := by
      rw [inv_pow, ← hcard_Q, mul_inv]
    rw [hinv, mul_assoc]
    change (Fintype.card (BaseRes d ps) : ℝ)⁻¹ *
        ((Fintype.card ((p : U) → PrimeRes d ps p.1) : ℝ)⁻¹ * _) =
      (Fintype.card (BaseRes d ps) : ℝ)⁻¹ * ∑ g₀ : BaseRes d ps,
        finAvgOn ps.P base fun g' ↦ ∫ x : Fin d → ℝ,
          ∏ j : Fin r, ‖∑ k : Fin M, blockContFunc ps (S j) (m k) (g k) g₀ g' x‖ ^ 2
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₀ _ ↦ ?_
    have hUeq : (Fintype.card ((p : U) → PrimeRes d ps p.1) : ℝ)⁻¹ *
        ∑ gU : (p : U) → PrimeRes d ps p.1,
          ∫ x : Fin d → ℝ, ∏ j : Fin r, ‖∑ k : Fin M, blockContFunc ps (S j) (m k) (g k)
            (crtBlockEquiv ps hUP ((crtBlockEquiv ps hUP).symm (g₀, gU))).1
            (liftG ((crtBlockEquiv ps hUP).symm (g₀, gU))) x‖ ^ 2 =
        finAvgOn U base fun g' ↦ ∫ x : Fin d → ℝ,
          ∏ j : Fin r, ‖∑ k : Fin M, blockContFunc ps (S j) (m k) (g k) g₀ g' x‖ ^ 2 := by
      change _ = (Fintype.card ((p : U) → PrimeRes d ps p.1) : ℝ)⁻¹ * _
      congr 1
      refine Finset.sum_congr rfl fun gU _ ↦ ?_
      rw [Equiv.apply_symm_apply]
      refine integral_congr_ae (ae_of_all _ fun x ↦ Finset.prod_congr rfl fun j _ ↦ ?_)
      congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact blockContFunc_dep ps (S j) (m k) (g k) g₀
        (fun p hp ↦ by simp [liftG, hS_sub_U j hp]) x
    rw [hUeq]
    have hdisj : Disjoint U (ps.P \ U) := Finset.disjoint_sdiff
    conv_rhs => rw [← Finset.union_sdiff_of_subset hUP, finAvgOn_union hdisj]
    refine congrArg (finAvgOn U base) (funext fun g' ↦ ?_)
    exact (finAvgOn_of_disjoint_dep hdisj.symm g' (S := U)
      (f := fun g'' ↦ ∫ x : Fin d → ℝ,
        ∏ j : Fin r, ‖∑ k : Fin M, blockContFunc ps (S j) (m k) (g k) g₀ g'' x‖ ^ 2)
      fun g₁ g₂ hEq ↦ integral_congr_ae (ae_of_all _ fun x ↦ Finset.prod_congr rfl fun j _ ↦ by
        congr 2; exact Finset.sum_congr rfl fun k _ ↦
          blockContFunc_dep ps (S j) (m k) (g k) g₀ (fun p hp ↦ hEq p (hS_sub_U j hp)) x)).symm
  rwa [hrhs] at hsum_n

/-- **Vector-valued continuous `iwBump` square-function bound** at even exponent `2r` (`r ≥ 1`),
lifted from scalar `exists_layer_iwBump_cont_sq_bound` via even-exponent Hilbert Khintchine. -/
public theorem exists_layer_iwBump_cont_vec_bound (d : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ (ps : PrimeGrid) (R : ℝ), 0 < R →
      (∀ S ⊆ ps.P, S.card ≤ 2 * k → 16 * R * (ps.blockMod S : ℝ) ≤ 1) →
      ∀ {M : ℕ} (g : Fin M → (Fin d → ℤ) → ℂ), (∀ j, (Function.support (g j)).Finite) →
      ∀ (base : ∀ p, PrimeRes d ps p),
        finAvg (fun g₀ : BaseRes d ps ↦
          finAvgOn ps.P base (fun g' ↦
            ∫ x : Fin d → ℝ,
              (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
                ‖blockContFunc ps S (iwBump d R) (g j) g₀ g' x‖ ^ 2) ^ r)) ≤
          (C : ℝ) * ∑' n : Fin d → ℤ, (∑ j : Fin M, ‖g j n‖ ^ 2) ^ r := by
  classical
  obtain ⟨Cb, hCb⟩ := exists_layer_iwBump_cont_sq_bound d hr k
  obtain ⟨Ck, hCk⟩ := exists_hilbert_khintchine_upper_even r
  refine ⟨Cb * Ck, fun ps R hR hR_mod {M} g hg base ↦ ?_⟩
  let gEps (ε : Fin M → Bool) (n : Fin d → ℤ) : ℂ := ∑ j : Fin M, radSign (ε j) * g j n
  let U : Finset (Fin d → ℤ) := Finset.univ.biUnion fun j : Fin M ↦ (hg j).toFinset
  have hgEps_fin : ∀ ε : Fin M → Bool, (Function.support (gEps ε)).Finite := fun ε ↦
    U.finite_toSet.subset fun n hn ↦ by
      rw [Function.mem_support] at hn
      by_contra hnm; apply hn
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : g j n = 0 := by
        by_contra hne; exact hnm (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ j, (hg j).mem_toFinset.mpr hne⟩))
      rw [h0, mul_zero]
  have hlin : ∀ (ε : Fin M → Bool) (S : Finset ℕ) (g₀ : BaseRes d ps)
      (g' : ∀ p, PrimeRes d ps p) (x : Fin d → ℝ),
      blockContFunc ps S (iwBump d R) (gEps ε) g₀ g' x =
        ∑ j : Fin M, radSign (ε j) * blockContFunc ps S (iwBump d R) (g j) g₀ g' x := by
    intro ε S g₀ g' x
    have hres_lin : ∀ S' ∈ S.powerset,
        resContFunc ps S' (iwBump d R) (gEps ε) g₀ g' x =
          ∑ j : Fin M, radSign (ε j) * resContFunc ps S' (iwBump d R) (g j) g₀ g' x := by
      intro S' _
      have hsub_eps : (hgEps_fin ε).toFinset ⊆ U := fun y hy ↦ by
        have hne : gEps ε y ≠ 0 := (hgEps_fin ε).mem_toFinset.mp hy
        by_contra hnm; apply hne
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 : g j y = 0 := by
          by_contra hj; exact hnm (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_univ j, (hg j).mem_toFinset.mpr hj⟩)
        rw [h0, mul_zero]
      have hsub_j : ∀ j : Fin M, (hg j).toFinset ⊆ U := fun j ↦
        Finset.subset_biUnion_of_mem (fun i : Fin M ↦ (hg i).toFinset) (Finset.mem_univ j)
      have hsum_U : ∀ (h : (Fin d → ℤ) → ℂ) (hh : (Function.support h).Finite), hh.toFinset ⊆ U →
          resContFunc ps S' (iwBump d R) h g₀ g' x =
            ((ps.blockMod S' : ℂ) ^ d) * ∑ y ∈ U,
              Set.indicator {z | matchesBlock ps S' g₀ g' z} h y *
                iwKernel d R (fun i ↦ x i - (y i : ℝ)) := fun h hh hsub ↦ by
        rw [resContFunc_iwBump_eq_sum ps S' hR hh g₀ g' x]
        congr 1; refine Finset.sum_subset hsub fun y _ hy ↦ ?_
        have h0 : h y = 0 := by by_contra hne; exact hy (hh.mem_toFinset.mpr hne)
        simp [Set.indicator, h0]
      rw [hsum_U (gEps ε) (hgEps_fin ε) hsub_eps]
      simp_rw [fun j ↦ hsum_U (g j) (hg j) (hsub_j j)]
      have hcomm : (∑ j : Fin M, radSign (ε j) * (((ps.blockMod S' : ℂ) ^ d) *
          ∑ y ∈ U, Set.indicator {z | matchesBlock ps S' g₀ g' z} (g j) y *
            iwKernel d R (fun i ↦ x i - (y i : ℝ)))) =
          ((ps.blockMod S' : ℂ) ^ d) * ∑ y ∈ U,
            (∑ j : Fin M, radSign (ε j) * Set.indicator {z | matchesBlock ps S' g₀ g' z} (g j) y) *
              iwKernel d R (fun i ↦ x i - (y i : ℝ)) := by
        simp_rw [← mul_assoc, mul_comm (radSign _) ((ps.blockMod S' : ℂ) ^ d), mul_assoc,
          ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcomm]; congr 1
      refine Finset.sum_congr rfl fun y _ ↦ congrArg (· * _) ?_
      by_cases hy : y ∈ {z | matchesBlock ps S' g₀ g' z}
      · simp [Set.indicator_of_mem hy, gEps]
      · simp [Set.indicator_of_notMem hy]
    change ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) *
        resContFunc ps S' (iwBump d R) (gEps ε) g₀ g' x =
      ∑ j : Fin M, radSign (ε j) * ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) *
        resContFunc ps S' (iwBump d R) (g j) g₀ g' x
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S' hS' ↦ ?_
    rw [hres_lin S' hS', Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  let eS : Fin (Fintype.card {S // S ∈ ps.P.powersetCard k}) ≃ {S // S ∈ ps.P.powersetCard k} :=
    (Fintype.equivFin _).symm
  have hkhin_pt : ∀ (g₀ : BaseRes d ps) (g' : ∀ p, PrimeRes d ps p) (x : Fin d → ℝ),
      (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
        ‖blockContFunc ps S (iwBump d R) (g j) g₀ g' x‖ ^ 2) ^ r ≤
      finAvg fun ε : Fin M → Bool ↦
        (∑ S ∈ ps.P.powersetCard k,
          ‖blockContFunc ps S (iwBump d R) (gEps ε) g₀ g' x‖ ^ 2) ^ r := by
    intro g₀ g' x
    have hlow := hilbert_khintchine_lower_even (ι := Fin M)
      (M := Fintype.card {S // S ∈ ps.P.powersetCard k})
      (fun j idx ↦ blockContFunc ps (eS idx).1 (iwBump d R) (g j) g₀ g' x) r
    have hL : ∑ j : Fin M, ∑ idx,
        ‖blockContFunc ps (eS idx).1 (iwBump d R) (g j) g₀ g' x‖ ^ 2 =
        ∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
          ‖blockContFunc ps S (iwBump d R) (g j) g₀ g' x‖ ^ 2 := by
      have h1 : ∀ j : Fin M, ∑ idx, ‖blockContFunc ps (eS idx).1 (iwBump d R) (g j) g₀ g' x‖ ^ 2 =
          ∑ S ∈ ps.P.powersetCard k, ‖blockContFunc ps S (iwBump d R) (g j) g₀ g' x‖ ^ 2 :=
        fun j ↦ by
          rw [eS.sum_comp (fun S : {S // S ∈ ps.P.powersetCard k} ↦
            ‖blockContFunc ps S.1 (iwBump d R) (g j) g₀ g' x‖ ^ 2)]
          exact Finset.sum_coe_sort (ps.P.powersetCard k)
            (fun S ↦ ‖blockContFunc ps S (iwBump d R) (g j) g₀ g' x‖ ^ 2)
      simp_rw [h1]; exact Finset.sum_comm
    have hR' : ∀ ε : Fin M → Bool,
        ∑ idx, ‖∑ j : Fin M, radSign (ε j) *
            blockContFunc ps (eS idx).1 (iwBump d R) (g j) g₀ g' x‖ ^ 2 =
        ∑ S ∈ ps.P.powersetCard k, ‖blockContFunc ps S (iwBump d R) (gEps ε) g₀ g' x‖ ^ 2 := by
      intro ε
      simp_rw [← hlin ε _ g₀ g' x]
      rw [eS.sum_comp (fun S : {S // S ∈ ps.P.powersetCard k} ↦
        ‖blockContFunc ps S.1 (iwBump d R) (gEps ε) g₀ g' x‖ ^ 2)]
      exact Finset.sum_coe_sort (ps.P.powersetCard k)
        (fun S ↦ ‖blockContFunc ps S (iwBump d R) (gEps ε) g₀ g' x‖ ^ 2)
    simpa only [hL, hR'] using hlow
  have hint_eps : ∀ (g₀ : BaseRes d ps) (g' : ∀ p, PrimeRes d ps p) (ε : Fin M → Bool),
      Integrable (fun x : Fin d → ℝ ↦
        (∑ S ∈ ps.P.powersetCard k,
          ‖blockContFunc ps S (iwBump d R) (gEps ε) g₀ g' x‖ ^ 2) ^ r) volume :=
    fun g₀ g' ε ↦ integrable_pow_sum_blockContFunc_iwBump ps (ps.P.powersetCard k) hR
      (hgEps_fin ε) g₀ g' hr
  have hint_lhs : ∀ (g₀ : BaseRes d ps) (g' : ∀ p, PrimeRes d ps p),
      Integrable (fun x : Fin d → ℝ ↦
        (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
          ‖blockContFunc ps S (iwBump d R) (g j) g₀ g' x‖ ^ 2) ^ r) volume := by
    intro g₀ g'
    have hdom : Integrable (fun x : Fin d → ℝ ↦ finAvg fun ε : Fin M → Bool ↦
        (∑ S ∈ ps.P.powersetCard k,
          ‖blockContFunc ps S (iwBump d R) (gEps ε) g₀ g' x‖ ^ 2) ^ r) volume :=
      (integrable_finsetSum Finset.univ fun ε _ ↦ hint_eps g₀ g' ε).const_mul _
    have hcont : Continuous fun x : Fin d → ℝ ↦
        (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
          ‖blockContFunc ps S (iwBump d R) (g j) g₀ g' x‖ ^ 2) ^ r :=
      (continuous_finsetSum _ fun S _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
        (blockContFunc_iwBump_regularity ps S hR (hg j) g₀ g').1.norm.pow 2).pow r
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)]
    exact hkhin_pt g₀ g' x
  have hstep1 :
      finAvg (fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g' ↦ ∫ x : Fin d → ℝ,
        (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
          ‖blockContFunc ps S (iwBump d R) (g j) g₀ g' x‖ ^ 2) ^ r) ≤
      finAvg (fun ε : Fin M → Bool ↦
        finAvg (fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g' ↦ ∫ x : Fin d → ℝ,
          (∑ S ∈ ps.P.powersetCard k,
            ‖blockContFunc ps S (iwBump d R) (gEps ε) g₀ g' x‖ ^ 2) ^ r)) := by
    have hswap :
        finAvg (fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g' ↦ ∫ x : Fin d → ℝ,
          finAvg fun ε : Fin M → Bool ↦
            (∑ S ∈ ps.P.powersetCard k,
              ‖blockContFunc ps S (iwBump d R) (gEps ε) g₀ g' x‖ ^ 2) ^ r) =
        finAvg (fun ε : Fin M → Bool ↦
          finAvg (fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g' ↦ ∫ x : Fin d → ℝ,
            (∑ S ∈ ps.P.powersetCard k,
              ‖blockContFunc ps S (iwBump d R) (gEps ε) g₀ g' x‖ ^ 2) ^ r)) := by
      have hi : ∀ g₀ g',
          (∫ x : Fin d → ℝ, finAvg fun ε : Fin M → Bool ↦
            (∑ S ∈ ps.P.powersetCard k,
              ‖blockContFunc ps S (iwBump d R) (gEps ε) g₀ g' x‖ ^ 2) ^ r) =
          finAvg fun ε : Fin M → Bool ↦ ∫ x : Fin d → ℝ,
            (∑ S ∈ ps.P.powersetCard k,
              ‖blockContFunc ps S (iwBump d R) (gEps ε) g₀ g' x‖ ^ 2) ^ r := fun g₀ g' ↦ by
        change (∫ x : Fin d → ℝ, (Fintype.card (Fin M → Bool) : ℝ)⁻¹ * ∑ ε, _) =
          (Fintype.card (Fin M → Bool) : ℝ)⁻¹ * ∑ ε, ∫ x, _
        rw [integral_const_mul, integral_finsetSum Finset.univ fun ε _ ↦ hint_eps g₀ g' ε]
      simp_rw [hi]
      have hcomm1 : ∀ g₀,
          finAvgOn ps.P base (fun g' ↦ finAvg fun ε : Fin M → Bool ↦
            ∫ x : Fin d → ℝ, (∑ S ∈ ps.P.powersetCard k,
              ‖blockContFunc ps S (iwBump d R) (gEps ε) g₀ g' x‖ ^ 2) ^ r) =
          finAvg fun ε : Fin M → Bool ↦ finAvgOn ps.P base fun g' ↦
            ∫ x : Fin d → ℝ, (∑ S ∈ ps.P.powersetCard k,
              ‖blockContFunc ps S (iwBump d R) (gEps ε) g₀ g' x‖ ^ 2) ^ r := fun g₀ ↦ by
        change (Fintype.card ((p : ps.P) → PrimeRes d ps p.1) : ℝ)⁻¹ *
            ∑ gP, (Fintype.card (Fin M → Bool) : ℝ)⁻¹ * ∑ ε, _ =
          (Fintype.card (Fin M → Bool) : ℝ)⁻¹ *
            ∑ ε, (Fintype.card ((p : ps.P) → PrimeRes d ps p.1) : ℝ)⁻¹ * ∑ gP, _
        simp_rw [← Finset.mul_sum]
        rw [← mul_assoc, mul_comm ((Fintype.card ((p : ps.P) → PrimeRes d ps p.1) : ℝ)⁻¹),
          mul_assoc, Finset.sum_comm]
      simp_rw [hcomm1]
      change (Fintype.card (BaseRes d ps) : ℝ)⁻¹ *
          ∑ g₀, (Fintype.card (Fin M → Bool) : ℝ)⁻¹ * ∑ ε, _ =
        (Fintype.card (Fin M → Bool) : ℝ)⁻¹ *
          ∑ ε, (Fintype.card (BaseRes d ps) : ℝ)⁻¹ * ∑ g₀, _
      simp_rw [← Finset.mul_sum]
      rw [← mul_assoc, mul_comm ((Fintype.card (BaseRes d ps) : ℝ)⁻¹), mul_assoc, Finset.sum_comm]
    rw [← hswap]
    refine finAvg_mono fun g₀ ↦ finAvgOn_mono ps.P base fun g' ↦
      integral_mono (hint_lhs g₀ g') ((integrable_finsetSum Finset.univ
        fun ε _ ↦ hint_eps g₀ g' ε).const_mul _) (hkhin_pt g₀ g')
  have htsum_eps : ∀ ε : Fin M → Bool,
      ∑' n : Fin d → ℤ, ‖gEps ε n‖ ^ (2 * r) = ∑ n ∈ U, ‖gEps ε n‖ ^ (2 * r) := fun ε ↦
    tsum_eq_sum fun n hn ↦ by
      have h0 : gEps ε n = 0 := Finset.sum_eq_zero fun j _ ↦ by
        have hj : g j n = 0 := by
          by_contra hne; exact hn (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_univ j, (hg j).mem_toFinset.mpr hne⟩)
        rw [hj, mul_zero]
      rw [h0, norm_zero, zero_pow (by omega)]
  have htsum_g : ∑' n : Fin d → ℤ, (∑ j : Fin M, ‖g j n‖ ^ 2) ^ r =
      ∑ n ∈ U, (∑ j : Fin M, ‖g j n‖ ^ 2) ^ r :=
    tsum_eq_sum fun n hn ↦ by
      have h0 : ∑ j : Fin M, ‖g j n‖ ^ 2 = 0 := Finset.sum_eq_zero fun j _ ↦ by
        have hj : g j n = 0 := by
          by_contra hne; exact hn (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_univ j, (hg j).mem_toFinset.mpr hne⟩)
        simp [hj]
      rw [h0, zero_pow (by omega)]
  calc finAvg (fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g' ↦ ∫ x : Fin d → ℝ,
          (∑ S ∈ ps.P.powersetCard k, ∑ j : Fin M,
            ‖blockContFunc ps S (iwBump d R) (g j) g₀ g' x‖ ^ 2) ^ r)
      ≤ finAvg (fun ε : Fin M → Bool ↦
          finAvg (fun g₀ : BaseRes d ps ↦ finAvgOn ps.P base fun g' ↦ ∫ x : Fin d → ℝ,
            (∑ S ∈ ps.P.powersetCard k,
              ‖blockContFunc ps S (iwBump d R) (gEps ε) g₀ g' x‖ ^ 2) ^ r)) := hstep1
    _ ≤ finAvg (fun ε : Fin M → Bool ↦ (Cb : ℝ) * ∑' n : Fin d → ℤ, ‖gEps ε n‖ ^ (2 * r)) :=
        finAvg_mono fun ε ↦ hCb ps R hR hR_mod (gEps ε) (hgEps_fin ε) base
    _ = (Cb : ℝ) * ∑ n ∈ U, finAvg (fun ε : Fin M → Bool ↦ ‖gEps ε n‖ ^ (2 * r)) := by
        simp_rw [htsum_eps]; rw [finAvg_mul_const, finAvg_sum]
    _ ≤ (Cb : ℝ) * ∑ n ∈ U, (Ck : ℝ) * (∑ j : Fin M, ‖g j n‖ ^ 2) ^ r := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (NNReal.coe_nonneg _)
        have hup := hCk (ι := Fin M) (M := 1) (fun j _ ↦ g j n)
        simpa only [Fin.sum_univ_one, pow_mul, gEps] using hup
    _ = ((Cb * Ck : ℝ≥0) : ℝ) * ∑' n : Fin d → ℤ, (∑ j : Fin M, ‖g j n‖ ^ 2) ^ r := by
        rw [htsum_g, ← Finset.mul_sum, NNReal.coe_mul]; ring

end

end

end MeasureTheory.IonescuWainger
