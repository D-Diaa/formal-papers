module

public import PaperLib.Probability.Combinatorics.Permuton.CatalanGrafting

/-!
# Maazoun Self-Similarity of the Catalan Signed-Tree Permuton Law

Proves under standard Lean axioms that Maazoun's rescaling operator
`ProbabilityTheory.maazounTransformLaw p` preserves `catalanSignedTreePermLaw p k hk` for all
`k > 0`, and hence fixes every random permuton law with those annealed marginals.
-/

public section
noncomputable section
open Filter Function MeasureTheory PaperLib ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Multilinear Product Expansion, Color Grouping, and Exchangeability -/

private def substAtD {n : ℕ} (σ₀ : PatternPerm) (j : Fin n) (σ₁ : PatternPerm) : PatternPerm :=
  if h : σ₀.size = n then σ₀.substAt (j.cast h.symm) σ₁ else σ₀

private lemma finset_sum_measure_apply' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.sum_insert h, add_apply, ih]

private lemma pi_fin0_dirac (μ : Permuton) :
    Measure.pi (fun _ : Fin 0 ↦ μ.toMeasure) = Measure.dirac Fin.elim0 :=
  Measure.pi_eq fun s _ ↦ by rw [Measure.dirac_apply' _ .of_discrete]; simp

private lemma measure_pi_finset_sum_fin3 {k : ℕ} (f : Fin 3 → Measure (ℝ × ℝ))
    [∀ r, IsFiniteMeasure (f r)] :
    Measure.pi (fun _ : Fin k ↦ ∑ r : Fin 3, f r) =
      ∑ c : Fin k → Fin 3, Measure.pi (fun i ↦ f (c i)) := by
  have : IsFiniteMeasure (∑ r : Fin 3, f r) :=
    ⟨by rw [finset_sum_measure_apply']; exact ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _⟩
  exact Measure.pi_eq fun s _ ↦ by
    rw [finset_sum_measure_apply']; simp_rw [Measure.pi_pi, finset_sum_measure_apply']
    exact (Fintype.prod_sum fun (i : Fin k) (r : Fin 3) ↦ f r (s i)).symm

private lemma measure_pi_smul_fin {k : ℕ} (w : Fin k → ℝ≥0∞) (hw : ∀ i, w i ≠ ⊤)
    (ν : Fin k → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (ν i)] :
    Measure.pi (fun i ↦ w i • ν i) = (∏ i, w i) • Measure.pi ν := by
  have : ∀ i, IsFiniteMeasure (w i • ν i) := fun i ↦
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (hw i).lt_top (measure_lt_top _ _)⟩
  exact Measure.pi_eq fun s _ ↦ by
    rw [smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]; rfl

private lemma inducedPatternPerm_comp_equiv {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (e : Fin k ≃ Fin m) {y : Fin m → ℝ × ℝ} (hy : IsDistinctCoords y) :
    inducedPatternPerm hk (y ∘ e) = inducedPatternPerm hm y := by
  have hkm : k = m := by simpa using Fintype.card_congr e
  let σ := inducedPatternPerm hm y; have hσ : σ.size = m := size_inducedPatternPerm hm y
  obtain ⟨τ, hτ_mono, hτ_iso⟩ := (inducedPatternPerm_eq_iff_of_isDistinctCoords hm hy hσ).mp rfl
  have hye : IsDistinctCoords (y ∘ e) := (isDistinctCoords_def (y ∘ e)).mpr
    ⟨fun _ _ h ↦ e.injective (hy.fst h), fun _ _ h ↦ e.injective (hy.snd h)⟩
  let τ' : Equiv.Perm (Fin k) := (finCongr hkm).trans (τ.trans e.symm)
  have hval : ∀ r : Fin k, (y ∘ e) (τ' r) = y (τ (r.cast hkm)) := fun r ↦ by
    change y (e (e.symm (τ (r.cast hkm)))) = _; rw [e.apply_symm_apply]
  refine (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hye (hσ.trans hkm.symm)).mpr
    ⟨τ', fun a b hab ↦ ?_, fun a b ↦ ?_⟩
  · change ((y ∘ e) (τ' a)).1 < ((y ∘ e) (τ' b)).1
    rw [hval, hval]; exact hτ_mono (show a.cast hkm < b.cast hkm from hab)
  · change σ.perm (a.cast _) < σ.perm (b.cast _) ↔ ((y ∘ e) (τ' a)).2 < ((y ∘ e) (τ' b)).2
    rw [hval, hval]; simpa [Fin.cast] using hτ_iso (a.cast hkm) (b.cast hkm)

private def canonColor (n₀ n₁ n₂ : ℕ) (i : Fin (n₀ + n₁ + n₂)) : Fin 3 :=
  if i.val < n₀ then 0 else if i.val < n₀ + n₁ then 1 else 2

private def split2 {a b : ℕ} (f : Fin a → ℝ × ℝ) (g : Fin b → ℝ × ℝ) : Fin (a + b) → ℝ × ℝ :=
  fun i ↦ if h : i.val < a then f ⟨i.val, h⟩ else g ⟨i.val - a, by omega⟩

private def split3 (n₀ n₁ n₂ : ℕ)
    (x : (Fin n₀ → ℝ × ℝ) × ((Fin n₁ → ℝ × ℝ) × (Fin n₂ → ℝ × ℝ))) : Fin (n₀ + n₁ + n₂) → ℝ × ℝ :=
  fun i ↦ if h0 : i.val < n₀ then x.1 ⟨i.val, h0⟩
    else if h1 : i.val < n₀ + n₁ then x.2.1 ⟨i.val - n₀, by omega⟩
    else x.2.2 ⟨i.val - (n₀ + n₁), by omega⟩

private lemma measurable_split3 (n₀ n₁ n₂ : ℕ) : Measurable (split3 n₀ n₁ n₂) :=
  measurable_pi_iff.mpr fun _ ↦ by
    dsimp only [split3]; split_ifs <;> first | exact (measurable_pi_apply _).comp measurable_fst |
      exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd) |
      exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)

private lemma measurePreserving_split3 {n₀ n₁ n₂ : ℕ} (f : Fin 3 → Measure (ℝ × ℝ))
    [∀ r, IsProbabilityMeasure (f r)] :
    MeasurePreserving (split3 n₀ n₁ n₂)
      ((Measure.pi fun _ : Fin n₀ ↦ f 0).prod
        ((Measure.pi fun _ : Fin n₁ ↦ f 1).prod (Measure.pi fun _ : Fin n₂ ↦ f 2)))
      (Measure.pi fun i ↦ f (canonColor n₀ n₁ n₂ i)) := by
  refine ⟨measurable_split3 n₀ n₁ n₂, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  let s₀ : Fin n₀ → Set (ℝ × ℝ) := fun i ↦ s ⟨i.val, by omega⟩
  let s₁ : Fin n₁ → Set (ℝ × ℝ) := fun i ↦ s ⟨n₀ + i.val, by omega⟩
  let s₂ : Fin n₂ → Set (ℝ × ℝ) := fun i ↦ s ⟨n₀ + n₁ + i.val, by omega⟩
  have hpre : split3 n₀ n₁ n₂ ⁻¹' Set.univ.pi s =
      (Set.univ.pi s₀) ×ˢ ((Set.univ.pi s₁) ×ˢ (Set.univ.pi s₂)) := by
    ext ⟨x₀, x₁, x₂⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, split3]
    refine ⟨fun h ↦ ⟨fun i ↦ by simpa [s₀, i.isLt] using h ⟨i.val, by omega⟩,
      fun i ↦ by simpa [s₁, show ¬ n₀ + i.val < n₀ by omega,
        show n₀ + i.val < n₀ + n₁ by omega] using h ⟨n₀ + i.val, by omega⟩,
      fun i ↦ by simpa [s₂, show ¬ n₀ + n₁ + i.val < n₀ by omega,
        show ¬ n₀ + n₁ + i.val < n₀ + n₁ by omega] using h ⟨n₀ + n₁ + i.val, by omega⟩⟩,
      fun ⟨h0, h1, h2⟩ i ↦ by
        split_ifs with hi0 hi1
        · exact h0 ⟨i.val, hi0⟩
        · convert h1 ⟨i.val - n₀, by omega⟩ using 2; ext; dsimp; omega
        · convert h2 ⟨i.val - (n₀ + n₁), by omega⟩ using 2; ext; dsimp; omega⟩
  rw [Measure.map_apply (measurable_split3 n₀ n₁ n₂) (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
    Fin.prod_univ_add, Fin.prod_univ_add, ← mul_assoc]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ by
      simp only [canonColor, Fin.val_castAdd, i.isLt, ↓reduceIte, s₀]; rfl)
    (Finset.prod_congr rfl fun i _ ↦ by simp only [canonColor, Fin.val_castAdd, Fin.val_natAdd,
      show ¬ n₀ + i.val < n₀ by omega, show n₀ + i.val < n₀ + n₁ by omega, ↓reduceIte, s₁]; rfl))
    (Finset.prod_congr rfl fun i _ ↦ by simp only [canonColor, Fin.val_natAdd, show ¬ n₀ + n₁ +
      i.val < n₀ by omega, show ¬ n₀ + n₁ + i.val < n₀ + n₁ by omega, ↓reduceIte, s₂]; rfl)

private lemma exists_equiv_canonColor {k n₀ n₁ n₂ : ℕ} (c : Fin k → Fin 3)
    (h0 : (Finset.univ.filter fun i ↦ c i = 0).card = n₀)
    (h1 : (Finset.univ.filter fun i ↦ c i = 1).card = n₁) (hsum : n₀ + n₁ + n₂ = k) :
    ∃ e : Fin k ≃ Fin (n₀ + n₁ + n₂), ∀ i, canonColor n₀ n₁ n₂ (e i) = c i := by
  classical
  let S (r : Fin 3) := Finset.univ.filter fun i : Fin k ↦ c i = r
  have h2 : (S 2).card = n₂ := by
    have hp := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three] at hp
    change k = (S 0).card + (S 1).card + (S 2).card at hp
    have : (S 0).card = n₀ := h0; have : (S 1).card = n₁ := h1; omega
  have hc2 : ∀ i, c i ≠ 0 → c i ≠ 1 → c i = 2 := fun i h0' h1' ↦ by
    ext; have := (c i).isLt; have : (c i).val ≠ 0 := fun u ↦ h0' (Fin.ext u)
    have : (c i).val ≠ 1 := fun u ↦ h1' (Fin.ext u); change (c i).val = 2; omega
  let e₀ : S 0 ≃ Fin n₀ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, h0, Fintype.card_fin])
  let e₁ : S 1 ≃ Fin n₁ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, h1, Fintype.card_fin])
  let e₂ : S 2 ≃ Fin n₂ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, h2, Fintype.card_fin])
  let esum : (S 0 ⊕ S 1) ⊕ S 2 ≃ Fin (n₀ + n₁ + n₂) :=
    (((e₀.sumCongr e₁).trans finSumFinEquiv).sumCongr e₂).trans finSumFinEquiv
  let epart : Fin k ≃ (S 0 ⊕ S 1) ⊕ S 2 :=
    { toFun := fun i ↦ if h : c i = 0 then .inl (.inl ⟨i, by simp [S, h]⟩)
        else if h' : c i = 1 then .inl (.inr ⟨i, by simp [S, h']⟩)
        else .inr ⟨i, by simp [S, hc2 i h h']⟩
      invFun := Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
      left_inv := fun i ↦ by dsimp only; split_ifs <;> rfl
      right_inv := by rintro ((⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, hi⟩) <;> (simp [S] at hi; simp [hi]) }
  refine ⟨epart.trans esum, fun i ↦ ?_⟩
  change canonColor n₀ n₁ n₂ (esum (epart i)) = c i
  by_cases h0' : c i = 0
  · simp [epart, esum, canonColor, h0', (e₀ _).isLt]
  · by_cases h1' : c i = 1
    · simp [epart, esum, canonColor, h1', show ¬ n₀ + (e₁ _).val < n₀ by omega,
        show n₀ + (e₁ _).val < n₀ + n₁ by omega]
    · simp [epart, esum, canonColor, h0', h1', (hc2 i h0' h1').symm,
        show ∀ x, ¬ n₀ + n₁ + x < n₀ by intro; omega,
        show ∀ x, ¬ n₀ + n₁ + x < n₀ + n₁ by intro; omega]

private lemma card_color_fiber (k n₀ n₁ : ℕ) :
    (Finset.univ.filter fun c : Fin k → Fin 3 ↦
      (Finset.univ.filter fun i ↦ c i = 0).card = n₀ ∧
        (Finset.univ.filter fun i ↦ c i = 1).card = n₁).card =
      k.choose n₀ * (k - n₀).choose n₁ := by
  classical
  let dom := Finset.sigma (Finset.univ.powersetCard n₀) fun S₀ : Finset (Fin k) ↦
    S₀ᶜ.powersetCard n₁
  rw [show k.choose n₀ * (k - n₀).choose n₁ = dom.card by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun S₀ hS₀ ↦ by
        rw [Finset.card_powersetCard, Finset.card_compl, (Finset.mem_powersetCard.mp hS₀).2,
          Fintype.card_fin],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]]
  refine Finset.card_bij
    (fun c _ ↦ ⟨Finset.univ.filter fun i ↦ c i = 0, Finset.univ.filter fun i ↦ c i = 1⟩)
    (fun c hc ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [dom, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and, hc,
        and_true]; intro i hi; simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi ⊢; rw [hi]; decide)
    (fun c₁ _ c₂ _ heq ↦ funext fun i ↦ by
      have h0 : c₁ i = 0 ↔ c₂ i = 0 := by simpa using Finset.ext_iff.mp (congrArg Sigma.fst heq) i
      have h1 : c₁ i = 1 ↔ c₂ i = 1 := by simpa using Finset.ext_iff.mp (congrArg Sigma.snd heq) i
      ext; have := (c₁ i).isLt; have := (c₂ i).isLt
      have : (c₁ i).val = 0 ↔ (c₂ i).val = 0 := ⟨fun h ↦ congrArg Fin.val (h0.mp (Fin.ext h)),
        fun h ↦ congrArg Fin.val (h0.mpr (Fin.ext h))⟩
      have : (c₁ i).val = 1 ↔ (c₂ i).val = 1 := ⟨fun h ↦ congrArg Fin.val (h1.mp (Fin.ext h)),
        fun h ↦ congrArg Fin.val (h1.mpr (Fin.ext h))⟩; omega)
    (fun ⟨S₀, S₁⟩ hS ↦ by
      simp only [dom, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      let c : Fin k → Fin 3 := fun i ↦ if i ∈ S₀ then 0 else if i ∈ S₁ then 1 else 2
      have hf0 : (Finset.univ.filter fun i ↦ c i = 0) = S₀ := by
        ext i; simp only [c, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp_all
      have hf1 : (Finset.univ.filter fun i ↦ c i = 1) = S₁ := by
        ext i; simp only [c, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs with h0 h1
        · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h0 (Finset.mem_compl.mp (hS.2.1 h))⟩
        · simp [h1]
        · simp [h1]
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hf0, hf1]; exact ⟨hS.1, hS.2.2⟩⟩,
        Sigma.ext hf0 (heq_of_eq hf1)⟩)

private def xRank {n : ℕ} (y : Fin n → ℝ × ℝ) (r : Fin n) : Fin n :=
  ⟨(Finset.univ.filter fun i : Fin n ↦ (y i).1 < (y r).1).card,
    lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun h ↦ by
        have hm : r ∈ Finset.univ.filter fun i : Fin n ↦ (y i).1 < (y r).1 := by
          rw [h]; exact Finset.mem_univ r
        exact lt_irrefl _ (Finset.mem_filter.mp hm).2⟩)) (by simp)⟩

private lemma xRank_eq_symm_of_strictMono {n : ℕ} {y : Fin n → ℝ × ℝ} {τ : Equiv.Perm (Fin n)}
    (hτ : StrictMono fun r ↦ (y (τ r)).1) (r : Fin n) : xRank y r = τ.symm r := by
  ext; dsimp only [xRank]; rw [← Fin.card_Iio (τ.symm r)]
  exact Finset.card_bij (fun i _ ↦ τ.symm i) (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hi ⊢
      rwa [← hτ.lt_iff_lt, τ.apply_symm_apply, τ.apply_symm_apply])
    (fun _ _ _ _ h ↦ τ.symm.injective h)
    (fun j hj ↦ ⟨τ j, by simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj ⊢; rw [← τ.apply_symm_apply r]; exact hτ hj, τ.symm_apply_apply j⟩)

private lemma xRank_comp_equiv {n : ℕ} {y : Fin n → ℝ × ℝ} (e : Equiv.Perm (Fin n)) (r : Fin n) :
    xRank (y ∘ e) r = xRank y (e r) := by
  ext; dsimp only [xRank]
  exact Finset.card_bij (fun i _ ↦ e i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.injective h) (fun j hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩)

private lemma measurable_xRank (n : ℕ) (r : Fin n) :
    Measurable (fun y : Fin n → ℝ × ℝ ↦ xRank y r) := fun s _ ↦ by
  rw [show (fun y : Fin n → ℝ × ℝ ↦ xRank y r) ⁻¹' s =
      ⋃ j ∈ s, (fun y : Fin n → ℝ × ℝ ↦ xRank y r) ⁻¹' {j} by ext y; simp]
  refine MeasurableSet.biUnion (Set.to_countable s) fun j _ ↦ ?_
  have hm : Measurable (fun y : Fin n → ℝ × ℝ ↦
      ∑ i : Fin n, Set.indicator {z : Fin n → ℝ × ℝ | (z i).1 < (z r).1} (fun _ ↦ (1 : ℕ)) y) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (measurableSet_lt
      (measurable_fst.comp (measurable_pi_apply i)) (measurable_fst.comp (measurable_pi_apply r)))
  convert hm (measurableSet_singleton j.val) using 1
  ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, xRank,
    Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_boole, Nat.cast_id]

private lemma lintegral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ x, f x ∂(ν i) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

private lemma measurable_prod_discrete {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] [Countable β] [MeasurableSpace γ]
    {f : α × β → γ} (hf : ∀ b, Measurable fun a ↦ f (a, b)) : Measurable f := fun s hs ↦ by
  rw [show f ⁻¹' s = ⋃ b : β, ((fun a ↦ f (a, b)) ⁻¹' s) ×ˢ {b} by ext ⟨a, b⟩; simp]
  exact MeasurableSet.iUnion fun b ↦ (hf b hs).prod .of_discrete

private lemma lintegral_pi_succ (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (n : ℕ)
    {f : (Fin (n + 1) → ℝ × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
      ∫⁻ z, (∫⁻ x', f (Fin.cons z x') ∂(Measure.pi fun _ : Fin n ↦ μ)) ∂μ := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (0 : Fin (n + 1))).symm
  rw [← hmp.lintegral_comp hf, lintegral_prod (f := fun a : (ℝ × ℝ) × (Fin n → ℝ × ℝ) ↦
    f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ × ℝ) 0).symm a))
    (hf.comp hmp.measurable).aemeasurable]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
    Fin.insertNth_zero, cast_eq]

private lemma measurable_fin_cons {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) {fz : Ω → ℝ × ℝ}
    {fx : Ω → Fin n → ℝ × ℝ} (hfz : Measurable fz) (hfx : Measurable fx) :
    Measurable (fun ω ↦ (Fin.cons (fz ω) (fx ω) : Fin (n + 1) → ℝ × ℝ)) := by
  have heq : (fun ω ↦ (Fin.cons (fz ω) (fx ω) : Fin (n + 1) → ℝ × ℝ)) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ × ℝ) 0).symm ∘
        fun ω ↦ (fz ω, fx ω) :=
    funext fun ω ↦ (Fin.insertNth_zero (α := fun _ : Fin (n + 1) ↦ ℝ × ℝ) (fz ω) (fx ω)).symm
  exact heq ▸ (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable.comp (hfz.prodMk hfx)

private lemma measurable_lintegral_pi_permuton {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) {f : Ω → Permuton} (hf : Measurable f)
    {h : Ω × (Fin n → ℝ × ℝ) → ℝ≥0∞} (hh : Measurable h) :
    Measurable (fun ω ↦ ∫⁻ x, h (ω, x) ∂(Measure.pi fun _ : Fin n ↦ (f ω).toMeasure)) := by
  induction n generalizing Ω with
  | zero =>
    rw [show (fun ω ↦ ∫⁻ x, h (ω, x) ∂(Measure.pi fun _ : Fin 0 ↦ (f ω).toMeasure)) =
        fun ω ↦ h (ω, Fin.elim0) from funext fun ω ↦ by rw [pi_fin0_dirac, lintegral_dirac]]
    exact hh.comp (measurable_id.prodMk measurable_const)
  | succ n ih =>
    have hcons : Measurable (fun u : (Ω × (ℝ × ℝ)) × (Fin n → ℝ × ℝ) ↦
        h (u.1.1, Fin.cons u.1.2 u.2)) :=
      hh.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fin_cons n (measurable_snd.comp measurable_fst) measurable_snd))
    rw [show (fun ω ↦ ∫⁻ x, h (ω, x) ∂(Measure.pi fun _ : Fin (n + 1) ↦ (f ω).toMeasure)) =
        fun ω ↦ ∫⁻ z, (∫⁻ x', h (ω, Fin.cons z x') ∂(Measure.pi fun _ : Fin n ↦ (f ω).toMeasure))
          ∂(Permuton.sampleKernel.comap f hf ω) from funext fun ω ↦ by
      rw [Kernel.comap_apply, Permuton.sampleKernel_apply]
      exact lintegral_pi_succ (f ω).toMeasure n (hh.comp (measurable_const.prodMk measurable_id))]
    exact (ih (hf.comp measurable_fst) hcons).lintegral_kernel_prod_right

private lemma lintegral_inducedPatternPerm_xRank0 (μ₀ : Permuton) (n₀ : ℕ)
    (F : PatternPerm → Fin (n₀ + 1) → ℝ≥0∞) :
    ∫⁻ z₀, (∫⁻ x₀, F (inducedPatternPerm (Nat.succ_pos n₀) (Fin.cons z₀ x₀))
        (xRank (Fin.cons z₀ x₀) 0) ∂(Measure.pi fun _ : Fin n₀ ↦ μ₀.toMeasure)) ∂μ₀.toMeasure =
      ((n₀ + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        ∫⁻ σ, (∑ j : Fin (n₀ + 1), F σ j) ∂(μ₀.sampledPermLaw (n₀ + 1) (Nat.succ_pos n₀)) := by
  let μn := Measure.pi (fun _ : Fin (n₀ + 1) ↦ μ₀.toMeasure)
  let G (y : Fin (n₀ + 1) → ℝ × ℝ) (r : Fin (n₀ + 1)) :=
    F (inducedPatternPerm (Nat.succ_pos n₀) y) (xRank y r)
  have hG_meas : ∀ r, Measurable (fun y ↦ G y r) := fun r ↦
    (Measurable.of_discrete (f := fun p : PatternPerm × Fin (n₀ + 1) ↦ F p.1 p.2)).comp
      ((measurable_inducedPatternPerm (Nat.succ_pos n₀)).prodMk (measurable_xRank (n₀ + 1) r))
  rw [← lintegral_pi_succ μ₀.toMeasure n₀ (hG_meas 0)]
  have hswap : ∀ r : Fin (n₀ + 1), ∫⁻ y, G y 0 ∂μn = ∫⁻ y, G y r ∂μn := fun r ↦ by
    rw [← ((measurePreserving_piCongrLeft (fun _ : Fin (n₀ + 1) ↦ μ₀.toMeasure)
      (Equiv.swap (0 : Fin (n₀ + 1)) r)).symm).lintegral_comp (hG_meas 0)]
    refine lintegral_congr_ae ((ae_isDistinctCoords μ₀ (n₀ + 1)).mono fun y hy ↦ ?_)
    change F (inducedPatternPerm (Nat.succ_pos n₀) (y ∘ Equiv.swap 0 r))
        (xRank (y ∘ Equiv.swap 0 r) 0) = G y r
    rw [inducedPatternPerm_comp_equiv (Nat.succ_pos n₀) (Nat.succ_pos n₀) (Equiv.swap 0 r) hy,
      xRank_comp_equiv, Equiv.swap_apply_left]
  have hsum : ((n₀ + 1 : ℕ) : ℝ≥0∞) * ∫⁻ y, G y 0 ∂μn =
      ∫⁻ σ, (∑ j : Fin (n₀ + 1), F σ j) ∂(μ₀.sampledPermLaw (n₀ + 1) (Nat.succ_pos n₀)) := by
    calc ((n₀ + 1 : ℕ) : ℝ≥0∞) * ∫⁻ y, G y 0 ∂μn
        = ∑ r : Fin (n₀ + 1), ∫⁻ y, G y r ∂μn := by
          simp_rw [← hswap]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∫⁻ y, (∑ r : Fin (n₀ + 1), G y r) ∂μn :=
        (lintegral_finset_sum' _ fun _ _ ↦ hG_meas _).symm
      _ = ∫⁻ y, (∑ j : Fin (n₀ + 1), F (inducedPatternPerm (Nat.succ_pos n₀) y) j) ∂μn :=
          lintegral_congr_ae ((ae_isDistinctCoords μ₀ (n₀ + 1)).mono fun y hy ↦ by
            obtain ⟨τ, hτ, _⟩ := (inducedPatternPerm_eq_iff_of_isDistinctCoords (Nat.succ_pos n₀) hy
              (size_inducedPatternPerm _ y)).mp rfl
            simp_rw [G, xRank_eq_symm_of_strictMono hτ]
            exact Equiv.sum_comp τ.symm (fun j ↦ F (inducedPatternPerm (Nat.succ_pos n₀) y) j))
      _ = _ := by rw [Permuton.sampledPermLaw_def,
            lintegral_map Measurable.of_discrete (measurable_inducedPatternPerm (Nat.succ_pos n₀))]
  rw [← hsum, ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n₀))
    (ENNReal.natCast_ne_top _), one_mul]

/-! ### 2. Deterministic Maazoun Geometry -/

private lemma maazounTheta0_strictMono_coord {d₀ u : ℝ} (hd₀ : 0 < d₀) (hd₀1 : d₀ < 1) :
    StrictMono (fun a : ℝ ↦ d₀ * a + (1 - d₀) * (if u < a then 1 else 0)) :=
  fun _ _ hab ↦ by dsimp only; split_ifs <;> nlinarith

private lemma maazounTheta0_mem_outside {d₀ u a : ℝ} (hd₀ : 0 < d₀) :
    (a < u → d₀ * a + (1 - d₀) * (if u < a then 1 else 0) < d₀ * u) ∧
      (u < a → d₀ * u + (1 - d₀) < d₀ * a + (1 - d₀) * (if u < a then 1 else 0)) :=
  ⟨fun h ↦ by rw [ite_eq_right_iff.mpr fun h' ↦ absurd h (not_lt.mpr h'.le)]; nlinarith,
   fun h ↦ by rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']; nlinarith⟩

private lemma maazounTheta0_lt_box_iff {d₀ u a v : ℝ} (hd₀ : 0 < d₀) (hne : a ≠ u)
    (hv : v ∈ Set.Ioo (d₀ * u) (d₀ * u + (1 - d₀))) :
    (u < a ↔ v < d₀ * a + (1 - d₀) * (if u < a then 1 else 0)) ∧
      (a < u ↔ d₀ * a + (1 - d₀) * (if u < a then 1 else 0) < v) := by
  have hout := maazounTheta0_mem_outside (u := u) (a := a) hd₀
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨⟨fun h' ↦ absurd h' (not_lt.mpr h.le), fun _ ↦ by linarith [hout.1 h, hv.1]⟩,
      ⟨fun _ ↦ by linarith [hout.1 h, hv.1], fun _ ↦ h⟩⟩
  · exact ⟨⟨fun _ ↦ by linarith [hout.2 h, hv.2], fun _ ↦ h⟩,
      ⟨fun h' ↦ absurd h' (not_lt.mpr h.le), fun _ ↦ by linarith [hout.2 h, hv.2]⟩⟩

private lemma maazounTheta1_mem_box {Δ : Fin 3 → ℝ} {z₀ p : ℝ × ℝ} {β : Bool}
    (hΔ : ∀ r, 0 < Δ r) (hsum : ∑ r, Δ r = 1) (hp : p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo 0 1) :
    (maazounTheta1 Δ z₀ β p).1 ∈ Set.Ioo (Δ 0 * z₀.1) (Δ 0 * z₀.1 + Δ 1) ∧
    (maazounTheta1 Δ z₀ β p).2 ∈ Set.Ioo (Δ 0 * z₀.2 + Δ 2 * (if β then 1 else 0))
      (Δ 0 * z₀.2 + Δ 2 * (if β then 1 else 0) + Δ 1) ∧
    (maazounTheta1 Δ z₀ β p).1 ∈ Set.Ioo (Δ 0 * z₀.1) (Δ 0 * z₀.1 + (1 - Δ 0)) ∧
    (maazounTheta1 Δ z₀ β p).2 ∈ Set.Ioo (Δ 0 * z₀.2) (Δ 0 * z₀.2 + (1 - Δ 0)) := by
  rw [Fin.sum_univ_three] at hsum; have := hΔ 0; have := hΔ 1; have := hΔ 2
  rw [maazounTheta1_apply]; cases β <;> simp only [Set.mem_Ioo, Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]

private lemma maazounTheta2_mem_box {Δ : Fin 3 → ℝ} {z₀ p : ℝ × ℝ} {β : Bool}
    (hΔ : ∀ r, 0 < Δ r) (hsum : ∑ r, Δ r = 1) (hp : p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo 0 1) :
    (maazounTheta2 Δ z₀ β p).1 ∈ Set.Ioo (Δ 0 * z₀.1 + Δ 1) (Δ 0 * z₀.1 + (1 - Δ 0)) ∧
    (maazounTheta2 Δ z₀ β p).2 ∈ Set.Ioo (Δ 0 * z₀.2 + Δ 1 * (if β then 0 else 1))
      (Δ 0 * z₀.2 + Δ 1 * (if β then 0 else 1) + Δ 2) ∧
    (maazounTheta2 Δ z₀ β p).1 ∈ Set.Ioo (Δ 0 * z₀.1) (Δ 0 * z₀.1 + (1 - Δ 0)) ∧
    (maazounTheta2 Δ z₀ β p).2 ∈ Set.Ioo (Δ 0 * z₀.2) (Δ 0 * z₀.2 + (1 - Δ 0)) := by
  rw [Fin.sum_univ_three] at hsum; have := hΔ 0; have := hΔ 1; have := hΔ 2
  rw [maazounTheta2_apply]; cases β <;> simp only [Set.mem_Ioo, Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]

private lemma inducedPatternPerm_of_strictMono_coords {k : ℕ} (hk : 0 < k) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂) {x : Fin k → ℝ × ℝ} (hx : IsDistinctCoords x) :
    IsDistinctCoords (fun i ↦ (f₁ (x i).1, f₂ (x i).2)) ∧
      inducedPatternPerm hk (fun i ↦ (f₁ (x i).1, f₂ (x i).2)) = inducedPatternPerm hk x := by
  have hdist : IsDistinctCoords (fun i ↦ (f₁ (x i).1, f₂ (x i).2)) := (isDistinctCoords_def _).mpr
    ⟨fun _ _ h ↦ hx.fst (hf₁.injective h), fun _ _ h ↦ hx.snd (hf₂.injective h)⟩
  obtain ⟨τ, hτ_mono, hτ_iso⟩ := (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hx
    (size_inducedPatternPerm hk x)).mp rfl
  refine ⟨hdist, (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hdist
    (size_inducedPatternPerm hk x)).mpr ⟨τ, fun _ _ h ↦ hf₁ (hτ_mono h), fun a b ↦ ?_⟩⟩
  change (inducedPatternPerm hk x).perm _ < _ ↔ f₂ (x (τ a)).2 < f₂ (x (τ b)).2
  rw [hf₂.lt_iff_lt]; exact hτ_iso a b

private lemma inducedPatternPerm_theta0_only {k : ℕ} (hk : 0 < k) {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ : ∀ r, 0 < Δ r) (hsum : ∑ r, Δ r = 1) {x₀ : Fin k → ℝ × ℝ} (hx₀ : IsDistinctCoords x₀) :
    IsDistinctCoords (maazounTheta0 Δ z₀ ∘ x₀) ∧
      inducedPatternPerm hk (maazounTheta0 Δ z₀ ∘ x₀) = inducedPatternPerm hk x₀ := by
  rw [Fin.sum_univ_three] at hsum; have hd₀1 : Δ 0 < 1 := by linarith [hΔ 1, hΔ 2]
  simpa only [Function.comp_def, maazounTheta0_apply] using inducedPatternPerm_of_strictMono_coords
    hk (maazounTheta0_strictMono_coord (hΔ 0) hd₀1) (maazounTheta0_strictMono_coord (hΔ 0) hd₀1) hx₀

private lemma inducedPatternPerm_theta1_only {k : ℕ} (hk : 0 < k) {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    {β : Bool} (hΔ : ∀ r, 0 < Δ r) {x₁ : Fin k → ℝ × ℝ} (hx₁ : IsDistinctCoords x₁) :
    IsDistinctCoords (maazounTheta1 Δ z₀ β ∘ x₁) ∧
      inducedPatternPerm hk (maazounTheta1 Δ z₀ β ∘ x₁) = inducedPatternPerm hk x₁ := by
  simpa only [Function.comp_def, maazounTheta1_apply] using inducedPatternPerm_of_strictMono_coords
    hk (f₁ := fun a ↦ Δ 1 * a + Δ 0 * z₀.1)
    (f₂ := fun b ↦ Δ 1 * b + Δ 0 * z₀.2 + Δ 2 * (if β then 1 else 0))
    (fun _ _ _ ↦ by nlinarith [hΔ 1]) (fun _ _ _ ↦ by nlinarith [hΔ 1]) hx₁

private lemma inducedPatternPerm_theta2_only {k : ℕ} (hk : 0 < k) {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    {β : Bool} (hΔ : ∀ r, 0 < Δ r) {x₂ : Fin k → ℝ × ℝ} (hx₂ : IsDistinctCoords x₂) :
    IsDistinctCoords (maazounTheta2 Δ z₀ β ∘ x₂) ∧
      inducedPatternPerm hk (maazounTheta2 Δ z₀ β ∘ x₂) = inducedPatternPerm hk x₂ := by
  simpa only [Function.comp_def, maazounTheta2_apply] using inducedPatternPerm_of_strictMono_coords
    hk (f₁ := fun a ↦ Δ 2 * a + Δ 0 * z₀.1 + Δ 1)
    (f₂ := fun b ↦ Δ 2 * b + Δ 0 * z₀.2 + Δ 1 * (if β then 0 else 1))
    (fun _ _ _ ↦ by nlinarith [hΔ 2]) (fun _ _ _ ↦ by nlinarith [hΔ 2]) hx₂

private lemma inducedPatternPerm_signedSum_of_theta12 {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ} {β : Bool} (hΔ : ∀ r, 0 < Δ r) (hsum : ∑ r, Δ r = 1)
    {x₁ : Fin n₁ → ℝ × ℝ} {x₂ : Fin n₂ → ℝ × ℝ} (hx₁ : IsDistinctCoords x₁)
    (hx₂ : IsDistinctCoords x₂)
    (hI₁ : ∀ i, (x₁ i).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (x₁ i).2 ∈ Set.Ioo 0 1)
    (hI₂ : ∀ j, (x₂ j).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (x₂ j).2 ∈ Set.Ioo 0 1) :
    let u := split2 (maazounTheta1 Δ z₀ β ∘ x₁) (maazounTheta2 Δ z₀ β ∘ x₂)
    IsDistinctCoords u ∧ inducedPatternPerm (by omega : 0 < n₁ + n₂) u =
      PatternPerm.signedSum β (inducedPatternPerm hn₁ x₁) (inducedPatternPerm hn₂ x₂) := by
  intro u; have h1 := hΔ 1; have h2 := hΔ 2
  have hb1 := fun i ↦ maazounTheta1_mem_box (z₀ := z₀) (β := β) hΔ hsum (hI₁ i)
  have hb2 := fun j ↦ maazounTheta2_mem_box (z₀ := z₀) (β := β) hΔ hsum (hI₂ j)
  have hy_sep : ∀ i j, (maazounTheta1 Δ z₀ β (x₁ i)).2 ≠ (maazounTheta2 Δ z₀ β (x₂ j)).2 := by
    intro i j h; have h1' := (hb1 i).2.1; have h2' := (hb2 j).2.1
    cases β <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1' h2' <;>
      linarith [h, h1'.1, h1'.2, h2'.1, h2'.2]
  have hdist : IsDistinctCoords u := (isDistinctCoords_def u).mpr ⟨fun a b h ↦ by
    dsimp only [u, split2, Function.comp_apply] at h; split_ifs at h with ha hb hb
    · exact Fin.ext (congrArg (Fin.val : Fin n₁ → ℕ)
        ((inducedPatternPerm_theta1_only hn₁ hΔ hx₁).1.fst h))
    · linarith [h, (hb1 ⟨a.val, ha⟩).1.2, (hb2 ⟨b.val - n₁, by omega⟩).1.1]
    · linarith [h, (hb1 ⟨b.val, hb⟩).1.2, (hb2 ⟨a.val - n₁, by omega⟩).1.1]
    · have := congrArg Fin.val ((inducedPatternPerm_theta2_only hn₂ hΔ hx₂).1.fst h)
      ext; dsimp at this; omega, fun a b h ↦ by
    dsimp only [u, split2, Function.comp_apply] at h; split_ifs at h with ha hb hb
    · exact Fin.ext (congrArg (Fin.val : Fin n₁ → ℕ)
        ((inducedPatternPerm_theta1_only hn₁ hΔ hx₁).1.snd h))
    · exact absurd h (hy_sep _ _)
    · exact absurd h.symm (hy_sep _ _)
    · have := congrArg Fin.val ((inducedPatternPerm_theta2_only hn₂ hΔ hx₂).1.snd h)
      ext; dsimp at this; omega⟩
  refine ⟨hdist, ?_⟩
  let σ₁ := inducedPatternPerm hn₁ x₁; let σ₂ := inducedPatternPerm hn₂ x₂
  have hσ₁ : σ₁.size = n₁ := size_inducedPatternPerm hn₁ x₁
  have hσ₂ : σ₂.size = n₂ := size_inducedPatternPerm hn₂ x₂
  obtain ⟨τ₁, hτ₁_mono, hτ₁_iso⟩ :=
    (inducedPatternPerm_eq_iff_of_isDistinctCoords hn₁ hx₁ hσ₁).mp rfl
  obtain ⟨τ₂, hτ₂_mono, hτ₂_iso⟩ :=
    (inducedPatternPerm_eq_iff_of_isDistinctCoords hn₂ hx₂ hσ₂).mp rfl
  let τ : Equiv.Perm (Fin (n₁ + n₂)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr τ₁ τ₂).trans finSumFinEquiv)
  have hτ_lt : ∀ r : Fin (n₁ + n₂), ∀ hr : r.val < n₁,
      u (τ r) = maazounTheta1 Δ z₀ β (x₁ (τ₁ ⟨r.val, hr⟩)) := fun r hr ↦ by
    have hv : (τ r).val = (τ₁ ⟨r.val, hr⟩).val := by
      have hs : finSumFinEquiv.symm r = Sum.inl ⟨r.val, hr⟩ := by
        simpa [show Fin.castAdd n₂ ⟨r.val, hr⟩ = r from Fin.ext rfl] using
          finSumFinEquiv_symm_apply_castAdd (m := n₁) (n := n₂) ⟨r.val, hr⟩
      change (finSumFinEquiv (Equiv.sumCongr τ₁ τ₂ (finSumFinEquiv.symm r))).val = _; rw [hs]; rfl
    dsimp only [u, split2]; rw [dite_eq_left (by rw [hv]; exact (τ₁ _).isLt)]
    exact congrArg (maazounTheta1 Δ z₀ β ∘ x₁) (Fin.ext hv)
  have hτ_ge : ∀ r : Fin (n₁ + n₂), ∀ hr : ¬ r.val < n₁,
      u (τ r) = maazounTheta2 Δ z₀ β (x₂ (τ₂ ⟨r.val - n₁, by omega⟩)) := fun r hr ↦ by
    have hv : (τ r).val = n₁ + (τ₂ ⟨r.val - n₁, by omega⟩).val := by
      have hs : finSumFinEquiv.symm r = Sum.inr ⟨r.val - n₁, by omega⟩ := by
        simpa [show Fin.natAdd n₁ ⟨r.val - n₁, by omega⟩ = r from Fin.ext (by dsimp; omega)] using
          finSumFinEquiv_symm_apply_natAdd (m := n₁) (n := n₂) ⟨r.val - n₁, by omega⟩
      change (finSumFinEquiv (Equiv.sumCongr τ₁ τ₂ (finSumFinEquiv.symm r))).val = _; rw [hs]; rfl
    dsimp only [u, split2]; rw [dite_eq_right (by rw [hv]; omega)]
    exact congrArg (maazounTheta2 Δ z₀ β ∘ x₂) (Fin.ext (by dsimp; omega))
  have hsz : (PatternPerm.signedSum β σ₁ σ₂).size = n₁ + n₂ := by
    rw [PatternPerm.size_signedSum, hσ₁, hσ₂]
  refine (inducedPatternPerm_eq_iff_of_isDistinctCoords (by omega) hdist hsz).mpr
    ⟨τ, fun a b hab ↦ ?_, fun a b ↦ ?_⟩
  · change (u (τ a)).1 < (u (τ b)).1; by_cases ha : a.val < n₁ <;> by_cases hb : b.val < n₁
    · rw [hτ_lt a ha, hτ_lt b hb, maazounTheta1_apply, maazounTheta1_apply]
      nlinarith [hτ₁_mono (show (⟨a.val, ha⟩ : Fin n₁) < ⟨b.val, hb⟩ from hab)]
    · rw [hτ_lt a ha, hτ_ge b hb]
      linarith [(hb1 (τ₁ ⟨a.val, ha⟩)).1.2, (hb2 (τ₂ ⟨b.val - n₁, by omega⟩)).1.1]
    · exact absurd (lt_trans (Fin.lt_def.mp hab) hb) ha
    · rw [hτ_ge a ha, hτ_ge b hb, maazounTheta2_apply, maazounTheta2_apply]
      nlinarith [hτ₂_mono (show (⟨a.val - n₁, by omega⟩ : Fin n₂) < ⟨b.val - n₁, by omega⟩ by
        rw [Fin.lt_def]; dsimp; have := Fin.lt_def.mp hab; omega)]
  · change (PatternPerm.signedSum β σ₁ σ₂).perm (a.cast hsz.symm) <
        (PatternPerm.signedSum β σ₁ σ₂).perm (b.cast hsz.symm) ↔ (u (τ a)).2 < (u (τ b)).2
    rw [PatternPerm.signedSum_perm_lt_iff]; by_cases ha : a.val < n₁ <;> by_cases hb : b.val < n₁
    · rw [dite_eq_left (by simp [hσ₁, ha]), dite_eq_left (by simp [hσ₁, hb]), hτ_lt a ha,
        hτ_lt b hb, maazounTheta1_apply, maazounTheta1_apply]
      simpa [Fin.cast] using (hτ₁_iso ⟨a.val, ha⟩ ⟨b.val, hb⟩).trans
        ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
    · rw [dite_eq_left (by simp [hσ₁, ha]), dite_eq_right (by simp [hσ₁, hb]), hτ_lt a ha,
        hτ_ge b hb]
      have h1' := (hb1 (τ₁ ⟨a.val, ha⟩)).2.1; have h2' := (hb2 (τ₂ ⟨b.val - n₁, by omega⟩)).2.1
      cases β <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
      · exact ⟨fun _ ↦ by linarith [h1'.2, h2'.1], fun _ ↦ by decide⟩
      · exact ⟨fun h ↦ (by cases h), fun _ ↦ by linarith [h1'.1, h2'.2]⟩
    · rw [dite_eq_right (by simp [hσ₁, ha]), dite_eq_left (by simp [hσ₁, hb]), hτ_ge a ha,
        hτ_lt b hb]
      have h1' := (hb1 (τ₁ ⟨b.val, hb⟩)).2.1; have h2' := (hb2 (τ₂ ⟨a.val - n₁, by omega⟩)).2.1
      cases β <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1' h2' ⊢
      · exact ⟨fun h ↦ (by cases h), fun _ ↦ by linarith [h1'.2, h2'.1]⟩
      · exact ⟨fun _ ↦ by linarith [h1'.1, h2'.2], fun _ ↦ by decide⟩
    · rw [dite_eq_right (by simp [hσ₁, ha]), dite_eq_right (by simp [hσ₁, hb]), hτ_ge a ha,
        hτ_ge b hb, maazounTheta2_apply, maazounTheta2_apply,
        show (⟨(a.cast hsz.symm).val - σ₁.size, by have := a.isLt; simp; omega⟩ : Fin σ₂.size) =
          (⟨a.val - n₁, by omega⟩ : Fin n₂).cast hσ₂.symm by ext; simp [hσ₁],
        show (⟨(b.cast hsz.symm).val - σ₁.size, by have := b.isLt; simp; omega⟩ : Fin σ₂.size) =
          (⟨b.val - n₁, by omega⟩ : Fin n₂).cast hσ₂.symm by ext; simp [hσ₁]]
      exact (hτ₂_iso ⟨a.val - n₁, by omega⟩ ⟨b.val - n₁, by omega⟩).trans
        ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩

private lemma split2_theta0_coord_inj {n₀ m : ℕ} {d₀ z : ℝ} (hd₀ : 0 < d₀) (hd₀1 : d₀ < 1)
    {x : Fin n₀ → ℝ} {v : Fin m → ℝ}
    (hx : Function.Injective (Fin.cons z x)) (hv : Function.Injective v)
    (hv_box : ∀ j, v j ∈ Set.Ioo (d₀ * z) (d₀ * z + (1 - d₀))) :
    Function.Injective (fun i : Fin (n₀ + m) ↦
      if h : i.val < n₀ then d₀ * x ⟨i.val, h⟩ + (1 - d₀) * (if z < x ⟨i.val, h⟩ then 1 else 0)
      else v ⟨i.val - n₀, by omega⟩) := fun a b hab ↦ by
  have hne : ∀ i : Fin n₀, x i ≠ z := fun i he ↦ Fin.succ_ne_zero i (hx (by simpa using he))
  have hsep : ∀ (i : Fin n₀) (j : Fin m),
      d₀ * x i + (1 - d₀) * (if z < x i then 1 else 0) ≠ v j := fun i j ↦ by
    have hlt := maazounTheta0_lt_box_iff hd₀ (hne i) (hv_box j)
    rcases lt_or_gt_of_ne (hne i) with h | h
    · exact ne_of_lt (hlt.2.mp h)
    · exact ne_of_gt (hlt.1.mp h)
  dsimp only at hab; by_cases ha : a.val < n₀ <;> by_cases hb : b.val < n₀ <;>
    simp only [ha, hb, ↓reduceDIte] at hab
  · have hsucc : Fin.succ (⟨a.val, ha⟩ : Fin n₀) = Fin.succ ⟨b.val, hb⟩ := hx (by
      rw [Fin.cons_succ, Fin.cons_succ]
      exact (maazounTheta0_strictMono_coord hd₀ hd₀1).injective hab)
    exact Fin.ext (congrArg (Fin.val : Fin n₀ → ℕ) (Fin.succ_injective _ hsucc))
  · exact absurd hab (hsep _ _)
  · exact absurd hab.symm (hsep _ _)
  · have := congrArg (Fin.val : Fin m → ℕ) (hv hab); ext; dsimp at this; omega

private lemma inducedPatternPerm_substAt_of_theta0 {n₀ m : ℕ} (hm : 0 < m)
    {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ} (hΔ : ∀ r, 0 < Δ r) (hsum : ∑ r, Δ r = 1)
    {x₀ : Fin n₀ → ℝ × ℝ} {u : Fin m → ℝ × ℝ}
    (hx₀ : IsDistinctCoords (Fin.cons z₀ x₀)) (hu : IsDistinctCoords u)
    (hu_box : ∀ j, (u j).1 ∈ Set.Ioo (Δ 0 * z₀.1) (Δ 0 * z₀.1 + (1 - Δ 0)) ∧
      (u j).2 ∈ Set.Ioo (Δ 0 * z₀.2) (Δ 0 * z₀.2 + (1 - Δ 0))) :
    let w := split2 (maazounTheta0 Δ z₀ ∘ x₀) u
    IsDistinctCoords w ∧ inducedPatternPerm (by omega : 0 < n₀ + m) w =
      substAtD (inducedPatternPerm (Nat.succ_pos n₀) (Fin.cons z₀ x₀))
        (xRank (Fin.cons z₀ x₀) 0) (inducedPatternPerm hm u) := by
  intro w; let y₀ : Fin (n₀ + 1) → ℝ × ℝ := Fin.cons z₀ x₀
  rw [Fin.sum_univ_three] at hsum; have hd₀ := hΔ 0; have hd₀1 : Δ 0 < 1 := by linarith [hΔ 1, hΔ 2]
  have hc1 p : Fin.cons (α := fun _ ↦ ℝ) z₀.1 (fun i ↦ (x₀ i).1) p = (y₀ p).1 := by
    cases p using Fin.cases <;> rfl
  have hc2 p : Fin.cons (α := fun _ ↦ ℝ) z₀.2 (fun i ↦ (x₀ i).2) p = (y₀ p).2 := by
    cases p using Fin.cases <;> rfl
  have hw1 : ∀ i, (w i).1 = if h : i.val < n₀ then Δ 0 * (x₀ ⟨i.val, h⟩).1 + (1 - Δ 0) *
      (if z₀.1 < (x₀ ⟨i.val, h⟩).1 then 1 else 0) else (u ⟨i.val - n₀, by omega⟩).1 := fun i ↦ by
    dsimp only [w, split2]; by_cases hi : i.val < n₀ <;> simp [hi, maazounTheta0_apply]
  have hw2 : ∀ i, (w i).2 = if h : i.val < n₀ then Δ 0 * (x₀ ⟨i.val, h⟩).2 + (1 - Δ 0) *
      (if z₀.2 < (x₀ ⟨i.val, h⟩).2 then 1 else 0) else (u ⟨i.val - n₀, by omega⟩).2 := fun i ↦ by
    dsimp only [w, split2]; by_cases hi : i.val < n₀ <;> simp [hi, maazounTheta0_apply]
  have hdist : IsDistinctCoords w := (isDistinctCoords_def w).mpr
    ⟨fun a b hab ↦ split2_theta0_coord_inj hd₀ hd₀1 (x := fun i ↦ (x₀ i).1) (v := fun j ↦ (u j).1)
        (z := z₀.1) (fun p q h ↦ hx₀.fst (by dsimp only; rwa [← hc1 p, ← hc1 q])) hu.fst
        (fun j ↦ (hu_box j).1) (by dsimp only at hab ⊢; rwa [← hw1 a, ← hw1 b]),
     fun a b hab ↦ split2_theta0_coord_inj hd₀ hd₀1 (x := fun i ↦ (x₀ i).2) (v := fun j ↦ (u j).2)
        (z := z₀.2) (fun p q h ↦ hx₀.snd (by dsimp only; rwa [← hc2 p, ← hc2 q])) hu.snd
        (fun j ↦ (hu_box j).2) (by dsimp only at hab ⊢; rwa [← hw2 a, ← hw2 b])⟩
  refine ⟨hdist, ?_⟩
  let σ₀ := inducedPatternPerm (Nat.succ_pos n₀) y₀; let σᵤ := inducedPatternPerm hm u
  have hσ₀ : σ₀.size = n₀ + 1 := size_inducedPatternPerm (Nat.succ_pos n₀) y₀
  have hσᵤ : σᵤ.size = m := size_inducedPatternPerm hm u
  let j₀ : Fin (n₀ + 1) := xRank y₀ 0; let j₀' : Fin σ₀.size := j₀.cast hσ₀.symm
  rw [substAtD, dite_eq_left hσ₀]
  obtain ⟨τ₀, hτ₀_mono, hτ₀_iso⟩ :=
    (inducedPatternPerm_eq_iff_of_isDistinctCoords (Nat.succ_pos n₀) hx₀ hσ₀).mp rfl
  obtain ⟨τᵤ, hτᵤ_mono, hτᵤ_iso⟩ := (inducedPatternPerm_eq_iff_of_isDistinctCoords hm hu hσᵤ).mp rfl
  have hτ₀_j₀ : τ₀ j₀ = 0 := by
    dsimp only [j₀, y₀]; rw [xRank_eq_symm_of_strictMono hτ₀_mono 0, τ₀.apply_symm_apply]
  let idx0 : Fin (n₀ + m) → Fin (n₀ + 1) := fun r ↦
    if hr1 : r.val < j₀.val then ⟨r.val, by have := j₀.isLt; omega⟩
    else if hr2 : r.val < j₀.val + m then j₀ else ⟨r.val + 1 - m, by omega⟩
  have hidx_j₀ : ∀ r, j₀.val ≤ r.val ∧ r.val < j₀.val + m → idx0 r = j₀ := fun r hr ↦ by
    dsimp only [idx0]; rw [dite_eq_right (by omega), dite_eq_left hr.2]
  have hidx0_ne : ∀ r, ¬ (j₀.val ≤ r.val ∧ r.val < j₀.val + m) → τ₀ (idx0 r) ≠ 0 := fun r hr h0 ↦ by
    have hv := congrArg Fin.val (τ₀.injective (h0.trans hτ₀_j₀.symm))
    dsimp only [idx0] at hv; split_ifs at hv <;> ((try dsimp only at hv); omega)
  let f : Fin (n₀ + m) → Fin (n₀ + m) := fun r ↦
    if hr : j₀.val ≤ r.val ∧ r.val < j₀.val + m then
      ⟨n₀ + (τᵤ ⟨r.val - j₀.val, by omega⟩).val, by
        have := (τᵤ ⟨r.val - j₀.val, by omega⟩).isLt; omega⟩
    else ⟨((τ₀ (idx0 r)).pred (hidx0_ne r hr)).val, by
      have := ((τ₀ (idx0 r)).pred (hidx0_ne r hr)).isLt; omega⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hv := congrArg Fin.val hab; dsimp only [f] at hv
    split_ifs at hv with ha hb hb <;> dsimp only at hv
    · have := congrArg Fin.val (τᵤ.injective (Fin.ext (by omega :
        (τᵤ ⟨a.val - j₀.val, by omega⟩).val = (τᵤ ⟨b.val - j₀.val, by omega⟩).val)))
      ext; dsimp only at this; omega
    · have := ((τ₀ (idx0 b)).pred (hidx0_ne b hb)).isLt; omega
    · have := ((τ₀ (idx0 a)).pred (hidx0_ne a ha)).isLt; omega
    · have hv' := congrArg Fin.val (τ₀.injective ((Fin.pred_inj).mp (Fin.ext hv)))
      dsimp only [idx0] at hv'; ext; split_ifs at hv' <;> ((try dsimp only at hv'); omega)
  obtain ⟨τ, hτ_eq⟩ : ∃ τ : Equiv.Perm (Fin (n₀ + m)), ∀ r, τ r = f r :=
    ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩),
      fun _ ↦ rfl⟩
  have hw_in : ∀ r, ∀ hr : j₀.val ≤ r.val ∧ r.val < j₀.val + m,
      w (τ r) = u (τᵤ ⟨r.val - j₀.val, by omega⟩) := fun r hr ↦ by
    rw [hτ_eq]; dsimp only [w, f]; rw [dite_eq_left hr, split2,
      dite_eq_right (by dsimp only; omega)]
    exact congrArg u (Fin.ext (by dsimp only; omega))
  have hw_out : ∀ r, ∀ hr : ¬ (j₀.val ≤ r.val ∧ r.val < j₀.val + m),
      w (τ r) = maazounTheta0 Δ z₀ (y₀ (τ₀ (idx0 r))) := fun r hr ↦ by
    rw [hτ_eq]; dsimp only [w, f]
    rw [dite_eq_right hr, split2, dite_eq_left ((τ₀ (idx0 r)).pred (hidx0_ne r hr)).isLt]
    dsimp only [Function.comp_apply]; congr 1
    conv_rhs => rw [← Fin.succ_pred (τ₀ (idx0 r)) (hidx0_ne r hr)]
    exact (Fin.cons_succ (α := fun _ ↦ ℝ × ℝ) z₀ x₀ _).symm
  have hsz : (σ₀.substAt j₀' σᵤ).size = n₀ + m := by rw [PatternPerm.size_substAt, hσ₀, hσᵤ]; omega
  refine (inducedPatternPerm_eq_iff_of_isDistinctCoords (by omega) hdist hsz).mpr
    ⟨τ, fun a b hab ↦ ?_, fun a b ↦ ?_⟩
  · change (w (τ a)).1 < (w (τ b)).1
    by_cases ha : j₀.val ≤ a.val ∧ a.val < j₀.val + m <;>
      by_cases hb : j₀.val ≤ b.val ∧ b.val < j₀.val + m
    · rw [hw_in a ha, hw_in b hb]
      exact hτᵤ_mono (show (⟨a.val - j₀.val, by omega⟩ : Fin m) < ⟨b.val - j₀.val, by omega⟩ by
        rw [Fin.lt_def]; dsimp only; have := Fin.lt_def.mp hab; omega)
    · rw [hw_in a ha, hw_out b hb, maazounTheta0_apply]
      have hgt : z₀.1 < (y₀ (τ₀ (idx0 b))).1 := by
        simpa [y₀, hτ₀_j₀] using hτ₀_mono (show j₀ < idx0 b by
          rw [Fin.lt_def]; dsimp only [idx0]; have := Fin.lt_def.mp hab
          split_ifs <;> ((try dsimp only); omega))
      linarith [(maazounTheta0_mem_outside hd₀).2 hgt, (hu_box (τᵤ ⟨a.val - j₀.val, by omega⟩)).1.2]
    · rw [hw_out a ha, hw_in b hb, maazounTheta0_apply]
      have hlt : (y₀ (τ₀ (idx0 a))).1 < z₀.1 := by
        simpa [y₀, hτ₀_j₀] using hτ₀_mono (show idx0 a < j₀ by
          rw [Fin.lt_def]; dsimp only [idx0]; have := Fin.lt_def.mp hab
          split_ifs <;> ((try dsimp only); omega))
      linarith [(maazounTheta0_mem_outside hd₀).1 hlt, (hu_box (τᵤ ⟨b.val - j₀.val, by omega⟩)).1.1]
    · rw [hw_out a ha, hw_out b hb, maazounTheta0_apply, maazounTheta0_apply]
      refine maazounTheta0_strictMono_coord hd₀ hd₀1 (hτ₀_mono ?_)
      rw [Fin.lt_def]; dsimp only [idx0]; have := Fin.lt_def.mp hab
      split_ifs <;> ((try dsimp only); omega)
  · change (σ₀.substAt j₀' σᵤ).perm (a.cast hsz.symm) <
        (σ₀.substAt j₀' σᵤ).perm (b.cast hsz.symm) ↔ (w (τ a)).2 < (w (τ b)).2
    rw [PatternPerm.perm_substAt_lt_iff]
    have hidx_eq : ∀ r : Fin (n₀ + m),
        PatternPerm.substIdx σ₀ j₀' σᵤ ((r.cast hsz.symm).cast (PatternPerm.size_substAt _ _ _)) =
          (idx0 r).cast hσ₀.symm := fun r ↦ by
      ext; rw [PatternPerm.substIdx_apply]; dsimp only [idx0, j₀']
      simp only [Fin.val_cast, hσᵤ]; split_ifs <;> rfl
    rw [hidx_eq a, hidx_eq b, hτ₀_iso (idx0 a) (idx0 b)]
    by_cases ha : j₀.val ≤ a.val ∧ a.val < j₀.val + m <;>
      by_cases hb : j₀.val ≤ b.val ∧ b.val < j₀.val + m
    · rw [hidx_j₀ a ha, hidx_j₀ b hb, lt_self_iff_false, false_or, hw_in a ha, hw_in b hb]
      have hsub : ∀ r : Fin (n₀ + m), ∀ hr : j₀.val ≤ r.val ∧ r.val < j₀.val + m,
          ∀ hr' : j₀'.val ≤ (r.cast hsz.symm).val ∧ (r.cast hsz.symm).val < j₀'.val + σᵤ.size,
          (⟨(r.cast hsz.symm).val - j₀'.val, by omega⟩ : Fin σᵤ.size) =
            (⟨r.val - j₀.val, by omega⟩ : Fin m).cast hσᵤ.symm := fun _ _ _ ↦ by ext; simp [j₀']
      exact ⟨fun ⟨ha', hb', hlt⟩ ↦ (hτᵤ_iso ⟨a.val - j₀.val, by omega⟩
          ⟨b.val - j₀.val, by omega⟩).mp (by dsimp only; rwa [← hsub a ha ha', ← hsub b hb hb']),
        fun hlt ↦ ⟨by simpa [j₀', hσᵤ] using ha, by simpa [j₀', hσᵤ] using hb, by
          rw [hsub a ha (by simpa [j₀', hσᵤ] using ha), hsub b hb (by simpa [j₀', hσᵤ] using hb)]
          exact (hτᵤ_iso ⟨a.val - j₀.val, by omega⟩ ⟨b.val - j₀.val, by omega⟩).mpr hlt⟩⟩
    · rw [or_iff_left (fun ⟨_, h2, _⟩ ↦ hb (by simpa [j₀', hσᵤ] using h2)), hw_in a ha, hw_out b hb,
        maazounTheta0_apply, hidx_j₀ a ha]; dsimp only; rw [hτ₀_j₀]
      exact (maazounTheta0_lt_box_iff hd₀
        (fun heq ↦ hidx0_ne b hb (hx₀.snd (by simpa [y₀] using heq)))
        (hu_box (τᵤ ⟨a.val - j₀.val, by omega⟩)).2).1
    · rw [or_iff_left (fun ⟨h1, _, _⟩ ↦ ha (by simpa [j₀', hσᵤ] using h1)), hw_out a ha, hw_in b hb,
        maazounTheta0_apply, hidx_j₀ b hb]; dsimp only; rw [hτ₀_j₀]
      exact (maazounTheta0_lt_box_iff hd₀
        (fun heq ↦ hidx0_ne a ha (hx₀.snd (by simpa [y₀] using heq)))
        (hu_box (τᵤ ⟨b.val - j₀.val, by omega⟩)).2).2
    · rw [or_iff_left (fun ⟨h1, _, _⟩ ↦ ha (by simpa [j₀', hσᵤ] using h1)), hw_out a ha,
        hw_out b hb, maazounTheta0_apply, maazounTheta0_apply,
        (maazounTheta0_strictMono_coord hd₀ hd₀1).lt_iff_lt]

/-! ### 3. Annealed Block Evaluation and Maazoun Invariance -/

private lemma ae_isDistinctCoords_cons (μ : Permuton) (z₀ : ℝ × ℝ) (n₀ : ℕ) :
    ∀ᵐ x₀ ∂(Measure.pi fun _ : Fin n₀ ↦ μ.toMeasure), IsDistinctCoords (Fin.cons z₀ x₀) := by
  have hcoord : ∀ {f : ℝ × ℝ → ℝ} (hf : Measurable f) (c : ℝ),
      (μ.toMeasure.map f) {c} = 0 → ∀ᵐ p ∂μ.toMeasure, f p ≠ c := fun {f} hf c h0 ↦ ae_iff.mpr (by
    rwa [show {p | ¬ f p ≠ c} = f ⁻¹' {c} by ext; simp,
      ← Measure.map_apply hf (measurableSet_singleton c)])
  have h1 : ∀ i : Fin n₀, ∀ᵐ x₀ ∂(Measure.pi fun _ : Fin n₀ ↦ μ.toMeasure),
      (x₀ i).1 ≠ z₀.1 ∧ (x₀ i).2 ≠ z₀.2 := fun i ↦
    (measurePreserving_eval (fun _ : Fin n₀ ↦ μ.toMeasure) i).quasiMeasurePreserving.ae
      ((hcoord measurable_fst z₀.1 (measure_singleton (μ := μ.toMeasure.fst) z₀.1)).and
       (hcoord measurable_snd z₀.2 (measure_singleton (μ := μ.toMeasure.snd) z₀.2)))
  filter_upwards [ae_isDistinctCoords μ n₀, ae_all_iff.mpr h1] with x₀ hx₀ hne
  refine (isDistinctCoords_def _).mpr ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩ <;>
    (refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;> intro hab) <;>
    first | rfl | exact absurd hab.symm (hne _).1 | exact absurd hab (hne _).1 |
      exact absurd hab.symm (hne _).2 | exact absurd hab (hne _).2 |
      exact congrArg Fin.succ (hx₀.fst (by simpa using hab)) |
      exact congrArg Fin.succ (hx₀.snd (by simpa using hab))

private lemma ae_mem_Ioo_pi (μ : Permuton) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ.toMeasure),
      ∀ i : Fin n, (x i).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (x i).2 ∈ Set.Ioo 0 1 :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ μ.toMeasure) i).quasiMeasurePreserving.ae μ.ae_mem_Ioo

private lemma measurable_sampledPermLaw_eval (m : ℕ) (hm : 0 < m) (B : Set PatternPerm) :
    Measurable (fun μ : Permuton ↦ μ.sampledPermLaw m hm B) :=
  (Measure.measurable_coe .of_discrete).comp (Permuton.measurable_sampledPermLaw m hm)

private lemma lintegral_prod_fst_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : α × β, f x.1 ∂(μ.prod ν) = ∫⁻ a, f a ∂μ := by
  rw [lintegral_prod (f := fun x : α × β ↦ f x.1) (hf.comp measurable_fst).aemeasurable]
  simp_rw [lintegral_const, measure_univ, mul_one]

private lemma lintegral_prod_snd_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SFinite ν]
    {f : β → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : α × β, f x.2 ∂(μ.prod ν) = ∫⁻ b, f b ∂ν := by
  rw [lintegral_prod (f := fun x : α × β ↦ f x.2) (hf.comp measurable_snd).aemeasurable]
  dsimp only; rw [lintegral_const, measure_univ, mul_one]

private lemma measurable_cons_key {Ω : Type*} [MeasurableSpace Ω] (n₀ : ℕ) {fz : Ω → ℝ × ℝ}
    {fx : Ω → Fin n₀ → ℝ × ℝ} (hfz : Measurable fz) (hfx : Measurable fx) :
    Measurable (fun ω ↦ (inducedPatternPerm (Nat.succ_pos n₀) (Fin.cons (fz ω) (fx ω)),
      xRank (Fin.cons (fz ω) (fx ω)) 0)) :=
  ((measurable_inducedPatternPerm (Nat.succ_pos n₀)).comp (measurable_fin_cons n₀ hfz hfx)).prodMk
    ((measurable_xRank (n₀ + 1) 0).comp (measurable_fin_cons n₀ hfz hfx))

private lemma split3_zero_zero {n₀ : ℕ} (a : Fin n₀ → ℝ × ℝ) (b c : Fin 0 → ℝ × ℝ) :
    split3 n₀ 0 0 (a, (b, c)) = a := by
  ext i <;> (dsimp only [split3]; split_ifs <;> first | rfl | omega)

private lemma split3_zero_right {n₀ n₁ : ℕ} (a : Fin n₀ → ℝ × ℝ) (b : Fin n₁ → ℝ × ℝ)
    (c : Fin 0 → ℝ × ℝ) : split3 n₀ n₁ 0 (a, (b, c)) = split2 a b := by
  ext i <;> (dsimp only [split3, split2]; split_ifs <;> first | rfl | omega)

private lemma split3_zero_left {n₀ n₂ : ℕ} (a : Fin n₀ → ℝ × ℝ) (b : Fin 0 → ℝ × ℝ)
    (c : Fin n₂ → ℝ × ℝ) : split3 n₀ 0 n₂ (a, (b, c)) = split2 a c := by
  ext i <;> (dsimp only [split3, split2]; split_ifs <;> first | rfl | omega)

private lemma split3_eq_split2_comp {n₀ n₁ n₂ : ℕ} (a : Fin n₀ → ℝ × ℝ) (b : Fin n₁ → ℝ × ℝ)
    (c : Fin n₂ → ℝ × ℝ) :
    split3 n₀ n₁ n₂ (a, (b, c)) = split2 a (split2 b c) ∘ finCongr (add_assoc n₀ n₁ n₂) := by
  funext i; dsimp only [Function.comp_apply, split3, split2]; set e := finCongr (add_assoc n₀ n₁ n₂)
  by_cases h0 : i.val < n₀
  · rw [dite_eq_left h0, dite_eq_left (show (e i).val < n₀ from h0)]; rfl
  · have h0' : ¬ (e i).val < n₀ := h0; by_cases h1 : i.val < n₀ + n₁
    · rw [dite_eq_right h0, dite_eq_left h1, dite_eq_right h0', dite_eq_left
        (show (e i).val - n₀ < n₁ by simp only [e, finCongr_apply, Fin.val_cast]; omega)]
      exact congrArg b (Fin.ext rfl)
    · rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h0', dite_eq_right
        (show ¬ (e i).val - n₀ < n₁ by simp only [e, finCongr_apply, Fin.val_cast]; omega)]
      exact congrArg c (Fin.ext (by simp only [e, finCongr_apply, Fin.val_cast]; omega))

private lemma annealed_subst_kernel_eval (p : unitInterval) (P : Measure Permuton)
    [IsProbabilityMeasure P] (hP : ∀ (m : ℕ) (hm : 0 < m),
      Permuton.annealedSampledPermLaw P _root_.id m hm = catalanSignedTreePermLaw p m hm)
    {Y : Type*} [MeasurableSpace Y] (M : Measure Y) [IsProbabilityMeasure M] (n₀ : ℕ)
    (K : Y → Measure PatternPerm) (Q : Measure PatternPerm)
    (hK_meas : ∀ B : Set PatternPerm, Measurable (fun y ↦ K y B))
    (hKQ : ∀ B : Set PatternPerm, ∫⁻ y, K y B ∂M = Q B) (A : Set PatternPerm) :
    ∫⁻ r, (∫⁻ x₀, (K r.2).map (substAtD (inducedPatternPerm (Nat.succ_pos n₀) (Fin.cons r.1.2 x₀))
        (xRank (Fin.cons r.1.2 x₀) 0)) A ∂(Measure.pi fun _ : Fin n₀ ↦ r.1.1.toMeasure))
      ∂((P ⊗ₘ Permuton.sampleKernel).prod M) =
      ((n₀ + 1 : ℕ) : ℝ≥0∞)⁻¹ * (catalan n₀ : ℝ≥0∞)⁻¹ *
        ∑ t₀ ∈ BinaryTree.treesOfNumNodesEq n₀, ∑ j : Fin (t₀.numNodes + 1),
          ((signedCatalanPermLaw p t₀).bind fun σ₀ ↦ Q.map fun σ₁ ↦
            if h : σ₀.size = t₀.numNodes + 1 then σ₀.substAt (j.cast h.symm) σ₁ else σ₀) A := by
  let key (z : ℝ × ℝ) (x₀ : Fin n₀ → ℝ × ℝ) :=
    (inducedPatternPerm (Nat.succ_pos n₀) (Fin.cons z x₀), xRank (Fin.cons z x₀) 0)
  have hK_pair : Measurable (fun u : Y × (PatternPerm × Fin (n₀ + 1)) ↦
      (K u.1).map (substAtD u.2.1 u.2.2) A) := measurable_prod_discrete fun p' ↦ by
    simpa only [Measure.map_apply .of_discrete .of_discrete] using
      hK_meas (substAtD p'.1 p'.2 ⁻¹' A)
  rw [lintegral_prod (f := fun r : (Permuton × (ℝ × ℝ)) × Y ↦ ∫⁻ x₀, (K r.2).map
      (substAtD (key r.1.2 x₀).1 (key r.1.2 x₀).2) A ∂(Measure.pi fun _ : Fin n₀ ↦ r.1.1.toMeasure))
    (measurable_lintegral_pi_permuton n₀ (measurable_fst.comp measurable_fst)
      (hK_pair.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_cons_key n₀
        (measurable_snd.comp (measurable_fst.comp measurable_fst)) measurable_snd)))).aemeasurable]
  let F : PatternPerm → Fin (n₀ + 1) → ℝ≥0∞ := fun σ j ↦ Q.map (substAtD σ j) A
  have hinner : ∀ q : Permuton × (ℝ × ℝ),
      ∫⁻ y, (∫⁻ x₀, (K y).map (substAtD (key q.2 x₀).1 (key q.2 x₀).2) A
          ∂(Measure.pi fun _ : Fin n₀ ↦ q.1.toMeasure)) ∂M =
      ∫⁻ x₀, F (key q.2 x₀).1 (key q.2 x₀).2 ∂(Measure.pi fun _ : Fin n₀ ↦ q.1.toMeasure) := by
    intro q
    have hsw : Measurable (Function.uncurry fun (y : Y) (x₀ : Fin n₀ → ℝ × ℝ) ↦
        (K y).map (substAtD (key q.2 x₀).1 (key q.2 x₀).2) A) :=
      hK_pair.comp (measurable_fst.prodMk (measurable_cons_key n₀ measurable_const measurable_snd))
    rw [lintegral_lintegral_swap hsw.aemeasurable]
    exact lintegral_congr fun _ ↦ by
      simp_rw [F, Measure.map_apply .of_discrete .of_discrete]; exact hKQ _
  simp_rw [hinner]
  rw [Measure.lintegral_compProd (f := fun q : Permuton × (ℝ × ℝ) ↦
      ∫⁻ x₀, F (key q.2 x₀).1 (key q.2 x₀).2 ∂(Measure.pi fun _ : Fin n₀ ↦ q.1.toMeasure))
    (measurable_lintegral_pi_permuton n₀ measurable_fst
      ((Measurable.of_discrete (f := fun r : PatternPerm × Fin (n₀ + 1) ↦ F r.1 r.2)).comp
        (measurable_cons_key n₀ (measurable_snd.comp measurable_fst) measurable_snd)))]
  simp_rw [Permuton.sampleKernel_apply, key, lintegral_inducedPatternPerm_xRank0 _ n₀ F]
  have hm_f : Measurable (fun μ₀ : Permuton ↦
      ∫⁻ σ, (∑ j : Fin (n₀ + 1), F σ j) ∂(μ₀.sampledPermLaw (n₀ + 1) (Nat.succ_pos n₀))) :=
    (Measure.measurable_lintegral Measurable.of_discrete).comp
      (Permuton.measurable_sampledPermLaw (n₀ + 1) (Nat.succ_pos n₀))
  rw [lintegral_const_mul _ hm_f, show ∫⁻ μ₀, (∫⁻ σ, (∑ j : Fin (n₀ + 1), F σ j)
        ∂(μ₀.sampledPermLaw (n₀ + 1) (Nat.succ_pos n₀))) ∂P = ∫⁻ σ, (∑ j : Fin (n₀ + 1), F σ j)
        ∂(Permuton.annealedSampledPermLaw P _root_.id (n₀ + 1) (Nat.succ_pos n₀)) by
      rw [Permuton.annealedSampledPermLaw_def]; dsimp only [_root_.id]
      rw [Measure.lintegral_bind (Permuton.measurable_sampledPermLaw _ _).aemeasurable
        Measurable.of_discrete.aemeasurable],
    hP (n₀ + 1) (Nat.succ_pos n₀), catalanSignedTreePermLaw_def, show n₀ + 1 - 1 = n₀ by omega,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc, lintegral_finset_sum_measure']
  congr 1; refine Finset.sum_congr rfl fun t₀ ht₀ ↦ ?_
  have ht₀n : t₀.numNodes = n₀ := BinaryTree.mem_treesOfNumNodesEq.mp ht₀
  rw [lintegral_finset_sum' _ fun _ _ ↦ Measurable.of_discrete,
    ← Equiv.sum_comp (finCongr (show t₀.numNodes + 1 = n₀ + 1 by omega))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Measure.bind_apply .of_discrete .of_discrete]
  refine lintegral_congr fun σ₀ ↦ congrArg (fun g ↦ Q.map g A) (funext fun σ₁ ↦ ?_)
  dsimp only [substAtD]; by_cases hsz : σ₀.size = n₀ + 1
  · rw [dite_eq_left hsz, dite_eq_left (by omega : σ₀.size = t₀.numNodes + 1)]
    exact PatternPerm.substAt_congr rfl rfl (by simp)
  · rw [dite_eq_right hsz, dite_eq_right (by omega : ¬ σ₀.size = t₀.numNodes + 1)]

private def maazounNu (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) (μ₀ μ₁ μ₂ : Permuton) :
    Fin 3 → Measure (ℝ × ℝ) :=
  ![μ₀.toMeasure.map (maazounTheta0 Δ z₀), μ₁.toMeasure.map (maazounTheta1 Δ z₀ β),
    μ₂.toMeasure.map (maazounTheta2 Δ z₀ β)]

private lemma isProb_maazounNu (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) (μ₀ μ₁ μ₂ : Permuton) :
    ∀ r, IsProbabilityMeasure (maazounNu Δ z₀ β μ₀ μ₁ μ₂ r) := fun r ↦ by
  have hp : ∀ (μ : Permuton) {g : ℝ × ℝ → ℝ × ℝ}, Measurable g →
      IsProbabilityMeasure (μ.toMeasure.map g) := fun _ _ hg ↦
    ⟨by rw [Measure.map_apply hg .univ, Set.preimage_univ, measure_univ]⟩
  fin_cases r <;> first | exact hp μ₀ (measurable_maazounTheta0 Δ z₀) |
    exact hp μ₁ (measurable_maazounTheta1 Δ z₀ β) | exact hp μ₂ (measurable_maazounTheta2 Δ z₀ β)

private def canonBlockProb (n₀ n₁ n₂ : ℕ) (hpos : 0 < n₀ + n₁ + n₂)
    (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) (μ₀ μ₁ μ₂ : Permuton) (A : Set PatternPerm) : ℝ≥0∞ :=
  (Measure.pi fun i : Fin (n₀ + n₁ + n₂) ↦ maazounNu Δ z₀ β μ₀ μ₁ μ₂ (canonColor n₀ n₁ n₂ i))
    (inducedPatternPerm hpos ⁻¹' A)

private lemma measurePreserving_maazounSplit3 (n₀ n₁ n₂ : ℕ) (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ)
    (β : Bool) (μ₀ μ₁ μ₂ : Permuton) :
    MeasurePreserving (fun x : (Fin n₀ → ℝ × ℝ) × ((Fin n₁ → ℝ × ℝ) × (Fin n₂ → ℝ × ℝ)) ↦
        split3 n₀ n₁ n₂ (maazounTheta0 Δ z₀ ∘ x.1, maazounTheta1 Δ z₀ β ∘ x.2.1,
          maazounTheta2 Δ z₀ β ∘ x.2.2))
      ((Measure.pi fun _ : Fin n₀ ↦ μ₀.toMeasure).prod
        ((Measure.pi fun _ : Fin n₁ ↦ μ₁.toMeasure).prod
          (Measure.pi fun _ : Fin n₂ ↦ μ₂.toMeasure)))
      (Measure.pi fun i : Fin (n₀ + n₁ + n₂) ↦
        maazounNu Δ z₀ β μ₀ μ₁ μ₂ (canonColor n₀ n₁ n₂ i)) := by
  have := isProb_maazounNu Δ z₀ β μ₀ μ₁ μ₂
  have hpi : ∀ {m : ℕ} {μ : Permuton} {g : ℝ × ℝ → ℝ × ℝ} (hg : Measurable g),
      MeasurePreserving (fun x : Fin m → ℝ × ℝ ↦ g ∘ x)
        (Measure.pi fun _ : Fin m ↦ μ.toMeasure) (Measure.pi fun _ : Fin m ↦ μ.toMeasure.map g) :=
    fun {m} {μ} {_} hg ↦ ⟨measurable_pi_iff.mpr fun i ↦ hg.comp (measurable_pi_apply i),
      Measure.pi_map_pi (μ := fun _ : Fin m ↦ μ.toMeasure) (fun _ ↦ hg.aemeasurable)⟩
  exact (measurePreserving_split3 (maazounNu Δ z₀ β μ₀ μ₁ μ₂)).comp
    ((hpi (measurable_maazounTheta0 Δ z₀)).prod
      ((hpi (measurable_maazounTheta1 Δ z₀ β)).prod (hpi (measurable_maazounTheta2 Δ z₀ β))))

private lemma canonBlockProb_eq_lintegral (n₀ n₁ n₂ : ℕ) (hpos : 0 < n₀ + n₁ + n₂)
    (Δ : Fin 3 → ℝ) (z₀ : ℝ × ℝ) (β : Bool) (μ₀ μ₁ μ₂ : Permuton) (A : Set PatternPerm) :
    canonBlockProb n₀ n₁ n₂ hpos Δ z₀ β μ₀ μ₁ μ₂ A =
      ∫⁻ x₀, (∫⁻ x₁, (∫⁻ x₂, A.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (inducedPatternPerm hpos (split3 n₀ n₁ n₂ (maazounTheta0 Δ z₀ ∘ x₀,
          maazounTheta1 Δ z₀ β ∘ x₁, maazounTheta2 Δ z₀ β ∘ x₂)))
        ∂(Measure.pi fun _ : Fin n₂ ↦ μ₂.toMeasure))
        ∂(Measure.pi fun _ : Fin n₁ ↦ μ₁.toMeasure))
        ∂(Measure.pi fun _ : Fin n₀ ↦ μ₀.toMeasure) := by
  have hmp := measurePreserving_maazounSplit3 n₀ n₁ n₂ Δ z₀ β μ₀ μ₁ μ₂
  have hmi : Measurable (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ∘ inducedPatternPerm hpos) :=
    (measurable_const.indicator .of_discrete).comp (measurable_inducedPatternPerm hpos)
  let g (x : (Fin n₀ → ℝ × ℝ) × ((Fin n₁ → ℝ × ℝ) × (Fin n₂ → ℝ × ℝ))) := A.indicator
    (fun _ ↦ (1 : ℝ≥0∞)) (inducedPatternPerm hpos (split3 n₀ n₁ n₂ (maazounTheta0 Δ z₀ ∘ x.1,
      maazounTheta1 Δ z₀ β ∘ x.2.1, maazounTheta2 Δ z₀ β ∘ x.2.2)))
  have hmg : Measurable g := hmi.comp hmp.measurable
  rw [show canonBlockProb n₀ n₁ n₂ hpos Δ z₀ β μ₀ μ₁ μ₂ A =
      ∫⁻ y, (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ∘ inducedPatternPerm hpos) y ∂_ from by
      rw [canonBlockProb, ← lintegral_indicator_one (measurable_inducedPatternPerm hpos
        .of_discrete)]; rfl, ← hmp.lintegral_comp hmi]
  change ∫⁻ x, g x ∂_ = _; rw [lintegral_prod (f := g) hmg.aemeasurable]
  exact lintegral_congr fun x₀ ↦ lintegral_prod (f := fun y ↦ g (x₀, y))
    (hmg.comp (measurable_const.prodMk measurable_id)).aemeasurable

private lemma canonBlockProb_single {n₀ m : ℕ} (hm : 0 < m) {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ}
    (hΔ : ∀ r, 0 < Δ r) (hΔ_sum : ∑ r, Δ r = 1) {g : ℝ × ℝ → ℝ × ℝ} {μ₀ μ : Permuton}
    (hg : ∀ x : Fin m → ℝ × ℝ, IsDistinctCoords x →
      IsDistinctCoords (g ∘ x) ∧ inducedPatternPerm hm (g ∘ x) = inducedPatternPerm hm x)
    (hbox : ∀ p : ℝ × ℝ, p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo 0 1 →
      (g p).1 ∈ Set.Ioo (Δ 0 * z₀.1) (Δ 0 * z₀.1 + (1 - Δ 0)) ∧
      (g p).2 ∈ Set.Ioo (Δ 0 * z₀.2) (Δ 0 * z₀.2 + (1 - Δ 0))) (A : Set PatternPerm) :
    ∫⁻ x₀, (∫⁻ x, A.indicator (fun _ ↦ (1 : ℝ≥0∞))
      (inducedPatternPerm (by omega : 0 < n₀ + m) (split2 (maazounTheta0 Δ z₀ ∘ x₀) (g ∘ x)))
      ∂(Measure.pi fun _ : Fin m ↦ μ.toMeasure)) ∂(Measure.pi fun _ : Fin n₀ ↦ μ₀.toMeasure) =
      ∫⁻ x₀, (μ.sampledPermLaw m hm).map
        (substAtD (inducedPatternPerm (Nat.succ_pos n₀) (Fin.cons z₀ x₀))
          (xRank (Fin.cons z₀ x₀) 0)) A ∂(Measure.pi fun _ : Fin n₀ ↦ μ₀.toMeasure) := by
  refine lintegral_congr_ae ((ae_isDistinctCoords_cons μ₀ z₀ n₀).mono fun x₀ hx₀ ↦ ?_)
  dsimp only; rw [Measure.map_apply .of_discrete .of_discrete, Permuton.sampledPermLaw_def,
    Measure.map_apply (measurable_inducedPatternPerm hm) .of_discrete,
    ← lintegral_indicator_one (measurable_inducedPatternPerm hm .of_discrete)]
  refine lintegral_congr_ae (((ae_isDistinctCoords μ m).and (ae_mem_Ioo_pi μ m)).mono fun x ⟨hx,
    hI⟩ ↦ ?_)
  dsimp only; obtain ⟨hu_dist, hu_perm⟩ := hg x hx
  rw [(inducedPatternPerm_substAt_of_theta0 hm hΔ hΔ_sum hx₀ hu_dist (fun j ↦ hbox _ (hI j))).2,
    hu_perm]; rfl

private lemma split2_theta12_mem_outer_box {n₁ n₂ : ℕ} {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ} {β : Bool}
    (hΔ : ∀ r, 0 < Δ r) (hΔ_sum : ∑ r, Δ r = 1) {x₁ : Fin n₁ → ℝ × ℝ} {x₂ : Fin n₂ → ℝ × ℝ}
    (hI₁ : ∀ i, (x₁ i).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (x₁ i).2 ∈ Set.Ioo 0 1)
    (hI₂ : ∀ j, (x₂ j).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (x₂ j).2 ∈ Set.Ioo 0 1) (j : Fin (n₁ + n₂)) :
    let u := split2 (maazounTheta1 Δ z₀ β ∘ x₁) (maazounTheta2 Δ z₀ β ∘ x₂)
    (u j).1 ∈ Set.Ioo (Δ 0 * z₀.1) (Δ 0 * z₀.1 + (1 - Δ 0)) ∧
      (u j).2 ∈ Set.Ioo (Δ 0 * z₀.2) (Δ 0 * z₀.2 + (1 - Δ 0)) := by
  dsimp only [split2]; split_ifs with hj
  · exact (maazounTheta1_mem_box (z₀ := z₀) (β := β) hΔ hΔ_sum (hI₁ ⟨j.val, hj⟩)).2.2
  · exact (maazounTheta2_mem_box (z₀ := z₀) (β := β) hΔ hΔ_sum (hI₂ ⟨j.val - n₁, by omega⟩)).2.2

private lemma canonBlockProb_pos {n₀ n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {Δ : Fin 3 → ℝ}
    {z₀ : ℝ × ℝ} {β : Bool} (hΔ : ∀ r, 0 < Δ r) (hΔ_sum : ∑ r, Δ r = 1) (μ₀ μ₁ μ₂ : Permuton)
    (A : Set PatternPerm) :
    canonBlockProb n₀ n₁ n₂ (by omega) Δ z₀ β μ₀ μ₁ μ₂ A =
      ∫⁻ x₀, (((μ₁.sampledPermLaw n₁ hn₁).bind fun σ₁ ↦
        (μ₂.sampledPermLaw n₂ hn₂).map fun σ₂ ↦ PatternPerm.signedSum β σ₁ σ₂).map
        (substAtD (inducedPatternPerm (Nat.succ_pos n₀) (Fin.cons z₀ x₀))
          (xRank (Fin.cons z₀ x₀) 0))) A ∂(Measure.pi fun _ : Fin n₀ ↦ μ₀.toMeasure) := by
  rw [canonBlockProb_eq_lintegral]
  refine lintegral_congr_ae ((ae_isDistinctCoords_cons μ₀ z₀ n₀).mono fun x₀ hx₀ ↦ ?_)
  dsimp only; rw [Measure.map_apply .of_discrete .of_discrete, Measure.bind_apply .of_discrete
    .of_discrete, Permuton.sampledPermLaw_def, lintegral_map Measurable.of_discrete
    (measurable_inducedPatternPerm hn₁)]
  refine lintegral_congr_ae (((ae_isDistinctCoords μ₁ n₁).and (ae_mem_Ioo_pi μ₁ n₁)).mono
    fun x₁ ⟨hx₁, hI₁⟩ ↦ ?_)
  dsimp only; rw [Measure.map_apply .of_discrete .of_discrete, Permuton.sampledPermLaw_def,
    Measure.map_apply (measurable_inducedPatternPerm hn₂) .of_discrete,
    ← lintegral_indicator_one (measurable_inducedPatternPerm hn₂ .of_discrete)]
  refine lintegral_congr_ae (((ae_isDistinctCoords μ₂ n₂).and (ae_mem_Ioo_pi μ₂ n₂)).mono
    fun x₂ ⟨hx₂, hI₂⟩ ↦ ?_)
  dsimp only
  obtain ⟨hu_dist, hu_perm⟩ := inducedPatternPerm_signedSum_of_theta12 hn₁ hn₂ hΔ hΔ_sum hx₁ hx₂
    hI₁ hI₂
  obtain ⟨hw_dist, hw_perm⟩ := inducedPatternPerm_substAt_of_theta0 (by omega : 0 < n₁ + n₂)
    hΔ hΔ_sum hx₀ hu_dist (split2_theta12_mem_outer_box hΔ hΔ_sum hI₁ hI₂)
  rw [split3_eq_split2_comp, inducedPatternPerm_comp_equiv (by omega) (by omega)
    (finCongr (add_assoc n₀ n₁ n₂)) hw_dist, hw_perm, hu_perm]; rfl

private lemma isDistinctCoords_split3_maazoun {n₀ n₁ n₂ : ℕ} (hpos : 0 < n₀ + n₁ + n₂)
    {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ} {β : Bool} (hΔ : ∀ r, 0 < Δ r) (hΔ_sum : ∑ r, Δ r = 1)
    {x₀ : Fin n₀ → ℝ × ℝ} {x₁ : Fin n₁ → ℝ × ℝ} {x₂ : Fin n₂ → ℝ × ℝ}
    (hx₀ : IsDistinctCoords (Fin.cons z₀ x₀)) (hx₁ : IsDistinctCoords x₁)
    (hx₂ : IsDistinctCoords x₂)
    (hI₁ : ∀ i, (x₁ i).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (x₁ i).2 ∈ Set.Ioo 0 1)
    (hI₂ : ∀ j, (x₂ j).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (x₂ j).2 ∈ Set.Ioo 0 1) :
    IsDistinctCoords (split3 n₀ n₁ n₂
      (maazounTheta0 Δ z₀ ∘ x₀, maazounTheta1 Δ z₀ β ∘ x₁, maazounTheta2 Δ z₀ β ∘ x₂)) := by
  by_cases hn1 : n₁ = 0 <;> by_cases hn2 : n₂ = 0
  · subst hn1; subst hn2; rw [split3_zero_zero]
    exact (inducedPatternPerm_theta0_only (by omega : 0 < n₀) hΔ hΔ_sum
      ((isDistinctCoords_def _).mpr ⟨fun _ _ h ↦ Fin.succ_injective _ (hx₀.fst (by simpa using h)),
        fun _ _ h ↦ Fin.succ_injective _ (hx₀.snd (by simpa using h))⟩)).1
  · subst hn1; rw [split3_zero_left]
    exact (inducedPatternPerm_substAt_of_theta0 (by omega : 0 < n₂) hΔ hΔ_sum hx₀
      (inducedPatternPerm_theta2_only (by omega) hΔ hx₂).1 (fun j ↦
        (maazounTheta2_mem_box (z₀ := z₀) (β := β) hΔ hΔ_sum (hI₂ j)).2.2)).1
  · subst hn2; rw [split3_zero_right]
    exact (inducedPatternPerm_substAt_of_theta0 (by omega : 0 < n₁) hΔ hΔ_sum hx₀
      (inducedPatternPerm_theta1_only (by omega) hΔ hx₁).1 (fun j ↦
        (maazounTheta1_mem_box (z₀ := z₀) (β := β) hΔ hΔ_sum (hI₁ j)).2.2)).1
  · have hw := (inducedPatternPerm_substAt_of_theta0 (by omega : 0 < n₁ + n₂) hΔ hΔ_sum hx₀
      (inducedPatternPerm_signedSum_of_theta12 (by omega) (by omega) (β := β) hΔ hΔ_sum hx₁ hx₂
        hI₁ hI₂).1 (split2_theta12_mem_outer_box (β := β) hΔ hΔ_sum hI₁ hI₂)).1
    rw [split3_eq_split2_comp]
    exact (isDistinctCoords_def _).mpr
      ⟨fun _ _ h ↦ (finCongr (add_assoc n₀ n₁ n₂)).injective (hw.fst h),
       fun _ _ h ↦ (finCongr (add_assoc n₀ n₁ n₂)).injective (hw.snd h)⟩

private lemma sampledPermLaw_maazounRescalePermuton_expand {k : ℕ} (hk : 0 < k)
    {Δ : Fin 3 → ℝ} {z₀ : ℝ × ℝ} {β : Bool} (hΔ : ∀ r, 0 < Δ r) (hΔ_sum : ∑ r, Δ r = 1)
    (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (μ₀ μ₁ μ₂ : Permuton)
    (A : Set PatternPerm) :
    (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).sampledPermLaw k hk A =
      ∑ n₀ ∈ Finset.range (k + 1), ∑ n₁ ∈ Finset.range (k - n₀ + 1),
        ((k.choose n₀ * (k - n₀).choose n₁ : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal ((Δ 0) ^ n₀ * (Δ 1) ^ n₁ * (Δ 2) ^ (k - n₀ - n₁)) *
          canonBlockProb n₀ n₁ (k - n₀ - n₁) (by omega) Δ z₀ β μ₀ μ₁ μ₂ A := by
  classical
  let ν := maazounNu Δ z₀ β μ₀ μ₁ μ₂; have := isProb_maazounNu Δ z₀ β μ₀ μ₁ μ₂
  have : ∀ r : Fin 3, IsFiniteMeasure (ENNReal.ofReal (Δ r) • ν r) := fun r ↦
    ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  rw [Permuton.sampledPermLaw_def, Measure.map_apply (measurable_inducedPatternPerm hk)
      .of_discrete, show (maazounRescalePermuton Δ z₀ β μ₀ μ₁ μ₂).toMeasure =
      ∑ r : Fin 3, ENNReal.ofReal (Δ r) • ν r by
      rw [toMeasure_maazounRescalePermuton_of_valid (fun r ↦ (hΔ r).le) hΔ_sum hz₀,
        maazounRescaleMeasure_def, Fin.sum_univ_three]; rfl,
    measure_pi_finset_sum_fin3, finset_sum_measure_apply']
  have hle_c : ∀ c : Fin k → Fin 3, (Finset.univ.filter fun i ↦ c i = 0).card +
      (Finset.univ.filter fun i ↦ c i = 1).card ≤ k := fun c ↦ by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ ha hb ↦ by rw [ha] at hb; cases hb)]
    exact (Finset.card_le_univ _).trans (by simp)
  have hterm : ∀ c : Fin k → Fin 3,
      Measure.pi (fun i ↦ ENNReal.ofReal (Δ (c i)) • ν (c i)) (inducedPatternPerm hk ⁻¹' A) =
      let n₀ := (Finset.univ.filter fun i ↦ c i = 0).card
      let n₁ := (Finset.univ.filter fun i ↦ c i = 1).card
      ENNReal.ofReal ((Δ 0) ^ n₀ * (Δ 1) ^ n₁ * (Δ 2) ^ (k - n₀ - n₁)) *
        canonBlockProb n₀ n₁ (k - n₀ - n₁) (by omega) Δ z₀ β μ₀ μ₁ μ₂ A := fun c ↦ by
    dsimp only; set n₀ := (Finset.univ.filter fun i ↦ c i = 0).card
    set n₁ := (Finset.univ.filter fun i ↦ c i = 1).card; set m₂ := k - n₀ - n₁
    have hsum : n₀ + n₁ + m₂ = k := by have := hle_c c; omega
    rw [measure_pi_smul_fin _ (fun _ ↦ ENNReal.ofReal_ne_top), smul_apply, smul_eq_mul]
    obtain ⟨e, he⟩ := exists_equiv_canonColor c rfl rfl hsum
    have hprod_Δ : (∏ i : Fin k, ENNReal.ofReal (Δ (c i))) =
        ENNReal.ofReal ((Δ 0) ^ n₀ * (Δ 1) ^ n₁ * (Δ 2) ^ m₂) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hΔ (c i)).le]; congr 1
      rw [show (∏ i : Fin k, Δ (c i)) = ∏ j : Fin (n₀ + n₁ + m₂), Δ (canonColor n₀ n₁ m₂ j) by
        rw [← Equiv.prod_comp e]; exact Finset.prod_congr rfl fun i _ ↦ by rw [he i],
        Fin.prod_univ_add, Fin.prod_univ_add]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
        ((Finset.prod_congr rfl fun i _ ↦ show Δ (canonColor n₀ n₁ m₂ _) = Δ 0 by
          simp [canonColor, Fin.val_castAdd, i.isLt]).trans (by simp))
        ((Finset.prod_congr rfl fun i _ ↦ show Δ (canonColor n₀ n₁ m₂ _) = Δ 1 by
          simp [canonColor, Fin.val_castAdd, Fin.val_natAdd, show ¬ n₀ + i.val < n₀ by omega,
            show n₀ + i.val < n₀ + n₁ by omega]).trans (by simp)))
        ((Finset.prod_congr rfl fun i _ ↦ show Δ (canonColor n₀ n₁ m₂ _) = Δ 2 by
          simp [canonColor, Fin.val_natAdd, show ¬ n₀ + n₁ + i.val < n₀ by omega,
            show ¬ n₀ + n₁ + i.val < n₀ + n₁ by omega]).trans (by simp))
    have hmp : MeasurePreserving (fun y : Fin (n₀ + n₁ + m₂) → ℝ × ℝ ↦ y ∘ e)
        (Measure.pi fun j ↦ ν (canonColor n₀ n₁ m₂ j)) (Measure.pi fun i ↦ ν (c i)) := by
      rw [show (fun i ↦ ν (c i)) = fun i ↦ ν (canonColor n₀ n₁ m₂ (e i)) from
        funext fun i ↦ by rw [he i]]
      exact (measurePreserving_piCongrLeft (fun j ↦ ν (canonColor n₀ n₁ m₂ j)) e).symm
    have hmp3 := measurePreserving_maazounSplit3 n₀ n₁ m₂ Δ z₀ β μ₀ μ₁ μ₂
    have hms : MeasurableSet (inducedPatternPerm (by omega : 0 < n₀ + n₁ + m₂) ⁻¹' A) :=
      measurable_inducedPatternPerm _ .of_discrete
    rw [hprod_Δ, canonBlockProb, ← (hmp.comp hmp3).measure_preimage
        (measurable_inducedPatternPerm hk .of_discrete).nullMeasurableSet,
      ← hmp3.measure_preimage hms.nullMeasurableSet,
      ← lintegral_indicator_one ((measurable_inducedPatternPerm hk .of_discrete).preimage
        (hmp.comp hmp3).measurable), ← lintegral_indicator_one (hms.preimage hmp3.measurable)]
    congr 1; refine lintegral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_isDistinctCoords_cons μ₀ z₀ n₀),
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae
        ((ae_isDistinctCoords μ₁ n₁).and (ae_mem_Ioo_pi μ₁ n₁))),
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        ((ae_isDistinctCoords μ₂ m₂).and (ae_mem_Ioo_pi μ₂ m₂)))]
      with ⟨x₀, x₁, x₂⟩ hx₀ ⟨hx₁, hI₁⟩ ⟨hx₂, hI₂⟩
    simp only [Set.indicator_apply, Set.mem_preimage, Function.comp_apply]
    rw [inducedPatternPerm_comp_equiv hk (by omega) e
      (isDistinctCoords_split3_maazoun (by omega) hΔ hΔ_sum hx₀ hx₁ hx₂ hI₁ hI₂)]
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c]; symm; rw [Finset.sum_sigma']
  refine (Finset.sum_fiberwise_of_maps_to (g := fun c : Fin k → Fin 3 ↦ (⟨(Finset.univ.filter
      fun i ↦ c i = 0).card, (Finset.univ.filter fun i ↦ c i = 1).card⟩ : Σ _ : ℕ, ℕ))
    (fun c _ ↦ by simp only [Finset.mem_sigma, Finset.mem_range]; have := hle_c c; omega)
    _).symm.trans (Finset.sum_congr rfl fun ⟨n₀, n₁⟩ hmem ↦ ?_) |>.symm
  simp only [Finset.mem_sigma, Finset.mem_range] at hmem
  have hpos : 0 < n₀ + n₁ + (k - n₀ - n₁) := by omega
  have hfn : ∀ a b (h : 0 < a + b + (k - a - b)), a = n₀ → b = n₁ →
      ENNReal.ofReal ((Δ 0) ^ a * (Δ 1) ^ b * (Δ 2) ^ (k - a - b)) *
        canonBlockProb a b (k - a - b) h Δ z₀ β μ₀ μ₁ μ₂ A =
      ENNReal.ofReal ((Δ 0) ^ n₀ * (Δ 1) ^ n₁ * (Δ 2) ^ (k - n₀ - n₁)) *
        canonBlockProb n₀ n₁ (k - n₀ - n₁) hpos Δ z₀ β μ₀ μ₁ μ₂ A := by rintro _ _ _ rfl rfl; rfl
  rw [Finset.sum_congr rfl (fun c hc ↦ hfn _ _ _ (congrArg Sigma.fst (Finset.mem_filter.mp hc).2)
      (eq_of_heq (Sigma.ext_iff.mp (Finset.mem_filter.mp hc).2).2)),
    Finset.sum_const, nsmul_eq_mul, show (Finset.univ.filter fun c : Fin k → Fin 3 ↦
      (⟨(Finset.univ.filter fun i ↦ c i = 0).card,
        (Finset.univ.filter fun i ↦ c i = 1).card⟩ : Σ _ : ℕ, ℕ) = ⟨n₀, n₁⟩).card =
      k.choose n₀ * (k - n₀).choose n₁ by
        rw [← card_color_fiber k n₀ n₁]; congr 1; ext c; simp [Sigma.ext_iff], ← mul_assoc]

private lemma bind_catalanSignedTreePermLaw_subst (p : unitInterval) (t₀ : BinaryTree Unit)
    (j : Fin (t₀.numNodes + 1)) {m : ℕ} (hm : 0 < m) (A : Set PatternPerm) :
    ((signedCatalanPermLaw p t₀).bind fun σ₀ ↦ (catalanSignedTreePermLaw p m hm).map fun σ₁ ↦
      if h : σ₀.size = t₀.numNodes + 1 then σ₀.substAt (j.cast h.symm) σ₁ else σ₀) A =
    (catalan (m - 1) : ℝ≥0∞)⁻¹ * ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (m - 1),
        signedCatalanPermLaw p (BinaryTree.substLeaf t₀ j t₁) A := by
  rw [Measure.bind_apply .of_discrete .of_discrete]
  simp_rw [Measure.map_apply .of_discrete .of_discrete, catalanSignedTreePermLaw_apply]
  rw [lintegral_const_mul _ Measurable.of_discrete, lintegral_finset_sum' _ fun _ _ ↦ .of_discrete]
  exact congrArg _ (Finset.sum_congr rfl fun t₁ _ ↦ by
    rw [signedCatalanPermLaw_substLeaf, Measure.bind_apply .of_discrete .of_discrete]
    exact lintegral_congr fun _ ↦ (Measure.map_apply .of_discrete .of_discrete).symm)

private lemma measurable_signedSum_bind_eval (n₁ n₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (B : Set PatternPerm) :
    Measurable (fun u : Permuton × (Permuton × Bool) ↦ ((u.1.sampledPermLaw n₁ hn₁).bind fun σ₁ ↦
      (u.2.1.sampledPermLaw n₂ hn₂).map fun σ₂ ↦ PatternPerm.signedSum u.2.2 σ₁ σ₂) B) := by
  have heq : (fun u : Permuton × (Permuton × Bool) ↦ ((u.1.sampledPermLaw n₁ hn₁).bind fun σ₁ ↦
        (u.2.1.sampledPermLaw n₂ hn₂).map fun σ₂ ↦ PatternPerm.signedSum u.2.2 σ₁ σ₂) B) =
      fun u ↦ ∑ σ₁ ∈ PatternPerm.permsOfSize n₁, ENNReal.ofReal (u.1.patternDensity σ₁) *
        (if u.2.2 then u.2.1.sampledPermLaw n₂ hn₂ (PatternPerm.signedSum true σ₁ ⁻¹' B)
         else u.2.1.sampledPermLaw n₂ hn₂ (PatternPerm.signedSum false σ₁ ⁻¹' B)) := by
    funext u; rw [Measure.bind_apply .of_discrete .of_discrete]
    conv_lhs => rw [Permuton.sampledPermLaw_eq_sum_dirac u.1 n₁ hn₁]
    rw [lintegral_finset_sum_measure']; refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac,
      Measure.map_apply .of_discrete .of_discrete]; cases u.2.2 <;> rfl
  exact heq ▸ Finset.measurable_sum _ fun σ₁ _ ↦
    ((Permuton.measurable_patternDensity σ₁).ennreal_ofReal.comp measurable_fst).mul
      (Measurable.ite ((measurableSet_singleton true).preimage (measurable_snd.comp measurable_snd))
        ((measurable_sampledPermLaw_eval n₂ hn₂ _).comp (measurable_fst.comp measurable_snd))
        ((measurable_sampledPermLaw_eval n₂ hn₂ _).comp (measurable_fst.comp measurable_snd)))

private lemma annealed_canonBlockProb_eq_blockWeight (p : unitInterval) (P : Measure Permuton)
    [IsProbabilityMeasure P] (hP : ∀ (m : ℕ) (hm : 0 < m),
      Permuton.annealedSampledPermLaw P _root_.id m hm = catalanSignedTreePermLaw p m hm)
    {k n₀ n₁ : ℕ} (hk : 0 < k) (hn₀ : n₀ ≤ k) (hn₁ : n₁ ≤ k - n₀)
    {Δ : Fin 3 → ℝ} (hΔ : ∀ r, 0 < Δ r) (hΔ_sum : ∑ r, Δ r = 1) (A : Set PatternPerm) :
    ∫⁻ r, canonBlockProb n₀ n₁ (k - n₀ - n₁) (by omega) Δ r.1.2 r.2.2.2 r.1.1 r.2.1 r.2.2.1 A
      ∂((P ⊗ₘ Permuton.sampleKernel).prod (P.prod (P.prod (bernoulliSignMeasure p)))) =
      catalanGraftingBlockWeight p k n₀ n₁ hk A := by
  have hPb : ∀ (m : ℕ) (hm : 0 < m),
      P.bind (fun μ ↦ μ.sampledPermLaw m hm) = catalanSignedTreePermLaw p m hm := fun m hm ↦ by
    have h := hP m hm; rwa [Permuton.annealedSampledPermLaw_def] at h
  have hPev : ∀ (m : ℕ) (hm : 0 < m) (B : Set PatternPerm),
      ∫⁻ μ, μ.sampledPermLaw m hm B ∂P = catalanSignedTreePermLaw p m hm B := fun m hm B ↦ by
    rw [← Measure.bind_apply .of_discrete (Permuton.measurable_sampledPermLaw m hm).aemeasurable,
      hPb m hm]
  let M₂ := P.prod (P.prod (bernoulliSignMeasure p))
  by_cases h1 : 0 < n₁ <;> by_cases h2 : 0 < k - n₀ - n₁
  · rw [catalanGraftingBlockWeight_pos p hk h1 h2]; simp_rw [canonBlockProb_pos h1 h2 hΔ hΔ_sum]
    let m₂ := k - n₀ - n₁
    let S (y : Permuton × (Permuton × Bool)) : Measure PatternPerm :=
      (y.1.sampledPermLaw n₁ h1).bind fun σ₁ ↦
        (y.2.1.sampledPermLaw m₂ h2).map fun σ₂ ↦ PatternPerm.signedSum y.2.2 σ₁ σ₂
    let Q : Measure PatternPerm := (bernoulliSignMeasure p).bind fun β ↦
      (catalanSignedTreePermLaw p n₁ h1).bind fun σ₁ ↦
        (catalanSignedTreePermLaw p m₂ h2).map fun σ₂ ↦ PatternPerm.signedSum β σ₁ σ₂
    have hKQ : ∀ B : Set PatternPerm, ∫⁻ y, S y B ∂M₂ = Q B := fun B ↦ by
      rw [lintegral_prod (f := fun y ↦ S y B)
        (measurable_signedSum_bind_eval n₁ m₂ h1 h2 B).aemeasurable]
      have hinner1 : ∀ μ₁ : Permuton, ∫⁻ y₂, S (μ₁, y₂) B ∂(P.prod (bernoulliSignMeasure p)) =
          ∫⁻ β, ((μ₁.sampledPermLaw n₁ h1).bind fun σ₁ ↦ (catalanSignedTreePermLaw p m₂ h2).map
            fun σ₂ ↦ PatternPerm.signedSum β σ₁ σ₂) B ∂(bernoulliSignMeasure p) := fun μ₁ ↦ by
        rw [lintegral_prod_symm (f := fun y₂ ↦ S (μ₁, y₂) B) ((measurable_signedSum_bind_eval n₁ m₂
          h1 h2 B).comp (measurable_const.prodMk measurable_id)).aemeasurable]
        refine lintegral_congr fun β ↦ ?_; simp_rw [S, Measure.bind_apply .of_discrete .of_discrete]
        rw [lintegral_lintegral_swap (measurable_prod_discrete (f := fun p' : Permuton ×
            PatternPerm ↦ ((p'.1.sampledPermLaw m₂ h2).map fun σ₂ ↦
              PatternPerm.signedSum β p'.2 σ₂) B) fun _ ↦ by
          simp_rw [Measure.map_apply .of_discrete .of_discrete]
          exact measurable_sampledPermLaw_eval m₂ h2 _).aemeasurable]
        exact lintegral_congr fun _ ↦ by
          simp_rw [Measure.map_apply .of_discrete .of_discrete]; exact hPev m₂ h2 _
      simp_rw [hinner1]
      rw [lintegral_lintegral_swap (measurable_prod_discrete (f := fun p' : Permuton × Bool ↦
          ((p'.1.sampledPermLaw n₁ h1).bind fun σ₁ ↦ (catalanSignedTreePermLaw p m₂ h2).map
            fun σ₂ ↦ PatternPerm.signedSum p'.2 σ₁ σ₂) B) fun _ ↦ by
          simp_rw [Measure.bind_apply .of_discrete .of_discrete]
          exact (Measure.measurable_lintegral Measurable.of_discrete).comp
            (Permuton.measurable_sampledPermLaw n₁ h1)).aemeasurable,
        Measure.bind_apply .of_discrete .of_discrete]
      refine lintegral_congr fun β ↦ ?_; simp_rw [Measure.bind_apply .of_discrete .of_discrete]
      rw [← Measure.lintegral_bind (Permuton.measurable_sampledPermLaw n₁ h1).aemeasurable
        Measurable.of_discrete.aemeasurable, hPb n₁ h1]
    rw [annealed_subst_kernel_eval p P hP M₂ n₀ S Q
      (measurable_signedSum_bind_eval n₁ m₂ h1 h2) hKQ A]
    have htree : ∀ t₀ ∈ BinaryTree.treesOfNumNodesEq n₀, ∀ j : Fin (t₀.numNodes + 1),
        ((signedCatalanPermLaw p t₀).bind fun σ₀ ↦ Q.map fun σ₁ ↦ if h : σ₀.size = t₀.numNodes + 1
          then σ₀.substAt (j.cast h.symm) σ₁ else σ₀) A =
        (catalan (n₁ - 1) : ℝ≥0∞)⁻¹ * (catalan (m₂ - 1) : ℝ≥0∞)⁻¹ *
          ∑ l ∈ BinaryTree.treesOfNumNodesEq (n₁ - 1), ∑ r ∈ BinaryTree.treesOfNumNodesEq (m₂ - 1),
            signedCatalanPermLaw p (BinaryTree.substLeaf t₀ j (.node () l r)) A := fun t₀ _ j ↦ by
      rw [Measure.bind_apply .of_discrete .of_discrete]; dsimp only [Q, m₂]
      simp_rw [Measure.map_apply .of_discrete .of_discrete,
        catalanSignedTreePermLaw_signedSum_apply p h1 h2]
      rw [lintegral_const_mul _ .of_discrete, lintegral_finset_sum' _ fun _ _ ↦ .of_discrete]
      refine congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_)
      rw [lintegral_finset_sum' _ fun _ _ ↦ .of_discrete]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [signedCatalanPermLaw_substLeaf, Measure.bind_apply .of_discrete .of_discrete]
        exact lintegral_congr fun _ ↦ (Measure.map_apply .of_discrete .of_discrete).symm
    rw [Finset.sum_congr rfl fun t₀ ht₀ ↦ Finset.sum_congr rfl fun j _ ↦ htree t₀ ht₀ j]
    simp_rw [← Finset.mul_sum]; ring
  · have h0 : k - n₀ - n₁ = 0 := by omega
    rw [catalanGraftingBlockWeight_n20 p hk h1 h0]; simp_rw [h0]
    have hcb : ∀ z₀ β μ₀ μ₁ μ₂, canonBlockProb n₀ n₁ 0 (by omega) Δ z₀ β μ₀ μ₁ μ₂ A =
        ∫⁻ x₀, (μ₁.sampledPermLaw n₁ h1).map (substAtD (inducedPatternPerm (Nat.succ_pos n₀)
          (Fin.cons z₀ x₀)) (xRank (Fin.cons z₀ x₀) 0)) A
          ∂(Measure.pi fun _ : Fin n₀ ↦ μ₀.toMeasure) := fun z₀ β _ _ _ ↦ by
      rw [canonBlockProb_eq_lintegral]; simp_rw [pi_fin0_dirac, lintegral_dirac, split3_zero_right]
      exact canonBlockProb_single h1 hΔ hΔ_sum (fun _ hx ↦ inducedPatternPerm_theta1_only h1 hΔ hx)
        (fun _ hp ↦ (maazounTheta1_mem_box (z₀ := z₀) (β := β) hΔ hΔ_sum hp).2.2) A
    simp_rw [hcb]; rw [annealed_subst_kernel_eval p P hP M₂ n₀ (fun y ↦ y.1.sampledPermLaw n₁ h1)
      (catalanSignedTreePermLaw p n₁ h1) (fun _ ↦ (measurable_sampledPermLaw_eval n₁ h1 _).comp
        measurable_fst) (fun B ↦ (lintegral_prod_fst_prob P _
          (measurable_sampledPermLaw_eval n₁ h1 B)).trans (hPev n₁ h1 B)) A]
    simp_rw [bind_catalanSignedTreePermLaw_subst, ← Finset.mul_sum]; ring
  · have h0 : n₁ = 0 := by omega
    subst h0; simp only [Nat.sub_zero] at h2 ⊢; rw [catalanGraftingBlockWeight_n10 p hk h2]
    have hcb : ∀ z₀ β μ₀ μ₁ μ₂, canonBlockProb n₀ 0 (k - n₀) (by omega) Δ z₀ β μ₀ μ₁ μ₂ A =
        ∫⁻ x₀, (μ₂.sampledPermLaw (k - n₀) h2).map (substAtD (inducedPatternPerm (Nat.succ_pos n₀)
          (Fin.cons z₀ x₀)) (xRank (Fin.cons z₀ x₀) 0)) A
          ∂(Measure.pi fun _ : Fin n₀ ↦ μ₀.toMeasure) := fun z₀ β _ _ _ ↦ by
      rw [canonBlockProb_eq_lintegral]; simp_rw [pi_fin0_dirac, lintegral_dirac, split3_zero_left]
      exact canonBlockProb_single h2 hΔ hΔ_sum (fun _ hx ↦ inducedPatternPerm_theta2_only h2 hΔ hx)
        (fun _ hp ↦ (maazounTheta2_mem_box (z₀ := z₀) (β := β) hΔ hΔ_sum hp).2.2) A
    simp_rw [hcb]; rw [annealed_subst_kernel_eval p P hP M₂ n₀ (fun y ↦ y.2.1.sampledPermLaw
      (k - n₀) h2) (catalanSignedTreePermLaw p (k - n₀) h2) (fun _ ↦ (measurable_sampledPermLaw_eval
        (k - n₀) h2 _).comp (measurable_fst.comp measurable_snd)) (fun B ↦ by
        dsimp only [M₂]
        rw [lintegral_prod_snd_prob P _ (f := fun y : Permuton × Bool ↦ y.1.sampledPermLaw (k - n₀)
            h2 B) ((measurable_sampledPermLaw_eval (k - n₀) h2 B).comp measurable_fst),
          lintegral_prod_fst_prob P _ (measurable_sampledPermLaw_eval (k - n₀) h2 B)]
        exact hPev (k - n₀) h2 B) A]
    simp_rw [bind_catalanSignedTreePermLaw_subst, ← Finset.mul_sum]; ring
  · have h10 : n₁ = 0 := by omega
    have h0k : n₀ = k := by omega
    subst h10; cases h0k; simp only [Nat.sub_self]; rw [catalanGraftingBlockWeight_n10_n20]
    have hcb : ∀ z₀ β μ₀ μ₁ μ₂, canonBlockProb k 0 0 (by omega) Δ z₀ β μ₀ μ₁ μ₂ A =
        μ₀.sampledPermLaw k hk A := fun _ _ μ₀ _ _ ↦ by
      rw [canonBlockProb_eq_lintegral]; simp_rw [pi_fin0_dirac, lintegral_dirac, split3_zero_zero]
      rw [Permuton.sampledPermLaw_def, Measure.map_apply (measurable_inducedPatternPerm hk)
        .of_discrete, ← lintegral_indicator_one (measurable_inducedPatternPerm hk .of_discrete)]
      exact lintegral_congr_ae ((ae_isDistinctCoords μ₀ k).mono fun x₀ hx₀ ↦ by
        dsimp only; rw [(inducedPatternPerm_theta0_only hk hΔ hΔ_sum hx₀).2]; rfl)
    simp_rw [hcb]
    have hm : Measurable (fun q : Permuton × (ℝ × ℝ) ↦ q.1.sampledPermLaw k hk A) :=
      (measurable_sampledPermLaw_eval k hk A).comp measurable_fst
    rw [lintegral_prod_fst_prob _ M₂ (f := fun q : Permuton × (ℝ × ℝ) ↦ q.1.sampledPermLaw k hk A)
      hm, Measure.lintegral_compProd hm]
    simp_rw [lintegral_const, Permuton.sampleKernel_apply, measure_univ, mul_one]; exact hPev k hk A

private lemma measurable_canonBlockProb (n₀ n₁ n₂ : ℕ) (hpos : 0 < n₀ + n₁ + n₂)
    (Δ : Fin 3 → ℝ) (A : Set PatternPerm) :
    Measurable (fun r : (Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool)) ↦
      canonBlockProb n₀ n₁ n₂ hpos Δ r.1.2 r.2.2.2 r.1.1 r.2.1 r.2.2.1 A) := by
  simp_rw [canonBlockProb_eq_lintegral]
  let R := (Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool))
  let U := ((R × (Fin n₀ → ℝ × ℝ)) × (Fin n₁ → ℝ × ℝ)) × (Fin n₂ → ℝ × ℝ)
  have hr : Measurable (fun u : U ↦ u.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hfz : Measurable (fun u : U ↦ u.1.1.1.1.2) := measurable_snd.comp (measurable_fst.comp hr)
  have hfβ : Measurable (fun u : U ↦ u.1.1.1.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hr))
  have h0 : Measurable (fun u : U ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞))
      (inducedPatternPerm hpos (split3 n₀ n₁ n₂ (maazounTheta0 Δ u.1.1.1.1.2 ∘ u.1.1.2,
        maazounTheta1 Δ u.1.1.1.1.2 u.1.1.1.2.2.2 ∘ u.1.2,
        maazounTheta2 Δ u.1.1.1.1.2 u.1.1.1.2.2.2 ∘ u.2)))) :=
    (measurable_const.indicator .of_discrete).comp ((measurable_inducedPatternPerm hpos).comp
      ((measurable_split3 n₀ n₁ n₂).comp ((measurable_pi_iff.mpr fun i ↦ Measurable.maazounTheta0
        measurable_const hfz ((measurable_pi_apply i).comp (measurable_snd.comp
          (measurable_fst.comp measurable_fst)))).prodMk ((measurable_pi_iff.mpr fun i ↦
            Measurable.maazounTheta1 measurable_const hfz hfβ ((measurable_pi_apply i).comp
              (measurable_snd.comp measurable_fst))).prodMk (measurable_pi_iff.mpr fun i ↦
                Measurable.maazounTheta2 measurable_const hfz hfβ
                  ((measurable_pi_apply i).comp measurable_snd))))))
  exact measurable_lintegral_pi_permuton (Ω := R) n₀ (measurable_fst.comp measurable_fst)
    (measurable_lintegral_pi_permuton (Ω := R × (Fin n₀ → ℝ × ℝ)) n₁ (measurable_fst.comp
      (measurable_snd.comp measurable_fst)) (measurable_lintegral_pi_permuton (Ω := (R ×
        (Fin n₀ → ℝ × ℝ)) × (Fin n₁ → ℝ × ℝ)) n₂ (measurable_fst.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_fst.comp measurable_fst)))) h0))

/-- **Maazoun invariance of the Catalan signed-tree annealed `k`-permutation laws**:
if a random permuton law `P` has annealed `m`-point sampled permutation laws equal to
`catalanSignedTreePermLaw p m hm` for every `m > 0`, then `maazounTransformLaw p P` has the
same annealed `k`-point sampled permutation law for every `k > 0`. -/
theorem annealedSampledPermLaw_maazounTransformLaw_eq_catalanSignedTreePermLaw
    (p : unitInterval) (P : Measure Permuton) [IsProbabilityMeasure P]
    (hP : ∀ (m : ℕ) (hm : 0 < m),
      Permuton.annealedSampledPermLaw P _root_.id m hm = catalanSignedTreePermLaw p m hm)
    (k : ℕ) (hk : 0 < k) :
    Permuton.annealedSampledPermLaw (maazounTransformLaw p P) _root_.id k hk =
      catalanSignedTreePermLaw p k hk := by
  let R := (Permuton × (ℝ × ℝ)) × (Permuton × (Permuton × Bool))
  let D := TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))
  let M := (P ⊗ₘ Permuton.sampleKernel).prod (P.prod (P.prod (bernoulliSignMeasure p)))
  let φ : EuclideanSpace ℝ (Fin 3) × R → Permuton :=
    fun s ↦ maazounRescalePermuton s.1.ofLp s.2.1.2 s.2.2.2.2 s.2.1.1 s.2.2.1 s.2.2.2.1
  let W (n₀ n₁ : ℕ) (Δ : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
    ((k.choose n₀ * (k - n₀).choose n₁ : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((Δ.ofLp 0) ^ n₀ * (Δ.ofLp 1) ^ n₁ * (Δ.ofLp 2) ^ (k - n₀ - n₁))
  have : IsProbabilityMeasure D :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ by norm_num)
  have hmeas_sample : Measurable φ := Measurable.maazounRescalePermuton
    ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable.comp measurable_fst)
    (measurable_snd.comp (measurable_fst.comp measurable_snd))
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    (measurable_fst.comp (measurable_fst.comp measurable_snd))
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hz_ioo : ∀ᵐ q ∂(P ⊗ₘ Permuton.sampleKernel), q.2 ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 :=
    Measure.ae_compProd_of_ae_ae ((measurableSet_Ioo.prod measurableSet_Ioo).preimage
      measurable_snd) (.of_forall fun μ ↦ by rw [Permuton.sampleKernel_apply]; exact μ.ae_mem_Ioo)
  ext A _; rw [Permuton.annealedSampledPermLaw_def, maazounTransformLaw_def]; dsimp only [_root_.id]
  rw [Measure.bind_apply .of_discrete (Permuton.measurable_sampledPermLaw k hk).aemeasurable,
    lintegral_map (f := fun μ : Permuton ↦ μ.sampledPermLaw k hk A)
      (measurable_sampledPermLaw_eval k hk A) hmeas_sample,
    lintegral_prod (f := fun s ↦ (φ s).sampledPermLaw k hk A)
      ((measurable_sampledPermLaw_eval k hk A).comp hmeas_sample).aemeasurable]
  have hΔ_const : ∀ᵐ Δ ∂D, (∫⁻ r, (φ (Δ, r)).sampledPermLaw k hk A ∂M) =
      ∑ n₀ ∈ Finset.range (k + 1), ∑ n₁ ∈ Finset.range (k - n₀ + 1),
        W n₀ n₁ Δ * catalanGraftingBlockWeight p k n₀ n₁ hk A := by
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := fun _ : Fin 3 ↦ (1 / 2 : ℝ)),
      TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := fun _ : Fin 3 ↦ (1 / 2 : ℝ))]
      with Δ hΔ hΔ_sum
    have hae_r : ∀ᵐ r ∂M, (φ (Δ, r)).sampledPermLaw k hk A =
        ∑ n₀ ∈ Finset.range (k + 1), ∑ n₁ ∈ Finset.range (k - n₀ + 1), W n₀ n₁ Δ *
          canonBlockProb n₀ n₁ (k - n₀ - n₁) (by omega) Δ.ofLp r.1.2 r.2.2.2 r.1.1 r.2.1 r.2.2.1
            A := (Measure.quasiMeasurePreserving_fst.ae hz_ioo).mono fun r hr ↦
      sampledPermLaw_maazounRescalePermuton_expand hk hΔ hΔ_sum
        ⟨Set.Ioo_subset_Icc_self hr.1, Set.Ioo_subset_Icc_self hr.2⟩ r.1.1 r.2.1 r.2.2.1 A
    rw [lintegral_congr_ae hae_r, lintegral_finset_sum' _ fun n₀ _ ↦ Finset.measurable_sum _
      fun n₁ _ ↦ (measurable_canonBlockProb n₀ n₁ (k - n₀ - n₁) (by omega) Δ.ofLp A).const_mul _]
    refine Finset.sum_congr rfl fun n₀ hn₀ ↦ (lintegral_finset_sum' _ fun n₁ _ ↦
      (measurable_canonBlockProb n₀ n₁ (k - n₀ - n₁) (by omega) Δ.ofLp A).const_mul _).trans
      (Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_)
    have := Finset.mem_range.mp hn₀; have := Finset.mem_range.mp hn₁
    rw [lintegral_const_mul _ (measurable_canonBlockProb n₀ n₁ (k - n₀ - n₁) (by omega) Δ.ofLp A),
      annealed_canonBlockProb_eq_blockWeight p P hP hk (by omega) (by omega) hΔ hΔ_sum A]
  have hmeas_pow : ∀ n₀ n₁ : ℕ, Measurable (fun Δ : EuclideanSpace ℝ (Fin 3) ↦ ENNReal.ofReal
      ((Δ.ofLp 0) ^ n₀ * (Δ.ofLp 1) ^ n₁ * (Δ.ofLp 2) ^ (k - n₀ - n₁))) := fun n₀ n₁ ↦
    let hc (r : Fin 3) : Measurable (fun Δ : EuclideanSpace ℝ (Fin 3) ↦ Δ.ofLp r) :=
      (measurable_pi_apply r).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable
    ((((hc 0).pow_const n₀).mul ((hc 1).pow_const n₁)).mul
      ((hc 2).pow_const (k - n₀ - n₁))).ennreal_ofReal
  rw [lintegral_congr_ae hΔ_const]; dsimp only [W]
  rw [lintegral_finset_sum' _ fun n₀ _ ↦ Finset.measurable_sum _ fun n₁ _ ↦
      ((hmeas_pow n₀ n₁).const_mul _).mul_const _, ← catalanGrafting_weighted_sum p hk A]
  refine Finset.sum_congr rfl fun n₀ hn₀ ↦ (lintegral_finset_sum' _ fun n₁ _ ↦
    ((hmeas_pow n₀ n₁).const_mul _).mul_const _).trans (Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_)
  have := Finset.mem_range.mp hn₀; have := Finset.mem_range.mp hn₁
  rw [lintegral_mul_const _ ((hmeas_pow n₀ n₁).const_mul _), lintegral_const_mul _
    (hmeas_pow n₀ n₁), dirichlet_half_multinomial_lintegral hk n₀ n₁ (k - n₀ - n₁) (by omega)]

/-- **Maazoun fixed-point characterization**: every probability measure `P` on `Permuton` whose
annealed `m`-point sampled permutation laws agree with `catalanSignedTreePermLaw p m hm` for all
`m > 0` is a fixed point of `maazounTransformLaw p`. -/
theorem maazounTransformLaw_eq_of_annealedSampledPermLaw_eq_catalanSignedTreePermLaw
    (p : unitInterval) (P : Measure Permuton) [IsProbabilityMeasure P]
    (hP : ∀ (m : ℕ) (hm : 0 < m),
      Permuton.annealedSampledPermLaw P _root_.id m hm = catalanSignedTreePermLaw p m hm) :
    maazounTransformLaw p P = P :=
  Permuton.ext_law_of_forall_annealedSampledPermLaw_eq fun k hk ↦
    (annealedSampledPermLaw_maazounTransformLaw_eq_catalanSignedTreePermLaw p P hP k hk).trans
      (hP k hk).symm

end PaperLib.ProbabilityTheory

end
