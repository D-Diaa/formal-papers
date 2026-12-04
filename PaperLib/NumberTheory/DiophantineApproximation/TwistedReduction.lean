module

public import PaperLib.NumberTheory.DiophantineApproximation.DavenportShift
public import PaperLib.NumberTheory.DiophantineApproximation.LacunaryContradiction

/-!
# Twisted Height Reduction for Large Scales

This file completes the Evertse–Schlickewei reduction for the twisted-height inequality
`twistedHeight L c Q x ≤ Q ^ (-δ)` at all sufficiently large scales `Q ≥ C_lg * M ^ E_lg`:

1. `twistedHeight_le_rpow_mul_twistedHeight_of_ratio` and
   `twistedHeight_le_rpow_mul_twistedHeight`: scale-perturbation bounds for `twistedHeight`.
2. `exists_nonzero_dual_of_twistedHeight_le`: single-scale hyperplane containment from
   `(n! : ℝ) * B ^ n < twistedSubspaceDet L c R ⊤`.
3. `exists_hyperplanes_twisted_log_interval`: covering all solutions across a log-bounded
   scale interval `[T₁, T₂]` with `log T₂ ≤ Λ * log T₁` by `⌈log Λ / log (1 + δ / (2 C_c))⌉₊ + 1`
   nonzero `K`-hyperplanes.
4. `exists_hyperplanes_twisted_large`: combining `exists_davenport_shift_bucket`,
   `ncard_range_weight_le` / `maxWeightSubspace_eq_of_weight_eq` (exceptional branch),
   and `not_exists_lacunary_hyperplanes_small_twistedHeight` (regular branch) to cover ALL
   nonzero solutions `x ∈ K^n` at scales `Q ≥ C_lg * M ^ E_lg` by `≤ t_lg` nonzero
   `K`-hyperplanes, with `(t_lg, C_lg, E_lg)` depending ONLY on `(n, s, C_c, δ)`.
-/

public noncomputable section

open Finset Function Module Set Set.powersetCard Submodule TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators Matrix NumberField

namespace NumberField

/-! ### Scale perturbation of `twistedHeight` -/

/-- General multiplicative scale-perturbation bound for `twistedHeight`: if `R₁ / R₂ ≤ A` and
`R₂ / R₁ ≤ A` with `1 ≤ A` and `∑ v ∈ S, ∑ i, |c v i| ≤ C_c`, then
`twistedHeight L c R₁ x ≤ A ^ C_c * twistedHeight L c R₂ x`. -/
theorem twistedHeight_le_rpow_mul_twistedHeight_of_ratio
    {K : Type*} [Field K] [NumberField K] {n : ℕ} {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ} {C_c R₁ R₂ A : ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0)
    (hcabs : ∑ v ∈ S, ∑ i : Fin n, |c v i| ≤ C_c)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hA1 : 1 ≤ A)
    (h12 : R₁ / R₂ ≤ A) (h21 : R₂ / R₁ ≤ A)
    {x : Fin n → K} (hx : x ≠ 0) :
    twistedHeight L c R₁ x ≤ A ^ C_c * twistedHeight L c R₂ x := by
  classical
  have hApos : 0 < A := zero_lt_one.trans_le hA1
  have hrpow_bound (r : ℝ) : (R₂ / R₁) ^ r ≤ A ^ |r| := by
    by_cases hr : 0 ≤ r
    · rw [abs_of_nonneg hr]
      exact Real.rpow_le_rpow (div_nonneg hR₂.le hR₁.le) h21 hr
    · have hr' : 0 ≤ -r := by linarith
      rw [abs_of_neg (lt_of_not_ge hr)]
      have hinv : (R₂ / R₁) ^ r = (R₁ / R₂) ^ (-r) := by
        symm
        rw [← inv_div R₂ R₁, Real.inv_rpow (div_nonneg hR₂.le hR₁.le),
          ← Real.rpow_neg (div_nonneg hR₂.le hR₁.le), neg_neg]
      rw [hinv]
      exact Real.rpow_le_rpow (div_nonneg hR₁.le hR₂.le) h12 hr'
  let f : Place K → ℝ := fun v ↦ if v ∈ S then A ^ (∑ i : Fin n, |c v i|) else 1
  have hloc (v : Place K) :
      twistedLocalHeight L c R₁ v x ≤ f v * twistedLocalHeight L c R₂ v x := by
    by_cases hv : v ∈ S
    · simp only [f, hv, ↓reduceIte]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exfalso; exact hx (funext fun i ↦ Fin.elim0 i)
      have _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      rw [twistedLocalHeight_def]
      refine ciSup_le fun i ↦ ?_
      have hsum_ge : |c v i| ≤ ∑ j : Fin n, |c v j| :=
        Finset.single_le_sum (f := fun j : Fin n ↦ |c v j|)
          (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
      have hfactor : R₁ ^ (-c v i) = (R₂ / R₁) ^ (c v i) * R₂ ^ (-c v i) := by
        rw [Real.div_rpow hR₂.le hR₁.le, Real.rpow_neg hR₁.le, Real.rpow_neg hR₂.le]
        have h1 : R₁ ^ c v i ≠ 0 := (Real.rpow_pos_of_pos hR₁ _).ne'
        have h2 : R₂ ^ c v i ≠ 0 := (Real.rpow_pos_of_pos hR₂ _).ne'
        field_simp
      have hpow_le : (R₂ / R₁) ^ (c v i) ≤ A ^ (∑ j : Fin n, |c v j|) :=
        (hrpow_bound (c v i)).trans (Real.rpow_le_rpow_of_exponent_le hA1 hsum_ge)
      calc normAbs v (L v i ⬝ᵥ x) * R₁ ^ (-c v i)
          = (R₂ / R₁) ^ (c v i) * (normAbs v (L v i ⬝ᵥ x) * R₂ ^ (-c v i)) := by
            rw [hfactor]; ring
        _ ≤ A ^ (∑ j : Fin n, |c v j|) * (normAbs v (L v i ⬝ᵥ x) * R₂ ^ (-c v i)) :=
            mul_le_mul_of_nonneg_right hpow_le
              (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hR₂.le _))
        _ ≤ A ^ (∑ j : Fin n, |c v j|) * twistedLocalHeight L c R₂ v x := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hApos.le _)
            rw [twistedLocalHeight_def]
            exact le_ciSup (f := fun j : Fin n ↦ normAbs v (L v j ⬝ᵥ x) * R₂ ^ (-c v j))
              (Set.finite_range _).bddAbove i
    · simp only [f, hv, ↓reduceIte, one_mul]
      rw [twistedLocalHeight_def, twistedLocalHeight_def]
      refine le_of_eq (congrArg iSup ?_)
      ext i
      simp [hcout v hv]
  have hfin_L : (Set.range L).Finite := by
    let f₀ : Fin n → Fin n → K := fun i ↦ Pi.single i (1 : K)
    refine (insert f₀ (S.image L)).finite_toSet.subset ?_
    rintro _ ⟨v, rfl⟩
    by_cases hv : v ∈ S
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))
    · refine Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl ?_))
      rw [hLout v hv]; ext i j; simp [f₀, coordForms_apply]
  have hfin_c : Function.HasFiniteSupport c := hasFiniteSupport_of_out_eq_zero hcout
  have hfin1 := hasFiniteMulSupport_twistedLocalHeight hL hfin_L hfin_c hx (Q := R₁)
  have hfin2 := hasFiniteMulSupport_twistedLocalHeight hL hfin_L hfin_c hx (Q := R₂)
  have hsupp_f : Function.mulSupport f ⊆ (S : Set (Place K)) := fun v hv ↦ by
    by_contra hvS
    have hvS' : v ∉ S := by simpa using hvS
    exact hv (by simp [f, hvS'])
  have hprod_f : ∏ᶠ v : Place K, f v ≤ A ^ C_c := by
    rw [finprod_eq_prod_of_mulSupport_subset f hsupp_f]
    have heq : ∏ v ∈ S, f v = ∏ v ∈ S, A ^ (∑ i : Fin n, |c v i|) :=
      Finset.prod_congr rfl fun v hv ↦ by simp [f, hv]
    rw [heq, ← Real.rpow_sum_of_pos hApos]
    exact Real.rpow_le_rpow_of_exponent_le hA1 hcabs
  let T : Finset (Place K) := S ∪ (hfin1.toFinset ∪ hfin2.toFinset)
  have hcalc : twistedHeight L c R₁ x ≤ (∏ᶠ v : Place K, f v) * twistedHeight L c R₂ x := by
    rw [twistedHeight_of_ne_zero hx, twistedHeight_of_ne_zero hx,
      finprod_eq_prod_of_mulSupport_subset _ (s := T)
        (fun v hv ↦ Finset.mem_union_right _ (Finset.mem_union_left _ (hfin1.mem_toFinset.mpr hv))),
      finprod_eq_prod_of_mulSupport_subset f (s := T)
        (fun v hv ↦ Finset.mem_union_left _ (hsupp_f hv)),
      finprod_eq_prod_of_mulSupport_subset _ (s := T)
        (fun v hv ↦ Finset.mem_union_right _
          (Finset.mem_union_right _ (hfin2.mem_toFinset.mpr hv))),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun v _ ↦ twistedLocalHeight_nonneg hR₁.le v x)
      fun v _ ↦ hloc v
  exact hcalc.trans (mul_le_mul_of_nonneg_right hprod_f (twistedHeight_nonneg hR₂.le x))

/-- Scale-perturbation bound on `[R, R ^ (1 + γ)]`: for `1 ≤ R`, `0 ≤ γ`, and `R ≤ Q ≤ R ^ (1 + γ)`,
`twistedHeight L c R x ≤ R ^ (γ * C_c) * twistedHeight L c Q x`. -/
theorem twistedHeight_le_rpow_mul_twistedHeight
    {K : Type*} [Field K] [NumberField K] {n : ℕ} {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ} {C_c R Q γ : ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0)
    (hcabs : ∑ v ∈ S, ∑ i : Fin n, |c v i| ≤ C_c)
    (hR1 : 1 ≤ R) (hγ : 0 ≤ γ) (hRQ : R ≤ Q) (hQR : Q ≤ R ^ (1 + γ))
    {x : Fin n → K} (hx : x ≠ 0) :
    twistedHeight L c R x ≤ R ^ (γ * C_c) * twistedHeight L c Q x := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  have hQpos : 0 < Q := hRpos.trans_le hRQ
  have hA1 : 1 ≤ R ^ γ := Real.one_le_rpow hR1 hγ
  have h12 : R / Q ≤ R ^ γ := (div_le_one hQpos).mpr hRQ |>.trans hA1
  have h21 : Q / R ≤ R ^ γ := by
    rw [div_le_iff₀ hRpos, mul_comm, ← Real.rpow_one_add' hRpos.le (by linarith)]
    exact hQR
  have h := twistedHeight_le_rpow_mul_twistedHeight_of_ratio hL hLout hcout hcabs hRpos hQpos hA1
    h12 h21 hx
  rwa [← Real.rpow_mul hRpos.le] at h

/-! ### Single-scale and log-interval hyperplane covering -/

/-- **Single-scale hyperplane lemma**: if `(n! : ℝ) * B ^ n < twistedSubspaceDet L c R ⊤`, then
all nonzero `x ∈ K^n` with `twistedHeight L c R x ≤ B` lie in a single nonzero `K`-hyperplane. -/
theorem exists_nonzero_dual_of_twistedHeight_le
    {K : Type*} [Field K] [NumberField K] {n : ℕ} (_hn : 1 ≤ n) {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ} {R B : ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0)
    (hR : 0 < R) (_hB : 0 ≤ B)
    (hdet : (n.factorial : ℝ) * B ^ n < twistedSubspaceDet L c R ⊤) :
    ∃ φ : Module.Dual K (Fin n → K), φ ≠ 0 ∧
      ∀ x : Fin n → K, x ≠ 0 → twistedHeight L c R x ≤ B → φ x = 0 := by
  classical
  let T : Set (Fin n → K) := {x | x ≠ 0 ∧ twistedHeight L c R x ≤ B}
  let W : Submodule K (Fin n → K) := Submodule.span K T
  have hW_ne : W ≠ ⊤ := by
    intro htop
    obtain ⟨s, hsT, hsp, hs_li⟩ := exists_linearIndependent K T
    have hsp_top : Submodule.span K (Set.range ((↑) : s → Fin n → K)) = ⊤ := by
      simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hsp.trans htop
    let b : Module.Basis s K (Fin n → K) :=
      (Module.Basis.span hs_li).map (LinearEquiv.ofTop _ hsp_top)
    have _ : Finite s := Module.Finite.finite_basis b
    let _ : Fintype s := Fintype.ofFinite s
    have hcard_s : Fintype.card s = n := by
      have h1 := Module.finrank_eq_card_basis b
      rw [Module.finrank_fin_fun] at h1
      exact h1.symm
    let e : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
    let x : Fin n → Fin n → K := fun k ↦ (e k : Fin n → K)
    have hx_li : LinearIndependent K x := hs_li.comp e e.injective
    have hx_sp : Submodule.span K (Set.range x) = ⊤ := by
      have hr : Set.range x = s := by
        ext u
        simp only [Set.mem_range, x]
        exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e k).2, fun hu ↦ ⟨e.symm ⟨u, hu⟩, by simp⟩⟩
      rw [hr, hsp]
      exact htop
    have hhad := twistedSubspaceDet_le_mul_prod_twistedHeight hL hLout hcout hR hx_li
    rw [hx_sp] at hhad
    have hprod : ∏ k : Fin n, twistedHeight L c R (x k) ≤ B ^ n := by
      calc ∏ k : Fin n, twistedHeight L c R (x k)
          ≤ ∏ _k : Fin n, B :=
            Finset.prod_le_prod₀ (fun k _ ↦ twistedHeight_nonneg hR.le (x k))
              fun k _ ↦ (hsT (e k).2).2
        _ = B ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hle : twistedSubspaceDet L c R ⊤ ≤ (n.factorial : ℝ) * B ^ n :=
      hhad.trans (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _))
    linarith
  obtain ⟨φ, hφne, hWker⟩ := exists_nonzero_dual_le_ker hW_ne
  exact ⟨φ, hφne, fun x hx0 hxB ↦ hWker (Submodule.subset_span ⟨hx0, hxB⟩)⟩

/-- **Log-interval hyperplane covering**: if `1 < T₁ ≤ T₂`, `log T₂ ≤ Λ * log T₁`, and
`(n! : ℝ) * R ^ (-n * δ / 2) < twistedSubspaceDet L c R ⊤` for all `R ∈ [T₁, T₂]`, then
all nonzero `x ∈ K^n` satisfying `twistedHeight L c Q x ≤ Q ^ (-δ)` at some `Q ∈ [T₁, T₂]`
are covered by at most `⌈log Λ / log (1 + δ / (2 * C_c))⌉₊ + 1` nonzero `K`-hyperplanes. -/
theorem exists_hyperplanes_twisted_log_interval
    {K : Type*} [Field K] [NumberField K] {n : ℕ} (hn : 1 ≤ n) {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    {C_c T₁ T₂ Λ δ : ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0)
    (hCc : 1 ≤ C_c) (hcabs : ∑ v ∈ S, ∑ i : Fin n, |c v i| ≤ C_c)
    (hT₁ : 1 < T₁) (hT₁₂ : T₁ ≤ T₂) (hΛ : 1 ≤ Λ)
    (hlog : Real.log T₂ ≤ Λ * Real.log T₁) (hδ : 0 < δ)
    (hdet : ∀ R : ℝ, T₁ ≤ R → R ≤ T₂ →
      (n.factorial : ℝ) * R ^ (-(n : ℝ) * δ / 2) < twistedSubspaceDet L c R ⊤) :
    ∃ ℋ : Finset (Module.Dual K (Fin n → K)),
      ℋ.card ≤ Nat.ceil (Real.log Λ / Real.log (1 + δ / (2 * C_c))) + 1 ∧
      (∀ φ ∈ ℋ, φ ≠ 0) ∧
      ∀ x : Fin n → K, x ≠ 0 →
        (∃ Q : ℝ, T₁ ≤ Q ∧ Q ≤ T₂ ∧ twistedHeight L c Q x ≤ Q ^ (-δ)) →
        ∃ φ ∈ ℋ, φ x = 0 := by
  classical
  have hCc_pos : 0 < C_c := zero_lt_one.trans_le hCc
  let γ : ℝ := δ / (2 * C_c)
  have hγ_pos : 0 < γ := div_pos hδ (by positivity)
  have h1γ_gt1 : 1 < 1 + γ := by linarith
  have hlog1γ_pos : 0 < Real.log (1 + γ) := Real.log_pos h1γ_gt1
  let K_num : ℕ := Nat.ceil (Real.log Λ / Real.log (1 + γ)) + 1
  let R : Fin K_num → ℝ := fun j ↦ min T₂ (T₁ ^ ((1 + γ) ^ (j : ℕ)))
  have hR_ge (j : Fin K_num) : T₁ ≤ R j := by
    refine le_min hT₁₂ ?_
    have hpow1 : (1 : ℝ) ≤ (1 + γ) ^ (j : ℕ) := one_le_pow₀ h1γ_gt1.le
    calc T₁ = T₁ ^ (1 : ℝ) := (Real.rpow_one T₁).symm
      _ ≤ T₁ ^ ((1 + γ) ^ (j : ℕ)) := Real.rpow_le_rpow_of_exponent_le hT₁.le hpow1
  have hR_le (j : Fin K_num) : R j ≤ T₂ := min_le_left _ _
  have hR_pos (j : Fin K_num) : 0 < R j := (zero_lt_one.trans hT₁).trans_le (hR_ge j)
  have hchoose (j : Fin K_num) :
      ∃ φ : Module.Dual K (Fin n → K), φ ≠ 0 ∧
        ∀ x : Fin n → K, x ≠ 0 → twistedHeight L c (R j) x ≤ (R j) ^ (-δ / 2) → φ x = 0 := by
    refine exists_nonzero_dual_of_twistedHeight_le hn hL hLout hcout (hR_pos j)
      (Real.rpow_nonneg (hR_pos j).le _) ?_
    have hpow : ((R j) ^ (-δ / 2)) ^ n = (R j) ^ (-(n : ℝ) * δ / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hR_pos j).le]
      congr 1; ring
    rw [hpow]
    exact hdet (R j) (hR_ge j) (hR_le j)
  choose φ hφne hφcov using hchoose
  refine ⟨Finset.univ.image φ, ?_, ?_, ?_⟩
  · calc (Finset.univ.image φ).card ≤ (Finset.univ : Finset (Fin K_num)).card :=
          Finset.card_image_le
      _ = K_num := by rw [Finset.card_univ, Fintype.card_fin]
  · intro ψ hψ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hψ
    exact hφne j
  · intro x hx0 ⟨Q, hQ1, hQ2, hxQ⟩
    have hlogT₁_pos : 0 < Real.log T₁ := Real.log_pos hT₁
    have hQ_gt1 : 1 < Q := lt_of_lt_of_le hT₁ hQ1
    have hQ_pos : 0 < Q := zero_lt_one.trans hQ_gt1
    have hrat_ge1 : 1 ≤ Real.log Q / Real.log T₁ :=
      (one_le_div hlogT₁_pos).mpr (Real.log_le_log (zero_lt_one.trans hT₁) hQ1)
    have hrat_leΛ : Real.log Q / Real.log T₁ ≤ Λ :=
      (div_le_iff₀ hlogT₁_pos).mpr ((Real.log_le_log hQ_pos hQ2).trans hlog)
    have hΛ_lt : Λ < (1 + γ) ^ K_num := by
      have hceil : Real.log Λ / Real.log (1 + γ) < (K_num : ℝ) := by
        dsimp only [K_num]
        push_cast
        linarith [Nat.le_ceil (Real.log Λ / Real.log (1 + γ))]
      have hmul : Real.log Λ < (K_num : ℝ) * Real.log (1 + γ) :=
        (div_lt_iff₀ hlog1γ_pos).mp hceil
      rw [← Real.log_pow] at hmul
      exact (Real.log_lt_log_iff (zero_lt_one.trans_le hΛ) (by positivity)).mp hmul
    have hrat_lt : Real.log Q / Real.log T₁ < (1 + γ) ^ K_num := hrat_leΛ.trans_lt hΛ_lt
    let S_idx : Finset ℕ :=
      (Finset.range K_num).filter fun k ↦ (1 + γ) ^ k ≤ Real.log Q / Real.log T₁
    have h0_mem : 0 ∈ S_idx := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by dsimp only [K_num]; omega), by simpa using hrat_ge1⟩
    let j0 : ℕ := S_idx.max' ⟨0, h0_mem⟩
    have hj0_mem : j0 ∈ S_idx := Finset.max'_mem S_idx ⟨0, h0_mem⟩
    have hj0_lt : j0 < K_num := Finset.mem_range.mp (Finset.mem_filter.mp hj0_mem).1
    have hj0_le : (1 + γ) ^ j0 ≤ Real.log Q / Real.log T₁ := (Finset.mem_filter.mp hj0_mem).2
    have hj0_succ : Real.log Q / Real.log T₁ < (1 + γ) ^ (j0 + 1) := by
      by_contra hnot
      push Not at hnot
      by_cases hlt : j0 + 1 < K_num
      · have hmem : j0 + 1 ∈ S_idx :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hnot⟩
        have hle := Finset.le_max' S_idx (j0 + 1) hmem
        omega
      · have heq : j0 + 1 = K_num := by omega
        rw [heq] at hnot
        linarith
    let j : Fin K_num := ⟨j0, hj0_lt⟩
    have hT1pow_le_Q : T₁ ^ ((1 + γ) ^ j0) ≤ Q := by
      have hlog_le : (1 + γ) ^ j0 * Real.log T₁ ≤ Real.log Q := (le_div_iff₀ hlogT₁_pos).mp hj0_le
      rw [← Real.log_rpow (zero_lt_one.trans hT₁)] at hlog_le
      exact (Real.log_le_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hT₁) _) hQ_pos).mp hlog_le
    have hRj_eq : R j = T₁ ^ ((1 + γ) ^ j0) := min_eq_right (hT1pow_le_Q.trans hQ2)
    have hRj_le_Q : R j ≤ Q := hRj_eq ▸ hT1pow_le_Q
    have hQ_le_Rj : Q ≤ (R j) ^ (1 + γ) := by
      have hlog_lt : Real.log Q < (1 + γ) ^ (j0 + 1) * Real.log T₁ :=
        (div_lt_iff₀ hlogT₁_pos).mp hj0_succ
      have hlog_Rj : Real.log (R j) = (1 + γ) ^ j0 * Real.log T₁ := by
        rw [hRj_eq, Real.log_rpow (zero_lt_one.trans hT₁)]
      have hlog_le : Real.log Q ≤ Real.log ((R j) ^ (1 + γ)) := by
        rw [Real.log_rpow (hR_pos j), hlog_Rj, pow_succ] at *
        linarith
      exact (Real.log_le_log_iff hQ_pos (Real.rpow_pos_of_pos (hR_pos j) _)).mp hlog_le
    have hRj1 : 1 ≤ R j := hT₁.le.trans (hR_ge j)
    have hpert := twistedHeight_le_rpow_mul_twistedHeight hL hLout hcout hcabs hRj1 hγ_pos.le
      hRj_le_Q hQ_le_Rj hx0
    have hγC : γ * C_c = δ / 2 := by
      dsimp only [γ]; field_simp
    have hQpow_le : Q ^ (-δ) ≤ (R j) ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos (hR_pos j) hRj_le_Q (neg_nonpos.mpr hδ.le)
    have hRj_small : twistedHeight L c (R j) x ≤ (R j) ^ (-δ / 2) := by
      calc twistedHeight L c (R j) x
          ≤ (R j) ^ (γ * C_c) * twistedHeight L c Q x := hpert
        _ ≤ (R j) ^ (δ / 2) * Q ^ (-δ) := by
            rw [hγC]; exact mul_le_mul_of_nonneg_left hxQ (Real.rpow_nonneg (hR_pos j).le _)
        _ ≤ (R j) ^ (δ / 2) * (R j) ^ (-δ) :=
            mul_le_mul_of_nonneg_left hQpow_le (Real.rpow_nonneg (hR_pos j).le _)
        _ = (R j) ^ (-δ / 2) := by
            rw [← Real.rpow_add (hR_pos j)]; congr 1; ring
    exact ⟨φ j, Finset.mem_image_of_mem φ (Finset.mem_univ j), hφcov j x hx0 hRj_small⟩

/-! ### Covering non-lacunary scale sets by log-bounded intervals -/

/-- If a predicate `P` on scales `Q ≥ T₀` (`T₀ > 1`) admits NO `(m + 1)`-term `Λ`-lacunary
sequence (`Λ ≥ 1`), then all scales `Q ≥ T₀` satisfying `P Q` are covered by at most `m`
intervals `[a_j, a_j ^ (2 * Λ)]` with `a_j ≥ T₀`. -/
private theorem exists_log_intervals_of_not_lacunary (m : ℕ) :
    ∀ {T₀ Λ : ℝ} {P : ℝ → Prop}, 1 < T₀ → 1 ≤ Λ →
      (¬ ∃ Q : Fin (m + 1) → ℝ,
        (∀ h, T₀ ≤ Q h ∧ P (Q h)) ∧
        (∀ h h' : Fin (m + 1), (h' : ℕ) = h + 1 → Λ * Real.log (Q h) ≤ Real.log (Q h'))) →
      ∃ (k : ℕ) (a : Fin k → ℝ), k ≤ m ∧ (∀ j, T₀ ≤ a j) ∧
        ∀ Q : ℝ, T₀ ≤ Q → P Q → ∃ j : Fin k, a j ≤ Q ∧ Real.log Q ≤ (2 * Λ) * Real.log (a j) := by
  induction m with
  | zero =>
    intro T₀ Λ P _ _ hno
    refine ⟨0, Fin.elim0, le_rfl, fun j ↦ Fin.elim0 j, fun Q hQT hPQ ↦ ?_⟩
    exfalso
    exact hno ⟨fun _ ↦ Q, fun _ ↦ ⟨hQT, hPQ⟩, fun h h' hh ↦ by omega⟩
  | succ m ih =>
    intro T₀ Λ P hT₀ hΛ hno
    by_cases hex : ∃ Q : ℝ, T₀ ≤ Q ∧ P Q
    · let S_set : Set ℝ := {r : ℝ | ∃ Q : ℝ, T₀ ≤ Q ∧ P Q ∧ r = Real.log Q}
      have hS_ne : S_set.Nonempty := by
        obtain ⟨Q, hQT, hPQ⟩ := hex
        exact ⟨Real.log Q, Q, hQT, hPQ, rfl⟩
      have hS_bdd : BddBelow S_set := ⟨Real.log T₀, by
        rintro r ⟨Q, hQT, -, rfl⟩
        exact Real.log_le_log (zero_lt_one.trans hT₀) hQT⟩
      let r₀ : ℝ := sInf S_set
      have hr₀_ge : Real.log T₀ ≤ r₀ := le_csInf hS_ne fun r ⟨Q, hQT, _, hreq⟩ ↦
        hreq ▸ Real.log_le_log (zero_lt_one.trans hT₀) hQT
      have hr₀_pos : 0 < r₀ := (Real.log_pos hT₀).trans_le hr₀_ge
      obtain ⟨r₁, ⟨Q₀, hQ₀T, hPQ₀, rfl⟩, hr₁_lt⟩ :=
        exists_lt_of_csInf_lt hS_ne (show r₀ < 2 * r₀ by linarith)
      let T₁ : ℝ := Q₀ ^ Λ
      have hQ₀_gt1 : 1 < Q₀ := hT₀.trans_le hQ₀T
      have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans hQ₀_gt1
      have hT₁_ge_Q₀ : Q₀ ≤ T₁ := by
        calc Q₀ = Q₀ ^ (1 : ℝ) := (Real.rpow_one Q₀).symm
          _ ≤ Q₀ ^ Λ := Real.rpow_le_rpow_of_exponent_le hQ₀_gt1.le hΛ
      have hT₁_ge : T₀ ≤ T₁ := hQ₀T.trans hT₁_ge_Q₀
      have hT₁_gt1 : 1 < T₁ := hT₀.trans_le hT₁_ge
      have hno_tail : ¬ ∃ Q : Fin (m + 1) → ℝ,
          (∀ h, T₁ ≤ Q h ∧ P (Q h)) ∧
          (∀ h h' : Fin (m + 1), (h' : ℕ) = h + 1 → Λ * Real.log (Q h) ≤ Real.log (Q h')) := by
        rintro ⟨Q', hQ'P, hQ'lac⟩
        apply hno
        refine ⟨Fin.cons Q₀ Q', fun h ↦ ?_, fun h h' hh ↦ ?_⟩
        · refine Fin.cases ⟨hQ₀T, hPQ₀⟩ (fun i ↦ ⟨hT₁_ge.trans (hQ'P i).1, (hQ'P i).2⟩) h
        · revert hh
          refine Fin.cases ?_ (fun i ↦ ?_) h
          · intro hh
            have hh' : h' = Fin.succ 0 := Fin.ext (by simpa using hh)
            rw [hh', Fin.cons_zero, Fin.cons_succ]
            have hle := Real.log_le_log (zero_lt_one.trans hT₁_gt1) (hQ'P 0).1
            rw [Real.log_rpow hQ₀_pos] at hle
            exact hle
          · intro hh
            obtain ⟨j, rfl⟩ : ∃ j : Fin (m + 1), h' = j.succ :=
              ⟨⟨h'.1 - 1, by omega⟩, Fin.ext (by dsimp only [Fin.val_succ]; omega)⟩
            rw [Fin.cons_succ, Fin.cons_succ]
            exact hQ'lac i j (by simp only [Fin.val_succ] at hh; omega)
      obtain ⟨k, a, hk_le, ha_ge, ha_cov⟩ := ih hT₁_gt1 hΛ hno_tail
      let b₀ : ℝ := Real.exp r₀
      have hb₀_ge : T₀ ≤ b₀ := by
        rw [← Real.exp_log (zero_lt_one.trans hT₀)]
        exact Real.exp_le_exp.mpr hr₀_ge
      refine ⟨k + 1, Fin.cons b₀ a, Nat.succ_le_succ hk_le, ?_, fun Q hQT hPQ ↦ ?_⟩
      · intro j
        exact Fin.cases hb₀_ge (fun i ↦ hT₁_ge.trans (ha_ge i)) j
      · by_cases hQT₁ : T₁ ≤ Q
        · obtain ⟨i, hi1, hi2⟩ := ha_cov Q hQT₁ hPQ
          exact ⟨i.succ, by simpa using hi1, by simpa using hi2⟩
        · push Not at hQT₁
          refine ⟨0, ?_, ?_⟩
          · rw [Fin.cons_zero]
            have hr_le : r₀ ≤ Real.log Q := csInf_le hS_bdd ⟨Q, hQT, hPQ, rfl⟩
            rw [← Real.exp_log ((zero_lt_one.trans hT₀).trans_le hQT)]
            exact Real.exp_le_exp.mpr hr_le
          · rw [Fin.cons_zero, Real.log_exp]
            have hlog_le : Real.log Q ≤ Λ * Real.log Q₀ := by
              have h := Real.log_le_log ((zero_lt_one.trans hT₀).trans_le hQT) hQT₁.le
              rwa [Real.log_rpow hQ₀_pos] at h
            have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
            nlinarith
    · refine ⟨0, Fin.elim0, Nat.zero_le _, fun j ↦ Fin.elim0 j, fun Q hQT hPQ ↦ ?_⟩
      exfalso; exact hex ⟨Q, hQT, hPQ⟩

/-! ### Lacunary contradiction for a fixed regular-branch bucket -/

/-- No `m`-term `(2 / σ)`-lacunary sequence of regular-branch scales can occur in a single
Davenport-shift bucket `(p, v₀, π, k_shift)`. -/
private theorem not_exists_lacunary_regular_bucket.{u}
    {n s : ℕ} (hn : 2 ≤ n) {C_c δ : ℝ} (_hCc : 1 ≤ C_c) (hδ : 0 < δ)
    (p : Fin (n - 1)) :
    let q := n - (p.1 + 1)
    let N := extDim n q
    let C_c' := davenportWeightBound n q C_c δ
    let δ₀ := davenportEta n q s δ
    ∃ (m : ℕ) (σ C_Q E_M : ℝ) (hm : 1 ≤ m), 0 < σ ∧ σ ≤ 1 / 2 ∧ 1 ≤ C_Q ∧ 0 ≤ E_M ∧
      ∀ (K : Type u) [Field K] [NumberField K]
        (S : Finset (Place K)), S.card ≤ s →
        ∀ (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) (M : ℝ),
          1 ≤ M →
          (∀ v, LinearIndependent K (L v)) →
          (∀ v ∉ S, L v = coordForms K n v) →
          (∀ v ∈ S, ∀ i, ∃ j, L v i j = 1) →
          (∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M) →
          (∀ v ∉ S, c v = 0) →
          (∑ v ∈ S, ∑ i : Fin n, c v i = 0) →
          ∀ (v₀ : Place K) (_ : v₀ ∈ S) (π : Equiv.Perm (Fin N)) (k_shift : Fin N → ℤ),
            ∑ a, k_shift a = 0 →
            let c' := shiftWeights (wedgeQWeights q c) v₀ π
              (fun a ↦ (k_shift a : ℝ) * davenportGrid n q δ)
            ∑ v ∈ S, ∑ a : Fin N, |c' v a| ≤ C_c' →
            ∀ (Q : Fin m → ℝ),
              (∀ h, 0 < Q h) →
              C_Q * ((q.factorial : ℝ) * M ^ q) ^ E_M ≤ Q ⟨0, hm⟩ →
              (∀ h h' : Fin m, (h' : ℕ) = h + 1 → (2 / σ) * Real.log (Q h) ≤ Real.log (Q h')) →
              (∀ h : Fin m,
                ∃ (M_hyp : Fin N → K), M_hyp ≠ 0 ∧
                  δ₀ * Real.log (Q h) ≤ Height.logHeight M_hyp / Module.finrank ℚ K ∧
                  ∃ (E' : Type u) (_ : Field E') (_ : NumberField E') (_ : Algebra K E')
                    (b' : Fin (N - 1) → Fin N → E'),
                    (∀ a, b' a ∈ liftSubmodule K E' (LinearMap.ker (dotForm M_hyp))) ∧
                    LinearIndependent E' b' ∧
                    ∀ a, twistedHeight (liftForms K E' (wedgeQNormForms q L))
                      (liftWeights K E' c') (Q h) (b' a) ≤ (Q h) ^ (-δ₀)) →
              False := by
  classical
  dsimp only
  set q := n - (p.1 + 1)
  set N := extDim n q
  set C_c' := davenportWeightBound n q C_c δ
  set δ₀ := davenportEta n q s δ
  have hq1 : 1 ≤ q := by omega
  have hqn : q < n := by omega
  have hN2 : 2 ≤ N := by
    dsimp only [N]
    rw [extDim_eq_choose]
    have hns : (n - 1) + 1 = n := by omega
    have hqs : (q - 1) + 1 = q := by omega
    rw [← hns, ← hqs, Nat.choose_succ_succ]
    have h1 : 1 ≤ (n - 1).choose (q - 1) := Nat.choose_pos (by omega)
    have h2 : 1 ≤ (n - 1).choose (q - 1).succ := by
      rw [Nat.succ_eq_add_one, hqs]
      exact Nat.choose_pos (by omega)
    omega
  have hCc' : 1 ≤ C_c' := one_le_davenportWeightBound n q C_c δ
  have hδ₀ : 0 < δ₀ := davenportEta_pos (by omega) (by omega) hδ
  obtain ⟨m, σ, C_Q, E_M, hm, hσ0, hσ1, hCQ1, hEM0, hno_lac⟩ :=
    not_exists_lacunary_hyperplanes_small_twistedHeight.{u} (n := N) (s := s) hN2 hCc' hδ₀
  refine ⟨m, σ, C_Q, E_M, hm, hσ0, hσ1, hCQ1, hEM0, ?_⟩
  intro K _ _ S hS_card L c M hM1 hL hLout hLnorm hLM hcout hcsum v₀ hv₀ π k_shift hk_sum
    hc'_abs Q hQ_pos hQ0_ge hQ_lac hreg
  let c' : Place K → Fin N → ℝ :=
    shiftWeights (wedgeQWeights q c) v₀ π (fun a ↦ (k_shift a : ℝ) * davenportGrid n q δ)
  let Lhat : Place K → Fin N → Fin N → K := wedgeQNormForms q L
  have hLhat_li : ∀ v, LinearIndependent K (Lhat v) := wedgeQNormForms_linearIndependent hL
  have hLhat_out : ∀ v ∉ S, Lhat v = coordForms K N v := fun _ hv ↦ wedgeQNormForms_out hLout hv
  have hc'_out : ∀ v ∉ S, c' v = 0 := fun _ hv ↦
    shiftWeights_out hv₀ (fun _ hu ↦ wedgeQWeights_out hcout hu) π _ hv
  have hr_sum : ∑ a : Fin N, (k_shift a : ℝ) * davenportGrid n q δ = 0 := by
    rw [← Finset.sum_mul, ← Int.cast_sum, hk_sum, Int.cast_zero, zero_mul]
  have hc'_sum : ∑ v ∈ S, ∑ a : Fin N, c' v a = 0 := by
    rw [sum_shiftWeights S _ hv₀ π hr_sum, sum_wedgeQWeights hq1, hcsum, mul_zero]
  -- Extract per-step data `(M_hyp, E', b')`.
  choose M_hyp hM_ne hM_ht E' instF instNF instAlg b' hb'_mem hb'_li hb'_small using hreg
  -- Form a common compositum `Ec` of all `E' h` over `K`.
  obtain ⟨Ec, _, _, _, _, ⟨ψ⟩⟩ := exists_compositum (K := K) (ι := Fin m) E'
  let S_Ec : Finset (Place Ec) := liftPlaces K S
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let A : Fin S.card → Fin N → Fin N → Ec := fun u i ↦ liftVec K Ec (Lhat (eS u).1 i)
  let L_Ec : Place Ec → Fin N → Fin N → Ec := liftForms K Ec Lhat
  let c_Ec : Place Ec → Fin N → ℝ := liftWeights K Ec c'
  let M_norm : ℝ := (q.factorial : ℝ) * M ^ q
  let M_Ec : Fin m → Fin N → Ec := fun h ↦ liftVec K Ec (M_hyp h)
  let b_Ec : Fin m → Fin (N - 1) → Fin N → Ec := fun h a j ↦ ψ h (b' h a j)
  have hMnorm1 : 1 ≤ M_norm := by
    dsimp only [M_norm]
    exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos q))
      (one_le_pow₀ hM1)
  have hcf_li (v : Place K) : LinearIndependent K (coordForms K N v) := by
    have heq : coordForms K N v = ⇑(Pi.basisFun K (Fin N)) := by
      ext i j; simp [coordForms_apply]
    rw [heq]; exact (Pi.basisFun K (Fin N)).linearIndependent
  have hlift_absH (x : Fin N → K) (hx : x ≠ 0) :
      Height.mulHeight (liftVec K Ec x) ^ ((1 : ℝ) / Module.finrank ℚ Ec) =
        twistedHeight (coordForms K N) 0 1 x := by
    rw [← twistedHeight_coordForms_zero (Q := 1)
      ((liftVec_eq_zero_iff (K := K) (E := Ec) x).not.mpr hx)]
    have hcf : liftForms K Ec (coordForms K N) = coordForms Ec N := by
      ext w i j; simp [liftForms_apply, coordForms_apply, Pi.single_apply, apply_ite]
    have hc0 : liftWeights K Ec (0 : Place K → Fin N → ℝ) = 0 := by
      ext w i; simp [liftWeights_apply]
    rw [← hcf, ← hc0]
    exact twistedHeight_lift (K := K) (E := Ec) (S := ∅) (L := coordForms K N) (c := 0) (Q := 1)
      hcf_li (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) zero_lt_one x
  have hlift_absLogH (x : Fin N → K) (hx : x ≠ 0) :
      Height.logHeight (liftVec K Ec x) / Module.finrank ℚ Ec =
        Height.logHeight x / Module.finrank ℚ K := by
    have h1 := hlift_absH x hx
    rw [twistedHeight_coordForms_zero (Q := 1) hx] at h1
    have h2 := congrArg Real.log h1
    simpa [Real.log_rpow (Height.mulHeight_pos _), ← Height.logHeight_eq_log_mulHeight,
      inv_mul_eq_div] using h2
  have hA_li (u : Fin S.card) : LinearIndependent Ec (A u) := by
    have hli := liftForms_linearIndependent (K := K) (E := Ec) (L := fun _ ↦ Lhat (eS u).1)
      (fun _ ↦ hLhat_li (eS u).1)
    have hv : Place Ec := Sum.inr (Classical.arbitrary (InfinitePlace Ec))
    have heq : A u = liftForms K Ec (fun _ ↦ Lhat (eS u).1) hv := by
      ext i j; simp [A, liftForms_apply, liftVec_apply]
    rw [heq]; exact hli hv
  have hA_one (u : Fin S.card) (i : Fin N) : ∃ j, A u i j = 1 :=
    let ⟨j, hj⟩ := wedgeQNormForms_exists_one hL (eS u).1 i
    ⟨j, by simp [A, Lhat, liftVec_apply, hj]⟩
  have hA_ht (u : Fin S.card) (i : Fin N) :
      Height.mulHeight (A u i) ^ ((1 : ℝ) / Module.finrank ℚ Ec) ≤ M_norm := by
    have hne : Lhat (eS u).1 i ≠ 0 := (hLhat_li (eS u).1).ne_zero i
    rw [hlift_absH (Lhat (eS u).1 i) hne]
    exact twistedHeight_wedgeQNormForms_row_le hL hLM (eS u).2 i
  have hL_in (w : Place Ec) (hw : w ∈ S_Ec) : ∃ u : Fin S.card, L_Ec w = A u := by
    refine ⟨eS.symm ⟨placeDown K w, mem_liftPlaces.mp hw⟩, ?_⟩
    ext i j
    simp [L_Ec, A, liftForms_apply, liftVec_apply]
  have hL_out (w : Place Ec) (hw : w ∉ S_Ec) : L_Ec w = coordForms Ec N w :=
    liftForms_out hLhat_out hw
  have hc_out (w : Place Ec) (hw : w ∉ S_Ec) : c_Ec w = 0 := liftWeights_out hc'_out hw
  have hc_sum : ∑ w ∈ S_Ec, ∑ a : Fin N, c_Ec w a = 0 := by
    rw [sum_liftWeights_eq S c', hc'_sum]
  have hc_abs : ∑ w ∈ S_Ec, ∑ a : Fin N, |c_Ec w a| ≤ C_c' := by
    have habs_eq (w : Place Ec) (a : Fin N) :
        |c_Ec w a| = liftWeights K Ec (fun v j ↦ |c' v j|) w a := by
      have hnn : (0 : ℝ) ≤ (localDeg K w : ℝ) / Module.finrank K Ec := by positivity
      simp only [c_Ec, liftWeights_apply, abs_mul, abs_of_nonneg hnn]
    simp_rw [habs_eq]
    rw [sum_liftWeights_eq S (fun v j ↦ |c' v j|)]
    exact hc'_abs
  have hMEc_ne (h : Fin m) : M_Ec h ≠ 0 :=
    (liftVec_eq_zero_iff (K := K) (E := Ec) (M_hyp h)).not.mpr (hM_ne h)
  have hbEc_li (h : Fin m) : LinearIndependent Ec (b_Ec h) := by
    let instAlgH : Algebra (E' h) Ec := (ψ h).toRingHom.toAlgebra
    let bspan : Module.Basis (Fin (N - 1)) (E' h)
        (Submodule.span (E' h) (Set.range (b' h))) := Module.Basis.span (hb'_li h)
    let blift := @liftBasis (E' h) Ec _ _ instAlgH N (N - 1) _ bspan
    have hli := blift.linearIndependent.map'
      (@liftSubmodule (E' h) Ec _ _ instAlgH N _).subtype (Submodule.ker_subtype _)
    have heq : (fun a ↦ ((blift a : @liftSubmodule (E' h) Ec _ _ instAlgH N _) : Fin N → Ec)) =
        b_Ec h := by
      ext a j
      rw [@liftBasis_coe (E' h) Ec _ _ instAlgH N (N - 1) _ bspan a,
        @liftVec_apply (E' h) Ec _ _ instAlgH N]
      simp only [bspan, b_Ec, Module.Basis.span_apply]
      rfl
    exact heq ▸ hli
  have hbEc_ker (h : Fin m) (a : Fin (N - 1)) : ∑ l, M_Ec h l * b_Ec h a l = 0 := by
    let H := LinearMap.ker (dotForm (M_hyp h))
    let bH := Module.finBasis K H
    let bE := liftBasis (E := E' h) bH
    have hmem : b' h a ∈ liftSubmodule K (E' h) H := hb'_mem h a
    have hrepr : (⟨b' h a, hmem⟩ : liftSubmodule K (E' h) H) =
        ∑ k, bE.repr ⟨b' h a, hmem⟩ k • bE k := (bE.sum_repr ⟨b' h a, hmem⟩).symm
    have hval : b' h a = ∑ k, bE.repr ⟨b' h a, hmem⟩ k • liftVec K (E' h) (bH k).1 := by
      have h1 := congrArg Subtype.val hrepr
      simp only [Submodule.coe_sum, SetLike.val_smul] at h1
      simpa only [bE, liftBasis_coe] using h1
    have hdotE : ∑ l, algebraMap K (E' h) (M_hyp h l) * b' h a l = 0 := by
      rw [hval]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hmul : ∑ l, algebraMap K (E' h) (M_hyp h l) *
            (bE.repr ⟨b' h a, hmem⟩ k * liftVec K (E' h) (bH k).1 l) =
          bE.repr ⟨b' h a, hmem⟩ k *
            algebraMap K (E' h) (∑ l, M_hyp h l * (bH k).1 l) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_mul, liftVec_apply]; ring
      rw [hmul]
      have hk0 : ∑ l, M_hyp h l * (bH k).1 l = 0 := by
        have hk : dotForm (M_hyp h) (bH k).1 = 0 := LinearMap.mem_ker.mp (bH k).2
        rw [dotForm_apply] at hk
        exact hk
      rw [hk0, map_zero, mul_zero]
    have hmap := congrArg (ψ h) hdotE
    rw [map_sum, map_zero] at hmap
    simpa only [map_mul, AlgHom.commutes, M_Ec, b_Ec, liftVec_apply] using hmap
  have hMEc_span (h : Fin m) (x : Fin N → Ec) (hx : ∑ l, M_Ec h l * x l = 0) :
      ∃ a : Fin (N - 1) → Ec, ∀ l, x l = ∑ j, a j * b_Ec h j l := by
    have hker_rank : Module.finrank Ec (LinearMap.ker (dotForm (M_Ec h))) = N - 1 := by
      have hsurj : LinearMap.range (dotForm (M_Ec h)) = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro r
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (hMEc_ne h)
        exact ⟨(r * (M_Ec h j₀)⁻¹) • Pi.single j₀ 1, by
          simp [dotForm_apply, dotProduct_single, inv_mul_cancel_right₀ hj₀]⟩
      have hrt := LinearMap.finrank_range_add_finrank_ker (dotForm (M_Ec h))
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrt
      omega
    have hle : Submodule.span Ec (Set.range (b_Ec h)) ≤ LinearMap.ker (dotForm (M_Ec h)) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      simpa [LinearMap.mem_ker, dotForm_apply, dotProduct] using hbEc_ker h a
    have hrank_sp : Module.finrank Ec (Submodule.span Ec (Set.range (b_Ec h))) = N - 1 := by
      rw [finrank_span_eq_card (hbEc_li h), Fintype.card_fin]
    have heq : Submodule.span Ec (Set.range (b_Ec h)) = LinearMap.ker (dotForm (M_Ec h)) :=
      Submodule.eq_of_le_of_finrank_eq hle (hrank_sp.trans hker_rank.symm)
    have hx_mem : x ∈ Submodule.span Ec (Set.range (b_Ec h)) := by
      rw [heq]
      simpa [LinearMap.mem_ker, dotForm_apply, dotProduct] using hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ec).mp hx_mem
    exact ⟨a, fun l ↦ by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (congrFun ha l).symm⟩
  have hMEc_ht (h : Fin m) :
      δ₀ * Real.log (Q h) ≤ Height.logHeight (M_Ec h) / Module.finrank ℚ Ec := by
    rw [hlift_absLogH (M_hyp h) (hM_ne h)]
    exact hM_ht h
  have hbEc_small (h : Fin m) (a : Fin (N - 1)) :
      b_Ec h a ≠ 0 ∧ twistedHeight L_Ec c_Ec (Q h) (b_Ec h a) ≤ (Q h) ^ (-δ₀) := by
    refine ⟨(hbEc_li h).ne_zero a, ?_⟩
    have hth : twistedHeight L_Ec c_Ec (Q h) (b_Ec h a) =
        twistedHeight (liftForms K (E' h) Lhat) (liftWeights K (E' h) c') (Q h) (b' h a) :=
      twistedHeight_algHom (ψ h) hLhat_li hLhat_out hc'_out (hQ_pos h) (b' h a)
    rw [hth]
    exact hb'_small h a
  exact hno_lac Ec S_Ec hS_card A L_Ec c_Ec M_norm hMnorm1 hA_li hA_one hA_ht hL_in hL_out
    hc_out hc_sum hc_abs Q hQ_pos hQ0_ge hQ_lac M_Ec hMEc_ne b_Ec hbEc_ker hMEc_span hMEc_ht
    hbEc_small

/-! ### Main Theorem: Quantitative Hyperplane Covering at Large Scales -/

/-- **Large-Scale Quantitative Twisted-Height Covering Theorem**: for any `n ≥ 2`, `s : ℕ`,
`C_c ≥ 1`, and `δ > 0`, there exist constants `t_lg : ℕ` (`1 ≤ t_lg`) and `C_lg, E_lg : ℝ`
(`2 ≤ C_lg`, `0 ≤ E_lg`) depending ONLY on `(n, s, C_c, δ)` such that for every number field `K`,
every finite set `S` of places with `S.card ≤ s`, every normalized invertible system `L` of row
height `≤ M` (`1 ≤ M`), and every zero-sum weight `c` supported on `S` with `∑ |c| ≤ C_c`, all
nonzero `x ∈ K^n` satisfying `twistedHeight L c Q x ≤ Q ^ (-δ)` at some `Q ≥ C_lg * M ^ E_lg`
are contained in at most `t_lg` nonzero `K`-hyperplanes. -/
theorem exists_hyperplanes_twisted_large.{u}
    {n s : ℕ} (hn : 2 ≤ n) {C_c δ : ℝ} (hCc : 1 ≤ C_c) (hδ : 0 < δ) :
    ∃ (t_lg : ℕ) (C_lg E_lg : ℝ), 1 ≤ t_lg ∧ 2 ≤ C_lg ∧ 0 ≤ E_lg ∧
      ∀ (K : Type u) [Field K] [NumberField K]
        (S : Finset (Place K)), S.card ≤ s →
        ∀ (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) (M : ℝ),
          1 ≤ M →
          (∀ v, LinearIndependent K (L v)) →
          (∀ v ∉ S, L v = coordForms K n v) →
          (∀ v ∈ S, ∀ i, ∃ j, L v i j = 1) →
          (∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M) →
          (∀ v ∉ S, c v = 0) →
          (∑ v ∈ S, ∑ i : Fin n, c v i = 0) →
          (∑ v ∈ S, ∑ i : Fin n, |c v i| ≤ C_c) →
          ∃ ℋ : Finset (Module.Dual K (Fin n → K)),
            ℋ.card ≤ t_lg ∧ (∀ φ ∈ ℋ, φ ≠ 0) ∧
            ∀ x : Fin n → K, x ≠ 0 →
              (∃ Q : ℝ, C_lg * M ^ E_lg ≤ Q ∧ twistedHeight L c Q x ≤ Q ^ (-δ)) →
              ∃ φ ∈ ℋ, φ x = 0 := by
  classical
  obtain ⟨C_sh, E_sh, hCsh1, hEsh0, hbucket_thm⟩ :=
    exists_davenport_shift_bucket.{u} (n := n) (s := s) hn hCc hδ
  have hlac_all : ∀ p : Fin (n - 1),
      ∃ (m : ℕ) (σ C_Q E_M : ℝ) (hm : 1 ≤ m), 0 < σ ∧ σ ≤ 1 / 2 ∧ 1 ≤ C_Q ∧ 0 ≤ E_M ∧
        ∀ (K : Type u) [Field K] [NumberField K]
          (S : Finset (Place K)), S.card ≤ s →
          ∀ (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) (M : ℝ),
            1 ≤ M →
            (∀ v, LinearIndependent K (L v)) →
            (∀ v ∉ S, L v = coordForms K n v) →
            (∀ v ∈ S, ∀ i, ∃ j, L v i j = 1) →
            (∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M) →
            (∀ v ∉ S, c v = 0) →
            (∑ v ∈ S, ∑ i : Fin n, c v i = 0) →
            ∀ (v₀ : Place K) (_ : v₀ ∈ S)
              (π : Equiv.Perm (Fin (extDim n (n - (p.1 + 1)))))
              (k_shift : Fin (extDim n (n - (p.1 + 1))) → ℤ),
              ∑ a, k_shift a = 0 →
              let c' := shiftWeights (wedgeQWeights (n - (p.1 + 1)) c) v₀ π
                (fun a ↦ (k_shift a : ℝ) * davenportGrid n (n - (p.1 + 1)) δ)
              ∑ v ∈ S, ∑ a : Fin (extDim n (n - (p.1 + 1))), |c' v a| ≤
                davenportWeightBound n (n - (p.1 + 1)) C_c δ →
              ∀ (Q : Fin m → ℝ),
                (∀ h, 0 < Q h) →
                C_Q * (((n - (p.1 + 1)).factorial : ℝ) * M ^ (n - (p.1 + 1))) ^ E_M ≤
                  Q ⟨0, hm⟩ →
                (∀ h h' : Fin m, (h' : ℕ) = h + 1 →
                  (2 / σ) * Real.log (Q h) ≤ Real.log (Q h')) →
                (∀ h : Fin m,
                  ∃ (M_hyp : Fin (extDim n (n - (p.1 + 1))) → K), M_hyp ≠ 0 ∧
                    davenportEta n (n - (p.1 + 1)) s δ * Real.log (Q h) ≤
                      Height.logHeight M_hyp / Module.finrank ℚ K ∧
                    ∃ (E' : Type u) (_ : Field E') (_ : NumberField E') (_ : Algebra K E')
                      (b' : Fin (extDim n (n - (p.1 + 1)) - 1) →
                        Fin (extDim n (n - (p.1 + 1))) → E'),
                      (∀ a, b' a ∈ liftSubmodule K E' (LinearMap.ker (dotForm M_hyp))) ∧
                      LinearIndependent E' b' ∧
                      ∀ a, twistedHeight (liftForms K E' (wedgeQNormForms (n - (p.1 + 1)) L))
                        (liftWeights K E' c') (Q h) (b' a) ≤
                        (Q h) ^ (-davenportEta n (n - (p.1 + 1)) s δ)) →
                False :=
    fun p ↦ not_exists_lacunary_regular_bucket.{u} (n := n) (s := s) hn hCc hδ p
  choose m_p σ_p C_Q_p E_M_p hm_p hσ0_p hσ1_p hCQ1_p hEM0_p hno_lac_p using hlac_all
  -- Threshold `(C_lg, E_lg)` covering `C_sh`, all `C_Q_p`, and the `deltaL` determinant bound.
  let C_det : ℝ := (2 * (n.factorial : ℝ) ^ (s + 1)) ^ (2 / ((n : ℝ) * δ))
  let E_det : ℝ := 2 * (s : ℝ) / δ
  let C_p (p : Fin (n - 1)) : ℝ :=
    C_Q_p p * ((n - (p.1 + 1)).factorial : ℝ) ^ E_M_p p
  let E_p (p : Fin (n - 1)) : ℝ := ((n - (p.1 + 1) : ℕ) : ℝ) * E_M_p p
  have hCp_nn (p : Fin (n - 1)) : 0 ≤ C_p p := by
    dsimp only [C_p]
    exact mul_nonneg (zero_le_one.trans (hCQ1_p p)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hEp_nn (p : Fin (n - 1)) : 0 ≤ E_p p :=
    mul_nonneg (Nat.cast_nonneg _) (hEM0_p p)
  have hCdet_nn : 0 ≤ C_det := by dsimp only [C_det]; positivity
  have hEdet_nn : 0 ≤ E_det := by dsimp only [E_det]; positivity
  let C_lg : ℝ := max (max 2 C_sh) (max C_det (∑ p : Fin (n - 1), C_p p))
  let E_lg : ℝ := max E_sh (max E_det (∑ p : Fin (n - 1), E_p p))
  have hClg2 : 2 ≤ C_lg := le_trans (le_max_left 2 C_sh) (le_max_left _ _)
  have hElg0 : 0 ≤ E_lg := le_trans hEsh0 (le_max_left _ _)
  -- Per-bucket hyperplane count for each `p`.
  let K_int (p : Fin (n - 1)) : ℕ :=
    Nat.ceil (Real.log (4 / σ_p p) / Real.log (1 + δ / (2 * C_c))) + 1
  let B_p (p : Fin (n - 1)) : ℕ :=
    let q := n - (p.1 + 1)
    let N := extDim n q
    let R_box := davenportBoxRadius n q C_c δ
    s * N.factorial * (2 * R_box + 1) ^ N * (2 ^ (N * s) + (m_p p - 1) * K_int p)
  let t_lg : ℕ := 1 + ∑ p : Fin (n - 1), B_p p
  refine ⟨t_lg, C_lg, E_lg, Nat.le_add_right 1 _, hClg2, hElg0, ?_⟩
  intro K _ _ S hS_card L c M hM1 hL hLout hLnorm hLM hcout hcsum hcabs
  let T₀ : ℝ := C_lg * M ^ E_lg
  have hT₀_ge2 : 2 ≤ T₀ := by
    have hMpow : 1 ≤ M ^ E_lg := Real.one_le_rpow hM1 hElg0
    dsimp only [T₀]; nlinarith
  have hT₀_gt1 : 1 < T₀ := by linarith
  have hT₀_ge_sh : C_sh * M ^ E_sh ≤ T₀ :=
    mul_le_mul (le_trans (le_max_right 2 C_sh) (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le hM1 (le_max_left _ _))
      (Real.rpow_nonneg (zero_le_one.trans hM1) _) (by linarith)
  have hT₀_ge_p (p : Fin (n - 1)) :
      C_Q_p p * (((n - (p.1 + 1)).factorial : ℝ) * M ^ (n - (p.1 + 1))) ^ E_M_p p ≤ T₀ := by
    have hsplit : C_Q_p p * (((n - (p.1 + 1)).factorial : ℝ) * M ^ (n - (p.1 + 1))) ^ E_M_p p =
        C_p p * M ^ E_p p := by
      dsimp only [C_p, E_p]
      rw [Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hM1) _),
        ← Real.rpow_natCast M, ← Real.rpow_mul (zero_le_one.trans hM1), mul_assoc]
    rw [hsplit]
    have hC_le : C_p p ≤ C_lg :=
      le_trans (Finset.single_le_sum (fun r _ ↦ hCp_nn r) (Finset.mem_univ p))
        (le_trans (le_max_right _ _) (le_max_right _ _))
    have hE_le : E_p p ≤ E_lg :=
      le_trans (Finset.single_le_sum (fun r _ ↦ hEp_nn r) (Finset.mem_univ p))
        (le_trans (le_max_right _ _) (le_max_right _ _))
    exact mul_le_mul hC_le (Real.rpow_le_rpow_of_exponent_le hM1 hE_le)
      (Real.rpow_nonneg (zero_le_one.trans hM1) _) (by linarith)
  have hdet_ge (R : ℝ) (hR : T₀ ≤ R) :
      (n.factorial : ℝ) * R ^ (-(n : ℝ) * δ / 2) < twistedSubspaceDet L c R ⊤ := by
    have hRpos : 0 < R := (zero_lt_one.trans hT₀_gt1).trans_le hR
    have hMpos : 0 < M := zero_lt_one.trans_le hM1
    rw [twistedSubspaceDet_top_of_sum_zero hL hLout hcout hcsum hRpos]
    have hdl := (deltaL_bounds (by omega : 1 ≤ n) hL hLout hLnorm hLM hM1).1
    have hbase1 : 1 ≤ (n.factorial : ℝ) * M ^ n :=
      one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos n)) (one_le_pow₀ hM1)
    have hdl_s : ((n.factorial : ℝ) * M ^ n) ^ (-(s : ℝ)) ≤
        deltaL (fun v ↦ Matrix.of (L v)) := by
      refine (Real.rpow_le_rpow_of_exponent_le hbase1 ?_).trans hdl
      exact neg_le_neg (Nat.cast_le.mpr hS_card)
    have hR_det : C_det * M ^ E_det ≤ R := by
      have h1 : C_det ≤ C_lg := le_trans (le_max_left _ _) (le_max_right _ _)
      have h2 : E_det ≤ E_lg := le_trans (le_max_left _ _) (le_max_right _ _)
      exact (mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hM1 h2)
        (Real.rpow_nonneg hMpos.le _) (by linarith)).trans hR
    have hpow_R : 2 * (n.factorial : ℝ) ^ (s + 1) * M ^ (n * s) ≤ R ^ ((n : ℝ) * δ / 2) := by
      have h1 := Real.rpow_le_rpow (mul_nonneg hCdet_nn (Real.rpow_nonneg hMpos.le _)) hR_det
        (show 0 ≤ (n : ℝ) * δ / 2 by positivity)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hδ0 : δ ≠ 0 := hδ.ne'
      have hCdet_pow : C_det ^ ((n : ℝ) * δ / 2) = 2 * (n.factorial : ℝ) ^ (s + 1) := by
        dsimp only [C_det]
        rw [← Real.rpow_mul (by positivity),
          show (2 / ((n : ℝ) * δ)) * ((n : ℝ) * δ / 2) = 1 by field_simp, Real.rpow_one]
      have hMdet_pow : (M ^ E_det) ^ ((n : ℝ) * δ / 2) = M ^ (n * s) := by
        dsimp only [E_det]
        rw [← Real.rpow_mul hMpos.le,
          show (2 * (s : ℝ) / δ) * ((n : ℝ) * δ / 2) = ((n * s : ℕ) : ℝ) by
            push_cast; field_simp,
          Real.rpow_natCast]
      rw [Real.mul_rpow hCdet_nn (Real.rpow_nonneg hMpos.le _), hCdet_pow, hMdet_pow] at h1
      exact h1
    have hlt_pow : (n.factorial : ℝ) * ((n.factorial : ℝ) * M ^ n) ^ s <
        R ^ ((n : ℝ) * δ / 2) := by
      have heq : (n.factorial : ℝ) * ((n.factorial : ℝ) * M ^ n) ^ s =
          (n.factorial : ℝ) ^ (s + 1) * M ^ (n * s) := by
        rw [mul_pow, ← pow_mul, pow_succ']; ring
      have hpos_rhs : 0 < (n.factorial : ℝ) ^ (s + 1) * M ^ (n * s) := by positivity
      linarith
    have hmul : (n.factorial : ℝ) * R ^ (-(n : ℝ) * δ / 2) <
        ((n.factorial : ℝ) * M ^ n) ^ (-(s : ℝ)) := by
      have h1 : ((n.factorial : ℝ) * M ^ n) ^ (-(s : ℝ)) =
          (((n.factorial : ℝ) * M ^ n) ^ s)⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
      have h2 : R ^ (-(n : ℝ) * δ / 2) = (R ^ ((n : ℝ) * δ / 2))⁻¹ := by
        rw [← Real.rpow_neg hRpos.le]; congr 1; ring
      rw [h1, h2, ← div_eq_mul_inv, inv_eq_one_div,
        div_lt_div_iff₀ (Real.rpow_pos_of_pos hRpos _) (by positivity), one_mul]
      exact hlt_pow
    exact hmul.trans_le hdl_s
  -- Build a covering finset `ℋ_p` of size `≤ B_p p` for each `p : Fin (n - 1)`.
  have hcov_p (p : Fin (n - 1)) :
      ∃ ℋ_p : Finset (Module.Dual K (Fin n → K)),
        ℋ_p.card ≤ B_p p ∧ (∀ φ ∈ ℋ_p, φ ≠ 0) ∧
        ∀ x : Fin n → K, x ≠ 0 →
          (∃ (Q : ℝ) (v₀ : Place K) (π : Equiv.Perm (Fin (extDim n (n - (p.1 + 1)))))
            (k_shift : Fin (extDim n (n - (p.1 + 1))) → ℤ)
            (V : Submodule K (Fin n → K))
            (H : Submodule K (Fin (extDim n (n - (p.1 + 1))) → K))
            (M_hyp : Fin (extDim n (n - (p.1 + 1))) → K),
            let q := n - (p.1 + 1)
            let N := extDim n q
            let c' := shiftWeights (wedgeQWeights q c) v₀ π
              (fun a ↦ (k_shift a : ℝ) * davenportGrid n q δ)
            T₀ ≤ Q ∧ twistedHeight L c Q x ≤ Q ^ (-δ) ∧
            v₀ ∈ S ∧ 2 ≤ N ∧
            (∀ a, |k_shift a| ≤ (davenportBoxRadius n q C_c δ : ℤ)) ∧
            ∑ a, k_shift a = 0 ∧
            ∑ v ∈ S, ∑ a : Fin N, |c' v a| ≤ davenportWeightBound n q C_c δ ∧
            Module.finrank K V = p.1 + 1 ∧ x ∈ V ∧
            (∀ u : Fin n → K, u ∈ V ↔
              ∀ (ω : Fin q → Fin n → K) (b : Fin q), ω b = u → extPlucker ω ∈ H) ∧
            M_hyp ≠ 0 ∧ H = LinearMap.ker (dotForm M_hyp) ∧
            (H = maxWeightSubspace (wedgeQNormForms q L) c' Q ∨
              (davenportEta n q s δ * Real.log Q ≤
                  Height.logHeight M_hyp / Module.finrank ℚ K ∧
                ∃ (E' : Type u) (_ : Field E') (_ : NumberField E') (_ : Algebra K E')
                  (b' : Fin (N - 1) → Fin N → E'),
                  (∀ a, b' a ∈ liftSubmodule K E' H) ∧
                  LinearIndependent E' b' ∧
                  ∀ a, twistedHeight (liftForms K E' (wedgeQNormForms q L))
                    (liftWeights K E' c') Q (b' a) ≤ Q ^ (-davenportEta n q s δ)))) →
          ∃ φ ∈ ℋ_p, φ x = 0 := by
    let q := n - (p.1 + 1)
    let N := extDim n q
    let R_box := davenportBoxRadius n q C_c δ
    let BoxK : Finset (Fin N → ℤ) :=
      Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-(R_box : ℤ)) (R_box : ℤ)
    let Buckets : Finset (Place K × Equiv.Perm (Fin N) × (Fin N → ℤ)) :=
      S ×ˢ ((Finset.univ : Finset (Equiv.Perm (Fin N))) ×ˢ BoxK)
    have hBuckets_card : Buckets.card ≤ s * N.factorial * (2 * R_box + 1) ^ N := by
      have hIcc : (Finset.Icc (-(R_box : ℤ)) (R_box : ℤ)).card = 2 * R_box + 1 := by
        rw [Int.card_Icc]; omega
      have hBox : BoxK.card = (2 * R_box + 1) ^ N := by
        rw [Fintype.card_piFinset]
        simp [hIcc]
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, hBox, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS_card)
    have hbucket_cov (β : Place K × Equiv.Perm (Fin N) × (Fin N → ℤ)) :
        ∃ ℋ_β : Finset (Module.Dual K (Fin n → K)),
          ℋ_β.card ≤ 2 ^ (N * s) + (m_p p - 1) * K_int p ∧
          (∀ φ ∈ ℋ_β, φ ≠ 0) ∧
          (β.1 ∈ S → ∑ a, β.2.2 a = 0 →
            let c' := shiftWeights (wedgeQWeights q c) β.1 β.2.1
              (fun a ↦ (β.2.2 a : ℝ) * davenportGrid n q δ)
            ∑ v ∈ S, ∑ a : Fin N, |c' v a| ≤ davenportWeightBound n q C_c δ →
            ∀ x : Fin n → K, x ≠ 0 →
              (∃ (Q : ℝ) (V : Submodule K (Fin n → K)) (H : Submodule K (Fin N → K))
                (M_hyp : Fin N → K),
                T₀ ≤ Q ∧ twistedHeight L c Q x ≤ Q ^ (-δ) ∧ 2 ≤ N ∧
                Module.finrank K V = p.1 + 1 ∧ x ∈ V ∧
                (∀ u : Fin n → K, u ∈ V ↔
                  ∀ (ω : Fin q → Fin n → K) (b : Fin q), ω b = u → extPlucker ω ∈ H) ∧
                M_hyp ≠ 0 ∧ H = LinearMap.ker (dotForm M_hyp) ∧
                (H = maxWeightSubspace (wedgeQNormForms q L) c' Q ∨
                  (davenportEta n q s δ * Real.log Q ≤
                      Height.logHeight M_hyp / Module.finrank ℚ K ∧
                    ∃ (E' : Type u) (_ : Field E') (_ : NumberField E') (_ : Algebra K E')
                      (b' : Fin (N - 1) → Fin N → E'),
                      (∀ a, b' a ∈ liftSubmodule K E' H) ∧
                      LinearIndependent E' b' ∧
                      ∀ a, twistedHeight (liftForms K E' (wedgeQNormForms q L))
                        (liftWeights K E' c') Q (b' a) ≤ Q ^ (-davenportEta n q s δ)))) →
              ∃ φ ∈ ℋ_β, φ x = 0) := by
      let v₀ := β.1
      let π := β.2.1
      let k_shift := β.2.2
      let c' := shiftWeights (wedgeQWeights q c) v₀ π
        (fun a ↦ (k_shift a : ℝ) * davenportGrid n q δ)
      by_cases hvalid : v₀ ∈ S ∧ ∑ a, k_shift a = 0 ∧
          ∑ v ∈ S, ∑ a : Fin N, |c' v a| ≤ davenportWeightBound n q C_c δ
      · rcases hvalid with ⟨hv₀, hk_sum, hc'_abs⟩
        have hLhat_li : ∀ v, LinearIndependent K (wedgeQNormForms q L v) :=
          wedgeQNormForms_linearIndependent hL
        have hc'_out : ∀ v ∉ S, c' v = 0 := fun _ hv ↦
          shiftWeights_out hv₀ (fun _ hu ↦ wedgeQWeights_out hcout hu) π _ hv
        -- Part A (Exceptional branch): at most `2 ^ (N * s)` hyperplanes.
        obtain ⟨T_wt, hT_card, hT_mem⟩ := ncard_range_weight_le hLhat_li hc'_out
        let P_exc : ℝ → Prop := fun t ↦
          ∃ (Q : ℝ) (V : Submodule K (Fin n → K)) (H : Submodule K (Fin N → K)),
            1 < Q ∧ Module.finrank K V = p.1 + 1 ∧
            (∀ u : Fin n → K, u ∈ V ↔
              ∀ (ω : Fin q → Fin n → K) (b : Fin q), ω b = u → extPlucker ω ∈ H) ∧
            H ≠ ⊥ ∧ H = maxWeightSubspace (wedgeQNormForms q L) c' Q ∧
            TauCeti.weight (dotForms (wedgeQNormForms q L)) c' H = t
        let T_exc := T_wt.filter P_exc
        have hchoose_exc (t : T_exc) :
            ∃ φ : Module.Dual K (Fin n → K), φ ≠ 0 ∧
              ∀ (Q : ℝ) (V : Submodule K (Fin n → K)) (H : Submodule K (Fin N → K)),
                1 < Q → Module.finrank K V = p.1 + 1 →
                (∀ u : Fin n → K, u ∈ V ↔
                  ∀ (ω : Fin q → Fin n → K) (b : Fin q), ω b = u → extPlucker ω ∈ H) →
                H ≠ ⊥ → H = maxWeightSubspace (wedgeQNormForms q L) c' Q →
                TauCeti.weight (dotForms (wedgeQNormForms q L)) c' H = t.1 →
                V ≤ LinearMap.ker φ := by
          obtain ⟨Q₁, V₁, H₁, hQ₁, hV₁_rk, hH₁_char, hH₁_ne, hH₁_eq, hwt₁⟩ :=
            (Finset.mem_filter.mp t.2).2
          have hV₁_ntop : V₁ ≠ ⊤ := by
            intro htop
            rw [htop, finrank_top, Module.finrank_fin_fun] at hV₁_rk
            omega
          obtain ⟨φ, hφne, hV₁_ker⟩ := exists_nonzero_dual_le_ker hV₁_ntop
          refine ⟨φ, hφne, fun Q V H hQ _ hH_char hH_ne hH_eq hwt ↦ ?_⟩
          have hH_same : H = H₁ := by
            rw [hH_eq, hH₁_eq]
            exact maxWeightSubspace_eq_of_weight_eq hLhat_li hc'_out hQ hQ₁
              (hH_eq ▸ hH_ne) (hH₁_eq ▸ hH₁_ne)
              (by rw [← hH_eq, ← hH₁_eq, hwt, hwt₁])
          have hV_same : V = V₁ := by
            ext u
            rw [hH_char u, hH₁_char u, hH_same]
          rwa [hV_same]
        choose φ_exc hφ_exc_ne hφ_exc_cov using hchoose_exc
        let ℋ_exc : Finset (Module.Dual K (Fin n → K)) := T_exc.attach.image φ_exc
        have hℋ_exc_card : ℋ_exc.card ≤ 2 ^ (N * s) := by
          calc ℋ_exc.card ≤ T_exc.attach.card := Finset.card_image_le
            _ = T_exc.card := Finset.card_attach
            _ ≤ T_wt.card := Finset.card_filter_le _ _
            _ ≤ 2 ^ (N * S.card) := hT_card
            _ ≤ 2 ^ (N * s) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left N hS_card)
        -- Part B (Regular branch): at most `(m_p p - 1) * K_int p` hyperplanes.
        let P_reg : ℝ → Prop := fun Q ↦
          ∃ (M_hyp : Fin N → K), M_hyp ≠ 0 ∧
            davenportEta n q s δ * Real.log Q ≤ Height.logHeight M_hyp / Module.finrank ℚ K ∧
            ∃ (E' : Type u) (_ : Field E') (_ : NumberField E') (_ : Algebra K E')
              (b' : Fin (N - 1) → Fin N → E'),
              (∀ a, b' a ∈ liftSubmodule K E' (LinearMap.ker (dotForm M_hyp))) ∧
              LinearIndependent E' b' ∧
              ∀ a, twistedHeight (liftForms K E' (wedgeQNormForms q L))
                (liftWeights K E' c') Q (b' a) ≤ Q ^ (-davenportEta n q s δ)
        have hΛ_ge1 : 1 ≤ 2 / σ_p p := by
          rw [one_le_div (hσ0_p p)]; linarith [hσ1_p p]
        have hm_eq : (m_p p - 1) + 1 = m_p p := Nat.sub_add_cancel (hm_p p)
        have hno_reg : ¬ ∃ Q : Fin ((m_p p - 1) + 1) → ℝ,
            (∀ h, T₀ ≤ Q h ∧ P_reg (Q h)) ∧
            (∀ h h' : Fin ((m_p p - 1) + 1), (h' : ℕ) = h + 1 →
              (2 / σ_p p) * Real.log (Q h) ≤ Real.log (Q h')) := by
          rintro ⟨Q_seq, hQP, hQlac⟩
          let Q' : Fin (m_p p) → ℝ := fun h ↦ Q_seq (Fin.cast hm_eq.symm h)
          have hQ'_pos (h : Fin (m_p p)) : 0 < Q' h :=
            (zero_lt_one.trans hT₀_gt1).trans_le (hQP _).1
          have hQ'0 : C_Q_p p * ((q.factorial : ℝ) * M ^ q) ^ E_M_p p ≤ Q' ⟨0, hm_p p⟩ :=
            (hT₀_ge_p p).trans (hQP _).1
          have hQ'_lac (h h' : Fin (m_p p)) (hh : (h' : ℕ) = h + 1) :
              (2 / σ_p p) * Real.log (Q' h) ≤ Real.log (Q' h') :=
            hQlac (Fin.cast hm_eq.symm h) (Fin.cast hm_eq.symm h') (by simpa using hh)
          exact hno_lac_p p K S hS_card L c M hM1 hL hLout hLnorm hLM hcout hcsum
            v₀ hv₀ π k_shift hk_sum hc'_abs Q' hQ'_pos hQ'0 hQ'_lac (fun h ↦ (hQP _).2)
        obtain ⟨k_int, a_int, hk_le, ha_ge, ha_cov⟩ :=
          exists_log_intervals_of_not_lacunary (m_p p - 1) hT₀_gt1 hΛ_ge1 hno_reg
        have hint_cov (j : Fin k_int) :
            ∃ ℋ_j : Finset (Module.Dual K (Fin n → K)),
              ℋ_j.card ≤ K_int p ∧ (∀ φ ∈ ℋ_j, φ ≠ 0) ∧
              ∀ x : Fin n → K, x ≠ 0 →
                (∃ Q : ℝ, a_int j ≤ Q ∧ Q ≤ (a_int j) ^ (4 / σ_p p) ∧
                  twistedHeight L c Q x ≤ Q ^ (-δ)) →
                ∃ φ ∈ ℋ_j, φ x = 0 := by
          have haj_gt1 : 1 < a_int j := hT₀_gt1.trans_le (ha_ge j)
          have h4σ_ge1 : 1 ≤ 4 / σ_p p := by
            rw [one_le_div (hσ0_p p)]; linarith [hσ1_p p]
          have hle_end : a_int j ≤ (a_int j) ^ (4 / σ_p p) := by
            calc a_int j = (a_int j) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (a_int j) ^ (4 / σ_p p) := Real.rpow_le_rpow_of_exponent_le haj_gt1.le h4σ_ge1
          have hlog_end : Real.log ((a_int j) ^ (4 / σ_p p)) ≤
              (4 / σ_p p) * Real.log (a_int j) := by
            rw [Real.log_rpow (zero_lt_one.trans haj_gt1)]
          exact exists_hyperplanes_twisted_log_interval (by omega : 1 ≤ n) hL hLout hcout hCc
            hcabs haj_gt1 hle_end h4σ_ge1 hlog_end hδ
            (fun R hR1 _ ↦ hdet_ge R ((ha_ge j).trans hR1))
        choose ℋ_j hℋ_j_card hℋ_j_ne hℋ_j_cov using hint_cov
        let ℋ_reg : Finset (Module.Dual K (Fin n → K)) := Finset.univ.biUnion ℋ_j
        have hℋ_reg_card : ℋ_reg.card ≤ (m_p p - 1) * K_int p := by
          calc ℋ_reg.card ≤ ∑ j : Fin k_int, (ℋ_j j).card := Finset.card_biUnion_le
            _ ≤ ∑ _j : Fin k_int, K_int p := Finset.sum_le_sum fun j _ ↦ hℋ_j_card j
            _ = k_int * K_int p := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
            _ ≤ (m_p p - 1) * K_int p := Nat.mul_le_mul_right _ hk_le
        refine ⟨ℋ_exc ∪ ℋ_reg, ?_, ?_, fun _ _ _ x hx0 hdata ↦ ?_⟩
        · exact (Finset.card_union_le _ _).trans (Nat.add_le_add hℋ_exc_card hℋ_reg_card)
        · intro φ hφ
          rcases Finset.mem_union.mp hφ with h1 | h2
          · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h1
            exact hφ_exc_ne t
          · obtain ⟨j, -, hφj⟩ := Finset.mem_biUnion.mp h2
            exact hℋ_j_ne j φ hφj
        · obtain ⟨Q, V, H, M_hyp, hQT₀, hxQ, hN2, hV_rk, hxV, hH_char, hM_ne, hH_ker, hdich⟩ :=
            hdata
          rcases hdich with hH_eq | ⟨hM_ht, E', instF, instNF, instAlg, b', hb'_mem, hb'_li, hb'_sm⟩
          · -- Exceptional branch
            have hH_ne : H ≠ ⊥ := by
              intro hbot
              have hsurj : LinearMap.range (dotForm M_hyp) = ⊤ := by
                rw [Submodule.eq_top_iff']
                intro r
                obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hM_ne
                exact ⟨(r * (M_hyp j₀)⁻¹) • Pi.single j₀ 1, by
                  simp [dotForm_apply, dotProduct_single, inv_mul_cancel_right₀ hj₀]⟩
              have hrt := LinearMap.finrank_range_add_finrank_ker (dotForm M_hyp)
              rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun, ← hH_ker, hbot,
                finrank_bot] at hrt
              omega
            have hQ1 : 1 < Q := hT₀_gt1.trans_le hQT₀
            set t := TauCeti.weight (dotForms (wedgeQNormForms q L)) c' H
            have ht : t ∈ T_exc := Finset.mem_filter.mpr
              ⟨hT_mem H, Q, V, H, hQ1, hV_rk, hH_char, hH_ne, hH_eq, rfl⟩
            refine ⟨φ_exc ⟨t, ht⟩, Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
            exact hφ_exc_cov ⟨t, ht⟩ Q V H hQ1 hV_rk hH_char hH_ne hH_eq rfl hxV
          · -- Regular branch
            have hPQ : P_reg Q :=
              ⟨M_hyp, hM_ne, hM_ht, E', instF, instNF, instAlg, b',
                fun a ↦ hH_ker ▸ hb'_mem a, hb'_li, hb'_sm⟩
            obtain ⟨j, hj1, hj2⟩ := ha_cov Q hQT₀ hPQ
            have hj2' : Q ≤ (a_int j) ^ (4 / σ_p p) := by
              have haj_pos : 0 < a_int j := (zero_lt_one.trans hT₀_gt1).trans_le (ha_ge j)
              have hQ_pos : 0 < Q := (zero_lt_one.trans hT₀_gt1).trans_le hQT₀
              have hlog_le : Real.log Q ≤ Real.log ((a_int j) ^ (4 / σ_p p)) := by
                rw [Real.log_rpow haj_pos]
                linarith [show 2 * (2 / σ_p p) * Real.log (a_int j) =
                  4 / σ_p p * Real.log (a_int j) by ring]
              exact (Real.log_le_log_iff hQ_pos (Real.rpow_pos_of_pos haj_pos _)).mp hlog_le
            obtain ⟨φ, hφj, hφx⟩ := hℋ_j_cov j x hx0 ⟨Q, hj1, hj2', hxQ⟩
            exact ⟨φ, Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hφj⟩), hφx⟩
      · refine ⟨∅, Nat.zero_le _, fun _ h ↦ (Finset.notMem_empty _ h).elim,
          fun hv₀ hk_sum hc'_abs ↦ (hvalid ⟨hv₀, hk_sum, hc'_abs⟩).elim⟩
    choose ℋ_β hℋ_β_card hℋ_β_ne hℋ_β_cov using hbucket_cov
    refine ⟨Buckets.biUnion ℋ_β, ?_, ?_, fun x hx0 hdata ↦ ?_⟩
    · calc (Buckets.biUnion ℋ_β).card
          ≤ ∑ β ∈ Buckets, (ℋ_β β).card := Finset.card_biUnion_le
        _ ≤ ∑ _β ∈ Buckets, (2 ^ (N * s) + (m_p p - 1) * K_int p) :=
            Finset.sum_le_sum fun β _ ↦ hℋ_β_card β
        _ = Buckets.card * (2 ^ (N * s) + (m_p p - 1) * K_int p) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ s * N.factorial * (2 * R_box + 1) ^ N * (2 ^ (N * s) + (m_p p - 1) * K_int p) :=
            Nat.mul_le_mul_right _ hBuckets_card
    · intro φ hφ
      obtain ⟨β, -, hφβ⟩ := Finset.mem_biUnion.mp hφ
      exact hℋ_β_ne β φ hφβ
    · obtain ⟨Q, v₀, π, k_shift, V, H, M_hyp, hQT₀, hxQ, hv₀, hN2, hk_abs, hk_sum, hc'_abs,
        hV_rk, hxV, hH_char, hM_ne, hH_ker, hdich⟩ := hdata
      let β : Place K × Equiv.Perm (Fin N) × (Fin N → ℤ) := (v₀, π, k_shift)
      have hβ_mem : β ∈ Buckets := by
        refine Finset.mem_product.mpr ⟨hv₀, Finset.mem_product.mpr ⟨Finset.mem_univ π, ?_⟩⟩
        rw [Fintype.mem_piFinset]
        intro a
        exact Finset.mem_Icc.mpr (abs_le.mp (hk_abs a))
      obtain ⟨φ, hφβ, hφx⟩ := hℋ_β_cov β hv₀ hk_sum hc'_abs x hx0
        ⟨Q, V, H, M_hyp, hQT₀, hxQ, hN2, hV_rk, hxV, hH_char, hM_ne, hH_ker, hdich⟩
      exact ⟨φ, Finset.mem_biUnion.mpr ⟨β, hβ_mem, hφβ⟩, hφx⟩
  choose ℋ_p hℋ_p_card hℋ_p_ne hℋ_p_cov using hcov_p
  refine ⟨Finset.univ.biUnion ℋ_p, ?_, ?_, fun x hx0 ⟨Q, hQT₀, hxQ⟩ ↦ ?_⟩
  · calc (Finset.univ.biUnion ℋ_p).card
        ≤ ∑ p : Fin (n - 1), (ℋ_p p).card := Finset.card_biUnion_le
      _ ≤ ∑ p : Fin (n - 1), B_p p := Finset.sum_le_sum fun p _ ↦ hℋ_p_card p
      _ ≤ t_lg := Nat.le_add_left _ 1
  · intro φ hφ
    obtain ⟨p, -, hφp⟩ := Finset.mem_biUnion.mp hφ
    exact hℋ_p_ne p φ hφp
  · obtain ⟨p, v₀, π, k_shift, V, H, M_hyp, hv₀, hN2, hk_abs, hk_sum, hc'_abs, hV_rk, hxV,
      hH_char, hM_ne, hH_ker, hdich⟩ :=
      hbucket_thm K S hS_card L c M Q hM1 (hT₀_ge_sh.trans hQT₀) hL hLout hLnorm hLM
        hcout hcsum hcabs x hx0 hxQ
    obtain ⟨φ, hφp, hφx⟩ := hℋ_p_cov p x hx0
      ⟨Q, v₀, π, k_shift, V, H, M_hyp, hQT₀, hxQ, hv₀, hN2, hk_abs, hk_sum, hc'_abs,
        hV_rk, hxV, hH_char, hM_ne, hH_ker, hdich⟩
    exact ⟨φ, Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hφp⟩, hφx⟩

end NumberField

end
