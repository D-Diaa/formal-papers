module

public import PaperLib.Probability.SpinGlassConformalKPZ.PSpinIBP
import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedDefect
import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedIBP

/-!
# Monomial GG Defect Bound for Generalized Extended Perturbed Mixed $p$-Spin

Proves `integral_pspinExtTermMean_eq`, `pspinExtGG_monomial_eq`, and
`abs_ghirlandaGuerraDefect_pspinExt_monomial_le` for the generalized extended perturbed
mixed $p$-spin model `pspinExtWeight`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal InnerProductSpace

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

section PSpinDefect

lemma integral_pspinExtTermMean_eq {N : ℕ} (hN : 1 ≤ N) (m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) (p : Fin N) :
    (∫ q, pspinExtTermMean N m K β_eff w F₀ u p q ∂pspinExtXZMeasure N m K) =
      pertScale N * pertWeight p.1 * u p *
        (1 - ∫ Q, (Q (0, 1) : ℝ) ^ (p.1 + 1)
          ∂(pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u : Measure OverlapArray)) := by
  let ψ1 : (Fin 1 → (Fin (N + m) → Bool)) → ℝ := fun _ ↦ 1
  have hibp := pspinExtIBP_z hN m K (n := 1) le_rfl β_eff w hw0 hw1 F₀ u p ψ1
  let eqv1 : (Fin 1 → (Fin (N + m) → Bool)) ≃ (Fin (N + m) → Bool) :=
    ⟨fun τ ↦ τ 0, fun σ _ ↦ σ,
      fun τ ↦ funext fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
  have hLHS :
      (∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
        ∑ τ : Fin 1 → (Fin (N + m) → Bool),
          (∏ i : Fin 1, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψ1 τ * pertTermField p q.2 (pertExtSpinRestr (τ ⟨0, Nat.zero_lt_one⟩))
        ∂pspinExtXZMeasure N m K) =
        ∫ q, pspinExtTermMean N m K β_eff w F₀ u p q ∂pspinExtXZMeasure N m K := by
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only
    rw [Fintype.sum_equiv eqv1 _ (fun σ ↦
        pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
          pertTermField p q.2 (pertExtSpinRestr σ))
      fun τ ↦ by dsimp only [ψ1, eqv1]; rw [Fin.prod_univ_one, mul_one]; rfl]
    rfl
  let Φ2 : (Fin 2 × Fin 2 → Set.Icc (-1 : ℝ) 1) → ℝ :=
    fun B ↦ (B (0, 1) : ℝ) ^ (p.1 + 1)
  have hΦ2c : Continuous Φ2 :=
    (continuous_subtype_val.comp (continuous_apply (0, 1))).pow (p.1 + 1)
  have hΦ2b : ∀ B, |Φ2 B| ≤ 1 := fun B ↦ by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (B (0, 1)).2)
  have hov2 := integral_pspinExtOverlapLawAt_principal
    hN m K β_eff w hw0 hw1 F₀ u 2 hΦ2c.measurable ⟨1, hΦ2b⟩
  let eqv2 :
      (Fin 2 → (Fin (N + m) → Bool)) ≃ ((Fin (N + m) → Bool) × (Fin (N + m) → Bool)) :=
    ⟨fun τ ↦ (τ 0, τ 1), fun s ↦ Fin.cons s.1 (fun _ ↦ s.2),
      fun τ ↦ funext fun i ↦ by fin_cases i <;> rfl,
      fun s ↦ by ext <;> simp⟩
  have hRHS_pt (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
      (∑ τ : Fin 1 → (Fin (N + m) → Bool),
        (∏ i : Fin 1, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
          ψ1 τ * ((∑ i : Fin 1,
              (siteOverlap Finset.univ
                (isingSpin ∘ pertExtSpinRestr (τ ⟨0, Nat.zero_lt_one⟩))
                (isingSpin ∘ pertExtSpinRestr (τ i))) ^ (p.1 + 1)) -
            ((1 : ℕ) : ℝ) * ∑ σ' : Fin (N + m) → Bool,
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                (siteOverlap Finset.univ
                  (isingSpin ∘ pertExtSpinRestr (τ ⟨0, Nat.zero_lt_one⟩))
                  (isingSpin ∘ pertExtSpinRestr σ')) ^ (p.1 + 1))) =
        1 - ∑ τ : Fin 2 → (Fin (N + m) → Bool),
          (∏ i : Fin 2, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ 0))
              (isingSpin ∘ pertExtSpinRestr (τ 1))) ^ (p.1 + 1) := by
    rw [Fintype.sum_equiv eqv1 _ (fun σ ↦
        pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
          (1 - ∑ σ' : Fin (N + m) → Bool,
            pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
              (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr σ)
                (isingSpin ∘ pertExtSpinRestr σ')) ^ (p.1 + 1)))
      fun τ ↦ by
        dsimp only [ψ1, eqv1]
        rw [Fin.prod_univ_one, Fin.sum_univ_one]
        simp [siteOverlap_ising_self hN]]
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_pspinExtWeight _ _ hw0 hw1]
    congr 1
    symm
    rw [Fintype.sum_equiv eqv2 _ (fun s : (Fin (N + m) → Bool) × (Fin (N + m) → Bool) ↦
        pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 s.1 *
          (pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 s.2 *
            (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr s.1)
              (isingSpin ∘ pertExtSpinRestr s.2)) ^ (p.1 + 1)))
      fun τ ↦ by simp [eqv2, Fin.prod_univ_two, mul_assoc], Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ ↦ by dsimp only; rw [← Finset.mul_sum]
  have hRHS_int :
      (∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
        (1 - ∑ τ : Fin 2 → (Fin (N + m) → Bool),
          (∏ i : Fin 2, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ 0))
              (isingSpin ∘ pertExtSpinRestr (τ 1))) ^ (p.1 + 1))
        ∂pspinExtXZMeasure N m K) =
        1 - ∫ Q, (Q (0, 1) : ℝ) ^ (p.1 + 1)
          ∂(pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u : Measure OverlapArray) := by
    have hcont2 : Continuous
        (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
          ∑ τ : Fin 2 → (Fin (N + m) → Bool),
            (∏ i : Fin 2, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ 0))
                (isingSpin ∘ pertExtSpinRestr (τ 1))) ^ (p.1 + 1)) :=
      continuous_finsetSum Finset.univ fun τ _ ↦
        (continuous_finsetProd Finset.univ fun i _ ↦
          continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ (pertScale N) u (τ i)).mul
          continuous_const
    have hint2 : Integrable
        (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
          ∑ τ : Fin 2 → (Fin (N + m) → Bool),
            (∏ i : Fin 2, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ 0))
                (isingSpin ∘ pertExtSpinRestr (τ 1))) ^ (p.1 + 1))
        (pspinExtXZMeasure N m K) := by
      refine Integrable.of_bound hcont2.aestronglyMeasurable 1 (.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs]
      calc |∑ τ : Fin 2 → (Fin (N + m) → Bool), _|
          ≤ ∑ τ : Fin 2 → (Fin (N + m) → Bool),
              (∏ i : Fin 2,
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
                |(siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ 0))
                  (isingSpin ∘ pertExtSpinRestr (τ 1))) ^ (p.1 + 1)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            exact Finset.sum_congr rfl fun τ _ ↦ by
              rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
                pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)]
        _ ≤ ∑ τ : Fin 2 → (Fin (N + m) → Bool),
              ∏ i : Fin 2,
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i) := by
            refine Finset.sum_le_sum fun τ _ ↦ mul_le_of_le_one_right
              (Finset.prod_nonneg fun i _ ↦ pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _) ?_
            rw [abs_pow]
            exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (siteOverlap_ising_mem_Icc _ _))
        _ = 1 := by
            rw [← Fintype.sum_pow (fun σ ↦
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) 2]
            simp [sum_pspinExtWeight _ _ hw0 hw1]
    rw [integral_sub (integrable_const 1) hint2, integral_const, probReal_univ, one_smul]
    congr 1
    have hov2' : (∫ Q, (Q (0, 1) : ℝ) ^ (p.1 + 1)
          ∂(pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u : Measure OverlapArray)) =
        ∫ Q, Φ2 (overlapPrincipal 2 Q)
          ∂(pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u : Measure OverlapArray) := by
      congr 1; ext Q; simp [Φ2, overlapPrincipal_apply]
    rw [hov2', hov2]
  rw [← hLHS, hibp]
  congr 1
  calc (∫ q, _ ∂pspinExtXZMeasure N m K) = ∫ q, _ ∂pspinExtXZMeasure N m K :=
        integral_congr_ae (.of_forall hRHS_pt)
    _ = _ := hRHS_int

lemma pspinExtGG_monomial_eq {N : ℕ} (hN : 1 ≤ N) (m K : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (β_eff : ℕ → ℝ) {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (u : Fin N → ℝ) (p : Fin N)
    {Ψ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ}
    (hΨm : Measurable Ψ) (hΨb : ∃ M : ℝ, ∀ B, |Ψ B| ≤ M) :
    let ψτ : (Fin n → (Fin (N + m) → Bool)) → ℝ := fun τ ↦
      Ψ (fun idx ↦ ⟨siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ idx.1))
        (isingSpin ∘ pertExtSpinRestr (τ idx.2)), siteOverlap_ising_mem_Icc _ _⟩)
    let E1 : ℝ := ∫ q, pspinExtTermMean N m K β_eff w F₀ u p q ∂pspinExtXZMeasure N m K
    pertScale N * pertWeight p.1 * u p * (n : ℝ) *
        ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
          (fun x ↦ (x : ℝ) ^ (p.1 + 1)) =
      ∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * (E1 - pertTermField p q.2 (pertExtSpinRestr (τ ⟨0, hn⟩)))
        ∂pspinExtXZMeasure N m K := by
  intro ψτ E1
  obtain ⟨M, hM⟩ := hΨb
  have hibp_n := pspinExtIBP_z hN m K hn β_eff w hw0 hw1 F₀ u p ψτ
  let μ : Measure OverlapArray :=
    (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u : Measure OverlapArray)
  have hE1 := integral_pspinExtTermMean_eq hN m K β_eff w hw0 hw1 F₀ u p
  have hΨ_eval :
      (∫ Q, Ψ (overlapPrincipal n Q) ∂μ) =
        ∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
          ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              ψτ τ ∂pspinExtXZMeasure N m K :=
    integral_pspinExtOverlapLawAt_principal hN m K β_eff w hw0 hw1 F₀ u n hΨm ⟨M, hM⟩
  let Φn : (Fin (n + 1) × Fin (n + 1) → Set.Icc (-1 : ℝ) 1) → ℝ := fun B ↦
    Ψ (fun idx ↦ B (⟨idx.1.1, Nat.lt_succ_of_lt idx.1.2⟩,
        ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩)) *
      (B (⟨0, Nat.zero_lt_succ n⟩, ⟨n, Nat.lt_succ_self n⟩) : ℝ) ^ (p.1 + 1)
  have hΦn_m : Measurable Φn := by
    have h1 : Measurable (fun B : Fin (n + 1) × Fin (n + 1) → Set.Icc (-1 : ℝ) 1 ↦
        Ψ (fun idx ↦ B (⟨idx.1.1, Nat.lt_succ_of_lt idx.1.2⟩,
          ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩))) :=
      hΨm.comp (continuous_pi fun idx ↦ continuous_apply
        ((⟨idx.1.1, Nat.lt_succ_of_lt idx.1.2⟩, ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩) :
          Fin (n + 1) × Fin (n + 1))).measurable
    have h2 : Measurable (fun B : Fin (n + 1) × Fin (n + 1) → Set.Icc (-1 : ℝ) 1 ↦
        (B (⟨0, Nat.zero_lt_succ n⟩, ⟨n, Nat.lt_succ_self n⟩) : ℝ) ^ (p.1 + 1)) :=
      ((continuous_subtype_val.comp (continuous_apply
        ((⟨0, Nat.zero_lt_succ n⟩, ⟨n, Nat.lt_succ_self n⟩) :
          Fin (n + 1) × Fin (n + 1)))).pow (p.1 + 1)).measurable
    exact h1.mul h2
  have hΦn_b : ∀ B, |Φn B| ≤ max M 0 := fun B ↦ by
    dsimp only [Φn]
    rw [abs_mul, abs_pow]
    exact (mul_le_mul ((hM _).trans (le_max_left M 0))
      (pow_le_one₀ (abs_nonneg _) (abs_le.mpr (B _).2))
      (by positivity) (le_max_right M 0)).trans_eq (mul_one _)
  have hcov_n :=
    integral_pspinExtOverlapLawAt_principal hN m K β_eff w hw0 hw1 F₀ u (n + 1) hΦn_m
      ⟨max M 0, hΦn_b⟩
  have hQn_eval :
      (∫ Q, Ψ (overlapPrincipal n Q) * (Q (0, n) : ℝ) ^ (p.1 + 1) ∂μ) =
        ∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
          ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              ψτ τ * ∑ σ' : Fin (N + m) → Bool,
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                  (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
                    (isingSpin ∘ pertExtSpinRestr σ')) ^ (p.1 + 1)
          ∂pspinExtXZMeasure N m K := by
    have hcomp :
        (fun Q : OverlapArray ↦ Ψ (overlapPrincipal n Q) * (Q (0, n) : ℝ) ^ (p.1 + 1)) =
        fun Q ↦ Φn (overlapPrincipal (n + 1) Q) := by
      ext Q; dsimp only [Φn]; simp only [overlapPrincipal_apply]
      congr 1; congr 1; ext idx; simp [overlapPrincipal_apply]
    rw [hcomp, hcov_n]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    let eqv_n : (Fin (n + 1) → (Fin (N + m) → Bool)) ≃
        ((Fin n → (Fin (N + m) → Bool)) × (Fin (N + m) → Bool)) :=
      ⟨fun τ' ↦ (fun i ↦ τ' i.castSucc, τ' (Fin.last n)),
        fun s ↦ Fin.snoc s.1 s.2,
        fun τ' ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i,
        fun s ↦ by ext i <;> simp⟩
    have hsum_eq :
        (∑ τ' : Fin (n + 1) → (Fin (N + m) → Bool),
          (∏ i : Fin (n + 1),
            pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ' i)) *
            Φn fun idx ↦ ⟨siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ' idx.1))
              (isingSpin ∘ pertExtSpinRestr (τ' idx.2)), siteOverlap_ising_mem_Icc _ _⟩) =
          ∑ s : (Fin n → (Fin (N + m) → Bool)) × (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (s.1 i)) *
              ψτ s.1 * (pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 s.2 *
                (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (s.1 ⟨0, hn⟩))
                  (isingSpin ∘ pertExtSpinRestr s.2)) ^ (p.1 + 1)) := by
      refine Fintype.sum_equiv eqv_n _ _ fun τ' ↦ ?_
      dsimp only [eqv_n, Equiv.coe_fn_mk, Φn, ψτ]
      rw [Fin.prod_univ_castSucc]
      have h0eq : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) =
          (⟨0, hn⟩ : Fin n).castSucc := rfl
      have hneq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
      have hidx (i : Fin n) :
          (⟨(i : ℕ), Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = i.castSucc := rfl
      rw [h0eq, hneq]
      simp_rw [hidx]
      ring
    dsimp only
    rw [hsum_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ ↦ by dsimp only; rw [← Finset.mul_sum]
  have hQℓ_eval (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico 1 n) :
      (∫ Q, Ψ (overlapPrincipal n Q) * (Q (0, ℓ) : ℝ) ^ (p.1 + 1) ∂μ) =
        ∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
          ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              ψτ τ * (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
                (isingSpin ∘
                  pertExtSpinRestr (τ ⟨ℓ, (Finset.mem_Ico.mp hℓ).2⟩))) ^ (p.1 + 1)
          ∂pspinExtXZMeasure N m K := by
    have hℓ_lt : ℓ < n := (Finset.mem_Ico.mp hℓ).2
    let Φℓ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ := fun B ↦
      Ψ B * (B (⟨0, hn⟩, ⟨ℓ, hℓ_lt⟩) : ℝ) ^ (p.1 + 1)
    have hΦℓ_m : Measurable Φℓ :=
      hΨm.mul (((continuous_subtype_val.comp (continuous_apply _)).pow (p.1 + 1)).measurable)
    have hΦℓ_b : ∀ B, |Φℓ B| ≤ max M 0 := fun B ↦ by
      dsimp only [Φℓ]
      rw [abs_mul, abs_pow]
      exact (mul_le_mul ((hM _).trans (le_max_left M 0))
        (pow_le_one₀ (abs_nonneg _) (abs_le.mpr (B _).2))
        (by positivity) (le_max_right M 0)).trans_eq (mul_one _)
    have hcomp :
        (fun Q : OverlapArray ↦ Ψ (overlapPrincipal n Q) * (Q (0, ℓ) : ℝ) ^ (p.1 + 1)) =
        fun Q ↦ Φℓ (overlapPrincipal n Q) := by
      ext Q; dsimp only [Φℓ]; simp only [overlapPrincipal_apply]
    rw [hcomp,
      integral_pspinExtOverlapLawAt_principal hN m K β_eff w hw0 hw1 F₀ u n hΦℓ_m
        ⟨max M 0, hΦℓ_b⟩]
    refine integral_congr_ae (.of_forall fun q ↦ Finset.sum_congr rfl fun τ _ ↦ by
      dsimp only [Φℓ, ψτ]; ring)
  have hint_fn (f : (Fin n → (Fin (N + m) → Bool)) → ℝ) (hf : ∃ C, ∀ τ, |f τ| ≤ C) :
      Integrable (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            f τ) (pspinExtXZMeasure N m K) := by
    obtain ⟨C, hC⟩ := hf
    have hcont : Continuous
        (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
          ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              f τ) :=
      continuous_finsetSum Finset.univ fun τ _ ↦
        (continuous_finsetProd Finset.univ fun i _ ↦
          continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ (pertScale N) u (τ i)).mul
          continuous_const
    refine Integrable.of_bound hcont.aestronglyMeasurable (max C 0) (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |∑ τ, _|
        ≤ ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              |f τ| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun τ _ ↦ by
            rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
              pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)]
      _ ≤ ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              max C 0 :=
          Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left
            ((hC τ).trans (le_max_left _ _))
            (Finset.prod_nonneg fun i _ ↦ pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)
      _ = max C 0 := by
          rw [← Finset.sum_mul, ← Fintype.sum_pow (fun σ ↦
            pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) n]
          simp [sum_pspinExtWeight _ _ hw0 hw1]
  have hint_ψ : Integrable
      (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ) (pspinExtXZMeasure N m K) :=
    hint_fn ψτ ⟨M, fun τ ↦ hM _⟩
  have hint_ℓ (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico 1 n) :
      Integrable (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
              (isingSpin ∘
                pertExtSpinRestr (τ ⟨ℓ, (Finset.mem_Ico.mp hℓ).2⟩))) ^ (p.1 + 1))
        (pspinExtXZMeasure N m K) := by
    have heq : (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
              (isingSpin ∘
                pertExtSpinRestr (τ ⟨ℓ, (Finset.mem_Ico.mp hℓ).2⟩))) ^ (p.1 + 1)) =
        fun q ↦ ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            (ψτ τ * (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
              (isingSpin ∘
                pertExtSpinRestr (τ ⟨ℓ, (Finset.mem_Ico.mp hℓ).2⟩))) ^ (p.1 + 1)) := by
      ext q; exact Finset.sum_congr rfl fun τ _ ↦ mul_assoc _ _ _
    rw [heq]
    exact hint_fn _ ⟨max M 0, fun τ ↦ by
      rw [abs_mul, abs_pow]
      exact (mul_le_mul ((hM _).trans (le_max_left M 0)) (pow_le_one₀ (abs_nonneg _)
        (abs_le.mpr (siteOverlap_ising_mem_Icc _ _))) (by positivity)
        (le_max_right M 0)).trans_eq (mul_one _)⟩
  have hint_n_term :
      Integrable (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * ∑ σ' : Fin (N + m) → Bool,
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
                  (isingSpin ∘ pertExtSpinRestr σ')) ^ (p.1 + 1))
        (pspinExtXZMeasure N m K) := by
    have hcont : Continuous
        (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
          ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              ψτ τ * ∑ σ' : Fin (N + m) → Bool,
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                  (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
                    (isingSpin ∘ pertExtSpinRestr σ')) ^ (p.1 + 1)) :=
      continuous_finsetSum Finset.univ fun τ _ ↦
        ((continuous_finsetProd Finset.univ fun i _ ↦
          continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ (pertScale N) u (τ i)).mul
          continuous_const).mul (continuous_finsetSum Finset.univ fun σ' _ ↦
            (continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ (pertScale N) u σ').mul
              continuous_const)
    refine Integrable.of_bound hcont.aestronglyMeasurable (max M 0) (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    have hinner (τ : Fin n → (Fin (N + m) → Bool)) :
        |∑ σ' : Fin (N + m) → Bool,
          pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
            (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
              (isingSpin ∘ pertExtSpinRestr σ')) ^ (p.1 + 1)| ≤ 1 := by
      calc |∑ σ' : Fin (N + m) → Bool, _|
          ≤ ∑ σ' : Fin (N + m) → Bool,
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                |(siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
                  (isingSpin ∘ pertExtSpinRestr σ')) ^ (p.1 + 1)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            exact Finset.sum_congr rfl fun σ' _ ↦ by
              rw [abs_mul, abs_of_nonneg (pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)]
        _ ≤ ∑ σ' : Fin (N + m) → Bool,
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' := by
            refine Finset.sum_le_sum fun σ' _ ↦ mul_le_of_le_one_right
              (pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _) ?_
            rw [abs_pow]
            exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (siteOverlap_ising_mem_Icc _ _))
        _ = 1 := sum_pspinExtWeight _ _ hw0 hw1 _ _ _ _ _
    calc |∑ τ, _|
        ≤ ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              (|ψτ τ| * 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
          rw [mul_assoc, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
            pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦
            pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hinner τ) (abs_nonneg _)
      _ ≤ ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              max M 0 :=
          Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left
            (by rw [mul_one]; exact (hM _).trans (le_max_left _ _))
            (Finset.prod_nonneg fun i _ ↦ pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)
      _ = max M 0 := by
          rw [← Finset.sum_mul, ← Fintype.sum_pow (fun σ ↦
            pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) n]
          simp [sum_pspinExtWeight _ _ hw0 hw1]
  have hRHS_ibp :
      (∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * ((∑ i : Fin n,
                (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
                  (isingSpin ∘ pertExtSpinRestr (τ i))) ^ (p.1 + 1)) -
              (n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                  (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
                    (isingSpin ∘ pertExtSpinRestr σ')) ^ (p.1 + 1))
        ∂pspinExtXZMeasure N m K) =
        (∫ Q, Ψ (overlapPrincipal n Q) ∂μ) +
          (∑ ℓ ∈ Finset.Ico 1 n,
            ∫ Q, Ψ (overlapPrincipal n Q) * (Q (0, ℓ) : ℝ) ^ (p.1 + 1) ∂μ) -
          (n : ℝ) * ∫ Q, Ψ (overlapPrincipal n Q) * (Q (0, n) : ℝ) ^ (p.1 + 1) ∂μ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    have hsum_i (τ : Fin (k + 1) → (Fin (N + m) → Bool)) :
        (∑ i : Fin (k + 1),
          (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, Nat.succ_pos k⟩))
            (isingSpin ∘ pertExtSpinRestr (τ i))) ^ (p.1 + 1)) =
          1 + ∑ j : Fin k,
            (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, Nat.succ_pos k⟩))
              (isingSpin ∘ pertExtSpinRestr (τ j.succ))) ^ (p.1 + 1) := by
      rw [Fin.sum_univ_succ]
      congr 1
      have h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0, siteOverlap_ising_self hN, one_pow]
    have hpt_split (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
        (∑ τ : Fin (k + 1) → (Fin (N + m) → Bool),
          (∏ i : Fin (k + 1),
            pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * ((∑ i : Fin (k + 1), (siteOverlap Finset.univ
                (isingSpin ∘ pertExtSpinRestr (τ ⟨0, Nat.succ_pos k⟩))
                (isingSpin ∘ pertExtSpinRestr (τ i))) ^ (p.1 + 1)) -
              ((k + 1 : ℕ) : ℝ) * ∑ σ' : Fin (N + m) → Bool,
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                  (siteOverlap Finset.univ
                    (isingSpin ∘ pertExtSpinRestr (τ ⟨0, Nat.succ_pos k⟩))
                    (isingSpin ∘ pertExtSpinRestr σ')) ^ (p.1 + 1))) =
          (∑ τ : Fin (k + 1) → (Fin (N + m) → Bool),
            (∏ i : Fin (k + 1),
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) * ψτ τ) +
          (∑ j : Fin k, ∑ τ : Fin (k + 1) → (Fin (N + m) → Bool),
            (∏ i : Fin (k + 1),
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) * ψτ τ *
              (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, Nat.succ_pos k⟩))
                (isingSpin ∘ pertExtSpinRestr (τ j.succ))) ^ (p.1 + 1)) -
          ((k + 1 : ℕ) : ℝ) * ∑ τ : Fin (k + 1) → (Fin (N + m) → Bool),
            (∏ i : Fin (k + 1),
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) * ψτ τ *
              ∑ σ' : Fin (N + m) → Bool,
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                  (siteOverlap Finset.univ
                    (isingSpin ∘ pertExtSpinRestr (τ ⟨0, Nat.succ_pos k⟩))
                    (isingSpin ∘ pertExtSpinRestr σ')) ^ (p.1 + 1) := by
      simp_rw [hsum_i, mul_sub, mul_add, mul_one, Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      refine congrArg₂ (fun a b : ℝ ↦ a - b) (congrArg₂ (fun a b : ℝ ↦ a + b) rfl ?_) ?_
      · rw [Finset.sum_comm]
      · exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ' _ ↦ by ring
    have hint_j (j : Fin k) :
        Integrable (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
          ∑ τ : Fin (k + 1) → (Fin (N + m) → Bool),
            (∏ i : Fin (k + 1),
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) * ψτ τ *
              (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, Nat.succ_pos k⟩))
                (isingSpin ∘ pertExtSpinRestr (τ j.succ))) ^ (p.1 + 1))
          (pspinExtXZMeasure N m K) :=
      hint_ℓ (j.1 + 1) (Finset.mem_Ico.mpr ⟨Nat.succ_pos j.1, Nat.succ_lt_succ j.2⟩)
    rw [integral_congr_ae (.of_forall hpt_split)]
    have hint1 : Integrable
        (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
          (∑ τ : Fin k.succ → (Fin (N + m) → Bool),
            (∏ i : Fin k.succ,
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) * ψτ τ) +
          (∑ j : Fin k, ∑ τ : Fin k.succ → (Fin (N + m) → Bool),
            (∏ i : Fin k.succ,
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) * ψτ τ *
              (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, Nat.succ_pos k⟩))
                (isingSpin ∘ pertExtSpinRestr (τ j.succ))) ^ (p.1 + 1)))
        (pspinExtXZMeasure N m K) :=
      hint_ψ.add (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j)
    have hint2 : Integrable
        (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
          ((k + 1 : ℕ) : ℝ) * ∑ τ : Fin k.succ → (Fin (N + m) → Bool),
            (∏ i : Fin k.succ,
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) * ψτ τ *
              ∑ σ' : Fin (N + m) → Bool,
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                  (siteOverlap Finset.univ
                    (isingSpin ∘ pertExtSpinRestr (τ ⟨0, Nat.succ_pos k⟩))
                    (isingSpin ∘ pertExtSpinRestr σ')) ^ (p.1 + 1))
        (pspinExtXZMeasure N m K) :=
      hint_n_term.const_mul ((k + 1 : ℕ) : ℝ)
    rw [integral_sub hint1 hint2,
      integral_add hint_ψ (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j),
      integral_finsetSum Finset.univ fun j _ ↦ hint_j j,
      integral_const_mul, ← hΨ_eval, ← hQn_eval]
    congr 1
    congr 1
    have hIco_eq :
        (∑ ℓ ∈ Finset.Ico 1 k.succ,
          ∫ Q, Ψ (overlapPrincipal k.succ Q) * (Q (0, ℓ) : ℝ) ^ (p.1 + 1) ∂μ) =
        ∑ j : Fin k,
          ∫ Q, Ψ (overlapPrincipal k.succ Q) * (Q (0, j.1 + 1) : ℝ) ^ (p.1 + 1) ∂μ := by
      rw [← Finset.sum_Ico_add' (f := fun ℓ ↦
          ∫ Q, Ψ (overlapPrincipal k.succ Q) * (Q (0, ℓ) : ℝ) ^ (p.1 + 1) ∂μ) 0 k 1]
      refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_Ico.mp hx).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext_iff.mp h)
        (fun j _ ↦ ⟨j.1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, j.2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hIco_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (hQℓ_eval (j.1 + 1)
      (Finset.mem_Ico.mpr ⟨Nat.succ_pos j.1, Nat.succ_lt_succ j.2⟩)).symm
  have hcomb :
      (∫ Q, Ψ (overlapPrincipal n Q) ∂μ) * E1 -
        ∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
          ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              ψτ τ * pertTermField p q.2 (pertExtSpinRestr (τ ⟨0, hn⟩))
          ∂pspinExtXZMeasure N m K =
        pertScale N * pertWeight p.1 * u p * (n : ℝ) *
          ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
            (fun x ↦ (x : ℝ) ^ (p.1 + 1)) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    dsimp only [E1]
    rw [hibp_n, hRHS_ibp, hE1]
    dsimp only [μ]
    rw [ghirlandaGuerraDefect_def]
    field_simp [hn0]
    ring
  have hint_prod_E1 :
      Integrable (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * E1) (pspinExtXZMeasure N m K) := by
    have heq : (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * E1) =
        fun q ↦ (∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ) * E1 := by
      ext q; rw [Finset.sum_mul]
    rw [heq]
    exact hint_ψ.mul_const E1
  have hint_prod_X :
      Integrable (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψτ τ * pertTermField p q.2 (pertExtSpinRestr (τ ⟨0, hn⟩)))
        (pspinExtXZMeasure N m K) := by
    let B (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) : ℝ :=
      (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ * ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|
    have hB_int : Integrable B (pspinExtXZMeasure N m K) := by
      have hz_mem (α : Fin (p.1 + 1) → Fin N) :
          Integrable (fun z : PertSpinIdx N N → ℝ ↦ |z ⟨p, α⟩|)
            (pertCouplingMeasure N N) :=
        (measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) ⟨p, α⟩
          ).integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
      exact (integrable_finsetSum Finset.univ fun α _ ↦
        (hz_mem α).comp_snd (canonMeasureK (N + m) K)).const_mul _
    have hcont : Continuous
        (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
          ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              ψτ τ * pertTermField p q.2 (pertExtSpinRestr (τ ⟨0, hn⟩))) :=
      continuous_finsetSum Finset.univ fun τ _ ↦
        ((continuous_finsetProd Finset.univ fun i _ ↦
          continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ (pertScale N) u (τ i)).mul
          continuous_const).mul
          ((continuous_pertTermField p (pertExtSpinRestr (τ ⟨0, hn⟩))).comp continuous_snd)
    refine (hB_int.const_mul (max M 0)).mono' hcont.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    have hX (σ : Fin (N + m) → Bool) : |pertTermField p q.2 (pertExtSpinRestr σ)| ≤ B q := by
      rw [pertTermField_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [abs_mul, Finset.abs_prod]
      simp [abs_isingSpin]
    rw [Real.norm_eq_abs]
    calc |∑ τ, _|
        ≤ ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              (max M 0 * B q) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
          rw [mul_assoc, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
            pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦
            pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)
          rw [abs_mul]
          exact mul_le_mul ((hM _).trans (le_max_left _ _)) (hX _) (abs_nonneg _)
            (le_max_right M 0)
      _ = max M 0 * B q := by
          rw [← Finset.sum_mul, ← Fintype.sum_pow (fun σ ↦
            pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) n]
          simp [sum_pspinExtWeight _ _ hw0 hw1]
  rw [← hcomb, hΨ_eval, ← integral_mul_const E1 _]
  have hL_eq : (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
      (∑ τ : Fin n → (Fin (N + m) → Bool),
        (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
          ψτ τ) * E1) =
      fun q ↦ ∑ τ : Fin n → (Fin (N + m) → Bool),
        (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
          ψτ τ * E1 := funext fun _ ↦ Finset.sum_mul _ _ _
  rw [hL_eq, ← integral_sub hint_prod_E1 hint_prod_X]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  dsimp only
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ by ring

lemma abs_ghirlandaGuerraDefect_pspinExt_monomial_le {N : ℕ} (hN : 1 ≤ N) (m K : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (β_eff : ℕ → ℝ) {A : Type*} [Fintype A]
    (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    {u : Fin N → ℝ} (p : Fin N) (hu : 0 < u p)
    {Ψ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ}
    (hΨm : Measurable Ψ) {M : ℝ} (hM : ∀ B, |Ψ B| ≤ M) (hM0 : 0 ≤ M) :
    pertScale N * pertWeight p.1 * u p * (n : ℝ) *
        |ghirlandaGuerraDefect n (pspinExtOverlapLawAt N m K β_eff w hw0 hw1 F₀ u) Ψ
          (fun x ↦ (x : ℝ) ^ (p.1 + 1))| ≤
      M * ((∫ q, Real.sqrt (pspinExtTermVar N m K β_eff w F₀ u p q)
            ∂pspinExtXZMeasure N m K) +
        ∫ q, |pspinExtTermMean N m K β_eff w F₀ u p q -
          ∫ q', pspinExtTermMean N m K β_eff w F₀ u p q' ∂pspinExtXZMeasure N m K|
          ∂pspinExtXZMeasure N m K) := by
  have hgg := pspinExtGG_monomial_eq hN m K hn β_eff w hw0 hw1 F₀ u p hΨm ⟨M, hM⟩
  set E1 : ℝ := ∫ q', pspinExtTermMean N m K β_eff w F₀ u p q' ∂pspinExtXZMeasure N m K
  have hcoef_nn : 0 ≤ pertScale N * pertWeight p.1 * u p * (n : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.1)) hu.le)
      (Nat.cast_nonneg n)
  rw [← abs_of_nonneg hcoef_nn, ← abs_mul, hgg]
  let B (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) : ℝ :=
    (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ * ∑ α : Fin (p.1 + 1) → Fin N, |q.2 ⟨p, α⟩|
  have hB_int : Integrable B (pspinExtXZMeasure N m K) := by
    have hz_mem (α : Fin (p.1 + 1) → Fin N) :
        Integrable (fun z : PertSpinIdx N N → ℝ ↦ |z ⟨p, α⟩|)
          (pertCouplingMeasure N N) :=
      (measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) ⟨p, α⟩
        ).integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    exact (integrable_finsetSum Finset.univ fun α _ ↦
      (hz_mem α).comp_snd (canonMeasureK (N + m) K)).const_mul _
  have hX_bdd (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ))
      (σ : Fin (N + m) → Bool) :
      |pertTermField p q.2 (pertExtSpinRestr σ)| ≤ B q := by
    rw [pertTermField_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [abs_mul, Finset.abs_prod]
    simp [abs_isingSpin]
  have hvar_cont : Continuous (fun q ↦ Real.sqrt (pspinExtTermVar N m K β_eff w F₀ u p q)) :=
    (continuous_finsetSum Finset.univ fun σ _ ↦
      (continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ (pertScale N) u σ).mul
        ((((continuous_pertTermField p (pertExtSpinRestr σ)).comp continuous_snd).sub
          (continuous_pspinExtTermMean N m K β_eff w hw0 hw1 F₀ u p)).pow 2)).sqrt
  have hvar_le (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
      ∑ σ : Fin (N + m) → Bool,
          pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
            |pertTermField p q.2 (pertExtSpinRestr σ) -
              pspinExtTermMean N m K β_eff w F₀ u p q| ≤
        Real.sqrt (pspinExtTermVar N m K β_eff w F₀ u p q) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun σ : Fin (N + m) → Bool ↦
        Real.sqrt (pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ))
      (fun σ : Fin (N + m) → Bool ↦
        Real.sqrt (pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) *
          |pertTermField p q.2 (pertExtSpinRestr σ) -
            pspinExtTermMean N m K β_eff w F₀ u p q|)
    have h1 : (∑ σ : Fin (N + m) → Bool,
        Real.sqrt (pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) ^ 2) = 1 := by
      simp_rw [Real.sq_sqrt (pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _),
        sum_pspinExtWeight _ _ hw0 hw1]
    have h2 : (∑ σ : Fin (N + m) → Bool,
        (Real.sqrt (pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) *
          |pertTermField p q.2 (pertExtSpinRestr σ) -
            pspinExtTermMean N m K β_eff w F₀ u p q|) ^ 2) =
        pspinExtTermVar N m K β_eff w F₀ u p q := by
      rw [pspinExtTermVar_def]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _), sq_abs]
    have hL : (∑ σ : Fin (N + m) → Bool,
        Real.sqrt (pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) *
          (Real.sqrt (pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) *
            |pertTermField p q.2 (pertExtSpinRestr σ) -
              pspinExtTermMean N m K β_eff w F₀ u p q|)) =
        ∑ σ : Fin (N + m) → Bool,
          pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
            |pertTermField p q.2 (pertExtSpinRestr σ) -
              pspinExtTermMean N m K β_eff w F₀ u p q| := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)]
    rw [hL, h1, one_mul, h2] at hcs
    exact Real.le_sqrt_of_sq_le hcs
  have hvar_int :
      Integrable (fun q ↦ Real.sqrt (pspinExtTermVar N m K β_eff w F₀ u p q))
        (pspinExtXZMeasure N m K) := by
    refine ((hB_int.add (integrable_pspinExtTermMean N m K β_eff w hw0 hw1 F₀ u p).abs)).mono'
      hvar_cont.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    have hpt_le (σ : Fin (N + m) → Bool) :
        |pertTermField p q.2 (pertExtSpinRestr σ) -
            pspinExtTermMean N m K β_eff w F₀ u p q| ≤
          B q + |pspinExtTermMean N m K β_eff w F₀ u p q| :=
      (abs_sub _ _).trans (add_le_add (hX_bdd q σ) le_rfl)
    have hsq_le :
        pspinExtTermVar N m K β_eff w F₀ u p q ≤
          (B q + |pspinExtTermMean N m K β_eff w F₀ u p q|) ^ 2 := by
      calc pspinExtTermVar N m K β_eff w F₀ u p q
          = ∑ σ : Fin (N + m) → Bool,
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
                |pertTermField p q.2 (pertExtSpinRestr σ) -
                  pspinExtTermMean N m K β_eff w F₀ u p q| ^ 2 := by
            refine Finset.sum_congr rfl fun σ _ ↦ by rw [sq_abs]
        _ ≤ ∑ σ : Fin (N + m) → Bool,
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
                (B q + |pspinExtTermMean N m K β_eff w F₀ u p q|) ^ 2 :=
            Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hpt_le σ) 2)
              (pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)
        _ = (B q + |pspinExtTermMean N m K β_eff w F₀ u p q|) ^ 2 := by
            rw [← Finset.sum_mul, sum_pspinExtWeight _ _ hw0 hw1, one_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _) |> fun h0 ↦
      mul_nonneg h0 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (abs_nonneg _), hsq_le⟩
  have hfluc_int :
      Integrable (fun q ↦ |pspinExtTermMean N m K β_eff w F₀ u p q - E1|)
        (pspinExtXZMeasure N m K) :=
    ((integrable_pspinExtTermMean N m K β_eff w hw0 hw1 F₀ u p).sub (integrable_const E1)).abs
  have hsum_marginal (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ))
      (g : (Fin (N + m) → Bool) → ℝ) :
      (∑ τ : Fin n → (Fin (N + m) → Bool),
        (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
          g (τ ⟨0, hn⟩)) =
        ∑ σ : Fin (N + m) → Bool,
          pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ * g σ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    let eqv :
        (Fin (k + 1) → (Fin (N + m) → Bool)) ≃
          ((Fin (N + m) → Bool) × (Fin k → (Fin (N + m) → Bool))) :=
      ⟨fun τ ↦ (τ 0, Fin.tail τ), fun s ↦ Fin.cons s.1 s.2,
        fun τ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i,
        fun s ↦ by ext <;> simp⟩
    rw [Fintype.sum_equiv eqv _
        (fun s : (Fin (N + m) → Bool) × (Fin k → (Fin (N + m) → Bool)) ↦
          (pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 s.1 *
            ∏ j : Fin k, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (s.2 j)) *
            g s.1)
      fun τ ↦ by dsimp only [eqv]; rw [Fin.prod_univ_succ]; rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have h1 : (∑ τ' : Fin k → (Fin (N + m) → Bool),
        pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
          (∏ j : Fin k, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ' j)) *
          g σ) =
        pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ * g σ *
          ∑ τ' : Fin k → (Fin (N + m) → Bool),
            ∏ j : Fin k,
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ' j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ' _ ↦ by ring
    have hpow1 : ∑ τ' : Fin k → (Fin (N + m) → Bool),
        ∏ j : Fin k,
          pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ' j) = 1 := by
      rw [← Fintype.sum_pow (fun σ' ↦
        pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ') k]
      simp [sum_pspinExtWeight _ _ hw0 hw1]
    rw [h1, hpow1, mul_one]
  have hpt (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
      |∑ τ : Fin n → (Fin (N + m) → Bool),
        (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
          Ψ (fun idx ↦
              ⟨siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ idx.1))
                (isingSpin ∘ pertExtSpinRestr (τ idx.2)), siteOverlap_ising_mem_Icc _ _⟩) *
            (E1 - pertTermField p q.2 (pertExtSpinRestr (τ ⟨0, hn⟩)))| ≤
        M * (Real.sqrt (pspinExtTermVar N m K β_eff w F₀ u p q) +
          |pspinExtTermMean N m K β_eff w F₀ u p q - E1|) := by
    calc |∑ τ, _|
        ≤ ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              (M * |E1 - pertTermField p q.2 (pertExtSpinRestr (τ ⟨0, hn⟩))|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
          rw [mul_assoc, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
            pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦
            pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
      _ = M * ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              |pertTermField p q.2 (pertExtSpinRestr (τ ⟨0, hn⟩)) - E1| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ by rw [abs_sub_comm]; ring
      _ = M * ∑ σ : Fin (N + m) → Bool,
            pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
              |pertTermField p q.2 (pertExtSpinRestr σ) - E1| := by
          rw [hsum_marginal q (fun σ ↦ |pertTermField p q.2 (pertExtSpinRestr σ) - E1|)]
      _ ≤ M * ∑ σ : Fin (N + m) → Bool,
            pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
              (|pertTermField p q.2 (pertExtSpinRestr σ) -
                  pspinExtTermMean N m K β_eff w F₀ u p q| +
                |pspinExtTermMean N m K β_eff w F₀ u p q - E1|) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦
            mul_le_mul_of_nonneg_left (abs_sub_le _ _ _)
              (pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)) hM0
      _ = M * ((∑ σ : Fin (N + m) → Bool,
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
                |pertTermField p q.2 (pertExtSpinRestr σ) -
                  pspinExtTermMean N m K β_eff w F₀ u p q|) +
            |pspinExtTermMean N m K β_eff w F₀ u p q - E1|) := by
          congr 1
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            sum_pspinExtWeight _ _ hw0 hw1, one_mul]
      _ ≤ M * (Real.sqrt (pspinExtTermVar N m K β_eff w F₀ u p q) +
            |pspinExtTermMean N m K β_eff w F₀ u p q - E1|) :=
          mul_le_mul_of_nonneg_left (add_le_add (hvar_le q) le_rfl) hM0
  have hint_lhs :
      Integrable (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            Ψ (fun idx ↦
                ⟨siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ idx.1))
                  (isingSpin ∘ pertExtSpinRestr (τ idx.2)), siteOverlap_ising_mem_Icc _ _⟩) *
              (E1 - pertTermField p q.2 (pertExtSpinRestr (τ ⟨0, hn⟩))))
        (pspinExtXZMeasure N m K) :=
    ((hvar_int.add hfluc_int).const_mul M).mono'
      ((continuous_finsetSum Finset.univ fun τ _ ↦
        ((continuous_finsetProd Finset.univ fun i _ ↦
          continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ (pertScale N) u (τ i)).mul
          continuous_const).mul
          (continuous_const.sub
            ((continuous_pertTermField p (pertExtSpinRestr (τ ⟨0, hn⟩))).comp
              continuous_snd))).aestronglyMeasurable)
      (.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hpt q)
  have hnorm_le :
      |∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            Ψ (fun idx ↦
                ⟨siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ idx.1))
                  (isingSpin ∘ pertExtSpinRestr (τ idx.2)), siteOverlap_ising_mem_Icc _ _⟩) *
              (E1 - pertTermField p q.2 (pertExtSpinRestr (τ ⟨0, hn⟩)))
        ∂pspinExtXZMeasure N m K| ≤
        ∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
          |∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              Ψ (fun idx ↦
                  ⟨siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ idx.1))
                    (isingSpin ∘ pertExtSpinRestr (τ idx.2)), siteOverlap_ising_mem_Icc _ _⟩) *
                (E1 - pertTermField p q.2 (pertExtSpinRestr (τ ⟨0, hn⟩)))|
          ∂pspinExtXZMeasure N m K := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            Ψ (fun idx ↦
                ⟨siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ idx.1))
                  (isingSpin ∘ pertExtSpinRestr (τ idx.2)), siteOverlap_ising_mem_Icc _ _⟩) *
              (E1 - pertTermField p q.2 (pertExtSpinRestr (τ ⟨0, hn⟩))))
  calc |∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
          ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              Ψ (fun idx ↦
                  ⟨siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ idx.1))
                    (isingSpin ∘ pertExtSpinRestr (τ idx.2)), siteOverlap_ising_mem_Icc _ _⟩) *
                (E1 - pertTermField p q.2 (pertExtSpinRestr (τ ⟨0, hn⟩)))
          ∂pspinExtXZMeasure N m K|
      ≤ ∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
          |∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              Ψ (fun idx ↦
                  ⟨siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ idx.1))
                    (isingSpin ∘ pertExtSpinRestr (τ idx.2)), siteOverlap_ising_mem_Icc _ _⟩) *
                (E1 - pertTermField p q.2 (pertExtSpinRestr (τ ⟨0, hn⟩)))|
          ∂pspinExtXZMeasure N m K := hnorm_le
    _ ≤ ∫ q, M * (Real.sqrt (pspinExtTermVar N m K β_eff w F₀ u p q) +
          |pspinExtTermMean N m K β_eff w F₀ u p q - E1|)
          ∂pspinExtXZMeasure N m K :=
        integral_mono hint_lhs.abs ((hvar_int.add hfluc_int).const_mul M) hpt
    _ = M * ((∫ q, Real.sqrt (pspinExtTermVar N m K β_eff w F₀ u p q)
            ∂pspinExtXZMeasure N m K) +
          ∫ q, |pspinExtTermMean N m K β_eff w F₀ u p q - E1|
            ∂pspinExtXZMeasure N m K) := by
        rw [integral_const_mul, integral_add hvar_int hfluc_int]

end PSpinDefect

end ProbabilityTheory
