module

public import PaperLib.Probability.SpinGlassConformalKPZ.PSpinModel
import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedIBP
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian IBP and Monomial GG Defect Bound for Generalized Extended Perturbed Mixed $p$-Spin

Proves Gaussian integration by parts in `z` (`pspinExtIBP_z`) and the quenched variance +
fluctuation defect bound (`abs_ghirlandaGuerraDefect_pspinExt_monomial_le`) for the generalized
extended perturbed mixed $p$-spin model `pspinExtWeight` parameterized by `(A, w, F₀)`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal InnerProductSpace

namespace ProbabilityTheory

section PSpinIBP

lemma pspinPertHamiltonian_update_eq {N P : ℕ} (s : ℝ) (u : Fin P → ℝ)
    (z : PertSpinIdx N P → ℝ) (p : Fin P) (α : Fin (p.1 + 1) → Fin N) (x : ℝ)
    (σ : Fin N → Bool) :
    pertHamiltonian s u (Function.update z ⟨p, α⟩ x) σ =
      pertHamiltonian s u (Function.update z ⟨p, α⟩ 0) σ +
        (s * pertWeight p.1 * u p * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
          ∏ j : Fin (p.1 + 1), isingSpin (σ (α j))) * x := by
  let z0 : PertSpinIdx N P → ℝ := Function.update z ⟨p, α⟩ 0
  have hterm_ne (q : Fin P) (hq : q ≠ p) :
      pertTermField q (Function.update z ⟨p, α⟩ x) σ = pertTermField q z0 σ := by
    simp only [pertTermField_def]
    congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hne : (⟨q, β⟩ : PertSpinIdx N P) ≠ ⟨p, α⟩ :=
      fun h ↦ hq (congrArg Sigma.fst h)
    simp [z0, Function.update_of_ne hne]
  have hterm_p :
      pertTermField p (Function.update z ⟨p, α⟩ x) σ =
        pertTermField p z0 σ +
          (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
            (x * ∏ j : Fin (p.1 + 1), isingSpin (σ (α j))) := by
    simp only [pertTermField_def]
    have hsub (β : Fin (p.1 + 1) → Fin N) :
        Function.update z ⟨p, α⟩ x ⟨p, β⟩ *
            (∏ j : Fin (p.1 + 1), isingSpin (σ (β j))) -
          z0 ⟨p, β⟩ * (∏ j : Fin (p.1 + 1), isingSpin (σ (β j))) =
          if β = α then x * ∏ j : Fin (p.1 + 1), isingSpin (σ (α j)) else 0 := by
      by_cases hba : β = α
      · subst hba; simp [z0]
      · have hne : (⟨p, β⟩ : PertSpinIdx N P) ≠ ⟨p, α⟩ := by
          intro h; apply hba; cases h; rfl
        simp [z0, hba]
    have hdiff :
        (∑ β : Fin (p.1 + 1) → Fin N,
          Function.update z ⟨p, α⟩ x ⟨p, β⟩ *
            ∏ j : Fin (p.1 + 1), isingSpin (σ (β j))) -
        (∑ β : Fin (p.1 + 1) → Fin N,
          z0 ⟨p, β⟩ * ∏ j : Fin (p.1 + 1), isingSpin (σ (β j))) =
        x * ∏ j : Fin (p.1 + 1), isingSpin (σ (α j)) := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hsub]
      simp
    rw [eq_add_of_sub_eq hdiff]
    ring
  rw [pertHamiltonian_def, pertHamiltonian_def]
  have hsum_diff :
      (∑ q : Fin P, pertWeight q.1 * u q * pertTermField q (Function.update z ⟨p, α⟩ x) σ) -
      (∑ q : Fin P, pertWeight q.1 * u q * pertTermField q z0 σ) =
        pertWeight p.1 * u p *
          ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
            (x * ∏ j : Fin (p.1 + 1), isingSpin (σ (α j)))) := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single p (fun q _ hqp ↦ by rw [hterm_ne q hqp, sub_self])
      (fun hm ↦ absurd (Finset.mem_univ p) hm)]
    rw [hterm_p]
    ring
  have heq :
      (∑ q : Fin P, pertWeight q.1 * u q * pertTermField q (Function.update z ⟨p, α⟩ x) σ) =
        (∑ q : Fin P, pertWeight q.1 * u q * pertTermField q z0 σ) +
          pertWeight p.1 * u p *
            ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
              (x * ∏ j : Fin (p.1 + 1), isingSpin (σ (α j)))) := by linarith
  rw [heq]
  ring

private lemma hasDerivAt_pspinExtWeight_update {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (s : ℝ) (u : Fin N → ℝ)
    (gx : IdxK (N + m) K → ℝ) (z : PertSpinIdx N N → ℝ)
    (p : Fin N) (α : Fin (p.1 + 1) → Fin N) (σ : Fin (N + m) → Bool) (x : ℝ) :
    let a : (Fin (N + m) → Bool) → ℝ := fun τ ↦
      s * pertWeight p.1 * u p * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
        ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr τ (α j))
    let wt : ℝ → (Fin (N + m) → Bool) → ℝ := fun t τ ↦
      pspinExtWeight β_eff w F₀ s u gx (Function.update z ⟨p, α⟩ t) τ
    HasDerivAt (fun t ↦ wt t σ)
      (wt x σ * (a σ - ∑ τ : Fin (N + m) → Bool, wt x τ * a τ)) x := by
  intro a wt
  let b : (Fin (N + m) → Bool) → A → ℝ := fun τ k ↦
    canonHamiltonianK β_eff τ gx + F₀ τ k +
      pertHamiltonian s u (Function.update z ⟨p, α⟩ 0) (pertExtSpinRestr τ)
  let num : ℝ → (Fin (N + m) → Bool) → ℝ := fun t τ ↦
    ∑ k : A, w k * Real.exp (b τ k + a τ * t)
  have hexp_eq (t : ℝ) (τ : Fin (N + m) → Bool) (k : A) :
      Real.exp (canonHamiltonianK β_eff τ gx + F₀ τ k +
          pertHamiltonian s u (Function.update z ⟨p, α⟩ t) (pertExtSpinRestr τ)) =
        Real.exp (b τ k + a τ * t) := by
    rw [pspinPertHamiltonian_update_eq s u z p α t (pertExtSpinRestr τ)]
    congr 1; dsimp only [b, a]; ring
  have hnum_term (τ : Fin (N + m) → Bool) (k : A) :
      HasDerivAt (fun t ↦ w k * Real.exp (b τ k + a τ * t))
        (w k * Real.exp (b τ k + a τ * x) * a τ) x := by
    have hl : HasDerivAt (fun t : ℝ ↦ b τ k + a τ * t) (a τ) x := by
      simpa using ((hasDerivAt_id x).const_mul (a τ)).const_add (b τ k)
    simpa [mul_assoc] using (hl.exp).const_mul (w k)
  have hnum (τ : Fin (N + m) → Bool) :
      HasDerivAt (fun t ↦ num t τ) (num x τ * a τ) x := by
    have hs := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hnum_term τ k
    refine hs.congr_deriv ?_
    dsimp only [num]
    rw [Finset.sum_mul]
  have hden :
      HasDerivAt
        (fun t ↦ pspinExtPartition N m K β_eff w F₀ s u gx (Function.update z ⟨p, α⟩ t))
        (∑ τ : Fin (N + m) → Bool, num x τ * a τ) x := by
    have hfun :
        (fun t ↦ pspinExtPartition N m K β_eff w F₀ s u gx (Function.update z ⟨p, α⟩ t)) =
        fun t ↦ ∑ τ : Fin (N + m) → Bool, num t τ := by
      ext t; rw [pspinExtPartition_def]
      refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hexp_eq t τ k]
    rw [hfun]
    exact HasDerivAt.fun_sum fun τ _ ↦ hnum τ
  have hnum_σ :
      HasDerivAt (fun t ↦ ∑ k : A, w k * Real.exp (canonHamiltonianK β_eff σ gx + F₀ σ k +
          pertHamiltonian s u (Function.update z ⟨p, α⟩ t) (pertExtSpinRestr σ)))
        (num x σ * a σ) x := by
    have hfun : (fun t ↦ ∑ k : A, w k * Real.exp (canonHamiltonianK β_eff σ gx + F₀ σ k +
          pertHamiltonian s u (Function.update z ⟨p, α⟩ t) (pertExtSpinRestr σ))) =
        fun t ↦ num t σ := by
      ext t; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hexp_eq t σ k]
    rw [hfun]
    exact hnum σ
  have hz_pos := pspinExtPartition_pos N m K β_eff w hw0 hw1 F₀ s u gx
    (Function.update z ⟨p, α⟩ x)
  have hdiv := hnum_σ.div hden hz_pos.ne'
  refine hdiv.congr_deriv ?_
  set Z := pspinExtPartition N m K β_eff w F₀ s u gx (Function.update z ⟨p, α⟩ x)
  have hw_eq (τ : Fin (N + m) → Bool) : wt x τ = num x τ / Z := by
    dsimp only [wt, num]
    rw [pspinExtWeight_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hexp_eq x τ k]
  have hnum_eq :
      (∑ k : A, w k * Real.exp (canonHamiltonianK β_eff σ gx + F₀ σ k +
        pertHamiltonian s u (Function.update z ⟨p, α⟩ x) (pertExtSpinRestr σ))) =
        num x σ := Finset.sum_congr rfl fun k _ ↦ congrArg (w k * ·) (hexp_eq x σ k)
  simp_rw [hw_eq, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hnum_eq]
  field_simp [hz_pos.ne']

private lemma hasDerivAt_prod_pspinExtWeight {K₀ : ℕ} {S : Type*} {s : Finset S}
    {wt : ℝ → (Fin K₀ → Bool) → ℝ} {d : (Fin K₀ → Bool) → ℝ}
    {τ : S → (Fin K₀ → Bool)} {x : ℝ}
    (hw : ∀ i ∈ s, HasDerivAt (fun t ↦ wt t (τ i)) (wt x (τ i) * d (τ i)) x) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, wt t (τ i))
      ((∏ i ∈ s, wt x (τ i)) * ∑ i ∈ s, d (τ i)) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert j s hj ih =>
    have hj_d := hw j (Finset.mem_insert_self j s)
    have hs_d := ih fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hfun : (fun t ↦ ∏ i ∈ insert j s, wt t (τ i)) =
        fun t ↦ wt t (τ j) * ∏ i ∈ s, wt t (τ i) := by
      ext t; rw [Finset.prod_insert hj]
    rw [hfun]
    refine (hj_d.mul hs_d).congr_deriv ?_
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    ring

lemma prod_pspinExtWeight_le_one {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (s : ℝ) (u : Fin N → ℝ)
    (gx : IdxK (N + m) K → ℝ) (z : PertSpinIdx N N → ℝ)
    {r : ℕ} (τ : Fin r → (Fin (N + m) → Bool)) :
    ∏ i : Fin r, pspinExtWeight β_eff w F₀ s u gx z (τ i) ≤ 1 := by
  have hle1 (σ : Fin (N + m) → Bool) : pspinExtWeight β_eff w F₀ s u gx z σ ≤ 1 := by
    rw [← sum_pspinExtWeight β_eff w hw0 hw1 F₀ s u gx z]
    exact Finset.single_le_sum
      (fun σ' _ ↦ pspinExtWeight_nonneg β_eff w hw0 hw1 F₀ s u gx z σ')
      (Finset.mem_univ σ)
  exact (Finset.prod_induction (fun i ↦ pspinExtWeight β_eff w F₀ s u gx z (τ i))
    (fun x ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
      le_trans (mul_le_mul_of_nonneg_left hb.2 ha.1) (by simpa using ha.2)⟩)
    ⟨zero_le_one, le_rfl⟩
    (fun i _ ↦ ⟨pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _, hle1 (τ i)⟩)).2

private lemma inv_pow_mul_sum_prod_isingSpin_eq' {N : ℕ} (_hN : 1 ≤ N) (k : ℕ)
    (σ τ : Fin N → Bool) :
    ((N : ℝ) ^ k)⁻¹ * ∑ α : Fin k → Fin N,
        (∏ j : Fin k, isingSpin (σ (α j))) * (∏ j : Fin k, isingSpin (τ (α j))) =
      (siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) ^ k := by
  have hprod : ∑ α : Fin k → Fin N,
      (∏ j : Fin k, isingSpin (σ (α j))) * (∏ j : Fin k, isingSpin (τ (α j))) =
      (∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)) ^ k := by
    have h1 : ∀ α : Fin k → Fin N,
        (∏ j : Fin k, isingSpin (σ (α j))) * (∏ j : Fin k, isingSpin (τ (α j))) =
          ∏ j : Fin k, isingSpin (σ (α j)) * isingSpin (τ (α j)) := fun α ↦ by
      rw [← Finset.prod_mul_distrib]
    simp_rw [h1]
    exact (Fintype.prod_sum fun (_ : Fin k) (i : Fin N) ↦
      isingSpin (σ i) * isingSpin (τ i)).symm.trans (by simp)
  rw [hprod, siteOverlap_def, Finset.card_univ, Fintype.card_fin, mul_pow, inv_pow]
  rfl

private lemma pspinExtIBP_z_coord {N m K : ℕ} (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) (n : ℕ)
    (p : Fin N) (α : Fin (p.1 + 1) → Fin N) (ψ : (Fin n → (Fin (N + m) → Bool)) → ℝ) :
    let a : (Fin (N + m) → Bool) → ℝ := fun τ ↦
      pertScale N * pertWeight p.1 * u p * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
        ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr τ (α j))
    (∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
      q.2 ⟨p, α⟩ * ∑ τ : Fin n → (Fin (N + m) → Bool),
        (∏ i : Fin n,
          pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) * ψ τ
      ∂pspinExtXZMeasure N m K) =
    ∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
      ∑ τ : Fin n → (Fin (N + m) → Bool),
        (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
          ψ τ * (∑ i : Fin n, a (τ i) -
            (n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' * a σ')
      ∂pspinExtXZMeasure N m K := by
  intro a
  let M : ℝ := ∑ τ : Fin n → (Fin (N + m) → Bool), |ψ τ|
  let B : ℝ := |pertScale N * pertWeight p.1 * u p * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹|
  have ha_le (σ : Fin (N + m) → Bool) : |a σ| ≤ B := by
    dsimp only [a, B]
    rw [abs_mul, Finset.abs_prod]
    simp [abs_isingSpin]
  let F (gx : IdxK (N + m) K → ℝ) (z : PertSpinIdx N N → ℝ) : ℝ :=
    ∑ τ : Fin n → (Fin (N + m) → Bool),
      (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u gx z (τ i)) * ψ τ
  let DF (gx : IdxK (N + m) K → ℝ) (z : PertSpinIdx N N → ℝ) : ℝ :=
    ∑ τ : Fin n → (Fin (N + m) → Bool),
      (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u gx z (τ i)) *
        ψ τ * (∑ i : Fin n, a (τ i) -
          (n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
            pspinExtWeight β_eff w F₀ (pertScale N) u gx z σ' * a σ')
  have hF_le (gx : IdxK (N + m) K → ℝ) (z : PertSpinIdx N N → ℝ) : |F gx z| ≤ M := by
    calc |F gx z|
        ≤ ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u gx z (τ i)) *
              |ψ τ| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun τ _ ↦ by
            rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
              pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)]
      _ ≤ ∑ τ : Fin n → (Fin (N + m) → Bool), 1 * |ψ τ| :=
          Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_right
            (prod_pspinExtWeight_le_one _ _ hw0 hw1 _ _ _ _ _ _) (abs_nonneg _)
      _ = M := by simp [M]
  have hDF_le (gx : IdxK (N + m) K → ℝ) (z : PertSpinIdx N N → ℝ) :
      |DF gx z| ≤ M * (2 * (n : ℝ) * B) := by
    have hdiff_le (τ : Fin n → (Fin (N + m) → Bool)) :
        |∑ i : Fin n, a (τ i) -
          (n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
            pspinExtWeight β_eff w F₀ (pertScale N) u gx z σ' * a σ'| ≤
          2 * (n : ℝ) * B := by
      have h1 : |∑ i : Fin n, a (τ i)| ≤ (n : ℝ) * B :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ha_le (τ i)).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]))
      have h2 : |∑ σ' : Fin (N + m) → Bool,
          pspinExtWeight β_eff w F₀ (pertScale N) u gx z σ' * a σ'| ≤ B := by
        calc |∑ σ' : Fin (N + m) → Bool,
              pspinExtWeight β_eff w F₀ (pertScale N) u gx z σ' * a σ'|
            ≤ ∑ σ' : Fin (N + m) → Bool,
                pspinExtWeight β_eff w F₀ (pertScale N) u gx z σ' * |a σ'| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              exact Finset.sum_congr rfl fun σ' _ ↦ by
                rw [abs_mul, abs_of_nonneg (pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)]
          _ ≤ ∑ σ' : Fin (N + m) → Bool,
                pspinExtWeight β_eff w F₀ (pertScale N) u gx z σ' * B :=
              Finset.sum_le_sum fun σ' _ ↦
                mul_le_mul_of_nonneg_left (ha_le σ')
                  (pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)
          _ = B := by rw [← Finset.sum_mul, sum_pspinExtWeight _ _ hw0 hw1, one_mul]
      calc |∑ i : Fin n, a (τ i) - (n : ℝ) * ∑ σ',
              pspinExtWeight β_eff w F₀ (pertScale N) u gx z σ' * a σ'|
          ≤ |∑ i : Fin n, a (τ i)| + |(n : ℝ) * ∑ σ',
              pspinExtWeight β_eff w F₀ (pertScale N) u gx z σ' * a σ'| :=
            abs_sub _ _
        _ ≤ (n : ℝ) * B + (n : ℝ) * B := by
            have h2n : |(n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
                pspinExtWeight β_eff w F₀ (pertScale N) u gx z σ' * a σ'| =
                (n : ℝ) * |∑ σ' : Fin (N + m) → Bool,
                  pspinExtWeight β_eff w F₀ (pertScale N) u gx z σ' * a σ'| := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
            rw [h2n]
            exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))
        _ = 2 * (n : ℝ) * B := by ring
    calc |DF gx z|
        ≤ ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u gx z (τ i)) *
              (|ψ τ| * (2 * (n : ℝ) * B)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
          rw [mul_assoc, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
            pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦
            pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hdiff_le τ) (abs_nonneg _)
      _ ≤ ∑ τ : Fin n → (Fin (N + m) → Bool), 1 * (|ψ τ| * (2 * (n : ℝ) * B)) :=
          Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_right
            (prod_pspinExtWeight_le_one _ _ hw0 hw1 _ _ _ _ _ _) (by positivity)
      _ = M * (2 * (n : ℝ) * B) := by
          simp only [one_mul, ← Finset.sum_mul, M]
  have hF_cont :
      Continuous (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦ F q.1 q.2) :=
    continuous_finsetSum Finset.univ fun τ _ ↦
      (continuous_finsetProd Finset.univ fun i _ ↦
        continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ (pertScale N) u (τ i)).mul
        continuous_const
  have hDF_cont :
      Continuous (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦ DF q.1 q.2) :=
    continuous_finsetSum Finset.univ fun τ _ ↦
      ((continuous_finsetProd Finset.univ fun i _ ↦
        continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ (pertScale N) u (τ i)).mul
        continuous_const).mul
        (continuous_const.sub (continuous_const.mul (continuous_finsetSum Finset.univ fun σ' _ ↦
          (continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ (pertScale N) u σ').mul
            continuous_const)))
  let idx : PertSpinIdx N N := ⟨p, α⟩
  have hL_int : Integrable
      (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦ q.2 idx * F q.1 q.2)
      (pspinExtXZMeasure N m K) := by
    have hz_mem : Integrable (fun z : PertSpinIdx N N → ℝ ↦ |z idx|)
        (pertCouplingMeasure N N) := by
      have hmp := measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) idx
      exact hmp.integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    have hdom :
        Integrable (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦ M * |q.2 idx|)
          (pspinExtXZMeasure N m K) :=
      (hz_mem.comp_snd (canonMeasureK (N + m) K)).const_mul M
    have hL_meas : AEStronglyMeasurable
        (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦ q.2 idx * F q.1 q.2)
        (pspinExtXZMeasure N m K) :=
      (((continuous_apply idx).comp continuous_snd).mul hF_cont).aestronglyMeasurable
    refine hdom.mono' hL_meas (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hF_le q.1 q.2) (abs_nonneg _)
  have hR_int : Integrable
      (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦ DF q.1 q.2)
      (pspinExtXZMeasure N m K) :=
    Integrable.of_bound hDF_cont.aestronglyMeasurable (M * (2 * (n : ℝ) * B))
      (.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hDF_le q.1 q.2)
  rw [pspinExtXZMeasure_def, integral_prod _ hL_int, integral_prod _ hR_int]
  refine integral_congr_ae (.of_forall fun gx ↦ ?_)
  dsimp only
  have hLg : Integrable (fun z : PertSpinIdx N N → ℝ ↦ z idx * F gx z)
      (pertCouplingMeasure N N) := by
    have hz_mem : Integrable (fun z : PertSpinIdx N N → ℝ ↦ |z idx|)
        (pertCouplingMeasure N N) := by
      have hmp := measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) idx
      exact hmp.integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    refine (hz_mem.const_mul M).mono'
      (((continuous_apply idx).mul
        (hF_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hF_le gx z) (abs_nonneg _)
  have hRg : Integrable (fun z : PertSpinIdx N N → ℝ ↦ DF gx z) (pertCouplingMeasure N N) :=
    Integrable.of_bound (hDF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (M * (2 * (n : ℝ) * B)) (.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hDF_le gx z)
  rw [pertCouplingMeasure_def] at hLg hRg ⊢
  rw [← TauCeti.integral_integral_update_pi _ idx hLg,
    ← TauCeti.integral_integral_update_pi _ idx hRg]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  let φ : ℝ → ℝ := fun t ↦ F gx (Function.update z idx t)
  have hφ_deriv (t : ℝ) : HasDerivAt φ (DF gx (Function.update z idx t)) t := by
    have hsum : HasDerivAt (fun t' ↦ ∑ τ : Fin n → (Fin (N + m) → Bool),
        (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u gx
          (Function.update z idx t') (τ i)) * ψ τ)
        (∑ τ : Fin n → (Fin (N + m) → Bool),
          ((∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u gx
              (Function.update z idx t) (τ i)) *
            ∑ i : Fin n, (a (τ i) - ∑ σ' : Fin (N + m) → Bool,
              pspinExtWeight β_eff w F₀ (pertScale N) u gx
                (Function.update z idx t) σ' * a σ')) * ψ τ) t := by
      refine HasDerivAt.fun_sum fun τ _ ↦ ?_
      refine (@hasDerivAt_prod_pspinExtWeight (N + m) (Fin n) Finset.univ
        (fun t' σ ↦ pspinExtWeight β_eff w F₀ (pertScale N) u gx
          (Function.update z idx t') σ)
        (fun σ ↦ a σ - ∑ σ' : Fin (N + m) → Bool,
          pspinExtWeight β_eff w F₀ (pertScale N) u gx
            (Function.update z idx t) σ' * a σ')
        τ t (fun i _ ↦ ?_)).mul_const (ψ τ)
      exact hasDerivAt_pspinExtWeight_update β_eff w hw0 hw1 F₀
        (pertScale N) u gx z p α (τ i) t
    refine hsum.congr_deriv ?_
    dsimp only [DF]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hφ_diff : Differentiable ℝ φ := fun t ↦ (hφ_deriv t).differentiableAt
  have hφ_der : deriv φ = fun t ↦ DF gx (Function.update z idx t) :=
    funext fun t ↦ (hφ_deriv t).deriv
  have hxφ_int : Integrable (fun t : ℝ ↦ t * φ t) (gaussianReal 0 1) := by
    have habs := TauCeti.Probability.integrable_abs_gaussianReal 0 1
    refine (habs.const_mul M).mono'
      ((continuous_id.mul hφ_diff.continuous).aestronglyMeasurable) (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hF_le gx (Function.update z idx t)) (abs_nonneg _)
  have hdφ_int : Integrable (deriv φ) (gaussianReal 0 1) := by
    rw [hφ_der]
    have hupd_cont : Continuous (fun t : ℝ ↦ Function.update z idx t) := by
      refine continuous_pi fun j ↦ ?_
      by_cases hj : j = idx
      · subst hj
        exact continuous_id.congr (fun t ↦ (Function.update_self idx t z).symm)
      · exact continuous_const.congr (fun t ↦ (Function.update_of_ne hj t z).symm)
    have hcont_d : Continuous (fun t ↦ DF gx (Function.update z idx t)) :=
      (hDF_cont.comp (continuous_const.prodMk continuous_id)).comp hupd_cont
    exact Integrable.of_bound hcont_d.aestronglyMeasurable (M * (2 * (n : ℝ) * B))
      (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hDF_le gx (Function.update z idx t))
  have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ hφ_diff
    hxφ_int hdφ_int
  simpa only [φ, Function.update_self, hφ_der] using hibp

lemma pspinExtIBP_z {N : ℕ} (hN : 1 ≤ N) (m K : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (β_eff : ℕ → ℝ) {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : A, w a = 1) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (u : Fin N → ℝ) (p : Fin N) (ψ : (Fin n → (Fin (N + m) → Bool)) → ℝ) :
    (∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
      ∑ τ : Fin n → (Fin (N + m) → Bool),
        (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
          ψ τ * pertTermField p q.2 (pertExtSpinRestr (τ ⟨0, hn⟩))
      ∂pspinExtXZMeasure N m K) =
    pertScale N * pertWeight p.1 * u p *
      ∫ q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ),
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψ τ *
            ((∑ i : Fin n,
                (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
                  (isingSpin ∘ pertExtSpinRestr (τ i))) ^ (p.1 + 1)) -
              (n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                  (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
                    (isingSpin ∘ pertExtSpinRestr σ')) ^ (p.1 + 1))
        ∂pspinExtXZMeasure N m K := by
  let c₀ : ℝ := (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹
  let ψ_α (α : Fin (p.1 + 1) → Fin N) (τ : Fin n → (Fin (N + m) → Bool)) : ℝ :=
    ψ τ * ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ ⟨0, hn⟩) (α j))
  let L_α (α : Fin (p.1 + 1) → Fin N)
      (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) : ℝ :=
    c₀ * (q.2 ⟨p, α⟩ * ∑ τ : Fin n → (Fin (N + m) → Bool),
      (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
        ψ_α α τ)
  let R_α (α : Fin (p.1 + 1) → Fin N)
      (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) : ℝ :=
    c₀ * ∑ τ : Fin n → (Fin (N + m) → Bool),
      (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
        ψ_α α τ *
        (∑ i : Fin n, (pertScale N * pertWeight p.1 * u p * c₀ *
            ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ i) (α j))) -
          (n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
            pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
              (pertScale N * pertWeight p.1 * u p * c₀ *
                ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr σ' (α j))))
  have hcoord (α : Fin (p.1 + 1) → Fin N) :
      (∫ q, L_α α q ∂pspinExtXZMeasure N m K) =
        ∫ q, R_α α q ∂pspinExtXZMeasure N m K := by
    dsimp only [L_α, R_α]
    rw [integral_const_mul, integral_const_mul]
    congr 1
    exact pspinExtIBP_z_coord β_eff w hw0 hw1 F₀ u n p α (ψ_α α)
  have hL_int (α : Fin (p.1 + 1) → Fin N) :
      Integrable (L_α α) (pspinExtXZMeasure N m K) := by
    let M : ℝ := ∑ τ : Fin n → (Fin (N + m) → Bool), |ψ τ|
    have hψ_bdd (τ : Fin n → (Fin (N + m) → Bool)) : |ψ_α α τ| ≤ M := by
      dsimp only [ψ_α]
      rw [abs_mul, Finset.abs_prod]
      simp only [abs_isingSpin, Finset.prod_const_one, mul_one]
      exact Finset.single_le_sum (fun τ' _ ↦ abs_nonneg (ψ τ')) (Finset.mem_univ τ)
    have hF_le (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
        |∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψ_α α τ| ≤ M := by
      calc |∑ τ : Fin n → (Fin (N + m) → Bool),
              (∏ i : Fin n,
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
                ψ_α α τ|
          ≤ ∑ τ : Fin n → (Fin (N + m) → Bool),
              (∏ i : Fin n,
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
                |ψ_α α τ| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            exact Finset.sum_congr rfl fun τ _ ↦ by
              rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
                pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)]
        _ ≤ ∑ τ : Fin n → (Fin (N + m) → Bool),
              (∏ i : Fin n,
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) * M :=
            Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (hψ_bdd τ)
              (Finset.prod_nonneg fun i _ ↦ pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)
        _ = M := by
            rw [← Finset.sum_mul]
            have hsum1 : ∑ τ : Fin n → (Fin (N + m) → Bool),
                ∏ i : Fin n,
                  pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i) = 1 := by
              rw [← Fintype.sum_pow (fun σ ↦
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ) n]
              simp [sum_pspinExtWeight _ _ hw0 hw1]
            rw [hsum1, one_mul]
    have hcont : Continuous (L_α α) :=
      continuous_const.mul
        (((continuous_apply (⟨p, α⟩ : PertSpinIdx N N)).comp continuous_snd).mul
        (continuous_finsetSum Finset.univ fun τ _ ↦
          (continuous_finsetProd Finset.univ fun i _ ↦
            continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ (pertScale N) u (τ i)).mul
            continuous_const))
    have hz_mem : Integrable (fun z : PertSpinIdx N N → ℝ ↦ |z ⟨p, α⟩|)
        (pertCouplingMeasure N N) :=
      (measurePreserving_eval (fun _ : PertSpinIdx N N ↦ gaussianReal 0 1) ⟨p, α⟩
        ).integrable_comp_of_integrable (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    have hdom : Integrable
        (fun q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ) ↦
          |c₀| * M * |q.2 ⟨p, α⟩|) (pspinExtXZMeasure N m K) :=
      (hz_mem.comp_snd (canonMeasureK (N + m) K)).const_mul (|c₀| * M)
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [L_α]
    rw [abs_mul, abs_mul]
    calc |c₀| * (|q.2 ⟨p, α⟩| * |∑ τ, _|)
        ≤ |c₀| * (|q.2 ⟨p, α⟩| * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hF_le q) (abs_nonneg _))
            (abs_nonneg _)
      _ = |c₀| * M * |q.2 ⟨p, α⟩| := by ring
  have hR_int (α : Fin (p.1 + 1) → Fin N) :
      Integrable (R_α α) (pspinExtXZMeasure N m K) := by
    have hcont : Continuous (R_α α) :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun τ _ ↦
        ((continuous_finsetProd Finset.univ fun i _ ↦
          continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ (pertScale N) u (τ i)).mul
          continuous_const).mul
          (continuous_const.sub (continuous_const.mul
            (continuous_finsetSum Finset.univ fun σ' _ ↦
              (continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ (pertScale N) u σ').mul
                continuous_const))))
    let B : ℝ := |c₀| * (∑ τ : Fin n → (Fin (N + m) → Bool), |ψ τ|) *
      (2 * (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀|)
    refine Integrable.of_bound hcont.aestronglyMeasurable B (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [R_α]
    rw [abs_mul]
    have hdiff_le (τ : Fin n → (Fin (N + m) → Bool)) :
        |∑ i : Fin n, (pertScale N * pertWeight p.1 * u p * c₀ *
            ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ i) (α j))) -
          (n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
            pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
              (pertScale N * pertWeight p.1 * u p * c₀ *
                ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr σ' (α j)))| ≤
          2 * (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀| := by
      have ha1 (σ : Fin (N + m) → Bool) :
          |pertScale N * pertWeight p.1 * u p * c₀ *
            ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr σ (α j))| =
            |pertScale N * pertWeight p.1 * u p * c₀| := by
        rw [abs_mul, Finset.abs_prod]
        simp [abs_isingSpin]
      have h1 : |∑ i : Fin n, (pertScale N * pertWeight p.1 * u p * c₀ *
          ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ i) (α j)))| ≤
          (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀| :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
          (ha1 (τ i)).le).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
      have h2 : |∑ σ' : Fin (N + m) → Bool,
          pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
            (pertScale N * pertWeight p.1 * u p * c₀ *
              ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr σ' (α j)))| ≤
          |pertScale N * pertWeight p.1 * u p * c₀| := by
        calc |∑ σ' : Fin (N + m) → Bool, _|
            ≤ ∑ σ' : Fin (N + m) → Bool,
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                  |pertScale N * pertWeight p.1 * u p * c₀| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              exact Finset.sum_congr rfl fun σ' _ ↦ by
                rw [abs_mul, abs_of_nonneg (pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _),
                  ha1 σ']
          _ = |pertScale N * pertWeight p.1 * u p * c₀| := by
              rw [← Finset.sum_mul, sum_pspinExtWeight _ _ hw0 hw1, one_mul]
      calc |∑ i : Fin n, _ - (n : ℝ) * ∑ σ' : Fin (N + m) → Bool, _|
          ≤ |∑ i : Fin n, _| + |(n : ℝ) * ∑ σ' : Fin (N + m) → Bool, _| := abs_sub _ _
        _ ≤ (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀| +
              (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀| := by
            have h2n : |(n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                  (pertScale N * pertWeight p.1 * u p * c₀ *
                    ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr σ' (α j)))| =
                (n : ℝ) * |∑ σ' : Fin (N + m) → Bool,
                  pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                    (pertScale N * pertWeight p.1 * u p * c₀ *
                      ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr σ' (α j)))| := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
            rw [h2n]
            exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))
        _ = 2 * (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀| := by ring
    have hψ_bdd (τ : Fin n → (Fin (N + m) → Bool)) : |ψ_α α τ| ≤ |ψ τ| := by
      dsimp only [ψ_α]; rw [abs_mul, Finset.abs_prod]; simp [abs_isingSpin]
    calc |c₀| * |∑ τ : Fin n → (Fin (N + m) → Bool), _|
        ≤ |c₀| * ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              (|ψ τ| * (2 * (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀|)) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun τ _ ↦ ?_)) (abs_nonneg _)
          rw [mul_assoc, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
            pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦
            pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)
          rw [abs_mul]
          exact mul_le_mul (hψ_bdd τ) (hdiff_le τ) (abs_nonneg _) (abs_nonneg _)
      _ ≤ |c₀| * ∑ τ : Fin n → (Fin (N + m) → Bool),
            1 * (|ψ τ| * (2 * (n : ℝ) * |pertScale N * pertWeight p.1 * u p * c₀|)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦
            mul_le_mul_of_nonneg_right
              (prod_pspinExtWeight_le_one _ _ hw0 hw1 _ _ _ _ _ _) (by positivity))
            (abs_nonneg _)
      _ = B := by simp only [one_mul, ← Finset.sum_mul, B]; ring
  have hsum_eq :
      (∫ q, ∑ α : Fin (p.1 + 1) → Fin N, L_α α q ∂pspinExtXZMeasure N m K) =
        ∫ q, ∑ α : Fin (p.1 + 1) → Fin N, R_α α q ∂pspinExtXZMeasure N m K := by
    rw [integral_finsetSum Finset.univ fun α _ ↦ hL_int α,
      integral_finsetSum Finset.univ fun α _ ↦ hR_int α]
    exact Finset.sum_congr rfl fun α _ ↦ hcoord α
  have hL_pt (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
      (∑ α : Fin (p.1 + 1) → Fin N, L_α α q) =
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψ τ * pertTermField p q.2 (pertExtSpinRestr (τ ⟨0, hn⟩)) := by
    dsimp only [L_α, ψ_α]
    rw [← Finset.mul_sum]
    have hswap : (∑ α : Fin (p.1 + 1) → Fin N, q.2 ⟨p, α⟩ *
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            (ψ τ * ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ ⟨0, hn⟩) (α j)))) =
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψ τ * ∑ α : Fin (p.1 + 1) → Fin N,
              q.2 ⟨p, α⟩ *
                ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ ⟨0, hn⟩) (α j)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [pertTermField_def]
    dsimp only [c₀]
    ring
  have hR_pt (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
      (∑ α : Fin (p.1 + 1) → Fin N, R_α α q) =
        pertScale N * pertWeight p.1 * u p *
          ∑ τ : Fin n → (Fin (N + m) → Bool),
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              ψ τ *
              ((∑ i : Fin n,
                  (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
                    (isingSpin ∘ pertExtSpinRestr (τ i))) ^ (p.1 + 1)) -
                (n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
                  pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                    (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
                      (isingSpin ∘ pertExtSpinRestr σ')) ^ (p.1 + 1)) := by
    have hc₀ : c₀ * c₀ = ((N : ℝ) ^ (p.1 + 1))⁻¹ := by
      dsimp only [c₀]
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    dsimp only [R_α, ψ_α]
    rw [← Finset.mul_sum]
    have hswap : (∑ α : Fin (p.1 + 1) → Fin N, ∑ τ : Fin n → (Fin (N + m) → Bool),
        (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
          (ψ τ * ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ ⟨0, hn⟩) (α j))) *
          (∑ i : Fin n, (pertScale N * pertWeight p.1 * u p * c₀ *
              ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ i) (α j))) -
            (n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
              pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                (pertScale N * pertWeight p.1 * u p * c₀ *
                  ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr σ' (α j))))) =
        ∑ τ : Fin n → (Fin (N + m) → Bool),
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψ τ * (pertScale N * pertWeight p.1 * u p * c₀) *
            ((∑ i : Fin n, ∑ α : Fin (p.1 + 1) → Fin N,
                (∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ ⟨0, hn⟩) (α j))) *
                  (∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ i) (α j)))) -
              (n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                  ∑ α : Fin (p.1 + 1) → Fin N,
                    (∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ ⟨0, hn⟩) (α j))) *
                      (∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr σ' (α j)))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hterm_α (α : Fin (p.1 + 1) → Fin N) :
          (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            (ψ τ * ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ ⟨0, hn⟩) (α j))) *
            (∑ i : Fin n, (pertScale N * pertWeight p.1 * u p * c₀ *
                ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ i) (α j))) -
              (n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                  (pertScale N * pertWeight p.1 * u p * c₀ *
                    ∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr σ' (α j)))) =
            (∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
              ψ τ * (pertScale N * pertWeight p.1 * u p * c₀) *
              ((∑ i : Fin n,
                  (∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ ⟨0, hn⟩) (α j))) *
                    (∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ i) (α j)))) -
                (n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
                  pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                    ((∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ ⟨0, hn⟩) (α j))) *
                      (∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr σ' (α j))))) := by
        simp only [Finset.mul_sum, mul_sub]
        ring_nf
      simp_rw [hterm_α, ← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1
      refine congrArg₂ (fun a b : ℝ ↦ a - b) ?_ ?_
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      · rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun σ' _ ↦ by rw [← Finset.mul_sum]
    rw [hswap, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    let Sτ : ℝ :=
      (∑ i : Fin n, ∑ α : Fin (p.1 + 1) → Fin N,
          (∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ ⟨0, hn⟩) (α j))) *
            (∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ i) (α j)))) -
        (n : ℝ) * ∑ σ' : Fin (N + m) → Bool,
          pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
            ∑ α : Fin (p.1 + 1) → Fin N,
              (∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ ⟨0, hn⟩) (α j))) *
                (∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr σ' (α j)))
    have hscale : c₀ * ((∏ i : Fin n,
          pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
        ψ τ * (pertScale N * pertWeight p.1 * u p * c₀) * Sτ) =
        pertScale N * pertWeight p.1 * u p *
          ((∏ i : Fin n, pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 (τ i)) *
            ψ τ) * (((N : ℝ) ^ (p.1 + 1))⁻¹ * Sτ) := by
      calc c₀ * ((∏ i, _) * ψ τ * (pertScale N * pertWeight p.1 * u p * c₀) * Sτ)
          = pertScale N * pertWeight p.1 * u p * ((∏ i, _) * ψ τ) *
              ((c₀ * c₀) * Sτ) := by ring
        _ = _ := by rw [hc₀]
    calc c₀ * ((∏ i, _) * ψ τ * (pertScale N * pertWeight p.1 * u p * c₀) * Sτ)
        = pertScale N * pertWeight p.1 * u p * ((∏ i, _) * ψ τ) *
            (((N : ℝ) ^ (p.1 + 1))⁻¹ * Sτ) := hscale
      _ = _ := by
          dsimp only [Sτ]
          rw [mul_sub, Finset.mul_sum, mul_left_comm ((N : ℝ) ^ (p.1 + 1))⁻¹ (n : ℝ),
            Finset.mul_sum]
          have h1 (i : Fin n) :
              ((N : ℝ) ^ (p.1 + 1))⁻¹ * ∑ α : Fin (p.1 + 1) → Fin N,
                (∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ ⟨0, hn⟩) (α j))) *
                  (∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ i) (α j))) =
                (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
                  (isingSpin ∘ pertExtSpinRestr (τ i))) ^ (p.1 + 1) :=
            inv_pow_mul_sum_prod_isingSpin_eq' hN (p.1 + 1)
              (pertExtSpinRestr (τ ⟨0, hn⟩)) (pertExtSpinRestr (τ i))
          have h2 (σ' : Fin (N + m) → Bool) :
              ((N : ℝ) ^ (p.1 + 1))⁻¹ *
                (pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                  ∑ α : Fin (p.1 + 1) → Fin N,
                    (∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr (τ ⟨0, hn⟩) (α j))) *
                      (∏ j : Fin (p.1 + 1), isingSpin (pertExtSpinRestr σ' (α j)))) =
                pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ' *
                  (siteOverlap Finset.univ (isingSpin ∘ pertExtSpinRestr (τ ⟨0, hn⟩))
                    (isingSpin ∘ pertExtSpinRestr σ')) ^ (p.1 + 1) := by
            rw [mul_left_comm, inv_pow_mul_sum_prod_isingSpin_eq' hN (p.1 + 1)
              (pertExtSpinRestr (τ ⟨0, hn⟩)) (pertExtSpinRestr σ')]
          simp_rw [h1, h2]
          ring
  simp_rw [hL_pt, hR_pt] at hsum_eq
  rwa [integral_const_mul] at hsum_eq

/-- Quenched generalized extended perturbed Gibbs average of the `(p + 1)`-spin field. -/
noncomputable def pspinExtTermMean (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (u : Fin N → ℝ) (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) : ℝ :=
  ∑ σ : Fin (N + m) → Bool,
    pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
      pertTermField p q.2 (pertExtSpinRestr σ)

/-- Quenched generalized extended perturbed Gibbs variance of the `(p + 1)`-spin field. -/
noncomputable def pspinExtTermVar (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (u : Fin N → ℝ) (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) : ℝ :=
  ∑ σ : Fin (N + m) → Bool,
    pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
      (pertTermField p q.2 (pertExtSpinRestr σ) -
        pspinExtTermMean N m K β_eff w F₀ u p q) ^ 2

lemma pspinExtTermMean_def (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (u : Fin N → ℝ) (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
    pspinExtTermMean N m K β_eff w F₀ u p q = ∑ σ : Fin (N + m) → Bool,
      pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
        pertTermField p q.2 (pertExtSpinRestr σ) := rfl

lemma pspinExtTermVar_def (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (F₀ : (Fin (N + m) → Bool) → A → ℝ)
    (u : Fin N → ℝ) (p : Fin N)
    (q : (IdxK (N + m) K → ℝ) × (PertSpinIdx N N → ℝ)) :
    pspinExtTermVar N m K β_eff w F₀ u p q = ∑ σ : Fin (N + m) → Bool,
      pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
        (pertTermField p q.2 (pertExtSpinRestr σ) -
          pspinExtTermMean N m K β_eff w F₀ u p q) ^ 2 := rfl

lemma continuous_pspinExtTermMean (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) (p : Fin N) :
    Continuous (pspinExtTermMean N m K β_eff w F₀ u p) :=
  continuous_finsetSum Finset.univ fun σ _ ↦
    (continuous_pspinExtWeight_xz N m K β_eff w hw0 hw1 F₀ (pertScale N) u σ).mul
      ((continuous_pertTermField p (pertExtSpinRestr σ)).comp continuous_snd)

lemma integrable_pspinExtTermMean (N m K : ℕ) (β_eff : ℕ → ℝ)
    {A : Type*} [Fintype A] (w : A → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : A, w a = 1)
    (F₀ : (Fin (N + m) → Bool) → A → ℝ) (u : Fin N → ℝ) (p : Fin N) :
    Integrable (pspinExtTermMean N m K β_eff w F₀ u p) (pspinExtXZMeasure N m K) := by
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
  refine hB_int.mono'
    (continuous_pspinExtTermMean N m K β_eff w hw0 hw1 F₀ u p).aestronglyMeasurable
    (.of_forall fun q ↦ ?_)
  have hX (σ : Fin (N + m) → Bool) : |pertTermField p q.2 (pertExtSpinRestr σ)| ≤ B q := by
    rw [pertTermField_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [abs_mul, Finset.abs_prod]
    simp [abs_isingSpin]
  rw [Real.norm_eq_abs]
  calc |pspinExtTermMean N m K β_eff w F₀ u p q|
      ≤ ∑ σ : Fin (N + m) → Bool,
          pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ *
            |pertTermField p q.2 (pertExtSpinRestr σ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun σ _ ↦ by
          rw [abs_mul, abs_of_nonneg (pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)]
    _ ≤ ∑ σ : Fin (N + m) → Bool,
          pspinExtWeight β_eff w F₀ (pertScale N) u q.1 q.2 σ * B q :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left (hX σ) (pspinExtWeight_nonneg _ _ hw0 hw1 _ _ _ _ _ _)
    _ = B q := by rw [← Finset.sum_mul, sum_pspinExtWeight _ _ hw0 hw1, one_mul]

end PSpinIBP

end ProbabilityTheory
