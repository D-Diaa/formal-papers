module

public import PaperLib.Probability.VariationalSPDE.VariationalGalerkin

/-!
# Infinite-Dimensional Minty Monotonicity and Variational SPDE Existence

Completes the Krylov–Rozovskii / Liu–Röckner existence proof for coercive-monotone variational
SPDEs on a separable Gelfand triple `ι : V →L[ℝ] H`:

1. Establishes the infinite-dimensional Minty monotonicity inequality
   (`ProbabilityTheory.galerkin_infdim_minty_ineq`) from the Galerkin weak limit quadruple
   `(u, η, Z, X)` via the exponential Itô energy identity.
2. Identifies `Z = B(u)` and `η = A(u)` almost everywhere on `prodAmbMeasure P T`
   (`ProbabilityTheory.galerkin_infdim_minty`) using hemicontinuity and dominated convergence.
3. Transfers the cylindrical Wiener integral `I` and scalar inner integral `M` from `Z` to `B(u)`
   and rewrites the weak evolution and pathwise Itô identities to produce an exact
   `IsVariationalSPDESolution` (`ProbabilityTheory.exists_isVariationalSPDESolution_proof`).

## Main declarations

* `ProbabilityTheory.galerkin_infdim_minty_ineq`
* `ProbabilityTheory.galerkin_infdim_minty`
* `ProbabilityTheory.exists_isVariationalSPDESolution_proof`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Private algebraic, Hilbert–Schmidt, and `prodAmbMeasure` integrability helpers -/

section MintyHelpers

private lemma isHilbertSchmidt_sub {κ U H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis κ ℝ U) {T₁ T₂ : U →L[ℝ] H}
    (h₁ : T₁.IsHilbertSchmidt) (h₂ : T₂.IsHilbertSchmidt) :
    (T₁ - T₂).IsHilbertSchmidt := by
  have hsub : T₁ - T₂ = e.columnOperator (hsToColumns e T₁ - hsToColumns e T₂) := by
    rw [map_sub, columnOperator_hsToColumns e h₁, columnOperator_hsToColumns e h₂]
  rw [hsub]
  exact isHilbertSchmidt_columnOperator e _

private lemma hsToColumns_sub {κ U H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis κ ℝ U) {T₁ T₂ : U →L[ℝ] H}
    (h₁ : T₁.IsHilbertSchmidt) (h₂ : T₂.IsHilbertSchmidt) :
    hsToColumns e (T₁ - T₂) = hsToColumns e T₁ - hsToColumns e T₂ := by
  have hsub : T₁ - T₂ = e.columnOperator (hsToColumns e T₁ - hsToColumns e T₂) := by
    rw [map_sub, columnOperator_hsToColumns e h₁, columnOperator_hsToColumns e h₂]
  rw [hsub, hsToColumns_columnOperator]

private lemma isHilbertSchmidt_smul {κ U H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis κ ℝ U) (c : ℝ) {T : U →L[ℝ] H} (hT : T.IsHilbertSchmidt) :
    (c • T).IsHilbertSchmidt := by
  have hsm : c • T = e.columnOperator (c • hsToColumns e T) := by
    rw [map_smul, columnOperator_hsToColumns e hT]
  rw [hsm]
  exact isHilbertSchmidt_columnOperator e _

private lemma hsToColumns_smul {κ U H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis κ ℝ U) (c : ℝ) {T : U →L[ℝ] H} (hT : T.IsHilbertSchmidt) :
    hsToColumns e (c • T) = c • hsToColumns e T := by
  have hsm : c • T = e.columnOperator (c • hsToColumns e T) := by
    rw [map_smul, columnOperator_hsToColumns e hT]
  rw [hsm, hsToColumns_columnOperator]

private lemma hilbertSchmidtNorm_sq_smul {κ U H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis κ ℝ U) (c : ℝ) {T : U →L[ℝ] H} (hT : T.IsHilbertSchmidt) :
    (c • T).hilbertSchmidtNorm ^ 2 = c ^ 2 * T.hilbertSchmidtNorm ^ 2 := by
  rw [← norm_hsToColumns e (isHilbertSchmidt_smul e c hT), hsToColumns_smul e c hT, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, norm_hsToColumns e hT]

private lemma rpow_add_le_pow_two_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  set m := max a b
  have hm_nn : 0 ≤ m := le_trans ha (le_max_left a b)
  have hab : a + b ≤ 2 * m := by linarith [le_max_left a b, le_max_right a b]
  have hmp : m ^ p ≤ a ^ p + b ^ p := by
    rcases max_choice a b with h | h
    · dsimp only [m]; rw [h]; linarith [Real.rpow_nonneg hb p]
    · dsimp only [m]; rw [h]; linarith [Real.rpow_nonneg ha p]
  calc (a + b) ^ p ≤ (2 * m) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) hab hp.le
    _ = 2 ^ p * m ^ p := Real.mul_rpow (by norm_num) hm_nn
    _ ≤ 2 ^ p * (a ^ p + b ^ p) :=
        mul_le_mul_of_nonneg_left hmp (Real.rpow_nonneg (by norm_num) p)

private lemma le_one_add_rpow_of_one_lt {x q : ℝ} (hx : 0 ≤ x) (hq : 1 < q) :
    x ≤ 1 + x ^ q := by
  rcases le_total x 1 with h | h
  · linarith [Real.rpow_nonneg hx q]
  · have h1 : x ≤ x ^ q := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h hq.le
    linarith

private lemma exp_neg_mul_le_max {K : ℝ} {T r : ℝ≥0} (hr : r ≤ T) :
    Real.exp (-K * (r : ℝ)) ≤ max 1 (Real.exp (-K * (T : ℝ))) := by
  by_cases hK : 0 ≤ K
  · exact (Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg r])).trans (le_max_left _ _)
  · push Not at hK
    exact (Real.exp_le_exp.mpr (by nlinarith [NNReal.coe_le_coe.mpr hr])).trans (le_max_right _ _)

private lemma isStronglyProgressiveOn_exp_neg_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (K : ℝ) :
    IsStronglyProgressiveOn ℱ T (fun r (_ : Ω) ↦ Real.exp (-K * (r : ℝ))) := fun t _ ↦
  (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).comp
    continuous_subtype_val).measurable.comp
      (@measurable_fst (Set.Iic t) Ω Subtype.instMeasurableSpace (ℱ t))).stronglyMeasurable

/-- Strong progressivity and `L^q` / `L^2(HS)` integrability of `A(ψ)` and `B(ψ)` for any
strongly progressive `ψ ∈ L^p(V)` with `ι ∘ ψ ∈ L^2(H)`. -/
private lemma integrable_drift_and_diffusion_of_memLp {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (e : HilbertBasis κ ℝ U) {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    {ψ : ℝ≥0 → Ω → V} (hψ_prog : IsStronglyProgressiveOn ℱ T ψ)
    (hψ_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ψ s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hψ_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ψ s.toNNReal ω‖ ^ p) P)
    (hιψ_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ι (ψ s.toNNReal ω)‖ ^ 2) (Icc (0 : ℝ) T))
    (hιψ_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ι (ψ s.toNNReal ω)‖ ^ 2) P) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ A t ω (ψ t ω)) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖A s.toNNReal ω (ψ s.toNNReal ω)‖ ^ (p / (p - 1)))
      (Icc (0 : ℝ) T)) ∧
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      ‖A s.toNNReal ω (ψ s.toNNReal ω)‖ ^ (p / (p - 1))) P ∧
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ B t ω (ψ t ω)) ∧
    (∀ t ≤ T, ∀ ω, (B t ω (ψ t ω)).IsHilbertSchmidt) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (B s.toNNReal ω (ψ s.toNNReal ω)).hilbertSchmidtNorm ^ 2)
      (Icc (0 : ℝ) T)) ∧
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      (B s.toNNReal ω (ψ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) P := by
  have hp : 1 < p := hadm.one_lt_exp
  let q_exp : ℝ := p / (p - 1)
  have hA_prog : IsStronglyProgressiveOn ℱ T (fun t ω ↦ A t ω (ψ t ω)) :=
    isStronglyProgressiveOn_strongDual_of_eval hadm.surjective_inclusionInDoubleDual
      fun w ↦ hadm.isStronglyProgressiveOn_drift_comp hψ_prog w
  have hAnorm_prog : IsStronglyProgressiveOn ℱ T (fun t ω ↦ ‖A t ω (ψ t ω)‖ ^ q_exp) :=
    hA_prog.comp_continuous (continuous_norm.rpow_const fun _ ↦ Or.inr (by
      dsimp only [q_exp]; exact div_nonneg (by linarith) (by linarith)))
  have hA_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ ‖A s.toNNReal ω (ψ s.toNNReal ω)‖ ^ q_exp) (Icc (0 : ℝ) T) := by
    filter_upwards [hadm.ae_integrableOn_forcing, hψ_ae] with ω hfω hψω
    refine (hfω.fun_add (hψω.const_mul Cgrow)).mono'
      (stronglyMeasurable_eval_of_progressive hAnorm_prog ω)
      (Eventually.mono (ae_restrict_mem measurableSet_Icc) fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hadm.growth_bound (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω (ψ s.toNNReal ω)
  have hA_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      ‖A s.toNNReal ω (ψ s.toNNReal ω)‖ ^ q_exp) P := by
    have hsm := (hAnorm_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (hadm.integrable_integral_forcing.fun_add (hψ_int.const_mul Cgrow)).mono'
      hsm.aestronglyMeasurable ?_
    filter_upwards [hadm.ae_integrableOn_forcing, hψ_ae, hA_ae] with ω hfω hψω hAω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _),
      ← integral_const_mul, ← integral_add hfω (hψω.const_mul Cgrow)]
    exact setIntegral_mono_on hAω (hfω.fun_add (hψω.const_mul Cgrow)) measurableSet_Icc fun s hs ↦
      hadm.growth_bound (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω (ψ s.toNNReal ω)
  have hB_prog : IsStronglyProgressiveOn ℱ T (fun t ω ↦ B t ω (ψ t ω)) :=
    hadm.isStronglyProgressiveOn_diffusion_comp hψ_prog
  have hB_hs : ∀ t ≤ T, ∀ ω, (B t ω (ψ t ω)).IsHilbertSchmidt := fun _ ht ω ↦
    (hadm.isVariationalMonotone ht ω).isHilbertSchmidt _
  have hBsq_prog : IsStronglyProgressiveOn ℱ T
      (fun t ω ↦ (B t ω (ψ t ω)).hilbertSchmidtNorm ^ 2) :=
    isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hB_prog hB_hs
  have hB_pt : ∀ s ≤ T, ∀ ω, (B s ω (ψ s ω)).hilbertSchmidtNorm ^ 2 ≤
      K * ‖ι (ψ s ω)‖ ^ 2 + 3 * f s ω + (2 * Cgrow + 2) * ‖ψ s ω‖ ^ p := fun s hs ω ↦
    hilbertSchmidtNorm_sq_le_of_coercive_growth hp (hadm.forcing_nonneg hs ω)
      hadm.growthConst_nonneg (hadm.isVariationalCoercive hs ω)
      (hadm.growth_bound hs ω) (ψ s ω)
  have hB_ae : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ (B s.toNNReal ω (ψ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) := by
    filter_upwards [hιψ_ae, hadm.ae_integrableOn_forcing, hψ_ae] with ω hιω hfω hψω
    refine (((hιω.const_mul K).fun_add (hfω.const_mul 3)).fun_add
        (hψω.const_mul (2 * Cgrow + 2))).mono'
      (stronglyMeasurable_eval_of_progressive hBsq_prog ω)
      (Eventually.mono (ae_restrict_mem measurableSet_Icc) fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hB_pt s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  have hB_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      (B s.toNNReal ω (ψ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) P := by
    have hsm := (hBsq_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (((hιψ_int.const_mul K).fun_add (hadm.integrable_integral_forcing.const_mul 3)).fun_add
        (hψ_int.const_mul (2 * Cgrow + 2))).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hιψ_ae, hadm.ae_integrableOn_forcing, hψ_ae, hB_ae] with ω hιω hfω hψω hBω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _),
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hιω.const_mul K) (hfω.const_mul 3),
      ← integral_add ((hιω.const_mul K).fun_add (hfω.const_mul 3))
        (hψω.const_mul (2 * Cgrow + 2))]
    exact setIntegral_mono_on hBω
      (((hιω.const_mul K).fun_add (hfω.const_mul 3)).fun_add (hψω.const_mul (2 * Cgrow + 2)))
      measurableSet_Icc fun s hs ↦ hB_pt s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  exact ⟨hA_prog, hA_ae, hA_int, hB_prog, hB_hs, hB_ae, hB_int⟩

/-- Exponentially weighted dual pairing `e^{-Kt} g(t, ω) (w(t, ω))` is integrable on
`prodAmbMeasure P T` whenever `g ∈ L^q(V*)` and `w ∈ L^p(V)`. -/
private lemma integrable_exp_dual_pairing_prodAmb {Ω V : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {p : ℝ} (hp : 1 < p) (K : ℝ)
    {g : ℝ≥0 → Ω → StrongDual ℝ V} {w : ℝ≥0 → Ω → V}
    (hg_prog : IsStronglyProgressiveOn ℱ T g)
    (hg_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖g s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hg_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖g s.toNNReal ω‖ ^ (p / (p - 1))) P)
    (hw_prog : IsStronglyProgressiveOn ℱ T w)
    (hw_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖w s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hw_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖w s.toNNReal ω‖ ^ p) P) :
    Integrable (fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) * (g q.1.1 q.2 (w q.1.1 q.2)))
      (prodAmbMeasure P T) := by
  let q_exp : ℝ := p / (p - 1)
  let C_e : ℝ := max 1 (Real.exp (-K * (T : ℝ)))
  have hCe_nn : 0 ≤ C_e := le_trans zero_le_one (le_max_left _ _)
  have hpq : p.HolderConjugate q_exp := Real.holderConjugate_iff.mpr ⟨hp, by
    have hp1 : p - 1 ≠ 0 := by linarith
    have hp0 : p ≠ 0 := by linarith
    dsimp only [q_exp]; field_simp [hp0, hp1]; ring⟩
  have hq1 : (1 : ℝ) ≤ q_exp := (one_le_div (by linarith)).mpr (by linarith)
  have hpair_prog : IsStronglyProgressiveOn ℱ T
      (fun r ω ↦ Real.exp (-K * (r : ℝ)) * (g r ω (w r ω))) := fun t ht ↦
    (isStronglyProgressiveOn_exp_neg_mul ℱ T K t ht).mul
      (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
        ((hg_prog t ht).prodMk (hw_prog t ht)))
  have hpt : ∀ r ≤ T, ∀ ω,
      |Real.exp (-K * (r : ℝ)) * (g r ω (w r ω))| ≤
        C_e * (‖w r ω‖ ^ p + ‖g r ω‖ ^ q_exp) := fun r hr ω ↦ by
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hy := Real.young_inequality_of_nonneg (norm_nonneg (w r ω)) (norm_nonneg (g r ω)) hpq
    have h1 : ‖w r ω‖ ^ p / p ≤ ‖w r ω‖ ^ p :=
      div_le_self (Real.rpow_nonneg (norm_nonneg _) _) hp.le
    have h2 : ‖g r ω‖ ^ q_exp / q_exp ≤ ‖g r ω‖ ^ q_exp :=
      div_le_self (Real.rpow_nonneg (norm_nonneg _) _) hq1
    have hgw : |g r ω (w r ω)| ≤ ‖w r ω‖ ^ p + ‖g r ω‖ ^ q_exp := by
      have hle : |g r ω (w r ω)| ≤ ‖g r ω‖ * ‖w r ω‖ := (g r ω).le_opNorm (w r ω)
      linarith [mul_comm ‖g r ω‖ ‖w r ω‖]
    exact mul_le_mul (exp_neg_mul_le_max hr) hgw (abs_nonneg _) hCe_nn
  have h_ae : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ |Real.exp (-K * (s.toNNReal : ℝ)) * (g s.toNNReal ω (w s.toNNReal ω))|)
      (Icc (0 : ℝ) T) := by
    filter_upwards [hw_ae, hg_ae] with ω hwω hgω
    refine ((hwω.fun_add hgω).const_mul C_e).mono'
      (stronglyMeasurable_eval_of_progressive hpair_prog ω).norm
      (Eventually.mono (ae_restrict_mem measurableSet_Icc) fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hpt s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  have h_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      |Real.exp (-K * (s.toNNReal : ℝ)) * (g s.toNNReal ω (w s.toNNReal ω))|) P := by
    have hsm := (hpair_prog.norm.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine ((hw_int.fun_add hg_int).const_mul C_e).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hw_ae, hg_ae, h_ae] with ω hwω hgω hae
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
      ← integral_add hwω hgω, ← integral_const_mul]
    exact setIntegral_mono_on hae ((hwω.fun_add hgω).const_mul C_e) measurableSet_Icc fun s hs ↦
      hpt s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  exact (integrable_prodAmb_of_iterated_abs hpair_prog h_ae h_int).1

/-- Exponentially weighted Hilbert-space inner product `e^{-Kt} ⟪w₁, w₂⟫_ℝ` is integrable on
`prodAmbMeasure P T` whenever `w₁, w₂ ∈ L^2(H)`. -/
private lemma integrable_exp_inner_prodAmb {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} (K : ℝ)
    {w₁ w₂ : ℝ≥0 → Ω → E}
    (h₁_prog : IsStronglyProgressiveOn ℱ T w₁)
    (h₁_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖w₁ s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T))
    (h₁_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖w₁ s.toNNReal ω‖ ^ 2) P)
    (h₂_prog : IsStronglyProgressiveOn ℱ T w₂)
    (h₂_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖w₂ s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T))
    (h₂_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖w₂ s.toNNReal ω‖ ^ 2) P) :
    Integrable (fun q : Set.Iic T × Ω ↦
        Real.exp (-K * (q.1.1 : ℝ)) * ⟪w₁ q.1.1 q.2, w₂ q.1.1 q.2⟫_ℝ)
      (prodAmbMeasure P T) := by
  let C_e : ℝ := max 1 (Real.exp (-K * (T : ℝ)))
  have hCe_nn : 0 ≤ C_e := le_trans zero_le_one (le_max_left _ _)
  have hip_prog : IsStronglyProgressiveOn ℱ T
      (fun r ω ↦ Real.exp (-K * (r : ℝ)) * ⟪w₁ r ω, w₂ r ω⟫_ℝ) := fun t ht ↦
    (isStronglyProgressiveOn_exp_neg_mul ℱ T K t ht).mul
      (continuous_inner.comp_stronglyMeasurable ((h₁_prog t ht).prodMk (h₂_prog t ht)))
  have hpt : ∀ r ≤ T, ∀ ω,
      |Real.exp (-K * (r : ℝ)) * ⟪w₁ r ω, w₂ r ω⟫_ℝ| ≤
        C_e * (‖w₁ r ω‖ ^ 2 + ‖w₂ r ω‖ ^ 2) := fun r hr ω ↦ by
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hcs : |⟪w₁ r ω, w₂ r ω⟫_ℝ| ≤ ‖w₁ r ω‖ ^ 2 + ‖w₂ r ω‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm (w₁ r ω) (w₂ r ω)
      nlinarith [sq_nonneg (‖w₁ r ω‖ - ‖w₂ r ω‖)]
    exact mul_le_mul (exp_neg_mul_le_max hr) hcs (abs_nonneg _) hCe_nn
  have h_ae : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ |Real.exp (-K * (s.toNNReal : ℝ)) * ⟪w₁ s.toNNReal ω, w₂ s.toNNReal ω⟫_ℝ|)
      (Icc (0 : ℝ) T) := by
    filter_upwards [h₁_ae, h₂_ae] with ω h1ω h2ω
    refine ((h1ω.fun_add h2ω).const_mul C_e).mono'
      (stronglyMeasurable_eval_of_progressive hip_prog ω).norm
      (Eventually.mono (ae_restrict_mem measurableSet_Icc) fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hpt s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  have h_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      |Real.exp (-K * (s.toNNReal : ℝ)) * ⟪w₁ s.toNNReal ω, w₂ s.toNNReal ω⟫_ℝ|) P := by
    have hsm := (hip_prog.norm.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine ((h₁_int.fun_add h₂_int).const_mul C_e).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [h₁_ae, h₂_ae, h_ae] with ω h1ω h2ω hae
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
      ← integral_add h1ω h2ω, ← integral_const_mul]
    exact setIntegral_mono_on hae ((h1ω.fun_add h2ω).const_mul C_e) measurableSet_Icc fun s hs ↦
      hpt s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  exact (integrable_prodAmb_of_iterated_abs hip_prog h_ae h_int).1

end MintyHelpers

/-! ### Infinite-dimensional Minty inequality and operator identification -/

section InfiniteDimMinty

/-- **Infinite-dimensional Minty inequality**: for any strongly progressive test process
`ψ ∈ L^p(V)` with `ι ∘ ψ ∈ L^2(H)`, passing to the limit along the Galerkin subsequence from
`galerkin_infdim_weak_limit` yields the exponentially weighted monotonicity inequality on
`prodAmbMeasure P T`. -/
theorem galerkin_infdim_minty_ineq {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (e : HilbertBasis κ ℝ U) {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    {X₀ : Ω → H} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {un : ℕ → ℝ≥0 → Ω → V} {u : ℝ≥0 → Ω → V}
    {η : ℝ≥0 → Ω → StrongDual ℝ V} {Z : ℝ≥0 → Ω → (U →L[ℝ] H)}
    {I X : ℝ≥0 → Ω → H}
    (hun_prog : ∀ k, IsStronglyProgressiveOn ℱ T (un k))
    (hun_ae : ∀ k, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖un k s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hun_int : ∀ k, Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖un k s.toNNReal ω‖ ^ p) P)
    (hιun_ae : ∀ k, ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ ‖ι (un k s.toNNReal ω)‖ ^ 2) (Icc (0 : ℝ) T))
    (hιun_int : ∀ k, Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ι (un k s.toNNReal ω)‖ ^ 2) P)
    (hunT_lp : ∀ k, MemLp (fun ω ↦ ι (un k T ω)) 2 P)
    (hgal_exp_int : ∀ k, Integrable (fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
        (2 * A q.1.1 q.2 (un k q.1.1 q.2) (un k q.1.1 q.2) +
          ((galerkinProj ι (TopologicalSpace.denseSeq V) (φ k)).comp
            (B q.1.1 q.2 (un k q.1.1 q.2))).hilbertSchmidtNorm ^ 2 -
          K * ‖ι (un k q.1.1 q.2)‖ ^ 2)) (prodAmbMeasure P T))
    (hgal_exp_le : ∀ k,
      Real.exp (-K * (T : ℝ)) * (∫ ω, ‖ι (un k T ω)‖ ^ 2 ∂P) - (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) ≤
        ∫ q : Set.Iic T × Ω, Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * A q.1.1 q.2 (un k q.1.1 q.2) (un k q.1.1 q.2) +
            ((galerkinProj ι (TopologicalSpace.denseSeq V) (φ k)).comp
              (B q.1.1 q.2 (un k q.1.1 q.2))).hilbertSchmidtNorm ^ 2 -
            K * ‖ι (un k q.1.1 q.2)‖ ^ 2) ∂(prodAmbMeasure P T))
    (hu_prog : IsStronglyProgressiveOn ℱ T u)
    (hu_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hu_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P)
    (hιu_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ι (u s.toNNReal ω)‖ ^ 2) (Icc (0 : ℝ) T))
    (hιu_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ι (u s.toNNReal ω)‖ ^ 2) P)
    (hη_prog : IsStronglyProgressiveOn ℱ T η)
    (hη_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hη_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ (p / (p - 1))) P)
    (hIZ : IsCylindricalHSWienerIntegral ℱ P β e T Z I)
    (hX_sup : HasContinuousSupMoment ℱ P T 2 X)
    (hexp_X_int : Integrable (fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
        (2 * η q.1.1 q.2 (u q.1.1 q.2) + (Z q.1.1 q.2).hilbertSchmidtNorm ^ 2 -
          K * ‖ι (u q.1.1 q.2)‖ ^ 2)) (prodAmbMeasure P T))
    (hexp_X_prod :
      Real.exp (-K * (T : ℝ)) * (∫ ω, ‖X T ω‖ ^ 2 ∂P) - (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) =
        ∫ q : Set.Iic T × Ω, Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * η q.1.1 q.2 (u q.1.1 q.2) + (Z q.1.1 q.2).hilbertSchmidtNorm ^ 2 -
            K * ‖ι (u q.1.1 q.2)‖ ^ 2) ∂(prodAmbMeasure P T))
    (hweak_u : ∀ ψ : Set.Iic T × Ω → StrongDual ℝ V,
      MemLp ψ (ENNReal.ofReal (p / (p - 1))) (prodAmbMeasure P T) →
      Tendsto (fun k ↦ ∫ q, ψ q (un k q.1.1 q.2) ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ q, ψ q (u q.1.1 q.2) ∂(prodAmbMeasure P T))))
    (hweak_η : ∀ v : Set.Iic T × Ω → V,
      MemLp v (ENNReal.ofReal p) (prodAmbMeasure P T) →
      Tendsto (fun k ↦ ∫ q, A q.1.1 q.2 (un k q.1.1 q.2) (v q) ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ q, η q.1.1 q.2 (v q) ∂(prodAmbMeasure P T))))
    (hweak_Z : ∀ Ψ : ℝ≥0 → Ω → (U →L[ℝ] H), IsStronglyProgressiveOn ℱ T Ψ →
      (∀ t ≤ T, ∀ ω, (Ψ t ω).IsHilbertSchmidt) →
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Icc (0 : ℝ) T)) →
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P →
      Tendsto (fun k ↦ ∫ q,
          ⟪hsToColumns e ((galerkinProj ι (TopologicalSpace.denseSeq V) (φ k)).comp
              (B q.1.1 q.2 (un k q.1.1 q.2))),
            hsToColumns e (Ψ q.1.1 q.2)⟫_ℝ ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ q, ⟪hsToColumns e (Z q.1.1 q.2), hsToColumns e (Ψ q.1.1 q.2)⟫_ℝ
          ∂(prodAmbMeasure P T))))
    (hweak_H : ∀ w : ℝ≥0 → Ω → H, IsStronglyProgressiveOn ℱ T w →
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖w s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T)) →
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖w s.toNNReal ω‖ ^ 2) P →
      Tendsto (fun k ↦ ∫ q, ⟪ι (un k q.1.1 q.2), w q.1.1 q.2⟫_ℝ ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ q, ⟪ι (u q.1.1 q.2), w q.1.1 q.2⟫_ℝ ∂(prodAmbMeasure P T))))
    (hweak_XT : Tendsto (fun k ↦ ∫ ω, ⟪ι (un k T ω), X T ω⟫_ℝ ∂P) atTop
      (𝓝 (∫ ω, ‖X T ω‖ ^ 2 ∂P)))
    {ψ : ℝ≥0 → Ω → V} (hψ_prog : IsStronglyProgressiveOn ℱ T ψ)
    (hψ_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ψ s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hψ_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ψ s.toNNReal ω‖ ^ p) P)
    (hιψ_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ι (ψ s.toNNReal ω)‖ ^ 2) (Icc (0 : ℝ) T))
    (hιψ_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ι (ψ s.toNNReal ω)‖ ^ 2) P) :
    Integrable (fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
        (2 * (η q.1.1 q.2 - A q.1.1 q.2 (ψ q.1.1 q.2)) (u q.1.1 q.2 - ψ q.1.1 q.2) +
          ‖hsToColumns e (Z q.1.1 q.2) - hsToColumns e (B q.1.1 q.2 (ψ q.1.1 q.2))‖ ^ 2 -
          K * ‖ι (u q.1.1 q.2) - ι (ψ q.1.1 q.2)‖ ^ 2)) (prodAmbMeasure P T) ∧
    ∫ q : Set.Iic T × Ω, Real.exp (-K * (q.1.1 : ℝ)) *
        (2 * (η q.1.1 q.2 - A q.1.1 q.2 (ψ q.1.1 q.2)) (u q.1.1 q.2 - ψ q.1.1 q.2) +
          ‖hsToColumns e (Z q.1.1 q.2) - hsToColumns e (B q.1.1 q.2 (ψ q.1.1 q.2))‖ ^ 2 -
          K * ‖ι (u q.1.1 q.2) - ι (ψ q.1.1 q.2)‖ ^ 2) ∂(prodAmbMeasure P T) ≤ 0 := by
  let _ : IsProbabilityMeasure P := hadm.isNormalCylindricalBrownian.isProbabilityMeasure
  let μa : Measure (Set.Iic T × Ω) := prodAmbMeasure P T
  let d : ℕ → V := TopologicalSpace.denseSeq V
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq V
  have hp : 1 < p := hadm.one_lt_exp
  have hp_pos : 0 < p := by linarith
  let q_exp : ℝ := p / (p - 1)
  have hq_pos : 0 < q_exp := div_pos hp_pos (by linarith)
  let C_e : ℝ := max 1 (Real.exp (-K * (T : ℝ)))
  have hCe_nn : 0 ≤ C_e := le_trans zero_le_one (le_max_left _ _)
  have hexp_prog := isStronglyProgressiveOn_exp_neg_mul ℱ T K
  -- Drift & diffusion regularity for `ψ`
  obtain ⟨hAψ_prog, hAψ_ae, hAψ_int, hBψ_prog, hBψ_hs, hBψ_ae, hBψ_int⟩ :=
    integrable_drift_and_diffusion_of_memLp e hadm hψ_prog hψ_ae hψ_int hιψ_ae hιψ_int
  -- Exponentially weighted test processes for `hweak_η`, `hweak_u`, `hweak_Z`, `hweak_H`
  let v_test : Set.Iic T × Ω → V := fun q ↦ (2 * Real.exp (-K * (q.1.1 : ℝ))) • ψ q.1.1 q.2
  have hv_lp : MemLp v_test (ENNReal.ofReal p) μa := by
    have hψ_lp := (memLp_prog_and_amb_of_iterated_rpow hp_pos hψ_prog hψ_ae hψ_int).2
    have hsm : StronglyMeasurable v_test :=
      ((stronglyMeasurable_const.mul
        (hexp_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T))).smul
        (hψ_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)))
    refine (hψ_lp.norm.const_mul (2 * C_e)).mono' hsm.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    dsimp only [v_test]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg two_pos.le (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_neg_mul_le_max q.1.2) two_pos.le) (norm_nonneg _)
  let φ_test : Set.Iic T × Ω → StrongDual ℝ V :=
    fun q ↦ (2 * Real.exp (-K * (q.1.1 : ℝ))) • A q.1.1 q.2 (ψ q.1.1 q.2)
  have hφ_lp : MemLp φ_test (ENNReal.ofReal q_exp) μa := by
    have hAψ_lp := (memLp_prog_and_amb_of_iterated_rpow hq_pos hAψ_prog hAψ_ae hAψ_int).2
    have hsm : StronglyMeasurable φ_test :=
      ((stronglyMeasurable_const.mul
        (hexp_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T))).smul
        (hAψ_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)))
    refine (hAψ_lp.norm.const_mul (2 * C_e)).mono' hsm.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    dsimp only [φ_test]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg two_pos.le (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_neg_mul_le_max q.1.2) two_pos.le) (norm_nonneg _)
  let Ψ_test : ℝ≥0 → Ω → (U →L[ℝ] H) :=
    fun r ω ↦ Real.exp (-K * (r : ℝ)) • B r ω (ψ r ω)
  have hΨ_prog : IsStronglyProgressiveOn ℱ T Ψ_test := fun t ht ↦
    (hexp_prog t ht).smul (hBψ_prog t ht)
  have hΨ_hs : ∀ r ≤ T, ∀ ω, (Ψ_test r ω).IsHilbertSchmidt := fun r hr ω ↦
    isHilbertSchmidt_smul e _ (hBψ_hs r hr ω)
  have hΨ_ae : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ (Ψ_test s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) := by
    filter_upwards [hBψ_ae] with ω hBω
    refine (hBω.const_mul (C_e ^ 2)).mono'
      (stronglyMeasurable_eval_of_progressive
        (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hΨ_prog hΨ_hs) ω)
      (Eventually.mono (ae_restrict_mem measurableSet_Icc) fun s hs ↦ ?_)
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    rw [Real.norm_of_nonneg (sq_nonneg _), hilbertSchmidtNorm_sq_smul e _ (hBψ_hs _ hsT ω)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_nonneg _) (exp_neg_mul_le_max hsT) 2) (sq_nonneg _)
  have hΨ_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      (Ψ_test s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    have hsm := ((isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hΨ_prog
      hΨ_hs).stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (hBψ_int.const_mul (C_e ^ 2)).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hBψ_ae, hΨ_ae] with ω hBω hΨω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _),
      ← integral_const_mul]
    refine setIntegral_mono_on hΨω (hBω.const_mul (C_e ^ 2)) measurableSet_Icc fun s hs ↦ ?_
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    rw [hilbertSchmidtNorm_sq_smul e _ (hBψ_hs _ hsT ω)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_nonneg _) (exp_neg_mul_le_max hsT) 2) (sq_nonneg _)
  let w_test : ℝ≥0 → Ω → H := fun r ω ↦ Real.exp (-K * (r : ℝ)) • ι (ψ r ω)
  have hw_prog : IsStronglyProgressiveOn ℱ T w_test := fun t ht ↦
    (hexp_prog t ht).smul (hψ_prog.comp_continuous ι.continuous t ht)
  have hw_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖w_test s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T) := by
    filter_upwards [hιψ_ae] with ω hιω
    refine (hιω.const_mul (C_e ^ 2)).mono'
      (stronglyMeasurable_eval_of_progressive (hw_prog.comp_continuous (continuous_norm.pow 2)) ω)
      (Eventually.mono (ae_restrict_mem measurableSet_Icc) fun s hs ↦ ?_)
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [w_test]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_nonneg _) (exp_neg_mul_le_max hsT) 2) (sq_nonneg _)
  have hw_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖w_test s.toNNReal ω‖ ^ 2) P := by
    have hsm := ((hw_prog.comp_continuous
      (continuous_norm.pow 2)).stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (hιψ_int.const_mul (C_e ^ 2)).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hιψ_ae, hw_ae] with ω hιω hwω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _),
      ← integral_const_mul]
    refine setIntegral_mono_on hwω (hιω.const_mul (C_e ^ 2)) measurableSet_Icc fun s hs ↦ ?_
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    dsimp only [w_test]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_nonneg _) (exp_neg_mul_le_max hsT) 2) (sq_nonneg _)
  -- Constant-in-`k` integrability pieces on `μa`
  have hint_Aψψ : Integrable (fun q : Set.Iic T × Ω ↦
      Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2))) μa := by
    have h1 := (integrable_exp_dual_pairing_prodAmb hp K hAψ_prog hAψ_ae hAψ_int
      hψ_prog hψ_ae hψ_int).const_mul 2
    exact h1.congr (Eventually.of_forall fun q ↦ by ring)
  have hint_ιψψ : Integrable (fun q : Set.Iic T × Ω ↦
      Real.exp (-K * (q.1.1 : ℝ)) * (K * ‖ι (ψ q.1.1 q.2)‖ ^ 2)) μa := by
    have h1 := (integrable_exp_inner_prodAmb K (hψ_prog.comp_continuous ι.continuous)
      hιψ_ae hιψ_int (hψ_prog.comp_continuous ι.continuous) hιψ_ae hιψ_int).const_mul K
    exact h1.congr (Eventually.of_forall fun q ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq]; ring)
  have hBψ_col_ae : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ ‖hsToColumns e (B s.toNNReal ω (ψ s.toNNReal ω))‖ ^ 2) (Icc (0 : ℝ) T) :=
    hBψ_ae.mono fun ω hω ↦ hω.congr (Eventually.mono (ae_restrict_mem measurableSet_Icc)
      fun s hs ↦ by
        dsimp only
        rw [norm_hsToColumns e (hBψ_hs _ (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)])
  have hBψ_col_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      ‖hsToColumns e (B s.toNNReal ω (ψ s.toNNReal ω))‖ ^ 2) P :=
    hBψ_int.congr (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [norm_hsToColumns e (hBψ_hs _ (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)])
  have hint_Bψ_sq : Integrable (fun q : Set.Iic T × Ω ↦
      Real.exp (-K * (q.1.1 : ℝ)) * (B q.1.1 q.2 (ψ q.1.1 q.2)).hilbertSchmidtNorm ^ 2) μa := by
    have h1 := integrable_exp_inner_prodAmb K (hBψ_prog.comp_hsToColumns e hBψ_hs)
      hBψ_col_ae hBψ_col_int (hBψ_prog.comp_hsToColumns e hBψ_hs) hBψ_col_ae hBψ_col_int
    exact h1.congr (Eventually.of_forall fun q ↦ by
      dsimp only
      rw [real_inner_self_eq_norm_sq, norm_hsToColumns e (hBψ_hs _ q.1.2 q.2)])
  -- Per-`k` inequality comparing LHS(k) to RHS(k)
  let LHS : ℕ → ℝ := fun k ↦
    Real.exp (-K * (T : ℝ)) * (2 * (∫ ω, ⟪ι (un k T ω), X T ω⟫_ℝ ∂P) - ∫ ω, ‖X T ω‖ ^ 2 ∂P) -
      ∫ ω, ‖X₀ ω‖ ^ 2 ∂P
  let RHS : ℕ → ℝ := fun k ↦
    (∫ q, A q.1.1 q.2 (un k q.1.1 q.2) (v_test q) ∂μa) +
    (∫ q, φ_test q (un k q.1.1 q.2) ∂μa) -
    (∫ q, Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2)) ∂μa) +
    2 * (∫ q, ⟪hsToColumns e ((galerkinProj ι d (φ k)).comp (B q.1.1 q.2 (un k q.1.1 q.2))),
        hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ ∂μa) -
    (∫ q, Real.exp (-K * (q.1.1 : ℝ)) *
        ((galerkinProj ι d (φ k)).comp (B q.1.1 q.2 (ψ q.1.1 q.2))).hilbertSchmidtNorm ^ 2 ∂μa) -
    2 * K * (∫ q, ⟪ι (un k q.1.1 q.2), w_test q.1.1 q.2⟫_ℝ ∂μa) +
    (∫ q, Real.exp (-K * (q.1.1 : ℝ)) * (K * ‖ι (ψ q.1.1 q.2)‖ ^ 2) ∂μa)
  have hineq_k : ∀ k, LHS k ≤ RHS k := fun k ↦ by
    have hterm_le : 2 * (∫ ω, ⟪ι (un k T ω), X T ω⟫_ℝ ∂P) - ∫ ω, ‖X T ω‖ ^ 2 ∂P ≤
        ∫ ω, ‖ι (un k T ω)‖ ^ 2 ∂P := by
      have h1 : Integrable (fun ω ↦ ‖ι (un k T ω)‖ ^ 2) P := (hunT_lp k).norm.integrable_sq
      have h2 : Integrable (fun ω ↦ ‖X T ω‖ ^ 2) P := (hX_sup.memLp_eval le_rfl).norm.integrable_sq
      have h3 : Integrable (fun ω ↦ ⟪ι (un k T ω), X T ω⟫_ℝ) P :=
        integrable_inner_of_memLp_two (hunT_lp k) (hX_sup.memLp_eval le_rfl)
      have hnn : 0 ≤ ∫ ω, (‖ι (un k T ω)‖ ^ 2 - 2 * ⟪ι (un k T ω), X T ω⟫_ℝ + ‖X T ω‖ ^ 2) ∂P :=
        integral_nonneg fun ω ↦ show (0 : ℝ) ≤ _ by
          rw [← norm_sub_sq_real]; exact sq_nonneg _
      have hsub : Integrable (fun ω ↦ ‖ι (un k T ω)‖ ^ 2 - 2 * ⟪ι (un k T ω), X T ω⟫_ℝ) P :=
        h1.sub (h3.const_mul 2)
      rw [integral_add hsub h2, integral_sub h1 (h3.const_mul 2), integral_const_mul] at hnn
      linarith
    have hLHS_le_exp : LHS k ≤
        Real.exp (-K * (T : ℝ)) * (∫ ω, ‖ι (un k T ω)‖ ^ 2 ∂P) - ∫ ω, ‖X₀ ω‖ ^ 2 ∂P := by
      dsimp only [LHS]
      linarith [mul_le_mul_of_nonneg_left hterm_le (Real.exp_nonneg (-K * (T : ℝ)))]
    -- Integrability of the 7 summands for level `k`
    obtain ⟨hAk_prog, hAk_ae, hAk_int, hBk_prog, hBk_hs, hBk_ae, hBk_int⟩ :=
      integrable_drift_and_diffusion_of_memLp e hadm (hun_prog k) (hun_ae k) (hun_int k)
        (hιun_ae k) (hιun_int k)
    let Qk := galerkinProj ι d (φ k)
    have h1k : Integrable (fun q : Set.Iic T × Ω ↦ A q.1.1 q.2 (un k q.1.1 q.2) (v_test q)) μa := by
      have h := (integrable_exp_dual_pairing_prodAmb hp K hAk_prog hAk_ae hAk_int
        hψ_prog hψ_ae hψ_int).const_mul 2
      exact h.congr (Eventually.of_forall fun q ↦ by
        dsimp only [v_test]; rw [map_smul, smul_eq_mul]; ring)
    have h2k : Integrable (fun q : Set.Iic T × Ω ↦ φ_test q (un k q.1.1 q.2)) μa := by
      have h := (integrable_exp_dual_pairing_prodAmb hp K hAψ_prog hAψ_ae hAψ_int
        (hun_prog k) (hun_ae k) (hun_int k)).const_mul 2
      exact h.congr (Eventually.of_forall fun q ↦ by
        dsimp only [φ_test]; rw [smul_apply, smul_eq_mul]; ring)
    have hQkBk_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ Qk.comp (B r ω (un k r ω))) :=
      hBk_prog.comp_continuous
        (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := U) (F := H) (G := H)).continuous_right
    have hQkBk_hs : ∀ r ≤ T, ∀ ω, (Qk.comp (B r ω (un k r ω))).IsHilbertSchmidt := fun r hr ω ↦
      (hBk_hs r hr ω).comp_left Qk
    have hQkBk_col_ae : ∀ᵐ ω ∂P, IntegrableOn
        (fun s : ℝ ↦ ‖hsToColumns e (Qk.comp (B s.toNNReal ω (un k s.toNNReal ω)))‖ ^ 2)
        (Icc (0 : ℝ) T) := by
      filter_upwards [hBk_ae] with ω hBω
      refine hBω.mono'
        (stronglyMeasurable_eval_of_progressive
          ((hQkBk_prog.comp_hsToColumns e hQkBk_hs).comp_continuous (continuous_norm.pow 2)) ω)
        (Eventually.mono (ae_restrict_mem measurableSet_Icc) fun s hs ↦ ?_)
      have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_hsToColumns e (hQkBk_hs _ hsT ω)]
      exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        (isHilbertSchmidt_comp_left_of_norm_le_one (norm_galerkinProj_le_one ι d (φ k))
          (hBk_hs _ hsT ω)).2 2
    have hQkBk_col_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        ‖hsToColumns e (Qk.comp (B s.toNNReal ω (un k s.toNNReal ω)))‖ ^ 2) P := by
      have hsm := (((hQkBk_prog.comp_hsToColumns e hQkBk_hs).comp_continuous
        (continuous_norm.pow 2)).stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
      refine hBk_int.mono' hsm.aestronglyMeasurable ?_
      filter_upwards [hBk_ae, hQkBk_col_ae] with ω hBω hQω
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
      refine setIntegral_mono_on hQω hBω measurableSet_Icc fun s hs ↦ ?_
      have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
      rw [norm_hsToColumns e (hQkBk_hs _ hsT ω)]
      exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        (isHilbertSchmidt_comp_left_of_norm_le_one (norm_galerkinProj_le_one ι d (φ k))
          (hBk_hs _ hsT ω)).2 2
    have h4k : Integrable (fun q : Set.Iic T × Ω ↦
        2 * ⟪hsToColumns e (Qk.comp (B q.1.1 q.2 (un k q.1.1 q.2))),
          hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ) μa := by
      have h := (integrable_exp_inner_prodAmb K (hQkBk_prog.comp_hsToColumns e hQkBk_hs)
        hQkBk_col_ae hQkBk_col_int (hBψ_prog.comp_hsToColumns e hBψ_hs)
        hBψ_col_ae hBψ_col_int).const_mul 2
      exact h.congr (Eventually.of_forall fun q ↦ by
        dsimp only [Ψ_test]
        rw [hsToColumns_smul e _ (hBψ_hs _ q.1.2 q.2), real_inner_smul_right])
    have h5k : Integrable (fun q : Set.Iic T × Ω ↦
        Real.exp (-K * (q.1.1 : ℝ)) *
          (Qk.comp (B q.1.1 q.2 (ψ q.1.1 q.2))).hilbertSchmidtNorm ^ 2) μa := by
      have hQkBψ_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ Qk.comp (B r ω (ψ r ω))) :=
        hBψ_prog.comp_continuous
          (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := U) (F := H) (G := H)).continuous_right
      have hQkBψ_hs : ∀ r ≤ T, ∀ ω, (Qk.comp (B r ω (ψ r ω))).IsHilbertSchmidt := fun r hr ω ↦
        (hBψ_hs r hr ω).comp_left Qk
      have hsm : StronglyMeasurable (fun q : Set.Iic T × Ω ↦
          Real.exp (-K * (q.1.1 : ℝ)) *
            (Qk.comp (B q.1.1 q.2 (ψ q.1.1 q.2))).hilbertSchmidtNorm ^ 2) :=
        ((hexp_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)).mul
          ((isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hQkBψ_prog
            hQkBψ_hs).stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)))
      refine hint_Bψ_sq.mono' hsm.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
          (isHilbertSchmidt_comp_left_of_norm_le_one (norm_galerkinProj_le_one ι d (φ k))
            (hBψ_hs _ q.1.2 q.2)).2 2) (Real.exp_nonneg _)
    have h6k : Integrable (fun q : Set.Iic T × Ω ↦
        2 * K * ⟪ι (un k q.1.1 q.2), w_test q.1.1 q.2⟫_ℝ) μa := by
      have h := (integrable_exp_inner_prodAmb K ((hun_prog k).comp_continuous ι.continuous)
        (hιun_ae k) (hιun_int k) (hψ_prog.comp_continuous ι.continuous)
        hιψ_ae hιψ_int).const_mul (2 * K)
      exact h.congr (Eventually.of_forall fun q ↦ by
        dsimp only [w_test]; rw [real_inner_smul_right])
    have ha1 : Integrable (fun q ↦ A q.1.1 q.2 (un k q.1.1 q.2) (v_test q) +
        φ_test q (un k q.1.1 q.2)) μa := h1k.add h2k
    have ha2 : Integrable (fun q ↦ A q.1.1 q.2 (un k q.1.1 q.2) (v_test q) +
        φ_test q (un k q.1.1 q.2) -
        Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2))) μa :=
      ha1.sub hint_Aψψ
    have ha3 : Integrable (fun q ↦ A q.1.1 q.2 (un k q.1.1 q.2) (v_test q) +
        φ_test q (un k q.1.1 q.2) -
        Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2)) +
        2 * ⟪hsToColumns e (Qk.comp (B q.1.1 q.2 (un k q.1.1 q.2))),
          hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ) μa := ha2.add h4k
    have ha4 : Integrable (fun q ↦ A q.1.1 q.2 (un k q.1.1 q.2) (v_test q) +
        φ_test q (un k q.1.1 q.2) -
        Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2)) +
        2 * ⟪hsToColumns e (Qk.comp (B q.1.1 q.2 (un k q.1.1 q.2))),
          hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ -
        Real.exp (-K * (q.1.1 : ℝ)) *
          (Qk.comp (B q.1.1 q.2 (ψ q.1.1 q.2))).hilbertSchmidtNorm ^ 2) μa := ha3.sub h5k
    have ha5 : Integrable (fun q ↦ A q.1.1 q.2 (un k q.1.1 q.2) (v_test q) +
        φ_test q (un k q.1.1 q.2) -
        Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2)) +
        2 * ⟪hsToColumns e (Qk.comp (B q.1.1 q.2 (un k q.1.1 q.2))),
          hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ -
        Real.exp (-K * (q.1.1 : ℝ)) *
          (Qk.comp (B q.1.1 q.2 (ψ q.1.1 q.2))).hilbertSchmidtNorm ^ 2 -
        2 * K * ⟪ι (un k q.1.1 q.2), w_test q.1.1 q.2⟫_ℝ) μa := ha4.sub h6k
    have hRHS_comb : RHS k = ∫ q : Set.Iic T × Ω,
        (A q.1.1 q.2 (un k q.1.1 q.2) (v_test q) + φ_test q (un k q.1.1 q.2) -
          Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2)) +
          2 * ⟪hsToColumns e (Qk.comp (B q.1.1 q.2 (un k q.1.1 q.2))),
            hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ -
          Real.exp (-K * (q.1.1 : ℝ)) *
            (Qk.comp (B q.1.1 q.2 (ψ q.1.1 q.2))).hilbertSchmidtNorm ^ 2 -
          2 * K * ⟪ι (un k q.1.1 q.2), w_test q.1.1 q.2⟫_ℝ +
          Real.exp (-K * (q.1.1 : ℝ)) * (K * ‖ι (ψ q.1.1 q.2)‖ ^ 2)) ∂μa := by
      dsimp only [RHS, Qk]
      rw [integral_add ha5 hint_ιψψ, integral_sub ha4 h6k, integral_sub ha3 h5k,
        integral_add ha2 h4k, integral_sub ha1 hint_Aψψ, integral_add h1k h2k,
        integral_const_mul, integral_const_mul]
    refine hLHS_le_exp.trans ((hgal_exp_le k).trans ?_)
    rw [hRHS_comb]
    refine integral_mono (hgal_exp_int k) (ha5.add hint_ιψψ) fun q ↦ ?_
    have hmon := (hadm.isVariationalMonotone q.1.2 q.2).two_mul_sub_add_hilbertSchmidtNorm_sq_le
      (un k q.1.1 q.2) (ψ q.1.1 q.2)
    have hBk_q := hBk_hs q.1.1 q.1.2 q.2
    have hBψ_q := hBψ_hs q.1.1 q.1.2 q.2
    have hsub_hs := isHilbertSchmidt_sub e hBk_q hBψ_q
    have hproj_le : (Qk.comp (B q.1.1 q.2 (un k q.1.1 q.2) -
        B q.1.1 q.2 (ψ q.1.1 q.2))).hilbertSchmidtNorm ^ 2 ≤
        (B q.1.1 q.2 (un k q.1.1 q.2) - B q.1.1 q.2 (ψ q.1.1 q.2)).hilbertSchmidtNorm ^ 2 :=
      pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        (isHilbertSchmidt_comp_left_of_norm_le_one (norm_galerkinProj_le_one ι d (φ k))
          hsub_hs).2 2
    have hproj_exp : (Qk.comp (B q.1.1 q.2 (un k q.1.1 q.2) -
          B q.1.1 q.2 (ψ q.1.1 q.2))).hilbertSchmidtNorm ^ 2 =
        (Qk.comp (B q.1.1 q.2 (un k q.1.1 q.2))).hilbertSchmidtNorm ^ 2 -
          2 * ⟪hsToColumns e (Qk.comp (B q.1.1 q.2 (un k q.1.1 q.2))),
            hsToColumns e (B q.1.1 q.2 (ψ q.1.1 q.2))⟫_ℝ +
          (Qk.comp (B q.1.1 q.2 (ψ q.1.1 q.2))).hilbertSchmidtNorm ^ 2 := by
      rw [ContinuousLinearMap.comp_sub,
        ← norm_hsToColumns e (isHilbertSchmidt_sub e (hBk_q.comp_left Qk) (hBψ_q.comp_left Qk)),
        hsToColumns_sub e (hBk_q.comp_left Qk) (hBψ_q.comp_left Qk),
        norm_sub_sq_real, norm_hsToColumns e (hBk_q.comp_left Qk),
        norm_hsToColumns e (hBψ_q.comp_left Qk),
        inner_hsToColumns_galerkinProj e ι d (φ k) hBk_q hBψ_q]
    have hA_exp : (A q.1.1 q.2 (un k q.1.1 q.2) - A q.1.1 q.2 (ψ q.1.1 q.2))
          (un k q.1.1 q.2 - ψ q.1.1 q.2) =
        A q.1.1 q.2 (un k q.1.1 q.2) (un k q.1.1 q.2) -
          A q.1.1 q.2 (un k q.1.1 q.2) (ψ q.1.1 q.2) -
          A q.1.1 q.2 (ψ q.1.1 q.2) (un k q.1.1 q.2) +
          A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2) := by
      simp only [sub_apply, map_sub]; ring
    have hι_exp : ‖ι (un k q.1.1 q.2 - ψ q.1.1 q.2)‖ ^ 2 =
        ‖ι (un k q.1.1 q.2)‖ ^ 2 - 2 * ⟪ι (un k q.1.1 q.2), ι (ψ q.1.1 q.2)⟫_ℝ +
          ‖ι (ψ q.1.1 q.2)‖ ^ 2 := by
      rw [map_sub, norm_sub_sq_real]
    have hcore : 2 * A q.1.1 q.2 (un k q.1.1 q.2) (un k q.1.1 q.2) +
          (Qk.comp (B q.1.1 q.2 (un k q.1.1 q.2))).hilbertSchmidtNorm ^ 2 -
          K * ‖ι (un k q.1.1 q.2)‖ ^ 2 ≤
        2 * A q.1.1 q.2 (un k q.1.1 q.2) (ψ q.1.1 q.2) +
          2 * A q.1.1 q.2 (ψ q.1.1 q.2) (un k q.1.1 q.2) -
          2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2) +
          2 * ⟪hsToColumns e (Qk.comp (B q.1.1 q.2 (un k q.1.1 q.2))),
            hsToColumns e (B q.1.1 q.2 (ψ q.1.1 q.2))⟫_ℝ -
          (Qk.comp (B q.1.1 q.2 (ψ q.1.1 q.2))).hilbertSchmidtNorm ^ 2 -
          2 * K * ⟪ι (un k q.1.1 q.2), ι (ψ q.1.1 q.2)⟫_ℝ +
          K * ‖ι (ψ q.1.1 q.2)‖ ^ 2 := by
      rw [hA_exp, hι_exp] at hmon
      linarith [hmon, hproj_le, hproj_exp]
    have hmul := mul_le_mul_of_nonneg_left hcore (Real.exp_nonneg (-K * (q.1.1 : ℝ)))
    have hrew : Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * A q.1.1 q.2 (un k q.1.1 q.2) (ψ q.1.1 q.2) +
            2 * A q.1.1 q.2 (ψ q.1.1 q.2) (un k q.1.1 q.2) -
            2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2) +
            2 * ⟪hsToColumns e (Qk.comp (B q.1.1 q.2 (un k q.1.1 q.2))),
              hsToColumns e (B q.1.1 q.2 (ψ q.1.1 q.2))⟫_ℝ -
            (Qk.comp (B q.1.1 q.2 (ψ q.1.1 q.2))).hilbertSchmidtNorm ^ 2 -
            2 * K * ⟪ι (un k q.1.1 q.2), ι (ψ q.1.1 q.2)⟫_ℝ +
            K * ‖ι (ψ q.1.1 q.2)‖ ^ 2) =
        A q.1.1 q.2 (un k q.1.1 q.2) (v_test q) + φ_test q (un k q.1.1 q.2) -
          Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2)) +
          2 * ⟪hsToColumns e (Qk.comp (B q.1.1 q.2 (un k q.1.1 q.2))),
            hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ -
          Real.exp (-K * (q.1.1 : ℝ)) *
            (Qk.comp (B q.1.1 q.2 (ψ q.1.1 q.2))).hilbertSchmidtNorm ^ 2 -
          2 * K * ⟪ι (un k q.1.1 q.2), w_test q.1.1 q.2⟫_ℝ +
          Real.exp (-K * (q.1.1 : ℝ)) * (K * ‖ι (ψ q.1.1 q.2)‖ ^ 2) := by
      dsimp only [v_test, φ_test, Ψ_test, w_test]
      rw [map_smul, smul_eq_mul, smul_apply, smul_eq_mul,
        hsToColumns_smul e _ hBψ_q, real_inner_smul_right, real_inner_smul_right]
      ring
    linarith
  -- Pass `k → ∞` on both `LHS` and `RHS`
  have hlim_LHS : Tendsto LHS atTop
      (𝓝 (Real.exp (-K * (T : ℝ)) * (∫ ω, ‖X T ω‖ ^ 2 ∂P) - ∫ ω, ‖X₀ ω‖ ^ 2 ∂P)) := by
    have h2 : Tendsto LHS atTop (𝓝 (Real.exp (-K * (T : ℝ)) *
        (2 * (∫ ω, ‖X T ω‖ ^ 2 ∂P) - ∫ ω, ‖X T ω‖ ^ 2 ∂P) - ∫ ω, ‖X₀ ω‖ ^ 2 ∂P)) :=
      (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hweak_XT).sub tendsto_const_nhds)).sub
        tendsto_const_nhds
    have heq : Real.exp (-K * (T : ℝ)) * (2 * (∫ ω, ‖X T ω‖ ^ 2 ∂P) - ∫ ω, ‖X T ω‖ ^ 2 ∂P) -
        ∫ ω, ‖X₀ ω‖ ^ 2 ∂P =
        Real.exp (-K * (T : ℝ)) * (∫ ω, ‖X T ω‖ ^ 2 ∂P) - ∫ ω, ‖X₀ ω‖ ^ 2 ∂P := by ring
    rwa [heq] at h2
  have hlim_RHS : Tendsto RHS atTop
      (𝓝 ((∫ q, η q.1.1 q.2 (v_test q) ∂μa) +
        (∫ q, φ_test q (u q.1.1 q.2) ∂μa) -
        (∫ q, Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2)) ∂μa) +
        2 * (∫ q, ⟪hsToColumns e (Z q.1.1 q.2), hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ ∂μa) -
        (∫ q, Real.exp (-K * (q.1.1 : ℝ)) *
          (B q.1.1 q.2 (ψ q.1.1 q.2)).hilbertSchmidtNorm ^ 2 ∂μa) -
        2 * K * (∫ q, ⟪ι (u q.1.1 q.2), w_test q.1.1 q.2⟫_ℝ ∂μa) +
        (∫ q, Real.exp (-K * (q.1.1 : ℝ)) * (K * ‖ι (ψ q.1.1 q.2)‖ ^ 2) ∂μa))) := by
    have ht5 := (tendsto_integral_hilbertSchmidtNorm_sq_galerkinProj e ι d hd
      hadm.denseRange_embed K hBψ_prog hBψ_hs hBψ_ae hBψ_int).comp hφ.tendsto_atTop
    exact (((((((hweak_η v_test hv_lp).add (hweak_u φ_test hφ_lp)).sub tendsto_const_nhds).add
      (tendsto_const_nhds.mul (hweak_Z Ψ_test hΨ_prog hΨ_hs hΨ_ae hΨ_int))).sub ht5).sub
      (tendsto_const_nhds.mul (hweak_H w_test hw_prog hw_ae hw_int))).add tendsto_const_nhds)
  have hle_lim := le_of_tendsto_of_tendsto hlim_LHS hlim_RHS (Eventually.of_forall hineq_k)
  -- Recombine the limit inequality into the Minty integral
  have hl1 : Integrable (fun q : Set.Iic T × Ω ↦ η q.1.1 q.2 (v_test q)) μa := by
    have h := (integrable_exp_dual_pairing_prodAmb hp K hη_prog hη_ae hη_int
      hψ_prog hψ_ae hψ_int).const_mul 2
    exact h.congr (Eventually.of_forall fun q ↦ by
      dsimp only [v_test]; rw [map_smul, smul_eq_mul]; ring)
  have hl2 : Integrable (fun q : Set.Iic T × Ω ↦ φ_test q (u q.1.1 q.2)) μa := by
    have h := (integrable_exp_dual_pairing_prodAmb hp K hAψ_prog hAψ_ae hAψ_int
      hu_prog hu_ae hu_int).const_mul 2
    exact h.congr (Eventually.of_forall fun q ↦ by
      dsimp only [φ_test]; rw [smul_apply, smul_eq_mul]; ring)
  have hl4 : Integrable (fun q : Set.Iic T × Ω ↦
      2 * ⟪hsToColumns e (Z q.1.1 q.2), hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ) μa := by
    have hZ_hs : ∀ r ≤ T, ∀ ω, (Z r ω).IsHilbertSchmidt := fun _ hr ω ↦ hIZ.isHilbertSchmidt hr ω
    have h := (integrable_exp_inner_prodAmb K (hIZ.isStronglyProgressiveOn.comp_hsToColumns e hZ_hs)
      (hIZ.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun ω hω ↦ hω.congr
        (Eventually.mono (ae_restrict_mem measurableSet_Icc) fun s hs ↦ by
          dsimp only
          rw [norm_hsToColumns e (hZ_hs _ (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)]))
      (hIZ.integrable_integral_hilbertSchmidtNorm_sq.congr (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          rw [norm_hsToColumns e (hZ_hs _ (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)]))
      (hBψ_prog.comp_hsToColumns e hBψ_hs) hBψ_col_ae hBψ_col_int).const_mul 2
    exact h.congr (Eventually.of_forall fun q ↦ by
      dsimp only [Ψ_test]
      rw [hsToColumns_smul e _ (hBψ_hs _ q.1.2 q.2), real_inner_smul_right])
  have hl6 : Integrable (fun q : Set.Iic T × Ω ↦
      2 * K * ⟪ι (u q.1.1 q.2), w_test q.1.1 q.2⟫_ℝ) μa := by
    have h := (integrable_exp_inner_prodAmb K (hu_prog.comp_continuous ι.continuous)
      hιu_ae hιu_int (hψ_prog.comp_continuous ι.continuous)
      hιψ_ae hιψ_int).const_mul (2 * K)
    exact h.congr (Eventually.of_forall fun q ↦ by
      dsimp only [w_test]; rw [real_inner_smul_right])
  have ha1 : Integrable (fun q ↦ η q.1.1 q.2 (v_test q) + φ_test q (u q.1.1 q.2)) μa :=
    hl1.add hl2
  have ha2 : Integrable (fun q ↦ η q.1.1 q.2 (v_test q) + φ_test q (u q.1.1 q.2) -
      Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2))) μa :=
    ha1.sub hint_Aψψ
  have ha3 : Integrable (fun q ↦ η q.1.1 q.2 (v_test q) + φ_test q (u q.1.1 q.2) -
      Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2)) +
      2 * ⟪hsToColumns e (Z q.1.1 q.2), hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ) μa :=
    ha2.add hl4
  have ha4 : Integrable (fun q ↦ η q.1.1 q.2 (v_test q) + φ_test q (u q.1.1 q.2) -
      Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2)) +
      2 * ⟪hsToColumns e (Z q.1.1 q.2), hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ -
      Real.exp (-K * (q.1.1 : ℝ)) * (B q.1.1 q.2 (ψ q.1.1 q.2)).hilbertSchmidtNorm ^ 2) μa :=
    ha3.sub hint_Bψ_sq
  have ha5 : Integrable (fun q ↦ η q.1.1 q.2 (v_test q) + φ_test q (u q.1.1 q.2) -
      Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2)) +
      2 * ⟪hsToColumns e (Z q.1.1 q.2), hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ -
      Real.exp (-K * (q.1.1 : ℝ)) * (B q.1.1 q.2 (ψ q.1.1 q.2)).hilbertSchmidtNorm ^ 2 -
      2 * K * ⟪ι (u q.1.1 q.2), w_test q.1.1 q.2⟫_ℝ) μa := ha4.sub hl6
  have hR_int : Integrable (fun q : Set.Iic T × Ω ↦
      η q.1.1 q.2 (v_test q) + φ_test q (u q.1.1 q.2) -
        Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2)) +
        2 * ⟪hsToColumns e (Z q.1.1 q.2), hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ -
        Real.exp (-K * (q.1.1 : ℝ)) * (B q.1.1 q.2 (ψ q.1.1 q.2)).hilbertSchmidtNorm ^ 2 -
        2 * K * ⟪ι (u q.1.1 q.2), w_test q.1.1 q.2⟫_ℝ +
        Real.exp (-K * (q.1.1 : ℝ)) * (K * ‖ι (ψ q.1.1 q.2)‖ ^ 2)) μa :=
    ha5.add hint_ιψψ
  have hR_eq : (∫ q, η q.1.1 q.2 (v_test q) ∂μa) +
      (∫ q, φ_test q (u q.1.1 q.2) ∂μa) -
      (∫ q, Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2)) ∂μa) +
      2 * (∫ q, ⟪hsToColumns e (Z q.1.1 q.2), hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ ∂μa) -
      (∫ q, Real.exp (-K * (q.1.1 : ℝ)) * (B q.1.1 q.2 (ψ q.1.1 q.2)).hilbertSchmidtNorm ^ 2 ∂μa) -
      2 * K * (∫ q, ⟪ι (u q.1.1 q.2), w_test q.1.1 q.2⟫_ℝ ∂μa) +
      (∫ q, Real.exp (-K * (q.1.1 : ℝ)) * (K * ‖ι (ψ q.1.1 q.2)‖ ^ 2) ∂μa) =
      ∫ q : Set.Iic T × Ω,
        (η q.1.1 q.2 (v_test q) + φ_test q (u q.1.1 q.2) -
          Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2)) +
          2 * ⟪hsToColumns e (Z q.1.1 q.2), hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ -
          Real.exp (-K * (q.1.1 : ℝ)) * (B q.1.1 q.2 (ψ q.1.1 q.2)).hilbertSchmidtNorm ^ 2 -
          2 * K * ⟪ι (u q.1.1 q.2), w_test q.1.1 q.2⟫_ℝ +
          Real.exp (-K * (q.1.1 : ℝ)) * (K * ‖ι (ψ q.1.1 q.2)‖ ^ 2)) ∂μa := by
    rw [integral_add ha5 hint_ιψψ, integral_sub ha4 hl6, integral_sub ha3 hint_Bψ_sq,
      integral_add ha2 hl4, integral_sub ha1 hint_Aψψ, integral_add hl1 hl2,
      integral_const_mul, integral_const_mul]
  have hdiff_eq : (fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
        (2 * η q.1.1 q.2 (u q.1.1 q.2) + (Z q.1.1 q.2).hilbertSchmidtNorm ^ 2 -
          K * ‖ι (u q.1.1 q.2)‖ ^ 2) -
        (η q.1.1 q.2 (v_test q) + φ_test q (u q.1.1 q.2) -
          Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2)) +
          2 * ⟪hsToColumns e (Z q.1.1 q.2), hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ -
          Real.exp (-K * (q.1.1 : ℝ)) * (B q.1.1 q.2 (ψ q.1.1 q.2)).hilbertSchmidtNorm ^ 2 -
          2 * K * ⟪ι (u q.1.1 q.2), w_test q.1.1 q.2⟫_ℝ +
          Real.exp (-K * (q.1.1 : ℝ)) * (K * ‖ι (ψ q.1.1 q.2)‖ ^ 2))) =
      fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
        (2 * (η q.1.1 q.2 - A q.1.1 q.2 (ψ q.1.1 q.2)) (u q.1.1 q.2 - ψ q.1.1 q.2) +
          ‖hsToColumns e (Z q.1.1 q.2) - hsToColumns e (B q.1.1 q.2 (ψ q.1.1 q.2))‖ ^ 2 -
          K * ‖ι (u q.1.1 q.2) - ι (ψ q.1.1 q.2)‖ ^ 2) := by
    ext q
    dsimp only [v_test, φ_test, Ψ_test, w_test]
    rw [map_smul, smul_eq_mul, smul_apply, smul_eq_mul,
      hsToColumns_smul e _ (hBψ_hs _ q.1.2 q.2), real_inner_smul_right, real_inner_smul_right,
      norm_sub_sq_real, norm_sub_sq_real,
      norm_hsToColumns e (hIZ.isHilbertSchmidt q.1.2 q.2),
      norm_hsToColumns e (hBψ_hs _ q.1.2 q.2)]
    simp only [sub_apply, map_sub]
    ring
  have hminty_int : Integrable (fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
      (2 * (η q.1.1 q.2 - A q.1.1 q.2 (ψ q.1.1 q.2)) (u q.1.1 q.2 - ψ q.1.1 q.2) +
        ‖hsToColumns e (Z q.1.1 q.2) - hsToColumns e (B q.1.1 q.2 (ψ q.1.1 q.2))‖ ^ 2 -
        K * ‖ι (u q.1.1 q.2) - ι (ψ q.1.1 q.2)‖ ^ 2)) μa := by
    rw [← hdiff_eq]; exact hexp_X_int.sub hR_int
  refine ⟨hminty_int, ?_⟩
  rw [hexp_X_prod, hR_eq] at hle_lim
  have hsub_le : (∫ q, (Real.exp (-K * (q.1.1 : ℝ)) *
      (2 * η q.1.1 q.2 (u q.1.1 q.2) + (Z q.1.1 q.2).hilbertSchmidtNorm ^ 2 -
        K * ‖ι (u q.1.1 q.2)‖ ^ 2) -
      (η q.1.1 q.2 (v_test q) + φ_test q (u q.1.1 q.2) -
        Real.exp (-K * (q.1.1 : ℝ)) * (2 * A q.1.1 q.2 (ψ q.1.1 q.2) (ψ q.1.1 q.2)) +
        2 * ⟪hsToColumns e (Z q.1.1 q.2), hsToColumns e (Ψ_test q.1.1 q.2)⟫_ℝ -
        Real.exp (-K * (q.1.1 : ℝ)) * (B q.1.1 q.2 (ψ q.1.1 q.2)).hilbertSchmidtNorm ^ 2 -
        2 * K * ⟪ι (u q.1.1 q.2), w_test q.1.1 q.2⟫_ℝ +
        Real.exp (-K * (q.1.1 : ℝ)) * (K * ‖ι (ψ q.1.1 q.2)‖ ^ 2))) ∂μa) ≤ 0 := by
    rw [integral_sub hexp_X_int hR_int]; linarith
  rwa [hdiff_eq] at hsub_le

/-- **Infinite-dimensional Minty identification**: from the Minty inequality for every test process
`ψ`, identifies `Z = B(u)` and `η = A(u)` almost everywhere with respect to `prodAmbMeasure P T`. -/
theorem galerkin_infdim_minty {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (e : HilbertBasis κ ℝ U) {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    {u : ℝ≥0 → Ω → V} {η : ℝ≥0 → Ω → StrongDual ℝ V}
    {Z : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hu_prog : IsStronglyProgressiveOn ℱ T u)
    (hu_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hu_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P)
    (hιu_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ι (u s.toNNReal ω)‖ ^ 2) (Icc (0 : ℝ) T))
    (hιu_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ι (u s.toNNReal ω)‖ ^ 2) P)
    (hη_prog : IsStronglyProgressiveOn ℱ T η)
    (hη_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hη_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ (p / (p - 1))) P)
    (hIZ : IsCylindricalHSWienerIntegral ℱ P β e T Z I)
    (hminty : ∀ (ψ : ℝ≥0 → Ω → V), IsStronglyProgressiveOn ℱ T ψ →
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ψ s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T)) →
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ψ s.toNNReal ω‖ ^ p) P →
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ι (ψ s.toNNReal ω)‖ ^ 2) (Icc (0 : ℝ) T)) →
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ι (ψ s.toNNReal ω)‖ ^ 2) P →
      Integrable (fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * (η q.1.1 q.2 - A q.1.1 q.2 (ψ q.1.1 q.2)) (u q.1.1 q.2 - ψ q.1.1 q.2) +
            ‖hsToColumns e (Z q.1.1 q.2) - hsToColumns e (B q.1.1 q.2 (ψ q.1.1 q.2))‖ ^ 2 -
            K * ‖ι (u q.1.1 q.2) - ι (ψ q.1.1 q.2)‖ ^ 2)) (prodAmbMeasure P T) ∧
      ∫ q : Set.Iic T × Ω, Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * (η q.1.1 q.2 - A q.1.1 q.2 (ψ q.1.1 q.2)) (u q.1.1 q.2 - ψ q.1.1 q.2) +
            ‖hsToColumns e (Z q.1.1 q.2) - hsToColumns e (B q.1.1 q.2 (ψ q.1.1 q.2))‖ ^ 2 -
            K * ‖ι (u q.1.1 q.2) - ι (ψ q.1.1 q.2)‖ ^ 2) ∂(prodAmbMeasure P T) ≤ 0) :
    (∀ᵐ q : Set.Iic T × Ω ∂(prodAmbMeasure P T), Z q.1.1 q.2 = B q.1.1 q.2 (u q.1.1 q.2)) ∧
    (∀ᵐ q : Set.Iic T × Ω ∂(prodAmbMeasure P T), η q.1.1 q.2 = A q.1.1 q.2 (u q.1.1 q.2)) := by
  let _ : IsProbabilityMeasure P := hadm.isNormalCylindricalBrownian.isProbabilityMeasure
  let μa : Measure (Set.Iic T × Ω) := prodAmbMeasure P T
  let _ : IsFiniteMeasure μa := isFiniteMeasure_prodAmbMeasure P T
  let μp : @Measure (Set.Iic T × Ω) (progMeasurableSpace ℱ T) := progMeasure ℱ P T
  let _ : @IsFiniteMeasure _ (progMeasurableSpace ℱ T) μp := isFiniteMeasure_progMeasure ℱ P T
  have hp : 1 < p := hadm.one_lt_exp
  have hp_pos : 0 < p := by linarith
  let q_exp : ℝ := p / (p - 1)
  have hq_gt : 1 < q_exp := by dsimp only [q_exp]; rw [one_lt_div (by linarith)]; linarith
  let C_e : ℝ := max 1 (Real.exp (-K * (T : ℝ)))
  have hCe_nn : 0 ≤ C_e := le_trans zero_le_one (le_max_left _ _)
  -- Step 1: Identify `Z = B(u)` by plugging `ψ = u`
  have hZ_eq_Bu : ∀ᵐ q : Set.Iic T × Ω ∂μa, Z q.1.1 q.2 = B q.1.1 q.2 (u q.1.1 q.2) := by
    obtain ⟨hint_u, hle_u⟩ := hminty u hu_prog hu_ae hu_int hιu_ae hιu_int
    have hsimp : (fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) (u q.1.1 q.2 - u q.1.1 q.2) +
            ‖hsToColumns e (Z q.1.1 q.2) - hsToColumns e (B q.1.1 q.2 (u q.1.1 q.2))‖ ^ 2 -
            K * ‖ι (u q.1.1 q.2) - ι (u q.1.1 q.2)‖ ^ 2)) =
        fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
          ‖hsToColumns e (Z q.1.1 q.2) - hsToColumns e (B q.1.1 q.2 (u q.1.1 q.2))‖ ^ 2 := by
      ext q; simp
    rw [hsimp] at hint_u hle_u
    have hnn : ∀ q : Set.Iic T × Ω, 0 ≤ Real.exp (-K * (q.1.1 : ℝ)) *
        ‖hsToColumns e (Z q.1.1 q.2) - hsToColumns e (B q.1.1 q.2 (u q.1.1 q.2))‖ ^ 2 :=
      fun q ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
    have hzero : ∫ q, Real.exp (-K * (q.1.1 : ℝ)) *
        ‖hsToColumns e (Z q.1.1 q.2) - hsToColumns e (B q.1.1 q.2 (u q.1.1 q.2))‖ ^ 2 ∂μa = 0 :=
      le_antisymm hle_u (integral_nonneg hnn)
    have hae0 := (integral_eq_zero_iff_of_nonneg hnn hint_u).mp hzero
    filter_upwards [hae0] with q hq
    have hsq0 : ‖hsToColumns e (Z q.1.1 q.2) - hsToColumns e (B q.1.1 q.2 (u q.1.1 q.2))‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hq).resolve_left (Real.exp_pos _).ne'
    have hcol : hsToColumns e (Z q.1.1 q.2) = hsToColumns e (B q.1.1 q.2 (u q.1.1 q.2)) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    have hcolOp := congrArg e.columnOperator hcol
    rwa [columnOperator_hsToColumns e (hIZ.isHilbertSchmidt q.1.2 q.2),
      columnOperator_hsToColumns e
        ((hadm.isVariationalMonotone q.1.2 q.2).isHilbertSchmidt (u q.1.1 q.2))] at hcolOp
  -- Step 2: Identify `η = A(u)` via hemicontinuity along `ψ_m = u - ε_m • (1_W v)`
  obtain ⟨hAu_prog, hAu_ae, hAu_int, _, _, _, _⟩ :=
    integrable_drift_and_diffusion_of_memLp e hadm hu_prog hu_ae hu_int hιu_ae hιu_int
  have h_u_p_int : Integrable (fun q : Set.Iic T × Ω ↦ ‖u q.1.1 q.2‖ ^ p) μa := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ‖u r ω‖ ^ p) :=
      hu_prog.comp_continuous (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le)
    exact (integrable_prodAmb_of_iterated_abs hprog
      (hu_ae.mono fun _ h ↦ h.abs)
      (hu_int.congr (Eventually.of_forall fun _ ↦
        setIntegral_congr_fun measurableSet_Icc fun _ _ ↦
          (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm))).1
  have h_η_q_int : Integrable (fun q : Set.Iic T × Ω ↦ ‖η q.1.1 q.2‖ ^ q_exp) μa := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ‖η r ω‖ ^ q_exp) :=
      hη_prog.comp_continuous (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith))
    exact (integrable_prodAmb_of_iterated_abs hprog
      (hη_ae.mono fun _ h ↦ h.abs)
      (hη_int.congr (Eventually.of_forall fun _ ↦
        setIntegral_congr_fun measurableSet_Icc fun _ _ ↦
          (abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm))).1
  have h_f_int : Integrable (fun q : Set.Iic T × Ω ↦ f q.1.1 q.2) μa :=
    (integrable_prodAmb_of_iterated_abs hadm.isStronglyProgressiveOn_forcing
      (hadm.ae_integrableOn_forcing.mono fun _ h ↦ h.abs)
      (hadm.integrable_integral_forcing.congr (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦
          (abs_of_nonneg (hadm.forcing_nonneg
            (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)).symm))).1
  have hset_le : ∀ (v : V) (W : Set (Set.Iic T × Ω)),
      MeasurableSet[progMeasurableSpace ℱ T] W →
      ∫ q in W, Real.exp (-K * (q.1.1 : ℝ)) *
        (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) v ∂μp ≤ 0 := by
    intro v W hW
    let w : ℝ≥0 → Ω → V := fun r ω ↦ if hr : r ≤ T then W.indicator (fun _ ↦ v) (⟨r, hr⟩, ω) else 0
    have hw_prog : IsStronglyProgressiveOn ℱ T w :=
      isStronglyProgressiveOn_of_stronglyMeasurable_prog (stronglyMeasurable_const.indicator hW)
    have hw_norm_le : ∀ r ω, ‖w r ω‖ ≤ ‖v‖ := fun r ω ↦ by
      dsimp only [w]; split_ifs with hr
      · by_cases hm : (⟨r, Set.mem_Iic.mpr hr⟩, ω) ∈ W <;> simp [hm, norm_nonneg]
      · simp [norm_nonneg]
    have hιw_norm_le : ∀ r ω, ‖ι (w r ω)‖ ≤ ‖ι v‖ := fun r ω ↦ by
      dsimp only [w]; split_ifs with hr
      · by_cases hm : (⟨r, Set.mem_Iic.mpr hr⟩, ω) ∈ W <;> simp [hm, norm_nonneg]
      · simp [norm_nonneg]
    let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
    have hε_pos : ∀ m, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity
    have hε_le1 : ∀ m, ε m ≤ 1 := fun m ↦ by
      dsimp only [ε]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hε_lim : Tendsto ε atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_inv_atTop_zero.comp h1
    let ψm : ℕ → ℝ≥0 → Ω → V := fun m r ω ↦ u r ω - ε m • w r ω
    have hψm_prog : ∀ m, IsStronglyProgressiveOn ℱ T (ψm m) := fun m t ht ↦
      (hu_prog t ht).sub ((hw_prog t ht).const_smul (ε m))
    have hψm_norm_p : ∀ m r ω, ‖ψm m r ω‖ ^ p ≤ 2 ^ p * (‖u r ω‖ ^ p + ‖v‖ ^ p) := fun m r ω ↦ by
      have htri : ‖ψm m r ω‖ ≤ ‖u r ω‖ + ‖v‖ := by
        dsimp only [ψm]
        calc ‖u r ω - ε m • w r ω‖ ≤ ‖u r ω‖ + ‖ε m • w r ω‖ := norm_sub_le _ _
          _ = ‖u r ω‖ + ε m * ‖w r ω‖ := by
              rw [norm_smul, Real.norm_of_nonneg (hε_pos m).le]
          _ ≤ ‖u r ω‖ + 1 * ‖v‖ := by
              gcongr
              · exact hε_le1 m
              · exact hw_norm_le r ω
          _ = ‖u r ω‖ + ‖v‖ := by rw [one_mul]
      exact (Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le).trans
        (rpow_add_le_pow_two_mul (norm_nonneg _) (norm_nonneg _) hp_pos)
    have hψm_ae : ∀ m, ∀ᵐ ω ∂P,
        IntegrableOn (fun s : ℝ ↦ ‖ψm m s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T) :=
      fun m ↦ by
        filter_upwards [hu_ae] with ω huω
        refine ((huω.fun_add (integrableOn_const (C := ‖v‖ ^ p)
            (hs := measure_Icc_lt_top.ne))).const_mul (2 ^ p)).mono'
          (stronglyMeasurable_eval_of_progressive
            ((hψm_prog m).comp_continuous (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le)) ω)
          (Eventually.of_forall fun s ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact hψm_norm_p m s.toNNReal ω)
    have hψm_int : ∀ m, Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ψm m s.toNNReal ω‖ ^ p) P :=
      fun m ↦ by
        have hsm := (((hψm_prog m).comp_continuous
          (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le)).stronglyMeasurable_setIntegral_Icc
            le_rfl).mono (ℱ.le T)
        refine ((hu_int.fun_add (integrable_const ((T : ℝ) * ‖v‖ ^ p))).const_mul (2 ^ p)).mono'
          hsm.aestronglyMeasurable ?_
        filter_upwards [hu_ae, hψm_ae m] with ω huω hψω
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) _)]
        have hc : (T : ℝ) * ‖v‖ ^ p = ∫ _ in Icc (0 : ℝ) T, ‖v‖ ^ p := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
        rw [hc, ← integral_add huω (integrableOn_const (hs := measure_Icc_lt_top.ne)),
          ← integral_const_mul]
        exact setIntegral_mono_on hψω
          ((huω.fun_add (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul (2 ^ p))
          measurableSet_Icc fun s _ ↦ hψm_norm_p m s.toNNReal ω
    have hιψm_sq : ∀ m r ω, ‖ι (ψm m r ω)‖ ^ 2 ≤ 2 * (‖ι (u r ω)‖ ^ 2 + ‖ι v‖ ^ 2) :=
      fun m r ω ↦ by
        have htri : ‖ι (ψm m r ω)‖ ≤ ‖ι (u r ω)‖ + ‖ι v‖ := by
          dsimp only [ψm]; rw [map_sub, map_smul]
          calc ‖ι (u r ω) - ε m • ι (w r ω)‖ ≤ ‖ι (u r ω)‖ + ‖ε m • ι (w r ω)‖ := norm_sub_le _ _
            _ = ‖ι (u r ω)‖ + ε m * ‖ι (w r ω)‖ := by
                rw [norm_smul, Real.norm_of_nonneg (hε_pos m).le]
            _ ≤ ‖ι (u r ω)‖ + 1 * ‖ι v‖ := by
                gcongr
                · exact hε_le1 m
                · exact hιw_norm_le r ω
            _ = ‖ι (u r ω)‖ + ‖ι v‖ := by rw [one_mul]
        nlinarith [sq_nonneg (‖ι (u r ω)‖ - ‖ι v‖), norm_nonneg (ι (ψm m r ω))]
    have hιψm_ae : ∀ m, ∀ᵐ ω ∂P,
        IntegrableOn (fun s : ℝ ↦ ‖ι (ψm m s.toNNReal ω)‖ ^ 2) (Icc (0 : ℝ) T) := fun m ↦ by
      filter_upwards [hιu_ae] with ω hιω
      refine ((hιω.fun_add (integrableOn_const (C := ‖ι v‖ ^ 2)
          (hs := measure_Icc_lt_top.ne))).const_mul 2).mono'
        (stronglyMeasurable_eval_of_progressive
          (((hψm_prog m).comp_continuous ι.continuous).comp_continuous (continuous_norm.pow 2)) ω)
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hιψm_sq m s.toNNReal ω)
    have hιψm_int : ∀ m, Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ι (ψm m s.toNNReal ω)‖ ^ 2) P :=
      fun m ↦ by
        have hsm := ((((hψm_prog m).comp_continuous ι.continuous).comp_continuous
          (continuous_norm.pow 2)).stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
        refine ((hιu_int.fun_add (integrable_const ((T : ℝ) * ‖ι v‖ ^ 2))).const_mul 2).mono'
          hsm.aestronglyMeasurable ?_
        filter_upwards [hιu_ae, hιψm_ae m] with ω hιω hψω
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
        have hc : (T : ℝ) * ‖ι v‖ ^ 2 = ∫ _ in Icc (0 : ℝ) T, ‖ι v‖ ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
        rw [hc, ← integral_add hιω (integrableOn_const (hs := measure_Icc_lt_top.ne)),
          ← integral_const_mul]
        exact setIntegral_mono_on hψω
          ((hιω.fun_add (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul 2)
          measurableSet_Icc fun s _ ↦ hιψm_sq m s.toNNReal ω
    -- Divided Minty integrand `Fm m`
    let Fm : ℕ → Set.Iic T × Ω → ℝ := fun m q ↦ Real.exp (-K * (q.1.1 : ℝ)) *
      (2 * (η q.1.1 q.2 - A q.1.1 q.2 (ψm m q.1.1 q.2)) (w q.1.1 q.2) -
        ε m * K * ‖ι (w q.1.1 q.2)‖ ^ 2)
    have hFm_sm : ∀ m, StronglyMeasurable (Fm m) := fun m ↦ by
      have hAm_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ A r ω (ψm m r ω)) :=
        isStronglyProgressiveOn_strongDual_of_eval hadm.surjective_inclusionInDoubleDual
          fun z ↦ hadm.isStronglyProgressiveOn_drift_comp (hψm_prog m) z
      have hpair_prog : IsStronglyProgressiveOn ℱ T
          (fun r ω ↦ (η r ω - A r ω (ψm m r ω)) (w r ω)) := fun t ht ↦
        isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
          (((hη_prog t ht).sub (hAm_prog t ht)).prodMk (hw_prog t ht))
      have hprog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ Real.exp (-K * (r : ℝ)) *
          (2 * (η r ω - A r ω (ψm m r ω)) (w r ω) - ε m * K * ‖ι (w r ω)‖ ^ 2)) := fun t ht ↦
        (isStronglyProgressiveOn_exp_neg_mul ℱ T K t ht).mul
          (((hpair_prog t ht).const_mul 2).sub
            (((hw_prog.comp_continuous ι.continuous).comp_continuous (continuous_norm.pow 2) t
              ht).const_mul (ε m * K)))
      exact hprog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T)
    let G : Set.Iic T × Ω → ℝ := fun q ↦
      C_e * (2 * (2 + ‖η q.1.1 q.2‖ ^ q_exp + f q.1.1 q.2 +
        Cgrow * 2 ^ p * (‖u q.1.1 q.2‖ ^ p + ‖v‖ ^ p)) * ‖v‖ + |K| * ‖ι v‖ ^ 2)
    have hG_int : Integrable G μa := by
      have h1 : Integrable (fun q : Set.Iic T × Ω ↦ 2 + ‖η q.1.1 q.2‖ ^ q_exp + f q.1.1 q.2) μa :=
        ((integrable_const (2 : ℝ)).add h_η_q_int).add h_f_int
      have h2 : Integrable (fun q : Set.Iic T × Ω ↦
          Cgrow * 2 ^ p * (‖u q.1.1 q.2‖ ^ p + ‖v‖ ^ p)) μa :=
        (h_u_p_int.add (integrable_const _)).const_mul (Cgrow * 2 ^ p)
      have h3 : Integrable (fun q : Set.Iic T × Ω ↦
          2 * (2 + ‖η q.1.1 q.2‖ ^ q_exp + f q.1.1 q.2 +
            Cgrow * 2 ^ p * (‖u q.1.1 q.2‖ ^ p + ‖v‖ ^ p)) * ‖v‖) μa :=
        (((h1.add h2).const_mul 2).mul_const ‖v‖)
      exact (h3.add (integrable_const _)).const_mul C_e
    have hFm_bd : ∀ m q, ‖Fm m q‖ ≤ G q := fun m q ↦ by
      dsimp only [Fm, G]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      refine mul_le_mul (exp_neg_mul_le_max q.1.2) ?_ (abs_nonneg _) hCe_nn
      have hA_le : ‖A q.1.1 q.2 (ψm m q.1.1 q.2)‖ ≤
          1 + f q.1.1 q.2 + Cgrow * 2 ^ p * (‖u q.1.1 q.2‖ ^ p + ‖v‖ ^ p) := by
        have h1 := le_one_add_rpow_of_one_lt (norm_nonneg (A q.1.1 q.2 (ψm m q.1.1 q.2))) hq_gt
        have h2 := hadm.growth_bound q.1.2 q.2 (ψm m q.1.1 q.2)
        have h3 := mul_le_mul_of_nonneg_left (hψm_norm_p m q.1.1 q.2) hadm.growthConst_nonneg
        linarith
      have hη_le : ‖η q.1.1 q.2‖ ≤ 1 + ‖η q.1.1 q.2‖ ^ q_exp :=
        le_one_add_rpow_of_one_lt (norm_nonneg _) hq_gt
      have hpair : |(η q.1.1 q.2 - A q.1.1 q.2 (ψm m q.1.1 q.2)) (w q.1.1 q.2)| ≤
          (2 + ‖η q.1.1 q.2‖ ^ q_exp + f q.1.1 q.2 +
            Cgrow * 2 ^ p * (‖u q.1.1 q.2‖ ^ p + ‖v‖ ^ p)) * ‖v‖ := by
        calc |(η q.1.1 q.2 - A q.1.1 q.2 (ψm m q.1.1 q.2)) (w q.1.1 q.2)|
            ≤ ‖η q.1.1 q.2 - A q.1.1 q.2 (ψm m q.1.1 q.2)‖ * ‖w q.1.1 q.2‖ :=
              (η q.1.1 q.2 - A q.1.1 q.2 (ψm m q.1.1 q.2)).le_opNorm _
          _ ≤ (‖η q.1.1 q.2‖ + ‖A q.1.1 q.2 (ψm m q.1.1 q.2)‖) * ‖v‖ := by
              gcongr
              · exact norm_sub_le _ _
              · exact hw_norm_le _ _
          _ ≤ (2 + ‖η q.1.1 q.2‖ ^ q_exp + f q.1.1 q.2 +
                Cgrow * 2 ^ p * (‖u q.1.1 q.2‖ ^ p + ‖v‖ ^ p)) * ‖v‖ := by
              exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have hKterm : |ε m * K * ‖ι (w q.1.1 q.2)‖ ^ 2| ≤ |K| * ‖ι v‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hε_pos m).le,
          abs_of_nonneg (sq_nonneg ‖ι (w q.1.1 q.2)‖)]
        calc ε m * |K| * ‖ι (w q.1.1 q.2)‖ ^ 2
            ≤ 1 * |K| * ‖ι v‖ ^ 2 := by
              gcongr
              · exact hε_le1 m
              · exact hιw_norm_le _ _
          _ = |K| * ‖ι v‖ ^ 2 := by rw [one_mul]
      calc |2 * (η q.1.1 q.2 - A q.1.1 q.2 (ψm m q.1.1 q.2)) (w q.1.1 q.2) -
              ε m * K * ‖ι (w q.1.1 q.2)‖ ^ 2|
          ≤ |2 * (η q.1.1 q.2 - A q.1.1 q.2 (ψm m q.1.1 q.2)) (w q.1.1 q.2)| +
              |ε m * K * ‖ι (w q.1.1 q.2)‖ ^ 2| := abs_sub _ _
        _ = 2 * |(η q.1.1 q.2 - A q.1.1 q.2 (ψm m q.1.1 q.2)) (w q.1.1 q.2)| +
              |ε m * K * ‖ι (w q.1.1 q.2)‖ ^ 2| := by
            rw [abs_mul, abs_of_nonneg two_pos.le]
        _ ≤ 2 * ((2 + ‖η q.1.1 q.2‖ ^ q_exp + f q.1.1 q.2 +
              Cgrow * 2 ^ p * (‖u q.1.1 q.2‖ ^ p + ‖v‖ ^ p)) * ‖v‖) + |K| * ‖ι v‖ ^ 2 := by
            gcongr
        _ = 2 * (2 + ‖η q.1.1 q.2‖ ^ q_exp + f q.1.1 q.2 +
              Cgrow * 2 ^ p * (‖u q.1.1 q.2‖ ^ p + ‖v‖ ^ p)) * ‖v‖ + |K| * ‖ι v‖ ^ 2 := by
            ring
    have hFm_int : ∀ m, Integrable (Fm m) μa := fun m ↦
      hG_int.mono' (hFm_sm m).aestronglyMeasurable (Eventually.of_forall (hFm_bd m))
    have hFm_le0 : ∀ m, ∫ q, Fm m q ∂μa ≤ 0 := fun m ↦ by
      obtain ⟨hint_m, hle_m⟩ :=
        hminty (ψm m) (hψm_prog m) (hψm_ae m) (hψm_int m) (hιψm_ae m) (hιψm_int m)
      have hmul_le : ε m * ∫ q, Fm m q ∂μa ≤ 0 := by
        rw [← integral_const_mul]
        refine (integral_mono ((hFm_int m).const_mul (ε m)) hint_m fun q ↦ ?_).trans hle_m
        have hdiff : u q.1.1 q.2 - ψm m q.1.1 q.2 = ε m • w q.1.1 q.2 := by
          dsimp only [ψm]; abel
        have hιdiff : ‖ι (u q.1.1 q.2) - ι (ψm m q.1.1 q.2)‖ ^ 2 =
            ε m ^ 2 * ‖ι (w q.1.1 q.2)‖ ^ 2 := by
          rw [← map_sub, hdiff, map_smul, norm_smul, Real.norm_of_nonneg (hε_pos m).le, mul_pow]
        dsimp only [Fm]
        rw [hdiff, map_smul, smul_eq_mul, hιdiff]
        have hhs_nn : 0 ≤ Real.exp (-K * (q.1.1 : ℝ)) *
            ‖hsToColumns e (Z q.1.1 q.2) - hsToColumns e (B q.1.1 q.2 (ψm m q.1.1 q.2))‖ ^ 2 :=
          mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
        linarith
      exact nonpos_of_mul_nonpos_right hmul_le (hε_pos m)
    have hFm_lim : Tendsto (fun m ↦ ∫ q, Fm m q ∂μa) atTop
        (𝓝 (∫ q : Set.Iic T × Ω, Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) (w q.1.1 q.2)) ∂μa)) := by
      refine tendsto_integral_of_dominated_convergence G (fun m ↦ (hFm_sm m).aestronglyMeasurable)
        hG_int (fun m ↦ Eventually.of_forall (hFm_bd m)) (Eventually.of_forall fun q ↦ ?_)
      have hline := ((hadm.isHemicontinuous q.1.2 q.2).continuous_eval_line
        (u q.1.1 q.2) (w q.1.1 q.2) (w q.1.1 q.2)).tendsto 0
      have hneg_lim : Tendsto (fun m ↦ -ε m) atTop (𝓝 0) := by
        simpa only [neg_zero] using hε_lim.neg
      have hA_lim : Tendsto (fun m ↦ A q.1.1 q.2 (ψm m q.1.1 q.2) (w q.1.1 q.2)) atTop
          (𝓝 (A q.1.1 q.2 (u q.1.1 q.2) (w q.1.1 q.2))) := by
        have hcomp := hline.comp hneg_lim
        have hfn : ((fun t ↦ A q.1.1 q.2 (u q.1.1 q.2 + t • w q.1.1 q.2) (w q.1.1 q.2)) ∘
            fun m ↦ -ε m) = fun m ↦ A q.1.1 q.2 (ψm m q.1.1 q.2) (w q.1.1 q.2) := by
          ext m; dsimp only [Function.comp_apply, ψm]; rw [neg_smul, sub_eq_add_neg]
        simpa only [zero_smul, add_zero, hfn] using hcomp
      have hsub_lim : Tendsto (fun m ↦ (η q.1.1 q.2 - A q.1.1 q.2 (ψm m q.1.1 q.2)) (w q.1.1 q.2))
          atTop (𝓝 ((η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) (w q.1.1 q.2))) := by
        simpa only [sub_apply] using tendsto_const_nhds.sub hA_lim
      have hK_lim : Tendsto (fun m ↦ ε m * K * ‖ι (w q.1.1 q.2)‖ ^ 2) atTop (𝓝 0) := by
        simpa only [zero_mul] using (hε_lim.mul tendsto_const_nhds).mul tendsto_const_nhds
      have htot := (tendsto_const_nhds (x := Real.exp (-K * (q.1.1 : ℝ)))).mul
        (((tendsto_const_nhds (x := (2 : ℝ))).mul hsub_lim).sub hK_lim)
      simpa only [sub_zero] using htot
    have hlim_le0 : ∫ q : Set.Iic T × Ω, Real.exp (-K * (q.1.1 : ℝ)) *
        (2 * (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) (w q.1.1 q.2)) ∂μa ≤ 0 :=
      le_of_tendsto hFm_lim (Eventually.of_forall hFm_le0)
    have hsm_lim : StronglyMeasurable[progMeasurableSpace ℱ T] (fun q : Set.Iic T × Ω ↦
        Real.exp (-K * (q.1.1 : ℝ)) * ((η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) v)) :=
      ((isStronglyProgressiveOn_exp_neg_mul ℱ T K).stronglyMeasurable_prog).mul
        (((hη_prog.comp_continuous
            (ContinuousLinearMap.apply ℝ ℝ v).continuous).stronglyMeasurable_prog).sub
          ((hadm.isStronglyProgressiveOn_drift_comp hu_prog v).stronglyMeasurable_prog))
    have heq_ind : ∫ q : Set.Iic T × Ω, Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) (w q.1.1 q.2)) ∂μa =
        2 * ∫ q in W, Real.exp (-K * (q.1.1 : ℝ)) *
          (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) v ∂μp := by
      have hμp : μp = (prodAmbMeasure P T).trim (progMeasurableSpace_le ℱ T) := rfl
      rw [← integral_indicator hW, hμp,
        ← integral_trim (progMeasurableSpace_le ℱ T) (hsm_lim.indicator hW),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      dsimp only [w]
      rw [dite_eq_left (Set.mem_Iic.mp q.1.2)]
      by_cases hqW : q ∈ W <;> simp [hqW]; ring
    rw [heq_ind] at hlim_le0
    linarith
  -- Combine `v` and `-v` to obtain `η = A(u)` pointwise on a dense sequence `d : ℕ → V`
  let d : ℕ → V := TopologicalSpace.denseSeq V
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq V
  have hη_eval_eq : ∀ k : ℕ, ∀ᵐ q : Set.Iic T × Ω ∂μa,
      η q.1.1 q.2 (d k) = A q.1.1 q.2 (u q.1.1 q.2) (d k) := by
    intro k
    have hsm_k : StronglyMeasurable[progMeasurableSpace ℱ T] (fun q : Set.Iic T × Ω ↦
        Real.exp (-K * (q.1.1 : ℝ)) * (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) (d k)) :=
      ((isStronglyProgressiveOn_exp_neg_mul ℱ T K).stronglyMeasurable_prog).mul
        (((hη_prog.comp_continuous
            (ContinuousLinearMap.apply ℝ ℝ (d k)).continuous).stronglyMeasurable_prog).sub
          ((hadm.isStronglyProgressiveOn_drift_comp hu_prog (d k)).stronglyMeasurable_prog))
    have hint_k : Integrable (fun q : Set.Iic T × Ω ↦
        Real.exp (-K * (q.1.1 : ℝ)) * (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) (d k)) μp := by
      have h1 := integrable_exp_dual_pairing_prodAmb hp K hη_prog hη_ae hη_int
        (isStronglyProgressiveOn_const ℱ T (d k))
        (Eventually.of_forall fun _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne))
        (integrable_const _)
      have h2 := integrable_exp_dual_pairing_prodAmb hp K hAu_prog hAu_ae hAu_int
        (isStronglyProgressiveOn_const ℱ T (d k))
        (Eventually.of_forall fun _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne))
        (integrable_const _)
      have hamb : Integrable (fun q : Set.Iic T × Ω ↦
          Real.exp (-K * (q.1.1 : ℝ)) * (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) (d k)) μa :=
        (h1.sub h2).congr (Eventually.of_forall fun q ↦ by
          simp only [Pi.sub_apply, sub_apply]; ring)
      exact hamb.trim (progMeasurableSpace_le ℱ T) hsm_k
    have hae_p : (fun q : Set.Iic T × Ω ↦
        Real.exp (-K * (q.1.1 : ℝ)) *
          (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) (d k)) =ᵐ[μp] 0 := by
      refine @ae_eq_of_forall_setIntegral_eq_real (Set.Iic T × Ω) (progMeasurableSpace ℱ T) μp
        _ _ hint_k (integrable_zero _ _ _) fun W hW ↦ ?_
      simp only [Pi.zero_apply, integral_zero]
      have hpos := hset_le (d k) W hW
      have hneg := hset_le (-d k) W hW
      have hneg_eq : ∫ q in W, Real.exp (-K * (q.1.1 : ℝ)) *
            (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) (-d k) ∂μp =
          -(∫ q in W, Real.exp (-K * (q.1.1 : ℝ)) *
            (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) (d k) ∂μp) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun hW fun q _ ↦ ?_
        rw [map_neg, mul_neg]
      linarith
    -- Lift `=ᵐ[μp]` to `=ᵐ[μa]` via `trim_measurableSet_eq`
    have hmeas_ne : MeasurableSet[progMeasurableSpace ℱ T]
        {q : Set.Iic T × Ω | Real.exp (-K * (q.1.1 : ℝ)) *
          (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) (d k) ≠ 0} := by
      have heq : {q : Set.Iic T × Ω | Real.exp (-K * (q.1.1 : ℝ)) *
            (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) (d k) ≠ 0} =
          ((fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
            (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) (d k)) ⁻¹' {0})ᶜ := by ext q; simp
      rw [heq]; exact (hsm_k.measurable (measurableSet_singleton 0)).compl
    have hae_a : ∀ᵐ q : Set.Iic T × Ω ∂μa, Real.exp (-K * (q.1.1 : ℝ)) *
        (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) (d k) = 0 := by
      rw [ae_iff]
      change μa {q : Set.Iic T × Ω | Real.exp (-K * (q.1.1 : ℝ)) *
        (η q.1.1 q.2 - A q.1.1 q.2 (u q.1.1 q.2)) (d k) ≠ 0} = 0
      rw [← MeasureTheory.trim_measurableSet_eq (progMeasurableSpace_le ℱ T) hmeas_ne]
      exact ae_iff.mp hae_p
    filter_upwards [hae_a] with q hq
    have h0 := (mul_eq_zero.mp hq).resolve_left (Real.exp_pos _).ne'
    rw [sub_apply, sub_eq_zero] at h0
    exact h0
  have hη_eq_Au : ∀ᵐ q : Set.Iic T × Ω ∂μa, η q.1.1 q.2 = A q.1.1 q.2 (u q.1.1 q.2) := by
    filter_upwards [ae_all_iff.mpr hη_eval_eq] with q hq
    ext v
    have hcl : IsClosed {w : V | η q.1.1 q.2 w = A q.1.1 q.2 (u q.1.1 q.2) w} :=
      isClosed_eq (η q.1.1 q.2).continuous (A q.1.1 q.2 (u q.1.1 q.2)).continuous
    have hsub : range d ⊆ {w : V | η q.1.1 q.2 w = A q.1.1 q.2 (u q.1.1 q.2) w} := by
      rintro _ ⟨k, rfl⟩; exact hq k
    have huniv : {w : V | η q.1.1 q.2 w = A q.1.1 q.2 (u q.1.1 q.2) w} = univ := by
      rw [← hcl.closure_eq]
      exact subset_antisymm (subset_univ _) (hd.closure_eq ▸ closure_mono hsub)
    have hv : v ∈ {w : V | η q.1.1 q.2 w = A q.1.1 q.2 (u q.1.1 q.2) w} :=
      huniv.symm ▸ mem_univ v
    exact hv
  exact ⟨hZ_eq_Bu, hη_eq_Au⟩

end InfiniteDimMinty

/-! ### Complete proof of Krylov–Rozovskii variational SPDE existence -/

section VariationalSPDEExistence

/-- Complete proof under standard Lean axioms of
`ProbabilityTheory.exists_isVariationalSPDESolution`: combines
`galerkin_infdim_weak_limit`, `galerkin_infdim_minty_ineq`, and `galerkin_infdim_minty` to produce
an exact variational SPDE solution `(u, X)` on `[0, T]`. -/
theorem exists_isVariationalSPDESolution_proof.{uΩ, uκ, uU, uV, uH}
    {Ω : Type uΩ} {κ : Type uκ} {U : Type uU} {V : Type uV} {H : Type uH}
    {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (e : HilbertBasis κ ℝ U) {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P) :
    ∃ (u : ℝ≥0 → Ω → V) (X : ℝ≥0 → Ω → H),
      IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X := by
  let _ : IsProbabilityMeasure P := hadm.isNormalCylindricalBrownian.isProbabilityMeasure
  have hp : 1 < p := hadm.one_lt_exp
  let q_exp : ℝ := p / (p - 1)
  have hq_gt : 1 < q_exp := by dsimp only [q_exp]; rw [one_lt_div (by linarith)]; linarith
  -- Step 1: Extract Galerkin weak limit `(u, η, Z, I, X, M)`
  obtain ⟨φ, un, u, η, Z, I, X, M, hφ, hun_prog, hun_ae, hun_int, hιun_ae, hιun_int, hunT_lp,
    hgal_exp_int, hgal_exp_le, hu_prog, hu_ae, hu_int, hη_prog, hη_ae, hη_int, hIZ,
    hX_sup, hX_ae, hM, hweak_X, hito_X, hexp_X_int, hexp_X_prod,
    hweak_u, hweak_η, hweak_Z, hweak_H, hweak_XT⟩ :=
    galerkin_infdim_weak_limit e hadm hX₀_meas hX₀_lp
  -- Step 2: Deduce `ι ∘ u ∈ L^2([0, T] × Ω; H)` from `hX_sup` and `hX_ae`
  have hιu_sq_prod : Integrable (fun q : ℝ × Ω ↦ ‖ι (u q.1.toNNReal q.2)‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) T)).prod P) :=
    hX_sup.memLp_prod.norm.integrable_sq.congr (hX_ae.mono fun q hq ↦ by dsimp only; rw [hq])
  have hιu_sq_swap : Integrable (fun q : Ω × ℝ ↦ ‖ι (u q.2.toNNReal q.1)‖ ^ 2)
      (P.prod (volume.restrict (Icc (0 : ℝ) T))) :=
    ((Measure.measurePreserving_swap (μ := P)
      (ν := volume.restrict (Icc (0 : ℝ) T))).integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr hιu_sq_prod
  have hιu_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ι (u s.toNNReal ω)‖ ^ 2) (Icc (0 : ℝ) T) :=
    hιu_sq_swap.prod_right_ae
  have hιu_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ι (u s.toNNReal ω)‖ ^ 2) P :=
    hιu_sq_swap.integral_prod_left
  -- Step 3: Infinite-dimensional Minty identification `Z =ᵐ B(u)` and `η =ᵐ A(u)`
  obtain ⟨hZ_eq_Bu, hη_eq_Au⟩ := galerkin_infdim_minty e hadm hu_prog hu_ae hu_int
    hιu_ae hιu_int hη_prog hη_ae hη_int hIZ (fun ψ hψp hψa hψi hιψa hιψi ↦
      galerkin_infdim_minty_ineq e hadm hφ hun_prog hun_ae hun_int hιun_ae hιun_int hunT_lp
        hgal_exp_int hgal_exp_le hu_prog hu_ae hu_int hιu_ae hιu_int hη_prog hη_ae hη_int hIZ
        hX_sup hexp_X_int hexp_X_prod hweak_u hweak_η hweak_Z hweak_H hweak_XT
        hψp hψa hψi hιψa hιψi)
  have hZ_ae_ae : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂(volume.restrict (Icc (0 : ℝ) T)),
      Z s.toNNReal ω = B s.toNNReal ω (u s.toNNReal ω) := by
    filter_upwards [ae_ae_of_ae_prodAmbMeasure hZ_eq_Bu] with ω hω
    filter_upwards [hω, ae_restrict_mem measurableSet_Icc] with s hs hsm
    rwa [toIic_val_of_mem hsm] at hs
  have hη_ae_ae : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂(volume.restrict (Icc (0 : ℝ) T)),
      η s.toNNReal ω = A s.toNNReal ω (u s.toNNReal ω) := by
    filter_upwards [ae_ae_of_ae_prodAmbMeasure hη_eq_Au] with ω hω
    filter_upwards [hω, ae_restrict_mem measurableSet_Icc] with s hs hsm
    rwa [toIic_val_of_mem hsm] at hs
  -- Step 4: Verify all clauses of `IsVariationalSPDESolution`
  have hAu_v_ae : ∀ v : V, ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ A s.toNNReal ω (u s.toNNReal ω) v) (Icc (0 : ℝ) T) := fun v ↦ by
    filter_upwards [hη_ae, hη_ae_ae] with ω hηω heq
    have hη1 := integrableOn_of_integrableOn_rpow hq_gt
      (stronglyMeasurable_eval_of_progressive hη_prog ω) hηω
    exact ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hη1).congr
      (heq.mono fun s hs ↦ by simp only [ContinuousLinearMap.apply_apply, hs])
  have hAu_u_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω))
        (Icc (0 : ℝ) T) := by
    have hpq : p.HolderConjugate q_exp := Real.holderConjugate_iff.mpr ⟨hp, by
      have hp1 : p - 1 ≠ 0 := by linarith
      have hp0 : p ≠ 0 := by linarith
      dsimp only [q_exp]; field_simp [hp0, hp1]; ring⟩
    have hηu_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ η r ω (u r ω)) := fun t ht ↦
      isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
        ((hη_prog t ht).prodMk (hu_prog t ht))
    filter_upwards [hu_ae, hη_ae, hη_ae_ae] with ω huω hηω heq
    have hηu_int : IntegrableOn (fun s : ℝ ↦ η s.toNNReal ω (u s.toNNReal ω)) (Icc (0 : ℝ) T) := by
      refine (huω.fun_add hηω).mono' (stronglyMeasurable_eval_of_progressive hηu_prog ω)
        (Eventually.of_forall fun s ↦ ?_)
      have hy := Real.young_inequality_of_nonneg (norm_nonneg (u s.toNNReal ω))
        (norm_nonneg (η s.toNNReal ω)) hpq
      have h1 : ‖u s.toNNReal ω‖ ^ p / p ≤ ‖u s.toNNReal ω‖ ^ p :=
        div_le_self (Real.rpow_nonneg (norm_nonneg _) _) hp.le
      have h2 : ‖η s.toNNReal ω‖ ^ q_exp / q_exp ≤ ‖η s.toNNReal ω‖ ^ q_exp :=
        div_le_self (Real.rpow_nonneg (norm_nonneg _) _) hq_gt.le
      have hle : ‖η s.toNNReal ω (u s.toNNReal ω)‖ ≤ ‖η s.toNNReal ω‖ * ‖u s.toNNReal ω‖ :=
        (η s.toNNReal ω).le_opNorm (u s.toNNReal ω)
      linarith [mul_comm ‖η s.toNNReal ω‖ ‖u s.toNNReal ω‖]
    exact hηu_int.congr (heq.mono fun s hs ↦ by dsimp only; rw [hs])
  have hIB : IsCylindricalHSWienerIntegral ℱ P β e T (fun s ω ↦ B s ω (u s ω)) I :=
    hIZ.congr_integrand_ae (hadm.isStronglyProgressiveOn_diffusion_comp hu_prog)
      (fun _ ht ω ↦ (hadm.isVariationalMonotone ht ω).isHilbertSchmidt _) hZ_ae_ae
  have hMB : IsCylindricalInnerIntegral ℱ P β e T X (fun s ω ↦ B s ω (u s ω)) M :=
    hM.congr_integrand_ae (hadm.isStronglyProgressiveOn_diffusion_comp hu_prog)
      (fun _ ht ω ↦ (hadm.isVariationalMonotone ht ω).isHilbertSchmidt _) hZ_ae_ae
  have hweak_sol : ∀ v : V, ∀ᵐ ω ∂P, ∀ t ≤ T,
      ⟪X t ω, ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
        (∫ s in Icc (0 : ℝ) t, A s.toNNReal ω (u s.toNNReal ω) v) + ⟪I t ω, ι v⟫_ℝ := fun v ↦ by
    filter_upwards [hweak_X v, hη_ae_ae] with ω hω heq t ht
    have hsub := ae_restrict_of_ae_restrict_of_subset
      (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)) heq
    have hint_eq : (∫ s in Icc (0 : ℝ) t, η s.toNNReal ω v) =
        ∫ s in Icc (0 : ℝ) t, A s.toNNReal ω (u s.toNNReal ω) v :=
      integral_congr_ae (hsub.mono fun s hs ↦ by dsimp only; rw [hs])
    rw [← hint_eq]; exact hω t ht
  have hito_sol : ∀ᵐ ω ∂P, ∀ t ≤ T,
      ‖X t ω‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
        2 * (∫ s in Icc (0 : ℝ) t, A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω)) +
        2 * M t ω +
        ∫ s in Icc (0 : ℝ) t, (B s.toNNReal ω (u s.toNNReal ω)).hilbertSchmidtNorm ^ 2 := by
    filter_upwards [hito_X, hη_ae_ae, hZ_ae_ae] with ω hω hηeq hZeq t ht
    have hsubη := ae_restrict_of_ae_restrict_of_subset
      (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)) hηeq
    have hsubZ := ae_restrict_of_ae_restrict_of_subset
      (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)) hZeq
    have h1 : (∫ s in Icc (0 : ℝ) t, η s.toNNReal ω (u s.toNNReal ω)) =
        ∫ s in Icc (0 : ℝ) t, A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω) :=
      integral_congr_ae (hsubη.mono fun s hs ↦ by dsimp only; rw [hs])
    have h2 : (∫ s in Icc (0 : ℝ) t, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
        ∫ s in Icc (0 : ℝ) t, (B s.toNNReal ω (u s.toNNReal ω)).hilbertSchmidtNorm ^ 2 :=
      integral_congr_ae (hsubZ.mono fun s hs ↦ by dsimp only; rw [hs])
    rw [← h1, ← h2]; exact hω t ht
  exact ⟨u, X, hu_prog, hu_ae, hu_int, hX_sup, hX_ae, hAu_v_ae, hAu_u_ae,
    I, M, hIB, hMB, hweak_sol, hito_sol⟩

end VariationalSPDEExistence

end ProbabilityTheory
