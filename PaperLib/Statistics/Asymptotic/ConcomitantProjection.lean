module

public import PaperLib.Statistics.Asymptotic.ConcomitantVariance
public import PaperLib.Statistics.Asymptotic.UStatistic
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Cdf

/-!
# Hoeffding–Sandström Projection and Conditional Residual Orthogonality

Paper-independent U-statistic projection and conditional disintegration infrastructure for linear
functions of concomitants of order statistics:

1. **Almost-sure injectivity and empirical-CDF reindexing**: under $\mu^{\otimes n}$ for any
   measurable map $f : \Omega \to \alpha$ whose pushforward $\mu.\mathrm{map}\,f$ is atomless
   (`NullSingletonClass`), the coordinates $k \mapsto f(z_k)$ are almost surely pairwise distinct,
   so sorted-rank weights $J((i + 1)/n)$ match empirical-CDF weights $J(\hat{F}_X(X_k))$.
2. **Conditional mean $L^2$ regularity and residual orthogonality**: for Borel measurable
   $h \in L^2(\mu)$ on $\mathbb{R} \times \mathbb{R}$, the conditional regression
   $\alpha_h(x) = \int h(x, y)\,d\kappa(x)(y)$ lies in $L^2(\mu_X)$, the conditional residual
   $\varepsilon(x, y) = h(x, y) - \alpha_h(x)$ is orthogonal to every $L^2(\mu_X)$ function of $x$,
   and under $\mu^{\otimes n}$ any $X$-measurable bounded weight $g(X_0, \dots, X_{n-1})$ satisfies
   $\mathbb{E}[g(X)\,\varepsilon(X_j, Y_j)\,\varepsilon(X_k, Y_k)] = 0$ whenever $j \neq k$.
3. **Hoeffding–Sandström degree-2 U-statistic kernel**: exact symmetry, $L^2$ membership, centering,
   first-order projection $2 g_1(x, y) = \psi_1(x) + J(F_X(x))(h(x, y) - \alpha_h(x))$, algebraic
   reduction of `orderedUStatistic`, and variance identity
   $4\,\mathrm{Var}_\mu(g_1) = \mathrm{Var}_{\mu_X}(\psi_1) + \sigma_{22}^2$.

## Main declarations

- `MeasureTheory.ae_injective_comp_pi`: almost-sure injectivity of $k \mapsto f(z_k)$ under
  $\mu^{\otimes n}$ when $\mu.\mathrm{map}\,f$ has no atoms.
- `ProbabilityTheory.sum_orderStatistic_eq_sum_empiricalCdf`: empirical-CDF reindexing of
  sorted-rank sums when first coordinates are injective.
- `ProbabilityTheory.measurable_condDistrib_integral`,
  `ProbabilityTheory.memLp_two_condDistrib_integral`,
  `ProbabilityTheory.ae_integral_condDistrib_residual_eq_zero`,
  `ProbabilityTheory.integral_fst_mul_condDistrib_residual_eq_zero`,
  `ProbabilityTheory.integral_pi_mul_condDistrib_residual_mul_eq_zero`: conditional regression
  $L^2$ regularity and single- and two-coordinate residual orthogonality.
- `ProbabilityTheory.sandstromInteractionKernel`, `ProbabilityTheory.sandstromUStatKernel`,
  `ProbabilityTheory.isSymmetricKernel_sandstromUStatKernel`,
  `ProbabilityTheory.memLp_two_sandstromUStatKernel`,
  `ProbabilityTheory.uStatMean_sandstromUStatKernel`,
  `ProbabilityTheory.two_mul_uStatProj1_sandstromUStatKernel`,
  `ProbabilityTheory.orderedUStatistic_sandstromUStatKernel_eq`,
  `ProbabilityTheory.four_mul_variance_uStatProj1_sandstromUStatKernel`,
  `ProbabilityTheory.sandstromUStatKernel_unitUniform_witness`: Hoeffding–Sandström kernel
  decomposition and non-vacuity witness on `unitUniformMeasure.prod unitUniformMeasure`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators ProbabilityTheory

/-! ### 1. Almost-Sure Coordinate Injectivity and Sorted-Rank Reindexing -/

namespace MeasureTheory

/-- If $f : \Omega \to \alpha$ is measurable into a space with measurable diagonal and has an
atomless pushforward $\mu.\mathrm{map}\,f$, then under $\mu^{\otimes n}$ almost every tuple
$z : \mathrm{Fin}\,n \to \Omega$ makes $k \mapsto f(z_k)$ injective. -/
theorem ae_injective_comp_pi {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableEq α] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → α}
    (hf : Measurable f) [NullSingletonClass (μ.map f)] (n : ℕ) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ μ), Function.Injective (fun k : Fin n ↦ f (z k)) := by
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ μ
  rw [ae_iff]
  have hsub : {z : Fin n → Ω | ¬ Function.Injective (fun k : Fin n ↦ f (z k))} ⊆
      ⋃ p : {p : Fin n × Fin n // p.1 ≠ p.2}, {z : Fin n → Ω | f (z p.1.1) = f (z p.1.2)} := by
    intro z hz
    dsimp only [Set.mem_ofPred_eq] at hz
    rw [Function.Injective] at hz
    push Not at hz
    obtain ⟨j, k, heq, hne⟩ := hz
    exact Set.mem_iUnion.mpr ⟨⟨(j, k), hne⟩, heq⟩
  refine measure_mono_null hsub (measure_iUnion_null fun ⟨⟨j, k⟩, hjk⟩ ↦ ?_)
  let e : Fin 2 ↪ Fin n :=
    ⟨fun i ↦ if i = 0 then j else k, fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab hjk
      · exact absurd hab.symm hjk
      · rfl⟩
  let projjk : (Fin n → Ω) → Ω × Ω := fun z ↦ (z j, z k)
  have hproj_eq : projjk = ⇑(MeasurableEquiv.finTwoArrow) ∘ fun z : Fin n → Ω ↦ z ∘ e := by
    ext z
    · change z j = z (if (0 : Fin 2) = 0 then j else k); simp
    · change z k = z (if (1 : Fin 2) = 0 then j else k); simp
  have hmp : MeasurePreserving projjk Pn (μ.prod μ) := by
    rw [hproj_eq]
    exact (measurePreserving_finTwoArrow μ).comp
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e)
  let S : Set (Ω × Ω) := (Prod.map f f) ⁻¹' Set.diagonal α
  have hS : MeasurableSet S := (hf.prodMap hf) measurableSet_diagonal
  have hpre : {z : Fin n → Ω | f (z j) = f (z k)} = projjk ⁻¹' S := rfl
  rw [hpre, hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply hS]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ ?_)
  have hslice : Prod.mk x ⁻¹' S = f ⁻¹' {f x} := by
    ext y; simp [S, Set.mem_diagonal_iff, eq_comm]
  have hsing : MeasurableSet ({f x} : Set α) := by
    have heq : ({f x} : Set α) = Prod.mk (f x) ⁻¹' Set.diagonal α := by
      ext y; simp [Set.mem_diagonal_iff, eq_comm]
    rw [heq]
    exact measurable_prodMk_left measurableSet_diagonal
  dsimp only
  rw [hslice, ← Measure.map_apply hf hsing, measure_singleton]; rfl

end MeasureTheory

namespace ProbabilityTheory

/-- When the first coordinates $X_k = (z_k)_1$ of a nonempty finite sample $z : \mathrm{Fin}\,n \to
\mathbb{R} \times \mathbb{R}$ are injective, reindexing along $\pi = \mathrm{Tuple.sort}(X)$ turns
sorted-rank weights $J((i + 1)/n)$ into empirical-CDF weights $J(\hat{F}_X(X_k))$. -/
theorem sum_orderStatistic_eq_sum_empiricalCdf {n : ℕ} [NeZero n] (J : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) {z : Fin n → ℝ × ℝ}
    (hinj : Function.Injective (fun k : Fin n ↦ (z k).1)) :
    ∑ i : Fin n,
        J (((i : ℕ) + 1 : ℝ) / (n : ℝ)) *
          g (TauCeti.orderStatistic i (fun k ↦ (z k).1))
            ((z (Tuple.sort (fun k ↦ (z k).1) i)).2) =
      ∑ k : Fin n,
        J (empiricalCdfOfFintype (fun j : Fin n ↦ (z j).1) (z k).1) * g (z k).1 (z k).2 := by
  let X : Fin n → ℝ := fun k ↦ (z k).1
  let π := Tuple.sort X
  have hstrict : StrictMono (X ∘ π) :=
    (Tuple.monotone_sort X).strictMono_of_injective (hinj.comp π.injective)
  have hecdf (i : Fin n) :
      empiricalCdfOfFintype X (TauCeti.orderStatistic i X) = ((i : ℕ) + 1 : ℝ) / (n : ℝ) := by
    rw [empiricalCdfOfFintype_apply, Fintype.card_fin, TauCeti.orderStatistic_def]
    have hsum : ∑ k : Fin n, (Set.Iic (X (π i))).indicator (1 : ℝ → ℝ) (X k) =
        ((i : ℕ) + 1 : ℝ) := by
      rw [← Fintype.sum_equiv π
        (fun j ↦ (Set.Iic (X (π i))).indicator (1 : ℝ → ℝ) (X (π j)))
        (fun k ↦ (Set.Iic (X (π i))).indicator (1 : ℝ → ℝ) (X k)) (fun _ ↦ rfl)]
      have hind (j : Fin n) :
          (Set.Iic (X (π i))).indicator (1 : ℝ → ℝ) (X (π j)) =
            if j ≤ i then (1 : ℝ) else 0 := by
        by_cases hji : j ≤ i
        · rw [Set.indicator_of_mem (hstrict.le_iff_le.mpr hji), ite_eq_left hji]; rfl
        · rw [Set.indicator_of_notMem (mt hstrict.le_iff_le.mp hji), ite_eq_right hji]
      simp_rw [hind, Finset.sum_boole,
        show (Finset.univ.filter fun j : Fin n ↦ j ≤ i) = Finset.Iic i from by ext j; simp,
        Fin.card_Iic]
      push_cast; rfl
    rw [hsum, inv_mul_eq_div]
  exact Fintype.sum_equiv π
    (fun i ↦ J (((i : ℕ) + 1 : ℝ) / (n : ℝ)) * g (TauCeti.orderStatistic i X) (z (π i)).2)
    (fun k ↦ J (empiricalCdfOfFintype X (z k).1) * g (z k).1 (z k).2)
    fun i ↦ by rw [← hecdf i, TauCeti.orderStatistic_def]

/-! ### 2. Conditional Mean $L^2$ Regularity and Residual Orthogonality -/

section ConditionalResidual

private lemma measurePreserving_fst_map (μ : Measure (ℝ × ℝ)) :
    MeasurePreserving Prod.fst μ (μ.map Prod.fst) :=
  ⟨measurable_fst, rfl⟩

private lemma integral_comp_mp {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f ν₁ ν₂) {g : Ω₂ → E} (hg : AEStronglyMeasurable g ν₂) :
    ∫ x, g (f x) ∂ν₁ = ∫ y, g y ∂ν₂ :=
  (integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)).symm.trans (hf.map_eq ▸ rfl)

private lemma compProd_condDistrib_eq (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    (μ.map Prod.fst) ⊗ₘ condDistrib Prod.snd Prod.fst μ = μ := by
  simpa using compProd_map_condDistrib (μ := μ)
    measurable_fst.aemeasurable measurable_snd.aemeasurable

/-- For any Borel measurable kernel $h : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, the
conditional regression $x \mapsto \int h(x, y)\,d\kappa(x)(y)$ with $\kappa =
\mathrm{condDistrib}\,\mathrm{snd}\,\mathrm{fst}\,\mu$ is Borel measurable. -/
theorem measurable_condDistrib_integral {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {h : ℝ → ℝ → ℝ} (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2)) :
    Measurable (fun x : ℝ ↦ ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x)) :=
  (hh_meas.stronglyMeasurable.integral_condDistrib).measurable

/-- If $h \in L^2(\mu)$ is Borel measurable on $\mathbb{R} \times \mathbb{R}$, then its
conditional regression $x \mapsto \int h(x, y)\,d\kappa(x)(y)$ belongs to
$L^2(\mu.\mathrm{map}\,\mathrm{fst})$. -/
theorem memLp_two_condDistrib_integral {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ → ℝ} (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ) :
    MemLp (fun x : ℝ ↦ ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x)) 2
      (μ.map Prod.fst) := by
  let ν := μ.map Prod.fst
  let κ := condDistrib Prod.snd Prod.fst μ
  have hh_int : Integrable (fun p : ℝ × ℝ ↦ h p.1 p.2) (μ.map fun p ↦ (p.1, p.2)) := by
    simpa using hh_mem.integrable one_le_two
  have hh_sq_int : Integrable (fun p : ℝ × ℝ ↦ h p.1 p.2 ^ 2)
      (μ.map fun p ↦ (p.1, p.2)) := by
    simpa using hh_mem.integrable_sq
  have hslice_int := hh_int.condDistrib_ae_map
    measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hslice_sq := hh_sq_int.condDistrib_ae_map
    measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hout_sq : Integrable (fun x : ℝ ↦ ∫ y, h x y ^ 2 ∂κ x) ν :=
    hh_sq_int.integral_condDistrib_map measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hmeas_α := measurable_condDistrib_integral (μ := μ) hh_meas
  refine (memLp_two_iff_integrable_sq hmeas_α.aestronglyMeasurable).mpr ?_
  refine hout_sq.mono' (hmeas_α.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hslice_int, hslice_sq] with x hx_int hx_sq
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hx_mem : MemLp (fun y ↦ h x y) 2 (κ x) :=
    (memLp_two_iff_integrable_sq hx_int.aestronglyMeasurable).mpr hx_sq
  have hv := variance_nonneg (fun y ↦ h x y) (κ x)
  rw [variance_eq_sub hx_mem] at hv
  exact sub_nonneg.mp hv

/-- For $(\mu.\mathrm{map}\,\mathrm{fst})$-almost every $x$, the conditional residual
$y \mapsto h(x, y) - \alpha_h(x)$ integrates to $0$ under $\kappa(x)$. -/
theorem ae_integral_condDistrib_residual_eq_zero {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ → ℝ} (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ) :
    ∀ᵐ x ∂(μ.map Prod.fst),
      ∫ y, (h x y - ∫ t, h x t ∂(condDistrib Prod.snd Prod.fst μ x))
        ∂(condDistrib Prod.snd Prod.fst μ x) = 0 := by
  have hh_int : Integrable (fun p : ℝ × ℝ ↦ h p.1 p.2) (μ.map fun p ↦ (p.1, p.2)) := by
    simpa using hh_mem.integrable one_le_two
  filter_upwards [hh_int.condDistrib_ae_map
    measurable_fst.aemeasurable measurable_snd.aemeasurable] with x hx
  rw [integral_sub hx (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

private lemma memLp_two_condResidual {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ → ℝ} (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ) :
    MemLp (fun p : ℝ × ℝ ↦
      h p.1 p.2 - ∫ y, h p.1 y ∂(condDistrib Prod.snd Prod.fst μ p.1)) 2 μ :=
  hh_mem.sub ((memLp_two_condDistrib_integral hh_meas hh_mem).comp_measurePreserving
    (measurePreserving_fst_map μ))

/-- Every square-integrable function of the first coordinate $f(X)$ is orthogonal in $L^2(\mu)$
to the conditional residual $h(X, Y) - \mathbb{E}[h(X, Y) \mid X]$. -/
theorem integral_fst_mul_condDistrib_residual_eq_zero
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ → ℝ} (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ)
    {f : ℝ → ℝ} (hf : MemLp f 2 (μ.map Prod.fst)) :
    ∫ p : ℝ × ℝ,
      f p.1 * (h p.1 p.2 - ∫ y, h p.1 y ∂(condDistrib Prod.snd Prod.fst μ p.1)) ∂μ = 0 := by
  let ν := μ.map Prod.fst
  let κ := condDistrib Prod.snd Prod.fst μ
  let α : ℝ → ℝ := fun x ↦ ∫ y, h x y ∂κ x
  have hε_mem := memLp_two_condResidual hh_meas hh_mem
  have hf_prod : MemLp (fun p : ℝ × ℝ ↦ f p.1) 2 μ :=
    hf.comp_measurePreserving (measurePreserving_fst_map μ)
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ f p.1 * (h p.1 p.2 - α p.1)) (ν ⊗ₘ κ) := by
    rw [compProd_condDistrib_eq μ]
    exact hf_prod.integrable_mul hε_mem
  have hdis : ∫ p : ℝ × ℝ, f p.1 * (h p.1 p.2 - α p.1) ∂μ =
      ∫ p : ℝ × ℝ, f p.1 * (h p.1 p.2 - α p.1) ∂(ν ⊗ₘ κ) := by
    rw [compProd_condDistrib_eq μ]
  rw [hdis, Measure.integral_compProd hint_prod]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_integral_condDistrib_residual_eq_zero hh_mem] with x hx
  rw [integral_const_mul, hx, mul_zero]; rfl

/-- Under $\mu^{\otimes n}$, for any distinct indices $j \neq k$ and any bounded Borel function
$g : (\mathrm{Fin}\,n \to \mathbb{R}) \to \mathbb{R}$ of the first coordinates alone,
$\mathbb{E}[g(X)\,\varepsilon_j\,\varepsilon_k] = 0$. -/
theorem integral_pi_mul_condDistrib_residual_mul_eq_zero
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ → ℝ} (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ)
    {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ B : ℝ, ∀ x, |g x| ≤ B) :
    ∫ z : Fin n → ℝ × ℝ,
        g (fun i ↦ (z i).1) *
          (h (z j).1 (z j).2 -
            ∫ y, h (z j).1 y ∂(condDistrib Prod.snd Prod.fst μ (z j).1)) *
          (h (z k).1 (z k).2 -
            ∫ y, h (z k).1 y ∂(condDistrib Prod.snd Prod.fst μ (z k).1))
        ∂(Measure.pi fun _ : Fin n ↦ μ) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos j).ne'
  obtain ⟨B, hB⟩ := hg_bdd
  let κ := condDistrib Prod.snd Prod.fst μ
  let ε : ℝ × ℝ → ℝ := fun p ↦ h p.1 p.2 - ∫ y, h p.1 y ∂κ p.1
  have hε_meas : Measurable ε :=
    hh_meas.sub ((measurable_condDistrib_integral (μ := μ) hh_meas).comp measurable_fst)
  have hε_mem : MemLp ε 2 μ := memLp_two_condResidual hh_meas hh_mem
  obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hjk.symm
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ × ℝ) j
  let πm : Measure (Fin m → ℝ × ℝ) := Measure.pi fun _ : Fin m ↦ μ
  have hmp_symm : MeasurePreserving e.symm (μ.prod πm) (Measure.pi fun _ : Fin (m + 1) ↦ μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) j).symm
  let Xins (x : ℝ) (w : Fin m → ℝ × ℝ) : Fin (m + 1) → ℝ :=
    Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) j x (fun l ↦ (w l).1)
  have hj_eq (p : ℝ × ℝ) (w : Fin m → ℝ × ℝ) : e.symm (p, w) j = p := by
    change Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ × ℝ) j p w j = p
    exact Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) ↦ ℝ × ℝ) j p w
  have hk_eq (p : ℝ × ℝ) (w : Fin m → ℝ × ℝ) : e.symm (p, w) k = w k' := by
    rw [← hk']
    change Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ × ℝ) j p w (j.succAbove k') = w k'
    exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) ↦ ℝ × ℝ) j p w k'
  have hX_eq (p : ℝ × ℝ) (w : Fin m → ℝ × ℝ) :
      (fun i : Fin (m + 1) ↦ (e.symm (p, w) i).1) = Xins p.1 w := by
    funext i
    by_cases hij : i = j
    · rw [hij, hj_eq p w]
      exact (Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) ↦ ℝ) j p.1
        (fun l ↦ (w l).1)).symm
    · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij
      rw [← hl]
      change (Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ × ℝ) j p w (j.succAbove l)).1 =
        (Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) j p.1
          (fun l ↦ (w l).1) (j.succAbove l))
      rw [Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) ↦ ℝ × ℝ) j p w l,
        Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) ↦ ℝ) j p.1 (fun l ↦ (w l).1) l]
  let Φ : (ℝ × ℝ) × (Fin m → ℝ × ℝ) → ℝ := fun q ↦
    g (Xins q.1.1 q.2) * ε q.1 * ε (q.2 k')
  have hXins_meas : Measurable (fun q : (ℝ × ℝ) × (Fin m → ℝ × ℝ) ↦ Xins q.1.1 q.2) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hij : i = j
    · have heq : (fun q : (ℝ × ℝ) × (Fin m → ℝ × ℝ) ↦ Xins q.1.1 q.2 i) = fun q ↦ q.1.1 :=
        funext fun q ↦ by
          rw [hij]
          exact Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) ↦ ℝ) j q.1.1 _
      rw [heq]
      exact measurable_fst.comp measurable_fst
    · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij
      have heq : (fun q : (ℝ × ℝ) × (Fin m → ℝ × ℝ) ↦ Xins q.1.1 q.2 i) =
          fun q ↦ (q.2 l).1 :=
        funext fun q ↦ by
          rw [← hl]
          exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) ↦ ℝ) j q.1.1 _ l
      rw [heq]
      exact measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd)
  have hε1_mem : MemLp (fun q : (ℝ × ℝ) × (Fin m → ℝ × ℝ) ↦ ε q.1) 2 (μ.prod πm) :=
    hε_mem.comp_measurePreserving measurePreserving_fst
  have hε2_mem : MemLp (fun q : (ℝ × ℝ) × (Fin m → ℝ × ℝ) ↦ ε (q.2 k')) 2 (μ.prod πm) :=
    (hε_mem.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin m ↦ μ) k')).comp_measurePreserving measurePreserving_snd
  have hΦ_int : Integrable Φ (μ.prod πm) := by
    have hprod : Integrable (fun q : (ℝ × ℝ) × (Fin m → ℝ × ℝ) ↦ ε q.1 * ε (q.2 k')) (μ.prod πm) :=
      hε1_mem.integrable_mul hε2_mem
    have hbm : Integrable (fun q : (ℝ × ℝ) × (Fin m → ℝ × ℝ) ↦
        g (Xins q.1.1 q.2) * (ε q.1 * ε (q.2 k'))) (μ.prod πm) :=
      hprod.bdd_mul (hg_meas.comp hXins_meas).aestronglyMeasurable (ae_of_all _ fun q ↦ hB _)
    exact hbm.congr (ae_of_all _ fun q ↦ by simp only [Φ]; ring)
  have hrew :
      ∫ z : Fin (m + 1) → ℝ × ℝ,
          g (fun i ↦ (z i).1) * ε (z j) * ε (z k)
          ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ) =
        ∫ q : (ℝ × ℝ) × (Fin m → ℝ × ℝ), Φ q ∂(μ.prod πm) := by
    rw [← hmp_symm.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun ⟨p, w⟩ ↦ ?_)
    dsimp only [Function.comp_apply, Φ]
    rw [hX_eq p w, hj_eq p w, hk_eq p w]
  change ∫ z : Fin (m + 1) → ℝ × ℝ,
      g (fun i ↦ (z i).1) * ε (z j) * ε (z k)
      ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ) = 0
  rw [hrew, integral_prod_symm Φ hΦ_int]
  refine integral_eq_zero_of_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only [Φ, Pi.zero_apply]
  have hf_meas : Measurable (fun x : ℝ ↦ g (Xins x w) * ε (w k')) := by
    have hxw : Measurable (fun x : ℝ ↦ Xins x w) := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      by_cases hij : i = j
      · have heq : (fun x : ℝ ↦ Xins x w i) = id := funext fun x ↦ by
          rw [hij]; exact Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) ↦ ℝ) j x _
        rw [heq]; exact measurable_id
      · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij
        have heq : (fun x : ℝ ↦ Xins x w i) = fun _ ↦ (w l).1 := funext fun x ↦ by
          rw [← hl]; exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) ↦ ℝ) j x _ l
        rw [heq]; exact measurable_const
    exact ((hg_meas.comp hxw).mul measurable_const)
  have hf_mem : MemLp (fun x : ℝ ↦ g (Xins x w) * ε (w k')) 2 (μ.map Prod.fst) :=
    MemLp.of_bound hf_meas.aestronglyMeasurable (B * |ε (w k')|) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _))
  have hzero := integral_fst_mul_condDistrib_residual_eq_zero hh_meas hh_mem hf_mem
  rw [← hzero]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only [ε]
  ring

end ConditionalResidual

/-! ### 3. Hoeffding–Sandström Symmetric Degree-2 U-Statistic Kernel -/

section SandstromKernel

/-- Symmetrized empirical-process interaction kernel on pairs of bivariate observations:
$$\frac{1}{2}\bigl(A(x_0, x_1) + A(x_1, x_0)\bigr), \qquad
A(x, y) = \bigl(\mathbf{1}_{x \le y} - F_\nu(y)\bigr)\,J'(F_\nu(y))\,\alpha(y).$$ -/
def sandstromInteractionKernel (ν : Measure ℝ) (J α : ℝ → ℝ) (u : Fin 2 → ℝ × ℝ) : ℝ :=
  let F : ℝ → ℝ := cdf ν
  let A : ℝ → ℝ → ℝ := fun x y ↦ ((if x ≤ y then (1 : ℝ) else 0) - F y) * deriv J (F y) * α y
  (1 / 2 : ℝ) * (A (u 0).1 (u 1).1 + A (u 1).1 (u 0).1)

theorem sandstromInteractionKernel_def (ν : Measure ℝ) (J α : ℝ → ℝ) (u : Fin 2 → ℝ × ℝ) :
    sandstromInteractionKernel ν J α u =
      let F : ℝ → ℝ := cdf ν
      let A : ℝ → ℝ → ℝ := fun x y ↦
        ((if x ≤ y then (1 : ℝ) else 0) - F y) * deriv J (F y) * α y
      (1 / 2 : ℝ) * (A (u 0).1 (u 1).1 + A (u 1).1 (u 0).1) := rfl

/-- Full Hoeffding–Sandström symmetric degree-2 U-statistic kernel combining the centered linear
score $s(p) = J(F_X(p_1)) h(p_1, p_2) - \mathbb{E}[J(F_X) h]$ with the symmetrized
empirical-process interaction term `sandstromInteractionKernel`. -/
def sandstromUStatKernel (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (u : Fin 2 → ℝ × ℝ) : ℝ :=
  let ν : Measure ℝ := μ.map Prod.fst
  let F : ℝ → ℝ := cdf ν
  let α : ℝ → ℝ := fun x ↦ ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x)
  let s : ℝ × ℝ → ℝ := fun p ↦ J (F p.1) * h p.1 p.2 - ∫ q, J (F q.1) * h q.1 q.2 ∂μ
  (1 / 2 : ℝ) * (s (u 0) + s (u 1)) + sandstromInteractionKernel ν J α u

theorem sandstromUStatKernel_def (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (u : Fin 2 → ℝ × ℝ) :
    sandstromUStatKernel μ J h u =
      let ν : Measure ℝ := μ.map Prod.fst
      let F : ℝ → ℝ := cdf ν
      let α : ℝ → ℝ := fun x ↦ ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x)
      let s : ℝ × ℝ → ℝ := fun p ↦ J (F p.1) * h p.1 p.2 - ∫ q, J (F q.1) * h q.1 q.2 ∂μ
      (1 / 2 : ℝ) * (s (u 0) + s (u 1)) + sandstromInteractionKernel ν J α u := rfl

private lemma perm_fin_two_cases (e : Equiv.Perm (Fin 2)) :
    (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0) := by
  have h2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  rcases h2 (e 0) with h0 | h0 <;> rcases h2 (e 1) with h1 | h1 <;> simp_all

theorem isSymmetricKernel_sandstromInteractionKernel (ν : Measure ℝ) (J α : ℝ → ℝ) :
    IsSymmetricKernel (sandstromInteractionKernel ν J α) := fun e u ↦ by
  rcases perm_fin_two_cases e with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [sandstromInteractionKernel_def, h0, h1]
  · simp [sandstromInteractionKernel_def, h0, h1, add_comm]

theorem isSymmetricKernel_sandstromUStatKernel (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (J : ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    IsSymmetricKernel (sandstromUStatKernel μ J h) := fun e u ↦ by
  rcases perm_fin_two_cases e with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [sandstromUStatKernel_def, sandstromInteractionKernel_def, h0, h1]
  · simp only [sandstromUStatKernel_def, sandstromInteractionKernel_def, Function.comp_apply,
      h0, h1]
    ring

private lemma measurable_A {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {J α : ℝ → ℝ} (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1)) (hα_meas : Measurable α) :
    Measurable (fun p : ℝ × ℝ ↦
      ((if p.1 ≤ p.2 then (1 : ℝ) else 0) - cdf ν p.2) * deriv J (cdf ν p.2) * α p.2) := by
  have hF_cont : Continuous (cdf ν) := Measure.continuous_cdf_of_noAtoms ν
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
  have hm1 : Measurable (fun p : ℝ × ℝ ↦ (if p.1 ≤ p.2 then (1 : ℝ) else 0) - cdf ν p.2) :=
    (Measurable.ite hs measurable_const measurable_const).sub
      (hF_cont.measurable.comp measurable_snd)
  have hm2 : Measurable (fun p : ℝ × ℝ ↦ deriv J (cdf ν p.2)) :=
    (hJ_deriv.comp_continuous hF_cont fun x ↦ ⟨cdf_nonneg ν x, cdf_le_one ν x⟩).measurable.comp
      measurable_snd
  exact (hm1.mul hm2).mul (hα_meas.comp measurable_snd)

theorem memLp_two_sandstromInteractionKernel {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hnoAtoms : NullSingletonClass (μ.map Prod.fst))
    {J : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ) :
    MemLp (sandstromInteractionKernel (μ.map Prod.fst) J
        (fun x ↦ ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x)))
      2 (Measure.pi fun _ : Fin 2 ↦ μ) := by
  let ν := μ.map Prod.fst
  let α := fun x ↦ ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x)
  have hα_meas := measurable_condDistrib_integral (μ := μ) hh_meas
  have hα_mem := memLp_two_condDistrib_integral hh_meas hh_mem
  have hα_prod (i : Fin 2) :
      MemLp (fun u : Fin 2 → ℝ × ℝ ↦ α (u i).1) 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    (hα_mem.comp_measurePreserving (measurePreserving_fst_map μ)).comp_measurePreserving
      (measurePreserving_eval _ i)
  obtain ⟨C_dJ, hC_dJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_deriv
  have hC_dJ_nn : 0 ≤ C_dJ := (norm_nonneg _).trans (hC_dJ 0 ⟨le_rfl, zero_le_one⟩)
  have hmA : Measurable (fun u : Fin 2 → ℝ × ℝ ↦
      ((if (u 0).1 ≤ (u 1).1 then (1 : ℝ) else 0) - cdf ν (u 1).1) *
        deriv J (cdf ν (u 1).1) * α (u 1).1) :=
    (measurable_A hJ_deriv hα_meas).comp
      ((measurable_fst.comp (measurable_pi_apply 0)).prodMk
        (measurable_fst.comp (measurable_pi_apply 1)))
  have hA01 : MemLp (fun u : Fin 2 → ℝ × ℝ ↦
      ((if (u 0).1 ≤ (u 1).1 then (1 : ℝ) else 0) - cdf ν (u 1).1) *
        deriv J (cdf ν (u 1).1) * α (u 1).1) 2 (Measure.pi fun _ : Fin 2 ↦ μ) := by
    refine ((hα_prod 1).const_mul C_dJ).mono hmA.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hC_dJ_nn]
    have h1 : |((if (u 0).1 ≤ (u 1).1 then (1 : ℝ) else 0) - cdf ν (u 1).1)| ≤ 1 := by
      have h0 := cdf_nonneg ν (u 1).1
      have hc1 := cdf_le_one ν (u 1).1
      by_cases hle : (u 0).1 ≤ (u 1).1 <;> simp [hle, abs_le] <;> constructor <;> linarith
    have h2 : |deriv J (cdf ν (u 1).1)| ≤ C_dJ := by
      simpa only [Real.norm_eq_abs] using
        hC_dJ (cdf ν (u 1).1) ⟨cdf_nonneg ν (u 1).1, cdf_le_one ν (u 1).1⟩
    calc |(if (u 0).1 ≤ (u 1).1 then (1 : ℝ) else 0) - cdf ν (u 1).1| *
            |deriv J (cdf ν (u 1).1)| * |α (u 1).1|
        ≤ 1 * C_dJ * |α (u 1).1| := by gcongr
      _ = C_dJ * |α (u 1).1| := by rw [one_mul]
  have hA10 : MemLp (fun u : Fin 2 → ℝ × ℝ ↦
      ((if (u 1).1 ≤ (u 0).1 then (1 : ℝ) else 0) - cdf ν (u 0).1) *
        deriv J (cdf ν (u 0).1) * α (u 0).1) 2 (Measure.pi fun _ : Fin 2 ↦ μ) := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ × ℝ) (Equiv.swap (0 : Fin 2) 1)
    have hswap : MeasurePreserving e (Measure.pi fun _ : Fin 2 ↦ μ)
        (Measure.pi fun _ : Fin 2 ↦ μ) :=
      measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ μ) (Equiv.swap (0 : Fin 2) 1)
    have he0 (u : Fin 2 → ℝ × ℝ) : e u 0 = u 1 := by
      simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 ↦ ℝ × ℝ)
        (Equiv.swap (0 : Fin 2) 1) u 1
    have he1 (u : Fin 2 → ℝ × ℝ) : e u 1 = u 0 := by
      simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 ↦ ℝ × ℝ)
        (Equiv.swap (0 : Fin 2) 1) u 0
    have hcongr : (fun u : Fin 2 → ℝ × ℝ ↦
        ((if (u 1).1 ≤ (u 0).1 then (1 : ℝ) else 0) - cdf ν (u 0).1) *
          deriv J (cdf ν (u 0).1) * α (u 0).1) =
        (fun u : Fin 2 → ℝ × ℝ ↦
          ((if (u 0).1 ≤ (u 1).1 then (1 : ℝ) else 0) - cdf ν (u 1).1) *
            deriv J (cdf ν (u 1).1) * α (u 1).1) ∘ e := by
      ext u; simp only [Function.comp_apply, he0 u, he1 u]
    rw [hcongr]
    exact hA01.comp_measurePreserving hswap
  rw [funext (sandstromInteractionKernel_def ν J α)]
  exact (hA01.add hA10).const_mul (1 / 2 : ℝ)

theorem memLp_two_sandstromUStatKernel {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hnoAtoms : NullSingletonClass (μ.map Prod.fst))
    {J : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1)) (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ) :
    MemLp (sandstromUStatKernel μ J h) 2 (Measure.pi fun _ : Fin 2 ↦ μ) := by
  let ν := μ.map Prod.fst
  obtain ⟨C_J, hC_J⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_diff.continuousOn
  have hC_J_nn : 0 ≤ C_J := (norm_nonneg (J 0)).trans (hC_J 0 ⟨le_rfl, zero_le_one⟩)
  have hF_cont : Continuous (cdf ν) := Measure.continuous_cdf_of_noAtoms ν
  have hJF_meas : Measurable (fun p : ℝ × ℝ ↦ J (cdf ν p.1)) :=
    (hJ_diff.continuousOn.comp_continuous hF_cont
      fun x ↦ ⟨cdf_nonneg ν x, cdf_le_one ν x⟩).measurable.comp measurable_fst
  have hJh_mem : MemLp (fun p : ℝ × ℝ ↦ J (cdf ν p.1) * h p.1 p.2) 2 μ := by
    refine (hh_mem.const_mul C_J).mono
      (hJF_meas.aestronglyMeasurable.mul hh_mem.aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC_J_nn]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs] using
        hC_J (cdf ν p.1) ⟨cdf_nonneg ν p.1, cdf_le_one ν p.1⟩) (abs_nonneg _)
  let s : ℝ × ℝ → ℝ := fun p ↦ J (cdf ν p.1) * h p.1 p.2 - ∫ q, J (cdf ν q.1) * h q.1 q.2 ∂μ
  have hs_mem : MemLp s 2 μ := hJh_mem.sub (memLp_const _)
  have hs0 : MemLp (fun u : Fin 2 → ℝ × ℝ ↦ s (u 0)) 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    hs_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 0)
  have hs1 : MemLp (fun u : Fin 2 → ℝ × ℝ ↦ s (u 1)) 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    hs_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 1)
  rw [funext (sandstromUStatKernel_def μ J h)]
  exact ((hs0.add hs1).const_mul (1 / 2 : ℝ)).add
    (memLp_two_sandstromInteractionKernel hnoAtoms hJ_deriv hh_meas hh_mem)

private lemma integral_A_fst_eq_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {J α : ℝ → ℝ} (y : ℝ) :
    ∫ x : ℝ, ((if x ≤ y then (1 : ℝ) else 0) - cdf ν y) * deriv J (cdf ν y) * α y ∂ν = 0 := by
  rw [integral_mul_const, integral_mul_const]
  have h0 : ∫ x : ℝ, ((if x ≤ y then (1 : ℝ) else 0) - cdf ν y) ∂ν = 0 := by
    simp_rw [show ∀ x : ℝ, (if x ≤ y then (1 : ℝ) else 0) =
      (Iic y).indicator (fun _ ↦ (1 : ℝ)) x from fun x ↦ by by_cases hx : x ≤ y <;> simp [hx]]
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) (integrable_const _),
      integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      integral_const, probReal_univ, one_smul, ← cdf_eq_real, sub_self]
  rw [h0, zero_mul, zero_mul]

private lemma integrable_A_prod {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hnoAtoms : NullSingletonClass (μ.map Prod.fst))
    {J : ℝ → ℝ} {h : ℝ → ℝ → ℝ} (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ) :
    let ν := μ.map Prod.fst
    let α := fun x ↦ ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x)
    Integrable (fun p : ℝ × ℝ ↦
      ((if p.1 ≤ p.2 then (1 : ℝ) else 0) - cdf ν p.2) * deriv J (cdf ν p.2) * α p.2)
      (ν.prod ν) := by
  let ν := μ.map Prod.fst
  let α := fun x ↦ ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x)
  have hα_meas := measurable_condDistrib_integral (μ := μ) hh_meas
  have hα_int := (memLp_two_condDistrib_integral hh_meas hh_mem).integrable one_le_two
  obtain ⟨C_dJ, hC_dJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_deriv
  have hC_dJ_nn : 0 ≤ C_dJ := (norm_nonneg _).trans (hC_dJ 0 ⟨le_rfl, zero_le_one⟩)
  refine (measurePreserving_snd.integrable_comp_of_integrable (hα_int.norm.const_mul C_dJ)).mono'
    (measurable_A hJ_deriv hα_meas).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |(if p.1 ≤ p.2 then (1 : ℝ) else 0) - cdf ν p.2| ≤ 1 := by
    have h0 := cdf_nonneg ν p.2
    have hc1 := cdf_le_one ν p.2
    by_cases hp : p.1 ≤ p.2 <;> simp [hp, abs_le] <;> constructor <;> linarith
  have h2 : |deriv J (cdf ν p.2)| ≤ C_dJ := by
    simpa only [Real.norm_eq_abs] using
      hC_dJ (cdf ν p.2) ⟨cdf_nonneg ν p.2, cdf_le_one ν p.2⟩
  calc |(if p.1 ≤ p.2 then (1 : ℝ) else 0) - cdf ν p.2| * |deriv J (cdf ν p.2)| * |α p.2|
      ≤ 1 * C_dJ * |α p.2| := by gcongr
    _ = C_dJ * ‖α p.2‖ := by rw [one_mul, Real.norm_eq_abs]

theorem uStatMean_sandstromInteractionKernel {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hnoAtoms : NullSingletonClass (μ.map Prod.fst))
    {J : ℝ → ℝ} {h : ℝ → ℝ → ℝ} (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ) :
    uStatMean μ (sandstromInteractionKernel (μ.map Prod.fst) J
      (fun x ↦ ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x))) = 0 := by
  let ν := μ.map Prod.fst
  let α := fun x ↦ ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x)
  let A : ℝ → ℝ → ℝ := fun x y ↦
    ((if x ≤ y then (1 : ℝ) else 0) - cdf ν y) * deriv J (cdf ν y) * α y
  have hA_int := integrable_A_prod hnoAtoms hJ_deriv hh_meas hh_mem
  have hmp_fst : MeasurePreserving (fun u : Fin 2 → ℝ × ℝ ↦ ((u 0).1, (u 1).1))
      (Measure.pi fun _ : Fin 2 ↦ μ) (ν.prod ν) := by
    have h1 : (fun u : Fin 2 → ℝ × ℝ ↦ ((u 0).1, (u 1).1)) =
        Prod.map Prod.fst Prod.fst ∘ ⇑(MeasurableEquiv.finTwoArrow) := rfl
    rw [h1]
    exact ((measurePreserving_fst_map μ).prod (measurePreserving_fst_map μ)).comp
      (measurePreserving_finTwoArrow μ)
  have hmp_snd : MeasurePreserving (fun u : Fin 2 → ℝ × ℝ ↦ ((u 1).1, (u 0).1))
      (Measure.pi fun _ : Fin 2 ↦ μ) (ν.prod ν) := by
    have h1 : (fun u : Fin 2 → ℝ × ℝ ↦ ((u 1).1, (u 0).1)) =
        Prod.swap ∘ fun u : Fin 2 → ℝ × ℝ ↦ ((u 0).1, (u 1).1) := rfl
    rw [h1]
    exact Measure.measurePreserving_swap.comp hmp_fst
  have hI1 : ∫ u : Fin 2 → ℝ × ℝ, A (u 0).1 (u 1).1 ∂(Measure.pi fun _ : Fin 2 ↦ μ) = 0 := by
    rw [integral_comp_mp hmp_fst hA_int.aestronglyMeasurable, integral_prod_symm _ hA_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    exact (integral_A_fst_eq_zero (ν := ν) (J := J) (α := α) y)
  have hI2 : ∫ u : Fin 2 → ℝ × ℝ, A (u 1).1 (u 0).1 ∂(Measure.pi fun _ : Fin 2 ↦ μ) = 0 := by
    rw [integral_comp_mp hmp_snd hA_int.aestronglyMeasurable, integral_prod_symm _ hA_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    exact (integral_A_fst_eq_zero (ν := ν) (J := J) (α := α) y)
  have hi1 : Integrable (fun u : Fin 2 → ℝ × ℝ ↦ A (u 0).1 (u 1).1)
      (Measure.pi fun _ : Fin 2 ↦ μ) :=
    hmp_fst.integrable_comp_of_integrable hA_int
  have hi2 : Integrable (fun u : Fin 2 → ℝ × ℝ ↦ A (u 1).1 (u 0).1)
      (Measure.pi fun _ : Fin 2 ↦ μ) :=
    hmp_snd.integrable_comp_of_integrable hA_int
  rw [uStatMean_def]
  simp_rw [sandstromInteractionKernel_def]
  rw [integral_const_mul, integral_add hi1 hi2, hI1, hI2, add_zero, mul_zero]

theorem uStatMean_sandstromUStatKernel {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hnoAtoms : NullSingletonClass (μ.map Prod.fst))
    {J : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1)) (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ) :
    uStatMean μ (sandstromUStatKernel μ J h) = 0 := by
  let ν := μ.map Prod.fst
  have hJh_int : Integrable (fun p : ℝ × ℝ ↦ J (cdf ν p.1) * h p.1 p.2) μ := by
    obtain ⟨C_J, hC_J⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_diff.continuousOn
    have hF_cont : Continuous (cdf ν) := Measure.continuous_cdf_of_noAtoms ν
    have hJF_meas : Measurable (fun p : ℝ × ℝ ↦ J (cdf ν p.1)) :=
      (hJ_diff.continuousOn.comp_continuous hF_cont
        fun x ↦ ⟨cdf_nonneg ν x, cdf_le_one ν x⟩).measurable.comp measurable_fst
    exact ((hh_mem.integrable one_le_two).norm.const_mul C_J).mono'
      (hJF_meas.aestronglyMeasurable.mul hh_mem.aestronglyMeasurable) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [Real.norm_eq_abs] using
            hC_J (cdf ν p.1) ⟨cdf_nonneg ν p.1, cdf_le_one ν p.1⟩) (abs_nonneg _))
  let α := fun x ↦ ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x)
  let s0 : ℝ × ℝ → ℝ := fun p ↦ J (cdf ν p.1) * h p.1 p.2 - ∫ q, J (cdf ν q.1) * h q.1 q.2 ∂μ
  have hs0_int : Integrable s0 μ := hJh_int.sub (integrable_const _)
  have hs0_zero : ∫ p, s0 p ∂μ = 0 := by
    dsimp only [s0]
    rw [integral_sub hJh_int (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hpi0 : Integrable (fun u : Fin 2 → ℝ × ℝ ↦ s0 (u 0)) (Measure.pi fun _ : Fin 2 ↦ μ) :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 0).integrable_comp_of_integrable hs0_int
  have hpi1 : Integrable (fun u : Fin 2 → ℝ × ℝ ↦ s0 (u 1)) (Measure.pi fun _ : Fin 2 ↦ μ) :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 1).integrable_comp_of_integrable hs0_int
  have hK_int' : Integrable (sandstromInteractionKernel ν J α) (Measure.pi fun _ : Fin 2 ↦ μ) :=
    (memLp_two_sandstromInteractionKernel hnoAtoms hJ_deriv hh_meas hh_mem).integrable one_le_two
  have hsum_int : Integrable (fun u : Fin 2 → ℝ × ℝ ↦ (1 / 2 : ℝ) * (s0 (u 0) + s0 (u 1)))
      (Measure.pi fun _ : Fin 2 ↦ μ) :=
    (hpi0.add hpi1).const_mul (1 / 2 : ℝ)
  have hfun : ∀ y : Fin 2 → ℝ × ℝ, sandstromUStatKernel μ J h y =
      (1 / 2 : ℝ) * (s0 (y 0) + s0 (y 1)) + sandstromInteractionKernel ν J α y := fun _ ↦ rfl
  rw [uStatMean_def]
  simp_rw [hfun]
  rw [integral_add hsum_int hK_int',
    integral_const_mul, integral_add hpi0 hpi1,
    integral_comp_eval (μ := fun _ : Fin 2 ↦ μ) hs0_int.aestronglyMeasurable,
    integral_comp_eval (μ := fun _ : Fin 2 ↦ μ) hs0_int.aestronglyMeasurable,
    hs0_zero, add_zero, mul_zero, zero_add]
  exact uStatMean_sandstromInteractionKernel hnoAtoms hJ_deriv hh_meas hh_mem

theorem two_mul_uStatProj1_sandstromUStatKernel {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hnoAtoms : NullSingletonClass (μ.map Prod.fst))
    {J : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1)) (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ) (p : ℝ × ℝ) :
    (2 : ℝ) * uStatProj1 μ (sandstromUStatKernel μ J h) p =
      sandstromInfluence (μ.map Prod.fst) J
        (fun x ↦ ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x)) p.1 +
      J (cdf (μ.map Prod.fst) p.1) *
        (h p.1 p.2 - ∫ y, h p.1 y ∂(condDistrib Prod.snd Prod.fst μ p.1)) := by
  let ν := μ.map Prod.fst
  let F : ℝ → ℝ := cdf ν
  let κ := condDistrib Prod.snd Prod.fst μ
  let α : ℝ → ℝ := fun x ↦ ∫ y, h x y ∂κ x
  let cT : ℝ := ∫ q : ℝ × ℝ, J (F q.1) * h q.1 q.2 ∂μ
  let s : ℝ × ℝ → ℝ := fun q ↦ J (F q.1) * h q.1 q.2 - cT
  let A : ℝ → ℝ → ℝ := fun x y ↦ ((if x ≤ y then (1 : ℝ) else 0) - F y) * deriv J (F y) * α y
  obtain ⟨C_J, hC_J⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_diff.continuousOn
  have hC_J_nn : 0 ≤ C_J := (norm_nonneg (J 0)).trans (hC_J 0 ⟨le_rfl, zero_le_one⟩)
  have hF_cont : Continuous F := Measure.continuous_cdf_of_noAtoms ν
  have hJF_meas : Measurable (fun q : ℝ × ℝ ↦ J (F q.1)) :=
    (hJ_diff.continuousOn.comp_continuous hF_cont
      fun x ↦ ⟨cdf_nonneg ν x, cdf_le_one ν x⟩).measurable.comp measurable_fst
  have hJh_mem : MemLp (fun q : ℝ × ℝ ↦ J (F q.1) * h q.1 q.2) 2 μ := by
    refine (hh_mem.const_mul C_J).mono
      (hJF_meas.aestronglyMeasurable.mul hh_mem.aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC_J_nn]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs] using
        hC_J (F q.1) ⟨cdf_nonneg ν q.1, cdf_le_one ν q.1⟩) (abs_nonneg _)
  have hJh_int : Integrable (fun q : ℝ × ℝ ↦ J (F q.1) * h q.1 q.2) μ :=
    hJh_mem.integrable one_le_two
  have hs_int : Integrable s μ := hJh_int.sub (integrable_const cT)
  have hs_zero : ∫ q, s q ∂μ = 0 := by
    dsimp only [s, cT]
    rw [integral_sub hJh_int (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hα_meas := measurable_condDistrib_integral (μ := μ) hh_meas
  have hα_mem := memLp_two_condDistrib_integral hh_meas hh_mem
  have hα_int := hα_mem.integrable one_le_two
  obtain ⟨C_dJ, hC_dJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_deriv
  have hC_dJ_nn : 0 ≤ C_dJ := (norm_nonneg _).trans (hC_dJ 0 ⟨le_rfl, zero_le_one⟩)
  have hdJ_α_int : Integrable (fun x : ℝ ↦ deriv J (F x) * α x) ν := by
    have hm : Measurable (fun x : ℝ ↦ deriv J (F x) * α x) :=
      ((hJ_deriv.comp_continuous hF_cont fun x ↦ ⟨cdf_nonneg ν x, cdf_le_one ν x⟩).measurable.mul
        hα_meas)
    refine (hα_int.norm.const_mul C_dJ).mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs] using
        hC_dJ (F x) ⟨cdf_nonneg ν x, cdf_le_one ν x⟩) (abs_nonneg _)
  have hAp_ν_int : Integrable (fun x : ℝ ↦ A p.1 x) ν := by
    have h1 : Measurable (fun x : ℝ ↦ if p.1 ≤ x then (1 : ℝ) else (0 : ℝ)) :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    have h3 : Measurable (fun x : ℝ ↦ A p.1 x) :=
      ((h1.sub hF_cont.measurable).mul
        (hJ_deriv.comp_continuous hF_cont
          fun x ↦ ⟨cdf_nonneg ν x, cdf_le_one ν x⟩).measurable).mul hα_meas
    refine (hdJ_α_int.norm).mono' h3.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [A]
    rw [mul_assoc, Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    have h0 := cdf_nonneg ν x; have h1 := cdf_le_one ν x
    by_cases hpx : p.1 ≤ x <;> simp [hpx, abs_le] <;> constructor <;> linarith
  have hAq_ν_int : Integrable (fun x : ℝ ↦ A x p.1) ν := by
    have h1 : Measurable (fun x : ℝ ↦ if x ≤ p.1 then (1 : ℝ) else (0 : ℝ)) :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    have hm : Measurable (fun x : ℝ ↦ A x p.1) :=
      ((h1.sub (measurable_const (a := F p.1))).mul
        (measurable_const (a := deriv J (F p.1)))).mul (measurable_const (a := α p.1))
    exact Integrable.of_bound hm.aestronglyMeasurable (|deriv J (F p.1) * α p.1|)
      (ae_of_all _ fun x ↦ by
        dsimp only [A]
        rw [mul_assoc, Real.norm_eq_abs, abs_mul]
        refine mul_le_of_le_one_left (abs_nonneg _) ?_
        have h0 := cdf_nonneg ν p.1; have h1 := cdf_le_one ν p.1
        by_cases hxp : x ≤ p.1 <;> simp [hxp, abs_le] <;> constructor <;> linarith)
  have hAp_int : Integrable (fun q : ℝ × ℝ ↦ A p.1 q.1) μ :=
    (measurePreserving_fst_map μ).integrable_comp_of_integrable hAp_ν_int
  have hAq_int : Integrable (fun q : ℝ × ℝ ↦ A q.1 p.1) μ :=
    (measurePreserving_fst_map μ).integrable_comp_of_integrable hAq_ν_int
  have hcT_eq : cT = ∫ x : ℝ, J (F x) * α x ∂ν := by
    have hcomp : Integrable (fun q : ℝ × ℝ ↦ J (F q.1) * h q.1 q.2) (ν ⊗ₘ κ) := by
      rwa [compProd_condDistrib_eq μ]
    have hdis : ∫ q : ℝ × ℝ, J (F q.1) * h q.1 q.2 ∂μ =
        ∫ q : ℝ × ℝ, J (F q.1) * h q.1 q.2 ∂(ν ⊗ₘ κ) := by
      rw [compProd_condDistrib_eq μ]
    dsimp only [cT]
    rw [hdis, Measure.integral_compProd hcomp]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [α]
    rw [integral_const_mul]
  have hAp_eval : ∫ q : ℝ × ℝ, A p.1 q.1 ∂μ =
      ∫ x : ℝ, ((if p.1 ≤ x then (1 : ℝ) else 0) - F x) * deriv J (F x) * α x ∂ν :=
    integral_comp_mp (measurePreserving_fst_map μ) hAp_ν_int.aestronglyMeasurable
  have hAq_eval : ∫ q : ℝ × ℝ, A q.1 p.1 ∂μ = 0 := by
    rw [integral_comp_mp (measurePreserving_fst_map μ) hAq_ν_int.aestronglyMeasurable]
    exact integral_A_fst_eq_zero (ν := ν) (J := J) (α := α) p.1
  have hproj_eq : uStatProj1 μ (sandstromUStatKernel μ J h) p =
      ∫ q : ℝ × ℝ, ((1 / 2 : ℝ) * (s p + s q) + (1 / 2 : ℝ) * (A p.1 q.1 + A q.1 p.1)) ∂μ := by
    rw [uStatProj1_eq_integral_finCons, uStatMean_sandstromUStatKernel hnoAtoms hJ_diff hJ_deriv
      hh_meas hh_mem, sub_zero]
    have hfun : ∀ u : Fin 1 → ℝ × ℝ, sandstromUStatKernel μ J h (Fin.cons p u) =
        ((1 / 2 : ℝ) * (s p + s (u 0)) + (1 / 2 : ℝ) * (A p.1 (u 0).1 + A (u 0).1 p.1)) :=
      fun u ↦ by simp [sandstromUStatKernel_def, sandstromInteractionKernel_def, ν, F, κ, α, cT,
        s, A]
    simp_rw [hfun]
    exact (measurePreserving_funUnique μ (Fin 1)).integral_comp'
      (g := fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * (s p + s q) + (1 / 2 : ℝ) * (A p.1 q.1 + A q.1 p.1))
  have hs_lin_int : Integrable (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * (s p + s q)) μ :=
    ((integrable_const (s p)).add hs_int).const_mul (1 / 2 : ℝ)
  have hA_lin_int : Integrable (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * (A p.1 q.1 + A q.1 p.1)) μ :=
    (hAp_int.add hAq_int).const_mul (1 / 2 : ℝ)
  rw [hproj_eq, integral_add hs_lin_int hA_lin_int, integral_const_mul, integral_const_mul,
    integral_add (integrable_const (s p)) hs_int, integral_const, probReal_univ, one_smul,
    hs_zero, add_zero, integral_add hAp_int hAq_int, hAp_eval, hAq_eval, add_zero]
  rw [sandstromInfluence_def]
  dsimp only [s, cT]
  rw [← hcT_eq]
  ring

private def finTwoEmbEquivSigmaErase (n : ℕ) :
    (Fin 2 ↪ Fin n) ≃ (Σ j : Fin n, {k : Fin n // k ∈ Finset.univ.erase j}) where
  toFun e := ⟨e 0, ⟨e 1, Finset.mem_erase.mpr
    ⟨(e.injective.ne (by decide)).symm, Finset.mem_univ _⟩⟩⟩
  invFun p := ⟨fun i ↦ if i = 0 then p.1 else p.2.1, fun a b hab ↦ by
    have hne : p.2.1 ≠ p.1 := (Finset.mem_erase.mp p.2.2).1
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hne.symm
    · exact absurd hab hne
    · rfl⟩
  left_inv e := DFunLike.ext _ _ fun i ↦ by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨j, ⟨k, hk⟩⟩; rfl

private lemma sum_finTwoEmb_eq {n : ℕ} (f : Fin n → Fin n → ℝ) :
    ∑ e : Fin 2 ↪ Fin n, f (e 0) (e 1) =
      ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, f j k := by
  rw [Fintype.sum_equiv (finTwoEmbEquivSigmaErase n)
      (fun e ↦ f (e 0) (e 1)) (fun p ↦ f p.1 p.2.1) (fun _ ↦ rfl),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Finset.sum_coe_sort (Finset.univ.erase j) (fun k ↦ f j k)

theorem orderedUStatistic_sandstromUStatKernel_eq {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {J : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℝ × ℝ) :
    let ν := μ.map Prod.fst
    let F := cdf ν
    let α := fun x ↦ ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x)
    let s := fun p : ℝ × ℝ ↦ J (F p.1) * h p.1 p.2 - ∫ q, J (F q.1) * h q.1 q.2 ∂μ
    orderedUStatistic (sandstromUStatKernel μ J h) z =
      ((n : ℝ)⁻¹) * ∑ k : Fin n, s (z k) +
        orderedUStatistic (sandstromInteractionKernel ν J α) z := by
  intro ν F α s
  have hlin := orderedUStatistic_add
    (fun u : Fin 2 → ℝ × ℝ ↦ (1 / 2 : ℝ) * (s (u 0) + s (u 1)))
    (sandstromInteractionKernel ν J α) z
  have hker : sandstromUStatKernel μ J h =
      fun u ↦ (1 / 2 : ℝ) * (s (u 0) + s (u 1)) + sandstromInteractionKernel ν J α u := by
    ext u; rfl
  rw [hker, hlin]
  congr 1
  rw [orderedUStatistic_def, smul_eq_mul]
  have hcard : Fintype.card (Fin 2 ↪ Fin n) = n * (n - 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    ring
  have hsum : ∑ e : Fin 2 ↪ Fin n, (1 / 2 : ℝ) * (s (z (e 0)) + s (z (e 1))) =
      ((n - 1 : ℕ) : ℝ) * ∑ k : Fin n, s (z k) := by
    rw [← Finset.mul_sum, sum_finTwoEmb_eq (fun j k ↦ s (z j) + s (z k))]
    have hsplit : ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, (s (z j) + s (z k)) =
        (∑ j : Fin n, ∑ _k ∈ Finset.univ.erase j, s (z j)) +
          ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, s (z k) := by
      simp_rw [Finset.sum_add_distrib]
    have h1 : ∑ j : Fin n, ∑ _k ∈ Finset.univ.erase j, s (z j) =
        ((n - 1 : ℕ) : ℝ) * ∑ k : Fin n, s (z k) := by
      simp_rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, s (z k) =
        ((n - 1 : ℕ) : ℝ) * ∑ k : Fin n, s (z k) := by
      have hcomm : ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, s (z k) =
          ∑ j : Fin n, ∑ k : Fin n, (if j ≠ k then s (z k) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter, show Finset.univ.filter (fun k : Fin n ↦ j ≠ k) =
          Finset.univ.erase j from by ext k; simp [ne_comm]]
      rw [hcomm, Finset.sum_comm]
      simp_rw [← Finset.sum_filter, show ∀ k : Fin n,
        Finset.univ.filter (fun j : Fin n ↦ j ≠ k) = Finset.univ.erase k from fun k ↦ by
          ext j; simp,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hsplit, h1, h2]
    ring
  simp_rw [Function.comp_apply]
  rw [hcard, hsum]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hn_ne, hm_ne]

theorem orderedUStatistic_sandstromInteractionKernel_eq {ν : Measure ℝ}
    (J α : ℝ → ℝ) {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℝ × ℝ) :
    let F := cdf ν
    let A : ℝ → ℝ → ℝ := fun x y ↦ ((if x ≤ y then (1 : ℝ) else 0) - F y) * deriv J (F y) * α y
    orderedUStatistic (sandstromInteractionKernel ν J α) z =
      (((n * (n - 1) : ℕ) : ℝ)⁻¹) * ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, A (z j).1 (z k).1 := by
  intro F A
  rw [orderedUStatistic_def, smul_eq_mul]
  have hcard : Fintype.card (Fin 2 ↪ Fin n) = n * (n - 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    ring
  have hsum : ∑ e : Fin 2 ↪ Fin n, sandstromInteractionKernel ν J α (z ∘ e) =
      ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, A (z j).1 (z k).1 := by
    simp_rw [sandstromInteractionKernel_def, Function.comp_apply]
    rw [← Finset.mul_sum, sum_finTwoEmb_eq (fun j k ↦ A (z j).1 (z k).1 + A (z k).1 (z j).1)]
    have hsplit : ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, (A (z j).1 (z k).1 + A (z k).1 (z j).1) =
        (∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, A (z j).1 (z k).1) +
          ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, A (z k).1 (z j).1 := by
      simp_rw [Finset.sum_add_distrib]
    have hswap : ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, A (z k).1 (z j).1 =
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, A (z j).1 (z k).1 := by
      have hc : ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, A (z k).1 (z j).1 =
          ∑ j : Fin n, ∑ k : Fin n, (if j ≠ k then A (z k).1 (z j).1 else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter, show Finset.univ.filter (fun k : Fin n ↦ j ≠ k) =
          Finset.univ.erase j from by ext k; simp [ne_comm]]
      rw [hc, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_filter, show Finset.univ.filter (fun j : Fin n ↦ j ≠ k) =
        Finset.univ.erase k from by ext j; simp]
    rw [hsplit, hswap]
    ring
  rw [hcard, hsum]

theorem four_mul_variance_uStatProj1_sandstromUStatKernel
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hnoAtoms : NullSingletonClass (μ.map Prod.fst))
    {J : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hJ_diff : DifferentiableOn ℝ J (Icc 0 1)) (hJ_deriv : ContinuousOn (deriv J) (Icc 0 1))
    (hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ) :
    ((1 + 1 : ℝ) ^ 2) * Var[uStatProj1 μ (sandstromUStatKernel μ J h); μ] =
      Var[sandstromInfluence (μ.map Prod.fst) J
        (fun x ↦ ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x)); μ.map Prod.fst] +
      ∫ x, (J (cdf (μ.map Prod.fst) x)) ^ 2 *
        (∫ y, (h x y - ∫ t, h x t ∂(condDistrib Prod.snd Prod.fst μ x)) ^ 2
          ∂(condDistrib Prod.snd Prod.fst μ x))
        ∂(μ.map Prod.fst) := by
  let ν := μ.map Prod.fst
  let F : ℝ → ℝ := cdf ν
  let κ := condDistrib Prod.snd Prod.fst μ
  let α : ℝ → ℝ := fun x ↦ ∫ y, h x y ∂κ x
  let ψ : ℝ → ℝ := sandstromInfluence ν J α
  let rfn : ℝ × ℝ → ℝ := fun p ↦ J (F p.1) * (h p.1 p.2 - α p.1)
  have hα_mem := memLp_two_condDistrib_integral hh_meas hh_mem
  have hψ_mem : MemLp ψ 2 ν := memLp_two_sandstromInfluence hJ_diff hJ_deriv hα_mem
  have hψ_fst_mem : MemLp (fun p : ℝ × ℝ ↦ ψ p.1) 2 μ :=
    hψ_mem.comp_measurePreserving (measurePreserving_fst_map μ)
  obtain ⟨C_J, hC_J⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_diff.continuousOn
  have hC_J_nn : 0 ≤ C_J := (norm_nonneg (J 0)).trans (hC_J 0 ⟨le_rfl, zero_le_one⟩)
  have hF_cont : Continuous F := Measure.continuous_cdf_of_noAtoms ν
  have hJF_meas : Measurable (fun x : ℝ ↦ J (F x)) :=
    (hJ_diff.continuousOn.comp_continuous hF_cont
      fun x ↦ ⟨cdf_nonneg ν x, cdf_le_one ν x⟩).measurable
  have hε_mem := memLp_two_condResidual hh_meas hh_mem
  have hr_mem : MemLp rfn 2 μ := by
    refine (hε_mem.const_mul C_J).mono
      ((hJF_meas.comp measurable_fst).aestronglyMeasurable.mul hε_mem.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC_J_nn]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs] using
        hC_J (F p.1) ⟨cdf_nonneg ν p.1, cdf_le_one ν p.1⟩) (abs_nonneg _)
  have htwo_eq : (fun p : ℝ × ℝ ↦ (2 : ℝ) * uStatProj1 μ (sandstromUStatKernel μ J h) p) =
      fun p ↦ ψ p.1 + rfn p :=
    funext (two_mul_uStatProj1_sandstromUStatKernel hnoAtoms hJ_diff hJ_deriv hh_meas hh_mem)
  have hvar_scale : ((1 + 1 : ℝ) ^ 2) * Var[uStatProj1 μ (sandstromUStatKernel μ J h); μ] =
      Var[fun p : ℝ × ℝ ↦ (2 : ℝ) * uStatProj1 μ (sandstromUStatKernel μ J h) p; μ] := by
    rw [variance_const_mul]; ring
  have hcov0 : cov[fun p : ℝ × ℝ ↦ ψ p.1, rfn; μ] = 0 := by
    have hψ_zero : ∫ p : ℝ × ℝ, ψ p.1 ∂μ = 0 := by
      rw [integral_comp_mp (measurePreserving_fst_map μ) hψ_mem.aestronglyMeasurable]
      exact integral_sandstromInfluence hJ_diff hJ_deriv hα_mem
    have hr_zero : ∫ p : ℝ × ℝ, rfn p ∂μ = 0 := by
      have hJF_mem : MemLp (fun x : ℝ ↦ J (F x)) 2 ν :=
        MemLp.of_bound hJF_meas.aestronglyMeasurable C_J (ae_of_all _ fun x ↦ by
          simpa only [Real.norm_eq_abs] using hC_J (F x) ⟨cdf_nonneg ν x, cdf_le_one ν x⟩)
      exact integral_fst_mul_condDistrib_residual_eq_zero hh_meas hh_mem hJF_mem
    rw [covariance_eq_sub hψ_fst_mem hr_mem, hψ_zero, hr_zero, zero_mul, sub_zero]
    have hψJF_mem : MemLp (fun x : ℝ ↦ ψ x * J (F x)) 2 ν := by
      refine (hψ_mem.const_mul C_J).mono
        (hψ_mem.aestronglyMeasurable.mul hJF_meas.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC_J_nn, mul_comm C_J]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using hC_J (F x) ⟨cdf_nonneg ν x, cdf_le_one ν x⟩)
        (abs_nonneg _)
    have hprod_eq : ((fun p : ℝ × ℝ ↦ ψ p.1) * rfn) =
        fun p ↦ (ψ p.1 * J (F p.1)) * (h p.1 p.2 - α p.1) := by
      ext p; dsimp only [Pi.mul_apply, rfn]; ring
    rw [hprod_eq]
    exact integral_fst_mul_condDistrib_residual_eq_zero hh_meas hh_mem hψJF_mem
  have hvar_ψ : Var[fun p : ℝ × ℝ ↦ ψ p.1; μ] = Var[ψ; ν] := by
    have hμ_zero : ∫ p : ℝ × ℝ, ψ p.1 ∂μ = 0 := by
      rw [integral_comp_mp (measurePreserving_fst_map μ) hψ_mem.aestronglyMeasurable]
      exact integral_sandstromInfluence hJ_diff hJ_deriv hα_mem
    have hν_zero : ∫ x : ℝ, ψ x ∂ν = 0 :=
      integral_sandstromInfluence hJ_diff hJ_deriv hα_mem
    rw [variance_of_integral_eq_zero hψ_fst_mem.aemeasurable hμ_zero,
      variance_of_integral_eq_zero hψ_mem.aemeasurable hν_zero]
    exact integral_comp_mp (measurePreserving_fst_map μ) (hψ_mem.aestronglyMeasurable.pow 2)
  have hvar_r : Var[rfn; μ] =
      ∫ x, (J (F x)) ^ 2 * (∫ y, (h x y - α x) ^ 2 ∂κ x) ∂ν := by
    have hr_zero : ∫ p : ℝ × ℝ, rfn p ∂μ = 0 := by
      have hJF_mem : MemLp (fun x : ℝ ↦ J (F x)) 2 ν :=
        MemLp.of_bound hJF_meas.aestronglyMeasurable C_J (ae_of_all _ fun x ↦ by
          simpa only [Real.norm_eq_abs] using hC_J (F x) ⟨cdf_nonneg ν x, cdf_le_one ν x⟩)
      exact integral_fst_mul_condDistrib_residual_eq_zero hh_meas hh_mem hJF_mem
    have hr_sq : Integrable (fun p : ℝ × ℝ ↦ rfn p ^ 2) (ν ⊗ₘ κ) := by
      rw [compProd_condDistrib_eq μ]; exact hr_mem.integrable_sq
    have hdis : ∫ p : ℝ × ℝ, rfn p ^ 2 ∂μ = ∫ p : ℝ × ℝ, rfn p ^ 2 ∂(ν ⊗ₘ κ) := by
      rw [compProd_condDistrib_eq μ]
    rw [variance_of_integral_eq_zero hr_mem.aemeasurable hr_zero, hdis,
      Measure.integral_compProd hr_sq]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [rfn]
    simp_rw [mul_pow, integral_const_mul]
  have hadd_fn : (fun p : ℝ × ℝ ↦ ψ p.1 + rfn p) = (fun p ↦ ψ p.1) + rfn := rfl
  rw [hvar_scale, htwo_eq, hadd_fn, variance_add hψ_fst_mem hr_mem, hcov0, mul_zero, add_zero,
    hvar_ψ, hvar_r]

/-- **Non-vacuity witness for `four_mul_variance_uStatProj1_sandstromUStatKernel`**: on
$\mu = \mathrm{unitUniformMeasure} \otimes \mathrm{unitUniformMeasure}$, $J = \mathrm{id}$, and
$h(x, y) = x$, all hypotheses hold jointly and the scaled projection variance equals $1/45 > 0$. -/
theorem sandstromUStatKernel_unitUniform_witness :
    let μ : Measure (ℝ × ℝ) := unitUniformMeasure.prod unitUniformMeasure
    let J : ℝ → ℝ := id
    let h : ℝ → ℝ → ℝ := fun x _ ↦ x
    IsProbabilityMeasure μ ∧ NullSingletonClass (μ.map Prod.fst) ∧
      ((1 + 1 : ℝ) ^ 2) * Var[uStatProj1 μ (sandstromUStatKernel μ J h); μ] = 1 / 45 := by
  intro μ J h
  have hfst : μ.map Prod.fst = unitUniformMeasure := by simp [μ]
  have hnoAtoms : NullSingletonClass (μ.map Prod.fst) := hfst.symm ▸ inferInstance
  have hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2) := measurable_fst
  have hh_mem : MemLp (fun p : ℝ × ℝ ↦ h p.1 p.2) 2 μ :=
    (memLp_of_bounded (a := (0 : ℝ)) (b := 1) ae_mem_Icc_unitUniformMeasure
      aestronglyMeasurable_id 2).comp_measurePreserving measurePreserving_fst
  have hvar := four_mul_variance_uStatProj1_sandstromUStatKernel hnoAtoms
    differentiable_id.differentiableOn (by rw [deriv_id']; exact continuousOn_const)
    hh_meas hh_mem
  have hα_eq : (fun x ↦ ∫ y, h x y ∂(condDistrib Prod.snd Prod.fst μ x)) = id := by
    ext x
    change ∫ _, x ∂(condDistrib Prod.snd Prod.fst μ x) = x
    rw [integral_const, probReal_univ, one_smul]
  have hres0 : ∀ x, ∫ y, (h x y -
      ∫ t, h x t ∂(condDistrib Prod.snd Prod.fst μ x)) ^ 2
        ∂(condDistrib Prod.snd Prod.fst μ x) = 0 := fun x ↦ by
    have heq := congrFun hα_eq x
    dsimp only [h] at heq ⊢
    simp [heq]
  simp_rw [hα_eq, hres0, mul_zero, integral_zero, add_zero, hfst] at hvar
  exact ⟨inferInstance, hnoAtoms, hvar.trans sandstromInfluence_witness.2.2⟩

end SandstromKernel

end ProbabilityTheory

end
