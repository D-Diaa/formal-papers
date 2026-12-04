module

public import PaperLib.RepresentationTheory.Continuous.WeakContainment.SpectralGap

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Matrix-Coefficient $L^p$ Filtrations, Kunze–Stein Groups, and Spectral Gap Absorption

This module formalizes matrix-coefficient $L^p$ and $L^{p+\varepsilon}$ filtrations of continuous
unitary representations, the Kunze–Stein $L^p(G) * L^2(G) \subseteq L^2(G)$ convolution operator
bound on locally compact groups, and the spectral gap absorption principle ($1 \not\prec \pi
\implies 1 \not\prec \pi \mathbin{\widehat{\otimes}} \rho$), including Fell-closed ideal and
$\widehat{G}_p$ filtration reductions as well as Bekka's product permanence theorem on
$G_1 \times G_2$ and finite products $\prod_{k < n} G_k$.

## Main declarations

* `ContRepresentation.IsLpRepresentation`, `ContRepresentation.IsAlmostLpRepresentation`,
  `ContRepresentation.IsLpRepresentation.mono`, `ContRepresentation.IsAlmostLpRepresentation.mono`,
  `ContRepresentation.IsLpRepresentation.hilbertTensor`,
  `ContRepresentation.IsAlmostLpRepresentation.hilbertTensor`,
  `ContRepresentation.not_isAlmostLpRepresentation_trivial_of_not_compactSpace`: dense-subspace
  $L^p$ and $L^{p+\varepsilon}$ matrix-coefficient classes ($\widehat{G}_p$), exponent monotonicity,
  completed tensor-product permanence, and non-membership of the trivial representation on
  non-compact locally compact groups.
* `TopologicalGroup.IsKunzeSteinGroup`, `TopologicalGroup.isKunzeSteinGroup_of_compactSpace`,
  `TopologicalGroup.not_isKunzeSteinGroup_of_infinite_order`: Kunze–Stein convolution bound
  $\|\lambda(f)\|_{\mathcal{B}(L^2(G))} \le C_p \|f\|_{L^p(G)}$ for $1 \le p < 2$, compact-group
  permanence, and failure on discrete groups containing an element of infinite order (e.g.
  $\mathbb{Z}$).
* `TopologicalGroup.HasSpectralGapAbsorption`,
  `TopologicalGroup.hasSpectralGapAbsorption_of_closedIdeal_filtration`,
  `TopologicalGroup.hasSpectralGapAbsorption_of_almostLp_filtration`,
  `ContRepresentation.IsWeaklyEquivToExternalTensor`,
  `ContRepresentation.hasSpectralGapFromTrivial_hilbertTensor_of_prod`,
  `TopologicalGroup.hasSpectralGapAbsorption_prod`,
  `TopologicalGroup.hasSpectralGapAbsorption_pi_fin`: tensor-product spectral gap absorption,
  deduction from Fell-closed ideal and $\widehat{G}_p$ filtrations on non-compact groups, and
  Bekka's Lemma 4 product permanence across direct products.
-/

public section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace Pointwise

namespace ContRepresentation

/-! ### Matrix-coefficient $L^p$ and $L^{p+\varepsilon}$ representations -/

section LpRepresentations

variable {G H E F : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

omit [TopologicalSpace G] in
/-- **$L^p$ representation**: there exists a dense $\mathbb{C}$-subspace $W \subseteq H$ such that
for all $u, v \in W$, the matrix coefficient $g \mapsto \langle \pi(g) u, v \rangle_{\mathbb{C}}$
lies in $L^p(G, \mu)$ (with exponent `ENNReal.ofReal p`, which equals `0` for `p ≤ 0`, where
`MemLp` reduces to `AEStronglyMeasurable`). -/
def IsLpRepresentation (μ : Measure G) (p : ℝ) (π : ContRepresentation ℂ G H) : Prop :=
  ∃ W : Submodule ℂ H, Dense (W : Set H) ∧
    ∀ u ∈ W, ∀ v ∈ W, MemLp (fun g ↦ ⟪π g u, v⟫_ℂ) (ENNReal.ofReal p) μ

omit [TopologicalSpace G] in
lemma isLpRepresentation_def (μ : Measure G) (p : ℝ) (π : ContRepresentation ℂ G H) :
    π.IsLpRepresentation μ p = (∃ W : Submodule ℂ H, Dense (W : Set H) ∧
      ∀ u ∈ W, ∀ v ∈ W, MemLp (fun g ↦ ⟪π g u, v⟫_ℂ) (ENNReal.ofReal p) μ) := by rfl

omit [TopologicalSpace G] in
theorem isLpRepresentation_iff (μ : Measure G) (p : ℝ) (π : ContRepresentation ℂ G H) :
    π.IsLpRepresentation μ p ↔ ∃ W : Submodule ℂ H, Dense (W : Set H) ∧
      ∀ u ∈ W, ∀ v ∈ W, MemLp (fun g ↦ ⟪π g u, v⟫_ℂ) (ENNReal.ofReal p) μ := Iff.rfl

omit [TopologicalSpace G] in
/-- **Almost-$L^p$ representation** ($\widehat{G}_p$ integrability condition): $\pi$ is an
$L^{p+\varepsilon}$ representation with respect to $\mu$ for every $\varepsilon > 0$. -/
def IsAlmostLpRepresentation (μ : Measure G) (p : ℝ) (π : ContRepresentation ℂ G H) : Prop :=
  ∀ ε : ℝ, 0 < ε → π.IsLpRepresentation μ (p + ε)

omit [TopologicalSpace G] in
lemma isAlmostLpRepresentation_def (μ : Measure G) (p : ℝ) (π : ContRepresentation ℂ G H) :
    π.IsAlmostLpRepresentation μ p = ∀ ε : ℝ, 0 < ε → π.IsLpRepresentation μ (p + ε) := by rfl

omit [TopologicalSpace G] in
theorem isAlmostLpRepresentation_iff (μ : Measure G) (p : ℝ) (π : ContRepresentation ℂ G H) :
    π.IsAlmostLpRepresentation μ p ↔ ∀ ε : ℝ, 0 < ε → π.IsLpRepresentation μ (p + ε) := Iff.rfl

omit [TopologicalSpace G] in
/-- **Exponent Monotonicity for Unitary $L^p$ Representations**: since matrix coefficients of a
unitary representation are uniformly bounded, $0 < p \le q$ implies
`π.IsLpRepresentation μ p → π.IsLpRepresentation μ q`. -/
theorem IsLpRepresentation.mono {μ : Measure G} {p q : ℝ} {π : ContRepresentation ℂ G H}
    (h : π.IsLpRepresentation μ p) (hπ : π.IsUnitary) (hp : 0 < p) (hpq : p ≤ q) :
    π.IsLpRepresentation μ q := by
  obtain ⟨W, hW_dense, hW_lp⟩ := h
  refine ⟨W, hW_dense, fun u hu v hv ↦ ?_⟩
  have hmem := hW_lp u hu v hv
  have hq : 0 < q := hp.trans_le hpq
  by_cases huv : ‖u‖ * ‖v‖ = 0
  · have hzero : (fun g ↦ ⟪π g u, v⟫_ℂ) = 0 := by
      ext g
      exact norm_eq_zero.mp <| le_antisymm
        ((norm_inner_le_norm _ _).trans_eq (by rw [hπ.norm_map, huv])) (norm_nonneg _)
    rw [hzero]; exact MemLp.zero
  · have hc_pos : 0 < ‖u‖ * ‖v‖ := lt_of_le_of_ne (by positivity) (Ne.symm huv)
    let c : ℂ := ((‖u‖ * ‖v‖ : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    let f : G → ℂ := fun g ↦ c⁻¹ * ⟪π g u, v⟫_ℂ
    have hf_meas : AEStronglyMeasurable f μ := (hmem.const_mul c⁻¹).aestronglyMeasurable
    have hf_lt : eLpNorm f (ENNReal.ofReal p) μ < ⊤ := memLp_iff.mp (hmem.const_mul c⁻¹)
    have hf_le_one : ∀ g : G, ‖f g‖ₑ ≤ 1 := fun g ↦ by
      have hnorm : ‖f g‖ ≤ ‖(1 : ℂ)‖ := by
        rw [norm_one, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        exact (inv_mul_le_iff₀ hc_pos).mpr
          ((norm_inner_le_norm _ _).trans_eq (by rw [hπ.norm_map, mul_one]))
      simpa [eNorm_one] using eNorm_le_iff_norm_le.mpr hnorm
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
    have hp_int_lt : ∫⁻ g, ‖f g‖ₑ ^ p ∂μ < ⊤ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf_meas,
        ENNReal.toReal_ofReal hp.le, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp)] at hf_lt
      exact hf_lt
    have hq_int_lt : ∫⁻ g, ‖f g‖ₑ ^ q ∂μ < ⊤ :=
      (lintegral_mono fun g ↦ ENNReal.rpow_le_rpow_of_exponent_ge (hf_le_one g) hpq).trans_lt
        hp_int_lt
    have hf_q : MemLp f (ENNReal.ofReal q) μ := by
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hf_meas,
        ENNReal.toReal_ofReal hq.le, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq)]
      exact hq_int_lt
    have hrec : (fun g ↦ ⟪π g u, v⟫_ℂ) = fun g ↦ c * f g := by
      ext g; exact (mul_inv_cancel_left₀ hc_ne _).symm
    rw [hrec]; exact hf_q.const_mul c

omit [TopologicalSpace G] in
/-- Every unitary $L^p$ representation with $p > 0$ is an almost-$L^p$ representation. -/
theorem IsLpRepresentation.isAlmostLpRepresentation {μ : Measure G} {p : ℝ}
    {π : ContRepresentation ℂ G H} (h : π.IsLpRepresentation μ p) (hπ : π.IsUnitary)
    (hp : 0 < p) : π.IsAlmostLpRepresentation μ p :=
  fun ε hε ↦ h.mono hπ hp (by linarith)

omit [TopologicalSpace G] in
/-- Monotonicity of $\widehat{G}_p$ in the integrability parameter: $p \le q$ implies
`π.IsAlmostLpRepresentation μ p → π.IsAlmostLpRepresentation μ q`. -/
theorem IsAlmostLpRepresentation.mono {μ : Measure G} {p q : ℝ} {π : ContRepresentation ℂ G H}
    (h : π.IsAlmostLpRepresentation μ p) (hpq : p ≤ q) : π.IsAlmostLpRepresentation μ q :=
  fun ε hε ↦ by
    simpa [show p + ((q - p) + ε) = q + ε by ring] using h ((q - p) + ε) (by linarith)

/-- **Tensor Permanence of $L^p$ Representations**: if $\pi$ is an $L^p$ representation and $\rho$
is a strongly continuous unitary representation on a space with Borel-measurable open sets, then
$\pi \mathbin{\widehat{\otimes}} \rho$ is an $L^p$ representation. -/
theorem IsLpRepresentation.hilbertTensor [OpensMeasurableSpace G] {μ : Measure G} {p : ℝ}
    {π : ContRepresentation ℂ G E} {ρ : ContRepresentation ℂ G F}
    (hπ_lp : π.IsLpRepresentation μ p) (hρ : ρ.IsUnitary) (hcρ : ρ.IsStronglyContinuous) :
    (π.hilbertTensor ρ).IsLpRepresentation μ p := by
  obtain ⟨W, hW_dense, hW_lp⟩ := hπ_lp
  let S : Set (HilbertTensor ℂ E F) := {z | ∃ u ∈ W, ∃ y : F, z = HilbertTensor.tmul ℂ u y}
  let W_ten : Submodule ℂ (HilbertTensor ℂ E F) := Submodule.span ℂ S
  have hdense : Dense (W_ten : Set (HilbertTensor ℂ E F)) := by
    have hsub : (Submodule.span ℂ
        {z : HilbertTensor ℂ E F | ∃ (x : E) (y : F), HilbertTensor.tmul ℂ x y = z} :
          Set (HilbertTensor ℂ E F)) ⊆ closure (W_ten : Set (HilbertTensor ℂ E F)) := by
      rw [← W_ten.topologicalClosure_coe]
      refine SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_)
      rintro _ ⟨x, y, rfl⟩
      change HilbertTensor.tmul ℂ x y ∈ (W_ten.topologicalClosure : Set (HilbertTensor ℂ E F))
      rw [W_ten.topologicalClosure_coe, Metric.mem_closure_iff]
      intro ε hε
      have hy_pos : 0 < ‖y‖ + 1 := by positivity
      obtain ⟨u, huW, hxu⟩ := Metric.mem_closure_iff.mp (hW_dense x) (ε / (‖y‖ + 1))
        (div_pos hε hy_pos)
      refine ⟨HilbertTensor.tmul ℂ u y, Submodule.subset_span ⟨u, huW, y, rfl⟩, ?_⟩
      have hsub_t : HilbertTensor.tmul ℂ x y - HilbertTensor.tmul ℂ u y =
          HilbertTensor.tmul ℂ (x - u) y := by
        simp only [sub_eq_add_neg, HilbertTensor.add_tmul, HilbertTensor.neg_tmul]
      rw [dist_eq_norm, hsub_t, HilbertTensor.norm_tmul]
      rw [dist_eq_norm] at hxu
      calc ‖x - u‖ * ‖y‖ ≤ ‖x - u‖ * (‖y‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (‖y‖ + 1)) * (‖y‖ + 1) := mul_lt_mul_of_pos_right hxu hy_pos
        _ = ε := div_mul_cancel₀ ε hy_pos.ne'
    intro x
    have hx := (HilbertTensor.dense_span_tmul (𝕜 := ℂ) (E := E) (F := F)).mono hsub x
    rwa [closure_closure] at hx
  refine ⟨W_ten, hdense, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hHolder : ENNReal.HolderTriple ∞ (ENNReal.ofReal p) (ENNReal.ofReal p) := ⟨by simp⟩
  have hgen : ∀ u₁ ∈ W, ∀ (y₁ : F), ∀ u₂ ∈ W, ∀ (y₂ : F),
      MemLp (fun g ↦ ⟪(π.hilbertTensor ρ) g (HilbertTensor.tmul ℂ u₁ y₁),
        HilbertTensor.tmul ℂ u₂ y₂⟫_ℂ) (ENNReal.ofReal p) μ := fun u₁ hu₁ y₁ u₂ hu₂ y₂ ↦ by
    have hcont : Continuous (fun g : G ↦ ⟪ρ g y₁, y₂⟫_ℂ) :=
      Continuous.inner ((isStronglyContinuous_iff ρ).mp hcρ y₁) continuous_const
    have htop : MemLp (fun g : G ↦ ⟪ρ g y₁, y₂⟫_ℂ) ∞ μ :=
      memLp_top_of_bound hcont.measurable.aestronglyMeasurable (‖y₁‖ * ‖y₂‖)
        (.of_forall fun g ↦ (norm_inner_le_norm _ _).trans_eq (by rw [hρ.norm_map]))
    have hmul : MemLp (fun g : G ↦ ⟪ρ g y₁, y₂⟫_ℂ * ⟪π g u₁, u₂⟫_ℂ) (ENNReal.ofReal p) μ :=
      htop.mul (hW_lp u₁ hu₁ u₂ hu₂)
    have heq : (fun g ↦ ⟪(π.hilbertTensor ρ) g (HilbertTensor.tmul ℂ u₁ y₁),
        HilbertTensor.tmul ℂ u₂ y₂⟫_ℂ) = fun g ↦ ⟪ρ g y₁, y₂⟫_ℂ * ⟪π g u₁, u₂⟫_ℂ := by
      ext g; rw [hilbertTensor_tmul, HilbertTensor.inner_tmul, mul_comm]
    rwa [heq]
  have hright : ∀ u₁ ∈ W, ∀ (y₁ : F),
      MemLp (fun g ↦ ⟪(π.hilbertTensor ρ) g (HilbertTensor.tmul ℂ u₁ y₁), z₂⟫_ℂ)
        (ENNReal.ofReal p) μ := fun u₁ hu₁ y₁ ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz₂
    · rintro _ ⟨u₂, hu₂, y₂, rfl⟩; exact hgen u₁ hu₁ y₁ u₂ hu₂ y₂
    · simp only [inner_zero_right]; exact MemLp.zero
    · intro a b _ _ ha hb; simp only [inner_add_right]; exact ha.add hb
    · intro c a _ ha; simp only [inner_smul_right]; exact ha.const_mul c
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz₁
  · rintro _ ⟨u₁, hu₁, y₁, rfl⟩; exact hright u₁ hu₁ y₁
  · simp only [map_zero, inner_zero_left]; exact MemLp.zero
  · intro a b _ _ ha hb; simp only [map_add, inner_add_left]; exact ha.add hb
  · intro c a _ ha; simp only [map_smul, inner_smul_left]; exact ha.const_mul (starRingEnd ℂ c)

/-- Tensor permanence for almost-$L^p$ representations ($\widehat{G}_p$). -/
theorem IsAlmostLpRepresentation.hilbertTensor [OpensMeasurableSpace G] {μ : Measure G} {p : ℝ}
    {π : ContRepresentation ℂ G E} {ρ : ContRepresentation ℂ G F}
    (hπ_lp : π.IsAlmostLpRepresentation μ p) (hρ : ρ.IsUnitary) (hcρ : ρ.IsStronglyContinuous) :
    (π.hilbertTensor ρ).IsAlmostLpRepresentation μ p :=
  fun ε hε ↦ (hπ_lp ε hε).hilbertTensor hρ hcρ

/-- On any group with a finite measure $\mu$, every strongly continuous unitary representation is
an $L^p$ representation for every $p \in \mathbb{R}$ (for $p \le 0$, `ENNReal.ofReal p = 0` and
`MemLp` reduces to `AEStronglyMeasurable`). -/
theorem isLpRepresentation_of_isFiniteMeasure [OpensMeasurableSpace G] (μ : Measure G)
    [IsFiniteMeasure μ] (p : ℝ) {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) (hcπ : π.IsStronglyContinuous) : π.IsLpRepresentation μ p := by
  refine ⟨⊤, dense_univ, fun u _ v _ ↦ ?_⟩
  have hcont : Continuous (fun g : G ↦ ⟪π g u, v⟫_ℂ) :=
    Continuous.inner ((isStronglyContinuous_iff π).mp hcπ u) continuous_const
  exact (memLp_top_of_bound hcont.measurable.aestronglyMeasurable (‖u‖ * ‖v‖)
    (.of_forall fun g ↦ (norm_inner_le_norm _ _).trans_eq (by rw [hπ.norm_map]))).mono_exponent
      le_top

omit [TopologicalSpace G] in
/-- On any infinite-measure space ($\mu(G) = \infty$), the trivial representation on a nontrivial
Hilbert space `H` is not an $L^p$ representation for any $p > 0$. -/
theorem not_isLpRepresentation_trivial_of_measure_univ_eq_top [Nontrivial H] (μ : Measure G)
    (hμ : μ Set.univ = ⊤) {p : ℝ} (hp : 0 < p) :
    ¬ (ContRepresentation.trivial ℂ G H).IsLpRepresentation μ p := by
  rintro ⟨W, hW_dense, hW_lp⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  obtain ⟨u, hu_ne, huW⟩ := hW_dense.inter_open_nonempty {x : H | x ≠ 0} isOpen_ne ⟨x₀, hx₀⟩
  have hmem : MemLp (fun _ : G ↦ ⟪u, u⟫_ℂ) (ENNReal.ofReal p) μ := by
    simpa using hW_lp u huW u huW
  rw [memLp_const_iff (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top] at hmem
  rcases hmem with hu0 | hfin
  · exact hu_ne (inner_self_eq_zero.mp hu0)
  · rw [hμ] at hfin; exact lt_irrefl ⊤ hfin

/-- On any non-compact locally compact group equipped with a left-invariant measure positive on open
sets, the trivial representation on a nontrivial Hilbert space is not an $L^p$ representation for
any $p > 0$. -/
theorem not_isLpRepresentation_trivial_of_not_compactSpace [IsTopologicalGroup G]
    [WeaklyLocallyCompactSpace G] [BorelSpace G] [Nontrivial H] (μ : Measure G)
    [μ.IsMulLeftInvariant] [Measure.IsOpenPosMeasure μ] (hnc : ¬ CompactSpace G) {p : ℝ}
    (hp : 0 < p) : ¬ (ContRepresentation.trivial ℂ G H).IsLpRepresentation μ p := by
  have : NoncompactSpace G := not_compactSpace_iff.mp hnc
  exact not_isLpRepresentation_trivial_of_measure_univ_eq_top μ
    (measure_univ_of_isMulLeftInvariant μ) hp

/-- On any non-compact locally compact group equipped with a left-invariant measure positive on open
sets, the trivial representation on a nontrivial Hilbert space never lies in $\widehat{G}_p$
(`IsAlmostLpRepresentation μ p`). -/
theorem not_isAlmostLpRepresentation_trivial_of_not_compactSpace [IsTopologicalGroup G]
    [WeaklyLocallyCompactSpace G] [BorelSpace G] [Nontrivial H] (μ : Measure G)
    [μ.IsMulLeftInvariant] [Measure.IsOpenPosMeasure μ] (hnc : ¬ CompactSpace G) (p : ℝ) :
    ¬ (ContRepresentation.trivial ℂ G H).IsAlmostLpRepresentation μ p := by
  intro halm
  let ε : ℝ := max 1 (1 - p)
  have hε : 0 < ε := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpε : 0 < p + ε := by
    have hle : 1 - p ≤ ε := le_max_right _ _
    linarith
  exact not_isLpRepresentation_trivial_of_not_compactSpace μ hnc hpε (halm ε hε)

end LpRepresentations

end ContRepresentation

/-! ### Kunze–Stein convolution groups -/

namespace TopologicalGroup

section KunzeStein

/-- **Kunze–Stein group** ($L^p(G) * L^2(G) \subseteq L^2(G)$ for all $1 \le p < 2$): for every
$p \in [1, 2)$, there exists a constant $C \ge 0$ bounding the left regular integrated operator norm
$\|\lambda(f)\|_{\mathcal{B}(L^2(G))}$ by $C \cdot (\int_G \|f(g)\|^p \, d\mu(g))^{p^{-1}}$ across
all $f \in C_c(G, \mathbb{C})$. -/
def IsKunzeSteinGroup {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsHaarMeasure]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] : Prop :=
  ∀ p : ℝ, 1 ≤ p → p < 2 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : C_c(G, ℂ),
      ‖ContRepresentation.integratedOp (μ.isUnitary_leftRegular (𝕜 := ℂ) (E := ℂ))
          ((ContRepresentation.isStronglyContinuous_iff _).mpr
            (μ.continuous_leftRegular_apply 2 ENNReal.ofNat_ne_top)) μ f‖ ≤
        C * (∫ g, ‖f g‖ ^ p ∂μ) ^ p⁻¹

lemma isKunzeSteinGroup_def {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsHaarMeasure]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] :
    IsKunzeSteinGroup μ = (∀ p : ℝ, 1 ≤ p → p < 2 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : C_c(G, ℂ),
        ‖ContRepresentation.integratedOp (μ.isUnitary_leftRegular (𝕜 := ℂ) (E := ℂ))
            ((ContRepresentation.isStronglyContinuous_iff _).mpr
              (μ.continuous_leftRegular_apply 2 ENNReal.ofNat_ne_top)) μ f‖ ≤
          C * (∫ g, ‖f g‖ ^ p ∂μ) ^ p⁻¹) := by rfl

theorem isKunzeSteinGroup_iff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsHaarMeasure]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] :
    IsKunzeSteinGroup μ ↔ ∀ p : ℝ, 1 ≤ p → p < 2 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : C_c(G, ℂ),
        ‖ContRepresentation.integratedOp (μ.isUnitary_leftRegular (𝕜 := ℂ) (E := ℂ))
            ((ContRepresentation.isStronglyContinuous_iff _).mpr
              (μ.continuous_leftRegular_apply 2 ENNReal.ofNat_ne_top)) μ f‖ ≤
          C * (∫ g, ‖f g‖ ^ p ∂μ) ^ p⁻¹ := Iff.rfl

/-- Every compact topological group $G$ equipped with a left Haar measure is a Kunze–Stein group
(by Hölder's inequality $L^p(G) \hookrightarrow L^1(G)$ on finite measure spaces). -/
theorem isKunzeSteinGroup_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] : IsKunzeSteinGroup μ := by
  have : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  rw [isKunzeSteinGroup_iff]
  intro p hp1 _
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  refine ⟨(μ.real Set.univ) ^ (1 - p⁻¹), by positivity, fun f ↦ ?_⟩
  have hf_cont : Continuous (f : G → ℂ) := map_continuous f
  have hf_lp : MemLp (f : G → ℂ) (ENNReal.ofReal p) μ :=
    f.hasCompactSupport.memLp_of_bound hf_cont.aestronglyMeasurable
      (⨆ g, ‖f g‖) <| .of_forall fun g ↦ by
        obtain ⟨M, hM⟩ := (isCompact_range hf_cont.norm).bddAbove
        exact le_ciSup ⟨M, hM⟩ g
  have h1_le_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp1
  have hl1_le :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) h1_le_p hf_lp.aestronglyMeasurable
  rw [ENNReal.toReal_one, div_one, one_div] at hl1_le
  have hl1_eq : (eLpNorm (f : G → ℂ) 1 μ).toReal = ∫ g, ‖f g‖ ∂μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf_lp.aestronglyMeasurable]
    exact (integral_norm_eq_lintegral_eNorm hf_lp.aestronglyMeasurable).symm
  have hlp_eq : (eLpNorm (f : G → ℂ) (ENNReal.ofReal p) μ).toReal =
      (∫ g, ‖f g‖ ^ p ∂μ) ^ p⁻¹ := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top hf_lp,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hp_pos.le]
  have hfin_rhs : eLpNorm (f : G → ℂ) (ENNReal.ofReal p) μ *
      μ Set.univ ^ (1 - (ENNReal.ofReal p).toReal⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (memLp_iff.mp hf_lp).ne
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀
        (by rw [ENNReal.toReal_ofReal hp_pos.le]; exact hp1))) (measure_ne_top μ Set.univ))
  have hreal_le :=
    (ENNReal.toReal_le_toReal (memLp_iff.mp (hf_lp.mono_exponent h1_le_p)).ne hfin_rhs).mpr hl1_le
  rw [hl1_eq, ENNReal.toReal_mul, hlp_eq, ENNReal.toReal_ofReal hp_pos.le,
    ← ENNReal.toReal_rpow, ← Measure.real_def] at hreal_le
  exact (ContRepresentation.norm_integratedOp_le _ _ μ f).trans
    (hreal_le.trans_eq (mul_comm _ _))

private lemma measure_singleton_eq_haar {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (x : G) : μ ({x} : Set G) = μ ({1} : Set G) := by
  have hpre : (fun y : G ↦ x⁻¹ * y) ⁻¹' ({1} : Set G) = ({x} : Set G) := by
    ext y; simp [eq_comm]
  have hmap := congrArg (fun ν : Measure G ↦ ν ({1} : Set G)) (map_mul_left_eq_self μ x⁻¹)
  rw [Measure.map_apply continuous_of_discreteTopology.measurable
    (isOpen_discrete _).measurableSet, hpre] at hmap
  exact hmap

private lemma measure_finset_eq_card_mul {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (S : Finset G) :
    μ (S : Set G) = S.card * μ ({1} : Set G) ∧
      μ.real (S : Set G) = S.card * μ.real ({1} : Set G) := by
  classical
  have hμ : μ (S : Set G) = S.card * μ ({1} : Set G) := by
    refine Finset.induction_on S (by simp) fun x s hxs ih ↦ ?_
    rw [Finset.coe_insert, Set.insert_eq,
      measure_union (Set.disjoint_singleton_left.mpr (by simpa using hxs))
        (isOpen_discrete _).measurableSet,
      measure_singleton_eq_haar μ x, ih, Finset.card_insert_of_notMem hxs,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
  refine ⟨hμ, ?_⟩
  rw [Measure.real_def, hμ, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Measure.real_def]

private lemma integral_eq_sum_of_support_subset_finset {G E : Type*} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (S : Finset G) (φ : G → E) (hφ : ∀ g ∉ S, φ g = 0) :
    ∫ g, φ g ∂μ = ∑ g ∈ S, μ.real ({1} : Set G) • φ g := by
  classical
  have hdecomp : φ = fun x ↦ ∑ g ∈ S, ({g} : Set G).indicator (fun _ ↦ φ g) x := by
    ext x
    simp only [Set.indicator_apply, Set.mem_singleton_iff]
    rw [Finset.sum_ite_eq S x]
    split_ifs with hx
    · rfl
    · exact hφ x hx
  have hint_sum : ∀ T : Finset G,
      Integrable (fun x ↦ ∑ g ∈ T, ({g} : Set G).indicator (fun _ ↦ φ g) x) μ ∧
      (∫ x, (∑ g ∈ T, ({g} : Set G).indicator (fun _ ↦ φ g) x) ∂μ) =
        ∑ g ∈ T, μ.real ({1} : Set G) • φ g := fun T ↦ by
    refine Finset.induction_on T (by simp) fun a t hat ih ↦ ?_
    have ha : Integrable (({a} : Set G).indicator (fun _ ↦ φ a)) μ :=
      (integrable_indicator_iff (isOpen_discrete ({a} : Set G)).measurableSet).mpr
        (integrableOn_const (hs := isCompact_singleton.measure_lt_top.ne))
    simp_rw [Finset.sum_insert hat]
    refine ⟨ha.add ih.1, ?_⟩
    rw [integral_add ha ih.1, ih.2,
      integral_indicator_const (φ a) (isOpen_discrete ({a} : Set G)).measurableSet,
      Measure.real_def, measure_singleton_eq_haar μ a, ← Measure.real_def]
  conv_lhs => rw [hdecomp]
  exact (hint_sum S).2

/-- No discrete group $G$ containing an element $g_0$ of infinite order
(`Function.Injective (fun n : ℤ ↦ g₀ ^ n)`, e.g. `Multiplicative ℤ`) is a Kunze–Stein group with
respect to its Haar/counting measure. -/
theorem not_isKunzeSteinGroup_of_infinite_order {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    {g₀ : G} (hg₀ : Function.Injective (fun n : ℤ ↦ g₀ ^ n)) : ¬ IsKunzeSteinGroup μ := by
  classical
  intro hKS
  obtain ⟨C, hC_nn, hC⟩ := (isKunzeSteinGroup_iff μ).mp hKS (3 / 2) (by norm_num) (by norm_num)
  let c₀ : ℝ := μ.real ({1} : Set G)
  have hc₀_pos : 0 < c₀ :=
    ENNReal.toReal_pos ((isOpen_discrete ({1} : Set G)).measure_pos μ ⟨1, rfl⟩).ne'
      isCompact_singleton.measure_lt_top.ne
  let N : ℕ := Nat.ceil (8 * C ^ 3 / c₀) + 1
  have hNc₀_pos : 0 < (N : ℝ) * c₀ := by positivity
  have hinj_nat : Function.Injective (fun k : ℕ ↦ g₀ ^ (k : ℤ)) :=
    hg₀.comp Nat.cast_injective
  let S₀ : Finset G := (Finset.range N).image (fun k : ℕ ↦ g₀ ^ (k : ℤ))
  let S₁ : Finset G := (Finset.range (2 * N)).image (fun k : ℕ ↦ g₀ ^ (k : ℤ))
  let S₂ : Finset G := (Finset.Ico N (2 * N)).image (fun k : ℕ ↦ g₀ ^ (k : ℤ))
  have hcard₀ : S₀.card = N := by
    rw [Finset.card_image_of_injective _ hinj_nat, Finset.card_range]
  have hcard₁ : S₁.card = 2 * N := by
    rw [Finset.card_image_of_injective _ hinj_nat, Finset.card_range]
  have hcard₂ : S₂.card = N := by
    rw [Finset.card_image_of_injective _ hinj_nat, Nat.card_Ico, two_mul, Nat.add_sub_cancel_left]
  let f₀ : C(G, ℂ) := ⟨(S₀ : Set G).indicator (fun _ ↦ (1 : ℂ)), continuous_of_discreteTopology⟩
  let f : C_c(G, ℂ) :=
    ⟨f₀, HasCompactSupport.of_support_subset_isCompact S₀.finite_toSet.isCompact fun x hx ↦ by
      by_contra hxS
      exact hx (by simp [f₀, Set.indicator_of_notMem hxS])⟩
  have hf_apply : ∀ g : G, f g = (S₀ : Set G).indicator (fun _ ↦ (1 : ℂ)) g := fun g ↦ by
    simp [f, f₀]
  have hf_lp : (∫ g, ‖f g‖ ^ (3 / 2 : ℝ) ∂μ) ^ ((3 / 2 : ℝ)⁻¹) = ((N : ℝ) * c₀) ^ (2 / 3 : ℝ) := by
    have hint_eq : ∫ g, ‖f g‖ ^ (3 / 2 : ℝ) ∂μ = (N : ℝ) * c₀ := by
      rw [integral_eq_sum_of_support_subset_finset μ S₀ _ fun g hg ↦ by
        rw [hf_apply g, Set.indicator_of_notMem (by simpa using hg),
          norm_zero, Real.zero_rpow (by norm_num)]]
      have hterm : ∀ g ∈ S₀, μ.real ({1} : Set G) • (‖f g‖ ^ (3 / 2 : ℝ)) = c₀ := fun g hg ↦ by
        rw [hf_apply g, Set.indicator_of_mem (Finset.mem_coe.mpr hg)]
        simp [c₀]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard₀, nsmul_eq_mul]
    rw [hint_eq]; norm_num
  let ξ : Lp ℂ 2 μ := indicatorConstLp 2 (isOpen_discrete (S₁ : Set G)).measurableSet
    S₁.finite_toSet.isCompact.measure_lt_top.ne (1 : ℂ)
  let η : Lp ℂ 2 μ := indicatorConstLp 2 (isOpen_discrete (S₂ : Set G)).measurableSet
    S₂.finite_toSet.isCompact.measure_lt_top.ne (1 : ℂ)
  have hξ_norm : ‖ξ‖ = (2 * ((N : ℝ) * c₀)) ^ (1 / 2 : ℝ) := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), (measure_finset_eq_card_mul μ S₁).2,
      hcard₁, norm_one, one_mul, ENNReal.toReal_ofNat]
    congr 1; push_cast; ring
  have hη_norm : ‖η‖ = ((N : ℝ) * c₀) ^ (1 / 2 : ℝ) := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), (measure_finset_eq_card_mul μ S₂).2,
      hcard₂, norm_one, one_mul, ENNReal.toReal_ofNat]
  have hprod_norm : ‖η‖ * ‖ξ‖ ≤ 2 * ((N : ℝ) * c₀) := by
    rw [hη_norm, hξ_norm, Real.mul_rpow zero_le_two hNc₀_pos.le]
    have hsq : ((N : ℝ) * c₀) ^ (1 / 2 : ℝ) * ((N : ℝ) * c₀) ^ (1 / 2 : ℝ) = (N : ℝ) * c₀ := by
      rw [← Real.rpow_add hNc₀_pos]; norm_num
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 2 : ℝ) ≤ 1)
    calc ((N : ℝ) * c₀) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) * c₀) ^ (1 / 2 : ℝ))
        = (2 : ℝ) ^ (1 / 2 : ℝ) *
            (((N : ℝ) * c₀) ^ (1 / 2 : ℝ) * ((N : ℝ) * c₀) ^ (1 / 2 : ℝ)) := by ring
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) * c₀) := by rw [hsq]
      _ ≤ 2 * ((N : ℝ) * c₀) := mul_le_mul_of_nonneg_right h2 hNc₀_pos.le
  let T := ContRepresentation.integratedOp (μ.isUnitary_leftRegular (𝕜 := ℂ) (E := ℂ))
    ((ContRepresentation.isStronglyContinuous_iff _).mpr
      (μ.continuous_leftRegular_apply 2 ENNReal.ofNat_ne_top)) μ f
  have hinner : ⟪η, T ξ⟫_ℂ = (((N : ℝ) * c₀) ^ 2 : ℝ) := by
    have hTξ : T ξ = ∑ g ∈ S₀, (c₀ : ℂ) • (μ.leftRegular ℂ ℂ 2 g ξ) := by
      rw [ContRepresentation.integratedOp_apply,
        integral_eq_sum_of_support_subset_finset μ S₀ _ fun g hg ↦ by
          rw [hf_apply g, Set.indicator_of_notMem (by simpa using hg)]; simp]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [hf_apply g, Set.indicator_of_mem (Finset.mem_coe.mpr hg), one_smul]
      exact (Complex.coe_smul c₀ _).symm
    rw [hTξ, inner_sum]
    have hterm : ∀ g ∈ S₀, ⟪η, (c₀ : ℂ) • (μ.leftRegular ℂ ℂ 2 g ξ)⟫_ℂ =
        ((c₀ * ((N : ℝ) * c₀) : ℝ) : ℂ) := fun g hg ↦ by
      obtain ⟨k, hk_mem, rfl⟩ := Finset.mem_image.mp hg
      have hk_lt : k < N := Finset.mem_range.mp hk_mem
      rw [inner_smul_right, L2.inner_def]
      have hξ_ae : (ξ : G → ℂ) =ᵐ[μ] (S₁ : Set G).indicator (fun _ ↦ (1 : ℂ)) :=
        indicatorConstLp_coeFn
      have hη_ae : (η : G → ℂ) =ᵐ[μ] (S₂ : Set G).indicator (fun _ ↦ (1 : ℂ)) :=
        indicatorConstLp_coeFn
      have hae : (fun x ↦ ⟪η x, (μ.leftRegular ℂ ℂ 2 (g₀ ^ (k : ℤ)) ξ) x⟫_ℂ) =ᵐ[μ]
          (S₂ : Set G).indicator (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [hη_ae, μ.coeFn_leftRegular (𝕜 := ℂ) 2 (g₀ ^ (k : ℤ)) ξ,
          (measurePreserving_mul_left μ (g₀ ^ (k : ℤ))⁻¹).quasiMeasurePreserving.ae_eq_comp
            hξ_ae] with x hx₁ hx₂ hx₃
        rw [hx₁, hx₂]; dsimp only [Function.comp_apply] at hx₃; rw [hx₃]
        by_cases hxS₂ : x ∈ (S₂ : Set G)
        · obtain ⟨m, hm_mem, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxS₂)
          obtain ⟨hm_ge, hm_lt⟩ := Finset.mem_Ico.mp hm_mem
          have hsub_mem : (g₀ ^ (k : ℤ))⁻¹ * g₀ ^ (m : ℤ) ∈ (S₁ : Set G) := by
            rw [← zpow_neg, ← zpow_add]
            have hcast : -(k : ℤ) + (m : ℤ) = ((m - k : ℕ) : ℤ) := by omega
            rw [hcast]
            exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
          rw [Set.indicator_of_mem hxS₂, Set.indicator_of_mem hsub_mem]
          simp
        · simp [Set.indicator_of_notMem hxS₂]
      rw [integral_congr_ae hae,
        integral_indicator_const (1 : ℂ) (isOpen_discrete (S₂ : Set G)).measurableSet,
        (measure_finset_eq_card_mul μ S₂).2, hcard₂, Complex.real_smul, mul_one]
      push_cast [c₀]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard₀, nsmul_eq_mul]
    push_cast; ring
  have hcs : ((N : ℝ) * c₀) ^ 2 ≤ ‖T‖ * (2 * ((N : ℝ) * c₀)) := by
    have h1 := (norm_inner_le_norm (𝕜 := ℂ) η (T ξ)).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm ξ) (norm_nonneg η))
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
    calc ((N : ℝ) * c₀) ^ 2 ≤ ‖η‖ * (‖T‖ * ‖ξ‖) := h1
      _ = ‖T‖ * (‖η‖ * ‖ξ‖) := by ring
      _ ≤ ‖T‖ * (2 * ((N : ℝ) * c₀)) := mul_le_mul_of_nonneg_left hprod_norm (norm_nonneg T)
  have hT_le : ‖T‖ ≤ C * ((N : ℝ) * c₀) ^ (2 / 3 : ℝ) := by
    have hb := hC f; rwa [hf_lp] at hb
  have hlin : (N : ℝ) * c₀ ≤ 2 * C * ((N : ℝ) * c₀) ^ (2 / 3 : ℝ) := by
    have h2 := hcs.trans (mul_le_mul_of_nonneg_right hT_le (by positivity))
    nlinarith
  have hcube : ((N : ℝ) * c₀) ^ 3 ≤ 8 * C ^ 3 * ((N : ℝ) * c₀) ^ 2 := by
    have h3 := pow_le_pow_left₀ hNc₀_pos.le hlin 3
    have hrp : (((N : ℝ) * c₀) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = ((N : ℝ) * c₀) ^ 2 := by
      rw [← Real.rpow_mul_natCast hNc₀_pos.le]; norm_num
    calc ((N : ℝ) * c₀) ^ 3 ≤ (2 * C * ((N : ℝ) * c₀) ^ (2 / 3 : ℝ)) ^ 3 := h3
      _ = 8 * C ^ 3 * (((N : ℝ) * c₀) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := by ring
      _ = 8 * C ^ 3 * ((N : ℝ) * c₀) ^ 2 := by rw [hrp]
  have hle_bound : (N : ℝ) * c₀ ≤ 8 * C ^ 3 := by nlinarith [sq_pos_of_pos hNc₀_pos]
  have hgt_bound : 8 * C ^ 3 < (N : ℝ) * c₀ := by
    have hceil : 8 * C ^ 3 / c₀ < (N : ℝ) := by
      dsimp [N]; push_cast; exact (Nat.le_ceil _).trans_lt (lt_add_one _)
    exact (div_lt_iff₀ hc₀_pos).mp hceil
  linarith

end KunzeStein

/-! ### Spectral gap absorption and Bekka's Lemma 4 product permanence -/

section SpectralGapAbsorption

universe u

/-- **Spectral gap absorption principle**: on the topological group `G`, having spectral gap from
the trivial representation ($1 \not\prec \pi$) is preserved under completed Hilbert tensor products
with arbitrary strongly continuous unitary representations $\rho$. -/
def HasSpectralGapAbsorption (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π : ContRepresentation ℂ G H₁) (ρ : ContRepresentation ℂ G H₂),
    π.IsUnitary → π.IsStronglyContinuous →
    ρ.IsUnitary → ρ.IsStronglyContinuous →
    π.HasSpectralGapFromTrivial → (π.hilbertTensor ρ).HasSpectralGapFromTrivial

lemma hasSpectralGapAbsorption_def (G : Type u) [Group G] [TopologicalSpace G] :
    HasSpectralGapAbsorption G =
      ∀ {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
        (π : ContRepresentation ℂ G H₁) (ρ : ContRepresentation ℂ G H₂),
        π.IsUnitary → π.IsStronglyContinuous →
        ρ.IsUnitary → ρ.IsStronglyContinuous →
        π.HasSpectralGapFromTrivial → (π.hilbertTensor ρ).HasSpectralGapFromTrivial := by rfl

theorem hasSpectralGapAbsorption_iff (G : Type u) [Group G] [TopologicalSpace G] :
    HasSpectralGapAbsorption G ↔
      ∀ {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
        [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
        (π : ContRepresentation ℂ G H₁) (ρ : ContRepresentation ℂ G H₂),
        π.IsUnitary → π.IsStronglyContinuous →
        ρ.IsUnitary → ρ.IsStronglyContinuous →
        π.HasSpectralGapFromTrivial → (π.hilbertTensor ρ).HasSpectralGapFromTrivial := Iff.rfl

/-- The discrete group `Multiplicative (ZMod 2)` fails `HasSpectralGapAbsorption` because its
nontrivial sign character satisfies $\chi \mathbin{\widehat{\otimes}} \chi \cong 1$. -/
theorem not_hasSpectralGapAbsorption_zmodTwo :
    ¬ @HasSpectralGapAbsorption (Multiplicative (ZMod 2)) _ ⊥ := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  intro habs
  have hc : ContRepresentation.zmodTwoSignRep.IsStronglyContinuous :=
    (ContRepresentation.isStronglyContinuous_iff _).mpr fun _ ↦ continuous_bot
  exact ContRepresentation.not_hasSpectralGapFromTrivial_zmodTwoSignRep_hilbertTensor
    ((hasSpectralGapAbsorption_iff _).mp habs
      ContRepresentation.zmodTwoSignRep ContRepresentation.zmodTwoSignRep
      ContRepresentation.isUnitary_zmodTwoSignRep hc
      ContRepresentation.isUnitary_zmodTwoSignRep hc
      ContRepresentation.hasSpectralGapFromTrivial_zmodTwoSignRep)

/-- Any subsingleton group satisfies `HasSpectralGapAbsorption`. -/
theorem hasSpectralGapAbsorption_of_subsingleton (G : Type u) [Group G] [TopologicalSpace G]
    [Subsingleton G] : HasSpectralGapAbsorption G := by
  rw [hasSpectralGapAbsorption_iff]
  intro H₁ H₂ _ _ _ _ _ _ π ρ hπ _ hρ _ hgap
  rw [ContRepresentation.hasSpectralGapFromTrivial_iff] at hgap ⊢
  have hH₁_zero : ∀ u : H₁, u = 0 := fun u ↦ by
    by_contra hu
    refine hgap (ContRepresentation.HasCompactAlmostInvariantVectors.weaklyContained_trivial
      ((ContRepresentation.hasCompactAlmostInvariantVectors_iff π).mpr
        fun K _ ε hε ↦ ⟨(‖u‖⁻¹ : ℂ) • u, norm_smul_inv_norm hu, fun g _ ↦ ?_⟩))
    rw [Subsingleton.elim g 1, map_one, one_apply_eq_self, sub_self, norm_zero]
    exact hε
  have hten_zero : ∀ z : HilbertTensor ℂ H₁ H₂, z = 0 := by
    have hspan : Submodule.span ℂ
        {z : HilbertTensor ℂ H₁ H₂ | ∃ (u : H₁) (y : H₂), HilbertTensor.tmul ℂ u y = z} = ⊥ := by
      refine Submodule.span_eq_bot.mpr ?_
      rintro _ ⟨u, y, rfl⟩
      rw [hH₁_zero u, HilbertTensor.zero_tmul]
    intro z
    have hz : z ∈ closure
        (Submodule.span ℂ
          {w : HilbertTensor ℂ H₁ H₂ | ∃ (u : H₁) (y : H₂), HilbertTensor.tmul ℂ u y = w} :
          Set (HilbertTensor ℂ H₁ H₂)) :=
      HilbertTensor.dense_span_tmul (𝕜 := ℂ) (E := H₁) (F := H₂) z
    rw [hspan] at hz
    simpa using hz
  intro hwc
  obtain ⟨_, v, hv1, -⟩ :=
    ContRepresentation.IsUnitary.exists_almostInvariant_of_weaklyContainedInFamily_trivial
      (fun _ : PUnit.{1} ↦ hπ.hilbertTensor hρ)
      ((ContRepresentation.weaklyContained_def _ _).mp hwc) ∅ zero_lt_one
  rw [hten_zero v, norm_zero] at hv1
  exact zero_ne_one hv1

private abbrev ScalarLineHilbert : Type u := lp (fun _ : ULift.{u} PUnit ↦ ℂ) 2

private instance instNontrivialScalarLineHilbert : Nontrivial ScalarLineHilbert.{u} :=
  ⟨0, lp.single 2 (ULift.up PUnit.unit) (1 : ℂ), fun h ↦ by
    have hval := congrArg (fun x : ScalarLineHilbert.{u} ↦ x (ULift.up PUnit.unit)) h
    simp only [lp.coeFn_zero, Pi.zero_apply, lp.single_apply_self] at hval
    exact zero_ne_one hval⟩

private lemma scalarLineHilbert_eq_single (x : ScalarLineHilbert.{u}) :
    x = x (ULift.up PUnit.unit) • lp.single 2 (ULift.up PUnit.unit) (1 : ℂ) := by
  ext ⟨⟨⟩⟩; simp

private lemma isIrreducibleUnitary_trivial_scalarLine (G : Type u) [Group G] :
    (ContRepresentation.trivial ℂ G ScalarLineHilbert.{u}).IsIrreducibleUnitary := by
  rw [ContRepresentation.isIrreducibleUnitary_iff]
  refine ⟨inferInstance, ContRepresentation.isUnitary_trivial, fun T _ ↦ ?_⟩
  let e₁ : ScalarLineHilbert.{u} := lp.single 2 (ULift.up PUnit.unit) (1 : ℂ)
  refine ⟨(T e₁) (ULift.up PUnit.unit), ContinuousLinearMap.ext fun x ↦ ?_⟩
  have hx := scalarLineHilbert_eq_single x
  have hTe₁ := scalarLineHilbert_eq_single (T e₁)
  calc T x = T (x (ULift.up PUnit.unit) • e₁) := congrArg T hx
    _ = x (ULift.up PUnit.unit) • T e₁ := map_smul T _ e₁
    _ = x (ULift.up PUnit.unit) • ((T e₁) (ULift.up PUnit.unit) • e₁) := by rw [← hTe₁]
    _ = (T e₁) (ULift.up PUnit.unit) • (x (ULift.up PUnit.unit) • e₁) := smul_comm _ _ _
    _ = ((T e₁) (ULift.up PUnit.unit) • ContinuousLinearMap.id ℂ ScalarLineHilbert.{u}) x := by
        rw [← hx]; rfl

private lemma weaklyContained_trivial_scalarLine_of_trivial {G : Type u} [Group G]
    [TopologicalSpace G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {τ : ContRepresentation ℂ G E} (h : (ContRepresentation.trivial ℂ G ℂ).WeaklyContained τ) :
    (ContRepresentation.trivial ℂ G ScalarLineHilbert.{u}).WeaklyContained τ := by
  let U : ScalarLineHilbert.{u} →ₗᵢ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ x (ULift.up PUnit.unit)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      norm_map' := fun x ↦ by
        have hx := congrArg norm (scalarLineHilbert_eq_single x)
        rw [norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one] at hx
        exact hx.symm }
  exact (ContRepresentation.WeaklyContained.of_isometry_intertwining U fun _ _ ↦ rfl).trans h

/-- **Spectral Gap Absorption from Closed-Ideal Filtrations**: if unitary representations of `G` are
weakly equivalent to their irreducible supports and every representation with spectral gap from `1`
has support inside some Fell-closed ideal `S` excluding nontrivial trivial representations, then
`HasSpectralGapAbsorption G` holds. -/
theorem hasSpectralGapAbsorption_of_closedIdeal_filtration {G : Type u} [Group G]
    [TopologicalSpace G]
    (hsupp_all : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (τ : ContRepresentation ℂ G H),
      τ.IsUnitary → τ.IsStronglyContinuous → τ.IsWeaklyContainedInSupport)
    (hideal : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : ContRepresentation ℂ G H),
      π.IsUnitary → π.IsStronglyContinuous → π.HasSpectralGapFromTrivial →
      ∃ S : ∀ {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
        ContRepresentation ℂ G K → Prop,
        ContRepresentation.IsClosedIdeal S ∧
          (∀ {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
            [Nontrivial K], ¬ S (ContRepresentation.trivial ℂ G K)) ∧
          ContRepresentation.SupportSubset S π) :
    HasSpectralGapAbsorption G := by
  rw [hasSpectralGapAbsorption_iff]
  intro H₁ H₂ _ _ _ _ _ _ π ρ hπ hcπ hρ hcρ hgap
  rw [ContRepresentation.hasSpectralGapFromTrivial_iff]
  intro hwc
  obtain ⟨S, hS, h1_not, hπS⟩ := hideal π hπ hcπ hgap
  have htenS := hS.mem_support_hilbertTensor hsupp_all hπ hρ
    (hsupp_all π hπ hcπ) (hsupp_all ρ hρ hcρ) hπS
  exact h1_not ((ContRepresentation.supportSubset_iff _ _).mp htenS
    (ContRepresentation.trivial ℂ G ScalarLineHilbert.{u})
    (isIrreducibleUnitary_trivial_scalarLine G)
    ContRepresentation.isStronglyContinuous_trivial
    (weaklyContained_trivial_scalarLine_of_trivial hwc))

/-- **Spectral Gap Absorption from $\widehat{G}_p$ Filtrations on Non-Compact Groups**: on a
non-compact locally compact group `G` equipped with a left Haar measure `μ`, if unitary
representations are weakly equivalent to their irreducible supports, each $\widehat{G}_p$
($p \ge 2$) is a Fell-closed ideal, and every representation with spectral gap from `1` has support
inside some $\widehat{G}_p$ ($p \ge 2$), then `HasSpectralGapAbsorption G` holds. -/
theorem hasSpectralGapAbsorption_of_almostLp_filtration {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hnc : ¬ CompactSpace G)
    (hsupp_all : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (τ : ContRepresentation ℂ G H),
      τ.IsUnitary → τ.IsStronglyContinuous → τ.IsWeaklyContainedInSupport)
    (hideal_lp : ∀ p : ℝ, 2 ≤ p → ContRepresentation.IsClosedIdeal (G := G)
      (fun {_} [_] [_] [_] σ ↦ σ.IsAlmostLpRepresentation μ p))
    (hfilt : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : ContRepresentation ℂ G H),
      π.IsUnitary → π.IsStronglyContinuous → π.HasSpectralGapFromTrivial →
      ∃ p : ℝ, 2 ≤ p ∧ ContRepresentation.SupportSubset
        (fun {_} [_] [_] [_] σ ↦ σ.IsAlmostLpRepresentation μ p) π) :
    HasSpectralGapAbsorption G :=
  hasSpectralGapAbsorption_of_closedIdeal_filtration hsupp_all fun π hπ hcπ hgap ↦ by
    obtain ⟨p, hp, hπp⟩ := hfilt π hπ hcπ hgap
    exact ⟨fun {_} [_] [_] [_] σ ↦ σ.IsAlmostLpRepresentation μ p, hideal_lp p hp,
      fun {_} [_] [_] [_] [_] ↦
        ContRepresentation.not_isAlmostLpRepresentation_trivial_of_not_compactSpace μ hnc p,
      hπp⟩

end SpectralGapAbsorption

end TopologicalGroup

/-! ### External tensor decomposition and Bekka's Lemma 4 on products -/

namespace ContRepresentation

section BekkaProduct

universe u

/-- A representation `τ` of $G_1 \times G_2$ is **weakly equivalent to an indexed family of
external Hilbert tensor products** $\tau_{1,i} \mathbin{\widehat{\boxtimes}} \tau_{2,i}$ of
strongly continuous unitary representations of $G_1$ and $G_2$ (automatically satisfied on Type I
factors via irreducible support decomposition). -/
def IsWeaklyEquivToExternalTensor {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁]
    [Group G₂] [TopologicalSpace G₂] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (τ : ContRepresentation ℂ (G₁ × G₂) E) : Prop :=
  ∃ (ι : Type u) (F₁ F₂ : ι → Type u)
    (_ : ∀ i, NormedAddCommGroup (F₁ i)) (_ : ∀ i, InnerProductSpace ℂ (F₁ i))
    (_ : ∀ i, CompleteSpace (F₁ i))
    (_ : ∀ i, NormedAddCommGroup (F₂ i)) (_ : ∀ i, InnerProductSpace ℂ (F₂ i))
    (_ : ∀ i, CompleteSpace (F₂ i))
    (τ₁ : ∀ i, ContRepresentation ℂ G₁ (F₁ i))
    (τ₂ : ∀ i, ContRepresentation ℂ G₂ (F₂ i)),
    (∀ i, (τ₁ i).IsUnitary ∧ (τ₁ i).IsStronglyContinuous ∧
      (τ₂ i).IsUnitary ∧ (τ₂ i).IsStronglyContinuous ∧
      ((τ₁ i).externalHilbertTensor (τ₂ i)).WeaklyContained τ) ∧
      τ.WeaklyContainedInFamily (fun i ↦ (τ₁ i).externalHilbertTensor (τ₂ i))

lemma isWeaklyEquivToExternalTensor_def {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁]
    [Group G₂] [TopologicalSpace G₂] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (τ : ContRepresentation ℂ (G₁ × G₂) E) :
    τ.IsWeaklyEquivToExternalTensor =
      ∃ (ι : Type u) (F₁ F₂ : ι → Type u)
        (_ : ∀ i, NormedAddCommGroup (F₁ i)) (_ : ∀ i, InnerProductSpace ℂ (F₁ i))
        (_ : ∀ i, CompleteSpace (F₁ i))
        (_ : ∀ i, NormedAddCommGroup (F₂ i)) (_ : ∀ i, InnerProductSpace ℂ (F₂ i))
        (_ : ∀ i, CompleteSpace (F₂ i))
        (τ₁ : ∀ i, ContRepresentation ℂ G₁ (F₁ i))
        (τ₂ : ∀ i, ContRepresentation ℂ G₂ (F₂ i)),
        (∀ i, (τ₁ i).IsUnitary ∧ (τ₁ i).IsStronglyContinuous ∧
          (τ₂ i).IsUnitary ∧ (τ₂ i).IsStronglyContinuous ∧
          ((τ₁ i).externalHilbertTensor (τ₂ i)).WeaklyContained τ) ∧
          τ.WeaklyContainedInFamily (fun i ↦ (τ₁ i).externalHilbertTensor (τ₂ i)) := by rfl

theorem isWeaklyEquivToExternalTensor_iff {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁]
    [Group G₂] [TopologicalSpace G₂] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (τ : ContRepresentation ℂ (G₁ × G₂) E) :
    τ.IsWeaklyEquivToExternalTensor ↔
      ∃ (ι : Type u) (F₁ F₂ : ι → Type u)
        (_ : ∀ i, NormedAddCommGroup (F₁ i)) (_ : ∀ i, InnerProductSpace ℂ (F₁ i))
        (_ : ∀ i, CompleteSpace (F₁ i))
        (_ : ∀ i, NormedAddCommGroup (F₂ i)) (_ : ∀ i, InnerProductSpace ℂ (F₂ i))
        (_ : ∀ i, CompleteSpace (F₂ i))
        (τ₁ : ∀ i, ContRepresentation ℂ G₁ (F₁ i))
        (τ₂ : ∀ i, ContRepresentation ℂ G₂ (F₂ i)),
        (∀ i, (τ₁ i).IsUnitary ∧ (τ₁ i).IsStronglyContinuous ∧
          (τ₂ i).IsUnitary ∧ (τ₂ i).IsStronglyContinuous ∧
          ((τ₁ i).externalHilbertTensor (τ₂ i)).WeaklyContained τ) ∧
          τ.WeaklyContainedInFamily (fun i ↦ (τ₁ i).externalHilbertTensor (τ₂ i)) := Iff.rfl

/-- Any external Hilbert tensor product of strongly continuous unitary representations satisfies
`IsWeaklyEquivToExternalTensor`. -/
theorem isWeaklyEquivToExternalTensor_externalHilbertTensor {G₁ G₂ F₁ F₂ : Type u}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    {π₁ : ContRepresentation ℂ G₁ F₁} {π₂ : ContRepresentation ℂ G₂ F₂}
    (hπ₁ : π₁.IsUnitary) (hcπ₁ : π₁.IsStronglyContinuous)
    (hπ₂ : π₂.IsUnitary) (hcπ₂ : π₂.IsStronglyContinuous) :
    (π₁.externalHilbertTensor π₂).IsWeaklyEquivToExternalTensor :=
  ⟨ULift.{u} PUnit, fun _ ↦ F₁, fun _ ↦ F₂, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun _ ↦ π₁, fun _ ↦ π₂,
    fun _ ↦ ⟨hπ₁, hcπ₁, hπ₂, hcπ₂, WeaklyContained.refl _⟩,
    weaklyContained_of_mem_family (fun _ : ULift.{u} PUnit ↦ π₁.externalHilbertTensor π₂)
      (ULift.up PUnit.unit)⟩

private abbrev TwoSpace (X₀ X₁ : Type u) : Bool → Type u
  | false => X₀
  | true => X₁

private instance instNormedTwoSpace (X₀ X₁ : Type u) [NormedAddCommGroup X₀]
    [NormedAddCommGroup X₁] : ∀ b : Bool, NormedAddCommGroup (TwoSpace X₀ X₁ b)
  | false => inferInstance
  | true => inferInstance

private instance instInnerTwoSpace (X₀ X₁ : Type u) [NormedAddCommGroup X₀] [InnerProductSpace ℂ X₀]
    [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁] :
    ∀ b : Bool, InnerProductSpace ℂ (TwoSpace X₀ X₁ b)
  | false => inferInstance
  | true => inferInstance

private instance instCompleteTwoSpace (X₀ X₁ : Type u) [NormedAddCommGroup X₀] [CompleteSpace X₀]
    [NormedAddCommGroup X₁] [CompleteSpace X₁] :
    ∀ b : Bool, CompleteSpace (TwoSpace X₀ X₁ b)
  | false => inferInstance
  | true => inferInstance

private def twoRep {G : Type*} [Monoid G] {X₀ X₁ : Type u}
    [NormedAddCommGroup X₀] [InnerProductSpace ℂ X₀]
    [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    (τ₀ : ContRepresentation ℂ G X₀) (τ₁ : ContRepresentation ℂ G X₁) :
    ∀ b : Bool, ContRepresentation ℂ G (TwoSpace X₀ X₁ b)
  | false => τ₀
  | true => τ₁

private lemma weaklyContained_restrict_of_continuous {𝕜 G H E₁ E₂ : Type*} [RCLike 𝕜]
    [Monoid G] [TopologicalSpace G] [Monoid H] [TopologicalSpace H]
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    {π : ContRepresentation 𝕜 G E₁} {σ : ContRepresentation 𝕜 G E₂}
    (h : π.WeaklyContained σ) (φ : H →* G) (hφ : Continuous φ) :
    (π.restrict φ).WeaklyContained (σ.restrict φ) := by
  rw [weaklyContained_iff] at h ⊢
  intro n u K hK ε hε
  obtain ⟨m, v, hv⟩ := h n u (φ '' K) (hK.image hφ) ε hε
  exact ⟨m, v, fun a b x hx ↦ hv a b (φ x) ⟨x, hx, rfl⟩⟩

private lemma trivial_hilbertTensor_weaklyContained {G E F : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {ρ : ContRepresentation ℂ G F} (hρ : ρ.IsUnitary) :
    ((ContRepresentation.trivial ℂ G E).hilbertTensor ρ).WeaklyContained ρ := by
  have hcomm : ((ContRepresentation.trivial ℂ G E).hilbertTensor ρ).IsUnitarilyEquiv
      (ρ.hilbertTensor (ContRepresentation.trivial ℂ G E)) :=
    (isUnitarilyEquiv_iff _ _).mpr ⟨HilbertTensor.commIsometry ℂ E F, fun g w ↦ DFunLike.congr_fun
      (HilbertTensor.hom_ext
        (f := (HilbertTensor.commIsometry ℂ E F).toLinearIsometry.toContinuousLinearMap ∘L
          ((ContRepresentation.trivial ℂ G E).hilbertTensor ρ) g)
        (g := (ρ.hilbertTensor (ContRepresentation.trivial ℂ G E)) g ∘L
          (HilbertTensor.commIsometry ℂ E F).toLinearIsometry.toContinuousLinearMap)
        fun x y ↦ by simp) w⟩
  exact hcomm.weaklyContained.trans (hilbertTensor_trivial_weaklyContained hρ)

/-- **Bekka's Lemma 4 (Product Permanence of Spectral Gap Absorption)**: if locally compact groups
$G_1, G_2$ satisfy `HasSpectralGapAbsorption`, and unitary representations $\pi, \sigma$ of
$G_1 \times G_2$ decompose weakly into external Hilbert tensor products, then
`π.HasSpectralGapFromTrivial` implies `(π.hilbertTensor σ).HasSpectralGapFromTrivial`. -/
theorem hasSpectralGapFromTrivial_hilbertTensor_of_prod {G₁ G₂ : Type u}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [LocallyCompactSpace G₂]
    (habs₁ : TopologicalGroup.HasSpectralGapAbsorption G₁)
    (habs₂ : TopologicalGroup.HasSpectralGapAbsorption G₂)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {π : ContRepresentation ℂ (G₁ × G₂) E₁} {σ : ContRepresentation ℂ (G₁ × G₂) E₂}
    (hπ : π.IsUnitary) (hσ : σ.IsUnitary)
    (hπ_ext : π.IsWeaklyEquivToExternalTensor) (hσ_ext : σ.IsWeaklyEquivToExternalTensor)
    (hgap : π.HasSpectralGapFromTrivial) :
    (π.hilbertTensor σ).HasSpectralGapFromTrivial := by
  classical
  obtain ⟨ι, F₁, F₂, _, _, _, _, _, _, π₁, π₂, hπ_fam, hπ_wc⟩ :=
    (isWeaklyEquivToExternalTensor_iff π).mp hπ_ext
  obtain ⟨κ, K₁_sp, K₂_sp, _, _, _, _, _, _, σ₁, σ₂, hσ_fam, hσ_wc⟩ :=
    (isWeaklyEquivToExternalTensor_iff σ).mp hσ_ext
  rw [hasSpectralGapFromTrivial_iff] at hgap ⊢
  intro hwc_triv
  have hex_rect : ∃ (C₁ : Set G₁) (C₂ : Set G₂) (δ₀ : ℝ),
      IsCompact C₁ ∧ IsCompact C₂ ∧ 0 < δ₀ ∧
      ∀ i : ι, (¬ ∃ u₁ : F₁ i, ‖u₁‖ = 1 ∧ ∀ g₁ ∈ C₁, ‖π₁ i g₁ u₁ - u₁‖ < δ₀) ∨
        (¬ ∃ u₂ : F₂ i, ‖u₂‖ = 1 ∧ ∀ g₂ ∈ C₂, ‖π₂ i g₂ u₂ - u₂‖ < δ₀) := by
    by_contra! hall
    refine hgap ?_
    have hfam_triv : (ContRepresentation.trivial ℂ (G₁ × G₂) ℂ).WeaklyContainedInFamily
        (fun i ↦ (π₁ i).externalHilbertTensor (π₂ i)) := by
      rw [weaklyContainedInFamily_trivial_iff]
      intro K hK ε hε
      obtain ⟨i, ⟨u₁, hu₁_norm, hu₁_disp⟩, ⟨u₂, hu₂_norm, hu₂_disp⟩⟩ :=
        hall (Prod.fst '' K) (Prod.snd '' K) (ε / 2)
          (hK.image continuous_fst) (hK.image continuous_snd) (half_pos hε)
      let z : HilbertTensor ℂ (F₁ i) (F₂ i) := HilbertTensor.tmul ℂ u₁ u₂
      have hz_norm : ‖z‖ = 1 := by simp [z, hu₁_norm, hu₂_norm]
      refine ⟨1, fun _ ↦ i, fun _ ↦ z, fun g hg ↦ ?_⟩
      have hzz : ⟪z, z⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hz_norm]
      have hdiff : (1 : ℂ) - ∑ _k : Fin 1,
          ⟪((π₁ i).externalHilbertTensor (π₂ i)) g z, z⟫_ℂ =
          ⟪z - ((π₁ i).externalHilbertTensor (π₂ i)) g z, z⟫_ℂ := by
        rw [Finset.univ_unique, Finset.sum_singleton, inner_sub_left, hzz]
      rw [hdiff]
      have hsplit : ((π₁ i).externalHilbertTensor (π₂ i)) g z - z =
          HilbertTensor.tmul ℂ (π₁ i g.1 u₁ - u₁) (π₂ i g.2 u₂) +
            HilbertTensor.tmul ℂ u₁ (π₂ i g.2 u₂ - u₂) := by
        simp only [z, externalHilbertTensor_tmul, sub_eq_add_neg, HilbertTensor.add_tmul,
          HilbertTensor.tmul_add, HilbertTensor.neg_tmul, HilbertTensor.tmul_neg]; abel
      have hdisp_z : ‖((π₁ i).externalHilbertTensor (π₂ i)) g z - z‖ < ε := by
        calc ‖((π₁ i).externalHilbertTensor (π₂ i)) g z - z‖
            ≤ ‖HilbertTensor.tmul ℂ (π₁ i g.1 u₁ - u₁) (π₂ i g.2 u₂)‖ +
                ‖HilbertTensor.tmul ℂ u₁ (π₂ i g.2 u₂ - u₂)‖ := by
              rw [hsplit]; exact norm_add_le _ _
          _ = ‖π₁ i g.1 u₁ - u₁‖ + ‖π₂ i g.2 u₂ - u₂‖ := by
              simp [HilbertTensor.norm_tmul, (hπ_fam i).2.2.1.norm_map, hu₁_norm, hu₂_norm]
          _ < ε / 2 + ε / 2 :=
              add_lt_add (hu₁_disp g.1 ⟨g, hg, rfl⟩) (hu₂_disp g.2 ⟨g, hg, rfl⟩)
          _ = ε := add_halves ε
      exact ((norm_inner_le_norm _ _).trans_eq (by rw [hz_norm, mul_one, norm_sub_rev])).trans_lt
        hdisp_z
    rw [weaklyContained_def]
    exact WeaklyContainedInFamily.trans hfam_triv fun i ↦
      (weaklyContained_def _ _).mp (hπ_fam i).2.2.2.2
  obtain ⟨C₁, C₂, δ₀, hC₁, hC₂, hδ₀, hpart⟩ := hex_rect
  let P : ι → Prop := fun i ↦ ¬ ∃ u₁ : F₁ i, ‖u₁‖ = 1 ∧ ∀ g₁ ∈ C₁, ‖π₁ i g₁ u₁ - u₁‖ < δ₀
  let S₁ := {i : ι // P i}
  let S₂ := {i : ι // ¬ P i}
  let fam₁ : ∀ p : ι × κ, ContRepresentation ℂ G₁ (HilbertTensor ℂ (F₁ p.1) (K₁_sp p.2)) :=
    fun p ↦ (π₁ p.1).hilbertTensor (σ₁ p.2)
  let fam₂ : ∀ p : ι × κ, ContRepresentation ℂ G₂ (HilbertTensor ℂ (F₂ p.1) (K₂_sp p.2)) :=
    fun p ↦ (π₂ p.1).hilbertTensor (σ₂ p.2)
  let repP₁ := ContRepresentation.hilbertSum (fun i : S₁ ↦ π₁ i.1) (fun i ↦ (hπ_fam i.1).1)
  let repS₁ := ContRepresentation.hilbertSum σ₁ (fun j ↦ (hσ_fam j).1)
  let repP₂ := ContRepresentation.hilbertSum (fun i : S₂ ↦ π₂ i.1) (fun i ↦ (hπ_fam i.1).2.2.1)
  let repS₂ := ContRepresentation.hilbertSum σ₂ (fun j ↦ (hσ_fam j).2.2.1)
  let M₁_rep := ContRepresentation.hilbertSum fam₁
    (fun p ↦ (hπ_fam p.1).1.hilbertTensor (hσ_fam p.2).1)
  let M₂_rep := ContRepresentation.hilbertSum fam₂
    (fun p ↦ (hπ_fam p.1).2.2.1.hilbertTensor (hσ_fam p.2).2.2.1)
  have huP₁ : repP₁.IsUnitary := isUnitary_hilbertSum _ _
  have hcP₁ : repP₁.IsStronglyContinuous :=
    IsStronglyContinuous.hilbertSum _ (fun i ↦ (hπ_fam i.1).2.1)
  have huS₁ : repS₁.IsUnitary := isUnitary_hilbertSum _ _
  have hcS₁ : repS₁.IsStronglyContinuous :=
    IsStronglyContinuous.hilbertSum _ (fun j ↦ (hσ_fam j).2.1)
  have huP₂ : repP₂.IsUnitary := isUnitary_hilbertSum _ _
  have hcP₂ : repP₂.IsStronglyContinuous :=
    IsStronglyContinuous.hilbertSum _ (fun i ↦ (hπ_fam i.1).2.2.2.1)
  have huS₂ : repS₂.IsUnitary := isUnitary_hilbertSum _ _
  have hcS₂ : repS₂.IsStronglyContinuous :=
    IsStronglyContinuous.hilbertSum _ (fun j ↦ (hσ_fam j).2.2.2.1)
  have huM₁ : M₁_rep.IsUnitary := isUnitary_hilbertSum _ _
  have hcM₁ : M₁_rep.IsStronglyContinuous :=
    IsStronglyContinuous.hilbertSum _ fun p ↦
      IsStronglyContinuous.hilbertTensor (hπ_fam p.1).1 (hσ_fam p.2).1
        (hπ_fam p.1).2.1 (hσ_fam p.2).2.1
  have huM₂ : M₂_rep.IsUnitary := isUnitary_hilbertSum _ _
  have hcM₂ : M₂_rep.IsStronglyContinuous :=
    IsStronglyContinuous.hilbertSum _ fun p ↦
      IsStronglyContinuous.hilbertTensor (hπ_fam p.1).2.2.1 (hσ_fam p.2).2.2.1
        (hπ_fam p.1).2.2.2.1 (hσ_fam p.2).2.2.2.1
  have hP₁_gap : repP₁.HasSpectralGapFromTrivial := by
    rw [hasSpectralGapFromTrivial_iff]; intro hwc₁
    obtain ⟨i, u₁, hu₁_norm, hu₁_disp⟩ :=
      IsUnitary.exists_compact_almostInvariant_of_weaklyContainedInFamily_trivial
        (fun i : S₁ ↦ (hπ_fam i.1).1) (fun i : S₁ ↦ (hπ_fam i.1).2.1)
        ((weaklyContained_hilbertSum_iff _ _ _).mp hwc₁) hC₁ hδ₀
    exact i.2 ⟨u₁, hu₁_norm, hu₁_disp⟩
  have hP₂_gap : repP₂.HasSpectralGapFromTrivial := by
    rw [hasSpectralGapFromTrivial_iff]; intro hwc₂
    obtain ⟨i, u₂, hu₂_norm, hu₂_disp⟩ :=
      IsUnitary.exists_compact_almostInvariant_of_weaklyContainedInFamily_trivial
        (fun i : S₂ ↦ (hπ_fam i.1).2.2.1) (fun i : S₂ ↦ (hπ_fam i.1).2.2.2.1)
        ((weaklyContained_hilbertSum_iff _ _ _).mp hwc₂) hC₂ hδ₀
    exact (hpart i.1).resolve_left i.2 ⟨u₂, hu₂_norm, hu₂_disp⟩
  have hgap₁ : (repP₁.hilbertTensor repS₁).HasSpectralGapFromTrivial :=
    (TopologicalGroup.hasSpectralGapAbsorption_iff G₁).mp habs₁
      repP₁ repS₁ huP₁ hcP₁ huS₁ hcS₁ hP₁_gap
  have hgap₂ : (repP₂.hilbertTensor repS₂).HasSpectralGapFromTrivial :=
    (TopologicalGroup.hasSpectralGapAbsorption_iff G₂).mp habs₂
      repP₂ repS₂ huP₂ hcP₂ huS₂ hcS₂ hP₂_gap
  let τ₀ := M₁_rep.externalHilbertTensor (repP₂.hilbertTensor repS₂)
  let τ₁ := (repP₁.hilbertTensor repS₁).externalHilbertTensor M₂_rep
  have hdom : (ContRepresentation.trivial ℂ (G₁ × G₂) ℂ).WeaklyContainedInFamily
      (twoRep τ₀ τ₁) := by
    refine WeaklyContainedInFamily.trans ((weaklyContained_def _ _).mp hwc_triv) fun _ ↦ ?_
    refine WeaklyContainedInFamily.trans
      (WeaklyContainedInFamily.hilbertTensor hπ hσ hπ_wc hσ_wc) fun p ↦ ?_
    have hexch : (((π₁ p.1).externalHilbertTensor (π₂ p.1)).hilbertTensor
        ((σ₁ p.2).externalHilbertTensor (σ₂ p.2))).WeaklyContained
        ((fam₁ p).externalHilbertTensor (fam₂ p)) :=
      (isUnitarilyEquiv_externalHilbertTensor_hilbertTensor _ _ _ _).weaklyContained
    refine WeaklyContainedInFamily.trans ((weaklyContained_def _ _).mp hexch) fun _ ↦ ?_
    by_cases hp : P p.1
    · have hw₁ : (fam₁ p).WeaklyContained (repP₁.hilbertTensor repS₁) :=
        WeaklyContained.hilbertTensor (hπ_fam p.1).1 (hσ_fam p.2).1
          ((weaklyContained_hilbertSum_iff _ (fun i : S₁ ↦ π₁ i.1) _).mpr
            (weaklyContained_of_mem_family (fun i : S₁ ↦ π₁ i.1) ⟨p.1, hp⟩))
          ((weaklyContained_hilbertSum_iff _ σ₁ _).mpr (weaklyContained_of_mem_family σ₁ p.2))
      have hw₂ : (fam₂ p).WeaklyContained M₂_rep :=
        (weaklyContained_hilbertSum_iff _ fam₂ _).mpr (weaklyContained_of_mem_family fam₂ p)
      have hw_ext := WeaklyContained.externalHilbertTensor
        ((hπ_fam p.1).1.hilbertTensor (hσ_fam p.2).1)
        ((hπ_fam p.1).2.2.1.hilbertTensor (hσ_fam p.2).2.2.1) hw₁ hw₂
      exact WeaklyContainedInFamily.trans ((weaklyContained_def _ _).mp hw_ext) fun _ ↦
        weaklyContained_of_mem_family (twoRep τ₀ τ₁) true
    · have hw₁ : (fam₁ p).WeaklyContained M₁_rep :=
        (weaklyContained_hilbertSum_iff _ fam₁ _).mpr (weaklyContained_of_mem_family fam₁ p)
      have hw₂ : (fam₂ p).WeaklyContained (repP₂.hilbertTensor repS₂) :=
        WeaklyContained.hilbertTensor (hπ_fam p.1).2.2.1 (hσ_fam p.2).2.2.1
          ((weaklyContained_hilbertSum_iff _ (fun i : S₂ ↦ π₂ i.1) _).mpr
            (weaklyContained_of_mem_family (fun i : S₂ ↦ π₂ i.1) ⟨p.1, hp⟩))
          ((weaklyContained_hilbertSum_iff _ σ₂ _).mpr (weaklyContained_of_mem_family σ₂ p.2))
      have hw_ext := WeaklyContained.externalHilbertTensor
        ((hπ_fam p.1).1.hilbertTensor (hσ_fam p.2).1)
        ((hπ_fam p.1).2.2.1.hilbertTensor (hσ_fam p.2).2.2.1) hw₁ hw₂
      exact WeaklyContainedInFamily.trans ((weaklyContained_def _ _).mp hw_ext) fun _ ↦
        weaklyContained_of_mem_family (twoRep τ₀ τ₁) false
  have hu_two : ∀ b : Bool, (twoRep τ₀ τ₁ b).IsUnitary
    | false => huM₁.externalHilbertTensor (huP₂.hilbertTensor huS₂)
    | true => (huP₁.hilbertTensor huS₁).externalHilbertTensor huM₂
  have hc_two : ∀ b : Bool, (twoRep τ₀ τ₁ b).IsStronglyContinuous
    | false => IsStronglyContinuous.externalHilbertTensor huM₁ (huP₂.hilbertTensor huS₂) hcM₁
        (IsStronglyContinuous.hilbertTensor huP₂ huS₂ hcP₂ hcS₂)
    | true => IsStronglyContinuous.externalHilbertTensor (huP₁.hilbertTensor huS₁) huM₂
        (IsStronglyContinuous.hilbertTensor huP₁ huS₁ hcP₁ hcS₁) hcM₂
  have hor : τ₀.HasCompactAlmostInvariantVectors ∨ τ₁.HasCompactAlmostInvariantVectors := by
    by_contra! hneither
    obtain ⟨h0, h1⟩ := hneither
    rw [hasCompactAlmostInvariantVectors_iff] at h0 h1
    push Not at h0 h1
    obtain ⟨K₀, hK₀, ε₀, hε₀, hn₀⟩ := h0
    obtain ⟨K₁, hK₁, ε₁, hε₁, hn₁⟩ := h1
    obtain ⟨b, v, hv_norm, hv_disp⟩ :=
      IsUnitary.exists_compact_almostInvariant_of_weaklyContainedInFamily_trivial
        hu_two hc_two hdom (hK₀.union hK₁) (lt_min hε₀ hε₁)
    cases b with
    | false =>
        obtain ⟨g, hg, hge⟩ := hn₀ v hv_norm
        exact not_lt_of_ge hge
          ((hv_disp g (Set.mem_union_left _ hg)).trans_le (min_le_left _ _))
    | true =>
        obtain ⟨g, hg, hge⟩ := hn₁ v hv_norm
        exact not_lt_of_ge hge
          ((hv_disp g (Set.mem_union_right _ hg)).trans_le (min_le_right _ _))
  rw [hasSpectralGapFromTrivial_iff] at hgap₁ hgap₂
  rcases hor with haiv₀ | haiv₁
  · have hwc₀ : (ContRepresentation.trivial ℂ (G₁ × G₂) ℂ).WeaklyContained τ₀ :=
      haiv₀.weaklyContained_trivial
    have hres := weaklyContained_restrict_of_continuous hwc₀ (MonoidHom.inr G₁ G₂)
      (continuous_const.prodMk continuous_id)
    dsimp only [τ₀] at hres
    rw [externalHilbertTensor_restrict_inr] at hres
    exact hgap₂ (hres.trans (trivial_hilbertTensor_weaklyContained (huP₂.hilbertTensor huS₂)))
  · have hwc₁ : (ContRepresentation.trivial ℂ (G₁ × G₂) ℂ).WeaklyContained τ₁ :=
      haiv₁.weaklyContained_trivial
    have hres := weaklyContained_restrict_of_continuous hwc₁ (MonoidHom.inl G₁ G₂)
      (continuous_id.prodMk continuous_const)
    dsimp only [τ₁] at hres
    rw [externalHilbertTensor_restrict_inl] at hres
    exact hgap₁ (hres.trans (hilbertTensor_trivial_weaklyContained (huP₁.hilbertTensor huS₁)))

end BekkaProduct

end ContRepresentation

namespace TopologicalGroup

section ProductAbsorption

universe u

/-- **Binary Product Permanence of `HasSpectralGapAbsorption`**: if locally compact groups
$G_1, G_2$ satisfy `HasSpectralGapAbsorption` and strongly continuous unitary representations of
$G_1 \times G_2$ decompose weakly into external Hilbert tensor products, then
`HasSpectralGapAbsorption (G₁ × G₂)` holds. -/
theorem hasSpectralGapAbsorption_prod {G₁ G₂ : Type u}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [LocallyCompactSpace G₂]
    (habs₁ : HasSpectralGapAbsorption G₁) (habs₂ : HasSpectralGapAbsorption G₂)
    (hext : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (τ : ContRepresentation ℂ (G₁ × G₂) H),
      τ.IsUnitary → τ.IsStronglyContinuous → τ.IsWeaklyEquivToExternalTensor) :
    HasSpectralGapAbsorption (G₁ × G₂) := by
  rw [hasSpectralGapAbsorption_iff]
  exact fun π ρ hπ hcπ hρ hcρ hgap ↦
    ContRepresentation.hasSpectralGapFromTrivial_hilbertTensor_of_prod habs₁ habs₂ hπ hρ
      (hext π hπ hcπ) (hext ρ hρ hcρ) hgap

private lemma weaklyContained_restrict_mulEquiv {A B E₁ E₂ : Type*}
    [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {π : ContRepresentation ℂ B E₁} {σ : ContRepresentation ℂ B E₂}
    (h : π.WeaklyContained σ) (f : A →* B) (hf : Continuous f) :
    (π.restrict f).WeaklyContained (σ.restrict f) := by
  rw [ContRepresentation.weaklyContained_iff] at h ⊢
  intro n u K hK ε hε
  obtain ⟨m, v, hv⟩ := h n u (f '' K) (hK.image hf) ε hε
  exact ⟨m, v, fun a b x hx ↦ hv a b (f x) ⟨x, hx, rfl⟩⟩

/-- Invariance of `HasSpectralGapAbsorption` under topological group isomorphism. -/
theorem hasSpectralGapAbsorption_iff_of_mulEquiv {G₁ G₂ : Type u}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    (e : G₁ ≃* G₂) (he : Continuous e) (he_symm : Continuous e.symm) :
    HasSpectralGapAbsorption G₁ ↔ HasSpectralGapAbsorption G₂ := by
  have hdir : ∀ {A B : Type u} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
      (f : A ≃* B), Continuous f → Continuous f.symm →
      HasSpectralGapAbsorption A → HasSpectralGapAbsorption B := by
    intro A B _ _ _ _ f hf hf_symm hA
    rw [hasSpectralGapAbsorption_iff] at hA ⊢
    intro H₁ H₂ _ _ _ _ _ _ π ρ hπ hcπ hρ hcρ hgap
    have hcπ' : (π.restrict (f : A →* B)).IsStronglyContinuous :=
      (ContRepresentation.isStronglyContinuous_iff _).mpr fun v ↦
        ((ContRepresentation.isStronglyContinuous_iff π).mp hcπ v).comp hf
    have hcρ' : (ρ.restrict (f : A →* B)).IsStronglyContinuous :=
      (ContRepresentation.isStronglyContinuous_iff _).mpr fun v ↦
        ((ContRepresentation.isStronglyContinuous_iff ρ).mp hcρ v).comp hf
    have htriv_res : ∀ {X Y : Type u} [Group X] [Group Y] (φ : X →* Y),
        (ContRepresentation.trivial ℂ Y ℂ).restrict φ = ContRepresentation.trivial ℂ X ℂ :=
      fun _ ↦ DFunLike.ext _ _ fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
    have hgap' : (π.restrict (f : A →* B)).HasSpectralGapFromTrivial := by
      rw [ContRepresentation.hasSpectralGapFromTrivial_iff] at hgap ⊢
      intro hwc
      have hres := weaklyContained_restrict_mulEquiv hwc (f.symm : B →* A) hf_symm
      have hid : (π.restrict (f : A →* B)).restrict (f.symm : B →* A) = π :=
        DFunLike.ext _ _ fun b ↦ ContinuousLinearMap.ext fun v ↦ by simp
      rw [htriv_res, hid] at hres; exact hgap hres
    have hten_gap := hA (π.restrict (f : A →* B)) (ρ.restrict (f : A →* B))
      (hπ.restrict _) hcπ' (hρ.restrict _) hcρ' hgap'
    rw [ContRepresentation.hasSpectralGapFromTrivial_iff] at hten_gap ⊢
    intro hwc
    have hres := weaklyContained_restrict_mulEquiv hwc (f : A →* B) hf
    rw [htriv_res, ContRepresentation.hilbertTensor_restrict] at hres
    exact hten_gap hres
  exact ⟨hdir e he he_symm, hdir e.symm he_symm he⟩

private def piFinSplitMulEquiv {n : ℕ} (G : Fin (n + 1) → Type u) [∀ k, Group (G k)] :
    (G (Fin.last n) × ∀ j : Fin n, G j.castSucc) ≃* (∀ k : Fin (n + 1), G k) where
  toFun p := Fin.lastCases p.1 p.2
  invFun f := (f (Fin.last n), fun j ↦ f j.castSucc)
  left_inv p := by ext <;> simp
  right_inv f := funext fun k ↦ Fin.lastCases (by simp) (fun j ↦ by simp) k
  map_mul' p q := funext fun k ↦ Fin.lastCases (by simp) (fun j ↦ by simp) k

/-- **Finite Product Permanence of `HasSpectralGapAbsorption`** ($\prod_{k < n} G_k$, `main.tex`
Theorem 3.1): if each locally compact factor $G_k$ satisfies `HasSpectralGapAbsorption` and binary
factor splits decompose weakly into external Hilbert tensor products, then the finite product
$\prod_{k : \mathrm{Fin}\, n} G_k$ satisfies `HasSpectralGapAbsorption`. -/
theorem hasSpectralGapAbsorption_pi_fin :
    ∀ (n : ℕ) (G : Fin n → Type u) [∀ k, Group (G k)] [∀ k, TopologicalSpace (G k)]
      [∀ k, IsTopologicalGroup (G k)] [∀ k, LocallyCompactSpace (G k)],
      (∀ k, HasSpectralGapAbsorption (G k)) →
      (∀ (m : ℕ) (hmn : m + 1 ≤ n),
        let idxHead : Fin n := ⟨m, by omega⟩
        let Rest : Type u := ∀ j : Fin m, G ⟨j.1, by omega⟩
        ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (τ : ContRepresentation ℂ (G idxHead × Rest) H),
          τ.IsUnitary → τ.IsStronglyContinuous → τ.IsWeaklyEquivToExternalTensor) →
      HasSpectralGapAbsorption (∀ k : Fin n, G k)
  | 0, G, _, _, _, _, _, _ => hasSpectralGapAbsorption_of_subsingleton _
  | n + 1, G, _, _, _, _, hfac, hext => by
      let G' : Fin n → Type u := fun j ↦ G j.castSucc
      have ih : HasSpectralGapAbsorption (∀ j : Fin n, G' j) :=
        hasSpectralGapAbsorption_pi_fin n G' (fun j ↦ hfac j.castSucc)
          (fun m hmn {_} [_] [_] [_] τ hτ hcτ ↦
            hext m (Nat.le_succ_of_le hmn) τ hτ hcτ)
      have hprod : HasSpectralGapAbsorption (G (Fin.last n) × ∀ j : Fin n, G' j) :=
        hasSpectralGapAbsorption_prod (hfac (Fin.last n)) ih
          (fun τ hτ hcτ ↦ hext n le_rfl τ hτ hcτ)
      let e := piFinSplitMulEquiv G
      have he_cont : Continuous e :=
        continuous_pi fun k ↦ Fin.lastCases
          (by simpa [e, piFinSplitMulEquiv] using continuous_fst)
          (fun j ↦ by
            have hfun : (fun p : G (Fin.last n) × ∀ i : Fin n, G' i ↦ e p j.castSucc) =
                (fun q : ∀ i : Fin n, G' i ↦ q j) ∘ Prod.snd := by
              ext p; simp [e, piFinSplitMulEquiv]
            rw [hfun]; exact (continuous_apply j).comp continuous_snd) k
      have he_symm_cont : Continuous e.symm :=
        (continuous_apply (Fin.last n)).prodMk
          (continuous_pi fun j ↦ continuous_apply j.castSucc)
      exact (hasSpectralGapAbsorption_iff_of_mulEquiv e he_cont he_symm_cont).mp hprod

end ProductAbsorption

end TopologicalGroup
