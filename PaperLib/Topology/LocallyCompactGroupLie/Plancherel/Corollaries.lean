module

public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel

/-!
# Plancherel Uniqueness, Haar Scaling, Pointwise Inversion, and Type I Corollaries

Building on `PaperLib.Topology.LocallyCompactGroupLie.Plancherel`, this module establishes
(under standard Lean axioms) uniqueness, non-degeneracy, left-translation equivariance,
convolution-square Parseval,
arbitrary-point trace-class inversion for convolution-factorizable test functions (and
unconditionally on locally profinite groups), and the Haar–Plancherel duality scaling law
$(\mu, \mu_{\mathrm{Pl}}) \mapsto (c \cdot \mu, c^{-1} \cdot \mu_{\mathrm{Pl}})$ for any
Plancherel dual realization, together with standard `@[megatheorem_corollary]` consequences of the
Dixmier–Segal Type I Plancherel, Dixmier–Malliavin, and Gleason–Yamabe megatheorems.

## Main declarations

- `TopologicalGroup.IsPlancherelDual.eq_zero_of_ae_fiberOp_eq_zero`,
  `TopologicalGroup.IsPlancherelDual.ae_fiberOp_eq_zero_iff`,
  `TopologicalGroup.IsPlancherelDual.eq_of_ae_fiberOp_eq`,
  `TopologicalGroup.IsPlancherelDual.ae_fiberOp_eq_iff`: proved under standard Lean axioms,
  injectivity and uniqueness of
  the Plancherel transform on Bruhat test functions.
- `TopologicalGroup.IsPlancherelDual.plancherelMeasure_ne_zero_of_exists_isBruhatSmooth_ne_zero`,
  `TopologicalGroup.IsPlancherelDual.nonempty_of_exists_isBruhatSmooth_ne_zero`: proved in Lean with
  standard axioms, non-degeneracy of the Plancherel measure and dual space from a nonzero Bruhat
  test function.
- `TopologicalGroup.IsPlancherelDual.fiberOp_translate_left`,
  `TopologicalGroup.IsPlancherelDual.haarConv_eval_one_eq_integral_operatorTrace`,
  `TopologicalGroup.IsPlancherelDual.haarStar_haarConv_eval_one_eq_integral_sq_hilbertSchmidtNorm`:
  left-translation covariance $\pi_x(L_g f) = \pi_x(g)\pi_x(f)$, single-convolution trace-class
  inversion at $1$, and the positive-definite convolution-square Parseval identity.
- `TopologicalGroup.IsBruhatConvFactorizable.translate_left`,
  `TopologicalGroup.IsPlancherelDual.eval_eq_integral_operatorTrace_comp_inv`,
  `TopologicalGroup.IsPlancherelDual.eval_eq_integral_operatorTrace_comp_inv_of_isLocallyProfinite`:
  left-translation closure of Bruhat convolution factorization and full pointwise trace-class
  Plancherel inversion $\phi(g) = \int_X \mathrm{tr}(\pi_x(g^{-1})\pi_x(\phi))\,d\mu_{\mathrm{Pl}}$
  at arbitrary $g \in G$ (unconditionally under standard Lean axioms on locally profinite groups).
- `TopologicalGroup.IsPlancherelDual.smul_haar`: proved under standard Lean axioms,
  Haar–Plancherel duality scaling law
  $(c \cdot \mu, c^{-1} \cdot \mu_{\mathrm{Pl}})$ for $c \in \mathbb{R}_{>0}$.
- `TopologicalGroup.IsPlancherelDual.plancherelMeasure_ne_zero`,
  `TopologicalGroup.IsPlancherelDual.nonempty_dual`,
  `TopologicalGroup.IsPlancherelDual.eval_eq_integral_operatorTrace_comp_inv_of_isBruhatSmooth`,
  `TopologicalGroup.exists_isPlancherelDual_iff_isUnimodularGroup_of_isTypeIGroup`,
  `TopologicalGroup.exists_isPlancherelDual_of_compactSpace_of_isTypeIGroup`,
  `TopologicalGroup.exists_isPlancherelDual_with_pointwise_inversion`,
  `TopologicalGroup.exists_isPlancherelDual_of_commGroup_with_inversion`,
  `TopologicalGroup.exists_isPlancherelDual_of_isLocallyProfinite_with_inversion`: standard
  `@[megatheorem_corollary]` consequences of Dixmier–Segal Plancherel, Dixmier–Malliavin, and
  Gleason–Yamabe.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped CompactlySupported ENNReal InnerProductSpace NNReal Pointwise Topology

namespace TopologicalGroup

universe u v

/-! ### standard Lean axioms Plancherel uniqueness, scaling, single-convolution, and pointwise
inversion -/

section StandardAxiomsPlancherel

/-- Closure of `IsBruhatConvFactorizable` under left translation $g \mapsto f(x^{-1} g)$ with
respect to any left-invariant Radon-type measure $\mu$. -/
theorem IsBruhatConvFactorizable.translate_left {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {f : G → ℂ}
    (hf : IsBruhatConvFactorizable μ f) (x : G) :
    IsBruhatConvFactorizable μ (fun g ↦ f (x⁻¹ * g)) := by
  obtain ⟨k, φ₁, φ₂, h₁, h₂, heq⟩ := hf
  refine ⟨k, fun i g ↦ φ₁ i (x⁻¹ * g), φ₂, fun i ↦ (h₁ i).translate_left x, h₂, fun g ↦ ?_⟩
  dsimp only
  rw [heq (x⁻¹ * g)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [MeasureTheory.haarConv_apply, IsBruhatSmooth.toCc_apply]
  calc (∫ t : G, φ₁ i t * φ₂ i (t⁻¹ * (x⁻¹ * g)) ∂μ)
      = ∫ t : G, φ₁ i (x⁻¹ * (x * t)) * φ₂ i ((x * t)⁻¹ * g) ∂μ := by
          congr 1; ext t
          rw [inv_mul_cancel_left, mul_inv_rev, mul_assoc]
    _ = ∫ u : G, φ₁ i (x⁻¹ * u) * φ₂ i (u⁻¹ * g) ∂μ :=
          integral_mul_left_eq_self (fun u : G ↦ φ₁ i (x⁻¹ * u) * φ₂ i (u⁻¹ * g)) x

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]
  {X : Type*} [MeasurableSpace X] {μPl : Measure X}
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  [∀ x, CompleteSpace (H x)]
  {e : ℕ → ∀ x : X, H x} {π : ∀ x : X, ContRepresentation ℂ G (H x)}

/-- **Injectivity of the Plancherel transform on Bruhat test functions.** Under a Plancherel dual
realization, if a Bruhat smooth function $f \in \mathcal{D}(G)$ satisfies $\pi_x(f) = 0$ for
$\mu_{\mathrm{Pl}}$-almost every $x \in X$, then $f = 0$. -/
theorem IsPlancherelDual.eq_zero_of_ae_fiberOp_eq_zero (hPl : IsPlancherelDual μ μPl e π)
    {f : G → ℂ} (hf : IsBruhatSmooth G f) (hzero : ∀ᵐ x ∂μPl, hPl.fiberOp hf.toCc x = 0) :
    f = 0 := by
  have hint_zero : (∫ g : G, ‖f g‖ ^ 2 ∂μ) = 0 := by
    have heq := hPl.integral_norm_sq_eq (f := hf.toCc) hf
    have hhs_zero : (fun x : X ↦ (hPl.fiberOp hf.toCc x).hilbertSchmidtNorm ^ 2) =ᶠ[ae μPl] 0 := by
      filter_upwards [hzero] with x hx
      simp [hx]
    simpa [IsBruhatSmooth.toCc_apply, integral_congr_ae hhs_zero] using heq
  by_contra hne
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp hne
  have hpos : 0 < ∫ g : G, ‖f g‖ ^ 2 ∂μ :=
    (continuous_norm.comp hf.continuous |>.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := g₀)
      (HasCompactSupport.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) hf.hasCompactSupport (by norm_num))
      (fun _ ↦ sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg₀))
  exact hpos.ne' hint_zero

/-- **Exact kernel characterization of the Plancherel transform on Bruhat test functions.**
A Bruhat smooth function $f \in \mathcal{D}(G)$ has $\pi_x(f) = 0$ for $\mu_{\mathrm{Pl}}$-almost
every $x \in X$ if and only if $f = 0$. -/
theorem IsPlancherelDual.ae_fiberOp_eq_zero_iff (hPl : IsPlancherelDual μ μPl e π)
    {f : G → ℂ} (hf : IsBruhatSmooth G f) :
    (∀ᵐ x ∂μPl, hPl.fiberOp hf.toCc x = 0) ↔ f = 0 := by
  refine ⟨hPl.eq_zero_of_ae_fiberOp_eq_zero hf, ?_⟩
  rintro rfl
  have hcc : hf.toCc = 0 := by ext; rfl
  exact Eventually.of_forall fun x ↦ by rw [hcc, hPl.fiberOp_zero]

/-- **Plancherel uniqueness on Bruhat test functions.** Under a Plancherel dual realization, two
Bruhat smooth functions $f_1, f_2 \in \mathcal{D}(G)$ whose fiber operators agree
$\mu_{\mathrm{Pl}}$-almost everywhere are equal. -/
theorem IsPlancherelDual.eq_of_ae_fiberOp_eq (hPl : IsPlancherelDual μ μPl e π)
    {f₁ f₂ : G → ℂ} (hf₁ : IsBruhatSmooth G f₁) (hf₂ : IsBruhatSmooth G f₂)
    (heq : ∀ᵐ x ∂μPl, hPl.fiberOp hf₁.toCc x = hPl.fiberOp hf₂.toCc x) :
    f₁ = f₂ := by
  have hcc : (hf₁.sub hf₂).toCc = hf₁.toCc - hf₂.toCc := by ext; rfl
  have hsub_zero : ∀ᵐ x ∂μPl, hPl.fiberOp (hf₁.sub hf₂).toCc x = 0 := by
    filter_upwards [heq] with x hx
    rw [hcc, hPl.fiberOp_sub, hx, sub_self]
  exact sub_eq_zero.mp (hPl.eq_zero_of_ae_fiberOp_eq_zero (hf₁.sub hf₂) hsub_zero)

/-- **Exact Plancherel uniqueness equivalence on Bruhat test functions.** Two Bruhat smooth
functions $f_1, f_2 \in \mathcal{D}(G)$ satisfy $\pi_x(f_1) = \pi_x(f_2)$ for
$\mu_{\mathrm{Pl}}$-almost every $x \in X$ if and only if $f_1 = f_2$. -/
theorem IsPlancherelDual.ae_fiberOp_eq_iff (hPl : IsPlancherelDual μ μPl e π)
    {f₁ f₂ : G → ℂ} (hf₁ : IsBruhatSmooth G f₁) (hf₂ : IsBruhatSmooth G f₂) :
    (∀ᵐ x ∂μPl, hPl.fiberOp hf₁.toCc x = hPl.fiberOp hf₂.toCc x) ↔ f₁ = f₂ := by
  refine ⟨hPl.eq_of_ae_fiberOp_eq hf₁ hf₂, ?_⟩
  rintro rfl
  exact Eventually.of_forall fun _ ↦ rfl

/-- If $G$ supports a nonzero Bruhat smooth function, then the Plancherel measure
$\mu_{\mathrm{Pl}}$ of any Plancherel dual realization is nonzero. -/
theorem IsPlancherelDual.plancherelMeasure_ne_zero_of_exists_isBruhatSmooth_ne_zero
    (hPl : IsPlancherelDual μ μPl e π)
    (hex : ∃ f : G → ℂ, IsBruhatSmooth G f ∧ f ≠ 0) :
    μPl ≠ 0 := by
  obtain ⟨f, hf, hne⟩ := hex
  intro h0
  exact hne (hPl.eq_zero_of_ae_fiberOp_eq_zero hf (by simp [h0]))

/-- If $G$ supports a nonzero Bruhat smooth function, then the dual space $X$ of any Plancherel
dual realization is nonempty. -/
theorem IsPlancherelDual.nonempty_of_exists_isBruhatSmooth_ne_zero
    (hPl : IsPlancherelDual μ μPl e π)
    (hex : ∃ f : G → ℂ, IsBruhatSmooth G f ∧ f ≠ 0) :
    Nonempty X :=
  not_isEmpty_iff.mp fun _ ↦
    hPl.plancherelMeasure_ne_zero_of_exists_isBruhatSmooth_ne_zero hex
      (Measure.eq_zero_of_isEmpty μPl)

/-- **Left-translation covariance of integrated fiber operators.** For every Bruhat smooth function
$f \in \mathcal{D}(G)$, group element $g \in G$, and dual point $x \in X$,
$\pi_x(L_g f) = \pi_x(g) \circ \pi_x(f)$ where $(L_g f)(s) = f(g^{-1} s)$. -/
theorem IsPlancherelDual.fiberOp_translate_left (hPl : IsPlancherelDual μ μPl e π)
    {f : G → ℂ} (hf : IsBruhatSmooth G f) (g : G) (x : X) :
    hPl.fiberOp (hf.translate_left g).toCc x = π x g ∘L hPl.fiberOp hf.toCc x := by
  ext v
  simp only [IsPlancherelDual.fiberOp_apply, IsBruhatSmooth.toCc_apply,
    ContinuousLinearMap.comp_apply]
  have hint : Integrable (fun s : G ↦ f s • π x s v) μ :=
    (hf.continuous.smul (hPl.isStronglyContinuous x v)).integrable_of_hasCompactSupport
      hf.hasCompactSupport.smul_right
  rw [← (π x g).integral_comp_comm hint]
  calc (∫ s : G, f (g⁻¹ * s) • π x s v ∂μ)
      = ∫ s : G, f (g⁻¹ * (g * s)) • π x (g * s) v ∂μ :=
          (integral_mul_left_eq_self (fun s : G ↦ f (g⁻¹ * s) • π x s v) g).symm
    _ = ∫ s : G, π x g (f s • π x s v) ∂μ := by
          congr 1; ext s
          rw [inv_mul_cancel_left, map_smul, map_mul, mul_apply_eq_comp]

/-- **Single-convolution trace-class Plancherel inversion at $1$.** For any two Bruhat smooth
functions $f_1, f_2 \in \mathcal{D}(G)$ (without assuming Bruhat smoothness of their convolution),
for $\mu_{\mathrm{Pl}}$-almost every $x \in X$ the fiber operator $\pi_x(f_1 \star_\mu f_2)$ has
finite nuclear gauge and basis-independent summable diagonal trace, $x \mapsto
\mathrm{tr}\,\pi_x(f_1 \star_\mu f_2)$ is $\mu_{\mathrm{Pl}}$-integrable, and
$(f_1 \star_\mu f_2)(1) = \int_X \mathrm{tr}\,\pi_x(f_1 \star_\mu f_2)\,d\mu_{\mathrm{Pl}}(x)$. -/
theorem IsPlancherelDual.haarConv_eval_one_eq_integral_operatorTrace
    (hPl : IsPlancherelDual μ μPl e π) {f₁ f₂ : G → ℂ}
    (hf₁ : IsBruhatSmooth G f₁) (hf₂ : IsBruhatSmooth G f₂) :
    (∀ᵐ x ∂μPl,
      (hPl.fiberOp (MeasureTheory.haarConv μ hf₁.toCc hf₂.toCc) x).nuclearENorm < ⊤ ∧
      ∀ (ι : Type v) (b : HilbertBasis ι ℂ (H x)),
        (hPl.fiberOp (MeasureTheory.haarConv μ hf₁.toCc hf₂.toCc) x).HasSummableDiagonalTrace b ∧
        (∑' i : ι,
          ⟪b i, (hPl.fiberOp (MeasureTheory.haarConv μ hf₁.toCc hf₂.toCc) x) (b i)⟫_ℂ) =
          (hPl.fiberOp (MeasureTheory.haarConv μ hf₁.toCc hf₂.toCc) x).operatorTrace) ∧
    Integrable
      (fun x : X ↦ (hPl.fiberOp (MeasureTheory.haarConv μ hf₁.toCc hf₂.toCc) x).operatorTrace)
      μPl ∧
    MeasureTheory.haarConv μ hf₁.toCc hf₂.toCc 1 =
      ∫ x : X, (hPl.fiberOp (MeasureTheory.haarConv μ hf₁.toCc hf₂.toCc) x).operatorTrace ∂μPl := by
  let hψ₁ : IsBruhatSmooth G (MeasureTheory.haarStar hf₁.toCc : G → ℂ) :=
    hf₁.haarStar_of_unimodular hPl.isUnimodularGroup
  have hψ₁_cc : hψ₁.toCc = MeasureTheory.haarStar hf₁.toCc := by ext; rfl
  have hop (x : X) :
      hPl.fiberOp (MeasureTheory.haarConv μ hf₁.toCc hf₂.toCc) x =
        ContinuousLinearMap.adjoint (hPl.fiberOp hψ₁.toCc x) ∘L hPl.fiberOp hf₂.toCc x := by
    have hstar : MeasureTheory.haarStar hψ₁.toCc = hf₁.toCc := by
      rw [hψ₁_cc, MeasureTheory.haarStar_haarStar]
    conv_lhs => rw [← hstar]
    rw [hPl.fiberOp_haarConv, hPl.fiberOp_haarStar]
  have htr (x : X) :
      (hPl.fiberOp (MeasureTheory.haarConv μ hf₁.toCc hf₂.toCc) x).operatorTrace =
        (hPl.fiberOp hψ₁.toCc x).hilbertSchmidtInner (hPl.fiberOp hf₂.toCc x) := by
    rw [hop x, ContinuousLinearMap.operatorTrace_adjoint_comp]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hPl.ae_isHilbertSchmidt (f := hψ₁.toCc) hψ₁,
      hPl.ae_isHilbertSchmidt (f := hf₂.toCc) hf₂] with x hx₁ hx₂
    rw [hop x]
    refine ⟨hx₁.nuclearENorm_adjoint_comp_lt_top hx₂, fun ι b ↦
      ⟨hx₁.hasSummableDiagonalTrace_adjoint_comp hx₂ b, ?_⟩⟩
    rw [ContinuousLinearMap.tsum_inner_adjoint_comp_eq_hilbertSchmidtInner hx₁ hx₂ b,
      ContinuousLinearMap.operatorTrace_adjoint_comp]
  · simp_rw [htr]
    exact hPl.integrable_hilbertSchmidtInner hψ₁ hf₂
  · simp_rw [htr]
    rw [← hPl.integral_star_mul_eq_integral_hilbertSchmidtInner hψ₁ hf₂,
      MeasureTheory.haarConv_apply]
    have hstar_ψ (g : G) : star (MeasureTheory.haarStar hf₁.toCc g) = f₁ g⁻¹ := by
      rw [hPl.isUnimodularGroup.haarStar_apply, star_star, IsBruhatSmooth.toCc_apply]
    simp_rw [hstar_ψ, IsBruhatSmooth.toCc_apply, mul_one]
    let F : G → ℂ := fun t ↦ f₁ t * f₂ t⁻¹
    have hF_cont : Continuous F := hf₁.continuous.mul (hf₂.continuous.comp continuous_inv)
    calc (∫ t : G, f₁ t * f₂ t⁻¹ ∂μ)
        = ∫ t : G, (Measure.modularCharacter t : ℝ) • F t ∂μ := by
            simp_rw [hPl.isUnimodularGroup _, NNReal.coe_one, one_smul, F]
      _ = ∫ g : G, F g⁻¹ ∂μ :=
            (TauCeti.integral_inv_eq_integral_modularCharacter_smul (μ := μ)
              hF_cont hf₁.hasCompactSupport.mul_right).symm
      _ = ∫ g : G, f₁ g⁻¹ * f₂ g ∂μ := by simp_rw [F, inv_inv]

/-- **Positive-definite convolution-square Parseval identity.** For every Bruhat smooth function
$f \in \mathcal{D}(G)$, $(f^* \star_\mu f)(1) = \int_X \|\pi_x(f)\|_{\mathrm{HS}}^2\,
d\mu_{\mathrm{Pl}}(x)$. -/
theorem IsPlancherelDual.haarStar_haarConv_eval_one_eq_integral_sq_hilbertSchmidtNorm
    (hPl : IsPlancherelDual μ μPl e π) {f : G → ℂ} (hf : IsBruhatSmooth G f) :
    MeasureTheory.haarConv μ (MeasureTheory.haarStar hf.toCc) hf.toCc 1 =
      ((∫ x : X, (hPl.fiberOp hf.toCc x).hilbertSchmidtNorm ^ 2 ∂μPl : ℝ) : ℂ) := by
  let hfs : IsBruhatSmooth G (MeasureTheory.haarStar hf.toCc : G → ℂ) :=
    hf.haarStar_of_unimodular hPl.isUnimodularGroup
  have hfs_cc : hfs.toCc = MeasureTheory.haarStar hf.toCc := by ext; rfl
  have hinv := (hPl.haarConv_eval_one_eq_integral_operatorTrace hfs hf).2.2
  rw [hfs_cc] at hinv
  rw [hinv, ← integral_complex_ofReal]
  congr 1; ext x
  rw [hPl.fiberOp_haarConv, hPl.fiberOp_haarStar, ContinuousLinearMap.operatorTrace_adjoint_comp,
    ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]
  push_cast
  rfl

/-- **Full pointwise trace-class Plancherel inversion at arbitrary $g \in G$.** Under a Plancherel
dual realization, for every Bruhat convolution-factorizable test function $\phi \in \mathcal{D}(G)$
and every $g \in G$, for $\mu_{\mathrm{Pl}}$-almost every $x \in X$ the shifted operator
$\pi_x(g^{-1}) \circ \pi_x(\phi)$ has finite nuclear gauge and basis-independent summable diagonal
trace, $x \mapsto \mathrm{tr}(\pi_x(g^{-1}) \circ \pi_x(\phi))$ is $\mu_{\mathrm{Pl}}$-integrable,
and $\phi(g) = \int_X \mathrm{tr}(\pi_x(g^{-1}) \circ \pi_x(\phi))\,d\mu_{\mathrm{Pl}}(x)$. -/
theorem IsPlancherelDual.eval_eq_integral_operatorTrace_comp_inv
    (hPl : IsPlancherelDual μ μPl e π) {φ : G → ℂ}
    (hφ : IsBruhatSmooth G φ) (hfac : IsBruhatConvFactorizable μ φ) (g : G) :
    (∀ᵐ x ∂μPl,
      (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).nuclearENorm < ⊤ ∧
      ∀ (ι : Type v) (b : HilbertBasis ι ℂ (H x)),
        (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).HasSummableDiagonalTrace b ∧
        (∑' i : ι, ⟪b i, (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x) (b i)⟫_ℂ) =
          (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace) ∧
    Integrable (fun x : X ↦ (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace) μPl ∧
    φ g = ∫ x : X, (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace ∂μPl := by
  have hψ : IsBruhatSmooth G (fun s ↦ φ ((g⁻¹)⁻¹ * s)) := hφ.translate_left g⁻¹
  have hψ_fac : IsBruhatConvFactorizable μ (fun s ↦ φ ((g⁻¹)⁻¹ * s)) := hfac.translate_left g⁻¹
  have h1 := hPl.ae_nuclearENorm_lt_top_and_hasSummableDiagonalTrace hψ hψ_fac
  have h2 := hPl.integrable_operatorTrace hψ hψ_fac
  have h3 := hPl.eval_one_eq_integral_operatorTrace hψ hψ_fac
  simp_rw [hPl.fiberOp_translate_left hφ g⁻¹] at h1 h2 h3
  simpa only [inv_inv, mul_one] using And.intro h1 (And.intro h2 h3)

/-- **Unconditional locally profinite pointwise Plancherel inversion at arbitrary $g \in G$.**
On every locally profinite group $G$, under any Plancherel dual realization, every Bruhat test
function $\phi \in \mathcal{D}(G)$ unconditionally satisfies full pointwise trace-class Plancherel
inversion at every $g \in G$. -/
theorem IsPlancherelDual.eval_eq_integral_operatorTrace_comp_inv_of_isLocallyProfinite
    (hLP : IsLocallyProfinite G) (hPl : IsPlancherelDual μ μPl e π)
    {φ : G → ℂ} (hφ : IsBruhatSmooth G φ) (g : G) :
    (∀ᵐ x ∂μPl,
      (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).nuclearENorm < ⊤ ∧
      ∀ (ι : Type v) (b : HilbertBasis ι ℂ (H x)),
        (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).HasSummableDiagonalTrace b ∧
        (∑' i : ι, ⟪b i, (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x) (b i)⟫_ℂ) =
          (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace) ∧
    Integrable (fun x : X ↦ (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace) μPl ∧
    φ g = ∫ x : X, (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace ∂μPl :=
  hPl.eval_eq_integral_operatorTrace_comp_inv hφ
    (isBruhatConvFactorizable_of_isLocallyProfinite hLP μ hφ) g

/-- **Haar–Plancherel duality scaling law.** Scaling the left Haar measure $\mu$ by a positive
factor $c \in \mathbb{R}_{>0}$ scales the dual Plancherel measure $\mu_{\mathrm{Pl}}$ by $c^{-1}$
while preserving the same measurable Hilbert bundle and representation family. -/
theorem IsPlancherelDual.smul_haar (hPl : IsPlancherelDual μ μPl e π)
    (c : ℝ≥0) (hc : c ≠ 0) :
    have _ : ((c : ℝ≥0∞) • μ).IsHaarMeasure :=
      Measure.IsHaarMeasure.smul μ (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top
    IsPlancherelDual ((c : ℝ≥0∞) • μ) ((c⁻¹ : ℝ≥0∞) • μPl) e π := by
  have hμ_haar : ((c : ℝ≥0∞) • μ).IsHaarMeasure :=
    Measure.IsHaarMeasure.smul μ (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top
  have _ : SigmaFinite μPl := hPl.sigmaFinite
  have hcinv_eq : (c⁻¹ : ℝ≥0∞) = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_inv hc).symm
  have hcinv_ne_zero : (c⁻¹ : ℝ≥0∞) ≠ 0 := by
    rw [hcinv_eq]
    exact ENNReal.coe_ne_zero.mpr (inv_ne_zero hc)
  have hcinv_ne_top : (c⁻¹ : ℝ≥0∞) ≠ ∞ := by
    rw [hcinv_eq]
    exact ENNReal.coe_ne_top
  have hsf : SigmaFinite ((c⁻¹ : ℝ≥0∞) • μPl) := by
    rw [hcinv_eq]
    simpa [Measure.nnreal_smul_coe_apply] using
      (inferInstance : SigmaFinite ((c⁻¹ : ℝ≥0) • μPl))
  rw [isPlancherelDual_iff]
  refine ⟨hPl.isUnimodularGroup, hsf, hPl.isFundamentalMeasurableSeq, fun g ↦ ?_,
    ⟨fun x ↦ ⟨hPl.isStronglyContinuous x, hPl.isIrreducibleUnitary x⟩,
      fun _ _ hne ↦ hPl.not_isUnitarilyEquiv hne, fun f hf ↦ ?_⟩⟩
  · obtain ⟨hmeas, C, hC0, hC⟩ := hPl.isBoundedMeasurableOpField g
    exact ⟨hmeas, C, hC0, Measure.ae_smul_measure hC _⟩
  · have hop (x : X) :
        ContRepresentation.integratedOp (hPl.isUnitary x) (hPl.isStronglyContinuous x)
            ((c : ℝ≥0∞) • μ) f =
          ((c : ℝ) : ℂ) • hPl.fiberOp f x := by
      ext v
      simp only [ContRepresentation.integratedOp_apply, hPl.fiberOp_apply, smul_apply,
        integral_smul_measure, ENNReal.coe_toReal, Complex.coe_smul]
    have hhs_norm (x : X) :
        (ContRepresentation.integratedOp (hPl.isUnitary x) (hPl.isStronglyContinuous x)
            ((c : ℝ≥0∞) • μ) f).hilbertSchmidtNorm ^ 2 =
          (c : ℝ) ^ 2 * (hPl.fiberOp f x).hilbertSchmidtNorm ^ 2 := by
      rw [hop x, ContinuousLinearMap.hilbertSchmidtNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg c.coe_nonneg, mul_pow]
    refine ⟨?_, ?_, ?_⟩
    · refine Measure.ae_smul_measure ((hPl.ae_isHilbertSchmidt hf).mono fun x hx ↦ ?_) _
      rw [hop x]
      exact hx.smul ((c : ℝ) : ℂ)
    · simp_rw [hhs_norm]
      exact (integrable_smul_measure hcinv_ne_zero hcinv_ne_top).mpr
        ((hPl.integrable_sq_hilbertSchmidtNorm hf).const_mul ((c : ℝ) ^ 2))
    · simp_rw [hhs_norm]
      rw [integral_smul_measure, integral_smul_measure, integral_const_mul,
        hcinv_eq, ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_inv, smul_eq_mul, smul_eq_mul,
        ← hPl.integral_norm_sq_eq hf]
      have hcR : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc
      field_simp [hcR]

end StandardAxiomsPlancherel

/-! ### Standard `@[megatheorem_corollary]` consequences of Dixmier–Segal, Dixmier–Malliavin, and
Gleason–Yamabe -/

section MegatheoremCorollaries

section FiberCorollaries

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]
  {X : Type*} [MeasurableSpace X] {μPl : Measure X}
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  [∀ x, CompleteSpace (H x)]
  {e : ℕ → ∀ x : X, H x} {π : ∀ x : X, ContRepresentation ℂ G (H x)}

/-- **Non-vanishing of the Plancherel measure.** On every locally compact Hausdorff Borel
topological group $G$ equipped with a left Haar measure $\mu$, the Plancherel measure
$\mu_{\mathrm{Pl}}$ of any Plancherel dual realization is nonzero (via Gleason–Yamabe Bruhat
Dirac bump existence). -/
theorem IsPlancherelDual.plancherelMeasure_ne_zero (hPl : IsPlancherelDual μ μPl e π) :
    μPl ≠ 0 := by
  obtain ⟨f, hf, _, _, hf_int⟩ :=
    exists_isBruhatSmooth_real_nonneg_tsupport_subset_integral_one μ Filter.univ_mem
  have hf_ne : f ≠ 0 := fun h0 ↦ one_ne_zero (hf_int.symm.trans (by simp [h0]))
  exact hPl.plancherelMeasure_ne_zero_of_exists_isBruhatSmooth_ne_zero ⟨f, hf, hf_ne⟩

/-- **Non-emptiness of the Plancherel dual space.** On every locally compact Hausdorff Borel
topological group $G$ equipped with a left Haar measure $\mu$, the dual space $X$ of any
Plancherel dual realization is nonempty. -/
theorem IsPlancherelDual.nonempty_dual (hPl : IsPlancherelDual μ μPl e π) : Nonempty X :=
  not_isEmpty_iff.mp fun _ ↦ hPl.plancherelMeasure_ne_zero (Measure.eq_zero_of_isEmpty μPl)

/-- **Full pointwise Dixmier–Malliavin Plancherel inversion at arbitrary $g \in G$.** Under any
Plancherel dual realization on a locally compact Hausdorff Borel topological group $G$, every
Bruhat test function $\phi \in \mathcal{D}(G)$ and every $g \in G$ satisfy a.e. nuclearity and
basis-independent summable diagonal trace for $\pi_x(g^{-1}) \circ \pi_x(\phi)$,
$\mu_{\mathrm{Pl}}$-integrability of $x \mapsto \mathrm{tr}(\pi_x(g^{-1}) \circ \pi_x(\phi))$, and
$\phi(g) = \int_X \mathrm{tr}(\pi_x(g^{-1}) \circ \pi_x(\phi))\,d\mu_{\mathrm{Pl}}(x)$. -/
theorem IsPlancherelDual.eval_eq_integral_operatorTrace_comp_inv_of_isBruhatSmooth
    (hPl : IsPlancherelDual μ μPl e π) {φ : G → ℂ} (hφ : IsBruhatSmooth G φ) (g : G) :
    (∀ᵐ x ∂μPl,
      (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).nuclearENorm < ⊤ ∧
      ∀ (ι : Type v) (b : HilbertBasis ι ℂ (H x)),
        (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).HasSummableDiagonalTrace b ∧
        (∑' i : ι, ⟪b i, (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x) (b i)⟫_ℂ) =
          (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace) ∧
    Integrable (fun x : X ↦ (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace) μPl ∧
    φ g = ∫ x : X, (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace ∂μPl :=
  hPl.eval_eq_integral_operatorTrace_comp_inv hφ (dixmier_malliavin_isBruhatConvFactorizable μ hφ) g

end FiberCorollaries

/-- **Exact unimodularity equivalence for Type I Plancherel realizations.** A second-countable
Type I locally compact Hausdorff Borel topological group $G$ with left Haar measure $\mu$ admits a
Plancherel dual realization over a standard Borel space $X$ if and only if $G$ is unimodular. -/
theorem exists_isPlancherelDual_iff_isUnimodularGroup_of_isTypeIGroup
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (htypeI : IsTypeIGroup G) :
    (∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μPl : Measure X)
      (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x)) (_ : ∀ x, InnerProductSpace ℂ (H x))
      (_ : ∀ x, CompleteSpace (H x)) (e : ℕ → ∀ x : X, H x)
      (π : ∀ x : X, ContRepresentation ℂ G (H x)),
      IsPlancherelDual μ μPl e π) ↔ MeasureTheory.IsUnimodularGroup G :=
  ⟨fun ⟨_, _, _, _, _, _, _, _, _, _, hPl⟩ ↦ hPl.isUnimodularGroup,
    fun huni ↦ dixmier_segal_exists_isPlancherelDual.{u, v} G μ huni htypeI⟩

/-- **Compact Type I Plancherel Theorem.** Every second-countable compact Hausdorff Type I
topological group $G$ equipped with its Borel $\sigma$-algebra and a left Haar measure $\mu$ admits
a Plancherel dual realization over a standard Borel space $X$. -/
theorem exists_isPlancherelDual_of_compactSpace_of_isTypeIGroup
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (htypeI : IsTypeIGroup G) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μPl : Measure X)
      (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x)) (_ : ∀ x, InnerProductSpace ℂ (H x))
      (_ : ∀ x, CompleteSpace (H x)) (e : ℕ → ∀ x : X, H x)
      (π : ∀ x : X, ContRepresentation ℂ G (H x)),
      IsPlancherelDual μ μPl e π :=
  dixmier_segal_exists_isPlancherelDual.{u, v} G μ
    (MeasureTheory.isUnimodularGroup_of_compactSpace G) htypeI

/-- **Type I Plancherel Theorem with full pointwise trace-class inversion.** Every second-countable
unimodular Type I locally compact Hausdorff Borel topological group $G$ with left Haar measure $\mu$
admits a Plancherel dual realization over a standard Borel space $X$ for which every Bruhat test
function $\phi \in \mathcal{D}(G)$ satisfies full pointwise trace-class Plancherel inversion at
every $g \in G$. -/
@[megatheorem_corollary]
theorem exists_isPlancherelDual_with_pointwise_inversion
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    (huni : MeasureTheory.IsUnimodularGroup G) (htypeI : IsTypeIGroup G) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μPl : Measure X)
      (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x)) (_ : ∀ x, InnerProductSpace ℂ (H x))
      (_ : ∀ x, CompleteSpace (H x)) (e : ℕ → ∀ x : X, H x)
      (π : ∀ x : X, ContRepresentation ℂ G (H x)) (hPl : IsPlancherelDual μ μPl e π),
      ∀ {φ : G → ℂ} (hφ : IsBruhatSmooth G φ) (g : G),
        (∀ᵐ x ∂μPl,
          (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).nuclearENorm < ⊤ ∧
          ∀ (ι : Type v) (b : HilbertBasis ι ℂ (H x)),
            (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).HasSummableDiagonalTrace b ∧
            (∑' i : ι, ⟪b i, (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x) (b i)⟫_ℂ) =
              (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace) ∧
        Integrable (fun x : X ↦ (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace) μPl ∧
        φ g = ∫ x : X, (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace ∂μPl := by
  obtain ⟨X, mX, sbX, μPl, H, nH, iH, cH, e, π, hPl⟩ :=
    dixmier_segal_exists_isPlancherelDual.{u, v} G μ huni htypeI
  exact ⟨X, mX, sbX, μPl, H, nH, iH, cH, e, π, hPl, fun hφ g ↦
    hPl.eval_eq_integral_operatorTrace_comp_inv_of_isBruhatSmooth hφ g⟩

/-- **Abelian Plancherel Theorem with full pointwise trace-class inversion.** Every second-countable
locally compact Hausdorff commutative Borel topological group $G$ with left Haar measure $\mu$
admits a Plancherel dual realization over a standard Borel space $X$ for which every Bruhat test
function $\phi \in \mathcal{D}(G)$ satisfies full pointwise trace-class Plancherel inversion at
every $g \in G$. -/
@[megatheorem_corollary]
theorem exists_isPlancherelDual_of_commGroup_with_inversion
    (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μPl : Measure X)
      (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x)) (_ : ∀ x, InnerProductSpace ℂ (H x))
      (_ : ∀ x, CompleteSpace (H x)) (e : ℕ → ∀ x : X, H x)
      (π : ∀ x : X, ContRepresentation ℂ G (H x)) (hPl : IsPlancherelDual μ μPl e π),
      ∀ {φ : G → ℂ} (hφ : IsBruhatSmooth G φ) (g : G),
        (∀ᵐ x ∂μPl,
          (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).nuclearENorm < ⊤ ∧
          ∀ (ι : Type v) (b : HilbertBasis ι ℂ (H x)),
            (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).HasSummableDiagonalTrace b ∧
            (∑' i : ι, ⟪b i, (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x) (b i)⟫_ℂ) =
              (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace) ∧
        Integrable (fun x : X ↦ (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace) μPl ∧
        φ g = ∫ x : X, (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace ∂μPl :=
  exists_isPlancherelDual_with_pointwise_inversion.{u, v} G μ
    (MeasureTheory.isUnimodularGroup_of_commGroup G) (isTypeIGroup_of_commGroup G)

/-- **Locally Profinite Type I Plancherel Theorem with full pointwise trace-class inversion.**
Every second-countable unimodular Type I locally profinite Borel topological group $G$ with left
Haar measure $\mu$ admits a Plancherel dual realization over a standard Borel space $X$ for which
every Bruhat test function $\phi \in \mathcal{D}(G)$ satisfies full pointwise trace-class
Plancherel inversion at every $g \in G$ (relying only on Dixmier–Segal Plancherel and the
unconditional (under standard Lean axioms) locally profinite convolution factorization theorem). -/
theorem exists_isPlancherelDual_of_isLocallyProfinite_with_inversion
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hLP : IsLocallyProfinite G) (μ : Measure G) [μ.IsHaarMeasure]
    (huni : MeasureTheory.IsUnimodularGroup G) (htypeI : IsTypeIGroup G) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μPl : Measure X)
      (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x)) (_ : ∀ x, InnerProductSpace ℂ (H x))
      (_ : ∀ x, CompleteSpace (H x)) (e : ℕ → ∀ x : X, H x)
      (π : ∀ x : X, ContRepresentation ℂ G (H x)) (hPl : IsPlancherelDual μ μPl e π),
      ∀ {φ : G → ℂ} (hφ : IsBruhatSmooth G φ) (g : G),
        (∀ᵐ x ∂μPl,
          (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).nuclearENorm < ⊤ ∧
          ∀ (ι : Type v) (b : HilbertBasis ι ℂ (H x)),
            (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).HasSummableDiagonalTrace b ∧
            (∑' i : ι, ⟪b i, (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x) (b i)⟫_ℂ) =
              (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace) ∧
        Integrable (fun x : X ↦ (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace) μPl ∧
        φ g = ∫ x : X, (π x g⁻¹ ∘L hPl.fiberOp hφ.toCc x).operatorTrace ∂μPl := by
  obtain ⟨X, mX, sbX, μPl, H, nH, iH, cH, e, π, hPl⟩ :=
    dixmier_segal_exists_isPlancherelDual.{u, v} G μ huni htypeI
  exact ⟨X, mX, sbX, μPl, H, nH, iH, cH, e, π, hPl, fun hφ g ↦
    hPl.eval_eq_integral_operatorTrace_comp_inv_of_isLocallyProfinite hLP hφ g⟩

end MegatheoremCorollaries

end TopologicalGroup
