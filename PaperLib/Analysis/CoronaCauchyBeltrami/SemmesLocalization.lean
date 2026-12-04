module

public import PaperLib.Analysis.Complex.GehringReverseHolder
public import PaperLib.Analysis.Complex.UniformTWB
public import PaperLib.Analysis.Complex.PlanarCauchyPompeiu
public import PaperLib.Analysis.Complex.CoronaLocalization
import PaperLib.Analysis.CoronaCauchyBeltrami.GehringReverseHolder
import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesLocalizationProof.CauchyRepresentation
import PaperLib.Analysis.CoronaCauchyBeltrami.TwbChordArc
import PaperLib.Analysis.CoronaCauchyBeltrami.VitushkinLocalization

/-!
# Gehring Higher Integrability, TWB Chord-Arc Regularity, Semmes Jump, and Gamelin Localization

This leaf module proves the four canonical missing-pillar theorems under standard Lean axioms,
complementing the base-case witnesses and hypothesis-sharpness counterexamples proved under
standard Lean axioms in `PaperLib.Analysis.Complex.*`:

1. **Gehring higher integrability** (`Complex.gehring_quasiconformal_higherIntegrability`, Gehring
   1973): every analytic $K$-quasiconformal homeomorphism on an open planar domain satisfies
   Gehring's reverse Hölder Jacobian inequality with exponent $p > 1$ and constant $C_G > 0$
   depending only on $K \ge 1$.
2. **Teichmüller–Wittich–Belinskii bi-Lipschitz chord-arc regularity**
   (`Complex.teichmullerWittichBelinskii_biLipschitz_chordArc`, Teichmüller 1938; Wittich 1948;
   Belinskiĭ 1954; Gutlyanskiĭ–Martio 2001): every compactly supported $k$-Beltrami solution
   $\rho$ conformal at $\infty$ whose dilatation $\mu$ satisfies uniform TWB real-axis
   integrability is bi-Lipschitz and complex-differentiable with nonvanishing derivative along
   $\mathbb{R}$, and $\rho(\mathbb{R})$ admits a chord-arc curve parameterization.
3. **Semmes's Beltrami–Cauchy jump representation**
   (`Complex.semmes_beltrami_cauchyRepresentation`, Semmes 1988): under uniform singular-integral
   TWB integrability, every $F \in H^\infty(E^c)$ for compact $E \subseteq \rho(\mathbb{R})$ of
   positive $\mathcal{H}^1$-measure admits a bounded Cauchy jump decomposition pulled back along
   $\rho$ to $\tilde g \in H^\infty((\rho^{-1}(E))^c)$ with uniformly bounded sup-norm and exact
   planar Cauchy–Pompeiu residual
   $(F \circ \rho) - \tilde g = \mathcal{P}(\mu \, \partial_z(F \circ \rho))$.
4. **Gamelin's corona localization theorem** (`Complex.gamelin_corona_localization`, Gamelin 1970):
   every compact $K \subseteq \mathbb{C}$ that is locally corona solvable at each $\zeta \in K$
   admits global corona Bézout solutions on $K^c$ for all $\delta$-corona $n$-tuples.

From these four pillars we derive unconditional consequences under standard Lean axioms:
unconditional $L^{2p}$ integrability and uniform $k$-dependent quantitative $L^{2p}$
Wirtinger derivative bounds; Ahlfors–David $1$-regularity, positive-length Denjoy pullback, and
uniform $L^p$ Cauchy singular integral boundedness on $\rho(\mathbb{R})$; explicit Cauchy–Pompeiu
residual norm bounds for Semmes pullbacks; and rescaled unnormalized and disjoint-union corona
Bézout solvability.

## Main declarations

- `Complex.gehring_quasiconformal_higherIntegrability`,
  `Complex.exists_satisfiesGehringReverseHolder_of_isCompactBeltramiSolution`,
  `Complex.exists_integrableOn_rpow_planarWirtingerDeriv_of_isCompactBeltramiSolution`,
  `Complex.exists_rpow_integral_planarWirtingerDeriv_le_of_isCompactBeltramiSolution`: Gehring
  higher integrability and unconditional $L^{2p}$ derivative estimates for Beltrami solutions.
- `Complex.teichmullerWittichBelinskii_biLipschitz_chordArc`,
  `Complex.isAhlforsDavidOneRegularSet_qcRealCurve_of_uniformTWB`,
  `Complex.isRealDenjoyCompact_preimage_of_uniformTWB`,
  `Complex.exists_isTruncatedCauchyLpBounded_qcRealCurve_of_uniformTWB`: TWB bi-Lipschitz
  chord-arc regularity, Ahlfors–David $1$-regularity, Lavrentiev–Pommerenke positive-length
  Denjoy pullback, and uniform $L^p$ Cauchy integral boundedness on $\rho(\mathbb{R})$.
- `Complex.semmes_beltrami_cauchyRepresentation`,
  `Complex.exists_semmes_cauchy_jump_pullback_norm_le`: Semmes's Beltrami–Cauchy jump
  representation and explicit Cauchy–Pompeiu residual norm bound.
- `Complex.gamelin_corona_localization`,
  `Complex.exists_bezout_of_forall_isLocallyCoronaSolvableAt`,
  `Complex.hasCoronaBezoutSolutionOn_union_of_disjoint`,
  `Complex.hasCoronaBezoutSolutionOn_union_of_ballSeparated`: Gamelin's corona localization
  theorem, rescaled unnormalized Bézout solvability, and disjoint-union corona solvability.
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

namespace Complex

open PaperLib.Complex

/-! ### 1. Gehring Higher Integrability and Unconditional $L^{2p}$ Derivative Bounds -/

section GehringHigherIntegrability

/-- **Gehring higher-integrability theorem** (Gehring 1973, *Acta Math.* 130, 265–277): for every
quasiconformal dilatation bound $K \ge 1$, there exist an exponent $p > 1$ and a constant
$C_G > 0$ depending only on $K$ such that every analytic $K$-quasiconformal homeomorphism
$f : \Omega \to \Omega'$ on an open planar domain $\Omega \subseteq \mathbb{C}$ satisfies Gehring's
reverse Hölder Jacobian inequality `SatisfiesGehringReverseHolder p C_G f Ω`. -/
theorem gehring_quasiconformal_higherIntegrability {K : ℝ} (hK : 1 ≤ K) :
    ∃ p C_G : ℝ, 1 < p ∧ 0 < C_G ∧
      ∀ (Ω Ω' : Set ℂ), IsOpen Ω → ∀ f : ℂ → ℂ,
        IsQuasiconformalHomeomorphOn K f Ω Ω' → SatisfiesGehringReverseHolder p C_G f Ω :=
  gehring_quasiconformal_higherIntegrability_proved hK

/-- Every compactly supported $k$-Beltrami solution $\rho : \mathbb{C} \simeq \mathbb{C}$
satisfies Gehring's reverse Hölder Jacobian inequality on $\mathbb{C}$ for some $p > 1$ and
$C_G > 0$. -/
theorem exists_satisfiesGehringReverseHolder_of_isCompactBeltramiSolution
    {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ} (hρ : IsCompactBeltramiSolution k μ ρ) :
    ∃ p C_G : ℝ, 1 < p ∧ 0 < C_G ∧ SatisfiesGehringReverseHolder p C_G ρ Set.univ := by
  have hk : IsBeltramiCoeff k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
  obtain ⟨p, C_G, hp, hCG, hG⟩ :=
    gehring_quasiconformal_higherIntegrability (one_le_maximalDilatation hk)
  exact ⟨p, C_G, hp, hCG, hG Set.univ Set.univ isOpen_univ ρ hρ.isQuasiconformalHomeomorphOn⟩

/-- Unconditional higher $L^{2p}$ integrability of the Wirtinger derivative $\partial_z \rho$ on
every closed axis-parallel square $Q(z_0, \ell)$ for any compactly supported $k$-Beltrami solution
$\rho$. -/
theorem exists_integrableOn_rpow_planarWirtingerDeriv_of_isCompactBeltramiSolution
    {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ} (hρ : IsCompactBeltramiSolution k μ ρ) :
    ∃ p : ℝ, 1 < p ∧ ∀ (z₀ : ℂ) (ℓ : ℝ),
      IntegrableOn (fun z : ℂ ↦ ‖planarWirtingerDeriv ρ z‖ ^ (2 * p))
        (axisSquare z₀ ℓ) volume := by
  obtain ⟨p, _, hp, _, hG⟩ :=
    exists_satisfiesGehringReverseHolder_of_isCompactBeltramiSolution hρ
  exact ⟨p, hp, fun z₀ ℓ ↦
    integrableOn_rpow_planarWirtingerDeriv_of_satisfiesGehringReverseHolder hρ hG z₀ ℓ⟩

/-- Unconditional uniform $L^{2p}$ quantitative Wirtinger derivative estimate depending only on
the Beltrami bound $k \in [0, 1)$: there exist $p > 1$ and $C_G > 0$ depending only on $k$ such
that for every compactly supported $k$-Beltrami solution $\rho$ and every square $Q = Q(z_0, \ell)$
($\ell > 0$) with $\int_Q J_\rho \le \mathcal{L}^2(\rho(Q))$,
$\bigl(\int_Q \|\partial_z \rho\|^{2p}\bigr)^{1/(2p)} \le (1 - k^2)^{-1/2} C_G^{1/2}
\ell^{1/p - 1} \mathcal{L}^2(\rho(Q))^{1/2}$. -/
theorem exists_rpow_integral_planarWirtingerDeriv_le_of_isCompactBeltramiSolution
    {k : ℝ} (hk : IsBeltramiCoeff k) :
    ∃ p C_G : ℝ, 1 < p ∧ 0 < C_G ∧
      ∀ (μ : ℂ → ℂ) (ρ : ℂ ≃ₜ ℂ), IsCompactBeltramiSolution k μ ρ →
        ∀ (z₀ : ℂ) (ℓ : ℝ), 0 < ℓ →
          (∫ z in axisSquare z₀ ℓ, complexJacobian ρ z ≤
            volume.real (ρ '' axisSquare z₀ ℓ)) →
          (∫ z in axisSquare z₀ ℓ, ‖planarWirtingerDeriv ρ z‖ ^ (2 * p)) ^
              (1 / (2 * p)) ≤
            (1 - k ^ 2) ^ (-(1 / 2 : ℝ)) * C_G ^ (1 / 2 : ℝ) * ℓ ^ (1 / p - 1) *
              (volume.real (ρ '' axisSquare z₀ ℓ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨p, C_G, hp, hCG, hG⟩ :=
    gehring_quasiconformal_higherIntegrability (one_le_maximalDilatation hk)
  exact ⟨p, C_G, hp, hCG, fun _ ρ hρ _ _ hℓ harea ↦
    rpow_integral_planarWirtingerDeriv_le_of_satisfiesGehringReverseHolder hρ
      (hG Set.univ Set.univ isOpen_univ ρ hρ.isQuasiconformalHomeomorphOn) hℓ harea⟩

end GehringHigherIntegrability

/-! ### 2. TWB Bi-Lipschitz Chord-Arc Regularity, Denjoy Pullback, and David $L^p$ Cauchy Bounds -/

section TWBChordArcAndLavrentievPommerenke

/-- **Teichmüller–Wittich–Belinskii bi-Lipschitz chord-arc theorem** (Teichmüller 1938;
Wittich 1948; Belinskiĭ 1954; Gutlyanskiĭ–Martio 2001, *Conform. Geom. Dyn.* 5, 6–20): if
$\rho : \mathbb{C} \simeq \mathbb{C}$ is a compactly supported $k$-Beltrami solution conformal at
$\infty$ for a dilatation $\mu$ satisfying uniform TWB real-axis integrability, then there exists
$L \ge 1$ such that $\rho|_{\mathbb{R}}$ is $L$-bi-Lipschitz, $\rho$ is complex-differentiable with
nonvanishing derivative at every $t \in \mathbb{R}$, and $\rho(\mathbb{R})$ admits an $L$-chord-arc
curve parameterization. -/
theorem teichmullerWittichBelinskii_biLipschitz_chordArc
    {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformTWB μ) :
    ∃ L : ℝ, 1 ≤ L ∧
      (∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖ ∧
        ‖ρ s - ρ t‖ ≤ L * |s - t|) ∧
      (∀ t : ℝ, DifferentiableAt ℂ ρ (t : ℂ) ∧ deriv ρ (t : ℂ) ≠ 0) ∧
      ∃ γ : ℝ → ℂ, IsChordArcCurveParam L γ ∧
        Set.range γ = ρ '' (Complex.ofReal '' Set.univ) :=
  teichmullerWittichBelinskii_biLipschitz_chordArc_proof hρ hTWB

/-- Under uniform TWB integrability, the quasiconformal real curve $\rho(\mathbb{R})$ is an
Ahlfors–David $1$-regular set in $\mathbb{C}$ for some regularity constant $D \ge 1$. -/
theorem isAhlforsDavidOneRegularSet_qcRealCurve_of_uniformTWB
    {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformTWB μ) :
    ∃ D : ℝ, 1 ≤ D ∧
      IsAhlforsDavidOneRegularSet D (ρ '' (Complex.ofReal '' Set.univ)) := by
  obtain ⟨L, hL, _, _, γ, hγ, hrange⟩ :=
    teichmullerWittichBelinskii_biLipschitz_chordArc hρ hTWB
  refine ⟨2 * L ^ 2, by nlinarith, ?_⟩
  rw [← hrange]
  exact isAhlforsDavidOneRegularSet_of_isChordArcCurveParam hγ

/-- **Lavrentiev–Pommerenke positive-length pullback**: under uniform TWB integrability, the
preimage $\rho^{-1}(E)$ of any compact set $E \subseteq \rho(\mathbb{R})$ with
$\mathcal{H}^1(E) > 0$ is a compact real Denjoy boundary set
(`IsRealDenjoyCompact (ρ ⁻¹' E)`). -/
theorem isRealDenjoyCompact_preimage_of_uniformTWB
    {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformTWB μ)
    {E : Set ℂ} (hE_comp : IsCompact E) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ))
    (hE_pos : 0 < (μH[1] : Measure ℂ) E) :
    IsRealDenjoyCompact (ρ ⁻¹' E) := by
  have hsub_real : ρ ⁻¹' E ⊆ Complex.ofReal '' Set.univ := by
    intro z hz
    rcases hE_sub hz with ⟨w, hw, hwz⟩
    exact ρ.injective hwz ▸ hw
  obtain ⟨L, hL, hbi, _, _⟩ := teichmullerWittichBelinskii_biLipschitz_chordArc hρ hTWB
  have hlip : LipschitzOnWith (Real.toNNReal L) ρ (ρ ⁻¹' E) := by
    intro z₁ hz₁ z₂ hz₂
    rcases hsub_real hz₁ with ⟨s, _, rfl⟩
    rcases hsub_real hz₂ with ⟨t, _, rfl⟩
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal L (zero_le_one.trans hL), ← ENNReal.ofReal_mul (zero_le_one.trans hL)]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [dist_eq_norm, ← Complex.ofReal_sub] using (hbi s t).2
  have hmeas_le := hlip.hausdorffMeasure_image_le zero_le_one
  rw [Set.image_preimage_eq E ρ.surjective, ENNReal.rpow_one] at hmeas_le
  have hpos : 0 < (μH[1] : Measure ℂ) (ρ ⁻¹' E) := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    rw [h0, mul_zero, nonpos_iff_eq_zero] at hmeas_le
    exact hE_pos.ne' hmeas_le
  exact ⟨ρ.isCompact_preimage.mpr hE_comp, hsub_real, hpos⟩

/-- Uniform $L^p$ boundedness ($1 < p$) of the truncated Cauchy singular integral on the
quasiconformal real curve $\rho(\mathbb{R})$ under uniform TWB integrability, combining TWB
chord-arc regularity with David's theorem `Complex.david_cauchyIntegral_Lp_bounded_chordArc`. -/
theorem exists_isTruncatedCauchyLpBounded_qcRealCurve_of_uniformTWB
    {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformTWB μ)
    {p : ℝ} (hp : 1 < p) :
    ∃ B : ℝ≥0,
      IsTruncatedCauchyLpBounded (ρ '' (Complex.ofReal '' Set.univ)) (ENNReal.ofReal p) B := by
  obtain ⟨L, hL, _, _, γ, hγ, hrange⟩ :=
    teichmullerWittichBelinskii_biLipschitz_chordArc hρ hTWB
  obtain ⟨B, hB⟩ := david_cauchyIntegral_Lp_bounded_chordArc hL hp
  exact ⟨B, hrange ▸ hB γ hγ⟩

end TWBChordArcAndLavrentievPommerenke

/-! ### 3. Semmes Beltrami–Cauchy Jump Representation and Residual Norm Bounds -/

section SemmesCauchyRepresentation

/-- **Semmes's Beltrami–Cauchy jump representation theorem** (Semmes 1988, *Trans. Amer. Math.
Soc.* 306(1), 233–263): for every compactly supported $k$-Beltrami solution
$\rho : \mathbb{C} \simeq \mathbb{C}$ conformal at $\infty$ for a dilatation $\mu$ satisfying
uniform singular-integral TWB real-axis integrability, and every compact
$E \subseteq \rho(\mathbb{R})$ with $\mathcal{H}^1(E) > 0$, there exists $C_S \ge 1$ such that
every $F \in H^\infty(E^c)$ admits a bounded Cauchy decomposition $(F, \varphi_F, F(\infty))$
across $E$ and a pullback holomorphic function $\tilde g \in H^\infty((\rho^{-1}(E))^c)$ with
bounded Cauchy decomposition $(\tilde g, \psi_F, F(\infty))$ for the unit-tangent-rotated pullback
jump density $\psi_F(z) = \varphi_F(\rho(z)) \cdot \|\rho'(z)\| / \rho'(z)$, uniform norm bound
$\|\tilde g\|_{H^\infty} \le C_S \|F\|_{H^\infty}$, and exact planar Cauchy–Pompeiu identity
$(F \circ \rho)(z_0) - \tilde g(z_0) = \mathcal{P}(\mu \, \partial_z(F \circ \rho))(z_0)$ for
every $z_0 \in (\rho^{-1}(E))^c$. -/
theorem semmes_beltrami_cauchyRepresentation {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformSingularTWB μ)
    {E : Set ℂ} (hE_comp : IsCompact E) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ))
    (hE_pos : 0 < (μH[1] : Measure ℂ) E) :
    ∃ C_S : ℝ, 1 ≤ C_S ∧
      ∀ F : ℂ → ℂ, IsBoundedHolomorphicOn Eᶜ F →
        ∃ φ_F g_tilde : ℂ → ℂ,
          HasBoundedCauchyDecomposition E F φ_F (limitAtInfty F) ∧
          IsBoundedHolomorphicOn (ρ ⁻¹' E)ᶜ g_tilde ∧
          HasBoundedCauchyDecomposition (ρ ⁻¹' E) g_tilde
            (fun z : ℂ ↦ φ_F (ρ z) * ((‖deriv (ρ : ℂ → ℂ) z‖ : ℂ) / deriv (ρ : ℂ → ℂ) z))
            (limitAtInfty F) ∧
          BoundedHolomorphicAlg.supNorm (ρ ⁻¹' E)ᶜ g_tilde ≤
            C_S * BoundedHolomorphicAlg.supNorm Eᶜ F ∧
          ∀ z₀ ∈ (ρ ⁻¹' E)ᶜ,
            Integrable
              (fun z : ℂ ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z / (z - z₀)) volume ∧
            (F ∘ ρ) z₀ - g_tilde z₀ =
              planarCauchyPompeiu (fun z ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z) z₀ :=
  semmes_beltrami_cauchyRepresentation_proof hρ hTWB hE_comp hE_sub hE_pos

/-- Explicit sup-norm and Cauchy–Pompeiu residual norm bound for Semmes's pullback holomorphic
approximation: under uniform singular-integral TWB integrability, for every $F \in H^\infty(E^c)$
the Semmes pullback $\tilde g \in H^\infty((\rho^{-1}(E))^c)$ satisfies
$\|\tilde g\|_{H^\infty} \le C_S \|F\|_{H^\infty}$ and, at every $z_0 \in (\rho^{-1}(E))^c$,
$\|(F \circ \rho)(z_0) - \tilde g(z_0)\| \le \pi^{-1} \int_{\mathbb{C}}
\|\mu(z) \, \partial_z(F \circ \rho)(z)\| / \|z - z_0\|\, dA(z)$ with integrable integrand. -/
theorem exists_semmes_cauchy_jump_pullback_norm_le
    {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformSingularTWB μ)
    {E : Set ℂ} (hE_comp : IsCompact E) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ))
    (hE_pos : 0 < (μH[1] : Measure ℂ) E) :
    ∃ C_S : ℝ, 1 ≤ C_S ∧
      ∀ F : ℂ → ℂ, IsBoundedHolomorphicOn Eᶜ F →
        ∃ φ_F g_tilde : ℂ → ℂ,
          HasBoundedCauchyDecomposition E F φ_F (limitAtInfty F) ∧
          IsBoundedHolomorphicOn (ρ ⁻¹' E)ᶜ g_tilde ∧
          HasBoundedCauchyDecomposition (ρ ⁻¹' E) g_tilde
            (fun z : ℂ ↦ φ_F (ρ z) * ((‖deriv (ρ : ℂ → ℂ) z‖ : ℂ) / deriv (ρ : ℂ → ℂ) z))
            (limitAtInfty F) ∧
          BoundedHolomorphicAlg.supNorm (ρ ⁻¹' E)ᶜ g_tilde ≤
            C_S * BoundedHolomorphicAlg.supNorm Eᶜ F ∧
          ∀ z₀ ∈ (ρ ⁻¹' E)ᶜ,
            Integrable
              (fun z : ℂ ↦
                ‖μ z * planarWirtingerDeriv (F ∘ ρ) z‖ / ‖z - z₀‖) volume ∧
            ‖(F ∘ ρ) z₀ - g_tilde z₀‖ ≤
              Real.pi⁻¹ *
                ∫ z : ℂ, ‖μ z * planarWirtingerDeriv (F ∘ ρ) z‖ / ‖z - z₀‖ := by
  obtain ⟨C_S, hCS, hrep⟩ :=
    semmes_beltrami_cauchyRepresentation hρ hTWB hE_comp hE_sub hE_pos
  refine ⟨C_S, hCS, fun F hF ↦ ?_⟩
  obtain ⟨φ_F, g_tilde, hdecF, hg_hol, hdecg, hsup, hres⟩ := hrep F hF
  refine ⟨φ_F, g_tilde, hdecF, hg_hol, hdecg, hsup, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨hint, heq⟩ := hres z₀ hz₀
  refine ⟨hint.norm.congr (Eventually.of_forall fun z ↦ norm_div _ _), ?_⟩
  rw [heq]
  exact norm_planarCauchyPompeiu_le (fun z ↦ μ z * planarWirtingerDeriv (F ∘ ρ) z) z₀

end SemmesCauchyRepresentation

/-! ### 4. Gamelin Corona Localization, Rescaling, and Disjoint-Union Corollaries -/

section GamelinLocalization

/-- **Gamelin's corona localization theorem** (Gamelin 1970, *Pacific J. Math.* 34, 73–81): if
$K \subseteq \mathbb{C}$ is compact and locally corona solvable at every point $\zeta \in K$, then
for every $n \ge 1$, every $\delta > 0$, and every $\delta$-corona $n$-tuple $f$ on $K^c$, there
exists $C \ge 0$ such that $f$ admits a $C$-bounded corona Bézout solution on $K^c$. -/
theorem gamelin_corona_localization {K : Set ℂ} (hK : IsCompact K)
    (hloc : ∀ ζ ∈ K, IsLocallyCoronaSolvableAt K ζ) {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ} (hf : IsCoronaTupleOn Kᶜ δ f) :
    ∃ C : ℝ, HasCoronaBezoutSolutionOn Kᶜ C f :=
  gamelin_corona_localization_proof hK hloc hn hδ hf

/-- Rescaled unnormalized corona Bézout solvability on locally corona solvable compact complements:
if $K \subseteq \mathbb{C}$ is compact and locally corona solvable at every $\zeta \in K$, then
any $n$-tuple $f_1, \dots, f_n \in H^\infty(K^c)$ ($n \ge 1$) satisfying
$\max_{1 \le j \le n} \|f_j(z)\| \ge \delta > 0$ on $K^c$ (without assuming $\|f_j(z)\| \le 1$)
admits $g_1, \dots, g_n \in H^\infty(K^c)$ with $\sum_{j=1}^n f_j(z) g_j(z) = 1$ on $K^c$. -/
theorem exists_bezout_of_forall_isLocallyCoronaSolvableAt {K : Set ℂ} (hK : IsCompact K)
    (hloc : ∀ ζ ∈ K, IsLocallyCoronaSolvableAt K ζ) {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ}
    (hhol : ∀ j : Fin n, IsBoundedHolomorphicOn Kᶜ (f j))
    (hlow : ∀ z ∈ Kᶜ, ∃ j : Fin n, δ ≤ ‖f j z‖) :
    ∃ g : Fin n → ℂ → ℂ, (∀ j : Fin n, IsBoundedHolomorphicOn Kᶜ (g j)) ∧
      ∀ z ∈ Kᶜ, ∑ j : Fin n, f j z * g j z = 1 :=
  exists_bezout_of_forall_isCoronaTupleOn hn hδ hhol hlow fun _ hδ' _ hf' ↦
    gamelin_corona_localization hK hloc hn hδ' hf'

/-- Gamelin corona solvability on a disjoint union of two compact sets: if $K_1, K_2 \subseteq
\mathbb{C}$ are disjoint compact sets and each $K_i$ is locally corona solvable on arbitrarily
small closed balls around every $\zeta \in K_i$, then every $\delta$-corona $n$-tuple on
$(K_1 \cup K_2)^c$ admits a global corona Bézout solution. -/
theorem hasCoronaBezoutSolutionOn_union_of_disjoint {K₁ K₂ : Set ℂ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂)
    (hloc₁ : ∀ ζ ∈ K₁, ∀ r₀ : ℝ, 0 < r₀ → ∃ r : ℝ, 0 < r ∧ r < r₀ ∧
      ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ → ∀ f : Fin n → ℂ → ℂ,
        IsCoronaTupleOn (Metric.closedBall ζ r ∩ K₁)ᶜ δ f →
          ∃ C : ℝ, HasCoronaBezoutSolutionOn (Metric.closedBall ζ r ∩ K₁)ᶜ C f)
    (hloc₂ : ∀ ζ ∈ K₂, ∀ r₀ : ℝ, 0 < r₀ → ∃ r : ℝ, 0 < r ∧ r < r₀ ∧
      ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ → ∀ f : Fin n → ℂ → ℂ,
        IsCoronaTupleOn (Metric.closedBall ζ r ∩ K₂)ᶜ δ f →
          ∃ C : ℝ, HasCoronaBezoutSolutionOn (Metric.closedBall ζ r ∩ K₂)ᶜ C f)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ}
    (hf : IsCoronaTupleOn (K₁ ∪ K₂)ᶜ δ f) :
    ∃ C : ℝ, HasCoronaBezoutSolutionOn (K₁ ∪ K₂)ᶜ C f := by
  have hloc_side : ∀ {A B : Set ℂ}, IsCompact B → Disjoint A B →
      (∀ ζ ∈ A, ∀ r₀ : ℝ, 0 < r₀ → ∃ r : ℝ, 0 < r ∧ r < r₀ ∧
        ∀ (m : ℕ), 0 < m → ∀ (ε : ℝ), 0 < ε → ∀ g : Fin m → ℂ → ℂ,
          IsCoronaTupleOn (Metric.closedBall ζ r ∩ A)ᶜ ε g →
            ∃ C : ℝ, HasCoronaBezoutSolutionOn (Metric.closedBall ζ r ∩ A)ᶜ C g) →
      ∀ ζ ∈ A, IsLocallyCoronaSolvableAt (A ∪ B) ζ := by
    intro A B hB hd hlocA ζ hζ
    have hζB : ζ ∉ B := hd.notMem_of_mem_left hζ
    obtain ⟨R, hR_pos, hball⟩ := Metric.isOpen_iff.mp hB.isClosed.isOpen_compl ζ hζB
    obtain ⟨r, hr_pos, hrR, hsol⟩ := hlocA ζ hζ R hR_pos
    have hinter : Metric.closedBall ζ r ∩ (A ∪ B) = Metric.closedBall ζ r ∩ A := by
      rw [Set.inter_union_distrib_left]
      have hemp : Metric.closedBall ζ r ∩ B = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz_cb, hzB⟩ ↦
          hball (Metric.closedBall_subset_ball hrR hz_cb) hzB
      rw [hemp, Set.union_empty]
    refine ⟨r, hr_pos, ?_⟩
    simpa only [hinter] using hsol
  refine gamelin_corona_localization (hK₁.union hK₂) (fun ζ hζ ↦ ?_) hn hδ hf
  rcases hζ with hζ₁ | hζ₂
  · exact hloc_side hK₂ hdisj hloc₁ ζ hζ₁
  · rw [Set.union_comm]
    exact hloc_side hK₁ hdisj.symm hloc₂ ζ hζ₂

/-- Global corona solvability on a ball-separated union of two compact sets: if $K_1, K_2
\subseteq \mathbb{C}$ are compact sets such that every $\zeta \in K_1$ lies in a closed ball
containing $K_1$ and disjoint from $K_2$ (and symmetrically for $K_2$), and both $K_1^c$ and
$K_2^c$ admit corona Bézout solutions for all $(n, \delta)$, then every $\delta$-corona $n$-tuple
on $(K_1 \cup K_2)^c$ admits a global corona Bézout solution. -/
theorem hasCoronaBezoutSolutionOn_union_of_ballSeparated {K₁ K₂ : Set ℂ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hsep₁ : ∀ ζ ∈ K₁, ∃ r : ℝ, 0 < r ∧ K₁ ⊆ Metric.closedBall ζ r ∧
      Disjoint (Metric.closedBall ζ r) K₂)
    (hsep₂ : ∀ ζ ∈ K₂, ∃ r : ℝ, 0 < r ∧ K₂ ⊆ Metric.closedBall ζ r ∧
      Disjoint (Metric.closedBall ζ r) K₁)
    (hsol₁ : ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ → ∀ f : Fin n → ℂ → ℂ,
      IsCoronaTupleOn K₁ᶜ δ f → ∃ C : ℝ, HasCoronaBezoutSolutionOn K₁ᶜ C f)
    (hsol₂ : ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ → ∀ f : Fin n → ℂ → ℂ,
      IsCoronaTupleOn K₂ᶜ δ f → ∃ C : ℝ, HasCoronaBezoutSolutionOn K₂ᶜ C f)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ}
    (hf : IsCoronaTupleOn (K₁ ∪ K₂)ᶜ δ f) :
    ∃ C : ℝ, HasCoronaBezoutSolutionOn (K₁ ∪ K₂)ᶜ C f := by
  have hloc_side : ∀ {A B : Set ℂ},
      (∀ ζ ∈ A, ∃ r : ℝ, 0 < r ∧ A ⊆ Metric.closedBall ζ r ∧
        Disjoint (Metric.closedBall ζ r) B) →
      (∀ (m : ℕ), 0 < m → ∀ (ε : ℝ), 0 < ε → ∀ g : Fin m → ℂ → ℂ,
        IsCoronaTupleOn Aᶜ ε g → ∃ C : ℝ, HasCoronaBezoutSolutionOn Aᶜ C g) →
      ∀ ζ ∈ A, IsLocallyCoronaSolvableAt (A ∪ B) ζ := by
    intro A B hsep hsol ζ hζ
    obtain ⟨r, hr_pos, hsub, hd⟩ := hsep ζ hζ
    have hinter : Metric.closedBall ζ r ∩ (A ∪ B) = A := by
      rw [Set.inter_union_distrib_left, Set.inter_eq_right.mpr hsub,
        Set.disjoint_iff_inter_eq_empty.mp hd, Set.union_empty]
    refine ⟨r, hr_pos, ?_⟩
    simpa only [hinter] using hsol
  refine gamelin_corona_localization (hK₁.union hK₂) (fun ζ hζ ↦ ?_) hn hδ hf
  rcases hζ with hζ₁ | hζ₂
  · exact hloc_side hsep₁ hsol₁ ζ hζ₁
  · rw [Set.union_comm]
    exact hloc_side hsep₂ hsol₂ ζ hζ₂

end GamelinLocalization

end Complex

end
