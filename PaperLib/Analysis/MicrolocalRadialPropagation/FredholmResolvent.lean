module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import PaperLib.Analysis.Fredholm.AnalyticResolvent
public import TauCeti.Analysis.Fredholm.Adjoint

import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Fredholm.Transpose
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Mellin Strips, Coercive Fredholm Duality, and Meromorphic Resolvent Synthesis

Functional-analytic and spectral-strip infrastructure for microlocal radial propagation under
standard Lean axioms:

1. **Mellin radial thresholds, horizontal strips, and partition gluing (`PaperLib.Microlocal`)**:
   radial threshold $\tfrac{1}{2} + \mathrm{Im}\,\sigma$ (`radialThreshold`), open connected
   horizontal strip $\mathbb{C}_{s_+, s_-}$ (`mellinHorizontalStrip`), and finite operator
   partition-of-unity coercive gluing (`coercive_estimate_of_partition`).
2. **Peetre semi-Fredholm and coercive Fredholm duality (`PaperLib.ContinuousLinearMap`)**:
   Peetre's compact-error semi-Fredholm theorem
   (`finiteDimensional_ker_and_isClosed_range_of_compact_estimate`), and unconditional Hilbert
   adjoint and Banach transpose coercive Fredholm and opposite-index duality theorems
   (`isFredholm_and_index_adjoint_of_compact_estimates`,
   `isFredholm_and_index_precomp_of_compact_estimates`).
3. **Meromorphic Fredholm resolvents and unconditional high-energy synthesis
   (`PaperLib.Microlocal`)**: bundled meromorphic Fredholm resolvents
   (`MeromorphicFredholmResolvent`), construction from a single bijective point via
   `PaperLib.ContinuousLinearMap.analytic_fredholm_dichotomy`
   (`MeromorphicFredholmResolvent.ofBijective`,
   `exists_meromorphicFredholmResolvent_of_bijective`),
   and unconditional high-energy $O((1 + |\mathrm{Re}\,\sigma|)^{-1})$ resolvent synthesis and
   sub-strip pole finiteness (`high_energy_resolvent`, `finite_poles_in_strip`).

## Main definitions

- `PaperLib.Microlocal.radialThreshold`, `PaperLib.Microlocal.mellinHorizontalStrip`: radial
  regularity threshold and horizontal Mellin strip $\mathbb{C}_{s_+, s_-}$.
- `PaperLib.Microlocal.MeromorphicFredholmResolvent`,
  `PaperLib.Microlocal.MeromorphicFredholmResolvent.ofBijective`: genuine meromorphic Fredholm
  resolvent bundle and its construction from holomorphic Fredholm families with one bijective fiber.

## Main results

- `PaperLib.Microlocal.isOpen_mellinHorizontalStrip`,
  `PaperLib.Microlocal.convex_mellinHorizontalStrip`,
  `PaperLib.Microlocal.isConnected_mellinHorizontalStrip`: topological and geometric properties of
  $\mathbb{C}_{s_+, s_-}$.
- `PaperLib.Microlocal.coercive_estimate_of_partition`: coercive estimate glued from a finite
  linear partition of unity.
- `PaperLib.ContinuousLinearMap.finiteDimensional_ker_and_isClosed_range_of_compact_estimate`,
  `PaperLib.ContinuousLinearMap.isFredholm_and_index_adjoint_of_compact_estimates`,
  `PaperLib.ContinuousLinearMap.isFredholm_and_index_precomp_of_compact_estimates`: Peetre
  semi-Fredholm bound and Hilbert-adjoint / Banach-transpose Fredholm duality.
- `PaperLib.Microlocal.exists_meromorphicFredholmResolvent_of_bijective`,
  `PaperLib.Microlocal.high_energy_resolvent`, `PaperLib.Microlocal.finite_poles_in_strip`:
  unconditional meromorphic Fredholm resolvent synthesis, high-energy resolvent bounds, and
  sub-strip pole finiteness.

## References

- J. Peetre, *Another approach to elliptic boundary problems*, Comm. Pure Appl. Math. **14**
  (1961), 711–731.
- I. C. Gohberg and E. I. Sigal, *An operator generalization of the logarithmic residue theorem and
  the theorem of Rouché*, Math. USSR-Sb. **13** (1971), 603–625,
  doi:10.1070/sm1971v013n04abeh003702.
- R. B. Melrose, *Transformation of boundary problems*, Acta Math. **147** (1981), 149–236,
  doi:10.1007/bf02392873.
- R. Mazzeo, *Elliptic theory of differential edge operators I*, Comm. Partial Differential
  Equations **16** (1991), 1615–1664, doi:10.1080/03605309108820815.
- R. B. Melrose, *The Atiyah-Patodi-Singer Index Theorem*, CRC Press (1993),
  doi:10.1201/9781439864609.
- A. Vasy, *Microlocal analysis of asymptotically hyperbolic and Kerr-de Sitter spaces (with an
  appendix by Semyon Dyatlov)*, Invent. Math. **194** (2013), 381–513,
  doi:10.1007/s00222-012-0446-8.
- S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances*, Graduate Studies in
  Mathematics, vol. 200, AMS (2019), doi:10.1090/gsm/200.
-/

public section

namespace PaperLib

namespace Microlocal

/-- Radial regularity threshold $\tfrac{1}{2} + \mathrm{Im}\,\sigma$ at $\sigma \in \mathbb{C}$. -/
@[expose] noncomputable def radialThreshold (σ : ℂ) : ℝ := 1 / 2 + σ.im

/-- Reflection of `radialThreshold` under $\sigma \mapsto \overline{\sigma} - i$. -/
@[simp] theorem radialThreshold_conj_sub_I (σ : ℂ) :
    radialThreshold (starRingEnd ℂ σ - Complex.I) = -radialThreshold σ := by
  dsimp only [radialThreshold]
  simp only [Complex.sub_im, Complex.conj_im, Complex.I_im]
  ring

/-- Open horizontal Mellin strip $\mathbb{C}_{s_+, s_-} = \{\sigma \in \mathbb{C} \mid s_+ <
\tfrac{1}{2} + \mathrm{Im}\,\sigma < s_-\}$. -/
@[expose] noncomputable def mellinHorizontalStrip (sPlus sMinus : ℝ) : Set ℂ :=
  {σ : ℂ | sPlus < radialThreshold σ ∧ radialThreshold σ < sMinus}

/-- Membership characterization for `mellinHorizontalStrip`. -/
lemma mem_mellinHorizontalStrip_iff (sPlus sMinus : ℝ) (σ : ℂ) :
    σ ∈ mellinHorizontalStrip sPlus sMinus ↔
      sPlus < radialThreshold σ ∧ radialThreshold σ < sMinus := Iff.rfl

/-- Nonemptiness characterization: $\mathbb{C}_{s_+, s_-}$ is nonempty iff $s_+ < s_-$. -/
@[simp] theorem mellinHorizontalStrip_nonempty_iff (sPlus sMinus : ℝ) :
    (mellinHorizontalStrip sPlus sMinus).Nonempty ↔ sPlus < sMinus := by
  refine ⟨fun ⟨_, hσ⟩ ↦ hσ.1.trans hσ.2, fun hlt ↦ ⟨((sPlus + sMinus - 1) / 2 : ℝ) * Complex.I, ?_⟩⟩
  dsimp only [mellinHorizontalStrip, radialThreshold, Set.mem_ofPred_eq]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
    mul_one, zero_mul, add_zero]
  constructor <;> linarith

/-- Dual-strip symmetry under $\sigma \mapsto \overline{\sigma} - i$. -/
@[simp] theorem mem_mellinHorizontalStrip_conj_sub_I (sPlus sMinus : ℝ) (σ : ℂ) :
    starRingEnd ℂ σ - Complex.I ∈ mellinHorizontalStrip (-sMinus) (-sPlus) ↔
      σ ∈ mellinHorizontalStrip sPlus sMinus := by
  simp only [mem_mellinHorizontalStrip_iff, radialThreshold_conj_sub_I]
  constructor <;> intro h <;> constructor <;> linarith

/-- Every horizontal Mellin strip $\mathbb{C}_{s_+, s_-}$ is open in $\mathbb{C}$. -/
theorem isOpen_mellinHorizontalStrip (sPlus sMinus : ℝ) :
    IsOpen (mellinHorizontalStrip sPlus sMinus) := by
  have hcont : Continuous radialThreshold := continuous_const.add Complex.continuous_im
  exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

/-- Every horizontal Mellin strip $\mathbb{C}_{s_+, s_-}$ is convex over $\mathbb{R}$. -/
theorem convex_mellinHorizontalStrip (sPlus sMinus : ℝ) :
    Convex ℝ (mellinHorizontalStrip sPlus sMinus) := by
  have heq : mellinHorizontalStrip sPlus sMinus =
      Complex.imCLM ⁻¹' Set.Ioo (sPlus - 1 / 2) (sMinus - 1 / 2) := by
    ext σ
    dsimp only [mellinHorizontalStrip, radialThreshold, Set.mem_ofPred_eq]
    simp only [Set.mem_preimage, Set.mem_Ioo, Complex.imCLM_apply]
    constructor <;> intro h <;> constructor <;> linarith
  rw [heq]
  exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap

/-- Every nonempty horizontal Mellin strip $\mathbb{C}_{s_+, s_-}$ ($s_+ < s_-$) is connected. -/
theorem isConnected_mellinHorizontalStrip {sPlus sMinus : ℝ} (hs : sPlus < sMinus) :
    IsConnected (mellinHorizontalStrip sPlus sMinus) :=
  (convex_mellinHorizontalStrip sPlus sMinus).isConnected
    ((mellinHorizontalStrip_nonempty_iff sPlus sMinus).mpr hs)

/-- Microlocal partition-of-unity coercive gluing: if $u = \sum_{i \in I} Q_i u$ in a subadditive
functional `xNorm` with `xNorm 0 = 0`, piece estimates glue to a global coercive bound. -/
theorem coercive_estimate_of_partition {R E F ι : Type*} [Semiring R]
    [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]
    (I : Finset ι) (Q : ι → (E →ₗ[R] E)) (L : E →ₗ[R] F)
    (xNorm : E → ℝ) (yNorm : F → ℝ) (lowNorm : E → ℝ)
    (hx_zero : xNorm 0 = 0) (hx_add : ∀ u v : E, xNorm (u + v) ≤ xNorm u + xNorm v)
    (hpart : ∀ u : E, u = ∑ i ∈ I, Q i u)
    (hpieces : ∀ i ∈ I, ∃ C_i : ℝ, 0 ≤ C_i ∧ ∀ u : E,
      xNorm (Q i u) ≤ C_i * (yNorm (L u) + lowNorm u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E, xNorm u ≤ C * (yNorm (L u) + lowNorm u) := by
  classical
  choose C_fn hC_nn hC_est using fun i (hi : i ∈ I) ↦ hpieces i hi
  let C_tot : ℝ := ∑ i ∈ I.attach, C_fn i.1 i.2
  refine ⟨C_tot, Finset.sum_nonneg fun i _ ↦ hC_nn i.1 i.2, fun u ↦ ?_⟩
  calc xNorm u = xNorm (∑ i ∈ I, Q i u) := congrArg xNorm (hpart u)
    _ ≤ ∑ i ∈ I, xNorm (Q i u) := Finset.le_sum_of_subadditive xNorm hx_zero.le hx_add I _
    _ = ∑ i ∈ I.attach, xNorm (Q i.1 u) := (Finset.sum_attach I fun i ↦ xNorm (Q i u)).symm
    _ ≤ ∑ i ∈ I.attach, C_fn i.1 i.2 * (yNorm (L u) + lowNorm u) :=
      Finset.sum_le_sum fun i _ ↦ hC_est i.1 i.2 u
    _ = C_tot * (yNorm (L u) + lowNorm u) := (Finset.sum_mul _ _ _).symm

end Microlocal

namespace ContinuousLinearMap

private lemma exists_compact_unit_estimate {𝕜 X G : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    {K : X →L[𝕜] G} (hK : IsCompactOperator K) {P : X → ℝ} {D : ℝ}
    (hbound : ∀ x : X, ‖x‖ ≤ P x + D * ‖K x‖) :
    ∃ K' : X →L[𝕜] G, IsCompactOperator K' ∧ ∀ x : X, ‖x‖ ≤ P x + ‖K' x‖ := by
  let c : ℝ := max D 0
  have hc : 0 ≤ c := le_max_right D 0
  refine ⟨(c : 𝕜) • K, by simpa using hK.smul (c : 𝕜), fun x ↦ ?_⟩
  have hnorm : ‖((c : 𝕜) • K) x‖ = c * ‖K x‖ := by
    rw [smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc]
  have hle : D * ‖K x‖ ≤ c * ‖K x‖ :=
    mul_le_mul_of_nonneg_right (le_max_left D 0) (norm_nonneg (K x))
  linarith [hbound x]

/-- **Scaled Peetre Semi-Fredholm Theorem.**
An a priori bound `‖u‖ ≤ C * ‖T u‖ + D * ‖K u‖` on a Banach space `E` modulo a compact operator
`K` forces `ker T` to be finite-dimensional and `range T` to be closed. -/
theorem finiteDimensional_ker_and_isClosed_range_of_compact_estimate {𝕜 E F G : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (T : E →L[𝕜] F) {K : E →L[𝕜] G} (hK : IsCompactOperator K) {C D : ℝ}
    (hT : ∀ u : E, ‖u‖ ≤ C * ‖T u‖ + D * ‖K u‖) :
    FiniteDimensional 𝕜 T.ker ∧ IsClosed (T.range : Set F) := by
  obtain ⟨K', hK', hT'⟩ := exists_compact_unit_estimate hK hT
  exact ⟨T.finiteDimensional_ker_of_compact_estimate hK' hT',
    T.isClosed_range_of_compact_estimate hK' hT'⟩

/-- **Hilbert Adjoint Coercive Fredholm and Index-Duality Theorem.**
Peetre compact-error estimates for `T : E →L[𝕜] F` and `adjoint T` between Hilbert spaces imply
both are Fredholm with `T.index + (adjoint T).index = 0`. -/
theorem isFredholm_and_index_adjoint_of_compact_estimates {𝕜 E F G₁ G₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    [SeminormedAddCommGroup G₁] [NormedSpace 𝕜 G₁] [SeminormedAddCommGroup G₂] [NormedSpace 𝕜 G₂]
    (T : E →L[𝕜] F) {K₁ : E →L[𝕜] G₁} (hK₁ : IsCompactOperator K₁)
    {K₂ : F →L[𝕜] G₂} (hK₂ : IsCompactOperator K₂) {C₁ D₁ C₂ D₂ : ℝ}
    (hT : ∀ u : E, ‖u‖ ≤ C₁ * ‖T u‖ + D₁ * ‖K₁ u‖)
    (hTad : ∀ v : F, ‖v‖ ≤ C₂ * ‖(_root_.ContinuousLinearMap.adjoint T) v‖ + D₂ * ‖K₂ v‖) :
    T.IsFredholm ∧ (_root_.ContinuousLinearMap.adjoint T).IsFredholm ∧
      T.index + (_root_.ContinuousLinearMap.adjoint T).index = 0 := by
  obtain ⟨hker, hclosed⟩ := finiteDimensional_ker_and_isClosed_range_of_compact_estimate T hK₁ hT
  have hker_ad : FiniteDimensional 𝕜 (_root_.ContinuousLinearMap.adjoint T).ker :=
    (finiteDimensional_ker_and_isClosed_range_of_compact_estimate
      (_root_.ContinuousLinearMap.adjoint T) hK₂ hTad).1
  have hcoker : FiniteDimensional 𝕜 (F ⧸ T.range) :=
    (T.cokerEquivKerAdjoint hclosed).symm.toLinearEquiv.finiteDimensional
  have hFred : T.IsFredholm := .of_finite_ker_coker T hker hcoker
  refine ⟨hFred, hFred.adjoint, ?_⟩
  rw [T.index_adjoint hFred, add_neg_cancel]

/-- **Banach Transpose Coercive Fredholm and Index-Duality Theorem.**
Peetre compact-error estimates for `T : E →L[𝕜] F` and `precomp 𝕜 T` between Banach spaces imply
both are Fredholm with `T.index + (precomp 𝕜 T).index = 0`. -/
theorem isFredholm_and_index_precomp_of_compact_estimates {𝕜 E F G₁ G₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [SeminormedAddCommGroup G₁] [NormedSpace 𝕜 G₁] [SeminormedAddCommGroup G₂] [NormedSpace 𝕜 G₂]
    (T : E →L[𝕜] F) {K₁ : E →L[𝕜] G₁} (hK₁ : IsCompactOperator K₁)
    {K₂ : StrongDual 𝕜 F →L[𝕜] G₂} (hK₂ : IsCompactOperator K₂) {C₁ D₁ C₂ D₂ : ℝ}
    (hT : ∀ u : E, ‖u‖ ≤ C₁ * ‖T u‖ + D₁ * ‖K₁ u‖)
    (hTtr : ∀ φ : StrongDual 𝕜 F,
      ‖φ‖ ≤ C₂ * ‖_root_.ContinuousLinearMap.precomp 𝕜 T φ‖ + D₂ * ‖K₂ φ‖) :
    T.IsFredholm ∧
      (_root_.ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsFredholm ∧
      T.index +
        (_root_.ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).index =
        0 := by
  obtain ⟨hker, hclosed⟩ := finiteDimensional_ker_and_isClosed_range_of_compact_estimate T hK₁ hT
  let Ttr : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E := _root_.ContinuousLinearMap.precomp 𝕜 T
  have hker_tr : FiniteDimensional 𝕜 Ttr.ker :=
    (finiteDimensional_ker_and_isClosed_range_of_compact_estimate Ttr hK₂ hTtr).1
  let W : Submodule 𝕜 (Module.Dual 𝕜 F) :=
    Ttr.ker.map (_root_.ContinuousLinearMap.coeLM 𝕜)
  have hW_fin : FiniteDimensional 𝕜 W :=
    Module.Finite.map Ttr.ker (_root_.ContinuousLinearMap.coeLM 𝕜)
  have hcoann : W.dualCoannihilator = T.range := by
    have hclos : T.range.topologicalClosure = T.range :=
      SetLike.coe_injective (by rw [Submodule.topologicalClosure_coe, hclosed.closure_eq])
    rw [← hclos, ← T.range.orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure,
      ← T.ker_precomp_eq_orthogonalBilin_range]
    ext y
    simp only [W, Submodule.mem_dualCoannihilator, Submodule.mem_map,
      _root_.ContinuousLinearMap.coeLM_apply, forall_exists_index, and_imp,
      Submodule.mem_orthogonalBilin, topDualPairing_apply, Ttr]
    exact ⟨fun h φ hφ ↦ h φ φ hφ rfl, fun h ψ φ hφ hψ ↦ hψ ▸ h φ hφ⟩
  have hcoker : FiniteDimensional 𝕜 (F ⧸ T.range) :=
    hcoann ▸ Subspace.finiteDimensional_quot_dualCoannihilator_iff.mpr hW_fin
  have hFred : T.IsFredholm := .of_finite_ker_coker T hker hcoker
  refine ⟨hFred, hFred.precomp, ?_⟩
  rw [_root_.ContinuousLinearMap.index_precomp hFred, add_neg_cancel]

end ContinuousLinearMap

namespace Microlocal

/-- Gohberg–Sigal / Melrose meromorphic Fredholm resolvent bundle on a spectral domain
$U \subseteq \mathbb{C}$ for an operator family `L : ℂ → (Xdom →L[ℂ] Ycod)`. -/
structure MeromorphicFredholmResolvent {Xdom Ycod : Type*}
    [NormedAddCommGroup Xdom] [NormedSpace ℂ Xdom] [NormedAddCommGroup Ycod] [NormedSpace ℂ Ycod]
    (U : Set ℂ) (L : ℂ → (Xdom →L[ℂ] Ycod)) where
  /-- Meromorphic resolvent operator family on $U \setminus \mathrm{poleSet}$. -/
  resolvent : ℂ → (Ycod →L[ℂ] Xdom)
  /-- Resonance pole locus inside $U$. -/
  poleSet : Set ℂ
  /-- Pole order at each resonance pole in `poleSet`. -/
  poleOrder : ℂ → ℕ
  /-- Finite-rank polar Laurent coefficients at each resonance pole. -/
  polarCoeff : ℂ → ℕ → (Ycod →L[ℂ] Xdom)
  /-- Existence of at least one bijective fiber in $U$. -/
  exists_bijective : ∃ σ₀ ∈ U, Function.Bijective (L σ₀)
  /-- Identification of `poleSet` with the non-bijective locus in $U$. -/
  poleSet_eq : poleSet = {σ : ℂ | σ ∈ U ∧ ¬ Function.Bijective (L σ)}
  /-- Every compact subset $K \subseteq U$ meets `poleSet` finitely. -/
  finite_poleSet_inter_of_isCompact :
    ∀ K : Set ℂ, IsCompact K → K ⊆ U → Set.Finite (poleSet ∩ K)
  /-- Complex differentiability of `resolvent` on $U \setminus \mathrm{poleSet}$. -/
  differentiableOn_resolvent : DifferentiableOn ℂ resolvent (U \ poleSet)
  /-- Two-sided operator inversion off `poleSet`. -/
  comp_resolvent_eq_id : ∀ σ ∈ U \ poleSet,
    (L σ).comp (resolvent σ) = _root_.ContinuousLinearMap.id ℂ Ycod ∧
    (resolvent σ).comp (L σ) = _root_.ContinuousLinearMap.id ℂ Xdom
  /-- Finite-rank Laurent principal-part expansion near every pole $\sigma_p \in \mathrm{poleSet}$.
  -/
  laurent_expansion_at_pole : ∀ σp ∈ poleSet, 0 < poleOrder σp ∧
    (∀ k < poleOrder σp, LinearMap.HasFiniteRange (polarCoeff σp k).toLinearMap) ∧
    ∃ W : Set ℂ, IsOpen W ∧ σp ∈ W ∧ W ⊆ U ∧ W ∩ poleSet = {σp} ∧
      ∃ H : ℂ → (Ycod →L[ℂ] Xdom), DifferentiableOn ℂ H W ∧
        ∀ σ ∈ W \ {σp},
          resolvent σ -
            PaperLib.ContinuousLinearMap.laurentPrincipalPart
              (poleOrder σp) (polarCoeff σp) σp σ = H σ

/-- Canonical Gohberg–Sigal meromorphic Fredholm resolvent for a holomorphic Fredholm family on an
open connected domain $U \subseteq \mathbb{C}$ admitting a bijective fiber, constructed via
`PaperLib.ContinuousLinearMap.analytic_fredholm_dichotomy`. -/
noncomputable def MeromorphicFredholmResolvent.ofBijective {Xdom Ycod : Type*}
    [NormedAddCommGroup Xdom] [NormedSpace ℂ Xdom] [CompleteSpace Xdom]
    [NormedAddCommGroup Ycod] [NormedSpace ℂ Ycod] [CompleteSpace Ycod]
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {L : ℂ → (Xdom →L[ℂ] Ycod)} (hDiff : DifferentiableOn ℂ L U)
    (hFred : ∀ σ ∈ U, (L σ).IsFredholm)
    (hbij : ∃ σ₀ ∈ U, Function.Bijective (L σ₀)) :
    MeromorphicFredholmResolvent U L := by
  have hDich :=
    (PaperLib.ContinuousLinearMap.analytic_fredholm_dichotomy
      hU_open hU_conn hDiff hFred).resolve_left
      (fun hnot ↦ let ⟨σ₀, hσ₀, hσ₀_bij⟩ := hbij; hnot σ₀ hσ₀ hσ₀_bij)
  rcases hDich with ⟨_, _, _, hfinK, _, _, hDiffRes, _, hInv, hPoles⟩
  refine
    { resolvent := PaperLib.ContinuousLinearMap.fredholmResolvent L
      poleSet := PaperLib.ContinuousLinearMap.fredholmSingularSet U L
      poleOrder := PaperLib.ContinuousLinearMap.fredholmPoleOrder U L
      polarCoeff := PaperLib.ContinuousLinearMap.fredholmPolarCoeff U L
      exists_bijective := hbij
      poleSet_eq := rfl
      finite_poleSet_inter_of_isCompact := hfinK
      differentiableOn_resolvent := hDiffRes
      comp_resolvent_eq_id := hInv
      laurent_expansion_at_pole := fun σp hσp ↦ ?_ }
  have hpole : PaperLib.ContinuousLinearMap.HasFiniteRankPoleAt U L σp := hPoles σp hσp
  have hcond : σp ∈ PaperLib.ContinuousLinearMap.fredholmSingularSet U L ∧
      PaperLib.ContinuousLinearMap.HasFiniteRankPoleAt U L σp := ⟨hσp, hpole⟩
  rw [PaperLib.ContinuousLinearMap.fredholmPoleOrder_def,
    PaperLib.ContinuousLinearMap.fredholmPolarCoeff_def, dite_eq_left hcond, dite_eq_left hcond]
  have hm_pos := hcond.2.choose_spec.1
  rcases hcond.2.choose_spec.2.choose_spec with
    ⟨hfin, W, hW_open, hσpW, hWU, hWS, H, _, hHdiff, hExp⟩
  exact ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hm_pos, hfin, W, hW_open, hσpW, hWU, hWS, H, hHdiff,
    hExp⟩

/-- Existence of a `MeromorphicFredholmResolvent U L` for any holomorphic Fredholm family on an
open connected domain $U \subseteq \mathbb{C}$ admitting a bijective fiber. -/
theorem exists_meromorphicFredholmResolvent_of_bijective {Xdom Ycod : Type*}
    [NormedAddCommGroup Xdom] [NormedSpace ℂ Xdom] [CompleteSpace Xdom]
    [NormedAddCommGroup Ycod] [NormedSpace ℂ Ycod] [CompleteSpace Ycod]
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {L : ℂ → (Xdom →L[ℂ] Ycod)} (hDiff : DifferentiableOn ℂ L U)
    (hFred : ∀ σ ∈ U, (L σ).IsFredholm)
    (hbij : ∃ σ₀ ∈ U, Function.Bijective (L σ₀)) :
    Nonempty (MeromorphicFredholmResolvent U L) :=
  ⟨MeromorphicFredholmResolvent.ofBijective hU_open hU_conn hDiff hFred hbij⟩

section HighEnergyStripSynthesis

private lemma isCompact_strip_rect (R₀ a b : ℝ) :
    IsCompact {σ : ℂ | |σ.re| ≤ R₀ ∧ a ≤ σ.im ∧ σ.im ≤ b} := by
  have heq : {σ : ℂ | |σ.re| ≤ R₀ ∧ a ≤ σ.im ∧ σ.im ≤ b} =
      Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Set.Icc (-R₀) R₀ ×ˢ Set.Icc a b) := by
    ext σ; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
      ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_apply, abs_le]
  rw [heq, Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage]
  exact isCompact_Icc.prod isCompact_Icc

private lemma exists_high_energy_strip_anchor {sPlus sMinus R₀ a b : ℝ}
    (hR₀ : 0 ≤ R₀) (ha : sPlus < 1 / 2 + a) (hab : a ≤ b) (hb : 1 / 2 + b < sMinus) :
    ∃ σ₀ ∈ mellinHorizontalStrip sPlus sMinus, a ≤ σ₀.im ∧ σ₀.im ≤ b ∧ R₀ ≤ |σ₀.re| := by
  refine ⟨(R₀ : ℂ) + (a : ℂ) * Complex.I, ?_, by simp, by simpa using hab, ?_⟩
  · dsimp only [mellinHorizontalStrip, radialThreshold, Set.mem_ofPred_eq]
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]
    exact ⟨ha, by linarith⟩
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    exact (abs_of_nonneg hR₀).ge

variable {Xdom Ycod : Type*} [NormedAddCommGroup Xdom] [NormedSpace ℂ Xdom]
  [NormedAddCommGroup Ycod] [NormedSpace ℂ Ycod]
  {sPlus sMinus : ℝ} {L : ℂ → (Xdom →L[ℂ] Ycod)}

private lemma high_energy_absorb_and_invert
    (hFred : ∀ σ ∈ mellinHorizontalStrip sPlus sMinus, (L σ).IsFredholm)
    (hidx : ∀ σ ∈ mellinHorizontalStrip sPlus sMinus, (L σ).index = 0)
    {scDomNorm : ℂ → Xdom → ℝ} {scCodNorm : ℂ → Ycod → ℝ} {scLowNorm : ℂ → Xdom → ℝ}
    (hdom_def : ∀ σ : ℂ, ∀ u : Xdom, scDomNorm σ u ≤ 0 → u = 0)
    (hcod_zero : ∀ σ : ℂ, scCodNorm σ 0 = 0) (hcod_nn : ∀ σ : ℂ, ∀ f : Ycod, 0 ≤ scCodNorm σ f)
    {K₀ : ℝ} (hlow_le : ∀ σ : ℂ, ∀ u : Xdom, scLowNorm σ u ≤ K₀ * scDomNorm σ u)
    {a b C₀ R₁ : ℝ} (ha : sPlus < 1 / 2 + a) (hb : 1 / 2 + b < sMinus) (hC₀ : 0 < C₀)
    (hsc : ∀ σ : ℂ, a ≤ σ.im → σ.im ≤ b → R₁ ≤ |σ.re| → ∀ u : Xdom,
      scDomNorm σ u ≤ C₀ * ‖σ‖⁻¹ * scCodNorm σ (L σ u) + C₀ * ‖σ‖⁻¹ * scLowNorm σ u) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ R₁ ≤ R₀ ∧
      ∀ σ : ℂ, a ≤ σ.im → σ.im ≤ b → R₀ ≤ |σ.re| →
        σ ∈ mellinHorizontalStrip sPlus sMinus ∧ Function.Bijective (L σ) ∧
        ∀ u : Xdom, scDomNorm σ u ≤ (4 * C₀) * (1 + |σ.re|)⁻¹ * scCodNorm σ (L σ u) := by
  let R₀ : ℝ := max R₁ (max 1 (2 * C₀ * K₀ + 1))
  have hR₀_ge1 : 1 ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR₀_geR₁ : R₁ ≤ R₀ := le_max_left _ _
  have hR₀_gt : 2 * C₀ * K₀ < R₀ :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨R₀, hR₀_ge1, hR₀_geR₁, fun σ hlo hhi hre ↦ ?_⟩
  have hmem_strip : σ ∈ mellinHorizontalStrip sPlus sMinus := by
    dsimp only [mellinHorizontalStrip, radialThreshold, Set.mem_ofPred_eq]
    constructor <;> linarith
  have hnorm_pos : 0 < ‖σ‖ :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (hR₀_ge1.trans hre)) (Complex.abs_re_le_norm σ)
  have hCK_le : C₀ * ‖σ‖⁻¹ * K₀ ≤ 1 / 2 := by
    have h2 : C₀ * K₀ ≤ (1 / 2) * ‖σ‖ := by linarith [Complex.abs_re_le_norm σ]
    calc C₀ * ‖σ‖⁻¹ * K₀ = (C₀ * K₀) * ‖σ‖⁻¹ := by ring
      _ ≤ ((1 / 2) * ‖σ‖) * ‖σ‖⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hnorm_pos.le)
      _ = 1 / 2 := by rw [mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', mul_one]
  have habsorb : ∀ u : Xdom, scDomNorm σ u ≤ 2 * C₀ * ‖σ‖⁻¹ * scCodNorm σ (L σ u) := by
    intro u
    by_cases hu_pos : scDomNorm σ u ≤ 0
    · obtain rfl : u = 0 := hdom_def σ u hu_pos
      have hnn : 0 ≤ 2 * C₀ * ‖σ‖⁻¹ * scCodNorm σ (L σ 0) :=
        mul_nonneg (by positivity) (hcod_nn σ _)
      linarith
    · push Not at hu_pos
      have h1 := hsc σ hlo hhi (hR₀_geR₁.trans hre) u
      have h2 : C₀ * ‖σ‖⁻¹ * scLowNorm σ u ≤ (1 / 2) * scDomNorm σ u :=
        calc C₀ * ‖σ‖⁻¹ * scLowNorm σ u
            ≤ C₀ * ‖σ‖⁻¹ * (K₀ * scDomNorm σ u) :=
              mul_le_mul_of_nonneg_left (hlow_le σ u)
                (mul_nonneg hC₀.le (inv_nonneg.mpr hnorm_pos.le))
          _ = (C₀ * ‖σ‖⁻¹ * K₀) * scDomNorm σ u := by ring
          _ ≤ (1 / 2) * scDomNorm σ u := mul_le_mul_of_nonneg_right hCK_le hu_pos.le
      linarith
  have hinj : Function.Injective (L σ) := fun u₁ u₂ heq ↦ by
    have hle := habsorb (u₁ - u₂)
    rw [map_sub, heq, sub_self, hcod_zero σ, mul_zero] at hle
    exact sub_eq_zero.mp (hdom_def σ (u₁ - u₂) hle)
  have hcoker_fin : FiniteDimensional ℂ (Ycod ⧸ (L σ).range) :=
    (hFred σ hmem_strip).finite_coker
  have hbij : Function.Bijective (L σ) :=
    (L σ).bijective_of_injective_of_index_eq_zero hinj (hidx σ hmem_strip)
  have hinv_le : ‖σ‖⁻¹ ≤ 2 * (1 + |σ.re|)⁻¹ := by
    have h1 : 1 + |σ.re| ≤ 2 * ‖σ‖ := by linarith [Complex.abs_re_le_norm σ]
    have hp1 : 0 < 1 + |σ.re| := by positivity
    rw [inv_le_iff_one_le_mul₀ hnorm_pos]
    calc (1 : ℝ) = (1 + |σ.re|) * (1 + |σ.re|)⁻¹ := (mul_inv_cancel₀ hp1.ne').symm
      _ ≤ (2 * ‖σ‖) * (1 + |σ.re|)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hp1.le)
      _ = 2 * (1 + |σ.re|)⁻¹ * ‖σ‖ := by ring
  refine ⟨hmem_strip, hbij, fun u ↦ ?_⟩
  calc scDomNorm σ u ≤ 2 * C₀ * ‖σ‖⁻¹ * scCodNorm σ (L σ u) := habsorb u
    _ ≤ 2 * C₀ * (2 * (1 + |σ.re|)⁻¹) * scCodNorm σ (L σ u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (hcod_nn σ _)
    _ = (4 * C₀) * (1 + |σ.re|)⁻¹ * scCodNorm σ (L σ u) := by ring

/-- **Unconditional High-Energy Mellin Strip Resolvent Synthesis.**
Absorbing the $O(\|\sigma\|^{-1})$ semiclassical error on a holomorphic Fredholm index-$0$ family
yields a `MeromorphicFredholmResolvent` on $\mathbb{C}_{s_+, s_-}$, high-energy invertibility and
pole-freeness for $|\mathrm{Re}\,\sigma| \ge R_0$, two-sided inversion via
`PaperLib.ContinuousLinearMap.fredholmResolvent`, and the $O((1 + |\mathrm{Re}\,\sigma|)^{-1})$
resolvent bound. -/
theorem high_energy_resolvent [CompleteSpace Xdom] [CompleteSpace Ycod]
    (hDiff : DifferentiableOn ℂ L (mellinHorizontalStrip sPlus sMinus))
    (hFred : ∀ σ ∈ mellinHorizontalStrip sPlus sMinus, (L σ).IsFredholm)
    (hidx : ∀ σ ∈ mellinHorizontalStrip sPlus sMinus, (L σ).index = 0)
    {scDomNorm : ℂ → Xdom → ℝ} {scCodNorm : ℂ → Ycod → ℝ} {scLowNorm : ℂ → Xdom → ℝ}
    (hdom_def : ∀ σ : ℂ, ∀ u : Xdom, scDomNorm σ u ≤ 0 → u = 0)
    (hcod_zero : ∀ σ : ℂ, scCodNorm σ 0 = 0) (hcod_nn : ∀ σ : ℂ, ∀ f : Ycod, 0 ≤ scCodNorm σ f)
    {K₀ : ℝ} (hlow_le : ∀ σ : ℂ, ∀ u : Xdom, scLowNorm σ u ≤ K₀ * scDomNorm σ u)
    (hsc : ∀ a' b' : ℝ, sPlus < 1 / 2 + a' → a' ≤ b' → 1 / 2 + b' < sMinus →
      ∃ C₀ R₁ : ℝ, 0 < C₀ ∧ 0 < R₁ ∧ ∀ σ : ℂ, a' ≤ σ.im → σ.im ≤ b' → R₁ ≤ |σ.re| →
        ∀ u : Xdom, scDomNorm σ u ≤ C₀ * ‖σ‖⁻¹ * scCodNorm σ (L σ u) +
          C₀ * ‖σ‖⁻¹ * scLowNorm σ u)
    {a b : ℝ} (ha : sPlus < 1 / 2 + a) (hab : a ≤ b) (hb : 1 / 2 + b < sMinus) :
    Nonempty (MeromorphicFredholmResolvent (mellinHorizontalStrip sPlus sMinus) L) ∧
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
      ∀ σ : ℂ, a ≤ σ.im → σ.im ≤ b → R₀ ≤ |σ.re| →
        σ ∉ PaperLib.ContinuousLinearMap.fredholmSingularSet
            (mellinHorizontalStrip sPlus sMinus) L ∧
        (L σ).comp (PaperLib.ContinuousLinearMap.fredholmResolvent L σ) =
          _root_.ContinuousLinearMap.id ℂ Ycod ∧
        (PaperLib.ContinuousLinearMap.fredholmResolvent L σ).comp (L σ) =
          _root_.ContinuousLinearMap.id ℂ Xdom ∧
        ∀ f : Ycod,
          scDomNorm σ (PaperLib.ContinuousLinearMap.fredholmResolvent L σ f) ≤
            C * (1 + |σ.re|)⁻¹ * scCodNorm σ f := by
  rcases hsc a b ha hab hb with ⟨C₀, R₁, hC₀, _, hsc_ab⟩
  rcases high_energy_absorb_and_invert hFred hidx hdom_def hcod_zero hcod_nn hlow_le
    ha hb hC₀ hsc_ab with ⟨R₀, hR₀_ge1, _, hhigh⟩
  rcases exists_high_energy_strip_anchor (by linarith) ha hab hb with
    ⟨σ₀, _, hσ₀_lo, hσ₀_hi, hσ₀_re⟩
  rcases hhigh σ₀ hσ₀_lo hσ₀_hi hσ₀_re with ⟨hσ₀_dom, hσ₀_bij, _⟩
  have hU_open : IsOpen (mellinHorizontalStrip sPlus sMinus) :=
    isOpen_mellinHorizontalStrip sPlus sMinus
  have hU_conn : IsConnected (mellinHorizontalStrip sPlus sMinus) :=
    isConnected_mellinHorizontalStrip (by linarith)
  have hDich :=
    (PaperLib.ContinuousLinearMap.analytic_fredholm_dichotomy
      hU_open hU_conn hDiff hFred).resolve_left
      (fun hnot ↦ hnot σ₀ hσ₀_dom hσ₀_bij)
  refine ⟨exists_meromorphicFredholmResolvent_of_bijective hU_open hU_conn hDiff hFred
      ⟨σ₀, hσ₀_dom, hσ₀_bij⟩,
    4 * C₀, R₀, by positivity, lt_of_lt_of_le zero_lt_one hR₀_ge1, fun σ hlo hhi hre ↦ ?_⟩
  rcases hhigh σ hlo hhi hre with ⟨hσ_dom, hσ_bij, hbound⟩
  have hnotpole :
      σ ∉ PaperLib.ContinuousLinearMap.fredholmSingularSet
        (mellinHorizontalStrip sPlus sMinus) L :=
    fun hp ↦ (PaperLib.ContinuousLinearMap.mem_fredholmSingularSet_iff.mp hp).2 hσ_bij
  rcases hDich.2.2.2.2.2.2.2.2.1 σ ⟨hσ_dom, hnotpole⟩ with ⟨hlr, hrl⟩
  refine ⟨hnotpole, hlr, hrl, fun f ↦ ?_⟩
  have hLf : L σ (PaperLib.ContinuousLinearMap.fredholmResolvent L σ f) = f := by
    simpa using DFunLike.congr_fun hlr f
  simpa only [hLf] using hbound (PaperLib.ContinuousLinearMap.fredholmResolvent L σ f)

/-- **Finiteness of Resonance Poles in Closed Horizontal Sub-Strips.**
Under the hypotheses of `high_energy_resolvent`,
`PaperLib.ContinuousLinearMap.fredholmSingularSet` meets every closed sub-strip
$a \le \mathrm{Im}\,\sigma \le b$ strictly inside $\mathbb{C}_{s_+, s_-}$ in a finite set. -/
theorem finite_poles_in_strip [CompleteSpace Xdom] [CompleteSpace Ycod]
    (hDiff : DifferentiableOn ℂ L (mellinHorizontalStrip sPlus sMinus))
    (hFred : ∀ σ ∈ mellinHorizontalStrip sPlus sMinus, (L σ).IsFredholm)
    (hidx : ∀ σ ∈ mellinHorizontalStrip sPlus sMinus, (L σ).index = 0)
    {scDomNorm : ℂ → Xdom → ℝ} {scCodNorm : ℂ → Ycod → ℝ} {scLowNorm : ℂ → Xdom → ℝ}
    (hdom_def : ∀ σ : ℂ, ∀ u : Xdom, scDomNorm σ u ≤ 0 → u = 0)
    (hcod_zero : ∀ σ : ℂ, scCodNorm σ 0 = 0) (hcod_nn : ∀ σ : ℂ, ∀ f : Ycod, 0 ≤ scCodNorm σ f)
    {K₀ : ℝ} (hlow_le : ∀ σ : ℂ, ∀ u : Xdom, scLowNorm σ u ≤ K₀ * scDomNorm σ u)
    (hsc : ∀ a' b' : ℝ, sPlus < 1 / 2 + a' → a' ≤ b' → 1 / 2 + b' < sMinus →
      ∃ C₀ R₁ : ℝ, 0 < C₀ ∧ 0 < R₁ ∧ ∀ σ : ℂ, a' ≤ σ.im → σ.im ≤ b' → R₁ ≤ |σ.re| →
        ∀ u : Xdom, scDomNorm σ u ≤ C₀ * ‖σ‖⁻¹ * scCodNorm σ (L σ u) +
          C₀ * ‖σ‖⁻¹ * scLowNorm σ u)
    {a b : ℝ} (ha : sPlus < 1 / 2 + a) (hab : a ≤ b) (hb : 1 / 2 + b < sMinus) :
    Set.Finite
      {σ : ℂ | σ ∈ PaperLib.ContinuousLinearMap.fredholmSingularSet
        (mellinHorizontalStrip sPlus sMinus) L ∧ a ≤ σ.im ∧ σ.im ≤ b} := by
  rcases high_energy_resolvent hDiff hFred hidx hdom_def hcod_zero hcod_nn hlow_le
    hsc ha hab hb with ⟨⟨res⟩, _, R₀, _, hR₀, hres⟩
  let K : Set ℂ := {σ : ℂ | |σ.re| ≤ R₀ ∧ a ≤ σ.im ∧ σ.im ≤ b}
  have hK_sub : K ⊆ mellinHorizontalStrip sPlus sMinus := fun σ ⟨_, hlo, hhi⟩ ↦ by
    dsimp only [mellinHorizontalStrip, radialThreshold, Set.mem_ofPred_eq]
    constructor <;> linarith
  have hfin_K : Set.Finite
      (PaperLib.ContinuousLinearMap.fredholmSingularSet
        (mellinHorizontalStrip sPlus sMinus) L ∩ K) := by
    have h := res.finite_poleSet_inter_of_isCompact K (isCompact_strip_rect R₀ a b) hK_sub
    rwa [res.poleSet_eq] at h
  refine hfin_K.subset fun σ ⟨hpole, hlo, hhi⟩ ↦ ⟨hpole, ?_, hlo, hhi⟩
  by_contra hgt
  push Not at hgt
  exact (hres σ hlo hhi hgt.le).1 hpole

end HighEnergyStripSynthesis

example :
    Nonempty
      (MeromorphicFredholmResolvent (mellinHorizontalStrip (-1) 2)
        (fun σ : ℂ ↦ σ • _root_.ContinuousLinearMap.id ℂ ℂ)) ∧
    Set.Finite
      {σ : ℂ | σ ∈ PaperLib.ContinuousLinearMap.fredholmSingularSet
        (mellinHorizontalStrip (-1) 2)
        (fun σ : ℂ ↦ σ • _root_.ContinuousLinearMap.id ℂ ℂ) ∧
        (0 : ℝ) ≤ σ.im ∧ σ.im ≤ 1} := by
  let L : ℂ → (ℂ →L[ℂ] ℂ) := fun σ ↦ σ • _root_.ContinuousLinearMap.id ℂ ℂ
  have hDiff : DifferentiableOn ℂ L (mellinHorizontalStrip (-1) 2) :=
    differentiableOn_id.smul_const (_root_.ContinuousLinearMap.id ℂ ℂ)
  have hFred : ∀ σ ∈ mellinHorizontalStrip (-1) 2, (L σ).IsFredholm := fun σ _ ↦
    _root_.ContinuousLinearMap.isFredholm_of_finiteDimensional (L σ)
  have hidx : ∀ σ ∈ mellinHorizontalStrip (-1) 2, (L σ).index = 0 := fun σ _ ↦ by
    have hcompact : IsCompactOperator ((σ - 1) • _root_.ContinuousLinearMap.id ℂ ℂ) :=
      LinearMap.HasFiniteRange.isCompactOperator LinearMap.HasFiniteRange.of_finite_dom
    have heq : L σ =
        _root_.ContinuousLinearMap.id ℂ ℂ + (σ - 1) • _root_.ContinuousLinearMap.id ℂ ℂ := by
      refine _root_.ContinuousLinearMap.ext fun x ↦ ?_
      simp only [L, add_apply, smul_apply, _root_.ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    rw [heq, _root_.ContinuousLinearMap.index_add_of_isCompactOperator .id hcompact,
      _root_.ContinuousLinearMap.index_id]
  have hbij : ∃ σ₀ ∈ mellinHorizontalStrip (-1) 2, Function.Bijective (L σ₀) :=
    ⟨1, by dsimp only [mellinHorizontalStrip, radialThreshold, Set.mem_ofPred_eq]; simp; norm_num,
      by simpa [L] using Function.bijective_id⟩
  have hres := MeromorphicFredholmResolvent.ofBijective (isOpen_mellinHorizontalStrip (-1) 2)
    (isConnected_mellinHorizontalStrip (by norm_num)) hDiff hFred hbij
  have hsc : ∀ a' b' : ℝ, (-1 : ℝ) < 1 / 2 + a' → a' ≤ b' → 1 / 2 + b' < 2 →
      ∃ C₀ R₁ : ℝ, 0 < C₀ ∧ 0 < R₁ ∧ ∀ σ : ℂ, a' ≤ σ.im → σ.im ≤ b' → R₁ ≤ |σ.re| →
        ∀ u : ℂ, ‖u‖ ≤ C₀ * ‖σ‖⁻¹ * ‖L σ u‖ + C₀ * ‖σ‖⁻¹ * ‖u‖ :=
    fun _ _ _ _ _ ↦ ⟨1, 1, zero_lt_one, zero_lt_one, fun σ _ _ hre u ↦ by
      have hpos : 0 < ‖σ‖ := lt_of_lt_of_le zero_lt_one (hre.trans (Complex.abs_re_le_norm σ))
      have heq : 1 * ‖σ‖⁻¹ * ‖L σ u‖ = ‖u‖ := by
        simp only [L, smul_apply, _root_.ContinuousLinearMap.id_apply,
          smul_eq_mul, norm_mul, one_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne']
      linarith [mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg u)]⟩
  have hhigh := high_energy_resolvent hDiff hFred hidx (scDomNorm := fun _ u ↦ ‖u‖)
    (scCodNorm := fun _ f ↦ ‖f‖) (scLowNorm := fun _ u ↦ ‖u‖)
    (fun _ _ hp ↦ norm_le_zero_iff.mp hp) (fun _ ↦ by simp) (fun _ _ ↦ norm_nonneg _)
    (K₀ := 1) (fun _ _ ↦ by simp) hsc (a := 0) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have hfin := finite_poles_in_strip hDiff hFred hidx (scDomNorm := fun _ u ↦ ‖u‖)
    (scCodNorm := fun _ f ↦ ‖f‖) (scLowNorm := fun _ u ↦ ‖u‖)
    (fun _ _ hp ↦ norm_le_zero_iff.mp hp) (fun _ ↦ by simp) (fun _ _ ↦ norm_nonneg _)
    (K₀ := 1) (fun _ _ ↦ by simp) hsc (a := 0) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨hres⟩, hfin⟩

end Microlocal

end PaperLib
