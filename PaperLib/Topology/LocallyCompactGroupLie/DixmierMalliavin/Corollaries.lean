module

public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin
public import PaperLib.Topology.LocallyCompactGroupLie.DirectIntegral

import PaperLib.Topology.LocallyCompactGroupLie.Plancherel

/-!
# Extended Bruhat Dirac, Compact-Group, and Representation-Theoretic Dixmier–Malliavin Corollaries

This module develops two complementary layers around the Bruhat test-function space
$\mathcal{D}(G)$, Haar convolution factorization, and vector-integrated operators of strongly
continuous unitary group representations $\pi$:

1. **Foundations (under standard Lean axioms)**: constant functions on compact groups are Bruhat
   smooth and
   unconditionally Bruhat convolution-factorizable; locally profinite groups and finite-dimensional
   smooth real Lie groups admit (under standard Lean axioms) Bruhat Dirac approximate-identity
   elements;
   `TopologicalGroup.IsBruhatConvFactorizable` is closed under scalar multiplication, negation, and
   subtraction; and `ContRepresentation.integratedOp` satisfies full complex-linear, convolution,
   involution-adjoint, and left-translation algebra laws.
2. **Megatheorem corollaries**: building on the Dixmier–Malliavin smooth factorization megatheorem
   and Gleason–Yamabe Bruhat Dirac nets, we establish right-star and Lie-group unimodular
   $*$-convolution factorizations, Bruhat Dirac elements that are simultaneously
   convolution-factorizable, operator and adjoint-operator factorizations for `integratedOp`,
   Bruhat approximate identities on strongly continuous unitary representations, nondegeneracy and
   density of the Bruhat Gårding subspace, and full equivalences characterizing intertwining
   operators, Schur irreducibility, and closed invariant subspaces via Bruhat integrated operators.

## Main declarations

- `TopologicalGroup.isBruhatSmooth_const_of_compactSpace`,
  `TopologicalGroup.isBruhatConvFactorizable_const_of_compactSpace`: constant functions on compact
  groups are Bruhat smooth and unconditionally Bruhat convolution-factorizable (in Lean with
  standard axioms).
- `TopologicalGroup.exists_isBruhatDirac_of_isLocallyProfinite`,
  `TopologicalGroup.exists_isBruhatDirac_of_isFiniteDimRealLieGroup`: proved in Lean with standard
  axioms, Bruhat Dirac
  elements on locally profinite groups and finite-dimensional smooth real Lie groups.
- `TopologicalGroup.IsBruhatConvFactorizable.const_smul`,
  `TopologicalGroup.IsBruhatConvFactorizable.neg`,
  `TopologicalGroup.IsBruhatConvFactorizable.sub`: complex vector-space closure laws for Bruhat
  convolution factorizability (under standard Lean axioms).
- `ContRepresentation.integratedOp_zero`, `ContRepresentation.integratedOp_add`,
  `ContRepresentation.integratedOp_smul`, `ContRepresentation.integratedOp_neg`,
  `ContRepresentation.integratedOp_sub`, `ContRepresentation.integratedOp_haarConv`,
  `ContRepresentation.integratedOp_haarStar`, `ContRepresentation.integratedOp_translate_left`:
  proved under standard Lean axioms, algebraic and left-translation laws for vector-integrated
  unitary representations.
- In `TopologicalGroup`:
  `exists_finset_sum_haarConv_haarStar_of_unimodular`,
  `isBruhatConvFactorizable_haarStar_of_unimodular`,
  `exists_finset_sum_haarStar_haarConv_of_isSmoothCompactlySupported_of_unimodular`,
  `exists_finset_sum_haarConv_haarStar_of_isSmoothCompactlySupported_of_unimodular`,
  `exists_isBruhatDirac_and_isBruhatConvFactorizable`: extended unimodular, Lie-group, and Bruhat
  Dirac corollaries of Dixmier–Malliavin and Gleason–Yamabe.
- In `ContRepresentation`:
  `exists_finset_sum_integratedOp_comp_of_isBruhatSmooth`,
  `exists_finset_sum_adjoint_comp_integratedOp_of_isBruhatSmooth_of_unimodular`,
  `exists_isBruhatSmooth_norm_integratedOp_sub_lt`,
  `eq_zero_of_forall_isBruhatSmooth_integratedOp_apply_eq_zero`,
  `topologicalClosure_span_integratedOp_bruhat_eq_top`,
  `intertwines_iff_forall_isBruhatSmooth_integratedOp`,
  `isIrreducibleUnitary_iff_forall_isBruhatSmooth_commute`,
  `isClosed_invariant_iff_forall_isBruhatSmooth_integratedOp`: operator factorization, approximate
  identity, Gårding density, and representation-theoretic equivalences for Bruhat integrated
  operators.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped CompactlySupported ContDiff InnerProductSpace Manifold Pointwise Topology

universe u v w

/-! ### Section 1: standard Lean axioms Bruhat, Compact-Group Factorization, &
Integrated-Operator Algebra -/

section StandardAxiomsBruhat

namespace TopologicalGroup

/-- On any compact group $G$ equipped with a topology, every constant function $g \mapsto c$
($c \in \mathbb{C}$) is Bruhat smooth. -/
theorem isBruhatSmooth_const_of_compactSpace {G : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] (c : ℂ) :
    IsBruhatSmooth G (fun _ : G ↦ c) := by
  have _ : CompactSpace (⊤ : OpenSubgroup G) :=
    isCompact_iff_compactSpace.mp isCompact_univ
  simpa using (isElementaryBruhatSmooth_indicator_const (⊤ : OpenSubgroup G) c).isBruhatSmooth

/-- On any compact topological group $G$ equipped with an open-measurable left Haar measure $\mu$,
every constant function $g \mapsto c$ ($c \in \mathbb{C}$) is unconditionally Bruhat
convolution-factorizable with respect to $\mu$. -/
theorem isBruhatConvFactorizable_const_of_compactSpace {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [μ.IsHaarMeasure] (c : ℂ) :
    IsBruhatConvFactorizable μ (fun _ : G ↦ c) := by
  have hvol_pos : 0 < (μ Set.univ).toReal := ENNReal.toReal_pos
    (isOpen_univ.measure_pos μ ⟨1, trivial⟩).ne' isCompact_univ.measure_lt_top.ne
  let a : ℂ := (((μ Set.univ).toReal)⁻¹ : ℝ) * c
  have h₁ : IsBruhatSmooth G (fun _ : G ↦ a) := isBruhatSmooth_const_of_compactSpace a
  have h₂ : IsBruhatSmooth G (fun _ : G ↦ (1 : ℂ)) := isBruhatSmooth_const_of_compactSpace 1
  refine ⟨1, fun _ ↦ fun _ ↦ a, fun _ ↦ fun _ ↦ 1, fun _ ↦ h₁, fun _ ↦ h₂, fun g ↦ ?_⟩
  rw [Fin.sum_univ_one, MeasureTheory.haarConv_apply]
  have hfun : (fun t : G ↦ h₁.toCc t * h₂.toCc (t⁻¹ * g)) = fun _ ↦ a :=
    funext fun _ ↦ mul_one a
  rw [hfun, integral_const, Measure.real, Complex.real_smul]
  dsimp only [a]
  calc c = (((μ Set.univ).toReal : ℂ) * ((μ Set.univ).toReal : ℂ)⁻¹) * c := by
        rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hvol_pos.ne'), one_mul]
    _ = ((μ Set.univ).toReal : ℂ) * ((((μ Set.univ).toReal)⁻¹ : ℝ) * c) := by
        push_cast; ring

/-- standard Lean axioms Bruhat Dirac elements on locally profinite groups: on every locally
profinite
topological group $G$ equipped with an open-measurable left Haar measure $\mu$, every identity
neighborhood $W \in \mathcal{N}(1)$ contains the topological support of a real nonnegative Bruhat
smooth test function with integral $1$. -/
theorem exists_isBruhatDirac_of_isLocallyProfinite
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsLocallyProfinite G) [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ f : G → ℂ, IsBruhatSmooth G f ∧ (∀ g : G, (f g).im = 0 ∧ 0 ≤ (f g).re) ∧
      tsupport f ⊆ W ∧ ∫ g, f g ∂μ = 1 := by
  obtain ⟨_, _, hbase⟩ := (isLocallyProfinite_iff G).mp hG
  obtain ⟨M, hM_comp, hM_sub⟩ := hbase W hW
  have _ : CompactSpace M := hM_comp
  have hvol_pos : 0 < (μ (M : Set G)).toReal := ENNReal.toReal_pos
    (M.isOpen.measure_pos μ ⟨1, M.one_mem⟩).ne'
    (isCompact_iff_compactSpace.mpr hM_comp).measure_lt_top.ne
  let c : ℂ := (((μ (M : Set G)).toReal)⁻¹ : ℝ)
  let f : G → ℂ := (M : Set G).indicator (fun _ ↦ c)
  have hf : IsBruhatSmooth G f := (isElementaryBruhatSmooth_indicator_const M c).isBruhatSmooth
  refine ⟨f, hf, fun g ↦ ?_, ?_, ?_⟩
  · by_cases hg : g ∈ (M : Set G)
    · simp only [f, Set.indicator_of_mem hg, c, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨trivial, inv_nonneg.mpr hvol_pos.le⟩
    · simp only [f, Set.indicator_of_notMem hg, Complex.zero_im, Complex.zero_re]
      exact ⟨trivial, le_rfl⟩
  · exact (closure_minimal Set.support_indicator_subset M.isClosed).trans hM_sub
  · rw [integral_indicator M.isOpen.measurableSet, integral_const, Measure.real,
      Measure.restrict_apply_univ, Complex.real_smul]
    dsimp only [c]
    push_cast
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hvol_pos.ne')

/-- standard Lean axioms Bruhat Dirac elements on finite-dimensional smooth real Lie groups: on
every Hausdorff
finite-dimensional smooth real Lie group $G$ equipped with a Borel left Haar measure $\mu$, every
identity neighborhood $W \in \mathcal{N}(1)$ contains the topological support of a real nonnegative
Bruhat smooth test function with integral $1$. -/
theorem exists_isBruhatDirac_of_isFiniteDimRealLieGroup
    {G : Type u} [Group G] [TopologicalSpace G] (hG : IsFiniteDimRealLieGroup G)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [let _ := hG.isTopologicalGroup; μ.IsHaarMeasure] {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ f : G → ℂ, IsBruhatSmooth G f ∧ (∀ g : G, (f g).im = 0 ∧ 0 ≤ (f g).re) ∧
      tsupport f ⊆ W ∧ ∫ g, f g ∂μ = 1 := by
  obtain ⟨ht2, d, cs, hlie⟩ := (isFiniteDimRealLieGroup_iff G).mp hG
  have _ : T2Space G := ht2
  obtain ⟨ψ, hψ_sm, hψ_nn, hψ_int, hψ_supp⟩ :=
    exists_smooth_cc_nonneg_integral_one_tsupport_subset hlie μ hW
  let f : G → ℂ := fun g ↦ (ψ g : ℂ)
  have hf_sm : IsSmoothCompactlySupported cs f := by
    let _ := cs
    exact ⟨Complex.ofRealCLM.contDiff.contMDiff.comp hψ_sm,
      ψ.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  have hsupp_eq : Function.support f = Function.support (ψ : G → ℝ) := by
    ext g
    simp [f, Function.mem_support]
  refine ⟨f, hf_sm.isBruhatSmooth hlie, fun g ↦ ⟨Complex.ofReal_im _, hψ_nn g⟩, ?_, ?_⟩
  · change closure (Function.support f) ⊆ W
    rw [hsupp_eq]
    exact hψ_supp
  · dsimp only [f]
    rw [integral_complex_ofReal, hψ_int, Complex.ofReal_one]

/-- Closure of `IsBruhatConvFactorizable` under scalar multiplication by $c \in \mathbb{C}$. -/
theorem IsBruhatConvFactorizable.const_smul {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] {f : G → ℂ} (hf : IsBruhatConvFactorizable μ f) (c : ℂ) :
    IsBruhatConvFactorizable μ (c • f) := by
  obtain ⟨k, φ₁, φ₂, h₁, h₂, heq⟩ := hf
  refine ⟨k, fun i ↦ c • φ₁ i, φ₂, fun i ↦ (h₁ i).const_smul c, h₂, fun g ↦ ?_⟩
  change c * f g = ∑ i : Fin k, MeasureTheory.haarConv μ ((h₁ i).const_smul c).toCc (h₂ i).toCc g
  rw [heq g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcc : ((h₁ i).const_smul c).toCc = c • (h₁ i).toCc :=
    CompactlySupportedContinuousMap.ext fun _ ↦ rfl
  rw [hcc, MeasureTheory.smul_haarConv]
  rfl

/-- Closure of `IsBruhatConvFactorizable` under pointwise negation. -/
theorem IsBruhatConvFactorizable.neg {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] {f : G → ℂ} (hf : IsBruhatConvFactorizable μ f) :
    IsBruhatConvFactorizable μ (-f) :=
  neg_one_smul ℂ f ▸ hf.const_smul (-1 : ℂ)

/-- Closure of `IsBruhatConvFactorizable` under pointwise subtraction. -/
theorem IsBruhatConvFactorizable.sub {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] {f₁ f₂ : G → ℂ}
    (hf₁ : IsBruhatConvFactorizable μ f₁) (hf₂ : IsBruhatConvFactorizable μ f₂) :
    IsBruhatConvFactorizable μ (f₁ - f₂) :=
  sub_eq_add_neg f₁ f₂ ▸ hf₁.add hf₂.neg

end TopologicalGroup

end StandardAxiomsBruhat

section StandardAxiomsIntegratedOpAlgebra

namespace ContRepresentation

section LinearAlgebra

variable {G : Type u} {H : Type v} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- `integratedOp` maps $0$ to $0$. -/
theorem integratedOp_zero : integratedOp hπ hcont μ 0 = 0 :=
  map_zero _

/-- Additivity of `integratedOp` on $C_c(G, \mathbb{C})$. -/
theorem integratedOp_add (f₁ f₂ : C_c(G, ℂ)) :
    integratedOp hπ hcont μ (f₁ + f₂) =
      integratedOp hπ hcont μ f₁ + integratedOp hπ hcont μ f₂ :=
  map_add _ f₁ f₂

/-- Complex scalar homogeneity of `integratedOp` on $C_c(G, \mathbb{C})$. -/
theorem integratedOp_smul (c : ℂ) (f : C_c(G, ℂ)) :
    integratedOp hπ hcont μ (c • f) = c • integratedOp hπ hcont μ f :=
  map_smul _ c f

/-- Negation law for `integratedOp` on $C_c(G, \mathbb{C})$. -/
theorem integratedOp_neg (f : C_c(G, ℂ)) :
    integratedOp hπ hcont μ (-f) = -integratedOp hπ hcont μ f :=
  map_neg _ f

/-- Subtraction law for `integratedOp` on $C_c(G, \mathbb{C})$. -/
theorem integratedOp_sub (f₁ f₂ : C_c(G, ℂ)) :
    integratedOp hπ hcont μ (f₁ - f₂) =
      integratedOp hπ hcont μ f₁ - integratedOp hπ hcont μ f₂ :=
  map_sub _ f₁ f₂

/-- Convolution multiplicativity of `integratedOp` with respect to `MeasureTheory.haarConv`. -/
@[simp, grind =]
theorem integratedOp_haarConv [IsTopologicalGroup G] [MeasurableMul G] [μ.IsMulLeftInvariant]
    (f₁ f₂ : C_c(G, ℂ)) :
    integratedOp hπ hcont μ (MeasureTheory.haarConv μ f₁ f₂) =
      integratedOp hπ hcont μ f₁ ∘L integratedOp hπ hcont μ f₂ :=
  integratedOp_convolution hπ hcont μ f₁ f₂

/-- Left-translation equivariance of `integratedOp` on Bruhat smooth functions:
$\pi(L_g f) = \pi(g) \circ \pi(f)$ for any left-invariant locally finite measure $\mu$. -/
theorem integratedOp_translate_left [IsTopologicalGroup G] [MeasurableMul G] [μ.IsMulLeftInvariant]
    (g : G) {f : G → ℂ} (hf : TopologicalGroup.IsBruhatSmooth G f) :
    integratedOp hπ hcont μ (hf.translate_left g).toCc =
      π g ∘L integratedOp hπ hcont μ hf.toCc := by
  have htr : (hf.translate_left g).toCc =
      (TauCeti.CStarAction.trivial (G := G) (A := ℂ)).translate g hf.toCc :=
    CompactlySupportedContinuousMap.ext fun _ ↦ by simp
  rw [htr, integratedOp_def,
    (π.toScalarCovariantRep hπ hcont).integratedOperator_translate μ g hf.toCc]
  rfl

end LinearAlgebra

section AdjointLaw

variable {G : Type u} {H : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Involutive adjoint law of `integratedOp` with respect to `MeasureTheory.haarStar`. -/
@[simp, grind =]
theorem integratedOp_haarStar {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (hcont : π.IsStronglyContinuous) (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) :
    integratedOp hπ hcont μ (MeasureTheory.haarStar f) = (integratedOp hπ hcont μ f).adjoint := by
  rw [MeasureTheory.haarStar_def, integratedOp_twistedInvolution hπ hcont μ f,
    ContinuousLinearMap.star_eq_adjoint]

end AdjointLaw

end ContRepresentation

end StandardAxiomsIntegratedOpAlgebra

/-! ### Section 2: Standard `@[megatheorem_corollary]` Corollaries -/

section ExtendedDixmierMalliavinCorollaries

namespace TopologicalGroup

/-- Right-star unimodular Dixmier–Malliavin factorization: on a unimodular locally compact
Hausdorff Borel group $G$ with left Haar measure $\mu$, every Bruhat smooth function
$f \in \mathcal{D}(G)$ admits a finite factorization
$f = \sum_{i=1}^k \psi_{1, i} \star_\mu \psi_{2, i}^*$ with
$\psi_{1, i}, \psi_{2, i} \in \mathcal{D}(G)$. -/
theorem exists_finset_sum_haarConv_haarStar_of_unimodular {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (huni : MeasureTheory.IsUnimodularGroup G) {f : G → ℂ} (hf : IsBruhatSmooth G f) :
    ∃ (k : ℕ) (ψ₁ ψ₂ : Fin k → G → ℂ) (h₁ : ∀ i : Fin k, IsBruhatSmooth G (ψ₁ i))
      (h₂ : ∀ i : Fin k, IsBruhatSmooth G (ψ₂ i)),
      ∀ g : G, f g = ∑ i : Fin k,
        MeasureTheory.haarConv μ (h₁ i).toCc (MeasureTheory.haarStar (h₂ i).toCc) g := by
  obtain ⟨k, φ₁, φ₂, hφ₁, hφ₂, heq⟩ := dixmier_malliavin_isBruhatConvFactorizable μ hf
  refine ⟨k, φ₁, fun i ↦ (MeasureTheory.haarStar (hφ₂ i).toCc : G → ℂ),
    hφ₁, fun i ↦ (hφ₂ i).haarStar_of_unimodular huni, fun g ↦ ?_⟩
  rw [heq g]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcc : ((hφ₂ i).haarStar_of_unimodular huni).toCc = MeasureTheory.haarStar (hφ₂ i).toCc :=
    CompactlySupportedContinuousMap.ext fun _ ↦ rfl
  rw [hcc, MeasureTheory.haarStar_haarStar]

/-- On a unimodular locally compact Hausdorff Borel group $G$ with left Haar measure $\mu$, the
modular involution $f^*$ of any Bruhat smooth function $f \in \mathcal{D}(G)$ is Bruhat
convolution-factorizable with respect to $\mu$. -/
theorem isBruhatConvFactorizable_haarStar_of_unimodular {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (huni : MeasureTheory.IsUnimodularGroup G) {f : G → ℂ} (hf : IsBruhatSmooth G f) :
    IsBruhatConvFactorizable μ (MeasureTheory.haarStar hf.toCc : G → ℂ) :=
  dixmier_malliavin_isBruhatConvFactorizable μ (hf.haarStar_of_unimodular huni)

/-- Unimodular smooth real Lie-group left-$*$ convolution factorization: on every unimodular
Hausdorff $d$-dimensional smooth real Lie group $G$ with Borel left Haar measure $\mu$, every
$f \in C_c^\infty(G, \mathbb{C})$ admits a finite factorization
$f = \sum_{i=1}^k \psi_{1, i}^* \star_\mu \psi_{2, i}$ with
$\psi_{1, i}, \psi_{2, i} \in \mathcal{D}(G)$. -/
theorem exists_finset_sum_haarStar_haarConv_of_isSmoothCompactlySupported_of_unimodular
    {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} (hG : HasSmoothRealLieStructure d G cs)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (huni : MeasureTheory.IsUnimodularGroup G)
    {f : G → ℂ} (hf : IsSmoothCompactlySupported cs f) :
    ∃ (k : ℕ) (ψ₁ ψ₂ : Fin k → G → ℂ) (h₁ : ∀ i : Fin k, IsBruhatSmooth G (ψ₁ i))
      (h₂ : ∀ i : Fin k, IsBruhatSmooth G (ψ₂ i)),
      ∀ g : G, f g = ∑ i : Fin k,
        MeasureTheory.haarConv μ (MeasureTheory.haarStar (h₁ i).toCc) (h₂ i).toCc g :=
  exists_finset_sum_haarStar_haarConv_of_unimodular μ huni (hf.isBruhatSmooth hG)

/-- Unimodular smooth real Lie-group right-$*$ convolution factorization: on every unimodular
Hausdorff $d$-dimensional smooth real Lie group $G$ with Borel left Haar measure $\mu$, every
$f \in C_c^\infty(G, \mathbb{C})$ admits a finite factorization
$f = \sum_{i=1}^k \psi_{1, i} \star_\mu \psi_{2, i}^*$ with
$\psi_{1, i}, \psi_{2, i} \in \mathcal{D}(G)$. -/
theorem exists_finset_sum_haarConv_haarStar_of_isSmoothCompactlySupported_of_unimodular
    {d : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} (hG : HasSmoothRealLieStructure d G cs)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (huni : MeasureTheory.IsUnimodularGroup G)
    {f : G → ℂ} (hf : IsSmoothCompactlySupported cs f) :
    ∃ (k : ℕ) (ψ₁ ψ₂ : Fin k → G → ℂ) (h₁ : ∀ i : Fin k, IsBruhatSmooth G (ψ₁ i))
      (h₂ : ∀ i : Fin k, IsBruhatSmooth G (ψ₂ i)),
      ∀ g : G, f g = ∑ i : Fin k,
        MeasureTheory.haarConv μ (h₁ i).toCc (MeasureTheory.haarStar (h₂ i).toCc) g :=
  exists_finset_sum_haarConv_haarStar_of_unimodular μ huni (hf.isBruhatSmooth hG)

/-- Combined Gleason–Yamabe and Dixmier–Malliavin Bruhat Dirac elements: every identity
neighborhood $W \in \mathcal{N}(1)$ in a locally compact Hausdorff Borel group $G$ with left Haar
measure $\mu$ supports a real nonnegative integral-$1$ Bruhat smooth function that is also Bruhat
convolution-factorizable with respect to $\mu$. -/
@[megatheorem_corollary]
theorem exists_isBruhatDirac_and_isBruhatConvFactorizable
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ f : G → ℂ, IsBruhatSmooth G f ∧ IsBruhatConvFactorizable μ f ∧
      (∀ g : G, (f g).im = 0 ∧ 0 ≤ (f g).re) ∧ tsupport f ⊆ W ∧ ∫ g, f g ∂μ = 1 := by
  obtain ⟨f, hf, hre, hsupp, hint⟩ :=
    exists_isBruhatSmooth_real_nonneg_tsupport_subset_integral_one μ hW
  exact ⟨f, hf, dixmier_malliavin_isBruhatConvFactorizable μ hf, hre, hsupp, hint⟩

end TopologicalGroup

namespace ContRepresentation

section RepresentationCorollaries

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- **Dixmier–Malliavin operator factorization**: for every strongly continuous unitary
representation $\pi$ of a locally compact Hausdorff Borel group $G$ with left Haar measure $\mu$
and every Bruhat smooth test function $f \in \mathcal{D}(G)$, the integrated operator $\pi(f)$
factors as a finite sum $\sum_{i=1}^k \pi(\varphi_{1, i}) \circ \pi(\varphi_{2, i})$ with
$\varphi_{1, i}, \varphi_{2, i} \in \mathcal{D}(G)$. -/
theorem exists_finset_sum_integratedOp_comp_of_isBruhatSmooth
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {f : G → ℂ} (hf : TopologicalGroup.IsBruhatSmooth G f) :
    ∃ (k : ℕ) (φ₁ φ₂ : Fin k → G → ℂ)
      (h₁ : ∀ i : Fin k, TopologicalGroup.IsBruhatSmooth G (φ₁ i))
      (h₂ : ∀ i : Fin k, TopologicalGroup.IsBruhatSmooth G (φ₂ i)),
      integratedOp hπ hcont μ hf.toCc =
        ∑ i : Fin k, integratedOp hπ hcont μ (h₁ i).toCc ∘L
          integratedOp hπ hcont μ (h₂ i).toCc := by
  obtain ⟨k, φ₁, φ₂, h₁, h₂, heq⟩ :=
    TopologicalGroup.dixmier_malliavin_isBruhatConvFactorizable μ hf
  refine ⟨k, φ₁, φ₂, h₁, h₂, ?_⟩
  have hcc : hf.toCc = ∑ i : Fin k, MeasureTheory.haarConv μ (h₁ i).toCc (h₂ i).toCc :=
    CompactlySupportedContinuousMap.ext fun g ↦ (heq g).trans
      (map_sum (AddMonoidHom.mk' (fun u : C_c(G, ℂ) ↦ u g) fun _ _ ↦ rfl) _ _).symm
  rw [hcc, integratedOp_finset_sum]
  exact Finset.sum_congr rfl fun i _ ↦ integratedOp_haarConv hπ hcont μ (h₁ i).toCc (h₂ i).toCc

/-- Unimodular adjoint operator factorization: on a unimodular locally compact Hausdorff Borel
group $G$ with left Haar measure $\mu$, every integrated Bruhat operator $\pi(f)$ factors as a
finite sum $\sum_{i=1}^k \pi(\psi_{1, i})^* \circ \pi(\psi_{2, i})$ with
$\psi_{1, i}, \psi_{2, i} \in \mathcal{D}(G)$. -/
theorem exists_finset_sum_adjoint_comp_integratedOp_of_isBruhatSmooth_of_unimodular
    (huni : MeasureTheory.IsUnimodularGroup G)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {f : G → ℂ} (hf : TopologicalGroup.IsBruhatSmooth G f) :
    ∃ (k : ℕ) (ψ₁ ψ₂ : Fin k → G → ℂ)
      (h₁ : ∀ i : Fin k, TopologicalGroup.IsBruhatSmooth G (ψ₁ i))
      (h₂ : ∀ i : Fin k, TopologicalGroup.IsBruhatSmooth G (ψ₂ i)),
      integratedOp hπ hcont μ hf.toCc =
        ∑ i : Fin k, (integratedOp hπ hcont μ (h₁ i).toCc).adjoint ∘L
          integratedOp hπ hcont μ (h₂ i).toCc := by
  obtain ⟨k, ψ₁, ψ₂, h₁, h₂, heq⟩ :=
    TopologicalGroup.exists_finset_sum_haarStar_haarConv_of_unimodular μ huni hf
  refine ⟨k, ψ₁, ψ₂, h₁, h₂, ?_⟩
  have hcc : hf.toCc =
      ∑ i : Fin k, MeasureTheory.haarConv μ (MeasureTheory.haarStar (h₁ i).toCc) (h₂ i).toCc :=
    CompactlySupportedContinuousMap.ext fun g ↦ (heq g).trans
      (map_sum (AddMonoidHom.mk' (fun u : C_c(G, ℂ) ↦ u g) fun _ _ ↦ rfl) _ _).symm
  rw [hcc, integratedOp_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integratedOp_haarConv, integratedOp_haarStar]

/-- **Bruhat approximate identity on unitary representations**: for every strongly continuous
unitary representation $\pi$, vector $v \in H$, and $\varepsilon > 0$, there exists a real
nonnegative integral-$1$ Bruhat smooth function $f \in \mathcal{D}(G)$ satisfying
$\|\pi(f)v - v\| < \varepsilon$. -/
theorem exists_isBruhatSmooth_norm_integratedOp_sub_lt
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (v : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : G → ℂ) (hf : TopologicalGroup.IsBruhatSmooth G f),
      (∀ g : G, (f g).im = 0 ∧ 0 ≤ (f g).re) ∧
      ∫ g, f g ∂μ = 1 ∧
      ‖integratedOp hπ hcont μ hf.toCc v - v‖ < ε := by
  let W : Set G := (fun g : G ↦ ‖π g v - v‖) ⁻¹' Set.Iio (ε / 2)
  have hW : W ∈ 𝓝 (1 : G) :=
    (isOpen_Iio.preimage ((hcont v).sub continuous_const).norm).mem_nhds
      (by simp [hε])
  obtain ⟨f, hf, hre, hsupp, hint⟩ :=
    TopologicalGroup.exists_isBruhatSmooth_real_nonneg_tsupport_subset_integral_one μ hW
  refine ⟨f, hf, hre, hint, ?_⟩
  have hf_eq (g : G) : f g = ((f g).re : ℂ) :=
    Complex.ext rfl ((hre g).1.trans (Complex.ofReal_im _).symm)
  have hint_re : ∫ g, (f g).re ∂μ = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_one]
    simpa only [← hf_eq] using hint
  have hint₁ : Integrable (fun g : G ↦ f g • π g v) μ :=
    (π.toScalarCovariantRep hπ hcont).integrable_integrand μ hf.toCc v
  have hint₂ : Integrable (fun g : G ↦ f g • v) μ :=
    (hf.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport).smul_const v
  have hv_eq : ∫ g, f g • v ∂μ = v := by
    rw [integral_smul_const, hint, one_smul]
  have hsub_eq : integratedOp hπ hcont μ hf.toCc v - v = ∫ g, f g • (π g v - v) ∂μ := by
    calc integratedOp hπ hcont μ hf.toCc v - v
        = (∫ g, f g • π g v ∂μ) - ∫ g, f g • v ∂μ := by rw [integratedOp_apply, hv_eq]; rfl
      _ = ∫ g, (f g • π g v - f g • v) ∂μ := (integral_sub hint₁ hint₂).symm
      _ = ∫ g, f g • (π g v - v) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun g ↦ (smul_sub (f g) (π g v) v).symm)
  have hnorm_f (g : G) : ‖f g‖ = (f g).re := by
    conv_lhs => rw [hf_eq g]
    rw [Complex.norm_real, Real.norm_of_nonneg (hre g).2]
  have hpt (g : G) : ‖f g • (π g v - v)‖ ≤ (f g).re * (ε / 2) := by
    rw [norm_smul, hnorm_f g]
    by_cases hg : f g = 0
    · simp [hg]
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hsupp (subset_tsupport f hg))) (hre g).2
  have hint_lhs : Integrable (fun g : G ↦ ‖f g • (π g v - v)‖) μ :=
    ((hint₁.sub hint₂).congr (Eventually.of_forall fun g ↦ (smul_sub (f g) (π g v) v).symm)).norm
  have hint_rhs : Integrable (fun g : G ↦ (f g).re * (ε / 2)) μ :=
    ((Complex.continuous_re.comp hf.continuous).integrable_of_hasCompactSupport
      (hf.hasCompactSupport.comp_left Complex.zero_re)).mul_const (ε / 2)
  calc ‖integratedOp hπ hcont μ hf.toCc v - v‖
      = ‖∫ g, f g • (π g v - v) ∂μ‖ := by rw [hsub_eq]
    _ ≤ ∫ g, ‖f g • (π g v - v)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ g, (f g).re * (ε / 2) ∂μ := integral_mono hint_lhs hint_rhs hpt
    _ = (∫ g, (f g).re ∂μ) * (ε / 2) := integral_mul_const _ _
    _ = ε / 2 := by rw [hint_re, one_mul]
    _ < ε := half_lt_self hε

/-- **Nondegeneracy / vanishing transfer**: if a vector $v \in H$ is annihilated by $\pi(f)$ for
every Bruhat smooth test function $f \in \mathcal{D}(G)$, then $v = 0$. -/
theorem eq_zero_of_forall_isBruhatSmooth_integratedOp_apply_eq_zero
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    {v : H} (hv : ∀ (f : G → ℂ) (hf : TopologicalGroup.IsBruhatSmooth G f),
      integratedOp hπ hcont μ hf.toCc v = 0) :
    v = 0 := by
  by_contra hne
  obtain ⟨f, hf, _, _, hlt⟩ :=
    exists_isBruhatSmooth_norm_integratedOp_sub_lt μ hπ hcont v (norm_pos_iff.mpr hne)
  rw [hv f hf, zero_sub, norm_neg] at hlt
  exact lt_irrefl _ hlt

/-- **Density of the Bruhat Gårding subspace**: for any strongly continuous unitary representation
$\pi$ on a complete complex Hilbert space $H$, the linear span of
$\{\pi(f)v : f \in \mathcal{D}(G),\; v \in H\}$ is dense in $H$. -/
theorem topologicalClosure_span_integratedOp_bruhat_eq_top
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous) :
    (Submodule.span ℂ
      {w : H | ∃ (f : G → ℂ) (hf : TopologicalGroup.IsBruhatSmooth G f) (v : H),
        w = integratedOp hπ hcont μ hf.toCc v}).topologicalClosure = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨f, hf, _, _, hlt⟩ := exists_isBruhatSmooth_norm_integratedOp_sub_lt μ hπ hcont v hε
  refine ⟨integratedOp hπ hcont μ hf.toCc v, Submodule.subset_span ⟨f, hf, v, rfl⟩, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact hlt

/-- **Intertwining equivalence**: a bounded linear map $T : H_1 \to H_2$ intertwines strongly
continuous unitary representations $\pi_1, \pi_2$ on all group elements $g \in G$ if and only if
it intertwines their integrated operators $\pi_1(f), \pi_2(f)$ for all Bruhat smooth test functions
$f \in \mathcal{D}(G)$. -/
theorem intertwines_iff_forall_isBruhatSmooth_integratedOp
    {H₁ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type w} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : ContRepresentation ℂ G H₁} (hπ₁ : π₁.IsUnitary) (hcont₁ : π₁.IsStronglyContinuous)
    {π₂ : ContRepresentation ℂ G H₂} (hπ₂ : π₂.IsUnitary) (hcont₂ : π₂.IsStronglyContinuous)
    (T : H₁ →L[ℂ] H₂) :
    (∀ g : G, T ∘L π₁ g = π₂ g ∘L T) ↔
      (∀ (f : G → ℂ) (hf : TopologicalGroup.IsBruhatSmooth G f),
        T ∘L integratedOp hπ₁ hcont₁ μ hf.toCc =
          integratedOp hπ₂ hcont₂ μ hf.toCc ∘L T) := by
  constructor
  · intro hT f hf
    ext v
    have hint : Integrable (fun g : G ↦ hf.toCc g • π₁ g v) μ :=
      (π₁.toScalarCovariantRep hπ₁ hcont₁).integrable_integrand μ hf.toCc v
    simp only [ContinuousLinearMap.comp_apply, integratedOp_apply]
    rw [← T.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun g ↦ by
      dsimp only
      rw [T.map_smul]
      exact congrArg (hf.toCc g • ·) (congrArg (· v) (hT g)))
  · intro hT g
    let L : Submodule ℂ H₁ :=
      LinearMap.eqLocus (T ∘L π₁ g).toLinearMap (π₂ g ∘L T).toLinearMap
    have hL_closed : IsClosed (L : Set H₁) :=
      isClosed_eq (T ∘L π₁ g).continuous (π₂ g ∘L T).continuous
    have hspan_le : Submodule.span ℂ
        {w : H₁ | ∃ (f : G → ℂ) (hf : TopologicalGroup.IsBruhatSmooth G f) (v : H₁),
          w = integratedOp hπ₁ hcont₁ μ hf.toCc v} ≤ L := by
      rw [Submodule.span_le]
      rintro _ ⟨f, hf, v, rfl⟩
      change (T ∘L π₁ g) (integratedOp hπ₁ hcont₁ μ hf.toCc v) =
        (π₂ g ∘L T) (integratedOp hπ₁ hcont₁ μ hf.toCc v)
      have h1 := congrArg (· v) (integratedOp_translate_left hπ₁ hcont₁ μ g hf)
      have h2 := congrArg (· (T v)) (integratedOp_translate_left hπ₂ hcont₂ μ g hf)
      have h3 := congrArg (· v) (hT _ (hf.translate_left g))
      have h4 := congrArg (· v) (hT f hf)
      simp only [ContinuousLinearMap.comp_apply] at h1 h2 h3 h4 ⊢
      rw [← h1, h3, h2, ← h4]
    have htop_le : (⊤ : Submodule ℂ H₁) ≤ L := by
      rw [← topologicalClosure_span_integratedOp_bruhat_eq_top μ hπ₁ hcont₁]
      exact Submodule.topologicalClosure_minimal _ hspan_le hL_closed
    exact ContinuousLinearMap.ext fun x ↦ htop_le (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ H₁))

/-- **Schur irreducibility equivalence via Bruhat operators**: a strongly continuous unitary
representation $\pi$ on a complete complex Hilbert space $H$ is irreducible unitary if and only if
$H$ is nontrivial and every bounded operator commuting with $\pi(f)$ for all
$f \in \mathcal{D}(G)$ is a scalar multiple of the identity. -/
theorem isIrreducibleUnitary_iff_forall_isBruhatSmooth_commute
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous) :
    π.IsIrreducibleUnitary ↔
      Nontrivial H ∧
        ∀ T : H →L[ℂ] H,
          (∀ (f : G → ℂ) (hf : TopologicalGroup.IsBruhatSmooth G f),
            T ∘L integratedOp hπ hcont μ hf.toCc = integratedOp hπ hcont μ hf.toCc ∘L T) →
          ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ H := by
  rw [isIrreducibleUnitary_iff]
  refine ⟨fun ⟨hnt, _, hschur⟩ ↦ ⟨hnt, fun T hT ↦ hschur T
      ((intertwines_iff_forall_isBruhatSmooth_integratedOp μ hπ hcont hπ hcont T).mpr hT)⟩,
    fun ⟨hnt, hschur⟩ ↦ ⟨hnt, hπ, fun T hT ↦ hschur T
      ((intertwines_iff_forall_isBruhatSmooth_integratedOp μ hπ hcont hπ hcont T).mp hT)⟩⟩

/-- **Closed invariant subspace equivalence**: a closed $\mathbb{C}$-subspace $M \le H$ is
$\pi(g)$-invariant for all $g \in G$ if and only if it is $\pi(f)$-invariant for all Bruhat smooth
test functions $f \in \mathcal{D}(G)$. -/
theorem isClosed_invariant_iff_forall_isBruhatSmooth_integratedOp
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hcont : π.IsStronglyContinuous)
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) :
    (∀ g : G, ∀ v ∈ M, π g v ∈ M) ↔
      (∀ (f : G → ℂ) (hf : TopologicalGroup.IsBruhatSmooth G f),
        ∀ v ∈ M, integratedOp hπ hcont μ hf.toCc v ∈ M) := by
  constructor
  · intro hM_inv f hf v hv
    have _ : CompleteSpace M := hM.completeSpace_coe
    have hint : Integrable (fun g : G ↦ hf.toCc g • π g v) μ :=
      (π.toScalarCovariantRep hπ hcont).integrable_integrand μ hf.toCc v
    rw [← Submodule.orthogonal_orthogonal M, Submodule.mem_orthogonal]
    intro w hw
    rw [integratedOp_apply, ← integral_inner hint]
    have hzero : ∀ g : G, ⟪w, hf.toCc g • π g v⟫_ℂ = 0 := fun g ↦ by
      rw [inner_smul_right, (Submodule.mem_orthogonal' M w).mp hw _ (hM_inv g v hv), mul_zero]
    simp_rw [hzero]
    exact integral_zero G ℂ
  · intro hM_int g v hv
    rw [← SetLike.mem_coe, ← hM.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨f, hf, _, _, hlt⟩ := exists_isBruhatSmooth_norm_integratedOp_sub_lt μ hπ hcont v hε
    refine ⟨integratedOp hπ hcont μ (hf.translate_left g).toCc v,
      hM_int _ (hf.translate_left g) v hv, ?_⟩
    have htr := congrArg (· v) (integratedOp_translate_left hπ hcont μ g hf)
    simp only [ContinuousLinearMap.comp_apply] at htr
    rw [htr, dist_eq_norm, ← map_sub (π g), hπ.norm_map g, norm_sub_rev]
    exact hlt

end RepresentationCorollaries

end ContRepresentation

end ExtendedDixmierMalliavinCorollaries
