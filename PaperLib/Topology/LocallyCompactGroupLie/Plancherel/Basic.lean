module

public import PaperLib.Topology.LocallyCompactGroupLie.DirectIntegral
public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt

/-!
# Type I Plancherel Dual Realizations, Finite Witnesses, and Unimodularity Sharpness

This module defines Type I Plancherel dual realizations (`TopologicalGroup.IsPlancherelDual`) of
locally compact topological groups equipped with a left Haar measure, develops the associated
integrated fiber operator API (`TopologicalGroup.IsPlancherelDual.fiberOp`), establishes explicit
(under standard Lean axioms) Plancherel dual realizations on $\mathbb{Z}/2\mathbb{Z}$ and the Klein
four-group
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ together with a zero-measure negative
witness, and proves (under standard Lean axioms) unimodularity sharpness counterexamples showing
that
no non-unimodular
locally compact group (in particular the second-countable dyadic affine group
$\mathbb{Z} \ltimes_2 \mathbb{R}$) admits a Plancherel dual realization.

## Main declarations

- `TopologicalGroup.IsPlancherelDual`, `TopologicalGroup.IsPlancherelDual.fiberOp`,
  `TopologicalGroup.IsPlancherelDual.fiberOp_haarConv`,
  `TopologicalGroup.IsPlancherelDual.fiberOp_haarStar`,
  `TopologicalGroup.IsPlancherelDual.integral_norm_sq_eq`: Type I Plancherel dual realizations of
  locally compact Borel topological groups with left Haar measure and their integrated fiber
  operator $*$-algebra projections.
- `TopologicalGroup.zmodTwoPlancherelRep`, `TopologicalGroup.zmodTwoPlancherelMeasure`,
  `TopologicalGroup.isPlancherelDual_zmod_two`,
  `TopologicalGroup.not_isPlancherelDual_zero_measure_zmod_two`,
  `TopologicalGroup.zmodTwoProdPlancherelRep`, `TopologicalGroup.zmodTwoProdPlancherelMeasure`,
  `TopologicalGroup.isPlancherelDual_zmod_two_prod`: concrete (under standard Lean axioms)
  Plancherel
  dual realizations
  on `Multiplicative (ZMod 2)` and `Multiplicative (ZMod 2 × ZMod 2)`, and a zero-measure negative
  witness.
- `TopologicalGroup.not_exists_isPlancherelDual_of_not_isUnimodularGroup`,
  `TopologicalGroup.exists_nontrivial_secondCountable_not_exists_isPlancherelDual`: proved under
  standard Lean axioms, unimodularity sharpness counterexamples for Plancherel dual existence.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped CompactlySupported ENNReal InnerProductSpace NNReal Pointwise Topology

namespace TopologicalGroup

universe u v w

/-! ### Type I Plancherel dual realizations -/

section PlancherelDual

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]
  {X : Type*} [MeasurableSpace X] (μPl : Measure X)
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  [∀ x, CompleteSpace (H x)]

/-- A **Plancherel dual realization** $(X, \mu_{\mathrm{Pl}}, (e_n)_{n \in \mathbb{N}},
(\pi_x)_{x \in X})$ of a locally compact topological group $(G, \mu)$ equipped with its Borel
$\sigma$-algebra and a left Haar measure $\mu$ consists of a $\sigma$-finite Plancherel measure
$\mu_{\mathrm{Pl}}$ on $X$, a fundamental measurable sequence $e$ on complete complex Hilbert
fibers $H(x)$, and a family $\pi_x$ of pairwise unitarily inequivalent strongly continuous
irreducible unitary representations of $G$ on $H(x)$ forming $\mu_{\mathrm{Pl}}$-bounded measurable
operator fields at each $g \in G$, such that for every Bruhat test function $f \in \mathcal{D}(G)$,
$\pi_x(f)$ is Hilbert–Schmidt $\mu_{\mathrm{Pl}}$-almost everywhere,
$x \mapsto \|\pi_x(f)\|_{\mathrm{HS}}^2$ is $\mu_{\mathrm{Pl}}$-integrable, and
$\int_G |f(g)|^2\,d\mu(g) = \int_X \|\pi_x(f)\|_{\mathrm{HS}}^2\,d\mu_{\mathrm{Pl}}(x)$. -/
def IsPlancherelDual (e : ℕ → ∀ x : X, H x)
    (π : ∀ x : X, ContRepresentation ℂ G (H x)) : Prop :=
  MeasureTheory.IsUnimodularGroup G ∧
    SigmaFinite μPl ∧
    MeasureTheory.IsFundamentalMeasurableSeq e ∧
    (∀ g : G, MeasureTheory.IsBoundedMeasurableOpField e μPl (fun x ↦ π x g)) ∧
    ∃ (hrep : ∀ x : X, (π x).IsStronglyContinuous ∧ (π x).IsIrreducibleUnitary),
      (∀ ⦃x₁ x₂ : X⦄, x₁ ≠ x₂ → ¬ (π x₁).IsUnitarilyEquiv (π x₂)) ∧
      ∀ (f : C_c(G, ℂ)), IsBruhatSmooth G (f : G → ℂ) →
        (∀ᵐ x ∂μPl,
          (ContRepresentation.integratedOp (hrep x).2.2.1 (hrep x).1 μ f).IsHilbertSchmidt) ∧
        Integrable (fun x : X ↦
          (ContRepresentation.integratedOp (hrep x).2.2.1 (hrep x).1 μ f).hilbertSchmidtNorm ^
            2) μPl ∧
        (∫ g : G, ‖f g‖ ^ 2 ∂μ) =
          ∫ x : X,
            (ContRepresentation.integratedOp (hrep x).2.2.1 (hrep x).1 μ f).hilbertSchmidtNorm ^
              2 ∂μPl

/-- Definitional characterization of `IsPlancherelDual`. -/
lemma isPlancherelDual_def (e : ℕ → ∀ x : X, H x)
    (π : ∀ x : X, ContRepresentation ℂ G (H x)) :
    IsPlancherelDual μ μPl e π =
      (MeasureTheory.IsUnimodularGroup G ∧
        SigmaFinite μPl ∧
        MeasureTheory.IsFundamentalMeasurableSeq e ∧
        (∀ g : G, MeasureTheory.IsBoundedMeasurableOpField e μPl (fun x ↦ π x g)) ∧
        ∃ (hrep : ∀ x : X, (π x).IsStronglyContinuous ∧ (π x).IsIrreducibleUnitary),
          (∀ ⦃x₁ x₂ : X⦄, x₁ ≠ x₂ → ¬ (π x₁).IsUnitarilyEquiv (π x₂)) ∧
          ∀ (f : C_c(G, ℂ)), IsBruhatSmooth G (f : G → ℂ) →
            (∀ᵐ x ∂μPl,
              (ContRepresentation.integratedOp (hrep x).2.2.1 (hrep x).1 μ f).IsHilbertSchmidt) ∧
            Integrable (fun x : X ↦
              (ContRepresentation.integratedOp (hrep x).2.2.1 (hrep x).1 μ f).hilbertSchmidtNorm ^
                2) μPl ∧
            (∫ g : G, ‖f g‖ ^ 2 ∂μ) =
              ∫ x : X,
                (ContRepresentation.integratedOp (hrep x).2.2.1 (hrep x).1 μ f).hilbertSchmidtNorm ^
                  2 ∂μPl) :=
  rfl

/-- Characterization of `IsPlancherelDual` in terms of unimodularity, $\sigma$-finiteness,
a measurable field of pairwise inequivalent irreducible unitary representations, and the diagonal
Plancherel norm-square identity on Bruhat test functions. -/
@[grind =]
theorem isPlancherelDual_iff (e : ℕ → ∀ x : X, H x)
    (π : ∀ x : X, ContRepresentation ℂ G (H x)) :
    IsPlancherelDual μ μPl e π ↔
      MeasureTheory.IsUnimodularGroup G ∧
        SigmaFinite μPl ∧
        MeasureTheory.IsFundamentalMeasurableSeq e ∧
        (∀ g : G, MeasureTheory.IsBoundedMeasurableOpField e μPl (fun x ↦ π x g)) ∧
        ∃ (hrep : ∀ x : X, (π x).IsStronglyContinuous ∧ (π x).IsIrreducibleUnitary),
          (∀ ⦃x₁ x₂ : X⦄, x₁ ≠ x₂ → ¬ (π x₁).IsUnitarilyEquiv (π x₂)) ∧
          ∀ (f : C_c(G, ℂ)), IsBruhatSmooth G (f : G → ℂ) →
            (∀ᵐ x ∂μPl,
              (ContRepresentation.integratedOp (hrep x).2.2.1 (hrep x).1 μ f).IsHilbertSchmidt) ∧
            Integrable (fun x : X ↦
              (ContRepresentation.integratedOp (hrep x).2.2.1 (hrep x).1 μ f).hilbertSchmidtNorm ^
                2) μPl ∧
            (∫ g : G, ‖f g‖ ^ 2 ∂μ) =
              ∫ x : X,
                (ContRepresentation.integratedOp (hrep x).2.2.1 (hrep x).1 μ f).hilbertSchmidtNorm ^
                  2 ∂μPl :=
  Iff.rfl

section Projections

variable {μ μPl} {e : ℕ → ∀ x : X, H x} {π : ∀ x : X, ContRepresentation ℂ G (H x)}

/-- Unimodularity of $G$ extracted from a Plancherel dual realization. -/
theorem IsPlancherelDual.isUnimodularGroup (hPl : IsPlancherelDual μ μPl e π) :
    MeasureTheory.IsUnimodularGroup G := hPl.1

/-- $\sigma$-finiteness of the Plancherel measure $\mu_{\mathrm{Pl}}$. -/
theorem IsPlancherelDual.sigmaFinite (hPl : IsPlancherelDual μ μPl e π) : SigmaFinite μPl :=
  hPl.2.1

/-- Fundamental measurable sequence property of $e$ from `IsPlancherelDual`. -/
theorem IsPlancherelDual.isFundamentalMeasurableSeq (hPl : IsPlancherelDual μ μPl e π) :
    MeasureTheory.IsFundamentalMeasurableSeq e := hPl.2.2.1

/-- Bounded measurable operator field property of $x \mapsto \pi_x(g)$ from `IsPlancherelDual`. -/
theorem IsPlancherelDual.isBoundedMeasurableOpField (hPl : IsPlancherelDual μ μPl e π) (g : G) :
    MeasureTheory.IsBoundedMeasurableOpField e μPl (fun x ↦ π x g) := hPl.2.2.2.1 g

/-- Strong continuity of every fiber representation $\pi_x$ in a Plancherel dual realization. -/
theorem IsPlancherelDual.isStronglyContinuous (hPl : IsPlancherelDual μ μPl e π) (x : X) :
    (π x).IsStronglyContinuous := (hPl.2.2.2.2.choose x).1

/-- Irreducible unitarity of every fiber representation $\pi_x$ in a Plancherel dual realization. -/
theorem IsPlancherelDual.isIrreducibleUnitary (hPl : IsPlancherelDual μ μPl e π) (x : X) :
    (π x).IsIrreducibleUnitary := (hPl.2.2.2.2.choose x).2

/-- Unitarity of every fiber representation $\pi_x$ in a Plancherel dual realization. -/
theorem IsPlancherelDual.isUnitary (hPl : IsPlancherelDual μ μPl e π) (x : X) :
    (π x).IsUnitary := (hPl.isIrreducibleUnitary x).2.1

/-- Pairwise unitary inequivalence of distinct fiber representations in a Plancherel dual
realization. -/
theorem IsPlancherelDual.not_isUnitarilyEquiv (hPl : IsPlancherelDual μ μPl e π)
    {x₁ x₂ : X} (hne : x₁ ≠ x₂) : ¬ (π x₁).IsUnitarilyEquiv (π x₂) :=
  hPl.2.2.2.2.choose_spec.1 hne

/-- The integrated fiber operator $\pi_x(f) \in \mathcal{B}(H(x))$ at $x \in X$ associated to
$f \in C_c(G, \mathbb{C})$ under a Plancherel dual realization. -/
noncomputable def IsPlancherelDual.fiberOp (hPl : IsPlancherelDual μ μPl e π)
    (f : C_c(G, ℂ)) (x : X) : H x →L[ℂ] H x :=
  ContRepresentation.integratedOp (hPl.isUnitary x) (hPl.isStronglyContinuous x) μ f

/-- Definitional formula for `IsPlancherelDual.fiberOp`. -/
lemma IsPlancherelDual.fiberOp_def (hPl : IsPlancherelDual μ μPl e π) (f : C_c(G, ℂ)) (x : X) :
    hPl.fiberOp f x =
      ContRepresentation.integratedOp (hPl.isUnitary x) (hPl.isStronglyContinuous x) μ f := rfl

@[simp, grind =]
theorem IsPlancherelDual.fiberOp_apply (hPl : IsPlancherelDual μ μPl e π)
    (f : C_c(G, ℂ)) (x : X) (v : H x) :
    hPl.fiberOp f x v = ∫ g, f g • π x g v ∂μ :=
  ContRepresentation.integratedOp_apply _ _ μ f v

@[simp]
theorem IsPlancherelDual.fiberOp_zero (hPl : IsPlancherelDual μ μPl e π) (x : X) :
    hPl.fiberOp 0 x = 0 := map_zero _

@[simp]
theorem IsPlancherelDual.fiberOp_add (hPl : IsPlancherelDual μ μPl e π)
    (f₁ f₂ : C_c(G, ℂ)) (x : X) :
    hPl.fiberOp (f₁ + f₂) x = hPl.fiberOp f₁ x + hPl.fiberOp f₂ x := map_add _ f₁ f₂

@[simp]
theorem IsPlancherelDual.fiberOp_sub (hPl : IsPlancherelDual μ μPl e π)
    (f₁ f₂ : C_c(G, ℂ)) (x : X) :
    hPl.fiberOp (f₁ - f₂) x = hPl.fiberOp f₁ x - hPl.fiberOp f₂ x := map_sub _ f₁ f₂

@[simp]
theorem IsPlancherelDual.fiberOp_smul (hPl : IsPlancherelDual μ μPl e π)
    (c : ℂ) (f : C_c(G, ℂ)) (x : X) :
    hPl.fiberOp (c • f) x = c • hPl.fiberOp f x := map_smul _ c f

/-- Finite-sum linearity of `IsPlancherelDual.fiberOp`. -/
theorem IsPlancherelDual.fiberOp_finset_sum {ι : Type*} (hPl : IsPlancherelDual μ μPl e π)
    (s : Finset ι) (φ : ι → C_c(G, ℂ)) (x : X) :
    hPl.fiberOp (∑ i ∈ s, φ i) x = ∑ i ∈ s, hPl.fiberOp (φ i) x := map_sum _ φ s

/-- Multiplicativity $\pi_x(f_1 \star_\mu f_2) = \pi_x(f_1) \circ \pi_x(f_2)$ of
`IsPlancherelDual.fiberOp` with respect to Haar convolution. -/
@[simp]
theorem IsPlancherelDual.fiberOp_haarConv (hPl : IsPlancherelDual μ μPl e π)
    (f₁ f₂ : C_c(G, ℂ)) (x : X) :
    hPl.fiberOp (MeasureTheory.haarConv μ f₁ f₂) x =
      hPl.fiberOp f₁ x ∘L hPl.fiberOp f₂ x :=
  ContRepresentation.integratedOp_convolution (hPl.isUnitary x) (hPl.isStronglyContinuous x)
    μ f₁ f₂

/-- Involution compatibility $\pi_x(f^*) = \pi_x(f)^*$ of `IsPlancherelDual.fiberOp` with respect
to `MeasureTheory.haarStar`. -/
@[simp]
theorem IsPlancherelDual.fiberOp_haarStar (hPl : IsPlancherelDual μ μPl e π)
    (f : C_c(G, ℂ)) (x : X) :
    hPl.fiberOp (MeasureTheory.haarStar f) x =
      ContinuousLinearMap.adjoint (hPl.fiberOp f x) := by
  rw [fiberOp_def, fiberOp_def, MeasureTheory.haarStar_def,
    ContRepresentation.integratedOp_twistedInvolution, ContinuousLinearMap.star_eq_adjoint]

/-- Almost-everywhere Hilbert–Schmidt property of `hPl.fiberOp f` for Bruhat test functions. -/
theorem IsPlancherelDual.ae_isHilbertSchmidt (hPl : IsPlancherelDual μ μPl e π)
    {f : C_c(G, ℂ)} (hf : IsBruhatSmooth G (f : G → ℂ)) :
    ∀ᵐ x ∂μPl, (hPl.fiberOp f x).IsHilbertSchmidt :=
  (hPl.2.2.2.2.choose_spec.2 f hf).1

/-- Integrability of $x \mapsto \|\pi_x(f)\|_{\mathrm{HS}}^2$ for Bruhat test functions. -/
theorem IsPlancherelDual.integrable_sq_hilbertSchmidtNorm (hPl : IsPlancherelDual μ μPl e π)
    {f : C_c(G, ℂ)} (hf : IsBruhatSmooth G (f : G → ℂ)) :
    Integrable (fun x : X ↦ (hPl.fiberOp f x).hilbertSchmidtNorm ^ 2) μPl :=
  (hPl.2.2.2.2.choose_spec.2 f hf).2.1

/-- Diagonal Plancherel norm-square identity
$\int_G \|f(g)\|^2\,d\mu = \int_X \|\pi_x(f)\|_{\mathrm{HS}}^2\,d\mu_{\mathrm{Pl}}$ for Bruhat test
functions. -/
theorem IsPlancherelDual.integral_norm_sq_eq (hPl : IsPlancherelDual μ μPl e π)
    {f : C_c(G, ℂ)} (hf : IsBruhatSmooth G (f : G → ℂ)) :
    (∫ g : G, ‖f g‖ ^ 2 ∂μ) = ∫ x : X, (hPl.fiberOp f x).hilbertSchmidtNorm ^ 2 ∂μPl :=
  (hPl.2.2.2.2.choose_spec.2 f hf).2.2

end Projections

end PlancherelDual

/-! ### Explicit $\mathbb{Z}/2\mathbb{Z}$ and Klein four-group Plancherel realizations -/

section ZModTwoPlancherel

private lemma mul_zmod_two_eq_or (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact (hz (Multiplicative.toAdd g)).imp (fun h ↦ Multiplicative.toAdd.injective h)
    (fun h ↦ Multiplicative.toAdd.injective h)

private lemma mul_zmod_two_one_ne_ofAdd_one :
    (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2) :=
  fun h ↦ zero_ne_one (congrArg Multiplicative.toAdd h)

/-- The two-point irreducible unitary dual family on `Bool` for `Multiplicative (ZMod 2)`:
`false` carries the trivial character and `true` carries `ContRepresentation.zmodTwoSignRep`. -/
noncomputable def zmodTwoPlancherelRep (b : Bool) :
    ContRepresentation ℂ (Multiplicative (ZMod 2)) ℂ :=
  if b then ContRepresentation.zmodTwoSignRep
  else ContRepresentation.trivial ℂ (Multiplicative (ZMod 2)) ℂ

/-- Definitional formula for `zmodTwoPlancherelRep`. -/
lemma zmodTwoPlancherelRep_def (b : Bool) :
    zmodTwoPlancherelRep b = if b then ContRepresentation.zmodTwoSignRep
      else ContRepresentation.trivial ℂ (Multiplicative (ZMod 2)) ℂ := rfl

@[simp, grind =]
theorem zmodTwoPlancherelRep_false :
    zmodTwoPlancherelRep false = ContRepresentation.trivial ℂ (Multiplicative (ZMod 2)) ℂ := rfl

@[simp, grind =]
theorem zmodTwoPlancherelRep_true :
    zmodTwoPlancherelRep true = ContRepresentation.zmodTwoSignRep := rfl

/-- The Plancherel measure $(2\mu(\{1\}))^{-1} \cdot \mathrm{count}$ on `Bool` dual to a left Haar
measure $\mu$ on `Multiplicative (ZMod 2)`. -/
noncomputable def zmodTwoPlancherelMeasure
    {mG : MeasurableSpace (Multiplicative (ZMod 2))}
    (μ : @Measure (Multiplicative (ZMod 2)) mG) : Measure Bool :=
  ((2 * μ {(1 : Multiplicative (ZMod 2))})⁻¹) • (Measure.count : Measure Bool)

/-- Definitional formula for `zmodTwoPlancherelMeasure`. -/
lemma zmodTwoPlancherelMeasure_def {mG : MeasurableSpace (Multiplicative (ZMod 2))}
    (μ : @Measure (Multiplicative (ZMod 2)) mG) :
    zmodTwoPlancherelMeasure μ =
      ((2 * μ {(1 : Multiplicative (ZMod 2))})⁻¹) • (Measure.count : Measure Bool) := rfl

/-- **Concrete Plancherel dual realization of $\mathbb{Z}/2\mathbb{Z}$.** Equipped with its
discrete topology, Borel $\sigma$-algebra, and any left Haar measure $\mu$,
`Multiplicative (ZMod 2)` admits an explicit Plancherel dual realization over `Bool` with constant
fiber $\mathbb{C}$, fundamental sequence $e_n(b) = 1$, representation family
`zmodTwoPlancherelRep`, and Plancherel measure `zmodTwoPlancherelMeasure μ`. -/
theorem isPlancherelDual_zmod_two
    {tG : TopologicalSpace (Multiplicative (ZMod 2))}
    [@DiscreteTopology (Multiplicative (ZMod 2)) tG]
    {mG : MeasurableSpace (Multiplicative (ZMod 2))}
    [@BorelSpace (Multiplicative (ZMod 2)) tG mG]
    (μ : @Measure (Multiplicative (ZMod 2)) mG)
    [@Measure.IsHaarMeasure (Multiplicative (ZMod 2)) _ tG mG μ] :
    @IsPlancherelDual (Multiplicative (ZMod 2)) _ tG _ _ mG _ μ _ Bool _
      (zmodTwoPlancherelMeasure μ) (fun _ ↦ ℂ) _ _ _
      (fun _ _ ↦ (1 : ℂ)) zmodTwoPlancherelRep := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := tG
  let _ : MeasurableSpace (Multiplicative (ZMod 2)) := mG
  let G := Multiplicative (ZMod 2)
  let g₁ : G := Multiplicative.ofAdd (1 : ZMod 2)
  have h1_pos : 0 < μ {(1 : G)} := (isOpen_discrete {(1 : G)}).measure_pos μ ⟨1, rfl⟩
  have h1_lt_top : μ {(1 : G)} < ⊤ := (isCompact_singleton (x := (1 : G))).measure_lt_top
  let m₀ : ℝ := (μ {(1 : G)}).toReal
  have hm₀_pos : 0 < m₀ := ENNReal.toReal_pos h1_pos.ne' h1_lt_top.ne
  have hμ_g₁ : μ {g₁} = μ {(1 : G)} := by
    rw [← show g₁ • ({(1 : G)} : Set G) = {g₁} by simp, measure_smul]
  have hinv_ne_top : (2 * μ {(1 : G)})⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (mul_ne_zero two_ne_zero h1_pos.ne')
  have _ : IsFiniteMeasure (zmodTwoPlancherelMeasure μ) :=
    zmodTwoPlancherelMeasure_def μ ▸ Measure.smul_finite _ hinv_ne_top
  have hunitary (b : Bool) : (zmodTwoPlancherelRep b).IsUnitary := by
    cases b
    · exact ContRepresentation.isUnitary_trivial
    · exact ContRepresentation.isUnitary_zmodTwoSignRep
  have hsc (b : Bool) : (zmodTwoPlancherelRep b).IsStronglyContinuous := by
    cases b
    · exact ContRepresentation.isStronglyContinuous_trivial
    · exact ContRepresentation.isStronglyContinuous_zmodTwoSignRep
  refine ⟨MeasureTheory.isUnimodularGroup_of_commGroup G, inferInstance,
    MeasureTheory.isFundamentalMeasurableSeq_const_complex Bool,
    fun g ↦ ⟨fun _ _ _ ↦ Measurable.of_discrete, 1, zero_le_one,
      Eventually.of_forall fun b ↦ (hunitary b).norm_le_one g⟩,
    ⟨fun b ↦ ⟨hsc b, (hunitary b).isIrreducibleUnitary_complex⟩, ?_, ?_⟩⟩
  · intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · exact ContRepresentation.not_isUnitarilyEquiv_trivial_zmodTwoSignRep
    · exact fun h ↦ ContRepresentation.not_isUnitarilyEquiv_trivial_zmodTwoSignRep h.symm
    · exact (hne rfl).elim
  · intro f _
    refine ⟨Eventually.of_forall fun _ ↦ ContinuousLinearMap.isHilbertSchmidt_complex _,
      Integrable.of_finite, ?_⟩
    have hunivG : (Finset.univ : Finset G) = {1, g₁} := by
      ext g; simpa [g₁] using mul_zmod_two_eq_or g
    have hunivB : (Finset.univ : Finset Bool) = {false, true} := by decide
    have hintG_C (φ : G → ℂ) : ∫ g, φ g ∂μ = (m₀ : ℂ) * (φ 1 + φ g₁) := by
      rw [integral_fintype Integrable.of_finite, hunivG,
        Finset.sum_pair mul_zmod_two_one_ne_ofAdd_one]
      simp only [Measure.real, Complex.real_smul]
      rw [hμ_g₁]
      change (m₀ : ℂ) * φ 1 + (m₀ : ℂ) * φ g₁ = (m₀ : ℂ) * (φ 1 + φ g₁); ring
    have hintG_R (φ : G → ℝ) : ∫ g, φ g ∂μ = m₀ * (φ 1 + φ g₁) := by
      rw [integral_fintype Integrable.of_finite, hunivG,
        Finset.sum_pair mul_zmod_two_one_ne_ofAdd_one]
      simp only [Measure.real, smul_eq_mul]
      rw [hμ_g₁]
      change m₀ * φ 1 + m₀ * φ g₁ = m₀ * (φ 1 + φ g₁); ring
    have hop_false :
        (ContRepresentation.integratedOp (hunitary false) (hsc false) μ f) 1 =
          (m₀ : ℂ) * (f 1 + f g₁) := by
      rw [ContRepresentation.integratedOp_apply,
        show (fun g : G ↦ f g • zmodTwoPlancherelRep false g (1 : ℂ)) = f by ext; simp, hintG_C]
    have hop_true :
        (ContRepresentation.integratedOp (hunitary true) (hsc true) μ f) 1 =
          (m₀ : ℂ) * (f 1 - f g₁) := by
      rw [ContRepresentation.integratedOp_apply,
        show (fun g : G ↦ f g • zmodTwoPlancherelRep true g (1 : ℂ)) =
          fun g ↦ f g * ContRepresentation.zmodTwoSign g by ext; simp [mul_comm], hintG_C]
      simp [g₁, sub_eq_add_neg]
    have hPl_toReal (b : Bool) : ((zmodTwoPlancherelMeasure μ) {b}).toReal = (2 * m₀)⁻¹ := by
      rw [zmodTwoPlancherelMeasure_def, smul_apply, Measure.count_singleton b, smul_eq_mul, mul_one,
        ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    have hintB (ψ : Bool → ℝ) :
        ∫ b, ψ b ∂(zmodTwoPlancherelMeasure μ) = (2 * m₀)⁻¹ * (ψ false + ψ true) := by
      rw [integral_fintype Integrable.of_finite, hunivB, Finset.sum_pair Bool.false_ne_true]
      simp only [Measure.real, hPl_toReal, smul_eq_mul]; ring
    rw [hintG_R, hintB]
    simp only [ContinuousLinearMap.hilbertSchmidtNorm_complex_eq_norm_apply_one]
    rw [hop_false, hop_true, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm₀_pos.le]
    have hpar : ‖f 1 + f g₁‖ ^ 2 + ‖f 1 - f g₁‖ ^ 2 = 2 * (‖f 1‖ ^ 2 + ‖f g₁‖ ^ 2) := by
      have hp := parallelogram_law_with_norm ℝ (f 1) (f g₁); nlinarith
    calc m₀ * (‖f 1‖ ^ 2 + ‖f g₁‖ ^ 2)
        = (2 * m₀)⁻¹ * (m₀ ^ 2 * (2 * (‖f 1‖ ^ 2 + ‖f g₁‖ ^ 2))) := by field_simp [hm₀_pos.ne']
      _ = (2 * m₀)⁻¹ * (m₀ ^ 2 * (‖f 1 + f g₁‖ ^ 2 + ‖f 1 - f g₁‖ ^ 2)) := by rw [hpar]
      _ = (2 * m₀)⁻¹ * ((m₀ * ‖f 1 + f g₁‖) ^ 2 + (m₀ * ‖f 1 - f g₁‖) ^ 2) := by ring

/-- **Negative `[Nontrivial]` witness for `IsPlancherelDual`.** Replacing the Plancherel measure on
`Bool` by the zero measure `0` fails `IsPlancherelDual` for every representation family
$\pi$ of `Multiplicative (ZMod 2)` on $\mathbb{C}$. -/
theorem not_isPlancherelDual_zero_measure_zmod_two
    {tG : TopologicalSpace (Multiplicative (ZMod 2))}
    [@DiscreteTopology (Multiplicative (ZMod 2)) tG]
    {mG : MeasurableSpace (Multiplicative (ZMod 2))}
    [@BorelSpace (Multiplicative (ZMod 2)) tG mG]
    (μ : @Measure (Multiplicative (ZMod 2)) mG)
    [@Measure.IsHaarMeasure (Multiplicative (ZMod 2)) _ tG mG μ]
    (e : ℕ → Bool → ℂ) (π : Bool → ContRepresentation ℂ (Multiplicative (ZMod 2)) ℂ) :
    ¬ @IsPlancherelDual (Multiplicative (ZMod 2)) _ tG _ _ mG _ μ _ Bool _ (0 : Measure Bool)
        (fun _ ↦ ℂ) _ _ _ e π := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := tG
  let _ : MeasurableSpace (Multiplicative (ZMod 2)) := mG
  intro hPl
  let G := Multiplicative (ZMod 2)
  have _ : CompactSpace (⊤ : OpenSubgroup G) := Finite.compactSpace
  have hbru : IsBruhatSmooth G (fun _ : G ↦ (1 : ℂ)) := by
    simpa using (isElementaryBruhatSmooth_indicator_const (⊤ : OpenSubgroup G) 1).isBruhatSmooth
  have heq := hPl.integral_norm_sq_eq (f := hbru.toCc) hbru
  simp only [IsBruhatSmooth.toCc_apply, norm_one, one_pow, integral_zero_measure] at heq
  have hpos : 0 < ∫ _ : G, (1 : ℝ) ∂μ :=
    continuous_const.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (1 : G))
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ zero_le_one) (one_ne_zero : (1 : ℝ) ≠ 0)
  exact hpos.ne' heq

/-- The four-point irreducible unitary dual family on `Bool × Bool` for the Klein four-group
`Multiplicative (ZMod 2 × ZMod 2)`, formed as the product of the trivial/sign characters on each
`ZMod 2` factor. -/
noncomputable def zmodTwoProdPlancherelRep (b : Bool × Bool) :
    ContRepresentation ℂ (Multiplicative (ZMod 2 × ZMod 2)) ℂ :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦
        ((if b.1 then
            ContRepresentation.zmodTwoSign (Multiplicative.ofAdd (Multiplicative.toAdd g).1)
          else 1) *
         (if b.2 then
            ContRepresentation.zmodTwoSign (Multiplicative.ofAdd (Multiplicative.toAdd g).2)
          else 1)) • (1 : ℂ →L[ℂ] ℂ)
      map_one' := by cases b.1 <;> cases b.2 <;> simp
      map_mul' := fun g h ↦ by
        cases b.1 <;> cases b.2 <;>
          simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ofAdd_add,
            ContRepresentation.zmodTwoSign_mul, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul,
            smul_mul_smul_comm]
        · ring_nf }

/-- Definitional characterization of `zmodTwoProdPlancherelRep` on group elements. -/
lemma zmodTwoProdPlancherelRep_def (b : Bool × Bool)
    (g : Multiplicative (ZMod 2 × ZMod 2)) :
    zmodTwoProdPlancherelRep b g =
      ((if b.1 then
          ContRepresentation.zmodTwoSign (Multiplicative.ofAdd (Multiplicative.toAdd g).1)
        else 1) *
       (if b.2 then
          ContRepresentation.zmodTwoSign (Multiplicative.ofAdd (Multiplicative.toAdd g).2)
        else 1)) • (1 : ℂ →L[ℂ] ℂ) := rfl

@[simp, grind =]
theorem zmodTwoProdPlancherelRep_apply (b : Bool × Bool)
    (g : Multiplicative (ZMod 2 × ZMod 2)) (z : ℂ) :
    zmodTwoProdPlancherelRep b g z =
      ((if b.1 then
          ContRepresentation.zmodTwoSign (Multiplicative.ofAdd (Multiplicative.toAdd g).1)
        else 1) *
       (if b.2 then
          ContRepresentation.zmodTwoSign (Multiplicative.ofAdd (Multiplicative.toAdd g).2)
        else 1)) * z := rfl

/-- The Plancherel measure $(4\mu(\{1\}))^{-1} \cdot \mathrm{count}$ on `Bool × Bool` dual to a
left Haar measure $\mu$ on `Multiplicative (ZMod 2 × ZMod 2)`. -/
noncomputable def zmodTwoProdPlancherelMeasure
    {mG : MeasurableSpace (Multiplicative (ZMod 2 × ZMod 2))}
    (μ : @Measure (Multiplicative (ZMod 2 × ZMod 2)) mG) : Measure (Bool × Bool) :=
  ((4 * μ {(1 : Multiplicative (ZMod 2 × ZMod 2))})⁻¹) • (Measure.count : Measure (Bool × Bool))

/-- Definitional formula for `zmodTwoProdPlancherelMeasure`. -/
lemma zmodTwoProdPlancherelMeasure_def
    {mG : MeasurableSpace (Multiplicative (ZMod 2 × ZMod 2))}
    (μ : @Measure (Multiplicative (ZMod 2 × ZMod 2)) mG) :
    zmodTwoProdPlancherelMeasure μ =
      ((4 * μ {(1 : Multiplicative (ZMod 2 × ZMod 2))})⁻¹) •
        (Measure.count : Measure (Bool × Bool)) := rfl

/-- **Concrete Plancherel dual realization of the Klein four-group
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$.** Equipped with its discrete topology,
Borel $\sigma$-algebra, and any left Haar measure $\mu$, `Multiplicative (ZMod 2 × ZMod 2)` admits
an explicit Plancherel dual realization over `Bool × Bool` with constant fiber $\mathbb{C}$,
fundamental sequence $e_n(b) = 1$, representation family `zmodTwoProdPlancherelRep`, and Plancherel
measure `zmodTwoProdPlancherelMeasure μ`. -/
theorem isPlancherelDual_zmod_two_prod
    {tG : TopologicalSpace (Multiplicative (ZMod 2 × ZMod 2))}
    [@DiscreteTopology (Multiplicative (ZMod 2 × ZMod 2)) tG]
    {mG : MeasurableSpace (Multiplicative (ZMod 2 × ZMod 2))}
    [@BorelSpace (Multiplicative (ZMod 2 × ZMod 2)) tG mG]
    (μ : @Measure (Multiplicative (ZMod 2 × ZMod 2)) mG)
    [@Measure.IsHaarMeasure (Multiplicative (ZMod 2 × ZMod 2)) _ tG mG μ] :
    @IsPlancherelDual (Multiplicative (ZMod 2 × ZMod 2)) _ tG _ _ mG _ μ _ (Bool × Bool) _
      (zmodTwoProdPlancherelMeasure μ) (fun _ ↦ ℂ) _ _ _
      (fun _ _ ↦ (1 : ℂ)) zmodTwoProdPlancherelRep := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2 × ZMod 2)) := tG
  let _ : MeasurableSpace (Multiplicative (ZMod 2 × ZMod 2)) := mG
  let G := Multiplicative (ZMod 2 × ZMod 2)
  let g00 : G := Multiplicative.ofAdd ((0 : ZMod 2), (0 : ZMod 2))
  let g01 : G := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))
  let g10 : G := Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))
  let g11 : G := Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2))
  have h1_pos : 0 < μ {(1 : G)} := (isOpen_discrete {(1 : G)}).measure_pos μ ⟨1, rfl⟩
  have h1_lt_top : μ {(1 : G)} < ⊤ := (isCompact_singleton (x := (1 : G))).measure_lt_top
  let m₀ : ℝ := (μ {(1 : G)}).toReal
  have hm₀_pos : 0 < m₀ := ENNReal.toReal_pos h1_pos.ne' h1_lt_top.ne
  have hμ_sing (g : G) : μ {g} = μ {(1 : G)} := by
    rw [← show g • ({(1 : G)} : Set G) = {g} by simp, measure_smul]
  have hinv_ne_top : (4 * μ {(1 : G)})⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (mul_ne_zero (by norm_num) h1_pos.ne')
  have _ : IsFiniteMeasure (zmodTwoProdPlancherelMeasure μ) :=
    zmodTwoProdPlancherelMeasure_def μ ▸ Measure.smul_finite _ hinv_ne_top
  have hunitary (b : Bool × Bool) : (zmodTwoProdPlancherelRep b).IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g z ↦ by
      rcases b with ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂ <;> simp [zmodTwoProdPlancherelRep_apply]
  have hsc (b : Bool × Bool) : (zmodTwoProdPlancherelRep b).IsStronglyContinuous :=
    fun _ ↦ continuous_of_discreteTopology
  refine ⟨MeasureTheory.isUnimodularGroup_of_commGroup G, inferInstance,
    MeasureTheory.isFundamentalMeasurableSeq_const_complex (Bool × Bool),
    fun g ↦ ⟨fun _ _ _ ↦ Measurable.of_discrete, 1, zero_le_one,
      Eventually.of_forall fun b ↦ (hunitary b).norm_le_one g⟩,
    ⟨fun b ↦ ⟨hsc b, (hunitary b).isIrreducibleUnitary_complex⟩, ?_, ?_⟩⟩
  · intro b₁ b₂ hne
    rintro ⟨U, hU⟩
    have hU1_ne : U (1 : ℂ) ≠ 0 := by
      intro h0
      have hnorm : ‖U (1 : ℂ)‖ = 1 := by rw [U.norm_map, norm_one]
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hchar_eq (g : G) :
        zmodTwoProdPlancherelRep b₁ g (1 : ℂ) = zmodTwoProdPlancherelRep b₂ g (1 : ℂ) := by
      have h1 := hU g (1 : ℂ)
      have hsmul : U (zmodTwoProdPlancherelRep b₁ g (1 : ℂ)) =
          zmodTwoProdPlancherelRep b₁ g (1 : ℂ) * U (1 : ℂ) := by
        simpa [smul_eq_mul] using U.map_smul (zmodTwoProdPlancherelRep b₁ g (1 : ℂ)) (1 : ℂ)
      have h2 : zmodTwoProdPlancherelRep b₂ g (U (1 : ℂ)) =
          zmodTwoProdPlancherelRep b₂ g (1 : ℂ) * U (1 : ℂ) := by
        simp [zmodTwoProdPlancherelRep_apply]
      exact mul_right_cancel₀ hU1_ne (hsmul.symm.trans (h1.trans h2))
    have h10 := hchar_eq g10
    have h01 := hchar_eq g01
    rcases b₁ with ⟨a₁, c₁⟩
    rcases b₂ with ⟨a₂, c₂⟩
    have ha : a₁ = a₂ := by
      cases a₁ <;> cases a₂ <;> first | rfl | (simp [g10] at h10; norm_num at h10)
    have hc : c₁ = c₂ := by
      cases c₁ <;> cases c₂ <;> first | rfl | (simp [g01] at h01; norm_num at h01)
    exact hne (Prod.ext ha hc)
  · intro f _
    refine ⟨Eventually.of_forall fun _ ↦ ContinuousLinearMap.isHilbertSchmidt_complex _,
      Integrable.of_finite, ?_⟩
    have hsumG {E : Type} [AddCommMonoid E] (φ : G → E) :
        ∑ g : G, φ g = (φ g00 + φ g01) + (φ g10 + φ g11) := by
      have hZ2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [Fintype.sum_equiv Multiplicative.toAdd φ (fun p ↦ φ (Multiplicative.ofAdd p))
            (fun g ↦ congrArg φ (ofAdd_toAdd g).symm),
        Fintype.sum_prod_type, hZ2]
      simp [Finset.sum_pair (zero_ne_one : (0 : ZMod 2) ≠ 1), g00, g01, g10, g11]
    have hintG_C (φ : G → ℂ) :
        ∫ g, φ g ∂μ = (m₀ : ℂ) * ((φ g00 + φ g01) + (φ g10 + φ g11)) := by
      rw [integral_fintype Integrable.of_finite]
      simp only [Measure.real, hμ_sing, Complex.real_smul, ← Finset.mul_sum]
      rw [hsumG]
    have hintG_R (φ : G → ℝ) :
        ∫ g, φ g ∂μ = m₀ * ((φ g00 + φ g01) + (φ g10 + φ g11)) := by
      rw [integral_fintype Integrable.of_finite]
      simp only [Measure.real, hμ_sing, smul_eq_mul, ← Finset.mul_sum]
      rw [hsumG]
    have hPl_toReal (b : Bool × Bool) :
        ((zmodTwoProdPlancherelMeasure μ) {b}).toReal = (4 * m₀)⁻¹ := by
      rw [zmodTwoProdPlancherelMeasure_def, smul_apply, Measure.count_singleton b, smul_eq_mul,
        mul_one, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    have hintB (ψ : Bool × Bool → ℝ) :
        ∫ b, ψ b ∂(zmodTwoProdPlancherelMeasure μ) =
          (4 * m₀)⁻¹ *
            ((ψ (true, true) + ψ (true, false)) + (ψ (false, true) + ψ (false, false))) := by
      rw [integral_fintype Integrable.of_finite]
      simp only [Measure.real, hPl_toReal, smul_eq_mul, ← Finset.mul_sum, Fintype.sum_prod_type,
        Fintype.sum_bool]
    have hop (b : Bool × Bool) :
        (ContRepresentation.integratedOp (hunitary b) (hsc b) μ f) 1 =
          (m₀ : ℂ) *
            ((f g00 * zmodTwoProdPlancherelRep b g00 1 +
              f g01 * zmodTwoProdPlancherelRep b g01 1) +
             (f g10 * zmodTwoProdPlancherelRep b g10 1 +
              f g11 * zmodTwoProdPlancherelRep b g11 1)) := by
      rw [ContRepresentation.integratedOp_apply,
        show (fun g : G ↦ f g • zmodTwoProdPlancherelRep b g (1 : ℂ)) =
          fun g ↦ f g * zmodTwoProdPlancherelRep b g 1 from rfl,
        hintG_C]
    have hop_ff :
        (ContRepresentation.integratedOp (hunitary (false, false)) (hsc (false, false)) μ f) 1 =
          (m₀ : ℂ) * ((f g00 + f g01) + (f g10 + f g11)) := by
      rw [hop]; congr 1; simp [g00, g01, g10, g11]
    have hop_ft :
        (ContRepresentation.integratedOp (hunitary (false, true)) (hsc (false, true)) μ f) 1 =
          (m₀ : ℂ) * ((f g00 - f g01) + (f g10 - f g11)) := by
      rw [hop]; congr 1; simp [g00, g01, g10, g11, sub_eq_add_neg]
    have hop_tf :
        (ContRepresentation.integratedOp (hunitary (true, false)) (hsc (true, false)) μ f) 1 =
          (m₀ : ℂ) * ((f g00 + f g01) - (f g10 + f g11)) := by
      rw [hop]; congr 1; simp [g00, g01, g10, g11]; ring
    have hop_tt :
        (ContRepresentation.integratedOp (hunitary (true, true)) (hsc (true, true)) μ f) 1 =
          (m₀ : ℂ) * ((f g00 - f g01) - (f g10 - f g11)) := by
      rw [hop]; congr 1; simp [g00, g01, g10, g11]; ring
    rw [hintG_R, hintB]
    simp only [ContinuousLinearMap.hilbertSchmidtNorm_complex_eq_norm_apply_one]
    rw [hop_tt, hop_tf, hop_ft, hop_ff]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm₀_pos.le]
    have hpar4 :
        ‖(f g00 - f g01) - (f g10 - f g11)‖ ^ 2 + ‖(f g00 + f g01) - (f g10 + f g11)‖ ^ 2 +
          (‖(f g00 - f g01) + (f g10 - f g11)‖ ^ 2 + ‖(f g00 + f g01) + (f g10 + f g11)‖ ^ 2) =
          4 * ((‖f g00‖ ^ 2 + ‖f g01‖ ^ 2) + (‖f g10‖ ^ 2 + ‖f g11‖ ^ 2)) := by
      have hp1 := parallelogram_law_with_norm ℝ (f g00 + f g01) (f g10 + f g11)
      have hp2 := parallelogram_law_with_norm ℝ (f g00 - f g01) (f g10 - f g11)
      have hp3 := parallelogram_law_with_norm ℝ (f g00) (f g01)
      have hp4 := parallelogram_law_with_norm ℝ (f g10) (f g11)
      nlinarith
    calc m₀ * ((‖f g00‖ ^ 2 + ‖f g01‖ ^ 2) + (‖f g10‖ ^ 2 + ‖f g11‖ ^ 2))
        = (4 * m₀)⁻¹ *
            (m₀ ^ 2 * (4 * ((‖f g00‖ ^ 2 + ‖f g01‖ ^ 2) + (‖f g10‖ ^ 2 + ‖f g11‖ ^ 2)))) := by
          field_simp [hm₀_pos.ne']
      _ = (4 * m₀)⁻¹ *
            (m₀ ^ 2 *
              (‖(f g00 - f g01) - (f g10 - f g11)‖ ^ 2 + ‖(f g00 + f g01) - (f g10 + f g11)‖ ^ 2 +
                (‖(f g00 - f g01) + (f g10 - f g11)‖ ^ 2 +
                  ‖(f g00 + f g01) + (f g10 + f g11)‖ ^ 2))) := by
          rw [hpar4]
      _ = (4 * m₀)⁻¹ *
            (((m₀ * ‖(f g00 - f g01) - (f g10 - f g11)‖) ^ 2 +
              (m₀ * ‖(f g00 + f g01) - (f g10 + f g11)‖) ^ 2) +
             ((m₀ * ‖(f g00 - f g01) + (f g10 - f g11)‖) ^ 2 +
              (m₀ * ‖(f g00 + f g01) + (f g10 + f g11)‖) ^ 2)) := by
          ring

/-- **Hypothesis sharpness (`IsUnimodularGroup`)**: no non-unimodular locally compact Borel
topological group $(G, \mu)$ admits a Plancherel dual realization over any measurable space $X$. -/
theorem not_exists_isPlancherelDual_of_not_isUnimodularGroup
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (hnonuni : ¬ MeasureTheory.IsUnimodularGroup G) :
    ¬ ∃ (X : Type w) (_ : MeasurableSpace X) (μPl : Measure X)
        (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x))
        (_ : ∀ x, InnerProductSpace ℂ (H x)) (_ : ∀ x, CompleteSpace (H x))
        (e : ℕ → ∀ x : X, H x) (π : ∀ x : X, ContRepresentation ℂ G (H x)),
        IsPlancherelDual μ μPl e π :=
  fun ⟨_, _, _, _, _, _, _, _, _, hPl⟩ ↦ hnonuni hPl.isUnimodularGroup

/-- **Non-unimodular sharpness witness for `dixmier_segal_exists_isPlancherelDual`**: there exists
a nontrivial second-countable locally compact Hausdorff Borel group $(G, \mu)$ with left Haar
measure $\mu$ (realized by $\mathbb{Z} \ltimes_2 \mathbb{R}$) admitting no Plancherel dual
realization over any standard Borel space $X$. -/
theorem exists_nontrivial_secondCountable_not_exists_isPlancherelDual :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : SecondCountableTopology G)
      (_ : MeasurableSpace G) (_ : BorelSpace G) (μ : Measure G) (_ : μ.IsHaarMeasure)
      (_ : Nontrivial G),
      ¬ ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μPl : Measure X)
          (H : X → Type) (_ : ∀ x, NormedAddCommGroup (H x))
          (_ : ∀ x, InnerProductSpace ℂ (H x)) (_ : ∀ x, CompleteSpace (H x))
          (e : ℕ → ∀ x : X, H x) (π : ∀ x : X, ContRepresentation ℂ G (H x)),
          IsPlancherelDual μ μPl e π := by
  obtain ⟨G, _, _, _, _, _, _, hnt, hnonuni⟩ :=
    MeasureTheory.exists_secondCountable_not_isUnimodularGroup
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, μ, inferInstance, hnt,
    fun ⟨X, mX, _, μPl, H, nH, iH, cH, e, π, hPl⟩ ↦
      not_exists_isPlancherelDual_of_not_isUnimodularGroup μ hnonuni
        ⟨X, mX, μPl, H, nH, iH, cH, e, π, hPl⟩⟩

end ZModTwoPlancherel

end TopologicalGroup
