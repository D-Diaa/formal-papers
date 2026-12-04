/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Polynomial-Like Maps and Mandelbrot-Like Families of Degree 2

This module introduces the under standard Lean axioms definitions and basic properties of
Douady–Hubbard
polynomial-like maps (Douady–Hubbard 1985, Ch. I), their non-escaping sets (filled Julia sets)
$K(f) = \{z \in U' \mid \forall k \in \mathbb{N},\; f^{[k]}(z) \in U'\}$, degree-$2$
polynomial-like maps, and analytic Mandelbrot-like families of degree $2$
(Douady–Hubbard 1985, Ch. IV).

## Main declarations

- `Dynamics.filledJuliaSetOn`: the non-escaping (filled Julia) set of $f$ on a domain $U'$.
- `Dynamics.IsPolynomialLike`: proper holomorphic map $f \colon U' \to U$ between bounded simply
  connected open sets $U', U \subset \mathbb{C}$ with $\overline{U'} \subseteq U$.
- `Dynamics.isCompact_inter_preimage_of_mapsTo_frontier`, `Dynamics.IsPolynomialLike.isProperMap`:
  boundary-escape properness criterion and bridge to Mathlib's `IsProperMap`.
- `Dynamics.IsPolynomialLikeDegTwo`: degree-$2$ polynomial-like map with a unique critical point
  and $2$-to-$1$ non-critical fibers.
- `Dynamics.nonEscapingParamSet`: the connectedness locus (non-escaping parameter set)
  $M(F) = \{\lambda \in W \mid \forall k \in \mathbb{N},\; F_\lambda^{[k]}(c(\lambda)) \in
  U'_\lambda\}$.
- `Dynamics.IsMandelbrotLikeFamily`: analytic Mandelbrot-like family of degree $2$ over a
  parameter domain $\Lambda$ with compact Jordan parameter disc $W \subset \Lambda$, continuous
  tubular trivialization of $(U', U)$, boundary critical-value escape, and winding number $1$.
- `Dynamics.IsMandelbrotLikeFamily.nonEscapingParamSet_subset_interior`: boundary escape forces
  $M(F) \subseteq \mathrm{int}(W)$.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### Filled Julia Set on a Domain -/

section FilledJuliaSetOn

/-- The non-escaping (filled Julia) set of $f \colon \mathbb{C} \to \mathbb{C}$ relative to a
domain $U' \subseteq \mathbb{C}$, consisting of all points whose forward orbit remains in $U'$. -/
def filledJuliaSetOn (f : ℂ → ℂ) (U' : Set ℂ) : Set ℂ :=
  {z : ℂ | ∀ k : ℕ, f^[k] z ∈ U'}

/-- Definitional unfolding of `Dynamics.filledJuliaSetOn`. -/
theorem filledJuliaSetOn_def (f : ℂ → ℂ) (U' : Set ℂ) :
    filledJuliaSetOn f U' = {z : ℂ | ∀ k : ℕ, f^[k] z ∈ U'} := rfl

/-- Membership characterization for `Dynamics.filledJuliaSetOn`. -/
@[simp, grind =]
theorem mem_filledJuliaSetOn_iff {f : ℂ → ℂ} {U' : Set ℂ} {z : ℂ} :
    z ∈ filledJuliaSetOn f U' ↔ ∀ k : ℕ, f^[k] z ∈ U' := Iff.rfl

/-- Every point of `filledJuliaSetOn f U'` lies in `U'`. -/
theorem filledJuliaSetOn_subset (f : ℂ → ℂ) (U' : Set ℂ) :
    filledJuliaSetOn f U' ⊆ U' := fun _ hz ↦ hz 0

/-- `filledJuliaSetOn f U'` is forward-invariant under `f`. -/
theorem mapsTo_filledJuliaSetOn (f : ℂ → ℂ) (U' : Set ℂ) :
    MapsTo f (filledJuliaSetOn f U') (filledJuliaSetOn f U') := fun z hz k ↦ by
  simpa only [Function.iterate_succ_apply] using hz (k + 1)

/-- One-step characterization of `filledJuliaSetOn`: $z \in K(f, U')$ iff $z \in U'$ and
$f(z) \in K(f, U')$. -/
theorem mem_filledJuliaSetOn_iff_and {f : ℂ → ℂ} {U' : Set ℂ} {z : ℂ} :
    z ∈ filledJuliaSetOn f U' ↔ z ∈ U' ∧ f z ∈ filledJuliaSetOn f U' := by
  refine ⟨fun hz ↦ ⟨hz 0, mapsTo_filledJuliaSetOn f U' hz⟩, fun ⟨hz0, hfz⟩ k ↦ ?_⟩
  cases k with
  | zero => exact hz0
  | succ k => simpa only [Function.iterate_succ_apply] using hfz k

/-- `filledJuliaSetOn` depends only on the values of $f$ on $U'$. -/
theorem filledJuliaSetOn_eq_of_eqOn {f g : ℂ → ℂ} {U' : Set ℂ} (hfg : EqOn f g U') :
    filledJuliaSetOn f U' = filledJuliaSetOn g U' := by
  have hsub : ∀ {a b : ℂ → ℂ}, EqOn a b U' → filledJuliaSetOn a U' ⊆ filledJuliaSetOn b U' := by
    intro a b hab z hz
    have hiter : ∀ k : ℕ, b^[k] z = a^[k] z := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact (hab (hz k)).symm
    intro k
    rw [hiter k]
    exact hz k
  exact Subset.antisymm (hsub hfg) (hsub hfg.symm)

/-- Monotonicity of `filledJuliaSetOn` with respect to the domain $U'$. -/
theorem filledJuliaSetOn_subset_of_subset (f : ℂ → ℂ) {U₁' U₂' : Set ℂ} (hsub : U₁' ⊆ U₂') :
    filledJuliaSetOn f U₁' ⊆ filledJuliaSetOn f U₂' := fun _ hz k ↦ hsub (hz k)

end FilledJuliaSetOn

/-! ### Polynomial-Like Maps and Properness -/

section PolynomialLike

/-- A Douady–Hubbard **polynomial-like map** $f \colon U' \to U$: a proper holomorphic surjection
between bounded simply connected open subsets $U', U \subset \mathbb{C}$ with
$\overline{U'} \subseteq U$. -/
def IsPolynomialLike (f : ℂ → ℂ) (U' U : Set ℂ) : Prop :=
  (IsOpen U' ∧ IsOpen U) ∧
    (Bornology.IsBounded U' ∧ Bornology.IsBounded U) ∧
    (IsSimplyConnected U' ∧ IsSimplyConnected U) ∧
    closure U' ⊆ U ∧
    DifferentiableOn ℂ f U' ∧
    f '' U' = U ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ U → IsCompact (U' ∩ f ⁻¹' K)

/-- Definitional unfolding of `Dynamics.IsPolynomialLike`. -/
theorem isPolynomialLike_def (f : ℂ → ℂ) (U' U : Set ℂ) :
    IsPolynomialLike f U' U ↔
      (IsOpen U' ∧ IsOpen U) ∧
        (Bornology.IsBounded U' ∧ Bornology.IsBounded U) ∧
        (IsSimplyConnected U' ∧ IsSimplyConnected U) ∧
        closure U' ⊆ U ∧
        DifferentiableOn ℂ f U' ∧
        f '' U' = U ∧
        ∀ K : Set ℂ, IsCompact K → K ⊆ U → IsCompact (U' ∩ f ⁻¹' K) := Iff.rfl

/-- Characterization of `Dynamics.IsPolynomialLike`. -/
@[simp, grind =]
theorem isPolynomialLike_iff {f : ℂ → ℂ} {U' U : Set ℂ} :
    IsPolynomialLike f U' U ↔
      (IsOpen U' ∧ IsOpen U) ∧
        (Bornology.IsBounded U' ∧ Bornology.IsBounded U) ∧
        (IsSimplyConnected U' ∧ IsSimplyConnected U) ∧
        closure U' ⊆ U ∧
        DifferentiableOn ℂ f U' ∧
        f '' U' = U ∧
        ∀ K : Set ℂ, IsCompact K → K ⊆ U → IsCompact (U' ∩ f ⁻¹' K) := Iff.rfl

variable {f : ℂ → ℂ} {U' U : Set ℂ}

/-- The domain $U'$ of a polynomial-like map is open. -/
theorem IsPolynomialLike.isOpen_domain (hf : IsPolynomialLike f U' U) : IsOpen U' := hf.1.1

/-- The codomain $U$ of a polynomial-like map is open. -/
theorem IsPolynomialLike.isOpen_codomain (hf : IsPolynomialLike f U' U) : IsOpen U := hf.1.2

/-- The domain $U'$ of a polynomial-like map is bounded. -/
theorem IsPolynomialLike.isBounded_domain (hf : IsPolynomialLike f U' U) :
    Bornology.IsBounded U' := hf.2.1.1

/-- The codomain $U$ of a polynomial-like map is bounded. -/
theorem IsPolynomialLike.isBounded_codomain (hf : IsPolynomialLike f U' U) :
    Bornology.IsBounded U := hf.2.1.2

/-- The domain $U'$ of a polynomial-like map is simply connected. -/
theorem IsPolynomialLike.isSimplyConnected_domain (hf : IsPolynomialLike f U' U) :
    IsSimplyConnected U' := hf.2.2.1.1

/-- The codomain $U$ of a polynomial-like map is simply connected. -/
theorem IsPolynomialLike.isSimplyConnected_codomain (hf : IsPolynomialLike f U' U) :
    IsSimplyConnected U := hf.2.2.1.2

/-- The closure of the domain of a polynomial-like map is contained in its codomain. -/
theorem IsPolynomialLike.closure_subset (hf : IsPolynomialLike f U' U) : closure U' ⊆ U :=
  hf.2.2.2.1

/-- A polynomial-like map is complex differentiable on its domain $U'$. -/
theorem IsPolynomialLike.differentiableOn (hf : IsPolynomialLike f U' U) :
    DifferentiableOn ℂ f U' := hf.2.2.2.2.1

/-- The image of the domain $U'$ under a polynomial-like map equals its codomain $U$. -/
theorem IsPolynomialLike.image_eq (hf : IsPolynomialLike f U' U) : f '' U' = U :=
  hf.2.2.2.2.2.1

/-- Preimages of compact subsets of $U$ inside $U'$ are compact. -/
theorem IsPolynomialLike.isCompact_inter_preimage (hf : IsPolynomialLike f U' U)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) : IsCompact (U' ∩ f ⁻¹' K) :=
  hf.2.2.2.2.2.2 K hK hKU

/-- A polynomial-like map sends its domain $U'$ into its codomain $U$. -/
theorem IsPolynomialLike.mapsTo (hf : IsPolynomialLike f U' U) : MapsTo f U' U := fun _ hz ↦
  hf.image_eq ▸ mem_image_of_mem f hz

/-- The domain $U'$ of a polynomial-like map is contained in its codomain $U$. -/
theorem IsPolynomialLike.subset_codomain (hf : IsPolynomialLike f U' U) : U' ⊆ U :=
  subset_closure.trans hf.closure_subset

/-- A polynomial-like map is continuous on its domain $U'$. -/
theorem IsPolynomialLike.continuousOn (hf : IsPolynomialLike f U' U) : ContinuousOn f U' :=
  hf.differentiableOn.continuousOn

/-- **Boundary-escape properness criterion**: if $U' \subset \mathbb{C}$ is bounded and open,
$f$ is continuous on $\overline{U'}$, and $f(\partial U') \subseteq U^c$, then for every compact
$K \subseteq U$ the restricted preimage $U' \cap f^{-1}(K)$ is compact. -/
theorem isCompact_inter_preimage_of_mapsTo_frontier {f : ℂ → ℂ} {U' U K : Set ℂ}
    (hopen : IsOpen U') (hbdd : Bornology.IsBounded U')
    (hcont : ContinuousOn f (closure U')) (hfront : MapsTo f (frontier U') Uᶜ)
    (hK : IsCompact K) (hKU : K ⊆ U) : IsCompact (U' ∩ f ⁻¹' K) := by
  have heq : U' ∩ f ⁻¹' K = closure U' ∩ f ⁻¹' K := by
    refine Subset.antisymm (inter_subset_inter_left _ subset_closure) ?_
    rintro z ⟨hzcl, hzfK⟩
    refine ⟨?_, hzfK⟩
    by_contra hznot
    have hzfr : z ∈ frontier U' := ⟨hzcl, by rwa [hopen.interior_eq]⟩
    exact hfront hzfr (hKU hzfK)
  rw [heq]
  have hcl_cpt : IsCompact (closure U') := hbdd.isCompact_closure
  have hclosed_pre : IsClosed (closure U' ∩ f ⁻¹' K) :=
    hcont.preimage_isClosed_of_isClosed isClosed_closure hK.isClosed
  exact hcl_cpt.of_isClosed_subset hclosed_pre inter_subset_left

/-- Bridge to Mathlib's `IsProperMap`: the subtype restriction of a polynomial-like map
$f \colon U' \to U$ is a proper continuous map. -/
theorem IsPolynomialLike.isProperMap (hf : IsPolynomialLike f U' U) :
    IsProperMap (hf.mapsTo.restrict f U' U) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hf.continuousOn.domRestrict.codRestrict fun z ↦ hf.mapsTo z.2, fun K hK ↦ ?_⟩
  have hvalK : IsCompact (((↑) : U → ℂ) '' K) := hK.image continuous_subtype_val
  have hvalKU : ((↑) : U → ℂ) '' K ⊆ U := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hcpt : IsCompact (U' ∩ f ⁻¹' (((↑) : U → ℂ) '' K)) :=
    hf.isCompact_inter_preimage hvalK hvalKU
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  convert hcpt using 1
  ext z
  constructor
  · rintro ⟨⟨x, hxU'⟩, hxK, rfl⟩
    exact ⟨hxU', ⟨f x, hf.mapsTo hxU'⟩, hxK, rfl⟩
  · rintro ⟨hzU', ⟨w, hwU⟩, hwK, hfw⟩
    refine ⟨⟨z, hzU'⟩, ?_, rfl⟩
    have hsub : (⟨f z, hf.mapsTo hzU'⟩ : U) = ⟨w, hwU⟩ := Subtype.ext hfw.symm
    change (⟨f z, hf.mapsTo hzU'⟩ : U) ∈ K
    rwa [hsub]

end PolynomialLike

/-! ### Degree-2 Polynomial-Like Maps -/

section PolynomialLikeDegTwo

/-- A **degree-$2$ polynomial-like map** $f \colon U' \to U$: a polynomial-like map possessing a
unique critical point $c_0 \in U'$, such that the critical value $f(c_0)$ has singleton fiber
$\{c_0\}$ and every non-critical value $w \in U \setminus \{f(c_0)\}$ has exactly two preimages
in $U'$. -/
def IsPolynomialLikeDegTwo (f : ℂ → ℂ) (U' U : Set ℂ) : Prop :=
  IsPolynomialLike f U' U ∧
    (∃! c₀ : ℂ, c₀ ∈ U' ∧ deriv f c₀ = 0) ∧
    ∀ w ∈ U, ∀ c₀ ∈ U', deriv f c₀ = 0 →
      (w = f c₀ → U' ∩ f ⁻¹' {w} = {c₀}) ∧
      (w ≠ f c₀ → (U' ∩ f ⁻¹' {w}).ncard = 2)

/-- Definitional unfolding of `Dynamics.IsPolynomialLikeDegTwo`. -/
theorem isPolynomialLikeDegTwo_def (f : ℂ → ℂ) (U' U : Set ℂ) :
    IsPolynomialLikeDegTwo f U' U ↔
      IsPolynomialLike f U' U ∧
        (∃! c₀ : ℂ, c₀ ∈ U' ∧ deriv f c₀ = 0) ∧
        ∀ w ∈ U, ∀ c₀ ∈ U', deriv f c₀ = 0 →
          (w = f c₀ → U' ∩ f ⁻¹' {w} = {c₀}) ∧
          (w ≠ f c₀ → (U' ∩ f ⁻¹' {w}).ncard = 2) := Iff.rfl

/-- Characterization of `Dynamics.IsPolynomialLikeDegTwo`. -/
@[simp, grind =]
theorem isPolynomialLikeDegTwo_iff {f : ℂ → ℂ} {U' U : Set ℂ} :
    IsPolynomialLikeDegTwo f U' U ↔
      IsPolynomialLike f U' U ∧
        (∃! c₀ : ℂ, c₀ ∈ U' ∧ deriv f c₀ = 0) ∧
        ∀ w ∈ U, ∀ c₀ ∈ U', deriv f c₀ = 0 →
          (w = f c₀ → U' ∩ f ⁻¹' {w} = {c₀}) ∧
          (w ≠ f c₀ → (U' ∩ f ⁻¹' {w}).ncard = 2) := Iff.rfl

variable {f : ℂ → ℂ} {U' U : Set ℂ}

/-- Underlying polynomial-like structure of a degree-$2$ polynomial-like map. -/
theorem IsPolynomialLikeDegTwo.isPolynomialLike (hf : IsPolynomialLikeDegTwo f U' U) :
    IsPolynomialLike f U' U := hf.1

/-- Existence and uniqueness of the critical point in $U'$. -/
theorem IsPolynomialLikeDegTwo.existsUnique_criticalPt (hf : IsPolynomialLikeDegTwo f U' U) :
    ∃! c₀ : ℂ, c₀ ∈ U' ∧ deriv f c₀ = 0 := hf.2.1

/-- The critical value of a degree-$2$ polynomial-like map has singleton preimage in $U'$. -/
theorem IsPolynomialLikeDegTwo.fiber_eq_singleton (hf : IsPolynomialLikeDegTwo f U' U)
    {c₀ : ℂ} (hc₀ : c₀ ∈ U') (hd : deriv f c₀ = 0) :
    U' ∩ f ⁻¹' {f c₀} = {c₀} :=
  (hf.2.2 (f c₀) (hf.isPolynomialLike.mapsTo hc₀) c₀ hc₀ hd).1 rfl

/-- Every non-critical value $w \in U \setminus \{f(c_0)\}$ has exactly two preimages in $U'$. -/
theorem IsPolynomialLikeDegTwo.ncard_fiber_eq_two (hf : IsPolynomialLikeDegTwo f U' U)
    {w c₀ : ℂ} (hw : w ∈ U) (hc₀ : c₀ ∈ U') (hd : deriv f c₀ = 0) (hne : w ≠ f c₀) :
    (U' ∩ f ⁻¹' {w}).ncard = 2 :=
  (hf.2.2 w hw c₀ hc₀ hd).2 hne

/-- The domain $U'$ of a degree-$2$ polynomial-like map is nonempty. -/
theorem IsPolynomialLikeDegTwo.nonempty_domain (hf : IsPolynomialLikeDegTwo f U' U) :
    U'.Nonempty := by
  obtain ⟨c₀, ⟨hc₀, _⟩, _⟩ := hf.existsUnique_criticalPt
  exact ⟨c₀, hc₀⟩

/-- The codomain $U$ of a degree-$2$ polynomial-like map is nonempty. -/
theorem IsPolynomialLikeDegTwo.nonempty_codomain (hf : IsPolynomialLikeDegTwo f U' U) :
    U.Nonempty := by
  obtain ⟨c₀, hc₀⟩ := hf.nonempty_domain
  exact ⟨f c₀, hf.isPolynomialLike.mapsTo hc₀⟩

end PolynomialLikeDegTwo

/-! ### Non-Escaping Parameter Sets and Mandelbrot-Like Families -/

section MandelbrotLikeFamily

/-- The non-escaping parameter set (connectedness locus) of a family $F_\lambda$ with domains
$U'_\lambda$ and critical-point curve $\lambda \mapsto c(\lambda)$ inside a compact parameter
region $W \subseteq \mathbb{C}$. -/
def nonEscapingParamSet (F : ℂ → ℂ → ℂ) (U' : ℂ → Set ℂ) (W : Set ℂ) (critPt : ℂ → ℂ) :
    Set ℂ :=
  {lam ∈ W | ∀ k : ℕ, (F lam)^[k] (critPt lam) ∈ U' lam}

/-- Definitional unfolding of `Dynamics.nonEscapingParamSet`. -/
theorem nonEscapingParamSet_def (F : ℂ → ℂ → ℂ) (U' : ℂ → Set ℂ) (W : Set ℂ)
    (critPt : ℂ → ℂ) :
    nonEscapingParamSet F U' W critPt =
      {lam ∈ W | ∀ k : ℕ, (F lam)^[k] (critPt lam) ∈ U' lam} := rfl

/-- Membership characterization for `Dynamics.nonEscapingParamSet`. -/
@[simp, grind =]
theorem mem_nonEscapingParamSet_iff {F : ℂ → ℂ → ℂ} {U' : ℂ → Set ℂ} {W : Set ℂ}
    {critPt : ℂ → ℂ} {lam : ℂ} :
    lam ∈ nonEscapingParamSet F U' W critPt ↔
      lam ∈ W ∧ ∀ k : ℕ, (F lam)^[k] (critPt lam) ∈ U' lam := Iff.rfl

/-- Equivalent characterization of `nonEscapingParamSet` starting from the critical value
$F_\lambda(c(\lambda))$ whenever $c(\lambda) \in U'_\lambda$. -/
theorem mem_nonEscapingParamSet_iff_critVal {F : ℂ → ℂ → ℂ} {U' : ℂ → Set ℂ} {W : Set ℂ}
    {critPt : ℂ → ℂ} {lam : ℂ} (hcrit : critPt lam ∈ U' lam) :
    lam ∈ nonEscapingParamSet F U' W critPt ↔
      lam ∈ W ∧ ∀ m : ℕ, (F lam)^[m] (F lam (critPt lam)) ∈ U' lam := by
  rw [mem_nonEscapingParamSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h m ↦ ?_, fun h k ↦ ?_⟩
  · simpa only [Function.iterate_succ_apply] using h (m + 1)
  · cases k with
    | zero => exact hcrit
    | succ m => simpa only [Function.iterate_succ_apply] using h m

/-- A Douady–Hubbard **Mandelbrot-like analytic family of degree $2$** (Douady–Hubbard 1985,
Ch. IV): a holomorphically varying family $F_\lambda \colon U'_\lambda \to U_\lambda$ of
degree-$2$ polynomial-like maps over an open parameter domain $\Lambda \subseteq \mathbb{C}$,
equipped with a compact closed Jordan parameter disc $W \subseteq \Lambda$, a positively oriented
piecewise-$C^1$ boundary parametrization $\gamma \colon [0, 1] \to \partial W$, a holomorphic
critical-point section $c \colon \Lambda \to \mathbb{C}$, a continuous tubular trivialization of
$(U', U)$ over $\Lambda$, critical-value escape into $U_\lambda \setminus U'_\lambda$ on
$\partial W$, and winding number $1$ of $F_{\gamma(t)}(c(\gamma(t))) - c(\gamma(t))$ around $0$. -/
def IsMandelbrotLikeFamily (F : ℂ → ℂ → ℂ) (U' U : ℂ → Set ℂ) (Λ W : Set ℂ)
    (critPt : ℂ → ℂ) (γ : ℝ → ℂ) : Prop :=
  (IsOpen Λ ∧ IsCompact W ∧ W ⊆ Λ ∧ W = closure (interior W) ∧
      TauCeti.IsJordanDomain (interior W)) ∧
    (TauCeti.IsPiecewiseC1On γ 0 1 ∧ γ 0 = γ 1 ∧ γ '' Set.Icc 0 1 = frontier W ∧
      (∀ lam ∈ interior W, TauCeti.Contour.windingNumber γ 0 1 lam = 1) ∧
      (∀ lam ∉ W, TauCeti.Contour.windingNumber γ 0 1 lam = 0)) ∧
    ((∀ lam ∈ Λ, IsPolynomialLikeDegTwo (F lam) (U' lam) (U lam)) ∧
      (∀ lam ∈ Λ, critPt lam ∈ U' lam ∧ deriv (F lam) (critPt lam) = 0) ∧
      DifferentiableOn ℂ critPt Λ) ∧
    (IsOpen {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U' p.1} ∧
      IsOpen {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U p.1} ∧
      DifferentiableOn ℂ (Function.uncurry F) {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U' p.1}) ∧
    (∃ Φ' Φ : ℂ → ℂ → ℂ,
      ContinuousOn (Function.uncurry Φ') (Λ ×ˢ Metric.closedBall 0 1) ∧
      ContinuousOn (Function.uncurry Φ) (Λ ×ˢ Metric.closedBall 0 1) ∧
      (∀ lam ∈ Λ, Set.InjOn (Φ' lam) (Metric.closedBall 0 1) ∧
        Φ' lam '' Metric.ball 0 1 = U' lam ∧
        Φ' lam '' Metric.closedBall 0 1 = closure (U' lam)) ∧
      (∀ lam ∈ Λ, Set.InjOn (Φ lam) (Metric.closedBall 0 1) ∧
        Φ lam '' Metric.ball 0 1 = U lam ∧
        Φ lam '' Metric.closedBall 0 1 = closure (U lam))) ∧
    ((∀ lam ∈ frontier W, F lam (critPt lam) ∈ U lam \ U' lam) ∧
      TauCeti.Contour.windingNumber (fun t ↦ F (γ t) (critPt (γ t)) - critPt (γ t)) 0 1 0 = 1)

/-- Definitional unfolding of `Dynamics.IsMandelbrotLikeFamily`. -/
theorem isMandelbrotLikeFamily_def (F : ℂ → ℂ → ℂ) (U' U : ℂ → Set ℂ) (Λ W : Set ℂ)
    (critPt : ℂ → ℂ) (γ : ℝ → ℂ) :
    IsMandelbrotLikeFamily F U' U Λ W critPt γ ↔
      (IsOpen Λ ∧ IsCompact W ∧ W ⊆ Λ ∧ W = closure (interior W) ∧
          TauCeti.IsJordanDomain (interior W)) ∧
        (TauCeti.IsPiecewiseC1On γ 0 1 ∧ γ 0 = γ 1 ∧ γ '' Set.Icc 0 1 = frontier W ∧
          (∀ lam ∈ interior W, TauCeti.Contour.windingNumber γ 0 1 lam = 1) ∧
          (∀ lam ∉ W, TauCeti.Contour.windingNumber γ 0 1 lam = 0)) ∧
        ((∀ lam ∈ Λ, IsPolynomialLikeDegTwo (F lam) (U' lam) (U lam)) ∧
          (∀ lam ∈ Λ, critPt lam ∈ U' lam ∧ deriv (F lam) (critPt lam) = 0) ∧
          DifferentiableOn ℂ critPt Λ) ∧
        (IsOpen {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U' p.1} ∧
          IsOpen {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U p.1} ∧
          DifferentiableOn ℂ (Function.uncurry F) {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U' p.1}) ∧
        (∃ Φ' Φ : ℂ → ℂ → ℂ,
          ContinuousOn (Function.uncurry Φ') (Λ ×ˢ Metric.closedBall 0 1) ∧
          ContinuousOn (Function.uncurry Φ) (Λ ×ˢ Metric.closedBall 0 1) ∧
          (∀ lam ∈ Λ, Set.InjOn (Φ' lam) (Metric.closedBall 0 1) ∧
            Φ' lam '' Metric.ball 0 1 = U' lam ∧
            Φ' lam '' Metric.closedBall 0 1 = closure (U' lam)) ∧
          (∀ lam ∈ Λ, Set.InjOn (Φ lam) (Metric.closedBall 0 1) ∧
            Φ lam '' Metric.ball 0 1 = U lam ∧
            Φ lam '' Metric.closedBall 0 1 = closure (U lam))) ∧
        ((∀ lam ∈ frontier W, F lam (critPt lam) ∈ U lam \ U' lam) ∧
          TauCeti.Contour.windingNumber
            (fun t ↦ F (γ t) (critPt (γ t)) - critPt (γ t)) 0 1 0 = 1) := Iff.rfl

/-- Characterization of `Dynamics.IsMandelbrotLikeFamily`. -/
@[simp, grind =]
theorem isMandelbrotLikeFamily_iff {F : ℂ → ℂ → ℂ} {U' U : ℂ → Set ℂ} {Λ W : Set ℂ}
    {critPt : ℂ → ℂ} {γ : ℝ → ℂ} :
    IsMandelbrotLikeFamily F U' U Λ W critPt γ ↔
      (IsOpen Λ ∧ IsCompact W ∧ W ⊆ Λ ∧ W = closure (interior W) ∧
          TauCeti.IsJordanDomain (interior W)) ∧
        (TauCeti.IsPiecewiseC1On γ 0 1 ∧ γ 0 = γ 1 ∧ γ '' Set.Icc 0 1 = frontier W ∧
          (∀ lam ∈ interior W, TauCeti.Contour.windingNumber γ 0 1 lam = 1) ∧
          (∀ lam ∉ W, TauCeti.Contour.windingNumber γ 0 1 lam = 0)) ∧
        ((∀ lam ∈ Λ, IsPolynomialLikeDegTwo (F lam) (U' lam) (U lam)) ∧
          (∀ lam ∈ Λ, critPt lam ∈ U' lam ∧ deriv (F lam) (critPt lam) = 0) ∧
          DifferentiableOn ℂ critPt Λ) ∧
        (IsOpen {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U' p.1} ∧
          IsOpen {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U p.1} ∧
          DifferentiableOn ℂ (Function.uncurry F) {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U' p.1}) ∧
        (∃ Φ' Φ : ℂ → ℂ → ℂ,
          ContinuousOn (Function.uncurry Φ') (Λ ×ˢ Metric.closedBall 0 1) ∧
          ContinuousOn (Function.uncurry Φ) (Λ ×ˢ Metric.closedBall 0 1) ∧
          (∀ lam ∈ Λ, Set.InjOn (Φ' lam) (Metric.closedBall 0 1) ∧
            Φ' lam '' Metric.ball 0 1 = U' lam ∧
            Φ' lam '' Metric.closedBall 0 1 = closure (U' lam)) ∧
          (∀ lam ∈ Λ, Set.InjOn (Φ lam) (Metric.closedBall 0 1) ∧
            Φ lam '' Metric.ball 0 1 = U lam ∧
            Φ lam '' Metric.closedBall 0 1 = closure (U lam))) ∧
        ((∀ lam ∈ frontier W, F lam (critPt lam) ∈ U lam \ U' lam) ∧
          TauCeti.Contour.windingNumber
            (fun t ↦ F (γ t) (critPt (γ t)) - critPt (γ t)) 0 1 0 = 1) := Iff.rfl

variable {F : ℂ → ℂ → ℂ} {U' U : ℂ → Set ℂ} {Λ W : Set ℂ} {critPt : ℂ → ℂ} {γ : ℝ → ℂ}

/-- The parameter domain $\Lambda$ is open. -/
theorem IsMandelbrotLikeFamily.isOpen_paramDomain
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) : IsOpen Λ := hF.1.1

/-- The closed parameter disc $W$ is compact. -/
theorem IsMandelbrotLikeFamily.isCompact_paramDisc
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) : IsCompact W := hF.1.2.1

/-- The compact parameter disc $W$ lies inside $\Lambda$. -/
theorem IsMandelbrotLikeFamily.paramDisc_subset
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) : W ⊆ Λ := hF.1.2.2.1

/-- The compact parameter disc $W$ is the closure of its interior. -/
theorem IsMandelbrotLikeFamily.paramDisc_eq_closure_interior
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) : W = closure (interior W) := hF.1.2.2.2.1

/-- The interior of $W$ is a Jordan domain. -/
theorem IsMandelbrotLikeFamily.isJordanDomain_interior
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) : TauCeti.IsJordanDomain (interior W) :=
  hF.1.2.2.2.2

/-- The boundary parametrization $\gamma$ is piecewise $C^1$ on $[0, 1]$. -/
theorem IsMandelbrotLikeFamily.isPiecewiseC1On_boundary
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) : TauCeti.IsPiecewiseC1On γ 0 1 := hF.2.1.1

/-- The boundary parametrization $\gamma$ is closed ($\gamma(0) = \gamma(1)$). -/
theorem IsMandelbrotLikeFamily.boundary_closed
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) : γ 0 = γ 1 := hF.2.1.2.1

/-- The image of $[0, 1]$ under $\gamma$ equals $\partial W$. -/
theorem IsMandelbrotLikeFamily.boundary_image_eq_frontier
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) : γ '' Set.Icc 0 1 = frontier W :=
  hF.2.1.2.2.1

/-- The boundary curve $\gamma$ has winding number $1$ around every point of $\mathrm{int}(W)$. -/
theorem IsMandelbrotLikeFamily.windingNumber_interior
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) {lam : ℂ} (hlam : lam ∈ interior W) :
    TauCeti.Contour.windingNumber γ 0 1 lam = 1 := hF.2.1.2.2.2.1 lam hlam

/-- The boundary curve $\gamma$ has winding number $0$ around every point outside $W$. -/
theorem IsMandelbrotLikeFamily.windingNumber_exterior
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) {lam : ℂ} (hlam : lam ∉ W) :
    TauCeti.Contour.windingNumber γ 0 1 lam = 0 := hF.2.1.2.2.2.2 lam hlam

/-- Each fiber map $F_\lambda \colon U'_\lambda \to U_\lambda$ ($\lambda \in \Lambda$) is
polynomial-like of degree $2$. -/
theorem IsMandelbrotLikeFamily.isPolynomialLikeDegTwo
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) {lam : ℂ} (hlam : lam ∈ Λ) :
    IsPolynomialLikeDegTwo (F lam) (U' lam) (U lam) := hF.2.2.1.1 lam hlam

/-- The critical point $c(\lambda)$ belongs to $U'_\lambda$ for all $\lambda \in \Lambda$. -/
theorem IsMandelbrotLikeFamily.critPt_mem_domain
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) {lam : ℂ} (hlam : lam ∈ Λ) :
    critPt lam ∈ U' lam := (hF.2.2.1.2.1 lam hlam).1

/-- The derivative of $F_\lambda$ vanishes at $c(\lambda)$ for all $\lambda \in \Lambda$. -/
theorem IsMandelbrotLikeFamily.deriv_critPt_eq_zero
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) {lam : ℂ} (hlam : lam ∈ Λ) :
    deriv (F lam) (critPt lam) = 0 := (hF.2.2.1.2.1 lam hlam).2

/-- The critical-point section $\lambda \mapsto c(\lambda)$ is holomorphic on $\Lambda$. -/
theorem IsMandelbrotLikeFamily.differentiableOn_critPt
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) : DifferentiableOn ℂ critPt Λ :=
  hF.2.2.1.2.2

/-- The domain tube $\{(\lambda, z) \mid \lambda \in \Lambda,\; z \in U'_\lambda\}$ is open. -/
theorem IsMandelbrotLikeFamily.isOpen_domainTube
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) :
    IsOpen {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U' p.1} := hF.2.2.2.1.1

/-- The codomain tube $\{(\lambda, z) \mid \lambda \in \Lambda,\; z \in U_\lambda\}$ is open. -/
theorem IsMandelbrotLikeFamily.isOpen_codomainTube
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) :
    IsOpen {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U p.1} := hF.2.2.2.1.2.1

/-- The family map $(\lambda, z) \mapsto F_\lambda(z)$ is jointly holomorphic on the domain tube. -/
theorem IsMandelbrotLikeFamily.differentiableOn_uncurry
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) :
    DifferentiableOn ℂ (Function.uncurry F) {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U' p.1} :=
  hF.2.2.2.1.2.2

/-- Existence of a continuous tubular trivialization of $(U', U)$ over $\Lambda$. -/
theorem IsMandelbrotLikeFamily.exists_tubularTrivialization
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) :
    ∃ Φ' Φ : ℂ → ℂ → ℂ,
      ContinuousOn (Function.uncurry Φ') (Λ ×ˢ Metric.closedBall 0 1) ∧
      ContinuousOn (Function.uncurry Φ) (Λ ×ˢ Metric.closedBall 0 1) ∧
      (∀ lam ∈ Λ, Set.InjOn (Φ' lam) (Metric.closedBall 0 1) ∧
        Φ' lam '' Metric.ball 0 1 = U' lam ∧
        Φ' lam '' Metric.closedBall 0 1 = closure (U' lam)) ∧
      (∀ lam ∈ Λ, Set.InjOn (Φ lam) (Metric.closedBall 0 1) ∧
        Φ lam '' Metric.ball 0 1 = U lam ∧
        Φ lam '' Metric.closedBall 0 1 = closure (U lam)) := hF.2.2.2.2.1

/-- Along $\partial W$, the critical value escapes into the fundamental annulus
$U_\lambda \setminus U'_\lambda$. -/
theorem IsMandelbrotLikeFamily.critVal_mem_sdiff_on_frontier
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) {lam : ℂ} (hlam : lam ∈ frontier W) :
    F lam (critPt lam) ∈ U lam \ U' lam := hF.2.2.2.2.2.1 lam hlam

/-- The critical displacement $F_{\gamma(t)}(c(\gamma(t))) - c(\gamma(t))$ winds once around $0$
along $\partial W$. -/
theorem IsMandelbrotLikeFamily.windingNumber_critVal_sub_critPt
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) :
    TauCeti.Contour.windingNumber (fun t ↦ F (γ t) (critPt (γ t)) - critPt (γ t)) 0 1 0 = 1 :=
  hF.2.2.2.2.2.2

/-- Boundary escape forces the non-escaping parameter set $M(F)$ to lie inside $\mathrm{int}(W)$. -/
theorem IsMandelbrotLikeFamily.nonEscapingParamSet_subset_interior
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) :
    nonEscapingParamSet F U' W critPt ⊆ interior W := by
  intro lam hlam
  obtain ⟨hlamW, horb⟩ := mem_nonEscapingParamSet_iff.mp hlam
  by_contra hnotint
  have hfr : lam ∈ frontier W := ⟨subset_closure hlamW, hnotint⟩
  have hesc := (hF.critVal_mem_sdiff_on_frontier hfr).2
  have h1 : F lam (critPt lam) ∈ U' lam := by simpa using horb 1
  exact hesc h1

end MandelbrotLikeFamily

end Dynamics
