/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.CompactQuotientAvg
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.RapidDecayChar

/-!
# Harmonic Analysis on Locally Compact Abelian Groups: Duality, Symbols, and Compact Quotients

This module assembles the reusable mathematical foundations for differential operators on Hausdorff
locally compact abelian groups, Pontryagin duality, Grothendieck completed projective tensor series,
coordinate-free rapid-decay characterization of Schwartz–Bruhat functions on elementary abelian Lie
groups, and compact-subgroup quotient averaging (`S(A/K) ≃L S(A)^K`), proved strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- **Pontryagin duality, commuting square, and first-order symbols**:
  - `PaperLib.PontryaginDual.bidualHom_bijective_and_duality_equiv`: unconditional Pontryagin
    duality equivalence `pontryaginDualityEquiv G : G ≃ₜ* PontryaginDual (PontryaginDual G)` and
    bijectivity of `bidualHom G`.
  - `PaperLib.PontryaginDual.sigma_diagram_comm_and_exp_unique`: unconditional `ℝ`-linear
    equivalences `partialDerivEquiv G`, `sigmaLinearEquiv G`, `homRealCLE (PontryaginDual G)`, and
    `dualCompositionCLE G`, together with commutativity of their canonical square and the
    characterizing exponential uniqueness identity.
  - `PaperLib.PontryaginDual.symbol_first_order_and_compact_invariant`: first-order symbol
    identification
    `symbol (partialDerivAlg a) χ = 2 * π * I * toAdd (sigmaMap (partialDerivEquiv G a) χ)`
    in `2πi ℝ`, plus invariance of `symbol D` under compact subgroups of `PontryaginDual G`.
- **Coordinate-free Schwartz–Bruhat characterization and decomposition independence**:
  - `PaperLib.SchwartzBruhat.ElemAbelianSchwartz.rapid_decay_char_model`: equivalence between
    belonging to `ElemAbelianSchwartz m n r F` and global boundedness/continuity of
    `g ↦ symbol D₂ (bidualHom G g) * (D₁ f) g` across `DiffAlg G × DiffAlg (PontryaginDual G)`.
  - `PaperLib.SchwartzBruhat.ElemAbelianSchwartz.rapid_decay_char_and_decomp_indep`: transfer to
    an arbitrary locally compact commutative topological group `H` isomorphic to
    `Multiplicative (ElemAbelianModel m₁ n₁ r₁ F₁)`, together with independence of the chosen
    model decomposition.
- **Torus completed projective tensor splitting, Grothendieck series, and compact-subgroup
  averaging (`S(A/K) ≃L S(A)^K`)**:
  - `PaperLib.SchwartzBruhat.ElemAbelianSchwartz.completed_tensor_torus_and_grothendieck_series`:
    Fréchet completed projective tensor splitting `completedTensorTorusCLE b` together with
    Grothendieck series expansion, uniform bounds, pointwise expansion, and term-by-term Haar
    integration on `A' × UnitAddTorus (Fin b)`.
  - `PaperLib.SchwartzBruhat.ElemAbelianSchwartz.compact_quotient_averaging_iso`: general
    compact-subgroup quotient identification `S(A/K) ≃L S(A)^K` with probability Haar averaging via
    unimodular torus splitting, divisible torus-shear untwisting, finite averaging, and the `0`-th
    torus Fourier slice `torusAverageCLM`.

## References

- F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes p-adiques* (1961), Bull. Soc. Math. France **89**, 43–75.
- M. S. Osborne, *On the Schwartz–Bruhat space and the Paley–Wiener theorem for locally compact
  abelian groups* (1975), J. Funct. Anal. **19**, 40–49.
- G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., Ch. 4.
- [H. H. Schaefer, *Topological Vector Spaces*][schaefer1966] (1966), Graduate Texts in Mathematics,
  Macmillan, Ch. III, §6.4.
- [F. Trèves, *Topological Vector Spaces, Distributions and Kernels*][treves1967] (1967),
  Academic Press, New York–London, MR225131.
- [N. Bourbaki, *Topological Vector Spaces. Chapters 1–5*][bourbaki1987] (1987),
  Springer-Verlag, Berlin, doi:10.1007/978-3-642-61715-7, ISBN 3-540-13627-4, MR910295.
- [W. Rudin, *Functional Analysis*][rudin1991] (1991), 2nd ed., McGraw-Hill, New York,
  ISBN 0-07-054236-8, Zbl 0867.46001.

## Tags

Pontryagin duality, locally compact abelian group, Schwartz–Bruhat space, differential operator,
Grothendieck series, compact quotient
-/

public section

open Complex Filter LocallyConvex MeasureTheory Real Topology

namespace PaperLib.PontryaginDual

open _root_.PontryaginDual
open scoped _root_.PontryaginDual

section DifferentialOperatorsAndDuality

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- **Unconditional Pontryagin Duality**: for any Hausdorff locally compact abelian group `G`,
`bidualHom G : G →ₜ* PontryaginDual (PontryaginDual G)` is bijective and realizes the canonical
topological group isomorphism `pontryaginDualityEquiv G : G ≃ₜ* PontryaginDual (PontryaginDual G)`.
-/
theorem bidualHom_bijective_and_duality_equiv :
    Function.Bijective (bidualHom G) ∧
      ∀ g : G, pontryaginDualityEquiv G g = bidualHom G g :=
  ⟨bidualHom_bijective, pontryaginDualityEquiv_apply⟩

/-- **Canonical Commuting Square and Exponential Uniqueness**: the four canonical `ℝ`-linear maps
relating `OneParamSubgroup G`, `DiffOp1 G`, `Additive (PontryaginDual G →ₜ* Multiplicative ℝ)`, and
`Additive (PontryaginDual G →ₜ* PontryaginDual (Multiplicative ℝ))` are `ℝ`-linear isomorphisms,
their square commutes, and `σ(∂_a)` uniquely determines `a` via
`χ (a t) = exp (2 * π * I * σ(∂_a)(χ) * t)`. -/
theorem sigma_diagram_comm_and_exp_unique :
    (partialDerivEquiv G).trans
        ((sigmaLinearEquiv G).trans (homRealCLE (PontryaginDual G)).toLinearEquiv) =
      (dualCompositionCLE G).toLinearEquiv ∧
      Function.Bijective (sigmaMap (G := G)) ∧
      Function.Bijective (dualComposition (G := G)) ∧
      (∀ (a : OneParamSubgroup G) (χ : PontryaginDual G) (t : ℝ),
        (χ (a t) : ℂ) =
          Complex.exp
            (2 * π * I *
              ((Multiplicative.toAdd (sigmaMap (partialDerivEquiv G a) χ) : ℝ) : ℂ) * t)) ∧
      (∀ {a₁ a₂ : OneParamSubgroup G},
        (∀ (χ : PontryaginDual G) (t : ℝ),
          (χ (a₁ t) : ℂ) =
            Complex.exp
              (2 * π * I *
                ((Multiplicative.toAdd (sigmaMap (partialDerivEquiv G a₂) χ) : ℝ) : ℂ) * t)) →
        a₁ = a₂) :=
  ⟨sigmaLinearEquiv_diagram_comm, sigmaMap_bijective, dualComposition_bijective,
    coe_apply_eq_exp_sigmaMap, fun h ↦ eq_of_coe_apply_eq_exp_sigmaMap h⟩

/-- **First-Order Symbols and Compact Invariance**: for any Hausdorff locally compact abelian group
`G`, `symbol (partialDerivAlg a) = 2πi σ(∂_a)` takes values in `2πi ℝ`, and every operator symbol
`symbol D` is invariant under compact subgroups of `PontryaginDual G`. -/
theorem symbol_first_order_and_compact_invariant :
    (∀ (a : OneParamSubgroup G) (χ : PontryaginDual G),
      symbol (partialDerivAlg a) χ =
        2 * π * I * ((Multiplicative.toAdd (sigmaMap (partialDerivEquiv G a) χ) : ℝ) : ℂ)) ∧
      (∀ (D : DiffOp1 G) (χ : PontryaginDual G),
        ∃ r : ℝ, symbol (diffOp1ToAlg D) χ = 2 * π * I * (r : ℂ)) ∧
      (∀ (D : DiffAlg G) (K : Subgroup (PontryaginDual G)),
        IsCompact (K : Set (PontryaginDual G)) →
        ∀ (χ : PontryaginDual G) {κ : PontryaginDual G}, κ ∈ K →
          symbol D (χ * κ) = symbol D χ) :=
  ⟨symbol_partialDerivAlg_eq_two_pi_I_mul_sigmaMap,
    exists_real_symbol_diffOp1ToAlg,
    fun D K hK χ _ hκ ↦ symbol_mul_eq_of_isCompact_subgroup D K hK χ hκ⟩

end DifferentialOperatorsAndDuality

section Examples

-- Concrete nontriviality check for Pontryagin duality and first-order symbols on `Circle` and
-- `Multiplicative ℝ`.
example :
    pontryaginDualityEquiv Circle (-1 : Circle) ≠ 1 ∧
      symbol (partialDerivAlg realIdOneParam) (realFourierChar 1) ≠ 0 ∧
      sigmaLinearEquiv (Multiplicative ℝ)
          (partialDerivEquiv (Multiplicative ℝ) realIdOneParam) =
        Additive.ofMul (ContinuousMonoidHom.toContinuousMonoidHom realFourierMulEquiv.symm) :=
  ⟨pontryaginDualityEquiv_circle_neg_one_ne_one,
    symbol_realIdOneParam_realFourierChar_one_ne_zero,
    sigmaLinearEquiv_multiplicativeReal_realIdOneParam⟩

end Examples

end PaperLib.PontryaginDual

namespace PaperLib.SchwartzBruhat.ElemAbelianSchwartz

open _root_.PontryaginDual _root_.SchwartzBruhat _root_.SchwartzBruhat.ElemAbelianSchwartz

section CoordinateFreeAndQuotients

/-- **Coordinate-Free Characterization on Model Groups**: a fiberwise `C^∞` function `f` on
`ElemAbelianModel m n r F` belongs to `ElemAbelianSchwartz m n r F` if and only if
`g ↦ symbol D₂ (bidualHom G g) * (D₁ f) g` is continuous and globally bounded for every
`(D₁, D₂) ∈ DiffAlg G × DiffAlg (PontryaginDual G)`. -/
theorem rapid_decay_char_model {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    {f : ElemAbelianModel m n r F → ℂ} (hf : IsSmoothElem f) :
    (∃ φ : ElemAbelianSchwartz m n r F, ∀ p, φ p = f p) ↔
      ∀ (D₁ : DiffAlg (Multiplicative (ElemAbelianModel m n r F)))
        (D₂ : DiffAlg (PontryaginDual (Multiplicative (ElemAbelianModel m n r F)))),
        Continuous
            (fun g : Multiplicative (ElemAbelianModel m n r F) ↦
              symbol D₂ (bidualHom (Multiplicative (ElemAbelianModel m n r F)) g) *
                (D₁.1 hf.toSmoothFun).1 g) ∧
          ∃ C : ℝ, ∀ g : Multiplicative (ElemAbelianModel m n r F),
            ‖symbol D₂ (bidualHom (Multiplicative (ElemAbelianModel m n r F)) g) *
              (D₁.1 hf.toSmoothFun).1 g‖ ≤ C :=
  exists_elemAbelianSchwartz_iff_bounded_symbol_mul_diff hf

/-- **Coordinate-Free Characterization and Decomposition Independence**: transfer of the
coordinate-free rapid-decay characterization along any topological group isomorphism
`e₁ : H ≃ₜ* Multiplicative (ElemAbelianModel m₁ n₁ r₁ F₁)` on a locally compact commutative group
`H`, together with independence of the chosen model decomposition `e₁` versus `e₂`. -/
theorem rapid_decay_char_and_decomp_indep {H : Type*} [CommGroup H] [TopologicalSpace H]
    [LocallyCompactSpace H]
    {m₁ n₁ r₁ m₂ n₂ r₂ : ℕ}
    {F₁ : Type*} [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    {F₂ : Type*} [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (e₁ : H ≃ₜ* Multiplicative (ElemAbelianModel m₁ n₁ r₁ F₁))
    (e₂ : H ≃ₜ* Multiplicative (ElemAbelianModel m₂ n₂ r₂ F₂))
    {f : H → ℂ} (hf : IsOneParamSmooth f) :
    ((∃ φ₁ : ElemAbelianSchwartz m₁ n₁ r₁ F₁,
        ∀ p, φ₁ p = f (e₁.symm (Multiplicative.ofAdd p))) ↔
      ∀ (D₁ : DiffAlg H) (D₂ : DiffAlg (PontryaginDual H)),
        Continuous
            (fun h : H ↦ symbol D₂ (bidualHom H h) * (D₁.1 ⟨f, hf⟩).1 h) ∧
          ∃ C : ℝ, ∀ h : H,
            ‖symbol D₂ (bidualHom H h) * (D₁.1 ⟨f, hf⟩).1 h‖ ≤ C) ∧
      ((∃ φ₁ : ElemAbelianSchwartz m₁ n₁ r₁ F₁,
          ∀ p, φ₁ p = f (e₁.symm (Multiplicative.ofAdd p))) ↔
        (∃ φ₂ : ElemAbelianSchwartz m₂ n₂ r₂ F₂,
          ∀ p, φ₂ p = f (e₂.symm (Multiplicative.ofAdd p)))) :=
  ⟨exists_elemAbelianSchwartz_comp_iff_bounded_symbol_mul_diff e₁ hf,
    elemAbelianSchwartz_independent_of_equiv e₁ e₂ hf⟩

/-- **Completed Projective Tensor Splitting and Grothendieck Series**: for any
`f : ElemAbelianSchwartz m (n + b) r F`, the isomorphism
`completedTensorTorusCLE b : S(A') ⊗̂_π C^∞(𝕋^b, ℂ) ≃L[ℂ] S(A)` maps pure tensors to `tensorMul b`,
and Grothendieck's Fréchet series representation yields an absolutely summable expansion
`f = ∑' k, c k • tensorMul b (fn k) (Fn k)` with uniform bounds, pointwise expansion, and
term-by-term Haar integration over `UnitAddTorus (Fin b)`. -/
theorem completed_tensor_torus_and_grothendieck_series {m n r : ℕ} {F : Type*}
    [Fintype F] [Add F] [TopologicalSpace F] {b : ℕ}
    (f : ElemAbelianSchwartz m (n + b) r F) :
    (∀ (u : ElemAbelianSchwartz m n r F) (v : SmoothTorus (Fin b)),
      completedTensorTorusCLE b (CompletedProjectiveTensor.tmul ℂ _ _ u v) = tensorMul b u v) ∧
      ∃ (c : ℕ → ℂ) (fn : ℕ → ElemAbelianSchwartz m n r F) (Fn : ℕ → SmoothTorus (Fin b)),
        Summable (fun k ↦ ‖c k‖) ∧ Tendsto fn atTop (𝓝 0) ∧ Tendsto Fn atTop (𝓝 0) ∧
        HasSum (fun k ↦ c k • tensorMul b (fn k) (Fn k)) f ∧
        (∃ M₁ : ℝ, ∀ k a', ‖fn k a'‖ ≤ M₁) ∧ (∃ M₂ : ℝ, ∀ k g, ‖Fn k g‖ ≤ M₂) ∧
        (∀ (a' : ElemAbelianModel m n r F) (g : UnitAddTorus (Fin b)),
          HasSum (fun k ↦ c k * fn k a' * Fn k g)
            (f (splitModelEquiv m n b r F (a', g)))) ∧
        (∀ (a' : ElemAbelianModel m n r F) (g' : UnitAddTorus (Fin b)),
          HasSum (fun k ↦ c k * fn k a' * SmoothTorus.integralCLM (Fn k))
            (∫ g : UnitAddTorus (Fin b), f (splitModelEquiv m n b r F (a', g' + g)))) :=
  ⟨fun u v ↦ completedTensorTorusCLE_tmul u v, exists_grothendieck_series_torusSplit f⟩

/-- **General Compact-Subgroup Quotient and Probability Haar Averaging (`S(A/K) ≃L S(A)^K`)**:
for any compact subgroup `K` of an elementary abelian Lie group `A = ElemAbelianModel m n r F`,
there exist `a ≤ n`, a subgroup `H_F ≤ F`, an open continuous quotient `q : A →ₜ+ A'` with kernel
`K`, a continuous pullback, a surjective continuous averaging operator `avg`, and a Fréchet
isomorphism `S(A/K) ≃L S(A)^K` computing the normalized Haar integral over `K`. -/
theorem compact_quotient_averaging_iso {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    {K : AddSubgroup (ElemAbelianModel m n r F)}
    (hK : IsCompact (K : Set (ElemAbelianModel m n r F))) :
    ∃ (a : ℕ) (H_F : AddSubgroup F) (_ : Fintype (F ⧸ H_F))
      (q : ElemAbelianModel m n r F →ₜ+ ElemAbelianModel m a r (F ⧸ H_F))
      (pull : ElemAbelianSchwartz m a r (F ⧸ H_F) →L[ℂ] ElemAbelianSchwartz m n r F)
      (avg : ElemAbelianSchwartz m n r F →L[ℂ] ElemAbelianSchwartz m a r (F ⧸ H_F))
      (eInv : ElemAbelianSchwartz m a r (F ⧸ H_F) ≃L[ℂ] invariantSubmodule K),
      a ≤ n ∧
      IsOpenQuotientMap q ∧
      q.toAddMonoidHom.ker = K ∧
      (∀ g p, pull g p = g (q p)) ∧
      Function.Surjective avg ∧
      (∀ g, avg (pull g) = g) ∧
      (∀ g, (eInv g : ElemAbelianSchwartz m n r F) = pull g) ∧
      (∀ f, eInv.symm f = avg f.1) ∧
      (∀ [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
          [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
          (f : ElemAbelianSchwartz m n r F) (p : ElemAbelianModel m n r F),
        avg f (q p) = ∫ k : K, f (p + k.1) ∂μ) :=
  exists_compactQuotient_averaging hK

end CoordinateFreeAndQuotients

section Examples

-- Combined concrete non-degenerate checks covering the coordinate-free Schwartz–Bruhat criterion
-- (positive Gaussian and negative constant-`1` counterexample) and compact quotient averaging over
-- the non-split disconnected infinite subgroup `diagTwistedSubgroup`.
example :
    ((gaussianWitness (m := 1) (n := 1) (r := 1) (F := ZMod 2) (0 : ZMod 2)
        (0, 0, 0, 0) ≠ 0) ∧
      ∀ (D₁ : DiffAlg (Multiplicative (ElemAbelianModel 1 1 1 (ZMod 2))))
        (D₂ : DiffAlg (PontryaginDual (Multiplicative (ElemAbelianModel 1 1 1 (ZMod 2))))),
        Continuous
            (fun g : Multiplicative (ElemAbelianModel 1 1 1 (ZMod 2)) ↦
              symbol D₂ (bidualHom (Multiplicative (ElemAbelianModel 1 1 1 (ZMod 2))) g) *
                (D₁.1 (gaussianWitness (m := 1) (n := 1) (r := 1) (F := ZMod 2)
                  (0 : ZMod 2)).toSmoothFun).1 g) ∧
          ∃ C : ℝ, ∀ g : Multiplicative (ElemAbelianModel 1 1 1 (ZMod 2)),
            ‖symbol D₂ (bidualHom (Multiplicative (ElemAbelianModel 1 1 1 (ZMod 2))) g) *
              (D₁.1 (gaussianWitness (m := 1) (n := 1) (r := 1) (F := ZMod 2)
                (0 : ZMod 2)).toSmoothFun).1 g‖ ≤ C) ∧
      (¬ ∀ (D₁ : DiffAlg (Multiplicative (ElemAbelianModel 1 0 0 PUnit)))
          (D₂ : DiffAlg (PontryaginDual (Multiplicative (ElemAbelianModel 1 0 0 PUnit)))),
          Continuous
              (fun g : Multiplicative (ElemAbelianModel 1 0 0 PUnit) ↦
                symbol D₂ (bidualHom (Multiplicative (ElemAbelianModel 1 0 0 PUnit)) g) *
                  (D₁.1 isSmoothElem_const_one.toSmoothFun).1 g) ∧
            ∃ C : ℝ, ∀ g : Multiplicative (ElemAbelianModel 1 0 0 PUnit),
              ‖symbol D₂ (bidualHom (Multiplicative (ElemAbelianModel 1 0 0 PUnit)) g) *
                (D₁.1 isSmoothElem_const_one.toSmoothFun).1 g‖ ≤ C) ∧
      (∃ (a : ℕ) (H_F : AddSubgroup (ZMod 2)) (_ : Fintype (ZMod 2 ⧸ H_F))
        (q : ElemAbelianModel 1 2 1 (ZMod 2) →ₜ+ ElemAbelianModel 1 a 1 (ZMod 2 ⧸ H_F))
        (avg : ElemAbelianSchwartz 1 2 1 (ZMod 2) →L[ℂ]
          ElemAbelianSchwartz 1 a 1 (ZMod 2 ⧸ H_F))
        (f : ElemAbelianSchwartz 1 2 1 (ZMod 2)),
        a ≤ 2 ∧
        IsOpenQuotientMap q ∧
        q.toAddMonoidHom.ker = diagTwistedSubgroup ∧
        avg f (q 0) = (2 : ℂ)⁻¹ ∧
        avg f ≠ 0) :=
  ⟨gaussianWitness_rapidDecayChar,
    not_bounded_symbol_mul_diff_const_one,
    diagTwistedSubgroup_quotient_averaging_witness⟩

end Examples

end PaperLib.SchwartzBruhat.ElemAbelianSchwartz

end
