/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.SphericalFunctions
public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.LocallyCompactGroupLie.DirectIntegral

/-!
# Harish-Chandra and Kostant Spherical Representation Theorems

This module states the canonical published theorems of Harish-Chandra (1958; Gangolli–Varadarajan
1988) and Kostant (1969) governing spherical unitary representations on connected noncompact
semisimple Lie groups with finite center, proves their uniform rank-one matrix-coefficient decay
corollary for groups with `m_{2α} ≥ 2` (covering `Sp(n, 1)` and `F_4^{(-20)}`), and establishes
base cases and sharpness theorems under standard Lean axioms.

## Main results

* `PaperLib.LieGroup.trivialRep_matrixCoeff_eq_complexElementarySpherical_rho`: base case under
  standard Lean axioms showing that for the trivial unitary representation on `ℂ` of any
  topological group, `⟨v, π(g)v⟩ = φ_{-ρ}(g) = 1`.
* `PaperLib.LieGroup.not_kostant_bound_of_trivialRep_two_le_mult`,
  `PaperLib.LieGroup.not_rankOne_spherical_decay_constant_one_of_weylReflection`: sharpness
  theorems under standard Lean axioms showing that Kostant's bound requires nontriviality of `π`
  when `2 ≤ m_{2α}` and that the multiplicative constant `C ≥ 1` cannot be taken equal to `1` when
  `(m_{2α} - 1) α(H₁) > 1`.
* `PaperLib.LieGroup.harishChandra_elementarySpherical_representation`: Harish-Chandra's `NAK`
  integral representation, `dim V^K = 1`, Weyl invariance, longest Weyl element `w₀ • (-ρ) = ρ`,
  and `W`-uniqueness of the spherical infinitesimal character.
* `PaperLib.LieGroup.harishChandra_spherical_zero_upper_bound`: Harish-Chandra's asymptotic upper
  bound `φ₀(g) ≤ C e^{-ρ(a(g))} (1 + ‖a(g)‖)^d` where `d` is the number of reduced positive
  restricted roots.
* `PaperLib.LieGroup.kostant_rankOne_spherical_unitary_dual`: Kostant's classification of spherical
  unitary infinitesimal characters in rank-one real semisimple Lie groups.
* `PaperLib.LieGroup.complexElementarySpherical_weyl_neg_rho_eq_one`,
  `PaperLib.LieGroup.complexElementarySpherical_weyl_rho_eq_one`,
  `PaperLib.LieGroup.rankOne_nontrivial_spherical_decay`: Weyl-orbit evaluations at `±ρ` and
  uniform exponential matrix-coefficient decay for nontrivial irreducible spherical unitary
  representations when `2 ≤ m_{2α}`.

## References

* Harish-Chandra, *Spherical functions on a semisimple Lie group, I* (1958), Amer. J. Math. 80(2),
  241–310, doi:10.2307/2372786.
* Harish-Chandra, *Spherical functions on a semisimple Lie group, II* (1958), Amer. J. Math. 80(3),
  553–613, doi:10.2307/2372772.
* B. Kostant, *On the existence and irreducibility of certain series of representations* (1969),
  Bull. Amer. Math. Soc. 75(4), 627–642, doi:10.1090/s0002-9904-1969-12235-4.
* R. Gangolli and V. S. Varadarajan, *Harmonic Analysis of Spherical Functions on Real Reductive
  Groups* (1988), Ergebnisse der Mathematik und ihrer Grenzgebiete 101, Springer,
  doi:10.1007/978-3-642-72956-0.
* A. W. Knapp, *Lie Groups Beyond an Introduction* (1996), Progress in Mathematics 140, Birkhäuser,
  doi:10.1007/978-1-4757-2453-0.
* S. Helgason, *Groups and Geometric Analysis* (2000), Mathematical Surveys and Monographs 83, AMS,
  doi:10.1090/surv/083.

## Tags

Harish-Chandra spherical function, Kostant theorem, complementary series, semisimple Lie group,
matrix coefficient decay
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set Topology TauCeti
open scoped ContDiff InnerProductSpace LieGroup Manifold Topology

namespace PaperLib.LieGroup

open _root_.LieGroup

/-! ### 1. Base cases and sharpness under standard Lean axioms (`0` megatheorems) -/

section BaseAndSharpness

/-- **Trivial-Representation Base Case** (proved under standard Lean axioms): for any topological
group `G`, compact subgroup `K`, continuous map `H : C(G, 𝔞)`, functional `ρ : 𝔞 →ₗ[ℝ] ℝ`, and unit
vector `v : ℂ` (`‖v‖ = 1`), the trivial unitary representation `π = ContRepresentation.trivial`
fixes `K` and satisfies `⟪v, π(g)v⟫_ℂ = φ_{-ρ}(g) = 1` for all `g : G`. -/
theorem trivialRep_matrixCoeff_eq_complexElementarySpherical_rho
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (K : Subgroup G) [CompactSpace K]
    {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞] [TopologicalSpace 𝔞]
    (H : C(G, 𝔞)) (ρ : 𝔞 →ₗ[ℝ] ℝ) {v : ℂ} (hv : ‖v‖ = 1) :
    (∀ k : K, ContRepresentation.trivial ℂ G ℂ (k : G) v = v) ∧
      ∀ g : G, inner ℂ v (ContRepresentation.trivial ℂ G ℂ g v) =
        complexElementarySpherical K H ρ (Complex.ofRealCLM.toLinearMap.comp (-ρ)) g := by
  refine ⟨fun _ ↦ rfl, fun g ↦ ?_⟩
  change inner ℂ v v = _
  rw [inner_self_eq_norm_sq_to_K, hv, complexElementarySpherical_neg_rho]
  norm_num

/-- **Sharpness of Nontriviality in Kostant's Theorem** (proved under standard Lean axioms): when
`2 ≤ m_{2α}`, the trivial-representation parameter `|t| = m_α / 2 + m_{2α}` (corresponding to `±ρ`)
strictly exceeds Kostant's complementary-series threshold `m_α / 2 + 1`, and `φ_{±ρ}(g) = 1` fails
to decay as `α(X) → +∞`. -/
theorem not_kostant_bound_of_trivialRep_two_le_mult {m_α m_2α : ℕ} (hm2 : 2 ≤ m_2α) :
    ¬ |(m_α : ℝ) / 2 + (m_2α : ℝ)| ≤
        (if m_2α = 0 then (m_α : ℝ) / 2 else (m_α : ℝ) / 2 + 1) ∧
      ∀ C : ℝ, 0 < C → ∃ x : ℝ, 0 < x ∧
        C * Real.exp ((1 - (m_2α : ℝ)) * x) * (1 + x) < 1 := by
  have hm2_ne : m_2α ≠ 0 := by omega
  have hm2_cast : (2 : ℝ) ≤ (m_2α : ℝ) := by exact_mod_cast hm2
  have hmα_nn : (0 : ℝ) ≤ (m_α : ℝ) := Nat.cast_nonneg m_α
  refine ⟨?_, fun C hC ↦ ?_⟩
  · simp only [hm2_ne, ↓reduceIte]
    rw [abs_of_nonneg (by linarith [hmα_nn, hm2_cast])]
    linarith
  · -- Since `1 - m_{2α} ≤ -1`, `e^{(1 - m_{2α}) x} (1 + x) ≤ e^{-x} (1 + x) ≤ 2 e^{-x / 2}`.
    -- Using `1 + y ≤ e^y`, `e^{x / 2} ≥ 1 + x / 2` and `e^{x / 2} ≥ 1 + x² / 8`, so for large `x`
    -- the product is strictly `< 1`.
    let x : ℝ := max 5 (8 * C + 5)
    have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hx_ge5 : 5 ≤ x := le_max_left _ _
    have hx_geC : 8 * C + 5 ≤ x := le_max_right _ _
    refine ⟨x, hx_pos, ?_⟩
    have hexp_le : Real.exp ((1 - (m_2α : ℝ)) * x) ≤ Real.exp (-x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    -- Using `sum_le_exp_of_nonneg` up to degree 2 bounds `1 + x` strictly by `exp (x / 2)`.
    have hquad : 1 + x / 2 + (x / 2) ^ 2 / 2 ≤ Real.exp (x / 2) := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x / 2) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      linarith
    have h1x_lt : 1 + x < Real.exp (x / 2) := by nlinarith
    have hChalf_lt : C < Real.exp (x / 2) := by
      have hlin := Real.add_one_le_exp (x / 2)
      nlinarith [hlin]
    have hprod1 : C * (1 + x) < Real.exp (x / 2) * Real.exp (x / 2) :=
      mul_lt_mul'' hChalf_lt h1x_lt hC.le (by positivity)
    rw [← Real.exp_add, add_halves] at hprod1
    have hbound : C * Real.exp ((1 - (m_2α : ℝ)) * x) * (1 + x) ≤
        C * (1 + x) * Real.exp (-x) := by
      calc C * Real.exp ((1 - (m_2α : ℝ)) * x) * (1 + x)
          ≤ C * Real.exp (-x) * (1 + x) := by gcongr
        _ = C * (1 + x) * Real.exp (-x) := by ring
    have hlt1 : C * (1 + x) * Real.exp (-x) < 1 := by
      have hm := mul_lt_mul_of_pos_right hprod1 (Real.exp_pos (-x))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    exact hbound.trans_lt hlt1

/-- **Sharpness of `C ≥ 1` on Smooth Lie Groups under Unit-Curvature Normalization** (proved under
standard Lean axioms): on any smooth Lie group `G` with Iwasawa projection `H : C(G, 𝔞)`, Weyl
reflection `k_w : K` negating a unit generator `H₁ ∈ 𝔞` (`‖H₁‖ = 1`), `(m_{2α} - 1) α(H₁) > 1`
(e.g. `m_{2α} = 7`, `α(H₁) ∈ {1/2, 1}` on `ℍ²_𝕆`), and smooth ray spherical function
`t ↦ Re φ_λ(lieExp(t • H₁))`, there exists `t > 0` where `‖φ_λ(lieExp(t • H₁))‖` strictly exceeds
the unscaled `C = 1` bound `e^{(1 - m_{2α}) α(t • H₁)} (1 + ‖t • H₁‖)`. -/
theorem not_rankOne_spherical_decay_constant_one_of_weylReflection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Hmod : Type*} [TopologicalSpace Hmod] (I : ModelWithCorners ℝ E Hmod) [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace Hmod G] [Group G] [IsTopologicalGroup G]
    [LieGroup I ∞ G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (K N : Subgroup G) [CompactSpace K]
    {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)} {posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)}
    {H : C(G, 𝔞)} (hIwa : IsIwasawaProjection I K N 𝔞 posRoots H)
    {k_w : K} {H₁ : 𝔞} (hkw : TauCeti.Lie.Ad (I := I) (k_w : G) H₁.1 = -H₁.1)
    (hnorm : ‖H₁‖ = 1) {α : 𝔞 →ₗ[ℝ] ℝ} {m_2α : ℕ}
    (hc : 1 < ((m_2α : ℝ) - 1) * α H₁)
    (ρ : 𝔞 →ₗ[ℝ] ℝ) (lam : 𝔞 →ₗ[ℝ] ℂ)
    (hdiff : DifferentiableAt ℝ
      (fun t : ℝ ↦ (complexElementarySpherical K H ρ lam
        (lieExp (I := I) (G := G) (t • H₁.1))).re) 0) :
    ∃ t : ℝ, 0 < t ∧
      Real.exp ((1 - (m_2α : ℝ)) * α (t • H₁)) * (1 + ‖t • H₁‖) <
        ‖complexElementarySpherical K H ρ lam (lieExp (I := I) (G := G) (t • H₁.1))‖ := by
  let F : ℝ → ℝ := fun t ↦
    (complexElementarySpherical K H ρ lam (lieExp (I := I) (G := G) (t • H₁.1))).re
  have hF0 : F 0 = 1 := by
    dsimp only [F]
    rw [zero_smul, lieExp_zero,
      complexElementarySpherical_one K H hIwa.mul_right hIwa.map_one, Complex.one_re]
  have heven : ∀ t : ℝ, F (-t) = F t := fun t ↦ by
    dsimp only [F]
    have hconj : (k_w : G) * lieExp (I := I) (G := G) (t • H₁.1) * ((k_w⁻¹ : K) : G) =
        lieExp (I := I) (G := G) ((-t) • H₁.1) := by
      simp [map_smul, hkw, smul_neg, neg_smul]
    rw [← hconj,
      (isBiInvariant_complexElementarySpherical K H hIwa.mul_right ρ lam).apply _ k_w k_w⁻¹]
  obtain ⟨t, ht_pos, hgt⟩ :=
    exists_pos_gt_rankOne_decay_of_even_differentiableAt hF0 heven hdiff hc
  refine ⟨t, ht_pos, ?_⟩
  have hnorm_t : ‖t • H₁‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hnorm, mul_one]
  have hα_t : α (t • H₁) = α H₁ * t := by rw [map_smul, smul_eq_mul, mul_comm]
  rw [hnorm_t, hα_t]
  exact hgt.trans_le (Complex.re_le_norm _)

end BaseAndSharpness

/-! ### 2. Canonical Harish-Chandra and Kostant spherical representation megatheorems -/

section Megatheorems

/-- **Harish-Chandra's Elementary Spherical Function Theorem**
(Gangolli–Varadarajan 1988, *Harmonic Analysis of Spherical Functions on Real Reductive Groups*,
Props. 1.5.8, 3.1.4, 3.2.2 and Thms. 2.2.4, 3.2.3):
Let `G` be a connected noncompact smooth real Lie group with finite center, involutive smooth
automorphism `Θ` differentiating to a Cartan involution on `𝔤 = LeftInvariantDerivation I G`,
maximal compact fixed subgroup `K = G^Θ`, maximal abelian subspace `𝔞 ⊆ 𝔰`, positive restricted
root system `posRoots`, and `NAK` Iwasawa projection `H : C(G, 𝔞)` coupled to `posRoots`. For every
strongly continuous irreducible unitary representation `π` of `G` on a complete complex Hilbert
space `V` admitting a unit `K`-fixed vector `v` (`∀ k : K, π k v = v`, `‖v‖ = 1`), the `K`-fixed
subspace has complex dimension `1`, all elementary spherical integrals `φ_μ` are `W`-invariant in
`μ`, the longest Weyl group element `w₀ ∈ AnalyticalWeylGroup I K 𝔞` maps `-ρ` to `+ρ`, and there
exists an infinitesimal character `lam : 𝔞 →ₗ[ℝ] ℂ`, unique up to the contragredient action of
`AnalyticalWeylGroup I K 𝔞`, such that `⟪v, π(g)v⟫_ℂ = φ_{lam}(g)` for all `g : G`. -/
megatheorem harishChandra_elementarySpherical_representation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Hmod : Type*} [TopologicalSpace Hmod] (I : ModelWithCorners ℝ E Hmod) [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace Hmod G] [Group G] [IsTopologicalGroup G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (hnc : ¬ CompactSpace G) (hcenter : (Subgroup.center G : Set G).Finite)
    (Θ : ContMDiffMonoidMorphism I I ∞ G G) (hΘ_inv : ∀ g : G, Θ (Θ g) = g)
    (hΘ_cartan : (Θ.toInvolutiveLieEquiv hΘ_inv).IsCartanInvolution)
    (K N : Subgroup G) [CompactSpace K] (hK_fix : ∀ g : G, g ∈ K ↔ Θ g = g)
    (𝔞 : Submodule ℝ (LeftInvariantDerivation I G))
    (h𝔞_max : LieEquiv.IsMaximalAbelianIn 𝔞 (Θ.toInvolutiveLieEquiv hΘ_inv).antiFixedSubmodule)
    (posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)) (hpos : LieAlgebra.IsPositiveRootSystem 𝔞 posRoots)
    (H : C(G, 𝔞)) (hIwa : IsIwasawaProjection I K N 𝔞 posRoots H)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : ContRepresentation ℂ G V) (hπ_unit : π.IsUnitary) (hπ_sc : π.IsStronglyContinuous)
    (hπ_irr : π.IsIrreducibleUnitary) {v : V} (hv_fix : ∀ k : K, π (k : G) v = v)
    (hv_norm : ‖v‖ = 1) :
    Module.finrank ℂ (Submodule.span ℂ {w : V | ∀ k : K, π (k : G) w = w}) = 1 ∧
      (∀ (w : AnalyticalWeylGroup I K 𝔞) (μ : 𝔞 →ₗ[ℝ] ℂ) (g : G),
        complexElementarySpherical K H (LieAlgebra.weylVector 𝔞 posRoots)
          (weylComplexDualAct I K 𝔞 w μ) g =
          complexElementarySpherical K H (LieAlgebra.weylVector 𝔞 posRoots) μ g) ∧
      (∃ w₀ : AnalyticalWeylGroup I K 𝔞,
        weylComplexDualAct I K 𝔞 w₀
          (Complex.ofRealCLM.toLinearMap.comp (-LieAlgebra.weylVector 𝔞 posRoots)) =
          Complex.ofRealCLM.toLinearMap.comp (LieAlgebra.weylVector 𝔞 posRoots)) ∧
      ∃ lam : 𝔞 →ₗ[ℝ] ℂ,
        (∀ g : G, inner ℂ v (π g v) =
          complexElementarySpherical K H (LieAlgebra.weylVector 𝔞 posRoots) lam g) ∧
        ∀ μ : 𝔞 →ₗ[ℝ] ℂ,
          (∀ g : G, complexElementarySpherical K H (LieAlgebra.weylVector 𝔞 posRoots) μ g =
            inner ℂ v (π g v)) →
          ∃ w : AnalyticalWeylGroup I K 𝔞, μ = weylComplexDualAct I K 𝔞 w lam

/-- **Harish-Chandra's Asymptotic Upper Bound for `φ₀`**
(Gangolli–Varadarajan 1988, *Harmonic Analysis of Spherical Functions on Real Reductive Groups*,
Theorem 4.6.4, p. 161):
For any connected noncompact semisimple Lie group `(G, Θ, K, N, 𝔞, posRoots, H)` with finite center,
positive restricted root system `posRoots`, `NAK` Iwasawa projection `H : C(G, 𝔞)` coupled to
`posRoots`, and `KA⁺K` Cartan projection `cartanProj : C(G, 𝔞)`, there exists a constant `C ≥ 1`
such that `φ₀(g) ≤ C * exp(-ρ(cartanProj g)) * (1 + ‖cartanProj g‖)^d` for all `g : G`, where `d`
is the number of reduced positive restricted roots. -/
megatheorem harishChandra_spherical_zero_upper_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Hmod : Type*} [TopologicalSpace Hmod] (I : ModelWithCorners ℝ E Hmod) [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace Hmod G] [Group G] [IsTopologicalGroup G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (hnc : ¬ CompactSpace G) (hcenter : (Subgroup.center G : Set G).Finite)
    (Θ : ContMDiffMonoidMorphism I I ∞ G G) (hΘ_inv : ∀ g : G, Θ (Θ g) = g)
    (hΘ_cartan : (Θ.toInvolutiveLieEquiv hΘ_inv).IsCartanInvolution)
    (K N : Subgroup G) [CompactSpace K] (hK_fix : ∀ g : G, g ∈ K ↔ Θ g = g)
    (𝔞 : Submodule ℝ (LeftInvariantDerivation I G))
    (h𝔞_max : LieEquiv.IsMaximalAbelianIn 𝔞 (Θ.toInvolutiveLieEquiv hΘ_inv).antiFixedSubmodule)
    (posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)) (hpos : LieAlgebra.IsPositiveRootSystem 𝔞 posRoots)
    (H : C(G, 𝔞)) (hIwa : IsIwasawaProjection I K N 𝔞 posRoots H)
    (cartanProj : C(G, 𝔞)) (hCartan : IsCartanProjection I K posRoots cartanProj) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : G,
      realElementarySpherical K H (LieAlgebra.weylVector 𝔞 posRoots) 0 g ≤
        C * Real.exp (-LieAlgebra.weylVector 𝔞 posRoots (cartanProj g)) *
          (1 + ‖cartanProj g‖) ^ LieAlgebra.reducedPosRootCount 𝔞 posRoots

/-- **Kostant's Spherical Unitary Dual Theorem in Rank One**
(B. Kostant 1969, "On the existence and irreducibility of certain series of representations",
*Bull. Amer. Math. Soc.* 75(4), 627–642, Theorem 10):
In a connected noncompact rank-one semisimple Lie group (`dim_ℝ 𝔞 = 1`) with finite center and
unique reduced positive root `α ∈ posRoots` (`posRoots ⊆ {α, 2α}`), if `π` is a nontrivial
irreducible strongly continuous unitary representation with unit `K`-fixed vector `v` and spherical
infinitesimal character `lam : 𝔞 →ₗ[ℝ] ℂ`, then either `lam` is purely imaginary (`Re(lam X) = 0`
for all `X ∈ 𝔞`) or `lam = t • α` is real with `|t| ≤ m_α / 2` when `m_{2α} = 0` and
`|t| ≤ m_α / 2 + 1` when `m_{2α} ≠ 0`. -/
megatheorem kostant_rankOne_spherical_unitary_dual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Hmod : Type*} [TopologicalSpace Hmod] (I : ModelWithCorners ℝ E Hmod) [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace Hmod G] [Group G] [IsTopologicalGroup G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (hnc : ¬ CompactSpace G) (hcenter : (Subgroup.center G : Set G).Finite)
    (Θ : ContMDiffMonoidMorphism I I ∞ G G) (hΘ_inv : ∀ g : G, Θ (Θ g) = g)
    (hΘ_cartan : (Θ.toInvolutiveLieEquiv hΘ_inv).IsCartanInvolution)
    (K N : Subgroup G) [CompactSpace K] (hK_fix : ∀ g : G, g ∈ K ↔ Θ g = g)
    (𝔞 : Submodule ℝ (LeftInvariantDerivation I G))
    (h𝔞_max : LieEquiv.IsMaximalAbelianIn 𝔞 (Θ.toInvolutiveLieEquiv hΘ_inv).antiFixedSubmodule)
    (hrank1 : Module.finrank ℝ 𝔞 = 1)
    (posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)) (hpos : LieAlgebra.IsPositiveRootSystem 𝔞 posRoots)
    (H : C(G, 𝔞)) (hIwa : IsIwasawaProjection I K N 𝔞 posRoots H)
    {α : 𝔞 →ₗ[ℝ] ℝ} (hα_mem : α ∈ posRoots) (hα_red : LieAlgebra.IsReducedRoot 𝔞 α)
    (hroots : ∀ β ∈ posRoots, β = α ∨ β = (2 : ℝ) • α)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : ContRepresentation ℂ G V) (hπ_unit : π.IsUnitary) (hπ_sc : π.IsStronglyContinuous)
    (hπ_irr : π.IsIrreducibleUnitary) (hπ_nontriv : ∃ g : G, π g ≠ ContinuousLinearMap.id ℂ V)
    {v : V} (hv_fix : ∀ k : K, π (k : G) v = v) (hv_norm : ‖v‖ = 1)
    {lam : 𝔞 →ₗ[ℝ] ℂ}
    (hlam : ∀ g : G, inner ℂ v (π g v) =
      complexElementarySpherical K H (LieAlgebra.weylVector 𝔞 posRoots) lam g) :
    (∀ X : 𝔞, (lam X).re = 0) ∨
      ∃ t : ℝ, lam = Complex.ofRealCLM.toLinearMap.comp (t • α) ∧
        |t| ≤ (if LieAlgebra.restrictedRootMult 𝔞 ((2 : ℝ) • α) = 0
          then (LieAlgebra.restrictedRootMult 𝔞 α : ℝ) / 2
          else (LieAlgebra.restrictedRootMult 𝔞 α : ℝ) / 2 + 1)

/-! ### 3. Corollaries of the Harish-Chandra and Kostant theorems -/

/-- Weyl-orbit evaluation at `-ρ`: for every `w ∈ W` and `g : G`, `φ_{w • (-ρ)}(g) = 1`. -/
@[megatheorem_corollary]
theorem complexElementarySpherical_weyl_neg_rho_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Hmod : Type*} [TopologicalSpace Hmod] (I : ModelWithCorners ℝ E Hmod) [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace Hmod G] [Group G] [IsTopologicalGroup G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (hnc : ¬ CompactSpace G) (hcenter : (Subgroup.center G : Set G).Finite)
    (Θ : ContMDiffMonoidMorphism I I ∞ G G) (hΘ_inv : ∀ g : G, Θ (Θ g) = g)
    (hΘ_cartan : (Θ.toInvolutiveLieEquiv hΘ_inv).IsCartanInvolution)
    (K N : Subgroup G) [CompactSpace K] (hK_fix : ∀ g : G, g ∈ K ↔ Θ g = g)
    (𝔞 : Submodule ℝ (LeftInvariantDerivation I G))
    (h𝔞_max : LieEquiv.IsMaximalAbelianIn 𝔞 (Θ.toInvolutiveLieEquiv hΘ_inv).antiFixedSubmodule)
    (posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)) (hpos : LieAlgebra.IsPositiveRootSystem 𝔞 posRoots)
    (H : C(G, 𝔞)) (hIwa : IsIwasawaProjection I K N 𝔞 posRoots H)
    (w : AnalyticalWeylGroup I K 𝔞) (g : G) :
    complexElementarySpherical K H (LieAlgebra.weylVector 𝔞 posRoots)
      (weylComplexDualAct I K 𝔞 w
        (Complex.ofRealCLM.toLinearMap.comp (-LieAlgebra.weylVector 𝔞 posRoots))) g = 1 := by
  have hweyl := (harishChandra_elementarySpherical_representation I hnc hcenter Θ hΘ_inv
    hΘ_cartan K N hK_fix 𝔞 h𝔞_max posRoots hpos H hIwa
    (ContRepresentation.trivial ℂ G ℂ) ContRepresentation.isUnitary_trivial
    ContRepresentation.isStronglyContinuous_trivial
    (ContRepresentation.isIrreducibleUnitary_trivial_complex G)
    (fun _ ↦ rfl) (norm_one (α := ℂ))).2.1
  rw [hweyl, complexElementarySpherical_neg_rho]

/-- Weyl-orbit evaluation at `ρ`: for every `w ∈ W` and `g : G`, `φ_{w • ρ}(g) = 1`. -/
@[megatheorem_corollary]
theorem complexElementarySpherical_weyl_rho_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Hmod : Type*} [TopologicalSpace Hmod] (I : ModelWithCorners ℝ E Hmod) [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace Hmod G] [Group G] [IsTopologicalGroup G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (hnc : ¬ CompactSpace G) (hcenter : (Subgroup.center G : Set G).Finite)
    (Θ : ContMDiffMonoidMorphism I I ∞ G G) (hΘ_inv : ∀ g : G, Θ (Θ g) = g)
    (hΘ_cartan : (Θ.toInvolutiveLieEquiv hΘ_inv).IsCartanInvolution)
    (K N : Subgroup G) [CompactSpace K] (hK_fix : ∀ g : G, g ∈ K ↔ Θ g = g)
    (𝔞 : Submodule ℝ (LeftInvariantDerivation I G))
    (h𝔞_max : LieEquiv.IsMaximalAbelianIn 𝔞 (Θ.toInvolutiveLieEquiv hΘ_inv).antiFixedSubmodule)
    (posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)) (hpos : LieAlgebra.IsPositiveRootSystem 𝔞 posRoots)
    (H : C(G, 𝔞)) (hIwa : IsIwasawaProjection I K N 𝔞 posRoots H)
    (w : AnalyticalWeylGroup I K 𝔞) (g : G) :
    complexElementarySpherical K H (LieAlgebra.weylVector 𝔞 posRoots)
      (weylComplexDualAct I K 𝔞 w
        (Complex.ofRealCLM.toLinearMap.comp (LieAlgebra.weylVector 𝔞 posRoots))) g = 1 := by
  obtain ⟨_, hweyl, ⟨w₀, hw₀⟩, -⟩ :=
    harishChandra_elementarySpherical_representation I hnc hcenter Θ hΘ_inv
      hΘ_cartan K N hK_fix 𝔞 h𝔞_max posRoots hpos H hIwa
      (ContRepresentation.trivial ℂ G ℂ) ContRepresentation.isUnitary_trivial
      ContRepresentation.isStronglyContinuous_trivial
      (ContRepresentation.isIrreducibleUnitary_trivial_complex G)
      (fun _ ↦ rfl) (norm_one (α := ℂ))
  rw [← hw₀, ← weylComplexDualAct_mul, hweyl, complexElementarySpherical_neg_rho]

/-- **Uniform Matrix-Coefficient Decay in Rank-One Groups with `2 ≤ m_{2α}`**
(combining Harish-Chandra's spherical representation and `φ₀` bound, Kostant's spherical unitary
dual theorem, and log-convexity of `μ ↦ log φ_μ`):
In any connected noncompact rank-one semisimple Lie group with `posRoots = {α, 2α}`,
`2 ≤ m_{2α}` (covering `Sp(n, 1)` where `m_{2α} = 3` and `F_4^{(-20)}` where `m_{2α} = 7`), and
nontrivial Weyl reflection `-id` on `𝔞`, there exists `C ≥ 1` depending only on `(G, H, cartanProj)`
such that every nontrivial irreducible strongly continuous unitary representation `π` with unit
`K`-fixed vector `v` satisfies
`‖⟪v, π(k₁ * lieExp X * k₂)v⟫_ℂ‖ ≤ C * exp((1 - m_{2α}) α(X)) * (1 + ‖X‖)` for all
`X ∈ closedWeylChamber posRoots` and `k₁, k₂ : K`. -/
@[megatheorem_corollary]
theorem rankOne_nontrivial_spherical_decay
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Hmod : Type*} [TopologicalSpace Hmod] (I : ModelWithCorners ℝ E Hmod) [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace Hmod G] [Group G] [IsTopologicalGroup G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (hnc : ¬ CompactSpace G) (hcenter : (Subgroup.center G : Set G).Finite)
    (Θ : ContMDiffMonoidMorphism I I ∞ G G) (hΘ_inv : ∀ g : G, Θ (Θ g) = g)
    (hΘ_cartan : (Θ.toInvolutiveLieEquiv hΘ_inv).IsCartanInvolution)
    (K N : Subgroup G) [CompactSpace K] (hK_fix : ∀ g : G, g ∈ K ↔ Θ g = g)
    (𝔞 : Submodule ℝ (LeftInvariantDerivation I G))
    (h𝔞_max : LieEquiv.IsMaximalAbelianIn 𝔞 (Θ.toInvolutiveLieEquiv hΘ_inv).antiFixedSubmodule)
    (hrank1 : Module.finrank ℝ 𝔞 = 1)
    (hw_neg : ∃ w : AnalyticalWeylGroup I K 𝔞, ∀ X : 𝔞, weylLinearEquiv I K 𝔞 w X = -X)
    (posRoots : Finset (𝔞 →ₗ[ℝ] ℝ)) (hpos : LieAlgebra.IsPositiveRootSystem 𝔞 posRoots)
    (H : C(G, 𝔞)) (hIwa : IsIwasawaProjection I K N 𝔞 posRoots H)
    {α : 𝔞 →ₗ[ℝ] ℝ} (hα_red : LieAlgebra.IsReducedRoot 𝔞 α)
    (hpair : ∀ β : 𝔞 →ₗ[ℝ] ℝ, β ∈ posRoots ↔ β = α ∨ β = (2 : ℝ) • α)
    (hm2 : 2 ≤ LieAlgebra.restrictedRootMult 𝔞 ((2 : ℝ) • α))
    (cartanProj : C(G, 𝔞)) (hCartan : IsCartanProjection I K posRoots cartanProj) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (π : ContRepresentation ℂ G V),
        π.IsUnitary → π.IsStronglyContinuous → π.IsIrreducibleUnitary →
        (∃ g : G, π g ≠ ContinuousLinearMap.id ℂ V) →
        ∀ {v : V}, (∀ k : K, π (k : G) v = v) → ‖v‖ = 1 →
        ∀ X ∈ LieAlgebra.closedWeylChamber posRoots, ∀ k₁ k₂ : K,
          ‖inner ℂ v (π ((k₁ : G) * lieExp (I := I) (G := G) X.1 * (k₂ : G)) v)‖ ≤
            C * Real.exp ((1 - (LieAlgebra.restrictedRootMult 𝔞 ((2 : ℝ) • α) : ℝ)) * α X) *
              (1 + ‖X‖) := by
  have _ : FiniteDimensional ℝ 𝔞 := FiniteDimensional.of_finrank_pos (hrank1 ▸ zero_lt_one)
  obtain ⟨C, hC1, hC_bound⟩ := harishChandra_spherical_zero_upper_bound I hnc hcenter Θ hΘ_inv
    hΘ_cartan K N hK_fix 𝔞 h𝔞_max posRoots hpos H hIwa cartanProj hCartan
  refine ⟨C, hC1, ?_⟩
  intro V _ _ _ π hπ_unit hπ_sc hπ_irr hπ_nt v hv_fix hv_norm X hX_ch k₁ k₂
  have hα_mem : α ∈ posRoots := (hpair α).mpr (Or.inl rfl)
  have hroots : ∀ β ∈ posRoots, β = α ∨ β = (2 : ℝ) • α := fun β hβ ↦ (hpair β).mp hβ
  have hd1 : LieAlgebra.reducedPosRootCount 𝔞 posRoots = 1 :=
    LieAlgebra.reducedPosRootCount_eq_one_of_rankOne hα_mem hα_red hroots
  have hρ_eq : LieAlgebra.weylVector 𝔞 posRoots =
      ((LieAlgebra.restrictedRootMult 𝔞 α : ℝ) / 2 +
        (LieAlgebra.restrictedRootMult 𝔞 ((2 : ℝ) • α) : ℝ)) • α :=
    LieAlgebra.weylVector_eq_of_rankOne_pair hα_red.1.1 hpair
  obtain ⟨_, hweyl_inv, _, lam, hlam_rep, -⟩ :=
    harishChandra_elementarySpherical_representation I hnc hcenter Θ hΘ_inv hΘ_cartan K N hK_fix
      𝔞 h𝔞_max posRoots hpos H hIwa π hπ_unit hπ_sc hπ_irr hv_fix hv_norm
  have hkost := kostant_rankOne_spherical_unitary_dual I hnc hcenter Θ hΘ_inv hΘ_cartan K N hK_fix
    𝔞 h𝔞_max hrank1 posRoots hpos H hIwa hα_mem hα_red hroots π hπ_unit hπ_sc hπ_irr hπ_nt
    hv_fix hv_norm hlam_rep
  have hm2_ne : LieAlgebra.restrictedRootMult 𝔞 ((2 : ℝ) • α) ≠ 0 := by omega
  have hφ0_X : realElementarySpherical K H (LieAlgebra.weylVector 𝔞 posRoots) 0
      (lieExp (I := I) (G := G) X.1) ≤
      C * Real.exp (-LieAlgebra.weylVector 𝔞 posRoots X) * (1 + ‖X‖) := by
    have h0 := hC_bound (lieExp (I := I) (G := G) X.1)
    rwa [hCartan.2.2 X hX_ch, hd1, pow_one] at h0
  have hX_nonneg : 0 ≤ α X := LieAlgebra.mem_closedWeylChamber_iff.mp hX_ch α hα_mem
  obtain ⟨w₀, hw₀⟩ := hw_neg
  have hlam_cases : (∀ Y : 𝔞, (lam Y).re = 0) ∨
      ∃ t : ℝ, |t| ≤ (LieAlgebra.restrictedRootMult 𝔞 α : ℝ) / 2 + 1 ∧
        lam = Complex.ofRealCLM.toLinearMap.comp (t • α) ∧
        realElementarySpherical K H (LieAlgebra.weylVector 𝔞 posRoots) ((-t) • α)
          (lieExp (I := I) (G := G) X.1) =
          realElementarySpherical K H (LieAlgebra.weylVector 𝔞 posRoots) (t • α)
            (lieExp (I := I) (G := G) X.1) := by
    rcases hkost with him | ⟨t, hlam_t, ht_bound⟩
    · exact Or.inl him
    · simp only [hm2_ne, ↓reduceIte] at ht_bound
      refine Or.inr ⟨t, ht_bound, hlam_t, ?_⟩
      have hw := hweyl_inv w₀ (Complex.ofRealCLM.toLinearMap.comp (t • α))
        (lieExp (I := I) (G := G) X.1)
      rw [weylComplexDualAct_of_neg I hw₀ α t, complexElementarySpherical_ofReal,
        complexElementarySpherical_ofReal] at hw
      exact Complex.ofReal_injective hw
  rw [hlam_rep]
  exact norm_complexElementarySpherical_le_of_rankOne_bound K H hIwa.mul_right α hm2 hρ_eq hC1
    hX_nonneg hφ0_X hlam_cases k₁ k₂

end Megatheorems

end PaperLib.LieGroup
