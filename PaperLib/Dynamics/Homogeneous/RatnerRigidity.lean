module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnipotentFlow
public import PaperLib.Meta.Megatheorem
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Geometry.Lie.Subgroup.CartanChart
import TauCeti.Geometry.Lie.Tangent.LeftInvariantDerivation

/-!
# Ratner's Measure Classification, Shah's Equidistribution, and Orbit-Closure Rigidity

This pillar module declares Ratner's Measure Classification Theorem and Shah's Multi-Parameter
Unipotent Product Equidistribution Theorem on homogeneous spaces $G / \Gamma$ of connected
finite-dimensional real Lie groups, deduces Ratner's Topological Orbit-Closure Theorem and its
standard `@[megatheorem_corollary]` consequences from them, and proves unconditional base cases,
joint-hypothesis non-vacuity, and hypothesis-sharpness theorems under standard Lean axioms:

1. **Ratner's Measure Classification Theorem** (`PaperLib.Dynamics.ratner_measureClassification`;
   Ratner 1991, *Ann. of Math.* 134, 545–607, Thm. 1): on any coset space $G / \Gamma$ modulo a
   discrete subgroup $\Gamma \le G$, every Borel probability measure ergodic under an
   $\mathrm{Ad}$-unipotent-generated subgroup $U \le G$ is the pushforward along
   `homogeneousOrbitMap` of an $L$-invariant Borel probability measure on a closed orbit
   $L \cdot g\Gamma$ with $U \le L$ and $\mathrm{supp}(\nu) = L \cdot g\Gamma$.
2. **Shah's Multi-Parameter Unipotent Product Equidistribution Theorem**
   (`PaperLib.Dynamics.shah_unipotentProductEquidistribution`; Shah 1994, *Duke Math. J.* 75,
   711–732, Section 1; generalizing Ratner 1991, *Duke Math. J.* 63, 235–280, Thms. A and B):
   when $\Gamma \le G$ is a finite-covolume measure lattice and
   $\varphi_0, \dots, \varphi_{k-1} : \mathbb{R} \to G$ are continuous $\mathrm{Ad}$-unipotent
   one-parameter subgroups generating $U \le G$, for every $x \in G / \Gamma$ there exist a closed
   connected subgroup $L \le G$ and a $U$-ergodic, $L$-invariant Borel probability measure $\nu$
   with $\overline{U \cdot x} = L \cdot x$ to which the $k$-dimensional box averages of
   $\psi(\varphi_0(t_0) \cdots \varphi_{k-1}(t_{k-1}) \cdot x)$ converge as $T \to +\infty$ for
   every bounded continuous observable $\psi \in C_b(G / \Gamma, \mathbb{R})$.
3. **Ratner's Topological Orbit-Closure Theorem** (`PaperLib.Dynamics.ratner_orbitClosure`;
   Ratner 1991, *Duke Math. J.* 63, 235–280, Thm. A): proved as a `@[megatheorem_corollary]` from
   `PaperLib.Dynamics.shah_unipotentProductEquidistribution` via Portmanteau zero complement mass,
   Baire category orbit-inclusion descent, and ascending-chain maximality in the Lie subalgebra
   lattice of `G`.
4. **Standard corollaries**: homogeneity and `IsRatnerMeasureRigid` / `IsRatnerOrbitClosureRigid`
   bridges, $L$-invariance and support extraction, homogeneous-measure upgrade of orbit-closure
   measures via `homogeneousOrbitHomeomorphOfIsClosed`, cocompact stabilizer descent on compact
   quotients, the maximal-subgroup Hedlund/Oppenheim orbit-closure dichotomy, orbit density in the
   absence of proper closed invariant-measure orbits, and full $G$-invariance of ergodic measures
   in the absence of proper closed homogeneous orbits.
5. **Unconditional base cases, joint non-vacuity, and sharpness (standard Lean axioms)**:
   unconditional verification of all hypotheses and conclusions on the nontrivial circle quotient
   `Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup` for `U = ⊤`, trivial-tuple equidistribution
   base case for arbitrary `k : ℕ`, infinite-covolume sharpness for Shah equidistribution,
   sharpness showing `IsAdUnipotentOneParamGenerated` cannot be weakened to
   `IsAdUnipotentGenerated` in `ratner_orbitClosure`, and sharpness showing `ErgodicSMul` cannot be
   dropped in `ratner_measureClassification`.

Additional base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples live in
`PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnipotentFlow`.

## Main results

- `PaperLib.Dynamics.ratner_measureClassification`: canonical `megatheorem` for Ratner's measure
  classification theorem.
- `PaperLib.Dynamics.shah_unipotentProductEquidistribution`: canonical `megatheorem` for Shah's
  multi-parameter unipotent product equidistribution theorem.
- `PaperLib.Dynamics.ratner_orbitClosure`: `@[megatheorem_corollary]` deducing Ratner's topological
  orbit-closure theorem from `PaperLib.Dynamics.shah_unipotentProductEquidistribution`.
- `PaperLib.Dynamics.support_eq_orbit_of_smulInvariantMeasure_of_compl_eq_zero`: proved support
  characterization $\mathrm{supp}(\nu) = L \cdot x$ for $L$-invariant probability measures giving
  zero mass to $(L \cdot x)^c$ when $L \cdot x$ is closed.
- `PaperLib.Dynamics.smulInvariantMeasure_and_support_eq_orbit_of_ergodic_adUnipotent`: standalone
  `@[megatheorem_corollary]` extracting the closed subgroup `L ≥ U`, closed orbit `L • gΓ =
  ν.support`, and `L`-invariance of any `U`-ergodic probability measure `ν`.
- `PaperLib.Dynamics.ratner_measure_and_orbitClosure_corollaries`: cohesive
  `@[megatheorem_corollary]` exporting homogeneity, `IsRatnerMeasureRigid` (discrete and
  measure-lattice versions), automatic `G`-invariance in the absence of proper closed homogeneous
  orbits, `IsRatnerOrbitClosureRigid`, homogeneous-measure upgrade of orbit closures, cocompact
  stabilizer descent, the maximal-subgroup orbit-closure dichotomy, and the orbit-density
  criterion.
- `PaperLib.Dynamics.ratner_measureClassification_circle_top`,
  `PaperLib.Dynamics.ratner_orbitClosure_circle_top`,
  `PaperLib.Dynamics.shah_unipotentProductEquidistribution_trivial`: unconditional base cases and
  joint-hypothesis non-vacuity theorems under standard Lean axioms.
- `PaperLib.Dynamics.not_ratner_orbitClosure_of_not_oneParamGenerated`,
  `PaperLib.Dynamics.not_ratner_measureClassification_of_not_ergodic`,
  `PaperLib.Dynamics.not_shah_unipotentProductEquidistribution_of_infiniteCovolume`: unconditional
  hypothesis-sharpness theorems under standard Lean axioms.

## References

- M. Ratner (1991), *On Raghunathan's measure conjecture*, Ann. of Math. (2) **134**, 545–607,
  `doi:10.2307/2944357`.
- M. Ratner (1991), *Raghunathan's topological conjecture and distributions of unipotent flows*,
  Duke Math. J. **63**, 235–280, `doi:10.1215/s0012-7094-91-06311-8`.
- N. A. Shah (1994), *Limit distributions of polynomial trajectories on homogeneous spaces*,
  Duke Math. J. **75**, no. 3, 711–732, Section 1, `doi:10.1215/S0012-7094-94-07521-2`,
  `MR1291701`, `Zbl 0821.22006`.
- M. B. Bekka and M. Mayer (2000), *Ergodic Theory and Topological Dynamics of Group Actions on
  Homogeneous Spaces*, Cambridge Univ. Press, `doi:10.1017/cbo9780511758898`.
- M. Einsiedler and T. Ward (2011), *Ergodic Theory with a View Towards Number Theory*, Springer,
  `doi:10.1007/978-0-85729-021-2`.
- M. S. Raghunathan (1972), *Discrete Subgroups of Lie Groups*, Springer,
  `doi:10.1007/978-3-642-86426-1`.
-/

public section

open BoundedContinuousFunction Dynamics Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold Pointwise

namespace PaperLib.Dynamics

/-! ### 1. Canonical Ratner measure-classification and Shah equidistribution megatheorems -/

/-- **Ratner's Measure Classification Theorem** (Ratner 1991, *On Raghunathan's measure
conjecture*, Ann. of Math. 134, 545–607, Theorem 1). Let `G` be a connected finite-dimensional real
Lie group, `Γ ≤ G` a discrete subgroup, and `U ≤ G` a subgroup generated by $\mathrm{Ad}$-unipotent
elements. Then every `U`-invariant, `U`-ergodic Borel probability measure `ν` on `G ⧸ Γ` is
algebraic: there exist a closed subgroup `L ≥ U`, a point `g ∈ G` with closed orbit `L • gΓ`, and
an `L`-invariant Borel probability measure `μL` on `L ⧸ orbitStabilizerSubgroup L Γ g` pushing
forward to `ν` along `homogeneousOrbitMap L Γ g`, with `ν.support = L • gΓ`. -/
megatheorem ratner_measureClassification.{uE, uH, uG}
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type uG} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [ConnectedSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ]
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (U : Subgroup G) (hU : IsAdUnipotentGenerated I U)
    (ν : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν] [ErgodicSMul U (G ⧸ Γ) ν] :
    ∃ (L : Subgroup G) (g : G),
      U ≤ L ∧ IsClosed (L : Set G) ∧
      IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) ∧
      ∃ (μL : @Measure (L ⧸ orbitStabilizerSubgroup L Γ g)
          (borel (L ⧸ orbitStabilizerSubgroup L Γ g))),
        @IsProbabilityMeasure _ (borel _) μL ∧
        @SMulInvariantMeasure L (L ⧸ orbitStabilizerSubgroup L Γ g) _ (borel _) μL ∧
        @Measure.map _ _ (borel _) _ (homogeneousOrbitMap L Γ g) μL = ν ∧
        ν.support = MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)

/-- **Shah's Multi-Parameter Unipotent Product Equidistribution Theorem** (Nimish A. Shah, *Limit
distributions of polynomial trajectories on homogeneous spaces*, Duke Math. J. **75** (1994),
no. 3, 711–732, Section 1; DOI `10.1215/S0012-7094-94-07521-2`, MR1291701, Zbl 0821.22006;
generalizing Marina Ratner, *Raghunathan's topological conjecture and distributions of unipotent
flows*, Duke Math. J. **63** (1991), no. 1, 235–280, Theorems A and B; DOI
`10.1215/s0012-7094-91-06311-8`).

Let `G` be a connected, finite-dimensional, smooth, boundaryless, Hausdorff, second-countable real
Lie group, `Γ ≤ G` a finite-covolume measure lattice with respect to a regular left Haar measure
`μ`, and `φ : Fin k → (Multiplicative ℝ →* G)` a finite family of continuous $\mathrm{Ad}$-unipotent
one-parameter subgroups generating `U = Subgroup.closure (⋃ i, (φ i).range)`. Then for every
`x : G ⧸ Γ`, there exist a closed connected subgroup `L ≤ G` and a `U`-ergodic, `L`-invariant Borel
probability measure `ν` on `G ⧸ Γ` with `closure (U • x) = L • x` such that the normalized box
averages `T⁻¹ ^ k * ∫ t in (0, T]^k, ψ (φ 0 (t 0) * ... * φ (k-1) (t (k-1)) • x)` converge to
`∫ y, ψ y ∂ν` as `T → +∞` for every bounded continuous observable
`ψ : BoundedContinuousFunction (G ⧸ Γ) ℝ`. -/
megatheorem shah_unipotentProductEquidistribution.{uE, uH, uG}
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type uG} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [ConnectedSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {Γ : Subgroup G} (hΓ : Γ.IsMeasureLattice μ)
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    {k : ℕ} (φ : Fin k → (Multiplicative ℝ →* G))
    (hφ_cont : ∀ i, Continuous (φ i))
    (hφ_unip : ∀ i (t : Multiplicative ℝ), IsAdUnipotent I (φ i t)) (x : G ⧸ Γ) :
    ∃ (L : Subgroup G) (ν : Measure (G ⧸ Γ)),
      IsClosed (L : Set G) ∧ IsConnected (L : Set G) ∧
      closure (MulAction.orbit
        (Subgroup.closure (⋃ i : Fin k, ((φ i).range : Set G))) x) =
        MulAction.orbit L x ∧
      IsProbabilityMeasure ν ∧ SMulInvariantMeasure L (G ⧸ Γ) ν ∧
      ErgodicSMul (Subgroup.closure (⋃ i : Fin k, ((φ i).range : Set G))) (G ⧸ Γ) ν ∧
      ∀ ψ : BoundedContinuousFunction (G ⧸ Γ) ℝ,
        Tendsto (fun T : ℝ ↦ T⁻¹ ^ k *
          ∫ t in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (0 : ℝ) T),
            ψ ((List.ofFn fun i : Fin k ↦ φ i (Multiplicative.ofAdd (t i))).prod • x))
          atTop (𝓝 (∫ y, ψ y ∂ν))

private lemma le_of_orbit_subset_of_isConnected_isClosed
    {G : Type*} [TopologicalSpace G] [LocallyCompactSpace G]
    [Group G] [IsTopologicalGroup G] {Γ L₀ L₁ : Subgroup G} [Countable Γ]
    (hL₀_cl : IsClosed (L₀ : Set G)) (hL₀_conn : IsConnected (L₀ : Set G))
    (hL₁_cl : IsClosed (L₁ : Set G)) {x : G ⧸ Γ}
    (hsub : MulAction.orbit L₀ x ⊆ MulAction.orbit L₁ x) : L₀ ≤ L₁ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have _ : LocallyCompactSpace L₀ := hL₀_cl.locallyCompactSpace
  have _ : BaireSpace L₀ := BaireSpace.of_t2Space_locallyCompactSpace
  have _ : ConnectedSpace L₀ := Subtype.connectedSpace hL₀_conn
  let F : Γ → Set L₀ := fun γ ↦ {l : L₀ | l.1 * (g * γ.1⁻¹ * g⁻¹) ∈ L₁}
  have hF_cl : ∀ γ : Γ, IsClosed (F γ) := fun γ ↦
    hL₁_cl.preimage (continuous_subtype_val.mul continuous_const)
  have hF_univ : ⋃ γ : Γ, F γ = univ := by
    refine eq_univ_of_forall fun l ↦ ?_
    obtain ⟨l₁, hl₁⟩ := hsub ⟨l, rfl⟩
    have hmem : (l₁.1 * g)⁻¹ * (l.1 * g) ∈ Γ := QuotientGroup.eq.mp hl₁
    refine mem_iUnion.mpr ⟨⟨(l₁.1 * g)⁻¹ * (l.1 * g), hmem⟩, ?_⟩
    change l.1 * (g * ((l₁.1 * g)⁻¹ * (l.1 * g))⁻¹ * g⁻¹) ∈ L₁
    have heq : l.1 * (g * ((l₁.1 * g)⁻¹ * (l.1 * g))⁻¹ * g⁻¹) = l₁.1 := by group
    rw [heq]; exact l₁.2
  obtain ⟨γ₀, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hF_cl hF_univ
  let H : Subgroup L₀ := L₁.subgroupOf L₀
  have hW_sub : (· * a) ⁻¹' interior (F γ₀) ⊆ (H : Set L₀) := fun w hw ↦ by
    have hwa : w * a ∈ F γ₀ := interior_subset hw
    have haF : a ∈ F γ₀ := interior_subset ha
    change w.1 ∈ L₁
    have hmul : (w * a).1 * (g * γ₀.1⁻¹ * g⁻¹) * (a.1 * (g * γ₀.1⁻¹ * g⁻¹))⁻¹ ∈ L₁ :=
      L₁.mul_mem hwa (L₁.inv_mem haF)
    have heq : (w * a).1 * (g * γ₀.1⁻¹ * g⁻¹) * (a.1 * (g * γ₀.1⁻¹ * g⁻¹))⁻¹ = w.1 := by
      change (w.1 * a.1) * (g * γ₀.1⁻¹ * g⁻¹) * (a.1 * (g * γ₀.1⁻¹ * g⁻¹))⁻¹ = w.1; group
    rwa [heq] at hmul
  have hH_open : IsOpen (H : Set L₀) :=
    Subgroup.isOpen_of_mem_nhds H (g := 1) <|
      Filter.mem_of_superset
        ((isOpen_interior.preimage (continuous_mul_const a)).mem_nhds (by simpa using ha)) hW_sub
  have hH_univ : (H : Set L₀) = univ :=
    IsClopen.eq_univ ⟨H.isClosed_of_isOpen hH_open, hH_open⟩ ⟨1, H.one_mem⟩
  intro l hl
  exact Subgroup.mem_subgroupOf.mp (Set.eq_univ_iff_forall.mp hH_univ ⟨l, hl⟩)

private lemma range_le_of_orbit_subset_of_isClosed
    {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    {Γ L : Subgroup G} [Countable Γ] (hL_cl : IsClosed (L : Set G))
    {φ : Multiplicative ℝ →* G} (hφ_cont : Continuous φ) {x : G ⧸ Γ}
    (hsub : MulAction.orbit φ.range x ⊆ MulAction.orbit L x) : φ.range ≤ L := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  let f : ℝ → G := fun t ↦ φ (Multiplicative.ofAdd t)
  have hf_cont : Continuous f := hφ_cont.comp continuous_id
  let F : Γ → Set ℝ := fun γ ↦ {t : ℝ | f t * (g * γ.1⁻¹ * g⁻¹) ∈ L}
  have hF_cl : ∀ γ : Γ, IsClosed (F γ) := fun γ ↦
    hL_cl.preimage (hf_cont.mul continuous_const)
  have hF_univ : ⋃ γ : Γ, F γ = univ := by
    refine eq_univ_of_forall fun t ↦ ?_
    obtain ⟨l, hl⟩ := hsub ⟨⟨f t, ⟨Multiplicative.ofAdd t, rfl⟩⟩, rfl⟩
    have hmem : (l.1 * g)⁻¹ * (f t * g) ∈ Γ := QuotientGroup.eq.mp hl
    refine mem_iUnion.mpr ⟨⟨(l.1 * g)⁻¹ * (f t * g), hmem⟩, ?_⟩
    change f t * (g * ((l.1 * g)⁻¹ * (f t * g))⁻¹ * g⁻¹) ∈ L
    have heq : f t * (g * ((l.1 * g)⁻¹ * (f t * g))⁻¹ * g⁻¹) = l.1 := by group
    rw [heq]; exact l.2
  obtain ⟨γ₀, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hF_cl hF_univ
  let H : AddSubgroup ℝ :=
    { carrier := {t : ℝ | f t ∈ L}
      zero_mem' := by simp [f]
      add_mem' := fun {s t} hs ht ↦ by
        change φ (Multiplicative.ofAdd (s + t)) ∈ L
        rw [ofAdd_add, map_mul]; exact L.mul_mem hs ht
      neg_mem' := fun {s} hs ↦ by
        change φ (Multiplicative.ofAdd (-s)) ∈ L
        rw [ofAdd_neg, map_inv]; exact L.inv_mem hs }
  have hW_sub : (· + a) ⁻¹' interior (F γ₀) ⊆ (H : Set ℝ) := fun w hw ↦ by
    have hwa : w + a ∈ F γ₀ := interior_subset hw
    have haF : a ∈ F γ₀ := interior_subset ha
    change f w ∈ L
    have hmul : f (w + a) * (g * γ₀.1⁻¹ * g⁻¹) * (f a * (g * γ₀.1⁻¹ * g⁻¹))⁻¹ ∈ L :=
      L.mul_mem hwa (L.inv_mem haF)
    have hfw : f (w + a) = f w * f a := by
      change φ (Multiplicative.ofAdd (w + a)) = _; rw [ofAdd_add, map_mul]
    rw [hfw] at hmul
    have heq : f w * f a * (g * γ₀.1⁻¹ * g⁻¹) * (f a * (g * γ₀.1⁻¹ * g⁻¹))⁻¹ = f w := by group
    rwa [heq] at hmul
  have hH_open : IsOpen (H : Set ℝ) :=
    AddSubgroup.isOpen_of_mem_nhds H (g := 0) <|
      Filter.mem_of_superset
        ((isOpen_interior.preimage (continuous_add_const a)).mem_nhds (by simpa using ha)) hW_sub
  have hH_univ : (H : Set ℝ) = univ :=
    IsClopen.eq_univ ⟨H.isClosed_of_isOpen hH_open, hH_open⟩ ⟨0, H.zero_mem⟩
  rintro _ ⟨t, rfl⟩
  exact Set.eq_univ_iff_forall.mp hH_univ (Multiplicative.toAdd t)

private lemma measure_compl_orbit_eq_zero_of_equidistribution
    {G : Type*} [TopologicalSpace G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [Group G] [IsTopologicalGroup G]
    {Γ L : Subgroup G} [IsClosed (Γ : Set G)] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    {k : ℕ} {φ : Fin k → (Multiplicative ℝ →* G)} {x : G ⧸ Γ}
    (hcl : closure (MulAction.orbit
      (Subgroup.closure (⋃ i : Fin k, ((φ i).range : Set G))) x) = MulAction.orbit L x)
    {ν : Measure (G ⧸ Γ)} (hprob : IsProbabilityMeasure ν)
    (hequid : ∀ ψ : BoundedContinuousFunction (G ⧸ Γ) ℝ,
      Tendsto (fun T : ℝ ↦ T⁻¹ ^ k *
        ∫ t in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (0 : ℝ) T),
          ψ ((List.ofFn fun i : Fin k ↦ φ i (Multiplicative.ofAdd (t i))).prod • x))
        atTop (𝓝 (∫ y, ψ y ∂ν))) :
    ν (MulAction.orbit L x)ᶜ = 0 := by
  have _ : T2Space (G ⧸ Γ) := QuotientGroup.instT2Space
  have _ : LocallyCompactSpace (G ⧸ Γ) := QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
  have _ : SecondCountableTopology (G ⧸ Γ) :=
    QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology
  have _ : TopologicalSpace.MetrizableSpace (G ⧸ Γ) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  let U : Subgroup G := Subgroup.closure (⋃ i : Fin k, ((φ i).range : Set G))
  let F : Set (G ⧸ Γ) := MulAction.orbit L x
  have hF_cl : IsClosed F := by
    change IsClosed (MulAction.orbit L x); rw [← hcl]; exact isClosed_closure
  have hF_ne : F.Nonempty := ⟨x, 1, one_smul _ _⟩
  let m : MetricSpace (G ⧸ Γ) := TopologicalSpace.metrizableSpaceMetric (G ⧸ Γ)
  let ψ : BoundedContinuousFunction (G ⧸ Γ) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun y ↦ min 1 (@Metric.infDist _ m.toPseudoMetricSpace y F),
        continuous_const.min (@Metric.continuous_infDist_pt _ m.toPseudoMetricSpace F)⟩ 1
      fun y₁ y₂ ↦ by
        rw [Real.dist_eq]
        change |min 1 (@Metric.infDist _ m.toPseudoMetricSpace y₁ F) -
          min 1 (@Metric.infDist _ m.toPseudoMetricSpace y₂ F)| ≤ 1
        have h1 : 0 ≤ min 1 (@Metric.infDist _ m.toPseudoMetricSpace y₁ F) :=
          le_min zero_le_one (@Metric.infDist_nonneg _ m.toPseudoMetricSpace _ _)
        have h2 : 0 ≤ min 1 (@Metric.infDist _ m.toPseudoMetricSpace y₂ F) :=
          le_min zero_le_one (@Metric.infDist_nonneg _ m.toPseudoMetricSpace _ _)
        have h3 : min 1 (@Metric.infDist _ m.toPseudoMetricSpace y₁ F) ≤ 1 := min_le_left _ _
        have h4 : min 1 (@Metric.infDist _ m.toPseudoMetricSpace y₂ F) ≤ 1 := min_le_left _ _
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hprod_mem : ∀ t : Fin k → ℝ,
      (List.ofFn fun i : Fin k ↦ φ i (Multiplicative.ofAdd (t i))).prod ∈ U := fun t ↦ by
    refine U.list_prod_mem fun g hg ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact Subgroup.subset_closure (mem_iUnion.mpr ⟨i, ⟨Multiplicative.ofAdd (t i), rfl⟩⟩)
  have hψ_zero_traj : ∀ t : Fin k → ℝ,
      ψ ((List.ofFn fun i : Fin k ↦ φ i (Multiplicative.ofAdd (t i))).prod • x) = 0 := fun t ↦ by
    have hmemF : (List.ofFn fun i : Fin k ↦ φ i (Multiplicative.ofAdd (t i))).prod • x ∈ F := by
      change _ ∈ MulAction.orbit L x
      rw [← hcl]
      exact subset_closure ⟨⟨_, hprod_mem t⟩, rfl⟩
    change min 1 (@Metric.infDist _ m.toPseudoMetricSpace _ F) = 0
    rw [@Metric.infDist_zero_of_mem _ m.toPseudoMetricSpace _ _ hmemF, min_eq_right zero_le_one]
  have hint_zero : ∫ y, ψ y ∂ν = 0 := by
    have h0 : Tendsto (fun T : ℝ ↦ T⁻¹ ^ k *
        ∫ t in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (0 : ℝ) T),
          ψ ((List.ofFn fun i : Fin k ↦ φ i (Multiplicative.ofAdd (t i))).prod • x))
        atTop (𝓝 0) := by
      simp only [hψ_zero_traj, integral_zero, mul_zero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hequid ψ) h0
  have hψ_ae : (ψ : G ⧸ Γ → ℝ) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun y ↦
        le_min zero_le_one (@Metric.infDist_nonneg _ m.toPseudoMetricSpace _ _))
      (ψ.integrable ν)).mp hint_zero
  have hsub : Fᶜ ⊆ {y : G ⧸ Γ | ψ y ≠ 0} := fun y hy ↦ by
    have hpos : 0 < @Metric.infDist _ m.toPseudoMetricSpace y F :=
      (@IsClosed.notMem_iff_infDist_pos _ m.toPseudoMetricSpace _ _ hF_cl hF_ne).mp hy
    exact (lt_min zero_lt_one hpos).ne'
  exact measure_mono_null hsub hψ_ae

/-- **Ratner's Topological Orbit-Closure Theorem** (Ratner 1991, *Raghunathan's topological
conjecture and distributions of unipotent flows*, Duke Math. J. 63, 235–280, Theorem A), deduced
from `PaperLib.Dynamics.shah_unipotentProductEquidistribution`. Let `G` be a connected
finite-dimensional real Lie group, `Γ ≤ G` a finite-covolume measure lattice with respect to a
regular Haar measure `μ`, and `U ≤ G` a subgroup generated by continuous $\mathrm{Ad}$-unipotent
one-parameter subgroups. Then for every `x : G ⧸ Γ`, the orbit closure
`closure (MulAction.orbit U x)` equals `MulAction.orbit L x` for a closed connected subgroup
`L ≥ U` admitting an `L`-invariant Borel probability measure `ν` with `ν (L • x)ᶜ = 0` (whence
`ν.support = L • x` by
`PaperLib.Dynamics.support_eq_orbit_of_smulInvariantMeasure_of_compl_eq_zero`). -/
@[megatheorem_corollary]
theorem ratner_orbitClosure.{uE, uH, uG}
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type uG} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [ConnectedSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {Γ : Subgroup G} (hΓ : Γ.IsMeasureLattice μ)
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    {U : Subgroup G} (hU : IsAdUnipotentOneParamGenerated I U)
    (x : G ⧸ Γ) :
    ∃ (L : Subgroup G) (ν : Measure (G ⧸ Γ)),
      U ≤ L ∧ IsClosed (L : Set G) ∧ IsConnected (L : Set G) ∧
      closure (MulAction.orbit U x) = MulAction.orbit L x ∧
      IsProbabilityMeasure ν ∧ SMulInvariantMeasure L (G ⧸ Γ) ν ∧
      ν (MulAction.orbit L x)ᶜ = 0 := by
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  have _ : Countable Γ := hΓ.countable
  have _ : IsClosed (Γ : Set G) := hΓ.isClosed
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let P : Subgroup G → Prop := fun L ↦
    ∃ (k : ℕ) (φ : Fin k → (Multiplicative ℝ →* G)),
      (∀ i, Continuous (φ i)) ∧ (∀ i (t : Multiplicative ℝ), IsAdUnipotent I (φ i t)) ∧
      (∀ i, (φ i).range ≤ U) ∧ IsClosed (L : Set G) ∧ IsConnected (L : Set G) ∧
      closure (MulAction.orbit
        (Subgroup.closure (⋃ i : Fin k, ((φ i).range : Set G))) x) =
        MulAction.orbit L x ∧
      ∃ ν : Measure (G ⧸ Γ), IsProbabilityMeasure ν ∧ SMulInvariantMeasure L (G ⧸ Γ) ν ∧
        ν (MulAction.orbit L x)ᶜ = 0
  have hP_ne : ∃ L : Subgroup G, P L := by
    obtain ⟨L, ν, hL_cl, hL_conn, hcl, hprob, hinv, _, hequid⟩ :=
      shah_unipotentProductEquidistribution (I := I) hΓ (k := 0) Fin.elim0
        (fun i ↦ i.elim0) (fun i ↦ i.elim0) x
    exact ⟨L, 0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      hL_cl, hL_conn, hcl, ν, hprob, hinv,
      measure_compl_orbit_eq_zero_of_equidistribution hcl hprob hequid⟩
  obtain ⟨L₀, hPL₀, hmax⟩ := exists_maximalFor_of_wellFoundedGT P
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I)) hP_ne
  obtain ⟨k₀, φ₀, hφ₀_cont, hφ₀_unip, hφ₀_le, hL₀_cl, hL₀_conn, hcl₀,
    ν₀, hprob₀, hinv₀, hcompl₀⟩ := hPL₀
  have hU_le : U ≤ L₀ := by
    rw [isAdUnipotentOneParamGenerated_iff] at hU
    rw [hU]
    refine (Subgroup.closure_le L₀).mpr ?_
    rintro u ⟨ψ, hψ_cont, hψ_unip, hψ_le, hu_mem⟩
    let φ₁ : Fin (k₀ + 1) → (Multiplicative ℝ →* G) := Fin.snoc φ₀ ψ
    have hφ₁_cont : ∀ i, Continuous (φ₁ i) :=
      Fin.lastCases (by simpa [φ₁] using hψ_cont) (fun j ↦ by simpa [φ₁] using hφ₀_cont j)
    have hφ₁_unip : ∀ i (t : Multiplicative ℝ), IsAdUnipotent I (φ₁ i t) :=
      fun i t ↦ Fin.lastCases (by simpa [φ₁] using hψ_unip t)
        (fun j ↦ by simpa [φ₁] using hφ₀_unip j t) i
    have hφ₁_le : ∀ i, (φ₁ i).range ≤ U :=
      Fin.lastCases (by simpa [φ₁] using hψ_le) (fun j ↦ by simpa [φ₁] using hφ₀_le j)
    obtain ⟨L₁, ν₁, hL₁_cl, hL₁_conn, hcl₁, hprob₁, hinv₁, _, hequid₁⟩ :=
      shah_unipotentProductEquidistribution (I := I) hΓ φ₁ hφ₁_cont hφ₁_unip x
    have hPL₁ : P L₁ := ⟨k₀ + 1, φ₁, hφ₁_cont, hφ₁_unip, hφ₁_le, hL₁_cl, hL₁_conn, hcl₁,
      ν₁, hprob₁, hinv₁, measure_compl_orbit_eq_zero_of_equidistribution hcl₁ hprob₁ hequid₁⟩
    have hU₀_le_U₁ : Subgroup.closure (⋃ i : Fin k₀, ((φ₀ i).range : Set G)) ≤
        Subgroup.closure (⋃ i : Fin (k₀ + 1), ((φ₁ i).range : Set G)) := by
      refine Subgroup.closure_mono ?_
      rintro g hg
      obtain ⟨_, ⟨i, rfl⟩, hgi⟩ := hg
      refine mem_iUnion.mpr ⟨i.castSucc, ?_⟩
      simpa [φ₁] using hgi
    have horb_sub : MulAction.orbit L₀ x ⊆ MulAction.orbit L₁ x := by
      rw [← hcl₀, ← hcl₁]
      exact closure_mono fun y ⟨⟨g, hg⟩, hy⟩ ↦ ⟨⟨g, hU₀_le_U₁ hg⟩, hy⟩
    have hL₀_le_L₁ : L₀ ≤ L₁ :=
      le_of_orbit_subset_of_isConnected_isClosed hL₀_cl hL₀_conn hL₁_cl horb_sub
    have hlie_le : TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) L₁ ≤
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) L₀ :=
      hmax hPL₁ (TauCeti.Lie.lieSubalgebraOfSubgroup_mono hL₀_le_L₁)
    have hL₁_le_L₀ : L₁ ≤ L₀ :=
      TauCeti.Lie.le_of_lieSubalgebraOfSubgroup_le hL₁_cl hL₁_conn.isPreconnected hL₀_cl hlie_le
    have hψ_orb_sub : MulAction.orbit ψ.range x ⊆ MulAction.orbit L₁ x := by
      rw [← hcl₁]
      intro y ⟨⟨g, hg⟩, hy⟩
      refine subset_closure ⟨⟨g, Subgroup.subset_closure (mem_iUnion.mpr ⟨Fin.last k₀, ?_⟩)⟩, hy⟩
      simpa [φ₁] using hg
    have hψ_le_L₁ : ψ.range ≤ L₁ :=
      range_le_of_orbit_subset_of_isClosed hL₁_cl hψ_cont hψ_orb_sub
    exact hL₁_le_L₀ (hψ_le_L₁ hu_mem)
  have hU₀_le_U : Subgroup.closure (⋃ i : Fin k₀, ((φ₀ i).range : Set G)) ≤ U :=
    (Subgroup.closure_le U).mpr fun g hg ↦ by
      obtain ⟨_, ⟨i, rfl⟩, hgi⟩ := hg
      exact hφ₀_le i hgi
  have hcl_U : closure (MulAction.orbit U x) = MulAction.orbit L₀ x := by
    refine Subset.antisymm ?_ ?_
    · have horb_L₀_cl : IsClosed (MulAction.orbit L₀ x) := hcl₀ ▸ isClosed_closure
      exact closure_minimal (fun y ⟨⟨g, hg⟩, hy⟩ ↦ ⟨⟨g, hU_le hg⟩, hy⟩) horb_L₀_cl
    · rw [← hcl₀]
      exact closure_mono fun y ⟨⟨g, hg⟩, hy⟩ ↦ ⟨⟨g, hU₀_le_U hg⟩, hy⟩
  exact ⟨L₀, ν₀, hU_le, hL₀_cl, hL₀_conn, hcl_U, hprob₀, hinv₀, hcompl₀⟩

/-! ### 2. Under standard Lean axioms, structural helpers for homogeneous orbit pushforwards,
pullbacks, and orbit support -/

/-- If a Borel probability measure `ν` on a homogeneous quotient `G ⧸ Γ` of a second-countable
topological group `G` is left-invariant under a subgroup `L ≤ G` and gives zero measure to the
complement of a closed `L`-orbit `L • x`, then `ν.support = MulAction.orbit L x`. -/
theorem support_eq_orbit_of_smulInvariantMeasure_of_compl_eq_zero
    {G : Type*} [TopologicalSpace G] [SecondCountableTopology G] [Group G] [IsTopologicalGroup G]
    {Γ L : Subgroup G} [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    {x : G ⧸ Γ} (horb_closed : IsClosed (MulAction.orbit L x))
    {ν : Measure (G ⧸ Γ)} (hprob : IsProbabilityMeasure ν)
    (hinv : SMulInvariantMeasure L (G ⧸ Γ) ν)
    (hcompl : ν (MulAction.orbit L x)ᶜ = 0) :
    ν.support = MulAction.orbit L x := by
  refine Subset.antisymm ?_ ?_
  · intro y hy
    by_contra hnot
    exact ((Measure.mem_support_iff_forall y).mp hy _
      (horb_closed.isOpen_compl.mem_nhds hnot)).ne' hcompl
  · rintro y ⟨l₀, rfl⟩
    by_contra hnot
    simp only [Measure.mem_support_iff_forall, not_forall, not_lt, nonpos_iff_eq_zero] at hnot
    obtain ⟨s, hs_nhds, hs0⟩ := hnot
    obtain ⟨W, hWs, hW_open, hyW⟩ := mem_nhds_iff.mp hs_nhds
    have hW0 : ν W = 0 := le_antisymm (le_trans (measure_mono hWs) hs0.le) bot_le
    have : SecondCountableTopology L := Topology.IsInducing.subtypeVal.secondCountableTopology
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense L
    have hcov : MulAction.orbit L x ⊆ ⋃ d ∈ D, (fun z : G ⧸ Γ ↦ d⁻¹ • z) ⁻¹' W := by
      rintro z ⟨l₁, rfl⟩
      let V : Set L := {l : L | l⁻¹ • (l₁ • x) ∈ W}
      have hV_open : IsOpen V := hW_open.preimage
        ((continuous_subtype_val.inv.smul continuous_const :
          Continuous fun l : L ↦ l⁻¹ • (l₁ • x)))
      have haV : l₁ * l₀⁻¹ ∈ V := by
        change (l₁ * l₀⁻¹)⁻¹ • (l₁ • x) ∈ W
        rw [mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]
        exact hyW
      obtain ⟨d, hdV, hdD⟩ := hD_dense.inter_open_nonempty V hV_open ⟨l₁ * l₀⁻¹, haV⟩
      exact mem_iUnion₂.mpr ⟨d, hdD, hdV⟩
    have horb0 : ν (MulAction.orbit L x) = 0 :=
      measure_mono_null hcov <| (measure_biUnion_null_iff hD_count).mpr fun d _ ↦ by
        have := hinv.measure_preimage_smul d⁻¹ hW_open.measurableSet
        rwa [hW0] at this
    have hadd := measure_add_measure_compl horb_closed.measurableSet (μ := ν)
    rw [horb0, hcompl, add_zero, hprob.measure_univ] at hadd
    exact zero_ne_one hadd

private lemma orbit_top_quotient_eq_univ {G : Type*} [Group G] (Γ : Subgroup G) (x : G ⧸ Γ) :
    MulAction.orbit (⊤ : Subgroup G) x = univ := ext fun y ↦ by
  simp only [MulAction.mem_orbit_iff, mem_univ, iff_true]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨⟨h * g⁻¹, Subgroup.mem_top _⟩,
    by change QuotientGroup.mk (h * g⁻¹ * g) = QuotientGroup.mk h; rw [inv_mul_cancel_right]⟩

private lemma smulInvariantMeasure_map_homogeneousOrbitMap
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L Γ : Subgroup G} {g : G} [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    {μL : @Measure (L ⧸ orbitStabilizerSubgroup L Γ g)
      (borel (L ⧸ orbitStabilizerSubgroup L Γ g))}
    (hμL_inv : @SMulInvariantMeasure L (L ⧸ orbitStabilizerSubgroup L Γ g) _ (borel _) μL) :
    SMulInvariantMeasure L (G ⧸ Γ)
      (@Measure.map _ _ (borel _) _ (homogeneousOrbitMap L Γ g) μL) := by
  let _ : MeasurableSpace (L ⧸ orbitStabilizerSubgroup L Γ g) := borel _
  have : BorelSpace (L ⧸ orbitStabilizerSubgroup L Γ g) := ⟨rfl⟩
  have hf_meas : Measurable (homogeneousOrbitMap L Γ g) :=
    (continuous_homogeneousOrbitMap L Γ g).measurable
  refine ⟨fun l s hs ↦ ?_⟩
  have hls : MeasurableSet ((l • · : G ⧸ Γ → G ⧸ Γ) ⁻¹' s) :=
    hs.preimage (continuous_const_smul l).measurable
  rw [Measure.map_apply hf_meas hls, Measure.map_apply hf_meas hs]
  have hpre : homogeneousOrbitMap L Γ g ⁻¹' ((l • ·) ⁻¹' s) =
      (l • ·) ⁻¹' (homogeneousOrbitMap L Γ g ⁻¹' s) := ext fun y ↦ by
    simp only [mem_preimage, homogeneousOrbitMap_smul]
  rw [hpre]
  exact hμL_inv.measure_preimage_smul l (hs.preimage hf_meas)

private lemma isHomogeneousProbabilityMeasure_of_closed_orbit_smulInvariant
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {Γ L : Subgroup G} {g : G} [T2Space (G ⧸ Γ)]
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (hL_closed : IsClosed (L : Set G))
    (horb_closed : IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)))
    {ν : Measure (G ⧸ Γ)} (hprob : IsProbabilityMeasure ν)
    (hinvL : SMulInvariantMeasure L (G ⧸ Γ) ν)
    (hcompl0 : ν (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ))ᶜ = 0) :
    IsHomogeneousProbabilityMeasure Γ ν := by
  have : LocallyCompactSpace (G ⧸ Γ) := QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
  have : LocallyCompactSpace L := hL_closed.locallyCompactSpace
  have : SecondCountableTopology L := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SigmaCompactSpace L := sigmaCompactSpace_of_locallyCompact_secondCountable
  let Q := L ⧸ orbitStabilizerSubgroup L Γ g
  let O := MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)
  let e : Q ≃ₜ O := homogeneousOrbitHomeomorphOfIsClosed horb_closed
  let _ : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  have hval_ce : IsClosedEmbedding (Subtype.val : O → G ⧸ Γ) :=
    horb_closed.isClosedEmbedding_subtypeVal
  have hval_me : MeasurableEmbedding (Subtype.val : O → G ⧸ Γ) := hval_ce.measurableEmbedding
  let νO : Measure O := Measure.comap Subtype.val ν
  let μL : Measure Q := Measure.map e.symm νO
  have hμL_apply : ∀ {A : Set Q}, MeasurableSet A →
      μL A = ν ((Subtype.val : O → G ⧸ Γ) '' (e.symm ⁻¹' A)) := fun {A} hA ↦ by
    rw [Measure.map_apply e.symm.continuous.measurable hA,
      Measure.comap_apply Subtype.val hval_me.injective
        (fun _ hs ↦ hval_me.measurableSet_image.mpr hs) _
        (hA.preimage e.symm.continuous.measurable)]
  have hμL_prob : IsProbabilityMeasure μL := ⟨by
    rw [hμL_apply MeasurableSet.univ, preimage_univ, image_univ, Subtype.range_val]
    have hadd := measure_add_measure_compl horb_closed.measurableSet (μ := ν)
    rwa [hcompl0, add_zero, hprob.measure_univ] at hadd⟩
  have he_symm_smul : ∀ (l : L) (z : O), e.symm (l • z) = l • e.symm z := fun l z ↦
    e.injective <| by
      rw [Homeomorph.apply_symm_apply,
        show e (l • e.symm z) = l • e (e.symm z) from
          homogeneousOrbitHomeomorphOfIsClosed_smul horb_closed l (e.symm z),
        Homeomorph.apply_symm_apply]
  have hμL_inv : SMulInvariantMeasure L Q μL := ⟨fun l A hA ↦ by
    rw [hμL_apply (hA.preimage (continuous_const_smul l).measurable), hμL_apply hA]
    have hset : (Subtype.val : O → G ⧸ Γ) '' (e.symm ⁻¹' ((l • ·) ⁻¹' A)) =
        (l • · : G ⧸ Γ → G ⧸ Γ) ⁻¹' ((Subtype.val : O → G ⧸ Γ) '' (e.symm ⁻¹' A)) := ext fun x ↦ by
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨l • z, ?_, rfl⟩
        simpa only [mem_preimage, he_symm_smul] using hz
      · rintro ⟨w, hw, hwx⟩
        have hwx' : (w : G ⧸ Γ) = l • x := hwx
        have hxO : x ∈ (O : Set (G ⧸ Γ)) := by
          obtain ⟨l', hl'⟩ := w.2
          have hl'' : l' • (QuotientGroup.mk g : G ⧸ Γ) = (w : G ⧸ Γ) := hl'
          refine ⟨l⁻¹ * l', ?_⟩
          change (l⁻¹ * l' : L) • (QuotientGroup.mk g : G ⧸ Γ) = x
          rw [mul_smul, hl'', hwx', inv_smul_smul]
        refine ⟨⟨x, hxO⟩, ?_, rfl⟩
        have hlw : l • (⟨x, hxO⟩ : O) = w := Subtype.ext hwx'.symm
        simpa only [mem_preimage, ← he_symm_smul, hlw] using hw
    rw [hset]
    exact hinvL.measure_preimage_smul l
      (hval_me.measurableSet_image.mpr (hA.preimage e.symm.continuous.measurable))⟩
  have hmap : Measure.map (homogeneousOrbitMap L Γ g) μL = ν := Measure.ext fun B hB ↦ by
    have hf_meas : Measurable (homogeneousOrbitMap L Γ g) :=
      (continuous_homogeneousOrbitMap L Γ g).measurable
    rw [Measure.map_apply hf_meas hB, hμL_apply (hB.preimage hf_meas)]
    have himg : (Subtype.val : O → G ⧸ Γ) '' (e.symm ⁻¹' (homogeneousOrbitMap L Γ g ⁻¹' B)) =
        B ∩ (O : Set (G ⧸ Γ)) := ext fun x ↦ by
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz' : homogeneousOrbitMap L Γ g (e.symm z) ∈ B := hz
        rw [← coe_homogeneousOrbitHomeomorphOfIsClosed_apply horb_closed,
          Homeomorph.apply_symm_apply] at hz'
        exact ⟨hz', z.2⟩
      · rintro ⟨hxB, hxO⟩
        refine ⟨⟨x, hxO⟩, ?_, rfl⟩
        change homogeneousOrbitMap L Γ g (e.symm ⟨x, hxO⟩) ∈ B
        rw [← coe_homogeneousOrbitHomeomorphOfIsClosed_apply horb_closed,
          Homeomorph.apply_symm_apply]
        exact hxB
    rw [himg]
    have hdiff0 : ν (B \ (O : Set (G ⧸ Γ))) = 0 :=
      measure_mono_null (fun _ h ↦ h.2) hcompl0
    have hsplit : ν (B ∩ (O : Set (G ⧸ Γ))) + ν (B \ (O : Set (G ⧸ Γ))) = ν B :=
      measure_inter_add_sdiff B horb_closed.measurableSet
    rwa [hdiff0, add_zero] at hsplit
  exact (isHomogeneousProbabilityMeasure_iff Γ ν).mpr
    ⟨hprob, L, g, hL_closed, horb_closed, μL, hμL_prob, hμL_inv, hmap⟩

/-! ### 3. Standard corollaries of Ratner's measure classification and orbit-closure theorems -/

section RatnerCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [ConnectedSpace G]

/-- Every `U`-ergodic Borel probability measure `ν` on `G ⧸ Γ` for an `Ad`-unipotent-generated
subgroup `U ≤ G` is left-invariant under a closed subgroup `L ≥ U` whose closed orbit `L • gΓ`
equals `ν.support`. -/
@[megatheorem_corollary]
theorem smulInvariantMeasure_and_support_eq_orbit_of_ergodic_adUnipotent
    (Γ : Subgroup G) [DiscreteTopology Γ]
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (U : Subgroup G) (hU : IsAdUnipotentGenerated I U)
    (ν : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν] [ErgodicSMul U (G ⧸ Γ) ν] :
    ∃ (L : Subgroup G) (g : G),
      U ≤ L ∧ IsClosed (L : Set G) ∧
      IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) ∧
      SMulInvariantMeasure L (G ⧸ Γ) ν ∧
      ν.support = MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨L, g, hUL, hL_closed, horb_closed, μL, _, hμL_inv, hmap, hsupp⟩ :=
    ratner_measureClassification Γ U hU ν
  exact ⟨L, g, hUL, hL_closed, horb_closed,
    hmap ▸ smulInvariantMeasure_map_homogeneousOrbitMap hμL_inv, hsupp⟩

/-- **Standard corollaries of Ratner's measure classification and orbit-closure theorems**:
1. Every `U`-ergodic Borel probability measure on `G ⧸ Γ` (`U` $\mathrm{Ad}$-unipotent-generated)
   is a homogeneous probability measure, yielding `IsRatnerMeasureRigid Γ U` for every discrete
   subgroup `Γ` (in particular every measure lattice).
2. **Automatic $G$-invariance criterion**: if no proper closed subgroup `L ≥ U` admits a closed
   orbit `L • gΓ` carrying an `L`-invariant Borel probability measure on
   `L ⧸ orbitStabilizerSubgroup L Γ g`, then every `U`-ergodic Borel probability measure on
   `G ⧸ Γ` is `G`-invariant.
3. For any finite-covolume measure lattice `Γ` and any `U` generated by continuous
   $\mathrm{Ad}$-unipotent one-parameter subgroups:
   - `IsRatnerOrbitClosureRigid Γ U` holds;
   - the orbit-closure measure is a genuine `IsHomogeneousProbabilityMeasure Γ ν`;
   - when `Γ` is cocompact, `L • gΓ` is compact and `orbitStabilizerSubgroup L Γ g` is a
     cocompact lattice in `L`;
   - **Maximal-subgroup dichotomy (Oppenheim mechanism)**: if every closed connected `L ≥ U`
     equals `U` or `⊤`, then either `U • x` is closed carrying a full-support `U`-invariant
     probability measure or `closure (U • x) = univ`;
   - **Orbit density criterion**: if no proper closed connected `L ≥ U` has a closed orbit
     `L • x` carrying a full-support `L`-invariant probability measure, then `Dense (U • x)`. -/
@[megatheorem_corollary]
theorem ratner_measure_and_orbitClosure_corollaries :
    -- (1) Measure rigidity: homogeneity, IsRatnerMeasureRigid (discrete & measure-lattice),
    --     and automatic G-invariance
    ((∀ (Γ : Subgroup G) [DiscreteTopology Γ]
        [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
        (U : Subgroup G), IsAdUnipotentGenerated I U →
        (∀ (ν : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν] [ErgodicSMul U (G ⧸ Γ) ν],
          IsHomogeneousProbabilityMeasure Γ ν) ∧
        IsRatnerMeasureRigid Γ U ∧
        ((∀ (L : Subgroup G) (g : G), U ≤ L → L ≠ ⊤ → IsClosed (L : Set G) →
            IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) →
            ¬ ∃ (μL : @Measure (L ⧸ orbitStabilizerSubgroup L Γ g)
                (borel (L ⧸ orbitStabilizerSubgroup L Γ g))),
              @IsProbabilityMeasure _ (borel _) μL ∧
              @SMulInvariantMeasure L (L ⧸ orbitStabilizerSubgroup L Γ g) _ (borel _) μL) →
          ∀ (ν : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν] [ErgodicSMul U (G ⧸ Γ) ν],
            SMulInvariantMeasure G (G ⧸ Γ) ν)) ∧
      (∀ [MeasurableSpace G] {μ : Measure G} {Γ : Subgroup G}, Γ.IsMeasureLattice μ →
        ∀ [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
          (U : Subgroup G), IsAdUnipotentGenerated I U →
          IsRatnerMeasureRigid Γ U)) ∧
    -- (2) Orbit-closure rigidity on finite-covolume quotients: IsRatnerOrbitClosureRigid,
    --     homogeneous-measure upgrade, cocompact stabilizer descent, maximal dichotomy & density
    (∀ [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
      {Γ : Subgroup G}, Γ.IsMeasureLattice μ →
      ∀ [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
        {U : Subgroup G}, IsAdUnipotentOneParamGenerated I U →
      IsRatnerOrbitClosureRigid Γ U ∧
      (∀ x : G ⧸ Γ, ∃ (L : Subgroup G) (ν : Measure (G ⧸ Γ)),
        U ≤ L ∧ IsClosed (L : Set G) ∧ IsConnected (L : Set G) ∧
        closure (MulAction.orbit U x) = MulAction.orbit L x ∧
        IsHomogeneousProbabilityMeasure Γ ν ∧ SMulInvariantMeasure L (G ⧸ Γ) ν ∧
        ν (MulAction.orbit L x)ᶜ = 0 ∧ ν.support = MulAction.orbit L x) ∧
      (Γ.IsCocompactLattice → ∀ g : G, ∃ (L : Subgroup G) (ν : Measure (G ⧸ Γ)),
        U ≤ L ∧ IsClosed (L : Set G) ∧ IsConnected (L : Set G) ∧
        closure (MulAction.orbit U (QuotientGroup.mk g : G ⧸ Γ)) =
          MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ) ∧
        IsCompact (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) ∧
        (orbitStabilizerSubgroup L Γ g).IsCocompactLattice ∧
        IsProbabilityMeasure ν ∧ SMulInvariantMeasure L (G ⧸ Γ) ν ∧
        ν (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ))ᶜ = 0 ∧
        ν.support = MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) ∧
      ((∀ L : Subgroup G, U ≤ L → IsClosed (L : Set G) → IsConnected (L : Set G) →
          L = U ∨ L = ⊤) →
        ∀ x : G ⧸ Γ,
          (IsClosed (MulAction.orbit U x) ∧
            ∃ ν : Measure (G ⧸ Γ), IsProbabilityMeasure ν ∧ SMulInvariantMeasure U (G ⧸ Γ) ν ∧
              ν (MulAction.orbit U x)ᶜ = 0 ∧ ν.support = MulAction.orbit U x) ∨
          closure (MulAction.orbit U x) = univ) ∧
      (∀ {x : G ⧸ Γ},
        (∀ L : Subgroup G, U ≤ L → IsClosed (L : Set G) → IsConnected (L : Set G) → L ≠ ⊤ →
          ¬ ∃ ν : Measure (G ⧸ Γ), IsProbabilityMeasure ν ∧ SMulInvariantMeasure L (G ⧸ Γ) ν ∧
            ν (MulAction.orbit L x)ᶜ = 0 ∧ ν.support = MulAction.orbit L x) →
        Dense (MulAction.orbit U x))) := by
  have hhom : ∀ (Γ : Subgroup G) [DiscreteTopology Γ]
      [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
      (U : Subgroup G), IsAdUnipotentGenerated I U →
      ∀ (ν : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν] [ErgodicSMul U (G ⧸ Γ) ν],
        IsHomogeneousProbabilityMeasure Γ ν := by
    intro Γ _ _ _ U hU ν _ _
    obtain ⟨L, g, _, hL_closed, horb_closed, μL, hμL_prob, hμL_inv, hmap, _⟩ :=
      ratner_measureClassification Γ U hU ν
    exact (isHomogeneousProbabilityMeasure_iff Γ ν).mpr
      ⟨‹IsProbabilityMeasure ν›, L, g, hL_closed, horb_closed, μL, hμL_prob, hμL_inv, hmap⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro Γ _ _ _ U hU
    refine ⟨fun ν _ _ ↦ hhom Γ U hU ν,
      (isRatnerMeasureRigid_iff Γ U).mpr fun ν _ _ ↦ hhom Γ U hU ν, ?_⟩
    intro hno ν _ _
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    obtain ⟨L, g, hUL, hL_closed, horb_closed, μL, hμL_prob, hμL_inv, hmap, _⟩ :=
      ratner_measureClassification Γ U hU ν
    have hLtop : L = ⊤ := by_contra fun hne ↦
      hno L g hUL hne hL_closed horb_closed ⟨μL, hμL_prob, hμL_inv⟩
    have hinvL : SMulInvariantMeasure L (G ⧸ Γ) ν :=
      hmap ▸ smulInvariantMeasure_map_homogeneousOrbitMap hμL_inv
    exact ⟨fun x s hs ↦ hinvL.measure_preimage_smul ⟨x, hLtop ▸ Subgroup.mem_top x⟩ hs⟩
  · intro _ μ Γ hΓ _ _ U hU
    have : DiscreteTopology Γ := hΓ.discreteTopology
    exact (isRatnerMeasureRigid_iff Γ U).mpr fun ν _ _ ↦ hhom Γ U hU ν
  · intro _ _ μ _ _ Γ hΓ _ _ U hU
    refine ⟨(isRatnerOrbitClosureRigid_iff Γ U).mpr fun x ↦ ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨L, ν, hUL, hL_closed, hL_conn, hcl, hprob, hinvL, hcompl0⟩ :=
        ratner_orbitClosure hΓ hU x
      exact ⟨L, ν, hUL, hL_closed, hL_conn, hcl, hprob, hinvL, hcompl0⟩
    · intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨L, ν, hUL, hL_closed, hL_conn, hcl, hprob, hinvL, hcompl0⟩ :=
        ratner_orbitClosure hΓ hU (QuotientGroup.mk g)
      have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
      have : IsClosed (Γ : Set G) := hΓ.isClosed
      have : T2Space (G ⧸ Γ) := QuotientGroup.instT2Space
      have : LocallyCompactSpace H := I.locallyCompactSpace
      have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
      have horb_closed : IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) :=
        hcl ▸ isClosed_closure
      have hsupp : ν.support = MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ) :=
        support_eq_orbit_of_smulInvariantMeasure_of_compl_eq_zero horb_closed hprob hinvL hcompl0
      exact ⟨L, ν, hUL, hL_closed, hL_conn, hcl,
        isHomogeneousProbabilityMeasure_of_closed_orbit_smulInvariant
          hL_closed horb_closed hprob hinvL hcompl0,
        hinvL, hcompl0, hsupp⟩
    · intro hΓc g
      obtain ⟨L, ν, hUL, hL_closed, hL_conn, hcl, hprob, hinvL, hcompl0⟩ :=
        ratner_orbitClosure hΓ hU (QuotientGroup.mk g)
      have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
      have : DiscreteTopology Γ := hΓc.discreteTopology
      have : IsClosed (Γ : Set G) := hΓ.isClosed
      have : T2Space (G ⧸ Γ) := QuotientGroup.instT2Space
      have : CompactSpace (G ⧸ Γ) := hΓc.compactSpace_quotient
      have : LocallyCompactSpace H := I.locallyCompactSpace
      have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
      have : LocallyCompactSpace L := hL_closed.locallyCompactSpace
      have : SecondCountableTopology L := Topology.IsInducing.subtypeVal.secondCountableTopology
      have : SigmaCompactSpace L := sigmaCompactSpace_of_locallyCompact_secondCountable
      have horb_closed : IsClosed (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) :=
        hcl ▸ isClosed_closure
      have hsupp : ν.support = MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ) :=
        support_eq_orbit_of_smulInvariantMeasure_of_compl_eq_zero horb_closed hprob hinvL hcompl0
      have hcomp : IsCompact (MulAction.orbit L (QuotientGroup.mk g : G ⧸ Γ)) :=
        horb_closed.isCompact
      have hcocomp : (orbitStabilizerSubgroup L Γ g).IsCocompactLattice :=
        (isCompact_orbit_iff_isCocompactLattice_orbitStabilizerSubgroup L Γ g).mp hcomp
      exact ⟨L, ν, hUL, hL_closed, hL_conn, hcl, hcomp, hcocomp, hprob, hinvL, hcompl0, hsupp⟩
    · intro hmax x
      obtain ⟨L, ν, hUL, hL_closed, hL_conn, hcl, hprob, hinvL, hcompl0⟩ :=
        ratner_orbitClosure hΓ hU x
      have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
      have hsupp : ν.support = MulAction.orbit L x :=
        support_eq_orbit_of_smulInvariantMeasure_of_compl_eq_zero
          (hcl ▸ isClosed_closure) hprob hinvL hcompl0
      rcases hmax L hUL hL_closed hL_conn with rfl | rfl
      · exact Or.inl ⟨hcl ▸ isClosed_closure, ν, hprob, hinvL, hcompl0, hsupp⟩
      · exact Or.inr (hcl.trans (orbit_top_quotient_eq_univ Γ x))
    · intro x hno
      obtain ⟨L, ν, hUL, hL_closed, hL_conn, hcl, hprob, hinvL, hcompl0⟩ :=
        ratner_orbitClosure hΓ hU x
      have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
      have hsupp : ν.support = MulAction.orbit L x :=
        support_eq_orbit_of_smulInvariantMeasure_of_compl_eq_zero
          (hcl ▸ isClosed_closure) hprob hinvL hcompl0
      have hLtop : L = ⊤ := by_contra fun hne ↦
        hno L hUL hL_closed hL_conn hne ⟨ν, hprob, hinvL, hcompl0, hsupp⟩
      rw [dense_iff_closure_eq, hcl, hLtop]
      exact orbit_top_quotient_eq_univ Γ x

end RatnerCorollaries

/-! ### 4. Unconditional circle base cases, joint non-vacuity, and sharpness (standard Lean) -/

section BaseAndSharpness

private lemma support_mulRealUnitQuotientProb_eq_univ :
    QuotientGroup.mulRealUnitQuotientProb.support = univ := by
  refine eq_univ_of_forall fun x ↦ (Measure.mem_support_iff_forall x).mpr fun s hs ↦ ?_
  obtain ⟨t, hts, ht_open, _⟩ := mem_nhds_iff.mp hs
  refine lt_of_lt_of_le ?_ (measure_mono hts)
  rw [QuotientGroup.mulRealUnitQuotientProb_apply ht_open.measurableSet]
  have hopen : IsOpen (Multiplicative.ofAdd ⁻¹' (QuotientGroup.mk ⁻¹' t)) :=
    (ht_open.preimage QuotientGroup.continuous_mk).preimage continuous_id
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  let r : ℝ := Multiplicative.toAdd g
  let n : ℤ := ⌈r⌉ - 1
  have hrn_gt : (0 : ℝ) < r - (n : ℝ) := by
    have hceil_lt := Int.ceil_lt_add_one r
    push_cast [n]
    linarith
  have hrn_le : r - (n : ℝ) ≤ 1 := by
    have hceil := Int.le_ceil r
    push_cast [n]
    linarith
  let y : ℝ := r - (n : ℝ)
  have hy_pre : y ∈ Multiplicative.ofAdd ⁻¹' (QuotientGroup.mk ⁻¹' t) := by
    change QuotientGroup.mk (Multiplicative.ofAdd (r - (n : ℝ))) ∈ t
    have heq : (QuotientGroup.mk (Multiplicative.ofAdd (r - (n : ℝ))) :
        Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup) = QuotientGroup.mk g := by
      rw [QuotientGroup.eq, QuotientGroup.mem_intMulSubgroup_iff]
      refine ⟨n, Multiplicative.toAdd.injective ?_⟩
      change -(r - (n : ℝ)) + r = (n : ℝ)
      ring
    rwa [heq]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen y hy_pre
  let δ : ℝ := min (ε / 2) (y / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hrn_gt)
  have hsub : Ioc (y - δ) y ⊆
      (Multiplicative.ofAdd ⁻¹' (QuotientGroup.mk ⁻¹' t)) ∩ Ioc 0 (0 + 1) := by
    intro z hz
    have hzy : |z - y| < ε := by
      rw [abs_lt]
      constructor <;> linarith [hz.1, hz.2, min_le_left (ε / 2) (y / 2)]
    refine ⟨hball (Metric.mem_ball.mpr hzy), ?_, ?_⟩
    · linarith [hz.1, min_le_right (ε / 2) (y / 2), hrn_gt]
    · rw [zero_add]
      exact hz.2.trans hrn_le
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioc, sub_sub_cancel, ENNReal.ofReal_pos]
  exact hδ

private lemma isMeasureLattice_intMulSubgroup_haar :
    QuotientGroup.intMulSubgroup.IsMeasureLattice
      (Measure.haar : Measure (Multiplicative ℝ)) := by
  let μ : Measure (Multiplicative ℝ) := Measure.haar
  let F : Set (Multiplicative ℝ) := Multiplicative.toAdd ⁻¹' Ioc (0 : ℝ) 1
  have hFD : IsFundamentalDomain QuotientGroup.intMulSubgroup F μ := by
    refine IsFundamentalDomain.mk'
      ((measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1)).preimage
        measurable_id).nullMeasurableSet fun g ↦ ?_
    have hex := existsUnique_add_zsmul_mem_Ioc zero_lt_one (Multiplicative.toAdd g) 0
    let f : ℤ → QuotientGroup.intMulSubgroup := fun n ↦
      ⟨Multiplicative.ofAdd (n : ℝ), QuotientGroup.mem_intMulSubgroup_iff.mpr ⟨n, rfl⟩⟩
    have hf_bij : Function.Bijective f :=
      ⟨fun a b hab ↦ Int.cast_injective (α := ℝ)
          (congrArg Multiplicative.toAdd (congrArg Subtype.val hab)),
       fun y ↦ let ⟨n, hn⟩ := QuotientGroup.mem_intMulSubgroup_iff.mp y.2
         ⟨n, Subtype.ext hn.symm⟩⟩
    refine hf_bij.existsUnique_iff.mpr ?_
    convert hex using 1
    ext n
    change Multiplicative.toAdd (Multiplicative.ofAdd (n : ℝ) * g) ∈ Ioc 0 1 ↔
      Multiplicative.toAdd g + n • (1 : ℝ) ∈ Ioc 0 (0 + 1)
    rw [toAdd_mul, toAdd_ofAdd, zsmul_one, add_comm, zero_add]
  have hcov_pos : 0 < covolume QuotientGroup.intMulSubgroup (Multiplicative ℝ) μ := by
    rw [hFD.covolume_eq_volume]
    refine lt_of_lt_of_le ?_ (measure_mono (fun x hx ↦ Ioo_subset_Ioc_self hx :
      (Multiplicative.toAdd ⁻¹' Ioo (0 : ℝ) 1) ⊆ F))
    exact ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage
      (continuous_id : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ))).measure_pos
      μ ⟨Multiplicative.ofAdd (1 / 2 : ℝ), show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 by norm_num⟩
  have hcov_lt_top : covolume QuotientGroup.intMulSubgroup (Multiplicative ℝ) μ < ⊤ := by
    rw [hFD.covolume_eq_volume]
    refine lt_of_le_of_lt (measure_mono (fun x hx ↦ Ioc_subset_Icc_self hx :
      F ⊆ (Multiplicative.toAdd ⁻¹' Icc (0 : ℝ) 1))) ?_
    let e : Multiplicative ℝ ≃ₜ ℝ :=
      { toFun := Multiplicative.toAdd
        invFun := Multiplicative.ofAdd
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_id
        continuous_invFun := continuous_id }
    exact (e.isCompact_preimage.mpr isCompact_Icc).measure_lt_top
  rw [Subgroup.isMeasureLattice_iff]
  exact ⟨discreteTopology_intMulSubgroup, inferInstance, ⟨F, hFD⟩,
    hcov_pos.ne', hcov_lt_top.ne⟩

/-- **Unconditional circle base case and joint non-vacuity witness for
`PaperLib.Dynamics.ratner_measureClassification`** (standard Lean axioms): on the nontrivial
quotient `Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup`, `U = ⊤` satisfies all standing and
local hypotheses of `ratner_measureClassification` with
`ν = QuotientGroup.mulRealUnitQuotientProb`, and the algebraic pushforward and support conclusions
hold unconditionally. -/
theorem ratner_measureClassification_circle_top :
    let _ : ConnectedSpace (Multiplicative ℝ) := inferInstanceAs (ConnectedSpace ℝ)
    let _ : DiscreteTopology QuotientGroup.intMulSubgroup := discreteTopology_intMulSubgroup
    Nontrivial (Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup) ∧
      (⊤ : Subgroup (Multiplicative ℝ)) ≠ ⊥ ∧
      IsAdUnipotentGenerated 𝓘(ℝ, ℝ) (⊤ : Subgroup (Multiplicative ℝ)) ∧
      IsProbabilityMeasure QuotientGroup.mulRealUnitQuotientProb ∧
      ErgodicSMul (⊤ : Subgroup (Multiplicative ℝ))
        (Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup)
        QuotientGroup.mulRealUnitQuotientProb ∧
      ∃ (L : Subgroup (Multiplicative ℝ)) (g : Multiplicative ℝ),
        (⊤ : Subgroup (Multiplicative ℝ)) ≤ L ∧ IsClosed (L : Set (Multiplicative ℝ)) ∧
        IsClosed (MulAction.orbit L
          (QuotientGroup.mk g : Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup)) ∧
        ∃ (μL : @Measure (L ⧸ orbitStabilizerSubgroup L QuotientGroup.intMulSubgroup g)
            (borel (L ⧸ orbitStabilizerSubgroup L QuotientGroup.intMulSubgroup g))),
          @IsProbabilityMeasure _ (borel _) μL ∧
          @SMulInvariantMeasure L
            (L ⧸ orbitStabilizerSubgroup L QuotientGroup.intMulSubgroup g)
            _ (borel _) μL ∧
          @Measure.map _ _ (borel _) _
            (homogeneousOrbitMap L QuotientGroup.intMulSubgroup g) μL =
            QuotientGroup.mulRealUnitQuotientProb ∧
          QuotientGroup.mulRealUnitQuotientProb.support =
            MulAction.orbit L
              (QuotientGroup.mk g : Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup) := by
  let _ : ConnectedSpace (Multiplicative ℝ) := inferInstanceAs (ConnectedSpace ℝ)
  let _ : DiscreteTopology QuotientGroup.intMulSubgroup := discreteTopology_intMulSubgroup
  have htop_ne : (⊤ : Subgroup (Multiplicative ℝ)) ≠ ⊥ := fun h ↦ by
    have h1 : Multiplicative.ofAdd (1 : ℝ) ∈ (⊥ : Subgroup (Multiplicative ℝ)) :=
      h ▸ Subgroup.mem_top _
    rw [Subgroup.mem_bot] at h1
    have := congrArg Multiplicative.toAdd h1
    norm_num at this
  let Γ := QuotientGroup.intMulSubgroup
  let Q := (⊤ : Subgroup (Multiplicative ℝ)) ⧸
    orbitStabilizerSubgroup (⊤ : Subgroup (Multiplicative ℝ)) Γ 1
  let e : Q ≃ₜ (Multiplicative ℝ ⧸ Γ) :=
    { toFun := homogeneousOrbitMap (⊤ : Subgroup (Multiplicative ℝ)) Γ 1
      invFun := Quotient.lift
        (fun h : Multiplicative ℝ ↦
          QuotientGroup.mk (⟨h, Subgroup.mem_top h⟩ : (⊤ : Subgroup (Multiplicative ℝ))))
        fun _ _ hh ↦ QuotientGroup.eq.mpr <| by
          rw [mem_orbitStabilizerSubgroup_iff]
          simpa using QuotientGroup.leftRel_apply.mp hh
      left_inv := fun q ↦ by
        obtain ⟨⟨h, _⟩, rfl⟩ := QuotientGroup.mk_surjective q
        rw [homogeneousOrbitMap_mk]
        change QuotientGroup.mk (⟨h * 1, Subgroup.mem_top _⟩ :
          (⊤ : Subgroup (Multiplicative ℝ))) = QuotientGroup.mk ⟨h, _⟩
        simp only [mul_one]
      right_inv := fun x ↦ by
        obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
        change homogeneousOrbitMap (⊤ : Subgroup (Multiplicative ℝ)) Γ 1
          (QuotientGroup.mk ⟨h, Subgroup.mem_top h⟩) = QuotientGroup.mk h
        rw [homogeneousOrbitMap_mk]
        exact congrArg QuotientGroup.mk (mul_one h)
      continuous_toFun := continuous_homogeneousOrbitMap (⊤ : Subgroup (Multiplicative ℝ)) Γ 1
      continuous_invFun := (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr <|
        QuotientGroup.continuous_mk.comp (continuous_id.subtype_mk _) }
  have horb : MulAction.orbit (⊤ : Subgroup (Multiplicative ℝ))
      (QuotientGroup.mk (1 : Multiplicative ℝ) : Multiplicative ℝ ⧸ Γ) = univ :=
    orbit_top_quotient_eq_univ Γ _
  let _ : MeasurableSpace Q := borel Q
  have _ : BorelSpace Q := ⟨rfl⟩
  let μL : Measure Q := Measure.map e.symm QuotientGroup.mulRealUnitQuotientProb
  have hμL_p : IsProbabilityMeasure μL :=
    ⟨by rw [Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ, preimage_univ,
          measure_univ]⟩
  have hμL_i : SMulInvariantMeasure (⊤ : Subgroup (Multiplicative ℝ)) Q μL := ⟨fun l s hs ↦ by
    rw [Measure.map_apply e.symm.continuous.measurable
          (hs.preimage (continuous_const_smul l).measurable),
      Measure.map_apply e.symm.continuous.measurable hs]
    have hpre : e.symm ⁻¹' ((l • ·) ⁻¹' s) =
        ((l : Multiplicative ℝ) • ·) ⁻¹' (e.symm ⁻¹' s) := by
      ext x
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
      exact Iff.rfl
    rw [hpre]
    exact SMulInvariantMeasure.measure_preimage_smul (l : Multiplicative ℝ)
      (hs.preimage e.symm.continuous.measurable)⟩
  have hmap : Measure.map (homogeneousOrbitMap (⊤ : Subgroup (Multiplicative ℝ)) Γ 1) μL =
      QuotientGroup.mulRealUnitQuotientProb := by
    change Measure.map e (Measure.map e.symm QuotientGroup.mulRealUnitQuotientProb) = _
    rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
      e.self_comp_symm, Measure.map_id]
  refine ⟨inferInstance, htop_ne, isAdUnipotentGenerated_of_commGroup 𝓘(ℝ, ℝ) ⊤,
    inferInstance, QuotientGroup.ergodicSMul_top_mulRealUnitQuotientProb,
    ⊤, 1, le_rfl, (Subgroup.coe_top (G := Multiplicative ℝ)) ▸ isClosed_univ,
    horb ▸ isClosed_univ, μL, hμL_p, hμL_i, hmap,
    support_mulRealUnitQuotientProb_eq_univ.trans horb.symm⟩

/-- **Unconditional circle base case and joint non-vacuity witness for
`PaperLib.Dynamics.ratner_orbitClosure`** (standard Lean axioms): on `Multiplicative ℝ ⧸
QuotientGroup.intMulSubgroup` with Haar measure `Measure.haar` and `U = ⊤`, all hypotheses and
conclusions of `ratner_orbitClosure` (together with full support) hold unconditionally for every
`x`. -/
theorem ratner_orbitClosure_circle_top
    (x : Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup) :
    let _ : ConnectedSpace (Multiplicative ℝ) := inferInstanceAs (ConnectedSpace ℝ)
    let μ : Measure (Multiplicative ℝ) := Measure.haar
    Nontrivial (Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup) ∧
      (⊤ : Subgroup (Multiplicative ℝ)) ≠ ⊥ ∧
      μ.IsHaarMeasure ∧ μ.Regular ∧
      QuotientGroup.intMulSubgroup.IsMeasureLattice μ ∧
      IsAdUnipotentOneParamGenerated 𝓘(ℝ, ℝ) (⊤ : Subgroup (Multiplicative ℝ)) ∧
      ∃ (L : Subgroup (Multiplicative ℝ))
        (ν : Measure (Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup)),
        (⊤ : Subgroup (Multiplicative ℝ)) ≤ L ∧
        IsClosed (L : Set (Multiplicative ℝ)) ∧ IsConnected (L : Set (Multiplicative ℝ)) ∧
        closure (MulAction.orbit (⊤ : Subgroup (Multiplicative ℝ)) x) = MulAction.orbit L x ∧
        IsProbabilityMeasure ν ∧
        SMulInvariantMeasure L (Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup) ν ∧
        ν (MulAction.orbit L x)ᶜ = 0 ∧ ν.support = MulAction.orbit L x := by
  let _ : ConnectedSpace (Multiplicative ℝ) := inferInstanceAs (ConnectedSpace ℝ)
  have htop_ne : (⊤ : Subgroup (Multiplicative ℝ)) ≠ ⊥ := fun h ↦ by
    have h1 : Multiplicative.ofAdd (1 : ℝ) ∈ (⊥ : Subgroup (Multiplicative ℝ)) :=
      h ▸ Subgroup.mem_top _
    rw [Subgroup.mem_bot] at h1
    have := congrArg Multiplicative.toAdd h1
    norm_num at this
  have hrange_id : (MonoidHom.id (Multiplicative ℝ)).range = ⊤ :=
    eq_top_iff.mpr fun g _ ↦ ⟨g, rfl⟩
  have h1p : IsAdUnipotentOneParamGenerated 𝓘(ℝ, ℝ) (⊤ : Subgroup (Multiplicative ℝ)) :=
    hrange_id ▸ isAdUnipotentOneParamGenerated_range 𝓘(ℝ, ℝ)
      (MonoidHom.id (Multiplicative ℝ)) continuous_id
      fun t ↦ isAdUnipotent_of_commGroup 𝓘(ℝ, ℝ) t
  have horb : MulAction.orbit (⊤ : Subgroup (Multiplicative ℝ)) x = univ :=
    orbit_top_quotient_eq_univ QuotientGroup.intMulSubgroup x
  refine ⟨inferInstance, htop_ne, inferInstance, inferInstance,
    isMeasureLattice_intMulSubgroup_haar, h1p, ⊤, QuotientGroup.mulRealUnitQuotientProb,
    le_rfl, (Subgroup.coe_top (G := Multiplicative ℝ)) ▸ isClosed_univ,
    (Subgroup.coe_top (G := Multiplicative ℝ)) ▸ isConnected_univ,
    by rw [horb, closure_univ], inferInstance,
    ⟨fun l _ hs ↦
      QuotientGroup.instSMulInvariantMeasureMulRealUnitQuotientProb.measure_preimage_smul l.1 hs⟩,
    by rw [horb, compl_univ, measure_empty],
    support_mulRealUnitQuotientProb_eq_univ.trans horb.symm⟩

/-- **Hypothesis sharpness for `PaperLib.Dynamics.ratner_orbitClosure`
(`IsAdUnipotentOneParamGenerated` cannot be weakened to `IsAdUnipotentGenerated`)** (standard
Lean axioms): on the circle quotient `Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup`, the
half-integer subgroup `U = Subgroup.zpowers (Multiplicative.ofAdd (1 / 2 : ℝ))` is generated by
`Ad`-unipotent elements (`IsAdUnipotentGenerated`), fails `IsAdUnipotentOneParamGenerated`, and
admits no closed connected subgroup `L ≥ U` with `closure (MulAction.orbit U (QuotientGroup.mk 1))
= MulAction.orbit L (QuotientGroup.mk 1)`. -/
theorem not_ratner_orbitClosure_of_not_oneParamGenerated :
    let Γ := QuotientGroup.intMulSubgroup
    let U : Subgroup (Multiplicative ℝ) := Subgroup.zpowers (Multiplicative.ofAdd (1 / 2 : ℝ))
    let x : Multiplicative ℝ ⧸ Γ := QuotientGroup.mk 1
    IsAdUnipotentGenerated 𝓘(ℝ, ℝ) U ∧
    ¬ IsAdUnipotentOneParamGenerated 𝓘(ℝ, ℝ) U ∧
    ¬ ∃ (L : Subgroup (Multiplicative ℝ)),
        U ≤ L ∧ IsClosed (L : Set (Multiplicative ℝ)) ∧
        IsConnected (L : Set (Multiplicative ℝ)) ∧
        closure (MulAction.orbit U x) = MulAction.orbit L x := by
  intro Γ U x
  have hgen : IsAdUnipotentGenerated 𝓘(ℝ, ℝ) U :=
    isAdUnipotentGenerated_of_commGroup 𝓘(ℝ, ℝ) U
  have h1 : (Multiplicative.ofAdd (1 / 2 : ℝ) : Multiplicative ℝ) ∈ U :=
    Subgroup.mem_zpowers _
  have horb_eq : MulAction.orbit U x =
      {x, QuotientGroup.mk (Multiplicative.ofAdd (1 / 2 : ℝ))} := by
    ext y
    simp only [MulAction.mem_orbit_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, hu⟩, rfl⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        change QuotientGroup.mk (Multiplicative.ofAdd (1 / 2 : ℝ) ^ (m + m) * 1) =
          QuotientGroup.mk 1
        rw [QuotientGroup.eq, QuotientGroup.mem_intMulSubgroup_iff]
        refine ⟨-m, Multiplicative.toAdd.injective ?_⟩
        simp only [toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_ofAdd, toAdd_one, add_zero]
        push_cast
        ring
      · right
        change QuotientGroup.mk (Multiplicative.ofAdd (1 / 2 : ℝ) ^ (2 * m + 1) * 1) =
          QuotientGroup.mk (Multiplicative.ofAdd (1 / 2 : ℝ))
        rw [QuotientGroup.eq, QuotientGroup.mem_intMulSubgroup_iff]
        refine ⟨-m, Multiplicative.toAdd.injective ?_⟩
        simp only [toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_ofAdd, toAdd_one, add_zero]
        push_cast
        ring
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨⟨_, h1⟩, congrArg QuotientGroup.mk (mul_one (Multiplicative.ofAdd (1 / 2 : ℝ)))⟩
  have hx_ne : x ≠ QuotientGroup.mk (Multiplicative.ofAdd (1 / 2 : ℝ)) := by
    intro h
    obtain ⟨n, hn⟩ := QuotientGroup.mem_intMulSubgroup_iff.mp (QuotientGroup.eq.mp h)
    have hv := congrArg Multiplicative.toAdd hn
    simp only [toAdd_mul, toAdd_inv, toAdd_one, toAdd_ofAdd, neg_zero, zero_add] at hv
    have h0 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    have h1' : n < (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega
  have horb_cl : IsClosed (MulAction.orbit U x) := by
    rw [horb_eq]
    exact isClosed_singleton.union isClosed_singleton
  have horb_conn_imp : ∀ (L : Subgroup (Multiplicative ℝ)),
      IsConnected (L : Set (Multiplicative ℝ)) → IsConnected (MulAction.orbit L x) :=
    fun L hL ↦ by
      have himg : MulAction.orbit L x = (fun l : L ↦ l • x) '' univ := by
        ext y
        simp [MulAction.mem_orbit_iff]
      rw [himg]
      have : ConnectedSpace L := Subtype.connectedSpace hL
      exact isConnected_univ.image _ (continuous_subtype_val.smul continuous_const).continuousOn
  have hnot_conn : ¬ IsConnected (MulAction.orbit U x) := by
    intro hc
    have hcl_pair : IsClosed ({x, QuotientGroup.mk (Multiplicative.ofAdd (1 / 2 : ℝ))} :
        Set (Multiplicative ℝ ⧸ Γ)) := horb_eq ▸ horb_cl
    rw [horb_eq] at hc
    have hsub := (isPreconnected_iff_subset_of_fully_disjoint_closed hcl_pair).mp hc.isPreconnected
    rcases hsub ({x}) ({QuotientGroup.mk (Multiplicative.ofAdd (1 / 2 : ℝ))})
        isClosed_singleton isClosed_singleton
        (fun z hz ↦ by
          rcases hz with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl)
        (Set.disjoint_singleton.mpr hx_ne) with h | h
    · exact hx_ne.symm (h (mem_insert_of_mem _ rfl))
    · exact hx_ne (h (mem_insert _ _))
  have hno : ¬ ∃ (L : Subgroup (Multiplicative ℝ)),
      U ≤ L ∧ IsClosed (L : Set (Multiplicative ℝ)) ∧
      IsConnected (L : Set (Multiplicative ℝ)) ∧
      closure (MulAction.orbit U x) = MulAction.orbit L x := by
    rintro ⟨L, _, _, hL_conn, hcl⟩
    rw [horb_cl.closure_eq] at hcl
    exact hnot_conn (hcl ▸ horb_conn_imp L hL_conn)
  refine ⟨hgen, fun h1p ↦ hnot_conn (horb_conn_imp U
    (isConnected_of_isAdUnipotentOneParamGenerated 𝓘(ℝ, ℝ) h1p)), hno⟩

/-- **Hypothesis sharpness for `PaperLib.Dynamics.ratner_measureClassification` (`ErgodicSMul`
cannot be dropped)** (standard Lean axioms): on `Multiplicative ℝ ⧸ QuotientGroup.intMulSubgroup`
with `U = ⊥`, the two-point average
$\frac{1}{2}\delta_{\overline{0}} + \frac{1}{2}\delta_{\overline{\sqrt{2}}}$ is a `⊥`-invariant
Borel probability measure that is not `⊥`-ergodic and violates the homogeneous pushforward
conclusion of `ratner_measureClassification`. -/
theorem not_ratner_measureClassification_of_not_ergodic :
    let Γ := QuotientGroup.intMulSubgroup
    let U : Subgroup (Multiplicative ℝ) := ⊥
    let ν : Measure (Multiplicative ℝ ⧸ Γ) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (QuotientGroup.mk (Multiplicative.ofAdd 0)) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (QuotientGroup.mk (Multiplicative.ofAdd (Real.sqrt 2)))
    IsAdUnipotentGenerated 𝓘(ℝ, ℝ) U ∧
    IsProbabilityMeasure ν ∧
    SMulInvariantMeasure U (Multiplicative ℝ ⧸ Γ) ν ∧
    ¬ ErgodicSMul U (Multiplicative ℝ ⧸ Γ) ν ∧
    ¬ ∃ (L : Subgroup (Multiplicative ℝ)) (g : Multiplicative ℝ),
        U ≤ L ∧ IsClosed (L : Set (Multiplicative ℝ)) ∧
        IsClosed (MulAction.orbit L (QuotientGroup.mk g : Multiplicative ℝ ⧸ Γ)) ∧
        ∃ (μL : @Measure (L ⧸ orbitStabilizerSubgroup L Γ g)
            (borel (L ⧸ orbitStabilizerSubgroup L Γ g))),
          @IsProbabilityMeasure _ (borel _) μL ∧
          @SMulInvariantMeasure L (L ⧸ orbitStabilizerSubgroup L Γ g) _ (borel _) μL ∧
          @Measure.map _ _ (borel _) _ (homogeneousOrbitMap L Γ g) μL = ν ∧
          ν.support = MulAction.orbit L (QuotientGroup.mk g : Multiplicative ℝ ⧸ Γ) := by
  let Γ := QuotientGroup.intMulSubgroup
  let ν : Measure (Multiplicative ℝ ⧸ Γ) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (QuotientGroup.mk (Multiplicative.ofAdd 0)) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (QuotientGroup.mk (Multiplicative.ofAdd (Real.sqrt 2)))
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_twoPointCircleMeasure (Real.sqrt 2)
  have hinv : SMulInvariantMeasure (⊥ : Subgroup (Multiplicative ℝ)) (Multiplicative ℝ ⧸ Γ) ν :=
    ⟨fun l _ _ ↦ by rw [Subsingleton.elim l 1]; simp⟩
  have hnhom : ¬ IsHomogeneousProbabilityMeasure Γ ν :=
    not_isHomogeneousProbabilityMeasure_twoPoint_of_irrational irrational_sqrt_two
  have hnerg : ¬ ErgodicSMul (⊥ : Subgroup (Multiplicative ℝ)) (Multiplicative ℝ ⧸ Γ) ν :=
    fun herg ↦ hnhom ((isRatnerMeasureRigid_iff Γ ⊥).mp (isRatnerMeasureRigid_bot Γ) ν hprob herg)
  refine ⟨isAdUnipotentGenerated_bot 𝓘(ℝ, ℝ), hprob, hinv, hnerg, fun h ↦ hnhom ?_⟩
  obtain ⟨L, g, -, hL_cl, horb_cl, μL, hμL_p, hμL_i, hmap, -⟩ := h
  exact (isHomogeneousProbabilityMeasure_iff Γ ν).mpr
    ⟨hprob, L, g, hL_cl, horb_cl, μL, hμL_p, hμL_i, hmap⟩

private lemma setIntegral_pi_fin1_eq_intervalIntegral
    (f : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) T), f (t 0) =
      ∫ s in (0 : ℝ)..T, f s := by
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioc (0 : ℝ) T =
      Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) T) := by
    ext t
    simp only [Set.mem_preimage, MeasurableEquiv.funUnique_apply, Set.mem_univ_pi]
    exact ⟨fun ht i ↦ by rwa [Fin.eq_zero i], fun ht ↦ ht 0⟩
  rw [← hpre]
  change ∫ t in (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioc (0 : ℝ) T,
      f (MeasurableEquiv.funUnique (Fin 1) ℝ t) = _
  rw [hmp.setIntegral_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    f (Set.Ioc (0 : ℝ) T), intervalIntegral.integral_of_le hT]

/-- **Unconditional trivial-family base case for
`PaperLib.Dynamics.shah_unipotentProductEquidistribution`** (standard Lean axioms): for any
connected topological group `G`, closed subgroup `Γ ≤ G`, arbitrary parameter count `k : ℕ`, and
the constant trivial family `φ = fun _ ↦ 1`, the conclusions of Shah's multi-parameter
equidistribution theorem hold unconditionally with `L = ⊥` and `ν = Measure.dirac x`. -/
theorem shah_unipotentProductEquidistribution_trivial
    {G : Type*} [TopologicalSpace G] [T2Space G] [Group G] [IsTopologicalGroup G]
    (Γ : Subgroup G) [IsClosed (Γ : Set G)] [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (k : ℕ) (x : G ⧸ Γ) :
    let φ : Fin k → (Multiplicative ℝ →* G) := fun _ ↦ 1
    let U : Subgroup G := Subgroup.closure (⋃ i : Fin k, ((φ i).range : Set G))
    ∃ (L : Subgroup G) (ν : Measure (G ⧸ Γ)),
      IsClosed (L : Set G) ∧ IsConnected (L : Set G) ∧
      closure (MulAction.orbit U x) = MulAction.orbit L x ∧
      IsProbabilityMeasure ν ∧ SMulInvariantMeasure L (G ⧸ Γ) ν ∧
      ErgodicSMul U (G ⧸ Γ) ν ∧
      ∀ ψ : BoundedContinuousFunction (G ⧸ Γ) ℝ,
        Tendsto (fun T : ℝ ↦ T⁻¹ ^ k *
          ∫ t in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (0 : ℝ) T),
            ψ ((List.ofFn fun i : Fin k ↦ φ i (Multiplicative.ofAdd (t i))).prod • x))
          atTop (𝓝 (∫ y, ψ y ∂ν)) := by
  intro φ U
  have hU_eq : U = ⊥ := by
    refine le_antisymm ?_ bot_le
    refine (Subgroup.closure_le ⊥).mpr ?_
    rintro g hg
    obtain ⟨_, ⟨i, rfl⟩, ⟨t, rfl⟩⟩ := hg
    exact Subgroup.one_mem _
  have horb_bot : MulAction.orbit (⊥ : Subgroup G) x = {x} := by
    ext y
    simp only [MulAction.mem_orbit_iff, mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl⟩
      rw [Subsingleton.elim g 1]
      exact one_smul _ _
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  have _ : T2Space (G ⧸ Γ) := QuotientGroup.instT2Space
  have hcl : closure (MulAction.orbit U x) = MulAction.orbit (⊥ : Subgroup G) x := by
    rw [hU_eq, horb_bot, isClosed_singleton.closure_eq]
  have hinv_bot : SMulInvariantMeasure (⊥ : Subgroup G) (G ⧸ Γ) (Measure.dirac x) :=
    ⟨fun l _ _ ↦ by rw [Subsingleton.elim l 1]; simp⟩
  have herg_U : ErgodicSMul U (G ⧸ Γ) (Measure.dirac x) := by
    rw [hU_eq]
    refine ⟨fun {s} hs _ ↦ ?_⟩
    rw [Filter.eventuallyEmptyOrUniv_iff']
    by_cases hx : x ∈ s
    · right
      exact ae_eq_univ.mpr <| by
        rw [Measure.dirac_apply' _ hs.compl, Set.indicator_of_notMem (by simpa using hx)]
    · left
      exact ae_eq_empty.mpr <| by
        rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hx]
  refine ⟨⊥, Measure.dirac x,
    (Subgroup.coe_bot (G := G)) ▸ isClosed_singleton,
    (Subgroup.coe_bot (G := G)) ▸ isConnected_singleton,
    hcl, inferInstance, hinv_bot, herg_U, fun ψ ↦ ?_⟩
  have hint_dirac : ∫ y, ψ y ∂Measure.dirac x = ψ x :=
    MeasureTheory.integral_dirac' _ _ ψ.continuous.stronglyMeasurable
  rw [hint_dirac]
  have hev : (fun T : ℝ ↦ T⁻¹ ^ k *
      ∫ t in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (0 : ℝ) T),
        ψ ((List.ofFn fun i : Fin k ↦ φ i (Multiplicative.ofAdd (t i))).prod • x)) =ᶠ[atTop]
      fun _ ↦ ψ x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hprod : ∀ t : Fin k → ℝ,
        (List.ofFn fun i : Fin k ↦ φ i (Multiplicative.ofAdd (t i))).prod = 1 := fun t ↦ by
      simp [φ]
    have hvol : (volume : Measure (Fin k → ℝ))
        (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (0 : ℝ) T)) = ENNReal.ofReal T ^ k := by
      change Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))
        (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioc (0 : ℝ) T)) = _
      simp [Measure.pi_pi, Real.volume_Ioc]
    simp only [hprod, one_smul, MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol]
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hT.le, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hT.ne', one_pow, one_mul]
  exact tendsto_const_nhds.congr' hev.symm

/-- **Hypothesis sharpness for `PaperLib.Dynamics.shah_unipotentProductEquidistribution`
(finite covolume cannot be dropped)** (standard Lean axioms): on the infinite-covolume quotient
`Multiplicative ℝ ⧸ ⊥` (homeomorphic to `ℝ`), the identity one-parameter subgroup `φ₀ = id` is
continuous and `Ad`-unipotent, `⊥ ≤ Multiplicative ℝ` is discrete, yet no Borel probability
measure `ν` satisfies the equidistribution conclusion because the decaying bounded continuous
observable `ψ(y) = exp(-|toAdd y|)` has vanishing time averages while every `⊤`-orbit is the
whole space. -/
theorem not_shah_unipotentProductEquidistribution_of_infiniteCovolume :
    let Γ : Subgroup (Multiplicative ℝ) := ⊥
    let φ : Fin 1 → (Multiplicative ℝ →* Multiplicative ℝ) :=
      fun _ ↦ MonoidHom.id (Multiplicative ℝ)
    let x : Multiplicative ℝ ⧸ Γ := QuotientGroup.mk 1
    DiscreteTopology Γ ∧
    (∀ i, Continuous (φ i)) ∧
    (∀ i (t : Multiplicative ℝ), IsAdUnipotent 𝓘(ℝ, ℝ) (φ i t)) ∧
    ¬ ∃ (L : Subgroup (Multiplicative ℝ)) (ν : Measure (Multiplicative ℝ ⧸ Γ)),
        IsClosed (L : Set (Multiplicative ℝ)) ∧ IsConnected (L : Set (Multiplicative ℝ)) ∧
        closure (MulAction.orbit
          (Subgroup.closure (⋃ i : Fin 1, ((φ i).range : Set (Multiplicative ℝ)))) x) =
          MulAction.orbit L x ∧
        IsProbabilityMeasure ν ∧
        SMulInvariantMeasure L (Multiplicative ℝ ⧸ Γ) ν ∧
        ∀ ψ : BoundedContinuousFunction (Multiplicative ℝ ⧸ Γ) ℝ,
          Tendsto (fun T : ℝ ↦ T⁻¹ ^ 1 *
            ∫ t in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) T),
              ψ ((List.ofFn fun i : Fin 1 ↦ φ i (Multiplicative.ofAdd (t i))).prod • x))
            atTop (𝓝 (∫ y, ψ y ∂ν)) := by
  intro Γ φ x
  have hdisc : DiscreteTopology Γ := inferInstance
  refine ⟨hdisc, fun _ ↦ continuous_id,
    fun _ t ↦ isAdUnipotent_of_commGroup 𝓘(ℝ, ℝ) t, ?_⟩
  rintro ⟨L, ν, _, _, _, hprob, _, hequid⟩
  let e : (Multiplicative ℝ ⧸ Γ) ≃ₜ ℝ :=
    { toFun := fun y ↦ Quotient.liftOn' y (fun g : Multiplicative ℝ ↦ Multiplicative.toAdd g)
        (fun a b hab ↦ by
          have hmem : a⁻¹ * b ∈ Γ := QuotientGroup.leftRel_apply.mp hab
          rw [Subgroup.mem_bot, inv_mul_eq_one] at hmem
          rw [hmem])
      invFun := fun r ↦ QuotientGroup.mk (Multiplicative.ofAdd r)
      left_inv := fun y ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
        exact congrArg QuotientGroup.mk (ofAdd_toAdd g)
      right_inv := fun r ↦ toAdd_ofAdd r
      continuous_toFun := (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr continuous_id
      continuous_invFun := QuotientGroup.continuous_mk.comp continuous_id }
  let ψ : BoundedContinuousFunction (Multiplicative ℝ ⧸ Γ) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun y ↦ Real.exp (-|e y|),
        Real.continuous_exp.comp (continuous_abs.comp e.continuous).neg⟩ 1
      fun y₁ y₂ ↦ by
        rw [Real.dist_eq]
        change |Real.exp (-|e y₁|) - Real.exp (-|e y₂|)| ≤ 1
        have h1 : 0 ≤ Real.exp (-|e y₁|) := (Real.exp_pos _).le
        have h2 : 0 ≤ Real.exp (-|e y₂|) := (Real.exp_pos _).le
        have h3 : Real.exp (-|e y₁|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
        have h4 : Real.exp (-|e y₂|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hlim0 : Tendsto (fun T : ℝ ↦ T⁻¹ ^ 1 *
      ∫ t in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) T),
        ψ ((List.ofFn fun i : Fin 1 ↦ φ i (Multiplicative.ofAdd (t i))).prod • x))
      atTop (𝓝 0) := by
    have hev : (fun T : ℝ ↦ T⁻¹ ^ 1 *
        ∫ t in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) T),
          ψ ((List.ofFn fun i : Fin 1 ↦ φ i (Multiplicative.ofAdd (t i))).prod • x)) =ᶠ[atTop]
        fun T : ℝ ↦ T⁻¹ * (1 - Real.exp (-T)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have harg : ∀ t : Fin 1 → ℝ,
          ψ ((List.ofFn fun i : Fin 1 ↦ φ i (Multiplicative.ofAdd (t i))).prod • x) =
            Real.exp (-|t 0|) := fun t ↦ by
        change Real.exp (-|e ((φ 0 (Multiplicative.ofAdd (t 0)) * 1) • x)|) = Real.exp (-|t 0|)
        have heval : e ((φ 0 (Multiplicative.ofAdd (t 0)) * 1) • x) = t 0 := by
          change e (QuotientGroup.mk (Multiplicative.ofAdd (t 0) * 1 * 1)) = t 0
          rw [mul_one, mul_one]
          exact e.right_inv (t 0)
        rw [heval]
      simp only [pow_one, harg]
      rw [setIntegral_pi_fin1_eq_intervalIntegral (fun s ↦ Real.exp (-|s|)) hT.le]
      have hcongr : ∫ s in (0 : ℝ)..T, Real.exp (-|s|) = ∫ s in (0 : ℝ)..T, Real.exp (-s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hT.le] at hs
          rw [abs_of_nonneg hs.1]
      rw [hcongr]
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T,
          HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-s)) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-s) * -1) s :=
          (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
        simpa using h1.fun_neg
      have hint_exp : ∫ s in (0 : ℝ)..T, Real.exp (-s) = 1 - Real.exp (-T) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 T)]
        simp [sub_eq_add_neg, add_comm]
      rw [hint_exp]
    have hinv0 : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hexp0 : Tendsto (fun T : ℝ ↦ Real.exp (-T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hmul : Tendsto (fun T : ℝ ↦ T⁻¹ * (1 - Real.exp (-T))) atTop (𝓝 (0 * (1 - 0))) :=
      hinv0.mul (tendsto_const_nhds.sub hexp0)
    simp only [sub_zero, mul_one] at hmul
    exact hmul.congr' hev.symm
  have hint_zero : ∫ y, ψ y ∂ν = 0 := tendsto_nhds_unique (hequid ψ) hlim0
  have hψ_ae : (ψ : Multiplicative ℝ ⧸ Γ → ℝ) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun y ↦ (Real.exp_pos (-|e y|)).le) (ψ.integrable ν)).mp hint_zero
  have hnull : ν Set.univ = 0 :=
    measure_mono_null (fun y _ ↦ (Real.exp_pos (-|e y|)).ne') hψ_ae
  rw [hprob.measure_univ] at hnull
  exact one_ne_zero hnull

end BaseAndSharpness

end PaperLib.Dynamics
