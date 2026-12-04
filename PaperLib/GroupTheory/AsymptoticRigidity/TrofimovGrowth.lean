module

public import PaperLib.GroupTheory.AsymptoticRigidity.GraphGrowth.CayleyBridge
public import PaperLib.GroupTheory.AsymptoticRigidity.GromovGrowth
public import PaperLib.Meta.Megatheorem
import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.Descent
import PaperLib.Topology.GeodesicQuasiIsometry

/-!
# Trofimov's Vertex-Transitive Polynomial Growth Theorem and Coarse Low-Degree Trichotomy

This module declares the canonical megatheorem pillar for Trofimov's (1985) polynomial volume
growth theorem on connected locally finite vertex-transitive graphs
(`SimpleGraph.trofimov_polynomialGrowth`), proves the (under standard Lean axioms) unconditional
implication from
Trofimov's theorem to Gromov's polynomial growth theorem
(`Group.gromovPolynomialGrowth_of_trofimovPolynomialGrowth`), and derives its unconditional
`@[megatheorem_corollary]` consequences:

1. **Three-way Trofimov equivalence (`List.TFAE`)** between `SimpleGraph.HasPolynomialVolumeGrowth`,
   `SimpleGraph.HasWeaklyPolynomialVolumeGrowth`, and `SimpleGraph.HasVirtuallyNilpotentQuotient H`
   for any vertex-transitive subgroup `H ≤ (G ≃g G)`.
2. **Quasi-isometric realization** of any connected locally finite vertex-transitive graph of
   (weakly) polynomial volume growth by the Cayley graph `SimpleGraph.mulCayley S` of a finitely
   generated virtually nilpotent group.
3. **Exact integer polynomial volume-growth degree** $D \ge 1$ with uniform two-sided ball bounds
   $c_1 n^D \le |B_G(n, x)| \le c_2 n^D$ (combining Trofimov's theorem with the (Lean with standard
   axioms) Bass–Guivarc'h theorem).
4. **Coarse low-degree quasi-isometry trichotomy** ($D = 1$ quasi-isometric to $\mathbb{Z}$,
   $D = 2$ quasi-isometric to $\mathbb{Z}^2$, or $D \ge 3$ with uniform cubic lower bound
   $c n^3 \le |B_G(n, x)|$).

Base-case (under standard Lean axioms) witnesses ($\mathbb{Z}$-line, $K_2$, $\mathbb{Z}^2$-grid) and
all four
hypothesis-sharpness counterexamples (dropping polynomial growth, connectedness,
vertex-transitivity, or local finiteness) live unmarked in
`PaperLib.GroupTheory.AsymptoticRigidity.GraphGrowth`.

## Main declarations

* `SimpleGraph.TrofimovPolynomialGrowth`, `SimpleGraph.trofimovPolynomialGrowth_iff`:
  `Prop` packaging and unfolding characterization of Trofimov's theorem.
* `Group.gromovPolynomialGrowth_of_trofimovPolynomialGrowth`: proved under standard Lean axioms,
  recovery of
  `Group.GromovPolynomialGrowth` from `SimpleGraph.TrofimovPolynomialGrowth`.
* `SimpleGraph.trofimov_polynomialGrowth`: canonical `megatheorem` pillar (Trofimov 1985).
* `SimpleGraph.trofimovPolynomialGrowth`, `SimpleGraph.trofimov_polynomialVolumeGrowth_tfae`,
  `SimpleGraph.hasPolynomialVolumeGrowth_iff_hasWeaklyPolynomialVolumeGrowth`,
  `SimpleGraph.hasPolynomialVolumeGrowth_iff_hasVirtuallyNilpotentQuotient`: unconditional
  `@[megatheorem_corollary]` equivalences.
* `SimpleGraph.exists_quasiIsometry_mulCayley_of_weaklyPolynomial`,
  `SimpleGraph.exists_quasiIsometry_mulCayley_of_polynomial`: bidirectional quasi-isometry to a
  virtually nilpotent Cayley graph.
* `SimpleGraph.exists_polynomialVolumeGrowthDegree`, `SimpleGraph.trofimov_low_degree_trichotomy`:
  exact integer volume-growth exponent $D \ge 1$ and coarse low-degree trichotomy.
-/

@[expose] public section

open scoped ENNReal

section TrofimovStatementAndRecovery

/-- **Trofimov's Vertex-Transitive Polynomial Growth Theorem** (`Prop` packaging, Trofimov 1985):
for every nonempty vertex type `V` in `Type u`, every connected locally finite simple graph `G` on
`V`, and every subgroup `H ≤ (G ≃g G)` acting transitively on `V`, polynomial volume growth, weakly
polynomial volume growth, and existence of a virtually nilpotent Cayley quotient of `H` are
equivalent. -/
def SimpleGraph.TrofimovPolynomialGrowth.{u} : Prop :=
  ∀ (V : Type u) [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite],
    G.Connected → ∀ (H : Subgroup (G ≃g G)), MulAction.IsPretransitive H V →
      (G.HasPolynomialVolumeGrowth ↔ G.HasWeaklyPolynomialVolumeGrowth) ∧
        (G.HasPolynomialVolumeGrowth ↔ G.HasVirtuallyNilpotentQuotient H)

/-- Unfolding characterization of `SimpleGraph.TrofimovPolynomialGrowth`. -/
@[simp, grind =]
theorem SimpleGraph.trofimovPolynomialGrowth_iff.{u} :
    SimpleGraph.TrofimovPolynomialGrowth.{u} ↔
      ∀ (V : Type u) [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite],
        G.Connected → ∀ (H : Subgroup (G ≃g G)), MulAction.IsPretransitive H V →
          (G.HasPolynomialVolumeGrowth ↔ G.HasWeaklyPolynomialVolumeGrowth) ∧
            (G.HasPolynomialVolumeGrowth ↔ G.HasVirtuallyNilpotentQuotient H) :=
  Iff.rfl

/-- **standard Lean axioms Recovery of Gromov's Polynomial Growth Theorem from Trofimov's
Theorem**:
specializing `G` to `SimpleGraph.mulCayley S₀` and `H` to its left-translation subgroup
`(SimpleGraph.mulCayleyLeftIsoHom S₀).range` derives `Group.GromovPolynomialGrowth.{u}` from
`SimpleGraph.TrofimovPolynomialGrowth.{u}` without invoking any megatheorem. -/
theorem Group.gromovPolynomialGrowth_of_trofimovPolynomialGrowth.{u}
    (hTrof : SimpleGraph.TrofimovPolynomialGrowth.{u}) : Group.GromovPolynomialGrowth.{u} := by
  intro Γ₀ _ S₀ hS₀
  let X := SimpleGraph.mulCayley S₀
  let : X.LocallyFinite := SimpleGraph.locallyFiniteMulCayley hS₀.finite
  let hom := SimpleGraph.mulCayleyLeftIsoHom S₀
  let H : Subgroup (X ≃g X) := hom.range
  have hpre : MulAction.IsPretransitive H Γ₀ :=
    ⟨fun u v ↦ ⟨⟨hom (v * u⁻¹), v * u⁻¹, rfl⟩, inv_mul_cancel_right v u⟩⟩
  obtain ⟨h_pw, h_pq⟩ := hTrof Γ₀ X hS₀.connected_mulCayley H hpre
  refine ⟨⟨fun hvn ↦ hS₀.hasPolynomialVolumeGrowth_mulCayley_iff.mp
      (h_pq.mpr (Group.hasVirtuallyNilpotentQuotient_leftMul_of_isVirtuallyNilpotent hS₀ hvn)),
    fun hpoly ↦ Group.isVirtuallyNilpotent_of_hasVirtuallyNilpotentQuotient_leftMul
      (h_pq.mp (hS₀.hasPolynomialVolumeGrowth_mulCayley_iff.mpr hpoly))⟩, ?_⟩
  rw [← hS₀.hasPolynomialVolumeGrowth_mulCayley_iff,
    ← hS₀.hasWeaklyPolynomialVolumeGrowth_mulCayley_iff]
  exact h_pw

end TrofimovStatementAndRecovery

section TrofimovMegatheoremAndCorollaries

namespace SimpleGraph

/-- **Trofimov's Vertex-Transitive Polynomial Growth Theorem** (Trofimov 1985, Math. USSR-Sb.
51(2), 405–417): every connected locally finite simple graph `G` on a nonempty vertex type `V` in
universe `u` with a vertex-transitive subgroup `H ≤ (G ≃g G)` and weakly polynomial volume growth
admits a normal subgroup `K ◁ H` with finite vertex orbits such that `H ⧸ K` is finitely generated
virtually nilpotent and `G` is quasi-isometric to a Cayley graph of `H ⧸ K`. -/
theorem trofimov_polynomialGrowth.{u} {V : Type u} [Nonempty V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) {H : Subgroup (G ≃g G)}
    (hpre : MulAction.IsPretransitive H V) (hweak : G.HasWeaklyPolynomialVolumeGrowth) :
    G.HasVirtuallyNilpotentQuotient H :=
  trofimov_polynomialGrowth_proof hconn hpre hweak

/-- **Trofimov's Theorem (`Prop`-packaged form)**: `SimpleGraph.TrofimovPolynomialGrowth.{u}` holds
in every universe `u`. -/
theorem trofimovPolynomialGrowth.{u} : TrofimovPolynomialGrowth.{u} := by
  intro V _ G _ hconn H hpre
  have h12 : G.HasPolynomialVolumeGrowth ↔ G.HasWeaklyPolynomialVolumeGrowth :=
    ⟨HasPolynomialVolumeGrowth.hasWeaklyPolynomialVolumeGrowth, fun hweak ↦
      (trofimov_polynomialGrowth hconn hpre hweak).hasPolynomialVolumeGrowth_of_isPretransitive
        hpre⟩
  have h13 : G.HasPolynomialVolumeGrowth ↔ G.HasVirtuallyNilpotentQuotient H :=
    ⟨fun hpoly ↦ trofimov_polynomialGrowth hconn hpre hpoly.hasWeaklyPolynomialVolumeGrowth,
      fun hq ↦ hq.hasPolynomialVolumeGrowth_of_isPretransitive hpre⟩
  exact ⟨h12, h13⟩

/-- **Three-Way Trofimov Equivalence (`List.TFAE`)**: for any connected locally finite simple graph
`G` on a nonempty vertex type `V` in universe `u` and any vertex-transitive subgroup `H ≤ (G ≃g G)`,
polynomial volume growth, weakly polynomial volume growth, and existence of a virtually nilpotent
Cayley quotient relative to `H` are mutually equivalent. -/
theorem trofimov_polynomialVolumeGrowth_tfae.{u} {V : Type u} [Nonempty V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) {H : Subgroup (G ≃g G)}
    (hpre : MulAction.IsPretransitive H V) :
    [G.HasPolynomialVolumeGrowth, G.HasWeaklyPolynomialVolumeGrowth,
      G.HasVirtuallyNilpotentQuotient H].TFAE := by
  obtain ⟨h12, h13⟩ := trofimovPolynomialGrowth.{u} V G hconn H hpre
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_finish

/-- Equivalence of polynomial and weakly polynomial volume growth for connected locally finite
vertex-transitive graphs. -/
theorem hasPolynomialVolumeGrowth_iff_hasWeaklyPolynomialVolumeGrowth.{u} {V : Type u} [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) (hvt : G.IsVertexTransitive) :
    G.HasPolynomialVolumeGrowth ↔ G.HasWeaklyPolynomialVolumeGrowth :=
  (trofimov_polynomialVolumeGrowth_tfae hconn
    (H := ⊤) ⟨fun u v ↦ let ⟨φ, hφ⟩ := hvt u v; ⟨⟨φ, trivial⟩, hφ⟩⟩).out 1 2

/-- Equivalence of polynomial volume growth and existence of a virtually nilpotent Cayley quotient
for any vertex-transitive subgroup `H ≤ (G ≃g G)`. -/
theorem hasPolynomialVolumeGrowth_iff_hasVirtuallyNilpotentQuotient.{u} {V : Type u} [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) {H : Subgroup (G ≃g G)}
    (hpre : MulAction.IsPretransitive H V) :
    G.HasPolynomialVolumeGrowth ↔ G.HasVirtuallyNilpotentQuotient H :=
  (trofimov_polynomialVolumeGrowth_tfae hconn hpre).out 1 3

/-- **Quasi-Isometric Realization (Weakly Polynomial Growth)**: every connected locally finite
vertex-transitive simple graph `G` on a nonempty vertex type `V` in universe `u` with weakly
polynomial volume growth is quasi-isometric (in both directions) to `SimpleGraph.mulCayley S` for a
finitely generated virtually nilpotent group `Γ`. -/
theorem exists_quasiIsometry_mulCayley_of_weaklyPolynomial.{u} {V : Type u} [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    (hweak : G.HasWeaklyPolynomialVolumeGrowth) :
    ∃ (Γ : Type u) (_ : Group Γ) (S : Set Γ) (_ : Group.IsFiniteSymmGenSet S)
      (f : V → Γ) (g : Γ → V),
      Group.IsVirtuallyNilpotent Γ ∧
        G.IsQuasiIsometry (SimpleGraph.mulCayley S) f ∧
        (SimpleGraph.mulCayley S).IsQuasiIsometry G g := by
  have hpre : MulAction.IsPretransitive (⊤ : Subgroup (G ≃g G)) V :=
    ⟨fun u v ↦ let ⟨φ, hφ⟩ := hvt u v; ⟨⟨φ, trivial⟩, hφ⟩⟩
  obtain ⟨K, _, _, hvn, S, hS, f, hQI⟩ := trofimov_polynomialGrowth hconn hpre hweak
  exact ⟨(⊤ : Subgroup (G ≃g G)) ⧸ K, inferInstance, S, hS, f, hQI.quasiIsoInv, hvn, hQI,
    hQI.isQuasiIsometry_quasiIsoInv⟩

/-- **Quasi-Isometric Realization (Polynomial Growth)**: every connected locally finite
vertex-transitive simple graph `G` on a nonempty vertex type `V` in universe `u` with polynomial
volume growth is quasi-isometric (in both directions) to `SimpleGraph.mulCayley S` for a finitely
generated virtually nilpotent group `Γ`. -/
theorem exists_quasiIsometry_mulCayley_of_polynomial.{u} {V : Type u} [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    (hpoly : G.HasPolynomialVolumeGrowth) :
    ∃ (Γ : Type u) (_ : Group Γ) (S : Set Γ) (_ : Group.IsFiniteSymmGenSet S)
      (f : V → Γ) (g : Γ → V),
      Group.IsVirtuallyNilpotent Γ ∧
        G.IsQuasiIsometry (SimpleGraph.mulCayley S) f ∧
        (SimpleGraph.mulCayley S).IsQuasiIsometry G g :=
  exists_quasiIsometry_mulCayley_of_weaklyPolynomial hconn hvt
    hpoly.hasWeaklyPolynomialVolumeGrowth

/-- **Exact Integer Polynomial Volume-Growth Degree on Vertex-Transitive Graphs**: every infinite
connected locally finite vertex-transitive simple graph `G` of polynomial volume growth admits an
integer growth exponent `D ≥ 1`, uniform two-sided ball bounds
`c₁ * n ^ D ≤ (G.vertexMetricBall n x).ncard ≤ c₂ * n ^ D`, and a quasi-isometry to the Cayley
graph of an infinite virtually nilpotent group `Γ` of Bass–Guivarc'h degree `D`. -/
theorem exists_polynomialVolumeGrowthDegree.{u} {V : Type u} [Infinite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    (hpoly : G.HasPolynomialVolumeGrowth) :
    ∃ (D : ℕ) (c₁ c₂ : ℝ) (Γ : Type u) (_ : Group Γ) (_ : Infinite Γ)
      (S : Set Γ) (_ : Group.IsFiniteSymmGenSet S) (f : V → Γ) (b₁ b₂ : ℝ),
      1 ≤ D ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
        (∀ (x : V) (n : ℕ), 1 ≤ n →
          c₁ * (n : ℝ) ^ D ≤ ((G.vertexMetricBall n x).ncard : ℝ) ∧
            ((G.vertexMetricBall n x).ncard : ℝ) ≤ c₂ * (n : ℝ) ^ D) ∧
        Group.IsVirtuallyNilpotent Γ ∧ Group.polynomialGrowthDegree S = (D : ℝ≥0∞) ∧
        0 < b₁ ∧ b₁ ≤ b₂ ∧
        (∀ n : ℕ, 1 ≤ n →
          b₁ * (n : ℝ) ^ D ≤ (Group.cayleyGrowth S n : ℝ) ∧
            (Group.cayleyGrowth S n : ℝ) ≤ b₂ * (n : ℝ) ^ D) ∧
        G.IsQuasiIsometry (SimpleGraph.mulCayley S) f := by
  obtain ⟨Δ₁, hΔ₁⟩ := hvt.exists_hasBoundedDegree
  obtain ⟨Γ, hgrp, S, hS, f, _, hvn, hQI, -⟩ :=
    exists_quasiIsometry_mulCayley_of_polynomial hconn hvt hpoly
  have hinfΓ : Infinite Γ := hQI.infinite_codomain_of_hasBoundedDegree hΔ₁
  have hΔ₂ := hasBoundedDegree_mulCayley hS.inv_eq_self hS.finite
  obtain ⟨N, s, hNfi, hs⟩ :=
    (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep Γ).mp hvn
  let D : ℕ := PaperLib.Group.bassGuivarchStepSum N s
  have hdeg : Group.polynomialGrowthDegree S = (D : ℝ≥0∞) :=
    Group.polynomialGrowthDegree_eq_bassGuivarchStepSum hS N hs
  have hD1 : 1 ≤ D := by
    have h1le : (1 : ℝ≥0∞) ≤ (D : ℝ≥0∞) :=
      hdeg ▸ Group.one_le_polynomialGrowthDegree_of_infinite hS
    exact_mod_cast h1le
  obtain ⟨b₁, b₂, hb₁, hb₁₂, hbg⟩ := Group.exists_cayleyGrowth_bounds_bassGuivarchStepSum hS N hs
  have hbg_balls : ∀ (y : Γ) (n : ℕ), 1 ≤ n →
      b₁ * (n : ℝ) ^ D ≤ (((mulCayley S).vertexMetricBall n y).ncard : ℝ) ∧
      (((mulCayley S).vertexMetricBall n y).ncard : ℝ) ≤ b₂ * (n : ℝ) ^ D := by
    intro y n hn
    rw [ncard_vertexMetricBall_mulCayley hS.inv_eq_self hS.one_mem n y]
    exact hbg n hn
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hc_bounds⟩ :=
    hQI.exists_vertexMetricBall_polynomial_bounds hΔ₁ hΔ₂ hb₁ hb₁₂ hbg_balls
  exact ⟨D, c₁, c₂, Γ, hgrp, hinfΓ, S, hS, f, b₁, b₂, hD1, hc₁, hc₁₂, hc_bounds, hvn, hdeg,
    hb₁, hb₁₂, hbg, hQI⟩

/-- **Low-Degree Quasi-Isometry Trichotomy for Vertex-Transitive Graphs of Polynomial Growth**:
every infinite connected locally finite vertex-transitive graph `G` with polynomial volume growth
admits an integer growth exponent `D ≥ 1` with two-sided uniform ball bounds
`c₁ * n ^ D ≤ |B_G(n, x)| ≤ c₂ * n ^ D` (`0 < c₁ ≤ c₂`) such that either:
1. `D = 1` and `G` is quasi-isometric (in both directions) to
   `SimpleGraph.mulCayley Group.intSymmGenSet`;
2. `D = 2` and `G` is quasi-isometric (in both directions) to
   `SimpleGraph.mulCayley Group.prodIntSymmGenSet`; or
3. `D ≥ 3`, there exists `c > 0` with `c * n ^ 3 ≤ |B_G(n, x)|` for all `x` and `n ≥ 1`, and `G`
   is quasi-isometric to `SimpleGraph.mulCayley S` for an infinite virtually nilpotent group `Γ` of
   exact growth degree `D`. -/
@[megatheorem_corollary]
theorem trofimov_low_degree_trichotomy.{u} {V : Type u} [Infinite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    (hpoly : G.HasPolynomialVolumeGrowth) :
    ∃ (D : ℕ) (c₁ c₂ : ℝ), 1 ≤ D ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
      (∀ (x : V) (n : ℕ), 1 ≤ n →
        c₁ * (n : ℝ) ^ D ≤ ((G.vertexMetricBall n x).ncard : ℝ) ∧
          ((G.vertexMetricBall n x).ncard : ℝ) ≤ c₂ * (n : ℝ) ^ D) ∧
      ((D = 1 ∧
          (∃ f₁ : V → Multiplicative ℤ,
            G.IsQuasiIsometry (mulCayley Group.intSymmGenSet) f₁) ∧
          (∃ g₁ : Multiplicative ℤ → V,
            (mulCayley Group.intSymmGenSet).IsQuasiIsometry G g₁)) ∨
        (D = 2 ∧
          (∃ f₂ : V → Multiplicative ℤ × Multiplicative ℤ,
            G.IsQuasiIsometry (mulCayley Group.prodIntSymmGenSet) f₂) ∧
          (∃ g₂ : Multiplicative ℤ × Multiplicative ℤ → V,
            (mulCayley Group.prodIntSymmGenSet).IsQuasiIsometry G g₂)) ∨
        (3 ≤ D ∧
          (∃ c : ℝ, 0 < c ∧ ∀ (x : V) (n : ℕ), 1 ≤ n →
            c * (n : ℝ) ^ 3 ≤ ((G.vertexMetricBall n x).ncard : ℝ)) ∧
          ∃ (Γ : Type u) (_ : Group Γ) (_ : Infinite Γ)
            (S : Set Γ) (_ : Group.IsFiniteSymmGenSet S) (f : V → Γ) (b₁ b₂ : ℝ),
            Group.IsVirtuallyNilpotent Γ ∧ Group.polynomialGrowthDegree S = (D : ℝ≥0∞) ∧
              0 < b₁ ∧ b₁ ≤ b₂ ∧
              (∀ n : ℕ, 1 ≤ n →
                b₁ * (n : ℝ) ^ D ≤ (Group.cayleyGrowth S n : ℝ) ∧
                  (Group.cayleyGrowth S n : ℝ) ≤ b₂ * (n : ℝ) ^ D) ∧
              G.IsQuasiIsometry (mulCayley S) f)) := by
  obtain ⟨D, c₁, c₂, Γ, hgrp, hinfΓ, S, hS, f, b₁, b₂, hD1, hc₁, hc₁₂, hc_bounds, hvn, hdeg,
    hb₁, hb₁₂, hbg, hQI⟩ := exists_polynomialVolumeGrowthDegree hconn hvt hpoly
  refine ⟨D, c₁, c₂, hD1, hc₁, hc₁₂, hc_bounds, ?_⟩
  rcases eq_or_lt_of_le hD1 with h1 | hgt1
  · left; obtain rfl : D = 1 := h1.symm
    obtain ⟨H, hHfi, ⟨e⟩⟩ :=
      (Group.degree_eq_one_iff_virtually_int hS).mp (by simpa using hdeg)
    have hQI_Z_Γ :=
      hS.isQuasiIsometry_mulCayley_of_finiteIndex_mulEquiv H e
        Group.isFiniteSymmGenSet_intSymmGenSet
    exact ⟨rfl, ⟨_, hQI_Z_Γ.isQuasiIsometry_quasiIsoInv.comp hQI⟩,
      ⟨_, hQI.isQuasiIsometry_quasiIsoInv.comp hQI_Z_Γ⟩⟩
  · rcases eq_or_lt_of_le (show 2 ≤ D from hgt1) with h2 | hgt2
    · right; left; obtain rfl : D = 2 := h2.symm
      obtain ⟨H, hHfi, ⟨e⟩⟩ :=
        (Group.degree_eq_two_iff_virtually_prod hS).mp (by simpa using hdeg)
      have hQI_Z2_Γ := hS.isQuasiIsometry_mulCayley_of_finiteIndex_mulEquiv H e
        Group.isFiniteSymmGenSet_prodIntSymmGenSet
      exact ⟨rfl, ⟨_, hQI_Z2_Γ.isQuasiIsometry_quasiIsoInv.comp hQI⟩,
        ⟨_, hQI.isQuasiIsometry_quasiIsoInv.comp hQI_Z2_Γ⟩⟩
    · right; right
      have hD3 : 3 ≤ D := hgt2
      refine ⟨hD3, ⟨c₁, hc₁, fun x n hn ↦ ?_⟩,
        Γ, hgrp, hinfΓ, S, hS, f, b₁, b₂, hvn, hdeg, hb₁, hb₁₂, hbg, hQI⟩
      have hpow : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ D := pow_le_pow_right₀ (by exact_mod_cast hn) hD3
      exact (mul_le_mul_of_nonneg_left hpow hc₁.le).trans (hc_bounds x n hn).1

end SimpleGraph

end TrofimovMegatheoremAndCorollaries
