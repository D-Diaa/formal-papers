module

public import PaperLib.AlgebraicTopology.Singular.SteenrodHomology
public import PaperLib.GroupTheory.GeometricHyperbolic.RipsComplexAcyclicity
public import PaperLib.Topology.MetricSpace.GromovBoundary.VisualMetric
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

import PaperLib.GroupTheory.Geometric.Hyperbolic.RipsBoundaryDuality
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Homology at Infinity and Bestvina Boundary Duality

This module formalizes reduced homology and cohomology at infinity on exterior Rips complexes
$P_t(G_{> n})$, finite-shell concentration, locally finite Rips homology vanishing over finite
fields via Tychonoff compactness and Cantor diagonalization, and Bestvina--Mess boundary Steenrod
duality.

## Main definitions

- `Group.ripsExteriorHomologyBonding`, `Group.ReducedHomologyAtInfinity`,
  `Group.ripsExteriorCohomologyRestriction`, `Group.ReducedCohomologyAtInfinity`.

## Main results

- `Group.finite_reducedFiniteOrientedHomology_ripsExteriorComplex`,
  `Group.subsingleton_reducedHomologyAtInfinity_of_cohomology`,
  `Group.subsingleton_locallyFiniteHomology_ripsComplex_of_vanishingAtInfinity`,
  `Group.subsingleton_locallyFiniteHomology_ripsComplex_of_cohomologyAtInfinity`.
- `Group.uniformContinuous_smul_gromovBoundary_visualDist`,
  `Group.bestvina_steenrod_locallyFinite_iso`,
  `Group.nonempty_bestvinaLinearEquiv_of_finite`,
  `Group.isEmpty_bestvinaLinearEquiv_int_scale_one`.

## References

* M. Bestvina and G. Mess, *The boundary of negatively curved groups*, *J. Amer. Math. Soc.* **4**
  (1991), no. 3, 469--481, DOI: 10.2307/2939264, Proposition 1.2.
* M. Bestvina, *Local homology properties of boundaries of groups*, *Michigan Math. J.* **43**
  (1996), no. 1, 123--139, DOI: 10.1307/mmj/1029005393, Proposition 1.5.
* M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory*, Math. Sci. Res. Inst. Publ. 8,
  Springer (1987), 75--263, DOI: 10.1007/978-1-4613-9586-7_3.
-/

@[expose] public section

open Set Filter Topology

namespace Group

open AbstractSimplicialComplex

universe u v

/-! ### 2. Homology & Cohomology at Infinity and Locally Finite Vanishing over Finite Fields -/

section HomologyAtInfinityAndVanishing

variable {G : Type u} [Group G] {S : Set G}

/-- Inclusion `{g : G // m < d_S(1, g)} → {g : G // n < d_S(1, g)}` for `n ≤ m`. -/
def exteriorIncl {n m : ℕ} (hnm : n ≤ m) :
    { g : G // m < cayleyWordLength S g } → { g : G // n < cayleyWordLength S g } :=
  fun x ↦ ⟨x.1, lt_of_le_of_lt hnm x.2⟩

@[simp]
theorem exteriorIncl_val {n m : ℕ} (hnm : n ≤ m)
    (x : { g : G // m < cayleyWordLength S g }) :
    (exteriorIncl hnm x).1 = x.1 :=
  rfl

@[simp]
theorem exteriorIncl_refl (n : ℕ) :
    exteriorIncl (S := S) (le_rfl : n ≤ n) = id :=
  rfl

theorem exteriorIncl_injective {n m : ℕ} (hnm : n ≤ m) :
    Function.Injective (exteriorIncl (S := S) hnm) := by
  intro a b h
  dsimp only [exteriorIncl] at h
  exact Subtype.ext (Subtype.mk.inj h)

theorem exteriorIncl_maps_faces (hS : Group.IsFiniteSymmGenSet S) (t : ℝ) (ht : 0 < t)
    {n m : ℕ} (hnm : n ≤ m) :
    ∀ s ∈ (ripsExteriorComplex hS t ht m).faces,
      Finset.map ⟨exteriorIncl hnm, exteriorIncl_injective hnm⟩ s ∈
        (ripsExteriorComplex hS t ht n).faces := by
  intro s hs
  change s ∈ ripsExteriorComplex hS t ht m at hs
  change _ ∈ ripsExteriorComplex hS t ht n
  rw [mem_ripsExteriorComplex_iff] at hs ⊢
  refine ⟨hs.1.map, fun x hx y hy ↦ ?_⟩
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hy
  exact hs.2 x₀ hx₀ y₀ hy₀

/-- Bonding map `H̃_i(P_t(G_{> m}); R) →ₗ[R] H̃_i(P_t(G_{> n}); R)` induced by `n ≤ m`. -/
noncomputable def ripsExteriorHomologyBonding (hS : Group.IsFiniteSymmGenSet S)
    (t : ℝ) (ht : 0 < t) (R : Type v) [Ring R] (i : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    (ripsExteriorComplex hS t ht m).ReducedFiniteOrientedHomology R i →ₗ[R]
      (ripsExteriorComplex hS t ht n).ReducedFiniteOrientedHomology R i :=
  Submodule.mapQ _ _
    (LinearMap.restrict
      (FiniteOrientedChain.pushforward (exteriorIncl_injective hnm)
        (exteriorIncl_maps_faces hS t ht hnm) R i)
      fun c hc ↦ by
        cases i with
        | zero =>
          change (ripsExteriorComplex hS t ht n).finiteOrientedAugmentation R _ = 0
          rw [finiteOrientedAugmentation_pushforward]; exact hc
        | succ q =>
          change (ripsExteriorComplex hS t ht n).finiteOrientedBoundary R q _ = 0
          rw [finiteOrientedBoundary_pushforward _ _
            (isLocallyFinite_ripsExteriorComplex hS t ht m)
            (isLocallyFinite_ripsExteriorComplex hS t ht n)]
          have hc0 : (ripsExteriorComplex hS t ht m).finiteOrientedBoundary R q c = 0 := hc
          rw [hc0, map_zero])
    (by
      rintro ⟨c, hc⟩ ⟨b, hb⟩
      exact ⟨FiniteOrientedChain.pushforward (exteriorIncl_injective hnm)
          (exteriorIncl_maps_faces hS t ht hnm) R (i + 1) b,
        (finiteOrientedBoundary_pushforward (exteriorIncl_injective hnm)
          (exteriorIncl_maps_faces hS t ht hnm)
          (isLocallyFinite_ripsExteriorComplex hS t ht m)
          (isLocallyFinite_ripsExteriorComplex hS t ht n) R i b).trans
          (congrArg (FiniteOrientedChain.pushforward (exteriorIncl_injective hnm)
            (exteriorIncl_maps_faces hS t ht hnm) R i) hb)⟩)

theorem ripsExteriorHomologyBonding_refl (hS : Group.IsFiniteSymmGenSet S)
    (t : ℝ) (ht : 0 < t) (R : Type v) [Ring R] (i n : ℕ) :
    ripsExteriorHomologyBonding hS t ht R i (le_rfl : n ≤ n) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  refine Submodule.Quotient.induction_on _ x fun ⟨c, hc⟩ ↦ ?_
  rw [ripsExteriorHomologyBonding, Submodule.mapQ_apply, LinearMap.id_apply]
  congr 1
  refine Subtype.ext ?_
  apply toLocallyFinite_injective (ripsExteriorComplex hS t ht n) R i
  change LocallyFiniteChain.pushforward _ _ R i _ = _
  have hid : (exteriorIncl (S := S) (le_rfl : n ≤ n)) = id := funext fun _ ↦ rfl
  rw [LocallyFiniteChain.pushforward_congr hid _ Function.injective_id _
    (fun s hs ↦ by simpa using hs), LocallyFiniteChain.pushforward_id]
  rfl

theorem ripsExteriorHomologyBonding_trans (hS : Group.IsFiniteSymmGenSet S)
    (t : ℝ) (ht : 0 < t) (R : Type v) [Ring R] (i : ℕ) {n m l : ℕ}
    (hnm : n ≤ m) (hml : m ≤ l) :
    ripsExteriorHomologyBonding hS t ht R i (hnm.trans hml) =
      (ripsExteriorHomologyBonding hS t ht R i hnm).comp
        (ripsExteriorHomologyBonding hS t ht R i hml) := by
  refine LinearMap.ext fun x ↦ ?_
  refine Submodule.Quotient.induction_on _ x fun ⟨c, hc⟩ ↦ ?_
  simp only [ripsExteriorHomologyBonding, LinearMap.comp_apply, Submodule.mapQ_apply]
  congr 1
  refine Subtype.ext ?_
  apply toLocallyFinite_injective (ripsExteriorComplex hS t ht n) R i
  change LocallyFiniteChain.pushforward _ _ R i _ =
    LocallyFiniteChain.pushforward _ _ R i (LocallyFiniteChain.pushforward _ _ R i _)
  rw [LocallyFiniteChain.pushforward_comp]
  exact LocallyFiniteChain.pushforward_congr (funext fun _ ↦ rfl) _ _ _ _ R i _

/-- Inverse-limit submodule of coherent threads in `∏_n H̃_i(P_t(G_{> n}); R)`. -/
noncomputable def reducedHomologyAtInfinitySubmodule (hS : Group.IsFiniteSymmGenSet S)
    (t : ℝ) (ht : 0 < t) (R : Type v) [Ring R] (i : ℕ) :
    Submodule R (∀ n : ℕ, (ripsExteriorComplex hS t ht n).ReducedFiniteOrientedHomology R i) where
  carrier := { s | ∀ ⦃n m : ℕ⦄ (hnm : n ≤ m),
    ripsExteriorHomologyBonding hS t ht R i hnm (s m) = s n }
  zero_mem' _ _ _ := map_zero _
  add_mem' ha hb _ _ h := by simp only [Pi.add_apply, map_add, ha h, hb h]
  smul_mem' r _ ha _ _ h := by simp only [Pi.smul_apply, map_smul, ha h]

/-- The `i`-th **reduced homology at infinity** `H̃_i^∞(P_t(G, S); R)`. -/
abbrev ReducedHomologyAtInfinity (hS : Group.IsFiniteSymmGenSet S)
    (t : ℝ) (ht : 0 < t) (R : Type v) [Ring R] (i : ℕ) : Type (max u v) :=
  reducedHomologyAtInfinitySubmodule hS t ht R i

/-- Contravariant restriction map `H̃^i(P_t(G_{> n}); R) →ₗ[R] H̃^i(P_t(G_{> m}); R)` (`n ≤ m`). -/
noncomputable def ripsExteriorCohomologyRestriction (hS : Group.IsFiniteSymmGenSet S)
    (t : ℝ) (ht : 0 < t) (R : Type v) [CommRing R] (i : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    (ripsExteriorComplex hS t ht n).ReducedFiniteOrientedCohomology R i →ₗ[R]
      (ripsExteriorComplex hS t ht m).ReducedFiniteOrientedCohomology R i :=
  let pf := fun p ↦ FiniteOrientedChain.pushforward (exteriorIncl_injective hnm)
    (exteriorIncl_maps_faces hS t ht hnm) R p
  Submodule.mapQ _ _
    (LinearMap.restrict (Module.Dual.transpose (pf i)) fun α hα ↦ by
      change (α.comp (pf i)).comp ((ripsExteriorComplex hS t ht m).finiteOrientedBoundary R i) = 0
      ext c
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [← finiteOrientedBoundary_pushforward _ _
        (isLocallyFinite_ripsExteriorComplex hS t ht m)
        (isLocallyFinite_ripsExteriorComplex hS t ht n)]
      exact LinearMap.congr_fun hα (pf (i + 1) c))
    (by
      cases i with
      | zero =>
        rintro ⟨α, hα⟩ hmem
        rw [Submodule.mem_comap]
        rw [mem_reducedFiniteOrientedCoboundaries_zero_iff, Submodule.mem_span_singleton] at hmem ⊢
        obtain ⟨r, hr⟩ := hmem
        refine ⟨r, LinearMap.ext fun c ↦ ?_⟩
        have hc := LinearMap.congr_fun hr (pf 0 c)
        simp only [LinearMap.smul_apply] at hc ⊢
        rwa [← finiteOrientedAugmentation_pushforward _ _ R c]
      | succ q =>
        rintro ⟨α, hα⟩ hmem
        rw [Submodule.mem_comap]
        rw [mem_reducedFiniteOrientedCoboundaries_succ_iff] at hmem ⊢
        obtain ⟨β, hβ⟩ := hmem
        refine ⟨β.comp (pf q), LinearMap.ext fun c ↦ ?_⟩
        have hc := LinearMap.congr_fun hβ (pf (q + 1) c)
        simp only [finiteOrientedCoboundary_apply, LinearMap.comp_apply] at hc ⊢
        rw [← finiteOrientedBoundary_pushforward _ _
          (isLocallyFinite_ripsExteriorComplex hS t ht m)
          (isLocallyFinite_ripsExteriorComplex hS t ht n)]
        exact hc)

theorem ripsExteriorCohomologyRestriction_refl (hS : Group.IsFiniteSymmGenSet S)
    (t : ℝ) (ht : 0 < t) (R : Type v) [CommRing R] (i n : ℕ) :
    ripsExteriorCohomologyRestriction hS t ht R i (le_rfl : n ≤ n) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  refine Submodule.Quotient.induction_on _ x fun ⟨α, hα⟩ ↦ ?_
  rw [ripsExteriorCohomologyRestriction, Submodule.mapQ_apply, LinearMap.id_apply]
  congr 1
  refine Subtype.ext (LinearMap.ext fun c ↦ ?_)
  change α (FiniteOrientedChain.pushforward _ _ R i c) = α c
  congr 1
  apply toLocallyFinite_injective (ripsExteriorComplex hS t ht n) R i
  change LocallyFiniteChain.pushforward _ _ R i _ = _
  have hid : (exteriorIncl (S := S) (le_rfl : n ≤ n)) = id := funext fun _ ↦ rfl
  rw [LocallyFiniteChain.pushforward_congr hid _ Function.injective_id _
    (fun s hs ↦ by simpa using hs), LocallyFiniteChain.pushforward_id]

theorem ripsExteriorCohomologyRestriction_trans (hS : Group.IsFiniteSymmGenSet S)
    (t : ℝ) (ht : 0 < t) (R : Type v) [CommRing R] (i : ℕ) {n m l : ℕ}
    (hnm : n ≤ m) (hml : m ≤ l) :
    ripsExteriorCohomologyRestriction hS t ht R i (hnm.trans hml) =
      (ripsExteriorCohomologyRestriction hS t ht R i hml).comp
        (ripsExteriorCohomologyRestriction hS t ht R i hnm) := by
  refine LinearMap.ext fun x ↦ ?_
  refine Submodule.Quotient.induction_on _ x fun ⟨α, hα⟩ ↦ ?_
  simp only [ripsExteriorCohomologyRestriction, LinearMap.comp_apply, Submodule.mapQ_apply]
  congr 1
  refine Subtype.ext (LinearMap.ext fun c ↦ ?_)
  change α (FiniteOrientedChain.pushforward _ _ R i c) =
    α (FiniteOrientedChain.pushforward _ _ R i (FiniteOrientedChain.pushforward _ _ R i c))
  congr 1
  apply toLocallyFinite_injective (ripsExteriorComplex hS t ht n) R i
  change LocallyFiniteChain.pushforward _ _ R i _ =
    LocallyFiniteChain.pushforward _ _ R i (LocallyFiniteChain.pushforward _ _ R i _)
  rw [LocallyFiniteChain.pushforward_comp]
  exact LocallyFiniteChain.pushforward_congr (funext fun _ ↦ rfl) _ _ _ _ R i _

/-- Direct-limit relation submodule inside `⨁_n H̃^i(P_t(G_{> n}); R)`. -/
noncomputable def reducedCohomologyAtInfinityRel (hS : Group.IsFiniteSymmGenSet S)
    (t : ℝ) (ht : 0 < t) (R : Type v) [CommRing R] (i : ℕ) :
    Submodule R (Π₀ n : ℕ, (ripsExteriorComplex hS t ht n).ReducedFiniteOrientedCohomology R i) :=
  Submodule.span R { z | ∃ (n m : ℕ) (hnm : n ≤ m)
    (x : (ripsExteriorComplex hS t ht n).ReducedFiniteOrientedCohomology R i),
      z = DFinsupp.single m (ripsExteriorCohomologyRestriction hS t ht R i hnm x) -
        DFinsupp.single n x }

/-- The `i`-th **reduced cohomology at infinity** `H̃^i_∞(P_t(G, S); R)` defined as the direct limit
`lim_→ H̃^i(P_t(G_{> n}); R)`. -/
abbrev ReducedCohomologyAtInfinity (hS : Group.IsFiniteSymmGenSet S)
    (t : ℝ) (ht : 0 < t) (R : Type v) [CommRing R] (i : ℕ) : Type (max u v) :=
  (Π₀ n : ℕ, (ripsExteriorComplex hS t ht n).ReducedFiniteOrientedCohomology R i) ⧸
    reducedCohomologyAtInfinityRel hS t ht R i

noncomputable instance instAddCommGroupReducedCohomologyAtInfinity
    (hS : Group.IsFiniteSymmGenSet S) (t : ℝ) (ht : 0 < t) (R : Type v) [CommRing R] (i : ℕ) :
    AddCommGroup (ReducedCohomologyAtInfinity hS t ht R i) :=
  Submodule.Quotient.addCommGroup _

noncomputable instance instModuleReducedCohomologyAtInfinity
    (hS : Group.IsFiniteSymmGenSet S) (t : ℝ) (ht : 0 < t) (R : Type v) [CommRing R] (i : ℕ) :
    Module R (ReducedCohomologyAtInfinity hS t ht R i) :=
  Submodule.Quotient.module _

private theorem exists_restriction_eq_zero_of_subsingleton_cohomologyAtInfinity
    (hS : Group.IsFiniteSymmGenSet S) (t : ℝ) (ht : 0 < t) (R : Type v) [CommRing R] (i : ℕ)
    (hvan : Subsingleton (ReducedCohomologyAtInfinity hS t ht R i)) (r : ℕ)
    (x : (ripsExteriorComplex hS t ht r).ReducedFiniteOrientedCohomology R i) :
    ∃ (m : ℕ) (hrm : r ≤ m), ripsExteriorCohomologyRestriction hS t ht R i hrm x = 0 := by
  classical
  let M := fun n ↦ (ripsExteriorComplex hS t ht n).ReducedFiniteOrientedCohomology R i
  let res0 : ∀ n m : ℕ, M n →ₗ[R] M m := fun n m ↦
    if h : n ≤ m then ripsExteriorCohomologyRestriction hS t ht R i h else 0
  let evalAt : ∀ M₀ : ℕ, (Π₀ n : ℕ, M n) →ₗ[R] M M₀ := fun M₀ ↦
    DFinsupp.lsum R (fun n ↦ res0 n M₀)
  have hmem : DFinsupp.single r x ∈ reducedCohomologyAtInfinityRel hS t ht R i := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact Subsingleton.elim _ 0
  have hev : ∃ N : ℕ, ∀ M₀ : ℕ, N ≤ M₀ → evalAt M₀ (DFinsupp.single r x) = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro z ⟨n, m, hnm, y, rfl⟩
      refine ⟨m, fun M₀ hmM₀ ↦ ?_⟩
      simp only [evalAt, map_sub, DFinsupp.lsum_single, res0]
      rw [dite_eq_left hmM₀, dite_eq_left (hnm.trans hmM₀),
        ripsExteriorCohomologyRestriction_trans hS t ht R i hnm hmM₀, LinearMap.comp_apply,
        sub_self]
    · exact ⟨0, fun M₀ _ ↦ map_zero (evalAt M₀)⟩
    · rintro z₁ z₂ _ _ ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
      exact ⟨max N₁ N₂, fun M₀ hM₀ ↦ by
        rw [map_add, h₁ M₀ ((le_max_left _ _).trans hM₀),
          h₂ M₀ ((le_max_right _ _).trans hM₀), add_zero]⟩
    · rintro a z _ ⟨N, hN⟩
      exact ⟨N, fun M₀ hM₀ ↦ by rw [map_smul, hN M₀ hM₀, smul_zero]⟩
  obtain ⟨N, hN⟩ := hev
  let m := max r N
  have hrm : r ≤ m := le_max_left r N
  have hm0 := hN m (le_max_right r N)
  simp only [evalAt, DFinsupp.lsum_single, res0, dite_eq_left hrm] at hm0
  exact ⟨m, hrm, hm0⟩

private theorem exteriorToGlobalMapsFaces (hS : Group.IsFiniteSymmGenSet S) (t : ℝ) (ht : 0 < t)
    (r : ℕ) :
    ∀ s ∈ (ripsExteriorComplex hS t ht r).faces,
      Finset.map ⟨Subtype.val, Subtype.val_injective⟩ s ∈ (ripsComplex hS t ht).faces := by
  intro s hs
  change s ∈ ripsExteriorComplex hS t ht r at hs
  change _ ∈ ripsComplex hS t ht
  rw [mem_ripsExteriorComplex_iff] at hs
  rw [mem_ripsComplex_iff]
  refine ⟨hs.1.map, fun x hx y hy ↦ ?_⟩
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hy
  exact hs.2 x₀ hx₀ y₀ hy₀

/-- **Finite-Shell Concentration**: over a finite ring `R` and at scale `t > 4δ + 4`, every
reduced exterior homology group `H̃_i(P_t(G_{> r}); R)` is finite (`Finite`). -/
theorem finite_reducedFiniteOrientedHomology_ripsExteriorComplex
    (hS : Group.IsFiniteSymmGenSet S) {δ t : ℝ} {ht : 0 < t}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (R : Type v) [Ring R] [Finite R] (r i : ℕ) :
    Finite ((ripsExteriorComplex hS t ht r).ReducedFiniteOrientedHomology R i) := by
  classical
  let Er := ripsExteriorComplex hS t ht r
  let K := ripsComplex hS t ht
  let T : ℕ := ⌊t⌋₊ + 1
  let shellSimplices : Set (Er.OrientedSimplex i) :=
    { σ | ∀ v ∈ σ.face.1.1, cayleyWordLength S v.1 ≤ r + T }
  have hshellVerts : { v : { g : G // r < cayleyWordLength S g } |
      cayleyWordLength S v.1 ≤ r + T }.Finite := by
    have hb : (@Metric.closedBall G hS.wordMetricSpace.toPseudoMetricSpace 1 (r + T : ℕ)).Finite :=
      hS.finite_closedBall_wordMetricSpace 1 (r + T : ℕ)
    refine (hb.preimage Subtype.val_injective.injOn).subset fun v hv ↦ ?_
    change @dist G hS.wordMetricSpace.toDist v.1 1 ≤ ((r + T : ℕ) : ℝ)
    rw [hS.wordMetricSpace_dist, hS.cayleyWordDist_comm, cayleyWordDist_one_left]
    exact_mod_cast hv
  have hshellFaces : { c : Er.RealizationCell i |
      ∀ v ∈ c.1.1, cayleyWordLength S v.1 ≤ r + T }.Finite := by
    let Fv := hshellVerts.toFinset
    have hsub : ∀ c : Er.RealizationCell i,
        (∀ v ∈ c.1.1, cayleyWordLength S v.1 ≤ r + T) → c.1.1 ∈ Fv.powerset := fun c hc ↦
      Finset.mem_powerset.mpr fun v hv ↦ hshellVerts.mem_toFinset.mpr (hc v hv)
    refine (Fv.powerset.finite_toSet.preimage
      (fun c₁ _ c₂ _ h ↦ Subtype.ext (Subtype.ext h))).subset fun c hc ↦ hsub c hc
  have hshellFin : shellSimplices.Finite := by
    let ω := Classical.choice (Er.nonempty_orientationChoice i)
    by_cases hi : 1 ≤ i
    · refine ((hshellFaces.image ω.simplex).union
        (hshellFaces.image fun c ↦ (ω.simplex c).opposite hi)).subset fun σ hσ ↦ ?_
      rcases eq_or_isOpposite_orientationChoice_simplex ω σ with heq | hopp
      · exact Or.inl ⟨σ.face, hσ, heq.symm⟩
      · exact Or.inr ⟨σ.face, hσ, ((OrientedSimplex.isOpposite_iff_eq_opposite hi _ _).mp
          hopp.symm).symm⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      refine (hshellFaces.image ω.simplex).subset fun σ hσ ↦
        ⟨σ.face, hσ, orientedSimplex_zero_eq_of_face rfl⟩
  let _ : Finite shellSimplices := hshellFin.to_subtype
  have hsurj : ∃ f : (shellSimplices → R) → Er.ReducedFiniteOrientedHomology R i,
      Function.Surjective f := by
    suffices hrep : ∀ x : Er.ReducedFiniteOrientedHomology R i,
        ∃ z : Er.reducedFiniteOrientedCycles R i,
          Submodule.Quotient.mk z = x ∧ ∀ σ ∉ shellSimplices, z.1 σ = 0 by
      choose zrep hz_eq hz_supp using hrep
      have hinj : Function.Injective
          (fun x : Er.ReducedFiniteOrientedHomology R i ↦
            fun s : shellSimplices ↦ (zrep x).1 s.1) := by
        intro x₁ x₂ hfun
        have heq_z : zrep x₁ = zrep x₂ := Subtype.ext (FiniteOrientedChain.ext fun σ ↦ by
          by_cases hσ : σ ∈ shellSimplices
          · exact congrFun hfun ⟨σ, hσ⟩
          · rw [hz_supp x₁ σ hσ, hz_supp x₂ σ hσ])
        rw [← hz_eq x₁, ← hz_eq x₂, heq_z]
      exact ⟨Function.invFun (fun x s ↦ (zrep x).1 s.1),
        Function.invFun_surjective hinj⟩
    intro x
    refine Submodule.Quotient.induction_on _ x fun ⟨z, hz⟩ ↦ ?_
    let pf := fun p ↦ FiniteOrientedChain.pushforward Subtype.val_injective
      (exteriorToGlobalMapsFaces hS t ht r) R p
    have hzK : pf i z ∈ K.reducedFiniteOrientedCycles R i := by
      cases i with
      | zero =>
        change K.finiteOrientedAugmentation R (pf 0 z) = 0
        rw [finiteOrientedAugmentation_pushforward]; exact hz
      | succ q =>
        change K.finiteOrientedBoundary R q (pf (q + 1) z) = 0
        rw [finiteOrientedBoundary_pushforward _ _
          (isLocallyFinite_ripsExteriorComplex hS t ht r)
          (isLocallyFinite_ripsComplex hS t ht)]
        have hz0 : Er.finiteOrientedBoundary R q z = 0 := hz
        rw [hz0, map_zero]
    obtain ⟨w, hw⟩ := exists_ripsComplex_boundary_of_reducedCycle hS hδ ht_scale R i (pf i z) hzK
    let wOut : Er.FiniteOrientedChain R (i + 1) :=
      { toFun := fun σ ↦
          w (OrientedSimplex.mapInjective Subtype.val_injective
            (exteriorToGlobalMapsFaces hS t ht r) σ)
        map_opposite' := fun {σ σ'} hopp ↦ by
          have hi1 : 1 ≤ i + 1 := by omega
          rw [(OrientedSimplex.isOpposite_iff_eq_opposite hi1 σ σ').mp hopp]
          have hmo : OrientedSimplex.mapInjective Subtype.val_injective
              (exteriorToGlobalMapsFaces hS t ht r) (σ.opposite hi1) =
            (OrientedSimplex.mapInjective Subtype.val_injective
              (exteriorToGlobalMapsFaces hS t ht r) σ).opposite hi1 := by
            obtain ⟨o, ho⟩ := σ.exists_ofOrdering
            rw [← ho, ofOrdering_eq_ofMap, OrientedSimplex.opposite_ofMap, mapInjective_ofMap,
              mapInjective_ofMap, OrientedSimplex.opposite_ofMap]; rfl
          rw [hmo]
          exact w.map_opposite ((OrientedSimplex.isOpposite_iff_eq_opposite hi1 _ _).mpr rfl)
        finite_support' := by
          refine (w.finite_support.preimage ?_).subset fun σ hσ ↦ hσ
          intro σ₁ _ σ₂ _ h
          obtain ⟨o₁, ho₁⟩ := σ₁.exists_ofOrdering
          obtain ⟨o₂, ho₂⟩ := σ₂.exists_ofOrdering
          rw [← ho₁, ← ho₂, ofOrdering_eq_ofMap, ofOrdering_eq_ofMap] at h ⊢
          rw [mapInjective_ofMap, mapInjective_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff] at h
          obtain ⟨π, hπ, hcomp⟩ := h
          rw [OrientedSimplex.ofMap_eq_ofMap_iff]
          exact ⟨π, hπ, funext fun j ↦ Subtype.ext (congrFun hcomp j)⟩ }
    let z' : Er.FiniteOrientedChain R i := z - Er.finiteOrientedBoundary R i wOut
    have hz'_cyc : z' ∈ Er.reducedFiniteOrientedCycles R i := by
      refine Submodule.sub_mem _ hz ?_
      cases i with
      | zero => exact finiteOrientedAugmentation_comp_boundary Er R wOut
      | succ q =>
        exact LinearMap.congr_fun
          (Er.finiteOrientedBoundary_comp_finiteOrientedBoundary R q) wOut
    refine ⟨⟨z', hz'_cyc⟩, ?_, fun σ hσ ↦ ?_⟩
    · rw [Submodule.Quotient.eq]
      refine ⟨-wOut, ?_⟩
      change Er.finiteOrientedBoundary R i (-wOut) = z' - z
      dsimp only [z']; rw [map_neg]; abel
    · have hbig : ∃ v₀ ∈ σ.face.1.1, r + T < cayleyWordLength S v₀.1 := by
        by_contra hall; push Not at hall; exact hσ hall
      obtain ⟨v₀, hv₀, hv₀_gt⟩ := hbig
      let σK := OrientedSimplex.mapInjective Subtype.val_injective
        (exteriorToGlobalMapsFaces hS t ht r) σ
      have hz_eq_bd : z σ = (K.finiteOrientedBoundary R i w) σK := by
        have hpz : pf i z σK = z σ :=
          LocallyFiniteChain.pushforward_apply_mapInjective Subtype.val_injective
            (exteriorToGlobalMapsFaces hS t ht r) (z.toLocallyFinite Er R i) σ
        rw [← hpz, ← hw]
      change z σ - (Er.finiteOrientedBoundary R i wOut) σ = 0
      rw [hz_eq_bd, sub_eq_zero]
      let ωK := Classical.choice (K.nonempty_orientationChoice (i + 1))
      let ωEr := Classical.choice (Er.nonempty_orientationChoice (i + 1))
      rw [K.finiteOrientedBoundary_apply R ωK w σK,
        Er.finiteOrientedBoundary_apply R ωEr wOut σ]
      have hall_in_Er : ∀ s : K.RealizationCell (i + 1), σK.face.1.1 ⊆ s.1.1 →
          ∀ g ∈ s.1.1, r < cayleyWordLength S g := by
        intro s hsub g hg
        have hv₀K : v₀.1 ∈ σK.face.1.1 := by
          rw [mapInjective_face_val]
          exact Finset.mem_map.mpr ⟨v₀, hv₀, rfl⟩
        have hd_lt : (cayleyWordDist S v₀.1 g : ℝ) < t :=
          (mem_ripsComplex_iff hS).mp s.1.2 |>.2 v₀.1 (hsub hv₀K) g hg
        have hd_le : cayleyWordDist S v₀.1 g ≤ T := by
          dsimp only [T]
          have h1 : (cayleyWordDist S v₀.1 g : ℝ) < (⌊t⌋₊ : ℝ) + 1 :=
            hd_lt.trans (Nat.lt_floor_add_one t)
          exact_mod_cast h1.le
        have htri := hS.cayleyWordDist_triangle 1 g v₀.1
        rw [cayleyWordDist_one_left, cayleyWordDist_one_left,
          hS.cayleyWordDist_comm g v₀.1] at htri
        omega
      let liftS : ∀ s : K.RealizationCell (i + 1), σK.face.1.1 ⊆ s.1.1 →
          Er.RealizationCell (i + 1) := fun s hsub ↦
        ⟨⟨s.1.1.attach.map ⟨fun x ↦ (⟨x.1, hall_in_Er s hsub x.1 x.2⟩ :
            { g : G // r < cayleyWordLength S g }),
            by intro a b h; dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩, by
          rw [mem_ripsExteriorComplex_iff]
          have hsK := (mem_ripsComplex_iff hS).mp s.1.2
          refine ⟨hsK.1.attach.map, fun a ha b hb ↦ ?_⟩
          obtain ⟨a₀, _, rfl⟩ := Finset.mem_map.mp ha
          obtain ⟨b₀, _, rfl⟩ := Finset.mem_map.mp hb
          exact hsK.2 a₀.1 a₀.2 b₀.1 b₀.2⟩, by simp [s.2]⟩
      let S₁ := ((w.finite_support.image OrientedSimplex.face).toFinset).filter
        (fun s ↦ σK.face.1.1 ⊆ s.1.1)
      let S₂ := ((wOut.finite_support.image OrientedSimplex.face).toFinset).filter
        (fun s ↦ σ.face.1.1 ⊆ s.1.1)
      have hsum1 : (∑ s ∈ (w.finite_support.image OrientedSimplex.face).toFinset,
          ((orientedBoundarySimplex ⟨s, ωK s⟩) σK) • w ⟨s, ωK s⟩) =
        ∑ s ∈ S₁, ((orientedBoundarySimplex ⟨s, ωK s⟩) σK) • w ⟨s, ωK s⟩ := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot ↦ ?_).symm
        have hnsub : ¬ σK.face.1.1 ⊆ s.1.1 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hs, h⟩)
        rw [orientedBoundarySimplex_eq_zero_of_not_subset _ _ hnsub, zero_smul]
      have hsum2 : (∑ s ∈ (wOut.finite_support.image OrientedSimplex.face).toFinset,
          ((orientedBoundarySimplex ⟨s, ωEr s⟩) σ) • wOut ⟨s, ωEr s⟩) =
        ∑ s ∈ S₂, ((orientedBoundarySimplex ⟨s, ωEr s⟩) σ) • wOut ⟨s, ωEr s⟩ := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot ↦ ?_).symm
        have hnsub : ¬ σ.face.1.1 ⊆ s.1.1 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hs, h⟩)
        rw [orientedBoundarySimplex_eq_zero_of_not_subset _ _ hnsub, zero_smul]
      rw [hsum1, hsum2]
      symm
      refine Finset.sum_bij
        (fun s _ ↦ ⟨⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩ s.1.1,
          exteriorToGlobalMapsFaces hS t ht r s.1.1 s.1.2⟩, by simp [s.2]⟩)
        ?_ ?_ ?_ ?_
      · intro s hs
        obtain ⟨hs_mem, hs_sub⟩ := Finset.mem_filter.mp hs
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [Set.Finite.mem_toFinset] at hs_mem ⊢
          obtain ⟨η, hη, rfl⟩ := hs_mem
          refine ⟨OrientedSimplex.mapInjective Subtype.val_injective
            (exteriorToGlobalMapsFaces hS t ht r) η, hη, ?_⟩
          exact Subtype.ext (Subtype.ext (mapInjective_face_val _ _ η))
        · rw [mapInjective_face_val]
          exact Finset.map_subset_map.mpr hs_sub
      · intro s₁ _ s₂ _ h
        have hv := congrArg (fun q : K.RealizationCell (i + 1) ↦ q.1.1) h
        refine Subtype.ext (Subtype.ext ?_)
        ext x
        simpa using Finset.ext_iff.mp hv x.1
      · intro sK hsK
        obtain ⟨hsK_mem, hsK_sub⟩ := Finset.mem_filter.mp hsK
        let sEr := liftS sK hsK_sub
        refine ⟨sEr, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [Set.Finite.mem_toFinset] at hsK_mem ⊢
          obtain ⟨ξ, hξ, hξf⟩ := hsK_mem
          have hi1 : 1 ≤ i + 1 := by omega
          let η₀ := ωEr.simplex sEr
          let ξ₀ := OrientedSimplex.mapInjective Subtype.val_injective
            (exteriorToGlobalMapsFaces hS t ht r) η₀
          have hξ₀_face : ξ₀.face = sK := Subtype.ext (Subtype.ext (by
            dsimp only [ξ₀, η₀, sEr, liftS]
            rw [mapInjective_face_val]
            ext g
            simp only [OrientationChoice.simplex_face, Finset.mem_map, Finset.mem_attach, true_and]
            constructor
            · rintro ⟨y, ⟨x, hx⟩, rfl⟩
              have hxy : x.1 = y.1 := congrArg Subtype.val hx
              change y.1 ∈ sK.1.1
              exact hxy ▸ x.2
            · intro hg
              exact ⟨⟨g, hall_in_Er sK hsK_sub g hg⟩, ⟨⟨g, hg⟩, rfl⟩, rfl⟩))
          have hξ_ne : w ξ₀ ≠ 0 := by
            subst hξf
            rcases eq_or_isOpposite_orientationChoice_simplex
                (fun c ↦ if h : c = ξ.face then h ▸ ξ.orient else ωK c) ξ₀ with h1 | h1
            · simp only [OrientationChoice.simplex_def, hξ₀_face, dite_true] at h1
              rwa [h1]
            · simp only [OrientationChoice.simplex_def, hξ₀_face, dite_true] at h1
              intro h0
              have hopp : w ξ = -w ξ₀ := w.map_opposite h1
              rw [h0, neg_zero] at hopp
              exact hξ hopp
          exact ⟨η₀, hξ_ne, rfl⟩
        · intro x hx
          have hxK : x.1 ∈ σK.face.1.1 := by
            rw [mapInjective_face_val]
            exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
          dsimp only [sEr, liftS]
          rw [Finset.mem_map]
          exact ⟨⟨x.1, hsK_sub hxK⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
        · refine Subtype.ext (Subtype.ext ?_)
          dsimp only [sEr, liftS]
          ext g
          simp only [Finset.mem_map, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨y, ⟨x, hx⟩, rfl⟩
            have hxy : x.1 = y.1 := congrArg Subtype.val hx
            change y.1 ∈ sK.1.1
            exact hxy ▸ x.2
          · intro hg
            exact ⟨⟨g, hall_in_Er sK hsK_sub g hg⟩, ⟨⟨g, hg⟩, rfl⟩, rfl⟩
      · intro s _
        let η := (⟨s, ωEr s⟩ : Er.OrientedSimplex (i + 1))
        let ηK := OrientedSimplex.mapInjective Subtype.val_injective
          (exteriorToGlobalMapsFaces hS t ht r) η
        let sK : K.RealizationCell (i + 1) :=
          ⟨⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩ s.1.1,
            exteriorToGlobalMapsFaces hS t ht r s.1.1 s.1.2⟩, by simp [s.2]⟩
        have hηK_face : ηK.face = sK :=
          Subtype.ext (Subtype.ext (mapInjective_face_val _ _ η))
        have hbd_eq : (orientedBoundarySimplex η) σ = (orientedBoundarySimplex ηK) σK := by
          obtain ⟨o, ho⟩ := η.exists_ofOrdering
          have hoK : ηK = OrientedSimplex.ofMap K
              ((embOfOrdering o).trans ⟨Subtype.val, Subtype.val_injective⟩)
              (by rw [← Finset.map_map, univ_map_embOfOrdering]; exact sK.1.2) := by
            change OrientedSimplex.mapInjective _ _ η = _
            conv_lhs => rw [← ho]
            rw [ofOrdering_eq_ofMap, mapInjective_ofMap]
          have hface_j : ∀ j : Fin (i + 2),
              Finset.univ.map
                ((Fin.succAboveEmb j).trans
                  ((embOfOrdering o).trans ⟨Subtype.val, Subtype.val_injective⟩)) ∈ K :=
            fun j ↦ by
              have hmem := (OrientedSimplex.faceDelete Er η.face o j).face.1.2
              have hm := exteriorToGlobalMapsFaces hS t ht r _ hmem
              rwa [OrientedSimplex.faceDelete_def, OrientedSimplex.ofMap_face_val,
                Finset.map_map] at hm
          rw [← ho, orientedBoundarySimplex_ofOrdering, orientedBoundaryOrdering_def,
            hoK, orientedBoundarySimplex_ofMap K _ _ hface_j,
            OrientedChain.sum_apply, OrientedChain.sum_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [OrientedChain.zsmul_apply, OrientedChain.zsmul_apply]
          congr 1
          have hdel : OrientedSimplex.mapInjective Subtype.val_injective
              (exteriorToGlobalMapsFaces hS t ht r)
              (OrientedSimplex.faceDelete Er η.face o j) =
            OrientedSimplex.ofMap K
              ((Fin.succAboveEmb j).trans
                ((embOfOrdering o).trans ⟨Subtype.val, Subtype.val_injective⟩))
              (hface_j j) := by
            rw [OrientedSimplex.faceDelete_def, mapInjective_ofMap]
            rfl
          rw [← hdel]
          set δ := OrientedSimplex.faceDelete Er η.face o j
          by_cases h1 : σ = δ
          · subst h1; rw [elementaryChain_apply_self, elementaryChain_apply_self]
          · by_cases h2 : δ.IsOpposite σ
            · have hi_pos : 1 ≤ i := by
                by_contra h0
                have hi0 : i = 0 := by omega
                subst hi0
                exact OrientedSimplex.not_isOpposite_zero δ σ h2
              have h2K : (OrientedSimplex.mapInjective Subtype.val_injective
                  (exteriorToGlobalMapsFaces hS t ht r) δ).IsOpposite σK := by
                rw [OrientedSimplex.isOpposite_iff_eq_opposite hi_pos] at h2 ⊢
                dsimp only [σK]
                rw [h2]
                obtain ⟨oδ, hoδ⟩ := δ.exists_ofOrdering
                rw [← hoδ, ofOrdering_eq_ofMap, OrientedSimplex.opposite_ofMap,
                  mapInjective_ofMap, mapInjective_ofMap, OrientedSimplex.opposite_ofMap]
                rfl
              rw [elementaryChain_apply_of_isOpposite h2,
                elementaryChain_apply_of_isOpposite h2K]
            · have hne_f : σ.face ≠ δ.face := fun hf ↦ by
                exact h2 ⟨hf.symm, fun heq ↦ h1 heq.symm⟩
              have hne_fK : σK.face ≠ (OrientedSimplex.mapInjective Subtype.val_injective
                  (exteriorToGlobalMapsFaces hS t ht r) δ).face := fun hfK ↦ by
                apply hne_f
                have hv := congrArg (fun q : K.RealizationCell i ↦ q.1.1) hfK
                rw [mapInjective_face_val, mapInjective_face_val] at hv
                exact Subtype.ext (Subtype.ext (by
                  ext x; simpa using Finset.ext_iff.mp hv x.1))
              rw [elementaryChain_apply_of_ne_face hne_f,
                elementaryChain_apply_of_ne_face hne_fK]
        change ((orientedBoundarySimplex η) σ) • w ηK =
          ((orientedBoundarySimplex ⟨sK, ωK sK⟩) σK) • w ⟨sK, ωK sK⟩
        rw [hbd_eq]
        have hi1 : 1 ≤ i + 1 := by omega
        rcases eq_or_isOpposite_orientationChoice_simplex ωK ηK with heq | hopp
        · rw [hηK_face] at heq
          rw [heq]
          rfl
        · rw [hηK_face] at hopp
          have hopp' : ηK = (⟨sK, ωK sK⟩ : K.OrientedSimplex (i + 1)).opposite hi1 :=
            (OrientedSimplex.isOpposite_iff_eq_opposite hi1 (ωK.simplex sK) ηK).mp hopp.symm
          have hw_opp : w ((⟨sK, ωK sK⟩ : K.OrientedSimplex (i + 1)).opposite hi1) =
              -w ⟨sK, ωK sK⟩ :=
            w.map_opposite ((OrientedSimplex.isOpposite_iff_eq_opposite hi1 _ _).mpr rfl)
          rw [hopp', orientedBoundarySimplex_opposite (hp := hi1), OrientedChain.neg_apply,
            hw_opp, neg_smul, smul_neg, neg_neg]
  obtain ⟨f, hf⟩ := hsurj
  exact Finite.of_surjective f hf

/-- Over a finite field `k` and at scale `t > 4δ + 4`, vanishing of `H̃^i_∞(P_t(G, S); k)` implies
vanishing of `H̃_i^∞(P_t(G, S); k)`. -/
theorem subsingleton_reducedHomologyAtInfinity_of_cohomology
    (hS : Group.IsFiniteSymmGenSet S) {δ t : ℝ} {ht : 0 < t}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (k : Type v) [Field k] [Finite k] (i : ℕ)
    (hcoh : Subsingleton (ReducedCohomologyAtInfinity hS t ht k i)) :
    Subsingleton (ReducedHomologyAtInfinity hS t ht k i) := by
  classical
  refine ⟨fun s₁ s₂ ↦ Subtype.ext (funext fun r ↦ ?_)⟩
  suffices hkill : ∃ (M : ℕ) (hrM : r ≤ M),
      ∀ y : (ripsExteriorComplex hS t ht M).ReducedFiniteOrientedHomology k i,
        ripsExteriorHomologyBonding hS t ht k i hrM y = 0 by
    obtain ⟨M, hrM, hM⟩ := hkill
    rw [← s₁.2 hrM, ← s₂.2 hrM, hM (s₁.1 M), hM (s₂.1 M)]
  let Er := ripsExteriorComplex hS t ht r
  let Hr := Er.ReducedFiniteOrientedHomology k i
  have _ : Finite Hr :=
    finite_reducedFiniteOrientedHomology_ripsExteriorComplex hS hδ ht_scale k r i
  let DualHr := Module.Dual k Hr
  have hfinDual : Finite DualHr := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hper_func : ∀ φ : DualHr, ∃ (m : ℕ) (hrm : r ≤ m),
      ∀ y : (ripsExteriorComplex hS t ht m).ReducedFiniteOrientedHomology k i,
        φ (ripsExteriorHomologyBonding hS t ht k i hrm y) = 0 := by
    intro φ
    let φ0 : Er.reducedFiniteOrientedCycles k i →ₗ[k] k :=
      φ.comp (Submodule.mkQ (Er.reducedFiniteOrientedBoundaries k i))
    obtain ⟨α, hα⟩ := LinearMap.exists_extend φ0
    have hα_coc : α ∈ Er.reducedFiniteOrientedCocycles k i := by
      change α.comp (Er.finiteOrientedBoundary k i) = 0
      ext b
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      have hb_cyc : Er.finiteOrientedBoundary k i b ∈ Er.reducedFiniteOrientedCycles k i := by
        cases i with
        | zero => exact finiteOrientedAugmentation_comp_boundary Er k b
        | succ q =>
          exact LinearMap.congr_fun
            (Er.finiteOrientedBoundary_comp_finiteOrientedBoundary k q) b
      have hb_ext := LinearMap.congr_fun hα ⟨Er.finiteOrientedBoundary k i b, hb_cyc⟩
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, φ0] at hb_ext
      rw [hb_ext]
      have hb_mem : (⟨Er.finiteOrientedBoundary k i b, hb_cyc⟩ :
          Er.reducedFiniteOrientedCycles k i) ∈ Er.reducedFiniteOrientedBoundaries k i :=
        ⟨b, rfl⟩
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hb_mem, map_zero]
    obtain ⟨m, hrm, hm0⟩ := exists_restriction_eq_zero_of_subsingleton_cohomologyAtInfinity
      hS t ht k i hcoh r (Submodule.Quotient.mk ⟨α, hα_coc⟩)
    refine ⟨m, hrm, fun y ↦ ?_⟩
    refine Submodule.Quotient.induction_on _ y fun ⟨zy, hzy⟩ ↦ ?_
    have hres_cob : (ripsExteriorCohomologyRestriction hS t ht k i hrm
        (Submodule.Quotient.mk ⟨α, hα_coc⟩)) = 0 := hm0
    rw [ripsExteriorCohomologyRestriction, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero] at hres_cob
    let pf := FiniteOrientedChain.pushforward (exteriorIncl_injective hrm)
      (exteriorIncl_maps_faces hS t ht hrm) k i
    have hval' : φ (ripsExteriorHomologyBonding hS t ht k i hrm
        (Submodule.Quotient.mk ⟨zy, hzy⟩)) = α (pf zy) := by
      have hpf_cyc : pf zy ∈ Er.reducedFiniteOrientedCycles k i := by
        cases i with
        | zero =>
          change Er.finiteOrientedAugmentation k (pf zy) = 0
          rw [finiteOrientedAugmentation_pushforward]; exact hzy
        | succ q =>
          change Er.finiteOrientedBoundary k q (pf zy) = 0
          rw [finiteOrientedBoundary_pushforward _ _
            (isLocallyFinite_ripsExteriorComplex hS t ht m)
            (isLocallyFinite_ripsExteriorComplex hS t ht r)]
          have hzy0 : (ripsExteriorComplex hS t ht m).finiteOrientedBoundary k q zy = 0 := hzy
          rw [hzy0, map_zero]
      have hext := LinearMap.congr_fun hα ⟨pf zy, hpf_cyc⟩
      exact hext.symm
    rw [hval']
    cases i with
    | zero =>
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hres_cob
      have hc_app := LinearMap.congr_fun hc zy
      simp only [LinearMap.smul_apply] at hc_app
      have hzy0 : (ripsExteriorComplex hS t ht m).finiteOrientedAugmentation k zy = 0 := hzy
      rw [hzy0, smul_zero] at hc_app
      exact hc_app.symm
    | succ q =>
      obtain ⟨β, hβ⟩ := (mem_reducedFiniteOrientedCoboundaries_succ_iff _ _ _ _).mp hres_cob
      have hβ_app := LinearMap.congr_fun hβ zy
      rw [finiteOrientedCoboundary_apply] at hβ_app
      have hzy0 : (ripsExteriorComplex hS t ht m).finiteOrientedBoundary k q zy = 0 := hzy
      rw [hzy0, map_zero] at hβ_app
      exact hβ_app.symm
  choose mFunc hm_ge hm_zero using hper_func
  let Fdual : Finset DualHr := Set.Finite.toFinset (Set.finite_univ (α := DualHr))
  let M : ℕ := max r (Fdual.sup mFunc)
  have hrM : r ≤ M := le_max_left _ _
  refine ⟨M, hrM, fun y ↦ ?_⟩
  set x := ripsExteriorHomologyBonding hS t ht k i hrM y
  by_contra hx_ne
  obtain ⟨φ, -, hφx⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule k Hr) →ₗ[k] k) (by simp [hx_ne] : x ∉ (⊥ : Submodule k Hr)) (1 : k)
  have hmM : mFunc φ ≤ M :=
    (Finset.le_sup (Set.Finite.mem_toFinset _ |>.mpr (mem_univ φ))).trans (le_max_right _ _)
  have hx_eq : x = ripsExteriorHomologyBonding hS t ht k i (hm_ge φ)
      (ripsExteriorHomologyBonding hS t ht k i hmM y) := by
    rw [← LinearMap.comp_apply, ← ripsExteriorHomologyBonding_trans hS t ht k i (hm_ge φ) hmM]
  rw [hx_eq, hm_zero φ _] at hφx
  exact one_ne_zero hφx.symm

private theorem exists_eventual_bonding_zero_of_subsingleton_atInfinity
    (hS : Group.IsFiniteSymmGenSet S) {δ t : ℝ} {ht : 0 < t}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (R : Type v) [Ring R] [Finite R] (i : ℕ)
    (hvan : Subsingleton (ReducedHomologyAtInfinity hS t ht R i)) (r : ℕ) :
    ∃ (m : ℕ) (hrm : r ≤ m),
      ∀ y : (ripsExteriorComplex hS t ht m).ReducedFiniteOrientedHomology R i,
        ripsExteriorHomologyBonding hS t ht R i hrm y = 0 := by
  classical
  let A := fun n ↦ (ripsExteriorComplex hS t ht n).ReducedFiniteOrientedHomology R i
  have hfinA : ∀ n, Finite (A n) := fun n ↦
    finite_reducedFiniteOrientedHomology_ripsExteriorComplex hS hδ ht_scale R n i
  by_contra hnot
  push Not at hnot
  let _ : ∀ n, TopologicalSpace (A n) := fun _ ↦ ⊥
  have _ : ∀ n, DiscreteTopology (A n) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ n, T2Space (A n) := fun _ ↦ DiscreteTopology.toT2Space
  have _ : ∀ n, CompactSpace (A n) := fun _ ↦ Finite.compactSpace
  have _ : CompactSpace (∀ n : ℕ, A n) := Pi.compactSpace
  let C : ℕ → Set (∀ n : ℕ, A n) := fun N ↦
    { s | s r ≠ 0 ∧ ∀ n ≤ max r N,
      ripsExteriorHomologyBonding hS t ht R i (Nat.le_succ n) (s (n + 1)) = s n }
  have hanti : ∀ N, C (N + 1) ⊆ C N := fun N s ⟨hsr, hcoh⟩ ↦
    ⟨hsr, fun n hn ↦ hcoh n (hn.trans (max_le_max_left r (Nat.le_succ N)))⟩
  have hne : ∀ N, (C N).Nonempty := fun N ↦ by
    let M := max r N + 1
    obtain ⟨y, hy⟩ := hnot M (by omega)
    refine ⟨fun n ↦ if h : n ≤ M then ripsExteriorHomologyBonding hS t ht R i h y else 0,
      ?_, fun n hn ↦ ?_⟩
    · have hrM : r ≤ M := by omega
      dsimp only
      rw [dite_eq_left hrM]; exact hy
    · have hn1 : n + 1 ≤ M := by omega
      have hn0 : n ≤ M := by omega
      dsimp only
      rw [dite_eq_left hn1, dite_eq_left hn0, ← LinearMap.comp_apply,
        ← ripsExteriorHomologyBonding_trans hS t ht R i (Nat.le_succ n) hn1]
  have hcl : ∀ N, IsClosed (C N) := fun N ↦ by
    have hC_eq : C N = (fun p : ∀ n, A n ↦ p r) ⁻¹' {0}ᶜ ∩
        ⋂ (n : ℕ) (_ : n ≤ max r N),
          {s : ∀ k, A k | ripsExteriorHomologyBonding hS t ht R i (Nat.le_succ n)
            (s (n + 1)) = s n} := by
      ext s; simp [C]
    rw [hC_eq]
    refine ((isClosed_discrete ({0}ᶜ : Set (A r))).preimage (continuous_apply r)).inter
      (isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ ?_)
    exact isClosed_eq
      ((continuous_of_discreteTopology (f := ripsExteriorHomologyBonding hS t ht R i
        (Nat.le_succ n))).comp (continuous_apply (n + 1)))
      (continuous_apply n)
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hanti hne (hcl 0).isCompact hcl
  have hs0 := mem_iInter.mp hs 0
  have hstep : ∀ n : ℕ,
      ripsExteriorHomologyBonding hS t ht R i (Nat.le_succ n) (s (n + 1)) = s n := fun n ↦
    (mem_iInter.mp hs n).2 n (le_max_right r n)
  have hcoh_all : ∀ ⦃n m : ℕ⦄ (hnm : n ≤ m),
      ripsExteriorHomologyBonding hS t ht R i hnm (s m) = s n := by
    intro n m hnm
    refine Nat.le_induction ?_ ?_ m hnm
    · rw [ripsExteriorHomologyBonding_refl hS t ht R i n, LinearMap.id_apply]
    · intro k hnk ih
      rw [ripsExteriorHomologyBonding_trans hS t ht R i hnk (Nat.le_succ k),
        LinearMap.comp_apply, hstep k, ih]
  have heq0 : (⟨s, hcoh_all⟩ : ReducedHomologyAtInfinity hS t ht R i) = 0 :=
    Subsingleton.elim _ 0
  exact hs0.1 (congrFun (congrArg Subtype.val heq0) r)

private theorem exists_strictMono_const_subseq {β : Type*} [Finite β] (u : ℕ → β) :
    ∃ (φ : ℕ → ℕ) (y : β), StrictMono φ ∧ ∀ k : ℕ, u (φ k) = y := by
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber u
  have hunb : ∀ N : ℕ, ∃ m : ℕ, N < m ∧ u m = y := fun N ↦ by
    by_contra hbdd
    push Not at hbdd
    refine (Set.infinite_coe_iff.mp hy)
      ((Finset.range (N + 1)).finite_toSet.subset fun m hm ↦ ?_)
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hbdd m (by omega) hm
  choose nxt hnxt_gt hnxt_eq using hunb
  let φ : ℕ → ℕ := fun k ↦ Nat.recOn k (nxt 0) (fun _ prev ↦ nxt prev)
  have hφ_eq : ∀ k, u (φ k) = y := fun k ↦ by
    cases k with
    | zero => exact hnxt_eq 0
    | succ k' => exact hnxt_eq (φ k')
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnxt_gt (φ k)
  exact ⟨φ, y, hφ_mono, hφ_eq⟩

/-- **Locally Finite Rips Vanishing Theorem** (Claims 1--3 & Theorem 6 core): over a finite field
`k` (or any finite ring `R`) at scale `t > 4δ + 4`, if `H̃_i^∞(P_t(G, S); R)` vanishes, then
`H_{i+1}^{LF}(P_t(G, S); R)` vanishes (`Subsingleton`). -/
theorem subsingleton_locallyFiniteHomology_ripsComplex_of_vanishingAtInfinity
    (hS : Group.IsFiniteSymmGenSet S) {δ t : ℝ} {ht : 0 < t}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (R : Type v) [Ring R] [Finite R] (i : ℕ)
    (hvan : Subsingleton (ReducedHomologyAtInfinity hS t ht R i)) :
    Subsingleton (LocallyFiniteHomology
      (isLocallyFinite_ripsComplex hS t ht) R (i + 1)) := by
  classical
  let K := ripsComplex hS t ht
  let hK := isLocallyFinite_ripsComplex hS t ht
  let T : ℕ := ⌊t⌋₊ + 1
  refine ⟨fun x y ↦ ?_⟩
  refine Submodule.Quotient.induction_on _ x fun ⟨cx, hcx⟩ ↦ ?_
  refine Submodule.Quotient.induction_on _ y fun ⟨cy, hcy⟩ ↦ ?_
  change (Submodule.Quotient.mk (⟨cx, hcx⟩ : locallyFiniteCycles hK R (i + 1)) : _ ⧸ _) =
    Submodule.Quotient.mk (⟨cy, hcy⟩ : locallyFiniteCycles hK R (i + 1))
  rw [Submodule.Quotient.eq]
  set c : K.LocallyFiniteChain R (i + 1) := cx - cy
  have hc_cyc : locallyFiniteBoundary hK R i c = 0 := by
    have h1 : locallyFiniteBoundary hK R i cx = 0 := hcx
    have h2 : locallyFiniteBoundary hK R i cy = 0 := hcy
    simp [c, map_sub, h1, h2]
  -- Truncation `c ∩ B̄(m)` on closed word-metric balls of radius `m`
  let trunc : ∀ m : ℕ, K.FiniteOrientedChain R (i + 1) := fun m ↦
    { toFun := fun σ ↦ if ∀ v ∈ σ.face.1.1, cayleyWordLength S v ≤ m then c σ else 0
      map_opposite' := fun {σ σ'} hopp ↦ by
        have hface : σ'.face = σ.face := hopp.1.symm
        by_cases hm : ∀ v ∈ σ.face.1.1, cayleyWordLength S v ≤ m
        · have hm' : ∀ v ∈ σ'.face.1.1, cayleyWordLength S v ≤ m := by rwa [hface]
          rw [ite_eq_left hm, ite_eq_left hm', c.map_opposite hopp]
        · have hm' : ¬ (∀ v ∈ σ'.face.1.1, cayleyWordLength S v ≤ m) := by rwa [hface]
          rw [ite_eq_right hm, ite_eq_right hm', neg_zero]
      finite_support' := by
        have hb : (@Metric.closedBall G hS.wordMetricSpace.toPseudoMetricSpace 1 m).Finite :=
          hS.finite_closedBall_wordMetricSpace 1 m
        have hfaces : { s : K.RealizationCell (i + 1) |
            ∀ v ∈ s.1.1, cayleyWordLength S v ≤ m }.Finite := by
          let Fb := hb.toFinset
          refine (Fb.powerset.finite_toSet.preimage
            (fun s₁ _ s₂ _ h ↦ Subtype.ext (Subtype.ext h))).subset fun s hs ↦
              Finset.mem_powerset.mpr fun v hv ↦ hb.mem_toFinset.mpr (by
                change @dist G hS.wordMetricSpace.toDist v 1 ≤ (m : ℝ)
                rw [hS.wordMetricSpace_dist, hS.cayleyWordDist_comm, cayleyWordDist_one_left]
                exact_mod_cast hs v hv)
        let ω := Classical.choice (K.nonempty_orientationChoice (i + 1))
        have hi1 : 1 ≤ i + 1 := by omega
        refine ((hfaces.image ω.simplex).union
          (hfaces.image fun s ↦ (ω.simplex s).opposite hi1)).subset fun σ hσ ↦ ?_
        rw [Function.mem_support] at hσ
        have hm : ∀ v ∈ σ.face.1.1, cayleyWordLength S v ≤ m := by
          by_contra hn; rw [ite_eq_right hn] at hσ; exact hσ rfl
        rcases eq_or_isOpposite_orientationChoice_simplex ω σ with heq | hopp
        · exact Or.inl ⟨σ.face, hm, heq.symm⟩
        · exact Or.inr ⟨σ.face, hm,
            ((OrientedSimplex.isOpposite_iff_eq_opposite hi1 _ _).mp hopp.symm).symm⟩ }
  -- Claim 1: `∂ (c ∩ B̄(m))` vanishes on every `i`-simplex meeting `B̄(m - T)`
  have htrunc_bd_vanish : ∀ (m : ℕ) (τ : K.OrientedSimplex i),
      (∃ u ∈ τ.face.1.1, cayleyWordLength S u + T ≤ m) →
        K.finiteOrientedBoundary R i (trunc m) τ = 0 := by
    intro m τ ⟨u₀, hu₀, hu₀_le⟩
    have hall_le : ∀ s : K.RealizationCell (i + 1), τ.face.1.1 ⊆ s.1.1 →
        ∀ w ∈ s.1.1, cayleyWordLength S w ≤ m := by
      intro s hsub w hw
      have hd_lt : (cayleyWordDist S u₀ w : ℝ) < t :=
        (mem_ripsComplex_iff hS).mp s.1.2 |>.2 u₀ (hsub hu₀) w hw
      have hd_le : cayleyWordDist S u₀ w ≤ T := by
        dsimp only [T]
        have h1 : (cayleyWordDist S u₀ w : ℝ) < (⌊t⌋₊ : ℝ) + 1 :=
          hd_lt.trans (Nat.lt_floor_add_one t)
        exact_mod_cast h1.le
      have htri := hS.cayleyWordDist_triangle 1 u₀ w
      rw [cayleyWordDist_one_left, cayleyWordDist_one_left] at htri
      omega
    have heq_lf : K.finiteOrientedBoundary R i (trunc m) τ =
        locallyFiniteBoundary hK R i c τ := by
      let ω := Classical.choice (K.nonempty_orientationChoice (i + 1))
      rw [← FiniteOrientedChain.toLocallyFinite_apply (K.finiteOrientedBoundary R i (trunc m)) τ,
        toLocallyFinite_finiteOrientedBoundary hK R i,
        locallyFiniteBoundary_apply hK R ω, locallyFiniteBoundary_apply hK R ω]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hsub : τ.face.1.1 ⊆ s.1.1
      · have hm : ∀ w ∈ (⟨s, ω s⟩ : K.OrientedSimplex (i + 1)).face.1.1,
            cayleyWordLength S w ≤ m := hall_le s hsub
        change _ • (if _ then c ⟨s, ω s⟩ else 0) = _ • c ⟨s, ω s⟩
        rw [ite_eq_left hm]
      · rw [orientedBoundarySimplex_eq_zero_of_not_subset _ _ hsub, zero_smul, zero_smul]
    rw [heq_lf, hc_cyc]; rfl
  -- Step 2: Construct finite `(i + 2)`-fillings `fill n` agreeing with `c` on `B̄(n)`
  have hex_fill : ∀ n : ℕ, ∃ b : K.FiniteOrientedChain R (i + 2),
      ∀ τ : K.OrientedSimplex (i + 1),
        (∀ v ∈ τ.face.1.1, cayleyWordLength S v ≤ n) →
          K.finiteOrientedBoundary R (i + 1) b τ = c τ := by
    intro n
    obtain ⟨m₀, hm₀_ge, hm₀_kill⟩ :=
      exists_eventual_bonding_zero_of_subsingleton_atInfinity hS hδ ht_scale R i hvan (n + T)
    let m := m₀ + T + 1
    let zK := K.finiteOrientedBoundary R i (trunc m)
    have hzK_out : ∀ τ : K.OrientedSimplex i, zK τ ≠ 0 →
        ∀ v ∈ τ.face.1.1, m₀ < cayleyWordLength S v := by
      intro τ hnz v hv
      by_contra hle
      push Not at hle
      exact hnz (htrunc_bd_vanish m τ ⟨v, hv, by omega⟩)
    let Em₀ := ripsExteriorComplex hS t ht m₀
    let zEm₀ : Em₀.FiniteOrientedChain R i :=
      { toFun := fun σ ↦ zK (OrientedSimplex.mapInjective Subtype.val_injective
          (exteriorToGlobalMapsFaces hS t ht m₀) σ)
        map_opposite' := fun {σ σ'} hopp ↦ by
          by_cases hi1 : 1 ≤ i
          · rw [(OrientedSimplex.isOpposite_iff_eq_opposite hi1 σ σ').mp hopp]
            have hmo : OrientedSimplex.mapInjective Subtype.val_injective
                (exteriorToGlobalMapsFaces hS t ht m₀) (σ.opposite hi1) =
              (OrientedSimplex.mapInjective Subtype.val_injective
                (exteriorToGlobalMapsFaces hS t ht m₀) σ).opposite hi1 := by
              obtain ⟨o, ho⟩ := σ.exists_ofOrdering
              rw [← ho, ofOrdering_eq_ofMap, OrientedSimplex.opposite_ofMap, mapInjective_ofMap,
                mapInjective_ofMap, OrientedSimplex.opposite_ofMap]; rfl
            rw [hmo]
            exact zK.map_opposite ((OrientedSimplex.isOpposite_iff_eq_opposite hi1 _ _).mpr rfl)
          · have hi0 : i = 0 := by omega
            subst hi0
            exact (OrientedSimplex.not_isOpposite_zero σ σ' hopp).elim
        finite_support' := by
          refine (zK.finite_support.preimage ?_).subset fun σ hσ ↦ hσ
          intro σ₁ _ σ₂ _ h
          obtain ⟨o₁, ho₁⟩ := σ₁.exists_ofOrdering
          obtain ⟨o₂, ho₂⟩ := σ₂.exists_ofOrdering
          rw [← ho₁, ← ho₂, ofOrdering_eq_ofMap, ofOrdering_eq_ofMap] at h ⊢
          rw [mapInjective_ofMap, mapInjective_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff] at h
          obtain ⟨π, hπ, hcomp⟩ := h
          rw [OrientedSimplex.ofMap_eq_ofMap_iff]
          exact ⟨π, hπ, funext fun j ↦ Subtype.ext (congrFun hcomp j)⟩ }
    have hpf_zEm₀ : FiniteOrientedChain.pushforward Subtype.val_injective
        (exteriorToGlobalMapsFaces hS t ht m₀) R i zEm₀ = zK := by
      ext τ
      by_cases hex : ∃ σ : Em₀.OrientedSimplex i,
          OrientedSimplex.mapInjective Subtype.val_injective
            (exteriorToGlobalMapsFaces hS t ht m₀) σ = τ
      · obtain ⟨σ, rfl⟩ := hex
        exact LocallyFiniteChain.pushforward_apply_mapInjective _ _
          (zEm₀.toLocallyFinite Em₀ R i) σ
      · rw [show FiniteOrientedChain.pushforward _ _ R i zEm₀ τ = 0 from
          LocallyFiniteChain.pushforward_apply_of_not_exists _ _
            (zEm₀.toLocallyFinite Em₀ R i) τ hex]
        by_contra hnz
        obtain ⟨o, ho⟩ := τ.exists_ofOrdering
        let gEmb : Fin (i + 1) ↪ { g : G // m₀ < cayleyWordLength S g } :=
          ⟨fun j ↦ (⟨embOfOrdering o j, hzK_out τ (Ne.symm hnz) _ (o j).2⟩ :
              { g : G // m₀ < cayleyWordLength S g }),
            by intro a b h; dsimp only at h; exact (embOfOrdering o).injective (Subtype.mk.inj h)⟩
        have hgMem : Finset.univ.map gEmb ∈ Em₀ := by
          rw [mem_ripsExteriorComplex_iff]
          have hτK := (mem_ripsComplex_iff hS).mp τ.face.1.2
          refine ⟨Finset.univ_nonempty.map, fun a ha b hb ↦ ?_⟩
          obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp ha
          obtain ⟨j₂, _, rfl⟩ := Finset.mem_map.mp hb
          exact hτK.2 _ (o j₁).2 _ (o j₂).2
        refine hex ⟨OrientedSimplex.ofMap Em₀ gEmb hgMem, ?_⟩
        rw [mapInjective_ofMap, ← ho, ofOrdering_eq_ofMap]
        rfl
    have hzEm₀_cyc : zEm₀ ∈ Em₀.reducedFiniteOrientedCycles R i := by
      cases i with
      | zero =>
        change Em₀.finiteOrientedAugmentation R zEm₀ = 0
        rw [← finiteOrientedAugmentation_pushforward Subtype.val_injective
          (exteriorToGlobalMapsFaces hS t ht m₀) R zEm₀, hpf_zEm₀]
        exact finiteOrientedAugmentation_comp_boundary K R (trunc m)
      | succ q =>
        change Em₀.finiteOrientedBoundary R q zEm₀ = 0
        have hinj : Function.Injective
            (FiniteOrientedChain.pushforward Subtype.val_injective
              (exteriorToGlobalMapsFaces hS t ht m₀) R q) := by
          intro a₁ a₂ ha
          ext σ
          have h1 := congrArg (fun d : K.FiniteOrientedChain R q ↦
            d (OrientedSimplex.mapInjective Subtype.val_injective
              (exteriorToGlobalMapsFaces hS t ht m₀) σ)) ha
          have happ : ∀ a : Em₀.FiniteOrientedChain R q,
              FiniteOrientedChain.pushforward Subtype.val_injective
                (exteriorToGlobalMapsFaces hS t ht m₀) R q a
                (OrientedSimplex.mapInjective _ _ σ) = a σ :=
            fun a ↦ LocallyFiniteChain.pushforward_apply_mapInjective _ _
              (a.toLocallyFinite Em₀ R q) σ
          rwa [happ a₁, happ a₂] at h1
        apply hinj
        rw [map_zero, ← finiteOrientedBoundary_pushforward _ _
          (isLocallyFinite_ripsExteriorComplex hS t ht m₀) hK R q zEm₀, hpf_zEm₀]
        exact LinearMap.congr_fun (K.finiteOrientedBoundary_comp_finiteOrientedBoundary R q)
          (trunc m)
    have hbond0 := hm₀_kill (Submodule.Quotient.mk ⟨zEm₀, hzEm₀_cyc⟩)
    rw [ripsExteriorHomologyBonding, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero] at hbond0
    obtain ⟨dOut, hdOut⟩ := hbond0
    let dK := FiniteOrientedChain.pushforward Subtype.val_injective
      (exteriorToGlobalMapsFaces hS t ht (n + T)) R (i + 1) dOut
    have hdK_bd : K.finiteOrientedBoundary R i dK = zK := by
      dsimp only [dK]
      rw [finiteOrientedBoundary_pushforward _ _
        (isLocallyFinite_ripsExteriorComplex hS t ht (n + T)) hK R i dOut]
      have hd' : (ripsExteriorComplex hS t ht (n + T)).finiteOrientedBoundary R i dOut =
          FiniteOrientedChain.pushforward (exteriorIncl_injective hm₀_ge)
            (exteriorIncl_maps_faces hS t ht hm₀_ge) R i zEm₀ := hdOut
      rw [hd']
      apply toLocallyFinite_injective K R i
      rw [toLocallyFinite_pushforward, toLocallyFinite_pushforward,
        LocallyFiniteChain.pushforward_comp]
      have hcongr := LocallyFiniteChain.pushforward_congr (funext fun _ ↦ rfl)
        (Subtype.val_injective (p := fun g ↦ m₀ < cayleyWordLength S g))
        ((Subtype.val_injective (p := fun g ↦ n + T < cayleyWordLength S g)).comp
          (exteriorIncl_injective hm₀_ge))
        (exteriorToGlobalMapsFaces hS t ht m₀)
        (fun s hs ↦ exteriorToGlobalMapsFaces hS t ht m₀ s hs)
        R i (zEm₀.toLocallyFinite (ripsExteriorComplex hS t ht m₀) R i)
      exact hcongr.symm.trans ((toLocallyFinite_pushforward Subtype.val_injective
        (exteriorToGlobalMapsFaces hS t ht m₀) R i zEm₀).symm.trans
        (congrArg (FiniteOrientedChain.toLocallyFinite K R i) hpf_zEm₀))
    let cycN : K.FiniteOrientedChain R (i + 1) := trunc m - dK
    have hcycN : cycN ∈ K.reducedFiniteOrientedCycles R (i + 1) := by
      change K.finiteOrientedBoundary R i (trunc m - dK) = 0
      rw [map_sub, hdK_bd, sub_self]
    obtain ⟨bN, hbN⟩ := exists_ripsComplex_boundary_of_reducedCycle hS hδ ht_scale R (i + 1)
      cycN hcycN
    refine ⟨bN, fun τ hτ ↦ ?_⟩
    rw [hbN]
    change trunc m τ - dK τ = c τ
    have hm_le : ∀ v ∈ τ.face.1.1, cayleyWordLength S v ≤ m := fun v hv ↦ by
      have := hτ v hv; omega
    have htrunc_eq : trunc m τ = c τ := ite_eq_left hm_le
    have hdK_zero : dK τ = 0 := by
      refine LocallyFiniteChain.pushforward_apply_of_not_exists _ _
        (dOut.toLocallyFinite _ R (i + 1)) τ ?_
      rintro ⟨σ, rfl⟩
      obtain ⟨v, hv⟩ := σ.face.1.2.1
      have hvK : v.1 ∈ (OrientedSimplex.mapInjective Subtype.val_injective
          (exteriorToGlobalMapsFaces hS t ht (n + T)) σ).face.1.1 := by
        rw [mapInjective_face_val]; exact Finset.mem_map.mpr ⟨v, hv, rfl⟩
      have hle := hτ v.1 hvK
      have hgt := v.2
      omega
    rw [htrunc_eq, hdK_zero, sub_zero]
  choose fill hfill using hex_fill
  -- Claims 2 & 3: Cantor diagonalization over balls `B̄(r)`
  let ω₂ := Classical.choice (K.nonempty_orientationChoice (i + 2))
  let BallCells : ℕ → Type u := fun r ↦
    { s : K.RealizationCell (i + 2) // ∀ v ∈ s.1.1, cayleyWordLength S v ≤ r }
  have hfinBall : ∀ r, Finite (BallCells r) := fun r ↦ by
    have hb : (@Metric.closedBall G hS.wordMetricSpace.toPseudoMetricSpace 1 r).Finite :=
      hS.finite_closedBall_wordMetricSpace 1 r
    have hs : { s : K.RealizationCell (i + 2) |
        ∀ v ∈ s.1.1, cayleyWordLength S v ≤ r }.Finite := by
      let Fb := hb.toFinset
      refine (Fb.powerset.finite_toSet.preimage
        (fun s₁ _ s₂ _ h ↦ Subtype.ext (Subtype.ext h))).subset fun s hs ↦
          Finset.mem_powerset.mpr fun v hv ↦ hb.mem_toFinset.mpr (by
            change @dist G hS.wordMetricSpace.toDist v 1 ≤ (r : ℝ)
            rw [hS.wordMetricSpace_dist, hS.cayleyWordDist_comm, cayleyWordDist_one_left]
            exact_mod_cast hs v hv)
    exact hs.to_subtype
  let _ : ∀ r, Finite (BallCells r) := hfinBall
  have hex_step : ∀ (r : ℕ) (seq : ℕ → ℕ),
      ∃ (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ (k₁ k₂ : ℕ) (s : BallCells r),
        fill (seq (ψ k₁)) (ω₂.simplex s.1) = fill (seq (ψ k₂)) (ω₂.simplex s.1) := by
    intro r seq
    obtain ⟨ψ, g, hψ, hg⟩ := exists_strictMono_const_subseq
      (fun k : ℕ ↦ fun s : BallCells r ↦ fill (seq k) (ω₂.simplex s.1))
    exact ⟨ψ, hψ, fun k₁ k₂ s ↦ (congrFun (hg k₁) s).trans (congrFun (hg k₂) s).symm⟩
  choose ψStep hψ_mono hψ_const using hex_step
  let seqStage : ℕ → (ℕ → ℕ) := fun r ↦
    Nat.recOn r id (fun r' prev ↦ prev ∘ ψStep (r' + 1) prev)
  have hstage_mono : ∀ r, StrictMono (seqStage r) := fun r ↦ by
    induction r with
    | zero => exact strictMono_id
    | succ r' ih => exact ih.comp (hψ_mono (r' + 1) (seqStage r'))
  let diag : ℕ → ℕ := fun j ↦ seqStage j j
  have hdiag_ge : ∀ j, j ≤ diag j := fun j ↦ (hstage_mono j).id_le j
  have hstage_sub : ∀ r d : ℕ, ∃ idx : ℕ, seqStage (r + d) (r + d) = seqStage r idx := by
    intro r d
    induction d with
    | zero => exact ⟨r, rfl⟩
    | succ d' ih =>
      -- Every `seqStage m x` (`m ≥ r`) lies in the range of `seqStage r`
      exact (show ∀ x : ℕ, ∃ idx : ℕ, seqStage (r + (d' + 1)) x = seqStage r idx from by
        clear ih
        induction d' with
        | zero =>
          intro x
          exact ⟨ψStep (r + 1) (seqStage r) x, rfl⟩
        | succ d'' ih' =>
          intro x
          exact ih' (ψStep (r + (d'' + 1) + 1) (seqStage (r + (d'' + 1))) x))
        (r + (d' + 1))
  have hdiag_const : ∀ (r j : ℕ), r + 1 ≤ j → ∀ s : BallCells (r + 1),
      fill (diag j) (ω₂.simplex s.1) = fill (diag (r + 1)) (ω₂.simplex s.1) := by
    intro r j hj s
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨idx, hidx⟩ := hstage_sub (r + 1) d
    change fill (seqStage (r + 1 + d) (r + 1 + d)) (ω₂.simplex s.1) =
      fill (seqStage (r + 1) (r + 1)) (ω₂.simplex s.1)
    rw [hidx]
    exact hψ_const (r + 1) (seqStage r) idx (r + 1) s
  -- Limit chain `bLim : K.LocallyFiniteChain R (i + 2)`
  let cellRad : K.RealizationCell (i + 2) → ℕ := fun s ↦ s.1.1.sup (cayleyWordLength S) + 1
  let bLim : K.LocallyFiniteChain R (i + 2) :=
    { toFun := fun σ ↦
        ((elementaryChain (ω₂.simplex σ.face)) σ) •
          fill (diag (cellRad σ.face)) (ω₂.simplex σ.face)
      map_opposite' := fun {σ σ'} hopp ↦ by
        have hface : σ'.face = σ.face := hopp.1.symm
        rw [hface, (elementaryChain (ω₂.simplex σ.face)).map_opposite hopp, neg_smul] }
  have hbLim_agree : ∀ (s : K.RealizationCell (i + 2)) (j : ℕ),
      cellRad s ≤ j → bLim (ω₂.simplex s) = fill (diag j) (ω₂.simplex s) := by
    intro s j hj
    change ((elementaryChain (ω₂.simplex s)) (ω₂.simplex s)) •
      fill (diag (cellRad s)) (ω₂.simplex s) = fill (diag j) (ω₂.simplex s)
    rw [elementaryChain_apply_self, one_smul]
    let r0 := s.1.1.sup (cayleyWordLength S)
    have hrad : cellRad s = r0 + 1 := rfl
    rw [hrad] at hj ⊢
    exact (hdiag_const r0 j hj ⟨s, fun v hv ↦ le_trans (Finset.le_sup hv) (Nat.le_succ r0)⟩).symm
  -- Claim 3: `∂_{i+2} bLim = c`
  refine ⟨bLim, ?_⟩
  ext τ
  let S_cob := (hK.finite_coboundaryCells τ).toFinset
  let J := max (τ.face.1.1.sup (cayleyWordLength S)) (S_cob.sup cellRad)
  rw [locallyFiniteBoundary_apply hK R ω₂ bLim τ]
  have heq_sum : (∑ s ∈ S_cob, ((orientedBoundarySimplex ⟨s, ω₂ s⟩) τ) • bLim ⟨s, ω₂ s⟩) =
      ∑ s ∈ S_cob, ((orientedBoundarySimplex ⟨s, ω₂ s⟩) τ) • fill (diag J) ⟨s, ω₂ s⟩ := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsJ : cellRad s ≤ J := (Finset.le_sup hs).trans (le_max_right _ _)
    rw [show (⟨s, ω₂ s⟩ : K.OrientedSimplex (i + 2)) = ω₂.simplex s from rfl,
      hbLim_agree s J hsJ]
  have hbd_eq : locallyFiniteBoundary hK R (i + 1)
      ((fill (diag J)).toLocallyFinite K R (i + 2)) τ =
      ∑ s ∈ S_cob, ((orientedBoundarySimplex ⟨s, ω₂ s⟩) τ) • fill (diag J) ⟨s, ω₂ s⟩ :=
    locallyFiniteBoundary_apply hK R ω₂ ((fill (diag J)).toLocallyFinite K R (i + 2)) τ
  rw [heq_sum, ← hbd_eq, ← toLocallyFinite_finiteOrientedBoundary hK R (i + 1) (fill (diag J))]
  change K.finiteOrientedBoundary R (i + 1) (fill (diag J)) τ = c τ
  refine hfill (diag J) τ fun v hv ↦ ?_
  exact (Finset.le_sup hv).trans ((le_max_left _ _).trans (hdiag_ge J))

/-- **Cohomological Rips Vanishing Corollary**: over a finite field `k` at scale `t > 4δ + 4`,
if `H̃^i_∞(P_t(G, S); k)` vanishes, then `H_{i+1}^{LF}(P_t(G, S); k)` vanishes. -/
theorem subsingleton_locallyFiniteHomology_ripsComplex_of_cohomologyAtInfinity
    (hS : Group.IsFiniteSymmGenSet S) {δ t : ℝ} {ht : 0 < t}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) (k : Type v) [Field k] [Finite k] (i : ℕ)
    (hcoh : Subsingleton (ReducedCohomologyAtInfinity hS t ht k i)) :
    Subsingleton (LocallyFiniteHomology
      (isLocallyFinite_ripsComplex hS t ht) k (i + 1)) :=
  subsingleton_locallyFiniteHomology_ripsComplex_of_vanishingAtInfinity hS hδ ht_scale k i
    (subsingleton_reducedHomologyAtInfinity_of_cohomology hS hδ ht_scale k i hcoh)

end HomologyAtInfinityAndVanishing

/-! ### 3. Bestvina--Mess Boundary Steenrod Duality and Unconditional Base/Sharpness Cases -/

section BestvinaDuality

/-- Uniform continuity of left `G`-action on `(∂_∞(G, d_S), visualDist 1 a)` via compactness of
the Gromov boundary. -/
theorem uniformContinuous_smul_gromovBoundary_visualDist {G : Type u} [Group G] {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G)
    {δ : ℝ} (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    {a : ℝ} (ha : 0 < a) (haδ : 2 * a * δ ≤ Real.log 2) (g : G) :
    let _ : MetricSpace G := hS.wordMetricSpace
    let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
    let _ : MulAction G (Metric.GromovBoundary (1 : G)) :=
      @MulAction.instMulActionGromovBoundary G G _ hS.wordMetricSpace.toPseudoMetricSpace _
        hS.isIsometricSMul_wordMetricSpace (hG.isGromovHyperbolic hS) (1 : G)
    let mVis := Metric.metricSpaceOfVisualDist hδ (1 : G) ha haδ
    @UniformContinuous _ _ mVis.toUniformSpace mVis.toUniformSpace (g • ·) := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  let _ : IsIsometricSMul G G := hS.isIsometricSMul_wordMetricSpace
  have hcomp : CompactSpace (Metric.GromovBoundary (1 : G)) :=
    hS.compactSpace_gromovBoundary hG (1 : G)
  have hcont : Continuous (g • · : Metric.GromovBoundary (1 : G) → Metric.GromovBoundary (1 : G)) :=
    continuous_const_smul g
  let mVis := Metric.metricSpaceOfVisualDist hδ (1 : G) ha haδ
  have htop : mVis.toUniformSpace.toTopologicalSpace =
      Metric.instTopologicalSpaceGromovBoundary (1 : G) :=
    (Metric.isVisualMetric_visualDist hδ (1 : G) ha haδ).topologicalSpace_eq_of_metricSpace
  have hcomp' : @CompactSpace (Metric.GromovBoundary (1 : G))
      mVis.toUniformSpace.toTopologicalSpace := htop.symm ▸ hcomp
  have hcont' : @Continuous (Metric.GromovBoundary (1 : G)) (Metric.GromovBoundary (1 : G))
      mVis.toUniformSpace.toTopologicalSpace mVis.toUniformSpace.toTopologicalSpace (g • ·) :=
    htop.symm ▸ hcont
  exact @CompactSpace.uniformContinuous_of_continuous _ _
    mVis.toUniformSpace mVis.toUniformSpace hcomp' (g • ·) hcont'

/-- Base case of `bestvina_steenrod_locallyFinite_iso` proved unconditionally under
standard Lean axioms for every finite group `G`. -/
theorem nonempty_bestvinaLinearEquiv_of_finite {G : Type u} [Group G] [Finite G] {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G)
    {δ t : ℝ} (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) {a : ℝ} (ha : 0 < a) (haδ : 2 * a * δ ≤ Real.log 2)
    (R : Type v) [CommRing R] (i : ℕ) :
    let _ : MetricSpace G := hS.wordMetricSpace
    let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
    let _ : MulAction G (Metric.GromovBoundary (1 : G)) := @MulAction.instMulActionGromovBoundary
      G G _ hS.wordMetricSpace.toPseudoMetricSpace _ hS.isIsometricSMul_wordMetricSpace
      (hG.isGromovHyperbolic hS) (1 : G)
    let mVis := Metric.metricSpaceOfVisualDist hδ (1 : G) ha haδ
    let modBd : Module (MonoidAlgebra R G)
        (@Metric.ReducedSteenrodHomology.{u, v, u} (Metric.GromovBoundary (1 : G))
          mVis.toPseudoMetricSpace R _ i) :=
      @Metric.reducedSteenrodHomologyModuleOfUniformSMul.{u, v, u} G _
        (Metric.GromovBoundary (1 : G)) mVis.toPseudoMetricSpace _
        (uniformContinuous_smul_gromovBoundary_visualDist hS hG hδ ha haδ) R _ i
    let ht : 0 < t := pos_of_hyperbolic_scale hS hδ ht_scale
    let modRips : Module (MonoidAlgebra R G)
        (LocallyFiniteHomology (isLocallyFinite_ripsComplex hS t ht) R (i + 1)) :=
      locallyFiniteHomologyModuleMonoidAlgebra (ripsComplex_smul_mem hS t ht)
        (isLocallyFinite_ripsComplex hS t ht) R (i + 1)
    Nonempty (@LinearEquiv (MonoidAlgebra R G) (MonoidAlgebra R G) _ _ (RingHom.id _) (RingHom.id _)
      _ _ (@Metric.ReducedSteenrodHomology.{u, v, u} (Metric.GromovBoundary (1 : G))
        mVis.toPseudoMetricSpace R _ i)
      (LocallyFiniteHomology (isLocallyFinite_ripsComplex hS t ht) R (i + 1))
      _ _ modBd modRips) := by
  intro _ _ _ mVis modBd ht modRips
  have hEmptyBd : IsEmpty (Metric.GromovBoundary (1 : G)) := by
    refine ⟨fun ξ ↦ ?_⟩
    obtain ⟨u, hu, -⟩ := Metric.GromovBoundary.exists_rep ξ
    let F : Finset G := Set.Finite.toFinset (Set.finite_univ (α := G))
    let B : ℕ := F.sup (cayleyWordLength S)
    obtain ⟨N, hN⟩ := hu ((B : ℝ) + 1)
    have hprod := hN N le_rfl N le_rfl
    have hle : Metric.gromovProduct (1 : G) (u N) (u N) ≤ (B : ℝ) := by
      rw [Metric.gromovProduct_self, hS.wordMetricSpace_dist, cayleyWordDist_one_left]
      exact_mod_cast Finset.le_sup (Set.Finite.mem_toFinset _ |>.mpr (mem_univ (u N)))
    linarith
  have hSubBd : Subsingleton (@Metric.ReducedSteenrodHomology.{u, v, u}
      (Metric.GromovBoundary (1 : G)) mVis.toPseudoMetricSpace R _ i) :=
    @Metric.subsingleton_reducedSteenrodHomology_of_isEmpty.{u, v, u}
      (Metric.GromovBoundary (1 : G)) mVis.toPseudoMetricSpace hEmptyBd R _ i
  have hSubRips : Subsingleton
      (LocallyFiniteHomology (isLocallyFinite_ripsComplex hS t ht) R (i + 1)) := by
    have _ : Finite ((ripsComplex hS t ht).OrientedSimplex (i + 1)) :=
      OrientedSimplex.finite_of_finite_faces (ripsComplex hS t ht).faces.toFinite (i + 1)
    refine ⟨fun x y ↦ ?_⟩
    refine Submodule.Quotient.induction_on _ x fun ⟨cx, hcx⟩ ↦ ?_
    refine Submodule.Quotient.induction_on _ y fun ⟨cy, hcy⟩ ↦ ?_
    let hK := isLocallyFinite_ripsComplex hS t ht
    change (Submodule.Quotient.mk (⟨cx, hcx⟩ : locallyFiniteCycles hK R (i + 1)) : _ ⧸ _) =
      Submodule.Quotient.mk (⟨cy, hcy⟩ : locallyFiniteCycles hK R (i + 1))
    rw [Submodule.Quotient.eq]
    let dFin : (ripsComplex hS t ht).FiniteOrientedChain R (i + 1) :=
      { toFun := (cx - cy).toFun
        map_opposite' := (cx - cy).map_opposite'
        finite_support' := Set.toFinite _ }
    have hd_cyc : dFin ∈ (ripsComplex hS t ht).reducedFiniteOrientedCycles R (i + 1) := by
      change (ripsComplex hS t ht).finiteOrientedBoundary R i dFin = 0
      apply toLocallyFinite_injective (ripsComplex hS t ht) R i
      rw [toLocallyFinite_finiteOrientedBoundary (isLocallyFinite_ripsComplex hS t ht), map_zero]
      have h1 : locallyFiniteBoundary (isLocallyFinite_ripsComplex hS t ht) R i cx = 0 := hcx
      have h2 : locallyFiniteBoundary (isLocallyFinite_ripsComplex hS t ht) R i cy = 0 := hcy
      change locallyFiniteBoundary _ R i (cx - cy) = 0
      rw [map_sub, h1, h2, sub_self]
    obtain ⟨bFin, hbFin⟩ := exists_ripsComplex_boundary_of_reducedCycle hS hδ ht_scale R (i + 1)
      dFin hd_cyc
    refine ⟨bFin.toLocallyFinite _ R (i + 2), ?_⟩
    rw [← toLocallyFinite_finiteOrientedBoundary (isLocallyFinite_ripsComplex hS t ht), hbFin]
    rfl
  let _ := modBd; let _ := modRips
  exact ⟨{
    toFun := fun _ ↦ 0
    invFun := fun _ ↦ 0
    left_inv := fun z ↦ Subsingleton.elim _ z
    right_inv := fun z ↦ Subsingleton.elim _ z
    map_add' := fun _ _ ↦ (add_zero 0).symm
    map_smul' := fun _ _ ↦ (smul_zero _).symm }⟩

/-- **Bestvina--Mess Rips--Steenrod Boundary Duality** (M. Bestvina, *Local homology properties of
boundaries of groups*, Michigan Math. J. 43 (1996), no. 1, 123--139, DOI: 10.1307/mmj/1029005393,
Proposition 1.5; M. Bestvina and G. Mess, *The boundary of negatively curved groups*, J. Amer. Math.
Soc. 4 (1991), no. 3, 469--481, DOI: 10.2307/2939264, Proposition 1.2): for any word-hyperbolic
group `G` with finite symmetric generating set `S ∋ 1`, `δ`-hyperbolic word metric `d_S`, Rips scale
`t > 4δ + 4`, visual parameter `0 < a` with `2aδ ≤ log 2`, commutative ring `R`, and degree `i`,
reduced Steenrod homology `H̃_i^{st}(∂_∞(G, d_S); R)` is `R[G]`-linearly isomorphic to
`H_{i+1}^{LF}(P_t(G, S); R)`, proved unconditionally under standard Lean axioms. -/
theorem bestvina_steenrod_locallyFinite_iso {G : Type u} [Group G] {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G)
    {δ t : ℝ} (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) {a : ℝ} (ha : 0 < a) (haδ : 2 * a * δ ≤ Real.log 2)
    (R : Type v) [CommRing R] (i : ℕ) :
    let _ : MetricSpace G := hS.wordMetricSpace
    let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
    let _ : MulAction G (Metric.GromovBoundary (1 : G)) :=
      @MulAction.instMulActionGromovBoundary G G _ hS.wordMetricSpace.toPseudoMetricSpace _
        hS.isIsometricSMul_wordMetricSpace (hG.isGromovHyperbolic hS) (1 : G)
    let mVis := Metric.metricSpaceOfVisualDist hδ (1 : G) ha haδ
    let modBd : Module (MonoidAlgebra R G)
        (@Metric.ReducedSteenrodHomology.{u, v, u} (Metric.GromovBoundary (1 : G))
          mVis.toPseudoMetricSpace R _ i) :=
      @Metric.reducedSteenrodHomologyModuleOfUniformSMul.{u, v, u} G _
        (Metric.GromovBoundary (1 : G)) mVis.toPseudoMetricSpace _
        (uniformContinuous_smul_gromovBoundary_visualDist hS hG hδ ha haδ) R _ i
    let ht : 0 < t := pos_of_hyperbolic_scale hS hδ ht_scale
    let modRips : Module (MonoidAlgebra R G)
        (LocallyFiniteHomology (isLocallyFinite_ripsComplex hS t ht) R (i + 1)) :=
      locallyFiniteHomologyModuleMonoidAlgebra (ripsComplex_smul_mem hS t ht)
        (isLocallyFinite_ripsComplex hS t ht) R (i + 1)
    Nonempty (@LinearEquiv (MonoidAlgebra R G) (MonoidAlgebra R G) _ _ (RingHom.id _) (RingHom.id _)
      _ _ (@Metric.ReducedSteenrodHomology.{u, v, u} (Metric.GromovBoundary (1 : G))
        mVis.toPseudoMetricSpace R _ i)
      (LocallyFiniteHomology (isLocallyFinite_ripsComplex hS t ht) R (i + 1))
      _ _ modBd modRips) := by
  rcases finite_or_infinite G with _ | _
  · exact nonempty_bestvinaLinearEquiv_of_finite hS hG hδ ht_scale ha haδ R i
  · exact PaperLib.Group.nonempty_bestvinaLinearEquiv_of_infinite hS hG hδ ht_scale ha haδ
      (uniformContinuous_smul_gromovBoundary_visualDist hS hG hδ ha haδ) R i

/-- Sharpness witness for the Rips scale bound `t > 4δ + 4` on `Multiplicative ℤ`: at small scale
`t = 1`, `P_1(ℤ, intSymmGenSet)` is discrete (`0` `1`-simplices) so `H_1^{LF}(P_1(ℤ); R)` vanishes
(`Subsingleton`) over every commutative ring `R`, whereas `∂_∞ ℤ` has two distinct ends. -/
theorem isEmpty_bestvinaLinearEquiv_int_scale_one (R : Type v) [CommRing R] :
    let hS := Group.isFiniteSymmGenSet_intSymmGenSet
    let _ : MetricSpace (Multiplicative ℤ) := hS.wordMetricSpace
    Subsingleton (LocallyFiniteHomology
      (isLocallyFinite_ripsComplex hS 1 zero_lt_one) R 1) := by
  intro hS _
  have hEmpty1 : IsEmpty ((ripsComplex hS 1 zero_lt_one).OrientedSimplex 1) := by
    refine ⟨fun σ ↦ ?_⟩
    have hcard : σ.face.1.1.card = 2 := σ.face.2
    obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hcard
    have hd := (mem_ripsComplex_iff hS).mp σ.face.1.2 |>.2
      x (hpair ▸ Finset.mem_insert_self x {y})
      y (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hd0 : cayleyWordDist intSymmGenSet x y = 0 := by
      have : cayleyWordDist intSymmGenSet x y < 1 := by exact_mod_cast hd
      omega
    exact hxy ((hS.cayleyWordDist_eq_zero_iff x y).mp hd0)
  refine ⟨fun x y ↦ ?_⟩
  refine Submodule.Quotient.induction_on _ x fun ⟨cx, _⟩ ↦ ?_
  refine Submodule.Quotient.induction_on _ y fun ⟨cy, _⟩ ↦ ?_
  have heq : cx = cy := LocallyFiniteChain.ext fun σ ↦ hEmpty1.elim σ
  subst heq; rfl

end BestvinaDuality

end Group
