/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Nuclear
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Metrizable.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Separability, Hilbert Seminorm Sequences, and Dual Compactness for Nuclear Spaces

Properties of nuclear locally convex spaces and nuclear Fréchet spaces proved from local Banach
completions `Seminorm.LocalCompletion`, Hilbert seminorms `Seminorm.IsHilbert`, and Banach-space
nuclear operators `TauCeti.nuclearOperators`:

## Main definitions

- `PaperLib.Seminorm.strongDualPrecompCLM`: continuous linear precomposition embedding
  `StrongDual ℝ p.LocalCompletion →L[ℝ] StrongDual ℝ E` for a continuous seminorm `p`.

## Main results

- `PaperLib.IsNuclearSpace.separableSpace_localCompletion` and
  `PaperLib.IsNuclearSpace.secondCountableTopology_localCompletion`: every local Banach completion
  of a nuclear space over `[RCLike 𝕜]` is separable and second-countable.
- `PaperLib.IsNuclearSpace.secondCountableTopology_of_isFrechetSpace` and
  `PaperLib.IsNuclearSpace.separableSpace_of_isFrechetSpace`: every nuclear Fréchet space over
  `[RCLike 𝕜]` is second-countable and separable.
- `PaperLib.IsNuclearSpace.exists_monotone_hilbert_nuclear_seminorms_of_isFrechetSpace`: every
  nuclear Fréchet space admits a monotone generating sequence of Hilbert seminorms with nuclear
  linking maps.
- `PaperLib.Seminorm.exists_orthonormal_hilbertBasis_localCompletion`: Gram–Schmidt
  orthonormalization along a dense sequence constructs a countable Hilbert basis in the local
  Hilbert completion together with finite Parseval expansions up to the seminorm kernel.
- `PaperLib.LocallyConvex.precomp_mem_nuclearOperators`,
  `PaperLib.LocallyConvex.isCompactOperator_precomp_of_mem_nuclearOperators`, and
  `PaperLib.LocallyConvex.isCompact_closure_precomp_image_closedBall`: transpose functoriality
  for nuclear and compact operators on Banach-space strong duals.
- `PaperLib.Seminorm.strongDualPrecompCLM_apply`,
  `PaperLib.Seminorm.strongDualPrecompCLM_injective`, and
  `PaperLib.Seminorm.exists_mem_closedBall_strongDualPrecompCLM_eq`: injectivity and closed-ball
  lifting for the local dual precomposition map.
- `PaperLib.Seminorm.sum_rademacher_sq_eq_of_isHilbert`: Rademacher second-moment identity for real
  Hilbert seminorms.
- `PaperLib.LocallyConvex.isCompact_closure_precomp_id_closedBall_euclideanSpace_fin_two` and
  `PaperLib.LocallyConvex.not_isCompactOperator_precomp_id_lp_two`: positive and negative
  nontrivial witnesses.

All declarations are proved under standard Lean axioms.

## References

* A. Grothendieck, *Produits tensoriels topologiques et espaces nucléaires* (1955),
  Mem. Amer. Math. Soc. **16**, 1–140.
* A. Pietsch, *Nuclear Locally Convex Spaces* (1972), Ergebnisse der Mathematik und ihrer
  Grenzgebiete **66**, Springer-Verlag, Berlin–Heidelberg–New York, ISBN 978-3-642-87667-7.
* [F. Trèves, *Topological Vector Spaces, Distributions and Kernels*][treves1967] (1967),
  Academic Press, New York–London, Chapter 50.

## Tags

nuclear space, nuclear Fréchet space, separable space, Hilbert seminorm, strong dual,
compact operator
-/

public section

open Filter Set Topology TopologicalSpace UniformSpace
open scoped ENNReal NNReal RealInnerProductSpace Uniformity

open IsNuclearSpace (exists_le_mem_nuclearOperators exists_isHilbert_between)
open Seminorm (localLinkingOfLe localLinkingOfLe_apply_toLocalCompletion localLinkingOfLe_comp
  finset_sup_apply_lt norm_toLocalCompletion mem_ball)
open Seminorm.LocalCompletion (innerProductSpace)

namespace PaperLib

/-! ### Separability and Hilbert-nuclear bases of nuclear spaces -/

namespace IsNuclearSpace

section LocalSeparability

/-- Every local Banach completion `p.LocalCompletion` of a nuclear locally convex space over
`[RCLike 𝕜]` is separable. -/
theorem separableSpace_localCompletion {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsNuclearSpace 𝕜 E] {p : Seminorm 𝕜 E}
    (hp : Continuous p) : SeparableSpace p.LocalCompletion := by
  obtain ⟨q, -, hpq, hnuc⟩ := exists_le_mem_nuclearOperators p hp
  obtain ⟨a, u, y, -, -, hy, hsum⟩ := TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum.1 hnuc
  let comb : List (ℕ × ℚ × ℚ) → p.LocalCompletion := fun l ↦
    (l.map fun t ↦ (((t.2.1 : ℝ) : 𝕜) + ((t.2.2 : ℝ) : 𝕜) * RCLike.I) • y t.1).sum
  let s : Set p.LocalCompletion := Set.range comb
  have hs_count : s.Countable := Set.countable_range _
  have hspan : (Submodule.span 𝕜 (Set.range y) : Set p.LocalCompletion) ⊆ closure s := by
    intro z hz
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hz
    obtain ⟨c, rfl⟩ := hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    let F : Finset ℕ := c.support
    let δ : ℝ := ε / (2 * ((F.card : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have hrat : ∀ x : ℝ, ∃ r : ℚ, |(r : ℝ) - x| < δ := fun x ↦ by
      have hx : x ∈ closure (Set.range ((↑) : ℚ → ℝ)) := by
        rw [(Rat.denseRange_cast (𝕜 := ℝ)).closure_range]
        trivial
      obtain ⟨_, ⟨r, rfl⟩, hr⟩ := Metric.mem_closure_iff.1 hx δ hδ
      exact ⟨r, by simpa [Real.dist_eq, abs_sub_comm] using hr⟩
    choose r₁ hr₁ using fun i : ℕ ↦ hrat (RCLike.re (c i))
    choose r₂ hr₂ using fun i : ℕ ↦ hrat (RCLike.im (c i))
    let l : List (ℕ × ℚ × ℚ) := F.toList.map fun i ↦ (i, r₁ i, r₂ i)
    refine ⟨comb l, ⟨l, rfl⟩, ?_⟩
    have hw : comb l = ∑ i ∈ F, (((r₁ i : ℝ) : 𝕜) + ((r₂ i : ℝ) : 𝕜) * RCLike.I) • y i := by
      simp only [comb, l, List.map_map, Function.comp_def]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, ← Finset.sum_eq_multiset_sum]
    rw [dist_eq_norm, Finsupp.sum, hw, ← Finset.sum_sub_distrib]
    have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
      rcases RCLike.I_mul_I (K := 𝕜) with h0 | h1
      · simp [h0]
      · have hnorm : ‖(RCLike.I : 𝕜)‖ * ‖(RCLike.I : 𝕜)‖ = 1 := by
          rw [← norm_mul, h1, norm_neg, norm_one]
        nlinarith [norm_nonneg (RCLike.I : 𝕜)]
    calc
      ‖∑ i ∈ F, (c i • y i - (((r₁ i : ℝ) : 𝕜) + ((r₂ i : ℝ) : 𝕜) * RCLike.I) • y i)‖
          ≤ ∑ i ∈ F, ‖(c i - (((r₁ i : ℝ) : 𝕜) + ((r₂ i : ℝ) : 𝕜) * RCLike.I)) • y i‖ := by
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
            rw [sub_smul]
      _ ≤ ∑ i ∈ F, 2 * δ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul]
            have hdecomp : c i - (((r₁ i : ℝ) : 𝕜) + ((r₂ i : ℝ) : 𝕜) * RCLike.I) =
                ((RCLike.re (c i) - (r₁ i : ℝ) : ℝ) : 𝕜) +
                  ((RCLike.im (c i) - (r₂ i : ℝ) : ℝ) : 𝕜) * RCLike.I := by
              conv_lhs => rw [← RCLike.re_add_im (c i)]
              push_cast; ring
            have hcoeff :
                ‖c i - (((r₁ i : ℝ) : 𝕜) + ((r₂ i : ℝ) : 𝕜) * RCLike.I)‖ ≤ 2 * δ := by
              rw [hdecomp]
              calc
                ‖((RCLike.re (c i) - (r₁ i : ℝ) : ℝ) : 𝕜) +
                    ((RCLike.im (c i) - (r₂ i : ℝ) : ℝ) : 𝕜) * RCLike.I‖
                    ≤ |RCLike.re (c i) - (r₁ i : ℝ)| +
                        |RCLike.im (c i) - (r₂ i : ℝ)| * ‖(RCLike.I : 𝕜)‖ := by
                      refine (norm_add_le _ _).trans_eq ?_
                      rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
                _ ≤ δ + δ * 1 := by
                      gcongr
                      · rw [abs_sub_comm]; exact (hr₁ i).le
                      · rw [abs_sub_comm]; exact (hr₂ i).le
                _ = 2 * δ := by ring
            calc
              ‖c i - (((r₁ i : ℝ) : 𝕜) + ((r₂ i : ℝ) : 𝕜) * RCLike.I)‖ * ‖y i‖
                  ≤ (2 * δ) * 1 := by gcongr; exact hy i
              _ = 2 * δ := by ring
      _ = (F.card : ℝ) * (2 * δ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ < ((F.card : ℝ) + 1) * (2 * δ) := by gcongr; linarith
      _ = ε := by simp only [δ]; field_simp
  have hrangeT : Set.range (localLinkingOfLe hpq) ⊆ closure s := by
    rintro _ ⟨x, rfl⟩
    refine isClosed_closure.mem_of_tendsto (hsum x) (Filter.Eventually.of_forall fun F ↦ ?_)
    refine hspan ?_
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    rw [← mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have hrangeP : Set.range p.toLocalCompletion ⊆ closure s := by
    rintro _ ⟨x, rfl⟩
    rw [← localLinkingOfLe_apply_toLocalCompletion hpq x]
    exact hrangeT ⟨q.toLocalCompletion x, rfl⟩
  have hdense : Dense s := by
    intro x
    have hcl : (Set.univ : Set p.LocalCompletion) ⊆ closure s := by
      rw [← p.denseRange_toLocalCompletion.closure_range]
      exact closure_minimal hrangeP isClosed_closure
    exact hcl (Set.mem_univ x)
  exact ⟨⟨s, hs_count, hdense⟩⟩

/-- Every local Banach completion `p.LocalCompletion` of a nuclear locally convex space over
`[RCLike 𝕜]` is second-countable. -/
theorem secondCountableTopology_localCompletion {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsNuclearSpace 𝕜 E]
    {p : Seminorm 𝕜 E} (hp : Continuous p) : SecondCountableTopology p.LocalCompletion := by
  have : SeparableSpace p.LocalCompletion := separableSpace_localCompletion hp
  have : SecondCountableTopology (Set.univ : Set p.LocalCompletion) :=
    (isSeparable_univ_iff.2 this).secondCountableTopology
  exact (Homeomorph.Set.univ p.LocalCompletion).symm.secondCountableTopology

end LocalSeparability

section FrechetSeparability

/-- Every nuclear Fréchet space over `[RCLike 𝕜]` is second-countable. -/
theorem secondCountableTopology_of_isFrechetSpace {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E] :
    SecondCountableTopology E := by
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := 𝕜) (E := E)
  obtain ⟨p, -, hp⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := E)
  let Φ : E → ∀ k : ℕ, (p k).LocalCompletion := fun x k ↦ (p k).toLocalCompletion x
  have hcont : Continuous Φ :=
    continuous_pi fun k ↦ (p k).continuous_toLocalCompletion (hp.continuous_seminorm k)
  have hind : IsInducing Φ := by
    rw [isInducing_iff_nhds]
    intro x
    refine le_antisymm hcont.continuousAt.tendsto.le_comap ?_
    intro U hU
    obtain ⟨⟨s, ε⟩, hε, hsub⟩ := (hp.hasBasis_ball (x := x)).mem_iff.1 hU
    let V : Set (∀ k : ℕ, (p k).LocalCompletion) :=
      (s : Set ℕ).pi fun k ↦ Metric.ball (Φ x k) ε
    have hV_open : IsOpen V :=
      isOpen_set_pi s.finite_toSet fun _ _ ↦ Metric.isOpen_ball
    have hxV : Φ x ∈ V := fun k _ ↦ Metric.mem_ball_self hε
    refine Filter.mem_comap.2 ⟨V, hV_open.mem_nhds hxV, fun y hy ↦ hsub ?_⟩
    rw [mem_ball]
    refine finset_sup_apply_lt hε fun k hk ↦ ?_
    have hyk : dist (Φ y k) (Φ x k) < ε := hy k hk
    rwa [dist_eq_norm, ← map_sub, norm_toLocalCompletion] at hyk
  have : ∀ k : ℕ, SecondCountableTopology ((p k).LocalCompletion) := fun k ↦
    secondCountableTopology_localCompletion (hp.continuous_seminorm k)
  exact hind.secondCountableTopology

/-- Every nuclear Fréchet space over `[RCLike 𝕜]` is separable. -/
theorem separableSpace_of_isFrechetSpace {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E] :
    SeparableSpace E := by
  have := secondCountableTopology_of_isFrechetSpace (𝕜 := 𝕜) (E := E)
  exact SecondCountableTopology.to_separableSpace

private theorem exists_next_hilbert_nuclear {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [IsNuclearSpace 𝕜 E]
    {p₂ q : Seminorm 𝕜 E} (hp₂ : Continuous p₂) (hq : Continuous q) :
    ∃ q' : Seminorm 𝕜 E, Continuous q' ∧ q'.IsHilbert ∧ q ≤ q' ∧ p₂ ≤ q' ∧
      ∀ hle : q ≤ q', localLinkingOfLe hle ∈
        TauCeti.nuclearOperators 𝕜 q'.LocalCompletion q.LocalCompletion := by
  let r : Seminorm 𝕜 E := q ⊔ p₂
  have hr : Continuous r := hq.sup hp₂
  obtain ⟨s, hs, hrs, hnuc⟩ := exists_le_mem_nuclearOperators r hr
  obtain ⟨q', hq', hq'_hilb, hsq'⟩ := exists_isHilbert_between hs
  have hqq' : q ≤ q' := le_sup_left.trans (hrs.trans hsq')
  have hp₂q' : p₂ ≤ q' := le_sup_right.trans (hrs.trans hsq')
  refine ⟨q', hq', hq'_hilb, hqq', hp₂q', fun hle ↦ ?_⟩
  have hfac : localLinkingOfLe hle =
      (localLinkingOfLe (le_sup_left : q ≤ r)).comp
        ((localLinkingOfLe hrs).comp (localLinkingOfLe hsq')) := by
    rw [localLinkingOfLe_comp, localLinkingOfLe_comp]
  rw [hfac]
  exact TauCeti.comp_left_mem_nuclearOperators _ (TauCeti.comp_right_mem_nuclearOperators hnuc _)

/-- Every nuclear Fréchet space over `[RCLike 𝕜]` admits a monotone generating sequence `h` of
continuous Hilbert seminorms whose consecutive local linking contractions `h (k + 1) → h k` are
nuclear operators. -/
theorem exists_monotone_hilbert_nuclear_seminorms_of_isFrechetSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E] :
    ∃ (h : ℕ → Seminorm 𝕜 E) (h_mono : Monotone h),
      WithSeminorms h ∧ (∀ k, (h k).IsHilbert) ∧
        ∀ k, localLinkingOfLe (h_mono (Nat.le_succ k)) ∈
          TauCeti.nuclearOperators 𝕜 (h (k + 1)).LocalCompletion (h k).LocalCompletion := by
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := 𝕜) (E := E)
  obtain ⟨p, -, hp⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := E)
  let S (k : ℕ) := { q : Seminorm 𝕜 E // Continuous q ∧ q.IsHilbert ∧ p k ≤ q }
  have h0_ex : ∃ q : Seminorm 𝕜 E, Continuous q ∧ q.IsHilbert ∧ p 0 ≤ q :=
    exists_isHilbert_between (hp.continuous_seminorm 0)
  let base : S 0 := ⟨h0_ex.choose, h0_ex.choose_spec⟩
  have hstep : ∀ k (x : S k),
      ∃ y : S (k + 1), ∃ hle : x.1 ≤ y.1, localLinkingOfLe hle ∈
        TauCeti.nuclearOperators 𝕜 y.1.LocalCompletion x.1.LocalCompletion := by
    intro k x
    obtain ⟨q', hq', hq'_hilb, hxq', hpkq', hnuc⟩ :=
      exists_next_hilbert_nuclear (hp.continuous_seminorm (k + 1)) x.2.1
    exact ⟨⟨q', hq', hq'_hilb, hpkq'⟩, hxq', hnuc hxq'⟩
  let seq : ∀ k : ℕ, S k := Nat.rec base (fun k x ↦ (hstep k x).choose)
  let h : ℕ → Seminorm 𝕜 E := fun k ↦ (seq k).1
  have h_succ : ∀ k, h k ≤ h (k + 1) := fun k ↦ (hstep k (seq k)).choose_spec.1
  have h_mono : Monotone h := monotone_nat_of_le_succ h_succ
  have h_with : WithSeminorms h := by
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
    refine le_antisymm (le_iInf fun k ↦ ?_) ?_
    · rw [← Filter.tendsto_iff_comap]
      exact (seq k).2.1.tendsto' 0 0 (map_zero _)
    · rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf p).1 hp]
      refine le_iInf fun k ↦ ?_
      have hcomap : Filter.comap (h k) (𝓝 0) ≤ Filter.comap (p k) (𝓝 0) := by
        intro U hU
        obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.1 hU
        obtain ⟨ε, hε, hVball⟩ := Metric.mem_nhds_iff.1 hV
        refine Filter.mem_comap.2 ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun x hx ↦ hVU ?_⟩
        refine hVball ?_
        rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right,
          Real.norm_of_nonneg (apply_nonneg (h k) x)] at hx
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (apply_nonneg (p k) x)]
        exact ((seq k).2.2.2 x).trans_lt hx
      exact (iInf_le _ k).trans hcomap
  refine ⟨h, h_mono, h_with, fun k ↦ (seq k).2.2.1, fun k ↦ ?_⟩
  exact (hstep k (seq k)).choose_spec.2

end FrechetSeparability

end IsNuclearSpace

/-! ### Orthonormal Hilbert bases and Rademacher identities for Hilbert seminorms -/

namespace Seminorm

section GramSchmidt

private noncomputable def gramSchmidtSeq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : Seminorm ℝ E) (hq_hilb : q.IsHilbert) (d : ℕ → E) (r : ℕ) : E :=
  let _ : InnerProductSpace ℝ q.LocalCompletion := innerProductSpace hq_hilb
  let w : E := d r - ∑ i : Fin r,
    ⟪q.toLocalCompletion (gramSchmidtSeq q hq_hilb d i.1),
      q.toLocalCompletion (d r)⟫ • gramSchmidtSeq q hq_hilb d i.1
  if q w = 0 then 0 else (q w)⁻¹ • w
decreasing_by exact i.isLt

private theorem gramSchmidtSeq_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : Seminorm ℝ E) (hq_hilb : q.IsHilbert) (d : ℕ → E) (r : ℕ) :
    let _ : InnerProductSpace ℝ q.LocalCompletion := innerProductSpace hq_hilb
    let w : E := d r - ∑ i ∈ Finset.range r,
      ⟪q.toLocalCompletion (gramSchmidtSeq q hq_hilb d i),
        q.toLocalCompletion (d r)⟫ • gramSchmidtSeq q hq_hilb d i
    gramSchmidtSeq q hq_hilb d r = if q w = 0 then 0 else (q w)⁻¹ • w := by
  rw [gramSchmidtSeq]
  simp [Finset.sum_range]

/-- Given a separable locally convex real vector space `E`, a continuous Hilbert seminorm `q`,
and a dense sequence `d : ℕ → E`, Gram–Schmidt orthonormalization along `d` produces a countable
orthonormal sequence `(u i)` in `E` whose images in `q.LocalCompletion` form a `HilbertBasis`,
such that each `d r` expands finitely in `(u i)` modulo `ker q` with Parseval's identity. -/
theorem exists_orthonormal_hilbertBasis_localCompletion {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {q : Seminorm ℝ E}
    (hq : Continuous q) (hq_hilb : q.IsHilbert) (d : ℕ → E) (hd : DenseRange d) :
    let _ : InnerProductSpace ℝ q.LocalCompletion := innerProductSpace hq_hilb
    ∃ (ι : Type) (_ : Countable ι) (u : ι → E)
      (b : HilbertBasis ι ℝ q.LocalCompletion),
      (∀ i : ι, b i = q.toLocalCompletion (u i)) ∧
      ∀ r : ℕ, ∃ (F : Finset ι) (c : ι → ℝ) (z : E),
        q z = 0 ∧ d r = (∑ i ∈ F, c i • u i) + z ∧ (q (d r)) ^ 2 = ∑ i ∈ F, (c i) ^ 2 := by
  classical
  let _ : InnerProductSpace ℝ q.LocalCompletion := innerProductSpace hq_hilb
  let uRaw : ℕ → E := gramSchmidtSeq q hq_hilb d
  let v : ℕ → q.LocalCompletion := fun i ↦ q.toLocalCompletion (uRaw i)
  let w : ℕ → E := fun r ↦
    d r - ∑ i ∈ Finset.range r, ⟪v i, q.toLocalCompletion (d r)⟫ • uRaw i
  have huRaw_def : ∀ r : ℕ, uRaw r = if q (w r) = 0 then 0 else (q (w r))⁻¹ • w r :=
    fun r ↦ gramSchmidtSeq_eq q hq_hilb d r
  have huRaw_eq_zero_of_q : ∀ r : ℕ, q (uRaw r) = 0 → uRaw r = 0 := by
    intro r hr
    rw [huRaw_def r] at hr ⊢
    split_ifs with hw0
    · rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw0, map_smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 (apply_nonneg q _)), inv_mul_cancel₀ hw0] at hr
      norm_num at hr
  have horth : ∀ r : ℕ,
      (q (uRaw r) = 0 ∨ q (uRaw r) = 1) ∧ ∀ j < r, ⟪v j, v r⟫ = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      have hj_orth : ∀ j < r, ⟪v j, q.toLocalCompletion (w r)⟫ = 0 := by
        intro j hj
        have hwr : q.toLocalCompletion (w r) =
            q.toLocalCompletion (d r) -
              ∑ i ∈ Finset.range r, ⟪v i, q.toLocalCompletion (d r)⟫ • v i := by
          simp only [w, map_sub, map_sum, map_smul, v]
        rw [hwr, inner_sub_right, inner_sum]
        have hsum_eq :
            (∑ i ∈ Finset.range r, ⟪v j, ⟪v i, q.toLocalCompletion (d r)⟫ • v i⟫) =
              ⟪v j, q.toLocalCompletion (d r)⟫ := by
          have hterm : ∀ i ∈ Finset.range r,
              ⟪v j, ⟪v i, q.toLocalCompletion (d r)⟫ • v i⟫ =
                if i = j then ⟪v j, q.toLocalCompletion (d r)⟫ else 0 := by
            intro i hi
            rw [Finset.mem_range] at hi
            rw [real_inner_smul_right]
            by_cases hij : i = j
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h]
              rcases (ih i hi).1 with h0 | h1
              · have hv0 : v i = 0 := (q.toLocalCompletion_eq_zero_iff).2 h0
                simp [← hij, hv0]
              · have hnorm1 : ⟪v i, v i⟫ = 1 := by
                  rw [real_inner_self_eq_norm_sq, norm_toLocalCompletion, h1, one_pow]
                rw [← hij, hnorm1, mul_one]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
              rcases Nat.lt_or_gt_of_ne hij with hij_lt | hij_gt
              · have hvji : ⟪v j, v i⟫ = 0 := by
                  rw [real_inner_comm]; exact (ih j hj).2 i hij_lt
                rw [hvji, mul_zero]
              · rw [(ih i hi).2 j hij_gt, mul_zero]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          simp [hj]
        rw [hsum_eq, sub_self]
      rw [huRaw_def r]
      split_ifs with hw0
      · refine ⟨Or.inl (by simp), fun j _hj ↦ ?_⟩
        simp [v, huRaw_def r, hw0]
      · refine ⟨Or.inr ?_, fun j hj ↦ ?_⟩
        · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (apply_nonneg q _)),
            inv_mul_cancel₀ hw0]
        · have hv_eq : v r = (q (w r))⁻¹ • q.toLocalCompletion (w r) := by
            simp [v, huRaw_def r, hw0, map_smul]
          rw [hv_eq, real_inner_smul_right, hj_orth j hj, mul_zero]
  let ι : Type := { r : ℕ // q (uRaw r) ≠ 0 }
  have hι_count : Countable ι := inferInstance
  let u : ι → E := fun i ↦ uRaw i.1
  let e : ι → q.LocalCompletion := fun i ↦ q.toLocalCompletion (u i)
  have he_ortho : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      have hi1 : q (u i) = 1 := (horth i.1).1.resolve_left i.2
      simp [e, norm_toLocalCompletion, hi1]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact (horth j.1).2 i.1 hlt
      · rw [real_inner_comm]
        exact (horth i.1).2 j.1 hgt
  have hdecomp : ∀ r : ℕ, ∃ (F : Finset ι) (c : ι → ℝ) (z : E),
      q z = 0 ∧ d r = (∑ i ∈ F, c i • u i) + z ∧ (q (d r)) ^ 2 = ∑ i ∈ F, (c i) ^ 2 := by
    intro r
    let F : Finset ι := (Finset.range (r + 1)).subtype fun j ↦ q (uRaw j) ≠ 0
    let c : ι → ℝ := fun i ↦ ⟪e i, q.toLocalCompletion (d r)⟫
    let z : E := if q (w r) = 0 then w r else 0
    have hz_q : q z = 0 := by simp only [z]; split_ifs with hw0 <;> simp [hw0]
    have hsum_all :
        ∑ i ∈ F, c i • u i =
          ∑ j ∈ Finset.range (r + 1), ⟪v j, q.toLocalCompletion (d r)⟫ • uRaw j := by
      rw [Finset.sum_subtype_eq_sum_filter (s := Finset.range (r + 1))
        (fun j ↦ ⟪v j, q.toLocalCompletion (d r)⟫ • uRaw j), Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rfl
      · simp [huRaw_eq_zero_of_q j (not_not.1 hj)]
    have hdr : d r = (∑ i ∈ F, c i • u i) + z := by
      rw [hsum_all, Finset.sum_range_succ]
      simp only [z]
      split_ifs with hw0
      · have hur0 : uRaw r = 0 := by simp [huRaw_def r, hw0]
        rw [hur0, smul_zero, add_zero]; simp [w]
      · have hproj : ⟪v r, q.toLocalCompletion (d r)⟫ = q (w r) := by
          have hdr_eq : q.toLocalCompletion (d r) =
              (∑ j ∈ Finset.range r, ⟪v j, q.toLocalCompletion (d r)⟫ • v j) +
                q.toLocalCompletion (w r) := by
            simp [w, map_sub, map_sum, map_smul, v]
          rw [hdr_eq, inner_add_right, inner_sum]
          have hzero :
              ∑ j ∈ Finset.range r, ⟪v r, ⟪v j, q.toLocalCompletion (d r)⟫ • v j⟫ = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hvj : ⟪v r, v j⟫ = 0 := by
              rw [real_inner_comm]; exact (horth r).2 j (Finset.mem_range.1 hj)
            rw [real_inner_smul_right, hvj, mul_zero]
          have hv_eq : v r = (q (w r))⁻¹ • q.toLocalCompletion (w r) := by
            simp [v, huRaw_def r, hw0, map_smul]
          rw [hzero, zero_add, hv_eq, real_inner_smul_left, real_inner_self_eq_norm_sq,
            norm_toLocalCompletion, sq, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
        have hterm_r : ⟪v r, q.toLocalCompletion (d r)⟫ • uRaw r = w r := by
          have hur_eq : uRaw r = (q (w r))⁻¹ • w r := by simp [huRaw_def r, hw0]
          rw [hproj, hur_eq, smul_smul, mul_inv_cancel₀ hw0, one_smul]
        rw [hterm_r, add_zero]; simp [w]
    refine ⟨F, c, z, hz_q, hdr, ?_⟩
    have hπz : q.toLocalCompletion z = 0 := (q.toLocalCompletion_eq_zero_iff).2 hz_q
    have hπd : q.toLocalCompletion (d r) = ∑ i ∈ F, c i • e i := by
      rw [hdr, map_add, hπz, add_zero, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
    rw [← norm_toLocalCompletion q, hπd, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum]
    have hterm : ∀ j ∈ F, ⟪c i • e i, c j • e j⟫ = if j = i then (c i) ^ 2 else 0 := by
      intro j _
      rw [real_inner_smul_left, real_inner_smul_right]
      by_cases hji : j = i
      · subst hji
        have h1 : ⟪e j, e j⟫ = 1 := by simpa using (orthonormal_iff_ite.1 he_ortho) j j
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, h1, mul_one, sq]
      · have h0 : ⟪e i, e j⟫ = 0 := by
          simpa [Ne.symm hji] using (orthonormal_iff_ite.1 he_ortho) i j
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji, h0, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hi]
  have hsp : ⊤ ≤ (Submodule.span ℝ (Set.range e)).topologicalClosure := by
    intro x _
    have hcomp_dense : DenseRange (fun r : ℕ ↦ q.toLocalCompletion (d r)) :=
      q.denseRange_toLocalCompletion.comp hd (q.continuous_toLocalCompletion hq)
    have hsub : Set.range (fun r : ℕ ↦ q.toLocalCompletion (d r)) ⊆
        (Submodule.span ℝ (Set.range e)).topologicalClosure := by
      rintro _ ⟨r, rfl⟩
      obtain ⟨F, c, z, hz_q, hdr, -⟩ := hdecomp r
      refine Submodule.le_topologicalClosure _ ?_
      have hπd : q.toLocalCompletion (d r) = ∑ i ∈ F, c i • e i := by
        rw [hdr, map_add, (q.toLocalCompletion_eq_zero_iff).2 hz_q, add_zero, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      dsimp only
      rw [hπd]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact closure_minimal hsub (Submodule.isClosed_topologicalClosure _) (by
      rw [hcomp_dense.closure_range]; trivial)
  let b : HilbertBasis ι ℝ q.LocalCompletion := HilbertBasis.mk he_ortho hsp
  refine ⟨ι, hι_count, u, b, fun i ↦ ?_, hdecomp⟩
  rw [HilbertBasis.coe_mk]

end GramSchmidt

section StrongDualPrecomp

/-- Precomposition along `p.toLocalCompletion` as a continuous linear map between strong duals
`StrongDual ℝ p.LocalCompletion →L[ℝ] StrongDual ℝ E`. -/
noncomputable def strongDualPrecompCLM {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {p : Seminorm ℝ E}
    (hp : Continuous p) : StrongDual ℝ p.LocalCompletion →L[ℝ] StrongDual ℝ E :=
  ContinuousLinearMap.precomp ℝ ⟨p.toLocalCompletion, p.continuous_toLocalCompletion hp⟩

/-- Evaluation of `PaperLib.Seminorm.strongDualPrecompCLM` at `x : E`. -/
@[simp, grind =]
theorem strongDualPrecompCLM_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {p : Seminorm ℝ E} (hp : Continuous p)
    (ψ : StrongDual ℝ p.LocalCompletion) (x : E) :
    strongDualPrecompCLM hp ψ x = ψ (p.toLocalCompletion x) := by
  unfold strongDualPrecompCLM
  rfl

/-- `PaperLib.Seminorm.strongDualPrecompCLM` is injective since `p.toLocalCompletion` has dense
range. -/
theorem strongDualPrecompCLM_injective {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {p : Seminorm ℝ E}
    (hp : Continuous p) : Function.Injective (strongDualPrecompCLM hp) := by
  intro ψ₁ ψ₂ h
  ext y
  induction y using p.localCompletionInduction with
  | hclosed => exact isClosed_eq ψ₁.continuous ψ₂.continuous
  | ih a => exact DFunLike.congr_fun h a

/-- Every continuous linear functional `φ : StrongDual ℝ E` satisfying `|φ x| ≤ R * p x` for
`0 ≤ R` lifts to `ψ ∈ Metric.closedBall 0 R` in `StrongDual ℝ p.LocalCompletion` via
`strongDualPrecompCLM`. -/
theorem exists_mem_closedBall_strongDualPrecompCLM_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {p : Seminorm ℝ E}
    (hp : Continuous p) (φ : StrongDual ℝ E) {R : ℝ} (hR : 0 ≤ R)
    (hφ : ∀ x : E, |φ x| ≤ R * p x) :
    ∃ ψ ∈ Metric.closedBall (0 : StrongDual ℝ p.LocalCompletion) R,
      strongDualPrecompCLM hp ψ = φ := by
  let ψ : StrongDual ℝ p.LocalCompletion := p.localCompletionLift φ.toLinearMap R hφ
  refine ⟨ψ, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact p.norm_localCompletionLift_le φ.toLinearMap R hR hφ
  · ext x
    simp [ψ]

end StrongDualPrecomp

section Rademacher

/-- **Rademacher second-moment identity for real Hilbert seminorms**: averaging the squared
`q`-seminorm over all sign choices `σ : F → Bool` equals `2 ^ F.card` times the sum of
`(q (u i)) ^ 2`. -/
theorem sum_rademacher_sq_eq_of_isHilbert {E ι : Type*} [DecidableEq ι] [AddCommGroup E]
    [Module ℝ E] {q : Seminorm ℝ E} (hq : q.IsHilbert) (F : Finset ι) (u : ι → E) :
    ∑ σ : F → Bool, (q (∑ i : F, (if σ i then (1 : ℝ) else -1) • u i.1)) ^ 2 =
      (2 : ℝ) ^ F.card * ∑ i ∈ F, (q (u i)) ^ 2 := by
  let _ : InnerProductSpace ℝ q.LocalCompletion := innerProductSpace hq
  let s : (F → Bool) → F → ℝ := fun σ i ↦ if σ i then 1 else -1
  let v : ι → q.LocalCompletion := fun i ↦ q.toLocalCompletion (u i)
  have hexp : ∀ σ : F → Bool,
      (q (∑ i : F, s σ i • u i.1)) ^ 2 =
        ∑ i : F, ∑ j : F, (s σ i * s σ j) * ⟪v i.1, v j.1⟫ := by
    intro σ
    have hnorm : q (∑ i : F, s σ i • u i.1) = ‖∑ i : F, s σ i • v i.1‖ := by
      rw [← norm_toLocalCompletion q, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
    rw [hnorm, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  rw [Finset.sum_congr rfl fun σ _ ↦ hexp σ]
  rw [Finset.sum_comm]
  have hswap :
      (∑ i : F, ∑ σ : F → Bool, ∑ j : F, (s σ i * s σ j) * ⟪v i.1, v j.1⟫) =
        ∑ i : F, ∑ j : F, (∑ σ : F → Bool, s σ i * s σ j) * ⟪v i.1, v j.1⟫ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hswap]
  have hdiag : ∀ i j : F, (∑ σ : F → Bool, s σ i * s σ j) =
      if i = j then (2 : ℝ) ^ F.card else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hsq : ∀ σ : F → Bool, s σ i * s σ i = 1 := fun σ ↦ by
        simp only [s]; split_ifs <;> norm_num
      simp [hsq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      have hinv : ∀ σ : F → Bool, Function.update (Function.update σ i (!(σ i))) i
          (!(Function.update σ i (!(σ i)) i)) = σ := fun σ ↦ by
        ext k; by_cases hk : k = i <;> simp [hk]
      let flip : (F → Bool) ≃ (F → Bool) :=
        ⟨fun σ ↦ Function.update σ i (!(σ i)), fun σ ↦ Function.update σ i (!(σ i)), hinv, hinv⟩
      have hneg : ∀ σ : F → Bool, s (flip σ) i * s (flip σ) j = - (s σ i * s σ j) := fun σ ↦ by
        have hsi : s (flip σ) i = - s σ i := by
          dsimp only [s, flip]; rw [Equiv.coe_fn_mk, Function.update_self]; cases σ i <;> norm_num
        have hsj : s (flip σ) j = s σ j := by
          dsimp only [s, flip]; rw [Equiv.coe_fn_mk, Function.update_of_ne (Ne.symm hij)]
        rw [hsi, hsj, neg_mul]
      have hsum_flip : (∑ σ : F → Bool, s (flip σ) i * s (flip σ) j) =
          ∑ σ : F → Bool, s σ i * s σ j := Fintype.sum_equiv flip _ _ fun _ ↦ rfl
      have hneg_sum : (∑ σ : F → Bool, s (flip σ) i * s (flip σ) j) =
          - ∑ σ : F → Bool, s σ i * s σ j := by simp_rw [hneg, Finset.sum_neg_distrib]
      linarith
  have hres :
      (∑ i : F, ∑ j : F, (∑ σ : F → Bool, s σ i * s σ j) * ⟪v i.1, v j.1⟫) =
        (2 : ℝ) ^ F.card * ∑ i : F, (q (u i.1)) ^ 2 := by
    simp only [hdiag, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_self_eq_norm_sq, norm_toLocalCompletion]
  rw [hres, Finset.sum_coe_sort F (fun i ↦ (q (u i)) ^ 2)]

end Rademacher

end Seminorm

/-! ### Dual compactness for nuclear operators between Banach spaces -/

namespace LocallyConvex

section DualPrecomp

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- The transpose (precomposition) `ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜]
StrongDual 𝕜 E` of a nuclear operator `T : E →L[𝕜] F` into a Banach space `F` is nuclear. -/
theorem precomp_mem_nuclearOperators {T : E →L[𝕜] F} (hT : T ∈ TauCeti.nuclearOperators 𝕜 E F) :
    (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) ∈
      TauCeti.nuclearOperators 𝕜 (StrongDual 𝕜 F) (StrongDual 𝕜 E) := by
  obtain ⟨a, u, y, ha, hu, hy, hsum⟩ := TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum.1 hT
  let v : ℕ → StrongDual 𝕜 (StrongDual 𝕜 F) := fun n ↦ NormedSpace.inclusionInDoubleDual 𝕜 F (y n)
  refine TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum.2 ⟨a, v, u, ha, ?_, hu, ?_⟩
  · intro n
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
    calc
      ‖v n φ‖ = ‖φ (y n)‖ := rfl
      _ ≤ ‖φ‖ * ‖y n‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * 1 := by gcongr; exact hy n
      _ = 1 * ‖φ‖ := by ring
  · intro φ
    have hnorm_sum : Summable (fun n ↦ ‖a n • v n φ • u n‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (ha.mul_left ‖φ‖)
      calc
        ‖a n • v n φ • u n‖ = ‖a n‖ * ‖φ (y n)‖ * ‖u n‖ := by
          rw [norm_smul, norm_smul, mul_assoc]; rfl
        _ ≤ ‖a n‖ * (‖φ‖ * ‖y n‖) * 1 := by
          gcongr
          · exact φ.le_opNorm _
          · exact hu n
        _ ≤ ‖a n‖ * (‖φ‖ * 1) * 1 := by gcongr; exact hy n
        _ = ‖φ‖ * ‖a n‖ := by ring
    obtain ⟨S, hS⟩ := hnorm_sum.of_norm
    have hS_eq : S = ContinuousLinearMap.precomp 𝕜 T φ := by
      ext x
      have hx₁ : HasSum (fun n ↦ (a n • v n φ • u n) x) (S x) :=
        hS.map (ContinuousLinearMap.apply 𝕜 𝕜 x) (ContinuousLinearMap.apply 𝕜 𝕜 x).continuous
      have hx₂ : HasSum (fun n ↦ (a n • v n φ • u n) x) (φ (T x)) := by
        have hφsum := (hsum x).map φ φ.continuous
        refine hφsum.congr_fun fun n ↦ ?_
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
        change a n * (φ (y n) * u n x) = φ (a n • u n x • y n)
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring
      exact hx₁.unique hx₂
    rwa [← hS_eq]

/-- The transpose `ContinuousLinearMap.precomp 𝕜 T` of a nuclear operator `T : E →L[𝕜] F` into a
Banach space `F` is a compact operator. -/
theorem isCompactOperator_precomp_of_mem_nuclearOperators {T : E →L[𝕜] F}
    (hT : T ∈ TauCeti.nuclearOperators 𝕜 E F) :
    IsCompactOperator (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :=
  TauCeti.isCompactOperator_of_mem_nuclearOperators (precomp_mem_nuclearOperators hT)

/-- For every nuclear operator `T : E →L[𝕜] F` into a Banach space `F` and every radius `R : ℝ`,
the closure of `(ContinuousLinearMap.precomp 𝕜 T) '' Metric.closedBall 0 R` is compact in
`StrongDual 𝕜 E`. -/
theorem isCompact_closure_precomp_image_closedBall {T : E →L[𝕜] F}
    (hT : T ∈ TauCeti.nuclearOperators 𝕜 E F) (R : ℝ) :
    IsCompact (closure
      ((ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) ''
        Metric.closedBall 0 R)) :=
  ((isCompactOperator_precomp_of_mem_nuclearOperators hT).totallyBounded_image_closedBall
    R).closure.isCompact_of_isClosed isClosed_closure

end DualPrecomp

section Witnesses

/-- Positive nontrivial witness: the dual identity on `StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2))`
maps every closed ball into a precompact set. -/
theorem isCompact_closure_precomp_id_closedBall_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜]
    (R : ℝ) :
    Nontrivial (StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2))) ∧
      IsCompact (closure
        ((ContinuousLinearMap.precomp 𝕜
          (ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2))) :
            StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2)) →L[𝕜]
              StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2))) '' Metric.closedBall 0 R)) := by
  refine ⟨?_, isCompact_closure_precomp_image_closedBall
    (TauCeti.id_mem_nuclearOperators_euclideanSpace_fin_two 𝕜).2 R⟩
  refine ⟨⟨0, EuclideanSpace.proj 0, fun h ↦ ?_⟩⟩
  have h0 := congr_arg (fun f : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2)) ↦
    f ((WithLp.equiv 2 (Fin 2 → 𝕜)).symm ![1, 0])) h
  simp at h0

/-- Negative nontrivial witness: the dual identity on `StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)` is
neither compact nor nuclear. -/
theorem not_isCompactOperator_precomp_id_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      ¬ IsCompactOperator (ContinuousLinearMap.precomp 𝕜
        (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :
          StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) →L[𝕜] StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      (ContinuousLinearMap.precomp 𝕜
        (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :
          StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) →L[𝕜] StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∉
        TauCeti.nuclearOperators 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))
          (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
  have hnt : Nontrivial (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
    obtain ⟨x, y, hxy⟩ := (TauCeti.not_id_mem_nuclearOperators_lp_two 𝕜).1
    obtain ⟨f, hf⟩ := exists_dual_vector 𝕜 (x - y) (norm_ne_zero_iff.2 (sub_ne_zero.2 hxy))
    exact ⟨⟨0, f, fun h ↦ by
      have h0 := congr_arg (fun g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) ↦ g (x - y)) h
      rw [zero_apply, hf.2] at h0
      exact norm_ne_zero_iff.2 (sub_ne_zero.2 hxy) (RCLike.ofReal_eq_zero.1 h0.symm)⟩⟩
  have hnc : ¬ IsCompactOperator (ContinuousLinearMap.precomp 𝕜
      (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :
        StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) →L[𝕜] StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
    intro hcomp
    have hid : (ContinuousLinearMap.precomp 𝕜
        (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :
          StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) →L[𝕜] StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) =
        ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) := by ext f x; rfl
    rw [hid] at hcomp
    have : FiniteDimensional 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
      FiniteDimensional.of_isCompactOperator_id (𝕜 := 𝕜) hcomp
    have : FiniteDimensional 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))) :=
      ContinuousLinearMap.finiteDimensional
    let f : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
      NormedSpace.inclusionInDoubleDualLi 𝕜
    have : IsNoetherianRing 𝕜 := inferInstance
    have : IsNoetherian 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))) :=
      @isNoetherian_of_isNoetherianRing_of_finite 𝕜
        (StrongDual 𝕜 (StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))) _ _ _ _ _
    have hfin : FiniteDimensional 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
      Module.Finite.of_injective f.toLinearMap f.injective
    exact (TauCeti.not_id_mem_nuclearOperators_lp_two 𝕜).2.1
      ((isCompactOperator_id_iff_finiteDimensional (𝕜 := 𝕜) (E := lp (fun _ : ℕ ↦ 𝕜) 2)).2 hfin)
  exact ⟨hnt, hnc, fun h ↦ hnc (TauCeti.isCompactOperator_of_mem_nuclearOperators h)⟩

end Witnesses

end LocallyConvex

end PaperLib
