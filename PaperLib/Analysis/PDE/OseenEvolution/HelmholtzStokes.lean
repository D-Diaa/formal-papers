module

public import PaperLib.Analysis.PDE.OseenEvolution.RigidLift
public import PaperLib.Analysis.PDE.OseenEvolution.RigidMotion
public import PaperLib.Analysis.PDE.OseenEvolution.WeightedSolenoidal
public import PaperLib.Analysis.StokesOseenExterior.HelmholtzTriviality

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Sobolev Spaces, Helmholtz--Weyl Decomposition, Stokes Operator, and Generalized Oseen Operator

This module develops the spatial Sobolev spaces, solenoidal Banach space $L^q_\sigma(G)$,
Helmholtz--Weyl decomposition and Fujita--Kato projection $P_G$, Stokes operator $A$, and
time-dependent generalized Oseen operators $\mathcal{L}(t)$ and $L(t) = P_G \mathcal{L}(t)$ on
three-dimensional domains $G \subseteq \mathbb{R}^3$:

1. **Sobolev spaces $W^{1,q}(G)$, $W^{1,q}_0(G)$, and $W^{2,q}(G)$**: defines
   `OseenEvolution.MemSobolevW1q`, `OseenEvolution.MemSobolevW1qZero`,
   `OseenEvolution.MemSobolevW2q`, and `OseenEvolution.sobolevW2qNorm`, together with embeddings
   from the weighted Oseen space `OseenEvolution.MemOseenWeightedY`.
2. **Solenoidal Banach space $L^q_\sigma(G)$, Helmholtz--Weyl decomposition, and Fujita--Kato
   projection**: constructs the closed solenoidal subspace `OseenEvolution.solenoidalSubmodule` and
   Banach space `OseenEvolution.SolenoidalLp G q`, defines `OseenEvolution.IsHelmholtzDecompOn`,
   `OseenEvolution.HasHelmholtzDecompOn`, `OseenEvolution.helmholtzProj`, and
   `OseenEvolution.IsBoundedHelmholtzProjOn`, and proves almost-everywhere uniqueness of the
   Helmholtz decomposition on exterior $C^{1,1}$ obstacle domains
   (`OseenEvolution.IsHelmholtzDecompOn.ae_eq_of_isExteriorObstacleDomain`) as well as invariance
   $P_D w = w$ on $L^q_\sigma(D)$ under standard Lean axioms.
3. **Stokes operator $A$ and generalized Oseen operator $\mathcal{L}(t), L(t)$**: defines
   `OseenEvolution.MemStokesDomain`, `OseenEvolution.stokesOp`, `OseenEvolution.convectVec3C`,
   `OseenEvolution.oseenDriftOp`, `OseenEvolution.oseenDiffOp`, `OseenEvolution.MemOseenDomain`,
   and `OseenEvolution.oseenOp`, proving the continuous domain inclusion
   $Y_q(G) \subseteq D_q(L(t))$ (`OseenEvolution.MemOseenWeightedY.memOseenDomain`),
   $L^q(G)$ integrability of $\mathcal{L}(t)u$, and the operator splitting
   $L(t)u = Au + P\,\mathrm{drift}(t)u$.
-/

open Filter MeasureTheory Metric Set TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Real

public section

namespace OseenEvolution
open PaperLib.OseenEvolution

/-! ### 1. Sobolev Regularity Spaces $W^{1,q}(G)$, $W^{1,q}_0(G)$, and $W^{2,q}(G)$ -/

section SobolevSpaces

/-- Membership of $(u, Du)$ in the first-order Sobolev space $W^{1,q}(G; \mathbb{C}^3)$. -/
def MemSobolevW1q (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) : Prop :=
  HasWeakSpatialGradVec G u Du ∧
    MemLp u (ENNReal.ofReal q) (volume.restrict G) ∧
    MemLp Du (ENNReal.ofReal q) (volume.restrict G)

/-- Definitional unfolding of `MemSobolevW1q`. -/
theorem memSobolevW1q_def (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) :
    MemSobolevW1q G q u Du ↔
      HasWeakSpatialGradVec G u Du ∧
        MemLp u (ENNReal.ofReal q) (volume.restrict G) ∧
        MemLp Du (ENNReal.ofReal q) (volume.restrict G) :=
  Iff.rfl

/-- Characterization of `MemSobolevW1q`. -/
@[simp, grind =]
theorem memSobolevW1q_iff {G : Set Euclid3} {q : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} :
    MemSobolevW1q G q u Du ↔
      HasWeakSpatialGradVec G u Du ∧
        MemLp u (ENNReal.ofReal q) (volume.restrict G) ∧
        MemLp Du (ENNReal.ofReal q) (volume.restrict G) :=
  Iff.rfl

/-- Membership of $(u, Du)$ in $W^{1,q}(G; \mathbb{C}^3) \cap W^{1,q}_{\mathrm{loc},0}(G)$. -/
def MemSobolevW1qZero (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) : Prop :=
  MemSobolevW1q G q u Du ∧ HasZeroDirichletTraceOn G q u Du

/-- Definitional unfolding of `MemSobolevW1qZero`. -/
theorem memSobolevW1qZero_def (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) :
    MemSobolevW1qZero G q u Du ↔
      MemSobolevW1q G q u Du ∧ HasZeroDirichletTraceOn G q u Du :=
  Iff.rfl

/-- Characterization of `MemSobolevW1qZero`. -/
@[simp, grind =]
theorem memSobolevW1qZero_iff {G : Set Euclid3} {q : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} :
    MemSobolevW1qZero G q u Du ↔
      MemSobolevW1q G q u Du ∧ HasZeroDirichletTraceOn G q u Du :=
  Iff.rfl

/-- Membership of $(u, Du, D^2 u)$ in the second-order Sobolev space $W^{2,q}(G; \mathbb{C}^3)$. -/
def MemSobolevW2q (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) : Prop :=
  HasWeakSpatialHessVec G u Du D2u ∧
    MemLp u (ENNReal.ofReal q) (volume.restrict G) ∧
    MemLp Du (ENNReal.ofReal q) (volume.restrict G) ∧
    MemLp D2u (ENNReal.ofReal q) (volume.restrict G)

/-- Definitional unfolding of `MemSobolevW2q`. -/
theorem memSobolevW2q_def (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) :
    MemSobolevW2q G q u Du D2u ↔
      HasWeakSpatialHessVec G u Du D2u ∧
        MemLp u (ENNReal.ofReal q) (volume.restrict G) ∧
        MemLp Du (ENNReal.ofReal q) (volume.restrict G) ∧
        MemLp D2u (ENNReal.ofReal q) (volume.restrict G) :=
  Iff.rfl

/-- Characterization of `MemSobolevW2q`. -/
@[simp, grind =]
theorem memSobolevW2q_iff {G : Set Euclid3} {q : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C} :
    MemSobolevW2q G q u Du D2u ↔
      HasWeakSpatialHessVec G u Du D2u ∧
        MemLp u (ENNReal.ofReal q) (volume.restrict G) ∧
        MemLp Du (ENNReal.ofReal q) (volume.restrict G) ∧
        MemLp D2u (ENNReal.ofReal q) (volume.restrict G) :=
  Iff.rfl

/-- Second-order inhomogeneous Sobolev norm
$\|u\|_{W^{2,q}(G)} = \|u\|_{L^q(G)} + \|Du\|_{L^q(G)} + \|D^2 u\|_{L^q(G)}$. -/
noncomputable def sobolevW2qNorm (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) : ℝ :=
  sobolevW1qNormOn q G u Du + lpNorm D2u (ENNReal.ofReal q) (volume.restrict G)

/-- Definitional unfolding of `sobolevW2qNorm`. -/
theorem sobolevW2qNorm_def (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) :
    sobolevW2qNorm G q u Du D2u =
      sobolevW1qNormOn q G u Du + lpNorm D2u (ENNReal.ofReal q) (volume.restrict G) := by
  unfold sobolevW2qNorm; rfl

/-- Expanded three-term formula for `sobolevW2qNorm`. -/
@[simp, grind =]
theorem sobolevW2qNorm_apply (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) :
    sobolevW2qNorm G q u Du D2u =
      lpNorm u (ENNReal.ofReal q) (volume.restrict G) +
        lpNorm Du (ENNReal.ofReal q) (volume.restrict G) +
        lpNorm D2u (ENNReal.ofReal q) (volume.restrict G) := by
  rw [sobolevW2qNorm_def, sobolevW1qNormOn_def]

/-- Nonnegativity of `sobolevW2qNorm`. -/
theorem sobolevW2qNorm_nonneg (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) :
    0 ≤ sobolevW2qNorm G q u Du D2u :=
  add_nonneg (sobolevW1qNormOn_nonneg q G u Du) lpNorm_nonneg

/-- `sobolevW2qNorm` of $(0, 0, 0)$ vanishes. -/
theorem sobolevW2qNorm_zero (G : Set Euclid3) (q : ℝ) :
    sobolevW2qNorm G q 0 0 0 = 0 := by
  simp [sobolevW2qNorm]

/-- Almost-everywhere congruence for `sobolevW2qNorm`. -/
theorem sobolevW2qNorm_congr_ae {G : Set Euclid3} {q : ℝ}
    {u₁ u₂ : Euclid3 → Vec3C} {Du₁ Du₂ : Euclid3 → Mat3C} {D2u₁ D2u₂ : Euclid3 → Hess3C}
    (hu : u₁ =ᵐ[volume.restrict G] u₂) (hDu : Du₁ =ᵐ[volume.restrict G] Du₂)
    (hD2u : D2u₁ =ᵐ[volume.restrict G] D2u₂) :
    sobolevW2qNorm G q u₁ Du₁ D2u₁ = sobolevW2qNorm G q u₂ Du₂ D2u₂ := by
  simp only [sobolevW2qNorm_apply, lpNorm]
  rw [eLpNorm_congr_ae hu, eLpNorm_congr_ae hDu, eLpNorm_congr_ae hD2u]

/-- Continuous embedding $W^{2,q}(G) \hookrightarrow W^{1,q}(G)$. -/
theorem MemSobolevW2q.memSobolevW1q {G : Set Euclid3} {q : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    (h : MemSobolevW2q G q u Du D2u) :
    MemSobolevW1q G q u Du :=
  ⟨h.1.1, h.2.1, h.2.2.1⟩

/-- Norm domination $\|u\|_{W^{1,q}(G)} \le \|u\|_{W^{2,q}(G)}$. -/
theorem sobolevW1qNormOn_le_sobolevW2qNorm (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) :
    sobolevW1qNormOn q G u Du ≤ sobolevW2qNorm G q u Du D2u := by
  rw [sobolevW2qNorm_def]
  exact le_add_of_nonneg_right lpNorm_nonneg

/-- Every triple in $Y_q(G)$ belongs to $W^{2,q}(G)$. -/
theorem MemOseenWeightedY.memSobolevW2q {G : Set Euclid3} {q : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    (h : MemOseenWeightedY G q u Du D2u) :
    MemSobolevW2q G q u Du D2u := by
  have hgrad := h.memLp_grad.1
  rw [memOseenWeightedY_iff] at h
  exact ⟨h.2.2.1, h.1.memLp, hgrad, h.2.2.2.2⟩

/-- Every triple in $Y_q(G)$ belongs to $W^{1,q}_0(G)$. -/
theorem MemOseenWeightedY.memSobolevW1qZero {G : Set Euclid3} {q : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    (h : MemOseenWeightedY G q u Du D2u) :
    MemSobolevW1qZero G q u Du := by
  have hw2 := h.memSobolevW2q
  rw [memOseenWeightedY_iff] at h
  exact ⟨hw2.memSobolevW1q, h.2.1⟩

/-- Norm bound $\|u\|_{W^{2,q}(G)} \le \|u\|_{Y_q(G)}$. -/
theorem sobolevW2qNorm_le_oseenWeightedYNorm {G : Set Euclid3} {q : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    (h : MemOseenWeightedY G q u Du D2u) :
    sobolevW2qNorm G q u Du D2u ≤ oseenWeightedYNorm G q u Du D2u := by
  rw [sobolevW2qNorm_apply, oseenWeightedYNorm_def]
  linarith [h.memLp_grad.2]

end SobolevSpaces

/-! ### 2. Solenoidal Banach Space $L^q_\sigma(G)$ and Helmholtz--Weyl Decomposition -/

section HelmholtzDecomposition

/-- Typeclass helper converting `1 ≤ q` to `Fact (1 ≤ ENNReal.ofReal q)`. -/
theorem fact_one_le_ofReal {q : ℝ} (hq : 1 ≤ q) : Fact (1 ≤ ENNReal.ofReal q) :=
  ⟨ENNReal.one_le_ofReal.mpr hq⟩

private lemma memSolenoidalLp_sub {G : Set Euclid3} {q : ℝ} (hq : 1 ≤ q)
    {u v : Euclid3 → Vec3C} (hu : MemSolenoidalLp G q u) (hv : MemSolenoidalLp G q v) :
    MemSolenoidalLp G q (u - v) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ v]
  exact hu.add hq (hv.smul (-1))

/-- Complex Banach submodule $L^q_\sigma(G) \subseteq L^q(G; \mathbb{C}^3)$ of solenoidal vector
fields for $1 \le q$. -/
@[expose] noncomputable def solenoidalSubmodule (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    Submodule ℂ (Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) where
  carrier := {f | MemSolenoidalLp G q (f : Euclid3 → Vec3C)}
  zero_mem' := (memSolenoidalLp_zero G q).congr_ae (Lp.coeFn_zero _ _ _).symm
  add_mem' {f g} hf hg := by
    have hq : 1 ≤ q := ENNReal.one_le_ofReal.mp Fact.out
    exact (hf.add hq hg).congr_ae (Lp.coeFn_add f g).symm
  smul_mem' c {f} hf := (hf.smul c).congr_ae (Lp.coeFn_smul c f).symm

/-- Definitional membership characterization for `solenoidalSubmodule`. -/
@[simp, grind =]
theorem mem_solenoidalSubmodule_iff {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {f : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)} :
    f ∈ solenoidalSubmodule G q ↔ MemSolenoidalLp G q (f : Euclid3 → Vec3C) :=
  Iff.rfl

/-- Banach space $L^q_\sigma(G)$ of solenoidal $L^q(G; \mathbb{C}^3)$ vector fields ($q \ge 1$). -/
abbrev SolenoidalLp (G : Set Euclid3) (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] : Type :=
  solenoidalSubmodule G q

private lemma lp_norm_sub_toLp_eq {G : Set Euclid3} {q : ℝ}
    (f : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G))
    {φ : Euclid3 → Vec3C} (hφ : MemLp φ (ENNReal.ofReal q) (volume.restrict G)) :
    ‖f - hφ.toLp φ‖ =
      lpNorm ((f : Euclid3 → Vec3C) - φ) (ENNReal.ofReal q) (volume.restrict G) := by
  rw [Lp.norm_def, lpNorm, eLpNorm_congr_ae ((Lp.coeFn_sub f (hφ.toLp φ)).trans
    (EventuallyEq.rfl.sub hφ.coeFn_toLp))]

/-- The solenoidal submodule $L^q_\sigma(G)$ is closed in $L^q(G; \mathbb{C}^3)$ for $q \ge 1$. -/
theorem isClosed_solenoidalSubmodule (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    IsClosed (solenoidalSubmodule G q : Set (Lp Vec3C (ENNReal.ofReal q) (volume.restrict G))) := by
  rw [← closure_eq_iff_isClosed]
  refine Subset.antisymm (fun f hf ↦ ?_) subset_closure
  rw [Metric.mem_closure_iff] at hf
  have hex : ∀ n : ℕ, ∃ φ : Euclid3 → Vec3C, IsSmoothCompactSolenoidalTestOn G φ ∧
      lpNorm ((f : Euclid3 → Vec3C) - φ) (ENNReal.ofReal q) (volume.restrict G) <
        (1 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < (1 : ℝ) / (2 * ((n : ℝ) + 1)) := by positivity
    obtain ⟨g, hg_mem, hdist⟩ := hf _ hpos
    rw [SetLike.mem_coe, mem_solenoidalSubmodule_iff, memSolenoidalLp_iff] at hg_mem
    obtain ⟨φseq, hφ_test, htend⟩ := hg_mem.2
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend _ hpos
    have hφN_lp : MemLp (φseq N) (ENNReal.ofReal q) (volume.restrict G) :=
      (memLp_of_isSmoothCompactVec3TestOn_lp (isSmoothCompactSolenoidalTestOn_iff.mp (hφ_test N)).1
        (ENNReal.ofReal q)).1
    refine ⟨φseq N, hφ_test N, ?_⟩
    rw [← lp_norm_sub_toLp_eq f hφN_lp]
    have htri : ‖f - hφN_lp.toLp (φseq N)‖ ≤ ‖f - g‖ + ‖g - hφN_lp.toLp (φseq N)‖ :=
      norm_sub_le_norm_sub_add_norm_sub f g (hφN_lp.toLp (φseq N))
    have h2 : ‖g - hφN_lp.toLp (φseq N)‖ < (1 : ℝ) / (2 * ((n : ℝ) + 1)) := by
      rw [lp_norm_sub_toLp_eq g hφN_lp]
      simpa [Real.dist_eq, abs_of_nonneg lpNorm_nonneg] using hN N le_rfl
    have h1 : ‖f - g‖ < (1 : ℝ) / (2 * ((n : ℝ) + 1)) := by
      simpa [dist_eq_norm] using hdist
    have hsum : (1 : ℝ) / (2 * ((n : ℝ) + 1)) + (1 : ℝ) / (2 * ((n : ℝ) + 1)) =
        (1 : ℝ) / ((n : ℝ) + 1) := by
      field_simp
      ring
    linarith
  choose φseq hφ_test hφ_bound using hex
  rw [SetLike.mem_coe, mem_solenoidalSubmodule_iff, memSolenoidalLp_iff]
  refine ⟨Lp.memLp f, φseq, hφ_test, ?_⟩
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ (hφ_bound n).le) ?_
  simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))

noncomputable instance instCompleteSpaceSolenoidalLp (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    CompleteSpace (SolenoidalLp G q) :=
  (isClosed_solenoidalSubmodule G q).completeSpace_coe

/-- Embed a function $u \in L^q_\sigma(G)$ into the Banach space `SolenoidalLp G q`. -/
noncomputable def toSolenoidalLp {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {u : Euclid3 → Vec3C} (hu : MemSolenoidalLp G q u) : SolenoidalLp G q :=
  ⟨hu.memLp.toLp u, hu.congr_ae hu.memLp.coeFn_toLp.symm⟩

/-- Definitional unfolding of `toSolenoidalLp`. -/
theorem toSolenoidalLp_def {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {u : Euclid3 → Vec3C} (hu : MemSolenoidalLp G q u) :
    (toSolenoidalLp q hu : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) = hu.memLp.toLp u := by
  unfold toSolenoidalLp; rfl

/-- Almost-everywhere equality between `toSolenoidalLp q hu` and `u`. -/
theorem coeFn_toSolenoidalLp_ae {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {u : Euclid3 → Vec3C} (hu : MemSolenoidalLp G q u) :
    ((toSolenoidalLp q hu : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) :
      Euclid3 → Vec3C) =ᵐ[volume.restrict G] u :=
  hu.memLp.coeFn_toLp

/-- Norm identity in `SolenoidalLp G q`. -/
theorem norm_solenoidalLp_eq {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] (f : SolenoidalLp G q) :
    ‖f‖ = lpNorm ((f : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
      (ENNReal.ofReal q) (volume.restrict G) := by
  change ‖(f : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G))‖ = _
  rw [Lp.norm_def, lpNorm]

/-- Norm of `toSolenoidalLp q hu` equals `lpNorm u (ENNReal.ofReal q) (volume.restrict G)`. -/
theorem norm_toSolenoidalLp {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {u : Euclid3 → Vec3C} (hu : MemSolenoidalLp G q u) :
    ‖toSolenoidalLp q hu‖ = lpNorm u (ENNReal.ofReal q) (volume.restrict G) := by
  rw [norm_solenoidalLp_eq, lpNorm, lpNorm, eLpNorm_congr_ae (coeFn_toSolenoidalLp_ae q hu)]

/-- Helmholtz--Weyl decomposition $f = u + \nabla p$ on $G \subseteq \mathbb{R}^3$ in $L^q(G)$:
$u \in L^q_\sigma(G)$, $p \in L^q_{\mathrm{loc}}(\overline{G})$ has weak gradient
$\nabla p \in L^q(G)$, and $f = u + \nabla p$ a.e. on $G$. -/
def IsHelmholtzDecompOn (G : Set Euclid3) (q : ℝ)
    (f u : Euclid3 → Vec3C) (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C) : Prop :=
  MemSolenoidalLp G q u ∧
    HasWeakGradScalarOn G p Dp ∧
    MemLp Dp (ENNReal.ofReal q) (volume.restrict G) ∧
    (∀ R : ℝ, 0 < R → MemLp p (ENNReal.ofReal q) (volume.restrict (exteriorTrunc G R))) ∧
    f =ᵐ[volume.restrict G] u + Dp

/-- Definitional unfolding of `IsHelmholtzDecompOn`. -/
theorem isHelmholtzDecompOn_def (G : Set Euclid3) (q : ℝ)
    (f u : Euclid3 → Vec3C) (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C) :
    IsHelmholtzDecompOn G q f u p Dp ↔
      MemSolenoidalLp G q u ∧
        HasWeakGradScalarOn G p Dp ∧
        MemLp Dp (ENNReal.ofReal q) (volume.restrict G) ∧
        (∀ R : ℝ, 0 < R → MemLp p (ENNReal.ofReal q) (volume.restrict (exteriorTrunc G R))) ∧
        f =ᵐ[volume.restrict G] u + Dp :=
  Iff.rfl

/-- Characterization of `IsHelmholtzDecompOn`. -/
@[simp, grind =]
theorem isHelmholtzDecompOn_iff {G : Set Euclid3} {q : ℝ}
    {f u : Euclid3 → Vec3C} {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C} :
    IsHelmholtzDecompOn G q f u p Dp ↔
      MemSolenoidalLp G q u ∧
        HasWeakGradScalarOn G p Dp ∧
        MemLp Dp (ENNReal.ofReal q) (volume.restrict G) ∧
        (∀ R : ℝ, 0 < R → MemLp p (ENNReal.ofReal q) (volume.restrict (exteriorTrunc G R))) ∧
        f =ᵐ[volume.restrict G] u + Dp :=
  Iff.rfl

private lemma hasWeakGradScalarOn_zero (G : Set Euclid3) :
    HasWeakGradScalarOn G (0 : Euclid3 → ℂ) (0 : Euclid3 → Vec3C) := by
  intro k
  refine ⟨⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun φ _ ↦ by simp⟩,
    ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun φ _ ↦ by simp⟩⟩

private lemma hasWeakGradScalarOn_sub {G : Set Euclid3}
    {p₁ p₂ : Euclid3 → ℂ} {Dp₁ Dp₂ : Euclid3 → Vec3C}
    (hp₁ : HasWeakGradScalarOn G p₁ Dp₁) (hp₂ : HasWeakGradScalarOn G p₂ Dp₂) :
    HasWeakGradScalarOn G (p₁ - p₂) (Dp₁ - Dp₂) :=
  fun k ↦ (hp₁ k).sub (hp₂ k)

/-- Every solenoidal field $f \in L^q_\sigma(G)$ admits the trivial Helmholtz decomposition
$f = f + \nabla 0$. -/
theorem MemSolenoidalLp.isHelmholtzDecompOn {G : Set Euclid3} {q : ℝ}
    {f : Euclid3 → Vec3C} (hf : MemSolenoidalLp G q f) :
    IsHelmholtzDecompOn G q f f 0 0 :=
  ⟨hf, hasWeakGradScalarOn_zero G, MemLp.zero, fun _ _ ↦ MemLp.zero, by simp⟩

/-- Every pure gradient $Dp = \nabla p \in L^q(G)$ with $p \in L^q_{\mathrm{loc}}(\overline{G})$
admits the Helmholtz decomposition $Dp = 0 + \nabla p$. -/
theorem isHelmholtzDecompOn_grad {G : Set Euclid3} {q : ℝ}
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C}
    (hp : HasWeakGradScalarOn G p Dp) (hDp : MemLp Dp (ENNReal.ofReal q) (volume.restrict G))
    (hp_loc : ∀ R : ℝ, 0 < R → MemLp p (ENNReal.ofReal q) (volume.restrict (exteriorTrunc G R))) :
    IsHelmholtzDecompOn G q Dp 0 p Dp :=
  ⟨memSolenoidalLp_zero G q, hp, hDp, hp_loc, by simp⟩

private lemma integrable_dot_vec3C {μ : Measure Euclid3} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hinv : p⁻¹ + q⁻¹ = (1 : ℝ)⁻¹) {a b : Euclid3 → Vec3C}
    (ha : MemLp a (ENNReal.ofReal p) μ) (hb : MemLp b (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ ∑ j : Fin 3, a x j * b x j) μ ∧
      ‖∫ x, ∑ j : Fin 3, a x j * b x j ∂μ‖ ≤
        lpNorm a (ENNReal.ofReal p) μ * lpNorm b (ENNReal.ofReal q) μ := by
  have ht : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal 1) :=
    ⟨by rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
      ← ENNReal.ofReal_inv_of_pos zero_lt_one,
      ← ENNReal.ofReal_add (inv_nonneg.2 hp.le) (inv_nonneg.2 hq.le), hinv]⟩
  have hprod : Integrable (fun x ↦ ‖a x‖ * ‖b x‖) μ := by
    simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using
      ha.norm.fun_mul hb.norm (hpqr := ht)
  have hmeas : AEStronglyMeasurable (fun x ↦ ∑ j : Fin 3, a x j * b x j) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable ha.aestronglyMeasurable).mul
        ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable hb.aestronglyMeasurable)
  have hint : Integrable (fun x ↦ ∑ j : Fin 3, a x j * b x j) μ :=
    hprod.mono' hmeas (Eventually.of_forall fun x ↦ norm_sum_mul_vec3_le (a x) (b x))
  have hhold : lpNorm (fun x ↦ ‖a x‖ * ‖b x‖) (ENNReal.ofReal 1) μ ≤
      lpNorm (fun x ↦ ‖a x‖) (ENNReal.ofReal p) μ *
        lpNorm (fun x ↦ ‖b x‖) (ENNReal.ofReal q) μ := by
    rw [lpNorm, lpNorm, lpNorm, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono
      (ENNReal.mul_ne_top ha.norm.eLpNorm_lt_top.ne hb.norm.eLpNorm_lt_top.ne) ?_
    change eLpNorm ((fun x ↦ ‖a x‖) • fun x ↦ ‖b x‖) _ _ ≤ _
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr zero_lt_one) (hpqr := ht)
  rw [ENNReal.ofReal_one, lpNorm_one_eq_integral_norm hprod.aestronglyMeasurable,
    lpNorm_norm ha.aestronglyMeasurable, lpNorm_norm hb.aestronglyMeasurable] at hhold
  have hle : ‖∫ x, ∑ j : Fin 3, a x j * b x j ∂μ‖ ≤
      lpNorm a (ENNReal.ofReal p) μ * lpNorm b (ENNReal.ofReal q) μ := by
    calc ‖∫ x, ∑ j : Fin 3, a x j * b x j ∂μ‖
        ≤ ∫ x, ‖∑ j : Fin 3, a x j * b x j‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖a x‖ * ‖b x‖ ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hprod
            (Eventually.of_forall fun x ↦ norm_sum_mul_vec3_le (a x) (b x))
      _ ≤ lpNorm a (ENNReal.ofReal p) μ * lpNorm b (ENNReal.ofReal q) μ := by
          simpa only [norm_mul, norm_norm] using hhold
  exact ⟨hint, hle⟩

private lemma tendsto_setIntegral_truncated_of_memSolenoidalLp {D : Set Euclid3} {q : ℝ}
    (hq : 1 < q) {w : Euclid3 → Vec3C} (hw : MemSolenoidalLp D q w)
    {φseq : ℕ → Euclid3 → Vec3C}
    (hφ : ∀ n : ℕ, IsSmoothCompactSolenoidalTestOn D (φseq n))
    (htend : Tendsto (fun n ↦ lpNorm (w - φseq n) (ENNReal.ofReal q) (volume.restrict D))
      atTop (𝓝 0))
    (R : ℝ) (Ψ : Euclid3 → Vec3C)
    (hΨ : MemLp Ψ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (truncatedDomain D R))) :
    Tendsto
      (fun n ↦ ∫ x in truncatedDomain D R, ∑ j : Fin 3, φseq n x j * Ψ x j) atTop
      (𝓝 (∫ x in truncatedDomain D R, ∑ j : Fin 3, w x j * Ψ x j)) := by
  set q' := q / (q - 1)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'0 : 0 < q' := div_pos hq0 (sub_pos.mpr hq)
  have hinv : q⁻¹ + q'⁻¹ = (1 : ℝ)⁻¹ := by
    dsimp [q']
    rw [inv_div]
    field_simp [hq0.ne']
    ring
  set DR := truncatedDomain D R
  have hDR_sub : DR ⊆ D := fun _ hx ↦ (mem_truncatedDomain.mp hx).1
  have hw_DR : MemLp w (ENNReal.ofReal q) (volume.restrict DR) :=
    hw.memLp.mono_measure (Measure.restrict_mono hDR_sub le_rfl)
  obtain ⟨hint_w, _⟩ := integrable_dot_vec3C hq0 hq'0 hinv hw_DR hΨ
  have hdiff_bound : ∀ n : ℕ,
      ‖(∫ x in DR, ∑ j : Fin 3, φseq n x j * Ψ x j) -
        (∫ x in DR, ∑ j : Fin 3, w x j * Ψ x j)‖ ≤
        lpNorm (w - φseq n) (ENNReal.ofReal q) (volume.restrict D) *
          lpNorm Ψ (ENNReal.ofReal q') (volume.restrict DR) := by
    intro n
    have hφ_D : MemLp (φseq n) (ENNReal.ofReal q) (volume.restrict D) :=
      (memLp_of_isSmoothCompactVec3TestOn_lp
        (isSmoothCompactSolenoidalTestOn_iff.mp (hφ n)).1 (ENNReal.ofReal q)).1
    have hφ_DR : MemLp (φseq n) (ENNReal.ofReal q) (volume.restrict DR) :=
      hφ_D.mono_measure (Measure.restrict_mono hDR_sub le_rfl)
    obtain ⟨hint_φ, _⟩ := integrable_dot_vec3C hq0 hq'0 hinv hφ_DR hΨ
    obtain ⟨_, hhold⟩ := integrable_dot_vec3C hq0 hq'0 hinv (hφ_DR.sub hw_DR) hΨ
    have heq_sub :
        (∫ x in DR, ∑ j : Fin 3, φseq n x j * Ψ x j) -
          (∫ x in DR, ∑ j : Fin 3, w x j * Ψ x j) =
          ∫ x in DR, ∑ j : Fin 3, (φseq n x - w x) j * Ψ x j := by
      rw [← integral_sub hint_φ hint_w]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [heq_sub]
    refine hhold.trans (mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg)
    calc lpNorm (φseq n - w) (ENNReal.ofReal q) (volume.restrict DR)
        = lpNorm (w - φseq n) (ENNReal.ofReal q) (volume.restrict DR) := by
          rw [← neg_sub w (φseq n), lpNorm_neg]
      _ ≤ lpNorm (w - φseq n) (ENNReal.ofReal q) (volume.restrict D) := by
          rw [lpNorm, lpNorm]
          exact ENNReal.toReal_mono (hw.memLp.sub hφ_D).eLpNorm_lt_top.ne
            (eLpNorm_mono_measure _ (Measure.restrict_mono hDR_sub le_rfl))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_bound ?_
  simpa using htend.mul_const (lpNorm Ψ (ENNReal.ofReal q') (volume.restrict DR))

/-- **Uniqueness of the Helmholtz--Weyl Decomposition on Exterior $C^{1,1}$ Obstacle Domains**:
if $D \subset \mathbb{R}^3$ is an exterior $C^{1,1}$ obstacle domain, $1 < q < \infty$, and
$f = u_1 + \nabla p_1 = u_2 + \nabla p_2$ are two Helmholtz decompositions in $L^q(D)$, then
$u_1 = u_2$ and $\nabla p_1 = \nabla p_2$ almost everywhere on $D$. -/
theorem IsHelmholtzDecompOn.ae_eq_of_isExteriorObstacleDomain {D : Set Euclid3}
    (hD : IsExteriorObstacleDomain D) {q : ℝ} (hq : 1 < q)
    {f u₁ u₂ : Euclid3 → Vec3C} {p₁ p₂ : Euclid3 → ℂ} {Dp₁ Dp₂ : Euclid3 → Vec3C}
    (h₁ : IsHelmholtzDecompOn D q f u₁ p₁ Dp₁)
    (h₂ : IsHelmholtzDecompOn D q f u₂ p₂ Dp₂) :
    u₁ =ᵐ[volume.restrict D] u₂ ∧ Dp₁ =ᵐ[volume.restrict D] Dp₂ := by
  have hw_sol : MemSolenoidalLp D q (u₁ - u₂) := memSolenoidalLp_sub hq.le h₁.1 h₂.1
  have hDp_grad : HasWeakGradScalarOn D (p₁ - p₂) (Dp₁ - Dp₂) :=
    hasWeakGradScalarOn_sub h₁.2.1 h₂.2.1
  have hDp_lp : MemLp (Dp₁ - Dp₂) (ENNReal.ofReal q) (volume.restrict D) :=
    h₁.2.2.1.sub h₂.2.2.1
  obtain ⟨hw_lp, φseq, hφ, htend⟩ := memSolenoidalLp_iff.mp hw_sol
  have hsum0 : ∀ᵐ x ∂(volume.restrict D), (u₁ - u₂) x + (Dp₁ - Dp₂) x = 0 := by
    filter_upwards [h₁.2.2.2.2, h₂.2.2.2.2] with x hx1 hx2
    simp only [Pi.sub_apply, Pi.add_apply] at hx1 hx2 ⊢
    have hsub : u₁ x + Dp₁ x = u₂ x + Dp₂ x := hx1.symm.trans hx2
    calc u₁ x - u₂ x + (Dp₁ x - Dp₂ x)
        = (u₁ x + Dp₁ x) - (u₂ x + Dp₂ x) := by abel
      _ = 0 := by rw [hsub, sub_self]
  obtain ⟨hw0, hDp0⟩ := helmholtz_triviality_conjunct2
    hD.isExteriorCkHolderDomain q (u₁ - u₂) (p₁ - p₂) (Dp₁ - Dp₂)
    φseq (fun n ↦ classicalGradVec3C (φseq n)) hq hw_lp hDp_grad hDp_lp
    (fun n ↦ ⟨hasZeroDirichletTraceOn_of_isSmoothCompactVec3TestOn q
        (isSmoothCompactSolenoidalTestOn_iff.mp (hφ n)).1,
      Eventually.of_forall fun x ↦ (isSmoothCompactSolenoidalTestOn_iff.mp (hφ n)).2 x⟩)
    (fun R _ _ Ψ hΨ ↦
      tendsto_setIntegral_truncated_of_memSolenoidalLp hq hw_sol hφ htend R Ψ hΨ)
    hsum0
  exact ⟨hw0.mono fun x hx ↦ sub_eq_zero.mp hx, hDp0.mono fun x hx ↦ sub_eq_zero.mp hx⟩

/-- Existence of a Helmholtz--Weyl decomposition for $f$ on $G$ in $L^q(G)$. -/
def HasHelmholtzDecompOn (G : Set Euclid3) (q : ℝ) (f : Euclid3 → Vec3C) : Prop :=
  ∃ u p Dp, IsHelmholtzDecompOn G q f u p Dp

/-- Definitional unfolding of `HasHelmholtzDecompOn`. -/
theorem hasHelmholtzDecompOn_def (G : Set Euclid3) (q : ℝ) (f : Euclid3 → Vec3C) :
    HasHelmholtzDecompOn G q f ↔ ∃ u p Dp, IsHelmholtzDecompOn G q f u p Dp :=
  Iff.rfl

/-- Characterization of `HasHelmholtzDecompOn`. -/
@[simp, grind =]
theorem hasHelmholtzDecompOn_iff {G : Set Euclid3} {q : ℝ} {f : Euclid3 → Vec3C} :
    HasHelmholtzDecompOn G q f ↔ ∃ u p Dp, IsHelmholtzDecompOn G q f u p Dp :=
  Iff.rfl

/-- Every solenoidal field $f \in L^q_\sigma(G)$ admits a Helmholtz decomposition. -/
theorem MemSolenoidalLp.hasHelmholtzDecompOn {G : Set Euclid3} {q : ℝ}
    {f : Euclid3 → Vec3C} (hf : MemSolenoidalLp G q f) :
    HasHelmholtzDecompOn G q f :=
  ⟨f, 0, 0, hf.isHelmholtzDecompOn⟩

/-- Fujita--Kato / Helmholtz projection $P_{G,q} f \in L^q_\sigma(G)$ extracting the solenoidal
component of $f$ when `HasHelmholtzDecompOn G q f` holds, and $0$ otherwise. -/
noncomputable def helmholtzProj (G : Set Euclid3) (q : ℝ) (f : Euclid3 → Vec3C) :
    Euclid3 → Vec3C := by
  classical
  exact if h : HasHelmholtzDecompOn G q f then (hasHelmholtzDecompOn_iff.mp h).choose else 0

/-- Definitional unfolding of `helmholtzProj`. -/
theorem helmholtzProj_def (G : Set Euclid3) (q : ℝ) (f : Euclid3 → Vec3C) :
    helmholtzProj G q f =
      @dite (Euclid3 → Vec3C) (HasHelmholtzDecompOn G q f) (Classical.propDecidable _)
        (fun h ↦ (hasHelmholtzDecompOn_iff.mp h).choose) (fun _ ↦ 0) := by
  unfold helmholtzProj; rfl

/-- `helmholtzProj G q f` always lies in $L^q_\sigma(G)$. -/
theorem memSolenoidalLp_helmholtzProj (G : Set Euclid3) (q : ℝ) (f : Euclid3 → Vec3C) :
    MemSolenoidalLp G q (helmholtzProj G q f) := by
  rw [helmholtzProj_def]
  split_ifs with h
  · exact (hasHelmholtzDecompOn_iff.mp h).choose_spec.choose_spec.choose_spec.1
  · exact memSolenoidalLp_zero G q

/-- On an exterior $C^{1,1}$ obstacle domain $D$ ($q > 1$), `helmholtzProj D q f` agrees
almost everywhere on $D$ with the solenoidal part $u$ of any Helmholtz decomposition of $f$. -/
theorem IsHelmholtzDecompOn.helmholtzProj_ae_eq {D : Set Euclid3}
    (hD : IsExteriorObstacleDomain D) {q : ℝ} (hq : 1 < q)
    {f u : Euclid3 → Vec3C} {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C}
    (hf : IsHelmholtzDecompOn D q f u p Dp) :
    helmholtzProj D q f =ᵐ[volume.restrict D] u := by
  have hex : HasHelmholtzDecompOn D q f := ⟨u, p, Dp, hf⟩
  rw [helmholtzProj_def, dite_eq_left_of_eq_true (eq_true hex)]
  have hdec := (hasHelmholtzDecompOn_iff.mp hex).choose_spec.choose_spec.choose_spec
  exact (hdec.ae_eq_of_isExteriorObstacleDomain hD hq hf).1

/-- Invariance $P_D w = w$ a.e. on $D$ for every solenoidal field $w \in L^q_\sigma(D)$
($q > 1$). -/
theorem helmholtzProj_ae_eq_self {D : Set Euclid3} (hD : IsExteriorObstacleDomain D)
    {q : ℝ} (hq : 1 < q) {w : Euclid3 → Vec3C} (hw : MemSolenoidalLp D q w) :
    helmholtzProj D q w =ᵐ[volume.restrict D] w :=
  hw.isHelmholtzDecompOn.helmholtzProj_ae_eq hD hq

/-- Annihilation $P_D(\nabla p) = 0$ a.e. on $D$ for pure gradient fields ($q > 1$). -/
theorem helmholtzProj_grad_ae_zero {D : Set Euclid3} (hD : IsExteriorObstacleDomain D)
    {q : ℝ} (hq : 1 < q) {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C}
    (hp : HasWeakGradScalarOn D p Dp) (hDp : MemLp Dp (ENNReal.ofReal q) (volume.restrict D))
    (hp_loc : ∀ R : ℝ, 0 < R → MemLp p (ENNReal.ofReal q) (volume.restrict (exteriorTrunc D R))) :
    helmholtzProj D q Dp =ᵐ[volume.restrict D] 0 :=
  (isHelmholtzDecompOn_grad hp hDp hp_loc).helmholtzProj_ae_eq hD hq

/-- Almost-everywhere congruence of `helmholtzProj D q` on exterior $C^{1,1}$ obstacle domains. -/
theorem helmholtzProj_congr_ae {D : Set Euclid3} (hD : IsExteriorObstacleDomain D)
    {q : ℝ} (hq : 1 < q) {f₁ f₂ : Euclid3 → Vec3C}
    (h1 : HasHelmholtzDecompOn D q f₁) (heq : f₁ =ᵐ[volume.restrict D] f₂) :
    helmholtzProj D q f₁ =ᵐ[volume.restrict D] helmholtzProj D q f₂ := by
  obtain ⟨u, p, Dp, hdec⟩ := h1
  have hdec2 : IsHelmholtzDecompOn D q f₂ u p Dp :=
    ⟨hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2.1, heq.symm.trans hdec.2.2.2.2⟩
  exact (hdec.helmholtzProj_ae_eq hD hq).trans (hdec2.helmholtzProj_ae_eq hD hq).symm

/-- Weighted boundedness predicate for the Fujita--Kato projection on $L^q_\alpha(G)$:
$\|\rho^\alpha P_G f\|_{q,G} \le C \|\rho^\alpha f\|_{q,G}$ for all $f \in L^q_\alpha(G)$. -/
def IsBoundedHelmholtzProjOn (G : Set Euclid3) (q α C : ℝ) : Prop :=
  0 < C ∧ ∀ f : Euclid3 → Vec3C,
    MemWeightedLp G (ENNReal.ofReal q) α f →
      HasHelmholtzDecompOn G q f ∧
        weightedLpNorm G (ENNReal.ofReal q) α (helmholtzProj G q f) ≤
          C * weightedLpNorm G (ENNReal.ofReal q) α f

/-- Definitional unfolding of `IsBoundedHelmholtzProjOn`. -/
theorem isBoundedHelmholtzProjOn_def (G : Set Euclid3) (q α C : ℝ) :
    IsBoundedHelmholtzProjOn G q α C ↔
      0 < C ∧ ∀ f : Euclid3 → Vec3C,
        MemWeightedLp G (ENNReal.ofReal q) α f →
          HasHelmholtzDecompOn G q f ∧
            weightedLpNorm G (ENNReal.ofReal q) α (helmholtzProj G q f) ≤
              C * weightedLpNorm G (ENNReal.ofReal q) α f :=
  Iff.rfl

/-- Characterization of `IsBoundedHelmholtzProjOn`. -/
@[simp, grind =]
theorem isBoundedHelmholtzProjOn_iff {G : Set Euclid3} {q α C : ℝ} :
    IsBoundedHelmholtzProjOn G q α C ↔
      0 < C ∧ ∀ f : Euclid3 → Vec3C,
        MemWeightedLp G (ENNReal.ofReal q) α f →
          HasHelmholtzDecompOn G q f ∧
            weightedLpNorm G (ENNReal.ofReal q) α (helmholtzProj G q f) ≤
              C * weightedLpNorm G (ENNReal.ofReal q) α f :=
  Iff.rfl

end HelmholtzDecomposition

/-! ### 3. Stokes Operator $A$ and Generalized Oseen Operator $\mathcal{L}(t), L(t)$ -/

section StokesAndOseenOperators

/-- Domain $D_q(A) = L^q_\sigma(G) \cap W^{1,q}_0(G) \cap W^{2,q}(G)$ of the Stokes operator. -/
def MemStokesDomain (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) : Prop :=
  MemSolenoidalLp G q u ∧
    HasZeroDirichletTraceOn G q u Du ∧
    HasWeakSpatialHessVec G u Du D2u ∧
    MemLp Du (ENNReal.ofReal q) (volume.restrict G) ∧
    MemLp D2u (ENNReal.ofReal q) (volume.restrict G)

/-- Definitional unfolding of `MemStokesDomain`. -/
theorem memStokesDomain_def (G : Set Euclid3) (q : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) :
    MemStokesDomain G q u Du D2u ↔
      MemSolenoidalLp G q u ∧
        HasZeroDirichletTraceOn G q u Du ∧
        HasWeakSpatialHessVec G u Du D2u ∧
        MemLp Du (ENNReal.ofReal q) (volume.restrict G) ∧
        MemLp D2u (ENNReal.ofReal q) (volume.restrict G) :=
  Iff.rfl

/-- Characterization of `MemStokesDomain`. -/
@[simp, grind =]
theorem memStokesDomain_iff {G : Set Euclid3} {q : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C} :
    MemStokesDomain G q u Du D2u ↔
      MemSolenoidalLp G q u ∧
        HasZeroDirichletTraceOn G q u Du ∧
        HasWeakSpatialHessVec G u Du D2u ∧
        MemLp Du (ENNReal.ofReal q) (volume.restrict G) ∧
        MemLp D2u (ENNReal.ofReal q) (volume.restrict G) :=
  Iff.rfl

/-- Every triple in $Y_q(G)$ belongs to $D_q(A)$. -/
theorem MemOseenWeightedY.memStokesDomain {G : Set Euclid3} {q : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    (h : MemOseenWeightedY G q u Du D2u) :
    MemStokesDomain G q u Du D2u := by
  have hgrad := h.memLp_grad.1
  rw [memOseenWeightedY_iff] at h
  exact ⟨h.1, h.2.1, h.2.2.1, hgrad, h.2.2.2.2⟩

/-- Stokes operator action $A u = -P_G \Delta u = P_G(-\Delta u)$ on $G$. -/
noncomputable def stokesOp (G : Set Euclid3) (q : ℝ) (D2u : Euclid3 → Hess3C) :
    Euclid3 → Vec3C :=
  helmholtzProj G q (fun x ↦ -laplacianOfHess (D2u x))

/-- Definitional unfolding of `stokesOp`. -/
theorem stokesOp_def (G : Set Euclid3) (q : ℝ) (D2u : Euclid3 → Hess3C) :
    stokesOp G q D2u = helmholtzProj G q (fun x ↦ -laplacianOfHess (D2u x)) := by
  unfold stokesOp; rfl

/-- `stokesOp G q D2u` always belongs to $L^q_\sigma(G)$. -/
theorem memSolenoidalLp_stokesOp (G : Set Euclid3) (q : ℝ) (D2u : Euclid3 → Hess3C) :
    MemSolenoidalLp G q (stokesOp G q D2u) :=
  memSolenoidalLp_helmholtzProj G q _

/-- Stokes operator valued in the Banach space `SolenoidalLp G q`. -/
noncomputable def stokesSolenoidalOp (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] (D2u : Euclid3 → Hess3C) : SolenoidalLp G q :=
  toSolenoidalLp q (memSolenoidalLp_stokesOp G q D2u)

/-- Definitional unfolding of `stokesSolenoidalOp`. -/
theorem stokesSolenoidalOp_def (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] (D2u : Euclid3 → Hess3C) :
    stokesSolenoidalOp G q D2u = toSolenoidalLp q (memSolenoidalLp_stokesOp G q D2u) := by
  unfold stokesSolenoidalOp; rfl

/-- Complex directional convection $((w \cdot \nabla) u)_j = \sum_{k=0}^2 w_k \partial_{x_k} u_j$
for complex velocity fields $w \in \mathbb{C}^3$ and gradient matrices
$Du \in \mathbb{C}^{3 \times 3}$. -/
noncomputable def convectVec3C (w : Vec3C) (Du : Mat3C) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦ ∑ k : Fin 3, w k * Du (j, k)

/-- Definitional unfolding of `convectVec3C`. -/
theorem convectVec3C_def (w : Vec3C) (Du : Mat3C) :
    convectVec3C w Du = WithLp.toLp 2 fun j : Fin 3 ↦ ∑ k : Fin 3, w k * Du (j, k) := by
  unfold convectVec3C; rfl

/-- Coordinate evaluation of `convectVec3C`. -/
@[simp, grind =]
theorem convectVec3C_apply (w : Vec3C) (Du : Mat3C) (j : Fin 3) :
    convectVec3C w Du j = ∑ k : Fin 3, w k * Du (j, k) := by
  unfold convectVec3C; rfl

/-- Left annihilation of `convectVec3C`. -/
@[simp]
theorem convectVec3C_zero_left (Du : Mat3C) : convectVec3C 0 Du = 0 := by
  ext j; simp

/-- Right annihilation of `convectVec3C`. -/
@[simp]
theorem convectVec3C_zero_right (w : Vec3C) : convectVec3C w 0 = 0 := by
  ext j; simp

/-- Compatibility of `convectVec3C` with real vector fields via `realToVec3C`. -/
@[simp]
theorem convectVec3C_realToVec3C (w : Euclid3) (Du : Mat3C) :
    convectVec3C (realToVec3C w) Du = directionalConvect w Du := by
  ext j; simp

/-- Cauchy--Schwarz norm bound $\|(w \cdot \nabla) u\| \le \|w\|\,\|Du\|$. -/
theorem norm_convectVec3C_le (w : Vec3C) (Du : Mat3C) :
    ‖convectVec3C w Du‖ ≤ ‖w‖ * ‖Du‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  calc ∑ j : Fin 3, ‖convectVec3C w Du j‖ ^ 2
      ≤ ∑ j : Fin 3, (∑ k : Fin 3, ‖w k * Du (j, k)‖) ^ 2 := by
        gcongr with j; exact norm_sum_le Finset.univ fun k ↦ w k * Du (j, k)
    _ ≤ ∑ j : Fin 3, (∑ k : Fin 3, ‖w k‖ ^ 2) * ∑ k : Fin 3, ‖Du (j, k)‖ ^ 2 := by
        gcongr with j
        simpa [norm_mul] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
          (fun k ↦ ‖w k‖) (fun k ↦ ‖Du (j, k)‖)
    _ = (∑ k : Fin 3, ‖w k‖ ^ 2) * ∑ j : Fin 3, ∑ k : Fin 3, ‖Du (j, k)‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm

/-- First- and zeroth-order rigid-motion drift operator
$-(\eta(t) + \omega(t) \times x) \cdot \nabla u(x) + \omega(t) \times u(x)$. -/
noncomputable def oseenDriftOp (η velAng : ℝ → Euclid3) (t : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (x : Euclid3) : Vec3C :=
  -directionalConvect (rigidVelocity (η t) (velAng t) x) (Du x) +
    crossVec3C (realToVec3C (velAng t)) (u x)

/-- Definitional unfolding of `oseenDriftOp`. -/
theorem oseenDriftOp_def (η velAng : ℝ → Euclid3) (t : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (x : Euclid3) :
    oseenDriftOp η velAng t u Du x =
      -directionalConvect (rigidVelocity (η t) (velAng t) x) (Du x) +
        crossVec3C (realToVec3C (velAng t)) (u x) := by
  unfold oseenDriftOp; rfl

/-- Evaluation formula for `oseenDriftOp`. -/
@[simp, grind =]
theorem oseenDriftOp_apply (η velAng : ℝ → Euclid3) (t : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (x : Euclid3) :
    oseenDriftOp η velAng t u Du x =
      -directionalConvect (rigidVelocity (η t) (velAng t) x) (Du x) +
        crossVec3C (realToVec3C (velAng t)) (u x) := by
  unfold oseenDriftOp; rfl

/-- Specialization of `oseenDriftOp` to pure unit rotation $(\eta, \omega) = (0, e_0)$ agrees with
`TauCeti.PDE.rotationalDriftVal`. -/
theorem oseenDriftOp_zero_e0 (t : ℝ) (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (x : Euclid3) :
    oseenDriftOp 0 (fun _ ↦ EuclideanSpace.single 0 1) t u Du x =
      rotationalDriftVal x (u x) (Du x) := by
  ext j
  fin_cases j <;> simp [oseenDriftOp_apply, rotationalDriftVal_apply, directionalConvect_apply,
    crossEuclid3_def, crossProduct, Fin.sum_univ_three,
    crossE1Euclid3_zero, crossE1Euclid3_one, crossE1Euclid3_two,
    crossE1Vec3C_zero, crossE1Vec3C_one, crossE1Vec3C_two, EuclideanSpace.single] <;> ring

/-- Generalized Oseen differential operator
$\mathcal{L}(t) u = -\Delta u - (\eta(t) + \omega(t) \times x) \cdot \nabla u +
\omega(t) \times u$. -/
noncomputable def oseenDiffOp (η velAng : ℝ → Euclid3) (t : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) (x : Euclid3) : Vec3C :=
  -laplacianOfHess (D2u x) + oseenDriftOp η velAng t u Du x

/-- Definitional unfolding of `oseenDiffOp`. -/
theorem oseenDiffOp_def (η velAng : ℝ → Euclid3) (t : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) (x : Euclid3) :
    oseenDiffOp η velAng t u Du D2u x =
      -laplacianOfHess (D2u x) + oseenDriftOp η velAng t u Du x := by
  unfold oseenDiffOp; rfl

/-- Expanded pointwise formula for `oseenDiffOp`. -/
@[simp, grind =]
theorem oseenDiffOp_apply (η velAng : ℝ → Euclid3) (t : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) (x : Euclid3) :
    oseenDiffOp η velAng t u Du D2u x =
      -laplacianOfHess (D2u x) -
        directionalConvect (rigidVelocity (η t) (velAng t) x) (Du x) +
        crossVec3C (realToVec3C (velAng t)) (u x) := by
  rw [oseenDiffOp_def, oseenDriftOp_def, sub_eq_add_neg, add_assoc]

/-- Domain $D_q(L(t)) = \{u \in D_q(A) : (\omega(t) \times x) \cdot \nabla u \in L^q(G)\}$ of the
generalized Oseen operator $L(t)$ at time $t \ge 0$. -/
def MemOseenDomain (G : Set Euclid3) (q : ℝ) (velAng : ℝ → Euclid3) (t : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) : Prop :=
  MemStokesDomain G q u Du D2u ∧
    MemLp (fun x ↦ directionalConvect (crossEuclid3 (velAng t) x) (Du x))
      (ENNReal.ofReal q) (volume.restrict G)

/-- Definitional unfolding of `MemOseenDomain`. -/
theorem memOseenDomain_def (G : Set Euclid3) (q : ℝ) (velAng : ℝ → Euclid3) (t : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) :
    MemOseenDomain G q velAng t u Du D2u ↔
      MemStokesDomain G q u Du D2u ∧
        MemLp (fun x ↦ directionalConvect (crossEuclid3 (velAng t) x) (Du x))
          (ENNReal.ofReal q) (volume.restrict G) :=
  Iff.rfl

/-- Characterization of `MemOseenDomain`. -/
@[simp, grind =]
theorem memOseenDomain_iff {G : Set Euclid3} {q : ℝ} {velAng : ℝ → Euclid3} {t : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C} :
    MemOseenDomain G q velAng t u Du D2u ↔
      MemStokesDomain G q u Du D2u ∧
        MemLp (fun x ↦ directionalConvect (crossEuclid3 (velAng t) x) (Du x))
          (ENNReal.ofReal q) (volume.restrict G) :=
  Iff.rfl

/-- Domain inclusion $Y_q(G) \subseteq D_q(L(t))$ for every $t \in \mathbb{R}$. -/
theorem MemOseenWeightedY.memOseenDomain {G : Set Euclid3} {q : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    (h : MemOseenWeightedY G q u Du D2u) (velAng : ℝ → Euclid3) (t : ℝ) :
    MemOseenDomain G q velAng t u Du D2u := by
  have hst := h.memStokesDomain
  have hgrad := h.memLp_grad.1
  rw [memOseenWeightedY_iff, memWeightedLp_iff] at h
  refine ⟨hst, ?_⟩
  have hw1 : MemLp (weightedField 1 Du) (ENNReal.ofReal q) (volume.restrict G) := h.2.2.2.1
  have hmeas : AEStronglyMeasurable
      (fun x ↦ directionalConvect (crossEuclid3 (velAng t) x) (Du x)) (volume.restrict G) := by
    have hcont : Continuous (fun x : Euclid3 ↦ crossEuclid3 (velAng t) x) :=
      continuous_crossEuclid3.comp (continuous_const.prodMk continuous_id)
    exact continuous_directionalConvect.comp_aestronglyMeasurable
      (hcont.aestronglyMeasurable.prodMk hgrad.aestronglyMeasurable)
  have hsmul : MemLp (fun x ↦ ‖velAng t‖ • ‖weightedField 1 Du x‖)
      (ENNReal.ofReal q) (volume.restrict G) := hw1.norm.const_smul ‖velAng t‖
  refine hsmul.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [smul_eq_mul]
  calc ‖directionalConvect (crossEuclid3 (velAng t) x) (Du x)‖
      ≤ ‖crossEuclid3 (velAng t) x‖ * ‖Du x‖ := norm_directionalConvect_le _ _
    _ ≤ (‖velAng t‖ * ‖x‖) * ‖Du x‖ :=
        mul_le_mul_of_nonneg_right (norm_crossEuclid3_le (velAng t) x) (norm_nonneg _)
    _ ≤ (‖velAng t‖ * weightPow 1 x) * ‖Du x‖ := by
        gcongr
        rw [weightPow_one]
        exact le_add_of_nonneg_left zero_le_one
    _ = ‖velAng t‖ * ‖weightedField 1 Du x‖ := by
        rw [norm_weightedField, mul_assoc]

private lemma continuous_crossVec3C_left (a : Vec3C) :
    Continuous (fun v : Vec3C ↦ crossVec3C a v) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  have hv : ∀ i : Fin 3, Continuous (fun v : Vec3C ↦ v i) := fun i ↦
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) i
  fin_cases j <;> simp only [crossProduct] <;> fun_prop

/-- For every $(u, Du, D^2 u) \in D_q(L(t))$, the differential expression $\mathcal{L}(t)u$ belongs
to $L^q(G; \mathbb{C}^3)$. -/
theorem MemOseenDomain.memLp_oseenDiffOp {G : Set Euclid3} {q : ℝ}
    {η velAng : ℝ → Euclid3} {t : ℝ}
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    (h : MemOseenDomain G q velAng t u Du D2u) :
    MemLp (oseenDiffOp η velAng t u Du D2u) (ENNReal.ofReal q) (volume.restrict G) := by
  rw [memOseenDomain_iff, memStokesDomain_iff] at h
  obtain ⟨⟨hsol, _, _, hDu, hD2u⟩, hrot⟩ := h
  have hlap : MemLp (fun x ↦ -laplacianOfHess (D2u x)) (ENNReal.ofReal q) (volume.restrict G) := by
    have hsmul : MemLp (fun x ↦ Real.sqrt 3 • ‖D2u x‖)
        (ENNReal.ofReal q) (volume.restrict G) :=
      hD2u.norm.const_smul (Real.sqrt 3)
    refine hsmul.mono'
      (continuous_laplacianOfHess.neg.comp_aestronglyMeasurable hD2u.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [smul_eq_mul, norm_neg]
    exact norm_laplacianOfHess_le (D2u x)
  have htrans : MemLp (fun x ↦ directionalConvect (η t) (Du x))
      (ENNReal.ofReal q) (volume.restrict G) := by
    have hsmul : MemLp (fun x ↦ ‖η t‖ • ‖Du x‖) (ENNReal.ofReal q) (volume.restrict G) :=
      hDu.norm.const_smul ‖η t‖
    have hcont_dc : Continuous (fun y : Mat3C ↦ directionalConvect (η t) y) :=
      continuous_directionalConvect.comp (continuous_const.prodMk continuous_id)
    refine hsmul.mono' (hcont_dc.comp_aestronglyMeasurable hDu.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [smul_eq_mul]
    exact norm_directionalConvect_le (η t) (Du x)
  have hcor : MemLp (fun x ↦ crossVec3C (realToVec3C (velAng t)) (u x))
      (ENNReal.ofReal q) (volume.restrict G) := by
    have hsmul : MemLp (fun x ↦ ‖realToVec3C (velAng t)‖ • ‖u x‖)
        (ENNReal.ofReal q) (volume.restrict G) :=
      hsol.memLp.norm.const_smul ‖realToVec3C (velAng t)‖
    refine hsmul.mono'
      ((continuous_crossVec3C_left (realToVec3C (velAng t))).comp_aestronglyMeasurable
        hsol.memLp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [smul_eq_mul]
    exact norm_crossVec3C_le (realToVec3C (velAng t)) (u x)
  have heq : oseenDiffOp η velAng t u Du D2u =
      (fun x ↦ -laplacianOfHess (D2u x)) -
        ((fun x ↦ directionalConvect (η t) (Du x)) +
          (fun x ↦ directionalConvect (crossEuclid3 (velAng t) x) (Du x))) +
        (fun x ↦ crossVec3C (realToVec3C (velAng t)) (u x)) := by
    ext x j
    simp [oseenDiffOp_apply, directionalConvect_apply, Finset.sum_add_distrib, add_mul]
  rw [heq]
  exact (hlap.sub (htrans.add hrot)).add hcor

/-- Generalized Oseen operator $L(t) u = P_G \mathcal{L}(t) u$ on $L^q_\sigma(G)$. -/
noncomputable def oseenOp (G : Set Euclid3) (q : ℝ) (η velAng : ℝ → Euclid3) (t : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) :
    Euclid3 → Vec3C :=
  helmholtzProj G q (oseenDiffOp η velAng t u Du D2u)

/-- Definitional unfolding of `oseenOp`. -/
theorem oseenOp_def (G : Set Euclid3) (q : ℝ) (η velAng : ℝ → Euclid3) (t : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) :
    oseenOp G q η velAng t u Du D2u = helmholtzProj G q (oseenDiffOp η velAng t u Du D2u) := by
  unfold oseenOp; rfl

/-- `oseenOp G q η velAng t u Du D2u` always belongs to $L^q_\sigma(G)$. -/
theorem memSolenoidalLp_oseenOp (G : Set Euclid3) (q : ℝ) (η velAng : ℝ → Euclid3) (t : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) :
    MemSolenoidalLp G q (oseenOp G q η velAng t u Du D2u) :=
  memSolenoidalLp_helmholtzProj G q _

/-- Generalized Oseen operator valued in the Banach space `SolenoidalLp G q`. -/
noncomputable def oseenSolenoidalOp (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (η velAng : ℝ → Euclid3) (t : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) :
    SolenoidalLp G q :=
  toSolenoidalLp q (memSolenoidalLp_oseenOp G q η velAng t u Du D2u)

/-- Definitional unfolding of `oseenSolenoidalOp`. -/
theorem oseenSolenoidalOp_def (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (η velAng : ℝ → Euclid3) (t : ℝ)
    (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C) :
    oseenSolenoidalOp G q η velAng t u Du D2u =
      toSolenoidalLp q (memSolenoidalLp_oseenOp G q η velAng t u Du D2u) := by
  unfold oseenSolenoidalOp; rfl

/-- Operator splitting $L(t)u = A u - (\eta(t) + \omega(t) \times x)\cdot \nabla u +
\omega(t) \times u$ a.e. on $D$ whenever $-\Delta u$ admits a Helmholtz decomposition and the
drift term lies in $L^q_\sigma(D)$. -/
theorem oseenOp_ae_eq_stokesOp_add_drift {D : Set Euclid3} (hD : IsExteriorObstacleDomain D)
    {q : ℝ} (hq : 1 < q) (η velAng : ℝ → Euclid3) (t : ℝ)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    (hLap : HasHelmholtzDecompOn D q (fun x ↦ -laplacianOfHess (D2u x)))
    (hdrift : MemSolenoidalLp D q (oseenDriftOp η velAng t u Du)) :
    oseenOp D q η velAng t u Du D2u =ᵐ[volume.restrict D]
      stokesOp D q D2u + oseenDriftOp η velAng t u Du := by
  obtain ⟨w, p, Dp, hw⟩ := hasHelmholtzDecompOn_iff.mp hLap
  have hst : stokesOp D q D2u =ᵐ[volume.restrict D] w := hw.helmholtzProj_ae_eq hD hq
  have hw' := isHelmholtzDecompOn_iff.mp hw
  have hdec : IsHelmholtzDecompOn D q (oseenDiffOp η velAng t u Du D2u)
      (w + oseenDriftOp η velAng t u Du) p Dp := by
    refine ⟨hw'.1.add hq.le hdrift, hw'.2.1, hw'.2.2.1, hw'.2.2.2.1, ?_⟩
    filter_upwards [hw'.2.2.2.2] with x hx
    simp only [oseenDiffOp_apply, oseenDriftOp_apply, Pi.add_apply] at hx ⊢
    rw [hx]
    abel
  exact (hdec.helmholtzProj_ae_eq hD hq).trans (hst.symm.add EventuallyEq.rfl)

end StokesAndOseenOperators

end OseenEvolution
