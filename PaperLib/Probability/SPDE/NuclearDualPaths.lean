/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Probability.SkorokhodSpace.IntervalUniform
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Topology.Baire.Lemmas

/-!
# Nuclear Dual Paths: Fréchet Banach–Steinhaus, Continuous Concentration, and Cylindrical Uniqueness

Fréchet Banach–Steinhaus seminorm domination for continuous bilinear forms and compactly indexed
continuous linear operator families, uniform seminorm domination for càdlàg paths in the strong dual
of a Fréchet space, coordinatewise continuity criteria and continuous-path concentration on
$D([0, T], N'_\beta)$ for nuclear Fréchet spaces $N$, and finite-dimensional characteristic-function
uniqueness of Borel probability measures supported on $C([0, T], N'_\beta)$, all proved under
standard Lean axioms.

## Main declarations

- `PaperLib.ProbabilityTheory.exists_continuous_seminorm_bilin_le`: uniform seminorm domination for
  a
  continuous bilinear form $B : N \to_L N'_\beta$ on a real Fréchet space $N$.
- `PaperLib.ProbabilityTheory.exists_continuous_seminorm_family_le`: uniform seminorm domination
  for a
  compactly indexed strongly continuous family of continuous linear operators on a real Fréchet
  space.
- `PaperLib.ProbabilityTheory.SkorokhodIcc.exists_continuous_seminorm_eval_le`: every càdlàg path
  $Y \in D([0, T], N'_\beta)$ in the strong dual of a real Fréchet space is uniformly dominated by
  a continuous seminorm on $N$.
- `PaperLib.ProbabilityTheory.SkorokhodIcc.mem_range_ofContinuous_iff_forall_evalDual_dense`: for a
  nuclear
  Fréchet space $N$ with countable dense sequence $(v_k)$, a path $Y \in D([0, T], N'_\beta)$ is
  continuous if and only if every scalar evaluation path $t \mapsto Y(t)(v_k)$ is continuous.
- `PaperLib.ProbabilityTheory.SkorokhodIcc.measure_range_ofContinuous_eq_one_of_evalDual`: a Borel
  probability measure on $D([0, T], N'_\beta)$ whose scalar evaluation pushforwards are supported
  on $C([0, T], \mathbb{R})$ is supported on $C([0, T], N'_\beta)$.
- `PaperLib.ProbabilityTheory.SkorokhodIcc.measure_eq_of_charFun_dualCylinder_of_continuous`: two
  Borel
  probability measures on $D([0, T], N'_\beta)$ supported on $C([0, T], N'_\beta)$ with the same
  finite-dimensional dual-evaluation characteristic functions are equal.
-/

public section

open Filter Set MeasureTheory TopologicalSpace
open scoped NNReal ENNReal Topology Uniformity

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Fréchet Banach–Steinhaus Seminorm Domination -/

private lemma exists_continuous_seminorm_le_of_uniformEquicontinuous {ι N F : Type*}
    [AddCommGroup N] [Module ℝ N] [UniformSpace N] [IsFrechetSpace ℝ N]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsUniformAddGroup F]
    {𝓕 : ι → N →L[ℝ] F} (heq : UniformEquicontinuous (DFunLike.coe ∘ 𝓕))
    {p₀ : Seminorm ℝ F} (hp₀ : Continuous p₀) :
    ∃ p₁ : Seminorm ℝ N, Continuous p₁ ∧ ∀ (i : ι) (x : N), p₀ (𝓕 i x) ≤ p₁ x := by
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := ℝ) (E := N)
  have hmem : p₀.ball 0 1 ∈ 𝓝 (0 : F) := by
    have hopen : IsOpen (p₀.ball 0 1) := by
      have : p₀.ball 0 1 = p₀ ⁻¹' Set.Iio 1 := by ext y; simp
      rw [this]
      exact isOpen_Iio.preimage hp₀
    exact hopen.mem_nhds (by simp)
  have hU : {xy : F × F | xy.2 - xy.1 ∈ p₀.ball 0 1} ∈ 𝓤 F := by
    rw [uniformity_eq_comap_nhds_zero F]
    exact ⟨p₀.ball 0 1, hmem, Subset.rfl⟩
  have hV_unif := heq _ hU
  rw [uniformity_eq_comap_nhds_zero N] at hV_unif
  obtain ⟨V, hV_nhds, hV_sub⟩ := hV_unif
  obtain ⟨p₁, hp₁_cont, hp₁_sub⟩ :=
    (PolynormableSpace.hasBasis_zero_ball ℝ N).mem_iff.mp hV_nhds
  refine ⟨p₁, hp₁_cont, fun i x ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set a : ℝ := p₁ x + ε
  have ha : 0 < a := add_pos_of_nonneg_of_pos (apply_nonneg p₁ x) hε
  have hball : a⁻¹ • x ∈ p₁.ball 0 1 := by
    rw [Seminorm.mem_ball_zero, map_smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha), inv_mul_lt_iff₀ ha, mul_one]
    exact lt_add_of_pos_right _ hε
  have hmem0 : (0, a⁻¹ • x) ∈ {xy : N × N | xy.2 - xy.1 ∈ V} := by
    simpa [sub_zero] using hp₁_sub hball
  have hlt : p₀ (𝓕 i (a⁻¹ • x)) < 1 := by
    have h := hV_sub hmem0 i
    simpa [Seminorm.mem_ball_zero] using h
  rw [map_smul, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
    inv_mul_lt_iff₀ ha, mul_one] at hlt
  exact hlt.le

private lemma exists_nat_ball_subset_of_mem_nhds_zero {N : Type*} [AddCommGroup N] [Module ℝ N]
    [UniformSpace N] [IsFrechetSpace ℝ N] {q : ℕ → Seminorm ℝ N} (hq_mono : Monotone q)
    (hq_ws : WithSeminorms q) {V : Set N} (hV : V ∈ 𝓝 (0 : N)) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ z : N, q m z ≤ δ → z ∈ V := by
  obtain ⟨r, hr_cont, hr_sub⟩ := (PolynormableSpace.hasBasis_zero_ball ℝ N).mem_iff.mp hV
  obtain ⟨s, C, hC0, hC⟩ := Seminorm.bound_of_continuous hq_ws r hr_cont
  have hC_pos : (0 : ℝ) < (C : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC0)
  let m : ℕ := s.sup id
  refine ⟨m, 1 / (2 * (C : ℝ)), by positivity, fun z hz ↦ hr_sub ?_⟩
  rw [Seminorm.mem_ball_zero]
  have hsup : (s.sup q) z ≤ q m z :=
    (Finset.sup_le fun i hi ↦ hq_mono (Finset.le_sup (f := id) hi)) z
  have h1 : r z ≤ (C : ℝ) * (s.sup q) z := hC z
  calc
    r z ≤ (C : ℝ) * (s.sup q) z := h1
    _ ≤ (C : ℝ) * q m z := mul_le_mul_of_nonneg_left hsup hC_pos.le
    _ ≤ (C : ℝ) * (1 / (2 * (C : ℝ))) := mul_le_mul_of_nonneg_left hz hC_pos.le
    _ = 1 / 2 := by field_simp [hC_pos.ne']
    _ < 1 := by norm_num

/-- **Fréchet bilinear seminorm domination**: every continuous bilinear form $B : N \to_L N'_\beta$
on a real Fréchet space $N$ is dominated by a single continuous seminorm $p$ on $N$ via
$|B(x)(y)| \le p(x) p(y)$. -/
theorem exists_continuous_seminorm_bilin_le {N : Type*} [AddCommGroup N] [Module ℝ N]
    [UniformSpace N] [IsFrechetSpace ℝ N] (B : N →L[ℝ] N →L[ℝ] ℝ) :
    ∃ p : Seminorm ℝ N, Continuous p ∧ ∀ x y : N, |B x y| ≤ p x * p y := by
  have := IsFrechetSpace.baireSpace (𝕜 := ℝ) (E := N)
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := ℝ) (E := N)
  obtain ⟨q, hq_mono, hq_ws⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := ℝ) (E := N)
  let F : ℕ → Set N := fun k ↦ {x : N | ∀ y : N, q k y ≤ 1 → |B x y| ≤ (k : ℝ)}
  have hF_closed : ∀ k : ℕ, IsClosed (F k) := fun k ↦ by
    have hEq : F k = ⋂ (y : N) (_ : q k y ≤ 1), {x : N | |B x y| ≤ (k : ℝ)} := by
      ext x; simp [F]
    rw [hEq]
    refine isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_
    have hcont : Continuous (fun x : N ↦ |B x y|) :=
      continuous_abs.comp ((SkorokhodIcc.strongDualEvalCLM y).continuous.comp B.continuous)
    exact isClosed_Iic.preimage hcont
  have hF_cover : ⋃ k : ℕ, F k = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    have hcont_semi : Continuous ((normSeminorm ℝ ℝ).comp (B x).toLinearMap) :=
      continuous_norm.comp (B x).continuous
    obtain ⟨s, C, _, hC⟩ :=
      Seminorm.bound_of_continuous hq_ws ((normSeminorm ℝ ℝ).comp (B x).toLinearMap) hcont_semi
    let m : ℕ := s.sup id
    let k : ℕ := max m ⌈(C : ℝ)⌉₊
    refine Set.mem_iUnion.mpr ⟨k, fun y hy ↦ ?_⟩
    have h1 : |B x y| ≤ (C : ℝ) * (s.sup q) y := by
      have hCy : ((normSeminorm ℝ ℝ).comp (B x).toLinearMap) y ≤ (C • s.sup q) y := hC y
      simpa [Seminorm.comp_apply, coe_normSeminorm, Real.norm_eq_abs, NNReal.smul_def,
        smul_eq_mul] using hCy
    have hsup : (s.sup q) y ≤ q m y :=
      (Finset.sup_le fun i hi ↦ hq_mono (Finset.le_sup (f := id) hi)) y
    have hqm : q m y ≤ q k y := hq_mono (le_max_left m _) y
    have hCk : (C : ℝ) ≤ (k : ℝ) :=
      (Nat.le_ceil (C : ℝ)).trans (Nat.cast_le.mpr (le_max_right m _))
    calc
      |B x y| ≤ (C : ℝ) * (s.sup q) y := h1
      _ ≤ (C : ℝ) * q k y := mul_le_mul_of_nonneg_left (hsup.trans hqm) C.coe_nonneg
      _ ≤ (k : ℝ) * 1 := mul_le_mul hCk hy (apply_nonneg (q k) y) (Nat.cast_nonneg k)
      _ = (k : ℝ) := mul_one _
  obtain ⟨k₀, ⟨x₀, hx₀⟩⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
  have hF_nhds : F k₀ ∈ 𝓝 x₀ := mem_interior_iff_mem_nhds.mp hx₀
  have hshift : (fun z : N ↦ x₀ + z) ⁻¹' F k₀ ∈ 𝓝 (0 : N) := by
    have hcont : ContinuousAt (fun z : N ↦ x₀ + z) 0 := (continuous_const_add x₀).continuousAt
    rw [ContinuousAt, add_zero] at hcont
    exact hcont hF_nhds
  obtain ⟨m, δ, hδ_pos, hball_sub⟩ :=
    exists_nat_ball_subset_of_mem_nhds_zero hq_mono hq_ws hshift
  have hx₀_mem : x₀ ∈ F k₀ := interior_subset hx₀
  let n : ℕ := max k₀ m
  have hunit : ∀ z y : N, q n z ≤ δ → q n y ≤ 1 → |B z y| ≤ 2 * (k₀ : ℝ) := by
    intro z y hz hy
    have hz' : q m z ≤ δ := (hq_mono (le_max_right k₀ m) z).trans hz
    have hy' : q k₀ y ≤ 1 := (hq_mono (le_max_left k₀ m) y).trans hy
    have h1 : |B (x₀ + z) y| ≤ (k₀ : ℝ) := hball_sub z hz' y hy'
    have h2 : |B x₀ y| ≤ (k₀ : ℝ) := hx₀_mem y hy'
    have hsub_eq : B z y = B (x₀ + z) y - B x₀ y := by
      rw [map_add, _root_.add_apply, add_sub_cancel_left]
    rw [hsub_eq]
    calc
      |B (x₀ + z) y - B x₀ y| ≤ |B (x₀ + z) y| + |B x₀ y| := abs_sub _ _
      _ ≤ (k₀ : ℝ) + (k₀ : ℝ) := add_le_add h1 h2
      _ = 2 * (k₀ : ℝ) := by ring
  let C₀ : ℝ := 2 * (k₀ : ℝ) / δ
  have hC₀_nonneg : 0 ≤ C₀ := div_nonneg (by positivity) hδ_pos.le
  have hbound : ∀ x y : N, |B x y| ≤ C₀ * q n x * q n y := by
    intro x y
    have hε : ∀ ε : ℝ, 0 < ε → |B x y| ≤ C₀ * (q n x + ε) * (q n y + ε) := by
      intro ε hε
      set a : ℝ := q n x + ε
      set b : ℝ := q n y + ε
      have ha : 0 < a := add_pos_of_nonneg_of_pos (apply_nonneg (q n) x) hε
      have hb : 0 < b := add_pos_of_nonneg_of_pos (apply_nonneg (q n) y) hε
      have hqx : q n ((δ / a) • x) ≤ δ := by
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (div_pos hδ_pos ha)]
        calc
          δ / a * q n x ≤ δ / a * a :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) (div_pos hδ_pos ha).le
          _ = δ := div_mul_cancel₀ δ ha.ne'
      have hqy : q n ((1 / b) • y) ≤ 1 := by
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hb)]
        calc
          1 / b * q n y ≤ 1 / b * b :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) (div_pos one_pos hb).le
          _ = 1 := div_mul_cancel₀ 1 hb.ne'
      have hB := hunit ((δ / a) • x) ((1 / b) • y) hqx hqy
      rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
        abs_mul, abs_mul, abs_of_pos (div_pos one_pos hb),
        abs_of_pos (div_pos hδ_pos ha)] at hB
      have hab_pos : 0 < a * b / δ := div_pos (mul_pos ha hb) hδ_pos
      have hmul := mul_le_mul_of_nonneg_left hB hab_pos.le
      have hEq1 : a * b / δ * (1 / b * (δ / a * |B x y|)) = |B x y| := by
        field_simp [hδ_pos.ne', ha.ne', hb.ne']
      have hEq2 : a * b / δ * (2 * (k₀ : ℝ)) = C₀ * a * b := by
        dsimp only [C₀]; ring
      rw [hEq1, hEq2] at hmul
      exact hmul
    have htend : Tendsto (fun ε : ℝ ↦ C₀ * (q n x + ε) * (q n y + ε)) (𝓝[>] 0)
        (𝓝 (C₀ * q n x * q n y)) := by
      have hcont : Continuous (fun ε : ℝ ↦ C₀ * (q n x + ε) * (q n y + ε)) := by fun_prop
      simpa [add_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε' ↦ hε ε hε')
  let M : ℝ≥0 := ⟨Real.sqrt C₀, Real.sqrt_nonneg C₀⟩
  refine ⟨M • q n, continuous_const.mul (hq_ws.continuous_seminorm n), fun x y ↦ ?_⟩
  change |B x y| ≤ (M : ℝ) * q n x * ((M : ℝ) * q n y)
  have hsq : (M : ℝ) * (M : ℝ) = C₀ := Real.mul_self_sqrt hC₀_nonneg
  calc
    |B x y| ≤ C₀ * q n x * q n y := hbound x y
    _ = ((M : ℝ) * (M : ℝ)) * q n x * q n y := by rw [hsq]
    _ = (M : ℝ) * q n x * ((M : ℝ) * q n y) := by ring

/-- **Fréchet operator-family seminorm domination**: a strongly continuous family of continuous
linear endomorphisms $S_r \in \mathcal{L}(N)$ indexed by a compact subset $K \subseteq \mathbb{R}$
satisfies uniform seminorm domination $p_0(S_r x) \le p_1(x)$ for every continuous seminorm $p_0$
on $N$. -/
theorem exists_continuous_seminorm_family_le {N : Type*} [AddCommGroup N] [Module ℝ N]
    [UniformSpace N] [IsFrechetSpace ℝ N] {K : Set ℝ} (hK : IsCompact K)
    {S : ℝ → N →L[ℝ] N} (hS : ∀ x : N, ContinuousOn (fun r ↦ S r x) K)
    {p₀ : Seminorm ℝ N} (hp₀ : Continuous p₀) :
    ∃ p₁ : Seminorm ℝ N, Continuous p₁ ∧ ∀ r ∈ K, ∀ x : N, p₀ (S r x) ≤ p₁ x := by
  have := IsFrechetSpace.barrelledSpace (𝕜 := ℝ) (E := N)
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := ℝ) (E := N)
  have : ContinuousSMul ℝ N := (PolynormableSpace.withSeminorms ℝ N).continuousSMul
  let 𝓕 : K → N →L[ℝ] N := fun r ↦ S r.1
  have hbdd : ∀ x : N, Bornology.IsVonNBounded ℝ (Set.range fun r : K ↦ 𝓕 r x) := fun x ↦ by
    have hrange : (Set.range fun r : K ↦ 𝓕 r x) = (fun r ↦ S r x) '' K := by
      ext y; simp [𝓕]
    rw [hrange]
    exact (hK.image_of_continuousOn (hS x)).isVonNBounded ℝ
  have heq : UniformEquicontinuous (DFunLike.coe ∘ 𝓕) :=
    PolynormableSpace.banach_steinhaus hbdd
  obtain ⟨p₁, hp₁, hle⟩ := exists_continuous_seminorm_le_of_uniformEquicontinuous heq hp₀
  exact ⟨p₁, hp₁, fun r hr x ↦ hle ⟨r, hr⟩ x⟩

/-! ### Part 2: Equicontinuity and Coordinatewise Continuity of Strong-Dual Càdlàg Paths -/

namespace SkorokhodIcc

open _root_.ProbabilityTheory.SkorokhodIcc

/-- **Uniform seminorm domination for strong-dual càdlàg paths**: every càdlàg path
$Y \in D([0, T], N'_\beta)$ into the strong dual of a real Fréchet space $N$ is uniformly dominated
by a single continuous seminorm $p$ on $N$: $|Y(t)(x)| \le p(x)$ for all $t \in [0, T]$ and
$x \in N$. -/
theorem exists_continuous_seminorm_eval_le {T : ℝ} {N : Type*} [AddCommGroup N]
    [Module ℝ N] [UniformSpace N] [IsFrechetSpace ℝ N]
    (Y : SkorokhodIcc T (StrongDual ℝ N)) :
    ∃ p : Seminorm ℝ N, Continuous p ∧ ∀ (t : Set.Icc (0 : ℝ) T) (x : N), |Y t x| ≤ p x := by
  have := IsFrechetSpace.barrelledSpace (𝕜 := ℝ) (E := N)
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := ℝ) (E := N)
  have : ContinuousSMul ℝ N := (PolynormableSpace.withSeminorms ℝ N).continuousSMul
  let 𝓕 : Set.Icc (0 : ℝ) T → N →L[ℝ] ℝ := fun t ↦ Y t
  have hbdd : ∀ x : N, Bornology.IsVonNBounded ℝ (Set.range fun t : Set.Icc (0 : ℝ) T ↦ 𝓕 t x) := by
    intro x
    have hcad : IsCadlag (fun t : Set.Icc (0 : ℝ) T ↦ Y t x) := (evalDual x Y).isCadlag
    have hmbdd : Bornology.IsBounded ((fun t : Set.Icc (0 : ℝ) T ↦ Y t x) '' Set.univ) :=
      isBounded_image_of_isCadlag_of_isCompact hcad isCompact_univ
    rw [Set.image_univ] at hmbdd
    exact (NormedSpace.isVonNBounded_iff ℝ).mpr hmbdd
  have heq : UniformEquicontinuous (DFunLike.coe ∘ 𝓕) :=
    PolynormableSpace.banach_steinhaus hbdd
  have hnorm_cont : Continuous (normSeminorm ℝ ℝ) := continuous_norm
  obtain ⟨p, hp, hle⟩ :=
    exists_continuous_seminorm_le_of_uniformEquicontinuous (p₀ := normSeminorm ℝ ℝ) heq hnorm_cont
  refine ⟨p, hp, fun t x ↦ ?_⟩
  simpa [𝓕, coe_normSeminorm, Real.norm_eq_abs] using hle t x

private lemma mem_range_ofContinuous_iff {T : ℝ} {E : Type*} [TopologicalSpace E]
    (Y : SkorokhodIcc T E) :
    Y ∈ Set.range (ofContinuous : C(Set.Icc (0 : ℝ) T, E) → SkorokhodIcc T E) ↔ Continuous Y := by
  constructor
  · rintro ⟨f, rfl⟩
    simpa [coe_ofContinuous] using f.continuous
  · intro hY
    exact ⟨⟨Y, hY⟩, SkorokhodIcc.ext fun _ ↦ rfl⟩

private lemma exists_finset_seminorm_cover_of_isVonNBounded {N : Type*}
    [AddCommGroup N] [Module ℝ N] [UniformSpace N] [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {p : Seminorm ℝ N} (hp : Continuous p) {v : ℕ → N} (hv : DenseRange v)
    {K : Set N} (hK : Bornology.IsVonNBounded ℝ K) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset ℕ, ∀ x ∈ K, ∃ k ∈ s, p (x - v k) < r := by
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := ℝ) (E := N)
  have := IsFrechetSpace.t2Space (𝕜 := ℝ) (E := N)
  have := IsFrechetSpace.completeSpace (𝕜 := ℝ) (E := N)
  have : ContinuousSMul ℝ N := (PolynormableSpace.withSeminorms ℝ N).continuousSMul
  have : IsSchwartzSpace ℝ N := IsNuclearSpace.toIsSchwartzSpace
  have hK_comp : IsCompact (closure K) :=
    IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded isClosed_closure hK.closure
  have hcover : closure K ⊆ ⋃ k : ℕ, {x : N | p (x - v k) < r} := fun x _ ↦ by
    have hopen : IsOpen {z : N | p (x - z) < r} :=
      isOpen_Iio.preimage (hp.comp (continuous_const.sub continuous_id))
    obtain ⟨k, hk⟩ := hv.exists_mem_open hopen ⟨x, by simpa [sub_self] using hr⟩
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have hopen_ball : ∀ k : ℕ, IsOpen {x : N | p (x - v k) < r} := fun k ↦
    isOpen_Iio.preimage (hp.comp (continuous_id.sub continuous_const))
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover _ hopen_ball hcover
  exact ⟨s, fun x hxK ↦ by simpa using Set.mem_iUnion₂.mp (hs (subset_closure hxK))⟩

/-- **Coordinatewise continuity criterion on nuclear Fréchet strong duals**: if $N$ is a real
nuclear Fréchet space and $(v_k)_{k \in \mathbb{N}}$ is dense in $N$, then a càdlàg path
$Y \in D([0, T], N'_\beta)$ is continuous into $N'_\beta$ if and only if each scalar evaluation
path $t \mapsto Y(t)(v_k)$ is continuous. -/
theorem mem_range_ofContinuous_iff_forall_evalDual_dense {T : ℝ} {N : Type*}
    [AddCommGroup N] [Module ℝ N] [UniformSpace N] [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {v : ℕ → N} (hv : DenseRange v) (Y : SkorokhodIcc T (StrongDual ℝ N)) :
    Y ∈ Set.range (SkorokhodIcc.ofContinuous :
      C(Set.Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N)) ↔
    ∀ k : ℕ, SkorokhodIcc.evalDual (v k) Y ∈ Set.range
      (SkorokhodIcc.ofContinuous : C(Set.Icc (0 : ℝ) T, ℝ) → SkorokhodIcc T ℝ) := by
  rw [mem_range_ofContinuous_iff]
  simp_rw [mem_range_ofContinuous_iff]
  refine ⟨fun hY k ↦ (strongDualEvalCLM (v k)).continuous.comp hY, fun hcont ↦ ?_⟩
  obtain ⟨p, hp_cont, hp_le⟩ := exists_continuous_seminorm_eval_le Y
  rw [continuous_iff_continuousAt]
  intro t₀
  have hbasis := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (𝕜₁ := ℝ) (𝕜₂ := ℝ)
    (σ := RingHom.id ℝ) (E := N) (F := ℝ) (Metric.nhds_basis_ball (x := (0 : ℝ)))
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff, hbasis.tendsto_right_iff]
  rintro ⟨K, ε⟩ ⟨hK_bdd, hε⟩
  obtain ⟨s, hs⟩ := exists_finset_seminorm_cover_of_isVonNBounded hp_cont hv hK_bdd
    (div_pos hε (by norm_num : (0 : ℝ) < 6))
  have hU : ∀ k ∈ s, {t : Set.Icc (0 : ℝ) T | |Y t (v k) - Y t₀ (v k)| < ε / 3} ∈ 𝓝 t₀ := by
    intro k _
    have hmem := Metric.tendsto_nhds.mp ((hcont k).continuousAt (x := t₀))
      (ε / 3) (div_pos hε (by norm_num))
    filter_upwards [hmem] with t ht
    simpa [Real.dist_eq, evalDual_apply] using ht
  filter_upwards [(Filter.biInter_finset_mem s).mpr hU] with t ht
  intro x hxK
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, _root_.sub_apply]
  obtain ⟨k, hks, hxk⟩ := hs x hxK
  have htk : |Y t (v k) - Y t₀ (v k)| < ε / 3 := Set.mem_iInter₂.mp ht k hks
  have hsplit : Y t x - Y t₀ x =
      Y t (x - v k) + (Y t (v k) - Y t₀ (v k)) - Y t₀ (x - v k) := by
    rw [map_sub, map_sub]; ring
  rw [hsplit]
  have h1 : |Y t (x - v k)| ≤ p (x - v k) := hp_le t (x - v k)
  have h2 : |Y t₀ (x - v k)| ≤ p (x - v k) := hp_le t₀ (x - v k)
  have htri1 := abs_sub (Y t (x - v k) + (Y t (v k) - Y t₀ (v k))) (Y t₀ (x - v k))
  have htri2 := abs_add_le (Y t (x - v k)) (Y t (v k) - Y t₀ (v k))
  linarith

/-! ### Part 3: Separability of Nuclear Fréchet Spaces and Continuous-Path Concentration -/

private lemma separableSpace_of_frechet_nuclear {N : Type*} [AddCommGroup N] [Module ℝ N]
    [UniformSpace N] [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N] :
    SeparableSpace N := by
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := ℝ) (E := N)
  have hS : IsSchwartzSpace ℝ N := IsNuclearSpace.toIsSchwartzSpace
  obtain ⟨p, hp_mono, hp_ws⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := ℝ) (E := N)
  have hex : ∀ n : ℕ, ∃ (m : ℕ), ∀ (k j : ℕ), ∃ D : Set N, D.Finite ∧
      ∀ x : N, p m x ≤ (k : ℝ) → ∃ y ∈ D, p n (x - y) < 1 / ((j : ℝ) + 1) := by
    intro n
    obtain ⟨q, hq_cont, hpq, hcomp⟩ :=
      hS.exists_le_isCompactOperator (p n) (hp_ws.continuous_seminorm n)
    obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous hp_ws q hq_cont
    let m : ℕ := s.sup id
    refine ⟨m, fun k j ↦ ?_⟩
    obtain ⟨K, hK_comp, hK_sub⟩ :=
      IsCompactOperator.image_subset_compact_of_isVonNBounded
        (f := (Seminorm.localLinkingOfLe hpq).toLinearMap) hcomp
        (NormedSpace.isVonNBounded_closedBall ℝ q.LocalCompletion ((C : ℝ) * k))
    have htot : TotallyBounded ((p n).toLocalCompletion '' {x : N | p m x ≤ (k : ℝ)}) := by
      refine hK_comp.totallyBounded.subset (Subset.trans ?_ hK_sub)
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨q.toLocalCompletion x, ?_, Seminorm.localLinkingOfLe_apply_toLocalCompletion hpq x⟩
      rw [Metric.mem_closedBall, dist_zero_right, Seminorm.norm_toLocalCompletion]
      have hsup : (s.sup p) x ≤ p m x :=
        (Finset.sup_le fun i hi ↦ hp_mono (Finset.le_sup (f := id) hi)) x
      have hqx : q x ≤ (C : ℝ) * (s.sup p) x := hC x
      calc
        q x ≤ (C : ℝ) * (s.sup p) x := hqx
        _ ≤ (C : ℝ) * p m x := mul_le_mul_of_nonneg_left hsup C.coe_nonneg
        _ ≤ (C : ℝ) * k := mul_le_mul_of_nonneg_left hx C.coe_nonneg
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨t, ht_sub, ht_fin, hcover⟩ := Metric.finite_approx_of_totallyBounded htot _ hpos
    choose g hg_mem hg_eq using fun z : t ↦ ht_sub z.2
    have : Finite t := ht_fin.to_subtype
    refine ⟨Set.range g, Set.finite_range g, fun x hx ↦ ?_⟩
    obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (hcover ⟨x, hx, rfl⟩)
    refine ⟨g ⟨z, hzt⟩, ⟨⟨z, hzt⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxz
    have hnorm : p n (x - g ⟨z, hzt⟩) = ‖(p n).toLocalCompletion x - z‖ := by
      rw [← Seminorm.norm_toLocalCompletion (p n), map_sub, hg_eq ⟨z, hzt⟩]
    rwa [hnorm]
  choose m hD_ex using hex
  choose D hD_fin hD_approx using hD_ex
  refine ⟨⟨⋃ n : ℕ, ⋃ k : ℕ, ⋃ j : ℕ, D n k j, ?_, ?_⟩⟩
  · exact Set.countable_iUnion fun n ↦ Set.countable_iUnion fun k ↦
      Set.countable_iUnion fun j ↦ (hD_fin n k j).countable
  · rw [dense_iff_inter_open]
    intro U hU ⟨x, hxU⟩
    have hshift : (fun z : N ↦ x + z) ⁻¹' U ∈ 𝓝 (0 : N) := by
      have hcont : ContinuousAt (fun z : N ↦ x + z) 0 := (continuous_const_add x).continuousAt
      rw [ContinuousAt, add_zero] at hcont
      exact hcont (hU.mem_nhds hxU)
    obtain ⟨n, δ, hδ_pos, hsub⟩ :=
      exists_nat_ball_subset_of_mem_nhds_zero hp_mono hp_ws hshift
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ_pos
    let k : ℕ := ⌈p (m n) x⌉₊
    obtain ⟨y, hyD, hxy⟩ := hD_approx n k j x (Nat.le_ceil _)
    refine ⟨y, ?_, Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j, hyD⟩⟩⟩⟩
    have hsym : p n (y - x) = p n (x - y) := by
      rw [← neg_sub x y, map_neg_eq_map]
    have hy_mem : x + (y - x) ∈ U := hsub (y - x) (hsym.trans_le (hxy.trans hj).le)
    simpa [add_sub_cancel] using hy_mem

private lemma isClosed_range_ofContinuous_real (T : ℝ) :
    IsClosed (Set.range (ofContinuous : C(Set.Icc (0 : ℝ) T, ℝ) → SkorokhodIcc T ℝ)) := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  rw [mem_range_ofContinuous_iff, continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hmem : {y : SkorokhodIcc T ℝ |
      (f, y) ∈ skorokhodEntourage T 1 {ab : ℝ × ℝ | dist ab.1 ab.2 < ε / 3}} ∈ 𝓝 f :=
    (nhds_hasBasis f).mem_of_mem (i := (1, {ab : ℝ × ℝ | dist ab.1 ab.2 < ε / 3}))
      ⟨zero_lt_one, Metric.dist_mem_uniformity (div_pos hε three_pos)⟩
  obtain ⟨g, ⟨γ, _, hγu⟩, ⟨g₀, rfl⟩⟩ := mem_closure_iff_nhds.mp hf _ hmem
  have hcomp : Continuous (fun s : Set.Icc (0 : ℝ) T ↦ g₀ (γ.symm s)) :=
    g₀.continuous.comp γ.symm.continuous
  have hnhds := Metric.tendsto_nhds.mp (hcomp.continuousAt (x := t₀)) (ε / 3) (div_pos hε three_pos)
  filter_upwards [hnhds] with s hs
  have h1 : dist (f s) (g₀ (γ.symm s)) < ε / 3 := by
    simpa [ofContinuous_apply, γ.apply_symm_apply] using hγu (γ.symm s)
  have h2 : dist (f t₀) (g₀ (γ.symm t₀)) < ε / 3 := by
    simpa [ofContinuous_apply, γ.apply_symm_apply] using hγu (γ.symm t₀)
  have htri1 := dist_triangle (f s) (g₀ (γ.symm s)) (f t₀)
  have htri2 := dist_triangle (g₀ (γ.symm s)) (g₀ (γ.symm t₀)) (f t₀)
  rw [dist_comm (g₀ (γ.symm t₀)) (f t₀)] at htri2
  linarith

/-- **Continuous-path concentration on $D([0, T], N'_\beta)$**: for a real nuclear Fréchet space
$N$ and $T \in \mathbb{R}$, if every scalar evaluation pushforward of a Borel probability measure
$\nu$ on $D([0, T], N'_\beta)$ assigns probability $1$ to $C([0, T], \mathbb{R})$, then $\nu$
assigns probability $1$ to $C([0, T], N'_\beta)$. -/
theorem measure_range_ofContinuous_eq_one_of_evalDual {T : ℝ}
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {ν : MeasureTheory.ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))}
    (heval : ∀ x : N, (ν.toMeasure.map (SkorokhodIcc.evalDual x))
      (Set.range (SkorokhodIcc.ofContinuous : C(Set.Icc (0 : ℝ) T, ℝ) → SkorokhodIcc T ℝ)) = 1) :
    ν.toMeasure (Set.range (SkorokhodIcc.ofContinuous :
      C(Set.Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))) = 1 := by
  have : SeparableSpace N := separableSpace_of_frechet_nuclear
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq N
  let CR : Set (SkorokhodIcc T ℝ) :=
    Set.range (ofContinuous : C(Set.Icc (0 : ℝ) T, ℝ) → SkorokhodIcc T ℝ)
  have hCR_meas : MeasurableSet CR := (isClosed_range_ofContinuous_real T).measurableSet
  have hset : Set.range (ofContinuous :
      C(Set.Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N)) =
      ⋂ k : ℕ, (evalDual (v k)) ⁻¹' CR := by
    ext Y
    simpa [CR] using mem_range_ofContinuous_iff_forall_evalDual_dense hv Y
  rw [hset]
  have hcompl_null : ν.toMeasure (⋂ k : ℕ, (evalDual (v k)) ⁻¹' CR)ᶜ = 0 := by
    rw [Set.compl_iInter]
    refine measure_iUnion_null fun k ↦ ?_
    have hk_meas : MeasurableSet ((evalDual (v k)) ⁻¹' CR) :=
      hCR_meas.preimage (measurable_evalDual (v k))
    have hk1 : ν.toMeasure ((evalDual (v k)) ⁻¹' CR) = 1 := by
      rw [← Measure.map_apply (measurable_evalDual (v k)) hCR_meas]
      exact heval (v k)
    rw [measure_compl hk_meas (measure_ne_top ν.toMeasure _), measure_univ, hk1, tsub_self]
  have hinter_meas : MeasurableSet (⋂ k : ℕ, (evalDual (v k)) ⁻¹' CR) :=
    MeasurableSet.iInter fun k ↦ hCR_meas.preimage (measurable_evalDual (v k))
  have h1 := measure_compl hinter_meas (measure_ne_top ν.toMeasure _)
  rw [hcompl_null, measure_univ] at h1
  have hle : ν.toMeasure (⋂ k : ℕ, (evalDual (v k)) ⁻¹' CR) ≤ 1 := by
    simpa [measure_univ] using measure_mono (μ := ν.toMeasure) (Set.subset_univ _)
  exact le_antisymm hle (tsub_eq_zero_iff_le.mp h1.symm)

/-! ### Part 4: Finite-Dimensional Characteristic-Function Uniqueness -/

@[instance_reducible]
private noncomputable def dualCylinderMeasurableSpace (T : ℝ) (N : Type*)
    [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] :
    MeasurableSpace (SkorokhodIcc T (StrongDual ℝ N)) :=
  ⨆ (t : Set.Icc (0 : ℝ) T) (x : N),
    MeasurableSpace.comap (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y t x) inferInstance

private lemma dualCylinderMeasurableSpace_le_borel {T : ℝ} {N : Type*}
    [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [ContinuousSMul ℝ N] :
    dualCylinderMeasurableSpace T N ≤
      (inferInstance : MeasurableSpace (SkorokhodIcc T (StrongDual ℝ N))) := by
  refine iSup_le fun t ↦ iSup_le fun x ↦ ?_
  have hmeas : Measurable (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y t x) := by
    have : (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y t x) =
        (fun f : SkorokhodIcc T ℝ ↦ f t) ∘ evalDual x := rfl
    rw [this]
    exact (measurable_eval t).comp (measurable_evalDual x)
  exact hmeas.comap_le

private lemma measure_eq_on_dualCylinder_of_charFun {T : ℝ} {N : Type*}
    [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [ContinuousSMul ℝ N]
    {μ₁ μ₂ : Measure (SkorokhodIcc T (StrongDual ℝ N))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hcf : ∀ (m : ℕ) (τ : Fin m → Set.Icc (0 : ℝ) T) (v : Fin m → N) (ξ : Fin m → ℝ),
      ∫ Y, Complex.exp (Complex.I * ∑ i, (ξ i : ℂ) * (Y (τ i) (v i) : ℂ)) ∂μ₁ =
      ∫ Y, Complex.exp (Complex.I * ∑ i, (ξ i : ℂ) * (Y (τ i) (v i) : ℂ)) ∂μ₂)
    {E : Set (SkorokhodIcc T (StrongDual ℝ N))}
    (hE : MeasurableSet[dualCylinderMeasurableSpace T N] E) :
    μ₁ E = μ₂ E := by
  have hle : dualCylinderMeasurableSpace T N ≤ SkorokhodIcc.instMeasurableSpace :=
    dualCylinderMeasurableSpace_le_borel
  let 𝒞 : Set (Set (SkorokhodIcc T (StrongDual ℝ N))) :=
    {S | ∃ (m : ℕ) (τ : Fin m → Set.Icc (0 : ℝ) T) (v : Fin m → N) (A : Set (Fin m → ℝ)),
      MeasurableSet A ∧
        S = (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ fun i : Fin m ↦ Y (τ i) (v i)) ⁻¹' A}
  have hgen : dualCylinderMeasurableSpace T N = MeasurableSpace.generateFrom 𝒞 := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun t ↦ iSup_le fun x ↦ ?_
      intro S hS
      rcases hS with ⟨B, hB, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ?_
      exact ⟨1, fun _ ↦ t, fun _ ↦ x, (fun w : Fin 1 → ℝ ↦ w 0) ⁻¹' B,
        hB.preimage (measurable_pi_apply 0), rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro S ⟨m, τ, v, A, hA, rfl⟩
      have hmeas : Measurable[dualCylinderMeasurableSpace T N, inferInstance]
          (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ fun i : Fin m ↦ Y (τ i) (v i)) := by
        refine @Measurable.of_eval _ _ _ (dualCylinderMeasurableSpace T N) _ _ fun i ↦ ?_
        have hle_i : MeasurableSpace.comap
            (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y (τ i) (v i)) inferInstance ≤
            dualCylinderMeasurableSpace T N :=
          le_trans
            (le_iSup (fun x : N ↦ MeasurableSpace.comap
              (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y (τ i) x) inferInstance) (v i))
            (le_iSup (fun t : Set.Icc (0 : ℝ) T ↦ ⨆ x : N, MeasurableSpace.comap
              (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y t x) inferInstance) (τ i))
        exact fun B hB ↦ hle_i _ ⟨B, hB, rfl⟩
      exact hmeas hA
  have hpi : IsPiSystem 𝒞 := by
    rintro S₁ ⟨m₁, τ₁, v₁, A₁, hA₁, rfl⟩ S₂ ⟨m₂, τ₂, v₂, A₂, hA₂, rfl⟩ _
    let p₁ : (Fin (m₁ + m₂) → ℝ) → (Fin m₁ → ℝ) := fun w i ↦ w (Fin.castAdd m₂ i)
    let p₂ : (Fin (m₁ + m₂) → ℝ) → (Fin m₂ → ℝ) := fun w j ↦ w (Fin.natAdd m₁ j)
    have hp₁ : Measurable p₁ := Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hp₂ : Measurable p₂ := Measurable.of_eval fun j ↦ measurable_pi_apply _
    refine ⟨m₁ + m₂, Fin.addCases τ₁ τ₂, Fin.addCases v₁ v₂, p₁ ⁻¹' A₁ ∩ p₂ ⁻¹' A₂,
      (hA₁.preimage hp₁).inter (hA₂.preimage hp₂), ?_⟩
    ext Y; simp [p₁, p₂]
  have hagree : ∀ S ∈ 𝒞, (μ₁.trim hle) S = (μ₂.trim hle) S := by
    rintro S ⟨m, τ, v, A, hA, rfl⟩
    have hS_meas : MeasurableSet[dualCylinderMeasurableSpace T N]
        ((fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ fun i : Fin m ↦ Y (τ i) (v i)) ⁻¹' A) := by
      rw [hgen]
      exact MeasurableSpace.measurableSet_generateFrom ⟨m, τ, v, A, hA, rfl⟩
    rw [trim_measurableSet_eq hle hS_meas, trim_measurableSet_eq hle hS_meas]
    let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
    let φ : SkorokhodIcc T (StrongDual ℝ N) → EuclideanSpace ℝ (Fin m) :=
      fun Y ↦ e.symm (fun i : Fin m ↦ Y (τ i) (v i))
    have hφ_meas : Measurable φ :=
      e.symm.continuous.measurable.comp
        (Measurable.of_eval fun i ↦ (measurable_eval (τ i)).comp (measurable_evalDual (v i)))
    have hmap_eq : μ₁.map φ = μ₂.map φ := by
      have : IsFiniteMeasure (μ₁.map φ) := Measure.isFiniteMeasure_map μ₁ φ
      have : IsFiniteMeasure (μ₂.map φ) := Measure.isFiniteMeasure_map μ₂ φ
      refine Measure.ext_of_charFun ?_
      funext ξ
      rw [charFun_apply, charFun_apply]
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦
          Complex.exp (((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) := by fun_prop
      rw [integral_map hφ_meas.aemeasurable hcont.aestronglyMeasurable,
        integral_map hφ_meas.aemeasurable hcont.aestronglyMeasurable]
      have hfun : ∀ Y : SkorokhodIcc T (StrongDual ℝ N),
          Complex.exp (((inner ℝ (φ Y) ξ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (Complex.I * ∑ i : Fin m, (ξ.ofLp i : ℂ) * (Y (τ i) (v i) : ℂ)) := by
        intro Y
        congr 1
        rw [mul_comm, PiLp.inner_apply]
        congr 1
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
        have hφi : (φ Y).ofLp i = Y (τ i) (v i) := rfl
        rw [hφi]
      simp_rw [hfun]
      exact hcf m τ v ξ.ofLp
    have hpre : (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ fun i : Fin m ↦ Y (τ i) (v i)) ⁻¹' A =
        φ ⁻¹' (e ⁻¹' A) := by
      ext Y; simp [φ]
    have heA : MeasurableSet (e ⁻¹' A) := hA.preimage e.continuous.measurable
    rw [hpre, ← Measure.map_apply hφ_meas heA, ← Measure.map_apply hφ_meas heA, hmap_eq]
  have : IsFiniteMeasure (μ₁.trim hle) := isFiniteMeasure_trim hle
  have htrim_eq : μ₁.trim hle = μ₂.trim hle := by
    refine MeasureTheory.ext_of_generate_finite 𝒞 hgen hpi hagree ?_
    rw [trim_measurableSet_eq hle MeasurableSet.univ, trim_measurableSet_eq hle MeasurableSet.univ,
      measure_univ, measure_univ]
  rw [← trim_measurableSet_eq hle hE, ← trim_measurableSet_eq hle hE, htrim_eq]

private lemma isInducing_evalDual_on_equicontinuous {T : ℝ} {N : Type*}
    [AddCommGroup N] [Module ℝ N] [UniformSpace N] [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {p : Seminorm ℝ N} (hp : Continuous p) {v : ℕ → N} (hv : DenseRange v) (k : ℕ) :
    Topology.IsInducing
      (fun Y : {Y : SkorokhodIcc T (StrongDual ℝ N) |
        Continuous Y ∧ ∀ (t : Set.Icc (0 : ℝ) T) (x : N), |Y t x| ≤ (k : ℝ) * p x} ↦
        fun j : ℕ ↦ evalDual (v j) Y.1) := by
  have : ContinuousSMul ℝ N := (PolynormableSpace.withSeminorms ℝ N).continuousSMul
  let Cnk := {Y : SkorokhodIcc T (StrongDual ℝ N) |
    Continuous Y ∧ ∀ (t : Set.Icc (0 : ℝ) T) (x : N), |Y t x| ≤ (k : ℝ) * p x}
  let Ψ : Cnk → (ℕ → SkorokhodIcc T ℝ) := fun Y j ↦ evalDual (v j) Y.1
  change Topology.IsInducing Ψ
  rw [Topology.isInducing_iff_nhds]
  intro Y₀
  refine le_antisymm ?_ ?_
  · have hcont : Continuous Ψ :=
      continuous_pi fun j ↦ (continuous_evalDual (v j)).comp continuous_subtype_val
    exact hcont.continuousAt.tendsto.le_comap
  · intro U hU
    rw [nhds_subtype_eq_comap] at hU
    obtain ⟨U', hU', hU'_sub⟩ := hU
    obtain ⟨⟨δ, W⟩, ⟨hδ, hW⟩, hW_sub⟩ := (nhds_hasBasis Y₀.1).mem_iff.mp hU'
    rw [uniformity_eq_comap_nhds_zero (StrongDual ℝ N)] at hW
    obtain ⟨W₀, hW₀, hW₀_sub⟩ := hW
    have hbasis := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (𝕜₁ := ℝ) (𝕜₂ := ℝ)
      (σ := RingHom.id ℝ) (E := N) (F := ℝ) (Metric.nhds_basis_ball (x := (0 : ℝ)))
    obtain ⟨⟨S, ε⟩, ⟨hS_bdd, hε⟩, hS_sub⟩ := hbasis.mem_iff.mp hW₀
    let c : ℝ := 2 * (k : ℝ) + 1
    have hc : 0 < c := by positivity
    obtain ⟨F, hF⟩ := exists_finset_seminorm_cover_of_isVonNBounded hp hv hS_bdd
      (div_pos hε (mul_pos two_pos hc))
    have huc : ∀ j : ℕ, ∃ δj > 0, ∀ s t : Set.Icc (0 : ℝ) T,
        |(s : ℝ) - (t : ℝ)| < δj → |Y₀.1 s (v j) - Y₀.1 t (v j)| < ε / 4 := by
      intro j
      have hcont_j : Continuous (fun t : Set.Icc (0 : ℝ) T ↦ Y₀.1 t (v j)) :=
        (strongDualEvalCLM (v j)).continuous.comp Y₀.2.1
      obtain ⟨δj, hδj, h⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous hcont_j) (ε / 4) (div_pos hε four_pos)
      exact ⟨δj, hδj, fun s t hst ↦ by simpa [Real.dist_eq, Subtype.dist_eq] using h hst⟩
    choose δj hδj_pos hδj_uc using huc
    let V : Set (ℕ → SkorokhodIcc T ℝ) :=
      ⋂ j ∈ F, (fun Z : ℕ → SkorokhodIcc T ℝ ↦ Z j) ⁻¹'
        {z : SkorokhodIcc T ℝ | (evalDual (v j) Y₀.1, z) ∈
          skorokhodEntourage T (δj j) {ab : ℝ × ℝ | dist ab.1 ab.2 < ε / 4}}
    have hV_nhds : V ∈ 𝓝 (Ψ Y₀) := (Filter.biInter_finset_mem F).mpr fun j _ ↦
      (continuous_apply j).continuousAt <|
        (nhds_hasBasis (evalDual (v j) Y₀.1)).mem_of_mem
          (i := (δj j, {ab : ℝ × ℝ | dist ab.1 ab.2 < ε / 4}))
          ⟨hδj_pos j, Metric.dist_mem_uniformity (div_pos hε four_pos)⟩
    refine Filter.mem_comap.mpr ⟨V, hV_nhds, fun Y hYV ↦ hU'_sub (hW_sub ?_)⟩
    refine ⟨OrderIso.refl (Set.Icc (0 : ℝ) T), fun t ↦ by simpa using hδ, fun t ↦ ?_⟩
    apply hW₀_sub; apply hS_sub; intro x hxS
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, _root_.sub_apply]
    dsimp only [OrderIso.refl_apply]
    obtain ⟨j, hjF, hxj⟩ := hF x hxS
    rcases Set.mem_iInter₂.mp hYV j hjF with ⟨γ, hγ_dist, hγ_val⟩
    have hval1 : |Y₀.1 (γ t) (v j) - Y.1 t (v j)| < ε / 4 := by
      simpa [Ψ, Real.dist_eq, evalDual_apply] using hγ_val t
    have hval2 : |Y₀.1 (γ t) (v j) - Y₀.1 t (v j)| < ε / 4 :=
      hδj_uc j (γ t) t (hγ_dist t)
    have hval : |Y.1 t (v j) - Y₀.1 t (v j)| < ε / 2 := by
      have hEq : Y.1 t (v j) - Y₀.1 t (v j) =
          -(Y₀.1 (γ t) (v j) - Y.1 t (v j)) + (Y₀.1 (γ t) (v j) - Y₀.1 t (v j)) := by ring
      have htri := (abs_add_le (-(Y₀.1 (γ t) (v j) - Y.1 t (v j)))
        (Y₀.1 (γ t) (v j) - Y₀.1 t (v j))).trans_eq (by rw [abs_neg])
      rw [hEq]; linarith
    have hsplit : Y.1 t x - Y₀.1 t x =
        Y.1 t (x - v j) + (Y.1 t (v j) - Y₀.1 t (v j)) - Y₀.1 t (x - v j) := by
      rw [map_sub, map_sub]; ring
    rw [hsplit]
    have h1 : |Y.1 t (x - v j)| ≤ (k : ℝ) * p (x - v j) := Y.2.2 t (x - v j)
    have h2 : |Y₀.1 t (x - v j)| ≤ (k : ℝ) * p (x - v j) := Y₀.2.2 t (x - v j)
    have htri1 := abs_sub (Y.1 t (x - v j) + (Y.1 t (v j) - Y₀.1 t (v j))) (Y₀.1 t (x - v j))
    have htri2 := abs_add_le (Y.1 t (x - v j)) (Y.1 t (v j) - Y₀.1 t (v j))
    have hkp : 2 * (k : ℝ) * p (x - v j) < ε / 2 := by
      have hle_c : 2 * (k : ℝ) * p (x - v j) ≤ c * p (x - v j) :=
        mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) (apply_nonneg p _)
      have hlt_c : c * p (x - v j) < ε / 2 := by
        have hmul := mul_lt_mul_of_pos_left hxj hc
        have hEq : c * (ε / (2 * c)) = ε / 2 := by field_simp [hc.ne']
        rwa [hEq] at hmul
      exact hle_c.trans_lt hlt_c
    linarith

private lemma borel_eq_comap_of_isInducing {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsInducing f) :
    borel X = MeasurableSpace.comap f (borel Y) := by
  rw [borel, borel, MeasurableSpace.comap_generateFrom]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_image, hf.isOpen_iff]

private lemma measurableSet_dualCylinder_inter_range_ofContinuous {T : ℝ} (hT : 0 < T)
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {B : Set (SkorokhodIcc T (StrongDual ℝ N))} (hB : MeasurableSet B) :
    MeasurableSet[dualCylinderMeasurableSpace T N]
      (B ∩ Set.range (ofContinuous :
        C(Set.Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))) := by
  have : SeparableSpace N := separableSpace_of_frechet_nuclear
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq N
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  obtain ⟨qSeq, hqSeq⟩ := TopologicalSpace.exists_dense_seq (Set.Icc (0 : ℝ) T)
  obtain ⟨p, hp_mono, hp_ws⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := ℝ) (E := N)
  let CΩ : Set (SkorokhodIcc T (StrongDual ℝ N)) :=
    Set.range (ofContinuous :
      C(Set.Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))
  let CR : Set (SkorokhodIcc T ℝ) :=
    Set.range (ofContinuous : C(Set.Icc (0 : ℝ) T, ℝ) → SkorokhodIcc T ℝ)
  let Cnk : ℕ → ℕ → Set (SkorokhodIcc T (StrongDual ℝ N)) := fun n k ↦
    {Y | Continuous Y ∧ ∀ (t : Set.Icc (0 : ℝ) T) (x : N), |Y t x| ≤ (k : ℝ) * p n x}
  have hcover : CΩ = ⋃ n : ℕ, ⋃ k : ℕ, Cnk n k := by
    ext Y
    simp only [CΩ, Cnk, Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [mem_range_ofContinuous_iff]
    refine ⟨fun hY ↦ ?_, fun ⟨_, _, hY, _⟩ ↦ hY⟩
    obtain ⟨r, hr_cont, hr_le⟩ := exists_continuous_seminorm_eval_le Y
    obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous hp_ws r hr_cont
    refine ⟨s.sup id, ⌈(C : ℝ)⌉₊, hY, fun t x ↦ ?_⟩
    have hsup : (s.sup p) x ≤ p (s.sup id) x :=
      (Finset.sup_le fun i hi ↦ hp_mono (Finset.le_sup (f := id) hi)) x
    have hrx : r x ≤ (C : ℝ) * (s.sup p) x := hC x
    calc
      |Y t x| ≤ r x := hr_le t x
      _ ≤ (C : ℝ) * (s.sup p) x := hrx
      _ ≤ (C : ℝ) * p (s.sup id) x := mul_le_mul_of_nonneg_left hsup C.coe_nonneg
      _ ≤ (⌈(C : ℝ)⌉₊ : ℝ) * p (s.sup id) x :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) (apply_nonneg (p _) x)
  have heval_meas : ∀ j : ℕ,
      Measurable[dualCylinderMeasurableSpace T N, inferInstance] (evalDual (T := T) (v j)) := by
    intro j
    rw [instMeasurableSpace_eq_cylindricalMeasurableSpace hT, cylindricalMeasurableSpace_def,
      measurable_iff_comap_le, MeasurableSpace.comap_iSup]
    refine iSup_le fun t ↦ ?_
    rw [MeasurableSpace.comap_comp]
    exact le_trans
      (le_iSup (fun x : N ↦ MeasurableSpace.comap
        (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y t x) inferInstance) (v j))
      (le_iSup (fun s : Set.Icc (0 : ℝ) T ↦ ⨆ x : N, MeasurableSpace.comap
        (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y s x) inferInstance) t)
  have hΨ_meas : Measurable[dualCylinderMeasurableSpace T N, inferInstance]
      (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ fun j : ℕ ↦ evalDual (v j) Y) :=
    @Measurable.of_eval _ _ _ (dualCylinderMeasurableSpace T N) _ _ heval_meas
  have hCnk_meas : ∀ n k : ℕ, MeasurableSet[dualCylinderMeasurableSpace T N] (Cnk n k) := by
    intro n k
    have hEq : Cnk n k =
        (⋂ j : ℕ, (evalDual (v j)) ⁻¹' CR) ∩
        (⋂ m : ℕ, ⋂ j : ℕ, {Y : SkorokhodIcc T (StrongDual ℝ N) |
          |Y (qSeq m) (v j)| ≤ (k : ℝ) * p n (v j)}) := by
      ext Y
      simp only [Cnk, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun ⟨hY, hbound⟩ ↦ ⟨fun j ↦ ?_, fun m j ↦ hbound (qSeq m) (v j)⟩,
        fun ⟨hcont_j, hbound_mj⟩ ↦ ?_⟩
      · exact (mem_range_ofContinuous_iff_forall_evalDual_dense hv Y).mp
          ((mem_range_ofContinuous_iff Y).mpr hY) j
      · have hY : Continuous Y :=
          (mem_range_ofContinuous_iff Y).mp
            ((mem_range_ofContinuous_iff_forall_evalDual_dense hv Y).mpr hcont_j)
        refine ⟨hY, fun t x ↦ ?_⟩
        have h_all_t : ∀ j : ℕ, |Y t (v j)| ≤ (k : ℝ) * p n (v j) := fun j ↦
          hqSeq.induction_on t
            (isClosed_Iic.preimage
              (continuous_abs.comp ((strongDualEvalCLM (v j)).continuous.comp hY)))
            fun m ↦ hbound_mj m j
        exact hv.induction_on x
          (isClosed_le (continuous_abs.comp (Y t).continuous)
            (continuous_const.mul (hp_ws.continuous_seminorm n)))
          h_all_t
    rw [hEq]
    refine (MeasurableSet.iInter fun j ↦
      heval_meas j (isClosed_range_ofContinuous_real T).measurableSet).inter ?_
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun j ↦ ?_
    have hcoord : Measurable[dualCylinderMeasurableSpace T N, inferInstance]
        (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y (qSeq m) (v j)) := by
      rw [measurable_iff_comap_le]
      exact le_trans
        (le_iSup (fun x : N ↦ MeasurableSpace.comap
          (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y (qSeq m) x) inferInstance) (v j))
        (le_iSup (fun s : Set.Icc (0 : ℝ) T ↦ ⨆ x : N, MeasurableSpace.comap
          (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y s x) inferInstance) (qSeq m))
    exact (continuous_abs.measurable.comp hcoord) measurableSet_Iic
  have hB_Cnk : ∀ n k : ℕ, MeasurableSet[dualCylinderMeasurableSpace T N] (B ∩ Cnk n k) := by
    intro n k
    have : SecondCountableTopology (SkorokhodIcc T ℝ) := secondCountableTopology hT
    have : BorelSpace (ℕ → SkorokhodIcc T ℝ) := Pi.borelSpace
    have hind := isInducing_evalDual_on_equicontinuous (T := T) (hp_ws.continuous_seminorm n) hv k
    have hborel_eq := borel_eq_comap_of_isInducing hind
    have hsub_meas : MeasurableSet[borel (Cnk n k)]
        ((Subtype.val : Cnk n k → SkorokhodIcc T (StrongDual ℝ N)) ⁻¹' B) := by
      let _ : MeasurableSpace (Cnk n k) := borel (Cnk n k)
      have : BorelSpace (Cnk n k) := ⟨rfl⟩
      exact continuous_subtype_val.measurable hB
    rw [hborel_eq] at hsub_meas
    rcases hsub_meas with ⟨A, hA_borel, hA_eq⟩
    have hA_pi : MeasurableSet A := by
      rwa [BorelSpace.measurable_eq (α := ℕ → SkorokhodIcc T ℝ)]
    have hset_eq : B ∩ Cnk n k =
        ((fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ fun j : ℕ ↦ evalDual (v j) Y) ⁻¹' A) ∩
          Cnk n k := by
      ext Y
      refine ⟨fun ⟨hBY, hYC⟩ ↦ ⟨?_, hYC⟩, fun ⟨hAY, hYC⟩ ↦ ⟨?_, hYC⟩⟩
      · have hmem : (⟨Y, hYC⟩ : Cnk n k) ∈
            (Subtype.val : Cnk n k → SkorokhodIcc T (StrongDual ℝ N)) ⁻¹' B := hBY
        rwa [← hA_eq] at hmem
      · have hmem : (⟨Y, hYC⟩ : Cnk n k) ∈
            (fun Z : Cnk n k ↦ fun j : ℕ ↦ evalDual (v j) Z.1) ⁻¹' A := hAY
        rwa [hA_eq] at hmem
    rw [hset_eq]
    exact (hΨ_meas hA_pi).inter (hCnk_meas n k)
  change MeasurableSet[dualCylinderMeasurableSpace T N] (B ∩ CΩ)
  rw [hcover, Set.inter_iUnion]
  refine MeasurableSet.iUnion fun n ↦ ?_
  rw [Set.inter_iUnion]
  exact MeasurableSet.iUnion fun k ↦ hB_Cnk n k

/-- **Finite-dimensional characteristic-function uniqueness for continuous strong-dual paths**:
two Borel probability measures on $D([0, T], N'_\beta)$ ($T > 0$, $N$ nuclear Fréchet) that are
supported on $C([0, T], N'_\beta)$ and have identical finite-dimensional dual-evaluation
characteristic functions are equal. -/
theorem measure_eq_of_charFun_dualCylinder_of_continuous {T : ℝ} (hT : 0 < T)
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {ν₁ ν₂ : MeasureTheory.ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))}
    (hc₁ : ν₁.toMeasure (Set.range (SkorokhodIcc.ofContinuous :
      C(Set.Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))) = 1)
    (hc₂ : ν₂.toMeasure (Set.range (SkorokhodIcc.ofContinuous :
      C(Set.Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))) = 1)
    (hcf : ∀ (m : ℕ) (τ : Fin m → Set.Icc (0 : ℝ) T) (v : Fin m → N) (ξ : Fin m → ℝ),
      ∫ Y, Complex.exp (Complex.I * ∑ i, (ξ i : ℂ) * (Y (τ i) (v i) : ℂ)) ∂ν₁.toMeasure =
      ∫ Y, Complex.exp (Complex.I * ∑ i, (ξ i : ℂ) * (Y (τ i) (v i) : ℂ)) ∂ν₂.toMeasure) :
    ν₁ = ν₂ := by
  have : ContinuousSMul ℝ N := (PolynormableSpace.withSeminorms ℝ N).continuousSMul
  let CΩ : Set (SkorokhodIcc T (StrongDual ℝ N)) :=
    Set.range (ofContinuous :
      C(Set.Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))
  have hCΩ_meas_ℱ : MeasurableSet[dualCylinderMeasurableSpace T N] CΩ := by
    simpa [Set.univ_inter] using
      measurableSet_dualCylinder_inter_range_ofContinuous hT (N := N) MeasurableSet.univ
  have hCΩ_meas : MeasurableSet CΩ := dualCylinderMeasurableSpace_le_borel _ hCΩ_meas_ℱ
  have hnull₁ : ν₁.toMeasure CΩᶜ = 0 := by
    rw [measure_compl hCΩ_meas (measure_ne_top ν₁.toMeasure _), measure_univ, hc₁, tsub_self]
  have hnull₂ : ν₂.toMeasure CΩᶜ = 0 := by
    rw [measure_compl hCΩ_meas (measure_ne_top ν₂.toMeasure _), measure_univ, hc₂, tsub_self]
  refine ProbabilityMeasure.toMeasure_injective ?_
  ext B hB
  have h1 : ν₁.toMeasure B = ν₁.toMeasure (B ∩ CΩ) := by
    have hdiff : ν₁.toMeasure (B \ CΩ) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl B CΩ) hnull₁
    rw [← measure_inter_add_sdiff B hCΩ_meas, hdiff, add_zero]
  have h2 : ν₂.toMeasure B = ν₂.toMeasure (B ∩ CΩ) := by
    have hdiff : ν₂.toMeasure (B \ CΩ) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl B CΩ) hnull₂
    rw [← measure_inter_add_sdiff B hCΩ_meas, hdiff, add_zero]
  rw [h1, h2]
  exact measure_eq_on_dualCylinder_of_charFun hcf
    (measurableSet_dualCylinder_inter_range_ofContinuous hT hB)

end SkorokhodIcc

end PaperLib.ProbabilityTheory
