module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Homotopy.Contractible

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.NowhereDense
import PaperLib.Topology.Dimension.SphereExtension
import PaperLib.Topology.Dimension.TotallyNormal
import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.PartitionOfUnity
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Finite-Multiplicity Lattice Covers, Banach Sphere Extension, and Open Euclidean Nullhomotopy

Reusable topological dimension theory for Euclidean lattice ball covers
(`exists_finite_ball_cover_multiplicity_le`), sphere-valued continuous extensions into real normed
and Banach spaces (`exists_continuous_sphere_extension_banach`), open and open-in-closed Euclidean
nullhomotopy (`IsOpen.nullhomotopic_sphere`, `open_in_closed_euclideanSpace_nullhomotopic_sphere`)
via dyadic cubical collapsing, and nontrivial positive and sharpness witnesses.

## Main declarations

- `latticeCoverMultiplicity`, `latticeCoverMultiplicity_def`, `latticeCoverMultiplicity_cast_le`,
  `exists_finite_ball_cover_multiplicity_le`
- `exists_continuous_sphere_extension_banach`
- `IsOpen.nullhomotopic_sphere`, `open_in_closed_euclideanSpace_nullhomotopic_sphere`
- `nullhomotopic_sphere_punctured_plane`, `exists_finite_ball_cover_unitInterval_one`,
  `not_nullhomotopic_id_sphere_circle`, `not_nullhomotopic_radial_punctured_plane_to_circle`
-/

@[expose] public section

open Function Set Metric Topology TopologicalSpace
open scoped unitInterval

section LatticeBallCover

/-- Explicit intersection multiplicity bound $(\lfloor 2 \sqrt{n + 1} \rfloor_+ + 1)^n + 1$ for
closed $(\varepsilon / 2)$-balls centered at points of the scaled grid
$\frac{\varepsilon}{2\sqrt{n+1}} \mathbb{Z}^n \subseteq \mathbb{R}^n$. -/
noncomputable def latticeCoverMultiplicity (n : ℕ) : ℕ :=
  (Nat.floor (2 * Real.sqrt (n + 1 : ℝ)) + 1) ^ n + 1

/-- Definitional formula for `latticeCoverMultiplicity`. -/
theorem latticeCoverMultiplicity_def (n : ℕ) :
    latticeCoverMultiplicity n = (Nat.floor (2 * Real.sqrt (n + 1 : ℝ)) + 1) ^ n + 1 := rfl

/-- In dimension $0$, `latticeCoverMultiplicity 0` equals $2$. -/
@[simp, grind =] theorem latticeCoverMultiplicity_zero : latticeCoverMultiplicity 0 = 2 := by
  simp [latticeCoverMultiplicity]

/-- For every $n \in \mathbb{N}$, `latticeCoverMultiplicity n` is strictly positive. -/
theorem latticeCoverMultiplicity_pos (n : ℕ) : 0 < latticeCoverMultiplicity n := Nat.succ_pos _

/-- Real upper bound `(latticeCoverMultiplicity n : ℝ) ≤ (2 * √(n + 1) + 2) ^ n` for $n > 0$. -/
theorem latticeCoverMultiplicity_cast_le {n : ℕ} (hn : 0 < n) :
    (latticeCoverMultiplicity n : ℝ) ≤ (2 * Real.sqrt (n + 1 : ℝ) + 2) ^ n := by
  rw [latticeCoverMultiplicity_def]
  set a : ℕ := Nat.floor (2 * Real.sqrt (n + 1 : ℝ)) + 1
  have hnat : ((a ^ n + 1 : ℕ) : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact_mod_cast show a ^ (m + 1) + 1 ≤ (a + 1) ^ (m + 1) by
      rw [pow_succ, pow_succ]
      have h1 : a ^ m ≤ (a + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ a) m
      have h2 : 1 ≤ (a + 1) ^ m := Nat.one_le_pow m (a + 1) (Nat.succ_pos a)
      nlinarith
  have ha_le : ((a + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n + 1 : ℝ) + 2 := by
    have := Nat.floor_le (by positivity : 0 ≤ 2 * Real.sqrt (n + 1 : ℝ))
    dsimp [a]; push_cast; linarith
  exact hnat.trans (pow_le_pow_left₀ (by positivity) ha_le n)

/-- **Finite-multiplicity Euclidean lattice ball cover**: for $n > 0$, any compact subset
$D \subseteq \mathbb{R}^n$, and any $\varepsilon > 0$, there exists a finite set of centers
$S \subseteq \mathbb{R}^n$ whose open $(\varepsilon / 4)$-balls cover $D$, stay within distance
$\varepsilon / 2$ of $D$, and satisfy $\bigcap_{x \in T} \overline{B}(x, \varepsilon / 2) =
\emptyset$ for every $T \subseteq S$ with $|T| \ge \mathrm{latticeCoverMultiplicity}(n)$. -/
theorem exists_finite_ball_cover_multiplicity_le {n : ℕ} (hn : 0 < n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsCompact D) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
      (D ⊆ ⋃ x ∈ S, Metric.ball x (ε / 4)) ∧
      (∀ x ∈ S, ∀ y ∈ Metric.ball x (ε / 4), ∃ d ∈ D, dist y d < ε / 2) ∧
      ∀ T : Finset (EuclideanSpace ℝ (Fin n)), T ⊆ S →
        latticeCoverMultiplicity n ≤ T.card →
        (⋂ x ∈ T, Metric.closedBall x (ε / 2)) = ∅ := by
  classical
  have hsq_pos : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  let δ : ℝ := ε / (2 * Real.sqrt (n + 1 : ℝ))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let grid (l : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ δ * (l i : ℝ)
  obtain ⟨R, hDR⟩ := hD.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let M : ℕ := Nat.ceil ((max R 0 + ε / 4) / δ)
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let L : Finset (Fin n → ℤ) := box.filter fun l ↦ (Metric.ball (grid l) (ε / 4) ∩ D).Nonempty
  refine ⟨L.image grid, fun d hd ↦ ?_, fun x hx y hy ↦ ?_, fun T hTS hTcard ↦ ?_⟩
  · let l : Fin n → ℤ := fun i ↦ Int.floor (d i / δ + 1 / 2)
    have hcoord (i : Fin n) : |d i - δ * (l i : ℝ)| ≤ δ / 2 := by
      have h3 : |d i / δ - (l i : ℝ)| ≤ 1 / 2 := by
        change |d i / δ - (⌊d i / δ + 1 / 2⌋ : ℝ)| ≤ 1 / 2
        exact abs_le.mpr ⟨by linarith [Int.floor_le (d i / δ + 1 / 2)],
          by linarith [Int.lt_floor_add_one (d i / δ + 1 / 2)]⟩
      rw [show d i - δ * (l i : ℝ) = δ * (d i / δ - (l i : ℝ)) by field_simp,
        abs_mul, abs_of_pos hδ_pos]; nlinarith
    have hdist : dist d (grid l) < ε / 4 := by
      rw [EuclideanSpace.dist_eq]; refine (Real.sqrt_lt' (by linarith)).mpr ?_
      have hsum : ∑ i : Fin n, dist (d i) (grid l i) ^ 2 ≤ (n : ℝ) * (δ / 2) ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg
          (by simpa [Real.dist_eq, grid] using hcoord i) 2).trans_eq (by simp)
      have hδsq : (δ / 2) ^ 2 = (ε / 4) ^ 2 / ((n : ℝ) + 1) := by
        dsimp [δ]; rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
      refine hsum.trans_lt (by
        rw [hδsq, ← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        nlinarith [sq_pos_of_pos (show 0 < ε / 4 by linarith)])
    have hl_box : l ∈ box := Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr <| by
      have hdn : ‖d‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hDR hd)).trans (le_max_left R 0)
      have hgn : ‖grid l‖ ≤ max R 0 + ε / 4 := by
        have htri : ‖grid l‖ ≤ ‖d‖ + ‖grid l - d‖ := by
          simpa [sub_add_cancel] using norm_add_le d (grid l - d)
        linarith [show ‖grid l - d‖ < ε / 4 by rw [← dist_eq_norm, dist_comm]; exact hdist]
      have hgi : δ * |(l i : ℝ)| ≤ max R 0 + ε / 4 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (grid l) i).trans hgn
        rwa [abs_mul, abs_of_pos hδ_pos] at this
      have hli := abs_le.mp (((le_div_iff₀' hδ_pos).mpr hgi).trans (Nat.le_ceil _))
      exact ⟨by exact_mod_cast hli.1, by exact_mod_cast hli.2⟩
    exact mem_iUnion₂.mpr ⟨grid l, Finset.mem_image_of_mem grid
      (Finset.mem_filter.mpr ⟨hl_box, d, mem_ball.mpr hdist, hd⟩), mem_ball.mpr hdist⟩
  · obtain ⟨l, hlL, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d, hdl, hdD⟩ := (Finset.mem_filter.mp hlL).2
    exact ⟨d, hdD, by linarith [dist_triangle y (grid l) d, mem_ball.mp hy,
      (dist_comm (grid l) d ▸ mem_ball.mp hdl : dist (grid l) d < ε / 4)]⟩
  · refine eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
    let K : ℕ := Nat.floor (2 * Real.sqrt (n + 1 : ℝ))
    let m : Fin n → ℤ := fun i ↦ Int.ceil (z i / δ - Real.sqrt (n + 1 : ℝ))
    let cand : Finset (Fin n → ℤ) := Fintype.piFinset fun i ↦ Finset.Icc (m i) (m i + (K : ℤ))
    have hT_sub : T ⊆ cand.image grid := fun x hxT ↦ by
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp (hTS hxT)
      refine Finset.mem_image_of_mem grid (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_)
      have hci : |z i - δ * (l i : ℝ)| ≤ ε / 2 :=
        (Real.norm_eq_abs _ ▸ dist_eq_norm z (grid l) ▸ PiLp.norm_apply_le (z - grid l) i).trans
          (mem_closedBall.mp (mem_iInter₂.mp hz (grid l) hxT))
      have hdiv : |z i / δ - (l i : ℝ)| ≤ Real.sqrt (n + 1 : ℝ) := by
        rw [show z i - δ * (l i : ℝ) = δ * (z i / δ - (l i : ℝ)) by field_simp,
          abs_mul, abs_of_pos hδ_pos] at hci
        exact ((le_div_iff₀' hδ_pos).mpr hci).trans_eq (by dsimp [δ]; field_simp)
      rw [abs_le] at hdiv
      have hlow : m i ≤ l i := Int.ceil_le.mpr (by linarith)
      have htoNat : (l i - m i).toNat ≤ K := Nat.le_floor <|
        (show (((l i - m i).toNat : ℕ) : ℝ) = ((l i - m i : ℤ) : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hlow)).le.trans <| by
            have := Int.le_ceil (z i / δ - Real.sqrt (n + 1 : ℝ)); push_cast; linarith
      exact ⟨hlow, by omega⟩
    have hcard_le : T.card ≤ (K + 1) ^ n := (Finset.card_le_card hT_sub).trans <|
      Finset.card_image_le.trans_eq <| by
        simp [cand, Fintype.card_piFinset, show ∀ i, (Finset.Icc (m i) (m i + (K : ℤ))).card =
          K + 1 from fun i ↦ by rw [Int.card_Icc]; omega]
    have hmul : latticeCoverMultiplicity n = (K + 1) ^ n + 1 := rfl
    omega

end LatticeBallCover

section BanachSphereExtension

private lemma norm_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma norm_sub_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    (hv : v ≠ 0) : ‖v - ‖v‖⁻¹ • v‖ = |‖v‖ - 1| := by
  rw [show v - ‖v‖⁻¹ • v = (‖v‖ - 1) • (‖v‖⁻¹ • v) by
      rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul],
    norm_smul, Real.norm_eq_abs, norm_inv_norm_smul hv, mul_one]

private lemma cle_apply_ne_zero_of_mem_sphere {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    (v : Metric.sphere (0 : E) 1) : e v.1 ≠ 0 := fun h0 ↦ by
  have hn := norm_eq_of_mem_sphere v; simp [e.injective (h0.trans (map_zero e).symm)] at hn

private lemma sphereHomeomorph_inv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (v : Metric.sphere (0 : E) 1) :
    ‖e.symm (‖e v.1‖⁻¹ • e v.1)‖⁻¹ • e.symm (‖e v.1‖⁻¹ • e v.1) = v.1 := by
  have hpos : 0 < ‖e v.1‖ := norm_pos_iff.mpr (cle_apply_ne_zero_of_mem_sphere e v)
  rw [map_smul, e.symm_apply_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    norm_eq_of_mem_sphere v, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

private noncomputable def sphereHomeomorphOfContinuousLinearEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : F) 1 where
  toFun v := ⟨‖e v.1‖⁻¹ • e v.1,
    mem_sphere_zero_iff_norm.mpr (norm_inv_norm_smul (cle_apply_ne_zero_of_mem_sphere e v))⟩
  invFun w := ⟨‖e.symm w.1‖⁻¹ • e.symm w.1,
    mem_sphere_zero_iff_norm.mpr (norm_inv_norm_smul (cle_apply_ne_zero_of_mem_sphere e.symm w))⟩
  left_inv v := Subtype.ext (sphereHomeomorph_inv e v)
  right_inv w := Subtype.ext (sphereHomeomorph_inv e.symm w)
  continuous_toFun := (((e.continuous.comp continuous_subtype_val).norm.inv₀ fun v ↦
    norm_ne_zero_iff.mpr (cle_apply_ne_zero_of_mem_sphere e v)).smul
    (e.continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (((e.symm.continuous.comp continuous_subtype_val).norm.inv₀ fun w ↦
    norm_ne_zero_iff.mpr (cle_apply_ne_zero_of_mem_sphere e.symm w)).smul
    (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _

private lemma exists_mem_ball_notMem_of_ne_top {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Submodule ℝ V} (hW : W ≠ ⊤) (y : V) {r : ℝ} (hr : 0 < r) :
    ∃ p ∈ Metric.ball y r, p ∉ W := by
  by_contra! hsub; refine hW (eq_top_iff.mpr fun v _ ↦ ?_)
  by_cases hv : v = 0
  · exact hv ▸ W.zero_mem
  · let t : ℝ := r / (2 * ‖v‖)
    have ht : 0 < t := div_pos hr (by positivity [norm_pos_iff.mpr hv])
    have hmem : y + t • v ∈ Metric.ball y r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
        show t * ‖v‖ = r / 2 by dsimp [t]; field_simp [norm_ne_zero_iff.mpr hv]]; linarith
    have htv : t • v ∈ W := by simpa using W.sub_mem (hsub _ hmem) (hsub y (mem_ball_self hr))
    simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using W.smul_mem t⁻¹ htv

private lemma exists_linearIndependent_seq_dist_lt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hinf : ¬ FiniteDimensional ℝ V) (y : ℕ → V) {r : ℝ} (hr : 0 < r) :
    ∃ p : ℕ → V, LinearIndependent ℝ p ∧ ∀ j : ℕ, dist (p j) (y j) < r := by
  have hspan {m : ℕ} (f : Fin m → V) : Submodule.span ℝ (Set.range f) ≠ ⊤ := fun htop ↦ by
    have hfin := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
    rw [htop] at hfin; exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := V)))
  let p : ℕ → V := Nat.lt_wfRel.wf.fix fun m prev ↦ Classical.choose
    (exists_mem_ball_notMem_of_ne_top (hspan fun j : Fin m ↦ prev j.1 j.2) (y m) hr)
  have hp_spec (m : ℕ) : p m ∈ Metric.ball (y m) r ∧
      p m ∉ Submodule.span ℝ (Set.range fun j : Fin m ↦ p j.1) := by
    dsimp only [p]; rw [WellFounded.fix_eq]
    exact Classical.choose_spec (exists_mem_ball_notMem_of_ne_top (hspan _) (y m) hr)
  refine ⟨p, linearIndependent_iff'.mpr fun s g hsum ↦ ?_, fun j ↦ mem_ball.mp (hp_spec j).1⟩
  classical
  have hmain : ∀ M (s : Finset ℕ), (∀ j ∈ s, j < M) → ∑ j ∈ s, g j • p j = 0 →
      ∀ j ∈ s, g j = 0 := fun M ↦ by
    induction M with
    | zero => intro _ hs _ j hj; exact absurd (hs j hj) (Nat.not_lt_zero _)
    | succ M ih =>
      intro s hs hsum
      have hlt_er {j} (hj : j ∈ s.erase M) : j < M := Nat.lt_of_le_of_ne
        (Nat.lt_succ_iff.mp (hs j (Finset.mem_of_mem_erase hj))) (Finset.ne_of_mem_erase hj)
      have hM0 (hMs : M ∈ s) : g M = 0 := by
        by_contra hne
        have hpM : p M = -(g M)⁻¹ • ∑ j ∈ s.erase M, g j • p j := by
          rw [neg_smul, ← smul_neg, ← eq_neg_iff_add_eq_zero.mpr
            ((Finset.add_sum_erase s (fun j ↦ g j • p j) hMs).trans hsum),
            smul_smul, inv_mul_cancel₀ hne, one_smul]
        exact (hp_spec M).2 (hpM ▸ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hlt_er hj⟩, rfl⟩)))
      have hsum_er : ∑ j ∈ s.erase M, g j • p j = 0 := by
        by_cases hMs : M ∈ s
        · have hsp := Finset.add_sum_erase s (fun j ↦ g j • p j) hMs
          rw [hM0 hMs, zero_smul, zero_add] at hsp; exact hsp.trans hsum
        · rwa [Finset.erase_eq_of_notMem hMs]
      exact fun j hj ↦ if h : j = M then h ▸ hM0 (h ▸ hj)
        else ih (s.erase M) (fun _ ↦ hlt_er) hsum_er j (Finset.mem_erase.mpr ⟨h, hj⟩)
  exact hmain (s.sup id + 1) s (fun j hj ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)) hsum

private lemma exists_sphere_extension_of_approx {X V : Type*} [TopologicalSpace X] [NormalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set X} (hK : IsClosed K)
    {θ : K → Metric.sphere (0 : V) 1} {g h₀ : X → V}
    (hg_cont : Continuous g) (hg_mem : ∀ x, g x ∈ Metric.closedBall (0 : V) 1)
    (hg_eq : ∀ x : K, g x.1 = (θ x).1)
    (hh₀_cont : Continuous h₀) (hh₀_ne : ∀ x, h₀ x ≠ 0) (hh₀_dist : ∀ x, ‖h₀ x - g x‖ < 1 / 4) :
    ∃ F : X → Metric.sphere (0 : V) 1, Continuous F ∧ ∀ x : K, F x.1 = θ x := by
  let h₁ : X → V := fun x ↦ ‖h₀ x‖⁻¹ • h₀ x
  let g₁ : X → V := fun x ↦ (max ‖g x‖ (1 / 2))⁻¹ • g x
  obtain ⟨τ, hτ_zero, hτ_one, hτ_mem⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_lt continuous_const hg_cont.norm).isClosed_compl hK
    (disjoint_compl_left_iff_subset.mpr fun x hx ↦ by
      change 3 / 4 < ‖g x‖; rw [hg_eq ⟨x, hx⟩, norm_eq_of_mem_sphere (θ ⟨x, hx⟩)]; norm_num)
  let G : X → V := fun x ↦ (1 - τ x) • h₁ x + τ x • g₁ x
  have hG_cont : Continuous G :=
    ((continuous_const.sub τ.continuous).smul ((hh₀_cont.norm.inv₀ fun x ↦
      norm_ne_zero_iff.mpr (hh₀_ne x)).smul hh₀_cont)).add
      (τ.continuous.smul (((hg_cont.norm.max continuous_const).inv₀ fun x ↦
        ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))).smul hg_cont))
  have hG_ne (x : X) : G x ≠ 0 := fun hx0 ↦ by
    by_cases hxOs : (3 / 4 : ℝ) < ‖g x‖
    · have hgn_le : ‖g x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hg_mem x)
      have hg₁_sub : ‖g₁ x - g x‖ = 1 - ‖g x‖ := by
        rw [show g₁ x = ‖g x‖⁻¹ • g x by dsimp [g₁]; rw [max_eq_left (by linarith)],
          norm_sub_rev, norm_sub_inv_norm_smul (norm_pos_iff.mp (by linarith)),
          abs_of_nonpos (by linarith)]; ring
      have hh₀_abs : |‖h₀ x‖ - 1| < 1 / 2 := by
        have := abs_le.mp (abs_norm_sub_norm_le (h₀ x) (g x))
        rw [abs_lt]; constructor <;> linarith [hh₀_dist x]
      have hgh_lt : ‖g₁ x - h₁ x‖ < 1 := by
        have htri : ‖g₁ x - h₁ x‖ ≤ ‖g₁ x - g x‖ + ‖g x - h₀ x‖ + ‖h₀ x - h₁ x‖ :=
          (show g₁ x - h₁ x = (g₁ x - g x) + (g x - h₀ x) + (h₀ x - h₁ x) by abel) ▸
            (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        linarith [hg₁_sub, norm_sub_rev (g x) (h₀ x) ▸ hh₀_dist x,
          norm_sub_inv_norm_smul (hh₀_ne x), hh₀_abs]
      have hlt : ‖G x - h₁ x‖ < 1 := by
        rw [show G x - h₁ x = τ x • (g₁ x - h₁ x) by
            dsimp [G]; rw [sub_smul, one_smul, smul_sub]; abel,
          norm_smul, Real.norm_of_nonneg (hτ_mem x).1]
        nlinarith [(hτ_mem x).1, (hτ_mem x).2, norm_nonneg (g₁ x - h₁ x)]
      rw [hx0, zero_sub, norm_neg, norm_inv_norm_smul (hh₀_ne x)] at hlt; exact lt_irrefl 1 hlt
    · have : ‖G x‖ = 1 := by simp [G, hτ_zero hxOs, h₁, norm_inv_norm_smul (hh₀_ne x)]
      simp [hx0] at this
  refine ⟨fun x ↦ ⟨‖G x‖⁻¹ • G x, mem_sphere_zero_iff_norm.mpr (norm_inv_norm_smul (hG_ne x))⟩,
    ((hG_cont.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (hG_ne x)).smul hG_cont).subtype_mk _,
    fun x ↦ Subtype.ext ?_⟩
  have hfn := norm_eq_of_mem_sphere (θ x)
  have hg₁_x : g₁ x.1 = (θ x).1 := by
    dsimp [g₁]; rw [hg_eq x, hfn, max_eq_left (by norm_num), inv_one, one_smul]
  simp [G, hτ_one x.2, hg₁_x, hfn]

/-- **Banach- and normed-space sphere extension theorem**: for any real normed space $V$ (in
particular any real Banach space) with $\dim_{\mathbb{R}} V > n$, any closed subset
$K \subseteq \mathbb{R}^n$, and any continuous map $\theta : K \to S_V(0, 1)$, there exists a
continuous extension $F : \mathbb{R}^n \to S_V(0, 1)$ agreeing with $\theta$ on $K$. -/
theorem exists_continuous_sphere_extension_banach {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {n : ℕ} (hdim : (n : Cardinal) < Module.rank ℝ V)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    {θ : K → Metric.sphere (0 : V) 1} (hθ : Continuous θ) :
    ∃ F : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : V) 1,
      Continuous F ∧ ∀ x : K, F x.1 = θ x := by
  by_cases hfin : FiniteDimensional ℝ V
  · let r : ℕ := Module.finrank ℝ V
    have hnr : n + 1 ≤ r := by
      rw [← Module.finrank_eq_rank'] at hdim; exact Nat.succ_le_of_lt (by exact_mod_cast hdim)
    let φ := sphereHomeomorphOfContinuousLinearEquiv
      (LinearEquiv.ofFinrankEq V (EuclideanSpace ℝ (Fin r)) (by simp [r])).toContinuousLinearEquiv
    obtain ⟨F₀, hF₀_cont, hF₀_eq⟩ := (HasCoveringDimLT.mono hnr
      (hasCoveringDimLE_euclideanSpace n)).exists_continuous_sphere_extension
      hK (φ.continuous.comp hθ)
    exact ⟨fun x ↦ φ.symm (F₀ x), φ.symm.continuous.comp hF₀_cont,
      fun x ↦ by dsimp only; rw [hF₀_eq x]; exact φ.symm_apply_apply (θ x)⟩
  · let X := EuclideanSpace ℝ (Fin n)
    obtain ⟨g₀, hg₀_eq, -⟩ := TopologicalSpace.dugundji_extension_space hK
      (⟨fun x : K ↦ (θ x).1, continuous_subtype_val.comp hθ⟩ : C(K, V))
    let g : X → V := fun x ↦ TauCeti.radialRetraction 1 (g₀ x)
    have hg_cont : Continuous g :=
      (TauCeti.lipschitzWith_radialRetraction zero_le_one).continuous.comp g₀.continuous
    have hg_eq (x : K) : g x.1 = (θ x).1 := by
      dsimp [g]; rw [show g₀ x.1 = (θ x).1 from congr_arg (fun m : C(K, V) ↦ m x) hg₀_eq,
        TauCeti.radialRetraction_of_norm_le (norm_eq_of_mem_sphere (θ x)).le]
    let U : X → Set X := fun x ↦ g ⁻¹' Metric.ball (g x) (1 / 8)
    have hU_open (x : X) : IsOpen (U x) := Metric.isOpen_ball.preimage hg_cont
    have hU_cov : (⋃ x : X, U x) = univ :=
      eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, mem_ball_self (by norm_num)⟩
    obtain ⟨S, hS_count, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
    obtain ⟨y, hy_surj⟩ := hS_count.exists_surjective <| by
      obtain ⟨x, hxS, _⟩ := mem_iUnion₂.mp (hS_cov.symm ▸ hU_cov ▸ mem_univ (0 : X)); exact ⟨x, hxS⟩
    obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
      (fun j : ℕ ↦ U (y j)) (fun j ↦ hU_open (y j)) fun x _ ↦ by
        obtain ⟨z, hzS, hxz⟩ := mem_iUnion₂.mp (hS_cov.symm ▸ hU_cov ▸ mem_univ x)
        obtain ⟨j, hj⟩ := hy_surj ⟨z, hzS⟩
        exact mem_iUnion.mpr ⟨j, by simpa [congr_arg Subtype.val hj] using hxz⟩
    obtain ⟨p, hp_lin, hp_dist⟩ :=
      exists_linearIndependent_seq_dist_lt hfin (fun j ↦ g (y j)) (by norm_num : (0 : ℝ) < 1 / 8)
    let h₀ : X → V := fun x ↦ ∑ᶠ j : ℕ, ρ j x • p j
    have hh₀_props (x : X) : h₀ x ≠ 0 ∧ ‖h₀ x - g x‖ < 1 / 4 := by
      classical
      obtain ⟨T, hT⟩ := ρ.exists_finset_nhds x; obtain ⟨hsum1, hsupp⟩ := hT.self_of_nhds
      have hh₀_eq : h₀ x = ∑ j ∈ T, ρ j x • p j :=
        finsum_eq_sum_of_support_subset _ ((Function.support_smul_subset_left _ _).trans hsupp)
      refine ⟨fun hx0 ↦ by
        linarith [Finset.sum_eq_zero
          (linearIndependent_iff'.mp hp_lin T (fun j ↦ ρ j x) (hh₀_eq.symm.trans hx0))], ?_⟩
      have hdiff : h₀ x - g x = ∑ j ∈ T, ρ j x • (p j - g x) := by
        rw [hh₀_eq]; simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
      have hpg_lt (j : ℕ) (hpos : 0 < ρ j x) : ‖p j - g x‖ < 1 / 4 := by
        have h1 : dist (g x) (g (y j)) < 1 / 8 := mem_ball.mp (hρ_sub j (subset_closure hpos.ne'))
        rw [← dist_eq_norm]
        have h3 := dist_triangle (p j) (g (y j)) (g x)
        rw [dist_comm (g (y j)) (g x)] at h3; linarith [hp_dist j]
      obtain ⟨j₀, hj₀T, hj₀_pos⟩ : ∃ j₀ ∈ T, 0 < ρ j₀ x := by
        by_contra! hle
        linarith [Finset.sum_eq_zero fun j hj ↦ le_antisymm (hle j hj) (ρ.nonneg j x)]
      calc ‖h₀ x - g x‖ ≤ ∑ j ∈ T, ‖ρ j x • (p j - g x)‖ := hdiff ▸ norm_sum_le _ _
        _ < ∑ j ∈ T, ρ j x * (1 / 4) := Finset.sum_lt_sum (fun j _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg j x)]
            exact (eq_or_lt_of_le (ρ.nonneg j x)).elim (fun h0 ↦ by simp [← h0]) fun hpos ↦
              mul_le_mul_of_nonneg_left (hpg_lt j hpos).le hpos.le)
          ⟨j₀, hj₀T, by rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg j₀ x)]
                        exact mul_lt_mul_of_pos_left (hpg_lt j₀ hj₀_pos) hj₀_pos⟩
        _ = 1 / 4 := by rw [← Finset.sum_mul, hsum1, one_mul]
    exact exists_sphere_extension_of_approx hK hg_cont
      (fun x ↦ TauCeti.radialRetraction_mem_closedBall zero_le_one (g₀ x)) hg_eq
      (ρ.continuous_finsum_smul (g := fun j _ ↦ p j) fun _ _ _ ↦ continuousAt_const)
      (fun x ↦ (hh₀_props x).1) (fun x ↦ (hh₀_props x).2)

end BanachSphereExtension

section OpenEuclideanNullhomotopy

private noncomputable def euclideanHomeomorphOpenUnitCube (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₜ {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Ioo (0 : ℝ) 1} where
  toFun x := ⟨WithLp.toLp 2 fun i ↦ 1 / 2 + Real.arctan (x i) / Real.pi, fun i ↦ by
    have h1 : -(1 / 2 : ℝ) < Real.arctan (x i) / Real.pi :=
      (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.neg_pi_div_two_lt_arctan (x i)])
    have h2 : Real.arctan (x i) / Real.pi < 1 / 2 :=
      (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.arctan_lt_pi_div_two (x i)])
    exact ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  invFun y := WithLp.toLp 2 fun i ↦ Real.tan (Real.pi * (y.1 i - 1 / 2))
  left_inv x := PiLp.ext fun i ↦ by
    have hpi := Real.pi_ne_zero
    change Real.tan (Real.pi * (1 / 2 + Real.arctan (x i) / Real.pi - 1 / 2)) = x i
    rw [show Real.pi * (1 / 2 + Real.arctan (x i) / Real.pi - 1 / 2) = Real.arctan (x i) by
      field_simp; ring, Real.tan_arctan]
  right_inv y := Subtype.ext <| PiLp.ext fun i ↦ by
    have hpi := Real.pi_pos
    change 1 / 2 + Real.arctan (Real.tan (Real.pi * (y.1 i - 1 / 2))) / Real.pi = y.1 i
    rw [Real.arctan_tan (by nlinarith [(y.2 i).1]) (by nlinarith [(y.2 i).2])]
    field_simp [hpi.ne']; ring
  continuous_toFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_const.add
    ((Real.continuous_arctan.comp (PiLp.continuous_apply 2 _ i)).div_const _))).subtype_mk _
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    have harg : Continuous (fun y : {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Ioo (0 : ℝ) 1} ↦
        Real.pi * (y.1 i - 1 / 2)) := continuous_const.mul
      (((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).sub continuous_const)
    simp_rw [Real.tan_eq_sin_div_cos]
    exact (Real.continuous_sin.comp harg).div (Real.continuous_cos.comp harg) fun y ↦
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, (y.2 i).1],
        by nlinarith [Real.pi_pos, (y.2 i).2]⟩).ne')

private noncomputable def freeFaceCoordGauge {n : ℕ} (i₀ : Fin n) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j = i₀ then (2 - x j) / 2 else 2 * |x j - 1 / 2|

private noncomputable def freeFaceRetractGauge {n : ℕ} (i₀ : Fin n) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  max (2 * |t - 1 / 2|) (Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ (freeFaceCoordGauge i₀ x))

private noncomputable def freeFaceRetract {n : ℕ} (i₀ : Fin n) (t : ℝ) (x : Fin n → ℝ) :
    ℝ × (Fin n → ℝ) :=
  let lam := (freeFaceRetractGauge i₀ t x)⁻¹
  (1 / 2 + lam * (t - 1 / 2),
    fun j ↦ if j = i₀ then 2 + lam * (x j - 2) else 1 / 2 + lam * (x j - 1 / 2))

private lemma half_le_freeFaceRetractGauge {n : ℕ} (i₀ : Fin n) {t : ℝ} {x : Fin n → ℝ}
    (hx : x i₀ ≤ 1) : 1 / 2 ≤ freeFaceRetractGauge i₀ t x :=
  (show (1 / 2 : ℝ) ≤ freeFaceCoordGauge i₀ x i₀ by simp [freeFaceCoordGauge]; linarith).trans
    ((Finset.le_sup' (freeFaceCoordGauge i₀ x) (Finset.mem_univ i₀)).trans (le_max_right _ _))

private lemma freeFaceRetractGauge_le_one {n : ℕ} (i₀ : Fin n) {t : ℝ} {x : Fin n → ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : ∀ j, x j ∈ Icc (0 : ℝ) 1) :
    freeFaceRetractGauge i₀ t x ≤ 1 := by
  have habs_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 2 * |u - 1 / 2| ≤ 1 := by
    have : |u - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩; linarith
  refine max_le (habs_le ht) (Finset.sup'_le _ _ fun j _ ↦ ?_)
  dsimp only [freeFaceCoordGauge]; split_ifs
  · linarith [(hx j).1]
  · exact habs_le (hx j)

private lemma freeFaceRetract_eq_self_of_nonfree {n : ℕ} (i₀ : Fin n) {t : ℝ} {x : Fin n → ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : ∀ j, x j ∈ Icc (0 : ℝ) 1)
    (hB : t = 0 ∨ t = 1 ∨ x i₀ = 0 ∨ ∃ j, j ≠ i₀ ∧ (x j = 0 ∨ x j = 1)) :
    freeFaceRetract i₀ t x = (t, x) := by
  have hcoord (j : Fin n) : freeFaceCoordGauge i₀ x j ≤ freeFaceRetractGauge i₀ t x :=
    (Finset.le_sup' (freeFaceCoordGauge i₀ x) (Finset.mem_univ j)).trans (le_max_right _ _)
  have hge : 1 ≤ freeFaceRetractGauge i₀ t x := by
    rcases hB with rfl | rfl | h0 | ⟨j, hjne, hj0 | hj1⟩
    · exact le_trans (by norm_num) (le_max_left _ _)
    · exact le_trans (by norm_num) (le_max_left _ _)
    · exact le_trans (by simp [freeFaceCoordGauge, h0]) (hcoord i₀)
    · exact le_trans (by simp [freeFaceCoordGauge, hjne, hj0]) (hcoord j)
    · exact le_trans (by simp [freeFaceCoordGauge, hjne, hj1]; norm_num) (hcoord j)
  have h1 := le_antisymm (freeFaceRetractGauge_le_one i₀ ht hx) hge
  refine Prod.ext (by simp [freeFaceRetract, h1]) (funext fun j ↦ by
    dsimp only [freeFaceRetract]; rw [h1, inv_one, one_mul]; split_ifs <;> ring)

private lemma half_add_inv_mem_Icc {M u : ℝ} (hM : 0 < M) (hle : 2 * |u - 1 / 2| ≤ M) :
    1 / 2 + M⁻¹ * (u - 1 / 2) ∈ Icc (0 : ℝ) 1 := by
  have habs := abs_le.mp <| show |M⁻¹ * (u - 1 / 2)| ≤ 1 / 2 by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hM), inv_mul_eq_div, div_le_iff₀ hM]; linarith
  exact ⟨by linarith, by linarith⟩

private lemma half_add_inv_eq_zero_or_one {M u : ℝ} (hM : 0 < M) (heq : M = 2 * |u - 1 / 2|) :
    1 / 2 + M⁻¹ * (u - 1 / 2) = 0 ∨ 1 / 2 + M⁻¹ * (u - 1 / 2) = 1 := by
  have hne : |u - 1 / 2| ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at heq; linarith
  have habs : |M⁻¹ * (u - 1 / 2)| = 1 / 2 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hM), heq, mul_inv, mul_assoc,
      inv_mul_cancel₀ hne, mul_one]; norm_num
  exact ((abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp habs).elim
    (fun h ↦ Or.inr (by linarith)) fun h ↦ Or.inl (by linarith)

private lemma freeFaceRetract_mem_cube_and_nonfree {n : ℕ} (i₀ : Fin n) {t : ℝ} {x : Fin n → ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : ∀ j, x j ∈ Icc (0 : ℝ) 1) :
    let p := freeFaceRetract i₀ t x
    p.1 ∈ Icc (0 : ℝ) 1 ∧ (∀ j, p.2 j ∈ Icc (0 : ℝ) 1) ∧
      (p.1 = 0 ∨ p.1 = 1 ∨ p.2 i₀ = 0 ∨ ∃ j, j ≠ i₀ ∧ (p.2 j = 0 ∨ p.2 j = 1)) := by
  set M := freeFaceRetractGauge i₀ t x
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (half_le_freeFaceRetractGauge i₀ (hx i₀).2)
  have hlam_ge : 1 ≤ M⁻¹ := (one_le_inv₀ hM_pos).mpr (freeFaceRetractGauge_le_one i₀ ht hx)
  refine ⟨half_add_inv_mem_Icc hM_pos (le_max_left _ _), fun j ↦ ?_, ?_⟩
  · dsimp only [freeFaceRetract]
    have hsup : freeFaceCoordGauge i₀ x j ≤ M :=
      (Finset.le_sup' (freeFaceCoordGauge i₀ x) (Finset.mem_univ j)).trans (le_max_right _ _)
    split_ifs with hji
    · subst hji; have hle : (2 - x j) / 2 ≤ M := by simpa [freeFaceCoordGauge] using hsup
      have hmul : M⁻¹ * (2 - x j) ≤ 2 := by rw [inv_mul_eq_div, div_le_iff₀ hM_pos]; linarith
      exact ⟨by linarith, by nlinarith [(hx j).2]⟩
    · exact half_add_inv_mem_Icc hM_pos (by simpa [freeFaceCoordGauge, hji] using hsup)
  · rcases max_choice (2 * |t - 1 / 2|)
        (Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ (freeFaceCoordGauge i₀ x)) with hM_eq | hM_eq
    · exact (half_add_inv_eq_zero_or_one hM_pos hM_eq).elim Or.inl (Or.inr ∘ Or.inl)
    · obtain ⟨j, -, hj_eq⟩ := Finset.exists_mem_eq_sup' ⟨i₀, Finset.mem_univ i₀⟩
        (freeFaceCoordGauge i₀ x)
      have hMj : M = freeFaceCoordGauge i₀ x j := hM_eq.trans hj_eq
      by_cases hji : j = i₀
      · subst hji; right; right; left
        have hM0 : M = (2 - x j) / 2 := by simpa [freeFaceCoordGauge] using hMj
        change (if j = j then 2 + M⁻¹ * (x j - 2) else _) = 0
        rw [ite_eq_left rfl, hM0]; field_simp [show 2 - x j ≠ 0 by linarith [(hx j).2]]; ring
      · right; right; right; refine ⟨j, hji, ?_⟩
        change (if j = i₀ then _ else 1 / 2 + M⁻¹ * (x j - 1 / 2)) = 0 ∨
          (if j = i₀ then _ else 1 / 2 + M⁻¹ * (x j - 1 / 2)) = 1
        rw [ite_eq_right hji]
        exact half_add_inv_eq_zero_or_one hM_pos (by simpa [freeFaceCoordGauge, hji] using hMj)

private lemma continuousOn_freeFaceRetract {n : ℕ} (i₀ : Fin n) :
    ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ freeFaceRetract i₀ p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ {x : Fin n → ℝ | ∀ j, x j ∈ Icc (0 : ℝ) 1}) := by
  have hgauge : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ freeFaceRetractGauge i₀ p.1 p.2) := by
    refine Continuous.max (continuous_const.mul (continuous_fst.sub continuous_const).abs) ?_
    have hsup : Continuous (Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩
        (fun j (p : ℝ × (Fin n → ℝ)) ↦ freeFaceCoordGauge i₀ p.2 j)) :=
      Continuous.finset_sup' _ fun j _ ↦ by
        change Continuous (fun p : ℝ × (Fin n → ℝ) ↦
          if j = i₀ then (2 - p.2 j) / 2 else 2 * |p.2 j - 1 / 2|)
        split_ifs
        · exact (continuous_const.sub ((continuous_apply j).comp continuous_snd)).div_const _
        · exact continuous_const.mul
            (((continuous_apply j).comp continuous_snd).sub continuous_const).abs
    exact hsup.congr fun p ↦ Finset.sup'_apply (H := ⟨i₀, Finset.mem_univ i₀⟩)
      (f := fun j (p : ℝ × (Fin n → ℝ)) ↦ freeFaceCoordGauge i₀ p.2 j) p
  have hlam := hgauge.continuousOn.inv₀
    (s := Icc (0 : ℝ) 1 ×ˢ {x : Fin n → ℝ | ∀ j, x j ∈ Icc (0 : ℝ) 1}) fun p hp ↦
      (lt_of_lt_of_le (by norm_num) (half_le_freeFaceRetractGauge i₀ (hp.2 i₀).2)).ne'
  refine (continuousOn_const.add
    (hlam.mul (continuous_fst.sub continuous_const).continuousOn)).prodMk
    (continuousOn_pi.mpr fun j ↦ ?_)
  change ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦
    if j = i₀ then 2 + (freeFaceRetractGauge i₀ p.1 p.2)⁻¹ * (p.2 j - 2)
    else 1 / 2 + (freeFaceRetractGauge i₀ p.1 p.2)⁻¹ * (p.2 j - 1 / 2)) _
  split_ifs <;> exact continuousOn_const.add
    (hlam.mul (((continuous_apply j).comp continuous_snd).sub continuous_const).continuousOn)

private def boxNonFree {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) (i₀ : Fin n) (side : Bool) :
    Set (I × EuclideanSpace ℝ (Fin n)) :=
  {p | p.2 ∈ euclideanBox a b ∧
    (p.1 = 0 ∨ p.1 = 1 ∨ (p.2 ∉ euclideanOpenBox a b ∧
      ¬ (p.2 i₀ = cond side (b i₀) (a i₀) ∧ ∀ j ≠ i₀, p.2 j ∈ Ioo (a j) (b j))))}

private lemma eq_endpoint_of_mem_Icc_notMem_Ioo {a b x : ℝ} (h : x ∈ Icc a b) (hno : x ∉ Ioo a b) :
    x = a ∨ x = b :=
  (eq_or_lt_of_le h.1).elim (fun h1 ↦ Or.inl h1.symm) fun hlt ↦
    Or.inr (le_antisymm h.2 (not_lt.mp fun hgt ↦ hno ⟨hlt, hgt⟩))

private lemma exists_extension_on_box_from_nonfree {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    {a b : EuclideanSpace ℝ (Fin n)} (hab : ∀ i, a i < b i) (i₀ : Fin n) (side : Bool)
    {f : I × EuclideanSpace ℝ (Fin n) → Y} (hf : ContinuousOn f (boxNonFree a b i₀ side)) :
    ∃ G : I × EuclideanSpace ℝ (Fin n) → Y,
      ContinuousOn G ((univ : Set I) ×ˢ euclideanBox a b) ∧
      EqOn G f (boxNonFree a b i₀ side) := by
  let toU (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
    if j = i₀ ∧ !side then (b j - x j) / (b j - a j) else (x j - a j) / (b j - a j)
  let fromU (u : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦
    if j = i₀ ∧ !side then b j - u j * (b j - a j) else a j + u j * (b j - a j)
  have hfrom_to (x) : fromU (toU x) = x := PiLp.ext fun j ↦ by
    have hpos := (sub_pos.mpr (hab j)).ne'
    change (if j = i₀ ∧ !side then b j - toU x j * (b j - a j)
      else a j + toU x j * (b j - a j)) = x j
    dsimp only [toU]; split_ifs <;> field_simp [hpos] <;> ring
  have hto_mem (x) (hx : x ∈ euclideanBox a b) (j : Fin n) : toU x j ∈ Icc (0 : ℝ) 1 := by
    have hpos := sub_pos.mpr (hab j); dsimp only [toU]; split_ifs <;>
      exact ⟨div_nonneg (sub_nonneg.mpr (by linarith [(hx j).1, (hx j).2])) hpos.le,
        (div_le_one hpos).mpr (by linarith [(hx j).1, (hx j).2])⟩
  have hfrom_mem (u) (hu : ∀ j, u j ∈ Icc (0 : ℝ) 1) : fromU u ∈ euclideanBox a b := fun j ↦ by
    have hpos := sub_pos.mpr (hab j)
    change (if j = i₀ ∧ !side then b j - u j * (b j - a j) else a j + u j * (b j - a j)) ∈ _
    split_ifs <;> exact ⟨by nlinarith [(hu j).1, (hu j).2], by nlinarith [(hu j).1, (hu j).2]⟩
  let R (p : I × EuclideanSpace ℝ (Fin n)) : I × EuclideanSpace ℝ (Fin n) :=
    let q := freeFaceRetract i₀ p.1.1 (toU p.2)
    (Set.projIcc (0 : ℝ) 1 zero_le_one q.1, fromU q.2)
  have hR_cont : ContinuousOn R ((univ : Set I) ×ˢ euclideanBox a b) := by
    have hto_c : Continuous toU := continuous_pi fun j ↦ by
      dsimp only [toU]; split_ifs
      · exact (continuous_const.sub (PiLp.continuous_apply 2 _ j)).div_const _
      · exact ((PiLp.continuous_apply 2 _ j).sub continuous_const).div_const _
    have hfrom_c : Continuous fromU := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
      split_ifs
      · exact continuous_const.sub ((continuous_apply j).mul continuous_const)
      · exact continuous_const.add ((continuous_apply j).mul continuous_const))
    have hpair := (continuousOn_freeFaceRetract i₀).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (hto_c.comp continuous_snd)).continuousOn
      fun p (hp : p ∈ (univ : Set I) ×ˢ euclideanBox a b) ↦ ⟨p.1.2, hto_mem p.2 hp.2⟩
    exact ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp_continuousOn
      hpair.fst).prodMk (hfrom_c.comp_continuousOn hpair.snd)
  have hR_maps : MapsTo R ((univ : Set I) ×ˢ euclideanBox a b) (boxNonFree a b i₀ side) := by
    intro p hp
    obtain ⟨hq1, hq2, hqB⟩ := freeFaceRetract_mem_cube_and_nonfree i₀ p.1.2 (hto_mem p.2 hp.2)
    have hproj : (Set.projIcc (0 : ℝ) 1 zero_le_one
        (freeFaceRetract i₀ p.1.1 (toU p.2)).1 : ℝ) = (freeFaceRetract i₀ p.1.1 (toU p.2)).1 :=
      congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one hq1)
    refine ⟨hfrom_mem _ hq2, ?_⟩
    rcases hqB with h0 | h1 | hi0 | ⟨j, hjne, hj0 | hj1⟩
    · exact Or.inl (Subtype.ext (hproj.trans h0))
    · exact Or.inr (Or.inl (Subtype.ext (hproj.trans h1)))
    · right; right; have hpos := sub_pos.mpr (hab i₀)
      have hval : (R p).2 i₀ = cond (!side) (b i₀) (a i₀) := by
        change (if i₀ = i₀ ∧ !side then _ else _) = _; cases side <;> simp [hi0]
      refine ⟨fun ho ↦ ?_, fun ⟨heq, _⟩ ↦ ?_⟩
      · cases side <;> [exact (ho i₀).2.ne (by simpa using hval);
          exact (ho i₀).1.ne' (by simpa using hval)]
      · rw [hval] at heq; cases side <;> simp at heq <;> linarith
    · right; right
      have hval : (R p).2 j = a j := by
        change (if j = i₀ ∧ !side then _ else _) = a j
        rw [ite_eq_right (fun h ↦ hjne h.1), hj0]; ring
      exact ⟨fun ho ↦ (ho j).1.ne' hval, fun ⟨_, hall⟩ ↦ (hall j hjne).1.ne' hval⟩
    · right; right
      have hval : (R p).2 j = b j := by
        change (if j = i₀ ∧ !side then _ else _) = b j
        rw [ite_eq_right (fun h ↦ hjne h.1), hj1]; ring
      exact ⟨fun ho ↦ (ho j).2.ne hval, fun ⟨_, hall⟩ ↦ (hall j hjne).2.ne hval⟩
  refine ⟨f ∘ R, hf.comp hR_cont hR_maps, fun p ⟨hp_box, hp_B⟩ ↦ ?_⟩
  have hB_unit : p.1.1 = 0 ∨ p.1.1 = 1 ∨ toU p.2 i₀ = 0 ∨
      ∃ j, j ≠ i₀ ∧ (toU p.2 j = 0 ∨ toU p.2 j = 1) := by
    rcases hp_B with h0 | h1 | ⟨hno, hnf⟩
    · exact Or.inl (congr_arg Subtype.val h0)
    · exact Or.inr (Or.inl (congr_arg Subtype.val h1))
    · by_cases hall : ∀ j ≠ i₀, p.2 j ∈ Ioo (a j) (b j)
      · right; right; left
        have hi0_eq := eq_endpoint_of_mem_Icc_notMem_Ioo (hp_box i₀) fun hi ↦ hno fun j ↦
          if hji : j = i₀ then hji ▸ hi else hall j hji
        have hns : p.2 i₀ ≠ cond side (b i₀) (a i₀) := fun heq ↦ hnf ⟨heq, hall⟩
        dsimp only [toU]; cases side <;> simp only [Bool.cond_false, Bool.cond_true] at hns
        · simp [hi0_eq.resolve_left hns]
        · simp [hi0_eq.resolve_right hns]
      · push Not at hall; obtain ⟨j, hjne, hj_not⟩ := hall
        right; right; right; refine ⟨j, hjne, ?_⟩
        dsimp only [toU]; rw [ite_eq_right (fun h ↦ hjne h.1)]
        exact (eq_endpoint_of_mem_Icc_notMem_Ioo (hp_box j) hj_not).elim
          (fun ha ↦ Or.inl (by rw [ha, sub_self, zero_div]))
          fun hb ↦ Or.inr (by rw [hb, div_self (sub_pos.mpr (hab j)).ne'])
  have hrf := freeFaceRetract_eq_self_of_nonfree i₀ p.1.2 (hto_mem p.2 hp_box) hB_unit
  simp [show R p = p from Prod.ext (Subtype.ext <| by
    change (Set.projIcc (0 : ℝ) 1 zero_le_one (freeFaceRetract i₀ p.1.1 (toU p.2)).1 : ℝ) = p.1.1
    rw [hrf]; exact congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one p.1.2))
    (by change fromU (freeFaceRetract i₀ p.1.1 (toU p.2)).2 = p.2; rw [hrf]; exact hfrom_to p.2)]

private noncomputable def dyadicLower (n k : ℕ) (m : Fin n → Fin (2 ^ k)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ ((m i : ℕ) : ℝ) / (2 : ℝ) ^ k

private noncomputable def dyadicUpper (n k : ℕ) (m : Fin n → Fin (2 ^ k)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (((m i : ℕ) : ℝ) + 1) / (2 : ℝ) ^ k

private noncomputable def dyadicCube (n k : ℕ) (m : Fin n → Fin (2 ^ k)) :
    Set (EuclideanSpace ℝ (Fin n)) := euclideanBox (dyadicLower n k m) (dyadicUpper n k m)

private noncomputable def dyadicOpenCube (n k : ℕ) (m : Fin n → Fin (2 ^ k)) :
    Set (EuclideanSpace ℝ (Fin n)) := euclideanOpenBox (dyadicLower n k m) (dyadicUpper n k m)

private noncomputable def dyadicFace (n k : ℕ) (m : Fin n → Fin (2 ^ k)) (j : Fin n) (side : Bool) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ dyadicCube n k m | x j = cond side (dyadicUpper n k m j) (dyadicLower n k m j)}

private noncomputable def dyadicOpenFace (n k : ℕ) (m : Fin n → Fin (2 ^ k)) (j : Fin n)
    (side : Bool) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ dyadicCube n k m | x j = cond side (dyadicUpper n k m j) (dyadicLower n k m j) ∧
      ∀ l ≠ j, x l ∈ Ioo (dyadicLower n k m l) (dyadicUpper n k m l)}

private def dyadicChild {n k : ℕ} (m : Fin n → Fin (2 ^ k)) (s : Fin n → Bool) :
    Fin n → Fin (2 ^ (k + 1)) := fun i ↦
  ⟨2 * (m i).1 + if s i then 1 else 0, by rw [pow_succ']; split_ifs <;> have := (m i).2 <;> omega⟩

private def dyadicParent {n k : ℕ} (m' : Fin n → Fin (2 ^ (k + 1))) : Fin n → Fin (2 ^ k) :=
  fun i ↦ ⟨(m' i).1 / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using (m' i).2)⟩

private def dyadicOffset {n k : ℕ} (m' : Fin n → Fin (2 ^ (k + 1))) : Fin n → Bool :=
  fun i ↦ decide ((m' i).1 % 2 = 1)

private lemma dyadicParent_child {n k : ℕ} (m : Fin n → Fin (2 ^ k)) (s : Fin n → Bool) :
    dyadicParent (dyadicChild m s) = m :=
  funext fun i ↦ Fin.ext (by dsimp [dyadicParent, dyadicChild]; cases s i <;> simp; omega)

private lemma dyadicChild_parent_offset {n k : ℕ} (m' : Fin n → Fin (2 ^ (k + 1))) :
    dyadicChild (dyadicParent m') (dyadicOffset m') = m' := funext fun i ↦ Fin.ext <| by
  dsimp [dyadicChild, dyadicParent, dyadicOffset]
  by_cases h : (m' i).1 % 2 = 1 <;> simp [h] <;> omega

private lemma dyadicChild_inj {n k : ℕ} {m₁ m₂ : Fin n → Fin (2 ^ k)} {s₁ s₂ : Fin n → Bool}
    (h : dyadicChild m₁ s₁ = dyadicChild m₂ s₂) : m₁ = m₂ ∧ s₁ = s₂ :=
  ⟨by simpa [dyadicParent_child] using congr_arg dyadicParent h,
    funext fun i ↦ by
      have h0 : dyadicOffset (dyadicChild m₁ s₁) i = dyadicOffset (dyadicChild m₂ s₂) i :=
        congr_fun (congr_arg dyadicOffset h) i
      cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp [dyadicOffset, dyadicChild, h1, h2] at h0 ⊢⟩

private lemma update_flip_self {n : ℕ} (s : Fin n → Bool) (j : Fin n) :
    Function.update (Function.update s j (!s j)) j (!Function.update s j (!s j) j) = s := by
  ext l; by_cases hlj : l = j <;> [subst hlj; skip] <;> simp [Function.update_of_ne, *]

private lemma dyadicMid_eq {n k : ℕ} {m : Fin n → Fin (2 ^ k)} {s : Fin n → Bool} {j : Fin n}
    {x : EuclideanSpace ℝ (Fin n)}
    (hxj : x j = cond (!s j) (dyadicUpper n (k + 1) (dyadicChild m s) j)
      (dyadicLower n (k + 1) (dyadicChild m s) j)) :
    x j = ((2 * (m j).1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
  cases hs : s j <;> simpa [dyadicLower, dyadicUpper, dyadicChild, hs] using hxj

private lemma dyadicIdx_eq_of_mem_Ioo_Icc {n k : ℕ} {m₁ m₂ : Fin n → Fin (2 ^ k)} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)}
    (h1 : x i ∈ Ioo (dyadicLower n k m₁ i) (dyadicUpper n k m₁ i))
    (h2 : x i ∈ Icc (dyadicLower n k m₂ i) (dyadicUpper n k m₂ i)) : m₂ i = m₁ i := Fin.ext <| by
  have hs_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  dsimp only [dyadicLower, dyadicUpper] at h1 h2
  have ha : (m₂ i).1 < (m₁ i).1 + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hs_pos).mp (lt_of_le_of_lt h2.1 h1.2)
  have hb : (m₁ i).1 < (m₂ i).1 + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hs_pos).mp (lt_of_lt_of_le h1.1 h2.2)
  omega

private lemma dyadicCube_child_subset {n k : ℕ} (m : Fin n → Fin (2 ^ k)) (s : Fin n → Bool) :
    dyadicCube n (k + 1) (dyadicChild m s) ⊆ dyadicCube n k m := fun _ hx i ↦ by
  obtain ⟨hl, hu⟩ := hx i; have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  dsimp only [dyadicLower, dyadicUpper, dyadicChild] at hl hu ⊢; rw [pow_succ'] at hl hu
  cases hs : s i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl hu
  · exact ⟨(le_of_eq (by push_cast; field_simp; ring)).trans hl,
      hu.trans ((div_le_div_iff₀ (by positivity) h2).mpr (by push_cast; nlinarith))⟩
  · exact ⟨((div_le_div_iff₀ h2 (by positivity)).mpr (by push_cast; nlinarith)).trans hl,
      hu.trans (le_of_eq (by push_cast; field_simp; ring))⟩

private lemma dyadicCube_eq_iUnion_children {n k : ℕ} (m : Fin n → Fin (2 ^ k)) :
    dyadicCube n k m = ⋃ s : Fin n → Bool, dyadicCube n (k + 1) (dyadicChild m s) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun s ↦ dyadicCube_child_subset m s)
  classical
  refine mem_iUnion.mpr ⟨fun i ↦ decide ((((m i : ℕ) : ℝ) + 1 / 2) / (2 : ℝ) ^ k ≤ x i), fun i ↦ ?_⟩
  obtain ⟨hl, hu⟩ := hx i; have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  dsimp only [dyadicLower, dyadicUpper, dyadicChild] at hl hu ⊢; rw [pow_succ']
  by_cases hmid : (((m i : ℕ) : ℝ) + 1 / 2) / (2 : ℝ) ^ k ≤ x i
  · simp only [decide_eq_true hmid, ↓reduceIte]
    exact ⟨(le_of_eq (by push_cast; field_simp)).trans hmid,
      hu.trans (le_of_eq (by push_cast; field_simp; ring))⟩
  · simp only [decide_eq_false hmid, Bool.false_eq_true, ↓reduceIte]; push Not at hmid
    exact ⟨(le_of_eq (by push_cast; field_simp; ring)).trans hl,
      hmid.le.trans (le_of_eq (by push_cast; field_simp; ring))⟩

private lemma dyadicFace_inner_subset_flip {n k : ℕ} (m : Fin n → Fin (2 ^ k)) (s : Fin n → Bool)
    (j : Fin n) : dyadicFace n (k + 1) (dyadicChild m s) j (!s j) ⊆
      dyadicCube n (k + 1) (dyadicChild m (Function.update s j (!s j))) := fun x ⟨hx, hxj⟩ l ↦ by
  by_cases hlj : l = j
  · subst hlj; rw [dyadicMid_eq hxj]
    cases hs : s l <;> simp only [dyadicLower, dyadicUpper, dyadicChild, Function.update_self,
      Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, mem_Icc]
    · exact ⟨le_of_eq (by push_cast; ring),
        div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)⟩
    · exact ⟨div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity),
        le_of_eq (by push_cast; ring)⟩
  · simpa [dyadicLower, dyadicUpper, dyadicChild, Function.update_of_ne hlj] using hx l

private lemma mem_dyadicCube_of_mem_openInnerFace {n k : ℕ} {m : Fin n → Fin (2 ^ k)}
    {s : Fin n → Bool} {i : Fin n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ dyadicOpenFace n (k + 1) (dyadicChild m s) i (!s i))
    {m₂' : Fin n → Fin (2 ^ (k + 1))} (hx₂ : x ∈ dyadicCube n (k + 1) m₂') :
    m₂' = dyadicChild m s ∨ m₂' = dyadicChild m (Function.update s i (!s i)) := by
  have hs_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hi_cases : (m₂' i).1 = 2 * (m i).1 ∨ (m₂' i).1 = 2 * (m i).1 + 1 := by
    obtain ⟨hl2, hu2⟩ := hx₂ i; rw [dyadicMid_eq hx.2.1] at hl2 hu2
    dsimp only [dyadicLower, dyadicUpper] at hl2 hu2
    have h1 : (m₂' i).1 ≤ 2 * (m i).1 + 1 := by
      exact_mod_cast (div_le_div_iff_of_pos_right hs_pos).mp hl2
    have h2 : 2 * (m i).1 + 1 ≤ (m₂' i).1 + 1 := by
      exact_mod_cast (div_le_div_iff_of_pos_right hs_pos).mp hu2
    omega
  have hmk {t : Fin n → Bool} (hval : (m₂' i).1 = (dyadicChild m t i).1)
      (hrest : ∀ l ≠ i, t l = s l) : m₂' = dyadicChild m t := funext fun l ↦
    if hli : l = i then hli ▸ Fin.ext hval else (dyadicIdx_eq_of_mem_Ioo_Icc (hx.2.2 l hli)
      (hx₂ l)).trans (Fin.ext (by simp [dyadicChild, hrest l hli]))
  rcases hi_cases with h | h <;> cases hs : s i
  · exact Or.inl (hmk (by simp [dyadicChild, hs, h]) fun _ _ ↦ rfl)
  · exact Or.inr (hmk (by simp [dyadicChild, h]) fun _ hne ↦ Function.update_of_ne hne _ _)
  · exact Or.inr (hmk (by simp [dyadicChild, h]) fun _ hne ↦ Function.update_of_ne hne _ _)
  · exact Or.inl (hmk (by simp [dyadicChild, hs, h]) fun _ _ ↦ rfl)

private lemma notMem_dyadicCube_of_mem_openInnerFace_ne_parent {n k : ℕ}
    {m m₂ : Fin n → Fin (2 ^ k)} (hne : m₂ ≠ m) {s : Fin n → Bool} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ dyadicOpenFace n (k + 1) (dyadicChild m s) i (!s i)) :
    x ∉ dyadicCube n k m₂ := fun hx₂ ↦ by
  rw [dyadicCube_eq_iUnion_children] at hx₂; obtain ⟨τ, hxτ⟩ := mem_iUnion.mp hx₂
  rcases mem_dyadicCube_of_mem_openInnerFace hx hxτ with heq | heq <;>
    exact hne (by simpa [dyadicParent_child] using congr_arg dyadicParent heq)

private lemma notMem_dyadicCube_of_mem_openBox_ne {n k : ℕ} {m₁ m₂ : Fin n → Fin (2 ^ k)}
    (hne : m₁ ≠ m₂) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ dyadicOpenCube n k m₁) :
    x ∉ dyadicCube n k m₂ := fun hx₂ ↦
  hne (funext fun i ↦ (dyadicIdx_eq_of_mem_Ioo_Icc (hx i) (hx₂ i)).symm)

private lemma eq_of_mem_dyadicFace_and_openInnerFace {n k : ℕ} {m : Fin n → Fin (2 ^ k)}
    {s : Fin n → Bool} {i : Fin n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ dyadicOpenFace n (k + 1) (dyadicChild m s) i (!s i))
    {m₂' : Fin n → Fin (2 ^ (k + 1))} {j : Fin n} {b : Bool}
    (hxF : x ∈ dyadicFace n (k + 1) m₂' j b) :
    j = i ∧ ((m₂' = dyadicChild m s ∧ b = !s i) ∨
      (m₂' = dyadicChild m (Function.update s i (!s i)) ∧ b = s i)) := by
  have hm₂ := mem_dyadicCube_of_mem_openInnerFace hx hxF.1
  have hji : j = i := by
    by_contra hjne; have hlt := hx.2.2 j hjne
    have hch : m₂' j = dyadicChild m s j :=
      hm₂.elim (fun h ↦ h ▸ rfl) fun h ↦ by simp [h, dyadicChild, Function.update_of_ne hjne]
    have heq := hxF.2
    rw [show dyadicLower n (k + 1) m₂' j = dyadicLower n (k + 1) (dyadicChild m s) j by
        simp [dyadicLower, hch],
      show dyadicUpper n (k + 1) m₂' j = dyadicUpper n (k + 1) (dyadicChild m s) j by
        simp [dyadicUpper, hch]] at heq
    cases b <;> [exact hlt.1.ne' (by simpa using heq); exact hlt.2.ne (by simpa using heq)]
  subst hji; refine ⟨rfl, ?_⟩
  have hs_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have heq := hxF.2; rw [dyadicMid_eq hx.2.1] at heq
  rcases hm₂ with rfl | rfl <;> [left; right] <;> refine ⟨rfl, ?_⟩ <;>
    (cases hb : b <;> cases hs : s j <;>
      simp only [hb, hs, Bool.cond_false, Bool.cond_true, Bool.not_false, Bool.not_true,
        dyadicLower, dyadicUpper, dyadicChild, Function.update_self, ↓reduceIte,
        Bool.false_eq_true] at heq ⊢ <;>
      (have := (div_left_inj₀ hs_pos.ne').mp heq; norm_cast at this; omega))

private lemma exists_nonfree_dyadicFace {n k : ℕ} {m' : Fin n → Fin (2 ^ k)} {i : Fin n}
    {side : Bool} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ dyadicCube n k m')
    (hno : x ∉ dyadicOpenCube n k m') (hnof : x ∉ dyadicOpenFace n k m' i side) :
    ∃ (j : Fin n) (b : Bool), x ∈ dyadicFace n k m' j b ∧ (j, b) ≠ (i, side) := by
  by_cases hall : ∀ l ≠ i, x l ∈ Ioo (dyadicLower n k m' l) (dyadicUpper n k m' l)
  · have hi_eq := eq_endpoint_of_mem_Icc_notMem_Ioo (hx i) fun hi ↦ hno fun l ↦
      if hli : l = i then hli ▸ hi else hall l hli
    have hnf : x i ≠ cond side (dyadicUpper n k m' i) (dyadicLower n k m' i) :=
      fun h ↦ hnof ⟨hx, h, hall⟩
    refine ⟨i, !side, ⟨hx, ?_⟩, fun heq ↦ ?_⟩
    · cases side <;> simp only [Bool.cond_false, Bool.cond_true] at hnf <;>
        [simpa using hi_eq.resolve_left hnf; simpa using hi_eq.resolve_right hnf]
    · have hb := (Prod.mk.inj heq).2; cases side <;> simp at hb
  · push Not at hall; obtain ⟨j, hjne, hj_no⟩ := hall
    exact (eq_endpoint_of_mem_Icc_notMem_Ioo (hx j) hj_no).elim
      (fun hlo ↦ ⟨j, false, ⟨hx, by simpa using hlo⟩, fun h ↦ hjne (congr_arg Prod.fst h)⟩)
      fun hhi ↦ ⟨j, true, ⟨hx, by simpa using hhi⟩, fun h ↦ hjne (congr_arg Prod.fst h)⟩

private def hammingDist {n : ℕ} (s t : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ s i ≠ t i).card

private lemma hammingDist_update_lt {n : ℕ} {s t : Fin n → Bool} {i : Fin n} (hi : s i ≠ t i) :
    hammingDist (Function.update s i (!s i)) t + 1 = hammingDist s t := by
  have hsub : Finset.univ.filter (fun j ↦ Function.update s i (!s i) j ≠ t j) =
      (Finset.univ.filter fun j ↦ s j ≠ t j).erase i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self, ne_eq, not_true_eq_false, false_and, iff_false,
        not_not]; cases h1 : s j <;> cases h2 : t j <;> simp_all
    · simp [hji]
  dsimp only [hammingDist]; rw [hsub]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

private lemma continuousOn_biUnion_finset {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Finset α} {C : α → Set X} (hC : ∀ a ∈ s, IsClosed (C a)) {f : X → Y}
    (hf : ∀ a ∈ s, ContinuousOn f (C a)) : ContinuousOn f (⋃ a ∈ s, C a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_empty]
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union_of_isClosed
      (ih (fun _ hb ↦ hC _ (Finset.mem_insert_of_mem hb))
        (fun _ hb ↦ hf _ (Finset.mem_insert_of_mem hb))) (hC a (Finset.mem_insert_self a s))
      ((Finset.finite_toSet s).isClosed_biUnion fun _ hb ↦ hC _ (Finset.mem_insert_of_mem hb))

private lemma hasCoveringDimLT_biUnion_finset_dyadicFace {n k : ℕ} {α : Type*} (s : Finset α)
    (m : α → (Fin n → Fin (2 ^ k))) (j : α → Fin n) (side : α → Bool) :
    HasCoveringDimLT (⋃ a ∈ s, dyadicFace n k (m a) (j a) (side a)) n := by
  let S := ⋃ a ∈ s, dyadicFace n k (m a) (j a) (side a)
  have hcl (a : s) : IsClosed (dyadicFace n k (m a.1) (j a.1) (side a.1)) :=
    (isClosed_euclideanBox _ _).inter
      (isClosed_eq (PiLp.continuous_apply 2 _ (j a.1)) continuous_const)
  have hsub (a : s) : dyadicFace n k (m a.1) (j a.1) (side a.1) ⊆
      boxBoundary (dyadicLower n k (m a.1)) (dyadicUpper n k (m a.1)) := fun x hx ↦
    ⟨hx.1, fun hopen ↦ by
      have hi := hopen (j a.1); have hx2 := hx.2
      cases hb : side a.1 <;> [exact hi.1.ne' (by simpa [hb] using hx2);
        exact hi.2.ne (by simpa [hb] using hx2)]⟩
  exact hasCoveringDimLT_of_finite_closed_cover
    (F := fun a : s ↦ (Subtype.val : S → _) ⁻¹' dyadicFace n k (m a.1) (j a.1) (side a.1))
    (fun a ↦ (hcl a).preimage continuous_subtype_val)
    (eq_univ_of_forall fun x ↦ by
      obtain ⟨a, has, hxa⟩ := mem_iUnion₂.mp x.2; exact mem_iUnion.mpr ⟨⟨a, has⟩, hxa⟩)
    fun a ↦ ((Set.subtypePreimageHomeomorph (subset_biUnion_of_mem a.2)).hasCoveringDimLT n).mpr
      ((hcl a).hasCoveringDimLT_of_subset (hsub a) (hasCoveringDimLT_boxBoundary _ _))

private noncomputable def dyadicGood (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    Finset (Fin n → Fin (2 ^ k)) :=
  @Finset.filter _ (fun m ↦ dyadicCube n k m ⊆ U) (Classical.decPred _) Finset.univ

private lemma mem_dyadicGood_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {m : Fin n → Fin (2 ^ k)} : m ∈ dyadicGood n U k ↔ dyadicCube n k m ⊆ U := by simp [dyadicGood]

private noncomputable def dyadicUnion (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) := ⋃ m ∈ dyadicGood n U k, dyadicCube n k m

private lemma isClosed_dyadicUnion {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (k : ℕ) :
    IsClosed (dyadicUnion n U k) :=
  (Finset.finite_toSet (dyadicGood n U k)).isClosed_biUnion fun _ _ ↦ isClosed_euclideanBox _ _

private lemma dyadicUnion_mono {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : dyadicUnion n U k₁ ⊆ dyadicUnion n U k₂ := by
  induction hk with
  | refl => exact Subset.rfl
  | step _ ih =>
    refine ih.trans fun _ hx ↦ ?_
    obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.mp hx
    rw [dyadicCube_eq_iUnion_children] at hxm; obtain ⟨s, hxs⟩ := mem_iUnion.mp hxm
    exact mem_iUnion₂.mpr ⟨dyadicChild m s,
      mem_dyadicGood_iff.mpr ((dyadicCube_child_subset m s).trans (mem_dyadicGood_iff.mp hm)), hxs⟩

private def IsHomotopyOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h_amb : X → Y) (c : Y) (K : Set X) (F : I × X → Y) : Prop :=
  ContinuousOn F ((univ : Set I) ×ˢ K) ∧ (∀ x ∈ K, F (0, x) = h_amb x) ∧ ∀ x ∈ K, F (1, x) = c

private lemma homotopy_glued_eq_of_mem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {c : Y} {h_amb : X → Y} {F : I × X → Y} (hF : IsHomotopyOn h_amb c A F)
    {p : I × X} (hp : p.2 ∈ A) :
    (if p.1 = 0 then h_amb p.2 else if p.1 = 1 then c else F p) = F p := by
  split_ifs with h0 h1
  · rw [show p = (0, p.2) from Prod.ext h0 rfl, hF.2.1 p.2 hp]
  · rw [show p = (1, p.2) from Prod.ext h1 rfl, hF.2.2 p.2 hp]
  · rfl

private lemma continuousOn_homotopy_glued {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U A B : Set X} {c : Y} {h_amb : X → Y} {F : I × X → Y}
    (hh : ContinuousOn h_amb U) (hA : IsClosed A) (hB : IsClosed B) (hBU : B ⊆ U)
    (hF : IsHomotopyOn h_amb c A F) :
    ContinuousOn (fun p : I × X ↦ if p.1 = 0 then h_amb p.2 else if p.1 = 1 then c else F p)
      ({p | p.2 ∈ B ∧ p.1 = 0} ∪ {p | p.2 ∈ B ∧ p.1 = 1} ∪ {p | p.2 ∈ B ∧ p.2 ∈ A}) := by
  let g (p : I × X) : Y := if p.1 = 0 then h_amb p.2 else if p.1 = 1 then c else F p
  let S0 : Set (I × X) := {p | p.2 ∈ B ∧ p.1 = 0}
  let S1 : Set (I × X) := {p | p.2 ∈ B ∧ p.1 = 1}
  let SA : Set (I × X) := {p | p.2 ∈ B ∧ p.2 ∈ A}
  have hcl0 : IsClosed S0 :=
    (hB.preimage continuous_snd).inter (isClosed_eq continuous_fst continuous_const)
  have hcl1 : IsClosed S1 :=
    (hB.preimage continuous_snd).inter (isClosed_eq continuous_fst continuous_const)
  have hclA : IsClosed SA := (hB.preimage continuous_snd).inter (hA.preimage continuous_snd)
  have hf0 : ContinuousOn g S0 :=
    (hh.comp continuous_snd.continuousOn fun _ (hp : _ ∈ S0) ↦ hBU hp.1).congr
      fun _ hp ↦ by simp [g, hp.2]
  have hf1 : ContinuousOn g S1 :=
    (continuousOn_const (c := c)).congr fun _ (hp : _ ∈ S1) ↦ by simp [g, hp.2]
  have hfA : ContinuousOn g SA :=
    (hF.1.mono fun _ (hp : _ ∈ SA) ↦ ⟨mem_univ _, hp.2⟩).congr
      fun _ hp ↦ homotopy_glued_eq_of_mem hF hp.2
  exact (hf0.union_of_isClosed hf1 hcl0 hcl1).union_of_isClosed hfA (hcl0.union hcl1) hclA

private lemma extend_homotopy_across_compact_lt {n : ℕ} {U K Sface : Set (EuclideanSpace ℝ (Fin n))}
    {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    {h_amb : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh_cont : ContinuousOn h_amb U) (hK_closed : IsClosed K) (hS_closed : IsClosed Sface)
    (hS_compact : IsCompact Sface) (hS_sub : Sface ⊆ U) (hS_dim : HasCoveringDimLT Sface n)
    {F_k : I × EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hF : IsHomotopyOn h_amb c K F_k) :
    ∃ F₀, IsHomotopyOn h_amb c (K ∪ Sface) F₀ ∧ EqOn F₀ F_k ((univ : Set I) ×ˢ K) := by
  classical
  have : CompactSpace Sface := isCompact_iff_compactSpace.mp hS_compact
  have hIS_dim : HasCoveringDimLT (I × Sface) (n + 1) :=
    ((Homeomorph.prodComm I Sface).hasCoveringDimLT (n + 1)).mpr (hS_dim.prod_Icc 0 1)
  let S₀ : Set (I × Sface) := {p | p.1 = 0} ∪ {p | p.1 = 1} ∪ {p | p.2.1 ∈ K}
  have hS₀_closed : IsClosed S₀ := ((isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_fst continuous_const)).union
    (hK_closed.preimage (continuous_subtype_val.comp continuous_snd))
  let f₀ (p : I × Sface) := if p.1 = 0 then h_amb p.2.1 else if p.1 = 1 then c else F_k (p.1, p.2.1)
  have hf₀_cont : ContinuousOn f₀ S₀ :=
    (continuousOn_homotopy_glued hh_cont hK_closed hS_closed hS_sub hF).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      fun p hp ↦ by rcases hp with (h | h) | h <;> [exact Or.inl (Or.inl ⟨p.2.2, h⟩);
        exact Or.inl (Or.inr ⟨p.2.2, h⟩); exact Or.inr ⟨p.2.2, h⟩]
  obtain ⟨G, hG_cont, hG_eq⟩ :=
    hIS_dim.exists_continuous_sphere_extension hS₀_closed hf₀_cont.domRestrict
  let F₀ (p : I × EuclideanSpace ℝ (Fin n)) :=
    if p.2 ∈ K then F_k p else if hS : p.2 ∈ Sface then G (p.1, ⟨p.2, hS⟩) else c
  have hF₀_K : EqOn F₀ F_k ((univ : Set I) ×ˢ K) := fun _ hp ↦ by simp [F₀, hp.2]
  have hF₀_S (t : I) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Sface) :
      F₀ (t, x) = G (t, ⟨x, hx⟩) := by
    by_cases hxK : x ∈ K
    · simp only [F₀, hxK, ↓reduceIte]
      exact (homotopy_glued_eq_of_mem hF (p := (t, x)) hxK).symm.trans
        (hG_eq ⟨(t, ⟨x, hx⟩), Or.inr hxK⟩).symm
    · simp [F₀, hxK, hx]
  refine ⟨F₀, ⟨?_, fun x hx ↦ hx.elim (fun h ↦ (hF₀_K ⟨mem_univ _, h⟩).trans (hF.2.1 x h))
      fun h ↦ (hF₀_S 0 x h).trans (by simpa [f₀] using hG_eq ⟨(0, ⟨x, h⟩), Or.inl (Or.inl rfl)⟩),
    fun x hx ↦ hx.elim (fun h ↦ (hF₀_K ⟨mem_univ _, h⟩).trans (hF.2.2 x h)) fun h ↦
      (hF₀_S 1 x h).trans (by simpa [f₀] using hG_eq ⟨(1, ⟨x, h⟩), Or.inl (Or.inr rfl)⟩)⟩, hF₀_K⟩
  rw [prod_union]
  refine (hF.1.congr hF₀_K).union_of_isClosed (continuousOn_iff_continuous_domRestrict.mpr
    ((hG_cont.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q ↦ q.2.2))).congr
      fun q ↦ (hF₀_S q.1.1 q.1.2 q.2.2).symm))
    (isClosed_univ.prod hK_closed) (isClosed_univ.prod hS_closed)

private lemma extend_homotopy_across_layer {n k : ℕ} {U A : Set (EuclideanSpace ℝ (Fin n))}
    {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    {h_amb : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh_cont : ContinuousOn h_amb U) (hA_closed : IsClosed A)
    {L : Finset ((Fin n → Fin (2 ^ k)) × (Fin n → Bool))}
    (chosen : (Fin n → Fin (2 ^ k)) → (Fin n → Bool) → Fin n)
    (hL_sub_U : ∀ q ∈ L, dyadicCube n (k + 1) (dyadicChild q.1 q.2) ⊆ U)
    (hA_iff : ∀ q ∈ L, ∀ x ∈ dyadicCube n (k + 1) (dyadicChild q.1 q.2), x ∈ A ↔
      x ∉ dyadicOpenCube n (k + 1) (dyadicChild q.1 q.2) ∧
      x ∉ dyadicOpenFace n (k + 1) (dyadicChild q.1 q.2) (chosen q.1 q.2) (!q.2 (chosen q.1 q.2)))
    (hinter_L : ∀ q₁ ∈ L, ∀ q₂ ∈ L, q₁ ≠ q₂ →
      ∀ x, x ∈ dyadicCube n (k + 1) (dyadicChild q₁.1 q₁.2) →
        x ∈ dyadicCube n (k + 1) (dyadicChild q₂.1 q₂.2) → x ∈ A)
    {F_r : I × EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hFr : IsHomotopyOn h_amb c A F_r) :
    ∃ F_next, IsHomotopyOn h_amb c (A ∪ ⋃ q ∈ L, dyadicCube n (k + 1) (dyadicChild q.1 q.2))
      F_next ∧ EqOn F_next F_r ((univ : Set I) ×ˢ A) := by
  classical
  let Sn := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let Q (q : (Fin n → Fin (2 ^ k)) × (Fin n → Bool)) := dyadicCube n (k + 1) (dyadicChild q.1 q.2)
  have hex_G (q) (hqL : q ∈ L) : ∃ G : I × EuclideanSpace ℝ (Fin n) → Sn,
      IsHomotopyOn h_amb c (Q q) G ∧ ∀ p, p.2 ∈ Q q → p.2 ∈ A → G p = F_r p := by
    have hBq_eq : boxNonFree (dyadicLower n (k + 1) (dyadicChild q.1 q.2))
        (dyadicUpper n (k + 1) (dyadicChild q.1 q.2)) (chosen q.1 q.2) (!q.2 (chosen q.1 q.2)) =
        {p | p.2 ∈ Q q ∧ p.1 = 0} ∪ {p | p.2 ∈ Q q ∧ p.1 = 1} ∪ {p | p.2 ∈ Q q ∧ p.2 ∈ A} := by
      ext p; by_cases hpQ : p.2 ∈ Q q
      · simp only [boxNonFree, Q, mem_union, mem_ofPred_eq, hpQ, true_and,
          hA_iff q hqL p.2 hpQ, dyadicOpenFace, dyadicOpenCube]; tauto
      · simp only [boxNonFree, Q, dyadicCube, mem_union, mem_ofPred_eq] at hpQ ⊢; tauto
    obtain ⟨G, hG_cont, hG_eq⟩ := exists_extension_on_box_from_nonfree
      (fun _ ↦ div_lt_div_of_pos_right (by linarith) (by positivity)) (chosen q.1 q.2)
      (!q.2 (chosen q.1 q.2)) (hBq_eq.symm ▸ continuousOn_homotopy_glued hh_cont hA_closed
        (isClosed_euclideanBox _ _) (hL_sub_U q hqL) hFr)
    exact ⟨G, ⟨hG_cont, fun x hx ↦ by simpa using hG_eq (x := (0, x)) ⟨hx, Or.inl rfl⟩,
      fun x hx ↦ by simpa using hG_eq (x := (1, x)) ⟨hx, Or.inr (Or.inl rfl)⟩⟩,
      fun p hpQ hpA ↦ by
        obtain ⟨hno, hnof⟩ := (hA_iff q hqL p.2 hpQ).mp hpA
        exact (hG_eq ⟨hpQ, Or.inr (Or.inr ⟨hno, fun h ↦ hnof ⟨hpQ, h⟩⟩)⟩).trans
          (homotopy_glued_eq_of_mem hFr hpA)⟩
  let G (q) := if hq : q ∈ L then Classical.choose (hex_G q hq) else fun _ ↦ c
  have hG_spec (q) (hq : q ∈ L) : IsHomotopyOn h_amb c (Q q) (G q) ∧
      ∀ p, p.2 ∈ Q q → p.2 ∈ A → G q p = F_r p := by
    simpa only [G, hq, ↓reduceDIte] using Classical.choose_spec (hex_G q hq)
  let F_next (p : I × EuclideanSpace ℝ (Fin n)) : Sn :=
    if p.2 ∈ A then F_r p else if hex : ∃ q ∈ L, p.2 ∈ Q q then G (Classical.choose hex) p else c
  have hFnext_A : EqOn F_next F_r ((univ : Set I) ×ˢ A) := fun _ hp ↦ by simp [F_next, hp.2]
  have hFnext_Q (q) (hq : q ∈ L) : EqOn F_next (G q) ((univ : Set I) ×ˢ Q q) := fun p hp ↦ by
    by_cases hpA : p.2 ∈ A
    · simp only [F_next, hpA, ↓reduceIte]; exact ((hG_spec q hq).2 p hp.2 hpA).symm
    · have hex : ∃ q' ∈ L, p.2 ∈ Q q' := ⟨q, hq, hp.2⟩
      simp only [F_next, hpA, ↓reduceIte, hex, ↓reduceDIte]
      obtain ⟨hq'_L, hq'_mem⟩ := Classical.choose_spec hex
      rw [show Classical.choose hex = q by
        by_contra hne; exact hpA (hinter_L _ hq'_L q hq hne p.2 hq'_mem hp.2)]
  refine ⟨F_next, ⟨?_, fun x hx ↦ hx.elim (fun h ↦ (hFnext_A ⟨mem_univ _, h⟩).trans (hFr.2.1 x h))
      fun hxL ↦ by obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hxL
                   exact (hFnext_Q q hq ⟨mem_univ _, hxq⟩).trans ((hG_spec q hq).1.2.1 x hxq),
    fun x hx ↦ hx.elim (fun h ↦ (hFnext_A ⟨mem_univ _, h⟩).trans (hFr.2.2 x h)) fun hxL ↦ by
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hxL
      exact (hFnext_Q q hq ⟨mem_univ _, hxq⟩).trans ((hG_spec q hq).1.2.2 x hxq)⟩, hFnext_A⟩
  rw [prod_union]
  refine (hFr.1.congr hFnext_A).union_of_isClosed ?_ (isClosed_univ.prod hA_closed)
    (isClosed_univ.prod ((Finset.finite_toSet L).isClosed_biUnion fun _ _ ↦
      isClosed_euclideanBox _ _))
  rw [show (univ : Set I) ×ˢ (⋃ q ∈ L, Q q) = ⋃ q ∈ L, (univ : Set I) ×ˢ Q q by ext; simp]
  exact continuousOn_biUnion_finset (fun _ _ ↦ isClosed_univ.prod (isClosed_euclideanBox _ _))
    fun q hq ↦ (hG_spec q hq).1.1.congr (hFnext_Q q hq)

private lemma exists_dyadic_step_extension {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    {h_amb : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh_cont : ContinuousOn h_amb U) (k : ℕ)
    {F_k : I × EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hF : IsHomotopyOn h_amb c (dyadicUnion n U k) F_k) :
    ∃ F_next, IsHomotopyOn h_amb c (dyadicUnion n U (k + 1)) F_next ∧
      EqOn F_next F_k ((univ : Set I) ×ˢ dyadicUnion n U k) := by
  classical
  let P := (Fin n → Fin (2 ^ k)) × (Fin n → Bool)
  let goodK := dyadicGood n U k; let goodK1 := dyadicGood n U (k + 1)
  let Kk := dyadicUnion n U k; let Kk1 := dyadicUnion n U (k + 1)
  let Q (q : P) := dyadicCube n (k + 1) (dyadicChild q.1 q.2)
  have hbad_child (m) (hm : m ∉ goodK) : ∃ s₀, dyadicChild m s₀ ∉ goodK1 := by
    by_contra! hall; exact hm (mem_dyadicGood_iff.mpr <|
      (dyadicCube_eq_iUnion_children m).symm ▸ iUnion_subset fun s ↦ mem_dyadicGood_iff.mp (hall s))
  let s₀ (m) := if hm : m ∉ goodK then Classical.choose (hbad_child m hm) else fun _ ↦ false
  have hex_coord (m s) (hm : m ∉ goodK) (hs : dyadicChild m s ∈ goodK1) : ∃ i, s i ≠ s₀ m i := by
    by_contra! hall
    exact (by simpa [s₀, hm] using Classical.choose_spec (hbad_child m hm) :
      dyadicChild m (s₀ m) ∉ goodK1) (funext hall ▸ hs)
  let chosen (m) (s : Fin n → Bool) : Fin n :=
    if h : m ∉ goodK ∧ dyadicChild m s ∈ goodK1 then Classical.choose (hex_coord m s h.1 h.2)
    else ⟨0, hn⟩
  have hchosen_ne {m s} (hm : m ∉ goodK) (hs : dyadicChild m s ∈ goodK1) :
      s (chosen m s) ≠ s₀ m (chosen m s) := by
    have h : m ∉ goodK ∧ dyadicChild m s ∈ goodK1 := ⟨hm, hs⟩
    simpa [chosen, h] using Classical.choose_spec (hex_coord m s hm hs)
  let SigmaFaces : Finset (P × (Fin n × Bool)) :=
    Finset.univ.filter fun f ↦ f.1.1 ∉ goodK ∧ dyadicChild f.1.1 f.1.2 ∈ goodK1 ∧
      ¬ (f.2.2 = !f.1.2 f.2.1 ∧ f.2.1 = chosen f.1.1 f.1.2) ∧
      ¬ (f.2.2 = !f.1.2 f.2.1 ∧
          dyadicChild f.1.1 (Function.update f.1.2 f.2.1 (!f.1.2 f.2.1)) ∈ goodK1 ∧
          f.2.1 = chosen f.1.1 (Function.update f.1.2 f.2.1 (!f.1.2 f.2.1)))
  let Sface := ⋃ f ∈ SigmaFaces, dyadicFace n (k + 1) (dyadicChild f.1.1 f.1.2) f.2.1 f.2.2
  have hF_cl (f : P × (Fin n × Bool)) :
      IsClosed (dyadicFace n (k + 1) (dyadicChild f.1.1 f.1.2) f.2.1 f.2.2) :=
    (isClosed_euclideanBox _ _).inter
      (isClosed_eq (PiLp.continuous_apply 2 _ f.2.1) continuous_const)
  have hS_closed : IsClosed Sface :=
    (Finset.finite_toSet SigmaFaces).isClosed_biUnion fun f _ ↦ hF_cl f
  have hF_base := extend_homotopy_across_compact_lt hh_cont (isClosed_dyadicUnion k) hS_closed
    (SigmaFaces.isCompact_biUnion fun f _ ↦
      (isCompact_euclideanBox _ _).of_isClosed_subset (hF_cl f) fun _ hx ↦ hx.1)
    (fun _ hx ↦ by
      obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
      exact mem_dyadicGood_iff.mp (Finset.mem_filter.mp hf).2.2.1 hxf.1)
    (hasCoveringDimLT_biUnion_finset_dyadicFace SigmaFaces
      (fun f ↦ dyadicChild f.1.1 f.1.2) (fun f ↦ f.2.1) (fun f ↦ f.2.2)) hF
  let Added (r : ℕ) : Finset P := Finset.univ.filter fun p ↦
    p.1 ∉ goodK ∧ dyadicChild p.1 p.2 ∈ goodK1 ∧ n < hammingDist p.2 (s₀ p.1) + r
  let A (r : ℕ) := Kk ∪ Sface ∪ ⋃ p ∈ Added r, Q p
  have hind : ∀ r ≤ n, ∃ F_r, IsHomotopyOn h_amb c (A r) F_r ∧
      EqOn F_r F_k ((univ : Set I) ×ˢ Kk) := by
    intro r; induction r with
    | zero =>
      intro _; have hemp : Added 0 = ∅ := by
        ext p; simp only [Added, Finset.mem_filter, Finset.mem_univ, true_and, add_zero,
          Finset.notMem_empty, iff_false, not_and, not_lt, hammingDist]
        exact fun _ _ ↦ by
          simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin n)))
      simpa [A, hemp] using hF_base
    | succ r ih =>
      intro hrn; obtain ⟨F_r, hFr, hFr_eqK⟩ := ih (Nat.le_of_succ_le hrn)
      let L : Finset P := Finset.univ.filter fun p ↦
        p.1 ∉ goodK ∧ dyadicChild p.1 p.2 ∈ goodK1 ∧ hammingDist p.2 (s₀ p.1) = n - r
      have hA_succ : A (r + 1) = A r ∪ ⋃ q ∈ L, Q q := by
        ext x; simp only [A, Q, mem_union, mem_iUnion, exists_prop, Added, L, Finset.mem_filter,
          Finset.mem_univ, true_and]; constructor
        · rintro ((hx | hx) | ⟨q, ⟨h1, h2, h3⟩, hxq⟩)
          · exact Or.inl (Or.inl (Or.inl hx))
          · exact Or.inl (Or.inl (Or.inr hx))
          · exact if hgt : n < hammingDist q.2 (s₀ q.1) + r then
              Or.inl (Or.inr ⟨q, ⟨h1, h2, hgt⟩, hxq⟩) else Or.inr ⟨q, ⟨h1, h2, by omega⟩, hxq⟩
        · rintro (((hx | hx) | ⟨q, ⟨h1, h2, _⟩, hxq⟩) | ⟨q, ⟨h1, h2, _⟩, hxq⟩) <;>
            first | exact Or.inl (Or.inl hx) | exact Or.inl (Or.inr hx) |
              exact Or.inr ⟨q, ⟨h1, h2, by omega⟩, hxq⟩
      have hnonfree (q) (hqL : q ∈ L) (x) (hx_cube : x ∈ Q q)
          (hx_no : x ∉ dyadicOpenCube n (k + 1) (dyadicChild q.1 q.2))
          (hx_nof : x ∉ dyadicOpenFace n (k + 1) (dyadicChild q.1 q.2) (chosen q.1 q.2)
            (!q.2 (chosen q.1 q.2))) : x ∈ A r := by
        obtain ⟨hq_bad, hq_good, hq_dist⟩ := (Finset.mem_filter.mp hqL).2
        obtain ⟨j, b, hxF, hjb_ne⟩ := exists_nonfree_dyadicFace hx_cube hx_no hx_nof
        by_cases hcond2 : b = !q.2 j ∧ dyadicChild q.1 (Function.update q.2 j (!q.2 j)) ∈ goodK1 ∧
            j = chosen q.1 (Function.update q.2 j (!q.2 j))
        · obtain ⟨rfl, hτ_good, hj_chosen⟩ := hcond2
          let τ := Function.update q.2 j (!q.2 j)
          have hhd := hammingDist_update_lt
            (show τ j ≠ s₀ q.1 j by rw [hj_chosen]; exact hchosen_ne hq_bad hτ_good)
          rw [update_flip_self] at hhd
          exact Or.inr (mem_iUnion₂.mpr ⟨(q.1, τ), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hq_bad, hτ_good, by dsimp only; omega⟩,
            dyadicFace_inner_subset_flip q.1 q.2 j hxF⟩)
        · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨(q, (j, b)), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hq_bad, hq_good,
              fun ⟨hb, hj⟩ ↦ hjb_ne (Prod.ext hj (by dsimp only at hb hj; rw [← hj]; exact hb)),
              hcond2⟩, hxF⟩))
      have hA_iff (q) (hqL : q ∈ L) (x) (hxQ : x ∈ Q q) : x ∈ A r ↔
          x ∉ dyadicOpenCube n (k + 1) (dyadicChild q.1 q.2) ∧
          x ∉ dyadicOpenFace n (k + 1) (dyadicChild q.1 q.2) (chosen q.1 q.2)
            (!q.2 (chosen q.1 q.2)) := by
        refine ⟨fun hxA ↦ ⟨fun hx_open ↦ ?_, fun hx_of ↦ ?_⟩,
          fun ⟨h1, h2⟩ ↦ hnonfree q hqL x hxQ h1 h2⟩
        all_goals obtain ⟨hq_bad, hq_good, hq_dist⟩ := (Finset.mem_filter.mp hqL).2
        · rcases hxA with (hxK | hxS) | hxAdd
          · obtain ⟨m₂, hm₂, hxm₂⟩ := mem_iUnion₂.mp hxK
            rw [dyadicCube_eq_iUnion_children] at hxm₂; obtain ⟨τ, hxτ⟩ := mem_iUnion.mp hxm₂
            exact notMem_dyadicCube_of_mem_openBox_ne
              (fun heq ↦ hq_bad ((dyadicChild_inj (m₁ := q.1) (m₂ := m₂) heq).1.symm ▸ hm₂))
              hx_open hxτ
          · obtain ⟨f, _, hxf⟩ := mem_iUnion₂.mp hxS
            by_cases heq : dyadicChild q.1 q.2 = dyadicChild f.1.1 f.1.2
            · rw [← heq] at hxf; have hi := hx_open f.2.1; have hxf2 := hxf.2
              cases hb : f.2.2 <;> [exact hi.1.ne' (by simpa [hb] using hxf2);
                exact hi.2.ne (by simpa [hb] using hxf2)]
            · exact notMem_dyadicCube_of_mem_openBox_ne heq hx_open hxf.1
          · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxAdd
            have hp' := (Finset.mem_filter.mp hp).2
            exact notMem_dyadicCube_of_mem_openBox_ne (fun heq ↦ by
              obtain ⟨h1, h2⟩ := dyadicChild_inj heq; rw [← h1, ← h2] at hp'; omega) hx_open hxp
        · rcases hxA with (hxK | hxS) | hxAdd
          · obtain ⟨m₂, hm₂, hxm₂⟩ := mem_iUnion₂.mp hxK
            exact notMem_dyadicCube_of_mem_openInnerFace_ne_parent
              (fun (h : m₂ = q.1) ↦ hq_bad (h ▸ hm₂)) hx_of hxm₂
          · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hxS
            obtain ⟨-, -, hnot1, hnot2⟩ := (Finset.mem_filter.mp hf).2
            obtain ⟨hfj, ⟨heq, hfb⟩ | ⟨heq, hfb⟩⟩ :=
              eq_of_mem_dyadicFace_and_openInnerFace hx_of hxf
            · obtain ⟨h1, h2⟩ := dyadicChild_inj heq
              exact hnot1 ⟨by rw [hfb, hfj, h2], by rw [hfj, h1, h2]⟩
            · obtain ⟨h1, h2⟩ := dyadicChild_inj heq
              have hflip : Function.update f.1.2 (chosen q.1 q.2)
                  (!f.1.2 (chosen q.1 q.2)) = q.2 := by rw [h2]; exact update_flip_self _ _
              exact hnot2 ⟨by rw [hfb, hfj, h2]; simp,
                by rw [h1, hfj, hflip]; exact hq_good, by rw [h1, hfj, hflip]⟩
          · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxAdd
            obtain ⟨-, -, hp_dist⟩ := (Finset.mem_filter.mp hp).2
            rcases mem_dyadicCube_of_mem_openInnerFace hx_of hxp with heq | heq
            · obtain ⟨h1, h2⟩ := dyadicChild_inj heq; rw [h1, h2] at hp_dist; omega
            · obtain ⟨h1, h2⟩ := dyadicChild_inj heq
              have hhd := hammingDist_update_lt (hchosen_ne hq_bad hq_good)
              rw [h1, h2] at hp_dist; omega
      have hinter_L : ∀ q₁ ∈ L, ∀ q₂ ∈ L, q₁ ≠ q₂ → ∀ x, x ∈ Q q₁ → x ∈ Q q₂ → x ∈ A r := by
        intro q₁ hq₁ q₂ hq₂ hne x hx₁ hx₂
        refine hnonfree q₁ hq₁ x hx₁ (fun hx_open ↦ notMem_dyadicCube_of_mem_openBox_ne
          (fun h ↦ by obtain ⟨h1, h2⟩ := dyadicChild_inj h; exact hne (Prod.ext h1 h2))
          hx_open hx₂) fun hx_of ↦ ?_
        obtain ⟨hq₁_bad, hq₁_good, hq₁_dist⟩ := (Finset.mem_filter.mp hq₁).2
        obtain ⟨-, -, hq₂_dist⟩ := (Finset.mem_filter.mp hq₂).2
        rcases mem_dyadicCube_of_mem_openInnerFace hx_of hx₂ with heq | heq
        · obtain ⟨h1, h2⟩ := dyadicChild_inj heq; exact hne (Prod.ext h1.symm h2.symm)
        · obtain ⟨h1, h2⟩ := dyadicChild_inj heq
          have hhd := hammingDist_update_lt (hchosen_ne hq₁_bad hq₁_good)
          rw [h1, h2] at hq₂_dist; omega
      obtain ⟨F_next, hFnext, hFeq⟩ := extend_homotopy_across_layer hh_cont
        (((isClosed_dyadicUnion k).union hS_closed).union
          ((Finset.finite_toSet (Added r)).isClosed_biUnion fun _ _ ↦ isClosed_euclideanBox _ _))
        chosen (fun q hq ↦ mem_dyadicGood_iff.mp (Finset.mem_filter.mp hq).2.2.1)
        hA_iff hinter_L hFr
      exact ⟨F_next, hA_succ ▸ hFnext,
        fun p hp ↦ (hFeq ⟨mem_univ _, Or.inl (Or.inl hp.2)⟩).trans (hFr_eqK hp)⟩
  have hAn_eq : A n = Kk1 := Subset.antisymm (by
      rintro x ((hxK | hxS) | hxAdd)
      · exact dyadicUnion_mono (Nat.le_succ k) hxK
      · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hxS
        exact mem_iUnion₂.mpr ⟨dyadicChild f.1.1 f.1.2, (Finset.mem_filter.mp hf).2.2.1, hxf.1⟩
      · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxAdd
        exact mem_iUnion₂.mpr ⟨dyadicChild p.1 p.2, (Finset.mem_filter.mp hp).2.2.1, hxp⟩)
    fun x hx ↦ by
      obtain ⟨m', hm', hxm'⟩ := mem_iUnion₂.mp hx
      let p : P := (dyadicParent m', dyadicOffset m')
      have hchild : dyadicChild p.1 p.2 = m' := dyadicChild_parent_offset m'
      by_cases hm : p.1 ∈ goodK
      · exact Or.inl (Or.inl (mem_iUnion₂.mpr ⟨p.1, hm,
          dyadicCube_child_subset p.1 p.2 (by rw [hchild]; exact hxm')⟩))
      · obtain ⟨i, hi⟩ := hex_coord p.1 p.2 hm (by rw [hchild]; exact hm')
        exact Or.inr (mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm,
          by rw [hchild]; exact hm', Nat.lt_add_of_pos_left (Finset.card_pos.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)⟩, by dsimp [Q]; rwa [hchild]⟩)
  simpa [hAn_eq] using hind n le_rfl

private lemma mem_interior_dyadicUnion_of_isOpen {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hU_sub : U ⊆ {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Ioo (0 : ℝ) 1})
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ∃ k : ℕ, x ∈ interior (dyadicUnion n U k) := by
  classical
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i ↦ min (x i) (1 - x i))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let η : ℝ := min (x i₀) (1 - x i₀)
  have hη_pos : 0 < η := lt_min (hU_sub hx i₀).1 (sub_pos.mpr (hU_sub hx i₀).2)
  have hη (i : Fin n) : η ≤ x i ∧ x i ≤ 1 - η :=
    ⟨(hi₀ i (Finset.mem_univ i)).trans (min_le_left _ _),
      by linarith [(hi₀ i (Finset.mem_univ i)).trans (min_le_right _ _)]⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max (2 * ((n : ℝ) + 1) / r) (2 / η))
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hk_lt : max (2 * ((n : ℝ) + 1) / r) (2 / η) < (2 : ℝ) ^ k :=
    hk.trans (by exact_mod_cast Nat.lt_two_pow_self (n := k))
  let δ : ℝ := 1 / (2 : ℝ) ^ k
  have hδ_pos : 0 < δ := div_pos zero_lt_one h2k_pos
  have hδ_r : 2 * ((n : ℝ) + 1) * δ < r := by
    have := (div_lt_iff₀ hr_pos).mp ((le_max_left _ _).trans_lt hk_lt)
    dsimp [δ]; rw [mul_one_div, div_lt_iff₀ h2k_pos]; linarith
  have hδ_η : δ < η / 2 := by
    have := (div_lt_iff₀ hη_pos).mp ((le_max_right _ _).trans_lt hk_lt)
    dsimp [δ]; rw [div_lt_div_iff₀ h2k_pos two_pos]; linarith
  have hB_open : IsOpen {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |y i - x i| < δ / 2} := by
    rw [show {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |y i - x i| < δ / 2} =
      ⋂ i : Fin n, (fun y : EuclideanSpace ℝ (Fin n) ↦ |y i - x i|) ⁻¹' Iio (δ / 2) by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs
  refine ⟨k, interior_maximal (fun y hyB ↦ ?_) hB_open fun i ↦ by simp [half_pos hδ_pos]⟩
  have hy_oo (i : Fin n) : y i ∈ Ioo (0 : ℝ) 1 := by
    have := abs_lt.mp (hyB i); obtain ⟨_, _⟩ := hη i; exact ⟨by linarith, by linarith⟩
  let m : Fin n → Fin (2 ^ k) := fun i ↦
    ⟨min (Nat.floor (y i * (2 : ℝ) ^ k)) (2 ^ k - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by positivity) zero_lt_one)⟩
  have hym : y ∈ dyadicCube n k m := fun i ↦ by
    have hyl : 0 ≤ y i * (2 : ℝ) ^ k := mul_nonneg (hy_oo i).1.le h2k_pos.le
    have hfl_lt : Nat.floor (y i * (2 : ℝ) ^ k) < 2 ^ k := (Nat.floor_lt hyl).mpr
      (by exact_mod_cast (by nlinarith [(hy_oo i).2] : y i * (2 : ℝ) ^ k < (2 : ℝ) ^ k))
    dsimp only [dyadicLower, dyadicUpper]
    rw [show (m i).1 = Nat.floor (y i * (2 : ℝ) ^ k) from min_eq_left (Nat.le_sub_one_of_lt hfl_lt)]
    exact ⟨(div_le_iff₀ h2k_pos).mpr (Nat.floor_le hyl),
      (le_div_iff₀ h2k_pos).mpr (Nat.lt_floor_add_one _).le⟩
  refine mem_iUnion₂.mpr ⟨m, mem_dyadicGood_iff.mpr fun z hz ↦ hr_sub <| mem_ball.mpr (by
    rw [EuclideanSpace.dist_eq]; refine (Real.sqrt_lt' hr_pos).mpr ?_
    have hcoord (i : Fin n) : |z i - x i| ≤ 2 * δ := by
      obtain ⟨_, _⟩ := hz i; obtain ⟨_, _⟩ := hym i
      have : dyadicUpper n k m i - dyadicLower n k m i = δ := by
        dsimp [dyadicLower, dyadicUpper, δ]; ring
      have hzy : |z i - y i| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [abs_add_le (z i - y i) (y i - x i),
        show |(z i - y i) + (y i - x i)| = |z i - x i| by ring_nf, hyB i]
    have hsum : ∑ i : Fin n, dist (z i) (x i) ^ 2 ≤ (n : ℝ) * (2 * δ) ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg
        (by simpa [Real.dist_eq] using hcoord i) 2).trans_eq (by simp)
    exact hsum.trans_lt <| (mul_le_mul_of_nonneg_right
      (by nlinarith : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2) (sq_nonneg _)).trans_lt <|
      (show ((n : ℝ) + 1) ^ 2 * (2 * δ) ^ 2 = (2 * ((n : ℝ) + 1) * δ) ^ 2 by ring) ▸
        pow_lt_pow_left₀ hδ_r (by positivity) two_ne_zero), hym⟩

private lemma nullhomotopic_sphere_of_isOpen_subset_openUnitCube {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hU_sub : U ⊆ {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Ioo (0 : ℝ) 1})
    (h : C(U, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) : h.Nullhomotopic := by
  classical
  let Sn := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let c : Sn := ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
  let h_amb : EuclideanSpace ℝ (Fin n) → Sn := fun x ↦ if hx : x ∈ U then h ⟨x, hx⟩ else c
  have hh_cont : ContinuousOn h_amb U :=
    continuousOn_iff_continuous_domRestrict.mpr (h.continuous.congr fun x ↦ by simp [h_amb, x.2])
  let State (k : ℕ) := { F : I × EuclideanSpace ℝ (Fin n) → Sn //
    IsHomotopyOn h_amb c (dyadicUnion n U k) F }
  have h0 : dyadicUnion n U 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx ↦ by
    obtain ⟨m, hm, _⟩ := mem_iUnion₂.mp hx
    exact lt_irrefl 0 (hU_sub (mem_dyadicGood_iff.mp hm
      (show (0 : EuclideanSpace ℝ (Fin n)) ∈ dyadicCube n 0 m from fun i ↦ by
        simp [dyadicLower, dyadicUpper])) ⟨0, hn⟩).1
  let s0 : State 0 := ⟨fun _ ↦ c, by rw [h0, prod_empty]; exact continuousOn_empty _,
    fun _ hx ↦ False.elim (h0 ▸ hx : _ ∈ ∅), fun _ hx ↦ False.elim (h0 ▸ hx : _ ∈ ∅)⟩
  let seq (k : ℕ) : State k := Nat.rec s0 (fun k st ↦
    let hex := exists_dyadic_step_extension hn hh_cont k st.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩) k
  have hseq_le : ∀ {k₁ k₂}, k₁ ≤ k₂ →
      EqOn (seq k₂).1 (seq k₁).1 ((univ : Set I) ×ˢ dyadicUnion n U k₁) := by
    intro k₁ k₂ hk; induction hk with
    | refl => exact eqOn_refl _ _
    | step hle ih => exact fun p hp ↦
        ((Classical.choose_spec (exists_dyadic_step_extension hn hh_cont _ (seq _).2)).2
          ⟨mem_univ _, dyadicUnion_mono hle hp.2⟩).trans (ih hp)
  let H : I × U → Sn := fun p ↦
    (seq (Classical.choose (mem_interior_dyadicUnion_of_isOpen hn hU hU_sub p.2.2))).1 (p.1, p.2.1)
  have hH_eq (k : ℕ) (t : I) (x : U) (hxk : x.1 ∈ dyadicUnion n U k) :
      H (t, x) = (seq k).1 (t, x.1) :=
    (hseq_le (le_max_left _ k) (x := (t, x.1)) ⟨mem_univ t, interior_subset (Classical.choose_spec
      (mem_interior_dyadicUnion_of_isOpen hn hU hU_sub x.2))⟩).symm.trans
      (hseq_le (le_max_right _ k) (x := (t, x.1)) ⟨mem_univ t, hxk⟩)
  refine ⟨c, ⟨⟨⟨H, continuous_iff_continuousAt.mpr fun ⟨t₀, x₀⟩ ↦ ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩⟩
  · obtain ⟨k, hk⟩ := mem_interior_dyadicUnion_of_isOpen hn hU hU_sub x₀.2
    let W : Set (I × U) :=
      (univ : Set I) ×ˢ ((Subtype.val : U → _) ⁻¹' interior (dyadicUnion n U k))
    exact (((seq k).2.1.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)).continuousOn
        fun _ (hp : _ ∈ W) ↦ ⟨mem_univ _, interior_subset hp.2⟩).congr
        fun p (hp : p ∈ W) ↦ hH_eq k p.1 p.2 (interior_subset hp.2)).continuousAt
      ((isOpen_univ.prod (isOpen_interior.preimage continuous_subtype_val)).mem_nhds
        ⟨mem_univ t₀, hk⟩)
  · obtain ⟨k, hk⟩ := mem_interior_dyadicUnion_of_isOpen hn hU hU_sub x.2
    change H (0, x) = h x
    rw [hH_eq k 0 x (interior_subset hk), (seq k).2.2.1 x.1 (interior_subset hk)]; simp [h_amb, x.2]
  · obtain ⟨k, hk⟩ := mem_interior_dyadicUnion_of_isOpen hn hU hU_sub x.2
    exact (hH_eq k 1 x (interior_subset hk)).trans ((seq k).2.2.2 x.1 (interior_subset hk))

/-- **Open Euclidean nullhomotopy theorem**: for $n > 0$ and any open subset
$U \subseteq \mathbb{R}^n$, every continuous map $h : C(U, S^n)$ into the unit sphere
$S^n \subseteq \mathbb{R}^{n+1}$ is nullhomotopic. -/
theorem _root_.IsOpen.nullhomotopic_sphere {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (h : C(U, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) : h.Nullhomotopic := by
  let e := euclideanHomeomorphOpenUnitCube n
  let Qopen : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ i, y i ∈ Ioo (0 : ℝ) 1}
  have hQopen : IsOpen Qopen :=
    (show Qopen = ⋂ i : Fin n, (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) ⁻¹' Ioo (0 : ℝ) 1 by
      ext; simp [Qopen]) ▸ isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
  let U' : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' (e '' U)
  have hU'_sub : U' ⊆ Qopen := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hinv_mem (y : U') : e.symm ⟨y.1, hU'_sub y.2⟩ ∈ U := by
    obtain ⟨z, ⟨x, hxU, hxz⟩, hzy⟩ := y.2
    have hzeq : z = ⟨y.1, hU'_sub y.2⟩ := Subtype.ext hzy
    rw [← hzeq, ← hxz, e.symm_apply_apply]; exact hxU
  let eU : U ≃ₜ U' :=
    { toFun := fun x ↦ ⟨(e x.1).1, ⟨e x.1, ⟨x.1, x.2, rfl⟩, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm ⟨y.1, hU'_sub y.2⟩, hinv_mem y⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext <| by
        dsimp only; exact congr_arg Subtype.val (e.apply_symm_apply ⟨y.1, hU'_sub y.2⟩)
      continuous_toFun :=
        (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun y : U' ↦ hU'_sub y.2)).subtype_mk hinv_mem }
  obtain ⟨c, ⟨H'⟩⟩ := nullhomotopic_sphere_of_isOpen_subset_openUnitCube hn
    (hQopen.isOpenMap_subtype_val (e '' U) (e.isOpenMap U hU)) hU'_sub
    (h.comp ⟨eU.symm, eU.symm.continuous⟩)
  exact ⟨c, ⟨⟨⟨fun p ↦ H' (p.1, eU p.2),
      H'.continuous.comp (continuous_fst.prodMk (eU.continuous.comp continuous_snd))⟩,
    fun x ↦ by change H' (0, eU x) = h x; rw [H'.apply_zero]; simp,
    fun x ↦ H'.apply_one (eU x)⟩⟩⟩

/-- **Open-in-closed Euclidean nullhomotopy corollary**: for $n > 0$, any closed subset
$C \subseteq \mathbb{R}^n$, and any relatively open subset $D_1 \subseteq C$, every continuous map
$h : C(D_1, S^n)$ into the unit sphere $S^n \subseteq \mathbb{R}^{n+1}$ is nullhomotopic. -/
theorem open_in_closed_euclideanSpace_nullhomotopic_sphere {n : ℕ} (hn : 0 < n)
    {C D₁ : Set (EuclideanSpace ℝ (Fin n))} (hC : IsClosed C) (hD₁C : D₁ ⊆ C)
    (hD₁_open : IsOpen ((Subtype.val : C → EuclideanSpace ℝ (Fin n)) ⁻¹' D₁))
    (h : C(D₁, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) : h.Nullhomotopic := by
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hD₁_open
  have hD₁_eq : D₁ = C ∩ U := Subset.antisymm
    (fun x hx ↦ ⟨hD₁C hx, (hU_eq ▸ hx : (⟨x, hD₁C hx⟩ : C) ∈ (Subtype.val : C → _) ⁻¹' U)⟩)
    fun x ⟨hxC, hxU⟩ ↦ (hU_eq.symm ▸ hxU : (⟨x, hxC⟩ : C) ∈ (Subtype.val : C → _) ⁻¹' D₁)
  have hD₁U : D₁ ⊆ U := hD₁_eq ▸ inter_subset_right
  let s : Set U := (Subtype.val : U → _) ⁻¹' D₁
  have hs_closed : IsClosed s :=
    (show s = (Subtype.val : U → _) ⁻¹' C by ext x; simp [s, hD₁_eq]) ▸
      hC.preimage continuous_subtype_val
  have hdim : HasCoveringDimLT U (n + 1) :=
    hasCoveringDimLE_subtype U (hasCoveringDimLE_euclideanSpace n)
  obtain ⟨F, hF_cont, hF_eq⟩ := hdim.exists_continuous_sphere_extension hs_closed
    (f := fun x : s ↦ h ⟨x.1.1, x.2⟩) (h.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x ↦ x.2))
  obtain ⟨c, ⟨H⟩⟩ := hU_open.nullhomotopic_sphere hn ⟨F, hF_cont⟩
  exact ⟨c, ⟨⟨⟨fun p ↦ H (p.1, ⟨p.2.1, hD₁U p.2.2⟩), H.continuous.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk fun p ↦ hD₁U p.2.2))⟩,
    fun x ↦ by
      change H (0, ⟨x.1, hD₁U x.2⟩) = h x; rw [H.apply_zero]; exact hF_eq ⟨⟨x.1, hD₁U x.2⟩, x.2⟩,
    fun x ↦ H.apply_one ⟨x.1, hD₁U x.2⟩⟩⟩⟩

end OpenEuclideanNullhomotopy

section Witnesses

/-- Positive witness: the punctured plane $\mathbb{R}^2 \setminus \{0\}$ is nontrivial, and every
continuous map $\mathbb{R}^2 \setminus \{0\} \to S^2$ is nullhomotopic. -/
theorem nullhomotopic_sphere_punctured_plane :
    Nontrivial (({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∀ h : C(({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))),
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), h.Nullhomotopic := by
  refine ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩, ⟨EuclideanSpace.single 1 1, by simp⟩, fun h ↦ ?_⟩,
    fun h ↦ isClosed_singleton.isOpen_compl.nullhomotopic_sphere (by decide) h⟩
  simpa using congr_arg (fun v : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ↦ v.1 0) h

/-- Positive witness for `exists_finite_ball_cover_multiplicity_le` on the nontrivial compact
interval $[0, 1] \subseteq \mathbb{R}^1$. -/
theorem exists_finite_ball_cover_unitInterval_one :
    Nontrivial ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1}) ∧
      ∀ ε > 0, ∃ S : Finset (EuclideanSpace ℝ (Fin 1)),
        ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} ⊆
          ⋃ x ∈ S, Metric.ball x (ε / 4)) ∧
        (∀ x ∈ S, ∀ y ∈ Metric.ball x (ε / 4),
          ∃ d ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1}, dist y d < ε / 2) ∧
        ∀ T : Finset (EuclideanSpace ℝ (Fin 1)), T ⊆ S →
          latticeCoverMultiplicity 1 ≤ T.card →
          (⋂ x ∈ T, Metric.closedBall x (ε / 2)) = ∅ := by
  have hK_comp : IsCompact {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} :=
    (show {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} =
        euclideanBox 0 (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) by
      ext x; simp only [mem_ofPred_eq, mem_euclideanBox_iff, Fin.forall_fin_one]; rfl) ▸
      isCompact_euclideanBox _ _
  refine ⟨⟨⟨0, by simp⟩, ⟨EuclideanSpace.single 0 1, by simp⟩, fun h ↦ ?_⟩,
    fun _ hε ↦ exists_finite_ball_cover_multiplicity_le zero_lt_one hK_comp hε⟩
  simpa using congr_arg (fun v : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} ↦ v.1 0) h

/-- Sharpness witness: the nontrivial unit circle $S^1 \subseteq \mathbb{R}^2$ admits the
non-nullhomotopic identity map $S^1 \to S^1$. -/
theorem not_nullhomotopic_id_sphere_circle :
    Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ¬ (ContinuousMap.id (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).Nullhomotopic :=
  ⟨nontrivial_sphere_two, not_nullhomotopic_id_sphere 2⟩

/-- Sharpness witness for the codimension $n + 1$ in `IsOpen.nullhomotopic_sphere`: the open
punctured plane $\mathbb{R}^2 \setminus \{0\}$ admits a continuous map into $S^1 \subseteq
\mathbb{R}^2$ (radial normalization) that is not nullhomotopic. -/
theorem not_nullhomotopic_radial_punctured_plane_to_circle :
    ∃ h : C(({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))),
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1), ¬ h.Nullhomotopic := by
  let h : C(({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))),
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun x ↦ ⟨‖x.1‖⁻¹ • x.1, mem_sphere_zero_iff_norm.mpr (norm_inv_norm_smul x.2)⟩,
      ((continuous_subtype_val.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr x.2).smul
        continuous_subtype_val).subtype_mk _⟩
  refine ⟨h, fun ⟨c, ⟨H⟩⟩ ↦ not_nullhomotopic_id_sphere 2 ⟨c, ⟨⟨⟨fun p ↦
      H (p.1, ⟨p.2.1, fun h0 ↦ by
        have hn := norm_eq_of_mem_sphere p.2
        rw [(h0 : p.2.1 = 0), norm_zero] at hn; norm_num at hn⟩),
    H.continuous.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))⟩, fun x ↦ by
        change H (0, ⟨x.1, _⟩) = x; rw [H.apply_zero]
        exact Subtype.ext (by simp [h, norm_eq_of_mem_sphere x]), fun _ ↦ H.apply_one _⟩⟩⟩⟩

end Witnesses
