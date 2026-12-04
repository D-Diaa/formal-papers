module

public import PaperLib.Combinatorics.LatticePolytope.AffineNormalizedVolume

import PaperLib.NumberTheory.GeometryOfNumbers.OrthantSimplexDensity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Ehrhart Asymptotics and Abelian Series Limits of Rational Polytopes

This module establishes, under standard Lean axioms, strict volume positivity, the Ehrhart--McMullen
lattice-point density limit along multiples of the affine index, and the Abelian generating-series
limit as $z \to 1^-$ for rational convex polytopes $P \subseteq \mathbb{R}^\iota$ over a finite
coordinate type $\iota$, following E. Ehrhart (1962), *C. R. Acad. Sci. Paris* 254, 616--618;
P. McMullen (1978), *Arch. Math.* 31, 509--516; M. Beck and S. Robins (2015), *Computing the
Continuous Discretely*, 2nd ed., Springer, Chapters 3 and 5; and W. Bruns and J. Gubeladze (2009),
*Polytopes, Rings, and K-Theory*, Springer, Section 6.C.

## Main declarations

- `LatticePolytope.summable_ehrCount_mul_pow_of_isBounded`: summability of the Ehrhart series
  $\sum_{t \ge 0} \mathrm{ehr}_P(t)\, z^t$ for bounded $P \subseteq \mathbb{R}^\iota$ and $|z| < 1$.
- `LatticePolytope.IsNonemptyRationalPolytope.relVolume_pos`,
  `LatticePolytope.IsNonemptyRationalPolytope.relNormalizedVolume_pos`: strict positivity of
  intrinsic relative volume and normalized volume for every rational polytope.
- `LatticePolytope.IsNonemptyRationalPolytope.tendsto_ehrCount_mul_affineIndex_div_pow`: the
  Ehrhart--McMullen lattice-point density limit
  $\mathrm{ehr}_P(ms) / (ms)^d \to \mathrm{relVolume}(P)$ along multiples of
  $m = \mathrm{affineIndex}(P)$.
- `LatticePolytope.IsNonemptyRationalPolytope.tendsto_one_sub_pow_mul_tsum_ehrCount`,
  `IsNonemptyRationalPolytope.tendsto_one_sub_pow_mul_tsum_ehrCount_of_affineSpan_int`:
  the Abelian generating-series limit
  $(1 - z)^{d + 1} \sum_{t \ge 0} \mathrm{ehr}_P(t)\, z^t \to
  \mathrm{relNormalizedVolume}(P) / \mathrm{affineIndex}(P)$ as $z \to 1^-$.
- `LatticePolytope.tendsto_one_sub_pow_mul_tsum_ehrCount_stdSimplex`,
  `LatticePolytope.stdSimplex_fin_three_witness`,
  `LatticePolytope.tendsto_one_sub_pow_mul_tsum_ehrCount_halfShiftSegment`,
  `LatticePolytope.halfShiftSegment_limit_ne_relNormalizedVolume`: concrete asymptotic evaluations
  on $\Delta_\iota$, $\Delta_{\mathrm{Fin}\, 3}$, and $\{1/2\} \times [0, 1] \subseteq \mathbb{R}^2$
  demonstrating sharpness of the denominator `affineIndex P`.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped Pointwise ENNReal

namespace LatticePolytope

/-! ### 1. Ehrhart--McMullen lattice-point density and Abelian power-series limit -/

section Asymptotics

private lemma closure_range_basis_eq_int_repr {κ E : Type*} [Finite κ] [AddCommGroup E]
    [Module ℝ E] (b : Module.Basis κ ℝ E) :
    (AddSubgroup.closure (Set.range b) : Set E) =
      {w : E | ∀ i : κ, ∃ k : ℤ, b.repr w i = (k : ℝ)} := by
  classical
  have := Fintype.ofFinite κ
  let H : AddSubgroup E :=
    { carrier := {w : E | ∀ i : κ, ∃ k : ℤ, b.repr w i = (k : ℝ)}
      zero_mem' := fun _ ↦ ⟨0, by simp⟩
      add_mem' := fun {x y} hx hy i ↦
        let ⟨kx, hkx⟩ := hx i; let ⟨ky, hky⟩ := hy i; ⟨kx + ky, by simp [hkx, hky]⟩
      neg_mem' := fun {x} hx i ↦ let ⟨kx, hkx⟩ := hx i; ⟨-kx, by simp [hkx]⟩ }
  ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have hle : AddSubgroup.closure (Set.range b) ≤ H := (AddSubgroup.closure_le (K := H)).mpr <| by
      rintro _ ⟨j, rfl⟩ i
      by_cases hij : j = i
      · subst hij; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hij]⟩
    exact hle hw
  · choose k hk using hw
    have hw_eq : w = ∑ i : κ, k i • b i := by
      conv_lhs => rw [← b.sum_repr w]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hk i, ← Int.cast_smul_eq_zsmul ℝ]
    exact hw_eq ▸ sum_mem fun i _ ↦
      zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) (k i)

private lemma map_equiv_addHaar_eq_volume {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (Fin d → ℝ)) :
    Measure.map e.toContinuousLinearEquiv ((Pi.basisFun ℝ (Fin d)).map e.symm).addHaar =
      volume := by
  let eL : E ≃L[ℝ] (Fin d → ℝ) := e.toContinuousLinearEquiv
  let b : Module.Basis (Fin d) ℝ E := (Pi.basisFun ℝ (Fin d)).map e.symm
  have hbasis : b.map eL.toLinearEquiv = Pi.basisFun ℝ (Fin d) := by ext k; simp [b, eL]
  change Measure.map eL b.addHaar = volume
  rw [Module.Basis.map_addHaar b eL, hbasis, Module.Basis.addHaar_def,
    Module.Basis.parallelepiped_basisFun, MeasureTheory.addHaarMeasure_eq_volume_pi]

/-- For every bounded subset $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) and every $z \in
\mathbb{R}$ with $|z| < 1$, the Ehrhart power series $\sum_{t \ge 0} \mathrm{ehr}_P(t)\, z^t$ is
summable. -/
theorem summable_ehrCount_mul_pow_of_isBounded {ι : Type*} [Finite ι] {P : Set (ι → ℝ)}
    (hP : Bornology.IsBounded P) {z : ℝ} (hz : |z| < 1) :
    Summable fun t : ℕ ↦ (ehrCount P t : ℝ) * z ^ t := by
  classical
  have := Fintype.ofFinite ι
  by_cases hz0 : z = 0
  · subst hz0; refine summable_of_ne_finset_zero (s := {0}) fun t ht ↦ ?_
    rw [Finset.mem_singleton] at ht; simp [zero_pow ht]
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)).mp hP
  let M : ℕ := ⌈max R 0⌉₊ + 1
  have hcard : ∀ t : ℕ, ehrCount P t ≤ (2 * M * t + 1) ^ Fintype.card ι := fun t ↦ by
    rw [ehrCount_def]
    let B : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(M * t : ℤ)) (M * t : ℤ)
    have hsub : latticeSet P t ⊆ (B : Set (ι → ℤ)) := by
      rintro w ⟨x, hx, htx⟩
      rw [Finset.mem_coe, Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
      have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
      have hwi : |(w i : ℝ)| ≤ ((M * t : ℕ) : ℝ) := by
        rw [show (w i : ℝ) = (t : ℝ) * x i from (congrFun htx i).symm, abs_mul, Nat.abs_cast,
          Nat.cast_mul, mul_comm (M : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg t)
        exact (((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm x i)).trans
          (hxR.trans (le_max_left R 0))).trans ((Nat.le_ceil _).trans (by simp [M]))
      have habs := abs_le.mp hwi
      exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
    calc
      Set.ncard (latticeSet P t) ≤ Set.ncard (B : Set (ι → ℤ)) :=
        Set.ncard_le_ncard hsub B.finite_toSet
      _ = #B := Set.ncard_coe_finset B
      _ = (2 * M * t + 1) ^ Fintype.card ι := by
        dsimp only [B]
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
        congr 1
        have hIcc : (M * t : ℤ) + 1 - -(M * t : ℤ) = ((2 * M * t + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [hIcc, Int.toNat_natCast]
  have hgeom : Summable fun n : ℕ ↦ (n : ℝ) ^ Fintype.card ι * |z| ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one (Fintype.card ι)
      (by simpa [Real.norm_eq_abs] using hz)
  have hshift : Summable fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) ^ Fintype.card ι * |z| ^ t := by
    refine (((summable_nat_add_iff 1).mpr hgeom).mul_left |z|⁻¹).congr fun t ↦ ?_
    have hz_ne : |z| ≠ 0 := abs_ne_zero.mpr hz0; rw [pow_succ]; field_simp [hz_ne]
  refine Summable.of_norm_bounded (hshift.mul_left (((2 * M + 1 : ℕ) : ℝ) ^ Fintype.card ι))
    fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow, ← mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg z) t)
  exact_mod_cast (hcard t).trans (Nat.pow_le_pow_left (by nlinarith) _)

private lemma exists_closedBall_in_coordBody {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsNonemptyRationalPolytope P) {d : ℕ} (b : Module.Basis (Fin d) ℝ (vectorSpan ℝ P))
    (hb : (AddSubgroup.closure (Set.range b) : Set (vectorSpan ℝ P)) =
      {v : vectorSpan ℝ P | v.1 ∈ Set.range intCast})
    {x_base : ι → ℝ} (hx_base : x_base ∈ affineSpan ℝ P) :
    let K : Set (Fin d → ℝ) := {u : Fin d → ℝ | x_base + (b.equivFun.symm u).1 ∈ P}
    IsCompact K ∧ Convex ℝ K ∧ volume.real K = relVolume P ∧
      ∃ (u₀ : Fin d → ℝ) (r : ℝ), 0 < r ∧ Metric.closedBall u₀ r ⊆ K := by
  intro K
  have : FiniteDimensional ℝ (vectorSpan ℝ P) := b.finiteDimensional_of_finite
  let eL : vectorSpan ℝ P ≃L[ℝ] (Fin d → ℝ) := b.equivFun.toContinuousLinearEquiv
  have hclosed : IsClosed K := hP.isCompact.isClosed.preimage
    (continuous_const.add (continuous_subtype_val.comp eL.symm.continuous))
  have hbdd : Bornology.IsBounded K := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)).mp hP.isBounded
    refine (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mpr
      ⟨‖(eL : vectorSpan ℝ P →L[ℝ] (Fin d → ℝ))‖ * (max R 0 + ‖x_base‖), fun u hu ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hxP : ‖x_base + (b.equivFun.symm u).1‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hu
    have hv_norm : ‖b.equivFun.symm u‖ ≤ max R 0 + ‖x_base‖ := by
      change ‖(b.equivFun.symm u).1‖ ≤ _
      calc
        ‖(b.equivFun.symm u).1‖ = ‖(x_base + (b.equivFun.symm u).1) - x_base‖ := by
          rw [add_sub_cancel_left]
        _ ≤ ‖x_base + (b.equivFun.symm u).1‖ + ‖x_base‖ := norm_sub_le _ _
        _ ≤ max R 0 + ‖x_base‖ := add_le_add (hxP.trans (le_max_left R 0)) le_rfl
    have heL_apply : eL (b.equivFun.symm u) = u := b.equivFun.apply_symm_apply u
    exact (heL_apply ▸ eL.toContinuousLinearMap.le_opNorm (b.equivFun.symm u)).trans
      (mul_le_mul_of_nonneg_left hv_norm (ContinuousLinearMap.opNorm_nonneg _))
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hK_convex : Convex ℝ K := fun u₁ hu₁ u₂ hu₂ a₁ a₂ ha₁ ha₂ ha ↦ by
    change x_base + (b.equivFun.symm (a₁ • u₁ + a₂ • u₂)).1 ∈ P
    rw [show x_base + (b.equivFun.symm (a₁ • u₁ + a₂ • u₂)).1 =
      a₁ • (x_base + (b.equivFun.symm u₁).1) + a₂ • (x_base + (b.equivFun.symm u₂).1) by
      rw [map_add, map_smul, map_smul, AddSubmonoid.coe_add, SetLike.val_smul, SetLike.val_smul,
        smul_add, smul_add, add_add_add_comm, ← add_smul, ha, one_smul]]
    exact hP.convex hu₁ hu₂ ha₁ ha₂ ha
  have hvol_eq : volume.real K = relVolume P := by
    rw [relVolume_eq_of_mem_affineSpan hx_base b hb]
    have hb_eq : (Pi.basisFun ℝ (Fin d)).map b.equivFun.symm = b := by ext k; simp
    have hvol := map_equiv_addHaar_eq_volume b.equivFun
    rw [hb_eq] at hvol
    have hpre : {v : vectorSpan ℝ P | x_base + v.1 ∈ P} = eL ⁻¹' K := by
      ext v
      change x_base + v.1 ∈ P ↔ x_base + (b.equivFun.symm (b.equivFun v)).1 ∈ P
      rw [b.equivFun.symm_apply_apply]
    rw [Measure.real, Measure.real, hpre, ← Measure.map_apply eL.continuous.measurable
      hK_compact.isClosed.measurableSet]
    dsimp only [eL]
    rw [hvol]
  refine ⟨hK_compact, hK_convex, hvol_eq, ?_⟩
  by_cases hd : d = 0
  · subst hd
    obtain ⟨p₀, hp₀⟩ := hP.nonempty
    have hv0 : ∀ v : vectorSpan ℝ P, v = 0 := fun v ↦
      b.equivFun.injective (Subsingleton.elim _ _)
    have hx_eq : x_base = p₀ := by
      have hsub : p₀ - x_base = 0 := congrArg Subtype.val (hv0 ⟨p₀ - x_base,
        vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
          (subset_affineSpan ℝ P hp₀) hx_base⟩)
      exact (sub_eq_zero.mp hsub).symm
    refine ⟨0, 1, zero_lt_one, fun u _ ↦ ?_⟩
    change x_base + (b.equivFun.symm u).1 ∈ P
    rw [hx_eq, hv0 (b.equivFun.symm u), ZeroMemClass.coe_zero, add_zero]
    exact hp₀
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    obtain ⟨p₀, hp₀⟩ := hP.nonempty
    let T : Set (Fin d → ℝ) := {w : Fin d → ℝ | p₀ + (b.equivFun.symm w).1 ∈ P}
    have hspanT : Submodule.span ℝ T = ⊤ := by
      rw [eq_top_iff]; intro u _
      have hv_mem : (b.equivFun.symm u).1 ∈ Submodule.span ℝ ((· -ᵥ p₀) '' P) :=
        vectorSpan_eq_span_vsub_set_right ℝ hp₀ ▸ (b.equivFun.symm u).2
      have hsub : Submodule.span ℝ ((· -ᵥ p₀) '' P) ≤
          Submodule.map (vectorSpan ℝ P).subtype
            (Submodule.map b.equivFun.symm.toLinearMap (Submodule.span ℝ T)) := by
        rw [Submodule.span_le]; rintro _ ⟨y, hy, rfl⟩
        let vy : vectorSpan ℝ P := ⟨y - p₀, vsub_mem_vectorSpan ℝ hy hp₀⟩
        have hT : b.equivFun vy ∈ T := by
          change p₀ + (b.equivFun.symm (b.equivFun vy)).1 ∈ P
          simpa [vy, add_sub_cancel] using hy
        exact ⟨vy, ⟨b.equivFun vy, Submodule.subset_span hT, b.equivFun.symm_apply_apply vy⟩, rfl⟩
      obtain ⟨v', ⟨u', hu', hv'⟩, hval⟩ := hsub hv_mem
      exact b.equivFun.symm.injective (hv'.trans (Subtype.ext hval)) ▸ hu'
    have hfinT : d ≤ Module.finrank ℝ (Submodule.span ℝ T) := by
      rw [hspanT, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    obtain ⟨w, hw_li, hw_mem⟩ := Submodule.le_finrank_span_iff_exists_linearIndependent.mp hfinT
    let bW : Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
      basisOfLinearIndependentOfCardEqFinrank hw_li
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    let u_p₀ : Fin d → ℝ := b.equivFun ⟨p₀ - x_base,
      vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan (subset_affineSpan ℝ P hp₀) hx_base⟩
    have hu_p₀_mem : u_p₀ ∈ K := by
      change x_base + (b.equivFun.symm u_p₀).1 ∈ P; simpa [u_p₀, add_sub_cancel] using hp₀
    have hwk_K : ∀ k : Fin d, u_p₀ + w k ∈ K := fun k ↦ by
      change x_base + (b.equivFun.symm (u_p₀ + w k)).1 ∈ P
      have hp : (b.equivFun.symm u_p₀).1 = p₀ - x_base := by simp [u_p₀]
      rw [map_add, AddSubmonoid.coe_add, hp, ← add_assoc, add_sub_cancel]; exact hw_mem k
    let hHomeo : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
      bW.equivFunL.symm.toHomeomorph.trans (Homeomorph.addLeft u_p₀)
    let box : Set (Fin d → ℝ) := {c : Fin d → ℝ | ∀ k, 0 < c k ∧ c k < 1 / ((d : ℝ) + 1)}
    have hbox_open : IsOpen box := by
      rw [show box = Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo 0 (1 / ((d : ℝ) + 1)) by
        ext; simp [box]]
      exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    let c₀ : Fin d → ℝ := fun _ ↦ 1 / (2 * ((d : ℝ) + 1))
    have hc₀ : c₀ ∈ box := fun _ ↦ ⟨by positivity, by
      dsimp only [c₀]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith⟩
    have himg_sub : hHomeo '' box ⊆ K := by
      rintro _ ⟨c, hc, rfl⟩
      have hc_sum : ∑ k : Fin d, c k ≤ 1 :=
        (Finset.sum_le_sum fun k _ ↦ (hc k).2.le).trans
          (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one_div]; exact (div_le_one (by positivity)).mpr (by linarith))
      have hcomb : hHomeo c = (1 - ∑ k : Fin d, c k) • u_p₀ + ∑ k : Fin d, c k • (u_p₀ + w k) := by
        have hbW : bW.equivFunL.symm c = ∑ k : Fin d, c k • w k := by
          change bW.equivFun.symm c = _
          rw [bW.equivFun_symm_apply]
          simp [bW]
        change u_p₀ + bW.equivFunL.symm c = _; rw [hbW]; funext j
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, ← Finset.sum_mul, sub_mul, one_mul]; ring
      rw [hcomb]
      let wt : Option (Fin d) → ℝ := Option.elim' (1 - ∑ k : Fin d, c k) c
      let pt : Option (Fin d) → (Fin d → ℝ) := Option.elim' u_p₀ (fun k ↦ u_p₀ + w k)
      simpa [wt, pt, Fintype.sum_option] using hK_convex.sum_mem (t := Finset.univ) (w := wt)
        (z := pt) (fun o _ ↦ Option.casesOn o (sub_nonneg.mpr hc_sum) fun k ↦ (hc k).1.le)
        (by simp [wt, Fintype.sum_option]) (fun o _ ↦ Option.casesOn o hu_p₀_mem hwk_K)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hHomeo.isOpenMap box hbox_open)
      (hHomeo c₀) ⟨c₀, hc₀, rfl⟩
    exact ⟨hHomeo c₀, ε / 2, half_pos hε,
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans (hball.trans himg_sub)⟩

/-- Every rational polytope $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) has strictly positive
intrinsic relative volume: `0 < relVolume P`. -/
theorem IsNonemptyRationalPolytope.relVolume_pos {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsNonemptyRationalPolytope P) : 0 < relVolume P := by
  obtain ⟨x₀, hx₀⟩ := hP.nonempty
  obtain ⟨b, hb⟩ := hasIntLatticeBasis_iff.mp hP.hasIntLatticeBasis
  obtain ⟨hK_comp, _, hvol_eq, u₀, r, hr, hball⟩ :=
    exists_closedBall_in_coordBody hP b hb (subset_affineSpan ℝ P hx₀)
  rw [← hvol_eq]
  let cube : Set (Fin (affineDim P) → ℝ) :=
    Set.pi Set.univ fun k ↦ Set.Icc (u₀ k - r) (u₀ k + r)
  have hcube_sub : cube ⊆ Metric.closedBall u₀ r := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
    intro k; have hk := hu k (Set.mem_univ k)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hcube_vol : volume.real cube = (2 * r) ^ affineDim P := by
    rw [Measure.real, volume_pi_pi]
    have hterm : ∀ k : Fin (affineDim P),
        volume (Set.Icc (u₀ k - r) (u₀ k + r)) = ENNReal.ofReal (2 * r) := fun k ↦ by
      rw [Real.volume_Icc]; ring_nf
    simp_rw [hterm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  exact (show (0 : ℝ) < (2 * r) ^ affineDim P by positivity).trans_le
    (hcube_vol ▸ measureReal_mono (hcube_sub.trans hball) hK_comp.isBounded.measure_lt_top.ne)

/-- Every rational polytope $P \subseteq \mathbb{R}^\iota$ ($\iota$ finite) has strictly positive
normalized volume: `0 < relNormalizedVolume P`. -/
theorem IsNonemptyRationalPolytope.relNormalizedVolume_pos {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    (hP : IsNonemptyRationalPolytope P) : 0 < relNormalizedVolume P := by
  rw [relNormalizedVolume_def]
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hP.relVolume_pos

private lemma volume_real_translate_smul {d : ℕ} (a : Fin d → ℝ) {c : ℝ} (hc : 0 < c)
    (K : Set (Fin d → ℝ)) :
    volume.real ((a + ·) ⁻¹' (c • K)) = c ^ d * volume.real K := by
  rw [Measure.real, Measure.real, measure_preimage_add volume a (c • K),
    Measure.addHaar_smul volume c K, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    abs_of_pos (pow_pos hc d), ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc.le d)]

private lemma tendsto_ncard_int_smul_div_pow {d : ℕ} {K : Set (Fin d → ℝ)} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) {u₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall u₀ r ⊆ K) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun s : ℕ ↦
      (Set.ncard {w : Fin d → ℤ | (fun k ↦ (w k : ℝ)) ∈ ((m * s : ℕ) : ℝ) • K} : ℝ) /
        (((m * s : ℕ) : ℝ) ^ d))
      atTop (𝓝 (volume.real K)) := by
  let unitCube (w : Fin d → ℤ) : Set (Fin d → ℝ) :=
    Set.pi Set.univ fun k ↦ Set.Ico (w k : ℝ) ((w k : ℝ) + 1)
  have hcube_meas : ∀ w, MeasurableSet (unitCube w) := fun _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hcube_vol : ∀ w, volume (unitCube w) = 1 := fun w ↦ by
    rw [volume_pi_pi]
    have h1 : ∀ k : Fin d, volume (Set.Ico (w k : ℝ) ((w k : ℝ) + 1)) = 1 := fun k ↦ by
      rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one]
    simp [h1]
  have hcube_disj : (Set.univ : Set (Fin d → ℤ)).PairwiseDisjoint unitCube := by
    intro w₁ _ w₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂; apply hne; ext k
    exact (Int.floor_eq_iff.mpr (hy₁ k (Set.mem_univ k))).symm.trans
      (Int.floor_eq_iff.mpr (hy₂ k (Set.mem_univ k)))
  have hfin_int : ∀ T : ℝ, {w : Fin d → ℤ | (fun k ↦ (w k : ℝ)) ∈ T • K}.Finite := fun T ↦ by
    obtain ⟨R, hR⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mp (hK_comp.smul T).isBounded
    let M : ℤ := ⌈max R 0⌉ + 1
    refine (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-M) M).finite_toSet.subset fun w hw ↦ ?_
    rw [Finset.mem_coe, Fintype.mem_piFinset]; intro k; rw [Finset.mem_Icc]
    have hwR : ‖fun j : Fin d ↦ (w j : ℝ)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hw
    have hwk : |(w k : ℝ)| ≤ (M : ℝ) :=
      (((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (fun j : Fin d ↦ (w j : ℝ)) k)).trans
        (hwR.trans (le_max_left R 0))).trans ((Int.le_ceil _).trans (by simp [M]))
    exact ⟨by exact_mod_cast (abs_le.mp hwk).1, by exact_mod_cast (abs_le.mp hwk).2⟩
  have hB_vol : ∀ T : ℝ, (Set.ncard {w : Fin d → ℤ | (fun k ↦ (w k : ℝ)) ∈ T • K} : ℝ) =
      volume.real (⋃ w ∈ (hfin_int T).toFinset, unitCube w) := fun T ↦ by
    rw [Measure.real, measure_biUnion_finset (hcube_disj.subset (Set.subset_univ _))
      (fun w _ ↦ hcube_meas w)]
    simp only [hcube_vol, Finset.sum_const, nsmul_one, ENNReal.toReal_natCast]
    congr 1
    rw [← Set.ncard_coe_finset (hfin_int T).toFinset, Set.Finite.coe_toFinset]
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hinv_tendsto : Tendsto (fun s : ℕ ↦ 1 / (((m * s : ℕ) : ℝ) * r)) atTop (𝓝 0) := by
    have h1 := Tendsto.const_mul_atTop (mul_pos hm_real hr) tendsto_natCast_atTop_atTop
    exact ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1).congr fun s ↦ by push_cast; ring
  have hlow_lim :
      Tendsto (fun s : ℕ ↦ (1 - 1 / (((m * s : ℕ) : ℝ) * r)) ^ d * volume.real K)
        atTop (𝓝 (volume.real K)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_tendsto).pow d).mul
      (tendsto_const_nhds (x := volume.real K))
  have hhigh_lim :
      Tendsto (fun s : ℕ ↦ (1 + 1 / (((m * s : ℕ) : ℝ) * r)) ^ d * volume.real K)
        atTop (𝓝 (volume.real K)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hinv_tendsto).pow d).mul
      (tendsto_const_nhds (x := volume.real K))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (⌊1 / ((m : ℝ) * r)⌋₊ + 1)] with s hs
    set T : ℝ := ((m * s : ℕ) : ℝ)
    have hTr_gt : 1 < T * r := by
      have hs_gt : 1 / ((m : ℝ) * r) < (s : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hs)
      have hmul := (div_lt_iff₀ (mul_pos hm_real hr)).mp hs_gt
      have hT : T = (m : ℝ) * (s : ℝ) := by simp [T]
      nlinarith
    have hT_pos : 0 < T := pos_of_mul_pos_left (zero_lt_one.trans hTr_gt) hr.le
    let δ : ℝ := 1 / (T * r)
    have hδ_pos : 0 < δ := one_div_pos.mpr (zero_lt_one.trans hTr_gt)
    have hδ_lt : δ < 1 := (div_lt_one (zero_lt_one.trans hTr_gt)).mpr hTr_gt
    let B := (hfin_int T).toFinset
    let S_in : Set (Fin d → ℝ) := (-(T * δ) • u₀ + ·) ⁻¹' ((T * (1 - δ)) • K)
    have hsub_in : S_in ⊆ ⋃ w ∈ B, unitCube w := by
      rintro y ⟨q, hqK, hq_eq⟩
      let w : Fin d → ℤ := fun k ↦ ⌊y k⌋
      refine Set.mem_iUnion₂.mpr ⟨w, ?_, fun k _ ↦ ⟨Int.floor_le (y k), Int.lt_floor_add_one (y k)⟩⟩
      simp only [B, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      let xw : Fin d → ℝ := T⁻¹ • fun k ↦ (w k : ℝ)
      let x' : Fin d → ℝ := T⁻¹ • y
      have hx'_eq : x' = (1 - δ) • q + δ • u₀ := funext fun k ↦ by
        have hk := congrFun hq_eq k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
        simp only [x', Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        field_simp [hT_pos.ne']; linarith
      let p' : Fin d → ℝ := u₀ + δ⁻¹ • (xw - x')
      have hp'K : p' ∈ K := hball <| by
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]; intro k
        have hdiff : |(w k : ℝ) - y k| ≤ 1 :=
          abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (y k)], by linarith [Int.floor_le (y k)]⟩
        simp only [p', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, add_sub_cancel_left,
          Real.norm_eq_abs, smul_eq_mul, xw, x']
        rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hδ_pos),
          abs_of_pos (inv_pos.mpr hT_pos), ← mul_assoc,
          show δ⁻¹ * T⁻¹ = r by simp only [δ]; field_simp [hT_pos.ne', hr.ne']]
        nlinarith
      have hxw_comb : xw = (1 - δ) • q + δ • p' := funext fun k ↦ by
        have hxk := congrFun hx'_eq k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxk
        simp only [p', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [hδ_pos.ne']; linarith
      exact ⟨xw, hxw_comb ▸ hK_conv hqK hp'K (by linarith) hδ_pos.le (by ring),
        smul_inv_smul₀ hT_pos.ne' _⟩
    have hfin_meas : volume (⋃ w ∈ B, unitCube w) ≠ ⊤ := by
      rw [measure_biUnion_finset (hcube_disj.subset (Set.subset_univ _)) (fun w _ ↦ hcube_meas w)]
      simp [hcube_vol]
    have hvol_le := measureReal_mono hsub_in hfin_meas
    rw [volume_real_translate_smul _ (mul_pos hT_pos (by linarith)) K, ← hB_vol T,
      mul_pow] at hvol_le
    exact (le_div_iff₀ (pow_pos hT_pos d)).mpr (by linarith)
  · filter_upwards [eventually_ge_atTop 1] with s hs
    set T : ℝ := ((m * s : ℕ) : ℝ)
    have hT_pos : 0 < T := Nat.cast_pos.mpr (Nat.mul_pos hm hs)
    let δ : ℝ := 1 / (T * r)
    have hδ_pos : 0 < δ := by positivity
    let B := (hfin_int T).toFinset
    let S_out : Set (Fin d → ℝ) := ((T * δ) • u₀ + ·) ⁻¹' ((T * (1 + δ)) • K)
    have hsub_out : (⋃ w ∈ B, unitCube w) ⊆ S_out := by
      intro y hy
      obtain ⟨w, hwB, hwy⟩ := Set.mem_iUnion₂.mp hy
      simp only [B, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hwB
      rcases hwB with ⟨x, hxK, hTx⟩
      let x' : Fin d → ℝ := T⁻¹ • y
      let p : Fin d → ℝ := u₀ + δ⁻¹ • (x' - x)
      have hpK : p ∈ K := hball <| by
        rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]; intro k
        have hk := hwy k (Set.mem_univ k)
        have hwk : T * x k = (w k : ℝ) := congrFun hTx k
        have hdiff : |x' k - x k| ≤ T⁻¹ := by
          rw [show x' k - x k = T⁻¹ * (y k - (w k : ℝ)) by
            simp only [x', Pi.smul_apply, smul_eq_mul, ← hwk]; field_simp [hT_pos.ne'],
            abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
          have hyw : |y k - (w k : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
          nlinarith [inv_pos.mpr hT_pos]
        simp only [p, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, add_sub_cancel_left,
          Real.norm_eq_abs, smul_eq_mul]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hδ_pos)]
        exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq
          (by simp only [δ]; field_simp [hT_pos.ne', hr.ne'])
      have h1d : (1 : ℝ) + δ ≠ 0 := by positivity
      let a₁ : ℝ := (1 + δ)⁻¹; let a₂ : ℝ := δ * (1 + δ)⁻¹
      have hqK : a₁ • x + a₂ • p ∈ K :=
        hK_conv hxK hpK (by positivity) (by positivity)
          (by dsimp only [a₁, a₂]; field_simp [h1d])
      refine ⟨a₁ • x + a₂ • p, hqK, funext fun k ↦ ?_⟩
      simp only [a₁, a₂, p, x', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hT_pos.ne', hδ_pos.ne', h1d]
      ring
    have hS_out_lt_top : volume S_out ≠ ⊤ := by
      dsimp only [S_out]; rw [measure_preimage_add volume _ _, Measure.addHaar_smul volume]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_comp.isBounded.measure_lt_top.ne
    have hvol_le := measureReal_mono hsub_out hS_out_lt_top
    rw [volume_real_translate_smul _ (mul_pos hT_pos (by positivity)) K, ← hB_vol T,
      mul_pow] at hvol_le
    exact (div_le_iff₀ (pow_pos hT_pos d)).mpr (by linarith)

/-- Ehrhart--McMullen lattice-point density theorem: for every rational polytope
$P \subseteq \mathbb{R}^\iota$ ($\iota$ finite), the lattice-point density along multiples of
`affineIndex P` converges to `relVolume P`. -/
theorem IsNonemptyRationalPolytope.tendsto_ehrCount_mul_affineIndex_div_pow {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hP : IsNonemptyRationalPolytope P) :
    Tendsto
      (fun s : ℕ ↦ (ehrCount P (affineIndex P * s) : ℝ) /
        (((affineIndex P * s : ℕ) : ℝ) ^ affineDim P))
      atTop (𝓝 (relVolume P)) := by
  set m := affineIndex P; set d := affineDim P
  have hm_pos : 0 < m := hP.affineIndex_pos
  rcases hP.smul_affineIndex_affineSpan_inter_intCast_nonempty with ⟨_, ⟨x_m, hx_m, hmx⟩, z₀, hz₀⟩
  have hxm_eq : (m : ℝ) • x_m = intCast z₀ := hmx.trans hz₀.symm
  obtain ⟨b, hb⟩ := hasIntLatticeBasis_iff.mp hP.hasIntLatticeBasis
  obtain ⟨hK_comp, hK_conv, hvol_eq, u₀, r, hr, hball⟩ :=
    exists_closedBall_in_coordBody hP b hb hx_m
  let K : Set (Fin d → ℝ) := {u : Fin d → ℝ | x_m + (b.equivFun.symm u).1 ∈ P}
  have hlim := tendsto_ncard_int_smul_div_pow hK_comp hK_conv hr hball hm_pos
  rw [hvol_eq] at hlim
  refine hlim.congr fun s ↦ ?_
  congr 1; congr 1; rw [ehrCount_def]
  set t : ℕ := m * s
  have hsz₀ : intCast ((s : ℤ) • z₀) = (t : ℝ) • x_m := by
    rw [show intCast ((s : ℤ) • z₀) = (s : ℝ) • intCast z₀ by funext i; simp, ← hxm_eq, smul_smul]
    congr 1; simp [t, mul_comm]
  have hb_int : ∀ v : vectorSpan ℝ P,
      v.1 ∈ Set.range intCast ↔ ∀ k : Fin d, ∃ n : ℤ, b.equivFun v k = (n : ℝ) := fun v ↦
    Set.ext_iff.mp (hb.symm.trans (closure_range_basis_eq_int_repr b)) v
  have hdir_z : ∀ z ∈ latticeSet P t, intCast (z - (s : ℤ) • z₀) ∈ vectorSpan ℝ P := by
    rintro z ⟨y, hyP, hty⟩
    rw [show intCast (z - (s : ℤ) • z₀) = (t : ℝ) • (y - x_m) by
      rw [show intCast (z - (s : ℤ) • z₀) = intCast z - intCast ((s : ℤ) • z₀) by funext i; simp,
        hsz₀, smul_sub, show intCast z = (t : ℝ) • y from hty.symm]]
    exact (vectorSpan ℝ P).smul_mem (t : ℝ)
      (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan (subset_affineSpan ℝ P hyP) hx_m)
  let f : ∀ z ∈ latticeSet P t, Fin d → ℤ :=
    fun z hz k ↦ ⌊b.equivFun ⟨intCast (z - (s : ℤ) • z₀), hdir_z z hz⟩ k⌋
  have hf_cast : ∀ (z) (hz : z ∈ latticeSet P t),
      (fun k : Fin d ↦ (f z hz k : ℝ)) =
        b.equivFun ⟨intCast (z - (s : ℤ) • z₀), hdir_z z hz⟩ := fun z hz ↦ by
    funext k
    obtain ⟨n, hn⟩ := (hb_int ⟨intCast (z - (s : ℤ) • z₀), hdir_z z hz⟩).mp ⟨_, rfl⟩ k
    dsimp only [f]
    rw [hn, Int.floor_intCast]
  symm
  refine Set.ncard_congr f (fun z hz ↦ ?_) (fun z₁ z₂ hz₁ hz₂ heq ↦ ?_) (fun w hw ↦ ?_)
  · rw [Set.mem_ofPred_eq, hf_cast z hz]
    rcases hz with ⟨y, hyP, hty⟩
    let vy : vectorSpan ℝ P := ⟨y - x_m,
      vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan (subset_affineSpan ℝ P hyP) hx_m⟩
    have hv_eq : (⟨intCast (z - (s : ℤ) • z₀), hdir_z z ⟨y, hyP, hty⟩⟩ : vectorSpan ℝ P) =
        (t : ℝ) • vy := Subtype.ext <| by
      funext i; have hi := (congrFun hty i).symm; have h0 := congrFun hsz₀ i
      simp only [intCast_apply, Pi.sub_apply, Int.cast_sub, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, vy] at h0 ⊢
      have h0' : (((s : ℤ) * z₀ i : ℤ) : ℝ) = (t : ℝ) * x_m i := by simpa using h0
      rw [hi]; simp only [Pi.smul_apply, smul_eq_mul]; linarith
    rw [hv_eq, map_smul]
    exact ⟨b.equivFun vy, by
      change x_m + (b.equivFun.symm (b.equivFun vy)).1 ∈ P
      simpa [vy, add_sub_cancel] using hyP, rfl⟩
  · have hb_eq : b.equivFun ⟨intCast (z₁ - (s : ℤ) • z₀), hdir_z z₁ hz₁⟩ =
        b.equivFun ⟨intCast (z₂ - (s : ℤ) • z₀), hdir_z z₂ hz₂⟩ := by
      rw [← hf_cast z₁ hz₁, ← hf_cast z₂ hz₂, heq]
    have hval := congrArg Subtype.val (b.equivFun.injective hb_eq)
    exact sub_left_inj.mp (intCast_injective hval)
  · rcases hw with ⟨u, huK, htu⟩
    let vw : vectorSpan ℝ P := b.equivFun.symm (fun k ↦ (w k : ℝ))
    obtain ⟨zw, hzw⟩ : vw.1 ∈ Set.range intCast :=
      (hb_int vw).mpr fun k ↦ ⟨w k, congrFun (b.equivFun.apply_symm_apply _) k⟩
    have hmem : (s : ℤ) • z₀ + zw ∈ latticeSet P t := by
      rw [mem_latticeSet]; refine ⟨x_m + (b.equivFun.symm u).1, huK, funext fun i ↦ ?_⟩
      have hvw_u : vw.1 = (t : ℝ) • (b.equivFun.symm u).1 := by
        have hw_eq : (fun k ↦ (w k : ℝ)) = (t : ℝ) • u := htu.symm
        dsimp only [vw]
        rw [hw_eq]
        exact congrArg Subtype.val (b.equivFun.symm.map_smul (t : ℝ) u)
      have h0 := congrFun hsz₀ i; have h1 := congrFun hzw i; have h2 := congrFun hvw_u i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, intCast_apply] at h0 h1 h2 ⊢
      have h0' : (s : ℝ) * (z₀ i : ℝ) = (t : ℝ) * x_m i := by push_cast at h0; exact h0
      push_cast; linarith
    refine ⟨(s : ℤ) • z₀ + zw, hmem, funext fun k ↦ Int.cast_injective (α := ℝ) ?_⟩
    have hfc := congrFun (hf_cast _ hmem) k
    rw [hfc]
    have hv_eq : (⟨intCast ((s : ℤ) • z₀ + zw - (s : ℤ) • z₀), hdir_z _ hmem⟩ : vectorSpan ℝ P) =
        vw := Subtype.ext (by dsimp only; rw [add_sub_cancel_left]; exact hzw)
    rw [hv_eq]
    exact congrFun (b.equivFun.apply_symm_apply _) k

private lemma tendsto_choose_div_pow_factorial (d : ℕ) :
    Tendsto (fun s : ℕ ↦ ((s + d).choose d : ℝ) / ((s : ℝ) ^ d / (Nat.factorial d : ℝ)))
      atTop (𝓝 1) := by
  refine ((MeasureTheory.tendsto_card_orthantSimplexLattice_div_volume d).comp
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s _
  dsimp only [Function.comp_apply]
  rw [MeasureTheory.card_orthantSimplexLattice_eq_choose d (Nat.cast_nonneg s), Nat.floor_natCast]

private lemma tendsto_abelian_choose (d : ℕ) {a : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto (fun s : ℕ ↦ a s / ((s + d).choose d : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun w : ℝ ↦ (1 - w) ^ (d + 1) * ∑' s : ℕ, a s * w ^ s) (𝓝[<] 1) (𝓝 L) := by
  let b : ℕ → ℝ := fun s ↦ ((s + d).choose d : ℝ)
  have hb_pos : ∀ s : ℕ, 0 < b s := fun s ↦ Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left d s))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ha 1 zero_lt_one
  have hsum_a : ∀ {w : ℝ}, |w| < 1 → Summable (fun s : ℕ ↦ a s * w ^ s) := by
    intro w hw
    have hb_sum : Summable (fun s : ℕ ↦ b s * |w| ^ s) :=
      (hasSum_choose_mul_geometric_of_norm_lt_one d (by simpa [Real.norm_eq_abs] using hw)).summable
    rw [← summable_nat_add_iff N₀] at hb_sum ⊢
    refine Summable.of_norm_bounded (hb_sum.mul_left (|L| + 1)) fun k ↦ ?_
    have hk := hN₀ (k + N₀) (Nat.le_add_left N₀ k); rw [Real.dist_eq] at hk
    have hdiv : |a (k + N₀) / b (k + N₀)| ≤ |L| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (a (k + N₀) / b (k + N₀)) L, hk.le]
    rw [abs_div, abs_of_pos (hb_pos (k + N₀))] at hdiv
    rw [Real.norm_eq_abs, abs_mul, abs_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hb_pos (k + N₀))).mp hdiv)
      (pow_nonneg (abs_nonneg w) _)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha (ε / 3) (by linarith)
  let C : ℝ := ∑ s ∈ Finset.range N, |a s - L * b s|
  have hC_lim : Tendsto (fun w : ℝ ↦ (1 - w) ^ (d + 1) * C) (𝓝[<] 1) (𝓝 0) := by
    have hcont : Continuous fun w : ℝ ↦ (1 - w) ^ (d + 1) * C := by fun_prop
    have h0 : ((1 : ℝ) - 1) ^ (d + 1) * C = 0 := by simp [zero_pow (Nat.succ_ne_zero d)]
    exact h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev1 : ∀ᶠ w : ℝ in 𝓝[<] 1, w ∈ Set.Ioo (0 : ℝ) 1 :=
    ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin
  have hev2 : ∀ᶠ w : ℝ in 𝓝[<] 1, |(1 - w) ^ (d + 1) * C| < ε / 3 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hC_lim (ε / 3) (by linarith)
  filter_upwards [hev1, hev2] with w ⟨hw0, hw1⟩ hwC
  have hw_abs : |w| < 1 := by rw [abs_of_pos hw0]; exact hw1
  have h1w_pos : 0 < (1 - w) ^ (d + 1) := pow_pos (sub_pos.mpr hw1) (d + 1)
  have hb_hasSum := hasSum_choose_mul_geometric_of_norm_lt_one d
    (r := w) (by simpa [Real.norm_eq_abs] using hw_abs)
  have hb_tsum : (1 - w) ^ (d + 1) * ∑' s : ℕ, b s * w ^ s = 1 := by
    rw [hb_hasSum.tsum_eq, mul_one_div_cancel h1w_pos.ne']
  have hdiff_sum : Summable fun s : ℕ ↦ (a s - L * b s) * w ^ s :=
    (((hsum_a hw_abs).sub (hb_hasSum.summable.mul_left L)).congr fun s ↦ by ring)
  have hrewrite : (1 - w) ^ (d + 1) * (∑' s : ℕ, a s * w ^ s) - L =
      (1 - w) ^ (d + 1) * ∑' s : ℕ, (a s - L * b s) * w ^ s := by
    have htsum_sub : (∑' s : ℕ, (a s - L * b s) * w ^ s) =
        (∑' s : ℕ, a s * w ^ s) - L * ∑' s : ℕ, b s * w ^ s := by
      rw [show (fun s : ℕ ↦ (a s - L * b s) * w ^ s) =
        fun s : ℕ ↦ a s * w ^ s - L * (b s * w ^ s) from funext fun _ ↦ by ring,
        (hsum_a hw_abs).tsum_sub (hb_hasSum.summable.mul_left L), tsum_mul_left]
    rw [htsum_sub, mul_sub, ← mul_assoc, mul_comm ((1 - w) ^ (d + 1)) L, mul_assoc, hb_tsum,
      mul_one]
  rw [Real.dist_eq, hrewrite, ← hdiff_sum.sum_add_tsum_nat_add N, mul_add]
  have hpref_bound : |(1 - w) ^ (d + 1) * ∑ s ∈ Finset.range N, (a s - L * b s) * w ^ s| ≤
      |(1 - w) ^ (d + 1) * C| := by
    rw [abs_mul, abs_mul, abs_of_pos h1w_pos]
    refine mul_le_mul_of_nonneg_left ?_ h1w_pos.le
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun s _ ↦ by
      rw [abs_mul, abs_pow, abs_of_pos hw0]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hw0.le hw1.le)).trans (le_abs_self C)
  have htail_bound : |(1 - w) ^ (d + 1) * ∑' k : ℕ, (a (k + N) - L * b (k + N)) * w ^ (k + N)| ≤
      ε / 3 := by
    have htail_sum : Summable fun k : ℕ ↦ (a (k + N) - L * b (k + N)) * w ^ (k + N) :=
      (summable_nat_add_iff N).mpr hdiff_sum
    have hbtail_sum : Summable fun k : ℕ ↦ (ε / 3) * (b (k + N) * w ^ (k + N)) :=
      ((summable_nat_add_iff N).mpr hb_hasSum.summable).mul_left (ε / 3)
    have hterm : ∀ k : ℕ, ‖(a (k + N) - L * b (k + N)) * w ^ (k + N)‖ ≤
        (ε / 3) * (b (k + N) * w ^ (k + N)) := fun k ↦ by
      have hk := hN (k + N) (Nat.le_add_left N k)
      rw [Real.dist_eq, show a (k + N) / b (k + N) - L =
        (a (k + N) - L * b (k + N)) / b (k + N) by field_simp [(hb_pos (k + N)).ne'],
        abs_div, abs_of_pos (hb_pos (k + N))] at hk
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hw0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hb_pos (k + N))).mp hk.le)
        (pow_nonneg hw0.le _)
    have hnorm_tsum := norm_tsum_le_tsum_norm htail_sum.norm; rw [Real.norm_eq_abs] at hnorm_tsum
    have hle1 : |∑' k : ℕ, (a (k + N) - L * b (k + N)) * w ^ (k + N)| ≤
        (ε / 3) * ∑' s : ℕ, b s * w ^ s :=
      (hnorm_tsum.trans (htail_sum.norm.tsum_le_tsum hterm hbtail_sum)).trans <| by
        rw [tsum_mul_left]; refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [← hb_hasSum.summable.sum_add_tsum_nat_add N]
        linarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.range N) ↦
          mul_nonneg (hb_pos s).le (pow_nonneg hw0.le s)]
    rw [abs_mul, abs_of_pos h1w_pos]
    calc
      (1 - w) ^ (d + 1) * |∑' k : ℕ, (a (k + N) - L * b (k + N)) * w ^ (k + N)|
        ≤ (1 - w) ^ (d + 1) * ((ε / 3) * ∑' s : ℕ, b s * w ^ s) :=
          mul_le_mul_of_nonneg_left hle1 h1w_pos.le
      _ = (ε / 3) * ((1 - w) ^ (d + 1) * ∑' s : ℕ, b s * w ^ s) := by ring
      _ = ε / 3 := by rw [hb_tsum, mul_one]
  linarith [abs_add_le ((1 - w) ^ (d + 1) * ∑ s ∈ Finset.range N, (a s - L * b s) * w ^ s)
    ((1 - w) ^ (d + 1) * ∑' k : ℕ, (a (k + N) - L * b (k + N)) * w ^ (k + N))]

/-- Abelian generating-series limit for rational polytopes: for every rational polytope
$P \subseteq \mathbb{R}^\iota$ ($\iota$ finite),
$\lim_{z \to 1^-} (1 - z)^{\dim_{\mathrm{aff}}(P) + 1} \sum_{t \ge 0} \mathrm{ehr}_P(t)\, z^t =
\mathrm{relNormalizedVolume}(P) / \mathrm{affineIndex}(P)$. -/
theorem IsNonemptyRationalPolytope.tendsto_one_sub_pow_mul_tsum_ehrCount {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} (hP : IsNonemptyRationalPolytope P) :
    Tendsto
      (fun z : ℝ ↦ (1 - z) ^ (affineDim P + 1) * ∑' t : ℕ, (ehrCount P t : ℝ) * z ^ t)
      (𝓝[<] 1) (𝓝 (relNormalizedVolume P / (affineIndex P : ℝ))) := by
  set m := affineIndex P; set d := affineDim P
  have hm_pos : 0 < m := hP.affineIndex_pos
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have ha_ratio : Tendsto (fun s : ℕ ↦ (ehrCount P (m * s) : ℝ) / ((s + d).choose d : ℝ))
      atTop (𝓝 ((m : ℝ) ^ d * relNormalizedVolume P)) := by
    have hcomb := ((hP.tendsto_ehrCount_mul_affineIndex_div_pow.mul
      (tendsto_const_nhds (x := (m : ℝ) ^ d * (Nat.factorial d : ℝ)))).div
      (tendsto_choose_div_pow_factorial d) one_ne_zero)
    rw [show relVolume P * ((m : ℝ) ^ d * (Nat.factorial d : ℝ)) / 1 =
      (m : ℝ) ^ d * relNormalizedVolume P by rw [relNormalizedVolume_def]; ring] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hma_ne : (affineIndex P : ℝ) ≠ 0 := hm_ne
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : (Nat.factorial (affineDim P) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch_ne : ((s + affineDim P).choose (affineDim P) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left _ s)).ne'
    dsimp only [Pi.div_apply, m, d]
    rw [Nat.cast_mul, mul_pow]; field_simp [hma_ne, hs_ne, hfac_ne, hch_ne]
  have hpow_nhds : Tendsto (fun z : ℝ ↦ z ^ m) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hpow1 : Tendsto (fun z : ℝ ↦ z ^ m) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ m)) :=
        (continuous_pow m).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [one_pow] using hpow1
    · filter_upwards [(eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin] with z hz0 hz1
      exact pow_lt_one₀ hz0.le hz1 hm_pos.ne'
  have hgeom_lim : Tendsto (fun z : ℝ ↦ (∑ r ∈ Finset.range m, z ^ r)⁻¹ ^ (d + 1))
      (𝓝[<] 1) (𝓝 ((m : ℝ)⁻¹ ^ (d + 1))) := by
    have hsum_cont : Continuous fun z : ℝ ↦ ∑ r ∈ Finset.range m, z ^ r := by fun_prop
    have hsum_lim : Tendsto (fun z : ℝ ↦ ∑ r ∈ Finset.range m, z ^ r) (𝓝[<] 1) (𝓝 (m : ℝ)) := by
      have h1 : Tendsto (fun z : ℝ ↦ ∑ r ∈ Finset.range m, z ^ r) (𝓝[<] 1)
          (𝓝 (∑ r ∈ Finset.range m, (1 : ℝ) ^ r)) :=
        hsum_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1
    exact (hsum_lim.inv₀ hm_ne).pow (d + 1)
  have hprod_lim := hgeom_lim.mul ((tendsto_abelian_choose d ha_ratio).comp hpow_nhds)
  rw [show (m : ℝ)⁻¹ ^ (d + 1) * ((m : ℝ) ^ d * relNormalizedVolume P) =
    relNormalizedVolume P / (m : ℝ) by rw [inv_pow, pow_succ]; field_simp [hm_ne]] at hprod_lim
  refine hprod_lim.congr' ?_
  filter_upwards [(eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with z hz0 _
  dsimp only [Function.comp_apply]
  have htsum_reindex : (∑' s : ℕ, (ehrCount P (m * s) : ℝ) * (z ^ m) ^ s) =
      ∑' t : ℕ, (ehrCount P t : ℝ) * z ^ t := by
    have hinj : Function.Injective (fun s : ℕ ↦ m * s) := fun _ _ h ↦
      Nat.eq_of_mul_eq_mul_left hm_pos h
    have hsupp : Function.support (fun t : ℕ ↦ (ehrCount P t : ℝ) * z ^ t) ⊆
        Set.range (fun s : ℕ ↦ m * s) := fun t ht ↦ by
      rw [Function.mem_support] at ht; by_contra hnr
      exact ht (by rw [hP.ehrCount_eq_zero_of_not_dvd fun ⟨s, hs⟩ ↦ hnr ⟨s, hs.symm⟩]; simp)
    simp_rw [← pow_mul]; exact hinj.tsum_eq hsupp
  have hgeom_pos : 0 < ∑ r ∈ Finset.range m, z ^ r :=
    Finset.sum_pos (fun r _ ↦ pow_pos hz0 r) (Finset.nonempty_range_iff.mpr hm_pos.ne')
  have hgeom_id : 1 - z ^ m = (1 - z) * ∑ r ∈ Finset.range m, z ^ r := by
    linarith [geom_sum_mul_neg z m]
  rw [htsum_reindex, hgeom_id, mul_pow, inv_pow]; field_simp [hgeom_pos.ne']

/-- When $\mathrm{aff}_{\mathbb{R}}(P)$ contains an integer lattice point (so `affineIndex P = 1`),
the Abelian limit of $(1 - z)^{d + 1} \sum_{t \ge 0} \mathrm{ehr}_P(t)\, z^t$ as $z \to 1^-$ equals
`relNormalizedVolume P`. -/
theorem IsNonemptyRationalPolytope.tendsto_one_sub_pow_mul_tsum_ehrCount_of_affineSpan_int
    {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)} (hP : IsNonemptyRationalPolytope P)
    (hint : ((affineSpan ℝ P : Set (ι → ℝ)) ∩ Set.range intCast).Nonempty) :
    Tendsto
      (fun z : ℝ ↦ (1 - z) ^ (affineDim P + 1) * ∑' t : ℕ, (ehrCount P t : ℝ) * z ^ t)
      (𝓝[<] 1) (𝓝 (relNormalizedVolume P)) := by
  simpa [affineIndex_eq_one_iff.mpr hint] using hP.tendsto_one_sub_pow_mul_tsum_ehrCount

end Asymptotics

/-! ### 2. Concrete asymptotic evaluations and sharpness of the affine index -/

section Witnesses

/-- For any nonempty finite index type $\iota$, the Abelian Ehrhart limit of the standard simplex
equals $1$. -/
theorem tendsto_one_sub_pow_mul_tsum_ehrCount_stdSimplex (ι : Type*) [Fintype ι] [Nonempty ι] :
    Tendsto
      (fun z : ℝ ↦ (1 - z) ^ Fintype.card ι *
        ∑' t : ℕ, (ehrCount
          (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) t : ℝ) * z ^ t)
      (𝓝[<] 1) (𝓝 1) := by
  have hcard : affineDim (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) + 1 =
      Fintype.card ι := by rw [affineDim_stdSimplex]; have := Fintype.card_pos (α := ι); omega
  have hlim := (isNonemptyRationalPolytope_stdSimplex ι).tendsto_one_sub_pow_mul_tsum_ehrCount
  rwa [hcard, relNormalizedVolume_stdSimplex, affineIndex_stdSimplex, Nat.cast_one, div_one] at hlim

/-- Concrete witness on the standard $2$-simplex in $\mathbb{R}^3$: affine dimension $2$, affine
index $1$, relative volume $1 / 2$, normalized volume $1$, and Abelian limit $1$. -/
theorem stdSimplex_fin_three_witness :
    let Δ₃ : Set (Fin 3 → ℝ) :=
      Set.range fun s : Convexity.StdSimplex ℝ (Fin 3) ↦ (s.weights : Fin 3 → ℝ)
    IsNonemptyRationalPolytope Δ₃ ∧ affineDim Δ₃ = 2 ∧ affineIndex Δ₃ = 1 ∧
      relVolume Δ₃ = 1 / 2 ∧ relNormalizedVolume Δ₃ = 1 ∧
      Tendsto (fun z : ℝ ↦ (1 - z) ^ 3 * ∑' t : ℕ, (ehrCount Δ₃ t : ℝ) * z ^ t)
        (𝓝[<] 1) (𝓝 1) := by
  refine ⟨isNonemptyRationalPolytope_stdSimplex (Fin 3), ?_, affineIndex_stdSimplex (Fin 3), ?_,
    relNormalizedVolume_stdSimplex (Fin 3), ?_⟩
  · rw [affineDim_stdSimplex]; rfl
  · rw [relVolume_stdSimplex]; norm_num
  · simpa using tendsto_one_sub_pow_mul_tsum_ehrCount_stdSimplex (Fin 3)

/-- The Abelian Ehrhart limit of `LatticePolytope.halfShiftSegment` equals $1 / 2$. -/
theorem tendsto_one_sub_pow_mul_tsum_ehrCount_halfShiftSegment :
    Tendsto
      (fun z : ℝ ↦ (1 - z) ^ 2 * ∑' t : ℕ, (ehrCount halfShiftSegment t : ℝ) * z ^ t)
      (𝓝[<] 1) (𝓝 (1 / 2)) := by
  have h := isNonemptyRationalPolytope_halfShiftSegment.tendsto_one_sub_pow_mul_tsum_ehrCount
  rwa [affineDim_halfShiftSegment, relNormalizedVolume_halfShiftSegment,
    affineIndex_halfShiftSegment, Nat.cast_ofNat] at h

/-- Sharpness of `affineIndex P = 1`: on `LatticePolytope.halfShiftSegment`, the Abelian limit
$1 / 2$ differs strictly from `relNormalizedVolume halfShiftSegment = 1`. -/
theorem halfShiftSegment_limit_ne_relNormalizedVolume :
    (1 / 2 : ℝ) ≠ relNormalizedVolume halfShiftSegment := by
  rw [relNormalizedVolume_halfShiftSegment]; norm_num

end Witnesses

end LatticePolytope
