module

public import PaperLib.Geometry.Convex.SupportFunction
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Lattice-Point Counting, Doubling, and Successive-Minima Sandwich Bounds

General lattice-point counting estimates for discrete `ℤ`-submodules and full `ℤ`-lattices
in finite-dimensional real normed spaces, generalizing Henk's Lemma 2.1 (lattice doubling for
origin-symmetric convex sets) and Henk's Theorem 1.5 (two-sided lattice-point count in dilates
of an origin-symmetric convex body in terms of successive minima), together with sup-norm box
specializations on `ι → ℝ` and concrete sharpness witnesses.

## Main declarations

- `ConvexBody.zero_mem_interior_closedBall_of_pos`, `ConvexBody.neg_mem_closedBall`:
  origin-interior and symmetry lemmas for `ConvexBody.closedBall` in a general finite-dimensional
  real normed space.
- `ZLattice.ncard_smul_inter_le_of_convex_symm`,
  `ZLattice.ncard_smul_inter_le_of_convexBody`: Henk's lattice-point doubling inequality
  `((L : Set E) ∩ C • K).ncard ≤ (Nat.ceil (2 * C)) ^ finrank ℝ E * ((L : Set E) ∩ K).ncard`.
- `ZLattice.prod_max_one_div_successiveMin_le_ncard_smul_inter`: Henk's lower bound on lattice
  points in `R • K` via `∏ i, max 1 (R / successiveMin L K i)`.
- `ZLattice.ncard_smul_inter_le_prod_max_one_div_successiveMin`: Henk's upper bound on lattice
  points in `R • K` via `∏ i, max 1 (R / successiveMin L K i)`.
- `ZLattice.ncard_inter_closedBall_bounds`, `ZLattice.ncard_inter_pi_Icc_bounds`: closed-ball
  and sup-norm box `[-R, R]^ι` specializations.
- `ZLattice.ncard_stdPiLattice2_inter_pi_Icc`,
  `ZLattice.exists_not_ncard_smul_inter_le_without_symm`,
  `ZLattice.exists_not_ncard_smul_inter_le_without_convex`: positive `ℤ²` count and sharpness
  witnesses showing necessity of origin-symmetry and convexity in lattice doubling.
-/

@[expose] public section

open MeasureTheory Module Set Submodule
open scoped Pointwise Topology

namespace ConvexBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, every positive-radius closed ball centered at `0`
contains `0` in its interior. -/
theorem zero_mem_interior_closedBall_of_pos {r : ℝ} (hr : 0 < r) :
    (0 : E) ∈ interior (ConvexBody.closedBall (0 : E) _ hr.le : Set E) := by
  rw [ConvexBody.coe_closedBall]
  exact mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds 0 hr)

/-- A closed ball centered at `0` is symmetric about `0`. -/
theorem neg_mem_closedBall {r : ℝ} (hr : 0 ≤ r) {x : E}
    (hx : x ∈ ConvexBody.closedBall (0 : E) _ hr) :
    -x ∈ ConvexBody.closedBall (0 : E) _ hr := by
  simpa only [ConvexBody.mem_closedBall, dist_zero_right, norm_neg] using hx

end ConvexBody

namespace ZLattice

section Doubling

private lemma zero_mem_of_convex_symm_nonempty {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hKc : Convex ℝ K) (hKs : ∀ x ∈ K, -x ∈ K) (hne : K.Nonempty) :
    (0 : E) ∈ K := by
  obtain ⟨x, hx⟩ := hne
  have h0 : (0 : E) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) := by
    rw [smul_neg, add_neg_cancel]
  rw [h0]
  exact hKc hx (hKs x hx) (by positivity) (by positivity) (by norm_num)

private lemma gauge_zsmul_eq_abs_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ConvexBody E} (hsymm : ∀ x ∈ K, -x ∈ K) (c : ℤ) (x : E) :
    gauge (K : Set E) (c • x) = |(c : ℝ)| * gauge (K : Set E) x := by
  rw [← Int.cast_smul_eq_zsmul ℝ]
  rcases le_total 0 (c : ℝ) with hc | hc
  · rw [gauge_smul_of_nonneg hc, smul_eq_mul, abs_of_nonneg hc]
  · have hneg : (c : ℝ) • x = (-(c : ℝ)) • (-x) := by rw [neg_smul, smul_neg, neg_neg]
    rw [hneg, gauge_smul_of_nonneg (neg_nonneg.2 hc), smul_eq_mul,
      gauge_neg (fun y hy ↦ hsymm y hy), abs_of_nonpos hc]

private lemma ncard_smul_inter_le_of_convex_symm_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    {K : Set E} (hKc : Convex ℝ K) (hKs : ∀ x ∈ K, -x ∈ K) {C : ℝ} (hC : 0 < C)
    (hfinCK : ((L : Set E) ∩ C • K).Finite) (hfinK : ((L : Set E) ∩ K).Finite) :
    ((L : Set E) ∩ C • K).ncard ≤
      (Nat.ceil (2 * C)) ^ finrank ℝ E * ((L : Set E) ∩ K).ncard := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  have hK0 : (0 : E) ∈ K := zero_mem_of_convex_symm_nonempty hKc hKs hKne
  set a : ℕ := Nat.ceil (2 * C)
  have ha_pos : 0 < a := Nat.ceil_pos.2 (by linarith)
  have ha_real_pos : (0 : ℝ) < a := by exact_mod_cast ha_pos
  have h2Ca : 2 * C ≤ (a : ℝ) := Nat.le_ceil (2 * C)
  let b := Module.Free.chooseBasis ℤ L
  let ι := Module.Free.ChooseBasisIndex ℤ L
  have hrank : Fintype.card ι ≤ finrank ℝ E := by
    rw [← finrank_eq_card_chooseBasisIndex, ← setFinrank_real_eq_finrank_int L, Set.finrank]
    exact Submodule.finrank_le _
  let g : E → (ι → ZMod a) := fun x i ↦
    if hx : x ∈ L then (b.repr ⟨x, hx⟩ i : ZMod a) else 0
  set sA : Finset E := hfinCK.toFinset
  set sB : Finset E := hfinK.toFinset
  have hfiber : ∀ r ∈ sA.image g, (sA.filter (fun x ↦ g x = r)).card ≤ sB.card := by
    intro r _
    rcases (sA.filter (fun x ↦ g x = r)).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · simp [he]
    rw [Finset.mem_filter] at hx₀
    have hx₀mem := hfinCK.mem_toFinset.1 hx₀.1
    refine Finset.card_le_card_of_injOn (fun x ↦ (a : ℝ)⁻¹ • (x - x₀)) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h12 ↦ ?_)
    · obtain ⟨hxA, hgx⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      have hxmem := hfinCK.mem_toFinset.1 hxA
      have hge : g x = g x₀ := hgx.trans hx₀.2.symm
      have hdvd : ∀ i : ι, (a : ℤ) ∣ b.repr (⟨x, hxmem.1⟩ - ⟨x₀, hx₀mem.1⟩) i := by
        intro i
        have hi0 := congrFun hge i
        have hx1 : g x i = (b.repr ⟨x, hxmem.1⟩ i : ZMod a) := dite_eq_left hxmem.1
        have hx0 : g x₀ i = (b.repr ⟨x₀, hx₀mem.1⟩ i : ZMod a) := dite_eq_left hx₀mem.1
        have hi : ((b.repr ⟨x, hxmem.1⟩ i : ℤ) : ZMod a) =
            ((b.repr ⟨x₀, hx₀mem.1⟩ i : ℤ) : ZMod a) := hx1.symm.trans (hi0.trans hx0)
        rw [ZMod.intCast_eq_intCast_iff] at hi
        simpa [map_sub] using hi.symm.dvd
      choose q hq using hdvd
      let z : L := b.repr.symm (Finsupp.equivFunOnFinite.symm q)
      have haz : (a : ℤ) • z = ⟨x, hxmem.1⟩ - ⟨x₀, hx₀mem.1⟩ := by
        apply b.repr.injective
        ext i
        rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hbz : (b.repr z) i = q i := by
          change (b.repr (b.repr.symm (Finsupp.equivFunOnFinite.symm q))) i = q i
          rw [LinearEquiv.apply_symm_apply, Finsupp.coe_equivFunOnFinite_symm]
        rw [hbz]
        exact (hq i).symm
      have hazE : (a : ℝ) • (z : E) = x - x₀ := by
        have := congrArg (Subtype.val : L → E) haz
        simpa only [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast,
          Submodule.coe_sub] using this
      have hz_eq : (a : ℝ)⁻¹ • (x - x₀) = (z : E) := by
        rw [← hazE, inv_smul_smul₀ ha_real_pos.ne']
      rw [Finset.mem_coe, hfinK.mem_toFinset]
      refine ⟨by dsimp only; rw [hz_eq]; exact z.2, ?_⟩
      obtain ⟨u, huK, hux⟩ := Set.mem_smul_set.1 hxmem.2
      obtain ⟨v, hvK, hvx₀⟩ := Set.mem_smul_set.1 hx₀mem.2
      have hwK : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-v) ∈ K :=
        hKc huK (hKs v hvK) (by positivity) (by positivity) (by norm_num)
      have ht0 : 0 ≤ 2 * C / (a : ℝ) := by positivity
      have ht1 : 2 * C / (a : ℝ) ≤ 1 := (div_le_one ha_real_pos).2 h2Ca
      have hcomb : (1 - 2 * C / (a : ℝ)) • (0 : E) + (2 * C / (a : ℝ)) •
          ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-v)) ∈ K :=
        hKc hK0 hwK (sub_nonneg.2 ht1) ht0 (sub_add_cancel _ _)
      convert hcomb using 1
      dsimp only
      rw [← hux, ← hvx₀, smul_zero, zero_add, smul_add, smul_smul, smul_smul, smul_neg,
        smul_sub, sub_eq_add_neg]
      have hc1 : (2 * C / (a : ℝ)) * (1 / 2 : ℝ) = (a : ℝ)⁻¹ * C := by field_simp
      rw [hc1, mul_smul, mul_smul]
    · have hsub : x₁ - x₀ = x₂ - x₀ := smul_right_injective E (inv_ne_zero ha_real_pos.ne') h12
      exact sub_left_injective hsub
  have himg_card : (sA.image g).card ≤ a ^ finrank ℝ E := by
    have : NeZero a := ⟨ha_pos.ne'⟩
    calc (sA.image g).card ≤ Fintype.card (ι → ZMod a) := Finset.card_le_univ _
      _ = a ^ Fintype.card ι := by simp [ZMod.card]
      _ ≤ a ^ finrank ℝ E := Nat.pow_le_pow_right ha_pos hrank
  rw [Set.ncard_eq_toFinset_card _ hfinCK, Set.ncard_eq_toFinset_card _ hfinK]
  calc sA.card ≤ sB.card * (sA.image g).card :=
        Finset.card_le_mul_card_image sA sB.card hfiber
    _ ≤ sB.card * a ^ finrank ℝ E := Nat.mul_le_mul_left _ himg_card
    _ = a ^ finrank ℝ E * sB.card := Nat.mul_comm _ _

/-- **Henk's lattice-point doubling inequality** (Lemma 2.1 of Henk 2002): for a discrete
`ℤ`-submodule `L` of a finite-dimensional real normed space `E`, an origin-symmetric convex set
`K ⊆ E`, and a dilation factor `C ≥ 1` such that `L ∩ C • K` is finite,
`((L : Set E) ∩ C • K).ncard ≤ (Nat.ceil (2 * C)) ^ finrank ℝ E * ((L : Set E) ∩ K).ncard`. -/
theorem ncard_smul_inter_le_of_convex_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    {K : Set E} (hKc : Convex ℝ K) (hKs : ∀ x ∈ K, -x ∈ K) {C : ℝ} (hC : 1 ≤ C)
    (hfin : ((L : Set E) ∩ C • K).Finite) :
    ((L : Set E) ∩ C • K).ncard ≤
      (Nat.ceil (2 * C)) ^ finrank ℝ E * ((L : Set E) ∩ K).ncard := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  have hK0 : (0 : E) ∈ K := zero_mem_of_convex_symm_nonempty hKc hKs hKne
  have hsub : (L : Set E) ∩ K ⊆ (L : Set E) ∩ C • K :=
    Set.inter_subset_inter_right _ fun _ hx ↦ hKc.mem_smul_of_zero_mem hK0 hx hC
  exact ncard_smul_inter_le_of_convex_symm_aux L hKc hKs (by linarith) hfin (hfin.subset hsub)

/-- **Lattice-point doubling for origin-symmetric convex bodies**: for a discrete `ℤ`-submodule `L`
of a finite-dimensional real normed space `E`, an origin-symmetric convex body `K : ConvexBody E`,
and any `C > 0`, finiteness is automatic and
`((L : Set E) ∩ C • K).ncard ≤ (Nat.ceil (2 * C)) ^ finrank ℝ E * ((L : Set E) ∩ K).ncard`. -/
theorem ncard_smul_inter_le_of_convexBody {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    {K : ConvexBody E} (hKs : ∀ x ∈ K, -x ∈ K) {C : ℝ} (hC : 0 < C) :
    ((L : Set E) ∩ C • (K : Set E)).ncard ≤
      (Nat.ceil (2 * C)) ^ finrank ℝ E * ((L : Set E) ∩ (K : Set E)).ncard := by
  have hfinCK : ((L : Set E) ∩ C • (K : Set E)).Finite := by
    rw [Set.inter_comm]
    exact AddSubgroup.finite_inter L.toAddSubgroup (K.isBounded.smul₀ C)
  have hfinK : ((L : Set E) ∩ (K : Set E)).Finite := by
    rw [Set.inter_comm]
    exact AddSubgroup.finite_inter L.toAddSubgroup K.isBounded
  exact ncard_smul_inter_le_of_convex_symm_aux L K.convex hKs hC hfinCK hfinK

end Doubling

section SuccessiveMinimaCount

/-- **Lower bound of Henk's lattice-point counting theorem** (Theorem 1.5 of Henk 2002): for a
full discrete `ℤ`-lattice `L ⊆ E`, an origin-symmetric convex body `K` with `0 ∈ interior K`, and
`R > 0`,
`(max 1 (finrank ℝ E : ℝ)) ^ (-(finrank ℝ E : ℤ)) * ∏ i, max 1 (R / successiveMin L K i) ≤
((L : Set E) ∩ R • K).ncard`. -/
theorem prod_max_one_div_successiveMin_le_ncard_smul_inter {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K)
    {R : ℝ} (hR : 0 < R) :
    (max 1 (finrank ℝ E : ℝ)) ^ (-(finrank ℝ E : ℤ)) *
        ∏ i, max 1 (R / successiveMin L K i) ≤
      (((L : Set E) ∩ R • (K : Set E)).ncard : ℝ) := by
  classical
  have := ConvexBody.finiteDimensional_of_zero_mem_interior hK
  set d : ℕ := finrank ℝ E
  have hfin : ((L : Set E) ∩ R • (K : Set E)).Finite := by
    rw [Set.inter_comm]
    exact AddSubgroup.finite_inter L.toAddSubgroup (K.isBounded.smul₀ R)
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have h0mem : (0 : E) ∈ (L : Set E) ∩ R • (K : Set E) := by
      refine ⟨L.zero_mem, 0, interior_subset hK, smul_zero R⟩
    have h1 : (1 : ℝ) ≤ (((L : Set E) ∩ R • (K : Set E)).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos hfin).2 ⟨0, h0mem⟩
    have hprod : (∏ i : Fin d, max 1 (R / successiveMin L K i)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ absurd i.isLt (by omega)
    have hpow : (max 1 (d : ℝ)) ^ (-(d : ℤ)) = 1 := by simp [hd0]
    simpa only [d, hpow, hprod, mul_one] using h1
  obtain ⟨a, ha, haL⟩ := exists_linearIndependent_gauge_eq_successiveMin L hK
  have hKabs : Absorbent ℝ (K : Set E) := absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hK)
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.2 hdpos
  have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
  let m : Fin d → ℕ := fun i ↦ ⌊R / ((d : ℝ) * successiveMin L K i)⌋₊
  let Sidx : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i ↦ Finset.Icc (-(m i : ℤ)) (m i : ℤ)
  let f : (Fin d → ℤ) → E := fun c ↦ ∑ i, c i • a i
  have hf_inj : Set.InjOn f (Sidx : Set (Fin d → ℤ)) := by
    intro c₁ _ c₂ _ hc
    have hzero : ∑ i, ((c₁ i - c₂ i : ℤ) : ℝ) • a i = 0 := by
      have hsub : f c₁ - f c₂ = 0 := sub_eq_zero.2 hc
      simpa only [f, ← Finset.sum_sub_distrib, ← sub_smul, ← Int.cast_smul_eq_zsmul ℝ,
        Int.cast_sub] using hsub
    have hcoeff := linearIndependent_iff'.1 ha Finset.univ (fun i ↦ ((c₁ i - c₂ i : ℤ) : ℝ))
      (by simpa using hzero)
    ext i
    have hi : ((c₁ i - c₂ i : ℤ) : ℝ) = 0 := hcoeff i (Finset.mem_univ i)
    exact sub_eq_zero.1 (Int.cast_eq_zero.1 hi)
  have hf_mem : ∀ c ∈ Sidx, f c ∈ (L : Set E) ∩ R • (K : Set E) := by
    intro c hc
    refine ⟨L.sum_mem fun i _ ↦ zsmul_mem (haL i).1 (c i), ?_⟩
    rw [← ConvexBody.gauge_le_iff_mem_smul hK hR]
    calc gauge (K : Set E) (∑ i, c i • a i)
        ≤ ∑ i, gauge (K : Set E) (c i • a i) :=
          gauge_sum_le K.convex hKabs Finset.univ fun i ↦ c i • a i
      _ = ∑ i, |(c i : ℝ)| * successiveMin L K i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [gauge_zsmul_eq_abs_mul hsymm, (haL i).2]
      _ ≤ ∑ _i : Fin d, R / (d : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hlam : 0 < successiveMin L K i := successiveMin_pos L hK i
          have hci := (Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 hc) i))
          have habs : |(c i : ℝ)| ≤ (m i : ℝ) := by
            rw [abs_le]
            exact ⟨by exact_mod_cast hci.1, by exact_mod_cast hci.2⟩
          have hmle : (m i : ℝ) ≤ R / ((d : ℝ) * successiveMin L K i) :=
            Nat.floor_le (by positivity)
          calc |(c i : ℝ)| * successiveMin L K i
              ≤ (R / ((d : ℝ) * successiveMin L K i)) * successiveMin L K i :=
                mul_le_mul_of_nonneg_right (habs.trans hmle) hlam.le
            _ = R / (d : ℝ) := by field_simp
      _ = R := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hcard_le : Sidx.card ≤ ((L : Set E) ∩ R • (K : Set E)).ncard := by
    have himg : f '' (Sidx : Set (Fin d → ℤ)) ⊆ (L : Set E) ∩ R • (K : Set E) := by
      rintro _ ⟨c, hc, rfl⟩
      exact hf_mem c hc
    calc Sidx.card = (Sidx : Set (Fin d → ℤ)).ncard := (Set.ncard_coe_finset Sidx).symm
      _ = (f '' (Sidx : Set (Fin d → ℤ))).ncard := hf_inj.ncard_image.symm
      _ ≤ ((L : Set E) ∩ R • (K : Set E)).ncard := Set.ncard_le_ncard himg hfin
  have hSidx_card : (Sidx.card : ℝ) = ∏ i : Fin d, (2 * (m i : ℝ) + 1) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Int.card_Icc]
    have htoNat : ((m i : ℤ) + 1 - -(m i : ℤ)).toNat = 2 * m i + 1 := by omega
    rw [htoNat]
    push_cast
    ring
  have hfactor : ∀ i : Fin d, max 1 (R / successiveMin L K i) / (d : ℝ) ≤ 2 * (m i : ℝ) + 1 := by
    intro i
    have hlam : 0 < successiveMin L K i := successiveMin_pos L hK i
    have h1 : (1 : ℝ) / (d : ℝ) ≤ 2 * (m i : ℝ) + 1 := by
      have : (1 : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_real_pos).2 h1d
      linarith [show (0 : ℝ) ≤ (m i : ℝ) by positivity]
    have h2 : (R / successiveMin L K i) / (d : ℝ) ≤ 2 * (m i : ℝ) + 1 := by
      have hdiv : (R / successiveMin L K i) / (d : ℝ) = R / ((d : ℝ) * successiveMin L K i) := by
        field_simp
      have hlt : R / ((d : ℝ) * successiveMin L K i) < (m i : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      linarith [show (0 : ℝ) ≤ (m i : ℝ) by positivity]
    rw [← max_div_div_right hd_real_pos.le]
    exact max_le h1 h2
  have hmaxd : max 1 (d : ℝ) = (d : ℝ) := max_eq_right h1d
  have hpow_prod : (max 1 (d : ℝ)) ^ (-(d : ℤ)) * ∏ i : Fin d, max 1 (R / successiveMin L K i) =
      ∏ i : Fin d, (max 1 (R / successiveMin L K i) / (d : ℝ)) := by
    rw [hmaxd, zpow_neg, zpow_natCast, ← inv_pow]
    have hconst : ((d : ℝ)⁻¹) ^ d = ∏ _i : Fin d, (d : ℝ)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  rw [hpow_prod]
  refine (Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ hfactor i).trans ?_
  rw [← hSidx_card]
  exact_mod_cast hcard_le

private lemma successiveMin_comap_subtype_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    {W : Submodule ℝ E} {KW : ConvexBody W} (hKWcoe : (KW : Set W) = W.subtype ⁻¹' (K : Set E))
    (h0KW : (0 : W) ∈ interior (KW : Set W))
    {L_W : Submodule ℤ W} (hLW_eq : L_W = ZLattice.comap ℝ L W.subtype)
    [DiscreteTopology L_W] [IsZLattice ℝ L_W]
    {σ : ℕ} (hσ : σ ≤ finrank ℝ E) (hdimW : finrank ℝ W = σ)
    (aW : Fin σ → W) (haW : LinearIndependent ℝ aW) (haWL : ∀ j, aW j ∈ L_W)
    (haWg : ∀ j : Fin σ, gauge (K : Set E) (aW j : E) = successiveMin L K (Fin.castLE hσ j))
    (j : Fin (finrank ℝ W)) :
    successiveMin L_W KW j = successiveMin L K (Fin.castLE (hdimW ▸ hσ) j) := by
  have hjσ : (j : ℕ) < σ := hdimW ▸ j.isLt
  let j0 : Fin σ := ⟨j, hjσ⟩
  have hle : successiveMin L_W KW j ≤ successiveMin L K (Fin.castLE (hdimW ▸ hσ) j) := by
    have hlam_nonneg : 0 ≤ successiveMin L K (Fin.castLE hσ j0) := successiveMin_nonneg _ _ _
    have hlam_pos : 0 < successiveMin L K (Fin.castLE hσ j0) := successiveMin_pos L hK _
    have haW_sub : LinearIndependent ℝ (fun r : Fin (j.1 + 1) ↦ aW (Fin.castLE hjσ r)) :=
      haW.comp _ (Fin.castLE_injective hjσ)
    refine successiveMin_le hlam_nonneg haW_sub (fun r ↦ haWL _) fun r ↦ ?_
    change aW (Fin.castLE hjσ r) ∈ successiveMin L K (Fin.castLE (hdimW ▸ hσ) j) • (KW : Set W)
    have hlam_eq : successiveMin L K (Fin.castLE (hdimW ▸ hσ) j) =
        successiveMin L K (Fin.castLE hσ j0) := rfl
    rw [hlam_eq, ← ConvexBody.gauge_le_iff_mem_smul h0KW hlam_pos, hKWcoe,
      LinearMap.gauge_preimage, Submodule.coe_subtype, haWg (Fin.castLE hjσ r)]
    exact monotone_successiveMin L hK (Fin.mk_le_mk.2 (Nat.lt_succ_iff.1 r.isLt))
  have hge : successiveMin L K (Fin.castLE (hdimW ▸ hσ) j) ≤ successiveMin L_W KW j := by
    obtain ⟨v, hv, hvL⟩ :=
      (successiveMin_le_iff L_W h0KW (successiveMin_nonneg L_W KW j)).1 le_rfl
    refine successiveMin_le (successiveMin_nonneg L_W KW j)
      (hv.map' W.subtype (Submodule.ker_subtype W)) (fun r ↦ ?_) fun r ↦ ?_
    · have := (hvL r).1
      rwa [hLW_eq, ZLattice.mem_comap] at this
    · obtain ⟨w, hw, hwr⟩ := Set.mem_smul_set.1 (hvL r).2
      refine ⟨(w : E), ?_, ?_⟩
      · change w ∈ (KW : Set W) at hw
        rw [hKWcoe] at hw
        exact hw
      · change (W.subtype (successiveMin L_W KW j • w)) = W.subtype (v r)
        rw [hwr]
  exact le_antisymm hle hge

/-- **Upper bound of Henk's lattice-point counting theorem** (Theorem 1.5 of Henk 2002): for a
full discrete `ℤ`-lattice `L ⊆ E`, an origin-symmetric convex body `K` with `0 ∈ interior K`, and
`R > 0`,
`((L : Set E) ∩ R • K).ncard ≤
(2 * (1 + (finrank ℝ E : ℝ) ^ 2)) ^ finrank ℝ E * ∏ i, max 1 (R / successiveMin L K i)`. -/
theorem ncard_smul_inter_le_prod_max_one_div_successiveMin {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K)
    {R : ℝ} (hR : 0 < R) :
    (((L : Set E) ∩ R • (K : Set E)).ncard : ℝ) ≤
      (2 * (1 + (finrank ℝ E : ℝ) ^ 2)) ^ finrank ℝ E *
        ∏ i, max 1 (R / successiveMin L K i) := by
  classical
  have := ConvexBody.finiteDimensional_of_zero_mem_interior hK
  set d : ℕ := finrank ℝ E
  obtain ⟨a, ha, haL⟩ := exists_linearIndependent_gauge_eq_successiveMin L hK
  have hmono := monotone_successiveMin L hK
  let s : Finset (Fin d) := Finset.univ.filter fun i ↦ successiveMin L K i ≤ R
  set σ : ℕ := s.card
  have hσ_le : σ ≤ d := by
    simpa only [σ, s, Finset.card_univ, Fintype.card_fin] using Finset.card_filter_le Finset.univ
      (fun i : Fin d ↦ successiveMin L K i ≤ R)
  have hlt_iff : ∀ i : Fin d, (i : ℕ) < σ ↔ successiveMin L K i ≤ R := by
    intro i
    constructor
    · intro hi
      by_contra hnot
      rw [not_le] at hnot
      have hsub : s ⊆ Finset.Iio i := by
        intro j hj
        rw [Finset.mem_Iio]
        by_contra hji
        rw [not_lt] at hji
        have hjR := (Finset.mem_filter.1 hj).2
        have hle := hmono hji
        linarith
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hcard
      exact (not_le_of_gt hi) hcard
    · intro hi
      have hsub : Finset.Iic i ⊆ s := by
        intro j hj
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ j, (hmono (Finset.mem_Iic.1 hj)).trans hi⟩
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hcard
      exact Nat.lt_of_succ_le hcard
  have hfin : ((L : Set E) ∩ R • (K : Set E)).Finite := by
    rw [Set.inter_comm]
    exact AddSubgroup.finite_inter L.toAddSubgroup (K.isBounded.smul₀ R)
  have hprod_ge_one : 1 ≤ ∏ i : Fin d, max 1 (R / successiveMin L K i) :=
    Finset.one_le_prod₀ fun _ _ ↦ le_max_left _ _
  have hbase_ge_one : (1 : ℝ) ≤ 2 * (1 + (d : ℝ) ^ 2) := by nlinarith
  have hpow_ge_one : (1 : ℝ) ≤ (2 * (1 + (d : ℝ) ^ 2)) ^ d := one_le_pow₀ hbase_ge_one
  rcases Nat.eq_zero_or_pos σ with hσ0 | hσpos
  · have hsub0 : (L : Set E) ∩ R • (K : Set E) ⊆ ({0} : Set E) := by
      intro v ⟨hvL, hvK⟩
      rw [Set.mem_singleton_iff]
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · have : Subsingleton E := Module.finrank_zero_iff.1 hd0
        exact Subsingleton.elim v 0
      · have hgt : R < successiveMin L K ⟨0, hdpos⟩ := by
          rw [← not_le, ← hlt_iff]
          simp [hσ0]
        have hgv : gauge (K : Set E) v < successiveMin L K ⟨0, hdpos⟩ :=
          ((ConvexBody.gauge_le_iff_mem_smul hK hR).2 hvK).trans_lt hgt
        have hspan := mem_span_image_Iio_of_gauge_lt_successiveMin hK ha (fun i ↦ (haL i).1)
          (fun i ↦ (haL i).2.le) hvL hgv
        have hIio : Set.Iio (⟨0, hdpos⟩ : Fin d) = ∅ := by
          ext i
          simp [Fin.lt_def]
        rwa [hIio, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hspan
    have hncard1 : (((L : Set E) ∩ R • (K : Set E)).ncard : ℝ) ≤ 1 := by
      have : ((L : Set E) ∩ R • (K : Set E)).ncard ≤ ({0} : Set E).ncard :=
        Set.ncard_le_ncard hsub0 (Set.finite_singleton 0)
      rw [Set.ncard_singleton] at this
      exact_mod_cast this
    exact hncard1.trans (one_le_mul_of_one_le_of_one_le hpow_ge_one hprod_ge_one)
  -- Positive rank case `1 ≤ σ ≤ d`.
  let aσ : Fin σ → E := fun j ↦ a (Fin.castLE hσ_le j)
  let W : Submodule ℝ E := span ℝ (Set.range aσ)
  have haσ : LinearIndependent ℝ aσ := ha.comp _ (Fin.castLE_injective hσ_le)
  let aW : Fin σ → W := fun j ↦ ⟨aσ j, subset_span ⟨j, rfl⟩⟩
  have haW : LinearIndependent ℝ aW := by
    refine LinearIndependent.of_comp W.subtype ?_
    simpa [Function.comp_def, aW] using haσ
  have hspanW : span ℝ (Set.range aW) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
    obtain ⟨c, hc⟩ := hx
    refine ⟨c, Subtype.ext ?_⟩
    simpa [aW] using hc
  let bW_R : Basis (Fin σ) ℝ W := Basis.mk haW (by rw [hspanW])
  have hdimW : finrank ℝ W = σ := by
    rw [finrank_eq_card_basis bW_R, Fintype.card_fin]
  let L_W : Submodule ℤ W := ZLattice.comap ℝ L W.subtype
  have hdiscLW : DiscreteTopology L_W := ZLattice.instDiscreteTopologyComapSubtype L W
  have hlatLW : IsZLattice ℝ L_W := by
    refine ⟨eq_top_iff.2 ?_⟩
    rw [← hspanW]
    refine span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact (haL (Fin.castLE hσ_le j)).1
  let K_W : ConvexBody W :=
    { carrier := W.subtype ⁻¹' (K : Set E)
      convex' := K.convex.linear_preimage W.subtype
      isCompact' :=
        (Submodule.isClosed_of_finiteDimensional W).isClosedEmbedding_subtypeVal.isCompact_preimage
          K.isCompact
      nonempty' := ⟨0, by change (0 : E) ∈ (K : Set E); exact interior_subset hK⟩ }
  have hK_W_coe : (K_W : Set W) = W.subtype ⁻¹' (K : Set E) := rfl
  have hK_W_int : (0 : W) ∈ interior (K_W : Set W) := by
    rw [hK_W_coe]
    exact preimage_interior_subset_interior_preimage continuous_subtype_val hK
  have hK_W_symm : ∀ x ∈ K_W, -x ∈ K_W := fun x hx ↦ hsymm (x : E) hx
  have hlamW_eq : ∀ j : Fin (finrank ℝ W),
      successiveMin L_W K_W j = successiveMin L K (Fin.castLE (hdimW ▸ hσ_le) j) :=
    successiveMin_comap_subtype_eq L hK hK_W_coe hK_W_int rfl hσ_le hdimW aW haW
      (fun j ↦ (haL (Fin.castLE hσ_le j)).1) (fun j ↦ (haL (Fin.castLE hσ_le j)).2)
  -- Every lattice vector in `R • K` lies in `W`.
  have hsubW : ∀ v ∈ (L : Set E) ∩ R • (K : Set E), v ∈ W := by
    intro v ⟨hvL, hvK⟩
    have hgv : gauge (K : Set E) v ≤ R :=
      (ConvexBody.gauge_le_iff_mem_smul hK hR).2 hvK
    rcases eq_or_lt_of_le hσ_le with hEq | hlt
    · have htop : W = ⊤ := by
        have hdim_top : finrank ℝ W = finrank ℝ E := hdimW.trans hEq
        exact Submodule.eq_top_of_finrank_eq hdim_top
      rw [htop]
      exact Submodule.mem_top
    · let k₀ : Fin d := ⟨σ, hlt⟩
      have hk₀_gt : R < successiveMin L K k₀ := by
        rw [← not_le, ← hlt_iff]
        simp [k₀]
      have hspan := mem_span_image_Iio_of_gauge_lt_successiveMin hK ha (fun i ↦ (haL i).1)
        (fun i ↦ (haL i).2.le) hvL (hgv.trans_lt hk₀_gt)
      have himg : a '' Set.Iio k₀ = Set.range aσ := by
        ext x
        simp only [Set.mem_image, Set.mem_Iio, Fin.lt_def, Set.mem_range, k₀, aσ]
        exact ⟨fun ⟨i, hi, hix⟩ ↦ ⟨⟨i, hi⟩, hix⟩,
          fun ⟨j, hjx⟩ ↦ ⟨Fin.castLE hσ_le j, j.isLt, hjx⟩⟩
      simpa only [W, himg] using hspan
  -- Inject `L ∩ R • K` into `L_W ∩ R • K_W`.
  have hncard_le_W : ((L : Set E) ∩ R • (K : Set E)).ncard ≤
      ((L_W : Set W) ∩ R • (K_W : Set W)).ncard := by
    have hfinW : ((L_W : Set W) ∩ R • (K_W : Set W)).Finite := by
      rw [Set.inter_comm]
      exact AddSubgroup.finite_inter L_W.toAddSubgroup (K_W.isBounded.smul₀ R)
    have hinj : Set.InjOn (fun v : E ↦ if hv : v ∈ W then (⟨v, hv⟩ : W) else 0)
        ((L : Set E) ∩ R • (K : Set E)) := by
      intro x hx y hy hxy
      have hxw := hsubW x hx
      have hyw := hsubW y hy
      simp only [hxw, hyw, dite_true, Subtype.mk.injEq] at hxy
      exact hxy
    have himg : (fun v : E ↦ if hv : v ∈ W then (⟨v, hv⟩ : W) else 0) ''
        ((L : Set E) ∩ R • (K : Set E)) ⊆ (L_W : Set W) ∩ R • (K_W : Set W) := by
      rintro w ⟨v, hv, rfl⟩
      have hvw := hsubW v hv
      simp only [hvw, dite_true, Set.mem_inter_iff, SetLike.mem_coe]
      refine ⟨hv.1, ?_⟩
      obtain ⟨u, huK, hu_eq⟩ := Set.mem_smul_set.1 hv.2
      have huW : u ∈ W := by
        have hRuW : R • u ∈ W := hu_eq ▸ hvw
        have hsmul := W.smul_mem R⁻¹ hRuW
        rwa [smul_smul, inv_mul_cancel₀ hR.ne', one_smul] at hsmul
      refine ⟨⟨u, huW⟩, huK, Subtype.ext ?_⟩
      simpa using hu_eq
    rw [← hinj.ncard_image]
    exact Set.ncard_le_ncard himg hfinW
  -- Now apply Cassels' basis + fundamental domain packing + Minkowski's second theorem on `W`.
  let : MeasurableSpace W := borel W
  have : BorelSpace W := ⟨rfl⟩
  let μ : Measure W := Measure.addHaar
  have hK_W_abs : Absorbent ℝ (K_W : Set W) :=
    absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hK_W_int)
  obtain ⟨b, hb⟩ := exists_basis_mem_smul_successiveMin L_W hK_W_int hK_W_symm
  let B : Basis (Fin (finrank ℝ W)) ℝ W := b.ofZLatticeBasis ℝ L_W
  let F : Set W := ZSpan.fundamentalDomain B
  have hB_mem : ∀ i : Fin (finrank ℝ W), B i ∈
      (max 1 ((((i : ℕ) : ℝ) + 1) / 2) * successiveMin L_W K_W i) • (K_W : Set W) := by
    intro i
    simpa [B] using hb i
  -- Each `B i` has `K_W`-gauge at most `σ * R`, so `F ⊆ (σ ^ 2 * R) • K_W`.
  have hF_sub : F ⊆ (((σ : ℝ) ^ 2) * R) • (K_W : Set W) := by
    have hσ2R : 0 < ((σ : ℝ) ^ 2) * R := by positivity
    intro x hxF
    rw [← ConvexBody.gauge_le_iff_mem_smul hK_W_int hσ2R]
    have hx_repr : x = ∑ i, B.repr x i • B i := (B.sum_repr x).symm
    rw [hx_repr]
    have hle_sum : gauge (K_W : Set W) (∑ i, B.repr x i • B i) ≤
        ∑ i, gauge (K_W : Set W) (B.repr x i • B i) :=
      gauge_sum_le K_W.convex hK_W_abs Finset.univ _
    have hterm : ∀ i : Fin (finrank ℝ W),
        gauge (K_W : Set W) (B.repr x i • B i) ≤ (σ : ℝ) * R := by
      intro i
      have hbi_pos : 0 < max 1 ((((i : ℕ) : ℝ) + 1) / 2) * successiveMin L_W K_W i :=
        mul_pos (lt_max_of_lt_left one_pos) (successiveMin_pos L_W hK_W_int i)
      have hbi_gauge : gauge (K_W : Set W) (B i) ≤
          max 1 ((((i : ℕ) : ℝ) + 1) / 2) * successiveMin L_W K_W i :=
        (ConvexBody.gauge_le_iff_mem_smul hK_W_int hbi_pos).2 (hB_mem i)
      have hmax_le : max 1 ((((i : ℕ) : ℝ) + 1) / 2) ≤ (σ : ℝ) := by
        have hiσ : (i : ℕ) + 1 ≤ σ := hdimW ▸ i.isLt
        have h1σ : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσpos
        have h2σ : ((((i : ℕ) : ℝ) + 1) / 2) ≤ (σ : ℝ) := by
          have : (((i : ℕ) : ℝ) + 1) ≤ (σ : ℝ) := by exact_mod_cast hiσ
          linarith
        exact max_le h1σ h2σ
      have hlam_le : successiveMin L_W K_W i ≤ R := by
        rw [hlamW_eq i, ← hlt_iff]
        simpa [hdimW] using i.isLt
      have hbi_le : gauge (K_W : Set W) (B i) ≤ (σ : ℝ) * R :=
        hbi_gauge.trans (mul_le_mul hmax_le hlam_le (successiveMin_nonneg _ _ _) (by positivity))
      have hri := (ZSpan.mem_fundamentalDomain B).1 hxF i
      have hbal : Balanced ℝ (K_W : Set W) :=
        (balanced_iff_neg_mem K_W.convex).2 hK_W_symm
      rw [gauge_smul hbal, Real.norm_eq_abs, abs_of_nonneg hri.1]
      exact (mul_le_mul_of_nonneg_right hri.2.le (gauge_nonneg _)).trans
        (by rw [one_mul]; exact hbi_le)
    calc gauge (K_W : Set W) (∑ i, B.repr x i • B i)
        ≤ ∑ i, gauge (K_W : Set W) (B.repr x i • B i) := hle_sum
      _ ≤ ∑ _i : Fin (finrank ℝ W), (σ : ℝ) * R := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((σ : ℝ) ^ 2) * R := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdimW, nsmul_eq_mul]
          ring
  -- Disjoint translates `(v : W) +ᵥ F` for `v ∈ L_W ∩ R • K_W` lie inside `((1 + σ^2) * R) • K_W`.
  have hfinW : ((L_W : Set W) ∩ R • (K_W : Set W)).Finite := by
    rw [Set.inter_comm]
    exact AddSubgroup.finite_inter L_W.toAddSubgroup (K_W.isBounded.smul₀ R)
  set S_W : Finset W := hfinW.toFinset
  have hcov_pos : 0 < ZLattice.covolume L_W μ := ZLattice.covolume_pos L_W μ
  have hF_meas : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet B
  have hF_vol : μ.real F = ZLattice.covolume L_W μ :=
    (ZLattice.covolume_eq_measure_fundamentalDomain L_W μ
      (ZLattice.isAddFundamentalDomain b μ)).symm
  have hdisj : (S_W : Set W).PairwiseDisjoint (fun v ↦ v +ᵥ F) := by
    intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint (v₁ +ᵥ F) (v₂ +ᵥ F)
    rw [Set.disjoint_left]
    rintro x ⟨y₁, hy₁, hy₁_eq⟩ ⟨y₂, hy₂, hy₂_eq⟩
    have hv₁L : v₁ ∈ span ℤ (Set.range B) := by
      rw [b.ofZLatticeBasis_span ℝ]
      exact (hfinW.mem_toFinset.1 hv₁).1
    have hv₂L : v₂ ∈ span ℤ (Set.range B) := by
      rw [b.ofZLatticeBasis_span ℝ]
      exact (hfinW.mem_toFinset.1 hv₂).1
    have hx₁ : x - v₁ ∈ F := by
      have : x - v₁ = y₁ := by
        dsimp only at hy₁_eq
        rw [← hy₁_eq, vadd_eq_add, add_sub_cancel_left]
      rwa [this]
    have hx₂ : x - v₂ ∈ F := by
      have : x - v₂ = y₂ := by
        dsimp only at hy₂_eq
        rw [← hy₂_eq, vadd_eq_add, add_sub_cancel_left]
      rwa [this]
    exact hne (ZSpan.eq_of_sub_mem_fundamentalDomain B hv₁L hv₂L hx₁ hx₂)
  have hunion_sub : (⋃ v ∈ S_W, v +ᵥ F) ⊆ ((1 + (σ : ℝ) ^ 2) * R) • (K_W : Set W) := by
    rintro x hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨v, hvS, y, hyF, rfl⟩ := hx
    have hvK : v ∈ R • (K_W : Set W) := (hfinW.mem_toFinset.1 hvS).2
    have hyK : y ∈ (((σ : ℝ) ^ 2) * R) • (K_W : Set W) := hF_sub hyF
    have h1σ2R : 0 < (1 + (σ : ℝ) ^ 2) * R := by positivity
    rw [← ConvexBody.gauge_le_iff_mem_smul hK_W_int h1σ2R]
    have hv_g : gauge (K_W : Set W) v ≤ R :=
      (ConvexBody.gauge_le_iff_mem_smul hK_W_int hR).2 hvK
    have hy_g : gauge (K_W : Set W) y ≤ ((σ : ℝ) ^ 2) * R :=
      (ConvexBody.gauge_le_iff_mem_smul hK_W_int (by positivity : 0 < ((σ : ℝ) ^ 2) * R)).2 hyK
    calc gauge (K_W : Set W) (v +ᵥ y)
        = gauge (K_W : Set W) (v + y) := rfl
      _ ≤ gauge (K_W : Set W) v + gauge (K_W : Set W) y :=
          gauge_add_le K_W.convex hK_W_abs v y
      _ ≤ R + ((σ : ℝ) ^ 2) * R := add_le_add hv_g hy_g
      _ = (1 + (σ : ℝ) ^ 2) * R := by ring
  have hmeas_pack : (S_W.card : ℝ) * ZLattice.covolume L_W μ ≤
      ((1 + (σ : ℝ) ^ 2) * R) ^ σ * μ.real (K_W : Set W) := by
    have hENN : (S_W.card : ENNReal) * μ F ≤ μ (((1 + (σ : ℝ) ^ 2) * R) • (K_W : Set W)) := by
      have hbi : μ (⋃ v ∈ S_W, v +ᵥ F) = ∑ v ∈ S_W, μ (v +ᵥ F) :=
        measure_biUnion_finset hdisj fun v _ ↦ hF_meas.const_vadd v
      calc (S_W.card : ENNReal) * μ F = ∑ _v ∈ S_W, μ F := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ v ∈ S_W, μ (v +ᵥ F) := Finset.sum_congr rfl fun v _ ↦ (measure_vadd μ v F).symm
        _ = μ (⋃ v ∈ S_W, v +ᵥ F) := hbi.symm
        _ ≤ μ (((1 + (σ : ℝ) ^ 2) * R) • (K_W : Set W)) := measure_mono hunion_sub
    have hsmul_top : μ (((1 + (σ : ℝ) ^ 2) * R) • (K_W : Set W)) ≠ ⊤ :=
      (K_W.isCompact.smul ((1 + (σ : ℝ) ^ 2) * R)).measure_lt_top.ne
    have hreal := ENNReal.toReal_mono hsmul_top hENN
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def, hF_vol,
      Measure.addHaar_smul_of_nonneg μ (by positivity : 0 ≤ (1 + (σ : ℝ) ^ 2) * R),
      hdimW, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hreal
    exact hreal
  have hmink : (∏ i, successiveMin L_W K_W i) * μ.real (K_W : Set W) ≤
      2 ^ σ * ZLattice.covolume L_W μ := by
    have h := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L_W μ hK_W_symm
    rwa [← hdimW]
  have hcomb_cov : (S_W.card : ℝ) * ZLattice.covolume L_W μ * (∏ j, successiveMin L_W K_W j) ≤
      (2 * (1 + (σ : ℝ) ^ 2)) ^ σ * R ^ σ * ZLattice.covolume L_W μ := by
    have hprod_nn : 0 ≤ ∏ j, successiveMin L_W K_W j :=
      Finset.prod_nonneg fun j _ ↦ successiveMin_nonneg _ _ _
    have h1 := mul_le_mul_of_nonneg_right hmeas_pack hprod_nn
    calc (S_W.card : ℝ) * ZLattice.covolume L_W μ * (∏ j, successiveMin L_W K_W j)
        ≤ ((1 + (σ : ℝ) ^ 2) * R) ^ σ * μ.real (K_W : Set W) *
            (∏ j, successiveMin L_W K_W j) := h1
      _ = ((1 + (σ : ℝ) ^ 2) * R) ^ σ *
            ((∏ j, successiveMin L_W K_W j) * μ.real (K_W : Set W)) := by ring
      _ ≤ ((1 + (σ : ℝ) ^ 2) * R) ^ σ * (2 ^ σ * ZLattice.covolume L_W μ) :=
          mul_le_mul_of_nonneg_left hmink (by positivity)
      _ = (2 * (1 + (σ : ℝ) ^ 2)) ^ σ * R ^ σ * ZLattice.covolume L_W μ := by
          rw [mul_pow, mul_pow]
          ring
  have hSW_le : (S_W.card : ℝ) * (∏ j, successiveMin L_W K_W j) ≤
      (2 * (1 + (σ : ℝ) ^ 2)) ^ σ * R ^ σ := by
    refine le_of_mul_le_mul_right ?_ hcov_pos
    calc (S_W.card : ℝ) * (∏ j, successiveMin L_W K_W j) * ZLattice.covolume L_W μ
        = (S_W.card : ℝ) * ZLattice.covolume L_W μ * (∏ j, successiveMin L_W K_W j) := by ring
      _ ≤ (2 * (1 + (σ : ℝ) ^ 2)) ^ σ * R ^ σ * ZLattice.covolume L_W μ := hcomb_cov
  have hprodW_pos : 0 < ∏ j, successiveMin L_W K_W j :=
    Finset.prod_pos fun j _ ↦ successiveMin_pos L_W hK_W_int j
  have hSW_div : (S_W.card : ℝ) ≤ (2 * (1 + (σ : ℝ) ^ 2)) ^ σ *
      (R ^ σ / ∏ j, successiveMin L_W K_W j) := by
    rw [← mul_div_assoc, le_div_iff₀ hprodW_pos]
    exact hSW_le
  have hR_div_eq : R ^ σ / ∏ j, successiveMin L_W K_W j =
      ∏ j : Fin (finrank ℝ W), (R / successiveMin L_W K_W j) := by
    have hRpow : R ^ σ = ∏ _j : Fin (finrank ℝ W), R := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hdimW]
    rw [hRpow, ← Finset.prod_div_distrib]
  have hprodW_le : ∏ j : Fin (finrank ℝ W), (R / successiveMin L_W K_W j) ≤
      ∏ i : Fin d, max 1 (R / successiveMin L K i) := by
    let e : Fin (finrank ℝ W) ↪ Fin d :=
      { toFun := Fin.castLE (hdimW ▸ hσ_le)
        inj' := Fin.castLE_injective _ }
    have hprod_sub : ∏ j : Fin (finrank ℝ W), (R / successiveMin L_W K_W j) =
        ∏ j : Fin (finrank ℝ W), (R / successiveMin L K (e j)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hlamW_eq j]
      rfl
    rw [hprod_sub]
    have hprod_img : ∏ j : Fin (finrank ℝ W), (R / successiveMin L K (e j)) ≤
        ∏ i ∈ Finset.univ.map e, max 1 (R / successiveMin L K i) := by
      rw [Finset.prod_map]
      refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ le_max_right _ _
      exact div_nonneg hR.le (successiveMin_nonneg L K _)
    refine hprod_img.trans ?_
    rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.map e))]
    exact le_mul_of_one_le_left
      (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_left _ _))
      (Finset.one_le_prod₀ fun _ _ ↦ le_max_left _ _)
  have hpow_σ_le : (2 * (1 + (σ : ℝ) ^ 2)) ^ σ ≤ (2 * (1 + (d : ℝ) ^ 2)) ^ d := by
    have hσd : (σ : ℝ) ≤ d := by exact_mod_cast hσ_le
    have hbase : 2 * (1 + (σ : ℝ) ^ 2) ≤ 2 * (1 + (d : ℝ) ^ 2) := by nlinarith
    have h1 : (2 * (1 + (σ : ℝ) ^ 2)) ^ σ ≤ (2 * (1 + (d : ℝ) ^ 2)) ^ σ :=
      pow_le_pow_left₀ (by positivity) hbase σ
    have h2 : (2 * (1 + (d : ℝ) ^ 2)) ^ σ ≤ (2 * (1 + (d : ℝ) ^ 2)) ^ d :=
      pow_le_pow_right₀ hbase_ge_one hσ_le
    exact h1.trans h2
  calc (((L : Set E) ∩ R • (K : Set E)).ncard : ℝ)
      ≤ (((L_W : Set W) ∩ R • (K_W : Set W)).ncard : ℝ) := by exact_mod_cast hncard_le_W
    _ = (S_W.card : ℝ) := by rw [Set.ncard_eq_toFinset_card _ hfinW]
    _ ≤ (2 * (1 + (σ : ℝ) ^ 2)) ^ σ * ∏ j, (R / successiveMin L_W K_W j) := by
        rwa [← hR_div_eq]
    _ ≤ (2 * (1 + (d : ℝ) ^ 2)) ^ d * ∏ i, max 1 (R / successiveMin L K i) :=
        mul_le_mul hpow_σ_le hprodW_le (Finset.prod_nonneg fun _ _ ↦
          div_nonneg hR.le (successiveMin_nonneg _ _ _)) (by positivity)

/-- **Two-sided closed-ball lattice-point count** (Henk Theorem 1.5 for unit closed balls): for a
full discrete `ℤ`-lattice `L` in a finite-dimensional real normed space `E` and `R > 0`,
`(max 1 (finrank ℝ E : ℝ)) ^ (-(finrank ℝ E : ℤ)) * ∏ i, max 1 (R / λ_i) ≤
((L : Set E) ∩ Metric.closedBall 0 R).ncard ≤
(2 * (1 + (finrank ℝ E : ℝ) ^ 2)) ^ finrank ℝ E * ∏ i, max 1 (R / λ_i)`,
where `λ_i = successiveMin L (ConvexBody.closedBall 0 zero_le_one) i`. -/
theorem ncard_inter_closedBall_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {R : ℝ} (hR : 0 < R) :
    (max 1 (finrank ℝ E : ℝ)) ^ (-(finrank ℝ E : ℤ)) *
        ∏ i, max 1 (R / successiveMin L (ConvexBody.closedBall (0 : E) 1 zero_le_one) i) ≤
      (((L : Set E) ∩ Metric.closedBall 0 R).ncard : ℝ) ∧
    (((L : Set E) ∩ Metric.closedBall 0 R).ncard : ℝ) ≤
      (2 * (1 + (finrank ℝ E : ℝ) ^ 2)) ^ finrank ℝ E *
        ∏ i, max 1 (R / successiveMin L (ConvexBody.closedBall (0 : E) 1 zero_le_one) i) := by
  let B₁ : ConvexBody E := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have hB₁_int : (0 : E) ∈ interior (B₁ : Set E) :=
    ConvexBody.zero_mem_interior_closedBall_of_pos zero_lt_one
  have hB₁_symm : ∀ x ∈ B₁, -x ∈ B₁ := fun _ hx ↦ ConvexBody.neg_mem_closedBall zero_le_one hx
  have hsmul : R • (B₁ : Set E) = Metric.closedBall (0 : E) R := by
    rw [ConvexBody.coe_closedBall]
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne']
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.2 hR.le), inv_mul_le_iff₀ hR, mul_one]
  rw [← hsmul]
  exact ⟨prod_max_one_div_successiveMin_le_ncard_smul_inter L hB₁_int hB₁_symm hR,
    ncard_smul_inter_le_prod_max_one_div_successiveMin L hB₁_int hB₁_symm hR⟩

/-- **Two-sided sup-norm box lattice-point count**: for a finite index type `ι`, a full discrete
`ℤ`-lattice `L ⊆ (ι → ℝ)`, and `R > 0`, the number of lattice points in the sup-norm box
`[-R, R]^ι` satisfies
`(max 1 (Fintype.card ι : ℝ)) ^ (-(Fintype.card ι : ℤ)) * ∏ i, max 1 (R / λ_i) ≤
((L : Set (ι → ℝ)) ∩ Set.pi Set.univ fun _ ↦ Set.Icc (-R) R).ncard ≤
(2 * (1 + (Fintype.card ι : ℝ) ^ 2)) ^ Fintype.card ι * ∏ i, max 1 (R / λ_i)`,
where `λ_i = successiveMin L (ConvexBody.closedBall 0 zero_le_one) i`. -/
theorem ncard_inter_pi_Icc_bounds {ι : Type*} [Fintype ι] (L : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L] [IsZLattice ℝ L] {R : ℝ} (hR : 0 < R) :
    (max 1 (Fintype.card ι : ℝ)) ^ (-(Fintype.card ι : ℤ)) *
        ∏ i, max 1 (R / successiveMin L (ConvexBody.closedBall (0 : ι → ℝ) 1 zero_le_one) i) ≤
      (((L : Set (ι → ℝ)) ∩ Set.pi Set.univ fun _ ↦ Set.Icc (-R) R).ncard : ℝ) ∧
    (((L : Set (ι → ℝ)) ∩ Set.pi Set.univ fun _ ↦ Set.Icc (-R) R).ncard : ℝ) ≤
      (2 * (1 + (Fintype.card ι : ℝ) ^ 2)) ^ Fintype.card ι *
        ∏ i, max 1 (R / successiveMin L (ConvexBody.closedBall (0 : ι → ℝ) 1 zero_le_one) i) := by
  have hball : Metric.closedBall (0 : ι → ℝ) R = Set.pi Set.univ fun _ : ι ↦ Set.Icc (-R) R := by
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le,
      Real.norm_eq_abs, abs_le, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  have hfin : finrank ℝ (ι → ℝ) = Fintype.card ι := finrank_fintype_fun_eq_card ℝ
  simpa only [hball, hfin] using ncard_inter_closedBall_bounds L hR

end SuccessiveMinimaCount

section Witnesses

/-- **Positive planar lattice-point counting witness**: for the standard integer lattice
`ℤ² = span ℤ (range (Pi.basisFun ℝ (Fin 2)))` in `Fin 2 → ℝ`, the closed sup-norm box
`[-1, 1]²` contains exactly `9` lattice points (`{-1, 0, 1}²`). -/
theorem ncard_stdPiLattice2_inter_pi_Icc :
    ((Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) : Set (Fin 2 → ℝ)) ∩
      Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1).ncard = 9 := by
  classical
  let L : Submodule ℤ (Fin 2 → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))
  let box : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1
  let f : (Fin 2 → Fin 3) → (Fin 2 → ℝ) := fun c i ↦ ((c i : ℤ) - 1 : ℝ)
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ h
    ext i
    have hi : ((c₁ i : ℤ) - 1 : ℝ) = ((c₂ i : ℤ) - 1 : ℝ) := congrFun h i
    have hiZ : (c₁ i : ℤ) = (c₂ i : ℤ) := by
      have : ((c₁ i : ℤ) - 1 : ℤ) = ((c₂ i : ℤ) - 1 : ℤ) := by exact_mod_cast hi
      linarith
    have hiN : (c₁ i : ℕ) = (c₂ i : ℕ) := by exact_mod_cast hiZ
    exact hiN
  have himg : f '' Set.univ = (L : Set (Fin 2 → ℝ)) ∩ box := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_inter_iff, SetLike.mem_coe,
      Set.mem_pi, Set.mem_Icc, true_implies, f, L, box]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨(Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ _ |>.2 fun i ↦ ?_, fun i ↦ ?_⟩
      · exact ⟨(c i : ℤ) - 1, by simp⟩
      · have hc : (c i : ℕ) ≤ 2 := Nat.le_of_lt_succ (c i).isLt
        have h0 : (-1 : ℝ) ≤ ((c i : ℤ) - 1 : ℝ) := by
          have : (0 : ℤ) ≤ (c i : ℤ) := Int.natCast_nonneg _
          exact_mod_cast (by omega : (-1 : ℤ) ≤ (c i : ℤ) - 1)
        have h1 : ((c i : ℤ) - 1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : (c i : ℤ) - 1 ≤ 1)
        exact ⟨h0, h1⟩
    · rintro ⟨hxL, hxbox⟩
      have hxrep := ((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ x).1 hxL
      choose z hz using hxrep
      have hz_bdd : ∀ i : Fin 2, (-1 : ℤ) ≤ z i ∧ z i ≤ 1 := fun i ↦ by
        have hxi : x i = (z i : ℝ) := by simpa using (hz i).symm
        obtain ⟨hlo, hhi⟩ := hxbox i
        rw [hxi] at hlo hhi
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      refine ⟨fun i ↦ ⟨(z i + 1).toNat, by obtain ⟨hlo, hhi⟩ := hz_bdd i; omega⟩, funext fun i ↦ ?_⟩
      obtain ⟨hlo, hhi⟩ := hz_bdd i
      have hzi : x i = (z i : ℝ) := by simpa using (hz i).symm
      rw [hzi]
      exact_mod_cast (by omega : (((z i + 1).toNat : ℤ) - 1) = z i)
  rw [← himg, hf_inj.injOn.ncard_image, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]
  norm_num

/-- **Necessity of origin-symmetry in lattice doubling**: for `L = ℤ ⊆ ℝ` and the non-symmetric
convex compact interval `K = [1/3, 2/3]`, `L ∩ K = ∅` while `L ∩ 2 • K = {1}`, showing that
origin-symmetry cannot be omitted from `ZLattice.ncard_smul_inter_le_of_convex_symm`. -/
theorem exists_not_ncard_smul_inter_le_without_symm :
    ∃ (L : Submodule ℤ ℝ) (_ : DiscreteTopology L) (K : Set ℝ) (_ : Convex ℝ K) (C : ℝ),
      1 ≤ C ∧ ((L : Set ℝ) ∩ C • K).Finite ∧
      ¬ (((L : Set ℝ) ∩ C • K).ncard ≤
        (Nat.ceil (2 * C)) ^ finrank ℝ ℝ * ((L : Set ℝ) ∩ K).ncard) := by
  let b1 : Basis Unit ℝ ℝ := Basis.singleton Unit ℝ
  let L1 : Submodule ℤ ℝ := Submodule.span ℤ (Set.range b1)
  have hdisc : DiscreteTopology L1 := inferInstance
  let K : Set ℝ := Set.Icc (1 / 3 : ℝ) (2 / 3 : ℝ)
  have hKc : Convex ℝ K := convex_Icc _ _
  have hL1_eq : (L1 : Set ℝ) = Set.range ((↑) : ℤ → ℝ) := by
    ext x
    simp only [L1, SetLike.mem_coe, b1.mem_span_iff_repr_mem ℤ, Set.mem_range]
    exact ⟨fun h ↦ by simpa [b1] using h default, fun ⟨m, hm⟩ _ ↦ ⟨m, by simpa [b1] using hm⟩⟩
  have hinter1 : (L1 : Set ℝ) ∩ K = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxL, hlo, hhi⟩
    obtain ⟨m, rfl⟩ := hL1_eq ▸ hxL
    have hm0 : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℝ) < m)
    have hm1 : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    omega
  have h2K : (2 : ℝ) • K = Set.Icc (2 / 3 : ℝ) (4 / 3 : ℝ) := by
    ext x
    simp only [Set.mem_smul_set, smul_eq_mul, Set.mem_Icc, K]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨x / 2, ⟨by linarith, by linarith⟩, by ring⟩
  have h1mem : (1 : ℝ) ∈ (L1 : Set ℝ) ∩ (2 : ℝ) • K := by
    rw [hL1_eq, h2K]
    exact ⟨⟨1, by norm_num⟩, by norm_num, by norm_num⟩
  have hfin2 : ((L1 : Set ℝ) ∩ (2 : ℝ) • K).Finite := by
    rw [Set.inter_comm, h2K]
    exact AddSubgroup.finite_inter L1.toAddSubgroup (Metric.isBounded_Icc _ _)
  refine ⟨L1, hdisc, K, hKc, 2, by norm_num, hfin2, ?_⟩
  rw [hinter1, Set.ncard_empty, mul_zero, Nat.le_zero]
  exact ((Set.ncard_pos hfin2).2 ⟨1, h1mem⟩).ne'

/-- **Necessity of convexity in lattice doubling**: for `L = ℤ ⊆ ℝ` and the bounded
origin-symmetric set `K = {-3/2, -1/2, 0, 1/2, 3/2}` containing `0`, `L ∩ K = {0}` has
cardinality `1`, whereas `L ∩ 2 • K = {-3, -1, 0, 1, 3}` has cardinality `5 > 4 = ⌈2 * 2⌉^1 * 1`,
showing that convexity cannot be omitted from `ZLattice.ncard_smul_inter_le_of_convex_symm`. -/
theorem exists_not_ncard_smul_inter_le_without_convex :
    ∃ (L : Submodule ℤ ℝ) (_ : DiscreteTopology L) (K : Set ℝ)
      (_ : (0 : ℝ) ∈ K) (_ : ∀ x ∈ K, -x ∈ K) (C : ℝ),
      1 ≤ C ∧ ((L : Set ℝ) ∩ C • K).Finite ∧
      ¬ (((L : Set ℝ) ∩ C • K).ncard ≤
        (Nat.ceil (2 * C)) ^ finrank ℝ ℝ * ((L : Set ℝ) ∩ K).ncard) := by
  let b1 : Basis Unit ℝ ℝ := Basis.singleton Unit ℝ
  let L1 : Submodule ℤ ℝ := Submodule.span ℤ (Set.range b1)
  have hdisc : DiscreteTopology L1 := inferInstance
  let K : Set ℝ := {-3 / 2, -1 / 2, 0, 1 / 2, 3 / 2}
  have hK0 : (0 : ℝ) ∈ K := by simp [K]
  have hKs : ∀ x ∈ K, -x ∈ K := by
    intro x hx
    simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hL1_eq : (L1 : Set ℝ) = Set.range ((↑) : ℤ → ℝ) := by
    ext x
    simp only [L1, SetLike.mem_coe, b1.mem_span_iff_repr_mem ℤ, Set.mem_range]
    exact ⟨fun h ↦ by simpa [b1] using h default, fun ⟨m, hm⟩ _ ↦ ⟨m, by simpa [b1] using hm⟩⟩
  have hinter1 : (L1 : Set ℝ) ∩ K = {0} := by
    ext x
    simp only [hL1_eq, Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff,
      K, Set.mem_insert_iff]
    constructor
    · rintro ⟨⟨m, rfl⟩, hm⟩
      rcases hm with h | h | h | h | h
      · exfalso; have h2 : (2 : ℤ) * m = -3 := by exact_mod_cast (by linarith : (2 : ℝ) * m = -3)
        omega
      · exfalso; have h2 : (2 : ℤ) * m = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * m = -1)
        omega
      · exact h
      · exfalso; have h2 : (2 : ℤ) * m = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * m = 1)
        omega
      · exfalso; have h2 : (2 : ℤ) * m = 3 := by exact_mod_cast (by linarith : (2 : ℝ) * m = 3)
        omega
    · rintro rfl
      exact ⟨⟨0, by norm_num⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  have h2K : (2 : ℝ) • K = {-3, -1, 0, 1, 3} := by
    ext x
    simp only [Set.mem_smul_set, smul_eq_mul, K, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨-3 / 2, Or.inl rfl, by norm_num⟩
      · exact ⟨-1 / 2, Or.inr (Or.inl rfl), by norm_num⟩
      · exact ⟨0, Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩
      · exact ⟨1 / 2, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by norm_num⟩
      · exact ⟨3 / 2, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by norm_num⟩
  have hinter2 : (L1 : Set ℝ) ∩ (2 : ℝ) • K = {-3, -1, 0, 1, 3} := by
    rw [h2K, Set.inter_eq_right]
    rintro x (rfl | rfl | rfl | rfl | rfl) <;> rw [hL1_eq]
    · exact ⟨-3, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨3, by norm_num⟩
  have hfin2 : ((L1 : Set ℝ) ∩ (2 : ℝ) • K).Finite := by
    rw [hinter2]
    exact Set.toFinite _
  refine ⟨L1, hdisc, K, hK0, hKs, 2, by norm_num, hfin2, ?_⟩
  rw [hinter1, hinter2, Set.ncard_singleton, finrank_self, pow_one, mul_one]
  have hceil4 : Nat.ceil (2 * (2 : ℝ)) = 4 := by
    have : (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) := by norm_num
    rw [this, Nat.ceil_natCast]
  rw [hceil4]
  have hcard5 : ({(-3 : ℝ), -1, 0, 1, 3} : Set ℝ).ncard = 5 := by
    rw [Set.ncard_insert_of_notMem (by norm_num), Set.ncard_insert_of_notMem (by norm_num),
      Set.ncard_insert_of_notMem (by norm_num), Set.ncard_insert_of_notMem (by norm_num),
      Set.ncard_singleton]
  omega

end Witnesses

end ZLattice
