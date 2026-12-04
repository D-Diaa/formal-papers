module

public import PaperLib.Combinatorics.Additive.FreimanRuzsa
import PaperLib.NumberTheory.GeometryOfNumbers.LatticeCounting
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Properness Reduction for Symmetric Generalized Arithmetic Progressions

This module proves Bilu's properness-reduction theorem for symmetric generalized arithmetic
progressions on $\mathbb{Z}$ (`Finset.exists_proper_symmGeneralizedAP_superset`) under standard
Lean axioms, using quotient lattices, Cassels bases, Henk lattice-point counting, and
Minkowski's second theorem.
-/

public section

open Filter Finset
open scoped BigOperators Pointwise Topology

namespace Finset

section PropernessReduction

/-- Determinant of a matrix that is diagonal outside column `k`. -/
private lemma det_diag_except_col {n : ℕ} (k : Fin n) (d : Fin n → ℝ) (c : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n ↦ if j = k then c i else if i = j then d j else 0).det =
      c k * ∏ j ∈ Finset.univ.erase k, d j := by
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if j = k then c i else if i = j then d j else 0
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, Equiv.Perm.coe_one, id_eq]
    have h0 := (Finset.insert_erase (Finset.mem_univ k)).symm
    conv_lhs => rw [h0, Finset.prod_insert (Finset.notMem_erase _ _)]
    have h1 : (1 : ℤˣ) • (M k k * ∏ x ∈ Finset.univ.erase k, M x x) =
        M k k * ∏ x ∈ Finset.univ.erase k, M x x := one_smul _ _
    rw [h1]
    refine congrArg₂ (· * ·) (by simp [M]) (Finset.prod_congr rfl fun j hj ↦ ?_)
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [M, hjk]
  · intro σ _ hσ
    have hex : ∃ j : Fin n, j ≠ k ∧ σ j ≠ j := by
      by_contra hall
      push Not at hall
      apply hσ
      ext i
      simp only [Equiv.Perm.coe_one, id_eq]
      by_cases hik : i = k
      · subst hik
        by_contra hne_val
        have hne : σ i ≠ i := fun h ↦ hne_val (congrArg Fin.val h)
        have h1 : σ (σ i) = σ i := hall (σ i) hne
        exact hne (σ.injective h1)
      · exact congrArg Fin.val (hall i hik)
    rcases hex with ⟨j, hjk, hσj⟩
    have hzero : ∏ i : Fin n, M (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [M, hjk, hσj])
    rw [hzero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Given a full discrete `ℤ`-lattice `L` in a finite-dimensional real normed space `E` and an
origin-symmetric convex body `K` with `0 ∈ interior K`, there exists a rank `σ ≤ finrank ℝ E`,
vectors `b : Fin σ → E` in `L`, and radii `N : Fin σ → ℕ` such that every `y ∈ L ∩ K` is an
integer combination `∑ j, c j • b j` with `|c j| ≤ N j`, and
`∏ j, (2 * N j + 1) ≤ C(finrank ℝ E) * ((L : Set E) ∩ K).ncard`. -/
private lemma exists_lattice_box_cover_of_convexBody {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hsymm : ∀ x ∈ K, -x ∈ K) :
    ∃ (σ : ℕ) (b : Fin σ → E) (N : Fin σ → ℕ),
      σ ≤ Module.finrank ℝ E ∧
      (∀ j, b j ∈ L) ∧
      (∀ y ∈ (L : Set E) ∩ (K : Set E),
        ∃ c : Fin σ → ℤ, (∀ j, -(N j : ℤ) ≤ c j ∧ c j ≤ N j) ∧ ∑ j, c j • b j = y) ∧
      (∏ j : Fin σ, (2 * (N j : ℝ) + 1)) ≤
        ((3 * 2 ^ Module.finrank ℝ E *
            ((max 1 (Module.finrank ℝ E : ℝ)) ^ (2 * Module.finrank ℝ E))) ^
              Module.finrank ℝ E) *
          (max 1 (Module.finrank ℝ E : ℝ)) ^ Module.finrank ℝ E *
          (((L : Set E) ∩ (K : Set E)).ncard : ℝ) := by
  classical
  set m : ℕ := Module.finrank ℝ E
  have hfin : ((L : Set E) ∩ (K : Set E)).Finite := by
    have h1 : ((L : Set E) ∩ (1 : ℝ) • (K : Set E)).Finite := by
      rw [Set.inter_comm]
      exact AddSubgroup.finite_inter L.toAddSubgroup (K.isBounded.smul₀ 1)
    simpa using h1
  have h0_mem : (0 : E) ∈ (L : Set E) ∩ (K : Set E) := ⟨L.zero_mem, interior_subset hK⟩
  have hcard_ge_one : (1 : ℝ) ≤ (((L : Set E) ∩ (K : Set E)).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos hfin).mpr ⟨0, h0_mem⟩
  obtain ⟨a, ha, haL⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin L hK
  have hmono := ZLattice.monotone_successiveMin L hK
  let s : Finset (Fin m) := Finset.univ.filter fun i ↦ ZLattice.successiveMin L K i ≤ 1
  set σ : ℕ := s.card
  have hσ_le : σ ≤ m := by
    simpa only [σ, s, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le Finset.univ (fun i : Fin m ↦ ZLattice.successiveMin L K i ≤ 1)
  have hlt_iff : ∀ i : Fin m, (i : ℕ) < σ ↔ ZLattice.successiveMin L K i ≤ 1 := by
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
        have hj1 := (Finset.mem_filter.mp hj).2
        have hle := hmono hji
        linarith
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hcard
      exact (not_le_of_gt hi) hcard
    · intro hi
      have hsub : Finset.Iic i ⊆ s := by
        intro j hj
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ j, (hmono (Finset.mem_Iic.mp hj)).trans hi⟩
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hcard
      exact Nat.lt_of_succ_le hcard
  have hC_ge_one :
      (1 : ℝ) ≤
        ((3 * 2 ^ m * ((max 1 (m : ℝ)) ^ (2 * m))) ^ m) * (max 1 (m : ℝ)) ^ m := by
    have hm1 : (1 : ℝ) ≤ max 1 (m : ℝ) := le_max_left _ _
    have hpow1 : (1 : ℝ) ≤ (max 1 (m : ℝ)) ^ (2 * m) := one_le_pow₀ hm1
    have hpow2 : (1 : ℝ) ≤ (max 1 (m : ℝ)) ^ m := one_le_pow₀ hm1
    have hbase : (1 : ℝ) ≤ 3 * 2 ^ m * (max 1 (m : ℝ)) ^ (2 * m) := by
      have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      nlinarith
    have hpow3 : (1 : ℝ) ≤ (3 * 2 ^ m * (max 1 (m : ℝ)) ^ (2 * m)) ^ m := one_le_pow₀ hbase
    exact one_le_mul_of_one_le_of_one_le hpow3 hpow2
  rcases Nat.eq_zero_or_pos σ with hσ0 | hσpos
  · refine ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le m, fun j ↦ Fin.elim0 j, ?_, ?_⟩
    · intro y ⟨hyL, hyK⟩
      have hy0 : y = 0 := by
        rcases Nat.eq_zero_or_pos m with hm0 | hmpos
        · have : Subsingleton E := Module.finrank_zero_iff.mp hm0
          exact Subsingleton.elim y 0
        · have hgt : (1 : ℝ) < ZLattice.successiveMin L K ⟨0, hmpos⟩ := by
            rw [← not_le, ← hlt_iff]; simp [hσ0]
          have hgy : gauge (K : Set E) y ≤ 1 := by
            exact gauge_le_one_of_mem hyK
          have hspan := ZLattice.mem_span_image_Iio_of_gauge_lt_successiveMin hK ha
            (fun i ↦ (haL i).1) (fun i ↦ (haL i).2.le) hyL (hgy.trans_lt hgt)
          have hIio : Set.Iio (⟨0, hmpos⟩ : Fin m) = ∅ := by ext i; simp [Fin.lt_def]
          rwa [hIio, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hspan
      exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, by simp [hy0]⟩
    · simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact one_le_mul_of_one_le_of_one_le hC_ge_one hcard_ge_one
  -- Positive rank `1 ≤ σ ≤ m`: restrict to `W = span ℝ (a 0, ..., a (σ-1))`.
  let aσ : Fin σ → E := fun j ↦ a (Fin.castLE hσ_le j)
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range aσ)
  have haσ : LinearIndependent ℝ aσ := ha.comp _ (Fin.castLE_injective hσ_le)
  let aW : Fin σ → W := fun j ↦ ⟨aσ j, Submodule.subset_span ⟨j, rfl⟩⟩
  have haW : LinearIndependent ℝ aW := by
    refine LinearIndependent.of_comp W.subtype ?_
    simpa [Function.comp_def, aW] using haσ
  have hspanW : Submodule.span ℝ (Set.range aW) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
    obtain ⟨c, hc⟩ := hx
    exact ⟨c, Subtype.ext (by simpa [aW] using hc)⟩
  let bW_R : Module.Basis (Fin σ) ℝ W := Module.Basis.mk haW (by rw [hspanW])
  have hdimW : Module.finrank ℝ W = σ := by
    rw [Module.finrank_eq_card_basis bW_R, Fintype.card_fin]
  let L_W : Submodule ℤ W := ZLattice.comap ℝ L W.subtype
  have hdiscLW : DiscreteTopology L_W := ZLattice.instDiscreteTopologyComapSubtype L W
  have hlatLW : IsZLattice ℝ L_W := by
    refine ⟨eq_top_iff.mpr ?_⟩
    rw [← hspanW]
    refine Submodule.span_mono ?_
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
  -- Successive minima of `(L_W, K_W)` agree with the first `σ` successive minima of `(L, K)`.
  have hlamW_eq : ∀ j : Fin (Module.finrank ℝ W),
      ZLattice.successiveMin L_W K_W j =
        ZLattice.successiveMin L K (Fin.castLE (hdimW ▸ hσ_le) j) := by
    intro j
    have hjσ : (j : ℕ) < σ := hdimW ▸ j.isLt
    let j0 : Fin σ := ⟨j, hjσ⟩
    have hj_eq : Fin.castLE hσ_le j0 = Fin.castLE (hdimW ▸ hσ_le) j := Fin.ext rfl
    have hle : ZLattice.successiveMin L_W K_W j ≤
        ZLattice.successiveMin L K (Fin.castLE (hdimW ▸ hσ_le) j) := by
      rw [← hj_eq]
      have hlam_nn := ZLattice.successiveMin_nonneg L K (Fin.castLE hσ_le j0)
      have hlam_pos := ZLattice.successiveMin_pos L hK (Fin.castLE hσ_le j0)
      have haW_sub : LinearIndependent ℝ (fun r : Fin (j.1 + 1) ↦ aW (Fin.castLE hjσ r)) :=
        haW.comp _ (Fin.castLE_injective hjσ)
      refine ZLattice.successiveMin_le hlam_nn haW_sub (fun r ↦ (haL _).1) fun r ↦ ?_
      change aW (Fin.castLE hjσ r) ∈
        ZLattice.successiveMin L K (Fin.castLE hσ_le j0) • (K_W : Set W)
      have hlam_r : gauge (K : Set E) ((aW (Fin.castLE hjσ r) : W) : E) ≤
          ZLattice.successiveMin L K (Fin.castLE hσ_le j0) := by
        change gauge (K : Set E) (a (Fin.castLE hσ_le (Fin.castLE hjσ r))) ≤ _
        rw [(haL _).2]
        exact hmono (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp r.isLt))
      have hmem_E : ((aW (Fin.castLE hjσ r) : W) : E) ∈
          ZLattice.successiveMin L K (Fin.castLE hσ_le j0) • (K : Set E) := by
        have h1 : gauge (K : Set E)
            ((ZLattice.successiveMin L K (Fin.castLE hσ_le j0))⁻¹ •
              ((aW (Fin.castLE hjσ r) : W) : E)) ≤ 1 := by
          rw [gauge_smul_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
          exact (inv_mul_le_iff₀ hlam_pos).mpr (by simpa [mul_one] using hlam_r)
        have h2 : (ZLattice.successiveMin L K (Fin.castLE hσ_le j0))⁻¹ •
            ((aW (Fin.castLE hjσ r) : W) : E) ∈ (K : Set E) := by
          rw [← K.isClosed.closure_eq]
          exact (gauge_le_one_iff_mem_closure K.convex (mem_interior_iff_mem_nhds.mp hK)).mp h1
        exact (Set.mem_smul_set_iff_inv_smul_mem₀ hlam_pos.ne' (K : Set E) _).mpr h2
      rcases Set.mem_smul_set.mp hmem_E with ⟨u, huK, hu_eq⟩
      have huW : u ∈ W := by
        have hlu := hu_eq ▸ (aW (Fin.castLE hjσ r)).2
        have hsmul := W.smul_mem (ZLattice.successiveMin L K (Fin.castLE hσ_le j0))⁻¹ hlu
        rwa [smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul] at hsmul
      exact ⟨⟨u, huW⟩, huK, Subtype.ext hu_eq⟩
    have hge : ZLattice.successiveMin L K (Fin.castLE (hdimW ▸ hσ_le) j) ≤
        ZLattice.successiveMin L_W K_W j := by
      obtain ⟨v, hv, hvL⟩ :=
        (ZLattice.successiveMin_le_iff L_W hK_W_int (ZLattice.successiveMin_nonneg L_W K_W j)).mp
          le_rfl
      refine ZLattice.successiveMin_le (ZLattice.successiveMin_nonneg L_W K_W j)
        (hv.map' W.subtype (Submodule.ker_subtype W))
        (fun r ↦ (ZLattice.mem_comap ℝ L W.subtype).mp (hvL r).1) fun r ↦ ?_
      rcases Set.mem_smul_set.mp (hvL r).2 with ⟨w, hw, hwr⟩
      exact ⟨(w : E), hw, by
        change W.subtype (ZLattice.successiveMin L_W K_W j • w) = _; rw [hwr]; rfl⟩
    exact le_antisymm hle hge
  -- Every `y ∈ L ∩ K` lies in `W`.
  have hsubW : ∀ y ∈ (L : Set E) ∩ (K : Set E), y ∈ W := by
    intro y ⟨hyL, hyK⟩
    have hgy : gauge (K : Set E) y ≤ 1 := gauge_le_one_of_mem hyK
    rcases eq_or_lt_of_le hσ_le with hEq | hlt
    · have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq (hdimW.trans hEq)
      rw [htop]; exact Submodule.mem_top
    · let k₀ : Fin m := ⟨σ, hlt⟩
      have hk₀_gt : (1 : ℝ) < ZLattice.successiveMin L K k₀ := by
        rw [← not_le, ← hlt_iff]; simp [k₀]
      have hspan := ZLattice.mem_span_image_Iio_of_gauge_lt_successiveMin hK ha
        (fun i ↦ (haL i).1) (fun i ↦ (haL i).2.le) hyL (hgy.trans_lt hk₀_gt)
      have himg : a '' Set.Iio k₀ = Set.range aσ := by
        ext x
        simp only [Set.mem_image, Set.mem_Iio, Fin.lt_def, Set.mem_range, k₀, aσ]
        exact ⟨fun ⟨i, hi, hix⟩ ↦ ⟨⟨i, hi⟩, hix⟩,
          fun ⟨j, hjx⟩ ↦ ⟨Fin.castLE hσ_le j, j.isLt, hjx⟩⟩
      simpa only [W, himg] using hspan
  -- Obtain Cassels' `ℤ`-basis `b_raw` of `L_W` and bound coordinates in `b_raw` via Minkowski II.
  obtain ⟨b_raw, hb_raw⟩ := ZLattice.exists_basis_mem_smul_successiveMin L_W hK_W_int hK_W_symm
  let B : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W := b_raw.ofZLatticeBasis ℝ L_W
  let : MeasurableSpace W := borel W
  have : BorelSpace W := ⟨rfl⟩
  let μ : MeasureTheory.Measure W := MeasureTheory.Measure.addHaar
  have hcov_pos : 0 < ZLattice.covolume L_W μ := ZLattice.covolume_pos L_W μ
  let F : Set W := ZSpan.fundamentalDomain B
  have hF_meas : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet B
  have hF_vol : μ.real F = ZLattice.covolume L_W μ :=
    (ZLattice.covolume_eq_measure_fundamentalDomain L_W μ
      (ZLattice.isAddFundamentalDomain b_raw μ)).symm
  have hF_ne_top : μ F ≠ ⊤ := by
    intro htop
    rw [MeasureTheory.Measure.real_def, htop, ENNReal.toReal_top] at hF_vol
    linarith
  have hσ_real_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr hσpos
  have hcoord_bound : ∀ (y : W) (hyL : y ∈ L_W), y ∈ (K_W : Set W) →
      ∀ k : Fin (Module.finrank ℝ W),
        |(b_raw.repr ⟨y, hyL⟩ k : ℝ)| ≤
          (2 : ℝ) ^ σ * (σ : ℝ) ^ (2 * σ) / ZLattice.successiveMin L_W K_W k := by
    intro y hyL hyK k
    let c : Fin (Module.finrank ℝ W) → ℤ := fun i ↦ b_raw.repr ⟨y, hyL⟩ i
    have hy_sum : y = ∑ i, (c i : ℝ) • B i := by
      have h1 := (b_raw.sum_repr ⟨y, hyL⟩).symm
      have h2 := congrArg Subtype.val h1
      simpa only [Submodule.coe_sum, SetLike.val_smul, B, Module.Basis.ofZLatticeBasis_apply,
        ← Int.cast_smul_eq_zsmul ℝ, c] using h2
    have hB_scaled_mem : ∀ j : Fin (Module.finrank ℝ W),
        ((σ : ℝ) * ZLattice.successiveMin L_W K_W j)⁻¹ • B j ∈ (K_W : Set W) := by
      intro j
      have hlamj := ZLattice.successiveMin_pos L_W hK_W_int j
      have hmax_le : max 1 ((((j : ℕ) : ℝ) + 1) / 2) ≤ (σ : ℝ) := by
        have hjσ : (j : ℕ) + 1 ≤ σ := hdimW ▸ j.isLt
        have h1σ : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσpos
        have h2σ : ((((j : ℕ) : ℝ) + 1) / 2) ≤ (σ : ℝ) := by
          have : (((j : ℕ) : ℝ) + 1) ≤ (σ : ℝ) := by exact_mod_cast hjσ
          linarith
        exact max_le h1σ h2σ
      have hBj : B j ∈ (max 1 ((((j : ℕ) : ℝ) + 1) / 2) * ZLattice.successiveMin L_W K_W j) •
          (K_W : Set W) := by simpa [B] using hb_raw j
      rcases Set.mem_smul_set.mp hBj with ⟨u, huK, hu_eq⟩
      have hratio : max 1 ((((j : ℕ) : ℝ) + 1) / 2) / (σ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hσ_real_pos).mpr hmax_le⟩
      have hscaled : (max 1 ((((j : ℕ) : ℝ) + 1) / 2) / (σ : ℝ)) • u ∈ (K_W : Set W) := by
        have h0K : (0 : W) ∈ (K_W : Set W) := interior_subset hK_W_int
        have hconv := K_W.convex h0K huK (sub_nonneg.mpr hratio.2) hratio.1 (sub_add_cancel _ _)
        simpa [smul_zero, zero_add] using hconv
      have heq : ((σ : ℝ) * ZLattice.successiveMin L_W K_W j)⁻¹ • B j =
          (max 1 ((((j : ℕ) : ℝ) + 1) / 2) / (σ : ℝ)) • u := by
        rw [← hu_eq, smul_smul]
        congr 1
        field_simp [hσ_real_pos.ne', hlamj.ne']
      rwa [heq]
    -- Define linear map `g : W →ₗ[ℝ] W` sending `B k ↦ (1/σ) • y` and
    -- `B j ↦ (1/(σ^2 * λ_j)) • B j` (`j ≠ k`).
    let g : W →ₗ[ℝ] W := B.constr ℝ fun j ↦
      if j = k then ((σ : ℝ)⁻¹) • y
      else (((σ : ℝ) ^ 2 * ZLattice.successiveMin L_W K_W j)⁻¹) • B j
    have hg_img : g '' F ⊆ (K_W : Set W) := by
      rintro _ ⟨x, hxF, rfl⟩
      have hx_repr : x = ∑ j, B.repr x j • B j := (B.sum_repr x).symm
      rw [hx_repr, map_sum]
      have h0K : (0 : W) ∈ (K_W : Set W) := interior_subset hK_W_int
      have hK_abs : Absorbent ℝ (K_W : Set W) :=
        absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hK_W_int)
      have hgauge : gauge (K_W : Set W) (∑ j, g (B.repr x j • B j)) ≤ 1 := by
        calc gauge (K_W : Set W) (∑ j, g (B.repr x j • B j))
            ≤ ∑ j, gauge (K_W : Set W) (g (B.repr x j • B j)) :=
              gauge_sum_le K_W.convex hK_abs Finset.univ _
          _ ≤ ∑ _j : Fin (Module.finrank ℝ W), (1 : ℝ) / (σ : ℝ) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hri := (ZSpan.mem_fundamentalDomain B).mp hxF j
              rw [map_smul, gauge_smul_of_nonneg hri.1]
              have hgj : gauge (K_W : Set W) (g (B j)) ≤ (1 : ℝ) / (σ : ℝ) := by
                simp only [g, Module.Basis.constr_basis]
                split_ifs with hjk
                · rw [gauge_smul_of_nonneg (inv_nonneg.mpr hσ_real_pos.le)]
                  calc (σ : ℝ)⁻¹ * gauge (K_W : Set W) y ≤ (σ : ℝ)⁻¹ * 1 :=
                        mul_le_mul_of_nonneg_left (gauge_le_one_of_mem hyK)
                          (inv_nonneg.mpr hσ_real_pos.le)
                    _ = 1 / (σ : ℝ) := by ring
                · have hlamj := ZLattice.successiveMin_pos L_W hK_W_int j
                  have hsplit : (((σ : ℝ) ^ 2 * ZLattice.successiveMin L_W K_W j)⁻¹) • B j =
                      (σ : ℝ)⁻¹ • (((σ : ℝ) * ZLattice.successiveMin L_W K_W j)⁻¹ • B j) := by
                    rw [smul_smul]; congr 1; field_simp [hσ_real_pos.ne', hlamj.ne']
                  rw [hsplit, gauge_smul_of_nonneg (inv_nonneg.mpr hσ_real_pos.le)]
                  calc (σ : ℝ)⁻¹ *
                        gauge (K_W : Set W) (((σ : ℝ) * ZLattice.successiveMin L_W K_W j)⁻¹ • B j)
                      ≤ (σ : ℝ)⁻¹ * 1 :=
                        mul_le_mul_of_nonneg_left (gauge_le_one_of_mem (hB_scaled_mem j))
                          (inv_nonneg.mpr hσ_real_pos.le)
                    _ = 1 / (σ : ℝ) := by ring
              calc B.repr x j * gauge (K_W : Set W) (g (B j))
                  ≤ 1 * ((1 : ℝ) / (σ : ℝ)) :=
                    mul_le_mul hri.2.le hgj (gauge_nonneg _) zero_le_one
                _ = 1 / (σ : ℝ) := one_mul _
          _ = 1 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdimW, nsmul_eq_mul]
              field_simp [hσ_real_pos.ne']
      rw [← K_W.isClosed.closure_eq]
      exact (gauge_le_one_iff_mem_closure K_W.convex (mem_interior_iff_mem_nhds.mp hK_W_int)).mp
        hgauge
    -- Compute `LinearMap.det g` in the basis `B` via `det_diag_except_col`.
    have hdet_g : LinearMap.det g =
        ((c k : ℝ) / (σ : ℝ)) *
          ∏ j ∈ Finset.univ.erase k, ((σ : ℝ) ^ 2 * ZLattice.successiveMin L_W K_W j)⁻¹ := by
      rw [← LinearMap.det_toMatrix B g]
      have hmat : LinearMap.toMatrix B B g = Matrix.of fun i j ↦
          if j = k then (c i : ℝ) / (σ : ℝ)
          else if i = j then ((σ : ℝ) ^ 2 * ZLattice.successiveMin L_W K_W j)⁻¹ else 0 := by
        ext i j
        rw [LinearMap.toMatrix_apply, ← Module.Basis.equivFun_apply]
        simp only [g, Module.Basis.constr_basis, Matrix.of_apply]
        split_ifs with hjk hij
        · rw [map_smul, Pi.smul_apply, smul_eq_mul, hy_sum, map_sum, Finset.sum_apply]
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_self, mul_ite,
            mul_one, mul_zero]
          rw [Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          ring
        · subst hij
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_self, ↓reduceIte,
            mul_one]
        · have hne : j ≠ i := Ne.symm hij
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_self]
          simp [hne]
      rw [hmat, det_diag_except_col]
    -- Compare Haar measure of `g '' F ⊆ K_W` and apply Minkowski's second theorem on `(L_W, K_W)`.
    have hK_W_ne_top : μ (K_W : Set W) ≠ ⊤ := K_W.isCompact.measure_lt_top.ne
    have hvol_le : |LinearMap.det g| * ZLattice.covolume L_W μ ≤ μ.real (K_W : Set W) := by
      have h1 : μ (g '' F) ≤ μ (K_W : Set W) := MeasureTheory.measure_mono hg_img
      rw [MeasureTheory.Measure.addHaar_image_linearMap] at h1
      have h2 := ENNReal.toReal_mono hK_W_ne_top h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at h2
      change |LinearMap.det g| * μ.real F ≤ μ.real (K_W : Set W) at h2
      rwa [hF_vol] at h2
    have hminkW :
        (∏ i : Fin (Module.finrank ℝ W), ZLattice.successiveMin L_W K_W i) *
            μ.real (K_W : Set W) ≤
          (2 : ℝ) ^ σ * ZLattice.covolume L_W μ := by
      have h0 :=
        ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L_W μ hK_W_symm
      exact h0.trans_eq (by rw [hdimW])
    have hlam_pos_W : ∀ j : Fin (Module.finrank ℝ W), 0 < ZLattice.successiveMin L_W K_W j :=
      fun j ↦ ZLattice.successiveMin_pos L_W hK_W_int j
    have hprod_split :
        (∏ j : Fin (Module.finrank ℝ W), ZLattice.successiveMin L_W K_W j) =
          ZLattice.successiveMin L_W K_W k *
            ∏ j ∈ Finset.univ.erase k, ZLattice.successiveMin L_W K_W j := by
      have h0 := (Finset.insert_erase (Finset.mem_univ k)).symm
      conv_lhs => rw [h0, Finset.prod_insert (Finset.notMem_erase _ _)]
    have hdet_abs : |LinearMap.det g| =
        |(c k : ℝ)| / ((σ : ℝ) *
          ∏ j ∈ Finset.univ.erase k, ((σ : ℝ) ^ 2 * ZLattice.successiveMin L_W K_W j)) := by
      rw [hdet_g, abs_mul, abs_div, abs_of_pos hσ_real_pos, Finset.abs_prod]
      have hprod_pos :
          (∏ j ∈ Finset.univ.erase k, |((σ : ℝ) ^ 2 * ZLattice.successiveMin L_W K_W j)⁻¹|) =
            (∏ j ∈ Finset.univ.erase k, ((σ : ℝ) ^ 2 * ZLattice.successiveMin L_W K_W j))⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hterm_pos : 0 < ((σ : ℝ) ^ 2 * ZLattice.successiveMin L_W K_W j)⁻¹ :=
          inv_pos.mpr (mul_pos (sq_pos_of_pos hσ_real_pos) (hlam_pos_W j))
        rw [abs_of_pos hterm_pos]
      rw [hprod_pos]
      ring
    have hprod_erase_pos : 0 < ∏ j ∈ Finset.univ.erase k, ZLattice.successiveMin L_W K_W j :=
      Finset.prod_pos fun j _ ↦ hlam_pos_W j
    have hprod_σ2 :
        ∏ j ∈ Finset.univ.erase k, ((σ : ℝ) ^ 2 * ZLattice.successiveMin L_W K_W j) =
          ((σ : ℝ) ^ 2) ^ (σ - 1) *
            ∏ j ∈ Finset.univ.erase k, ZLattice.successiveMin L_W K_W j := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      congr 1
      exact congrArg (((σ : ℝ) ^ 2) ^ ·) (by omega)
    have hpow_σ_le : (σ : ℝ) * ((σ : ℝ) ^ 2) ^ (σ - 1) ≤ (σ : ℝ) ^ (2 * σ) := by
      have h1 : (σ : ℝ) * ((σ : ℝ) ^ 2) ^ (σ - 1) = (σ : ℝ) ^ (2 * σ - 1) := by
        rw [← pow_mul, ← pow_succ']
        congr 1; omega
      rw [h1]
      have hσ1 : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσpos
      exact pow_le_pow_right₀ hσ1 (by omega)
    have hlamk_pos : 0 < ZLattice.successiveMin L_W K_W k := hlam_pos_W k
    rw [le_div_iff₀ hlamk_pos]
    have hσ_fac_pos : (0 : ℝ) < (σ : ℝ) * ((σ : ℝ) ^ 2) ^ (σ - 1) :=
      mul_pos hσ_real_pos (pow_pos (pow_pos hσ_real_pos 2) _)
    have hcomb :
        |(c k : ℝ)| * ZLattice.successiveMin L_W K_W k * ZLattice.covolume L_W μ ≤
          (2 : ℝ) ^ σ * ((σ : ℝ) * ((σ : ℝ) ^ 2) ^ (σ - 1)) * ZLattice.covolume L_W μ := by
      set D : ℝ := (σ : ℝ) * ((σ : ℝ) ^ 2) ^ (σ - 1) *
        ∏ j ∈ Finset.univ.erase k, ZLattice.successiveMin L_W K_W j
      have hden_pos : 0 < D := mul_pos hσ_fac_pos hprod_erase_pos
      have hstep1 :
          |(c k : ℝ)| * ZLattice.covolume L_W μ ≤ D * μ.real (K_W : Set W) := by
        rw [hdet_abs, hprod_σ2, ← mul_assoc] at hvol_le
        have hmul := mul_le_mul_of_nonneg_left hvol_le hden_pos.le
        have hsimp : D * (|(c k : ℝ)| / D * ZLattice.covolume L_W μ) =
            |(c k : ℝ)| * ZLattice.covolume L_W μ := by
          rw [← mul_assoc, mul_div_cancel₀ _ hden_pos.ne']
        rwa [hsimp] at hmul
      calc |(c k : ℝ)| * ZLattice.successiveMin L_W K_W k * ZLattice.covolume L_W μ
          = ZLattice.successiveMin L_W K_W k * (|(c k : ℝ)| * ZLattice.covolume L_W μ) := by ring
        _ ≤ ZLattice.successiveMin L_W K_W k * (D * μ.real (K_W : Set W)) :=
            mul_le_mul_of_nonneg_left hstep1 hlamk_pos.le
        _ = ((σ : ℝ) * ((σ : ℝ) ^ 2) ^ (σ - 1)) *
              ((∏ j : Fin (Module.finrank ℝ W), ZLattice.successiveMin L_W K_W j) *
                μ.real (K_W : Set W)) := by dsimp only [D]; rw [hprod_split]; ring
        _ ≤ ((σ : ℝ) * ((σ : ℝ) ^ 2) ^ (σ - 1)) * ((2 : ℝ) ^ σ * ZLattice.covolume L_W μ) :=
            mul_le_mul_of_nonneg_left hminkW hσ_fac_pos.le
        _ = (2 : ℝ) ^ σ * ((σ : ℝ) * ((σ : ℝ) ^ 2) ^ (σ - 1)) * ZLattice.covolume L_W μ := by ring
    have hcancel := le_of_mul_le_mul_right hcomb hcov_pos
    calc |(c k : ℝ)| * ZLattice.successiveMin L_W K_W k
        ≤ (2 : ℝ) ^ σ * ((σ : ℝ) * ((σ : ℝ) ^ 2) ^ (σ - 1)) := hcancel
      _ ≤ (2 : ℝ) ^ σ * (σ : ℝ) ^ (2 * σ) :=
          mul_le_mul_of_nonneg_left hpow_σ_le (by positivity)
  -- Reindex `Fin (finrank ℝ W) ≃ Fin σ` and assemble the box cover + Henk lower bound.
  let eW : Fin σ ≃ Fin (Module.finrank ℝ W) := finCongr hdimW.symm
  let b : Fin σ → E := fun j ↦ ((b_raw (eW j) : L_W) : W)
  let N : Fin σ → ℕ := fun j ↦
    ⌊(2 : ℝ) ^ σ * (σ : ℝ) ^ (2 * σ) / ZLattice.successiveMin L_W K_W (eW j)⌋₊
  refine ⟨σ, b, N, hσ_le, fun j ↦ (b_raw (eW j)).2, ?_, ?_⟩
  · intro y hy
    have hyW : y ∈ W := hsubW y hy
    let yW : W := ⟨y, hyW⟩
    have hyWL : yW ∈ L_W := hy.1
    have hyWK : yW ∈ (K_W : Set W) := hy.2
    let c : Fin σ → ℤ := fun j ↦ b_raw.repr ⟨yW, hyWL⟩ (eW j)
    refine ⟨c, fun j ↦ ?_, ?_⟩
    · have hbd := hcoord_bound yW hyWL hyWK (eW j)
      have hlam_pos := ZLattice.successiveMin_pos L_W hK_W_int (eW j)
      have hfloor_lt : (c j : ℝ) ≤ (N j : ℝ) ∧ -(N j : ℝ) ≤ (c j : ℝ) := by
        have hlt : |(c j : ℝ)| < (N j : ℝ) + 1 :=
          hbd.trans_lt (Nat.lt_floor_add_one _)
        have habs_int : |c j| < (N j : ℤ) + 1 := by exact_mod_cast hlt
        rw [abs_lt] at habs_int
        exact ⟨by exact_mod_cast (by omega : c j ≤ N j),
          by exact_mod_cast (by omega : -(N j : ℤ) ≤ c j)⟩
      exact ⟨by exact_mod_cast hfloor_lt.2, by exact_mod_cast hfloor_lt.1⟩
    · have h1 := (b_raw.sum_repr ⟨yW, hyWL⟩)
      have hsum_eq :
          (∑ i : Fin (Module.finrank ℝ W), (b_raw.repr ⟨yW, hyWL⟩ i) • ((b_raw i : L_W) : W)) =
            yW := by
        have h3 := congrArg Subtype.val h1
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h3
      have h4 : (∑ i : Fin (Module.finrank ℝ W),
          (b_raw.repr ⟨yW, hyWL⟩ i) • (((b_raw i : L_W) : W) : E)) = y := by
        have h3 := congrArg (fun u : W ↦ (u : E)) hsum_eq
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h3
      rw [← h4]
      exact Fintype.sum_equiv eW (fun j ↦ c j • b j)
        (fun i ↦ b_raw.repr ⟨yW, hyWL⟩ i • (((b_raw i : L_W) : W) : E)) fun _ ↦ rfl
  · have hhenk :=
      ZLattice.prod_max_one_div_successiveMin_le_ncard_smul_inter L hK hsymm zero_lt_one
    simp only [one_smul] at hhenk
    have hlam_eW : ∀ j : Fin σ,
        ZLattice.successiveMin L_W K_W (eW j) =
          ZLattice.successiveMin L K (Fin.castLE hσ_le j) := fun j ↦ by
      rw [hlamW_eq (eW j)]
      congr 1
    have hprod_le_henk :
        (∏ j : Fin σ, (1 / ZLattice.successiveMin L_W K_W (eW j))) ≤
          ∏ i : Fin m, max 1 (1 / ZLattice.successiveMin L K i) := by
      have hsub_s : (Finset.univ : Finset (Fin σ)).image (Fin.castLE hσ_le) ⊆ Finset.univ :=
        Finset.subset_univ _
      have heq_img :
          (∏ j : Fin σ, (1 / ZLattice.successiveMin L_W K_W (eW j))) =
            ∏ i ∈ (Finset.univ : Finset (Fin σ)).image (Fin.castLE hσ_le),
              max 1 (1 / ZLattice.successiveMin L K i) := by
        rw [Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective hσ_le h)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hle1 : ZLattice.successiveMin L K (Fin.castLE hσ_le j) ≤ 1 :=
          (hlt_iff (Fin.castLE hσ_le j)).mp j.isLt
        have hpos := ZLattice.successiveMin_pos L hK (Fin.castLE hσ_le j)
        have hge1 : 1 ≤ 1 / ZLattice.successiveMin L K (Fin.castLE hσ_le j) :=
          (one_le_div hpos).mpr hle1
        rw [hlam_eW j, max_eq_right hge1]
      rw [heq_img]
      have hsplit := (Finset.prod_sdiff hsub_s
        (f := fun i : Fin m ↦ max 1 (1 / ZLattice.successiveMin L K i))).symm
      rw [hsplit]
      exact le_mul_of_one_le_left
        (Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _))
        (Finset.one_le_prod₀ fun _ _ ↦ le_max_left _ _)
    have hmaxm_pos : (0 : ℝ) < max 1 (m : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hprod_le_card :
        (∏ j : Fin σ, (1 / ZLattice.successiveMin L_W K_W (eW j))) ≤
          (max 1 (m : ℝ)) ^ m * (((L : Set E) ∩ (K : Set E)).ncard : ℝ) := by
      have h1 : (max 1 (m : ℝ)) ^ (-(m : ℤ)) *
          (∏ j : Fin σ, (1 / ZLattice.successiveMin L_W K_W (eW j))) ≤
            (((L : Set E) ∩ (K : Set E)).ncard : ℝ) :=
        (mul_le_mul_of_nonneg_left hprod_le_henk (by positivity)).trans hhenk
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hmaxm_pos.le m)
      have hcancel : (max 1 (m : ℝ)) ^ m * ((max 1 (m : ℝ)) ^ (-(m : ℤ)) *
          (∏ j : Fin σ, (1 / ZLattice.successiveMin L_W K_W (eW j)))) =
            ∏ j : Fin σ, (1 / ZLattice.successiveMin L_W K_W (eW j)) := by
        rw [← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero m hmaxm_pos.ne'),
          one_mul]
      rwa [hcancel] at h2
    have hfactor : ∀ j : Fin σ,
        2 * (N j : ℝ) + 1 ≤
          (3 * 2 ^ m * (max 1 (m : ℝ)) ^ (2 * m)) *
            (1 / ZLattice.successiveMin L_W K_W (eW j)) := by
      intro j
      have hlam_le1 : ZLattice.successiveMin L_W K_W (eW j) ≤ 1 := by
        rw [hlam_eW j]; exact (hlt_iff _).mp j.isLt
      have hlam_pos := ZLattice.successiveMin_pos L_W hK_W_int (eW j)
      have hge1 : 1 ≤ 1 / ZLattice.successiveMin L_W K_W (eW j) :=
        (one_le_div hlam_pos).mpr hlam_le1
      have hnum_nn : 0 ≤ (2 : ℝ) ^ σ * (σ : ℝ) ^ (2 * σ) :=
        mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hσ_real_pos.le _)
      have hNj_le : (N j : ℝ) ≤
          (2 : ℝ) ^ σ * (σ : ℝ) ^ (2 * σ) / ZLattice.successiveMin L_W K_W (eW j) :=
        Nat.floor_le (div_nonneg hnum_nn hlam_pos.le)
      have h2σ_le : (2 : ℝ) ^ σ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hσ_le
      have hσ_le_max : (σ : ℝ) ≤ max 1 (m : ℝ) :=
        le_trans (by exact_mod_cast hσ_le) (le_max_right _ _)
      have hσpow_le : (σ : ℝ) ^ (2 * σ) ≤ (max 1 (m : ℝ)) ^ (2 * m) := by
        calc (σ : ℝ) ^ (2 * σ) ≤ (max 1 (m : ℝ)) ^ (2 * σ) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hσ_le_max _
          _ ≤ (max 1 (m : ℝ)) ^ (2 * m) :=
              pow_le_pow_right₀ (le_max_left _ _) (by omega)
      have hcoef : (2 : ℝ) ^ σ * (σ : ℝ) ^ (2 * σ) ≤
          (2 : ℝ) ^ m * (max 1 (m : ℝ)) ^ (2 * m) :=
        mul_le_mul h2σ_le hσpow_le (pow_nonneg hσ_real_pos.le _) (pow_nonneg (by norm_num) _)
      have hcoef_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m * (max 1 (m : ℝ)) ^ (2 * m) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (one_le_pow₀ (le_max_left _ _))
      have hinv_nn : 0 ≤ 1 / ZLattice.successiveMin L_W K_W (eW j) :=
        one_div_nonneg.mpr hlam_pos.le
      calc 2 * (N j : ℝ) + 1
          ≤ 2 * ((2 : ℝ) ^ σ * (σ : ℝ) ^ (2 * σ) / ZLattice.successiveMin L_W K_W (eW j)) +
              1 / ZLattice.successiveMin L_W K_W (eW j) := by linarith
        _ ≤ 2 * ((2 : ℝ) ^ m * (max 1 (m : ℝ)) ^ (2 * m) *
              (1 / ZLattice.successiveMin L_W K_W (eW j))) +
              ((2 : ℝ) ^ m * (max 1 (m : ℝ)) ^ (2 * m)) *
              (1 / ZLattice.successiveMin L_W K_W (eW j)) := by
            have h1 : (2 : ℝ) ^ σ * (σ : ℝ) ^ (2 * σ) / ZLattice.successiveMin L_W K_W (eW j) ≤
                (2 : ℝ) ^ m * (max 1 (m : ℝ)) ^ (2 * m) *
                  (1 / ZLattice.successiveMin L_W K_W (eW j)) := by
              rw [div_eq_mul_one_div]
              exact mul_le_mul_of_nonneg_right hcoef hinv_nn
            have h2 : 1 / ZLattice.successiveMin L_W K_W (eW j) ≤
                ((2 : ℝ) ^ m * (max 1 (m : ℝ)) ^ (2 * m)) *
                  (1 / ZLattice.successiveMin L_W K_W (eW j)) :=
              le_mul_of_one_le_left hinv_nn hcoef_ge1
            linarith
        _ = (3 * 2 ^ m * (max 1 (m : ℝ)) ^ (2 * m)) *
              (1 / ZLattice.successiveMin L_W K_W (eW j)) := by ring
    have hbase_ge1 : (1 : ℝ) ≤ 3 * 2 ^ m * (max 1 (m : ℝ)) ^ (2 * m) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m * (max 1 (m : ℝ)) ^ (2 * m) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (one_le_pow₀ (le_max_left _ _))
      linarith
    have hprod_nn : 0 ≤ ∏ j : Fin σ, (1 / ZLattice.successiveMin L_W K_W (eW j)) :=
      Finset.prod_nonneg fun j _ ↦
        one_div_nonneg.mpr (ZLattice.successiveMin_pos L_W hK_W_int (eW j)).le
    calc (∏ j : Fin σ, (2 * (N j : ℝ) + 1))
        ≤ ∏ j : Fin σ, ((3 * 2 ^ m * (max 1 (m : ℝ)) ^ (2 * m)) *
            (1 / ZLattice.successiveMin L_W K_W (eW j))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hfactor j
      _ = (3 * 2 ^ m * (max 1 (m : ℝ)) ^ (2 * m)) ^ σ *
            ∏ j : Fin σ, (1 / ZLattice.successiveMin L_W K_W (eW j)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (3 * 2 ^ m * (max 1 (m : ℝ)) ^ (2 * m)) ^ m *
            ((max 1 (m : ℝ)) ^ m * (((L : Set E) ∩ (K : Set E)).ncard : ℝ)) :=
          mul_le_mul (pow_le_pow_right₀ hbase_ge1 hσ_le) hprod_le_card hprod_nn (by positivity)
      _ = ((3 * 2 ^ m * ((max 1 (m : ℝ)) ^ (2 * m))) ^ m) * (max 1 (m : ℝ)) ^ m *
            (((L : Set E) ∩ (K : Set E)).ncard : ℝ) := by ring

/-- **One-step rank reduction for non-proper symmetric GAPs in `ℤ`**: if `symmGeneralizedAP v M`
of rank `d ≥ 1` with all `M i ≥ 1` is not proper, then it is contained in a symmetric GAP of
strictly smaller rank `r < d` whose volume increases by at most an explicit factor depending
only on `d`. -/
private lemma exists_rank_reduction_symmGeneralizedAP {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → ℤ) (M : Fin d → ℕ) (hMpos : ∀ i, 1 ≤ M i)
    (hnot : ¬ IsProperGAP (-(∑ i, (M i : ℤ) • v i)) v (fun i ↦ 2 * M i + 1)) :
    ∃ (r : ℕ) (w : Fin r → ℤ) (N : Fin r → ℕ),
      r < d ∧
      symmGeneralizedAP v M ⊆ symmGeneralizedAP w N ∧
      (∏ j : Fin r, (2 * (N j : ℝ) + 1)) ≤
        ((3 * 2 ^ (d - 1) * ((max 1 ((d - 1 : ℕ) : ℝ)) ^ (2 * (d - 1)))) ^ (d - 1)) *
          (max 1 ((d - 1 : ℕ) : ℝ)) ^ (d - 1) * (3 : ℝ) ^ d *
          ∏ i : Fin d, (2 * (M i : ℝ) + 1) := by
  classical
  -- Extract a nonzero integer relation `u` with `|u i| ≤ 2 * M i` and `∑ u i * v i = 0`.
  rw [isProperGAP_symmGeneralizedAP_iff] at hnot
  push Not at hnot
  obtain ⟨u₀, hu₀_bdd, hu₀_sum, hu₀_ne⟩ := hnot
  -- Divide `u₀` by `g = gcd_i |u₀ i| ≥ 1` to obtain a primitive relation `u`.
  let g : ℕ := Finset.univ.gcd fun i : Fin d ↦ (u₀ i).natAbs
  have hg_pos : 0 < g := by
    have hex : ∃ i : Fin d, u₀ i ≠ 0 := by
      by_contra hall; push Not at hall; exact hu₀_ne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    by_contra hg0
    have hge : g = 0 := by omega
    have hdvd : g ∣ (u₀ i₀).natAbs := Finset.gcd_dvd (Finset.mem_univ i₀)
    rw [hge, zero_dvd_iff] at hdvd
    exact hi₀ (Int.natAbs_eq_zero.mp hdvd)
  let u : Fin d → ℤ := fun i ↦ u₀ i / (g : ℤ)
  have hu_mul : ∀ i : Fin d, (g : ℤ) * u i = u₀ i := fun i ↦ by
    have hdvd : (g : ℤ) ∣ u₀ i :=
      Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    exact Int.mul_ediv_cancel' hdvd
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hu₀_ne
    ext i
    rw [← hu_mul i, h0, Pi.zero_apply, mul_zero]
  have hu_prim : ∀ q : ℕ, (∀ i : Fin d, (q : ℤ) ∣ u i) → q ∣ 1 := by
    intro q hq
    have hqg : (q * g) ∣ g := by
      refine Finset.dvd_gcd fun i _ ↦ ?_
      have h1 : ((q * g : ℕ) : ℤ) ∣ u₀ i := by
        rw [Nat.cast_mul, ← hu_mul i, mul_comm (q : ℤ) (g : ℤ)]
        exact mul_dvd_mul_left (g : ℤ) (hq i)
      exact Int.natCast_dvd.mp h1
    rcases hqg with ⟨k, hk⟩
    have hmul : g * (q * k) = g * 1 := by linarith
    have hqk : q * k = 1 := mul_left_cancel₀ hg_pos.ne' hmul
    exact ⟨k, hqk.symm⟩
  have hu_bdd : ∀ i : Fin d, -(2 * (M i : ℤ)) ≤ u i ∧ u i ≤ 2 * (M i : ℤ) := by
    intro i
    have h1 := hu₀_bdd i
    have hmul := hu_mul i
    have hg1 : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg_pos
    constructor <;> nlinarith
  have hu_sum : ∑ i : Fin d, u i * v i = 0 := by
    have h0 : (g : ℤ) * ∑ i : Fin d, u i * v i = 0 := by
      rw [Finset.mul_sum]
      have h1 : ∑ i : Fin d, (g : ℤ) * (u i * v i) = ∑ i : Fin d, u₀ i • v i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, hu_mul i]
        rfl
      rw [h1, hu₀_sum]
    have hg0 : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
    exact (mul_eq_zero.mp h0).resolve_left hg0
  let E := EuclideanSpace ℝ (Fin d)
  let D : (Fin d → ℝ) →ₗ[ℝ] E :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x i / (M i : ℝ))
      map_add' := fun x y ↦ PiLp.ext fun i ↦ add_div (x i) (y i) (M i : ℝ)
      map_smul' := fun r x ↦ PiLp.ext fun i ↦ mul_div_assoc r (x i) (M i : ℝ) }
  let uR : Fin d → ℝ := fun i ↦ (u i : ℝ)
  let uVec : E := D uR
  have huVec_ne : uVec ≠ 0 := by
    intro h0
    apply hu_ne
    ext i
    have hi := congrFun (congrArg WithLp.ofLp h0) i
    have hMi : (M i : ℝ) ≠ 0 := by exact_mod_cast (show M i ≠ 0 by have := hMpos i; omega)
    have : (u i : ℝ) = 0 := (div_eq_zero_iff.mp (by simpa [uVec, D, uR] using hi)).resolve_right hMi
    exact Int.cast_eq_zero.mp this
  let Uline : Submodule ℝ E := Submodule.span ℝ {uVec}
  let W : Submodule ℝ E := Ulineᗮ
  have hdimU : Module.finrank ℝ Uline = 1 := finrank_span_singleton huVec_ne
  have hdimW : Module.finrank ℝ W = d - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal Uline
    change Module.finrank ℝ Uline + Module.finrank ℝ W = Module.finrank ℝ E at hadd
    have hdimE : Module.finrank ℝ E = d := by simp [E]
    omega
  let π : E →L[ℝ] W := W.orthogonalProjectionOnto
  have hπ_surj : Function.Surjective π := by
    intro w
    exact ⟨(w : E), Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w⟩
  have hker_π : ∀ x : E, π x = 0 ↔ ∃ t : ℝ, x = t • uVec := by
    intro x
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact Submodule.mem_span_singleton.trans (by simp [eq_comm])
  let Dint : (Fin d → ℤ) →+ W :=
    { toFun := fun z ↦ π (D (fun i ↦ (z i : ℝ)))
      map_zero' := by
        simp only [Pi.zero_apply, Int.cast_zero]
        rw [show (fun _ : Fin d ↦ (0 : ℝ)) = 0 from rfl, map_zero, map_zero]
      map_add' := fun z₁ z₂ ↦ by
        simp only [Pi.add_apply, Int.cast_add]
        rw [show (fun i : Fin d ↦ (z₁ i : ℝ) + (z₂ i : ℝ)) =
            (fun i ↦ (z₁ i : ℝ)) + (fun i ↦ (z₂ i : ℝ)) from rfl, map_add, map_add] }
  have hker_Dint : ∀ z : Fin d → ℤ, Dint z = 0 → ∑ i : Fin d, z i * v i = 0 := by
    intro z hz
    rcases (hker_π _).mp hz with ⟨t, ht⟩
    have hcoord : ∀ i : Fin d, (z i : ℝ) = t * (u i : ℝ) := fun i ↦ by
      have hi := congrFun (congrArg WithLp.ofLp ht) i
      have hMi : (M i : ℝ) ≠ 0 := by exact_mod_cast (show M i ≠ 0 by have := hMpos i; omega)
      change (z i : ℝ) / (M i : ℝ) = t * ((u i : ℝ) / (M i : ℝ)) at hi
      field_simp [hMi] at hi
      exact hi
    have hex : ∃ i₀ : Fin d, u i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hu_ne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    let qRat : ℚ := (z i₀ : ℚ) / (u i₀ : ℚ)
    have ht_eq : t = (qRat : ℝ) := by
      have h1 := hcoord i₀
      have hui : (u i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi₀
      rw [show (qRat : ℝ) = (z i₀ : ℝ) / (u i₀ : ℝ) by simp [qRat]]
      field_simp [hui]
      linarith
    have hrat_eq : ∀ i : Fin d, (z i : ℤ) * (qRat.den : ℤ) = qRat.num * u i := by
      intro i
      have h1 := hcoord i
      rw [ht_eq, Rat.cast_def] at h1
      have hden : (qRat.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr qRat.den_nz
      have h2 : (z i : ℝ) * (qRat.den : ℝ) = (qRat.num : ℝ) * (u i : ℝ) := by
        field_simp [hden] at h1; linarith
      exact_mod_cast h2
    have hden_dvd_u : ∀ i : Fin d, (qRat.den : ℤ) ∣ u i := by
      intro i
      have hdvd : (qRat.den : ℤ) ∣ qRat.num * u i := ⟨z i, by linarith [hrat_eq i]⟩
      have hcop : IsCoprime qRat.num (qRat.den : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_eq_natAbs] using qRat.reduced)
      exact hcop.symm.dvd_of_dvd_mul_left hdvd
    have hden1 : qRat.den = 1 := Nat.dvd_one.mp (hu_prim qRat.den hden_dvd_u)
    have hz_eq : ∀ i : Fin d, z i = qRat.num * u i := fun i ↦ by
      have := hrat_eq i; rw [hden1, Nat.cast_one, mul_one] at this; exact this
    calc ∑ i : Fin d, z i * v i = ∑ i : Fin d, qRat.num * (u i * v i) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hz_eq i, mul_assoc]
      _ = qRat.num * ∑ i : Fin d, u i * v i := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hu_sum, mul_zero]
  let L_bar : Submodule ℤ W :=
    { carrier := Set.range Dint
      add_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ + z₂, map_add Dint z₁ z₂⟩
      zero_mem' := ⟨0, map_zero Dint⟩
      smul_mem' := by rintro c _ ⟨z, rfl⟩; exact ⟨c • z, map_zsmul Dint c z⟩ }
  let Q₁ : Set E := {x : E | ∀ i : Fin d, |x.ofLp i| ≤ 1}
  have hQ₁_conv : Convex ℝ Q₁ := by
    intro x hx y hy a b ha hb hab i
    have h1 := hx i; have h2 := hy i
    calc |a * x.ofLp i + b * y.ofLp i|
        ≤ |a * x.ofLp i| + |b * y.ofLp i| := abs_add_le _ _
      _ = a * |x.ofLp i| + b * |y.ofLp i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
          (mul_le_mul_of_nonneg_left h2 hb)
      _ = 1 := by linarith
  have hQ₁_compact : IsCompact Q₁ := by
    let e := EuclideanSpace.equiv (Fin d) ℝ
    have hpre : Q₁ = e ⁻¹' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) := by
      ext x
      simp only [Q₁, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
        true_implies, abs_le, e, EuclideanSpace.equiv]
      rfl
    rw [hpre]
    exact e.toHomeomorph.isClosedEmbedding.isCompact_preimage
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hQ₁_nhds : Q₁ ∈ 𝓝 (0 : E) := by
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : E) zero_lt_one) ?_
    intro x hx i
    have h1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have h2 : |x.ofLp i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact h2.trans h1
  let K' : ConvexBody W :=
    { carrier := π '' Q₁
      convex' := hQ₁_conv.linear_image π.toLinearMap
      isCompact' := hQ₁_compact.image π.continuous
      nonempty' := ⟨0, 0, fun i ↦ by simp, map_zero π⟩ }
  have hK'_symm : ∀ x ∈ K', -x ∈ K' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, fun i ↦ by change |-(x.ofLp i)| ≤ 1; rw [abs_neg]; exact hx i, map_neg π x⟩
  have hK'_int : (0 : W) ∈ interior (K' : Set W) := by
    have hopen : IsOpenMap π := π.isOpenMap (σ' := RingHom.id ℝ) hπ_surj
    have hsub : π '' interior Q₁ ⊆ interior (π '' Q₁) :=
      interior_maximal (Set.image_mono interior_subset) (hopen _ isOpen_interior)
    exact hsub ⟨0, mem_interior_iff_mem_nhds.mpr hQ₁_nhds, map_zero π⟩
  let Box3 : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i : Fin d ↦ Finset.Icc (-(3 * (M i : ℤ))) (3 * (M i : ℤ))
  have hsurj_box : (L_bar : Set W) ∩ (K' : Set W) ⊆ Dint '' (Box3 : Set (Fin d → ℤ)) := by
    rintro y ⟨⟨z, rfl⟩, ⟨x, hxQ, hxy⟩⟩
    have hker : π (D (fun i ↦ (z i : ℝ)) - x) = 0 := by rw [map_sub, hxy]; exact sub_self _
    rcases (hker_π _).mp hker with ⟨t, ht⟩
    let z' : Fin d → ℤ := z - ⌊t⌋ • u
    refine ⟨z', ?_, ?_⟩
    · simp only [Finset.mem_coe, Box3, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have hi := congrFun (congrArg WithLp.ofLp ht) i
      have hMi_pos : (0 : ℝ) < (M i : ℝ) := by exact_mod_cast hMpos i
      change (z i : ℝ) / (M i : ℝ) - x.ofLp i = t * ((u i : ℝ) / (M i : ℝ)) at hi
      have hfrac : (z' i : ℝ) / (M i : ℝ) =
          x.ofLp i + (t - (⌊t⌋ : ℝ)) * ((u i : ℝ) / (M i : ℝ)) := by
        have hz' : (z' i : ℝ) = (z i : ℝ) - (⌊t⌋ : ℝ) * (u i : ℝ) := by
          simp [z', zsmul_eq_mul]
        rw [hz', sub_div, mul_div_assoc]
        linarith
      have htf : 0 ≤ t - (⌊t⌋ : ℝ) ∧ t - (⌊t⌋ : ℝ) ≤ 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
      have hu_div : |(u i : ℝ) / (M i : ℝ)| ≤ 2 := by
        rw [abs_div, abs_of_pos hMi_pos, div_le_iff₀ hMi_pos, abs_le]
        exact ⟨by exact_mod_cast (hu_bdd i).1, by exact_mod_cast (hu_bdd i).2⟩
      have habs_frac : |(z' i : ℝ) / (M i : ℝ)| ≤ 3 := by
        rw [hfrac]
        calc |x.ofLp i + (t - (⌊t⌋ : ℝ)) * ((u i : ℝ) / (M i : ℝ))|
            ≤ |x.ofLp i| + |(t - (⌊t⌋ : ℝ)) * ((u i : ℝ) / (M i : ℝ))| := abs_add_le _ _
          _ = |x.ofLp i| + (t - (⌊t⌋ : ℝ)) * |(u i : ℝ) / (M i : ℝ)| := by
              rw [abs_mul, abs_of_nonneg htf.1]
          _ ≤ 1 + 1 * 2 := add_le_add (hxQ i)
              (mul_le_mul htf.2 hu_div (abs_nonneg _) zero_le_one)
          _ = 3 := by norm_num
      rw [abs_div, abs_of_pos hMi_pos, div_le_iff₀ hMi_pos, abs_le] at habs_frac
      exact ⟨by exact_mod_cast habs_frac.1, by exact_mod_cast habs_frac.2⟩
    · show Dint z' = Dint z
      rw [show z' = z - ⌊t⌋ • u from rfl, map_sub, map_zsmul]
      have hu0 : Dint u = 0 := (hker_π _).mpr ⟨1, by simp [uVec, uR]⟩
      rw [hu0, smul_zero, sub_zero]
  have hLK_fin : ((L_bar : Set W) ∩ (K' : Set W)).Finite :=
    (Box3.finite_toSet.image Dint).subset hsurj_box
  have hdisc_Lbar : DiscreteTopology L_bar := by
    rw [discreteTopology_iff_isOpen_singleton]
    let S : Set W := ((L_bar : Set W) ∩ (K' : Set W)) \ {0}
    have hS_closed : IsClosed S := (hLK_fin.sdiff).isClosed
    let U : Set W := interior (K' : Set W) \ S
    have hU_open : IsOpen U := isOpen_interior.sdiff hS_closed
    have hU_inter : ∀ w : W, w ∈ L_bar → w ∈ U → w = 0 := by
      intro w hwL hwU
      by_contra hne
      exact hwU.2 ⟨⟨hwL, interior_subset hwU.1⟩, hne⟩
    intro x
    let V : Set W := (fun y : W ↦ y - (x : W)) ⁻¹' U
    have hV_open : IsOpen V := hU_open.preimage (continuous_id.sub continuous_const)
    rw [isOpen_induced_iff]
    refine ⟨V, hV_open, ?_⟩
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, V]
    constructor
    · intro hy
      have hsub : (y : W) - (x : W) ∈ L_bar := L_bar.sub_mem y.2 x.2
      exact Subtype.ext (sub_eq_zero.mp (hU_inter _ hsub hy))
    · rintro rfl
      simp only [sub_self, U, S, Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false,
        and_false, not_false_eq_true, and_true]
      exact hK'_int
  have hlat_Lbar : IsZLattice ℝ L_bar := by
    refine ⟨eq_top_iff.mpr fun w _ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hπ_surj w
    have hx_sum : x = ∑ i : Fin d, ((M i : ℝ) * x.ofLp i) • D (Pi.single i (1 : ℝ)) := by
      have hsum_apply : ∀ (s : Finset (Fin d)) (f : Fin d → E) (j : Fin d),
          (∑ i ∈ s, f i).ofLp j = ∑ i ∈ s, (f i).ofLp j := by
        intro s f j
        induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg ((f a).ofLp j + ·) ih
      apply PiLp.ext
      intro j
      rw [hsum_apply, Finset.sum_eq_single j]
      · have hMj : (M j : ℝ) ≠ 0 := by exact_mod_cast (show M j ≠ 0 by have := hMpos j; omega)
        dsimp only [D]
        change x.ofLp j =
          ((M j : ℝ) * x.ofLp j) * ((Pi.single j (1 : ℝ) : Fin d → ℝ) j / (M j : ℝ))
        rw [Pi.single_eq_same]
        field_simp [hMj]
      · intro i _ hij
        dsimp only [D]
        change ((M i : ℝ) * x.ofLp i) * ((Pi.single i (1 : ℝ) : Fin d → ℝ) j / (M j : ℝ)) = 0
        rw [Pi.single_eq_of_ne (Ne.symm hij), zero_div, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hx_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨Pi.single i (1 : ℤ), ?_⟩
    change π (D (fun j ↦ (((Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℤ) : ℝ))) =
      π (D (Pi.single i (1 : ℝ)))
    congr 2; ext j; by_cases hij : j = i <;> simp [hij]
  have hncard_le : (((L_bar : Set W) ∩ (K' : Set W)).ncard : ℝ) ≤
      (3 : ℝ) ^ d * ∏ i : Fin d, (2 * (M i : ℝ) + 1) := by
    have h1 : ((L_bar : Set W) ∩ (K' : Set W)).ncard ≤ Box3.card := by
      calc ((L_bar : Set W) ∩ (K' : Set W)).ncard
          ≤ (Dint '' (Box3 : Set (Fin d → ℤ))).ncard :=
            Set.ncard_le_ncard hsurj_box (Box3.finite_toSet.image Dint)
        _ ≤ (Box3 : Set (Fin d → ℤ)).ncard := Set.ncard_image_le Box3.finite_toSet
        _ = Box3.card := Set.ncard_coe_finset Box3
    have hbox_card : (Box3.card : ℝ) = ∏ i : Fin d, (6 * (M i : ℝ) + 1) := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Int.card_Icc]
      have hto : (3 * (M i : ℤ) + 1 - -(3 * (M i : ℤ))).toNat = 6 * M i + 1 := by omega
      rw [hto]; push_cast; ring
    calc (((L_bar : Set W) ∩ (K' : Set W)).ncard : ℝ)
        ≤ (Box3.card : ℝ) := by exact_mod_cast h1
      _ = ∏ i : Fin d, (6 * (M i : ℝ) + 1) := hbox_card
      _ ≤ ∏ i : Fin d, (3 * (2 * (M i : ℝ) + 1)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by linarith
      _ = (3 : ℝ) ^ d * ∏ i : Fin d, (2 * (M i : ℝ) + 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Apply `exists_lattice_box_cover_of_convexBody` to `(L_bar, K')` on `W` (`finrank ℝ W = d - 1`).
  obtain ⟨r, bW, N, hr_le, hbW_mem, hcovW, hvolW⟩ :=
    exists_lattice_box_cover_of_convexBody L_bar hK'_int hK'_symm
  rw [hdimW] at hr_le hvolW
  -- Lift each `bW j ∈ L_bar = range Dint` to `bLift j : Fin d → ℤ` and put `w j = ∑ i, bLift j i *
  -- v i`.
  choose bLift hbLift using hbW_mem
  let w : Fin r → ℤ := fun j ↦ ∑ i : Fin d, bLift j i * v i
  refine ⟨r, w, N, by omega, ?_, ?_⟩
  · intro y hy
    rw [mem_symmGeneralizedAP_iff] at hy ⊢
    rcases hy with ⟨z, hz, rfl⟩
    have hy_mem : Dint z ∈ (L_bar : Set W) ∩ (K' : Set W) := by
      refine ⟨⟨z, rfl⟩, ⟨D (fun i ↦ (z i : ℝ)), fun i ↦ ?_, rfl⟩⟩
      have hMi_pos : (0 : ℝ) < (M i : ℝ) := by exact_mod_cast hMpos i
      simp only [D, LinearMap.coe_mk, AddHom.coe_mk, abs_div, abs_of_pos hMi_pos]
      rw [div_le_one hMi_pos, abs_le]
      exact ⟨by exact_mod_cast (hz i).1, by exact_mod_cast (hz i).2⟩
    obtain ⟨c, hc_bdd, hc_sum⟩ := hcovW (Dint z) hy_mem
    refine ⟨c, hc_bdd, ?_⟩
    have hdiff_ker : Dint (z - ∑ j : Fin r, c j • bLift j) = 0 := by
      rw [map_sub, map_sum]
      have h1 : ∑ j : Fin r, Dint (c j • bLift j) = Dint z := by
        rw [← hc_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_zsmul, hbLift j]
      rw [h1, sub_self]
    have hker0 := hker_Dint _ hdiff_ker
    have hsplit : ∑ i : Fin d, z i • v i = ∑ j : Fin r, c j • w j := by
      have h1 : ∑ i : Fin d, (z i - ∑ j : Fin r, c j * bLift j i) * v i = 0 := by
        convert hker0 using 2 with i _
        simp [Finset.sum_apply]
      have h2 : ∑ i : Fin d, z i * v i = ∑ i : Fin d, (∑ j : Fin r, c j * bLift j i) * v i := by
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        convert h1 using 2 with i _
        ring
      calc ∑ i : Fin d, z i • v i = ∑ i : Fin d, z i * v i := by simp
        _ = ∑ i : Fin d, ∑ j : Fin r, c j * (bLift j i * v i) := by
            rw [h2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin r, ∑ i : Fin d, c j * (bLift j i * v i) := Finset.sum_comm
        _ = ∑ j : Fin r, c j • w j := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, smul_eq_mul]
    exact hsplit.symm
  · calc (∏ j : Fin r, (2 * (N j : ℝ) + 1))
        ≤ ((3 * 2 ^ (d - 1) * ((max 1 ((d - 1 : ℕ) : ℝ)) ^ (2 * (d - 1)))) ^ (d - 1)) *
            (max 1 ((d - 1 : ℕ) : ℝ)) ^ (d - 1) *
            (((L_bar : Set W) ∩ (K' : Set W)).ncard : ℝ) := hvolW
      _ ≤ ((3 * 2 ^ (d - 1) * ((max 1 ((d - 1 : ℕ) : ℝ)) ^ (2 * (d - 1)))) ^ (d - 1)) *
            (max 1 ((d - 1 : ℕ) : ℝ)) ^ (d - 1) *
            ((3 : ℝ) ^ d * ∏ i : Fin d, (2 * (M i : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hncard_le (by positivity)
      _ = ((3 * 2 ^ (d - 1) * ((max 1 ((d - 1 : ℕ) : ℝ)) ^ (2 * (d - 1)))) ^ (d - 1)) *
            (max 1 ((d - 1 : ℕ) : ℝ)) ^ (d - 1) * (3 : ℝ) ^ d *
            ∏ i : Fin d, (2 * (M i : ℝ) + 1) := by ring

/-- **Properness reduction for symmetric GAPs in `ℤ`** (Bilu / Tao–Vu Theorem 3.40): for every
rank `d : ℕ`, there exists `C > 0` such that every symmetric generalized arithmetic progression
`symmGeneralizedAP v M` of rank `d` in `ℤ` is contained in a proper symmetric generalized
arithmetic progression of rank `r ≤ d` and cardinality at most `C * ∏ i, (2 * M i + 1)`. -/
theorem exists_proper_symmGeneralizedAP_superset (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (v : Fin d → ℤ) (M : Fin d → ℕ),
      ∃ (r : ℕ) (w : Fin r → ℤ) (N : Fin r → ℕ),
        r ≤ d ∧
        IsProperGAP (-(∑ j, (N j : ℤ) • w j)) w (fun j ↦ 2 * N j + 1) ∧
        symmGeneralizedAP v M ⊆ symmGeneralizedAP w N ∧
        (#(symmGeneralizedAP w N) : ℝ) ≤ C * ∏ i : Fin d, (2 * (M i : ℝ) + 1) := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · refine ⟨1, le_rfl, fun v M ↦ ⟨0, v, M, le_rfl, isProperGAP_zero_dim _ _ _, subset_rfl, ?_⟩⟩
      simp [symmGeneralizedAP_def]
    -- Combine the IH constants for all `r < d` into a single uniform constant `C_prev ≥ 1`.
    have hih_ex : ∀ r : Fin d, ∃ C : ℝ, 1 ≤ C ∧ ∀ (v : Fin r.1 → ℤ) (M : Fin r.1 → ℕ),
        ∃ (r' : ℕ) (w : Fin r' → ℤ) (N : Fin r' → ℕ),
          r' ≤ r.1 ∧
          IsProperGAP (-(∑ j, (N j : ℤ) • w j)) w (fun j ↦ 2 * N j + 1) ∧
          symmGeneralizedAP v M ⊆ symmGeneralizedAP w N ∧
          (#(symmGeneralizedAP w N) : ℝ) ≤ C * ∏ i : Fin r.1, (2 * (M i : ℝ) + 1) :=
      fun r ↦ ih r.1 r.isLt
    choose C_r hC_r_ge1 hC_r using hih_ex
    let C_prev : ℝ := 1 + ∑ r : Fin d, C_r r
    have hC_prev_ge : ∀ r : Fin d, C_r r ≤ C_prev := fun r ↦ by
      have h1 : C_r r ≤ ∑ s : Fin d, C_r s :=
        Finset.single_le_sum (fun s _ ↦ le_trans zero_le_one (hC_r_ge1 s)) (Finset.mem_univ r)
      linarith
    let K_step : ℝ :=
      ((3 * 2 ^ (d - 1) * ((max 1 ((d - 1 : ℕ) : ℝ)) ^ (2 * (d - 1)))) ^ (d - 1)) *
        (max 1 ((d - 1 : ℕ) : ℝ)) ^ (d - 1) * (3 : ℝ) ^ d
    have hK_step_ge1 : 1 ≤ K_step := by
      have hm1 : (1 : ℝ) ≤ max 1 ((d - 1 : ℕ) : ℝ) := le_max_left _ _
      have hbase : (1 : ℝ) ≤ 3 * 2 ^ (d - 1) * (max 1 ((d - 1 : ℕ) : ℝ)) ^ (2 * (d - 1)) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ (max 1 ((d - 1 : ℕ) : ℝ)) ^ (2 * (d - 1)) := one_le_pow₀ hm1
        nlinarith
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hbase) (one_le_pow₀ hm1))
        (one_le_pow₀ (by norm_num))
    have hC_prev_ge1 : 1 ≤ C_prev := by
      have : 0 ≤ ∑ r : Fin d, C_r r :=
        Finset.sum_nonneg fun s _ ↦ le_trans zero_le_one (hC_r_ge1 s)
      linarith
    refine ⟨C_prev * K_step, one_le_mul_of_one_le_of_one_le hC_prev_ge1 hK_step_ge1, fun v M ↦ ?_⟩
    by_cases hprop : IsProperGAP (-(∑ i, (M i : ℤ) • v i)) v (fun i ↦ 2 * M i + 1)
    · refine ⟨d, v, M, le_rfl, hprop, subset_rfl, ?_⟩
      have hcard : (#(symmGeneralizedAP v M) : ℝ) = ∏ i : Fin d, (2 * (M i : ℝ) + 1) := by
        rw [symmGeneralizedAP_def, card_generalizedAP_eq_prod_of_isProperGAP hprop, Nat.cast_prod]
        refine Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
      rw [hcard]
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity)
        (one_le_mul_of_one_le_of_one_le hC_prev_ge1 hK_step_ge1)
    · by_cases hzero : ∃ i₀ : Fin d, M i₀ = 0
      · -- Drop coordinate `i₀` with `M i₀ = 0` and apply the induction hypothesis at `d - 1`.
        rcases hzero with ⟨i₀, hi₀⟩
        let eFun : Fin (d - 1) → Fin d :=
          fun j ↦ if j.1 < i₀.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
        let e : Fin (d - 1) ↪ Fin d :=
          ⟨eFun, by
            intro j₁ j₂ h
            dsimp only [eFun] at h
            split_ifs at h with h1 h2 h2
            · exact Fin.ext (by simpa using congrArg Fin.val h)
            · have := congrArg Fin.val h; simp at this; omega
            · have := congrArg Fin.val h; simp at this; omega
            · exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
        have he_apply : ∀ j : Fin (d - 1), e j = eFun j := fun _ ↦ rfl
        let v' : Fin (d - 1) → ℤ := fun j ↦ v (e j)
        let M' : Fin (d - 1) → ℕ := fun j ↦ M (e j)
        have hrange : (Finset.univ : Finset (Fin (d - 1))).map e = Finset.univ.erase i₀ := by
          ext k
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · rintro ⟨j, rfl⟩
            rw [he_apply]
            dsimp only [eFun]
            split_ifs with hlt
            · exact Fin.ne_of_lt hlt
            · exact Fin.ne_of_gt (Nat.lt_succ_of_le (Nat.not_lt.mp hlt))
          · intro hne
            by_cases hlt : k.1 < i₀.1
            · exact ⟨⟨k.1, by omega⟩, by ext; rw [he_apply]; simp [eFun, hlt]⟩
            · have hgt : i₀.1 < k.1 := by
                have : k.1 ≠ i₀.1 := fun h ↦ hne (Fin.ext h)
                omega
              refine ⟨⟨k.1 - 1, by omega⟩, Fin.ext ?_⟩
              rw [he_apply]; dsimp only [eFun]; split_ifs <;> dsimp only <;> omega
        have hsub_drop : symmGeneralizedAP v M ⊆ symmGeneralizedAP v' M' := by
          intro y hy
          rw [mem_symmGeneralizedAP_iff] at hy ⊢
          rcases hy with ⟨z, hz, rfl⟩
          refine ⟨fun j ↦ z (e j), fun j ↦ hz (e j), ?_⟩
          have hzi₀ : z i₀ = 0 := by have := hz i₀; omega
          have h0 := (Finset.insert_erase (Finset.mem_univ i₀)).symm
          symm
          calc ∑ i : Fin d, z i • v i
              = ∑ i ∈ insert i₀ (Finset.univ.erase i₀), z i • v i := by
                  conv_lhs => rw [h0]
            _ = z i₀ • v i₀ + ∑ i ∈ Finset.univ.erase i₀, z i • v i :=
                Finset.sum_insert (Finset.notMem_erase _ _)
            _ = ∑ j : Fin (d - 1), z (e j) • v (e j) := by
                rw [hzi₀, zero_smul, zero_add, ← hrange, Finset.sum_map]
        have hprod_drop : (∏ j : Fin (d - 1), (2 * (M' j : ℝ) + 1)) =
            ∏ i : Fin d, (2 * (M i : ℝ) + 1) := by
          have h0 := (Finset.insert_erase (Finset.mem_univ i₀)).symm
          symm
          calc ∏ i : Fin d, (2 * (M i : ℝ) + 1)
              = ∏ i ∈ insert i₀ (Finset.univ.erase i₀), (2 * (M i : ℝ) + 1) := by
                  conv_lhs => rw [h0]
            _ = (2 * (M i₀ : ℝ) + 1) * ∏ i ∈ Finset.univ.erase i₀, (2 * (M i : ℝ) + 1) :=
                Finset.prod_insert (Finset.notMem_erase _ _)
            _ = ∏ j : Fin (d - 1), (2 * (M' j : ℝ) + 1) := by
                rw [hi₀, Nat.cast_zero, mul_zero, zero_add, one_mul, ← hrange, Finset.prod_map]
        obtain ⟨r', w, N, hr'le, hprop', hsub', hcard'⟩ :=
          hC_r ⟨d - 1, by omega⟩ v' M'
        refine ⟨r', w, N, by omega, hprop', hsub_drop.trans hsub', ?_⟩
        calc (#(symmGeneralizedAP w N) : ℝ)
            ≤ C_r ⟨d - 1, by omega⟩ * ∏ j : Fin (d - 1), (2 * (M' j : ℝ) + 1) := hcard'
          _ ≤ (C_prev * K_step) * ∏ i : Fin d, (2 * (M i : ℝ) + 1) := by
              rw [hprod_drop]
              refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
              calc C_r ⟨d - 1, by omega⟩ ≤ C_prev := hC_prev_ge _
                _ ≤ C_prev * K_step := le_mul_of_one_le_right (by linarith) hK_step_ge1
      · -- All `M i ≥ 1` and not proper: apply `exists_rank_reduction_symmGeneralizedAP`, then IH.
        push Not at hzero
        have hMpos : ∀ i : Fin d, 1 ≤ M i := fun i ↦ Nat.pos_of_ne_zero (hzero i)
        obtain ⟨r, w₁, N₁, hr_lt, hsub₁, hvol₁⟩ :=
          exists_rank_reduction_symmGeneralizedAP hdpos v M hMpos hprop
        obtain ⟨r', w, N, hr'le, hprop', hsub₂, hcard'⟩ := hC_r ⟨r, hr_lt⟩ w₁ N₁
        refine ⟨r', w, N, by omega, hprop', hsub₁.trans hsub₂, ?_⟩
        calc (#(symmGeneralizedAP w N) : ℝ)
            ≤ C_r ⟨r, hr_lt⟩ * ∏ j : Fin r, (2 * (N₁ j : ℝ) + 1) := hcard'
          _ ≤ C_prev * (K_step * ∏ i : Fin d, (2 * (M i : ℝ) + 1)) :=
              mul_le_mul (hC_prev_ge _) hvol₁ (Finset.prod_nonneg fun _ _ ↦ by positivity)
                (by linarith)
          _ = (C_prev * K_step) * ∏ i : Fin d, (2 * (M i : ℝ) + 1) := by ring

end PropernessReduction

end Finset
