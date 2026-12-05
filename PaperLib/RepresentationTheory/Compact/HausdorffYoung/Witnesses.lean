module

public import PaperLib.RepresentationTheory.Compact.HausdorffYoung.Inequality
public import TauCeti.RepresentationTheory.Compact.FourierPeterWeyl

import TauCeti.RepresentationTheory.Compact.DegreeSum

/-!
# Non-Abelian Attainment and Exponent-Sharpness Witnesses for Hausdorff–Young

Concrete witnesses demonstrating non-vacuity on genuinely non-abelian compact groups and sharpness
of the exponent bound `p ≤ 2` in Kunze's noncommutative Hausdorff–Young inequality:
1. Exact Hausdorff–Young equality for the identity indicator `Set.indicator {1} 1` across the
   entire conjugate range `1 ≤ p ≤ 2 ≤ q ≤ ∞` on every finite discrete group, specialized to
   interior exponents `(p, q) = (3/2, 3)` on the non-abelian symmetric group
   `S_3 = Equiv.Perm (Fin 3)` (which possesses an irreducible representation of dimension `≥ 2`).
2. Strict failure of the Hausdorff–Young inequality at `(p, q) = (4, 4/3)` (`p > 2`) on the
   circle group `Multiplicative (AddCircle (1 : ℝ))` for `f(x) = 1 + fourier 1 x`, where
   `‖f‖_{L^4} = 6^{1/4} < 2^{3/4} = ‖f̂‖_{ℓ^{4/3}}`.

## Main declarations

* `CompactHarmonic.schattenFamilyENorm_fourierOp_indicator_one_eq_eLpNorm`: exact Hausdorff–Young
  equality for `Set.indicator {1} 1` on any finite discrete group.
* `CompactHarmonic.exists_noncomm_perm_three_hausdorffYoung_eq`: non-abelian interior equality
  witness on `Equiv.Perm (Fin 3)` at `(p, q) = (3/2, 3)`.
* `CompactHarmonic.eLpNorm_four_lt_schattenFamilyENorm_fourierOp_addCircle`,
  `CompactHarmonic.exists_gt_two_schattenFamilyENorm_fourierOp_gt_eLpNorm_addCircle`: circle-group
  sharpness witnesses refuting Hausdorff–Young for `p = 4 > 2`.
-/

public section

open Filter MeasureTheory Module TauCeti Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace CompactHarmonic

section Witnesses

/-- **Exact Hausdorff–Young equality for the identity indicator on any finite discrete group.** -/
theorem schattenFamilyENorm_fourierOp_indicator_one_eq_eLpNorm {G ι : Type*} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    {models : ι → IrrepModel ℂ G} (h : IsIrrepSkeleton models)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp2 : p ≤ 2) (hpq : p.HolderConjugate q) :
    let δ : G → ℂ := Set.indicator {1} 1
    schattenFamilyENorm models q (fun i ↦ (models i).fourierOp δ) =
      eLpNorm δ p (haarProb G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have _ : Finite ι := h.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  have _ : p.HolderConjugate q := hpq
  intro δ
  have hcard_pos : 0 < Nat.card G := Nat.card_pos
  have hcard_ne0 : (Nat.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  have hcard_ne_top : (Nat.card G : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hfour (i : ι) : (models i).fourierOp δ =
      ((Nat.card G : ℂ)⁻¹) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (models i).dim)) := by
    rw [(models i).fourierOp_def, integral_haarProb, Finset.sum_eq_single (1 : G)]
    · dsimp only [δ]
      rw [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, one_smul, map_one,
        ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id, ← Complex.coe_smul,
        Complex.ofReal_inv, Complex.ofReal_natCast]
    · intro g _ hg; simp [δ, hg]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hp_ne_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_ne_top
  have hLp : eLpNorm δ p (haarProb G) = (Nat.card G : ℝ≥0∞)⁻¹ ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le Fact.out).ne' hp_ne_top
        (Continuous.aestronglyMeasurable continuous_of_discreteTopology)]
    congr 1; rw [lintegral_fintype, Finset.sum_eq_single (1 : G)]
    · simp [δ, haarProb_singleton, ENNReal.one_rpow]
    · intro g _ hg; simp [δ, hg, ENNReal.zero_rpow_of_pos hp0]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hLp]
  rcases eq_or_ne q ∞ with rfl | hq_ne_top
  · have _ : ∞.HolderConjugate p := hpq.symm
    have hp1 : p = 1 := ENNReal.HolderConjugate.unique ∞ p 1
    subst hp1
    simp only [schattenFamilyENorm_top, ENNReal.toReal_one, one_div_one, ENNReal.rpow_one]
    have hnorm_i (i : ι) : ENNReal.ofReal ‖(models i).fourierOp δ‖ = (Nat.card G : ℝ≥0∞)⁻¹ := by
      have _ : Nontrivial (EuclideanSpace ℂ (Fin (models i).dim)) :=
        (models i).isIrreducible.nontrivial
      rw [hfour i, norm_smul, norm_inv, Complex.norm_natCast, ContinuousLinearMap.norm_id, mul_one,
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast hcard_pos), ENNReal.ofReal_natCast]
    simp_rw [hnorm_i]
    have _ : Nonempty ι := by
      have hsum := h.sum_sq_dim_eq_natCard
      by_contra hne; rw [not_nonempty_iff] at hne
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      exact hcard_pos.ne' hsum.symm
    exact ciSup_const
  · have hpq_r := ENNReal.HolderConjugate.toReal_of_ne_top hp_ne_top hq_ne_top
    have hq0 : 0 < q.toReal := hpq_r.symm.pos
    rw [schattenFamilyENorm_of_ne_top models hq_ne_top, tsum_fintype]
    have hid_sch (i : ι) :
        schattenOpNorm q (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (models i).dim))) =
          ((models i).dim : ℝ) ^ (1 / q.toReal) := by
      let b := (models i).basis
      have hid_eq : ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (models i).dim)) =
          ∑ k : Fin (models i).dim, (1 : ℂ) • InnerProductSpace.rankOne ℂ (b k) (b k) :=
        ContinuousLinearMap.ext fun v ↦ by
          simp only [ContinuousLinearMap.id_apply, sum_apply, one_smul,
            InnerProductSpace.rankOne_apply]
          exact (b.sum_repr' v).symm
      rw [hid_eq, schattenOpNorm_sum_rankOne_orthonormal q b.orthonormal b.orthonormal,
        PiLp.norm_eq_sum hq0]; simp
    have hterm (i : ι) :
        ((models i).dim : ℝ≥0∞) *
            ENNReal.ofReal (schattenOpNorm q ((models i).fourierOp δ)) ^ q.toReal =
          (((models i).dim ^ 2 : ℕ) : ℝ≥0∞) * (Nat.card G : ℝ≥0∞)⁻¹ ^ q.toReal := by
      rw [hfour i, schattenOpNorm_smul, norm_inv, Complex.norm_natCast, hid_sch i,
        ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast hcard_pos), ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hq0.le),
        ENNReal.ofReal_natCast, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      push_cast; rw [sq]; ring
    simp_rw [hterm, ← Finset.sum_mul, ← Nat.cast_sum, h.sum_sq_dim_eq_natCard]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one, ENNReal.inv_rpow,
      ← ENNReal.rpow_neg_one (Nat.card G : ℝ≥0∞),
      ← ENNReal.rpow_add _ _ hcard_ne0 hcard_ne_top,
      ← ENNReal.rpow_neg (Nat.card G : ℝ≥0∞)]
    congr 1; rw [one_div, one_div]; linarith [hpq_r.inv_add_inv_eq_one]

/-- Discrete topology on `Equiv.Perm (Fin 3)` for noncommutative Hausdorff–Young witnesses. -/
local instance instTopologicalSpacePermFinThreeHY : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥

/-- `DiscreteTopology` instance on `Equiv.Perm (Fin 3)`. -/
local instance instDiscreteTopologyPermFinThreeHY : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩

/-- Borel measurable space on `Equiv.Perm (Fin 3)` for noncommutative Hausdorff–Young witnesses. -/
local instance instMeasurableSpacePermFinThreeHY : MeasurableSpace (Equiv.Perm (Fin 3)) :=
  borel (Equiv.Perm (Fin 3))

/-- `BorelSpace` instance on `Equiv.Perm (Fin 3)`. -/
local instance instBorelSpacePermFinThreeHY : BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩

/-- **Non-abelian interior equality witness on `S_3 = Equiv.Perm (Fin 3)`** (equipped with the
discrete topology and Borel σ-algebra). -/
theorem exists_noncomm_perm_three_hausdorffYoung_eq :
    (∃ g h : Equiv.Perm (Fin 3), g * h ≠ h * g) ∧
    (∃ π : IrrepClass ℂ (Equiv.Perm (Fin 3)), 2 ≤ (IrrepClass.model π).dim) ∧
    ∃ (f : Equiv.Perm (Fin 3) → ℂ) (p q : ℝ≥0∞) (_ : Fact (1 ≤ p)) (_ : Fact (1 ≤ q)),
      1 < p ∧ p < 2 ∧ p.HolderConjugate q ∧ Integrable f (haarProb (Equiv.Perm (Fin 3))) ∧
      schattenFamilyENorm (IrrepClass.model (𝕜 := ℂ) (G := Equiv.Perm (Fin 3))) q
          (fun π ↦ (IrrepClass.model π).fourierOp f) =
        eLpNorm f p (haarProb (Equiv.Perm (Fin 3))) ∧
      0 < eLpNorm f p (haarProb (Equiv.Perm (Fin 3))) ∧
      eLpNorm f p (haarProb (Equiv.Perm (Fin 3))) < ∞ := by
  let G := Equiv.Perm (Fin 3)
  have hnoncomm : ∃ g h : G, g * h ≠ h * g := by
    refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, fun heq ↦ ?_⟩
    have h0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 =
        (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 :=
      congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) heq
    exact absurd h0 (by decide)
  have hdim2 : ∃ π : IrrepClass ℂ G, 2 ≤ (IrrepClass.model π).dim := by
    by_contra hall; push Not at hall
    have hdim1 (π : IrrepClass ℂ G) : (IrrepClass.model π).dim = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp (hall π)) (IrrepClass.model π).dim_pos
    obtain ⟨g, h, hgh⟩ := hnoncomm
    have hsep (π : IrrepClass ℂ G) :
        (IrrepClass.model π).fourierOp (Set.indicator {g * h} (1 : G → ℂ)) =
          (IrrepClass.model π).fourierOp (Set.indicator {h * g} (1 : G → ℂ)) := by
      have hcomm_rep : (IrrepClass.model π).rep (g * h) = (IrrepClass.model π).rep (h * g) := by
        rw [map_mul, map_mul]
        refine ContinuousLinearMap.ext fun v ↦ ?_
        let b := (IrrepClass.model π).basis
        let i0 : Fin (IrrepClass.model π).dim := ⟨0, (IrrepClass.model π).dim_pos⟩
        have h1 (u : EuclideanSpace ℂ (Fin (IrrepClass.model π).dim)) :
            u = ⟪b i0, u⟫_ℂ • b i0 := by
          have hs := (b.sum_repr' u).symm
          rw [Finset.sum_eq_single i0] at hs
          · exact hs
          · intro j _ hji; exfalso; apply hji; apply Fin.ext
            have hj : j.1 < 1 := (hdim1 π) ▸ j.2
            simpa [i0] using Nat.lt_one_iff.mp hj
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        have hact (x : G) (u : EuclideanSpace ℂ (Fin (IrrepClass.model π).dim)) :
            (IrrepClass.model π).rep x u = ⟪b i0, (IrrepClass.model π).rep x (b i0)⟫_ℂ • u := by
          calc (IrrepClass.model π).rep x u
              = (IrrepClass.model π).rep x (⟪b i0, u⟫_ℂ • b i0) :=
                congrArg ((IrrepClass.model π).rep x) (h1 u)
            _ = ⟪b i0, u⟫_ℂ • (⟪b i0, (IrrepClass.model π).rep x (b i0)⟫_ℂ • b i0) := by
                rw [map_smul, ← h1 ((IrrepClass.model π).rep x (b i0))]
            _ = ⟪b i0, (IrrepClass.model π).rep x (b i0)⟫_ℂ • (⟪b i0, u⟫_ℂ • b i0) := by
                rw [smul_smul, mul_comm, ← smul_smul]
            _ = ⟪b i0, (IrrepClass.model π).rep x (b i0)⟫_ℂ • u := by rw [← h1 u]
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        rw [hact g ((IrrepClass.model π).rep h v), hact h v,
          hact h ((IrrepClass.model π).rep g v), hact g v, smul_smul, smul_smul, mul_comm]
      rw [(IrrepClass.model π).fourierOp_def, (IrrepClass.model π).fourierOp_def,
        integral_haarProb, integral_haarProb,
        Finset.sum_eq_single (g * h), Finset.sum_eq_single (h * g)]
      · simp [hcomm_rep]
      · intro x _ hx; simp [hx]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · intro x _ hx; simp [hx]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have hae0 := ae_eq_zero_of_fourierOp_eq_zero (isIrrepSkeleton_model ℂ G)
      (f := Set.indicator {g * h} (1 : G → ℂ) - Set.indicator {h * g} (1 : G → ℂ))
      Integrable.of_finite fun π ↦ by
        rw [(IrrepClass.model π).fourierOp_sub Integrable.of_finite Integrable.of_finite,
          hsep π, sub_self]
    have hpt := congrFun (eq_of_ae_eq_haarProb G hae0) (g * h)
    simp [hgh] at hpt
  have h1p : (1 : ℝ≥0∞) ≤ (3 : ℝ≥0∞) / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
  have h1q : (1 : ℝ≥0∞) ≤ 3 := by norm_num
  have hp2 : ((3 : ℝ≥0∞) / 2) ≤ 2 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
  have hpq : ((3 : ℝ≥0∞) / 2).HolderConjugate 3 := ENNReal.HolderConjugate.of_toReal <| by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, Real.holderConjugate_iff]
    norm_num
  have _ : Fact (1 ≤ (3 : ℝ≥0∞) / 2) := ⟨h1p⟩
  have _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨h1q⟩
  have hmem_ind : MemLp (Set.indicator {1} (1 : G → ℂ)) ((3 : ℝ≥0∞) / 2) (haarProb G) :=
    MemLp.of_bound (Continuous.aestronglyMeasurable continuous_of_discreteTopology) 1
      (.of_forall fun x ↦ by by_cases hx : x = 1 <;> simp [hx])
  refine ⟨hnoncomm, hdim2, Set.indicator {1} 1, (3 : ℝ≥0∞) / 2, 3, ⟨h1p⟩, ⟨h1q⟩, ?_, ?_, hpq,
    Integrable.of_finite,
    schattenFamilyENorm_fourierOp_indicator_one_eq_eLpNorm (isIrrepSkeleton_model ℂ G) hp2 hpq,
    ?_, hmem_ind.eLpNorm_lt_top⟩
  · rw [ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
  · rw [ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
  · have hp_ne0 : ((3 : ℝ≥0∞) / 2) ≠ 0 := by positivity
    have hp_ne_top : ((3 : ℝ≥0∞) / 2) ≠ ∞ := ENNReal.div_ne_top ENNReal.ofNat_ne_top two_ne_zero
    have hp_pos : 0 < ((3 : ℝ≥0∞) / 2).toReal := ENNReal.toReal_pos hp_ne0 hp_ne_top
    have hlt_top := hmem_ind.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top
      (Continuous.aestronglyMeasurable continuous_of_discreteTopology)] at hlt_top ⊢
    have hlint_ne_top :
        (∫⁻ x : G, ‖(Set.indicator {1} (1 : G → ℂ)) x‖ₑ ^ ((3 : ℝ≥0∞) / 2).toReal ∂haarProb G) ≠
          ∞ := by
      have hpow := ENNReal.rpow_lt_top_of_nonneg hp_pos.le hlt_top.ne
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
      exact hpow.ne
    refine ENNReal.rpow_pos (pos_iff_ne_zero.mpr ?_) hlint_ne_top
    rw [lintegral_fintype, Finset.sum_eq_single (1 : G)]
    · simp [haarProb_singleton, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]
    · intro g _ hg; simp [hg]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Positive period witness `0 < (1 : ℝ)` for `AddCircle (1 : ℝ)`. -/
local instance instFactZeroLtOneHY : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Exponent witness `1 ≤ (4 : ℝ≥0∞) / 3` for the `p = 4`, `q = 4 / 3` circle sharpness bound. -/
local instance instFactOneLeFourDivThreeHY : Fact ((1 : ℝ≥0∞) ≤ 4 / 3) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]; norm_num⟩

/-- **Sharpness witness on the circle group for `p = 4 > 2`:** for
`f(x) = 1 + fourier 1 (Multiplicative.toAdd x)` on `Multiplicative (AddCircle (1 : ℝ))`,
`eLpNorm f 4 (haarProb G) < schattenFamilyENorm (fourierIrrepModel 1) (4/3) f̂`. -/
theorem eLpNorm_four_lt_schattenFamilyENorm_fourierOp_addCircle :
    let G := Multiplicative (AddCircle (1 : ℝ))
    let f : G → ℂ := fun x ↦ 1 + fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd x)
    eLpNorm f 4 (haarProb G) <
      schattenFamilyENorm (fourierIrrepModel (1 : ℝ)) ((4 : ℝ≥0∞) / 3)
        (fun n ↦ (fourierIrrepModel (1 : ℝ) n).fourierOp f) := by
  intro G f
  have hf_cont : Continuous f :=
    continuous_const.add ((fourier (T := (1 : ℝ)) 1).continuous.comp continuous_id)
  have hnorm4_pt (x : AddCircle (1 : ℝ)) :
      ((‖(1 : ℂ) + fourier (T := (1 : ℝ)) 1 x‖ ^ 4 : ℝ) : ℂ) =
        6 + 4 * fourier (T := (1 : ℝ)) 1 x + 4 * fourier (T := (1 : ℝ)) (-1) x +
          fourier (T := (1 : ℝ)) 2 x + fourier (T := (1 : ℝ)) (-2) x := by
    set z : ℂ := fourier (T := (1 : ℝ)) 1 x
    have hz_conj : conj z = fourier (T := (1 : ℝ)) (-1) x :=
      (fourier_neg (T := (1 : ℝ)) (n := 1) (x := x)).symm
    have hz_mul : z * conj z = 1 := by
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        show ‖z‖ = 1 by simp [z, fourier_apply]]; norm_num
    have hz2 : z * z = fourier (T := (1 : ℝ)) 2 x :=
      (fourier_add (T := (1 : ℝ)) (m := 1) (n := 1) (x := x)).symm
    have hzc2 : conj z * conj z = fourier (T := (1 : ℝ)) (-2) x := by
      rw [hz_conj]; exact (fourier_add (T := (1 : ℝ)) (m := -1) (n := -1) (x := x)).symm
    have hsq : ((‖(1 : ℂ) + z‖ ^ 2 : ℝ) : ℂ) = 2 + z + conj z := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_add, map_one]
      linear_combination hz_mul
    calc ((‖(1 : ℂ) + z‖ ^ 4 : ℝ) : ℂ)
        = ((‖(1 : ℂ) + z‖ ^ 2 : ℝ) : ℂ) * ((‖(1 : ℂ) + z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = (2 + z + conj z) * (2 + z + conj z) := by rw [hsq]
      _ = 6 + 4 * z + 4 * conj z + z * z + conj z * conj z := by linear_combination 2 * hz_mul
      _ = _ := by rw [hz2, hzc2, hz_conj]
  have hint_fourier_ne (n : ℤ) (hn : n ≠ 0) :
      ∫ x : AddCircle (1 : ℝ), fourier (T := (1 : ℝ)) n x ∂AddCircle.haarAddCircle = 0 := by
    have h0 := orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ))) 0 n
    rw [ContinuousMap.inner_toLp] at h0
    simpa [hn.symm] using h0
  have hint4 : ∫ x : G, ‖f x‖ ^ 4 ∂haarProb G = 6 := by
    have hcast : ((∫ x : G, ‖f x‖ ^ 4 ∂haarProb G : ℝ) : ℂ) = 6 := by
      refine (integral_ofReal (𝕜 := ℂ) (f := fun x : G ↦ ‖f x‖ ^ 4)).symm.trans ?_
      rw [haarProb_eq_haarAddCircle]
      change ∫ x : AddCircle (1 : ℝ), ((‖(1 : ℂ) + fourier (T := (1 : ℝ)) 1 x‖ ^ 4 : ℝ) : ℂ)
        ∂AddCircle.haarAddCircle = 6
      simp_rw [hnorm4_pt]
      have hi (n : ℤ) : Integrable (fun x : AddCircle (1 : ℝ) ↦ fourier (T := (1 : ℝ)) n x)
          AddCircle.haarAddCircle :=
        (fourier (T := (1 : ℝ)) n).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_add (((integrable_const (6 : ℂ)).fun_add ((hi 1).const_mul 4)).fun_add
            ((hi (-1)).const_mul 4) |>.fun_add (hi 2)) (hi (-2)),
        integral_add (((integrable_const (6 : ℂ)).fun_add ((hi 1).const_mul 4)).fun_add
            ((hi (-1)).const_mul 4)) (hi 2),
        integral_add ((integrable_const (6 : ℂ)).fun_add ((hi 1).const_mul 4))
          ((hi (-1)).const_mul 4),
        integral_add (integrable_const (6 : ℂ)) ((hi 1).const_mul 4),
        integral_const_mul, integral_const_mul,
        hint_fourier_ne 1 (by decide), hint_fourier_ne (-1) (by decide),
        hint_fourier_ne 2 (by decide), hint_fourier_ne (-2) (by decide)]
      simp
    exact Complex.ofReal_injective hcast
  have hLp4 : eLpNorm f 4 (haarProb G) = ENNReal.ofReal (6 ^ ((1 : ℝ) / 4)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hf_cont.aestronglyMeasurable, ENNReal.toReal_ofNat]
    have hf4_int : Integrable (fun x : G ↦ ‖f x‖ ^ 4) (haarProb G) :=
      integrable_continuousMap G ⟨fun x ↦ ‖f x‖ ^ 4, hf_cont.norm.pow 4⟩
    have hlint : ∫⁻ x : G, ‖f x‖ₑ ^ (4 : ℝ) ∂haarProb G = ENNReal.ofReal 6 := by
      rw [← hint4, ofReal_integral_eq_lintegral_ofReal hf4_int
        (.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 4)]
      exact lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ENNReal.rpow_ofNat]
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  have hfour_n (n : ℤ) :
      (fourierIrrepModel (1 : ℝ) n).fourierOp f =
        ((if n = 0 ∨ n = 1 then (1 : ℂ) else 0)) •
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (fourierIrrepModel (1 : ℝ) n).dim)) := by
    let m := fourierIrrepModel (1 : ℝ) n
    have hf_int : Integrable f (haarProb G) := integrable_continuousMap G ⟨f, hf_cont⟩
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
    rw [m.inner_fourierOp_right hf_int u v, smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_right]
    have hrep_inner (x : G) :
        ⟪m.rep x u, v⟫_ℂ = fourier (T := (1 : ℝ)) (-n) (Multiplicative.toAdd x) * ⟪u, v⟫_ℂ := by
      rw [fourierIrrepModel_rep_apply, inner_smul_left,
        (fourier_neg (T := (1 : ℝ)) (n := n) (x := Multiplicative.toAdd x)).symm]
    simp_rw [hrep_inner, ← mul_assoc]; rw [integral_mul_const]; congr 1
    rw [haarProb_eq_haarAddCircle]
    change ∫ x : AddCircle (1 : ℝ),
      (1 + fourier (T := (1 : ℝ)) 1 x) * fourier (T := (1 : ℝ)) (-n) x ∂AddCircle.haarAddCircle = _
    have hmul_pt (x : AddCircle (1 : ℝ)) :
        (1 + fourier (T := (1 : ℝ)) 1 x) * fourier (T := (1 : ℝ)) (-n) x =
          fourier (T := (1 : ℝ)) (-n) x + fourier (T := (1 : ℝ)) (1 - n) x := by
      rw [add_mul, one_mul, ← fourier_add (T := (1 : ℝ)) (m := 1) (n := -n) (x := x),
        sub_eq_add_neg]
    simp_rw [hmul_pt]
    have hi (k : ℤ) : Integrable (fun x : AddCircle (1 : ℝ) ↦ fourier (T := (1 : ℝ)) k x)
        AddCircle.haarAddCircle :=
      (fourier (T := (1 : ℝ)) k).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add (hi (-n)) (hi (1 - n))]
    by_cases h0 : n = 0
    · subst h0
      rw [show (1 : ℤ) - 0 = 1 by norm_num, hint_fourier_ne 1 (by decide), add_zero]
      simp
    · by_cases h1 : n = 1
      · subst h1
        rw [hint_fourier_ne (-1) (by decide), zero_add, show (1 : ℤ) - 1 = 0 by norm_num]
        simp
      · rw [hint_fourier_ne (-n) (neg_ne_zero.mpr h0),
          hint_fourier_ne (1 - n) (sub_ne_zero.mpr (Ne.symm h1))]
        simp [h0, h1]
  have hq_ne_top : ((4 : ℝ≥0∞) / 3) ≠ ∞ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  have hq_toReal : ((4 : ℝ≥0∞) / 3).toReal = (4 : ℝ) / 3 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  have hsch_n (n : ℤ) :
      schattenOpNorm ((4 : ℝ≥0∞) / 3) ((fourierIrrepModel (1 : ℝ) n).fourierOp f) =
        if n = 0 ∨ n = 1 then 1 else 0 := by
    rw [hfour_n n, schattenOpNorm_smul]
    have hid1 : schattenOpNorm ((4 : ℝ≥0∞) / 3)
        (ContinuousLinearMap.id ℂ
          (EuclideanSpace ℂ (Fin (fourierIrrepModel (1 : ℝ) n).dim))) = 1 := by
      let b := (fourierIrrepModel (1 : ℝ) n).basis
      have hid_eq : ContinuousLinearMap.id ℂ
          (EuclideanSpace ℂ (Fin (fourierIrrepModel (1 : ℝ) n).dim)) =
          ∑ k : Fin (fourierIrrepModel (1 : ℝ) n).dim,
            (1 : ℂ) • InnerProductSpace.rankOne ℂ (b k) (b k) :=
        ContinuousLinearMap.ext fun v ↦ by
          simp only [ContinuousLinearMap.id_apply, sum_apply, one_smul,
            InnerProductSpace.rankOne_apply]
          exact (b.sum_repr' v).symm
      rw [hid_eq, schattenOpNorm_sum_rankOne_orthonormal _ b.orthonormal b.orthonormal,
        PiLp.norm_eq_sum (by rw [hq_toReal]; norm_num)]
      simp [fourierIrrepModel_dim]
    rw [hid1, mul_one]; split_ifs <;> simp
  have hdual : schattenFamilyENorm (fourierIrrepModel (1 : ℝ)) ((4 : ℝ≥0∞) / 3)
      (fun n ↦ (fourierIrrepModel (1 : ℝ) n).fourierOp f) =
        ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 4)) := by
    rw [schattenFamilyENorm_of_ne_top _ hq_ne_top, hq_toReal]
    have htsum : (∑' n : ℤ, ((fourierIrrepModel (1 : ℝ) n).dim : ℝ≥0∞) *
        ENNReal.ofReal (schattenOpNorm ((4 : ℝ≥0∞) / 3)
          ((fourierIrrepModel (1 : ℝ) n).fourierOp f)) ^ ((4 : ℝ) / 3)) = ENNReal.ofReal 2 := by
      rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) fun n hn ↦ by
        have h0 : ¬(n = 0 ∨ n = 1) := by simpa using hn
        simp [hsch_n n, h0, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]]
      simp [fourierIrrepModel_dim, hsch_n, ENNReal.ofReal_ofNat]; norm_num
    rw [htsum, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    congr 1; norm_num
  rw [hLp4, hdual, ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos zero_lt_two _)]
  have hpow4 : ((6 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 < ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 := by
    rw [← Real.rpow_natCast ((6 : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 4 (Real.rpow_nonneg (by norm_num) _) hpow4

/-- **Existential sharpness witness:** the hypothesis `p ≤ 2` in
`schattenFamilyENorm_fourierOp_le_eLpNorm` is sharp (fails for `p = 4`, `q = 4/3` on the circle
group `Multiplicative (AddCircle (1 : ℝ))`). -/
theorem exists_gt_two_schattenFamilyENorm_fourierOp_gt_eLpNorm_addCircle :
    ∃ (f : Multiplicative (AddCircle (1 : ℝ)) → ℂ) (p q : ℝ≥0∞)
      (_ : Fact (1 ≤ p)) (_ : Fact (1 ≤ q)),
      2 < p ∧ p.HolderConjugate q ∧
      Integrable f (haarProb (Multiplicative (AddCircle (1 : ℝ)))) ∧
      eLpNorm f p (haarProb (Multiplicative (AddCircle (1 : ℝ)))) <
        schattenFamilyENorm (fourierIrrepModel (1 : ℝ)) q
          (fun n ↦ (fourierIrrepModel (1 : ℝ) n).fourierOp f) := by
  have h1p : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have h1q : (1 : ℝ≥0∞) ≤ (4 : ℝ≥0∞) / 3 := Fact.out
  let f : Multiplicative (AddCircle (1 : ℝ)) → ℂ :=
    fun x ↦ 1 + fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd x)
  have hf_cont : Continuous f :=
    continuous_const.add ((fourier (T := (1 : ℝ)) 1).continuous.comp continuous_id)
  refine ⟨f, 4, (4 : ℝ≥0∞) / 3, ⟨h1p⟩, ⟨h1q⟩, by norm_num, ?_,
    integrable_continuousMap _ ⟨f, hf_cont⟩,
    eLpNorm_four_lt_schattenFamilyENorm_fourierOp_addCircle⟩
  refine ENNReal.HolderConjugate.of_toReal ?_
  rw [ENNReal.toReal_ofNat, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat,
    Real.holderConjugate_iff]; norm_num

end Witnesses

end CompactHarmonic
