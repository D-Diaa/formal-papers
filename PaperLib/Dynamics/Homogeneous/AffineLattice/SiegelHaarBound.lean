module

public import PaperLib.Dynamics.Homogeneous.AffineLattice.SiegelTupleIntegrability

import PaperLib.RepresentationTheory.BanachPropertyT.SiegelLogMoments
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Haar Integrability on HKZ Siegel Sets and $X_d$ Lattice-Moment Bounds

This module transfers Fubini--polar integrability from `PaperLib.Dynamics.slSiegelTupleSet` to HKZ
Siegel
sets in $\mathrm{SL}(d, \mathbb{R})$ and establishes finite lattice-point moments and uniform $L^1$
dominating bounds on $X_d = \mathrm{SL}(d, \mathbb{R}) / \mathrm{SL}(d, \mathbb{Z})$ for every
$d \ge 2$ under standard Lean axioms:

1. **Cone comparison and transpose invariance**:
   transfers integrability via `slConeMap` / `slGlPosHaar` to `PaperLib.Dynamics.hkzSiegelLeftSet d`
   and
   via matrix transpose invariance of Haar measure to `PaperLib.Dynamics.hkzSiegelRightSet d`
   (`PaperLib.Dynamics.lintegral_inv_prod_gramSchmidt_hkzSiegelLeftSet_lt_top`,
   `PaperLib.Dynamics.lintegral_inv_prod_gramSchmidt_hkzSiegelRightSet_lt_top`).
2. **HKZ fundamental domain and $X_d$ moment bounds**:
   constructs an HKZ Borel fundamental domain `PaperLib.Dynamics.hkzFundDomain d ⊆
   PaperLib.Dynamics.hkzSiegelRightSet d`, proves
   `PaperLib.Dynamics.measurable_encard_unimodularLattice_inter`,
   `PaperLib.Dynamics.measurable_encard_unimodularLattice_sdiff_zero_inter`,
   `PaperLib.Dynamics.lintegral_encard_unimodularLattice_closedBall_lt_top`, and constructs the
   uniform
   $L^1$ dominating function `PaperLib.Dynamics.hkzDominatingBound d` on $X_d$ for closed balls
   $\overline{B}(0, n)$.

## Main declarations

- `PaperLib.Dynamics.lintegral_inv_prod_gramSchmidt_hkzSiegelLeftSet_lt_top`,
  `PaperLib.Dynamics.lintegral_inv_prod_gramSchmidt_hkzSiegelRightSet_lt_top`.
- `PaperLib.Dynamics.hkzFundDomain`, `PaperLib.Dynamics.measurableSet_hkzFundDomain`,
  `PaperLib.Dynamics.hkzFundDomain_subset_hkzSiegelRightSet`,
  `PaperLib.Dynamics.isFundamentalDomain_hkzFundDomain`.
- `PaperLib.Dynamics.measurable_encard_unimodularLattice_inter`,
  `PaperLib.Dynamics.measurable_encard_unimodularLattice_sdiff_zero_inter`,
  `PaperLib.Dynamics.lintegral_encard_unimodularLattice_closedBall_lt_top`.
- `PaperLib.Dynamics.hkzDominatingBound`, `PaperLib.Dynamics.integrable_hkzDominatingBound`,
  `PaperLib.Dynamics.encard_unimodularLattice_sdiff_zero_closedBall_div_le_hkzDominatingBound`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal Matrix MatrixGroups NNReal Pointwise RealInnerProductSpace
open _root_.Dynamics

namespace PaperLib.Dynamics

/-- Uniform $L^1$ dominating function on $X_d = \mathrm{SL}(d, \mathbb{R}) / \mathrm{SL}(d,
\mathbb{Z})$ bounding $|(\Lambda \setminus \{0\}) \cap \overline{B}(0, n)| /
\mathrm{vol}(\overline{B}(0, n))$ for all $n \ge 1$ via HKZ fundamental domain
automorphization. -/
@[expose] noncomputable def hkzDominatingBound (d : ℕ)
    (x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d) : ℝ :=
  (QuotientGroup.automorphize (Γ := specialLinearIntSubgroup d)
    ((hkzSiegelRightSet d).indicator fun g ↦ ENNReal.ofReal
      ((volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        hkzSiegelConstant d * ∑ m : Fin d,
          (∏ j : Fin (m.1 + 1),
            ‖gramSchmidt ℝ (matrixCols g.1)
              ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹)) x).toReal

/-- Definitional unfolding of `PaperLib.Dynamics.hkzDominatingBound`. -/
theorem hkzDominatingBound_def (d : ℕ)
    (x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d) :
    hkzDominatingBound d x =
      (QuotientGroup.automorphize (Γ := specialLinearIntSubgroup d)
        ((hkzSiegelRightSet d).indicator fun g ↦ ENNReal.ofReal
          ((volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
            hkzSiegelConstant d * ∑ m : Fin d,
              (∏ j : Fin (m.1 + 1),
                ‖gramSchmidt ℝ (matrixCols g.1)
                  ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹)) x).toReal := rfl

end PaperLib.Dynamics

end

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal Matrix MatrixGroups NNReal Pointwise RealInnerProductSpace
open _root_.Dynamics

namespace PaperLib.Dynamics

section ConeComparisonAndTranspose

private instance instDiscreteTopologySpecialLinearIntSubgroup' (d : ℕ) :
    DiscreteTopology (specialLinearIntSubgroup d) :=
  discreteTopology_specialLinearIntSubgroup d

private instance instCountableSpecialLinearIntSubgroup' (d : ℕ) :
    Countable (specialLinearIntSubgroup d) :=
  (specialLinearIntSubgroup d).countable_of_discreteTopology

private instance instCountableOpSpecialLinearInt' (d : ℕ) :
    Countable (specialLinearIntSubgroup d).op :=
  (Subgroup.equivOp (specialLinearIntSubgroup d)).symm.injective.countable

private instance instIsMulRightInvariantSLHaar' (d : ℕ) :
    (Measure.haar : Measure SL(d, ℝ)).IsMulRightInvariant :=
  isMulRightInvariant_slHaar d

private instance instSMulInvariantMeasureOpSL' (d : ℕ) :
    SMulInvariantMeasure (specialLinearIntSubgroup d).op SL(d, ℝ) Measure.haar :=
  ⟨fun γ s _ ↦ by
    change (Measure.haar : Measure SL(d, ℝ)) ((· * MulOpposite.unop γ.1) ⁻¹' s) = _
    exact measure_preimage_mul_right Measure.haar (MulOpposite.unop γ.1) s⟩

private lemma measurable_matrixCols_sl (d : ℕ) :
    Measurable (fun g : SL(d, ℝ) ↦ fun j : Fin d ↦ matrixCols g.1 j) := by
  rw [measurable_pi_iff]; intro j
  have heq : (fun g : SL(d, ℝ) ↦ matrixCols g.1 j) =
      fun g ↦ WithLp.toLp 2 (fun i ↦ g.1 i j) := by
    funext g; ext i; exact matrixCols_apply_ofLp g.1 j i
  rw [heq]
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ ((continuous_apply_apply i j).comp
      (continuous_subtype_val : Continuous fun g : SL(d, ℝ) ↦ g.1)).measurable)

private def slMulLeftLin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → Fin n → ℝ) →ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun A i j := (B * Matrix.of A) i j
  map_add' A C := by
    funext i j; simp only [Pi.add_apply]
    change (B * (Matrix.of A + Matrix.of C)) i j = (B * Matrix.of A) i j + (B * Matrix.of C) i j
    rw [Matrix.mul_add, Matrix.add_apply]
  map_smul' c A := by
    funext i j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    change (B * (c • Matrix.of A)) i j = c * (B * Matrix.of A) i j
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

private lemma det_slMulLeftLin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.det (slMulLeftLin B) = B.det ^ n := by
  let e : (Fin n → Fin n → ℝ) ≃ₗ[ℝ] (Fin n → Fin n → ℝ) :=
    { toFun := fun A j i ↦ A i j, invFun := fun A i j ↦ A j i
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hconj : e.toLinearMap.comp ((slMulLeftLin B).comp e.symm.toLinearMap) =
      LinearMap.pi fun j : Fin n ↦ (Matrix.toLin' B).comp (LinearMap.proj j) := by
    refine LinearMap.ext fun A ↦ funext fun j ↦ funext fun i ↦ ?_
    simp [slMulLeftLin, Matrix.mulVec, dotProduct, Matrix.mul_apply, e]
  have hdet := LinearMap.det_conj (slMulLeftLin B) e
  rw [hconj, LinearMap.det_pi] at hdet
  rw [← hdet]; simp [LinearMap.det_toLin']

private noncomputable def slGlPosHaar (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  (volume.restrict {A : Fin n → Fin n → ℝ | 0 < (Matrix.of A).det}).withDensity
    (fun A ↦ ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹))

private def slPosRealSubgroup : Subgroup ℝˣ where
  carrier := {u : ℝˣ | (0 : ℝ) < (u : ℝ)}
  mul_mem' ha hb := by change (0 : ℝ) < ((_ * _ : ℝˣ) : ℝ); rw [Units.val_mul]; exact mul_pos ha hb
  one_mem' := by change (0 : ℝ) < ((1 : ℝˣ) : ℝ); simp
  inv_mem' ha := by
    change (0 : ℝ) < ((_⁻¹ : ℝˣ) : ℝ); rw [Units.val_inv_eq_inv_val]; exact inv_pos.mpr ha

private lemma slPosReal_isInducing :
    IsInducing (fun u : slPosRealSubgroup ↦ (u.1 : ℝ)) := by
  let f : slPosRealSubgroup → ℝ := fun u ↦ (u.1 : ℝ)
  have hf_cont : Continuous f := Units.continuous_val.comp continuous_subtype_val
  let invR : ℝ → ℝ × ℝᵐᵒᵖ := fun x ↦ (x, MulOpposite.op x⁻¹)
  have hcomp : (fun u : slPosRealSubgroup ↦ Units.embedProduct ℝ u.1) = invR ∘ f := by
    funext u; exact Prod.ext rfl (MulOpposite.unop_injective (Units.val_inv_eq_inv_val u.1))
  have hEmb_ind : IsInducing (fun u : slPosRealSubgroup ↦ Units.embedProduct ℝ u.1) :=
    Units.isInducing_embedProduct.comp IsInducing.subtypeVal
  have hinv_cont : ContinuousOn invR (Set.range f) := by
    refine ContinuousOn.prodMk continuousOn_id (MulOpposite.continuous_op.comp_continuousOn ?_)
    refine continuousOn_inv₀.mono fun x ⟨u, hu⟩ ↦ hu ▸ u.2.ne'
  rw [isInducing_iff_nhds]; intro u
  refine le_antisymm hf_cont.continuousAt.tendsto.le_comap ?_
  have h1 : nhds u = comap (invR ∘ f) (nhds (invR (f u))) := by
    have hpt : Units.embedProduct ℝ u.1 = invR (f u) := congrFun hcomp u
    rw [← hcomp, ← hpt]; exact hEmb_ind.nhds_eq_comap u
  rw [h1, ← Filter.comap_comap]
  have hmem : Set.range f ∈ nhds (f u) :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds u.2) fun x hx ↦
      ⟨⟨Units.mk0 x (hx : (0 : ℝ) < x).ne',
        show (0 : ℝ) < (Units.mk0 x (hx : (0 : ℝ) < x).ne' : ℝ) from hx⟩, rfl⟩
  exact Filter.comap_mono (hinv_cont.continuousAt hmem).tendsto.le_comap

private def slConeMap (n : ℕ) (p : slPosRealSubgroup × SL(n, ℝ)) : Fin n → Fin n → ℝ :=
  fun i j ↦ (p.1.1 : ℝ) * p.2.1 i j

private lemma lintegral_siegelLeftSet_lt_top_of_slSiegelTupleSet {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure SL(n, ℝ)) [μ.IsHaarMeasure]
    {f : (Fin n → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞} (hf_meas : Measurable f)
    (hf_scale : ∀ (t : ℝ), (1 / 2 : ℝ) < t → t < 1 → ∀ g ∈ siegelLeftSet n,
      f (fun j ↦ matrixCols g.1ᵀ j) ≤ f (fun j ↦ t • matrixCols g.1ᵀ j))
    (hf_fin : ∫⁻ x in slSiegelTupleSet n n, f x ∂volume < ⊤) :
    ∫⁻ g in siegelLeftSet n, f (fun j ↦ matrixCols g.1ᵀ j) ∂μ < ⊤ := by
  have : BorelSpace slPosRealSubgroup := by
    refine ⟨?_⟩
    change (inferInstance : MeasurableSpace slPosRealSubgroup) = borel slPosRealSubgroup
    have hms : (inferInstance : MeasurableSpace slPosRealSubgroup) =
        MeasurableSpace.comap (fun u : slPosRealSubgroup ↦ (u.1 : ℝ)) inferInstance := by
      change MeasurableSpace.comap Subtype.val (MeasurableSpace.comap Units.val inferInstance) = _
      rw [MeasurableSpace.comap_comp]; rfl
    rw [hms, BorelSpace.measurable_eq (α := ℝ), ← borel_comap, ← slPosReal_isInducing.eq_induced]
  have : LocallyCompactSpace slPosRealSubgroup := by
    have : LocallyCompactSpace ℝˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
    have hopen : IsOpen (slPosRealSubgroup : Set ℝˣ) := by
      rw [show (slPosRealSubgroup : Set ℝˣ) = {u : ℝˣ | (0 : ℝ) < (u : ℝ)} from rfl]
      exact isOpen_lt continuous_const Units.continuous_val
    exact hopen.locallyCompactSpace
  have : SecondCountableTopology slPosRealSubgroup := slPosReal_isInducing.secondCountableTopology
  let posDetSet : Set (Fin n → Fin n → ℝ) := {A | 0 < (Matrix.of A).det}
  have hcont_det : Continuous (fun A : Fin n → Fin n → ℝ ↦ (Matrix.of A).det) :=
    Continuous.matrix_det (continuous_matrix fun i j ↦ continuous_apply_apply i j)
  have hopen_posDet : IsOpen posDetSet := isOpen_lt continuous_const hcont_det
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hΦ_mem : ∀ q : slPosRealSubgroup × SL(n, ℝ), slConeMap n q ∈ posDetSet := fun q ↦ by
    change 0 < (Matrix.of (slConeMap n q)).det
    have hmat : Matrix.of (slConeMap n q) = (q.1.1 : ℝ) • q.2.1 := by ext i j; rfl
    rw [hmat, Matrix.det_smul, Fintype.card_fin, q.2.2, mul_one]; exact pow_pos q.1.2 n
  have hΦ_open : IsOpenEmbedding (slConeMap n) := by
    let toSub : slPosRealSubgroup × SL(n, ℝ) → posDetSet := fun q ↦ ⟨slConeMap n q, hΦ_mem q⟩
    let invSub : posDetSet → slPosRealSubgroup × SL(n, ℝ) := fun A ↦
      let t : ℝ := (Matrix.of A.1).det ^ (n : ℝ)⁻¹
      have ht_pos : 0 < t := Real.rpow_pos_of_pos A.2 _
      have ht_pow : t ^ n = (Matrix.of A.1).det := by
        rw [← Real.rpow_natCast t n, ← Real.rpow_mul A.2.le, inv_mul_cancel₀ hn_pos.ne',
          Real.rpow_one]
      (⟨Units.mk0 t ht_pos.ne', show (0 : ℝ) < (Units.mk0 t ht_pos.ne' : ℝ) from ht_pos⟩,
       ⟨t⁻¹ • Matrix.of A.1, by
         rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ht_pow, inv_mul_cancel₀ A.2.ne']⟩)
    have hto_cont : Continuous toSub := Continuous.subtype_mk
      (continuous_pi fun i ↦ continuous_pi fun j ↦
        ((Units.continuous_val.comp continuous_subtype_val).comp continuous_fst).mul
          (((continuous_apply j).comp ((continuous_apply i).comp
            Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous)).comp continuous_snd)) _
    have ht_cont : Continuous (fun A : posDetSet ↦ (Matrix.of A.1).det ^ (n : ℝ)⁻¹) :=
      (hcont_det.comp continuous_subtype_val).rpow_const fun A ↦ Or.inl A.2.ne'
    have hinv_cont : Continuous invSub := Continuous.prodMk
      (slPosReal_isInducing.continuous_iff.mpr ht_cont)
      (Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦
        (ht_cont.inv₀ fun A ↦ (Real.rpow_pos_of_pos A.2 _).ne').mul
          ((continuous_apply_apply i j).comp continuous_subtype_val)) _)
    have hleft : LeftInverse invSub toSub := fun ⟨u, g⟩ ↦ by
      have hu_pos : 0 < (u.1 : ℝ) := u.2
      have hdet : (Matrix.of (slConeMap n (u, g))).det = (u.1 : ℝ) ^ n := by
        have hmat : Matrix.of (slConeMap n (u, g)) = (u.1 : ℝ) • g.1 := by ext i j; rfl
        rw [hmat, Matrix.det_smul, Fintype.card_fin, g.2, mul_one]
      have ht : (Matrix.of (slConeMap n (u, g))).det ^ (n : ℝ)⁻¹ = (u.1 : ℝ) := by
        rw [hdet, ← Real.rpow_natCast (u.1 : ℝ) n, ← Real.rpow_mul hu_pos.le,
          mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
      apply Prod.ext
      · exact Subtype.ext (Units.ext (by simpa [invSub, toSub] using ht))
      · exact Subtype.ext (by ext i j; simp [invSub, toSub, slConeMap, ht])
    have hright : RightInverse invSub toSub := fun A ↦ Subtype.ext (by
      funext i j; have ht_pos : 0 < (Matrix.of A.1).det ^ (n : ℝ)⁻¹ := Real.rpow_pos_of_pos A.2 _
      simp [toSub, invSub, slConeMap, mul_inv_cancel_left₀ ht_pos.ne'])
    exact hopen_posDet.isOpenEmbedding_subtypeVal.comp
      (Homeomorph.isOpenEmbedding ⟨⟨toSub, invSub, hleft, hright⟩, hto_cont, hinv_cont⟩)
  have hΦ_me : MeasurableEmbedding (slConeMap n) := hΦ_open.measurableEmbedding
  have hgl_pre : ∀ (B : Matrix (Fin n) (Fin n) ℝ), 0 < B.det →
      ∀ {E : Set (Fin n → Fin n → ℝ)}, MeasurableSet E →
        slGlPosHaar n (slMulLeftLin B ⁻¹' E) = slGlPosHaar n E := by
    intro B hB E hE
    have hL_cont : Continuous (slMulLeftLin B) := LinearMap.continuous_of_finiteDimensional _
    have hdet_pos : 0 < LinearMap.det (slMulLeftLin B) := by
      rw [det_slMulLeftLin]; exact pow_pos hB n
    have hmap_vol : Measure.map (slMulLeftLin B) (volume : Measure (Fin n → Fin n → ℝ)) =
        ENNReal.ofReal ((B.det ^ n)⁻¹) • volume := by
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_pos.ne', det_slMulLeftLin,
        abs_of_pos (inv_pos.mpr (pow_pos hB n))]
    have hdens_meas : Measurable (fun A : Fin n → Fin n → ℝ ↦
        ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)) :=
      ((hcont_det.measurable.pow_const n).inv).ennreal_ofReal
    have hpre_pos : slMulLeftLin B ⁻¹' posDetSet = posDetSet := by
      ext A; change 0 < (B * Matrix.of A).det ↔ 0 < (Matrix.of A).det
      rw [Matrix.det_mul]; exact mul_pos_iff_of_pos_left hB
    let gfn : (Fin n → Fin n → ℝ) → ℝ≥0∞ :=
      (posDetSet ∩ E).indicator (fun A ↦ ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹))
    have hg_meas : Measurable gfn := hdens_meas.indicator (hopen_posDet.measurableSet.inter hE)
    have hcomp : ∀ A, gfn (slMulLeftLin B A) = ENNReal.ofReal ((B.det ^ n)⁻¹) *
        (posDetSet ∩ slMulLeftLin B ⁻¹' E).indicator
          (fun A ↦ ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)) A := fun A ↦ by
      dsimp only [gfn]
      by_cases hA : A ∈ posDetSet ∩ slMulLeftLin B ⁻¹' E
      · have hLA : slMulLeftLin B A ∈ posDetSet ∩ E :=
          ⟨by change A ∈ slMulLeftLin B ⁻¹' posDetSet; rw [hpre_pos]; exact hA.1, hA.2⟩
        rw [Set.indicator_of_mem hLA, Set.indicator_of_mem hA,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_pos hB n).le)]
        congr 1; change (((B * Matrix.of A).det) ^ n)⁻¹ = _; rw [Matrix.det_mul, mul_pow, mul_inv]
      · have hLA : slMulLeftLin B A ∉ posDetSet ∩ E := fun h ↦ by
          refine hA ⟨?_, h.2⟩
          have h1 : A ∈ slMulLeftLin B ⁻¹' posDetSet := h.1
          rwa [hpre_pos] at h1
        rw [Set.indicator_of_notMem hLA, Set.indicator_of_notMem hA, mul_zero]
    have hlint_eq : ∫⁻ A, gfn (slMulLeftLin B A) ∂volume =
        ENNReal.ofReal ((B.det ^ n)⁻¹) * ∫⁻ C, gfn C ∂volume := by
      rw [← lintegral_map hg_meas hL_cont.measurable, hmap_vol, lintegral_smul_measure, smul_eq_mul]
    have hlhs : ∫⁻ A, gfn (slMulLeftLin B A) ∂volume =
        ENNReal.ofReal ((B.det ^ n)⁻¹) * slGlPosHaar n (slMulLeftLin B ⁻¹' E) := by
      simp_rw [hcomp]
      rw [lintegral_const_mul _ (hdens_meas.indicator
          (hopen_posDet.measurableSet.inter (hL_cont.measurable hE))),
        slGlPosHaar, withDensity_apply _ (hL_cont.measurable hE),
        Measure.restrict_restrict (hL_cont.measurable hE),
        ← lintegral_indicator ((hL_cont.measurable hE).inter hopen_posDet.measurableSet),
        Set.inter_comm]
    have hrhs : ∫⁻ C, gfn C ∂volume = slGlPosHaar n E := by
      rw [slGlPosHaar, withDensity_apply _ hE, Measure.restrict_restrict hE,
        ← lintegral_indicator (hE.inter hopen_posDet.measurableSet), Set.inter_comm]
    rw [hlhs, hrhs] at hlint_eq
    exact (ENNReal.mul_right_inj
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hB n))).ne' ENNReal.ofReal_ne_top).mp hlint_eq
  let μH : Measure (slPosRealSubgroup × SL(n, ℝ)) := (slGlPosHaar n).comap (slConeMap n)
  have hμH_apply : ∀ {E : Set (slPosRealSubgroup × SL(n, ℝ))}, MeasurableSet E →
      μH E = slGlPosHaar n (slConeMap n '' E) := fun hE ↦
    Measure.comap_apply (slConeMap n) hΦ_me.injective hΦ_me.measurableSet_image' _ hE
  have hμH_inv : μH.IsMulLeftInvariant := ⟨fun x ↦ by
    ext E hE
    rw [Measure.map_apply (continuous_const_mul x).measurable hE,
      hμH_apply ((continuous_const_mul x).measurable hE), hμH_apply hE]
    have hB_pos : 0 < (Matrix.of (slConeMap n x)).det := hΦ_mem x
    have hpre_eq : slConeMap n '' ((x * ·) ⁻¹' E) =
        slMulLeftLin (Matrix.of (slConeMap n x)) ⁻¹' (slConeMap n '' E) := by
      ext A; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩; refine ⟨x * y, hy, ?_⟩
        funext i j
        simp only [slConeMap, slMulLeftLin, Matrix.mul_apply, Finset.mul_sum, Prod.fst_mul,
          Prod.snd_mul, Subgroup.coe_mul, Units.val_mul, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      · rintro ⟨z, hz, hAz⟩
        have hA_pos : A ∈ posDetSet := by
          have hdet_mul : (Matrix.of (slConeMap n x)).det * (Matrix.of A).det =
              (Matrix.of (slConeMap n z)).det := by
            rw [← Matrix.det_mul]; exact congrArg (fun M ↦ (Matrix.of M).det) hAz.symm
          exact (mul_pos_iff_of_pos_left hB_pos).mp (hdet_mul.symm ▸ hΦ_mem z)
        have hrange : Set.range (slConeMap n) = posDetSet := by
          ext M; refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ hΦ_mem q, fun hM ↦ ?_⟩
          let t : ℝ := (Matrix.of M).det ^ (n : ℝ)⁻¹
          have ht_pos : 0 < t := Real.rpow_pos_of_pos hM _
          have ht_pow : t ^ n = (Matrix.of M).det := by
            rw [← Real.rpow_natCast t n, ← Real.rpow_mul hM.le, inv_mul_cancel₀ hn_pos.ne',
              Real.rpow_one]
          refine ⟨(⟨Units.mk0 t ht_pos.ne',
              show (0 : ℝ) < (Units.mk0 t ht_pos.ne' : ℝ) from ht_pos⟩,
            ⟨t⁻¹ • Matrix.of M, by
              rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ht_pow, inv_mul_cancel₀ hM.ne']⟩),
            by funext i j; simp [slConeMap, mul_inv_cancel_left₀ ht_pos.ne']⟩
        rcases (hrange ▸ hA_pos : A ∈ Set.range (slConeMap n)) with ⟨y, rfl⟩
        have heq : slConeMap n (x * y) = slConeMap n z := by
          rw [hAz]; funext i j
          simp only [slConeMap, slMulLeftLin, Matrix.mul_apply, Finset.mul_sum, Prod.fst_mul,
            Prod.snd_mul, Subgroup.coe_mul, Units.val_mul, Matrix.SpecialLinearGroup.coe_mul,
            Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        exact ⟨y, hΦ_me.injective heq ▸ hz, rfl⟩
    rw [hpre_eq, hgl_pre _ hB_pos (hΦ_me.measurableSet_image' hE)]⟩
  have hμH_fin : IsFiniteMeasureOnCompacts μH := ⟨fun K hK ↦ by
    rw [hμH_apply hK.measurableSet, slGlPosHaar,
      withDensity_apply _ (hΦ_me.measurableSet_image' hK.measurableSet)]
    have hK_img : IsCompact (slConeMap n '' K) := hK.image hΦ_open.continuous
    have hf_cont : ContinuousOn (fun A : Fin n → Fin n → ℝ ↦ ((Matrix.of A).det ^ n)⁻¹)
        (slConeMap n '' K) :=
      ContinuousOn.inv₀ ((hcont_det.continuousOn).pow n) fun A ⟨q, _, hq⟩ ↦
        pow_ne_zero n (hq ▸ hΦ_mem q).ne'
    obtain ⟨M, hM⟩ := hK_img.exists_bound_of_continuousOn hf_cont
    have hle : ∫⁻ A in slConeMap n '' K, ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)
        ∂(volume.restrict posDetSet) ≤ ENNReal.ofReal M * volume (slConeMap n '' K) := by
      calc ∫⁻ A in slConeMap n '' K, ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)
            ∂(volume.restrict posDetSet)
          ≤ ∫⁻ _ in slConeMap n '' K, ENNReal.ofReal M ∂(volume.restrict posDetSet) :=
            setLIntegral_mono_ae measurable_const.aemeasurable (Eventually.of_forall fun A hA ↦
              ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa using hM A hA)))
        _ = ENNReal.ofReal M * (volume.restrict posDetSet) (slConeMap n '' K) :=
            setLIntegral_const _ _
        _ ≤ ENNReal.ofReal M * volume (slConeMap n '' K) :=
            mul_le_mul_right (Measure.restrict_le_self _) _
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_img.measure_lt_top)⟩
  have hμH_open : Measure.IsOpenPosMeasure μH := ⟨fun U hU ⟨p₀, hp₀⟩ ↦ by
    rw [hμH_apply hU.measurableSet, slGlPosHaar,
      withDensity_apply _ (hΦ_open.isOpenMap U hU).measurableSet]
    let c : ℝ := ((Matrix.of (slConeMap n p₀)).det ^ n)⁻¹ / 2
    have hc_pos : 0 < c := half_pos (inv_pos.mpr (pow_pos (hΦ_mem p₀) n))
    let V : Set (Fin n → Fin n → ℝ) :=
      (slConeMap n '' U) ∩ {A | c < ((Matrix.of A).det ^ n)⁻¹}
    have hV_sub_pos : V ⊆ posDetSet := by rintro A ⟨⟨q, _, rfl⟩, _⟩; exact hΦ_mem q
    have hV_open : IsOpen V := by
      have hopen2 : IsOpen (posDetSet ∩ {A | c < ((Matrix.of A).det ^ n)⁻¹}) :=
        (ContinuousOn.inv₀ (hcont_det.continuousOn.pow n)
          fun A (hA : 0 < (Matrix.of A).det) ↦ pow_ne_zero n hA.ne').isOpen_inter_preimage
          hopen_posDet isOpen_Ioi
      have hV_eq : V = (slConeMap n '' U) ∩
          (posDetSet ∩ {A | c < ((Matrix.of A).det ^ n)⁻¹}) := by
        ext A; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hV_sub_pos ⟨h1, h2⟩, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [hV_eq]; exact (hΦ_open.isOpenMap U hU).inter hopen2
    have hV_ne : V.Nonempty := by
      have hpos : 0 < ((Matrix.of (slConeMap n p₀)).det ^ n)⁻¹ :=
        inv_pos.mpr (pow_pos (hΦ_mem p₀) n)
      exact ⟨slConeMap n p₀, ⟨p₀, hp₀, rfl⟩, by change c < _; dsimp [c]; linarith⟩
    refine ne_of_gt (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne'
      (hV_open.measure_pos volume hV_ne).ne') ?_)
    calc ENNReal.ofReal c * volume V
        = ENNReal.ofReal c * (volume.restrict posDetSet) V := by
          rw [Measure.restrict_apply hV_open.measurableSet, Set.inter_eq_left.mpr hV_sub_pos]
      _ = ∫⁻ _ in V, ENNReal.ofReal c ∂(volume.restrict posDetSet) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ A in V, ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹) ∂(volume.restrict posDetSet) :=
          setLIntegral_mono_ae
            (((hcont_det.measurable.pow_const n).inv).ennreal_ofReal.aemeasurable)
            (Eventually.of_forall fun _ hA ↦ ENNReal.ofReal_le_ofReal hA.2.le)
      _ ≤ ∫⁻ A in slConeMap n '' U, ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)
            ∂(volume.restrict posDetSet) := lintegral_mono_set Set.inter_subset_left⟩
  have : μH.IsHaarMeasure := ⟨⟩
  let μR : Measure slPosRealSubgroup := Measure.haar
  let μProd : Measure (slPosRealSubgroup × SL(n, ℝ)) := μR.prod μ
  have hμH_eq : μH = Measure.haarScalarFactor μH μProd • μProd :=
    Measure.isMulLeftInvariant_eq_smul μH μProd
  have hc_pos : 0 < Measure.haarScalarFactor μH μProd :=
    Measure.haarScalarFactor_pos_of_isHaarMeasure μH μProd
  let J : Set slPosRealSubgroup := {u : slPosRealSubgroup | (1 / 2 : ℝ) < (u.1 : ℝ) ∧ (u.1 : ℝ) < 1}
  have hJ_open : IsOpen J :=
    (isOpen_lt continuous_const (Units.continuous_val.comp continuous_subtype_val)).inter
      (isOpen_lt (Units.continuous_val.comp continuous_subtype_val) continuous_const)
  have hJ_pos : 0 < μR J := hJ_open.measure_pos μR
    ⟨⟨Units.mk0 (3 / 4 : ℝ) (by norm_num),
      show (0 : ℝ) < (Units.mk0 (3 / 4 : ℝ) (by norm_num) : ℝ) from by norm_num⟩,
      by norm_num, by norm_num⟩
  have hS_meas : MeasurableSet (siegelLeftSet n) := (isOpen_siegelLeftSet n).measurableSet
  let F : SL(n, ℝ) → ℝ≥0∞ := fun g ↦ f (fun j ↦ matrixCols g.1ᵀ j)
  have hcols_sl_meas : Measurable fun g : SL(n, ℝ) ↦ fun j : Fin n ↦ matrixCols g.1ᵀ j := by
    rw [measurable_pi_iff]; intro j
    have heq : (fun g : SL(n, ℝ) ↦ matrixCols g.1ᵀ j) =
        fun g ↦ WithLp.toLp 2 (fun i ↦ g.1 j i) := by
      funext g; ext i; rw [matrixCols_apply_ofLp, Matrix.transpose_apply]
    rw [heq]
    exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ((continuous_apply_apply j i).comp
        (continuous_subtype_val : Continuous fun g : SL(n, ℝ) ↦ g.1)).measurable)
  have hF_meas : Measurable F := hf_meas.comp hcols_sl_meas
  let colsEquiv : (Fin n → Fin n → ℝ) → (Fin n → EuclideanSpace ℝ (Fin n)) :=
    fun A i ↦ WithLp.toLp 2 (A i)
  have hcols_mp : MeasurePreserving colsEquiv volume volume :=
    volume_preserving_pi fun _ : Fin n ↦ PiLp.volume_preserving_toLp (Fin n)
  let G : (Fin n → Fin n → ℝ) → ℝ≥0∞ := fun A ↦ f (colsEquiv A)
  have hG_meas : Measurable G := hf_meas.comp hcols_mp.measurable
  let annulus : Set (Fin n → Fin n → ℝ) :=
    {A | ∃ t ∈ Icc ((1 : ℝ) / 2) 1, ∃ g ∈ siegelLeftSet n, Matrix.of A = t • g.1}
  have himg_sub : slConeMap n '' (J ×ˢ siegelLeftSet n) ⊆ annulus := by
    rintro A ⟨⟨u, g⟩, ⟨hu, hg⟩, rfl⟩
    exact ⟨(u.1 : ℝ), ⟨hu.1.le, hu.2.le⟩, g, hg, by ext i j; rfl⟩
  have hann_sub : annulus ⊆ colsEquiv ⁻¹' slSiegelTupleSet n n := by
    rintro A ⟨t, ht, g, hg, hA⟩
    have hA' : A = fun i j ↦ t * g.1 i j := by
      ext i j; simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hA
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    have hcols_eq : colsEquiv A = fun j ↦ t • matrixCols g.1ᵀ j := by
      funext j; ext i; simp [colsEquiv, hA']
    have hgs_eq : ∀ k : Fin n, gramSchmidt ℝ (colsEquiv A) k =
        t • gramSchmidt ℝ (matrixCols g.1ᵀ) k := fun k ↦ by
      rw [hcols_eq]; exact gramSchmidt_smul_fun ht_pos _ k
    have hli := matrixCols_linearIndependent_of_det_ne_zero g.1ᵀ (by simp [g.2])
    rw [siegelLeftSet_def] at hg
    have hg' : (⟨g.1ᵀ, by simp [g.2]⟩ : SL(n, ℝ)) ∈ siegelRightSet n := hg
    rw [siegelRightSet_def] at hg'
    rcases hg' with ⟨hg_shear, hg_norm⟩
    rw [slSiegelTupleSet_def]
    refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_, fun k ↦ ?_⟩
    · rw [hgs_eq k]; exact smul_ne_zero ht_pos.ne' (gramSchmidt_ne_zero k hli)
    · rw [hgs_eq j, hcols_eq, inner_smul_left, inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le, mul_pow, RCLike.conj_to_real, ← mul_assoc, ← sq,
        mul_div_mul_left _ _ (pow_ne_zero 2 ht_pos.ne')]
      exact hg_shear j k hjk
    · simp_rw [hgs_eq, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_const, Fin.card_Iio k]
      have hpow : t ^ (n - k.val) * t ^ k.val = t ^ n := by
        rw [← pow_add, Nat.sub_add_cancel k.isLt.le]
      have hprod_nn : 0 ≤ ‖gramSchmidt ℝ (matrixCols g.1ᵀ) k‖ ^ (n - k.val) *
          ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (matrixCols g.1ᵀ) j‖ :=
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      calc t ^ (n - k.val) * ‖gramSchmidt ℝ (matrixCols g.1ᵀ) k‖ ^ (n - k.val) *
            (t ^ k.val * ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (matrixCols g.1ᵀ) j‖)
          = t ^ n * (‖gramSchmidt ℝ (matrixCols g.1ᵀ) k‖ ^ (n - k.val) *
              ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (matrixCols g.1ᵀ) j‖) := by
            rw [← hpow]; ring
        _ ≤ 1 * (‖gramSchmidt ℝ (matrixCols g.1ᵀ) k‖ ^ (n - k.val) *
              ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (matrixCols g.1ᵀ) j‖) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ ht_pos.le ht.2) hprod_nn
        _ < siegelBound n k.val := by rw [one_mul]; exact hg_norm k
  have hF_bd : ∀ q ∈ J ×ˢ siegelLeftSet n, F q.2 ≤ G (slConeMap n q) := by
    rintro ⟨u, g⟩ ⟨hu, hg⟩
    have hcols_cone : colsEquiv (slConeMap n (u, g)) = fun j ↦ (u.1 : ℝ) • matrixCols g.1ᵀ j := by
      funext j; ext i; simp [colsEquiv, slConeMap]
    change f (fun j ↦ matrixCols g.1ᵀ j) ≤ f (colsEquiv (slConeMap n (u, g)))
    rw [hcols_cone]
    exact hf_scale (u.1 : ℝ) hu.1 hu.2 g hg
  have hdet_bd : ∀ A ∈ slConeMap n '' (J ×ˢ siegelLeftSet n),
      ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹) ≤ ENNReal.ofReal ((2 : ℝ) ^ (n * n)) := by
    rintro A ⟨⟨u, g⟩, ⟨hu, _⟩, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hmat : Matrix.of (slConeMap n (u, g)) = (u.1 : ℝ) • g.1 := by ext i j; rfl
    rw [hmat, Matrix.det_smul, Fintype.card_fin, g.2, mul_one, ← pow_mul]
    have hhalf_le : ((1 / 2 : ℝ) ^ (n * n)) ≤ (u.1 : ℝ) ^ (n * n) :=
      pow_le_pow_left₀ (by norm_num) hu.1.le _
    calc ((u.1 : ℝ) ^ (n * n))⁻¹ ≤ ((1 / 2 : ℝ) ^ (n * n))⁻¹ := inv_anti₀ (by positivity) hhalf_le
      _ = (2 : ℝ) ^ (n * n) := by rw [one_div, inv_pow, inv_inv]
  have hμH_lt : ∫⁻ q in J ×ˢ siegelLeftSet n, F q.2 ∂μH < ⊤ := by
    have hJS_meas : MeasurableSet (J ×ˢ siegelLeftSet n) :=
      hJ_open.measurableSet.prod hS_meas
    have hΦJS_meas : MeasurableSet (slConeMap n '' (J ×ˢ siegelLeftSet n)) :=
      hΦ_me.measurableSet_image' hJS_meas
    have hmap_le : ∀ E, MeasurableSet E → Measure.map (slConeMap n) μH E ≤ slGlPosHaar n E :=
      fun E hE ↦ by
        rw [Measure.map_apply hΦ_me.measurable hE,
          Measure.comap_preimage _ _ hΦ_me.injective hΦ_me.measurable
            (fun t ht ↦ (hΦ_me.measurableSet_image' ht).nullMeasurableSet) hE]
        exact measure_mono Set.inter_subset_left
    have hG_lint : ∫⁻ A in slConeMap n '' (J ×ˢ siegelLeftSet n), G A ∂(slGlPosHaar n) < ⊤ := by
      have hwd : ∀ s, MeasurableSet s →
          (slGlPosHaar n).restrict s =
            ((volume.restrict posDetSet).restrict s).withDensity
              (fun A ↦ ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)) :=
        fun s hs ↦ restrict_withDensity hs _
      have hdens_m : Measurable (fun A : Fin n → Fin n → ℝ ↦
          ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)) :=
        ((hcont_det.measurable.pow_const n).inv).ennreal_ofReal
      rw [hwd _ hΦJS_meas,
        lintegral_withDensity_eq_lintegral_mul₀ hdens_m.aemeasurable hG_meas.aemeasurable]
      calc ∫⁻ A in slConeMap n '' (J ×ˢ siegelLeftSet n),
              ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹) * G A ∂(volume.restrict posDetSet)
          ≤ ∫⁻ A in slConeMap n '' (J ×ˢ siegelLeftSet n),
              ENNReal.ofReal ((2 : ℝ) ^ (n * n)) * G A ∂(volume.restrict posDetSet) :=
            setLIntegral_mono_ae (hG_meas.const_mul _).aemeasurable
              (Eventually.of_forall fun A hA ↦ mul_le_mul' (hdet_bd A hA) le_rfl)
        _ = ENNReal.ofReal ((2 : ℝ) ^ (n * n)) *
              ∫⁻ A in slConeMap n '' (J ×ˢ siegelLeftSet n), G A
                ∂(volume.restrict posDetSet) :=
            lintegral_const_mul _ hG_meas
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (n * n)) *
              ∫⁻ A in colsEquiv ⁻¹' slSiegelTupleSet n n, G A ∂volume :=
            mul_le_mul' le_rfl ((lintegral_mono_set (himg_sub.trans hann_sub)).trans
              (lintegral_mono' (Measure.le_iff.mpr fun A hA ↦ by
                rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
                exact Measure.restrict_le_self _) le_rfl))
        _ = ENNReal.ofReal ((2 : ℝ) ^ (n * n)) * ∫⁻ x in slSiegelTupleSet n n, f x ∂volume := by
            congr 1
            have hf_ind : Measurable ((slSiegelTupleSet n n).indicator f) :=
              hf_meas.indicator (measurableSet_slSiegelTupleSet n n)
            rw [← lintegral_indicator (hcols_mp.measurable (measurableSet_slSiegelTupleSet n n)),
              ← lintegral_indicator (measurableSet_slSiegelTupleSet n n),
              ← hcols_mp.map_eq, lintegral_map hf_ind hcols_mp.measurable]
            congr 1
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_fin
    calc ∫⁻ q in J ×ˢ siegelLeftSet n, F q.2 ∂μH
        ≤ ∫⁻ q in J ×ˢ siegelLeftSet n, G (slConeMap n q) ∂μH :=
          setLIntegral_mono_ae (hG_meas.comp hΦ_me.measurable).aemeasurable
            (Eventually.of_forall hF_bd)
      _ = ∫⁻ A in slConeMap n '' (J ×ˢ siegelLeftSet n), G A ∂(Measure.map (slConeMap n) μH) := by
          rw [← lintegral_indicator hJS_meas, ← lintegral_indicator hΦJS_meas,
            lintegral_map (hG_meas.indicator hΦJS_meas) hΦ_me.measurable]
          congr 1; funext q
          by_cases hq : q ∈ J ×ˢ siegelLeftSet n
          · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (Set.mem_image_of_mem _ hq)]
          · have hq' : slConeMap n q ∉ slConeMap n '' (J ×ˢ siegelLeftSet n) :=
              fun ⟨q', hq', heq⟩ ↦ hq (hΦ_me.injective heq ▸ hq')
            rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq']
      _ ≤ ∫⁻ A in slConeMap n '' (J ×ˢ siegelLeftSet n), G A ∂(slGlPosHaar n) := by
          gcongr
          exact Measure.le_iff.mpr fun s hs ↦ hmap_le s hs
      _ < ⊤ := hG_lint
  have hprod_eq : ∫⁻ q in J ×ˢ siegelLeftSet n, F q.2 ∂μH =
      (Measure.haarScalarFactor μH μProd : ℝ≥0∞) *
        (μR J * ∫⁻ g in siegelLeftSet n, F g ∂μ) := by
    nth_rw 1 [hμH_eq]
    rw [Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    congr 1
    rw [← lintegral_indicator (hJ_open.measurableSet.prod hS_meas)]
    have hind : (J ×ˢ siegelLeftSet n).indicator (fun q : slPosRealSubgroup × SL(n, ℝ) ↦
        F q.2) = fun q ↦ J.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.1 *
          (siegelLeftSet n).indicator F q.2 := by
      ext ⟨u, g⟩
      by_cases hu : u ∈ J <;> by_cases hg : g ∈ siegelLeftSet n <;>
        simp [Set.mem_prod, hu, hg]
    rw [hind, lintegral_prod_mul (measurable_const.indicator hJ_open.measurableSet).aemeasurable
      (hF_meas.indicator hS_meas).aemeasurable]
    rw [lintegral_indicator hJ_open.measurableSet, lintegral_indicator hS_meas,
      setLIntegral_const, one_mul]
  rw [hprod_eq] at hμH_lt
  by_contra! htop
  have htop' : ∫⁻ g in siegelLeftSet n, F g ∂μ = ⊤ := top_le_iff.mp htop
  rw [htop', ENNReal.mul_top hJ_pos.ne',
    ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hc_pos.ne')] at hμH_lt
  exact lt_irrefl ⊤ hμH_lt

/-- For every $d \ge 2$ and every $m : \mathrm{Fin}\,d$, the inverse Gram--Schmidt prefix
product $(\prod_{j=0}^m \|b_j^*(g^T)\|)^{-1}$ is Haar-integrable over
`PaperLib.Dynamics.hkzSiegelLeftSet d`. -/
theorem lintegral_inv_prod_gramSchmidt_hkzSiegelLeftSet_lt_top {d : ℕ} (hd : 2 ≤ d)
    (m : Fin d) :
    ∫⁻ g in hkzSiegelLeftSet d, ENNReal.ofReal (∏ j : Fin (m.1 + 1),
      ‖gramSchmidt ℝ (matrixCols g.1ᵀ)
        ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹ ∂Measure.haar < ⊤ := by
  by_cases hm : m.1 + 1 < d
  · let f : (Fin d → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (∏ j : Fin (m.1 + 1),
        ‖gramSchmidt ℝ x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹
    have hf_meas : Measurable f :=
      ((Finset.measurable_prod _ fun j _ ↦
        (measurable_gramSchmidt_sl _).norm).inv).ennreal_ofReal
    have hf_scale : ∀ (t : ℝ), (1 / 2 : ℝ) < t → t < 1 → ∀ g ∈ siegelLeftSet d,
        f (fun j ↦ matrixCols g.1ᵀ j) ≤ f (fun j ↦ t • matrixCols g.1ᵀ j) := by
      intro t ht1 ht2 g _
      have ht_pos : 0 < t := by linarith
      refine ENNReal.ofReal_le_ofReal ?_
      have hprod_le : ∏ j : Fin (m.1 + 1), ‖gramSchmidt ℝ (fun j ↦ t • matrixCols g.1ᵀ j)
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖ ≤
          ∏ j : Fin (m.1 + 1), ‖gramSchmidt ℝ (matrixCols g.1ᵀ)
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖ := by
        gcongr with j _
        rw [gramSchmidt_smul_fun ht_pos, norm_smul, Real.norm_of_nonneg ht_pos.le]
        exact mul_le_of_le_one_left (norm_nonneg _) ht2.le
      have hli := matrixCols_linearIndependent_of_det_ne_zero g.1ᵀ (by simp [g.2])
      have hpos : 0 < ∏ j : Fin (m.1 + 1), ‖gramSchmidt ℝ (fun j ↦ t • matrixCols g.1ᵀ j)
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖ := by
        refine Finset.prod_pos fun j _ ↦ ?_
        rw [gramSchmidt_smul_fun ht_pos]
        exact norm_pos_iff.mpr (smul_ne_zero ht_pos.ne' (gramSchmidt_ne_zero _ hli))
      exact inv_anti₀ hpos hprod_le
    have hlt_siegel := lintegral_siegelLeftSet_lt_top_of_slSiegelTupleSet (by omega)
      (Measure.haar : Measure SL(d, ℝ)) hf_meas hf_scale
      (lintegral_inv_prod_gramSchmidt_slSiegelTupleSet_lt_top m hm)
    exact lt_of_le_of_lt (lintegral_mono_set (hkzSiegelLeftSet_subset_siegelLeftSet d)) hlt_siegel
  · have hm_eq : m.1 + 1 = d := by omega
    have heq : ∀ g : SL(d, ℝ),
        ENNReal.ofReal (∏ j : Fin (m.1 + 1), ‖gramSchmidt ℝ (matrixCols g.1ᵀ)
          ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹ = 1 := fun g ↦ by
      let gT : SL(d, ℝ) := ⟨g.1ᵀ, by simp [g.2]⟩
      have h1 : ∏ j : Fin (m.1 + 1), ‖gramSchmidt ℝ (matrixCols g.1ᵀ)
          ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖ = 1 :=
        (Fintype.prod_equiv (finCongr hm_eq) _ _ fun _ ↦ rfl).trans
          (prod_norm_gramSchmidt_sl_eq_one gT)
      rw [h1, inv_one, ENNReal.ofReal_one]
    simp_rw [heq]
    have hfin0 := BanachPropertyT.lintegral_log_norm_pow_siegelLeftSet_lt_top (by omega)
      (Measure.haar : Measure SL(d, ℝ)) 0
    simp only [pow_zero, ENNReal.ofReal_one] at hfin0
    exact lt_of_le_of_lt (lintegral_mono_set (hkzSiegelLeftSet_subset_siegelLeftSet d)) hfin0

private def slTranspose (d : ℕ) (g : SL(d, ℝ)) : SL(d, ℝ) := ⟨g.1ᵀ, by simp [g.2]⟩

private lemma map_transpose_slHaar_eq_self (d : ℕ) :
    Measure.map (slTranspose d) (Measure.haar : Measure SL(d, ℝ)) =
      (Measure.haar : Measure SL(d, ℝ)) := by
  have hτ_cont : Continuous (slTranspose d) :=
    Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply_apply j i).comp
        (continuous_subtype_val : Continuous fun g : SL(d, ℝ) ↦ g.1)) _
  have hτ_inv : ∀ g : SL(d, ℝ), slTranspose d (g⁻¹) = (slTranspose d g)⁻¹ := fun g ↦ by
    apply eq_inv_of_mul_eq_one_left
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
    change (g⁻¹).1ᵀ * g.1ᵀ = 1
    rw [← Matrix.transpose_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one]
  have hτ_idem : ∀ g : SL(d, ℝ), slTranspose d (slTranspose d g) = g :=
    fun g ↦ Subtype.ext (Matrix.transpose_transpose _)
  let φ : SL(d, ℝ) ≃* SL(d, ℝ) :=
    { toFun := fun g : SL(d, ℝ) ↦ slTranspose d g⁻¹
      invFun := fun g : SL(d, ℝ) ↦ slTranspose d g⁻¹
      left_inv := fun g : SL(d, ℝ) ↦ by
        change slTranspose d (slTranspose d g⁻¹)⁻¹ = g
        rw [← hτ_inv, hτ_idem, inv_inv]
      right_inv := fun g : SL(d, ℝ) ↦ by
        change slTranspose d (slTranspose d g⁻¹)⁻¹ = g
        rw [← hτ_inv, hτ_idem, inv_inv]
      map_mul' := fun (a b : SL(d, ℝ)) ↦ Subtype.ext (by
        change ((a * b)⁻¹).1ᵀ = (slTranspose d a⁻¹ * slTranspose d b⁻¹).1
        rw [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul,
          Matrix.SpecialLinearGroup.coe_mul]; rfl) }
  have hφ_cont : Continuous φ := hτ_cont.comp continuous_inv
  let hφ_homeo : SL(d, ℝ) ≃ₜ SL(d, ℝ) := ⟨φ.toEquiv, hφ_cont, hφ_cont⟩
  let μ' : Measure SL(d, ℝ) := Measure.map φ Measure.haar
  have hμ'_inv : μ'.IsMulLeftInvariant := ⟨fun x ↦ by
    ext E hE
    rw [Measure.map_apply (continuous_const_mul x).measurable hE,
      Measure.map_apply hφ_cont.measurable ((continuous_const_mul x).measurable hE),
      Measure.map_apply hφ_cont.measurable hE]
    have hpre : φ ⁻¹' ((x * ·) ⁻¹' E) = (φ⁻¹ x * ·) ⁻¹' (φ ⁻¹' E) := by
      ext g; simp [Set.mem_preimage]
    rw [hpre, measure_preimage_mul]⟩
  have hμ'_fin : IsFiniteMeasureOnCompacts μ' := ⟨fun K hK ↦ by
    rw [Measure.map_apply hφ_cont.measurable hK.measurableSet]
    exact (hφ_homeo.isCompact_preimage.mpr hK).measure_lt_top⟩
  have hμ'_open : Measure.IsOpenPosMeasure μ' := ⟨fun U hU ⟨x, hx⟩ ↦ by
    rw [Measure.map_apply hφ_cont.measurable hU.measurableSet]
    exact ((hU.preimage hφ_cont).measure_pos Measure.haar ⟨φ.symm x, by simpa⟩).ne'⟩
  have : μ'.IsHaarMeasure := ⟨⟩
  let c := Measure.haarScalarFactor μ' (Measure.haar : Measure SL(d, ℝ))
  have hμ'_eq : μ' = c • Measure.haar :=
    Measure.isMulLeftInvariant_eq_smul μ' Measure.haar
  have hc_sq : μ'.map φ = (c * c) • Measure.haar := by
    calc μ'.map φ = (c • (Measure.haar : Measure SL(d, ℝ))).map φ := by rw [hμ'_eq]
      _ = c • μ' := by rw [Measure.map_smul]; exact hφ_cont.measurable.aemeasurable
      _ = (c * c) • Measure.haar := by rw [hμ'_eq, smul_smul]
  have hφφ : Measure.map φ μ' = Measure.haar := by
    rw [Measure.map_map hφ_cont.measurable hφ_cont.measurable]
    have hcomp : (φ : SL(d, ℝ) → SL(d, ℝ)) ∘ φ = id := funext fun g ↦ φ.left_inv g
    rw [hcomp, Measure.map_id]
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : SL(d, ℝ))
  have hK_pos : 0 < (Measure.haar : Measure SL(d, ℝ)) K :=
    lt_of_lt_of_le (IsOpen.measure_pos Measure.haar isOpen_interior
      ⟨1, mem_interior_iff_mem_nhds.mpr hK_nhds⟩) (measure_mono interior_subset)
  have hK_lt : (Measure.haar : Measure SL(d, ℝ)) K < ⊤ := hK_comp.measure_lt_top
  have hK_eval := congrArg (fun ν : Measure SL(d, ℝ) ↦ ν K) (hφφ.symm.trans hc_sq)
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul] at hK_eval
  have hcc_enn : (1 : ℝ≥0∞) = ((c * c : ℝ≥0) : ℝ≥0∞) := by
    refine (ENNReal.mul_left_inj hK_pos.ne' hK_lt.ne).mp ?_
    rw [one_mul]; exact hK_eval
  have hc_one : c = 1 := by
    have hcc : c * c = 1 := (ENNReal.coe_inj.mp hcc_enn).symm
    have hcr : (c : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hcc
    have hcnn : 0 ≤ (c : ℝ) := c.2
    have hmul : ((c : ℝ) - 1) * ((c : ℝ) + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact NNReal.coe_injective (by simpa using (show (c : ℝ) = 1 by linarith))
    · linarith
  have hφ_haar : Measure.map φ Measure.haar = Measure.haar := by
    change μ' = Measure.haar; rw [hμ'_eq, hc_one, one_smul]
  have hτ_eq : slTranspose d = φ ∘ Inv.inv := funext fun g ↦ by
    change slTranspose d g = slTranspose d (g⁻¹)⁻¹; rw [inv_inv]
  have _ := isInvInvariant_slHaar d
  have hinv_haar : Measure.map (Inv.inv : SL(d, ℝ) → SL(d, ℝ)) Measure.haar = Measure.haar :=
    Measure.map_inv_eq_self Measure.haar
  have hcomp_map : Measure.map (slTranspose d) (Measure.haar : Measure SL(d, ℝ)) =
      Measure.map (φ : SL(d, ℝ) → SL(d, ℝ)) (Measure.map Inv.inv Measure.haar) := by
    rw [Measure.map_map hφ_cont.measurable continuous_inv.measurable, ← hτ_eq]
  rw [hcomp_map, hinv_haar, hφ_haar]

/-- For every $d \ge 2$ and every $m : \mathrm{Fin}\,d$, the inverse Gram--Schmidt prefix
product $(\prod_{j=0}^m \|b_j^*(g)\|)^{-1}$ is Haar-integrable over
`PaperLib.Dynamics.hkzSiegelRightSet d`. -/
theorem lintegral_inv_prod_gramSchmidt_hkzSiegelRightSet_lt_top {d : ℕ} (hd : 2 ≤ d)
    (m : Fin d) :
    ∫⁻ g in hkzSiegelRightSet d, ENNReal.ofReal (∏ j : Fin (m.1 + 1),
      ‖gramSchmidt ℝ (matrixCols g.1)
        ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹ ∂Measure.haar < ⊤ := by
  have hτ_meas : Measurable (slTranspose d) :=
    (Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply_apply j i).comp
        (continuous_subtype_val : Continuous fun g : SL(d, ℝ) ↦ g.1)) _).measurable
  let F : SL(d, ℝ) → ℝ≥0∞ := fun g ↦ ENNReal.ofReal (∏ j : Fin (m.1 + 1),
    ‖gramSchmidt ℝ (matrixCols g.1)
      ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹
  have hF_meas : Measurable F := ((Finset.measurable_prod _ fun j _ ↦
    ((measurable_gramSchmidt_sl _).comp (measurable_matrixCols_sl d)).norm).inv).ennreal_ofReal
  have hpre : slTranspose d ⁻¹' hkzSiegelRightSet d = hkzSiegelLeftSet d := by ext g; rfl
  rw [← lintegral_indicator (isOpen_hkzSiegelRightSet d).measurableSet]
  conv_lhs => rw [← map_transpose_slHaar_eq_self d]
  rw [lintegral_map (hF_meas.indicator (isOpen_hkzSiegelRightSet d).measurableSet) hτ_meas]
  have hind : (fun g ↦ (hkzSiegelRightSet d).indicator F (slTranspose d g)) =
      (hkzSiegelLeftSet d).indicator (fun g ↦ F (slTranspose d g)) := by
    ext g; by_cases hg : g ∈ hkzSiegelLeftSet d
    · have hg' : slTranspose d g ∈ hkzSiegelRightSet d := by rwa [← hpre] at hg
      rw [Set.indicator_of_mem hg', Set.indicator_of_mem hg]
    · have hg' : slTranspose d g ∉ hkzSiegelRightSet d := by rwa [← hpre] at hg
      rw [Set.indicator_of_notMem hg', Set.indicator_of_notMem hg]
  rw [hind, lintegral_indicator (isOpen_hkzSiegelLeftSet d).measurableSet]
  exact lintegral_inv_prod_gramSchmidt_hkzSiegelLeftSet_lt_top hd m

end ConeComparisonAndTranspose

/-! ### 3. HKZ fundamental domain and $X_d$ lattice-moment bounds -/

section HkzFundDomainAndMomentBounds

private lemma exists_slInt_mul_mem_hkzSiegelRightSet {d : ℕ} (hd : 1 ≤ d) (g : SL(d, ℝ)) :
    ∃ γ ∈ specialLinearIntSubgroup d, g * γ ∈ hkzSiegelRightSet d := by
  let gT : SL(d, ℝ) := ⟨g.1ᵀ, by simp [g.2]⟩
  obtain ⟨γ₀, hγ₀_mem, hγ₀_left⟩ := exists_slInt_mul_mem_hkzSiegelLeftSet hd gT
  obtain ⟨γZ, hγZ⟩ := (mem_specialLinearIntSubgroup_iff γ₀).mp hγ₀_mem
  let γZT : SL(d, ℤ) := ⟨γZ.1ᵀ, by simp [γZ.2]⟩
  refine ⟨Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γZT,
    (mem_specialLinearIntSubgroup_iff _).mpr ⟨γZT, rfl⟩, ?_⟩
  rw [mem_hkzSiegelLeftSet_iff] at hγ₀_left
  have htrans : (γ₀ * gT).1ᵀ = (g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γZT).1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul,
      Matrix.SpecialLinearGroup.coe_mul, ← hγZ, Matrix.SpecialLinearGroup.map_apply_coe,
      Matrix.SpecialLinearGroup.map_apply_coe]
    ext i j
    simp [Matrix.mul_apply, gT, γZT]
  have heq : (⟨(γ₀ * gT).1ᵀ, by simp⟩ : SL(d, ℝ)) =
      g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γZT := Subtype.ext htrans
  rwa [← heq]

private noncomputable def hkzEnum (d : ℕ) : ℕ → specialLinearIntSubgroup d := by
  classical exact Classical.choose (exists_surjective_nat (specialLinearIntSubgroup d))

private lemma surjective_hkzEnum (d : ℕ) : Function.Surjective (hkzEnum d) := by
  classical exact Classical.choose_spec (exists_surjective_nat (specialLinearIntSubgroup d))

private noncomputable def hkzSliceSet (d k : ℕ) : Set SL(d, ℝ) :=
  slFundDomain d ∩ (· * (hkzEnum d k : SL(d, ℝ))) ⁻¹' hkzSiegelRightSet d

/-- Borel right-action fundamental domain `PaperLib.Dynamics.hkzFundDomain d ⊆
PaperLib.Dynamics.hkzSiegelRightSet d` for `specialLinearIntSubgroup d` (`1 ≤ d`). -/
noncomputable def hkzFundDomain (d : ℕ) : Set SL(d, ℝ) :=
  if 1 ≤ d then
    ⋃ k : ℕ, (· * (hkzEnum d k : SL(d, ℝ))⁻¹) ⁻¹' disjointed (hkzSliceSet d) k
  else Set.univ

/-- `PaperLib.Dynamics.hkzFundDomain d` is Borel measurable in $\mathrm{SL}(d, \mathbb{R})$. -/
theorem measurableSet_hkzFundDomain (d : ℕ) : MeasurableSet (hkzFundDomain d) := by
  dsimp only [hkzFundDomain]; split_ifs with hd
  · refine MeasurableSet.iUnion fun k ↦ ?_
    refine (continuous_mul_const _).measurable ?_
    refine MeasurableSet.disjointed (fun m ↦ ?_) k
    exact (measurableSet_slFundDomain d).inter
      ((isOpen_hkzSiegelRightSet d).measurableSet.preimage (continuous_mul_const _).measurable)
  · exact MeasurableSet.univ

/-- For $d \ge 1$, `PaperLib.Dynamics.hkzFundDomain d` is contained in
`PaperLib.Dynamics.hkzSiegelRightSet d`. -/
theorem hkzFundDomain_subset_hkzSiegelRightSet {d : ℕ} (hd : 1 ≤ d) :
    hkzFundDomain d ⊆ hkzSiegelRightSet d := by
  intro g hg
  simp only [hkzFundDomain, hd, ↓reduceIte, Set.mem_iUnion, Set.mem_preimage] at hg
  obtain ⟨k, hk⟩ := hg
  have hk_mem := (disjointed_subset (hkzSliceSet d) k hk).2
  change (g * (hkzEnum d k : SL(d, ℝ))⁻¹) * (hkzEnum d k : SL(d, ℝ)) ∈ hkzSiegelRightSet d at hk_mem
  rwa [inv_mul_cancel_right] at hk_mem

/-- Every $g \in \mathrm{SL}(d, \mathbb{R})$ has a unique right translate
$g \gamma \in \mathrm{hkzFundDomain}\ d$ ($\gamma \in \mathrm{SL}(d, \mathbb{Z})$). -/
theorem existsUnique_hkzFundDomain (d : ℕ) (g : SL(d, ℝ)) :
    ∃! γ : specialLinearIntSubgroup d, g * (γ : SL(d, ℝ)) ∈ hkzFundDomain d := by
  by_cases hd : 1 ≤ d
  · obtain ⟨γ₀, hγ₀, hγ₀_uniq⟩ := existsUnique_slFundDomain d g
    obtain ⟨γ₁, hγ₁_mem, hγ₁_right⟩ :=
      exists_slInt_mul_mem_hkzSiegelRightSet hd (g * (γ₀ : SL(d, ℝ)))
    obtain ⟨k₀, hk₀⟩ := surjective_hkzEnum d ⟨γ₁, hγ₁_mem⟩
    have hg₀_S : g * (γ₀ : SL(d, ℝ)) ∈ ⋃ k, hkzSliceSet d k :=
      Set.mem_iUnion.mpr ⟨k₀, hγ₀, by
        change g * (γ₀ : SL(d, ℝ)) * (hkzEnum d k₀ : SL(d, ℝ)) ∈ hkzSiegelRightSet d
        rw [hk₀]; exact hγ₁_right⟩
    rw [← iUnion_disjointed] at hg₀_S
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hg₀_S
    refine ⟨γ₀ * hkzEnum d k, ?_, fun γ' hγ' ↦ ?_⟩
    · simp only [hkzFundDomain, hd, ↓reduceIte, Set.mem_iUnion, Set.mem_preimage]
      refine ⟨k, ?_⟩
      change (g * ((γ₀ : SL(d, ℝ)) * (hkzEnum d k : SL(d, ℝ)))) *
          (hkzEnum d k : SL(d, ℝ))⁻¹ ∈ disjointed (hkzSliceSet d) k
      rw [mul_assoc g, mul_assoc _ (hkzEnum d k : SL(d, ℝ)), mul_inv_cancel, mul_one]
      exact hk
    · simp only [hkzFundDomain, hd, ↓reduceIte, Set.mem_iUnion, Set.mem_preimage] at hγ'
      obtain ⟨k', hk'⟩ := hγ'
      have hy_F₀ : g * ((γ' : SL(d, ℝ)) * (hkzEnum d k' : SL(d, ℝ))⁻¹) ∈ slFundDomain d := by
        rw [← mul_assoc]; exact (disjointed_subset (hkzSliceSet d) k' hk').1
      have hγ'_eq : γ' * (hkzEnum d k')⁻¹ = γ₀ := hγ₀_uniq (γ' * (hkzEnum d k')⁻¹) hy_F₀
      have hg₀_k' : g * (γ₀ : SL(d, ℝ)) ∈ disjointed (hkzSliceSet d) k' := by
        rw [← hγ'_eq]; simpa [mul_assoc] using hk'
      have hk_eq : k' = k := by
        by_contra hne
        exact (disjoint_disjointed (hkzSliceSet d) hne).le_bot ⟨hg₀_k', hk⟩
      subst hk_eq
      rw [← hγ'_eq, mul_assoc, inv_mul_cancel, mul_one]
  · have hd0 : d = 0 := by omega
    subst hd0
    simp only [hkzFundDomain, Nat.not_le.mpr (Nat.zero_lt_one), ↓reduceIte]
    exact ⟨1, trivial, fun γ _ ↦ Subsingleton.elim γ 1⟩

/-- `PaperLib.Dynamics.hkzFundDomain d` is a Borel right-action fundamental domain for
`(specialLinearIntSubgroup d).op` with respect to `Measure.haar`. -/
theorem isFundamentalDomain_hkzFundDomain (d : ℕ) :
    IsFundamentalDomain (specialLinearIntSubgroup d).op (hkzFundDomain d) Measure.haar := by
  refine IsFundamentalDomain.mk' (measurableSet_hkzFundDomain d).nullMeasurableSet fun g ↦ ?_
  obtain ⟨γ, hγ, huniq⟩ := existsUnique_hkzFundDomain d g
  refine ⟨(specialLinearIntSubgroup d).equivOp γ, hγ, fun δ hδ ↦ ?_⟩
  exact (specialLinearIntSubgroup d).equivOp.symm.injective
    ((Equiv.symm_apply_apply _ _).trans
      (huniq ((specialLinearIntSubgroup d).equivOp.symm δ) hδ).symm).symm

private lemma hkzFundDomain_measure_ne_zero (d : ℕ) :
    (Measure.haar : Measure SL(d, ℝ)) (hkzFundDomain d) ≠ 0 :=
  (isFundamentalDomain_hkzFundDomain d).measure_ne_zero (NeZero.ne Measure.haar)

private lemma hkzFundDomain_measure_lt_top {d : ℕ} (hd : 2 ≤ d) :
    (Measure.haar : Measure SL(d, ℝ)) (hkzFundDomain d) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (hkzFundDomain_subset_hkzSiegelRightSet (by omega))) ?_
  have hpre : slTranspose d ⁻¹' hkzSiegelRightSet d = hkzSiegelLeftSet d := by ext g; rfl
  have hτ_meas : Measurable (slTranspose d) :=
    (Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply_apply j i).comp
        (continuous_subtype_val : Continuous fun g : SL(d, ℝ) ↦ g.1)) _).measurable
  have hmeas_eq : (Measure.haar : Measure SL(d, ℝ)) (hkzSiegelRightSet d) =
      Measure.haar (hkzSiegelLeftSet d) := by
    conv_lhs => rw [← map_transpose_slHaar_eq_self d]
    rw [Measure.map_apply hτ_meas (isOpen_hkzSiegelRightSet d).measurableSet, hpre]
  rw [hmeas_eq]
  have hfin0 := BanachPropertyT.lintegral_log_norm_pow_siegelLeftSet_lt_top (by omega)
    (Measure.haar : Measure SL(d, ℝ)) 0
  simp only [pow_zero, ENNReal.ofReal_one, setLIntegral_one] at hfin0
  exact lt_of_le_of_lt (measure_mono (hkzSiegelLeftSet_subset_siegelLeftSet d)) hfin0

private lemma slQuotientProbMeasure_eq_hkzFundDomain {d : ℕ} :
    slQuotientProbMeasure d =
      QuotientGroup.quotientProbMeasure (specialLinearIntSubgroup d)
        Measure.haar (hkzFundDomain d) := by
  rw [slQuotientProbMeasure_def]
  exact QuotientGroup.quotientProbMeasure_eq
    (isFundamentalDomain_slFundDomain d) (isFundamentalDomain_hkzFundDomain d)

private lemma encard_unimodularLatticeOfMatrix_inter {d : ℕ} (g : SL(d, ℝ))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    ((unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d))) ∩ A).encard.toENNReal =
      ∑' z : Fin d → ℤ, A.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (WithLp.toLp 2 (g.1.mulVec fun i ↦ (z i : ℝ))) := by
  let φ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (g.1.mulVec fun i ↦ (z i : ℝ))
  have hφ_inj : Function.Injective φ := fun z₁ z₂ hz ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ g⁻¹.1.mulVec v.ofLp) hz
    have hmul : g⁻¹.1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp only [φ, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at h1
    ext i; exact Int.cast_injective (α := ℝ) (congr_fun h1 i)
  have hset : (unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d))) ∩ A =
      φ '' (φ ⁻¹' A) := by
    ext v; simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_unimodularLatticeOfMatrix_iff,
      Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨⟨z, rfl⟩, hv⟩; exact ⟨z, hv, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, rfl⟩, hz⟩
  rw [hset, hφ_inj.encard_image, ← ENNReal.tsum_set_one (φ ⁻¹' A),
    tsum_subtype (φ ⁻¹' A) (fun _ ↦ (1 : ℝ≥0∞))]
  exact tsum_congr fun z ↦ rfl

/-- For every measurable set $A \subseteq \mathbb{R}^d$, the lattice-point count
$x \mapsto |\Lambda(x) \cap A|$ is measurable on $X_d = \mathrm{SL}(d, \mathbb{R}) /
\mathrm{SL}(d, \mathbb{Z})$. -/
theorem measurable_encard_unimodularLattice_inter {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    Measurable fun x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d ↦
      (((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) ∩ A).encard : ℝ≥0∞) := by
  refine QuotientGroup.measurable_from_quotient.mpr ?_
  have heq : (fun g : SL(d, ℝ) ↦
      (((unimodularLatticeOfCoset (QuotientGroup.mk g) :
        Set (EuclideanSpace ℝ (Fin d))) ∩ A).encard : ℝ≥0∞)) =
      fun g ↦ ∑' z : Fin d → ℤ, A.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (WithLp.toLp 2 (g.1.mulVec fun i ↦ (z i : ℝ))) := funext fun g ↦ by
    rw [unimodularLatticeOfCoset_mk, encard_unimodularLatticeOfMatrix_inter]
  change Measurable (fun g : SL(d, ℝ) ↦
    (((unimodularLatticeOfCoset (QuotientGroup.mk g) :
      Set (EuclideanSpace ℝ (Fin d))) ∩ A).encard : ℝ≥0∞))
  rw [heq]
  refine Measurable.tsum fun z ↦ measurable_const.indicator (hA.preimage ?_)
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).measurable.comp ?_
  refine (continuous_pi fun i ↦ ?_).measurable
  change Continuous fun g : SL(d, ℝ) ↦ ∑ j : Fin d, g.1 i j * (z j : ℝ)
  exact continuous_finsetSum _ fun j _ ↦ (((continuous_apply_apply i j).comp
    (continuous_subtype_val : Continuous fun g : SL(d, ℝ) ↦ g.1)).mul continuous_const)

/-- For every measurable set $A \subseteq \mathbb{R}^d$, the nonzero lattice-point count
$x \mapsto |(\Lambda(x) \setminus \{0\}) \cap A|$ is measurable on $X_d$. -/
theorem measurable_encard_unimodularLattice_sdiff_zero_inter {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    Measurable fun x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d ↦
      ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩ A).encard :
        ℝ≥0∞) := by
  have heq : (fun x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d ↦
      ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩ A).encard :
        ℝ≥0∞)) =
      fun x ↦ (((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) ∩
        (A \ {0})).encard : ℝ≥0∞) := by
    funext x; congr 2; ext v
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
  rw [heq]
  exact measurable_encard_unimodularLattice_inter (hA.diff (measurableSet_singleton 0))

private noncomputable def hkzRaw (d : ℕ) : SL(d, ℝ) → ℝ≥0∞ :=
  (hkzSiegelRightSet d).indicator fun g : SL(d, ℝ) ↦ ENNReal.ofReal
    ((volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
      hkzSiegelConstant d * ∑ m : Fin d,
        (∏ j : Fin (m.1 + 1),
          ‖gramSchmidt ℝ (matrixCols g.1)
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹)

private lemma hkzRaw_measurable (d : ℕ) : Measurable (hkzRaw d) := by
  refine Measurable.indicator ?_ (isOpen_hkzSiegelRightSet d).measurableSet
  refine Measurable.ennreal_ofReal (measurable_const.mul ?_)
  exact Finset.measurable_sum _ fun m _ ↦
    (Finset.measurable_prod _ fun j _ ↦
      ((measurable_gramSchmidt_sl _).comp (measurable_matrixCols_sl d)).norm).inv

private lemma automorphize_hkzFundDomain_eval {d : ℕ} (_hd : 1 ≤ d)
    (F : SL(d, ℝ) → ℝ≥0∞) (g₀ : SL(d, ℝ)) (hg₀ : g₀ ∈ hkzFundDomain d) :
    QuotientGroup.automorphize (Γ := specialLinearIntSubgroup d)
      ((hkzFundDomain d).indicator F) (QuotientGroup.mk g₀) = F g₀ := by
  rw [QuotientGroup.automorphize_mk_eq_tsum_mul]
  rw [tsum_eq_single (1 : specialLinearIntSubgroup d)]
  · simp [hg₀]
  · intro γ hγ
    have h1 : g₀ * ((1 : specialLinearIntSubgroup d) : SL(d, ℝ)) ∈ hkzFundDomain d := by
      simpa using hg₀
    refine Set.indicator_of_notMem (fun hmem ↦ hγ
      ((existsUnique_hkzFundDomain d g₀).unique hmem h1)) _

private lemma lintegral_hkzRaw_lt_top {d : ℕ} (hd : 2 ≤ d) :
    ∫⁻ x, QuotientGroup.automorphize (Γ := specialLinearIntSubgroup d) (hkzRaw d) x
      ∂(slQuotientProbMeasure d) < ⊤ := by
  rw [slQuotientProbMeasure_eq_hkzFundDomain,
    QuotientGroup.lintegral_automorphize_prob (isFundamentalDomain_hkzFundDomain d)
      (hkzFundDomain_measure_ne_zero d) (hkzFundDomain_measure_lt_top hd).ne (hkzRaw_measurable d)]
  refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr
    (hkzFundDomain_measure_ne_zero d))) ?_
  dsimp only [hkzRaw]
  rw [lintegral_indicator (isOpen_hkzSiegelRightSet d).measurableSet]
  let C₀ : ℝ := (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
    hkzSiegelConstant d
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (by rw [hkzSiegelConstant_def]; positivity)
  have hsum_eq : (fun g : SL(d, ℝ) ↦ ENNReal.ofReal (C₀ * ∑ m : Fin d,
        (∏ j : Fin (m.1 + 1), ‖gramSchmidt ℝ (matrixCols g.1)
          ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹)) =
      fun g ↦ ∑ m : Fin d, ENNReal.ofReal C₀ * ENNReal.ofReal (∏ j : Fin (m.1 + 1),
        ‖gramSchmidt ℝ (matrixCols g.1)
          ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹ := funext fun g ↦ by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [ENNReal.ofReal_mul hC₀_nn]
    · intro m _
      exact mul_nonneg hC₀_nn (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  change ∫⁻ g in hkzSiegelRightSet d, ENNReal.ofReal (C₀ * _) ∂Measure.haar < ⊤
  rw [hsum_eq]
  have hcols_m : ∀ m : Fin d, Measurable fun g : SL(d, ℝ) ↦ ENNReal.ofReal (∏ j : Fin (m.1 + 1),
      ‖gramSchmidt ℝ (matrixCols g.1)
        ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹ := fun m ↦
    ((Finset.measurable_prod _ fun j _ ↦
      ((measurable_gramSchmidt_sl _).comp (measurable_matrixCols_sl d)).norm).inv).ennreal_ofReal
  rw [lintegral_finsetSum _ fun m _ ↦ (hcols_m m).const_mul _]
  refine ENNReal.sum_lt_top.mpr fun m _ ↦ ?_
  rw [lintegral_const_mul _ (hcols_m m)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_inv_prod_gramSchmidt_hkzSiegelRightSet_lt_top hd m)

/-- **Finite closed-ball moment on $X_d$**: for every $d \ge 2$ and every radius $R \in \mathbb{R}$,
$\int_{X_d} |\Lambda(x) \cap \overline{B}(0, R)| \, d\mu_{X_d}(x) < \infty$. -/
theorem lintegral_encard_unimodularLattice_closedBall_lt_top {d : ℕ} (hd : 2 ≤ d) (R : ℝ) :
    ∫⁻ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
      ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) ∩
        Metric.closedBall 0 R).encard ∂(slQuotientProbMeasure d) < ⊤ := by
  let R' : ℝ := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  have hball_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ Metric.closedBall 0 R' :=
    Metric.closedBall_subset_closedBall (le_max_left R 0)
  let Φ : SL(d, ℝ) → ℝ≥0∞ := (hkzFundDomain d).indicator fun g ↦
    ENNReal.ofReal (hkzSiegelConstant d * ∑ m : Fin d, R' ^ (m.1 + 1) *
      (∏ j : Fin (m.1 + 1),
        ‖gramSchmidt ℝ (matrixCols g.1)
          ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹)
  have hΦ_meas : Measurable Φ := by
    refine Measurable.indicator (Measurable.ennreal_ofReal (measurable_const.mul ?_))
      (measurableSet_hkzFundDomain d)
    exact Finset.measurable_sum _ fun m _ ↦ measurable_const.mul
      (Finset.measurable_prod _ fun j _ ↦
        ((measurable_gramSchmidt_sl _).comp (measurable_matrixCols_sl d)).norm).inv
  have hpt : ∀ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
      ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) ∩
        Metric.closedBall 0 R).encard.toENNReal ≤
      1 + QuotientGroup.automorphize (Γ := specialLinearIntSubgroup d) Φ x := by
    intro x
    induction x using QuotientGroup.induction_on with | H g =>
    obtain ⟨γ, hγ, _⟩ := existsUnique_hkzFundDomain d g
    let g₀ : SL(d, ℝ) := g * (γ : SL(d, ℝ))
    have hx_eq : QuotientGroup.mk g = QuotientGroup.mk g₀ :=
      (QuotientGroup.mk_mul_of_mem g γ.2).symm
    have hlat_eq : unimodularLatticeOfCoset (QuotientGroup.mk g) =
        unimodularLatticeOfMatrix g₀ := by
      rw [hx_eq, unimodularLatticeOfCoset_mk]
    have hauto : QuotientGroup.automorphize (Γ := specialLinearIntSubgroup d) Φ
        (QuotientGroup.mk g) =
        ENNReal.ofReal (hkzSiegelConstant d * ∑ m : Fin d, R' ^ (m.1 + 1) *
          (∏ j : Fin (m.1 + 1),
            ‖gramSchmidt ℝ (matrixCols g₀.1)
              ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹) := by
      rw [hx_eq]
      exact automorphize_hkzFundDomain_eval (by omega) _ g₀ hγ
    have hsplit : ((unimodularLatticeOfMatrix g₀ : Set (EuclideanSpace ℝ (Fin d))) ∩
        Metric.closedBall 0 R).encard.toENNReal ≤
        1 + (((unimodularLatticeOfMatrix g₀ : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
          Metric.closedBall 0 R').encard.toENNReal := by
      have hsub : (unimodularLatticeOfMatrix g₀ : Set (EuclideanSpace ℝ (Fin d))) ∩
          Metric.closedBall 0 R ⊆
          {0} ∪ (((unimodularLatticeOfMatrix g₀ : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
            Metric.closedBall 0 R') := fun v ⟨hv1, hv2⟩ ↦ by
        by_cases hv0 : v = 0
        · exact Or.inl hv0
        · exact Or.inr ⟨⟨hv1, hv0⟩, hball_sub hv2⟩
      have henc := Set.encard_mono hsub
      have h2 := henc.trans (Set.encard_union_le _ _)
      rw [Set.encard_singleton] at h2
      have h3 := ENat.toENNReal_le.mpr h2
      rwa [ENat.toENNReal_add, ENat.toENNReal_one] at h3
    rw [hlat_eq, hauto]
    exact hsplit.trans (add_le_add le_rfl (hkzSiegel_encard_sdiff_zero_le
      (hkzFundDomain_subset_hkzSiegelRightSet (by omega) hγ) hR'))
  have hΦ_int : ∫⁻ x, QuotientGroup.automorphize (Γ := specialLinearIntSubgroup d) Φ x
      ∂(slQuotientProbMeasure d) < ⊤ := by
    rw [slQuotientProbMeasure_eq_hkzFundDomain,
      QuotientGroup.lintegral_automorphize_prob (isFundamentalDomain_hkzFundDomain d)
        (hkzFundDomain_measure_ne_zero d) (hkzFundDomain_measure_lt_top hd).ne hΦ_meas]
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr
      (hkzFundDomain_measure_ne_zero d))) ?_
    rw [lintegral_indicator (measurableSet_hkzFundDomain d)]
    have hmono : ∫⁻ g in hkzFundDomain d, ENNReal.ofReal (hkzSiegelConstant d * ∑ m : Fin d,
          R' ^ (m.1 + 1) * (∏ j : Fin (m.1 + 1), ‖gramSchmidt ℝ (matrixCols g.1)
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹) ∂Measure.haar ≤
        ∫⁻ g in hkzSiegelRightSet d, ENNReal.ofReal (hkzSiegelConstant d * ∑ m : Fin d,
          R' ^ (m.1 + 1) * (∏ j : Fin (m.1 + 1), ‖gramSchmidt ℝ (matrixCols g.1)
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹) ∂Measure.haar :=
      lintegral_mono_set (hkzFundDomain_subset_hkzSiegelRightSet (by omega))
    refine hmono.trans_lt ?_
    have hsum_eq : (fun g : SL(d, ℝ) ↦ ENNReal.ofReal (hkzSiegelConstant d * ∑ m : Fin d,
          R' ^ (m.1 + 1) * (∏ j : Fin (m.1 + 1), ‖gramSchmidt ℝ (matrixCols g.1)
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹)) =
        fun g ↦ ∑ m : Fin d, ENNReal.ofReal (hkzSiegelConstant d * R' ^ (m.1 + 1)) *
          ENNReal.ofReal (∏ j : Fin (m.1 + 1), ‖gramSchmidt ℝ (matrixCols g.1)
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹ := by
      funext g
      have hC_nn : 0 ≤ hkzSiegelConstant d := by rw [hkzSiegelConstant_def]; positivity
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hC_nn (pow_nonneg hR' _))]
      · intro m _
        exact mul_nonneg hC_nn (mul_nonneg (pow_nonneg hR' _)
          (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
    rw [hsum_eq]
    have hcols_m : ∀ m : Fin d, Measurable fun g : SL(d, ℝ) ↦ ENNReal.ofReal (∏ j : Fin (m.1 + 1),
        ‖gramSchmidt ℝ (matrixCols g.1)
          ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹ := fun m ↦
      ((Finset.measurable_prod _ fun j _ ↦
        ((measurable_gramSchmidt_sl _).comp (measurable_matrixCols_sl d)).norm).inv).ennreal_ofReal
    rw [lintegral_finsetSum _ fun m _ ↦ (hcols_m m).const_mul _]
    refine ENNReal.sum_lt_top.mpr fun m _ ↦ ?_
    rw [lintegral_const_mul _ (hcols_m m)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_inv_prod_gramSchmidt_hkzSiegelRightSet_lt_top hd m)
  calc ∫⁻ x, ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) ∩
          Metric.closedBall 0 R).encard ∂(slQuotientProbMeasure d)
      ≤ ∫⁻ x, (1 + QuotientGroup.automorphize (Γ := specialLinearIntSubgroup d) Φ x)
          ∂(slQuotientProbMeasure d) := lintegral_mono hpt
    _ = 1 + ∫⁻ x, QuotientGroup.automorphize (Γ := specialLinearIntSubgroup d) Φ x
          ∂(slQuotientProbMeasure d) := by
        rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hΦ_int⟩

/-- The uniform dominating function `PaperLib.Dynamics.hkzDominatingBound d` is integrable on
`(X_d, slQuotientProbMeasure d)` for every `d ≥ 2`. -/
theorem integrable_hkzDominatingBound {d : ℕ} (hd : 2 ≤ d) :
    Integrable (hkzDominatingBound d) (slQuotientProbMeasure d) := by
  have hauto_meas : Measurable
      (QuotientGroup.automorphize (Γ := specialLinearIntSubgroup d) (hkzRaw d)) :=
    QuotientGroup.measurable_automorphize_ennreal (hkzRaw_measurable d)
  refine ⟨hauto_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
  have heq_enorm : (fun x ↦ ‖hkzDominatingBound d x‖ₑ) = fun x ↦
      ENNReal.ofReal
        (QuotientGroup.automorphize (Γ := specialLinearIntSubgroup d) (hkzRaw d) x).toReal := by
    funext x
    change ‖(QuotientGroup.automorphize (Γ := specialLinearIntSubgroup d) (hkzRaw d) x).toReal‖ₑ =
      _
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  change ∫⁻ x, ‖hkzDominatingBound d x‖ₑ ∂(slQuotientProbMeasure d) < ⊤
  rw [heq_enorm]
  exact (lintegral_mono fun x ↦ ENNReal.ofReal_toReal_le).trans_lt (lintegral_hkzRaw_lt_top hd)

/-- For every $d \ge 2$, every $n \ge 1$, and almost every
$x \in X_d$, the normalized lattice count $|(\Lambda(x) \setminus \{0\}) \cap \overline{B}(0, n)| /
\mathrm{vol}(\overline{B}(0, n))$ is bounded by `PaperLib.Dynamics.hkzDominatingBound d x`. -/
theorem encard_unimodularLattice_sdiff_zero_closedBall_div_le_hkzDominatingBound
    {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d ∂(slQuotientProbMeasure d),
      ((((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
        Metric.closedBall 0 (n : ℝ)).encard.toENNReal.toReal) /
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) ≤
          hkzDominatingBound d x := by
  have hauto_meas := QuotientGroup.measurable_automorphize_ennreal
    (Γ := specialLinearIntSubgroup d) (hkzRaw_measurable d)
  have hauto_ae : ∀ᵐ x ∂(slQuotientProbMeasure d),
      QuotientGroup.automorphize (Γ := specialLinearIntSubgroup d) (hkzRaw d) x ≠ ⊤ :=
    (ae_lt_top hauto_meas (lintegral_hkzRaw_lt_top hd).ne).mono fun x hx ↦ hx.ne
  filter_upwards [hauto_ae] with x hx_top
  induction x using QuotientGroup.induction_on with | H g =>
  obtain ⟨γ, hγ, _⟩ := existsUnique_hkzFundDomain d g
  let g₀ : SL(d, ℝ) := g * (γ : SL(d, ℝ))
  have hx_eq : QuotientGroup.mk g = QuotientGroup.mk g₀ :=
    (QuotientGroup.mk_mul_of_mem g γ.2).symm
  have hlat_eq : unimodularLatticeOfCoset (QuotientGroup.mk g) = unimodularLatticeOfMatrix g₀ := by
    rw [hx_eq, unimodularLatticeOfCoset_mk]
  have hg₀_right : g₀ ∈ hkzSiegelRightSet d := hkzFundDomain_subset_hkzSiegelRightSet (by omega) hγ
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hbd_enn := hkzSiegel_encard_sdiff_zero_div_rpow_le hg₀_right hn1
  have hvol_scale : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)) =
      (n : ℝ) ^ d * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have hball_eq : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) =
        (n : ℝ) • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      ext v; simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set_iff_inv_smul_mem₀
        hn_pos.ne', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn0)]
      rw [inv_mul_le_one₀ hn_pos]
    rw [hball_eq, Measure.real, Measure.addHaar_smul_of_nonneg volume hn0,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hn0 d)]
    rfl
  have hball1_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have hpos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
        (measure_mono Metric.ball_subset_closedBall)
    exact ENNReal.toReal_pos hpos.ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top.ne
  have hraw_le : hkzRaw d g₀ ≤ QuotientGroup.automorphize (Γ := specialLinearIntSubgroup d)
      (hkzRaw d) (QuotientGroup.mk g) := by
    rw [hx_eq, QuotientGroup.automorphize_mk_eq_tsum_mul]
    exact (le_tsum (fun γ' : specialLinearIntSubgroup d ↦ hkzRaw d (g₀ * γ'))
      (1 : specialLinearIntSubgroup d)).trans_eq' (by simp)
  have hbd_real : ((((unimodularLatticeOfCoset (QuotientGroup.mk g) :
      Set (EuclideanSpace ℝ (Fin d))) \ {0}) ∩
        Metric.closedBall 0 (n : ℝ)).encard.toENNReal.toReal) ≤
      (n : ℝ) ^ d * (hkzSiegelConstant d * ∑ m : Fin d, (∏ j : Fin (m.1 + 1),
        ‖gramSchmidt ℝ (matrixCols g₀.1)
          ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹) := by
    rw [hlat_eq]
    have hC_nn : 0 ≤ hkzSiegelConstant d * ∑ m : Fin d, (∏ j : Fin (m.1 + 1),
        ‖gramSchmidt ℝ (matrixCols g₀.1)
          ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹ := by
      have : 0 ≤ hkzSiegelConstant d := by rw [hkzSiegelConstant_def]; positivity
      exact mul_nonneg this (Finset.sum_nonneg fun _ _ ↦
        inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      hbd_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hn0 d),
      ENNReal.toReal_ofReal hC_nn] at hto
  have hraw_toReal : (hkzRaw d g₀).toReal ≤ hkzDominatingBound d (QuotientGroup.mk g) := by
    change (hkzRaw d g₀).toReal ≤
      (QuotientGroup.automorphize (Γ := specialLinearIntSubgroup d)
        (hkzRaw d) (QuotientGroup.mk g)).toReal
    exact ENNReal.toReal_mono hx_top hraw_le
  have hraw_val : (hkzRaw d g₀).toReal =
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        (hkzSiegelConstant d * ∑ m : Fin d, (∏ j : Fin (m.1 + 1),
          ‖gramSchmidt ℝ (matrixCols g₀.1)
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹) := by
    dsimp only [hkzRaw]
    rw [Set.indicator_of_mem hg₀_right, ENNReal.toReal_ofReal, mul_assoc]
    have : 0 ≤ hkzSiegelConstant d := by rw [hkzSiegelConstant_def]; positivity
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) this)
      (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  rw [hvol_scale, div_le_iff₀ (mul_pos (pow_pos hn_pos d) hball1_pos)]
  refine hbd_real.trans ?_
  calc (n : ℝ) ^ d * (hkzSiegelConstant d * ∑ m : Fin d, (∏ j : Fin (m.1 + 1),
          ‖gramSchmidt ℝ (matrixCols g₀.1)
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩‖)⁻¹)
      = (hkzRaw d g₀).toReal * ((n : ℝ) ^ d *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
        rw [hraw_val]; field_simp [hball1_pos.ne']
    _ ≤ hkzDominatingBound d (QuotientGroup.mk g) *
          ((n : ℝ) ^ d * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
        mul_le_mul_of_nonneg_right hraw_toReal (mul_nonneg (pow_nonneg hn0 d) hball1_pos.le)

end HkzFundDomainAndMomentBounds

end PaperLib.Dynamics

end
