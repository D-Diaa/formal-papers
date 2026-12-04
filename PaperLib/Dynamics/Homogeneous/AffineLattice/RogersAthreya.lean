module

public import PaperLib.Dynamics.Homogeneous.AffineLattice.Basic

import PaperLib.Dynamics.Homogeneous.AffineLattice.SiegelMeanValue
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Rogers' Second-Moment Identity and Athreya's Avoidance Bound on $Y_d$

This module establishes Rogers' affine second-moment formula on the space
$Y_d = \mathrm{ASL}(d, \mathbb{R}) / \mathrm{ASL}(d, \mathbb{Z})$ of affine unimodular lattices
in $\mathbb{R}^d$ ($d \ge 2$), together with its Paley--Zygmund / Cauchy--Schwarz avoidance
consequences, infinite-volume vanishing, Athreya's strict avoidance inequality, covolume-$\tau$
rescaling, and sharpness witnesses under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Rogers' affine second-moment identity (`2 ≤ d`)**:
   `PaperLib.Dynamics.lintegral_encard_affineLattice_inter_sq` proves
   $\int_{Y_d} |\Lambda \cap A|^2 \, d\mu_d(\Lambda) = \mathrm{vol}(A) + \mathrm{vol}(A)^2$
   for every measurable set $A \subseteq \mathbb{R}^d$, by expanding the fiberwise lattice-count
   square over $\mathbb{Z}^d \times \mathbb{Z}^d$, reindexing $(z, w) \mapsto (z, z + u)$,
   unfolding the $z$-sum over $[0, 1)^d$, splitting $u = 0$ from $u \ne 0$, and applying Siegel's
   mean value theorem `PaperLib.Dynamics.lintegral_tsum_unimodularLattice_nonzero` and Tonelli.
2. **Cauchy--Schwarz / Paley--Zygmund avoidance bounds (`2 ≤ d`)**:
   `PaperLib.Dynamics.affineUnimodularMeasure_disjoint_le`,
   `PaperLib.Dynamics.affineUnimodularMeasure_disjoint_le_inv`, and
   `PaperLib.Dynamics.affineUnimodularMeasure_disjoint_eq_zero_of_volume_eq_top` prove
   $\mu_d(\{\Lambda \mid \Lambda \cap A = \varnothing\}) \le (1 + \mathrm{vol}(A))^{-1}$,
   vanishing when $\mathrm{vol}(A) = \infty$.
3. **Athreya's strict avoidance bound and covolume-$\tau$ rescaling (`2 ≤ d`)**:
   `PaperLib.Dynamics.athreya_affineUnimodularMeasure_disjoint_lt`,
   `PaperLib.Dynamics.athreya_affineUnimodularMeasure_disjoint_lt_inv`,
   `PaperLib.Dynamics.athreya_scale_affineUnimodularMeasure_disjoint_lt`,
   `PaperLib.Dynamics.affineUnimodularMeasure_scale_disjoint_le`, and
   `PaperLib.Dynamics.affineUnimodularMeasure_scale_disjoint_eq_zero_of_volume_eq_top` establish the
   strict
   inequality $< (1 + \mathrm{vol}(A))^{-1}$ for $0 < \mathrm{vol}(A) < \infty$ (via
   $L^1$-translation continuity on $1_A$ and open positivity on $X_d$) and its rescaled
   covolume-$\tau$ counterpart $< \tau / (\tau + \mathrm{vol}(S))$.
4. **Sharpness counterexamples**:
   `PaperLib.Dynamics.affineUnimodularMeasure_one_disjoint_Ico_eq_half`,
   `PaperLib.Dynamics.not_athreya_dim_one`,
   `PaperLib.Dynamics.not_lintegral_encard_affineLattice_inter_sq_one`,
   `PaperLib.Dynamics.affineUnimodularMeasure_disjoint_empty`,
   `PaperLib.Dynamics.not_athreya_volume_zero`,
   `PaperLib.Dynamics.affineUnimodularMeasure_disjoint_univ`, and
   `PaperLib.Dynamics.not_athreya_volume_top` show
   that $2 \le d$, $0 < \mathrm{vol}(A)$, and $\mathrm{vol}(A) < \infty$ are each sharp.

## Main declarations

- `PaperLib.Dynamics.lintegral_encard_affineLattice_inter_sq`.
- `PaperLib.Dynamics.affineUnimodularMeasure_disjoint_le`,
  `PaperLib.Dynamics.affineUnimodularMeasure_disjoint_le_inv`,
  `PaperLib.Dynamics.affineUnimodularMeasure_disjoint_eq_zero_of_volume_eq_top`.
- `PaperLib.Dynamics.athreya_affineUnimodularMeasure_disjoint_lt`,
  `PaperLib.Dynamics.athreya_affineUnimodularMeasure_disjoint_lt_inv`,
  `PaperLib.Dynamics.athreya_scale_affineUnimodularMeasure_disjoint_lt`,
  `PaperLib.Dynamics.affineUnimodularMeasure_scale_disjoint_le`,
  `PaperLib.Dynamics.affineUnimodularMeasure_scale_disjoint_eq_zero_of_volume_eq_top`.
- `PaperLib.Dynamics.affineUnimodularMeasure_one_disjoint_Ico_eq_half`,
  `PaperLib.Dynamics.not_athreya_dim_one`,
  `PaperLib.Dynamics.not_lintegral_encard_affineLattice_inter_sq_one`,
  `PaperLib.Dynamics.affineUnimodularMeasure_disjoint_empty`,
  `PaperLib.Dynamics.not_athreya_volume_zero`,
  `PaperLib.Dynamics.affineUnimodularMeasure_disjoint_univ`,
  `PaperLib.Dynamics.not_athreya_volume_top`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Matrix MatrixGroups NNReal Pointwise
open _root_.Dynamics

namespace PaperLib.Dynamics

/-! ### 1. Rogers' affine second-moment identity (`2 ≤ d`) -/

section RogersSecondMoment

private lemma sl_coe_inv_mul {d : ℕ} (g : SL(d, ℝ)) : g⁻¹.1 * g.1 = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma sl_mulVec_int_inj {d : ℕ} (g : SL(d, ℝ)) :
    Function.Injective fun z : Fin d → ℤ ↦ WithLp.toLp 2 (g.1.mulVec fun i ↦ (z i : ℝ)) := by
  intro z₁ z₂ hz
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ g⁻¹.1.mulVec v.ofLp) hz
  simp only [Matrix.mulVec_mulVec, sl_coe_inv_mul, Matrix.one_mulVec] at h1
  exact funext fun i ↦ Int.cast_injective (α := ℝ) (congr_fun h1 i)

private lemma encard_affineLatticeOfElement_inter {d : ℕ} (p : AffineSL d)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    ((affineLatticeOfElement p ∩ A).encard : ℝ≥0∞) =
      ∑' z : Fin d → ℤ, A.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (p • WithLp.toLp 2 (fun i ↦ (z i : ℝ))) := by
  let φ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun z ↦ p • WithLp.toLp 2 (fun i ↦ (z i : ℝ))
  have hφ_inj : Function.Injective φ := fun z₁ z₂ hz ↦ by
    have hinj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ p⁻¹ • v) hz
    simp only [φ, ← mul_smul, inv_mul_cancel, one_smul] at hinj
    exact funext fun i ↦ Int.cast_injective (α := ℝ)
      (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hinj)
  have hset : affineLatticeOfElement p ∩ A = φ '' (φ ⁻¹' A) := by
    rw [Set.image_preimage_eq_inter_range, Set.inter_comm, affineLatticeOfElement_def]
  rw [hset, hφ_inj.encard_image, ← ENNReal.tsum_set_one (φ ⁻¹' A),
    tsum_subtype (φ ⁻¹' A) (fun _ ↦ (1 : ℝ≥0∞))]
  exact tsum_congr fun _ ↦ rfl

private lemma measurePreserving_mulVec_pi {d : ℕ} (g : SL(d, ℝ)) :
    MeasurePreserving (fun x : Fin d → ℝ ↦ g.1.mulVec x) volume volume := by
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' g.1
  have hdet : LinearMap.det L = 1 := by rw [LinearMap.det_toLin', g.2]
  exact ⟨(LinearMap.continuous_of_finiteDimensional L).measurable,
    (Measure.map_linearMap_addHaar_pi_eq_smul_addHaar (f := L) (by simp [hdet]) volume).trans
      (by simp [hdet])⟩

private def intPiSubgroup (d : ℕ) : AddSubgroup (Fin d → ℝ) :=
  AddSubgroup.pi Set.univ fun _ ↦ AddSubgroup.zmultiples (1 : ℝ)

private lemma mem_intPiSubgroup_iff {d : ℕ} (v : Fin d → ℝ) :
    v ∈ intPiSubgroup d ↔ ∀ i : Fin d, ∃ z : ℤ, (z : ℝ) = v i := by
  simp only [intPiSubgroup, AddSubgroup.mem_pi, Set.mem_univ, forall_true_left,
    AddSubgroup.mem_zmultiples_iff, zsmul_one]

private noncomputable def intPiEquiv (d : ℕ) : (Fin d → ℤ) ≃ intPiSubgroup d where
  toFun z := ⟨fun i ↦ (z i : ℝ), (mem_intPiSubgroup_iff _).mpr fun i ↦ ⟨z i, rfl⟩⟩
  invFun v i := Classical.choose ((mem_intPiSubgroup_iff v.1).mp v.2 i)
  left_inv z := funext fun i ↦ Int.cast_injective (α := ℝ)
    (Classical.choose_spec ((mem_intPiSubgroup_iff _).mp
      ((mem_intPiSubgroup_iff _).mpr fun i ↦ ⟨z i, rfl⟩) i))
  right_inv v := Subtype.ext (funext fun i ↦
    Classical.choose_spec ((mem_intPiSubgroup_iff v.1).mp v.2 i))

private instance instCountableIntPiSubgroup (d : ℕ) : Countable (intPiSubgroup d) :=
  (intPiEquiv d).symm.injective.countable

private lemma add_int_mem_Ico_iff (r : ℝ) (k : ℤ) :
    r + (k : ℝ) ∈ Set.Ico (0 : ℝ) 1 ↔ k = -⌊r⌋ := by
  simp only [Set.mem_Ico]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hf : ⌊r⌋ = -k := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    omega
  · subst h; push_cast; exact ⟨by linarith [Int.floor_le r], by linarith [Int.lt_floor_add_one r]⟩

private lemma isAddFundamentalDomain_unitCube (d : ℕ) :
    IsAddFundamentalDomain (intPiSubgroup d)
      (Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1)) volume := by
  refine IsAddFundamentalDomain.mk'
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet fun y ↦ ?_
  refine ⟨⟨fun i ↦ ((-⌊y i⌋ : ℤ) : ℝ), (mem_intPiSubgroup_iff _).mpr fun i ↦ ⟨-⌊y i⌋, rfl⟩⟩,
    fun i _ ↦ ?_, fun v hv ↦ Subtype.ext (funext fun i ↦ ?_)⟩
  · change (-⌊y i⌋ : ℤ) + y i ∈ Set.Ico (0 : ℝ) 1
    rw [add_comm]; exact (add_int_mem_Ico_iff (y i) (-⌊y i⌋)).mpr rfl
  · obtain ⟨z, hz⟩ := (mem_intPiSubgroup_iff v.1).mp v.2 i
    have hi : y i + (z : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by rw [add_comm, hz]; exact hv i trivial
    rw [← hz, (add_int_mem_Ico_iff (y i) z).mp hi]

private lemma affineFiberLIntegral_encard_sq {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (g : SL(d, ℝ)) :
    affineFiberLIntegral
        (fun Λ : AffineUnimodularSpace d ↦ ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞) ^ 2)
        (QuotientGroup.mk g) =
      volume A +
        ∑' v : ((unimodularLatticeOfCoset (QuotientGroup.mk g) : Set (EuclideanSpace ℝ (Fin d))) \
            {0} : Set (EuclideanSpace ℝ (Fin d))),
          ∫⁻ w : EuclideanSpace ℝ (Fin d),
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) w * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w + v.1)
            ∂volume := by
  rw [affineFiberLIntegral_mk]
  let ψ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun u ↦ WithLp.toLp 2 (g.1.mulVec u)
  have hψ_mp : MeasurePreserving ψ volume volume :=
    (PiLp.volume_preserving_toLp (Fin d)).comp (measurePreserving_mulVec_pi g)
  let B : Set (Fin d → ℝ) := ψ ⁻¹' A
  have hB : MeasurableSet B := hA.preimage hψ_mp.measurable
  let indB : (Fin d → ℝ) → ℝ≥0∞ := B.indicator fun _ ↦ 1
  let intCast : (Fin d → ℤ) → (Fin d → ℝ) := fun z i ↦ (z i : ℝ)
  have hpt : ∀ y : Fin d → ℝ,
      ((affineLatticeOfCoset (QuotientGroup.mk ⟨g, g.1.mulVec y⟩) ∩ A).encard : ℝ≥0∞) ^ 2 =
        ∑' u : Fin d → ℤ, ∑' z : Fin d → ℤ,
          indB (intCast z + y) * indB (intCast (z + u) + y) := fun y ↦ by
    have h1 : ((affineLatticeOfCoset (QuotientGroup.mk ⟨g, g.1.mulVec y⟩) ∩ A).encard : ℝ≥0∞) =
        ∑' z : Fin d → ℤ, indB (intCast z + y) := by
      rw [affineLatticeOfCoset_mk, encard_affineLatticeOfElement_inter]
      refine tsum_congr fun z ↦ ?_
      have hact : (⟨g, g.1.mulVec y⟩ : AffineSL d) • WithLp.toLp 2 (intCast z) =
          ψ (intCast z + y) := by ext i; simp [ψ, intCast, affineSL_smul_apply, Matrix.mulVec_add]
      rw [hact]; rfl
    rw [h1, pow_two, ← ENNReal.tsum_mul_right,
      show (∑' z : Fin d → ℤ, indB (intCast z + y) * ∑' w : Fin d → ℤ, indB (intCast w + y)) =
          ∑' z : Fin d → ℤ, ∑' u : Fin d → ℤ, indB (intCast z + y) * indB (intCast (z + u) + y) from
        tsum_congr fun z ↦ ENNReal.tsum_mul_left.symm.trans
          ((Equiv.addLeft z).tsum_eq fun w ↦ indB (intCast z + y) * indB (intCast w + y)).symm,
      tsum_comm]
  simp_rw [hpt]
  have hmeas_z : ∀ u z : Fin d → ℤ,
      Measurable fun y : Fin d → ℝ ↦ indB (intCast z + y) * indB (intCast (z + u) + y) :=
    fun _ _ ↦ (measurable_const.indicator (hB.preimage (measurable_const_add _))).mul
      (measurable_const.indicator (hB.preimage (measurable_const_add _)))
  rw [lintegral_tsum fun u ↦ (Measurable.tsum fun z ↦ hmeas_z u z).aemeasurable]
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun v ↦ ∫⁻ w : EuclideanSpace ℝ (Fin d),
    A.indicator (fun _ ↦ (1 : ℝ≥0∞)) w * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w + v) ∂volume
  have hterm : ∀ u : Fin d → ℤ,
      (∫⁻ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1),
          ∑' z : Fin d → ℤ, indB (intCast z + y) * indB (intCast (z + u) + y) ∂volume) =
        f (ψ (intCast u)) := fun u ↦ by
    rw [lintegral_tsum fun z ↦ (hmeas_z u z).aemeasurable]
    have hshift : ∀ z : Fin d → ℤ,
        (fun y : Fin d → ℝ ↦ indB (intCast z + y) * indB (intCast (z + u) + y)) =
          fun y ↦ indB (intPiEquiv d z +ᵥ y) * indB ((intPiEquiv d z +ᵥ y) + intCast u) :=
      fun z ↦ funext fun y ↦ by
        have hcast_add : intCast (z + u) = intCast z + intCast u := by ext i; simp [intCast]
        change indB (intCast z + y) * indB (intCast (z + u) + y) =
          indB (intCast z + y) * indB ((intCast z + y) + intCast u)
        rw [hcast_add, add_right_comm]
    simp_rw [hshift]
    rw [(intPiEquiv d).tsum_eq fun v : intPiSubgroup d ↦
        ∫⁻ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1),
          indB (v +ᵥ y) * indB ((v +ᵥ y) + intCast u) ∂volume,
      ← (isAddFundamentalDomain_unitCube d).lintegral_eq_tsum''
        (fun x : Fin d → ℝ ↦ indB x * indB (x + intCast u))]
    let G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun w ↦
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) w * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w + ψ (intCast u))
    have hcomp_psi : ∀ x : Fin d → ℝ, indB x * indB (x + intCast u) = G (ψ x) := fun x ↦ by
      have hψ_add : ψ (x + intCast u) = ψ x + ψ (intCast u) := by ext i; simp [ψ, Matrix.mulVec_add]
      change A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ψ x) *
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ψ (x + intCast u)) = G (ψ x)
      rw [hψ_add]
    simp_rw [hcomp_psi]
    exact hψ_mp.lintegral_comp ((measurable_const.indicator hA).mul
      (measurable_const.indicator (hA.preimage (measurable_add_const _))))
  simp_rw [hterm]
  have hf0 : f (ψ (intCast 0)) = volume A := by
    have hψ0 : ψ (intCast 0) = 0 := by ext i; simp [ψ, intCast, Matrix.mulVec]
    rw [hψ0]; simp only [f, add_zero]
    have hind_sq : (fun w : EuclideanSpace ℝ (Fin d) ↦
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) w * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) w) =
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by funext w; by_cases hw : w ∈ A <;> simp [hw]
    rw [hind_sq, lintegral_indicator hA, setLIntegral_one]
  rw [tsum_eq_add_tsum_ite (0 : Fin d → ℤ), hf0]; congr 1
  let S₀ : Set (Fin d → ℤ) := ({0} : Set (Fin d → ℤ))ᶜ
  let e : S₀ ≃ (((unimodularLatticeOfCoset (QuotientGroup.mk g) :
      Set (EuclideanSpace ℝ (Fin d))) \ {0} : Set (EuclideanSpace ℝ (Fin d)))) :=
    { toFun := fun u ↦ ⟨ψ (intCast u.1), by
        rw [unimodularLatticeOfCoset_mk, Set.mem_sdiff, SetLike.mem_coe,
          mem_unimodularLatticeOfMatrix_iff, mem_singleton_iff]
        refine ⟨⟨u.1, rfl⟩, fun h0 ↦ u.2 (sl_mulVec_int_inj g (h0.trans ?_))⟩
        ext i; simp [Matrix.mulVec]⟩
      invFun := fun v ↦ ⟨Classical.choose (mem_unimodularLatticeOfMatrix_iff.mp
          (by simpa [unimodularLatticeOfCoset_mk] using v.2.1)), fun h0 ↦ v.2.2 <| by
        have hv0 := Classical.choose_spec (mem_unimodularLatticeOfMatrix_iff.mp
          (by simpa [unimodularLatticeOfCoset_mk] using v.2.1))
        rw [← hv0, h0]; ext i; simp [Matrix.mulVec]⟩
      left_inv := fun u ↦ Subtype.ext (sl_mulVec_int_inj g <|
        Classical.choose_spec (mem_unimodularLatticeOfMatrix_iff.mp (by simp [ψ, intCast])))
      right_inv := fun v ↦ Subtype.ext <| Classical.choose_spec
        (mem_unimodularLatticeOfMatrix_iff.mp
          (by simpa [unimodularLatticeOfCoset_mk] using v.2.1)) }
  refine (tsum_congr fun x ↦ ?_).trans
    ((tsum_subtype S₀ (fun u ↦ f (ψ (intCast u)))).symm.trans (e.tsum_eq fun v ↦ f v.1))
  by_cases hx : x = 0 <;> simp [S₀, hx]

/-- **Rogers' affine second-moment identity (`2 ≤ d`):** for every dimension `d ≥ 2` and every
measurable set `A ⊆ EuclideanSpace ℝ (Fin d)`,
$$\int_{Y_d} |\Lambda \cap A|^2 \, d\mu_d(\Lambda) = \mathrm{vol}(A) + \mathrm{vol}(A)^2.$$ -/
theorem lintegral_encard_affineLattice_inter_sq {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    ∫⁻ Λ : AffineUnimodularSpace d,
        ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞) ^ 2 ∂(affineUnimodularMeasure d) =
      volume A + volume A ^ 2 := by
  let F : AffineUnimodularSpace d → ℝ≥0∞ := fun Λ ↦
    ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞) ^ 2
  have hF : Measurable F := (measurable_encard_affineLattice_inter hA).pow_const 2
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun v ↦ ∫⁻ w : EuclideanSpace ℝ (Fin d),
    A.indicator (fun _ ↦ (1 : ℝ≥0∞)) w * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w + v) ∂volume
  have hjoint_vw : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 + p.1) :=
    (measurable_const.indicator (hA.preimage measurable_snd)).mul
      (measurable_const.indicator (hA.preimage (measurable_snd.add measurable_fst)))
  have hfiber_eq : ∀ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
      affineFiberLIntegral F x = volume A +
        ∑' v : ((unimodularLatticeOfCoset x : Set (EuclideanSpace ℝ (Fin d))) \ {0} :
          Set (EuclideanSpace ℝ (Fin d))), f v.1 := fun x ↦ by
    induction x using QuotientGroup.induction_on with | H g =>
    exact affineFiberLIntegral_encard_sq hA g
  rw [lintegral_affineUnimodularMeasure_eq_lintegral_slQuotient d hF]
  simp_rw [hfiber_eq]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum_unimodularLattice_nonzero hd hjoint_vw.lintegral_prod_right']
  congr 1
  change ∫⁻ v, (∫⁻ w, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) w *
    A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w + v) ∂volume) ∂volume = volume A ^ 2
  rw [lintegral_lintegral_swap hjoint_vw.aemeasurable]
  have hinner : ∀ w : EuclideanSpace ℝ (Fin d),
      (∫⁻ v, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) w *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w + v) ∂volume) =
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) w * volume A := fun w ↦ by
    have hm_shift : Measurable fun v : EuclideanSpace ℝ (Fin d) ↦
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w + v) :=
      (measurable_const.indicator hA).comp (measurable_const_add w)
    rw [lintegral_const_mul _ hm_shift]; congr 1
    exact (lintegral_add_left_eq_self (A.indicator fun _ ↦ (1 : ℝ≥0∞)) w).trans
      ((lintegral_indicator hA _).trans (setLIntegral_one A))
  simp_rw [hinner]
  rw [lintegral_mul_const _ (measurable_const.indicator hA), lintegral_indicator hA,
    setLIntegral_one, pow_two]

end RogersSecondMoment

/-! ### 2. Cauchy--Schwarz / Paley--Zygmund avoidance bounds (`2 ≤ d`) -/

section PaleyZygmundAvoidance

private lemma measurableSet_disjoint_affineLattice {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    MeasurableSet {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅} := by
  rw [show {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅} =
      (fun Λ : AffineUnimodularSpace d ↦
        ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞)) ⁻¹' {0} by
    ext Λ; simp [ENat.toENNReal_eq_zero, Set.encard_eq_zero]]
  exact (measurable_encard_affineLattice_inter hA) (measurableSet_singleton 0)

private lemma ofReal_inv_one_add_toReal {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    ENNReal.ofReal (1 / (1 + x.toReal)) = (1 + x)⁻¹ := by
  have hnn : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  rw [one_div, ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_add zero_le_one hnn,
    ENNReal.ofReal_one, ENNReal.ofReal_toReal hx]

private lemma lintegral_encard_toReal_eq_and_integrable {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hA_lt : volume A < ⊤) :
    (∀ᵐ Λ ∂(affineUnimodularMeasure d),
        ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞) ≠ ⊤) ∧
      Integrable (fun Λ : AffineUnimodularSpace d ↦
        ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞).toReal) (affineUnimodularMeasure d) ∧
      Integrable (fun Λ : AffineUnimodularSpace d ↦
        (((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞).toReal) ^ 2) (affineUnimodularMeasure d) ∧
      (∫ Λ : AffineUnimodularSpace d,
        ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞).toReal ∂(affineUnimodularMeasure d) =
          (volume A).toReal) ∧
      (∫ Λ : AffineUnimodularSpace d,
        (((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞).toReal) ^ 2 ∂(affineUnimodularMeasure d) =
          (volume A).toReal + (volume A).toReal ^ 2) := by
  let μ := affineUnimodularMeasure d
  let N : AffineUnimodularSpace d → ℝ := fun Λ ↦
    ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞).toReal
  have hm := measurable_encard_affineLattice_inter hA
  have h1_lt : ∫⁻ Λ, ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞) ∂μ < ⊤ := by
    rwa [lintegral_encard_affineLattice_inter hA]
  have h2_lt : ∫⁻ Λ, ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞) ^ 2 ∂μ < ⊤ := by
    rw [lintegral_encard_affineLattice_inter_sq hd hA]
    exact ENNReal.add_lt_top.mpr ⟨hA_lt, ENNReal.pow_lt_top hA_lt⟩
  have hae : ∀ᵐ Λ ∂μ, ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞) ≠ ⊤ :=
    (ae_lt_top hm h1_lt.ne).mono fun _ h ↦ h.ne
  have hN_int : Integrable N μ := ⟨hm.ennreal_toReal.aestronglyMeasurable, by
    change ∫⁻ Λ, ‖N Λ‖ₑ ∂μ < ⊤
    rw [show (fun Λ ↦ ‖N Λ‖ₑ) = fun Λ ↦ ENNReal.ofReal (N Λ) from funext fun _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]]
    exact (lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le).trans_lt h1_lt⟩
  have hN2_int : Integrable (fun Λ ↦ N Λ ^ 2) μ :=
    ⟨(hm.ennreal_toReal.pow_const 2).aestronglyMeasurable, by
      change ∫⁻ Λ, ‖N Λ ^ 2‖ₑ ∂μ < ⊤
      rw [show (fun Λ ↦ ‖N Λ ^ 2‖ₑ) = fun Λ ↦ ENNReal.ofReal (N Λ ^ 2) from funext fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]]
      refine (lintegral_mono fun Λ ↦ ?_).trans_lt h2_lt
      dsimp only [N]; rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2⟩
  exact ⟨hae, hN_int, hN2_int,
    by rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        hN_int.1, lintegral_congr_ae (hae.mono fun _ hΛ ↦ ENNReal.ofReal_toReal hΛ),
        lintegral_encard_affineLattice_inter hA],
    by rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hN2_int.1,
        lintegral_congr_ae (hae.mono fun Λ hΛ ↦ by
          change ENNReal.ofReal ((((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞).toReal) ^ 2) = _
          rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hΛ]),
        lintegral_encard_affineLattice_inter_sq hd hA,
        ENNReal.toReal_add hA_lt.ne (ENNReal.pow_lt_top hA_lt).ne, ENNReal.toReal_pow]⟩

private lemma integral_quadratic_hit_identity {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hA_lt : volume A < ⊤) (c : ℝ) :
    let E : Set (AffineUnimodularSpace d) :=
      {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅}ᶜ
    Integrable (fun Λ : AffineUnimodularSpace d ↦
        (((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞).toReal -
          c * E.indicator (fun _ ↦ (1 : ℝ)) Λ) ^ 2) (affineUnimodularMeasure d) ∧
      ∫ Λ : AffineUnimodularSpace d,
        (((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞).toReal -
          c * E.indicator (fun _ ↦ (1 : ℝ)) Λ) ^ 2 ∂(affineUnimodularMeasure d) =
        ((volume A).toReal + (volume A).toReal ^ 2) - 2 * c * (volume A).toReal +
          c ^ 2 * (affineUnimodularMeasure d).real E := by
  intro E
  let μ := affineUnimodularMeasure d
  let N : AffineUnimodularSpace d → ℝ := fun Λ ↦
    ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞).toReal
  have hE : MeasurableSet E := (measurableSet_disjoint_affineLattice hA).compl
  obtain ⟨-, hN_int, hN2_int, hI1, hI2⟩ := lintegral_encard_toReal_eq_and_integrable hd hA hA_lt
  let f1 : AffineUnimodularSpace d → ℝ := fun Λ ↦ N Λ ^ 2
  let f2 : AffineUnimodularSpace d → ℝ := fun Λ ↦ (2 * c) * N Λ
  let f3 : AffineUnimodularSpace d → ℝ := fun Λ ↦ c ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) Λ
  have hf1 : Integrable f1 μ := hN2_int
  have hf2 : Integrable f2 μ := hN_int.const_mul (2 * c)
  have hf3 : Integrable f3 μ :=
    ((integrableOn_const (C := (1 : ℝ)) (measure_ne_top μ E)).integrable_indicator hE).const_mul _
  have hexpand : ∀ Λ : AffineUnimodularSpace d,
      (N Λ - c * E.indicator (fun _ ↦ (1 : ℝ)) Λ) ^ 2 = (f1 Λ - f2 Λ) + f3 Λ := fun Λ ↦ by
    dsimp only [f1, f2, f3]
    by_cases hΛ : Λ ∈ E
    · simp only [indicator_of_mem hΛ]; ring
    · have hemp : affineLatticeOfCoset Λ ∩ A = ∅ := by simpa [E, mem_compl_iff, not_not] using hΛ
      simp [N, hΛ, hemp]
  refine ⟨(funext hexpand) ▸ ((hf1.sub hf2).add hf3), ?_⟩
  change ∫ Λ, (N Λ - c * E.indicator (fun _ ↦ (1 : ℝ)) Λ) ^ 2 ∂μ = _
  simp_rw [hexpand]
  rw [integral_add (f := fun Λ ↦ f1 Λ - f2 Λ) (g := f3) (hf1.sub hf2) hf3,
    integral_sub (f := f1) (g := f2) hf1 hf2]
  dsimp only [f1, f2, f3]
  rw [integral_const_mul, integral_const_mul, integral_indicator_const 1 hE, smul_eq_mul, mul_one]
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) hI2 (congrArg (2 * c * ·) hI1)) rfl

private lemma volume_pos_implies_hitting_measure_pos {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hA_pos : 0 < volume A)
    (hA_lt : volume A < ⊤) :
    0 < (affineUnimodularMeasure d).real
      {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅}ᶜ := by
  let μ := affineUnimodularMeasure d
  let E : Set (AffineUnimodularSpace d) :=
    {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅}ᶜ
  refine ENNReal.toReal_pos (fun h0 ↦ ?_) (measure_ne_top μ E)
  obtain ⟨-, -, -, hI1, -⟩ := lintegral_encard_toReal_eq_and_integrable hd hA hA_lt
  have hae0 : ∀ᵐ Λ ∂μ, ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞).toReal = 0 := by
    refine (ae_iff.mpr (by simpa using h0 : μ {Λ | ¬ Λ ∉ E} = 0)).mono fun Λ hΛ ↦ ?_
    have hemp : affineLatticeOfCoset Λ ∩ A = ∅ := by simpa [E, mem_compl_iff, not_not] using hΛ
    simp [hemp]
  rw [integral_eq_zero_of_ae hae0] at hI1; linarith [ENNReal.toReal_pos hA_pos.ne' hA_lt.ne]

private lemma hitting_measure_compl_eq_one_sub {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    (affineUnimodularMeasure d).real
        {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅} =
      1 - (affineUnimodularMeasure d).real
        {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅}ᶜ := by
  let μ := affineUnimodularMeasure d
  have hsum := measureReal_add_measureReal_compl (μ := μ) (measurableSet_disjoint_affineLattice hA)
  have huniv : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [huniv] at hsum; linarith

/-- **Cauchy--Schwarz / Paley--Zygmund avoidance bound (`2 ≤ d`):** for `d ≥ 2` and every
measurable set `A ⊆ EuclideanSpace ℝ (Fin d)` of finite volume,
$$\mu_d(\{\Lambda \in Y_d \mid \Lambda \cap A = \varnothing\}) \le
  \frac{1}{1 + \mathrm{vol}(A)}.$$ -/
theorem affineUnimodularMeasure_disjoint_le {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hA_lt : volume A < ⊤) :
    affineUnimodularMeasure d
        {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅} ≤
      ENNReal.ofReal (1 / (1 + (volume A).toReal)) := by
  let μ := affineUnimodularMeasure d
  let D : Set (AffineUnimodularSpace d) :=
    {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅}
  rcases eq_or_ne (volume A) 0 with h0 | hne0
  · rw [h0, ENNReal.toReal_zero, add_zero, div_one, ENNReal.ofReal_one]; exact prob_le_one
  have ha_pos : 0 < (volume A).toReal := ENNReal.toReal_pos hne0 hA_lt.ne
  have hp_pos : 0 < μ.real Dᶜ :=
    volume_pos_implies_hitting_measure_pos hd hA (pos_iff_ne_zero.mpr hne0) hA_lt
  let a : ℝ := (volume A).toReal
  let p : ℝ := μ.real Dᶜ
  have hnn : 0 ≤ ∫ Λ, (((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞).toReal -
      (a / p) * Dᶜ.indicator (fun _ ↦ (1 : ℝ)) Λ) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [(integral_quadratic_hit_identity hd hA hA_lt (a / p)).2] at hnn
  change 0 ≤ (a + a ^ 2) - 2 * (a / p) * a + (a / p) ^ 2 * p at hnn
  rw [show (a + a ^ 2) - 2 * (a / p) * a + (a / p) ^ 2 * p = a + a ^ 2 - a ^ 2 / p by
    field_simp [hp_pos.ne']; ring] at hnn
  have hp_ge : a / (1 + a) ≤ p := by
    have h2 : a ^ 2 ≤ (a + a ^ 2) * p := (div_le_iff₀ hp_pos).mp (sub_nonneg.mp hnn)
    exact (div_le_iff₀' (by linarith)).mpr
      (le_of_mul_le_mul_left (by nlinarith : a * a ≤ a * ((1 + a) * p)) ha_pos)
  rw [← ofReal_measureReal (μ := μ) (s := D) (measure_ne_top μ D)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show μ.real D = 1 - p from hitting_measure_compl_eq_one_sub hA]
  have heq : 1 - a / (1 + a) = 1 / (1 + a) := by field_simp [(by linarith : 1 + a ≠ 0)]; ring
  linarith

/-- **Infinite-measure avoidance vanishing (`2 ≤ d`):** if `d ≥ 2` and
`A ⊆ EuclideanSpace ℝ (Fin d)` is measurable with `volume A = ⊤`, then almost every affine
unimodular lattice intersects `A`:
$$\mu_d(\{\Lambda \in Y_d \mid \Lambda \cap A = \varnothing\}) = 0.$$ -/
theorem affineUnimodularMeasure_disjoint_eq_zero_of_volume_eq_top {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hA_top : volume A = ⊤) :
    affineUnimodularMeasure d
      {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅} = 0 := by
  let μ := affineUnimodularMeasure d
  let D : Set (AffineUnimodularSpace d) :=
    {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅}
  let A_n : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ A ∩ Metric.closedBall 0 (n : ℝ)
  have hunion : ⋃ n : ℕ, A_n n = A := by
    ext v; simp only [A_n, mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨_, hvA, _⟩ ↦ hvA, fun hvA ↦ let ⟨n, hn⟩ := exists_nat_ge ‖v‖; ⟨n, hvA, hn⟩⟩
  have htend_vol : Tendsto (fun n : ℕ ↦ volume (A_n n)) atTop (𝓝 ⊤) := by
    rw [← hA_top, ← hunion]
    exact tendsto_measure_iUnion_atTop fun m n hmn ↦
      inter_subset_inter_right A (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
  have htend_inv : Tendsto (fun n : ℕ ↦ (1 + volume (A_n n))⁻¹) atTop (𝓝 0) := by
    rw [← ENNReal.inv_top]
    exact tendsto_inv_iff.mpr
      (by simpa only [add_top] using (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add htend_vol)
  have hle : ∀ n : ℕ, μ D ≤ (1 + volume (A_n n))⁻¹ := fun n ↦ by
    have hsub : D ⊆ {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A_n n = ∅} :=
      fun Λ hΛ ↦ by
        change affineLatticeOfCoset Λ ∩ A_n n = ∅
        rw [show affineLatticeOfCoset Λ ∩ A_n n =
            (affineLatticeOfCoset Λ ∩ A) ∩ Metric.closedBall 0 (n : ℝ) by
          dsimp only [A_n]; rw [inter_assoc], hΛ, empty_inter]
    have hAn_lt : volume (A_n n) < ⊤ :=
      (measure_mono inter_subset_right).trans_lt (isCompact_closedBall 0 (n : ℝ)).measure_lt_top
    exact ((measure_mono hsub).trans (affineUnimodularMeasure_disjoint_le hd
      (hA.inter measurableSet_closedBall) hAn_lt)).trans_eq (ofReal_inv_one_add_toReal hAn_lt.ne)
  exact le_antisymm (ge_of_tendsto htend_inv (Eventually.of_forall hle)) bot_le

/-- **Cauchy--Schwarz avoidance bound in `ℝ≥0∞` form (`2 ≤ d`):** for `d ≥ 2` and every
measurable set `A ⊆ EuclideanSpace ℝ (Fin d)` (finite or infinite volume),
$$\mu_d(\{\Lambda \in Y_d \mid \Lambda \cap A = \varnothing\}) \le (1 + \mathrm{vol}(A))^{-1}.$$ -/
theorem affineUnimodularMeasure_disjoint_le_inv {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    affineUnimodularMeasure d
        {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅} ≤
      (1 + volume A)⁻¹ := by
  by_cases hA_top : volume A = ⊤
  · rw [affineUnimodularMeasure_disjoint_eq_zero_of_volume_eq_top hd hA hA_top]; exact bot_le
  exact (affineUnimodularMeasure_disjoint_le hd hA (lt_top_iff_ne_top.mpr hA_top)).trans_eq
    (ofReal_inv_one_add_toReal hA_top)

end PaleyZygmundAvoidance

/-! ### 3. Athreya's strict avoidance bound and covolume-`τ` rescaling (`2 ≤ d`) -/

section AthreyaStrictAvoidance

private lemma measureReal_sdiff_add_lt_of_integral_norm_lt {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hA_lt : volume A < ⊤)
    {u : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hint_lt : ∫ z : EuclideanSpace ℝ (Fin d),
      ‖A.indicator (fun _ ↦ (1 : ℝ)) (z - (-u)) - A.indicator (fun _ ↦ (1 : ℝ)) z‖ ∂volume < ε) :
    volume.real (A \ ((· + u) ⁻¹' A)) < ε := by
  let k : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator fun _ ↦ 1
  let S : Set (EuclideanSpace ℝ (Fin d)) := A \ ((· + u) ⁻¹' A)
  have hS_meas : MeasurableSet S := hA.diff (hA.preimage (measurable_add_const u))
  have hS_int : Integrable (S.indicator fun _ ↦ (1 : ℝ)) volume :=
    (integrableOn_const (C := (1 : ℝ)) ((measure_mono Set.sdiff_subset).trans_lt hA_lt).ne
      ).integrable_indicator hS_meas
  have hk_int : Integrable k volume :=
    (integrableOn_const (C := (1 : ℝ)) hA_lt.ne).integrable_indicator hA
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      S.indicator (fun _ ↦ (1 : ℝ)) z ≤ ‖k (z - (-u)) - k z‖ := fun z ↦ by
    by_cases hz : z ∈ S
    · have hzu : z - (-u) ∉ A := by rw [sub_neg_eq_add]; exact hz.2
      rw [indicator_of_mem hz]; dsimp only [k]
      rw [indicator_of_notMem hzu, indicator_of_mem hz.1]; norm_num
    · rw [indicator_of_notMem hz]; exact norm_nonneg _
  rw [← integral_indicator_one hS_meas]
  exact (integral_mono hS_int (((hk_int.comp_sub_right (-u)).sub hk_int).norm) hpt).trans_lt hint_lt

private lemma open_small_col0_nonempty {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {K : ℕ} (hK : 1 ≤ K) :
    {g : SL(d, ℝ) |
      ‖WithLp.toLp 2 (g.1.mulVec (Pi.single (⟨0, by omega⟩ : Fin d) 1))‖ < δ / K}.Nonempty := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let e₀ : Fin d → ℝ := Pi.single i₀ 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let r : ℝ := δ / (2 * K)
  have hr_pos : 0 < r := by positivity
  let g₀ : SL(d, ℝ) := diagonalEscapeFlow d (-Real.log r)
  refine ⟨g₀, ?_⟩
  have hv_eq : ∀ j : Fin d, (g₀.1.mulVec e₀) j = if j = i₀ then r else 0 := fun j ↦ by
    rw [diagonalEscapeFlow_def hd, Matrix.mulVec_diagonal]
    by_cases hj : j = i₀
    · subst hj; simp [e₀, i₀, Real.exp_log hr_pos]
    · simp [e₀, hj]
  have hnorm : ‖WithLp.toLp 2 (g₀.1.mulVec e₀)‖ = r := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ j : Fin d, ‖(WithLp.toLp 2 (g₀.1.mulVec e₀)).ofLp j‖ ^ 2) = r ^ 2 := by
      rw [Finset.sum_eq_single i₀]
      · change ‖(g₀.1.mulVec e₀) i₀‖ ^ 2 = r ^ 2
        rw [hv_eq i₀]; simp [Real.norm_of_nonneg hr_pos.le]
      · intro j _ hj; change ‖(g₀.1.mulVec e₀) j‖ ^ 2 = 0; rw [hv_eq j]; simp [hj]
      · intro h0; exact absurd (Finset.mem_univ i₀) h0
    rw [hsum, Real.sqrt_sq hr_pos.le]
  change ‖WithLp.toLp 2 (g₀.1.mulVec e₀)‖ < δ / K
  rw [hnorm, div_lt_div_iff₀ (by positivity) hK_pos]; linarith [mul_pos hδ hK_pos]

private lemma volume_iInter_preimage_add_smul_pos {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hA_pos : 0 < volume A)
    (hA_lt : volume A < ⊤) {K : ℕ} (hK : 1 ≤ K) {δ : ℝ}
    (hδ_ball : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      ∫ z : EuclideanSpace ℝ (Fin d),
        ‖A.indicator (fun _ ↦ (1 : ℝ)) (z - y) - A.indicator (fun _ ↦ (1 : ℝ)) z‖ ∂volume <
          (volume A).toReal / (2 * K))
    {w : EuclideanSpace ℝ (Fin d)} (hw_norm : ‖w‖ < δ / K) :
    0 < volume (⋂ j : Fin K, (fun v : EuclideanSpace ℝ (Fin d) ↦ v + (j : ℝ) • w) ⁻¹' A) := by
  let a : ℝ := (volume A).toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos hA_pos.ne' hA_lt.ne
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let Aj : Fin K → Set (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ (fun v : EuclideanSpace ℝ (Fin d) ↦ v + (j : ℝ) • w) ⁻¹' A
  let Sx : Set (EuclideanSpace ℝ (Fin d)) := ⋂ j : Fin K, Aj j
  have hSx_meas : MeasurableSet Sx :=
    MeasurableSet.iInter fun j ↦ hA.preimage (measurable_add_const _)
  let j₀ : Fin K := ⟨0, hK⟩
  have hSx_sub : Sx ⊆ A := fun v hv ↦ by simpa [Aj, j₀] using mem_iInter.mp hv j₀
  have hdiff_eq : A \ Sx = ⋃ j : Fin K, (A \ Aj j) := by
    ext v; simp only [Sx, Set.mem_sdiff, mem_iInter, not_forall, mem_iUnion]
    exact ⟨fun ⟨hvA, j, hj⟩ ↦ ⟨j, hvA, hj⟩, fun ⟨j, hvA, hj⟩ ↦ ⟨hvA, j, hj⟩⟩
  have hterm_lt : ∀ j : Fin K, volume.real (A \ Aj j) < a / (2 * K) := fun j ↦ by
    have hnorm_j : ‖-((j : ℝ) • w)‖ < δ := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      calc (j : ℝ) * ‖w‖ ≤ (K : ℝ) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) (norm_nonneg w)
        _ < (K : ℝ) * (δ / K) := mul_lt_mul_of_pos_left hw_norm hK_pos
        _ = δ := by field_simp [hK_pos.ne']
    exact measureReal_sdiff_add_lt_of_integral_norm_lt hA hA_lt
      (hδ_ball (-((j : ℝ) • w)) (by rwa [Metric.mem_ball, dist_zero_right]))
  have hdiff_lt : volume.real (A \ Sx) < a / 2 := by
    have h_le : volume (A \ Sx) ≤ ∑ j : Fin K, volume (A \ Aj j) := by
      rw [hdiff_eq]; exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
    have hfin_j : ∀ j : Fin K, volume (A \ Aj j) ≠ ⊤ := fun j ↦
      ((measure_mono Set.sdiff_subset).trans_lt hA_lt).ne
    have hreal_le : volume.real (A \ Sx) ≤ ∑ j : Fin K, volume.real (A \ Aj j) := by
      have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ ↦ hfin_j j) h_le
      rwa [ENNReal.toReal_sum fun j _ ↦ hfin_j j] at h1
    refine hreal_le.trans_lt ((Finset.sum_lt_sum_of_nonempty ⟨j₀, Finset.mem_univ j₀⟩
      fun j _ ↦ hterm_lt j).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hK_pos.ne']
  have hadd : volume.real Sx + volume.real (A \ Sx) = a := by
    rw [← measureReal_union disjoint_sdiff_self_right (hA.diff hSx_meas)
      ((measure_mono hSx_sub).trans_lt hA_lt).ne
      ((measure_mono Set.sdiff_subset).trans_lt hA_lt).ne,
      Set.union_sdiff_cancel hSx_sub, Measure.real]
  have hSx_real_pos : 0 < volume.real Sx := by linarith
  exact (ENNReal.ofReal_pos.mpr hSx_real_pos).trans_le ENNReal.ofReal_toReal_le

private lemma fiber_pos_of_small_nonzero_lattice_vector {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hA_pos : 0 < volume A)
    (hA_lt : volume A < ⊤) {K : ℕ} (hK : 1 ≤ K) {δ : ℝ}
    (hδ_ball : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      ∫ z : EuclideanSpace ℝ (Fin d),
        ‖A.indicator (fun _ ↦ (1 : ℝ)) (z - y) - A.indicator (fun _ ↦ (1 : ℝ)) z‖ ∂volume <
          (volume A).toReal / (2 * K))
    (g : SL(d, ℝ)) (hd : 2 ≤ d)
    (hgV : ‖WithLp.toLp 2 (g.1.mulVec (Pi.single (⟨0, by omega⟩ : Fin d) 1))‖ < δ / K) :
    0 < affineFiberLIntegral
      ({Λ : AffineUnimodularSpace d | (K : ℕ∞) ≤ (affineLatticeOfCoset Λ ∩ A).encard}.indicator
        fun _ ↦ (1 : ℝ≥0∞))
      (QuotientGroup.mk g) := by
  let H : Set (AffineUnimodularSpace d) :=
    {Λ : AffineUnimodularSpace d | (K : ℕ∞) ≤ (affineLatticeOfCoset Λ ∩ A).encard}
  let F : AffineUnimodularSpace d → ℝ≥0∞ := H.indicator fun _ ↦ 1
  change 0 < affineFiberLIntegral F (QuotientGroup.mk g); rw [affineFiberLIntegral_mk]
  let i₀ : Fin d := ⟨0, by omega⟩
  let e₀ : Fin d → ℝ := Pi.single i₀ 1
  let e₀ℤ : Fin d → ℤ := Pi.single i₀ 1
  let ψ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun u ↦ WithLp.toLp 2 (g.1.mulVec u)
  have hψ_mp : MeasurePreserving ψ volume volume :=
    (PiLp.volume_preserving_toLp (Fin d)).comp (measurePreserving_mulVec_pi g)
  let w : EuclideanSpace ℝ (Fin d) := ψ e₀
  have hw_ne0 : w ≠ 0 := fun h0 ↦ by
    have he₀_cast : e₀ = fun i ↦ (e₀ℤ i : ℝ) := by
      ext i; by_cases hi : i = i₀ <;> simp [e₀, e₀ℤ, hi]
    have hw_eq : WithLp.toLp 2 (g.1.mulVec fun i ↦ (e₀ℤ i : ℝ)) =
        WithLp.toLp 2 (g.1.mulVec fun i ↦ ((0 : Fin d → ℤ) i : ℝ)) := by
      have hzero : WithLp.toLp 2 (g.1.mulVec fun i ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
        ext i; simp [Matrix.mulVec]
      rw [hzero, ← he₀_cast]; exact h0
    have h10 : (1 : ℤ) = 0 := by simpa [e₀ℤ] using congr_fun (sl_mulVec_int_inj g hw_eq) i₀
    omega
  let Sx : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ j : Fin K, (fun v : EuclideanSpace ℝ (Fin d) ↦ v + (j : ℝ) • w) ⁻¹' A
  have hSx_meas : MeasurableSet Sx :=
    MeasurableSet.iInter fun j ↦ hA.preimage (measurable_add_const _)
  have hSx_pos : 0 < volume Sx :=
    volume_iInter_preimage_add_smul_pos hA hA_pos hA_lt hK hδ_ball hgV
  let C₀ : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1
  let intCast : (Fin d → ℤ) → (Fin d → ℝ) := fun z i ↦ (z i : ℝ)
  have hcover : (ψ ⁻¹' Sx) = ⋃ z : Fin d → ℤ, (ψ ⁻¹' Sx) ∩ ((· - intCast z) ⁻¹' C₀) := by
    ext u; simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    refine ⟨fun hu ↦ ⟨fun i ↦ ⌊u i⌋, hu, fun i _ ↦ ?_⟩, fun ⟨_, hu, _⟩ ↦ hu⟩
    exact ⟨sub_nonneg.mpr (Int.floor_le (u i)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (u i))⟩
  have hpre_pos : 0 < volume (ψ ⁻¹' Sx) := by
    rwa [hψ_mp.measure_preimage hSx_meas.nullMeasurableSet]
  have hexists_z : ∃ z : Fin d → ℤ, 0 < volume ((ψ ⁻¹' Sx) ∩ ((· - intCast z) ⁻¹' C₀)) := by
    by_contra! h0
    exact hpre_pos.ne' (hcover ▸ measure_iUnion_null fun z ↦ le_antisymm (h0 z) bot_le)
  obtain ⟨z, hz_pos⟩ := hexists_z
  let Ez : Set (Fin d → ℝ) := (fun y : Fin d → ℝ ↦ y + intCast z) ⁻¹'
    ((ψ ⁻¹' Sx) ∩ ((· - intCast z) ⁻¹' C₀))
  have hEz_sub : Ez ⊆ C₀ := fun y hy ↦ by simpa [add_sub_cancel_right] using hy.2
  have hmeas_piece : MeasurableSet ((ψ ⁻¹' Sx) ∩ ((· - intCast z) ⁻¹' C₀)) :=
    (hSx_meas.preimage hψ_mp.measurable).inter
      ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
        (measurable_sub_const (intCast z)))
  have hEz_meas : MeasurableSet Ez := hmeas_piece.preimage (measurable_add_const (intCast z))
  have hEz_pos : 0 < volume Ez := by
    rwa [(measurePreserving_add_right volume (intCast z)).measure_preimage
      hmeas_piece.nullMeasurableSet]
  have hEz_in_H : ∀ y ∈ Ez, QuotientGroup.mk (⟨g, g.1.mulVec y⟩ : AffineSL d) ∈ H := fun y hy ↦ by
    let pts : Fin K → EuclideanSpace ℝ (Fin d) := fun j ↦ ψ (y + intCast z) + (j : ℝ) • w
    have hpts_inj : Function.Injective pts := fun j₁ j₂ hj ↦ by
      have hsub : ((j₁ : ℝ) - (j₂ : ℝ)) • w = 0 := by
        rw [sub_smul, sub_eq_zero]
        simpa [pts, add_comm] using congrArg (· - ψ (y + intCast z)) hj
      exact (smul_eq_zero.mp hsub).elim
        (fun hc ↦ Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hc)))
        (fun hw0 ↦ absurd hw0 hw_ne0)
    have hpts_sub : Set.range pts ⊆
        affineLatticeOfCoset (QuotientGroup.mk (⟨g, g.1.mulVec y⟩ : AffineSL d)) ∩ A := by
      rintro _ ⟨j, rfl⟩; refine ⟨?_, mem_iInter.mp hy.1 j⟩
      rw [affineLatticeOfCoset_mk, mem_affineLatticeOfElement_iff]
      refine ⟨fun k ↦ z k + (j.1 : ℤ) * e₀ℤ k, ?_⟩; ext i
      have hcast_sum : (fun k : Fin d ↦ ((z k + (j.1 : ℤ) * e₀ℤ k : ℤ) : ℝ)) =
          intCast z + (j : ℝ) • e₀ := by ext k; by_cases hk : k = i₀ <;> simp [intCast, e₀, e₀ℤ, hk]
      change (g.1.mulVec (fun k ↦ ((z k + (j.1 : ℤ) * e₀ℤ k : ℤ) : ℝ))) i + (g.1.mulVec y) i =
        (g.1.mulVec (y + intCast z)) i + (j : ℝ) * (g.1.mulVec e₀) i
      rw [hcast_sum, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    calc (K : ℕ∞) = ENat.card (Fin K) := by simp
      _ = (Set.range pts).encard := hpts_inj.encard_range.symm
      _ ≤ (affineLatticeOfCoset (QuotientGroup.mk (⟨g, g.1.mulVec y⟩ : AffineSL d)) ∩
          A).encard := Set.encard_mono hpts_sub
  calc (0 : ℝ≥0∞) < volume Ez := hEz_pos
    _ = ∫⁻ _ in Ez, (1 : ℝ≥0∞) ∂volume := (setLIntegral_one Ez).symm
    _ = ∫⁻ y in Ez, F (QuotientGroup.mk (⟨g, g.1.mulVec y⟩ : AffineSL d)) ∂volume :=
        setLIntegral_congr_fun hEz_meas fun y hy ↦ by
          simp only [F, indicator_of_mem (hEz_in_H y hy)]
    _ ≤ ∫⁻ y in C₀, F (QuotientGroup.mk (⟨g, g.1.mulVec y⟩ : AffineSL d)) ∂volume :=
        lintegral_mono_set hEz_sub

private lemma open_small_col0_pos_measure_fiber {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hA_pos : 0 < volume A)
    (hA_lt : volume A < ⊤) {K : ℕ} (hK : 1 ≤ K) :
    0 < affineUnimodularMeasure d
      {Λ : AffineUnimodularSpace d | (K : ℕ∞) ≤ (affineLatticeOfCoset Λ ∩ A).encard} := by
  let μ := affineUnimodularMeasure d
  let H : Set (AffineUnimodularSpace d) :=
    {Λ : AffineUnimodularSpace d | (K : ℕ∞) ≤ (affineLatticeOfCoset Λ ∩ A).encard}
  have hH_meas : MeasurableSet H := by
    rw [show H = (fun Λ : AffineUnimodularSpace d ↦
        ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞)) ⁻¹' Set.Ici (K : ℝ≥0∞) by
      ext Λ; simp [H, ENat.natCast_le_toENNReal]]
    exact (measurable_encard_affineLattice_inter hA) measurableSet_Ici
  let a : ℝ := (volume A).toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos hA_pos.ne' hA_lt.ne
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let k : EuclideanSpace ℝ (Fin d) → ℝ := A.indicator fun _ ↦ 1
  have hk_int : Integrable k volume :=
    (integrableOn_const (C := (1 : ℝ)) hA_lt.ne).integrable_indicator hA
  have hcont := hk_int.continuous_integral_norm_translate_sub 0
  have h0_val : (∫ z : EuclideanSpace ℝ (Fin d), ‖k (z - 0) - k (z - 0)‖ ∂volume) = 0 := by simp
  have hnhds : ∀ᶠ c in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
      (∫ z : EuclideanSpace ℝ (Fin d), ‖k (z - c) - k (z - 0)‖ ∂volume) < a / (2 * K) :=
    (hcont.tendsto 0).eventually (gt_mem_nhds (by rw [h0_val]; positivity))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
  let e₀ : Fin d → ℝ := Pi.single ⟨0, by omega⟩ 1
  let V : Set SL(d, ℝ) := {g : SL(d, ℝ) | ‖WithLp.toLp 2 (g.1.mulVec e₀)‖ < δ / K}
  have hV_cont : Continuous fun g : SL(d, ℝ) ↦ ‖WithLp.toLp 2 (g.1.mulVec e₀)‖ := by
    refine continuous_norm.comp ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun i ↦ ?_))
    change Continuous fun g : SL(d, ℝ) ↦ ∑ j : Fin d, g.1 i j * e₀ j
    exact continuous_finsetSum _ fun j _ ↦ ((continuous_apply_apply i j).comp
      (continuous_subtype_val : Continuous fun g : SL(d, ℝ) ↦ g.1)).mul continuous_const
  let U : Set (SL(d, ℝ) ⧸ specialLinearIntSubgroup d) := QuotientGroup.mk '' V
  have hU_pos : 0 < slQuotientProbMeasure d U :=
    (QuotientGroup.isOpenQuotientMap_mk.isOpenMap V (isOpen_lt hV_cont continuous_const)
      ).measure_pos _ ((open_small_col0_nonempty hd hδ_pos hK).image _)
  let F : AffineUnimodularSpace d → ℝ≥0∞ := H.indicator fun _ ↦ 1
  have hF_meas : Measurable F := measurable_const.indicator hH_meas
  have hsupp : U ⊆ Function.support (affineFiberLIntegral F) := by
    rintro x ⟨g, hgV, rfl⟩
    exact (fiber_pos_of_small_nonzero_lattice_vector hA hA_pos hA_lt hK
      (fun y hy ↦ by simpa [k, sub_zero] using hδ_ball y hy) g hd hgV).ne'
  have hlint_pos : 0 < ∫⁻ x, affineFiberLIntegral F x ∂(slQuotientProbMeasure d) :=
    (lintegral_pos_iff_support (measurable_affineFiberLIntegral hF_meas)).mpr
      (hU_pos.trans_le (measure_mono hsupp))
  have hmeas_eq : μ H = ∫⁻ Λ, F Λ ∂μ := by simp [F, lintegral_indicator hH_meas]
  rwa [hmeas_eq, lintegral_affineUnimodularMeasure_eq_lintegral_slQuotient d hF_meas]

/-- **Athreya's strict avoidance theorem (`2 ≤ d`, `0 < vol(A) < ∞`):** for every dimension
`d ≥ 2` and every measurable set `A ⊆ EuclideanSpace ℝ (Fin d)` with `0 < volume A < ⊤`,
$$\mu_d(\{\Lambda \in Y_d \mid \Lambda \cap A = \varnothing\}) <
  \frac{1}{1 + \mathrm{vol}(A)}.$$ -/
theorem athreya_affineUnimodularMeasure_disjoint_lt {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    (hA_pos : 0 < volume A) (hA_lt : volume A < ⊤) :
    affineUnimodularMeasure d
        {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅} <
      ENNReal.ofReal (1 / (1 + (volume A).toReal)) := by
  let μ := affineUnimodularMeasure d
  let D : Set (AffineUnimodularSpace d) :=
    {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅}
  refine lt_of_le_of_ne (affineUnimodularMeasure_disjoint_le hd hA hA_lt) fun heq ↦ ?_
  let a : ℝ := (volume A).toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos hA_pos.ne' hA_lt.ne
  have hD_real : μ.real D = 1 / (1 + a) := by
    rw [Measure.real, heq, ENNReal.toReal_ofReal (by positivity)]
  have hp_real : μ.real Dᶜ = a / (1 + a) := by
    rw [show μ.real D = 1 - μ.real Dᶜ from hitting_measure_compl_eq_one_sub hA] at hD_real
    field_simp [(by linarith : 1 + a ≠ 0)] at hD_real ⊢; linarith
  obtain ⟨hint, hint_eq⟩ := integral_quadratic_hit_identity hd hA hA_lt (1 + a)
  have hint_zero : ∫ Λ, (((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞).toReal -
      (1 + a) * Dᶜ.indicator (fun _ ↦ (1 : ℝ)) Λ) ^ 2 ∂μ = 0 := by
    rw [hint_eq]
    change (a + a ^ 2) - 2 * (1 + a) * a + (1 + a) ^ 2 * μ.real Dᶜ = 0
    rw [hp_real]; field_simp [(by linarith : 1 + a ≠ 0)]; ring
  have hae_sq0 : ∀ᵐ Λ ∂μ, (((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞).toReal -
      (1 + a) * Dᶜ.indicator (fun _ ↦ (1 : ℝ)) Λ) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp
      hint_zero
  obtain ⟨hae_fin, -, -, -, -⟩ := lintegral_encard_toReal_eq_and_integrable hd hA hA_lt
  let K : ℕ := Nat.floor (1 + a) + 1
  have hK_gt : 1 + a < (K : ℝ) := by dsimp only [K]; push_cast; exact Nat.lt_floor_add_one (1 + a)
  have hH_pos := open_small_col0_pos_measure_fiber hd hA hA_pos hA_lt (by omega : 1 ≤ K)
  have hH_null : μ {Λ : AffineUnimodularSpace d |
      (K : ℕ∞) ≤ (affineLatticeOfCoset Λ ∩ A).encard} = 0 := by
    refine measure_mono_null (fun Λ hΛ ↦ ?_) (ae_iff.mp (hae_sq0.and hae_fin))
    rintro ⟨hsq0, hfin⟩
    have hdiff0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hind_le1 : Dᶜ.indicator (fun _ ↦ (1 : ℝ)) Λ ≤ 1 := by by_cases h : Λ ∈ Dᶜ <;> simp [h]
    have hK_le : (K : ℝ) ≤ ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞).toReal := by
      simpa using ENNReal.toReal_mono hfin (ENat.natCast_le_toENNReal.mpr hΛ)
    nlinarith
  exact hH_pos.ne' hH_null

/-- **Athreya's strict avoidance theorem in `ℝ≥0∞` form (`2 ≤ d`, `0 < vol(A) < ∞`):**
$$\mu_d(\{\Lambda \in Y_d \mid \Lambda \cap A = \varnothing\}) < (1 + \mathrm{vol}(A))^{-1}.$$ -/
theorem athreya_affineUnimodularMeasure_disjoint_lt_inv {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    (hA_pos : 0 < volume A) (hA_lt : volume A < ⊤) :
    affineUnimodularMeasure d
        {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅} <
      (1 + volume A)⁻¹ :=
  ofReal_inv_one_add_toReal hA_lt.ne ▸
    athreya_affineUnimodularMeasure_disjoint_lt hd hA hA_pos hA_lt

private lemma smul_inter_eq_empty_iff {d : ℕ} {r : ℝ} (hr : r ≠ 0)
    (L S : Set (EuclideanSpace ℝ (Fin d))) :
    (r • L) ∩ S = ∅ ↔ L ∩ (r⁻¹ • S) = ∅ := by
  have heq : (r • L) ∩ S = (r • ·) '' (L ∩ (r⁻¹ • S)) := by
    ext v; simp only [mem_inter_iff, mem_image]
    exact ⟨fun ⟨hvL, hvS⟩ ↦ ⟨r⁻¹ • v, ⟨(mem_smul_set_iff_inv_smul_mem₀ hr L v).mp hvL,
      Set.smul_mem_smul_set hvS⟩, smul_inv_smul₀ hr v⟩,
      fun ⟨w, ⟨hwL, _, hsS, hws⟩, hv⟩ ↦
        ⟨hv ▸ Set.smul_mem_smul_set hwL, by rwa [← hv, ← hws, smul_inv_smul₀ hr]⟩⟩
  rw [heq, image_eq_empty]

private lemma volume_inv_rpow_smul {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    volume ((τ ^ (1 / (d : ℝ)))⁻¹ • S) = volume S / ENNReal.ofReal τ := by
  let r : ℝ := τ ^ (1 / (d : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hτ _
  have hr_pow : r ^ d = τ := by
    dsimp only [r]
    rw [← Real.rpow_natCast (τ ^ (1 / (d : ℝ))) d, ← Real.rpow_mul hτ.le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hr_pos.le),
    finrank_euclideanSpace_fin, inv_pow, hr_pow, ENNReal.ofReal_inv_of_pos hτ,
    div_eq_mul_inv, mul_comm]

private lemma measurableSet_inv_smul {d : ℕ} {r : ℝ} (hr : r ≠ 0)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    MeasurableSet (r⁻¹ • S) := by
  rw [show r⁻¹ • S = (r • ·) ⁻¹' S by
    ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr)]]
  exact hS.preimage (measurable_const_smul r)

private lemma scale_disjoint_set_eq {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    {Λ : AffineUnimodularSpace d | ((τ ^ (1 / (d : ℝ))) • affineLatticeOfCoset Λ) ∩ S = ∅} =
      {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ ((τ ^ (1 / (d : ℝ)))⁻¹ • S) = ∅} := by
  ext Λ; exact smul_inter_eq_empty_iff (Real.rpow_pos_of_pos hτ _).ne' (affineLatticeOfCoset Λ) S

/-- **Scaled covolume-`τ` Paley--Zygmund avoidance bound (`2 ≤ d`):** for `d ≥ 2`, covolume
`τ > 0`, and measurable `S ⊆ EuclideanSpace ℝ (Fin d)` of finite volume,
$$\mu_d(\{\Lambda \in Y_d \mid (\tau^{1/d}\Lambda) \cap S = \varnothing\}) \le
  \frac{\tau}{\tau + \mathrm{vol}(S)}.$$ -/
theorem affineUnimodularMeasure_scale_disjoint_le {d : ℕ} (hd : 2 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_lt : volume S < ⊤) :
    affineUnimodularMeasure d {Λ : AffineUnimodularSpace d |
        ((τ ^ (1 / (d : ℝ))) • affineLatticeOfCoset Λ) ∩ S = ∅} ≤
      ENNReal.ofReal (τ / (τ + (volume S).toReal)) := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := (τ ^ (1 / (d : ℝ)))⁻¹ • S
  have hA_vol : volume A = volume S / ENNReal.ofReal τ := volume_inv_rpow_smul (by omega) hτ S
  rw [scale_disjoint_set_eq hτ S]
  refine (affineUnimodularMeasure_disjoint_le hd
    (measurableSet_inv_smul (Real.rpow_pos_of_pos hτ _).ne' hS)
    (hA_vol ▸ ENNReal.div_lt_top hS_lt.ne (ENNReal.ofReal_pos.mpr hτ).ne')).trans_eq ?_
  rw [hA_vol, ENNReal.toReal_div, ENNReal.toReal_ofReal hτ.le]; congr 1; field_simp [hτ.ne']

/-- **Scaled Athreya strict avoidance theorem (`2 ≤ d`, `0 < vol(S) < ∞`):** for `d ≥ 2`,
covolume `τ > 0`, and measurable `S ⊆ EuclideanSpace ℝ (Fin d)` with `0 < volume S < ⊤`,
$$\mu_d(\{\Lambda \in Y_d \mid (\tau^{1/d}\Lambda) \cap S = \varnothing\}) <
  \frac{\tau}{\tau + \mathrm{vol}(S)}.$$ -/
theorem athreya_scale_affineUnimodularMeasure_disjoint_lt {d : ℕ} (hd : 2 ≤ d)
    {τ : ℝ} (hτ : 0 < τ) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hS_pos : 0 < volume S) (hS_lt : volume S < ⊤) :
    affineUnimodularMeasure d {Λ : AffineUnimodularSpace d |
        ((τ ^ (1 / (d : ℝ))) • affineLatticeOfCoset Λ) ∩ S = ∅} <
      ENNReal.ofReal (τ / (τ + (volume S).toReal)) := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := (τ ^ (1 / (d : ℝ)))⁻¹ • S
  have hA_vol : volume A = volume S / ENNReal.ofReal τ := volume_inv_rpow_smul (by omega) hτ S
  rw [scale_disjoint_set_eq hτ S]
  refine (athreya_affineUnimodularMeasure_disjoint_lt hd
    (measurableSet_inv_smul (Real.rpow_pos_of_pos hτ _).ne' hS)
    (hA_vol ▸ ENNReal.div_pos hS_pos.ne' ENNReal.ofReal_ne_top)
    (hA_vol ▸ ENNReal.div_lt_top hS_lt.ne (ENNReal.ofReal_pos.mpr hτ).ne')).trans_eq ?_
  rw [hA_vol, ENNReal.toReal_div, ENNReal.toReal_ofReal hτ.le]; congr 1; field_simp [hτ.ne']

/-- **Scaled infinite-measure avoidance vanishing (`2 ≤ d`):** for `d ≥ 2`, covolume `τ > 0`, and
measurable `S ⊆ EuclideanSpace ℝ (Fin d)` with `volume S = ⊤`,
$$\mu_d(\{\Lambda \in Y_d \mid (\tau^{1/d}\Lambda) \cap S = \varnothing\}) = 0.$$ -/
theorem affineUnimodularMeasure_scale_disjoint_eq_zero_of_volume_eq_top {d : ℕ} (hd : 2 ≤ d)
    {τ : ℝ} (hτ : 0 < τ) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hS_top : volume S = ⊤) :
    affineUnimodularMeasure d {Λ : AffineUnimodularSpace d |
        ((τ ^ (1 / (d : ℝ))) • affineLatticeOfCoset Λ) ∩ S = ∅} = 0 := by
  rw [scale_disjoint_set_eq hτ S]
  refine affineUnimodularMeasure_disjoint_eq_zero_of_volume_eq_top hd
    (measurableSet_inv_smul (Real.rpow_pos_of_pos hτ _).ne' hS) ?_
  rw [volume_inv_rpow_smul (by omega) hτ S, hS_top,
    ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]

end AthreyaStrictAvoidance

/-! ### 4. Sharpness witnesses (`d = 1`, `vol(A) = 0`, `vol(A) = ∞`) -/

section SharpnessWitnesses

private lemma sl_one_eq_one (g : SL(1, ℝ)) : g = 1 :=
  Subtype.ext (Matrix.ext fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simpa [Matrix.det_unique] using g.2)

private lemma volume_fin_one_preimage {S : Set ℝ} (hS : MeasurableSet S) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        {v : EuclideanSpace ℝ (Fin 1) | v.ofLp 0 ∈ S} =
      (volume : Measure (Fin 1 → ℝ)) (Set.univ.pi fun _ : Fin 1 ↦ S) := by
  rw [show {v : EuclideanSpace ℝ (Fin 1) | v.ofLp 0 ∈ S} =
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹' (Set.univ.pi fun _ : Fin 1 ↦ S) by
    ext v; simp only [mem_ofPred_eq, mem_preimage, MeasurableEquiv.coe_toLp_symm, Set.mem_pi,
      Set.mem_univ, forall_true_left]
    exact ⟨fun hv i ↦ (Subsingleton.elim i 0).symm ▸ hv, fun h ↦ h 0⟩]
  exact (PiLp.volume_preserving_toLp (Fin 1)).symm.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ hS).nullMeasurableSet

/-- **Explicit $d = 1$ sharpness witness:** in dimension $d = 1$, the set
$A = [0, 1/2) \cup [1, 3/2) \subseteq \mathbb{R}^1$ is measurable of volume $1$ and satisfies
$\mu_1(\{\Lambda \in Y_1 \mid \Lambda \cap A = \varnothing\}) = \frac{1}{2} =
\frac{1}{1 + \mathrm{vol}(A)}$. -/
theorem affineUnimodularMeasure_one_disjoint_Ico_eq_half :
    let A : Set (EuclideanSpace ℝ (Fin 1)) :=
      {v | v.ofLp 0 ∈ Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico (1 : ℝ) (3 / 2)}
    MeasurableSet A ∧ volume A = 1 ∧
      affineUnimodularMeasure 1
        {Λ : AffineUnimodularSpace 1 | affineLatticeOfCoset Λ ∩ A = ∅} = 1 / 2 := by
  intro A
  have hS_meas : MeasurableSet (Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico (1 : ℝ) (3 / 2)) :=
    measurableSet_Ico.union measurableSet_Ico
  have hA_meas : MeasurableSet A :=
    hS_meas.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  have hA_vol : volume A = 1 := by
    rw [volume_fin_one_preimage hS_meas, show (Set.univ.pi fun _ : Fin 1 ↦
        Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico (1 : ℝ) (3 / 2)) =
        (Set.univ.pi fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) (1 / 2)) ∪
        (Set.univ.pi fun _ : Fin 1 ↦ Set.Ico (1 : ℝ) (3 / 2)) by
      ext u; simp only [Set.mem_pi, Set.mem_univ, forall_true_left, mem_union]
      exact ⟨fun h ↦ (h 0).elim (fun h1 ↦ Or.inl fun i ↦ (Subsingleton.elim i 0).symm ▸ h1)
          (fun h2 ↦ Or.inr fun i ↦ (Subsingleton.elim i 0).symm ▸ h2),
        fun h i ↦ h.elim (fun h1 ↦ Or.inl (h1 i)) (fun h2 ↦ Or.inr (h2 i))⟩,
      measure_union (Set.disjoint_left.mpr fun u h1 h2 ↦ by
        linarith [(h1 0 trivial).2, (h2 0 trivial).1])
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico),
      Real.volume_pi_Ico, Real.volume_pi_Ico]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
    norm_num; rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  let D : Set (AffineUnimodularSpace 1) :=
    {Λ : AffineUnimodularSpace 1 | affineLatticeOfCoset Λ ∩ A = ∅}
  have hD_meas : MeasurableSet D := measurableSet_disjoint_affineLattice hA_meas
  refine ⟨hA_meas, hA_vol, ?_⟩
  rw [show affineUnimodularMeasure 1 D =
      ∫⁻ Λ, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) Λ ∂(affineUnimodularMeasure 1) by
        rw [lintegral_indicator hD_meas, setLIntegral_one],
    lintegral_affineUnimodularMeasure_disintegrate 1 (measurable_const.indicator hD_meas)]
  have hinner : ∀ g : SL(1, ℝ),
      (∫⁻ y in Set.univ.pi (fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) 1),
          D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (QuotientGroup.mk ⟨g, g.1.mulVec y⟩) ∂volume) =
        1 / 2 := fun g ↦ by
    have hg1 : g = 1 := sl_one_eq_one g; subst hg1
    let Hhalf : Set (Fin 1 → ℝ) := Set.univ.pi fun _ : Fin 1 ↦ Set.Ico (1 / 2 : ℝ) 1
    have h_iff : ∀ y ∈ Set.univ.pi (fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) 1),
        QuotientGroup.mk (⟨1, (1 : SL(1, ℝ)).1.mulVec y⟩ : AffineSL 1) ∈ D ↔ y ∈ Hhalf := by
      intro y hy
      have hy0 := mem_Ico.mp (hy 0 trivial)
      simp only [D, Hhalf, mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, mem_Ico]
      refine ⟨fun hdisj i ↦ ?_,
        fun hyhalf ↦ Set.eq_empty_of_forall_notMem fun v ⟨hv_lat, hv_A⟩ ↦ ?_⟩
      · rw [Subsingleton.elim i 0]; refine ⟨?_, hy0.2⟩
        by_contra hlt; push Not at hlt
        have hmem_lat : WithLp.toLp 2 y ∈ affineLatticeOfCoset
            (QuotientGroup.mk (⟨1, (1 : SL(1, ℝ)).1.mulVec y⟩ : AffineSL 1)) := by
          rw [affineLatticeOfCoset_mk, mem_affineLatticeOfElement_iff]
          exact ⟨0, by ext k; simp [affineSL_smul_apply]⟩
        exact (Set.not_nonempty_iff_eq_empty.mpr hdisj)
          ⟨WithLp.toLp 2 y, hmem_lat, Or.inl ⟨hy0.1, hlt⟩⟩
      · rw [affineLatticeOfCoset_mk, mem_affineLatticeOfElement_iff] at hv_lat
        obtain ⟨z, rfl⟩ := hv_lat
        change _ ∈ Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico (1 : ℝ) (3 / 2) at hv_A
        rw [show ((⟨1, (1 : SL(1, ℝ)).1.mulVec y⟩ : AffineSL 1) •
            WithLp.toLp 2 (fun i ↦ (z i : ℝ))).ofLp 0 = (z 0 : ℝ) + y 0 by
          simp [affineSL_smul_apply]] at hv_A
        rcases hv_A with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have h_gt : (-1 : ℤ) < z 0 :=
            Int.cast_lt.mp (by exact_mod_cast (by linarith : (-1 : ℝ) < z 0))
          have h_lt : z 0 < (1 : ℤ) :=
            Int.cast_lt.mp (by exact_mod_cast (by linarith : (z 0 : ℝ) < 1))
          rw [show z 0 = 0 by omega, Int.cast_zero, zero_add] at h1; linarith [(hyhalf 0).1]
        · have h_gt : (0 : ℤ) < z 0 :=
            Int.cast_lt.mp (by exact_mod_cast (by linarith : (0 : ℝ) < z 0))
          have h_lt : z 0 < (2 : ℤ) :=
            Int.cast_lt.mp (by exact_mod_cast (by linarith : (z 0 : ℝ) < 2))
          rw [show z 0 = 1 by omega, Int.cast_one] at h1; linarith [(hyhalf 0).1]
    have hcongr : ∫⁻ y in Set.univ.pi (fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) 1),
          D.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (QuotientGroup.mk (⟨1, (1 : SL(1, ℝ)).1.mulVec y⟩ : AffineSL 1)) ∂volume =
        ∫⁻ y in Set.univ.pi (fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) 1),
          Hhalf.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume :=
      setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) fun y hy ↦ by
        by_cases h : y ∈ Hhalf
        · rw [indicator_of_mem ((h_iff y hy).mpr h), indicator_of_mem h]
        · rw [indicator_of_notMem (fun hmem ↦ h ((h_iff y hy).mp hmem)), indicator_of_notMem h]
    have hinter : Hhalf ∩ (Set.univ.pi fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) 1) = Hhalf :=
      Set.inter_eq_left.mpr fun y hy i _ ↦ Set.Ico_subset_Ico_left (by norm_num) (hy i trivial)
    rw [hcongr, lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico),
      Measure.restrict_restrict (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico),
      setLIntegral_one, hinter, Real.volume_pi_Ico]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
  rw [setLIntegral_congr_fun (measurableSet_slFundDomain 1) fun g _ ↦ hinner g,
    setLIntegral_const, mul_comm, mul_assoc,
    ENNReal.mul_inv_cancel (slFundDomain_measure_pos 1).ne'
      (slFundDomain_measure_lt_top 1).ne, mul_one]

/-- **Dimension sharpness ($d = 1$):** Athreya's strict inequality `< 1 / (1 + vol(A))` fails in
dimension $d = 1$. -/
theorem not_athreya_dim_one :
    ¬ ∀ A : Set (EuclideanSpace ℝ (Fin 1)), MeasurableSet A → 0 < volume A → volume A < ⊤ →
      affineUnimodularMeasure 1 {Λ : AffineUnimodularSpace 1 | affineLatticeOfCoset Λ ∩ A = ∅} <
        ENNReal.ofReal (1 / (1 + (volume A).toReal)) := by
  intro hall
  obtain ⟨hA_meas, hA_vol, hD_half⟩ := affineUnimodularMeasure_one_disjoint_Ico_eq_half
  have hlt := hall _ hA_meas (hA_vol ▸ zero_lt_one) (hA_vol ▸ ENNReal.one_lt_top)
  rw [hA_vol, ENNReal.toReal_one, hD_half, show (1 : ℝ) / (1 + 1) = (2 : ℝ)⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div] at hlt
  exact lt_irrefl _ hlt

/-- **Dimension sharpness for Rogers' second moment ($d = 1$):** in dimension $d = 1$,
Rogers' identity fails on the unit interval $[0, 1)$, where every affine lattice $\mathbb{Z} + y$
meets $[0, 1)$ in a single point, giving second moment $1 \ne 1 + 1^2 = 2$. -/
theorem not_lintegral_encard_affineLattice_inter_sq_one :
    ¬ ∀ A : Set (EuclideanSpace ℝ (Fin 1)), MeasurableSet A →
      ∫⁻ Λ : AffineUnimodularSpace 1,
          ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞) ^ 2 ∂(affineUnimodularMeasure 1) =
        volume A + volume A ^ 2 := by
  intro hall
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {v | v.ofLp 0 ∈ Set.Ico (0 : ℝ) 1}
  have hA_meas : MeasurableSet A :=
    measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  have hA_vol : volume A = 1 := by
    rw [volume_fin_one_preimage measurableSet_Ico, Real.volume_pi_Ico]; simp
  have hcount : ∀ Λ : AffineUnimodularSpace 1, (affineLatticeOfCoset Λ ∩ A).encard = 1 := by
    intro Λ; induction Λ using QuotientGroup.induction_on with | H p =>
    have hp_lin : p.lin = 1 := sl_one_eq_one p.lin
    rw [affineLatticeOfCoset_mk]
    let z₀ : Fin 1 → ℤ := fun _ ↦ -⌊p.trans 0⌋
    have hunique : affineLatticeOfElement p ∩ A = {p • WithLp.toLp 2 fun i ↦ (z₀ i : ℝ)} := by
      ext v; simp only [mem_inter_iff, mem_affineLatticeOfElement_iff, mem_singleton_iff]
      refine ⟨fun ⟨⟨z, hz⟩, hvA⟩ ↦ ?_, fun hv ↦ ⟨⟨z₀, hv.symm⟩, ?_⟩⟩
      · subst hz
        have hz0 : z 0 = z₀ 0 := (add_int_mem_Ico_iff (p.trans 0) (z 0)).mp
          (by simpa [A, affineSL_smul_apply, hp_lin, add_comm] using hvA)
        congr 2; ext i; rw [Subsingleton.elim i 0, hz0]
      · subst hv
        simpa [A, affineSL_smul_apply, hp_lin, add_comm] using
          (add_int_mem_Ico_iff (p.trans 0) (z₀ 0)).mpr rfl
    rw [hunique, Set.encard_singleton]
  have heq := hall A hA_meas; simp_rw [hcount] at heq
  rw [ENat.toENNReal_one, one_pow, lintegral_one, measure_univ, hA_vol, one_pow] at heq
  norm_num at heq

/-- For every dimension `d : ℕ`, the empty set `∅` is missed by every affine unimodular
lattice with probability `1`. -/
theorem affineUnimodularMeasure_disjoint_empty (d : ℕ) :
    affineUnimodularMeasure d
      {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ ∅ = ∅} = 1 := by
  simp only [inter_empty, Set.ofPred_true, measure_univ]

/-- **Positive-volume sharpness (`vol(A) = 0`):** Athreya's strict inequality
`< (1 + vol(A))⁻¹` fails when `volume A = 0` is dropped, as witnessed by `A = ∅`. -/
theorem not_athreya_volume_zero (d : ℕ) :
    ¬ ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → volume A < ⊤ →
      affineUnimodularMeasure d
          {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅} <
        (1 + volume A)⁻¹ := by
  intro hall
  have hlt := hall ∅ MeasurableSet.empty (by simp)
  rw [affineUnimodularMeasure_disjoint_empty d, measure_empty, add_zero, inv_one] at hlt
  exact lt_irrefl _ hlt

/-- For every dimension `d : ℕ`, `Set.univ` intersects every affine unimodular lattice, so
the avoidance locus has probability `0`. -/
theorem affineUnimodularMeasure_disjoint_univ (d : ℕ) :
    affineUnimodularMeasure d
      {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ Set.univ = ∅} = 0 := by
  rw [show {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ Set.univ = ∅} = ∅ from
    Set.eq_empty_of_forall_notMem fun Λ hΛ ↦ by
      induction Λ using QuotientGroup.induction_on with | H p =>
      exact (Set.not_nonempty_iff_eq_empty.mpr hΛ) ⟨p • 0,
        by rw [affineLatticeOfCoset_mk, mem_affineLatticeOfElement_iff]
           exact ⟨0, by congr 1; ext i; simp⟩, mem_univ _⟩, measure_empty]

/-- **Finite-volume sharpness (`vol(A) = ∞`):** in every dimension `d ≥ 1` (in particular for
every `d ≥ 2`), Athreya's strict inequality `< (1 + vol(A))⁻¹` fails when `volume A < ⊤` is
dropped, as witnessed by `A = Set.univ`. -/
theorem not_athreya_volume_top {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → 0 < volume A →
      affineUnimodularMeasure d
          {Λ : AffineUnimodularSpace d | affineLatticeOfCoset Λ ∩ A = ∅} <
        (1 + volume A)⁻¹ := by
  intro hall
  have huniv_top : (volume : Measure (EuclideanSpace ℝ (Fin d))) Set.univ = ⊤ := by
    have hpi : (volume : Measure (Fin d → ℝ)) Set.univ = ⊤ := top_unique <| by
      have htend : Tendsto (fun n : ℕ ↦
          (volume : Measure (Fin d → ℝ)) (Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) (n : ℝ)))
          atTop (𝓝 ⊤) := by
        simp_rw [show ∀ n : ℕ,
            (volume : Measure (Fin d → ℝ)) (Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) (n : ℝ)) =
              ENNReal.ofReal ((n : ℝ) ^ d) from fun n ↦ by
          rw [Real.volume_pi_Ico]; simp [ENNReal.ofReal_pow (Nat.cast_nonneg n)]]
        exact ENNReal.tendsto_ofReal_nhds_top.mpr
          ((tendsto_pow_atTop (by omega : d ≠ 0)).comp tendsto_natCast_atTop_atTop)
      exact le_of_tendsto' htend fun _ ↦ measure_mono (Set.subset_univ _)
    rw [← hpi]
    simpa [Set.preimage_univ] using ((PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      MeasurableSet.univ.nullMeasurableSet).symm
  have hlt := hall Set.univ MeasurableSet.univ (huniv_top ▸ ENNReal.zero_lt_top)
  rw [affineUnimodularMeasure_disjoint_univ d, huniv_top, add_top, ENNReal.inv_top] at hlt
  exact lt_irrefl _ hlt

end SharpnessWitnesses

end PaperLib.Dynamics

end
