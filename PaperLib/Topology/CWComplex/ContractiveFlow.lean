module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Open Cones, Half-Spaces, and Contractive Flows on Stratified Links

This module develops open cones, half-space and positive-orthant homeomorphisms, links of strata
in normed spaces, and contractive `(0, ∞)`-flows:

1. **Open cones, half-spaces, and positive orthants**: `openConeRel`, `openConeSetoid`,
   `OpenCone`, `OpenCone.mk`, `OpenCone.isApex`, `OpenCone.congr`,
   `openConeClosedBallHomeomorphHalfSpace : OpenCone (closedBall 0 1) ≃ₜ ℝⁿ × ℝ≥0`,
   `quadrantHomeomorphHalfPlane`, `euclideanProdHomeomorph`, `halfSpaceProdHomeomorph`,
   `posRealHomeomorphReal`, `posOrthantHomeomorphEuclidean`, `posOrthantHomeomorphOpenBall`,
   and `posOrthantProdHomeomorph`.
2. **Links of strata and contractive `(0, ∞)`-flows**: `cellLink`, `IsContractiveFlow`,
   `contractiveHitTime`, `isContractiveFlow_smul`, `not_isContractiveFlow_const`,
   `contractiveProductHomeomorph`, `contractiveConeHomeomorph`, `linkStratifiedHomeomorph`,
   `linkStratifiedConeHomeomorph`, `unique_of_homeomorph_prod_Ioi`,
   `linkCellHomeomorphPosOrthant_of_dim_one`, and `linkCellHomeomorphPosOrthant`.

## Main declarations

- `Topology.openConeRel`, `Topology.openConeSetoid`, `Topology.OpenCone`, `Topology.OpenCone.mk`,
  `Topology.OpenCone.isApex`, `Topology.OpenCone.congr`
- `Topology.openConeClosedBallHomeomorphHalfSpace`, `Topology.quadrantHomeomorphHalfPlane`,
  `Topology.euclideanProdHomeomorph`, `Topology.halfSpaceProdHomeomorph`,
  `Topology.posRealHomeomorphReal`, `Topology.posOrthantHomeomorphEuclidean`,
  `Topology.posOrthantHomeomorphOpenBall`, `Topology.posOrthantProdHomeomorph`
- `Topology.cellLink`, `Topology.IsContractiveFlow`, `Topology.contractiveHitTime`,
  `Topology.isContractiveFlow_smul`, `Topology.not_isContractiveFlow_const`
- `Topology.contractiveProductHomeomorph`, `Topology.contractiveConeHomeomorph`,
  `Topology.linkStratifiedHomeomorph`, `Topology.linkStratifiedConeHomeomorph`,
  `Topology.unique_of_homeomorph_prod_Ioi`, `Topology.linkCellHomeomorphPosOrthant_of_dim_one`,
  `Topology.linkCellHomeomorphPosOrthant`
-/

public section

noncomputable section

open Function Metric Set
open scoped NNReal

namespace Topology

/-! ### 1. Open Cones, Half-Spaces, and Positive Orthants -/

section OpenConesAndHalfSpaces

/-- Equivalence relation on `A × ℝ≥0` collapsing `A × {0}` to a single cone point. -/
@[expose] def openConeRel (A : Type*) (p q : A × ℝ≥0) : Prop :=
  p = q ∨ (p.2 = 0 ∧ q.2 = 0)

/-- Definitional characterization of `Topology.openConeRel`. -/
theorem openConeRel_def (A : Type*) (p q : A × ℝ≥0) :
    openConeRel A p q = (p = q ∨ (p.2 = 0 ∧ q.2 = 0)) := by rfl

/-- The setoid on `A × ℝ≥0` defining the open cone `OpenCone A`. -/
@[expose] def openConeSetoid (A : Type*) : Setoid (A × ℝ≥0) where
  r := openConeRel A
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by rintro p q (rfl | ⟨h1, h2⟩); exacts [Or.inl rfl, Or.inr ⟨h2, h1⟩]
      trans := by
        rintro p q r (rfl | ⟨h1, h2⟩) hqr
        · exact hqr
        · rcases hqr with rfl | ⟨_, h3⟩; exacts [Or.inr ⟨h1, h2⟩, Or.inr ⟨h1, h3⟩] }

/-- The open cone `(A × ℝ≥0) / (A × {0})` over a topological space `A`. -/
abbrev OpenCone (A : Type*) : Type _ := Quotient (openConeSetoid A)

namespace OpenCone

/-- Canonical quotient projection `A × ℝ≥0 → OpenCone A`. -/
def mk {A : Type*} (a : A) (t : ℝ≥0) : OpenCone A :=
  Quotient.mk (openConeSetoid A) (a, t)

/-- Definitional characterization of `Topology.OpenCone.mk`. -/
theorem mk_def {A : Type*} (a : A) (t : ℝ≥0) :
    mk a t = Quotient.mk (openConeSetoid A) (a, t) := by rfl

@[simp, grind =]
theorem mk_eq_mk_iff {A : Type*} {a b : A} {s t : ℝ≥0} :
    mk a s = mk b t ↔ (a = b ∧ s = t) ∨ (s = 0 ∧ t = 0) := by
  change Quotient.mk (openConeSetoid A) (a, s) = Quotient.mk (openConeSetoid A) (b, t) ↔ _
  rw [Quotient.eq]
  exact or_congr (Iff.of_eq (Prod.mk.injEq a s b t)) Iff.rfl

/-- All points of the base `A × {0}` map to the same apex in `OpenCone A`. -/
theorem mk_zero_eq {A : Type*} (a b : A) : mk a 0 = mk b 0 :=
  mk_eq_mk_iff.mpr (Or.inr ⟨rfl, rfl⟩)

/-- Predicate identifying the cone apex `A × {0}` inside `OpenCone A`. -/
def isApex {A : Type*} (x : OpenCone A) : Prop := ∃ a : A, x = mk a 0

/-- Definitional characterization of `Topology.OpenCone.isApex`. -/
theorem isApex_def {A : Type*} (x : OpenCone A) :
    isApex x = (∃ a : A, x = mk a 0) := by rfl

@[simp, grind =]
theorem isApex_mk_iff {A : Type*} (a : A) (t : ℝ≥0) : isApex (mk a t) ↔ t = 0 :=
  ⟨fun ⟨_, hb⟩ ↦ (mk_eq_mk_iff.mp hb).elim (·.2) (·.1), fun h ↦ ⟨a, h ▸ rfl⟩⟩

/-- Continuity of the canonical quotient projection `A × ℝ≥0 → OpenCone A`. -/
theorem continuous_mk {A : Type*} [TopologicalSpace A] :
    Continuous (fun p : A × ℝ≥0 ↦ mk p.1 p.2) :=
  continuous_quot_mk

/-- Functorial homeomorphism on open cones induced by a homeomorphism `e : A ≃ₜ B`. -/
def congr {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    OpenCone A ≃ₜ OpenCone B where
  toFun := Quotient.lift (fun p ↦ mk (e p.1) p.2) fun _ _ h ↦ by
    rcases h with rfl | ⟨h1, h2⟩; exacts [rfl, mk_eq_mk_iff.mpr (Or.inr ⟨h1, h2⟩)]
  invFun := Quotient.lift (fun p ↦ mk (e.symm p.1) p.2) fun _ _ h ↦ by
    rcases h with rfl | ⟨h1, h2⟩; exacts [rfl, mk_eq_mk_iff.mpr (Or.inr ⟨h1, h2⟩)]
  left_inv q := by induction q using Quotient.inductionOn with | h p => exact by simp [mk]
  right_inv q := by induction q using Quotient.inductionOn with | h p => exact by simp [mk]
  continuous_toFun := (continuous_mk.comp (e.continuous.prodMap continuous_id)).quotient_lift _
  continuous_invFun :=
    (continuous_mk.comp (e.symm.continuous.prodMap continuous_id)).quotient_lift _

@[simp, grind =]
theorem congr_mk {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B)
    (a : A) (t : ℝ≥0) : congr e (mk a t) = mk (e a) t := by rfl

@[simp, grind =]
theorem congr_refl {A : Type*} [TopologicalSpace A] (x : OpenCone A) :
    congr (Homeomorph.refl A) x = x := by
  induction x using Quotient.inductionOn with | h p => rfl

@[simp, grind =]
theorem congr_trans {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (e₁ : A ≃ₜ B) (e₂ : B ≃ₜ C) (x : OpenCone A) :
    congr (e₁.trans e₂) x = congr e₂ (congr e₁ x) := by
  induction x using Quotient.inductionOn with | h p => rfl

@[simp, grind =]
theorem isApex_congr_iff {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B)
    (x : OpenCone A) : isApex (congr e x) ↔ isApex x := by
  induction x using Quotient.inductionOn with
  | h p => exact (isApex_mk_iff (e p.1) p.2).trans (isApex_mk_iff p.1 p.2).symm

end OpenCone

private def ballConeRaw (n : ℕ) (p : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ≥0) :
    EuclideanSpace ℝ (Fin n) × ℝ≥0 :=
  ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin n)),
    Real.toNNReal ((p.2 : ℝ) * Real.sqrt (1 - ‖(p.1 : EuclideanSpace ℝ (Fin n))‖ ^ 2)))

private lemma norm_inv_sqrt_smul_le_one {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} {s : ℝ≥0}
    (hr : Real.sqrt (‖y‖ ^ 2 + (s : ℝ) ^ 2) ≠ 0) :
    (Real.sqrt (‖y‖ ^ 2 + (s : ℝ) ^ 2))⁻¹ • y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  set r := Real.sqrt (‖y‖ ^ 2 + (s : ℝ) ^ 2)
  have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hrpos.le), inv_mul_le_iff₀ hrpos, mul_one]
  have hsq : ‖y‖ ^ 2 ≤ r ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg (s : ℝ)]
  nlinarith [norm_nonneg y, hrpos]

private def halfSpaceToBallCone (n : ℕ) (q : EuclideanSpace ℝ (Fin n) × ℝ≥0) :
    OpenCone (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  classical
  let r : ℝ := Real.sqrt (‖q.1‖ ^ 2 + (q.2 : ℝ) ^ 2)
  exact if hr : r = 0 then OpenCone.mk ⟨0, mem_closedBall_self zero_le_one⟩ 0
  else OpenCone.mk ⟨r⁻¹ • q.1, norm_inv_sqrt_smul_le_one hr⟩ (Real.toNNReal r)

private lemma ballConeRaw_equiv (n : ℕ) :
    ∀ p q : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ≥0,
      openConeRel _ p q → ballConeRaw n p = ballConeRaw n q := by
  rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ (h | ⟨h1, h2⟩)
  · rw [h]
  · dsimp only at h1 h2; ext <;> simp [ballConeRaw, h1, h2]

private lemma continuous_halfSpaceToBallCone (n : ℕ) : Continuous (halfSpaceToBallCone n) := by
  rw [continuous_iff_continuousAt]; intro q
  let r : EuclideanSpace ℝ (Fin n) × ℝ≥0 → ℝ := fun p ↦ Real.sqrt (‖p.1‖ ^ 2 + (p.2 : ℝ) ^ 2)
  have hr_cont : Continuous r := Real.continuous_sqrt.comp
    ((continuous_fst.norm.pow 2).add ((NNReal.continuous_coe.comp continuous_snd).pow 2))
  by_cases hq : r q = 0
  · rw [ContinuousAt, _root_.tendsto_nhds]; intro U hU hqU
    have hq_apex : halfSpaceToBallCone n q =
        OpenCone.mk ⟨0, mem_closedBall_self zero_le_one⟩ 0 := by simp [halfSpaceToBallCone, r, hq]
    rw [hq_apex] at hqU
    have hcomp : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    obtain ⟨W₁, V, -, hV_open, hW₁_sub, h0V, hsub⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_singleton (x := (0 : ℝ≥0))) (hU.preimage OpenCone.continuous_mk)
      (fun ⟨x, t⟩ ⟨_, ht⟩ ↦ by
        have ht0 : t = 0 := mem_singleton_iff.mp ht
        change OpenCone.mk x t ∈ U; rw [ht0, OpenCone.mk_zero_eq]; exact hqU)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V rfl)
    refine Filter.mem_of_superset ((isOpen_lt hr_cont continuous_const).mem_nhds
      (by simpa [hq] using hε)) fun p hp ↦ ?_
    by_cases hrp : r p = 0
    · simpa [halfSpaceToBallCone, r, hrp] using hqU
    · have hrp_mem : Real.toNNReal (r p) ∈ V := hball <| by
        rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
          Real.coe_toNNReal _ (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hp
      simpa [halfSpaceToBallCone, r, hrp] using
        hsub (mk_mem_prod (hW₁_sub (mem_univ
          (⟨(r p)⁻¹ • p.1, norm_inv_sqrt_smul_le_one hrp⟩ :
            closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) hrp_mem)
  · refine (continuousOn_iff_continuous_domRestrict.mpr <|
      (OpenCone.continuous_mk.comp ((Continuous.subtype_mk
        (((hr_cont.comp continuous_subtype_val).inv₀ fun p ↦ p.2).smul
          (continuous_fst.comp continuous_subtype_val)) fun p ↦
            norm_inv_sqrt_smul_le_one p.2).prodMk
        (continuous_real_toNNReal.comp (hr_cont.comp continuous_subtype_val)))).congr fun p ↦ by
          simp [halfSpaceToBallCone,
            show Real.sqrt (‖p.1.1‖ ^ 2 + (p.1.2 : ℝ) ^ 2) ≠ 0 from p.2, r]).continuousAt
      ((isOpen_ne.preimage hr_cont).mem_nhds hq)

/-- **Cone over a closed ball is a half-space**: `OpenCone Dⁿ ≃ₜ ℝⁿ × ℝ≥0`, mapping the apex
and open cone over `Sⁿ⁻¹` precisely onto `ℝⁿ × {0}`. -/
def openConeClosedBallHomeomorphHalfSpace (n : ℕ) :
    OpenCone (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ
      EuclideanSpace ℝ (Fin n) × ℝ≥0 where
  toFun := Quotient.lift (ballConeRaw n) (ballConeRaw_equiv n)
  invFun := halfSpaceToBallCone n
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h p =>
      rcases p with ⟨x, t⟩
      have hx1 : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      have h1mx : 0 ≤ 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by nlinarith [norm_nonneg x.1]
      have hprod : 0 ≤ (t : ℝ) * Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) :=
        mul_nonneg t.coe_nonneg (Real.sqrt_nonneg _)
      have hr : Real.sqrt (‖(ballConeRaw n (x, t)).1‖ ^ 2 +
          ((ballConeRaw n (x, t)).2 : ℝ) ^ 2) = (t : ℝ) := by
        dsimp only [ballConeRaw]
        rw [Real.coe_toNNReal _ hprod, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.coe_nonneg,
          mul_pow, mul_pow, Real.sq_sqrt h1mx,
          show (t : ℝ) ^ 2 * ‖x.1‖ ^ 2 + (t : ℝ) ^ 2 * (1 - ‖x.1‖ ^ 2) = (t : ℝ) ^ 2 by ring,
          Real.sqrt_sq t.coe_nonneg]
      change halfSpaceToBallCone n (ballConeRaw n (x, t)) = OpenCone.mk x t
      dsimp only [halfSpaceToBallCone]
      split_ifs with ht
      · rw [hr] at ht; exact OpenCone.mk_eq_mk_iff.mpr (Or.inr ⟨rfl, NNReal.eq ht⟩)
      · have htn : (t : ℝ) ≠ 0 := hr ▸ ht
        refine OpenCone.mk_eq_mk_iff.mpr (Or.inl ⟨Subtype.ext ?_, ?_⟩)
        · dsimp only; rw [hr]; change (t : ℝ)⁻¹ • (t : ℝ) • x.1 = x.1
          rw [smul_smul, inv_mul_cancel₀ htn, one_smul]
        · exact NNReal.eq (by rw [hr, Real.coe_toNNReal _ t.coe_nonneg])
  right_inv q := by
    rcases q with ⟨y, s⟩
    set r : ℝ := Real.sqrt (‖y‖ ^ 2 + (s : ℝ) ^ 2)
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = ‖y‖ ^ 2 + (s : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
    simp only [halfSpaceToBallCone]
    split_ifs with hr0
    · have h0 : ‖y‖ ^ 2 + (s : ℝ) ^ 2 = 0 := by rw [← hr_sq, show r = 0 from hr0]; ring
      have hy0 : y = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg y, sq_nonneg (s : ℝ)])
      have hs0 : (s : ℝ) = 0 := by nlinarith [norm_nonneg y, sq_nonneg (s : ℝ)]
      change ballConeRaw n _ = (y, s); ext <;> simp [ballConeRaw, hy0, hs0]
    · have hnorm : ‖r⁻¹ • y‖ = r⁻¹ * ‖y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr_nn)]
      have hsub : 1 - (r⁻¹ * ‖y‖) ^ 2 = ((s : ℝ) / r) ^ 2 := by
        rw [mul_pow, inv_pow, div_pow, ← div_eq_inv_mul, one_sub_div (pow_ne_zero 2 hr0)]
        congr 1; linarith [hr_sq]
      change ballConeRaw n (⟨r⁻¹ • y, _⟩, Real.toNNReal r) = (y, s)
      refine Prod.ext ?_ (NNReal.eq ?_)
      · dsimp only [ballConeRaw]
        rw [Real.coe_toNNReal r hr_nn, smul_smul, mul_inv_cancel₀ hr0, one_smul]
      · dsimp only [ballConeRaw]
        rw [Real.coe_toNNReal _ (mul_nonneg (Real.toNNReal r).coe_nonneg (Real.sqrt_nonneg _)),
          Real.coe_toNNReal r hr_nn, hnorm, hsub, Real.sqrt_sq (div_nonneg s.coe_nonneg hr_nn),
          mul_div_cancel₀ _ hr0]
  continuous_toFun := Continuous.quotient_lift
    (Continuous.prodMk ((NNReal.continuous_coe.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst))
      (continuous_real_toNNReal.comp ((NNReal.continuous_coe.comp continuous_snd).mul
        (Real.continuous_sqrt.comp (continuous_const.sub
          (((continuous_subtype_val.comp continuous_fst).norm).pow 2)))))) _
  continuous_invFun := continuous_halfSpaceToBallCone n

@[simp, grind =]
theorem openConeClosedBallHomeomorphHalfSpace_mk (n : ℕ)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (t : ℝ≥0) :
    openConeClosedBallHomeomorphHalfSpace n (OpenCone.mk x t) =
      ((t : ℝ) • (x : EuclideanSpace ℝ (Fin n)),
        Real.toNNReal ((t : ℝ) * Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2))) := by
  change Quotient.lift (ballConeRaw n) (ballConeRaw_equiv n)
    (Quotient.mk (openConeSetoid _) (x, t)) = _
  erw [Quotient.lift_mk]; rfl

/-- The half-space boundary `{s = 0}` under `openConeClosedBallHomeomorphHalfSpace` consists
precisely of the cone apex together with the open cone over `sphere 0 1`. -/
theorem openConeClosedBallHomeomorphHalfSpace_snd_eq_zero_iff (n : ℕ)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (t : ℝ≥0) :
    (openConeClosedBallHomeomorphHalfSpace n (OpenCone.mk x t)).2 = 0 ↔
      t = 0 ∨ (x : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1 := by
  have hx1 : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
  have h1mx : 0 ≤ 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by nlinarith [norm_nonneg x.1]
  rw [openConeClosedBallHomeomorphHalfSpace_mk, ← NNReal.coe_inj, ← NNReal.coe_inj]
  change (Real.toNNReal ((t : ℝ) * Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) : ℝ) = 0 ↔
    (t : ℝ) = 0 ∨ (x : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1
  rw [Real.coe_toNNReal _ (mul_nonneg t.coe_nonneg (Real.sqrt_nonneg _)),
    mul_eq_zero, Real.sqrt_eq_zero h1mx, mem_sphere_zero_iff_norm]
  exact ⟨fun h ↦ h.imp id fun hsq ↦ by nlinarith [norm_nonneg x.1],
    fun h ↦ h.imp id fun hx ↦ by rw [hx]; ring⟩

/-- Explicit algebraic homeomorphism `ℝ≥0 × ℝ≥0 ≃ₜ ℝ × ℝ≥0` via `(x, y) ↦ (x² - y², 2xy)`. -/
def quadrantHomeomorphHalfPlane : ℝ≥0 × ℝ≥0 ≃ₜ ℝ × ℝ≥0 where
  toFun p := ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2, 2 * p.1 * p.2)
  invFun q :=
    (Real.toNNReal (Real.sqrt ((Real.sqrt (q.1 ^ 2 + (q.2 : ℝ) ^ 2) + q.1) / 2)),
     Real.toNNReal (Real.sqrt ((Real.sqrt (q.1 ^ 2 + (q.2 : ℝ) ^ 2) - q.1) / 2)))
  left_inv := fun ⟨x, y⟩ ↦ by
    have hsq : Real.sqrt (((x : ℝ) ^ 2 - (y : ℝ) ^ 2) ^ 2 + (2 * (x : ℝ) * (y : ℝ)) ^ 2) =
        (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
      rw [show ((x : ℝ) ^ 2 - (y : ℝ) ^ 2) ^ 2 + (2 * (x : ℝ) * (y : ℝ)) ^ 2 =
        ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    refine Prod.ext (NNReal.eq ?_) (NNReal.eq ?_) <;>
      · dsimp only; rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
        simp only [NNReal.coe_mul, NNReal.coe_ofNat, hsq]
        first
        | rw [show ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + ((x : ℝ) ^ 2 - (y : ℝ) ^ 2)) / 2 =
              (x : ℝ) ^ 2 by ring, Real.sqrt_sq x.coe_nonneg]
        | rw [show ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 - ((x : ℝ) ^ 2 - (y : ℝ) ^ 2)) / 2 =
              (y : ℝ) ^ 2 by ring, Real.sqrt_sq y.coe_nonneg]
  right_inv := fun ⟨u, v⟩ ↦ by
    set R : ℝ := Real.sqrt (u ^ 2 + (v : ℝ) ^ 2)
    have hR_sq : R ^ 2 = u ^ 2 + (v : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
    have hRu : |u| ≤ R :=
      (Real.sqrt_sq_eq_abs u).symm ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg (v : ℝ)])
    have hp1 : 0 ≤ (R + u) / 2 := by linarith [(abs_le.mp hRu).1]
    have hp2 : 0 ≤ (R - u) / 2 := by linarith [(abs_le.mp hRu).2]
    refine Prod.ext ?_ (NNReal.eq ?_)
    · dsimp only; rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _),
        Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt hp1, Real.sq_sqrt hp2]; ring
    · dsimp only
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
      rw [mul_assoc, ← Real.sqrt_mul hp1,
        show (R + u) / 2 * ((R - u) / 2) = (R ^ 2 - u ^ 2) / 4 by ring,
        show R ^ 2 - u ^ 2 = (v : ℝ) ^ 2 by linarith [hR_sq],
        show (v : ℝ) ^ 2 / 4 = ((v : ℝ) / 2) ^ 2 by ring,
        Real.sqrt_sq (div_nonneg v.coe_nonneg (by norm_num))]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have hR : Continuous (fun q : ℝ × ℝ≥0 ↦ Real.sqrt (q.1 ^ 2 + (q.2 : ℝ) ^ 2)) :=
      Real.continuous_sqrt.comp ((continuous_fst.pow 2).add
        ((NNReal.continuous_coe.comp continuous_snd).pow 2))
    exact Continuous.prodMk
      (continuous_real_toNNReal.comp
        (Real.continuous_sqrt.comp ((hR.add continuous_fst).div_const 2)))
      (continuous_real_toNNReal.comp
        (Real.continuous_sqrt.comp ((hR.sub continuous_fst).div_const 2)))

@[simp, grind =]
theorem quadrantHomeomorphHalfPlane_snd_eq_zero_iff (p : ℝ≥0 × ℝ≥0) :
    (quadrantHomeomorphHalfPlane p).2 = 0 ↔ p.1 = 0 ∨ p.2 = 0 := by
  change 2 * p.1 * p.2 = 0 ↔ p.1 = 0 ∨ p.2 = 0; simp [mul_eq_zero]

private def piProdHomeomorph (α : Type*) [TopologicalSpace α] (a b : ℕ) :
    (Fin a → α) × (Fin b → α) ≃ₜ (Fin (a + b) → α) :=
  let h : (Fin a ⊕ Fin b → α) ≃ₜ (Fin a → α) × (Fin b → α) :=
    Homeomorph.sumArrowHomeomorphProdArrow
  h.symm.trans (Homeomorph.piCongrLeft (Y := fun _ ↦ α) finSumFinEquiv)

/-- Explicit Euclidean splitting `ℝᵃ × ℝᵇ ≃ₜ ℝᵃ⁺ᵇ`. -/
def euclideanProdHomeomorph (a b : ℕ) :
    EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) ≃ₜ EuclideanSpace ℝ (Fin (a + b)) :=
  ((EuclideanSpace.equiv (Fin a) ℝ).toHomeomorph.prodCongr
    (EuclideanSpace.equiv (Fin b) ℝ).toHomeomorph).trans <|
    (piProdHomeomorph ℝ a b).trans (EuclideanSpace.equiv (Fin (a + b)) ℝ).toHomeomorph.symm

/-- Explicit homeomorphism `(ℝᵃ × ℝ≥0) × (ℝᵇ × ℝ≥0) ≃ₜ ℝᵃ⁺ᵇ⁺¹ × ℝ≥0` sending
`{t₁ = 0 ∨ t₂ = 0}` precisely onto `{t = 0}`. -/
def halfSpaceProdHomeomorph (a b : ℕ) :
    (EuclideanSpace ℝ (Fin a) × ℝ≥0) × (EuclideanSpace ℝ (Fin b) × ℝ≥0) ≃ₜ
      EuclideanSpace ℝ (Fin (a + b + 1)) × ℝ≥0 :=
  let reorder : (EuclideanSpace ℝ (Fin a) × ℝ≥0) × (EuclideanSpace ℝ (Fin b) × ℝ≥0) ≃ₜ
      (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) × (ℝ≥0 × ℝ≥0) :=
    { toFun := fun ⟨⟨x, s⟩, ⟨y, t⟩⟩ ↦ ((x, y), (s, t))
      invFun := fun ⟨⟨x, y⟩, ⟨s, t⟩⟩ ↦ ((x, s), (y, t))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let realToFin1 : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    (Homeomorph.funUnique (Fin 1) ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.symm
  reorder.trans <| ((Homeomorph.refl _).prodCongr quadrantHomeomorphHalfPlane).trans <|
    (Homeomorph.prodAssoc _ _ _).symm.trans <|
      (((euclideanProdHomeomorph a b).prodCongr realToFin1).trans
        (euclideanProdHomeomorph (a + b) 1)).prodCongr (Homeomorph.refl _)

@[simp, grind =]
theorem halfSpaceProdHomeomorph_snd_eq_zero_iff (a b : ℕ)
    (p : (EuclideanSpace ℝ (Fin a) × ℝ≥0) × (EuclideanSpace ℝ (Fin b) × ℝ≥0)) :
    (halfSpaceProdHomeomorph a b p).2 = 0 ↔ p.1.2 = 0 ∨ p.2.2 = 0 :=
  quadrantHomeomorphHalfPlane_snd_eq_zero_iff (p.1.2, p.2.2)

/-- Exponential-logarithm homeomorphism `(0, ∞) ≃ₜ ℝ`. -/
def posRealHomeomorphReal : Set.Ioi (0 : ℝ) ≃ₜ ℝ where
  toFun x := Real.log x.1
  invFun t := ⟨Real.exp t, Real.exp_pos t⟩
  left_inv x := Subtype.ext (Real.exp_log x.2)
  right_inv t := Real.log_exp t
  continuous_toFun := Real.continuousOn_log.comp_continuous continuous_subtype_val
    fun x ↦ ne_of_gt x.2
  continuous_invFun := Real.continuous_exp.subtype_mk _

/-- Homeomorphism between the positive orthant `(0, ∞)ⁿ` and `EuclideanSpace ℝ (Fin n)`. -/
def posOrthantHomeomorphEuclidean (n : ℕ) :
    (Fin n → Set.Ioi (0 : ℝ)) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (Homeomorph.piCongrRight fun _ ↦ posRealHomeomorphReal).trans
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.symm

/-- Homeomorphism between the positive orthant `(0, ∞)ⁿ` and the open Euclidean unit ball
`Bⁿ`. -/
def posOrthantHomeomorphOpenBall (n : ℕ) :
    (Fin n → Set.Ioi (0 : ℝ)) ≃ₜ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (posOrthantHomeomorphEuclidean n).trans Homeomorph.unitBall

/-- Splitting of positive orthants `(0, ∞)ᵃ × (0, ∞)ᵇ ≃ₜ (0, ∞)ᵃ⁺ᵇ`. -/
def posOrthantProdHomeomorph (a b : ℕ) :
    (Fin a → Set.Ioi (0 : ℝ)) × (Fin b → Set.Ioi (0 : ℝ)) ≃ₜ (Fin (a + b) → Set.Ioi (0 : ℝ)) :=
  piProdHomeomorph (Set.Ioi (0 : ℝ)) a b

end OpenConesAndHalfSpaces

/-! ### 2. Links of Strata and Contractive `(0, ∞)`-Flows -/

section LinksOfStrata

/-- The **link** `Lk(S) = S ∩ sphere 0 1` of a subset `S` of a normed vector space `E` around
`0`. -/
@[expose] def cellLink {E : Type*} [NormedAddCommGroup E] (S : Set E) : Set E :=
  S ∩ sphere (0 : E) 1

/-- Definitional characterization of `Topology.cellLink`. -/
theorem cellLink_def {E : Type*} [NormedAddCommGroup E] (S : Set E) :
    cellLink S = S ∩ sphere (0 : E) 1 := by rfl

@[simp, grind =]
theorem mem_cellLink_iff {E : Type*} [NormedAddCommGroup E] (S : Set E) (x : E) :
    x ∈ cellLink S ↔ x ∈ S ∧ ‖x‖ = 1 := by simp [cellLink]

/-- `cellLink` distributes over indexed unions. -/
theorem cellLink_iUnion {E ι : Type*} [NormedAddCommGroup E] (S : ι → Set E) :
    cellLink (⋃ i, S i) = ⋃ i, cellLink (S i) := by ext x; simp

/-- A **contractive `(0, ∞)`-flow** on a real normed vector space `E`: a jointly continuous
multiplicative `(0, ∞)`-action fixing `0` along which `t ↦ ‖ϑ t x‖` is strictly increasing for
`x ≠ 0`, tends to `0` as `t → 0⁺`, and exceeds `1` for some `t > 0`. -/
class IsContractiveFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ϑ : Set.Ioi (0 : ℝ) → E → E) : Prop where
  /-- Joint continuity of the `(0, ∞)`-action. -/
  continuous_act : Continuous (fun p : Set.Ioi (0 : ℝ) × E ↦ ϑ p.1 p.2)
  /-- Identity law `ϑ 1 x = x`. -/
  one_act : ∀ x : E, ϑ ⟨1, zero_lt_one⟩ x = x
  /-- Multiplicative action law `ϑ (s * t) x = ϑ s (ϑ t x)`. -/
  mul_act : ∀ (s t : Set.Ioi (0 : ℝ)) (x : E),
    ϑ ⟨s.1 * t.1, mul_pos s.2 t.2⟩ x = ϑ s (ϑ t x)
  /-- Fixed-point property `ϑ t 0 = 0`. -/
  act_zero : ∀ t : Set.Ioi (0 : ℝ), ϑ t 0 = 0
  /-- Strict radial monotonicity along nonzero orbits. -/
  strictMono_norm : ∀ {x : E}, x ≠ 0 → StrictMono (fun t : Set.Ioi (0 : ℝ) ↦ ‖ϑ t x‖)
  /-- Contraction to `0` as `t → 0⁺`. -/
  tendsto_zero : ∀ x : E,
    Filter.Tendsto (fun t : Set.Ioi (0 : ℝ) ↦ ‖ϑ t x‖)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) (nhds 0)
  /-- Every nonzero orbit eventually leaves the unit ball. -/
  exists_norm_gt_one : ∀ {x : E}, x ≠ 0 → ∃ t : Set.Ioi (0 : ℝ), 1 < ‖ϑ t x‖

/-- Definitional characterization of `Topology.IsContractiveFlow`. -/
theorem isContractiveFlow_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ϑ : Set.Ioi (0 : ℝ) → E → E) :
    IsContractiveFlow ϑ ↔
      Continuous (fun p : Set.Ioi (0 : ℝ) × E ↦ ϑ p.1 p.2) ∧
      (∀ x : E, ϑ ⟨1, zero_lt_one⟩ x = x) ∧
      (∀ (s t : Set.Ioi (0 : ℝ)) (x : E),
        ϑ ⟨s.1 * t.1, mul_pos s.2 t.2⟩ x = ϑ s (ϑ t x)) ∧
      (∀ t : Set.Ioi (0 : ℝ), ϑ t 0 = 0) ∧
      (∀ {x : E}, x ≠ 0 → StrictMono (fun t : Set.Ioi (0 : ℝ) ↦ ‖ϑ t x‖)) ∧
      (∀ x : E, Filter.Tendsto (fun t : Set.Ioi (0 : ℝ) ↦ ‖ϑ t x‖)
        (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) (nhds 0)) ∧
      (∀ {x : E}, x ≠ 0 → ∃ t : Set.Ioi (0 : ℝ), 1 < ‖ϑ t x‖) :=
  ⟨fun h ↦ ⟨h.continuous_act, h.one_act, h.mul_act, h.act_zero, h.strictMono_norm,
      h.tendsto_zero, h.exists_norm_gt_one⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

section ContractiveFlowAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (ϑ : Set.Ioi (0 : ℝ) → E → E) [IsContractiveFlow ϑ]

/-- Left-inversion identity `ϑ t⁻¹ (ϑ t x) = x` for a contractive flow. -/
lemma contractive_inv_act (t : Set.Ioi (0 : ℝ)) (x : E) :
    ϑ ⟨t.1⁻¹, inv_pos.mpr (Set.mem_Ioi.mp t.2)⟩ (ϑ t x) = x := by
  rw [← IsContractiveFlow.mul_act (ϑ := ϑ)]
  have h1 : (⟨t.1⁻¹ * t.1, mul_pos (inv_pos.mpr (Set.mem_Ioi.mp t.2))
      (Set.mem_Ioi.mp t.2)⟩ : Set.Ioi (0 : ℝ)) = ⟨1, zero_lt_one⟩ :=
    Subtype.ext (inv_mul_cancel₀ (ne_of_gt (Set.mem_Ioi.mp t.2)))
  rw [h1, IsContractiveFlow.one_act (ϑ := ϑ)]

private lemma contractive_act_ne_zero {t : Set.Ioi (0 : ℝ)} {x : E} (hx : x ≠ 0) :
    ϑ t x ≠ 0 := fun h ↦ hx <| by
  have := congrArg (ϑ ⟨t.1⁻¹, inv_pos.mpr (Set.mem_Ioi.mp t.2)⟩) h
  rwa [contractive_inv_act ϑ, IsContractiveFlow.act_zero (ϑ := ϑ)] at this

private lemma contractive_fixed_eq_zero {x : E} (h : ϑ ⟨2, two_pos⟩ x = x) : x = 0 := by
  by_contra hx
  have hlt := IsContractiveFlow.strictMono_norm (ϑ := ϑ) hx
    (show (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ)) < ⟨2, two_pos⟩ from Subtype.mk_lt_mk.mpr one_lt_two)
  dsimp only at hlt; rw [IsContractiveFlow.one_act (ϑ := ϑ), h] at hlt
  exact lt_irrefl _ hlt

/-- Every nonzero point `x : E` hits the unit sphere at some time `t ∈ (0, ∞)` under a
contractive `(0, ∞)`-flow `ϑ`. -/
theorem exists_contractiveHitTime {x : E} (hx : x ≠ 0) :
    ∃ t : Set.Ioi (0 : ℝ), ‖ϑ t x‖ = 1 := by
  have ht0 := (IsContractiveFlow.tendsto_zero (ϑ := ϑ) x).eventually (Iio_mem_nhds zero_lt_one)
  rw [Filter.eventually_comap, eventually_nhdsWithin_iff] at ht0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ht0
  let t₀ : Set.Ioi (0 : ℝ) := ⟨min (ε / 2) 1, lt_min (by positivity) zero_lt_one⟩
  have ht0pos : 0 < t₀.1 := Set.mem_Ioi.mp t₀.2
  have ht₀_lt : ‖ϑ t₀ x‖ < 1 := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)) t₀.2 t₀ rfl
  obtain ⟨t₁, ht₁_gt⟩ := IsContractiveFlow.exists_norm_gt_one (ϑ := ϑ) hx
  have ht_le : t₀ ≤ t₁ := le_of_lt ((IsContractiveFlow.strictMono_norm (ϑ := ϑ) hx).lt_iff_lt.mp
    (ht₀_lt.trans ht₁_gt))
  let g : ℝ → ℝ := fun r ↦ if hr : 0 < r then ‖ϑ ⟨r, hr⟩ x‖ else 0
  let f : Set.Icc t₀.1 t₁.1 → E := fun r ↦ ϑ ⟨r.1, lt_of_lt_of_le ht0pos r.2.1⟩ x
  have hf : Continuous f := IsContractiveFlow.continuous_act.comp
    ((Continuous.subtype_mk continuous_subtype_val fun r ↦
      Set.mem_Ioi.mpr (lt_of_lt_of_le ht0pos r.2.1)).prodMk continuous_const)
  have hg_cont : ContinuousOn g (Set.Icc t₀.1 t₁.1) :=
    continuousOn_iff_continuous_domRestrict.mpr (hf.norm.congr fun r ↦ by
      dsimp only [Set.domRestrict_apply, g, f]; rw [dite_eq_left (lt_of_lt_of_le ht0pos r.2.1)])
  have h1mem : (1 : ℝ) ∈ Set.Icc (g t₀.1) (g t₁.1) := by
    dsimp only [g]; rw [dite_eq_left ht0pos, dite_eq_left (Set.mem_Ioi.mp t₁.2)]
    exact ⟨ht₀_lt.le, ht₁_gt.le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc ht_le hg_cont h1mem
  have hrpos : 0 < r := lt_of_lt_of_le ht0pos hr_mem.1
  refine ⟨⟨r, hrpos⟩, ?_⟩
  dsimp only [g] at hr_eq; rwa [dite_eq_left hrpos] at hr_eq

/-- The unique hitting time `t₁(x) ∈ (0, ∞)` at which `‖ϑ (t₁ x) x‖ = 1` for `x ≠ 0`. Returns `1`
on the guarded sentinel `x = 0`. -/
def contractiveHitTime (x : E) : Set.Ioi (0 : ℝ) :=
  by classical exact if hx : x ≠ 0 then Classical.choose (exists_contractiveHitTime ϑ hx)
    else ⟨1, zero_lt_one⟩

/-- Definitional characterization of `Topology.contractiveHitTime`. -/
theorem contractiveHitTime_def (x : E) :
    contractiveHitTime ϑ x =
      (by classical exact if hx : x ≠ 0 then Classical.choose (exists_contractiveHitTime ϑ hx)
        else ⟨1, zero_lt_one⟩) := by rfl

/-- At `x ≠ 0`, flowing by `contractiveHitTime ϑ x` places `x` on the unit sphere `sphere 0 1`. -/
theorem norm_ϑ_contractiveHitTime {x : E} (hx : x ≠ 0) :
    ‖ϑ (contractiveHitTime ϑ x) x‖ = 1 := by
  classical
  dsimp only [contractiveHitTime]
  rw [dite_eq_left hx]
  exact Classical.choose_spec (exists_contractiveHitTime ϑ hx)

/-- Uniqueness characterization of `contractiveHitTime`: for `x ≠ 0`, `contractiveHitTime ϑ x = t`
if and only if `‖ϑ t x‖ = 1`. -/
theorem contractiveHitTime_eq_iff {x : E} (hx : x ≠ 0) (t : Set.Ioi (0 : ℝ)) :
    contractiveHitTime ϑ x = t ↔ ‖ϑ t x‖ = 1 :=
  ⟨fun h ↦ h ▸ norm_ϑ_contractiveHitTime ϑ hx, fun h ↦
    (IsContractiveFlow.strictMono_norm (ϑ := ϑ) hx).injective
      ((norm_ϑ_contractiveHitTime ϑ hx).trans h.symm)⟩

@[simp, grind =]
theorem contractiveHitTime_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) :
    contractiveHitTime ϑ x = ⟨1, zero_lt_one⟩ :=
  (contractiveHitTime_eq_iff ϑ (norm_ne_zero_iff.mp (by linarith)) ⟨1, zero_lt_one⟩).mpr <| by
    simpa [IsContractiveFlow.one_act] using hx

/-- Equivariance of `contractiveHitTime` under the flow: `t₁(ϑ s x) = t₁(x) / s` for `x ≠ 0`. -/
theorem contractiveHitTime_ϑ {x : E} (hx : x ≠ 0) (s : Set.Ioi (0 : ℝ)) :
    contractiveHitTime ϑ (ϑ s x) =
      ⟨(contractiveHitTime ϑ x).1 * s.1⁻¹,
        mul_pos (contractiveHitTime ϑ x).2 (inv_pos.mpr s.2)⟩ := by
  refine (contractiveHitTime_eq_iff ϑ (contractive_act_ne_zero ϑ hx) _).mpr ?_
  rw [← IsContractiveFlow.mul_act (ϑ := ϑ)]
  have hmul : (⟨((contractiveHitTime ϑ x).1 * s.1⁻¹) * s.1,
      mul_pos (mul_pos (contractiveHitTime ϑ x).2 (inv_pos.mpr s.2)) s.2⟩ : Set.Ioi (0 : ℝ)) =
      contractiveHitTime ϑ x :=
    Subtype.ext (by field_simp [ne_of_gt s.2])
  rw [hmul, norm_ϑ_contractiveHitTime ϑ hx]

/-- Continuity of the hitting-time function `x ↦ contractiveHitTime ϑ x` on `E \ {0}`. -/
theorem continuousOn_contractiveHitTime :
    ContinuousOn (fun x ↦ ((contractiveHitTime ϑ x : Set.Ioi (0 : ℝ)) : ℝ)) ({0}ᶜ : Set E) := by
  intro x₀ hx₀
  have hx₀_ne : x₀ ≠ 0 := hx₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let t₀ := contractiveHitTime ϑ x₀
  have ht₀pos : 0 < t₀.1 := Set.mem_Ioi.mp t₀.2
  let t₁ : Set.Ioi (0 : ℝ) :=
    ⟨max (t₀.1 - ε / 2) (t₀.1 / 2), Set.mem_Ioi.mpr (lt_max_of_lt_right (half_pos ht₀pos))⟩
  let t₂ : Set.Ioi (0 : ℝ) := ⟨t₀.1 + ε / 2, Set.mem_Ioi.mpr (by linarith)⟩
  have hnorm₁ : ‖ϑ t₁ x₀‖ < 1 := (norm_ϑ_contractiveHitTime ϑ hx₀_ne) ▸
    IsContractiveFlow.strictMono_norm (ϑ := ϑ) hx₀_ne
      (Subtype.coe_lt_coe.mp (show t₁.1 < t₀.1 from max_lt (by linarith) (by linarith)))
  have hnorm₂ : 1 < ‖ϑ t₂ x₀‖ := (norm_ϑ_contractiveHitTime ϑ hx₀_ne) ▸
    IsContractiveFlow.strictMono_norm (ϑ := ϑ) hx₀_ne
      (Subtype.coe_lt_coe.mp (lt_add_of_pos_right t₀.1 (half_pos hε)))
  have hc (t : Set.Ioi (0 : ℝ)) : Continuous (fun x : E ↦ ‖ϑ t x‖) :=
    (IsContractiveFlow.continuous_act.comp (continuous_const.prodMk continuous_id)).norm
  obtain ⟨δ₁, hδ₁, hU₁⟩ :=
    Metric.isOpen_iff.mp ((isOpen_Iio (a := (1 : ℝ))).preimage (hc t₁)) x₀ hnorm₁
  obtain ⟨δ₂, hδ₂, hU₂⟩ :=
    Metric.isOpen_iff.mp ((isOpen_Ioi (a := (1 : ℝ))).preimage (hc t₂)) x₀ hnorm₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {x} hx hdist ↦ ?_⟩
  have hx_ne : x ≠ 0 := hx
  have ht₁x : t₁ < contractiveHitTime ϑ x :=
    (IsContractiveFlow.strictMono_norm (ϑ := ϑ) hx_ne).lt_iff_lt.mp <| by
      rw [norm_ϑ_contractiveHitTime ϑ hx_ne]; exact hU₁ (lt_of_lt_of_le hdist (min_le_left _ _))
  have ht₂x : contractiveHitTime ϑ x < t₂ :=
    (IsContractiveFlow.strictMono_norm (ϑ := ϑ) hx_ne).lt_iff_lt.mp <| by
      rw [norm_ϑ_contractiveHitTime ϑ hx_ne]; exact hU₂ (lt_of_lt_of_le hdist (min_le_right _ _))
  rw [Real.dist_eq, abs_lt]
  have hlow : t₀.1 - ε / 2 < (contractiveHitTime ϑ x).1 :=
    lt_of_le_of_lt (le_max_left _ _) (Subtype.mk_lt_mk.mp ht₁x)
  have hhigh : (contractiveHitTime ϑ x).1 < t₀.1 + ε / 2 := Subtype.mk_lt_mk.mp ht₂x
  exact ⟨by linarith, by linarith⟩

/-- Positive witness for `IsContractiveFlow`: scalar multiplication `t • x` on any normed
space. -/
theorem isContractiveFlow_smul :
    IsContractiveFlow (fun (t : Set.Ioi (0 : ℝ)) (x : E) ↦ (t : ℝ) • x) where
  continuous_act := (continuous_subtype_val.comp continuous_fst).smul continuous_snd
  one_act x := one_smul ℝ x
  mul_act s t x := mul_smul s.1 t.1 x
  act_zero t := smul_zero (t : ℝ)
  strictMono_norm hx s t hst := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos s.2, abs_of_pos t.2]
    exact mul_lt_mul_of_pos_right hst (norm_pos_iff.mpr hx)
  tendsto_zero x := by
    have hc : Continuous (fun r : ℝ ↦ r * ‖x‖) := continuous_id.mul continuous_const
    have ht : Filter.Tendsto (fun r : ℝ ↦ r * ‖x‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine (ht.comp Filter.tendsto_comap).congr fun t ↦ ?_
    simp [norm_smul, abs_of_pos (Set.mem_Ioi.mp t.2)]
  exists_norm_gt_one {x} hx := by
    refine ⟨⟨2 / ‖x‖, div_pos two_pos (norm_pos_iff.mpr hx)⟩, ?_⟩
    simp [norm_smul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

/-- Negative witness for `IsContractiveFlow`: the trivial action `fun _ x ↦ x` fails whenever
`E` is `[Nontrivial E]`. -/
theorem not_isContractiveFlow_const [Nontrivial E] :
    ¬ IsContractiveFlow (fun (_ : Set.Ioi (0 : ℝ)) (x : E) ↦ x) := fun h ↦ by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hlt := h.strictMono_norm hx
    (show (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ)) < ⟨2, two_pos⟩ from Subtype.mk_lt_mk.mpr one_lt_two)
  exact lt_irrefl ‖x‖ hlt

/-- **Product structure away from the apex**: for any `ϑ`-invariant subset `S ⊆ E`,
`{x ∈ S | x ≠ 0} ≃ₜ cellLink S × (0, ∞)` via `x ↦ (ϑ (t₁ x) x, 1 / t₁ x)`. -/
def contractiveProductHomeomorph (S : Set E)
    (hinv : ∀ (t : Set.Ioi (0 : ℝ)) {x : E}, x ∈ S → ϑ t x ∈ S) :
    {x : E // x ∈ S ∧ x ≠ 0} ≃ₜ cellLink S × Set.Ioi (0 : ℝ) where
  toFun x :=
    (⟨ϑ (contractiveHitTime ϑ x.1) x.1,
      (mem_cellLink_iff S _).mpr ⟨hinv _ x.2.1, norm_ϑ_contractiveHitTime ϑ x.2.2⟩⟩,
     ⟨(contractiveHitTime ϑ x.1).1⁻¹, inv_pos.mpr (contractiveHitTime ϑ x.1).2⟩)
  invFun p :=
    ⟨ϑ p.2 p.1.1,
      hinv _ ((mem_cellLink_iff S _).mp p.1.2).1,
      contractive_act_ne_zero ϑ (norm_ne_zero_iff.mp (by
        rw [((mem_cellLink_iff S _).mp p.1.2).2]; norm_num))⟩
  left_inv x := Subtype.ext (contractive_inv_act ϑ (contractiveHitTime ϑ x.1) x.1)
  right_inv p := by
    have hp1 : p.1.1 ≠ 0 := norm_ne_zero_iff.mp (by
      rw [((mem_cellLink_iff S _).mp p.1.2).2]; norm_num)
    have ht : contractiveHitTime ϑ (ϑ p.2 p.1.1) = ⟨p.2.1⁻¹, inv_pos.mpr p.2.2⟩ := by
      rw [contractiveHitTime_ϑ ϑ hp1,
        contractiveHitTime_of_norm_eq_one ϑ ((mem_cellLink_iff S _).mp p.1.2).2]
      ext; simp
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · dsimp only; rw [ht]; exact contractive_inv_act ϑ p.2 p.1.1
    · dsimp only; rw [ht]; simp
  continuous_toFun := by
    have ht_cont : Continuous (fun x : {x : E // x ∈ S ∧ x ≠ 0} ↦ contractiveHitTime ϑ x.1) :=
      Continuous.subtype_mk ((continuousOn_contractiveHitTime ϑ).comp_continuous
        continuous_subtype_val fun x ↦ x.2.2) _
    refine Continuous.prodMk (Continuous.subtype_mk
      (IsContractiveFlow.continuous_act.comp (ht_cont.prodMk continuous_subtype_val)) _)
      (Continuous.subtype_mk ((continuous_subtype_val.comp ht_cont).inv₀ fun x ↦
        ne_of_gt (contractiveHitTime ϑ x.1).2) _)
  continuous_invFun := Continuous.subtype_mk
    (IsContractiveFlow.continuous_act.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))) _

@[simp]
theorem contractiveProductHomeomorph_apply (S : Set E)
    (hinv : ∀ (t : Set.Ioi (0 : ℝ)) {x : E}, x ∈ S → ϑ t x ∈ S)
    (x : {x : E // x ∈ S ∧ x ≠ 0}) :
    ((contractiveProductHomeomorph ϑ S hinv x).1 : E) = ϑ (contractiveHitTime ϑ x.1) x.1 ∧
    ((contractiveProductHomeomorph ϑ S hinv x).2 : ℝ) = (contractiveHitTime ϑ x.1).1⁻¹ :=
  ⟨rfl, rfl⟩

@[simp, grind =]
theorem contractiveProductHomeomorph_symm_apply (S : Set E)
    (hinv : ∀ (t : Set.Ioi (0 : ℝ)) {x : E}, x ∈ S → ϑ t x ∈ S)
    (p : cellLink S × Set.Ioi (0 : ℝ)) :
    ((contractiveProductHomeomorph ϑ S hinv).symm p : E) = ϑ p.2 p.1.1 := by rfl

private lemma contractive_uniform_small [FiniteDimensional ℝ E] (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (u : sphere (0 : E) 1) (t : Set.Ioi (0 : ℝ)), t.1 < δ → ‖ϑ t u.1‖ < ε := by
  have hcomp : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  rcases isEmpty_or_nonempty (sphere (0 : E) 1) with hE | _
  · exact ⟨1, zero_lt_one, fun u _ _ ↦ (hE.false u).elim⟩
  · have hcov : ∀ u : sphere (0 : E) 1, ∃ (t : Set.Ioi (0 : ℝ)) (U : Set (sphere (0 : E) 1)),
        IsOpen U ∧ u ∈ U ∧ ∀ v ∈ U, ‖ϑ t v.1‖ < ε := by
      intro u
      have ht0 := (IsContractiveFlow.tendsto_zero (ϑ := ϑ) u.1).eventually (Iio_mem_nhds hε)
      rw [Filter.eventually_comap, eventually_nhdsWithin_iff] at ht0
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp ht0
      let t : Set.Ioi (0 : ℝ) := ⟨min (r / 2) 1, lt_min (by positivity) zero_lt_one⟩
      have htu : ‖ϑ t u.1‖ < ε := hball (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (Set.mem_Ioi.mp t.2)]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)) t.2 t rfl
      have hcont_t : Continuous (fun v : sphere (0 : E) 1 ↦ ‖ϑ t v.1‖) :=
        (IsContractiveFlow.continuous_act.comp
          (continuous_const.prodMk continuous_subtype_val)).norm
      exact ⟨t, {v | ‖ϑ t v.1‖ < ε}, (isOpen_Iio (a := ε)).preimage hcont_t, htu, fun _ hv ↦ hv⟩
    choose ts Us hUopen huU hUbound using hcov
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover Us hUopen
      fun u _ ↦ mem_iUnion.mpr ⟨u, huU u⟩
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · have hfalse : False := by
        have hu := hs (mem_univ (Classical.arbitrary (sphere (0 : E) 1)))
        simp at hu
      exact hfalse.elim
    · let δ := s.inf' hs_ne (fun u ↦ (ts u).1)
      have hδ : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun u _ ↦ (ts u).2
      refine ⟨δ, hδ, fun v t ht ↦ ?_⟩
      obtain ⟨u, hu_s, hvU⟩ := mem_iUnion₂.mp (hs (mem_univ v))
      have hv_ne : v.1 ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp v.2]; norm_num)
      exact (IsContractiveFlow.strictMono_norm (ϑ := ϑ) hv_ne
        (Subtype.mk_lt_mk.mpr (lt_of_lt_of_le ht (Finset.inf'_le _ hu_s)))).trans (hUbound u v hvU)

private lemma contractive_sphere_min_norm [FiniteDimensional ℝ E]
    (hne : (sphere (0 : E) 1).Nonempty) (t : Set.Ioi (0 : ℝ)) :
    ∃ m > 0, ∀ u : sphere (0 : E) 1, m ≤ ‖ϑ t u.1‖ := by
  have hcomp : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hne' : Nonempty (sphere (0 : E) 1) := hne.coe_sort
  have hcont : Continuous (fun u : sphere (0 : E) 1 ↦ ‖ϑ t u.1‖) :=
    (IsContractiveFlow.continuous_act.comp
      (continuous_const.prodMk continuous_subtype_val)).norm
  obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hu₀_ne : u₀.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp u₀.2]; norm_num)
  exact ⟨‖ϑ t u₀.1‖, norm_pos_iff.mpr (contractive_act_ne_zero ϑ hu₀_ne),
    fun u ↦ hu₀ (mem_univ u)⟩

private def contractiveConeInvRaw (S : Set E)
    (hinv : ∀ (t : Set.Ioi (0 : ℝ)) {x : E}, x ∈ S → ϑ t x ∈ S)
    (h0S : (0 : E) ∈ S) (p : cellLink S × ℝ≥0) : S := by
  classical
  exact if hp : (p.2 : ℝ) = 0 then ⟨0, h0S⟩
  else ⟨ϑ ⟨p.2.1, lt_of_le_of_ne p.2.2 (Ne.symm hp)⟩ p.1.1,
    hinv _ ((mem_cellLink_iff S _).mp p.1.2).1⟩

omit [NormedSpace ℝ E] [IsContractiveFlow ϑ] in
private lemma contractiveConeInvRaw_equiv (S : Set E)
    (hinv : ∀ (t : Set.Ioi (0 : ℝ)) {x : E}, x ∈ S → ϑ t x ∈ S)
    (h0S : (0 : E) ∈ S) :
    ∀ p q : cellLink S × ℝ≥0, openConeRel _ p q →
      contractiveConeInvRaw ϑ S hinv h0S p = contractiveConeInvRaw ϑ S hinv h0S q := by
  classical
  rintro p q (rfl | ⟨hp, hq⟩)
  · rfl
  · have hp0 : (p.2 : ℝ) = 0 := congrArg NNReal.toReal hp
    have hq0 : (q.2 : ℝ) = 0 := congrArg NNReal.toReal hq
    dsimp only [contractiveConeInvRaw]
    rw [dite_eq_left hp0, dite_eq_left hq0]

private lemma continuous_contractiveConeInvRaw [FiniteDimensional ℝ E] (S : Set E)
    (hinv : ∀ (t : Set.Ioi (0 : ℝ)) {x : E}, x ∈ S → ϑ t x ∈ S)
    (h0S : (0 : E) ∈ S) :
    Continuous (contractiveConeInvRaw ϑ S hinv h0S) := by
  classical
  rw [continuous_iff_continuousAt]; rintro ⟨u, t⟩
  by_cases ht : (t : ℝ) = 0
  · rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := contractive_uniform_small ϑ ε hε
    have hopen : IsOpen {p : cellLink S × ℝ≥0 | (p.2 : ℝ) < δ} :=
      (isOpen_Iio (a := δ)).preimage (NNReal.continuous_coe.comp continuous_snd)
    have h0 : contractiveConeInvRaw ϑ S hinv h0S (u, t) = ⟨0, h0S⟩ := by
      dsimp only [contractiveConeInvRaw]; rw [dite_eq_left ht]
    refine Filter.mem_of_superset (hopen.mem_nhds (by simpa [ht] using hδ)) fun p hp ↦ ?_
    change dist (contractiveConeInvRaw ϑ S hinv h0S p)
      (contractiveConeInvRaw ϑ S hinv h0S (u, t)) < ε
    rw [h0, Subtype.dist_eq, dist_zero_right]
    by_cases hp0 : (p.2 : ℝ) = 0
    · dsimp only [contractiveConeInvRaw]; rw [dite_eq_left hp0]; simpa using hε
    · have hppos : 0 < (p.2 : ℝ) := lt_of_le_of_ne p.2.2 (Ne.symm hp0)
      have hpsph : p.1.1 ∈ sphere (0 : E) 1 := (mem_sphere_zero_iff_norm).mpr
        ((mem_cellLink_iff S _).mp p.1.2).2
      dsimp only [contractiveConeInvRaw]; rw [dite_eq_right hp0]
      exact hbound ⟨p.1.1, hpsph⟩ ⟨p.2.1, hppos⟩ hp
  · have hopen : IsOpen {p : cellLink S × ℝ≥0 | (p.2 : ℝ) ≠ 0} :=
      isOpen_ne.preimage (NNReal.continuous_coe.comp continuous_snd)
    refine (continuousOn_iff_continuous_domRestrict.mpr <|
      (Continuous.subtype_mk (IsContractiveFlow.continuous_act (ϑ := ϑ).comp
        ((Continuous.subtype_mk (NNReal.continuous_coe.comp
          (continuous_snd.comp continuous_subtype_val)) fun p ↦
            Set.mem_Ioi.mpr (lt_of_le_of_ne p.1.2.2 (Ne.symm p.2))).prodMk
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))))
        fun p ↦ hinv _ ((mem_cellLink_iff S _).mp p.1.1.2).1).congr fun p ↦ Subtype.ext (by
          dsimp only [Function.comp_apply, Set.domRestrict_apply, contractiveConeInvRaw]
          rw [dite_eq_right p.2]; rfl)).continuousAt (hopen.mem_nhds ht)

private lemma continuous_contractiveConeTo [FiniteDimensional ℝ E] (S : Set E)
    (hinv : ∀ (t : Set.Ioi (0 : ℝ)) {x : E}, x ∈ S → ϑ t x ∈ S)
    [CompactSpace (cellLink S)] (u₀ : cellLink S) :
    Continuous (fun x : S ↦ by
      classical
      exact if hx : x.1 = 0 then OpenCone.mk u₀ 0
      else OpenCone.mk
        ⟨ϑ (contractiveHitTime ϑ x.1) x.1,
          (mem_cellLink_iff S _).mpr ⟨hinv _ x.2, norm_ϑ_contractiveHitTime ϑ hx⟩⟩
        ⟨(contractiveHitTime ϑ x.1).1⁻¹,
          inv_nonneg.mpr (Set.mem_Ioi.mp (contractiveHitTime ϑ x.1).2).le⟩) := by
  classical
  let toFun : S → OpenCone (cellLink S) := fun x ↦
    if hx : x.1 = 0 then OpenCone.mk u₀ 0
    else OpenCone.mk
      ⟨ϑ (contractiveHitTime ϑ x.1) x.1,
        (mem_cellLink_iff S _).mpr ⟨hinv _ x.2, norm_ϑ_contractiveHitTime ϑ hx⟩⟩
      ⟨(contractiveHitTime ϑ x.1).1⁻¹,
        inv_nonneg.mpr (Set.mem_Ioi.mp (contractiveHitTime ϑ x.1).2).le⟩
  change Continuous toFun
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x.1 = 0
  · rw [ContinuousAt, _root_.tendsto_nhds]; intro U hU hxU
    have hx_eq : toFun x = OpenCone.mk u₀ 0 := by simp [toFun, hx]
    rw [hx_eq] at hxU
    obtain ⟨W₁, V, -, hV_open, hW₁_sub, h0V, hsub⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_singleton (x := (0 : ℝ≥0))) (hU.preimage OpenCone.continuous_mk)
      (fun ⟨u, t⟩ ⟨_, ht⟩ ↦ by
        have ht0 : t = 0 := mem_singleton_iff.mp ht
        change OpenCone.mk u t ∈ U; rw [ht0, OpenCone.mk_zero_eq]; exact hxU)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V rfl)
    let δ : Set.Ioi (0 : ℝ) := ⟨ε / 2, Set.mem_Ioi.mpr (half_pos hε)⟩
    have hne_sph : (sphere (0 : E) 1).Nonempty := ⟨u₀.1, mem_sphere_zero_iff_norm.mpr
      ((mem_cellLink_iff S _).mp u₀.2).2⟩
    obtain ⟨m, hm, hm_le⟩ := contractive_sphere_min_norm ϑ hne_sph δ
    refine Filter.mem_of_superset
      ((Metric.isOpen_ball (x := x) (ε := m)).mem_nhds (Metric.mem_ball_self hm)) fun y hy ↦ ?_
    by_cases hy0 : y.1 = 0
    · simpa [toFun, hy0] using hxU
    · have hy_norm : ‖y.1‖ < m := by
        simpa [Subtype.dist_eq, hx, dist_zero_right] using Metric.mem_ball.mp hy
      let u_y : sphere (0 : E) 1 := ⟨ϑ (contractiveHitTime ϑ y.1) y.1,
        mem_sphere_zero_iff_norm.mpr (norm_ϑ_contractiveHitTime ϑ hy0)⟩
      let r_y : Set.Ioi (0 : ℝ) := ⟨(contractiveHitTime ϑ y.1).1⁻¹,
        inv_pos.mpr (contractiveHitTime ϑ y.1).2⟩
      have hr_pos : 0 < r_y.1 := Set.mem_Ioi.mpr r_y.2
      have hr_lt : r_y < δ := by
        by_contra hge; push Not at hge
        have h1 := hm_le u_y
        have h2 : ‖ϑ δ u_y.1‖ ≤ ‖ϑ r_y u_y.1‖ :=
          (IsContractiveFlow.strictMono_norm (ϑ := ϑ)
            (norm_ne_zero_iff.mp (by rw [norm_ϑ_contractiveHitTime ϑ hy0]; norm_num))).monotone hge
        rw [contractive_inv_act ϑ (contractiveHitTime ϑ y.1) y.1] at h2; linarith
      have hr_mem : (⟨r_y.1, hr_pos.le⟩ : ℝ≥0) ∈ V := hball <| by
        change dist (⟨r_y.1, hr_pos.le⟩ : ℝ≥0) 0 < ε
        rw [Subtype.dist_eq, Real.dist_eq]
        change |r_y.1 - 0| < ε; rw [sub_zero, abs_of_pos hr_pos]
        exact lt_trans (Subtype.mk_lt_mk.mp hr_lt) (by change ε / 2 < ε; linarith)
      have hu_mem : (⟨ϑ (contractiveHitTime ϑ y.1) y.1,
          (mem_cellLink_iff S _).mpr ⟨hinv _ y.2, norm_ϑ_contractiveHitTime ϑ hy0⟩⟩ :
          cellLink S) ∈ W₁ := hW₁_sub (mem_univ _)
      simpa [toFun, hy0] using hsub (mk_mem_prod hu_mem hr_mem)
  · have hopen : IsOpen {y : S | y.1 ≠ 0} := isOpen_ne.preimage continuous_subtype_val
    let eProd := contractiveProductHomeomorph ϑ S hinv
    let toProd : {y : S | y.1 ≠ 0} → {z : E // z ∈ S ∧ z ≠ 0} := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
    have htoProd : Continuous toProd :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hcont_sub : Continuous (fun y : {y : S | y.1 ≠ 0} ↦
        OpenCone.mk (eProd (toProd y)).1
          ⟨(eProd (toProd y)).2.1, le_of_lt (Set.mem_Ioi.mp (eProd (toProd y)).2.2)⟩) :=
      OpenCone.continuous_mk.comp ((continuous_fst.comp (eProd.continuous.comp htoProd)).prodMk
        (Continuous.subtype_mk (continuous_subtype_val.comp
          (continuous_snd.comp (eProd.continuous.comp htoProd))) _))
    refine (continuousOn_iff_continuous_domRestrict.mpr (hcont_sub.congr fun y ↦ by
      dsimp only [Function.comp_apply, Set.domRestrict_apply, toFun, eProd, toProd]
      rw [dite_eq_right y.2]; rfl)).continuousAt (hopen.mem_nhds hx)

/-- **Cone structure at the apex**: if `E` is finite-dimensional, `S ⊆ E` is `ϑ`-invariant with
`0 ∈ S`, and `cellLink S` is compact and nonempty, then `S ≃ₜ OpenCone (cellLink S)` sending `0` to
the cone apex. -/
def contractiveConeHomeomorph [FiniteDimensional ℝ E] (S : Set E)
    (hinv : ∀ (t : Set.Ioi (0 : ℝ)) {x : E}, x ∈ S → ϑ t x ∈ S)
    (h0S : (0 : E) ∈ S) [CompactSpace (cellLink S)] (hne : (cellLink S).Nonempty) :
    S ≃ₜ OpenCone (cellLink S) := by
  classical
  let u₀ : cellLink S := ⟨hne.some, hne.some_mem⟩
  let toFun : S → OpenCone (cellLink S) := fun x ↦
    if hx : x.1 = 0 then OpenCone.mk u₀ 0
    else OpenCone.mk
      ⟨ϑ (contractiveHitTime ϑ x.1) x.1,
        (mem_cellLink_iff S _).mpr ⟨hinv _ x.2, norm_ϑ_contractiveHitTime ϑ hx⟩⟩
      ⟨(contractiveHitTime ϑ x.1).1⁻¹,
        inv_nonneg.mpr (Set.mem_Ioi.mp (contractiveHitTime ϑ x.1).2).le⟩
  let invFun : OpenCone (cellLink S) → S :=
    Quotient.lift (contractiveConeInvRaw ϑ S hinv h0S) (contractiveConeInvRaw_equiv ϑ S hinv h0S)
  have hinv_mk : ∀ u t, invFun (OpenCone.mk u t) = contractiveConeInvRaw ϑ S hinv h0S (u, t) :=
    fun u t ↦ by rw [OpenCone.mk_def]; rfl
  have hleft : LeftInverse invFun toFun := fun x ↦ by
    by_cases hx : x.1 = 0
    · apply Subtype.ext
      have hto : toFun x = OpenCone.mk u₀ 0 := dite_eq_left hx
      rw [hto, hinv_mk]
      exact (congrArg Subtype.val
        (dite_eq_left (rfl : ((0 : ℝ≥0) : ℝ) = 0))).trans hx.symm
    · have hinv0 : (contractiveHitTime ϑ x.1).1⁻¹ ≠ 0 :=
        inv_ne_zero (ne_of_gt (contractiveHitTime ϑ x.1).2)
      apply Subtype.ext
      let t_inv : ℝ≥0 := ⟨(contractiveHitTime ϑ x.1).1⁻¹,
        inv_nonneg.mpr (Set.mem_Ioi.mp (contractiveHitTime ϑ x.1).2).le⟩
      have hto : toFun x = OpenCone.mk
          ⟨ϑ (contractiveHitTime ϑ x.1) x.1,
            (mem_cellLink_iff S _).mpr ⟨hinv _ x.2, norm_ϑ_contractiveHitTime ϑ hx⟩⟩
          t_inv := dite_eq_right hx
      rw [hto, hinv_mk]
      dsimp only [contractiveConeInvRaw]
      rw [dite_eq_right (show (t_inv : ℝ) ≠ 0 from hinv0)]
      exact contractive_inv_act ϑ (contractiveHitTime ϑ x.1) x.1
  have hright : RightInverse invFun toFun := fun q ↦ by
    induction q using Quotient.inductionOn with
    | h p =>
      rcases p with ⟨u, t⟩
      rw [← OpenCone.mk_def, hinv_mk]
      by_cases ht : (t : ℝ) = 0
      · have ht0 : t = 0 := NNReal.eq ht
        dsimp only [contractiveConeInvRaw]; rw [dite_eq_left ht]
        dsimp only [toFun]; rw [dite_eq_left rfl, ht0, OpenCone.mk_zero_eq]
      · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2 (Ne.symm ht)
        let t' : Set.Ioi (0 : ℝ) := ⟨t.1, htpos⟩
        have hu_ne : u.1 ≠ 0 := norm_ne_zero_iff.mp (by
          rw [((mem_cellLink_iff S _).mp u.2).2]; norm_num)
        have hact_ne : ϑ t' u.1 ≠ 0 := contractive_act_ne_zero ϑ hu_ne
        have hhit : contractiveHitTime ϑ (ϑ t' u.1) = ⟨t.1⁻¹, inv_pos.mpr htpos⟩ := by
          rw [contractiveHitTime_ϑ ϑ hu_ne t',
            contractiveHitTime_of_norm_eq_one ϑ ((mem_cellLink_iff S _).mp u.2).2]
          ext; simp [t']
        dsimp only [contractiveConeInvRaw]; rw [dite_eq_right ht]
        dsimp only [toFun]; rw [dite_eq_right hact_ne]
        refine OpenCone.mk_eq_mk_iff.mpr (Or.inl ⟨Subtype.ext ?_, NNReal.eq ?_⟩)
        · change ϑ (contractiveHitTime ϑ (ϑ t' u.1)) (ϑ t' u.1) = u.1
          rw [hhit]; exact contractive_inv_act ϑ t' u.1
        · change (contractiveHitTime ϑ (ϑ t' u.1)).1⁻¹ = (t : ℝ); rw [hhit]; simp
  exact ⟨⟨toFun, invFun, hleft, hright⟩, continuous_contractiveConeTo ϑ S hinv u₀,
    Continuous.quotient_lift (continuous_contractiveConeInvRaw ϑ S hinv h0S)
      (contractiveConeInvRaw_equiv ϑ S hinv h0S)⟩

/-- `contractiveConeHomeomorph` maps `0 ∈ S` to the cone apex. -/
theorem contractiveConeHomeomorph_zero [FiniteDimensional ℝ E] (S : Set E)
    (hinv : ∀ (t : Set.Ioi (0 : ℝ)) {x : E}, x ∈ S → ϑ t x ∈ S)
    (h0S : (0 : E) ∈ S) [CompactSpace (cellLink S)] (hne : (cellLink S).Nonempty) :
    OpenCone.isApex (contractiveConeHomeomorph ϑ S hinv h0S hne ⟨0, h0S⟩) := by
  classical
  change OpenCone.isApex (if h : (0 : E) = 0 then _ else _)
  rw [dite_eq_left rfl, OpenCone.isApex_mk_iff]

@[simp, grind =]
theorem contractiveConeHomeomorph_ne_zero [FiniteDimensional ℝ E] (S : Set E)
    (hinv : ∀ (t : Set.Ioi (0 : ℝ)) {x : E}, x ∈ S → ϑ t x ∈ S)
    (h0S : (0 : E) ∈ S) [CompactSpace (cellLink S)] (hne : (cellLink S).Nonempty)
    {x : S} (hx : x.1 ≠ 0) :
    contractiveConeHomeomorph ϑ S hinv h0S hne x =
      OpenCone.mk
        ⟨ϑ (contractiveHitTime ϑ x.1) x.1,
          (mem_cellLink_iff S _).mpr ⟨hinv _ x.2, norm_ϑ_contractiveHitTime ϑ hx⟩⟩
        ⟨(contractiveHitTime ϑ x.1).1⁻¹,
          inv_nonneg.mpr (Set.mem_Ioi.mp (contractiveHitTime ϑ x.1).2).le⟩ := by
  classical
  change (if h : x.1 = 0 then _ else _) = _
  rw [dite_eq_right hx]

private lemma linkStratified_preimage_ne_zero
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂]
    (ϑ₁ : Set.Ioi (0 : ℝ) → E₁ → E₁) [IsContractiveFlow ϑ₁]
    (ϑ₂ : Set.Ioi (0 : ℝ) → E₂ → E₂)
    {U : Set E} {A : Set E₁} {B : Set E₂}
    (hU : ∀ (t : Set.Ioi (0 : ℝ)) {z : E}, z ∈ U → ϑ t z ∈ U)
    (c : U ≃ₜ A × B)
    (hc_eq : ∀ (t : Set.Ioi (0 : ℝ)) (z : U),
      ((c ⟨ϑ t z.1, hU t z.2⟩).1 : E₁) = ϑ₁ t (c z).1.1 ∧
      ((c ⟨ϑ t z.1, hU t z.2⟩).2 : E₂) = ϑ₂ t (c z).2.1)
    {x : A} (hx_ne : x.1 ≠ 0) (y : B) :
    (c.symm (x, y)).1 ≠ 0 := fun h0 ↦ hx_ne <| by
  let z₀ : U := c.symm (x, y)
  have hz_eq : (⟨ϑ ⟨2, Set.mem_Ioi.mpr two_pos⟩ z₀.1,
      hU ⟨2, Set.mem_Ioi.mpr two_pos⟩ z₀.2⟩ : U) = z₀ :=
    Subtype.ext (show ϑ ⟨2, Set.mem_Ioi.mpr two_pos⟩ z₀.1 = z₀.1 by
      rw [h0, IsContractiveFlow.act_zero (ϑ := ϑ)])
  have h1 := (hc_eq ⟨2, Set.mem_Ioi.mpr two_pos⟩ z₀).1
  rw [hz_eq] at h1
  have hfix : (c z₀).1.1 = 0 := contractive_fixed_eq_zero ϑ₁ h1.symm
  have hc0 : (c z₀).1.1 = x.1 := by simp [z₀]
  exact hc0 ▸ hfix

/-- **Stratified link product decomposition**: given an `(0, ∞)`-equivariant homeomorphism
`c : U ≃ₜ A × B` between `ϑ`-invariant subsets (with `0 ∉ A`), the link `cellLink U` is
homeomorphic to `cellLink A × B`. -/
def linkStratifiedHomeomorph
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (ϑ₁ : Set.Ioi (0 : ℝ) → E₁ → E₁) [IsContractiveFlow ϑ₁]
    (ϑ₂ : Set.Ioi (0 : ℝ) → E₂ → E₂) [IsContractiveFlow ϑ₂]
    (U : Set E) (A : Set E₁) (B : Set E₂)
    (hU : ∀ (t : Set.Ioi (0 : ℝ)) {z : E}, z ∈ U → ϑ t z ∈ U)
    (hA : ∀ (t : Set.Ioi (0 : ℝ)) {x : E₁}, x ∈ A → ϑ₁ t x ∈ A)
    (hB : ∀ (t : Set.Ioi (0 : ℝ)) {y : E₂}, y ∈ B → ϑ₂ t y ∈ B)
    (hA0 : (0 : E₁) ∉ A)
    (c : U ≃ₜ A × B)
    (hc_eq : ∀ (t : Set.Ioi (0 : ℝ)) (z : U),
      ((c ⟨ϑ t z.1, hU t z.2⟩).1 : E₁) = ϑ₁ t (c z).1.1 ∧
      ((c ⟨ϑ t z.1, hU t z.2⟩).2 : E₂) = ϑ₂ t (c z).2.1) :
    cellLink U ≃ₜ cellLink A × B where
  toFun z :=
    let p := c ⟨z.1, ((mem_cellLink_iff U _).mp z.2).1⟩
    let t := contractiveHitTime ϑ₁ p.1.1
    have hp1_ne : p.1.1 ≠ 0 := fun h0 ↦ hA0 (h0 ▸ p.1.2)
    (⟨ϑ₁ t p.1.1, (mem_cellLink_iff A _).mpr ⟨hA t p.1.2, norm_ϑ_contractiveHitTime ϑ₁ hp1_ne⟩⟩,
     ⟨ϑ₂ t p.2.1, hB t p.2.2⟩)
  invFun p :=
    let x' : A := ⟨p.1.1, ((mem_cellLink_iff A _).mp p.1.2).1⟩
    let z₀ := c.symm (x', p.2)
    have hz₀_ne : z₀.1 ≠ 0 := linkStratified_preimage_ne_zero ϑ ϑ₁ ϑ₂ hU c hc_eq
      (fun h0 ↦ hA0 (h0 ▸ x'.2)) p.2
    let s := contractiveHitTime ϑ z₀.1
    ⟨ϑ s z₀.1, (mem_cellLink_iff U _).mpr ⟨hU s z₀.2, norm_ϑ_contractiveHitTime ϑ hz₀_ne⟩⟩
  left_inv z := by
    have hzU : z.1 ∈ U := ((mem_cellLink_iff U _).mp z.2).1
    have hz_ne : z.1 ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [((mem_cellLink_iff U _).mp z.2).2]; norm_num)
    let p := c ⟨z.1, hzU⟩
    let t := contractiveHitTime ϑ₁ p.1.1
    have hcz : c ⟨ϑ t z.1, hU t hzU⟩ =
        (⟨ϑ₁ t p.1.1, hA t p.1.2⟩, ⟨ϑ₂ t p.2.1, hB t p.2.2⟩) :=
      Prod.ext (Subtype.ext (hc_eq t ⟨z.1, hzU⟩).1) (Subtype.ext (hc_eq t ⟨z.1, hzU⟩).2)
    have hz₀_eq : c.symm (⟨ϑ₁ t p.1.1, hA t p.1.2⟩, ⟨ϑ₂ t p.2.1, hB t p.2.2⟩) =
        ⟨ϑ t z.1, hU t hzU⟩ := c.symm_apply_eq.mpr hcz.symm
    have hhit : contractiveHitTime ϑ (ϑ t z.1) = ⟨t.1⁻¹, inv_pos.mpr t.2⟩ := by
      rw [contractiveHitTime_ϑ ϑ hz_ne t,
        contractiveHitTime_of_norm_eq_one ϑ ((mem_cellLink_iff U _).mp z.2).2]
      ext; simp
    apply Subtype.ext; dsimp only; rw [hz₀_eq, hhit]; exact contractive_inv_act ϑ t z.1
  right_inv := fun ⟨x, y⟩ ↦ by
    let x' : A := ⟨x.1, ((mem_cellLink_iff A _).mp x.2).1⟩
    let z₀ := c.symm (x', y)
    have hx_ne : x.1 ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [((mem_cellLink_iff A _).mp x.2).2]; norm_num)
    let s := contractiveHitTime ϑ z₀.1
    have hcs : c ⟨ϑ s z₀.1, hU s z₀.2⟩ =
        (⟨ϑ₁ s x.1, hA s ((mem_cellLink_iff A _).mp x.2).1⟩, ⟨ϑ₂ s y.1, hB s y.2⟩) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · rw [(hc_eq s z₀).1]; have hcz1 : (c z₀).1.1 = x.1 := by simp [z₀, x']
        rw [hcz1]
      · rw [(hc_eq s z₀).2]; have hcz2 : (c z₀).2.1 = y.1 := by simp [z₀]
        rw [hcz2]
    have hs1 : contractiveHitTime ϑ₁ (ϑ₁ s x.1) = ⟨s.1⁻¹, inv_pos.mpr s.2⟩ := by
      rw [contractiveHitTime_ϑ ϑ₁ hx_ne s,
        contractiveHitTime_of_norm_eq_one ϑ₁ ((mem_cellLink_iff A _).mp x.2).2]
      ext; simp
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · dsimp only; rw [hcs]; dsimp only; rw [hs1]; exact contractive_inv_act ϑ₁ s x.1
    · dsimp only; rw [hcs]; dsimp only; rw [hs1]; exact contractive_inv_act ϑ₂ s y.1
  continuous_toFun := by
    have hc_cont := c.continuous.comp
      (continuous_subtype_val.subtype_mk _ :
        Continuous (fun z : cellLink U ↦ (⟨z.1, ((mem_cellLink_iff U _).mp z.2).1⟩ : U)))
    have hp1_ne : ∀ z : cellLink U, (c ⟨z.1, ((mem_cellLink_iff U _).mp z.2).1⟩).1.1 ≠ 0 :=
      fun z h0 ↦ hA0 (h0 ▸ (c _).1.2)
    have ht_cont : Continuous (fun z : cellLink U ↦
        contractiveHitTime ϑ₁ (c ⟨z.1, ((mem_cellLink_iff U _).mp z.2).1⟩).1.1) :=
      Continuous.subtype_mk ((continuousOn_contractiveHitTime ϑ₁).comp_continuous
        (continuous_subtype_val.comp (continuous_fst.comp hc_cont)) hp1_ne) _
    exact Continuous.prodMk
      (Continuous.subtype_mk (IsContractiveFlow.continuous_act.comp
        (ht_cont.prodMk (continuous_subtype_val.comp (continuous_fst.comp hc_cont)))) _)
      (Continuous.subtype_mk (IsContractiveFlow.continuous_act.comp
        (ht_cont.prodMk (continuous_subtype_val.comp (continuous_snd.comp hc_cont)))) _)
  continuous_invFun := by
    let z₀_fn : cellLink A × B → U :=
      fun p ↦ c.symm (⟨p.1.1, ((mem_cellLink_iff A _).mp p.1.2).1⟩, p.2)
    have hz₀_cont : Continuous z₀_fn := c.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk continuous_snd)
    have hz₀_ne : ∀ p : cellLink A × B, (z₀_fn p).1 ≠ 0 := fun p ↦
      linkStratified_preimage_ne_zero ϑ ϑ₁ ϑ₂ hU c hc_eq
        (fun h0 ↦ hA0 (h0 ▸ ((mem_cellLink_iff A _).mp p.1.2).1)) p.2
    have hs_cont : Continuous (fun p : cellLink A × B ↦ contractiveHitTime ϑ (z₀_fn p).1) :=
      Continuous.subtype_mk ((continuousOn_contractiveHitTime ϑ).comp_continuous
        (continuous_subtype_val.comp hz₀_cont) hz₀_ne) _
    exact Continuous.subtype_mk (IsContractiveFlow.continuous_act.comp
      (hs_cont.prodMk (continuous_subtype_val.comp hz₀_cont))) _

/-- Stratification compatibility of `linkStratifiedHomeomorph`: if `c` matches `U' ⊆ U` with
`A × B'` for a `ϑ₂`-invariant `B' ⊆ B`, then `linkStratifiedHomeomorph` maps `cellLink U'` onto
`cellLink A × B'`. -/
theorem linkStratifiedHomeomorph_mem_iff
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (ϑ₁ : Set.Ioi (0 : ℝ) → E₁ → E₁) [IsContractiveFlow ϑ₁]
    (ϑ₂ : Set.Ioi (0 : ℝ) → E₂ → E₂) [IsContractiveFlow ϑ₂]
    (U : Set E) (A : Set E₁) (B : Set E₂)
    (hU : ∀ (t : Set.Ioi (0 : ℝ)) {z : E}, z ∈ U → ϑ t z ∈ U)
    (hA : ∀ (t : Set.Ioi (0 : ℝ)) {x : E₁}, x ∈ A → ϑ₁ t x ∈ A)
    (hB : ∀ (t : Set.Ioi (0 : ℝ)) {y : E₂}, y ∈ B → ϑ₂ t y ∈ B)
    (hA0 : (0 : E₁) ∉ A) (c : U ≃ₜ A × B)
    (hc_eq : ∀ (t : Set.Ioi (0 : ℝ)) (z : U),
      ((c ⟨ϑ t z.1, hU t z.2⟩).1 : E₁) = ϑ₁ t (c z).1.1 ∧
      ((c ⟨ϑ t z.1, hU t z.2⟩).2 : E₂) = ϑ₂ t (c z).2.1)
    {U' : Set E} {B' : Set E₂} (hU'B' : ∀ z : U, z.1 ∈ U' ↔ (c z).2.1 ∈ B')
    (hB'_inv : ∀ (t : Set.Ioi (0 : ℝ)) {y : E₂}, y ∈ B' ↔ ϑ₂ t y ∈ B')
    (z : cellLink U) :
    z.1 ∈ cellLink U' ↔
      ((linkStratifiedHomeomorph ϑ ϑ₁ ϑ₂ U A B hU hA hB hA0 c hc_eq z).2 : E₂) ∈ B' := by
  have hzU : z.1 ∈ U := ((mem_cellLink_iff U _).mp z.2).1
  have hznorm : ‖z.1‖ = 1 := ((mem_cellLink_iff U _).mp z.2).2
  rw [mem_cellLink_iff, and_iff_left hznorm, hU'B' ⟨z.1, hzU⟩]
  exact hB'_inv _

end ContractiveFlowAPI

private def ioiSegmentPath (a b : Set.Ioi (0 : ℝ)) : Path a b where
  toFun s := ⟨(1 - s.1) * a.1 + s.1 * b.1, Set.mem_Ioi.mpr <| by
    have ha : 0 < a.1 := Set.mem_Ioi.mp a.2; have hb : 0 < b.1 := Set.mem_Ioi.mp b.2
    have hs0 : 0 ≤ (s : ℝ) := s.2.1; have hs1 : (s : ℝ) ≤ 1 := s.2.2
    rcases eq_or_lt_of_le hs0 with h0 | h0 <;> nlinarith⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := by ext; simp
  target' := by ext; simp

/-- **Cancellation of `(0, ∞)`**: if `A × (0, ∞) ≃ₜ (0, ∞)`, then `A` is a singleton
(`Unique A`). -/
theorem unique_of_homeomorph_prod_Ioi {A : Type*} [TopologicalSpace A]
    (e : A × Set.Ioi (0 : ℝ) ≃ₜ Set.Ioi (0 : ℝ)) : Nonempty (Unique A) := by
  let a₀ : A := (e.symm ⟨1, zero_lt_one⟩).1
  have hsub : Subsingleton A := ⟨fun a₁ a₂ ↦ by
    by_contra hne
    have hIoi_pc : PathConnectedSpace (Set.Ioi (0 : ℝ)) :=
      isPathConnected_iff_pathConnectedSpace.mp ((convex_Ioi (0 : ℝ)).isPathConnected nonempty_Ioi)
    have hA_pc : PathConnectedSpace A := by
      have huniv : (Prod.fst ∘ e.symm) '' Set.univ = Set.univ := by
        ext a; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e (a, ⟨1, zero_lt_one⟩), trivial, by simp⟩⟩
      exact pathConnectedSpace_iff_univ.mpr <| huniv ▸
        isPathConnected_univ.image' (continuous_fst.comp e.symm.continuous).continuousOn
    let p₀ : A × Set.Ioi (0 : ℝ) := (a₁, ⟨1, zero_lt_one⟩)
    let S : Set (A × Set.Ioi (0 : ℝ)) := {p₀}ᶜ
    let base : A × Set.Ioi (0 : ℝ) := (a₂, ⟨1, zero_lt_one⟩)
    let two : Set.Ioi (0 : ℝ) := ⟨2, two_pos⟩
    have hbase : base ∈ S := fun h ↦ hne (congrArg Prod.fst h).symm
    have hsub_base : ∀ {q : A × Set.Ioi (0 : ℝ)}, q ∈ S → JoinedIn S q base := fun {q} hq ↦ by
      rcases q with ⟨a, t⟩
      by_cases ha : a = a₁
      · have htne : (t : ℝ) ≠ 1 := fun h1 ↦ hq (Prod.ext ha (Subtype.ext h1))
        let r : Set.Ioi (0 : ℝ) :=
          ⟨if (t : ℝ) < 1 then 1 / 2 else 2, Set.mem_Ioi.mpr (by split_ifs <;> norm_num)⟩
        have hjoined_t : JoinedIn S (a, t) (a, r) := by
          dsimp only [r]; split_ifs with hlt
          · refine ⟨(Path.refl a).prod (ioiSegmentPath t ⟨1 / 2, by norm_num⟩), fun s heq ↦ ?_⟩
            have hs0 : 0 ≤ (s : ℝ) := s.2.1; have hs1 : (s : ℝ) ≤ 1 := s.2.2
            have hlt' : (1 - (s : ℝ)) * t.1 + (s : ℝ) * (1 / 2) < 1 := by
              rcases eq_or_lt_of_le hs0 with h0 | h0 <;> nlinarith
            have h1 : (1 - (s : ℝ)) * t.1 + (s : ℝ) * (1 / 2) = 1 :=
              congrArg (fun p : A × Set.Ioi (0 : ℝ) ↦ p.2.1) heq
            linarith
          · have hgt : 1 < (t : ℝ) := lt_of_le_of_ne (not_lt.mp hlt) htne.symm
            refine ⟨(Path.refl a).prod (ioiSegmentPath t two), fun s heq ↦ ?_⟩
            have hs0 : 0 ≤ (s : ℝ) := s.2.1; have hs1 : (s : ℝ) ≤ 1 := s.2.2
            have hgt' : 1 < (1 - (s : ℝ)) * t.1 + (s : ℝ) * 2 := by
              rcases eq_or_lt_of_le hs0 with h0 | h0 <;> nlinarith
            have h1 : (1 - (s : ℝ)) * t.1 + (s : ℝ) * 2 = 1 :=
              congrArg (fun p : A × Set.Ioi (0 : ℝ) ↦ p.2.1) heq
            linarith
        have hr1 : r.1 ≠ 1 := by dsimp [r]; split_ifs <;> norm_num
        have hjoined_A : JoinedIn S (a, r) (a₂, r) :=
          ⟨(PathConnectedSpace.somePath a a₂).prod (Path.refl r),
            fun s heq ↦ hr1 (congrArg (fun p : A × Set.Ioi (0 : ℝ) ↦ p.2.1) heq)⟩
        have hjoined_2 : JoinedIn S (a₂, r) base :=
          ⟨(Path.refl a₂).prod (ioiSegmentPath r ⟨1, zero_lt_one⟩),
            fun s heq ↦ hne (congrArg Prod.fst heq).symm⟩
        exact (hjoined_t.trans hjoined_A).trans hjoined_2
      · have h1 : JoinedIn S (a, t) (a, two) :=
          ⟨(Path.refl a).prod (ioiSegmentPath t two), fun s heq ↦ ha (congrArg Prod.fst heq)⟩
        have h2 : JoinedIn S (a, two) (a₂, two) :=
          ⟨(PathConnectedSpace.somePath a a₂).prod (Path.refl two), fun s heq ↦ by
            have h21 := congrArg (fun p : A × Set.Ioi (0 : ℝ) ↦ p.2.1) heq
            norm_num [two] at h21⟩
        have h3 : JoinedIn S (a₂, two) base :=
          ⟨(Path.refl a₂).prod (ioiSegmentPath two ⟨1, zero_lt_one⟩),
            fun s heq ↦ hne (congrArg Prod.fst heq).symm⟩
        exact (h1.trans h2).trans h3
    have hS_conn : IsConnected S :=
      IsPathConnected.isConnected ⟨base, hbase, fun _ hq ↦ (hsub_base hq).symm⟩
    let x₀ : Set.Ioi (0 : ℝ) := e p₀
    have hx₀ : 0 < x₀.1 := Set.mem_Ioi.mp x₀.2
    have himg : e '' S = {x₀}ᶜ := by
      ext y; simp only [mem_image, mem_compl_iff, mem_singleton_iff, S]
      exact ⟨fun ⟨p, hp, hpe⟩ heq ↦ hp (e.injective (hpe.trans heq)),
        fun hy ↦ ⟨e.symm y, fun hp ↦ hy (e.symm_apply_eq.mp hp), e.apply_symm_apply y⟩⟩
    have hconn : IsConnected ({x₀}ᶜ : Set (Set.Ioi (0 : ℝ))) :=
      himg ▸ hS_conn.image e e.continuous.continuousOn
    let U : Set (Set.Ioi (0 : ℝ)) := {y | y.1 < x₀.1}
    let V : Set (Set.Ioi (0 : ℝ)) := {y | x₀.1 < y.1}
    have hcov : ({x₀}ᶜ : Set (Set.Ioi (0 : ℝ))) ⊆ U ∪ V :=
      fun y hy ↦ lt_or_gt_of_ne fun h ↦ hy (Subtype.ext h)
    have hneU : (({x₀}ᶜ : Set (Set.Ioi (0 : ℝ))) ∩ U).Nonempty :=
      ⟨⟨x₀.1 / 2, Set.mem_Ioi.mpr (half_pos hx₀)⟩,
        fun h ↦ by have h' := congrArg Subtype.val h; change x₀.1 / 2 = x₀.1 at h'; linarith,
        by change x₀.1 / 2 < x₀.1; linarith⟩
    have hneV : (({x₀}ᶜ : Set (Set.Ioi (0 : ℝ))) ∩ V).Nonempty :=
      ⟨⟨x₀.1 + 1, Set.mem_Ioi.mpr (by linarith)⟩,
        fun h ↦ by have h' := congrArg Subtype.val h; change x₀.1 + 1 = x₀.1 at h'; linarith,
        by change x₀.1 < x₀.1 + 1; linarith⟩
    obtain ⟨y, _, hyU, hyV⟩ := hconn.isPreconnected U V
      ((isOpen_Iio (a := x₀.1)).preimage continuous_subtype_val)
      ((isOpen_Ioi (a := x₀.1)).preimage continuous_subtype_val) hcov hneU hneV
    exact lt_asymm (show y.1 < x₀.1 from hyU) (show x₀.1 < y.1 from hyV)⟩
  exact ⟨{ default := a₀, uniq := fun a ↦ Subsingleton.elim a a₀ }⟩

section ConeLinkHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (ϑ : Set.Ioi (0 : ℝ) → E → E) [IsContractiveFlow ϑ]

@[simp, grind =]
theorem contractiveConeHomeomorph_isApex_iff (S : Set E)
    (hinv : ∀ (t : Set.Ioi (0 : ℝ)) {x : E}, x ∈ S → ϑ t x ∈ S)
    (h0S : (0 : E) ∈ S) [CompactSpace (cellLink S)] (hne : (cellLink S).Nonempty) (y : S) :
    OpenCone.isApex (contractiveConeHomeomorph ϑ S hinv h0S hne y) ↔ y.1 = 0 := by
  refine ⟨fun h ↦ ?_, fun hy ↦ (Subtype.ext hy : y = ⟨0, h0S⟩) ▸
    contractiveConeHomeomorph_zero ϑ S hinv h0S hne⟩
  by_contra hy0
  rw [contractiveConeHomeomorph_ne_zero ϑ S hinv h0S hne hy0] at h
  exact inv_ne_zero (ne_of_gt (Set.mem_Ioi.mp (contractiveHitTime ϑ y.1).2))
    (congrArg NNReal.toReal ((OpenCone.isApex_mk_iff _ _).mp h))

/-- Stratum membership characterization for `contractiveConeHomeomorph`: a `ϑ`-invariant subset
`S' ⊆ S` with `0 ∉ S'` corresponds to `OpenCone.mk u t` with `t > 0` and `u ∈ cellLink S'`. -/
theorem contractiveConeHomeomorph_mem_iff (S : Set E)
    (hinv : ∀ (t : Set.Ioi (0 : ℝ)) {x : E}, x ∈ S → ϑ t x ∈ S)
    (h0S : (0 : E) ∈ S) [CompactSpace (cellLink S)] (hne : (cellLink S).Nonempty)
    {S' : Set E} (hS'0 : (0 : E) ∉ S')
    (hS'_inv : ∀ (t : Set.Ioi (0 : ℝ)) {x : E}, x ∈ S' ↔ ϑ t x ∈ S') (y : S) :
    y.1 ∈ S' ↔ ∃ (u : cellLink S) (t : Set.Ioi (0 : ℝ)),
      contractiveConeHomeomorph ϑ S hinv h0S hne y =
        OpenCone.mk u ⟨t.1, le_of_lt (Set.mem_Ioi.mp t.2)⟩ ∧ u.1 ∈ cellLink S' := by
  constructor
  · intro hyS'
    have hy0 : y.1 ≠ 0 := fun h0 ↦ hS'0 (h0 ▸ hyS')
    refine ⟨⟨ϑ (contractiveHitTime ϑ y.1) y.1,
        (mem_cellLink_iff S _).mpr ⟨hinv _ y.2, norm_ϑ_contractiveHitTime ϑ hy0⟩⟩,
      ⟨(contractiveHitTime ϑ y.1).1⁻¹, inv_pos.mpr (contractiveHitTime ϑ y.1).2⟩,
      contractiveConeHomeomorph_ne_zero ϑ S hinv h0S hne hy0,
      (mem_cellLink_iff S' _).mpr ⟨(hS'_inv _).mp hyS', norm_ϑ_contractiveHitTime ϑ hy0⟩⟩
  · rintro ⟨u, t, heq, huS'⟩
    have htpos : 0 < t.1 := Set.mem_Ioi.mp t.2
    by_cases hy0 : y.1 = 0
    · have hapex := (contractiveConeHomeomorph_isApex_iff ϑ S hinv h0S hne y).mpr hy0
      rw [heq] at hapex
      exact (ne_of_gt htpos (congrArg NNReal.toReal ((OpenCone.isApex_mk_iff _ _).mp hapex))).elim
    · rw [contractiveConeHomeomorph_ne_zero ϑ S hinv h0S hne hy0] at heq
      rcases OpenCone.mk_eq_mk_iff.mp heq with ⟨hu_eq, _⟩ | ⟨_, ht0⟩
      · have hmem : ϑ (contractiveHitTime ϑ y.1) y.1 ∈ S' := by
          have : ϑ (contractiveHitTime ϑ y.1) y.1 = u.1 := congrArg Subtype.val hu_eq
          rw [this]; exact ((mem_cellLink_iff S' _).mp huS').1
        exact (hS'_inv (contractiveHitTime ϑ y.1)).mpr hmem
      · exact (ne_of_gt htpos (congrArg NNReal.toReal ht0)).elim

end ConeLinkHelpers

/-- **Stratified cone decomposition of links**:
`cellLink U ≃ₜ cellLink A × OpenCone (cellLink B)`. -/
def linkStratifiedConeHomeomorph
    {E E₁ E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (ϑ : Set.Ioi (0 : ℝ) → E → E) [IsContractiveFlow ϑ]
    (ϑ₁ : Set.Ioi (0 : ℝ) → E₁ → E₁) [IsContractiveFlow ϑ₁]
    (ϑ₂ : Set.Ioi (0 : ℝ) → E₂ → E₂) [IsContractiveFlow ϑ₂]
    (U : Set E) (A : Set E₁) (B : Set E₂)
    (hU : ∀ (t : Set.Ioi (0 : ℝ)) {z : E}, z ∈ U → ϑ t z ∈ U)
    (hA : ∀ (t : Set.Ioi (0 : ℝ)) {x : E₁}, x ∈ A → ϑ₁ t x ∈ A)
    (hB : ∀ (t : Set.Ioi (0 : ℝ)) {y : E₂}, y ∈ B → ϑ₂ t y ∈ B)
    (hA0 : (0 : E₁) ∉ A) (hB0 : (0 : E₂) ∈ B)
    [CompactSpace (cellLink B)] (hneB : (cellLink B).Nonempty)
    (c : U ≃ₜ A × B)
    (hc_eq : ∀ (t : Set.Ioi (0 : ℝ)) (z : U),
      ((c ⟨ϑ t z.1, hU t z.2⟩).1 : E₁) = ϑ₁ t (c z).1.1 ∧
      ((c ⟨ϑ t z.1, hU t z.2⟩).2 : E₂) = ϑ₂ t (c z).2.1) :
    cellLink U ≃ₜ cellLink A × OpenCone (cellLink B) :=
  (linkStratifiedHomeomorph ϑ ϑ₁ ϑ₂ U A B hU hA hB hA0 c hc_eq).trans
    ((Homeomorph.refl (cellLink A)).prodCongr
      (contractiveConeHomeomorph ϑ₂ B hB hB0 hneB))

/-- **Dimension-one positive-orthant link**: if a `ϑ`-invariant subset `S ⊆ E` with `0 ∉ S` is
homeomorphic to `(0, ∞)`, then `cellLink S` is a singleton (`Unique`) and homeomorphic to
`(0, ∞)⁰`. -/
theorem linkCellHomeomorphPosOrthant_of_dim_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ϑ : Set.Ioi (0 : ℝ) → E → E) [IsContractiveFlow ϑ]
    (S : Set E) (hinv : ∀ (t : Set.Ioi (0 : ℝ)) {x : E}, x ∈ S → ϑ t x ∈ S)
    (h0 : (0 : E) ∉ S) (hS : Nonempty (S ≃ₜ (Fin 1 → Set.Ioi (0 : ℝ)))) :
    Nonempty (Unique (cellLink S)) ∧
      Nonempty (cellLink S ≃ₜ (Fin 0 → Set.Ioi (0 : ℝ))) := by
  obtain ⟨eS⟩ := hS
  let e0 : {x : E // x ∈ S ∧ x ≠ 0} ≃ₜ S :=
    { toFun := fun x ↦ ⟨x.1, x.2.1⟩
      invFun := fun x ↦ ⟨x.1, x.2, fun hx ↦ h0 (hx ▸ x.2)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let eProd : cellLink S × Set.Ioi (0 : ℝ) ≃ₜ Set.Ioi (0 : ℝ) :=
    (contractiveProductHomeomorph ϑ S hinv).symm.trans
      (e0.trans (eS.trans (Homeomorph.funUnique (Fin 1) (Set.Ioi (0 : ℝ)))))
  obtain ⟨hUniq⟩ := unique_of_homeomorph_prod_Ioi eProd
  refine ⟨⟨hUniq⟩, ⟨?_⟩⟩
  exact
    { toFun := fun _ _ ↦ ⟨1, zero_lt_one⟩
      invFun := fun _ ↦ hUniq.default
      left_inv := fun x ↦ (hUniq.uniq x).symm
      right_inv := fun f ↦ funext fun i ↦ i.elim0
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

/-- **Positive-orthant link recognition for ranked strata**: for any `v' < w'` in a poset `P` with
rank `rk`, if each `ϑ`-invariant stratum `S a b` (`a < b`) is homeomorphic to
`(0, ∞)^{rk b - rk a}` and admits an equivariant product splitting `S a b ≃ₜ S a u × S u b` at an
intermediate element whenever `rk b - rk a ≥ 2`, then
`cellLink (S v' w') ≃ₜ (0, ∞)^{rk w' - rk v' - 1}`. -/
theorem linkCellHomeomorphPosOrthant
    {P : Type*} [PartialOrder P] (rk : P → ℤ)
    (hrk : ∀ {a b : P}, a < b → rk a < rk b)
    {E : P → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)]
    (ϑ : ∀ a, Set.Ioi (0 : ℝ) → E a → E a) [∀ a, IsContractiveFlow (ϑ a)]
    (S : ∀ a, P → Set (E a))
    (hinv : ∀ a b, a < b → ∀ (t : Set.Ioi (0 : ℝ)) {x : E a}, x ∈ S a b → ϑ a t x ∈ S a b)
    (h0 : ∀ a b, a < b → (0 : E a) ∉ S a b)
    (hS : ∀ a b, a < b → Nonempty (S a b ≃ₜ (Fin (rk b - rk a).toNat → Set.Ioi (0 : ℝ))))
    (hsplit : ∀ a b (hab : a < b), 2 ≤ rk b - rk a → ∃ u : P, a < u ∧ u < b ∧
      ∃ c : S a b ≃ₜ S a u × S u b, ∀ (t : Set.Ioi (0 : ℝ)) (z : S a b),
        ((c ⟨ϑ a t z.1, hinv a b hab t z.2⟩).1 : E a) = ϑ a t (c z).1.1 ∧
        ((c ⟨ϑ a t z.1, hinv a b hab t z.2⟩).2 : E u) = ϑ u t (c z).2.1)
    {v' w' : P} (hvw : v' < w') :
    Nonempty (cellLink (S v' w') ≃ₜ (Fin ((rk w' - rk v').toNat - 1) → Set.Ioi (0 : ℝ))) := by
  classical
  have hmain : ∀ (n : ℕ) (a b : P), a < b → (rk b - rk a).toNat = n →
      Nonempty (cellLink (S a b) ≃ₜ (Fin (n - 1) → Set.Ioi (0 : ℝ))) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hab hn
      have hpos : 0 < rk b - rk a := sub_pos.mpr (hrk hab)
      rcases Nat.lt_trichotomy n 1 with hlt | rfl | hgt
      · omega
      · have h1 : (rk b - rk a).toNat = 1 := hn
        obtain ⟨e⟩ := hS a b hab
        exact (linkCellHomeomorphPosOrthant_of_dim_one (ϑ a) (S a b) (hinv a b hab) (h0 a b hab)
          ⟨e.trans (Homeomorph.piCongrLeft (Y := fun _ ↦ Set.Ioi (0 : ℝ)) (finCongr h1))⟩).2
      · have hge2 : 2 ≤ rk b - rk a := by omega
        obtain ⟨u, hau, hub, c, hc_eq⟩ := hsplit a b hab hge2
        have h1 : (rk u - rk a).toNat < n := by have := hrk hau; have := hrk hub; omega
        obtain ⟨e_au⟩ := ih (rk u - rk a).toNat h1 a u hau rfl
        obtain ⟨e_ub⟩ := hS u b hub
        have hlink : cellLink (S a b) ≃ₜ cellLink (S a u) × S u b :=
          linkStratifiedHomeomorph (ϑ a) (ϑ a) (ϑ u) (S a b) (S a u) (S u b)
            (hinv a b hab) (hinv a u hau) (hinv u b hub) (h0 a u hau) c hc_eq
        have hdim : ((rk u - rk a).toNat - 1) + (rk b - rk u).toNat = n - 1 := by
          have := hrk hau; have := hrk hub; omega
        exact ⟨hlink.trans ((e_au.prodCongr e_ub).trans
          ((posOrthantProdHomeomorph _ _).trans
            (Homeomorph.piCongrLeft (Y := fun _ ↦ Set.Ioi (0 : ℝ)) (finCongr hdim))))⟩
  exact hmain (rk w' - rk v').toNat v' w' hvw rfl

end LinksOfStrata

end Topology
