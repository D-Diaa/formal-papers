module

public import Mathlib.Topology.MetricSpace.Kuratowski
public import PaperLib.Topology.MetricSpace.PointedGromovHausdorff

import Mathlib.Logic.Encodable.Pi

/-!
# The Pointed Gromov–Hausdorff Space $\mathbb{M}_{\mathrm{p}}$ and Gromov Precompactness

This module constructs the pointed Gromov–Hausdorff space `GromovHausdorff.PointedGHSpace`
($\mathbb{M}_{\mathrm{p}}$) of pointed isometry classes of proper pointed metric spaces realized
inside $\ell^\infty(\mathbb{N}, \mathbb{R})$ via the Kuratowski isometric embedding, establishes
its complete separable metric structure and density of finite rational pointed metric spaces,
proves Gromov's pointed precompactness theorem, and exhibits concrete unbounded separation and
convergence witnesses on $\mathbb{R}$.

## Main declarations

- `GromovHausdorff.PointedProperSubsets`: bundled proper subsets of $\ell^\infty(\mathbb{N},
  \mathbb{R})$ carrying a distinguished basepoint, with canonical `MetricSpace` and `ProperSpace`
  instances on the underlying carrier.
- `GromovHausdorff.PointedGHSpace`, `GromovHausdorff.PointedGHSpace.mk`,
  `GromovHausdorff.PointedGHSpace.mk_eq_mk_iff`: the pointed Gromov–Hausdorff space
  $\mathbb{M}_{\mathrm{p}}$ and its universal quotient projection from arbitrary proper pointed
  metric spaces `(X, x)`.
- `GromovHausdorff.PointedGHSpace.instMetricSpace`, `GromovHausdorff.PointedGHSpace.dist_mk`,
  `GromovHausdorff.PointedGHSpace.instCompleteSpace`: canonical complete metric structure on
  `PointedGHSpace` satisfying `dist (mk x) (mk y) = pointedGHDist x y`.
- `GromovHausdorff.RationalMetricMatrix`,
  `GromovHausdorff.PointedGHSpace.dense_rationalFinite`,
  `GromovHausdorff.PointedGHSpace.instSecondCountableTopology`,
  `GromovHausdorff.PointedGHSpace.instSeparableSpace`: density of finite pointed metric spaces with
  rational distances, second countability, and separability of $\mathbb{M}_{\mathrm{p}}$.
- `GromovHausdorff.PointedGHSpace.isCompact_closure_iff_totallyBounded`,
  `GromovHausdorff.PointedGHSpace.totallyBounded_iff_uniform_ball_cover`,
  `GromovHausdorff.PointedGHSpace.isCompact_closure_iff_uniform_ball_cover`: Gromov's pointed
  precompactness theorem characterizing precompactness and total boundedness in
  $(\mathbb{M}_{\mathrm{p}}, d_{\mathrm{pGH}})$ via uniform local finite ball coverings.
- `Metric.pointedGHDist_real_scaledInt_bounds`, `Metric.pointedGHDist_real_zero_eq_zero`,
  `Metric.pointedGHSpace_mk_real_eq`, `Metric.zeroIccNat`, `Metric.zeroIci`,
  `Metric.pointedGHDist_Icc_Ici_le`, `Metric.tendsto_pointedGHDist_Icc_Ici_zero`,
  `Metric.tendsto_pointedGHSpace_mk_Icc_Ici`: concrete pointed separation and unbounded convergence
  witnesses $(\mathbb{R}, 0)$ vs $(c\mathbb{Z}, 0)$, translation $(\mathbb{R}, 0) \simeq
  (\mathbb{R}, a)$, and $([0, n + 1], 0) \to ([0, \infty), 0)$.
-/

@[expose] public section

noncomputable section

open Set Filter TopologicalSpace Function Metric
open scoped Topology ENNReal lp

universe u v

namespace GromovHausdorff

local notation "ℓ_infty_ℝ" => lp (fun _ : ℕ ↦ ℝ) ∞

/-! ### Subsection 4b: The pointed Gromov–Hausdorff space `PointedGHSpace` -/

/-- Bundled proper pointed subsets `(S, z)` of `ℓ^∞(ℕ, ℝ)` serving as small-universe
representatives of proper pointed metric spaces. -/
structure PointedProperSubsets where
  /-- Underlying subset of `ℓ^∞(ℕ, ℝ)`. -/
  carrier : Set ℓ_infty_ℝ
  /-- Distinguished basepoint in `ℓ^∞(ℕ, ℝ)`. -/
  basepoint : ℓ_infty_ℝ
  /-- Membership of the distinguished basepoint in `carrier`. -/
  basepoint_mem : basepoint ∈ carrier
  /-- Properness of `carrier` with the induced subspace metric. -/
  properSpace : ProperSpace carrier

namespace PointedProperSubsets

/-- Underlying subtype carrier of `p : PointedProperSubsets`. -/
abbrev Carrier (p : PointedProperSubsets) : Type := p.carrier

/-- Canonical `ProperSpace` instance on `p.Carrier`. -/
instance instProperSpaceCarrier (p : PointedProperSubsets) : ProperSpace p.Carrier :=
  p.properSpace

/-- Distinguished basepoint of `p` viewed as an element of `p.Carrier`. -/
def pt (p : PointedProperSubsets) : p.Carrier := ⟨p.basepoint, p.basepoint_mem⟩

@[simp, grind =]
theorem coe_pt (p : PointedProperSubsets) : (p.pt : ℓ_infty_ℝ) = p.basepoint := rfl

/-- Default element `({0}, 0)` of `PointedProperSubsets`. -/
instance instInhabited : Inhabited PointedProperSubsets :=
  ⟨{ carrier := {0}
     basepoint := 0
     basepoint_mem := rfl
     properSpace := proper_of_compact }⟩

/-- Realization of any proper pointed metric space `(X, x)` inside `ℓ^∞(ℕ, ℝ)` via the Kuratowski
isometric embedding. -/
def ofProper {X : Type u} [MetricSpace X] [ProperSpace X] (x : X) : PointedProperSubsets :=
  let κ : X → ℓ_infty_ℝ := kuratowskiEmbedding X
  have hκ : Isometry κ := kuratowskiEmbedding.isometry X
  let e : X ≃ᵢ range κ := hκ.isometryEquivOnRange
  have hprop : ProperSpace (range κ) :=
    ⟨fun z r ↦ by
      have himg : (closedBall z r : Set (range κ)) = e '' closedBall (e.symm z) r := by
        rw [e.image_closedBall, e.apply_symm_apply]
      rw [himg]
      exact (isCompact_closedBall (e.symm z) r).image e.continuous⟩
  { carrier := range κ
    basepoint := κ x
    basepoint_mem := ⟨x, rfl⟩
    properSpace := hprop }

/-- Canonical pointed isometric equivalence `X ≃ᵢ (ofProper x).Carrier` sending `x` to `pt`. -/
def equivOfProper {X : Type u} [MetricSpace X] [ProperSpace X] (x : X) :
    X ≃ᵢ (ofProper x).Carrier :=
  (kuratowskiEmbedding.isometry X).isometryEquivOnRange

@[simp, grind =]
theorem equivOfProper_apply_basepoint {X : Type u} [MetricSpace X] [ProperSpace X] (x : X) :
    equivOfProper x x = (ofProper x).pt := rfl

/-- Equivalence relation on `PointedProperSubsets` identifying two subsets related by a pointed
surjective isometry. -/
def PointedIsomRel (p q : PointedProperSubsets) : Prop :=
  Nonempty {e : p.Carrier ≃ᵢ q.Carrier // e p.pt = q.pt}

@[simp, grind =]
theorem pointedIsomRel_iff (p q : PointedProperSubsets) :
    PointedIsomRel p q ↔ Nonempty {e : p.Carrier ≃ᵢ q.Carrier // e p.pt = q.pt} := Iff.rfl

/-- `PointedIsomRel` is an equivalence relation on `PointedProperSubsets`. -/
theorem equivalence_pointedIsomRel : Equivalence PointedIsomRel :=
  ⟨fun p ↦ ⟨⟨IsometryEquiv.refl p.Carrier, rfl⟩⟩,
   fun ⟨⟨e, he⟩⟩ ↦ ⟨⟨e.symm, by rw [← he, e.symm_apply_apply]⟩⟩,
   fun ⟨⟨e₁, he₁⟩⟩ ⟨⟨e₂, he₂⟩⟩ ↦ ⟨⟨e₁.trans e₂, by simp [he₁, he₂]⟩⟩⟩

/-- Setoid on `PointedProperSubsets` by pointed isometric equivalence. -/
instance instSetoid : Setoid PointedProperSubsets :=
  ⟨PointedIsomRel, equivalence_pointedIsomRel⟩

end PointedProperSubsets

/-- The pointed Gromov–Hausdorff space $\mathbb{M}_{\mathrm{p}}$ of pointed isometry classes of
proper pointed metric spaces. -/
def PointedGHSpace : Type := Quotient PointedProperSubsets.instSetoid

namespace PointedGHSpace

/-- Default point `[{0}, 0]` of `PointedGHSpace`. -/
instance instInhabited : Inhabited PointedGHSpace := ⟨Quotient.mk'' default⟩

/-- Canonical quotient map sending any proper pointed metric space `(X, x)` (in any universe) to
its pointed isometry class in `PointedGHSpace`. -/
def mk {X : Type u} [MetricSpace X] [ProperSpace X] (x : X) : PointedGHSpace :=
  Quotient.mk'' (PointedProperSubsets.ofProper x)

/-- Representative carrier type of a class `p : PointedGHSpace`. -/
def Rep (p : PointedGHSpace) : Type := (Quotient.out p).Carrier

/-- Canonical `MetricSpace` instance on `p.Rep`. -/
instance instMetricSpaceRep (p : PointedGHSpace) : MetricSpace p.Rep :=
  inferInstanceAs (MetricSpace (Quotient.out p).Carrier)

/-- Canonical `ProperSpace` instance on `p.Rep`. -/
instance instProperSpaceRep (p : PointedGHSpace) : ProperSpace p.Rep :=
  (Quotient.out p).properSpace

/-- Distinguished basepoint of the representative space `p.Rep`. -/
def repPt (p : PointedGHSpace) : p.Rep := (Quotient.out p).pt

/-- Two proper pointed metric spaces map to the same point in `PointedGHSpace` if and only if
there exists a pointed surjective isometry between them. -/
theorem mk_eq_mk_iff {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X]
    [MetricSpace Y] [ProperSpace Y] (x : X) (y : Y) :
    mk x = mk y ↔ Nonempty {e : X ≃ᵢ Y // e x = y} := by
  change Quotient.mk'' (PointedProperSubsets.ofProper x) =
      Quotient.mk'' (PointedProperSubsets.ofProper y) ↔ _
  rw [Quotient.eq'']
  refine ⟨fun ⟨⟨e, he⟩⟩ ↦ ?_, fun ⟨⟨e, he⟩⟩ ↦ ?_⟩
  · let ex := PointedProperSubsets.equivOfProper x
    let ey := PointedProperSubsets.equivOfProper y
    refine ⟨⟨(ex.trans e).trans ey.symm, ?_⟩⟩
    change ey.symm (e (ex x)) = y
    rw [PointedProperSubsets.equivOfProper_apply_basepoint, he,
      ← PointedProperSubsets.equivOfProper_apply_basepoint y, ey.symm_apply_apply]
  · let ex := PointedProperSubsets.equivOfProper x
    let ey := PointedProperSubsets.equivOfProper y
    refine ⟨⟨(ex.symm.trans e).trans ey, ?_⟩⟩
    change ey (e (ex.symm (ex x))) = ey y
    rw [ex.symm_apply_apply, he]

/-- Applying `PointedGHSpace.mk` to the representative `(p.Rep, p.repPt)` recovers `p`. -/
@[simp]
theorem mk_repPt (p : PointedGHSpace) : mk p.repPt = p := by
  have hrel : PointedProperSubsets.PointedIsomRel
      (PointedProperSubsets.ofProper p.repPt) (Quotient.out p) :=
    ⟨⟨(PointedProperSubsets.equivOfProper p.repPt).symm, by
      change (PointedProperSubsets.equivOfProper p.repPt).symm
        (PointedProperSubsets.equivOfProper p.repPt p.repPt) = p.repPt
      exact (PointedProperSubsets.equivOfProper p.repPt).symm_apply_apply _⟩⟩
  exact (Quotient.eq''.2 hrel).trans (Quotient.out_eq p)

/-- Canonical `MetricSpace` structure on `PointedGHSpace` induced by `Metric.pointedGHDist`. -/
instance instMetricSpace : MetricSpace PointedGHSpace where
  dist := Quotient.lift₂ (fun p q : PointedProperSubsets ↦ pointedGHDist p.pt q.pt)
    fun p₁ q₁ p₂ q₂ ⟨⟨ep, hep⟩⟩ ⟨⟨eqv, heq⟩⟩ ↦ by
      rw [← hep, ← heq]
      exact (pointedGHDist_congr ep eqv p₁.pt q₁.pt).symm
  dist_self := Quotient.ind fun p ↦ pointedGHDist_self p.pt
  dist_comm := Quotient.ind₂ fun p q ↦ pointedGHDist_comm p.pt q.pt
  dist_triangle {a b c} := by
    induction a using Quotient.ind; rename_i p
    induction b using Quotient.ind; rename_i q
    induction c using Quotient.ind; rename_i r
    exact pointedGHDist_triangle p.pt q.pt r.pt
  eq_of_dist_eq_zero {a b} := by
    induction a using Quotient.ind; rename_i p
    induction b using Quotient.ind; rename_i q
    intro h
    exact Quotient.sound
      ((pointedGHDist_eq_zero_iff_nonempty_pointed_isometryEquiv p.pt q.pt).1 h)

/-- `PointedGHSpace.mk` preserves `Metric.pointedGHDist` on proper pointed metric spaces. -/
@[simp, grind =]
theorem dist_mk {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X]
    [MetricSpace Y] [ProperSpace Y] (x : X) (y : Y) :
    dist (mk x) (mk y) = pointedGHDist x y := by
  change pointedGHDist (PointedProperSubsets.ofProper x).pt
    (PointedProperSubsets.ofProper y).pt = pointedGHDist x y
  rw [← PointedProperSubsets.equivOfProper_apply_basepoint x,
    ← PointedProperSubsets.equivOfProper_apply_basepoint y]
  exact pointedGHDist_congr (PointedProperSubsets.equivOfProper x)
    (PointedProperSubsets.equivOfProper y) x y

/-- Distance in `PointedGHSpace` equals `pointedGHDist` between representatives. -/
theorem dist_eq_pointedGHDist_repPt (p q : PointedGHSpace) :
    dist p q = pointedGHDist p.repPt q.repPt := by
  conv_lhs => rw [← mk_repPt p, ← mk_repPt q, dist_mk]

/-- Every distance in `PointedGHSpace` is at most `1 / 2`. -/
theorem dist_le_half (p q : PointedGHSpace) : dist p q ≤ 1 / 2 := by
  rw [dist_eq_pointedGHDist_repPt]; exact pointedGHDist_le_half _ _

/-- Completeness of the pointed Gromov–Hausdorff space `PointedGHSpace`. -/
instance instCompleteSpace : CompleteSpace PointedGHSpace :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        pointedGHDist (u m).repPt (u n).repPt < ε := fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      exact ⟨N, fun m hm n hn ↦ by simpa [dist_eq_pointedGHDist_repPt] using hN m hm n hn⟩
    obtain ⟨L, instL, hcompL, zL, -, hlim⟩ :=
      exists_complete_limit_of_pointedGHDist_cauchy (fun n ↦ (u n).repPt) hcauchy
    let _ : MetricSpace L := instL
    have : CompleteSpace L := hcompL
    have : ProperSpace L :=
      properSpace_of_tendsto_pointedGHDist_zero (fun n ↦ (u n).repPt) zL hlim
    refine ⟨mk zL, tendsto_iff_dist_tendsto_zero.2 ?_⟩
    have heq : (fun n ↦ dist (u n) (mk zL)) = fun n ↦ pointedGHDist (u n).repPt zL :=
      funext fun n ↦ by conv_lhs => rw [← mk_repPt (u n), dist_mk]
    rwa [heq]

end PointedGHSpace

/-! ### Finite rational metric matrices, separability, and Gromov's precompactness theorem -/

/-- Bundled symmetric positive-off-diagonal rational metric matrix on `Fin (m + 1)` (with basepoint
`0 : Fin (m + 1)`). -/
structure RationalMetricMatrix (m : ℕ) where
  /-- Rational distance matrix entries on `Fin (m + 1)`. -/
   entry : Fin (m + 1) → Fin (m + 1) → ℚ
  /-- Zero diagonal. -/
  diag_zero : ∀ i, entry i i = 0
  /-- Symmetry. -/
  symm : ∀ i j, entry i j = entry j i
  /-- Strict positivity off the diagonal. -/
  pos_of_ne : ∀ {i j}, i ≠ j → 0 < entry i j
  /-- Rational triangle inequality. -/
  triangle : ∀ i j k, entry i k ≤ entry i j + entry j k

namespace RationalMetricMatrix

/-- Underlying finite carrier type `Fin (m + 1)` equipped with the rational metric `M`. -/
structure Space {m : ℕ} (M : RationalMetricMatrix m) where
  /-- Underlying index in `Fin (m + 1)`. -/
  val : Fin (m + 1)
  deriving DecidableEq

/-- Canonical `Fintype` instance on `M.Space`. -/
instance instFintype {m : ℕ} (M : RationalMetricMatrix m) : Fintype M.Space :=
  Fintype.ofEquiv (Fin (m + 1)) ⟨Space.mk, Space.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

/-- Distinguished basepoint `0` in `M.Space`. -/
def basepoint {m : ℕ} (M : RationalMetricMatrix m) : M.Space := ⟨0⟩

/-- Canonical `MetricSpace` structure on `M.Space` with real distances `(M.entry i j : ℝ)`. -/
instance instMetricSpace {m : ℕ} (M : RationalMetricMatrix m) : MetricSpace M.Space where
  dist a b := (M.entry a.val b.val : ℝ)
  dist_self a := by simp [M.diag_zero]
  dist_comm a b := by simp [M.symm]
  dist_triangle a b c := by exact_mod_cast M.triangle a.val b.val c.val
  eq_of_dist_eq_zero {a b} h := by
    by_contra hne
    have hne' : a.val ≠ b.val := fun hv ↦ hne (by cases a; cases b; congr)
    have hpos : (0 : ℝ) < (M.entry a.val b.val : ℝ) := by exact_mod_cast M.pos_of_ne hne'
    linarith [h]

@[simp, grind =]
theorem dist_eq {m : ℕ} (M : RationalMetricMatrix m) (a b : M.Space) :
    dist a b = (M.entry a.val b.val : ℝ) := rfl

/-- Finite spaces `M.Space` are compact and hence `ProperSpace`. -/
instance instProperSpace {m : ℕ} (M : RationalMetricMatrix m) : ProperSpace M.Space :=
  proper_of_compact

/-- Point in `PointedGHSpace` represented by `(M.Space, M.basepoint)`. -/
def toPointedGHSpace {m : ℕ} (M : RationalMetricMatrix m) : PointedGHSpace :=
  PointedGHSpace.mk M.basepoint

end RationalMetricMatrix

private theorem countable_rationalMetricMatrix (m : ℕ) : Countable (RationalMetricMatrix m) :=
  Function.Injective.countable (f := fun M : RationalMetricMatrix m ↦ M.entry)
    fun M₁ M₂ h ↦ by cases M₁; cases M₂; congr

/-- Construction of a `RationalMetricMatrix m` approximating a finite tuple `w : Fin (m + 1) → X`
with `w 0 = x` within additive error `δ / 2`, yielding `pointedGHDist ≤ 4 * δ` when `w` is a
`δ`-cover of `closedBall x (1 / δ)`. -/
private theorem exists_rationalMetricMatrix_pointedGHDist_le {X : Type u} [MetricSpace X]
    {x : X} {m : ℕ} (w : Fin (m + 1) → X) (hw0 : w 0 = x)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hcov : closedBall x (1 / δ) ⊆ ⋃ i : Fin (m + 1), closedBall (w i) δ)
    (q_raw : Fin (m + 1) → Fin (m + 1) → ℚ)
    (hq_lo : ∀ i j, dist (w i) (w j) ≤ (q_raw i j : ℝ))
    (hq_hi : ∀ i j, (q_raw i j : ℝ) ≤ dist (w i) (w j) + δ / 4)
    (δ_rat : ℚ) (hδ_rat_pos : 0 < δ_rat) (hδ_rat_le : (δ_rat : ℝ) ≤ δ / 4)
    (hδ_rat_err : ∀ i j, (q_raw i j : ℝ) - dist (w i) (w j) ≤ (δ_rat : ℝ)) :
    ∃ M : RationalMetricMatrix m,
      (∀ i j, M.entry i j = if i = j then 0 else (q_raw i j + q_raw j i) / 2 + δ_rat) ∧
      pointedGHDist M.basepoint x ≤ 4 * δ := by
  let entry : Fin (m + 1) → Fin (m + 1) → ℚ := fun i j ↦
    if i = j then 0 else (q_raw i j + q_raw j i) / 2 + δ_rat
  have hnonneg_q : ∀ i j, (0 : ℚ) ≤ q_raw i j := fun i j ↦ by
    exact_mod_cast dist_nonneg.trans (hq_lo i j)
  let M : RationalMetricMatrix m :=
    { entry := entry
      diag_zero := fun i ↦ by simp [entry]
      symm := fun i j ↦ by
        by_cases hij : i = j
        · subst hij; rfl
        · have hji : j ≠ i := Ne.symm hij
          simp only [entry, hij, hji, ↓reduceIte]; ring
      pos_of_ne := fun {i j} hij ↦ by
        simp only [entry, hij, ↓reduceIte]
        have := hnonneg_q i j; have := hnonneg_q j i
        linarith
      triangle := fun i j k ↦ by
        by_cases hik : i = k
        · subst hik; simp only [entry, ↓reduceIte]
          by_cases hij : i = j
          · subst hij; simp
          · have hji : j ≠ i := Ne.symm hij
            simp only [hij, hji, ↓reduceIte]
            linarith [hnonneg_q i j, hnonneg_q j i]
        · by_cases hij : i = j
          · subst hij; simp [entry, hik]
          · by_cases hjk : j = k
            · subst hjk; simp [entry, hik]
            · simp only [entry, hik, hij, hjk, ↓reduceIte]
              suffices hreal : ((q_raw i k + q_raw k i) / 2 + δ_rat : ℝ) ≤
                  ((q_raw i j + q_raw j i) / 2 + δ_rat : ℝ) +
                    ((q_raw j k + q_raw k j) / 2 + δ_rat : ℝ) by exact_mod_cast hreal
              have h1 := hδ_rat_err i k
              have h2 := hδ_rat_err k i
              have h3 := hq_lo i j; have h4 := hq_lo j i
              have h5 := hq_lo j k; have h6 := hq_lo k j
              have htri1 := dist_triangle (w i) (w j) (w k)
              have htri2 := dist_triangle (w k) (w j) (w i)
              linarith }
  have hM_dist : ∀ i j : Fin (m + 1), |((M.entry i j : ℝ)) - dist (w i) (w j)| ≤ δ / 2 :=
    fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simp only [M.diag_zero, Rat.cast_zero, dist_self, sub_zero, abs_zero]
        positivity
      · simp only [M, entry, hij, ↓reduceIte, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat]
        rw [abs_le]; constructor
        · linarith [hq_lo i j, hq_lo j i, dist_comm (w i) (w j),
            (show (0 : ℝ) < δ_rat by exact_mod_cast hδ_rat_pos)]
        · linarith [hq_hi i j, hq_hi j i, dist_comm (w i) (w j), hδ_rat_le]
  let f : M.Space → X := fun a ↦ w a.val
  have hf_eps : IsEpsIsometry (2 * δ) M.basepoint x f := by
    let _ : MeasurableSpace M.Space := borel M.Space; have : BorelSpace M.Space := ⟨rfl⟩
    let _ : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
    rw [isEpsIsometry_iff_measurable_domRestrict]
    have hmeas : Measurable ((closedBall M.basepoint (1 / (2 * δ))).domRestrict f) :=
      measurable_of_countable _
    refine ⟨by positivity, hmeas, hw0, fun a _ b _ ↦ ?_, fun u hu ↦ ?_⟩
    · rw [abs_sub_comm]
      exact (hM_dist a.val b.val).trans (by linarith)
    · have hu_1δ : u ∈ closedBall x (1 / δ) := by
        refine mem_closedBall.2 ((mem_closedBall.1 hu).trans ?_)
        have h1 : 1 / (2 * δ) - 2 * δ ≤ 1 / δ :=
          (sub_le_self _ (by positivity)).trans (one_div_le_one_div_of_le hδ0 (by linarith))
        exact h1
      obtain ⟨i, hui⟩ := mem_iUnion.1 (hcov hu_1δ)
      have hwi_x : dist (w i) x ≤ 1 / (2 * δ) - δ := by
        have htri := dist_triangle (w i) u x
        rw [dist_comm (w i) u] at htri
        linarith [mem_closedBall.1 hui, mem_closedBall.1 hu]
      have hi_ball : (⟨i⟩ : M.Space) ∈ closedBall M.basepoint (1 / (2 * δ)) := by
        rw [mem_closedBall, RationalMetricMatrix.dist_eq]
        change (M.entry i 0 : ℝ) ≤ 1 / (2 * δ)
        have hd0 := (abs_le.1 (hM_dist i 0)).2
        rw [hw0] at hd0; linarith
      exact mem_iUnion₂.2 ⟨⟨i⟩, hi_ball,
        mem_closedBall.2 ((mem_closedBall.1 hui).trans (by linarith))⟩
  exact ⟨M, fun _ _ ↦ rfl, (hf_eps.pointedGHDist_le).trans_eq (by ring)⟩

namespace PointedGHSpace

/-- The set of pointed isometry classes of finite pointed metric spaces with rational distances is
dense in `PointedGHSpace`. -/
theorem dense_rationalFinite :
    Dense (⋃ m : ℕ, range (RationalMetricMatrix.toPointedGHSpace (m := m))) := by
  refine Metric.dense_iff.2 fun p ε hε ↦ ?_
  let X := p.Rep; let x := p.repPt
  set δ : ℝ := min (ε / 5) (1 / 8)
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hK : IsCompact (closedBall x (1 / δ)) := isCompact_closedBall x (1 / δ)
  obtain ⟨t, htf, htcov⟩ :=
    Metric.totallyBounded_iff.1 hK.totallyBounded (δ / 2) (half_pos hδ0)
  classical
  let s : Finset X := insert x htf.toFinset
  have hxs : x ∈ s := Finset.mem_insert_self x _
  let m : ℕ := s.card - 1
  have hm_succ : m + 1 = s.card := Nat.sub_add_cancel (Finset.card_pos.2 ⟨x, hxs⟩)
  let eFin : Fin (m + 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hm_succ])).symm
  let i₀ : Fin (m + 1) := eFin.symm ⟨x, hxs⟩
  let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 i₀
  let w : Fin (m + 1) → X := fun i ↦ (eFin (σ i)).1
  have hw0 : w 0 = x := by simp [w, σ, i₀]
  have hw_surj : ∀ z ∈ s, ∃ i : Fin (m + 1), w i = z := fun z hz ↦
    ⟨σ.symm (eFin.symm ⟨z, hz⟩), by simp [w]⟩
  have hcov : closedBall x (1 / δ) ⊆ ⋃ i : Fin (m + 1), closedBall (w i) δ := fun u hu ↦ by
    obtain ⟨z, hzt, huz⟩ := mem_iUnion₂.1 (htcov hu)
    obtain ⟨i, rfl⟩ := hw_surj z (Finset.mem_insert_of_mem (htf.mem_toFinset.2 hzt))
    exact mem_iUnion.2 ⟨i, mem_closedBall.2 ((mem_ball.1 huz).le.trans (by linarith))⟩
  obtain ⟨δ_rat, hδ_rat_gt, hδ_rat_lt⟩ := exists_rat_btwn (x := δ / 8) (y := δ / 4) (by linarith)
  have hδ_rat_pos : 0 < δ_rat := by
    exact_mod_cast (show (0 : ℝ) < δ / 8 by positivity).trans hδ_rat_gt
  have hq_ex : ∀ i j : Fin (m + 1), ∃ q : ℚ,
      dist (w i) (w j) ≤ (q : ℝ) ∧ (q : ℝ) ≤ dist (w i) (w j) + (δ_rat : ℝ) := fun i j ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (x := dist (w i) (w j))
      (y := dist (w i) (w j) + (δ_rat : ℝ)) (by linarith)
    exact ⟨q, hq1.le, hq2.le⟩
  choose q_raw hq_lo hq_hi using hq_ex
  obtain ⟨M, -, hM_dist⟩ := exists_rationalMetricMatrix_pointedGHDist_le w hw0 hδ0 hcov q_raw
    (fun i j ↦ hq_lo i j) (fun i j ↦ (hq_hi i j).trans (by linarith)) δ_rat hδ_rat_pos
    hδ_rat_lt.le (fun i j ↦ by linarith [hq_hi i j])
  refine ⟨M.toPointedGHSpace, ?_, mem_iUnion.2 ⟨m, M, rfl⟩⟩
  rw [mem_ball]
  have hd_eq : dist M.toPointedGHSpace p = pointedGHDist M.basepoint x := by
    conv_lhs => rw [RationalMetricMatrix.toPointedGHSpace, ← mk_repPt p, dist_mk]
  rw [hd_eq]
  have h4δ : 4 * δ < ε := by linarith [min_le_left (ε / 5) (1 / 8)]
  exact hM_dist.trans_lt h4δ

/-- Separability of the pointed Gromov–Hausdorff space `PointedGHSpace`. -/
instance instSeparableSpace : SeparableSpace PointedGHSpace := by
  have hcnt : (⋃ m : ℕ, range (RationalMetricMatrix.toPointedGHSpace (m := m))).Countable :=
    countable_iUnion fun m ↦
      have := countable_rationalMetricMatrix m
      countable_range _
  exact ⟨_, hcnt, dense_rationalFinite⟩

/-- Second countability of the pointed Gromov–Hausdorff space `PointedGHSpace`. -/
instance instSecondCountableTopology : SecondCountableTopology PointedGHSpace :=
  UniformSpace.secondCountable_of_separable PointedGHSpace

/-- In `PointedGHSpace`, a subset `S` has compact closure if and only if `S` is totally bounded. -/
theorem isCompact_closure_iff_totallyBounded (S : Set PointedGHSpace) :
    IsCompact (closure S) ↔ TotallyBounded S :=
  ⟨fun h ↦ h.totallyBounded.subset subset_closure,
   fun h ↦ h.closure.isCompact_of_isClosed isClosed_closure⟩

/-- Gromov's pointed precompactness criterion in terms of total boundedness: `S ⊆ PointedGHSpace`
is totally bounded if and only if for every `r > 0` and `ε > 0` there exists `N : ℕ` such that
for every proper pointed metric space `(X, x)` (in universe `u`) with `mk x ∈ S`, `closedBall x r`
is covered by at most `N` closed `ε`-balls in `X`. -/
theorem totallyBounded_iff_uniform_ball_cover (S : Set PointedGHSpace) :
    TotallyBounded S ↔
      ∀ r > 0, ∀ ε > 0, ∃ N : ℕ, ∀ (X : Type u) [MetricSpace X] [ProperSpace X] (x : X),
        mk x ∈ S → ∃ F : Finset X, F.card ≤ N ∧
          closedBall x r ⊆ ⋃ w ∈ F, closedBall w ε := by
  refine ⟨fun htb r hr ε hε ↦ ?_, fun hcov ↦ ?_⟩
  · set δ : ℝ := min (min (ε / 8) (1 / 8)) (1 / (4 * (r + 1)))
    have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have hδhalf : δ ≤ 1 / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num)
    have hδη : δ ≤ ε / 8 := (min_le_left _ _).trans (min_le_left _ _)
    have hrad : r ≤ 1 / (2 * δ) - 2 * δ := by
      have h4r : 4 * (r + 1) ≤ 1 / δ := by
        have h4 := one_div_le_one_div_of_le hδ0 (min_le_right _ _)
        rwa [one_div_one_div] at h4
      have h2 : 1 / (2 * δ) = (1 / δ) / 2 := by ring
      linarith
    obtain ⟨t, htf, htcov⟩ := Metric.totallyBounded_iff.1 htb δ hδ0
    classical
    have hnet : ∀ q : PointedGHSpace, ∃ Fq : Finset q.Rep,
        (∀ v ∈ Fq, v ∈ closedBall q.repPt (1 / (2 * δ))) ∧
        closedBall q.repPt (1 / (2 * δ)) ⊆ ⋃ v ∈ Fq, closedBall v (ε / 2) := fun q ↦ by
      let B : Set q.Rep := closedBall q.repPt (1 / (2 * δ))
      have htbB : TotallyBounded (univ : Set B) := isCompact_univ.totallyBounded
      obtain ⟨u, huf, hucov⟩ := Metric.totallyBounded_iff.1 htbB (ε / 2) (half_pos hε)
      refine ⟨huf.toFinset.image Subtype.val, ?_, ?_⟩
      · intro v hv
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hv
        exact z.2
      · intro z hz
        obtain ⟨v, hvu, hzv⟩ := mem_iUnion₂.1 (hucov (mem_univ (⟨z, hz⟩ : B)))
        refine mem_iUnion₂.2
          ⟨v.1, Finset.mem_image_of_mem Subtype.val (huf.mem_toFinset.2 hvu), ?_⟩
        exact mem_closedBall.2 (Subtype.dist_eq ⟨z, hz⟩ v ▸ (mem_ball.1 hzv).le)
    choose Fq hFq_mem hFq_cov using hnet
    let N : ℕ := htf.toFinset.sup fun q ↦ (Fq q).card
    refine ⟨N, fun X _ _ x hxS ↦ ?_⟩
    obtain ⟨q, hqt, hqx⟩ := mem_iUnion₂.1 (htcov hxS)
    have hd_lt : pointedGHDist q.repPt x < δ := by
      rw [← dist_mk, mk_repPt, dist_comm]; exact mem_ball.1 hqx
    obtain ⟨f, -, hf_eps⟩ := exists_isEpsIsometry_of_pointedGHDist_lt hδ0 hδhalf hd_lt
    obtain ⟨-, -, -, hdist, hcov_f⟩ := hf_eps
    refine ⟨(Fq q).image f, (Finset.card_image_le).trans
      (Finset.le_sup (f := fun q ↦ (Fq q).card) (htf.mem_toFinset.2 hqt)), fun u hu ↦ ?_⟩
    have hu_cov : u ∈ closedBall x (1 / (2 * δ) - 2 * δ) :=
      mem_closedBall.2 ((mem_closedBall.1 hu).trans hrad)
    obtain ⟨w, hwB, huw⟩ := mem_iUnion₂.1 (hcov_f hu_cov)
    obtain ⟨v, hvFq, hwv⟩ := mem_iUnion₂.1 (hFq_cov q hwB)
    have hvB : v ∈ closedBall q.repPt (1 / (2 * δ)) := hFq_mem q v hvFq
    refine mem_iUnion₂.2 ⟨f v, Finset.mem_image_of_mem f hvFq, mem_closedBall.2 ?_⟩
    have htri := dist_triangle u (f w) (f v)
    have hfwv := (abs_le.1 (hdist w hwB v hvB)).2
    linarith [mem_closedBall.1 huw, mem_closedBall.1 hwv]
  · refine Metric.totallyBounded_iff.2 fun ε hε ↦ ?_
    set δ : ℝ := min (ε / 5) (1 / 8)
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    obtain ⟨N₀, hN₀⟩ := hcov (1 / δ) (by positivity) (δ / 2) (half_pos hδ0)
    obtain ⟨δ_rat, hδ_rat_gt, hδ_rat_lt⟩ := exists_rat_btwn (x := δ / 8) (y := δ / 4) (by linarith)
    have hδ_rat_pos : 0 < δ_rat := by
      exact_mod_cast (show (0 : ℝ) < δ / 8 by positivity).trans hδ_rat_gt
    have hδ_rat_posR : (0 : ℝ) < (δ_rat : ℝ) := by exact_mod_cast hδ_rat_pos
    let K : ℕ := ⌊(2 / δ) / (δ_rat : ℝ)⌋₊ + 1
    let Grid := Fin (N₀ + 1) → Fin (N₀ + 1) → Fin (K + 1)
    let entryOf : Grid → Fin (N₀ + 1) → Fin (N₀ + 1) → ℚ := fun k i j ↦
      if i = j then 0 else (((k i j : ℕ) : ℚ) * δ_rat + ((k j i : ℕ) : ℚ) * δ_rat) / 2 + δ_rat
    classical
    let pts : Set PointedGHSpace :=
      {p | ∃ k : Grid, ∃ M : RationalMetricMatrix N₀,
        M.entry = entryOf k ∧ p = M.toPointedGHSpace}
    have hpts_fin : pts.Finite := by
      let g : Grid → Option PointedGHSpace := fun k ↦
        if hk : ∃ M : RationalMetricMatrix N₀, M.entry = entryOf k then
          some (Classical.choose hk).toPointedGHSpace
        else none
      have hsub : pts ⊆ {p | ∃ k : Grid, g k = some p} := by
        rintro p ⟨k, M, hM, rfl⟩
        have hk : ∃ M' : RationalMetricMatrix N₀, M'.entry = entryOf k := ⟨M, hM⟩
        have hM_eq : Classical.choose hk = M := by
          have h1 : (Classical.choose hk).entry = M.entry :=
            (Classical.choose_spec hk).trans hM.symm
          cases hchoose : Classical.choose hk
          cases M
          rw [hchoose] at h1
          congr
        exact ⟨k, by simp [g, hk, hM_eq]⟩
      refine Finite.subset ?_ hsub
      exact (finite_range g).preimage fun _ _ _ _ h ↦ Option.some.inj h
    refine ⟨pts, hpts_fin, fun p hpS ↦ ?_⟩
    let X : Type u := ULift.{u} p.Rep
    let eX : p.Rep ≃ᵢ X :=
      { toEquiv := Equiv.ulift.symm
        isometry_toFun := fun _ _ ↦ rfl }
    have hpropX : ProperSpace X :=
      ⟨fun z r ↦ by
        have himg : (closedBall z r : Set X) = eX '' closedBall (eX.symm z) r := by
          rw [eX.image_closedBall, eX.apply_symm_apply]
        rw [himg]
        exact (isCompact_closedBall (eX.symm z) r).image eX.continuous⟩
    have hmkX : mk (eX p.repPt) = p := by
      have heq : mk (eX p.repPt) = mk p.repPt :=
        (mk_eq_mk_iff (eX p.repPt) p.repPt).2 ⟨⟨eX.symm, eX.symm_apply_apply _⟩⟩
      exact heq.trans (mk_repPt p)
    obtain ⟨F₀_lift, hF₀_card, hF₀_cov⟩ := hN₀ X (eX p.repPt) (hmkX.symm ▸ hpS)
    let F₀ : Finset p.Rep := F₀_lift.image eX.symm
    have hF₀_card' : F₀.card ≤ N₀ := Finset.card_image_le.trans hF₀_card
    have hF₀_cov' : closedBall p.repPt (1 / δ) ⊆ ⋃ z ∈ F₀, closedBall z (δ / 2) := fun u hu ↦ by
      have hu' : eX u ∈ closedBall (eX p.repPt) (1 / δ) := by
        rwa [mem_closedBall, eX.dist_eq]
      obtain ⟨z, hzF, huz⟩ := mem_iUnion₂.1 (hF₀_cov hu')
      refine mem_iUnion₂.2 ⟨eX.symm z, Finset.mem_image_of_mem eX.symm hzF, ?_⟩
      rw [mem_closedBall, ← eX.dist_eq, eX.apply_symm_apply]
      exact mem_closedBall.1 huz
    let F₁ : Finset p.Rep :=
      F₀.filter fun z ↦ (closedBall z (δ / 2) ∩ closedBall p.repPt (1 / δ)).Nonempty
    have hpick_ex : ∀ z : p.Rep,
        ∃ u : p.Rep, (closedBall z (δ / 2) ∩ closedBall p.repPt (1 / δ)).Nonempty →
          u ∈ closedBall z (δ / 2) ∩ closedBall p.repPt (1 / δ) := fun z ↦ by
      by_cases hne : (closedBall z (δ / 2) ∩ closedBall p.repPt (1 / δ)).Nonempty
      · exact ⟨hne.some, fun _ ↦ hne.some_mem⟩
      · exact ⟨p.repPt, fun h ↦ (hne h).elim⟩
    choose pick hpick using hpick_ex
    let F : Finset p.Rep := insert p.repPt (F₁.image pick)
    have hpF : p.repPt ∈ F := Finset.mem_insert_self _ _
    have hF_card : F.card ≤ N₀ + 1 := by
      calc
        F.card ≤ (F₁.image pick).card + 1 := Finset.card_insert_le _ _
        _ ≤ F₁.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ F₀.card + 1 := Nat.add_le_add_right (Finset.card_filter_le _ _) 1
        _ ≤ N₀ + 1 := Nat.add_le_add_right hF₀_card' 1
    have hF_sub : ∀ v ∈ F, v ∈ closedBall p.repPt (1 / δ) := fun v hv ↦ by
      rcases Finset.mem_insert.1 hv with rfl | hv'
      · exact mem_closedBall_self (by positivity)
      · obtain ⟨z, hzF₁, rfl⟩ := Finset.mem_image.1 hv'
        exact (hpick z (Finset.mem_filter.1 hzF₁).2).2
    have hF_cov : closedBall p.repPt (1 / δ) ⊆ ⋃ v ∈ F, closedBall v δ := fun u hu ↦ by
      obtain ⟨z, hzF₀, huz⟩ := mem_iUnion₂.1 (hF₀_cov' hu)
      have hz_ne : (closedBall z (δ / 2) ∩ closedBall p.repPt (1 / δ)).Nonempty := ⟨u, huz, hu⟩
      have hzF₁ : z ∈ F₁ := Finset.mem_filter.2 ⟨hzF₀, hz_ne⟩
      have hpz := (hpick z hz_ne).1
      refine mem_iUnion₂.2
        ⟨pick z, Finset.mem_insert_of_mem (Finset.mem_image_of_mem pick hzF₁), ?_⟩
      rw [mem_closedBall]
      have htri := dist_triangle u z (pick z)
      rw [dist_comm z (pick z)] at htri
      linarith [mem_closedBall.1 huz, mem_closedBall.1 hpz]
    let eFin : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
    let i₀ : Fin F.card := eFin.symm ⟨p.repPt, hpF⟩
    let σ₀ : Fin F.card ≃ Fin F.card := Equiv.swap ⟨0, Finset.card_pos.2 ⟨p.repPt, hpF⟩⟩ i₀
    let w : Fin (N₀ + 1) → p.Rep := fun i ↦
      if hi : i.1 < F.card then (eFin (σ₀ ⟨i.1, hi⟩)).1 else p.repPt
    have hw0 : w 0 = p.repPt := by
      have h0 : (0 : ℕ) < F.card := Finset.card_pos.2 ⟨p.repPt, hpF⟩
      simp [w, h0, σ₀, i₀]
    have hw_mem : ∀ i : Fin (N₀ + 1), w i ∈ closedBall p.repPt (1 / δ) := fun i ↦ by
      by_cases hi : i.1 < F.card
      · simp only [w, hi, ↓reduceDIte]
        exact hF_sub _ (eFin (σ₀ ⟨i.1, hi⟩)).2
      · simp only [w, hi, ↓reduceDIte]
        exact mem_closedBall_self (by positivity)
    have hw_cov : closedBall p.repPt (1 / δ) ⊆ ⋃ i : Fin (N₀ + 1), closedBall (w i) δ :=
      fun u hu ↦ by
        obtain ⟨v, hvF, huv⟩ := mem_iUnion₂.1 (hF_cov hu)
        let j : Fin F.card := σ₀.symm (eFin.symm ⟨v, hvF⟩)
        let i : Fin (N₀ + 1) := ⟨j.1, j.2.trans_le hF_card⟩
        have hi : i.1 < F.card := j.2
        have hwi : w i = v := by simp [w, i, hi, j]
        exact mem_iUnion.2 ⟨i, hwi ▸ huv⟩
    have hw_dist : ∀ i j : Fin (N₀ + 1), dist (w i) (w j) ≤ 2 / δ := fun i j ↦ by
      have htri := dist_triangle (w i) p.repPt (w j)
      rw [dist_comm p.repPt (w j)] at htri
      have hi := mem_closedBall.1 (hw_mem i)
      have hj := mem_closedBall.1 (hw_mem j)
      have h2 : (1 : ℝ) / δ + 1 / δ = 2 / δ := by ring
      linarith
    let kVal : Fin (N₀ + 1) → Fin (N₀ + 1) → ℕ := fun i j ↦
      if dist (w i) (w j) ≤ (⌊dist (w i) (w j) / (δ_rat : ℝ)⌋₊ : ℝ) * (δ_rat : ℝ)
      then ⌊dist (w i) (w j) / (δ_rat : ℝ)⌋₊
      else ⌊dist (w i) (w j) / (δ_rat : ℝ)⌋₊ + 1
    let k : Grid := fun i j ↦
      ⟨kVal i j, by
        have hfloor_lt : ⌊dist (w i) (w j) / (δ_rat : ℝ)⌋₊ < K := by
          dsimp [K]
          exact Nat.lt_succ_of_le (Nat.floor_mono
            (div_le_div_of_nonneg_right (hw_dist i j) hδ_rat_posR.le))
        dsimp [kVal]
        split_ifs <;> omega⟩
    let q_raw : Fin (N₀ + 1) → Fin (N₀ + 1) → ℚ := fun i j ↦ ((k i j : ℕ) : ℚ) * δ_rat
    have hk_bounds : ∀ i j : Fin (N₀ + 1),
        dist (w i) (w j) ≤ (q_raw i j : ℝ) ∧
          (q_raw i j : ℝ) ≤ dist (w i) (w j) + (δ_rat : ℝ) := fun i j ↦ by
      have hm_le : (⌊dist (w i) (w j) / (δ_rat : ℝ)⌋₊ : ℝ) * (δ_rat : ℝ) ≤ dist (w i) (w j) := by
        have hnn : 0 ≤ dist (w i) (w j) / (δ_rat : ℝ) := div_nonneg dist_nonneg hδ_rat_posR.le
        exact (le_div_iff₀ hδ_rat_posR).1 (Nat.floor_le hnn)
      have hm_gt : dist (w i) (w j) <
          ((⌊dist (w i) (w j) / (δ_rat : ℝ)⌋₊ + 1 : ℕ) : ℝ) * (δ_rat : ℝ) := by
        have := Nat.lt_floor_add_one (dist (w i) (w j) / (δ_rat : ℝ))
        exact (div_lt_iff₀ hδ_rat_posR).1 (by push_cast; exact this)
      have hq_eq : (q_raw i j : ℝ) = (kVal i j : ℝ) * (δ_rat : ℝ) := by simp [q_raw, k]
      rw [hq_eq]
      dsimp [kVal]
      split_ifs with hle
      · exact ⟨hle, hm_le.trans (by linarith)⟩
      · refine ⟨hm_gt.le, ?_⟩
        push_cast
        linarith
    obtain ⟨M, hM_entry, hM_dist⟩ := exists_rationalMetricMatrix_pointedGHDist_le w hw0 hδ0
      hw_cov q_raw (fun i j ↦ (hk_bounds i j).1)
      (fun i j ↦ (hk_bounds i j).2.trans (by linarith [hδ_rat_lt.le]))
      δ_rat hδ_rat_pos hδ_rat_lt.le (fun i j ↦ by linarith [(hk_bounds i j).2])
    refine mem_iUnion₂.2
      ⟨M.toPointedGHSpace, ⟨k, M, funext fun i ↦ funext fun j ↦ hM_entry i j, rfl⟩, ?_⟩
    rw [mem_ball, dist_comm]
    have hd_eq : dist M.toPointedGHSpace p = pointedGHDist M.basepoint p.repPt := by
      conv_lhs => rw [RationalMetricMatrix.toPointedGHSpace, ← mk_repPt p, dist_mk]
    rw [hd_eq]
    have h4δ : 4 * δ < ε := by linarith [min_le_left (ε / 5) (1 / 8)]
    exact hM_dist.trans_lt h4δ

/-- Gromov's pointed precompactness theorem: `S ⊆ PointedGHSpace` has compact closure if and only if
for every `r > 0` and `ε > 0` there exists `N : ℕ` such that every proper pointed metric space
`(X, x)` (in universe `u`) with `mk x ∈ S` admits a finite subset `F ⊆ X` of cardinality at most
`N` whose closed `ε`-balls cover `closedBall x r`. -/
theorem isCompact_closure_iff_uniform_ball_cover (S : Set PointedGHSpace) :
    IsCompact (closure S) ↔
      ∀ r > 0, ∀ ε > 0, ∃ N : ℕ, ∀ (X : Type u) [MetricSpace X] [ProperSpace X] (x : X),
        mk x ∈ S → ∃ F : Finset X, F.card ≤ N ∧
          closedBall x r ⊆ ⋃ w ∈ F, closedBall w ε :=
  (isCompact_closure_iff_totallyBounded S).trans (totallyBounded_iff_uniform_ball_cover S)

end PointedGHSpace

end GromovHausdorff

/-! ### Subsection 5: Concrete pointed separation and unbounded convergence witnesses -/

namespace Metric

/-- For every scale `c : ℝ`, the scaled integer lattice `AddSubgroup.zmultiples c` is a closed
subset of `ℝ` and therefore a `ProperSpace` under the induced Euclidean metric. -/
instance instProperSpaceZMultiples (c : ℝ) : ProperSpace (AddSubgroup.zmultiples c) := by
  refine ProperSpace.of_isClosed ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [AddSubgroup.zmultiples_zero_eq_bot]
    change IsClosed ({0} : Set ℝ)
    exact isClosed_singleton
  · refine isClosed_of_closure_subset fun x hx ↦ ?_
    obtain ⟨y, hy_mem, hxy⟩ := Metric.mem_closure_iff.1 hx (|c| / 2) (half_pos (abs_pos.2 hc))
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy_mem
    have hy_all : ∀ ε > 0, ∃ k : ℤ, dist x (k • c) < ε := fun ε hε ↦ by
      obtain ⟨z, hz_mem, hxz⟩ := Metric.mem_closure_iff.1 hx ε hε
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz_mem
      exact ⟨k, hxz⟩
    by_contra hne
    have hxm : 0 < dist x (m • c) :=
      dist_pos.2 fun h ↦ hne (h ▸ AddSubgroup.mem_zmultiples_iff.2 ⟨m, rfl⟩)
    obtain ⟨k, hxk⟩ :=
      hy_all (min (dist x (m • c)) (|c| / 2)) (lt_min hxm (half_pos (abs_pos.2 hc)))
    have hkm_ne : k ≠ m := fun h ↦ by subst h; exact (lt_min_iff.1 hxk).1.false
    have hdist_km : |c| ≤ dist (k • c) (m • c) := by
      rw [Real.dist_eq, zsmul_eq_mul, zsmul_eq_mul, ← sub_mul, abs_mul]
      have h1z : (1 : ℤ) ≤ |k - m| := Int.one_le_abs (sub_ne_zero.2 hkm_ne)
      have h1 : (1 : ℝ) ≤ ((|k - m| : ℤ) : ℝ) := by exact_mod_cast h1z
      rw [Int.cast_abs, Int.cast_sub] at h1
      calc
        |c| = 1 * |c| := (one_mul |c|).symm
        _ ≤ |(k : ℝ) - (m : ℝ)| * |c| := mul_le_mul_of_nonneg_right h1 (abs_nonneg c)
    have htri := dist_triangle (k • c) x (m • c)
    rw [dist_comm (k • c) x] at htri
    linarith [(lt_min_iff.1 hxk).2]

/-- Concrete pointed separation witness between `(ℝ, 0)` and the scaled lattice `(cℤ, 0)` for
`c ∈ (0, 1)`: `0 < pointedGHDist (0 : ℝ) (0 : AddSubgroup.zmultiples c) ≤ c / 2 < 1 / 2`. -/
theorem pointedGHDist_real_scaledInt_bounds {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < pointedGHDist (0 : ℝ) (0 : AddSubgroup.zmultiples c) ∧
      pointedGHDist (0 : ℝ) (0 : AddSubgroup.zmultiples c) ≤ c / 2 ∧
      c / 2 < 1 / 2 := by
  have hle : pointedGHDist (0 : ℝ) (0 : AddSubgroup.zmultiples c) ≤ c / 2 := by
    have hle_H : pointedGHDist (0 : ℝ) (0 : AddSubgroup.zmultiples c) ≤
        pointedHausdorffDist (0 : ℝ) (range (id : ℝ → ℝ))
          (range (Subtype.val : AddSubgroup.zmultiples c → ℝ)) :=
      pointedGHDist_le_pointedHausdorffDist isometry_id isometry_subtype_coe rfl rfl
    refine hle_H.trans (pointedHausdorffDist_le_of_forall_closedBall (half_pos hc0) ?_ ?_)
    · intro u _
      let m : ℤ := ⌊u / c + 1 / 2⌋
      have hm_mem : m • c ∈ (AddSubgroup.zmultiples c : Set ℝ) :=
        AddSubgroup.mem_zmultiples_iff.2 ⟨m, rfl⟩
      refine ⟨m • c, ⟨⟨m • c, hm_mem⟩, rfl⟩, ?_⟩
      rw [Real.dist_eq, zsmul_eq_mul, abs_le]
      have hfl1 : (m : ℝ) ≤ u / c + 1 / 2 := Int.floor_le (u / c + 1 / 2)
      have hfl2 : u / c + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (u / c + 1 / 2)
      have hmul1 : (m : ℝ) * c ≤ u + c / 2 := by
        have h := mul_le_mul_of_nonneg_right hfl1 hc0.le
        have hrhs : (u / c + 1 / 2) * c = u + c / 2 := by
          rw [add_mul, div_mul_cancel₀ _ hc0.ne']; ring
        linarith
      have hmul2 : u + c / 2 < ((m : ℝ) + 1) * c := by
        have h := mul_lt_mul_of_pos_right hfl2 hc0
        have hlhs : (u / c + 1 / 2) * c = u + c / 2 := by
          rw [add_mul, div_mul_cancel₀ _ hc0.ne']; ring
        linarith
      constructor <;> linarith
    · intro v _
      exact ⟨v, ⟨v, rfl⟩, by rw [dist_self]; positivity⟩
  have hpos : 0 < pointedGHDist (0 : ℝ) (0 : AddSubgroup.zmultiples c) := by
    refine lt_of_le_of_ne (pointedGHDist_nonneg _ _) (Ne.symm fun h0 ↦ ?_)
    obtain ⟨⟨e, he0⟩⟩ :=
      (pointedGHDist_eq_zero_iff_nonempty_pointed_isometryEquiv
        (0 : ℝ) (0 : AddSubgroup.zmultiples c)).1 h0
    have hd : dist (e (c / 2)) (e 0) = c / 2 := by
      rw [e.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (half_pos hc0)]
    rw [he0] at hd
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (e (c / 2)).2
    have hval : ((e (c / 2) : AddSubgroup.zmultiples c) : ℝ) = m • c := hm.symm
    have hd' : |(m : ℝ) * c| = c / 2 := by
      have hsub : dist (e (c / 2)) (0 : AddSubgroup.zmultiples c) =
          |((e (c / 2) : AddSubgroup.zmultiples c) : ℝ) - 0| := rfl
      rw [hsub, sub_zero, hval, zsmul_eq_mul] at hd
      exact hd
    rw [abs_mul, abs_of_pos hc0] at hd'
    have hm_half : |(m : ℝ)| = 1 / 2 := by
      nlinarith [hc0]
    rcases le_or_gt (m : ℤ) 0 with hm0 | hm0
    · rcases eq_or_lt_of_le hm0 with rfl | hneg
      · norm_num at hm_half
      · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
          have : (1 : ℤ) ≤ |m| := Int.one_le_abs hneg.ne
          exact_mod_cast this
        linarith
    · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0.ne'
        exact_mod_cast this
      linarith
  exact ⟨hpos, hle, by linarith⟩

/-- Translation `t ↦ t + a` is a pointed surjective isometry `(ℝ, 0) ≃ᵢ (ℝ, a)`, hence
`pointedGHDist (0 : ℝ) a = 0`. -/
theorem pointedGHDist_real_zero_eq_zero (a : ℝ) :
    pointedGHDist (0 : ℝ) a = 0 := by
  let e : ℝ ≃ᵢ ℝ :=
    { toEquiv := Equiv.addRight a
      isometry_toFun := fun x y ↦ by
        simp [edist_dist, Real.dist_eq] }
  have he0 : e 0 = a := zero_add a
  rw [← he0, ← pointedGHDist_congr e (IsometryEquiv.refl ℝ) 0 (e 0)]
  exact pointedGHDist_self (e 0)

/-- In `PointedGHSpace`, `(ℝ, 0)` and `(ℝ, a)` represent the same pointed isometry class. -/
theorem pointedGHSpace_mk_real_eq (a : ℝ) :
    GromovHausdorff.PointedGHSpace.mk (0 : ℝ) = GromovHausdorff.PointedGHSpace.mk a := by
  rw [← dist_eq_zero, GromovHausdorff.PointedGHSpace.dist_mk]
  exact pointedGHDist_real_zero_eq_zero a

/-- Canonical `ProperSpace` instance on the compact interval `Icc (0 : ℝ) (n + 1)`. -/
instance instProperSpaceIccNat (n : ℕ) : ProperSpace (Icc (0 : ℝ) (n + 1)) :=
  ProperSpace.of_isClosed isClosed_Icc

/-- Canonical `ProperSpace` instance on the noncompact ray `Ici (0 : ℝ)`. -/
instance instProperSpaceIciZero : ProperSpace (Ici (0 : ℝ)) :=
  ProperSpace.of_isClosed isClosed_Ici

/-- Basepoint `0` in `Icc (0 : ℝ) (n + 1)`. -/
def zeroIccNat (n : ℕ) : Icc (0 : ℝ) (n + 1) := ⟨0, ⟨le_rfl, by positivity⟩⟩

@[simp, grind =]
theorem coe_zeroIccNat (n : ℕ) : (zeroIccNat n : ℝ) = 0 := rfl

/-- Basepoint `0` in `Ici (0 : ℝ)`. -/
def zeroIci : Ici (0 : ℝ) := ⟨0, le_rfl⟩

@[simp, grind =]
theorem coe_zeroIci : (zeroIci : ℝ) = 0 := rfl

/-- Quantitative pointed Gromov–Hausdorff convergence rate of the compact intervals
`([0, n + 1], 0)` to the noncompact ray `([0, ∞), 0)`:
`pointedGHDist (zeroIccNat n) zeroIci ≤ 1 / (n + 1)`. -/
theorem pointedGHDist_Icc_Ici_le (n : ℕ) :
    pointedGHDist (zeroIccNat n) zeroIci ≤ 1 / ((n : ℝ) + 1) := by
  have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hle_H : pointedGHDist (zeroIccNat n) zeroIci ≤
      pointedHausdorffDist (0 : ℝ)
        (range (Subtype.val : Icc (0 : ℝ) (n + 1) → ℝ))
        (range (Subtype.val : Ici (0 : ℝ) → ℝ)) :=
    pointedGHDist_le_pointedHausdorffDist isometry_subtype_coe isometry_subtype_coe rfl rfl
  refine hle_H.trans (pointedHausdorffDist_le_of_forall_closedBall hε ?_ ?_)
  · intro u hu
    obtain ⟨⟨u', hu0, _⟩, rfl⟩ := hu.1
    exact ⟨u', ⟨⟨u', hu0⟩, rfl⟩, by rw [dist_self]; positivity⟩
  · intro v hv
    obtain ⟨⟨v', hv0⟩, rfl⟩ := hv.1
    have hvn : v' ≤ (n : ℝ) + 1 := by
      have hd : |v'| ≤ 1 / (1 / ((n : ℝ) + 1)) := by
        simpa [Real.dist_eq] using mem_closedBall.1 hv.2
      rw [one_div_one_div, abs_of_nonneg hv0] at hd
      exact hd
    exact ⟨v', ⟨⟨v', hv0, hvn⟩, rfl⟩, by rw [dist_self]; positivity⟩

/-- The compact pointed intervals `([0, n + 1], 0)` of diverging diameter converge in
`pointedGHDist` to the noncompact proper ray `([0, ∞), 0)`. -/
theorem tendsto_pointedGHDist_Icc_Ici_zero :
    Tendsto (fun n : ℕ ↦ pointedGHDist (zeroIccNat n) zeroIci) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ pointedGHDist_nonneg _ _) pointedGHDist_Icc_Ici_le
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Convergence of `([0, n + 1], 0)` to `([0, ∞), 0)` in `PointedGHSpace`. -/
theorem tendsto_pointedGHSpace_mk_Icc_Ici :
    Tendsto (fun n : ℕ ↦ GromovHausdorff.PointedGHSpace.mk (zeroIccNat n)) atTop
      (𝓝 (GromovHausdorff.PointedGHSpace.mk zeroIci)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [GromovHausdorff.PointedGHSpace.dist_mk] using tendsto_pointedGHDist_Icc_Ici_zero

end Metric
