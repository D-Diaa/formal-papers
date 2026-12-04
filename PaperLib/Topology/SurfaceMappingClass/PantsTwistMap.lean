module

public import PaperLib.Topology.SurfaceMappingClass.PantsMapStar

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Segment
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Sides

/-!
# Collar-Twisted Tile Maps and Single-Side Cuff Star Embeddings

Given a `PantsDecomposition Γ ι`, a group isomorphism `φ : Γ ≃* Γ'` preserving hyperbolicity
and `IsCCWInwardTriple`, a side-matching family `Φ` of hexagon homeomorphisms from `P` to
`P' = P.map φ hhyp hccw`, and a uniform collar width `w` for `P'`, this module constructs the
collar-twisted tile map `twistTileMap` and establishes:

* **Affine cuff formula and symmetric twist shift**: `cuffAffine`, `cuffTwistShift`,
  `cuffTwistShift_partner`, and `cuffAffine_add_cuffTwistShift_partner`.
* **Side-matching hexagon homeomorphism properties**: `MatchesSides`, `matching_mem_side_iff`,
  `matching_mem_interior`, and `matching_apply_cuffSide`.
* **Collar-twisted tile maps and gluing compatibility**: `twistTileMap`, `baseRaw`, `twistRaw`,
  `continuous_twistTileMap`, `baseRaw_cuffSide`, `twistRaw_cuffSide`, and
  `twistRaw_respects_tileStep`.
* **Local seam-reflection injectivity and single-side cuff star embedding**:
  `mkGlued_eq_of_refl_seam` and `local_cuffStarSide_embed`.
-/

open scoped MatrixGroups UpperHalfPlane Topology Pointwise Real
open Matrix.SpecialLinearGroup Metric Set Filter

namespace TauCeti.UpperHalfPlane

public section

noncomputable section

namespace PantsDecomposition

variable {Γ Γ' : Subgroup PSL(2, ℝ)} {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ### 1. Affine Cuff Formula, Twist Shifts, and Side-Matching Homeomorphisms -/

/-- The affine arclength map along cuff `(p, s)` from `P` to `P.map φ hhyp hccw`. -/
def cuffAffine (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (p : ι) (s : Fin 3) (u : ℝ) : ℝ :=
  let P' := P.map φ hhyp hccw
  P'.cuffOrigin p s +
    (translationLength (P'.isHyperbolic p s) / translationLength (P.isHyperbolic p s)) *
      (u - P.cuffOrigin p s)

/-- Unfolding lemma for `PantsDecomposition.cuffAffine`. -/
theorem cuffAffine_def (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (p : ι) (s : Fin 3) (u : ℝ) :
    P.cuffAffine φ hhyp hccw p s u =
      (P.map φ hhyp hccw).cuffOrigin p s +
        (translationLength ((P.map φ hhyp hccw).isHyperbolic p s) /
          translationLength (P.isHyperbolic p s)) * (u - P.cuffOrigin p s) := by rfl

/-- The symmetric half-mismatch twist shift `α(p, s)` compensating the Fenchel–Nielsen twist
difference across cuff `(p, s)`. -/
def cuffTwistShift (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (p : ι) (s : Fin 3) : ℝ :=
  let P' := P.map φ hhyp hccw
  (P'.cuffGlueShift p s - P'.cuffOrigin p s - P'.cuffOrigin (P.partner p s) (P.partnerSlot p s) -
    (translationLength (P'.isHyperbolic p s) / translationLength (P.isHyperbolic p s)) *
      (P.cuffGlueShift p s - P.cuffOrigin p s -
        P.cuffOrigin (P.partner p s) (P.partnerSlot p s))) / 2

/-- Unfolding lemma for `PantsDecomposition.cuffTwistShift`. -/
theorem cuffTwistShift_def (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (p : ι) (s : Fin 3) :
    P.cuffTwistShift φ hhyp hccw p s =
      let P' := P.map φ hhyp hccw
      (P'.cuffGlueShift p s - P'.cuffOrigin p s -
        P'.cuffOrigin (P.partner p s) (P.partnerSlot p s) -
        (translationLength (P'.isHyperbolic p s) / translationLength (P.isHyperbolic p s)) *
          (P.cuffGlueShift p s - P.cuffOrigin p s -
            P.cuffOrigin (P.partner p s) (P.partnerSlot p s))) / 2 := by rfl

/-- `cuffTwistShift` is symmetric under swapping a cuff with its partner. -/
@[simp]
theorem cuffTwistShift_partner (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (p : ι) (s : Fin 3) :
    P.cuffTwistShift φ hhyp hccw (P.partner p s) (P.partnerSlot p s) =
      P.cuffTwistShift φ hhyp hccw p s := by
  let P' := P.map φ hhyp hccw
  have hgl' : P'.cuffGlueShift (P.partner p s) (P.partnerSlot p s) = P'.cuffGlueShift p s := by
    rw [← P.map_partner φ hhyp hccw p s, ← P.map_partnerSlot φ hhyp hccw p s]
    exact P'.cuffGlueShift_partner p s
  have htl' : translationLength (P'.isHyperbolic (P.partner p s) (P.partnerSlot p s)) =
      translationLength (P'.isHyperbolic p s) := by
    rw [← P.map_partner φ hhyp hccw p s, ← P.map_partnerSlot φ hhyp hccw p s]
    exact P'.translationLength_partner p s
  simp only [cuffTwistShift_def]
  rw [P.partner_partner p s, P.partnerSlot_partner p s,
    P.cuffGlueShift_partner p s, hgl', P.translationLength_partner p s, htl']
  ring

/-- Exact partner-matching identity for `cuffAffine + cuffTwistShift`. -/
theorem cuffAffine_add_cuffTwistShift_partner (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (p : ι) (s : Fin 3) (u : ℝ) :
    (P.map φ hhyp hccw).cuffGlueShift p s -
        (P.cuffAffine φ hhyp hccw (P.partner p s) (P.partnerSlot p s) (P.cuffGlueShift p s - u) +
          P.cuffTwistShift φ hhyp hccw (P.partner p s) (P.partnerSlot p s)) =
      P.cuffAffine φ hhyp hccw p s u + P.cuffTwistShift φ hhyp hccw p s := by
  let P' := P.map φ hhyp hccw
  have htl' : translationLength (P'.isHyperbolic (P.partner p s) (P.partnerSlot p s)) =
      translationLength (P'.isHyperbolic p s) := by
    rw [← P.map_partner φ hhyp hccw p s, ← P.map_partnerSlot φ hhyp hccw p s]
    exact P'.translationLength_partner p s
  rw [P.cuffTwistShift_partner φ hhyp hccw p s]
  simp only [cuffAffine_def, cuffTwistShift_def]
  rw [P.translationLength_partner p s, htl']
  ring

/-- Predicate for a family of hexagon homeomorphisms `Φ` matching every side proportionally by
arclength from `P` to `P.map φ hhyp hccw`. -/
def MatchesSides (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier) : Prop :=
  ∀ (p : ι) (i : Fin 6) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
    let z := geodesicLine (geodesicBetween ((P.hex p).vertex i) ((P.hex p).vertex (i + 1)))
      (t * dist ((P.hex p).vertex i) ((P.hex p).vertex (i + 1)))
    let w := geodesicLine (geodesicBetween (((P.map φ hhyp hccw).hex p).vertex i)
        (((P.map φ hhyp hccw).hex p).vertex (i + 1)))
      (t * dist (((P.map φ hhyp hccw).hex p).vertex i)
        (((P.map φ hhyp hccw).hex p).vertex (i + 1)))
    ∀ hz : z ∈ (P.hex p).carrier, (Φ p ⟨z, hz⟩ : ℍ) = w

/-- Unfolding lemma for `PantsDecomposition.MatchesSides`. -/
theorem matchesSides_def (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier) :
    P.MatchesSides φ hhyp hccw Φ ↔
      ∀ (p : ι) (i : Fin 6) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        let z := geodesicLine (geodesicBetween ((P.hex p).vertex i) ((P.hex p).vertex (i + 1)))
          (t * dist ((P.hex p).vertex i) ((P.hex p).vertex (i + 1)))
        let w := geodesicLine (geodesicBetween (((P.map φ hhyp hccw).hex p).vertex i)
            (((P.map φ hhyp hccw).hex p).vertex (i + 1)))
          (t * dist (((P.map φ hhyp hccw).hex p).vertex i)
            (((P.map φ hhyp hccw).hex p).vertex (i + 1)))
        ∀ hz : z ∈ (P.hex p).carrier, (Φ p ⟨z, hz⟩ : ℍ) = w := by rfl

/-- A side-matching homeomorphism carries `side i` onto `side i` bijectively. -/
theorem matching_mem_side_iff (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    {Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier}
    (hΦ : P.MatchesSides φ hhyp hccw Φ) (p : ι) (i : Fin 6) (x : (P.hex p).carrier) :
    (Φ p x : ℍ) ∈ ((P.map φ hhyp hccw).hex p).side i ↔ (x : ℍ) ∈ (P.hex p).side i := by
  let P' := P.map φ hhyp hccw
  have hdP : 0 < dist ((P.hex p).vertex i) ((P.hex p).vertex (i + 1)) :=
    dist_pos.2 ((P.hex p).vertex_ne_vertex_add_one i)
  have hdQ : 0 < dist ((P'.hex p).vertex i) ((P'.hex p).vertex (i + 1)) :=
    dist_pos.2 ((P'.hex p).vertex_ne_vertex_add_one i)
  constructor
  · intro hx'
    rw [CompactConvexPolygon.side_def, UpperHalfPlane.mem_geodesicSegment_iff] at hx'
    obtain ⟨u, ⟨hu0, hu1⟩, hux⟩ := hx'
    set t := u / dist ((P'.hex p).vertex i) ((P'.hex p).vertex (i + 1))
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hu0 hdQ.le, (div_le_one hdQ).2 hu1⟩
    set z := geodesicLine (geodesicBetween ((P.hex p).vertex i) ((P.hex p).vertex (i + 1)))
      (t * dist ((P.hex p).vertex i) ((P.hex p).vertex (i + 1)))
    have hz_side : z ∈ (P.hex p).side i := by
      rw [CompactConvexPolygon.side_def, UpperHalfPlane.mem_geodesicSegment_iff]
      exact ⟨t * dist ((P.hex p).vertex i) ((P.hex p).vertex (i + 1)),
        ⟨mul_nonneg ht.1 hdP.le, by nlinarith [ht.2]⟩, rfl⟩
    have hz_car : z ∈ (P.hex p).carrier := (P.hex p).side_subset_carrier i hz_side
    have hΦz := hΦ p i t ht hz_car
    have ht_mul : t * dist ((P'.hex p).vertex i) ((P'.hex p).vertex (i + 1)) = u :=
      div_mul_cancel₀ u hdQ.ne'
    rw [ht_mul] at hΦz
    have hzx : (⟨z, hz_car⟩ : (P.hex p).carrier) = x :=
      (Φ p).injective (Subtype.ext (hΦz.trans hux))
    rw [← congrArg Subtype.val hzx]; exact hz_side
  · intro hx
    rw [CompactConvexPolygon.side_def, UpperHalfPlane.mem_geodesicSegment_iff] at hx
    obtain ⟨u, ⟨hu0, hu1⟩, hux⟩ := hx
    set t := u / dist ((P.hex p).vertex i) ((P.hex p).vertex (i + 1))
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hu0 hdP.le, (div_le_one hdP).2 hu1⟩
    have ht_mul : t * dist ((P.hex p).vertex i) ((P.hex p).vertex (i + 1)) = u :=
      div_mul_cancel₀ u hdP.ne'
    have hz_car : geodesicLine (geodesicBetween ((P.hex p).vertex i) ((P.hex p).vertex (i + 1)))
        (t * dist ((P.hex p).vertex i) ((P.hex p).vertex (i + 1))) ∈ (P.hex p).carrier := by
      rw [ht_mul, hux]; exact x.2
    have hΦx := hΦ p i t ht hz_car
    have hx_sub : (⟨geodesicLine (geodesicBetween ((P.hex p).vertex i) ((P.hex p).vertex (i + 1)))
        (t * dist ((P.hex p).vertex i) ((P.hex p).vertex (i + 1))),
        hz_car⟩ : (P.hex p).carrier) = x :=
      Subtype.ext (show geodesicLine (geodesicBetween ((P.hex p).vertex i)
        ((P.hex p).vertex (i + 1)))
        (t * dist ((P.hex p).vertex i) ((P.hex p).vertex (i + 1))) = (x : ℍ) by rw [ht_mul, hux])
    rw [hx_sub] at hΦx
    rw [hΦx, CompactConvexPolygon.side_def, UpperHalfPlane.mem_geodesicSegment_iff]
    exact ⟨t * dist ((P'.hex p).vertex i) ((P'.hex p).vertex (i + 1)),
      ⟨mul_nonneg ht.1 hdQ.le, by nlinarith [ht.2]⟩, rfl⟩

/-- A side-matching homeomorphism preserves polygon interiors. -/
theorem matching_mem_interior (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    {Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier}
    (hΦ : P.MatchesSides φ hhyp hccw Φ) (p : ι) (x : (P.hex p).carrier)
    (hint : (x : ℍ) ∈ interior (P.hex p).carrier) :
    (Φ p x : ℍ) ∈ interior ((P.map φ hhyp hccw).hex p).carrier := by
  let P' := P.map φ hhyp hccw
  rcases mem_carrier_six_trichotomy (P'.hex p) (Φ p x).2 with h | ⟨s, hs⟩ | ⟨k, hk⟩
  · exact h
  · exfalso
    have hx := (P.matching_mem_side_iff φ hhyp hccw hΦ p (cuffSide s) x).1 hs
    have hfr : (x : ℍ) ∈ frontier (P.hex p).toConvexPolygon.carrier :=
      (P.hex p).toConvexPolygon.side_subset_frontier_carrier _ (by simpa using hx)
    rw [(P.hex p).toConvexPolygon.isClosed_carrier.frontier_eq] at hfr
    exact hfr.2 (by simpa using hint)
  · exfalso
    have hx := (P.matching_mem_side_iff φ hhyp hccw hΦ p (seamSide k) x).1 hk
    have hfr : (x : ℍ) ∈ frontier (P.hex p).toConvexPolygon.carrier :=
      (P.hex p).toConvexPolygon.side_subset_frontier_carrier _ (by simpa using hx)
    rw [(P.hex p).toConvexPolygon.isClosed_carrier.frontier_eq] at hfr
    exact hfr.2 (by simpa using hint)

/-- Exact arclength formula of a side-matching homeomorphism along cuff side `cuffSide s`. -/
theorem matching_apply_cuffSide (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    {Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier}
    (hΦ : P.MatchesSides φ hhyp hccw Φ) (p : ι) (s : Fin 3) {u : ℝ} {x : (P.hex p).carrier}
    (hu0 : P.cuffOrigin p s ≤ u)
    (hu1 : u ≤ P.cuffOrigin p s + translationLength (P.isHyperbolic p s) / 2)
    (hx : (x : ℍ) = geodesicLine (P.axis p s) u) :
    (Φ p x : ℍ) = geodesicLine ((P.map φ hhyp hccw).axis p s) (P.cuffAffine φ hhyp hccw p s u) := by
  let P' := P.map φ hhyp hccw
  set τ := translationLength (P.isHyperbolic p s)
  set τ' := translationLength (P'.isHyperbolic p s)
  have hτ : 0 < τ := translationLength_pos (P.isHyperbolic p s)
  set t := (u - P.cuffOrigin p s) / (τ / 2)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
  have hmulP : t * dist ((P.hex p).vertex (cuffSide s)) ((P.hex p).vertex (cuffSide s + 1)) =
      u - P.cuffOrigin p s := by
    rw [P.dist_cuffSide p s]; exact div_mul_cancel₀ _ (by positivity)
  have hmulQ : t * dist ((P'.hex p).vertex (cuffSide s)) ((P'.hex p).vertex (cuffSide s + 1)) =
      (τ' / τ) * (u - P.cuffOrigin p s) := by
    rw [P'.dist_cuffSide p s]; dsimp only [t, τ', τ]; field_simp [hτ.ne']
  have hz_eq : geodesicLine (geodesicBetween ((P.hex p).vertex (cuffSide s))
        ((P.hex p).vertex (cuffSide s + 1)))
      (t * dist ((P.hex p).vertex (cuffSide s)) ((P.hex p).vertex (cuffSide s + 1))) = (x : ℍ) := by
    rw [hmulP, P.geodesicLine_cuffSide p s, add_sub_cancel, hx]
  have hz_car : geodesicLine (geodesicBetween ((P.hex p).vertex (cuffSide s))
        ((P.hex p).vertex (cuffSide s + 1)))
      (t * dist ((P.hex p).vertex (cuffSide s)) ((P.hex p).vertex (cuffSide s + 1))) ∈
      (P.hex p).carrier := by
    rw [hz_eq]; exact x.2
  have hΦz := hΦ p (cuffSide s) t ht hz_car
  have hsub : (⟨geodesicLine (geodesicBetween ((P.hex p).vertex (cuffSide s))
        ((P.hex p).vertex (cuffSide s + 1)))
      (t * dist ((P.hex p).vertex (cuffSide s)) ((P.hex p).vertex (cuffSide s + 1))),
      hz_car⟩ : (P.hex p).carrier) = x := Subtype.ext hz_eq
  rw [hsub] at hΦz
  rw [hΦz, hmulQ, P'.geodesicLine_cuffSide p s, P.cuffAffine_def]

/-! ### 2. Collar-Twisted Tile Maps and Gluing Compatibility -/

/-- The collar-twisted tile map on tile `(p, b)` built from a side-matching family `Φ` and collar
width `w`. -/
def twistTileMap (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier)
    (w : ℝ) (p : ι) (b : Bool) (x : (P.hex p).carrier) : ℍ :=
  let P' := P.map φ hhyp hccw
  let α := P.cuffTwistShift φ hhyp hccw
  P'.pantsCollarTwist w α p b
    (if b then geodesicReflection (P'.seam p) (Φ p x : ℍ) else (Φ p x : ℍ))

/-- Unfolding lemma for `PantsDecomposition.twistTileMap`. -/
theorem twistTileMap_def (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier)
    (w : ℝ) (p : ι) (b : Bool) (x : (P.hex p).carrier) :
    P.twistTileMap φ hhyp hccw Φ w p b x =
      (P.map φ hhyp hccw).pantsCollarTwist w (P.cuffTwistShift φ hhyp hccw) p b
        (if b then geodesicReflection ((P.map φ hhyp hccw).seam p) (Φ p x : ℍ)
          else (Φ p x : ℍ)) := by rfl

/-- The untwisted equivariant tile map on `P.Tile`. -/
def baseRaw (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier)
    (u : P.Tile) : ℍ :=
  let P' := P.map φ hhyp hccw
  (φ u.1 : PSL(2, ℝ)) •
    (if u.2.2.1 then geodesicReflection (P'.seam u.2.1) (Φ u.2.1 u.2.2.2 : ℍ)
      else (Φ u.2.1 u.2.2.2 : ℍ))

/-- Unfolding lemma for `PantsDecomposition.baseRaw`. -/
theorem baseRaw_def (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier)
    (u : P.Tile) :
    P.baseRaw φ hhyp hccw Φ u =
      (φ u.1 : PSL(2, ℝ)) •
        (if u.2.2.1 then geodesicReflection ((P.map φ hhyp hccw).seam u.2.1) (Φ u.2.1 u.2.2.2 : ℍ)
          else (Φ u.2.1 u.2.2.2 : ℍ)) := by rfl

/-- The collar-twisted equivariant tile map on `P.Tile`. -/
def twistRaw (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier)
    (w : ℝ) (u : P.Tile) : ℍ :=
  (φ u.1 : PSL(2, ℝ)) • P.twistTileMap φ hhyp hccw Φ w u.2.1 u.2.2.1 u.2.2.2

/-- Unfolding lemma for `PantsDecomposition.twistRaw`. -/
theorem twistRaw_def (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier)
    (w : ℝ) (u : P.Tile) :
    P.twistRaw φ hhyp hccw Φ w u =
      (φ u.1 : PSL(2, ℝ)) • P.twistTileMap φ hhyp hccw Φ w u.2.1 u.2.2.1 u.2.2.2 := by rfl

/-- Continuity of `P.twistTileMap` on each tile `(p, b)`. -/
theorem continuous_twistTileMap (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier)
    (w : ℝ) (p : ι) (b : Bool) :
    Continuous (P.twistTileMap φ hhyp hccw Φ w p b) := by
  let P' := P.map φ hhyp hccw
  have hbase : Continuous (fun x : (P.hex p).carrier ↦
      if b then geodesicReflection (P'.seam p) (Φ p x : ℍ) else (Φ p x : ℍ)) := by
    cases b
    · exact continuous_subtype_val.comp (Φ p).continuous
    · exact (geodesicReflection (P'.seam p)).continuous.comp
        (continuous_subtype_val.comp (Φ p).continuous)
  exact (P'.pantsCollarTwist w (P.cuffTwistShift φ hhyp hccw) p b).continuous.comp hbase

/-- Exact evaluation of `baseRaw` along any cuff side. -/
theorem baseRaw_cuffSide (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    {Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier}
    (hΦ : P.MatchesSides φ hhyp hccw Φ) (g_ref : Γ) (q : ι) (sq : Fin 3) (b : Bool) (n : ℤ)
    (x : (P.hex q).carrier) {u_param : ℝ}
    (hx : (x : ℍ) ∈ (P.hex q).side (cuffSide sq))
    (hsm : P.sourceMap ⟨g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b, x⟩ =
      (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) u_param) :
    P.baseRaw φ hhyp hccw Φ ⟨g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b, x⟩ =
      (φ g_ref : PSL(2, ℝ)) •
        geodesicLine ((P.map φ hhyp hccw).axis q sq) (P.cuffAffine φ hhyp hccw q sq u_param) := by
  let P' := P.map φ hhyp hccw
  set τ := translationLength (P.isHyperbolic q sq)
  have hτ : 0 < τ := translationLength_pos (P.isHyperbolic q sq)
  rw [P.side_cuffSide_eq_image q sq] at hx
  obtain ⟨v, ⟨hv0, hv1⟩, hvx⟩ := hx
  have hΦx : (Φ q x : ℍ) = geodesicLine (P'.axis q sq) (P.cuffAffine φ hhyp hccw q sq v) :=
    P.matching_apply_cuffSide φ hhyp hccw hΦ q sq hv0 hv1 hvx.symm
  have hsm_shift : P.sourceMap ⟨(P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b, x⟩ =
      geodesicLine (P.axis q sq) u_param := by
    have h1 := P.sourceMap_tileSmul g_ref ⟨(P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b, x⟩
    rw [P.tileSmul_def] at h1; dsimp only at h1; rw [← mul_assoc] at h1
    exact MulAction.injective (g_ref : PSL(2, ℝ)) (h1.symm.trans hsm)
  cases b
  · rw [P.sourceMap_false] at hsm_shift
    simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one, mul_one, ← hvx,
      P.gen_zpow_smul_geodesicLine_axis] at hsm_shift
    have huv : v + n * τ = u_param := (isometry_geodesicLine (P.axis q sq)).injective hsm_shift
    rw [P.baseRaw_def]; dsimp only
    simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one, mul_one,
      map_mul, map_zpow, Subgroup.coe_mul, mul_smul, hΦx, ← P.map_gen φ hhyp hccw]
    rw [P'.gen_zpow_smul_geodesicLine_axis]
    congr 2; simp only [cuffAffine_def]; dsimp only [P', τ] at huv ⊢
    rw [← huv]; field_simp [(translationLength_pos (P.isHyperbolic q sq)).ne']; ring
  · rw [P.sourceMap_true, Subgroup.coe_mul, mul_smul, ← hvx] at hsm_shift
    have hcb : (((P.cuffBase q sq true)⁻¹ : Γ) : PSL(2, ℝ)) =
        ((P.cuffBase q sq true : PSL(2, ℝ)))⁻¹ := rfl
    rw [hcb, P.sourceMap_cuffSide_true q sq v, P.gen_zpow_smul_geodesicLine_axis] at hsm_shift
    have huv := (isometry_geodesicLine (P.axis q sq)).injective hsm_shift
    rw [P.baseRaw_def]; dsimp only
    simp only [↓reduceIte, map_mul, map_zpow, map_inv, Subgroup.coe_mul, mul_smul, hΦx,
      ← P.map_cuffBase φ hhyp hccw, ← P.map_gen φ hhyp hccw]
    have hcb' : (((P'.cuffBase q sq true)⁻¹ : Γ') : PSL(2, ℝ)) =
        ((P'.cuffBase q sq true : PSL(2, ℝ)))⁻¹ := rfl
    rw [hcb', P'.sourceMap_cuffSide_true q sq, P'.gen_zpow_smul_geodesicLine_axis]
    congr 2; simp only [cuffAffine_def]; dsimp only [P'] at huv ⊢
    split_ifs at huv ⊢ with hs1
    · subst hs1; rw [← huv]; field_simp [(translationLength_pos (P.isHyperbolic q 1)).ne']; ring
    · rw [← huv]; field_simp [(translationLength_pos (P.isHyperbolic q sq)).ne']; ring

/-- Exact evaluation of `twistRaw` along any cuff side. -/
theorem twistRaw_cuffSide (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    {Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier}
    (hΦ : P.MatchesSides φ hhyp hccw Φ) {w : ℝ} (hw : (P.map φ hhyp hccw).IsCollarWidth w)
    (g_ref : Γ) (q : ι) (sq : Fin 3) (b : Bool) (n : ℤ) (x : (P.hex q).carrier) {u_param : ℝ}
    (hx : (x : ℍ) ∈ (P.hex q).side (cuffSide sq))
    (hsm : P.sourceMap ⟨g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b, x⟩ =
      (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) u_param) :
    P.twistRaw φ hhyp hccw Φ w ⟨g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b, x⟩ =
      (φ g_ref : PSL(2, ℝ)) • geodesicLine ((P.map φ hhyp hccw).axis q sq)
        (P.cuffAffine φ hhyp hccw q sq u_param + P.cuffTwistShift φ hhyp hccw q sq) := by
  let P' := P.map φ hhyp hccw
  set α := P.cuffTwistShift φ hhyp hccw
  have hw_pos : 0 < w := ((P'.isCollarWidth_def w).1 hw).1
  have hΦ_side : (Φ q x : ℍ) ∈ (P'.hex q).side (cuffSide sq) :=
    (P.matching_mem_side_iff φ hhyp hccw hΦ q (cuffSide sq) x).2 hx
  have hΦ_axis : (Φ q x : ℍ) ∈ Set.range (geodesicLine (P'.axis q sq)) := by
    rw [P'.side_cuffSide_eq_image q sq] at hΦ_side
    obtain ⟨v', _, hv'⟩ := hΦ_side; exact ⟨v', hv'⟩
  have hinf0 : Metric.infDist (Φ q x : ℍ) (Set.range (geodesicLine (P'.axis q sq))) < w := by
    rw [Metric.infDist_zero_of_mem hΦ_axis]; exact hw_pos
  rw [P.twistRaw_def, P.twistTileMap_def]; dsimp only
  rw [P'.pantsCollarTwist_cuff_collapse hw α q b sq hinf0]
  have hγ : φ (g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹) =
      φ g_ref * (P'.gen q sq) ^ n * (P'.cuffBase q sq b)⁻¹ := by
    rw [map_mul, map_mul, map_zpow, map_inv, ← P.map_gen φ hhyp hccw, ← P.map_cuffBase φ hhyp hccw]
  rw [hγ, P'.smul_cuffTwist_eq w α (φ g_ref) q sq b n, ← hγ]
  have hbase := P.baseRaw_cuffSide φ hhyp hccw hΦ g_ref q sq b n x hx hsm
  rw [P.baseRaw_def] at hbase; dsimp only at hbase
  rw [hbase, smul_geodesicLine, symmCollarTwist_geodesicLine, ← smul_geodesicLine]

/-- **Gluing compatibility**: `P.twistRaw` respects every elementary `P.TileStep`. -/
theorem twistRaw_respects_tileStep (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    {Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier}
    (hΦ : P.MatchesSides φ hhyp hccw Φ) {w : ℝ} (hw : (P.map φ hhyp hccw).IsCollarWidth w)
    {t₁ t₂ : P.Tile} (h : P.TileStep t₁ t₂) :
    P.twistRaw φ hhyp hccw Φ w t₁ = P.twistRaw φ hhyp hccw Φ w t₂ := by
  let P' := P.map φ hhyp hccw
  set α := P.cuffTwistShift φ hhyp hccw
  obtain ⟨hw_pos, _, hw_seam⟩ := (P'.isCollarWidth_def w).1 hw
  have hseam : ∀ (γ : Γ) (p : ι) (k : Fin 3) (x : (P.hex p).carrier),
      (x : ℍ) ∈ (P.hex p).side (seamSide k) →
      P.twistRaw φ hhyp hccw Φ w ⟨γ, p, false, x⟩ =
        P.twistRaw φ hhyp hccw Φ w ⟨γ * P.seamShift p k, p, true, x⟩ := by
    intro γ p k x hx
    have hΦx : (Φ p x : ℍ) ∈ (P'.hex p).side (seamSide k) :=
      (P.matching_mem_side_iff φ hhyp hccw hΦ p (seamSide k) x).2 hx
    have hinf : w ≤ Metric.infDist (Φ p x : ℍ)
        (Set.range (geodesicLine (P'.axis p (oppCuff k)))) := by
      linarith [hw_pos, hw_seam p k (Φ p x : ℍ) hΦx]
    obtain ⟨hF, hT⟩ := P'.pantsCollarTwist_seam_collapse hw α p k hinf
    have hfix : geodesicReflection (P'.seamAxis p k) (Φ p x : ℍ) = (Φ p x : ℍ) :=
      (geodesicReflection_apply_eq_self_iff _ _).2 (P'.side_seamSide_subset_range p k hΦx)
    rw [P.twistRaw_def, P.twistRaw_def, P.twistTileMap_def, P.twistTileMap_def]; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, map_mul, Subgroup.coe_mul, mul_smul,
      ← P.map_seamShift φ hhyp hccw]
    rw [hF, hT, hfix]
  cases h with
  | seam1 γ p x hx => simpa [seamShift_def] using hseam γ p 0 x (by rwa [seamSide_def])
  | seam3 γ p x hx => simpa [seamShift_def] using hseam γ p 1 x (by rwa [seamSide_def])
  | seam5 γ p x hx => simpa [seamShift_def] using hseam γ p 2 x (by rwa [seamSide_def])
  | cuff γ₁ γ₂ p s b₁ b₂ x₁ x₂ hx₁ hx₂ n hγ hmap =>
    let p' := P.partner p s
    let s' := P.partnerSlot p s
    set g₀ : Γ := γ₁ * P.cuffBase p s b₁
    have hγ₁ : g₀ * (P.gen p s) ^ (0 : ℤ) * (P.cuffBase p s b₁)⁻¹ = γ₁ := by
      dsimp only [g₀]; group
    have hconj : (P.gen p s) ^ n * P.glueElt p s = P.glueElt p s * (P.gen p' s') ^ (-n) := by
      have hpow : P.glueElt p s * (P.gen p' s') ^ (-n) * (P.glueElt p s)⁻¹ = (P.gen p s) ^ n := by
        rw [← conj_zpow]
        simpa [inv_zpow'] using congrArg (· ^ (-n)) (P.glueElt_conj_gen p s)
      calc (P.gen p s) ^ n * P.glueElt p s
          = (P.glueElt p s * (P.gen p' s') ^ (-n) * (P.glueElt p s)⁻¹) * P.glueElt p s := by
            rw [hpow]
        _ = P.glueElt p s * (P.gen p' s') ^ (-n) := by group
    have hγ₂ : g₀ * P.glueElt p s * (P.gen p' s') ^ (-n) * (P.cuffBase p' s' b₂)⁻¹ = γ₂ := by
      rw [mul_assoc g₀ (P.glueElt p s), ← hconj, ← mul_assoc g₀, ← hγ, mul_inv_cancel_right]
    have hu₁_ex : ∃ u₁ : ℝ, P.sourceMap ⟨γ₁, p, b₁, x₁⟩ =
        (g₀ : PSL(2, ℝ)) • geodesicLine (P.axis p s) u₁ := by
      have hx₁' := hx₁
      rw [P.side_cuffSide_eq_image p s] at hx₁'
      obtain ⟨v, _, hvx⟩ := hx₁'
      cases b₁
      · refine ⟨v, ?_⟩
        simp only [P.sourceMap_false, g₀, cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte,
          mul_one, hvx]
      · refine ⟨if s = 1 then 2 * P.cuffOrigin p 1 - v
            else 2 * P.cuffOrigin p s + translationLength (P.isHyperbolic p s) - v, ?_⟩
        rw [P.sourceMap_true, ← hvx, ← P.sourceMap_cuffSide_true p s v]
        have hg : (g₀ : PSL(2, ℝ)) = (γ₁ : PSL(2, ℝ)) * (P.cuffBase p s true : PSL(2, ℝ)) := rfl
        rw [hg, mul_smul, smul_inv_smul]
    obtain ⟨u₁, hu₁⟩ := hu₁_ex
    have hu₂ : P.sourceMap ⟨γ₂, p', b₂, x₂⟩ =
        ((g₀ * P.glueElt p s : Γ) : PSL(2, ℝ)) •
          geodesicLine (P.axis p' s') (P.cuffGlueShift p s - u₁) := by
      have hg : ((g₀ * P.glueElt p s : Γ) : PSL(2, ℝ)) =
          (g₀ : PSL(2, ℝ)) * (P.glueElt p s : PSL(2, ℝ)) := rfl
      rw [← hmap, hu₁, hg, mul_smul, P.glueElt_smul_geodesicLine_partner p s, sub_sub_cancel]
    have h1 := P.twistRaw_cuffSide φ hhyp hccw hΦ hw g₀ p s b₁ 0 x₁ hx₁ (by rwa [hγ₁])
    rw [hγ₁] at h1
    have h2 := P.twistRaw_cuffSide φ hhyp hccw hΦ hw (g₀ * P.glueElt p s) p' s' b₂ (-n) x₂ hx₂
      (by rwa [hγ₂])
    rw [hγ₂] at h2
    rw [h1, h2, map_mul φ g₀ (P.glueElt p s), Subgroup.coe_mul, mul_smul,
      ← P.map_glueElt φ hhyp hccw p s]
    have hgl' : (P'.glueElt p s : PSL(2, ℝ)) • geodesicLine (P'.axis p' s')
        (P.cuffAffine φ hhyp hccw p' s' (P.cuffGlueShift p s - u₁) + α p' s') =
        geodesicLine (P'.axis p s) (P'.cuffGlueShift p s -
          (P.cuffAffine φ hhyp hccw p' s' (P.cuffGlueShift p s - u₁) + α p' s')) := by
      have hgl₀ := P'.glueElt_smul_geodesicLine_partner p s
        (P.cuffAffine φ hhyp hccw p' s' (P.cuffGlueShift p s - u₁) + α p' s')
      dsimp only [P'] at hgl₀
      rw [P.map_partner φ hhyp hccw p s, P.map_partnerSlot φ hhyp hccw p s] at hgl₀
      exact hgl₀
    rw [hgl', P.cuffAffine_add_cuffTwistShift_partner φ hhyp hccw p s u₁]

/-! ### 3. Shared Seam-Reflection Injectivity and Single-Side Cuff Star Embedding -/

/-- Shared two-tile seam injectivity: if `(Φ p x₁)` equals the reflection of `(Φ p x₂)` across
`seamSide k` of `(P'.hex p)`, then `x₁ = x₂` lies on `seamSide k` and the two glued tiles coincide
in `P.GluedSpace`. -/
theorem mkGlued_eq_of_refl_seam (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    {Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier}
    (hΦ : P.MatchesSides φ hhyp hccw Φ) (γF : Γ) (p : ι) (k : Fin 3)
    (x₁ x₂ : (P.hex p).carrier)
    (hx12 : (Φ p x₁ : ℍ) =
      geodesicReflection (geodesicBetween (((P.map φ hhyp hccw).hex p).vertex (seamSide k))
        (((P.map φ hhyp hccw).hex p).vertex (seamSide k + 1))) (Φ p x₂ : ℍ)) :
    P.mkGlued ⟨γF, p, false, x₁⟩ = P.mkGlued ⟨γF * P.seamShift p k, p, true, x₂⟩ := by
  let P' := P.map φ hhyp hccw
  set M' := geodesicBetween ((P'.hex p).vertex (seamSide k)) ((P'.hex p).vertex (seamSide k + 1))
  have hx1_L : (Φ p x₁ : ℍ) ∈ closure (leftHalfPlane M') :=
    ((P'.hex p).mem_carrier_iff _).1 (Φ p x₁).2 (seamSide k)
  have hx2_L : (Φ p x₂ : ℍ) ∈ closure (leftHalfPlane M') :=
    ((P'.hex p).mem_carrier_iff _).1 (Φ p x₂).2 (seamSide k)
  have hx1_R : (Φ p x₁ : ℍ) ∈ closure (rightHalfPlane M') := by
    rw [← refl_mem_closure_leftHalfPlane_iff M', hx12,
      geodesicReflection_geodesicReflection]
    exact hx2_L
  have hx1_on : (Φ p x₁ : ℍ) ∈ Set.range (geodesicLine M') := by
    rw [← closure_leftHalfPlane_inter_closure_rightHalfPlane M']; exact ⟨hx1_L, hx1_R⟩
  have hfix1 : geodesicReflection M' (Φ p x₁ : ℍ) = (Φ p x₁ : ℍ) :=
    (geodesicReflection_apply_eq_self_iff M' _).2 hx1_on
  have hx_eq : x₁ = x₂ := (Φ p).injective (Subtype.ext (by
    have := congrArg (geodesicReflection M') hx12
    simpa [hfix1, geodesicReflection_geodesicReflection] using this))
  subst hx_eq
  exact P.mkGlued_sound (P.tileStep_seam γF p k x₁
    ((P.matching_mem_side_iff φ hhyp hccw hΦ p (seamSide k) x₁).1
      (mem_side_of_carrier_and_range (Φ p x₁).2 hx1_on)))

private theorem cuff_tile_collar_collapse (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    {Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier}
    (hΦ : P.MatchesSides φ hhyp hccw Φ) {w : ℝ} (hw : (P.map φ hhyp hccw).IsCollarWidth w)
    (g_ref : Γ) (q : ι) (sq : Fin 3) (n : ℤ) (b : Bool) (x₀ : (P.hex q).carrier)
    (hx₀ : (x₀ : ℍ) ∈ (P.hex q).side (cuffSide sq)) :
    let L' := (φ g_ref : PSL(2, ℝ)) * (P.map φ hhyp hccw).axis q sq
    ∃ r_c : ℝ, 0 < r_c ∧ ∀ x : (P.hex q).carrier, dist (x : ℍ) (x₀ : ℍ) ≤ r_c →
      P.twistRaw φ hhyp hccw Φ w
          ⟨g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b, x⟩ =
        symmCollarTwist L' w (P.cuffTwistShift φ hhyp hccw q sq)
          (P.baseRaw φ hhyp hccw Φ
            ⟨g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b, x⟩) ∧
      P.baseRaw φ hhyp hccw Φ
          ⟨g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b, x⟩ ∈
        closure (leftHalfPlane L') ∧
      (P.baseRaw φ hhyp hccw Φ
          ⟨g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b, x⟩ ∈
        Set.range (geodesicLine L') → (x : ℍ) ∈ (P.hex q).side (cuffSide sq)) := by
  let P' := P.map φ hhyp hccw
  set α := P.cuffTwistShift φ hhyp hccw
  set L' := (φ g_ref : PSL(2, ℝ)) * P'.axis q sq
  have hw_pos : 0 < w := ((P'.isCollarWidth_def w).1 hw).1
  have hΦx₀_side : (Φ q x₀ : ℍ) ∈ (P'.hex q).side (cuffSide sq) :=
    (P.matching_mem_side_iff φ hhyp hccw hΦ q (cuffSide sq) x₀).2 hx₀
  have hΦx₀_axis : (Φ q x₀ : ℍ) ∈ Set.range (geodesicLine (P'.axis q sq)) := by
    rw [P'.side_cuffSide_eq_image q sq] at hΦx₀_side
    obtain ⟨v', _, hv'⟩ := hΦx₀_side; exact ⟨v', hv'⟩
  have hcont : ContinuousAt (fun x : (P.hex q).carrier ↦ (Φ q x : ℍ)) x₀ :=
    (continuous_subtype_val.comp (Φ q).continuous).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont w hw_pos
  refine ⟨δ / 2, half_pos hδ, fun x hx ↦ ?_⟩
  have hdist_Φ : dist (Φ q x : ℍ) (Φ q x₀ : ℍ) < w :=
    hball (by change dist (x : ℍ) (x₀ : ℍ) < δ; linarith)
  have hinf_lt : Metric.infDist (Φ q x : ℍ) (Set.range (geodesicLine (P'.axis q sq))) < w :=
    lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hΦx₀_axis) hdist_Φ
  have hγ : φ (g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹) =
      φ g_ref * (P'.gen q sq) ^ n * (P'.cuffBase q sq b)⁻¹ := by
    rw [map_mul, map_mul, map_zpow, map_inv, ← P.map_gen φ hhyp hccw, ← P.map_cuffBase φ hhyp hccw]
  have h1 : P.twistRaw φ hhyp hccw Φ w
        ⟨g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b, x⟩ =
      symmCollarTwist L' w (α q sq)
        (P.baseRaw φ hhyp hccw Φ
          ⟨g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b, x⟩) := by
    rw [P.twistRaw_def, P.twistTileMap_def, P.baseRaw_def]; dsimp only
    rw [P'.pantsCollarTwist_cuff_collapse hw α q b sq hinf_lt, hγ,
      P'.smul_cuffTwist_eq w α (φ g_ref) q sq b n]
  have hΦx_cl : (Φ q x : ℍ) ∈ closure (leftHalfPlane (P'.axis q sq)) := by
    have h := ((P'.hex q).mem_carrier_iff (Φ q x : ℍ)).1 (Φ q x).2 (cuffSide sq)
    rwa [P'.leftHalfPlane_cuffSide q sq] at h
  have hbase_cl : P.baseRaw φ hhyp hccw Φ
      ⟨g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b, x⟩ ∈
      closure (leftHalfPlane L') := by
    rw [P.baseRaw_def]; dsimp only [L']
    rw [hγ, Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul,
      mem_closure_leftHalfPlane_mul_iff, inv_smul_smul,
      ← P'.gen_zpow_closure_leftHalfPlane q sq n]
    refine Set.smul_mem_smul_set ?_
    cases b
    · simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one,
        Subgroup.coe_one, one_smul]
      exact hΦx_cl
    · exact (P'.cuffBase_inv_smul_reflection_mem_closure_leftHalfPlane q sq _).2 hΦx_cl
  refine ⟨h1, hbase_cl, fun hrange ↦ ?_⟩
  have hΦx_on : (Φ q x : ℍ) ∈ Set.range (geodesicLine (P'.axis q sq)) := by
    rw [P.baseRaw_def] at hrange; dsimp only [L'] at hrange
    rw [hγ, Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul] at hrange
    obtain ⟨t, ht⟩ := hrange
    rw [← smul_geodesicLine] at ht
    have hcancel := MulAction.injective (φ g_ref : PSL(2, ℝ)) ht
    have h2 : (((P'.cuffBase q sq b)⁻¹ : Γ') : PSL(2, ℝ)) •
        (if b then geodesicReflection (P'.seam q) (Φ q x : ℍ) else (Φ q x : ℍ)) =
        geodesicLine (P'.axis q sq) (t - n * translationLength (P'.isHyperbolic q sq)) := by
      have := congrArg ((((P'.gen q sq) ^ (-n) : Γ') : PSL(2, ℝ)) • ·) hcancel.symm
      rw [← mul_smul, ← Subgroup.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero,
        Subgroup.coe_one, one_smul, P'.gen_zpow_smul_geodesicLine_axis] at this
      simpa [sub_eq_add_neg] using this
    cases b
    · simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one,
        Subgroup.coe_one, one_smul] at h2
      exact ⟨_, h2.symm⟩
    · have h2' : Metric.infDist (geodesicReflection (P'.seam q) (Φ q x : ℍ))
          (Set.range (geodesicLine ((P'.cuffBase q sq true : PSL(2, ℝ)) * P'.axis q sq))) = 0 := by
        refine Metric.infDist_zero_of_mem ⟨t - n * translationLength (P'.isHyperbolic q sq), ?_⟩
        rw [← smul_geodesicLine, ← h2, ← mul_smul]
        simp
      rw [P'.infDist_geodesicReflection_cuffBase_axis q sq] at h2'
      have hcl : IsClosed (Set.range (geodesicLine (P'.axis q sq))) :=
        (isometry_geodesicLine _).isClosedEmbedding.isClosed_range
      exact (hcl.mem_iff_infDist_zero (Set.range_nonempty _)).2 h2'
  have hΦx_side : (Φ q x : ℍ) ∈ (P'.hex q).side (cuffSide sq) := by
    refine mem_side_of_carrier_and_range (Φ q x).2 ?_
    obtain ⟨t, ht⟩ := hΦx_on
    exact ⟨t - P'.cuffOrigin q sq, by rw [P'.geodesicLine_cuffSide q sq, add_sub_cancel, ht]⟩
  exact (P.matching_mem_side_iff φ hhyp hccw hΦ q (cuffSide sq) x).1 hΦx_side

private abbrev CuffSideEmbedProp (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    (Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier)
    (w : ℝ) (g_ref : Γ) (q : ι) (sq : Fin 3) (w₀ : ℝ) : Prop :=
  let P' := P.map φ hhyp hccw
  let L' := (φ g_ref : PSL(2, ℝ)) * P'.axis q sq
  let z_src := (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀
  let z_tgt := (φ g_ref : PSL(2, ℝ)) • geodesicLine (P'.axis q sq)
    (P.cuffAffine φ hhyp hccw q sq w₀ + P.cuffTwistShift φ hhyp hccw q sq)
  ∃ r_side : ℝ, 0 < r_side ∧
    (∀ u : P.Tile, P.tileIdx u ∈ P.cuffStarSide g_ref q sq w₀ →
      dist (P.sourceMap u) z_src ≤ r_side →
      P.twistRaw φ hhyp hccw Φ w u =
        symmCollarTwist L' w (P.cuffTwistShift φ hhyp hccw q sq)
          (P.baseRaw φ hhyp hccw Φ u) ∧
      P.twistRaw φ hhyp hccw Φ w u ∈ closure (leftHalfPlane L') ∧
      (P.twistRaw φ hhyp hccw Φ w u ∈ Set.range (geodesicLine L') →
        ∃ (n : ℤ) (b : Bool),
          u.1 = g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹ ∧
          u.2.1 = q ∧ u.2.2.1 = b ∧
          (u.2.2.2 : ℍ) ∈ (P.hex u.2.1).side (cuffSide sq))) ∧
    (∀ u₁ u₂ : P.Tile,
      P.tileIdx u₁ ∈ P.cuffStarSide g_ref q sq w₀ →
      P.tileIdx u₂ ∈ P.cuffStarSide g_ref q sq w₀ →
      dist (P.sourceMap u₁) z_src ≤ r_side →
      dist (P.sourceMap u₂) z_src ≤ r_side →
      P.twistRaw φ hhyp hccw Φ w u₁ = P.twistRaw φ hhyp hccw Φ w u₂ →
      P.mkGlued u₁ = P.mkGlued u₂) ∧
    (∀ r : ℝ, 0 < r → r ≤ r_side → ∃ ε : ℝ, 0 < ε ∧
      Metric.ball z_tgt ε ∩ closure (leftHalfPlane L') ⊆
        P.twistRaw φ hhyp hccw Φ w ''
          {u : P.Tile | P.tileIdx u ∈ P.cuffStarSide g_ref q sq w₀ ∧
            dist (P.sourceMap u) z_src < r})

private theorem local_cuffStarSide_embed_one (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    {Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier}
    (hΦ : P.MatchesSides φ hhyp hccw Φ) {w : ℝ} (hw : (P.map φ hhyp hccw).IsCollarWidth w)
    (g_ref : Γ) (q : ι) (sq : Fin 3) (w₀ : ℝ)
    (n : ℤ) (b : Bool) (x₀ : (P.hex q).carrier)
    (hstar : P.cuffStarSide g_ref q sq w₀ =
      {(g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b)})
    (hx₀_cuff : (x₀ : ℍ) ∈ (P.hex q).side (cuffSide sq))
    (hx₀_only : ∀ j : Fin 6, j ≠ cuffSide sq → (x₀ : ℍ) ∉ (P.hex q).side j)
    (hx₀_sm : P.sourceMap ⟨g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹, q, b, x₀⟩ =
      (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀) :
    P.CuffSideEmbedProp φ hhyp hccw Φ w g_ref q sq w₀ := by
  let P' := P.map φ hhyp hccw
  set α := P.cuffTwistShift φ hhyp hccw
  set L' := (φ g_ref : PSL(2, ℝ)) * P'.axis q sq
  set z_src := (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀
  set z_base := (φ g_ref : PSL(2, ℝ)) •
    geodesicLine (P'.axis q sq) (P.cuffAffine φ hhyp hccw q sq w₀)
  set z_tgt := (φ g_ref : PSL(2, ℝ)) • geodesicLine (P'.axis q sq)
    (P.cuffAffine φ hhyp hccw q sq w₀ + α q sq)
  have hz_tgt_eq : z_tgt = symmCollarTwist L' w (α q sq) z_base := by
    dsimp only [z_tgt, z_base, L']
    rw [smul_geodesicLine, smul_geodesicLine, symmCollarTwist_geodesicLine]
  let γ₀ : Γ := g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹
  obtain ⟨r_c, hr_c, hcol⟩ :=
    P.cuff_tile_collar_collapse φ hhyp hccw hΦ hw g_ref q sq n b x₀ hx₀_cuff
  have hΦx₀_side : (Φ q x₀ : ℍ) ∈ (P'.hex q).side (cuffSide sq) :=
    (P.matching_mem_side_iff φ hhyp hccw hΦ q (cuffSide sq) x₀).2 hx₀_cuff
  have hΦx₀_only : ∀ j : Fin 6, j ≠ cuffSide sq → (Φ q x₀ : ℍ) ∉ (P'.hex q).side j :=
    fun j hj hm ↦ hx₀_only j hj ((P.matching_mem_side_iff φ hhyp hccw hΦ q j x₀).1 hm)
  obtain ⟨W, hW_open, hW_mem, hW_sub⟩ :=
    (P'.hex q).exists_open_nhds_of_mem_side_only hΦx₀_side hΦx₀_only
  have hγ₀_map : φ γ₀ = φ g_ref * (P'.gen q sq) ^ n * (P'.cuffBase q sq b)⁻¹ := by
    dsimp only [γ₀]
    rw [map_mul, map_mul, map_zpow, map_inv, ← P.map_gen φ hhyp hccw, ← P.map_cuffBase φ hhyp hccw]
  have hbase_x₀ : P.baseRaw φ hhyp hccw Φ ⟨γ₀, q, b, x₀⟩ = z_base :=
    P.baseRaw_cuffSide φ hhyp hccw hΦ g_ref q sq b n x₀ hx₀_cuff hx₀_sm
  refine ⟨r_c, hr_c, ?_, ?_, ?_⟩
  · rintro ⟨γu, pu, bu, xu⟩ hu hud
    rw [hstar] at hu
    simp only [tileIdx_mk, Set.mem_singleton_iff, Prod.mk.injEq] at hu
    obtain ⟨hγu, hpu, hbu⟩ := hu
    subst pu; subst bu; subst γu
    have hdx : dist (xu : ℍ) (x₀ : ℍ) ≤ r_c := by
      rwa [← P.dist_sourceMap_same_tile γ₀ q b xu x₀, hx₀_sm]
    obtain ⟨h1, hcl, hon⟩ := hcol xu hdx
    refine ⟨h1, ?_, fun hrg ↦ ⟨n, b, rfl, rfl, rfl, ?_⟩⟩
    · rw [h1, symmCollarTwist_mem_closure_leftHalfPlane_iff]; exact hcl
    · rw [h1, symmCollarTwist_mem_range_geodesicLine_iff] at hrg; exact hon hrg
  · intro u₁ u₂ hu₁ hu₂ hd₁ hd₂ heq
    rcases u₁ with ⟨γ₁, p₁, b₁, x₁⟩; rcases u₂ with ⟨γ₂, p₂, b₂, x₂⟩
    rw [hstar] at hu₁ hu₂
    simp only [tileIdx_mk, Set.mem_singleton_iff, Prod.mk.injEq] at hu₁ hu₂
    obtain ⟨hγ₁, hp₁, hb₁⟩ := hu₁; obtain ⟨hγ₂, hp₂, hb₂⟩ := hu₂
    subst p₁; subst b₁; subst p₂; subst b₂; subst γ₁; subst γ₂
    have h1 := (hcol x₁ (by rwa [← P.dist_sourceMap_same_tile γ₀ q b x₁ x₀, hx₀_sm])).1
    have h2 := (hcol x₂ (by rwa [← P.dist_sourceMap_same_tile γ₀ q b x₂ x₀, hx₀_sm])).1
    rw [h1, h2] at heq
    have hbase_eq := (symmCollarTwist L' w (α q sq)).injective heq
    rw [P.baseRaw_def, P.baseRaw_def] at hbase_eq; dsimp only at hbase_eq
    have hcancel := MulAction.injective (φ γ₀ : PSL(2, ℝ)) hbase_eq
    have hΦeq : (Φ q x₁ : ℍ) = (Φ q x₂ : ℍ) := by
      cases b
      · simpa using hcancel
      · exact (geodesicReflection (P'.seam q)).injective (by simpa using hcancel)
    rw [(Φ q).injective (Subtype.ext hΦeq)]
  · intro r hr hrr
    have hcont_inv : ContinuousAt (fun y : (P'.hex q).carrier ↦ ((Φ q).symm y : ℍ)) (Φ q x₀) :=
      (continuous_subtype_val.comp (Φ q).symm.continuous).continuousAt
    obtain ⟨ρ₁, hρ₁, hinv_ball⟩ := Metric.continuousAt_iff.1 hcont_inv r hr
    obtain ⟨ρ₂, hρ₂, hW_ball⟩ := Metric.isOpen_iff.1 hW_open (Φ q x₀ : ℍ) hW_mem
    set ρ := min ρ₁ ρ₂
    have hρ : 0 < ρ := lt_min hρ₁ hρ₂
    have hT_cont : ContinuousAt (symmCollarTwist L' w (α q sq)).symm z_tgt :=
      (symmCollarTwist L' w (α q sq)).symm.continuous.continuousAt
    obtain ⟨ε, hε, hT_ball⟩ := Metric.continuousAt_iff.1 hT_cont ρ hρ
    refine ⟨ε, hε, fun z ⟨hz_ball, hz_L⟩ ↦ ?_⟩
    set w_b := (symmCollarTwist L' w (α q sq)).symm z
    have hwb_ball : dist w_b z_base < ρ := by
      have h1 : (symmCollarTwist L' w (α q sq)).symm z_tgt = z_base := by
        rw [hz_tgt_eq, Homeomorph.symm_apply_apply]
      rw [← h1]; exact hT_ball hz_ball
    have hwb_L : w_b ∈ closure (leftHalfPlane L') := by
      rw [← symmCollarTwist_mem_closure_leftHalfPlane_iff L' w (α q sq),
        Homeomorph.apply_symm_apply]
      exact hz_L
    set y : ℍ := if b then geodesicReflection (P'.seam q) (((φ γ₀ : PSL(2, ℝ)))⁻¹ • w_b)
      else (((φ γ₀ : PSL(2, ℝ)))⁻¹ • w_b)
    have hy_dist : dist y (Φ q x₀ : ℍ) < ρ := by
      have hd_eq : dist y (Φ q x₀ : ℍ) = dist w_b z_base := by
        rw [← hbase_x₀, P.baseRaw_def]; dsimp only [y]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← (isometry_smul ℍ (φ γ₀ : PSL(2, ℝ))).dist_eq, smul_inv_smul]
        · simp only [↓reduceIte]
          rw [← (geodesicReflection (P'.seam q)).dist_eq, geodesicReflection_geodesicReflection,
            ← (isometry_smul ℍ (φ γ₀ : PSL(2, ℝ))).dist_eq, smul_inv_smul]
      rwa [hd_eq]
    have hy_W : y ∈ W := hW_ball (lt_of_lt_of_le hy_dist (min_le_right _ _))
    have hy_L : y ∈ closure (leftHalfPlane (P'.axis q sq)) := by
      have h1 : ((φ g_ref : PSL(2, ℝ)))⁻¹ • w_b ∈ closure (leftHalfPlane (P'.axis q sq)) :=
        (mem_closure_leftHalfPlane_mul_iff _ _ _).1 hwb_L
      have h2 : (((P'.gen q sq) ^ (-n) : Γ') : PSL(2, ℝ)) •
          (((φ g_ref : PSL(2, ℝ)))⁻¹ • w_b) ∈ closure (leftHalfPlane (P'.axis q sq)) := by
        rw [← P'.gen_zpow_closure_leftHalfPlane q sq (-n)]
        exact Set.smul_mem_smul_set h1
      have h3 : ((P'.cuffBase q sq b : PSL(2, ℝ))⁻¹ • (((φ γ₀ : PSL(2, ℝ)))⁻¹ • w_b)) =
          (((P'.gen q sq) ^ (-n) : Γ') : PSL(2, ℝ)) • (((φ g_ref : PSL(2, ℝ)))⁻¹ • w_b) := by
        rw [← mul_smul, ← mul_smul, hγ₀_map]
        congr 1
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, zpow_neg,
          Subgroup.coe_zpow]
        group
      cases b
      · simp only [y, Bool.false_eq_true, ↓reduceIte]
        have h3' : ((φ γ₀ : PSL(2, ℝ)))⁻¹ • w_b =
            (((P'.gen q sq) ^ (-n) : Γ') : PSL(2, ℝ)) • (((φ g_ref : PSL(2, ℝ)))⁻¹ • w_b) := by
          simpa [cuffBase_def] using h3
        rwa [h3']
      · simp only [y, ↓reduceIte]
        rw [← P'.cuffBase_inv_smul_reflection_mem_closure_leftHalfPlane q sq,
          geodesicReflection_geodesicReflection, h3]
        exact h2
    have hy_car : y ∈ (P'.hex q).carrier :=
      hW_sub ⟨hy_W, by rwa [P'.leftHalfPlane_cuffSide q sq]⟩
    set xu : (P.hex q).carrier := (Φ q).symm ⟨y, hy_car⟩
    have hxu_dist : dist (xu : ℍ) (x₀ : ℍ) < r := by
      have hd_sub : dist (⟨y, hy_car⟩ : (P'.hex q).carrier) (Φ q x₀) < ρ₁ := by
        rw [Subtype.dist_eq]; exact lt_of_lt_of_le hy_dist (min_le_left _ _)
      have h1 := hinv_ball hd_sub
      simpa [xu] using h1
    have hxu_sm_dist : dist (P.sourceMap ⟨γ₀, q, b, xu⟩) z_src < r := by
      rwa [← hx₀_sm, P.dist_sourceMap_same_tile]
    have hxu_base : P.baseRaw φ hhyp hccw Φ ⟨γ₀, q, b, xu⟩ = w_b := by
      rw [P.baseRaw_def]; dsimp only [xu]; rw [Homeomorph.apply_symm_apply]
      cases b
      · simp [y]
      · simp only [↓reduceIte, y, P']
        rw [geodesicReflection_geodesicReflection, smul_inv_smul]
    refine ⟨⟨γ₀, q, b, xu⟩, ⟨by rw [hstar, P.tileIdx_mk]; exact Set.mem_singleton _, hxu_sm_dist⟩,
      ?_⟩
    have hcol_xu := (hcol xu (hxu_dist.le.trans hrr)).1
    rw [hcol_xu, hxu_base, Homeomorph.apply_symm_apply]

private theorem local_cuffStarSide_embed_two (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    {Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier}
    (hΦ : P.MatchesSides φ hhyp hccw Φ) {w : ℝ} (hw : (P.map φ hhyp hccw).IsCollarWidth w)
    (g_ref : Γ) (q : ι) (sq : Fin 3) (w₀ : ℝ)
    (nF nT : ℤ) (k : Fin 3) (x₀ : (P.hex q).carrier)
    (hshift : g_ref * (P.gen q sq) ^ nF * P.seamShift q k =
      g_ref * (P.gen q sq) ^ nT * (P.cuffBase q sq true)⁻¹)
    (hstar : P.cuffStarSide g_ref q sq w₀ =
      {(g_ref * (P.gen q sq) ^ nF, q, false),
        (g_ref * (P.gen q sq) ^ nF * P.seamShift q k, q, true)})
    (hx₀_cuff : (x₀ : ℍ) ∈ (P.hex q).side (cuffSide sq))
    (hx₀_seam : (x₀ : ℍ) ∈ (P.hex q).side (seamSide k))
    (hx₀_only : ∀ j : Fin 6, j ≠ cuffSide sq → j ≠ seamSide k → (x₀ : ℍ) ∉ (P.hex q).side j)
    (hx₀_sm : P.sourceMap ⟨g_ref * (P.gen q sq) ^ nF, q, false, x₀⟩ =
      (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀) :
    P.CuffSideEmbedProp φ hhyp hccw Φ w g_ref q sq w₀ := by
  let P' := P.map φ hhyp hccw
  set α := P.cuffTwistShift φ hhyp hccw
  set L' := (φ g_ref : PSL(2, ℝ)) * P'.axis q sq
  set z_src := (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀
  set z_base := (φ g_ref : PSL(2, ℝ)) •
    geodesicLine (P'.axis q sq) (P.cuffAffine φ hhyp hccw q sq w₀)
  set z_tgt := (φ g_ref : PSL(2, ℝ)) • geodesicLine (P'.axis q sq)
    (P.cuffAffine φ hhyp hccw q sq w₀ + α q sq)
  have hz_tgt_eq : z_tgt = symmCollarTwist L' w (α q sq) z_base := by
    dsimp only [z_tgt, z_base, L']
    rw [smul_geodesicLine, smul_geodesicLine, symmCollarTwist_geodesicLine]
  let γF : Γ := g_ref * (P.gen q sq) ^ nF
  let γT : Γ := γF * P.seamShift q k
  have hγF_eq : γF = g_ref * (P.gen q sq) ^ nF * (P.cuffBase q sq false)⁻¹ := by
    simp [γF, cuffBase_def]
  have hγT_eq : γT = g_ref * (P.gen q sq) ^ nT * (P.cuffBase q sq true)⁻¹ := hshift
  obtain ⟨rF, hrF, hcolF⟩ :=
    P.cuff_tile_collar_collapse φ hhyp hccw hΦ hw g_ref q sq nF false x₀ hx₀_cuff
  obtain ⟨rT, hrT, hcolT⟩ :=
    P.cuff_tile_collar_collapse φ hhyp hccw hΦ hw g_ref q sq nT true x₀ hx₀_cuff
  set r_side := min rF rT
  have hr_side : 0 < r_side := lt_min hrF hrT
  have hΦx₀_cuff : (Φ q x₀ : ℍ) ∈ (P'.hex q).side (cuffSide sq) :=
    (P.matching_mem_side_iff φ hhyp hccw hΦ q (cuffSide sq) x₀).2 hx₀_cuff
  have hΦx₀_seam : (Φ q x₀ : ℍ) ∈ (P'.hex q).side (seamSide k) :=
    (P.matching_mem_side_iff φ hhyp hccw hΦ q (seamSide k) x₀).2 hx₀_seam
  have hΦx₀_only : ∀ j : Fin 6, j ≠ cuffSide sq → j ≠ seamSide k →
      (Φ q x₀ : ℍ) ∉ (P'.hex q).side j :=
    fun j hj1 hj2 hm ↦ hx₀_only j hj1 hj2 ((P.matching_mem_side_iff φ hhyp hccw hΦ q j x₀).1 hm)
  obtain ⟨W, hW_open, hW_mem, hW_sub⟩ :=
    (P'.hex q).exists_open_nhds_of_mem_two_sides (Φ q x₀).2 hΦx₀_only
  set M' := geodesicBetween ((P'.hex q).vertex (seamSide k)) ((P'.hex q).vertex (seamSide k + 1))
  have hM'_range : Set.range (geodesicLine M') = Set.range (geodesicLine (P'.seamAxis q k)) :=
    P'.range_geodesicLine_seamSide q k
  have hM'_refl : geodesicReflection (P'.seamAxis q k) = geodesicReflection M' :=
    geodesicReflection_eq_of_range_eq hM'_range.symm
  have hM'_orth : AreOrthogonal M' (P'.axis q sq) :=
    (areOrthogonal_of_range_eq hM'_range rfl).2
      (P'.areOrthogonal_seamAxis_axis q
        (P'.ne_oppCuff_of_mem_cuff_and_seam q hΦx₀_cuff hΦx₀_seam))
  have hΦx₀_fix : geodesicReflection M' (Φ q x₀ : ℍ) = (Φ q x₀ : ℍ) :=
    (geodesicReflection_apply_eq_self_iff M' _).2
      (hM'_range.symm ▸ P'.side_seamSide_subset_range q k hΦx₀_seam)
  have hx₀_smT : P.sourceMap ⟨γT, q, true, x₀⟩ = z_src := by
    rw [← P.sourceMap_eq_of_tileStep (P.tileStep_seam γF q k x₀ hx₀_seam)]; exact hx₀_sm
  have hbase_F : P.baseRaw φ hhyp hccw Φ ⟨γF, q, false, x₀⟩ = z_base := by
    have hsm_F : P.sourceMap ⟨g_ref * (P.gen q sq) ^ nF * (P.cuffBase q sq false)⁻¹, q, false, x₀⟩ =
        (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀ := by
      rw [← hγF_eq]; exact hx₀_sm
    have hb := P.baseRaw_cuffSide φ hhyp hccw hΦ g_ref q sq false nF x₀ hx₀_cuff hsm_F
    rwa [← hγF_eq] at hb
  have hbase_T_eq : ∀ x : (P.hex q).carrier,
      P.baseRaw φ hhyp hccw Φ ⟨γT, q, true, x⟩ =
        (φ γF : PSL(2, ℝ)) • geodesicReflection M' (Φ q x : ℍ) := by
    intro x
    rw [P.baseRaw_def]; dsimp only [γT]
    rw [ite_eq_left rfl, map_mul, Subgroup.coe_mul, mul_smul, ← P.map_seamShift φ hhyp hccw,
      P'.seamShift_smul_geodesicReflection q k, hM'_refl]
  refine ⟨r_side, hr_side, ?_, ?_, ?_⟩
  · rintro ⟨γu, pu, bu, xu⟩ hu hud
    rw [hstar] at hu
    simp only [tileIdx_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hu
    rcases hu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hdx : dist (xu : ℍ) (x₀ : ℍ) ≤ rF :=
        (by rwa [← P.dist_sourceMap_same_tile γF pu false xu x₀, hx₀_sm] :
          dist (xu : ℍ) (x₀ : ℍ) ≤ r_side).trans (min_le_left _ _)
      obtain ⟨h1, hcl, hon⟩ := hcolF xu hdx
      rw [← hγF_eq] at h1 hcl hon
      refine ⟨h1, ?_, fun hrg ↦ ⟨nF, false, hγF_eq, rfl, rfl, ?_⟩⟩
      · rw [h1, symmCollarTwist_mem_closure_leftHalfPlane_iff]; exact hcl
      · rw [h1, symmCollarTwist_mem_range_geodesicLine_iff] at hrg; exact hon hrg
    · have hdx : dist (xu : ℍ) (x₀ : ℍ) ≤ rT :=
        (by rwa [← P.dist_sourceMap_same_tile γT pu true xu x₀, hx₀_smT] :
          dist (xu : ℍ) (x₀ : ℍ) ≤ r_side).trans (min_le_right _ _)
      obtain ⟨h1, hcl, hon⟩ := hcolT xu hdx
      rw [← hγT_eq] at h1 hcl hon
      refine ⟨h1, ?_, fun hrg ↦ ⟨nT, true, hγT_eq, rfl, rfl, ?_⟩⟩
      · rw [h1, symmCollarTwist_mem_closure_leftHalfPlane_iff]; exact hcl
      · rw [h1, symmCollarTwist_mem_range_geodesicLine_iff] at hrg; exact hon hrg
  · intro u₁ u₂ hu₁ hu₂ hd₁ hd₂ heq
    have hcol_u : ∀ u : P.Tile, P.tileIdx u ∈ P.cuffStarSide g_ref q sq w₀ →
        dist (P.sourceMap u) z_src ≤ r_side →
        P.twistRaw φ hhyp hccw Φ w u =
          symmCollarTwist L' w (α q sq) (P.baseRaw φ hhyp hccw Φ u) := by
      rintro ⟨γu, pu, bu, xu⟩ hu hud
      rw [hstar] at hu
      simp only [tileIdx_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have h1 := (hcolF xu ((by rwa [← P.dist_sourceMap_same_tile γF pu false xu x₀,
            hx₀_sm] : dist (xu : ℍ) (x₀ : ℍ) ≤ r_side).trans (min_le_left _ _))).1
        rwa [← hγF_eq] at h1
      · have h1 := (hcolT xu ((by rwa [← P.dist_sourceMap_same_tile γT pu true xu x₀,
            hx₀_smT] : dist (xu : ℍ) (x₀ : ℍ) ≤ r_side).trans (min_le_right _ _))).1
        rwa [← hγT_eq] at h1
    rw [hcol_u u₁ hu₁ hd₁, hcol_u u₂ hu₂ hd₂] at heq
    have hbase_eq := (symmCollarTwist L' w (α q sq)).injective heq
    rcases u₁ with ⟨g₁, p₁, b₁, x₁⟩; rcases u₂ with ⟨g₂, p₂, b₂, x₂⟩
    rw [hstar] at hu₁ hu₂
    simp only [tileIdx_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hu₁ hu₂
    rcases hu₁ with ⟨h1g, h1p, h1b⟩ | ⟨h1g, h1p, h1b⟩ <;>
    rcases hu₂ with ⟨h2g, h2p, h2b⟩ | ⟨h2g, h2p, h2b⟩ <;>
    (subst p₁; subst b₁; subst p₂; subst b₂; subst g₁; subst g₂)
    · rw [P.baseRaw_def, P.baseRaw_def] at hbase_eq; dsimp only at hbase_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hbase_eq
      rw [(Φ q).injective (Subtype.ext (MulAction.injective (φ γF : PSL(2, ℝ)) hbase_eq))]
    · rw [hbase_T_eq x₂, P.baseRaw_def] at hbase_eq; dsimp only at hbase_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hbase_eq
      exact P.mkGlued_eq_of_refl_seam φ hhyp hccw hΦ γF q k x₁ x₂
        (MulAction.injective (φ γF : PSL(2, ℝ)) hbase_eq)
    · rw [hbase_T_eq x₁, P.baseRaw_def] at hbase_eq; dsimp only at hbase_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hbase_eq
      exact (P.mkGlued_eq_of_refl_seam φ hhyp hccw hΦ γF q k x₂ x₁
        (MulAction.injective (φ γF : PSL(2, ℝ)) hbase_eq.symm)).symm
    · rw [hbase_T_eq x₁, hbase_T_eq x₂] at hbase_eq
      have hΦeq := (geodesicReflection M').injective
        (MulAction.injective (φ γF : PSL(2, ℝ)) hbase_eq)
      rw [(Φ q).injective (Subtype.ext hΦeq)]
  · intro r hr hrr
    have hcont_inv : ContinuousAt (fun y : (P'.hex q).carrier ↦ ((Φ q).symm y : ℍ)) (Φ q x₀) :=
      (continuous_subtype_val.comp (Φ q).symm.continuous).continuousAt
    obtain ⟨ρ₁, hρ₁, hinv_ball⟩ := Metric.continuousAt_iff.1 hcont_inv r hr
    have hW'_open : IsOpen (W ∩ (geodesicReflection M') ⁻¹' W) :=
      hW_open.inter (hW_open.preimage (geodesicReflection M').continuous)
    have hW'_mem : (Φ q x₀ : ℍ) ∈ W ∩ (geodesicReflection M') ⁻¹' W :=
      ⟨hW_mem, by simpa [hΦx₀_fix] using hW_mem⟩
    obtain ⟨ρ₂, hρ₂, hW'_ball⟩ := Metric.isOpen_iff.1 hW'_open (Φ q x₀ : ℍ) hW'_mem
    set ρ := min ρ₁ ρ₂
    have hρ : 0 < ρ := lt_min hρ₁ hρ₂
    have hT_cont : ContinuousAt (symmCollarTwist L' w (α q sq)).symm z_tgt :=
      (symmCollarTwist L' w (α q sq)).symm.continuous.continuousAt
    obtain ⟨ε, hε, hT_ball⟩ := Metric.continuousAt_iff.1 hT_cont ρ hρ
    refine ⟨ε, hε, fun z ⟨hz_ball, hz_L⟩ ↦ ?_⟩
    set w_b := (symmCollarTwist L' w (α q sq)).symm z
    have hwb_ball : dist w_b z_base < ρ := by
      have h1 : (symmCollarTwist L' w (α q sq)).symm z_tgt = z_base := by
        rw [hz_tgt_eq, Homeomorph.symm_apply_apply]
      rw [← h1]; exact hT_ball hz_ball
    have hwb_L : w_b ∈ closure (leftHalfPlane L') := by
      rw [← symmCollarTwist_mem_closure_leftHalfPlane_iff L' w (α q sq),
        Homeomorph.apply_symm_apply]
      exact hz_L
    set y : ℍ := ((φ γF : PSL(2, ℝ)))⁻¹ • w_b
    have hy_dist : dist y (Φ q x₀ : ℍ) < ρ := by
      have hbase_F' : (φ γF : PSL(2, ℝ)) • (Φ q x₀ : ℍ) = z_base := by
        rw [← hbase_F, P.baseRaw_def]; rfl
      have hd_eq : dist y (Φ q x₀ : ℍ) = dist w_b z_base := by
        rw [← hbase_F']
        simpa [y, inv_smul_smul] using
          (isometry_smul ℍ ((φ γF : PSL(2, ℝ)))⁻¹).dist_eq w_b
            ((φ γF : PSL(2, ℝ)) • (Φ q x₀ : ℍ))
      rwa [hd_eq]
    have hy_W' : y ∈ W ∩ (geodesicReflection M') ⁻¹' W :=
      hW'_ball (lt_of_lt_of_le hy_dist (min_le_right _ _))
    have hy_L : y ∈ closure (leftHalfPlane (P'.axis q sq)) := by
      have h1 : ((φ g_ref : PSL(2, ℝ)))⁻¹ • w_b ∈ closure (leftHalfPlane (P'.axis q sq)) :=
        (mem_closure_leftHalfPlane_mul_iff _ _ _).1 hwb_L
      have h2 : (((P'.gen q sq) ^ (-nF) : Γ') : PSL(2, ℝ)) •
          (((φ g_ref : PSL(2, ℝ)))⁻¹ • w_b) ∈ closure (leftHalfPlane (P'.axis q sq)) := by
        rw [← P'.gen_zpow_closure_leftHalfPlane q sq (-nF)]
        exact Set.smul_mem_smul_set h1
      have hy_eq : y = (((P'.gen q sq) ^ (-nF) : Γ') : PSL(2, ℝ)) •
          (((φ g_ref : PSL(2, ℝ)))⁻¹ • w_b) := by
        dsimp only [y, γF]
        rw [map_mul, map_zpow, Subgroup.coe_mul, mul_inv_rev, mul_smul, ← P.map_gen φ hhyp hccw]
        congr 1; simp [P']
      rwa [hy_eq]
    have huniv : y ∈ closure (leftHalfPlane M') ∪ closure (rightHalfPlane M') := by
      rw [closure_leftHalfPlane_union_closure_rightHalfPlane]; trivial
    rcases huniv with hyM | hyR
    · have hy_car : y ∈ (P'.hex q).carrier :=
        hW_sub ⟨⟨hy_W'.1, by rwa [P'.leftHalfPlane_cuffSide q sq]⟩, hyM⟩
      set xu : (P.hex q).carrier := (Φ q).symm ⟨y, hy_car⟩
      have hxu_dist : dist (xu : ℍ) (x₀ : ℍ) < r := by
        have hd_sub : dist (⟨y, hy_car⟩ : (P'.hex q).carrier) (Φ q x₀) < ρ₁ := by
          rw [Subtype.dist_eq]; exact lt_of_lt_of_le hy_dist (min_le_left _ _)
        simpa [xu] using hinv_ball hd_sub
      have hxu_sm_dist : dist (P.sourceMap ⟨γF, q, false, xu⟩) z_src < r := by
        rwa [← hx₀_sm, P.dist_sourceMap_same_tile]
      have hcol_xu := (hcolF xu ((hxu_dist.le.trans hrr).trans (min_le_left _ _))).1
      rw [← hγF_eq] at hcol_xu
      refine ⟨⟨γF, q, false, xu⟩, ⟨by rw [hstar, P.tileIdx_mk]; left; rfl, hxu_sm_dist⟩, ?_⟩
      rw [hcol_xu]
      have hbase_xu : P.baseRaw φ hhyp hccw Φ ⟨γF, q, false, xu⟩ = w_b := by
        rw [P.baseRaw_def]; dsimp only [xu]; simp [y]
      rw [hbase_xu, Homeomorph.apply_symm_apply]
    · set y' := geodesicReflection M' y
      have hy'_dist : dist y' (Φ q x₀ : ℍ) < ρ := by
        have : dist y' (Φ q x₀ : ℍ) = dist y (Φ q x₀ : ℍ) := by
          conv_lhs => rw [← hΦx₀_fix]
          exact (geodesicReflection M').dist_eq y (Φ q x₀ : ℍ)
        rwa [this]
      have hy'_L : y' ∈ closure (leftHalfPlane (P'.axis q sq)) :=
        (geodesicReflection_mem_closure_leftHalfPlane_of_areOrthogonal hM'_orth y).2 hy_L
      have hy'_M : y' ∈ closure (leftHalfPlane M') :=
        (refl_mem_closure_leftHalfPlane_iff M' y).2 hyR
      have hy'_car : y' ∈ (P'.hex q).carrier :=
        hW_sub ⟨⟨hy_W'.2, by rwa [P'.leftHalfPlane_cuffSide q sq]⟩, hy'_M⟩
      set xu : (P.hex q).carrier := (Φ q).symm ⟨y', hy'_car⟩
      have hxu_dist : dist (xu : ℍ) (x₀ : ℍ) < r := by
        have hd_sub : dist (⟨y', hy'_car⟩ : (P'.hex q).carrier) (Φ q x₀) < ρ₁ := by
          rw [Subtype.dist_eq]; exact lt_of_lt_of_le hy'_dist (min_le_left _ _)
        simpa [xu] using hinv_ball hd_sub
      have hxu_sm_dist : dist (P.sourceMap ⟨γT, q, true, xu⟩) z_src < r := by
        rwa [← hx₀_smT, P.dist_sourceMap_same_tile]
      have hcol_xu := (hcolT xu ((hxu_dist.le.trans hrr).trans (min_le_right _ _))).1
      rw [← hγT_eq] at hcol_xu
      refine ⟨⟨γT, q, true, xu⟩,
        ⟨by rw [hstar, P.tileIdx_mk]; right; rfl, hxu_sm_dist⟩, ?_⟩
      rw [hcol_xu, hbase_T_eq xu]
      have hbase_xu : (φ γF : PSL(2, ℝ)) • geodesicReflection M' (Φ q xu : ℍ) = w_b := by
        dsimp only [xu]; rw [Homeomorph.apply_symm_apply]
        simp [y', geodesicReflection_geodesicReflection, y]
      rw [hbase_xu, Homeomorph.apply_symm_apply]

/-- **Local embedding on one side of a cuff axis (`cuffStarSide`)**: establishes collapse onto
the single cuff collar twist, half-plane containment and boundary detection, same-side
injectivity, and half-ball neighborhood surjectivity. -/
theorem local_cuffStarSide_embed (P : PantsDecomposition Γ ι) (φ : Γ ≃* Γ')
    (hhyp : ∀ p s, IsHyperbolic (φ (P.gen p s) : PSL(2, ℝ)))
    (hccw : ∀ p, IsCCWInwardTriple
      (hyperbolicAxis (hhyp p 0)) (hyperbolicAxis (hhyp p 1)) (hyperbolicAxis (hhyp p 2)))
    {Φ : ∀ p : ι, (P.hex p).carrier ≃ₜ ((P.map φ hhyp hccw).hex p).carrier}
    (hΦ : P.MatchesSides φ hhyp hccw Φ) {w : ℝ} (hw : (P.map φ hhyp hccw).IsCollarWidth w)
    (g_ref : Γ) (q : ι) (sq : Fin 3) (w₀ : ℝ) :
    let P' := P.map φ hhyp hccw
    let L' := (φ g_ref : PSL(2, ℝ)) * P'.axis q sq
    let z_src := (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀
    let z_tgt := (φ g_ref : PSL(2, ℝ)) • geodesicLine (P'.axis q sq)
      (P.cuffAffine φ hhyp hccw q sq w₀ + P.cuffTwistShift φ hhyp hccw q sq)
    ∃ r_side : ℝ, 0 < r_side ∧
      (∀ u : P.Tile, P.tileIdx u ∈ P.cuffStarSide g_ref q sq w₀ →
        dist (P.sourceMap u) z_src ≤ r_side →
        P.twistRaw φ hhyp hccw Φ w u =
          symmCollarTwist L' w (P.cuffTwistShift φ hhyp hccw q sq)
            (P.baseRaw φ hhyp hccw Φ u) ∧
        P.twistRaw φ hhyp hccw Φ w u ∈ closure (leftHalfPlane L') ∧
        (P.twistRaw φ hhyp hccw Φ w u ∈ Set.range (geodesicLine L') →
          ∃ (n : ℤ) (b : Bool),
            u.1 = g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b)⁻¹ ∧
            u.2.1 = q ∧ u.2.2.1 = b ∧
            (u.2.2.2 : ℍ) ∈ (P.hex u.2.1).side (cuffSide sq))) ∧
      (∀ u₁ u₂ : P.Tile,
        P.tileIdx u₁ ∈ P.cuffStarSide g_ref q sq w₀ →
        P.tileIdx u₂ ∈ P.cuffStarSide g_ref q sq w₀ →
        dist (P.sourceMap u₁) z_src ≤ r_side →
        dist (P.sourceMap u₂) z_src ≤ r_side →
        P.twistRaw φ hhyp hccw Φ w u₁ = P.twistRaw φ hhyp hccw Φ w u₂ →
        P.mkGlued u₁ = P.mkGlued u₂) ∧
      (∀ r : ℝ, 0 < r → r ≤ r_side → ∃ ε : ℝ, 0 < ε ∧
        Metric.ball z_tgt ε ∩ closure (leftHalfPlane L') ⊆
          P.twistRaw φ hhyp hccw Φ w ''
            {u : P.Tile | P.tileIdx u ∈ P.cuffStarSide g_ref q sq w₀ ∧
              dist (P.sourceMap u) z_src < r}) := by
  rcases P.cuffStarSide_dichotomy g_ref q sq w₀ with
    ⟨n, b, x₀, hstar, hx₀_cuff, hx₀_only, hx₀_sm⟩ |
    ⟨nF, nT, k, x₀, hshift, hstar, hx₀_cuff, hx₀_seam, hx₀_only, hx₀_sm⟩
  · exact P.local_cuffStarSide_embed_one φ hhyp hccw hΦ hw g_ref q sq w₀ n b x₀ hstar
      hx₀_cuff hx₀_only hx₀_sm
  · exact P.local_cuffStarSide_embed_two φ hhyp hccw hΦ hw g_ref q sq w₀ nF nT k x₀ hshift
      hstar hx₀_cuff hx₀_seam hx₀_only hx₀_sm

end PantsDecomposition

end

end

end TauCeti.UpperHalfPlane
