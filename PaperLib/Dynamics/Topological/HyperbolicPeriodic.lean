module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.LocalProduct.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace

import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Topologically Hyperbolic Periodic Points, Plaque Semicontinuity, and Boundary-Index Vacuity

Develops topologically hyperbolic periodic points of split `(r, u)` and index `r` for
homeomorphisms, centered ball conjugacies into stable and unstable sets, Brouwer split and index
uniqueness with `[Nontrivial]` witnesses, upper semicontinuity of local stable and unstable sets,
forward and backward connected-diameter escape, Lewowicz's open-ball plaque inclusion, and
boundary-index vacuity on compact connected topological manifolds.

## Main declarations

- `Dynamics.IsTopHyperbolicPeriodicPtOfSplit`, `Dynamics.topHyperbolicPeriodicPtsOfIndex`,
  `Dynamics.topHyperbolicPeriodicPts`: topologically hyperbolic periodic points of split `(r, u)`,
  fixed index `r`, and all indices `≤ n`, with inversion, iterate, and conjugacy invariance.
- `Dynamics.IsTopHyperbolicPeriodicPtOfSplit.exists_ball_conjugacy`: centered ball conjugacy
  mapping horizontal and vertical slices into `Dynamics.stableSet` and `Dynamics.unstableSet`.
- `Dynamics.IsTopHyperbolicPeriodicPtOfSplit.eq_split`,
  `Dynamics.eq_of_mem_topHyperbolicPeriodicPtsOfIndex`: Brouwer split and index uniqueness,
  accompanied by positive and negative witnesses
  `Dynamics.isTopHyperbolicPeriodicPtOfSplit_linearHyperbolicModel`,
  `Dynamics.zero_mem_topHyperbolicPeriodicPtsOfIndex_linearHyperbolicModel`,
  `Dynamics.not_isTopHyperbolicPeriodicPtOfSplit_refl`, and
  `Dynamics.topHyperbolicPeriodicPtsOfIndex_refl_eq_empty`.
- `Dynamics.exists_pos_localStableSet_subset_thickening`,
  `Dynamics.exists_pos_localUnstableSet_subset_thickening`: upper semicontinuity of local stable
  and unstable sets on compact metric spaces.
- `Dynamics.IsTwoSidedExpansiveWith`:
  `exists_pos_forall_isConnected_diam_zpow_escape_pos`,
  `exists_pos_forall_isConnected_diam_zpow_escape_neg` (forward and backward connected-diameter
  escape), and `exists_pos_forall_connectedComponentIn_stableSet_subset_localStableSet`,
  `exists_pos_forall_connectedComponentIn_unstableSet_subset_localUnstableSet` (Lewowicz open-ball
  stable and unstable plaque inclusions).
- `Dynamics.IsTwoSidedExpansive.topHyperbolicPeriodicPtsOfIndex_self_eq_empty`,
  `Dynamics.IsTwoSidedExpansive.topHyperbolicPeriodicPtsOfIndex_zero_eq_empty`,
  `Dynamics.IsTwoSidedExpansive.topHyperbolicPeriodicPts_eq_biUnion_Ico`: boundary-index vacuity
  (sink index `n` and source index `0`) and saddle-index decomposition on compact connected
  topological `n`-manifolds (`1 ≤ n`).
-/

@[expose] public section

namespace Dynamics

/-! ### Topologically hyperbolic periodic points -/

section TopHyperbolicPeriodicDefs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- `p : X` is topologically hyperbolic periodic of split `(r, u)` for `f : X ≃ₜ X` if some
positive iterate `f ^ k` fixes `p` and is locally conjugate to `linearHyperbolicModel r u`. -/
def IsTopHyperbolicPeriodicPtOfSplit (r u : ℕ) (f : X ≃ₜ X) (p : X) : Prop :=
  ∃ k : ℕ, 0 < k ∧ Function.IsPeriodicPt (⇑f) k p ∧
    ∃ (U : Set X) (V : Set (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u))),
      IsOpen U ∧ IsOpen V ∧ ∃ (hp : p ∈ U) (h : ↥U ≃ₜ ↥V), (h ⟨p, hp⟩).1 = (0, 0) ∧
        (∀ (z : ↥U) (hz : (f ^ k) z ∈ U),
          (h ⟨(f ^ k) z, hz⟩).1 = linearHyperbolicModel r u (h z).1) ∧
        (∀ z : ↥U, linearHyperbolicModel r u (h z).1 ∈ V → (f ^ k) z ∈ U)

/-- Definitional unfolding of `Dynamics.IsTopHyperbolicPeriodicPtOfSplit`. -/
lemma isTopHyperbolicPeriodicPtOfSplit_def (r u : ℕ) (f : X ≃ₜ X) (p : X) :
    IsTopHyperbolicPeriodicPtOfSplit r u f p =
      (∃ k : ℕ, 0 < k ∧ Function.IsPeriodicPt (⇑f) k p ∧
        ∃ (U : Set X) (V : Set (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u))),
          IsOpen U ∧ IsOpen V ∧ ∃ (hp : p ∈ U) (h : ↥U ≃ₜ ↥V), (h ⟨p, hp⟩).1 = (0, 0) ∧
            (∀ (z : ↥U) (hz : (f ^ k) z ∈ U),
              (h ⟨(f ^ k) z, hz⟩).1 = linearHyperbolicModel r u (h z).1) ∧
            (∀ z : ↥U, linearHyperbolicModel r u (h z).1 ∈ V → (f ^ k) z ∈ U)) := rfl

/-- Characterization of `Dynamics.IsTopHyperbolicPeriodicPtOfSplit`. -/
@[simp, grind =] lemma isTopHyperbolicPeriodicPtOfSplit_iff {r u : ℕ} {f : X ≃ₜ X} {p : X} :
    IsTopHyperbolicPeriodicPtOfSplit r u f p ↔
      ∃ k : ℕ, 0 < k ∧ Function.IsPeriodicPt (⇑f) k p ∧
        ∃ (U : Set X) (V : Set (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u))),
          IsOpen U ∧ IsOpen V ∧ ∃ (hp : p ∈ U) (h : ↥U ≃ₜ ↥V), (h ⟨p, hp⟩).1 = (0, 0) ∧
            (∀ (z : ↥U) (hz : (f ^ k) z ∈ U),
              (h ⟨(f ^ k) z, hz⟩).1 = linearHyperbolicModel r u (h z).1) ∧
            (∀ z : ↥U, linearHyperbolicModel r u (h z).1 ∈ V → (f ^ k) z ∈ U) := Iff.rfl

/-- Every topologically hyperbolic periodic point is periodic of some positive period. -/
theorem IsTopHyperbolicPeriodicPtOfSplit.exists_isPeriodicPt {r u : ℕ} {f : X ≃ₜ X} {p : X}
    (hp : IsTopHyperbolicPeriodicPtOfSplit r u f p) :
    ∃ k : ℕ, 0 < k ∧ Function.IsPeriodicPt (⇑f) k p := let ⟨k, hk, hper, _⟩ := hp; ⟨k, hk, hper⟩

private lemma homeomorph_pow_symm_apply (f : X ≃ₜ X) (k : ℕ) (x : X) :
    (f ^ k) ((f.symm ^ k) x) = x := by
  rw [← zpow_natCast, ← zpow_natCast, homeomorph_symm_zpow_apply, ← homeomorph_zpow_add_apply,
    add_neg_cancel, zpow_zero, Homeomorph.one_apply]

private lemma isPeriodicPt_symm_of {f : X ≃ₜ X} {k : ℕ} {p : X}
    (hper : Function.IsPeriodicPt (⇑f) k p) : Function.IsPeriodicPt (⇑f.symm) k p := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← homeomorph_pow_eq_iterate] at hper ⊢
  simpa only [Homeomorph.symm_symm] using
    (congrArg (f.symm ^ k) hper.symm).trans (homeomorph_pow_symm_apply f.symm k p)

/-- Passing from `f` to `f.symm` swaps the split `(r, u)` to `(u, r)`. -/
theorem IsTopHyperbolicPeriodicPtOfSplit.symm {r u : ℕ} {f : X ≃ₜ X} {p : X}
    (hp : IsTopHyperbolicPeriodicPtOfSplit r u f p) :
    IsTopHyperbolicPeriodicPtOfSplit u r f.symm p := by
  obtain ⟨k, hk, hper, U, V, hU, hV, hpU, h, hp0, hconj, hdom⟩ := hp
  let S := Homeomorph.prodComm (EuclideanSpace ℝ (Fin r)) (EuclideanSpace ℝ (Fin u))
  have hSL : ∀ q, S ((linearHyperbolicModel r u).symm q) = linearHyperbolicModel u r (S q) :=
    fun _ ↦ rfl
  refine ⟨k, hk, isPeriodicPt_symm_of hper, U, S.symm ⁻¹' V, hU, hV.preimage S.symm.continuous, hpU,
    h.trans (S.symm.subtype (p := (· ∈ S.symm ⁻¹' V)) (q := (· ∈ V)) fun _ ↦ Iff.rfl).symm,
    by change S (h ⟨p, hpU⟩).1 = (0, 0); rw [hp0]; rfl, fun z hz ↦ ?_, fun z hz' ↦ ?_⟩
  · have hfw : (f ^ k) ((f.symm ^ k) z.1) ∈ U := by rw [homeomorph_pow_symm_apply]; exact z.2
    have hcw := hconj ⟨(f.symm ^ k) z.1, hz⟩ hfw
    rw [show (⟨_, hfw⟩ : ↥U) = z from Subtype.ext (homeomorph_pow_symm_apply f k z.1)] at hcw
    change S (h ⟨(f.symm ^ k) z.1, hz⟩).1 = linearHyperbolicModel u r (S (h z).1)
    rw [← hSL, hcw, (linearHyperbolicModel r u).symm_apply_apply]
  · have hv : (linearHyperbolicModel r u).symm (h z).1 ∈ V := by
      change S.symm (linearHyperbolicModel u r (S (h z).1)) ∈ V at hz'
      simpa only [← hSL, S.symm_apply_apply] using hz'
    let w : ↥U := h.symm ⟨(linearHyperbolicModel r u).symm (h z).1, hv⟩
    have hhw : (h w).1 = (linearHyperbolicModel r u).symm (h z).1 :=
      congrArg Subtype.val (h.apply_symm_apply _)
    have hfw : (f ^ k) w.1 ∈ U :=
      hdom w (by rw [hhw, (linearHyperbolicModel r u).apply_symm_apply]; exact (h z).2)
    have hceq : h ⟨(f ^ k) w.1, hfw⟩ = h z :=
      Subtype.ext <| by rw [hconj w hfw, hhw, (linearHyperbolicModel r u).apply_symm_apply]
    rw [show (f.symm ^ k) z.1 = w.1 by
      rw [← congrArg Subtype.val (h.injective hceq)]
      simpa only [Homeomorph.symm_symm] using homeomorph_pow_symm_apply f.symm k w.1]; exact w.2

/-- Inversion symmetry of `Dynamics.IsTopHyperbolicPeriodicPtOfSplit`. -/
theorem isTopHyperbolicPeriodicPtOfSplit_symm_iff {r u : ℕ} {f : X ≃ₜ X} {p : X} :
    IsTopHyperbolicPeriodicPtOfSplit u r f.symm p ↔ IsTopHyperbolicPeriodicPtOfSplit r u f p :=
  ⟨IsTopHyperbolicPeriodicPtOfSplit.symm, IsTopHyperbolicPeriodicPtOfSplit.symm⟩

/-- Topological conjugacy preserves `Dynamics.IsTopHyperbolicPeriodicPtOfSplit`. -/
theorem IsTopHyperbolicPeriodicPtOfSplit.of_homeomorph {r u : ℕ} {e : X ≃ₜ Y} {f : X ≃ₜ X}
    {g : Y ≃ₜ Y} (hconj : Function.Semiconj e f g) {p : X}
    (hp : IsTopHyperbolicPeriodicPtOfSplit r u f p) :
    IsTopHyperbolicPeriodicPtOfSplit r u g (e p) := by
  obtain ⟨k, hk, hper, U, V, hU, hV, hpU, h, hp0, hfconj, hdom⟩ := hp
  let eU := e.symm.subtype (p := (· ∈ e.symm ⁻¹' U)) (q := (· ∈ U)) fun _ ↦ Iff.rfl
  have hepU' : e p ∈ e.symm ⁻¹' U := by simpa [Set.mem_preimage] using hpU
  have hpow : ∀ y : Y, e.symm ((g ^ k) y) = (f ^ k) (e.symm y) := fun y ↦ e.injective <| by
    have hz : e ((f ^ (k : ℤ)) (e.symm y)) = (g ^ (k : ℤ)) (e (e.symm y)) :=
      semiconj_homeomorph_zpow (e := e.toEquiv) hconj (k : ℤ) (e.symm y)
    rw [zpow_natCast, zpow_natCast, e.apply_symm_apply] at hz; rw [e.apply_symm_apply, hz]
  refine ⟨k, hk, by rw [Function.IsPeriodicPt, Function.IsFixedPt, ← hconj.iterate_right k p,
      hper.eq], e.symm ⁻¹' U, V, hU.preimage e.symm.continuous, hV, hepU', eU.trans h,
    by change (h (eU ⟨e p, hepU'⟩)).1 = (0, 0)
       rw [show eU ⟨e p, hepU'⟩ = ⟨p, hpU⟩ from Subtype.ext (e.symm_apply_apply p)]; exact hp0,
    fun z hz ↦ ?_, fun z hz ↦ by change e.symm ((g ^ k) z.1) ∈ U; rw [hpow]; exact hdom (eU z) hz⟩
  have hfz : (f ^ k) (eU z).1 ∈ U := by change e.symm ((g ^ k) z.1) ∈ U at hz; rwa [hpow] at hz
  change (h ⟨e.symm ((g ^ k) z.1), hz⟩).1 = linearHyperbolicModel r u (h (eU z)).1
  rw [show (⟨_, hz⟩ : ↥U) = ⟨(f ^ k) (eU z).1, hfz⟩ from Subtype.ext (hpow _)]; exact hfconj _ hfz

/-- Topological conjugacy invariance of `Dynamics.IsTopHyperbolicPeriodicPtOfSplit`. -/
theorem isTopHyperbolicPeriodicPtOfSplit_iff_of_homeomorph {r u : ℕ} {e : X ≃ₜ Y} {f : X ≃ₜ X}
    {g : Y ≃ₜ Y} (hconj : Function.Semiconj e f g) (p : X) :
    IsTopHyperbolicPeriodicPtOfSplit r u f p ↔ IsTopHyperbolicPeriodicPtOfSplit r u g (e p) := by
  have hsymm : Function.Semiconj e.symm g f := fun y ↦
    e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])
  exact ⟨fun hp ↦ hp.of_homeomorph hconj,
    fun hp ↦ by simpa only [e.symm_apply_apply] using hp.of_homeomorph hsymm⟩

/-- Every integer iterate `f ^ m` preserves `Dynamics.IsTopHyperbolicPeriodicPtOfSplit`. -/
theorem isTopHyperbolicPeriodicPtOfSplit_zpow_iff {r u : ℕ} {f : X ≃ₜ X} (m : ℤ) (p : X) :
    IsTopHyperbolicPeriodicPtOfSplit r u f ((f ^ m) p) ↔
      IsTopHyperbolicPeriodicPtOfSplit r u f p :=
  (isTopHyperbolicPeriodicPtOfSplit_iff_of_homeomorph (e := f ^ m) (fun x ↦ by
    change (f ^ m) ((f ^ (1 : ℤ)) x) = (f ^ (1 : ℤ)) ((f ^ m) x)
    rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply, add_comm]) p).symm

/-- The set $\mathrm{Per}_{H, n}^r(f)$ of index-`r` topologically hyperbolic periodic points. -/
def topHyperbolicPeriodicPtsOfIndex (n r : ℕ) (f : X ≃ₜ X) : Set X :=
  {p | r ≤ n ∧ IsTopHyperbolicPeriodicPtOfSplit r (n - r) f p}

/-- Definitional unfolding of `Dynamics.topHyperbolicPeriodicPtsOfIndex`. -/
lemma topHyperbolicPeriodicPtsOfIndex_def (n r : ℕ) (f : X ≃ₜ X) :
    topHyperbolicPeriodicPtsOfIndex n r f =
      {p | r ≤ n ∧ IsTopHyperbolicPeriodicPtOfSplit r (n - r) f p} := rfl

/-- Membership characterization for `Dynamics.topHyperbolicPeriodicPtsOfIndex`. -/
@[simp, grind =] lemma mem_topHyperbolicPeriodicPtsOfIndex_iff {n r : ℕ} {f : X ≃ₜ X} {p : X} :
    p ∈ topHyperbolicPeriodicPtsOfIndex n r f ↔
      r ≤ n ∧ IsTopHyperbolicPeriodicPtOfSplit r (n - r) f p := Iff.rfl

/-- Passing to `f.symm` sends index `r` to complementary index `n - r` when `r ≤ n`. -/
theorem mem_topHyperbolicPeriodicPtsOfIndex_symm_iff {n r : ℕ} (hr : r ≤ n) {f : X ≃ₜ X} {p : X} :
    p ∈ topHyperbolicPeriodicPtsOfIndex n (n - r) f.symm ↔
      p ∈ topHyperbolicPeriodicPtsOfIndex n r f := by
  simp only [mem_topHyperbolicPeriodicPtsOfIndex_iff, Nat.sub_le, hr, true_and,
    Nat.sub_sub_self hr, isTopHyperbolicPeriodicPtOfSplit_symm_iff]

/-- Every integer iterate `f ^ m` preserves `Dynamics.topHyperbolicPeriodicPtsOfIndex`. -/
theorem zpow_mem_topHyperbolicPeriodicPtsOfIndex_iff {n r : ℕ} {f : X ≃ₜ X} (m : ℤ) (p : X) :
    (f ^ m) p ∈ topHyperbolicPeriodicPtsOfIndex n r f ↔
      p ∈ topHyperbolicPeriodicPtsOfIndex n r f :=
  and_congr_right' (isTopHyperbolicPeriodicPtOfSplit_zpow_iff m p)

/-- Topological conjugacy maps `topHyperbolicPeriodicPtsOfIndex n r f` onto that of `g`. -/
theorem image_topHyperbolicPeriodicPtsOfIndex_of_homeomorph (n r : ℕ) {e : X ≃ₜ Y} {f : X ≃ₜ X}
    {g : Y ≃ₜ Y} (hconj : Function.Semiconj e f g) :
    e '' topHyperbolicPeriodicPtsOfIndex n r f = topHyperbolicPeriodicPtsOfIndex n r g := by
  ext y; exact ⟨fun ⟨_, ⟨hr, hx⟩, hxy⟩ ↦ ⟨hr, hxy ▸ hx.of_homeomorph hconj⟩, fun ⟨hr, hy⟩ ↦
    ⟨e.symm y, ⟨hr, by rwa [isTopHyperbolicPeriodicPtOfSplit_iff_of_homeomorph hconj,
      e.apply_symm_apply]⟩, e.apply_symm_apply y⟩⟩

/-- The set $\mathrm{Per}_{H, n}(f) = \bigcup_{r \le n} \mathrm{Per}_{H, n}^r(f)$. -/
def topHyperbolicPeriodicPts (n : ℕ) (f : X ≃ₜ X) : Set X :=
  ⋃ r ≤ n, topHyperbolicPeriodicPtsOfIndex n r f

/-- Definitional unfolding of `Dynamics.topHyperbolicPeriodicPts`. -/
lemma topHyperbolicPeriodicPts_def (n : ℕ) (f : X ≃ₜ X) :
    topHyperbolicPeriodicPts n f = ⋃ r ≤ n, topHyperbolicPeriodicPtsOfIndex n r f := rfl

/-- Membership characterization for `Dynamics.topHyperbolicPeriodicPts`. -/
@[simp, grind =] lemma mem_topHyperbolicPeriodicPts_iff {n : ℕ} {f : X ≃ₜ X} {p : X} :
    p ∈ topHyperbolicPeriodicPts n f ↔ ∃ r ≤ n, IsTopHyperbolicPeriodicPtOfSplit r (n - r) f p := by
  simp only [topHyperbolicPeriodicPts_def, Set.mem_iUnion, mem_topHyperbolicPeriodicPtsOfIndex_iff,
    exists_prop]
  exact ⟨fun ⟨r, hr, _, hp⟩ ↦ ⟨r, hr, hp⟩, fun ⟨r, hr, hp⟩ ↦ ⟨r, hr, hr, hp⟩⟩

/-- Passing to `f.symm` preserves `Dynamics.topHyperbolicPeriodicPts n f`. -/
theorem topHyperbolicPeriodicPts_symm (n : ℕ) (f : X ≃ₜ X) :
    topHyperbolicPeriodicPts n f.symm = topHyperbolicPeriodicPts n f := by
  ext p; simp only [mem_topHyperbolicPeriodicPts_iff]; constructor <;> rintro ⟨r, hr, hp⟩ <;>
    exact ⟨n - r, Nat.sub_le n r, by rw [Nat.sub_sub_self hr]; exact hp.symm⟩

/-- Every integer iterate `f ^ m` preserves `Dynamics.topHyperbolicPeriodicPts n f`. -/
theorem zpow_mem_topHyperbolicPeriodicPts_iff {n : ℕ} {f : X ≃ₜ X} (m : ℤ) (p : X) :
    (f ^ m) p ∈ topHyperbolicPeriodicPts n f ↔ p ∈ topHyperbolicPeriodicPts n f := by
  simp only [mem_topHyperbolicPeriodicPts_iff, isTopHyperbolicPeriodicPtOfSplit_zpow_iff]

/-- Topological conjugacy maps `topHyperbolicPeriodicPts n f` onto that of `g`. -/
theorem image_topHyperbolicPeriodicPts_of_homeomorph (n : ℕ) {e : X ≃ₜ Y} {f : X ≃ₜ X}
    {g : Y ≃ₜ Y} (hconj : Function.Semiconj e f g) :
    e '' topHyperbolicPeriodicPts n f = topHyperbolicPeriodicPts n g := by
  simp only [topHyperbolicPeriodicPts_def, Set.image_iUnion,
    image_topHyperbolicPeriodicPtsOfIndex_of_homeomorph n _ hconj]

end TopHyperbolicPeriodicDefs

/-! ### Ball conjugacies, Brouwer index uniqueness, and `[Nontrivial]` witnesses -/

section BallConjugacyAndUniqueness

private lemma mem_prodBall_zero {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {a : E} {b : F} {ρ : ℝ} (ha : ‖a‖ < ρ) (hb : ‖b‖ < ρ) : (a, b) ∈ Metric.ball (0 : E × F) ρ := by
  rw [Metric.mem_ball, Prod.dist_eq]; simpa [dist_zero_right] using max_lt ha hb

private lemma norm_pow_half_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (v : E) : ‖((1 / 2 : ℝ) ^ m) • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (norm_nonneg v)

private lemma norm_half_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ‖(1 / 2 : ℝ) • v‖ ≤ ‖v‖ := by simpa only [pow_one] using norm_pow_half_smul_le 1 v

private lemma exists_euclidean_norm_eq {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 ≤ c) :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = c :=
  ⟨WithLp.toLp 2 fun i ↦ if i.1 = 0 then c else 0, by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single ⟨0, hd⟩]
    · simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq hc]
    · intro j _ hj; simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim⟩

private lemma mem_stableSet_of_periodic_subseq {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}
    {k : ℕ} (hk : 0 < k) {p y : X} (hper : Function.IsPeriodicPt (⇑f) k p)
    (htend : Filter.Tendsto (fun q : ℕ ↦ (f ^ ((k * q : ℕ) : ℤ)) y) Filter.atTop (nhds p)) :
    y ∈ stableSet f p := by
  rw [mem_stableSet_iff, Metric.tendsto_atTop]; intro ε hε
  choose δFn hδ_pos hδ_step using fun j : Fin k ↦
    Metric.continuousAt_iff.mp (f ^ (j.1 : ℤ)).continuous.continuousAt ε hε
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp htend
    ((Finset.univ : Finset (Fin k)).inf' hne δFn) ((Finset.lt_inf'_iff hne).mpr fun j _ ↦ hδ_pos j)
  refine ⟨k * Q, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm,
    show (n : ℤ) = ((n % k : ℕ) : ℤ) + ((k * (n / k) : ℕ) : ℤ) by
      exact_mod_cast (Nat.mod_add_div n k).symm, homeomorph_zpow_add_apply,
    homeomorph_zpow_add_apply, show (f ^ ((k * (n / k) : ℕ) : ℤ)) p = p by
      rw [homeomorph_zpow_natCast_eq_iterate]; exact (hper.mul_const (n / k)).eq]
  exact hδ_step ⟨n % k, Nat.mod_lt n hk⟩ ((hQ (n / k) ((Nat.le_div_iff_mul_le hk).mpr
    (by simpa only [mul_comm] using hn))).trans_le (Finset.inf'_le δFn (Finset.mem_univ _)))

private lemma exists_local_model_ball {X : Type*} [TopologicalSpace X] {r u : ℕ} {f : X ≃ₜ X}
    {p : X} (hp : IsTopHyperbolicPeriodicPtOfSplit r u f p) :
    ∃ k : ℕ, 0 < k ∧ Function.IsPeriodicPt (⇑f) k p ∧ ∃ ρ > 0,
      ∃ φ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X,
        Topology.IsOpenEmbedding ((Metric.ball 0 ρ).domRestrict φ) ∧ φ (0, 0) = p ∧
        (∀ a b, ‖a‖ < ρ → ‖b‖ < ρ / 2 → (f ^ k) (φ (a, b)) = φ ((1 / 2 : ℝ) • a, (2 : ℝ) • b)) ∧
        (∀ {a} (_ : ‖a‖ < ρ) (m : ℕ), (f ^ (k * m)) (φ (a, 0)) = φ (((1 / 2 : ℝ) ^ m) • a, 0)) ∧
        (∀ q ∈ Metric.ball 0 ρ, ∀ q' ∈ Metric.ball 0 ρ,
          (f ^ k) (φ q) = φ q' → q' = linearHyperbolicModel r u q) := by
  obtain ⟨k, hk, hper, U, V, hU, hV, hpU, h, hp0, hconj, hdom⟩ := hp
  obtain ⟨ρ, hρ_pos, hballV⟩ := Metric.isOpen_iff.mp hV (0, 0) (hp0 ▸ (h ⟨p, hpU⟩).2); classical
  let φ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X :=
    fun q ↦ if hq : q ∈ V then (h.symm ⟨q, hq⟩).1 else p
  have hφ_eq : ∀ {q} (hq : q ∈ V), φ q = (h.symm ⟨q, hq⟩).1 := fun hq ↦ by simp [φ, hq]
  have hstep : ∀ a b, ‖a‖ < ρ → ‖b‖ < ρ / 2 →
      (f ^ k) (φ (a, b)) = φ ((1 / 2 : ℝ) • a, (2 : ℝ) • b) := fun a b ha hb ↦ by
    have h1 : (a, b) ∈ V := hballV (mem_prodBall_zero ha (hb.trans (half_lt_self hρ_pos)))
    have h2 : ((1 / 2 : ℝ) • a, (2 : ℝ) • b) ∈ V := hballV (mem_prodBall_zero
      ((norm_half_smul_le a).trans_lt ha)
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith))
    rw [hφ_eq h1, hφ_eq h2]
    have hhz : (h (h.symm ⟨(a, b), h1⟩)).1 = (a, b) := congrArg Subtype.val (h.apply_symm_apply _)
    have hfu : (f ^ k) (h.symm ⟨(a, b), h1⟩).1 ∈ U := hdom _ (by rw [hhz]; exact h2)
    exact congrArg Subtype.val (h.injective ((Subtype.ext (by rw [hconj _ hfu, hhz]; rfl) :
      h ⟨_, hfu⟩ = ⟨_, h2⟩).trans (h.apply_symm_apply _).symm))
  refine ⟨k, hk, hper, ρ, hρ_pos, φ, ?_, ?_, hstep, fun {a} ha m ↦ ?_, fun q hq q' hq' heq ↦ ?_⟩
  · rw [show (Metric.ball 0 ρ).domRestrict φ = (Subtype.val : ↥U → X) ∘ h.symm ∘
        Set.inclusion hballV from funext fun q ↦ hφ_eq (hballV q.2)]
    exact (hU.isOpenEmbedding_subtypeVal.comp h.symm.isOpenEmbedding).comp
      (Topology.IsOpenEmbedding.inclusion hballV
        (Metric.isOpen_ball.preimage continuous_subtype_val))
  · rw [hφ_eq (hballV (Metric.mem_ball_self hρ_pos)),
      show (⟨(0, 0), _⟩ : ↥V) = h ⟨p, hpU⟩ from Subtype.ext hp0.symm, h.symm_apply_apply]
  · induction m with
    | zero => simp
    | succ m ih =>
      rw [mul_add, mul_one, add_comm, pow_add, Homeomorph.mul_apply, ih,
        hstep _ 0 ((norm_pow_half_smul_le m a).trans_lt ha) (by simpa using half_pos hρ_pos)]
      simp [pow_succ', smul_smul]
  · rw [hφ_eq (hballV hq), hφ_eq (hballV hq')] at heq
    have hfu : (f ^ k) (h.symm ⟨q, hballV hq⟩).1 ∈ U := heq.symm ▸ (h.symm ⟨q', hballV hq'⟩).2
    have hce := hconj (h.symm ⟨q, hballV hq⟩) hfu
    rw [show (⟨_, hfu⟩ : ↥U) = h.symm ⟨q', hballV hq'⟩ from Subtype.ext heq,
      h.apply_symm_apply, h.apply_symm_apply] at hce; exact hce

/-- Centered ball conjugacy sending horizontal/vertical slices into `stableSet`/`unstableSet`. -/
theorem IsTopHyperbolicPeriodicPtOfSplit.exists_ball_conjugacy {X : Type*} [PseudoMetricSpace X]
    {r u : ℕ} {f : X ≃ₜ X} {p : X} (hp : IsTopHyperbolicPeriodicPtOfSplit r u f p) :
    ∃ k : ℕ, 0 < k ∧ Function.IsPeriodicPt (⇑f) k p ∧ ∃ ρ > 0,
      ∃ φ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u) → X,
        Topology.IsOpenEmbedding ((Metric.ball 0 ρ).domRestrict φ) ∧ φ (0, 0) = p ∧
        (∀ (a : EuclideanSpace ℝ (Fin r)) (b : EuclideanSpace ℝ (Fin u)),
          ‖a‖ < ρ → ‖b‖ < ρ / 2 → (f ^ k) (φ (a, b)) = φ ((1 / 2 : ℝ) • a, (2 : ℝ) • b)) ∧
        (∀ a : EuclideanSpace ℝ (Fin r), ‖a‖ < ρ → φ (a, 0) ∈ stableSet f p) ∧
        (∀ b : EuclideanSpace ℝ (Fin u), ‖b‖ < ρ → φ (0, b) ∈ unstableSet f p) := by
  obtain ⟨k, hk, hper, ρ, hρ_pos, φ, hφ_open, hφ0, hφ_conj, hpow_s, _⟩ := exists_local_model_ball hp
  have htend0 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E),
      Filter.Tendsto (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ m) • v) Filter.atTop (nhds 0) := fun v ↦ by
    simpa only [zero_smul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).smul_const v
  have hpow_u : ∀ (b : EuclideanSpace ℝ (Fin u)) (_ : ‖b‖ < ρ) (m : ℕ),
      (f ^ (-((k * m : ℕ) : ℤ))) (φ (0, b)) = φ (0, ((1 / 2 : ℝ) ^ m) • b) := fun b hb m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show -((k * (m + 1) : ℕ) : ℤ) = -(k : ℤ) + -((k * m : ℕ) : ℤ) by push_cast; ring,
        homeomorph_zpow_add_apply, ih]; apply (f ^ k).injective
      rw [← zpow_natCast, ← homeomorph_zpow_add_apply, add_neg_cancel, zpow_zero,
        Homeomorph.one_apply, zpow_natCast, hφ_conj 0 _ (by simpa using hρ_pos) (by
          rw [pow_succ', mul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
          linarith [norm_pow_half_smul_le m b])]; simp [pow_succ', smul_smul]
  have hcont0 : ContinuousAt φ (0, 0) := (continuousOn_iff_continuous_domRestrict.mpr
    hφ_open.continuous).continuousAt (Metric.ball_mem_nhds 0 hρ_pos)
  refine ⟨k, hk, hper, ρ, hρ_pos, φ, hφ_open, hφ0, hφ_conj,
    fun a ha ↦ mem_stableSet_of_periodic_subseq hk hper (by
      simp_rw [zpow_natCast, hpow_s ha]; rw [← hφ0]
      exact hcont0.tendsto.comp ((htend0 a).prodMk_nhds tendsto_const_nhds)),
    fun b hb ↦ by
      rw [unstableSet_eq_stableSet_symm]
      refine mem_stableSet_of_periodic_subseq hk (isPeriodicPt_symm_of hper) ?_
      simp_rw [homeomorph_symm_zpow_apply, hpow_u b hb]; rw [← hφ0]
      exact hcont0.tendsto.comp (tendsto_const_nhds.prodMk_nhds (htend0 b))⟩

private lemma le_left_of_isTopHyperbolicPeriodicPtOfSplit {X : Type*} [TopologicalSpace X]
    {r₁ u₁ r₂ u₂ : ℕ} {f : X ≃ₜ X} {p : X} (h₁ : IsTopHyperbolicPeriodicPtOfSplit r₁ u₁ f p)
    (h₂ : IsTopHyperbolicPeriodicPtOfSplit r₂ u₂ f p) : r₁ ≤ r₂ := by
  obtain ⟨k₁, hk₁, _, ρ₁, hρ₁_pos, φ₁, hφ₁_open, hφ₁0, _, hpow₁, _⟩ := exists_local_model_ball h₁
  obtain ⟨k₂, _, hper₂, ρ₂, hρ₂_pos, φ₂, hφ₂_open, hφ₂0, _, _, hφ₂_eq⟩ := exists_local_model_ball h₂
  let B₂ := Metric.ball (0 : EuclideanSpace ℝ (Fin r₂) × EuclideanSpace ℝ (Fin u₂)) ρ₂
  obtain ⟨ρ', hρ'_pos, hρ'⟩ := Metric.mem_nhds_iff.mp
    (((continuousOn_iff_continuous_domRestrict.mpr hφ₁_open.continuous).continuousAt
      (Metric.ball_mem_nhds 0 hρ₁_pos)).preimage_mem_nhds
      ((isOpen_biInter_finset (s := Finset.range k₁) fun j _ ↦
          hφ₂_open.isOpen_range.preimage (f ^ (k₂ * j)).continuous).mem_nhds
        (by
          rw [show φ₁ 0 = p from hφ₁0]
          exact Set.mem_iInter₂.mpr fun j _ ↦ by
            change (f ^ (k₂ * j)) p ∈ Set.range (B₂.domRestrict φ₂)
            rw [homeomorph_pow_eq_iterate, (hper₂.mul_const j).eq]
            exact ⟨⟨(0, 0), Metric.mem_ball_self hρ₂_pos⟩, hφ₂0⟩)))
  let ρ : ℝ := min ρ₁ ρ'; let D := Metric.ball (0 : EuclideanSpace ℝ (Fin r₁)) ρ
  have hD_emb := (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin r₁))) (ε := ρ)
    ).isOpenEmbedding_subtypeVal
  have _ : Nonempty ↥D := ⟨⟨0, Metric.mem_ball_self (lt_min hρ₁_pos hρ'_pos)⟩⟩
  have hD_W₂ : ∀ (a : ↥D) (n : ℕ),
      (f ^ (k₂ * n)) (φ₁ (a.1, 0)) ∈ Set.range (B₂.domRestrict φ₂) := fun a n ↦ by
    have ha : ‖a.1‖ < ρ := mem_ball_zero_iff.mp a.2
    rw [show k₂ * n = k₂ * (n % k₁) + k₁ * (k₂ * (n / k₁)) by
      have := Nat.mod_add_div n k₁; nlinarith, pow_add, Homeomorph.mul_apply,
      hpow₁ (ha.trans_le (min_le_left _ _))]
    exact Set.mem_iInter₂.mp (hρ' (mem_prodBall_zero (((norm_pow_half_smul_le _ a.1).trans_lt
      ha).trans_le (min_le_right _ _)) (by simpa using hρ'_pos)))
      (n % k₁) (Finset.mem_range.mpr (Nat.mod_lt n hk₁))
  let e₂ := hφ₂_open.isEmbedding.toHomeomorph
  let q : ↥D → ↥B₂ := fun a ↦ e₂.symm ⟨φ₁ (a.1, 0), by
    simpa only [mul_zero, pow_zero, Homeomorph.one_apply] using hD_W₂ a 0⟩
  have hq_eq : ∀ a : ↥D, φ₂ (q a).1 = φ₁ (a.1, 0) := fun a ↦
    congrArg Subtype.val (e₂.apply_symm_apply ⟨φ₁ (a.1, 0), _⟩)
  have hq_snd : ∀ a : ↥D, (q a).1.2 = 0 := fun a ↦ by
    have hiter : ∀ n : ℕ, ∃ w ∈ B₂, (f ^ (k₂ * n)) (φ₁ (a.1, 0)) = φ₂ w ∧
        w = (((1 / 2 : ℝ) ^ n) • (q a).1.1, ((2 : ℝ) ^ n) • (q a).1.2) := fun n ↦ by
      induction n with
      | zero => exact ⟨(q a).1, (q a).2, by simp [hq_eq], by simp⟩
      | succ n ih =>
        obtain ⟨w, hwB, hweq, hwf⟩ := ih; obtain ⟨w', hw'⟩ := hD_W₂ a (n + 1)
        refine ⟨w'.1, w'.2, hw'.symm, ?_⟩
        rw [hφ₂_eq w hwB w'.1 w'.2 (by rw [← hweq, ← Homeomorph.mul_apply, ← pow_add,
          show k₂ + k₂ * n = k₂ * (n + 1) by ring]; exact hw'.symm), hwf]
        simp [linearHyperbolicModel_apply, pow_succ', smul_smul]
    by_contra hne
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (max ρ₂ 0 / ‖(q a).1.2‖) (by norm_num : (1 : ℝ) < 2)
    obtain ⟨w, hwB, _, hwf⟩ := hiter N; rw [hwf, Metric.mem_ball, Prod.dist_eq] at hwB
    have h2 : dist (((2 : ℝ) ^ N) • (q a).1.2) 0 < ρ₂ := (le_max_right _ _).trans_lt hwB
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h2
    linarith [le_max_left ρ₂ 0, (div_lt_iff₀ (norm_pos_iff.mpr hne)).mp hN]
  let lift : ↥D → ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin r₁) × EuclideanSpace ℝ (Fin u₁)) ρ₁) :=
    fun a ↦ ⟨(a.1, 0), mem_prodBall_zero ((mem_ball_zero_iff.mp a.2).trans_le (min_le_left _ _))
      (by simpa using hρ₁_pos)⟩
  have hlift_cont : Continuous lift := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hq_cont : Continuous q :=
    e₂.symm.continuous.comp ((hφ₁_open.continuous.comp hlift_cont).subtype_mk _)
  have hg_emb : Topology.IsEmbedding (fun a : ↥D ↦ (q a).1.1) := by
    refine Topology.IsEmbedding.of_comp (continuous_fst.comp (continuous_subtype_val.comp hq_cont))
      (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin u₂))))) ?_
    rw [show (fun x ↦ (id x, (0 : EuclideanSpace ℝ (Fin u₂)))) ∘ (fun a : ↥D ↦ (q a).1.1) =
        Subtype.val ∘ q from funext fun a ↦ Prod.ext rfl (hq_snd a).symm]
    exact Topology.IsEmbedding.subtypeVal.comp (Topology.IsEmbedding.of_comp hq_cont
      (Topology.IsEmbedding.subtypeVal.continuous.comp e₂.continuous) (by
        rw [show (Subtype.val ∘ e₂) ∘ q = (Metric.ball 0 ρ₁).domRestrict φ₁ ∘ lift from
          funext hq_eq]
        exact hφ₁_open.isEmbedding.comp (Topology.IsEmbedding.of_comp hlift_cont
          (continuous_fst.comp continuous_subtype_val) hD_emb.isEmbedding)))
  simpa only [finrank_euclideanSpace_fin] using hD_emb.finrank_le_of_isEmbedding hg_emb

/-- **Brouwer Split Uniqueness**: the split `(r, u)` of a hyperbolic periodic point is unique. -/
theorem IsTopHyperbolicPeriodicPtOfSplit.eq_split {X : Type*} [TopologicalSpace X]
    {r₁ u₁ r₂ u₂ : ℕ} {f : X ≃ₜ X} {p : X} (h₁ : IsTopHyperbolicPeriodicPtOfSplit r₁ u₁ f p)
    (h₂ : IsTopHyperbolicPeriodicPtOfSplit r₂ u₂ f p) : r₁ = r₂ ∧ u₁ = u₂ :=
  ⟨le_antisymm (le_left_of_isTopHyperbolicPeriodicPtOfSplit h₁ h₂)
      (le_left_of_isTopHyperbolicPeriodicPtOfSplit h₂ h₁),
   le_antisymm (le_left_of_isTopHyperbolicPeriodicPtOfSplit h₁.symm h₂.symm)
      (le_left_of_isTopHyperbolicPeriodicPtOfSplit h₂.symm h₁.symm)⟩

/-- **Brouwer Index Uniqueness**: `topHyperbolicPeriodicPtsOfIndex n r f` (`r ≤ n`) are disjoint. -/
theorem eq_of_mem_topHyperbolicPeriodicPtsOfIndex {X : Type*} [TopologicalSpace X]
    {n r₁ r₂ : ℕ} {f : X ≃ₜ X} {p : X}
    (hp : p ∈ topHyperbolicPeriodicPtsOfIndex n r₁ f ∩ topHyperbolicPeriodicPtsOfIndex n r₂ f) :
    r₁ = r₂ := (hp.1.2.eq_split hp.2.2).1

/-- Positive `[Nontrivial]` witness: `(0, 0)` has split `(r, u)` for `linearHyperbolicModel r u`. -/
theorem isTopHyperbolicPeriodicPtOfSplit_linearHyperbolicModel (r u : ℕ) :
    IsTopHyperbolicPeriodicPtOfSplit r u (linearHyperbolicModel r u) (0, 0) :=
  ⟨1, zero_lt_one, by simp [Function.IsPeriodicPt, Function.IsFixedPt], Set.univ, Set.univ,
    isOpen_univ, isOpen_univ, Set.mem_univ _, Homeomorph.refl _, rfl,
    fun _ _ ↦ by simp, fun _ _ ↦ Set.mem_univ _⟩

/-- Positive `[Nontrivial]` witness for `topHyperbolicPeriodicPtsOfIndex`. -/
theorem zero_mem_topHyperbolicPeriodicPtsOfIndex_linearHyperbolicModel (r u : ℕ) :
    (0, 0) ∈ topHyperbolicPeriodicPtsOfIndex (r + u) r (linearHyperbolicModel r u) := by
  refine ⟨Nat.le_add_right r u, ?_⟩
  rw [Nat.add_sub_cancel_left]; exact isTopHyperbolicPeriodicPtOfSplit_linearHyperbolicModel r u

/-- Negative witness: `Homeomorph.refl X` has no hyperbolic periodic point when `0 < r + u`. -/
theorem not_isTopHyperbolicPeriodicPtOfSplit_refl {X : Type*} [TopologicalSpace X]
    {r u : ℕ} (hru : 0 < r + u) (p : X) :
    ¬ IsTopHyperbolicPeriodicPtOfSplit r u (Homeomorph.refl X) p := by
  intro hp; obtain ⟨_, _, _, ρ, hρ_pos, _, _, _, _, _, hφ_eq⟩ := exists_local_model_ball hp
  have hfix : ∀ q ∈ Metric.ball 0 ρ, q = linearHyperbolicModel r u q := fun q hq ↦
    hφ_eq q hq q hq (by rw [show Homeomorph.refl X = 1 from rfl, one_pow]; rfl)
  by_cases hr : 0 < r
  · obtain ⟨e, he⟩ := exists_euclidean_norm_eq hr (half_pos hρ_pos).le
    have hq := congrArg (fun q : _ × _ ↦ ‖q.1‖)
      (hfix (e, 0) (mem_prodBall_zero (by linarith) (by simpa using hρ_pos)))
    simp [linearHyperbolicModel_apply, norm_smul, he] at hq; linarith
  · obtain ⟨e, he⟩ := exists_euclidean_norm_eq (d := u) (by omega) (half_pos hρ_pos).le
    have hq := congrArg (fun q : _ × _ ↦ ‖q.2‖)
      (hfix (0, e) (mem_prodBall_zero (by simpa using hρ_pos) (by linarith)))
    simp [linearHyperbolicModel_apply, norm_smul, he] at hq; linarith

/-- Negative witness: for `1 ≤ n`, `topHyperbolicPeriodicPtsOfIndex n r (Homeomorph.refl X) = ∅`. -/
theorem topHyperbolicPeriodicPtsOfIndex_refl_eq_empty {X : Type*} [TopologicalSpace X]
    {n r : ℕ} (hn : 1 ≤ n) : topHyperbolicPeriodicPtsOfIndex n r (Homeomorph.refl X) = ∅ := by
  ext p; simp only [mem_topHyperbolicPeriodicPtsOfIndex_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  exact fun hr ↦ not_isTopHyperbolicPeriodicPtOfSplit_refl (by omega) p

end BallConjugacyAndUniqueness

/-! ### Upper semicontinuity of local stable and unstable sets -/

section LocalPlaqueSemicontinuity

variable {M : Type*} [MetricSpace M] [CompactSpace M]

/-- **Upper semicontinuity of local stable sets** on a compact metric space. -/
theorem exists_pos_localStableSet_subset_thickening (f : M ≃ₜ M) {ε γ : ℝ} (hγ : 0 < γ) (x : M) :
    ∃ δ > 0, ∀ y : M, dist x y < δ →
      localStableSet f ε y ⊆ Metric.thickening γ (localStableSet f ε x) := by
  by_contra! hcontra
  have hstep : ∀ n : ℕ, ∃ y : M, dist x y < 1 / ((n : ℝ) + 1) ∧
      ∃ z ∈ localStableSet f ε y, z ∉ Metric.thickening γ (localStableSet f ε x) := fun n ↦ by
    obtain ⟨y, hxy, hnsub⟩ := hcontra (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨y, hxy, Set.not_subset.mp hnsub⟩
  choose ySeq hy_lt zSeq hz_mem hz_not using hstep
  obtain ⟨z₀, -, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (x := zSeq) (by simp)
  have hy_tend : Filter.Tendsto (ySeq ∘ φ) Filter.atTop (nhds x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_comm x (ySeq (φ n)) ▸ (hy_lt (φ n)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop))
  have hz₀_mem : z₀ ∈ localStableSet f ε x := fun k ↦
    le_of_tendsto (((f ^ (k : ℤ)).continuous.continuousAt.tendsto.comp hy_tend).dist
      ((f ^ (k : ℤ)).continuous.continuousAt.tendsto.comp hφ_tend))
      (Filter.Eventually.of_forall fun n ↦ hz_mem (φ n) k)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hφ_tend (Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hγ _ hz₀_mem)))
  exact hz_not (φ N) (hN N le_rfl)

/-- **Upper semicontinuity of local unstable sets** on a compact metric space. -/
theorem exists_pos_localUnstableSet_subset_thickening (f : M ≃ₜ M) {ε γ : ℝ} (hγ : 0 < γ) (x : M) :
    ∃ δ > 0, ∀ y : M, dist x y < δ →
      localUnstableSet f ε y ⊆ Metric.thickening γ (localUnstableSet f ε x) := by
  simpa only [localUnstableSet_eq_localStableSet_symm] using
    exists_pos_localStableSet_subset_thickening f.symm hγ x

end LocalPlaqueSemicontinuity

/-! ### Connected-diameter escape and Lewowicz open-ball plaque inclusion -/

section ConnectedEscapeAndLewowicz

variable {M : Type*} [MetricSpace M] [CompactSpace M]

omit [CompactSpace M] in
private lemma isClosed_localStableSet (f : M ≃ₜ M) (ε : ℝ) (x : M) :
    IsClosed (localStableSet f ε x) := by
  have h : localStableSet f ε x = ⋂ n : ℕ, {y | dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y) ≤ ε} :=
    Set.ext fun _ ↦ by simp [mem_localStableSet_iff]
  exact h ▸ isClosed_iInter fun n ↦
    isClosed_le (continuous_const.dist (f ^ (n : ℤ)).continuous) continuous_const

private lemma exists_pos_forall_dist_zpow_lt (f : M ≃ₜ M) {η : ℝ} (hη : 0 < η) (B : ℕ) :
    ∃ δ > 0, ∀ u v : M, dist u v < δ →
      ∀ j : ℤ, |j| ≤ (B : ℤ) → dist ((f ^ j) u) ((f ^ j) v) < η := by
  have hV : {q : M × M | dist q.1 q.2 < η} ∈ uniformity M :=
    Metric.mem_uniformity_dist.mpr ⟨η, hη, fun {_ _} h ↦ h⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_uniformity_dist.mp <|
    (Filter.biInter_finset_mem (Finset.Icc (-(B : ℤ)) (B : ℤ))).mpr fun j _ ↦
      (CompactSpace.uniformContinuous_of_continuous (f ^ j).continuous) hV
  exact ⟨δ, hδ_pos, fun u v huv j hj ↦
    (Set.mem_iInter₂.mp (hδ_sub huv) j (Finset.mem_Icc.mpr (abs_le.mp hj)))⟩

private lemma tendsto_atTop_of_dist_zpow_eq (f : M ≃ₜ M) {ρ : ℝ} (hρ : 0 < ρ) {a b : ℕ → M}
    {t : ℕ → ℕ} (hsgn : ℤ) (hsgn_abs : |hsgn| = 1)
    (h0 : Filter.Tendsto (fun n ↦ dist (a n) (b n)) Filter.atTop (nhds 0))
    (heq : ∀ n, dist ((f ^ (hsgn * (t n : ℤ))) (a n)) ((f ^ (hsgn * (t n : ℤ))) (b n)) = ρ) :
    Filter.Tendsto t Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro B
  obtain ⟨η, hη_pos, hη⟩ := exists_pos_forall_dist_zpow_lt f hρ B
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 η hη_pos
  refine ⟨N, fun n hn ↦ ?_⟩; by_contra! hlt
  have hdn : dist (a n) (b n) < η := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hN n hn
  linarith [hη (a n) (b n) hdn (hsgn * (t n : ℤ)) (by
    rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hlt.le),
    heq n]

private lemma exists_open_sep_plaque {f : M ≃ₜ M} {ε δ : ℝ} {z : M}
    (htrans : ∀ u ∈ Metric.closedBall z δ, ∀ v ∈ Metric.closedBall z δ,
      ∀ w ∈ Metric.closedBall z δ, v ∈ localStableSet f ε u → w ∈ localStableSet f ε v →
        w ∈ localStableSet f ε u)
    {x : M} (hx : x ∈ Metric.closedBall z δ) {F : Set M} (hF : IsClosed F)
    (hdisj : Disjoint (localStableSet f ε x ∩ Metric.closedBall z δ) F) :
    ∃ W : Set M, IsOpen W ∧ localStableSet f ε x ∩ Metric.closedBall z δ ⊆ W ∧
      Disjoint (closure W) F ∧ ∀ a ∈ closure W ∩ Metric.closedBall z δ,
        ∀ b ∈ F ∩ Metric.closedBall z δ, b ∉ localStableSet f ε a := by
  let P : Set M := localStableSet f ε x ∩ Metric.closedBall z δ
  let K : Set (M × M) := (Metric.closedBall z δ ×ˢ (F ∩ Metric.closedBall z δ)) ∩
    ⋂ k : ℕ, {q : M × M | dist ((f ^ (k : ℤ)) q.1) ((f ^ (k : ℤ)) q.2) ≤ ε}
  have hK_closed : IsClosed K :=
    (Metric.isClosed_closedBall.prod (hF.inter Metric.isClosed_closedBall)).inter
      (isClosed_iInter fun k ↦ isClosed_le (((f ^ (k : ℤ)).continuous.comp continuous_fst).dist
        ((f ^ (k : ℤ)).continuous.comp continuous_snd)) continuous_const)
  have hdisjK : Disjoint P (Prod.fst '' K) := Set.disjoint_left.mpr fun a haP haK ↦ by
    rcases haK with ⟨⟨a', b⟩, ⟨⟨_, hbF, hbB⟩, hloc⟩, ha'⟩; dsimp only at ha'; rw [ha'] at hloc
    exact Set.disjoint_left.mp hdisj
      ⟨htrans x hx a haP.2 b hbB haP.1 (fun k ↦ Set.mem_iInter.mp hloc k), hbB⟩ hbF
  obtain ⟨r, hr_pos, hr_sub⟩ := ((isClosed_localStableSet f ε x).inter
    Metric.isClosed_closedBall).isCompact.exists_thickening_subset_open
    (hF.union (hK_closed.isCompact.image continuous_fst).isClosed).isOpen_compl
    (Disjoint.union_right hdisj hdisjK).subset_compl_right
  have hcl_sub : closure (Metric.thickening (r / 2) P) ⊆ (F ∪ Prod.fst '' K)ᶜ :=
    (Metric.closure_thickening_subset_cthickening _ P).trans
      ((Metric.cthickening_subset_thickening' hr_pos (half_lt_self hr_pos) P).trans hr_sub)
  exact ⟨Metric.thickening (r / 2) P, Metric.isOpen_thickening,
    Metric.self_subset_thickening (half_pos hr_pos) P,
    Set.disjoint_left.mpr fun a ha haF ↦ hcl_sub ha (Or.inl haF), fun a ⟨ha_cl, haB⟩ b ⟨hbF, hbB⟩
      hba ↦ hcl_sub ha_cl (Or.inr ⟨(a, b), ⟨⟨haB, hbF, hbB⟩, Set.mem_iInter.mpr hba⟩, rfl⟩)⟩

namespace IsTwoSidedExpansiveWith

/-- **Forward connected-diameter escape** for two-sided expansive homeomorphisms on compact metric
spaces. -/
theorem exists_pos_forall_isConnected_diam_zpow_escape_pos {α ρ : ℝ} {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansiveWith α f) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ α) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∀ C : Set M, IsConnected C → Metric.diam C < δ →
      ∀ m : ℕ, ρ < Metric.diam ((⇑(f ^ (m : ℤ))) '' C) →
        ∀ k : ℕ, m < k → δ < Metric.diam ((⇑(f ^ (k : ℤ))) '' C) := by
  by_contra! hcontra
  choose C hC_conn hC_diam m hm_gt k hmk hk_le using fun n : ℕ ↦
    hcontra (min (ρ / 2) (1 / ((n : ℝ) + 1)))
      ⟨lt_min (half_pos hρ_pos) (by positivity), (min_le_left _ _).trans_lt (half_lt_self hρ_pos)⟩
  have hex_uv : ∀ n : ℕ, ∃ u ∈ C n, ∃ v ∈ C n, ∃ j ≤ k n,
      dist ((f ^ (j : ℤ)) u) ((f ^ (j : ℤ)) v) = ρ ∧
        ∀ i ≤ k n, dist ((f ^ (i : ℤ)) u) ((f ^ (i : ℤ)) v) ≤ ρ := fun n ↦ by
    have hS : (Finset.Icc 0 (k n)).Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
    obtain ⟨c₀, hc₀⟩ := (hC_conn n).nonempty
    have ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ C n, ∃ b ∈ C n,
        ρ < dist ((f ^ (m n : ℤ)) a) ((f ^ (m n : ℤ)) b) := by
      by_contra! hall
      linarith [hm_gt n, Metric.diam_le_of_forall_dist_le (s := (⇑(f ^ (m n : ℤ))) '' C n)
        hρ_pos.le (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact hall a ha b hb)]
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, huv_eq⟩ := ((hC_conn n).isPreconnected.prod
      (hC_conn n).isPreconnected).intermediate_value (a := (c₀, c₀)) (b := (a, b))
      ⟨hc₀, hc₀⟩ ⟨ha, hb⟩ (Continuous.finset_sup'_apply hS fun i _ ↦
        ((f ^ (i : ℤ)).continuous.comp continuous_fst).dist
          ((f ^ (i : ℤ)).continuous.comp continuous_snd)).continuousOn
      ⟨(Finset.sup'_le _ _ fun i _ ↦ by simp).trans hρ_pos.le,
        (hab.trans_le (Finset.le_sup' (f := fun i : ℕ ↦ dist ((f ^ (i : ℤ)) a) ((f ^ (i : ℤ)) b))
          (Finset.mem_Icc.mpr ⟨Nat.zero_le (m n), (hmk n).le⟩))).le⟩
    obtain ⟨j, hjS, hj_eq⟩ := Finset.exists_mem_eq_sup' hS
      (fun i : ℕ ↦ dist ((f ^ (i : ℤ)) u) ((f ^ (i : ℤ)) v))
    exact ⟨u, hu, v, hv, j, (Finset.mem_Icc.mp hjS).2, hj_eq.symm.trans huv_eq, fun i hi ↦
      huv_eq ▸ Finset.le_sup' (f := fun t : ℕ ↦ dist ((f ^ (t : ℤ)) u) ((f ^ (t : ℤ)) v))
        (Finset.mem_Icc.mpr ⟨Nat.zero_le i, hi⟩)⟩
  choose u hu v hv j hj_le hj_eq hj_max using hex_uv
  obtain ⟨⟨x₀, y₀⟩, -, ψ, hψ_mono, hψ_tend⟩ := isCompact_univ.tendsto_subseq
    (x := fun n : ℕ ↦ ((f ^ (j n : ℤ)) (u n), (f ^ (j n : ℤ)) (v n))) (by simp)
  have hdist0 : dist x₀ y₀ = ρ := tendsto_nhds_unique
    ((continuous_fst.dist continuous_snd).continuousAt.tendsto.comp hψ_tend)
    (by simp only [Function.comp_def, hj_eq]; exact tendsto_const_nhds)
  have hbd : ∀ s : Set M, Bornology.IsBounded s := fun s ↦ isCompact_univ.isBounded.subset (by simp)
  have hj_top : Filter.Tendsto j Filter.atTop Filter.atTop :=
    tendsto_atTop_of_dist_zpow_eq f hρ_pos 1 (by norm_num)
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (Metric.dist_le_diam_of_mem (hbd (C n))
        (hu n) (hv n)).trans ((hC_diam n).le.trans (min_le_right _ _)))
        tendsto_one_div_add_atTop_nhds_zero_nat) (fun n ↦ by simpa only [one_mul] using hj_eq n)
  have hkj_top : Filter.Tendsto (fun n ↦ k n - j n) Filter.atTop Filter.atTop :=
    tendsto_atTop_of_dist_zpow_eq f hρ_pos (a := fun n ↦ (f ^ (k n : ℤ)) (u n))
      (b := fun n ↦ (f ^ (k n : ℤ)) (v n)) (-1) (by norm_num)
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦
        (Metric.dist_le_diam_of_mem (hbd ((⇑(f ^ (k n : ℤ))) '' C n))
          (Set.mem_image_of_mem _ (hu n)) (Set.mem_image_of_mem _ (hv n))).trans
          ((hk_le n).trans (min_le_right _ _))) tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ by rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply,
        show -1 * ((k n - j n : ℕ) : ℤ) + (k n : ℤ) = (j n : ℤ) by have := hj_le n; omega]
                  exact hj_eq n)
  have hall : ∀ i : ℤ, dist ((f ^ i) x₀) ((f ^ i) y₀) ≤ α := fun i ↦ by
    refine (le_of_tendsto ((((f ^ i).continuous.comp continuous_fst).dist
      ((f ^ i).continuous.comp continuous_snd)).continuousAt.tendsto.comp hψ_tend) ?_).trans hρ_le
    filter_upwards [(hj_top.comp hψ_mono.tendsto_atTop).eventually_ge_atTop i.natAbs,
      (hkj_top.comp hψ_mono.tendsto_atTop).eventually_ge_atTop i.natAbs] with n h1 h2
    change dist ((f ^ i) ((f ^ (j (ψ n) : ℤ)) (u (ψ n))))
      ((f ^ i) ((f ^ (j (ψ n) : ℤ)) (v (ψ n)))) ≤ ρ
    rw [← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply]
    have hbd_i := abs_le.mp (le_of_eq (Int.abs_eq_natAbs i))
    rw [← Int.toNat_of_nonneg (show 0 ≤ i + (j (ψ n) : ℤ) by dsimp at h1; omega)]
    exact hj_max (ψ n) _ (by dsimp at h2; have := hj_le (ψ n); omega)
  rw [hf.2 hall, dist_self] at hdist0; linarith

/-- **Backward connected-diameter escape**: dual of
`exists_pos_forall_isConnected_diam_zpow_escape_pos` for `f.symm`. -/
theorem exists_pos_forall_isConnected_diam_zpow_escape_neg {α ρ : ℝ} {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansiveWith α f) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ α) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∀ C : Set M, IsConnected C → Metric.diam C < δ →
      ∀ m : ℕ, ρ < Metric.diam ((⇑(f ^ (-(m : ℤ)))) '' C) →
        ∀ k : ℕ, m < k → δ < Metric.diam ((⇑(f ^ (-(k : ℤ)))) '' C) := by
  obtain ⟨δ, hδ_Ioo, hesc⟩ :=
    (isTwoSidedExpansiveWith_symm_iff.mpr hf).exists_pos_forall_isConnected_diam_zpow_escape_pos
      hρ_pos hρ_le
  refine ⟨δ, hδ_Ioo, fun C hC hCd m hm k hmk ↦ ?_⟩
  have hsym : ∀ t : ℕ, (⇑(f.symm ^ (t : ℤ))) '' C = (⇑(f ^ (-(t : ℤ)))) '' C := fun t ↦ by
    ext y; simp only [Set.mem_image, homeomorph_symm_zpow_apply]
  rw [← hsym] at hm ⊢; exact hesc C hC hCd m hm k hmk

/-- **Lewowicz open-ball stable plaque inclusion**: for `0 < ε ≤ α`, there exists `δ ∈ (0, ε]` such
that `connectedComponentIn (stableSet f x ∩ Metric.ball x δ) x ⊆ localStableSet f ε x`. -/
theorem exists_pos_forall_connectedComponentIn_stableSet_subset_localStableSet
    {α ε : ℝ} {f : M ≃ₜ M} (hf : IsTwoSidedExpansiveWith α f) (hε_pos : 0 < ε) (hε_le : ε ≤ α) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ x : M,
      connectedComponentIn (stableSet f x ∩ Metric.ball x δ) x ⊆ localStableSet f ε x := by
  obtain ⟨N, hN⟩ := hf.exists_uniform_plaque_contraction hε_le (by positivity : 0 < ε / 3)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_pos_forall_dist_zpow_lt f (by positivity : 0 < ε / 3) N
  let δ : ℝ := min (δ₀ / 3) (ε / 3); have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ_pos, (min_le_right _ _).trans (by linarith), fun z y hy_cc ↦ ?_⟩
  have h2δ : 2 * δ < δ₀ := by linarith [min_le_left (δ₀ / 3) (ε / 3)]
  have hshrink : ∀ u ∈ Metric.closedBall z δ, ∀ v ∈ Metric.closedBall z δ,
      v ∈ localStableSet f ε u → v ∈ localStableSet f (ε / 3) u := fun u hu v hv hvu k ↦ by
    by_cases hk : k ≤ N
    · rw [Metric.mem_closedBall] at hu hv
      exact (hδ₀ u v (by linarith [dist_triangle_right u v z]) (k : ℤ)
        (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega)).le
    · rw [dist_comm]; exact ((hN k (by omega) u).1 v hvu).le
  have htrans : ∀ u ∈ Metric.closedBall z δ, ∀ v ∈ Metric.closedBall z δ,
      ∀ w ∈ Metric.closedBall z δ, v ∈ localStableSet f ε u → w ∈ localStableSet f ε v →
        w ∈ localStableSet f ε u := fun u hu v hv w hw huv hvw k ↦ by
    linarith [hshrink u hu v hv huv k, hshrink v hv w hw hvw k,
      dist_triangle ((f ^ (k : ℤ)) u) ((f ^ (k : ℤ)) v) ((f ^ (k : ℤ)) w)]
  by_contra hy_not
  let E : Set M := stableSet f z ∩ Metric.closedBall z δ
  let P : M → Set M := fun x ↦ localStableSet f ε x ∩ Metric.closedBall z δ
  have hyE : y ∈ E := ⟨(connectedComponentIn_subset _ _ hy_cc).1,
    Metric.ball_subset_closedBall (connectedComponentIn_subset _ _ hy_cc).2⟩
  have hzE : z ∈ E := ⟨mem_stableSet_self f z, Metric.mem_closedBall_self hδ_pos.le⟩
  have hPE_cnt : (P '' E).Countable := by
    let Km : ℕ → Set M := fun m ↦
      {x ∈ Metric.closedBall z δ | ∀ k ≥ m, dist ((f ^ (k : ℤ)) z) ((f ^ (k : ℤ)) x) ≤ ε / 3}
    refine Set.Countable.mono (Set.image_mono (t := ⋃ m : ℕ, Km m) fun x hx ↦ by
      obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (mem_stableSet_iff.mp hx.1) (ε / 3) (by positivity)
      exact Set.mem_iUnion.mpr ⟨m, hx.2, fun k hk ↦ (by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hm k hk : _ < _).le⟩)
      (by rw [Set.image_iUnion]; refine Set.countable_iUnion fun m : ℕ ↦ ?_
          obtain ⟨ρ, hρ_pos, hρ⟩ := exists_pos_forall_dist_zpow_lt f hε_pos m
          obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun c : M ↦ Metric.ball c (ρ / 2))
            (fun _ ↦ Metric.isOpen_ball)
            (fun c _ ↦ Set.mem_iUnion.mpr ⟨c, Metric.mem_ball_self (half_pos hρ_pos)⟩)
          refine ((F.finite_toSet.biUnion fun c _ ↦ Set.Subsingleton.finite
            (s := P '' (Km m ∩ Metric.ball c (ρ / 2)))
            fun _ ⟨u, ⟨huK, huc⟩, h1⟩ _ ⟨v, ⟨hvK, hvc⟩, h2⟩ ↦ by
              rw [← h1, ← h2]
              have hvu : v ∈ localStableSet f ε u := fun k ↦ by
                by_cases hk : k ≤ m
                · rw [Metric.mem_ball] at huc hvc
                  exact (hρ u v (by linarith [dist_triangle_right u v c]) (k : ℤ)
                    (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega)).le
                · linarith [huK.2 k (by omega), hvK.2 k (by omega),
                    dist_triangle_left ((f ^ (k : ℤ)) u) ((f ^ (k : ℤ)) v) ((f ^ (k : ℤ)) z)]
              ext w; exact ⟨fun ⟨hwu, hwB⟩ ↦ ⟨htrans v hvK.1 u huK.1 w hwB
                (mem_localStableSet_comm.mp hvu) hwu, hwB⟩,
                fun ⟨hwv, hwB⟩ ↦ ⟨htrans u huK.1 v hvK.1 w hwB hvu hwv, hwB⟩⟩).subset
            (by rintro _ ⟨x, hx, rfl⟩
                obtain ⟨c, hcF, hxc⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
                exact Set.mem_iUnion₂.mpr ⟨c, hcF, x, ⟨hx, hxc⟩, rfl⟩)).countable)
  obtain ⟨Q, hQ_surj⟩ := hPE_cnt.exists_eq_range ⟨P z, z, hzE, rfl⟩
  have hQ_rep : ∀ n : ℕ, ∃ x ∈ E, Q n = P x := fun n ↦
    let ⟨x, hxE, hxeq⟩ := show Q n ∈ P '' E from hQ_surj ▸ Set.mem_range_self n; ⟨x, hxE, hxeq.symm⟩
  choose xQ hxQ_mem hxQ_eq using hQ_rep
  let Inv : Set M → Set M → Prop := fun U V ↦
    IsOpen U ∧ IsOpen V ∧ P z ⊆ U ∧ P y ⊆ V ∧ Disjoint (closure U) (closure V) ∧
      ∀ a ∈ closure U ∩ Metric.closedBall z δ, ∀ b ∈ closure V ∩ Metric.closedBall z δ,
        b ∉ localStableSet f ε a
  have hbase : ∃ U V : Set M, Inv U V := by
    obtain ⟨U₀, hU₀, hPz, hU₀d, _⟩ := exists_open_sep_plaque htrans hzE.2
      ((isClosed_localStableSet f ε y).inter Metric.isClosed_closedBall)
      (Set.disjoint_left.mpr fun w hwz hwy ↦
        hy_not (htrans z hzE.2 w hwz.2 y hyE.2 hwz.1 (mem_localStableSet_comm.mp hwy.1)))
    obtain ⟨V₀, hV₀, hPy, hV₀d, hV₀l⟩ :=
      exists_open_sep_plaque htrans hyE.2 isClosed_closure hU₀d.symm
    exact ⟨U₀, V₀, hU₀, hV₀, hPz, hPy, hV₀d.symm,
      fun a ha b hb hba ↦ hV₀l b hb a ha (mem_localStableSet_comm.mp hba)⟩
  have hstep : ∀ (n : ℕ) (U V : Set M), Inv U V →
      ∃ U' V' : Set M, U ⊆ U' ∧ V ⊆ V' ∧ P (xQ n) ⊆ U' ∪ V' ∧ Inv U' V' :=
    fun n U V ⟨hU, hV, hPz, hPy, hdisj, hloc⟩ ↦ by
      by_cases hVdisj : Disjoint (P (xQ n)) (closure V)
      · obtain ⟨W, hW, hPW, hWd, hWl⟩ :=
          exists_open_sep_plaque htrans (hxQ_mem n).2 isClosed_closure hVdisj
        exact ⟨U ∪ W, V, Set.subset_union_left, Set.Subset.rfl,
          hPW.trans (Set.subset_union_right.trans Set.subset_union_left), hU.union hW, hV,
          hPz.trans Set.subset_union_left, hPy,
          by rw [closure_union]; exact Disjoint.union_left hdisj hWd, fun a ⟨ha, haB⟩ b hb ↦ by
            rw [closure_union] at ha
            exact ha.elim (fun h ↦ hloc a ⟨h, haB⟩ b hb) (fun h ↦ hWl a ⟨h, haB⟩ b hb)⟩
      · obtain ⟨b, hbP, hbV⟩ := Set.not_disjoint_iff.mp hVdisj
        obtain ⟨W, hW, hPW, hWd, hWl⟩ := exists_open_sep_plaque htrans (hxQ_mem n).2
          isClosed_closure (Set.disjoint_left.mpr fun a haP haU ↦ hloc a ⟨haU, haP.2⟩
            b ⟨hbV, hbP.2⟩ (htrans a haP.2 (xQ n) (hxQ_mem n).2 b hbP.2
              (mem_localStableSet_comm.mp haP.1) hbP.1))
        exact ⟨U, V ∪ W, Set.Subset.rfl, Set.subset_union_left,
          hPW.trans (Set.subset_union_right.trans Set.subset_union_right), hU, hV.union hW, hPz,
          hPy.trans Set.subset_union_left,
          by rw [closure_union]; exact Disjoint.union_right hdisj hWd.symm,
          fun a ha b ⟨hb, hbB⟩ hab ↦ by
            rw [closure_union] at hb
            exact hb.elim (fun h ↦ hloc a ha b ⟨h, hbB⟩ hab)
              (fun h ↦ hWl b ⟨h, hbB⟩ a ha (mem_localStableSet_comm.mp hab))⟩
  classical
  let seq : ℕ → {p : Set M × Set M // Inv p.1 p.2} :=
    Nat.rec ⟨(hbase.choose, hbase.choose_spec.choose), hbase.choose_spec.choose_spec⟩
      fun n prev ↦ let h := hstep n prev.1.1 prev.1.2 prev.2
        ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.2.2.2⟩
  have hmono : ∀ n, (seq n).1.1 ⊆ (seq (n + 1)).1.1 ∧ (seq n).1.2 ⊆ (seq (n + 1)).1.2 ∧
      P (xQ n) ⊆ (seq (n + 1)).1.1 ∪ (seq (n + 1)).1.2 := fun n ↦
    let h := (hstep n (seq n).1.1 (seq n).1.2 (seq n).2).choose_spec.choose_spec
    ⟨h.1, h.2.1, h.2.2.1⟩
  have hmono_le : ∀ {m n : ℕ}, m ≤ n → (seq m).1.1 ⊆ (seq n).1.1 ∧ (seq m).1.2 ⊆ (seq n).1.2 := by
    intro m n hmn; induction hmn with
    | refl => exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
    | step _ ih => exact ⟨ih.1.trans (hmono _).1, ih.2.trans (hmono _).2.1⟩
  have hUV_disj : Disjoint (⋃ n, (seq n).1.1) (⋃ n, (seq n).1.2) :=
    Set.disjoint_left.mpr fun w hwU hwV ↦ by
      obtain ⟨m, hwm⟩ := Set.mem_iUnion.mp hwU; obtain ⟨n, hwn⟩ := Set.mem_iUnion.mp hwV
      exact Set.disjoint_left.mp (seq (max m n)).2.2.2.2.2.1
        (subset_closure ((hmono_le (le_max_left m n)).1 hwm))
        (subset_closure ((hmono_le (le_max_right m n)).2 hwn))
  have hz_ball : z ∈ stableSet f z ∩ Metric.ball z δ :=
    ⟨mem_stableSet_self f z, Metric.mem_ball_self hδ_pos⟩
  rcases ((isConnected_connectedComponentIn_iff.mpr hz_ball).isPreconnected.subset_or_subset
      (isOpen_iUnion fun n ↦ (seq n).2.1) (isOpen_iUnion fun n ↦ (seq n).2.2.1) hUV_disj
      fun x hx ↦ by
        have hxE : x ∈ E := ⟨(connectedComponentIn_subset _ _ hx).1,
          Metric.ball_subset_closedBall (connectedComponentIn_subset _ _ hx).2⟩
        obtain ⟨n, hn⟩ := show P x ∈ Set.range Q from hQ_surj ▸ ⟨x, hxE, rfl⟩
        exact ((hmono n).2.2 (by rw [← hxQ_eq n, hn]; exact ⟨mem_localStableSet_self hε_pos.le x,
          hxE.2⟩)).imp (fun h ↦ Set.mem_iUnion.mpr ⟨n + 1, h⟩)
          (fun h ↦ Set.mem_iUnion.mpr ⟨n + 1, h⟩)) with hsubU | hsubV
  · exact Set.disjoint_left.mp hUV_disj (hsubU hy_cc)
      (Set.mem_iUnion.mpr ⟨0, (seq 0).2.2.2.2.1 ⟨mem_localStableSet_self hε_pos.le y, hyE.2⟩⟩)
  · exact Set.disjoint_left.mp hUV_disj
      (Set.mem_iUnion.mpr ⟨0, (seq 0).2.2.2.1 ⟨mem_localStableSet_self hε_pos.le z, hzE.2⟩⟩)
      (hsubV (mem_connectedComponentIn hz_ball))

/-- **Lewowicz open-ball unstable plaque inclusion**: dual of
`exists_pos_forall_connectedComponentIn_stableSet_subset_localStableSet`. -/
theorem exists_pos_forall_connectedComponentIn_unstableSet_subset_localUnstableSet
    {α ε : ℝ} {f : M ≃ₜ M} (hf : IsTwoSidedExpansiveWith α f) (hε_pos : 0 < ε) (hε_le : ε ≤ α) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ x : M,
      connectedComponentIn (unstableSet f x ∩ Metric.ball x δ) x ⊆ localUnstableSet f ε x := by
  simp only [unstableSet_eq_stableSet_symm, localUnstableSet_eq_localStableSet_symm]
  exact (isTwoSidedExpansiveWith_symm_iff.mpr hf
    ).exists_pos_forall_connectedComponentIn_stableSet_subset_localStableSet hε_pos hε_le

end IsTwoSidedExpansiveWith

end ConnectedEscapeAndLewowicz

/-! ### Boundary-index vacuity on compact connected manifolds -/

section BoundaryIndexVacuity

variable {M : Type*} [MetricSpace M] [CompactSpace M]

/-- **Boundary-Index Vacuity (Sink Index `n`)**: on a compact connected topological `n`-manifold
(`1 ≤ n`), a two-sided expansive homeomorphism has no topologically hyperbolic periodic point of
index `n`. -/
theorem IsTwoSidedExpansive.topHyperbolicPeriodicPtsOfIndex_self_eq_empty [ConnectedSpace M]
    {n : ℕ} (hn : 1 ≤ n) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansive f) : topHyperbolicPeriodicPtsOfIndex n n f = ∅ := by
  ext p; simp only [mem_topHyperbolicPeriodicPtsOfIndex_iff, Set.mem_empty_iff_false, iff_false,
    not_and, Nat.sub_self]; intro _ hp
  obtain ⟨k, hk, hper, ρ, hρ_pos, φ_b, hφb_open, hφb0, _, hφb_pow, _⟩ := exists_local_model_ball hp
  let g : M ≃ₜ M := f ^ k; have hg_fix : g p = p := (homeomorph_pow_eq_iterate f k p).trans hper.eq
  obtain ⟨α, hga⟩ := (isTwoSidedExpansive_pow_iff_of_compactSpace hk).mpr hf
  have hα_pos : 0 < α := hga.1
  obtain ⟨ε₀, ⟨hε₀_pos, _⟩, hesc⟩ := hga.exists_pos_forall_isConnected_diam_zpow_escape_pos
    (ρ := 3 * α / 4) (by linarith) (by linarith)
  obtain ⟨r', hr'_pos, hr'⟩ := Metric.continuousAt_iff.mp
    ((continuousOn_iff_continuous_domRestrict.mpr hφb_open.continuous).continuousAt
      (Metric.ball_mem_nhds 0 hρ_pos))
    (min (ε₀ / 3) (α / 4)) (lt_min (by positivity) (by positivity))
  let r₀ : ℝ := min (ρ / 2) (r' / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  let φ₀ : EuclideanSpace ℝ (Fin n) → M := fun x ↦ φ_b (x, 0)
  have hcb_b : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀,
      (x, (0 : EuclideanSpace ℝ (Fin 0))) ∈ Metric.ball 0 ρ := fun x hx ↦
    mem_prodBall_zero ((mem_closedBall_zero_iff.mp hx).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hρ_pos))) (by simpa using hρ_pos)
  have hφ₀_c : ContinuousOn φ₀ (Metric.closedBall 0 r₀) :=
    (continuousOn_iff_continuous_domRestrict.mpr hφb_open.continuous).comp
      (continuous_id.prodMk continuous_const).continuousOn hcb_b
  have hφ₀_i : Set.InjOn φ₀ (Metric.closedBall 0 r₀) := fun x hx y hy hxy ↦
    (Prod.mk.inj (congrArg Subtype.val (hφb_open.injective
      (a₁ := ⟨(x, 0), hcb_b x hx⟩) (a₂ := ⟨(y, 0), hcb_b y hy⟩) hxy))).1
  have hφ₀_s : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀,
      dist (φ₀ x) p < min (ε₀ / 3) (α / 4) := fun x hx ↦ hφb0 ▸ hr' (by
    rw [show dist (x, (0 : EuclideanSpace ℝ (Fin 0))) 0 = ‖x‖ by
      rw [Prod.dist_eq]; simp [dist_zero_right]]
    exact (mem_closedBall_zero_iff.mp hx).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hr'_pos)))
  have hφ₀_gpow : ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin n)), x ∈ Metric.closedBall 0 r₀ →
      (g ^ (m : ℤ)) (φ₀ x) = φ₀ (((1 / 2 : ℝ) ^ m) • x) := fun m x hx ↦ by
    rw [zpow_natCast, ← pow_mul]
    exact hφb_pow ((mem_closedBall_zero_iff.mp hx).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hρ_pos))) m
  have hdiam_lt : ∀ {S : Set M} {c : M}, (∀ w ∈ S, dist w c < ε₀ / 3) → Metric.diam S < ε₀ :=
    fun {S c} hS ↦ lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (C := 2 * (ε₀ / 3))
      (by positivity) fun a ha b hb ↦ by linarith [hS a ha, hS b hb, dist_triangle_right a b c])
      (by linarith)
  have hφ₀_diam : Metric.diam (φ₀ '' Metric.closedBall 0 r₀) < ε₀ :=
    hdiam_lt (c := p) (by rintro _ ⟨a, ha, rfl⟩; exact (hφ₀_s a ha).trans_le (min_le_left _ _))
  have hφ₀_ball_open : IsOpen (φ₀ '' Metric.ball 0 r₀) :=
    Metric.isOpen_ball.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n)) (hφ₀_c.mono Metric.ball_subset_closedBall)
      (hφ₀_i.mono Metric.ball_subset_closedBall) rfl
  let A : ℕ → Set M := fun m ↦ (⇑(g ^ (-(m : ℤ)))) '' (φ₀ '' Metric.ball 0 r₀)
  let W : Set M := ⋃ m : ℕ, A m
  obtain ⟨z, hz_clW, hz_notW⟩ : ∃ z, z ∈ closure W ∧ z ∉ W := by
    by_contra! hcl
    have hW_univ : W = Set.univ := IsClopen.eq_univ
      ⟨closure_subset_iff_isClosed.mp hcl, isOpen_iUnion fun m ↦
        (g ^ (-(m : ℤ))).isOpenMap _ hφ₀_ball_open⟩
      ⟨p, Set.mem_iUnion.mpr ⟨0, ⟨p, ⟨0, Metric.mem_ball_self hr₀_pos, hφb0⟩, by simp⟩⟩⟩
    have hA_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → A m₁ ⊆ A m₂ := fun hle ↦ by
      induction hle with
      | refl => exact Set.Subset.rfl
      | @step m _ ih =>
        refine ih.trans fun w ⟨_, ⟨x, hx, rfl⟩, hw⟩ ↦ ⟨φ₀ ((1 / 2 : ℝ) • x), ⟨(1 / 2 : ℝ) • x,
          mem_ball_zero_iff.mpr ((norm_half_smul_le x).trans_lt (mem_ball_zero_iff.mp hx)), rfl⟩,
          ?_⟩
        rw [← (by simpa only [Nat.cast_one, zpow_one, pow_one] using
          hφ₀_gpow 1 x (Metric.ball_subset_closedBall hx) : g (φ₀ x) = φ₀ ((1 / 2 : ℝ) • x)), ← hw]
        change (g ^ (-((m + 1 : ℕ) : ℤ))) ((g ^ (1 : ℤ)) (φ₀ x)) = (g ^ (-(m : ℤ))) (φ₀ x)
        rw [← homeomorph_zpow_add_apply]; congr 2; push_cast; ring
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover A
      (fun m ↦ (g ^ (-(m : ℤ))).isOpenMap _ hφ₀_ball_open)
      (fun x _ ↦ by change x ∈ W; rw [hW_univ]; exact Set.mem_univ x)
    have hB_univ : φ₀ '' Metric.ball 0 r₀ = Set.univ := Set.eq_univ_of_forall fun y ↦ by
      obtain ⟨m, hmF, hxm⟩ :=
        Set.mem_iUnion₂.mp (hF (Set.mem_univ ((g ^ (-((F.sup id : ℕ) : ℤ))) y)))
      obtain ⟨u, hu, heq⟩ := hA_mono (Finset.le_sup (f := id) hmF) hxm
      exact (g ^ (-((F.sup id : ℕ) : ℤ))).injective heq ▸ hu
    obtain ⟨e₀, he₀⟩ := exists_euclidean_norm_eq hn (by positivity : (0 : ℝ) ≤ 3 * r₀ / 4)
    obtain ⟨u, huB, hug⟩ := (hB_univ ▸ Set.mem_univ (g.symm (φ₀ e₀)) :
      g.symm (φ₀ e₀) ∈ φ₀ '' Metric.ball 0 r₀)
    have hn_eq := congrArg norm (hφ₀_i
      (mem_closedBall_zero_iff.mpr ((norm_half_smul_le u).trans (mem_ball_zero_iff.mp huB).le))
      (by rw [mem_closedBall_zero_iff, he₀]; linarith)
      (by rw [← (by simpa only [Nat.cast_one, zpow_one, pow_one] using
            hφ₀_gpow 1 u (Metric.ball_subset_closedBall huB) : g (φ₀ u) = φ₀ ((1 / 2 : ℝ) • u)),
          hug, g.apply_symm_apply]))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he₀] at hn_eq
    linarith [mem_ball_zero_iff.mp huB]
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨Vz, ⟨hVz_open, hzVz, hVz_conn⟩, hVz_ball⟩ :=
    (LocallyConnectedSpace.open_connected_basis z).mem_iff.mp
      (Metric.ball_mem_nhds z (by positivity : 0 < ε₀ / 3))
  have hVz_diam : Metric.diam Vz < ε₀ :=
    hdiam_lt (c := z) fun w hw ↦ Metric.mem_ball.mp (hVz_ball hw)
  obtain ⟨q, hqVz, hqW⟩ := mem_closure_iff.mp hz_clW Vz hVz_open hzVz
  obtain ⟨m₁, _, ⟨x_q, hx_q, rfl⟩, hq_eq⟩ := Set.mem_iUnion.mp hqW
  obtain ⟨FJ, hFJ_sub, hFJ_fin, hFJ_cov⟩ := ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin n))
    r₀).image_of_continuousOn
      (hφ₀_c.mono Metric.sphere_subset_closedBall)).elim_finite_subcover_image
    (fun (j : ℕ) _ ↦ isOpen_lt continuous_const ((g ^ (-(j : ℤ))).continuous.dist continuous_const))
    (show φ₀ '' Metric.sphere 0 r₀ ⊆
        ⋃ j ∈ Set.Ici (1 : ℕ), {w : M | α < dist ((g ^ (-(j : ℤ))) w) p} by
      rintro _ ⟨s, hs, rfl⟩; have hs_cb := Metric.sphere_subset_closedBall hs
      have hne : φ₀ s ≠ p := fun heq ↦ by
        have hns := mem_sphere_zero_iff_norm.mp hs
        rw [hφ₀_i hs_cb (Metric.mem_closedBall_self hr₀_pos.le) (heq.trans hφb0.symm),
          norm_zero] at hns; linarith
      obtain ⟨i, hi⟩ := (isTwoSidedExpansiveWith_iff_exists_gt.mp hga).2 hne
      have hi_neg : i < 0 := by
        by_contra! hi_nn; lift i to ℕ using hi_nn
        rw [hφ₀_gpow i s hs_cb, homeomorph_zpow_fixed_of_fixed hg_fix (i : ℤ)] at hi
        linarith [(hφ₀_s _ (mem_closedBall_zero_iff.mpr ((norm_pow_half_smul_le i s).trans
          (mem_closedBall_zero_iff.mp hs_cb)))).trans_le (min_le_right _ _)]
      refine Set.mem_iUnion₂.mpr ⟨(-i).toNat, Set.mem_Ici.mpr (by omega), ?_⟩
      rwa [show -(((-i).toNat : ℕ) : ℤ) = i by omega, ← homeomorph_zpow_fixed_of_fixed hg_fix i])
  let M₀ : ℕ := m₁ + hFJ_fin.toFinset.sup id + 1
  have hq_pow : ∀ m : ℕ, m₁ ≤ m → (g ^ (m : ℤ)) q = φ₀ (((1 / 2 : ℝ) ^ (m - m₁)) • x_q) :=
    fun m hm ↦ by
      rw [← hq_eq, ← homeomorph_zpow_add_apply, show (m : ℤ) + -(m₁ : ℤ) = ((m - m₁ : ℕ) : ℤ) by
        omega]; exact hφ₀_gpow (m - m₁) x_q (Metric.ball_subset_closedBall hx_q)
  let φ : EuclideanSpace ℝ (Fin n) → M := fun x ↦ (g ^ (-(M₀ : ℤ))) (φ₀ x)
  have hφ_cont : ContinuousOn φ (Metric.closedBall 0 r₀) :=
    (g ^ (-(M₀ : ℤ))).continuous.comp_continuousOn hφ₀_c
  let y₀ : EuclideanSpace ℝ (Fin n) := ((1 / 2 : ℝ) ^ (M₀ - m₁)) • x_q
  have hφy₀ : φ y₀ = q := by
    dsimp only [φ, y₀]
    rw [← hq_pow M₀ (by omega), ← homeomorph_zpow_add_apply, neg_add_cancel, zpow_zero]; rfl
  let S_dom := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ ∩ φ ⁻¹' Vz
  have hy₀_dom : y₀ ∈ S_dom :=
    ⟨Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr ((norm_pow_half_smul_le (M₀ - m₁)
      x_q).trans_lt (mem_ball_zero_iff.mp hx_q))), show φ y₀ ∈ Vz from hφy₀ ▸ hqVz⟩
  let X := connectedComponentIn S_dom y₀
  have hX_sub : X ⊆ S_dom := connectedComponentIn_subset _ y₀
  have hX_cb : X ⊆ Metric.closedBall 0 r₀ := hX_sub.trans Set.inter_subset_left
  have hX_ball : X ⊆ Metric.ball 0 r₀ := fun s hsX ↦ by
    refine mem_ball_zero_iff.mpr
      (lt_of_le_of_ne (mem_closedBall_zero_iff.mp (hX_cb hsX)) fun hns ↦ ?_)
    obtain ⟨j, hjF, hj_gt⟩ := Set.mem_iUnion₂.mp
      (hFJ_cov ⟨s, mem_sphere_zero_iff_norm.mpr hns, rfl⟩)
    have hj_gt' : α < dist ((g ^ (-(j : ℤ))) (φ₀ s)) p := hj_gt
    have hj1 : 1 ≤ j := hFJ_sub hjF
    have hjJ : j ≤ hFJ_fin.toFinset.sup id := Finset.le_sup (f := id) (hFJ_fin.mem_toFinset.mpr hjF)
    let m : ℕ := M₀ - j
    have hy₀_small : dist ((g ^ (m : ℤ)) (φ y₀)) p < α / 4 := by
      rw [hφy₀, hq_pow m (by omega)]
      exact (hφ₀_s _ (mem_closedBall_zero_iff.mpr
        ((norm_pow_half_smul_le (m - m₁) x_q).trans (mem_ball_zero_iff.mp hx_q).le))).trans_le
        (min_le_right _ _)
    have hgm_s : (g ^ (m : ℤ)) (φ s) = (g ^ (-(j : ℤ))) (φ₀ s) := by
      dsimp only [φ]; rw [← homeomorph_zpow_add_apply]; congr 2; omega
    have hesc_M₀ := hesc (φ '' X)
      ((isConnected_connectedComponentIn_iff.mpr hy₀_dom).image φ (hφ_cont.mono hX_cb))
      ((Metric.diam_mono (by rintro _ ⟨w, hw, rfl⟩; exact (hX_sub hw).2)
        (isCompact_univ.isBounded.subset (by simp))).trans_lt hVz_diam) m
      ((show 3 * α / 4 < dist ((g ^ (m : ℤ)) (φ s)) ((g ^ (m : ℤ)) (φ y₀)) by
        rw [hgm_s]; linarith [dist_triangle ((g ^ (-(j : ℤ))) (φ₀ s)) ((g ^ (m : ℤ)) (φ y₀)) p]
        ).trans_le (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (by simp))
        ⟨φ s, ⟨s, hsX, rfl⟩, rfl⟩ ⟨φ y₀, ⟨y₀, mem_connectedComponentIn hy₀_dom, rfl⟩, rfl⟩))
      M₀ (by omega)
    rw [show (⇑(g ^ (M₀ : ℤ))) '' (φ '' X) = φ₀ '' X by
      rw [Set.image_image]; refine Set.image_congr fun x _ ↦ ?_
      dsimp only [φ]; rw [← homeomorph_zpow_add_apply, add_neg_cancel, zpow_zero]; rfl] at hesc_M₀
    linarith [Metric.diam_mono (Set.image_mono hX_cb)
      (isCompact_univ.isBounded.subset (Set.subset_univ (φ₀ '' Metric.closedBall 0 r₀)))]
  have hX_open : IsOpen X := Metric.isOpen_iff.mpr fun x hx ↦ by
    obtain ⟨δx, hδx_pos, hbx⟩ := Metric.isOpen_iff.mp
      ((hφ_cont.mono Metric.ball_subset_closedBall).isOpen_inter_preimage
        Metric.isOpen_ball hVz_open) x ⟨hX_ball hx, (hX_sub hx).2⟩
    refine ⟨δx, hδx_pos, ?_⟩
    change Metric.ball x δx ⊆ connectedComponentIn S_dom y₀; rw [connectedComponentIn_eq hx]
    exact (convex_ball x δx).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hδx_pos)
      fun w hw ↦ ⟨Metric.ball_subset_closedBall (hbx hw).1, (hbx hw).2⟩
  have hφX_cl : closure (φ '' X) ∩ Vz ⊆ φ '' X := fun v ⟨hv_cl, hvVz⟩ ↦ by
    have hclX : closure X ⊆ Metric.closedBall 0 r₀ :=
      Metric.isClosed_closedBall.closure_subset_iff.mpr hX_cb
    obtain ⟨x, hx_cl, rfl⟩ := (((isCompact_closedBall 0 r₀).of_isClosed_subset isClosed_closure
      hclX).image_of_continuousOn (hφ_cont.mono hclX)).isClosed.closure_subset_iff.mpr
      (Set.image_mono subset_closure) hv_cl
    exact ⟨x, ((isConnected_connectedComponentIn_iff.mpr hy₀_dom).isPreconnected.subset_closure
      Set.subset_union_left (Set.union_subset subset_closure
        (Set.singleton_subset_iff.mpr hx_cl))).subset_connectedComponentIn
      (Or.inl (mem_connectedComponentIn hy₀_dom))
      (Set.union_subset hX_sub (Set.singleton_subset_iff.mpr ⟨hclX hx_cl, hvVz⟩)) (Or.inr rfl),
      rfl⟩
  have hVz_sub : Vz ⊆ φ '' X := (hVz_conn.isPreconnected.subset_or_subset
    (hX_open.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n)) (hφ_cont.mono hX_cb)
      (((g ^ (-(M₀ : ℤ))).injective.injOn.comp hφ₀_i (Set.mapsTo_univ _ _)).mono hX_cb) rfl)
    isClosed_closure.isOpen_compl (Set.disjoint_left.mpr fun w hw hwc ↦ hwc (subset_closure hw))
    (fun v hv ↦ (em (v ∈ closure (φ '' X))).imp (fun h ↦ hφX_cl ⟨h, hv⟩) id)).resolve_right
    fun hR ↦ hR hy₀_dom.2 (subset_closure ⟨y₀, mem_connectedComponentIn hy₀_dom, rfl⟩)
  obtain ⟨x_z, hx_z, hxz_eq⟩ := hVz_sub hzVz
  exact hz_notW (Set.mem_iUnion.mpr ⟨M₀, φ₀ x_z, ⟨x_z, hX_ball hx_z, rfl⟩, hxz_eq⟩)

/-- **Boundary-Index Vacuity (Source Index `0`)**: on a compact connected topological `n`-manifold
(`1 ≤ n`), a two-sided expansive homeomorphism has no topologically hyperbolic periodic point of
index `0`. -/
theorem IsTwoSidedExpansive.topHyperbolicPeriodicPtsOfIndex_zero_eq_empty [ConnectedSpace M]
    {n : ℕ} (hn : 1 ≤ n) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansive f) : topHyperbolicPeriodicPtsOfIndex n 0 f = ∅ := by
  have hsymm :=
    (isTwoSidedExpansive_symm_iff.mpr hf).topHyperbolicPeriodicPtsOfIndex_self_eq_empty hn
  ext p; rw [← mem_topHyperbolicPeriodicPtsOfIndex_symm_iff (Nat.zero_le n), Nat.sub_zero, hsymm]

/-- **Saddle-Index Decomposition**: on a compact connected topological `n`-manifold (`1 ≤ n`),
every topologically hyperbolic periodic point of a two-sided expansive homeomorphism has saddle
index `r ∈ Finset.Ico 1 n` (`1 ≤ r < n`). -/
theorem IsTwoSidedExpansive.topHyperbolicPeriodicPts_eq_biUnion_Ico [ConnectedSpace M]
    {n : ℕ} (hn : 1 ≤ n) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {f : M ≃ₜ M}
    (hf : IsTwoSidedExpansive f) :
    topHyperbolicPeriodicPts n f = ⋃ r ∈ Finset.Ico 1 n, topHyperbolicPeriodicPtsOfIndex n r f := by
  have h0 := hf.topHyperbolicPeriodicPtsOfIndex_zero_eq_empty hn
  have hn' := hf.topHyperbolicPeriodicPtsOfIndex_self_eq_empty hn
  ext p; simp only [mem_topHyperbolicPeriodicPts_iff, Set.mem_iUnion, Finset.mem_Ico,
    mem_topHyperbolicPeriodicPtsOfIndex_iff, exists_prop]
  refine ⟨fun ⟨r, hr_le, hp⟩ ↦ ?_, fun ⟨r, ⟨_, hr_lt⟩, _, hp⟩ ↦ ⟨r, hr_lt.le, hp⟩⟩
  have hr0 : r ≠ 0 := fun h ↦ Set.eq_empty_iff_forall_notMem.mp h0 p ⟨Nat.zero_le n, h ▸ hp⟩
  have hrn : r ≠ n := fun h ↦ Set.eq_empty_iff_forall_notMem.mp hn' p ⟨le_rfl, h ▸ hp⟩
  exact ⟨r, ⟨by omega, by omega⟩, hr_le, hp⟩

end BoundaryIndexVacuity

end Dynamics
