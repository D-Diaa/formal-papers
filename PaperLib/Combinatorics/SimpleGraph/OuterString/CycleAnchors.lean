module

public import PaperLib.Combinatorics.SimpleGraph.OuterString.Basic
public import TauCeti.Geometry.Sphere.Circle

import Mathlib.Tactic.FinCases
import TauCeti.Topology.Circle.Arc

/-!
# Even-Cycle Boundary Anchor Ordering for Outer-String Representations

Proves that in any outer-string representation of an even cycle `cycleGraph (2 * m)` (`m ≥ 3`),
the `m` even-indexed boundary anchors appear in either strictly counterclockwise or strictly
clockwise cyclic order on `Circle`, together with mirror normalization and concrete boundary
witnesses.

## Main definitions

* `PaperLib.SimpleGraph.outerAnchorCircle`: lift of a boundary anchor `γ v 0` (`‖γ v 0‖ = 1`) to
  `Circle`.
* `PaperLib.SimpleGraph.evenCycleVert`: even-indexed vertex embedding `Fin m → Fin (2 * m)`
  (`i ↦ 2 * i`).

## Main results

* `PaperLib.SimpleGraph.circleToEuclid_outerAnchorCircle`: recovery of `γ v 0` from
  `outerAnchorCircle`.
* `PaperLib.SimpleGraph.outerAnchorCircle_reflectX`: horizontal reflection `reflectX` acts on
  `outerAnchorCircle` as `reflectCircle`.
* `PaperLib.SimpleGraph.even_cycle_anchors_monotone_cyclic_order`: for `m ≥ 3`, the even-indexed
  anchors of any outer-string representation of `cycleGraph (2 * m)` are strictly counterclockwise
  or strictly clockwise.
* `PaperLib.SimpleGraph.exists_even_cycle_rep_ccw`: mirror-normalized counterclockwise
  representation of `cycleGraph (2 * m)` (`m ≥ 3`).
* `PaperLib.SimpleGraph.exists_outerString_even_cycle_ccw`: existence of a counterclockwise
  even-anchor representation from `IsOuterStringGraph (cycleGraph (2 * m))`.
* `PaperLib.SimpleGraph.isOuterStringGraph_cycleGraph_six`,
  `PaperLib.SimpleGraph.isOuterStringGraph_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_sbtw_fin_two`,
  `PaperLib.SimpleGraph.exists_non_monotone_circle_map_fin_four`: representability and sharpness
  witnesses.

## References

* T. Antić, V. Jelínek, J. Kratochvíl, and P. Stumpf, *Preprint*, `arXiv:2605.12253` (Lemma 12).
* J. Kratochvíl, *String graphs. I. The number of critical nonstring graphs is infinite*,
  J. Combin. Theory Ser. B 52 (1991), 53–66. DOI: `10.1016/0095-8956(91)90090-7`.
* M. M. Sysło, *Characterizations of outerplanar graphs*, Discrete Math. 26 (1979), 47–53.
  DOI: `10.1016/0012-365x(79)90060-8`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- Convert a boundary anchor `γ v 0` (`‖γ v 0‖ = 1`) into a point of `Circle`. -/
@[expose] noncomputable def outerAnchorCircle {V : Type*}
    (γ : V → unitInterval → EuclideanSpace ℝ (Fin 2)) (hnorm : ∀ v, ‖γ v 0‖ = 1) (v : V) :
    Circle :=
  TauCeti.EuclideanSpace.sphereHomeomorphCircle ⟨γ v 0, mem_sphere_zero_iff_norm.mpr (hnorm v)⟩

lemma outerAnchorCircle_def {V : Type*} (γ : V → unitInterval → EuclideanSpace ℝ (Fin 2))
    (hnorm : ∀ v, ‖γ v 0‖ = 1) (v : V) : outerAnchorCircle γ hnorm v =
      TauCeti.EuclideanSpace.sphereHomeomorphCircle
        ⟨γ v 0, mem_sphere_zero_iff_norm.mpr (hnorm v)⟩ := rfl

@[simp, grind =] lemma coe_outerAnchorCircle {V : Type*}
    (γ : V → unitInterval → EuclideanSpace ℝ (Fin 2)) (hnorm : ∀ v, ‖γ v 0‖ = 1) (v : V) :
    (outerAnchorCircle γ hnorm v : ℂ) = Complex.orthonormalBasisOneI.repr.symm (γ v 0) :=
  TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply _

/-- `circleToEuclid` recovers the planar anchor `γ v 0` from `outerAnchorCircle γ hnorm v`. -/
@[simp, grind =] theorem circleToEuclid_outerAnchorCircle {V : Type*}
    (γ : V → unitInterval → EuclideanSpace ℝ (Fin 2)) (hnorm : ∀ v, ‖γ v 0‖ = 1) (v : V) :
    circleToEuclid (outerAnchorCircle γ hnorm v) = γ v 0 := by
  have hrepr (p : EuclideanSpace ℝ (Fin 2)) :
      Complex.orthonormalBasisOneI.repr.symm p = euclidToComplex p :=
    Complex.ext (by simp [Complex.orthonormalBasisOneI]) (by simp [Complex.orthonormalBasisOneI])
  rw [circleToEuclid_def, coe_outerAnchorCircle, hrepr, euclidToComplex.symm_apply_apply]

/-- Injectivity of `outerAnchorCircle` from injectivity of planar anchors `v ↦ γ v 0`. -/
theorem outerAnchorCircle_injective {V : Type*}
    {γ : V → unitInterval → EuclideanSpace ℝ (Fin 2)} {hnorm : ∀ v, ‖γ v 0‖ = 1}
    (hinj : Function.Injective (fun v ↦ γ v 0)) : Function.Injective (outerAnchorCircle γ hnorm) :=
  fun _ _ huv ↦ hinj (congrArg Subtype.val
    (TauCeti.EuclideanSpace.sphereHomeomorphCircle.injective huv))

/-- Horizontal reflection `reflectX` acts on `outerAnchorCircle` anchors as `reflectCircle`. -/
@[simp] theorem outerAnchorCircle_reflectX {V : Type*}
    (γ : V → unitInterval → EuclideanSpace ℝ (Fin 2)) (hnorm : ∀ v, ‖γ v 0‖ = 1)
    (hnorm' : ∀ v, ‖reflectX (γ v 0)‖ = 1) (v : V) :
    outerAnchorCircle (fun w t ↦ reflectX (γ w t)) hnorm' v =
      reflectCircle (outerAnchorCircle γ hnorm v) :=
  circleToEuclid_injective <| by
    rw [circleToEuclid_outerAnchorCircle, circleToEuclid_reflectCircle,
      circleToEuclid_outerAnchorCircle]

private lemma reflectX_inter_nonempty {V : Type*}
    (γ : V → unitInterval → EuclideanSpace ℝ (Fin 2)) (u v : V) :
    (Set.range (fun t ↦ reflectX (γ u t)) ∩ Set.range (fun t ↦ reflectX (γ v t))).Nonempty ↔
      (Set.range (γ u) ∩ Set.range (γ v)).Nonempty := by
  have hr (w : V) : Set.range (fun t ↦ reflectX (γ w t)) = reflectX '' Set.range (γ w) := by
    ext x; simp
  rw [hr u, hr v, ← Set.image_inter reflectX.injective]
  exact ⟨fun ⟨_, x, hx, _⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨reflectX x, x, hx, rfl⟩⟩

/-- Zero-based even vertex index `2 * i` in `Fin (2 * m)`. -/
@[expose] def evenCycleVert (m : ℕ) (i : Fin m) : Fin (2 * m) := ⟨2 * i.1, by omega⟩

lemma evenCycleVert_def (m : ℕ) (i : Fin m) : evenCycleVert m i = ⟨2 * i.1, by omega⟩ := rfl

@[simp, grind =] lemma val_evenCycleVert (m : ℕ) (i : Fin m) :
    (evenCycleVert m i).1 = 2 * i.1 := rfl

lemma evenCycleVert_injective (m : ℕ) : Function.Injective (evenCycleVert m) :=
  fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

private lemma cycleGraph_adj_succ {n : ℕ} (hn : 2 ≤ n) {x : ℕ} (hx : x + 1 < n) :
    (cycleGraph n).Adj ⟨x, by omega⟩ ⟨x + 1, hx⟩ := by
  rw [cycleGraph_adj']; right; change (n - x + (x + 1)) % n = 1
  rw [show n - x + (x + 1) = n + 1 by omega, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)

private lemma cycleGraph_adj_last_zero {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph n).Adj ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
  rw [cycleGraph_adj']; right; change (n - (n - 1) + 0) % n = 1
  rw [show n - (n - 1) + 0 = 1 by omega]; exact Nat.mod_eq_of_lt (by omega)

private lemma cycleGraph_not_adj_of_val {n : ℕ} {x y : Fin n}
    (h1 : x.1 + 1 ≠ y.1) (h2 : y.1 + 1 ≠ x.1)
    (h3 : ¬ (x.1 = 0 ∧ y.1 + 1 = n)) (h4 : ¬ (y.1 = 0 ∧ x.1 + 1 = n)) :
    ¬ (cycleGraph n).Adj x y := by
  intro hadj; rw [cycleGraph_adj'] at hadj
  have hdiff (a b : Fin n) (hab : (a - b).1 = 1) : b.1 + 1 = a.1 ∨ (a.1 = 0 ∧ b.1 + 1 = n) := by
    change (n - b.1 + a.1) % n = 1 at hab
    by_cases hle : b.1 ≤ a.1
    · rw [show n - b.1 + a.1 = n + (a.1 - b.1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at hab; left; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hab; right; omega
  rcases hadj with hxy | hyx
  · rcases hdiff x y hxy with h | h <;> [exact h2 h; exact h3 h]
  · rcases hdiff y x hyx with h | h <;> [exact h1 h; exact h4 h]

private def forwardWalk (n : ℕ) (hn : 2 ≤ n) (a : ℕ) :
    ∀ (d : ℕ) (hd : a + d < n), (cycleGraph n).Walk ⟨a, by omega⟩ ⟨a + d, hd⟩
  | 0, _ => Walk.nil
  | d + 1, hd => (forwardWalk n hn a d (by omega)).append
      (Walk.cons (cycleGraph_adj_succ hn (x := a + d) hd) Walk.nil)

private lemma mem_support_forwardWalk {n : ℕ} (hn : 2 ≤ n) (a d : ℕ) (hd : a + d < n)
    {v : Fin n} (hv : v ∈ (forwardWalk n hn a d hd).support) : a ≤ v.1 ∧ v.1 ≤ a + d := by
  induction d with
  | zero =>
    simp only [forwardWalk, Walk.support_nil, List.mem_singleton] at hv; subst hv; dsimp; omega
  | succ d ih =>
    simp only [forwardWalk, Walk.support_append, List.mem_append] at hv
    rcases hv with h | h
    · have := ih (by omega) h; omega
    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h
      subst h; dsimp; omega

private def wrapWalk (n : ℕ) (hn : 2 ≤ n) (a : ℕ) (ha : a < n) :
    (cycleGraph n).Walk ⟨a, ha⟩ ⟨0, by omega⟩ :=
  ((forwardWalk n hn a (n - 1 - a) (by omega)).copy rfl (Fin.ext (by dsimp; omega))).append
    (Walk.cons (cycleGraph_adj_last_zero hn) Walk.nil)

private lemma mem_support_wrapWalk {n : ℕ} (hn : 2 ≤ n) (a : ℕ) (ha : a < n)
    {v : Fin n} (hv : v ∈ (wrapWalk n hn a ha).support) : v.1 = 0 ∨ a ≤ v.1 := by
  simp only [wrapWalk, Walk.support_append, List.mem_append] at hv
  rcases hv with h | h
  · rw [Walk.support_copy] at h
    exact Or.inr (mem_support_forwardWalk hn a (n - 1 - a) (by omega) h).1
  · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h
    subst h; exact Or.inl rfl

private lemma circle_separates_of_angleDiff_lt_aux {u x y z : Circle}
    (h0 : 0 < Circle.angleDiff u x) (hxy : Circle.angleDiff u x < Circle.angleDiff u y)
    (hyz : Circle.angleDiff u y < Circle.angleDiff u z) : Circle.Separates u y x z :=
  Circle.separates_iff.mpr <| Or.inl ⟨Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨h0, hxy⟩,
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨h0.trans hxy, hyz⟩).rotate⟩

private lemma circle_isStrictCyclicTriple_of_angleDiff_mono {u x y z : Circle}
    (hxy : Circle.angleDiff u x < Circle.angleDiff u y)
    (hyz : Circle.angleDiff u y < Circle.angleDiff u z) : Circle.IsStrictCyclicTriple x y z := by
  have hdiff {a b : Circle} (hab : Circle.angleDiff u a < Circle.angleDiff u b) :
      Circle.angleDiff a b = Circle.angleDiff u b - Circle.angleDiff u a := by
    have hexp : Circle.exp (Circle.angleDiff u b - Circle.angleDiff u a) * a = b := by
      conv_lhs => rhs; rw [← Circle.exp_angleDiff_mul (x := u) (y := a)]
      rw [← mul_assoc, ← Circle.exp_add, sub_add_cancel, Circle.exp_angleDiff_mul]
    exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
      ⟨Circle.angleDiff_nonneg a b, Circle.angleDiff_lt_two_pi a b⟩
      ⟨sub_nonneg.mpr hab.le, by linarith [Circle.angleDiff_nonneg u a,
        Circle.angleDiff_lt_two_pi u b]⟩
      (mul_right_cancel ((Circle.exp_angleDiff_mul (x := a) (y := b)).trans hexp.symm))
  rw [Circle.isStrictCyclicTriple_iff_angleDiff_lt, hdiff hxy, hdiff (hxy.trans hyz)]
  exact ⟨sub_pos.mpr hxy, by linarith⟩

private lemma even_cycle_anchors_ccw_of_first_triple {m : ℕ} (hm : 3 ≤ m)
    {γ : Fin (2 * m) → unitInterval → EuclideanSpace ℝ (Fin 2)}
    (hcont : ∀ v, Continuous (γ v)) (hnorm : ∀ v, ‖γ v 0‖ = 1)
    (hinj : Function.Injective (fun v ↦ γ v 0))
    (hball : ∀ v (t : unitInterval), t ≠ 0 → ‖γ v t‖ < 1)
    (hadj : ∀ u v, u ≠ v →
      ((cycleGraph (2 * m)).Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty))
    (h012 : Circle.IsStrictCyclicTriple (outerAnchorCircle γ hnorm (evenCycleVert m ⟨0, by omega⟩))
      (outerAnchorCircle γ hnorm (evenCycleVert m ⟨1, by omega⟩))
      (outerAnchorCircle γ hnorm (evenCycleVert m ⟨2, by omega⟩))) :
    ∀ a b c : Fin m, sbtw a b c →
      Circle.IsStrictCyclicTriple (outerAnchorCircle γ hnorm (evenCycleVert m a))
        (outerAnchorCircle γ hnorm (evenCycleVert m b))
        (outerAnchorCircle γ hnorm (evenCycleVert m c)) := by
  let e : Fin m → Circle := fun i ↦ outerAnchorCircle γ hnorm (evenCycleVert m i)
  have he_inj : Function.Injective e :=
    (outerAnchorCircle_injective hinj).comp (evenCycleVert_injective m)
  have ha0 : ∀ v, γ v 0 = circleToEuclid (outerAnchorCircle γ hnorm v) :=
    fun v ↦ (circleToEuclid_outerAnchorCircle γ hnorm v).symm
  let θ : Fin m → ℝ := fun i ↦ Circle.angleDiff (e ⟨0, by omega⟩) (e i)
  have hθ0 : θ ⟨0, by omega⟩ = 0 := by simp [θ, Circle.angleDiff]
  have hθ_ne {i j : Fin m} (hij : i ≠ j) : θ i ≠ θ j := fun h ↦ hij <| he_inj <| by
    dsimp only [θ] at h; rw [← Circle.exp_angleDiff_mul (x := e ⟨0, by omega⟩) (y := e i),
      ← Circle.exp_angleDiff_mul (x := e ⟨0, by omega⟩) (y := e j), h]
  have hθ_pos {i : Fin m} (hi : i.1 ≠ 0) : 0 < θ i :=
    Circle.angleDiff_pos (he_inj.ne fun h ↦ hi (congrArg Fin.val h.symm))
  have hinc : ∀ k : ℕ, (hk : k + 1 < m) →
      θ ⟨k, by omega⟩ < θ ⟨k + 1, hk⟩ ∧ (1 ≤ k → θ ⟨1, by omega⟩ < θ ⟨k + 1, hk⟩) := by
    intro k; induction k with
    | zero => intro _; exact ⟨by rw [hθ0]; exact hθ_pos (by simp), by omega⟩
    | succ k ih =>
      intro hkm; rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · exact ⟨(Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp h012).2,
          fun _ ↦ (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp h012).2⟩
      · have h1k : θ ⟨1, by omega⟩ < θ ⟨k + 1, by omega⟩ := (ih (by omega)).2 (by omega)
        have hlt_step : θ ⟨k + 1, by omega⟩ < θ ⟨k + 2, hkm⟩ := by
          by_contra! hge
          have hlt_k : θ ⟨k + 2, hkm⟩ < θ ⟨k + 1, by omega⟩ :=
            lt_of_le_of_ne hge (hθ_ne fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          have hne_1 : θ ⟨k + 2, hkm⟩ ≠ θ ⟨1, by omega⟩ :=
            hθ_ne fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
          have h2m : 2 ≤ 2 * m := by omega
          rcases lt_or_gt_of_ne hne_1 with hlt1 | hgt1
          · refine not_circleSeparates_of_independent_walks hcont ha0 hball hadj
              (forwardWalk (2 * m) h2m 0 2 (by omega))
              (forwardWalk (2 * m) h2m (2 * (k + 1)) 2 (by omega)) (fun x hx y hy ↦ ?_) ?_
            · have := mem_support_forwardWalk h2m 0 2 (by omega) hx
              have := mem_support_forwardWalk h2m (2 * (k + 1)) 2 (by omega) hy
              exact ⟨fun hxy ↦ by have := congrArg Fin.val hxy; omega,
                cycleGraph_not_adj_of_val (by omega) (by omega) (by omega) (by omega)⟩
            · convert (Circle.separates_swap_right _ _ _ _).mpr <|
                circle_separates_of_angleDiff_lt_aux (hθ_pos (by dsimp; omega)) hlt1 h1k using 2
              all_goals rfl
          · refine not_circleSeparates_of_independent_walks hcont ha0 hball hadj
              (wrapWalk (2 * m) h2m (2 * (k + 2)) (by omega))
              (forwardWalk (2 * m) h2m 2 (2 * (k + 1) - 2) (by omega)) (fun x hx y hy ↦ ?_) ?_
            · have hxb := mem_support_wrapWalk h2m (2 * (k + 2)) (by omega) hx
              have := mem_support_forwardWalk h2m 2 (2 * (k + 1) - 2) (by omega) hy
              rcases hxb with hx0 | hxbig <;>
                exact ⟨fun hxy ↦ by have := congrArg Fin.val hxy; omega,
                  cycleGraph_not_adj_of_val (by omega) (by omega) (by omega) (by omega)⟩
            · convert (Circle.separates_swap_left _ _ _ _).mpr <|
                circle_separates_of_angleDiff_lt_aux (hθ_pos (by dsimp; omega)) hgt1 hlt_k using 2
              all_goals first | rfl | exact Fin.ext (by dsimp only [evenCycleVert]; omega)
        exact ⟨hlt_step, fun _ ↦ h1k.trans hlt_step⟩
  have hθ_mono : StrictMono θ := by
    intro i ⟨j, hj⟩ hij; induction j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ j ih =>
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h | h
      · exact (ih (by omega) h).trans (hinc j hj).1
      · exact (show i = ⟨j, by omega⟩ from Fin.ext h) ▸ (hinc j hj).1
  intro a b c habc; rw [Fin.sbtw_iff] at habc
  rcases habc with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩
  · exact circle_isStrictCyclicTriple_of_angleDiff_mono (hθ_mono hab) (hθ_mono hbc)
  · exact (circle_isStrictCyclicTriple_of_angleDiff_mono (hθ_mono hbc) (hθ_mono hca)).rotate.rotate
  · exact (circle_isStrictCyclicTriple_of_angleDiff_mono (hθ_mono hca) (hθ_mono hab)).rotate

/-- **Even-Cycle Anchor Ordering Theorem**: for `m ≥ 3` (`k = 2 * m ≥ 6`), in any outer-string
representation `γ` of `cycleGraph (2 * m)`, the even-indexed anchors `anc (2 * i)` appear in
strictly counterclockwise or strictly clockwise cyclic order. -/
theorem even_cycle_anchors_monotone_cyclic_order {m : ℕ} (hm : 3 ≤ m)
    {γ : Fin (2 * m) → unitInterval → EuclideanSpace ℝ (Fin 2)}
    (hcont : ∀ v, Continuous (γ v)) (hnorm : ∀ v, ‖γ v 0‖ = 1)
    (hinj : Function.Injective (fun v ↦ γ v 0))
    (hball : ∀ v (t : unitInterval), t ≠ 0 → ‖γ v t‖ < 1)
    (hadj : ∀ u v, u ≠ v →
      ((cycleGraph (2 * m)).Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty)) :
    let evenAnc : Fin m → Circle := fun i ↦ outerAnchorCircle γ hnorm (evenCycleVert m i)
    (∀ a b c : Fin m, sbtw a b c → Circle.IsStrictCyclicTriple (evenAnc a) (evenAnc b) (evenAnc c))
    ∨ (∀ a b c : Fin m, sbtw a b c →
        Circle.IsStrictCyclicTriple (evenAnc c) (evenAnc b) (evenAnc a)) := by
  intro evenAnc
  have hne (i j : Fin m) (hij : i.1 ≠ j.1) : evenAnc i ≠ evenAnc j :=
    ((outerAnchorCircle_injective hinj).comp (evenCycleVert_injective m)).ne
      fun h ↦ hij (congrArg Fin.val h)
  rcases Circle.isStrictCyclicTriple_or_swap_of_ne
      (hne ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega))
      (hne ⟨1, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega))
      (hne ⟨2, by omega⟩ ⟨0, by omega⟩ (by dsimp; omega)) with hccw | hcw
  · exact Or.inl (even_cycle_anchors_ccw_of_first_triple hm hcont hnorm hinj hball hadj hccw)
  · right; let γ' := fun v t ↦ reflectX (γ v t)
    have hnorm' (v : Fin (2 * m)) : ‖γ' v 0‖ = 1 := by rw [norm_reflectX, hnorm v]
    have h012' : Circle.IsStrictCyclicTriple
        (outerAnchorCircle γ' hnorm' (evenCycleVert m ⟨0, by omega⟩))
        (outerAnchorCircle γ' hnorm' (evenCycleVert m ⟨1, by omega⟩))
        (outerAnchorCircle γ' hnorm' (evenCycleVert m ⟨2, by omega⟩)) := by
      dsimp only [γ']
      rw [outerAnchorCircle_reflectX γ hnorm, outerAnchorCircle_reflectX γ hnorm,
        outerAnchorCircle_reflectX γ hnorm, isStrictCyclicTriple_reflectCircle]
      exact hcw.rotate
    intro a b c habc
    have htri := even_cycle_anchors_ccw_of_first_triple hm (γ := γ')
      (fun v ↦ reflectX.continuous.comp (hcont v)) hnorm' (fun _ _ h ↦ hinj (reflectX.injective h))
      (fun v t ht ↦ by dsimp only [γ']; rw [norm_reflectX]; exact hball v t ht)
      (fun u v hne ↦ (hadj u v hne).trans (reflectX_inter_nonempty γ u v).symm) h012' a b c habc
    dsimp only [γ'] at htri; rwa [outerAnchorCircle_reflectX γ hnorm,
      outerAnchorCircle_reflectX γ hnorm, outerAnchorCircle_reflectX γ hnorm,
      isStrictCyclicTriple_reflectCircle] at htri

/-- Mirror-normalized even-cycle theorem: for `m ≥ 3`, either `γ` or `reflectX ∘ γ` represents
`cycleGraph (2 * m)` with even-indexed anchors strictly counterclockwise. -/
theorem exists_even_cycle_rep_ccw {m : ℕ} (hm : 3 ≤ m)
    {γ : Fin (2 * m) → unitInterval → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ v, Continuous (γ v) ∧ Function.Injective (γ v)) (hnorm : ∀ v, ‖γ v 0‖ = 1)
    (hinj : Function.Injective (fun v ↦ γ v 0))
    (hball : ∀ v (t : unitInterval), t ≠ 0 → ‖γ v t‖ < 1)
    (hadj : ∀ u v, u ≠ v →
      ((cycleGraph (2 * m)).Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty)) :
    ∃ (γ' : Fin (2 * m) → unitInterval → EuclideanSpace ℝ (Fin 2)) (hnorm' : ∀ v, ‖γ' v 0‖ = 1),
      (γ' = γ ∨ γ' = fun v t ↦ reflectX (γ v t)) ∧
      (∀ v, Continuous (γ' v) ∧ Function.Injective (γ' v)) ∧ Function.Injective (fun v ↦ γ' v 0) ∧
      (∀ v (t : unitInterval), t ≠ 0 → ‖γ' v t‖ < 1) ∧
      (∀ u v, u ≠ v →
        ((cycleGraph (2 * m)).Adj u v ↔ (Set.range (γ' u) ∩ Set.range (γ' v)).Nonempty)) ∧
      (∀ a b c : Fin m, sbtw a b c → Circle.IsStrictCyclicTriple
        (outerAnchorCircle γ' hnorm' (evenCycleVert m a))
        (outerAnchorCircle γ' hnorm' (evenCycleVert m b))
        (outerAnchorCircle γ' hnorm' (evenCycleVert m c))) := by
  rcases even_cycle_anchors_monotone_cyclic_order hm (fun v ↦ (hγ v).1) hnorm hinj hball hadj
    with hccw | hcw
  · exact ⟨γ, hnorm, Or.inl rfl, hγ, hinj, hball, hadj, hccw⟩
  · obtain ⟨hγ', hnorm', hinj', hball', hadj'⟩ :=
      reflectX_outerString hγ hnorm hinj hball hadj
    refine ⟨fun v t ↦ reflectX (γ v t), hnorm', Or.inr rfl, hγ', hinj', hball', hadj',
      fun a b c habc ↦ ?_⟩
    rw [outerAnchorCircle_reflectX γ hnorm, outerAnchorCircle_reflectX γ hnorm,
      outerAnchorCircle_reflectX γ hnorm, isStrictCyclicTriple_reflectCircle]
    exact hcw a b c habc

/-- Any `IsOuterStringGraph` witness on `cycleGraph (2 * m)` (`m ≥ 3`) yields a representation
whose even-indexed anchors are strictly counterclockwise. -/
theorem exists_outerString_even_cycle_ccw {m : ℕ} (hm : 3 ≤ m)
    (hG : (cycleGraph (2 * m)).IsOuterStringGraph) :
    ∃ (γ : Fin (2 * m) → unitInterval → EuclideanSpace ℝ (Fin 2)) (hnorm : ∀ v, ‖γ v 0‖ = 1),
      (∀ v, Continuous (γ v) ∧ Function.Injective (γ v)) ∧ Function.Injective (fun v ↦ γ v 0) ∧
      (∀ v (t : unitInterval), t ≠ 0 → ‖γ v t‖ < 1) ∧
      (∀ u v, u ≠ v →
        ((cycleGraph (2 * m)).Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty)) ∧
      (∀ a b c : Fin m, sbtw a b c → Circle.IsStrictCyclicTriple
        (outerAnchorCircle γ hnorm (evenCycleVert m a))
        (outerAnchorCircle γ hnorm (evenCycleVert m b))
        (outerAnchorCircle γ hnorm (evenCycleVert m c))) :=
  let ⟨_, hγ, hnorm, hinj, hball, hadj⟩ := hG
  let ⟨γ', hnorm', _, h⟩ := exists_even_cycle_rep_ccw hm hγ hnorm hinj hball hadj; ⟨γ', hnorm', h⟩

/-- Positive witness: `cycleGraph 6` (`m = 3`) is an outer-string graph. -/
theorem isOuterStringGraph_cycleGraph_six : (cycleGraph 6).IsOuterStringGraph :=
  IsOuterKStringGraph.isOuterStringGraph <|
    ((isCircleChordGraph_fin_iff _).mpr ⟨![0, 2, 4, 6, 8, 1], ![3, 5, 7, 9, 11, 10], by decide,
      by rintro (u | u) (v | v) h <;> fin_cases u <;> fin_cases v <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at h <;> first | rfl | exact absurd h (by decide),
      by intro u v hne; fin_cases u <;> fin_cases v <;> first | exact (hne rfl).elim |
        (simp only [cycleGraph_adj, chordsAlternate_iff]; decide)⟩).isOuterKStringGraph_one

/-- Positive witness for `m = 2`: `cycleGraph 4` is also an outer-string graph. -/
theorem isOuterStringGraph_cycleGraph_four : (cycleGraph 4).IsOuterStringGraph :=
  IsOuterKStringGraph.isOuterStringGraph <|
    ((isCircleChordGraph_fin_iff _).mpr ⟨![0, 2, 4, 1], ![3, 5, 7, 6], by decide,
      by rintro (u | u) (v | v) h <;> fin_cases u <;> fin_cases v <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at h <;> first | rfl | exact absurd h (by decide),
      by intro u v hne; fin_cases u <;> fin_cases v <;> first | exact (hne rfl).elim |
        (simp only [cycleGraph_adj, chordsAlternate_iff]; decide)⟩).isOuterKStringGraph_one

/-- Sharpness witness for `m ≥ 3`: `Fin 2` (`m = 2`) has no strict cyclic triples `sbtw a b c`. -/
theorem not_sbtw_fin_two (a b c : Fin 2) : ¬ sbtw a b c := by
  rw [Fin.sbtw_iff]; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Non-tautology witness (`m = 4`): an injective map `Fin 4 → Circle` neither CCW nor CW. -/
theorem exists_non_monotone_circle_map_fin_four :
    ∃ f : Fin 4 → Circle, Function.Injective f ∧
      ¬ (∀ a b c : Fin 4, sbtw a b c → Circle.IsStrictCyclicTriple (f a) (f b) (f c)) ∧
      ¬ (∀ a b c : Fin 4, sbtw a b c → Circle.IsStrictCyclicTriple (f c) (f b) (f a)) := by
  let f : Fin 4 → Circle := ![1, -1, Circle.exp (Real.pi / 2), Circle.exp (-Real.pi / 2)]
  have hsep := Circle.separates_one_neg_one_exp_pi_div_two_exp_neg_pi_div_two
  have h2 := hsep.notMem_pair_left; have h3 := hsep.notMem_pair_right
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2 h3
  refine ⟨f, fun i j hij ↦ by_contra fun h ↦ ?_, fun hccw ↦
    Circle.not_isStrictCyclicTriple_one_neg_one_exp_pi_div_two
      (hccw 0 1 2 (by rw [Fin.sbtw_iff]; decide)), fun hcw ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact h rfl | exact hsep.ne_left hij | exact hsep.ne_left hij.symm |
        exact hsep.ne_right hij | exact hsep.ne_right hij.symm |
        exact h2.1 hij | exact h2.1 hij.symm | exact h2.2 hij | exact h2.2 hij.symm |
        exact h3.1 hij | exact h3.1 hij.symm | exact h3.2 hij | exact h3.2 hij.symm
  · rcases Circle.separates_iff.mp hsep with ⟨_, hb⟩ | ⟨_, hbad⟩
    · exact hb.asymm (hcw 0 1 3 (by rw [Fin.sbtw_iff]; decide)).rotate.rotate
    · exact Circle.isStrictCyclicTriple_one_exp_pi_div_two_neg_one.asymm hbad

end PaperLib.SimpleGraph
