/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters
public import PaperLib.Topology.Connected.Continuum

/-!
# The Bilateral Hilbert Cube Shift

This module constructs the bi-infinite Hilbert cube $[0, 1]^{\mathbb{Z}}$
(`PaperLib.Dynamics.HilbertCubeInt`) equipped with the weighted supremum metric
$$d(x, y) = \sup_{i \in \mathbb{Z}} \frac{|x_i - y_i|}{2^{|i|}},$$
proves that this metric induces the product topology on $\mathbb{Z} \to [0, 1]$ (making the space
a nontrivial compact connected metric space), defines the bilateral shift homeomorphism
`PaperLib.Dynamics.hilbertCubeShift`, and proves its three core dynamical properties:
- sensitivity with explicit separation bound $1 / 3$;
- the two-sided shadowing property (`Dynamics.HasTwoSidedShadowing`);
- failure of continuum-wise expansivity via explicit non-degenerate coordinate subcontinua
  `PaperLib.Dynamics.hilbertCubeBox` contained in $W^s_\varepsilon(x) \cap W^u_\varepsilon(x)$.

## Main declarations

- `PaperLib.Dynamics.HilbertCubeInt`, `PaperLib.Dynamics.hilbertCubeDist`,
  `PaperLib.Dynamics.instMetricSpaceHilbertCubeInt`, `PaperLib.Dynamics.dist_hilbertCubeInt_eq`,
  `PaperLib.Dynamics.HilbertCubeInt.homeomorphPi`: bi-infinite Hilbert cube carrier, weighted
  supremum metric, product-topology homeomorphism, and compact, connected, nontrivial instances.
- `PaperLib.Dynamics.hilbertCubeShift`, `PaperLib.Dynamics.hilbertCubeShift_apply`,
  `PaperLib.Dynamics.hilbertCubeShift_symm_apply`, `PaperLib.Dynamics.hilbertCubeShift_zpow_apply`,
  `PaperLib.Dynamics.hilbertCubeShift_iterate_apply`: bilateral shift homeomorphism on
  `PaperLib.Dynamics.HilbertCubeInt` and its integer and natural iterate formulas.
- `PaperLib.Dynamics.hilbertCubeShift_sensitive_bound`: explicit sensitivity bound $1 / 3$ for
  `PaperLib.Dynamics.hilbertCubeShift`.
- `PaperLib.Dynamics.hasTwoSidedShadowing_hilbertCubeShift`: two-sided shadowing for
  `PaperLib.Dynamics.hilbertCubeShift`.
- `PaperLib.Dynamics.hilbertCubeBox`, `PaperLib.Dynamics.isContinuum_hilbertCubeBox`,
  `PaperLib.Dynamics.nontrivial_hilbertCubeBox`,
  `PaperLib.Dynamics.hilbertCubeBox_subset_localStable_inter_localUnstable`,
  `PaperLib.Dynamics.not_isTotallyDisconnected_localUnstable_inter_localStable_hilbertCubeShift`:
  non-degenerate coordinate subcontinua inside local dynamical balls, showing that
  $W^u_\varepsilon(x) \cap W^s_\varepsilon(x)$ is not totally disconnected for $\varepsilon > 0$.
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### Bi-infinite Hilbert cube and weighted supremum metric -/

section HilbertCubeCarrier

/-- The bi-infinite Hilbert cube $[0, 1]^{\mathbb{Z}}$, whose elements are bi-infinite sequences in
`unitInterval`. -/
@[ext]
structure HilbertCubeInt where
  /-- Coordinate function $\mathbb{Z} \to [0, 1]$ of a point in the bi-infinite Hilbert cube. -/
  toFun : ℤ → unitInterval

/-- The weighted supremum distance
$d(x, y) = \sup_{i \in \mathbb{Z}} |x_i - y_i| / 2^{|i|}$ on `PaperLib.Dynamics.HilbertCubeInt`. -/
noncomputable def hilbertCubeDist (x y : HilbertCubeInt) : ℝ :=
  ⨆ i : ℤ, |(x.toFun i : ℝ) - (y.toFun i : ℝ)| / (2 : ℝ) ^ i.natAbs

/-- Definitional unfolding of `PaperLib.Dynamics.hilbertCubeDist`. -/
lemma hilbertCubeDist_def (x y : HilbertCubeInt) :
    hilbertCubeDist x y = ⨆ i : ℤ, |(x.toFun i : ℝ) - (y.toFun i : ℝ)| / (2 : ℝ) ^ i.natAbs := by
  rfl

private lemma abs_sub_unitInterval_le_one (a b : unitInterval) : |(a : ℝ) - (b : ℝ)| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [a.2.1, b.2.2], by linarith [a.2.2, b.2.1]⟩

private lemma hilbertCubeTerm_nonneg (x y : HilbertCubeInt) (i : ℤ) :
    0 ≤ |(x.toFun i : ℝ) - (y.toFun i : ℝ)| / (2 : ℝ) ^ i.natAbs := by
  positivity

private lemma hilbertCubeTerm_le_inv_two_pow (x y : HilbertCubeInt) (i : ℤ) :
    |(x.toFun i : ℝ) - (y.toFun i : ℝ)| / (2 : ℝ) ^ i.natAbs ≤ 1 / (2 : ℝ) ^ i.natAbs := by
  exact div_le_div_of_nonneg_right (abs_sub_unitInterval_le_one _ _) (by positivity)

private lemma hilbertCubeTerm_le_one (x y : HilbertCubeInt) (i : ℤ) :
    |(x.toFun i : ℝ) - (y.toFun i : ℝ)| / (2 : ℝ) ^ i.natAbs ≤ 1 := by
  refine (hilbertCubeTerm_le_inv_two_pow x y i).trans ?_
  exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)

/-- For any two points in `PaperLib.Dynamics.HilbertCubeInt`, the family of weighted coordinate
differences is bounded above by `1`. -/
theorem bddAbove_hilbertCubeDist_range (x y : HilbertCubeInt) :
    BddAbove (Set.range fun i : ℤ ↦ |(x.toFun i : ℝ) - (y.toFun i : ℝ)| / (2 : ℝ) ^ i.natAbs) :=
  ⟨1, by rintro _ ⟨i, rfl⟩; exact hilbertCubeTerm_le_one x y i⟩

/-- Each weighted coordinate difference $|x_i - y_i| / 2^{|i|}$ is bounded above by
`PaperLib.Dynamics.hilbertCubeDist x y`. -/
theorem abs_sub_div_two_pow_le_hilbertCubeDist (x y : HilbertCubeInt) (i : ℤ) :
    |(x.toFun i : ℝ) - (y.toFun i : ℝ)| / (2 : ℝ) ^ i.natAbs ≤ hilbertCubeDist x y :=
  le_ciSup (bddAbove_hilbertCubeDist_range x y) i

/-- `PaperLib.Dynamics.hilbertCubeDist x y` is bounded above by `r` whenever every weighted
coordinate difference is bounded above by `r`. -/
theorem hilbertCubeDist_le_of_forall {x y : HilbertCubeInt} {r : ℝ}
    (hr : ∀ i : ℤ, |(x.toFun i : ℝ) - (y.toFun i : ℝ)| / (2 : ℝ) ^ i.natAbs ≤ r) :
    hilbertCubeDist x y ≤ r :=
  ciSup_le hr

/-- `PaperLib.Dynamics.hilbertCubeDist` is nonnegative. -/
theorem hilbertCubeDist_nonneg (x y : HilbertCubeInt) : 0 ≤ hilbertCubeDist x y :=
  (hilbertCubeTerm_nonneg x y 0).trans (abs_sub_div_two_pow_le_hilbertCubeDist x y 0)

/-- `PaperLib.Dynamics.hilbertCubeDist` is at most `1`. -/
theorem hilbertCubeDist_le_one (x y : HilbertCubeInt) : hilbertCubeDist x y ≤ 1 :=
  hilbertCubeDist_le_of_forall (hilbertCubeTerm_le_one x y)

/-- `PaperLib.Dynamics.hilbertCubeDist` vanishes on the diagonal. -/
@[simp, grind =]
theorem hilbertCubeDist_self (x : HilbertCubeInt) : hilbertCubeDist x x = 0 := by
  refine le_antisymm ?_ (hilbertCubeDist_nonneg x x)
  exact hilbertCubeDist_le_of_forall fun i ↦ by simp

/-- `PaperLib.Dynamics.hilbertCubeDist` is symmetric. -/
theorem hilbertCubeDist_comm (x y : HilbertCubeInt) :
    hilbertCubeDist x y = hilbertCubeDist y x := by
  simp only [hilbertCubeDist_def, abs_sub_comm]

/-- `PaperLib.Dynamics.hilbertCubeDist` satisfies the triangle inequality. -/
theorem hilbertCubeDist_triangle (x y z : HilbertCubeInt) :
    hilbertCubeDist x z ≤ hilbertCubeDist x y + hilbertCubeDist y z := by
  refine hilbertCubeDist_le_of_forall fun i ↦ ?_
  have h1 : |(x.toFun i : ℝ) - (z.toFun i : ℝ)| ≤
      |(x.toFun i : ℝ) - (y.toFun i : ℝ)| + |(y.toFun i : ℝ) - (z.toFun i : ℝ)| :=
    abs_sub_le _ _ _
  have h2 : |(x.toFun i : ℝ) - (z.toFun i : ℝ)| / (2 : ℝ) ^ i.natAbs ≤
      |(x.toFun i : ℝ) - (y.toFun i : ℝ)| / (2 : ℝ) ^ i.natAbs +
        |(y.toFun i : ℝ) - (z.toFun i : ℝ)| / (2 : ℝ) ^ i.natAbs := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  exact h2.trans (add_le_add (abs_sub_div_two_pow_le_hilbertCubeDist x y i)
    (abs_sub_div_two_pow_le_hilbertCubeDist y z i))

/-- Vanishing of `PaperLib.Dynamics.hilbertCubeDist x y` forces `x = y`. -/
theorem eq_of_hilbertCubeDist_eq_zero {x y : HilbertCubeInt} (h : hilbertCubeDist x y = 0) :
    x = y := by
  ext i
  have hle : |(x.toFun i : ℝ) - (y.toFun i : ℝ)| / (2 : ℝ) ^ i.natAbs ≤ 0 :=
    h ▸ abs_sub_div_two_pow_le_hilbertCubeDist x y i
  have hzero : |(x.toFun i : ℝ) - (y.toFun i : ℝ)| ≤ 0 :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ i.natAbs)).mp hle |>.trans (by simp)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

private lemma hilbertCubeDist_lt_iff_exists_finset {x y : HilbertCubeInt} {ε : ℝ} :
    (∃ N : ℕ, 1 / (2 : ℝ) ^ N < ε ∧
      ∀ i : ℤ, i.natAbs ≤ N → |(x.toFun i : ℝ) - (y.toFun i : ℝ)| < ε) →
      hilbertCubeDist x y < ε := by
  rintro ⟨N, hN, hcoord⟩
  let f : ℤ → ℝ := fun i ↦ |(x.toFun i : ℝ) - (y.toFun i : ℝ)| / (2 : ℝ) ^ i.natAbs
  have hIcc_ne : (Finset.Icc (-(N : ℤ)) (N : ℤ)).Nonempty :=
    ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let M : ℝ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).sup' hIcc_ne f
  have hM_lt : M < ε := by
    refine Finset.sup'_lt_iff hIcc_ne |>.mpr fun i hi ↦ ?_
    have hi_abs : i.natAbs ≤ N := by
      have hmem := Finset.mem_Icc.mp hi
      omega
    have hdiv_le : f i ≤ |(x.toFun i : ℝ) - (y.toFun i : ℝ)| :=
      div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    exact hdiv_le.trans_lt (hcoord i hi_abs)
  have hsup_le : hilbertCubeDist x y ≤ max M (1 / (2 : ℝ) ^ N) := by
    refine hilbertCubeDist_le_of_forall fun i ↦ ?_
    by_cases hi : i.natAbs ≤ N
    · refine le_trans ?_ (le_max_left _ _)
      exact Finset.le_sup' f (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · refine le_trans (hilbertCubeTerm_le_inv_two_pow x y i) (le_trans ?_ (le_max_right _ _))
      have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ i.natAbs :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      exact one_div_le_one_div_of_le (by positivity) hpow
  exact hsup_le.trans_lt (max_lt hM_lt hN)

/-- Openness in the topology induced by `HilbertCubeInt.toFun` from the product topology on
`ℤ → unitInterval` coincides with metric openness under `PaperLib.Dynamics.hilbertCubeDist`. -/
theorem isOpen_hilbertCubePi_iff (s : Set HilbertCubeInt) :
    @IsOpen HilbertCubeInt (TopologicalSpace.induced HilbertCubeInt.toFun inferInstance) s ↔
      ∀ x ∈ s, ∃ ε > 0, ∀ y : HilbertCubeInt, hilbertCubeDist x y < ε → y ∈ s := by
  let _ : TopologicalSpace HilbertCubeInt :=
    TopologicalSpace.induced HilbertCubeInt.toFun inferInstance
  rw [isOpen_iff_mem_nhds]
  refine forall₂_congr fun x _ ↦ ?_
  rw [nhds_induced, Filter.mem_comap]
  constructor
  · rintro ⟨U, hU, hUs⟩
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨I, t, ht, hItU⟩ := hU
    have hrad : ∀ i : I, ∃ r : ℝ, 0 < r ∧ Metric.ball (x.toFun i.1) r ⊆ t i.1 := fun i ↦
      Metric.mem_nhds_iff.mp (ht i.1)
    choose r hr_pos hr_sub using hrad
    rcases I.eq_empty_or_nonempty with rfl | hI_ne
    · refine ⟨1, zero_lt_one, fun y _ ↦ hUs (hItU fun i hi ↦ False.elim (by simp at hi))⟩
    · let g : ℤ → ℝ := fun i ↦
        if hi : i ∈ I then r ⟨i, hi⟩ / (2 : ℝ) ^ i.natAbs else 1
      let ε : ℝ := I.inf' hI_ne g
      have hε_pos : 0 < ε := by
        refine (Finset.lt_inf'_iff hI_ne).mpr fun i hi ↦ ?_
        have hgi : g i = r ⟨i, hi⟩ / (2 : ℝ) ^ i.natAbs := dite_eq_left hi
        rw [hgi]
        have hri := hr_pos ⟨i, hi⟩
        positivity
      refine ⟨ε, hε_pos, fun y hy ↦ hUs (hItU fun i hi ↦ hr_sub ⟨i, hi⟩ ?_)⟩
      have hε_le : ε ≤ r ⟨i, hi⟩ / (2 : ℝ) ^ i.natAbs := by
        have hgi : g i = r ⟨i, hi⟩ / (2 : ℝ) ^ i.natAbs := dite_eq_left hi
        exact hgi ▸ Finset.inf'_le g hi
      have hdiv_lt : |(x.toFun i : ℝ) - (y.toFun i : ℝ)| / (2 : ℝ) ^ i.natAbs <
          r ⟨i, hi⟩ / (2 : ℝ) ^ i.natAbs :=
        (abs_sub_div_two_pow_le_hilbertCubeDist x y i).trans_lt (hy.trans_le hε_le)
      have hlt : |(x.toFun i : ℝ) - (y.toFun i : ℝ)| < r ⟨i, hi⟩ :=
        (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ i.natAbs)).mp hdiv_lt
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
      exact hlt
  · rintro ⟨ε, hε, hsub⟩
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < ε := exists_pow_lt_of_lt_one hε (by norm_num)
    have hN' : 1 / (2 : ℝ) ^ N < ε := by simpa only [one_div_pow] using hN
    let K : Set ℤ := ↑(Finset.Icc (-(N : ℤ)) (N : ℤ))
    let U : Set (ℤ → unitInterval) := K.pi fun i ↦ Metric.ball (x.toFun i) ε
    refine ⟨U, set_pi_mem_nhds (Finset.finite_toSet _) fun i _ ↦ Metric.ball_mem_nhds _ hε,
      fun y hy ↦ hsub y ?_⟩
    refine hilbertCubeDist_lt_iff_exists_finset ⟨N, hN', fun i hi ↦ ?_⟩
    have hyi : y.toFun i ∈ Metric.ball (x.toFun i) ε :=
      hy i (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at hyi
    exact hyi

/-- Canonical `MetricSpace` instance on `PaperLib.Dynamics.HilbertCubeInt`, whose distance is
definitionally `PaperLib.Dynamics.hilbertCubeDist` and whose induced topology coincides with the
product topology on `ℤ → unitInterval`. -/
noncomputable instance instMetricSpaceHilbertCubeInt : MetricSpace HilbertCubeInt :=
  @MetricSpace.ofDistTopology HilbertCubeInt
    (TopologicalSpace.induced HilbertCubeInt.toFun inferInstance)
    hilbertCubeDist hilbertCubeDist_self hilbertCubeDist_comm hilbertCubeDist_triangle
    isOpen_hilbertCubePi_iff (fun _ _ h ↦ eq_of_hilbertCubeDist_eq_zero h)

/-- Definitional formula for `dist` on `PaperLib.Dynamics.HilbertCubeInt`. -/
@[simp, grind =]
theorem dist_hilbertCubeInt_eq (x y : HilbertCubeInt) : dist x y = hilbertCubeDist x y :=
  rfl

/-- Canonical homeomorphism `PaperLib.Dynamics.HilbertCubeInt ≃ₜ (ℤ → unitInterval)` identifying the
weighted supremum metric topology with the product topology on `ℤ → unitInterval`. -/
noncomputable def HilbertCubeInt.homeomorphPi : HilbertCubeInt ≃ₜ (ℤ → unitInterval) where
  toFun := HilbertCubeInt.toFun
  invFun := HilbertCubeInt.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Definitional unfolding of `PaperLib.Dynamics.HilbertCubeInt.homeomorphPi`. -/
lemma HilbertCubeInt.homeomorphPi_def :
    HilbertCubeInt.homeomorphPi =
      { toFun := HilbertCubeInt.toFun
        invFun := HilbertCubeInt.mk
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_induced_dom
        continuous_invFun := continuous_induced_rng.mpr continuous_id } := by
  rfl

/-- Applying `PaperLib.Dynamics.HilbertCubeInt.homeomorphPi` extracts the underlying coordinate
function. -/
@[simp, grind =]
lemma HilbertCubeInt.homeomorphPi_apply (x : HilbertCubeInt) :
    HilbertCubeInt.homeomorphPi x = x.toFun := by
  rfl

/-- Applying the inverse of `PaperLib.Dynamics.HilbertCubeInt.homeomorphPi` wraps a coordinate
function. -/
@[simp, grind =]
lemma HilbertCubeInt.homeomorphPi_symm_apply (f : ℤ → unitInterval) :
    HilbertCubeInt.homeomorphPi.symm f = ⟨f⟩ := by
  rfl

/-- `PaperLib.Dynamics.HilbertCubeInt` is compact, being homeomorphic to the product
`ℤ → unitInterval`. -/
instance instCompactSpaceHilbertCubeInt : CompactSpace HilbertCubeInt :=
  HilbertCubeInt.homeomorphPi.symm.compactSpace

/-- `PaperLib.Dynamics.HilbertCubeInt` is connected, being homeomorphic to the product
`ℤ → unitInterval`. -/
instance instConnectedSpaceHilbertCubeInt : ConnectedSpace HilbertCubeInt :=
  HilbertCubeInt.homeomorphPi.symm.surjective.connectedSpace
    HilbertCubeInt.homeomorphPi.symm.continuous

/-- `PaperLib.Dynamics.HilbertCubeInt` is nontrivial, witnessed by the constant `0` and constant `1`
sequences. -/
instance instNontrivialHilbertCubeInt : Nontrivial HilbertCubeInt :=
  ⟨⟨⟨fun _ ↦ 0⟩, ⟨fun _ ↦ 1⟩,
    fun h ↦ zero_ne_one (congrArg (fun x : HilbertCubeInt ↦ (x.toFun 0 : ℝ)) h)⟩⟩

end HilbertCubeCarrier

/-! ### The bilateral Hilbert cube shift homeomorphism -/

section HilbertCubeShiftDef

/-- The bilateral shift homeomorphism $\sigma : [0, 1]^{\mathbb{Z}} \to [0, 1]^{\mathbb{Z}}$ given
coordinatewise by $(\sigma x)_i = x_{i + 1}$. -/
noncomputable def hilbertCubeShift : HilbertCubeInt ≃ₜ HilbertCubeInt :=
  (HilbertCubeInt.homeomorphPi.trans (twoSidedShift unitInterval)).trans
    HilbertCubeInt.homeomorphPi.symm

/-- Definitional unfolding of `PaperLib.Dynamics.hilbertCubeShift`. -/
lemma hilbertCubeShift_def :
    hilbertCubeShift =
      (HilbertCubeInt.homeomorphPi.trans (twoSidedShift unitInterval)).trans
        HilbertCubeInt.homeomorphPi.symm := by
  rfl

/-- Coordinatewise action of `PaperLib.Dynamics.hilbertCubeShift`. -/
@[simp, grind =]
lemma hilbertCubeShift_apply (x : HilbertCubeInt) (i : ℤ) :
    (hilbertCubeShift x).toFun i = x.toFun (i + 1) := by
  rfl

/-- Coordinatewise action of the inverse `PaperLib.Dynamics.hilbertCubeShift.symm`. -/
@[simp, grind =]
lemma hilbertCubeShift_symm_apply (x : HilbertCubeInt) (i : ℤ) :
    (hilbertCubeShift.symm x).toFun i = x.toFun (i - 1) := by
  rfl

/-- Coordinatewise action of the `n`-th forward iterate of `PaperLib.Dynamics.hilbertCubeShift`. -/
@[simp, grind =]
lemma hilbertCubeShift_iterate_apply (n : ℕ) (x : HilbertCubeInt) (i : ℤ) :
    (hilbertCubeShift^[n] x).toFun i = x.toFun (i + (n : ℤ)) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hilbertCubeShift_apply, ih]
    exact congrArg x.toFun (by omega)

private lemma hilbertCubeShift_symm_iterate_apply (n : ℕ) (x : HilbertCubeInt) (i : ℤ) :
    (hilbertCubeShift.symm^[n] x).toFun i = x.toFun (i - (n : ℤ)) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hilbertCubeShift_symm_apply, ih]
    exact congrArg x.toFun (by omega)

/-- Coordinatewise action of any integer power `hilbertCubeShift ^ n`. -/
@[simp, grind =]
lemma hilbertCubeShift_zpow_apply (n : ℤ) (x : HilbertCubeInt) (i : ℤ) :
    ((hilbertCubeShift ^ n) x).toFun i = x.toFun (i + n) := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate, hilbertCubeShift_iterate_apply]
  | negSucc m =>
    have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    rw [hneg, ← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate,
      hilbertCubeShift_symm_iterate_apply]
    exact congrArg x.toFun (by omega)

end HilbertCubeShiftDef

/-! ### Sensitivity of the bilateral Hilbert cube shift -/

section Sensitivity

private lemma exists_unitInterval_abs_sub_gt_third (a : unitInterval) :
    ∃ b : unitInterval, (1 / 3 : ℝ) < |(a : ℝ) - (b : ℝ)| := by
  by_cases ha : (a : ℝ) ≤ 1 / 2
  · refine ⟨1, ?_⟩
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [h1, abs_of_nonpos (by linarith [a.2.2])]
    linarith
  · refine ⟨0, ?_⟩
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [h0, sub_zero, abs_of_nonneg a.2.1]
    linarith

/-- The bilateral shift `PaperLib.Dynamics.hilbertCubeShift` satisfies the sensitivity bound with
constant `1 / 3`: for every `x` and `δ > 0`, there exist `y` with `dist x y < δ` and `n : ℕ`
such that `1 / 3 < dist (hilbertCubeShift^[n] x) (hilbertCubeShift^[n] y)`. -/
theorem hilbertCubeShift_sensitive_bound :
    ∀ x : HilbertCubeInt, ∀ δ > 0, ∃ y : HilbertCubeInt,
      dist x y < δ ∧
        ∃ n : ℕ, (1 / 3 : ℝ) < dist (hilbertCubeShift^[n] x) (hilbertCubeShift^[n] y) := by
  intro x δ hδ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < δ := exists_pow_lt_of_lt_one hδ (by norm_num)
  obtain ⟨b, hb⟩ := exists_unitInterval_abs_sub_gt_third (x.toFun (n : ℤ))
  classical
  let y : HilbertCubeInt := ⟨Function.update x.toFun (n : ℤ) b⟩
  refine ⟨y, ?_, n, ?_⟩
  · have hle : dist x y ≤ (1 / 2 : ℝ) ^ n := by
      rw [dist_hilbertCubeInt_eq]
      refine hilbertCubeDist_le_of_forall fun i ↦ ?_
      by_cases hi : i = (n : ℤ)
      · subst hi
        have hnat : (n : ℤ).natAbs = n := Int.natAbs_natCast n
        rw [hnat, one_div_pow]
        exact hilbertCubeTerm_le_inv_two_pow x y (n : ℤ) |> fun h ↦ by
          simpa only [hnat] using h
      · have heq : y.toFun i = x.toFun i := Function.update_of_ne hi b x.toFun
        rw [heq, sub_self, abs_zero, zero_div]
        positivity
    exact hle.trans_lt hn
  · rw [dist_hilbertCubeInt_eq]
    have h0 := abs_sub_div_two_pow_le_hilbertCubeDist
      (hilbertCubeShift^[n] x) (hilbertCubeShift^[n] y) 0
    simp only [hilbertCubeShift_iterate_apply, zero_add, Int.natAbs_zero, pow_zero, div_one,
      y, Function.update_self] at h0
    exact hb.trans_le h0

end Sensitivity

/-! ### Two-sided shadowing for the bilateral Hilbert cube shift -/

section Shadowing

private lemma abs_sub_coord_of_dist_lt {x y : HilbertCubeInt} {δ : ℝ} (hxy : dist x y < δ)
    (i : ℤ) : |(x.toFun i : ℝ) - (y.toFun i : ℝ)| < δ * (2 : ℝ) ^ i.natAbs := by
  rw [dist_hilbertCubeInt_eq] at hxy
  have hle := abs_sub_div_two_pow_le_hilbertCubeDist x y i
  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ i.natAbs)).mp (hle.trans_lt hxy)

/-- The bilateral shift `PaperLib.Dynamics.hilbertCubeShift` has the two-sided shadowing
property. -/
theorem hasTwoSidedShadowing_hilbertCubeShift : HasTwoSidedShadowing hilbertCubeShift := by
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < ε := exists_pow_lt_of_lt_one hε (by norm_num)
  have hN_inv : 1 / (2 : ℝ) ^ N < ε := by simpa only [one_div_pow] using hN
  let δ : ℝ := ε / (((N : ℝ) + 1) * (2 : ℝ) ^ (N + 1))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  let z : HilbertCubeInt := ⟨fun k ↦ (ξ k).toFun 0⟩
  have hstep : ∀ (m : ℤ) (k : ℕ), k ≤ N →
      |((ξ m).toFun (k : ℤ) : ℝ) - ((ξ (m + (k : ℤ))).toFun 0 : ℝ)| ≤
        (k : ℝ) * (δ * (2 : ℝ) ^ N) ∧
      |((ξ m).toFun (-(k : ℤ)) : ℝ) - ((ξ (m - (k : ℤ))).toFun 0 : ℝ)| ≤
        (k : ℝ) * (δ * (2 : ℝ) ^ (N + 1)) := by
    intro m k
    induction k generalizing m with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      have hpos : |((ξ m).toFun ((k + 1 : ℕ) : ℤ) : ℝ) - ((ξ (m + 1)).toFun (k : ℤ) : ℝ)| <
          δ * (2 : ℝ) ^ k := by
        have h1 := abs_sub_coord_of_dist_lt (hξ.2 m) (k : ℤ)
        rw [hilbertCubeShift_apply, Int.natAbs_natCast] at h1
        simpa only [Nat.cast_add, Nat.cast_one] using h1
      have hpos_pow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_le
      have hpos_step : |((ξ m).toFun ((k + 1 : ℕ) : ℤ) : ℝ) - ((ξ (m + 1)).toFun (k : ℤ) : ℝ)| ≤
          δ * (2 : ℝ) ^ N :=
        hpos.le.trans (mul_le_mul_of_nonneg_left hpos_pow hδ_pos.le)
      have hpos_ih := (ih (m + 1) hk_le).1
      rw [show m + 1 + (k : ℤ) = m + ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hpos_ih
      have hneg : |((ξ (m - 1)).toFun (-(k : ℤ)) : ℝ) - ((ξ m).toFun (-((k + 1 : ℕ) : ℤ)) : ℝ)| <
          δ * (2 : ℝ) ^ (k + 1) := by
        have h1 := abs_sub_coord_of_dist_lt (hξ.2 (m - 1)) (-((k + 1 : ℕ) : ℤ))
        rw [hilbertCubeShift_apply, show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by omega,
          show m - 1 + 1 = m by omega, Int.natAbs_neg, Int.natAbs_natCast] at h1
        exact h1
      have hneg_pow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (N + 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ hk_le)
      have hneg_step :
          |((ξ m).toFun (-((k + 1 : ℕ) : ℤ)) : ℝ) - ((ξ (m - 1)).toFun (-(k : ℤ)) : ℝ)| ≤
            δ * (2 : ℝ) ^ (N + 1) := by
        rw [abs_sub_comm]
        exact hneg.le.trans (mul_le_mul_of_nonneg_left hneg_pow hδ_pos.le)
      have hneg_ih := (ih (m - 1) hk_le).2
      rw [show m - 1 - (k : ℤ) = m - ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hneg_ih
      refine ⟨?_, ?_⟩
      · have htri := abs_sub_le ((ξ m).toFun ((k + 1 : ℕ) : ℤ) : ℝ)
          ((ξ (m + 1)).toFun (k : ℤ) : ℝ) ((ξ (m + ((k + 1 : ℕ) : ℤ))).toFun 0 : ℝ)
        calc |((ξ m).toFun ((k + 1 : ℕ) : ℤ) : ℝ) - ((ξ (m + ((k + 1 : ℕ) : ℤ))).toFun 0 : ℝ)|
            ≤ δ * (2 : ℝ) ^ N + (k : ℝ) * (δ * (2 : ℝ) ^ N) := by linarith
          _ = ((k + 1 : ℕ) : ℝ) * (δ * (2 : ℝ) ^ N) := by push_cast; ring
      · have htri := abs_sub_le ((ξ m).toFun (-((k + 1 : ℕ) : ℤ)) : ℝ)
          ((ξ (m - 1)).toFun (-(k : ℤ)) : ℝ) ((ξ (m - ((k + 1 : ℕ) : ℤ))).toFun 0 : ℝ)
        calc |((ξ m).toFun (-((k + 1 : ℕ) : ℤ)) : ℝ) - ((ξ (m - ((k + 1 : ℕ) : ℤ))).toFun 0 : ℝ)|
            ≤ δ * (2 : ℝ) ^ (N + 1) + (k : ℝ) * (δ * (2 : ℝ) ^ (N + 1)) := by linarith
          _ = ((k + 1 : ℕ) : ℝ) * (δ * (2 : ℝ) ^ (N + 1)) := by push_cast; ring
  refine ⟨z, hε, fun n ↦ ?_⟩
  rw [dist_hilbertCubeInt_eq]
  refine hilbertCubeDist_lt_iff_exists_finset ⟨N, hN_inv, fun i hi ↦ ?_⟩
  rw [hilbertCubeShift_zpow_apply, abs_sub_comm]
  have hbound : (i.natAbs : ℝ) * (δ * (2 : ℝ) ^ (N + 1)) < ε := by
    have hmul : (i.natAbs : ℝ) * (δ * (2 : ℝ) ^ (N + 1)) =
        (i.natAbs : ℝ) / ((N : ℝ) + 1) * ε := by
      dsimp only [δ]
      field_simp
    rw [hmul]
    have hlt1 : (i.natAbs : ℝ) / ((N : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (i.natAbs : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hi
      linarith
    nlinarith
  rcases Int.natAbs_eq i with hi_pos | hi_neg
  · have hpos := (hstep n i.natAbs hi).1
    rw [← hi_pos, add_comm n i] at hpos
    have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ N)
    have hle : (i.natAbs : ℝ) * (δ * (2 : ℝ) ^ N) ≤ (i.natAbs : ℝ) * (δ * (2 : ℝ) ^ (N + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hδ_pos.le) (Nat.cast_nonneg _)
    exact (hpos.trans hle).trans_lt hbound
  · have hneg := (hstep n i.natAbs hi).2
    rw [← hi_neg] at hneg
    have hsub : n - (i.natAbs : ℤ) = i + n := by omega
    rw [hsub] at hneg
    exact hneg.trans_lt hbound

end Shadowing

/-! ### Coordinate subcontinua and failure of cw-expansivity -/

section SubcontinuumBox

/-- The closed coordinate box around `x` of coordinatewise radius `ε` in
`PaperLib.Dynamics.HilbertCubeInt`: all `y` with $|y_i - x_i| \le \varepsilon$ for every
$i \in \mathbb{Z}$. -/
def hilbertCubeBox (x : HilbertCubeInt) (ε : ℝ) : Set HilbertCubeInt :=
  {y | ∀ i : ℤ, |(y.toFun i : ℝ) - (x.toFun i : ℝ)| ≤ ε}

/-- Definitional unfolding of `PaperLib.Dynamics.hilbertCubeBox`. -/
lemma hilbertCubeBox_def (x : HilbertCubeInt) (ε : ℝ) :
    hilbertCubeBox x ε = {y | ∀ i : ℤ, |(y.toFun i : ℝ) - (x.toFun i : ℝ)| ≤ ε} := by
  rfl

/-- Membership characterization for `PaperLib.Dynamics.hilbertCubeBox`. -/
@[grind =]
lemma mem_hilbertCubeBox_iff {x y : HilbertCubeInt} {ε : ℝ} :
    y ∈ hilbertCubeBox x ε ↔ ∀ i : ℤ, |(y.toFun i : ℝ) - (x.toFun i : ℝ)| ≤ ε :=
  Iff.rfl

private def hilbertCubeBoxCoord (x : HilbertCubeInt) (ε : ℝ) (i : ℤ) : Set unitInterval :=
  {t | |(t : ℝ) - (x.toFun i : ℝ)| ≤ ε}

private lemma hilbertCubeBoxCoord_eq_Icc (x : HilbertCubeInt) {ε : ℝ} (hε : 0 ≤ ε) (i : ℤ) :
    hilbertCubeBoxCoord x ε i =
      Set.Icc
        ⟨max 0 ((x.toFun i : ℝ) - ε), le_max_left _ _,
          max_le zero_le_one (by linarith [(x.toFun i).2.2])⟩
        ⟨min 1 ((x.toFun i : ℝ) + ε), le_min zero_le_one (by linarith [(x.toFun i).2.1]),
          min_le_left _ _⟩ := by
  ext t
  simp only [hilbertCubeBoxCoord, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  change _ ↔ max 0 ((x.toFun i : ℝ) - ε) ≤ (t : ℝ) ∧ (t : ℝ) ≤ min 1 ((x.toFun i : ℝ) + ε)
  rw [max_le_iff, le_min_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨t.2.1, by linarith⟩, ⟨t.2.2, by linarith⟩⟩,
    fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma hilbertCubeBox_eq_preimage_pi (x : HilbertCubeInt) (ε : ℝ) :
    hilbertCubeBox x ε =
      HilbertCubeInt.homeomorphPi ⁻¹' Set.univ.pi (hilbertCubeBoxCoord x ε) := by
  ext y
  simp [mem_hilbertCubeBox_iff, hilbertCubeBoxCoord]

/-- For every `x : PaperLib.Dynamics.HilbertCubeInt` and `ε ≥ 0`, the coordinate box
`PaperLib.Dynamics.hilbertCubeBox x ε` is a continuum (`TopologicalSpace.IsContinuum`). -/
theorem isContinuum_hilbertCubeBox (x : HilbertCubeInt) {ε : ℝ} (hε : 0 ≤ ε) :
    TopologicalSpace.IsContinuum (hilbertCubeBox x ε) := by
  have hpi_cont : TopologicalSpace.IsContinuum (Set.univ.pi (hilbertCubeBoxCoord x ε)) := by
    have hcoord_compact : ∀ i : ℤ, IsCompact (hilbertCubeBoxCoord x ε i) := fun i ↦ by
      rw [hilbertCubeBoxCoord_eq_Icc x hε i]
      exact isCompact_Icc
    have hcoord_conn : ∀ i : ℤ, IsConnected (hilbertCubeBoxCoord x ε i) := fun i ↦ by
      rw [hilbertCubeBoxCoord_eq_Icc x hε i]
      refine isConnected_Icc ?_
      change max 0 ((x.toFun i : ℝ) - ε) ≤ min 1 ((x.toFun i : ℝ) + ε)
      exact max_le (le_min zero_le_one (by linarith [(x.toFun i).2.1]))
        (le_min (by linarith [(x.toFun i).2.2]) (by linarith))
    refine ⟨⟨x.toFun, fun i _ ↦ by simp [hilbertCubeBoxCoord, hε]⟩,
      isCompact_univ_pi hcoord_compact, ?_⟩
    exact ⟨⟨x.toFun, fun i _ ↦ by simp [hilbertCubeBoxCoord, hε]⟩,
      isPreconnected_univ_pi fun i ↦ (hcoord_conn i).isPreconnected⟩
  have himg : HilbertCubeInt.homeomorphPi.symm '' (Set.univ.pi (hilbertCubeBoxCoord x ε)) =
      hilbertCubeBox x ε := by
    rw [hilbertCubeBox_eq_preimage_pi]
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨f, hf, hfy⟩ ↦ by simpa [← hfy] using hf,
      fun hy ↦ ⟨HilbertCubeInt.homeomorphPi y, hy, HilbertCubeInt.homeomorphPi.symm_apply_apply y⟩⟩
  rw [← himg]
  exact hpi_cont.image HilbertCubeInt.homeomorphPi.symm.continuous.continuousOn

/-- For every `x : PaperLib.Dynamics.HilbertCubeInt` and `ε > 0`, the coordinate box
`PaperLib.Dynamics.hilbertCubeBox x ε` is nontrivial. -/
theorem nontrivial_hilbertCubeBox (x : HilbertCubeInt) {ε : ℝ} (hε : 0 < ε) :
    (hilbertCubeBox x ε).Nontrivial := by
  have hx_mem : x ∈ hilbertCubeBox x ε := fun i ↦ by simp [hε.le]
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hb : ∃ b : unitInterval, b ≠ x.toFun 0 ∧ |(b : ℝ) - (x.toFun 0 : ℝ)| ≤ ε := by
    by_cases h0 : (x.toFun 0 : ℝ) ≤ 1 / 2
    · refine ⟨⟨(x.toFun 0 : ℝ) + δ, by linarith [(x.toFun 0).2.1], by linarith⟩, ?_, ?_⟩
      · intro h
        have hval : (x.toFun 0 : ℝ) + δ = (x.toFun 0 : ℝ) := congrArg Subtype.val h
        linarith
      · change |((x.toFun 0 : ℝ) + δ) - (x.toFun 0 : ℝ)| ≤ ε
        rw [add_sub_cancel_left, abs_of_pos hδ_pos]
        exact hδ_le_ε
    · refine ⟨⟨(x.toFun 0 : ℝ) - δ, by linarith, by linarith [(x.toFun 0).2.2]⟩, ?_, ?_⟩
      · intro h
        have hval : (x.toFun 0 : ℝ) - δ = (x.toFun 0 : ℝ) := congrArg Subtype.val h
        linarith
      · change |((x.toFun 0 : ℝ) - δ) - (x.toFun 0 : ℝ)| ≤ ε
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
        exact hδ_le_ε
  obtain ⟨b, hb_ne, hb_le⟩ := hb
  classical
  let y : HilbertCubeInt := ⟨Function.update x.toFun 0 b⟩
  refine ⟨x, hx_mem, y, fun i ↦ ?_, fun hxy ↦ hb_ne ?_⟩
  · by_cases hi : i = 0
    · subst hi
      simpa only [y, Function.update_self] using hb_le
    · simp only [y, Function.update_of_ne hi, sub_self, abs_zero, hε.le]
  · have h0 := congrArg (fun z : HilbertCubeInt ↦ z.toFun 0) hxy
    simpa only [y, Function.update_self] using h0.symm

/-- For every `x : PaperLib.Dynamics.HilbertCubeInt` and `ε ≥ 0`,
`PaperLib.Dynamics.hilbertCubeBox x ε` is contained in the intersection of the `ε`-local stable
and `ε`-local unstable sets of `x` under `PaperLib.Dynamics.hilbertCubeShift`. -/
theorem hilbertCubeBox_subset_localStable_inter_localUnstable (x : HilbertCubeInt) {ε : ℝ}
    (hε : 0 ≤ ε) :
    hilbertCubeBox x ε ⊆
      localStableSet hilbertCubeShift ε x ∩ localUnstableSet hilbertCubeShift ε x := by
  intro y hy
  have hall : ∀ m : ℤ, dist ((hilbertCubeShift ^ m) x) ((hilbertCubeShift ^ m) y) ≤ ε := fun m ↦ by
    rw [dist_hilbertCubeInt_eq]
    refine hilbertCubeDist_le_of_forall fun i ↦ ?_
    rw [hilbertCubeShift_zpow_apply, hilbertCubeShift_zpow_apply, abs_sub_comm]
    have hcoord : |(y.toFun (i + m) : ℝ) - (x.toFun (i + m) : ℝ)| / (2 : ℝ) ^ i.natAbs ≤
        ε / (2 : ℝ) ^ i.natAbs :=
      div_le_div_of_nonneg_right (hy (i + m)) (by positivity)
    exact hcoord.trans (div_le_self hε (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  exact ⟨fun n ↦ hall (n : ℤ), fun n ↦ hall (-(n : ℤ))⟩

/-- For every `x : PaperLib.Dynamics.HilbertCubeInt` and `ε > 0`, the local dynamical ball
$W^u_\varepsilon(x) \cap W^s_\varepsilon(x)$ of `PaperLib.Dynamics.hilbertCubeShift` is not totally
disconnected, witnessing that `PaperLib.Dynamics.hilbertCubeShift` fails continuum-wise
expansivity. -/
theorem not_isTotallyDisconnected_localUnstable_inter_localStable_hilbertCubeShift
    (x : HilbertCubeInt) {ε : ℝ} (hε : 0 < ε) :
    ¬ IsTotallyDisconnected
      (localUnstableSet hilbertCubeShift ε x ∩ localStableSet hilbertCubeShift ε x) := by
  intro htd
  have hsub : hilbertCubeBox x ε ⊆
      localUnstableSet hilbertCubeShift ε x ∩ localStableSet hilbertCubeShift ε x := by
    rw [Set.inter_comm]
    exact hilbertCubeBox_subset_localStable_inter_localUnstable x hε.le
  have hss : (hilbertCubeBox x ε).Subsingleton :=
    htd (hilbertCubeBox x ε) hsub (isContinuum_hilbertCubeBox x hε.le).isPreconnected
  obtain ⟨a, ha, b, hb, hab⟩ := nontrivial_hilbertCubeBox x hε
  exact hab (hss ha hb)

end SubcontinuumBox

end PaperLib.Dynamics
