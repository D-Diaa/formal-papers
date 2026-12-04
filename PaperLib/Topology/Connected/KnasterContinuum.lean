module

public import PaperLib.Topology.Connected.Continuum
public import PaperLib.Topology.Connected.Decomposability
public import PaperLib.Topology.Connected.Solenoid

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Knaster Quotients of Sequence Solenoids and Essential Maps

This module defines `TopologicalSpace.KnasterSequenceContinuum d` as the quotient of
`TopologicalSpace.SequenceSolenoid d` under the involution `x ↦ -x` (specializing to
`KnasterPadicContinuum p` and `KnasterAdelicContinuum`), proves its compact Hausdorff
second-countable continuum properties, classifies the 2-torsion points `solenoidTwoTorsion d`
(at most `2` points for every sequence `d`, exactly `{0}` when infinitely many `d n` are even, and
having a unique nonzero element for all-odd sequences), proves the 2-sheeted covering and homotopy
lifting properties away from the branch image `knasterBranchSet d`, proves empty interior for
bounded real-ray segments, constructs the folding inverse limit homeomorphism
`knasterEquivFoldingLimit`, and defines `TopologicalSpace.IsEssentialMap`.
-/

public section

open Real Set Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### 1. Knaster Quotient `KnasterSequenceContinuum d` -/

/-- The equivalence relation `x ≈ y ↔ x = y ∨ x = -y` on `SequenceSolenoid d`. -/
def knasterSetoid (d : ℕ → ℕ) : Setoid (SequenceSolenoid d) where
  r x y := x = y ∨ x = -y
  iseqv := ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.elim (fun h ↦ Or.inl h.symm)
      (fun h ↦ Or.inr (neg_eq_iff_eq_neg.mpr h).symm),
    fun hxy hyz ↦ by
      rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl <;> simp⟩

@[simp, grind =] theorem knasterSetoid_iff {d : ℕ → ℕ} {x y : SequenceSolenoid d} :
    knasterSetoid d x y ↔ x = y ∨ x = -y := Iff.rfl

/-- The Knaster quotient continuum `SequenceSolenoid d / (x ~ -x)`. -/
@[expose] def KnasterSequenceContinuum (d : ℕ → ℕ) : Type := Quotient (knasterSetoid d)

/-- The `p`-adic Knaster continuum `KnasterSequenceContinuum (fun _ ↦ p)`. -/
abbrev KnasterPadicContinuum (p : ℕ) : Type := KnasterSequenceContinuum (fun _ ↦ p)

/-- The adelic Knaster continuum `KnasterSequenceContinuum (fun n ↦ n + 2)`. -/
abbrev KnasterAdelicContinuum : Type := KnasterSequenceContinuum (fun n ↦ n + 2)

noncomputable instance (d : ℕ → ℕ) : TopologicalSpace (KnasterSequenceContinuum d) :=
  instTopologicalSpaceQuotient

instance (d : ℕ → ℕ) : Nonempty (KnasterSequenceContinuum d) :=
  ⟨Quotient.mk (knasterSetoid d) 0⟩

/-- Quotient projection `SequenceSolenoid d → KnasterSequenceContinuum d`. -/
def knasterQuot (d : ℕ → ℕ) : SequenceSolenoid d → KnasterSequenceContinuum d :=
  Quotient.mk (knasterSetoid d)

theorem knasterQuot_def (d : ℕ → ℕ) :
    knasterQuot d = Quotient.mk (knasterSetoid d) := by rfl

theorem surjective_knasterQuot (d : ℕ → ℕ) : Function.Surjective (knasterQuot d) :=
  Quotient.mk_surjective

theorem continuous_knasterQuot (d : ℕ → ℕ) : Continuous (knasterQuot d) :=
  continuous_quotient_mk'

/-- Bundled continuous quotient projection `C(SequenceSolenoid d, KnasterSequenceContinuum d)`. -/
def knasterQuotC (d : ℕ → ℕ) : C(SequenceSolenoid d, KnasterSequenceContinuum d) :=
  ⟨knasterQuot d, continuous_knasterQuot d⟩

@[simp, grind =] theorem knasterQuotC_apply (d : ℕ → ℕ) (x : SequenceSolenoid d) :
    knasterQuotC d x = knasterQuot d x := by rfl

@[simp, grind =] theorem knasterQuot_eq_iff {d : ℕ → ℕ} {x y : SequenceSolenoid d} :
    knasterQuot d x = knasterQuot d y ↔ x = y ∨ x = -y :=
  Quotient.eq (r := knasterSetoid d)

@[simp, grind =] theorem knasterQuot_neg (d : ℕ → ℕ) (x : SequenceSolenoid d) :
    knasterQuot d (-x) = knasterQuot d x :=
  knasterQuot_eq_iff.mpr (Or.inr rfl)

theorem isQuotientMap_knasterQuot (d : ℕ → ℕ) : IsQuotientMap (knasterQuot d) := by
  rw [knasterQuot_def]
  exact isQuotientMap_quotient_mk'

private lemma knasterQuot_preimage_image (d : ℕ → ℕ) (S : Set (SequenceSolenoid d)) :
    knasterQuot d ⁻¹' (knasterQuot d '' S) = S ∪ Neg.neg ⁻¹' S := by
  ext x
  simp only [mem_preimage, mem_image, mem_union, knasterQuot_eq_iff]
  constructor
  · rintro ⟨y, hy, rfl | rfl⟩
    · exact Or.inl hy
    · exact Or.inr (by simpa using hy)
  · rintro (hx | hx)
    · exact ⟨x, hx, Or.inl rfl⟩
    · exact ⟨-x, hx, Or.inr rfl⟩

theorem isOpenMap_knasterQuot (d : ℕ → ℕ) : IsOpenMap (knasterQuot d) := by
  intro U hU
  rw [← (isQuotientMap_knasterQuot d).isOpen_preimage, knasterQuot_preimage_image]
  exact hU.union (hU.preimage continuous_neg)

theorem isClosedMap_knasterQuot (d : ℕ → ℕ) : IsClosedMap (knasterQuot d) := by
  intro F hF
  rw [← (isQuotientMap_knasterQuot d).isClosed_preimage, knasterQuot_preimage_image]
  exact hF.union (hF.preimage continuous_neg)

instance (d : ℕ → ℕ) : CompactSpace (KnasterSequenceContinuum d) :=
  ⟨(surjective_knasterQuot d).range_eq ▸ isCompact_range (continuous_knasterQuot d)⟩

instance (d : ℕ → ℕ) : T2Space (KnasterSequenceContinuum d) := by
  rw [t2Space_iff_disjoint_nhds]
  intro a b hab
  obtain ⟨x, rfl⟩ := surjective_knasterQuot d a
  obtain ⟨y, rfl⟩ := surjective_knasterQuot d b
  have hxy : x ≠ y := fun h ↦ hab (by rw [h])
  have hxny : x ≠ -y := fun h ↦ hab (knasterQuot_eq_iff.mpr (Or.inr h))
  have hmxy : -x ≠ y := fun h ↦ hab (knasterQuot_eq_iff.mpr (Or.inr (neg_eq_iff_eq_neg.mp h)))
  have hmxny : -x ≠ -y := fun h ↦ hxy (neg_inj.mp h)
  obtain ⟨U₁, V₁, hU₁, hV₁, hxU₁, hyV₁, hUV₁⟩ := t2_separation hxy
  obtain ⟨U₂, V₂, hU₂, hV₂, hxU₂, hnyV₂, hUV₂⟩ := t2_separation hxny
  obtain ⟨U₃, V₃, hU₃, hV₃, hmxU₃, hyV₃, hUV₃⟩ := t2_separation hmxy
  obtain ⟨U₄, V₄, hU₄, hV₄, hmxU₄, hnyV₄, hUV₄⟩ := t2_separation hmxny
  let U : Set (SequenceSolenoid d) :=
    (U₁ ∩ U₂) ∩ (Neg.neg ⁻¹' (U₃ ∩ U₄))
  let V : Set (SequenceSolenoid d) :=
    (V₁ ∩ V₃) ∩ (Neg.neg ⁻¹' (V₂ ∩ V₄))
  have hUo : IsOpen U := (hU₁.inter hU₂).inter ((hU₃.inter hU₄).preimage continuous_neg)
  have hVo : IsOpen V := (hV₁.inter hV₃).inter ((hV₂.inter hV₄).preimage continuous_neg)
  have hxU : x ∈ U := ⟨⟨hxU₁, hxU₂⟩, ⟨hmxU₃, hmxU₄⟩⟩
  have hyV : y ∈ V := ⟨⟨hyV₁, hyV₃⟩, ⟨hnyV₂, hnyV₄⟩⟩
  have hdisj_img : Disjoint (knasterQuot d '' U) (knasterQuot d '' V) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
    rw [knasterQuot_eq_iff] at huv
    rcases huv with rfl | rfl
    · exact hUV₁.le_bot ⟨hu.1.1, hv.1.1⟩
    · exact hUV₂.le_bot ⟨hu.1.2, by simpa using hv.2.1⟩
  exact Filter.disjoint_of_disjoint_of_mem hdisj_img
    ((isOpenMap_knasterQuot d U hUo).mem_nhds (mem_image_of_mem _ hxU))
    ((isOpenMap_knasterQuot d V hVo).mem_nhds (mem_image_of_mem _ hyV))

instance (d : ℕ → ℕ) : SecondCountableTopology (KnasterSequenceContinuum d) :=
  secondCountableTopology_of_isClosedMap_surjective (continuous_knasterQuot d)
    (isClosedMap_knasterQuot d) (surjective_knasterQuot d) fun _z ↦
      (isClosed_singleton.preimage (continuous_knasterQuot d)).isCompact

theorem connectedSpace_knasterSequenceContinuum {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n) :
    ConnectedSpace (KnasterSequenceContinuum d) :=
  let _ : ConnectedSpace (SequenceSolenoid d) := connectedSpace_sequenceSolenoid hd
  (surjective_knasterQuot d).connectedSpace (continuous_knasterQuot d)

theorem nontrivial_knasterSequenceContinuum {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n) :
    Nontrivial (KnasterSequenceContinuum d) := by
  refine ⟨⟨knasterQuot d 0, knasterQuot d (realLift d hd (1 / 4)), fun h ↦ ?_⟩⟩
  rw [knasterQuot_eq_iff] at h
  have h0 : ((1 / 4 : ℝ) : UnitAddCircle) = 0 ∨ ((-1 / 4 : ℝ) : UnitAddCircle) = 0 := by
    rcases h with h | h
    · exact Or.inl (by simpa using congrArg (fun x : SequenceSolenoid d ↦ x.1 0) h.symm)
    · have h1 := congrArg (fun x : SequenceSolenoid d ↦ x.1 0) h
      simp only [SequenceSolenoid.toFun_zero, SequenceSolenoid.toFun_neg, realLift_apply_toFun,
        Finset.range_zero, Finset.prod_empty, div_one, ← QuotientAddGroup.mk_neg] at h1
      exact Or.inr (by convert h1.symm using 2; ring)
  rcases h0 with h1 | h1 <;> rw [AddCircle.coe_eq_zero_iff] at h1 <;> obtain ⟨k, hk⟩ := h1 <;>
    rw [zsmul_eq_mul, mul_one] at hk
  · have : (4 : ℤ) * k = 1 := by exact_mod_cast (by linarith : (4 : ℝ) * k = 1)
    omega
  · have : (4 : ℤ) * k = -1 := by exact_mod_cast (by linarith : (4 : ℝ) * k = -1)
    omega

instance (p : ℕ) [NeZero p] : ConnectedSpace (KnasterPadicContinuum p) :=
  connectedSpace_knasterSequenceContinuum fun _ ↦ Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)

instance (p : ℕ) [NeZero p] : Nontrivial (KnasterPadicContinuum p) :=
  nontrivial_knasterSequenceContinuum fun _ ↦ Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)

instance : ConnectedSpace KnasterAdelicContinuum :=
  connectedSpace_knasterSequenceContinuum fun n ↦ by omega

instance : Nontrivial KnasterAdelicContinuum :=
  nontrivial_knasterSequenceContinuum fun n ↦ by omega

theorem isContinuum_knasterSequenceContinuum {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n) :
    IsContinuum (univ : Set (KnasterSequenceContinuum d)) :=
  let _ : ConnectedSpace (KnasterSequenceContinuum d) := connectedSpace_knasterSequenceContinuum hd
  isContinuum_univ

/-! ### 2. Two-Torsion Points and Local Covering Away from Branch Points -/

/-- The 2-torsion subset `{x : SequenceSolenoid d | x = -x}` fixed by the involution. -/
def solenoidTwoTorsion (d : ℕ → ℕ) : Set (SequenceSolenoid d) := {x | x = -x}

@[simp, grind =] theorem mem_solenoidTwoTorsion_iff {d : ℕ → ℕ} {x : SequenceSolenoid d} :
    x ∈ solenoidTwoTorsion d ↔ x = -x := Iff.rfl

private lemma eq_up_to_zero_of_eq_top {d : ℕ → ℕ} {x : SequenceSolenoid d} (N : ℕ)
    (hN : x.1 N = 0) : ∀ n ≤ N, x.1 n = 0 := by
  suffices ∀ m n, n + m = N → x.1 n = 0 from fun n hn ↦ this (N - n) n (Nat.add_sub_of_le hn)
  intro m; induction m with
  | zero => rintro n rfl; exact hN
  | succ m ih => intro n hnm; rw [x.map_succ n, ih (n + 1) (by omega), smul_zero]

private lemma eq_half_of_two_smul_eq_zero_ne {u : UnitAddCircle} (hu2 : 2 • u = 0) (hu0 : u ≠ 0) :
    u = ((1 / 2 : ℝ) : UnitAddCircle) := by
  induction u using QuotientAddGroup.induction_on with | H r =>
  have hr : ((2 * r : ℝ) : UnitAddCircle) = 0 := by
    rw [show 2 * r = r + r by ring, QuotientAddGroup.mk_add, ← two_nsmul]; exact hu2
  rw [AddCircle.coe_eq_zero_iff] at hr
  obtain ⟨k, hk⟩ := hr; rw [zsmul_eq_mul, mul_one] at hk
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exfalso; apply hu0
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨m, by rw [zsmul_eq_mul, mul_one]; push_cast at hk; linarith⟩
  · have hsub : r - 1 / 2 = (m : ℝ) := by push_cast at hk; linarith
    rw [show r = 1 / 2 + (m : ℝ) by linarith, QuotientAddGroup.mk_add]
    have hm0 : ((m : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).mpr ⟨m, by simp⟩
    rw [hm0, add_zero]

private lemma solenoidTwoTorsion_subsingleton_ne_zero {d : ℕ → ℕ} :
    (solenoidTwoTorsion d \ {0}).Subsingleton := by
  rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩
  have htail : ∀ {z : SequenceSolenoid d}, z ∈ solenoidTwoTorsion d → z ≠ 0 →
      ∃ n₀, ∀ n ≥ n₀, z.1 n = ((1 / 2 : ℝ) : UnitAddCircle) := by
    intro z hz hz0
    have hex : ∃ n₀, z.1 n₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hz0 (SequenceSolenoid.ext (funext hall))
    obtain ⟨n₀, hn₀⟩ := hex
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hz2 : 2 • z.1 n = 0 := by
      rw [two_nsmul, add_eq_zero_iff_eq_neg]
      exact congrArg (fun w : SequenceSolenoid d ↦ w.1 n) hz
    have hzn0 : z.1 n ≠ 0 := fun h0 ↦ hn₀ (eq_up_to_zero_of_eq_top n h0 n₀ hn)
    exact eq_half_of_two_smul_eq_zero_ne hz2 hzn0
  obtain ⟨kx, hkx⟩ := htail hx hx0
  obtain ⟨ky, hky⟩ := htail hy hy0
  let N := max kx ky
  have hxyN : x.1 N = y.1 N := (hkx N (le_max_left _ _)).trans (hky N (le_max_right _ _)).symm
  ext n
  rcases le_total n N with hnN | hNn
  · suffices ∀ m k, k + m = N → x.1 k = y.1 k from this (N - n) n (Nat.add_sub_of_le hnN)
    intro m; induction m with
    | zero => rintro k rfl; exact hxyN
    | succ m ih => intro k hkm; rw [x.map_succ k, y.map_succ k, ih (k + 1) (by omega)]
  · exact (hkx n (le_trans (le_max_left kx ky) hNn)).trans
      (hky n (le_trans (le_max_right kx ky) hNn)).symm

/-- For every `d : ℕ → ℕ`, `solenoidTwoTorsion d` has at most `2` elements and is finite. -/
theorem finite_solenoidTwoTorsion (d : ℕ → ℕ) : (solenoidTwoTorsion d).Finite := by
  by_cases h : (solenoidTwoTorsion d \ {0}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := h
    have hsub : solenoidTwoTorsion d ⊆ {0, x₀} := fun x hx ↦ by
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr (solenoidTwoTorsion_subsingleton_ne_zero ⟨hx, hx0⟩ hx₀)
    exact (Set.toFinite ({0, x₀} : Set (SequenceSolenoid d))).subset hsub
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact (Set.finite_singleton 0).subset h

/-- If `d n` is even infinitely often (e.g. `p = 2` or `d n = n + 2`), then `0` is the unique
2-torsion point in `SequenceSolenoid d`. -/
theorem solenoidTwoTorsion_eq_singleton_zero_of_even {d : ℕ → ℕ}
    (heven : ∀ N : ℕ, ∃ n ≥ N, Even (d n)) : solenoidTwoTorsion d = {0} := by
  ext x; refine ⟨fun hx ↦ ?_, fun h ↦ by rw [mem_singleton_iff.mp h]; simp⟩
  ext k; obtain ⟨n, hnk, m, hm⟩ := heven k
  have hx2 : 2 • x.1 (n + 1) = 0 := by
    rw [two_nsmul, add_eq_zero_iff_eq_neg]
    exact congrArg (fun w : SequenceSolenoid d ↦ w.1 (n + 1)) hx
  have hxn0 : x.1 n = 0 := by
    rw [x.map_succ n, hm, ← two_mul, mul_smul, smul_comm, hx2, smul_zero]
  exact eq_up_to_zero_of_eq_top n hxn0 k hnk

/-- If every `d n` is odd (e.g. `PadicSolenoid p` with odd `p`), then the constant sequence
`(1/2, 1/2, ...)` is a nonzero element of `solenoidTwoTorsion d`. -/
theorem exists_ne_zero_mem_solenoidTwoTorsion_of_odd {d : ℕ → ℕ}
    (hodd : ∀ n : ℕ, Odd (d n)) :
    ∃ x : SequenceSolenoid d, x ≠ 0 ∧ x ∈ solenoidTwoTorsion d := by
  let half : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
  have h2 : 2 • half = 0 := by
    dsimp only [half]; rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]; norm_num
  have hne0 : half ≠ 0 := fun h0 ↦ by
    rw [AddCircle.coe_eq_zero_iff] at h0; obtain ⟨k, hk⟩ := h0; rw [zsmul_eq_mul, mul_one] at hk
    have : (2 : ℤ) * k = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * k = 1)
    omega
  have hsucc : ∀ n, half = d n • half := fun n ↦ by
    obtain ⟨m, hm⟩ := hodd n
    rw [hm, add_nsmul, one_nsmul, mul_comm 2 m, mul_smul, h2, smul_zero, zero_add]
  refine ⟨⟨fun _ ↦ half, hsucc⟩, fun h0 ↦ hne0 (congrArg (fun w : SequenceSolenoid d ↦ w.1 0) h0),
    ?_⟩
  rw [mem_solenoidTwoTorsion_iff]; ext n
  change half = -half
  rw [← add_eq_zero_iff_eq_neg, ← two_nsmul]
  exact h2

/-- Branch locus `knasterQuot d '' solenoidTwoTorsion d` where `knasterQuot d` fails to be
2-to-1. -/
def knasterBranchSet (d : ℕ → ℕ) : Set (KnasterSequenceContinuum d) :=
  knasterQuot d '' solenoidTwoTorsion d

@[simp, grind =] theorem mem_knasterBranchSet_iff {d : ℕ → ℕ}
    {z : KnasterSequenceContinuum d} :
    z ∈ knasterBranchSet d ↔ ∃ x ∈ solenoidTwoTorsion d, knasterQuot d x = z := Iff.rfl

theorem finite_knasterBranchSet (d : ℕ → ℕ) : (knasterBranchSet d).Finite :=
  (finite_solenoidTwoTorsion d).image _

theorem isClosed_knasterBranchSet (d : ℕ → ℕ) : IsClosed (knasterBranchSet d) :=
  (finite_knasterBranchSet d).isClosed

theorem knasterQuot_preimage_singleton (d : ℕ → ℕ) (x : SequenceSolenoid d) :
    knasterQuot d ⁻¹' {knasterQuot d x} = {x, -x} := by
  ext y; simp [knasterQuot_eq_iff]

private lemma circle_dist_eq' (u v : Circle) : dist u v = ‖(u : ℂ) - (v : ℂ)‖ :=
  (Subtype.dist_eq u v).trans (Complex.dist_eq _ _)

private lemma circle_dist_inv_inv (u v : Circle) : dist u⁻¹ v⁻¹ = dist u v := by
  rw [circle_dist_eq', circle_dist_eq']
  have h : ((u⁻¹ : Circle) : ℂ) - ((v⁻¹ : Circle) : ℂ) =
      ((v : ℂ) - (u : ℂ)) * (u : ℂ)⁻¹ * (v : ℂ)⁻¹ := by
    rw [Circle.coe_inv, Circle.coe_inv]
    field_simp [Circle.coe_ne_zero u, Circle.coe_ne_zero v]
  rw [h, norm_mul, norm_mul, norm_inv, norm_inv, Circle.norm_coe, Circle.norm_coe,
    inv_one, mul_one, mul_one, norm_sub_rev]

private lemma sequenceSolenoid_dist_neg_neg {d : ℕ → ℕ} (x y : SequenceSolenoid d) :
    dist (-x) (-y) = dist x y := by
  rw [sequenceSolenoid_dist_eq, sequenceSolenoid_dist_eq]
  simp [circleProj_apply, AddCircle.toCircle_neg, circle_dist_inv_inv, dist_neg_neg]

private lemma circle_dist_mul_left (u v w : Circle) : dist (u * v) (u * w) = dist v w := by
  rw [circle_dist_eq', circle_dist_eq']
  rw [Circle.coe_mul, Circle.coe_mul, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

private lemma sequenceSolenoid_dist_add_left {d : ℕ → ℕ} (x y z : SequenceSolenoid d) :
    dist (x + y) (x + z) = dist y z := by
  rw [sequenceSolenoid_dist_eq, sequenceSolenoid_dist_eq]
  simp [circleProj_apply, AddCircle.toCircle_add, circle_dist_mul_left, dist_add_left]

private lemma knasterQuot_local_section {d : ℕ → ℕ} {x₀ : SequenceSolenoid d}
    (hx₀ : x₀ ∉ solenoidTwoTorsion d) :
    ∃ r > 0, Disjoint (Metric.ball x₀ r) (Metric.ball (-x₀) r) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
        knasterQuot d x = knasterQuot d y → x = y) := by
  have hne : x₀ ≠ -x₀ := fun h ↦ hx₀ h
  let r := dist x₀ (-x₀) / 3
  have hr : 0 < r := div_pos (dist_pos.mpr hne) (by norm_num)
  have hpos : 0 < dist x₀ (-x₀) := dist_pos.mpr hne
  refine ⟨r, hr, ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [Set.disjoint_left]; intro z hz1 hz2
    have htri := dist_triangle x₀ z (-x₀)
    have h1m : dist x₀ z < dist x₀ (-x₀) / 3 := by rw [dist_comm]; exact Metric.mem_ball.mp hz1
    have h2m : dist z (-x₀) < dist x₀ (-x₀) / 3 := Metric.mem_ball.mp hz2
    linarith
  · rw [knasterQuot_eq_iff] at hxy
    rcases hxy with rfl | rfl
    · rfl
    · exfalso
      have h1 : dist (-y) (-x₀) < r :=
        (sequenceSolenoid_dist_neg_neg y x₀).trans_lt (Metric.mem_ball.mp hy)
      have h2 : dist x₀ (-y) < r := by rw [dist_comm]; exact Metric.mem_ball.mp hx
      have htri := dist_triangle x₀ (-y) (-x₀)
      dsimp only [r] at h1 h2
      linarith

private lemma knasterQuot_open_ball_homeo_of_inj {d : ℕ → ℕ} {x₀ : SequenceSolenoid d} {r : ℝ}
    (hinj : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      knasterQuot d x = knasterQuot d y → x = y) :
    ∃ e : Metric.ball x₀ r ≃ₜ (knasterQuot d '' Metric.ball x₀ r),
      ∀ x : Metric.ball x₀ r, (e x : KnasterSequenceContinuum d) = knasterQuot d x.1 := by
  let f : Metric.ball x₀ r → (knasterQuot d '' Metric.ball x₀ r) :=
    fun x ↦ ⟨knasterQuot d x.1, mem_image_of_mem _ x.2⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun x y h ↦ Subtype.ext (hinj x.1 x.2 y.1 y.2 (congrArg Subtype.val h)),
      by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
  let eqv := Equiv.ofBijective f hf_bij
  have hf_cont : Continuous f :=
    ((continuous_knasterQuot d).comp continuous_subtype_val).subtype_mk _
  have hinv_cont : Continuous eqv.symm := by
    rw [continuous_def]
    intro W hW
    rw [isOpen_induced_iff] at hW
    obtain ⟨W₀, hW₀o, hW₀⟩ := hW
    let W₁ : Set (SequenceSolenoid d) := W₀ ∩ Metric.ball x₀ r
    have hW₁o : IsOpen W₁ := hW₀o.inter Metric.isOpen_ball
    have hpre : eqv.symm ⁻¹' W = Subtype.val ⁻¹' (knasterQuot d '' W₁) := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨w, rfl⟩ := eqv.surjective z
        rw [mem_preimage, Equiv.symm_apply_apply] at hz
        have hw0 : w.1 ∈ W₀ := by rw [← hW₀] at hz; exact hz
        exact ⟨w.1, ⟨hw0, w.2⟩, rfl⟩
      · rcases hz with ⟨x, ⟨hx0, hxb⟩, hxz⟩
        have hzeq : z = eqv ⟨x, hxb⟩ := Subtype.ext hxz.symm
        rw [mem_preimage, hzeq, Equiv.symm_apply_apply, ← hW₀]
        exact hx0
    rw [hpre]
    exact (isOpenMap_knasterQuot d W₁ hW₁o).preimage continuous_subtype_val
  exact ⟨{ toEquiv := eqv, continuous_toFun := hf_cont, continuous_invFun := hinv_cont },
    fun _ ↦ rfl⟩

private lemma knasterQuot_preimage_image_ball {d : ℕ → ℕ} {x₀ : SequenceSolenoid d} (r : ℝ) :
    knasterQuot d ⁻¹' (knasterQuot d '' Metric.ball x₀ r) =
      Metric.ball x₀ r ∪ Metric.ball (-x₀) r := by
  rw [knasterQuot_preimage_image]; congr 1; ext y
  have hdist : dist (-y) x₀ = dist y (-x₀) := by
    simpa using sequenceSolenoid_dist_neg_neg y (-x₀)
  simp [Metric.mem_ball, hdist]

private lemma knasterQuot_path_lift_unique {d : ℕ → ℕ} {γ : C(I, KnasterSequenceContinuum d)}
    (hγ : ∀ t, γ t ∉ knasterBranchSet d) (x₀ : SequenceSolenoid d) (_hx₀ : knasterQuot d x₀ = γ 0)
    {α₁ α₂ : C(I, SequenceSolenoid d)} (h1₀ : α₁ 0 = x₀) (h2₀ : α₂ 0 = x₀)
    (h1q : ∀ t, knasterQuot d (α₁ t) = γ t) (h2q : ∀ t, knasterQuot d (α₂ t) = γ t) :
    α₁ = α₂ := by
  let S : Set I := {t | α₁ t = α₂ t}
  have hS_closed : IsClosed S := isClosed_eq α₁.continuous α₂.continuous
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hx_not : α₁ t ∉ solenoidTwoTorsion d := fun hm ↦
      hγ t ⟨α₁ t, hm, h1q t⟩
    obtain ⟨r, hr, _, hinj⟩ := knasterQuot_local_section hx_not
    have hnb1 : α₁ ⁻¹' Metric.ball (α₁ t) r ∈ 𝓝 t :=
      (Metric.isOpen_ball.preimage α₁.continuous).mem_nhds (Metric.mem_ball_self hr)
    have hnb2 : α₂ ⁻¹' Metric.ball (α₁ t) r ∈ 𝓝 t :=
      (Metric.isOpen_ball.preimage α₂.continuous).mem_nhds (by
        change dist (α₂ t) (α₁ t) < r; rw [← mem_ofPred_eq.mp ht, dist_self]; exact hr)
    refine Filter.mem_of_superset (Filter.inter_mem hnb1 hnb2) fun s hs ↦ ?_
    exact hinj (α₁ s) hs.1 (α₂ s) hs.2 ((h1q s).trans (h2q s).symm)
  have hS_univ : S = univ := (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left
    (Set.nonempty_iff_ne_empty.mp ⟨0, h1₀.trans h2₀.symm⟩)
  ext1 t; exact show t ∈ S by rw [hS_univ]; exact mem_univ t

private lemma knasterQuot_path_lift_exists {d : ℕ → ℕ} {γ : C(I, KnasterSequenceContinuum d)}
    (hγ : ∀ t, γ t ∉ knasterBranchSet d) (x₀ : SequenceSolenoid d) (hx₀ : knasterQuot d x₀ = γ 0) :
    ∃ α : C(I, SequenceSolenoid d), α 0 = x₀ ∧ ∀ t, knasterQuot d (α t) = γ t := by
  classical
  let A : Set ℝ := {s | ∃ (hs : s ∈ I) (α : C(I, SequenceSolenoid d)),
    α 0 = x₀ ∧ ∀ t : I, (t : ℝ) ≤ s → knasterQuot d (α t) = γ t}
  have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, ContinuousMap.const I x₀, rfl, fun t ht ↦ by
    have : t = 0 := Subtype.ext (le_antisymm ht t.2.1); subst this; exact hx₀⟩
  have hAbdd : BddAbove A := ⟨1, by rintro s ⟨hs, -⟩; exact hs.2⟩
  let b : ℝ := sSup A
  have hb0 : 0 ≤ b := le_csSup hAbdd hA0
  have hb1 : b ≤ 1 := csSup_le ⟨0, hA0⟩ (by rintro s ⟨hs, -⟩; exact hs.2)
  let bI : I := ⟨b, hb0, hb1⟩
  obtain ⟨y, hy⟩ := surjective_knasterQuot d (γ bI)
  have hy_not : y ∉ solenoidTwoTorsion d := fun hm ↦ hγ bI ⟨y, hm, hy⟩
  obtain ⟨r, hr, _, hinj⟩ := knasterQuot_local_section hy_not
  let V : Set (KnasterSequenceContinuum d) := knasterQuot d '' Metric.ball y r
  have hVo : IsOpen V := isOpenMap_knasterQuot d _ Metric.isOpen_ball
  have hbI_mem : bI ∈ γ ⁻¹' V := ⟨y, Metric.mem_ball_self hr, hy⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp (hVo.preimage γ.continuous) bI hbI_mem
  have hextend : ∀ (aI : I) (α₀ : C(I, SequenceSolenoid d)),
      α₀ 0 = x₀ → (∀ t : I, t ≤ aI → knasterQuot d (α₀ t) = γ t) →
      (aI : ℝ) ≤ b → b - δ < (aI : ℝ) →
      ∀ b' : ℝ, b' ∈ I → (aI : ℝ) ≤ b' → b' < b + δ →
      ∃ α : C(I, SequenceSolenoid d), α 0 = x₀ ∧
        ∀ t : I, (t : ℝ) ≤ b' → knasterQuot d (α t) = γ t := by
    intro aI α₀ hα0 hαq ha_le hb_lt b' hb'I hab' hbb'
    have hγaI : γ aI ∈ V := hδsub (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩)
    have hqa : knasterQuot d (α₀ aI) ∈ V := by rw [hαq aI le_rfl]; exact hγaI
    have hmem_ball : α₀ aI ∈ Metric.ball y r ∪ Metric.ball (-y) r := by
      rw [← knasterQuot_preimage_image_ball]; exact hqa
    let y' : SequenceSolenoid d := if α₀ aI ∈ Metric.ball y r then y else -y
    have haI_mem' : α₀ aI ∈ Metric.ball y' r := by
      dsimp only [y']; split_ifs with h
      · exact h
      · exact hmem_ball.resolve_left h
    have hinj' : ∀ u ∈ Metric.ball y' r, ∀ v ∈ Metric.ball y' r,
        knasterQuot d u = knasterQuot d v → u = v := by
      dsimp only [y']; split_ifs
      · exact hinj
      · intro u hu v hv huv
        have hu' : -u ∈ Metric.ball y r := by
          rw [Metric.mem_ball] at hu ⊢
          rw [← neg_neg y, sequenceSolenoid_dist_neg_neg]; exact hu
        have hv' : -v ∈ Metric.ball y r := by
          rw [Metric.mem_ball] at hv ⊢
          rw [← neg_neg y, sequenceSolenoid_dist_neg_neg]; exact hv
        have huv' : knasterQuot d (-u) = knasterQuot d (-v) := by simpa [knasterQuot_neg] using huv
        exact neg_inj.mp (hinj (-u) hu' (-v) hv' huv')
    have hV_eq : knasterQuot d '' Metric.ball y' r = V := by
      dsimp only [y']; split_ifs
      · rfl
      · ext z; simp only [V, mem_image, Metric.mem_ball]
        constructor
        · rintro ⟨w, hw, rfl⟩; refine ⟨-w, ?_, knasterQuot_neg d w⟩
          rw [← neg_neg y, sequenceSolenoid_dist_neg_neg]; exact hw
        · rintro ⟨w, hw, rfl⟩; refine ⟨-w, ?_, knasterQuot_neg d w⟩
          rw [sequenceSolenoid_dist_neg_neg]; exact hw
    obtain ⟨e', he'⟩ := knasterQuot_open_ball_homeo_of_inj hinj'
    let e : Metric.ball y' r ≃ₜ V := e'.trans (Homeomorph.setCongr hV_eq)
    have he : ∀ u : Metric.ball y' r, (e u : KnasterSequenceContinuum d) = knasterQuot d u.1 := he'
    let clamp : I → I := fun t ↦
      ⟨min (max (t : ℝ) aI) b', le_min (le_trans aI.2.1 (le_max_right _ _)) hb'I.1,
        (min_le_right _ _).trans hb'I.2⟩
    have hclamp_cont : Continuous clamp :=
      Continuous.subtype_mk ((continuous_subtype_val.max continuous_const).min continuous_const) _
    have hclamp_V : ∀ t : I, γ (clamp t) ∈ V := fun t ↦ hδsub (by
      have hge : (aI : ℝ) ≤ (clamp t : ℝ) := le_min (le_max_right _ _) hab'
      have hle : (clamp t : ℝ) ≤ b' := min_le_right _ _
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩)
    let γV : C(I, V) := ⟨fun t ↦ ⟨γ (clamp t), hclamp_V t⟩,
      (γ.continuous.comp hclamp_cont).subtype_mk _⟩
    let β : C(I, SequenceSolenoid d) :=
      ⟨fun t ↦ (e.symm (γV t)).1,
        continuous_subtype_val.comp (e.symm.continuous.comp γV.continuous)⟩
    have hclamp_aI : clamp aI = aI := by
      ext1; change min (max (aI : ℝ) aI) b' = aI
      rw [max_self, min_eq_left hab']
    have hβaI : β aI = α₀ aI := by
      refine hinj' (β aI) (e.symm (γV aI)).2 (α₀ aI) haI_mem' ?_
      have h1 : knasterQuot d (β aI) = (e (e.symm (γV aI)) : KnasterSequenceContinuum d) :=
        (he (e.symm (γV aI))).symm
      rw [h1, e.apply_symm_apply]
      change γ (clamp aI) = knasterQuot d (α₀ aI)
      rw [hclamp_aI, hαq aI le_rfl]
    let αfun : I → SequenceSolenoid d := fun t ↦ if (t : ℝ) ≤ (aI : ℝ) then α₀ t else β t
    have hα_cont : Continuous αfun := by
      rw [continuous_iff_isClosed]
      intro F hF
      have hpre : αfun ⁻¹' F =
          ({t : I | (t : ℝ) ≤ (aI : ℝ)} ∩ α₀ ⁻¹' F) ∪
            ({t : I | (aI : ℝ) ≤ (t : ℝ)} ∩ β ⁻¹' F) := by
        ext t
        simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, αfun]
        constructor
        · intro ht
          by_cases hta : (t : ℝ) ≤ aI
          · simp only [hta, ↓reduceIte] at ht; exact Or.inl ⟨hta, ht⟩
          · simp only [hta, ↓reduceIte] at ht; exact Or.inr ⟨(lt_of_not_ge hta).le, ht⟩
        · rintro (⟨hta, ht⟩ | ⟨hat, ht⟩)
          · simp only [hta, ↓reduceIte]; exact ht
          · by_cases hta : (t : ℝ) ≤ aI
            · have hteq : t = aI := Subtype.ext (le_antisymm hta hat)
              simp only [hta, ↓reduceIte]; rw [hteq, ← hβaI]; rwa [hteq] at ht
            · simp only [hta, ↓reduceIte]; exact ht
      rw [hpre]
      exact ((isClosed_le continuous_subtype_val continuous_const).inter
          (hF.preimage α₀.continuous)).union
        ((isClosed_le continuous_const continuous_subtype_val).inter (hF.preimage β.continuous))
    refine ⟨⟨αfun, hα_cont⟩, ?_, fun t ht ↦ ?_⟩
    · change (if ((0 : I) : ℝ) ≤ aI then α₀ 0 else β 0) = x₀
      have haI0 : ((0 : I) : ℝ) ≤ aI := by simpa using aI.2.1
      simp only [haI0, ↓reduceIte, hα0]
    · by_cases hta : (t : ℝ) ≤ aI
      · change knasterQuot d (if (t : ℝ) ≤ aI then α₀ t else β t) = γ t
        simp only [hta, ↓reduceIte]; exact hαq t hta
      · change knasterQuot d (if (t : ℝ) ≤ aI then α₀ t else β t) = γ t
        simp only [hta, ↓reduceIte]
        have hclamp_t : clamp t = t := by
          ext1; change min (max (t : ℝ) aI) b' = t
          rw [max_eq_left (lt_of_not_ge hta).le, min_eq_left ht]
        have h1 : knasterQuot d (β t) = (e (e.symm (γV t)) : KnasterSequenceContinuum d) :=
          (he (e.symm (γV t))).symm
        rw [h1, e.apply_symm_apply]
        change γ (clamp t) = γ t
        rw [hclamp_t]
  obtain ⟨a, haA, hba⟩ := exists_lt_of_lt_csSup ⟨0, hA0⟩ (by linarith : b - δ < b)
  have ha_le : a ≤ b := le_csSup hAbdd haA
  obtain ⟨haI, α₀, hα0, hαq⟩ := haA
  by_cases hb_eq : b = 1
  · obtain ⟨α, hα₀', hαq'⟩ := hextend ⟨a, haI⟩ α₀ hα0 hαq ha_le hba 1
      (right_mem_Icc.mpr zero_le_one) (by simpa [hb_eq] using ha_le) (by linarith)
    exact ⟨α, hα₀', fun t ↦ hαq' t t.2.2⟩
  · have hb_lt1 : b < 1 := lt_of_le_of_ne hb1 hb_eq
    let b' : ℝ := min 1 (b + δ / 2)
    have hb'I : b' ∈ I := ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
    have hb_lt_b' : b < b' := lt_min hb_lt1 (by linarith)
    obtain ⟨α, hα₀', hαq'⟩ := hextend ⟨a, haI⟩ α₀ hα0 hαq ha_le hba b' hb'I
      (ha_le.trans hb_lt_b'.le) (by linarith [min_le_right (1 : ℝ) (b + δ / 2)])
    have hb'A : b' ∈ A := ⟨hb'I, α, hα₀', hαq'⟩
    linarith [le_csSup hAbdd hb'A]

/-- Unique homotopy lifting for `knasterQuot d` away from the finite branch set
`knasterBranchSet d`, for any topological space `Z`. -/
theorem homotopy_lift_knasterQuot {Z : Type*} [TopologicalSpace Z] {d : ℕ → ℕ}
    (f₀ : C(Z, SequenceSolenoid d)) (H : C(I × Z, KnasterSequenceContinuum d))
    (hH0 : ∀ z, H (0, z) = knasterQuot d (f₀ z))
    (hH_avoid : ∀ t z, H (t, z) ∉ knasterBranchSet d) :
    ∃! Hlift : C(I × Z, SequenceSolenoid d),
      (∀ z, Hlift (0, z) = f₀ z) ∧ (∀ t z, knasterQuot d (Hlift (t, z)) = H (t, z)) := by
  have hex : ∀ z : Z, ∃ α : C(I, SequenceSolenoid d),
      α 0 = f₀ z ∧ ∀ t, knasterQuot d (α t) = H (t, z) := fun z ↦
    knasterQuot_path_lift_exists
      (γ := ⟨fun t ↦ H (t, z), H.continuous.comp (.prodMk continuous_id continuous_const)⟩)
      (fun t ↦ hH_avoid t z) (f₀ z) (hH0 z).symm
  choose θ hθ0 hθq using hex
  have hθ_cont : Continuous (fun p : I × Z ↦ θ p.2 p.1) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, z₀⟩
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hpos_dist : ∀ t : I, 0 < dist (θ z₀ t) (-(θ z₀ t)) := fun t ↦ dist_pos.mpr fun h ↦
      hH_avoid t z₀ ⟨θ z₀ t, h, hθq z₀ t⟩
    obtain ⟨t_min, _, ht_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      ((θ z₀).continuous.dist (θ z₀).continuous.neg).continuousOn
    let δ₀ : ℝ := dist (θ z₀ t_min) (-(θ z₀ t_min))
    have hδ₀ : 0 < δ₀ := hpos_dist t_min
    let r : ℝ := min ε (δ₀ / 2)
    have hr : 0 < r := lt_min hε (half_pos hδ₀)
    have hcov : ∀ t : I, ∃ (It : Set I) (Wt : Set Z),
        IsOpen It ∧ IsOpen Wt ∧ t ∈ It ∧ z₀ ∈ Wt ∧
        (∀ t' ∈ It, θ z₀ t' ∈ Metric.ball (θ z₀ t) (r / 8)) ∧
        (∀ t' ∈ It, ∀ z' ∈ Wt,
          H (t', z') ∈ knasterQuot d '' Metric.ball (θ z₀ t) (r / 8)) := fun t ↦ by
      let Vt := knasterQuot d '' Metric.ball (θ z₀ t) (r / 8)
      have hVto : IsOpen Vt := isOpenMap_knasterQuot d _ Metric.isOpen_ball
      have hmemH : (t, z₀) ∈ H ⁻¹' Vt := ⟨θ z₀ t, Metric.mem_ball_self (by positivity), hθq z₀ t⟩
      obtain ⟨It₁, Wt, hIt₁o, hWto, htIt₁, hz₀Wt, hsubH⟩ := isOpen_prod_iff.mp
        (hVto.preimage H.continuous) t z₀ hmemH
      let It₂ := (θ z₀) ⁻¹' Metric.ball (θ z₀ t) (r / 8)
      have hIt₂o : IsOpen It₂ := Metric.isOpen_ball.preimage (θ z₀).continuous
      refine ⟨It₁ ∩ It₂, Wt, hIt₁o.inter hIt₂o, hWto,
        ⟨htIt₁, Metric.mem_ball_self (by positivity)⟩, hz₀Wt,
        fun t' ht' ↦ ht'.2, fun t' ht' z' hz' ↦ hsubH (mk_mem_prod ht'.1 hz')⟩
    choose It Wt hIto hWto htIt hz₀Wt hθ_It hH_It using hcov
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover It hIto
      fun t _ ↦ mem_iUnion.mpr ⟨t, htIt t⟩
    let Wf : Set Z := f₀ ⁻¹' Metric.ball (f₀ z₀) (r / 8)
    let W : Set Z := (⋂ t ∈ T, Wt t) ∩ Wf
    have hWo : IsOpen W :=
      (isOpen_biInter_finset fun t _ ↦ hWto t).inter (Metric.isOpen_ball.preimage f₀.continuous)
    have hz₀W : z₀ ∈ W := ⟨mem_iInter₂.mpr fun t _ ↦ hz₀Wt t, Metric.mem_ball_self (by positivity)⟩
    have hclose : ∀ z ∈ W, ∀ t : I, dist (θ z t) (θ z₀ t) ≤ r / 4 := fun z hz t ↦ by
      let A : Set I := { s : I | dist (θ z s) (θ z₀ s) ≤ r / 4 }
      have hA_cl : IsClosed A :=
        isClosed_le ((θ z).continuous.dist (θ z₀).continuous) continuous_const
      have hA0 : (0 : I) ∈ A := by
        change dist (θ z 0) (θ z₀ 0) ≤ r / 4
        rw [hθ0 z, hθ0 z₀]
        exact (Metric.mem_ball.mp hz.2).le.trans (by linarith)
      have hA_op : IsOpen A := by
        rw [isOpen_iff_mem_nhds]
        intro s hs
        obtain ⟨u, huT, hsu⟩ := mem_iUnion₂.mp (hT (mem_univ s))
        let Nt := It u ∩ { s' : I | dist (θ z s') (θ z₀ s') < 3 * r / 8 }
        have hNto : IsOpen Nt := (hIto u).inter
          (isOpen_lt ((θ z).continuous.dist (θ z₀).continuous) continuous_const)
        have hsNt : s ∈ Nt := ⟨hsu, (mem_ofPred_eq.mp hs).trans_lt (by linarith)⟩
        refine Filter.mem_of_superset (hNto.mem_nhds hsNt) fun s' hs' ↦ ?_
        have hHs' : knasterQuot d (θ z s') ∈ knasterQuot d '' Metric.ball (θ z₀ u) (r / 8) := by
          rw [hθq z s']
          exact hH_It u s' hs'.1 z (mem_iInter₂.mp hz.1 u huT)
        have hpre : θ z s' ∈ Metric.ball (θ z₀ u) (r / 8) ∪ Metric.ball (-(θ z₀ u)) (r / 8) := by
          rw [← knasterQuot_preimage_image_ball]; exact hHs'
        rcases hpre with hpos | hneg
        · change dist (θ z s') (θ z₀ s') ≤ r / 4
          have h2 : dist (θ z₀ s') (θ z₀ u) < r / 8 := hθ_It u s' hs'.1
          rw [dist_comm (θ z₀ s') (θ z₀ u)] at h2
          exact ((dist_triangle _ _ _).trans_lt (add_lt_add hpos h2)).le.trans (by linarith)
        · exfalso
          have h1 : dist (θ z₀ u) (θ z₀ s') < r / 8 := by
            rw [dist_comm]; exact hθ_It u s' hs'.1
          have h2 : dist (θ z₀ s') (θ z s') < 3 * r / 8 := by
            rw [dist_comm]; exact hs'.2
          have h3 : dist (θ z s') (-(θ z₀ u)) < r / 8 := hneg
          have htri : dist (θ z₀ u) (-(θ z₀ u)) < 5 * r / 8 := by
            have htri4 := dist_triangle4 (θ z₀ u) (θ z₀ s') (θ z s') (-(θ z₀ u))
            linarith
          have hmin : δ₀ ≤ dist (θ z₀ u) (-(θ z₀ u)) := ht_min (mem_univ u)
          have hr_lt : 5 * r / 8 < δ₀ := by
            have := min_le_right ε (δ₀ / 2)
            change r ≤ δ₀ / 2 at this; linarith
          linarith
      have hA_univ : A = univ := (isClopen_iff.mp ⟨hA_cl, hA_op⟩).resolve_left
        (Set.nonempty_iff_ne_empty.mp ⟨0, hA0⟩)
      change t ∈ A; rw [hA_univ]; exact mem_univ t
    let I₀ := (θ z₀) ⁻¹' Metric.ball (θ z₀ t₀) (ε / 2)
    have hI₀o : IsOpen I₀ := Metric.isOpen_ball.preimage (θ z₀).continuous
    have ht₀I₀ : t₀ ∈ I₀ := Metric.mem_ball_self (half_pos hε)
    refine Filter.mem_of_superset ((hI₀o.prod hWo).mem_nhds ⟨ht₀I₀, hz₀W⟩) fun p hp ↦ ?_
    have hd1 : dist (θ p.2 p.1) (θ z₀ p.1) ≤ r / 4 := hclose p.2 hp.2 p.1
    have hd2 : dist (θ z₀ p.1) (θ z₀ t₀) < ε / 2 := hp.1
    have hrε : r / 4 ≤ ε / 4 := by
      have := min_le_left ε (δ₀ / 2); change r ≤ ε at this; linarith
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  let Hlift : C(I × Z, SequenceSolenoid d) := ⟨fun p ↦ θ p.2 p.1, hθ_cont⟩
  refine ⟨Hlift, ⟨hθ0, fun t z ↦ hθq z t⟩, ?_⟩
  rintro H' ⟨hH'0, hH'q⟩
  ext1 p
  let H'p : C(I, SequenceSolenoid d) :=
    ⟨fun t ↦ H' (t, p.2), H'.continuous.comp (.prodMk continuous_id continuous_const)⟩
  have hslice : H'p = θ p.2 :=
    knasterQuot_path_lift_unique
      (γ := ⟨fun t ↦ H (t, p.2), H.continuous.comp (.prodMk continuous_id continuous_const)⟩)
      (fun t ↦ hH_avoid t p.2) (f₀ p.2) (hH0 p.2).symm
      (hH'0 p.2) (hθ0 p.2) (fun t ↦ hH'q t p.2) (fun t ↦ hθq p.2 t)
  exact congrArg (fun α : C(I, SequenceSolenoid d) ↦ α p.1) hslice

/-! ### 3. Real Ray `knasterRay`, Empty Interior, and Folding Inverse Limit -/

/-- Canonical real ray `ℝ → KnasterSequenceContinuum d`, `t ↦ knasterQuot d (realLift d hd t)`. -/
noncomputable def knasterRay (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) (t : ℝ) :
    KnasterSequenceContinuum d :=
  knasterQuot d (realLift d hd t)

theorem knasterRay_def (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) (t : ℝ) :
    knasterRay d hd t = knasterQuot d (realLift d hd t) := by rfl

theorem continuous_knasterRay (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) :
    Continuous (knasterRay d hd) :=
  (continuous_knasterQuot d).comp (continuous_realLift d hd)

theorem injOn_knasterRay_nonneg {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n)
    (hub : ∀ M : ℕ, ∃ n, M < ∏ i ∈ Finset.range n, d i) :
    Set.InjOn (knasterRay d hd) (Set.Ici (0 : ℝ)) := by
  intro s hs t ht heq
  rw [knasterRay_def, knasterRay_def, knasterQuot_eq_iff] at heq
  rcases heq with heq | heq
  · exact injective_realLift hd hub heq
  · have hneg : realLift d hd s = realLift d hd (-t) := by simpa using heq
    have hst : s = -t := injective_realLift hd hub hneg
    linarith [mem_Ici.mp hs, mem_Ici.mp ht]

/-- Every bounded real-ray segment in a coset `knasterQuot d '' (x₀ + realLift '' [-R, R])`
has empty interior in `KnasterSequenceContinuum d` when `∏_{i < n} d i` is unbounded. -/
theorem interior_knasterQuot_coset_realLift_Icc_eq_empty {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n)
    (hub : ∀ M : ℕ, ∃ n, M < ∏ i ∈ Finset.range n, d i) (x₀ : SequenceSolenoid d) (R : ℝ) :
    interior (knasterQuot d '' ((fun t ↦ x₀ + realLift d hd t) '' Set.Icc (-R) R)) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  let S : Set (SequenceSolenoid d) := (fun t ↦ x₀ + realLift d hd t) '' Set.Icc (-R) R
  let V : Set (SequenceSolenoid d) := knasterQuot d ⁻¹' interior (knasterQuot d '' S)
  have hVo : IsOpen V := isOpen_interior.preimage (continuous_knasterQuot d)
  obtain ⟨x, rfl⟩ := surjective_knasterQuot d y
  have hxV : x ∈ V := hy
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hVo x hxV
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hη) (by norm_num : (1 / 2 : ℝ) < 1)
  let M : ℕ := Nat.ceil (max R 0) + 1
  let P₀ : ℕ := ∏ i ∈ Finset.range (N + 2), d i
  obtain ⟨m, hm⟩ := hub (max (2 * M) P₀)
  have hm_ge : N + 2 ≤ m := by
    by_contra hlt; push Not at hlt
    have hdvd : ∏ i ∈ Finset.range m, d i ∣ P₀ :=
      ⟨∏ i ∈ Finset.Ico m (N + 2), d i, (Finset.prod_range_mul_prod_Ico d hlt.le).symm⟩
    have hP0_pos : 0 < P₀ := Finset.prod_pos fun i _ ↦ hd i
    have hle : ∏ i ∈ Finset.range m, d i ≤ P₀ := Nat.le_of_dvd hP0_pos hdvd
    linarith [le_max_right (2 * M) P₀]
  let T : ℕ := ∏ i ∈ Finset.range m, d i
  have hT_big : 2 * M < T := lt_of_le_of_lt (le_max_left _ _) hm
  have hzero_le : ∀ (c : ℕ) (n : ℕ), n ≤ N + 1 →
      (realLift d hd ((c : ℝ) * T)).1 n = 0 := fun c n hn ↦ by
    rw [realLift_apply_toFun]
    have hnm : n ≤ m := le_trans hn (by omega)
    let Q : ℕ := ∏ i ∈ Finset.Ico n m, d i
    have hTQ : T = (∏ i ∈ Finset.range n, d i) * Q := (Finset.prod_range_mul_prod_Ico d hnm).symm
    have hPn0 : (∏ i ∈ Finset.range n, (d i : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (by have := hd i; omega)
    have hdiv : ((c : ℝ) * T) / (∏ i ∈ Finset.range n, (d i : ℝ)) = ((c * Q : ℤ) : ℝ) := by
      have hT_R : (T : ℝ) = (∏ i ∈ Finset.range n, (d i : ℝ)) * (Q : ℝ) := by exact_mod_cast hTQ
      rw [hT_R]; push_cast; field_simp [hPn0]
    rw [hdiv, AddCircle.coe_eq_zero_iff]
    exact ⟨c * Q, by simp⟩
  have hdist_lt : ∀ (c : ℕ), dist (x + realLift d hd ((c : ℝ) * T)) x < η := fun c ↦ by
    let z := realLift d hd ((c : ℝ) * T)
    have hdz : dist (x + z) x = dist z 0 := by
      simpa using sequenceSolenoid_dist_add_left x z 0
    rw [hdz]
    have hsum_half : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (1 / 2)).congr fun n ↦ by rw [← pow_succ']
    have htsum_half : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
      simpa [pow_succ', div_eq_mul_inv, mul_comm] using tsum_geometric_two' (1 : ℝ)
    have hle_half : ∀ u v : UnitAddCircle, dist u v ≤ 1 / 2 := fun u v ↦ by
      rw [dist_eq_norm]
      simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := u - v)
    have hts : Summable fun n : ℕ ↦
        (1 / 2 : ℝ) ^ (n + 1) * dist (z.1 (n + 1)) ((0 : SequenceSolenoid d).1 (n + 1)) :=
      hsum_half.of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦
        mul_le_of_le_one_right (by positivity) ((hle_half _ _).trans (by norm_num))
    have hhead : ∑ n ∈ Finset.range (N + 1),
        (1 / 2 : ℝ) ^ (n + 1) * dist (z.1 (n + 1)) ((0 : SequenceSolenoid d).1 (n + 1)) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [hzero_le c (n + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hn)),
          SequenceSolenoid.toFun_zero, dist_self, mul_zero]
    have htail : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + (N + 1) + 1) *
        dist (z.1 (n + (N + 1) + 1)) ((0 : SequenceSolenoid d).1 (n + (N + 1) + 1)) ≤
        (1 / 2 : ℝ) ^ N :=
      (((hts.comp_injective fun _ _ h ↦ by omega).tsum_le_tsum (fun n ↦
        (mul_le_mul_of_nonneg_left (hle_half _ _) (by positivity)).trans_eq <| by
          simp only [pow_add]; ring) (hsum_half.mul_left ((1 / 2 : ℝ) ^ (N + 1 + 1)))).trans <|
        by
          rw [tsum_mul_left, htsum_half, mul_one,
            show (1 / 2 : ℝ) ^ (N + 1 + 1) = (1 / 2) ^ N * (1 / 4) by ring]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N])
    have hc0 : circleProj d z = circleProj d 0 := by
      rw [circleProj_apply, circleProj_apply, hzero_le c 0 (Nat.zero_le _),
        SequenceSolenoid.toFun_zero]
    change dist z 0 < η
    rw [sequenceSolenoid_dist_eq, hc0, dist_self, zero_add,
      ← hts.sum_add_tsum_nat_add (N + 1), hhead, zero_add]
    linarith
  have hmemS : ∀ c : ℕ, (x + realLift d hd ((c : ℝ) * T)) ∈ S ∨
      -(x + realLift d hd ((c : ℝ) * T)) ∈ S := fun c ↦ by
    have hv : knasterQuot d (x + realLift d hd ((c : ℝ) * T)) ∈ interior (knasterQuot d '' S) :=
      hball (hdist_lt c)
    have hmem_pre : knasterQuot d (x + realLift d hd ((c : ℝ) * T)) ∈ knasterQuot d '' S :=
      interior_subset hv
    rw [← mem_preimage, knasterQuot_preimage_image, mem_union] at hmem_pre
    exact hmem_pre
  have hcontra : ∀ (c₁ c₂ : ℕ) (s₁ s₂ : ℝ), s₁ ∈ Set.Icc (-R) R → s₂ ∈ Set.Icc (-R) R →
      c₁ < c₂ → realLift d hd ((c₂ : ℝ) * T) - realLift d hd ((c₁ : ℝ) * T) =
        realLift d hd s₂ - realLift d hd s₁ → False := by
    intro c₁ c₂ s₁ s₂ hs₁ hs₂ hc heq
    rw [← map_sub, ← map_sub] at heq
    have hinj := injective_realLift hd hub heq
    have h1 : (T : ℝ) ≤ ((c₂ : ℝ) - (c₁ : ℝ)) * T := by
      have hc1 : (1 : ℝ) ≤ (c₂ : ℝ) - (c₁ : ℝ) := by
        exact_mod_cast (by omega : (1 : ℤ) ≤ (c₂ : ℤ) - c₁)
      nlinarith [show (0 : ℝ) ≤ T by positivity]
    have h2 : s₂ - s₁ ≤ 2 * R := by linarith [hs₁.1, hs₂.2]
    have hRM : R < M := by
      have : max R 0 ≤ Nat.ceil (max R 0) := Nat.le_ceil _
      have : (Nat.ceil (max R 0) : ℝ) + 1 = M := by simp [M]
      linarith [le_max_left R 0]
    have hTM : (2 * M : ℝ) < T := by exact_mod_cast hT_big
    linarith
  have hpig : (∃ c₁ c₂ : ℕ, c₁ < c₂ ∧ (x + realLift d hd ((c₁ : ℝ) * T)) ∈ S ∧
        (x + realLift d hd ((c₂ : ℝ) * T)) ∈ S) ∨
      (∃ c₁ c₂ : ℕ, c₁ < c₂ ∧ -(x + realLift d hd ((c₁ : ℝ) * T)) ∈ S ∧
        -(x + realLift d hd ((c₂ : ℝ) * T)) ∈ S) := by
    rcases hmemS 0 with h0 | h0 <;> rcases hmemS 1 with h1 | h1 <;> rcases hmemS 2 with h2 | h2
    · exact Or.inl ⟨0, 1, by omega, h0, h1⟩
    · exact Or.inl ⟨0, 1, by omega, h0, h1⟩
    · exact Or.inl ⟨0, 2, by omega, h0, h2⟩
    · exact Or.inr ⟨1, 2, by omega, h1, h2⟩
    · exact Or.inl ⟨1, 2, by omega, h1, h2⟩
    · exact Or.inr ⟨0, 2, by omega, h0, h2⟩
    · exact Or.inr ⟨0, 1, by omega, h0, h1⟩
    · exact Or.inr ⟨0, 1, by omega, h0, h1⟩
  rcases hpig with ⟨c₁, c₂, hc, ⟨s₁, hs₁, heq₁⟩, ⟨s₂, hs₂, heq₂⟩⟩ |
      ⟨c₁, c₂, hc, ⟨s₁, hs₁, heq₁⟩, ⟨s₂, hs₂, heq₂⟩⟩
  · dsimp only at heq₁ heq₂
    refine hcontra c₁ c₂ s₁ s₂ hs₁ hs₂ hc ?_
    calc realLift d hd ((c₂ : ℝ) * T) - realLift d hd ((c₁ : ℝ) * T)
        = (x + realLift d hd ((c₂ : ℝ) * T)) - (x + realLift d hd ((c₁ : ℝ) * T)) := by abel
      _ = (x₀ + realLift d hd s₂) - (x₀ + realLift d hd s₁) := by rw [heq₂, heq₁]
      _ = realLift d hd s₂ - realLift d hd s₁ := by abel
  · dsimp only at heq₁ heq₂
    refine hcontra c₁ c₂ s₂ s₁ hs₂ hs₁ hc ?_
    calc realLift d hd ((c₂ : ℝ) * T) - realLift d hd ((c₁ : ℝ) * T)
        = -(x + realLift d hd ((c₁ : ℝ) * T)) - -(x + realLift d hd ((c₂ : ℝ) * T)) := by abel
      _ = (x₀ + realLift d hd s₁) - (x₀ + realLift d hd s₂) := by rw [heq₁, heq₂]
      _ = realLift d hd s₁ - realLift d hd s₂ := by abel

/-- Folding map `intervalFold k t = arccos (cos (k * π * t)) / π` on `unitInterval`. -/
noncomputable def intervalFold (k : ℕ) (t : I) : I :=
  ⟨Real.arccos (Real.cos (k * π * t)) / π,
    div_nonneg (Real.arccos_nonneg _) pi_pos.le,
    (div_le_one pi_pos).mpr (Real.arccos_le_pi _)⟩

theorem intervalFold_def (k : ℕ) (t : I) :
    (intervalFold k t : ℝ) = Real.arccos (Real.cos (k * π * t)) / π := by rfl

/-- Folding inverse limit of `unitInterval` with bonding maps `intervalFold (d n)`. -/
abbrev KnasterFoldingLimit (d : ℕ → ℕ) : Type :=
  { t : ℕ → I // ∀ n, t n = intervalFold (d n) (t (n + 1)) }

private noncomputable def foldUnit (u : UnitAddCircle) : I :=
  ⟨Real.arccos ((AddCircle.toCircle u : ℂ).re) / π,
    div_nonneg (Real.arccos_nonneg _) pi_pos.le,
    (div_le_one pi_pos).mpr (Real.arccos_le_pi _)⟩

private lemma continuous_foldUnit : Continuous foldUnit :=
  Continuous.subtype_mk ((Real.continuous_arccos.comp (Complex.continuous_re.comp
    (continuous_subtype_val.comp AddCircle.continuous_toCircle))).div_const π) _

private lemma circle_re_sq_add_im_sq (z : Circle) :
    (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h1 : Complex.normSq (z : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  simpa [Complex.normSq_apply, sq] using h1

private lemma circle_re_mem_Icc (z : Circle) : (z : ℂ).re ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := Complex.abs_re_le_norm (z : ℂ)
  rw [Circle.norm_coe] at h
  exact abs_le.mp h

private lemma circle_inv_re (z : Circle) : ((z⁻¹ : Circle) : ℂ).re = (z : ℂ).re := by
  have h1 : Complex.normSq (z : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rw [Circle.coe_inv, Complex.inv_re, h1, div_one]

private lemma circle_inv_im (z : Circle) : ((z⁻¹ : Circle) : ℂ).im = -(z : ℂ).im := by
  have h1 : Complex.normSq (z : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rw [Circle.coe_inv, Complex.inv_im, h1, div_one]

private lemma foldUnit_neg (u : UnitAddCircle) : foldUnit (-u) = foldUnit u := by
  ext1
  change Real.arccos ((AddCircle.toCircle (-u) : ℂ).re) / π =
    Real.arccos ((AddCircle.toCircle u : ℂ).re) / π
  rw [AddCircle.toCircle_neg, circle_inv_re]

private lemma toCircle_nsmul' (k : ℕ) (u : UnitAddCircle) :
    AddCircle.toCircle (k • u) = (AddCircle.toCircle u) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, AddCircle.toCircle_add, ih, pow_succ]

private lemma foldUnit_nsmul (k : ℕ) (u : UnitAddCircle) :
    foldUnit (k • u) = intervalFold k (foldUnit u) := by
  let z : Circle := AddCircle.toCircle u
  let θ : ℝ := Real.arccos (z : ℂ).re
  have hzre : (z : ℂ).re ∈ Set.Icc (-1 : ℝ) 1 := circle_re_mem_Icc z
  have hsq : (z : ℂ).im ^ 2 = 1 - (z : ℂ).re ^ 2 := by linarith [circle_re_sq_add_im_sq z]
  have hcos : Real.cos θ = (z : ℂ).re := Real.cos_arccos hzre.1 hzre.2
  have hsin : Real.sin θ = |(z : ℂ).im| := by
    rw [Real.sin_arccos, ← hsq, Real.sqrt_sq_eq_abs]
  have hre : (AddCircle.toCircle (k • u) : ℂ).re = Real.cos (k * θ) := by
    rw [toCircle_nsmul']
    change ((z ^ k : Circle) : ℂ).re = Real.cos (k * θ)
    rcases le_total 0 (z : ℂ).im with him | him
    · have hz_exp : (z : ℂ) = Complex.exp ((θ : ℝ) * Complex.I) := by
        apply Complex.ext
        · rw [Complex.exp_ofReal_mul_I_re, hcos]
        · rw [Complex.exp_ofReal_mul_I_im, hsin, abs_of_nonneg him]
      have hzk : ((z ^ k : Circle) : ℂ) =
          Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        rw [Circle.coe_pow, hz_exp, ← Complex.exp_nat_mul]; congr 1
        simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm, mul_left_comm]
      rw [hzk, Complex.exp_ofReal_mul_I_re]
    · have hz_exp : (z : ℂ) = Complex.exp ((-θ : ℝ) * Complex.I) := by
        apply Complex.ext
        · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, hcos]
        · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, hsin, abs_of_nonpos him, neg_neg]
      have hzk : ((z ^ k : Circle) : ℂ) =
          Complex.exp (((-((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
        rw [Circle.coe_pow, hz_exp, ← Complex.exp_nat_mul]; congr 1
        simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_natCast, mul_neg,
          mul_comm, mul_left_comm]
      rw [hzk, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  ext1
  change Real.arccos ((AddCircle.toCircle (k • u) : ℂ).re) / π =
    Real.arccos (Real.cos (k * π * (θ / π))) / π
  rw [hre, show (k : ℝ) * π * (θ / π) = (k : ℝ) * θ by field_simp [pi_ne_zero]]

private lemma foldUnit_eq_iff (u v : UnitAddCircle) :
    foldUnit u = foldUnit v ↔ u = v ∨ u = -v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h ↦ by rw [h]) (fun h ↦ by rw [h, foldUnit_neg])⟩
  have harc : Real.arccos ((AddCircle.toCircle u : ℂ).re) =
      Real.arccos ((AddCircle.toCircle v : ℂ).re) :=
    mul_right_cancel₀ (inv_ne_zero pi_ne_zero) (congrArg Subtype.val h)
  have hre : (AddCircle.toCircle u : ℂ).re = (AddCircle.toCircle v : ℂ).re := by
    have h1 := circle_re_mem_Icc (AddCircle.toCircle u)
    have h2 := circle_re_mem_Icc (AddCircle.toCircle v)
    simpa [Real.cos_arccos h1.1 h1.2, Real.cos_arccos h2.1 h2.2] using congrArg Real.cos harc
  have him_sq : (AddCircle.toCircle u : ℂ).im ^ 2 = (AddCircle.toCircle v : ℂ).im ^ 2 := by
    have h1 := circle_re_sq_add_im_sq (AddCircle.toCircle u)
    have h2 := circle_re_sq_add_im_sq (AddCircle.toCircle v)
    rw [hre] at h1
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
  · left
    exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext (Complex.ext hre him))
  · right
    refine AddCircle.injective_toCircle one_ne_zero ?_
    rw [AddCircle.toCircle_neg]
    exact Subtype.ext (Complex.ext (hre.trans (circle_inv_re _).symm)
      (him.trans (circle_inv_im _).symm))

private lemma foldUnit_half (s : I) : foldUnit (((s : ℝ) / 2 : ℝ) : UnitAddCircle) = s := by
  ext1
  change Real.arccos ((AddCircle.toCircle (((s : ℝ) / 2 : ℝ) : UnitAddCircle) : ℂ).re) / π = s
  rw [AddCircle.toCircle_apply_mk, div_one,
    show 2 * π * ((s : ℝ) / 2) = π * (s : ℝ) by ring,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Real.arccos_cos (mul_nonneg pi_pos.le s.2.1) (mul_le_of_le_one_right pi_pos.le s.2.2)]
  field_simp [pi_ne_zero]

/-- Canonical homeomorphism `KnasterSequenceContinuum d ≃ₜ KnasterFoldingLimit d` when
`∀ n, 1 ≤ d n`. -/
noncomputable def knasterEquivFoldingLimit (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) :
    KnasterSequenceContinuum d ≃ₜ KnasterFoldingLimit d := by
  let raw : SequenceSolenoid d → KnasterFoldingLimit d := fun x ↦
    ⟨fun n ↦ foldUnit (x.1 n), fun n ↦ by
      have hsucc : x.1 n = d n • x.1 (n + 1) := x.map_succ n
      change foldUnit (x.1 n) = intervalFold (d n) (foldUnit (x.1 (n + 1)))
      rw [hsucc, foldUnit_nsmul]⟩
  have hraw_cont : Continuous raw := by
    have hfc : (fun x : SequenceSolenoid d ↦ fun n ↦ foldUnit (x.1 n)) =
        fun x n ↦ foldUnit (coordProj d n x) := by
      ext x n; simp [coordProj_apply]
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun x : SequenceSolenoid d ↦ fun n ↦ foldUnit (x.1 n))
    rw [hfc]
    exact continuous_pi fun n ↦ continuous_foldUnit.comp (continuous_coordProj d n)
  have hcompat : ∀ x y : SequenceSolenoid d, knasterSetoid d x y → raw x = raw y := by
    intro x y hxy
    apply Subtype.ext
    ext1 n
    rcases hxy with rfl | rfl
    · rfl
    · dsimp only [raw]
      rw [SequenceSolenoid.toFun_neg, foldUnit_neg]
  let toFun : KnasterSequenceContinuum d → KnasterFoldingLimit d :=
    Quotient.lift raw hcompat
  have hcont : Continuous toFun :=
    (isQuotientMap_knasterQuot d).continuous_iff.mpr hraw_cont
  have hinj : Function.Injective toFun := by
    intro a b hab
    obtain ⟨x, rfl⟩ := surjective_knasterQuot d a
    obtain ⟨y, rfl⟩ := surjective_knasterQuot d b
    rw [knasterQuot_eq_iff]
    have hcoord : ∀ n, x.1 n = y.1 n ∨ x.1 n = -y.1 n := fun n ↦
      (foldUnit_eq_iff (x.1 n) (y.1 n)).mp (congrArg (fun t : KnasterFoldingLimit d ↦ t.1 n) hab)
    have hup : ∀ {z w : SequenceSolenoid d} (N : ℕ), z.1 N = w.1 N → ∀ n ≤ N, z.1 n = w.1 n := by
      intro z w N hN n hn
      suffices ∀ m k, k + m = N → z.1 k = w.1 k from this (N - n) n (Nat.add_sub_of_le hn)
      intro m; induction m with
      | zero => rintro k rfl; exact hN
      | succ m ih => intro k hkm; rw [z.map_succ k, w.map_succ k, ih (k + 1) (by omega)]
    by_cases hall : ∀ n : ℕ, ∃ N ≥ n, x.1 N = y.1 N
    · left; ext n; obtain ⟨N, hNn, hN⟩ := hall n; exact hup N hN n hNn
    · right; push Not at hall; obtain ⟨N₀, hN₀⟩ := hall
      ext n
      rcases le_total n N₀ with hnN | hNn
      · exact hup (z := x) (w := -y) N₀
          ((hcoord N₀).resolve_left (hN₀ N₀ le_rfl)) n hnN
      · exact (hcoord n).resolve_left (hN₀ n hNn)
  have hsurj : Function.Surjective toFun := by
    intro t
    let F : ℕ → Set (SequenceSolenoid d) :=
      fun N ↦ {x : SequenceSolenoid d | ∀ k ≤ N, foldUnit (x.1 k) = t.1 k}
    have hF_closed : ∀ N, IsClosed (F N) := fun N ↦ by
      rw [show F N = ⋂ (k : ℕ) (_ : k ≤ N), {x : SequenceSolenoid d | foldUnit (x.1 k) = t.1 k} by
        ext x; simp [F]]
      refine isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ ?_
      have hfc : (fun x : SequenceSolenoid d ↦ foldUnit (x.1 k)) = foldUnit ∘ coordProj d k :=
        funext fun x ↦ by simp [coordProj_apply]
      change IsClosed ((fun x : SequenceSolenoid d ↦ foldUnit (x.1 k)) ⁻¹' {t.1 k})
      rw [hfc]
      exact isClosed_singleton.preimage (continuous_foldUnit.comp (continuous_coordProj d k))
    have hF_anti : ∀ N, F (N + 1) ⊆ F N := fun N x hx k hk ↦ hx k (hk.trans (Nat.le_succ N))
    have hF_ne : ∀ N, (F N).Nonempty := fun N ↦ by
      let P : ℝ := ∏ i ∈ Finset.range N, (d i : ℝ)
      have hP0 : P ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (by have := hd i; omega)
      let x : SequenceSolenoid d := realLift d hd (P * ((t.1 N : ℝ) / 2))
      have hxN : x.1 N = (((t.1 N : ℝ) / 2 : ℝ) : UnitAddCircle) := by
        simp only [x, P, realLift_apply_toFun]
        rw [mul_div_cancel_left₀ _ hP0]
      refine ⟨x, fun k hk ↦ ?_⟩
      suffices ∀ m i, i + m = N → foldUnit (x.1 i) = t.1 i from
        this (N - k) k (Nat.add_sub_of_le hk)
      intro m; induction m with
      | zero =>
        intro i hi
        have hiN : i = N := by omega
        subst hiN
        rw [hxN, foldUnit_half]
      | succ m ih =>
        intro i him
        rw [x.map_succ i, foldUnit_nsmul, ih (i + 1) (by omega), (t.2 i).symm]
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      F hF_anti hF_ne (hF_closed 0).isCompact hF_closed
    refine ⟨knasterQuot d x, ?_⟩
    change raw x = t
    apply Subtype.ext
    ext1 n
    dsimp only [raw]
    exact mem_iInter.mp hx n n le_rfl
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFun ⟨hinj, hsurj⟩) hcont

@[simp, grind =] theorem knasterEquivFoldingLimit_apply (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n)
    (x : SequenceSolenoid d) (n : ℕ) :
    (knasterEquivFoldingLimit d hd (knasterQuot d x)).1 n =
      ⟨Real.arccos ((AddCircle.toCircle (x.1 n) : ℂ).re) / π,
        div_nonneg (Real.arccos_nonneg _) pi_pos.le,
        (div_le_one pi_pos).mpr (Real.arccos_le_pi _)⟩ := by
  rfl

/-! ### 4. Essential Maps -/

/-- A continuous map `f : C(X, Y)` is *essential* if every map freely homotopic to `f` is
surjective. -/
def IsEssentialMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : Prop :=
  ∀ g : C(X, Y), f.Homotopic g → Function.Surjective g

theorem isEssentialMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    IsEssentialMap f = (∀ g : C(X, Y), f.Homotopic g → Function.Surjective g) := by rfl

@[simp, grind =] theorem isEssentialMap_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} :
    IsEssentialMap f ↔ ∀ g : C(X, Y), f.Homotopic g → Function.Surjective g := Iff.rfl

/-- Positive witness: `ContinuousMap.id Circle` is essential. -/
theorem exists_isEssentialMap_witness :
    ∃ f : C(Circle, Circle), IsEssentialMap f := by
  refine ⟨ContinuousMap.id Circle, fun g hg c ↦ ?_⟩
  by_contra hc
  push Not at hc
  have hglift : g.HasPhaseLift := ContinuousMap.hasPhaseLift_of_forall_ne hc
  have hidlift : (ContinuousMap.id Circle).HasPhaseLift :=
    (hg.hasPhaseLift_iff).mpr hglift
  exact ContinuousMap.not_hasPhaseLift_id_circle hidlift

/-- Negative witness: constant map on `unitInterval` is not essential. -/
theorem exists_not_isEssentialMap_witness :
    ∃ f : C(I, I), ¬ IsEssentialMap f := by
  refine ⟨ContinuousMap.const I 0, fun h ↦ ?_⟩
  have hsurj := h (ContinuousMap.const I 0) (.refl _)
  obtain ⟨t, ht⟩ := hsurj 1
  exact zero_ne_one (congrArg Subtype.val ht)

end TopologicalSpace
