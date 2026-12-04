module

public import PaperLib.Algebra.Jordan.JBOrderCone
public import Mathlib.Analysis.Convex.Cone.Basic

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.ContinuousMap
import PaperLib.Analysis.FractionalEvolution.KatoPower

/-!
# Real Powers and Operator Convexity in Unital JB-Algebras

Real power calculus and operator convexity in a nontrivial unital $JB$-algebra over $\mathbb{R}$
(Alfsen–Shultz, *Geometry of State Spaces of Operator Algebras*, §1.3; Hanche-Olsen–Størmer,
*Jordan Operator Algebras*, §3.3; Wang–Wang, *An extension of the weighted geometric mean in
unital JB-algebras*):

1. **Continuous functional calculus for real powers**: `CommJordan.jbRpow a r` ($a^r$ for
   $a \ge 0, r \ge 0$ and for $a > 0, r \in \mathbb{R}$), power identities
   $a^{r+s} = a^r \circ a^s$, $(a^r)^s = a^{rs}$, $(a^r)^{-1} = a^{-r} = (a^{-1})^r$, and
   quadratic power action $U_{a^r}(a^s) = a^{2r+s}$.
2. **Operator monotonicity, concavity, and convexity**: `CommJordan.IsOperatorMonotoneOn`,
   `CommJordan.IsOperatorConcaveOn`, `CommJordan.IsOperatorConvexOn`, inversion formula
   $(U_a(b))^{-1} = U_{a^{-1}}(b^{-1})$, and operator convexity of $a \mapsto a^{-1}$ on
   $A_+^\times$.
3. **Integral representations and operator convexity of fractional powers**: lifting scalar
   integral representations (`Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁` and
   `Real.exists_measure_rpow_eq_integral_rpowIntegrand₁₂`) to $JB$-algebras via Bochner
   integration and closed convex cone invariance
   (`FractionalEvolution.integral_mem_closed_convexCone`), establishing operator convexity of
   $a \mapsto a^r$ for $r \in [1, 2]$ on $A_+$ and for $r \in [-1, 0]$ on $A_+^\times$, as well as
   operator concavity for $r \in [0, 1]$ on $A_+$.

## Main declarations

- `CommJordan.jbPositiveCone`, `CommJordan.IsJBPosInvertible.isJBPositive`,
  `CommJordan.IsJBPosInvertible.isJordanInvertible`
- `CommJordan.jbRpow`, `CommJordan.jbRpow_zero`, `CommJordan.jbRpow_one`,
  `CommJordan.jbRpow_two`, `CommJordan.jbRpow_neg_one`, `CommJordan.jbRpow_mem_singleGenSubalgebra`,
  `CommJordan.jbRpow_nonneg`, `CommJordan.jbRpow_posInvertible`,
  `CommJordan.jbRpow_add`, `CommJordan.jbRpow_add_of_nonneg`,
  `CommJordan.jbRpow_mul`, `CommJordan.jbRpow_mul_of_nonneg`,
  `CommJordan.jbRpow_inv`, `CommJordan.jbRpow_inv_eq_inv_jbRpow`,
  `CommJordan.quadOp_jbRpow_apply_jbRpow`, `CommJordan.quadOp_jbRpow_half_one`,
  `CommJordan.quadOp_jbRpow_neg_half_self`
- `CommJordan.IsOperatorMonotoneOn`, `CommJordan.IsOperatorConcaveOn`,
  `CommJordan.IsOperatorConvexOn`, `CommJordan.isOperatorConvexOn_iff_neg_concave`,
  `CommJordan.IsOperatorConvexOn.add`, `CommJordan.IsOperatorConvexOn.smul`
- `CommJordan.isJordanInvertible_quadOp_inv`, `CommJordan.inv_anti_of_posInvertible`,
  `CommJordan.isOperatorConvexOn_inv`
- `CommJordan.isOperatorConcaveOn_jbRpow_Icc_zero_one`,
  `CommJordan.isOperatorConvexOn_jbRpow_Icc_one_two`,
  `CommJordan.isOperatorConvexOn_jbRpow_Icc_neg_one_zero`
-/

public section

namespace CommJordan

open MeasureTheory Set Filter Topology PaperLib.CommJordan
open scoped JBOrder

section PositiveCone

variable {A : Type*} [JBAlgebra A] [Nontrivial A]

/-- Positivity projection from `CommJordan.IsJBPosInvertible`. -/
theorem IsJBPosInvertible.isJBPositive {a : A} (h : IsJBPosInvertible a) : IsJBPositive a := by
  obtain ⟨x, _, rfl⟩ := (isJBPosInvertible_iff_exists_isJordanInvertible_sq a).mp h
  exact isJBPositive_sq x

/-- Jordan-invertibility projection from `CommJordan.IsJBPosInvertible`. -/
theorem IsJBPosInvertible.isJordanInvertible {a : A} (h : IsJBPosInvertible a) :
    IsJordanInvertible ℝ a := by
  obtain ⟨x, hx, rfl⟩ := (isJBPosInvertible_iff_exists_isJordanInvertible_sq a).mp h
  have h1 : quadOp ℝ x 1 = x * x := by
    rw [quadOp_apply, mul_one, mul_one, two_smul, add_sub_cancel_right]
  rw [← h1]
  exact (isJordanInvertible_quadOp_iff ℝ x 1).mpr ⟨hx, isJordanInvertible_one ℝ⟩

end PositiveCone

/-- The positive cone $A_+ = \{a \in A \mid a \ge 0\}$ as a `ConvexCone ℝ A`. -/
def jbPositiveCone (A : Type*) [JBAlgebra A] [Nontrivial A] : ConvexCone ℝ A where
  carrier := {a : A | IsJBPositive a}
  smul_mem' _ hc _ ha := isJBPositive_smul hc.le ha
  add_mem' _ ha _ hb := isJBPositive_add ha hb

/-- Membership in `CommJordan.jbPositiveCone A` is equivalent to `CommJordan.IsJBPositive`. -/
theorem mem_jbPositiveCone_iff {A : Type*} [JBAlgebra A] [Nontrivial A] (a : A) :
    a ∈ jbPositiveCone A ↔ IsJBPositive a := by
  unfold jbPositiveCone; rfl

section RealPowers

variable {A : Type*} [JBAlgebra A] [Nontrivial A]

private lemma jbCfc_const_eq_smul (a : A) (c : ℝ) :
    jbCfc a (fun _ : ℝ ↦ c) = c • (1 : A) := by
  have hm := jbCfc_smul a c (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
  simpa [jbCfc_one] using hm

private lemma jbCfc_sub_eq_sub (a : A) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (jbSpectrum a)) (hg : ContinuousOn g (jbSpectrum a)) :
    jbCfc a (f - g) = jbCfc a f - jbCfc a g := by
  have hsub : jbCfc a (f - g) = jbCfc a f + jbCfc a (-g) :=
    jbCfc_add a hf hg.neg
  have hneg : jbCfc a (-g) = (-1 : ℝ) • jbCfc a g := by
    have hm := jbCfc_smul a (-1 : ℝ) hg
    have hneg1 : (-g) = fun x : ℝ ↦ (-1 : ℝ) * g x := by ext x; simp
    rw [hneg1]
    exact hm
  rw [hsub, hneg, neg_one_smul, ← sub_eq_add_neg]

private lemma isJBPosInvertible_of_pos_smul_one_le {y : A} {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ • (1 : A) ≤ y) : IsJBPosInvertible y := by
  rw [isJBPosInvertible_iff_jbSpectrum_subset_Ioi]
  intro s hs
  have hsp := (isJBPositive_iff_jbSpectrum_subset_Ici _).mp hδ_le
  have heq : y - δ • (1 : A) = jbCfc y (id - fun _ : ℝ ↦ δ) := by
    rw [jbCfc_sub_eq_sub y continuousOn_id continuousOn_const, jbCfc_id, jbCfc_const_eq_smul]
  rw [heq, jbSpectrum_jbCfc y (continuousOn_id.sub continuousOn_const)] at hsp
  have hle0 : 0 ≤ s - δ := hsp ⟨s, hs, rfl⟩
  change 0 < s
  linarith

/-- Real power $a^r$ in a unital $JB$-algebra defined via the continuous functional calculus
`CommJordan.jbCfc a (fun t ↦ Real.rpow t r)`. -/
noncomputable def jbRpow (a : A) (r : ℝ) : A :=
  jbCfc a (fun t : ℝ ↦ Real.rpow t r)

/-- Unfolding formula `jbRpow a r = jbCfc a (fun t ↦ Real.rpow t r)`. -/
theorem jbRpow_def (a : A) (r : ℝ) :
    jbRpow a r = jbCfc a (fun t : ℝ ↦ Real.rpow t r) := by
  unfold jbRpow; rfl

/-- Any real power `CommJordan.jbRpow a r` belongs to the singly generated closed associative
subalgebra `CommJordan.singleGenSubalgebra a`. -/
theorem jbRpow_mem_singleGenSubalgebra (a : A) (r : ℝ) :
    jbRpow a r ∈ singleGenSubalgebra a :=
  jbCfc_mem_singleGenSubalgebra a _

/-- Zeroth power $a^0 = 1$ for every $a \in A$. -/
@[simp] theorem jbRpow_zero (a : A) : jbRpow a 0 = 1 := by
  unfold jbRpow
  have hfn : (fun t : ℝ ↦ Real.rpow t (0 : ℝ)) = (fun _ : ℝ ↦ (1 : ℝ)) := by
    ext t; exact Real.rpow_zero t
  rw [hfn, jbCfc_one]

omit [Nontrivial A] in
private lemma continuousOn_rpow_of_nonneg {a : A} (_ha : IsJBPositive a) {r : ℝ} (hr : 0 ≤ r) :
    ContinuousOn (fun t : ℝ ↦ Real.rpow t r) (jbSpectrum a) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hfn : (fun t : ℝ ↦ Real.rpow t (0 : ℝ)) = (fun _ : ℝ ↦ (1 : ℝ)) := by
      ext t; exact Real.rpow_zero t
    rw [hfn]
    exact continuousOn_const
  · exact (Real.continuous_rpow_const hr_pos.le).continuousOn

private lemma continuousOn_rpow_of_posInvertible {a : A} (ha : IsJBPosInvertible a) (r : ℝ) :
    ContinuousOn (fun t : ℝ ↦ Real.rpow t r) (jbSpectrum a) := by
  have hsp := (isJBPosInvertible_iff_jbSpectrum_subset_Ioi a).mp ha
  exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hsp ht).ne'

/-- First power $a^1 = a$ for every positive element $a \ge 0$. -/
theorem jbRpow_one {a : A} (_ha : IsJBPositive a) : jbRpow a 1 = a := by
  unfold jbRpow
  have hfn : (fun t : ℝ ↦ Real.rpow t (1 : ℝ)) = id := by
    ext t; exact Real.rpow_one t
  rw [hfn, jbCfc_id]

/-- Second power $a^2 = a \circ a$ for every positive element $a \ge 0$. -/
theorem jbRpow_two {a : A} (_ha : IsJBPositive a) : jbRpow a 2 = a * a := by
  unfold jbRpow
  have hfn : (fun t : ℝ ↦ Real.rpow t (2 : ℝ)) = id * id := by
    ext t
    change t ^ (2 : ℝ) = t * t
    rw [Real.rpow_two, sq]
  have hmul : jbCfc a (id * id) = jbCfc a id * jbCfc a id :=
    jbCfc_mul a continuousOn_id continuousOn_id
  rw [hfn, hmul, jbCfc_id]

/-- Power $-1$ equals the Jordan inverse $a^{-1}$ for every strictly positive $a > 0$. -/
theorem jbRpow_neg_one {a : A} (ha : IsJBPosInvertible a) :
    jbRpow a (-1) = ha.isJordanInvertible.inv := by
  have hsp := (isJBPosInvertible_iff_jbSpectrum_subset_Ioi a).mp ha
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.rpow t (-1 : ℝ)) (jbSpectrum a) :=
    continuousOn_rpow_of_posInvertible ha (-1)
  have hmul : a * jbRpow a (-1) = 1 := by
    unfold jbRpow
    have hmul_cfc : jbCfc a (id * fun t : ℝ ↦ Real.rpow t (-1 : ℝ)) =
        jbCfc a id * jbCfc a (fun t : ℝ ↦ Real.rpow t (-1 : ℝ)) :=
      jbCfc_mul a continuousOn_id hcont
    calc
      a * jbCfc a (fun t : ℝ ↦ Real.rpow t (-1 : ℝ))
          = jbCfc a id * jbCfc a (fun t : ℝ ↦ Real.rpow t (-1 : ℝ)) := by rw [jbCfc_id]
      _ = jbCfc a (id * fun t : ℝ ↦ Real.rpow t (-1 : ℝ)) := hmul_cfc.symm
      _ = 1 := by
          rw [jbCfc_apply_of_continuousOn a (continuousOn_id.mul hcont)]
          have hconst1 : (⟨(jbSpectrum a).domRestrict (id * fun s : ℝ ↦ Real.rpow s (-1 : ℝ)),
              (continuousOn_id.mul hcont).domRestrict⟩ : C(jbSpectrum a, ℝ)) = 1 := by
            ext t
            have ht1 : (t : ℝ) ≠ 0 := (hsp t.2).ne'
            change (t : ℝ) * (t : ℝ) ^ (-1 : ℝ) = 1
            rw [Real.rpow_neg_one, mul_inv_cancel₀ ht1]
          rw [hconst1, jbCfcHom_one]
  have hsq : (a * a) * jbRpow a (-1) = a := by
    have hassoc : (a * a) * jbRpow a (-1) = a * (a * jbRpow a (-1)) :=
      singleGenSubalgebra_mul_assoc (self_mem_singleGenSubalgebra a)
        (self_mem_singleGenSubalgebra a) (jbRpow_mem_singleGenSubalgebra a (-1))
    rw [hassoc, hmul, mul_one]
  have hinv : IsJordanInverse ℝ a (jbRpow a (-1)) :=
    (isJordanInverse_iff_mul_eq_one_and_sq_mul_eq_self a _).mpr ⟨hmul, hsq⟩
  exact (ha.isJordanInvertible.isJordanInverse_inv.unique hinv).symm

/-- Nonnegative powers of positive elements are positive: $a \ge 0, r \ge 0 \implies a^r \ge 0$. -/
theorem jbRpow_nonneg {a : A} (ha : IsJBPositive a) {r : ℝ} (hr : 0 ≤ r) :
    IsJBPositive (jbRpow a r) := by
  have hsp := (isJBPositive_iff_jbSpectrum_subset_Ici a).mp ha
  unfold jbRpow
  exact isJBPositive_of_jbCfc a (continuousOn_rpow_of_nonneg ha hr) fun t ht ↦
    Real.rpow_nonneg (hsp ht) r

/-- Arbitrary real powers of strictly positive elements are strictly positive:
$a > 0 \implies a^r > 0$. -/
theorem jbRpow_posInvertible {a : A} (ha : IsJBPosInvertible a) (r : ℝ) :
    IsJBPosInvertible (jbRpow a r) := by
  have hsp := (isJBPosInvertible_iff_jbSpectrum_subset_Ioi a).mp ha
  rw [isJBPosInvertible_iff_jbSpectrum_subset_Ioi]
  unfold jbRpow
  rw [jbSpectrum_jbCfc a (continuousOn_rpow_of_posInvertible ha r)]
  rintro _ ⟨t, ht, rfl⟩
  exact Real.rpow_pos_of_pos (hsp ht) r

/-- Product rule $a^{r + s} = a^r \circ a^s$ for strictly positive $a > 0$ and all
$r, s \in \mathbb{R}$. -/
theorem jbRpow_add {a : A} (ha : IsJBPosInvertible a) (r s : ℝ) :
    jbRpow a (r + s) = jbRpow a r * jbRpow a s := by
  have hsp := (isJBPosInvertible_iff_jbSpectrum_subset_Ioi a).mp ha
  unfold jbRpow
  have hr := continuousOn_rpow_of_posInvertible ha r
  have hs := continuousOn_rpow_of_posInvertible ha s
  have hrs := continuousOn_rpow_of_posInvertible ha (r + s)
  have hmul : jbCfc a ((fun t : ℝ ↦ Real.rpow t r) * fun t : ℝ ↦ Real.rpow t s) =
      jbCfc a (fun t : ℝ ↦ Real.rpow t r) * jbCfc a (fun t : ℝ ↦ Real.rpow t s) :=
    jbCfc_mul a hr hs
  rw [← hmul, jbCfc_apply_of_continuousOn a hrs, jbCfc_apply_of_continuousOn a (hr.mul hs)]
  congr 1
  ext t
  exact Real.rpow_add (hsp t.2) r s

/-- Product rule $a^{r + s} = a^r \circ a^s$ for positive $a \ge 0$ and $r, s \ge 0$. -/
theorem jbRpow_add_of_nonneg {a : A} (ha : IsJBPositive a) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    jbRpow a (r + s) = jbRpow a r * jbRpow a s := by
  have hsp := (isJBPositive_iff_jbSpectrum_subset_Ici a).mp ha
  unfold jbRpow
  have hcr := continuousOn_rpow_of_nonneg ha hr
  have hcs := continuousOn_rpow_of_nonneg ha hs
  have hcrs := continuousOn_rpow_of_nonneg ha (add_nonneg hr hs)
  have hmul : jbCfc a ((fun t : ℝ ↦ Real.rpow t r) * fun t : ℝ ↦ Real.rpow t s) =
      jbCfc a (fun t : ℝ ↦ Real.rpow t r) * jbCfc a (fun t : ℝ ↦ Real.rpow t s) :=
    jbCfc_mul a hcr hcs
  rw [← hmul, jbCfc_apply_of_continuousOn a hcrs, jbCfc_apply_of_continuousOn a (hcr.mul hcs)]
  congr 1
  ext t
  change (t : ℝ).rpow (r + s) = (t : ℝ).rpow r * (t : ℝ).rpow s
  rcases (hsp t.2).eq_or_lt with ht0 | ht_pos
  · rw [← ht0]
    rcases hr.eq_or_lt with rfl | hr_pos
    · simp
    · have hrs_pos : 0 < r + s := add_pos_of_pos_of_nonneg hr_pos hs
      simp [Real.zero_rpow hr_pos.ne', Real.zero_rpow hrs_pos.ne']
  · exact Real.rpow_add ht_pos r s

/-- Nested power rule $(a^r)^s = a^{r s}$ for strictly positive $a > 0$ and all
$r, s \in \mathbb{R}$. -/
theorem jbRpow_mul {a : A} (ha : IsJBPosInvertible a) (r s : ℝ) :
    jbRpow (jbRpow a r) s = jbRpow a (r * s) := by
  have hsp := (isJBPosInvertible_iff_jbSpectrum_subset_Ioi a).mp ha
  have hr := continuousOn_rpow_of_posInvertible ha r
  have hs := continuousOn_rpow_of_posInvertible (jbRpow_posInvertible ha r) s
  have hrs := continuousOn_rpow_of_posInvertible ha (r * s)
  have hs' : ContinuousOn (fun t : ℝ ↦ Real.rpow t s)
      ((fun t : ℝ ↦ Real.rpow t r) '' jbSpectrum a) := by
    rw [← jbSpectrum_jbCfc a hr]
    exact hs
  unfold jbRpow
  rw [jbCfc_comp a hr hs', jbCfc_apply_of_continuousOn a (hs'.comp hr (Set.mapsTo_image _ _)),
    jbCfc_apply_of_continuousOn a hrs]
  congr 1
  ext t
  exact (Real.rpow_mul (hsp t.2).le r s).symm

/-- Nested power rule $(a^r)^s = a^{r s}$ for positive $a \ge 0$ and $r, s \ge 0$. -/
theorem jbRpow_mul_of_nonneg {a : A} (ha : IsJBPositive a) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    jbRpow (jbRpow a r) s = jbRpow a (r * s) := by
  have hsp := (isJBPositive_iff_jbSpectrum_subset_Ici a).mp ha
  have hcr := continuousOn_rpow_of_nonneg ha hr
  have hcs := continuousOn_rpow_of_nonneg (jbRpow_nonneg ha hr) hs
  have hcrs := continuousOn_rpow_of_nonneg ha (mul_nonneg hr hs)
  have hcs' : ContinuousOn (fun t : ℝ ↦ Real.rpow t s)
      ((fun t : ℝ ↦ Real.rpow t r) '' jbSpectrum a) := by
    rw [← jbSpectrum_jbCfc a hcr]
    exact hcs
  unfold jbRpow
  rw [jbCfc_comp a hcr hcs', jbCfc_apply_of_continuousOn a (hcs'.comp hcr (Set.mapsTo_image _ _)),
    jbCfc_apply_of_continuousOn a hcrs]
  congr 1
  ext t
  exact (Real.rpow_mul (hsp t.2) r s).symm

/-- Jordan inverse of a real power $(a^r)^{-1} = a^{-r}$ for strictly positive $a > 0$. -/
theorem jbRpow_inv {a : A} (ha : IsJBPosInvertible a) (r : ℝ) :
    (jbRpow_posInvertible ha r).isJordanInvertible.inv = jbRpow a (-r) := by
  have hmul : jbRpow a r * jbRpow a (-r) = 1 := by
    rw [← jbRpow_add ha r (-r), add_neg_cancel, jbRpow_zero]
  have hsq : (jbRpow a r * jbRpow a r) * jbRpow a (-r) = jbRpow a r := by
    have hassoc : (jbRpow a r * jbRpow a r) * jbRpow a (-r) =
        jbRpow a r * (jbRpow a r * jbRpow a (-r)) :=
      singleGenSubalgebra_mul_assoc (jbRpow_mem_singleGenSubalgebra a r)
        (jbRpow_mem_singleGenSubalgebra a r) (jbRpow_mem_singleGenSubalgebra a (-r))
    rw [hassoc, hmul, mul_one]
  have hinv : IsJordanInverse ℝ (jbRpow a r) (jbRpow a (-r)) :=
    (isJordanInverse_iff_mul_eq_one_and_sq_mul_eq_self _ _).mpr ⟨hmul, hsq⟩
  exact (jbRpow_posInvertible ha r).isJordanInvertible.isJordanInverse_inv.unique hinv

/-- Commutation of Jordan inverse with real powers $(a^r)^{-1} = (a^{-1})^r$ for $a > 0$. -/
theorem jbRpow_inv_eq_inv_jbRpow {a : A} (ha : IsJBPosInvertible a) (r : ℝ) :
    (jbRpow_posInvertible ha r).isJordanInvertible.inv =
      jbRpow ha.isJordanInvertible.inv r := by
  rw [jbRpow_inv ha r, ← jbRpow_neg_one ha, jbRpow_mul ha (-1) r, neg_one_mul]

/-- Quadratic operator action on real powers $U_{a^r}(a^s) = a^{2 r + s}$ for $a > 0$. -/
theorem quadOp_jbRpow_apply_jbRpow {a : A} (ha : IsJBPosInvertible a) (r s : ℝ) :
    quadOp ℝ (jbRpow a r) (jbRpow a s) = jbRpow a (2 * r + s) := by
  rw [quadOp_apply]
  have hassoc : (jbRpow a r * jbRpow a r) * jbRpow a s =
      jbRpow a r * (jbRpow a r * jbRpow a s) :=
    singleGenSubalgebra_mul_assoc (jbRpow_mem_singleGenSubalgebra a r)
      (jbRpow_mem_singleGenSubalgebra a r) (jbRpow_mem_singleGenSubalgebra a s)
  rw [hassoc, ← jbRpow_add ha r s, ← jbRpow_add ha r (r + s), two_smul, add_sub_cancel_right,
    two_mul, add_assoc]

/-- Quadratic square identity $U_{a^{1/2}}(1) = a$ for strictly positive $a > 0$. -/
theorem quadOp_jbRpow_half_one {a : A} (ha : IsJBPosInvertible a) :
    quadOp ℝ (jbRpow a (1 / 2)) 1 = a := by
  have h1 : (1 : A) = jbRpow a 0 := (jbRpow_zero a).symm
  rw [h1, quadOp_jbRpow_apply_jbRpow ha (1 / 2) 0]
  have heq : 2 * ((1 : ℝ) / 2) + 0 = 1 := by ring
  rw [heq, jbRpow_one ha.isJBPositive]

/-- Quadratic cancellation identity $U_{a^{-1/2}}(a) = 1$ for strictly positive $a > 0$. -/
theorem quadOp_jbRpow_neg_half_self {a : A} (ha : IsJBPosInvertible a) :
    quadOp ℝ (jbRpow a (-1 / 2)) a = 1 := by
  have ha1 : a = jbRpow a 1 := (jbRpow_one ha.isJBPositive).symm
  conv_lhs => arg 2; rw [ha1]
  rw [quadOp_jbRpow_apply_jbRpow ha (-1 / 2) 1]
  have heq : 2 * ((-1 : ℝ) / 2) + 1 = 0 := by ring
  rw [heq, jbRpow_zero]

private lemma quadOp_jbRpow_half_neg_half {a : A} (ha : IsJBPosInvertible a) (z : A) :
    quadOp ℝ (jbRpow a (1 / 2)) (quadOp ℝ (jbRpow a (-1 / 2)) z) = z := by
  let ha_half : IsJBPosInvertible (jbRpow a (1 / 2)) := jbRpow_posInvertible ha (1 / 2)
  have hinv_half : ha_half.isJordanInvertible.inv = jbRpow a (-1 / 2) := by
    rw [jbRpow_inv ha (1 / 2)]
    congr 1; ring
  rw [← hinv_half, ← _root_.mul_apply_eq_comp,
    ha_half.isJordanInvertible.quadOp_mul_quadOp_inv]
  rfl

end RealPowers

/-! ### Operator monotonicity, concavity, convexity, and inversion -/

section OperatorConvexity

variable {A : Type*} [JBAlgebra A] [Nontrivial A]

/-- A map $f : A \to A$ is *operator monotone* on $S \subseteq A$ if
$a \le b \implies f(a) \le f(b)$ for all $a, b \in S$. -/
def IsOperatorMonotoneOn (f : A → A) (S : Set A) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≤ b → f a ≤ f b

/-- Unfolding characterization of `CommJordan.IsOperatorMonotoneOn`. -/
theorem isOperatorMonotoneOn_iff {f : A → A} {S : Set A} :
    IsOperatorMonotoneOn f S ↔ ∀ a ∈ S, ∀ b ∈ S, a ≤ b → f a ≤ f b := by
  unfold IsOperatorMonotoneOn; rfl

/-- A map $f : A \to A$ is *operator concave* on $S \subseteq A$ if
$(1 - t) f(a) + t f(b) \le f((1 - t) a + t b)$ for all $a, b \in S$ and $t \in [0, 1]$. -/
def IsOperatorConcaveOn (f : A → A) (S : Set A) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    (1 - t) • f a + t • f b ≤ f ((1 - t) • a + t • b)

/-- Unfolding characterization of `CommJordan.IsOperatorConcaveOn`. -/
theorem isOperatorConcaveOn_iff {f : A → A} {S : Set A} :
    IsOperatorConcaveOn f S ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) • f a + t • f b ≤ f ((1 - t) • a + t • b) := by
  unfold IsOperatorConcaveOn; rfl

/-- A map $f : A \to A$ is *operator convex* on $S \subseteq A$ if
$f((1 - t) a + t b) \le (1 - t) f(a) + t f(b)$ for all $a, b \in S$ and $t \in [0, 1]$. -/
def IsOperatorConvexOn (f : A → A) (S : Set A) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    f ((1 - t) • a + t • b) ≤ (1 - t) • f a + t • f b

/-- Unfolding characterization of `CommJordan.IsOperatorConvexOn`. -/
theorem isOperatorConvexOn_iff {f : A → A} {S : Set A} :
    IsOperatorConvexOn f S ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f ((1 - t) • a + t • b) ≤ (1 - t) • f a + t • f b := by
  unfold IsOperatorConvexOn; rfl

/-- Equivalence between operator convexity of $f$ and operator concavity of $-f$. -/
theorem isOperatorConvexOn_iff_neg_concave {f : A → A} {S : Set A} :
    IsOperatorConvexOn f S ↔ IsOperatorConcaveOn (fun a ↦ -f a) S := by
  refine ⟨fun h a ha b hb t ht ↦ ?_, fun h a ha b hb t ht ↦ ?_⟩
  · have hle := h a ha b hb t ht
    rw [le_iff_isJBPositive_sub] at hle ⊢
    have heq : -f ((1 - t) • a + t • b) - ((1 - t) • (-f a) + t • (-f b)) =
        (1 - t) • f a + t • f b - f ((1 - t) • a + t • b) := by
      simp only [smul_neg]; abel
    rwa [heq]
  · have hle := h a ha b hb t ht
    rw [le_iff_isJBPositive_sub] at hle ⊢
    have heq : (1 - t) • f a + t • f b - f ((1 - t) • a + t • b) =
        -f ((1 - t) • a + t • b) - ((1 - t) • (-f a) + t • (-f b)) := by
      simp only [smul_neg]; abel
    rwa [heq]

/-- Pointwise addition preserves operator convexity. -/
theorem IsOperatorConvexOn.add {f g : A → A} {S : Set A}
    (hf : IsOperatorConvexOn f S) (hg : IsOperatorConvexOn g S) :
    IsOperatorConvexOn (fun a ↦ f a + g a) S := by
  intro a ha b hb t ht
  have h1 := hf a ha b hb t ht
  have h2 := hg a ha b hb t ht
  have hsum : (1 - t) • (f a + g a) + t • (f b + g b) =
      ((1 - t) • f a + t • f b) + ((1 - t) • g a + t • g b) := by
    simp only [smul_add]; abel
  rw [hsum]
  exact add_le_add h1 h2

/-- Multiplication by a nonnegative scalar preserves operator convexity. -/
theorem IsOperatorConvexOn.smul {c : ℝ} (hc : 0 ≤ c) {f : A → A} {S : Set A}
    (hf : IsOperatorConvexOn f S) :
    IsOperatorConvexOn (fun a ↦ c • f a) S := by
  intro a ha b hb t ht
  rw [le_iff_isJBPositive_sub]
  have heq : ((1 - t) • (c • f a) + t • (c • f b)) - c • f ((1 - t) • a + t • b) =
      c • (((1 - t) • f a + t • f b) - f ((1 - t) • a + t • b)) := by
    simp only [smul_sub, smul_add, smul_smul, mul_comm c]
  rw [heq]
  exact isJBPositive_smul hc ((le_iff_isJBPositive_sub _ _).mp (hf a ha b hb t ht))

omit [Nontrivial A] in
/-- Jordan inverse of a quadratic image $(U_a(b))^{-1} = U_{a^{-1}}(b^{-1})$ for
Jordan-invertible $a, b \in A$. -/
theorem isJordanInvertible_quadOp_inv {a b : A}
    (ha : IsJordanInvertible ℝ a) (hb : IsJordanInvertible ℝ b) :
    ((isJordanInvertible_quadOp_iff ℝ a b).mpr ⟨ha, hb⟩).inv =
      quadOp ℝ ha.inv hb.inv :=
  ((isJordanInvertible_quadOp_iff ℝ a b).mpr ⟨ha, hb⟩).isJordanInverse_inv.unique
    (ha.isJordanInverse_inv.quadOp hb.isJordanInverse_inv)

/-- Order anti-monotonicity of Jordan inversion on strictly positive elements:
$0 < a \le b \implies b^{-1} \le a^{-1}$. -/
theorem inv_anti_of_posInvertible {a b : A}
    (ha : IsJBPosInvertible a) (hb : IsJBPosInvertible b) (hab : a ≤ b) :
    hb.isJordanInvertible.inv ≤ ha.isJordanInvertible.inv := by
  let ha_half : IsJBPosInvertible (jbRpow a (1 / 2)) := jbRpow_posInvertible ha (1 / 2)
  let ha_nhalf : IsJBPosInvertible (jbRpow a (-1 / 2)) := jbRpow_posInvertible ha (-1 / 2)
  let x : A := quadOp ℝ (jbRpow a (-1 / 2)) b
  have hx : IsJBPosInvertible x := quadOp_posInvertible ha_nhalf.isJordanInvertible hb
  have h1_le_x : (1 : A) ≤ x := by
    rw [le_iff_isJBPositive_sub]
    have heq : x - (1 : A) = quadOp ℝ (jbRpow a (-1 / 2)) (b - a) := by
      dsimp [x]
      rw [map_sub, quadOp_jbRpow_neg_half_self ha]
    rw [heq]
    exact quadOp_nonneg _ hab
  have hxinv_le_1 : hx.isJordanInvertible.inv ≤ (1 : A) := by
    have hsp := (isJBPositive_iff_jbSpectrum_subset_Ici (x - 1)).mp h1_le_x
    have hsp_x : jbSpectrum x ⊆ Set.Ici 1 := by
      have heq_sub : x - (1 : A) = jbCfc x (id - fun _ : ℝ ↦ (1 : ℝ)) := by
        rw [jbCfc_sub_eq_sub x continuousOn_id continuousOn_const, jbCfc_id, jbCfc_const_eq_smul,
          one_smul]
      rw [heq_sub, jbSpectrum_jbCfc x (continuousOn_id.sub continuousOn_const)] at hsp
      intro t ht
      have hge : 0 ≤ t - 1 := hsp ⟨t, ht, rfl⟩
      exact Set.mem_Ici.mpr (by linarith)
    rw [le_iff_isJBPositive_sub, ← jbRpow_neg_one hx]
    have heq : (1 : A) - jbRpow x (-1) =
        jbCfc x ((fun _ : ℝ ↦ (1 : ℝ)) - fun t : ℝ ↦ Real.rpow t (-1 : ℝ)) := by
      rw [jbCfc_sub_eq_sub x continuousOn_const (continuousOn_rpow_of_posInvertible hx (-1)),
        jbCfc_one]
      rfl
    rw [heq]
    refine isJBPositive_of_jbCfc x
      (continuousOn_const.sub (continuousOn_rpow_of_posInvertible hx (-1))) fun t ht ↦ ?_
    have ht1 : 1 ≤ t := hsp_x ht
    change 0 ≤ 1 - t ^ (-1 : ℝ)
    rw [Real.rpow_neg_one]
    have hinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
    linarith
  have hb_eq : b = quadOp ℝ (jbRpow a (1 / 2)) x :=
    (quadOp_jbRpow_half_neg_half ha b).symm
  have hbinv_eq : hb.isJordanInvertible.inv =
      quadOp ℝ (jbRpow a (-1 / 2)) hx.isJordanInvertible.inv := by
    have hinv_half : ha_half.isJordanInvertible.inv = jbRpow a (-1 / 2) := by
      rw [jbRpow_inv ha (1 / 2)]
      congr 1; ring
    have h := isJordanInvertible_quadOp_inv ha_half.isJordanInvertible hx.isJordanInvertible
    rw [hinv_half] at h
    have h_uniq : ((isJordanInvertible_quadOp_iff ℝ (jbRpow a (1 / 2)) x).mpr
        ⟨ha_half.isJordanInvertible, hx.isJordanInvertible⟩).inv =
        hb.isJordanInvertible.inv := by
      have h1 := ((isJordanInvertible_quadOp_iff ℝ (jbRpow a (1 / 2)) x).mpr
        ⟨ha_half.isJordanInvertible, hx.isJordanInvertible⟩).isJordanInverse_inv
      have h2 : IsJordanInverse ℝ (quadOp ℝ (jbRpow a (1 / 2)) x) hb.isJordanInvertible.inv :=
        hb_eq ▸ hb.isJordanInvertible.isJordanInverse_inv
      exact h1.unique h2
    rw [← h_uniq, h]
  rw [le_iff_isJBPositive_sub, hbinv_eq]
  have heq_final : ha.isJordanInvertible.inv -
      quadOp ℝ (jbRpow a (-1 / 2)) hx.isJordanInvertible.inv =
      quadOp ℝ (jbRpow a (-1 / 2)) ((1 : A) - hx.isJordanInvertible.inv) := by
    rw [map_sub]
    congr 1
    have h1 : (1 : A) = jbRpow a 0 := (jbRpow_zero a).symm
    rw [h1, quadOp_jbRpow_apply_jbRpow ha (-1 / 2) 0, ← jbRpow_neg_one ha]
    congr 1; ring
  rw [heq_final]
  exact quadOp_nonneg _ ((le_iff_isJBPositive_sub _ _).mp hxinv_le_1)

/-- Operator convexity of Jordan inversion $a \mapsto a^{-1}$ on the strictly positive cone
$A_+^\times = \{a \in A \mid a > 0\}$. -/
theorem isOperatorConvexOn_inv :
    IsOperatorConvexOn
      (fun a : A ↦ @dite _ (IsJBPosInvertible a) (Classical.propDecidable _)
        (fun h ↦ h.isJordanInvertible.inv) (fun _ ↦ 0))
      {a : A | IsJBPosInvertible a} := by
  intro a ha b hb t ht
  dsimp only
  have hda : (@dite _ (IsJBPosInvertible a) (Classical.propDecidable _)
      (fun h ↦ h.isJordanInvertible.inv) (fun _ ↦ 0)) = ha.isJordanInvertible.inv :=
    dite_eq_left (ha : IsJBPosInvertible a)
  have hdb : (@dite _ (IsJBPosInvertible b) (Classical.propDecidable _)
      (fun h ↦ h.isJordanInvertible.inv) (fun _ ↦ 0)) = hb.isJordanInvertible.inv :=
    dite_eq_left (hb : IsJBPosInvertible b)
  rw [hda, hdb]
  rcases ht.1.eq_or_lt with rfl | ht0
  · have h0 : (1 - (0 : ℝ)) • a + (0 : ℝ) • b = a := by simp
    rw [h0, hda]
    simp only [sub_zero, one_smul, zero_smul, add_zero, le_refl]
  rcases ht.2.eq_or_lt with rfl | ht1
  · have h1 : (1 - (1 : ℝ)) • a + (1 : ℝ) • b = b := by simp
    rw [h1, hdb]
    simp only [sub_self, zero_smul, one_smul, zero_add, le_refl]
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let ha_half : IsJBPosInvertible (jbRpow a (1 / 2)) := jbRpow_posInvertible ha (1 / 2)
  let ha_nhalf : IsJBPosInvertible (jbRpow a (-1 / 2)) := jbRpow_posInvertible ha (-1 / 2)
  let x : A := quadOp ℝ (jbRpow a (-1 / 2)) b
  have hx : IsJBPosInvertible x := quadOp_posInvertible ha_nhalf.isJordanInvertible hb
  let y : A := (1 - t) • (1 : A) + t • x
  have hy : IsJBPosInvertible y := by
    obtain ⟨c, hc, hc_le⟩ := hx.exists_pos_smul_one_le
    let δ : ℝ := (1 - t) + t * c
    have hδ : 0 < δ := by positivity
    have hδ_le : δ • (1 : A) ≤ y := by
      have heq : y - δ • (1 : A) = t • (x - c • (1 : A)) := by
        dsimp [y, δ]; rw [add_smul, mul_smul, smul_sub]; abel
      rw [le_iff_isJBPositive_sub, heq]
      exact isJBPositive_smul ht0.le hc_le
    exact isJBPosInvertible_of_pos_smul_one_le hδ hδ_le
  have hb_eq : b = quadOp ℝ (jbRpow a (1 / 2)) x :=
    (quadOp_jbRpow_half_neg_half ha b).symm
  have hcomb : (1 - t) • a + t • b = quadOp ℝ (jbRpow a (1 / 2)) y := by
    have ha_eq : a = quadOp ℝ (jbRpow a (1 / 2)) (1 : A) := (quadOp_jbRpow_half_one ha).symm
    dsimp [y]
    rw [map_add, map_smul, map_smul, ← ha_eq, ← hb_eq]
  have hcomb_pos : IsJBPosInvertible ((1 - t) • a + t • b) := by
    rw [hcomb]
    exact quadOp_posInvertible ha_half.isJordanInvertible hy
  rw [dite_eq_left hcomb_pos]
  have hinv_half : ha_half.isJordanInvertible.inv = jbRpow a (-1 / 2) := by
    rw [jbRpow_inv ha (1 / 2)]
    congr 1; ring
  have hlhs_inv : hcomb_pos.isJordanInvertible.inv =
      quadOp ℝ (jbRpow a (-1 / 2)) hy.isJordanInvertible.inv := by
    have h := isJordanInvertible_quadOp_inv ha_half.isJordanInvertible hy.isJordanInvertible
    rw [hinv_half] at h
    have h_uniq : ((isJordanInvertible_quadOp_iff ℝ (jbRpow a (1 / 2)) y).mpr
        ⟨ha_half.isJordanInvertible, hy.isJordanInvertible⟩).inv =
        hcomb_pos.isJordanInvertible.inv := by
      have h1 := ((isJordanInvertible_quadOp_iff ℝ (jbRpow a (1 / 2)) y).mpr
        ⟨ha_half.isJordanInvertible, hy.isJordanInvertible⟩).isJordanInverse_inv
      have h2 : IsJordanInverse ℝ (quadOp ℝ (jbRpow a (1 / 2)) y)
          hcomb_pos.isJordanInvertible.inv :=
        hcomb ▸ hcomb_pos.isJordanInvertible.isJordanInverse_inv
      exact h1.unique h2
    rw [← h_uniq, h]
  have hrhs_inv : (1 - t) • ha.isJordanInvertible.inv + t • hb.isJordanInvertible.inv =
      quadOp ℝ (jbRpow a (-1 / 2)) ((1 - t) • (1 : A) + t • hx.isJordanInvertible.inv) := by
    have hainv_eq : ha.isJordanInvertible.inv = quadOp ℝ (jbRpow a (-1 / 2)) (1 : A) := by
      have h1 : (1 : A) = jbRpow a 0 := (jbRpow_zero a).symm
      rw [h1, quadOp_jbRpow_apply_jbRpow ha (-1 / 2) 0, ← jbRpow_neg_one ha]
      congr 1; ring
    have hbinv_eq : hb.isJordanInvertible.inv =
        quadOp ℝ (jbRpow a (-1 / 2)) hx.isJordanInvertible.inv := by
      have h := isJordanInvertible_quadOp_inv ha_half.isJordanInvertible hx.isJordanInvertible
      rw [hinv_half] at h
      have h_uniq : ((isJordanInvertible_quadOp_iff ℝ (jbRpow a (1 / 2)) x).mpr
          ⟨ha_half.isJordanInvertible, hx.isJordanInvertible⟩).inv =
          hb.isJordanInvertible.inv := by
        have h1 := ((isJordanInvertible_quadOp_iff ℝ (jbRpow a (1 / 2)) x).mpr
          ⟨ha_half.isJordanInvertible, hx.isJordanInvertible⟩).isJordanInverse_inv
        have h2 : IsJordanInverse ℝ (quadOp ℝ (jbRpow a (1 / 2)) x) hb.isJordanInvertible.inv :=
          hb_eq ▸ hb.isJordanInvertible.isJordanInverse_inv
        exact h1.unique h2
      rw [← h_uniq, h]
    rw [map_add, map_smul, map_smul, ← hainv_eq, ← hbinv_eq]
  rw [le_iff_isJBPositive_sub, hlhs_inv, hrhs_inv, ← map_sub]
  refine quadOp_nonneg _ ?_
  have hsp_x := (isJBPosInvertible_iff_jbSpectrum_subset_Ioi x).mp hx
  have hcont_inv_x : ContinuousOn (fun s : ℝ ↦ s⁻¹) (jbSpectrum x) :=
    ContinuousOn.inv₀ continuousOn_id fun s hs ↦ (hsp_x hs).ne'
  have h_inv_x : hx.isJordanInvertible.inv = jbCfc x (fun s : ℝ ↦ s⁻¹) := by
    rw [← jbRpow_neg_one hx]
    unfold jbRpow
    rw [jbCfc_apply_of_continuousOn x (continuousOn_rpow_of_posInvertible hx (-1)),
      jbCfc_apply_of_continuousOn x hcont_inv_x]
    congr 1; ext s; exact Real.rpow_neg_one s.1
  have hy_cfc : y = jbCfc x (fun s : ℝ ↦ (1 - t) + t * s) := by
    dsimp [y]
    have hts : jbCfc x (fun s : ℝ ↦ t * s) = t • x := by
      have hm := jbCfc_smul x t (f := id) continuousOn_id
      simpa [jbCfc_id] using hm
    have hadd : jbCfc x ((fun _ : ℝ ↦ 1 - t) + fun s : ℝ ↦ t * s) =
        jbCfc x (fun _ : ℝ ↦ 1 - t) + jbCfc x (fun s : ℝ ↦ t * s) :=
      jbCfc_add x continuousOn_const (continuousOn_const.mul continuousOn_id)
    rw [← jbCfc_const_eq_smul x (1 - t), ← hts, ← hadd]; rfl
  have hy_inv_cfc : hy.isJordanInvertible.inv = jbCfc x (fun s : ℝ ↦ ((1 - t) + t * s)⁻¹) := by
    have hpos_den : ∀ s ∈ jbSpectrum x, (1 - t) + t * s ≠ 0 := fun s hs ↦
      (add_pos h1t (mul_pos ht0 (hsp_x hs))).ne'
    have hcont1 : ContinuousOn (fun s : ℝ ↦ (1 - t) + t * s) (jbSpectrum x) :=
      continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    have hcont2 : ContinuousOn (fun s : ℝ ↦ ((1 - t) + t * s)⁻¹) (jbSpectrum x) :=
      hcont1.inv₀ hpos_den
    have hmul_y : y * jbCfc x (fun s : ℝ ↦ ((1 - t) + t * s)⁻¹) = 1 := by
      have hmul_cfc : jbCfc x ((fun s : ℝ ↦ (1 - t) + t * s) * fun s : ℝ ↦ ((1 - t) + t * s)⁻¹) =
          jbCfc x (fun s : ℝ ↦ (1 - t) + t * s) * jbCfc x (fun s : ℝ ↦ ((1 - t) + t * s)⁻¹) :=
        jbCfc_mul x hcont1 hcont2
      rw [hy_cfc, ← hmul_cfc, jbCfc_apply_of_continuousOn x (hcont1.mul hcont2)]
      have h1 : (⟨(jbSpectrum x).domRestrict
          ((fun s : ℝ ↦ (1 - t) + t * s) * fun s : ℝ ↦ ((1 - t) + t * s)⁻¹),
          (hcont1.mul hcont2).domRestrict⟩ : C(jbSpectrum x, ℝ)) = 1 := by
        ext s; exact mul_inv_cancel₀ (hpos_den s.1 s.2)
      rw [h1, jbCfcHom_one]
    have hsq_y : (y * y) * jbCfc x (fun s : ℝ ↦ ((1 - t) + t * s)⁻¹) = y := by
      have hy_mem : y ∈ singleGenSubalgebra x := by
        rw [hy_cfc]; exact jbCfc_mem_singleGenSubalgebra x _
      have hinv_mem : jbCfc x (fun s : ℝ ↦ ((1 - t) + t * s)⁻¹) ∈ singleGenSubalgebra x :=
        jbCfc_mem_singleGenSubalgebra x _
      rw [singleGenSubalgebra_mul_assoc hy_mem hy_mem hinv_mem, hmul_y, mul_one]
    have hinv_y : IsJordanInverse ℝ y (jbCfc x (fun s : ℝ ↦ ((1 - t) + t * s)⁻¹)) :=
      (isJordanInverse_iff_mul_eq_one_and_sq_mul_eq_self _ _).mpr ⟨hmul_y, hsq_y⟩
    exact hy.isJordanInvertible.isJordanInverse_inv.unique hinv_y
  have hcont1 : ContinuousOn (fun s : ℝ ↦ (1 - t) + t * s⁻¹) (jbSpectrum x) :=
    continuousOn_const.add (continuousOn_const.mul hcont_inv_x)
  have hcont2 : ContinuousOn (fun s : ℝ ↦ ((1 - t) + t * s)⁻¹) (jbSpectrum x) :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀ fun s hs ↦
      (add_pos h1t (mul_pos ht0 (hsp_x hs))).ne'
  have hleft_cfc : (1 - t) • (1 : A) + t • hx.isJordanInvertible.inv =
      jbCfc x (fun s : ℝ ↦ (1 - t) + t * s⁻¹) := by
    have ht_inv : jbCfc x (fun s : ℝ ↦ t * s⁻¹) = t • hx.isJordanInvertible.inv := by
      have hm := jbCfc_smul x t (f := fun s : ℝ ↦ s⁻¹) hcont_inv_x
      rw [← h_inv_x] at hm; exact hm
    have hadd : jbCfc x ((fun _ : ℝ ↦ 1 - t) + fun s : ℝ ↦ t * s⁻¹) =
        jbCfc x (fun _ : ℝ ↦ 1 - t) + jbCfc x (fun s : ℝ ↦ t * s⁻¹) :=
      jbCfc_add x continuousOn_const (continuousOn_const.mul hcont_inv_x)
    rw [← jbCfc_const_eq_smul x (1 - t), ← ht_inv, ← hadd]; rfl
  rw [hleft_cfc, hy_inv_cfc, ← jbCfc_sub_eq_sub x hcont1 hcont2]
  refine isJBPositive_of_jbCfc x (hcont1.sub hcont2) fun s hs ↦ ?_
  have hs0 : 0 < s := hsp_x hs
  have hden : 0 < s * ((1 - t) + t * s) := mul_pos hs0 (add_pos h1t (mul_pos ht0 hs0))
  have hid : ((1 - t) + t * s⁻¹) - ((1 - t) + t * s)⁻¹ =
      t * (1 - t) * (s - 1) ^ 2 / (s * ((1 - t) + t * s)) := by
    have hne1 : s ≠ 0 := hs0.ne'
    have hne2 : (1 - t) + t * s ≠ 0 := (add_pos h1t (mul_pos ht0 hs0)).ne'
    field_simp; ring
  change 0 ≤ ((1 - t) + t * s⁻¹) - ((1 - t) + t * s)⁻¹
  rw [hid]
  positivity

end OperatorConvexity

/-! ### Integral representations and operator convexity/concavity of fractional powers -/

section FractionalPowers

variable {A : Type*} [JBAlgebra A] [Nontrivial A]

private lemma isJBPosInvertible_smul_one_add {t : ℝ} (ht : 0 < t) {a : A} (ha : IsJBPositive a) :
    IsJBPosInvertible (t • (1 : A) + a) := by
  have hle : t • (1 : A) ≤ t • (1 : A) + a := by
    rw [le_iff_isJBPositive_sub, add_sub_cancel_left]
    exact ha
  exact isJBPosInvertible_of_pos_smul_one_le ht hle

private noncomputable def resolventAdd {t : ℝ} (ht : 0 < t) {a : A} (ha : IsJBPositive a) : A :=
  (isJBPosInvertible_smul_one_add ht ha).isJordanInvertible.inv

private lemma resolventAdd_eq_jbCfc {t : ℝ} (ht : 0 < t) {a : A} (ha : IsJBPositive a) :
    resolventAdd ht ha = jbCfc a (fun s : ℝ ↦ (t + s)⁻¹) := by
  have hsp := (isJBPositive_iff_jbSpectrum_subset_Ici a).mp ha
  have hden : ∀ s ∈ jbSpectrum a, t + s ≠ 0 := fun s hs ↦
    (add_pos_of_pos_of_nonneg ht (hsp hs)).ne'
  have hcont1 : ContinuousOn (fun s : ℝ ↦ t + s) (jbSpectrum a) :=
    continuousOn_const.add continuousOn_id
  have hcont2 : ContinuousOn (fun s : ℝ ↦ (t + s)⁻¹) (jbSpectrum a) := hcont1.inv₀ hden
  have hta_cfc : t • (1 : A) + a = jbCfc a (fun s : ℝ ↦ t + s) := by
    calc
      t • (1 : A) + a = jbCfc a (fun _ : ℝ ↦ t) + jbCfc a id := by
        rw [jbCfc_const_eq_smul, jbCfc_id]
      _ = jbCfc a ((fun _ : ℝ ↦ t) + id) :=
        (jbCfc_add a continuousOn_const continuousOn_id).symm
  have hmul : (t • (1 : A) + a) * jbCfc a (fun s : ℝ ↦ (t + s)⁻¹) = 1 := by
    have hmul_cfc : jbCfc a ((fun s : ℝ ↦ t + s) * fun s : ℝ ↦ (t + s)⁻¹) =
        jbCfc a (fun s : ℝ ↦ t + s) * jbCfc a (fun s : ℝ ↦ (t + s)⁻¹) :=
      jbCfc_mul a hcont1 hcont2
    rw [hta_cfc, ← hmul_cfc, jbCfc_apply_of_continuousOn a (hcont1.mul hcont2)]
    have h1 : (⟨(jbSpectrum a).domRestrict ((fun s : ℝ ↦ t + s) * fun s : ℝ ↦ (t + s)⁻¹),
        (hcont1.mul hcont2).domRestrict⟩ : C(jbSpectrum a, ℝ)) = 1 := by
      ext s; exact mul_inv_cancel₀ (hden s.1 s.2)
    rw [h1, jbCfcHom_one]
  have hsq : ((t • (1 : A) + a) * (t • (1 : A) + a)) *
      jbCfc a (fun s : ℝ ↦ (t + s)⁻¹) = t • (1 : A) + a := by
    have hmem1 : t • (1 : A) + a ∈ singleGenSubalgebra a := by
      rw [hta_cfc]; exact jbCfc_mem_singleGenSubalgebra a _
    have hmem2 : jbCfc a (fun s : ℝ ↦ (t + s)⁻¹) ∈ singleGenSubalgebra a :=
      jbCfc_mem_singleGenSubalgebra a _
    rw [singleGenSubalgebra_mul_assoc hmem1 hmem1 hmem2, hmul, mul_one]
  have hinv : IsJordanInverse ℝ (t • (1 : A) + a) (jbCfc a (fun s : ℝ ↦ (t + s)⁻¹)) :=
    (isJordanInverse_iff_mul_eq_one_and_sq_mul_eq_self _ _).mpr ⟨hmul, hsq⟩
  exact (isJBPosInvertible_smul_one_add ht ha).isJordanInvertible.isJordanInverse_inv.unique hinv

private lemma isOperatorConvexOn_resolventAdd {t : ℝ} (ht : 0 < t) :
    IsOperatorConvexOn
      (fun a : A ↦ @dite _ (IsJBPositive a) (Classical.propDecidable _)
        (fun ha ↦ resolventAdd ht ha) (fun _ ↦ 0))
      {a : A | IsJBPositive a} := by
  intro a ha b hb lam hlam
  have hcomb : IsJBPositive ((1 - lam) • a + lam • b) :=
    isJBPositive_add (isJBPositive_smul (sub_nonneg.mpr hlam.2) ha)
      (isJBPositive_smul hlam.1 hb)
  dsimp only
  have hda : (@dite _ (IsJBPositive a) (Classical.propDecidable _)
      (fun h ↦ resolventAdd ht h) (fun _ ↦ 0)) = resolventAdd ht ha :=
    dite_eq_left (ha : IsJBPositive a)
  have hdb : (@dite _ (IsJBPositive b) (Classical.propDecidable _)
      (fun h ↦ resolventAdd ht h) (fun _ ↦ 0)) = resolventAdd ht hb :=
    dite_eq_left (hb : IsJBPositive b)
  have hdcomb : (@dite _ (IsJBPositive ((1 - lam) • a + lam • b)) (Classical.propDecidable _)
      (fun h ↦ resolventAdd ht h) (fun _ ↦ 0)) = resolventAdd ht hcomb :=
    dite_eq_left hcomb
  rw [hda, hdb, hdcomb]
  have hta := isJBPosInvertible_smul_one_add ht ha
  have htb := isJBPosInvertible_smul_one_add ht hb
  have htab := isJBPosInvertible_smul_one_add ht hcomb
  have haff : t • (1 : A) + ((1 - lam) • a + lam • b) =
      (1 - lam) • (t • (1 : A) + a) + lam • (t • (1 : A) + b) := by
    have ht1 : (1 - lam) • (t • (1 : A)) + lam • (t • (1 : A)) = t • (1 : A) := by
      rw [← add_smul, sub_add_cancel, one_smul]
    rw [smul_add, smul_add]
    linear_combination (norm := abel) -ht1
  have hinv_conv := isOperatorConvexOn_inv (t • (1 : A) + a) hta (t • (1 : A) + b) htb lam hlam
  dsimp only at hinv_conv
  rw [dite_eq_left hta, dite_eq_left htb] at hinv_conv
  have hpos_aff : IsJBPosInvertible
      ((1 - lam) • (t • (1 : A) + a) + lam • (t • (1 : A) + b)) := by
    rwa [← haff]
  rw [dite_eq_left hpos_aff] at hinv_conv
  have huniq : htab.isJordanInvertible.inv = hpos_aff.isJordanInvertible.inv := by
    have h1 := htab.isJordanInvertible.isJordanInverse_inv
    have h2 : IsJordanInverse ℝ (t • (1 : A) + ((1 - lam) • a + lam • b))
        hpos_aff.isJordanInvertible.inv :=
      haff.symm ▸ hpos_aff.isJordanInvertible.isJordanInverse_inv
    exact h1.unique h2
  change htab.isJordanInvertible.inv ≤
    (1 - lam) • hta.isJordanInvertible.inv + lam • htb.isJordanInvertible.inv
  rw [huniq]
  exact hinv_conv

private lemma jbCfc_rpowIntegrand₁₂_eq {p t : ℝ} (ht : 0 < t) {a : A} (ha : IsJBPositive a) :
    jbCfc a (Real.rpowIntegrand₁₂ p t) =
      t ^ (p - 1) • (t⁻¹ • a + t • resolventAdd ht ha - 1) := by
  have hsp := (isJBPositive_iff_jbSpectrum_subset_Ici a).mp ha
  have hden : ∀ s ∈ jbSpectrum a, t + s ≠ 0 := fun s hs ↦
    (add_pos_of_pos_of_nonneg ht (hsp hs)).ne'
  have hcont_inv : ContinuousOn (fun s : ℝ ↦ (t + s)⁻¹) (jbSpectrum a) :=
    (continuousOn_const.add continuousOn_id).inv₀ hden
  have hcont_inner : ContinuousOn (fun s : ℝ ↦ t⁻¹ * s + t * (t + s)⁻¹ - 1) (jbSpectrum a) :=
    ((continuousOn_const.mul continuousOn_id).add
      (continuousOn_const.mul hcont_inv)).sub continuousOn_const
  have hfn_eq : Real.rpowIntegrand₁₂ p t =
      fun s : ℝ ↦ t ^ (p - 1) * (t⁻¹ * s + t * (t + s)⁻¹ - 1) := rfl
  rw [hfn_eq, jbCfc_smul a (t ^ (p - 1)) hcont_inner]
  congr 1
  have h1 : jbCfc a (fun s : ℝ ↦ t⁻¹ * s) = t⁻¹ • a := by
    have hm := jbCfc_smul a t⁻¹ (f := id) continuousOn_id
    simpa [jbCfc_id] using hm
  have h2 : jbCfc a (fun s : ℝ ↦ t * (t + s)⁻¹) = t • resolventAdd ht ha := by
    have hm := jbCfc_smul a t (f := fun s : ℝ ↦ (t + s)⁻¹) hcont_inv
    rw [← resolventAdd_eq_jbCfc ht ha] at hm
    exact hm
  have hadd1 : jbCfc a ((fun s : ℝ ↦ t⁻¹ * s) + fun s : ℝ ↦ t * (t + s)⁻¹) =
      jbCfc a (fun s : ℝ ↦ t⁻¹ * s) + jbCfc a (fun s : ℝ ↦ t * (t + s)⁻¹) :=
    jbCfc_add a (continuousOn_const.mul continuousOn_id) (continuousOn_const.mul hcont_inv)
  have hsub := jbCfc_sub_eq_sub a
    (f := fun s : ℝ ↦ t⁻¹ * s + t * (t + s)⁻¹) (g := fun _ : ℝ ↦ (1 : ℝ))
    ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hcont_inv))
    continuousOn_const
  change jbCfc a ((fun s : ℝ ↦ t⁻¹ * s + t * (t + s)⁻¹) - (fun _ : ℝ ↦ (1 : ℝ))) = _
  rw [hsub, jbCfc_one]
  change jbCfc a ((fun s : ℝ ↦ t⁻¹ * s) + fun s : ℝ ↦ t * (t + s)⁻¹) - 1 = _
  rw [hadd1, h1, h2]

private lemma jbCfc_rpowIntegrand₀₁_eq {p t : ℝ} (ht : 0 < t) {a : A} (ha : IsJBPositive a) :
    jbCfc a (Real.rpowIntegrand₀₁ p t) =
      t ^ p • (t⁻¹ • (1 : A) - resolventAdd ht ha) := by
  have hsp := (isJBPositive_iff_jbSpectrum_subset_Ici a).mp ha
  have hden : ∀ s ∈ jbSpectrum a, t + s ≠ 0 := fun s hs ↦
    (add_pos_of_pos_of_nonneg ht (hsp hs)).ne'
  have hcont_inv : ContinuousOn (fun s : ℝ ↦ (t + s)⁻¹) (jbSpectrum a) :=
    (continuousOn_const.add continuousOn_id).inv₀ hden
  have hcont_inner : ContinuousOn (fun s : ℝ ↦ t⁻¹ - (t + s)⁻¹) (jbSpectrum a) :=
    continuousOn_const.sub hcont_inv
  have hfn_eq : Real.rpowIntegrand₀₁ p t = fun s : ℝ ↦ t ^ p * (t⁻¹ - (t + s)⁻¹) := rfl
  rw [hfn_eq, jbCfc_smul a (t ^ p) hcont_inner]
  congr 1
  have hsub := jbCfc_sub_eq_sub a (f := fun _ : ℝ ↦ t⁻¹) (g := fun s : ℝ ↦ (t + s)⁻¹)
    continuousOn_const hcont_inv
  exact hsub.trans (by rw [jbCfc_const_eq_smul a t⁻¹, ← resolventAdd_eq_jbCfc ht ha])

private lemma jbCfc_setIntegral_Ioi {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {bound : ℝ → ℝ}
    {μ : Measure ℝ} {a : A}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ioi (0 : ℝ) ×ˢ jbSpectrum a))
    (hg_cont : ContinuousOn g (jbSpectrum a))
    (hbound_ge : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ s ∈ jbSpectrum a, |f t s| ≤ bound t)
    (hbound_int : IntegrableOn bound (Set.Ioi 0) μ)
    (hg_eq : ∀ s ∈ jbSpectrum a, g s = ∫ t in Set.Ioi 0, f t s ∂μ) :
    IntegrableOn (fun t : ℝ ↦ jbCfc a (f t)) (Set.Ioi 0) μ ∧
      jbCfc a g = ∫ t in Set.Ioi 0, jbCfc a (f t) ∂μ := by
  let F : ℝ → C(jbSpectrum a, ℝ) :=
    fun t ↦ ContinuousMap.mkD ((jbSpectrum a).domRestrict (f t)) 0
  have hf_t_cont : ∀ t ∈ Set.Ioi (0 : ℝ), ContinuousOn (f t) (jbSpectrum a) := by
    intro t ht
    have hmk : MapsTo (fun s : ℝ ↦ (t, s)) (jbSpectrum a) (Set.Ioi (0 : ℝ) ×ˢ jbSpectrum a) :=
      fun _ hs ↦ ⟨ht, hs⟩
    exact hf_cont.comp (Continuous.prodMk_right t).continuousOn hmk
  have hF_eq : ∀ (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)),
      F t = ⟨(jbSpectrum a).domRestrict (f t), (hf_t_cont t ht).domRestrict⟩ := by
    intro t ht
    ext s
    exact ContinuousMap.mkD_apply_of_continuousOn (hf_t_cont t ht)
  have hF_int : IntegrableOn F (Set.Ioi 0) μ := by
    refine ⟨ContinuousMap.aeStronglyMeasurable_restrict_mkD_restrict_of_uncurry
      measurableSet_Ioi f 0 hf_cont, ?_⟩
    refine ContinuousMap.hasFiniteIntegral_mkD_restrict_of_bound f 0 ?_ bound
      hbound_int.hasFiniteIntegral ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hf_t_cont t ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
      exact hbound_ge t ht s hs
  let L : C(jbSpectrum a, ℝ) →L[ℝ] A := (jbCfcHom a).toContinuousLinearMap
  have hLF_eq : (fun t ↦ L (F t)) =ᶠ[ae (μ.restrict (Set.Ioi 0))] fun t ↦ jbCfc a (f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change jbCfcHom a (F t) = jbCfc a (f t)
    rw [hF_eq t ht, ← jbCfc_apply_of_continuousOn a (hf_t_cont t ht)]
  have hint_A : IntegrableOn (fun t : ℝ ↦ jbCfc a (f t)) (Set.Ioi 0) μ :=
    (L.integrable_comp hF_int).congr hLF_eq
  have hF_int_eq : (∫ t in Set.Ioi 0, F t ∂μ) =
      ⟨(jbSpectrum a).domRestrict g, hg_cont.domRestrict⟩ := by
    ext s
    rw [ContinuousMap.integral_apply hF_int]
    have hpt : (fun t ↦ F t s) =ᶠ[ae (μ.restrict (Set.Ioi 0))] fun t ↦ f t s.1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact ContinuousMap.mkD_apply_of_continuousOn (hf_t_cont t ht)
    rw [integral_congr_ae hpt]
    exact (hg_eq s.1 s.2).symm
  have hint_val : jbCfc a g = ∫ t in Set.Ioi 0, jbCfc a (f t) ∂μ := by
    rw [jbCfc_apply_of_continuousOn a hg_cont, ← hF_int_eq]
    change L (∫ t in Set.Ioi 0, F t ∂μ) = ∫ t in Set.Ioi 0, jbCfc a (f t) ∂μ
    rw [← L.integral_comp_comm hF_int, integral_congr_ae hLF_eq]
  exact ⟨hint_A, hint_val⟩

private lemma isJBPositive_sub_integral_of_pointwise {μ : Measure ℝ}
    {f_lhs f_a f_b : ℝ → A} {c_a c_b : ℝ}
    (hint_lhs : IntegrableOn f_lhs (Set.Ioi 0) μ)
    (hint_a : IntegrableOn f_a (Set.Ioi 0) μ)
    (hint_b : IntegrableOn f_b (Set.Ioi 0) μ)
    (hpt : ∀ᵐ t ∂(μ.restrict (Set.Ioi 0)),
      IsJBPositive (f_lhs t - (c_a • f_a t + c_b • f_b t))) :
    IsJBPositive ((∫ t in Set.Ioi 0, f_lhs t ∂μ) -
      (c_a • (∫ t in Set.Ioi 0, f_a t ∂μ) + c_b • (∫ t in Set.Ioi 0, f_b t ∂μ))) := by
  have hint_diff : IntegrableOn
      (fun t : ℝ ↦ f_lhs t - (c_a • f_a t + c_b • f_b t)) (Set.Ioi 0) μ :=
    hint_lhs.sub ((hint_a.smul c_a).add (hint_b.smul c_b))
  have hsum : c_a • (∫ t in Set.Ioi 0, f_a t ∂μ) + c_b • (∫ t in Set.Ioi 0, f_b t ∂μ) =
      ∫ t in Set.Ioi 0, (c_a • f_a t + c_b • f_b t) ∂μ := by
    rw [← integral_smul, ← integral_smul]
    exact (integral_add (hint_a.smul c_a) (hint_b.smul c_b)).symm
  have hsub : ∫ t in Set.Ioi 0, (f_lhs t - (c_a • f_a t + c_b • f_b t)) ∂μ =
      (∫ t in Set.Ioi 0, f_lhs t ∂μ) - (∫ t in Set.Ioi 0, (c_a • f_a t + c_b • f_b t) ∂μ) :=
    integral_sub hint_lhs ((hint_a.smul c_a).add (hint_b.smul c_b))
  rw [hsum, ← hsub]
  exact FractionalEvolution.integral_mem_closed_convexCone (K := jbPositiveCone A)
    ⟨0, isJBPositive_zero⟩ isClosed_isJBPositive hint_diff hpt

private lemma isJBPositive_comb_sub_integral_of_pointwise {μ : Measure ℝ}
    {f_a f_b f_rhs : ℝ → A} {c_a c_b : ℝ}
    (hint_a : IntegrableOn f_a (Set.Ioi 0) μ)
    (hint_b : IntegrableOn f_b (Set.Ioi 0) μ)
    (hint_rhs : IntegrableOn f_rhs (Set.Ioi 0) μ)
    (hpt : ∀ᵐ t ∂(μ.restrict (Set.Ioi 0)),
      IsJBPositive ((c_a • f_a t + c_b • f_b t) - f_rhs t)) :
    IsJBPositive ((c_a • (∫ t in Set.Ioi 0, f_a t ∂μ) + c_b • (∫ t in Set.Ioi 0, f_b t ∂μ)) -
      (∫ t in Set.Ioi 0, f_rhs t ∂μ)) := by
  have hint_diff : IntegrableOn
      (fun t : ℝ ↦ (c_a • f_a t + c_b • f_b t) - f_rhs t) (Set.Ioi 0) μ :=
    ((hint_a.smul c_a).add (hint_b.smul c_b)).sub hint_rhs
  have hsum : c_a • (∫ t in Set.Ioi 0, f_a t ∂μ) + c_b • (∫ t in Set.Ioi 0, f_b t ∂μ) =
      ∫ t in Set.Ioi 0, (c_a • f_a t + c_b • f_b t) ∂μ := by
    rw [← integral_smul, ← integral_smul]
    exact (integral_add (hint_a.smul c_a) (hint_b.smul c_b)).symm
  have hsub : ∫ t in Set.Ioi 0, ((c_a • f_a t + c_b • f_b t) - f_rhs t) ∂μ =
      (∫ t in Set.Ioi 0, (c_a • f_a t + c_b • f_b t) ∂μ) - (∫ t in Set.Ioi 0, f_rhs t ∂μ) :=
    integral_sub ((hint_a.smul c_a).add (hint_b.smul c_b)) hint_rhs
  rw [hsum, ← hsub]
  exact FractionalEvolution.integral_mem_closed_convexCone (K := jbPositiveCone A)
    ⟨0, isJBPositive_zero⟩ isClosed_isJBPositive hint_diff hpt

/-- Operator concavity of real powers $a \mapsto a^p$ on the positive cone $A_+$ for
$p \in [0, 1]$. -/
theorem isOperatorConcaveOn_jbRpow_Icc_zero_one {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsOperatorConcaveOn (fun a : A ↦ jbRpow a p) {a : A | IsJBPositive a} := by
  rcases hp.1.eq_or_lt with rfl | hp0
  · intro a _ b _ lam _
    dsimp only
    simp only [jbRpow_zero, le_iff_isJBPositive_sub]
    have heq : (1 : A) - ((1 - lam) • (1 : A) + lam • (1 : A)) = 0 := by
      rw [← add_smul, sub_add_cancel, one_smul, sub_self]
    rw [heq]
    exact isJBPositive_zero
  rcases hp.2.eq_or_lt with rfl | hp1
  · intro a ha b hb lam hlam
    dsimp only
    rw [jbRpow_one ha, jbRpow_one hb, jbRpow_one
      (isJBPositive_add (isJBPositive_smul (sub_nonneg.mpr hlam.2) ha)
        (isJBPositive_smul hlam.1 hb))]
  obtain ⟨μ, hμ⟩ := Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁ ⟨hp0, hp1⟩
  have hrep : ∀ {x : A} (hx : IsJBPositive x),
      IntegrableOn (fun t : ℝ ↦ jbCfc x (Real.rpowIntegrand₀₁ p t)) (Set.Ioi 0) μ ∧
        jbRpow x p = ∫ t in Set.Ioi 0, jbCfc x (Real.rpowIntegrand₀₁ p t) ∂μ := by
    intro x hx
    have hsp := (isJBPositive_iff_jbSpectrum_subset_Ici x).mp hx
    refine jbCfc_setIntegral_Ioi
      (Real.continuousOn_rpowIntegrand₀₁_uncurry ⟨hp0, hp1⟩ (jbSpectrum x) hsp)
      (continuousOn_rpow_of_nonneg hx hp0.le)
      (fun t ht s hs ↦ ?_) (hμ ‖x‖ (norm_nonneg x)).1
      (fun s hs ↦ (hμ s (hsp hs)).2)
    have hs0 : 0 ≤ s := hsp hs
    have hs_le : s ≤ ‖x‖ := (le_abs_self s).trans (mem_jbSpectrum_norm_le x hs)
    rw [abs_of_nonneg (Real.rpowIntegrand₀₁_nonneg hp0 ht.le hs0)]
    exact Real.rpowIntegrand₀₁_monotoneOn ⟨hp0, hp1⟩ ht.le hs0 (norm_nonneg x) hs_le
  intro a ha b hb lam hlam
  dsimp only
  have hcomb : IsJBPositive ((1 - lam) • a + lam • b) :=
    isJBPositive_add (isJBPositive_smul (sub_nonneg.mpr hlam.2) ha)
      (isJBPositive_smul hlam.1 hb)
  obtain ⟨hint_a, heq_a⟩ := hrep ha
  obtain ⟨hint_b, heq_b⟩ := hrep hb
  obtain ⟨hint_ab, heq_ab⟩ := hrep hcomb
  rw [le_iff_isJBPositive_sub, heq_ab, heq_a, heq_b]
  refine isJBPositive_sub_integral_of_pointwise hint_ab hint_a hint_b ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [jbCfc_rpowIntegrand₀₁_eq ht hcomb, jbCfc_rpowIntegrand₀₁_eq ht ha,
    jbCfc_rpowIntegrand₀₁_eq ht hb]
  have h1t : (1 - lam) • (t⁻¹ • (1 : A)) + lam • (t⁻¹ • (1 : A)) = t⁻¹ • (1 : A) := by
    rw [← add_smul, sub_add_cancel, one_smul]
  have hdiff_id : t ^ p • (t⁻¹ • (1 : A) - resolventAdd ht hcomb) -
      ((1 - lam) • (t ^ p • (t⁻¹ • (1 : A) - resolventAdd ht ha)) +
        lam • (t ^ p • (t⁻¹ • (1 : A) - resolventAdd ht hb))) =
      t ^ p • (((1 - lam) • resolventAdd ht ha + lam • resolventAdd ht hb) -
        resolventAdd ht hcomb) := by
    have hlin : (1 - lam) • (t ^ p • (t⁻¹ • (1 : A) - resolventAdd ht ha)) +
          lam • (t ^ p • (t⁻¹ • (1 : A) - resolventAdd ht hb)) =
        t ^ p • ((1 - lam) • (t⁻¹ • (1 : A) - resolventAdd ht ha) +
          lam • (t⁻¹ • (1 : A) - resolventAdd ht hb)) := by
      simp only [smul_add, smul_smul, mul_comm (t ^ p)]
    rw [hlin, ← smul_sub]
    congr 1
    simp only [smul_sub]
    linear_combination (norm := abel) -h1t
  rw [hdiff_id]
  refine isJBPositive_smul (Real.rpow_nonneg ht.le p) ?_
  have hconv := isOperatorConvexOn_resolventAdd ht a ha b hb lam hlam
  dsimp only at hconv
  have hda : (@dite _ (IsJBPositive a) (Classical.propDecidable _)
      (fun h ↦ resolventAdd ht h) (fun _ ↦ 0)) = resolventAdd ht ha := dite_eq_left ha
  have hdb : (@dite _ (IsJBPositive b) (Classical.propDecidable _)
      (fun h ↦ resolventAdd ht h) (fun _ ↦ 0)) = resolventAdd ht hb := dite_eq_left hb
  have hdcomb : (@dite _ (IsJBPositive ((1 - lam) • a + lam • b)) (Classical.propDecidable _)
      (fun h ↦ resolventAdd ht h) (fun _ ↦ 0)) = resolventAdd ht hcomb := dite_eq_left hcomb
  rw [hda, hdb, hdcomb, le_iff_isJBPositive_sub] at hconv
  exact hconv

/-- Operator convexity of real powers $a \mapsto a^p$ on the positive cone $A_+$ for
$p \in [1, 2]$. -/
theorem isOperatorConvexOn_jbRpow_Icc_one_two {p : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    IsOperatorConvexOn (fun a : A ↦ jbRpow a p) {a : A | IsJBPositive a} := by
  rcases hp.1.eq_or_lt with rfl | hp1
  · intro a ha b hb lam hlam
    dsimp only
    rw [jbRpow_one ha, jbRpow_one hb, jbRpow_one
      (isJBPositive_add (isJBPositive_smul (sub_nonneg.mpr hlam.2) ha)
        (isJBPositive_smul hlam.1 hb))]
  rcases hp.2.eq_or_lt with rfl | hp2
  · intro a ha b hb lam hlam
    dsimp only
    have hcomb : IsJBPositive ((1 - lam) • a + lam • b) :=
      isJBPositive_add (isJBPositive_smul (sub_nonneg.mpr hlam.2) ha)
        (isJBPositive_smul hlam.1 hb)
    rw [jbRpow_two ha, jbRpow_two hb, jbRpow_two hcomb, le_iff_isJBPositive_sub]
    have hsq_id : ((1 - lam) • (a * a) + lam • (b * b)) -
        ((1 - lam) • a + lam • b) * ((1 - lam) • a + lam • b) =
        (lam * (1 - lam)) • ((b - a) * (b - a)) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
        smul_add, smul_sub, smul_smul]
      have hcomm : b * a = a * b := mul_comm b a
      rw [hcomm]
      have h1 : (1 - lam) - (1 * 1 - lam * 1 - (1 * lam - lam * lam)) =
          lam * 1 - lam * lam := by ring
      have h2 : lam - lam * lam = lam * 1 - lam * lam := by ring
      have h3 : -((1 * lam - lam * lam) + (lam * 1 - lam * lam)) =
          -(lam * 1 - lam * lam) - (lam * 1 - lam * lam) := by ring
      calc
        ((1 - lam) • (a * a) + lam • (b * b)) -
            ((1 * 1 - lam * 1 - (1 * lam - lam * lam)) • (a * a) +
              (1 * lam - lam * lam) • (a * b) +
              ((lam * 1 - lam * lam) • (a * b) + (lam * lam) • (b * b)))
            = ((1 - lam) - (1 * 1 - lam * 1 - (1 * lam - lam * lam))) • (a * a) +
              (lam - lam * lam) • (b * b) +
              (-((1 * lam - lam * lam) + (lam * 1 - lam * lam))) • (a * b) := by
            module
        _ = (lam * 1 - lam * lam) • (b * b) - (lam * 1 - lam * lam) • (a * b) -
              ((lam * 1 - lam * lam) • (a * b) - (lam * 1 - lam * lam) • (a * a)) := by
            rw [h1, h2, h3]
            module
    rw [hsq_id]
    exact isJBPositive_smul (mul_nonneg hlam.1 (sub_nonneg.mpr hlam.2)) (isJBPositive_sq _)
  obtain ⟨μ, hμ⟩ := Real.exists_measure_rpow_eq_integral_rpowIntegrand₁₂ ⟨hp1, hp2⟩
  have hrep : ∀ {x : A} (hx : IsJBPositive x),
      IntegrableOn (fun t : ℝ ↦ jbCfc x (Real.rpowIntegrand₁₂ p t)) (Set.Ioi 0) μ ∧
        jbRpow x p = ∫ t in Set.Ioi 0, jbCfc x (Real.rpowIntegrand₁₂ p t) ∂μ := by
    intro x hx
    have hsp := (isJBPositive_iff_jbSpectrum_subset_Ici x).mp hx
    refine jbCfc_setIntegral_Ioi
      (Real.continuousOn_rpowIntegrand₁₂_uncurry (jbSpectrum x) hsp)
      (continuousOn_rpow_of_nonneg hx (by linarith))
      (fun t ht s hs ↦ ?_) (hμ ‖x‖ (norm_nonneg x)).1
      (fun s hs ↦ (hμ s (hsp hs)).2)
    have hs0 : 0 ≤ s := hsp hs
    have hs_le : s ≤ ‖x‖ := (le_abs_self s).trans (mem_jbSpectrum_norm_le x hs)
    rw [abs_of_nonneg (Real.rpowIntegrand₁₂_nonneg hp1 ht.le hs0)]
    exact Real.monotoneOn_rpowIntegrand₁₂ ⟨hp1, hp2⟩ ht hs0 (norm_nonneg x) hs_le
  intro a ha b hb lam hlam
  dsimp only
  have hcomb : IsJBPositive ((1 - lam) • a + lam • b) :=
    isJBPositive_add (isJBPositive_smul (sub_nonneg.mpr hlam.2) ha)
      (isJBPositive_smul hlam.1 hb)
  obtain ⟨hint_a, heq_a⟩ := hrep ha
  obtain ⟨hint_b, heq_b⟩ := hrep hb
  obtain ⟨hint_ab, heq_ab⟩ := hrep hcomb
  rw [le_iff_isJBPositive_sub, heq_ab, heq_a, heq_b]
  refine isJBPositive_comb_sub_integral_of_pointwise hint_a hint_b hint_ab ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [jbCfc_rpowIntegrand₁₂_eq ht ha, jbCfc_rpowIntegrand₁₂_eq ht hb,
    jbCfc_rpowIntegrand₁₂_eq ht hcomb]
  have h1t : (1 - lam) • (1 : A) + lam • (1 : A) = 1 := by
    rw [← add_smul, sub_add_cancel, one_smul]
  have hdiff_id : ((1 - lam) • (t ^ (p - 1) • (t⁻¹ • a + t • resolventAdd ht ha - 1)) +
        lam • (t ^ (p - 1) • (t⁻¹ • b + t • resolventAdd ht hb - 1))) -
      t ^ (p - 1) • (t⁻¹ • ((1 - lam) • a + lam • b) + t • resolventAdd ht hcomb - 1) =
      (t ^ (p - 1) * t) • (((1 - lam) • resolventAdd ht ha + lam • resolventAdd ht hb) -
        resolventAdd ht hcomb) := by
    have hlin : (1 - lam) • (t ^ (p - 1) • (t⁻¹ • a + t • resolventAdd ht ha - 1)) +
          lam • (t ^ (p - 1) • (t⁻¹ • b + t • resolventAdd ht hb - 1)) =
        t ^ (p - 1) • ((1 - lam) • (t⁻¹ • a + t • resolventAdd ht ha - 1) +
          lam • (t⁻¹ • b + t • resolventAdd ht hb - 1)) := by
      simp only [smul_add, smul_smul, mul_comm (t ^ (p - 1))]
    rw [hlin, ← smul_sub, mul_smul]
    congr 1
    simp only [smul_add, smul_sub, smul_smul, mul_comm t⁻¹, mul_comm t]
    linear_combination (norm := abel) -h1t
  rw [hdiff_id]
  refine isJBPositive_smul (mul_nonneg (Real.rpow_nonneg ht.le (p - 1)) ht.le) ?_
  have hconv := isOperatorConvexOn_resolventAdd ht a ha b hb lam hlam
  dsimp only at hconv
  have hda : (@dite _ (IsJBPositive a) (Classical.propDecidable _)
      (fun h ↦ resolventAdd ht h) (fun _ ↦ 0)) = resolventAdd ht ha := dite_eq_left ha
  have hdb : (@dite _ (IsJBPositive b) (Classical.propDecidable _)
      (fun h ↦ resolventAdd ht h) (fun _ ↦ 0)) = resolventAdd ht hb := dite_eq_left hb
  have hdcomb : (@dite _ (IsJBPositive ((1 - lam) • a + lam • b)) (Classical.propDecidable _)
      (fun h ↦ resolventAdd ht h) (fun _ ↦ 0)) = resolventAdd ht hcomb := dite_eq_left hcomb
  rw [hda, hdb, hdcomb, le_iff_isJBPositive_sub] at hconv
  exact hconv

private lemma isJBPosInvertible_convex_comb {a b : A}
    (ha : IsJBPosInvertible a) (hb : IsJBPosInvertible b)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsJBPosInvertible ((1 - lam) • a + lam • b) := by
  rcases hlam.1.eq_or_lt with rfl | hlam0
  · simpa using ha
  rcases hlam.2.eq_or_lt with rfl | hlam1
  · simpa using hb
  obtain ⟨c, hc, hc_le⟩ := ha.exists_pos_smul_one_le
  let δ : ℝ := (1 - lam) * c
  have hδ : 0 < δ := mul_pos (sub_pos.mpr hlam1) hc
  have hδ_le : δ • (1 : A) ≤ (1 - lam) • a + lam • b := by
    rw [le_iff_isJBPositive_sub]
    have heq : ((1 - lam) • a + lam • b) - δ • (1 : A) =
        (1 - lam) • (a - c • (1 : A)) + lam • b := by
      dsimp [δ]; rw [mul_smul, smul_sub]; abel
    rw [heq]
    exact isJBPositive_add (isJBPositive_smul (sub_nonneg.mpr hlam.2) hc_le)
      (isJBPositive_smul hlam.1 hb.isJBPositive)
  exact isJBPosInvertible_of_pos_smul_one_le hδ hδ_le

/-- Operator convexity of negative powers $a \mapsto a^r$ on the strictly positive cone
$A_+^\times$ for $r \in [-1, 0]$. -/
theorem isOperatorConvexOn_jbRpow_Icc_neg_one_zero {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 0) :
    IsOperatorConvexOn (fun a : A ↦ jbRpow a r) {a : A | IsJBPosInvertible a} := by
  rcases hr.1.eq_or_lt with rfl | hr0
  · intro a ha b hb lam hlam
    dsimp only
    have hcomb := isJBPosInvertible_convex_comb ha hb hlam
    rw [jbRpow_neg_one ha, jbRpow_neg_one hb, jbRpow_neg_one hcomb]
    have hinv := isOperatorConvexOn_inv a ha b hb lam hlam
    dsimp only at hinv
    have hda : (@dite _ (IsJBPosInvertible a) (Classical.propDecidable _)
        (fun h ↦ h.isJordanInvertible.inv) (fun _ ↦ 0)) = ha.isJordanInvertible.inv :=
      dite_eq_left (ha : IsJBPosInvertible a)
    have hdb : (@dite _ (IsJBPosInvertible b) (Classical.propDecidable _)
        (fun h ↦ h.isJordanInvertible.inv) (fun _ ↦ 0)) = hb.isJordanInvertible.inv :=
      dite_eq_left (hb : IsJBPosInvertible b)
    have hdcomb : (@dite _ (IsJBPosInvertible ((1 - lam) • a + lam • b))
        (Classical.propDecidable _) (fun h ↦ h.isJordanInvertible.inv) (fun _ ↦ 0)) =
        hcomb.isJordanInvertible.inv := dite_eq_left hcomb
    rwa [hda, hdb, hdcomb] at hinv
  rcases hr.2.eq_or_lt with rfl | hr1
  · intro a _ b _ lam _
    dsimp only
    simp only [jbRpow_zero, le_iff_isJBPositive_sub]
    have heq : ((1 - lam) • (1 : A) + lam • (1 : A)) - (1 : A) = 0 := by
      rw [← add_smul, sub_add_cancel, one_smul, sub_self]
    rw [heq]
    exact isJBPositive_zero
  let q : ℝ := r + 1
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨μ, hμ⟩ := Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁ hq
  let ker : ℝ → ℝ → ℝ := fun t s ↦ t ^ r * (t + s)⁻¹
  have hker_rel : ∀ {t s : ℝ}, 0 < t → 0 < s →
      Real.rpowIntegrand₀₁ q t s = s * ker t s := by
    intro t s ht hs
    rw [Real.rpowIntegrand₀₁_eq_pow_div hq ht.le hs.le]
    have hq1 : q - 1 = r := by dsimp [q]; ring
    dsimp [ker]; rw [hq1]; ring
  have hker_int : ∀ {s : ℝ}, 0 < s →
      IntegrableOn (fun t : ℝ ↦ ker t s) (Set.Ioi 0) μ ∧
        s ^ r = ∫ t in Set.Ioi 0, ker t s ∂μ := by
    intro s hs
    obtain ⟨hint_q, heq_q⟩ := hμ s hs.le
    have hcongr : (fun t : ℝ ↦ ker t s) =ᶠ[ae (μ.restrict (Set.Ioi 0))]
        fun t : ℝ ↦ s⁻¹ * Real.rpowIntegrand₀₁ q t s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hker_rel ht hs, inv_mul_cancel_left₀ hs.ne']
    refine ⟨(hint_q.const_mul s⁻¹).congr hcongr.symm, ?_⟩
    rw [integral_congr_ae hcongr, integral_const_mul, ← heq_q]
    have hsq : s ^ q = s * s ^ r := by
      dsimp [q]; rw [add_comm, Real.rpow_add hs, Real.rpow_one]
    rw [hsq, inv_mul_cancel_left₀ hs.ne']
  have hrep : ∀ {x : A} (hx : IsJBPosInvertible x),
      IntegrableOn (fun t : ℝ ↦ jbCfc x (ker t)) (Set.Ioi 0) μ ∧
        jbRpow x r = ∫ t in Set.Ioi 0, jbCfc x (ker t) ∂μ := by
    intro x hx
    have hsp := (isJBPosInvertible_iff_jbSpectrum_subset_Ioi x).mp hx
    obtain ⟨c, hc, hc_le⟩ := hx.exists_pos_smul_one_le
    have hsp_c : ∀ s ∈ jbSpectrum x, c ≤ s := by
      intro s hs
      have hspc := (isJBPositive_iff_jbSpectrum_subset_Ici _).mp hc_le
      have heq_sub : x - c • (1 : A) = jbCfc x (id - fun _ : ℝ ↦ c) := by
        rw [jbCfc_sub_eq_sub x continuousOn_id continuousOn_const, jbCfc_id, jbCfc_const_eq_smul]
      rw [heq_sub, jbSpectrum_jbCfc x (continuousOn_id.sub continuousOn_const)] at hspc
      have hge : 0 ≤ s - c := hspc ⟨s, hs, rfl⟩
      linarith
    have hker_cont : ContinuousOn (Function.uncurry ker) (Set.Ioi (0 : ℝ) ×ˢ jbSpectrum x) := by
      dsimp [Function.uncurry, ker]
      refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.rpow_const continuousOn_fst fun p hp ↦ Or.inl hp.1.ne'
      · exact (continuousOn_fst.add continuousOn_snd).inv₀ fun p hp ↦
          (add_pos_of_pos_of_nonneg hp.1 (hsp hp.2).le).ne'
    refine jbCfc_setIntegral_Ioi hker_cont (continuousOn_rpow_of_posInvertible hx r)
      (fun t ht s hs ↦ ?_) (hker_int hc).1 (fun s hs ↦ (hker_int (hsp hs)).2)
    have hs0 := hsp hs
    have hsc := hsp_c s hs
    dsimp [ker]
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le r)
      (inv_nonneg.mpr (add_nonneg ht.le hs0.le)))]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (add_pos ht hc) (by linarith)) (Real.rpow_nonneg ht.le r)
  intro a ha b hb lam hlam
  dsimp only
  have hcomb := isJBPosInvertible_convex_comb ha hb hlam
  obtain ⟨hint_a, heq_a⟩ := hrep ha
  obtain ⟨hint_b, heq_b⟩ := hrep hb
  obtain ⟨hint_ab, heq_ab⟩ := hrep hcomb
  rw [le_iff_isJBPositive_sub, heq_ab, heq_a, heq_b]
  refine isJBPositive_comb_sub_integral_of_pointwise hint_a hint_b hint_ab ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hker_cfc : ∀ {x : A} (hx : IsJBPositive x),
      jbCfc x (ker t) = t ^ r • resolventAdd ht hx := by
    intro x hx
    have hsp := (isJBPositive_iff_jbSpectrum_subset_Ici x).mp hx
    have hm := jbCfc_smul x (t ^ r) ((continuousOn_const.add continuousOn_id).inv₀ fun s hs ↦
      (add_pos_of_pos_of_nonneg ht (hsp hs)).ne')
    have hfn : ((fun _ : ℝ ↦ t) + id)⁻¹ = fun s : ℝ ↦ (t + s)⁻¹ := rfl
    rw [hfn, ← resolventAdd_eq_jbCfc ht hx] at hm
    exact hm
  rw [hker_cfc ha.isJBPositive, hker_cfc hb.isJBPositive, hker_cfc hcomb.isJBPositive]
  have hdiff_id : ((1 - lam) • (t ^ r • resolventAdd ht ha.isJBPositive) +
        lam • (t ^ r • resolventAdd ht hb.isJBPositive)) -
      t ^ r • resolventAdd ht hcomb.isJBPositive =
      t ^ r • (((1 - lam) • resolventAdd ht ha.isJBPositive +
        lam • resolventAdd ht hb.isJBPositive) -
        resolventAdd ht hcomb.isJBPositive) := by
    simp only [smul_add, smul_sub, smul_smul, mul_comm (t ^ r)]
  rw [hdiff_id]
  refine isJBPositive_smul (Real.rpow_nonneg ht.le r) ?_
  have hconv := isOperatorConvexOn_resolventAdd ht a ha.isJBPositive b hb.isJBPositive lam hlam
  dsimp only at hconv
  have hda : (@dite _ (IsJBPositive a) (Classical.propDecidable _)
      (fun h ↦ resolventAdd ht h) (fun _ ↦ 0)) = resolventAdd ht ha.isJBPositive :=
    dite_eq_left ha.isJBPositive
  have hdb : (@dite _ (IsJBPositive b) (Classical.propDecidable _)
      (fun h ↦ resolventAdd ht h) (fun _ ↦ 0)) = resolventAdd ht hb.isJBPositive :=
    dite_eq_left hb.isJBPositive
  have hdcomb : (@dite _ (IsJBPositive ((1 - lam) • a + lam • b)) (Classical.propDecidable _)
      (fun h ↦ resolventAdd ht h) (fun _ ↦ 0)) = resolventAdd ht hcomb.isJBPositive :=
    dite_eq_left hcomb.isJBPositive
  rw [hda, hdb, hdcomb, le_iff_isJBPositive_sub] at hconv
  exact hconv

end FractionalPowers

end CommJordan
