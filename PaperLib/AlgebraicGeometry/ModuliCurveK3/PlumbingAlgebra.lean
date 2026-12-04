module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.PowerSeries.Ideal
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Sum
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.GenericPoint
public import TauCeti.FieldTheory.FunctionField.Place.ConstantField
public import TauCeti.RingTheory.PowerSeries.Swap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Plumbing Node Rings and Non-Torsion Elliptic Bridges

This file develops the two algebraic building blocks needed for the formal smoothing of a chain
of elliptic curves with non-torsion attachment points:

1. **The `A_{e-1}` Plumbing Node Ring `nodeSubring K e`**:
   Inside the two-variable power series ring `K⟦X⟧⟦Y⟧` (which is a UFD and hence integrally
   closed), `nodeSubring K e` consists of all series whose nonzero monomials `Xⁱ Yʲ` satisfy
   `e ∣ (i - j)`. It is generated topologically by `u = Xᵉ`, `v = Yᵉ`, and `π = XY` subject to
   `u v = πᵉ`:
   - `isIntegrallyClosed_nodeSubring`: `nodeSubring K e` is integrally closed (proved via the
     `ℤ / e ℤ`-grading projection on `K⟦X⟧⟦Y⟧`).
   - `nodeSwap`: the canonical involution swapping `X ↔ Y` (`u ↔ v`, fixing `π`).
   - `nodeToLeft` and `nodeToRight`: injective ring homomorphisms
     `nodeSubring K e →+* (K⸨u⸩)⟦π⟧` sending `u ↦ u`, `v ↦ u⁻¹ πᵉ`, `π ↦ π` (and symmetrically
     on the right), whose reductions mod `π` are regular at `0` with identical constant terms
     (`nodeToLeft_constantCoeff_eq_nodeToRight`).
   - `node_left_slope_bound` and `node_right_slope_bound`: for any nonzero `h ∈ nodeSubring K e`,
     the `π`-orders `vL, vR` and leading `u, v`-orders `ordL, ordR` satisfy
     `e * ordL + vL ≥ vR` and `e * ordR + vR ≥ vL`, with equality implying matching leading
     coefficients (`node_corner_coeff_eq`).

2. **Non-Torsion Elliptic Bridge (`exists_nonTorsionEllipticData`)**:
   Over any field `k : Type u`, there exists an algebraically closed extension `K : Type u`
   of the same characteristic carrying an elliptic function field `E / K` and three distinct
   places `O, p, q` such that `n • ((q) - (p))` is never principal for `n ≠ 0`. This is built
   directly from `WeierstrassCurve.Affine.zsmul_genericPoint_ne_zero` over
   `K = AlgebraicClosure W.FunctionField` using `O = ∞`, `p = Q`, `q = 2 • Q`.

## Main declarations

* `AlgebraicGeometry.nodeSubring`, `AlgebraicGeometry.isIntegrallyClosed_nodeSubring`
* `AlgebraicGeometry.nodeU`, `AlgebraicGeometry.nodeV`, `AlgebraicGeometry.nodePi`
* `AlgebraicGeometry.nodeSwap`, `AlgebraicGeometry.nodeToLeft`, `AlgebraicGeometry.nodeToRight`
* `AlgebraicGeometry.node_left_slope_bound`, `AlgebraicGeometry.node_right_slope_bound`
* `AlgebraicGeometry.node_corner_coeff_eq`
* `AlgebraicGeometry.bridgeWeierstrassCurve`, `AlgebraicGeometry.exists_nonTorsionEllipticBridge`
-/

@[expose] public section

open PowerSeries TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve

namespace AlgebraicGeometry

universe u

section NodeRing

variable (K : Type*) [Field K]

/-- The iterated power series ring `(K⟦X⟧)⟦Y⟧` is integrally closed because `K⟦X⟧` is a PID
and power series over a PID form a UFD. -/
theorem isIntegrallyClosed_iteratedPowerSeries :
    IsIntegrallyClosed (PowerSeries (PowerSeries K)) :=
  inferInstance

/-- The `A_{e-1}` plumbing node ring inside `(K⟦X⟧)⟦Y⟧`, consisting of bivariate power series
supported on monomials `Xⁱ Yʲ` with `e ∣ (i - j)`. -/
noncomputable def nodeSubring (e : ℕ) : Subring (PowerSeries (PowerSeries K)) where
  carrier := {h | ∀ i j : ℕ, PowerSeries.coeff i (PowerSeries.coeff j h) ≠ 0 →
    (e : ℤ) ∣ (i : ℤ) - (j : ℤ)}
  zero_mem' := fun i j h ↦ by simp at h
  one_mem' := fun i j h ↦ by
    by_cases hj : j = 0
    · subst hj
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_one] at h
      by_cases hi : i = 0
      · subst hi; simp
      · exfalso; exact h (by simp [PowerSeries.coeff_one, hi])
    · exfalso
      exact h (by simp [PowerSeries.coeff_one, hj])
  add_mem' := fun {a b} ha hb i j h ↦ by
    rw [map_add, map_add] at h
    by_cases hai : PowerSeries.coeff i (PowerSeries.coeff j a) = 0
    · exact hb i j (by intro hbi; apply h; simp [hai, hbi])
    · exact ha i j hai
  neg_mem' := fun ha i j h ↦ by
    rw [map_neg, map_neg] at h
    exact ha i j (neg_ne_zero.mp h)
  mul_mem' := fun {a b} ha hb i j h ↦ by
    rw [PowerSeries.coeff_mul, map_sum] at h
    obtain ⟨⟨j₁, j₂⟩, hj, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hj
    rw [PowerSeries.coeff_mul] at hterm
    obtain ⟨⟨i₁, i₂⟩, hi, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hterm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
    have ha1 := ha i₁ j₁ (left_ne_zero_of_mul hprod)
    have hb2 := hb i₂ j₂ (right_ne_zero_of_mul hprod)
    have hsum : (i : ℤ) - (j : ℤ) = ((i₁ : ℤ) - (j₁ : ℤ)) + ((i₂ : ℤ) - (j₂ : ℤ)) := by
      omega
    rw [hsum]
    exact dvd_add ha1 hb2

@[simp]
theorem mem_nodeSubring_iff {e : ℕ} {h : PowerSeries (PowerSeries K)} :
    h ∈ nodeSubring K e ↔
      ∀ i j : ℕ, PowerSeries.coeff i (PowerSeries.coeff j h) ≠ 0 →
        (e : ℤ) ∣ (i : ℤ) - (j : ℤ) :=
  Iff.rfl

/-- Projection onto the `r`-graded component of `(K⟦X⟧)⟦Y⟧` with respect to the
`ℤ / e ℤ`-grading `deg(Xⁱ Yʲ) = i - j mod e`. -/
noncomputable def nodeGradeProj (e : ℕ) (r : ZMod e) (h : PowerSeries (PowerSeries K)) :
    PowerSeries (PowerSeries K) :=
  PowerSeries.mk fun j ↦ PowerSeries.mk fun i ↦
    if (((i : ℤ) - (j : ℤ) : ℤ) : ZMod e) = r then
      PowerSeries.coeff i (PowerSeries.coeff j h)
    else 0

@[simp]
theorem coeff_coeff_nodeGradeProj (e : ℕ) (r : ZMod e) (h : PowerSeries (PowerSeries K))
    (i j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (nodeGradeProj K e r h)) =
      if (((i : ℤ) - (j : ℤ) : ℤ) : ZMod e) = r then
        PowerSeries.coeff i (PowerSeries.coeff j h)
      else 0 := by
  simp [nodeGradeProj]

/-- A series lies in `nodeSubring K e` if and only if all its nonzero `ℤ / e ℤ`-graded
projections vanish. -/
theorem mem_nodeSubring_iff_gradeProj {e : ℕ} {h : PowerSeries (PowerSeries K)} :
    h ∈ nodeSubring K e ↔ ∀ r : ZMod e, r ≠ 0 → nodeGradeProj K e r h = 0 := by
  constructor
  · intro hh r hr
    ext j i
    simp only [coeff_coeff_nodeGradeProj, map_zero]
    split_ifs with hdeg
    · by_contra hne
      have hdvd := hh i j hne
      have h0 : (((i : ℤ) - (j : ℤ) : ℤ) : ZMod e) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
      exact hr (hdeg.symm.trans h0)
    · rfl
  · intro hproj i j hne
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    by_contra hnz
    have h0 := hproj (((i : ℤ) - (j : ℤ) : ℤ) : ZMod e) hnz
    have hc := congrArg (fun f ↦ PowerSeries.coeff i (PowerSeries.coeff j f)) h0
    simp only [coeff_coeff_nodeGradeProj, ↓reduceIte, map_zero] at hc
    exact hne hc

/-- Multiplication on the left by a degree-`0` element (`b ∈ nodeSubring K e`) commutes with
every `ℤ / e ℤ`-grading projection. -/
theorem nodeGradeProj_mul_of_mem_left {e : ℕ} {b : PowerSeries (PowerSeries K)}
    (hb : b ∈ nodeSubring K e) (r : ZMod e) (z : PowerSeries (PowerSeries K)) :
    nodeGradeProj K e r (b * z) = b * nodeGradeProj K e r z := by
  ext j i
  simp only [coeff_coeff_nodeGradeProj, PowerSeries.coeff_mul, map_sum]
  by_cases hdeg : (((i : ℤ) - (j : ℤ) : ℤ) : ZMod e) = r
  · simp only [hdeg, ↓reduceIte]
    refine Finset.sum_congr rfl fun jj hjj ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
    refine Finset.sum_congr rfl fun ii hii ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hii
    by_cases hb0 : PowerSeries.coeff ii.1 (PowerSeries.coeff jj.1 b) = 0
    · simp [hb0]
    · have hbdvd := hb ii.1 jj.1 hb0
      have hbdeg : (((ii.1 : ℤ) - (jj.1 : ℤ) : ℤ) : ZMod e) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hbdvd
      have hzdeg : (((ii.2 : ℤ) - (jj.2 : ℤ) : ℤ) : ZMod e) = r := by
        have hdiff : ((i : ℤ) - (j : ℤ)) =
            ((ii.1 : ℤ) - (jj.1 : ℤ)) + ((ii.2 : ℤ) - (jj.2 : ℤ)) := by omega
        have hcast := congrArg (Int.cast (R := ZMod e)) hdiff
        simp only [Int.cast_add, hdeg, hbdeg, zero_add] at hcast
        exact hcast.symm
      simp [hzdeg]
  · simp only [hdeg, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun jj hjj ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
    refine Finset.sum_eq_zero fun ii hii ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hii
    by_cases hb0 : PowerSeries.coeff ii.1 (PowerSeries.coeff jj.1 b) = 0
    · simp [hb0]
    · have hbdvd := hb ii.1 jj.1 hb0
      have hbdeg : (((ii.1 : ℤ) - (jj.1 : ℤ) : ℤ) : ZMod e) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hbdvd
      have hzdeg : ((ii.2 : ZMod e) - (jj.2 : ZMod e)) ≠ r := by
        intro hzr
        apply hdeg
        have hdiff : ((i : ℤ) - (j : ℤ)) =
            ((ii.1 : ℤ) - (jj.1 : ℤ)) + ((ii.2 : ℤ) - (jj.2 : ℤ)) := by omega
        have hcast := congrArg (Int.cast (R := ZMod e)) hdiff
        simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, hbdeg, hzr, zero_add] at hcast
        simpa [Int.cast_sub, Int.cast_natCast] using hcast
      simp [hzdeg]

/-- **Normality of the `A_{e-1}` node ring**: `nodeSubring K e` is integrally closed in its
fraction field. -/
theorem isIntegrallyClosed_nodeSubring (e : ℕ) :
    IsIntegrallyClosed (nodeSubring K e) := by
  let R := PowerSeries (PowerSeries K)
  let A := nodeSubring K e
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  let ι : A →+* R := A.subtype
  have hι : Function.Injective ι := Subtype.val_injective
  have hg_inj : Function.Injective ((algebraMap R (FractionRing R)).comp ι) :=
    (IsFractionRing.injective R (FractionRing R)).comp hι
  let f : FractionRing A →+* FractionRing R :=
    IsFractionRing.lift hg_inj
  have hf_comp : ∀ a : A, f (algebraMap A (FractionRing A) a) =
      algebraMap R (FractionRing R) (a : R) := fun a ↦
    IsFractionRing.lift_algebraMap hg_inj a
  have hfx_int : IsIntegral R (f x) := by
    obtain ⟨p, hpmon, hp0⟩ := hx
    refine ⟨p.map ι, hpmon.map ι, ?_⟩
    have hmap := congrArg f hp0
    rw [map_zero, Polynomial.hom_eval₂] at hmap
    have heq : f.comp (algebraMap A (FractionRing A)) =
        (algebraMap R (FractionRing R)).comp ι := by
      ext a; exact hf_comp a
    rw [Polynomial.eval₂_map, ← heq]
    exact hmap
  obtain ⟨z, hz⟩ :=
    ((isIntegrallyClosed_iff (FractionRing R)).mp
      (isIntegrallyClosed_iteratedPowerSeries K)) hfx_int
  -- Express `x = a / b` with `a, b ∈ A`, `b ≠ 0`, so `b * z = a` in `R`.
  obtain ⟨⟨a, b⟩, hxb⟩ := IsLocalization.surj (nonZeroDivisors A) x
  have hbne : (b : R) ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero b.2 (Subtype.ext h0)
  have hbz : (b : R) * z = (a : R) := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul, hz, ← hf_comp b, ← hf_comp a, ← map_mul, mul_comm, hxb]
  -- By `ℤ / e ℤ`-grading projection, `z ∈ A`.
  have hzA : z ∈ A := by
    rw [mem_nodeSubring_iff_gradeProj]
    intro r hr
    have h0 : nodeGradeProj K e r (a : R) = 0 :=
      (mem_nodeSubring_iff_gradeProj K).mp a.2 r hr
    rw [← hbz, nodeGradeProj_mul_of_mem_left K b.1.2] at h0
    exact (mul_eq_zero.mp h0).resolve_left hbne
  refine ⟨⟨z, hzA⟩, ?_⟩
  apply IsFractionRing.injective A (FractionRing A) |> fun _ ↦ ?_
  have hf_inj : Function.Injective f := f.injective
  apply hf_inj
  rw [hf_comp, hz]

/-- The swap involution `X ↔ Y` restricted to `nodeSubring K e`. -/
noncomputable def nodeSwap (e : ℕ) : nodeSubring K e ≃+* nodeSubring K e where
  toFun h := ⟨PowerSeries.swap h.1, fun i j hne ↦ by
    rw [PowerSeries.coeff_coeff_swap] at hne
    have hdvd := h.2 j i hne
    have : (i : ℤ) - (j : ℤ) = -((j : ℤ) - (i : ℤ)) := by ring
    rw [this]
    exact dvd_neg.mpr hdvd⟩
  invFun h := ⟨PowerSeries.swap h.1, fun i j hne ↦ by
    rw [PowerSeries.coeff_coeff_swap] at hne
    have hdvd := h.2 j i hne
    have : (i : ℤ) - (j : ℤ) = -((j : ℤ) - (i : ℤ)) := by ring
    rw [this]
    exact dvd_neg.mpr hdvd⟩
  left_inv h := Subtype.ext (PowerSeries.swap_swap h.1)
  right_inv h := Subtype.ext (PowerSeries.swap_swap h.1)
  map_mul' a b := Subtype.ext (map_mul PowerSeries.swap a.1 b.1)
  map_add' a b := Subtype.ext (map_add PowerSeries.swap a.1 b.1)

@[simp]
theorem coeff_coeff_nodeSwap (e : ℕ) (h : nodeSubring K e) (i j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (nodeSwap K e h).1) =
      PowerSeries.coeff j (PowerSeries.coeff i h.1) :=
  PowerSeries.coeff_coeff_swap h.1 i j

/-- The generator `u = Xᵉ ∈ nodeSubring K e`. -/
noncomputable def nodeU (e : ℕ) : nodeSubring K e :=
  ⟨PowerSeries.C (PowerSeries.X ^ e), fun i j hne ↦ by
    by_cases hj : j = 0
    · subst hj
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
        PowerSeries.coeff_X_pow] at hne
      by_cases hi : i = e
      · subst hi; simp
      · exfalso; simp [hi] at hne
    · exfalso
      have h0 : PowerSeries.coeff j (PowerSeries.C (PowerSeries.X ^ e : PowerSeries K)) = 0 := by
        rw [PowerSeries.coeff_C]
        simp [hj]
      exact hne (by rw [h0, map_zero])⟩

/-- The generator `v = Yᵉ ∈ nodeSubring K e`. -/
noncomputable def nodeV (e : ℕ) : nodeSubring K e :=
  nodeSwap K e (nodeU K e)

/-- The smoothing parameter `π = X Y ∈ nodeSubring K e`. -/
noncomputable def nodePi (e : ℕ) : nodeSubring K e :=
  ⟨PowerSeries.C PowerSeries.X * PowerSeries.X, fun i j hne ↦ by
    cases j with
    | zero =>
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
        mul_zero, map_zero, ne_eq, not_true_eq_false] at hne
    | succ n =>
      rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C] at hne
      by_cases hn : n = 0
      · subst hn
        simp only [↓reduceIte, PowerSeries.coeff_X] at hne
        by_cases hi : i = 1
        · subst hi; simp
        · exfalso; simp [hi] at hne
      · simp [hn] at hne⟩

/-- The defining `A_{e-1}` equation `u * v = πᵉ` in `nodeSubring K e`. -/
@[simp]
theorem nodeU_mul_nodeV (e : ℕ) :
    nodeU K e * nodeV K e = nodePi K e ^ e := by
  apply Subtype.ext
  change (PowerSeries.C (PowerSeries.X ^ e) : PowerSeries (PowerSeries K)) *
      PowerSeries.swap (PowerSeries.C (PowerSeries.X ^ e)) =
    (PowerSeries.C PowerSeries.X * PowerSeries.X) ^ e
  rw [PowerSeries.swap_C, map_pow (PowerSeries.map PowerSeries.C), PowerSeries.map_X,
    mul_pow, ← map_pow]

/-- Any subset of `ℤ` bounded below by `a` is well-founded (hence partially well-ordered). -/
private theorem isPWO_of_subset_Ici_int (a : ℤ) {s : Set ℤ} (hs : s ⊆ Set.Ici a) : s.IsPWO := by
  refine Set.IsWF.isPWO ?_
  change WellFounded fun x y : s ↦ x.1 < y.1
  refine Subrelation.wf (r := InvImage (· < ·) fun x : s ↦ (x.1 - a).toNat) ?_
    (InvImage.wf _ wellFounded_lt)
  intro x y hxy
  have hx : a ≤ x.1 := hs x.2
  have hy : a ≤ y.1 := hs y.2
  change (x.1 - a).toNat < (y.1 - a).toNat
  omega

/-- For `h ∈ (K⟦X⟧)⟦Y⟧` and `j : ℕ`, the `πʲ`-coefficient of the left branch expansion
in `K⸨u⸩`, sending `m : ℤ` to the coefficient of `X^(e m + j) Y^j`. -/
noncomputable def nodeLeftCoeff {e : ℕ} (he : 1 ≤ e)
    (h : PowerSeries (PowerSeries K)) (j : ℕ) : LaurentSeries K where
  coeff m :=
    if 0 ≤ (e : ℤ) * m + (j : ℤ) then
      PowerSeries.coeff ((e : ℤ) * m + (j : ℤ)).toNat (PowerSeries.coeff j h)
    else 0
  isPWO_support' := by
    refine isPWO_of_subset_Ici_int (-(j : ℤ)) ?_
    intro m hm
    simp only [Function.mem_support, ne_eq] at hm
    change -(j : ℤ) ≤ m
    by_contra hlt
    push Not at hlt
    apply hm
    have hneg : ¬ (0 ≤ (e : ℤ) * m + (j : ℤ)) := by nlinarith
    simp [hneg]

@[simp]
theorem nodeLeftCoeff_coeff {e : ℕ} (he : 1 ≤ e) (h : PowerSeries (PowerSeries K))
    (j : ℕ) (m : ℤ) :
    (nodeLeftCoeff K he h j).coeff m =
      if 0 ≤ (e : ℤ) * m + (j : ℤ) then
        PowerSeries.coeff ((e : ℤ) * m + (j : ℤ)).toNat (PowerSeries.coeff j h)
      else 0 :=
  rfl

/-- The left branch embedding `nodeSubring K e →+* (K⸨u⸩)⟦π⟧`, sending `Xⁱ Yʲ` (with
`i - j = e m`) to `uᵐ πʲ`. -/
noncomputable def nodeToLeft {e : ℕ} (he : 1 ≤ e) :
    nodeSubring K e →+* PowerSeries (LaurentSeries K) where
  toFun h := PowerSeries.mk fun j ↦ nodeLeftCoeff K he h.1 j
  map_one' := by
    ext j m
    rw [PowerSeries.coeff_mk, nodeLeftCoeff_coeff, PowerSeries.coeff_one]
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte, Nat.cast_zero, add_zero, HahnSeries.coeff_one]
      by_cases hm : m = 0
      · subst hm; simp
      · simp only [hm, ↓reduceIte]
        split_ifs with hnn
        · have hpos : ((e : ℤ) * m).toNat ≠ 0 := by
            intro h0
            have hmul : (e : ℤ) * m = 0 := by omega
            exact hm ((mul_eq_zero.mp hmul).resolve_left (by omega))
          simp [PowerSeries.coeff_one, hpos]
        · rfl
    · simp [PowerSeries.coeff_one, hj]
  map_zero' := by
    ext j m
    simp [nodeLeftCoeff_coeff]
  map_add' a b := by
    ext j m
    simp only [PowerSeries.coeff_mk, map_add, HahnSeries.coeff_add, nodeLeftCoeff_coeff]
    split_ifs <;> simp
  map_mul' a b := by
    ext j m
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
    rw [nodeLeftCoeff_coeff]
    have hsum : ∀ (jj : ℕ × ℕ), jj ∈ Finset.HasAntidiagonal.antidiagonal j →
        (nodeLeftCoeff K he a.1 jj.1 * nodeLeftCoeff K he b.1 jj.2).coeff m =
          if 0 ≤ (e : ℤ) * m + (j : ℤ) then
            PowerSeries.coeff ((e : ℤ) * m + (j : ℤ)).toNat
              (PowerSeries.coeff jj.1 a.1 * PowerSeries.coeff jj.2 b.1)
          else 0 := by
      intro ⟨j₁, j₂⟩ hjj
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
      rw [HahnSeries.coeff_mul]
      split_ifs with hmj
      · classical
        rw [PowerSeries.coeff_mul]
        set N : ℕ := ((e : ℤ) * m + (j : ℤ)).toNat
        have hN : (N : ℤ) = (e : ℤ) * m + (j : ℤ) := Int.toNat_of_nonneg hmj
        let T₂ := (Finset.HasAntidiagonal.antidiagonal N).filter fun ii ↦
          PowerSeries.coeff ii.1 (PowerSeries.coeff j₁ a.1) *
            PowerSeries.coeff ii.2 (PowerSeries.coeff j₂ b.1) ≠ 0
        have hS₂ : ∑ ii ∈ Finset.HasAntidiagonal.antidiagonal N,
            PowerSeries.coeff ii.1 (PowerSeries.coeff j₁ a.1) *
              PowerSeries.coeff ii.2 (PowerSeries.coeff j₂ b.1) =
            ∑ ii ∈ T₂, PowerSeries.coeff ii.1 (PowerSeries.coeff j₁ a.1) *
              PowerSeries.coeff ii.2 (PowerSeries.coeff j₂ b.1) := by
          symm
          exact Finset.sum_filter_of_ne fun _ _ hne ↦ hne
        rw [hS₂]
        refine Finset.sum_bij'
          (fun p _ ↦ (((e : ℤ) * p.1 + (j₁ : ℤ)).toNat, ((e : ℤ) * p.2 + (j₂ : ℤ)).toNat))
          (fun ii _ ↦ (((ii.1 : ℤ) - (j₁ : ℤ)) / (e : ℤ), ((ii.2 : ℤ) - (j₂ : ℤ)) / (e : ℤ)))
          ?_ ?_ ?_ ?_ ?_
        · intro ⟨m₁, m₂⟩ hp
          rw [Finset.mem_antidiagonal] at hp
          simp only [HahnSeries.mem_support, nodeLeftCoeff_coeff] at hp
          have h1 : 0 ≤ (e : ℤ) * m₁ + (j₁ : ℤ) := by by_contra h; simp [h] at hp
          have h2 : 0 ≤ (e : ℤ) * m₂ + (j₂ : ℤ) := by by_contra h; simp [h] at hp
          have ha_ne : PowerSeries.coeff ((e : ℤ) * m₁ + (j₁ : ℤ)).toNat
              (PowerSeries.coeff j₁ a.1) ≠ 0 := by simpa [h1] using hp.1
          have hb_ne : PowerSeries.coeff ((e : ℤ) * m₂ + (j₂ : ℤ)).toNat
              (PowerSeries.coeff j₂ b.1) ≠ 0 := by simpa [h2] using hp.2.1
          simp only [T₂, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
          refine ⟨?_, mul_ne_zero ha_ne hb_ne⟩
          have hsum' : ((e : ℤ) * m₁ + (j₁ : ℤ)) + ((e : ℤ) * m₂ + (j₂ : ℤ)) = (N : ℤ) := by
            have := hp.2.2
            have : (j : ℤ) = (j₁ : ℤ) + (j₂ : ℤ) := by omega
            nlinarith
          omega
        · intro ⟨i₁, i₂⟩ hii
          simp only [T₂, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hii
          have ha_ne := left_ne_zero_of_mul hii.2
          have hb_ne := right_ne_zero_of_mul hii.2
          have hd₁ := a.2 i₁ j₁ ha_ne
          have hd₂ := b.2 i₂ j₂ hb_ne
          have hm₁ : (e : ℤ) * (((i₁ : ℤ) - (j₁ : ℤ)) / (e : ℤ)) + (j₁ : ℤ) = (i₁ : ℤ) := by
            have := Int.mul_ediv_cancel' hd₁; linarith
          have hm₂ : (e : ℤ) * (((i₂ : ℤ) - (j₂ : ℤ)) / (e : ℤ)) + (j₂ : ℤ) = (i₂ : ℤ) := by
            have := Int.mul_ediv_cancel' hd₂; linarith
          rw [Finset.mem_antidiagonal]
          simp only [HahnSeries.mem_support, nodeLeftCoeff_coeff, hm₁, hm₂, Nat.cast_nonneg,
            ↓reduceIte, Int.toNat_natCast]
          refine ⟨ha_ne, hb_ne, ?_⟩
          have hsum_e : (e : ℤ) * ((((i₁ : ℤ) - (j₁ : ℤ)) / (e : ℤ)) +
              (((i₂ : ℤ) - (j₂ : ℤ)) / (e : ℤ))) = (e : ℤ) * m := by
            linarith [hm₁, hm₂, hN, hjj, hii.1]
          exact mul_left_cancel₀ (by omega : (e : ℤ) ≠ 0) hsum_e
        · intro ⟨m₁, m₂⟩ hp
          rw [Finset.mem_antidiagonal] at hp
          simp only [HahnSeries.mem_support, nodeLeftCoeff_coeff] at hp
          have h1 : 0 ≤ (e : ℤ) * m₁ + (j₁ : ℤ) := by by_contra h; simp [h] at hp
          have h2 : 0 ≤ (e : ℤ) * m₂ + (j₂ : ℤ) := by by_contra h; simp [h] at hp
          ext <;> dsimp <;> rw [Int.toNat_of_nonneg (by assumption)] <;>
            simp [Int.mul_ediv_cancel_left _ (by omega : (e : ℤ) ≠ 0)]
        · intro ⟨i₁, i₂⟩ hii
          simp only [T₂, Finset.mem_filter] at hii
          have hd₁ := a.2 i₁ j₁ (left_ne_zero_of_mul hii.2)
          have hd₂ := b.2 i₂ j₂ (right_ne_zero_of_mul hii.2)
          have hm₁ : (e : ℤ) * (((i₁ : ℤ) - (j₁ : ℤ)) / (e : ℤ)) + (j₁ : ℤ) = (i₁ : ℤ) := by
            have := Int.mul_ediv_cancel' hd₁; linarith
          have hm₂ : (e : ℤ) * (((i₂ : ℤ) - (j₂ : ℤ)) / (e : ℤ)) + (j₂ : ℤ) = (i₂ : ℤ) := by
            have := Int.mul_ediv_cancel' hd₂; linarith
          ext <;> simp [hm₁, hm₂]
        · intro ⟨m₁, m₂⟩ hp
          rw [Finset.mem_antidiagonal] at hp
          simp only [HahnSeries.mem_support, nodeLeftCoeff_coeff] at hp
          have h1 : 0 ≤ (e : ℤ) * m₁ + (j₁ : ℤ) := by by_contra h; simp [h] at hp
          have h2 : 0 ≤ (e : ℤ) * m₂ + (j₂ : ℤ) := by by_contra h; simp [h] at hp
          simp [nodeLeftCoeff_coeff, h1, h2]
      · refine Finset.sum_eq_zero fun ⟨m₁, m₂⟩ hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        simp only [HahnSeries.mem_support, nodeLeftCoeff_coeff] at hp
        have h1 : 0 ≤ (e : ℤ) * m₁ + (j₁ : ℤ) := by by_contra h; simp [h] at hp
        have h2 : 0 ≤ (e : ℤ) * m₂ + (j₂ : ℤ) := by by_contra h; simp [h] at hp
        exfalso
        apply hmj
        have : (e : ℤ) * m + (j : ℤ) = ((e : ℤ) * m₁ + (j₁ : ℤ)) + ((e : ℤ) * m₂ + (j₂ : ℤ)) := by
          have := hp.2.2
          have : (j : ℤ) = (j₁ : ℤ) + (j₂ : ℤ) := by omega
          nlinarith
        linarith
    rw [Finset.sum_congr rfl hsum]
    split_ifs with hmj
    · rw [Subring.coe_mul, PowerSeries.coeff_mul, map_sum]
    · simp

/-- The right branch embedding `nodeSubring K e →+* (K⸨v⸩)⟦π⟧`, obtained by composing
`nodeToLeft` with the swap involution `nodeSwap`. -/
noncomputable def nodeToRight {e : ℕ} (he : 1 ≤ e) :
    nodeSubring K e →+* PowerSeries (LaurentSeries K) :=
  (nodeToLeft K he).comp (nodeSwap K e).toRingHom

@[simp]
theorem coeff_coeff_nodeToLeft {e : ℕ} (he : 1 ≤ e) (h : nodeSubring K e) (j : ℕ) (m : ℤ) :
    (PowerSeries.coeff j (nodeToLeft K he h)).coeff m =
      if 0 ≤ (e : ℤ) * m + (j : ℤ) then
        PowerSeries.coeff ((e : ℤ) * m + (j : ℤ)).toNat (PowerSeries.coeff j h.1)
      else 0 := by
  simp [nodeToLeft]

@[simp]
theorem coeff_coeff_nodeToRight {e : ℕ} (he : 1 ≤ e) (h : nodeSubring K e) (i : ℕ) (m : ℤ) :
    (PowerSeries.coeff i (nodeToRight K he h)).coeff m =
      if 0 ≤ (e : ℤ) * m + (i : ℤ) then
        PowerSeries.coeff i (PowerSeries.coeff ((e : ℤ) * m + (i : ℤ)).toNat h.1)
      else 0 := by
  simp [nodeToRight, coeff_coeff_nodeToLeft, coeff_coeff_nodeSwap]

/-- `nodeToLeft` is injective on `nodeSubring K e`. -/
theorem injective_nodeToLeft {e : ℕ} (he : 1 ≤ e) :
    Function.Injective (nodeToLeft K he) := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  apply Subtype.ext
  ext j i
  by_contra hne
  have hdvd := h.2 i j hne
  let m : ℤ := ((i : ℤ) - (j : ℤ)) / (e : ℤ)
  have hm : (e : ℤ) * m + (j : ℤ) = (i : ℤ) := by
    have := Int.mul_ediv_cancel' hdvd; linarith
  have hc := congrArg (fun f ↦ (PowerSeries.coeff j f).coeff m) hh
  simp only [coeff_coeff_nodeToLeft, hm, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
    map_zero, HahnSeries.coeff_zero] at hc
  exact hne hc

/-- `nodeToRight` is injective on `nodeSubring K e`. -/
theorem injective_nodeToRight {e : ℕ} (he : 1 ≤ e) :
    Function.Injective (nodeToRight K he) :=
  (injective_nodeToLeft K he).comp (nodeSwap K e).injective

/-- Reduction mod `π` on the left branch is regular at `u = 0` (no negative powers of `u`). -/
theorem nodeToLeft_constantCoeff_neg {e : ℕ} (he : 1 ≤ e) (h : nodeSubring K e)
    {m : ℤ} (hm : m < 0) :
    (PowerSeries.constantCoeff (nodeToLeft K he h)).coeff m = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_coeff_nodeToLeft]
  have hneg : ¬ (0 ≤ (e : ℤ) * m + ((0 : ℕ) : ℤ)) := by
    simp only [Nat.cast_zero, add_zero]
    have he' : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he
    nlinarith
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hle hneg

/-- Reduction mod `π` on the right branch is regular at `v = 0` (no negative powers of `v`). -/
theorem nodeToRight_constantCoeff_neg {e : ℕ} (he : 1 ≤ e) (h : nodeSubring K e)
    {m : ℤ} (hm : m < 0) :
    (PowerSeries.constantCoeff (nodeToRight K he h)).coeff m = 0 :=
  nodeToLeft_constantCoeff_neg K he (nodeSwap K e h) hm

/-- **Node matching mod `π`**: evaluating the left reduction mod `π` at `u = 0` gives the same
scalar as evaluating the right reduction mod `π` at `v = 0` (namely the constant term `h₀₀`). -/
theorem nodeToLeft_constantCoeff_eq_nodeToRight {e : ℕ} (he : 1 ≤ e) (h : nodeSubring K e) :
    (PowerSeries.constantCoeff (nodeToLeft K he h)).coeff 0 =
      (PowerSeries.constantCoeff (nodeToRight K he h)).coeff 0 := by
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_coeff_nodeToLeft,
    coeff_coeff_nodeToRight]
  simp

/-- **Left slope inequality at an `A_{e-1}` node**: for any nonzero `h ∈ nodeSubring K e`,
if `vL` is the `π`-order of `nodeToLeft h`, `vR` is the `π`-order of `nodeToRight h`, and
`ordL` is the `u`-order of the leading `π^{vL}`-coefficient of `nodeToLeft h`, then
`e * ordL + vL ≥ vR`. -/
theorem node_left_slope_bound {e : ℕ} (he : 1 ≤ e) {h : nodeSubring K e} (hh : h ≠ 0) :
    let vL : ℕ := (nodeToLeft K he h).order.toNat
    let vR : ℕ := (nodeToRight K he h).order.toNat
    let ordL : ℤ := (PowerSeries.coeff vL (nodeToLeft K he h)).order
    (vR : ℤ) ≤ (e : ℤ) * ordL + (vL : ℤ) := by
  intro vL vR ordL
  have hL_ne : nodeToLeft K he h ≠ 0 :=
    fun h0 ↦ hh ((injective_nodeToLeft K he) (by rwa [map_zero]))
  have hR_ne : nodeToRight K he h ≠ 0 :=
    fun h0 ↦ hh ((injective_nodeToRight K he) (by rwa [map_zero]))
  have hordL_fin : (nodeToLeft K he h).order = (vL : ℕ∞) :=
    (ENat.natCast_toNat_eq_self.mpr (PowerSeries.order_eq_top.not.mpr hL_ne)).symm
  have hordR_fin : (nodeToRight K he h).order = (vR : ℕ∞) :=
    (ENat.natCast_toNat_eq_self.mpr (PowerSeries.order_eq_top.not.mpr hR_ne)).symm
  have hleadL_ne : PowerSeries.coeff vL (nodeToLeft K he h) ≠ 0 :=
    PowerSeries.coeff_order hL_ne
  have hcoeff_ne : (PowerSeries.coeff vL (nodeToLeft K he h)).coeff ordL ≠ 0 :=
    HahnSeries.coeff_order_eq_zero.not.mpr hleadL_ne
  rw [coeff_coeff_nodeToLeft] at hcoeff_ne
  have hnn : 0 ≤ (e : ℤ) * ordL + (vL : ℤ) := by
    by_contra hlt; simp [hlt] at hcoeff_ne
  have hmon_ne : PowerSeries.coeff ((e : ℤ) * ordL + (vL : ℤ)).toNat
      (PowerSeries.coeff vL h.1) ≠ 0 := by
    simpa [hnn] using hcoeff_ne
  by_contra hlt
  push Not at hlt
  set i0 : ℕ := ((e : ℤ) * ordL + (vL : ℤ)).toNat
  have hi0_lt : i0 < vR := by omega
  have hR_zero : PowerSeries.coeff i0 (nodeToRight K he h) = 0 :=
    PowerSeries.coeff_of_lt_order i0 (by rw [hordR_fin]; exact_mod_cast hi0_lt)
  have hR_coeff := congrArg (fun s : LaurentSeries K ↦ s.coeff (-ordL)) hR_zero
  have hrel : (e : ℤ) * (-ordL) + (i0 : ℤ) = (vL : ℤ) := by
    have : (i0 : ℤ) = (e : ℤ) * ordL + (vL : ℤ) := Int.toNat_of_nonneg hnn
    linarith
  rw [coeff_coeff_nodeToRight, hrel] at hR_coeff
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, HahnSeries.coeff_zero] at hR_coeff
  exact hmon_ne hR_coeff

/-- **Right slope inequality at an `A_{e-1}` node**: symmetrically, `e * ordR + vR ≥ vL`. -/
theorem node_right_slope_bound {e : ℕ} (he : 1 ≤ e) {h : nodeSubring K e} (hh : h ≠ 0) :
    let vL : ℕ := (nodeToLeft K he h).order.toNat
    let vR : ℕ := (nodeToRight K he h).order.toNat
    let ordR : ℤ := (PowerSeries.coeff vR (nodeToRight K he h)).order
    (vL : ℤ) ≤ (e : ℤ) * ordR + (vR : ℤ) := by
  have hswap_ne : nodeSwap K e h ≠ 0 := fun h0 ↦
    hh ((nodeSwap K e).injective (by rwa [map_zero]))
  have hbound := node_left_slope_bound K he hswap_ne
  have hLR : nodeToLeft K he (nodeSwap K e h) = nodeToRight K he h := rfl
  have hRL : nodeToRight K he (nodeSwap K e h) = nodeToLeft K he h := by
    change nodeToLeft K he (nodeSwap K e (nodeSwap K e h)) = nodeToLeft K he h
    have : nodeSwap K e (nodeSwap K e h) = h := Subtype.ext (PowerSeries.swap_swap h.1)
    rw [this]
  simpa only [hLR, hRL] using hbound

/-- **Corner matching at an `A_{e-1}` node**: when equality holds in both slope bounds
(`e * ordL + vL = vR` and `e * ordR + vR = vL`), the leading `u`-coefficient on the left
equals the leading `v`-coefficient on the right (both equal `h_{vR, vL}`). -/
theorem node_corner_coeff_eq {e : ℕ} (he : 1 ≤ e) {h : nodeSubring K e}
    (hEqL : (e : ℤ) * (PowerSeries.coeff (nodeToLeft K he h).order.toNat
      (nodeToLeft K he h)).order + ((nodeToLeft K he h).order.toNat : ℤ) =
      ((nodeToRight K he h).order.toNat : ℤ))
    (hEqR : (e : ℤ) * (PowerSeries.coeff (nodeToRight K he h).order.toNat
      (nodeToRight K he h)).order + ((nodeToRight K he h).order.toNat : ℤ) =
      ((nodeToLeft K he h).order.toNat : ℤ)) :
    (PowerSeries.coeff (nodeToLeft K he h).order.toNat (nodeToLeft K he h)).leadingCoeff =
      (PowerSeries.coeff (nodeToRight K he h).order.toNat (nodeToRight K he h)).leadingCoeff := by
  set vL := (nodeToLeft K he h).order.toNat
  set vR := (nodeToRight K he h).order.toNat
  set sL := PowerSeries.coeff vL (nodeToLeft K he h)
  set sR := PowerSeries.coeff vR (nodeToRight K he h)
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq]
  rw [coeff_coeff_nodeToLeft, coeff_coeff_nodeToRight, hEqL, hEqR]
  simp

end NodeRing

section NonTorsionElliptic

variable (k : Type u) [Field k]

/-- An explicit elliptic Weierstrass curve over any field `k` (all characteristics):
`y² + y = x³` (`Δ = -27`) when `(3 : k) ≠ 0`, and `y² = x³ - x` (`Δ = 64`) when `(3 : k) = 0`. -/
noncomputable def bridgeWeierstrassCurve : WeierstrassCurve.Affine k := by
  classical
  exact if (3 : k) ≠ 0 then
    ⟨0, 0, 1, 0, 0⟩
  else
    ⟨0, 0, 0, -1, 0⟩

/-- `bridgeWeierstrassCurve k` is always elliptic (`Δ` is a unit in `k`). -/
theorem isElliptic_bridgeWeierstrassCurve :
    (bridgeWeierstrassCurve k).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  unfold bridgeWeierstrassCurve
  split_ifs with h3
  · have hΔ : (⟨0, 0, 1, 0, 0⟩ : WeierstrassCurve.Affine k).Δ = -27 := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    rw [hΔ, isUnit_iff_ne_zero]
    have : (-27 : k) = -(3 * 3 * 3) := by norm_num
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h3 h3) h3)
  · push Not at h3
    have hΔ : (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve.Affine k).Δ = 64 := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      norm_num
    rw [hΔ, isUnit_iff_ne_zero]
    have h2 : (2 : k) ≠ 0 := by
      intro h20
      have h1 : (1 : k) = 0 := by
        have : (1 : k) = 3 - 2 := by norm_num
        rw [this, h3, h20, sub_zero]
      exact one_ne_zero h1
    have : (64 : k) = 2 ^ 6 := by norm_num
    rw [this]
    exact pow_ne_zero 6 h2

/-- **Existence of a non-torsion elliptic bridge over an algebraically closed extension**:
for every field `k : Type u`, there exists an algebraically closed field extension `K : Type u`
of `k` (hence of the same characteristic), an elliptic Weierstrass curve `WK` over `K`, and two
places `p, q` of `WK.FunctionField` distinct from each other and from `Place.infinity WK` such
that `n • ((q) - (p))` is never principal for `n ≠ 0`. -/
theorem exists_nonTorsionEllipticBridge :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K)
      (WK : WeierstrassCurve.Affine K) (_ : WK.IsElliptic)
      (p q : Place K WK.FunctionField),
      Place.infinity WK ≠ p ∧ Place.infinity WK ≠ q ∧ p ≠ q ∧
      ∀ n : ℤ, n ≠ 0 →
        ¬ (Place.orderSystem WK.isFunctionField).LinearlyEquivalent
            (n • (WeilDivisor.ofPoint q - WeilDivisor.ofPoint p)) 0 := by
  classical
  let W : WeierstrassCurve.Affine k := bridgeWeierstrassCurve k
  have : W.IsElliptic := isElliptic_bridgeWeierstrassCurve k
  let K : Type u := AlgebraicClosure W.FunctionField
  let _ : Field K := inferInstance
  let _ : Algebra W.FunctionField K := inferInstance
  let _ : Algebra k K := inferInstance
  let _ : IsScalarTower k W.FunctionField K := inferInstance
  let _ : IsAlgClosed K := inferInstance
  let WK : WeierstrassCurve.Affine K := W.baseChange K
  have : WK.IsElliptic := inferInstance
  let E : Type u := WK.FunctionField
  have hE : IsFunctionField K E := WK.isFunctionField
  let ι : W.FunctionField →ₐ[k] K := IsScalarTower.toAlgHom k W.FunctionField K
  let Q : WK.Point := WeierstrassCurve.Affine.Point.map ι W.genericPoint
  let O : Place K E := Place.infinity WK
  let p : Place K E := (WK.pointEquivDegreeOnePlace Q).1
  let q : Place K E := (WK.pointEquivDegreeOnePlace (2 • Q)).1
  have hQ_nt : ∀ n : ℤ, n ≠ 0 → n • Q ≠ 0 := by
    intro n hn h0
    have hmap : WeierstrassCurve.Affine.Point.map ι (n • W.genericPoint) = 0 := by
      simpa [Q, map_zsmul] using h0
    have hgen0 : n • W.genericPoint = 0 := by
      cases hP : n • W.genericPoint with
      | zero => rfl
      | some x y hxy =>
        rw [hP, WeierstrassCurve.Affine.Point.map_some] at hmap
        exact absurd hmap (by simp)
    exact W.zsmul_genericPoint_ne_zero hn hgen0
  have hOp : O ≠ p := by
    intro heq
    have h0 : (0 : WK.Point) = Q := by
      apply WK.pointEquivDegreeOnePlace.injective
      apply Subtype.ext
      rw [WeierstrassCurve.Affine.Point.zero_def, WK.coe_pointEquivDegreeOnePlace_zero]
      exact heq
    exact hQ_nt 1 one_ne_zero (by simpa using h0.symm)
  have hOq : O ≠ q := by
    intro heq
    have h0 : (0 : WK.Point) = 2 • Q := by
      apply WK.pointEquivDegreeOnePlace.injective
      apply Subtype.ext
      rw [WeierstrassCurve.Affine.Point.zero_def, WK.coe_pointEquivDegreeOnePlace_zero]
      exact heq
    have h0' : (2 : ℤ) • Q = 0 := by
      have : (2 : ℤ) • Q = 2 • Q := by rw [two_zsmul, two_smul]
      rw [this, ← h0]
    exact hQ_nt 2 (by norm_num) h0'
  have hpq : p ≠ q := by
    intro heq
    have h12 : Q = 2 • Q := by
      apply WK.pointEquivDegreeOnePlace.injective
      exact Subtype.ext heq
    have hQ0 : (1 : ℤ) • Q = 0 := by
      have hsub : 2 • Q - Q = 0 := sub_eq_zero.mpr h12.symm
      simpa [two_smul] using hsub
    exact hQ_nt 1 one_ne_zero hQ0
  have hnt : ∀ n : ℤ, n ≠ 0 →
      ¬ (Place.orderSystem hE).LinearlyEquivalent
          (n • (WeilDivisor.ofPoint q - WeilDivisor.ofPoint p)) 0 := by
    intro n hn hlin
    obtain ⟨fa, hfa⟩ :=
      (Place.orderSystem hE).linearlyEquivalent_iff_exists_principalDivisor.mp hlin
    let z : Eˣ := Additive.toMul fa
    have hz : Divisor.principal hE z = n • (WeilDivisor.ofPoint q - WeilDivisor.ofPoint p) := by
      rw [← Divisor.principalDivisor_eq hE fa, hfa, sub_zero]
    let D0 : (Divisor.degree (k := K) (F := E)).ker :=
      n • ⟨WeilDivisor.ofPoint q - WeilDivisor.ofPoint p,
        WK.ofPoint_sub_ofPoint_mem_ker_degree (2 • Q) Q⟩
    have hsum0 : WK.divisorSum D0 = 0 :=
      WK.divisorSum_eq_zero_iff.mpr ⟨z, hz⟩
    have hsum_val : WK.divisorSum D0 = n • Q := by
      simp only [D0, map_zsmul]
      congr 1
      exact (WK.divisorSum_ofPoint_sub_ofPoint (2 • Q) Q).trans
        (by rw [two_smul, add_sub_cancel_right])
    rw [hsum_val] at hsum0
    exact hQ_nt n hn hsum0
  exact ⟨K, inferInstance, inferInstance, inferInstance, WK, inferInstance, p, q, hOp, hOq, hpq,
    hnt⟩

end NonTorsionElliptic

end AlgebraicGeometry
