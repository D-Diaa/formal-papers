module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.StringGroup.NormalForm
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.GCDMonoid.Finset

/-!
# Geigle–Lenzing String Groups: Torsion, Rank-One Splitting, and Weight-One Elimination

Torsion structure, rank-one splitting, pairwise-coprimality criterion, weight-one elimination,
and concrete witnesses for the Geigle–Lenzing string group `StringGroup p`:

1. **Degree surjectivity, modular projection, and torsion kernel**: surjectivity of `degree p`,
   coordinatewise modular residue map `modProj`, weighted modular sum `weightModHom`, canonical
   isomorphism `kerDegreeAddEquiv : (degree p).ker ≃+ (weightModHom p).ker`, coincidence of
   `(degree p).ker` with torsion elements (`mem_ker_degree_iff_isOfFinAddOrder`), finiteness, and
   exact order formula `Nat.card (degree p).ker = (∏ i, p i) / lcmWeight p`.
2. **Rank-one splitting and coprimality criterion**: explicit splitting
   `splittingAddEquiv : StringGroup p ≃+ ℤ × (degree p).ker` from any degree-one section,
   `exists_splitting_addEquiv`, and the pairwise-coprimality characterizations of trivial kernel,
   bijectivity of `degree p`, and torsion-freeness (`isAddTorsionFree_iff_pairwise_coprime`).
3. **Weight-one elimination**: invariance of `lcmWeight` and `orbifoldEulerChar` under dropping a
   weight-one entry, order-preserving additive isomorphism
   `elimWeightOneAddEquiv : StringGroup p ≃+ StringGroup (p ∘ k.succAbove)` preserving the
   canonical element, dualizing element, degree, and effective order.
4. **Concrete witnesses**: nontriviality instances and explicit computations for `![2, 2]`
   (nontrivial $2$-torsion), `![2, 3]`, and `![2, 3, 5]` (torsion-free domestic).

## Main declarations

* `AlgebraicGeometry.StringGroup.exists_degree_eq_one`,
  `AlgebraicGeometry.StringGroup.degree_surjective`
* `AlgebraicGeometry.StringGroup.modProj`, `AlgebraicGeometry.StringGroup.weightModHom`,
  `AlgebraicGeometry.StringGroup.kerDegreeAddEquiv`,
  `AlgebraicGeometry.StringGroup.mem_ker_degree_iff_isOfFinAddOrder`,
  `AlgebraicGeometry.StringGroup.finite_ker_degree`,
  `AlgebraicGeometry.StringGroup.natCard_ker_degree`
* `AlgebraicGeometry.StringGroup.splittingAddEquiv`,
  `AlgebraicGeometry.StringGroup.exists_splitting_addEquiv`,
  `AlgebraicGeometry.StringGroup.ker_degree_eq_bot_iff_pairwise_coprime`,
  `AlgebraicGeometry.StringGroup.bijective_degree_iff_pairwise_coprime`,
  `AlgebraicGeometry.StringGroup.isAddTorsionFree_iff_pairwise_coprime`
* `AlgebraicGeometry.StringGroup.elimWeightOneAddEquiv`,
  `AlgebraicGeometry.StringGroup.elimWeightOneAddEquiv_dualizing`,
  `AlgebraicGeometry.StringGroup.degree_elimWeightOneAddEquiv`,
  `AlgebraicGeometry.StringGroup.elimWeightOneAddEquiv_le_iff`
* `AlgebraicGeometry.StringGroup.instNontrivialOfPos`,
  `AlgebraicGeometry.StringGroup.instNontrivialTwoTwo`
-/

public section

namespace AlgebraicGeometry

namespace StringGroup

/-! ### 1. Torsion subgroup, rank-one splitting, and coprimality criterion -/

section TorsionAndSplitting

private lemma gcd_div_lcmWeight_eq_one {t : ℕ} {p : Fin t → ℕ} [Nonempty (Fin t)]
    (hp : ∀ i, 0 < p i) : Finset.univ.gcd (fun i : Fin t ↦ lcmWeight p / p i) = 1 := by
  set f : Fin t → ℕ := fun i ↦ lcmWeight p / p i
  set g : ℕ := Finset.univ.gcd f
  obtain ⟨i₀⟩ := ‹Nonempty (Fin t)›
  have hg_pos : 0 < g := Nat.pos_of_ne_zero <| Finset.gcd_ne_zero_iff.mpr
    ⟨i₀, Finset.mem_univ i₀,
      (Nat.div_pos (Nat.le_of_dvd (lcmWeight_pos hp) (dvd_lcmWeight p i₀)) (hp i₀)).ne'⟩
  have hg_dvd_lcm : g ∣ lcmWeight p :=
    (Finset.gcd_dvd (f := f) (Finset.mem_univ i₀)).trans (Nat.div_dvd_of_dvd (dvd_lcmWeight p i₀))
  have hlcm_dvd : lcmWeight p ∣ lcmWeight p / g := lcmWeight_dvd_iff.mpr fun i ↦ by
    obtain ⟨m, hm⟩ := Finset.gcd_dvd (f := f) (Finset.mem_univ i)
    refine ⟨m, ?_⟩
    have h1 : lcmWeight p = g * (p i * m) := by
      calc lcmWeight p = p i * f i := (Nat.mul_div_cancel' (dvd_lcmWeight p i)).symm
        _ = g * (p i * m) := by rw [hm]; ring
    rw [h1, Nat.mul_div_right _ hg_pos]
  have hle : lcmWeight p ≤ lcmWeight p / g :=
    Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (lcmWeight_pos hp) hg_dvd_lcm) hg_pos) hlcm_dvd
  by_contra hne
  exact absurd (Nat.div_lt_self (lcmWeight_pos hp) (lt_of_le_of_ne hg_pos (Ne.symm hne)))
    (not_lt.mpr hle)

/-- For positive weights `0 < p i`, there exists `s : StringGroup p` with `degree p s = 1`. -/
theorem exists_degree_eq_one {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    ∃ s : StringGroup p, degree p s = 1 := by
  rcases t with _ | t
  · exact ⟨canonical p, by simp [degree_canonical, lcmWeight_empty]⟩
  · have : Nonempty (Fin (t + 1)) := ⟨0⟩
    obtain ⟨c, hc⟩ :=
      Finset.gcd_eq_one_iff_exists_sum_natCast_mul_eq_one.mp (gcd_div_lcmWeight_eq_one hp)
    exact ⟨∑ i : Fin (t + 1), c i • gen p i,
      by simpa [map_sum, map_zsmul, degree_gen, mul_comm] using hc⟩

/-- For positive weights `0 < p i`, `degree p : StringGroup p →+ ℤ` is surjective. -/
theorem degree_surjective {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    Function.Surjective (degree p) := by
  obtain ⟨s, hs⟩ := exists_degree_eq_one hp
  exact fun m ↦ ⟨m • s, by simp [map_zsmul, hs]⟩

/-- Coordinatewise modular residue homomorphism
`modProj p : StringGroup p →+ ∀ i : Fin t, ZMod (p i)`. -/
def modProj {t : ℕ} (p : Fin t → ℕ) : StringGroup p →+ ∀ i : Fin t, ZMod (p i) :=
  lift p (fun i ↦ Pi.single i 1) 0 fun i ↦ by
    ext j; by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]

/-- Definitional unfolding of `StringGroup.modProj`. -/
theorem modProj_def {t : ℕ} (p : Fin t → ℕ) :
    modProj p = lift p (fun i ↦ Pi.single i 1) 0 (fun i ↦ by
      ext j; by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]) := by rfl

/-- Evaluation of `modProj p` on an arm generator `gen p i`. -/
@[simp, grind =] theorem modProj_gen {t : ℕ} (p : Fin t → ℕ) (i : Fin t) :
    modProj p (gen p i) = Pi.single i 1 := lift_gen _ _ _ _ i

/-- `modProj p` vanishes on the canonical element `canonical p`. -/
@[simp, grind =] theorem modProj_canonical {t : ℕ} (p : Fin t → ℕ) :
    modProj p (canonical p) = 0 := lift_canonical _ _ _ _

/-- For positive weights `0 < p i`, the `i`-th coordinate of `modProj p y` is `coeffGen hp y i`. -/
theorem modProj_apply_of_pos {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) (y : StringGroup p)
    (i : Fin t) : modProj p y i = (coeffGen hp y i : ZMod (p i)) := by
  conv_lhs => rw [eq_sum_coeffGen_add_coeffCanonical hp y]
  simp only [map_add, map_sum, map_nsmul, map_zsmul, modProj_gen, modProj_canonical, smul_zero,
    add_zero, Finset.sum_apply, Pi.smul_apply]
  rw [Fintype.sum_eq_single i fun j hji ↦ by simp [Pi.single_eq_of_ne hji.symm]]; simp

/-- The coordinatewise modular projection `modProj p` is surjective. -/
theorem modProj_surjective {t : ℕ} (p : Fin t → ℕ) : Function.Surjective (modProj p) := fun r ↦ by
  classical
  choose a ha using fun i : Fin t ↦ ZMod.intCast_surjective (r i)
  refine ⟨∑ i : Fin t, a i • gen p i, funext fun i ↦ ?_⟩
  simp only [map_sum, map_zsmul, modProj_gen, Finset.sum_apply, Pi.smul_apply]
  rw [Fintype.sum_eq_single i fun j hji ↦ by simp [Pi.single_eq_of_ne hji.symm]]; simp [ha i]

private def zmodCoordHom {t : ℕ} (p : Fin t → ℕ) (i : Fin t) : ZMod (p i) →+ ZMod (lcmWeight p) :=
  ZMod.lift (p i) ⟨zmultiplesHom (ZMod (lcmWeight p))
      ((lcmWeight p / p i : ℕ) : ZMod (lcmWeight p)), by
    simp only [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul,
      Nat.mul_div_cancel' (dvd_lcmWeight p i), ZMod.natCast_self]⟩

private lemma zmodCoordHom_intCast {t : ℕ} (p : Fin t → ℕ) (i : Fin t) (a : ℤ) :
    zmodCoordHom p i (a : ZMod (p i)) = a • ((lcmWeight p / p i : ℕ) : ZMod (lcmWeight p)) :=
  ZMod.lift_coe _ _ a

private lemma zmodCoordHom_natCast {t : ℕ} (p : Fin t → ℕ) (i : Fin t) (a : ℕ) :
    zmodCoordHom p i (a : ZMod (p i)) = ((a * (lcmWeight p / p i) : ℕ) : ZMod (lcmWeight p)) := by
  simpa [nsmul_eq_mul] using zmodCoordHom_intCast p i a

/-- Modular weighted-sum homomorphism
`weightModHom p : (∀ i : Fin t, ZMod (p i)) →+ ZMod (lcmWeight p)`. -/
def weightModHom {t : ℕ} (p : Fin t → ℕ) : (∀ i : Fin t, ZMod (p i)) →+ ZMod (lcmWeight p) where
  toFun r := ∑ i : Fin t, zmodCoordHom p i (r i)
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

/-- Evaluation of `weightModHom p` on a tuple of natural-number residues. -/
theorem weightModHom_natCast {t : ℕ} (p : Fin t → ℕ) (a : Fin t → ℕ) :
    weightModHom p (fun i ↦ (a i : ZMod (p i))) =
      ((∑ i : Fin t, a i * (lcmWeight p / p i) : ℕ) : ZMod (lcmWeight p)) := by
  change ∑ i : Fin t, zmodCoordHom p i (a i : ZMod (p i)) = _
  simp_rw [zmodCoordHom_natCast]; norm_cast

/-- Explicit formula for `weightModHom p r` using `ZMod.val` when `0 < p i`. -/
theorem weightModHom_apply_of_pos {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (r : ∀ i : Fin t, ZMod (p i)) : weightModHom p r =
      ((∑ i : Fin t, (r i).val * (lcmWeight p / p i) : ℕ) : ZMod (lcmWeight p)) := by
  have hcast : r = fun i ↦ ((r i).val : ZMod (p i)) := funext fun i ↦ by
    have : NeZero (p i) := ⟨(hp i).ne'⟩
    exact (ZMod.natCast_zmod_val (r i)).symm
  conv_lhs => rw [hcast]
  exact weightModHom_natCast p (fun i ↦ (r i).val)

/-- Compatibility identity `weightModHom p (modProj p y) = (degree p y : ZMod (lcmWeight p))`. -/
@[simp, grind =] theorem weightModHom_comp_modProj {t : ℕ} (p : Fin t → ℕ) (y : StringGroup p) :
    weightModHom p (modProj p y) = (degree p y : ZMod (lcmWeight p)) := by
  have hcomp : (weightModHom p).comp (modProj p) =
      (Int.castAddHom (ZMod (lcmWeight p))).comp (degree p) := by
    ext i
    · simp only [AddMonoidHom.comp_apply, modProj_gen, degree_gen, Int.coe_castAddHom,
        Int.cast_natCast]
      let singleOne : ∀ k : Fin t, ZMod (p k) := Pi.single i 1
      change ∑ j : Fin t, zmodCoordHom p j (singleOne j) = _
      rw [Fintype.sum_eq_single i fun j hji ↦ by simp [singleOne, Pi.single_eq_of_ne hji]]
      simpa [singleOne] using zmodCoordHom_natCast p i 1
    · simp [modProj_canonical, degree_canonical]
  exact DFunLike.congr_fun hcomp y

/-- For positive weights `0 < p i`, `weightModHom p` is surjective. -/
theorem weightModHom_surjective {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    Function.Surjective (weightModHom p) := fun z ↦ by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
  obtain ⟨y, hy⟩ := degree_surjective hp m
  exact ⟨modProj p y, by rw [weightModHom_comp_modProj, hy]⟩

/-- Canonical additive isomorphism `(degree p).ker ≃+ (weightModHom p).ker` for `0 < p i`. -/
def kerDegreeAddEquiv {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    (degree p).ker ≃+ (weightModHom p).ker where
  toFun y := ⟨modProj p y.1, by
    rw [AddMonoidHom.mem_ker, weightModHom_comp_modProj, AddMonoidHom.mem_ker.mp y.2,
      Int.cast_zero]⟩
  invFun r := ⟨∑ i : Fin t, (r.1 i).val • gen p i -
      (((∑ i : Fin t, (r.1 i).val * (lcmWeight p / p i)) / lcmWeight p : ℕ) : ℤ) • canonical p, by
    rw [AddMonoidHom.mem_ker]
    have hr := AddMonoidHom.mem_ker.mp r.2
    rw [weightModHom_apply_of_pos hp, ZMod.natCast_eq_zero_iff] at hr
    rw [map_sub, map_sum, map_zsmul, degree_canonical]
    simp only [map_nsmul, degree_gen, nsmul_eq_mul, smul_eq_mul]
    have hmul : (((∑ i : Fin t, (r.1 i).val * (lcmWeight p / p i)) / lcmWeight p : ℕ) : ℤ) *
        (lcmWeight p : ℤ) =
          ∑ i : Fin t, ((r.1 i).val : ℤ) * ((lcmWeight p / p i : ℕ) : ℤ) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hr]; push_cast; rfl
    rw [hmul, sub_self]⟩
  left_inv y := by
    ext1
    have hy_deg : degree p y.1 = 0 := y.2
    have hval : ∀ i : Fin t, (modProj p y.1 i).val = coeffGen hp y.1 i := fun i ↦ by
      rw [modProj_apply_of_pos hp, ZMod.val_natCast, Nat.mod_eq_of_lt (coeffGen_lt hp y.1 i)]
    simp_rw [hval]
    set S : ℕ := ∑ i : Fin t, coeffGen hp y.1 i * (lcmWeight p / p i)
    have hsum_eq : (S : ℤ) = -coeffCanonical hp y.1 * (lcmWeight p : ℤ) := by
      have hd := congrArg (degree p) (eq_sum_coeffGen_add_coeffCanonical hp y.1)
      rw [hy_deg, map_add, map_sum] at hd
      simp only [map_nsmul, map_zsmul, degree_gen, degree_canonical, nsmul_eq_mul,
        smul_eq_mul] at hd
      have hS_cast :
          (S : ℤ) = ∑ i : Fin t, (coeffGen hp y.1 i : ℤ) * ((lcmWeight p / p i : ℕ) : ℤ) := by
        dsimp [S]; push_cast; rfl
      linarith
    have hcan_nonpos : coeffCanonical hp y.1 ≤ 0 := by
      have hnn : (0 : ℤ) ≤ (S : ℤ) := Nat.cast_nonneg S
      have hlcm_pos : (0 : ℤ) < (lcmWeight p : ℤ) := by exact_mod_cast lcmWeight_pos hp
      nlinarith
    have hdiv_eq : ((S / lcmWeight p : ℕ) : ℤ) = -coeffCanonical hp y.1 := by
      have hcast : ((-coeffCanonical hp y.1).toNat : ℤ) = -coeffCanonical hp y.1 :=
        Int.toNat_of_nonneg (by linarith)
      have hnat : S = (-coeffCanonical hp y.1).toNat * lcmWeight p :=
        Nat.cast_injective (R := ℤ) (by rw [Nat.cast_mul, hcast, hsum_eq])
      rw [hnat, Nat.mul_div_cancel _ (lcmWeight_pos hp), hcast]
    rw [hdiv_eq, neg_zsmul, sub_neg_eq_add, ← eq_sum_coeffGen_add_coeffCanonical hp y.1]
  right_inv r := by
    ext i; change modProj p _ i = r.1 i
    simp only [map_sub, map_sum, map_nsmul, map_zsmul, modProj_gen, modProj_canonical, smul_zero,
      sub_zero, Finset.sum_apply, Pi.smul_apply]
    rw [Fintype.sum_eq_single i fun j hji ↦ by simp [Pi.single_eq_of_ne hji.symm]]
    have : NeZero (p i) := ⟨(hp i).ne'⟩
    simp
  map_add' _ _ := by ext i; simp

/-- Underlying modular residue tuple of `kerDegreeAddEquiv hp y`. -/
@[simp, grind =] theorem kerDegreeAddEquiv_apply_coe {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (y : (degree p).ker) :
    ((kerDegreeAddEquiv hp y : (weightModHom p).ker) : ∀ i : Fin t, ZMod (p i)) =
      modProj p y.1 := by rfl

/-- Underlying `StringGroup p` element of `(kerDegreeAddEquiv hp).symm r`. -/
@[simp, grind =] theorem kerDegreeAddEquiv_symm_apply_coe {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) (r : (weightModHom p).ker) :
    (((kerDegreeAddEquiv hp).symm r : (degree p).ker) : StringGroup p) =
      ∑ i : Fin t, (r.1 i).val • gen p i -
        ((∑ i : Fin t, (r.1 i).val * (lcmWeight p / p i)) / lcmWeight p) • canonical p := by
  change _ - (((_ : ℕ) : ℤ) • canonical p) = _
  rw [natCast_zsmul]

/-- Every element in `(degree p).ker` is annihilated by `lcmWeight p`. -/
theorem lcmWeight_nsmul_eq_zero_of_mem_ker_degree {t : ℕ} {p : Fin t → ℕ}
    {y : StringGroup p} (hy : y ∈ (degree p).ker) : lcmWeight p • y = 0 := by
  rw [lcmWeight_nsmul_eq_degree_zsmul_canonical, AddMonoidHom.mem_ker.mp hy, zero_zsmul]

/-- For positive weights `0 < p i`, `(degree p).ker` coincides with the torsion elements. -/
theorem mem_ker_degree_iff_isOfFinAddOrder {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (y : StringGroup p) : y ∈ (degree p).ker ↔ IsOfFinAddOrder y :=
  ⟨fun hy ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨lcmWeight p, lcmWeight_pos hp, lcmWeight_nsmul_eq_zero_of_mem_ker_degree hy⟩,
    fun hy ↦ by
      obtain ⟨n, hn_pos, hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
      have hdeg : (n : ℤ) * degree p y = 0 := by simpa [nsmul_eq_mul] using congrArg (degree p) hny
      exact AddMonoidHom.mem_ker.mpr
        ((mul_eq_zero.mp hdeg).resolve_left (Nat.cast_ne_zero.mpr hn_pos.ne'))⟩

/-- For positive weights `0 < p i`, `(degree p).ker` is a finite subgroup. -/
theorem finite_ker_degree {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) : Finite (degree p).ker := by
  have : ∀ i : Fin t, NeZero (p i) := fun i ↦ ⟨(hp i).ne'⟩
  exact Finite.of_equiv (weightModHom p).ker (kerDegreeAddEquiv hp).symm.toEquiv

/-- Explicit order formula `Nat.card (degree p).ker = (∏ i, p i) / lcmWeight p` for `0 < p i`. -/
theorem natCard_ker_degree {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    Nat.card (degree p).ker = (∏ i : Fin t, p i) / lcmWeight p := by
  rw [Nat.card_congr (kerDegreeAddEquiv hp).toEquiv]
  have hcard := AddSubgroup.card_mul_index (weightModHom p).ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr (weightModHom_surjective hp),
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_zmod, Nat.card_pi] at hcard
  simp only [Nat.card_zmod] at hcard
  exact Nat.eq_div_of_mul_eq_left (lcmWeight_pos hp).ne' hcard

/-- Explicit rank-one splitting `StringGroup p ≃+ ℤ × (degree p).ker` associated to any section
element `s : StringGroup p` of degree `degree p s = 1`. -/
def splittingAddEquiv {t : ℕ} {p : Fin t → ℕ} (s : StringGroup p) (hs : degree p s = 1) :
    StringGroup p ≃+ ℤ × (degree p).ker where
  toFun y := (degree p y, ⟨y - degree p y • s, by
    rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, hs, smul_eq_mul, mul_one, sub_self]⟩)
  invFun pair := pair.1 • s + pair.2.1
  left_inv y := add_sub_cancel _ _
  right_inv := fun ⟨m, ⟨u, hu⟩⟩ ↦ by
    have hdeg : degree p (m • s + u) = m := by
      rw [map_add, map_zsmul, hs, AddMonoidHom.mem_ker.mp hu, smul_eq_mul, mul_one, add_zero]
    ext1
    · exact hdeg
    · ext1; dsimp; rw [hdeg]; exact add_sub_cancel_left _ _
  map_add' x y := by
    ext1
    · exact map_add _ _ _
    · ext1; dsimp; rw [map_add, add_zsmul]; abel

/-- First (`ℤ`) coordinate of `splittingAddEquiv s hs y`. -/
@[simp, grind =] theorem splittingAddEquiv_apply_fst {t : ℕ} {p : Fin t → ℕ} (s : StringGroup p)
    (hs : degree p s = 1) (y : StringGroup p) : (splittingAddEquiv s hs y).1 = degree p y := by rfl

/-- Underlying `StringGroup p` element of the torsion coordinate of `splittingAddEquiv s hs y`. -/
@[simp, grind =] theorem splittingAddEquiv_apply_snd_coe {t : ℕ} {p : Fin t → ℕ}
    (s : StringGroup p) (hs : degree p s = 1) (y : StringGroup p) :
    ((splittingAddEquiv s hs y).2 : StringGroup p) = y - degree p y • s := by rfl

/-- Inverse evaluation of `splittingAddEquiv s hs`. -/
@[simp, grind =] theorem splittingAddEquiv_symm_apply {t : ℕ} {p : Fin t → ℕ} (s : StringGroup p)
    (hs : degree p s = 1) (pair : ℤ × (degree p).ker) :
    (splittingAddEquiv s hs).symm pair = pair.1 • s + pair.2.1 := by rfl

/-- For positive weights `0 < p i`, `StringGroup p` splits as `ℤ × (degree p).ker`. -/
theorem exists_splitting_addEquiv {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    Nonempty (StringGroup p ≃+ ℤ × (degree p).ker) :=
  let ⟨s, hs⟩ := exists_degree_eq_one hp; ⟨splittingAddEquiv s hs⟩

private lemma lcmWeight_eq_prod_iff_pairwise_coprime {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) :
    lcmWeight p = ∏ i : Fin t, p i ↔ Pairwise fun i j ↦ Nat.Coprime (p i) (p j) := by
  rw [lcmWeight_def]
  refine ⟨fun heq i j hij ↦ ?_, fun hpair ↦ Finset.lcm_eq_prod fun i _ j _ hij ↦ hpair hij⟩
  change Nat.Coprime (p i) (p j); rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hfi : 1 ≤ (p i).factorization q :=
    hq_prime.factorization_pos_of_dvd (hp i).ne' (hq_dvd.trans (Nat.gcd_dvd_left _ _))
  have hfj : 1 ≤ (p j).factorization q :=
    hq_prime.factorization_pos_of_dvd (hp j).ne' (hq_dvd.trans (Nat.gcd_dvd_right _ _))
  have hlcm := Finset.factorization_lcm (s := Finset.univ) (f := p) (fun k _ ↦ (hp k).ne') q
  have hprod := Nat.factorization_prod (S := Finset.univ) (g := p) (fun k _ ↦ (hp k).ne')
  have h1 : (Finset.univ.lcm p).factorization q = (∏ k : Fin t, p k).factorization q := by rw [heq]
  rw [hlcm, show (∏ k : Fin t, p k).factorization q = ∑ k : Fin t, (p k).factorization q from
    by simpa using DFunLike.congr_fun hprod q] at h1
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩
    (fun k ↦ (p k).factorization q)
  rw [hm] at h1
  obtain ⟨k, hkm, hfk⟩ : ∃ k : Fin t, k ≠ m ∧ 1 ≤ (p k).factorization q :=
    if hmi : i = m then ⟨j, fun hjm ↦ hij (hmi.trans hjm.symm), hfj⟩ else ⟨i, hmi, hfi⟩
  have hsum :
      (p m).factorization q + (p k).factorization q ≤ ∑ x : Fin t, (p x).factorization q := by
    simpa [Finset.sum_pair hkm.symm] using
      Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ (p x).factorization q)
        (s := {m, k}) (t := Finset.univ) (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
  omega

/-- Coprimality criterion for triviality of `(degree p).ker`: for positive weights `0 < p i`,
`(degree p).ker = ⊥` if and only if the weights `p i` are pairwise coprime. -/
theorem ker_degree_eq_bot_iff_pairwise_coprime {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    (degree p).ker = ⊥ ↔ Pairwise fun i j ↦ Nat.Coprime (p i) (p j) := by
  have : Finite (degree p).ker := finite_ker_degree hp
  have hdvd : lcmWeight p ∣ ∏ i : Fin t, p i := by
    rw [lcmWeight_def]; exact Finset.lcm_dvd_prod Finset.univ p
  have hprod_pos : 0 < ∏ i : Fin t, p i :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hp i).ne')
  rw [← lcmWeight_eq_prod_iff_pairwise_coprime hp]
  refine ⟨fun hbot ↦ ?_, fun heq ↦ ?_⟩
  · have hcard : Nat.card (degree p).ker = 1 := hbot ▸ Nat.card_unique
    rw [natCard_ker_degree hp] at hcard
    have hmul := Nat.div_mul_cancel hdvd
    rwa [hcard, one_mul] at hmul
  · have hcard : Nat.card (degree p).ker = 1 := by
      rw [natCard_ker_degree hp, heq, Nat.div_self hprod_pos]
    have hsub : Subsingleton (degree p).ker := (Nat.card_eq_one_iff_unique.mp hcard).1
    ext y; simp only [AddSubgroup.mem_bot]
    exact ⟨fun hy ↦ congrArg Subtype.val (hsub.elim ⟨y, hy⟩ ⟨0, zero_mem _⟩),
      fun hy ↦ hy ▸ zero_mem _⟩

/-- For positive weights `0 < p i`, `degree p : StringGroup p →+ ℤ` is bijective iff the weights
are pairwise coprime. -/
theorem bijective_degree_iff_pairwise_coprime {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    Function.Bijective (degree p) ↔ Pairwise fun i j ↦ Nat.Coprime (p i) (p j) := by
  rw [← ker_degree_eq_bot_iff_pairwise_coprime hp, Function.Bijective,
    and_iff_left (degree_surjective hp), ← AddMonoidHom.ker_eq_bot_iff]

/-- For positive weights `0 < p i`, `StringGroup p` is torsion-free (`IsAddTorsionFree`) iff the
weights are pairwise coprime. -/
theorem isAddTorsionFree_iff_pairwise_coprime {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    IsAddTorsionFree (StringGroup p) ↔ Pairwise fun i j ↦ Nat.Coprime (p i) (p j) := by
  rw [← ker_degree_eq_bot_iff_pairwise_coprime hp, isAddTorsionFree_iff_not_isOfFinAddOrder]
  refine ⟨fun htf ↦ ?_, fun hbot y hne hy ↦ hne ?_⟩
  · ext y; simp only [AddSubgroup.mem_bot]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ zero_mem _⟩
    by_contra hne; exact htf hne ((mem_ker_degree_iff_isOfFinAddOrder hp y).mp hy)
  · have hmem : y ∈ (degree p).ker := (mem_ker_degree_iff_isOfFinAddOrder hp y).mpr hy
    rwa [hbot, AddSubgroup.mem_bot] at hmem

end TorsionAndSplitting

/-! ### 2. Weight-one elimination -/

section WeightOneElimination

/-- Dropping a weight-$1$ entry `p k = 1` leaves `lcmWeight` unchanged. -/
@[simp, grind =] theorem lcmWeight_comp_succAbove_of_eq_one {t : ℕ} {p : Fin (t + 1) → ℕ}
    (k : Fin (t + 1)) (hk : p k = 1) : lcmWeight (p ∘ k.succAbove) = lcmWeight p := by
  refine Nat.dvd_antisymm (lcmWeight_dvd_iff.mpr fun j ↦ dvd_lcmWeight p (k.succAbove j))
    (lcmWeight_dvd_iff.mpr fun i ↦ ?_)
  by_cases hik : i = k
  · subst hik; rw [hk]; exact one_dvd _
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
    exact dvd_lcmWeight (p ∘ k.succAbove) j

/-- Dropping a weight-$1$ entry `p k = 1` leaves `orbifoldEulerChar` unchanged. -/
@[simp, grind =] theorem orbifoldEulerChar_comp_succAbove_of_eq_one {t : ℕ} {p : Fin (t + 1) → ℕ}
    (k : Fin (t + 1)) (hk : p k = 1) :
    orbifoldEulerChar (p ∘ k.succAbove) = orbifoldEulerChar p := by
  rw [orbifoldEulerChar_def, orbifoldEulerChar_def, Fin.sum_univ_succAbove _ k]; simp [hk]

private def elimWeightOneHom {t : ℕ} {p : Fin (t + 1) → ℕ} (k : Fin (t + 1)) (hk : p k = 1) :
    StringGroup p →+ StringGroup (p ∘ k.succAbove) :=
  lift p (k.insertNth (canonical (p ∘ k.succAbove)) (fun j ↦ gen (p ∘ k.succAbove) j))
    (canonical (p ∘ k.succAbove)) fun i ↦ by
      by_cases hik : i = k
      · subst hik; simp [hk]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        simpa using nsmul_gen (p ∘ k.succAbove) j

private def elimWeightOneInvHom {t : ℕ} {p : Fin (t + 1) → ℕ} (k : Fin (t + 1)) :
    StringGroup (p ∘ k.succAbove) →+ StringGroup p :=
  lift (p ∘ k.succAbove) (fun j ↦ gen p (k.succAbove j)) (canonical p)
    (fun j ↦ nsmul_gen p (k.succAbove j))

/-- Weight-one elimination isomorphism `StringGroup p ≃+ StringGroup (p ∘ k.succAbove)` when
`p k = 1`, identifying `gen p k` with `canonical (p ∘ k.succAbove)`. -/
def elimWeightOneAddEquiv {t : ℕ} {p : Fin (t + 1) → ℕ} (k : Fin (t + 1)) (hk : p k = 1) :
    StringGroup p ≃+ StringGroup (p ∘ k.succAbove) where
  toFun := elimWeightOneHom k hk
  invFun := elimWeightOneInvHom k
  left_inv y := DFunLike.congr_fun (by
    ext i
    · by_cases hik : i = k
      · subst hik
        simp [elimWeightOneHom, elimWeightOneInvHom, gen_eq_canonical_of_weight_eq_one hk]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        simp [elimWeightOneHom, elimWeightOneInvHom]
    · simp [elimWeightOneHom, elimWeightOneInvHom] :
      (elimWeightOneInvHom k).comp (elimWeightOneHom k hk) = AddMonoidHom.id _) y
  right_inv z := DFunLike.congr_fun (by
    ext j <;> simp [elimWeightOneHom, elimWeightOneInvHom] :
      (elimWeightOneHom k hk).comp (elimWeightOneInvHom k) = AddMonoidHom.id _) z
  map_add' := map_add (elimWeightOneHom k hk)

/-- `elimWeightOneAddEquiv k hk` maps `canonical p` to `canonical (p ∘ k.succAbove)`. -/
@[simp, grind =] theorem elimWeightOneAddEquiv_canonical {t : ℕ} {p : Fin (t + 1) → ℕ}
    (k : Fin (t + 1)) (hk : p k = 1) :
    elimWeightOneAddEquiv k hk (canonical p) = canonical (p ∘ k.succAbove) := by
  change elimWeightOneHom k hk (canonical p) = _; simp [elimWeightOneHom]

/-- `elimWeightOneAddEquiv k hk` maps the dropped weight-one generator `gen p k` to
`canonical (p ∘ k.succAbove)`. -/
@[grind =] theorem elimWeightOneAddEquiv_gen_self {t : ℕ} {p : Fin (t + 1) → ℕ}
    (k : Fin (t + 1)) (hk : p k = 1) :
    elimWeightOneAddEquiv k hk (gen p k) = canonical (p ∘ k.succAbove) := by
  change elimWeightOneHom k hk (gen p k) = _; simp [elimWeightOneHom]

/-- `elimWeightOneAddEquiv k hk` maps each remaining arm generator `gen p (k.succAbove j)` to
`gen (p ∘ k.succAbove) j`. -/
@[simp, grind =] theorem elimWeightOneAddEquiv_gen_succAbove {t : ℕ} {p : Fin (t + 1) → ℕ}
    (k : Fin (t + 1)) (hk : p k = 1) (j : Fin t) :
    elimWeightOneAddEquiv k hk (gen p (k.succAbove j)) = gen (p ∘ k.succAbove) j := by
  change elimWeightOneHom k hk (gen p (k.succAbove j)) = _; simp [elimWeightOneHom]

/-- Inverse image of `canonical (p ∘ k.succAbove)` under `elimWeightOneAddEquiv k hk`. -/
@[simp, grind =] theorem elimWeightOneAddEquiv_symm_canonical {t : ℕ} {p : Fin (t + 1) → ℕ}
    (k : Fin (t + 1)) (hk : p k = 1) :
    (elimWeightOneAddEquiv k hk).symm (canonical (p ∘ k.succAbove)) = canonical p := by
  change elimWeightOneInvHom k (canonical (p ∘ k.succAbove)) = _; simp [elimWeightOneInvHom]

/-- Inverse image of `gen (p ∘ k.succAbove) j` under `elimWeightOneAddEquiv k hk`. -/
@[simp, grind =] theorem elimWeightOneAddEquiv_symm_gen {t : ℕ} {p : Fin (t + 1) → ℕ}
    (k : Fin (t + 1)) (hk : p k = 1) (j : Fin t) :
    (elimWeightOneAddEquiv k hk).symm (gen (p ∘ k.succAbove) j) = gen p (k.succAbove j) := by
  change elimWeightOneInvHom k (gen (p ∘ k.succAbove) j) = _; simp [elimWeightOneInvHom]

/-- `elimWeightOneAddEquiv` preserves the dualizing element $\vec{\omega}$. -/
@[simp, grind =] theorem elimWeightOneAddEquiv_dualizing {t : ℕ} {p : Fin (t + 1) → ℕ}
    (k : Fin (t + 1)) (hk : p k = 1) :
    elimWeightOneAddEquiv k hk (dualizing p) = dualizing (p ∘ k.succAbove) := by
  rw [dualizing_def, dualizing_def, map_sub, map_zsmul, map_sum, elimWeightOneAddEquiv_canonical,
    Fin.sum_univ_succAbove _ k, elimWeightOneAddEquiv_gen_self]
  simp only [elimWeightOneAddEquiv_gen_succAbove, Nat.cast_add, Nat.cast_one]
  have hsub : ((t : ℤ) + 1 - 2) = ((t : ℤ) - 2) + 1 := by ring
  rw [hsub, add_zsmul, one_zsmul]; abel

/-- `elimWeightOneAddEquiv` intertwines the weighted degree homomorphisms. -/
@[simp, grind =] theorem degree_elimWeightOneAddEquiv {t : ℕ} {p : Fin (t + 1) → ℕ}
    (k : Fin (t + 1)) (hk : p k = 1) (y : StringGroup p) :
    degree (p ∘ k.succAbove) (elimWeightOneAddEquiv k hk y) = degree p y := DFunLike.congr_fun (by
    ext i
    · by_cases hik : i = k
      · subst hik; simp [lcmWeight_comp_succAbove_of_eq_one k hk, hk]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        simp [lcmWeight_comp_succAbove_of_eq_one k hk]
    · simp [lcmWeight_comp_succAbove_of_eq_one k hk] :
      (degree (p ∘ k.succAbove)).comp (elimWeightOneAddEquiv k hk).toAddMonoidHom = degree p) y

/-- `elimWeightOneAddEquiv` is an order isomorphism with respect to the effective cone order. -/
@[simp, grind =] theorem elimWeightOneAddEquiv_le_iff {t : ℕ} {p : Fin (t + 1) → ℕ}
    (k : Fin (t + 1)) (hk : p k = 1) {y z : StringGroup p} :
    elimWeightOneAddEquiv k hk y ≤ elimWeightOneAddEquiv k hk z ↔ y ≤ z := by
  let p' : Fin t → ℕ := p ∘ k.succAbove
  rw [le_iff_sub_mem_effectiveSubmonoid, le_iff_sub_mem_effectiveSubmonoid, ← map_sub]
  set w := z - y
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · rw [← (elimWeightOneAddEquiv k hk).symm_apply_apply w]; rw [effectiveSubmonoid_def] at hw
    refine AddSubmonoid.closure_induction (fun u hu ↦ ?_) (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv) hw
    rcases hu with ⟨j, rfl⟩ | rfl
    · rw [elimWeightOneAddEquiv_symm_gen]; exact gen_mem_effectiveSubmonoid p (k.succAbove j)
    · rw [elimWeightOneAddEquiv_symm_canonical]; exact canonical_mem_effectiveSubmonoid p
  · rw [effectiveSubmonoid_def] at hw
    refine AddSubmonoid.closure_induction (fun u hu ↦ ?_) (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv) hw
    rcases hu with ⟨i, rfl⟩ | rfl
    · by_cases hik : i = k
      · subst hik; rw [elimWeightOneAddEquiv_gen_self]; exact canonical_mem_effectiveSubmonoid p'
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        rw [elimWeightOneAddEquiv_gen_succAbove]; exact gen_mem_effectiveSubmonoid p' j
    · rw [elimWeightOneAddEquiv_canonical]; exact canonical_mem_effectiveSubmonoid p'

end WeightOneElimination

/-! ### 3. Concrete non-vacuity and torsion/coprime witnesses -/

section Witnesses

private lemma pos_weights_two_two : ∀ i : Fin 2, 0 < (![2, 2] : Fin 2 → ℕ) i := by decide

private lemma pos_weights_two_three : ∀ i : Fin 2, 0 < (![2, 3] : Fin 2 → ℕ) i := by decide

private lemma pos_weights_two_three_five : ∀ i : Fin 3, 0 < (![2, 3, 5] : Fin 3 → ℕ) i := by decide

/-- Nontriviality of `StringGroup p` for any weight sequence with positive weights `0 < p i`. -/
instance instNontrivialOfPos {t : ℕ} {p : Fin t → ℕ} [Fact (∀ i, 0 < p i)] :
    Nontrivial (StringGroup p) := ⟨⟨canonical p, 0, canonical_ne_zero Fact.out⟩⟩

/-- Nontriviality of `StringGroup ![2, 2]`. -/
scoped instance instNontrivialTwoTwo : Nontrivial (StringGroup ![2, 2]) :=
  ⟨⟨canonical ![2, 2], 0, canonical_ne_zero pos_weights_two_two⟩⟩

/-- Concrete witness: `lcmWeight ![2, 2] = 2`. -/
theorem lcmWeight_two_two : lcmWeight ![2, 2] = 2 := by rw [lcmWeight_def]; decide

/-- Concrete witness: `orbifoldEulerChar ![2, 2] = 1`. -/
theorem orbifoldEulerChar_two_two : orbifoldEulerChar ![2, 2] = 1 := by
  rw [orbifoldEulerChar_fin_two]; norm_num

/-- Concrete witness: $\vec{x}_0 - \vec{x}_1 \neq 0$ in `StringGroup ![2, 2]`. -/
theorem gen_zero_sub_gen_one_ne_zero_two_two : gen ![2, 2] 0 - gen ![2, 2] 1 ≠ 0 := by
  intro h; have hm := congrArg (fun y ↦ modProj ![2, 2] y 0) h
  simp only [map_sub, map_zero, modProj_gen, Pi.sub_apply, Pi.zero_apply] at hm
  revert hm; decide

/-- Concrete witness: $\vec{x}_0 - \vec{x}_1$ is $2$-torsion in `StringGroup ![2, 2]`. -/
theorem two_nsmul_gen_zero_sub_gen_one_two_two : 2 • (gen ![2, 2] 0 - gen ![2, 2] 1) = 0 := by
  rw [smul_sub]
  have h0 : 2 • gen ![2, 2] 0 = canonical ![2, 2] := nsmul_gen ![2, 2] 0
  have h1 : 2 • gen ![2, 2] 1 = canonical ![2, 2] := nsmul_gen ![2, 2] 1
  rw [h0, h1, sub_self]

/-- Concrete witness: the torsion kernel `(degree ![2, 2]).ker` has cardinality `2`. -/
theorem natCard_ker_degree_two_two : Nat.card (degree ![2, 2]).ker = 2 := by
  rw [natCard_ker_degree pos_weights_two_two, lcmWeight_two_two]; decide

/-- Concrete witness: `degree ![2, 2]` is not bijective. -/
theorem not_bijective_degree_two_two : ¬ Function.Bijective (degree ![2, 2]) := by
  rw [bijective_degree_iff_pairwise_coprime pos_weights_two_two]
  intro hpair
  have hc : Nat.Coprime ((![2, 2] : Fin 2 → ℕ) 0) ((![2, 2] : Fin 2 → ℕ) 1) := hpair (by decide)
  revert hc; decide

/-- Concrete witness: `degree ![2, 2] (dualizing ![2, 2]) = -2`. -/
theorem degree_dualizing_two_two : degree ![2, 2] (dualizing ![2, 2]) = -2 := by
  rw [dualizing_def, map_sub, map_zsmul, map_sum, Fin.sum_univ_two, degree_canonical,
    degree_gen, degree_gen, lcmWeight_two_two]; norm_num

/-- Concrete witness: `lcmWeight ![2, 3] = 6`. -/
theorem lcmWeight_two_three : lcmWeight ![2, 3] = 6 := by rw [lcmWeight_def]; decide

/-- Concrete witness: `orbifoldEulerChar ![2, 3] = 5 / 6`. -/
theorem orbifoldEulerChar_two_three : orbifoldEulerChar ![2, 3] = 5 / 6 := by
  rw [orbifoldEulerChar_fin_two]; norm_num

/-- Concrete witness: `degree ![2, 3]` is bijective. -/
theorem bijective_degree_two_three : Function.Bijective (degree ![2, 3]) := by
  rw [bijective_degree_iff_pairwise_coprime pos_weights_two_three]
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Concrete witness: `(degree ![2, 3]).ker = ⊥`. -/
theorem ker_degree_two_three_eq_bot : (degree ![2, 3]).ker = ⊥ :=
  (AddMonoidHom.ker_eq_bot_iff _).mpr bijective_degree_two_three.injective

/-- Concrete witness: `gen ![2, 3] 0 - gen ![2, 3] 1` has degree `1`. -/
theorem degree_gen_zero_sub_gen_one_two_three :
    degree ![2, 3] (gen ![2, 3] 0 - gen ![2, 3] 1) = 1 := by
  rw [map_sub, degree_gen, degree_gen, lcmWeight_two_three]; norm_num

/-- Concrete witness: `degree ![2, 3] (dualizing ![2, 3]) = -5`. -/
theorem degree_dualizing_two_three : degree ![2, 3] (dualizing ![2, 3]) = -5 := by
  rw [dualizing_def, map_sub, map_zsmul, map_sum, Fin.sum_univ_two, degree_canonical,
    degree_gen, degree_gen, lcmWeight_two_three]; norm_num

/-- Concrete witness: `lcmWeight ![2, 3, 5] = 30`. -/
theorem lcmWeight_two_three_five : lcmWeight ![2, 3, 5] = 30 := by rw [lcmWeight_def]; decide

/-- Concrete witness: `orbifoldEulerChar ![2, 3, 5] = 1 / 30`. -/
theorem orbifoldEulerChar_two_three_five : orbifoldEulerChar ![2, 3, 5] = 1 / 30 := by
  rw [orbifoldEulerChar_fin_three]; norm_num

/-- Concrete witness: `degree ![2, 3, 5]` is bijective. -/
theorem bijective_degree_two_three_five : Function.Bijective (degree ![2, 3, 5]) := by
  rw [bijective_degree_iff_pairwise_coprime pos_weights_two_three_five]
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Concrete witness: `degree ![2, 3, 5] (dualizing ![2, 3, 5]) = -1`. -/
theorem degree_dualizing_two_three_five : degree ![2, 3, 5] (dualizing ![2, 3, 5]) = -1 := by
  rw [dualizing_def, map_sub, map_zsmul, map_sum, Fin.sum_univ_three, degree_canonical,
    degree_gen, degree_gen, degree_gen, lcmWeight_two_three_five]; norm_num

end Witnesses

end StringGroup

end AlgebraicGeometry
