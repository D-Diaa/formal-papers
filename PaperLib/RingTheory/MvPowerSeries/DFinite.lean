module

public import PaperLib.RingTheory.MvPowerSeries.Rational
public import PaperLib.RingTheory.RegularLocalRing.Valabrega
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic

import PaperLib.RingTheory.PowerSeries.DFinite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Multivariate D-Finite Formal Power Series

This module develops the theory of multivariate D-finite (holonomic) formal power series
`f : MvPowerSeries σ K` over a field extension `k → K`, reusing `MvPowerSeries.iteratedPderiv`
from `PaperLib.RingTheory.RegularLocalRing.Valabrega` and bridging to univariate D-finiteness
(`PowerSeries.IsDFinite`) for `[Unique σ]`.

## Main declarations

* `MvPowerSeries.polyMap`, `MvPowerSeries.polyMap_def`, `MvPowerSeries.polyMap_apply`,
  `MvPowerSeries.polyMap_eq_algebraMap`, `MvPowerSeries.polyMap_mul_eq_smul`,
  `MvPowerSeries.polyMap_injective`, `MvPowerSeries.pderiv_polyMap`,
  `MvPowerSeries.pderiv_smul_poly`: canonical polynomial inclusion
  `MvPolynomial σ k →+* MvPowerSeries σ K` and its partial-derivative Leibniz rule.
* `MvPowerSeries.pderiv_iteratedPderiv`, `MvPowerSeries.iteratedPderiv_pderiv`,
  `MvPowerSeries.iteratedPderiv_neg`: helper identities for `MvPowerSeries.iteratedPderiv`.
* `MvPowerSeries.IsDFinite`, `MvPowerSeries.isDFinite_def`: multivariate D-finiteness over `k`.
* `MvPowerSeries.fractionRingMap`, `MvPowerSeries.fractionRingMap_algebraMap`,
  `MvPowerSeries.isDFinite_iff_finite_span_fractionRing`: fraction-field characterization over
  `FractionRing (MvPolynomial σ k)`.
* `MvPowerSeries.IsDFinite.exists_pde`, `MvPowerSeries.isDFinite_iff_forall_exists_pde`,
  `MvPowerSeries.isDFinite_iff_forall_exists_pos_order_pde`: coordinate partial differential
  equation characterization over `[Finite σ]`.
* `MvPowerSeries.isDFinite_mvPolynomial`, `MvPowerSeries.isDFinite_polyMap`,
  `MvPowerSeries.isDFinite_zero`, `MvPowerSeries.isDFinite_one`, `MvPowerSeries.isDFinite_C`,
  `MvPowerSeries.isDFinite_X`, `MvPowerSeries.isDFinite_monomial`,
  `MvPowerSeries.isDFinite_of_mul_eq_polyMap`, `MvPowerSeries.isDFinite_of_isRational`:
  polynomial and rational examples.
* `MvPowerSeries.IsDFinite.pderiv`, `MvPowerSeries.IsDFinite.iteratedPderiv`,
  `MvPowerSeries.IsDFinite.add`, `MvPowerSeries.IsDFinite.neg`, `MvPowerSeries.IsDFinite.sub`,
  `MvPowerSeries.IsDFinite.smul`, `MvPowerSeries.IsDFinite.smul_mvPolynomial`,
  `MvPowerSeries.IsDFinite.mul`, `MvPowerSeries.IsDFinite.pow`, `MvPowerSeries.isDFinite_sum`,
  `MvPowerSeries.isDFinite_prod`, `MvPowerSeries.IsDFinite.tower_top`: closure under partial
  derivatives, ring operations, scalars, and base-field extensions.
* `MvPowerSeries.uniqueAlgEquiv_pderiv`, `MvPowerSeries.uniqueAlgEquiv_iterate_pderiv`,
  `MvPowerSeries.uniqueAlgEquiv_smul_poly`, `MvPowerSeries.isDFinite_uniqueAlgEquiv_iff`:
  univariate equivalence for `[Unique σ]`.
* `MvPowerSeries.isDFinite_geomMonomial`, `MvPowerSeries.isDFinite_geomMonomial_fin2_diag`,
  `MvPowerSeries.superExpMvSeries`, `MvPowerSeries.superExpMvSeries_def`,
  `MvPowerSeries.coeff_superExpMvSeries`, `MvPowerSeries.not_isDFinite_superExpMvSeries`:
  positive and negative witnesses.
-/

public section

noncomputable section

namespace MvPowerSeries

/-! ### Polynomial inclusion and partial derivative identities -/

section PolyMap

variable (k K : Type*) [CommSemiring k] [CommSemiring K] [Algebra k K] (σ : Type*)

/-- The canonical ring homomorphism `MvPolynomial σ k →+* MvPowerSeries σ K` mapping
coefficients along `algebraMap k K`. -/
def polyMap : MvPolynomial σ k →+* MvPowerSeries σ K :=
  (MvPolynomial.coeToMvPowerSeries.algHom K).toRingHom

/-- Unfolding formula for `MvPowerSeries.polyMap`. -/
theorem polyMap_def :
    polyMap k K σ = (MvPolynomial.coeToMvPowerSeries.algHom K).toRingHom := by
  rfl

variable {k K σ}

/-- Applying `polyMap k K σ` sends a polynomial `p` to `MvPowerSeries.map (algebraMap k K) p`. -/
@[simp]
theorem polyMap_apply (p : MvPolynomial σ k) :
    polyMap k K σ p = MvPowerSeries.map (algebraMap k K) (p : MvPowerSeries σ k) := by
  rfl

/-- `polyMap k K σ` agrees with the `algebraMap` of Mathlib's `algebraMvPolynomial` instance. -/
theorem polyMap_eq_algebraMap :
    polyMap k K σ = algebraMap (MvPolynomial σ k) (MvPowerSeries σ K) := by
  rfl

/-- Scalar multiplication by `p : MvPolynomial σ k` on `MvPowerSeries σ K` is multiplication by
`polyMap k K σ p`. -/
theorem polyMap_mul_eq_smul (p : MvPolynomial σ k) (f : MvPowerSeries σ K) :
    polyMap k K σ p * f = p • f := by
  rfl

/-- Coordinate partial differentiation commutes with `polyMap`. -/
theorem pderiv_polyMap (i : σ) (p : MvPolynomial σ k) :
    pderiv i (polyMap k K σ p) = polyMap k K σ (MvPolynomial.pderiv i p) := by
  ext n
  simp [coeff_pderiv, MvPolynomial.coeff_pderiv]

/-- Leibniz rule for the scalar action of `MvPolynomial σ k` on `MvPowerSeries σ K`. -/
theorem pderiv_smul_poly (i : σ) (p : MvPolynomial σ k) (f : MvPowerSeries σ K) :
    pderiv i (p • f) = MvPolynomial.pderiv i p • f + p • pderiv i f := by
  rw [← polyMap_mul_eq_smul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_polyMap,
    mul_comm f, polyMap_mul_eq_smul, polyMap_mul_eq_smul, add_comm]

end PolyMap

section PolyMapInjective

/-- Over a field `k` and a nontrivial commutative `k`-algebra `K`, `polyMap k K σ` is injective.
-/
theorem polyMap_injective {k K : Type*} [Field k] [CommRing K] [Nontrivial K] [Algebra k K]
    {σ : Type*} : Function.Injective (polyMap k K σ) := by
  intro p q hpq
  apply MvPolynomial.coe_injective σ k
  ext d
  have h := congrArg (coeff d) hpq
  simp only [polyMap_apply, coeff_map] at h
  exact (RingHom.injective (algebraMap k K)) h

end PolyMapInjective

/-! ### Iterated partial derivative helpers -/

section IteratedHelpers

variable {σ R : Type*} [CommSemiring R]

/-- Applying `pderiv i` after `iteratedPderiv α` equals `iteratedPderiv (α + Finsupp.single i 1)`.
-/
theorem pderiv_iteratedPderiv (i : σ) (α : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    pderiv i (iteratedPderiv α f) = iteratedPderiv (α + Finsupp.single i 1) f := by
  rw [add_comm α (Finsupp.single i 1), iteratedPderiv_add, iteratedPderiv_single_one]

/-- Applying `iteratedPderiv α` after `pderiv i` equals `iteratedPderiv (α + Finsupp.single i 1)`.
-/
theorem iteratedPderiv_pderiv (α : σ →₀ ℕ) (i : σ) (f : MvPowerSeries σ R) :
    iteratedPderiv α (pderiv i f) = iteratedPderiv (α + Finsupp.single i 1) f := by
  rw [iteratedPderiv_add, iteratedPderiv_single_one]

/-- Iterated formal partial differentiation commutes with negation. -/
theorem iteratedPderiv_neg {K : Type*} [CommRing K] (α : σ →₀ ℕ) (f : MvPowerSeries σ K) :
    iteratedPderiv α (-f) = -iteratedPderiv α f := by
  ext n
  simp [neg_mul]

private theorem iteratedPderiv_sum {ι : Type*} (s : Finset ι) (α : σ →₀ ℕ)
    (g : ι → MvPowerSeries σ R) :
    iteratedPderiv α (∑ j ∈ s, g j) = ∑ j ∈ s, iteratedPderiv α (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iteratedPderiv_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, iteratedPderiv_add_right, ih]

private theorem finsupp_sum_add {α : Type*} (a b : α →₀ ℕ) :
    (a + b).sum (fun _ n ↦ n) = a.sum (fun _ n ↦ n) + b.sum (fun _ n ↦ n) :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private theorem finsupp_sum_single_one {α : Type*} (i : α) :
    (Finsupp.single i 1 : α →₀ ℕ).sum (fun _ n ↦ n) = 1 :=
  Finsupp.sum_single_index rfl

private theorem finsupp_sum_single {α : Type*} (i : α) (n : ℕ) :
    (Finsupp.single i n : α →₀ ℕ).sum (fun _ u ↦ u) = n :=
  Finsupp.sum_single_index rfl

private theorem finsupp_eq_zero_of_sum_eq_zero {α : Type*} {d : α →₀ ℕ}
    (hd : d.sum (fun _ n ↦ n) = 0) : d = 0 := by
  ext j
  by_contra hj
  have hpos : 0 < d.sum (fun _ n ↦ n) :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨j, Finsupp.mem_support_iff.mpr hj, Nat.pos_of_ne_zero hj⟩
  omega

private theorem exists_sub_single_of_sum_eq_succ {α : Type*} {d : α →₀ ℕ} {N : ℕ}
    (hd : d.sum (fun _ n ↦ n) = N + 1) :
    ∃ (j : α) (d' : α →₀ ℕ), d' + Finsupp.single j 1 = d ∧ d'.sum (fun _ n ↦ n) = N := by
  classical
  have hd_ne : d ≠ 0 := by
    intro h0
    simp [h0] at hd
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hd_ne
  have hj_pos : 0 < d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  refine ⟨j, d - Finsupp.single j 1, ?_, ?_⟩
  · ext x
    by_cases hx : x = j
    · subst hx; simp; omega
    · simp [hx]
  · have hsum := congrArg (fun e : α →₀ ℕ ↦ e.sum fun _ n ↦ n) (show (d - Finsupp.single j 1) +
        Finsupp.single j 1 = d by
      ext x
      by_cases hx : x = j
      · subst hx; simp; omega
      · simp [hx])
    rw [finsupp_sum_add, finsupp_sum_single_one, hd] at hsum
    omega

end IteratedHelpers

/-! ### Definition of multivariate D-finiteness -/

section Definition

variable (k : Type*) [Field k] {σ K : Type*} [CommRing K] [Algebra k K]

/-- A multivariate formal power series `f : MvPowerSeries σ K` is *D-finite* (or *holonomic*)
over the field `k` if there exists a finite set `s` of series such that every iterated partial
derivative `MvPowerSeries.iteratedPderiv α f` has a nonzero `MvPolynomial σ k`-multiple in the
`MvPolynomial σ k`-span of `s`. -/
def IsDFinite (f : MvPowerSeries σ K) : Prop :=
  ∃ s : Finset (MvPowerSeries σ K), ∀ α : σ →₀ ℕ,
    ∃ r : MvPolynomial σ k, r ≠ 0 ∧
      r • iteratedPderiv α f ∈ Submodule.span (MvPolynomial σ k) (s : Set (MvPowerSeries σ K))

variable {k}

/-- Unfolding equivalence for `MvPowerSeries.IsDFinite`. -/
theorem isDFinite_def {f : MvPowerSeries σ K} :
    IsDFinite k f ↔ ∃ s : Finset (MvPowerSeries σ K), ∀ α : σ →₀ ℕ,
      ∃ r : MvPolynomial σ k, r ≠ 0 ∧
        r • iteratedPderiv α f ∈
          Submodule.span (MvPolynomial σ k) (s : Set (MvPowerSeries σ K)) :=
  Iff.rfl

end Definition

/-! ### Fraction-field characterization -/

section FractionField

variable (k K : Type*) [Field k] [CommRing K] [IsDomain K] [Algebra k K] (σ : Type*)

/-- The canonical field embedding
`FractionRing (MvPolynomial σ k) →+* FractionRing (MvPowerSeries σ K)` induced by `polyMap k K σ`.
-/
def fractionRingMap :
    FractionRing (MvPolynomial σ k) →+* FractionRing (MvPowerSeries σ K) :=
  IsFractionRing.lift (A := MvPolynomial σ k) (K := FractionRing (MvPolynomial σ k))
    (g := (algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K))).comp
      (polyMap k K σ))
    ((IsFractionRing.injective (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K))).comp
      (polyMap_injective (k := k) (K := K) (σ := σ)))

variable {k K σ}

/-- `fractionRingMap` restricts on polynomials to `algebraMap` of `polyMap`. -/
@[simp]
theorem fractionRingMap_algebraMap (p : MvPolynomial σ k) :
    fractionRingMap k K σ (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) p) =
      algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K)) (polyMap k K σ p) := by
  unfold fractionRingMap
  exact IsFractionRing.lift_algebraMap _ p

/-- A series `f : MvPowerSeries σ K` is D-finite over `k` if and only if the images of its
iterated partial derivatives `iteratedPderiv α f` in `FractionRing (MvPowerSeries σ K)` span a
finite-dimensional vector space over `FractionRing (MvPolynomial σ k)`. -/
theorem isDFinite_iff_finite_span_fractionRing {f : MvPowerSeries σ K} :
    IsDFinite k f ↔
      let _ : Algebra (FractionRing (MvPolynomial σ k)) (FractionRing (MvPowerSeries σ K)) :=
        (fractionRingMap k K σ).toAlgebra
      Module.Finite (FractionRing (MvPolynomial σ k))
        (Submodule.span (FractionRing (MvPolynomial σ k))
          (Set.range fun α : σ →₀ ℕ ↦
            algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K))
              (iteratedPderiv α f))) := by
  classical
  let _ : Algebra (FractionRing (MvPolynomial σ k)) (FractionRing (MvPowerSeries σ K)) :=
    (fractionRingMap k K σ).toAlgebra
  set Fk := FractionRing (MvPolynomial σ k)
  set LK := FractionRing (MvPowerSeries σ K)
  let ι : MvPowerSeries σ K →+* LK := algebraMap (MvPowerSeries σ K) LK
  have hι_inj : Function.Injective ι := IsFractionRing.injective (MvPowerSeries σ K) LK
  have hsmul : ∀ (r : MvPolynomial σ k) (g : MvPowerSeries σ K),
      algebraMap (MvPolynomial σ k) Fk r • ι g = ι (r • g) := by
    intro r g
    change fractionRingMap k K σ (algebraMap (MvPolynomial σ k) Fk r) * ι g = ι (r • g)
    rw [fractionRingMap_algebraMap, ← map_mul, polyMap_mul_eq_smul]
  constructor
  · rintro ⟨s, hs⟩
    let T : Submodule Fk LK := Submodule.span Fk (ι '' (s : Set (MvPowerSeries σ K)))
    have hT_fin : Module.Finite Fk T :=
      Module.Finite.span_of_finite Fk (s.finite_toSet.image ι)
    have hspan_mem : ∀ x ∈ Submodule.span (MvPolynomial σ k) (s : Set (MvPowerSeries σ K)),
        ι x ∈ T := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
      | smul r y _ hy => rw [← hsmul r y]; exact T.smul_mem _ hy
    have hle : Submodule.span Fk (Set.range fun α : σ →₀ ℕ ↦ ι (iteratedPderiv α f)) ≤ T := by
      rw [Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      obtain ⟨r, hr0, hr⟩ := hs α
      have hrmem : algebraMap (MvPolynomial σ k) Fk r • ι (iteratedPderiv α f) ∈ T := by
        rw [hsmul]
        exact hspan_mem _ hr
      have hrF : algebraMap (MvPolynomial σ k) Fk r ≠ 0 :=
        (IsFractionRing.to_map_eq_zero_iff (R := MvPolynomial σ k) (K := Fk)).not.mpr hr0
      have hmem : (algebraMap (MvPolynomial σ k) Fk r)⁻¹ •
          (algebraMap (MvPolynomial σ k) Fk r • ι (iteratedPderiv α f)) ∈ T :=
        T.smul_mem _ hrmem
      rwa [inv_smul_smul₀ hrF] at hmem
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  · intro hfin
    have hfg : (Submodule.span Fk
        (Set.range fun α : σ →₀ ℕ ↦ ι (iteratedPderiv α f))).FG :=
      Module.Finite.iff_fg.mp hfin
    obtain ⟨s₀, hs₀_sub, hs₀_eq⟩ :=
      (Submodule.fg_span_iff_fg_span_finset_subset
        (Set.range fun α : σ →₀ ℕ ↦ ι (iteratedPderiv α f))).mp hfg
    choose idx hidx using fun x (hx : x ∈ s₀) ↦ hs₀_sub hx
    let s : Finset (MvPowerSeries σ K) := s₀.attach.image fun x ↦ iteratedPderiv (idx x.1 x.2) f
    refine ⟨s, fun α ↦ ?_⟩
    have hmem :
        ι (iteratedPderiv α f) ∈ Submodule.span Fk (ι '' (s : Set (MvPowerSeries σ K))) := by
      have him : (s₀ : Set LK) ⊆ ι '' (s : Set (MvPowerSeries σ K)) := by
        intro x hx
        refine ⟨iteratedPderiv (idx x hx) f, ?_, hidx x hx⟩
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_attach s₀ ⟨x, hx⟩))
      have hle : Submodule.span Fk (Set.range fun α : σ →₀ ℕ ↦ ι (iteratedPderiv α f)) ≤
          Submodule.span Fk (ι '' (s : Set (MvPowerSeries σ K))) := by
        rw [hs₀_eq]
        exact Submodule.span_mono him
      exact hle (Submodule.subset_span ⟨α, rfl⟩)
    obtain ⟨t, ht_sub, c, hc_sum⟩ := (Submodule.mem_span_image_iff_exists_fun Fk).mp hmem
    choose num den hden_mem hdiv using fun g : t ↦ IsFractionRing.div_surjective
      (MvPolynomial σ k) (K := Fk) (c g)
    have hden_ne : ∀ g : t, den g ≠ 0 :=
      fun g ↦ mem_nonZeroDivisors_iff_ne_zero.mp (hden_mem g)
    let r : MvPolynomial σ k := ∏ g : t, den g
    have hr0 : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦ hden_ne g
    refine ⟨r, hr0, ?_⟩
    have hr_mul : ∀ g : t,
        algebraMap (MvPolynomial σ k) Fk r * c g =
          algebraMap (MvPolynomial σ k) Fk ((∏ h ∈ Finset.univ.erase g, den h) * num g) := by
      intro g
      have hdenF : algebraMap (MvPolynomial σ k) Fk (den g) ≠ 0 :=
        (IsFractionRing.to_map_eq_zero_iff (R := MvPolynomial σ k) (K := Fk)).not.mpr (hden_ne g)
      rw [← hdiv g, show r = (∏ h ∈ Finset.univ.erase g, den h) * den g from
        (Finset.prod_erase_mul Finset.univ den (Finset.mem_univ g)).symm]
      simp only [map_mul]
      rw [mul_assoc, mul_div_cancel₀ _ hdenF]
    have hcomb : ι (r • iteratedPderiv α f) =
        ι (∑ g : t, ((∏ h ∈ Finset.univ.erase g, den h) * num g) • (g : MvPowerSeries σ K)) := by
      rw [← hsmul r (iteratedPderiv α f), ← hc_sum, Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [smul_smul, hr_mul g, hsmul]
    rw [hι_inj hcomb]
    refine Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (ht_sub g.2)

end FractionField

/-! ### Coordinate partial differential equation characterization -/

section PDECharacterization

variable {k σ K : Type*} [Field k] [CommRing K] [Algebra k K]

private theorem exists_last_ne_zero_of_ne_zero {M : Type*} [Zero M]
    {P : ∀ N : ℕ, (Fin (N + 1) → M) → Prop}
    (hP : ∀ N c, c (Fin.last (N + 1)) = 0 → P (N + 1) c → P N fun i ↦ c i.castSucc)
    {N : ℕ} {c : Fin (N + 1) → M} (hc : c ≠ 0) (h : P N c) :
    ∃ (N : ℕ) (c : Fin (N + 1) → M), c (Fin.last N) ≠ 0 ∧ P N c := by
  induction N with
  | zero =>
    refine ⟨0, c, fun h0 ↦ hc (funext fun i ↦ ?_), h⟩
    rwa [Fin.fin_one_eq_zero i]
  | succ N ih =>
    by_cases hlast : c (Fin.last (N + 1)) = 0
    · refine ih (c := fun i ↦ c i.castSucc) (fun h0 ↦ hc (funext fun i ↦ ?_)) (hP N c hlast h)
      induction i using Fin.lastCases with
      | last => exact hlast
      | cast j => exact congrFun h0 j
    · exact ⟨N + 1, c, hlast, h⟩

/-- Every D-finite multivariate power series satisfies a nonzero linear partial differential
equation with polynomial coefficients in each coordinate direction `i : σ`. -/
theorem IsDFinite.exists_pde {f : MvPowerSeries σ K} (hf : IsDFinite k f) (i : σ) :
    ∃ (m : ℕ) (p : Fin (m + 1) → MvPolynomial σ k),
      p (Fin.last m) ≠ 0 ∧
        ∑ j : Fin (m + 1), polyMap k K σ (p j) * (pderiv i)^[j] f = 0 := by
  classical
  obtain ⟨s, hs⟩ := hf
  have hs' : ∀ j ∈ Finset.range (s.card + 1),
      ∃ r : MvPolynomial σ k, r ≠ 0 ∧
        r • (pderiv i)^[j] f ∈ Submodule.span (MvPolynomial σ k) (s : Set (MvPowerSeries σ K)) := by
    intro j _
    rw [← iteratedPderiv_single]
    exact hs (Finsupp.single i j)
  obtain ⟨r, hr0, hr⟩ := Submodule.exists_smul_mem_of_forall_exists_smul_mem
    (Submodule.span (MvPolynomial σ k) (s : Set (MvPowerSeries σ K)))
    (Finset.range (s.card + 1)) hs'
  have hnot : ¬ LinearIndependent (MvPolynomial σ k)
      (fun j : Fin (s.card + 1) ↦ (pderiv i)^[j] f) := by
    intro hli
    have hli' : LinearIndependent (MvPolynomial σ k)
        (fun j : Fin (s.card + 1) ↦ r • (pderiv i)^[j] f) :=
      hli.smul_of_isRightRegular (w := fun _ ↦ r) fun _ ↦ (isRegular_iff_ne_zero.mpr hr0).right
    have hcard := linearIndependent_le_span' _ hli' (s : Set (MvPowerSeries σ K)) (by
      rintro _ ⟨j, rfl⟩
      exact hr j (Finset.mem_range.mpr j.isLt))
    simp at hcard
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨c, hsum, j₀, hj₀⟩ := hnot
  have hc0 : c ≠ 0 := fun h ↦ hj₀ (congrFun h j₀)
  obtain ⟨m, p, hpm, hp_eq⟩ := exists_last_ne_zero_of_ne_zero
    (P := fun N (c : Fin (N + 1) → MvPolynomial σ k) ↦ ∑ j, c j • (pderiv i)^[j] f = 0)
    (fun _ _ hlast h ↦ by simpa [Fin.sum_univ_castSucc, hlast] using h) hc0 hsum
  refine ⟨m, p, hpm, ?_⟩
  simpa only [polyMap_mul_eq_smul] using hp_eq

private theorem iteratedPderiv_smul_poly_sub_mem (r : MvPolynomial σ k) (γ : σ →₀ ℕ)
    (g : MvPowerSeries σ K) :
    iteratedPderiv γ (r • g) - r • iteratedPderiv γ g ∈
      Submodule.span (MvPolynomial σ k)
        {h : MvPowerSeries σ K | ∃ δ : σ →₀ ℕ,
          δ.sum (fun _ u ↦ u) < γ.sum (fun _ u ↦ u) ∧ h = iteratedPderiv δ g} := by
  classical
  have hmain : ∀ N : ℕ, ∀ γ : σ →₀ ℕ, γ.sum (fun _ u ↦ u) = N →
      iteratedPderiv γ (r • g) - r • iteratedPderiv γ g ∈
        Submodule.span (MvPolynomial σ k)
          {h : MvPowerSeries σ K | ∃ δ : σ →₀ ℕ,
            δ.sum (fun _ u ↦ u) < N ∧ h = iteratedPderiv δ g} := by
    intro N
    induction N with
    | zero =>
      intro γ hN
      obtain rfl := finsupp_eq_zero_of_sum_eq_zero hN
      simp [iteratedPderiv_zero]
    | succ N ih =>
      intro γ hN
      obtain ⟨j, γ', hγ_eq, hγ'_sum⟩ := exists_sub_single_of_sum_eq_succ hN
      let T_N : Submodule (MvPolynomial σ k) (MvPowerSeries σ K) :=
        Submodule.span (MvPolynomial σ k)
          {h | ∃ δ : σ →₀ ℕ, δ.sum (fun _ u ↦ u) < N ∧ h = iteratedPderiv δ g}
      let T_S : Submodule (MvPolynomial σ k) (MvPowerSeries σ K) :=
        Submodule.span (MvPolynomial σ k)
          {h | ∃ δ : σ →₀ ℕ, δ.sum (fun _ u ↦ u) < N + 1 ∧ h = iteratedPderiv δ g}
      have hle : T_N ≤ T_S :=
        Submodule.span_mono fun _ ⟨δ, hδ, heq⟩ ↦ ⟨δ, Nat.lt_succ_of_lt hδ, heq⟩
      have hpderiv_mem : ∀ w ∈ T_N, pderiv j w ∈ T_S := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨δ, hδ, rfl⟩ := hy
          rw [pderiv_iteratedPderiv]
          refine Submodule.subset_span ⟨δ + Finsupp.single j 1, ?_, rfl⟩
          rw [finsupp_sum_add, finsupp_sum_single_one]
          exact Nat.add_lt_add_right hδ 1
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact T_S.add_mem hx hy
        | smul c x hx' hx =>
          rw [pderiv_smul_poly]
          exact T_S.add_mem (T_S.smul_mem _ (hle hx')) (T_S.smul_mem _ hx)
      have hγ' := ih γ' hγ'_sum
      have hdecomp : iteratedPderiv γ (r • g) - r • iteratedPderiv γ g =
          MvPolynomial.pderiv j r • iteratedPderiv γ' g +
            pderiv j (iteratedPderiv γ' (r • g) - r • iteratedPderiv γ' g) := by
        rw [← hγ_eq, ← pderiv_iteratedPderiv, ← pderiv_iteratedPderiv, map_sub, pderiv_smul_poly]
        abel
      rw [hdecomp]
      refine T_S.add_mem (T_S.smul_mem _ (Submodule.subset_span ⟨γ', ?_, rfl⟩))
        (hpderiv_mem _ hγ')
      omega
  exact hmain _ γ rfl

private theorem exists_smul_mem_span_of_forall_lt
    (f : MvPowerSeries σ K) (S : Submodule (MvPolynomial σ k) (MvPowerSeries σ K))
    {N : ℕ} (hih : ∀ θ : σ →₀ ℕ, θ.sum (fun _ u ↦ u) < N →
      ∃ r : MvPolynomial σ k, r ≠ 0 ∧ r • iteratedPderiv θ f ∈ S)
    {y : MvPowerSeries σ K}
    (hy : y ∈ Submodule.span (MvPolynomial σ k)
      {h | ∃ θ : σ →₀ ℕ, θ.sum (fun _ u ↦ u) < N ∧ h = iteratedPderiv θ f}) :
    ∃ r : MvPolynomial σ k, r ≠ 0 ∧ r • y ∈ S := by
  induction hy using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨θ, hθ, rfl⟩ := hx
    exact hih θ hθ
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨r₁, hr₁, hrx⟩ := hx
    obtain ⟨r₂, hr₂, hrz⟩ := hz
    refine ⟨r₁ * r₂, mul_ne_zero hr₁ hr₂, ?_⟩
    rw [smul_add]
    refine S.add_mem ?_ ?_
    · rw [mul_comm r₁ r₂, mul_smul]; exact S.smul_mem r₂ hrx
    · rw [mul_smul]; exact S.smul_mem r₁ hrz
  | smul c x _ hx =>
    obtain ⟨r, hr0, hr⟩ := hx
    exact ⟨r, hr0, by rw [smul_comm]; exact S.smul_mem c hr⟩

private theorem isDFinite_of_forall_exists_pde [Finite σ] {f : MvPowerSeries σ K}
    (hpde : ∀ i : σ, ∃ (m : ℕ) (p : Fin (m + 1) → MvPolynomial σ k),
      p (Fin.last m) ≠ 0 ∧
        ∑ j : Fin (m + 1), polyMap k K σ (p j) * (pderiv i)^[j] f = 0) :
    IsDFinite k f := by
  classical
  choose m p hp hsum using hpde
  by_cases hzero : ∃ i : σ, m i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    let q : MvPolynomial σ k := p i₀ (Fin.last (m i₀))
    have hq0 : q ≠ 0 := hp i₀
    have hqf : q • f = 0 := by
      have key : ∀ (n : ℕ) (g : Fin (n + 1) → MvPolynomial σ k), n = 0 →
          (∑ j : Fin (n + 1), polyMap k K σ (g j) * (pderiv i₀)^[j] f = 0) →
          g (Fin.last n) • f = 0 := by
        rintro _ g rfl h
        rw [Fin.sum_univ_one] at h
        simpa only [Fin.val_zero, Function.iterate_zero, id_eq, polyMap_mul_eq_smul,
          Fin.last_zero] using h
      exact key (m i₀) (p i₀) hi₀ (hsum i₀)
    have hkill : ∀ N : ℕ, ∀ α : σ →₀ ℕ, α.sum (fun _ u ↦ u) = N →
        ∃ t : ℕ, q ^ (t + 1) • iteratedPderiv α f = 0 := by
      intro N
      induction N with
      | zero =>
        intro α hN
        obtain rfl := finsupp_eq_zero_of_sum_eq_zero hN
        exact ⟨0, by simpa [iteratedPderiv_zero] using hqf⟩
      | succ N ih =>
        intro α hN
        obtain ⟨j, α', hα_eq, hα'_sum⟩ := exists_sub_single_of_sum_eq_succ hN
        obtain ⟨t, ht⟩ := ih α' hα'_sum
        have hd := congrArg (pderiv j) ht
        rw [map_zero, pderiv_smul_poly, pderiv_iteratedPderiv, hα_eq] at hd
        have hd' := congrArg (fun g ↦ q ^ (t + 1) • g) hd
        simp only [smul_zero, smul_add,
          smul_comm (q ^ (t + 1)) (MvPolynomial.pderiv j (q ^ (t + 1))),
          ht, smul_zero, zero_add, ← mul_smul, ← pow_add] at hd'
        exact ⟨t + 1 + t, by rwa [show t + 1 + (t + 1) = (t + 1 + t) + 1 by omega] at hd'⟩
    refine ⟨∅, fun α ↦ ?_⟩
    obtain ⟨t, ht⟩ := hkill _ α rfl
    exact ⟨q ^ (t + 1), pow_ne_zero _ hq0, by rw [ht]; exact Submodule.zero_mem _⟩
  · push Not at hzero
    have hm_pos : ∀ i : σ, 1 ≤ m i := fun i ↦ Nat.one_le_iff_ne_zero.mpr (hzero i)
    let boxSet : Set (σ →₀ ℕ) := {β : σ →₀ ℕ | ∀ i : σ, β i < m i}
    have hbox_fin : boxSet.Finite := by
      have hinj : Function.Injective
          (fun β : boxSet ↦ fun i : σ ↦ (⟨β.1 i, β.2 i⟩ : Fin (m i))) := by
        intro β₁ β₂ h
        ext i
        exact congrArg Fin.val (congrFun h i)
      exact @Set.toFinite _ boxSet (Finite.of_injective _ hinj)
    let s : Finset (MvPowerSeries σ K) :=
      hbox_fin.toFinset.image fun β ↦ iteratedPderiv β f
    let S : Submodule (MvPolynomial σ k) (MvPowerSeries σ K) :=
      Submodule.span (MvPolynomial σ k) (s : Set (MvPowerSeries σ K))
    have hmain : ∀ N : ℕ, ∀ α : σ →₀ ℕ, α.sum (fun _ u ↦ u) = N →
        ∃ r : MvPolynomial σ k, r ≠ 0 ∧ r • iteratedPderiv α f ∈ S := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ih =>
        intro α hN
        by_cases hbox : ∀ i : σ, α i < m i
        · refine ⟨1, one_ne_zero, ?_⟩
          rw [one_smul]
          exact Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ (hbox_fin.mem_toFinset.mpr hbox)))
        · push Not at hbox
          obtain ⟨i, hi⟩ := hbox
          let γ : σ →₀ ℕ := α - Finsupp.single i (m i)
          have hγα : γ + Finsupp.single i (m i) = α := by
            ext x
            by_cases hx : x = i
            · subst hx; simp [γ]; omega
            · simp [γ, hx]
          have hγ_sum : γ.sum (fun _ u ↦ u) + m i = N := by
            have h := congrArg (fun d : σ →₀ ℕ ↦ d.sum fun _ u ↦ u) hγα
            rw [finsupp_sum_add, finsupp_sum_single, hN] at h
            exact h
          let T : Submodule (MvPolynomial σ k) (MvPowerSeries σ K) :=
            Submodule.span (MvPolynomial σ k)
              {h | ∃ θ : σ →₀ ℕ, θ.sum (fun _ u ↦ u) < N ∧ h = iteratedPderiv θ f}
          have hshift : ∀ u : ℕ, u ≤ m i → ∀ r' : MvPolynomial σ k,
              r' • iteratedPderiv (γ + Finsupp.single i u) f -
                iteratedPderiv γ (r' • iteratedPderiv (Finsupp.single i u) f) ∈
                Submodule.span (MvPolynomial σ k)
                  {h | ∃ θ : σ →₀ ℕ,
                    θ.sum (fun _ v ↦ v) < γ.sum (fun _ v ↦ v) + u ∧ h = iteratedPderiv θ f} := by
            intro u _ r'
            have hsub :=
              iteratedPderiv_smul_poly_sub_mem r' γ (iteratedPderiv (Finsupp.single i u) f)
            rw [← iteratedPderiv_add] at hsub
            rw [← neg_sub]
            refine Submodule.neg_mem _ ?_
            have hle : Submodule.span (MvPolynomial σ k)
                {h | ∃ δ : σ →₀ ℕ, δ.sum (fun _ v ↦ v) < γ.sum (fun _ v ↦ v) ∧
                  h = iteratedPderiv δ (iteratedPderiv (Finsupp.single i u) f)} ≤
                Submodule.span (MvPolynomial σ k)
                  {h | ∃ θ : σ →₀ ℕ,
                    θ.sum (fun _ v ↦ v) < γ.sum (fun _ v ↦ v) + u ∧
                    h = iteratedPderiv θ f} := by
              rw [Submodule.span_le]
              rintro _ ⟨δ, hδ, rfl⟩
              rw [← iteratedPderiv_add]
              refine Submodule.subset_span ⟨δ + Finsupp.single i u, ?_, rfl⟩
              rw [finsupp_sum_add, finsupp_sum_single]
              omega
            exact hle hsub
          let q : MvPolynomial σ k := p i (Fin.last (m i))
          have hq0 : q ≠ 0 := hp i
          have hγ_pde : iteratedPderiv γ (q • iteratedPderiv (Finsupp.single i (m i)) f) =
              - ∑ j : Fin (m i),
                iteratedPderiv γ (p i j.castSucc • iteratedPderiv (Finsupp.single i j) f) := by
            have h := congrArg (iteratedPderiv γ) (hsum i)
            simp only [polyMap_mul_eq_smul, Fin.sum_univ_castSucc, iteratedPderiv_zero_right,
              iteratedPderiv_add_right, iteratedPderiv_sum] at h
            rw [iteratedPderiv_single]
            refine eq_neg_of_add_eq_zero_right ?_
            convert h using 2
            · simp [iteratedPderiv_single]
            · simp [q]
          have hlead_diff : q • iteratedPderiv α f -
              iteratedPderiv γ (q • iteratedPderiv (Finsupp.single i (m i)) f) ∈ T := by
            have h1 := hshift (m i) le_rfl q
            rw [hγα, hγ_sum] at h1
            exact h1
          have hrhs_mem : (- ∑ j : Fin (m i),
              iteratedPderiv γ (p i j.castSucc • iteratedPderiv (Finsupp.single i j) f)) ∈ T := by
            refine T.neg_mem (T.sum_mem fun j _ ↦ ?_)
            have hj_lt : (j : ℕ) < m i := j.isLt
            have h1 := hshift (j : ℕ) hj_lt.le (p i j.castSucc)
            have hle : Submodule.span (MvPolynomial σ k)
                {h | ∃ θ : σ →₀ ℕ, θ.sum (fun _ v ↦ v) < γ.sum (fun _ v ↦ v) + (j : ℕ) ∧
                  h = iteratedPderiv θ f} ≤ T := by
              rw [Submodule.span_le]
              rintro _ ⟨θ, hθ, rfl⟩
              exact Submodule.subset_span ⟨θ, by omega, rfl⟩
            have hterm :
                p i j.castSucc • iteratedPderiv (γ + Finsupp.single i (j : ℕ)) f ∈ T := by
              refine T.smul_mem _
                (Submodule.subset_span ⟨γ + Finsupp.single i (j : ℕ), ?_, rfl⟩)
              rw [finsupp_sum_add, finsupp_sum_single]
              omega
            have hsub := T.sub_mem hterm (hle h1)
            simpa only [sub_sub_cancel] using hsub
          have hq_mem : q • iteratedPderiv α f ∈ T := by
            have hadd := T.add_mem hlead_diff hrhs_mem
            rw [← hγ_pde, sub_add_cancel] at hadd
            exact hadd
          obtain ⟨r', hr'0, hr'⟩ := exists_smul_mem_span_of_forall_lt f S
            (fun θ hθ ↦ ih _ hθ θ rfl) hq_mem
          refine ⟨r' * q, mul_ne_zero hr'0 hq0, ?_⟩
          rwa [mul_smul]
    exact ⟨s, fun α ↦ hmain _ α rfl⟩

/-- Over a finite variable type `σ`, `f : MvPowerSeries σ K` is D-finite over `k` if and only if
it satisfies a nonzero linear partial differential equation in every coordinate direction `i : σ`.
-/
theorem isDFinite_iff_forall_exists_pde [Finite σ] {f : MvPowerSeries σ K} :
    IsDFinite k f ↔ ∀ i : σ, ∃ (m : ℕ) (p : Fin (m + 1) → MvPolynomial σ k),
      p (Fin.last m) ≠ 0 ∧
        ∑ j : Fin (m + 1), polyMap k K σ (p j) * (pderiv i)^[j] f = 0 :=
  ⟨fun hf i ↦ hf.exists_pde i, isDFinite_of_forall_exists_pde⟩

/-- Over a finite variable type `σ`, D-finiteness is equivalent to having a nonzero linear partial
differential equation of positive order (`1 ≤ m`) in every coordinate direction `i : σ`. -/
theorem isDFinite_iff_forall_exists_pos_order_pde [Finite σ] {f : MvPowerSeries σ K} :
    IsDFinite k f ↔ ∀ i : σ, ∃ (m : ℕ) (p : Fin (m + 1) → MvPolynomial σ k),
      1 ≤ m ∧ p (Fin.last m) ≠ 0 ∧
        ∑ j : Fin (m + 1), polyMap k K σ (p j) * (pderiv i)^[j] f = 0 := by
  rw [isDFinite_iff_forall_exists_pde]
  refine ⟨fun h i ↦ ?_, fun h i ↦ by obtain ⟨m, p, _, hp, heq⟩ := h i; exact ⟨m, p, hp, heq⟩⟩
  obtain ⟨m, p, hp, heq⟩ := h i
  cases m with
  | zero =>
    refine ⟨1, ![MvPolynomial.pderiv i (p 0), p 0], le_rfl, by simpa using hp, ?_⟩
    have h0 : p 0 • f = 0 := by
      rw [Fin.sum_univ_one] at heq
      simpa only [Fin.val_zero, Function.iterate_zero, id_eq, polyMap_mul_eq_smul] using heq
    have hd := congrArg (pderiv i) h0
    rw [map_zero, pderiv_smul_poly] at hd
    rw [Fin.sum_univ_two]
    simpa only [Fin.val_zero, Function.iterate_zero, id_eq, Fin.val_one, Function.iterate_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, polyMap_mul_eq_smul] using hd
  | succ m =>
    exact ⟨m + 1, p, Nat.succ_pos m, hp, heq⟩

end PDECharacterization

/-! ### Polynomial, rational, and closure properties -/

section Closure

variable {k σ K : Type*} [Field k] [CommRing K] [Algebra k K]

private theorem iteratedPderiv_coe_eq_zero_of_notMem {p : MvPolynomial σ K} {α : σ →₀ ℕ}
    (h : ¬ (α.support ⊆ p.vars ∧ ∀ i ∈ p.vars, α i ≤ p.degreeOf i)) :
    iteratedPderiv α (p : MvPowerSeries σ K) = 0 := by
  classical
  ext n
  rw [coeff_iteratedPderiv, map_zero]
  suffices h0 : coeff (n + α) (p : MvPowerSeries σ K) = 0 by rw [h0, zero_mul]
  rw [MvPolynomial.coeff_coe]
  by_contra hne
  have hmem : n + α ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
  apply h
  refine ⟨fun i hi ↦ ?_, fun i _ ↦ ?_⟩
  · have hi_pos : 0 < (n + α) i := by
      have : 0 < α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      simp only [Finsupp.add_apply]; omega
    exact (MvPolynomial.mem_vars_iff_mem_support i).mpr
      ⟨n + α, hmem, Finsupp.mem_support_iff.mpr hi_pos.ne'⟩
  · exact le_trans (by simp) (MvPolynomial.degreeOf_le_iff.mp le_rfl (n + α) hmem)

/-- Every multivariate polynomial over `K` is D-finite over `k`. -/
theorem isDFinite_mvPolynomial (p : MvPolynomial σ K) :
    IsDFinite k (p : MvPowerSeries σ K) := by
  classical
  let box : Set (σ →₀ ℕ) :=
    {α : σ →₀ ℕ | α.support ⊆ p.vars ∧ ∀ i ∈ p.vars, α i ≤ p.degreeOf i}
  have hbox_fin : box.Finite := by
    have hinj : Function.Injective
        (fun α : box ↦ fun i : p.vars ↦ (⟨α.1 i, Nat.lt_succ_of_le (α.2.2 i.1 i.2)⟩ :
          Fin (p.degreeOf i.1 + 1))) := by
      intro α₁ α₂ h
      ext i
      by_cases hi : i ∈ p.vars
      · exact congrArg Fin.val (congrFun h ⟨i, hi⟩)
      · have h1 : α₁.1 i = 0 := Finsupp.notMem_support_iff.mp fun hi1 ↦ hi (α₁.2.1 hi1)
        have h2 : α₂.1 i = 0 := Finsupp.notMem_support_iff.mp fun hi2 ↦ hi (α₂.2.1 hi2)
        rw [h1, h2]
    exact @Set.toFinite _ box (Finite.of_injective _ hinj)
  let s : Finset (MvPowerSeries σ K) :=
    hbox_fin.toFinset.image fun α ↦ iteratedPderiv α (p : MvPowerSeries σ K)
  refine ⟨s, fun α ↦ ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  by_cases hα : α ∈ box
  · exact Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (hbox_fin.mem_toFinset.mpr hα)))
  · rw [iteratedPderiv_coe_eq_zero_of_notMem hα]
    exact Submodule.zero_mem _

/-- The image of a polynomial in `MvPolynomial σ k` under `polyMap` is D-finite over `k`. -/
theorem isDFinite_polyMap (p : MvPolynomial σ k) : IsDFinite k (polyMap k K σ p) := by
  have hcoe : polyMap k K σ p =
      ((MvPolynomial.map (algebraMap k K) p : MvPolynomial σ K) : MvPowerSeries σ K) := by
    ext d
    simp [MvPolynomial.coeff_map]
  rw [hcoe]
  exact isDFinite_mvPolynomial (MvPolynomial.map (algebraMap k K) p)

/-- The zero power series is D-finite over `k`. -/
theorem isDFinite_zero : IsDFinite k (0 : MvPowerSeries σ K) := by
  simpa using isDFinite_mvPolynomial (k := k) (0 : MvPolynomial σ K)

/-- The constant power series `1` is D-finite over `k`. -/
theorem isDFinite_one : IsDFinite k (1 : MvPowerSeries σ K) := by
  simpa using isDFinite_mvPolynomial (k := k) (1 : MvPolynomial σ K)

/-- Every constant power series `C c` is D-finite over `k`. -/
theorem isDFinite_C (c : K) : IsDFinite k (C c : MvPowerSeries σ K) := by
  simpa using isDFinite_mvPolynomial (k := k) (MvPolynomial.C c : MvPolynomial σ K)

/-- Every coordinate indeterminate `X i` is D-finite over `k`. -/
theorem isDFinite_X (i : σ) : IsDFinite k (X i : MvPowerSeries σ K) := by
  simpa using isDFinite_mvPolynomial (k := k) (MvPolynomial.X i : MvPolynomial σ K)

/-- Every monomial power series `monomial d c` is D-finite over `k`. -/
theorem isDFinite_monomial (d : σ →₀ ℕ) (c : K) :
    IsDFinite k (monomial d c : MvPowerSeries σ K) := by
  simpa using isDFinite_mvPolynomial (k := k) (MvPolynomial.monomial d c : MvPolynomial σ K)

/-- If `f` satisfies `polyMap k K σ Q * f = polyMap k K σ P` with `Q ≠ 0`, then `f` is D-finite
over `k`. -/
theorem isDFinite_of_mul_eq_polyMap {P Q : MvPolynomial σ k} (hQ : Q ≠ 0)
    {f : MvPowerSeries σ K} (hPQ : polyMap k K σ Q * f = polyMap k K σ P) :
    IsDFinite k f := by
  classical
  have hstep : ∀ N : ℕ, ∀ α : σ →₀ ℕ, α.sum (fun _ u ↦ u) = N →
      ∃ R : MvPolynomial σ k, Q ^ (N + 1) • iteratedPderiv α f = polyMap k K σ R := by
    intro N
    induction N with
    | zero =>
      intro α hN
      obtain rfl := finsupp_eq_zero_of_sum_eq_zero hN
      refine ⟨P, ?_⟩
      rw [zero_add, pow_one, iteratedPderiv_zero, ← polyMap_mul_eq_smul]
      exact hPQ
    | succ N ih =>
      intro α hN
      obtain ⟨j, α', hα_eq, hα'_sum⟩ := exists_sub_single_of_sum_eq_succ hN
      obtain ⟨R, hR⟩ := ih α' hα'_sum
      have hd := congrArg (pderiv j) hR
      rw [pderiv_smul_poly, pderiv_iteratedPderiv, hα_eq, pderiv_polyMap] at hd
      refine ⟨Q * MvPolynomial.pderiv j R -
          ((N + 1 : ℕ) : MvPolynomial σ k) * MvPolynomial.pderiv j Q * R, ?_⟩
      have hderiv_pow : MvPolynomial.pderiv j (Q ^ (N + 1)) =
          ((N + 1 : ℕ) : MvPolynomial σ k) * Q ^ N * MvPolynomial.pderiv j Q := by
        rw [MvPolynomial.pderiv_pow, Nat.add_sub_cancel]
      have hmul := congrArg (fun g ↦ Q • g) hd
      have h1 : Q • (MvPolynomial.pderiv j (Q ^ (N + 1)) • iteratedPderiv α' f) =
          (((N + 1 : ℕ) : MvPolynomial σ k) * MvPolynomial.pderiv j Q) •
            (Q ^ (N + 1) • iteratedPderiv α' f) := by
        rw [hderiv_pow, ← mul_smul, ← mul_smul]
        congr 1
        ring
      have h2 : Q • (Q ^ (N + 1) • iteratedPderiv α f) =
          Q ^ (N + 1 + 1) • iteratedPderiv α f := by
        rw [← mul_smul, ← pow_succ']
      rw [smul_add, h1, h2, hR] at hmul
      have hcalc : Q ^ (N + 1 + 1) • iteratedPderiv α f =
          Q • polyMap k K σ (MvPolynomial.pderiv j R) -
            (((N + 1 : ℕ) : MvPolynomial σ k) * MvPolynomial.pderiv j Q) •
              polyMap k K σ R :=
        eq_sub_of_add_eq' hmul
      rw [hcalc, ← polyMap_mul_eq_smul, ← polyMap_mul_eq_smul, ← map_mul, ← map_mul, ← map_sub]
  refine ⟨{1}, fun α ↦ ?_⟩
  obtain ⟨R, hR⟩ := hstep _ α rfl
  refine ⟨Q ^ (α.sum (fun _ u ↦ u) + 1), pow_ne_zero _ hQ, ?_⟩
  rw [hR, ← mul_one (polyMap k K σ R), polyMap_mul_eq_smul]
  exact Submodule.smul_mem _ R
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self 1)))

namespace IsDFinite

variable {f g : MvPowerSeries σ K}

/-- Every coordinate partial derivative of a D-finite series is D-finite. -/
protected theorem pderiv (hf : IsDFinite k f) (i : σ) : IsDFinite k (pderiv i f) := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨s, fun α ↦ ?_⟩
  rw [iteratedPderiv_pderiv]
  exact hs (α + Finsupp.single i 1)

/-- Every iterated partial derivative of a D-finite series is D-finite. -/
protected theorem iteratedPderiv (hf : IsDFinite k f) (β : σ →₀ ℕ) :
    IsDFinite k (iteratedPderiv β f) := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨s, fun α ↦ ?_⟩
  rw [← iteratedPderiv_add]
  exact hs (α + β)

/-- The sum of two D-finite series is D-finite. -/
protected theorem add (hf : IsDFinite k f) (hg : IsDFinite k g) : IsDFinite k (f + g) := by
  classical
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨s ∪ t, fun α ↦ ?_⟩
  obtain ⟨r₁, hr₁, h₁⟩ := hs α
  obtain ⟨r₂, hr₂, h₂⟩ := ht α
  refine ⟨r₁ * r₂, mul_ne_zero hr₁ hr₂, ?_⟩
  have hs' := Submodule.span_mono (R := MvPolynomial σ k)
    (Finset.coe_subset.mpr (s.subset_union_left (s₂ := t)))
  have ht' := Submodule.span_mono (R := MvPolynomial σ k)
    (Finset.coe_subset.mpr (t.subset_union_right (s₁ := s)))
  rw [iteratedPderiv_add_right, smul_add]
  refine Submodule.add_mem _ ?_ ?_
  · rw [mul_comm r₁ r₂, mul_smul]
    exact Submodule.smul_mem _ r₂ (hs' h₁)
  · rw [mul_smul]
    exact Submodule.smul_mem _ r₁ (ht' h₂)

/-- The negation of a D-finite series is D-finite. -/
protected theorem neg (hf : IsDFinite k f) : IsDFinite k (-f) := by
  obtain ⟨s, hs⟩ := hf
  refine ⟨s, fun α ↦ ?_⟩
  obtain ⟨r, hr0, hr⟩ := hs α
  refine ⟨r, hr0, ?_⟩
  rw [iteratedPderiv_neg, smul_neg]
  exact Submodule.neg_mem _ hr

/-- The difference of two D-finite series is D-finite. -/
protected theorem sub (hf : IsDFinite k f) (hg : IsDFinite k g) : IsDFinite k (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiples `c • f` (`c : K`) of a D-finite series are D-finite. -/
protected theorem smul (c : K) (hf : IsDFinite k f) : IsDFinite k (c • f) := by
  classical
  obtain ⟨s, hs⟩ := hf
  have hsmul_comm : ∀ (p : MvPolynomial σ k) (y : MvPowerSeries σ K),
      p • (c • y) = c • (p • y) := by
    intro p y
    rw [← polyMap_mul_eq_smul, ← polyMap_mul_eq_smul, mul_smul_comm]
  have hmem : ∀ z ∈ Submodule.span (MvPolynomial σ k) (s : Set (MvPowerSeries σ K)),
      c • z ∈ Submodule.span (MvPolynomial σ k) ((s.image (c • ·) : Finset _) : Set _) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul q x _ hx => rw [← hsmul_comm]; exact Submodule.smul_mem _ q hx
  refine ⟨s.image (c • ·), fun α ↦ ?_⟩
  obtain ⟨r, hr0, hr⟩ := hs α
  refine ⟨r, hr0, ?_⟩
  rw [iteratedPderiv_smul, hsmul_comm]
  exact hmem _ hr

private theorem iteratedPderiv_mul_mem_addSubmonoid (α : σ →₀ ℕ) (f g : MvPowerSeries σ K) :
    iteratedPderiv α (f * g) ∈ AddSubmonoid.closure
      {h : MvPowerSeries σ K | ∃ β γ : σ →₀ ℕ,
        β ≤ α ∧ γ ≤ α ∧ h = iteratedPderiv β f * iteratedPderiv γ g} := by
  classical
  have hmain : ∀ N : ℕ, ∀ α : σ →₀ ℕ, α.sum (fun _ u ↦ u) = N →
      iteratedPderiv α (f * g) ∈ AddSubmonoid.closure
        {h : MvPowerSeries σ K | ∃ β γ : σ →₀ ℕ,
          β ≤ α ∧ γ ≤ α ∧ h = iteratedPderiv β f * iteratedPderiv γ g} := by
    intro N
    induction N with
    | zero =>
      intro α hN
      obtain rfl := finsupp_eq_zero_of_sum_eq_zero hN
      rw [iteratedPderiv_zero]
      exact AddSubmonoid.subset_closure ⟨0, 0, le_rfl, le_rfl, by simp [iteratedPderiv_zero]⟩
    | succ N ih =>
      intro α hN
      obtain ⟨i, α', hα_eq, hα'_sum⟩ := exists_sub_single_of_sum_eq_succ hN
      have hα'_le : α' ≤ α := by
        rw [← hα_eq]
        exact le_self_add
      let A : AddSubmonoid (MvPowerSeries σ K) := AddSubmonoid.closure
        {h | ∃ β γ : σ →₀ ℕ, β ≤ α ∧ γ ≤ α ∧ h = iteratedPderiv β f * iteratedPderiv γ g}
      have hstep : ∀ x ∈ AddSubmonoid.closure
          {h | ∃ β γ : σ →₀ ℕ, β ≤ α' ∧ γ ≤ α' ∧ h = iteratedPderiv β f * iteratedPderiv γ g},
          pderiv i x ∈ A := by
        intro x hx
        induction hx using AddSubmonoid.closure_induction with
        | mem y hy =>
          obtain ⟨β, γ, hβ, hγ, rfl⟩ := hy
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_iteratedPderiv,
            pderiv_iteratedPderiv, mul_comm (iteratedPderiv γ g)]
          refine A.add_mem (AddSubmonoid.subset_closure ⟨β, γ + Finsupp.single i 1,
            hβ.trans hα'_le, (add_le_add hγ le_rfl).trans_eq hα_eq, rfl⟩)
            (AddSubmonoid.subset_closure ⟨β + Finsupp.single i 1, γ,
              (add_le_add hβ le_rfl).trans_eq hα_eq, hγ.trans hα'_le, rfl⟩)
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact A.add_mem hx hy
      have hgoal := hstep _ (ih α' hα'_sum)
      dsimp only [A] at hgoal
      rw [← hα_eq, ← pderiv_iteratedPderiv]
      rwa [← hα_eq] at hgoal
  exact hmain _ α rfl

/-- The product of two D-finite series is D-finite. -/
protected theorem mul (hf : IsDFinite k f) (hg : IsDFinite k g) : IsDFinite k (f * g) := by
  classical
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  let u : Finset (MvPowerSeries σ K) := Finset.image₂ (· * ·) s t
  let U : Submodule (MvPolynomial σ k) (MvPowerSeries σ K) :=
    Submodule.span (MvPolynomial σ k) (u : Set (MvPowerSeries σ K))
  have hspan_mul : Submodule.span (MvPolynomial σ k) (s : Set (MvPowerSeries σ K)) *
      Submodule.span (MvPolynomial σ k) (t : Set (MvPowerSeries σ K)) ≤ U := by
    dsimp only [U, u]
    rw [Submodule.span_mul_span, Finset.coe_image₂]
    rfl
  have hclosure : ∀ α : σ →₀ ℕ, ∀ x ∈ AddSubmonoid.closure
      {h : MvPowerSeries σ K | ∃ β γ : σ →₀ ℕ,
        β ≤ α ∧ γ ≤ α ∧ h = iteratedPderiv β f * iteratedPderiv γ g},
      ∃ r : MvPolynomial σ k, r ≠ 0 ∧ r • x ∈ U := by
    intro α x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨β, γ, _, _, rfl⟩ := hy
      obtain ⟨r₁, hr₁, h₁⟩ := hs β
      obtain ⟨r₂, hr₂, h₂⟩ := ht γ
      refine ⟨r₁ * r₂, mul_ne_zero hr₁ hr₂, ?_⟩
      rw [← smul_mul_smul_comm]
      exact hspan_mul (Submodule.mul_mem_mul h₁ h₂)
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r₁, hr₁, h₁⟩ := hx
      obtain ⟨r₂, hr₂, h₂⟩ := hy
      refine ⟨r₁ * r₂, mul_ne_zero hr₁ hr₂, ?_⟩
      rw [smul_add]
      refine U.add_mem ?_ ?_
      · rw [mul_comm r₁ r₂, mul_smul]; exact U.smul_mem r₂ h₁
      · rw [mul_smul]; exact U.smul_mem r₁ h₂
  exact ⟨u, fun α ↦ hclosure α _ (iteratedPderiv_mul_mem_addSubmonoid α f g)⟩

/-- Natural powers of a D-finite series are D-finite. -/
protected theorem pow (hf : IsDFinite k f) (n : ℕ) : IsDFinite k (f ^ n) := by
  induction n with
  | zero => simpa using isDFinite_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

/-- Multiplying a D-finite series by `p : MvPolynomial σ k` preserves D-finiteness. -/
protected theorem smul_mvPolynomial (p : MvPolynomial σ k) (hf : IsDFinite k f) :
    IsDFinite k (p • f) := by
  rw [← polyMap_mul_eq_smul]
  exact (isDFinite_polyMap p).mul hf

/-- D-finiteness over `k` implies D-finiteness over any intermediate field `k'` with compatible
algebra maps `k → k' → K`. -/
theorem tower_top {k' : Type*} [Field k'] [Algebra k k'] [Algebra k' K]
    [IsScalarTower k k' K] (hf : IsDFinite k f) : IsDFinite k' f := by
  classical
  obtain ⟨s, hs⟩ := hf
  have hsmul_map : ∀ (p : MvPolynomial σ k) (y : MvPowerSeries σ K),
      (MvPolynomial.map (algebraMap k k') p) • y = p • y := by
    intro p y
    rw [← polyMap_mul_eq_smul, ← polyMap_mul_eq_smul]
    congr 1
    ext d
    simp only [polyMap_apply, coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_map,
      ← IsScalarTower.algebraMap_apply]
  have hmem : ∀ z ∈ Submodule.span (MvPolynomial σ k) (s : Set (MvPowerSeries σ K)),
      z ∈ Submodule.span (MvPolynomial σ k') (s : Set (MvPowerSeries σ K)) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => simp
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [← hsmul_map]; exact Submodule.smul_mem _ _ hx
  refine ⟨s, fun α ↦ ?_⟩
  obtain ⟨r, hr0, hr⟩ := hs α
  have hr'0 : MvPolynomial.map (algebraMap k k') r ≠ 0 := by
    intro h0
    apply hr0
    exact (MvPolynomial.map_injective (algebraMap k k') (algebraMap k k').injective)
      (by simpa using h0)
  refine ⟨MvPolynomial.map (algebraMap k k') r, hr'0, ?_⟩
  rw [hsmul_map]
  exact hmem _ hr

end IsDFinite

/-- Finite sums of D-finite series are D-finite. -/
theorem isDFinite_sum {ι : Type*} (s : Finset ι) {g : ι → MvPowerSeries σ K}
    (hg : ∀ i ∈ s, IsDFinite k (g i)) : IsDFinite k (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDFinite_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Finite products of D-finite series are D-finite. -/
theorem isDFinite_prod {ι : Type*} (s : Finset ι) {g : ι → MvPowerSeries σ K}
    (hg : ∀ i ∈ s, IsDFinite k (g i)) : IsDFinite k (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDFinite_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

end Closure

section Rational

/-- Every rational multivariate formal power series over a field `K` is D-finite over `K`. -/
theorem isDFinite_of_isRational {σ K : Type*} [Field K] {f : MvPowerSeries σ K}
    (hf : f.IsRational) : IsDFinite K f := by
  obtain ⟨P, Q, hQ, hPQ⟩ := hf.exists_ne_zero
  refine isDFinite_of_mul_eq_polyMap (k := K) (K := K) (P := P) hQ ?_
  have hcoe (A : MvPolynomial σ K) : polyMap K K σ A = (A : MvPowerSeries σ K) := by
    ext d
    simp
  rw [hcoe Q, hcoe P]
  exact hPQ

end Rational

/-! ### Univariate equivalence for `[Unique σ]` -/

section UniqueEquiv

variable {k σ K : Type*} [Field k] [CommRing K] [Algebra k K] [Unique σ]

/-- Under `uniqueAlgEquiv σ K`, coordinate partial differentiation corresponds to univariate
`PowerSeries.derivative`. -/
theorem uniqueAlgEquiv_pderiv (f : MvPowerSeries σ K) :
    uniqueAlgEquiv σ K (pderiv default f) = PowerSeries.derivative (uniqueAlgEquiv σ K f) := by
  ext n
  rw [coeff_uniqueAlgEquiv, coeff_pderiv, PowerSeries.coeff_derivative, coeff_uniqueAlgEquiv,
    Finsupp.single_add, Finsupp.single_eq_same]

/-- Under `uniqueAlgEquiv σ K`, iterated coordinate partial differentiation corresponds to iterates
of `PowerSeries.derivative`. -/
theorem uniqueAlgEquiv_iterate_pderiv (m : ℕ) (f : MvPowerSeries σ K) :
    uniqueAlgEquiv σ K ((pderiv default)^[m] f) =
      (PowerSeries.derivative)^[m] (uniqueAlgEquiv σ K f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', uniqueAlgEquiv_pderiv, ih, Function.iterate_succ_apply']

/-- Under `uniqueAlgEquiv σ K`, the scalar action of `MvPolynomial σ k` matches the scalar action
of `Polynomial k` via `MvPolynomial.uniqueAlgEquiv k σ`. -/
theorem uniqueAlgEquiv_smul_poly (p : MvPolynomial σ k) (f : MvPowerSeries σ K) :
    uniqueAlgEquiv σ K (p • f) =
      (MvPolynomial.uniqueAlgEquiv k σ p) • (uniqueAlgEquiv σ K f) := by
  rw [← polyMap_mul_eq_smul, map_mul, Algebra.smul_def]
  congr 1
  ext n
  rw [coeff_uniqueAlgEquiv, polyMap_apply, coeff_map, MvPolynomial.coeff_coe,
    PowerSeries.algebraMap_apply', PowerSeries.coeff_map, Polynomial.coeff_coe,
    MvPolynomial.coeff_uniqueAlgEquiv]

/-- Over a `[Unique σ]` variable type, a multivariate power series `f : MvPowerSeries σ K` is
D-finite over `k` if and only if its univariate counterpart `uniqueAlgEquiv σ K f` is D-finite
over `k`. -/
theorem isDFinite_uniqueAlgEquiv_iff {f : MvPowerSeries σ K} :
    IsDFinite k f ↔ PowerSeries.IsDFinite k (uniqueAlgEquiv σ K f) := by
  classical
  rw [PowerSeries.isDFinite_iff_exists_smul_iterate_mem_span]
  let e := uniqueAlgEquiv σ K
  let ep := MvPolynomial.uniqueAlgEquiv k σ
  constructor
  · rintro ⟨s, hs⟩
    have hmem : ∀ z ∈ Submodule.span (MvPolynomial σ k) (s : Set (MvPowerSeries σ K)),
        e z ∈ Submodule.span (Polynomial k) ((s.image e : Finset _) : Set _) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [uniqueAlgEquiv_smul_poly]; exact Submodule.smul_mem _ _ hx
    refine ⟨s.image e, fun m ↦ ?_⟩
    obtain ⟨r, hr0, hr⟩ := hs (Finsupp.single default m)
    have hr'0 : ep r ≠ 0 := by
      intro h0
      exact hr0 (ep.injective (by simpa using h0))
    refine ⟨ep r, hr'0, ?_⟩
    rw [iteratedPderiv_single] at hr
    rw [← uniqueAlgEquiv_iterate_pderiv, ← uniqueAlgEquiv_smul_poly]
    exact hmem _ hr
  · rintro ⟨s, hs⟩
    have hmem : ∀ z ∈ Submodule.span (Polynomial k) (s : Set (PowerSeries K)),
        e.symm z ∈ Submodule.span (MvPolynomial σ k) ((s.image e.symm : Finset _) : Set _) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        have hsymm_smul : e.symm (c • x) = (ep.symm c) • e.symm x := by
          apply e.injective
          rw [e.apply_symm_apply, uniqueAlgEquiv_smul_poly, AlgEquiv.apply_symm_apply,
            e.apply_symm_apply]
        rw [hsymm_smul]
        exact Submodule.smul_mem _ _ hx
    refine ⟨s.image e.symm, fun α ↦ ?_⟩
    obtain ⟨r, hr0, hr⟩ := hs (α default)
    have hr'0 : ep.symm r ≠ 0 := by
      intro h0
      exact hr0 (ep.symm.injective (by simpa using h0))
    refine ⟨ep.symm r, hr'0, ?_⟩
    have hα : Finsupp.single default (α default) = α := (Finsupp.unique_single α).symm
    have hinv : (ep.symm r) • iteratedPderiv α f =
        e.symm (r • (PowerSeries.derivative)^[α default] (e f)) := by
      apply e.injective
      rw [e.apply_symm_apply, uniqueAlgEquiv_smul_poly, AlgEquiv.apply_symm_apply,
        ← uniqueAlgEquiv_iterate_pderiv, ← iteratedPderiv_single, hα]
    rw [hinv]
    exact hmem _ hr

end UniqueEquiv

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Every geometric ray series `geomMonomial a` with nonzero multi-index `a ≠ 0` is D-finite
over `k`. -/
theorem isDFinite_geomMonomial {k σ K : Type*} [Field k] [CommRing K] [Algebra k K]
    {a : σ →₀ ℕ} (ha : a ≠ 0) : IsDFinite k (geomMonomial (R := K) a) := by
  classical
  let Q : MvPolynomial σ k := 1 - MvPolynomial.monomial a 1
  have hQ0 : Q ≠ 0 := by
    intro h0
    have hc := congrArg MvPolynomial.constantCoeff h0
    rw [map_sub, map_one, MvPolynomial.constantCoeff_monomial, ite_eq_right ha, sub_zero,
      map_zero] at hc
    exact one_ne_zero hc
  have hpoly : polyMap k K σ Q =
      ((1 - MvPolynomial.monomial a (1 : K) : MvPolynomial σ K) : MvPowerSeries σ K) := by
    ext d
    simp only [polyMap_apply, coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_one, MvPolynomial.coeff_monomial, Q]
    by_cases hd0 : d = 0 <;> by_cases hda : a = d <;> simp [hd0, hda]
  refine isDFinite_of_mul_eq_polyMap (P := 1) hQ0 ?_
  rw [hpoly, one_sub_monomial_mul_geomMonomial (R := K) ha]
  simp

/-- Positive bivariate witness: the diagonal geometric series `∑_{n ≥ 0} (X₀ X₁)^n` in
`MvPowerSeries (Fin 2) K` is D-finite over `k`. -/
theorem isDFinite_geomMonomial_fin2_diag {k K : Type*} [Field k] [CommRing K] [Algebra k K] :
    IsDFinite k (geomMonomial (R := K) (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)) := by
  refine isDFinite_geomMonomial ?_
  intro h0
  have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h0
  simp at this

/-- Multivariate super-exponential power series `∑_{n ≥ 0} 2^(n²) X₀ⁿ` in `MvPowerSeries (Fin 1) ℚ`.
-/
def superExpMvSeries : MvPowerSeries (Fin 1) ℚ :=
  fun d ↦ (2 : ℚ) ^ (d 0 ^ 2)

/-- Unfolding formula for `MvPowerSeries.superExpMvSeries`. -/
theorem superExpMvSeries_def :
    superExpMvSeries = fun d : Fin 1 →₀ ℕ ↦ (2 : ℚ) ^ (d 0 ^ 2) := by
  rfl

/-- Coefficient formula for `MvPowerSeries.superExpMvSeries`. -/
@[simp]
theorem coeff_superExpMvSeries (d : Fin 1 →₀ ℕ) :
    coeff d superExpMvSeries = (2 : ℚ) ^ (d 0 ^ 2) := by
  rfl

/-- Negative witness: `superExpMvSeries` is not D-finite over `ℚ`. -/
theorem not_isDFinite_superExpMvSeries : ¬ IsDFinite ℚ superExpMvSeries := by
  intro h
  have h1 := isDFinite_uniqueAlgEquiv_iff.mp h
  have heq : uniqueAlgEquiv (Fin 1) ℚ superExpMvSeries = PowerSeries.superExpSeries := by
    ext n
    rw [coeff_uniqueAlgEquiv, coeff_superExpMvSeries,
      show (Finsupp.single (default : Fin 1) n) 0 = n by
        rw [show (0 : Fin 1) = default from rfl, Finsupp.single_eq_same],
      PowerSeries.coeff_superExpSeries]
  rw [heq] at h1
  exact PowerSeries.not_isDFinite_superExpSeries h1

end Witnesses

end MvPowerSeries

end
