module

public import PaperLib.AlgebraicGeometry.Rigid.OverconvergentLaurent
public import PaperLib.RingTheory.Dagger.CompletionAdjunction

import PaperLib.RingTheory.Dagger.LaurentBridge.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.RingTheory.Dagger.ClosedIdeal
import TauCeti.RingTheory.Dagger.Jacobson
import TauCeti.RingTheory.Dagger.KrullDimension
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors

/-!
# Hyperbola Presentation and Dagger Structure of `OverconvergentLaurent`

Algebraic hyperbola presentation and dagger-algebra structure of `OverconvergentLaurent R`
(`R⟨T^{±1}⟩†`): `laurentHyperbolaProj : W_2(R) →ₐ[R] R⟨T^{±1}⟩†` is contractive and surjective
with exact kernel `(X_0 X_1 - 1)`, yielding `washnitzerQuotientHyperbolaAlgEquiv` (isometric over
complete nontrivially normed fields). Over any complete ultrametric field `K`, `K⟨T^{±1}⟩†` is a
Noetherian Jacobson `K`-dagger domain of Krull dimension `1` whose affinoid completion is
identified with `T_2(K) ⧸ (X_0 X_1 - 1)` by `completionOverconvergentLaurentEquiv`.

## Main declarations

* `TauCeti.Dagger.laurentHyperbolaProj`, `TauCeti.Dagger.ker_laurentHyperbolaProj`,
  `TauCeti.Dagger.washnitzerQuotientHyperbolaAlgEquiv`
* `TauCeti.Dagger.overconvergentLaurent_isDaggerAlgebra`,
  `TauCeti.Dagger.overconvergentLaurent_isDomain`,
  `TauCeti.Dagger.ringKrullDim_overconvergentLaurent`,
  `TauCeti.Dagger.norm_washnitzerQuotientHyperbolaAlgEquiv`,
  `TauCeti.Dagger.completionOverconvergentLaurentEquiv`
-/

public section

open Filter Topology _root_.MvPowerSeries AlgebraicGeometry PaperLib.AlgebraicGeometry

namespace TauCeti.Dagger

/-! ### 1. Hyperbola presentation `W_2(R) ⧸ (X_0 X_1 - 1) ≃ₐ[R] R⟨T^{±1}⟩†` -/

section HyperbolaPresentation
private noncomputable def fin2PairEquiv : (ℕ × ℕ) ≃ (Fin 2 →₀ ℕ) where
  toFun p := Finsupp.single 0 p.1 + Finsupp.single 1 p.2
  invFun e := (e 0, e 1)
  left_inv p := by simp
  right_inv e := by ext i; fin_cases i <;> simp

private theorem degree_fin2 (e : Fin 2 →₀ ℕ) : e.degree = e 0 + e 1 := by
  conv_lhs => rw [← fin2PairEquiv.right_inv e]
  dsimp [fin2PairEquiv]; rw [map_add, Finsupp.degree_single, Finsupp.degree_single]

private noncomputable def hyperbolaDiagIndex (m : ℤ) (j : ℕ) : Fin 2 →₀ ℕ :=
  if 0 ≤ m then fin2PairEquiv (m.natAbs + j, j) else fin2PairEquiv (j, m.natAbs + j)

private theorem hyperbolaDiagIndex_zero_apply (m : ℤ) (j : ℕ) :
    hyperbolaDiagIndex m j 0 = if 0 ≤ m then m.natAbs + j else j := by
  dsimp [hyperbolaDiagIndex, fin2PairEquiv]
  split_ifs <;> simp [show ∀ k, (Finsupp.single (1 : Fin 2) k) 0 = 0 from fun _ ↦
    Finsupp.single_eq_of_ne (by decide)]

private theorem hyperbolaDiagIndex_one_apply (m : ℤ) (j : ℕ) :
    hyperbolaDiagIndex m j 1 = if 0 ≤ m then j else m.natAbs + j := by
  dsimp [hyperbolaDiagIndex, fin2PairEquiv]
  split_ifs <;> simp [show ∀ k, (Finsupp.single (0 : Fin 2) k) 1 = 0 from fun _ ↦
    Finsupp.single_eq_of_ne (by decide)]

private noncomputable def hyperbolaFiberEquiv (m : ℤ) :
    ℕ ≃ {e : Fin 2 →₀ ℕ // (e 0 : ℤ) - (e 1 : ℤ) = m} where
  toFun j := ⟨hyperbolaDiagIndex m j, by
    rw [hyperbolaDiagIndex_zero_apply, hyperbolaDiagIndex_one_apply]; split_ifs <;> omega⟩
  invFun e := if 0 ≤ m then e.1 1 else e.1 0
  left_inv j := by
    dsimp; rw [hyperbolaDiagIndex_zero_apply, hyperbolaDiagIndex_one_apply]; split_ifs <;> rfl
  right_inv := fun ⟨e, he⟩ ↦ Subtype.ext <| fin2PairEquiv.symm.injective <| by
    ext <;> dsimp [fin2PairEquiv]
    · rw [hyperbolaDiagIndex_zero_apply]; split_ifs <;> omega
    · rw [hyperbolaDiagIndex_one_apply]; split_ifs <;> omega

private theorem isOverconvergent_hyperbolaCoeff {R : Type*} [NormedCommRing R]
    [IsUltrametricDist R] (f : washnitzerAlgebra (Fin 2) R) :
    IsOverconvergentLaurent (fun m : ℤ ↦
      ∑' ab : {e : Fin 2 →₀ ℕ // (e 0 : ℤ) - (e 1 : ℤ) = m},
        coeff ab.1 (f : MvPowerSeries (Fin 2) R)) := by
  obtain ⟨ρ, hρ, hf⟩ := mem_washnitzerAlgebra.mp f.2
  obtain ⟨ρ₁, h1, hρ₁⟩ := exists_between hρ
  have hρ₁_pos : 0 < ρ₁ := zero_lt_one.trans h1
  have hlim := isRestricted_const_iff.mp
    (TauCeti.MvPowerSeries.isRestricted_of_le hf (fun _ ↦ hρ₁_pos.le) (fun _ ↦ hρ₁.le))
  refine ⟨ρ₁, h1, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hhalf : 0 < ε / 2 := half_pos hε
  have hfin := eventually_cofinite.mp (hlim.eventually (gt_mem_nhds hhalf))
  rw [eventually_cofinite]
  refine (hfin.image fun e : Fin 2 →₀ ℕ ↦ (e 0 : ℤ) - (e 1 : ℤ)).subset fun m hm ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_0_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ₁_pos.le _)), not_lt] at hm
  by_contra hnot
  have htsum : ‖∑' ab : {e : Fin 2 →₀ ℕ // (e 0 : ℤ) - (e 1 : ℤ) = m},
      coeff ab.1 (f : MvPowerSeries (Fin 2) R)‖ ≤ (ε / 2) / ρ₁ ^ m.natAbs :=
    IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (div_nonneg hhalf.le (pow_nonneg hρ₁_pos.le _)) fun ⟨e, he⟩ ↦ by
        have he_lt : ‖coeff e (f : MvPowerSeries (Fin 2) R)‖ * ρ₁ ^ e.degree < ε / 2 := by
          by_contra hge; exact hnot ⟨e, hge, he⟩
        rw [le_div_iff₀ (pow_pos hρ₁_pos _)]
        exact (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h1.le (by rw [degree_fin2]; omega)) (norm_nonneg _)).trans he_lt.le
  linarith [(le_div_iff₀ (pow_pos hρ₁_pos _)).mp htsum]

private noncomputable def laurentHyperbolaProjFun {S : Type*} [NormedCommRing S]
    [IsUltrametricDist S] (f : washnitzerAlgebra (Fin 2) S) : OverconvergentLaurent S :=
  ⟨fun m : ℤ ↦ ∑' ab : {e : Fin 2 →₀ ℕ // (e 0 : ℤ) - (e 1 : ℤ) = m},
    coeff ab.1 (f : MvPowerSeries (Fin 2) S), isOverconvergent_hyperbolaCoeff f⟩

private theorem coeff_laurentHyperbolaProjFun {S : Type*} [NormedCommRing S]
    [IsUltrametricDist S] (f : washnitzerAlgebra (Fin 2) S) (m : ℤ) :
    (laurentHyperbolaProjFun f).coeff m =
      ∑' ab : {e : Fin 2 →₀ ℕ // (e 0 : ℤ) - (e 1 : ℤ) = m},
        coeff ab.1 (f : MvPowerSeries (Fin 2) S) := rfl

private noncomputable def hyperbolaSectionSeries {S : Type*} [NormedCommRing S]
    (d : OverconvergentLaurent S) : MvPowerSeries (Fin 2) S := fun e ↦
  if e 1 = 0 then d.coeff (e 0 : ℤ) else if e 0 = 0 then d.coeff (-(e 1 : ℤ)) else 0

private theorem coeff_hyperbolaSectionSeries {S : Type*} [NormedCommRing S]
    (d : OverconvergentLaurent S) (e : Fin 2 →₀ ℕ) :
    coeff e (hyperbolaSectionSeries d) =
      if e 1 = 0 then d.coeff (e 0 : ℤ) else if e 0 = 0 then d.coeff (-(e 1 : ℤ)) else 0 := rfl

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

private theorem summable_coeff_washnitzer_fin2 (f : washnitzerAlgebra (Fin 2) R) :
    Summable (fun e : Fin 2 →₀ ℕ ↦ coeff e (f : MvPowerSeries (Fin 2) R)) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (tendsto_zero_iff_norm_tendsto_zero.mpr
      (isRestricted_one_iff.mp (isRestricted_of_mem_washnitzerAlgebra f.2 zero_le_one le_rfl)))

private theorem hyperbola_mul_eq (f g : washnitzerAlgebra (Fin 2) R) (m : ℤ) :
    (∑' ab : {e : Fin 2 →₀ ℕ // (e 0 : ℤ) - (e 1 : ℤ) = m},
      coeff ab.1 ((f * g : washnitzerAlgebra (Fin 2) R) : MvPowerSeries (Fin 2) R)) =
    ∑' n : ℤ,
      (∑' a : {e : Fin 2 →₀ ℕ // (e 0 : ℤ) - (e 1 : ℤ) = n},
        coeff a.1 (f : MvPowerSeries (Fin 2) R)) *
      (∑' b : {e : Fin 2 →₀ ℕ // (e 0 : ℤ) - (e 1 : ℤ) = m - n},
        coeff b.1 (g : MvPowerSeries (Fin 2) R)) := by
  classical
  let cf : (Fin 2 →₀ ℕ) → R := fun e ↦ coeff e (f : MvPowerSeries (Fin 2) R)
  let cg : (Fin 2 →₀ ℕ) → R := fun e ↦ coeff e (g : MvPowerSeries (Fin 2) R)
  have hcf : ZeroAtFilter cofinite cf := tendsto_zero_iff_norm_tendsto_zero.mpr
    (isRestricted_one_iff.mp (isRestricted_of_mem_washnitzerAlgebra f.2 zero_le_one le_rfl))
  have hcg : ZeroAtFilter cofinite cg := tendsto_zero_iff_norm_tendsto_zero.mpr
    (isRestricted_one_iff.mp (isRestricted_of_mem_washnitzerAlgebra g.2 zero_le_one le_rfl))
  have hquad : Summable (fun pq : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ cf pq.1 * cg pq.2) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (tendsto_mul_cofinite_nhds_zero hcf hcg)
  let diff : (Fin 2 →₀ ℕ) → ℤ := fun e ↦ (e 0 : ℤ) - (e 1 : ℤ)
  have hdiff_add (x y : Fin 2 →₀ ℕ) : diff (x + y) = diff x + diff y := by
    simp only [diff, Finsupp.coe_add, Pi.add_apply, Nat.cast_add]; omega
  let P := {pq : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) // diff pq.1 + diff pq.2 = m}
  have hP := (hquad.subtype (fun pq ↦ diff pq.1 + diff pq.2 = m)).hasSum
  let grp1 : P → {e : Fin 2 →₀ ℕ // diff e = m} := fun pq ↦ ⟨pq.1.1 + pq.1.2, hdiff_add _ _ ▸ pq.2⟩
  let grp2 : P → ℤ := fun pq ↦ diff pq.1.1
  have hlhs : (∑' ab : {e : Fin 2 →₀ ℕ // diff e = m},
      coeff ab.1 ((f * g : washnitzerAlgebra (Fin 2) R) : MvPowerSeries (Fin 2) R)) =
      ∑' ab : {e : Fin 2 →₀ ℕ // diff e = m},
        ∑' b : grp1 ⁻¹' {ab}, cf b.1.1.1 * cg b.1.1.2 := tsum_congr fun ab ↦ by
    change coeff ab.1 ((f : MvPowerSeries (Fin 2) R) * (g : MvPowerSeries (Fin 2) R)) = _
    rw [MvPowerSeries.coeff_mul]
    let eqv1 : (grp1 ⁻¹' {ab}) ≃ ↥(Finset.antidiagonal ab.1) :=
      { toFun := fun b ↦ ⟨b.1.1, Finset.mem_antidiagonal.mpr (congrArg Subtype.val b.2)⟩
        invFun := fun pq ↦ ⟨⟨pq.1, by
            rw [← hdiff_add, Finset.mem_antidiagonal.mp pq.2]; exact ab.2⟩,
          Subtype.ext (Finset.mem_antidiagonal.mp pq.2)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact ((eqv1.tsum_eq (fun pq : ↥(Finset.antidiagonal ab.1) ↦ cf pq.1.1 * cg pq.1.2)).trans
      ((tsum_fintype _).trans
        (Finset.sum_coe_sort (Finset.antidiagonal ab.1) (fun p ↦ cf p.1 * cg p.2)))).symm
  have hrhs : (∑' n : ℤ, (∑' a : {e : Fin 2 →₀ ℕ // diff e = n}, cf a.1) *
      (∑' b : {e : Fin 2 →₀ ℕ // diff e = m - n}, cg b.1)) =
      ∑' n : ℤ, ∑' b : grp2 ⁻¹' {n}, cf b.1.1.1 * cg b.1.1.2 := tsum_congr fun n ↦ by
    let eqv2 : ({e : Fin 2 →₀ ℕ // diff e = n} × {e : Fin 2 →₀ ℕ // diff e = m - n}) ≃
        (grp2 ⁻¹' {n}) :=
      { toFun := fun ⟨a, b⟩ ↦ ⟨⟨(a.1, b.1), by dsimp; rw [a.2, b.2, add_sub_cancel]⟩, a.2⟩
        invFun := fun p ↦ (⟨p.1.1.1, p.2⟩, ⟨p.1.1.2, by
            have hp1 := p.1.2; have hp2 : diff p.1.1.1 = n := p.2; omega⟩)
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl }
    have ha_sum : Summable (fun a : {e : Fin 2 →₀ ℕ // diff e = n} ↦ cf a.1) :=
      (summable_coeff_washnitzer_fin2 f).subtype _
    have hb_sum : Summable (fun b : {e : Fin 2 →₀ ℕ // diff e = m - n} ↦ cg b.1) :=
      (summable_coeff_washnitzer_fin2 g).subtype _
    have hprod : Summable (fun ab : {e // diff e = n} × {e // diff e = m - n} ↦
        cf ab.1.1 * cg ab.2.1) :=
      eqv2.summable_iff.mpr ((hquad.subtype _).subtype _)
    exact (ha_sum.hasSum.mul hb_sum.hasSum hprod).tsum_eq.symm.trans
      (eqv2.tsum_eq (fun p : grp2 ⁻¹' {n} ↦ cf p.1.1.1 * cg p.1.1.2))
  exact (hlhs.trans (hP.tsum_fiberwise grp1).tsum_eq).trans
    (hrhs.trans (hP.tsum_fiberwise grp2).tsum_eq).symm

/-- **Hyperbola Laurent projection** `Π_Laur : W_2(R) →ₐ[R] R⟨T^{±1}⟩†` summing coefficients of
a two-variable overconvergent series along each diagonal `a - b = m`. -/
noncomputable def laurentHyperbolaProj :
    washnitzerAlgebra (Fin 2) R →ₐ[R] OverconvergentLaurent R where
  toFun := laurentHyperbolaProjFun
  map_one' := by
    ext m; rw [coeff_laurentHyperbolaProjFun, OverconvergentLaurent.coeff_one, Subalgebra.coe_one]
    by_cases hm : m = 0
    · subst hm; rw [Pi.single_eq_same, tsum_eq_single ⟨0, by simp⟩]; · simp
      rintro ⟨e, _⟩ hne; simp [coeff_one, show e ≠ 0 from fun h ↦ hne (Subtype.ext h)]
    · rw [Pi.single_eq_of_ne hm]
      exact (tsum_congr fun ⟨e, he⟩ ↦ by
        simp [coeff_one, show e ≠ 0 from fun h ↦ hm (by subst h; simp at he; exact he.symm)]).trans
        tsum_zero
  map_mul' f g := by
    ext m; rw [coeff_laurentHyperbolaProjFun, OverconvergentLaurent.coeff_mul]
    simp_rw [coeff_laurentHyperbolaProjFun]; exact hyperbola_mul_eq f g m
  map_zero' := by ext m; rw [coeff_laurentHyperbolaProjFun]; simp
  map_add' f g := by
    ext m; rw [coeff_laurentHyperbolaProjFun, OverconvergentLaurent.coeff_add,
      coeff_laurentHyperbolaProjFun, coeff_laurentHyperbolaProjFun]
    have hcoe : ((f + g : washnitzerAlgebra (Fin 2) R) : MvPowerSeries (Fin 2) R) =
        (f : MvPowerSeries (Fin 2) R) + (g : MvPowerSeries (Fin 2) R) := rfl
    simp_rw [hcoe, map_add]
    exact ((summable_coeff_washnitzer_fin2 f).subtype _).tsum_add
      ((summable_coeff_washnitzer_fin2 g).subtype _)
  commutes' c := by
    ext m; rw [coeff_laurentHyperbolaProjFun, OverconvergentLaurent.algebraMap_eq_C,
      OverconvergentLaurent.coeff_C]
    have halg : ((algebraMap R (washnitzerAlgebra (Fin 2) R) c : washnitzerAlgebra (Fin 2) R) :
        MvPowerSeries (Fin 2) R) = MvPowerSeries.C c := rfl
    simp_rw [halg]
    by_cases hm : m = 0
    · subst hm; rw [Pi.single_eq_same, tsum_eq_single ⟨0, by simp⟩]
      · exact MvPowerSeries.coeff_zero_C c
      · rintro ⟨e, _⟩ hne; exact MvPowerSeries.coeff_C_of_ne_zero (fun h ↦ hne (Subtype.ext h)) c
    · rw [Pi.single_eq_of_ne hm]
      exact (tsum_congr fun ⟨e, he⟩ ↦ MvPowerSeries.coeff_C_of_ne_zero
        (fun h ↦ hm (by subst h; simp at he; exact he.symm)) c).trans tsum_zero

/-- Diagonal coefficient formula for `laurentHyperbolaProj`. -/
@[simp, grind =] theorem coeff_laurentHyperbolaProj (f : washnitzerAlgebra (Fin 2) R) (m : ℤ) :
    (laurentHyperbolaProj f).coeff m =
      ∑' ab : {e : Fin 2 →₀ ℕ // (e 0 : ℤ) - (e 1 : ℤ) = m},
        coeff ab.1 (f : MvPowerSeries (Fin 2) R) := (rfl)

/-- `laurentHyperbolaProj` contracts the Gauss norm: `‖Π_Laur(f)‖ ≤ ‖f‖`. -/
theorem norm_laurentHyperbolaProj_le (f : washnitzerAlgebra (Fin 2) R) :
    ‖laurentHyperbolaProj f‖ ≤ ‖f‖ :=
  (OverconvergentLaurent.norm_le_iff (norm_nonneg f)).mpr fun m ↦ by
    rw [coeff_laurentHyperbolaProj]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg f) fun ab ↦
      washnitzerAlgebra.norm_coeff_le f ab.1

private theorem laurentHyperbolaProj_X_aux (i : Fin 2) (k : ℤ)
    (hk : (((Finsupp.single i (1 : ℕ)) 0 : ℕ) : ℤ) -
      (((Finsupp.single i (1 : ℕ)) 1 : ℕ) : ℤ) = k) :
    laurentHyperbolaProj (washnitzerAlgebra.X (Fin 2) R i) =
      OverconvergentLaurent.monomial k 1 := by
  ext m; rw [coeff_laurentHyperbolaProj, OverconvergentLaurent.coeff_monomial,
    washnitzerAlgebra.coe_X]
  by_cases hm : m = k
  · subst hm; rw [Pi.single_eq_same, tsum_eq_single ⟨Finsupp.single i 1, hk⟩]
    · exact MvPowerSeries.coeff_index_single_self_X i
    · rintro ⟨e, _⟩ hne; rw [MvPowerSeries.coeff_X, ite_eq_right (fun h ↦ hne (Subtype.ext h))]
  · rw [Pi.single_eq_of_ne hm]
    refine (tsum_congr fun ⟨e, he⟩ ↦ ?_).trans tsum_zero
    rw [MvPowerSeries.coeff_X, ite_eq_right (fun h : e = Finsupp.single i 1 ↦
      hm (by rw [← he, h, hk]))]

/-- `laurentHyperbolaProj` maps `X 0` to `varT R`. -/
@[simp, grind =] theorem laurentHyperbolaProj_X_zero :
    laurentHyperbolaProj (washnitzerAlgebra.X (Fin 2) R 0) = OverconvergentLaurent.varT R :=
  laurentHyperbolaProj_X_aux 0 1 (by simp)

/-- `laurentHyperbolaProj` maps `X 1` to `varTInv R`. -/
@[simp, grind =] theorem laurentHyperbolaProj_X_one :
    laurentHyperbolaProj (washnitzerAlgebra.X (Fin 2) R 1) = OverconvergentLaurent.varTInv R :=
  laurentHyperbolaProj_X_aux 1 (-1) (by simp)

private noncomputable def hyperbolaSection (d : OverconvergentLaurent R) :
    washnitzerAlgebra (Fin 2) R :=
  ⟨hyperbolaSectionSeries d, by
    obtain ⟨r, hr, hd⟩ := d.isOverconvergent
    have hr0 : 0 ≤ r := zero_le_one.trans hr.le
    refine mem_washnitzerAlgebra.mpr ⟨r, hr, isRestricted_const_iff.mpr ?_⟩
    rw [Metric.tendsto_nhds]; intro ε hε
    have hfin := eventually_cofinite.mp
      ((isOverconvergentLaurentRadius_iff.mp hd).eventually (gt_mem_nhds hε))
    let mapIdx : ℤ → Fin 2 →₀ ℕ := fun n ↦
      if 0 ≤ n then Finsupp.single 0 n.natAbs else Finsupp.single 1 n.natAbs
    rw [eventually_cofinite]
    refine (hfin.image mapIdx).subset fun e he ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_0_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)),
      coeff_hyperbolaSectionSeries, not_lt] at he
    by_cases he1 : e 1 = 0
    · rw [ite_eq_left he1] at he
      refine ⟨(e 0 : ℤ), by simpa [degree_fin2, he1] using he, ?_⟩
      change (if (0 : ℤ) ≤ (e 0 : ℤ) then Finsupp.single 0 (e 0 : ℤ).natAbs
        else Finsupp.single 1 (e 0 : ℤ).natAbs) = e
      rw [ite_eq_left (Nat.cast_nonneg _), Int.natAbs_natCast]; ext i; fin_cases i <;> simp [he1]
    · rw [ite_eq_right he1] at he
      by_cases he0 : e 0 = 0
      · rw [ite_eq_left he0] at he
        refine ⟨-(e 1 : ℤ), by simpa [degree_fin2, he0] using he, ?_⟩
        change (if (0 : ℤ) ≤ -(e 1 : ℤ) then Finsupp.single 0 (-(e 1 : ℤ)).natAbs
          else Finsupp.single 1 (-(e 1 : ℤ)).natAbs) = e
        rw [ite_eq_right (by omega : ¬ ((0 : ℤ) ≤ -(e 1 : ℤ))), Int.natAbs_neg, Int.natAbs_natCast]
        ext i; fin_cases i <;> simp [he0]
      · rw [ite_eq_right he0, norm_zero, zero_mul] at he; exact absurd he hε.not_ge⟩

private theorem laurentHyperbolaProj_hyperbolaSection (d : OverconvergentLaurent R) :
    laurentHyperbolaProj (hyperbolaSection d) = d := by
  ext m
  rw [coeff_laurentHyperbolaProj, ← (hyperbolaFiberEquiv m).tsum_eq, tsum_eq_single 0]
  · change coeff (hyperbolaDiagIndex m 0) (hyperbolaSectionSeries d) = d.coeff m
    rw [coeff_hyperbolaSectionSeries, hyperbolaDiagIndex_zero_apply, hyperbolaDiagIndex_one_apply]
    by_cases hm : 0 ≤ m
    · simp [hm, Int.natAbs_of_nonneg hm]
    · have hm_ne : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (not_le.mp hm).ne
      simp only [hm, ↓reduceIte, add_zero, hm_ne]; congr 1; omega
  · intro j hj
    change coeff (hyperbolaDiagIndex m j) (hyperbolaSectionSeries d) = 0
    rw [coeff_hyperbolaSectionSeries, hyperbolaDiagIndex_zero_apply, hyperbolaDiagIndex_one_apply]
    by_cases hm : 0 ≤ m <;> simp [hm, hj]

/-- Every `d ∈ OverconvergentLaurent R` lifts along `laurentHyperbolaProj` to `f ∈ W_2(R)` of
equal Gauss norm `‖f‖ = ‖d‖`. -/
theorem exists_laurentHyperbolaProj_eq_and_norm_eq (d : OverconvergentLaurent R) :
    ∃ f : washnitzerAlgebra (Fin 2) R, laurentHyperbolaProj f = d ∧ ‖f‖ = ‖d‖ :=
  ⟨hyperbolaSection d, laurentHyperbolaProj_hyperbolaSection d,
    le_antisymm
      (washnitzerAlgebra.norm_le_iff.mpr fun e ↦ by
        change ‖coeff e (hyperbolaSectionSeries d)‖ ≤ ‖d‖
        rw [coeff_hyperbolaSectionSeries]; split_ifs
        · exact OverconvergentLaurent.norm_coeff_le_norm d _
        · exact OverconvergentLaurent.norm_coeff_le_norm d _
        · rw [norm_zero]; exact norm_nonneg d)
      (by
        have hle := norm_laurentHyperbolaProj_le (hyperbolaSection d)
        rwa [laurentHyperbolaProj_hyperbolaSection] at hle)⟩

/-- The hyperbola Laurent projection `laurentHyperbolaProj` is surjective. -/
theorem laurentHyperbolaProj_surjective :
    Function.Surjective (laurentHyperbolaProj (R := R)) := fun d ↦
  ⟨hyperbolaSection d, laurentHyperbolaProj_hyperbolaSection d⟩

/-- **Exact kernel of the hyperbola Laurent projection**:
`ker Π_Laur = Ideal.span {X 0 * X 1 - 1}` in `washnitzerAlgebra (Fin 2) R`. -/
theorem ker_laurentHyperbolaProj :
    RingHom.ker (laurentHyperbolaProj (R := R)) =
      Ideal.span {washnitzerAlgebra.X (Fin 2) R 0 * washnitzerAlgebra.X (Fin 2) R 1 - 1} := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_singleton_le_iff_mem _ |>.mpr ?_)
  · have hf0 (m : ℤ) :
        (∑' ab : {e : Fin 2 →₀ ℕ // (e 0 : ℤ) - (e 1 : ℤ) = m},
          coeff ab.1 (f : MvPowerSeries (Fin 2) R)) = 0 := by
      simpa only [coeff_laurentHyperbolaProj, OverconvergentLaurent.coeff_zero] using
        congrArg (fun x : OverconvergentLaurent R ↦ x.coeff m) (RingHom.mem_ker.mp hf)
    obtain ⟨ρ, hρ, hfr⟩ := mem_washnitzerAlgebra.mp f.2
    obtain ⟨ρ₁, h1, hρ₁⟩ := exists_between hρ
    have hρ₁_pos : 0 < ρ₁ := zero_lt_one.trans h1
    have hlim := isRestricted_const_iff.mp
      (TauCeti.MvPowerSeries.isRestricted_of_le hfr (fun _ ↦ hρ₁_pos.le) (fun _ ↦ hρ₁.le))
    let shift : (Fin 2 →₀ ℕ) → ℕ → (Fin 2 →₀ ℕ) := fun e j ↦
      e + Finsupp.single 0 (j + 1) + Finsupp.single 1 (j + 1)
    let q_series : MvPowerSeries (Fin 2) R := fun e ↦
      ∑' j : ℕ, coeff (shift e j) (f : MvPowerSeries (Fin 2) R)
    have hq_mem : q_series ∈ washnitzerAlgebra (Fin 2) R := by
      refine mem_washnitzerAlgebra.mpr
        ⟨ρ₁, h1, isRestricted_const_iff.mpr (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)⟩
      have hhalf : 0 < ε / 2 := half_pos hε
      have hfin := eventually_cofinite.mp (hlim.eventually (gt_mem_nhds hhalf))
      let D : ℕ := hfin.toFinset.sup Finsupp.degree + 1
      rw [eventually_cofinite]
      refine (Finsupp.finite_of_degree_lt D).subset fun e he ↦ ?_
      simp only [Set.mem_ofPred_eq, Real.dist_0_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ₁_pos.le _)), not_lt] at he
      by_contra hdeg_ge
      have hdeg_le : D ≤ e.degree := not_lt.mp hdeg_ge
      have htsum : ‖coeff e q_series‖ ≤ (ε / 2) / ρ₁ ^ e.degree :=
        IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
          (div_nonneg hhalf.le (pow_nonneg hρ₁_pos.le _)) fun j ↦ by
            have h_sdeg : e.degree < (shift e j).degree := by
              dsimp [shift]; rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]
              omega
            have hlt : ‖coeff (shift e j) (f : MvPowerSeries (Fin 2) R)‖ *
                ρ₁ ^ (shift e j).degree < ε / 2 := by
              by_contra hge
              have hsup := Finset.le_sup (f := Finsupp.degree) (hfin.mem_toFinset.mpr hge); omega
            rw [le_div_iff₀ (pow_pos hρ₁_pos _)]
            exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le h_sdeg.le)
              (norm_nonneg _)).trans hlt.le
      linarith [(le_div_iff₀ (pow_pos hρ₁_pos _)).mp htsum]
    have hf_sum := summable_coeff_washnitzer_fin2 f
    refine Ideal.mem_span_singleton.mpr ⟨⟨q_series, hq_mem⟩,
      Subtype.ext (MvPowerSeries.ext fun e ↦ ?_)⟩
    simp only [Subalgebra.coe_mul, AddSubgroupClass.coe_sub, washnitzerAlgebra.coe_X,
      sub_mul, one_mul, map_sub]
    rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one,
      MvPowerSeries.coeff_monomial_mul, one_mul]
    have hshift_inj (d : Fin 2 →₀ ℕ) : Function.Injective (shift d) := fun i j hij ↦ by
      have h0 := congrArg (fun x ↦ x 0) hij; simp [shift] at h0; omega
    by_cases hpos : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≤ e
    · rw [ite_eq_left hpos]
      have he0 : 1 ≤ e 0 := by simpa using hpos 0
      have he1 : 1 ≤ e 1 := by simpa using hpos 1
      set e' := e - (Finsupp.single 0 1 + Finsupp.single 1 1)
      have hs : Summable (fun j : ℕ ↦ coeff (shift e' j) (f : MvPowerSeries (Fin 2) R)) :=
        hf_sum.comp_injective (hshift_inj e')
      have hq_e' : coeff e' q_series =
          coeff e (f : MvPowerSeries (Fin 2) R) + coeff e q_series := by
        change (∑' j : ℕ, coeff (shift e' j) (f : MvPowerSeries (Fin 2) R)) = _
        rw [hs.tsum_eq_zero_add]
        have h0_idx : shift e' 0 = e := by ext i; fin_cases i <;> (simp [shift, e']; omega)
        have hsucc_idx (j : ℕ) : shift e' (j + 1) = shift e j := by
          ext i; fin_cases i <;> (simp [shift, e']; omega)
        rw [h0_idx]
        exact congrArg (coeff e (f : MvPowerSeries (Fin 2) R) + ·)
          (tsum_congr fun j ↦ by rw [hsucc_idx])
      rw [hq_e']; abel
    · rw [ite_eq_right hpos, zero_sub]
      have hor : e 0 = 0 ∨ e 1 = 0 := by
        by_contra hboth; push Not at hboth; apply hpos; intro i; fin_cases i <;> (simp; omega)
      let m : ℤ := (e 0 : ℤ) - (e 1 : ℤ)
      have he_base : hyperbolaDiagIndex m 0 = e := fin2PairEquiv.symm.injective <| by
        ext <;> dsimp [fin2PairEquiv]
        · rw [hyperbolaDiagIndex_zero_apply]; rcases hor with h0 | h1' <;> split_ifs <;> omega
        · rw [hyperbolaDiagIndex_one_apply]; rcases hor with h0 | h1' <;> split_ifs <;> omega
      have hshift_diag (j : ℕ) : shift e j = hyperbolaDiagIndex m (j + 1) := by
        rw [← he_base]; refine fin2PairEquiv.symm.injective ?_
        ext <;> simp only [fin2PairEquiv, Equiv.coe_fn_symm_mk, shift, Finsupp.coe_add,
          Pi.add_apply]
        · rw [hyperbolaDiagIndex_zero_apply, hyperbolaDiagIndex_zero_apply]
          simp only [Finsupp.single_eq_same,
            show (Finsupp.single (1 : Fin 2) (j + 1)) 0 = 0 from
              Finsupp.single_eq_of_ne (by decide), add_zero]; split_ifs <;> omega
        · rw [hyperbolaDiagIndex_one_apply, hyperbolaDiagIndex_one_apply]
          simp only [Finsupp.single_eq_same,
            show (Finsupp.single (0 : Fin 2) (j + 1)) 1 = 0 from
              Finsupp.single_eq_of_ne (by decide), add_zero]; split_ifs <;> omega
      have hdiag_zero : (∑' j : ℕ, coeff (hyperbolaDiagIndex m j) (f : MvPowerSeries (Fin 2) R)) =
          0 :=
        ((hyperbolaFiberEquiv m).tsum_eq
          (fun ab : {w : Fin 2 →₀ ℕ // (w 0 : ℤ) - (w 1 : ℤ) = m} ↦
            coeff ab.1 (f : MvPowerSeries (Fin 2) R))).trans (hf0 m)
      have hdiag_sum : Summable (fun j : ℕ ↦
          coeff (hyperbolaDiagIndex m j) (f : MvPowerSeries (Fin 2) R)) :=
        (hyperbolaFiberEquiv m).summable_iff.mpr (hf_sum.subtype _)
      rw [hdiag_sum.tsum_eq_zero_add, he_base,
        ← (tsum_congr fun j ↦ by rw [hshift_diag] : coeff e q_series = _)] at hdiag_zero
      exact eq_neg_of_add_eq_zero_left hdiag_zero
  · rw [RingHom.mem_ker, map_sub, map_mul, map_one, laurentHyperbolaProj_X_zero,
      laurentHyperbolaProj_X_one, OverconvergentLaurent.varT_mul_varTInv, sub_self]

variable (R) in
/-- **Hyperbola presentation isomorphism**:
`W_2(R) ⧸ (X_0 X_1 - 1) ≃ₐ[R] OverconvergentLaurent R`. -/
noncomputable def washnitzerQuotientHyperbolaAlgEquiv :
    (washnitzerAlgebra (Fin 2) R ⧸
      Ideal.span {washnitzerAlgebra.X (Fin 2) R 0 * washnitzerAlgebra.X (Fin 2) R 1 - 1}) ≃ₐ[R]
      OverconvergentLaurent R :=
  (Ideal.quotientEquivAlgOfEq R ker_laurentHyperbolaProj.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective laurentHyperbolaProj_surjective)

/-- Evaluation of `washnitzerQuotientHyperbolaAlgEquiv R` on a quotient class. -/
@[simp, grind =] theorem washnitzerQuotientHyperbolaAlgEquiv_mk (f : washnitzerAlgebra (Fin 2) R) :
    washnitzerQuotientHyperbolaAlgEquiv R (Ideal.Quotient.mk _ f) = laurentHyperbolaProj f := (rfl)

/-- `(washnitzerQuotientHyperbolaAlgEquiv R).symm` sends `laurentHyperbolaProj f` to the class of
`f`. -/
@[simp, grind =] theorem washnitzerQuotientHyperbolaAlgEquiv_symm_laurentHyperbolaProj
    (f : washnitzerAlgebra (Fin 2) R) :
    (washnitzerQuotientHyperbolaAlgEquiv R).symm (laurentHyperbolaProj f) =
      Ideal.Quotient.mk _ f := by
  rw [← washnitzerQuotientHyperbolaAlgEquiv_mk, AlgEquiv.symm_apply_apply]

/-- `(washnitzerQuotientHyperbolaAlgEquiv R).symm` sends `varT R` to the class of `X 0`. -/
@[simp, grind =] theorem washnitzerQuotientHyperbolaAlgEquiv_symm_varT :
    (washnitzerQuotientHyperbolaAlgEquiv R).symm (OverconvergentLaurent.varT R) =
      Ideal.Quotient.mk _ (washnitzerAlgebra.X (Fin 2) R 0) :=
  (washnitzerQuotientHyperbolaAlgEquiv R).injective (by simp)

/-- `(washnitzerQuotientHyperbolaAlgEquiv R).symm` sends `varTInv R` to the class of `X 1`. -/
@[simp, grind =] theorem washnitzerQuotientHyperbolaAlgEquiv_symm_varTInv :
    (washnitzerQuotientHyperbolaAlgEquiv R).symm (OverconvergentLaurent.varTInv R) =
      Ideal.Quotient.mk _ (washnitzerAlgebra.X (Fin 2) R 1) :=
  (washnitzerQuotientHyperbolaAlgEquiv R).injective (by simp)
end HyperbolaPresentation

/-! ### 2. Dagger, domain, Krull dimension `1`, and completion of `OverconvergentLaurent K` -/

section OverconvergentLaurentDagger
section CompleteField
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Over a complete ultrametric normed field `K`, `OverconvergentLaurent K` is a `K`-dagger
algebra via `laurentHyperbolaProj : W_2(K) ↠ OverconvergentLaurent K`. -/
instance overconvergentLaurent_isDaggerAlgebra :
    IsDaggerAlgebra K (OverconvergentLaurent K) :=
  ⟨2, laurentHyperbolaProj (R := K), laurentHyperbolaProj_surjective⟩

/-- Over a complete ultrametric normed field `K`, `OverconvergentLaurent K` is a domain. -/
instance overconvergentLaurent_isDomain : IsDomain (OverconvergentLaurent K) :=
  NoZeroDivisors.to_isDomain _

/-- Over a complete ultrametric normed field `K`, `OverconvergentLaurent K` is Noetherian. -/
instance overconvergentLaurent_isNoetherianRing : IsNoetherianRing (OverconvergentLaurent K) :=
  IsDaggerAlgebra.isNoetherianRing (K := K)

/-- Over a complete ultrametric normed field `K`, `OverconvergentLaurent K` is a Jacobson ring. -/
instance overconvergentLaurent_isJacobsonRing : IsJacobsonRing (OverconvergentLaurent K) :=
  IsDaggerAlgebra.isJacobsonRing (K := K)

/-- Over a complete ultrametric normed field `K`, `OverconvergentLaurent K` has Krull dimension
`1`. -/
@[simp] theorem ringKrullDim_overconvergentLaurent :
    ringKrullDim (OverconvergentLaurent K) = 1 := by
  let W2 := washnitzerAlgebra (Fin 2) K
  let hgen : W2 := washnitzerAlgebra.X (Fin 2) K 0 * washnitzerAlgebra.X (Fin 2) K 1 - 1
  have hhgen_ne : hgen ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun x : W2 ↦ constantCoeff (x : MvPowerSeries (Fin 2) K)) h0
    simp [hgen] at hc
  have hdimW2 : ringKrullDim W2 = 2 := by rw [washnitzerAlgebra.ringKrullDim_eq_natCard]; simp
  have hle_succ : ringKrullDim (OverconvergentLaurent K) + 1 ≤ 2 := by
    rw [← ringKrullDim_eq_of_ringEquiv (washnitzerQuotientHyperbolaAlgEquiv K).toRingEquiv,
      ← hdimW2]
    exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hhgen_ne)
  have hne0 : OverconvergentLaurent.varT K - 1 ≠ 0 := fun h ↦ by
    have hc := congrArg (fun f : OverconvergentLaurent K ↦ f.coeff 1) h; simp at hc
  let ev1 : OverconvergentLaurent K →+* K :=
    OverconvergentLaurent.unitCircleEval (RingHom.id K) (fun _ ↦ le_rfl) 1 (by simp) (by simp)
  have hnot_unit : ¬ IsUnit (OverconvergentLaurent.varT K - 1) := fun hu ↦
    not_isUnit_zero ((by simp [ev1] : ev1 (OverconvergentLaurent.varT K - 1) = 0) ▸ hu.map ev1)
  have hge1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (OverconvergentLaurent K) := by
    have h0 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hne0)
    have : Nontrivial (OverconvergentLaurent K ⧸ Ideal.span {OverconvergentLaurent.varT K - 1}) :=
      Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top hnot_unit)
    exact ((zero_add (1 : WithBot ℕ∞)).symm.le.trans
      (add_le_add_left ringKrullDim_nonneg_of_nontrivial 1)).trans h0
  refine le_antisymm ?_ hge1
  cases hd : ringKrullDim (OverconvergentLaurent K) with
  | bot => simp [hd] at hge1
  | coe d =>
    cases d with
    | top => rw [hd] at hle_succ; exact absurd hle_succ (by decide)
    | coe n =>
      rw [hd] at hle_succ
      have hn : n + 1 ≤ 2 := WithBot.coe_le_coe.mp hle_succ |> Nat.cast_le.mp
      exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
end CompleteField

section NontriviallyNormedField
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Over a complete nontrivially normed ultrametric field `K`,
`washnitzerQuotientHyperbolaAlgEquiv` is an isometry for the quotient Gauss norm. -/
@[simp, grind =] theorem norm_washnitzerQuotientHyperbolaAlgEquiv
    (q : washnitzerAlgebra (Fin 2) K ⧸
      Ideal.span {washnitzerAlgebra.X (Fin 2) K 0 * washnitzerAlgebra.X (Fin 2) K 1 - 1}) :
    ‖washnitzerQuotientHyperbolaAlgEquiv K q‖ = ‖q‖ := by
  let I := Ideal.span {washnitzerAlgebra.X (Fin 2) K 0 * washnitzerAlgebra.X (Fin 2) K 1 - 1}
  obtain ⟨f, rfl, hfq⟩ := I.exists_mk_eq_and_norm_eq_washnitzerAlgebra q
  refine le_antisymm ?_ ?_
  · rw [washnitzerQuotientHyperbolaAlgEquiv_mk, ← hfq]; exact norm_laurentHyperbolaProj_le f
  · obtain ⟨g, hg_eq, hg_norm⟩ :=
      exists_laurentHyperbolaProj_eq_and_norm_eq (laurentHyperbolaProj f)
    have hmk_eq : Ideal.Quotient.mk I g = Ideal.Quotient.mk I f :=
      (washnitzerQuotientHyperbolaAlgEquiv K).injective <| by
        rw [washnitzerQuotientHyperbolaAlgEquiv_mk, washnitzerQuotientHyperbolaAlgEquiv_mk, hg_eq]
    rw [washnitzerQuotientHyperbolaAlgEquiv_mk, ← hg_norm, ← hmk_eq]
    exact Ideal.Quotient.norm_mk_le I g

/-- Over a complete nontrivially normed ultrametric field `K`,
`(washnitzerQuotientHyperbolaAlgEquiv K).symm` is an isometry for the quotient Gauss norm. -/
@[simp, grind =] theorem norm_washnitzerQuotientHyperbolaAlgEquiv_symm
    (d : OverconvergentLaurent K) :
    ‖(washnitzerQuotientHyperbolaAlgEquiv K).symm d‖ = ‖d‖ := by
  rw [← norm_washnitzerQuotientHyperbolaAlgEquiv, AlgEquiv.apply_symm_apply]

variable (K) in
/-- **Affinoid completion of the overconvergent bilateral Laurent algebra**: canonical `K`-algebra
isomorphism identifying `T_2(K) ⧸ (X_0 X_1 - 1)` with `completion K (OverconvergentLaurent K)`. -/
noncomputable def completionOverconvergentLaurentEquiv :
    (IsRestricted.subring (R := K) (fun _ : Fin 2 ↦ (1 : ℝ)) ⧸
      Ideal.span {(⟨MvPowerSeries.X 0, isRestricted_X _ 0⟩ :
          IsRestricted.subring (R := K) (fun _ : Fin 2 ↦ (1 : ℝ))) *
        ⟨MvPowerSeries.X 1, isRestricted_X _ 1⟩ - 1}) ≃ₐ[K]
      completion K (OverconvergentLaurent K) :=
  (Ideal.quotientEquivAlgOfEq K <| by
    rw [ker_laurentHyperbolaProj, Ideal.map_span, Set.image_singleton, map_sub, map_mul, map_one,
      washnitzerAlgebra.toTate_X, washnitzerAlgebra.toTate_X]).trans
    (completionPresentationEquiv (laurentHyperbolaProj (R := K)) laurentHyperbolaProj_surjective)

/-- Action of `completionOverconvergentLaurentEquiv K` on classes from `W_2(K)`. -/
@[simp, grind =]
theorem completionOverconvergentLaurentEquiv_mk_toTate (f : washnitzerAlgebra (Fin 2) K) :
    completionOverconvergentLaurentEquiv K
      (Ideal.Quotient.mk _ (washnitzerAlgebra.toTate (Fin 2) K f)) =
      toCompletion K (OverconvergentLaurent K) (laurentHyperbolaProj f) := by
  simp [completionOverconvergentLaurentEquiv]

/-- `completionOverconvergentLaurentEquiv K` maps the class of `X 0` to `toCompletion (varT K)`. -/
@[simp, grind =] theorem completionOverconvergentLaurentEquiv_mk_X_zero :
    completionOverconvergentLaurentEquiv K
      (Ideal.Quotient.mk _ ⟨MvPowerSeries.X 0, isRestricted_X _ 0⟩) =
      toCompletion K (OverconvergentLaurent K) (OverconvergentLaurent.varT K) := by
  rw [completionOverconvergentLaurentEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    ← washnitzerAlgebra.toTate_X (σ := Fin 2) (R := K) 0,
    completionPresentationEquiv_mk_toTate, laurentHyperbolaProj_X_zero]

/-- `completionOverconvergentLaurentEquiv K` maps the class of `X 1` to
`toCompletion (varTInv K)`. -/
@[simp, grind =] theorem completionOverconvergentLaurentEquiv_mk_X_one :
    completionOverconvergentLaurentEquiv K
      (Ideal.Quotient.mk _ ⟨MvPowerSeries.X 1, isRestricted_X _ 1⟩) =
      toCompletion K (OverconvergentLaurent K) (OverconvergentLaurent.varTInv K) := by
  rw [completionOverconvergentLaurentEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    ← washnitzerAlgebra.toTate_X (σ := Fin 2) (R := K) 1,
    completionPresentationEquiv_mk_toTate, laurentHyperbolaProj_X_one]

/-- Action of `(completionOverconvergentLaurentEquiv K).symm` on images from `W_2(K)`. -/
@[simp, grind =] theorem completionOverconvergentLaurentEquiv_symm_toCompletion_laurentHyperbolaProj
    (f : washnitzerAlgebra (Fin 2) K) :
    (completionOverconvergentLaurentEquiv K).symm
      (toCompletion K (OverconvergentLaurent K) (laurentHyperbolaProj f)) =
      Ideal.Quotient.mk _ (washnitzerAlgebra.toTate (Fin 2) K f) :=
  (completionOverconvergentLaurentEquiv K).injective (by simp)

/-- `(completionOverconvergentLaurentEquiv K).symm` sends `toCompletion (varT K)` to the class of
`X 0`. -/
@[simp, grind =] theorem completionOverconvergentLaurentEquiv_symm_toCompletion_varT :
    (completionOverconvergentLaurentEquiv K).symm
      (toCompletion K (OverconvergentLaurent K) (OverconvergentLaurent.varT K)) =
      Ideal.Quotient.mk _ ⟨MvPowerSeries.X 0, isRestricted_X _ 0⟩ :=
  (completionOverconvergentLaurentEquiv K).injective (by simp)

/-- `(completionOverconvergentLaurentEquiv K).symm` sends `toCompletion (varTInv K)` to the class of
`X 1`. -/
@[simp, grind =] theorem completionOverconvergentLaurentEquiv_symm_toCompletion_varTInv :
    (completionOverconvergentLaurentEquiv K).symm
      (toCompletion K (OverconvergentLaurent K) (OverconvergentLaurent.varTInv K)) =
      Ideal.Quotient.mk _ ⟨MvPowerSeries.X 1, isRestricted_X _ 1⟩ :=
  (completionOverconvergentLaurentEquiv K).injective (by simp)
end NontriviallyNormedField
end OverconvergentLaurentDagger
end TauCeti.Dagger
