module

public import TauCeti.Analysis.Complex.RiemannSurface.FiberMultiset
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor

import all TauCeti.Analysis.Complex.RiemannSurface.FiberMultiset

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
import TauCeti.Analysis.Polynomial.RootSum
import TauCeti.Data.Multiset.FinsumImage

/-!
# Analytic Fiber-Product Norm Along Finite Holomorphic Maps

Let $\beta : X \to Y$ be a finite holomorphic map between compact connected Riemann surfaces,
where $Y$ admits a finite holomorphic map $j_Y : Y \to \widehat{\mathbb{C}}$. For any meromorphic
function $f \in \mathcal{M}(X)$, this module constructs the analytic fiber-product norm
$$\mathrm{Nm}_\beta(f)(y) = \prod_{x \in \beta^{-1}(y)} f(x)^{e_\beta(x)}$$
as a meromorphic function `normMeromorphic β jY f : MeromorphicFunction Y` and proves:

1. `normMeromorphic_apply_of_forall_ne_infty`: evaluation off the image of the poles of $f$.
2. `order_normMeromorphic`: for every nonzero $f \in \mathcal{M}(X)$ and every $y_0 \in Y$
   (branched or unbranched), $\mathrm{ord}_{y_0}(\mathrm{Nm}_\beta(f)) =
   \sum_{x \in \beta^{-1}(y_0)} \mathrm{ord}_x(f)$.
3. `principalDivisor_normMeromorphic`: the Weil divisor pushforward identity
   $\beta_*(\mathrm{div}(f)) = \mathrm{div}(\mathrm{Nm}_\beta(f))$.

All results are proved under standard Lean axioms.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981, §8.
* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5, AMS, 1995.
-/

public noncomputable section

open Filter Function OnePoint Set TauCeti TauCeti.AlgebraicGeometry
open scoped Manifold Topology

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCurveNorm

variable {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X]
  [ConnectedSpace X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [ConnectedSpace Y] [T2Space Y]

private lemma prod_eq_esymm_card (s : Multiset ℂ) : s.prod = s.esymm s.card := by
  rw [Multiset.esymm, Multiset.powersetCard_self, Multiset.map_singleton, Multiset.sum_singleton]

private lemma prod_map_const_mul (s : Multiset ℂ) (a : ℂ) :
    (s.map (a * ·)).prod = a ^ s.card * s.prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons b t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.prod_cons, ih, pow_succ]
    ring

private lemma prod_map_zpow (s : Multiset ℂ) (k : ℤ) : (s.map (· ^ k)).prod = s.prod ^ k := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih => rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih, mul_zpow]

private lemma zpow_finset_sum {ι : Type*} (s : Finset ι) {a : ℂ} (ha : a ≠ 0)
    (f : ι → ℤ) : a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ha, ih]

omit [ConnectedSpace X] in
private lemma analyticAt_prod_fiberMultiset (β : RiemannSurface.FiniteHolomorphicMap X Y)
    (f : RiemannSurface.MeromorphicFunction X) {y₀ : Y}
    (hy₀ : ∀ x ∈ β ⁻¹' {y₀}, f x ≠ (∞ : OnePoint ℂ)) :
    AnalyticAt ℂ ((fun y ↦ ((RiemannSurface.fiberMultiset β y).map f.finitePart).prod) ∘
      (chartAt ℂ y₀).symm) (chartAt ℂ y₀ y₀) := by
  have heq : (fun y ↦ ((RiemannSurface.fiberMultiset β y).map f.finitePart).prod) =
      fun y ↦ ((RiemannSurface.fiberMultiset β y).map f.finitePart).esymm
        (RiemannSurface.degree β) := by
    funext y; rw [prod_eq_esymm_card, Multiset.card_map, β.card_fiberMultiset y]
  rw [heq]
  exact RiemannSurface.analyticAt_esymm_map_fiberMultiset β.holomorphic β.not_eventuallyConst
    (IsManifold.chart_mem_maximalAtlas y₀) (mem_chart_source ℂ y₀) (fun x hx ↦ by
      filter_upwards [f.continuous.continuousAt.eventually (isOpen_ne.mem_nhds (hy₀ x hx))]
        with x' hx' using RiemannSurface.MeromorphicFunction.mdifferentiableAt_finitePart hx') _

omit [T2Space Y] in
private lemma exists_ne_zero_apply_eq_zero_of_map
    (jY : RiemannSurface.FiniteHolomorphicMap Y (OnePoint ℂ)) (y₀ : Y) :
    ∃ u : RiemannSurface.MeromorphicFunction Y, u ≠ 0 ∧ u y₀ = ((0 : ℂ) : OnePoint ℂ) := by
  obtain ⟨u₀, hu₀, hu₀0⟩ :=
    RiemannSurface.MeromorphicFunction.exists_ne_zero_apply_eq_zero (jY y₀)
  refine ⟨RiemannSurface.MeromorphicFunction.comap jY jY.holomorphic jY.nonconstant u₀,
    fun h ↦ hu₀ (RiemannSurface.MeromorphicFunction.comapₐ_injective jY jY.holomorphic
      jY.nonconstant (by simpa [RiemannSurface.MeromorphicFunction.comapₐ_apply] using h)),
    by rw [RiemannSurface.MeromorphicFunction.comap_apply, hu₀0]⟩

omit [CompactSpace X] [T2Space X] [T2Space Y] in
private lemma exists_mul_comap_pow_ne_infty_map
    (β : RiemannSurface.FiniteHolomorphicMap X Y) (f : RiemannSurface.MeromorphicFunction X)
    {u : RiemannSurface.MeromorphicFunction Y} {y₀ : Y} (hu₀ : u y₀ = ((0 : ℂ) : OnePoint ℂ)) :
    ∃ N : ℕ, ∀ x ∈ β ⁻¹' {y₀},
      (f * RiemannSurface.MeromorphicFunction.comap β β.holomorphic β.nonconstant (u ^ N)) x ≠
        (∞ : OnePoint ℂ) := by
  have hev (x : X) (hx : x ∈ β ⁻¹' {y₀}) : ∀ᶠ N in atTop,
      (f * RiemannSurface.MeromorphicFunction.comap β β.holomorphic β.nonconstant (u ^ N)) x ≠
        (∞ : OnePoint ℂ) := by
    have hpos : 0 < RiemannSurface.MeromorphicFunction.order x
        (RiemannSurface.MeromorphicFunction.comap β β.holomorphic β.nonconstant u) := by
      rw [RiemannSurface.MeromorphicFunction.order_pos_iff,
        RiemannSurface.MeromorphicFunction.comap_apply, Set.mem_singleton_iff.mp hx, hu₀]
    refine Eventually.mono ?_ fun N (hN : 0 ≤ RiemannSurface.MeromorphicFunction.order x f +
        N • RiemannSurface.MeromorphicFunction.order x
          (RiemannSurface.MeromorphicFunction.comap β β.holomorphic β.nonconstant u)) ↦ by
      rwa [← RiemannSurface.MeromorphicFunction.order_nonneg_iff,
        (RiemannSurface.MeromorphicFunction.order x).map_mul,
        RiemannSurface.MeromorphicFunction.comap_pow,
        (RiemannSurface.MeromorphicFunction.order x).map_pow]
    revert hpos
    induction RiemannSurface.MeromorphicFunction.order x f using WithTop.recTopCoe with
    | top => exact fun _ ↦ .of_forall fun _ ↦ by simp
    | coe a =>
      induction RiemannSurface.MeromorphicFunction.order x
          (RiemannSurface.MeromorphicFunction.comap β β.holomorphic β.nonconstant u)
          using WithTop.recTopCoe with
      | top =>
        refine fun _ ↦ (eventually_ge_atTop 1).mono fun N hN ↦ ?_
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [succ_nsmul, WithTop.add_top, WithTop.add_top]; exact le_top
      | coe b =>
        refine fun hpos ↦ (eventually_ge_atTop a.natAbs).mono fun N hN ↦ ?_
        have hb : (1 : ℤ) ≤ b := by have := WithTop.coe_pos.1 hpos; omega
        rw [← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_nonneg, nsmul_eq_mul]
        have hN' : (a.natAbs : ℤ) ≤ N := by exact_mod_cast hN
        nlinarith [mul_le_mul_of_nonneg_left hb (show (0 : ℤ) ≤ N by positivity),
          show -(a.natAbs : ℤ) ≤ a by omega]
  exact ((β.finite_fiber y₀).eventually_all.2 hev).exists

private lemma meromorphicAt_prod_fiberMultiset
    (β : RiemannSurface.FiniteHolomorphicMap X Y)
    (jY : RiemannSurface.FiniteHolomorphicMap Y (OnePoint ℂ))
    (f : RiemannSurface.MeromorphicFunction X) (y₀ : Y) :
    RiemannSurface.MeromorphicAt
      (fun y ↦ ((RiemannSurface.fiberMultiset β y).map f.finitePart).prod) y₀ := by
  obtain ⟨u, hu, hu₀⟩ := exists_ne_zero_apply_eq_zero_of_map jY y₀
  obtain ⟨N, hN⟩ := exists_mul_comap_pow_ne_infty_map β f hu₀
  set d := RiemannSurface.degree β
  set g := f * RiemannSurface.MeromorphicFunction.comap β β.holomorphic β.nonconstant (u ^ N)
  have hg : RiemannSurface.MeromorphicAt
      (fun y ↦ ((RiemannSurface.fiberMultiset β y).map g.finitePart).prod) y₀ := by
    rw [RiemannSurface.meromorphicAt_def]
    exact (analyticAt_prod_fiberMultiset β g hN).meromorphicAt
  have hpoles : (β '' {x | f x = (∞ : OnePoint ℂ)}).Finite := f.finite_setOf_eq_infty.image β
  refine (hg.mul ((u.meromorphicAt_finitePart y₀).pow (N * d)).inv).congr ?_
  filter_upwards [u.eventually_ne_infty y₀,
    RiemannSurface.MeromorphicFunction.eventually_finitePart_ne_zero hu y₀,
    mem_codiscrete_iff_forall_mem_nhdsNE.1 hpoles.compl_mem_codiscrete y₀] with y hyu hyu₀ hyf
  have hfib : (RiemannSurface.fiberMultiset β y).map g.finitePart =
      ((RiemannSurface.fiberMultiset β y).map f.finitePart).map (u.finitePart y ^ N * ·) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun x hx ↦ ?_
    have hβx : β x = y := ((RiemannSurface.mem_fiberMultiset (β.finite_fiber y)).1 hx).1
    have hfx : f x ≠ (∞ : OnePoint ℂ) := fun h ↦ hyf ⟨x, h, hβx⟩
    refine RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe ?_
    rw [RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe
        (RiemannSurface.MeromorphicFunction.coe_finitePart hfx).symm
        (by rw [RiemannSurface.MeromorphicFunction.comap_apply, hβx,
          RiemannSurface.MeromorphicFunction.pow_apply hyu]),
      Function.comp_apply, mul_comm]
  simp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply]
  rw [hfib, prod_map_const_mul, Multiset.card_map, β.card_fiberMultiset y, ← pow_mul,
    mul_comm (u.finitePart y ^ (N * d)), mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hyu₀), mul_one]

/-- The analytic norm $\mathrm{Nm}_\beta(f) \in \mathcal{M}(Y)$ of a meromorphic function
$f \in \mathcal{M}(X)$ along a finite holomorphic map $\beta : X \to Y$ of compact connected
Riemann surfaces, defined by the fiberwise product with local multiplicities. -/
def normMeromorphic (β : RiemannSurface.FiniteHolomorphicMap X Y)
    (jY : RiemannSurface.FiniteHolomorphicMap Y (OnePoint ℂ))
    (f : RiemannSurface.MeromorphicFunction X) : RiemannSurface.MeromorphicFunction Y :=
  RiemannSurface.MeromorphicFunction.ofMeromorphic (meromorphicAt_prod_fiberMultiset β jY f)

theorem normMeromorphic_apply_of_forall_ne_infty
    (β : RiemannSurface.FiniteHolomorphicMap X Y)
    (jY : RiemannSurface.FiniteHolomorphicMap Y (OnePoint ℂ))
    (f : RiemannSurface.MeromorphicFunction X) {y : Y}
    (hy : ∀ x ∈ β ⁻¹' {y}, f x ≠ (∞ : OnePoint ℂ)) :
    normMeromorphic β jY f y =
      (((RiemannSurface.fiberMultiset β y).map f.finitePart).prod : OnePoint ℂ) := by
  have hcont : ContinuousAt
      (fun y' ↦ ((RiemannSurface.fiberMultiset β y').map f.finitePart).prod) y := by
    refine ((analyticAt_prod_fiberMultiset β f hy).continuousAt.comp
      ((chartAt ℂ y).continuousAt (mem_chart_source ℂ y))).congr ?_
    filter_upwards [(chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y)] with y' hy'
    simp only [Function.comp_apply, (chartAt ℂ y).left_inv hy']
  exact RiemannSurface.MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _ hcont

private lemma prod_nthRoots (m : ℕ) (hm : 0 < m) (s : ℂ) :
    (Polynomial.nthRoots m s).prod = (-1 : ℂ) ^ (m + 1) * s := by
  have hcard : (Polynomial.nthRoots m s).card = m := by
    rw [Polynomial.nthRoots, Polynomial.splits_iff_card_roots.mp
      (IsAlgClosed.splits (Polynomial.X ^ m - Polynomial.C s)),
      Polynomial.natDegree_X_pow_sub_C]
  have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (Polynomial.monic_X_pow_sub_C s hm.ne') (by rw [Polynomial.natDegree_X_pow_sub_C]; exact hcard)
  have hev := congrArg (Polynomial.eval (0 : ℂ)) hfac
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hm.ne',
    Polynomial.eval_C, zero_sub, Polynomial.eval_multiset_prod, Multiset.map_map,
    Function.comp_def] at hev
  have hneg : ((Polynomial.nthRoots m s).map fun x : ℂ ↦ -x).prod =
      (-1 : ℂ) ^ m * (Polynomial.nthRoots m s).prod := by
    rw [show ((Polynomial.nthRoots m s).map fun x : ℂ ↦ -x) =
        (Polynomial.nthRoots m s).map ((-1 : ℂ) * ·) from
      Multiset.map_congr rfl fun _ _ ↦ by ring, prod_map_const_mul, hcard]
  change ((Polynomial.nthRoots m s).map fun x : ℂ ↦ -x).prod = -s at hev
  rw [hneg] at hev
  have h1 := congrArg ((-1 : ℂ) ^ m * ·) hev
  rw [← mul_assoc, ← pow_add, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow,
    one_mul] at h1
  rw [h1, pow_succ]; ring

/-- **Order formula for the analytic norm.** For every nonzero meromorphic function $f$ on $X$
and every point $y_0 \in Y$, the vanishing order of $\mathrm{Nm}_\beta(f)$ at $y_0$ equals the
sum of the vanishing orders of $f$ over the fiber $\beta^{-1}(y_0)$. -/
theorem order_normMeromorphic (β : RiemannSurface.FiniteHolomorphicMap X Y)
    (jY : RiemannSurface.FiniteHolomorphicMap Y (OnePoint ℂ))
    {f : RiemannSurface.MeromorphicFunction X} (hf : f ≠ 0) (y₀ : Y) :
    RiemannSurface.MeromorphicFunction.order y₀ (normMeromorphic β jY f) =
      ∑ x ∈ (β.finite_fiber y₀).toFinset, RiemannSurface.MeromorphicFunction.order x f := by
  classical
  let e' := chartAt ℂ y₀
  let c := e' y₀
  let S := (β.finite_fiber y₀).toFinset
  have hord_eq : RiemannSurface.MeromorphicFunction.order y₀ (normMeromorphic β jY f) =
      _root_.meromorphicOrderAt
        ((fun y ↦ ((RiemannSurface.fiberMultiset β y).map f.finitePart).prod) ∘ e'.symm) c := by
    unfold normMeromorphic
    rw [RiemannSurface.MeromorphicFunction.order_apply,
      RiemannSurface.meromorphicOrderAt_congr
        (RiemannSurface.MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq _ y₀),
      RiemannSurface.meromorphicOrderAt_def]
  obtain ⟨e, he, hfib_ev⟩ := RiemannSurface.exists_charts_eventually_fiberMultiset_eq
    β.holomorphic β.not_eventuallyConst (IsManifold.chart_mem_maximalAtlas y₀)
    (mem_chart_source ℂ y₀)
  have hord_x : ∀ x ∈ S, ∃ (k : ℤ) (g : ℂ → ℂ),
      RiemannSurface.MeromorphicFunction.order x f = (k : WithTop ℤ) ∧
      AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      f.finitePart ∘ (e x).symm =ᶠ[𝓝[≠] 0] fun w ↦ w ^ k * g w := by
    intro x hx
    obtain ⟨hex, hxe, hx0⟩ := he x ((β.finite_fiber y₀).mem_toFinset.1 hx)
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp
      (((RiemannSurface.MeromorphicFunction.order x).ne_top_iff).mpr hf)
    have hmo : _root_.meromorphicOrderAt (f.finitePart ∘ (e x).symm) 0 = (k : WithTop ℤ) := by
      rw [← hx0, ← RiemannSurface.meromorphicOrderAt_eq_of_mem_maximalAtlas hex hxe,
        ← RiemannSurface.MeromorphicFunction.order_apply, hk]
    have hma : _root_.MeromorphicAt (f.finitePart ∘ (e x).symm) 0 := by
      rw [← hx0, ← RiemannSurface.meromorphicAt_iff_of_mem_maximalAtlas hex hxe]
      exact f.meromorphicAt_finitePart x
    obtain ⟨g, hg_an, hg0, hgev⟩ := (meromorphicOrderAt_eq_int_iff hma).mp hmo
    exact ⟨k, g, hk.symm, hg_an, hg0,
      hgev.mono fun w hw ↦ by simpa only [sub_zero, smul_eq_mul] using hw⟩
  choose k g hk hg_an hg0 hgev using hord_x
  have hterm_ev (x : X) (hx : x ∈ S) : ∀ᶠ z in 𝓝[≠] c,
      ((Polynomial.nthRoots (RiemannSurface.localMultiplicity β x) (z - c)).map
        (f.finitePart ∘ (e x).symm)).prod =
      (z - c) ^ (k x hx) * (((-1 : ℂ) ^ (RiemannSurface.localMultiplicity β x + 1)) ^ (k x hx) *
        ((Polynomial.nthRoots (RiemannSurface.localMultiplicity β x) (z - c)).map
          (g x hx)).prod) := by
    set m := RiemannSurface.localMultiplicity β x
    have hm : 0 < m := RiemannSurface.localMultiplicity_pos β x
    obtain ⟨δ, hδ, hδ_eq⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hgev x hx))
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds c (pow_pos hδ m)),
      self_mem_nhdsWithin] with z hzb hzne
    have hs0 : z - c ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hzne)
    have hmap : (Polynomial.nthRoots m (z - c)).map (f.finitePart ∘ (e x).symm) =
        (Polynomial.nthRoots m (z - c)).map (fun w ↦ w ^ (k x hx) * g x hx w) := by
      refine Multiset.map_congr rfl fun w hw ↦ ?_
      have hwm : w ^ m = z - c := (Polynomial.mem_nthRoots hm).1 hw
      have hw0 : w ≠ 0 := fun h0 ↦ hs0 (by rw [← hwm, h0, zero_pow hm.ne'])
      have hwb : dist w 0 < δ := by
        rw [dist_zero_right]
        refine lt_of_pow_lt_pow_left₀ m hδ.le ?_
        rw [← norm_pow, hwm]; simpa [dist_eq_norm] using Metric.mem_ball.mp hzb
      exact hδ_eq hwb hw0
    rw [hmap, Multiset.prod_map_mul, prod_map_zpow, prod_nthRoots m hm (z - c), mul_zpow]; ring
  let H : ℂ → ℂ := fun z ↦ ∏ x ∈ S.attach,
    (((-1 : ℂ) ^ (RiemannSurface.localMultiplicity β x.1 + 1)) ^ (k x.1 x.2) *
      ((Polynomial.nthRoots (RiemannSurface.localMultiplicity β x.1) (z - c)).map
        (g x.1 x.2)).prod)
  have hH_an : AnalyticAt ℂ H c := by
    refine Finset.analyticAt_fun_prod _ fun x _ ↦ analyticAt_const.mul ?_
    set m := RiemannSurface.localMultiplicity β x.1
    have hprod_esymm : (fun s : ℂ ↦ ((Polynomial.nthRoots m s).map (g x.1 x.2)).prod) =
        fun s : ℂ ↦ ((Polynomial.nthRoots m s).map (g x.1 x.2)).esymm m := by
      funext s
      rw [prod_eq_esymm_card, Multiset.card_map, Polynomial.nthRoots,
        Polynomial.splits_iff_card_roots.mp
          (IsAlgClosed.splits (Polynomial.X ^ m - Polynomial.C s)),
        Polynomial.natDegree_X_pow_sub_C]
    have han0 : AnalyticAt ℂ (fun s ↦ ((Polynomial.nthRoots m s).map (g x.1 x.2)).prod) 0 := by
      rw [hprod_esymm]
      refine TauCeti.analyticAt_esymm_of_forall_analyticAt_sum_map_pow m fun j _ _ ↦ ?_
      simpa only [Multiset.map_map, Function.comp_def] using
        TauCeti.analyticAt_sum_map_nthRoots ((hg_an x.1 x.2).fun_pow j) m
    exact han0.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self c)
  have hH_ne : H c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ mul_ne_zero
    (zpow_ne_zero _ (pow_ne_zero _ (by norm_num)))
    (by simp only [sub_self, Polynomial.nthRoots_zero_right, Multiset.map_replicate,
      Multiset.prod_replicate]; exact pow_ne_zero _ (hg0 x.1 x.2))
  have hprod_sum (T : Finset X) (F : X → Multiset X) :
      ((∑ x ∈ T, F x).map f.finitePart).prod = ∏ x ∈ T, ((F x).map f.finitePart).prod := by
    induction T using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, ih, Finset.prod_insert ha]
  have hprod_ev :
      ((fun y ↦ ((RiemannSurface.fiberMultiset β y).map f.finitePart).prod) ∘ e'.symm) =ᶠ[𝓝[≠] c]
        fun z ↦ (z - c) ^ (∑ x ∈ S.attach, k x.1 x.2) * H z := by
    filter_upwards [nhdsWithin_le_nhds hfib_ev,
      (S.attach.finite_toSet.eventually_all.mpr fun x _ ↦ hterm_ev x.1 x.2),
      self_mem_nhdsWithin] with z hfz htz hzne
    have hs0 : z - c ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hzne)
    change ((RiemannSurface.fiberMultiset β (e'.symm z)).map f.finitePart).prod = _
    rw [hfz, finsum_mem_eq_finite_toFinset_sum _ (β.finite_fiber y₀), hprod_sum]
    simp_rw [Multiset.map_map]
    rw [← Finset.prod_attach S]
    trans ∏ x ∈ S.attach, ((z - c) ^ (k x.1 x.2) *
        (((-1 : ℂ) ^ (RiemannSurface.localMultiplicity β x.1 + 1)) ^ (k x.1 x.2) *
          ((Polynomial.nthRoots (RiemannSurface.localMultiplicity β x.1) (z - c)).map
            (g x.1 x.2)).prod))
    · exact Finset.prod_congr rfl fun x hx ↦ htz x hx
    · rw [Finset.prod_mul_distrib, ← zpow_finset_sum _ hs0]
  have hma_prod : _root_.MeromorphicAt
      ((fun y ↦ ((RiemannSurface.fiberMultiset β y).map f.finitePart).prod) ∘ e'.symm) c := by
    have h := meromorphicAt_prod_fiberMultiset β jY f y₀
    rwa [RiemannSurface.meromorphicAt_def] at h
  have hord_sum := (meromorphicOrderAt_eq_int_iff hma_prod).mpr
    ⟨H, hH_an, hH_ne, hprod_ev.mono fun z hz ↦ by simpa only [smul_eq_mul] using hz⟩
  rw [hord_eq, hord_sum, WithTop.coe_sum, ← Finset.sum_attach S]
  exact Finset.sum_congr rfl fun x _ ↦ (hk x.1 x.2).symm

theorem normMeromorphic_ne_zero (β : RiemannSurface.FiniteHolomorphicMap X Y)
    (jY : RiemannSurface.FiniteHolomorphicMap Y (OnePoint ℂ))
    {f : RiemannSurface.MeromorphicFunction X} (hf : f ≠ 0) :
    normMeromorphic β jY f ≠ 0 := by
  intro h0
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  have hord := order_normMeromorphic β jY hf y₀
  rw [h0, (RiemannSurface.MeromorphicFunction.order y₀).map_zero] at hord
  exact (WithTop.sum_ne_top.mpr fun x _ ↦
    ((RiemannSurface.MeromorphicFunction.order x).ne_top_iff).mpr hf) hord.symm

/-- **Pushforward of principal divisors equals the divisor of the analytic norm.** -/
theorem principalDivisor_normMeromorphic [CompactSpace Y]
    (β : RiemannSurface.FiniteHolomorphicMap X Y)
    (jY : RiemannSurface.FiniteHolomorphicMap Y (OnePoint ℂ))
    (u : (RiemannSurface.MeromorphicFunction X)ˣ) :
    WeilDivisor.pushforward β
        ((RiemannSurface.MeromorphicFunction.orderSystem X).principalDivisor (Additive.ofMul u)) =
      (RiemannSurface.MeromorphicFunction.orderSystem Y).principalDivisor
        (Additive.ofMul (Units.mk0 (normMeromorphic β jY u.1)
          (normMeromorphic_ne_zero β jY u.ne_zero))) := by
  classical
  refine WeilDivisor.ext fun y ↦ WithTop.coe_injective ?_
  rw [RiemannSurface.MeromorphicFunction.coe_coeff_principalDivisor_orderSystem, toMul_ofMul,
    Units.val_mk0, order_normMeromorphic β jY u.ne_zero y, WeilDivisor.coeff_pushforward,
    WithTop.coe_sum]
  let D := (RiemannSurface.MeromorphicFunction.orderSystem X).principalDivisor (Additive.ofMul u)
  have hsub : D.support.filter (fun x ↦ β x = y) ⊆ (β.finite_fiber y).toFinset := fun x hx ↦
    (β.finite_fiber y).mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  rw [← Finset.sum_subset hsub fun x _ hx ↦ by
    have h0 : D.coeff x = 0 := by
      by_contra hne
      exact hx (Finset.mem_filter.mpr ⟨WeilDivisor.mem_support_iff.mpr hne,
        (β.finite_fiber y).mem_toFinset.mp ‹_›⟩)
    have hord := RiemannSurface.MeromorphicFunction.coe_coeff_principalDivisor_orderSystem u x
    change (D.coeff x : WithTop ℤ) = RiemannSurface.MeromorphicFunction.order x u.1 at hord
    rw [← hord, h0, WithTop.coe_zero]]
  exact Finset.sum_congr rfl fun x _ ↦
    RiemannSurface.MeromorphicFunction.coe_coeff_principalDivisor_orderSystem u x

end PaperLib.GaloisRepresentation.ModularNewform.ModularCurveNorm
