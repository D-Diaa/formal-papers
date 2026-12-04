module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FormalTwistedSections
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Special-Fiber Twisted Finiteness and Surjectivity

Using the finite projection `k[T] → B_j` (`T ↦ X 0`) on both affine charts of a projective curve
covered by `U₀ ∪ U₁`, this module proves the special-fiber algebraic engine of Pillar 3:

- `homogenizeAt`: degree-`D` homogenization inserting variable `i`;
- `exists_pow_kill_ker_chartLocHom`: a fixed power of `X 0` kills `ker (chartLocHom I)`;
- `exists_cechDiff_surjective`: `twoChartCechDiff hglue m` is surjective for all `m ≫ 0`;
- `finiteDimensional_twoChartTwistedH0`: `TwoChartTwistedH0 hglue m` is finite-dimensional over `k`;
- `exists_twoChartEval_surjective`: both `twoChartCechDiff hglue m` and `twoChartEval hglue m` are
  surjective for all `m ≫ 0`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace TauCeti.AlgebraicGeometry.BrillNoetherModuli

open PaperLib.AlgebraicGeometry.Moduli

universe u

section SpecialFiberTwisted

/-- Homogenize `p : MvPolynomial (Fin r) A` to degree `D` by inserting powers of variable `i`. -/
def homogenizeAt {A : Type u} [CommRing A] {r : ℕ} (i : Fin (r + 1)) (D : ℕ)
    (p : MvPolynomial (Fin r) A) : MvPolynomial (Fin (r + 1)) A :=
  ∑ s ∈ p.support,
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm (Fin.insertNth i (D - s.degree) s))
      (p.coeff s)

/-- `homogenizeAt i D p` is homogeneous of degree `D` whenever `p.totalDegree ≤ D`. -/
lemma homogenizeAt_isHomogeneous {A : Type u} [CommRing A] {r : ℕ} (i : Fin (r + 1)) {D : ℕ}
    {p : MvPolynomial (Fin r) A} (hp : p.totalDegree ≤ D) :
    (homogenizeAt i D p).IsHomogeneous D := by
  classical
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  apply MvPolynomial.isHomogeneous_monomial
  have hle : s.degree ≤ D := (MvPolynomial.le_totalDegree hs).trans hp
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => Finsupp.notMem_support_iff.mp hx)]
  have hfun : ∀ (f : Fin (r + 1) → ℕ) (a : Fin (r + 1)),
      (Finsupp.equivFunOnFinite.symm f) a = f a := fun _ _ => rfl
  simp only [hfun, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]
  have hsdeg : ∑ j : Fin r, s j = s.degree := by
    rw [Finsupp.degree_apply]
    exact (Finset.sum_subset (Finset.subset_univ s.support)
      (fun x _ hx => Finsupp.notMem_support_iff.mp hx)).symm
  omega

/-- Dehomogenizing `homogenizeAt i D p` at coordinate `i` recovers `p`. -/
@[simp]
lemma dehomogenize_homogenizeAt {A : Type u} [CommRing A] {r : ℕ} (i : Fin (r + 1)) (D : ℕ)
    (p : MvPolynomial (Fin r) A) :
    TauCeti.dehomogenize i (homogenizeAt i D p) = p := by
  rw [homogenizeAt, map_sum]
  calc ∑ s ∈ p.support,
        TauCeti.dehomogenize i
          (MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (Fin.insertNth i (D - s.degree) s)) (p.coeff s))
      = ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [TauCeti.dehomogenize_monomial]
          congr 2
          apply Finsupp.ext
          intro j
          change Fin.insertNth (α := fun _ => ℕ) i (D - s.degree) s (i.succAbove j) = s j
          exact Fin.insertNth_apply_succAbove (α := fun _ => ℕ) i (D - s.degree) s j
    _ = p := p.as_sum.symm

/-- A finitely generated `k[T]`-module annihilated by a nonzero polynomial `p ∈ k[T]` is
finite-dimensional over `k`. -/
lemma finiteDimensional_of_module_finite_poly_annihilated
    {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module k M]
    [Module (Polynomial k) M] [IsScalarTower k (Polynomial k) M]
    [Module.Finite (Polynomial k) M]
    {p : Polynomial k} (hp : p ≠ 0) (hann : ∀ m : M, p • m = 0) :
    Module.Finite k M := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Polynomial k) (M := M)
  by_cases hdeg : p.natDegree = 0
  · have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hc0 : p.coeff 0 ≠ 0 := by
      intro h0
      apply hp
      rw [hpC, h0, map_zero]
    have hsub : Subsingleton M := ⟨fun x y => by
      have hzero : ∀ m : M, m = 0 := fun m => by
        have hm := hann m
        rw [hpC, show Polynomial.C (p.coeff 0) = algebraMap k (Polynomial k) (p.coeff 0) from rfl,
          algebraMap_smul] at hm
        have h1 := congrArg ((p.coeff 0)⁻¹ • ·) hm
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_zero] at h1
        exact h1
      rw [hzero x, hzero y]⟩
    infer_instance
  · let S : Finset M :=
      s.biUnion fun m =>
        (Finset.range p.natDegree).image fun d => (Polynomial.X ^ d : Polynomial k) • m
    have hq : ∀ m ∈ s, ∀ q : Polynomial k, q • m ∈ Submodule.span k (S : Set M) := by
      intro m hm q
      have hdiv : q = (q / p) * p + q % p := by
        rw [mul_comm]; exact (EuclideanDomain.div_add_mod q p).symm
      have hrem : q • m = (q % p) • m := by
        conv_lhs => rw [hdiv]
        rw [add_smul, mul_smul, hann m, smul_zero, zero_add]
      rw [hrem]
      set r := q % p
      by_cases hr0 : r = 0
      · rw [hr0, zero_smul]; exact Submodule.zero_mem _
      · have hrlt : r.natDegree < p.natDegree := Polynomial.natDegree_mod_lt q hdeg
        rw [Polynomial.as_sum_range_C_mul_X_pow' r hrlt, Finset.sum_smul]
        refine Submodule.sum_mem _ fun d hd => ?_
        rw [show Polynomial.C (r.coeff d) * Polynomial.X ^ d =
            r.coeff d • (Polynomial.X ^ d : Polynomial k) by
            rw [Algebra.smul_def]; rfl,
          smul_assoc]
        refine Submodule.smul_mem _ (r.coeff d) (Submodule.subset_span ?_)
        rw [Finset.mem_coe, Finset.mem_biUnion]
        exact ⟨m, hm, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
    refine Module.Finite.of_fg_top ⟨S, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span (Polynomial k) (s : Set M) := by rw [hs]; trivial
    obtain ⟨f, _, rfl⟩ := Submodule.mem_span_finset.mp hx
    exact Submodule.sum_mem _ fun m hm => hq m hm (f m)

/-- For any ideal `I ◁ k[y₀, …, y_{r-1}]`, some power `(X 0)^N` kills `ker (chartLocHom I)`. -/
lemma exists_pow_kill_ker_chartLocHom {k : Type u} [Field k] {r : ℕ} [NeZero r]
    (I : Ideal (MvPolynomial (Fin r) k)) :
    ∃ N : ℕ, ∀ x : ChartQuot I, chartLocHom I x = 0 →
      Ideal.Quotient.mk I (MvPolynomial.X 0) ^ N * x = 0 := by
  classical
  let K : Ideal (ChartQuot I) := RingHom.ker (chartLocHom I)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian K
  let _ : Algebra (ChartQuot I) (ChartOverlapQuot I) := (chartLocHom I).toRingHom.toAlgebra
  have _ := isLocalization_away_chartOverlapQuot I
  let y : ChartQuot I := Ideal.Quotient.mk I (MvPolynomial.X 0)
  have hex : ∀ a : ChartQuot I, a ∈ s → ∃ e : ℕ, y ^ e * a = 0 := by
    intro a ha
    have haK : a ∈ K := hs ▸ Ideal.subset_span ha
    have h0 : chartLocHom I a = 0 := haK
    obtain ⟨⟨_, e, rfl⟩, he⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers y)
      (ChartOverlapQuot I) a).mp h0
    exact ⟨e, he⟩
  choose e he using hex
  refine ⟨s.attach.sup fun a => e a.1 a.2, ?_⟩
  intro x hx
  have hxK : x ∈ Submodule.span (ChartQuot I) (s : Set (ChartQuot I)) := hs.symm ▸ hx
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv => by rw [mul_add, hu, hv, add_zero])
    (fun c u _ hu => by
      change y ^ _ * (c * u) = 0
      rw [mul_left_comm, hu, mul_zero]) hxK
  intro a ha
  have hle : e a ha ≤ s.attach.sup fun b => e b.1 b.2 :=
    Finset.le_sup (f := fun b : {b // b ∈ s} => e b.1 b.2) (Finset.mem_attach s ⟨a, ha⟩)
  have hpow : y ^ (s.attach.sup fun b => e b.1 b.2) =
      y ^ ((s.attach.sup fun b => e b.1 b.2) - e a ha) * y ^ (e a ha) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, mul_assoc, he a ha, mul_zero]

/-- Every element of `ChartOverlapQuot I` is cleared into the image of `chartLocHom I` by a power
of `chartLocHom I (mk I (X 0))`. -/
lemma exists_pow_mul_eq_chartLocHom {k : Type u} [Field k] {r : ℕ} [NeZero r]
    (I : Ideal (MvPolynomial (Fin r) k)) (z : ChartOverlapQuot I) :
    ∃ (d : ℕ) (x : ChartQuot I),
      chartLocHom I (Ideal.Quotient.mk I (MvPolynomial.X 0)) ^ d * z = chartLocHom I x := by
  let _ : Algebra (ChartQuot I) (ChartOverlapQuot I) := (chartLocHom I).toRingHom.toAlgebra
  have _ := isLocalization_away_chartOverlapQuot I
  obtain ⟨⟨x, ⟨_, d, rfl⟩⟩, hxd⟩ :=
    IsLocalization.surj (Submonoid.powers (Ideal.Quotient.mk I (MvPolynomial.X (0 : Fin r)))) z
  refine ⟨d, x, ?_⟩
  change z * chartLocHom I (Ideal.Quotient.mk I (MvPolynomial.X 0) ^ d) = chartLocHom I x at hxd
  rw [← hxd, map_pow, mul_comm]

/-- The `k[T]`-torsion submodule of any finitely generated `k[T]`-module is finite-dimensional over
`k`. -/
private lemma finiteDimensional_torsion_poly {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    [Module k M] [Module (Polynomial k) M] [IsScalarTower k (Polynomial k) M]
    [Module.Finite (Polynomial k) M] :
    Module.Finite k (Submodule.torsion (Polynomial k) M) := by
  classical
  let T := Submodule.torsion (Polynomial k) M
  have _ : Module.Finite (Polynomial k) T := inferInstance
  obtain ⟨st, hst⟩ := Module.Finite.fg_top (R := Polynomial k) (M := T)
  have ht_ann : ∀ x : T, ∃ p : Polynomial k, p ≠ 0 ∧ p • x = 0 := fun ⟨x, hx⟩ => by
    obtain ⟨⟨p, hp⟩, hpx⟩ := (Submodule.mem_torsion_iff x).mp hx
    exact ⟨p, mem_nonZeroDivisors_iff_ne_zero.mp hp, Subtype.ext hpx⟩
  choose pt hpt_ne hpt_ann using ht_ann
  let p_all : Polynomial k := ∏ x ∈ st, pt x
  have hp_all_ne : p_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hpt_ne x
  have hp_all_ann : ∀ x : T, p_all • x = 0 := fun x => by
    have hx : x ∈ Submodule.span (Polynomial k) (st : Set T) := by rw [hst]; trivial
    obtain ⟨f, _, rfl⟩ := Submodule.mem_span_finset.mp hx
    rw [Finset.smul_sum]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [smul_comm]
    obtain ⟨q, hq⟩ : pt y ∣ p_all := Finset.dvd_prod_of_mem pt hy
    rw [hq, mul_comm, mul_smul, hpt_ann y, smul_zero, smul_zero]
  exact finiteDimensional_of_module_finite_poly_annihilated hp_all_ne hp_all_ann

/-- The kernel of `chartLocHom I` is finite-dimensional over `k` whenever `ChartQuot I` is finite
over `k[T]`. -/
private lemma finiteDimensional_ker_chartLocHom {k : Type u} [Field k] {r : ℕ} [NeZero r]
    (I : Ideal (MvPolynomial (Fin r) k))
    (hfin :
      ((Polynomial.aeval (R := k) (Ideal.Quotient.mk I (MvPolynomial.X 0))).toRingHom).Finite) :
    Module.Finite k (LinearMap.ker (chartLocHom I).toLinearMap) := by
  let y : ChartQuot I := Ideal.Quotient.mk I (MvPolynomial.X 0)
  let _ : Algebra (Polynomial k) (ChartQuot I) := (Polynomial.aeval (R := k) y).toRingHom.toAlgebra
  have _ : IsScalarTower k (Polynomial k) (ChartQuot I) := .of_algebraMap_eq fun c => by
    change algebraMap k (ChartQuot I) c = Polynomial.aeval (R := k) y (Polynomial.C c)
    rw [Polynomial.aeval_C]
  have _ : Module.Finite (Polynomial k) (ChartQuot I) := hfin
  obtain ⟨N, hN⟩ := exists_pow_kill_ker_chartLocHom I
  let K : Submodule (Polynomial k) (ChartQuot I) :=
    { carrier := {x | chartLocHom I x = 0}
      add_mem' := fun {a b} hx hy => by
        change chartLocHom I (a + b) = 0
        rw [map_add, hx, hy, add_zero]
      zero_mem' := map_zero _
      smul_mem' := fun p x hx => by
        change chartLocHom I ((Polynomial.aeval (R := k) y p) * x) = 0
        rw [map_mul, hx, mul_zero] }
  have _ : Module.Finite k K :=
    finiteDimensional_of_module_finite_poly_annihilated (p := Polynomial.X ^ N)
      (pow_ne_zero N Polynomial.X_ne_zero) fun ⟨x, hx⟩ => Subtype.ext <| by
        change (Polynomial.aeval (R := k) y (Polynomial.X ^ N)) * x = 0
        rw [map_pow, Polynomial.aeval_X]
        exact hN x hx
  let e : K ≃ₗ[k] LinearMap.ker (chartLocHom I).toLinearMap :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e

/-- **Special-fiber Čech surjectivity** (`H¹(X, 𝒪_X(m)) = 0` for `m ≫ 0`): if chart 0 is finite
over `k[T]` (`T ↦ X 0`), then `twoChartCechDiff hglue m` is surjective for all sufficiently large
`m`. -/
theorem exists_cechDiff_surjective {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    (hfin₀ :
      ((Polynomial.aeval (R := k) (Ideal.Quotient.mk I₀ (MvPolynomial.X 0))).toRingHom).Finite) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, Function.Surjective (twoChartCechDiff hglue m) := by
  classical
  let y₀ : ChartQuot I₀ := Ideal.Quotient.mk I₀ (MvPolynomial.X 0)
  let y₁ : ChartQuot I₁ := Ideal.Quotient.mk I₁ (MvPolynomial.X 0)
  let ly₀ : ChartOverlapQuot I₀ := chartLocHom I₀ y₀
  let u : ChartOverlapQuot I₀ := (chartOverlapEquiv hglue).symm (chartLocHom I₁ y₁)
  have hly₀u : ly₀ * u = 1 := chartLocHom_X_zero_mul_symm_eq_one hglue
  let _ : Algebra (Polynomial k) (ChartQuot I₀) :=
    (Polynomial.aeval (R := k) y₀).toRingHom.toAlgebra
  have _ : Module.Finite (Polynomial k) (ChartQuot I₀) := hfin₀
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Polynomial k) (M := ChartQuot I₀)
  have hgen_ov : ∀ g : ChartQuot I₀, ∃ (b : ChartQuot I₁) (e : ℕ),
      chartLocHom I₀ g = ly₀ ^ e * (chartOverlapEquiv hglue).symm (chartLocHom I₁ b) := by
    intro g
    obtain ⟨e, b, hbe⟩ :=
      exists_pow_mul_eq_chartLocHom I₁ (chartOverlapEquiv hglue (chartLocHom I₀ g))
    refine ⟨b, e, ?_⟩
    have h1 := congrArg (chartOverlapEquiv hglue).symm hbe
    simp only [map_mul, map_pow, AlgEquiv.symm_apply_apply] at h1
    have h2 := congrArg (ly₀ ^ e * ·) h1
    change ly₀ ^ e * (u ^ e * chartLocHom I₀ g) =
      ly₀ ^ e * (chartOverlapEquiv hglue).symm (chartLocHom I₁ b) at h2
    rw [← mul_assoc, ← mul_pow, hly₀u, one_pow, one_mul] at h2
    exact h2
  choose b e hbe using hgen_ov
  refine ⟨s.sup e, fun m hm z => ?_⟩
  obtain ⟨d, a, had⟩ := exists_pow_mul_eq_chartLocHom I₀ z
  have hz : z = u ^ d * chartLocHom I₀ a := by
    have h1 := congrArg (u ^ d * ·) had
    change u ^ d * (ly₀ ^ d * z) = u ^ d * chartLocHom I₀ a at h1
    rw [← mul_assoc, ← mul_pow, mul_comm u, hly₀u, one_pow, one_mul] at h1
    exact h1
  have ha_span : a ∈ Submodule.span (Polynomial k) (s : Set (ChartQuot I₀)) := by rw [hs]; trivial
  obtain ⟨f, _, rfl⟩ := Submodule.mem_span_finset.mp ha_span
  rw [hz, map_sum, Finset.mul_sum]
  suffices hterm : ∀ g ∈ s, u ^ d * chartLocHom I₀ (f g • g) ∈
      LinearMap.range (twoChartCechDiff hglue m) by
    exact Submodule.sum_mem _ hterm
  intro g hg
  have hsmul : ∀ (p : Polynomial k), p • g = (Polynomial.aeval (R := k) y₀ p) * g := fun _ => rfl
  rw [hsmul, Polynomial.as_sum_range_C_mul_X_pow (f g), map_sum, Finset.sum_mul, map_sum,
    Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hC : Polynomial.aeval (R := k) y₀ (Polynomial.C ((f g).coeff j) * Polynomial.X ^ j) =
      (f g).coeff j • (y₀ ^ j) := by
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
  rw [hC, smul_mul_assoc, map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ ((f g).coeff j) ?_
  rw [map_mul, map_pow, ← mul_assoc]
  by_cases hdj : d ≤ j
  · have hpow : u ^ d * ly₀ ^ j = ly₀ ^ (j - d) := by
      calc u ^ d * ly₀ ^ j
          = (u * ly₀) ^ d * ly₀ ^ (j - d) := by
              rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hdj]
        _ = ly₀ ^ (j - d) := by rw [mul_comm u, hly₀u, one_pow, one_mul]
    rw [hpow]
    refine ⟨(y₀ ^ (j - d) * g, 0), ?_⟩
    rw [twoChartCechDiff_apply, map_zero, map_zero, mul_zero, sub_zero, map_mul, map_pow]
  · have hpow : u ^ d * ly₀ ^ j = u ^ (d - j) := by
      calc u ^ d * ly₀ ^ j
          = u ^ (d - j) * (u * ly₀) ^ j := by
              rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
        _ = u ^ (d - j) := by rw [mul_comm u, hly₀u, one_pow, mul_one]
    rw [hpow, hbe g]
    have heg : e g ≤ m := (Finset.le_sup (f := e) hg).trans hm
    refine ⟨(0, -(y₁ ^ (m - e g + (d - j)) * b g)), ?_⟩
    rw [twoChartCechDiff_apply, map_zero, map_neg, map_neg, mul_neg, zero_sub, neg_neg,
      map_mul, map_pow, map_mul, map_pow]
    change ly₀ ^ m * (u ^ (m - e g + (d - j)) *
      (chartOverlapEquiv hglue).symm (chartLocHom I₁ (b g))) =
      u ^ (d - j) * (ly₀ ^ e g * (chartOverlapEquiv hglue).symm (chartLocHom I₁ (b g)))
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    calc ly₀ ^ m * u ^ (m - e g + (d - j))
        = ly₀ ^ e g * ((ly₀ * u) ^ (m - e g) * u ^ (d - j)) := by
            rw [mul_pow, ← mul_assoc (ly₀ ^ e g), ← mul_assoc (ly₀ ^ e g), ← pow_add,
              Nat.add_sub_cancel' heg, mul_assoc, ← pow_add]
      _ = u ^ (d - j) * ly₀ ^ e g := by rw [hly₀u, one_pow, one_mul, mul_comm]

/-- Submodule of `Localization.Away (X : Polynomial k)` of elements `p / X^e` with
`p.natDegree ≤ D + e`. -/
private def polyLocDegLe (k : Type u) [Field k] (D : ℕ) :
    Submodule k (Localization.Away (Polynomial.X : Polynomial k)) where
  carrier := {w | ∃ (e : ℕ) (p : Polynomial k), p.natDegree ≤ D + e ∧
    w = algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k)) p *
      IsLocalization.Away.invSelf (Polynomial.X : Polynomial k) ^ e}
  add_mem' := by
    rintro w₁ w₂ ⟨e₁, p₁, hp₁, rfl⟩ ⟨e₂, p₂, hp₂, rfl⟩
    let X : Polynomial k := Polynomial.X
    let loc := algebraMap (Polynomial k) (Localization.Away X)
    let invX : Localization.Away X := IsLocalization.Away.invSelf X
    have hmul : loc X * invX = 1 := IsLocalization.Away.mul_invSelf X
    refine ⟨e₁ + e₂, p₁ * X ^ e₂ + p₂ * X ^ e₁, ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_X_pow]; omega
      · refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_X_pow]; omega
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, add_mul, pow_add]
      congr 1
      · change loc p₁ * invX ^ e₁ = loc p₁ * loc X ^ e₂ * (invX ^ e₁ * invX ^ e₂)
        calc loc p₁ * invX ^ e₁
            = loc p₁ * ((loc X * invX) ^ e₂ * invX ^ e₁) := by rw [hmul, one_pow, one_mul]
          _ = loc p₁ * loc X ^ e₂ * (invX ^ e₁ * invX ^ e₂) := by rw [mul_pow]; ring
      · change loc p₂ * invX ^ e₂ = loc p₂ * loc X ^ e₁ * (invX ^ e₁ * invX ^ e₂)
        calc loc p₂ * invX ^ e₂
            = loc p₂ * ((loc X * invX) ^ e₁ * invX ^ e₂) := by rw [hmul, one_pow, one_mul]
          _ = loc p₂ * loc X ^ e₁ * (invX ^ e₁ * invX ^ e₂) := by rw [mul_pow]; ring
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  smul_mem' := by
    rintro c w ⟨e, p, hp, rfl⟩
    refine ⟨e, Polynomial.C c * p, (Polynomial.natDegree_C_mul_le c p).trans hp, ?_⟩
    rw [map_mul, mul_assoc, Algebra.smul_def]
    rfl

/-- Extend a `k`-linear map `q : ChartQuot I₀ →ₗ[k] (ι → k[T])` compatible with `y₀`-multiplication
and vanishing on `ker (chartLocHom I₀)` to `ChartOverlapQuot I₀ →ₗ[k] Localization.Away T`. -/
private lemma exists_localized_polyMap {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    {ι : Type u} (q : ChartQuot I₀ →ₗ[k] (ι → Polynomial k))
    (hq_mul : ∀ (x : ChartQuot I₀) (i : ι),
      q (Ideal.Quotient.mk I₀ (MvPolynomial.X 0) * x) i = Polynomial.X * q x i)
    (hq_ker : ∀ x : ChartQuot I₀, chartLocHom I₀ x = 0 → q x = 0) :
    ∃ Qlin : ι → ChartOverlapQuot I₀ →ₗ[k] Localization.Away (Polynomial.X : Polynomial k),
      (∀ (x : ChartQuot I₀) (i : ι),
        Qlin i (chartLocHom I₀ x) =
          algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k)) (q x i)) ∧
      (∀ (z : ChartOverlapQuot I₀) (i : ι),
        Qlin i ((chartOverlapEquiv hglue).symm
            (chartLocHom I₁ (Ideal.Quotient.mk I₁ (MvPolynomial.X 0))) * z) =
          IsLocalization.Away.invSelf (Polynomial.X : Polynomial k) * Qlin i z) ∧
      (∀ (z : ChartOverlapQuot I₀) (i : ι),
        Qlin i (chartLocHom I₀ (Ideal.Quotient.mk I₀ (MvPolynomial.X 0)) * z) =
          algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k)) Polynomial.X *
            Qlin i z) := by
  classical
  let y₀ : ChartQuot I₀ := Ideal.Quotient.mk I₀ (MvPolynomial.X 0)
  let ly₀ : ChartOverlapQuot I₀ := chartLocHom I₀ y₀
  let u : ChartOverlapQuot I₀ :=
    (chartOverlapEquiv hglue).symm (chartLocHom I₁ (Ideal.Quotient.mk I₁ (MvPolynomial.X 0)))
  have hly₀u : ly₀ * u = 1 := chartLocHom_X_zero_mul_symm_eq_one hglue
  let Xpoly : Polynomial k := Polynomial.X
  let Lpoly := Localization.Away Xpoly
  let locX : Polynomial k →+* Lpoly := algebraMap (Polynomial k) Lpoly
  let invX : Lpoly := IsLocalization.Away.invSelf Xpoly
  have hXinv : locX Xpoly * invX = 1 := IsLocalization.Away.mul_invSelf Xpoly
  have hq_pow : ∀ (d : ℕ) (x : ChartQuot I₀) (i : ι), q (y₀ ^ d * x) i = Xpoly ^ d * q x i := by
    intro d
    induction d with
    | zero => intro x i; simp
    | succ d ih =>
      intro x i
      rw [pow_succ', mul_assoc, hq_mul, ih, pow_succ', mul_assoc]
  have hQ_exists : ∀ z : ChartOverlapQuot I₀,
      ∃ (d : ℕ) (x : ChartQuot I₀), ly₀ ^ d * z = chartLocHom I₀ x :=
    fun z => exists_pow_mul_eq_chartLocHom I₀ z
  have hQ_wd : ∀ {z : ChartOverlapQuot I₀} {d₁ d₂ : ℕ} {x₁ x₂ : ChartQuot I₀},
      ly₀ ^ d₁ * z = chartLocHom I₀ x₁ → ly₀ ^ d₂ * z = chartLocHom I₀ x₂ →
      ∀ i : ι, locX (q x₁ i) * invX ^ d₁ = locX (q x₂ i) * invX ^ d₂ := by
    intro z d₁ d₂ x₁ x₂ h₁ h₂ i
    have hdiff0 : chartLocHom I₀ (y₀ ^ d₂ * x₁ - y₀ ^ d₁ * x₂) = 0 := by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← h₁, ← h₂]
      ring
    have hqi : Xpoly ^ d₂ * q x₁ i = Xpoly ^ d₁ * q x₂ i := by
      have h0 := congrFun (hq_ker _ hdiff0) i
      rw [map_sub, Pi.sub_apply, hq_pow, hq_pow, Pi.zero_apply, sub_eq_zero] at h0
      exact h0
    have hmap : locX (Xpoly ^ d₂ * q x₁ i) * invX ^ (d₁ + d₂) =
        locX (Xpoly ^ d₁ * q x₂ i) * invX ^ (d₁ + d₂) := by rw [hqi]
    rw [map_mul, map_mul, map_pow, map_pow] at hmap
    have hL : locX Xpoly ^ d₂ * locX (q x₁ i) * invX ^ (d₁ + d₂) =
        locX (q x₁ i) * invX ^ d₁ := by
      calc locX Xpoly ^ d₂ * locX (q x₁ i) * invX ^ (d₁ + d₂)
          = locX (q x₁ i) * ((locX Xpoly * invX) ^ d₂ * invX ^ d₁) := by
              rw [pow_add, mul_pow]; ring
        _ = locX (q x₁ i) * invX ^ d₁ := by rw [hXinv, one_pow, one_mul]
    have hR : locX Xpoly ^ d₁ * locX (q x₂ i) * invX ^ (d₁ + d₂) =
        locX (q x₂ i) * invX ^ d₂ := by
      calc locX Xpoly ^ d₁ * locX (q x₂ i) * invX ^ (d₁ + d₂)
          = locX (q x₂ i) * ((locX Xpoly * invX) ^ d₁ * invX ^ d₂) := by
              rw [pow_add, mul_pow]; ring
        _ = locX (q x₂ i) * invX ^ d₂ := by rw [hXinv, one_pow, one_mul]
    rw [hL, hR] at hmap
    exact hmap
  let Qfun : ChartOverlapQuot I₀ → ι → Lpoly := fun z i =>
    let d := (hQ_exists z).choose
    let x := (hQ_exists z).choose_spec.choose
    locX (q x i) * invX ^ d
  have hQ_spec : ∀ {z : ChartOverlapQuot I₀} {d : ℕ} {x : ChartQuot I₀},
      ly₀ ^ d * z = chartLocHom I₀ x → ∀ i : ι, Qfun z i = locX (q x i) * invX ^ d :=
    fun h i => hQ_wd (hQ_exists _).choose_spec.choose_spec h i
  have hQ_add : ∀ z₁ z₂ i, Qfun (z₁ + z₂) i = Qfun z₁ i + Qfun z₂ i := by
    intro z₁ z₂ i
    obtain ⟨d₁, x₁, h₁⟩ := hQ_exists z₁
    obtain ⟨d₂, x₂, h₂⟩ := hQ_exists z₂
    have hsum : ly₀ ^ (d₁ + d₂) * (z₁ + z₂) = chartLocHom I₀ (y₀ ^ d₂ * x₁ + y₀ ^ d₁ * x₂) := by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← h₁, ← h₂, pow_add, mul_add]
      ring
    rw [hQ_spec hsum i, hQ_spec h₁ i, hQ_spec h₂ i, map_add, Pi.add_apply, hq_pow, hq_pow,
      map_add, map_mul, map_mul, map_pow, map_pow, add_mul]
    congr 1
    · calc locX Xpoly ^ d₂ * locX (q x₁ i) * invX ^ (d₁ + d₂)
          = locX (q x₁ i) * ((locX Xpoly * invX) ^ d₂ * invX ^ d₁) := by
              rw [pow_add, mul_pow]; ring
        _ = locX (q x₁ i) * invX ^ d₁ := by rw [hXinv, one_pow, one_mul]
    · calc locX Xpoly ^ d₁ * locX (q x₂ i) * invX ^ (d₁ + d₂)
          = locX (q x₂ i) * ((locX Xpoly * invX) ^ d₁ * invX ^ d₂) := by
              rw [pow_add, mul_pow]; ring
        _ = locX (q x₂ i) * invX ^ d₂ := by rw [hXinv, one_pow, one_mul]
  have hQ_smul : ∀ (c : k) z i, Qfun (c • z) i = c • Qfun z i := by
    intro c z i
    obtain ⟨d, x, h⟩ := hQ_exists z
    have hc : ly₀ ^ d * (c • z) = chartLocHom I₀ (c • x) := by
      rw [map_smul, ← h, mul_smul_comm]
    rw [hQ_spec hc i, hQ_spec h i, map_smul, Pi.smul_apply, Polynomial.smul_eq_C_mul, map_mul,
      mul_assoc, Algebra.smul_def, IsScalarTower.algebraMap_apply k (Polynomial k) Lpoly]
    rfl
  let Qlin : ι → ChartOverlapQuot I₀ →ₗ[k] Lpoly := fun i =>
    { toFun := fun z => Qfun z i
      map_add' := fun z₁ z₂ => hQ_add z₁ z₂ i
      map_smul' := fun c z => hQ_smul c z i }
  have hQ_u : ∀ z i, Qlin i (u * z) = invX * Qlin i z := by
    intro z i
    obtain ⟨d, x, h⟩ := hQ_exists z
    have hu : ly₀ ^ (d + 1) * (u * z) = chartLocHom I₀ x := by
      rw [pow_succ, mul_assoc (ly₀ ^ d), ← mul_assoc ly₀, hly₀u, one_mul, h]
    change Qfun (u * z) i = invX * Qfun z i
    rw [hQ_spec hu i, hQ_spec h i, pow_succ]
    ring
  refine ⟨Qlin, ?_, hQ_u, ?_⟩
  · intro x i
    change Qfun (chartLocHom I₀ x) i = locX (q x i)
    rw [hQ_spec (d := 0) (x := x) (by simp) i, pow_zero, mul_one]
  · intro z i
    have h1 := hQ_u (ly₀ * z) i
    rw [← mul_assoc, mul_comm u, hly₀u, one_mul] at h1
    have h2 : locX Xpoly * Qlin i z = locX Xpoly * (invX * Qlin i (ly₀ * z)) := by rw [h1]
    rw [← mul_assoc, hXinv, one_mul] at h2
    exact h2.symm

/-- Any finitely generated `k[T]`-module admits a `k[T]`-linear map to `ι → k[T]` with finite
`ι` whose kernel is finite-dimensional over `k`. -/
private lemma exists_polyCoord_of_module {k : Type u} [Field k]
    (M : Type u) [AddCommGroup M] [Module k M] [Module (Polynomial k) M]
    [IsScalarTower k (Polynomial k) M] [Module.Finite (Polynomial k) M] :
    ∃ (ι : Type u) (_ : Fintype ι) (q : M →ₗ[Polynomial k] (ι → Polynomial k)),
      Module.Finite k (LinearMap.ker q) := by
  classical
  let T_tor : Submodule (Polynomial k) M := Submodule.torsion (Polynomial k) M
  have hT_fin : Module.Finite k T_tor := finiteDimensional_torsion_poly (M := M)
  let F := M ⧸ T_tor
  have _ : Module.Finite (Polynomial k) F := inferInstance
  have _ : Module.IsTorsionFree (Polynomial k) F := inferInstance
  have _ : Module.Free (Polynomial k) F := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis (Polynomial k) F
  let ι := Module.Free.ChooseBasisIndex (Polynomial k) F
  have _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype (Polynomial k) F
  let e : F ≃ₗ[Polynomial k] (ι → Polynomial k) :=
    b.repr.trans (Finsupp.linearEquivFunOnFinite (Polynomial k) (Polynomial k) ι)
  let q : M →ₗ[Polynomial k] (ι → Polynomial k) := e.toLinearMap.comp T_tor.mkQ
  have hker_eq : LinearMap.ker q = T_tor := by
    ext x
    simp only [LinearMap.mem_ker, q, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      map_eq_zero_iff _ e.injective]
    exact Submodule.Quotient.mk_eq_zero T_tor
  have hker_fin : Module.Finite k (LinearMap.ker q) := by
    rw [hker_eq]
    exact hT_fin
  exact ⟨ι, inferInstance, q, hker_fin⟩

/-- Construct a `k`-linear polynomial-coordinate map `q : ChartQuot I₀ →ₗ[k] (ι → k[T])`
compatible with `y₀`-multiplication, vanishing on `ker (chartLocHom I₀)`, and with
finite-dimensional kernel. -/
private lemma exists_polyCoord_map {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ : Ideal (MvPolynomial (Fin r) k)}
    (hfin₀ :
      ((Polynomial.aeval (R := k) (Ideal.Quotient.mk I₀ (MvPolynomial.X 0))).toRingHom).Finite) :
    ∃ (ι : Type u) (_ : Fintype ι) (q : ChartQuot I₀ →ₗ[k] (ι → Polynomial k)),
      (∀ (x : ChartQuot I₀) (i : ι),
        q (Ideal.Quotient.mk I₀ (MvPolynomial.X 0) * x) i = Polynomial.X * q x i) ∧
      (∀ x : ChartQuot I₀, chartLocHom I₀ x = 0 → q x = 0) ∧
      Module.Finite k (LinearMap.ker q) := by
  classical
  let y₀ : ChartQuot I₀ := Ideal.Quotient.mk I₀ (MvPolynomial.X 0)
  let _ : Algebra (Polynomial k) (ChartQuot I₀) :=
    (Polynomial.aeval (R := k) y₀).toRingHom.toAlgebra
  have _ : IsScalarTower k (Polynomial k) (ChartQuot I₀) := .of_algebraMap_eq fun c => by
    change algebraMap k (ChartQuot I₀) c = Polynomial.aeval (R := k) y₀ (Polynomial.C c)
    rw [Polynomial.aeval_C]
  have _ : Module.Finite (Polynomial k) (ChartQuot I₀) := hfin₀
  let _ : Algebra (Polynomial k) (ChartOverlapQuot I₀) :=
    ((chartLocHom I₀).toRingHom.comp (Polynomial.aeval (R := k) y₀).toRingHom).toAlgebra
  have _ : IsScalarTower k (Polynomial k) (ChartOverlapQuot I₀) := .of_algebraMap_eq fun c => by
    change chartLocHom I₀ (algebraMap k (ChartQuot I₀) c) =
      chartLocHom I₀ (Polynomial.aeval (R := k) y₀ (Polynomial.C c))
    rw [Polynomial.aeval_C]
  let loc₀Lin : ChartQuot I₀ →ₗ[Polynomial k] ChartOverlapQuot I₀ :=
    { toFun := chartLocHom I₀
      map_add' := map_add _
      map_smul' := fun p x => by
        change chartLocHom I₀ (Polynomial.aeval (R := k) y₀ p * x) =
          chartLocHom I₀ (Polynomial.aeval (R := k) y₀ p) * chartLocHom I₀ x
        rw [map_mul] }
  let A₀ : Submodule (Polynomial k) (ChartOverlapQuot I₀) := LinearMap.range loc₀Lin
  have _ : Module.Finite (Polynomial k) A₀ := Module.Finite.range loc₀Lin
  obtain ⟨ι, hfin_ι, qA, hqA_ker⟩ := exists_polyCoord_of_module (k := k) A₀
  let q : ChartQuot I₀ →ₗ[k] (ι → Polynomial k) :=
    { toFun := fun x => qA ⟨chartLocHom I₀ x, ⟨x, rfl⟩⟩
      map_add' := fun x₁ x₂ => by
        have h1 : (⟨chartLocHom I₀ (x₁ + x₂), ⟨x₁ + x₂, rfl⟩⟩ : A₀) =
            ⟨chartLocHom I₀ x₁, ⟨x₁, rfl⟩⟩ + ⟨chartLocHom I₀ x₂, ⟨x₂, rfl⟩⟩ :=
          Subtype.ext (map_add (chartLocHom I₀) x₁ x₂)
        rw [h1, map_add]
      map_smul' := fun c x => by
        have h1 : (⟨chartLocHom I₀ (c • x), ⟨c • x, rfl⟩⟩ : A₀) =
            (Polynomial.C c : Polynomial k) • ⟨chartLocHom I₀ x, ⟨x, rfl⟩⟩ := Subtype.ext <| by
          change chartLocHom I₀ (c • x) =
            chartLocHom I₀ (Polynomial.aeval (R := k) y₀ (Polynomial.C c)) * chartLocHom I₀ x
          rw [Polynomial.aeval_C, ← map_mul, ← Algebra.smul_def]
        rw [h1, map_smul]
        funext i
        change Polynomial.C c * qA _ i = c • qA _ i
        rw [Polynomial.smul_eq_C_mul] }
  have hq_mul : ∀ (x : ChartQuot I₀) (i : ι), q (y₀ * x) i = Polynomial.X * q x i := by
    intro x i
    have h1 : (⟨chartLocHom I₀ (y₀ * x), ⟨y₀ * x, rfl⟩⟩ : A₀) =
        (Polynomial.X : Polynomial k) • ⟨chartLocHom I₀ x, ⟨x, rfl⟩⟩ := Subtype.ext <| by
      rw [Submodule.coe_smul]
      change chartLocHom I₀ (y₀ * x) =
        chartLocHom I₀ (Polynomial.aeval (R := k) y₀ Polynomial.X) * chartLocHom I₀ x
      rw [Polynomial.aeval_X, map_mul]
    change qA ⟨chartLocHom I₀ (y₀ * x), ⟨y₀ * x, rfl⟩⟩ i = _
    rw [h1]
    exact congrFun (qA.map_smul (Polynomial.X : Polynomial k) ⟨chartLocHom I₀ x, ⟨x, rfl⟩⟩) i
  have hq_ker : ∀ x : ChartQuot I₀, chartLocHom I₀ x = 0 → q x = 0 := by
    intro x hx
    have h1 : (⟨chartLocHom I₀ x, ⟨x, rfl⟩⟩ : A₀) = 0 := Subtype.ext hx
    change qA ⟨chartLocHom I₀ x, ⟨x, rfl⟩⟩ = 0
    rw [h1, map_zero]
  have hker_fin : Module.Finite k (LinearMap.ker q) := by
    let ψ : LinearMap.ker q →ₗ[k] LinearMap.ker qA :=
      { toFun := fun x => ⟨⟨chartLocHom I₀ x.1, ⟨x.1, rfl⟩⟩, x.2⟩
        map_add' := fun x₁ x₂ => Subtype.ext (Subtype.ext (map_add (chartLocHom I₀) x₁.1 x₂.1))
        map_smul' := fun c x => Subtype.ext (Subtype.ext <| by
          change chartLocHom I₀ (c • x.1) = c • chartLocHom I₀ x.1
          exact map_smul (chartLocHom I₀) c x.1) }
    let K₀ := LinearMap.ker (chartLocHom I₀).toLinearMap
    have _ : Module.Finite k K₀ := finiteDimensional_ker_chartLocHom I₀ hfin₀
    let κ : LinearMap.ker ψ →ₗ[k] K₀ :=
      { toFun := fun x => ⟨x.1.1, congrArg (fun t : LinearMap.ker qA => t.1.1) x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hκ_inj : Function.Injective κ := fun x₁ x₂ h =>
      Subtype.ext (Subtype.ext (congrArg (fun t : K₀ => t.1) h))
    have _ : Module.Finite k (LinearMap.ker ψ) := Module.Finite.of_injective κ hκ_inj
    have _ : IsNoetherian k (LinearMap.ker qA) :=
      isNoetherian_of_isNoetherianRing_of_finite k (LinearMap.ker qA)
    have _ : Module.Finite k (LinearMap.range ψ) :=
      Module.Finite.of_fg (IsNoetherian.noetherian (LinearMap.range ψ))
    have _ : Module.Finite k (LinearMap.ker q ⧸ LinearMap.ker ψ) :=
      Module.Finite.equiv (LinearMap.quotKerEquivRange ψ).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker ψ)
  exact ⟨ι, hfin_ι, q, hq_mul, hq_ker, hker_fin⟩

/-- Construct a `k`-linear polynomial-coordinate map `q : ChartQuot I₀ →ₗ[k] (ι → k[T])` with
finite-dimensional kernel and a uniform degree bound on `TwoChartTwistedH0 hglue m`. -/
private lemma exists_polyDegBound_linearMap {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    (hfin₀ :
      ((Polynomial.aeval (R := k) (Ideal.Quotient.mk I₀ (MvPolynomial.X 0))).toRingHom).Finite)
    (hfin₁ :
      ((Polynomial.aeval (R := k) (Ideal.Quotient.mk I₁ (MvPolynomial.X 0))).toRingHom).Finite) :
    ∃ (ι : Type u) (_ : Fintype ι) (D : ℕ) (q : ChartQuot I₀ →ₗ[k] (ι → Polynomial k)),
      Module.Finite k (LinearMap.ker q) ∧
      ∀ (m : ℕ) (s : TwoChartTwistedH0 hglue m) (i : ι),
        q s.1.1 i ∈ Polynomial.degreeLT k (m + D + 1) := by
  classical
  obtain ⟨ι, hfinι, q, hq_mul, hq_ker, hker_fin⟩ := exists_polyCoord_map hfin₀
  have _ : Fintype ι := hfinι
  let y₀ : ChartQuot I₀ := Ideal.Quotient.mk I₀ (MvPolynomial.X 0)
  let y₁ : ChartQuot I₁ := Ideal.Quotient.mk I₁ (MvPolynomial.X 0)
  let ly₀ : ChartOverlapQuot I₀ := chartLocHom I₀ y₀
  let u : ChartOverlapQuot I₀ := (chartOverlapEquiv hglue).symm (chartLocHom I₁ y₁)
  let _ : Algebra (Polynomial k) (ChartQuot I₁) :=
    (Polynomial.aeval (R := k) y₁).toRingHom.toAlgebra
  have _ : IsScalarTower k (Polynomial k) (ChartQuot I₁) := .of_algebraMap_eq fun c => by
    change algebraMap k (ChartQuot I₁) c = Polynomial.aeval (R := k) y₁ (Polynomial.C c)
    rw [Polynomial.aeval_C]
  have _ : Module.Finite (Polynomial k) (ChartQuot I₁) := hfin₁
  obtain ⟨Qlin, hQ_loc, hQ_u, hQ_ly₀⟩ := exists_localized_polyMap hglue q hq_mul hq_ker
  let Xpoly : Polynomial k := Polynomial.X
  let Lpoly := Localization.Away Xpoly
  let locX : Polynomial k →+* Lpoly := algebraMap (Polynomial k) Lpoly
  let invX : Lpoly := IsLocalization.Away.invSelf Xpoly
  have hXinv : locX Xpoly * invX = 1 := IsLocalization.Away.mul_invSelf Xpoly
  obtain ⟨s₁, hs₁⟩ := Module.Finite.fg_top (R := Polynomial k) (M := ChartQuot I₁)
  have hgen_deg : ∀ g : ChartQuot I₁, ∀ i : ι,
      ∃ (e : ℕ) (p : Polynomial k),
        Qlin i ((chartOverlapEquiv hglue).symm (chartLocHom I₁ g)) = locX p * invX ^ e := by
    intro g i
    obtain ⟨d, x, hdx⟩ := exists_pow_mul_eq_chartLocHom I₀
      ((chartOverlapEquiv hglue).symm (chartLocHom I₁ g))
    have hpow_ly₀ : ∀ (n : ℕ) (w : ChartOverlapQuot I₀),
        Qlin i (ly₀ ^ n * w) = locX Xpoly ^ n * Qlin i w := by
      intro n w
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_assoc, hQ_ly₀, ih, pow_succ', mul_assoc]
    refine ⟨d, q x i, ?_⟩
    have h1 := congrArg (Qlin i) hdx
    rw [hpow_ly₀, hQ_loc] at h1
    have h2 := congrArg (invX ^ d * ·) h1
    rw [← mul_assoc, ← mul_pow, mul_comm invX, hXinv, one_pow, one_mul, mul_comm (invX ^ d)] at h2
    exact h2
  choose eg pg hpg using hgen_deg
  let D : ℕ := s₁.sup fun g => Finset.univ.sup fun i : ι => (pg g i).natDegree
  have hmem_polyLoc : ∀ (b₁ : ChartQuot I₁) (i : ι),
      Qlin i ((chartOverlapEquiv hglue).symm (chartLocHom I₁ b₁)) ∈ polyLocDegLe k D := by
    intro b₁ i
    have hb₁ : b₁ ∈ Submodule.span (Polynomial k) (s₁ : Set (ChartQuot I₁)) := by
      rw [hs₁]; trivial
    obtain ⟨f, _, rfl⟩ := Submodule.mem_span_finset.mp hb₁
    rw [map_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun g hg => ?_
    change Qlin i ((chartOverlapEquiv hglue).symm
      (chartLocHom I₁ (Polynomial.aeval (R := k) y₁ (f g) * g))) ∈ polyLocDegLe k D
    rw [Polynomial.as_sum_range_C_mul_X_pow (f g), map_sum, Finset.sum_mul, map_sum, map_sum,
      map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hC : Polynomial.aeval (R := k) y₁ (Polynomial.C ((f g).coeff j) * Polynomial.X ^ j) =
        (f g).coeff j • (y₁ ^ j) := by
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
    rw [hC, smul_mul_assoc, map_smul, map_smul, map_smul]
    refine Submodule.smul_mem _ ((f g).coeff j) ?_
    rw [map_mul, map_pow, map_mul, map_pow]
    have hQpow : ∀ (n : ℕ) (w : ChartOverlapQuot I₀), Qlin i (u ^ n * w) = invX ^ n * Qlin i w := by
      intro n w
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_assoc, hQ_u, ih, pow_succ', mul_assoc]
    change Qlin i (u ^ j * (chartOverlapEquiv hglue).symm (chartLocHom I₁ g)) ∈ polyLocDegLe k D
    rw [hQpow, hpg g i]
    refine ⟨eg g i + j, pg g i, ?_, by rw [pow_add]; ring⟩
    have hle : (pg g i).natDegree ≤ D :=
      (Finset.le_sup (f := fun i' : ι => (pg g i').natDegree) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun g' => Finset.univ.sup fun i' : ι => (pg g' i').natDegree) hg)
    omega
  have hQpow_ly₀ : ∀ (n : ℕ) (w : ChartOverlapQuot I₀) (i : ι),
      Qlin i (ly₀ ^ n * w) = locX Xpoly ^ n * Qlin i w := by
    intro n w i
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, hQ_ly₀, ih, pow_succ', mul_assoc]
  refine ⟨ι, inferInstance, D, q, hker_fin, fun m s i => ?_⟩
  have hs_rel : chartLocHom I₀ s.1.1 =
      ly₀ ^ m * (chartOverlapEquiv hglue).symm (chartLocHom I₁ s.1.2) :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp s.2)
  obtain ⟨e, p, hp, hpe⟩ := hmem_polyLoc s.1.2 i
  have h1 : locX (q s.1.1 i) = locX (Xpoly ^ m * p) * invX ^ e := by
    rw [← hQ_loc, hs_rel, hQpow_ly₀, hpe, map_mul, map_pow, mul_assoc]
  have h2 : locX (Xpoly ^ e * q s.1.1 i) = locX (Xpoly ^ m * p) := by
    rw [map_mul, map_pow, h1, mul_comm (locX Xpoly ^ e), mul_assoc, mul_comm (invX ^ e),
      ← mul_pow, hXinv, one_pow, mul_one]
  have hinj : Function.Injective locX :=
    IsLocalization.injective Lpoly (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero))
  have h3 : Xpoly ^ e * q s.1.1 i = Xpoly ^ m * p := hinj h2
  rw [Polynomial.mem_degreeLT]
  set f := q s.1.1 i
  by_cases hf0 : f = 0
  · rw [hf0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree hf0, Nat.cast_lt]
    have hLHS : (Xpoly ^ e * f).natDegree = e + f.natDegree := by
      rw [Polynomial.natDegree_mul (pow_ne_zero e Polynomial.X_ne_zero) hf0,
        Polynomial.natDegree_X_pow]
    have hRHS : (Xpoly ^ m * p).natDegree ≤ m + (D + e) := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_X_pow]; omega
    rw [← h3, hLHS] at hRHS
    omega

/-- **Special-fiber finite-dimensionality**: `TwoChartTwistedH0 hglue m` is finite-dimensional over
`k` for every `m : ℕ` whenever both charts are finite over `k[T]`. -/
theorem finiteDimensional_twoChartTwistedH0 {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    (hfin₀ :
      ((Polynomial.aeval (R := k) (Ideal.Quotient.mk I₀ (MvPolynomial.X 0))).toRingHom).Finite)
    (hfin₁ :
      ((Polynomial.aeval (R := k) (Ideal.Quotient.mk I₁ (MvPolynomial.X 0))).toRingHom).Finite)
    (m : ℕ) :
    Module.Finite k (TwoChartTwistedH0 hglue m) := by
  classical
  obtain ⟨ι, hfinι, D, q, hker_fin, hdeg_bound⟩ := exists_polyDegBound_linearMap hglue hfin₀ hfin₁
  have _ : Fintype ι := hfinι
  have _ : Module.Finite k (LinearMap.ker q) := hker_fin
  let K₁ := LinearMap.ker (chartLocHom I₁).toLinearMap
  have _ : Module.Finite k K₁ := finiteDimensional_ker_chartLocHom I₁ hfin₁
  let Φ : TwoChartTwistedH0 hglue m →ₗ[k] (ι → Polynomial.degreeLT k (m + D + 1)) :=
    { toFun := fun s i => ⟨q s.1.1 i, hdeg_bound m s i⟩
      map_add' := fun s t => funext fun i => Subtype.ext (congrFun (q.map_add s.1.1 t.1.1) i)
      map_smul' := fun c s => funext fun i => Subtype.ext (congrFun (q.map_smul c s.1.1) i) }
  have _ : Module.Finite k (Polynomial.degreeLT k (m + D + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv k (m + D + 1)).symm
  have _ : Module.Finite k (ι → Polynomial.degreeLT k (m + D + 1)) := inferInstance
  let ψ : LinearMap.ker Φ →ₗ[k] LinearMap.ker q :=
    { toFun := fun s => ⟨s.1.1.1, funext fun i => congrArg Subtype.val (congrFun s.2 i)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let κ : LinearMap.ker ψ →ₗ[k] K₁ :=
    { toFun := fun s =>
        ⟨s.1.1.1.2, by
          have h0 : s.1.1.1.1 = 0 := congrArg Subtype.val s.2
          have hrel := twoChartTwistedH0_chart1_eq hglue s.1.1
          rw [h0, map_zero, map_zero, mul_zero] at hrel
          exact hrel⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hκ_inj : Function.Injective κ := by
    intro s₁ s₂ h
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · exact (congrArg Subtype.val s₁.2).trans (congrArg Subtype.val s₂.2).symm
    · exact congrArg Subtype.val h
  have _ : Module.Finite k (LinearMap.ker ψ) := Module.Finite.of_injective κ hκ_inj
  have _ : IsNoetherian k (LinearMap.ker q) :=
    isNoetherian_of_isNoetherianRing_of_finite k (LinearMap.ker q)
  have _ : Module.Finite k (LinearMap.range ψ) :=
    Module.Finite.of_fg (IsNoetherian.noetherian (LinearMap.range ψ))
  have _ : Module.Finite k (LinearMap.ker Φ ⧸ LinearMap.ker ψ) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange ψ).symm
  have _ : Module.Finite k (LinearMap.ker Φ) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker ψ)
  have _ : IsNoetherian k (ι → Polynomial.degreeLT k (m + D + 1)) :=
    isNoetherian_of_isNoetherianRing_of_finite k _
  have _ : Module.Finite k (LinearMap.range Φ) :=
    Module.Finite.of_fg (IsNoetherian.noetherian (LinearMap.range Φ))
  have _ : Module.Finite k (TwoChartTwistedH0 hglue m ⧸ LinearMap.ker Φ) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange Φ).symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker Φ)

/-- For any fixed section `s ∈ H⁰(m₀)`, multiplying by `Z₀^a Z₁^b` with `a ≫ 0` or `b ≫ 0` lands
in the image of `twoChartEval`. -/
private lemma exists_single_mul_mem_range_twoChartEval {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    {N₀ N₁ : ℕ}
    (hN₀ : ∀ x : ChartQuot I₀, chartLocHom I₀ x = 0 →
      Ideal.Quotient.mk I₀ (MvPolynomial.X 0) ^ N₀ * x = 0)
    (hN₁ : ∀ x : ChartQuot I₁, chartLocHom I₁ x = 0 →
      Ideal.Quotient.mk I₁ (MvPolynomial.X 0) ^ N₁ * x = 0)
    (m₀ : ℕ) (s : TwoChartTwistedH0 hglue m₀) :
    ∃ K : ℕ,
      (∀ a b : ℕ, K ≤ a →
        twoChartMulZ0PowZ1Pow hglue m₀ a b s ∈
          LinearMap.range (twoChartEval hglue (m₀ + a + b))) ∧
      (∀ a b : ℕ, K ≤ b →
        twoChartMulZ0PowZ1Pow hglue m₀ a b s ∈
          LinearMap.range (twoChartEval hglue (m₀ + a + b))) := by
  classical
  obtain ⟨p₀, hp₀⟩ := Ideal.Quotient.mk_surjective s.1.1
  obtain ⟨p₁, hp₁⟩ := Ideal.Quotient.mk_surjective s.1.2
  let D₀ := max p₀.totalDegree m₀
  let D₁ := max p₁.totalDegree m₀
  let F₀ : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k D₀ :=
    ⟨homogenizeAt 0 D₀ p₀, (MvPolynomial.mem_homogeneousSubmodule D₀ _).mpr
      (homogenizeAt_isHomogeneous 0 (le_max_left _ _))⟩
  let F₁ : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k D₁ :=
    ⟨homogenizeAt 1 D₁ p₁, (MvPolynomial.mem_homogeneousSubmodule D₁ _).mpr
      (homogenizeAt_isHomogeneous 1 (le_max_left _ _))⟩
  have hcast_val : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : TwoChartTwistedH0 hglue m₁),
      (h ▸ x : TwoChartTwistedH0 hglue m₂).1 = x.1 := fun h x => by subst h; rfl
  have hD₀_ge : m₀ ≤ D₀ := le_max_right _ _
  have hD₁_ge : m₀ ≤ D₁ := le_max_right _ _
  have h0_eq :
      twoChartMulZ0PowZ1Pow hglue m₀ (D₀ - m₀ + N₁) 0 s =
        twoChartEval hglue (m₀ + (D₀ - m₀ + N₁) + 0)
          ⟨MvPolynomial.X 0 ^ N₁ * F₀.1, by
            rw [MvPolynomial.mem_homogeneousSubmodule]
            have hh := ((MvPolynomial.isHomogeneous_X k (0 : Fin (r + 1))).pow N₁).mul
              ((MvPolynomial.mem_homogeneousSubmodule D₀ F₀.1).mp F₀.2)
            rwa [show 1 * N₁ + D₀ = m₀ + (D₀ - m₀ + N₁) + 0 by omega] at hh⟩ := by
    have hdeg0 : D₀ = m₀ + (D₀ - m₀) + 0 := by omega
    let t₀ : TwoChartTwistedH0 hglue D₀ :=
      hdeg0.symm ▸ twoChartMulZ0PowZ1Pow hglue m₀ (D₀ - m₀) 0 s
    have ht0_fst : (twoChartEval hglue D₀ F₀).1.1 = t₀.1.1 := by
      have htr : t₀.1.1 = s.1.1 := by
        rw [show t₀.1 = (twoChartMulZ0PowZ1Pow hglue m₀ (D₀ - m₀) 0 s).1 from
          hcast_val hdeg0.symm _, twoChartMulZ0PowZ1Pow_val]
        simp
      rw [htr]
      change Ideal.Quotient.mk I₀ (TauCeti.dehomogenize 0 (homogenizeAt 0 D₀ p₀)) = s.1.1
      rw [dehomogenize_homogenizeAt, hp₀]
    have hdiff_loc : chartLocHom I₁ ((twoChartEval hglue D₀ F₀).1.2 - t₀.1.2) = 0 := by
      have hrel := twoChartTwistedH0_chart1_eq hglue (twoChartEval hglue D₀ F₀ - t₀)
      have hfst0 : (twoChartEval hglue D₀ F₀ - t₀).1.1 = 0 := sub_eq_zero.mpr ht0_fst
      rw [hfst0, map_zero, map_zero, mul_zero] at hrel
      exact hrel
    have hkill : Ideal.Quotient.mk I₁ (MvPolynomial.X 0) ^ N₁ *
        ((twoChartEval hglue D₀ F₀).1.2 - t₀.1.2) = 0 := hN₁ _ hdiff_loc
    have htr_snd : t₀.1.2 = Ideal.Quotient.mk I₁ (MvPolynomial.X 0) ^ (D₀ - m₀) * s.1.2 := by
      rw [show t₀.1 = (twoChartMulZ0PowZ1Pow hglue m₀ (D₀ - m₀) 0 s).1 from
        hcast_val hdeg0.symm _]
      rfl
    apply Subtype.ext; apply Prod.ext
    · change Ideal.Quotient.mk I₀ (MvPolynomial.X 0) ^ 0 * s.1.1 =
        Ideal.Quotient.mk I₀
          (TauCeti.dehomogenize 0 (MvPolynomial.X 0 ^ N₁ * homogenizeAt 0 D₀ p₀))
      simp [TauCeti.dehomogenize_X, hp₀]
    · change Ideal.Quotient.mk I₁ (MvPolynomial.X 0) ^ (D₀ - m₀ + N₁) * s.1.2 =
        Ideal.Quotient.mk I₁
          (TauCeti.dehomogenize 1 (MvPolynomial.X 0 ^ N₁ * homogenizeAt 0 D₀ p₀))
      have hX0 : TauCeti.dehomogenize (R := k) (1 : Fin (r + 1))
          (MvPolynomial.X (0 : Fin (r + 1))) = MvPolynomial.X (0 : Fin r) := by
        rw [← one_succAbove_zero (r := r), TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
      rw [map_mul, map_pow, hX0, map_mul, map_pow]
      have heq := sub_eq_zero.mp (by rw [mul_sub] at hkill; exact hkill)
      rw [htr_snd, ← mul_assoc, ← pow_add, add_comm N₁] at heq
      exact heq.symm
  have h1_eq :
      twoChartMulZ0PowZ1Pow hglue m₀ 0 (D₁ - m₀ + N₀) s =
        twoChartEval hglue (m₀ + 0 + (D₁ - m₀ + N₀))
          ⟨MvPolynomial.X 1 ^ N₀ * F₁.1, by
            rw [MvPolynomial.mem_homogeneousSubmodule]
            have hh := ((MvPolynomial.isHomogeneous_X k (1 : Fin (r + 1))).pow N₀).mul
              ((MvPolynomial.mem_homogeneousSubmodule D₁ F₁.1).mp F₁.2)
            rwa [show 1 * N₀ + D₁ = m₀ + 0 + (D₁ - m₀ + N₀) by omega] at hh⟩ := by
    have hdeg1 : D₁ = m₀ + 0 + (D₁ - m₀) := by omega
    let t₁ : TwoChartTwistedH0 hglue D₁ :=
      hdeg1.symm ▸ twoChartMulZ0PowZ1Pow hglue m₀ 0 (D₁ - m₀) s
    have ht1_snd : (twoChartEval hglue D₁ F₁).1.2 = t₁.1.2 := by
      have htr : t₁.1.2 = s.1.2 := by
        rw [show t₁.1 = (twoChartMulZ0PowZ1Pow hglue m₀ 0 (D₁ - m₀) s).1 from
          hcast_val hdeg1.symm _, twoChartMulZ0PowZ1Pow_val]
        simp
      rw [htr]
      change Ideal.Quotient.mk I₁ (TauCeti.dehomogenize 1 (homogenizeAt 1 D₁ p₁)) = s.1.2
      rw [dehomogenize_homogenizeAt, hp₁]
    have hdiff_loc : chartLocHom I₀ ((twoChartEval hglue D₁ F₁).1.1 - t₁.1.1) = 0 := by
      have hrel := sub_eq_zero.mp (LinearMap.mem_ker.mp (twoChartEval hglue D₁ F₁ - t₁).2)
      have hsnd0 : (twoChartEval hglue D₁ F₁ - t₁).1.2 = 0 := sub_eq_zero.mpr ht1_snd
      rw [hsnd0, map_zero, map_zero, mul_zero] at hrel
      exact hrel
    have hkill : Ideal.Quotient.mk I₀ (MvPolynomial.X 0) ^ N₀ *
        ((twoChartEval hglue D₁ F₁).1.1 - t₁.1.1) = 0 := hN₀ _ hdiff_loc
    have htr_fst : t₁.1.1 = Ideal.Quotient.mk I₀ (MvPolynomial.X 0) ^ (D₁ - m₀) * s.1.1 := by
      rw [show t₁.1 = (twoChartMulZ0PowZ1Pow hglue m₀ 0 (D₁ - m₀) s).1 from
        hcast_val hdeg1.symm _]
      rfl
    apply Subtype.ext; apply Prod.ext
    · change Ideal.Quotient.mk I₀ (MvPolynomial.X 0) ^ (D₁ - m₀ + N₀) * s.1.1 =
        Ideal.Quotient.mk I₀
          (TauCeti.dehomogenize 0 (MvPolynomial.X 1 ^ N₀ * homogenizeAt 1 D₁ p₁))
      have hX1 : TauCeti.dehomogenize (R := k) (0 : Fin (r + 1))
          (MvPolynomial.X (1 : Fin (r + 1))) = MvPolynomial.X (0 : Fin r) := by
        rw [← zero_succAbove_zero (r := r), TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]
      rw [map_mul, map_pow, hX1, map_mul, map_pow]
      have heq := sub_eq_zero.mp (by rw [mul_sub] at hkill; exact hkill)
      rw [htr_fst, ← mul_assoc, ← pow_add, add_comm N₀] at heq
      exact heq.symm
    · change Ideal.Quotient.mk I₁ (MvPolynomial.X 0) ^ 0 * s.1.2 =
        Ideal.Quotient.mk I₁
          (TauCeti.dehomogenize 1 (MvPolynomial.X 1 ^ N₀ * homogenizeAt 1 D₁ p₁))
      simp [TauCeti.dehomogenize_X, hp₁]
  refine ⟨max (D₀ - m₀ + N₁) (D₁ - m₀ + N₀), ?_, ?_⟩
  · intro a b ha
    have ha' : D₀ - m₀ + N₁ ≤ a := (le_max_left _ _).trans ha
    let a' := a - (D₀ - m₀ + N₁)
    let G₀ : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k (m₀ + (D₀ - m₀ + N₁) + 0) :=
      ⟨MvPolynomial.X 0 ^ N₁ * F₀.1, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        have hh := ((MvPolynomial.isHomogeneous_X k (0 : Fin (r + 1))).pow N₁).mul
          ((MvPolynomial.mem_homogeneousSubmodule D₀ F₀.1).mp F₀.2)
        rwa [show 1 * N₁ + D₀ = m₀ + (D₀ - m₀ + N₁) + 0 by omega] at hh⟩
    refine ⟨⟨MvPolynomial.X 0 ^ a' * MvPolynomial.X 1 ^ b * G₀.1, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        have hh := (((MvPolynomial.isHomogeneous_X k (0 : Fin (r + 1))).pow a').mul
          ((MvPolynomial.isHomogeneous_X k (1 : Fin (r + 1))).pow b)).mul
          ((MvPolynomial.mem_homogeneousSubmodule _ G₀.1).mp G₀.2)
        rwa [show 1 * a' + 1 * b + (m₀ + (D₀ - m₀ + N₁) + 0) = m₀ + a + b by omega] at hh⟩, ?_⟩
    have hev := twoChartEval_mul_X0_pow_X1_pow hglue (a := a') (b := b) G₀
    rw [← h0_eq] at hev
    apply Subtype.ext; apply Prod.ext
    · have h1 := congrArg (fun x => x.1.1) hev
      rw [twoChartMulZ0PowZ1Pow_val, twoChartMulZ0PowZ1Pow_val] at h1
      rw [twoChartMulZ0PowZ1Pow_val]
      simpa using h1
    · have h2 := congrArg (fun x => x.1.2) hev
      simp only [twoChartMulZ0PowZ1Pow_val, ← mul_assoc, ← pow_add] at h2
      have hadd : a' + (D₀ - m₀ + N₁) = a := by omega
      simpa [twoChartMulZ0PowZ1Pow_val, hadd] using h2
  · intro a b hb
    have hb' : D₁ - m₀ + N₀ ≤ b := (le_max_right _ _).trans hb
    let b' := b - (D₁ - m₀ + N₀)
    let G₁ : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k (m₀ + 0 + (D₁ - m₀ + N₀)) :=
      ⟨MvPolynomial.X 1 ^ N₀ * F₁.1, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        have hh := ((MvPolynomial.isHomogeneous_X k (1 : Fin (r + 1))).pow N₀).mul
          ((MvPolynomial.mem_homogeneousSubmodule D₁ F₁.1).mp F₁.2)
        rwa [show 1 * N₀ + D₁ = m₀ + 0 + (D₁ - m₀ + N₀) by omega] at hh⟩
    refine ⟨⟨MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b' * G₁.1, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        have hh := (((MvPolynomial.isHomogeneous_X k (0 : Fin (r + 1))).pow a).mul
          ((MvPolynomial.isHomogeneous_X k (1 : Fin (r + 1))).pow b')).mul
          ((MvPolynomial.mem_homogeneousSubmodule _ G₁.1).mp G₁.2)
        rwa [show 1 * a + 1 * b' + (m₀ + 0 + (D₁ - m₀ + N₀)) = m₀ + a + b by omega] at hh⟩, ?_⟩
    have hev := twoChartEval_mul_X0_pow_X1_pow hglue (a := a) (b := b') G₁
    rw [← h1_eq] at hev
    apply Subtype.ext; apply Prod.ext
    · have h1 := congrArg (fun x => x.1.1) hev
      simp only [twoChartMulZ0PowZ1Pow_val, ← mul_assoc, ← pow_add] at h1
      have hadd : b' + (D₁ - m₀ + N₀) = b := by omega
      simpa [twoChartMulZ0PowZ1Pow_val, hadd] using h1
    · have h2 := congrArg (fun x => x.1.2) hev
      rw [twoChartMulZ0PowZ1Pow_val, twoChartMulZ0PowZ1Pow_val] at h2
      rw [twoChartMulZ0PowZ1Pow_val]
      simpa using h2

/-- Inductive Koszul expansion: if `twoChartCechDiff hglue m` is surjective for all `m ≥ M₀`, then
every section in `H⁰(M₀ + 1 + d)` is a sum of `Z₀^a Z₁^(d - a) t_a` with `t_a ∈ H⁰(M₀ + 1)`. -/
private lemma exists_twoChartTwistedH0_expand {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    {M₀ : ℕ} (hM₀ : ∀ m ≥ M₀, Function.Surjective (twoChartCechDiff hglue m))
    (d : ℕ) (s : TwoChartTwistedH0 hglue (M₀ + 1 + d)) :
    ∃ t : Fin (d + 1) → TwoChartTwistedH0 hglue (M₀ + 1),
      s.1 = ∑ a : Fin (d + 1),
        (twoChartMulZ0PowZ1Pow hglue (M₀ + 1) a.1 (d - a.1) (t a)).1 := by
  induction d with
  | zero =>
    refine ⟨fun _ => s, ?_⟩
    simp [twoChartMulZ0PowZ1Pow_val]
  | succ d ih =>
    have hsurj_d : Function.Surjective (twoChartCechDiff hglue (M₀ + d)) :=
      hM₀ (M₀ + d) (Nat.le_add_right M₀ d)
    have hdeg_s : M₀ + 1 + (d + 1) = (M₀ + d) + 2 := by omega
    obtain ⟨s₀, s₁, hs_eq⟩ := twoChartTwistedH0_koszul_surj hglue hsurj_d (hdeg_s ▸ s)
    have hdeg_prev : M₀ + d + 1 = M₀ + 1 + d := by omega
    obtain ⟨t₀, ht₀⟩ := ih (hdeg_prev ▸ s₀)
    obtain ⟨t₁, ht₁⟩ := ih (hdeg_prev ▸ s₁)
    refine ⟨fun a => (Fin.cons (α := fun _ => TwoChartTwistedH0 hglue (M₀ + 1)) 0 t₀ a) +
      (Fin.snoc (α := fun _ => TwoChartTwistedH0 hglue (M₀ + 1)) t₁ 0 a), ?_⟩
    have hcast_val : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : TwoChartTwistedH0 hglue m₁),
        (h ▸ x : TwoChartTwistedH0 hglue m₂).1 = x.1 := fun h x => by subst h; rfl
    have hs_val : s.1 =
        (s₀.1.1 + Ideal.Quotient.mk I₀ (MvPolynomial.X 0) * s₁.1.1,
         Ideal.Quotient.mk I₁ (MvPolynomial.X 0) * s₀.1.2 + s₁.1.2) := by
      have h1 := congrArg Subtype.val hs_eq
      rw [hcast_val hdeg_s s] at h1
      exact h1
    have hs₀_val : s₀.1 = (hdeg_prev ▸ s₀ : TwoChartTwistedH0 hglue (M₀ + 1 + d)).1 :=
      (hcast_val hdeg_prev s₀).symm
    have hs₁_val : s₁.1 = (hdeg_prev ▸ s₁ : TwoChartTwistedH0 hglue (M₀ + 1 + d)).1 :=
      (hcast_val hdeg_prev s₁).symm
    rw [hs_val, hs₀_val, hs₁_val, ht₀, ht₁]
    simp_rw [map_add, Submodule.coe_add]
    rw [Finset.sum_add_distrib]
    have hsum₀ : ∑ a : Fin (d + 2),
          (twoChartMulZ0PowZ1Pow hglue (M₀ + 1) a.1 (d + 1 - a.1)
            (Fin.cons (α := fun _ => TwoChartTwistedH0 hglue (M₀ + 1)) 0 t₀ a)).1 =
        ((∑ a : Fin (d + 1),
            (twoChartMulZ0PowZ1Pow hglue (M₀ + 1) a.1 (d - a.1) (t₀ a)).1).1,
         Ideal.Quotient.mk I₁ (MvPolynomial.X 0) *
           (∑ a : Fin (d + 1),
             (twoChartMulZ0PowZ1Pow hglue (M₀ + 1) a.1 (d - a.1) (t₀ a)).1).2) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, map_zero, ZeroMemClass.coe_zero, zero_add]
      apply Prod.ext
      · simp only [Prod.fst_sum, twoChartMulZ0PowZ1Pow_val]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsub : d + 1 - (a.succ : Fin (d + 2)).1 = d - a.1 := by simp
        rw [hsub]
      · simp only [Prod.snd_sum, twoChartMulZ0PowZ1Pow_val, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fin.val_succ, pow_succ', mul_assoc]
    have hsum₁ : ∑ a : Fin (d + 2),
          (twoChartMulZ0PowZ1Pow hglue (M₀ + 1) a.1 (d + 1 - a.1)
            (Fin.snoc (α := fun _ => TwoChartTwistedH0 hglue (M₀ + 1)) t₁ 0 a)).1 =
        (Ideal.Quotient.mk I₀ (MvPolynomial.X 0) *
           (∑ a : Fin (d + 1),
             (twoChartMulZ0PowZ1Pow hglue (M₀ + 1) a.1 (d - a.1) (t₁ a)).1).1,
         (∑ a : Fin (d + 1),
            (twoChartMulZ0PowZ1Pow hglue (M₀ + 1) a.1 (d - a.1) (t₁ a)).1).2) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, map_zero, ZeroMemClass.coe_zero, add_zero]
      apply Prod.ext
      · simp only [Prod.fst_sum, twoChartMulZ0PowZ1Pow_val, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsub : d + 1 - (a.castSucc : Fin (d + 2)).1 = (d - a.1) + 1 := by
          have := a.2; simp; omega
        rw [hsub, pow_succ', mul_assoc]
      · simp only [Prod.snd_sum, twoChartMulZ0PowZ1Pow_val]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp
    rw [hsum₀, hsum₁]
    rfl

/-- **Special-fiber Serre twisting surjectivity**: for all `m ≫ 0`, both `twoChartCechDiff hglue m`
and `twoChartEval hglue m` are surjective. -/
theorem exists_twoChartEval_surjective {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {I₀ I₁ : Ideal (MvPolynomial (Fin r) k)}
    (hglue :
      (I₀.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k)))).map
        (projChartOverlapEquiv k r).toRingHom =
      I₁.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))))
    (hfin₀ :
      ((Polynomial.aeval (R := k) (Ideal.Quotient.mk I₀ (MvPolynomial.X 0))).toRingHom).Finite)
    (hfin₁ :
      ((Polynomial.aeval (R := k) (Ideal.Quotient.mk I₁ (MvPolynomial.X 0))).toRingHom).Finite) :
    ∃ M₁ : ℕ, ∀ m ≥ M₁,
      Function.Surjective (twoChartCechDiff hglue m) ∧
      Function.Surjective (twoChartEval hglue m) := by
  classical
  obtain ⟨M₀, hM₀⟩ := exists_cechDiff_surjective hglue hfin₀
  obtain ⟨N₀, hN₀⟩ := exists_pow_kill_ker_chartLocHom I₀
  obtain ⟨N₁, hN₁⟩ := exists_pow_kill_ker_chartLocHom I₁
  have _ : Module.Finite k (TwoChartTwistedH0 hglue (M₀ + 1)) :=
    finiteDimensional_twoChartTwistedH0 hglue hfin₀ hfin₁ (M₀ + 1)
  obtain ⟨B, hB⟩ := Module.Finite.fg_top (R := k) (M := TwoChartTwistedH0 hglue (M₀ + 1))
  choose Ks hKs₀ hKs₁ using fun s =>
    exists_single_mul_mem_range_twoChartEval hglue hN₀ hN₁ (M₀ + 1) s
  let K : ℕ := B.sup Ks
  refine ⟨M₀ + 1 + 2 * K, fun m hm => ⟨hM₀ m (by omega), fun s => ?_⟩⟩
  let d := m - (M₀ + 1)
  have hm_eq : m = M₀ + 1 + d := by omega
  have hd_ge : 2 * K ≤ d := by omega
  obtain ⟨t, ht⟩ := exists_twoChartTwistedH0_expand hglue hM₀ d (hm_eq ▸ s)
  have hmem_range : ∀ a : Fin (d + 1),
      twoChartMulZ0PowZ1Pow hglue (M₀ + 1) a.1 (d - a.1) (t a) ∈
        LinearMap.range (twoChartEval hglue (M₀ + 1 + a.1 + (d - a.1))) := by
    intro a
    have hta : t a ∈ Submodule.span k (B : Set (TwoChartTwistedH0 hglue (M₀ + 1))) := by
      rw [hB]; trivial
    obtain ⟨c, _, hca⟩ := Submodule.mem_span_finset.mp hta
    rw [← hca, map_sum]
    refine Submodule.sum_mem _ fun u hu => ?_
    rw [LinearMap.map_smul]
    refine Submodule.smul_mem _ (c u) ?_
    have hKu : Ks u ≤ K := Finset.le_sup (f := Ks) hu
    have ha_le : a.1 ≤ d := Nat.lt_succ_iff.mp a.2
    by_cases hleft : K ≤ a.1
    · exact hKs₀ u a.1 (d - a.1) (hKu.trans hleft)
    · exact hKs₁ u a.1 (d - a.1) (hKu.trans (by omega))
  choose Fa hFa using hmem_range
  let G : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k m :=
    ⟨∑ a : Fin (d + 1), (Fa a).1, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => ?_
      have hdeg : M₀ + 1 + a.1 + (d - a.1) = m := by have := a.2; omega
      rw [← hdeg]
      exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp (Fa a).2⟩
  refine ⟨G, ?_⟩
  apply Subtype.ext
  have hcast_val : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : TwoChartTwistedH0 hglue m₁),
      (h ▸ x : TwoChartTwistedH0 hglue m₂).1 = x.1 := fun h x => by subst h; rfl
  have hs_val : s.1 = (hm_eq ▸ s : TwoChartTwistedH0 hglue (M₀ + 1 + d)).1 :=
    (hcast_val hm_eq s).symm
  rw [hs_val, ht]
  change (Ideal.Quotient.mk I₀ (TauCeti.dehomogenize 0 (∑ a : Fin (d + 1), (Fa a).1)),
    Ideal.Quotient.mk I₁ (TauCeti.dehomogenize 1 (∑ a : Fin (d + 1), (Fa a).1))) = _
  simp only [map_sum]
  apply Prod.ext
  · simp only [Prod.fst_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrArg (fun x => x.1.1) (hFa a)
  · simp only [Prod.snd_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrArg (fun x => x.1.2) (hFa a)

end SpecialFiberTwisted

end TauCeti.AlgebraicGeometry.BrillNoetherModuli
