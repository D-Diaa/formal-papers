module

public import PaperLib.AlgebraicGeometry.Arakelov.Divisor.Degree
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import TauCeti.NumberTheory.Height.Arakelov.Basic

import Mathlib.Algebra.Order.Hom.Lattice
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Principal Arakelov Divisors, Product Formula, and Euclidean Tuple Divisors

Over a number field $K$, this module defines the principal Arakelov divisor homomorphism
$\widehat{\mathrm{div}} : K^\times \to \mathrm{Div}_{\mathrm{Ar}}(K)$ sending $f \in K^\times$
to $(\mathrm{div}(f \mathcal{O}_K), w \mapsto -\log\lvert f \rvert_w)$, proves product-formula
degree vanishing $\widehat{\deg}(\widehat{\mathrm{div}}(f)) = 0$ and the torsion kernel
characterization $\ker(\widehat{\mathrm{div}}) = \mu(K)$, establishes the effectivity criterion
for nonzero global sections together with negative-degree vanishing and degree-zero rigidity, and
introduces Euclidean tuple envelope divisors $D_{\mathrm{Euc}}(y)$ realizing the relative
logarithmic Euclidean projective height `TauCeti.arakelovLogHeight`.

## Main declarations

- `NumberField.ArakelovDivisor.principalDivisor`,
  `NumberField.ArakelovDivisor.principalDivisorAddHom`,
  `NumberField.ArakelovDivisor.degree_principalDivisor`,
  `NumberField.ArakelovDivisor.principalDivisor_eq_zero_iff`,
  `NumberField.ArakelovDivisor.principalDivisor_eq_zero_iff_mem_torsion`: principal Arakelov
  divisors, product-formula degree vanishing, and root-of-unity kernel characterization.
- `NumberField.ArakelovDivisor.coe_mem_globalSections_iff`,
  `NumberField.ArakelovDivisor.globalSections_eq_singleton_zero_of_degree_neg`,
  `NumberField.ArakelovDivisor.eq_neg_principalDivisor_of_degree_eq_zero`: effectivity criterion
  for nonzero global sections, negative-degree vanishing, and degree-zero rigidity.
- `NumberField.ArakelovDivisor.coordFractionalIdeal`,
  `NumberField.ArakelovDivisor.euclideanDivisor`,
  `NumberField.ArakelovDivisor.degree_euclideanDivisor`,
  `NumberField.ArakelovDivisor.euclideanDivisor_smul`: Euclidean tuple envelope divisors, exact
  identification with `TauCeti.arakelovLogHeight`, and scalar equivariance.
-/

@[expose] public section

open IsDedekindDomain NumberField
open scoped nonZeroDivisors

namespace NumberField

namespace ArakelovDivisor

section PrincipalDivisor

variable {K : Type*} [Field K] [NumberField K]

/-- The principal Arakelov divisor $\widehat{\mathrm{div}}(f) \in \mathrm{Div}_{\mathrm{Ar}}(K)$
of a nonzero element $f \in K^\times$, with finite part $\mathfrak{p} \mapsto
\mathrm{ord}_{\mathfrak{p}}(f \mathcal{O}_K)$ and archimedean part
$w \mapsto -\log \lvert f \rvert_w$. -/
noncomputable def principalDivisor (f : Kˣ) : ArakelovDivisor K where
  finPart := Finsupp.ofSupportFinite
    (fun p ↦ FractionalIdeal.count K p (toPrincipalIdeal (𝓞 K) K f : FractionalIdeal (𝓞 K)⁰ K))
    (Filter.eventually_cofinite.mp
      (FractionalIdeal.finite_factors (toPrincipalIdeal (𝓞 K) K f : FractionalIdeal (𝓞 K)⁰ K)))
  infPart w := -Real.log (w (f : K))

/-- Definitional formula for the principal Arakelov divisor `principalDivisor f`. -/
lemma principalDivisor_def (f : Kˣ) :
    principalDivisor f =
      ⟨Finsupp.ofSupportFinite
        (fun p ↦ FractionalIdeal.count K p (toPrincipalIdeal (𝓞 K) K f : FractionalIdeal (𝓞 K)⁰ K))
        (Filter.eventually_cofinite.mp
          (FractionalIdeal.finite_factors (toPrincipalIdeal (𝓞 K) K f : FractionalIdeal (𝓞 K)⁰ K))),
        fun w ↦ -Real.log (w (f : K))⟩ := rfl

/-- At a height-one prime $\mathfrak{p}$, `(principalDivisor f).finPart` evaluates to
$\mathrm{ord}_{\mathfrak{p}}(f\mathcal{O}_K)$. -/
@[simp, grind =] lemma principalDivisor_finPart_apply (f : Kˣ) (p : HeightOneSpectrum (𝓞 K)) :
    (principalDivisor f).finPart p =
      FractionalIdeal.count K p (toPrincipalIdeal (𝓞 K) K f : FractionalIdeal (𝓞 K)⁰ K) := rfl

/-- At an infinite place `w`, `(principalDivisor f).infPart w = -Real.log (w f)`. -/
@[simp, grind =] lemma principalDivisor_infPart_apply (f : Kˣ) (w : InfinitePlace K) :
    (principalDivisor f).infPart w = -Real.log (w (f : K)) := rfl

/-- The principal Arakelov divisor of $1 \in K^\times$ is $0$. -/
@[simp, grind =] theorem principalDivisor_one : principalDivisor (1 : Kˣ) = 0 := by
  ext p <;> simp [FractionalIdeal.count_one]

/-- Additivity $\widehat{\mathrm{div}}(f g) = \widehat{\mathrm{div}}(f) +
\widehat{\mathrm{div}}(g)$ of principal Arakelov divisors. -/
theorem principalDivisor_mul (f g : Kˣ) :
    principalDivisor (f * g) = principalDivisor f + principalDivisor g := by
  ext p
  · simp only [principalDivisor_finPart_apply, add_finPart, Finsupp.coe_add, Pi.add_apply,
      map_mul, Units.val_mul]
    exact FractionalIdeal.count_mul K p (Units.ne_zero _) (Units.ne_zero _)
  · simp only [principalDivisor_infPart_apply, add_infPart, Pi.add_apply, Units.val_mul, map_mul]
    rw [Real.log_mul (InfinitePlace.pos_iff.mpr f.ne_zero).ne'
      (InfinitePlace.pos_iff.mpr g.ne_zero).ne']; ring

/-- The bundled group homomorphism $\widehat{\mathrm{div}} : \mathrm{Additive}(K^\times) \to
\mathrm{Div}_{\mathrm{Ar}}(K)$. -/
noncomputable def principalDivisorAddHom : Additive Kˣ →+ ArakelovDivisor K where
  toFun u := principalDivisor (Additive.toMul u)
  map_zero' := principalDivisor_one
  map_add' u v := principalDivisor_mul (Additive.toMul u) (Additive.toMul v)

/-- Evaluation formula for the bundled homomorphism `principalDivisorAddHom`. -/
@[simp, grind =] lemma principalDivisorAddHom_apply (u : Additive Kˣ) :
    principalDivisorAddHom u = principalDivisor (Additive.toMul u) := rfl

/-- Inversion identity $\widehat{\mathrm{div}}(f^{-1}) = -\widehat{\mathrm{div}}(f)$. -/
theorem principalDivisor_inv (f : Kˣ) : principalDivisor f⁻¹ = -principalDivisor f :=
  map_neg principalDivisorAddHom (Additive.ofMul f)

/-- Integer power identity $\widehat{\mathrm{div}}(f^n) = n \cdot \widehat{\mathrm{div}}(f)$. -/
theorem principalDivisor_zpow (f : Kˣ) (n : ℤ) :
    principalDivisor (f ^ n) = n • principalDivisor f :=
  map_zsmul principalDivisorAddHom n (Additive.ofMul f)

/-- For $f \in K^\times$, $\mathcal{O}_K(\widehat{\mathrm{div}}(f)) = (f \mathcal{O}_K)^{-1}$. -/
@[simp, grind =] theorem fractionalIdeal_principalDivisor (f : Kˣ) :
    (principalDivisor f).fractionalIdeal = (toPrincipalIdeal (𝓞 K) K f)⁻¹ :=
  FractionalIdeal.units_ext_count fun p ↦ by
    rw [count_fractionalIdeal, principalDivisor_finPart_apply, Units.val_inv_eq_inv_val,
      FractionalIdeal.count_inv]

/-- Underlying fractional ideal identity $\mathcal{O}_K(\widehat{\mathrm{div}}(f)) =
f^{-1}\mathcal{O}_K$. -/
theorem coe_fractionalIdeal_principalDivisor (f : Kˣ) :
    ((principalDivisor f).fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((f⁻¹ : Kˣ) : K) := by
  rw [fractionalIdeal_principalDivisor, ← map_inv, coe_toPrincipalIdeal]

/-- Archimedean metric of a principal divisor:
$\lVert g \rVert_{\widehat{\mathrm{div}}(f), w} = \lvert f g \rvert_w$. -/
@[simp, grind =] theorem archNormAt_principalDivisor (f : Kˣ) (w : InfinitePlace K) (g : K) :
    (principalDivisor f).archNormAt w g = w ((f : K) * g) := by
  rw [archNormAt_def, principalDivisor_infPart_apply, neg_neg,
    Real.exp_log (InfinitePlace.pos_iff.mpr f.ne_zero), map_mul, mul_comm]

/-- Product-formula vanishing: every principal Arakelov divisor has Arakelov degree zero. -/
@[simp, grind =] theorem degree_principalDivisor (f : Kˣ) : (principalDivisor f).degree = 0 := by
  have hf : (f : K) ≠ 0 := f.ne_zero
  have hinf_pos : 0 < ∏ w : InfinitePlace K, w (f : K) ^ w.mult :=
    Finset.prod_pos fun w _ ↦ pow_pos (InfinitePlace.pos_iff.mpr hf) _
  have hfin_pos : 0 < ∏ᶠ v : FinitePlace K, v (f : K) := by
    classical
    rw [finprod_eq_prod _ (FinitePlace.hasFiniteMulSupport hf)]
    exact Finset.prod_pos fun _ _ ↦ FinitePlace.pos_iff.mpr hf
  have hlog := congrArg Real.log (NumberField.prod_abs_eq_one hf)
  rw [Real.log_one, Real.log_mul hinf_pos.ne' hfin_pos.ne',
    Real.log_prod fun w _ ↦ (pow_pos (InfinitePlace.pos_iff.mpr hf) _).ne'] at hlog
  have hlog_inf : (∑ w : InfinitePlace K, Real.log (w (f : K) ^ w.mult)) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (f : K)) :=
    Finset.sum_congr rfl fun w _ ↦ Real.log_pow _ _
  have hlog_fin : Real.log (∏ᶠ v : FinitePlace K, v (f : K)) =
      -(principalDivisor f).finPart.sum
        fun p n ↦ (n : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ) := by
    rw [← FinitePlace.finprod_comp_mk]
    have hsupp : Function.HasFiniteMulSupport
        (fun p : HeightOneSpectrum (𝓞 K) ↦ FinitePlace.mk p (f : K)) :=
      (FinitePlace.hasFiniteMulSupport hf).preimage
        FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
    classical
    let S := hsupp.toFinset ∪ (principalDivisor f).finPart.support
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)
        (fun p hp ↦ Finset.mem_union_left _ (hsupp.mem_toFinset.mpr hp)),
      Real.log_prod (fun _ _ ↦ (FinitePlace.pos_iff.mpr hf).ne'),
      Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun _ _ ↦ by simp),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [principalDivisor_finPart_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.log_adicAbv,
      FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation]
    push_cast; ring
  rw [hlog_inf, hlog_fin] at hlog
  have hdeg : (principalDivisor f).degree =
      ((principalDivisor f).finPart.sum
        fun p n ↦ (n : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ)) -
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (f : K)) := by
    simp [degree_apply, sub_eq_add_neg, Finset.sum_neg_distrib]
  linarith

/-- Torsion-unit characterization of $\ker(\widehat{\mathrm{div}})$: $\widehat{\mathrm{div}}(f) = 0$
if and only if $f$ arises from a torsion unit $u \in \mu(\mathcal{O}_K)$. -/
theorem principalDivisor_eq_zero_iff_mem_torsion (f : Kˣ) :
    principalDivisor f = 0 ↔
      ∃ u : (𝓞 K)ˣ, u ∈ NumberField.Units.torsion K ∧ (u : K) = (f : K) := by
  constructor
  · intro h0
    have hprin : (toPrincipalIdeal (𝓞 K) K f : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
      rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K
        (Units.ne_zero (toPrincipalIdeal (𝓞 K) K f))]
      refine finprod_eq_one_of_forall_eq_one fun p ↦ ?_
      have hp : (principalDivisor f).finPart p = 0 := by rw [h0]; simp
      rw [principalDivisor_finPart_apply] at hp; rw [hp, zpow_zero]
    have hf_mem : (f : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← hprin, coe_toPrincipalIdeal]; exact FractionalIdeal.mem_spanSingleton_self _ _
    have hfinv_mem : ((f⁻¹ : Kˣ) : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      have hprin_inv : (toPrincipalIdeal (𝓞 K) K f⁻¹ : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
        rw [map_inv, Units.val_inv_eq_inv_val, hprin, inv_one]
      rw [← hprin_inv, coe_toPrincipalIdeal]; exact FractionalIdeal.mem_spanSingleton_self _ _
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hf_mem
    obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hfinv_mem
    have hab : a * b = 1 := IsFractionRing.injective (𝓞 K) K
      (by rw [map_mul, map_one, ha, hb, Units.mul_inv])
    refine ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, (NumberField.Units.mem_torsion K).mpr fun w ↦ ?_, ha⟩
    have hw_pos : 0 < w (f : K) := InfinitePlace.pos_iff.mpr f.ne_zero
    have hw_log : Real.log (w (f : K)) = 0 := by
      have hw0 : (principalDivisor f).infPart w = 0 := by rw [h0]; simp
      simpa using hw0
    exact ha.symm ▸ ((Real.log_eq_zero.mp hw_log).resolve_left hw_pos.ne' |>.resolve_right
      (by linarith))
  · rintro ⟨u, hu_tors, hu_eq⟩
    have hf_span : (toPrincipalIdeal (𝓞 K) K f : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
      rw [coe_toPrincipalIdeal, ← hu_eq]
      refine le_antisymm
        (FractionalIdeal.spanSingleton_le_iff_mem.mpr
          ((FractionalIdeal.mem_one_iff (𝓞 K)⁰).mpr ⟨u, rfl⟩)) fun x hx ↦ ?_
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hx
      refine (FractionalIdeal.mem_spanSingleton (𝓞 K)⁰).mpr ⟨r * ↑u⁻¹, ?_⟩
      rw [Algebra.smul_def, map_mul, mul_assoc]
      have huinv : algebraMap (𝓞 K) K ↑u⁻¹ * (u : K) = 1 := by
        change ((u⁻¹ * u : (𝓞 K)ˣ) : K) = 1; simp
      rw [huinv, mul_one]
    ext p
    · rw [principalDivisor_finPart_apply, hf_span, FractionalIdeal.count_one, zero_finPart,
        Finsupp.coe_zero, Pi.zero_apply]
    · rw [principalDivisor_infPart_apply, ← hu_eq, (NumberField.Units.mem_torsion K).mp hu_tors p,
        Real.log_one, neg_zero, zero_infPart, Pi.zero_apply]

/-- Root-of-unity kernel characterization: $\widehat{\mathrm{div}}(f) = 0$ if and only if $f$ has
finite multiplicative order in $K^\times$. -/
theorem principalDivisor_eq_zero_iff (f : Kˣ) :
    principalDivisor f = 0 ↔ IsOfFinOrder f := by
  constructor
  · intro h
    obtain ⟨u, hu, hu_eq⟩ := (principalDivisor_eq_zero_iff_mem_torsion f).mp h
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one] at hu
    obtain ⟨n, hn, hun⟩ := hu
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, ← hu_eq, ← NumberField.Units.coe_pow, hun,
      NumberField.Units.coe_one, Units.val_one]
  · intro hf
    obtain ⟨n, hn, hfn⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
    have hnsmul : (n : ℤ) • principalDivisor f = 0 := by
      rw [← principalDivisor_zpow, zpow_natCast, hfn, principalDivisor_one]
    ext p
    · have hp := congrArg (fun D ↦ D.finPart p) hnsmul
      simp only [zsmul_finPart, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, zero_finPart,
        Finsupp.coe_zero, Pi.zero_apply] at hp
      exact (mul_eq_zero.mp hp).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    · have hw := congrArg (fun D ↦ D.infPart p) hnsmul
      simp only [zsmul_infPart, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast, zero_infPart,
        Pi.zero_apply] at hw
      exact (mul_eq_zero.mp hw).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- Nonzero global section criterion: for $f \in K^\times$, $f \in H^0_{\mathrm{Ar}}(D)$ if and
only if $\widehat{\mathrm{div}}(f) + D \ge 0$. -/
theorem coe_mem_globalSections_iff (D : ArakelovDivisor K) (f : Kˣ) :
    (f : K) ∈ D.globalSections ↔ 0 ≤ principalDivisor f + D := by
  rw [mem_globalSections, coe_mem_fractionalIdeal_iff, le_def]
  refine and_congr (forall_congr' fun _ ↦ by simp) (forall_congr' fun w ↦ ?_)
  rw [archNormAt_def, zero_infPart, Pi.zero_apply, add_infPart, Pi.add_apply,
    principalDivisor_infPart_apply]
  have hw_pos : 0 < w (f : K) := InfinitePlace.pos_iff.mpr f.ne_zero
  constructor
  · intro hle
    have hwf : w (f : K) ≤ Real.exp (D.infPart w) := by
      simpa [mul_assoc, ← Real.exp_add] using
        mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (D.infPart w))
    have hlog := (Real.log_le_log_iff hw_pos (Real.exp_pos _)).mpr hwf
    rw [Real.log_exp] at hlog; linarith
  · intro hge
    have hwf : w (f : K) ≤ Real.exp (D.infPart w) :=
      Real.exp_log hw_pos ▸ Real.exp_le_exp.mpr (by linarith)
    simpa [← Real.exp_add] using mul_le_mul_of_nonneg_right hwf (Real.exp_nonneg (-D.infPart w))

/-- Negative-degree vanishing: if $\widehat{\deg}(D) < 0$, then $H^0_{\mathrm{Ar}}(D) = \{0\}$. -/
theorem globalSections_eq_singleton_zero_of_degree_neg {D : ArakelovDivisor K}
    (h : D.degree < 0) : D.globalSections = {0} := by
  ext f; rw [Set.mem_singleton_iff]
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf ▸ zero_mem_globalSections D⟩
  by_contra hf0
  have hdeg := degree_mono ((coe_mem_globalSections_iff D (Units.mk0 f hf0)).mp hf)
  rw [map_zero, map_add, degree_principalDivisor, zero_add] at hdeg; linarith

/-- Degree-zero rigidity: if $\widehat{\deg}(D) = 0$ and $f \in H^0_{\mathrm{Ar}}(D) \setminus
\{0\}$, then $D = -\widehat{\mathrm{div}}(f)$. -/
theorem eq_neg_principalDivisor_of_degree_eq_zero {D : ArakelovDivisor K}
    (hdeg : D.degree = 0) {f : Kˣ} (hf : (f : K) ∈ D.globalSections) :
    D = -principalDivisor f := by
  have heff := (coe_mem_globalSections_iff D f).mp hf
  have hsum_deg : (principalDivisor f + D).degree = 0 := by
    rw [map_add, degree_principalDivisor, zero_add, hdeg]
  exact eq_neg_of_add_eq_zero_right (eq_zero_of_isEffective_of_degree_eq_zero heff hsum_deg)

end PrincipalDivisor

section EuclideanDivisor

variable {K : Type*} [Field K] [NumberField K]

/-- The nonzero invertible coordinate fractional ideal $\sum_{i \in \iota} y_i \mathcal{O}_K$
generated over $\mathcal{O}_K$ by a nonzero finite tuple $y : \iota \to K$. -/
noncomputable def coordFractionalIdeal {ι : Type*} [Finite ι] {y : ι → K} (hy : y ≠ 0) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  let _ := Fintype.ofFinite ι
  Units.mk0 (FractionalIdeal.spanFinset (𝓞 K) Finset.univ y)
    (by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      exact FractionalIdeal.spanFinset_ne_zero.mpr ⟨i, Finset.mem_univ i, hi⟩)

/-- As an $\mathcal{O}_K$-submodule of $K$, `coordFractionalIdeal hy` is the span of
`Set.range y`. -/
@[simp] lemma coe_coordFractionalIdeal {ι : Type*} [Finite ι] {y : ι → K} (hy : y ≠ 0) :
    ((coordFractionalIdeal hy : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) =
      Submodule.span (𝓞 K) (Set.range y) := by
  let _ := Fintype.ofFinite ι
  change (FractionalIdeal.spanFinset (𝓞 K) Finset.univ y : Submodule (𝓞 K) K) = _
  rw [FractionalIdeal.coeToSubmodule_spanFinset, Finset.coe_univ, Set.image_univ]

/-- Membership in `coordFractionalIdeal hy` is equivalent to membership in the
$\mathcal{O}_K$-span of `Set.range y`. -/
lemma mem_coordFractionalIdeal_iff {ι : Type*} [Finite ι] {y : ι → K} (hy : y ≠ 0) {x : K} :
    x ∈ (coordFractionalIdeal hy : FractionalIdeal (𝓞 K)⁰ K) ↔
      x ∈ Submodule.span (𝓞 K) (Set.range y) := by
  rw [← FractionalIdeal.mem_coeToSubmodule, coe_coordFractionalIdeal]

/-- The Euclidean Arakelov divisor $D_{\mathrm{Euc}}(y)$ of a nonzero finite tuple $y \in K^\iota
\setminus \{0\}$, with $\mathcal{O}_K(D_{\mathrm{Euc}}(y)) = \sum_i y_i \mathcal{O}_K$ and
archimedean part $w \mapsto \frac{1}{2}\log(\sum_i \lvert y_i \rvert_w^2)$. -/
noncomputable def euclideanDivisor {ι : Type*} [Finite ι] {y : ι → K} (hy : y ≠ 0) :
    ArakelovDivisor K where
  finPart := (ofFractionalIdeal (coordFractionalIdeal hy)).finPart
  infPart w :=
    let _ := Fintype.ofFinite ι
    (1 / 2 : ℝ) * Real.log (∑ i, w (y i) ^ 2)

/-- Definitional formula for the Euclidean tuple divisor `euclideanDivisor hy`. -/
lemma euclideanDivisor_def {ι : Type*} [Finite ι] {y : ι → K} (hy : y ≠ 0) :
    euclideanDivisor hy =
      ⟨(ofFractionalIdeal (coordFractionalIdeal hy)).finPart,
        fun w ↦
          let _ := Fintype.ofFinite ι
          (1 / 2 : ℝ) * Real.log (∑ i, w (y i) ^ 2)⟩ := rfl

/-- The invertible fractional ideal associated to $D_{\mathrm{Euc}}(y)$ is the coordinate
fractional ideal $\sum_i y_i \mathcal{O}_K$. -/
@[simp, grind =] theorem fractionalIdeal_euclideanDivisor {ι : Type*} [Finite ι] {y : ι → K}
    (hy : y ≠ 0) :
    (euclideanDivisor hy).fractionalIdeal = coordFractionalIdeal hy :=
  fractionalIdeal_ofFractionalIdeal (coordFractionalIdeal hy)

/-- At a height-one prime `p`, `(euclideanDivisor hy).finPart p` is the negated `p`-adic order
of `coordFractionalIdeal hy`. -/
@[simp, grind =] lemma euclideanDivisor_finPart_apply {ι : Type*} [Finite ι] {y : ι → K}
    (hy : y ≠ 0) (p : HeightOneSpectrum (𝓞 K)) :
    (euclideanDivisor hy).finPart p =
      -FractionalIdeal.count K p (coordFractionalIdeal hy : FractionalIdeal (𝓞 K)⁰ K) := rfl

/-- At an infinite place `w`, `(euclideanDivisor hy).infPart w` is
$\frac{1}{2}\log(\sum_i \lvert y_i \rvert_w^2)$. -/
@[simp, grind =] lemma euclideanDivisor_infPart_apply {ι : Type*} [Finite ι] {y : ι → K}
    (hy : y ≠ 0) (w : InfinitePlace K) :
    (euclideanDivisor hy).infPart w =
      (let _ := Fintype.ofFinite ι; (1 / 2 : ℝ) * Real.log (∑ i, w (y i) ^ 2)) := rfl

/-- Valuation of the coordinate fractional ideal: $\mathrm{ord}_{\mathfrak{p}}(\sum_i y_i
\mathcal{O}_K) = \min_{i : y_i \ne 0} \mathrm{ord}_{\mathfrak{p}}(y_i)$. -/
theorem count_coordFractionalIdeal_eq_ciInf {ι : Type*} [Finite ι] {y : ι → K} (hy : y ≠ 0)
    (p : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K p (coordFractionalIdeal hy : FractionalIdeal (𝓞 K)⁰ K) =
      ⨅ i : {i : ι // y i ≠ 0},
        (principalDivisor (Units.mk0 (y i.1) i.2)).finPart p := by
  have : Nonempty {i : ι // y i ≠ 0} := nonempty_subtype.mpr (Function.ne_iff.mp hy)
  apply le_antisymm
  · refine le_ciInf fun i ↦ ?_
    rw [principalDivisor_finPart_apply]
    apply FractionalIdeal.count_mono K p (Units.ne_zero _)
    rw [coe_toPrincipalIdeal, FractionalIdeal.spanSingleton_le_iff_mem,
      mem_coordFractionalIdeal_iff]
    exact Submodule.subset_span (Set.mem_range_self i.1)
  · set m := ⨅ i : {i : ι // y i ≠ 0}, (principalDivisor (Units.mk0 (y i.1) i.2)).finPart p
    by_contra! hm
    set n := FractionalIdeal.count K p (coordFractionalIdeal hy : FractionalIdeal (𝓞 K)⁰ K)
    have hy_val : ∀ j : ι, p.valuation K (y j) ≤ WithZero.exp (-m) := fun j ↦ by
      by_cases hj : y j = 0
      · simp [hj]
      · have hle : m ≤ (principalDivisor (Units.mk0 (y j) hj)).finPart p :=
          ciInf_le (Finite.bddBelow_range _) (⟨j, hj⟩ : {i : ι // y i ≠ 0})
        rw [principalDivisor_finPart_apply,
          FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation, Units.val_mk0] at hle
        exact WithZero.le_exp_of_log_le (by omega)
    have hspan_val : ∀ x ∈ (coordFractionalIdeal hy : FractionalIdeal (𝓞 K)⁰ K),
        p.valuation K x ≤ WithZero.exp (-m) := fun x hx ↦
      Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ hy_val j) (by simp)
        (fun a b _ _ ha hb ↦ ((p.valuation K).map_add a b).trans (max_le ha hb))
        (fun r a _ ha ↦ by
          rw [Algebra.smul_def, map_mul]
          exact (mul_le_mul' (p.valuation_le_one r) ha).trans_eq (one_mul _))
        ((mem_coordFractionalIdeal_iff hy).mp hx)
    obtain ⟨a, J, ha0, haJ⟩ := FractionalIdeal.exists_eq_spanSingleton_mul
      (coordFractionalIdeal hy : FractionalIdeal (𝓞 K)⁰ K)
    have hJ0 : J ≠ 0 := FractionalIdeal.ideal_factor_ne_zero (Units.ne_zero _) haJ
    have hn_eq := FractionalIdeal.count_well_defined K p (Units.ne_zero _) haJ
    set cJ := (Associates.mk p.asIdeal).count (Associates.mk J).factors
    set ca := (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {a})).factors
    have hnn : 0 ≤ m + ca := by omega
    have hJ_le : J ≤ p.asIdeal ^ (m + ca).toNat := fun j hj ↦ by
      by_cases hj0 : j = 0
      · simp [hj0]
      · rw [← p.intValuation_le_pow_iff_mem]
        have ha_mem : (algebraMap (𝓞 K) K a)⁻¹ * algebraMap (𝓞 K) K j ∈
            (coordFractionalIdeal hy : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [haJ]
          exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
            ((FractionalIdeal.mem_coeIdeal (S := (𝓞 K)⁰)).mpr ⟨j, hj, rfl⟩)
        have hv := hspan_val _ ha_mem
        have haK0 : algebraMap (𝓞 K) K a ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha0
        have hva : p.valuation K (algebraMap (𝓞 K) K a) = WithZero.exp (-(ca : ℤ)) := by
          have hc := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K p
            (Units.mk0 (algebraMap (𝓞 K) K a) haK0)
          rw [coe_toPrincipalIdeal, Units.val_mk0, ← FractionalIdeal.coeIdeal_span_singleton,
            FractionalIdeal.count_coeIdeal K p (by simpa [Ideal.span_singleton_eq_bot] using ha0)]
              at hc
          rw [← WithZero.exp_log ((p.valuation K).ne_zero_iff.mpr haK0)]; congr 1; omega
        rw [map_mul, map_inv₀, hva, ← WithZero.exp_neg, neg_neg, p.valuation_of_algebraMap] at hv
        have hmul := mul_le_mul_right hv (WithZero.exp (-(ca : ℤ)))
        rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
          ← WithZero.exp_add] at hmul
        change p.intValuation j ≤ WithZero.exp (-((m + ca).toNat : ℤ))
        rw [Int.toNat_of_nonneg hnn]
        convert hmul using 2; ring
    have hcJ_ge := (p.le_count_associates_iff_le_pow hJ0 (m + ca).toNat).mpr hJ_le
    omega

/-- Valuation characterization of the finite part of $D_{\mathrm{Euc}}(y)$:
$D_{\mathrm{Euc}}(y)_{\mathrm{fin}}(\mathfrak{p}) = -\min_{i : y_i \ne 0}
\mathrm{ord}_{\mathfrak{p}}(y_i)$. -/
theorem euclideanDivisor_finPart_eq_neg_ciInf {ι : Type*} [Finite ι] {y : ι → K} (hy : y ≠ 0)
    (p : HeightOneSpectrum (𝓞 K)) :
    (euclideanDivisor hy).finPart p =
      -⨅ i : {i : ι // y i ≠ 0}, (principalDivisor (Units.mk0 (y i.1) i.2)).finPart p := by
  rw [euclideanDivisor_finPart_apply, count_coordFractionalIdeal_eq_ciInf]

/-- Local place-sum formula for the Arakelov degree of the Euclidean tuple divisor
$D_{\mathrm{Euc}}(y)$. -/
theorem degree_euclideanDivisor_eq_sum {ι : Type*} [Finite ι] {y : ι → K} (hy : y ≠ 0) :
    (euclideanDivisor hy).degree =
      let _ := Fintype.ofFinite ι
      (∑ w : InfinitePlace K, ((w.mult : ℝ) / 2) * Real.log (∑ i, w (y i) ^ 2)) +
        ∑ᶠ v : FinitePlace K, Real.log (⨆ i, v (y i)) := by
  let _ := Fintype.ofFinite ι
  have : Nonempty {i : ι // y i ≠ 0} := nonempty_subtype.mpr (Function.ne_iff.mp hy)
  have hterm : ∀ p : HeightOneSpectrum (𝓞 K),
      ((euclideanDivisor hy).finPart p : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ) =
        Real.log (⨆ i : ι, FinitePlace.mk p (y i)) := fun p ↦ by
    rw [euclideanDivisor_finPart_eq_neg_ciInf, Finite.iSup_eq_iSup_subtype hy]
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i : {i : ι // y i ≠ 0} ↦
      -(principalDivisor (Units.mk0 (y i.1) i.2)).finPart p
    have hciInf : (⨅ i : {i : ι // y i ≠ 0},
        (principalDivisor (Units.mk0 (y i.1) i.2)).finPart p) =
        (principalDivisor (Units.mk0 (y i₀.1) i₀.2)).finPart p :=
      le_antisymm (ciInf_le (Finite.bddBelow_range _) i₀)
        (le_ciInf fun i ↦ by have := hi₀ i; omega)
    have hlog_pos : 0 < Real.log (Ideal.absNorm p.asIdeal : ℝ) :=
      Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p)
    have hli : ∀ j : {i : ι // y i ≠ 0},
        Real.log (FinitePlace.mk p (y j.1)) =
          -((principalDivisor (Units.mk0 (y j.1) j.2)).finPart p : ℝ) *
            Real.log (Ideal.absNorm p.asIdeal : ℝ) := fun j ↦ by
      rw [principalDivisor_finPart_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding,
        NumberField.HeightOneSpectrum.log_adicAbv,
        FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation, Units.val_mk0]
      push_cast; ring
    have hciSup : (⨆ i : {i : ι // y i ≠ 0}, FinitePlace.mk p (y i.1)) =
        FinitePlace.mk p (y i₀.1) := by
      refine le_antisymm (ciSup_le fun i ↦ ?_) (Finite.le_ciSup_of_le i₀ le_rfl)
      rw [← Real.log_le_log_iff (FinitePlace.pos_iff.mpr i.2) (FinitePlace.pos_iff.mpr i₀.2),
        hli i, hli i₀]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi₀ i) hlog_pos.le
    rw [hciInf, hciSup, hli i₀, Int.cast_neg]
  have hfin_sum : ((euclideanDivisor hy).finPart.sum
      fun p n ↦ (n : ℝ) * Real.log (Ideal.absNorm p.asIdeal : ℝ)) =
      ∑ᶠ v : FinitePlace K, Real.log (⨆ i, v (y i)) := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    have hsupp : Function.HasFiniteSupport
        (fun p : HeightOneSpectrum (𝓞 K) ↦
          Real.log (⨆ i : ι, FinitePlace.equivHeightOneSpectrum.symm p (y i))) :=
      ((FinitePlace.hasFiniteMulSupport_iSup hy).preimage
        FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun p hp h1 ↦
          hp (by simpa using congrArg Real.log h1)
    classical
    let S := hsupp.toFinset ∪ (euclideanDivisor hy).finPart.support
    rw [finsum_eq_sum_of_support_subset _ (s := S)
        (fun p hp ↦ Finset.mem_union_left _ (hsupp.mem_toFinset.mpr hp)),
      Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun _ _ ↦ by simp)]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simpa [FinitePlace.equivHeightOneSpectrum_symm_apply] using hterm p
  have hinf_sum : (∑ w : InfinitePlace K, (w.mult : ℝ) * (euclideanDivisor hy).infPart w) =
      ∑ w : InfinitePlace K, ((w.mult : ℝ) / 2) * Real.log (∑ i, w (y i) ^ 2) :=
    Finset.sum_congr rfl fun w _ ↦ by rw [euclideanDivisor_infPart_apply]; ring
  rw [degree_apply, hfin_sum, hinf_sum, add_comm]

/-- Height identity: the Arakelov degree of $D_{\mathrm{Euc}}(y)$ equals the relative logarithmic
Euclidean projective height `TauCeti.arakelovLogHeight y`. -/
theorem degree_euclideanDivisor {ι : Type*} [Finite ι] {y : ι → K} (hy : y ≠ 0) :
    (euclideanDivisor hy).degree = TauCeti.arakelovLogHeight y := by
  let _ := Fintype.ofFinite ι
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have hi₀' : y i₀ ≠ 0 := hi₀
  rw [degree_euclideanDivisor_eq_sum hy, TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight,
    TauCeti.arakelovMulHeight_eq hy]
  have hsum_pos : ∀ w : InfinitePlace K, 0 < ∑ i, ‖w.embedding (y i)‖ ^ 2 := fun w ↦
    lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr hi₀')))
      (Finset.single_le_sum (f := fun i ↦ ‖w.embedding (y i)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hprod_inf_pos : 0 < ∏ w : InfinitePlace K,
      (∑ i, ‖w.embedding (y i)‖ ^ 2) ^ ((w.mult : ℝ) / 2) :=
    Finset.prod_pos fun w _ ↦ Real.rpow_pos_of_pos (hsum_pos w) _
  have hfin_supp := FinitePlace.hasFiniteMulSupport_iSup hy
  have hprod_fin_pos : 0 < ∏ᶠ v : FinitePlace K, ⨆ i, v (y i) := by
    classical
    rw [finprod_eq_prod _ hfin_supp]
    exact Finset.prod_pos fun v _ ↦
      lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi₀') (Finite.le_ciSup_of_le i₀ le_rfl)
  change (∑ w : InfinitePlace K, ((w.mult : ℝ) / 2) * Real.log (∑ i, w (y i) ^ 2)) +
      (∑ᶠ v : FinitePlace K, Real.log (⨆ i, v (y i))) =
    Real.log ((∏ w : InfinitePlace K, (∑ i, ‖w.embedding (y i)‖ ^ 2) ^ ((w.mult : ℝ) / 2)) *
      ∏ᶠ v : FinitePlace K, ⨆ i, v (y i))
  rw [Real.log_mul hprod_inf_pos.ne' hprod_fin_pos.ne']
  congr 1
  · rw [Real.log_prod fun w _ ↦ (Real.rpow_pos_of_pos (hsum_pos w) _).ne']
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Real.log_rpow (hsum_pos w)]; simp_rw [InfinitePlace.norm_embedding_eq]
  · classical
    have hlog_supp : Function.HasFiniteSupport
        (fun v : FinitePlace K ↦ Real.log (⨆ i, v (y i))) :=
      hfin_supp.subset fun v hv h1 ↦ hv (by simpa using congrArg Real.log h1)
    let T := hfin_supp.toFinset ∪ hlog_supp.toFinset
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := T)
        (fun v hv ↦ Finset.mem_union_left _ (hfin_supp.mem_toFinset.mpr hv)),
      Real.log_prod fun v _ ↦ (lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi₀')
        (Finite.le_ciSup_of_le i₀ le_rfl)).ne',
      finsum_eq_sum_of_support_subset _ (s := T)
        (fun v hv ↦ Finset.mem_union_right _ (hlog_supp.mem_toFinset.mpr hv))]

/-- Scalar equivariance of the Euclidean tuple divisor:
$D_{\mathrm{Euc}}(c \cdot y) = D_{\mathrm{Euc}}(y) - \widehat{\mathrm{div}}(c)$ for every
$c \in K^\times$. -/
theorem euclideanDivisor_smul {ι : Type*} [Finite ι] {y : ι → K} (hy : y ≠ 0) (c : Kˣ) :
    euclideanDivisor (show (c : K) • y ≠ 0 by simp [c.ne_zero, hy]) =
      euclideanDivisor hy - principalDivisor c := by
  let _ := Fintype.ofFinite ι
  have hcy : (c : K) • y ≠ 0 := by simp [c.ne_zero, hy]
  have hcoord :
      coordFractionalIdeal hcy = toPrincipalIdeal (𝓞 K) K c * coordFractionalIdeal hy := by
    apply Units.ext
    rw [← FractionalIdeal.coeToSubmodule_inj, Units.val_mul, coe_coordFractionalIdeal,
      FractionalIdeal.coeToSubmodule_mul, coe_toPrincipalIdeal,
        FractionalIdeal.coeToSubmodule_spanSingleton,
      coe_coordFractionalIdeal, Submodule.span_mul_span]
    congr 1; ext z
    simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_range, exists_eq_left, Pi.smul_apply,
      smul_eq_mul]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨y i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hz⟩ ↦ ⟨i, hz⟩⟩
  ext p
  · rw [euclideanDivisor_finPart_apply, sub_finPart, Finsupp.coe_sub, Pi.sub_apply,
      euclideanDivisor_finPart_apply, principalDivisor_finPart_apply, hcoord, Units.val_mul,
      FractionalIdeal.count_mul K p (Units.ne_zero _) (Units.ne_zero _)]
    ring
  · rw [euclideanDivisor_infPart_apply, sub_infPart, Pi.sub_apply, euclideanDivisor_infPart_apply,
      principalDivisor_infPart_apply]
    dsimp only
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
    have hi₀' : y i₀ ≠ 0 := hi₀
    have hsum_pos : 0 < ∑ i, p (y i) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero (InfinitePlace.pos_iff.mpr hi₀').ne')
        (Finset.single_le_sum (f := fun i ↦ p (y i) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
    have hc_pos : 0 < p (c : K) := InfinitePlace.pos_iff.mpr c.ne_zero
    have hsum_eq : (∑ i, p (((c : K) • y) i) ^ 2) = p (c : K) ^ 2 * ∑ i, p (y i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
    rw [hsum_eq, Real.log_mul (sq_pos_of_pos hc_pos).ne' hsum_pos.ne', Real.log_pow]
    push_cast; ring

end EuclideanDivisor

end ArakelovDivisor

end NumberField
