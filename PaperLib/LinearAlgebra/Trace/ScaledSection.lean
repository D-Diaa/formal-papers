/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.Trace.Projective

/-!
# Scaled Linear Sections and Trace-Kernel Direct-Sum Splittings

This module develops scaled right sections of $R$-linear maps and the canonical direct-sum
decomposition of an $R$-module into the kernel of a trace-like map and its target whenever the
scaling factor is invertible in the base ring:

1. **Scaled linear sections** (`PaperLib.LinearAlgebra.Trace.IsScaledSection`): the `Prop`-valued
   mixin class asserting that $f(g(h)) = r \cdot h$ for $R$-linear maps $f : E \to_R H$ and
   $g : H \to_R E$ and a scalar $r \in R$, together with right-inverse instances for factor $1$,
   closure under composition and scalar rescaling, equivalence transport, injectivity/surjectivity
   under unit factors, and canonical instances for finite coordinate sums
   (`PaperLib.LinearAlgebra.Trace.sumProj`), matrix traces (`Matrix.traceLinearMap`), projective
   contraction traces (`LinearMap.projectiveTrace`), and finite-free module traces
   (`LinearMap.trace`).
2. **Invertible-factor splittings** (`PaperLib.LinearAlgebra.Trace.normalizedSection`,
   `PaperLib.LinearAlgebra.Trace.scaledKerProj`,
   `PaperLib.LinearAlgebra.Trace.equivKerProdOfScaledSection`,
   `PaperLib.LinearAlgebra.Trace.endEquivKerTraceProd`): when the scaling factor
   $r = u \in R^\times$ is a unit over a commutative ring $R$, rescaling $g$ by $u^{-1}$ produces
   an $R$-linear right inverse $\sigma_u = u^{-1} \cdot g$ of $f$, the retraction
   $\pi_u(x) = x - \sigma_u(f(x))$ projects $E$ onto $\ker(f)$ with kernel $\mathrm{range}(g)$, and
   $(\pi_u, f) : E \simeq_R \ker(f) \times H$ is a canonical $R$-linear isomorphism specializing on
   finitely generated free modules of invertible rank to the decomposition
   $\mathrm{End}_R(M) \simeq_R \ker(\mathrm{tr}_R) \times R$ into traceless and scalar
   endomorphisms.
3. **Separation witnesses and characteristic-$p$ non-splitting**: positive and negative
   `[Nontrivial R]` witnesses for `PaperLib.LinearAlgebra.Trace.IsScaledSection` on the rank-two
   module $\mathrm{Fin}\,2 \to R$, and nontrivial intersection
   $\ker(\mathrm{sumProj}) \cap \mathrm{range}(\mathrm{const}) \ne \bot$ whenever $n > 0$ and
   $(n : R) = 0$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LinearAlgebra.Trace.IsScaledSection`: mixin class asserting `∀ h, f (g h) = r • h`.
* `PaperLib.LinearAlgebra.Trace.sumProj`: $R$-linear coordinate-sum map `(ι → M) →ₗ[R] M`.
* `PaperLib.LinearAlgebra.Trace.normalizedSection`: unit-rescaled linear map `((u⁻¹ : Rˣ) : R) • g`.
* `PaperLib.LinearAlgebra.Trace.scaledKerProj`: $R$-linear retraction `E →ₗ[R] LinearMap.ker f`
  associated to a scaled section with unit factor.
* `PaperLib.LinearAlgebra.Trace.equivKerProdOfScaledSection`: canonical $R$-linear isomorphism
  `E ≃ₗ[R] (LinearMap.ker f × H)` induced by a scaled section with unit factor.
* `PaperLib.LinearAlgebra.Trace.endEquivKerTraceProd`: canonical splitting
  `Module.End R M ≃ₗ[R] (LinearMap.ker (LinearMap.trace R M) × R)` when `(Module.finrank R M : R)`
  is a unit in $R$.

## Main results

* `PaperLib.LinearAlgebra.Trace.isScaledSection_iff`,
  `PaperLib.LinearAlgebra.Trace.IsScaledSection.of_comp_eq_id`,
  `PaperLib.LinearAlgebra.Trace.IsScaledSection.comp`,
  `PaperLib.LinearAlgebra.Trace.IsScaledSection.congr`,
  `PaperLib.LinearAlgebra.Trace.isScaledSection_congr_iff`,
  `PaperLib.LinearAlgebra.Trace.IsScaledSection.comp_eq_smul_id`,
  `PaperLib.LinearAlgebra.Trace.isScaledSection_iff_comp_eq_smul_id`,
  `PaperLib.LinearAlgebra.Trace.IsScaledSection.smul_left`,
  `PaperLib.LinearAlgebra.Trace.IsScaledSection.smul_right`: pointwise characterization,
  right-inverse specialization, composition, equivalence transport, and scalar closure rules.
* `PaperLib.LinearAlgebra.Trace.instIsScaledSectionId`,
  `PaperLib.LinearAlgebra.Trace.instIsScaledSectionFstInl`,
  `PaperLib.LinearAlgebra.Trace.instIsScaledSectionSndInr`,
  `PaperLib.LinearAlgebra.Trace.instIsScaledSectionSumProjConst`,
  `PaperLib.LinearAlgebra.Trace.instIsScaledSectionTraceScalar`,
  `PaperLib.LinearAlgebra.Trace.instIsScaledSectionProjectiveTrace`,
  `PaperLib.LinearAlgebra.Trace.instIsScaledSectionEndTrace`: canonical instances for identity,
  product projections, coordinate sums, matrix traces, projective traces, and finite-free module
  traces.
* `PaperLib.LinearAlgebra.Trace.IsScaledSection.surjective`,
  `PaperLib.LinearAlgebra.Trace.IsScaledSection.injective`,
  `PaperLib.LinearAlgebra.Trace.apply_normalizedSection`,
  `PaperLib.LinearAlgebra.Trace.comp_normalizedSection`,
  `PaperLib.LinearAlgebra.Trace.isScaledSection_normalizedSection`: invertibility consequences and
  normalized right-inverse properties.
* `PaperLib.LinearAlgebra.Trace.scaledKerProj_eq_self`,
  `PaperLib.LinearAlgebra.Trace.surjective_scaledKerProj`,
  `PaperLib.LinearAlgebra.Trace.range_scaledKerProj`,
  `PaperLib.LinearAlgebra.Trace.ker_scaledKerProj`,
  `PaperLib.LinearAlgebra.Trace.isCompl_ker_range_of_isScaledSection`,
  `PaperLib.LinearAlgebra.Trace.ker_inf_range_eq_bot_of_isScaledSection`,
  `PaperLib.LinearAlgebra.Trace.ker_sup_range_eq_top_of_isScaledSection`,
  `PaperLib.LinearAlgebra.Trace.eq_zero_iff_scaledKerProj_eq_zero_and_apply_eq_zero`,
  `PaperLib.LinearAlgebra.Trace.eq_zero_of_subsingleton_ker_of_apply_eq_zero`: kernel-projection
  identities, complementary-submodule decomposition, and vanishing criteria.
* `PaperLib.LinearAlgebra.Trace.isScaledSection_endTrace_of_eq`,
  `PaperLib.LinearAlgebra.Trace.isCompl_ker_trace_range_algebraMap`: complementary decomposition of
  `Module.End R M` into traceless and scalar endomorphisms for invertible rank.
* `PaperLib.LinearAlgebra.Trace.isScaledSection_sumProj_fin_two`,
  `PaperLib.LinearAlgebra.Trace.not_isScaledSection_fst_const_fin_two_zero`,
  `PaperLib.LinearAlgebra.Trace.not_isScaledSection_sumProj_fin_two_one`,
  `PaperLib.LinearAlgebra.Trace.const_one_ne_zero_of_pos`,
  `PaperLib.LinearAlgebra.Trace.exists_isScaledSection_fin_two`,
  `PaperLib.LinearAlgebra.Trace.exists_not_isScaledSection_fin_two`,
  `PaperLib.LinearAlgebra.Trace.not_isScaledSection_sumProj_fin_one_zero`,
  `PaperLib.LinearAlgebra.Trace.const_one_mem_ker_sumProj_of_natCast_eq_zero`,
  `PaperLib.LinearAlgebra.Trace.ker_sumProj_inf_range_const_ne_bot`: `[Nontrivial R]` separation
  witnesses and characteristic-$p$ non-splitting on $\mathrm{Fin}\,n \to R$.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II
  (Linear Algebra), ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. III (Modules) & Ch.
  XIII (Matrices and Linear Maps), doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

linear map, scaled section, retraction, projection, direct sum, trace
-/

public section

namespace PaperLib.LinearAlgebra.Trace

section ScaledSectionSemiring

variable {R E H : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid H] [Module R H]

/-- Over a semiring $R$ and left $R$-modules $E$ and $H$, an $R$-linear map $g : H \to_R E$ is a
scaled section of $f : E \to_R H$ with factor $r \in R$ if $f(g(h)) = r \cdot h$ for every
$h \in H$. -/
class IsScaledSection (f : E →ₗ[R] H) (g : H →ₗ[R] E) (r : R) : Prop where
  /-- Evaluating $f \circ g$ at any $h \in H$ scales $h$ by $r$. -/
  comp_apply : ∀ h : H, f (g h) = r • h

/-- Characterization of `PaperLib.LinearAlgebra.Trace.IsScaledSection` by pointwise evaluation
$f(g(h)) = r \cdot h$. -/
lemma isScaledSection_iff (f : E →ₗ[R] H) (g : H →ₗ[R] E) (r : R) :
    IsScaledSection f g r ↔ ∀ h : H, f (g h) = r • h :=
  ⟨fun h ↦ h.comp_apply, fun h ↦ ⟨h⟩⟩

/-- Over any semiring $R$, every $R$-linear right inverse $g : H \to_R E$ of $f : E \to_R H$
($f \circ g = \mathrm{id}_H$) is a scaled section of $f$ with factor $1 \in R$. -/
lemma IsScaledSection.of_comp_eq_id {f : E →ₗ[R] H} {g : H →ₗ[R] E}
    (hfg : f ∘ₗ g = LinearMap.id) : IsScaledSection f g (1 : R) where
  comp_apply h := by
    have hh : f (g h) = h := DFunLike.congr_fun hfg h
    rw [hh, one_smul]

/-- The identity endomorphism on any left $R$-module $H$ over a semiring $R$ is a scaled section of
itself with factor $1$. -/
instance instIsScaledSectionId :
    IsScaledSection (LinearMap.id : H →ₗ[R] H) (LinearMap.id : H →ₗ[R] H) (1 : R) :=
  IsScaledSection.of_comp_eq_id rfl

/-- Over any semiring $R$, the first projection $\mathrm{fst} : E \times H \to_R E$ and first
inclusion $\mathrm{inl} : E \to_R E \times H$ form a scaled section with factor $1$. -/
instance instIsScaledSectionFstInl :
    IsScaledSection (LinearMap.fst R E H) (LinearMap.inl R E H) (1 : R) :=
  IsScaledSection.of_comp_eq_id (LinearMap.ext fun _ ↦ rfl)

/-- Over any semiring $R$, the second projection $\mathrm{snd} : E \times H \to_R H$ and second
inclusion $\mathrm{inr} : H \to_R E \times H$ form a scaled section with factor $1$. -/
instance instIsScaledSectionSndInr :
    IsScaledSection (LinearMap.snd R E H) (LinearMap.inr R E H) (1 : R) :=
  IsScaledSection.of_comp_eq_id (LinearMap.ext fun _ ↦ rfl)

/-- Over any semiring $R$, if $g_1 : H \to_R E$ is a scaled section of $f_1 : E \to_R H$ with
factor $r_1$ and $g_2 : K \to_R H$ is a scaled section of $f_2 : H \to_R K$ with factor $r_2$, then
$g_1 \circ g_2 : K \to_R E$ is a scaled section of $f_2 \circ f_1 : E \to_R K$ with factor
$r_1 r_2$. -/
theorem IsScaledSection.comp {K : Type*} [AddCommMonoid K] [Module R K]
    (f₁ : E →ₗ[R] H) (g₁ : H →ₗ[R] E) (r₁ : R)
    (f₂ : H →ₗ[R] K) (g₂ : K →ₗ[R] H) (r₂ : R)
    [IsScaledSection f₁ g₁ r₁] [IsScaledSection f₂ g₂ r₂] :
    IsScaledSection (f₂ ∘ₗ f₁) (g₁ ∘ₗ g₂) (r₁ * r₂) where
  comp_apply k := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      IsScaledSection.comp_apply (f := f₁) (g := g₁) (r := r₁) (g₂ k),
      map_smul, IsScaledSection.comp_apply (f := f₂) (g := g₂) (r := r₂) k, smul_smul]

/-- Transport of `PaperLib.LinearAlgebra.Trace.IsScaledSection` across $R$-linear equivalences
$e_E : E \simeq_R E'$ and $e_H : H \simeq_R H'$ over any semiring $R$. -/
theorem IsScaledSection.congr {E' H' : Type*} [AddCommMonoid E'] [Module R E']
    [AddCommMonoid H'] [Module R H'] (eE : E ≃ₗ[R] E') (eH : H ≃ₗ[R] H')
    (f : E →ₗ[R] H) (g : H →ₗ[R] E) (r : R) [IsScaledSection f g r] :
    IsScaledSection (eH.toLinearMap ∘ₗ f ∘ₗ eE.symm.toLinearMap)
      (eE.toLinearMap ∘ₗ g ∘ₗ eH.symm.toLinearMap) r where
  comp_apply h' := by
    simp [IsScaledSection.comp_apply (f := f) (g := g) (r := r)]

/-- Equivalence invariance of `PaperLib.LinearAlgebra.Trace.IsScaledSection` under $R$-linear
equivalences $e_E : E \simeq_R E'$ and $e_H : H \simeq_R H'$ over any semiring $R$. -/
theorem isScaledSection_congr_iff {E' H' : Type*} [AddCommMonoid E'] [Module R E']
    [AddCommMonoid H'] [Module R H'] (eE : E ≃ₗ[R] E') (eH : H ≃ₗ[R] H')
    (f : E →ₗ[R] H) (g : H →ₗ[R] E) (r : R) :
    IsScaledSection (eH.toLinearMap ∘ₗ f ∘ₗ eE.symm.toLinearMap)
        (eE.toLinearMap ∘ₗ g ∘ₗ eH.symm.toLinearMap) r ↔
      IsScaledSection f g r := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ IsScaledSection.congr eE eH f g r⟩
  have hx := h.comp_apply (eH x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hx
  exact eH.injective (hx.trans (eH.map_smul r x).symm)

/-- Over any semiring $R$, if $g : H \to_R E$ is a scaled section of $f : E \to_R H$ with invertible
factor $u \in R^\times$, then $f$ is surjective. -/
theorem IsScaledSection.surjective (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] :
    Function.Surjective f := fun h ↦
  ⟨g (((u⁻¹ : Rˣ) : R) • h), by
    rw [IsScaledSection.comp_apply (f := f) (g := g) (r := (u : R)),
      smul_smul, Units.mul_inv, one_smul]⟩

/-- Over any semiring $R$, if $g : H \to_R E$ is a scaled section of $f : E \to_R H$ with invertible
factor $u \in R^\times$, then $g$ is injective. -/
theorem IsScaledSection.injective (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] :
    Function.Injective g := by
  intro h₁ h₂ hg
  have hfg : f (g h₁) = f (g h₂) := congr_arg f hg
  rw [IsScaledSection.comp_apply (f := f) (g := g) (r := (u : R)),
    IsScaledSection.comp_apply (f := f) (g := g) (r := (u : R))] at hfg
  have hinv := congr_arg (((u⁻¹ : Rˣ) : R) • ·) hfg
  simpa only [smul_smul, Units.inv_mul, one_smul] using hinv

end ScaledSectionSemiring

section SumProjSemiring

/-- Over any semiring $R$ and finite index type $\iota$,
`PaperLib.LinearAlgebra.Trace.sumProj ι R M` is the $R$-linear coordinate-sum map
$(x_i)_{i \in \iota} \mapsto \sum_{i \in \iota} x_i$ from $\iota \to M$ to $M$. -/
def sumProj (ι R M : Type*) [Fintype ι] [Semiring R] [AddCommMonoid M] [Module R M] :
    (ι → M) →ₗ[R] M :=
  ∑ i : ι, LinearMap.proj i

/-- Definitional expansion of `PaperLib.LinearAlgebra.Trace.sumProj` as the sum of coordinate
projections `LinearMap.proj`. -/
lemma sumProj_def (ι R M : Type*) [Fintype ι] [Semiring R] [AddCommMonoid M] [Module R M] :
    sumProj ι R M = ∑ i : ι, LinearMap.proj i := by
  rfl

/-- Evaluating `PaperLib.LinearAlgebra.Trace.sumProj` at a tuple $x : \iota \to M$ sums its
coordinates over $\iota$. -/
@[simp, grind =]
lemma sumProj_apply (ι R M : Type*) [Fintype ι] [Semiring R] [AddCommMonoid M] [Module R M]
    (x : ι → M) : sumProj ι R M x = ∑ i : ι, x i := by
  simp [sumProj]

/-- On a finite product $\iota \to M$ over any semiring $R$, the constant diagonal map
`LinearMap.const` is a scaled section of `PaperLib.LinearAlgebra.Trace.sumProj` with factor
`(Fintype.card ι : R)`. -/
instance instIsScaledSectionSumProjConst (ι R M : Type*) [Fintype ι] [Semiring R]
    [AddCommMonoid M] [Module R M] :
    IsScaledSection (sumProj ι R M) (LinearMap.const (R := R) (M₂ := M) (ι := ι))
      (Fintype.card ι : R) where
  comp_apply m := by simp [Nat.cast_smul_eq_nsmul]

end SumProjSemiring

section ScaledSectionCommSemiring

variable {R E H : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid H] [Module R H]

/-- Over a commutative semiring $R$, if $g : H \to_R E$ is a scaled section of $f : E \to_R H$ with
factor $r \in R$, then $f \circ g = r \cdot \mathrm{id}_H$. -/
theorem IsScaledSection.comp_eq_smul_id (f : E →ₗ[R] H) (g : H →ₗ[R] E) (r : R)
    [IsScaledSection f g r] :
    f ∘ₗ g = r • LinearMap.id :=
  LinearMap.ext (IsScaledSection.comp_apply (f := f) (g := g) (r := r))

/-- Over a commutative semiring $R$, $g : H \to_R E$ is a scaled section of $f : E \to_R H$ with
factor $r \in R$ if and only if $f \circ g = r \cdot \mathrm{id}_H$. -/
theorem isScaledSection_iff_comp_eq_smul_id (f : E →ₗ[R] H) (g : H →ₗ[R] E) (r : R) :
    IsScaledSection f g r ↔ f ∘ₗ g = r • LinearMap.id := by
  simp only [isScaledSection_iff, LinearMap.ext_iff, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- Over a commutative semiring $R$, scaling $f : E \to_R H$ by $a \in R$ multiplies the factor of
any scaled section $g : H \to_R E$ by $a$. -/
theorem IsScaledSection.smul_left (f : E →ₗ[R] H) (g : H →ₗ[R] E) (r a : R)
    [IsScaledSection f g r] :
    IsScaledSection (a • f) g (a * r) where
  comp_apply h := by
    rw [LinearMap.smul_apply, IsScaledSection.comp_apply (f := f) (g := g) (r := r) h, smul_smul]

/-- Over a commutative semiring $R$, scaling a scaled section $g : H \to_R E$ of $f : E \to_R H$ by
$a \in R$ multiplies its scaling factor by $a$. -/
theorem IsScaledSection.smul_right (f : E →ₗ[R] H) (g : H →ₗ[R] E) (r a : R)
    [IsScaledSection f g r] :
    IsScaledSection f (a • g) (a * r) where
  comp_apply h := by
    rw [LinearMap.smul_apply, map_smul, IsScaledSection.comp_apply (f := f) (g := g) (r := r) h,
      smul_smul]

/-- Given $g : H \to_R E$ and a unit $u \in R^\times$ over a commutative semiring $R$,
`PaperLib.LinearAlgebra.Trace.normalizedSection g u` is the unit-rescaled linear map
$u^{-1} \cdot g : H \to_R E$. -/
def normalizedSection (g : H →ₗ[R] E) (u : Rˣ) : H →ₗ[R] E :=
  ((u⁻¹ : Rˣ) : R) • g

/-- Definitional expansion of `PaperLib.LinearAlgebra.Trace.normalizedSection` as scalar
multiplication by $u^{-1}$. -/
lemma normalizedSection_def (g : H →ₗ[R] E) (u : Rˣ) :
    normalizedSection g u = ((u⁻¹ : Rˣ) : R) • g := by
  rfl

/-- Pointwise evaluation of `PaperLib.LinearAlgebra.Trace.normalizedSection` scales $g(h)$ by
$u^{-1}$. -/
@[simp, grind =]
lemma normalizedSection_apply (g : H →ₗ[R] E) (u : Rˣ) (h : H) :
    normalizedSection g u h = ((u⁻¹ : Rˣ) : R) • g h := by
  rfl

/- Not `@[simp]` because `normalizedSection_apply` already simplifies `normalizedSection g u h`. -/
/-- When $g : H \to_R E$ is a scaled section of $f : E \to_R H$ with invertible factor
$u \in R^\times$ over a commutative semiring $R$,
`PaperLib.LinearAlgebra.Trace.normalizedSection g u` is a pointwise right inverse to $f$. -/
@[grind =]
theorem apply_normalizedSection (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] (h : H) :
    f (normalizedSection g u h) = h := by
  rw [normalizedSection_apply, map_smul,
    IsScaledSection.comp_apply (f := f) (g := g) (r := (u : R)) h,
    smul_smul, Units.inv_mul, one_smul]

/-- Composing $f : E \to_R H$ with `PaperLib.LinearAlgebra.Trace.normalizedSection g u` yields
`LinearMap.id` whenever $g$ is a scaled section of $f$ with invertible factor $u \in R^\times$. -/
@[simp, grind =]
theorem comp_normalizedSection (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] :
    f ∘ₗ normalizedSection g u = LinearMap.id :=
  LinearMap.ext (apply_normalizedSection f g u)

/-- When $g : H \to_R E$ is a scaled section of $f : E \to_R H$ with invertible factor
$u \in R^\times$, `PaperLib.LinearAlgebra.Trace.normalizedSection g u` is a scaled section of $f$
with factor $1$. -/
theorem isScaledSection_normalizedSection (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] :
    IsScaledSection f (normalizedSection g u) (1 : R) :=
  IsScaledSection.of_comp_eq_id (comp_normalizedSection f g u)

end ScaledSectionCommSemiring

section TraceInstancesCommSemiring

/-- On $\mathrm{M}_\iota(R)$ over a commutative semiring $R$ and finite decidable index type
$\iota$, the scalar-matrix homomorphism `Algebra.linearMap R (Matrix ι ι R)` is a scaled
section of `Matrix.traceLinearMap ι R R` with factor `(Fintype.card ι : R)`. -/
instance instIsScaledSectionTraceScalar (ι R : Type*) [Fintype ι] [DecidableEq ι]
    [CommSemiring R] :
    IsScaledSection (Matrix.traceLinearMap ι R R) (Algebra.linearMap R (Matrix ι ι R))
      (Fintype.card ι : R) where
  comp_apply c := by
    rw [Matrix.traceLinearMap_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm, smul_eq_mul]

/-- On a finitely generated projective module $P$ over a commutative semiring $R$, the
scalar-endomorphism map `Algebra.linearMap R (Module.End R P)` is a scaled section of
`LinearMap.projectiveTrace R P` with factor `LinearMap.projectiveTrace R P LinearMap.id`. -/
instance instIsScaledSectionProjectiveTrace (R P : Type*) [CommSemiring R] [AddCommMonoid P]
    [Module R P] [Module.Finite R P] [Module.Projective R P] :
    IsScaledSection (LinearMap.projectiveTrace R P) (Algebra.linearMap R (Module.End R P))
      (LinearMap.projectiveTrace R P LinearMap.id) where
  comp_apply c := by
    rw [Algebra.linearMap_apply, Module.algebraMap_end_eq_smul_id, map_smul, smul_eq_mul,
      mul_comm, smul_eq_mul]

end TraceInstancesCommSemiring

section ScaledSectionCommRing

variable {R E H : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup H] [Module R H]

/-- When $g : H \to_R E$ is a scaled section of $f : E \to_R H$ with invertible factor
$u \in R^\times$ over a commutative ring $R$, `PaperLib.LinearAlgebra.Trace.scaledKerProj f g u`
is the $R$-linear projection $x \mapsto x - u^{-1} g(f(x))$ from $E$ onto $\ker(f)$. -/
@[expose]
def scaledKerProj (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ) [IsScaledSection f g (u : R)] :
    E →ₗ[R] LinearMap.ker f :=
  (LinearMap.id - (normalizedSection g u).comp f).codRestrict (LinearMap.ker f) fun x ↦
    (f.map_sub x _).trans (sub_eq_zero.mpr (apply_normalizedSection f g u (f x)).symm)

/-- Definitional expansion of `PaperLib.LinearAlgebra.Trace.scaledKerProj` via
`LinearMap.codRestrict`. -/
lemma scaledKerProj_def (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] :
    scaledKerProj f g u =
      (LinearMap.id - (normalizedSection g u).comp f).codRestrict (LinearMap.ker f) fun x ↦
        (f.map_sub x _).trans (sub_eq_zero.mpr (apply_normalizedSection f g u (f x)).symm) :=
  rfl

/-- Coercing `PaperLib.LinearAlgebra.Trace.scaledKerProj f g u x` to $E$ gives
$x - \sigma_u(f(x))$. -/
@[simp, grind =]
lemma coe_scaledKerProj_apply (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] (x : E) :
    (scaledKerProj f g u x : E) = x - normalizedSection g u (f x) :=
  rfl

/-- `PaperLib.LinearAlgebra.Trace.scaledKerProj f g u` acts as the identity on every element
$x \in \ker(f)$. -/
@[simp, grind =]
theorem scaledKerProj_eq_self (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] (x : LinearMap.ker f) :
    scaledKerProj f g u x = x := by
  ext
  simp

/-- `PaperLib.LinearAlgebra.Trace.scaledKerProj f g u` is surjective onto $\ker(f)$. -/
theorem surjective_scaledKerProj (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] :
    Function.Surjective (scaledKerProj f g u) := fun x ↦
  ⟨x, scaledKerProj_eq_self f g u x⟩

/-- The range of `PaperLib.LinearAlgebra.Trace.scaledKerProj f g u` is the entire submodule
$\ker(f)$. -/
@[simp, grind =]
theorem range_scaledKerProj (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] :
    LinearMap.range (scaledKerProj f g u) = ⊤ :=
  LinearMap.range_eq_top.mpr (surjective_scaledKerProj f g u)

/-- The kernel of `PaperLib.LinearAlgebra.Trace.scaledKerProj f g u` equals
$\mathrm{range}(g)$. -/
@[simp, grind =]
theorem ker_scaledKerProj (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] :
    LinearMap.ker (scaledKerProj f g u) = LinearMap.range g := by
  ext x
  simp only [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero, coe_scaledKerProj_apply,
    sub_eq_zero, normalizedSection_apply, LinearMap.mem_range]
  refine ⟨fun hx ↦ ⟨((u⁻¹ : Rˣ) : R) • f x, ?_⟩, ?_⟩
  · rw [map_smul, ← hx]
  · rintro ⟨h, rfl⟩
    rw [IsScaledSection.comp_apply (f := f) (g := g) (r := (u : R)) h, map_smul,
      smul_smul, Units.inv_mul, one_smul]

/-- When $g : H \to_R E$ is a scaled section of $f : E \to_R H$ with invertible factor
$u \in R^\times$, the submodules $\ker(f)$ and $\mathrm{range}(g)$ are complementary in $E$. -/
theorem isCompl_ker_range_of_isScaledSection (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] :
    IsCompl (LinearMap.ker f) (LinearMap.range g) := by
  simpa only [ker_scaledKerProj] using LinearMap.isCompl_of_proj (scaledKerProj_eq_self f g u)

/-- Under an invertible-factor scaled section, $\ker(f)$ and $\mathrm{range}(g)$ have trivial
intersection. -/
theorem ker_inf_range_eq_bot_of_isScaledSection (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] :
    LinearMap.ker f ⊓ LinearMap.range g = ⊥ :=
  (isCompl_ker_range_of_isScaledSection f g u).inf_eq_bot

/-- Under an invertible-factor scaled section, $\ker(f)$ and $\mathrm{range}(g)$ span $E$. -/
theorem ker_sup_range_eq_top_of_isScaledSection (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] :
    LinearMap.ker f ⊔ LinearMap.range g = ⊤ :=
  (isCompl_ker_range_of_isScaledSection f g u).sup_eq_top

/-- Canonical $R$-linear direct-sum isomorphism $E \simeq_R \ker(f) \times H$ associated to a scaled
section $g : H \to_R E$ of $f : E \to_R H$ with invertible factor $u \in R^\times$, sending
$x \mapsto (\pi_u(x), f(x))$ with inverse $(v, h) \mapsto v + \sigma_u(h)$. -/
def equivKerProdOfScaledSection (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] :
    E ≃ₗ[R] (LinearMap.ker f × H) where
  toFun x := (scaledKerProj f g u x, f x)
  map_add' x y := Prod.ext (map_add _ x y) (map_add _ x y)
  map_smul' c x := Prod.ext (map_smul _ c x) (map_smul _ c x)
  invFun p := p.1.1 + normalizedSection g u p.2
  left_inv x := sub_add_cancel x (normalizedSection g u (f x))
  right_inv p := by
    have hfp : f (p.1.1 + normalizedSection g u p.2) = p.2 := by
      rw [map_add, LinearMap.mem_ker.mp p.1.2, zero_add, apply_normalizedSection]
    refine Prod.ext (Subtype.ext ?_) hfp
    rw [coe_scaledKerProj_apply, hfp, add_sub_cancel_right]

/-- Definitional structure of `PaperLib.LinearAlgebra.Trace.equivKerProdOfScaledSection`. -/
lemma equivKerProdOfScaledSection_def (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] :
    equivKerProdOfScaledSection f g u =
      { toFun := fun x ↦ (scaledKerProj f g u x, f x)
        map_add' := fun x y ↦ Prod.ext (map_add _ x y) (map_add _ x y)
        map_smul' := fun c x ↦ Prod.ext (map_smul _ c x) (map_smul _ c x)
        invFun := fun p ↦ p.1.1 + normalizedSection g u p.2
        left_inv := fun x ↦ sub_add_cancel x (normalizedSection g u (f x))
        right_inv := fun p ↦ by
          have hfp : f (p.1.1 + normalizedSection g u p.2) = p.2 := by
            rw [map_add, LinearMap.mem_ker.mp p.1.2, zero_add, apply_normalizedSection]
          refine Prod.ext (Subtype.ext ?_) hfp
          rw [coe_scaledKerProj_apply, hfp, add_sub_cancel_right] } := by
  rfl

/-- Evaluating `PaperLib.LinearAlgebra.Trace.equivKerProdOfScaledSection` sends $x \in E$ to the
pair $(\pi_u(x), f(x))$. -/
lemma equivKerProdOfScaledSection_apply (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] (x : E) :
    equivKerProdOfScaledSection f g u x = (scaledKerProj f g u x, f x) := by
  rfl

/-- First coordinate of `PaperLib.LinearAlgebra.Trace.equivKerProdOfScaledSection` at $x \in E$. -/
@[simp, grind =]
lemma equivKerProdOfScaledSection_fst (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] (x : E) :
    (equivKerProdOfScaledSection f g u x).1 = scaledKerProj f g u x := by
  rfl

/-- Second coordinate of `PaperLib.LinearAlgebra.Trace.equivKerProdOfScaledSection` at $x \in E$. -/
@[simp, grind =]
lemma equivKerProdOfScaledSection_snd (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] (x : E) :
    (equivKerProdOfScaledSection f g u x).2 = f x := by
  rfl

/-- Evaluating `(PaperLib.LinearAlgebra.Trace.equivKerProdOfScaledSection f g u).symm` at
$(v, h)$ gives $v + \sigma_u(h)$. -/
@[simp, grind =]
lemma equivKerProdOfScaledSection_symm_apply (f : E →ₗ[R] H) (g : H →ₗ[R] E) (u : Rˣ)
    [IsScaledSection f g (u : R)] (v : LinearMap.ker f) (h : H) :
    (equivKerProdOfScaledSection f g u).symm (v, h) = v.1 + normalizedSection g u h := by
  rfl

/-- Vanishing criterion under an invertible-factor scaled section: an element $x \in E$ vanishes if
and only if both its kernel projection `scaledKerProj f g u x` and its image `f x` vanish. -/
theorem eq_zero_iff_scaledKerProj_eq_zero_and_apply_eq_zero (f : E →ₗ[R] H) (g : H →ₗ[R] E)
    (u : Rˣ) [IsScaledSection f g (u : R)] (x : E) :
    x = 0 ↔ scaledKerProj f g u x = 0 ∧ f x = 0 := by
  refine ⟨?_, fun ⟨h0, hf⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨map_zero _, map_zero _⟩
  · apply (equivKerProdOfScaledSection f g u).injective
    rw [map_zero]
    exact Prod.ext h0 hf

/-- Fixed-trace vanishing criterion: if $g$ is a scaled section of $f$ with invertible factor
$u \in R^\times$ and $\ker(f)$ is a subsingleton, then every $x \in E$ with $f(x) = 0$ vanishes. -/
theorem eq_zero_of_subsingleton_ker_of_apply_eq_zero (f : E →ₗ[R] H) (g : H →ₗ[R] E)
    (u : Rˣ) [IsScaledSection f g (u : R)] [Subsingleton (LinearMap.ker f)] {x : E}
    (hx : f x = 0) :
    x = 0 :=
  (eq_zero_iff_scaledKerProj_eq_zero_and_apply_eq_zero f g u x).mpr
    ⟨Subsingleton.elim _ _, hx⟩

end ScaledSectionCommRing

section EndomorphismTraceSplitting

/-- On a finitely generated free $R$-module $M$ over a commutative ring $R$, the
scalar-endomorphism map `Algebra.linearMap R (Module.End R M)` is a scaled section of
`LinearMap.trace R M` with factor `(Module.finrank R M : R)`. -/
instance instIsScaledSectionEndTrace (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] :
    IsScaledSection (LinearMap.trace R M) (Algebra.linearMap R (Module.End R M))
      (Module.finrank R M : R) where
  comp_apply r := by
    rw [Algebra.linearMap_apply, Module.algebraMap_end_eq_smul_id, map_smul, LinearMap.trace_id,
      smul_eq_mul, mul_comm, smul_eq_mul]

/-- When `(u : R) = (Module.finrank R M : R)` on a finitely generated free $R$-module $M$ over a
commutative ring $R$, `Algebra.linearMap R (Module.End R M)` is a scaled section of
`LinearMap.trace R M` with invertible factor `(u : R)`. -/
theorem isScaledSection_endTrace_of_eq (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (u : Rˣ) (hu : (u : R) = (Module.finrank R M : R)) :
    IsScaledSection (LinearMap.trace R M) (Algebra.linearMap R (Module.End R M)) (u : R) := by
  rw [hu]
  exact instIsScaledSectionEndTrace R M

/-- On a finitely generated free $R$-module $M$ over a commutative ring $R$ whose rank is a unit
`(u : R) = (Module.finrank R M : R)`, the traceless endomorphism submodule
`LinearMap.ker (LinearMap.trace R M)` and the scalar endomorphism submodule
`LinearMap.range (Algebra.linearMap R (Module.End R M))` are complementary in `Module.End R M`. -/
theorem isCompl_ker_trace_range_algebraMap (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] (u : Rˣ)
    (hu : (u : R) = (Module.finrank R M : R)) :
    IsCompl (LinearMap.ker (LinearMap.trace R M))
      (LinearMap.range (Algebra.linearMap R (Module.End R M))) := by
  have : IsScaledSection (LinearMap.trace R M) (Algebra.linearMap R (Module.End R M)) (u : R) :=
    isScaledSection_endTrace_of_eq R M u hu
  exact isCompl_ker_range_of_isScaledSection
    (LinearMap.trace R M) (Algebra.linearMap R (Module.End R M)) u

/-- Canonical $R$-linear direct-sum decomposition
$\mathrm{End}_R(M) \simeq_R \ker(\mathrm{tr}_R) \times R$ of endomorphisms of a finitely generated
free $R$-module $M$ into traceless and scalar parts when `(u : R) = (Module.finrank R M : R)` is a
unit in $R$. -/
noncomputable def endEquivKerTraceProd (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (u : Rˣ) (hu : (u : R) = (Module.finrank R M : R)) :
    Module.End R M ≃ₗ[R] (LinearMap.ker (LinearMap.trace R M) × R) :=
  @equivKerProdOfScaledSection R (Module.End R M) R _ _ _ _ _
    (LinearMap.trace R M) (Algebra.linearMap R (Module.End R M)) u
    (isScaledSection_endTrace_of_eq R M u hu)

/-- Definitional expansion of `PaperLib.LinearAlgebra.Trace.endEquivKerTraceProd` as a
specialization of `PaperLib.LinearAlgebra.Trace.equivKerProdOfScaledSection`. -/
lemma endEquivKerTraceProd_def (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (u : Rˣ) (hu : (u : R) = (Module.finrank R M : R)) :
    endEquivKerTraceProd R M u hu =
      @equivKerProdOfScaledSection R (Module.End R M) R _ _ _ _ _
        (LinearMap.trace R M) (Algebra.linearMap R (Module.End R M)) u
        (isScaledSection_endTrace_of_eq R M u hu) := by
  rfl

/-- Traceless component of `PaperLib.LinearAlgebra.Trace.endEquivKerTraceProd` at an endomorphism
$T \in \mathrm{End}_R(M)$: $T - (u^{-1} \mathrm{tr}_R(T)) \cdot \mathrm{id}_M$. -/
@[simp, grind =]
lemma endEquivKerTraceProd_fst (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (u : Rˣ) (hu : (u : R) = (Module.finrank R M : R))
    (T : Module.End R M) :
    ((endEquivKerTraceProd R M u hu T).1 : Module.End R M) =
      T - (((u⁻¹ : Rˣ) : R) * LinearMap.trace R M T) • LinearMap.id := by
  rw [endEquivKerTraceProd_def, equivKerProdOfScaledSection_fst, coe_scaledKerProj_apply,
    normalizedSection_apply, Algebra.linearMap_apply, Module.algebraMap_end_eq_smul_id, smul_smul]

/-- Trace component of `PaperLib.LinearAlgebra.Trace.endEquivKerTraceProd` at an endomorphism
$T \in \mathrm{End}_R(M)$. -/
@[simp, grind =]
lemma endEquivKerTraceProd_snd (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (u : Rˣ) (hu : (u : R) = (Module.finrank R M : R))
    (T : Module.End R M) :
    (endEquivKerTraceProd R M u hu T).2 = LinearMap.trace R M T := by
  rfl

/-- Inverse of `PaperLib.LinearAlgebra.Trace.endEquivKerTraceProd` at
$(v, c) \in \ker(\mathrm{tr}_R) \times R$: $v + (u^{-1} c) \cdot \mathrm{id}_M$. -/
@[simp, grind =]
lemma endEquivKerTraceProd_symm_apply (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (u : Rˣ) (hu : (u : R) = (Module.finrank R M : R))
    (v : LinearMap.ker (LinearMap.trace R M)) (c : R) :
    (endEquivKerTraceProd R M u hu).symm (v, c) =
      v.1 + (((u⁻¹ : Rˣ) : R) * c) • LinearMap.id := by
  rw [endEquivKerTraceProd_def, equivKerProdOfScaledSection_symm_apply, normalizedSection_apply,
    Algebra.linearMap_apply, Module.algebraMap_end_eq_smul_id, smul_smul]

end EndomorphismTraceSplitting

section SeparationAndObstruction

/-- On the rank-two free module `Fin 2 → R` over any semiring $R$, the diagonal map
`LinearMap.const` is a scaled section of `PaperLib.LinearAlgebra.Trace.sumProj (Fin 2) R R`
with factor $2$. -/
theorem isScaledSection_sumProj_fin_two (R : Type*) [Semiring R] :
    IsScaledSection (sumProj (Fin 2) R R)
      (LinearMap.const (R := R) (M₂ := R) (ι := Fin 2)) (2 : R) where
  comp_apply m := by simp [two_mul]

/-- Over any nontrivial semiring $R$, the diagonal map `LinearMap.const : R →ₗ[R] (Fin 2 → R)`
is not a scaled section of the first-coordinate projection `LinearMap.proj 0` with factor $0$. -/
theorem not_isScaledSection_fst_const_fin_two_zero (R : Type*) [Semiring R] [Nontrivial R] :
    ¬ IsScaledSection (LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) 0)
        (LinearMap.const (R := R) (M₂ := R) (ι := Fin 2)) (0 : R) := by
  intro h
  have h1 := h.comp_apply (1 : R)
  simp only [LinearMap.proj_apply, LinearMap.const_apply, Function.const_apply, zero_smul] at h1
  exact one_ne_zero h1

/-- Over any nontrivial ring $R$, the diagonal map `LinearMap.const : R →ₗ[R] (Fin 2 → R)` is
not a scaled section of `PaperLib.LinearAlgebra.Trace.sumProj (Fin 2) R R` with factor $1$. -/
theorem not_isScaledSection_sumProj_fin_two_one (R : Type*) [Ring R] [Nontrivial R] :
    ¬ IsScaledSection (sumProj (Fin 2) R R)
        (LinearMap.const (R := R) (M₂ := R) (ι := Fin 2)) (1 : R) := by
  intro h
  have h1 := h.comp_apply (1 : R)
  simp only [sumProj_apply, LinearMap.const_apply, Function.const_apply,
    Fin.sum_univ_two, one_smul] at h1
  have h0 : (1 : R) = 0 := by rw [← add_sub_cancel_right (1 : R) 1, h1, sub_self]
  exact one_ne_zero h0

/-- Over a nontrivial semiring $R$ and $n > 0$, the constant diagonal vector
`LinearMap.const 1 : Fin n → R` is nonzero. -/
theorem const_one_ne_zero_of_pos (R : Type*) [Semiring R] [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    (LinearMap.const (R := R) (M₂ := R) (ι := Fin n)) 1 ≠ 0 := by
  intro h
  exact one_ne_zero (congr_fun h ⟨0, hn⟩)

/-- Over any nontrivial semiring $R$, there exist nonzero $R$-linear maps
$f : (\mathrm{Fin}\,2 \to R) \to_R R$ and $g : R \to_R (\mathrm{Fin}\,2 \to R)$ and a factor
$r \in R$ satisfying `PaperLib.LinearAlgebra.Trace.IsScaledSection f g r`. -/
theorem exists_isScaledSection_fin_two (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ (f : (Fin 2 → R) →ₗ[R] R) (g : R →ₗ[R] (Fin 2 → R)) (r : R),
      f ≠ 0 ∧ g ≠ 0 ∧ IsScaledSection f g r := by
  refine ⟨sumProj (Fin 2) R R, LinearMap.const (R := R) (M₂ := R) (ι := Fin 2), 2, ?_, ?_,
    isScaledSection_sumProj_fin_two R⟩
  · intro hf
    have h0 : sumProj (Fin 2) R R (fun i ↦ if (i : ℕ) = 0 then (1 : R) else 0) = 0 := by
      rw [hf, LinearMap.zero_apply]
    simp only [sumProj_apply, Fin.sum_univ_two, Fin.val_zero, ↓reduceIte, Fin.val_one,
      Nat.one_ne_zero, add_zero] at h0
    exact one_ne_zero h0
  · intro hg
    apply const_one_ne_zero_of_pos R Nat.two_pos
    rw [hg, LinearMap.zero_apply]

/-- Over any nontrivial semiring $R$, there exist nonzero $R$-linear maps
$f : (\mathrm{Fin}\,2 \to R) \to_R R$ and $g : R \to_R (\mathrm{Fin}\,2 \to R)$ and a factor
$r \in R$ failing `PaperLib.LinearAlgebra.Trace.IsScaledSection f g r`. -/
theorem exists_not_isScaledSection_fin_two (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ (f : (Fin 2 → R) →ₗ[R] R) (g : R →ₗ[R] (Fin 2 → R)) (r : R),
      f ≠ 0 ∧ g ≠ 0 ∧ ¬ IsScaledSection f g r := by
  refine ⟨LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) 0,
    LinearMap.const (R := R) (M₂ := R) (ι := Fin 2), 0, ?_, ?_,
    not_isScaledSection_fst_const_fin_two_zero R⟩
  · intro hf
    have h0 : (LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) 0)
        (LinearMap.const (R := R) (M₂ := R) (ι := Fin 2) 1) = 0 := by
      rw [hf, LinearMap.zero_apply]
    simp only [LinearMap.proj_apply, LinearMap.const_apply, Function.const_apply] at h0
    exact one_ne_zero h0
  · intro hg
    apply const_one_ne_zero_of_pos R Nat.two_pos
    rw [hg, LinearMap.zero_apply]

/-- Over any nontrivial semiring $R$, `PaperLib.LinearAlgebra.Trace.sumProj (Fin 1) R R` and
`LinearMap.const` do not form a scaled section with factor $0$. -/
theorem not_isScaledSection_sumProj_fin_one_zero (R : Type*) [Semiring R] [Nontrivial R] :
    ¬ IsScaledSection (sumProj (Fin 1) R R)
        (LinearMap.const (R := R) (M₂ := R) (ι := Fin 1)) (0 : R) := by
  intro h
  have h1 := h.comp_apply (1 : R)
  simp only [sumProj_apply, LinearMap.const_apply, Function.const_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, zero_smul] at h1
  exact one_ne_zero h1

/-- Whenever $(n : R) = 0$ in a semiring $R$, the constant diagonal vector
`LinearMap.const 1 : Fin n → R` belongs to $\ker(\mathrm{sumProj})$. -/
theorem const_one_mem_ker_sumProj_of_natCast_eq_zero (R : Type*) [Semiring R] {n : ℕ}
    (hn_zero : (n : R) = 0) :
    (LinearMap.const (R := R) (M₂ := R) (ι := Fin n)) 1 ∈
      LinearMap.ker (sumProj (Fin n) R R) := by
  rw [LinearMap.mem_ker]
  have h := (instIsScaledSectionSumProjConst (Fin n) R R).comp_apply (1 : R)
  rwa [Fintype.card_fin, hn_zero, zero_smul] at h

/-- Non-splitting in characteristic dividing $n$: over a nontrivial semiring $R$ with $n > 0$ and
$(n : R) = 0$, the trace-free kernel $\ker(\mathrm{sumProj})$ intersects the diagonal image
$\mathrm{range}(\mathrm{const})$ nontrivially. -/
theorem ker_sumProj_inf_range_const_ne_bot (R : Type*) [Semiring R] [Nontrivial R] {n : ℕ}
    (hn_pos : 0 < n) (hn_zero : (n : R) = 0) :
    LinearMap.ker (sumProj (Fin n) R R) ⊓
      LinearMap.range (LinearMap.const (R := R) (M₂ := R) (ι := Fin n)) ≠ ⊥ := by
  intro hbot
  have hmem : (LinearMap.const (R := R) (M₂ := R) (ι := Fin n)) 1 ∈
      LinearMap.ker (sumProj (Fin n) R R) ⊓
        LinearMap.range (LinearMap.const (R := R) (M₂ := R) (ι := Fin n)) :=
    ⟨const_one_mem_ker_sumProj_of_natCast_eq_zero R hn_zero, LinearMap.mem_range_self _ 1⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact const_one_ne_zero_of_pos R hn_pos hmem

end SeparationAndObstruction

-- Non-vacuity check: splitting `(3, 1) : Fin 2 → ℚ` along `sumProj` and `const` yields
-- trace-zero component `(1, -1)` and coordinate sum `4`.
example :
    let u : ℚˣ := Units.mk0 2 two_ne_zero
    have : IsScaledSection (sumProj (Fin 2) ℚ ℚ)
        (LinearMap.const (R := ℚ) (M₂ := ℚ) (ι := Fin 2)) (u : ℚ) :=
      isScaledSection_sumProj_fin_two ℚ
    ((equivKerProdOfScaledSection (sumProj (Fin 2) ℚ ℚ)
      (LinearMap.const (R := ℚ) (M₂ := ℚ) (ι := Fin 2)) u ![3, 1]).1 : Fin 2 → ℚ) =
        ![1, -1] ∧
      (equivKerProdOfScaledSection (sumProj (Fin 2) ℚ ℚ)
        (LinearMap.const (R := ℚ) (M₂ := ℚ) (ι := Fin 2)) u ![3, 1]).2 = 4 := by
  intro u _
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;> simp [u] <;> norm_num
  · simp; norm_num

end PaperLib.LinearAlgebra.Trace
