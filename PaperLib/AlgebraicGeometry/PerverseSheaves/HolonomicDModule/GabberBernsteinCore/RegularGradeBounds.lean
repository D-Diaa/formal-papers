module

public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Regular.Category
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.Depth.WeaklyRegular

import PaperLib.Algebra.OreExtension.GlobalDimension
import PaperLib.Algebra.OreExtension.Opposite
import PaperLib.AlgebraicGeometry.PerverseSheaves.HolonomicDModule.GabberBernsteinCore.WeylGlobalDimension
import PaperLib.RingTheory.CohenMacaulay.PerfectModule
import PaperLib.RingTheory.CohenMacaulay.Permanence.Constructions
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.KrullDimension.Product
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Regular Polynomial Ext Grade Bounds, Resolution Cohomology, and Graded Growth

Establishes commutative regular-ring and polynomial `Ext` grade bounds, an abstract projective
resolution cohomology bridge to `CategoryTheory.Abelian.Ext`, and the cumulative polynomial growth
bound for homogeneous quotients under standard Lean axioms.

## Main definitions
- `PaperLib.WeylAlgebra.InductiveResolution`: inductive projective resolution datum over a ring
  `R` with syzygies, projective terms, and exact short-complex steps.
- `PaperLib.WeylAlgebra.InductiveResolution.Cohomology`: degree-`j` cohomology group
  `ker d^j / im d^{j-1}` of `Hom_R(F_•, Y)`, together with `InductiveResolution.postCohom` and
  an `R`-module structure when `R` is commutative.
- `PaperLib.WeylAlgebra.quotientAddEquivOfKerEq`: additive quotient equivalence induced by a
  surjective homomorphism with a given kernel.

## Main results
- `PaperLib.WeylAlgebra.isRegularRing_mvPolynomial`,
  `PaperLib.WeylAlgebra.subsingleton_ext_of_isWeaklyRegular_subset_annihilator`,
  `PaperLib.WeylAlgebra.ext_subsingleton_of_add_supportDim_lt_reg`,
  `PaperLib.WeylAlgebra.ext_subsingleton_of_add_supportDim_lt_mvPolynomial`: regularity of
  finite-variable polynomial rings over a field and `Ext` grade vanishing below weakly regular
  annihilator length and support codimension.
- `PaperLib.WeylAlgebra.subLocExt`, `PaperLib.WeylAlgebra.supportDim_ext_le_reg`,
  `PaperLib.WeylAlgebra.supportDim_ext_le_mvPolynomial`: vanishing of localized `Ext^j_P(N, P)`
  below prime height `j` and support dimension bounds.
- `PaperLib.WeylAlgebra.nontrivial_ext_of_mem_minimalPrimes_reg`: sharp nonvanishing of
  localized `Ext^{ht}_P(N, P)` at minimal primes of `Module.annihilator P N`.
- `PaperLib.WeylAlgebra.InductiveResolution.exists_cohomEquivExt`,
  `PaperLib.WeylAlgebra.InductiveResolution.exists_cohomLinearEquivExt`: natural additive and
  `R`-linear equivalences between `res.Cohomology Y j` and `Ext^j_R(res.N 0, Y)`.
- `PaperLib.WeylAlgebra.cumulative_finrank_quotient_homogeneous_le`: cumulative `K`-dimension
  growth bound `≤ C * (N + 1) ^ d` for graded pieces of `MvPolynomial ι K ⧸ I`.

## References
* J.-E. Björk, *Rings of Differential Operators*, North-Holland, 1979.
* I. N. Bernstein, *Modules over a ring of differential operators. Study of the fundamental
  solutions of equations with constant coefficients*, Funct. Anal. Appl. 5 (1971), 89–101.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge University Press, 1993.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1986.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994.
-/

public section

open WeylAlgebra CategoryTheory
open scoped Polynomial

namespace PaperLib.WeylAlgebra

section CommutativeExtBounds
universe u v w

private theorem globalDimension_mvPolynomial_fin_le (K : Type u) [Field K] (n : ℕ) :
    TauCeti.globalDimension.{u} (MvPolynomial (Fin n) K) ≤ (n : WithBot ℕ∞) := by
  induction n with
  | zero => rw [globalDimension_eq_of_algEquiv.{u} (MvPolynomial.isEmptyAlgEquiv K (Fin 0)),
      TauCeti.globalDimension_eq_zero_of_isSemisimpleRing.{u} K, Nat.cast_zero]
  | succ n ih =>
    have h1 : TauCeti.globalDimension.{u} (MvPolynomial (Fin n) K)[X] ≤
        TauCeti.globalDimension.{u} (MvPolynomial (Fin n) K) + 1 := by
      rw [globalDimension_eq_of_algEquiv.{u} (TauCeti.OreExtension.polynomialAlgEquiv (k := K)
        (R := MvPolynomial (Fin n) K)).symm]
      exact PaperLib.OreExtension.globalDimension_le_add_one.{u}
        (σ := AlgHom.id K _) Function.bijective_id 0
    rw [globalDimension_eq_of_algEquiv.{u} (MvPolynomial.finSuccEquiv K n)]
    exact h1.trans ((add_le_add ih le_rfl).trans_eq (by rw [← Nat.cast_one, ← Nat.cast_add]))

/-- Every multivariate polynomial ring in finitely many variables over a field is regular. -/
theorem isRegularRing_mvPolynomial (K : Type u) (ι : Type w) [Field K] [Finite ι] :
    IsRegularRing (MvPolynomial ι K) := by
  let _ := Fintype.ofFinite ι; let e := MvPolynomial.renameEquiv K (Fintype.equivFin ι)
  have _ : Small.{u} (MvPolynomial ι K) := small_map e.toEquiv
  exact TauCeti.isRegularRing_of_globalDimension_lt_top (by
    rw [globalDimension_eq_of_algEquiv.{u} e]; exact (globalDimension_mvPolynomial_fin_le K _)
      |>.trans_lt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)))

/-- If a weakly `M`-regular sequence `rs` is contained in `Module.annihilator R N`, then
`Abelian.Ext N M j` vanishes for every `j < rs.length`. -/
theorem subsingleton_ext_of_isWeaklyRegular_subset_annihilator {R : Type u} [CommRing R]
    {N : Type u} [AddCommGroup N] [Module R N] (rs : List R)
    (hrs : ∀ r ∈ rs, r ∈ Module.annihilator R N) :
    ∀ {M : Type u} [AddCommGroup M] [Module R M] {j : ℕ},
      RingTheory.Sequence.IsWeaklyRegular M rs → j < rs.length →
      Subsingleton (Abelian.Ext.{u} (ModuleCat.of R N) (ModuleCat.of R M) j) := by
  induction rs with
  | nil => intro _ _ _ j _ hj; simp at hj
  | cons r rs' ih =>
    intro M _ _ j hreg hj
    obtain ⟨hr, hrs'⟩ := (RingTheory.Sequence.isWeaklyRegular_cons_iff M r rs').mp hreg
    let S := (ModuleCat.of R M).smulShortComplex r
    have hS : S.ShortExact := hr.smulShortComplex_shortExact (M := ModuleCat.of R M)
    have hsmul : ∀ {k : ℕ} (y : Abelian.Ext.{u} (ModuleCat.of R N) (ModuleCat.of R M) k),
        y.comp (Abelian.Ext.mk₀ S.f) (add_zero k) = 0 := fun y ↦ by
      change y.comp (Abelian.Ext.mk₀ (r • 𝟙 (ModuleCat.of R M))) (add_zero _) = 0
      rw [Abelian.Ext.mk₀_smul, Abelian.Ext.comp_smul, Abelian.Ext.comp_mk₀_id]
      exact Abelian.Ext.smul_eq_zero_of_mem_annihilator_left (hrs r List.mem_cons_self) y
    refine subsingleton_iff_forall_eq 0 |>.mpr fun y ↦ ?_; cases j with
    | zero => have _ : Mono S.f := hS.mono_f
              exact Abelian.Ext.postcomp_mk₀_injective_of_mono _ S.f
                ((hsmul y).trans (map_zero _).symm)
    | succ k =>
      have hq := ih (fun a ha ↦ hrs a (List.mem_cons_of_mem r ha)) hrs'
        (Nat.lt_of_succ_lt_succ hj)
      obtain ⟨z, hz⟩ := Abelian.Ext.covariant_sequence_exact₁ (ModuleCat.of R N) hS y (hsmul y) rfl
      exact hz.symm.trans ((@Subsingleton.elim _ hq z 0) ▸ Abelian.Ext.zero_comp _ _ _ _ _)

/-- Height plus quotient Krull dimension equals ambient dimension for primes of finite-type domains
over a field. -/
theorem height_and_quotient_dim_of_finiteType (K P : Type u) [Field K] [CommRing P]
    [IsDomain P] [Algebra K P] [Algebra.FiniteType K P] {d : ℕ}
    (hd : ringKrullDim P = (d : WithBot ℕ∞)) (p : Ideal P) [p.IsPrime] :
    ∃ a b : ℕ, p.height = (a : ℕ∞) ∧ ringKrullDim (P ⧸ p) = (b : WithBot ℕ∞) ∧ a + b = d := by
  have hsum : (p.height : WithBot ℕ∞) + ringKrullDim (P ⧸ p) = d := by
    rw [Ideal.height_add_ringKrullDim_quotient_of_finiteType K p, hd]
  have _ : Nontrivial (P ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr Ideal.IsPrime.ne_top'
  have _ : FiniteRingKrullDim (P ⧸ p) := TauCeti.finiteRingKrullDim_of_finiteType K (P ⧸ p)
  obtain ⟨c, hc⟩ := WithBot.ne_bot_iff_exists.mp (ringKrullDim_ne_bot (R := P ⧸ p))
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp fun h : c = ⊤ ↦
    (ringKrullDim_lt_top (R := P ⧸ p)).ne (hc ▸ h ▸ rfl)
  have hq : ringKrullDim (P ⧸ p) = (b : WithBot ℕ∞) := hc ▸ hb ▸ rfl
  have hp_le : (p.height : WithBot ℕ∞) ≤ d :=
    (le_add_of_nonneg_right (by exact_mod_cast Nat.zero_le b)).trans_eq (hq ▸ hsum)
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp fun ht : p.height = ⊤ ↦
    (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top d)).not_ge
      (by rwa [show (p.height : WithBot ℕ∞) = ⊤ from by rw [ht]; rfl] at hp_le)
  rw [← ha, hq] at hsum; exact ⟨a, b, ha.symm, hq, by exact_mod_cast hsum⟩

/-- Grade vanishing for finite modules over a finite-type regular domain `P`. -/
theorem ext_subsingleton_of_add_supportDim_lt_reg (K P : Type u) [Field K] [CommRing P]
    [IsDomain P] [Algebra K P] [Algebra.FiniteType K P] [IsRegularRing P] {d : ℕ}
    (hd : ringKrullDim P = (d : WithBot ℕ∞)) (N : Type u) [AddCommGroup N] [Module P N]
    [Module.Finite P N] (j : ℕ)
    (hlt : (j : WithBot ℕ∞) + Module.supportDim P N < (d : WithBot ℕ∞)) :
    Subsingleton (Abelian.Ext.{u} (ModuleCat.of P N) (ModuleCat.of P P) j) := by
  have hdepth : ((j + 1 : ℕ) : ℕ∞) ≤ (Module.annihilator P N).depth (ModuleCat.of P P) := by
    rw [Ideal.le_depth_iff_forall_prime]; intro p _ hann; let Pp := Localization.AtPrime p
    have _ : IsRegularLocalRing Pp := IsRegularRing.isRegularLocalRing_localization p
    have hdp : (IsLocalRing.depth (ModuleCat.of Pp (LocalizedModule p.primeCompl P)) : WithBot ℕ∞)
        = (p.height : WithBot ℕ∞) := by
      rw [IsLocalRing.depth_eq_of_linearEquiv (LocalizedModule.equivLocalization p.primeCompl),
        TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim,
        IsLocalization.AtPrime.ringKrullDim_eq_height p Pp]
    obtain ⟨a, b, ha, hb, _⟩ := height_and_quotient_dim_of_finiteType K P hd p
    have hq_le : ringKrullDim (P ⧸ p) ≤ Module.supportDim P N := by
      rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator, ringKrullDim_quotient,
        ringKrullDim_quotient]
      exact Order.krullDim_le_of_strictMono (fun q ↦ ⟨q.1, hann.trans q.2⟩) (fun _ _ h ↦ h)
    have hp_lt : (j : WithBot ℕ∞) + b < d := lt_of_le_of_lt (by rw [← hb]; gcongr) hlt
    norm_cast at hp_lt
    rw [show IsLocalRing.depth (ModuleCat.of Pp (LocalizedModule p.primeCompl P)) = (a : ℕ∞) from
      WithBot.coe_injective (by rw [hdp, ha])]; exact_mod_cast (by omega : j + 1 ≤ a)
  obtain ⟨rs, _, hrs, hreg⟩ :=
    Ideal.exists_isWeaklyRegular_of_le_depth (Module.annihilator P N) (ModuleCat.of P P) hdepth
  exact subsingleton_ext_of_isWeaklyRegular_subset_annihilator rs hrs hreg (by omega)

private theorem ringKrullDim_mvPolynomial_sum (K σ : Type u) [Field K] [Fintype σ] :
    ringKrullDim (MvPolynomial (σ ⊕ σ) K) = ((2 * Fintype.card σ : ℕ) : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite (R := K) (ι := σ ⊕ σ),
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_sum, Fintype.card_eq_nat_card, two_mul]

/-- **Grade vanishing over `MvPolynomial (σ ⊕ σ) K`**: if `N` is a finite
`MvPolynomial (σ ⊕ σ) K`-module and `j + supportDim N < 2 * |σ|`, then `Ext^j_P(N, P)` vanishes. -/
theorem ext_subsingleton_of_add_supportDim_lt_mvPolynomial (K σ : Type u) [Field K] [Fintype σ]
    (N : Type u) [AddCommGroup N] [Module (MvPolynomial (σ ⊕ σ) K) N]
    [Module.Finite (MvPolynomial (σ ⊕ σ) K) N] (j : ℕ)
    (hlt : (j : WithBot ℕ∞) + Module.supportDim (MvPolynomial (σ ⊕ σ) K) N <
      ((2 * Fintype.card σ : ℕ) : WithBot ℕ∞)) :
    Subsingleton (Abelian.Ext.{u} (ModuleCat.of (MvPolynomial (σ ⊕ σ) K) N)
      (ModuleCat.of (MvPolynomial (σ ⊕ σ) K) (MvPolynomial (σ ⊕ σ) K)) j) :=
  let _ : IsRegularRing (MvPolynomial (σ ⊕ σ) K) := isRegularRing_mvPolynomial K (σ ⊕ σ)
  ext_subsingleton_of_add_supportDim_lt_reg K (MvPolynomial (σ ⊕ σ) K)
    (ringKrullDim_mvPolynomial_sum K σ) N j hlt

section ExtLocalizationLocal
variable {R : Type u} [CommRing R] (S : Submonoid R)
private theorem mkInvMul (c s t : S) : Localization.mk 1 (c * (s * t)) *
    algebraMap R (Localization S) c * algebraMap R (Localization S) t = Localization.mk 1 s := by
  rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul]; ring⟩
variable [Small.{v} R]
private noncomputable abbrev locF := ModuleCat.localizedModuleFunctor.{v} S
private instance instSmallLoc : Small.{v} (Localization S) :=
  small_of_surjective Localization.mkHom_surjective
private theorem localizedModuleMap_smul_id (M : ModuleCat.{v} R) (r : R) :
    ModuleCat.localizedModuleMap S (r • 𝟙 M) =
      algebraMap R (Localization S) r • 𝟙 (M.localizedModule S) := by
  apply ModuleCat.hom_ext; apply LinearMap.restrictScalars_injective R
  apply IsLocalizedModule.linearMap_ext S (M.localizedModuleMkLinearMap S)
    (M.localizedModuleMkLinearMap S); ext m
  change (IsLocalizedModule.mapExtendScalars S (M.localizedModuleMkLinearMap S)
    (M.localizedModuleMkLinearMap S) (Localization S) (r • 𝟙 M).hom) _ = _
  rw [IsLocalizedModule.mapExtendScalars_apply_apply]; simp [algebraMap_smul]
private theorem mapLocSmul {N M : ModuleCat.{v} R} {i : ℕ} (r : R) (x : Abelian.Ext.{v} N M i) :
    (r • x).mapExactFunctor (locF S) =
      algebraMap R (Localization S) r • x.mapExactFunctor (locF S) := by
  have h1 : (locF S).map (r • 𝟙 M) = algebraMap R (Localization S) r • 𝟙 ((locF S).obj M) :=
    localizedModuleMap_smul_id S M r
  rw [Abelian.Ext.smul_eq_comp_mk₀ x r, Abelian.Ext.mapExactFunctor_comp,
    Abelian.Ext.mapExactFunctor_mk₀, h1, ← Abelian.Ext.smul_eq_comp_mk₀]
private noncomputable def locToExt (N M : ModuleCat.{v} R) (i : ℕ) :
    LocalizedModule S (Abelian.Ext.{v} N M i) →ₗ[Localization S]
      Abelian.Ext.{v} ((locF S).obj N) ((locF S).obj M) i where
  toFun p := p.liftOn (fun q ↦ Localization.mk 1 q.2 • q.1.mapExactFunctor (locF S))
    fun ⟨_, s⟩ ⟨_, t⟩ ⟨c, hc⟩ ↦ by
      have hm := congrArg (Abelian.Ext.mapExactFunctor (locF S)) hc
      simp only [Submonoid.smul_def, mapLocSmul] at hm
      have key := congrArg (Localization.mk 1 (c * (s * t)) • ·) hm
      change Localization.mk 1 (c * (s * t)) • _ = Localization.mk 1 (c * (s * t)) • _ at key
      rwa [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, mkInvMul S c s t, mul_comm s t,
        mkInvMul S c t s] at key
  map_add' p q := by
    induction p using LocalizedModule.induction_on with | h x s => ?_
    induction q using LocalizedModule.induction_on with | h y t => ?_
    rw [LocalizedModule.mk_add_mk]
    change Localization.mk 1 (s * t) • ((t : R) • x + (s : R) • y).mapExactFunctor _ =
      Localization.mk 1 s • x.mapExactFunctor _ + Localization.mk 1 t • y.mapExactFunctor _
    rw [Abelian.Ext.mapExactFunctor_add, smul_add, mapLocSmul, mapLocSmul, ← mul_smul, ← mul_smul]
    congr 2; · simpa using mkInvMul S 1 s t
    · rw [mul_comm s t]; simpa using mkInvMul S 1 t s
  map_smul' a p := by
    induction p using LocalizedModule.induction_on with | h x s => ?_
    induction a using Localization.induction_on with | H r => ?_
    rcases r with ⟨r, u⟩; rw [LocalizedModule.mk_smul_mk]
    change Localization.mk 1 (u * s) • (r • x).mapExactFunctor _ =
      Localization.mk r u • (Localization.mk 1 s • x.mapExactFunctor _)
    rw [mapLocSmul, ← mul_smul, ← mul_smul]; congr 1
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul]; ring⟩
private theorem bijLocExt0 [IsNoetherianRing R] (N M : ModuleCat.{v} R) [Module.Finite R N] :
    Function.Bijective (locToExt S N M 0) := by
  have _ : Module.FinitePresentation R N := Module.finitePresentation_of_finite R N
  let e₀ : Abelian.Ext.{v} N M 0 ≃ₗ[R] (N →ₗ[R] M) :=
    Abelian.Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
  let eS : Abelian.Ext.{v} ((locF S).obj N) ((locF S).obj M) 0 ≃ₗ[Localization S]
      (N.localizedModule S →ₗ[Localization S] M.localizedModule S) :=
    Abelian.Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
  let locMap := IsLocalizedModule.mapExtendScalars S (N.localizedModuleMkLinearMap S)
    (M.localizedModuleMkLinearMap S) (Localization S)
  let isoLoc := (IsLocalizedModule.iso S locMap).extendScalarsOfIsLocalization S (Localization S)
  suffices h : eS.toLinearMap ∘ₗ locToExt S N M 0 =
      isoLoc.toLinearMap ∘ₗ LocalizedModule.map S e₀.toLinearMap by
    have hbij : Function.Bijective (eS.toLinearMap ∘ₗ locToExt S N M 0) := h ▸
      isoLoc.bijective.comp (IsLocalizedModule.mapEquiv S (LocalizedModule.mkLinearMap S _)
        (LocalizedModule.mkLinearMap S _) (Localization S) e₀).bijective
    exact (Function.Bijective.of_comp_iff' eS.bijective _).mp hbij
  ext p m; induction p using LocalizedModule.induction_on with | h x s => ?_
  rcases (Abelian.Ext.mk₀_bijective N M).2 x with ⟨f, rfl⟩
  have hmk : LocalizedModule.mk (e₀.toLinearMap (Abelian.Ext.mk₀ f)) s = Localization.mk 1 s •
      LocalizedModule.mkLinearMap S (N →ₗ[R] M) (e₀ (Abelian.Ext.mk₀ f)) := by
    rw [LinearEquiv.coe_coe, LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_smul_mk,
      one_smul, mul_one]
  change eS (Localization.mk 1 s • (Abelian.Ext.mk₀ f).mapExactFunctor (locF S)) m = isoLoc
    (LocalizedModule.map S e₀.toLinearMap (LocalizedModule.mk (Abelian.Ext.mk₀ f) s)) m
  rw [LocalizedModule.map_mk, hmk, map_smul, map_smul, Abelian.Ext.mapExactFunctor_mk₀,
    LinearMap.smul_apply, LinearMap.smul_apply]; congr 1
  have hf0 := (Abelian.Ext.mk₀_bijective N M).1
    (Abelian.Ext.mk₀_linearEquiv₀_apply (R := R) (Abelian.Ext.mk₀ f))
  have hfS := (Abelian.Ext.mk₀_bijective ((locF S).obj N) ((locF S).obj M)).1
    (Abelian.Ext.mk₀_linearEquiv₀_apply (R := Localization S) (Abelian.Ext.mk₀ ((locF S).map f)))
  have heS : eS (Abelian.Ext.mk₀ ((locF S).map f)) = (ModuleCat.localizedModuleMap S f).hom := by
    change ModuleCat.homLinearEquiv (S := Localization S)
      (Abelian.Ext.linearEquiv₀ (R := Localization S) (Abelian.Ext.mk₀ ((locF S).map f))) = _
    rw [hfS]; rfl
  rw [heS, show isoLoc (LocalizedModule.mkLinearMap S (N →ₗ[R] M) (e₀ (Abelian.Ext.mk₀ f))) =
    locMap f.hom by simp [isoLoc, e₀, hf0]]; rfl
private theorem locToExt_nat {A B M : ModuleCat.{v} R} {d i k : ℕ} (h : d + i = k)
    (α : Abelian.Ext.{v} A B d) (p : LocalizedModule S (Abelian.Ext.{v} B M i)) :
    (α.mapExactFunctor (locF S)).comp (locToExt S B M i p) h = locToExt S A M k
      (LocalizedModule.map S (Abelian.Ext.precompOfLinear α R M h) p) := by
  induction p using LocalizedModule.induction_on with | h x s => ?_
  rw [LocalizedModule.map_mk]
  change (α.mapExactFunctor (locF S)).comp (Localization.mk 1 s • x.mapExactFunctor (locF S)) h =
    Localization.mk 1 s • (α.comp x h).mapExactFunctor (locF S)
  rw [Abelian.Ext.comp_smul, Abelian.Ext.mapExactFunctor_comp]
private theorem bijLocExt [IsNoetherianRing R] (N M : ModuleCat.{v} R) [Module.Finite R N]
    (i : ℕ) : Function.Bijective (locToExt S N M i) := by
  induction i generalizing N with
  | zero => exact bijLocExt0 S N M
  | succ i ih =>
    obtain ⟨_, _, _, _, _, g, surjg⟩ := Module.exists_finite_presentation R N
    let T := g.shortComplexKer; have hT : T.ShortExact := LinearMap.shortExact_shortComplexKer surjg
    have projP : Projective T.X₂ := ModuleCat.projective_of_categoryTheory_projective T.X₂
    let TS := T.map (locF S); have hTS : TS.ShortExact := hT.map_of_exact (locF S)
    have _ : Projective TS.X₂ := (locF S).projective_obj_of_projective projP
    let α := Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ T.f) R M (zero_add i)
    let β := Abelian.Ext.precompOfLinear hT.extClass R M (add_comm 1 i)
    let αS := Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ TS.f) (Localization S)
      ((locF S).obj M) (zero_add i)
    let βS := Abelian.Ext.precompOfLinear hTS.extClass (Localization S)
      ((locF S).obj M) (add_comm 1 i)
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
      (LocalizedModule.map S α).toAddMonoidHom (LocalizedModule.map S β).toAddMonoidHom
      αS.toAddMonoidHom βS.toAddMonoidHom (locToExt S T.X₂ M i).toAddMonoidHom
      (locToExt S T.X₁ M i).toAddMonoidHom (locToExt S N M (i + 1)).toAddMonoidHom
      (AddMonoidHom.ext fun p ↦ by
        have h := locToExt_nat S (zero_add i) (Abelian.Ext.mk₀ T.f) p
        rwa [Abelian.Ext.mapExactFunctor_mk₀] at h)
      (AddMonoidHom.ext fun p ↦ by
        have h := locToExt_nat S (add_comm 1 i) hT.extClass p
        rwa [Abelian.Ext.mapExactFunctor_extClass] at h)
      (IsLocalizedModule.map_exact S (LocalizedModule.mkLinearMap S _)
        (LocalizedModule.mkLinearMap S _) (LocalizedModule.mkLinearMap S _) α β
        ((ShortComplex.ab_exact_iff_function_exact _).mp
          (Abelian.Ext.contravariant_sequence_exact₁' hT M i (i + 1) (add_comm 1 i))))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Abelian.Ext.contravariant_sequence_exact₁' hTS ((locF S).obj M) i (i + 1) (add_comm 1 i)))
      (ih T.X₂).surjective (ih T.X₁)
      (LocalizedModule.map_surjective S β fun y ↦ Abelian.Ext.contravariant_sequence_exact₃ hT M y
        (Abelian.Ext.eq_zero_of_projective _) (add_comm 1 i))
      fun y ↦ Abelian.Ext.contravariant_sequence_exact₃ hTS ((locF S).obj M) y
        (Abelian.Ext.eq_zero_of_projective _) (add_comm 1 i)
private noncomputable def locExtEquiv [IsNoetherianRing R] (N M : ModuleCat.{v} R)
    [Module.Finite R N] (i : ℕ) : LocalizedModule S (Abelian.Ext.{v} N M i) ≃ₗ[Localization S]
      Abelian.Ext.{v} ((locF S).obj N) ((locF S).obj M) i :=
  LinearEquiv.ofBijective (locToExt S N M i) (bijLocExt S N M i)
end ExtLocalizationLocal

/-- Localization of `Ext^j_P(N, P)` at a prime `p` vanishes whenever `p.height < j`. -/
theorem subLocExt (P : Type u) [CommRing P] [IsRegularRing P] (N : Type u) [AddCommGroup N]
    [Module P N] [Module.Finite P N] (p : Ideal P) [p.IsPrime] {j ht : ℕ}
    (hht : p.height = (ht : ℕ∞)) (hlt : ht < j) : Subsingleton (LocalizedModule p.primeCompl
      (Abelian.Ext.{u} (ModuleCat.of P N) (ModuleCat.of P P) j)) := by
  let Pp := Localization.AtPrime p
  have _ : IsRegularLocalRing Pp := IsRegularRing.isRegularLocalRing_localization p
  have _ := (TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE.{u} Pp ht).mp (by
    rw [TauCeti.IsRegularLocalRing.globalDimension_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height p Pp, hht]; rfl)
    ((locF.{u, u} p.primeCompl).obj (ModuleCat.of P N))
  have _ : HasProjectiveDimensionLT ((locF.{u, u} p.primeCompl).obj (ModuleCat.of P N)) j :=
    hasProjectiveDimensionLT_of_ge _ (ht + 1) j (by omega)
  exact (locExtEquiv p.primeCompl (ModuleCat.of P N) (ModuleCat.of P P) j).toEquiv
    |>.subsingleton_congr.mpr (subsingleton_iff_forall_eq 0 |>.mpr fun x ↦
      Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT x j le_rfl)

/-- Support dimension bound for `Ext^j_P(N, P)` over a finite-type regular domain `P`. -/
theorem supportDim_ext_le_reg (K P : Type u) [Field K] [CommRing P] [IsDomain P]
    [Algebra K P] [Algebra.FiniteType K P] [IsRegularRing P] {d : ℕ}
    (hd : ringKrullDim P = (d : WithBot ℕ∞)) (N : Type u) [AddCommGroup N] [Module P N]
    [Module.Finite P N] (j : ℕ) :
    Module.supportDim P (Abelian.Ext.{u} (ModuleCat.of P N) (ModuleCat.of P P) j) ≤
      if j ≤ d then ((d - j : ℕ) : WithBot ℕ∞) else ⊥ := by
  let E := Abelian.Ext.{u} (ModuleCat.of P N) (ModuleCat.of P P) j
  have hp_bound : ∀ p ∈ Module.support P E, j ≤ d ∧
      ringKrullDim (P ⧸ p.asIdeal) ≤ ((d - j : ℕ) : WithBot ℕ∞) := fun p hp ↦ by
    obtain ⟨ht, q, hht, hq, _⟩ := height_and_quotient_dim_of_finiteType K P hd p.asIdeal
    have hj : j ≤ ht := by
      by_contra hlt; exact absurd (subLocExt P N p.asIdeal hht (by omega))
        (not_subsingleton_iff_nontrivial.mpr (Module.mem_support_iff.mp hp))
    rw [hq]; exact ⟨by omega, by exact_mod_cast (by omega : q ≤ d - j)⟩
  split_ifs with hj_card
  · rw [Module.supportDim, Order.krullDim]; refine iSup_le fun c ↦ ?_
    have hc_le : (c.length : WithBot ℕ∞) ≤ ringKrullDim (P ⧸ (c 0).1.asIdeal) := by
      rw [ringKrullDim_quotient]; exact le_iSup (fun s : LTSeries _ ↦ (s.length : WithBot ℕ∞))
        ⟨c.length, fun i ↦ ⟨(c i).1, c.monotone (Fin.zero_le i)⟩, c.step⟩
    exact hc_le.trans (hp_bound (c 0).1 (c 0).2).2
  · rw [Module.supportDim, Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ hj_card (hp_bound p hp).1,
      Order.krullDim_eq_bot_iff.mpr inferInstance]

/-- **Ext support dimension bound over `MvPolynomial (σ ⊕ σ) K`**: for any finite
`P`-module `N`, `supportDim P (Ext^j_P(N, P)) ≤ 2 * |σ| - j` (and `= ⊥` when `j > 2 * |σ|`). -/
theorem supportDim_ext_le_mvPolynomial (K σ : Type u) [Field K] [Fintype σ]
    (N : Type u) [AddCommGroup N] [Module (MvPolynomial (σ ⊕ σ) K) N]
    [Module.Finite (MvPolynomial (σ ⊕ σ) K) N] (j : ℕ) :
    Module.supportDim (MvPolynomial (σ ⊕ σ) K)
      (Abelian.Ext.{u} (ModuleCat.of (MvPolynomial (σ ⊕ σ) K) N)
        (ModuleCat.of (MvPolynomial (σ ⊕ σ) K) (MvPolynomial (σ ⊕ σ) K)) j) ≤
      if j ≤ 2 * Fintype.card σ then ((2 * Fintype.card σ - j : ℕ) : WithBot ℕ∞) else ⊥ :=
  let _ : IsRegularRing (MvPolynomial (σ ⊕ σ) K) := isRegularRing_mvPolynomial K (σ ⊕ σ)
  supportDim_ext_le_reg K (MvPolynomial (σ ⊕ σ) K) (ringKrullDim_mvPolynomial_sum K σ) N j

section RegularLocalMinimalPrimeExt
/-- Vanishing of `Ext^j_R(M, R^r)` from vanishing of `Ext^j_R(M, R)`. -/
theorem subsingleton_ext_pi_of_self {R : Type u} [Ring R] (M : ModuleCat.{u} R) (j : ℕ)
    (hself : Subsingleton (Abelian.Ext.{u} M (ModuleCat.of R R) j)) :
    ∀ r : ℕ, Subsingleton (Abelian.Ext.{u} M (ModuleCat.of R (Fin r → R)) j)
  | 0 => subsingleton_iff_forall_eq 0 |>.mpr fun y ↦ by
    have h0 : 𝟙 (ModuleCat.of R (Fin 0 → R)) = 0 :=
      ModuleCat.hom_ext (LinearMap.ext fun _ ↦ funext fun i ↦ Fin.elim0 i)
    rw [← Abelian.Ext.comp_mk₀_id y, h0, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
  | r + 1 => by
    have ih := subsingleton_ext_pi_of_self M j hself r
    let f : R →ₗ[R] (Fin (r + 1) → R) := ⟨⟨fun x ↦ Fin.cons x 0, fun _ _ ↦ by
      ext i; cases i using Fin.cases <;> simp⟩, fun _ _ ↦ by
      ext i; cases i using Fin.cases <;> simp [smul_eq_mul]⟩
    let g : (Fin (r + 1) → R) →ₗ[R] (Fin r → R) := ⟨⟨Fin.tail, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let S : ShortComplex (ModuleCat.{u} R) :=
      { X₁ := ModuleCat.of R R, X₂ := ModuleCat.of R (Fin (r + 1) → R)
        X₃ := ModuleCat.of R (Fin r → R), f := ModuleCat.ofHom f, g := ModuleCat.ofHom g
        zero := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ funext fun _ ↦ rfl) }
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
      (fun v ↦ ⟨fun hv ↦ ⟨v 0, funext fun i ↦ by
          change Fin.tail v = 0 at hv; cases i using Fin.cases with
          | zero => rfl | succ k => exact (congrFun hv k).symm⟩,
        fun ⟨_, hx⟩ ↦ hx ▸ funext fun _ ↦ rfl⟩)
      (fun a b hab ↦ by change f a = f b at hab; simpa [f] using congrFun hab 0)
      fun w ↦ ⟨Fin.cons 0 w, funext fun _ ↦ rfl⟩
    refine subsingleton_iff_forall_eq 0 |>.mpr fun y ↦ ?_
    obtain ⟨z, hz⟩ := Abelian.Ext.covariant_sequence_exact₂ M hS y (@Subsingleton.elim _ ih _ 0)
    exact hz.symm.trans ((@Subsingleton.elim _ hself z 0) ▸ Abelian.Ext.zero_comp _ _ _ _ _)

/-- Over a left Noetherian ring `R`, if `HasProjectiveDimensionLE M n₀` and `Ext^j_R(M, R) = 0` for
all `j ≥ k`, then `Ext^j_R(M, L) = 0` for every finite `R`-module `L` and all `j ≥ k`. -/
theorem subsingleton_ext_finite_of_forall_ge {R : Type u} [Ring R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) (n₀ : ℕ) [HasProjectiveDimensionLE M n₀] (k : ℕ)
    (hself : ∀ j ≥ k, Subsingleton (Abelian.Ext.{u} M (ModuleCat.of R R) j)) :
    ∀ (L : ModuleCat.{u} R), Module.Finite R L → ∀ j ≥ k, Subsingleton (Abelian.Ext.{u} M L j) := by
  have aux : ∀ d (j : ℕ) (L : ModuleCat.{u} R) [Module.Finite R L],
      k ≤ j → n₀ + 1 ≤ j + d → Subsingleton (Abelian.Ext.{u} M L j) := by
    intro d; induction d with
    | zero => intro j L _ _ hd; have _ : HasProjectiveDimensionLT M (n₀ + 1) :=
        ‹HasProjectiveDimensionLE M n₀›; exact subsingleton_iff_forall_eq 0 |>.mpr fun e ↦
        Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT e (n₀ + 1) (by omega)
    | succ d ih =>
      intro j L _ hkj hd; obtain ⟨r, g, surjg⟩ := Module.Finite.exists_fin' R L
      let S := g.shortComplexKer; have hS := LinearMap.shortExact_shortComplexKer surjg
      have _ : IsNoetherian R (Fin r → R) := isNoetherian_of_isNoetherianRing_of_finite R _
      have _ : Module.Finite R (LinearMap.ker g) :=
        Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
      have ih1 := ih (j + 1) S.X₁ (by omega) (by omega)
      have hp := subsingleton_ext_pi_of_self M j (hself j hkj) r
      refine subsingleton_iff_forall_eq 0 |>.mpr fun y ↦ ?_
      obtain ⟨z, hz⟩ :=
        Abelian.Ext.covariant_sequence_exact₃ M hS y rfl (@Subsingleton.elim _ ih1 _ 0)
      exact hz.symm.trans ((@Subsingleton.elim _ hp z 0) ▸ Abelian.Ext.zero_comp _ _ _ _ _)
  intro L _ j hjk; exact aux (n₀ + 1) j L hjk (by omega)

private theorem ntExtReg (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    Nontrivial (Abelian.Ext.{u} (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R))
      (ModuleCat.of R R) (IsLocalRing.maximalIdeal R).spanFinrank) := by
  let h := (IsLocalRing.maximalIdeal R).spanFinrank
  let eSh := Shrink.linearEquiv R (R ⧸ IsLocalRing.maximalIdeal R)
  let Msh := ModuleCat.of R (Shrink.{u} (R ⧸ IsLocalRing.maximalIdeal R))
  have hpd : projectiveDimension Msh = (h : WithBot ℕ∞) := by
    rw [TauCeti.IsRegularLocalRing.projectiveDimension_quotient_maximalIdeal_eq_ringKrullDim.{u},
      ← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)]
  have _ : HasProjectiveDimensionLE Msh h := (projectiveDimension_le_iff Msh h).mp hpd.le
  have _ : Module.Finite R Msh := Module.Finite.equiv eSh.symm
  have hnt : Nontrivial (Abelian.Ext.{u} Msh (ModuleCat.of R R) h) := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have hall : ∀ j ≥ h, Subsingleton (Abelian.Ext.{u} Msh (ModuleCat.of R R) j) := fun j hj ↦ by
      rcases eq_or_lt_of_le hj with rfl | hgt
      · exact hsub
      · have _ : HasProjectiveDimensionLT Msh (h + 1) := ‹HasProjectiveDimensionLE Msh h›
        exact subsingleton_iff_forall_eq 0 |>.mpr fun e ↦
          Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT e (h + 1) hgt
    exact (projectiveDimension_lt_iff.mpr
      (ModuleCat.hasProjectiveDimensionLT_of_subsingleton_ext_finite Msh h
        (fun L hL ↦ subsingleton_ext_finite_of_forall_ge Msh h h hall L hL h le_rfl))).ne hpd
  exact (TauCeti.extAddEquivOfIso eSh.toModuleIso (Iso.refl _) h).symm.toEquiv.nontrivial

/-- Nonvanishing of localized `Ext^{ht}_P(N, P)` at a minimal prime `p` of `Module.annihilator P N`
of height `ht` over a regular ring `P`. -/
theorem nontrivial_ext_of_mem_minimalPrimes_reg (P : Type u) [CommRing P] [IsRegularRing P]
    (N : Type u) [AddCommGroup N] [Module P N] [Module.Finite P N] (p : Ideal P) [p.IsPrime]
    (hp : p ∈ (Module.annihilator P N).minimalPrimes) (ht : ℕ) (hht : p.height = (ht : ℕ∞)) :
    Nontrivial (LocalizedModule p.primeCompl
      (Abelian.Ext.{u} (ModuleCat.of P N) (ModuleCat.of P P) ht)) := by
  let Pp := Localization.AtPrime p; let Lp := LocalizedModule p.primeCompl N
  have _ : IsRegularLocalRing Pp := IsRegularRing.isRegularLocalRing_localization p
  have _ : Module.Finite Pp Lp :=
    Module.Finite.of_isLocalizedModule p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl N)
  have _ : Nontrivial Lp := (Module.mem_support_iff (p := ⟨p, inferInstance⟩)).mp
    (Module.mem_support_iff_of_finite.mpr hp.1.2)
  have hdep0 : IsLocalRing.depth (ModuleCat.of Pp Lp) = 0 := nonpos_iff_eq_zero.mp (by
    exact_mod_cast (IsLocalRing.depth_le_supportDim (R := Pp) (M := Lp)).trans
      ((Module.supportDim_localizedModule_nonpos_iff (R := P) (M := N) hp.1.2).mpr hp))
  obtain ⟨q, hq_ass, hq_le⟩ := (Ideal.depth_eq_zero_iff_exists_associatedPrimes
    (IsLocalRing.maximalIdeal Pp) (ModuleCat.of Pp Lp)).mp hdep0
  rw [((IsLocalRing.maximalIdeal.isMaximal Pp).eq_of_le
    hq_ass.isPrime.ne_top hq_le).symm] at hq_ass
  obtain ⟨_, ι, hι_inj⟩ := (isAssociatedPrime_iff_exists_injective_linearMap _ Lp).mp hq_ass
  let S : ShortComplex (ModuleCat.{u} Pp) :=
    { X₁ := ModuleCat.of Pp (Pp ⧸ IsLocalRing.maximalIdeal Pp), X₂ := ModuleCat.of Pp Lp
      X₃ := ModuleCat.of Pp (Lp ⧸ LinearMap.range ι), f := ModuleCat.ofHom ι
      g := ModuleCat.ofHom (LinearMap.range ι).mkQ
      zero := ModuleCat.hom_ext (LinearMap.ext fun x ↦
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩) }
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (fun _ ↦ ⟨fun hy ↦ LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp hy),
      fun ⟨x, hx⟩ ↦ hx ▸ (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩⟩)
    hι_inj (Submodule.mkQ_surjective _)
  have hht_eq : (IsLocalRing.maximalIdeal Pp).spanFinrank = ht := by
    have hkr := _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := Pp)
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p Pp, hht] at hkr; exact_mod_cast hkr
  have _ := (TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE.{u} Pp ht).mp (by
    rw [TauCeti.IsRegularLocalRing.globalDimension_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height p Pp, hht]; exact le_rfl)
    (ModuleCat.of Pp (Lp ⧸ LinearMap.range ι))
  have hvan : Subsingleton (Abelian.Ext.{u} (ModuleCat.of Pp (Lp ⧸ LinearMap.range ι))
      (ModuleCat.of Pp Pp) (ht + 1)) := subsingleton_iff_forall_eq 0 |>.mpr fun a ↦
    Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT a _ le_rfl
  obtain ⟨y₁, y₂, hy⟩ := hht_eq ▸ ntExtReg Pp
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS (ModuleCat.of Pp Pp) y₁
    (add_comm 1 ht) (@Subsingleton.elim _ hvan _ 0)
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS (ModuleCat.of Pp Pp) y₂
    (add_comm 1 ht) (@Subsingleton.elim _ hvan _ 0)
  have _ : Nontrivial (Abelian.Ext.{u} (ModuleCat.of Pp Lp) (ModuleCat.of Pp Pp) ht) :=
    ⟨⟨x₁, x₂, fun h ↦ hy (hx₁.symm.trans (h ▸ hx₂))⟩⟩
  let isoM := fun (M : ModuleCat.{u} P) ↦ (IsLocalizedModule.iso p.primeCompl
    (M.localizedModuleMkLinearMap p.primeCompl)).extendScalarsOfIsLocalization p.primeCompl Pp
  exact @Equiv.nontrivial _ _
    (locExtEquiv p.primeCompl (ModuleCat.of P N) (ModuleCat.of P P) ht).toEquiv
    (TauCeti.extAddEquivOfIso (isoM (ModuleCat.of P N)).toModuleIso
      ((LocalizedModule.equivLocalization p.primeCompl).symm.trans
        (isoM (ModuleCat.of P P))).toModuleIso ht).symm.toEquiv.nontrivial
end RegularLocalMinimalPrimeExt
end CommutativeExtBounds

section CohomologyExtBridge
universe u
/-- Inductive projective resolution over a ring `R` supporting dual cohomology comparison. -/
structure InductiveResolution (R : Type u) [Ring R] where
  /-- Syzygy modules `N k` (`N 0` is the resolved module). -/
  N : ℕ → Type u
  /-- Additive commutative group instance on `N k`. -/
  [addN : ∀ k, AddCommGroup (N k)]
  /-- Left `R`-module instance on `N k`. -/
  [modN : ∀ k, Module R (N k)]
  /-- Projective resolution terms `F k`. -/
  F : ℕ → Type u
  /-- Additive commutative group instance on `F k`. -/
  [addF : ∀ k, AddCommGroup (F k)]
  /-- Left `R`-module instance on `F k`. -/
  [modF : ∀ k, Module R (F k)]
  /-- Projectivity of `F k`. -/
  [projF : ∀ k, Module.Projective R (F k)]
  /-- Augmentation / syzygy quotient maps `F k →ₗ[R] N k`. -/
  π : ∀ k, F k →ₗ[R] N k
  /-- Surjectivity of `π k`. -/
  surj : ∀ k, Function.Surjective (π k)
  /-- Syzygy inclusions `N (k + 1) →ₗ[R] F k`. -/
  ι : ∀ k, N (k + 1) →ₗ[R] F k
  /-- Injectivity of `ι k`. -/
  inj : ∀ k, Function.Injective (ι k)
  /-- Exactness of `0 → N (k + 1) → F k → N k → 0`. -/
  exact : ∀ k, Function.Exact (ι k) (π k)
attribute [instance] InductiveResolution.addN InductiveResolution.modN
  InductiveResolution.addF InductiveResolution.modF InductiveResolution.projF

section
variable {R : Type u} [Ring R]
/-- One-step shift of an `InductiveResolution R`. -/
@[expose] noncomputable def InductiveResolution.shift (res : InductiveResolution R) :
    InductiveResolution R :=
  ⟨fun k ↦ res.N (k + 1), fun k ↦ res.F (k + 1), fun k ↦ res.π (k + 1), fun k ↦ res.surj (k + 1),
   fun k ↦ res.ι (k + 1), fun k ↦ res.inj (k + 1), fun k ↦ res.exact (k + 1)⟩

@[simp] theorem InductiveResolution.shift_N (res : InductiveResolution R) (k : ℕ) :
    res.shift.N k = res.N (k + 1) := rfl

@[simp] theorem InductiveResolution.shift_F (res : InductiveResolution R) (k : ℕ) :
    res.shift.F k = res.F (k + 1) := rfl

/-- Resolution differential `F (k + 1) →ₗ[R] F k`. -/
@[expose] def InductiveResolution.diff (res : InductiveResolution R) (k : ℕ) :
    res.F (k + 1) →ₗ[R] res.F k :=
  (res.ι k).comp (res.π (k + 1))

@[simp] theorem InductiveResolution.diff_apply (res : InductiveResolution R) (k : ℕ)
    (x : res.F (k + 1)) : res.diff k x = res.ι k (res.π (k + 1) x) := rfl

/-- Dual cochain differential `(F k →ₗ[R] Y) →+ (F (k + 1) →ₗ[R] Y)`. -/
@[expose] def InductiveResolution.dualDiff (res : InductiveResolution R) (Y : Type u)
    [AddCommGroup Y] [Module R Y] (k : ℕ) : (res.F k →ₗ[R] Y) →+ (res.F (k + 1) →ₗ[R] Y) :=
  ⟨⟨fun φ ↦ φ.comp (res.diff k), by ext; simp⟩, fun _ _ ↦ by ext; simp⟩

@[simp] theorem InductiveResolution.dualDiff_apply (res : InductiveResolution R) (Y : Type u)
    [AddCommGroup Y] [Module R Y] (k : ℕ) (φ : res.F k →ₗ[R] Y) :
    res.dualDiff Y k φ = φ.comp (res.diff k) := rfl

/-- Incoming coboundary subgroup in degree `k`. -/
@[expose] def InductiveResolution.prevDualRange (res : InductiveResolution R) (Y : Type u)
    [AddCommGroup Y] [Module R Y] : (k : ℕ) → AddSubgroup (res.F k →ₗ[R] Y)
  | 0 => ⊥ | k + 1 => (res.dualDiff Y k).range

@[simp] theorem InductiveResolution.prevDualRange_zero (res : InductiveResolution R) (Y : Type u)
    [AddCommGroup Y] [Module R Y] : res.prevDualRange Y 0 = ⊥ := rfl

@[simp] theorem InductiveResolution.prevDualRange_succ (res : InductiveResolution R) (Y : Type u)
    [AddCommGroup Y] [Module R Y] (k : ℕ) :
    res.prevDualRange Y (k + 1) = (res.dualDiff Y k).range := rfl

/-- Degree-`j` cohomology group `ker d^j / im d^{j-1}` of `Hom_R(F_•, Y)`. -/
@[expose] noncomputable def InductiveResolution.Cohomology (res : InductiveResolution R)
    (Y : Type u) [AddCommGroup Y] [Module R Y] (j : ℕ) :=
  (res.dualDiff Y j).ker ⧸ (res.prevDualRange Y j).comap (res.dualDiff Y j).ker.subtype

/-- Definitional expansion of `InductiveResolution.Cohomology`. -/
theorem InductiveResolution.Cohomology_def (res : InductiveResolution R) (Y : Type u)
    [AddCommGroup Y] [Module R Y] (j : ℕ) :
    res.Cohomology Y j = ((res.dualDiff Y j).ker ⧸
      (res.prevDualRange Y j).comap (res.dualDiff Y j).ker.subtype) := by rfl

/-- Additive group structure on `InductiveResolution.Cohomology`. -/
noncomputable instance InductiveResolution.instAddCommGroupCohomology
    (res : InductiveResolution R) (Y : Type u) [AddCommGroup Y] [Module R Y] (j : ℕ) :
    AddCommGroup (res.Cohomology Y j) :=
  inferInstanceAs <| AddCommGroup ((res.dualDiff Y j).ker ⧸
    (res.prevDualRange Y j).comap (res.dualDiff Y j).ker.subtype)

/-- Post-composition action of `e : Y →ₗ[R] Y` on `InductiveResolution.Cohomology`. -/
@[expose] def InductiveResolution.postCohom (res : InductiveResolution R) {Y : Type u}
    [AddCommGroup Y] [Module R Y] (e : Y →ₗ[R] Y) (j : ℕ) :
    res.Cohomology Y j →+ res.Cohomology Y j :=
  QuotientAddGroup.map _ _ ⟨⟨fun φ ↦ ⟨e.comp φ.1, by
    rw [AddMonoidHom.mem_ker]; ext x; change e (res.dualDiff Y j φ.1 x) = 0
    rw [(AddMonoidHom.mem_ker.mp φ.2 : res.dualDiff Y j φ.1 = 0)]; simp⟩, by ext; simp⟩,
    fun _ _ ↦ by ext; simp⟩ fun φ hφ ↦ by
    cases j with
    | zero =>
      simp only [InductiveResolution.prevDualRange, AddSubgroup.mem_comap,
        AddSubgroup.coe_subtype, AddSubgroup.mem_bot, ZeroMemClass.coe_eq_zero] at hφ ⊢
      rw [hφ]; ext; simp
    | succ k => rcases hφ with ⟨ψ, hψ⟩; exact ⟨e.comp ψ, LinearMap.ext fun x ↦
        congrArg (e ·) (congrFun (congrArg DFunLike.coe hψ) x)⟩

theorem InductiveResolution.postCohom_mk (res : InductiveResolution R) {Y : Type u}
    [AddCommGroup Y] [Module R Y] (e : Y →ₗ[R] Y) (j : ℕ) (φ : (res.dualDiff Y j).ker) :
    res.postCohom e j (QuotientAddGroup.mk φ) = QuotientAddGroup.mk ⟨e.comp φ.1, by
      rw [AddMonoidHom.mem_ker]; ext x; change e (res.dualDiff Y j φ.1 x) = 0
      rw [(AddMonoidHom.mem_ker.mp φ.2 : res.dualDiff Y j φ.1 = 0)]; simp⟩ := rfl

/-- Short complex `0 → N (k + 1) → F k → N k → 0` associated to step `k`. -/
noncomputable abbrev InductiveResolution.stepShortComplex (res : InductiveResolution R) (k : ℕ) :
    ShortComplex (ModuleCat.{u} R) :=
  { X₁ := ModuleCat.of R (res.N (k + 1)), X₂ := ModuleCat.of R (res.F k)
    X₃ := ModuleCat.of R (res.N k), f := ModuleCat.ofHom (res.ι k), g := ModuleCat.ofHom (res.π k)
    zero := ModuleCat.hom_ext (LinearMap.ext fun x ↦ (res.exact k (res.ι k x)).mpr ⟨x, rfl⟩) }

/-- Exactness of `stepShortComplex res k`. -/
theorem InductiveResolution.stepShortExact (res : InductiveResolution R) (k : ℕ) :
    (res.stepShortComplex k).ShortExact :=
  ModuleCat.shortComplex_shortExact (res.stepShortComplex k) (res.exact k) (res.inj k) (res.surj k)

/-- Identification `(res.dualDiff Y k).ker ≃+ (res.N k →ₗ[R] Y)`. -/
noncomputable def InductiveResolution.kerEquivHom (res : InductiveResolution R) (Y : Type u)
    [AddCommGroup Y] [Module R Y] (k : ℕ) : (res.dualDiff Y k).ker ≃+ (res.N k →ₗ[R] Y) :=
  let lift : (res.dualDiff Y k).ker → res.N k →ₗ[R] Y := fun φ ↦
    ((LinearMap.ker (res.π k)).liftQ φ.1 fun x hx ↦ by
      obtain ⟨y, rfl⟩ := (res.exact k x).mp hx; obtain ⟨z, rfl⟩ := res.surj (k + 1) y
      exact congrFun (congrArg DFunLike.coe (AddMonoidHom.mem_ker.mp φ.2)) z).comp
      (LinearMap.quotKerEquivOfSurjective (res.π k) (res.surj k)).symm.toLinearMap
  have hl : ∀ φ x, lift φ (res.π k x) = φ.1 x := fun φ x ↦ by
    dsimp only [lift, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [show ((res.π k).quotKerEquivOfSurjective (res.surj k)).symm (res.π k x) =
      (LinearMap.ker (res.π k)).mkQ x from (LinearEquiv.symm_apply_eq _).mpr rfl]
    exact Submodule.liftQ_apply _ _ _
  AddEquiv.symm ⟨⟨fun ψ ↦ ⟨ψ.comp (res.π k), by
    rw [AddMonoidHom.mem_ker]; ext x; change ψ (res.π k (res.ι k (res.π (k + 1) x))) = 0
    rw [(res.exact k _).mpr ⟨res.π (k + 1) x, rfl⟩, map_zero]⟩, lift,
    fun _ ↦ by ext n; obtain ⟨x, rfl⟩ := res.surj k n; exact hl _ x,
    fun _ ↦ by ext x; exact hl _ x⟩, fun _ _ ↦ by ext; simp⟩

/-- Additive quotient equivalence induced by a surjection `f : G →+ H` with kernel `N`. -/
noncomputable def quotientAddEquivOfKerEq {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {N : AddSubgroup G} (f : G →+ H) (hf : Function.Surjective f) (hker : f.ker = N) :
    G ⧸ N ≃+ H :=
  AddEquiv.ofBijective (QuotientAddGroup.lift N f fun _ hx ↦ hker.symm ▸ hx)
    ⟨fun a b hab ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
      rw [QuotientAddGroup.eq, ← hker, AddMonoidHom.mem_ker, map_add, map_neg]
      have hfx : QuotientAddGroup.lift N f (fun _ hx ↦ hker.symm ▸ hx)
          (QuotientAddGroup.mk x) = f x := rfl
      have hfy : QuotientAddGroup.lift N f (fun _ hx ↦ hker.symm ▸ hx)
          (QuotientAddGroup.mk y) = f y := rfl
      rw [hfx, hfy] at hab; rw [hab, neg_add_cancel],
    fun y ↦ by obtain ⟨x, rfl⟩ := hf y; exact ⟨QuotientAddGroup.mk x, rfl⟩⟩

@[simp] theorem quotientAddEquivOfKerEq_mk {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {N : AddSubgroup G} (f : G →+ H) (hf : Function.Surjective f) (hker : f.ker = N) (x : G) :
    quotientAddEquivOfKerEq f hf hker (QuotientAddGroup.mk x) = f x := by
  dsimp only [quotientAddEquivOfKerEq]; rfl

private theorem InductiveResolution.exists_cohomEquivExt_zero [Small.{u} R]
    (res : InductiveResolution R) (Y : Type u) [AddCommGroup Y] [Module R Y] :
    ∃ eqv : res.Cohomology Y 0 ≃+ Abelian.Ext.{u} (ModuleCat.of R (res.N 0)) (ModuleCat.of R Y) 0,
      ∀ (e : Y →ₗ[R] Y) (x : res.Cohomology Y 0), eqv (res.postCohom e 0 x) =
        (eqv x).comp (Abelian.Ext.mk₀ (ModuleCat.ofHom e)) (add_zero 0) := by
  let q0 : res.Cohomology Y 0 ≃+ (res.dualDiff Y 0).ker := quotientAddEquivOfKerEq
    (N := (res.prevDualRange Y 0).comap (res.dualDiff Y 0).ker.subtype)
    (AddMonoidHom.id (res.dualDiff Y 0).ker) Function.surjective_id
    (by ext φ; simp [InductiveResolution.prevDualRange])
  let catHom : (ModuleCat.of R (res.N 0) ⟶ ModuleCat.of R Y) ≃+ (res.N 0 →ₗ[R] Y) :=
    ⟨⟨fun f ↦ f.hom, ModuleCat.ofHom, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let m0 := catHom.symm.trans Abelian.Ext.addEquiv₀.symm
  refine ⟨q0.trans ((res.kerEquivHom Y 0).trans m0), fun e x ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨ψ, hψ⟩ := (res.kerEquivHom Y 0).symm.surjective φ; subst hψ
  rw [InductiveResolution.postCohom_mk]
  have hm0 : ∀ f : res.N 0 →ₗ[R] Y, m0 f = Abelian.Ext.mk₀ (ModuleCat.ofHom f) := fun f ↦
    Abelian.Ext.addEquiv₀.injective (by simp [m0, catHom])
  change m0 (res.kerEquivHom Y 0 ((res.kerEquivHom Y 0).symm (e.comp ψ))) =
    (m0 (res.kerEquivHom Y 0 ((res.kerEquivHom Y 0).symm ψ))).comp _ (add_zero 0)
  rw [(res.kerEquivHom Y 0).apply_symm_apply, (res.kerEquivHom Y 0).apply_symm_apply, hm0, hm0,
    Abelian.Ext.mk₀_comp_mk₀]; rfl

private theorem InductiveResolution.exists_cohomEquivExt_one [Small.{u} R]
    (res : InductiveResolution R) (Y : Type u) [AddCommGroup Y] [Module R Y] :
    ∃ eqv : res.Cohomology Y 1 ≃+ Abelian.Ext.{u} (ModuleCat.of R (res.N 0)) (ModuleCat.of R Y) 1,
      ∀ (e : Y →ₗ[R] Y) (x : res.Cohomology Y 1), eqv (res.postCohom e 1 x) =
        (eqv x).comp (Abelian.Ext.mk₀ (ModuleCat.ofHom e)) (add_zero 1) := by
  have hS0 := res.stepShortExact 0
  have _ : Projective (res.stepShortComplex 0).X₂ :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R (res.F 0))
  let δ : (res.dualDiff Y 1).ker →+
      Abelian.Ext.{u} (ModuleCat.of R (res.N 0)) (ModuleCat.of R Y) 1 :=
    ⟨⟨fun φ ↦ hS0.extClass.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom (res.kerEquivHom Y 1 φ)))
        (add_zero 1),
      by dsimp only; rw [map_zero, show ModuleCat.ofHom (0 : res.N 1 →ₗ[R] Y) = 0 from rfl,
           Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]⟩,
      fun a b ↦ by
        dsimp only; rw [map_add, show ModuleCat.ofHom (res.kerEquivHom Y 1 a +
          res.kerEquivHom Y 1 b) = ModuleCat.ofHom (res.kerEquivHom Y 1 a) +
          ModuleCat.ofHom (res.kerEquivHom Y 1 b) from rfl, Abelian.Ext.mk₀_add,
          Abelian.Ext.comp_add]⟩
  have hδ : ∀ φ, δ φ = hS0.extClass.comp
      (Abelian.Ext.mk₀ (ModuleCat.ofHom (res.kerEquivHom Y 1 φ))) (add_zero 1) := fun _ ↦ rfl
  have hker : δ.ker = (res.prevDualRange Y 1).comap (res.dualDiff Y 1).ker.subtype := by
    ext φ; rw [AddMonoidHom.mem_ker, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
      InductiveResolution.prevDualRange]
    have happly : ∀ x, res.kerEquivHom Y 1 φ (res.π 1 x) = φ.1 x := fun x ↦ by
      change ((res.kerEquivHom Y 1).symm (res.kerEquivHom Y 1 φ)).1 x = φ.1 x
      rw [(res.kerEquivHom Y 1).symm_apply_apply]
    constructor
    · intro h0
      obtain ⟨z, hz⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS0 _ _ (add_zero 1) h0
      obtain ⟨ψ, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 z; rw [Abelian.Ext.mk₀_comp_mk₀] at hz
      have hc := congrArg ModuleCat.Hom.hom ((Abelian.Ext.mk₀_bijective _ _).1 hz)
      exact ⟨ψ.hom, LinearMap.ext fun x ↦ (congrArg (· (res.π 1 x)) hc).trans (happly x)⟩
    · rintro ⟨ψ, hψ⟩
      have hc : ψ.comp (res.ι 0) = res.kerEquivHom Y 1 φ := LinearMap.ext fun n ↦ by
        obtain ⟨x, rfl⟩ := res.surj 1 n
        exact (congrArg (· x) hψ).trans (happly x).symm
      rw [hδ, show hS0.extClass.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom (res.kerEquivHom Y 1 φ)))
        (add_zero 1) = hS0.extClass.comp (Abelian.Ext.mk₀ ((res.stepShortComplex 0).f ≫
        ModuleCat.ofHom ψ)) (add_zero 1) from by rw [← hc]; rfl, ← Abelian.Ext.mk₀_comp_mk₀]
      exact (TauCeti.exact_precomp₁ hS0 _ 0 1 (add_zero 1) _).mpr
        ⟨Abelian.Ext.mk₀ (ModuleCat.ofHom ψ), rfl⟩
  have hsurj : Function.Surjective δ := fun y ↦ by
    obtain ⟨z, hz⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS0 _ y
      (Abelian.Ext.eq_zero_of_projective _) (add_zero 1)
    obtain ⟨g, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 z
    refine ⟨(res.kerEquivHom Y 1).symm g.hom, ?_⟩
    rw [hδ]; change hS0.extClass.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom (res.kerEquivHom Y 1
      ((res.kerEquivHom Y 1).symm g.hom)))) (add_zero 1) = y
    rw [(res.kerEquivHom Y 1).apply_symm_apply]; exact hz
  refine ⟨quotientAddEquivOfKerEq δ hsurj hker, fun e x ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨g, hg⟩ := (res.kerEquivHom Y 1).symm.surjective φ; subst hg
  change (quotientAddEquivOfKerEq δ hsurj hker)
      (res.postCohom e 1 (QuotientAddGroup.mk ((res.kerEquivHom Y 1).symm g))) =
    ((quotientAddEquivOfKerEq δ hsurj hker)
      (QuotientAddGroup.mk ((res.kerEquivHom Y 1).symm g))).comp
      (Abelian.Ext.mk₀ (ModuleCat.ofHom e)) (add_zero 1)
  rw [InductiveResolution.postCohom_mk]
  change δ ⟨e.comp ((res.kerEquivHom Y 1).symm g).1, _⟩ =
    (δ ((res.kerEquivHom Y 1).symm g)).comp (Abelian.Ext.mk₀ (ModuleCat.ofHom e)) (add_zero 1)
  rw [hδ, hδ]
  have hker_eq : (res.kerEquivHom Y 1 (⟨e.comp ((res.kerEquivHom Y 1).symm g).1,
      by rw [AddMonoidHom.mem_ker]; ext x
         change res.dualDiff Y 1 (e.comp ((res.kerEquivHom Y 1).symm g).1) x = 0
         rw [InductiveResolution.dualDiff_apply, LinearMap.comp_apply, LinearMap.comp_apply]
         have h0 : ((res.kerEquivHom Y 1).symm g).1 (res.diff 1 x) = 0 := by
           have hm := AddMonoidHom.mem_ker.mp ((res.kerEquivHom Y 1).symm g).2
           rw [InductiveResolution.dualDiff_apply] at hm
           exact congrArg (· x) hm
         rw [h0, map_zero]⟩ :
      (res.dualDiff Y 1).ker)) = e.comp g := LinearMap.ext fun n ↦ by
    obtain ⟨x, rfl⟩ := res.surj 1 n
    have happly : ∀ ψ : (res.dualDiff Y 1).ker, res.kerEquivHom Y 1 ψ (res.π 1 x) = ψ.1 x :=
      fun ψ ↦ by
        change ((res.kerEquivHom Y 1).symm (res.kerEquivHom Y 1 ψ)).1 x = ψ.1 x
        rw [(res.kerEquivHom Y 1).symm_apply_apply]
    rw [happly]; change e (((res.kerEquivHom Y 1).symm g).1 x) = e (g (res.π 1 x))
    rw [← happly ((res.kerEquivHom Y 1).symm g), (res.kerEquivHom Y 1).apply_symm_apply]
  rw [hker_eq, (res.kerEquivHom Y 1).apply_symm_apply,
    show ModuleCat.ofHom (e.comp g) = ModuleCat.ofHom g ≫ ModuleCat.ofHom e from rfl,
    ← Abelian.Ext.mk₀_comp_mk₀]
  exact (Abelian.Ext.comp_assoc_of_third_deg_zero hS0.extClass
    (Abelian.Ext.mk₀ (ModuleCat.ofHom g)) (Abelian.Ext.mk₀ (ModuleCat.ofHom e)) (add_zero 1)).symm

/-- Natural additive equivalence between `res.Cohomology Y j` and `Ext^j_R(res.N 0, Y)`. -/
theorem InductiveResolution.exists_cohomEquivExt [Small.{u} R] :
    ∀ (j : ℕ) (res : InductiveResolution R) (Y : Type u) [AddCommGroup Y] [Module R Y],
      ∃ eqv : res.Cohomology Y j ≃+ Abelian.Ext.{u} (ModuleCat.of R (res.N 0)) (ModuleCat.of R Y) j,
        ∀ (e : Y →ₗ[R] Y) (x : res.Cohomology Y j), eqv (res.postCohom e j x) =
          (eqv x).comp (Abelian.Ext.mk₀ (ModuleCat.ofHom e)) (add_zero j)
  | 0, res, Y, _, _ => res.exists_cohomEquivExt_zero Y
  | 1, res, Y, _, _ => res.exists_cohomEquivExt_one Y
  | k + 2, res, Y, _, _ => by
    obtain ⟨ih_eqv, ih_nat⟩ := InductiveResolution.exists_cohomEquivExt (k + 1) res.shift Y
    have hS0 := res.stepShortExact 0
    have _ : Projective (res.stepShortComplex 0).X₂ :=
      ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R (res.F 0))
    let preHom : Abelian.Ext.{u} (ModuleCat.of R (res.N 1)) (ModuleCat.of R Y) (k + 1) →+
        Abelian.Ext.{u} (ModuleCat.of R (res.N 0)) (ModuleCat.of R Y) (k + 2) :=
      ⟨⟨Abelian.Ext.precomp hS0.extClass (ModuleCat.of R Y) (show 1 + (k + 1) = k + 2 by omega),
        by change hS0.extClass.comp (0 : Abelian.Ext.{u} _ _ (k + 1))
             (show 1 + (k + 1) = k + 2 by omega) = 0; rw [Abelian.Ext.comp_zero]⟩,
        fun a b ↦ by
          change hS0.extClass.comp (a + b) (show 1 + (k + 1) = k + 2 by omega) = _
          rw [Abelian.Ext.comp_add]; rfl⟩
    let preAdd := AddEquiv.ofBijective preHom (TauCeti.precomp_extClass_bijective hS0 _ k)
    refine ⟨ih_eqv.trans preAdd, fun e x ↦ ?_⟩
    rw [show res.postCohom e (k + 2) x = res.shift.postCohom e (k + 1) x from rfl]
    change preAdd (ih_eqv (res.shift.postCohom e (k + 1) x)) =
      (preAdd (ih_eqv x)).comp (Abelian.Ext.mk₀ (ModuleCat.ofHom e)) (add_zero (k + 2))
    rw [ih_nat e x]
    exact (Abelian.Ext.comp_assoc_of_third_deg_zero hS0.extClass (ih_eqv x)
      (Abelian.Ext.mk₀ (ModuleCat.ofHom e)) (show 1 + (k + 1) = k + 2 by omega)).symm
end

section CommRingLinear
variable {R : Type u} [CommRing R]
/-- Scalar `R`-module structure on `InductiveResolution.Cohomology` via post-composition. -/
noncomputable instance InductiveResolution.instModuleCohomology
    (res : InductiveResolution R) (Y : Type u) [AddCommGroup Y] [Module R Y] (j : ℕ) :
    Module R (res.Cohomology Y j) where
  smul r x := res.postCohom (r • LinearMap.id) j x
  one_smul x := by
    obtain ⟨_, rfl⟩ := QuotientAddGroup.mk_surjective x
    change res.postCohom ((1 : R) • LinearMap.id) j (QuotientAddGroup.mk _) = _
    rw [InductiveResolution.postCohom_mk]
    exact congrArg QuotientAddGroup.mk (Subtype.ext (by ext; simp))
  mul_smul r s x := by
    obtain ⟨_, rfl⟩ := QuotientAddGroup.mk_surjective x
    change res.postCohom ((r * s) • LinearMap.id) j (QuotientAddGroup.mk _) =
      res.postCohom (r • LinearMap.id) j
        (res.postCohom (s • LinearMap.id) j (QuotientAddGroup.mk _))
    simp_rw [InductiveResolution.postCohom_mk]
    exact congrArg QuotientAddGroup.mk (Subtype.ext (by ext; simp [mul_smul]))
  smul_zero _ := map_zero _
  smul_add _ x y := map_add _ x y
  add_smul r s x := by
    obtain ⟨_, rfl⟩ := QuotientAddGroup.mk_surjective x
    change res.postCohom ((r + s) • LinearMap.id) j (QuotientAddGroup.mk _) =
      res.postCohom (r • LinearMap.id) j (QuotientAddGroup.mk _) +
      res.postCohom (s • LinearMap.id) j (QuotientAddGroup.mk _)
    simp_rw [InductiveResolution.postCohom_mk]
    exact (congrArg QuotientAddGroup.mk (Subtype.ext (by ext; simp [add_smul]))).trans
      (QuotientAddGroup.mk_add _ _ _)
  zero_smul x := by
    obtain ⟨_, rfl⟩ := QuotientAddGroup.mk_surjective x
    change res.postCohom ((0 : R) • LinearMap.id) j (QuotientAddGroup.mk _) = 0
    rw [InductiveResolution.postCohom_mk]
    exact (congrArg QuotientAddGroup.mk (Subtype.ext (by ext; simp))).trans
      (QuotientAddGroup.mk_zero _)

/-- `R`-linear isomorphism between `res.Cohomology Y j` and `Ext^j_R(res.N 0, Y)` over a
commutative ring `R`. -/
theorem InductiveResolution.exists_cohomLinearEquivExt [Small.{u} R]
    (res : InductiveResolution R) (Y : Type u) [AddCommGroup Y] [Module R Y] (j : ℕ) :
    Nonempty (res.Cohomology Y j ≃ₗ[R] Abelian.Ext.{u} (ModuleCat.of R (res.N 0))
      (ModuleCat.of R Y) j) := by
  obtain ⟨eqv, hnat⟩ := InductiveResolution.exists_cohomEquivExt j res Y
  refine ⟨{ eqv with map_smul' := fun r x ↦ ?_ }⟩
  change eqv (res.postCohom (r • LinearMap.id) j x) = r • eqv x
  rw [hnat, show ModuleCat.ofHom (r • LinearMap.id) =
    r • 𝟙 (ModuleCat.of R Y) from rfl, ← Abelian.Ext.smul_eq_comp_mk₀]
end CommRingLinear
end CohomologyExtBridge

section GradedGrowthBounds
universe u w

private theorem homogeneousComponent_mul_of_isHomogeneous {K : Type*} {ι : Type*} [Field K]
    {a : MvPolynomial ι K} {k : ℕ} (ha : a.IsHomogeneous k) (p : MvPolynomial ι K) (m : ℕ) :
    MvPolynomial.homogeneousComponent m (a * p) =
      if k ≤ m then a * MvPolynomial.homogeneousComponent (m - k) p else 0 := by
  have hsum := MvPolynomial.sum_homogeneousComponent p
  conv_lhs => rw [← hsum, Finset.mul_sum, map_sum]
  have hterm : ∀ i : ℕ, MvPolynomial.homogeneousComponent m
      (a * MvPolynomial.homogeneousComponent i p) =
      if m = k + i then a * MvPolynomial.homogeneousComponent i p else 0 := fun i ↦
    MvPolynomial.homogeneousComponent_of_mem
      (ha.mul (MvPolynomial.homogeneousComponent_isHomogeneous i p))
  simp_rw [hterm]; split_ifs with hkm
  · by_cases hlt : m - k < p.totalDegree + 1
    · rw [Finset.sum_eq_single (m - k)
        (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))
        (fun hmem ↦ absurd (Finset.mem_range.mpr hlt) hmem),
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.add_sub_cancel' hkm).symm h]
    · rw [MvPolynomial.homogeneousComponent_eq_zero (m - k) p (by omega), mul_zero]
      exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (by rw [Finset.mem_range] at hi; omega)
  · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

private theorem isHomog_sup_span {K ι : Type*} [Field K] {I : Ideal (MvPolynomial ι K)}
    (hI : ∀ f ∈ I, ∀ m : ℕ, MvPolynomial.homogeneousComponent m f ∈ I)
    {a : MvPolynomial ι K} {k : ℕ} (ha : a.IsHomogeneous k) :
    ∀ f ∈ I ⊔ Ideal.span {a}, ∀ m : ℕ,
      MvPolynomial.homogeneousComponent m f ∈ I ⊔ Ideal.span {a} := by
  intro f hf m
  rcases Submodule.mem_sup.mp hf with ⟨h, hh, q_sp, hq_sp, rfl⟩
  rcases Ideal.mem_span_singleton.mp hq_sp with ⟨q, rfl⟩
  rw [map_add, homogeneousComponent_mul_of_isHomogeneous ha q m]
  refine Ideal.add_mem _ (Ideal.mem_sup_left (hI h hh m)) ?_
  split_ifs
  · exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  · exact zero_mem _

private theorem isHomog_colon_singleton {K ι : Type*} [Field K] {I : Ideal (MvPolynomial ι K)}
    (hI : ∀ f ∈ I, ∀ m : ℕ, MvPolynomial.homogeneousComponent m f ∈ I)
    {a : MvPolynomial ι K} {k : ℕ} (ha : a.IsHomogeneous k) :
    ∀ p ∈ I.colon (Ideal.span {a}), ∀ m : ℕ,
      MvPolynomial.homogeneousComponent m p ∈ I.colon (Ideal.span {a}) := by
  intro p hp m
  rw [Submodule.mem_colon_span_singleton, smul_eq_mul] at hp ⊢
  have hmul := homogeneousComponent_mul_of_isHomogeneous ha p (k + m)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_right k m) h), Nat.add_sub_cancel_left]
    at hmul
  rw [mul_comm, ← hmul]
  exact hI (a * p) (by rwa [mul_comm]) (k + m)

private theorem exists_homogeneous_mul_mem_of_not_isPrime {K ι : Type*} [Field K]
    {I : Ideal (MvPolynomial ι K)}
    (hI : ∀ f ∈ I, ∀ m : ℕ, MvPolynomial.homogeneousComponent m f ∈ I)
    (hne : I ≠ ⊤) (hnp : ¬ I.IsPrime) :
    ∃ (k : ℕ) (a b : MvPolynomial ι K), a.IsHomogeneous k ∧ a ∉ I ∧ b ∉ I ∧ a * b ∈ I := by
  classical
  rw [Ideal.isPrime_iff] at hnp; push Not at hnp
  obtain ⟨a, b, hab, ha_nmem, hb_nmem⟩ := hnp hne
  let Sa := (Finset.range (a.totalDegree + 1)).filter
    (fun m ↦ MvPolynomial.homogeneousComponent m a ∉ I)
  let Sb := (Finset.range (b.totalDegree + 1)).filter
    (fun m ↦ MvPolynomial.homogeneousComponent m b ∉ I)
  have hSa : Sa.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    apply ha_nmem; rw [← MvPolynomial.sum_homogeneousComponent a]
    refine I.sum_mem fun m hm ↦ ?_
    by_contra hnm; exact (Finset.eq_empty_iff_forall_notMem.mp h0 m
      (Finset.mem_filter.mpr ⟨hm, hnm⟩))
  have hSb : Sb.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    apply hb_nmem; rw [← MvPolynomial.sum_homogeneousComponent b]
    refine I.sum_mem fun m hm ↦ ?_
    by_contra hnm; exact (Finset.eq_empty_iff_forall_notMem.mp h0 m
      (Finset.mem_filter.mpr ⟨hm, hnm⟩))
  let a₁ := ∑ m ∈ Sa, MvPolynomial.homogeneousComponent m a
  let b₁ := ∑ m ∈ Sb, MvPolynomial.homogeneousComponent m b
  have ha_sub : a - a₁ ∈ I := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (a.totalDegree + 1))
      (fun m ↦ MvPolynomial.homogeneousComponent m a ∈ I)
      (fun m ↦ MvPolynomial.homogeneousComponent m a)
    rw [MvPolynomial.sum_homogeneousComponent a] at hsplit
    rw [show a - a₁ = ∑ m ∈ (Finset.range (a.totalDegree + 1)).filter
        (fun m ↦ MvPolynomial.homogeneousComponent m a ∈ I),
        MvPolynomial.homogeneousComponent m a from (eq_sub_of_add_eq hsplit).symm]
    exact I.sum_mem fun m hm ↦ (Finset.mem_filter.mp hm).2
  have hb_sub : b - b₁ ∈ I := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (b.totalDegree + 1))
      (fun m ↦ MvPolynomial.homogeneousComponent m b ∈ I)
      (fun m ↦ MvPolynomial.homogeneousComponent m b)
    rw [MvPolynomial.sum_homogeneousComponent b] at hsplit
    rw [show b - b₁ = ∑ m ∈ (Finset.range (b.totalDegree + 1)).filter
        (fun m ↦ MvPolynomial.homogeneousComponent m b ∈ I),
        MvPolynomial.homogeneousComponent m b from (eq_sub_of_add_eq hsplit).symm]
    exact I.sum_mem fun m hm ↦ (Finset.mem_filter.mp hm).2
  have ha₁b₁ : a₁ * b₁ ∈ I := by
    have heq : a₁ * b₁ = a * b - (a - a₁) * b - a₁ * (b - b₁) := by ring
    rw [heq]; exact I.sub_mem (I.sub_mem hab (I.mul_mem_right b ha_sub)) (I.mul_mem_left a₁ hb_sub)
  let k := Sa.max' hSa; let l := Sb.max' hSb
  have hk_mem : k ∈ Sa := Finset.max'_mem Sa hSa
  have hl_mem : l ∈ Sb := Finset.max'_mem Sb hSb
  refine ⟨k, MvPolynomial.homogeneousComponent k a, MvPolynomial.homogeneousComponent l b,
    MvPolynomial.homogeneousComponent_isHomogeneous k a,
    (Finset.mem_filter.mp hk_mem).2, (Finset.mem_filter.mp hl_mem).2, ?_⟩
  have hcomp : MvPolynomial.homogeneousComponent (k + l) (a₁ * b₁) =
      MvPolynomial.homogeneousComponent k a * MvPolynomial.homogeneousComponent l b := by
    dsimp only [a₁, b₁]; rw [Finset.sum_mul, map_sum]
    have hi_term : ∀ i ∈ Sa, MvPolynomial.homogeneousComponent (k + l)
        (MvPolynomial.homogeneousComponent i a * ∑ j ∈ Sb, MvPolynomial.homogeneousComponent j b) =
        if i = k then MvPolynomial.homogeneousComponent k a * MvPolynomial.homogeneousComponent l b
        else 0 := fun i hi ↦ by
      rw [Finset.mul_sum, map_sum]
      have hj_term : ∀ j ∈ Sb, MvPolynomial.homogeneousComponent (k + l)
          (MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent j b) =
          if k + l = i + j then MvPolynomial.homogeneousComponent i a *
            MvPolynomial.homogeneousComponent j b else 0 := fun j _ ↦
        MvPolynomial.homogeneousComponent_of_mem
          ((MvPolynomial.homogeneousComponent_isHomogeneous i a).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous j b))
      rw [Finset.sum_congr rfl hj_term]
      have hik : i ≤ k := Finset.le_max' Sa i hi
      split_ifs with heq
      · subst heq; rw [Finset.sum_eq_single l
          (fun j _ hjl ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))
          (fun h ↦ absurd hl_mem h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · exact Finset.sum_eq_zero fun j hj ↦
          ite_eq_right_iff.mpr fun h ↦ by have hjl := Finset.le_max' Sb j hj; omega
    rw [Finset.sum_congr rfl hi_term, Finset.sum_eq_single k
      (fun i _ hik ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hik) (fun h ↦ absurd hk_mem h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [← hcomp]; exact hI (a₁ * b₁) ha₁b₁ (k + l)

private noncomputable def dimQuot {K ι : Type*} [Field K]
    (I : Ideal (MvPolynomial ι K)) (m : ℕ) : ℕ :=
  Module.finrank K ((MvPolynomial.homogeneousSubmodule ι K m).map
    (Ideal.Quotient.mkₐ K I).toLinearMap)

private theorem dimQuot_zero_le_one {K ι : Type*} [Field K] (I : Ideal (MvPolynomial ι K)) :
    dimQuot I 0 ≤ 1 := by
  dsimp only [dimQuot]
  rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.one_eq_span, Submodule.map_span,
    Set.image_singleton, AlgHom.toLinearMap_apply, map_one, ← Submodule.one_eq_span]
  have h1 : (1 : Submodule K (MvPolynomial ι K ⧸ I)) =
      LinearMap.range (Algebra.linearMap K (MvPolynomial ι K ⧸ I)) := by
    ext x; simp [Submodule.mem_one, Algebra.algebraMap_eq_smul_one]
  rw [h1]; exact (LinearMap.finrank_range_le _).trans_eq (Module.finrank_self K)

private theorem dimQuot_top {K ι : Type*} [Field K] (m : ℕ) :
    dimQuot (⊤ : Ideal (MvPolynomial ι K)) m = 0 := by
  dsimp only [dimQuot]; exact Module.finrank_zero_of_subsingleton

private theorem dimQuot_le_colon_add_sup {K ι : Type*} [Field K] [Finite ι]
    {I : Ideal (MvPolynomial ι K)}
    (hI : ∀ f ∈ I, ∀ m : ℕ, MvPolynomial.homogeneousComponent m f ∈ I)
    {a : MvPolynomial ι K} {k : ℕ} (ha : a.IsHomogeneous k) (m : ℕ) :
    dimQuot I m ≤ dimQuot (I ⊔ Ideal.span {a}) m +
      if k ≤ m then dimQuot (I.colon (Ideal.span {a})) (m - k) else 0 := by
  classical
  let P := MvPolynomial ι K; let I₁ := I ⊔ Ideal.span {a}; let I₂ := I.colon (Ideal.span {a})
  let _ : Module.Finite K (MvPolynomial.homogeneousSubmodule ι K m) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg ι K m)
  let V := (MvPolynomial.homogeneousSubmodule ι K m).map (Ideal.Quotient.mkₐ K I).toLinearMap
  let V₁ := (MvPolynomial.homogeneousSubmodule ι K m).map (Ideal.Quotient.mkₐ K I₁).toLinearMap
  have _ : Module.Finite K V := Module.Finite.map _ _
  let fac : (P ⧸ I) →ₐ[K] (P ⧸ I₁) := Ideal.Quotient.factorₐ K (le_sup_left : I ≤ I₁)
  let π : V →ₗ[K] V₁ :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨fac x, by
        rcases Submodule.mem_map.mp hx with ⟨g, hg, rfl⟩
        exact Submodule.mem_map.mpr ⟨g, hg, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add fac _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul fac _ _) }
  have hsurj : Function.Surjective π := fun ⟨y, hy⟩ ↦ by
    rcases Submodule.mem_map.mp hy with ⟨g, hg, rfl⟩
    exact ⟨⟨Ideal.Quotient.mkₐ K I g, Submodule.mem_map.mpr ⟨g, hg, rfl⟩⟩, Subtype.ext rfl⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrk
  have hker_le : Module.finrank K (LinearMap.ker π) ≤
      if k ≤ m then dimQuot I₂ (m - k) else 0 := by
    split_ifs with hkm
    · let _ : Module.Finite K (MvPolynomial.homogeneousSubmodule ι K (m - k)) :=
        Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg ι K (m - k))
      let V₂ := (MvPolynomial.homogeneousSubmodule ι K (m - k)).map
        (Ideal.Quotient.mkₐ K I₂).toLinearMap
      have _ : Module.Finite K V₂ := Module.Finite.map _ _
      let μFun : (P ⧸ I₂) →ₗ[K] (P ⧸ I) :=
        (I₂.restrictScalars K).liftQ
          ((Ideal.Quotient.mkₐ K I).toLinearMap.comp (LinearMap.mulLeft K a))
          fun q hq ↦ by
            rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply]
            change Ideal.Quotient.mk I (a * q) = 0
            change q ∈ I₂ at hq
            rw [Submodule.mem_colon_span_singleton, smul_eq_mul, mul_comm] at hq
            exact (Ideal.Quotient.eq_zero_iff_mem).mpr hq
      let μ : V₂ →ₗ[K] LinearMap.ker π :=
        { toFun := fun ⟨y, hy⟩ ↦ ⟨⟨μFun y, by
            rcases Submodule.mem_map.mp hy with ⟨q, hq, rfl⟩
            refine Submodule.mem_map.mpr ⟨a * q, ?_, rfl⟩
            rw [MvPolynomial.mem_homogeneousSubmodule, show m = k + (m - k) by omega]
            exact ha.mul hq⟩, by
            rw [LinearMap.mem_ker]; apply Subtype.ext
            rcases Submodule.mem_map.mp hy with ⟨q, _, rfl⟩
            change Ideal.Quotient.mk I₁ (a * q) = 0
            exact (Ideal.Quotient.eq_zero_iff_mem).mpr
              (Ideal.mem_sup_right (Ideal.mul_mem_right q _ (Ideal.subset_span rfl)))⟩
          map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_add μFun _ _))
          map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_smul μFun _ _)) }
      refine LinearMap.finrank_le_finrank_of_surjective (f := μ) fun ⟨⟨x, hx⟩, hker⟩ ↦ ?_
      rcases Submodule.mem_map.mp hx with ⟨g, hg, rfl⟩
      have hg_mem : g ∈ I₁ := by
        have h0 : fac (Ideal.Quotient.mkₐ K I g) = 0 :=
          congrArg Subtype.val (LinearMap.mem_ker.mp hker)
        change Ideal.Quotient.mk I₁ g = 0 at h0
        exact (Ideal.Quotient.eq_zero_iff_mem).mp h0
      rcases Submodule.mem_sup.mp hg_mem with ⟨h, hh, q_sp, hq_sp, hsum⟩
      rcases Ideal.mem_span_singleton.mp hq_sp with ⟨q, rfl⟩
      let q₀ := MvPolynomial.homogeneousComponent (m - k) q
      refine ⟨⟨Ideal.Quotient.mkₐ K I₂ q₀, Submodule.mem_map.mpr
        ⟨q₀, MvPolynomial.homogeneousComponent_mem (m - k) q, rfl⟩⟩, Subtype.ext (Subtype.ext ?_)⟩
      change Ideal.Quotient.mk I (a * q₀) = Ideal.Quotient.mk I g
      rw [Ideal.Quotient.eq]
      have hgm : g - a * q₀ = MvPolynomial.homogeneousComponent m h := by
        have h1 : g = MvPolynomial.homogeneousComponent m g :=
          (MvPolynomial.homogeneousComponent_eq_self hg).symm
        have h2 := homogeneousComponent_mul_of_isHomogeneous ha q m
        rw [ite_eq_left_iff.mpr fun h' ↦ absurd hkm h'] at h2
        rw [sub_eq_iff_eq_add, add_comm]
        exact h1.trans (by rw [← hsum, map_add, h2, add_comm])
      rw [show a * q₀ - g = -(g - a * q₀) by ring, hgm]
      exact I.neg_mem (hI h hh m)
    · have hker_bot : LinearMap.ker π = ⊥ := eq_bot_iff.mpr fun ⟨x, hx⟩ hker ↦ by
        rw [Submodule.mem_bot]; apply Subtype.ext
        rcases Submodule.mem_map.mp hx with ⟨g, hg, rfl⟩
        have hg_mem : g ∈ I₁ := by
          have h0 : fac (Ideal.Quotient.mkₐ K I g) = 0 :=
            congrArg Subtype.val (LinearMap.mem_ker.mp hker)
          change Ideal.Quotient.mk I₁ g = 0 at h0
          exact (Ideal.Quotient.eq_zero_iff_mem).mp h0
        rcases Submodule.mem_sup.mp hg_mem with ⟨h, hh, q_sp, hq_sp, hsum⟩
        rcases Ideal.mem_span_singleton.mp hq_sp with ⟨q, rfl⟩
        have hgm : g = MvPolynomial.homogeneousComponent m h := by
          have h1 := (MvPolynomial.homogeneousComponent_eq_self hg).symm
          have h2 := homogeneousComponent_mul_of_isHomogeneous ha q m
          rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hkm] at h2
          exact h1.trans (by rw [← hsum, map_add, h2, add_zero])
        change Ideal.Quotient.mk I g = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, hgm]; exact hI h hh m
      rw [hker_bot, finrank_bot]
  dsimp only [dimQuot, V, V₁, I₁, I₂] at hrk hker_le ⊢
  omega

private theorem ringKrullDim_sup_X_lt_of_isPrime {K ι : Type*} [Field K]
    {d' : ℕ} {I : Ideal (MvPolynomial ι K)} [I.IsPrime] {i : ι} (hi : MvPolynomial.X i ∉ I)
    (hdim : ringKrullDim (MvPolynomial ι K ⧸ I) ≤ ((d' + 1 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (MvPolynomial ι K ⧸ (I ⊔ Ideal.span {MvPolynomial.X i})) ≤
      (d' : WithBot ℕ∞) := by
  let P := MvPolynomial ι K; let J := I ⊔ Ideal.span {MvPolynomial.X i}
  by_cases htop : J = ⊤
  · have _ : Subsingleton (P ⧸ J) := Ideal.Quotient.subsingleton_iff.mpr htop
    rw [ringKrullDim, Order.krullDim_eq_bot_iff.mpr inferInstance]; exact bot_le
  rw [ringKrullDim_quotient]; refine iSup_le fun ch ↦ ?_
  have hlt : I < (ch 0).1.asIdeal := lt_of_le_of_ne (le_sup_left.trans (ch 0).2) fun h ↦
    hi (h ▸ (ch 0).2 (Ideal.mem_sup_right (Ideal.subset_span rfl)))
  let ch' : LTSeries {p : PrimeSpectrum P // I ≤ p.asIdeal} :=
    ⟨ch.length + 1, Fin.cons ⟨⟨I, ‹_›⟩, le_rfl⟩ fun k ↦ ⟨(ch k).1, le_sup_left.trans (ch k).2⟩,
      fun k ↦ by
        refine Fin.cases ?_ (fun k' ↦ ?_) k
        · exact hlt
        · exact ch.step k'⟩
  have hle : ((ch.length + 1 : ℕ) : WithBot ℕ∞) ≤ ((d' + 1 : ℕ) : WithBot ℕ∞) := by
    have h1 : (ch'.length : WithBot ℕ∞) ≤ ringKrullDim (P ⧸ I) := by
      rw [ringKrullDim_quotient]; exact le_iSup (fun s : LTSeries _ ↦ (s.length : WithBot ℕ∞)) ch'
    exact h1.trans hdim
  exact_mod_cast (by exact_mod_cast hle : ch.length + 1 ≤ d' + 1) |> Nat.le_of_succ_le_succ

private theorem dimQuot_eq_zero_of_all_X_mem {K ι : Type*} [Field K]
    {I : Ideal (MvPolynomial ι K)} (hall : ∀ i : ι, MvPolynomial.X i ∈ I) {m : ℕ} (hm : 1 ≤ m) :
    dimQuot I m = 0 := by
  classical
  dsimp only [dimQuot]
  suffices hbot : (MvPolynomial.homogeneousSubmodule ι K m).map
      (Ideal.Quotient.mkₐ K I).toLinearMap = ⊥ by rw [hbot, finrank_bot]
  rw [eq_bot_iff]; rintro _ ⟨g, hg, rfl⟩
  rw [Submodule.mem_bot]; change Ideal.Quotient.mk I g = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, ← g.support_sum_monomial_coeff]
  refine I.sum_mem fun d hd ↦ ?_
  have hdeg : (Finsupp.weight 1) d = m := hg (MvPolynomial.mem_support_iff.mp hd)
  have hne0 : d ≠ 0 := fun hd0 ↦ by rw [hd0, map_zero] at hdeg; omega
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne0
  have hi0 : 0 < d i := Nat.pos_of_ne_zero (by simpa using hi)
  have hmon : MvPolynomial.monomial d (g.coeff d) =
      MvPolynomial.X i * MvPolynomial.monomial (d - Finsupp.single i 1) (g.coeff d) := by
    rw [show MvPolynomial.X (R := K) i = MvPolynomial.monomial (Finsupp.single i 1) (1 : K)
      from rfl, MvPolynomial.monomial_mul_monomial, one_mul,
      show Finsupp.single i 1 + (d - Finsupp.single i 1) = d by
        ext j; rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hj <;> [subst hj; skip] <;> omega]
  rw [hmon]; exact I.mul_mem_right _ (hall i)

private theorem sum_shift_dimQuot_le {K ι : Type*} [Field K]
    (I₂ : Ideal (MvPolynomial ι K)) (k N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), if k ≤ m then dimQuot I₂ (m - k) else 0) ≤
      ∑ j ∈ Finset.range (N + 1), dimQuot I₂ j := by
  classical
  let S := (Finset.range (N + 1)).filter fun x ↦ k ≤ x
  have hfilt : (∑ m ∈ Finset.range (N + 1), if k ≤ m then dimQuot I₂ (m - k) else 0) =
      ∑ m ∈ S, dimQuot I₂ (m - k) := (Finset.sum_filter (fun x ↦ k ≤ x) _).symm
  rw [hfilt]
  have hinj : ∀ a ∈ (S : Set ℕ), ∀ b ∈ (S : Set ℕ), a - k = b - k → a = b := by
    intro a ha b hb hab
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    omega
  rw [← Finset.sum_image (f := fun j ↦ dimQuot I₂ j) hinj]
  exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun m hm ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_range] at hm
    exact Finset.mem_range.mpr (by omega))

private theorem dimQuot_nonprime_step {K ι : Type*} [Field K] [Finite ι] {d : ℕ}
    {I : Ideal (MvPolynomial ι K)}
    (ih : ∀ J : Ideal (MvPolynomial ι K), I < J →
      (∀ f ∈ J, ∀ m : ℕ, MvPolynomial.homogeneousComponent m f ∈ J) →
      ringKrullDim (MvPolynomial ι K ⧸ J) ≤ (d : WithBot ℕ∞) →
      ∃ C : ℕ, ∀ N : ℕ, (∑ m ∈ Finset.range (N + 1), dimQuot J m) ≤ C * (N + 1) ^ d)
    (hI : ∀ f ∈ I, ∀ m : ℕ, MvPolynomial.homogeneousComponent m f ∈ I)
    (hdim : ringKrullDim (MvPolynomial ι K ⧸ I) ≤ (d : WithBot ℕ∞))
    (htop : I ≠ ⊤) (hnp : ¬ I.IsPrime) :
    ∃ C : ℕ, ∀ N : ℕ, (∑ m ∈ Finset.range (N + 1), dimQuot I m) ≤ C * (N + 1) ^ d := by
  let P := MvPolynomial ι K
  obtain ⟨k, a, b, ha, ha_nmem, hb_nmem, hab⟩ :=
    exists_homogeneous_mul_mem_of_not_isPrime hI htop hnp
  let I₁ := I ⊔ Ideal.span {a}; let I₂ := I.colon (Ideal.span {a})
  have hI₁ : ∀ f ∈ I₁, ∀ m : ℕ, MvPolynomial.homogeneousComponent m f ∈ I₁ :=
    isHomog_sup_span hI ha
  have hI₂ : ∀ f ∈ I₂, ∀ m : ℕ, MvPolynomial.homogeneousComponent m f ∈ I₂ :=
    isHomog_colon_singleton hI ha
  have hdim_le : ∀ J : Ideal P, I ≤ J → ringKrullDim (P ⧸ J) ≤ (d : WithBot ℕ∞) := fun J hIJ ↦ by
    have hk : ringKrullDim (P ⧸ J) ≤ ringKrullDim (P ⧸ I) := by
      rw [ringKrullDim_quotient, ringKrullDim_quotient]
      exact Order.krullDim_le_of_strictMono (fun p ↦ ⟨p.1, hIJ.trans p.2⟩) (fun _ _ h ↦ h)
    exact hk.trans hdim
  have hI_le_I₂ : I ≤ I₂ := fun x hx ↦
    Submodule.mem_colon_span_singleton.mpr (by rw [smul_eq_mul]; exact I.mul_mem_right a hx)
  have hb_mem_I₂ : b ∈ I₂ :=
    Submodule.mem_colon_span_singleton.mpr (by rw [smul_eq_mul, mul_comm]; exact hab)
  obtain ⟨C₁, hC₁⟩ := ih I₁ (lt_of_le_of_ne le_sup_left fun h ↦
    ha_nmem (h ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))) hI₁ (hdim_le I₁ le_sup_left)
  obtain ⟨C₂, hC₂⟩ := ih I₂ (lt_of_le_of_ne hI_le_I₂ fun h ↦ hb_nmem (h ▸ hb_mem_I₂)) hI₂
    (hdim_le I₂ hI_le_I₂)
  refine ⟨C₁ + C₂, fun N ↦ ?_⟩
  calc ∑ m ∈ Finset.range (N + 1), dimQuot I m
      ≤ (∑ m ∈ Finset.range (N + 1), dimQuot I₁ m) +
          ∑ m ∈ Finset.range (N + 1), (if k ≤ m then dimQuot I₂ (m - k) else 0) :=
        (Finset.sum_le_sum fun m _ ↦ dimQuot_le_colon_add_sup hI ha m).trans_eq
          (Finset.sum_add_distrib)
    _ ≤ C₁ * (N + 1) ^ d + C₂ * (N + 1) ^ d :=
        Nat.add_le_add (hC₁ N) ((sum_shift_dimQuot_le I₂ k N).trans (hC₂ N))
    _ = (C₁ + C₂) * (N + 1) ^ d := (Nat.add_mul C₁ C₂ _).symm

/-- **Polynomial cumulative growth bound from Krull dimension**: for any homogeneous ideal `I` of
`MvPolynomial ι K` (`[Field K] [Finite ι]`) with `ringKrullDim (P ⧸ I) ≤ d`, the cumulative
`K`-dimension of the graded pieces of `P ⧸ I` grows at most as `C * (N + 1) ^ d`. -/
theorem cumulative_finrank_quotient_homogeneous_le (K : Type u) (ι : Type w)
    [Field K] [Finite ι] (d : ℕ) (I : Ideal (MvPolynomial ι K))
    (hI : ∀ f ∈ I, ∀ m : ℕ, MvPolynomial.homogeneousComponent m f ∈ I)
    (hdim : ringKrullDim (MvPolynomial ι K ⧸ I) ≤ (d : WithBot ℕ∞)) :
    ∃ C : ℕ, ∀ N : ℕ,
      (∑ m ∈ Finset.range (N + 1),
        Module.finrank K ((MvPolynomial.homogeneousSubmodule ι K m).map
          (Ideal.Quotient.mkₐ K I).toLinearMap)) ≤
      C * (N + 1) ^ d := by
  classical
  let P := MvPolynomial ι K
  have _ : IsNoetherianRing P := MvPolynomial.isNoetherianRing
  induction d generalizing I with
  | zero =>
    exact (wellFounded_gt (α := Ideal P)).induction
      (C := fun J ↦ (∀ f ∈ J, ∀ m : ℕ, MvPolynomial.homogeneousComponent m f ∈ J) →
        ringKrullDim (P ⧸ J) ≤ (0 : WithBot ℕ∞) →
        ∃ C : ℕ, ∀ N : ℕ, (∑ m ∈ Finset.range (N + 1), dimQuot J m) ≤ C * (N + 1) ^ 0)
      I (fun I ih hI hdim ↦ by
        by_cases htop : I = ⊤
        · refine ⟨0, fun N ↦ ?_⟩; subst htop
          exact le_of_eq_of_le (Finset.sum_eq_zero fun m _ ↦ dimQuot_top m) (Nat.zero_le _)
        by_cases hp : I.IsPrime
        · have hall : ∀ i : ι, MvPolynomial.X i ∈ I := fun i ↦ by
            by_contra hi
            let 𝔪₀ := RingHom.ker (MvPolynomial.constantCoeff (σ := ι) (R := K))
            have _ : 𝔪₀.IsPrime := RingHom.ker_isPrime _
            have hI_le : I ≤ 𝔪₀ := fun f hf ↦ by
              change f.coeff 0 = 0
              have h0 := hI f hf 0
              rw [MvPolynomial.homogeneousComponent_zero] at h0
              by_contra hc
              exact htop (I.eq_top_of_isUnit_mem h0 (IsUnit.map MvPolynomial.C (Ne.isUnit hc)))
            have hXi : MvPolynomial.X i ∈ 𝔪₀ := by simp [𝔪₀]
            have hlt : I < 𝔪₀ := lt_of_le_of_ne hI_le fun heq ↦ hi (heq ▸ hXi)
            let ch : LTSeries (PrimeSpectrum P) :=
              ⟨1, Fin.cons ⟨I, hp⟩ (Fin.cons ⟨𝔪₀, inferInstance⟩ finZeroElim), fun j ↦ by
                fin_cases j; exact hlt⟩
            have h1 : ((1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (P ⧸ I) := by
              rw [ringKrullDim_quotient]
              exact le_iSup (fun s : LTSeries _ ↦ (s.length : WithBot ℕ∞))
                ⟨1, fun j ↦ ⟨ch j, by
                  rw [PrimeSpectrum.mem_zeroLocus]
                  fin_cases j
                  · exact SetLike.coe_subset_coe.mpr le_rfl
                  · exact SetLike.coe_subset_coe.mpr hI_le⟩, ch.step⟩
            have hlt0 := h1.trans hdim
            exact absurd (by exact_mod_cast hlt0 : 1 ≤ 0) (by omega)
          refine ⟨1, fun N ↦ ?_⟩
          rw [Finset.sum_eq_single 0 (fun m _ hm ↦ dimQuot_eq_zero_of_all_X_mem hall (by omega))
            (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h0), pow_zero, mul_one]
          exact dimQuot_zero_le_one I
        · exact dimQuot_nonprime_step ih hI hdim htop hp) hI hdim
  | succ d' ihd =>
    exact (wellFounded_gt (α := Ideal P)).induction
      (C := fun J ↦ (∀ f ∈ J, ∀ m : ℕ, MvPolynomial.homogeneousComponent m f ∈ J) →
        ringKrullDim (P ⧸ J) ≤ ((d' + 1 : ℕ) : WithBot ℕ∞) →
        ∃ C : ℕ, ∀ N : ℕ, (∑ m ∈ Finset.range (N + 1), dimQuot J m) ≤ C * (N + 1) ^ (d' + 1))
      I (fun I ih hI hdim ↦ by
        by_cases htop : I = ⊤
        · refine ⟨0, fun N ↦ ?_⟩; subst htop
          exact le_of_eq_of_le (Finset.sum_eq_zero fun m _ ↦ dimQuot_top m) (Nat.zero_le _)
        by_cases hp : I.IsPrime
        · by_cases hall : ∀ i : ι, MvPolynomial.X i ∈ I
          · refine ⟨1, fun N ↦ ?_⟩
            rw [Finset.sum_eq_single 0 (fun m _ hm ↦ dimQuot_eq_zero_of_all_X_mem hall (by omega))
              (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h0)]
            have hpow : 1 ≤ (N + 1) ^ (d' + 1) := Nat.one_le_pow _ _ (Nat.succ_pos N)
            exact (dimQuot_zero_le_one I).trans (by omega)
          · push Not at hall; obtain ⟨i, hi⟩ := hall
            let J := I ⊔ Ideal.span {MvPolynomial.X i}
            have hJ : ∀ f ∈ J, ∀ m : ℕ, MvPolynomial.homogeneousComponent m f ∈ J :=
              isHomog_sup_span hI (MvPolynomial.isHomogeneous_X K i)
            obtain ⟨C_J, hC_J⟩ := ihd J hJ (ringKrullDim_sup_X_lt_of_isPrime hi hdim)
            have hcol : I.colon (Ideal.span ({MvPolynomial.X i} : Set P)) = I :=
              Ideal.ext fun q ↦ by
                rw [Submodule.mem_colon_span_singleton, smul_eq_mul]
                exact ⟨fun h ↦ (hp.mem_or_mem h).resolve_right hi, I.mul_mem_right _⟩
            have hrec : ∀ m : ℕ, dimQuot I m ≤ 1 + ∑ t ∈ Finset.range (m + 1), dimQuot J t := by
              intro m; induction m with
              | zero => exact (dimQuot_zero_le_one I).trans (Nat.le_add_right 1 _)
              | succ m ihm =>
                have hstep := dimQuot_le_colon_add_sup hI (MvPolynomial.isHomogeneous_X K i) (m + 1)
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 1 ≤ m + 1) h),
                  hcol, Nat.add_sub_cancel] at hstep
                have hsum_succ : ∑ t ∈ Finset.range (m + 2), dimQuot J t =
                    (∑ t ∈ Finset.range (m + 1), dimQuot J t) + dimQuot J (m + 1) :=
                  Finset.sum_range_succ (fun t ↦ dimQuot J t) (m + 1)
                change dimQuot I (m + 1) ≤ 1 + ∑ t ∈ Finset.range (m + 2), dimQuot J t
                dsimp only [J] at ihm hsum_succ ⊢
                omega
            refine ⟨1 + C_J, fun N ↦ ?_⟩
            have hpt : ∀ m ∈ Finset.range (N + 1), dimQuot I m ≤ (1 + C_J) * (N + 1) ^ d' := by
              intro m hm; have hm_lt : m < N + 1 := Finset.mem_range.mp hm
              have hpow : 1 ≤ (N + 1) ^ d' := Nat.one_le_pow d' (N + 1) (Nat.succ_pos N)
              calc dimQuot I m
                  ≤ 1 + ∑ t ∈ Finset.range (m + 1), dimQuot J t := hrec m
                _ ≤ 1 + C_J * (m + 1) ^ d' := Nat.add_le_add_left (hC_J m) 1
                _ ≤ 1 * (N + 1) ^ d' + C_J * (N + 1) ^ d' := Nat.add_le_add (by omega)
                    (Nat.mul_le_mul_left C_J (Nat.pow_le_pow_left (by omega) d'))
                _ = (1 + C_J) * (N + 1) ^ d' := (Nat.add_mul 1 C_J _).symm
            calc ∑ m ∈ Finset.range (N + 1), dimQuot I m
                ≤ ∑ _ ∈ Finset.range (N + 1), (1 + C_J) * (N + 1) ^ d' :=
                  Finset.sum_le_sum hpt
              _ = (N + 1) * ((1 + C_J) * (N + 1) ^ d') := by
                  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
              _ = (1 + C_J) * (N + 1) ^ (d' + 1) := by rw [pow_succ']; ring
        · exact dimQuot_nonprime_step ih hI hdim htop hp) hI hdim

end GradedGrowthBounds

end PaperLib.WeylAlgebra

