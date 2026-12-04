module

public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import TauCeti.RingTheory.GlobalDimension

import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import TauCeti.RingTheory.Regular.ProjectiveDimension

/-!
# Global Dimension Characterization and Residue Cardinality Bounds for Dedekind Domains

This module establishes two classical structural theorems for Dedekind domains on top of
`Mathlib` and `TauCeti.RingTheory.GlobalDimension`:

1. **Hereditary domains are Dedekind domains** ($\mathrm{gldim}(A) \le 1 \iff A$ is a Dedekind
   domain): for an integral domain $A$, every nonzero projective ideal is finitely generated and
   invertible as a fractional ideal via the dual-basis argument. Conversely, every ideal of a
   Dedekind domain is projective, and by dimension shifting on cyclic modules $A / I$ this yields
   the biconditional equivalence `IsDomain.isDedekindDomain_iff_globalDimension_le_one`, together
   with `IsDedekindDomain.globalDimension_eq_one_of_not_isField` for non-field Dedekind domains.
2. **Kearnes--Oman cardinality bound for DVRs and Dedekind domains**: every discrete valuation
   ring $V$ satisfies $|V| \le |\kappa_V|^{\aleph_0}$ by embedding $V$ into
   $\prod_{r \ge 1} V / \pi^r V$ via the Hausdorff property of the maximal ideal and induction on
   $|V / \pi^r V| = |\kappa_V|^r$. Localizing a Dedekind domain $A$ at any nonzero maximal ideal
   $\mathfrak{m}$ yields $|A| \le |A / \mathfrak{m}|^{\aleph_0}$, and in particular
   $|A| \le \mathfrak{c}$ whenever $A / \mathfrak{m}$ is finite.

## Main declarations

- `IsDomain.fg_and_isUnit_fractionalIdeal_of_projective_ideal`: every nonzero projective ideal of
  an integral domain is finitely generated and invertible as a fractional ideal.
- `IsDomain.isDedekindDomain_of_forall_projective_ideal`: an integral domain in which every ideal
  is projective is a Dedekind domain.
- `IsDomain.forall_projective_ideal_of_globalDimension_le_one`: a commutative ring of global
  dimension at most $1$ has all ideals projective.
- `IsDedekindDomain.forall_projective_ideal`: every ideal of a Dedekind domain is projective.
- `IsDedekindDomain.globalDimension_le_one`: every Dedekind domain has global dimension at most
  $1$.
- `IsDomain.isDedekindDomain_iff_globalDimension_le_one`: an integral domain is a Dedekind domain
  if and only if its global dimension is at most $1$.
- `IsDedekindDomain.globalDimension_eq_one_of_not_isField`: a Dedekind domain that is not a field
  has global dimension equal to $1$.
- `IsDiscreteValuationRing.card_le_card_residueField_pow_aleph0`: Kearnes--Oman cardinality bound
  $|V| \le |\kappa_V|^{\aleph_0}$ for a discrete valuation ring $V$.
- `IsDedekindDomain.card_le_card_quotient_pow_aleph0`: Kearnes--Oman cardinality bound
  $|A| \le |A / \mathfrak{m}|^{\aleph_0}$ for a Dedekind domain $A$ and nonzero maximal ideal
  $\mathfrak{m}$.
- `IsDedekindDomain.card_le_continuum_of_finite_quotient`: $|A| \le \mathfrak{c}$ for a Dedekind
  domain $A$ with a nonzero maximal ideal having finite quotient.
- `IsDomain.globalDimension_int_le_one`, `IsDomain.globalDimension_rat_le_one`,
  `Polynomial.not_globalDimension_int_le_one`: concrete nontrivial positive and negative witnesses.
-/

@[expose] public section

universe u v

section HereditaryDedekind

open CategoryTheory FractionalIdeal Ideal
open scoped nonZeroDivisors Pointwise

section DomainIdeals

variable {A : Type u} [CommRing A] [IsDomain A]

/-- In an integral domain $A$, every nonzero projective ideal $I$ is finitely generated and
invertible as a fractional ideal in $\mathrm{Frac}(A)$. -/
theorem IsDomain.fg_and_isUnit_fractionalIdeal_of_projective_ideal {I : Ideal A} (hI : I ≠ ⊥)
    [Module.Projective A I] :
    I.FG ∧ IsUnit (I : FractionalIdeal A⁰ (FractionRing A)) := by
  classical
  obtain ⟨s, hs⟩ := ‹Module.Projective A I›.out
  obtain ⟨a, haI, ha0⟩ := I.ne_bot_iff.mp hI
  let a' : I := ⟨a, haI⟩
  let F : Finset I := (s a').support
  have hsupport : ∀ x : I, (s x).support ⊆ F := by
    intro x j hj
    have hxj : s x j ≠ 0 := Finsupp.mem_support_iff.mp hj
    have hcomm : a * s x j = x.1 * s a' j := by
      have h1 : s (a • x) = a • s x := map_smul s a x
      have h2 : s (x.1 • a') = x.1 • s a' := map_smul s x.1 a'
      have heq : a • x = x.1 • a' := Subtype.ext (mul_comm a x.1)
      have h3 := DFunLike.congr_fun (h1.symm.trans (congrArg s heq |>.trans h2)) j
      simpa [Finsupp.smul_apply, smul_eq_mul] using h3
    by_contra hjF
    have hzero : s a' j = 0 := Finsupp.notMem_support_iff.mp hjF
    rw [hzero, mul_zero] at hcomm
    exact hxj ((mul_eq_zero.mp hcomm).resolve_left ha0)
  have hrep : ∀ x : I, x.1 = ∑ j ∈ F, s x j * j.1 := by
    intro x
    have hx := congrArg Subtype.val (hs x)
    have hsum : (Finsupp.linearCombination A id (s x)).1 =
        ∑ j ∈ (s x).support, s x j * j.1 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [smul_eq_mul]
    rw [hsum] at hx
    rw [← hx]
    exact Finset.sum_subset (hsupport x) fun j _ hj ↦ by
      rw [Finsupp.notMem_support_iff.mp hj, zero_mul]
  have hFG : I.FG := by
    refine ⟨F.image Subtype.val, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      rintro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact j.2
    · intro x hx
      rw [show x = (⟨x, hx⟩ : I).1 from rfl, hrep ⟨x, hx⟩]
      refine Ideal.sum_mem _ fun j hj ↦ ?_
      exact Ideal.mul_mem_left _ (s ⟨x, hx⟩ j)
        (Ideal.subset_span (Finset.mem_image_of_mem _ hj))
  refine ⟨hFG, ?_⟩
  let K := FractionRing A
  have hIfrac : (I : FractionalIdeal A⁰ K) ≠ 0 := coeIdeal_ne_zero.mpr hI
  have haK : algebraMap A K a ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr ha0
  let q : I → K := fun j ↦ algebraMap A K (s a' j) / algebraMap A K a
  have hq_mem : ∀ j : I, q j ∈ (I : FractionalIdeal A⁰ K)⁻¹ := by
    intro j
    rw [mem_inv_iff hIfrac]
    intro y hy
    rcases (mem_coeIdeal A⁰).mp hy with ⟨x, hxI, rfl⟩
    rw [mem_one_iff]
    refine ⟨s ⟨x, hxI⟩ j, ?_⟩
    have hcomm : a * s ⟨x, hxI⟩ j = x * s a' j := by
      have h1 : s (a • (⟨x, hxI⟩ : I)) = a • s ⟨x, hxI⟩ := map_smul s a ⟨x, hxI⟩
      have h2 : s (x • a') = x • s a' := map_smul s x a'
      have heq : a • (⟨x, hxI⟩ : I) = x • a' := Subtype.ext (mul_comm a x)
      have h3 := DFunLike.congr_fun (h1.symm.trans (congrArg s heq |>.trans h2)) j
      simpa [Finsupp.smul_apply, smul_eq_mul] using h3
    dsimp only [q]
    rw [div_mul_eq_mul_div, eq_div_iff haK, ← map_mul, ← map_mul, mul_comm (s ⟨x, hxI⟩ j) a,
      hcomm, mul_comm]
  rw [← mul_inv_cancel_iff_isUnit K]
  refine le_antisymm ?_ ?_
  · rw [FractionalIdeal.mul_le]
    intro x hx y hy
    rw [mul_comm]
    exact (mem_inv_iff hIfrac).mp hy x hx
  · rw [FractionalIdeal.one_le]
    have hsum_one : ∑ j ∈ F, algebraMap A K j.1 * q j = 1 := by
      have h1 : ∑ j ∈ F, algebraMap A K j.1 * q j =
          (∑ j ∈ F, algebraMap A K (s a' j * j.1)) / algebraMap A K a := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [q]
        rw [div_eq_mul_inv, map_mul]
        ring
      rw [h1, ← map_sum, ← hrep a', div_self haK]
    rw [← hsum_one]
    exact Submodule.sum_mem _ fun j _ ↦
      FractionalIdeal.mul_mem_mul (mem_coeIdeal_of_mem A⁰ j.2) (hq_mem j)

/-- An integral domain in which every ideal is projective is a Dedekind domain. -/
theorem IsDomain.isDedekindDomain_of_forall_projective_ideal
    (h : ∀ I : Ideal A, Module.Projective A I) : IsDedekindDomain A := by
  rw [isDedekindDomain_iff_mul_inv_cancel (K := FractionRing A)]
  intro J hJ
  obtain ⟨a, I, ha, hJI⟩ := exists_eq_spanSingleton_mul (K := FractionRing A) J
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    apply hJ
    rw [hJI, hbot, coeIdeal_bot, mul_zero]
    rfl
  have hI_unit : IsUnit (I : FractionalIdeal A⁰ (FractionRing A)) :=
    have := h I
    (IsDomain.fg_and_isUnit_fractionalIdeal_of_projective_ideal hI_ne).2
  have haK : algebraMap A (FractionRing A) a ≠ 0 :=
    (map_ne_zero_iff (algebraMap A (FractionRing A))
      (IsFractionRing.injective A (FractionRing A))).mpr ha
  have hspan_unit : IsUnit (spanSingleton A⁰ (algebraMap A (FractionRing A) a)⁻¹) := by
    rw [← mul_inv_cancel_iff_isUnit (FractionRing A)]
    exact spanSingleton_mul_inv (FractionRing A) (inv_ne_zero haK)
  have hJ_unit : IsUnit J := by
    rw [hJI]
    exact hspan_unit.mul hI_unit
  exact (mul_inv_cancel_iff_isUnit (FractionRing A)).mpr hJ_unit

end DomainIdeals

section GlobalDimIdeals

/-- In a commutative ring of global dimension at most $1$, every ideal is projective. -/
theorem IsDomain.forall_projective_ideal_of_globalDimension_le_one {A : Type u} [CommRing A]
    (h : TauCeti.globalDimension.{u} A ≤ 1) (I : Ideal A) : Module.Projective A I := by
  have hQ : HasProjectiveDimensionLE (ModuleCat.of A (A ⧸ I)) 1 :=
    (TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE.{u} A 1).mp h
      (ModuleCat.of A (A ⧸ I))
  have hker : HasProjectiveDimensionLE (ModuleCat.of A (LinearMap.ker I.mkQ)) 0 :=
    (LinearMap.hasProjectiveDimensionLE_succ_iff_ker I.mkQ_surjective 0).mp hQ
  have hcat : Projective (ModuleCat.of A (LinearMap.ker I.mkQ)) :=
    (projective_iff_hasProjectiveDimensionLE_zero _).mpr hker
  have hmod : Module.Projective A (LinearMap.ker I.mkQ) :=
    (IsProjective.iff_projective (R := A) (LinearMap.ker I.mkQ)).mpr hcat
  exact Module.Projective.of_equiv' (LinearEquiv.ofEq (LinearMap.ker I.mkQ) I I.ker_mkQ)

end GlobalDimIdeals

section DedekindGlobalDim

variable {A : Type u} [CommRing A] [IsDedekindDomain A]

/-- Every ideal of a Dedekind domain is a projective module. -/
theorem IsDedekindDomain.forall_projective_ideal (I : Ideal A) :
    Module.Projective A I := by
  classical
  by_cases hI : I = ⊥
  · subst hI
    refine ⟨⟨0, fun x ↦ ?_⟩⟩
    exact Subsingleton.elim _ x
  · let K := FractionRing A
    have hIfrac : (I : FractionalIdeal A⁰ K) ≠ 0 := coeIdeal_ne_zero.mpr hI
    have hmul : (I : FractionalIdeal A⁰ K) * (I : FractionalIdeal A⁰ K)⁻¹ = 1 :=
      mul_inv_cancel₀ hIfrac
    have hone : (1 : K) ∈ (I : FractionalIdeal A⁰ K) * (I : FractionalIdeal A⁰ K)⁻¹ := by
      rw [hmul]
      exact FractionalIdeal.one_mem_one A⁰
    obtain ⟨S, T, hSI, hTinv, hmem⟩ := mem_span_mul_finite_of_mem_mul hone
    have hmem_span : (1 : K) ∈ Submodule.span A ((S * T : Finset K) : Set K) := by
      simpa only [Finset.coe_mul] using hmem
    rw [Finsupp.mem_span_iff_linearCombination] at hmem_span
    obtain ⟨c, hc⟩ := hmem_span
    have hdecomp : ∃ (n : ℕ) (x : Fin n → I) (q : Fin n → K),
        (∀ i, q i ∈ (I : FractionalIdeal A⁰ K)⁻¹) ∧
        ∑ i, algebraMap A K (x i).1 * q i = 1 := by
      have hprod : ∀ z ∈ (S * T : Finset K),
          ∃ y : I, ∃ q : K, q ∈ (I : FractionalIdeal A⁰ K)⁻¹ ∧
            z = algebraMap A K y.1 * q := by
        intro z hz
        rcases Finset.mem_mul.mp hz with ⟨u, huS, v, hvT, rfl⟩
        rcases (mem_coeIdeal A⁰).mp (hSI huS) with ⟨y, hyI, rfl⟩
        exact ⟨⟨y, hyI⟩, v, hTinv hvT, rfl⟩
      choose y q hq hyq using hprod
      let e := (S * T).equivFin
      refine ⟨(S * T).card, fun i ↦ y (e.symm i).1 (e.symm i).2,
        fun i ↦ algebraMap A K (c (e.symm i)) * q (e.symm i).1 (e.symm i).2,
        fun i ↦ ?_, ?_⟩
      · dsimp only
        rw [← Algebra.smul_def, ← FractionalIdeal.mem_coeToSubmodule]
        exact Submodule.smul_mem _ (c (e.symm i)) (FractionalIdeal.mem_coeToSubmodule.mpr (hq _ _))
      · rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
        refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
        rw [Algebra.smul_def, hyq (e.symm i).1 (e.symm i).2]
        ring
    obtain ⟨n, x, q, hq, hsum⟩ := hdecomp
    have hqx : ∀ (i : Fin n) (y : I), ∃ r : A, algebraMap A K r = q i * algebraMap A K y.1 := by
      intro i y
      have h1 : q i * algebraMap A K y.1 ∈ (1 : FractionalIdeal A⁰ K) :=
        (mem_inv_iff hIfrac).mp (hq i) (algebraMap A K y.1) (mem_coeIdeal_of_mem A⁰ y.2)
      exact (mem_one_iff A⁰).mp h1
    choose f hf using hqx
    have hf_add : ∀ (i : Fin n) (y z : I), f i (y + z) = f i y + f i z := by
      intro i y z
      apply IsFractionRing.injective A K
      rw [map_add, hf, hf, hf]
      push_cast
      ring
    have hf_smul : ∀ (i : Fin n) (r : A) (y : I), f i (r • y) = r * f i y := by
      intro i r y
      apply IsFractionRing.injective A K
      have hval : (r • y : I).1 = r * y.1 := rfl
      rw [map_mul, hf, hf, hval, map_mul]
      ring
    let φ : Fin n → (I →ₗ[A] A) := fun i ↦
      { toFun := f i
        map_add' := hf_add i
        map_smul' := fun r y ↦ by simpa [smul_eq_mul] using hf_smul i r y }
    let inc : I →ₗ[A] (Fin n → A) :=
      { toFun := fun y i ↦ φ i y
        map_add' := fun y z ↦ by ext i; exact map_add (φ i) y z
        map_smul' := fun r y ↦ by ext i; exact map_smul (φ i) r y }
    let proj : (Fin n → A) →ₗ[A] I :=
      { toFun := fun v ↦ ∑ i, v i • x i
        map_add' := fun v w ↦ by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    refine Module.Projective.of_split inc proj ?_
    ext y
    apply IsFractionRing.injective A K
    have hcomp : ((proj ∘ₗ inc) y).1 = ∑ i, f i y * (x i).1 := by
      simp [proj, inc, φ, smul_eq_mul]
    rw [hcomp, LinearMap.id_apply, map_sum]
    calc
      ∑ i, algebraMap A K (f i y * (x i).1)
          = ∑ i, (q i * algebraMap A K y.1) * algebraMap A K (x i).1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_mul, hf i y]
      _ = (∑ i, algebraMap A K (x i).1 * q i) * algebraMap A K y.1 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = algebraMap A K y.1 := by rw [hsum, one_mul]

/-- Every Dedekind domain has global dimension at most $1$. -/
theorem IsDedekindDomain.globalDimension_le_one [Small.{v} A] :
    TauCeti.globalDimension.{v} A ≤ 1 := by
  rw [TauCeti.globalDimension_eq_globalDimension.{v, u} A]
  refine ((TauCeti.globalDimension_le_tfae.{u} A 1).out 3 1).mp fun I ↦ ?_
  have hprojI : Module.Projective A I := IsDedekindDomain.forall_projective_ideal I
  have hprojKer : Module.Projective A (LinearMap.ker I.mkQ) :=
    Module.Projective.of_equiv' (LinearEquiv.ofEq I (LinearMap.ker I.mkQ) I.ker_mkQ.symm)
  have hpd0 : HasProjectiveDimensionLE (ModuleCat.of A (LinearMap.ker I.mkQ)) 0 :=
    (projective_iff_hasProjectiveDimensionLE_zero _).mp
      ((IsProjective.iff_projective (R := A) (LinearMap.ker I.mkQ)).mp hprojKer)
  have hpd1 : HasProjectiveDimensionLE (ModuleCat.of A (A ⧸ I)) 1 :=
    (LinearMap.hasProjectiveDimensionLE_succ_iff_ker I.mkQ_surjective 0).mpr hpd0
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{u, u}
    (M := ModuleCat.of A (A ⧸ I)) (Shrink.linearEquiv.{u} A (A ⧸ I)).symm 1

/-- A Dedekind domain that is not a field has global dimension equal to $1$. -/
theorem IsDedekindDomain.globalDimension_eq_one_of_not_isField [Small.{v} A]
    (hA : ¬ IsField A) : TauCeti.globalDimension.{v} A = 1 := by
  refine le_antisymm IsDedekindDomain.globalDimension_le_one ?_
  obtain ⟨I, hbot, htop⟩ := Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top.mp hA
  obtain ⟨a, haI, ha0⟩ := I.ne_bot_iff.mp hbot.ne'
  have ha' : ¬ IsUnit a := fun hu ↦ htop.ne (Ideal.eq_top_of_isUnit_mem I haI hu)
  exact (ModuleCat.projectiveDimension_quotient_span_singleton_eq_one
    (mem_nonZeroDivisors_of_ne_zero ha0) ha').symm.le.trans
    (ModuleCat.projectiveDimension_le_globalDimension _)

end DedekindGlobalDim

/-- An integral domain is a Dedekind domain if and only if its global dimension is at most $1$. -/
theorem IsDomain.isDedekindDomain_iff_globalDimension_le_one {A : Type u} [CommRing A]
    [IsDomain A] [Small.{v} A] :
    IsDedekindDomain A ↔ TauCeti.globalDimension.{v} A ≤ 1 := by
  refine ⟨fun _ ↦ IsDedekindDomain.globalDimension_le_one, fun h ↦ ?_⟩
  rw [TauCeti.globalDimension_eq_globalDimension.{v, u} A] at h
  exact IsDomain.isDedekindDomain_of_forall_projective_ideal
    (IsDomain.forall_projective_ideal_of_globalDimension_le_one h)

end HereditaryDedekind

section KearnesOmanCardinality

open Cardinal

/-- For a discrete valuation ring $V$ with uniformizer $\pi$ and $r \ge 1$, the quotient
$V / (\pi^r)$ has cardinality $|\kappa_V|^r$. -/
private lemma IsDiscreteValuationRing.card_quotient_span_pow_eq {V : Type u} [CommRing V]
    [IsDomain V] [IsDiscreteValuationRing V] {π : V} (hπ : Irreducible π) :
    ∀ r : ℕ, 1 ≤ r →
      #(V ⧸ Ideal.span {π ^ r}) = #(IsLocalRing.ResidueField V) ^ (r : Cardinal.{u}) := by
  intro r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_one, power_one]
    have hmax : IsLocalRing.maximalIdeal V = Ideal.span {π} := hπ.maximalIdeal_eq
    have heq : Ideal.span {π ^ 1} = IsLocalRing.maximalIdeal V := by
      rw [pow_one, hmax]
    exact Cardinal.mk_congr (Ideal.quotEquivOfEq heq).toEquiv
  | succ k ih =>
    have hle : Ideal.span {π ^ (k + 2)} ≤ Ideal.span {π ^ (k + 1)} := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact pow_dvd_pow π (Nat.le_succ (k + 1))
    let q : (V ⧸ Ideal.span {π ^ (k + 2)}) →ₗ[V] (V ⧸ Ideal.span {π ^ (k + 1)}) :=
      Submodule.factor hle
    have hq_surj : Function.Surjective q := Submodule.factor_surjective hle
    let e_split : (V ⧸ Ideal.span {π ^ (k + 2)}) ≃
        (V ⧸ Ideal.span {π ^ (k + 1)}) × LinearMap.ker q := by
      let f : (V ⧸ Ideal.span {π ^ (k + 2)}) ≃
          ((V ⧸ Ideal.span {π ^ (k + 2)}) ⧸ (LinearMap.ker q).toAddSubgroup) ×
            (LinearMap.ker q).toAddSubgroup :=
        AddSubgroup.addGroupEquivQuotientProdAddSubgroup
      let g : ((V ⧸ Ideal.span {π ^ (k + 2)}) ⧸ (LinearMap.ker q).toAddSubgroup) ≃
          (V ⧸ Ideal.span {π ^ (k + 1)}) :=
        (LinearMap.quotKerEquivOfSurjective q hq_surj).toEquiv
      exact f.trans (Equiv.prodCongr g (Equiv.refl _))
    let mulPow : V →ₗ[V] (V ⧸ Ideal.span {π ^ (k + 2)}) :=
      (Ideal.span {π ^ (k + 2)}).mkQ.comp (LinearMap.mulLeft V (π ^ (k + 1)))
    have hker_mul : LinearMap.ker mulPow = IsLocalRing.maximalIdeal V := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, hπ.maximalIdeal_eq,
        Ideal.mem_span_singleton]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have hpow : π ^ (k + 2) = π ^ (k + 1) * π := pow_succ π (k + 1)
        rw [hpow, mul_assoc] at hc
        exact mul_left_cancel₀ (pow_ne_zero (k + 1) hπ.ne_zero) hc
      · rintro ⟨c, rfl⟩
        exact ⟨c, by ring⟩
    have hrange_mul : LinearMap.range mulPow = LinearMap.ker q := by
      ext y
      induction y using Submodule.Quotient.induction_on with
      | _ v =>
        rw [LinearMap.mem_range, LinearMap.mem_ker]
        have hqv : q (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := rfl
        rw [hqv, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
        constructor
        · rintro ⟨x, hx⟩
          have hdiff : π ^ (k + 1) * x - v ∈ Ideal.span {π ^ (k + 2)} :=
            Ideal.Quotient.eq.mp hx
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hdiff
          refine ⟨x - π * c, ?_⟩
          have hpow : π ^ (k + 2) = π ^ (k + 1) * π := pow_succ π (k + 1)
          rw [hpow] at hc
          linear_combination -hc
        · rintro ⟨x, rfl⟩
          exact ⟨x, rfl⟩
    let e_ker : IsLocalRing.ResidueField V ≃ LinearMap.ker q :=
      (Ideal.quotEquivOfEq hker_mul.symm).toEquiv.trans
        ((mulPow.quotKerEquivRange).toEquiv.trans (LinearEquiv.ofEq _ _ hrange_mul).toEquiv)
    have hcard : #(V ⧸ Ideal.span {π ^ (k + 2)}) =
        #(V ⧸ Ideal.span {π ^ (k + 1)}) * #(IsLocalRing.ResidueField V) := by
      rw [Cardinal.mk_congr e_split, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
        Cardinal.mk_congr e_ker]
    rw [hcard, ih (Nat.le_add_left 1 k)]
    have hk : ((k + 1 + 1 : ℕ) : Cardinal.{u}) = ((k + 1 : ℕ) : Cardinal.{u}) + 1 := by
      push_cast
      rfl
    rw [hk, Cardinal.power_add, Cardinal.power_one]

/-- **Kearnes--Oman cardinality bound for DVRs**: every discrete valuation ring $V$ satisfies
$|V| \le |\kappa_V|^{\aleph_0}$, where $\kappa_V$ is the residue field of $V$. -/
theorem IsDiscreteValuationRing.card_le_card_residueField_pow_aleph0 {V : Type u} [CommRing V]
    [IsDomain V] [IsDiscreteValuationRing V] :
    #V ≤ #(IsLocalRing.ResidueField V) ^ (ℵ₀ : Cardinal.{u}) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  let f : V → (r : ℕ) → V ⧸ Ideal.span {π ^ (r + 1)} :=
    fun v r ↦ Ideal.Quotient.mk (Ideal.span {π ^ (r + 1)}) v
  have hf : Function.Injective f := by
    intro x y hxy
    have hdiff : ∀ n : ℕ, x - y ∈ IsLocalRing.maximalIdeal V ^ n := by
      intro n
      cases n with
      | zero => simp
      | succ r =>
        have hr := congrFun hxy r
        dsimp only [f] at hr
        rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
        exact Ideal.Quotient.eq.mp hr
    have hzero : x - y = 0 :=
      IsHausdorff.haus' (I := IsLocalRing.maximalIdeal V) (x := x - y) fun n ↦ by
        rw [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.zero]
        exact hdiff n
    exact sub_eq_zero.mp hzero
  have hle : #V ≤ Cardinal.prod fun r : ℕ ↦ #(V ⧸ Ideal.span {π ^ (r + 1)}) := by
    simpa only [Cardinal.mk_pi] using Cardinal.mk_le_of_injective hf
  have hprod : (Cardinal.prod fun r : ℕ ↦ #(V ⧸ Ideal.span {π ^ (r + 1)})) =
      #(IsLocalRing.ResidueField V) ^
        (Cardinal.sum fun r : ℕ ↦ ((r + 1 : ℕ) : Cardinal.{u})) := by
    rw [Cardinal.power_sum]
    congr 1
    ext r
    exact IsDiscreteValuationRing.card_quotient_span_pow_eq hπ (r + 1) (Nat.succ_pos r)
  have hsum : (Cardinal.sum fun r : ℕ ↦ ((r + 1 : ℕ) : Cardinal.{u})) =
      (ℵ₀ : Cardinal.{u}) := by
    refine le_antisymm ?_ ?_
    · calc
        (Cardinal.sum fun r : ℕ ↦ ((r + 1 : ℕ) : Cardinal.{u}))
            ≤ Cardinal.sum fun _ : ℕ ↦ (ℵ₀ : Cardinal.{u}) :=
              Cardinal.sum_le_sum _ _ fun r ↦ (Cardinal.natCast_lt_aleph0 (n := r + 1)).le
        _ = Cardinal.lift.{u, 0} #ℕ * Cardinal.lift.{0, u} (ℵ₀ : Cardinal.{u}) :=
              Cardinal.sum_const ℕ (ℵ₀ : Cardinal.{u})
        _ = (ℵ₀ : Cardinal.{u}) := by
              rw [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero,
                Cardinal.aleph0_mul_aleph0]
    · calc
        (ℵ₀ : Cardinal.{u}) = Cardinal.sum fun _ : ℕ ↦ (1 : Cardinal.{u}) := by
              rw [Cardinal.sum_const, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero,
                mul_one]
        _ ≤ Cardinal.sum fun r : ℕ ↦ ((r + 1 : ℕ) : Cardinal.{u}) :=
              Cardinal.sum_le_sum _ _ fun r ↦ by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
  rw [hprod, hsum] at hle
  exact hle

/-- **Kearnes--Oman cardinality bound for Dedekind domains**: for any Dedekind domain $A$ and any
nonzero maximal ideal $\mathfrak{m}$ of $A$, $|A| \le |A / \mathfrak{m}|^{\aleph_0}$. -/
theorem IsDedekindDomain.card_le_card_quotient_pow_aleph0 {A : Type u} [CommRing A]
    [IsDedekindDomain A] (𝔪 : Ideal A) [𝔪.IsMaximal] (h𝔪 : 𝔪 ≠ ⊥) :
    #A ≤ #(A ⧸ 𝔪) ^ (ℵ₀ : Cardinal.{u}) := by
  let V := Localization.AtPrime 𝔪
  have : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A h𝔪 V
  have hinj : Function.Injective (algebraMap A V) :=
    IsLocalization.injective V 𝔪.primeCompl_le_nonZeroDivisors
  have hres : #(IsLocalRing.ResidueField V) = #(A ⧸ 𝔪) :=
    Cardinal.mk_congr (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔪 V).symm.toEquiv
  calc
    #A ≤ #V := Cardinal.mk_le_of_injective hinj
    _ ≤ #(IsLocalRing.ResidueField V) ^ (ℵ₀ : Cardinal.{u}) :=
      IsDiscreteValuationRing.card_le_card_residueField_pow_aleph0
    _ = #(A ⧸ 𝔪) ^ (ℵ₀ : Cardinal.{u}) := by rw [hres]

/-- If a Dedekind domain $A$ admits a nonzero maximal ideal $\mathfrak{m}$ with finite quotient
$A / \mathfrak{m}$, then $|A| \le \mathfrak{c} = 2^{\aleph_0}$. -/
theorem IsDedekindDomain.card_le_continuum_of_finite_quotient {A : Type u} [CommRing A]
    [IsDedekindDomain A] (𝔪 : Ideal A) [𝔪.IsMaximal] (h𝔪 : 𝔪 ≠ ⊥)
    [Finite (A ⧸ 𝔪)] : #A ≤ (𝔠 : Cardinal.{u}) := by
  have : Nontrivial (A ⧸ 𝔪) := Ideal.Quotient.nontrivial_iff.mpr ‹𝔪.IsMaximal›.ne_top
  have hfin := Fintype.ofFinite (A ⧸ 𝔪)
  have h2 : 2 ≤ Fintype.card (A ⧸ 𝔪) := Fintype.one_lt_card
  calc
    #A ≤ #(A ⧸ 𝔪) ^ (ℵ₀ : Cardinal.{u}) :=
      IsDedekindDomain.card_le_card_quotient_pow_aleph0 𝔪 h𝔪
    _ = ((Fintype.card (A ⧸ 𝔪) : ℕ) : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) := by
      rw [Cardinal.mk_fintype]
    _ = (𝔠 : Cardinal.{u}) := Cardinal.nat_power_aleph0 h2

end KearnesOmanCardinality

section Witnesses

open Polynomial

/-- Positive witness: $\mathbb{Z}$ is a Dedekind domain and hence has global dimension at most
$1$. -/
theorem IsDomain.globalDimension_int_le_one : TauCeti.globalDimension.{0} ℤ ≤ 1 :=
  IsDedekindDomain.globalDimension_le_one

/-- Positive witness: $\mathbb{Q}$ is a field (hence a Dedekind domain) and has global dimension
at most $1$. -/
theorem IsDomain.globalDimension_rat_le_one : TauCeti.globalDimension.{0} ℚ ≤ 1 :=
  IsDedekindDomain.globalDimension_le_one

/-- Negative witness: $\mathbb{Z}[X]$ is not a Dedekind domain (its nonzero prime ideal $(X)$ is
strictly contained in $(2, X)$), so its global dimension exceeds $1$. -/
theorem Polynomial.not_globalDimension_int_le_one :
    ¬ TauCeti.globalDimension.{0} (Polynomial ℤ) ≤ 1 := by
  intro h
  have hD : IsDedekindDomain (Polynomial ℤ) :=
    (IsDomain.isDedekindDomain_iff_globalDimension_le_one (A := Polynomial ℤ)).mpr h
  let P : Ideal (Polynomial ℤ) := RingHom.ker constantCoeff
  have hP_prime : P.IsPrime := RingHom.ker_isPrime constantCoeff
  have hP_ne : P ≠ ⊥ := fun hbot ↦
    X_ne_zero (Ideal.mem_bot.mp (hbot ▸ (by simp [P] : (X : Polynomial ℤ) ∈ P)))
  have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne
  let I : Ideal (Polynomial ℤ) := Ideal.comap constantCoeff (Ideal.span {(2 : ℤ)})
  have hlt : P < I := lt_of_le_of_ne (Ideal.comap_mono bot_le) fun heq ↦ by
    have h2 : (C 2 : Polynomial ℤ) ∈ I := by simp [I]
    rw [← heq, RingHom.mem_ker, constantCoeff_apply, coeff_C_zero] at h2
    omega
  refine hlt.ne (hP_max.eq_of_le (fun htop ↦ ?_) hlt.le)
  have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := by
    simpa [I] using (htop.symm ▸ Submodule.mem_top : (1 : Polynomial ℤ) ∈ I)
  rcases Ideal.mem_span_singleton.mp h1 with ⟨c, hc⟩
  omega

end Witnesses
