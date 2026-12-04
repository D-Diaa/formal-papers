module

public import PaperLib.Dynamics.Nonarchimedean.Resonance
public import Mathlib.RingTheory.MvPowerSeries.Substitution

import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# Poincaré–Dulac–Siegel Formal Power Series Linearization

For a finite coordinate index type `ι` and an eigenvalue tuple `eig : ι → R` over a commutative
ring `R`, a multivariate formal power series endomorphism `f : ι → MvPowerSeries ι R` tangent to
the diagonal linear map `Xⱼ ↦ eig j • Xⱼ` can be conjugated to its linear part via a normalized
formal power series map `h : ι → MvPowerSeries ι R` solving `h_j(eig • X) = f_j(h(X))` whenever all
homological resonance denominators `∏ i, eig i ^ m i - eig j` of total degree `≥ 2` are units in
`R`.

This module develops tangency to diagonal and identity linear maps, nonlinear remainder series,
degree causality of substitution into series of order at least two, the degree-by-degree recursive
approximants `Dynamics.formalLinearizerTrunc` and canonical formal linearizer
`Dynamics.formalLinearizer`, the Poincaré–Dulac–Siegel existence and uniqueness theorem over
arbitrary commutative rings and non-resonant eigenvalue tuples over fields, the degree-two
coefficient formula `(eig j ^ 2 - eig j)⁻¹` for the canonical quadratic perturbation
`Xⱼ ↦ eig j • Xⱼ + Xⱼ ^ 2`, and concrete positive and negative witnesses over `ℚ` and `ℤ`.

## Main declarations

- `Dynamics.IsTangentToDiagonal`, `Dynamics.IsTangentToIdentity`, `Dynamics.nonlinearPart`:
  multivariate formal power series maps fixing the origin with diagonal or identity linear part,
  together with their order-`≥ 2` nonlinear remainders.
- `Dynamics.coeff_subst_eq_of_coeff_eq_of_lt`, `Dynamics.coeff_subst_eq_zero_of_lt_two`:
  degree causality of multivariate formal power series substitution into series of order `≥ 2`.
- `Dynamics.quadraticSeries`: canonical diagonal-plus-quadratic map `Xⱼ ↦ eig j • Xⱼ + Xⱼ ^ 2`.
- `Dynamics.IsFormalLinearizer`: mixin `Prop` class for normalized formal linearizers solving
  `MvPowerSeries.rescale eig (h j) = MvPowerSeries.subst h (f j)` with identity linear part.
- `Dynamics.formalLinearizerTrunc`, `Dynamics.formalLinearizer`,
  `Dynamics.isFormalLinearizer_formalLinearizer`,
  `Dynamics.eq_formalLinearizer_of_isFormalLinearizer`,
  `Dynamics.existsUnique_isFormalLinearizer`: recursive approximants, canonical limit series, and
  existence and uniqueness of normalized formal linearizers under `Dynamics.HasUnitResonanceDenoms`.
- `Dynamics.IsNonResonant.isFormalLinearizer_formalLinearizer`,
  `Dynamics.IsNonResonant.eq_formalLinearizer_of_isFormalLinearizer`,
  `Dynamics.IsNonResonant.coeff_formalLinearizer_of_two_le`,
  `Dynamics.IsNonResonant.coeff_single_two_formalLinearizer_quadraticSeries`: field
  specializations and explicit degree-`2` quadratic formal linearizer coefficient formula.
- `Dynamics.coeff_single_two_formalLinearizer_quadraticSeries_two_rat`,
  `Dynamics.formalLinearizer_quadraticSeries_two_rat_ne_X`,
  `Dynamics.not_isTangentToDiagonal_const_one`, `Dynamics.not_isTangentToIdentity_zero`,
  `Dynamics.not_isFormalLinearizer_X_quadraticSeries_two_rat`: concrete witnesses over `ℚ` and `ℤ`.

## Source correspondence

- `\label{sec:dynamics_nonarchimedean}`, `\label{subsec:formal_linearization}`: formal power series
  conjugacy hierarchy and degree causality.
- `\label{def:formal_linearizer}`: `Dynamics.IsTangentToDiagonal`, `Dynamics.IsTangentToIdentity`,
  `Dynamics.nonlinearPart`, `Dynamics.quadraticSeries`, `Dynamics.IsFormalLinearizer`.
- `\label{lem:degree_causality_subst}`: `Dynamics.coeff_subst_eq_of_coeff_eq_of_lt`,
  `Dynamics.coeff_subst_eq_zero_of_lt_two`.
- `\label{thm:poincare_dulac_siegel}`: `Dynamics.formalLinearizerTrunc`,
  `Dynamics.formalLinearizer`, `Dynamics.coeff_formalLinearizerTrunc_eq_zero_of_lt`,
  `Dynamics.coeff_formalLinearizerTrunc_eq_formalLinearizer_of_le`,
  `Dynamics.coeff_formalLinearizer_of_two_le`, `Dynamics.coeff_formalLinearizer_conjugacy`,
  `Dynamics.isFormalLinearizer_formalLinearizer`,
  `Dynamics.eq_formalLinearizer_of_isFormalLinearizer`,
  `Dynamics.existsUnique_isFormalLinearizer`,
  `Dynamics.IsNonResonant.isFormalLinearizer_formalLinearizer`,
  `Dynamics.IsNonResonant.eq_formalLinearizer_of_isFormalLinearizer`,
  `Dynamics.IsNonResonant.coeff_formalLinearizer_of_two_le`.
- `\label{cor:quadratic_formal_linearizer}`:
  `Dynamics.IsNonResonant.coeff_single_two_formalLinearizer_quadraticSeries`,
  `Dynamics.coeff_single_two_formalLinearizer_quadraticSeries_two_rat`,
  `Dynamics.formalLinearizer_quadraticSeries_two_rat_ne_X`,
  `Dynamics.not_isFormalLinearizer_X_quadraticSeries_two_rat`.
-/

@[expose] public section

namespace Dynamics

section TangencyAndCausality

variable {ι R : Type*} [CommRing R]

/-- Mixin `Prop` class asserting that a multivariate formal power series map
$f : \iota \to R[[X_i : i \in \iota]]$ fixes the origin and has diagonal linear part
$X_j \mapsto \lambda_j X_j$, i.e., $f_j$ agrees with $\lambda_j X_j$ on all multi-indices of total
degree $< 2$. -/
class IsTangentToDiagonal (eig : ι → R) (f : ι → MvPowerSeries ι R) : Prop where
  /-- Every coefficient of $f_j$ of total degree $< 2$ agrees with $\lambda_j X_j$. -/
  coeff_eq_of_degree_lt_two :
    ∀ (j : ι) (d : ι →₀ ℕ), d.degree < 2 →
      MvPowerSeries.coeff d (f j) = MvPowerSeries.coeff d (eig j • MvPowerSeries.X j)

/-- Characterization of `Dynamics.IsTangentToDiagonal`: every coefficient of $f_j$ of total degree
$< 2$ agrees with $\lambda_j X_j$. -/
@[simp, grind =]
lemma isTangentToDiagonal_iff {eig : ι → R} {f : ι → MvPowerSeries ι R} :
    IsTangentToDiagonal eig f ↔
      ∀ (j : ι) (d : ι →₀ ℕ), d.degree < 2 →
        MvPowerSeries.coeff d (f j) = MvPowerSeries.coeff d (eig j • MvPowerSeries.X j) :=
  ⟨fun h ↦ h.coeff_eq_of_degree_lt_two, fun h ↦ ⟨h⟩⟩

/-- Every formal power series map tangent to a diagonal linear map has zero constant term in each
coordinate. -/
lemma IsTangentToDiagonal.constantCoeff_eq_zero (eig : ι → R) (f : ι → MvPowerSeries ι R)
    [IsTangentToDiagonal eig f] (j : ι) :
    MvPowerSeries.constantCoeff (f j) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    IsTangentToDiagonal.coeff_eq_of_degree_lt_two (eig := eig) j 0 (by simp),
    map_smul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_X,
    smul_zero]

/-- On a finite index type, every formal power series map tangent to a diagonal linear map can be
substituted into multivariate formal power series. -/
lemma IsTangentToDiagonal.hasSubst [Finite ι] (eig : ι → R) (f : ι → MvPowerSeries ι R)
    [IsTangentToDiagonal eig f] :
    MvPowerSeries.HasSubst f :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (IsTangentToDiagonal.constantCoeff_eq_zero eig f)

/-- The diagonal linear map $X_j \mapsto \lambda_j X_j$ satisfies `IsTangentToDiagonal`. -/
instance instIsTangentToDiagonalLinear (eig : ι → R) :
    IsTangentToDiagonal eig (fun j : ι ↦ eig j • (MvPowerSeries.X j : MvPowerSeries ι R)) where
  coeff_eq_of_degree_lt_two _ _ _ := rfl

/-- Mixin `Prop` class asserting that a multivariate formal power series map
$h : \iota \to R[[X_i : i \in \iota]]$ fixes the origin and is tangent to the identity
$X_j \mapsto X_j$, i.e., $h_j$ agrees with $X_j$ on all multi-indices of total degree $< 2$. -/
class IsTangentToIdentity (h : ι → MvPowerSeries ι R) : Prop where
  /-- Every coefficient of $h_j$ of total degree $< 2$ agrees with $X_j$. -/
  coeff_eq_of_degree_lt_two :
    ∀ (j : ι) (d : ι →₀ ℕ), d.degree < 2 →
      MvPowerSeries.coeff d (h j) = MvPowerSeries.coeff d (MvPowerSeries.X j)

/-- Characterization of `Dynamics.IsTangentToIdentity`: every coefficient of $h_j$ of total degree
$< 2$ agrees with $X_j$. -/
@[simp, grind =]
lemma isTangentToIdentity_iff {h : ι → MvPowerSeries ι R} :
    IsTangentToIdentity h ↔
      ∀ (j : ι) (d : ι →₀ ℕ), d.degree < 2 →
        MvPowerSeries.coeff d (h j) = MvPowerSeries.coeff d (MvPowerSeries.X j) :=
  ⟨fun hh ↦ hh.coeff_eq_of_degree_lt_two, fun hh ↦ ⟨hh⟩⟩

/-- Any formal power series map tangent to the identity is tangent to the unit diagonal map. -/
instance instIsTangentToDiagonalOneOfIdentity (h : ι → MvPowerSeries ι R)
    [IsTangentToIdentity h] : IsTangentToDiagonal (1 : ι → R) h where
  coeff_eq_of_degree_lt_two j d hd := by
    simpa only [Pi.one_apply, one_smul] using IsTangentToIdentity.coeff_eq_of_degree_lt_two j d hd

/-- Every formal power series map tangent to the identity has zero constant term. -/
lemma IsTangentToIdentity.constantCoeff_eq_zero {h : ι → MvPowerSeries ι R}
    [IsTangentToIdentity h] (j : ι) : MvPowerSeries.constantCoeff (h j) = 0 :=
  IsTangentToDiagonal.constantCoeff_eq_zero (1 : ι → R) h j

/-- Every formal power series map tangent to the identity has zero degree-$0$ coefficient in each
coordinate. -/
lemma IsTangentToIdentity.coeff_zero_eq_zero {h : ι → MvPowerSeries ι R}
    [IsTangentToIdentity h] (j : ι) : MvPowerSeries.coeff 0 (h j) = 0 := by
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact IsTangentToIdentity.constantCoeff_eq_zero j

/-- On a finite index type, every formal power series map tangent to the identity satisfies
`MvPowerSeries.HasSubst`. -/
lemma IsTangentToIdentity.hasSubst [Finite ι] {h : ι → MvPowerSeries ι R}
    [IsTangentToIdentity h] : MvPowerSeries.HasSubst h :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero IsTangentToIdentity.constantCoeff_eq_zero

/-- The coordinate identity tuple `MvPowerSeries.X` is tangent to the identity. -/
instance instIsTangentToIdentityX :
    IsTangentToIdentity (MvPowerSeries.X : ι → MvPowerSeries ι R) where
  coeff_eq_of_degree_lt_two _ _ _ := rfl

/-- The higher-order nonlinear part $g_j(X) = f_j(X) - \lambda_j X_j$ of a formal power series
map $f : \iota \to R[[X_i : i \in \iota]]$ relative to $\lambda : \iota \to R$. -/
noncomputable def nonlinearPart (eig : ι → R) (f : ι → MvPowerSeries ι R) (j : ι) :
    MvPowerSeries ι R :=
  f j - eig j • MvPowerSeries.X j

/-- Definitional expansion of `Dynamics.nonlinearPart`. -/
lemma nonlinearPart_def (eig : ι → R) (f : ι → MvPowerSeries ι R) (j : ι) :
    nonlinearPart eig f j = f j - eig j • MvPowerSeries.X j :=
  rfl

/-- Coefficient extraction on `Dynamics.nonlinearPart`:
$\mathrm{coeff}_d(f_j - \lambda_j X_j) = \mathrm{coeff}_d(f_j) - \lambda_j \mathrm{coeff}_d(X_j)$.
-/
@[simp, grind =]
lemma coeff_nonlinearPart (eig : ι → R) (f : ι → MvPowerSeries ι R) (j : ι) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (nonlinearPart eig f j) =
      MvPowerSeries.coeff d (f j) - eig j * MvPowerSeries.coeff d (MvPowerSeries.X j) := by
  simp [nonlinearPart]

/-- When $f$ is tangent to the diagonal map $\Lambda_\lambda$, every coefficient of its nonlinear
part `nonlinearPart eig f j` in total degree $< 2$ vanishes. -/
lemma IsTangentToDiagonal.coeff_nonlinearPart_eq_zero (eig : ι → R) (f : ι → MvPowerSeries ι R)
    [IsTangentToDiagonal eig f] (j : ι) {d : ι →₀ ℕ} (hd : d.degree < 2) :
    MvPowerSeries.coeff d (nonlinearPart eig f j) = 0 := by
  rw [nonlinearPart, map_sub, IsTangentToDiagonal.coeff_eq_of_degree_lt_two (eig := eig) j d hd,
    sub_self]

/-- When $f$ is tangent to the diagonal map $\Lambda_\lambda$, its nonlinear part $g_j$ has order
at least $2$. -/
lemma IsTangentToDiagonal.two_le_order_nonlinearPart (eig : ι → R) (f : ι → MvPowerSeries ι R)
    [IsTangentToDiagonal eig f] (j : ι) :
    2 ≤ (nonlinearPart eig f j).order :=
  MvPowerSeries.nat_le_order fun d hd ↦
    IsTangentToDiagonal.coeff_nonlinearPart_eq_zero eig f j (by simpa using hd)

/-- Linear-plus-nonlinear decomposition of formal power series substitution:
$f_j(h(X)) = \lambda_j h_j(X) + (f_j - \lambda_j X_j)(h(X))$ whenever `MvPowerSeries.HasSubst h`. -/
lemma subst_eq_smul_add_subst_nonlinearPart {h : ι → MvPowerSeries ι R}
    (hh : MvPowerSeries.HasSubst h) (eig : ι → R) (f : ι → MvPowerSeries ι R) (j : ι) :
    MvPowerSeries.subst h (f j) =
      eig j • h j + MvPowerSeries.subst h (nonlinearPart eig f j) := by
  have hdecomp : f j = eig j • MvPowerSeries.X j + nonlinearPart eig f j := by
    simp [nonlinearPart]
  nth_rw 1 [hdecomp]
  rw [MvPowerSeries.subst_add hh, MvPowerSeries.subst_smul hh, MvPowerSeries.subst_X hh]

/-- Degree causality of formal power series substitution into a series of order $\ge 2$: on a
finite index type $\iota$, if $g \in R[[X_i : i \in \iota]]$ vanishes on all multi-indices of total
degree $< 2$ and $h_1, h_2$ have zero constant terms and agree in total degrees $< k$ ($k \ge 1$),
then $g \circ h_1$ and $g \circ h_2$ agree on all multi-indices of total degree $\le k$. -/
theorem coeff_subst_eq_of_coeff_eq_of_lt [Finite ι] {k : ℕ} (hk : 1 ≤ k)
    {g : MvPowerSeries ι R} (hg : ∀ e : ι →₀ ℕ, e.degree < 2 → MvPowerSeries.coeff e g = 0)
    {h₁ h₂ : ι → MvPowerSeries ι R}
    (hh₁ : ∀ i, MvPowerSeries.constantCoeff (h₁ i) = 0)
    (hh₂ : ∀ i, MvPowerSeries.constantCoeff (h₂ i) = 0)
    (heq : ∀ (i : ι) (d' : ι →₀ ℕ), d'.degree < k →
      MvPowerSeries.coeff d' (h₁ i) = MvPowerSeries.coeff d' (h₂ i))
    {d : ι →₀ ℕ} (hd : d.degree ≤ k) :
    MvPowerSeries.coeff d (MvPowerSeries.subst h₁ g) =
      MvPowerSeries.coeff d (MvPowerSeries.subst h₂ g) := by
  have hg2 : (2 : ℕ∞) ≤ g.order :=
    MvPowerSeries.nat_le_order fun e he ↦ hg e (by simpa using he)
  have hord : ((k + 2 - 1 : ℕ) : ℕ∞) ≤
      (MvPowerSeries.subst h₁ g - MvPowerSeries.subst h₂ g).order :=
    MvPowerSeries.le_order_subst_sub_subst hg2
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hh₁)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hh₂)
      hh₁ hh₂ fun i ↦ MvPowerSeries.nat_le_order fun d' hd' ↦ by
        rw [map_sub, sub_eq_zero]
        exact heq i d' (by simpa using hd')
  have hlt : (d.degree : ℕ∞) < ((k + 2 - 1 : ℕ) : ℕ∞) := by
    exact_mod_cast (by omega : d.degree < k + 2 - 1)
  have hsub := MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le hlt hord)
  rwa [map_sub, sub_eq_zero] at hsub

/-- Substituting a tuple $h$ with zero constant terms into a formal power series $g$ vanishing
below total degree $2$ produces a series vanishing below total degree $2$. -/
theorem coeff_subst_eq_zero_of_lt_two [Finite ι] {g : MvPowerSeries ι R}
    (hg : ∀ e : ι →₀ ℕ, e.degree < 2 → MvPowerSeries.coeff e g = 0)
    {h : ι → MvPowerSeries ι R}
    (hh : ∀ i, MvPowerSeries.constantCoeff (h i) = 0)
    {d : ι →₀ ℕ} (hd : d.degree < 2) :
    MvPowerSeries.coeff d (MvPowerSeries.subst h g) = 0 := by
  have h0 : ∀ _ : ι, MvPowerSeries.constantCoeff (0 : MvPowerSeries ι R) = 0 :=
    fun _ ↦ map_zero _
  have heq0 : MvPowerSeries.coeff d (MvPowerSeries.subst h g) =
      MvPowerSeries.coeff d (MvPowerSeries.subst 0 g) :=
    coeff_subst_eq_of_coeff_eq_of_lt (k := 1) (by decide) hg hh h0
      (fun i d' hd' ↦ by
        have hd0 : d' = 0 := (Finsupp.degree_eq_zero_iff d').mp (by omega)
        subst hd0
        simp [hh i])
      (by omega)
  rw [heq0, MvPowerSeries.subst_zero_of_constantCoeff_zero, map_zero]
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hg 0 (by simp)

/-- Canonical diagonal-plus-quadratic formal power series map
$f_j(X) = \lambda_j X_j + X_j^2$ in `MvPowerSeries ι R`. -/
noncomputable def quadraticSeries (eig : ι → R) (j : ι) : MvPowerSeries ι R :=
  eig j • MvPowerSeries.X j + (MvPowerSeries.X j) ^ 2

/-- Definitional expansion of `Dynamics.quadraticSeries`. -/
lemma quadraticSeries_def (eig : ι → R) (j : ι) :
    quadraticSeries eig j = eig j • MvPowerSeries.X j + (MvPowerSeries.X j) ^ 2 :=
  rfl

/-- Coefficient extraction on `Dynamics.quadraticSeries`:
$\mathrm{coeff}_d(\lambda_j X_j + X_j^2) = \lambda_j \mathrm{coeff}_d(X_j) +
\mathrm{coeff}_d(X_j^2)$. -/
@[simp, grind =]
lemma coeff_quadraticSeries (eig : ι → R) (j : ι) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (quadraticSeries eig j) =
      eig j * MvPowerSeries.coeff d (MvPowerSeries.X j) +
        MvPowerSeries.coeff d ((MvPowerSeries.X j : MvPowerSeries ι R) ^ 2) := by
  simp [quadraticSeries]

/-- The nonlinear part of `Dynamics.quadraticSeries eig` at coordinate $j$ is $X_j^2$. -/
@[simp, grind =]
lemma nonlinearPart_quadraticSeries (eig : ι → R) (j : ι) :
    nonlinearPart eig (quadraticSeries eig) j =
      (MvPowerSeries.X j : MvPowerSeries ι R) ^ 2 := by
  simp [nonlinearPart, quadraticSeries]

/-- The canonical quadratic map $f_j(X) = \lambda_j X_j + X_j^2$ fixes the origin and has diagonal
linear part $\lambda$. -/
instance instIsTangentToDiagonalQuadraticSeries (eig : ι → R) :
    IsTangentToDiagonal eig (quadraticSeries eig) where
  coeff_eq_of_degree_lt_two j d hd := by
    classical
    rw [quadraticSeries, map_add, MvPowerSeries.coeff_X_pow]
    have hne : d ≠ Finsupp.single j 2 := fun h ↦ by
      rw [h, Finsupp.degree_single] at hd
      omega
    rw [ite_eq_right hne, add_zero]

/-- Substituting a tuple $h$ satisfying `MvPowerSeries.HasSubst h` into the nonlinear part of
`Dynamics.quadraticSeries eig` at coordinate $j$ yields $h_j^2$. -/
lemma subst_nonlinearPart_quadraticSeries {h : ι → MvPowerSeries ι R}
    (hh : MvPowerSeries.HasSubst h) (eig : ι → R) (j : ι) :
    MvPowerSeries.subst h (nonlinearPart eig (quadraticSeries eig) j) = (h j) ^ 2 := by
  rw [nonlinearPart_quadraticSeries, MvPowerSeries.subst_pow hh, MvPowerSeries.subst_X hh]

/-- Mixin `Prop` class asserting that $h : \iota \to R[[X_i : i \in \iota]]$ is a normalized
formal linearizer of $f$ with respect to $\lambda$, i.e., $h$ is tangent to the identity at the
origin and satisfies the formal conjugacy $h_j(\lambda X) = f_j(h(X))$ for every $j \in \iota$. -/
class IsFormalLinearizer (eig : ι → R) (f h : ι → MvPowerSeries ι R) : Prop where
  /-- Normalization at the origin: $h_j$ agrees with $X_j$ in total degrees $< 2$. -/
  coeff_eq_of_degree_lt_two :
    ∀ (j : ι) (d : ι →₀ ℕ), d.degree < 2 →
      MvPowerSeries.coeff d (h j) = MvPowerSeries.coeff d (MvPowerSeries.X j)
  /-- Coordinatewise formal power series conjugacy $h_j(\lambda X) = f_j(h(X))$. -/
  rescale_eq_subst :
    ∀ j : ι, MvPowerSeries.rescale eig (h j) = MvPowerSeries.subst h (f j)

/-- Characterization of `Dynamics.IsFormalLinearizer`: $h$ is tangent to the identity and satisfies
$h_j(\lambda X) = f_j(h(X))$ for every $j \in \iota$. -/
@[simp, grind =]
lemma isFormalLinearizer_iff {eig : ι → R} {f h : ι → MvPowerSeries ι R} :
    IsFormalLinearizer eig f h ↔
      IsTangentToIdentity h ∧
        ∀ j : ι, MvPowerSeries.rescale eig (h j) = MvPowerSeries.subst h (f j) :=
  ⟨fun hh ↦ ⟨⟨hh.coeff_eq_of_degree_lt_two⟩, hh.rescale_eq_subst⟩,
    fun ⟨hh, hconj⟩ ↦ ⟨hh.coeff_eq_of_degree_lt_two, hconj⟩⟩

/-- Every normalized formal linearizer $h$ of $f$ with respect to $\lambda$ is tangent to the
identity at the origin. -/
lemma IsFormalLinearizer.isTangentToIdentity (eig : ι → R) (f h : ι → MvPowerSeries ι R)
    [hh : IsFormalLinearizer eig f h] :
    IsTangentToIdentity h :=
  ⟨hh.coeff_eq_of_degree_lt_two⟩

/-- Equivalent substitution form of formal conjugacy for a normalized formal linearizer $h$:
`MvPowerSeries.subst (eig • MvPowerSeries.X) (h j) = MvPowerSeries.subst h (f j)`. -/
lemma IsFormalLinearizer.subst_smul_X_eq_subst (eig : ι → R) (f h : ι → MvPowerSeries ι R)
    [hh : IsFormalLinearizer eig f h] (j : ι) :
    MvPowerSeries.subst (eig • MvPowerSeries.X) (h j) = MvPowerSeries.subst h (f j) := by
  rw [← MvPowerSeries.rescale_eq_subst, hh.rescale_eq_subst j]

end TangencyAndCausality

section PoincareDulacSiegel

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- Coefficientwise formal conjugacy identity for any normalized formal linearizer $h$ of $f$ on a
finite index type $\iota$. -/
lemma IsFormalLinearizer.coeff_conjugacy (eig : ι → R) (f h : ι → MvPowerSeries ι R)
    [IsFormalLinearizer eig f h] (j : ι) (d : ι →₀ ℕ) :
    multiIndexMonomial eig (fun i ↦ d i) * MvPowerSeries.coeff d (h j) =
      eig j * MvPowerSeries.coeff d (h j) +
        MvPowerSeries.coeff d (MvPowerSeries.subst h (nonlinearPart eig f j)) := by
  have : IsTangentToIdentity h := IsFormalLinearizer.isTangentToIdentity eig f h
  have hconj := congrArg (MvPowerSeries.coeff d)
    (IsFormalLinearizer.rescale_eq_subst (eig := eig) (f := f) (h := h) j)
  rw [MvPowerSeries.coeff_rescale, ← multiIndexMonomial_finsupp,
    subst_eq_smul_add_subst_nonlinearPart IsTangentToIdentity.hasSubst,
    map_add, map_smul, smul_eq_mul] at hconj
  exact hconj

/-- Degree-by-degree recursive approximant $h^{(k)} : \iota \to R[[X_i : i \in \iota]]$ of the
normalized formal linearizer up to homogeneous total degree $k + 1$. -/
noncomputable def formalLinearizerTrunc (eig : ι → R) (f : ι → MvPowerSeries ι R) :
    ℕ → ι → MvPowerSeries ι R
  | 0 => MvPowerSeries.X
  | k + 1 => fun j d ↦ by
      classical
      exact if d.degree = k + 2 then
        if hu : IsUnit (resonanceDenom eig (fun i ↦ d i) j) then
          formalLinearizerStep hu.unit
            (MvPowerSeries.coeff d
              (MvPowerSeries.subst (formalLinearizerTrunc eig f k) (nonlinearPart eig f j)))
        else 0
      else MvPowerSeries.coeff d (formalLinearizerTrunc eig f k j)

/-- The base approximant `formalLinearizerTrunc eig f 0` is the coordinate identity tuple
`MvPowerSeries.X`. -/
@[simp, grind =]
lemma formalLinearizerTrunc_zero (eig : ι → R) (f : ι → MvPowerSeries ι R) :
    formalLinearizerTrunc eig f 0 = MvPowerSeries.X :=
  rfl

/-- Definitional expansion of the successor step of `Dynamics.formalLinearizerTrunc`. -/
lemma formalLinearizerTrunc_def (eig : ι → R) (f : ι → MvPowerSeries ι R) (k : ℕ) :
    formalLinearizerTrunc eig f (k + 1) = fun j d ↦ by
      classical
      exact if d.degree = k + 2 then
        if hu : IsUnit (resonanceDenom eig (fun i ↦ d i) j) then
          formalLinearizerStep hu.unit
            (MvPowerSeries.coeff d
              (MvPowerSeries.subst (formalLinearizerTrunc eig f k) (nonlinearPart eig f j)))
        else 0
      else MvPowerSeries.coeff d (formalLinearizerTrunc eig f k j) :=
  rfl

/-- Coefficientwise expansion of the $(k + 1)$-st recursive approximant
`formalLinearizerTrunc eig f (k + 1) j` at multi-index $d$. -/
lemma coeff_formalLinearizerTrunc_succ (eig : ι → R) (f : ι → MvPowerSeries ι R) (k : ℕ)
    (j : ι) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (formalLinearizerTrunc eig f (k + 1) j) = by
      classical
      exact if d.degree = k + 2 then
        if hu : IsUnit (resonanceDenom eig (fun i ↦ d i) j) then
          formalLinearizerStep hu.unit
            (MvPowerSeries.coeff d
              (MvPowerSeries.subst (formalLinearizerTrunc eig f k) (nonlinearPart eig f j)))
        else 0
      else MvPowerSeries.coeff d (formalLinearizerTrunc eig f k j) :=
  rfl

/-- The canonical normalized formal linearizer $h : \iota \to R[[X_i : i \in \iota]]$ of $f$ with
respect to $\lambda$, agreeing with $X$ in total degrees $< 2$ and with
`formalLinearizerTrunc eig f (d.degree - 1)` at every multi-index $d$ of total degree $\ge 2$. -/
noncomputable def formalLinearizer (eig : ι → R) (f : ι → MvPowerSeries ι R) (j : ι) :
    MvPowerSeries ι R :=
  fun d ↦
    if d.degree < 2 then MvPowerSeries.coeff d (MvPowerSeries.X j)
    else MvPowerSeries.coeff d (formalLinearizerTrunc eig f (d.degree - 1) j)

/-- Definitional expansion of `Dynamics.formalLinearizer`. -/
lemma formalLinearizer_def (eig : ι → R) (f : ι → MvPowerSeries ι R) (j : ι) :
    formalLinearizer eig f j = fun d ↦
      if d.degree < 2 then MvPowerSeries.coeff d (MvPowerSeries.X j)
      else MvPowerSeries.coeff d (formalLinearizerTrunc eig f (d.degree - 1) j) :=
  rfl

/-- Piecewise coefficient formula for `Dynamics.formalLinearizer eig f j` at multi-index $d$. -/
lemma coeff_formalLinearizer_eq_ite (eig : ι → R) (f : ι → MvPowerSeries ι R) (j : ι)
    (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (formalLinearizer eig f j) =
      if d.degree < 2 then MvPowerSeries.coeff d (MvPowerSeries.X j)
      else MvPowerSeries.coeff d (formalLinearizerTrunc eig f (d.degree - 1) j) :=
  rfl

/-- In total degrees $< 2$, the coefficients of `Dynamics.formalLinearizer eig f j` agree with
those of `MvPowerSeries.X j`. -/
lemma coeff_formalLinearizer_of_lt_two (eig : ι → R) (f : ι → MvPowerSeries ι R) (j : ι)
    {d : ι →₀ ℕ} (hd : d.degree < 2) :
    MvPowerSeries.coeff d (formalLinearizer eig f j) =
      MvPowerSeries.coeff d (MvPowerSeries.X j) := by
  rw [coeff_formalLinearizer_eq_ite, ite_eq_left hd]

/-- `formalLinearizer eig f` is always tangent to the identity at the origin. -/
instance instIsTangentToIdentityFormalLinearizer (eig : ι → R) (f : ι → MvPowerSeries ι R) :
    IsTangentToIdentity (formalLinearizer eig f) where
  coeff_eq_of_degree_lt_two j _ hd := coeff_formalLinearizer_of_lt_two eig f j hd

/-- Vanishing of the degree-$(k + 1)$ formal linearizer approximant on all multi-indices of total
degree $> k + 1$. -/
theorem coeff_formalLinearizerTrunc_eq_zero_of_lt (eig : ι → R) (f : ι → MvPowerSeries ι R)
    (k : ℕ) (j : ι) (d : ι →₀ ℕ) (hd : k + 1 < d.degree) :
    MvPowerSeries.coeff d (formalLinearizerTrunc eig f k j) = 0 := by
  induction k with
  | zero =>
    classical
    rw [formalLinearizerTrunc_zero, MvPowerSeries.coeff_X]
    have hne : d ≠ Finsupp.single j 1 := fun h ↦ by
      rw [h, Finsupp.degree_single] at hd
      omega
    exact ite_eq_right hne
  | succ k ih =>
    have hne : d.degree ≠ k + 2 := by omega
    rw [coeff_formalLinearizerTrunc_succ, ite_eq_right hne]
    exact ih (by omega)

/-- Stabilization of the degree-$(k + 1)$ formal linearizer approximant: for every multi-index $d$
with $\deg(d) \le k + 1$, `formalLinearizerTrunc eig f k j` agrees at $d$ with
`formalLinearizer eig f j`. -/
theorem coeff_formalLinearizerTrunc_eq_formalLinearizer_of_le (eig : ι → R)
    (f : ι → MvPowerSeries ι R) (k : ℕ) (j : ι) (d : ι →₀ ℕ) (hd : d.degree ≤ k + 1) :
    MvPowerSeries.coeff d (formalLinearizerTrunc eig f k j) =
      MvPowerSeries.coeff d (formalLinearizer eig f j) := by
  induction k with
  | zero =>
    rw [formalLinearizerTrunc_zero, coeff_formalLinearizer_of_lt_two eig f j (by omega)]
  | succ k ih =>
    by_cases heq : d.degree = k + 2
    · have hnotlt : ¬ d.degree < 2 := by omega
      have hsub : d.degree - 1 = k + 1 := by omega
      rw [coeff_formalLinearizer_eq_ite, ite_eq_right hnotlt, hsub]
    · rw [coeff_formalLinearizerTrunc_succ, ite_eq_right heq]
      exact ih (by omega)

/-- Every recursive approximant `formalLinearizerTrunc eig f k` is tangent to the identity. -/
instance instIsTangentToIdentityFormalLinearizerTrunc (eig : ι → R)
    (f : ι → MvPowerSeries ι R) (k : ℕ) :
    IsTangentToIdentity (formalLinearizerTrunc eig f k) where
  coeff_eq_of_degree_lt_two j d hd := by
    rw [coeff_formalLinearizerTrunc_eq_formalLinearizer_of_le eig f k j d (by omega),
      coeff_formalLinearizer_of_lt_two eig f j hd]

/-- Explicit recursive formula for degree-$\ge 2$ coefficients of `formalLinearizer eig f`: when
$u \in R^\times$ represents $\Delta_{d, j}(\lambda)$ and $f$ has diagonal linear part $\lambda$,
the coefficient of $X^d$ in $h_j$ equals $u^{-1}$ times the coefficient of $X^d$ in
$(f_j - \lambda_j X_j) \circ h$. -/
theorem coeff_formalLinearizer_of_two_le (eig : ι → R) (f : ι → MvPowerSeries ι R)
    [IsTangentToDiagonal eig f] (j : ι) {d : ι →₀ ℕ} (hd : 2 ≤ d.degree) (u : Rˣ)
    (hu_eq : (u : R) = resonanceDenom eig (fun i ↦ d i) j) :
    MvPowerSeries.coeff d (formalLinearizer eig f j) =
      formalLinearizerStep u
        (MvPowerSeries.coeff d
          (MvPowerSeries.subst (formalLinearizer eig f) (nonlinearPart eig f j))) := by
  have hu : IsUnit (resonanceDenom eig (fun i ↦ d i) j) := ⟨u, hu_eq⟩
  have hnotlt : ¬ d.degree < 2 := not_lt.mpr hd
  have hsub1 : d.degree - 1 = (d.degree - 2) + 1 := by omega
  have hsub2 : d.degree = (d.degree - 2) + 2 := by omega
  have hunit_eq : hu.unit = u := Units.ext ((IsUnit.unit_spec hu).trans hu_eq.symm)
  have hcausal : MvPowerSeries.coeff d
      (MvPowerSeries.subst (formalLinearizerTrunc eig f (d.degree - 2))
        (nonlinearPart eig f j)) =
      MvPowerSeries.coeff d
        (MvPowerSeries.subst (formalLinearizer eig f) (nonlinearPart eig f j)) :=
    coeff_subst_eq_of_coeff_eq_of_lt (k := d.degree) (by omega)
      (fun _ he ↦ IsTangentToDiagonal.coeff_nonlinearPart_eq_zero eig f j he)
      IsTangentToIdentity.constantCoeff_eq_zero
      IsTangentToIdentity.constantCoeff_eq_zero
      (fun i d' hd' ↦ coeff_formalLinearizerTrunc_eq_formalLinearizer_of_le eig f
        (d.degree - 2) i d' (by omega))
      le_rfl
  rw [coeff_formalLinearizer_eq_ite, ite_eq_right hnotlt, hsub1,
    coeff_formalLinearizerTrunc_succ, ite_eq_left hsub2, dite_eq_left hu, hunit_eq, hcausal]

/-- Self-consistent degree-$\ge 2$ conjugacy equation satisfied by `formalLinearizer eig f`. -/
theorem coeff_formalLinearizer_conjugacy (eig : ι → R) (f : ι → MvPowerSeries ι R)
    [HasUnitResonanceDenoms eig] [IsTangentToDiagonal eig f] (j : ι)
    {d : ι →₀ ℕ} (hd : 2 ≤ d.degree) :
    multiIndexMonomial eig (fun i ↦ d i) * MvPowerSeries.coeff d (formalLinearizer eig f j) =
      eig j * MvPowerSeries.coeff d (formalLinearizer eig f j) +
        MvPowerSeries.coeff d
          (MvPowerSeries.subst (formalLinearizer eig f) (nonlinearPart eig f j)) := by
  have hdeg : 2 ≤ multiIndexDegree (fun i ↦ d i) := by
    rwa [multiIndexDegree_finsupp_eq_degree]
  have hu : IsUnit (resonanceDenom eig (fun i ↦ d i) j) :=
    HasUnitResonanceDenoms.isUnit_resonanceDenom _ hdeg j
  rw [coeff_formalLinearizer_of_two_le eig f j hd hu.unit (IsUnit.unit_spec hu)]
  exact formalLinearizerStep_spec eig (fun i ↦ d i) j hu.unit (IsUnit.unit_spec hu) _

/-- Poincaré–Dulac–Siegel formal linearization existence: over any commutative ring $R$ and finite
index type $\iota$, if $\lambda : \iota \to R$ has unit resonance denominators in degrees
$|m| \ge 2$ and $f : \iota \to R[[X_i : i \in \iota]]$ fixes the origin with diagonal linear part
$\lambda$, then `formalLinearizer eig f` is a normalized formal linearizer solving
$h_j(\lambda X) = f_j(h(X))$ in `MvPowerSeries ι R`. -/
theorem isFormalLinearizer_formalLinearizer (eig : ι → R) (f : ι → MvPowerSeries ι R)
    [HasUnitResonanceDenoms eig] [IsTangentToDiagonal eig f] :
    IsFormalLinearizer eig f (formalLinearizer eig f) where
  coeff_eq_of_degree_lt_two j _ hd := coeff_formalLinearizer_of_lt_two eig f j hd
  rescale_eq_subst j := by
    ext d
    rw [MvPowerSeries.coeff_rescale, ← multiIndexMonomial_finsupp,
      subst_eq_smul_add_subst_nonlinearPart
        (IsTangentToIdentity.hasSubst (h := formalLinearizer eig f)) eig f j,
      map_add, map_smul, smul_eq_mul]
    by_cases hd : d.degree < 2
    · rw [coeff_subst_eq_zero_of_lt_two
        (fun _ he ↦ IsTangentToDiagonal.coeff_nonlinearPart_eq_zero eig f j he)
        IsTangentToIdentity.constantCoeff_eq_zero hd,
        add_zero, coeff_formalLinearizer_of_lt_two eig f j hd]
      classical
      rw [MvPowerSeries.coeff_X]
      split_ifs with hsingle
      · subst hsingle
        rw [multiIndexMonomial_finsupp_single, pow_one, mul_one]
      · rw [mul_zero, mul_zero]
    · exact coeff_formalLinearizer_conjugacy eig f j (not_lt.mp hd)

/-- Automatic synthesis of `IsFormalLinearizer` for `formalLinearizer eig f`. -/
instance instIsFormalLinearizerFormalLinearizer (eig : ι → R) (f : ι → MvPowerSeries ι R)
    [HasUnitResonanceDenoms eig] [IsTangentToDiagonal eig f] :
    IsFormalLinearizer eig f (formalLinearizer eig f) :=
  isFormalLinearizer_formalLinearizer eig f

/-- Poincaré–Dulac–Siegel formal linearization uniqueness: over any commutative ring $R$ and
finite index type $\iota$, if $\lambda : \iota \to R$ has unit resonance denominators in degrees
$|m| \ge 2$ and $f$ fixes the origin with diagonal linear part $\lambda$, then any normalized
formal linearizer $h$ solving $h_j(\lambda X) = f_j(h(X))$ equals `formalLinearizer eig f`. -/
theorem eq_formalLinearizer_of_isFormalLinearizer (eig : ι → R)
    (f h : ι → MvPowerSeries ι R) [HasUnitResonanceDenoms eig]
    [IsTangentToDiagonal eig f] [IsFormalLinearizer eig f h] :
    h = formalLinearizer eig f := by
  have : IsTangentToIdentity h := IsFormalLinearizer.isTangentToIdentity eig f h
  have hdeg : ∀ (k : ℕ) (j : ι) (d : ι →₀ ℕ), d.degree = k →
      MvPowerSeries.coeff d (h j) = MvPowerSeries.coeff d (formalLinearizer eig f j) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j d hk
      by_cases hlt : d.degree < 2
      · rw [IsTangentToIdentity.coeff_eq_of_degree_lt_two j d hlt,
          coeff_formalLinearizer_of_lt_two eig f j hlt]
      · have hd2 : 2 ≤ d.degree := not_lt.mp hlt
        have hm2 : 2 ≤ multiIndexDegree (fun i ↦ d i) := by
          rwa [multiIndexDegree_finsupp_eq_degree]
        have hu : IsUnit (resonanceDenom eig (fun i ↦ d i) j) :=
          HasUnitResonanceDenoms.isUnit_resonanceDenom _ hm2 j
        have hcausal : MvPowerSeries.coeff d (MvPowerSeries.subst h (nonlinearPart eig f j)) =
            MvPowerSeries.coeff d
              (MvPowerSeries.subst (formalLinearizer eig f) (nonlinearPart eig f j)) :=
          coeff_subst_eq_of_coeff_eq_of_lt (k := d.degree) (by omega)
            (fun _ he ↦ IsTangentToDiagonal.coeff_nonlinearPart_eq_zero eig f j he)
            IsTangentToIdentity.constantCoeff_eq_zero
            IsTangentToIdentity.constantCoeff_eq_zero
            (fun i d' hd' ↦ ih d'.degree (hk ▸ hd') i d' rfl)
            le_rfl
        have hconj := IsFormalLinearizer.coeff_conjugacy eig f h j d
        rw [hcausal] at hconj
        rw [coeff_formalLinearizer_of_two_le eig f j hd2 hu.unit (IsUnit.unit_spec hu)]
        exact formalLinearizerStep_unique eig (fun i ↦ d i) j hu.unit (IsUnit.unit_spec hu)
          _ _ hconj
  ext j d
  exact hdeg d.degree j d rfl

/-- Existence and uniqueness of the normalized formal power series conjugacy
$h_j(\lambda X) = f_j(h(X))$ in `MvPowerSeries ι R`. -/
theorem existsUnique_isFormalLinearizer (eig : ι → R) (f : ι → MvPowerSeries ι R)
    [HasUnitResonanceDenoms eig] [IsTangentToDiagonal eig f] :
    ∃! h : ι → MvPowerSeries ι R, IsFormalLinearizer eig f h :=
  ⟨formalLinearizer eig f, isFormalLinearizer_formalLinearizer eig f,
    fun h hh ↦ @eq_formalLinearizer_of_isFormalLinearizer ι R _ _ eig f h _ _ hh⟩

end PoincareDulacSiegel

section FieldSpecializations

variable {ι K : Type*} [Fintype ι] [Field K]

/-- Over a field $K$, whenever $\lambda : \iota \to K$ is non-resonant and $f$ fixes the origin
with diagonal linear part $\lambda$, `formalLinearizer eig f` is a normalized formal linearizer of
$f$. -/
theorem IsNonResonant.isFormalLinearizer_formalLinearizer {eig : ι → K}
    (heig : IsNonResonant eig) (f : ι → MvPowerSeries ι K) [IsTangentToDiagonal eig f] :
    IsFormalLinearizer eig f (formalLinearizer eig f) := by
  have : HasUnitResonanceDenoms eig := heig.hasUnitResonanceDenoms
  exact Dynamics.isFormalLinearizer_formalLinearizer eig f

/-- Over a field $K$, whenever $\lambda : \iota \to K$ is non-resonant and $f$ fixes the origin
with diagonal linear part $\lambda$, any normalized formal linearizer $h$ of $f$ equals
`formalLinearizer eig f`. -/
theorem IsNonResonant.eq_formalLinearizer_of_isFormalLinearizer {eig : ι → K}
    (heig : IsNonResonant eig) (f h : ι → MvPowerSeries ι K)
    [IsTangentToDiagonal eig f] [IsFormalLinearizer eig f h] :
    h = formalLinearizer eig f := by
  have : HasUnitResonanceDenoms eig := heig.hasUnitResonanceDenoms
  exact Dynamics.eq_formalLinearizer_of_isFormalLinearizer eig f h

/-- Over a field $K$, for non-resonant $\lambda : \iota \to K$ and $\deg(d) \ge 2$, the degree-$d$
coefficient of `formalLinearizer eig f j` equals $\Delta_{d, j}(\lambda)^{-1}$ times the degree-$d$
coefficient of $(f_j - \lambda_j X_j) \circ h$. -/
theorem IsNonResonant.coeff_formalLinearizer_of_two_le {eig : ι → K}
    (heig : IsNonResonant eig) (f : ι → MvPowerSeries ι K) [IsTangentToDiagonal eig f]
    (j : ι) {d : ι →₀ ℕ} (hd : 2 ≤ d.degree) :
    MvPowerSeries.coeff d (formalLinearizer eig f j) =
      (resonanceDenom eig (fun i ↦ d i) j)⁻¹ *
        MvPowerSeries.coeff d
          (MvPowerSeries.subst (formalLinearizer eig f) (nonlinearPart eig f j)) := by
  have hm2 : 2 ≤ multiIndexDegree (fun i ↦ d i) := by
    rwa [multiIndexDegree_finsupp_eq_degree]
  have hne : resonanceDenom eig (fun i ↦ d i) j ≠ 0 := isNonResonant_iff.mp heig _ hm2 j
  rw [Dynamics.coeff_formalLinearizer_of_two_le eig f j hd (Units.mk0 _ hne) rfl,
    formalLinearizerStep_apply, Units.val_inv_eq_inv_val, Units.val_mk0]

/-- Explicit degree-$2$ coefficient formula for the canonical formal linearizer of the quadratic
perturbation $f_j(X) = \lambda_j X_j + X_j^2$ over a field $K$: for non-resonant
$\lambda : \iota \to K$ and every coordinate $j \in \iota$, the coefficient of $X_j^2$ in $h_j$
equals $(\lambda_j^2 - \lambda_j)^{-1}$. -/
theorem IsNonResonant.coeff_single_two_formalLinearizer_quadraticSeries {eig : ι → K}
    (heig : IsNonResonant eig) (j : ι) :
    MvPowerSeries.coeff (Finsupp.single j 2)
        (formalLinearizer eig (quadraticSeries eig) j) =
      (eig j ^ 2 - eig j)⁻¹ := by
  have hd2 : (Finsupp.single j 2).degree = 2 := Finsupp.degree_single j 2
  rw [heig.coeff_formalLinearizer_of_two_le (quadraticSeries eig) j (by omega)]
  have hobs : MvPowerSeries.coeff (Finsupp.single j 2)
      (MvPowerSeries.subst (formalLinearizer eig (quadraticSeries eig))
        (nonlinearPart eig (quadraticSeries eig) j)) = 1 := by
    rw [coeff_subst_eq_of_coeff_eq_of_lt (k := 2) (by decide)
        (fun _ he ↦ IsTangentToDiagonal.coeff_nonlinearPart_eq_zero eig (quadraticSeries eig) j he)
        IsTangentToIdentity.constantCoeff_eq_zero
        (fun _ ↦ MvPowerSeries.constantCoeff_X _)
        (fun i _ hd' ↦ coeff_formalLinearizer_of_lt_two eig (quadraticSeries eig) i hd')
        (le_of_eq hd2),
      subst_nonlinearPart_quadraticSeries MvPowerSeries.HasSubst.X]
    classical
    rw [MvPowerSeries.coeff_X_pow, ite_eq_left rfl]
  rw [hobs, mul_one, resonanceDenom_def, multiIndexMonomial_finsupp_single]

end FieldSpecializations

section ConcreteWitnesses

open scoped Dynamics

/-- Explicit degree-$2$ coefficient of the canonical formal linearizer of the quadratic map
$f_j(X) = 2 X_j + X_j^2$ over $\mathbb{Q}^2$: $\mathrm{coeff}_{2 e_0}(h_0) = (2^2 - 2)^{-1} =
1 / 2$. -/
theorem coeff_single_two_formalLinearizer_quadraticSeries_two_rat :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 2)
      (formalLinearizer (fun _ : Fin 2 ↦ (2 : ℚ))
        (quadraticSeries (fun _ : Fin 2 ↦ (2 : ℚ))) 0) = 1 / 2 := by
  rw [isNonResonant_two_two_rat.coeff_single_two_formalLinearizer_quadraticSeries 0]
  norm_num

/-- For $\lambda = (2, 2) \in \mathbb{Q}^2$ and $f_j(X) = 2 X_j + X_j^2$, the canonical formal
linearizer $h$ is distinct from the coordinate identity map $X$. -/
theorem formalLinearizer_quadraticSeries_two_rat_ne_X :
    formalLinearizer (fun _ : Fin 2 ↦ (2 : ℚ))
      (quadraticSeries (fun _ : Fin 2 ↦ (2 : ℚ))) ≠ MvPowerSeries.X := by
  intro heq
  have hc := congrArg (fun h : Fin 2 → MvPowerSeries (Fin 2) ℚ ↦
    MvPowerSeries.coeff (Finsupp.single 0 2) (h 0)) heq
  rw [coeff_single_two_formalLinearizer_quadraticSeries_two_rat] at hc
  classical
  rw [MvPowerSeries.coeff_X, ite_eq_right] at hc
  · norm_num at hc
  · intro hsing
    have hdeg := congrArg Finsupp.degree hsing
    simp at hdeg

/-- Non-tautology witness for `IsTangentToDiagonal`: the constant series tuple $1$ on $\mathbb{Z}^2$
is not tangent to the diagonal map $(2, 2)$ because it fails to fix the origin. -/
theorem not_isTangentToDiagonal_const_one :
    ¬ IsTangentToDiagonal (fun _ : Fin 2 ↦ (2 : ℤ))
      (fun _ : Fin 2 ↦ (1 : MvPowerSeries (Fin 2) ℤ)) := by
  intro h
  have h0 := IsTangentToDiagonal.constantCoeff_eq_zero (fun _ : Fin 2 ↦ (2 : ℤ))
    (fun _ : Fin 2 ↦ (1 : MvPowerSeries (Fin 2) ℤ)) 0
  simp at h0

/-- Non-tautology witness for `IsTangentToIdentity`: the zero series tuple on $\mathbb{Z}^2$ is not
tangent to the identity because its linear part vanishes. -/
theorem not_isTangentToIdentity_zero :
    ¬ IsTangentToIdentity (0 : Fin 2 → MvPowerSeries (Fin 2) ℤ) := by
  intro h
  have h1 := h.coeff_eq_of_degree_lt_two 0 (Finsupp.single 0 1) (by simp)
  classical
  simp [MvPowerSeries.coeff_X] at h1

/-- Non-tautology witness for `IsFormalLinearizer`: the coordinate identity map $X$ is not a formal
linearizer of the nonlinear quadratic map $f_j(X) = 2 X_j + X_j^2$ over $\mathbb{Q}^2$. -/
theorem not_isFormalLinearizer_X_quadraticSeries_two_rat :
    ¬ IsFormalLinearizer (fun _ : Fin 2 ↦ (2 : ℚ))
      (quadraticSeries (fun _ : Fin 2 ↦ (2 : ℚ))) MvPowerSeries.X := by
  intro h
  have heq : (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) ℚ) =
      formalLinearizer (fun _ : Fin 2 ↦ (2 : ℚ))
        (quadraticSeries (fun _ : Fin 2 ↦ (2 : ℚ))) :=
    @eq_formalLinearizer_of_isFormalLinearizer (Fin 2) ℚ _ _ (fun _ ↦ 2)
      (quadraticSeries (fun _ ↦ 2)) MvPowerSeries.X _ _ h
  exact formalLinearizer_quadraticSeries_two_rat_ne_X heq.symm

end ConcreteWitnesses

end Dynamics
