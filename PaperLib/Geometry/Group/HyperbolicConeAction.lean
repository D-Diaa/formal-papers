module

public import PaperLib.Geometry.Group.HyperbolicBoundaryAction
public import PaperLib.Geometry.Group.HyperbolicInvariants
public import PaperLib.Geometry.Metric.HyperbolicIsometry
public import PaperLib.GroupTheory.MarkedGroup.GeneralMarking
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.GroupTheory.CSA
public import TauCeti.Topology.MetricSpace.Length

import PaperLib.Geometry.Group.AcylindricalBoundary
import PaperLib.Geometry.Group.AcylindricalTrichotomy
import PaperLib.Geometry.Group.CayleyAction
import PaperLib.Topology.GeodesicQuasiIsometry
import TauCeti.GroupTheory.FreeGroup.CSA
import TauCeti.GroupTheory.FreeGroup.Centralizer
import TauCeti.GroupTheory.FreeGroup.Commuting
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Hyperbolic Cone-Point Actions, Bootstraps, and Quotient Approximations

This module develops shared geometric group-theoretic carriers for isometric actions on metric
and $\delta$-hyperbolic length spaces equipped with separated cone-point systems:

## Main declarations

### Part I. Signed Angles, Cone-Point Systems, Classification, and Equivariant Pairs

1. `PaperLib.AddSubgroup.exists_unique_signedAngleRep`, `PaperLib.AddSubgroup.signedAngleRep`,
   `PaperLib.AddSubgroup.signedAngleRep_mem_Ioc`, `PaperLib.AddSubgroup.mk_signedAngleRep`,
   `PaperLib.AddSubgroup.signedAngleRep_mk_of_mem`, `PaperLib.AddSubgroup.signedAngleRep_zero`:
   canonical signed representative in $(-\Theta / 2, \Theta / 2]$ modulo $\Theta\mathbb{Z}$.
2. `PaperLib.MulAction.toIsometryEquiv`, `PaperLib.MulAction.ConePoints`,
   `PaperLib.MulAction.thickPart`: induced self-isometry equivalences, invariant $2\rho$-separated
   cone-point systems, and $\rho$-thick parts.
3. `PaperLib.MulAction.IsConical`, `PaperLib.MulAction.IsVisible`,
   `PaperLib.MulAction.IsConicallyElusive`, `PaperLib.MulAction.IsElusiveSubgroup`,
   `PaperLib.MulAction.IsEllipticSubgroup`: conical, visible, conically elusive, and elliptic
   classification (requiring $\gamma \neq 1$ for conical elements).
4. `PaperLib.MulAction.IsEquivariantPairHom`, `PaperLib.MulAction.IsEquivariantPairEpi`:
   equivariant pair morphisms and epimorphisms between group actions.

### Part II. Hyperbolic Action Classes, Bootstraps, Quotient Approximations, and Limit Groups

5. `PaperLib.MulAction.InPreferredClass`: hyperbolic cone-point action class
   $\mathfrak{H}_{\delta, C}$ parameterized by hyperbolicity constant $\delta > 0$ and cone-radius
   ratio $C$.
6. `PaperLib.MulAction.IsTauBootstrap`, `PaperLib.MulAction.IsBootstrapForExponent`:
   $\tau$-bootstraps and exponent-$n$ bootstraps for hyperbolic isometric actions of CSA groups.
7. `PaperLib.MulAction.ApproximationSequence`, `PaperLib.MulAction.IsApproximationOf`,
   `PaperLib.MulAction.IsMinimalApproximation`: direct-limit quotient approximation sequences along
   an arbitrary target homomorphism $\pi_0 : \Gamma \to Q$ and minimal relative approximations.
8. `PaperLib.MulAction.preferredClassMarkings`,
   `PaperLib.MulAction.LimitGroupsOverPreferredClass`,
   `PaperLib.MulAction.IsDivergentLimitGroup`: marked-group closure and divergent limit groups over
   $\mathfrak{H}_{\delta, C}$.

## References

- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer-Verlag,
  Berlin, 1999.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics 33, Amer. Math. Soc., Providence, RI, 2001.
- F. Dahmani, V. Guirardel, and D. Osin, *Hyperbolically embedded subgroups and rotating families in
  groups acting on hyperbolic spaces*, Mem. Amer. Math. Soc. 245 (2016), no. 1156.

## Axioms

All declarations and non-vacuity checks use only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open Filter Set Topology
open scoped ENNReal

namespace PaperLib

/-! ### 1. Signed Angle Representative Modulo $\Theta\mathbb{Z}$ -/

namespace AddSubgroup

/-- Every class $x \in \mathbb{R} / \Theta\mathbb{Z}$ ($\Theta > 0$) admits a unique
representative in $(-\Theta / 2, \Theta / 2]$. -/
public theorem exists_unique_signedAngleRep (Θ : ℝ) (hΘ : 0 < Θ)
    (x : ℝ ⧸ _root_.AddSubgroup.zmultiples Θ) :
    ∃! t : ℝ, t ∈ Ioc (-Θ / 2) (Θ / 2) ∧
      (QuotientAddGroup.mk t : ℝ ⧸ _root_.AddSubgroup.zmultiples Θ) = x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (_root_.AddSubgroup.zmultiples Θ) x
  let k : ℤ := ⌈r / Θ - 1 / 2⌉
  have hk1 : r / Θ - 1 / 2 ≤ (k : ℝ) := Int.le_ceil _
  have hk2 : (k : ℝ) < r / Θ - 1 / 2 + 1 := Int.ceil_lt_add_one _
  let t : ℝ := r - (k : ℝ) * Θ
  have ht_mem : t ∈ Ioc (-Θ / 2) (Θ / 2) := by
    have hm1 := mul_lt_mul_of_pos_right (by linarith : -1 / 2 < r / Θ - (k : ℝ)) hΘ
    have hm2 := mul_le_mul_of_nonneg_right (by linarith : r / Θ - (k : ℝ) ≤ 1 / 2) hΘ.le
    have heq : (r / Θ - (k : ℝ)) * Θ = t := by dsimp only [t]; field_simp [hΘ.ne']
    rw [heq] at hm1 hm2; exact ⟨by linarith, by linarith⟩
  have ht_mk :
      (QuotientAddGroup.mk t : ℝ ⧸ _root_.AddSubgroup.zmultiples Θ) = QuotientAddGroup.mk r := by
    rw [QuotientAddGroup.eq, neg_add_eq_sub, show r - t = (k : ℤ) • Θ by
      dsimp only [t]; rw [zsmul_eq_mul]; ring]
    exact _root_.AddSubgroup.zsmul_mem_zmultiples Θ k
  refine ⟨t, ⟨ht_mem, ht_mk⟩, fun t' ⟨ht'_mem, ht'_mk⟩ ↦ ?_⟩
  obtain ⟨m, hm⟩ := _root_.AddSubgroup.mem_zmultiples_iff.mp
    (QuotientAddGroup.eq.mp (ht_mk.trans ht'_mk.symm))
  rw [zsmul_eq_mul] at hm
  have hlt : |(m : ℝ)| * Θ < 1 * Θ := by
    calc |(m : ℝ)| * Θ = |(m : ℝ)| * |Θ| := by rw [abs_of_pos hΘ]
      _ = |(m : ℝ) * Θ| := (abs_mul _ _).symm
      _ = |-t + t'| := by rw [hm]
      _ < 1 * Θ := by
        rw [one_mul, abs_lt]
        exact ⟨by linarith [ht_mem.2, ht'_mem.1], by linarith [ht_mem.1, ht'_mem.2]⟩
  have hm_int : |m| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hlt hΘ.le
  rw [Int.abs_lt_one_iff.mp hm_int, Int.cast_zero, zero_mul] at hm; linarith

/-- The unique representative in $(-\Theta / 2, \Theta / 2]$ of a class in
$\mathbb{R} / \Theta\mathbb{Z}$ for $\Theta > 0$. -/
public noncomputable def signedAngleRep (Θ : ℝ) (hΘ : 0 < Θ)
    (x : ℝ ⧸ _root_.AddSubgroup.zmultiples Θ) : ℝ :=
  Classical.choose (exists_unique_signedAngleRep Θ hΘ x).exists

/-- The representative `PaperLib.AddSubgroup.signedAngleRep Θ hΘ x` lies in
$(-\Theta / 2, \Theta / 2]$. -/
public theorem signedAngleRep_mem_Ioc (Θ : ℝ) (hΘ : 0 < Θ)
    (x : ℝ ⧸ _root_.AddSubgroup.zmultiples Θ) :
    signedAngleRep Θ hΘ x ∈ Ioc (-Θ / 2) (Θ / 2) :=
  (Classical.choose_spec (exists_unique_signedAngleRep Θ hΘ x).exists).1

/-- Projecting `PaperLib.AddSubgroup.signedAngleRep Θ hΘ x` back to
$\mathbb{R} / \Theta\mathbb{Z}$ recovers $x$. -/
@[simp]
public theorem mk_signedAngleRep (Θ : ℝ) (hΘ : 0 < Θ)
    (x : ℝ ⧸ _root_.AddSubgroup.zmultiples Θ) :
    (QuotientAddGroup.mk (signedAngleRep Θ hΘ x) :
      ℝ ⧸ _root_.AddSubgroup.zmultiples Θ) = x :=
  (Classical.choose_spec (exists_unique_signedAngleRep Θ hΘ x).exists).2

/-- Any $t \in (-\Theta / 2, \Theta / 2]$ is recovered by `PaperLib.AddSubgroup.signedAngleRep`
from its quotient class. -/
public theorem signedAngleRep_mk_of_mem (Θ : ℝ) (hΘ : 0 < Θ) {t : ℝ}
    (ht : t ∈ Ioc (-Θ / 2) (Θ / 2)) :
    signedAngleRep Θ hΘ (QuotientAddGroup.mk t) = t :=
  (exists_unique_signedAngleRep Θ hΘ _).unique
    (Classical.choose_spec (exists_unique_signedAngleRep Θ hΘ _).exists) ⟨ht, rfl⟩

/-- `PaperLib.AddSubgroup.signedAngleRep` of `0` is `0`. -/
@[simp]
public theorem signedAngleRep_zero (Θ : ℝ) (hΘ : 0 < Θ) :
    signedAngleRep Θ hΘ 0 = 0 :=
  signedAngleRep_mk_of_mem Θ hΘ ⟨by linarith, by linarith⟩

end AddSubgroup

/-! ### 2. Isometric Action Equivs, Cone-Point Systems, and Thick Parts -/

namespace MulAction

section IsometryEquiv

variable {Γ : Type*} (X : Type*) [Group Γ] [PseudoMetricSpace X] [_root_.MulAction Γ X]
  [IsIsometricSMul Γ X]

/-- The self-isometry equivalence of $X$ induced by the action of $\gamma \in \Gamma$. -/
@[expose]
public def toIsometryEquiv (γ : Γ) : X ≃ᵢ X where
  toFun x := γ • x
  invFun x := γ⁻¹ • x
  left_inv x := inv_smul_smul γ x
  right_inv x := smul_inv_smul γ x
  isometry_toFun := isometry_smul X γ

/-- Evaluation of `PaperLib.MulAction.toIsometryEquiv` applied to $x \in X$. -/
@[simp]
public theorem toIsometryEquiv_apply (γ : Γ) (x : X) :
    toIsometryEquiv X γ x = γ • x := rfl

/-- Evaluation of the inverse of `PaperLib.MulAction.toIsometryEquiv`. -/
@[simp]
public theorem toIsometryEquiv_symm_apply (γ : Γ) (x : X) :
    (toIsometryEquiv X γ).symm x = γ⁻¹ • x := rfl

/-- `PaperLib.MulAction.toIsometryEquiv` preserves `1`. -/
@[simp]
public theorem toIsometryEquiv_one : toIsometryEquiv X (1 : Γ) = 1 := by ext x; simp

/-- `PaperLib.MulAction.toIsometryEquiv` preserves multiplication. -/
@[simp]
public theorem toIsometryEquiv_mul (γ₁ γ₂ : Γ) :
    toIsometryEquiv X (γ₁ * γ₂) = toIsometryEquiv X γ₁ * toIsometryEquiv X γ₂ := by
  ext x; simp [mul_smul]

/-- `PaperLib.MulAction.toIsometryEquiv` preserves inversion. -/
@[simp]
public theorem toIsometryEquiv_inv (γ : Γ) :
    toIsometryEquiv X γ⁻¹ = (toIsometryEquiv X γ)⁻¹ := by ext x; rfl

end IsometryEquiv

section ConePoints

/-- A $\Gamma$-invariant $2\rho$-separated cone-point system $\mathcal{C} \subseteq X$ with
separation radius $\rho \ge 0$. -/
public structure ConePoints (Γ X : Type*) [Group Γ] [PseudoMetricSpace X]
    [_root_.MulAction Γ X] where
  /-- The set of cone points $\mathcal{C} \subseteq X$. -/
  points : Set X
  /-- The thin-part separation radius $\rho \ge 0$. -/
  radius : ℝ
  /-- Nonnegativity of the thin-part radius $\rho$. -/
  radius_nonneg : 0 ≤ radius
  /-- $\Gamma$-invariance of $\mathcal{C}$. -/
  smul_mem : ∀ (γ : Γ) {c : X}, c ∈ points → γ • c ∈ points
  /-- $2\rho$-separation of distinct cone points. -/
  separated : ∀ c ∈ points, ∀ c' ∈ points, c ≠ c' → 2 * radius ≤ dist c c'

section ThickPart

variable (X : Type*) [PseudoMetricSpace X]

/-- The $\rho$-thick part $X^+ = X \setminus \bigcup_{c \in \mathcal{C}} B(c, \rho)$ associated
to a cone-point set $\mathcal{C} \subseteq X$ and radius $\rho$. -/
public def thickPart (𝒞 : Set X) (ρ : ℝ) : Set X :=
  (⋃ c ∈ 𝒞, Metric.ball c ρ)ᶜ

/-- Membership characterization for `PaperLib.MulAction.thickPart`. -/
public theorem mem_thickPart_iff {𝒞 : Set X} {ρ : ℝ} {x : X} :
    x ∈ thickPart X 𝒞 ρ ↔ ∀ c ∈ 𝒞, ρ ≤ dist x c := by
  simp only [thickPart, Set.mem_compl_iff, Set.mem_iUnion, Metric.mem_ball, not_exists, not_lt]

/-- `PaperLib.MulAction.thickPart` is antitone in the separation radius $\rho$. -/
public theorem thickPart_antitone (𝒞 : Set X) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    thickPart X 𝒞 ρ₂ ⊆ thickPart X 𝒞 ρ₁ := fun _ hx ↦
  (mem_thickPart_iff X).mpr fun c hc ↦ hρ.trans ((mem_thickPart_iff X).mp hx c hc)

end ThickPart

/-- Under an isometric action, the thick part associated to an invariant cone-point system is
$\Gamma$-invariant. -/
public theorem ConePoints.smul_mem_thickPart {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]
    [_root_.MulAction Γ X] [IsIsometricSMul Γ X] (𝒞 : ConePoints Γ X) (γ : Γ) {x : X}
    (hx : x ∈ thickPart X 𝒞.points 𝒞.radius) :
    γ • x ∈ thickPart X 𝒞.points 𝒞.radius := by
  rw [mem_thickPart_iff] at hx ⊢; intro c hc
  have hle := hx (γ⁻¹ • c) (𝒞.smul_mem γ⁻¹ hc)
  rwa [← dist_smul γ x (γ⁻¹ • c), smul_inv_smul] at hle

/-! ### 3. Conical, Visible, Elusive, and Elliptic Classification -/

section Classification

variable {Γ : Type*} [Group Γ]

/-- A nontrivial element $\gamma \in \Gamma \setminus \{1\}$ is *conical* (with respect to
$\mathcal{C}$) if it fixes a unique cone point $c \in \mathcal{C}$. -/
public def IsConical (X : Type*) [_root_.MulAction Γ X] (𝒞 : Set X) (γ : Γ) : Prop :=
  γ ≠ 1 ∧ ∃! c : X, c ∈ 𝒞 ∧ γ • c = c

/-- Characterization of `PaperLib.MulAction.IsConical`. -/
public theorem isConical_iff {X : Type*} [_root_.MulAction Γ X] {𝒞 : Set X} {γ : Γ} :
    IsConical X 𝒞 γ ↔ γ ≠ 1 ∧ ∃! c : X, c ∈ 𝒞 ∧ γ • c = c := Iff.rfl

/-- Every conical element is nontrivial. -/
public theorem IsConical.ne_one {X : Type*} [_root_.MulAction Γ X] {𝒞 : Set X} {γ : Γ}
    (hγ : IsConical X 𝒞 γ) : γ ≠ 1 := hγ.1

/-- The identity element $1 \in \Gamma$ is never conical, regardless of $\mathcal{C}$. -/
public theorem not_isConical_one (X : Type*) [_root_.MulAction Γ X] (𝒞 : Set X) :
    ¬ IsConical X 𝒞 (1 : Γ) := fun h ↦ h.1 rfl

/-- An element $\gamma \in \Gamma$ is *visible* if it is either loxodromic or conical. -/
public def IsVisible (X : Type*) [PseudoMetricSpace X] [_root_.MulAction Γ X]
    (𝒞 : Set X) (γ : Γ) : Prop :=
  _root_.MulAction.IsLoxodromic X γ ∨ IsConical X 𝒞 γ

/-- Characterization of `PaperLib.MulAction.IsVisible`. -/
public theorem isVisible_iff {X : Type*} [PseudoMetricSpace X] [_root_.MulAction Γ X]
    {𝒞 : Set X} {γ : Γ} :
    IsVisible X 𝒞 γ ↔ _root_.MulAction.IsLoxodromic X γ ∨ IsConical X 𝒞 γ := Iff.rfl

/-- Every visible element is nontrivial. -/
public theorem IsVisible.ne_one {X : Type*} [PseudoMetricSpace X] [_root_.MulAction Γ X]
    {𝒞 : Set X} {γ : Γ} (hγ : IsVisible X 𝒞 γ) : γ ≠ 1 := by
  rintro rfl; rcases hγ with hlox | hcon
  · exact _root_.MulAction.not_isLoxodromic_one hlox
  · exact not_isConical_one X 𝒞 hcon

/-- The identity element $1 \in \Gamma$ is never visible, regardless of $\mathcal{C}$. -/
public theorem not_isVisible_one (X : Type*) [PseudoMetricSpace X] [_root_.MulAction Γ X]
    (𝒞 : Set X) : ¬ IsVisible X 𝒞 (1 : Γ) := fun h ↦ h.ne_one rfl

/-- An element $\gamma \in \Gamma$ is *conically elusive* if it is not visible. -/
public def IsConicallyElusive (X : Type*) [PseudoMetricSpace X] [_root_.MulAction Γ X]
    (𝒞 : Set X) (γ : Γ) : Prop := ¬ IsVisible X 𝒞 γ

/-- Characterization of `PaperLib.MulAction.IsConicallyElusive`. -/
public theorem isConicallyElusive_iff {X : Type*} [PseudoMetricSpace X] [_root_.MulAction Γ X]
    {𝒞 : Set X} {γ : Γ} :
    IsConicallyElusive X 𝒞 γ ↔ ¬ _root_.MulAction.IsLoxodromic X γ ∧ ¬ IsConical X 𝒞 γ := by
  simp only [IsConicallyElusive, isVisible_iff, not_or]

/-- The identity element $1 \in \Gamma$ is always conically elusive, regardless of $\mathcal{C}$. -/
public theorem isConicallyElusive_one (X : Type*) [PseudoMetricSpace X] [_root_.MulAction Γ X]
    (𝒞 : Set X) : IsConicallyElusive X 𝒞 (1 : Γ) := not_isVisible_one X 𝒞

/-- A subgroup $H \le \Gamma$ is *elusive* if all of its elements are conically elusive. -/
public def IsElusiveSubgroup (X : Type*) [PseudoMetricSpace X] [_root_.MulAction Γ X]
    (𝒞 : Set X) (H : Subgroup Γ) : Prop := ∀ γ ∈ H, IsConicallyElusive X 𝒞 γ

/-- Characterization of `PaperLib.MulAction.IsElusiveSubgroup`. -/
public theorem isElusiveSubgroup_iff {X : Type*} [PseudoMetricSpace X] [_root_.MulAction Γ X]
    {𝒞 : Set X} {H : Subgroup Γ} :
    IsElusiveSubgroup X 𝒞 H ↔ ∀ γ ∈ H, IsConicallyElusive X 𝒞 γ := Iff.rfl

/-- A subgroup $H \le \Gamma$ is elusive if and only if every nontrivial element of $H$ is
conically elusive. -/
public theorem isElusiveSubgroup_iff_forall_ne_one {X : Type*} [PseudoMetricSpace X]
    [_root_.MulAction Γ X] {𝒞 : Set X} {H : Subgroup Γ} :
    IsElusiveSubgroup X 𝒞 H ↔ ∀ γ ∈ H, γ ≠ 1 → IsConicallyElusive X 𝒞 γ := by
  refine ⟨fun h γ hγ _ ↦ h γ hγ, fun h γ hγ ↦ ?_⟩
  by_cases h1 : γ = 1; · subst h1; exact isConicallyElusive_one X 𝒞
  · exact h γ hγ h1

/-- The trivial subgroup is always elusive. -/
public theorem isElusiveSubgroup_bot (X : Type*) [PseudoMetricSpace X] [_root_.MulAction Γ X]
    (𝒞 : Set X) : IsElusiveSubgroup X 𝒞 (⊥ : Subgroup Γ) := fun γ hγ ↦ by
  rw [Subgroup.mem_bot] at hγ; subst hγ; exact isConicallyElusive_one X 𝒞

/-- Elusiveness is inherited by subgroups. -/
public theorem IsElusiveSubgroup.mono {X : Type*} [PseudoMetricSpace X] [_root_.MulAction Γ X]
    {𝒞 : Set X} {H K : Subgroup Γ} (hHK : H ≤ K) (hK : IsElusiveSubgroup X 𝒞 K) :
    IsElusiveSubgroup X 𝒞 H := fun γ hγ ↦ hK γ (hHK hγ)

/-- A subgroup $H \le \Gamma$ acts *elliptically* on $X$ if it has a bounded orbit in $X$. -/
public def IsEllipticSubgroup (X : Type*) [PseudoMetricSpace X] [_root_.MulAction Γ X]
    (H : Subgroup Γ) : Prop :=
  ∃ x : X, Bornology.IsBounded (Set.range fun h : H ↦ h • x)

/-- Characterization of `PaperLib.MulAction.IsEllipticSubgroup`. -/
public theorem isEllipticSubgroup_iff {X : Type*} [PseudoMetricSpace X] [_root_.MulAction Γ X]
    {H : Subgroup Γ} :
    IsEllipticSubgroup X H ↔ ∃ x : X, Bornology.IsBounded (Set.range fun h : H ↦ h • x) :=
  Iff.rfl

/-- On any nonempty space, the trivial subgroup acts elliptically. -/
public theorem isEllipticSubgroup_bot (X : Type*) [Nonempty X] [PseudoMetricSpace X]
    [_root_.MulAction Γ X] : IsEllipticSubgroup X (⊥ : Subgroup Γ) := by
  obtain ⟨x⟩ := ‹Nonempty X›; refine ⟨x, Metric.isBounded_iff.mpr ⟨0, fun y hy z hz ↦ ?_⟩⟩
  rcases hy with ⟨⟨g, hg⟩, rfl⟩; rcases hz with ⟨⟨h, hh⟩, rfl⟩
  rw [Subgroup.mem_bot] at hg hh; simp [hg, hh]

/-- Ellipticity is inherited by subgroups. -/
public theorem IsEllipticSubgroup.mono {X : Type*} [PseudoMetricSpace X] [_root_.MulAction Γ X]
    {H K : Subgroup Γ} (hHK : H ≤ K) (hK : IsEllipticSubgroup X K) :
    IsEllipticSubgroup X H := by
  obtain ⟨x, hx⟩ := hK; refine ⟨x, hx.subset ?_⟩
  rintro _ ⟨⟨h, hh⟩, rfl⟩; exact ⟨⟨h, hHK hh⟩, rfl⟩

end Classification

end ConePoints

/-! ### 4. Equivariant Pair Morphisms and Epimorphisms -/

section EquivariantPair

/-- A pair $(\pi, f)$ consisting of a group homomorphism $\pi : \Gamma_1 \to \Gamma_2$ and a map
$f : X_1 \to X_2$ is an *equivariant pair morphism* if $f(\gamma \cdot x) = \pi(\gamma) \cdot f(x)$
for all $\gamma \in \Gamma_1$ and $x \in X_1$. -/
public def IsEquivariantPairHom {Γ₁ Γ₂ X₁ X₂ : Type*} [Group Γ₁] [Group Γ₂]
    [_root_.MulAction Γ₁ X₁] [_root_.MulAction Γ₂ X₂] (π : Γ₁ →* Γ₂) (f : X₁ → X₂) : Prop :=
  ∀ (γ : Γ₁) (x : X₁), f (γ • x) = π γ • f x

/-- Characterization of `PaperLib.MulAction.IsEquivariantPairHom`. -/
public theorem isEquivariantPairHom_iff {Γ₁ Γ₂ X₁ X₂ : Type*} [Group Γ₁] [Group Γ₂]
    [_root_.MulAction Γ₁ X₁] [_root_.MulAction Γ₂ X₂] {π : Γ₁ →* Γ₂} {f : X₁ → X₂} :
    IsEquivariantPairHom π f ↔ ∀ (γ : Γ₁) (x : X₁), f (γ • x) = π γ • f x := Iff.rfl

/-- The identity pair is an equivariant pair morphism. -/
public theorem IsEquivariantPairHom.id (Γ X : Type*) [Group Γ] [_root_.MulAction Γ X] :
    IsEquivariantPairHom (MonoidHom.id Γ) (id : X → X) := fun _ _ ↦ rfl

/-- Composition of equivariant pair morphisms. -/
public theorem IsEquivariantPairHom.comp {Γ₁ Γ₂ Γ₃ X₁ X₂ X₃ : Type*} [Group Γ₁] [Group Γ₂]
    [Group Γ₃] [_root_.MulAction Γ₁ X₁] [_root_.MulAction Γ₂ X₂] [_root_.MulAction Γ₃ X₃]
    {π₂ : Γ₂ →* Γ₃} {f₂ : X₂ → X₃} {π₁ : Γ₁ →* Γ₂} {f₁ : X₁ → X₂}
    (h₂ : IsEquivariantPairHom π₂ f₂) (h₁ : IsEquivariantPairHom π₁ f₁) :
    IsEquivariantPairHom (π₂.comp π₁) (f₂ ∘ f₁) := fun γ x ↦ by
  simp [Function.comp_apply, h₁ γ x, h₂ (π₁ γ) (f₁ x)]

/-- An equivariant pair morphism $(\pi, f)$ is an *epimorphism* if $\pi$ is surjective. -/
public def IsEquivariantPairEpi {Γ₁ Γ₂ X₁ X₂ : Type*} [Group Γ₁] [Group Γ₂]
    [_root_.MulAction Γ₁ X₁] [_root_.MulAction Γ₂ X₂] (π : Γ₁ →* Γ₂) (f : X₁ → X₂) : Prop :=
  IsEquivariantPairHom π f ∧ Function.Surjective π

/-- Characterization of `PaperLib.MulAction.IsEquivariantPairEpi`. -/
public theorem isEquivariantPairEpi_iff {Γ₁ Γ₂ X₁ X₂ : Type*} [Group Γ₁] [Group Γ₂]
    [_root_.MulAction Γ₁ X₁] [_root_.MulAction Γ₂ X₂] {π : Γ₁ →* Γ₂} {f : X₁ → X₂} :
    IsEquivariantPairEpi π f ↔ IsEquivariantPairHom π f ∧ Function.Surjective π := Iff.rfl

/-- The identity pair is an equivariant pair epimorphism. -/
public theorem IsEquivariantPairEpi.id (Γ X : Type*) [Group Γ] [_root_.MulAction Γ X] :
    IsEquivariantPairEpi (MonoidHom.id Γ) (id : X → X) :=
  ⟨IsEquivariantPairHom.id Γ X, Function.surjective_id⟩

/-- Composition of equivariant pair epimorphisms. -/
public theorem IsEquivariantPairEpi.comp {Γ₁ Γ₂ Γ₃ X₁ X₂ X₃ : Type*} [Group Γ₁] [Group Γ₂]
    [Group Γ₃] [_root_.MulAction Γ₁ X₁] [_root_.MulAction Γ₂ X₂] [_root_.MulAction Γ₃ X₃]
    {π₂ : Γ₂ →* Γ₃} {f₂ : X₂ → X₃} {π₁ : Γ₁ →* Γ₂} {f₁ : X₁ → X₂}
    (h₂ : IsEquivariantPairEpi π₂ f₂) (h₁ : IsEquivariantPairEpi π₁ f₁) :
    IsEquivariantPairEpi (π₂.comp π₁) (f₂ ∘ f₁) := ⟨h₂.1.comp h₁.1, h₂.2.comp h₁.2⟩

end EquivariantPair

/-! ### 5. Parameterized Preferred Class of Hyperbolic Cone-Point Actions -/

section PreferredClass

/-- A triple $(\Gamma, X, \mathcal{C})$ belongs to the preferred class $\mathfrak{H}_{\delta, C}$
($\delta > 0$, cone-radius ratio $C \in \mathbb{R}$) if $X$ is a $\delta$-hyperbolic length
space, $\Gamma$ is a CSA group acting isometrically on $X$, $\mathcal{C}$ is a $\Gamma$-invariant
$2\rho$-separated cone-point system with $\rho \ge C \delta$, $\nu(\Gamma, X) = 1$,
$A(\Gamma, X) \le \delta$, elementary subgroups are elusive or cyclic, nontrivial elusive and
loxodromic elements are $\delta$-thin, nontrivial cone stabilizers are $(\rho + \delta)$-thin and
admit equivariant signed angle cocycles, and thin parts project radially to the thick part. -/
public structure InPreferredClass (δ coneRatio : ℝ) (Γ X : Type*) [Group Γ]
    [PseudoMetricSpace X] [_root_.MulAction Γ X] [IsIsometricSMul Γ X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X]
    (𝒞 : ConePoints Γ X) : Prop where
  /-- Positivity $\delta > 0$. -/
  delta_pos : 0 < δ
  /-- $X$ is $\delta$-hyperbolic. -/
  isGromovHyperbolicWith : Metric.IsGromovHyperbolicWith δ X
  /-- $\Gamma$ is a CSA group. -/
  isCSA : Group.IsCSA Γ
  /-- Lower bound on the separation radius $\rho \ge C \delta$. -/
  radius_ge : coneRatio * δ ≤ 𝒞.radius
  /-- The $\nu$-invariant satisfies $\nu(\Gamma, X) = 1$. -/
  nu_eq_one : _root_.MulAction.nuInvariant Γ X = 1
  /-- Global acylindricity bound $A(\Gamma, X) \le \delta$. -/
  globalAcylindricity_le : _root_.MulAction.globalAcylindricityParam Γ X ≤ ENNReal.ofReal δ
  /-- Every elementary subgroup of $\Gamma$ is either elusive or cyclic. -/
  elementary_elusive_or_cyclic : ∀ H : Subgroup Γ, _root_.MulAction.IsElementaryAction H X →
    IsElusiveSubgroup X 𝒞.points H ∨ IsCyclic H
  /-- Every nontrivial conically elusive element is elliptic and $\delta$-thin. -/
  elusive_elliptic_thin : ∀ γ : Γ, γ ≠ 1 → IsConicallyElusive X 𝒞.points γ →
    Metric.IsEllipticIsometry (toIsometryEquiv X γ) ∧
      ∃ x₀ : X, ∀ d : ℝ, 0 ≤ d →
        Metric.approxFixSingle (toIsometryEquiv X γ) d ⊆ Metric.ball x₀ (d / 2 + δ)
  /-- Every nontrivial element fixing $c \in \mathcal{C}$ is $(\rho + \delta)$-thin at $c$. -/
  conical_thin_at : ∀ c ∈ 𝒞.points, ∀ γ : Γ, γ ≠ 1 → γ • c = c →
    ∀ d : ℝ, 0 ≤ d →
      Metric.approxFixSingle (toIsometryEquiv X γ) d ⊆ Metric.ball c (d / 2 + (𝒞.radius + δ))
  /-- At every cone point $c \in \mathcal{C}$, there is a $\mathrm{Stab}(c)$-equivariant
  signed angle cocycle $\theta : \mathring{B}(c, \rho)^2 \to \mathbb{R} / \Theta\mathbb{Z}$
  ($\Theta \ge 2\pi$) satisfying the hyperbolic cosine approximation within $\delta$ and
  nontriviality. -/
  conical_angle_cocycle : ∀ c ∈ 𝒞.points,
    ∃ (Θ : ℝ) (hΘ : 2 * Real.pi ≤ Θ)
      (θ : Metric.puncturedBall c 𝒞.radius → Metric.puncturedBall c 𝒞.radius →
        ℝ ⧸ _root_.AddSubgroup.zmultiples Θ),
      let hΘpos : 0 < Θ := lt_of_lt_of_le (by positivity) hΘ
      (∀ γ ∈ _root_.MulAction.stabilizer Γ c, ∀ x y : Metric.puncturedBall c 𝒞.radius,
        ∀ (hx : γ • x.1 ∈ Metric.puncturedBall c 𝒞.radius)
          (hy : γ • y.1 ∈ Metric.puncturedBall c 𝒞.radius),
          θ ⟨γ • x.1, hx⟩ ⟨γ • y.1, hy⟩ = θ x y) ∧
      (∀ x y z : Metric.puncturedBall c 𝒞.radius, θ x z = θ x y + θ y z) ∧
      (∀ x y : Metric.puncturedBall c 𝒞.radius, ∃ ℓ : ℝ, 0 ≤ ℓ ∧ |dist x.1 y.1 - ℓ| ≤ δ ∧
        Real.cosh ℓ = Real.cosh (dist c x.1) * Real.cosh (dist c y.1) -
          Real.sinh (dist c x.1) * Real.sinh (dist c y.1) *
            Real.cos (min Real.pi |AddSubgroup.signedAngleRep Θ hΘpos (θ x y)|)) ∧
      (∀ γ ∈ _root_.MulAction.stabilizer Γ c, γ ≠ 1 → ∀ x : Metric.puncturedBall c 𝒞.radius,
        ∀ hx : γ • x.1 ∈ Metric.puncturedBall c 𝒞.radius, θ ⟨γ • x.1, hx⟩ x ≠ 0)
  /-- Every loxodromic element is $\delta$-thin. -/
  loxodromic_thin : ∀ γ : Γ, _root_.MulAction.IsLoxodromic X γ →
    ∀ d : ℝ, 0 ≤ d → ∀ x ∈ Metric.approxFixSingle (toIsometryEquiv X γ) d,
      ∃ pos neg : Metric.GromovBoundary x,
        Tendsto (fun n : ℕ ↦ Metric.GromovCompactification.inl x ((γ ^ n) • x)) atTop
          (𝓝 (Metric.GromovCompactification.inr x pos)) ∧
        Tendsto (fun n : ℕ ↦ Metric.GromovCompactification.inl x ((γ⁻¹ ^ n) • x)) atTop
          (𝓝 (Metric.GromovCompactification.inr x neg)) ∧
        Metric.boundaryGromovProduct x pos neg ≤
          ENNReal.ofReal ((d - Metric.translationLength (toIsometryEquiv X γ)) / 2 + δ)
  /-- Radial projection from each thin part $B(c, \rho)$ to the thick part $X^+$. -/
  radial_proj : ∀ c ∈ 𝒞.points, ∀ x ∈ Metric.ball c 𝒞.radius,
    ∃ y ∈ thickPart X 𝒞.points 𝒞.radius, dist x y = 𝒞.radius - dist x c

/-- Decreasing the cone-radius ratio $C$ preserves membership in $\mathfrak{H}_{\delta, C}$. -/
public theorem InPreferredClass.mono_coneRatio {δ C₁ C₂ : ℝ} {Γ X : Type*} [Group Γ]
    [PseudoMetricSpace X] [_root_.MulAction Γ X] [IsIsometricSMul Γ X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] {𝒞 : ConePoints Γ X}
    (hC : C₁ ≤ C₂) (h : InPreferredClass δ C₂ Γ X 𝒞) :
    InPreferredClass δ C₁ Γ X 𝒞 :=
  { h with radius_ge := le_trans (mul_le_mul_of_nonneg_right hC h.delta_pos.le) h.radius_ge }

end PreferredClass

/-! ### 6. $\tau$-Bootstraps and Exponent-$n$ Bootstraps -/

section Bootstrap

/-- A pair $(\Gamma, X)$ is a *$\tau$-bootstrap* ($\tau \in (0, 1)$) if $X$ is a
$\delta$-hyperbolic length space ($\delta > 0$) with a non-elementary isometric action of a CSA
group $\Gamma$ satisfying $\nu(\Gamma, X) = 1$, $A(\Gamma, X) \le \delta$,
$\mathrm{inj}(\Gamma, X) \ge \tau \delta$, every non-elliptic elementary subgroup is loxodromic
and cyclic, and every nontrivial element is either elliptic and $\delta$-thin or loxodromic and
$\delta$-thin. -/
public structure IsTauBootstrap (τ : ℝ) (Γ X : Type*) [Group Γ] [PseudoMetricSpace X]
    [_root_.MulAction Γ X] [IsIsometricSMul Γ X] [TauCeti.IsLengthSpace X]
    [Metric.IsGromovHyperbolic X] : Prop where
  /-- Parameter condition $\tau \in (0, 1)$. -/
  tau_mem : τ ∈ Set.Ioo (0 : ℝ) 1
  /-- $\Gamma$ acts non-elementarily on $X$. -/
  isNonElementary : _root_.MulAction.IsNonElementaryAction Γ X
  /-- $\Gamma$ is a CSA group. -/
  isCSA : Group.IsCSA Γ
  /-- Existence of hyperbolicity constant $\delta > 0$ witnessing all metric and thinness
  conditions on nontrivial elements. -/
  exists_delta : ∃ δ : ℝ, 0 < δ ∧
    Metric.IsGromovHyperbolicWith δ X ∧
    _root_.MulAction.nuInvariant Γ X = 1 ∧
    _root_.MulAction.globalAcylindricityParam Γ X ≤ ENNReal.ofReal δ ∧
    ENNReal.ofReal (τ * δ) ≤ _root_.MulAction.injectivityRadius Γ X ∧
    (∀ γ : Γ, γ ≠ 1 →
      (Metric.IsEllipticIsometry (toIsometryEquiv X γ) ∧
        ∃ x₀ : X, ∀ d : ℝ, 0 ≤ d →
          Metric.approxFixSingle (toIsometryEquiv X γ) d ⊆ Metric.ball x₀ (d / 2 + δ)) ∨
      (_root_.MulAction.IsLoxodromic X γ ∧
        ∀ d : ℝ, 0 ≤ d → ∀ x ∈ Metric.approxFixSingle (toIsometryEquiv X γ) d,
          ∃ pos neg : Metric.GromovBoundary x,
            Tendsto (fun n : ℕ ↦ Metric.GromovCompactification.inl x ((γ ^ n) • x)) atTop
              (𝓝 (Metric.GromovCompactification.inr x pos)) ∧
            Tendsto (fun n : ℕ ↦ Metric.GromovCompactification.inl x ((γ⁻¹ ^ n) • x)) atTop
              (𝓝 (Metric.GromovCompactification.inr x neg)) ∧
            Metric.boundaryGromovProduct x pos neg ≤
              ENNReal.ofReal ((d - Metric.translationLength (toIsometryEquiv X γ)) / 2 + δ)))
  /-- Every non-elliptic elementary subgroup is cyclic with all nontrivial elements loxodromic. -/
  elementary_dichotomy : ∀ H : Subgroup Γ, _root_.MulAction.IsElementaryAction H X →
    ¬ IsEllipticSubgroup X H → IsCyclic H ∧ ∀ h ∈ H, h ≠ 1 → _root_.MulAction.IsLoxodromic X h

/-- Decreasing $\tau \in (0, 1)$ preserves the $\tau$-bootstrap property. -/
public theorem IsTauBootstrap.mono_tau {τ₁ τ₂ : ℝ} {Γ X : Type*} [Group Γ]
    [PseudoMetricSpace X] [_root_.MulAction Γ X] [IsIsometricSMul Γ X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X]
    (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (h : IsTauBootstrap τ₂ Γ X) :
    IsTauBootstrap τ₁ Γ X :=
  { h with
    tau_mem := ⟨hτ₁, hτ₁₂.trans_lt h.tau_mem.2⟩
    exists_delta := let ⟨δ, hδ, hh, hn, ha, hi, ht⟩ := h.exists_delta
      ⟨δ, hδ, hh, hn, ha,
        le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hτ₁₂ hδ.le)) hi, ht⟩ }

/-- A *$\tau$-bootstrap for the exponent $n$*: a $\tau$-bootstrap $(\Gamma, X)$ in which every
elliptic element has finite order dividing $n$. -/
public structure IsBootstrapForExponent (τ : ℝ) (n : ℕ) (Γ X : Type*) [Group Γ]
    [PseudoMetricSpace X] [_root_.MulAction Γ X] [IsIsometricSMul Γ X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X] :
    Prop extends IsTauBootstrap τ Γ X where
  /-- Every elliptic element of $\Gamma$ has finite order dividing $n$. -/
  elliptic_order_dvd : ∀ γ : Γ, Metric.IsEllipticIsometry (toIsometryEquiv X γ) →
    IsOfFinOrder γ ∧ orderOf γ ∣ n

/-- A $\tau$-bootstrap for exponent $m$ is a $\tau$-bootstrap for any multiple $n$ of $m$. -/
public theorem IsBootstrapForExponent.of_dvd {τ : ℝ} {m n : ℕ} {Γ X : Type*} [Group Γ]
    [PseudoMetricSpace X] [_root_.MulAction Γ X] [IsIsometricSMul Γ X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X]
    (hmn : m ∣ n) (h : IsBootstrapForExponent τ m Γ X) :
    IsBootstrapForExponent τ n Γ X :=
  { h with elliptic_order_dvd := fun γ hγ ↦
      let ⟨hfin, hdvd⟩ := h.elliptic_order_dvd γ hγ; ⟨hfin, hdvd.trans hmn⟩ }

end Bootstrap

/-! ### 7. Quotient Approximation Sequences and Minimal Approximations -/

section Approximation

/-- A *quotient approximation sequence* for a group homomorphism $\pi_0 : \Gamma \to Q$ with
parameters $(\delta, C, \rho, \lambda, \kappa)$ consists of triples
$(\Gamma_j, X_j, \mathcal{C}_j) \in \mathfrak{H}_{\delta, C}$ of common cone radius $\rho$,
equivariant pair epimorphisms $(\pi_j, f_j) : (\Gamma_j, X_j) \twoheadrightarrow
(\Gamma_{j+1}, X_{j+1})$, and compatible surjective projections $\sigma_j : \Gamma_j
\twoheadrightarrow Q$ satisfying initial equivariant rescaling, direct-limit kernel annihilation,
$\lambda$-contraction, local injectivity on small displacements, and small-energy free-group
lifting. -/
public structure ApproximationSequence (δ coneRatio radius contraction liftScale : ℝ)
    (Γ X : Type*) [Group Γ] [PseudoMetricSpace X] [_root_.MulAction Γ X]
    {Q : Type*} [Group Q] (targetProj : Γ →* Q) where
  /-- The $j$-th approximating group $\Gamma_j$. -/
  group : ℕ → Type*
  /-- Group instances on $\Gamma_j$. -/
  [instGroup : ∀ j, Group (group j)]
  /-- The $j$-th approximating space $X_j$. -/
  space : ℕ → Type*
  /-- Pseudometric space instances on $X_j$. -/
  [instMetric : ∀ j, PseudoMetricSpace (space j)]
  /-- Actions of $\Gamma_j$ on $X_j$. -/
  [instAction : ∀ j, _root_.MulAction (group j) (space j)]
  /-- Isometric action instances. -/
  [instIsom : ∀ j, IsIsometricSMul (group j) (space j)]
  /-- Length space instances on $X_j$. -/
  [instLength : ∀ j, TauCeti.IsLengthSpace (space j)]
  /-- Gromov hyperbolicity instances on $X_j$. -/
  [instHyp : ∀ j, Metric.IsGromovHyperbolic (space j)]
  /-- Cone-point systems $\mathcal{C}_j \subseteq X_j$. -/
  conePoints : ∀ j, ConePoints (group j) (space j)
  /-- Transition group homomorphisms $\pi_j : \Gamma_j \to \Gamma_{j+1}$. -/
  stepHom : ∀ j, group j →* group (j + 1)
  /-- Transition spatial maps $f_j : X_j \to X_{j+1}$. -/
  stepMap : ∀ j, space j → space (j + 1)
  /-- Transition pairs $(\pi_j, f_j)$ are equivariant epimorphisms. -/
  step_epi : ∀ j, IsEquivariantPairEpi (stepHom j) (stepMap j)
  /-- Projections $\sigma_j : \Gamma_j \to Q$. -/
  proj : ∀ j, group j →* Q
  /-- Surjectivity of $\sigma_j$. -/
  proj_surjective : ∀ j, Function.Surjective (proj j)
  /-- Compatibility $\sigma_{j+1} \circ \pi_j = \sigma_j$. -/
  proj_comp_stepHom : ∀ j, (proj (j + 1)).comp (stepHom j) = proj j
  /-- Identification $\Gamma_0 \simeq^* \Gamma$. -/
  groupZeroEquiv : group 0 ≃* Γ
  /-- $X_0$ is an equivariant positive-factor rescaling of $X$ via $\Gamma_0 \simeq^* \Gamma$. -/
  init_rescaling : ∃ (ε : ℝ), 0 < ε ∧ ∃ (e : X ≃ space 0),
    (∀ (g : group 0) (x : X), e (groupZeroEquiv g • x) = g • e x) ∧
    (∀ x y : X, dist (e x) (e y) = ε * dist x y)
  /-- $\sigma_0$ agrees with the target homomorphism $\pi_0 : \Gamma \to Q$ via
  $\Gamma_0 \simeq^* \Gamma$. -/
  proj_zero_eq : proj 0 = targetProj.comp groupZeroEquiv.toMonoidHom
  /-- Direct-limit property: any $g \in \ker \sigma_j$ is annihilated by a finite composition of
  transition maps. -/
  direct_limit_ker : ∀ j : ℕ, ∀ g : group j, proj j g = 1 →
    ∃ k : ℕ, (Nat.rec (motive := fun m ↦ group j →* group (j + m)) (MonoidHom.id (group j))
      (fun m f ↦ (stepHom (j + m)).comp f) k) g = 1
  /-- Common cone radius $\rho$. -/
  coneRadius_eq : ∀ j, (conePoints j).radius = radius
  /-- Every triple $(\Gamma_j, X_j, \mathcal{C}_j)$ belongs to $\mathfrak{H}_{\delta, C}$. -/
  inPreferredClass : ∀ j, InPreferredClass δ coneRatio (group j) (space j) (conePoints j)
  /-- Positivity of the scale divisor $\kappa > 0$. -/
  liftScale_pos : 0 < liftScale
  /-- Nonnegativity of the contraction factor $\lambda \ge 0$. -/
  contraction_nonneg : 0 ≤ contraction
  /-- Strict contraction bound $\lambda < 1$. -/
  contraction_lt_one : contraction < 1
  /-- Lipschitz contraction bound on $f_j$. -/
  stepMap_lipschitz : ∀ j (x y : space j),
    dist (stepMap j x) (stepMap j y) ≤ contraction * dist x y
  /-- Local injectivity of $\pi_j$ on small-displacement elements. -/
  stepHom_injOn_small_disp : ∀ j (x : space j) {γ₁ γ₂ : group j},
    contraction * dist (γ₁ • x) x ≤ radius / liftScale →
    contraction * dist (γ₂ • x) x ≤ radius / liftScale →
    stepHom j γ₁ = stepHom j γ₂ → γ₁ = γ₂
  /-- Small-energy lifting from $\Gamma_{j+1}$ to $\Gamma_j$ for finitely generated free
  groups. -/
  small_energy_lift : ∀ (j : ℕ) (ι : Type) [Fintype ι]
    (ℓ : ℕ) (V : Set (FreeGroup ι)),
    (∀ w ∈ V, ∃ l : List (ι × Bool), w = FreeGroup.mk l ∧ l.length ≤ ℓ) →
    ∀ φ : FreeGroup ι →* group (j + 1),
      (¬ ∃ c ∈ (conePoints (j + 1)).points, ∀ w : FreeGroup ι, φ w • c = c) →
      _root_.MulAction.homEnergyLInf (space (j + 1)) φ
          (Finset.univ.map ⟨FreeGroup.of, FreeGroup.of_injective⟩) <
        radius / (liftScale * (ℓ : ℝ)) →
      ∃ φ_lift : FreeGroup ι →* group j,
        φ = (stepHom j).comp φ_lift ∧
        V ∩ (φ.ker : Set (FreeGroup ι)) = V ∩ (φ_lift.ker : Set (FreeGroup ι))

attribute [instance] ApproximationSequence.instGroup ApproximationSequence.instMetric
  ApproximationSequence.instAction ApproximationSequence.instIsom
  ApproximationSequence.instLength ApproximationSequence.instHyp

section ApproxOf

variable {δ coneRatio radius contraction liftScale : ℝ} {Γ X Q : Type*}
  [Group Γ] [PseudoMetricSpace X] [_root_.MulAction Γ X] [Group Q] {targetProj : Γ →* Q}
  (seq : ApproximationSequence δ coneRatio radius contraction liftScale Γ X targetProj)

/-- A homomorphism $\tilde{\varphi} : G \to \Gamma_j$ is an *approximation of
$\varphi : G \to Q$ relative to $V \subseteq G$* if $\sigma_j \circ \tilde{\varphi} = \varphi$
and $V \cap \ker \tilde{\varphi} = V \cap \ker \varphi$. -/
public def IsApproximationOf {G : Type*} [Group G] (V : Set G)
    (φ : G →* Q) (j : ℕ) (φ_tilde : G →* seq.group j) : Prop :=
  (seq.proj j).comp φ_tilde = φ ∧ V ∩ (φ_tilde.ker : Set G) = V ∩ (φ.ker : Set G)

/-- Characterization of `PaperLib.MulAction.IsApproximationOf`. -/
public theorem isApproximationOf_iff {G : Type*} [Group G] {V : Set G}
    {φ : G →* Q} {j : ℕ} {φ_tilde : G →* seq.group j} :
    IsApproximationOf seq V φ j φ_tilde ↔
      (seq.proj j).comp φ_tilde = φ ∧ V ∩ (φ_tilde.ker : Set G) = V ∩ (φ.ker : Set G) :=
  Iff.rfl

/-- Approximations relative to $V$ persist under composition with transition homomorphisms
$\pi_j : \Gamma_j \to \Gamma_{j+1}$. -/
public theorem IsApproximationOf.comp_stepHom {G : Type*} [Group G] {V : Set G}
    {φ : G →* Q} {j : ℕ} {φ_tilde : G →* seq.group j}
    (h : IsApproximationOf seq V φ j φ_tilde) :
    IsApproximationOf seq V φ (j + 1) ((seq.stepHom j).comp φ_tilde) := by
  refine ⟨by rw [← MonoidHom.comp_assoc, seq.proj_comp_stepHom, h.1], Set.Subset.antisymm ?_ ?_⟩
  · rintro g ⟨hgV, hgker⟩; refine ⟨hgV, ?_⟩; change φ g = 1
    rw [← h.1, ← seq.proj_comp_stepHom j]; simp only [MonoidHom.comp_apply]
    change (seq.proj (j + 1)) (((seq.stepHom j).comp φ_tilde) g) = 1
    rw [MonoidHom.mem_ker.mp hgker, map_one]
  · rw [← h.2]; rintro g ⟨hgV, hgker⟩; refine ⟨hgV, ?_⟩
    change (seq.stepHom j) (φ_tilde g) = 1; rw [MonoidHom.mem_ker.mp hgker, map_one]

/-- An approximation $\tilde{\varphi} : G \to \Gamma_j$ of $\varphi$ relative to $V$ is *minimal*
if no approximation exists at any index $j' < j$. -/
public def IsMinimalApproximation {G : Type*} [Group G] (V : Set G)
    (φ : G →* Q) (j : ℕ) (φ_tilde : G →* seq.group j) : Prop :=
  IsApproximationOf seq V φ j φ_tilde ∧
    ∀ j' : ℕ, j' < j → ¬ ∃ ψ : G →* seq.group j', IsApproximationOf seq V φ j' ψ

/-- Characterization of `PaperLib.MulAction.IsMinimalApproximation`. -/
public theorem isMinimalApproximation_iff {G : Type*} [Group G] {V : Set G}
    {φ : G →* Q} {j : ℕ} {φ_tilde : G →* seq.group j} :
    IsMinimalApproximation seq V φ j φ_tilde ↔
      IsApproximationOf seq V φ j φ_tilde ∧
        ∀ j' : ℕ, j' < j → ¬ ∃ ψ : G →* seq.group j', IsApproximationOf seq V φ j' ψ :=
  Iff.rfl

/-- Whenever an approximation relative to $V$ exists at some stage, a minimal approximation
exists at a stage no later than it. -/
public theorem exists_isMinimalApproximation_of_exists {G : Type*} [Group G] {V : Set G}
    {φ : G →* Q} {j : ℕ} {φ_tilde : G →* seq.group j}
    (h : IsApproximationOf seq V φ j φ_tilde) :
    ∃ j₀ ≤ j, ∃ ψ : G →* seq.group j₀, IsMinimalApproximation seq V φ j₀ ψ := by
  classical
  have hex : ∃ k, ∃ ψ : G →* seq.group k, IsApproximationOf seq V φ k ψ := ⟨j, φ_tilde, h⟩
  obtain ⟨ψ, hψ⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, Nat.find_le ⟨φ_tilde, h⟩, ψ, hψ, fun j' hj' ↦ Nat.find_min hex hj'⟩

end ApproxOf

end Approximation

/-! ### 8. Divergent Limit Groups over $\mathfrak{H}_{\delta, C}$ -/

section DivergentLimitGroup

universe u

/-- The set of marked groups $(G, \varphi)$ in $\mathfrak{G}(G)$ induced by homomorphisms
$\varphi : G \to \Gamma$ into groups $(\Gamma, X, \mathcal{C}) \in \mathfrak{H}_{\delta, C}$. -/
public def preferredClassMarkings (δ coneRatio : ℝ) (G : Type u) [Group G] :
    Set (Group.MarkedBy G) :=
  {M : Group.MarkedBy G |
    ∃ (Γ : Type u) (_ : Group Γ) (X : Type u) (_ : PseudoMetricSpace X)
      (_ : _root_.MulAction Γ X) (_ : IsIsometricSMul Γ X) (_ : TauCeti.IsLengthSpace X)
      (_ : Metric.IsGromovHyperbolic X) (𝒞 : ConePoints Γ X) (φ : G →* Γ),
      InPreferredClass δ coneRatio Γ X 𝒞 ∧ M = Group.MarkedBy.ofHom φ}

/-- Membership characterization for `PaperLib.MulAction.preferredClassMarkings`. -/
public theorem mem_preferredClassMarkings_iff {δ coneRatio : ℝ} {G : Type u} [Group G]
    {M : Group.MarkedBy G} :
    M ∈ preferredClassMarkings δ coneRatio G ↔
      ∃ (Γ : Type u) (_ : Group Γ) (X : Type u) (_ : PseudoMetricSpace X)
        (_ : _root_.MulAction Γ X) (_ : IsIsometricSMul Γ X) (_ : TauCeti.IsLengthSpace X)
        (_ : Metric.IsGromovHyperbolic X) (𝒞 : ConePoints Γ X) (φ : G →* Γ),
        InPreferredClass δ coneRatio Γ X 𝒞 ∧ M = Group.MarkedBy.ofHom φ := Iff.rfl

/-- The set of limit groups over the preferred class $\mathfrak{H}_{\delta, C}$. -/
public noncomputable def LimitGroupsOverPreferredClass (δ coneRatio : ℝ) (G : Type u)
    [Group G] : Set (Group.MarkedBy G) :=
  Group.LimitGroupsOver (fun _ : ℕ ↦ preferredClassMarkings δ coneRatio G)

/-- Membership characterization for `PaperLib.MulAction.LimitGroupsOverPreferredClass`. -/
@[simp]
public theorem mem_limitGroupsOverPreferredClass_iff {δ coneRatio : ℝ} {G : Type u} [Group G]
    {M : Group.MarkedBy G} :
    M ∈ LimitGroupsOverPreferredClass δ coneRatio G ↔
      M ∈ closure (preferredClassMarkings δ coneRatio G) := by
  simp only [LimitGroupsOverPreferredClass, Group.mem_limitGroupsOver_iff, forall_const]

/-- A marked group $M \in \mathfrak{G}(G)$ is a *divergent limit group over
$\mathfrak{H}_{\delta, C}$* (with respect to a finite subset $U \subseteq G$) if it is the limit
of a sequence of markings $\varphi_k : G \to \Gamma_k$ with
$(\Gamma_k, X_k, \mathcal{C}_k) \in \mathfrak{H}_{\delta, C}$ whose $\ell^\infty$-energies
$\lambda_\infty(\varphi_k, U)$ diverge to $+\infty$. -/
public def IsDivergentLimitGroup (δ coneRatio : ℝ) {G : Type u} [Group G] (U : Finset G)
    (M : Group.MarkedBy G) : Prop :=
  ∃ (Γ : ℕ → Type u) (_ : ∀ k, Group (Γ k))
    (X : ℕ → Type u) (_ : ∀ k, PseudoMetricSpace (X k))
    (_ : ∀ k, _root_.MulAction (Γ k) (X k)) (_ : ∀ k, IsIsometricSMul (Γ k) (X k))
    (_ : ∀ k, TauCeti.IsLengthSpace (X k)) (_ : ∀ k, Metric.IsGromovHyperbolic (X k))
    (𝒞 : ∀ k, ConePoints (Γ k) (X k)) (φ : ∀ k, G →* Γ k),
    (∀ k, InPreferredClass δ coneRatio (Γ k) (X k) (𝒞 k)) ∧
    Tendsto (fun k ↦ Group.MarkedBy.ofHom (φ k)) atTop (𝓝 M) ∧
    Tendsto (fun k ↦ _root_.MulAction.homEnergyLInf (X k) (φ k) U) atTop atTop

/-- Characterization of `PaperLib.MulAction.IsDivergentLimitGroup`. -/
public theorem isDivergentLimitGroup_iff {δ coneRatio : ℝ} {G : Type u} [Group G]
    {U : Finset G} {M : Group.MarkedBy G} :
    IsDivergentLimitGroup δ coneRatio U M ↔
      ∃ (Γ : ℕ → Type u) (_ : ∀ k, Group (Γ k))
        (X : ℕ → Type u) (_ : ∀ k, PseudoMetricSpace (X k))
        (_ : ∀ k, _root_.MulAction (Γ k) (X k)) (_ : ∀ k, IsIsometricSMul (Γ k) (X k))
        (_ : ∀ k, TauCeti.IsLengthSpace (X k)) (_ : ∀ k, Metric.IsGromovHyperbolic (X k))
        (𝒞 : ∀ k, ConePoints (Γ k) (X k)) (φ : ∀ k, G →* Γ k),
        (∀ k, InPreferredClass δ coneRatio (Γ k) (X k) (𝒞 k)) ∧
        Tendsto (fun k ↦ Group.MarkedBy.ofHom (φ k)) atTop (𝓝 M) ∧
        Tendsto (fun k ↦ _root_.MulAction.homEnergyLInf (X k) (φ k) U) atTop atTop := Iff.rfl

/-- Every divergent limit group over $\mathfrak{H}_{\delta, C}$ lies in
`PaperLib.MulAction.LimitGroupsOverPreferredClass`. -/
public theorem IsDivergentLimitGroup.mem_limitGroupsOverPreferredClass {δ coneRatio : ℝ}
    {G : Type u} [Group G] {U : Finset G} {M : Group.MarkedBy G}
    (hM : IsDivergentLimitGroup δ coneRatio U M) :
    M ∈ LimitGroupsOverPreferredClass δ coneRatio G := by
  obtain ⟨Γ, _, X, _, _, _, _, _, 𝒞, φ, hH, htend, _⟩ := hM
  rw [mem_limitGroupsOverPreferredClass_iff]
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun k ↦
    ⟨Γ k, inferInstance, X k, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, 𝒞 k, φ k, hH k, rfl⟩)

end DivergentLimitGroup

/-! ### Private Non-Vacuity & Separation Witnesses -/

section PrivateWitnesses

private noncomputable abbrev free2GenSet : Set (FreeGroup (Fin 2)) :=
  Set.range (FreeGroup.basisGenerators (Fin 2)).val

private noncomputable abbrev free2Cayley : SimpleGraph (FreeGroup (Fin 2)) :=
  SimpleGraph.mulCayley free2GenSet

private noncomputable abbrev free2Tree : Type := free2Cayley.toUnitMetricGraph.Point

private instance instFactConnectedFree2Cayley : Fact free2Cayley.Connected :=
  ⟨SimpleGraph.mulCayley_connected_iff.mpr (FreeGroup.basisGenerators (Fin 2)).closure_eq_top⟩

private noncomputable abbrev vtx (u : FreeGroup (Fin 2)) : free2Tree :=
  MetricGraph.Point.vertex u

private lemma smul_vtx (g u : FreeGroup (Fin 2)) : g • vtx u = vtx (g * u) :=
  SimpleGraph.smul_mulCayley_vertex free2GenSet g u

private lemma free2Tree_dist_vertex (u v : FreeGroup (Fin 2)) :
    dist (vtx u) (vtx v) = ((u⁻¹ * v).norm : ℝ) := by
  rw [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex]; dsimp only [free2Cayley, free2GenSet]
  rw [← (FreeGroup.basisGenerators (Fin 2)).mulCayley_def,
    (FreeGroup.basisGenerators (Fin 2)).dist_mulCayley, FreeGroup.wordLength_basisGenerators]

private lemma free2Tree_gromovProduct_vertex (o x y : FreeGroup (Fin 2)) :
    Metric.gromovProduct (vtx o) (vtx x) (vtx y) =
      (List.commonPrefixLength (o⁻¹ * x).toWord (o⁻¹ * y).toWord : ℝ) := by
  rw [Metric.gromovProduct_eq, free2Tree_dist_vertex, free2Tree_dist_vertex, free2Tree_dist_vertex]
  have hnorm := FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength (o⁻¹ * x) (o⁻¹ * y)
  rw [show (o⁻¹ * x)⁻¹ * (o⁻¹ * y) = x⁻¹ * y by group] at hnorm
  have hreal : (((o⁻¹ * x).norm : ℝ) + ((o⁻¹ * y).norm : ℝ) - ((x⁻¹ * y).norm : ℝ)) =
      2 * (List.commonPrefixLength (o⁻¹ * x).toWord (o⁻¹ * y).toWord : ℝ) := by
    exact_mod_cast (by omega : ((o⁻¹ * x).norm : ℤ) + ((o⁻¹ * y).norm : ℤ) -
      ((x⁻¹ * y).norm : ℤ) = 2 * (List.commonPrefixLength (o⁻¹ * x).toWord (o⁻¹ * y).toWord : ℤ))
  linarith

private lemma free2Tree_gromovProduct_approx {a b c : free2Tree} {a' b' c' : FreeGroup (Fin 2)}
    (ha : dist (vtx a') a ≤ 1 / 2) (hb : dist (vtx b') b ≤ 1 / 2) (hc : dist (vtx c') c ≤ 1 / 2) :
    |Metric.gromovProduct a b c - Metric.gromovProduct (vtx a') (vtx b') (vtx c')| ≤ 3 / 2 := by
  have hda : ∀ {p q : free2Tree} {p' q' : FreeGroup (Fin 2)},
      dist (vtx p') p ≤ 1 / 2 → dist (vtx q') q ≤ 1 / 2 →
      |dist p q - dist (vtx p') (vtx q')| ≤ 1 := fun {p q p' q'} hp hq ↦ by
    have t1 := dist_triangle p (vtx p') q; have t2 := dist_triangle (vtx p') (vtx q') q
    have t3 := dist_triangle (vtx p') p (vtx q'); have t4 := dist_triangle p q (vtx q')
    rw [dist_comm p (vtx p')] at t1; rw [dist_comm q (vtx q')] at t4
    rw [abs_le]; constructor <;> linarith
  rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq]
  obtain ⟨_, _⟩ := abs_le.mp (hda ha hb); obtain ⟨_, _⟩ := abs_le.mp (hda ha hc)
  obtain ⟨_, _⟩ := abs_le.mp (hda hb hc); rw [abs_le]; constructor <;> linarith

private lemma free2Tree_isGromovHyperbolicWith_three :
    Metric.IsGromovHyperbolicWith 3 free2Tree := by
  refine ⟨by norm_num, fun w x y z ↦ ?_⟩
  obtain ⟨w', hw'⟩ := SimpleGraph.exists_vertex_dist_le_half (Γ := free2Cayley) w
  obtain ⟨x', hx'⟩ := SimpleGraph.exists_vertex_dist_le_half (Γ := free2Cayley) x
  obtain ⟨y', hy'⟩ := SimpleGraph.exists_vertex_dist_le_half (Γ := free2Cayley) y
  obtain ⟨z', hz'⟩ := SimpleGraph.exists_vertex_dist_le_half (Γ := free2Cayley) z
  have hgp_vert : min (Metric.gromovProduct (vtx w') (vtx x') (vtx y'))
      (Metric.gromovProduct (vtx w') (vtx y') (vtx z')) ≤
      Metric.gromovProduct (vtx w') (vtx x') (vtx z') := by
    simp only [free2Tree_gromovProduct_vertex]
    exact_mod_cast List.min_commonPrefixLength_le (w'⁻¹ * x').toWord
      (w'⁻¹ * y').toWord (w'⁻¹ * z').toWord
  obtain ⟨_, _⟩ := abs_le.mp (free2Tree_gromovProduct_approx hw' hx' hy')
  obtain ⟨_, _⟩ := abs_le.mp (free2Tree_gromovProduct_approx hw' hy' hz')
  obtain ⟨_, _⟩ := abs_le.mp (free2Tree_gromovProduct_approx hw' hx' hz')
  have hm : min (Metric.gromovProduct w x y) (Metric.gromovProduct w y z) - 3 / 2 ≤
      min (Metric.gromovProduct (vtx w') (vtx x') (vtx y'))
        (Metric.gromovProduct (vtx w') (vtx y') (vtx z')) :=
    le_min (le_trans (sub_le_sub_right (min_le_left _ _) _) (by linarith))
      (le_trans (sub_le_sub_right (min_le_right _ _) _) (by linarith))
  linarith

private instance instIsGromovHyperbolicFree2Tree : Metric.IsGromovHyperbolic free2Tree :=
  ⟨3, free2Tree_isGromovHyperbolicWith_three⟩

private instance instIsAcylindricalFree2Tree :
    _root_.MulAction.IsAcylindrical (FreeGroup (Fin 2)) free2Tree :=
  Group.Generators.isAcylindrical_mulCayley_of_finite (FreeGroup.basisGenerators (Fin 2))

private instance instIsIsometricSMulSubgroup (H : Subgroup (FreeGroup (Fin 2))) :
    IsIsometricSMul H free2Tree := ⟨fun g ↦ isometry_smul free2Tree (g : FreeGroup (Fin 2))⟩

private lemma free2Tree_isAcylindrical_subgroup (H : Subgroup (FreeGroup (Fin 2))) :
    _root_.MulAction.IsAcylindrical H free2Tree := by
  refine ⟨fun ε hε ↦ ?_⟩; obtain ⟨R, hR, N, hfin⟩ := instIsAcylindricalFree2Tree.acylindrical ε hε
  refine ⟨R, hR, N, fun x y hxy ↦ ?_⟩
  have hsub : (Subtype.val : H → FreeGroup (Fin 2)) ''
      _root_.MulAction.coarseDoubleStabilizer H ε x y ⊆
      _root_.MulAction.coarseDoubleStabilizer (FreeGroup (Fin 2)) ε x y := fun _ ⟨_, hg, h⟩ ↦ h ▸ hg
  refine ⟨((hfin x y hxy).1.subset hsub).of_finite_image Subtype.coe_injective.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective _ Subtype.coe_injective]
  exact (Set.ncard_le_ncard hsub (hfin x y hxy).1).trans (hfin x y hxy).2

private lemma free2_pow_ne_one {α : Type*}
    {g : FreeGroup α} (hg : g ≠ 1) {n : ℕ} (hn : 0 < n) : g ^ n ≠ 1 := by
  classical
  intro h1; have h0 : (g ^ n).norm = 0 := by rw [h1]; simp [FreeGroup.norm]
  have hnp := FreeGroup.norm_pow_eq g hn
  have hpos := FreeGroup.length_reduceCyclically_toWord_pos_iff.mpr hg; nlinarith

private lemma free2Tree_one_le_stableTranslationLength (o : free2Tree)
    {g : FreeGroup (Fin 2)} (hg : g ≠ 1) : 1 ≤ _root_.MulAction.stableTranslationLength o g := by
  have h1 : (1 : ℝ) ≤ ((FreeGroup.reduceCyclically g.toWord).length : ℝ) := by
    exact_mod_cast (FreeGroup.length_reduceCyclically_toWord_pos_iff.mpr hg : 1 ≤ _)
  refine h1.trans ?_; rw [_root_.MulAction.stableTranslationLength_indep_basepoint o (vtx 1)]
  refine le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩
    change ((FreeGroup.reduceCyclically g.toWord).length : ℝ) ≤
      dist (vtx 1) ((g ^ (n + 1)) • (vtx 1)) / ((n + 1 : ℕ) : ℝ)
    rw [SimpleGraph.smul_mulCayley_vertex, mul_one, free2Tree_dist_vertex, inv_one, one_mul,
      le_div_iff₀ (by positivity)]
    have hnp := FreeGroup.norm_pow_eq g (Nat.succ_pos n); rw [Nat.succ_eq_add_one] at hnp
    have hgeR : ((n + 1 : ℕ) : ℝ) * ((FreeGroup.reduceCyclically g.toWord).length : ℝ) ≤
        ((g ^ (n + 1)).norm : ℝ) := by
      exact_mod_cast (by omega :
        (n + 1) * (FreeGroup.reduceCyclically g.toWord).length ≤ (g ^ (n + 1)).norm)
    linarith)

private lemma free2Tree_isLoxodromic_of_ne_one {g : FreeGroup (Fin 2)} (hg : g ≠ 1) :
    _root_.MulAction.IsLoxodromic free2Tree g :=
  (_root_.MulAction.isLoxodromic_iff).mpr ⟨vtx 1,
    lt_of_lt_of_le zero_lt_one (free2Tree_one_le_stableTranslationLength _ hg)⟩

private lemma free2_not_isNonElementary_of_isCyclic (H : Subgroup (FreeGroup (Fin 2)))
    [IsCyclic H] : ¬ _root_.MulAction.IsNonElementaryAction H free2Tree := by
  intro hne; obtain ⟨o', ho'⟩ := _root_.MulAction.isNonElementaryAction_iff.mp hne
  have h3 : ∃ p₁ ∈ _root_.MulAction.limitSet H o', ∃ p₂ ∈ _root_.MulAction.limitSet H o',
      ∃ p₃ ∈ _root_.MulAction.limitSet H o', p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
    by_contra hno; push Not at hno
    have hle2 : (_root_.MulAction.limitSet H o').encard ≤ 2 := by
      by_cases h1 : (_root_.MulAction.limitSet H o').Nonempty
      · obtain ⟨p₁, hp₁⟩ := h1
        by_cases h2 : ∃ p₂ ∈ _root_.MulAction.limitSet H o', p₂ ≠ p₁
        · obtain ⟨p₂, hp₂, hne12⟩ := h2
          have hsub : _root_.MulAction.limitSet H o' ⊆ {p₁, p₂} := fun q hq ↦ by
            by_contra hq12; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq12
            exact Ne.symm hq12.2 (hno p₁ hp₁ p₂ hp₂ q hq hne12.symm (Ne.symm hq12.1))
          exact (Set.encard_le_encard hsub).trans
            ((Set.encard_insert_le _ _).trans (by simp; norm_num))
        · push Not at h2
          exact (Set.encard_le_encard (show _root_.MulAction.limitSet H o' ⊆ {p₁} from h2)).trans
            (by simp)
      · rw [Set.not_nonempty_iff_eq_empty.mp h1, Set.encard_empty]; exact bot_le
    exact absurd (ho'.trans hle2) (by decide)
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ := h3
  have : _root_.MulAction.IsAcylindrical H free2Tree := free2Tree_isAcylindrical_subgroup H
  obtain ⟨a, b, ha, hb, hdisj⟩ :=
    IsAcylindrical.exists_independent_loxodromic_of_three_le
      hp₁ hp₂ hp₃ h12 h13 h23
  have hne' := (_root_.MulAction.IsAcylindrical.isNonelementary_iff_exists_independent_loxodromic
    o').mpr ⟨a, b, ha, hb, hdisj⟩
  rw [_root_.MulAction.IsAcylindrical.isNonelementary_iff_not_isBounded_and_not_isVirtuallyCyclic]
    at hne'
  obtain ⟨g, hg⟩ := ‹IsCyclic H›.exists_generator
  exact hne'.2 ⟨⊤, ⟨⟨⟨g, trivial⟩, fun ⟨x, _⟩ ↦ let ⟨k, hk⟩ := hg x; ⟨k, Subtype.ext hk⟩⟩⟩,
    inferInstance⟩

private lemma free2_isMulCommutative_of_isVirtuallyCyclic {G : Type*} [Group G]
    (f : G →* FreeGroup (Fin 2)) (hf : Function.Injective f)
    (hvc : Group.IsVirtuallyCyclic G) : IsMulCommutative G := by
  obtain ⟨C, _, hC_fin⟩ := hvc; have : C.FiniteIndex := hC_fin; rw [isMulCommutative_iff]
  intro a b; rcases eq_or_ne a 1 with rfl | ha1; · simp
  rcases eq_or_ne b 1 with rfl | hb1; · simp
  obtain ⟨ma, hma_pos, _, hma⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := C)) a
  obtain ⟨mb, hmb_pos, _, hmb⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := C)) b
  let _ : CommGroup C := IsCyclic.commGroup
  have hcommPow : Commute (f a ^ ma) (f b ^ mb) := by
    have hc : a ^ ma * b ^ mb = b ^ mb * a ^ ma :=
      congrArg Subtype.val (mul_comm (⟨a ^ ma, hma⟩ : C) ⟨b ^ mb, hmb⟩)
    change f a ^ ma * f b ^ mb = f b ^ mb * f a ^ ma
    simpa only [map_mul, map_pow] using congrArg f hc
  have ha' : f a ≠ 1 := fun h ↦ ha1 (hf (h.trans (map_one f).symm))
  have hb' : f b ≠ 1 := fun h ↦ hb1 (hf (h.trans (map_one f).symm)); apply hf; rw [map_mul, map_mul]
  exact (IsFreeGroup.commute_of_commute (free2_pow_ne_one hb' hmb_pos)
    (IsFreeGroup.commute_of_commute (free2_pow_ne_one ha' hma_pos)
      (Commute.self_pow (f a) ma) hcommPow) (Commute.pow_self (f b) mb)).eq

private lemma free2_isCyclic_of_isElementary (H : Subgroup (FreeGroup (Fin 2)))
    (hH : _root_.MulAction.IsElementaryAction H free2Tree) : IsCyclic H := by
  have hnot : ¬ IsNonelementary H (vtx 1) := fun h ↦
    (_root_.MulAction.isElementaryAction_iff.mp hH)
      (_root_.MulAction.IsNonElementaryAction.of_isNonelementary h)
  have : _root_.MulAction.IsAcylindrical H free2Tree := free2Tree_isAcylindrical_subgroup H
  rw [_root_.MulAction.IsAcylindrical.isNonelementary_iff_not_isBounded_and_not_isVirtuallyCyclic]
    at hnot
  rcases not_and_or.mp hnot with hbd | hvc
  · have hbot : H = ⊥ := eq_bot_iff.mpr fun g hg ↦ by_contra fun hne ↦ by
      have hlox : _root_.MulAction.IsLoxodromic free2Tree (⟨g, hg⟩ : H) := by
        rw [_root_.MulAction.isLoxodromic_iff]; refine ⟨vtx 1, ?_⟩
        have hstl : _root_.MulAction.stableTranslationLength (vtx 1) (⟨g, hg⟩ : H) =
            _root_.MulAction.stableTranslationLength (vtx 1) g := by
          simp [_root_.MulAction.stableTranslationLength_def]
        exact hstl ▸ lt_of_lt_of_le zero_lt_one (free2Tree_one_le_stableTranslationLength _ hne)
      exact _root_.MulAction.not_isBounded_orbit_of_isLoxodromic _ hlox (not_not.mp hbd)
    rw [hbot]; exact inferInstance
  · have := free2_isMulCommutative_of_isVirtuallyCyclic H.subtype Subtype.coe_injective
      (not_not.mp hvc)
    exact Subgroup.isCyclic_of_isMulCommutative H

private lemma free2_of_zero_ne_comm :
    FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 ≠ FreeGroup.of 1 * FreeGroup.of 0 := by
  intro hab
  have hof : ∀ i j : Fin 2, i ≠ j → (FreeGroup.of i * FreeGroup.of j).toWord =
      [(i, true), (j, true)] := fun i j hij ↦ by
    rw [FreeGroup.of, FreeGroup.of, FreeGroup.mul_mk, FreeGroup.toWord_mk]
    exact FreeGroup.IsReduced.reduce_eq (List.isChain_cons_cons.mpr
      ⟨fun h ↦ (hij h).elim, List.isChain_singleton _⟩)
  have hw := congrArg FreeGroup.toWord hab
  rw [hof 0 1 (by decide), hof 1 0 (by decide)] at hw; cases hw

private lemma free2Tree_isNonElementaryAction :
    _root_.MulAction.IsNonElementaryAction (FreeGroup (Fin 2)) free2Tree := by
  refine _root_.MulAction.IsNonElementaryAction.of_isNonelementary (o := vtx 1) ?_
  rw [_root_.MulAction.IsAcylindrical.isNonelementary_iff_not_isBounded_and_not_isVirtuallyCyclic]
  refine ⟨_root_.MulAction.not_isBounded_orbit_of_isLoxodromic (vtx 1)
    (free2Tree_isLoxodromic_of_ne_one (FreeGroup.of_ne_one 0)), fun hvc ↦ ?_⟩
  have hcomm := free2_isMulCommutative_of_isVirtuallyCyclic (MonoidHom.id _)
    Function.injective_id hvc
  rw [isMulCommutative_iff] at hcomm; exact free2_of_zero_ne_comm (hcomm _ _)

private lemma free2_nuInvariant_eq_one :
    _root_.MulAction.nuInvariant (FreeGroup (Fin 2)) free2Tree = 1 := by
  apply le_antisymm
  · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, _root_.MulAction.nuInvariant_le_iff]
    intro g τ _ hel
    let K := Subgroup.closure {x : FreeGroup (Fin 2) | ∃ k ≤ 1, x = τ ^ k * g * τ⁻¹ ^ k}
    have hcyc := free2_isCyclic_of_isElementary K hel; let _ : CommGroup K := IsCyclic.commGroup
    have hcomm : Commute g (τ * g * τ⁻¹) := congrArg Subtype.val (mul_comm
      (⟨g, Subgroup.subset_closure ⟨0, Nat.zero_le 1, by simp⟩⟩ : K)
      ⟨τ * g * τ⁻¹, Subgroup.subset_closure ⟨1, le_rfl, by simp⟩⟩)
    have hcomm_gt : Commute g τ := by
      rcases eq_or_ne g 1 with rfl | hgne
      · exact Commute.one_left τ
      · by_contra hnc
        have hc := Subgroup.mem_centralizer_iff.mpr (by rintro _ rfl; rfl : ∀ y ∈ ({g} : Set _), _)
        have hcsa := IsFreeGroup.isCSA (G := FreeGroup (Fin 2))
        have hmem := hcsa.mem_centralizer_of_commute_conj hc hgne hc hgne
          (by simpa [mul_assoc] using hcomm)
        exact hnc (Subgroup.mem_centralizer_iff.mp hmem g rfl)
    have hpair_comm : IsMulCommutative (Subgroup.closure ({g, τ} : Set (FreeGroup (Fin 2)))) := by
      rw [isMulCommutative_iff]; rintro ⟨x, hx⟩ ⟨y, hy⟩; ext
      have hcl1 : Subgroup.closure ({g, τ} : Set (FreeGroup (Fin 2))) ≤
          Subgroup.centralizer {g, τ} := (Subgroup.closure_le _).mpr (by
        rintro u (rfl | rfl) <;> rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff] <;>
          rintro w (rfl | rfl) <;> first | rfl | exact hcomm_gt.eq | exact hcomm_gt.symm.eq)
      have hcl2 : Subgroup.closure ({g, τ} : Set (FreeGroup (Fin 2))) ≤
          Subgroup.centralizer {y} := (Subgroup.closure_le _).mpr fun u hu ↦
        Subgroup.mem_centralizer_iff.mpr fun w hw ↦
          hw ▸ (Subgroup.mem_centralizer_iff.mp (hcl1 hy) u hu).symm
      exact (Subgroup.mem_centralizer_iff.mp (hcl2 hx) y rfl).symm
    have := Subgroup.isCyclic_of_isMulCommutative
      (Subgroup.closure ({g, τ} : Set (FreeGroup (Fin 2))))
    exact _root_.MulAction.isElementaryAction_iff.mpr (free2_not_isNonElementary_of_isCyclic _)
  · by_contra hlt
    have hle0 : _root_.MulAction.nuInvariant (FreeGroup (Fin 2)) free2Tree ≤ ((0 : ℕ) : ℕ∞) :=
      Order.le_of_lt_succ (not_le.mp hlt)
    rw [_root_.MulAction.nuInvariant_le_iff] at hle0
    let a : FreeGroup (Fin 2) := FreeGroup.of 0; let b : FreeGroup (Fin 2) := FreeGroup.of 1
    have hel_a : _root_.MulAction.IsElementaryAction
        (Subgroup.closure {x : FreeGroup (Fin 2) | ∃ k ≤ 0, x = b ^ k * a * b⁻¹ ^ k})
        free2Tree := by
      rw [show {x : FreeGroup (Fin 2) | ∃ k ≤ 0, x = b ^ k * a * b⁻¹ ^ k} = {a} by ext x; simp,
        ← Subgroup.zpowers_eq_closure]
      have := Subgroup.isCyclic_zpowers a
      exact _root_.MulAction.isElementaryAction_iff.mpr (free2_not_isNonElementary_of_isCyclic _)
    have := free2_isCyclic_of_isElementary _
      (hle0 a b (free2Tree_isLoxodromic_of_ne_one (FreeGroup.of_ne_one 1)) hel_a)
    let _ : CommGroup (Subgroup.closure ({a, b} : Set (FreeGroup (Fin 2)))) := IsCyclic.commGroup
    exact free2_of_zero_ne_comm (congrArg Subtype.val (mul_comm
      (⟨a, Subgroup.subset_closure (by simp)⟩ : Subgroup.closure ({a, b} : _))
      ⟨b, Subgroup.subset_closure (by simp)⟩))

private lemma freeGroup_mul_prefix_split {α : Type*} [DecidableEq α]
    {a p q w : FreeGroup α} {D : ℕ} (hw : w = p * q) (hword : w.toWord = p.toWord ++ q.toWord)
    (hp : p.norm = D + 1) (ha : a.norm ≤ D) : (a * w).toWord = (a * p).toWord ++ q.toWord := by
  have hred_pq : FreeGroup.IsReduced (p.toWord ++ q.toWord) := hword ▸ FreeGroup.isReduced_toWord
  have hap_ne : (a * p).toWord ≠ [] := fun h0 ↦ by
    have hle := FreeGroup.norm_mul_le a⁻¹ (a * p); rw [inv_mul_cancel_left, FreeGroup.norm_inv_eq,
      show (a * p).norm = 0 from congrArg List.length h0, add_zero, hp] at hle; omega
  have hp_ne : p.toWord ≠ [] := fun h0 ↦ by have : p.norm = 0 := congrArg List.length h0; omega
  have hcpl : 1 ≤ List.commonPrefixLength p⁻¹.toWord (p⁻¹ * a⁻¹).toWord := by
    have hnorm := FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength p⁻¹ (p⁻¹ * a⁻¹)
    rw [show (p⁻¹)⁻¹ * (p⁻¹ * a⁻¹) = a⁻¹ by group, FreeGroup.norm_inv_eq,
      FreeGroup.norm_inv_eq] at hnorm
    have hle := FreeGroup.norm_mul_le (p⁻¹ * a⁻¹) a
    simp only [mul_assoc, inv_mul_cancel, mul_one, FreeGroup.norm_inv_eq] at hle; omega
  have hhead : p⁻¹.toWord.head? = (a * p)⁻¹.toWord.head? := by
    rw [show (a * p)⁻¹ = p⁻¹ * a⁻¹ by group]
    have h1 := congrArg (List.take 1)
      (List.take_commonPrefixLength_eq p⁻¹.toWord (p⁻¹ * a⁻¹).toWord)
    simp only [List.take_take, Nat.min_eq_left hcpl] at h1; cases hpw : p⁻¹.toWord with
    | nil => rw [hpw, List.commonPrefixLength_nil_left] at hcpl; omega
    | cons _ _ => cases hapw : (p⁻¹ * a⁻¹).toWord with
      | nil => rw [hapw, List.commonPrefixLength_nil_right] at hcpl; omega
      | cons _ _ =>
        rw [hpw, hapw] at h1
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at h1; simp [h1.1]
  have hget : ∀ z : FreeGroup α, z.toWord ≠ [] →
      z⁻¹.toWord.head? = z.toWord.getLast?.map (fun x ↦ (x.1, !x.2)) := fun z hz ↦ by
    obtain ⟨x, l, hzl⟩ := List.exists_cons_of_ne_nil (by simp [hz] : z.toWord.reverse ≠ [])
    rw [FreeGroup.toWord_inv, show z.toWord = l.reverse ++ [x] by
      simpa using congrArg List.reverse hzl, FreeGroup.invRev]; simp
  have hlast : (a * p).toWord.getLast? = p.toWord.getLast? := by
    rw [hget p hp_ne, hget (a * p) hap_ne] at hhead; cases h1 : (a * p).toWord.getLast? with
    | none => exact (hap_ne (List.getLast?_eq_none_iff.mp h1)).elim
    | some ax => cases h2 : p.toWord.getLast? with
      | none => exact (hp_ne (List.getLast?_eq_none_iff.mp h2)).elim
      | some ay =>
        rw [h2, h1] at hhead; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hhead
        have h3 : ay.2 = ax.2 := by cases hax2 : ax.2 <;> cases hay2 : ay.2 <;> simp_all
        congr 1; exact Prod.ext hhead.1.symm h3.symm
  rw [hw, ← mul_assoc, show (a * p) * q = FreeGroup.mk ((a * p).toWord ++ q.toWord) by
    rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord], FreeGroup.toWord_mk]
  refine FreeGroup.IsReduced.reduce_eq ?_; rw [FreeGroup.IsReduced, List.isChain_append]
  refine ⟨FreeGroup.isReduced_toWord, FreeGroup.isReduced_toWord, fun x hx y hy ↦ ?_⟩
  rw [hlast] at hx; exact (List.isChain_append.mp hred_pq).2.2 x hx y hy

private lemma freeGroup_shift_of_small_conj {α : Type*} [DecidableEq α]
    {a p q w : FreeGroup α} {D : ℕ}
    (hw : w = p * q) (hword : w.toWord = p.toWord ++ q.toWord) (hp : p.norm = D + 1)
    (hq : 3 * D ≤ q.norm) (ha : a.norm ≤ D) (hwa : (w⁻¹ * a * w).norm ≤ D) (ha1 : a ≠ 1) :
    ∃ Δ : ℕ, 1 ≤ Δ ∧ Δ ≤ D ∧ ∃ x : FreeGroup α, (x = p⁻¹ * a * p ∨ x = p⁻¹ * a⁻¹ * p) ∧
      x = FreeGroup.mk (q.toWord.take Δ) ∧ ∀ j : ℕ, j + Δ < q.norm - D →
        ∀ (h1 : j + Δ < q.toWord.length) (h2 : j < q.toWord.length),
          q.toWord[j + Δ]'h1 = q.toWord[j]'h2 := by
  have hwnorm : w.norm = (D + 1) + q.norm := by
    rw [FreeGroup.norm, hword, List.length_append, ← FreeGroup.norm, ← FreeGroup.norm, hp]
  have haw_word : (a * w).toWord = (a * p).toWord ++ q.toWord :=
    freeGroup_mul_prefix_split hw hword hp ha
  have hcpl_aw : w.norm - D ≤ List.commonPrefixLength w.toWord (a * w).toWord := by
    have hnorm := FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength w (a * w)
    rw [show w⁻¹ * (a * w) = w⁻¹ * a * w by group] at hnorm
    have hle := FreeGroup.norm_mul_le a⁻¹ (a * w)
    simp only [inv_mul_cancel_left, FreeGroup.norm_inv_eq] at hle; omega
  have htake_aw : ∀ m : ℕ, m ≤ w.norm - D → (a * w).toWord.take m = w.toWord.take m := fun m hm ↦ by
    have := congrArg (List.take m) (List.take_commonPrefixLength_eq w.toWord (a * w).toWord)
    simpa [List.take_take, Nat.min_eq_left (hm.trans hcpl_aw)] using this.symm
  have hlap_le : (a * p).norm ≤ 2 * D + 1 := by have := FreeGroup.norm_mul_le a p; omega
  have hap_prefix : (a * p).toWord = w.toWord.take (a * p).norm := by
    have h1 : ((a * p).toWord ++ q.toWord).take (a * p).norm = (a * p).toWord := by
      change ((a * p).toWord ++ q.toWord).take (a * p).toWord.length = _; simp
    rw [← h1, ← haw_word, htake_aw _ (by omega)]
  have hp_prefix : p.toWord = w.toWord.take p.norm := by
    have h1 : (p.toWord ++ q.toWord).take p.norm = p.toWord := by
      change (p.toWord ++ q.toWord).take p.toWord.length = _; simp
    rw [← h1, ← hword]
  have hne_lap : (a * p).norm ≠ p.norm := fun heq ↦ ha1 (mul_right_cancel (by
    rw [← FreeGroup.mk_toWord (x := a * p), hap_prefix, heq, ← hp_prefix,
      FreeGroup.mk_toWord, one_mul]))
  have haw_eq_w : ∀ i : ℕ, i < w.norm - D → ∀ (h1 : i < (a * w).toWord.length)
      (h2 : i < w.toWord.length), (a * w).toWord[i]'h1 = w.toWord[i]'h2 := fun i hi h1 h2 ↦ by
    simpa [List.getElem?_take, Nat.lt_succ_self, h1, h2] using
      congrArg (fun l ↦ l[i]?) (htake_aw (i + 1) (by omega))
  have hlen_aw_eq : (a * w).toWord.length = (a * p).norm + q.norm :=
    (congrArg List.length haw_word).trans (List.length_append)
  rcases lt_or_gt_of_ne hne_lap with hlt | hgt
  · let Δ := p.norm - (a * p).norm
    have hΔ_le : Δ ≤ D := by
      have := FreeGroup.norm_mul_le a⁻¹ (a * p)
      rw [inv_mul_cancel_left, FreeGroup.norm_inv_eq] at this; dsimp only [Δ]; omega
    refine ⟨Δ, by dsimp only [Δ]; omega, hΔ_le, p⁻¹ * a⁻¹ * p, Or.inr rfl, ?_, ?_⟩
    · have hu : p.toWord.drop (a * p).norm = q.toWord.take Δ := by
        apply List.ext_getElem
        · simp only [List.length_drop, List.length_take]
          change p.norm - (a * p).norm = min Δ q.norm; dsimp only [Δ]; omega
        · intro k _ hk2; rw [List.getElem_drop, List.getElem_take]
          have hkl : k < Δ := by simp only [List.length_take] at hk2; omega
          have h1 : (a * p).norm + k < p.toWord.length := by change _ < p.norm; omega
          have h3 : (a * p).norm + k < w.toWord.length := by change _ < w.norm; omega
          have hlen_aw : (a * p).norm + k < (a * w).toWord.length := by rw [hlen_aw_eq]; omega
          have hk_q : k < q.toWord.length := by change _ < q.norm; omega
          calc p.toWord[(a * p).norm + k]'h1
              = (p.toWord ++ q.toWord)[(a * p).norm + k]'(by rw [← hword]; exact h3) :=
                (List.getElem_append_left h1).symm
            _ = w.toWord[(a * p).norm + k]'h3 := List.getElem_of_eq hword.symm _
            _ = (a * w).toWord[(a * p).norm + k]'hlen_aw :=
                (haw_eq_w ((a * p).norm + k) (by omega) hlen_aw h3).symm
            _ = ((a * p).toWord ++ q.toWord)[(a * p).norm + k]'(by
                  rw [← haw_word]; exact hlen_aw) := List.getElem_of_eq haw_word _
            _ = q.toWord[k]'hk_q := by
                rw [List.getElem_append_right (by change (a * p).norm ≤ _; omega)]
                congr 1; change (a * p).norm + k - (a * p).norm = k; omega
      have hsplit : p.toWord = (a * p).toWord ++ p.toWord.drop (a * p).norm := by
        nth_rw 1 [hp_prefix]; rw [← List.take_append_drop (a * p).norm (w.toWord.take p.norm),
          List.take_take, Nat.min_eq_left hlt.le, ← hap_prefix]; nth_rw 1 [← hp_prefix]
      have hp_eq : p = (a * p) * FreeGroup.mk (q.toWord.take Δ) := by
        nth_rw 1 [← FreeGroup.mk_toWord (x := p)]
        rw [hsplit, hu, ← FreeGroup.mul_mk, FreeGroup.mk_toWord]
      rw [show p⁻¹ * a⁻¹ * p = (a * p)⁻¹ * p by group]; nth_rw 2 [hp_eq]; group
    · intro j hj _ _
      have hlen_aw : p.norm + j < (a * w).toWord.length := by rw [hlen_aw_eq]; omega
      have hw2 : p.norm + j < w.toWord.length := by change _ < w.norm; omega
      have h_eq := haw_eq_w (p.norm + j) (by omega) hlen_aw hw2
      rw [List.getElem_of_eq haw_word hlen_aw,
        List.getElem_append_right (by change (a * p).norm ≤ _; omega), List.getElem_of_eq hword hw2,
        List.getElem_append_right (by change p.norm ≤ _; omega)] at h_eq
      convert h_eq using 2 <;> [ (change j + Δ = p.norm + j - (a * p).norm; omega);
        (change j = p.norm + j - p.norm; omega) ]
  · let Δ := (a * p).norm - p.norm
    refine ⟨Δ, by dsimp only [Δ]; omega, by dsimp only [Δ]; omega, p⁻¹ * a * p, Or.inl rfl, ?_, ?_⟩
    · have hap_eq : (a * p).toWord = p.toWord ++ q.toWord.take Δ := by
        rw [hap_prefix, show (a * p).norm = p.norm + Δ by dsimp only [Δ]; omega,
          ← List.take_append_drop p.norm (w.toWord.take (p.norm + Δ))]
        congr 1; · rw [List.take_take, Nat.min_eq_left (by omega), hp_prefix]
        rw [List.drop_take, hword,
          show (p.toWord ++ q.toWord).drop p.norm = q.toWord from List.drop_left' rfl,
          Nat.add_sub_cancel_left]
      have hmul_eq : a * p = p * FreeGroup.mk (q.toWord.take Δ) := by
        rw [← FreeGroup.mk_toWord (x := a * p), hap_eq, ← FreeGroup.mul_mk, FreeGroup.mk_toWord]
      calc p⁻¹ * a * p = p⁻¹ * (a * p) := by group
        _ = FreeGroup.mk (q.toWord.take Δ) := by rw [hmul_eq]; group
    · intro j hj _ _
      have hlen_aw : (a * p).norm + j < (a * w).toWord.length := by rw [hlen_aw_eq]; omega
      have hlen_w : (a * p).norm + j < w.toWord.length := by change _ < w.norm; omega
      have h_eq := haw_eq_w ((a * p).norm + j) (by omega) hlen_aw hlen_w
      rw [List.getElem_of_eq haw_word hlen_aw,
        List.getElem_append_right (by change (a * p).norm ≤ _; omega),
        List.getElem_of_eq hword hlen_w,
        List.getElem_append_right (by change p.norm ≤ _; omega)] at h_eq
      convert h_eq.symm using 2 <;> [ (change j + Δ = (a * p).norm + j - p.norm; omega);
        (change j = (a * p).norm + j - (a * p).norm; omega) ]

private lemma freeGroup_take_comm_of_periodic {α : Type*} {L : List α} {m₁ m₂ : ℕ}
    (hlen : m₁ + m₂ ≤ L.length)
    (hper : ∀ j, j + m₁ < m₁ + m₂ → ∀ (h1 : j + m₁ < L.length) (h2 : j < L.length),
      L[j + m₁]'h1 = L[j]'h2) : L.take m₁ ++ L.take m₂ = L.take (m₁ + m₂) := by
  apply List.ext_getElem; · simp only [List.length_append, List.length_take]; omega
  intro k hk1 hk2; rw [List.getElem_take]
  have hk_ab : k < m₁ + m₂ := by simp only [List.length_take] at hk2; omega
  rcases lt_or_ge k m₁ with hk_lt | hk_ge
  · rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
  · rw [List.getElem_append_right (by simp only [List.length_take]; omega), List.getElem_take]
    have hlen_t : (L.take m₁).length = m₁ := by rw [List.length_take]; omega
    have h_eq := hper (k - m₁) (by omega) (by omega) (by omega)
    simp_rw [hlen_t]; convert h_eq.symm using 2; omega

private lemma freeGroup_commute_of_small_conj {α : Type*} [DecidableEq α]
    {a b w : FreeGroup α} {D : ℕ} (ha : a.norm ≤ D) (hb : b.norm ≤ D)
    (hwa : (w⁻¹ * a * w).norm ≤ D) (hwb : (w⁻¹ * b * w).norm ≤ D)
    (hw : 4 * D + 1 ≤ w.norm) : Commute a b := by
  rcases eq_or_ne a 1 with rfl | ha1; · exact Commute.one_left b
  rcases eq_or_ne b 1 with rfl | hb1; · exact Commute.one_right a
  let p := FreeGroup.mk (w.toWord.take (D + 1)); let q := FreeGroup.mk (w.toWord.drop (D + 1))
  have hp : p.toWord = w.toWord.take (D + 1) :=
    FreeGroup.toWord_mk.trans (FreeGroup.IsReduced.reduce_eq (FreeGroup.isReduced_toWord.take _))
  have hq : q.toWord = w.toWord.drop (D + 1) :=
    FreeGroup.toWord_mk.trans (FreeGroup.IsReduced.reduce_eq (FreeGroup.isReduced_toWord.drop _))
  have hwpq : w = p * q := by
    rw [← FreeGroup.mk_toWord (x := w), ← List.take_append_drop (D + 1) w.toWord,
      ← FreeGroup.mul_mk]
  have hword : w.toWord = p.toWord ++ q.toWord := by rw [hp, hq, List.take_append_drop]
  have hp_eq : p.norm = D + 1 := by
    rw [FreeGroup.norm, hp, List.length_take]; change min (D + 1) w.norm = D + 1; omega
  have hq_ge : 3 * D ≤ q.norm := by
    rw [FreeGroup.norm, hq, List.length_drop]; change 3 * D ≤ w.norm - (D + 1); omega
  obtain ⟨Δa, _, hΔa, x, hx_eq, hx_mk, hx_per⟩ :=
    freeGroup_shift_of_small_conj hwpq hword hp_eq hq_ge ha hwa ha1
  obtain ⟨Δb, _, hΔb, y, hy_eq, hy_mk, hy_per⟩ :=
    freeGroup_shift_of_small_conj hwpq hword hp_eq hq_ge hb hwb hb1
  have hq_len : q.norm = q.toWord.length := rfl; rw [hq_len] at hq_ge
  have htc1 : q.toWord.take Δa ++ q.toWord.take Δb = q.toWord.take (Δa + Δb) :=
    freeGroup_take_comm_of_periodic (by omega) fun j _ h1 h2 ↦ hx_per j (by omega) h1 h2
  have htc2 : q.toWord.take Δb ++ q.toWord.take Δa = q.toWord.take (Δa + Δb) := by
    rw [add_comm Δa Δb]
    exact freeGroup_take_comm_of_periodic (by omega) fun j _ h1 h2 ↦ hy_per j (by omega) h1 h2
  have hxy : Commute x y := by
    change x * y = y * x; rw [hx_mk, hy_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, htc1, htc2]
  have hx' : Commute (p⁻¹ * a * p) y := by
    rcases hx_eq with rfl | hinv
    · exact hxy
    · rw [show p⁻¹ * a * p = (p⁻¹ * a⁻¹ * p)⁻¹ by group, ← hinv]; exact hxy.inv_left
  have hpab : Commute (p⁻¹ * a * p) (p⁻¹ * b * p) := by
    rcases hy_eq with rfl | hinv
    · exact hx'
    · rw [show p⁻¹ * b * p = (p⁻¹ * b⁻¹ * p)⁻¹ by group, ← hinv]; exact hx'.inv_right
  have := congrArg (fun z ↦ p * z * p⁻¹) hpab.eq; exact show a * b = b * a by
    simpa [mul_assoc] using this

private lemma free2Tree_norm_conj_le {z : free2Tree} {u g : FreeGroup (Fin 2)} {d : ℝ}
    (hu : dist (vtx u) z ≤ 1 / 2) (hgz : dist (g • z) z ≤ d) :
    ((u⁻¹ * g * u).norm : ℝ) ≤ d + 1 := by
  have hsm : dist (vtx (g * u)) (g • z) ≤ 1 / 2 := by rw [← smul_vtx, dist_smul]; exact hu
  have t1 := dist_triangle (vtx (g * u)) (g • z) (vtx u)
  have t2 := dist_triangle (g • z) z (vtx u); rw [dist_comm (vtx u) z] at hu
  have htr : dist (vtx (g * u)) (vtx u) ≤ d + 1 := by linarith
  rw [free2Tree_dist_vertex, ← FreeGroup.norm_inv_eq] at htr
  rwa [show ((g * u)⁻¹ * u)⁻¹ = u⁻¹ * g * u by group] at htr

private lemma free2_globalAcylindricityParam_le_five :
    _root_.MulAction.globalAcylindricityParam (FreeGroup (Fin 2)) free2Tree ≤ ENNReal.ofReal 5 := by
  rw [_root_.MulAction.globalAcylindricityParam_def]; refine sInf_le fun d hd ↦ ?_
  rw [_root_.MulAction.acylindricityParam_def]; refine iSup_le fun U ↦ iSup_le fun hU ↦ ?_
  rw [free2_nuInvariant_eq_one]; norm_num
  have hsub : ¬ IsMulCommutative (Subgroup.closure U) := fun hcomm ↦ by
    have := Subgroup.isCyclic_of_isMulCommutative (Subgroup.closure U)
    exact free2_not_isNonElementary_of_isCyclic _ hU
  have hnoncomm : ∃ a ∈ U, ∃ b ∈ U, ¬ Commute a b := by
    by_contra hall; push Not at hall; apply hsub
    rw [isMulCommutative_iff]; rintro ⟨x, hx⟩ ⟨y, hy⟩; ext
    have hxc : x ∈ Subgroup.centralizer U := by
      induction hx using Subgroup.closure_induction with
      | mem u hu => exact Subgroup.mem_centralizer_iff.mpr fun v hv ↦ (hall u hu v hv).symm
      | one => exact Subgroup.one_mem _
      | mul _ _ _ _ h1 h2 => exact Subgroup.mul_mem _ h1 h2
      | inv _ _ h1 => exact Subgroup.inv_mem _ h1
    have hcl : Subgroup.closure U ≤ Subgroup.centralizer {x} :=
      (Subgroup.closure_le _).mpr fun v hv ↦ Subgroup.mem_centralizer_iff.mpr fun w hw ↦
        hw ▸ (Subgroup.mem_centralizer_iff.mp hxc v hv).symm
    exact Subgroup.mem_centralizer_iff.mp (hcl hy) x rfl
  obtain ⟨a, haU, b, hbU, hab⟩ := hnoncomm
  have hle : Metric.ediam (_root_.MulAction.actionApproxFix (FreeGroup (Fin 2)) free2Tree U d) ≤
      ENNReal.ofReal (4 * d + 5) := by
    refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
    obtain ⟨u, hu⟩ := SimpleGraph.exists_vertex_dist_le_half (Γ := free2Cayley) x
    obtain ⟨v, hv⟩ := SimpleGraph.exists_vertex_dist_le_half (Γ := free2Cayley) y
    let D : ℕ := Nat.floor (d + 1); have hD_le : (D : ℝ) ≤ d + 1 := Nat.floor_le (by linarith)
    let a' := u⁻¹ * a * u; let b' := u⁻¹ * b * u; let w := u⁻¹ * v
    have hnc : ∀ {z : free2Tree} {q g : FreeGroup (Fin 2)},
        dist (vtx q) z ≤ 1 / 2 → dist (g • z) z ≤ d → (q⁻¹ * g * q).norm ≤ D :=
      fun hq hg ↦ Nat.le_floor (free2Tree_norm_conj_le hq hg)
    have hw_le : w.norm ≤ 4 * D := by
      by_contra hw_gt
      have hcomm' : Commute a' b' := freeGroup_commute_of_small_conj
        (hnc hu ((_root_.MulAction.mem_actionApproxFix.mp hx) a haU))
        (hnc hu ((_root_.MulAction.mem_actionApproxFix.mp hx) b hbU))
        (by rw [show w⁻¹ * a' * w = v⁻¹ * a * v by dsimp only [w, a']; group]
            exact hnc hv ((_root_.MulAction.mem_actionApproxFix.mp hy) a haU))
        (by rw [show w⁻¹ * b' * w = v⁻¹ * b * v by dsimp only [w, b']; group]
            exact hnc hv ((_root_.MulAction.mem_actionApproxFix.mp hy) b hbU)) (by omega)
      have hmul := congrArg (fun z ↦ u * z * u⁻¹) hcomm'.eq
      dsimp only [a', b'] at hmul; exact hab (show a * b = b * a by simpa [mul_assoc] using hmul)
    have hwR : dist (vtx u) (vtx v) ≤ 4 * d + 4 := by
      rw [free2Tree_dist_vertex]; have : (w.norm : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast hw_le
      dsimp only [w] at this; linarith
    have t1 := dist_triangle x (vtx u) y; have t2 := dist_triangle (vtx u) (vtx v) y
    rw [dist_comm] at hu; linarith
  refine hle.trans_eq ?_
  rw [ENNReal.ofReal_add (by linarith) (by norm_num), ENNReal.ofReal_mul (by norm_num),
    show ENNReal.ofReal 4 = 4 by norm_num, show ENNReal.ofReal 5 = 5 by norm_num]

private lemma free2Tree_translationLength_le_cycLen (u γ : FreeGroup (Fin 2)) :
    Metric.translationLength (toIsometryEquiv free2Tree γ) ≤
      ((FreeGroup.reduceCyclically (u⁻¹ * γ * u).toWord).length : ℝ) := by
  let h := u⁻¹ * γ * u; let conj := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator h.toWord)
  let cyc := FreeGroup.mk (FreeGroup.reduceCyclically h.toWord)
  have hconj_eq : h = conj * cyc * conj⁻¹ := by
    dsimp only [conj, cyc]; rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk,
      FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically, FreeGroup.mk_toWord]
  have hle := Metric.translationLength_le_dist (toIsometryEquiv free2Tree γ) (vtx (u * conj))
  rw [toIsometryEquiv_apply, SimpleGraph.smul_mulCayley_vertex, free2Tree_dist_vertex] at hle
  have hnorm_eq : ((u * conj)⁻¹ * (γ * (u * conj))).norm = cyc.norm := by
    rw [show (u * conj)⁻¹ * (γ * (u * conj)) = conj⁻¹ * h * conj by dsimp only [h]; group,
      hconj_eq]; congr 1; group
  rw [hnorm_eq] at hle; exact hle.trans (by exact_mod_cast FreeGroup.norm_mk_le)

private lemma free2Tree_loxodromic_thin {γ : FreeGroup (Fin 2)} (hγ : γ ≠ 1)
    {d : ℝ} (_hd : 0 ≤ d) {x : free2Tree}
    (hx : x ∈ Metric.approxFixSingle (toIsometryEquiv free2Tree γ) d) :
    ∃ pos neg : Metric.GromovBoundary x,
      Tendsto (fun n : ℕ ↦ Metric.GromovCompactification.inl x ((γ ^ n) • x)) atTop
        (𝓝 (Metric.GromovCompactification.inr x pos)) ∧
      Tendsto (fun n : ℕ ↦ Metric.GromovCompactification.inl x ((γ⁻¹ ^ n) • x)) atTop
        (𝓝 (Metric.GromovCompactification.inr x neg)) ∧
      Metric.boundaryGromovProduct x pos neg ≤
        ENNReal.ofReal ((d - Metric.translationLength (toIsometryEquiv free2Tree γ)) / 2 + 8) := by
  have hlox := free2Tree_isLoxodromic_of_ne_one hγ
  have hpos := hlox.isGromovSeq_pow x; have hneg := hlox.inv.isGromovSeq_pow x
  refine ⟨Metric.GromovBoundary.mk _ hpos, Metric.GromovBoundary.mk _ hneg,
    Metric.tendsto_inl_mk hpos, Metric.tendsto_inl_mk hneg, ?_⟩
  have hbd := Metric.boundaryGromovProduct_le_seqPairLiminf_add
    free2Tree_isGromovHyperbolicWith_three hpos hneg
  obtain ⟨u, hu⟩ := SimpleGraph.exists_vertex_dist_le_half (Γ := free2Cayley) x
  let h := u⁻¹ * γ * u
  have hd_x : dist (γ • x) x ≤ d := by
    simpa [Metric.mem_approxFixSingle_iff, toIsometryEquiv_apply] using hx
  have hh_norm : (h.norm : ℝ) ≤ d + 1 := free2Tree_norm_conj_le hu hd_x
  have htl := free2Tree_translationLength_le_cycLen u γ
  have hlim : Metric.seqPairLiminf x (fun n : ℕ ↦ (γ ^ n) • x) (fun n : ℕ ↦ (γ⁻¹ ^ n) • x) ≤
      ENNReal.ofReal ((d - Metric.translationLength (toIsometryEquiv free2Tree γ)) / 2 + 2) := by
    rw [Metric.seqPairLiminf_def]; refine iSup_le fun N ↦ ?_
    let M := max N 1; have hMN : N ≤ M := le_max_left N 1
    have hM1 : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
    refine iInf_le_of_le M (iInf_le_of_le hMN (iInf_le_of_le M (iInf_le_of_le hMN ?_)))
    apply ENNReal.ofReal_le_ofReal
    have hu1 : dist (vtx (γ ^ M * u)) ((γ ^ M) • x) ≤ 1 / 2 := by
      rw [← smul_vtx, dist_smul]; exact hu
    have hu2 : dist (vtx (γ⁻¹ ^ M * u)) ((γ⁻¹ ^ M) • x) ≤ 1 / 2 := by
      rw [← smul_vtx, dist_smul]; exact hu
    have hgp := free2Tree_gromovProduct_approx hu hu1 hu2
    rw [abs_le, free2Tree_gromovProduct_vertex] at hgp
    have hgp_vert : (List.commonPrefixLength (u⁻¹ * (γ ^ M * u)).toWord
          (u⁻¹ * (γ⁻¹ ^ M * u)).toWord : ℝ) =
        ((FreeGroup.reduceCyclically.conjugator h.toWord).length : ℝ) := by
      have hconj_pow : ∀ (x : FreeGroup (Fin 2)) (k : ℕ), u⁻¹ * (x ^ k * u) = (u⁻¹ * x * u) ^ k :=
        fun x k ↦ by
          induction k with | zero => simp | succ k ih => rw [pow_succ, pow_succ, ← ih]; group
      rw [hconj_pow γ M, show u⁻¹ * (γ⁻¹ ^ M * u) = (h ^ M)⁻¹ by
        rw [hconj_pow γ⁻¹ M, ← inv_pow]; congr 1; dsimp only [h]; group]
      have hnorm := FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength (h ^ M) (h ^ M)⁻¹
      rw [show (h ^ M)⁻¹ * (h ^ M)⁻¹ = (h ^ (M + M))⁻¹ by rw [pow_add, mul_inv_rev],
        FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq] at hnorm
      have hpowM := FreeGroup.norm_pow_eq h hM1
      have hpow2M := FreeGroup.norm_pow_eq h (by omega : 0 < M + M); rw [add_mul] at hpow2M
      exact_mod_cast (by omega : (List.commonPrefixLength (h ^ M).toWord (h ^ M)⁻¹.toWord : ℤ) =
        ((FreeGroup.reduceCyclically.conjugator h.toWord).length : ℤ))
    have hconj1 : 2 * ((FreeGroup.reduceCyclically.conjugator h.toWord).length : ℝ) +
        ((FreeGroup.reduceCyclically h.toWord).length : ℝ) = (h.norm : ℝ) := by
      have := FreeGroup.norm_pow_eq h Nat.zero_lt_one; rw [pow_one, one_mul] at this
      exact_mod_cast this.symm
    linarith
  refine hbd.trans ((add_le_add hlim le_rfl).trans ?_)
  rw [show (ENNReal.ofReal (2 * 3) : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
    ← ENNReal.ofReal_add _ (by norm_num)]
  · ring_nf; rfl
  · have := (Metric.translationLength_le_dist (toIsometryEquiv free2Tree γ) x).trans
      (by simpa [toIsometryEquiv_apply, dist_comm] using hd_x)
    linarith

private theorem free2Tree_isTauBootstrap :
    IsTauBootstrap (1 / 9) (FreeGroup (Fin 2)) free2Tree where
  tau_mem := by norm_num
  isNonElementary := free2Tree_isNonElementaryAction; isCSA := IsFreeGroup.isCSA
  exists_delta := by
    refine ⟨8, by norm_num, free2Tree_isGromovHyperbolicWith_three.mono (by norm_num),
      free2_nuInvariant_eq_one,
      free2_globalAcylindricityParam_le_five.trans (ENNReal.ofReal_le_ofReal (by norm_num)), ?_, ?_⟩
    · rw [_root_.MulAction.injectivityRadius_def]
      refine le_iInf fun g ↦ le_iInf fun hg ↦ le_iInf fun o ↦ ?_
      have hg1 : g ≠ 1 := by rintro rfl; exact _root_.MulAction.not_isLoxodromic_one hg
      exact (ENNReal.ofReal_le_ofReal (by norm_num : (1 / 9 : ℝ) * 8 ≤ 1)).trans
        (ENNReal.ofReal_le_ofReal (free2Tree_one_le_stableTranslationLength o hg1))
    · exact fun γ hγ ↦ Or.inr ⟨free2Tree_isLoxodromic_of_ne_one hγ,
        fun _ hd _ hx ↦ free2Tree_loxodromic_thin hγ hd hx⟩
  elementary_dichotomy H hel _ :=
    ⟨free2_isCyclic_of_isElementary H hel, fun _ _ hh ↦ free2Tree_isLoxodromic_of_ne_one hh⟩

private theorem free2Tree_isBootstrapForExponent (n : ℕ) :
    IsBootstrapForExponent (1 / 9) n (FreeGroup (Fin 2)) free2Tree where
  toIsTauBootstrap := free2Tree_isTauBootstrap
  elliptic_order_dvd γ hγ := by
    rcases eq_or_ne γ 1 with rfl | hne
    · exact ⟨IsOfFinOrder.one, by simp⟩
    · obtain ⟨o, _⟩ := free2Tree_isLoxodromic_of_ne_one hne
      have h0 := Metric.IsEllipticIsometry.isometryStableTranslationLength_eq_zero hγ o
      have hpow : ∀ (k : ℕ) (z : free2Tree), (toIsometryEquiv free2Tree γ ^ k) z = (γ ^ k) • z :=
        fun k z ↦ by induction k generalizing z with | zero => simp | succ k ih =>
          rw [pow_succ, IsometryEquiv.mul_apply]; simp [ih, pow_succ, mul_smul]
      simp only [Metric.isometryStableTranslationLength_def, hpow] at h0
      rw [← _root_.MulAction.stableTranslationLength_def] at h0; linarith

private theorem free2Tree_inPreferredClass_empty (C : ℝ) :
    InPreferredClass 8 C (FreeGroup (Fin 2)) free2Tree
      ⟨∅, max 0 (C * 8), le_max_left _ _, fun _ _ hc ↦ hc.elim, fun _ hc ↦ hc.elim⟩ where
  delta_pos := by norm_num
  isGromovHyperbolicWith := free2Tree_isGromovHyperbolicWith_three.mono (by norm_num)
  isCSA := IsFreeGroup.isCSA; radius_ge := le_max_right _ _; nu_eq_one := free2_nuInvariant_eq_one
  globalAcylindricity_le :=
    free2_globalAcylindricityParam_le_five.trans (ENNReal.ofReal_le_ofReal (by norm_num))
  elementary_elusive_or_cyclic H hel := Or.inr (free2_isCyclic_of_isElementary H hel)
  elusive_elliptic_thin γ hγ hel := (hel (Or.inl (free2Tree_isLoxodromic_of_ne_one hγ))).elim
  conical_thin_at _ hc := hc.elim; conical_angle_cocycle _ hc := hc.elim
  loxodromic_thin γ hγ _ hd _ hx := free2Tree_loxodromic_thin
    (by rintro rfl; exact _root_.MulAction.not_isLoxodromic_one hγ) hd hx
  radial_proj _ hc := hc.elim

example : ¬ IsConical ℝ ({(0 : ℝ)} : Set ℝ) (1 : ℤˣ) := not_isConical_one ℝ {(0 : ℝ)}

example : IsConical ℝ ({(0 : ℝ)} : Set ℝ) (-1 : ℤˣ) := by
  refine ⟨by decide, 0, ⟨Set.mem_singleton 0, by simp⟩, fun c ⟨hc, _⟩ ↦ hc⟩

end PrivateWitnesses

end MulAction

end PaperLib
