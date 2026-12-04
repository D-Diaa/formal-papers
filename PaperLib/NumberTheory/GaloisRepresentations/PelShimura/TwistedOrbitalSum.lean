module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group

/-!
# Twisted Orbital Sums and Finite Hecke Convolution

This module develops the finite-group algebraic theory of orbital integrals,
$\sigma$-twisted orbital integrals, $\sigma$-twisted centralizer subgroups, Hecke convolution
kernels, and away-from-$p$ / at-$p$ factored PEL orbital functionals underlying the point-counting
stabilization of R. E. Kottwitz (1992), *J. Amer. Math. Soc.* 5, 373--444, and S. W. Shin (2011),
*Ann. of Math.* (2) 173, 1645--1741.

## Main declarations

- `NumberTheory.KottwitzShinTrace.orbitalIntegral`,
  `NumberTheory.KottwitzShinTrace.normalizedOrbitalIntegral`,
  `NumberTheory.KottwitzShinTrace.twistedOrbitalIntegral`,
  `NumberTheory.KottwitzShinTrace.normalizedTwistedOrbitalIntegral`,
  `NumberTheory.KottwitzShinTrace.IsSigmaConj`: finite-quotient orbital and $\sigma$-twisted
  orbital integrals together with $\sigma$-conjugacy.
- `NumberTheory.KottwitzShinTrace.orbitalIntegral_conj`,
  `NumberTheory.KottwitzShinTrace.twistedOrbitalIntegral_sigmaConj`,
  `NumberTheory.KottwitzShinTrace.orbitalIntegral_eq_of_isConj`,
  `NumberTheory.KottwitzShinTrace.twistedOrbitalIntegral_eq_of_isSigmaConj`: invariance of orbital
  and $\sigma$-twisted orbital integrals along conjugacy and $\sigma$-conjugacy orbits.
- `NumberTheory.KottwitzShinTrace.twistedCentralizer`,
  `NumberTheory.KottwitzShinTrace.twistedCentralizerSigmaConjEquiv`,
  `NumberTheory.KottwitzShinTrace.cosetIndicator`,
  `NumberTheory.KottwitzShinTrace.conjClassIndicator`,
  `NumberTheory.KottwitzShinTrace.twistedOrbitalIntegral_cosetIndicator`,
  `NumberTheory.KottwitzShinTrace.orbitalIntegral_conjClassIndicator`: $\sigma$-twisted centralizer
  subgroups, transport under $\sigma$-conjugation, and exact indicator evaluations.
- `NumberTheory.KottwitzShinTrace.heckeConv`, `NumberTheory.KottwitzShinTrace.heckeUnit`,
  `NumberTheory.KottwitzShinTrace.heckeConv_assoc`,
  `NumberTheory.KottwitzShinTrace.heckeConv_comm_of_isConjInvariant`,
  `NumberTheory.KottwitzShinTrace.orbitalIntegral_heckeConv_comm`,
  `NumberTheory.KottwitzShinTrace.orbitalIntegral_commutator_sub_eq_zero`: finite Hecke convolution
  algebra, commutativity on class functions, and unconditional cocenter vanishing of orbital
  integrals on convolution commutators.
- `NumberTheory.KottwitzShinTrace.PelOrbitalFactor`,
  `NumberTheory.KottwitzShinTrace.PelOrbitalFactor.eval`,
  `NumberTheory.KottwitzShinTrace.PelOrbitalFactor.eval_conj_sigmaConj`,
  `NumberTheory.KottwitzShinTrace.symmThreeOrbitalFactor`,
  `NumberTheory.KottwitzShinTrace.swapProductOrbitalFactor`: factored away-from-$p$ / at-$p$ PEL
  orbital kernels and concrete evaluations on $S_3$ and coordinate-swap $S_2 \times S_2$.
- `NumberTheory.KottwitzShinTrace.exists_nonConj_orbitalIntegral_ne`,
  `NumberTheory.KottwitzShinTrace.exists_heckeConv_ne_comm`,
  `NumberTheory.KottwitzShinTrace.exists_untwistedConj_twistedOrbitalIntegral_ne`: sharpness
  counterexamples for non-conjugate orbital separation, non-commutativity of Hecke convolution off
  the center, and failure of untwisted conjugation invariance for $\sigma \neq \mathrm{id}$.
-/

@[expose] public section

namespace NumberTheory.KottwitzShinTrace

/-! ### Compact-Open Quotient Orbital Integrals and $\sigma$-Twisted Orbital Integrals -/

/-- Unnormalized finite-group orbital integral $\sum_{x \in G} f(x^{-1} \gamma x)$ of a
complex-valued test function $f : G \to \mathbb{C}$ at $\gamma \in G$. -/
noncomputable def orbitalIntegral {G : Type*} [Group G] [Fintype G]
    (f : G → ℂ) (γ : G) : ℂ :=
  ∑ x : G, f (x⁻¹ * γ * x)

/-- Volume-normalized finite-group orbital integral $\mathrm{vol}(K)^{-1} \sum_{x \in G}
f(x^{-1} \gamma x)$ associated to an open compact level volume `volK`. -/
noncomputable def normalizedOrbitalIntegral {G : Type*} [Group G] [Fintype G]
    (volK : ℂ) (f : G → ℂ) (γ : G) : ℂ :=
  volK⁻¹ * orbitalIntegral f γ

/-- Two elements $\delta_1, \delta_2 \in H$ are $\sigma$-conjugate under a group endomorphism
$\sigma : H \to^* H$ if $g^{-1} \delta_1 \sigma(g) = \delta_2$ for some $g \in H$. -/
def IsSigmaConj {H : Type*} [Group H] (σ : H →* H) (δ₁ δ₂ : H) : Prop :=
  ∃ g : H, g⁻¹ * δ₁ * σ g = δ₂

/-- Unnormalized $\sigma$-twisted orbital integral $\sum_{y \in H} \phi(y^{-1} \delta \sigma(y))$
with respect to a group endomorphism $\sigma : H \to^* H$. -/
noncomputable def twistedOrbitalIntegral {H : Type*} [Group H] [Fintype H]
    (σ : H →* H) (φ : H → ℂ) (δ : H) : ℂ :=
  ∑ y : H, φ (y⁻¹ * δ * σ y)

/-- Volume-normalized $\sigma$-twisted orbital integral
$\mathrm{vol}(K_p)^{-1} \sum_{y \in H} \phi(y^{-1} \delta \sigma(y))$. -/
noncomputable def normalizedTwistedOrbitalIntegral {H : Type*} [Group H] [Fintype H]
    (volKp : ℂ) (σ : H →* H) (φ : H → ℂ) (δ : H) : ℂ :=
  volKp⁻¹ * twistedOrbitalIntegral σ φ δ

/-- Evaluation of `orbitalIntegral` on the zero test function vanishes identically. -/
@[scoped simp]
theorem orbitalIntegral_zero {G : Type*} [Group G] [Fintype G] (γ : G) :
    orbitalIntegral (0 : G → ℂ) γ = 0 := by
  simp [orbitalIntegral]

/-- Evaluation of `twistedOrbitalIntegral` on the zero test function vanishes identically. -/
@[scoped simp]
theorem twistedOrbitalIntegral_zero {H : Type*} [Group H] [Fintype H]
    (σ : H →* H) (δ : H) :
    twistedOrbitalIntegral σ (0 : H → ℂ) δ = 0 := by
  simp [twistedOrbitalIntegral]

/-- At the group identity $1 \in G$, `orbitalIntegral f 1` equals $|G| \cdot f(1)$. -/
@[scoped simp]
theorem orbitalIntegral_one {G : Type*} [Group G] [Fintype G] (f : G → ℂ) :
    orbitalIntegral f 1 = (Fintype.card G : ℂ) * f 1 := by
  simp [orbitalIntegral]

/-- Specializing $\sigma$ to `MonoidHom.id H` recovers the untwisted `orbitalIntegral`. -/
@[scoped simp]
theorem twistedOrbitalIntegral_id {H : Type*} [Group H] [Fintype H]
    (φ : H → ℂ) (γ : H) :
    twistedOrbitalIntegral (MonoidHom.id H) φ γ = orbitalIntegral φ γ :=
  rfl

/-- Specializing $\sigma$ to `MonoidHom.id H` in `normalizedTwistedOrbitalIntegral` recovers
`normalizedOrbitalIntegral`. -/
@[scoped simp]
theorem normalizedTwistedOrbitalIntegral_id {H : Type*} [Group H] [Fintype H]
    (volK : ℂ) (φ : H → ℂ) (γ : H) :
    normalizedTwistedOrbitalIntegral volK (MonoidHom.id H) φ γ =
      normalizedOrbitalIntegral volK φ γ :=
  rfl

/-- Reflexivity of $\sigma$-conjugacy. -/
theorem IsSigmaConj.refl {H : Type*} [Group H] (σ : H →* H) (δ : H) :
    IsSigmaConj σ δ δ :=
  ⟨1, by simp⟩

/-- Symmetry of $\sigma$-conjugacy for any group endomorphism $\sigma : H \to^* H$. -/
theorem IsSigmaConj.symm {H : Type*} [Group H] {σ : H →* H} {δ₁ δ₂ : H}
    (h : IsSigmaConj σ δ₁ δ₂) : IsSigmaConj σ δ₂ δ₁ := by
  rcases h with ⟨g, rfl⟩
  refine ⟨g⁻¹, ?_⟩
  rw [inv_inv, map_inv]
  group

/-- Transitivity of $\sigma$-conjugacy for any group endomorphism $\sigma : H \to^* H$. -/
theorem IsSigmaConj.trans {H : Type*} [Group H] {σ : H →* H} {δ₁ δ₂ δ₃ : H}
    (h₁₂ : IsSigmaConj σ δ₁ δ₂) (h₂₃ : IsSigmaConj σ δ₂ δ₃) :
    IsSigmaConj σ δ₁ δ₃ := by
  rcases h₁₂ with ⟨g₁, rfl⟩
  rcases h₂₃ with ⟨g₂, rfl⟩
  refine ⟨g₁ * g₂, ?_⟩
  rw [mul_inv_rev, map_mul]
  group

/-- Additivity of `orbitalIntegral` in the test function. -/
theorem orbitalIntegral_add {G : Type*} [Group G] [Fintype G]
    (f₁ f₂ : G → ℂ) (γ : G) :
    orbitalIntegral (f₁ + f₂) γ = orbitalIntegral f₁ γ + orbitalIntegral f₂ γ := by
  simp [orbitalIntegral, Finset.sum_add_distrib]

/-- Subtraction linearity of `orbitalIntegral` in the test function. -/
theorem orbitalIntegral_sub {G : Type*} [Group G] [Fintype G]
    (f₁ f₂ : G → ℂ) (γ : G) :
    orbitalIntegral (f₁ - f₂) γ = orbitalIntegral f₁ γ - orbitalIntegral f₂ γ := by
  simp [orbitalIntegral, Finset.sum_sub_distrib]

/-- Complex scalar homogeneity of `orbitalIntegral` in the test function. -/
theorem orbitalIntegral_smul {G : Type*} [Group G] [Fintype G]
    (c : ℂ) (f : G → ℂ) (γ : G) :
    orbitalIntegral (c • f) γ = c * orbitalIntegral f γ := by
  simp [orbitalIntegral, Finset.mul_sum]

/-- Additivity of `twistedOrbitalIntegral` in the test function. -/
theorem twistedOrbitalIntegral_add {H : Type*} [Group H] [Fintype H]
    (σ : H →* H) (φ₁ φ₂ : H → ℂ) (δ : H) :
    twistedOrbitalIntegral σ (φ₁ + φ₂) δ =
      twistedOrbitalIntegral σ φ₁ δ + twistedOrbitalIntegral σ φ₂ δ := by
  simp [twistedOrbitalIntegral, Finset.sum_add_distrib]

/-- Subtraction linearity of `twistedOrbitalIntegral` in the test function. -/
theorem twistedOrbitalIntegral_sub {H : Type*} [Group H] [Fintype H]
    (σ : H →* H) (φ₁ φ₂ : H → ℂ) (δ : H) :
    twistedOrbitalIntegral σ (φ₁ - φ₂) δ =
      twistedOrbitalIntegral σ φ₁ δ - twistedOrbitalIntegral σ φ₂ δ := by
  simp [twistedOrbitalIntegral, Finset.sum_sub_distrib]

/-- Complex scalar homogeneity of `twistedOrbitalIntegral` in the test function. -/
theorem twistedOrbitalIntegral_smul {H : Type*} [Group H] [Fintype H]
    (σ : H →* H) (c : ℂ) (φ : H → ℂ) (δ : H) :
    twistedOrbitalIntegral σ (c • φ) δ = c * twistedOrbitalIntegral σ φ δ := by
  simp [twistedOrbitalIntegral, Finset.mul_sum]

/-- Conjugation invariance of `orbitalIntegral`: $\mathrm{Orb}(f, h^{-1} \gamma h) =
\mathrm{Orb}(f, \gamma)$. -/
theorem orbitalIntegral_conj {G : Type*} [Group G] [Fintype G]
    (f : G → ℂ) (γ h : G) :
    orbitalIntegral f (h⁻¹ * γ * h) = orbitalIntegral f γ := by
  calc
    orbitalIntegral f (h⁻¹ * γ * h)
        = ∑ x : G, f ((Equiv.mulLeft h x)⁻¹ * γ * Equiv.mulLeft h x) := by
          unfold orbitalIntegral
          refine Finset.sum_congr rfl fun x _ => ?_
          have hmul : x⁻¹ * (h⁻¹ * γ * h) * x =
              (Equiv.mulLeft h x)⁻¹ * γ * Equiv.mulLeft h x := by
            change x⁻¹ * (h⁻¹ * γ * h) * x = (h * x)⁻¹ * γ * (h * x)
            group
          exact congrArg f hmul
    _ = orbitalIntegral f γ :=
          Equiv.sum_comp (Equiv.mulLeft h) (fun z => f (z⁻¹ * γ * z))

/-- `orbitalIntegral` is constant across any conjugacy class in $G$. -/
theorem orbitalIntegral_eq_of_isConj {G : Type*} [Group G] [Fintype G]
    {γ₁ γ₂ : G} (h : IsConj γ₁ γ₂) (f : G → ℂ) :
    orbitalIntegral f γ₁ = orbitalIntegral f γ₂ := by
  rcases isConj_iff.mp h with ⟨c, rfl⟩
  have hrew : c * γ₁ * c⁻¹ = (c⁻¹)⁻¹ * γ₁ * c⁻¹ := by group
  rw [hrew, orbitalIntegral_conj]

/-- $\sigma$-conjugation invariance of `twistedOrbitalIntegral`:
$\mathrm{TOrb}_\sigma(\phi, g^{-1} \delta \sigma(g)) = \mathrm{TOrb}_\sigma(\phi, \delta)$. -/
theorem twistedOrbitalIntegral_sigmaConj {H : Type*} [Group H] [Fintype H]
    (σ : H →* H) (φ : H → ℂ) (δ g : H) :
    twistedOrbitalIntegral σ φ (g⁻¹ * δ * σ g) = twistedOrbitalIntegral σ φ δ := by
  calc
    twistedOrbitalIntegral σ φ (g⁻¹ * δ * σ g)
        = ∑ y : H, φ ((Equiv.mulLeft g y)⁻¹ * δ * σ (Equiv.mulLeft g y)) := by
          unfold twistedOrbitalIntegral
          refine Finset.sum_congr rfl fun y _ => ?_
          have hmul : y⁻¹ * (g⁻¹ * δ * σ g) * σ y =
              (Equiv.mulLeft g y)⁻¹ * δ * σ (Equiv.mulLeft g y) := by
            change y⁻¹ * (g⁻¹ * δ * σ g) * σ y = (g * y)⁻¹ * δ * σ (g * y)
            rw [map_mul]
            group
          exact congrArg φ hmul
    _ = twistedOrbitalIntegral σ φ δ :=
          Equiv.sum_comp (Equiv.mulLeft g) (fun z => φ (z⁻¹ * δ * σ z))

/-- `twistedOrbitalIntegral` is constant across any $\sigma$-conjugacy class in $H$. -/
theorem twistedOrbitalIntegral_eq_of_isSigmaConj {H : Type*} [Group H] [Fintype H]
    {σ : H →* H} {δ₁ δ₂ : H} (h : IsSigmaConj σ δ₁ δ₂) (φ : H → ℂ) :
    twistedOrbitalIntegral σ φ δ₁ = twistedOrbitalIntegral σ φ δ₂ := by
  rcases h with ⟨g, rfl⟩
  exact (twistedOrbitalIntegral_sigmaConj σ φ δ₁ g).symm

/-! ### $\sigma$-Twisted Centralizers and Indicator Test Function Evaluations -/

/-- The $\sigma$-twisted centralizer subgroup $I_\sigma(\delta) = \{y \in H \mid
y^{-1} \delta \sigma(y) = \delta\}$. -/
def twistedCentralizer {H : Type*} [Group H] (σ : H →* H) (δ : H) : Subgroup H where
  carrier := { y : H | y⁻¹ * δ * σ y = δ }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a * b)⁻¹ * δ * σ (a * b) = δ
    have ha' : a⁻¹ * δ * σ a = δ := ha
    have hb' : b⁻¹ * δ * σ b = δ := hb
    calc
      (a * b)⁻¹ * δ * σ (a * b) = b⁻¹ * (a⁻¹ * δ * σ a) * σ b := by
        rw [mul_inv_rev, map_mul]
        group
      _ = b⁻¹ * δ * σ b := by rw [ha']
      _ = δ := hb'
  inv_mem' {a} ha := by
    change (a⁻¹)⁻¹ * δ * σ a⁻¹ = δ
    have ha' : a⁻¹ * δ * σ a = δ := ha
    have hcancel : a * (a⁻¹ * δ * σ a) * (σ a)⁻¹ = δ := by group
    rw [ha'] at hcancel
    rw [inv_inv, map_inv]
    exact hcancel

/-- Twisted commutation criterion: $y \in I_\sigma(\delta) \iff \delta \sigma(y) = y \delta$. -/
theorem mem_twistedCentralizer_iff_comm {H : Type*} [Group H]
    (σ : H →* H) (δ y : H) :
    y ∈ twistedCentralizer σ δ ↔ δ * σ y = y * δ := by
  change y⁻¹ * δ * σ y = δ ↔ δ * σ y = y * δ
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]

/-- At `MonoidHom.id H`, `twistedCentralizer` coincides with the ordinary centralizer
`Subgroup.centralizer {γ}`. -/
theorem twistedCentralizer_id_eq_centralizer {H : Type*} [Group H] (γ : H) :
    twistedCentralizer (MonoidHom.id H) γ = Subgroup.centralizer ({γ} : Set H) := by
  ext y
  rw [mem_twistedCentralizer_iff_comm, Subgroup.mem_centralizer_iff]
  simp

/-- Conjugation by $g$ yields a canonical group isomorphism
$I_\sigma(g^{-1} \delta \sigma(g)) \simeq^* I_\sigma(\delta)$. -/
def twistedCentralizerSigmaConjEquiv {H : Type*} [Group H]
    (σ : H →* H) (δ g : H) :
    twistedCentralizer σ (g⁻¹ * δ * σ g) ≃* twistedCentralizer σ δ where
  toFun y := ⟨g * (y : H) * g⁻¹, by
    change (g * (y : H) * g⁻¹)⁻¹ * δ * σ (g * (y : H) * g⁻¹) = δ
    have hy : (y : H)⁻¹ * (g⁻¹ * δ * σ g) * σ (y : H) = g⁻¹ * δ * σ g := y.2
    calc
      (g * (y : H) * g⁻¹)⁻¹ * δ * σ (g * (y : H) * g⁻¹)
          = g * ((y : H)⁻¹ * (g⁻¹ * δ * σ g) * σ (y : H)) * (σ g)⁻¹ := by
            simp only [map_mul, map_inv]
            group
      _ = g * (g⁻¹ * δ * σ g) * (σ g)⁻¹ := by rw [hy]
      _ = δ := by group⟩
  invFun z := ⟨g⁻¹ * (z : H) * g, by
    change (g⁻¹ * (z : H) * g)⁻¹ * (g⁻¹ * δ * σ g) * σ (g⁻¹ * (z : H) * g) =
      g⁻¹ * δ * σ g
    have hz : (z : H)⁻¹ * δ * σ (z : H) = δ := z.2
    calc
      (g⁻¹ * (z : H) * g)⁻¹ * (g⁻¹ * δ * σ g) * σ (g⁻¹ * (z : H) * g)
          = g⁻¹ * ((z : H)⁻¹ * δ * σ (z : H)) * σ g := by
            simp only [map_mul, map_inv]
            group
      _ = g⁻¹ * δ * σ g := by rw [hz]⟩
  left_inv y := by
    ext
    group
  right_inv z := by
    ext
    group
  map_mul' y₁ y₂ := by
    ext
    change g * ((y₁ : H) * (y₂ : H)) * g⁻¹ =
      (g * (y₁ : H) * g⁻¹) * (g * (y₂ : H) * g⁻¹)
    group

/-- Cardinality of `twistedCentralizer` is invariant under $\sigma$-conjugation. -/
theorem card_twistedCentralizer_sigmaConj {H : Type*} [Group H]
    (σ : H →* H) (δ g : H) :
    Nat.card (twistedCentralizer σ (g⁻¹ * δ * σ g)) =
      Nat.card (twistedCentralizer σ δ) :=
  Nat.card_congr (twistedCentralizerSigmaConjEquiv σ δ g).toEquiv

/-- Indicator test function $\mathbf{1}_{\delta_0} : H \to \mathbb{C}$ taking value $1$ at
$\delta_0$ and $0$ elsewhere. -/
noncomputable def cosetIndicator {H : Type*} [DecidableEq H] (δ₀ : H) (x : H) : ℂ :=
  if x = δ₀ then 1 else 0

/-- `cosetIndicator δ₀` evaluates to $1$ at $\delta_0$. -/
@[scoped simp]
theorem cosetIndicator_self {H : Type*} [DecidableEq H] (δ₀ : H) :
    cosetIndicator δ₀ δ₀ = 1 :=
  ite_eq_left rfl

/-- `cosetIndicator δ₀` evaluates to $0$ away from $\delta_0$. -/
theorem cosetIndicator_eq_zero_of_ne {H : Type*} [DecidableEq H] {δ₀ x : H}
    (h : x ≠ δ₀) : cosetIndicator δ₀ x = 0 :=
  ite_eq_right h

/-- `twistedOrbitalIntegral` of `cosetIndicator δ₀` equals the cardinality of the fiber
$\{y \in H \mid y^{-1} \delta \sigma(y) = \delta_0\}$. -/
theorem twistedOrbitalIntegral_cosetIndicator_eq_card_filter
    {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (σ : H →* H) (δ₀ δ : H) :
    twistedOrbitalIntegral σ (cosetIndicator δ₀) δ =
      ((Finset.univ.filter fun y : H => y⁻¹ * δ * σ y = δ₀).card : ℂ) := by
  unfold twistedOrbitalIntegral cosetIndicator
  simp [Finset.sum_boole]

/-- When $\delta$ is $\sigma$-conjugate to $\delta_0$, the $\sigma$-twisted orbital integral of
`cosetIndicator δ₀` at $\delta$ equals $|I_\sigma(\delta)|$. -/
theorem twistedOrbitalIntegral_cosetIndicator_of_exists
    {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (σ : H →* H) {δ₀ δ : H} (h : ∃ g : H, g⁻¹ * δ * σ g = δ₀) :
    twistedOrbitalIntegral σ (cosetIndicator δ₀) δ =
      (Nat.card (twistedCentralizer σ δ) : ℂ) := by
  rcases h with ⟨g₀, hg₀⟩
  rw [twistedOrbitalIntegral_cosetIndicator_eq_card_filter]
  let fiberEquiv : twistedCentralizer σ δ ≃ { y : H // y⁻¹ * δ * σ y = δ₀ } :=
    { toFun := fun z => ⟨(z : H) * g₀, by
        have hz : (z : H)⁻¹ * δ * σ (z : H) = δ := z.2
        calc
          ((z : H) * g₀)⁻¹ * δ * σ ((z : H) * g₀)
              = g₀⁻¹ * ((z : H)⁻¹ * δ * σ (z : H)) * σ g₀ := by
                rw [mul_inv_rev, map_mul]
                group
          _ = g₀⁻¹ * δ * σ g₀ := by rw [hz]
          _ = δ₀ := hg₀⟩
      invFun := fun y => ⟨(y : H) * g₀⁻¹, by
        change ((y : H) * g₀⁻¹)⁻¹ * δ * σ ((y : H) * g₀⁻¹) = δ
        have hy : (y : H)⁻¹ * δ * σ (y : H) = δ₀ := y.2
        calc
          ((y : H) * g₀⁻¹)⁻¹ * δ * σ ((y : H) * g₀⁻¹)
              = g₀ * ((y : H)⁻¹ * δ * σ (y : H)) * (σ g₀)⁻¹ := by
                rw [mul_inv_rev, inv_inv, map_mul, map_inv]
                group
          _ = g₀ * (g₀⁻¹ * δ * σ g₀) * (σ g₀)⁻¹ := by rw [hy, ← hg₀]
          _ = δ := by group⟩
      left_inv := fun z => by
        ext
        simp
      right_inv := fun y => by
        ext
        simp }
  have hcard :
      Nat.card (twistedCentralizer σ δ) =
        (Finset.univ.filter fun y : H => y⁻¹ * δ * σ y = δ₀).card := by
    calc
      Nat.card (twistedCentralizer σ δ)
          = Nat.card { y : H // y⁻¹ * δ * σ y = δ₀ } := Nat.card_congr fiberEquiv
      _ = Fintype.card { y : H // y⁻¹ * δ * σ y = δ₀ } := Nat.card_eq_fintype_card
      _ = (Finset.univ.filter fun y : H => y⁻¹ * δ * σ y = δ₀).card :=
            Fintype.card_subtype _
  exact congrArg (Nat.cast : ℕ → ℂ) hcard.symm

/-- When $\delta$ is not $\sigma$-conjugate to $\delta_0$, the $\sigma$-twisted orbital integral
of `cosetIndicator δ₀` at $\delta$ vanishes. -/
theorem twistedOrbitalIntegral_cosetIndicator_of_not_exists
    {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (σ : H →* H) {δ₀ δ : H} (h : ¬ ∃ g : H, g⁻¹ * δ * σ g = δ₀) :
    twistedOrbitalIntegral σ (cosetIndicator δ₀) δ = 0 := by
  unfold twistedOrbitalIntegral cosetIndicator
  refine Finset.sum_eq_zero fun y _ => ?_
  exact ite_eq_right fun hy => h ⟨y, hy⟩

/-- Exact evaluation of `twistedOrbitalIntegral` on `cosetIndicator δ₀` in terms of
`twistedCentralizer` cardinality. -/
theorem twistedOrbitalIntegral_cosetIndicator
    {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (σ : H →* H) (δ₀ δ : H) :
    twistedOrbitalIntegral σ (cosetIndicator δ₀) δ =
      if ∃ g : H, g⁻¹ * δ * σ g = δ₀ then
        (Nat.card (twistedCentralizer σ δ) : ℂ)
      else 0 := by
  by_cases h : ∃ g : H, g⁻¹ * δ * σ g = δ₀
  · rw [ite_eq_left h]
    exact twistedOrbitalIntegral_cosetIndicator_of_exists σ h
  · rw [ite_eq_right h]
    exact twistedOrbitalIntegral_cosetIndicator_of_not_exists σ h

/-- Indicator test function $\mathbf{1}_{[\gamma_0]} : G \to \mathbb{C}$ of the conjugacy class
of $\gamma_0 \in G$. -/
noncomputable def conjClassIndicator {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (γ₀ : G) (x : G) : ℂ :=
  if IsConj γ₀ x then 1 else 0

/-- Exact evaluation of `orbitalIntegral` on `conjClassIndicator γ₀`: equals $|G|$ on the
conjugacy class of $\gamma_0$ and $0$ outside it. -/
theorem orbitalIntegral_conjClassIndicator
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (γ₀ γ : G) :
    orbitalIntegral (conjClassIndicator γ₀) γ =
      if IsConj γ₀ γ then (Fintype.card G : ℂ) else 0 := by
  unfold orbitalIntegral conjClassIndicator
  have hcongr : ∀ x : G, IsConj γ₀ (x⁻¹ * γ * x) ↔ IsConj γ₀ γ := fun x => by
    have hx : IsConj γ (x⁻¹ * γ * x) := isConj_iff.mpr ⟨x⁻¹, by simp⟩
    exact ⟨fun h => h.trans hx.symm, fun h => h.trans hx⟩
  have hsum :
      (∑ x : G, if IsConj γ₀ (x⁻¹ * γ * x) then (1 : ℂ) else 0) =
        ∑ _x : G, if IsConj γ₀ γ then (1 : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    exact if_congr (hcongr x) rfl rfl
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  split_ifs
  · simp
  · simp

/-! ### Finite Hecke Convolution Algebra, Cocenter Vanishing, and PEL Orbital Factors -/

/-- Finite Hecke convolution $(f_1 * f_2)(x) = \sum_{y \in G} f_1(y) f_2(y^{-1} x)$ on
complex-valued functions over a finite group $G$. -/
noncomputable def heckeConv {G : Type*} [Group G] [Fintype G]
    (f₁ f₂ : G → ℂ) (x : G) : ℂ :=
  ∑ y : G, f₁ y * f₂ (y⁻¹ * x)

/-- Multiplicative identity kernel $\mathbf{1}_1$ of finite Hecke convolution `heckeConv`. -/
noncomputable def heckeUnit {G : Type*} [Group G] [DecidableEq G] : G → ℂ :=
  cosetIndicator 1

/-- `heckeUnit` evaluates to $1$ at $1 \in G$. -/
@[scoped simp]
theorem heckeUnit_one {G : Type*} [Group G] [DecidableEq G] :
    heckeUnit (1 : G) = 1 :=
  cosetIndicator_self 1

/-- Convolution of two single-element indicators satisfies
$\mathbf{1}_a * \mathbf{1}_b = \mathbf{1}_{a b}$. -/
theorem heckeConv_cosetIndicator {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (a b : G) :
    heckeConv (cosetIndicator a) (cosetIndicator b) = cosetIndicator (a * b) := by
  funext x
  unfold heckeConv cosetIndicator
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl, one_mul]
    have heq : (a⁻¹ * x = b) ↔ (x = a * b) := inv_mul_eq_iff_eq_mul
    exact if_congr heq rfl rfl
  · intro y _ hya
    rw [ite_eq_right hya, zero_mul]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

/-- Left identity law for `heckeConv`: $\mathbf{1}_1 * f = f$. -/
@[scoped simp]
theorem heckeConv_unit_left {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (f : G → ℂ) :
    heckeConv heckeUnit f = f := by
  funext x
  unfold heckeConv heckeUnit cosetIndicator
  rw [Finset.sum_eq_single 1]
  · simp
  · intro y _ hy
    rw [ite_eq_right hy, zero_mul]
  · intro h1
    exact False.elim (h1 (Finset.mem_univ 1))

/-- Right identity law for `heckeConv`: $f * \mathbf{1}_1 = f$. -/
@[scoped simp]
theorem heckeConv_unit_right {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (f : G → ℂ) :
    heckeConv f heckeUnit = f := by
  funext x
  unfold heckeConv heckeUnit cosetIndicator
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    have hne : y⁻¹ * x ≠ 1 := by
      intro h1
      exact hyx (inv_mul_eq_one.mp h1)
    rw [ite_eq_right hne, mul_zero]
  · intro hx
    exact False.elim (hx (Finset.mem_univ x))

/-- Associativity of finite Hecke convolution:
$(f_1 * f_2) * f_3 = f_1 * (f_2 * f_3)$. -/
theorem heckeConv_assoc {G : Type*} [Group G] [Fintype G]
    (f₁ f₂ f₃ : G → ℂ) :
    heckeConv (heckeConv f₁ f₂) f₃ = heckeConv f₁ (heckeConv f₂ f₃) := by
  funext x
  unfold heckeConv
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc
    (∑ z : G, f₁ y * f₂ (y⁻¹ * z) * f₃ (z⁻¹ * x))
        = ∑ w : G, f₁ y * f₂ (y⁻¹ * Equiv.mulLeft y w) *
            f₃ ((Equiv.mulLeft y w)⁻¹ * x) :=
          (Equiv.sum_comp (Equiv.mulLeft y)
            (fun z => f₁ y * f₂ (y⁻¹ * z) * f₃ (z⁻¹ * x))).symm
    _ = ∑ w : G, f₁ y * (f₂ w * f₃ (w⁻¹ * (y⁻¹ * x))) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          have h1 : y⁻¹ * Equiv.mulLeft y w = w := inv_mul_cancel_left y w
          have h2 : (Equiv.mulLeft y w)⁻¹ * x = w⁻¹ * (y⁻¹ * x) := by
            change (y * w)⁻¹ * x = w⁻¹ * (y⁻¹ * x)
            group
          rw [h1, h2, mul_assoc]

/-- Any conjugation-invariant test function (class function) commutes pointwise with every
element of the finite Hecke algebra under `heckeConv`. -/
theorem heckeConv_comm_of_isConjInvariant {G : Type*} [Group G] [Fintype G]
    {f₁ : G → ℂ} (hf₁ : ∀ g z : G, f₁ (g⁻¹ * z * g) = f₁ z) (f₂ : G → ℂ) :
    heckeConv f₁ f₂ = heckeConv f₂ f₁ := by
  funext x
  unfold heckeConv
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft x)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun u _ => ?_
  have he : e u = x * u⁻¹ := rfl
  have h1 : (e u)⁻¹ * x = u := by
    rw [he]
    group
  have h2 : f₁ (e u) = f₁ (u⁻¹ * x) := by
    rw [he]
    have hconj : (x⁻¹)⁻¹ * (u⁻¹ * x) * x⁻¹ = x * u⁻¹ := by group
    rw [← hconj, hf₁ x⁻¹ (u⁻¹ * x)]
  rw [h1, h2, mul_comm]

/-- Unconditional trace-commutativity of `orbitalIntegral` on `heckeConv`: for all
$f_1, f_2 : G \to \mathbb{C}$ and every $\gamma \in G$,
$\mathrm{Orb}(f_1 * f_2, \gamma) = \mathrm{Orb}(f_2 * f_1, \gamma)$. -/
theorem orbitalIntegral_heckeConv_comm {G : Type*} [Group G] [Fintype G]
    (f₁ f₂ : G → ℂ) (γ : G) :
    orbitalIntegral (heckeConv f₁ f₂) γ = orbitalIntegral (heckeConv f₂ f₁) γ := by
  unfold orbitalIntegral heckeConv
  calc
    (∑ x : G, ∑ y : G, f₁ y * f₂ (y⁻¹ * (x⁻¹ * γ * x)))
        = ∑ y : G, ∑ x : G, f₁ y * f₂ (y⁻¹ * (x⁻¹ * γ * x)) := Finset.sum_comm
    _ = ∑ y : G, ∑ w : G, f₁ y * f₂ (w⁻¹ * γ * w * y⁻¹) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Equiv.sum_comp (Equiv.mulRight y⁻¹)]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hmul : y⁻¹ * ((Equiv.mulRight y⁻¹ w)⁻¹ * γ * Equiv.mulRight y⁻¹ w) =
              w⁻¹ * γ * w * y⁻¹ := by
            change y⁻¹ * ((w * y⁻¹)⁻¹ * γ * (w * y⁻¹)) = w⁻¹ * γ * w * y⁻¹
            group
          rw [hmul]
    _ = ∑ w : G, ∑ y : G, f₁ y * f₂ (w⁻¹ * γ * w * y⁻¹) := Finset.sum_comm
    _ = ∑ w : G, ∑ u : G, f₂ u * f₁ (u⁻¹ * (w⁻¹ * γ * w)) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulRight (w⁻¹ * γ * w))
          rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun u _ => ?_
          have he : e u = u⁻¹ * (w⁻¹ * γ * w) := rfl
          have harg : w⁻¹ * γ * w * (e u)⁻¹ = u := by
            rw [he]
            group
          rw [harg, he, mul_comm]

/-- Cocenter vanishing: every orbital integral vanishes identically on the convolution commutator
$f_1 * f_2 - f_2 * f_1$ for arbitrary $f_1, f_2 : G \to \mathbb{C}$ and $\gamma \in G$. -/
theorem orbitalIntegral_commutator_sub_eq_zero {G : Type*} [Group G] [Fintype G]
    (f₁ f₂ : G → ℂ) (γ : G) :
    orbitalIntegral (heckeConv f₁ f₂ - heckeConv f₂ f₁) γ = 0 := by
  rw [orbitalIntegral_sub, orbitalIntegral_heckeConv_comm, sub_self]

/-- Factored away-from-$p$ and Frobenius-twisted at-$p$ orbital kernel appearing in the
Kottwitz--Shin stabilization of the PEL Shimura trace formula. -/
structure PelOrbitalFactor (G H : Type*) [Group G] [Fintype G] [Group H] [Fintype H] where
  /-- Open compact level volume away from $p$. -/
  volAwayP : ℂ
  /-- Non-vanishing of the away-from-$p$ level volume. -/
  volAwayP_ne_zero : volAwayP ≠ 0
  /-- Open compact parahoric/hyperspecial level volume at $p$. -/
  volAtP : ℂ
  /-- Non-vanishing of the at-$p$ level volume. -/
  volAtP_ne_zero : volAtP ≠ 0
  /-- Frobenius endomorphism $\sigma_p : H \to^* H$ at $p$. -/
  sigmaAtP : H →* H
  /-- Away-from-$p$ Hecke test function $f^p : G \to \mathbb{C}$. -/
  heckeAwayP : G → ℂ
  /-- At-$p$ twisted test function $\phi_p : H \to \mathbb{C}$. -/
  twistedTestAtP : H → ℂ

/-- Evaluates a `PelOrbitalFactor` with Kottwitz multiplicity weight `cWeight` at
$(\gamma, \delta) \in G \times H$ as $c \cdot O_\gamma(f^p) \cdot TO_{\delta \sigma_p}(\phi_p)$. -/
noncomputable def PelOrbitalFactor.eval
    {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (P : PelOrbitalFactor G H) (cWeight : ℂ) (γ : G) (δ : H) : ℂ :=
  cWeight * normalizedOrbitalIntegral P.volAwayP P.heckeAwayP γ *
    normalizedTwistedOrbitalIntegral P.volAtP P.sigmaAtP P.twistedTestAtP δ

/-- Product-volume factorization of `PelOrbitalFactor.eval` into unnormalized orbital sums and a
nonzero combined volume denominator `P.volAwayP * P.volAtP ≠ 0`. -/
theorem PelOrbitalFactor.eval_eq_div_prod
    {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (P : PelOrbitalFactor G H) (cWeight : ℂ) (γ : G) (δ : H) :
    P.eval cWeight γ δ =
      cWeight * (P.volAwayP * P.volAtP)⁻¹ *
        (orbitalIntegral P.heckeAwayP γ *
          twistedOrbitalIntegral P.sigmaAtP P.twistedTestAtP δ) ∧
      P.volAwayP * P.volAtP ≠ 0 := by
  refine ⟨?_, mul_ne_zero P.volAwayP_ne_zero P.volAtP_ne_zero⟩
  unfold PelOrbitalFactor.eval normalizedOrbitalIntegral normalizedTwistedOrbitalIntegral
  rw [mul_inv]
  ring

/-- Simultaneous $(G \times H)$ conjugation / $\sigma_p$-conjugation invariance of
`PelOrbitalFactor.eval`. -/
theorem PelOrbitalFactor.eval_conj_sigmaConj
    {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (P : PelOrbitalFactor G H) (cWeight : ℂ) (γ h : G) (δ g : H) :
    P.eval cWeight (h⁻¹ * γ * h) (g⁻¹ * δ * P.sigmaAtP g) = P.eval cWeight γ δ := by
  unfold PelOrbitalFactor.eval normalizedOrbitalIntegral normalizedTwistedOrbitalIntegral
  rw [orbitalIntegral_conj, twistedOrbitalIntegral_sigmaConj]

/-- Additivity of `PelOrbitalFactor.eval` in the away-from-$p$ Hecke test function. -/
theorem PelOrbitalFactor.eval_add_heckeAwayP
    {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (P : PelOrbitalFactor G H) (f₁ f₂ : G → ℂ) (cWeight : ℂ) (γ : G) (δ : H) :
    ({ P with heckeAwayP := f₁ + f₂ } : PelOrbitalFactor G H).eval cWeight γ δ =
      ({ P with heckeAwayP := f₁ } : PelOrbitalFactor G H).eval cWeight γ δ +
        ({ P with heckeAwayP := f₂ } : PelOrbitalFactor G H).eval cWeight γ δ := by
  unfold PelOrbitalFactor.eval normalizedOrbitalIntegral
  simp only [orbitalIntegral_add]
  ring

/-- Complex scalar homogeneity of `PelOrbitalFactor.eval` in `heckeAwayP`. -/
theorem PelOrbitalFactor.eval_smul_heckeAwayP
    {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (P : PelOrbitalFactor G H) (a : ℂ) (f : G → ℂ) (cWeight : ℂ) (γ : G) (δ : H) :
    ({ P with heckeAwayP := a • f } : PelOrbitalFactor G H).eval cWeight γ δ =
      a * ({ P with heckeAwayP := f } : PelOrbitalFactor G H).eval cWeight γ δ := by
  unfold PelOrbitalFactor.eval normalizedOrbitalIntegral
  simp only [orbitalIntegral_smul]
  ring

/-- Additivity of `PelOrbitalFactor.eval` in the at-$p$ twisted test function. -/
theorem PelOrbitalFactor.eval_add_twistedTestAtP
    {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (P : PelOrbitalFactor G H) (φ₁ φ₂ : H → ℂ) (cWeight : ℂ) (γ : G) (δ : H) :
    ({ P with twistedTestAtP := φ₁ + φ₂ } : PelOrbitalFactor G H).eval cWeight γ δ =
      ({ P with twistedTestAtP := φ₁ } : PelOrbitalFactor G H).eval cWeight γ δ +
        ({ P with twistedTestAtP := φ₂ } : PelOrbitalFactor G H).eval cWeight γ δ := by
  unfold PelOrbitalFactor.eval normalizedTwistedOrbitalIntegral
  simp only [twistedOrbitalIntegral_add]
  ring

/-- Complex scalar homogeneity of `PelOrbitalFactor.eval` in `twistedTestAtP`. -/
theorem PelOrbitalFactor.eval_smul_twistedTestAtP
    {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (P : PelOrbitalFactor G H) (a : ℂ) (φ : H → ℂ) (cWeight : ℂ) (γ : G) (δ : H) :
    ({ P with twistedTestAtP := a • φ } : PelOrbitalFactor G H).eval cWeight γ δ =
      a * ({ P with twistedTestAtP := φ } : PelOrbitalFactor G H).eval cWeight γ δ := by
  unfold PelOrbitalFactor.eval normalizedTwistedOrbitalIntegral
  simp only [twistedOrbitalIntegral_smul]
  ring

/-- Commutativity of away-from-$p$ Hecke convolution inside `PelOrbitalFactor.eval`. -/
theorem PelOrbitalFactor.eval_heckeConv_comm
    {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (P : PelOrbitalFactor G H) (f₁ f₂ : G → ℂ) (cWeight : ℂ) (γ : G) (δ : H) :
    ({ P with heckeAwayP := heckeConv f₁ f₂ } : PelOrbitalFactor G H).eval cWeight γ δ =
      ({ P with heckeAwayP := heckeConv f₂ f₁ } : PelOrbitalFactor G H).eval cWeight γ δ := by
  unfold PelOrbitalFactor.eval normalizedOrbitalIntegral
  rw [orbitalIntegral_heckeConv_comm]

/-! ### Concrete Non-Abelian Producers on $S_3$ and Coordinate-Swap Product Groups -/

/-- Concrete `PelOrbitalFactor` on the non-abelian symmetric group
$S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$ supported on the transposition `Equiv.swap 0 1` with level
volumes `6` and `2`. -/
noncomputable def symmThreeOrbitalFactor :
    PelOrbitalFactor (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) where
  volAwayP := 6
  volAwayP_ne_zero := by norm_num
  volAtP := 2
  volAtP_ne_zero := by norm_num
  sigmaAtP := MonoidHom.id (Equiv.Perm (Fin 3))
  heckeAwayP := cosetIndicator (Equiv.swap 0 1)
  twistedTestAtP := cosetIndicator (Equiv.swap 0 1)

/-- In $S_3$, the orbital integral of `cosetIndicator (Equiv.swap 0 1)` at `Equiv.swap 0 1`
equals $2 = |Z_{S_3}((0\,1))|$. -/
theorem orbitalIntegral_symmThree_swap :
    orbitalIntegral
      (cosetIndicator (Equiv.swap (0 : Fin 3) 1))
      (Equiv.swap (0 : Fin 3) 1) = 2 := by
  rw [← twistedOrbitalIntegral_id, twistedOrbitalIntegral_cosetIndicator_eq_card_filter]
  have hcard :
      (Finset.univ.filter fun y : Equiv.Perm (Fin 3) =>
        y⁻¹ * Equiv.swap 0 1 * MonoidHom.id _ y = Equiv.swap 0 1).card = 2 := by
    decide
  rw [hcard]
  norm_num

/-- In $S_3$, the orbital integral of `cosetIndicator (Equiv.swap 0 1)` vanishes at $1$. -/
theorem orbitalIntegral_symmThree_one :
    orbitalIntegral
      (cosetIndicator (Equiv.swap (0 : Fin 3) 1))
      (1 : Equiv.Perm (Fin 3)) = 0 := by
  rw [← twistedOrbitalIntegral_id, twistedOrbitalIntegral_cosetIndicator_eq_card_filter]
  have hcard :
      (Finset.univ.filter fun y : Equiv.Perm (Fin 3) =>
        y⁻¹ * 1 * MonoidHom.id _ y = Equiv.swap 0 1).card = 0 := by
    decide
  rw [hcard]
  norm_num

/-- In $S_3$, the orbital integral of `cosetIndicator (Equiv.swap 0 1)` vanishes on the
$3$-cycle `Equiv.swap 0 1 * Equiv.swap 1 2`. -/
theorem orbitalIntegral_symmThree_threeCycle :
    orbitalIntegral
      (cosetIndicator (Equiv.swap (0 : Fin 3) 1))
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 0 := by
  rw [← twistedOrbitalIntegral_id, twistedOrbitalIntegral_cosetIndicator_eq_card_filter]
  have hcard :
      (Finset.univ.filter fun y : Equiv.Perm (Fin 3) =>
        y⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2) * MonoidHom.id _ y =
          Equiv.swap 0 1).card = 0 := by
    decide
  rw [hcard]
  norm_num

/-- Explicit nonzero evaluation of `symmThreeOrbitalFactor` across distinct conjugate
transpositions `(0 1)` and `(1 2)` in $S_3$. -/
theorem symmThreeOrbitalFactor_eval_transpositions :
    symmThreeOrbitalFactor.eval 3 (Equiv.swap 0 1) (Equiv.swap 1 2) = 1 := by
  have hconj :
      Equiv.swap (1 : Fin 3) 2 =
        (Equiv.swap (0 : Fin 3) 2)⁻¹ * Equiv.swap 0 1 * Equiv.swap 0 2 := by
    decide
  rw [hconj]
  change symmThreeOrbitalFactor.eval 3 (Equiv.swap 0 1)
    ((Equiv.swap 0 2)⁻¹ * Equiv.swap 0 1 * symmThreeOrbitalFactor.sigmaAtP (Equiv.swap 0 2)) = 1
  have hinv := symmThreeOrbitalFactor.eval_conj_sigmaConj 3
    (Equiv.swap 0 1) 1 (Equiv.swap 0 1) (Equiv.swap 0 2)
  simp only [inv_one, one_mul, mul_one] at hinv
  rw [hinv]
  unfold symmThreeOrbitalFactor PelOrbitalFactor.eval
  unfold normalizedOrbitalIntegral normalizedTwistedOrbitalIntegral
  rw [twistedOrbitalIntegral_id, orbitalIntegral_symmThree_swap]
  norm_num

/-- `symmThreeOrbitalFactor` vanishes when its away-from-$p$ argument is $1 \in S_3$. -/
theorem symmThreeOrbitalFactor_eval_one_left :
    symmThreeOrbitalFactor.eval 3 1 (Equiv.swap 0 1) = 0 := by
  unfold symmThreeOrbitalFactor PelOrbitalFactor.eval normalizedOrbitalIntegral
  rw [orbitalIntegral_symmThree_one]
  ring

/-- `symmThreeOrbitalFactor` vanishes when its away-from-$p$ argument is the $3$-cycle
`Equiv.swap 0 1 * Equiv.swap 1 2`. -/
theorem symmThreeOrbitalFactor_eval_threeCycle_left :
    symmThreeOrbitalFactor.eval 3
      (Equiv.swap 0 1 * Equiv.swap 1 2) (Equiv.swap 0 1) = 0 := by
  unfold symmThreeOrbitalFactor PelOrbitalFactor.eval normalizedOrbitalIntegral
  rw [orbitalIntegral_symmThree_threeCycle]
  ring

/-- Coordinate-swap endomorphism $\sigma(a, b) = (b, a)$ on a product monoid $K \times K$,
modeling Frobenius action at a split prime in quadratic unramified base change. -/
def swapMonoidHom (K : Type*) [Monoid K] : K × K →* K × K where
  toFun p := (p.2, p.1)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Applying `swapMonoidHom` exchanges the two coordinates of a pair. -/
@[scoped simp]
theorem swapMonoidHom_apply {K : Type*} [Monoid K] (a b : K) :
    swapMonoidHom K (a, b) = (b, a) :=
  rfl

/-- Concrete `PelOrbitalFactor` on `Multiplicative (ZMod 3)` away from $p$ and
`Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)` at $p$ with nontrivial Frobenius twist
`swapMonoidHom`. -/
noncomputable def swapProductOrbitalFactor :
    PelOrbitalFactor
      (Multiplicative (ZMod 3))
      (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) where
  volAwayP := 3
  volAwayP_ne_zero := by norm_num
  volAtP := 4
  volAtP_ne_zero := by norm_num
  sigmaAtP := swapMonoidHom (Equiv.Perm (Fin 2))
  heckeAwayP := cosetIndicator (Multiplicative.ofAdd (1 : ZMod 3))
  twistedTestAtP := cosetIndicator (1, Equiv.swap 0 1)

/-- Explicit nonzero evaluation of `twistedOrbitalIntegral` under `swapMonoidHom` between the
distinct elements `(Equiv.swap 0 1, 1)` and `(1, Equiv.swap 0 1)` in $S_2 \times S_2$. -/
theorem twistedOrbitalIntegral_swapProduct_transposition :
    twistedOrbitalIntegral
      (swapMonoidHom (Equiv.Perm (Fin 2)))
      (cosetIndicator ((1 : Equiv.Perm (Fin 2)), Equiv.swap 0 1))
      (Equiv.swap 0 1, 1) = 2 := by
  rw [twistedOrbitalIntegral_cosetIndicator_eq_card_filter]
  have hcard :
      (Finset.univ.filter fun y : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) =>
        y⁻¹ * (Equiv.swap 0 1, 1) * swapMonoidHom _ y =
          (1, Equiv.swap 0 1)).card = 2 := by
    decide
  rw [hcard]
  norm_num

/-- Vanishing of the swap-twisted orbital integral of `cosetIndicator (1, Equiv.swap 0 1)` at
the identity `(1, 1)` of $S_2 \times S_2$. -/
theorem twistedOrbitalIntegral_swapProduct_one :
    twistedOrbitalIntegral
      (swapMonoidHom (Equiv.Perm (Fin 2)))
      (cosetIndicator ((1 : Equiv.Perm (Fin 2)), Equiv.swap 0 1))
      (1, 1) = 0 := by
  rw [twistedOrbitalIntegral_cosetIndicator_eq_card_filter]
  have hcard :
      (Finset.univ.filter fun y : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) =>
        y⁻¹ * (1, 1) * swapMonoidHom _ y =
          (1, Equiv.swap 0 1)).card = 0 := by
    decide
  rw [hcard]
  norm_num

/-- Explicit nonzero evaluation of `swapProductOrbitalFactor` at
`(Multiplicative.ofAdd 1, (Equiv.swap 0 1, 1))`. -/
theorem swapProductOrbitalFactor_eval_nonzero :
    swapProductOrbitalFactor.eval 2
      (Multiplicative.ofAdd (1 : ZMod 3))
      (Equiv.swap 0 1, 1) = 1 := by
  unfold swapProductOrbitalFactor PelOrbitalFactor.eval
  unfold normalizedOrbitalIntegral normalizedTwistedOrbitalIntegral
  rw [twistedOrbitalIntegral_swapProduct_transposition]
  rw [← twistedOrbitalIntegral_id, twistedOrbitalIntegral_cosetIndicator_eq_card_filter]
  have haway :
      (Finset.univ.filter fun y : Multiplicative (ZMod 3) =>
        y⁻¹ * Multiplicative.ofAdd (1 : ZMod 3) * MonoidHom.id _ y =
          Multiplicative.ofAdd (1 : ZMod 3)).card = 3 := by
    decide
  rw [haway]
  norm_num

/-- `swapProductOrbitalFactor` vanishes when its twisted at-$p$ argument is `(1, 1)`. -/
theorem swapProductOrbitalFactor_eval_one_right :
    swapProductOrbitalFactor.eval 2
      (Multiplicative.ofAdd (1 : ZMod 3))
      (1, 1) = 0 := by
  unfold swapProductOrbitalFactor PelOrbitalFactor.eval normalizedTwistedOrbitalIntegral
  rw [twistedOrbitalIntegral_swapProduct_one]
  ring

/-! ### Sharpness Counterexamples -/

/-- Sharpness of conjugacy in `orbitalIntegral_eq_of_isConj`: in $S_3$, there exist non-conjugate
elements separated by `orbitalIntegral`. -/
theorem exists_nonConj_orbitalIntegral_ne :
    ∃ (γ₁ γ₂ : Equiv.Perm (Fin 3)) (f : Equiv.Perm (Fin 3) → ℂ),
      ¬ IsConj γ₁ γ₂ ∧ orbitalIntegral f γ₁ ≠ orbitalIntegral f γ₂ := by
  refine ⟨Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
    cosetIndicator (Equiv.swap 0 1), ?_, ?_⟩
  · intro hconj
    have heq := orbitalIntegral_eq_of_isConj hconj (cosetIndicator (Equiv.swap 0 1))
    rw [orbitalIntegral_symmThree_swap, orbitalIntegral_symmThree_threeCycle] at heq
    norm_num at heq
  · rw [orbitalIntegral_symmThree_swap, orbitalIntegral_symmThree_threeCycle]
    norm_num

/-- Explicit failure of pointwise commutativity of `heckeConv` for non-central indicator functions
on $S_3$. -/
theorem heckeConv_symmThree_ne_comm :
    heckeConv
      (cosetIndicator (Equiv.swap (0 : Fin 3) 1))
      (cosetIndicator (Equiv.swap (1 : Fin 3) 2)) ≠
    heckeConv
      (cosetIndicator (Equiv.swap (1 : Fin 3) 2))
      (cosetIndicator (Equiv.swap (0 : Fin 3) 1)) := by
  rw [heckeConv_cosetIndicator, heckeConv_cosetIndicator]
  intro heq
  have hat := congrFun heq (Equiv.swap 0 1 * Equiv.swap 1 2)
  rw [cosetIndicator_self] at hat
  have hne :
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
        Equiv.swap 1 2 * Equiv.swap 0 1 := by
    decide
  rw [cosetIndicator_eq_zero_of_ne hne] at hat
  exact one_ne_zero hat

/-- Sharpness of the class-function hypothesis in `heckeConv_comm_of_isConjInvariant`: on $S_3$,
there exist non-central functions $f_1, f_2$ with $f_1 * f_2 \neq f_2 * f_1$ even though all of
their orbital integrals coincide. -/
theorem exists_heckeConv_ne_comm :
    ∃ f₁ f₂ : Equiv.Perm (Fin 3) → ℂ,
      ¬ (∀ g z : Equiv.Perm (Fin 3), f₁ (g⁻¹ * z * g) = f₁ z) ∧
      heckeConv f₁ f₂ ≠ heckeConv f₂ f₁ ∧
      ∀ γ : Equiv.Perm (Fin 3),
        orbitalIntegral (heckeConv f₁ f₂) γ = orbitalIntegral (heckeConv f₂ f₁) γ := by
  refine ⟨cosetIndicator (Equiv.swap 0 1), cosetIndicator (Equiv.swap 1 2), ?_,
    heckeConv_symmThree_ne_comm,
    orbitalIntegral_heckeConv_comm _ _⟩
  intro hinv
  exact heckeConv_symmThree_ne_comm (heckeConv_comm_of_isConjInvariant hinv _)

/-- Inner conjugation endomorphism $\sigma_s(y) = s^{-1} y s$ on a group $H$. -/
def innerConjMonoidHom {H : Type*} [Group H] (s : H) : H →* H where
  toFun y := s⁻¹ * y * s
  map_one' := by simp
  map_mul' a b := by group

/-- Sharpness of $\sigma$-twisted conjugation in `twistedOrbitalIntegral_sigmaConj`: when
$\sigma \neq \mathrm{id}_H$, untwisted conjugation $g^{-1} \delta g$ need not preserve
`twistedOrbitalIntegral σ φ`. -/
theorem exists_untwistedConj_twistedOrbitalIntegral_ne :
    ∃ (σ : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3))
      (φ : Equiv.Perm (Fin 3) → ℂ)
      (δ g : Equiv.Perm (Fin 3)),
      σ ≠ MonoidHom.id (Equiv.Perm (Fin 3)) ∧
      twistedOrbitalIntegral σ φ (g⁻¹ * δ * g) ≠ twistedOrbitalIntegral σ φ δ := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let σ : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3) := innerConjMonoidHom s
  refine ⟨σ, cosetIndicator s, s, g, ?_, ?_⟩
  · intro hid
    have hsg : σ g = g := congrArg (fun m : Equiv.Perm (Fin 3) →* _ => m g) hid
    have hne_sg : s⁻¹ * g * s ≠ g := by decide
    exact hne_sg hsg
  · have hval_s : twistedOrbitalIntegral σ (cosetIndicator s) s = 6 := by
      unfold twistedOrbitalIntegral cosetIndicator
      have hconst : ∀ y : Equiv.Perm (Fin 3), y⁻¹ * s * σ y = s := fun y => by
        change y⁻¹ * s * (s⁻¹ * y * s) = s
        group
      simp only [hconst, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hcardS3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
      rw [hcardS3]
      norm_num
    have hval_conj : twistedOrbitalIntegral σ (cosetIndicator s) (g⁻¹ * s * g) = 0 := by
      refine twistedOrbitalIntegral_cosetIndicator_of_not_exists σ ?_
      rintro ⟨y, hy⟩
      have hy' : y⁻¹ * (g⁻¹ * s * g) * (s⁻¹ * y * s) = s := hy
      have hcomm : g⁻¹ * s * g = s := by
        have h1 : y * (y⁻¹ * (g⁻¹ * s * g) * (s⁻¹ * y * s)) * s⁻¹ * y⁻¹ * s =
            g⁻¹ * s * g := by
          group
        have h2 : y * s * s⁻¹ * y⁻¹ * s = s := by group
        rw [hy', h2] at h1
        exact h1.symm
      have hne_comm : g⁻¹ * s * g ≠ s := by decide
      exact hne_comm hcomm
    rw [hval_conj, hval_s]
    norm_num

end NumberTheory.KottwitzShinTrace
