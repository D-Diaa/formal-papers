module

public import PaperLib.AlgebraicTopology.ConfigurationSpace.LabeledConfigModel
public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.Notation
public import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Basic
public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic

import Mathlib.Algebra.CharP.Two
import PaperLib.AlgebraicTopology.ConfigurationSpace.ConfigThomChains
import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Exact
import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients
import TauCeti.Geometry.Sphere.Connected

/-!
# Labeled Configuration Spaces, Weight Filtrations, and Manifold Homology (BCT 1989)

This module develops, under standard Lean axioms together with one atomic published pillar from
C.-F. Bödigheimer, F. R. Cohen, and L. R. Taylor (*Topology* 28(1), 1989, 111–123), the
trivialization of sign-twisted configuration homology in characteristic $2$ or for even sphere
shifts, the rational counterexample for odd sphere shifts on $S^2$, the direct Thom isomorphism for
labeled configuration subquotients, and BCT Theorems A, B, and C over the canonical product-weight
filtration defined in `PaperLib.AlgebraicTopology.ConfigurationSpace.LabeledConfigModel`:

1. **Sign-twisted configuration homology and trivialization** (proved under standard Lean axioms):
   - `PaperLib.IsQuotientCoveringMap.associatedLocalSystemTrivialIso`: for any quotient covering
     map, the associated local system of a trivial representation is canonically isomorphic to the
     constant local system.
   - `PaperLib.AlgebraicTopology.configSignPowerRep`,
     `PaperLib.AlgebraicTopology.configSignPowerLocalSystem`,
     `PaperLib.AlgebraicTopology.unorderedConfigTwistedHomology`,
     `PaperLib.AlgebraicTopology.unorderedConfigTwistedHomologyEvenIso`, and
     `PaperLib.AlgebraicTopology.unorderedConfigTwistedHomologyCharTwoIso`: canonical isomorphisms
     $H_q(\mathrm{F}(M, k)/\mathfrak{S}_k; \mathcal{F}_k(n)) \cong
     H_q(\mathrm{F}(M, k)/\mathfrak{S}_k; R)$ whenever `Even n` or `[CharP R 2]`.
2. **$S^2$ rational counterexample for odd sphere shifts** (proved under standard Lean axioms):
   - `PaperLib.AlgebraicTopology.not_nonempty_untwisted_s2_s1_bct_equiv`: at
     $(M, d, n, k, \mathbb{F}, q) = (S^2, 2, 1, 2, \mathbb{Q}, 2)$ (where $d + n = 3$ is odd),
     untwisted $H_0(\mathrm{F}(S^2, 2)/\mathfrak{S}_2; \mathbb{Q})$ is nontrivial while the
     weight-$2$ degree-$2$ piece of $\Lambda_{\mathbb{Q}}(u_1) \otimes \Lambda_{\mathbb{Q}}(v_3)$
     vanishes, demonstrating the necessity of the $\mathcal{F}_k(n)$-twist when $n$ is odd and
     $\mathrm{char}(\mathbb{F}) \neq 2$.
3. **Thom isomorphism for labeled configuration subquotients** (proved under standard Lean axioms
   via `ConfigThomModel`, `ConfigThomFiber`, and `ConfigThomChains`):
   - `PaperLib.AlgebraicTopology.labeledConfigSubquotient_thom_twistedHomology_iso`:
     $\widetilde{H}_m(\mathrm{D}_k \mathrm{C}(M; S^n); R) = 0$ for $m < kn$ and
     $\widetilde{H}_m(\mathrm{D}_k \mathrm{C}(M; S^n); R) \simeq_R
     H_{m - kn}(\mathrm{F}(M, k)/\mathfrak{S}_k; \mathcal{F}_k(n))$ for $m \ge kn$.
4. **Published pillar and derived Theorem C corollaries**:
   - `PaperLib.AlgebraicTopology.bodigheimer_cohen_taylor_filtered_homology` (`megatheorem`):
     BCT (1989) Theorems A & B ($\theta$, $\theta_k$, filtration square, and induced subquotient
     isomorphisms $\overline{\theta}_k$ onto the canonical product-weight filtration
     `bctWeightSubspace` and subquotients `bctWeightSubquotient`).
   - `bodigheimer_cohen_taylor_unordered_twisted_homology`,
     `bodigheimer_cohen_taylor_unordered_charTwo_homology`,
     `bodigheimer_cohen_taylor_unordered_even_homology`, and
     `bodigheimer_cohen_taylor_unordered_twisted_homology_betti_invariant`:
     derived corollaries establishing twisted, untwisted, and Betti-invariance forms of Theorem C
     (with a private compiled non-degenerate witness on $S^2$).

## Main declarations

- `PaperLib.IsQuotientCoveringMap.associatedLocalSystemTrivialIso`
- `PaperLib.AlgebraicTopology.configSignPowerRep`
- `PaperLib.AlgebraicTopology.configSignPowerLocalSystem`
- `PaperLib.AlgebraicTopology.unorderedConfigTwistedHomology`
- `PaperLib.AlgebraicTopology.unorderedConfigTwistedHomologyEvenIso`
- `PaperLib.AlgebraicTopology.unorderedConfigTwistedHomologyCharTwoIso`
- `PaperLib.AlgebraicTopology.not_nonempty_untwisted_s2_s1_bct_equiv`
- `PaperLib.AlgebraicTopology.bodigheimer_cohen_taylor_filtered_homology`
- `PaperLib.AlgebraicTopology.labeledConfigSubquotient_thom_twistedHomology_iso`
- `PaperLib.AlgebraicTopology.bodigheimer_cohen_taylor_unordered_twisted_homology`
- `PaperLib.AlgebraicTopology.bodigheimer_cohen_taylor_unordered_charTwo_homology`
- `PaperLib.AlgebraicTopology.bodigheimer_cohen_taylor_unordered_even_homology`
- `PaperLib.AlgebraicTopology.bodigheimer_cohen_taylor_unordered_twisted_homology_betti_invariant`
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Topology AlgebraicTopology PaperLib.Topology TauCeti
  TauCeti.LocalCoefficientSystem
open scoped Manifold

/-! ### 1. Associated Local System of a Trivial Representation -/

namespace PaperLib.IsQuotientCoveringMap

/-- For any quotient covering map `p : E ⟶ B` of a free `G`-action, the local coefficient system
associated to the trivial representation `Rep.trivial k G N` is canonically isomorphic to the
constant local system `(constantFunctor B).obj (ModuleCat.of k N)`. -/
def associatedLocalSystemTrivialIso {E B : TopCat.{u}} {p : E ⟶ B} {G : Type u} [Group G]
    [MulAction G E] (hG : IsQuotientCoveringMap p G) (k : Type u) [CommRing k] (N : Type u)
    [AddCommGroup N] [Module k N] :
    hG.associatedLocalSystem k (Rep.trivial k G N) ≅
      (constantFunctor B).obj (ModuleCat.of k N) := by
  let sheet (x : FundamentalGroupoid B) : p ⁻¹' {x.as} :=
    ⟨Classical.choose (hG.surjective x.as), Classical.choose_spec (hG.surjective x.as)⟩
  refine NatIso.ofComponents
    (fun x ↦ hG.associatedLocalSystemFiberIso k (Rep.trivial k G N) (sheet x))
    (fun {x y} γ ↦ ?_)
  apply Rep.coinvariantsTensor_hom_ext
  refine LinearMap.ext fun a ↦ Finsupp.lhom_ext' fun e' ↦ LinearMap.ext fun r ↦ ?_
  change (hG.associatedLocalSystemFiberIso k (Rep.trivial k G N) (sheet y)).hom.hom
      (((hG.associatedLocalSystem k (Rep.trivial k G N)).map γ).hom
        (Rep.coinvariantsTensorMk (Rep.trivial k G N)
          (Rep.of (hG.fiberRepresentation k x.as)) a (Finsupp.single e' r))) =
    (hG.associatedLocalSystemFiberIso k (Rep.trivial k G N) (sheet x)).hom.hom
      (Rep.coinvariantsTensorMk (Rep.trivial k G N)
        (Rep.of (hG.fiberRepresentation k x.as)) a (Finsupp.single e' r))
  rw [hG.associatedLocalSystem_map_coinvariantsTensorMk k (Rep.trivial k G N) γ a
      (Finsupp.single e' r),
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    hG.associatedLocalSystemFiberIso_hom_coinvariantsTensorMk,
    hG.associatedLocalSystemFiberIso_hom_coinvariantsTensorMk]
  rfl

end PaperLib.IsQuotientCoveringMap

namespace PaperLib.AlgebraicTopology

/-! ### 2. Sign-Twisted Configuration Homology and Trivialization -/

/-- Rank-$1$ sign-power representation $\mathcal{F}_k(n)$ of `Equiv.Perm (Fin k)` on `R`, acting
via $\sigma \cdot x = \mathrm{sgn}(\sigma)^n x$. -/
@[expose]
def configSignPowerRep (R : Type) [CommRing R] (k n : ℕ) : Rep.{0} R (Equiv.Perm (Fin k)) :=
  Rep.of
    { toFun := fun σ ↦ (((Equiv.Perm.sign σ : ℤ) : R) ^ n) • (LinearMap.id : R →ₗ[R] R)
      map_one' := by
        ext
        simp
      map_mul' := fun σ τ ↦ by
        ext
        simp only [map_mul, Units.val_mul, Int.cast_mul, mul_pow, LinearMap.smul_apply,
          LinearMap.id_apply, smul_eq_mul, mul_one, mul_apply_eq_comp] }

/-- Explicit action formula for the sign-power representation `configSignPowerRep`. -/
@[simp]
theorem configSignPowerRep_ρ_apply (R : Type) [CommRing R] (k n : ℕ)
    (σ : Equiv.Perm (Fin k)) (x : R) :
    (configSignPowerRep R k n).ρ σ x = (((Equiv.Perm.sign σ : ℤ) : R) ^ n) * x := by
  change ((((Equiv.Perm.sign σ : ℤ) : R) ^ n) • (LinearMap.id : R →ₗ[R] R)) x = _
  simp

/-- Local coefficient system $\mathcal{F}_k(n)$ on the unordered configuration space
$\mathrm{F}(M, k)/\mathfrak{S}_k$ associated to `configSignPowerRep R k n`. -/
abbrev configSignPowerLocalSystem (R : Type) [CommRing R] (M : Type) [TopologicalSpace M]
    [T2Space M] (k n : ℕ) :
    LocalCoefficientSystem R
      (TopCat.of (PaperLib.Topology.UnorderedConfigurationSpace M (Fin k))) :=
  IsQuotientCoveringMap.associatedLocalSystem
    (E := TopCat.of (OrderedConfigurationSpace M (Fin k)))
    (p := TopCat.ofHom ⟨PaperLib.Topology.UnorderedConfigurationSpace.mk,
      PaperLib.Topology.UnorderedConfigurationSpace.continuous_mk⟩)
    (PaperLib.Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk (X := M) (I := Fin k))
    R (configSignPowerRep R k n)

private def configSignPowerRepEvenIsoTrivial (R : Type) [CommRing R] (k : ℕ) {n : ℕ}
    (hn : Even n) :
    configSignPowerRep R k n ≅ Rep.trivial R (Equiv.Perm (Fin k)) R :=
  Rep.mkIso <| .mk (LinearEquiv.refl R R) fun σ ↦ LinearMap.ext fun x ↦ by
    obtain ⟨m, rfl⟩ := hn
    have hsq : ((Equiv.Perm.sign σ : ℤ) ^ 2) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hs : (((Equiv.Perm.sign σ : ℤ) : R) ^ (m + m)) = 1 := by
      rw [← Int.cast_pow, ← two_mul, pow_mul, hsq, one_pow, Int.cast_one]
    change (((Equiv.Perm.sign σ : ℤ) : R) ^ (m + m)) * x = x
    rw [hs, one_mul]

private def configSignPowerRepCharTwoIsoTrivial (R : Type) [CommRing R] [CharP R 2] (k n : ℕ) :
    configSignPowerRep R k n ≅ Rep.trivial R (Equiv.Perm (Fin k)) R :=
  Rep.mkIso <| .mk (LinearEquiv.refl R R) fun σ ↦ LinearMap.ext fun x ↦ by
    have hsign : ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simp [h]
      · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        exact CharTwo.neg_eq (1 : R)
    change (((Equiv.Perm.sign σ : ℤ) : R) ^ n) * x = x
    rw [hsign, one_pow, one_mul]

/-- Sign-power twisted singular homology $H_q(\mathrm{F}(M, k)/\mathfrak{S}_k; \mathcal{F}_k(n))$
of an unordered configuration space with coefficients in `configSignPowerRep R k n`. -/
abbrev unorderedConfigTwistedHomology (R : Type) [CommRing R] (M : Type) [TopologicalSpace M]
    [T2Space M] (k n q : ℕ) : ModuleCat.{0} R :=
  twistedHomology (configSignPowerLocalSystem R M k n) q

/-- When `Even n`, `unorderedConfigTwistedHomology R M k n q` is canonically isomorphic to
untwisted singular homology $H_q(\mathrm{F}(M, k)/\mathfrak{S}_k; R)$. -/
def unorderedConfigTwistedHomologyEvenIso (R : Type) [CommRing R] (M : Type) [TopologicalSpace M]
    [T2Space M] (k : ℕ) {n : ℕ} (hn : Even n) (q : ℕ) :
    unorderedConfigTwistedHomology R M k n q ≅
      singularHomologyMod R
        (TopCat.of (PaperLib.Topology.UnorderedConfigurationSpace M (Fin k))) q := by
  let B := TopCat.of (PaperLib.Topology.UnorderedConfigurationSpace M (Fin k))
  let pTop : TopCat.of (OrderedConfigurationSpace M (Fin k)) ⟶ B :=
    TopCat.ofHom ⟨PaperLib.Topology.UnorderedConfigurationSpace.mk,
      PaperLib.Topology.UnorderedConfigurationSpace.continuous_mk⟩
  let hCov : IsQuotientCoveringMap pTop (Equiv.Perm (Fin k)) :=
    PaperLib.Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk (X := M) (I := Fin k)
  let sysIso : configSignPowerLocalSystem R M k n ≅ (constantFunctor B).obj (ModuleCat.of R R) :=
    (hCov.associatedLocalSystemFunctor R).mapIso (configSignPowerRepEvenIsoTrivial R k hn) ≪≫
      PaperLib.IsQuotientCoveringMap.associatedLocalSystemTrivialIso hCov R R
  exact ((twistedChainComplexFunctor R B ⋙ HomologicalComplex.homologyFunctor _ _ q).mapIso
    sysIso) ≪≫ twistedHomologyConstantIso B (ModuleCat.of R R) q

/-- In characteristic $2$, `unorderedConfigTwistedHomology R M k n q` is canonically isomorphic to
untwisted singular homology $H_q(\mathrm{F}(M, k)/\mathfrak{S}_k; R)$ for every $n \in \mathbb{N}$.
-/
def unorderedConfigTwistedHomologyCharTwoIso (R : Type) [CommRing R] [CharP R 2] (M : Type)
    [TopologicalSpace M] [T2Space M] (k n q : ℕ) :
    unorderedConfigTwistedHomology R M k n q ≅
      singularHomologyMod R
        (TopCat.of (PaperLib.Topology.UnorderedConfigurationSpace M (Fin k))) q := by
  let B := TopCat.of (PaperLib.Topology.UnorderedConfigurationSpace M (Fin k))
  let pTop : TopCat.of (OrderedConfigurationSpace M (Fin k)) ⟶ B :=
    TopCat.ofHom ⟨PaperLib.Topology.UnorderedConfigurationSpace.mk,
      PaperLib.Topology.UnorderedConfigurationSpace.continuous_mk⟩
  let hCov : IsQuotientCoveringMap pTop (Equiv.Perm (Fin k)) :=
    PaperLib.Topology.UnorderedConfigurationSpace.isQuotientCoveringMap_mk (X := M) (I := Fin k)
  let sysIso : configSignPowerLocalSystem R M k n ≅ (constantFunctor B).obj (ModuleCat.of R R) :=
    (hCov.associatedLocalSystemFunctor R).mapIso (configSignPowerRepCharTwoIsoTrivial R k n) ≪≫
      PaperLib.IsQuotientCoveringMap.associatedLocalSystemTrivialIso hCov R R
  exact ((twistedChainComplexFunctor R B ⋙ HomologicalComplex.homologyFunctor _ _ q).mapIso
    sysIso) ≪≫ twistedHomologyConstantIso B (ModuleCat.of R R) q

/-! ### 3. Rational $S^2$ Counterexample for Odd Sphere Shifts -/

/-- Explicit rational weight-`wt` degree-`deg` piece of $\mathcal{C}(H_*, S^2, S^1; \mathbb{Q}) =
\Lambda_{\mathbb{Q}}(u_1) \otimes_{\mathbb{Q}} \Lambda_{\mathbb{Q}}(v_3)$, where $u_1 \in
H_1(\mathrm{C}(\mathbb{R}^2; S^1); \mathbb{Q})$ and $v_3 \in H_3(S^3; \mathbb{Q})$ each have
particle weight $1$ and homological degrees $1$ and $3$ respectively. -/
abbrev s2S1RationalBCTPiece (wt deg : ℕ) : Type :=
  {s : Finset Bool // s.card = wt ∧ (∑ b ∈ s, if b then 3 else 1) = deg} → ℚ

/-- In weight $2$ and homological degree $2$, $\Lambda_{\mathbb{Q}}(u_1) \otimes_{\mathbb{Q}}
\Lambda_{\mathbb{Q}}(v_3)$ is $0$ because the unique weight-$2$ basis element $u_1 \otimes v_3$
has degree $1 + 3 = 4 \neq 2$. -/
theorem subsingleton_s2S1RationalBCTPiece_two_two :
    Subsingleton (s2S1RationalBCTPiece 2 2) := by
  have : IsEmpty {s : Finset Bool // s.card = 2 ∧ (∑ b ∈ s, if b then 3 else 1) = 2} := by
    refine ⟨fun ⟨s, hc, hdeg⟩ ↦ ?_⟩
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hc)
    subst huniv
    have hsum : (∑ b ∈ (Finset.univ : Finset Bool), if b then 3 else 1) = 4 := by decide
    omega
  exact ⟨fun _ _ ↦ funext fun x ↦ isEmptyElim x⟩

/-- Over any nontrivial commutative ring `R`, any nonempty space `X` has nontrivial degree-$0$
singular homology $H_0(X; R)$. -/
theorem nontrivial_singularHomologyZero_of_nonempty (R : Type u) [CommRing R] [Nontrivial R]
    (X : TopCat.{u}) [Nonempty X] :
    Nontrivial (singularHomologyMod R X 0 : Type u) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let sec := singularHomology₀Section (ModuleCat.of R R) x
  let aug := X.singularHomology₀ε (ModuleCat.of R R)
  have hcomp : sec ≫ aug = 𝟙 (ModuleCat.of R R) :=
    singularHomology₀Section_singularHomology₀ε (ModuleCat.of R R) x
  refine ⟨⟨sec.hom 0, sec.hom 1, fun h ↦ zero_ne_one (α := R) ?_⟩⟩
  have h01 := congrArg aug.hom h
  have eval_id (r : R) : aug.hom (sec.hom r) = r :=
    ConcreteCategory.congr_hom hcomp r
  rwa [eval_id, eval_id] at h01

/-- Untwisted $H_0(\mathrm{F}(S^2, 2)/\mathfrak{S}_2; \mathbb{Q})$ is nontrivial because
$\mathrm{F}(S^2, 2)/\mathfrak{S}_2$ contains the antipodal pair $\{e_0, -e_0\}$. -/
theorem nontrivial_unorderedConfigSphereTwo_rat_homology_zero :
    Nontrivial
      (singularHomologyMod ℚ
        (TopCat.of
          (PaperLib.Topology.UnorderedConfigurationSpace
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 2))) 0 : Type) := by
  let p₀ := unitSpherePointed 2
  let p₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨-p₀.1, by simp [mem_sphere_zero_iff_norm.mp p₀.2]⟩
  have hp01 : p₀ ≠ p₁ := by
    intro h
    have hc := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (x.1 : EuclideanSpace ℝ (Fin 3)) ⟨0, Nat.succ_pos 2⟩) h
    simp only [p₀, p₁, unitSpherePointed_val, PiLp.neg_apply, PiLp.single_eq_same] at hc
    linarith
  let cfg : OrderedConfigurationSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 2) :=
    ⟨![p₀, p₁], by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hp01
      · exact absurd hij.symm hp01
      · rfl⟩
  have : Nonempty
      (PaperLib.Topology.UnorderedConfigurationSpace
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 2)) :=
    ⟨PaperLib.Topology.UnorderedConfigurationSpace.mk cfg⟩
  exact nontrivial_singularHomologyZero_of_nonempty ℚ _

/-- **Standard-Lean-Axioms Odd-Twist Disproof at $(S^2, 2, 1, 2, \mathbb{Q}, 2)$**: even though
$d + n = 2 + 1 = 3$ is odd, untwisted $H_{2 - 2 \cdot 1}(\mathrm{F}(S^2, 2)/\mathfrak{S}_2;
\mathbb{Q})$ is NOT isomorphic to the weight-$2$ degree-$2$ piece of $\mathcal{C}(H_*, S^2, S^1;
\mathbb{Q})$, proving that $\mathcal{F}_k(n)$-twisted coefficients are essential when $n$ is odd
and $\mathrm{char}(\mathbb{F}) \neq 2$. -/
theorem not_nonempty_untwisted_s2_s1_bct_equiv :
    ¬ Nonempty
      ((singularHomologyMod ℚ
          (TopCat.of
            (PaperLib.Topology.UnorderedConfigurationSpace
              (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 2))) (2 - 2 * 1) : Type) ≃+
        s2S1RationalBCTPiece 2 2) := by
  rintro ⟨e⟩
  have hsub := subsingleton_s2S1RationalBCTPiece_two_two
  have hnt := nontrivial_unorderedConfigSphereTwo_rat_homology_zero
  obtain ⟨a, b, hab⟩ := hnt
  exact hab (e.injective (hsub.elim (e a) (e b)))

/-! ### 4. Bödigheimer–Cohen–Taylor Published Pillars and Derived Theorem C Corollaries -/

/-- **Bödigheimer–Cohen–Taylor Theorems A & B (1989)**: let $M$ be a smooth compact connected
$d$-manifold without boundary ($d \ge 2$), let $n \ge 1$, and let $\mathbb{F}$ be a field with
`CharP F 2 ∨ Odd (d + n)`. Then there exist degreewise $\mathbb{F}$-linear isomorphisms
$\theta_q \colon H_q(\mathrm{C}(M; S^n); \mathbb{F}) \xrightarrow{\sim}
\mathcal{C}(H_*, M, S^n)_q$ (Theorem A), filtration isomorphisms
$\theta_{k, q} \colon H_q(\mathrm{F}_k \mathrm{C}(M; S^n); \mathbb{F}) \xrightarrow{\sim}
\mathfrak{F}_k \mathcal{C}(H_*, M, S^n)_q$ onto the canonical product-weight filtration
`bctWeightSubspace F M d n k q` making the inclusion squares commute for all $k, q \in \mathbb{N}$
(Theorem B), and induced subquotient isomorphisms
$\overline{\theta}_{k, q} \colon \widetilde{H}_q(\mathrm{D}_k \mathrm{C}(M; S^n); \mathbb{F})
\xrightarrow{\sim} \mathfrak{D}_k \mathcal{C}(H_*, M, S^n)_q$ onto the canonical weight
subquotient `bctWeightSubquotient F M d n k q` for all $k \ge 1$. -/
megatheorem bodigheimer_cohen_taylor_filtered_homology (F : Type u) [Field F] (M : Type u)
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {d n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ⊤ M]
    (hd : 2 ≤ d) (hn : 1 ≤ n) (hpar : CharP F 2 ∨ Odd (d + n)) :
    let Sn := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    let x₀ := unitSpherePointed n
    ∃ (θ : ∀ q : ℕ,
        singularHomologyMod F (TopCat.of (LabeledConfigurationSpace M Sn x₀)) q ≃ₗ[F]
          BCTTensorPiece F M d n q)
      (θk : ∀ k q : ℕ,
        singularHomologyMod F (TopCat.of (LabeledConfigFiltration M Sn x₀ k)) q ≃ₗ[F]
          bctWeightSubspace F M d n k q),
      (∀ (k q : ℕ)
        (c : singularHomologyMod F (TopCat.of (LabeledConfigFiltration M Sn x₀ k)) q),
          (bctWeightSubspace F M d n k q).subtype (θk k q c) =
            θ q (((singularHomologyFunctor (ModuleCat.{u} F) q).obj (ModuleCat.of F F)).map
              (TopCat.ofHom (labeledConfigFiltrationIncl M Sn x₀ k)) c)) ∧
      (∀ {k : ℕ}, 1 ≤ k → ∀ q : ℕ,
        Nonempty
          (reducedSingularHomologyMod F (TopCat.of (LabeledConfigSubquotient M Sn x₀ k)) q ≃ₗ[F]
            bctWeightSubquotient F M d n k q))

/-- **Non-degenerate witness for BCT Theorems A & B**: the smooth compact connected $2$-sphere
$S^2 \subseteq \mathbb{R}^3$ with $d = 2$, $n = 1$, and $F = \mathbb{Q}$ satisfies every
hypothesis of `bodigheimer_cohen_taylor_filtered_homology` simultaneously. -/
@[megatheorem_corollary]
private theorem bodigheimer_cohen_taylor_sphereTwo_rat_witness :
    ∀ {k : ℕ}, 1 ≤ k → ∀ q : ℕ,
      Nonempty
        (reducedSingularHomologyMod ℚ
          (TopCat.of
            (LabeledConfigSubquotient (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
              (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (unitSpherePointed 1) k)) q ≃ₗ[ℚ]
          bctWeightSubquotient ℚ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 1 k q) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.connectedSpace_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
  obtain ⟨_, _, _, hbar⟩ :=
    bodigheimer_cohen_taylor_filtered_homology ℚ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (d := 2) (n := 1) le_rfl le_rfl (Or.inr ⟨1, rfl⟩)
  exact fun {k} hk q ↦ hbar hk q

/-- **Thom Splitting on Labeled Configuration Subquotients (Milnor–Stasheff 1974; BCT 1989, §4)**:
for every smooth compact connected $d$-manifold $M$ without boundary ($d \ge 1$), every $n \ge 1$,
every $k \ge 1$, and every commutative ring $R$, the homeomorphism $\mathrm{D}_k \mathrm{C}(M; S^n)
\cong \mathrm{Th}(\xi_{M, k}^{\oplus n})$ and the Thom isomorphism with orientation local system
$\det(\xi_{M, k})^{\otimes n} \cong \mathcal{F}_k(n)$ yield:
1. Vanishing $\widetilde{H}_m(\mathrm{D}_k \mathrm{C}(M; S^n); R) = 0$ below the bundle rank $k n$;
2. $R$-linear Thom isomorphisms $\widetilde{H}_m(\mathrm{D}_k \mathrm{C}(M; S^n); R) \simeq_R
   H_{m - kn}(\mathrm{F}(M, k)/\mathfrak{S}_k; \mathcal{F}_k(n))$ for all $m \ge k n$. -/
theorem labeledConfigSubquotient_thom_twistedHomology_iso (R : Type) [CommRing R] (M : Type)
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {d n k : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ⊤ M]
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    let Sn := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    let x₀ := unitSpherePointed n
    (∀ m : ℕ, m < k * n →
      IsZero (reducedSingularHomologyMod R (TopCat.of (LabeledConfigSubquotient M Sn x₀ k)) m)) ∧
    (∀ m : ℕ, k * n ≤ m →
      Nonempty
        (reducedSingularHomologyMod R (TopCat.of (LabeledConfigSubquotient M Sn x₀ k)) m ≃ₗ[R]
          unorderedConfigTwistedHomology R M k n (m - k * n))) := by
  have _ := hn
  have _ := ‹CompactSpace M›
  have _ := ‹IsManifold (𝓡 d) ⊤ M›
  open PaperLib.AlgebraicTopology.LabeledConfigThom in
  let _ : Nonempty (OrderedConfigurationSpace M (Fin k)) :=
    nonempty_orderedConfig_of_manifold M hd k
  open PaperLib.AlgebraicTopology.LabeledConfigThom in
  exact labeledConfigSubquotient_thom_twistedHomology_iso_of_iso R M hk (configSignPowerRep R k n)
    (Rep.mkIso (.mk (LinearEquiv.refl R R) fun _ ↦ LinearMap.ext fun _ ↦ rfl))

/-- **Derived BCT Theorem C (General $\mathcal{F}_k(n)$-Twisted Form)**: for every smooth compact
connected $d$-manifold $M$ without boundary ($d \ge 2$), $n \ge 1$, and field $\mathbb{F}$ with
`CharP F 2 ∨ Odd (d + n)`, the canonical weight subquotient `bctWeightSubquotient F M d n k m`
vanishes for $m < kn$ and satisfies
$H_{m - kn}(\mathrm{F}(M, k)/\mathfrak{S}_k; \mathcal{F}_k(n)) \simeq_{\mathbb{F}}
\mathfrak{D}_k \mathcal{C}(H_*, M, S^n)_m$ for all $k \ge 1$ and $m \ge k n$. -/
@[megatheorem_corollary]
theorem bodigheimer_cohen_taylor_unordered_twisted_homology (F : Type) [Field F] (M : Type)
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {d n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ⊤ M]
    (hd : 2 ≤ d) (hn : 1 ≤ n) (hpar : CharP F 2 ∨ Odd (d + n)) :
    (∀ {k : ℕ}, 1 ≤ k → ∀ m : ℕ, m < k * n → Subsingleton (bctWeightSubquotient F M d n k m)) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ m : ℕ, k * n ≤ m →
      Nonempty
        (unorderedConfigTwistedHomology F M k n (m - k * n) ≃ₗ[F]
          bctWeightSubquotient F M d n k m)) := by
  obtain ⟨_, _, _, hbar⟩ := bodigheimer_cohen_taylor_filtered_homology F M hd hn hpar
  refine ⟨fun {k} hk m hlt ↦ ?_, fun {k} hk m hge ↦ ?_⟩
  · obtain ⟨hvan, _⟩ :=
      labeledConfigSubquotient_thom_twistedHomology_iso F M (by omega : 1 ≤ d) hn hk
    obtain ⟨eSub⟩ := hbar hk m
    have hsub : Subsingleton
        (reducedSingularHomologyMod F
          (TopCat.of
            (LabeledConfigSubquotient M (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
              (unitSpherePointed n) k)) m : Type) :=
      ModuleCat.subsingleton_of_isZero (hvan m hlt)
    exact eSub.symm.toEquiv.subsingleton
  · obtain ⟨_, hthom⟩ :=
      labeledConfigSubquotient_thom_twistedHomology_iso F M (by omega : 1 ≤ d) hn hk
    obtain ⟨eThom⟩ := hthom m hge
    obtain ⟨eSub⟩ := hbar hk m
    exact ⟨eThom.symm.trans eSub⟩

/-- **Derived BCT Theorem C (Untwisted Characteristic-$2$ Form)**: when `CharP F 2`, untwisted
homology $H_{m - kn}(\mathrm{F}(M, k)/\mathfrak{S}_k; \mathbb{F})$ is isomorphic to the canonical
weight subquotient $\mathfrak{D}_k \mathcal{C}(H_*, M, S^n)_m$ for every $n \ge 1$, $k \ge 1$, and
$m \ge k n$. -/
@[megatheorem_corollary]
theorem bodigheimer_cohen_taylor_unordered_charTwo_homology (F : Type) [Field F] [CharP F 2]
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {d n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ⊤ M]
    (hd : 2 ≤ d) (hn : 1 ≤ n) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ m : ℕ, k * n ≤ m →
      Nonempty
        (singularHomologyMod F (TopCat.of (PaperLib.Topology.UnorderedConfigurationSpace M (Fin k)))
          (m - k * n) ≃ₗ[F] bctWeightSubquotient F M d n k m) := by
  obtain ⟨_, htw⟩ :=
    bodigheimer_cohen_taylor_unordered_twisted_homology F M hd hn (Or.inl inferInstance)
  intro k hk m hge
  obtain ⟨eTw⟩ := htw hk m hge
  exact ⟨(unorderedConfigTwistedHomologyCharTwoIso F M k n (m - k * n)).toLinearEquiv.symm.trans
    eTw⟩

/-- **Derived BCT Theorem C (Untwisted Even-$n$ Form)**: when `Even n` and `Odd (d + n)` (i.e. $d$
odd and $n$ even), untwisted homology $H_{m - kn}(\mathrm{F}(M, k)/\mathfrak{S}_k; \mathbb{F})$ is
isomorphic to the canonical weight subquotient $\mathfrak{D}_k \mathcal{C}(H_*, M, S^n)_m$ over
every field $\mathbb{F}$ for all $k \ge 1$ and $m \ge k n$. -/
@[megatheorem_corollary]
theorem bodigheimer_cohen_taylor_unordered_even_homology (F : Type) [Field F]
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {d n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ⊤ M]
    (hd : 2 ≤ d) (hn : 1 ≤ n) (hev : Even n) (hodd : Odd (d + n)) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ m : ℕ, k * n ≤ m →
      Nonempty
        (singularHomologyMod F (TopCat.of (PaperLib.Topology.UnorderedConfigurationSpace M (Fin k)))
          (m - k * n) ≃ₗ[F] bctWeightSubquotient F M d n k m) := by
  obtain ⟨_, htw⟩ :=
    bodigheimer_cohen_taylor_unordered_twisted_homology F M hd hn (Or.inr hodd)
  intro k hk m hge
  obtain ⟨eTw⟩ := htw hk m hge
  exact ⟨(unorderedConfigTwistedHomologyEvenIso F M k hev (m - k * n)).toLinearEquiv.symm.trans
    eTw⟩

/-- **Betti-Number Invariance of Unordered Configuration Homology (BCT 1989)**: if two smooth
compact connected $d$-manifolds $M_1, M_2$ without boundary ($d \ge 2$) have identical
$\mathbb{F}$-Betti numbers in degrees $0 \le i \le d$, and `CharP F 2 ∨ Odd (d + n)` ($n \ge 1$),
then their $\mathcal{F}_k(n)$-twisted unordered configuration homologies are isomorphic in every
degree $q \in \mathbb{N}$ and cardinality $k \ge 1$. -/
@[megatheorem_corollary]
theorem bodigheimer_cohen_taylor_unordered_twisted_homology_betti_invariant (F : Type) [Field F]
    (M₁ M₂ : Type) [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁] [ConnectedSpace M₁]
    [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂] [ConnectedSpace M₂] {d n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁] [IsManifold (𝓡 d) ⊤ M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂] [IsManifold (𝓡 d) ⊤ M₂]
    (hd : 2 ≤ d) (hn : 1 ≤ n) (hpar : CharP F 2 ∨ Odd (d + n))
    (hbetti : ∀ i : Fin (d + 1),
      Module.finrank F (singularHomologyMod F (TopCat.of M₁) i.1) =
        Module.finrank F (singularHomologyMod F (TopCat.of M₂) i.1))
    {k : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    Nonempty
      (unorderedConfigTwistedHomology F M₁ k n q ≃ₗ[F]
        unorderedConfigTwistedHomology F M₂ k n q) := by
  obtain ⟨_, htw₁⟩ := bodigheimer_cohen_taylor_unordered_twisted_homology F M₁ hd hn hpar
  obtain ⟨_, htw₂⟩ := bodigheimer_cohen_taylor_unordered_twisted_homology F M₂ hd hn hpar
  obtain ⟨e₁⟩ := htw₁ hk (q + k * n) (Nat.le_add_left (k * n) q)
  obtain ⟨e₂⟩ := htw₂ hk (q + k * n) (Nat.le_add_left (k * n) q)
  rw [Nat.add_sub_cancel] at e₁ e₂
  exact ⟨e₁.trans ((bctWeightSubquotientEquivOfFinrankEq F hbetti n k (q + k * n)).trans e₂.symm)⟩

end PaperLib.AlgebraicTopology

end
