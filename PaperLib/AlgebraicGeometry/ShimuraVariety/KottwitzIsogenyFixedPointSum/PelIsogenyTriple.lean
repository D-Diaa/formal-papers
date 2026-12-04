module

public import PaperLib.NumberTheory.ShimuraVariety.PelStratification.KottwitzPolygon
public import PaperLib.RepresentationTheory.KottwitzModuli.KottwitzSet
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Kottwitz PEL $\mathbb{F}_{q^r}$-Isogeny-Class Triples, Frobenius Norms, and $\kappa_G$

This module develops the foundational PEL point-counting triple $(\gamma_0; \gamma, \delta)$ at
a good-reduction split prime $w \mid p$ with $m = r [k_w : \mathbb{F}_p]$, following
R. E. Kottwitz (1992), Section 19 (all results proved under standard Lean axioms):

1. **Right-twisted $\sigma$-conjugacy and Frobenius norms $N_m(\delta)$**: bridges Kottwitz's
   right-twisted action `(g, δ) ↦ g⁻¹ * δ * σ g` on $G(L_m)$ to `TauCeti.sigmaConj` and
   `TauCeti.KottwitzSet`, and proves the algebraic laws for
   $N_m(\delta) = \delta \sigma(\delta) \cdots \sigma^{m-1}(\delta)$ under base change,
   $\sigma$-conjugation, and tower composition $m = r [k_w : \mathbb{F}_p]$.
2. **Kottwitz homomorphism $\kappa_G$ and $\mu_h$-admissibility**: pairs the $\sigma$-invariant
   homomorphism $\kappa_G : G(L_m) \to \mathrm{Multiplicative}\, A$ (descending to
   `TauCeti.KottwitzSet G σ`) with Mazur's Newton-above-Hodge admissibility
   `PaperLib.KottwitzPolygon.IsMazurAdmissible μ_h ν_δ` ($\mu_h \le_{\mathrm{dom}} \nu_\delta$
   in the ascending prefix-sum order) and the Kottwitz condition
   $\kappa_G([\delta]) = -\mu_h^\natural$.
3. **PEL Kottwitz triples $(\gamma_0; \gamma, \delta)$ and equivalence classes**: defines
   `KottwitzTriple`, the right conjugation action `KottwitzTriple.conjBy`, `KottwitzTripleEquiv`,
   `KottwitzTripleClass`, and the local admissibility predicate `IsAdmissibleKottwitzTriple`
   (encoding local/rational matching, $\kappa_G([\delta]) = -\mu_h^\natural$, and
   $\nu_\delta \in \mathcal{B}(\mu_h)$ before imposing Kottwitz's global cohomological
   obstruction condition $\alpha(\gamma_0; \gamma, \delta) = 1$).
   Unconditionally (given $\sigma^m = \mathrm{id}$ and $\sigma$-invariance of $\kappa_G$),
   equivalence preserves the conjugacy class of $N_m(\delta)$ and $\kappa_G([\delta])$;
   invariance of `IsAdmissibleKottwitzTriple` is proved conditionally on compatibility of the
   abstract predicates `IsEllipticR`, `MatchesAway`, `MatchesNorm`, and slope map $\nu$.
4. **KHT signature $(1, n - 1)$ Newton polygon classification**: completely characterizes
   `PaperLib.KottwitzPolygon.kottwitzSet (khtHodgeVec n)` and proves that the $n$ Dieudonné–Manin
   Newton polygons of height $n$ and dimension $1$ form a strict dominance chain from the ordinary
   polygon $(0,\dots,0,1)$ to the basic polygon $(1/n,\dots,1/n)$, while the all-zero boundary
   polygon is excluded by the sum condition.

## Main definitions

* `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.rightSigmaConj`
* `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.frobNorm`
* `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.kottwitzKappa`
* `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.KottwitzTriple`
* `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.KottwitzTriple.conjBy`
* `...KottwitzIsogenyFixedPointSum.IsAdmissibleKottwitzTriple` (see
  `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum`)
* `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.KottwitzTripleClass`
* `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.khtHodgeVec`
* `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.khtNewtonPolygon`

## Main results

* `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.frobNorm_rightSigmaConj`
* `PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum.frobNorm_mul_degree`
* `PaperLib...KottwitzIsogenyFixedPointSum.equivalence_kottwitzTripleEquiv`
* `PaperLib...KottwitzIsogenyFixedPointSum.isAdmissibleKottwitzTriple_respects_equiv`
* `PaperLib...KottwitzIsogenyFixedPointSum.mem_kottwitzSet_khtSignature_iff`
* `PaperLib...KottwitzIsogenyFixedPointSum.khtNewtonPolygon_mem_kottwitzSet`
* `PaperLib...KottwitzIsogenyFixedPointSum.khtNewtonPolygon_strictChain`

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*,
  J. Amer. Math. Soc. **5** (1992), 373–444, Sections 2, 4, 14–19.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Ann. of Math. Stud. **151**, Princeton Univ. Press, 2001.
-/

public section

namespace PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum

open Finset PaperLib.KottwitzPolygon

universe u v w z

/-! ### 1. Right-Twisted $\sigma$-Conjugacy and Frobenius Norm $N_m(\delta)$ -/

section SigmaConjugacyAndNorm

variable {G : Type u}

/-- Kottwitz's right-twisted `σ`-conjugation `(g, δ) ↦ g⁻¹ * δ * σ g` on a group `G`
equipped with a Frobenius endomorphism `σ : G →* G`. -/
@[expose] def rightSigmaConj [Group G] (σ : G →* G) (g δ : G) : G :=
  g⁻¹ * δ * σ g

@[grind =]
theorem rightSigmaConj_eq_sigmaConj_inv [Group G] (σ : G →* G) (g δ : G) :
    rightSigmaConj σ g δ = TauCeti.sigmaConj G σ g⁻¹ δ := by
  rw [rightSigmaConj, TauCeti.sigmaConj_def, map_inv, inv_inv]

@[simp, grind =]
theorem rightSigmaConj_one [Group G] (σ : G →* G) (δ : G) :
    rightSigmaConj σ 1 δ = δ := by
  simp [rightSigmaConj]

@[simp, grind =]
theorem rightSigmaConj_mul [Group G] (σ : G →* G) (g₁ g₂ δ : G) :
    rightSigmaConj σ (g₁ * g₂) δ = rightSigmaConj σ g₂ (rightSigmaConj σ g₁ δ) := by
  simp [rightSigmaConj, mul_assoc]

@[simp, grind =]
theorem rightSigmaConj_inv_rightSigmaConj [Group G] (σ : G →* G) (g δ : G) :
    rightSigmaConj σ g⁻¹ (rightSigmaConj σ g δ) = δ := by
  rw [← rightSigmaConj_mul, mul_inv_cancel, rightSigmaConj_one]

@[simp, grind =]
theorem rightSigmaConj_rightSigmaConj_inv [Group G] (σ : G →* G) (g δ : G) :
    rightSigmaConj σ g (rightSigmaConj σ g⁻¹ δ) = δ := by
  rw [← rightSigmaConj_mul, inv_mul_cancel, rightSigmaConj_one]

/-- Right-twisted `σ`-conjugacy equivalence relation on `G`. -/
@[expose] def IsRightSigmaConj [Group G] (σ : G →* G) (δ₁ δ₂ : G) : Prop :=
  ∃ g : G, rightSigmaConj σ g δ₁ = δ₂

theorem isRightSigmaConj_iff_sigmaConjRel [Group G] (σ : G →* G) (δ₁ δ₂ : G) :
    IsRightSigmaConj σ δ₁ δ₂ ↔ TauCeti.SigmaConjRel G σ δ₁ δ₂ := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by simpa [rightSigmaConj_eq_sigmaConj_inv] using hg⟩,
    fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by simpa [rightSigmaConj_eq_sigmaConj_inv] using hg⟩⟩

theorem equivalence_isRightSigmaConj [Group G] (σ : G →* G) :
    Equivalence (IsRightSigmaConj σ) where
  refl δ := ⟨1, rightSigmaConj_one σ δ⟩
  symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, hg ▸ rightSigmaConj_inv_rightSigmaConj σ g _⟩
  trans := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₁ * g₂, by rw [rightSigmaConj_mul, h₁, h₂]⟩

@[simp, grind =]
theorem kottwitzSet_mk_rightSigmaConj [Group G] (σ : G →* G) (g δ : G) :
    TauCeti.KottwitzSet.mk (G := G) (σ := σ) (rightSigmaConj σ g δ) =
      TauCeti.KottwitzSet.mk (G := G) (σ := σ) δ := by
  rw [rightSigmaConj_eq_sigmaConj_inv, TauCeti.KottwitzSet.mk_sigmaConj]

/-- The Frobenius norm `N_m(δ) = δ * σ(δ) * ⋯ * σ^{m-1}(δ)` on a monoid `G` with `σ : G →* G`. -/
@[expose] def frobNorm [Monoid G] (σ : G →* G) : ℕ → G → G
  | 0, _ => 1
  | m + 1, δ => frobNorm σ m δ * (σ^[m]) δ

@[simp, grind =]
theorem frobNorm_zero [Monoid G] (σ : G →* G) (δ : G) :
    frobNorm σ 0 δ = 1 := rfl

@[simp, grind =]
theorem frobNorm_succ [Monoid G] (σ : G →* G) (m : ℕ) (δ : G) :
    frobNorm σ (m + 1) δ = frobNorm σ m δ * (σ^[m]) δ := rfl

@[grind =]
theorem frobNorm_one [Monoid G] (σ : G →* G) (δ : G) :
    frobNorm σ 1 δ = δ := by
  simp [frobNorm]

@[simp, grind =]
theorem frobNorm_one_right [Monoid G] (σ : G →* G) (m : ℕ) :
    frobNorm σ m 1 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [frobNorm, ih]

private lemma iterate_map_one [Monoid G] (σ : G →* G) (k : ℕ) :
    (σ^[k]) 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_one]

private lemma iterate_map_mul [Monoid G] (σ : G →* G) (k : ℕ) (x y : G) :
    (σ^[k]) (x * y) = (σ^[k]) x * (σ^[k]) y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, map_mul]

private lemma iterate_map_inv [Group G] (σ : G →* G) (k : ℕ) (x : G) :
    (σ^[k]) x⁻¹ = ((σ^[k]) x)⁻¹ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, map_inv]

/-- The `d`-th power `σ^d` of a monoid endomorphism `σ : G →* G`. -/
@[expose] def monoidHomIterate [Monoid G] (σ : G →* G) (d : ℕ) : G →* G where
  toFun := σ^[d]
  map_one' := iterate_map_one σ d
  map_mul' := iterate_map_mul σ d

@[simp, grind =]
theorem monoidHomIterate_apply [Monoid G] (σ : G →* G) (d : ℕ) (x : G) :
    monoidHomIterate σ d x = (σ^[d]) x := rfl

theorem map_frobNorm [Monoid G] (σ : G →* G) (m : ℕ) (δ : G) :
    σ (frobNorm σ m δ) = frobNorm σ m (σ δ) := by
  induction m with
  | zero => simp [map_one]
  | succ m ih =>
    simp only [frobNorm_succ, map_mul, ih]
    rw [← Function.iterate_succ_apply' σ m δ, Function.iterate_succ_apply σ m δ]

theorem frobNorm_succ_left [Monoid G] (σ : G →* G) (m : ℕ) (δ : G) :
    frobNorm σ (m + 1) δ = δ * σ (frobNorm σ m δ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [frobNorm_succ, ih, mul_assoc, Function.iterate_succ_apply', ← map_mul]
    rfl

theorem frobNorm_add [Monoid G] (σ : G →* G) (a b : ℕ) (δ : G) :
    frobNorm σ (a + b) δ = frobNorm σ a δ * (σ^[a]) (frobNorm σ b δ) := by
  induction b with
  | zero => simp [frobNorm_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, frobNorm_succ, ih, frobNorm_succ, iterate_map_mul, mul_assoc,
      ← Function.iterate_add_apply σ a b δ, Nat.add_comm a b]

/-- Tower multiplicativity for `m = r * d` (`[L_m : ℚ_p] = r [k_w : 𝔽_p]`):
`N_{r * d}(δ) = N_r^{(σ^d)}(N_d(δ))`. -/
theorem frobNorm_mul_degree [Monoid G] (σ : G →* G) (r d : ℕ) (δ : G) :
    frobNorm σ (r * d) δ = frobNorm (monoidHomIterate σ d) r (frobNorm σ d δ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, frobNorm_add, ih, frobNorm_succ]
    congr 1
    clear ih
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [Function.iterate_succ_apply', monoidHomIterate_apply, ← ihr,
        ← Function.iterate_add_apply σ d (r * d), Nat.add_comm d (r * d), ← Nat.succ_mul]

theorem frobNorm_id [Monoid G] (m : ℕ) (δ : G) :
    frobNorm (MonoidHom.id G) m δ = δ ^ m := by
  induction m with
  | zero => simp
  | succ m ih => simp [frobNorm_succ, ih, pow_succ]

/-- Frobenius norm covariance under right-twisted `σ`-conjugation:
`N_m(g⁻¹ δ σ(g)) = g⁻¹ N_m(δ) σ^m(g)`. -/
theorem frobNorm_rightSigmaConj [Group G] (σ : G →* G) (m : ℕ) (g δ : G) :
    frobNorm σ m (rightSigmaConj σ g δ) = g⁻¹ * frobNorm σ m δ * (σ^[m]) g := by
  induction m with
  | zero => simp [rightSigmaConj]
  | succ m ih =>
    rw [frobNorm_succ, ih, frobNorm_succ, rightSigmaConj, iterate_map_mul, iterate_map_mul,
      iterate_map_inv]
    have hstep : (σ^[m]) (σ g) = σ ((σ^[m]) g) :=
      (Function.iterate_succ_apply σ m g).symm.trans (Function.iterate_succ_apply' σ m g)
    rw [hstep, Function.iterate_succ_apply']
    group

/-- When `g ∈ G(L_m)` satisfies `σ^m(g) = g`, `σ`-conjugation conjugates `N_m(δ)` by `g`. -/
theorem frobNorm_rightSigmaConj_of_iter_eq [Group G] (σ : G →* G) {m : ℕ} {g δ : G}
    (hg : (σ^[m]) g = g) :
    frobNorm σ m (rightSigmaConj σ g δ) = g⁻¹ * frobNorm σ m δ * g := by
  rw [frobNorm_rightSigmaConj, hg]

theorem isConj_frobNorm_of_isRightSigmaConj [Group G] (σ : G →* G) {m : ℕ}
    (hσ : ∀ g : G, (σ^[m]) g = g) {δ₁ δ₂ : G} (h : IsRightSigmaConj σ δ₁ δ₂) :
    IsConj (frobNorm σ m δ₁) (frobNorm σ m δ₂) := by
  rcases h with ⟨g, rfl⟩
  rw [frobNorm_rightSigmaConj_of_iter_eq σ (hσ g)]
  exact ⟨⟨g⁻¹, g, inv_mul_cancel g, mul_inv_cancel g⟩, by simp [SemiconjBy, mul_assoc]⟩

/-- Compatibility of `σ` with `N_m(δ)`: `σ(N_m(δ)) = δ⁻¹ N_m(δ) δ` whenever `σ^m(δ) = δ`. -/
theorem map_frobNorm_eq_conj [Group G] (σ : G →* G) {m : ℕ} {δ : G}
    (hδ : (σ^[m]) δ = δ) :
    σ (frobNorm σ m δ) = δ⁻¹ * frobNorm σ m δ * δ := by
  have h1 := frobNorm_succ_left σ m δ
  have h2 := frobNorm_succ σ m δ
  rw [hδ] at h2
  have hEq : δ * σ (frobNorm σ m δ) = frobNorm σ m δ * δ := h1.symm.trans h2
  calc
    σ (frobNorm σ m δ) = δ⁻¹ * (δ * σ (frobNorm σ m δ)) := by group
    _ = δ⁻¹ * (frobNorm σ m δ * δ) := by rw [hEq]
    _ = δ⁻¹ * frobNorm σ m δ * δ := by group

end SigmaConjugacyAndNorm

/-! ### 2. Kottwitz Homomorphism $\kappa_G$ and $\mu_h$-Admissibility -/

section KottwitzInvariant

variable {G : Type u} [Group G] {σ : G →* G} {A : Type v} [AddCommGroup A]

/-- Evaluation of a `σ`-invariant Kottwitz homomorphism `κ_G : G →* Multiplicative A`
on `δ ∈ G`, coinciding with `TauCeti.KottwitzSet.kottwitzInvariant` on `[δ] ∈ B(G)`. -/
@[expose] def kottwitzKappa (κ : G →* Multiplicative A) (δ : G) : A :=
  Multiplicative.toAdd (κ δ)

@[grind =]
theorem kottwitzKappa_rightSigmaConj (κ : G →* Multiplicative A)
    (hκ : ∀ g : G, κ (σ g) = κ g) (g δ : G) :
    kottwitzKappa κ (rightSigmaConj σ g δ) = kottwitzKappa κ δ := by
  simp only [kottwitzKappa, rightSigmaConj, map_mul, map_inv, hκ g, toAdd_mul, toAdd_inv]
  abel

theorem kottwitzKappa_eq_of_isRightSigmaConj (κ : G →* Multiplicative A)
    (hκ : ∀ g : G, κ (σ g) = κ g) {δ₁ δ₂ : G} (h : IsRightSigmaConj σ δ₁ δ₂) :
    kottwitzKappa κ δ₁ = kottwitzKappa κ δ₂ := by
  rcases h with ⟨g, rfl⟩
  exact (kottwitzKappa_rightSigmaConj κ hκ g δ₁).symm

theorem kottwitzKappa_eq_on_kottwitzSet (κ : G →* Multiplicative A)
    (hκ : ∀ g : G, κ (σ g) = κ g) (δ : G) :
    Multiplicative.toAdd
      (TauCeti.KottwitzSet.kottwitzInvariant κ hκ (TauCeti.KottwitzSet.mk δ)) =
      kottwitzKappa κ δ := by
  rw [TauCeti.KottwitzSet.kottwitzInvariant_mk]
  rfl

theorem kottwitzKappa_frobNorm (κ : G →* Multiplicative A)
    (hκ : ∀ g : G, κ (σ g) = κ g) (m : ℕ) (δ : G) :
    kottwitzKappa κ (frobNorm σ m δ) = m • kottwitzKappa κ δ := by
  have hiter : ∀ k : ℕ, κ ((σ^[k]) δ) = κ δ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hκ, ih]
  induction m with
  | zero => simp [kottwitzKappa]
  | succ m ih =>
    rw [frobNorm_succ, kottwitzKappa, map_mul, toAdd_mul]
    change kottwitzKappa κ (frobNorm σ m δ) + Multiplicative.toAdd (κ ((σ^[m]) δ)) =
      (m + 1) • kottwitzKappa κ δ
    rw [ih, hiter m, succ_nsmul]
    rfl

end KottwitzInvariant

/-! ### 3. PEL Kottwitz Triples $(\gamma_0; \gamma, \delta)$ and Equivalence Relation -/

section KottwitzTriples

/-- A Kottwitz triple `(γ₀; γ, δ)` of Frobenius degree `r` (`m = r * [k_w : 𝔽_p]`):
rational element `γ₀ ∈ G(ℚ)`, away-from-`p` adelic element `γ ∈ G(𝔸_f^p)`, and
crystalline `p`-adic element `δ ∈ G(L_m)`. -/
@[ext]
structure KottwitzTriple (G_Q : Type u) (G_Af : Type v) (G_Lm : Type w) where
  /-- Rational semisimple conjugacy element `γ₀ ∈ G(ℚ)`. -/
  gamma0 : G_Q
  /-- Away-from-`p` adelic element `γ ∈ G(𝔸_f^p)`. -/
  gammaAway : G_Af
  /-- Unramified `p`-adic element `δ ∈ G(L_m)`. -/
  delta : G_Lm

/-- Right conjugation action on a Kottwitz triple by `(gAway, gLm) ∈ G(𝔸_f^p) × G(L_m)`
while fixing `γ₀`: `γ ↦ gAway⁻¹ * γ * gAway` and `δ ↦ gLm⁻¹ * δ * σ(gLm)`. -/
@[expose] def KottwitzTriple.conjBy {G_Q : Type u} {G_Af : Type v} {G_Lm : Type w}
    [Group G_Af] [Group G_Lm] (σ : G_Lm →* G_Lm)
    (t : KottwitzTriple G_Q G_Af G_Lm) (gAway : G_Af) (gLm : G_Lm) :
    KottwitzTriple G_Q G_Af G_Lm where
  gamma0 := t.gamma0
  gammaAway := gAway⁻¹ * t.gammaAway * gAway
  delta := rightSigmaConj σ gLm t.delta

@[simp, grind =]
theorem KottwitzTriple.conjBy_one {G_Q : Type u} {G_Af : Type v} {G_Lm : Type w}
    [Group G_Af] [Group G_Lm] (σ : G_Lm →* G_Lm) (t : KottwitzTriple G_Q G_Af G_Lm) :
    t.conjBy σ 1 1 = t := by
  ext <;> simp [KottwitzTriple.conjBy]

@[simp, grind =]
theorem KottwitzTriple.conjBy_mul {G_Q : Type u} {G_Af : Type v} {G_Lm : Type w}
    [Group G_Af] [Group G_Lm] (σ : G_Lm →* G_Lm) (t : KottwitzTriple G_Q G_Af G_Lm)
    (gAway₁ gAway₂ : G_Af) (gLm₁ gLm₂ : G_Lm) :
    t.conjBy σ (gAway₁ * gAway₂) (gLm₁ * gLm₂) =
      (t.conjBy σ gAway₁ gLm₁).conjBy σ gAway₂ gLm₂ := by
  ext <;> simp [KottwitzTriple.conjBy, mul_assoc]

/-- Equivalence of Kottwitz triples `(γ₀; γ, δ)` relative to a stable conjugacy relation
`IsStablyConj` on `G(ℚ)` and unramified Frobenius `σ` on `G(L_m)`:
stable conjugacy on `γ₀`, `G(𝔸_f^p)`-conjugacy on `γ`, and `σ`-conjugacy on `δ`. -/
@[expose] def KottwitzTripleEquiv {G_Q : Type u} {G_Af : Type v} {G_Lm : Type w}
    [Group G_Af] [Group G_Lm] (IsStablyConj : G_Q → G_Q → Prop) (σ : G_Lm →* G_Lm)
    (t₁ t₂ : KottwitzTriple G_Q G_Af G_Lm) : Prop :=
  IsStablyConj t₁.gamma0 t₂.gamma0 ∧
    IsConj t₁.gammaAway t₂.gammaAway ∧
    IsRightSigmaConj σ t₁.delta t₂.delta

theorem equivalence_kottwitzTripleEquiv {G_Q : Type u} {G_Af : Type v} {G_Lm : Type w}
    [Group G_Af] [Group G_Lm] {IsStablyConj : G_Q → G_Q → Prop}
    (hSt : Equivalence IsStablyConj) (σ : G_Lm →* G_Lm) :
    Equivalence (KottwitzTripleEquiv (G_Af := G_Af) IsStablyConj σ) where
  refl t := ⟨hSt.refl t.gamma0, IsConj.refl t.gammaAway,
    (equivalence_isRightSigmaConj σ).refl t.delta⟩
  symm := fun ⟨h₀, hA, hδ⟩ ↦ ⟨hSt.symm h₀, hA.symm,
    (equivalence_isRightSigmaConj σ).symm hδ⟩
  trans := fun ⟨h₀₁, hA₁, hδ₁⟩ ⟨h₀₂, hA₂, hδ₂⟩ ↦
    ⟨hSt.trans h₀₁ h₀₂, hA₁.trans hA₂, (equivalence_isRightSigmaConj σ).trans hδ₁ hδ₂⟩

/-- Setoid of equivalence classes of Kottwitz triples `(γ₀; γ, δ)`. -/
@[expose, instance_reducible]
def kottwitzTripleSetoid {G_Q : Type u} {G_Af : Type v} {G_Lm : Type w}
    [Group G_Af] [Group G_Lm] {IsStablyConj : G_Q → G_Q → Prop}
    (hSt : Equivalence IsStablyConj) (σ : G_Lm →* G_Lm) :
    Setoid (KottwitzTriple G_Q G_Af G_Lm) :=
  ⟨KottwitzTripleEquiv IsStablyConj σ, equivalence_kottwitzTripleEquiv hSt σ⟩

/-- Quotient of equivalence classes of Kottwitz triples `(γ₀; γ, δ)`. -/
@[expose] def KottwitzTripleClass {G_Q : Type u} {G_Af : Type v} {G_Lm : Type w}
    [Group G_Af] [Group G_Lm] {IsStablyConj : G_Q → G_Q → Prop}
    (hSt : Equivalence IsStablyConj) (σ : G_Lm →* G_Lm) : Type _ :=
  Quotient (kottwitzTripleSetoid (G_Af := G_Af) hSt σ)

theorem KottwitzTriple.conjBy_equiv {G_Q : Type u} {G_Af : Type v} {G_Lm : Type w}
    [Group G_Af] [Group G_Lm] {IsStablyConj : G_Q → G_Q → Prop}
    (hSt : Equivalence IsStablyConj) (σ : G_Lm →* G_Lm)
    (t : KottwitzTriple G_Q G_Af G_Lm) (gAway : G_Af) (gLm : G_Lm) :
    KottwitzTripleEquiv IsStablyConj σ t (t.conjBy σ gAway gLm) :=
  ⟨hSt.refl t.gamma0,
    ⟨⟨gAway⁻¹, gAway, inv_mul_cancel gAway, mul_inv_cancel gAway⟩,
      by simp [SemiconjBy, KottwitzTriple.conjBy, mul_assoc]⟩,
    ⟨gLm, rfl⟩⟩

/-- Local/rational admissibility predicate on a Kottwitz triple `(γ₀; γ, δ)` at total degree
`m = r [k_w : 𝔽_p]` (prior to imposing Kottwitz's global cohomological obstruction condition
`α(γ₀; γ, δ) = 1`):
1. `γ₀` is `ℝ`-elliptic (`IsEllipticR`);
2. `γ` matches `γ₀` away from `p` (`MatchesAway`);
3. `N_m(δ)` matches `γ₀` at `p` (`MatchesNorm`);
4. `κ_G([δ]) = -μ_h^♮` in `X^*(Z(Ĝ)^{Γ_p})`;
5. `ν_δ ∈ kottwitzSet μ_h`, i.e., `ν_δ` is nondecreasing and lies above `μ_h` in the polygon
   dominance order (`PolygonLE μ_h (ν δ)`). -/
@[expose] def IsAdmissibleKottwitzTriple
    {G_Q : Type u} {G_Af : Type v} {G_Lm : Type w} {A : Type z}
    [Group G_Lm] [AddCommGroup A] {d : ℕ}
    (σ : G_Lm →* G_Lm) (m : ℕ)
    (IsEllipticR : G_Q → Prop)
    (MatchesAway : G_Q → G_Af → Prop)
    (MatchesNorm : G_Q → G_Lm → Prop)
    (κ_G : G_Lm →* Multiplicative A) (muSharp : A)
    (μ_h : Fin d → ℚ) (ν : G_Lm → Fin d → ℚ)
    (t : KottwitzTriple G_Q G_Af G_Lm) : Prop :=
  IsEllipticR t.gamma0 ∧
    MatchesAway t.gamma0 t.gammaAway ∧
    MatchesNorm t.gamma0 (frobNorm σ m t.delta) ∧
    kottwitzKappa κ_G t.delta = -muSharp ∧
    ν t.delta ∈ kottwitzSet μ_h

/-- Conditional invariance of `IsAdmissibleKottwitzTriple` under `KottwitzTripleEquiv`:
given `σ^m = id` (`hσ`), `σ`-invariance of `κ_G` (`hκ`), and compatibility of the abstract
predicates `IsEllipticR`, `MatchesAway`, `MatchesNorm` and slope map `ν` (`hEll`, `hAway`, `hNorm`,
`hν`), equivalence preserves local admissibility. Unconditionally (under `hσ` and `hκ`), the proof
establishes conjugacy of `frobNorm σ m` and invariance of `kottwitzKappa κ_G`. -/
theorem isAdmissibleKottwitzTriple_respects_equiv
    {G_Q : Type u} {G_Af : Type v} {G_Lm : Type w} {A : Type z}
    [Group G_Af] [Group G_Lm] [AddCommGroup A] {d : ℕ}
    {IsStablyConj : G_Q → G_Q → Prop} {σ : G_Lm →* G_Lm} {m : ℕ}
    (hσ : ∀ g : G_Lm, (σ^[m]) g = g)
    {IsEllipticR : G_Q → Prop}
    (hEll : ∀ {γ₁ γ₂}, IsStablyConj γ₁ γ₂ → IsEllipticR γ₁ → IsEllipticR γ₂)
    {MatchesAway : G_Q → G_Af → Prop}
    (hAway : ∀ {γ₁ γ₂ g₁ g₂}, IsStablyConj γ₁ γ₂ → IsConj g₁ g₂ →
      MatchesAway γ₁ g₁ → MatchesAway γ₂ g₂)
    {MatchesNorm : G_Q → G_Lm → Prop}
    (hNorm : ∀ {γ₁ γ₂ n₁ n₂}, IsStablyConj γ₁ γ₂ → IsConj n₁ n₂ →
      MatchesNorm γ₁ n₁ → MatchesNorm γ₂ n₂)
    {κ_G : G_Lm →* Multiplicative A} (hκ : ∀ g, κ_G (σ g) = κ_G g)
    {muSharp : A} {μ_h : Fin d → ℚ} {ν : G_Lm → Fin d → ℚ}
    (hν : ∀ {δ₁ δ₂}, IsRightSigmaConj σ δ₁ δ₂ → ν δ₁ = ν δ₂)
    {t₁ t₂ : KottwitzTriple G_Q G_Af G_Lm}
    (heqv : KottwitzTripleEquiv IsStablyConj σ t₁ t₂)
    (hadm : IsAdmissibleKottwitzTriple σ m IsEllipticR MatchesAway MatchesNorm
      κ_G muSharp μ_h ν t₁) :
    IsAdmissibleKottwitzTriple σ m IsEllipticR MatchesAway MatchesNorm
      κ_G muSharp μ_h ν t₂ := by
  rcases heqv with ⟨h₀, hA, hδ⟩
  rcases hadm with ⟨hE, hM, hN, hK, hP⟩
  refine ⟨hEll h₀ hE, hAway h₀ hA hM, ?_, ?_, ?_⟩
  · exact hNorm h₀ (isConj_frobNorm_of_isRightSigmaConj σ hσ hδ) hN
  · rw [← kottwitzKappa_eq_of_isRightSigmaConj κ_G hκ hδ]
    exact hK
  · rw [← hν hδ]
    exact hP

end KottwitzTriples

/-! ### 4. KHT Signature $(1, n - 1)$ Newton Polygon Classification -/

section KHTNewtonClassification

/-- The minuscule Hodge vector `(0, ..., 0, 1) : Fin n → ℚ` in nondecreasing order
for KHT signature `(1, n - 1)` when `1 ≤ n`. -/
@[expose] def khtHodgeVec (n : ℕ) : Fin n → ℚ :=
  fun i ↦ if (i : ℕ) + 1 < n then 0 else 1

theorem monotone_khtHodgeVec (n : ℕ) : Monotone (khtHodgeVec n) := by
  intro i j hij
  simp only [khtHodgeVec]
  split_ifs with hi hj hj
  · exact le_rfl
  · norm_num
  · omega
  · exact le_rfl

theorem sum_khtHodgeVec {n : ℕ} (hn : 1 ≤ n) : ∑ i : Fin n, khtHodgeVec n i = 1 := by
  cases n with
  | zero => omega
  | succ m =>
    have hfin : (Finset.univ : Finset (Fin (m + 1))) =
        insert ⟨m, Nat.lt_succ_self m⟩ (Finset.univ.erase ⟨m, Nat.lt_succ_self m⟩) := by
      rw [Finset.insert_erase (Finset.mem_univ _)]
    rw [hfin, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hlast : khtHodgeVec (m + 1) ⟨m, Nat.lt_succ_self m⟩ = 1 := by
      simp [khtHodgeVec]
    have hrest : ∑ i ∈ Finset.univ.erase ⟨m, Nat.lt_succ_self m⟩, khtHodgeVec (m + 1) i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : i ≠ ⟨m, Nat.lt_succ_self m⟩ := (Finset.mem_erase.mp hi).1
      have hlt : (i : ℕ) + 1 < m + 1 := by
        have := i.isLt
        have : (i : ℕ) ≠ m := fun heq ↦ hne (Fin.ext heq)
        omega
      simp [khtHodgeVec, hlt]
    rw [hlast, hrest, add_zero]

/-- Characterization of `kottwitzSet (khtHodgeVec n)` for `1 ≤ n`:
a vector `ν : Fin n → ℚ` lies in `kottwitzSet (khtHodgeVec n)` iff `Monotone ν`,
`0 ≤ ν i ≤ 1` for all `i`, and `∑ i, ν i = 1`. -/
theorem mem_kottwitzSet_khtSignature_iff {n : ℕ} (hn : 1 ≤ n) {ν : Fin n → ℚ} :
    ν ∈ kottwitzSet (khtHodgeVec n) ↔
      Monotone ν ∧ (∀ i : Fin n, 0 ≤ ν i ∧ ν i ≤ 1) ∧ ∑ i : Fin n, ν i = 1 := by
  cases n with
  | zero => omega
  | succ m =>
    have heq : khtHodgeVec (m + 1) = unitaryHodgeVec m 1 := by
      ext i
      simp only [khtHodgeVec, unitaryHodgeVec_apply]
      have hiff : (i : ℕ) + 1 < m + 1 ↔ (i : ℕ) < m := by omega
      simp [hiff]
    rw [heq, mem_kottwitzSet_unitaryHodgeVec_iff, Nat.cast_one]

/-- The `h`-th Dieudonné–Manin Newton polygon `(0, ..., 0, 1/h, ..., 1/h) : Fin n → ℚ`
for KHT signature `(1, n - 1)` (`1 ≤ h ≤ n`), with `n - h` étale slopes `0` and `h` connected
slopes `1 / h` (from `h = 1` ordinary to `h = n` basic/supersingular). -/
@[expose] def khtNewtonPolygon (n h : ℕ) : Fin n → ℚ :=
  fun i ↦ if (i : ℕ) < n - h then 0 else (1 : ℚ) / (h : ℚ)

@[grind =]
theorem khtNewtonPolygon_apply (n h : ℕ) (i : Fin n) :
    khtNewtonPolygon n h i = if (i : ℕ) < n - h then 0 else (1 : ℚ) / (h : ℚ) := rfl

theorem khtNewtonPolygon_one {n : ℕ} :
    khtNewtonPolygon n 1 = khtHodgeVec n := by
  ext i
  simp only [khtNewtonPolygon_apply, khtHodgeVec, Nat.cast_one, div_one]
  have hi := i.isLt
  by_cases h : (i : ℕ) < n - 1
  · have h' : (i : ℕ) + 1 < n := by omega
    simp [h, h']
  · have h' : ¬((i : ℕ) + 1 < n) := by omega
    simp [h, h']

theorem khtNewtonPolygon_self {n : ℕ} :
    khtNewtonPolygon n n = fun _ ↦ (1 : ℚ) / (n : ℚ) := by
  ext i
  simp [khtNewtonPolygon_apply]

theorem monotone_khtNewtonPolygon (n h : ℕ) : Monotone (khtNewtonPolygon n h) := by
  intro i j hij
  simp only [khtNewtonPolygon_apply]
  split_ifs with hi hj hj
  · exact le_rfl
  · positivity
  · omega
  · exact le_rfl

private lemma card_filter_ge_lt {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ a ≤ (i : ℕ) ∧ (i : ℕ) < b).card = b - a := by
  have himg : (Finset.univ.filter fun i : Fin n ↦ a ≤ (i : ℕ) ∧ (i : ℕ) < b) =
      (Finset.univ : Finset (Fin (b - a))).image (fun t ↦ ⟨a + (t : ℕ), by omega⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ⟨hlow, hhi⟩
      refine ⟨⟨(i : ℕ) - a, by omega⟩, Fin.ext ?_⟩
      dsimp
      omega
    · rintro ⟨t, rfl⟩
      dsimp
      omega
  rw [himg, Finset.card_image_of_injective _ (fun x y hxy ↦ Fin.ext (by
    have := congrArg Fin.val hxy
    dsimp at this
    omega)), Finset.card_fin]

private lemma sum_step_const_tail {n m : ℕ} {f : Fin n → ℚ} {s : ℚ}
    (hm : m ≤ n) (hf : ∀ i : Fin n, f i = if (i : ℕ) < m then 0 else s) :
    ∑ i : Fin n, f i = ((n - m : ℕ) : ℚ) * s := by
  have hsplit : (Finset.univ : Finset (Fin n)) =
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m) ∪
      (Finset.univ.filter fun i : Fin n ↦ m ≤ (i : ℕ) ∧ (i : ℕ) < n) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    have hi := i.isLt
    omega
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m)
      (Finset.univ.filter fun i : Fin n ↦ m ≤ (i : ℕ) ∧ (i : ℕ) < n) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hs1 : ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m), f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hf i, hi]
  have hs2 : ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ m ≤ (i : ℕ) ∧ (i : ℕ) < n), f i =
      ((n - m : ℕ) : ℚ) * s := by
    calc
      ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ m ≤ (i : ℕ) ∧ (i : ℕ) < n), f i
        = ∑ _i ∈ (Finset.univ.filter fun i : Fin n ↦ m ≤ (i : ℕ) ∧ (i : ℕ) < n), s := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hnot : ¬(i : ℕ) < m := by omega
          simp [hf i, hnot]
      _ = ((n - m : ℕ) : ℚ) * s := by
          rw [Finset.sum_const, card_filter_ge_lt hm le_rfl, nsmul_eq_mul]
  rw [hs1, zero_add, hs2]

private lemma prefixSum_step_const_tail {n m k : ℕ} {f : Fin n → ℚ} {s : ℚ}
    (hk : k ≤ n) (hf : ∀ i : Fin n, f i = if (i : ℕ) < m then 0 else s) :
    TauCeti.prefixSum k f = if k ≤ m then 0 else ((k - m : ℕ) : ℚ) * s := by
  rw [TauCeti.prefixSum_def]
  by_cases hkm : k ≤ m
  · simp only [hkm, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hlt : (i : ℕ) < m := lt_of_lt_of_le hi hkm
    simp [hf i, hlt]
  · simp only [hkm, ↓reduceIte]
    have hmk : m ≤ k := by omega
    have hsub_eq : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) =
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m) ∪
        (Finset.univ.filter fun i : Fin n ↦ m ≤ (i : ℕ) ∧ (i : ℕ) < k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m)
        (Finset.univ.filter fun i : Fin n ↦ m ≤ (i : ℕ) ∧ (i : ℕ) < k) := by
      rw [Finset.disjoint_left]
      intro i ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      omega
    rw [hsub_eq, Finset.sum_union hdisj]
    have hz : ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m), f i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hf i, hi]
    have hpos : ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ m ≤ (i : ℕ) ∧ (i : ℕ) < k), f i =
        ((k - m : ℕ) : ℚ) * s := by
      calc
        ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ m ≤ (i : ℕ) ∧ (i : ℕ) < k), f i
          = ∑ _i ∈ (Finset.univ.filter fun i : Fin n ↦ m ≤ (i : ℕ) ∧ (i : ℕ) < k), s := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hnot : ¬(i : ℕ) < m := by omega
            simp [hf i, hnot]
        _ = ((k - m : ℕ) : ℚ) * s := by
            rw [Finset.sum_const, card_filter_ge_lt hmk hk, nsmul_eq_mul]
    rw [hz, zero_add, hpos]

theorem sum_khtNewtonPolygon {n h : ℕ} (hh : 1 ≤ h) (hhn : h ≤ n) :
    ∑ i : Fin n, khtNewtonPolygon n h i = 1 := by
  have hsum := sum_step_const_tail (n := n) (m := n - h) (s := (1 : ℚ) / (h : ℚ))
    (Nat.sub_le n h) (fun i ↦ khtNewtonPolygon_apply n h i)
  have hsub : n - (n - h) = h := Nat.sub_sub_self hhn
  have hne : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, hsub, mul_one_div_cancel hne]

/-- Every KHT Dieudonné–Manin Newton polygon `khtNewtonPolygon n h` (`1 ≤ h ≤ n`) belongs
to `kottwitzSet (khtHodgeVec n)`. -/
theorem khtNewtonPolygon_mem_kottwitzSet {n h : ℕ} (hh : 1 ≤ h) (hhn : h ≤ n) :
    khtNewtonPolygon n h ∈ kottwitzSet (khtHodgeVec n) := by
  rw [mem_kottwitzSet_khtSignature_iff (by omega)]
  refine ⟨monotone_khtNewtonPolygon n h, fun i ↦ ?_, sum_khtNewtonPolygon hh hhn⟩
  simp only [khtNewtonPolygon_apply]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · have hq : (1 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh
    exact ⟨by positivity, div_le_one_of_le₀ hq (by positivity)⟩

/-- Strict Mazur dominance along the Newton stratification `1 ≤ h₁ < h₂ ≤ n`:
`khtNewtonPolygon n h₁ ≤ khtNewtonPolygon n h₂` and `¬ PolygonLE (khtNewtonPolygon n h₂) ...`. -/
theorem khtNewtonPolygon_strictChain {n h₁ h₂ : ℕ} (h1 : 1 ≤ h₁) (h12 : h₁ < h₂) (h2n : h₂ ≤ n) :
    PolygonLE (khtNewtonPolygon n h₁) (khtNewtonPolygon n h₂) ∧
      ¬ PolygonLE (khtNewtonPolygon n h₂) (khtNewtonPolygon n h₁) := by
  have hle : PolygonLE (khtNewtonPolygon n h₁) (khtNewtonPolygon n h₂) := by
    rw [polygonLE_iff_forall_le]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [prefixSum_step_const_tail hk (fun i ↦ khtNewtonPolygon_apply n h₁ i),
        prefixSum_step_const_tail hk (fun i ↦ khtNewtonPolygon_apply n h₂ i)]
      by_cases hk1 : k ≤ n - h₁ <;> by_cases hk2 : k ≤ n - h₂
      · simp [hk1, hk2]
      · simp only [hk1, ↓reduceIte, hk2]; positivity
      · omega
      · simp only [hk1, ↓reduceIte, hk2, mul_one_div]
        have hh1pos : (0 : ℚ) < (h₁ : ℚ) := by exact_mod_cast (by omega : 0 < h₁)
        have hh2pos : (0 : ℚ) < (h₂ : ℚ) := by exact_mod_cast (by omega : 0 < h₂)
        rw [div_le_div_iff₀ hh1pos hh2pos]
        have hnat : (k - (n - h₁)) * h₂ ≤ (k - (n - h₂)) * h₁ := by
          zify [show n - h₁ ≤ k by omega, show n - h₂ ≤ k by omega, h2n,
            show h₁ ≤ n by omega]
          nlinarith
        exact_mod_cast hnat
    · rw [sum_khtNewtonPolygon h1 (by omega), sum_khtNewtonPolygon (by omega) h2n]
  refine ⟨hle, fun hge ↦ ?_⟩
  have heq := PolygonLE.antisymm hle hge
  have hlast := congr_fun heq ⟨n - 1, by omega⟩
  have hn1 : ¬(n - 1 < n - h₁) := by omega
  have hn2 : ¬(n - 1 < n - h₂) := by omega
  simp only [khtNewtonPolygon_apply, hn1, ↓reduceIte, hn2, one_div, inv_inj] at hlast
  have : h₁ = h₂ := by exact_mod_cast hlast
  omega

/-- Complete classification of Dieudonné–Manin Newton polygons for KHT signature `(1, n - 1)`:
if `ν ∈ kottwitzSet (khtHodgeVec n)` has a single positive isoclinic block of height `h`
(`1 ≤ h ≤ n`) on the last `h` coordinates and `0` on the first `n - h` coordinates,
then `ν = khtNewtonPolygon n h`. Conversely, the all-zero slope vector `0` is excluded from
`kottwitzSet (khtHodgeVec n)` for `1 ≤ n`. -/
theorem khtDieudonneManin_classification {n : ℕ} (hn : 1 ≤ n) :
    ((0 : Fin n → ℚ) ∉ kottwitzSet (khtHodgeVec n)) ∧
      (∀ h : ℕ, 1 ≤ h → h ≤ n → khtNewtonPolygon n h ∈ kottwitzSet (khtHodgeVec n)) ∧
      (∀ {h : ℕ} {s : ℚ} {ν : Fin n → ℚ}, 1 ≤ h → h ≤ n →
        ν ∈ kottwitzSet (khtHodgeVec n) →
        (∀ i : Fin n, ν i = if (i : ℕ) < n - h then 0 else s) →
        ν = khtNewtonPolygon n h) := by
  refine ⟨?_, fun h hh hhn ↦ khtNewtonPolygon_mem_kottwitzSet hh hhn, ?_⟩
  · rw [mem_kottwitzSet_khtSignature_iff hn]
    intro ⟨_, _, hsum⟩
    simp at hsum
  · intro h s ν hh hhn hν hform
    have hsum := (mem_kottwitzSet_khtSignature_iff hn).mp hν |>.2.2
    have heval := sum_step_const_tail (Nat.sub_le n h) hform
    rw [Nat.sub_sub_self hhn] at heval
    have hhne : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs_eq : s = 1 / (h : ℚ) := eq_div_of_mul_eq hhne (by linarith)
    ext i
    rw [hform i, hs_eq, khtNewtonPolygon_apply]

end KHTNewtonClassification

/-! ### 5. Non-Vacuity Examples (Unnamed Sanity Checks) -/

section Examples

example :
    PolygonLE (khtNewtonPolygon 3 1) (khtNewtonPolygon 3 2) ∧
      PolygonLE (khtNewtonPolygon 3 2) (khtNewtonPolygon 3 3) ∧
      (0 : Fin 3 → ℚ) ∉ kottwitzSet (khtHodgeVec 3) :=
  ⟨(khtNewtonPolygon_strictChain (n := 3) (by omega) (by omega) (by omega)).1,
    (khtNewtonPolygon_strictChain (n := 3) (by omega) (by omega) (by omega)).1,
    (khtDieudonneManin_classification (n := 3) (by omega)).1⟩

example :
    let σ := MonoidHom.id (Multiplicative ℤ)
    let t : KottwitzTriple (Multiplicative ℤ) (Multiplicative ℤ) (Multiplicative ℤ) :=
      ⟨Multiplicative.ofAdd 2, Multiplicative.ofAdd 2, Multiplicative.ofAdd 1⟩
    let g₁ := Multiplicative.ofAdd (3 : ℤ)
    let g₂ := Multiplicative.ofAdd (5 : ℤ)
    t.conjBy σ (g₁ * g₂) (g₁ * g₂) = (t.conjBy σ g₁ g₁).conjBy σ g₂ g₂ ∧
      IsAdmissibleKottwitzTriple σ 2 (fun γ₀ ↦ γ₀ = Multiplicative.ofAdd 2)
        (fun γ₀ γ ↦ γ₀ = γ) (fun γ₀ n ↦ γ₀ = n)
        (MonoidHom.id (Multiplicative ℤ)) (-1 : ℤ)
        (khtHodgeVec 2) (fun _ ↦ khtNewtonPolygon 2 2) (t.conjBy σ g₁ g₁) := by
  intro σ t g₁ g₂
  refine ⟨KottwitzTriple.conjBy_mul σ t g₁ g₂ g₁ g₁, ?_⟩
  have hadm : IsAdmissibleKottwitzTriple σ 2 (fun γ₀ ↦ γ₀ = Multiplicative.ofAdd 2)
      (fun γ₀ γ ↦ γ₀ = γ) (fun γ₀ n ↦ γ₀ = n)
      (MonoidHom.id (Multiplicative ℤ)) (-1 : ℤ)
      (khtHodgeVec 2) (fun _ ↦ khtNewtonPolygon 2 2) t := by
    refine ⟨rfl, rfl, ?_, ?_, khtNewtonPolygon_mem_kottwitzSet (by omega) (by omega)⟩
    · dsimp [t, σ, frobNorm]
      rfl
    · simp [t, kottwitzKappa]
  exact isAdmissibleKottwitzTriple_respects_equiv
    (IsStablyConj := (· = ·))
    (fun _ ↦ rfl)
    (fun h ↦ h ▸ id)
    (fun h₀ hA hm ↦ h₀ ▸ (hm.trans (isConj_iff_eq.mp hA)))
    (fun h₀ hN hm ↦ h₀ ▸ (hm.trans (isConj_iff_eq.mp hN)))
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    (KottwitzTriple.conjBy_equiv (IsStablyConj := (· = ·))
      ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ σ t g₁ g₁)
    hadm

end Examples

end PaperLib.AlgebraicGeometry.ShimuraVariety.KottwitzIsogenyFixedPointSum
