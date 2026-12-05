module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring

/-!
# Group 1-Cocycles, Inflation–Restriction, Sah's Lemma, and $\mathrm{GL}_2(\mathbb{F}_p)$ Vanishing

This module develops the group-cohomological foundations underlying Taylor–Wiles auxiliary prime
systems for two-dimensional residual Galois representations with large image:

1. **Inhomogeneous $1$-cocycles, $1$-coboundaries, $H^0(G, M)$, and $H^1(G, M)$**:
   We construct `OneCocycle ρ` ($Z^1(G, M)$), `coboundaryMap ρ`, `OneCoboundary ρ` ($B^1(G, M)$),
   `ZerothCohomology ρ` ($M^G$), and `FirstCohomology ρ` ($H^1(G, M)$), prove identity, inversion,
   and conjugation laws, and prove `finrank` exactness of $0 \to M^G \to M \to B^1(G, M) \to 0$.
2. **Inflation–restriction exact sequence**:
   For $N \trianglelefteq G$ with $N \le \ker \rho$, we construct `quotientRep`, `inflationMap`,
   `EquivariantHom`, and `resToHom`, proving exactness of $0 \to H^1(G/N, M) \to H^1(G, M) \to
   \mathrm{Hom}_{G/N}(N, M)$ and injectivity of restriction whenever $H^1(G/N, M) = 0$.
3. **Sah's central vanishing lemma and coprime Maschke averaging**:
   We prove Sah's Lemma (`h1_subsingleton_of_central_automorphism`) and finite-group coprime
   averaging vanishing (`h1_subsingleton_of_card_unit`).
4. **$\mathrm{GL}_2(\mathbb{F}_p)$ on cyclotomic-twisted $\mathrm{ad}^0(1)$ for primes $p \ge 5$**:
   On the $3$-dimensional trace-zero space `TracelessMatTwo` with determinant-twisted adjoint
   action `adZeroTwistedRep` ($g \cdot X = \det(g)\,g X g^{-1}$), we characterize
   $Z(\mathrm{GL}_2(k)) = \{\mathrm{diag}(u, u) \mid u \in k^\times\}$ and show that for every
   prime $p \ge 5$ (including $p = 5$), $\mathrm{diag}(2, 2)$ acts as multiplication by
   $4 \not\equiv 1 \pmod p$, forcing $H^0 = 0$ and $H^1 = 0$.
5. **Non-vacuity witnesses ($p = 5, 7$) and sharpness counterexamples ($p$-groups and $p = 3$)**:
   We construct unconditional witnesses at $p = 5$ and $p = 7$, prove $H^1(\mathbb{Z}/p\mathbb{Z},
   \mathbb{F}_p) \simeq \mathbb{F}_p$ (`trivial_action_p_group_h1_nontrivial`), and show that at
   $p = 3$ every central matrix in $\mathrm{GL}_2(\mathbb{F}_3)$ acts trivially on
   $\mathrm{ad}^0(1)$ (`p_eq_three_gl2_center_squares_to_one`).

## References

* R. Taylor and A. Wiles (1995), *Ring-theoretic properties of certain Hecke algebras*,
  Ann. of Math. 141, 553–572 (Lemma 3).
* A. Wiles (1995), *Modular elliptic curves and Fermat's Last Theorem*,
  Ann. of Math. 141, 443–551 (Lemma 1.12).
* H. Darmon, F. Diamond, and R. Taylor (1997), *Fermat's Last Theorem*,
  Current Developments in Math., 1–154 (Section 2.5, Sah's Lemma and Big Image).
* E. Cline, B. Parshall, and L. Scott (1975), *Cohomology of finite groups of Lie type, I*,
  Publ. Math. IHÉS 45, 169–191.

## Main declarations

* `OneCocycle`, `coboundaryMap`, `OneCoboundary`, `ZerothCohomology`, `FirstCohomology`
* `quotientRep`, `inflationMap`, `EquivariantHom`, `resToHom`, `inflation_restriction_exact`,
  `resToHom_injective_of_h1_quotient_subsingleton`
* `h1_subsingleton_of_central_automorphism`, `h1_subsingleton_of_central_scalar`,
  `h1_subsingleton_of_card_unit`
* `TracelessMatTwo`, `adZeroTwistedRep`, `scalarGL2`, `mem_center_gl2_iff_exists_scalarGL2`,
  `h1_gl2_adZeroTwisted_subsingleton`, `resToHom_injective_of_surjective_gl2`
* `trivial_action_p_group_h1_nontrivial`, `p_eq_three_gl2_center_squares_to_one`,
  `gl2_zmod5_big_image_witness`, `gl2_zmod7_big_image_witness`
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.CocyclesBigImage

/-! ### 1. Inhomogeneous 1-Cocycles, 1-Coboundaries, and First Cohomology -/

section CohomologyDefs

variable {G k M : Type*} [Group G] [CommRing k] [AddCommGroup M] [Module k M]

/-- The $k$-submodule $Z^1(G, M)$ of inhomogeneous $1$-cocycles $c \colon G \to M$ for a $k$-linear
representation $\rho \colon G \to \mathrm{Aut}_k(M)$, satisfying $c(gh) = c(g) + \rho(g)(c(h))$
(`\label{def:cbi-cohomology-groups}`). -/
def OneCocycle (ρ : G →* (M ≃ₗ[k] M)) : Submodule k (G → M) where
  carrier := {c : G → M | ∀ g h : G, c (g * h) = c g + ρ g (c h)}
  zero_mem' g h := by simp
  add_mem' {c₁ c₂} hc₁ hc₂ g h := by
    simp only [Pi.add_apply, hc₁ g h, hc₂ g h, map_add]
    abel
  smul_mem' a {c} hc g h := by
    simp only [Pi.smul_apply, hc g h, map_smul, smul_add]

/-- Evaluation of $c \in Z^1(G, M)$ at $g \in G$ (`\label{def:cbi-cohomology-groups}`). -/
def oneCocycleEval {ρ : G →* (M ≃ₗ[k] M)} (c : OneCocycle ρ) (g : G) : M := c.1 g

@[scoped simp] theorem mem_oneCocycle_iff {ρ : G →* (M ≃ₗ[k] M)} {c : G → M} :
    c ∈ OneCocycle ρ ↔ ∀ g h : G, c (g * h) = c g + ρ g (c h) := Iff.rfl

@[scoped simp] theorem oneCocycleEval_mk {ρ : G →* (M ≃ₗ[k] M)} (c : G → M)
    (hc : c ∈ OneCocycle ρ) (g : G) : oneCocycleEval (⟨c, hc⟩ : OneCocycle ρ) g = c g := rfl

@[scoped simp] theorem oneCocycleEval_zero {ρ : G →* (M ≃ₗ[k] M)} (g : G) :
    oneCocycleEval (0 : OneCocycle ρ) g = 0 := rfl

@[scoped simp] theorem oneCocycleEval_add {ρ : G →* (M ≃ₗ[k] M)} (c₁ c₂ : OneCocycle ρ) (g : G) :
    oneCocycleEval (c₁ + c₂) g = oneCocycleEval c₁ g + oneCocycleEval c₂ g := rfl

@[scoped simp] theorem oneCocycleEval_neg {ρ : G →* (M ≃ₗ[k] M)} (c : OneCocycle ρ) (g : G) :
    oneCocycleEval (-c) g = -oneCocycleEval c g := rfl

@[scoped simp] theorem oneCocycleEval_sub {ρ : G →* (M ≃ₗ[k] M)} (c₁ c₂ : OneCocycle ρ) (g : G) :
    oneCocycleEval (c₁ - c₂) g = oneCocycleEval c₁ g - oneCocycleEval c₂ g := rfl

@[scoped simp]
theorem oneCocycleEval_smul {ρ : G →* (M ≃ₗ[k] M)} (a : k) (c : OneCocycle ρ) (g : G) :
    oneCocycleEval (a • c) g = a • oneCocycleEval c g := rfl

@[ext] theorem oneCocycle_ext {ρ : G →* (M ≃ₗ[k] M)} {c₁ c₂ : OneCocycle ρ}
    (h : ∀ g : G, oneCocycleEval c₁ g = oneCocycleEval c₂ g) : c₁ = c₂ := Subtype.ext (funext h)

/-- The defining $1$-cocycle law $c(gh) = c(g) + \rho(g)(c(h))$
(`\label{lem:cbi-cocycle-identities}`). -/
theorem oneCocycleEval_mul {ρ : G →* (M ≃ₗ[k] M)} (c : OneCocycle ρ) (g h : G) :
    oneCocycleEval c (g * h) = oneCocycleEval c g + ρ g (oneCocycleEval c h) := c.2 g h

/-- Every inhomogeneous $1$-cocycle vanishes at $1 \in G$ (`\label{lem:cbi-cocycle-identities}`). -/
@[scoped simp] theorem oneCocycleEval_one {ρ : G →* (M ≃ₗ[k] M)} (c : OneCocycle ρ) :
    oneCocycleEval c 1 = 0 := by
  have h := oneCocycleEval_mul c 1 1
  rw [one_mul, map_one] at h
  change oneCocycleEval c 1 = oneCocycleEval c 1 + oneCocycleEval c 1 at h
  exact left_eq_add.mp h

/-- Identity $\rho(g)(c(g^{-1})) = -c(g)$ for $c \in Z^1(G, M)$
(`\label{lem:cbi-cocycle-identities}`). -/
theorem apply_oneCocycleEval_inv {ρ : G →* (M ≃ₗ[k] M)} (c : OneCocycle ρ) (g : G) :
    ρ g (oneCocycleEval c g⁻¹) = -oneCocycleEval c g := by
  have h := oneCocycleEval_mul c g g⁻¹
  rw [mul_inv_cancel, oneCocycleEval_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Inversion formula $c(g^{-1}) = -\rho(g^{-1})(c(g))$ for $c \in Z^1(G, M)$
(`\label{lem:cbi-cocycle-identities}`). -/
theorem oneCocycleEval_inv {ρ : G →* (M ≃ₗ[k] M)} (c : OneCocycle ρ) (g : G) :
    oneCocycleEval c g⁻¹ = -ρ g⁻¹ (oneCocycleEval c g) := by
  have h := oneCocycleEval_mul c g⁻¹ g
  rw [inv_mul_cancel, oneCocycleEval_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Right-quotient formula $c(g h^{-1}) = c(g) - \rho(g h^{-1})(c(h))$
(`\label{lem:cbi-cocycle-identities}`). -/
theorem oneCocycleEval_mul_inv {ρ : G →* (M ≃ₗ[k] M)} (c : OneCocycle ρ) (g h : G) :
    oneCocycleEval c (g * h⁻¹) = oneCocycleEval c g - ρ (g * h⁻¹) (oneCocycleEval c h) := by
  rw [oneCocycleEval_mul, oneCocycleEval_inv, map_neg, map_mul, mul_apply_eq_comp, sub_eq_add_neg]

/-- General conjugation expansion $c(g n g^{-1}) = c(g) + \rho(g)(c(n)) - \rho(g n g^{-1})(c(g))$
(`\label{lem:cbi-cocycle-identities}`). -/
theorem oneCocycleEval_conj {ρ : G →* (M ≃ₗ[k] M)} (c : OneCocycle ρ) (g n : G) :
    oneCocycleEval c (g * n * g⁻¹) =
      oneCocycleEval c g + ρ g (oneCocycleEval c n) - ρ (g * n * g⁻¹) (oneCocycleEval c g) := by
  rw [oneCocycleEval_mul_inv, oneCocycleEval_mul]

/-- When $n \in \ker \rho$, conjugation simplifies to $c(g n g^{-1}) = \rho(g)(c(n))$
(`\label{lem:cbi-cocycle-identities}`). -/
theorem oneCocycleEval_conj_of_mem_ker {ρ : G →* (M ≃ₗ[k] M)} (c : OneCocycle ρ)
    (g : G) {n : G} (hn : n ∈ ρ.ker) :
    oneCocycleEval c (g * n * g⁻¹) = ρ g (oneCocycleEval c n) := by
  have hn1 : ρ n = 1 := hn
  have hconj : ρ (g * n * g⁻¹) = 1 := by
    rw [map_mul, map_mul, hn1, mul_one, map_inv, mul_inv_cancel]
  rw [oneCocycleEval_conj, hconj]
  exact add_sub_cancel_left (oneCocycleEval c g) (ρ g (oneCocycleEval c n))

/-- The $k$-linear coboundary map $d^0 \colon M \to Z^1(G, M)$, $m \mapsto (g \mapsto \rho(g)m - m)$
(`\label{def:cbi-cohomology-groups}`). -/
def coboundaryMap (ρ : G →* (M ≃ₗ[k] M)) : M →ₗ[k] OneCocycle ρ where
  toFun m := ⟨fun g ↦ ρ g m - m, fun g h ↦ by
    dsimp only
    rw [map_mul, mul_apply_eq_comp, map_sub]
    abel⟩
  map_add' m₁ m₂ := Subtype.ext (funext fun g ↦ by
    change ρ g (m₁ + m₂) - (m₁ + m₂) = (ρ g m₁ - m₁) + (ρ g m₂ - m₂)
    rw [map_add]
    abel)
  map_smul' a m := Subtype.ext (funext fun g ↦ by
    change ρ g (a • m) - a • m = a • (ρ g m - m)
    rw [map_smul, smul_sub])

@[scoped simp] theorem oneCocycleEval_coboundaryMap (ρ : G →* (M ≃ₗ[k] M)) (m : M) (g : G) :
    oneCocycleEval (coboundaryMap ρ m) g = ρ g m - m := rfl

/-- The $k$-submodule $B^1(G, M) := \mathrm{im}(d^0) \subseteq Z^1(G, M)$ of $1$-coboundaries
(`\label{def:cbi-cohomology-groups}`). -/
def OneCoboundary (ρ : G →* (M ≃ₗ[k] M)) : Submodule k (OneCocycle ρ) :=
  LinearMap.range (coboundaryMap ρ)

/-- The $k$-submodule $H^0(G, M) = M^G := \ker(d^0) \subseteq M$ of $G$-invariants
(`\label{def:cbi-cohomology-groups}`). -/
def ZerothCohomology (ρ : G →* (M ≃ₗ[k] M)) : Submodule k M := LinearMap.ker (coboundaryMap ρ)

/-- The first cohomology $k$-module $H^1(G, M) := Z^1(G, M) / B^1(G, M)$
(`\label{def:cbi-cohomology-groups}`). -/
abbrev FirstCohomology (ρ : G →* (M ≃ₗ[k] M)) : Type _ := OneCocycle ρ ⧸ OneCoboundary ρ

/-- The canonical $k$-linear quotient map $Z^1(G, M) \to H^1(G, M)$
(`\label{def:cbi-cohomology-groups}`). -/
def firstCohomologyMk (ρ : G →* (M ≃ₗ[k] M)) : OneCocycle ρ →ₗ[k] FirstCohomology ρ :=
  (OneCoboundary ρ).mkQ

/-- Characterization $m \in H^0(G, M) \iff \forall g \in G,\, \rho(g)m = m$
(`\label{prop:cbi-coboundary-exact-finrank}`). -/
theorem mem_zerothCohomology_iff {ρ : G →* (M ≃ₗ[k] M)} {m : M} :
    m ∈ ZerothCohomology ρ ↔ ∀ g : G, ρ g m = m := by
  rw [ZerothCohomology, LinearMap.mem_ker]
  refine ⟨fun h g ↦ sub_eq_zero.mp (congrArg (fun c ↦ oneCocycleEval c g) h), fun h ↦ ?_⟩
  ext g
  simp only [oneCocycleEval_coboundaryMap, h g, sub_self, oneCocycleEval_zero]

/-- Characterization of $1$-coboundaries $c \in B^1(G, M)$
(`\label{prop:cbi-coboundary-exact-finrank}`). -/
theorem mem_oneCoboundary_iff {ρ : G →* (M ≃ₗ[k] M)} {c : OneCocycle ρ} :
    c ∈ OneCoboundary ρ ↔ ∃ m : M, ∀ g : G, oneCocycleEval c g = ρ g m - m := by
  rw [OneCoboundary, LinearMap.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, fun g ↦ oneCocycleEval_coboundaryMap ρ m g⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, oneCocycle_ext (fun g ↦ (oneCocycleEval_coboundaryMap ρ m g).trans (hm g).symm)⟩

/-- Vanishing criterion $[c] = 0 \in H^1(G, M) \iff c \in B^1(G, M)$
(`\label{prop:cbi-coboundary-exact-finrank}`). -/
theorem firstCohomologyMk_eq_zero_iff {ρ : G →* (M ≃ₗ[k] M)} (c : OneCocycle ρ) :
    firstCohomologyMk ρ c = 0 ↔ c ∈ OneCoboundary ρ := Submodule.Quotient.mk_eq_zero _

/-- First isomorphism $M / M^G \simeq_k B^1(G, M)$ induced by `coboundaryMap ρ`, witnessing
exactness of $0 \to M^G \to M \to B^1(G, M) \to 0$
(`\label{prop:cbi-coboundary-exact-finrank}`). -/
noncomputable def quotientZerothEquivCoboundary (ρ : G →* (M ≃ₗ[k] M)) :
    (M ⧸ ZerothCohomology ρ) ≃ₗ[k] OneCoboundary ρ := (coboundaryMap ρ).quotKerEquivRange

end CohomologyDefs

section CohomologyFinrank

variable {G k M : Type*} [Group G] [Field k] [AddCommGroup M] [Module k M]

/-- Dimension exactness $\dim_k H^0(G, M) + \dim_k B^1(G, M) = \dim_k M$ of
$0 \to M^G \to M \to B^1(G, M) \to 0$ (`\label{prop:cbi-coboundary-exact-finrank}`). -/
theorem finrank_zerothCohomology_add_finrank_oneCoboundary
    (ρ : G →* (M ≃ₗ[k] M)) [FiniteDimensional k M] :
    Module.finrank k (ZerothCohomology ρ) + Module.finrank k (OneCoboundary ρ) =
      Module.finrank k M := by
  have hq := Submodule.finrank_quotient_add_finrank (ZerothCohomology ρ)
  have he := (quotientZerothEquivCoboundary ρ).finrank_eq
  omega

/-- Dimension identity $\dim_k H^1(G, M) + \dim_k B^1(G, M) = \dim_k Z^1(G, M)$
(`\label{prop:cbi-coboundary-exact-finrank}`). -/
theorem finrank_firstCohomology_add_finrank_oneCoboundary
    (ρ : G →* (M ≃ₗ[k] M)) [FiniteDimensional k (OneCocycle ρ)] :
    Module.finrank k (FirstCohomology ρ) + Module.finrank k (OneCoboundary ρ) =
      Module.finrank k (OneCocycle ρ) := Submodule.finrank_quotient_add_finrank (OneCoboundary ρ)

/-- Euler-type dimension relation $\dim_k H^1 + \dim_k M = \dim_k Z^1 + \dim_k H^0$
(`\label{prop:cbi-coboundary-exact-finrank}`). -/
theorem finrank_firstCohomology_add_finrank_module
    (ρ : G →* (M ≃ₗ[k] M)) [FiniteDimensional k M] [FiniteDimensional k (OneCocycle ρ)] :
    Module.finrank k (FirstCohomology ρ) + Module.finrank k M =
      Module.finrank k (OneCocycle ρ) + Module.finrank k (ZerothCohomology ρ) := by
  have h1 := finrank_zerothCohomology_add_finrank_oneCoboundary ρ
  have h2 := finrank_firstCohomology_add_finrank_oneCoboundary ρ
  omega

end CohomologyFinrank

/-! ### 2. Inflation--Restriction Exact Sequence for $N \trianglelefteq G$ -/

section InflationRestriction

variable {G k M : Type*} [Group G] [CommRing k] [AddCommGroup M] [Module k M]

/-- Transport of $1$-cocycles along a group isomorphism $e \colon G_1 \simeq_* G_2$
(`\label{cor:cbi-res-injective-of-quotient-vanishing}`). -/
def oneCocycleCongrMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (ρ : G₂ →* (M ≃ₗ[k] M)) : OneCocycle (ρ.comp e.toMonoidHom) ≃ₗ[k] OneCocycle ρ where
  toFun c := ⟨fun g₂ ↦ oneCocycleEval c (e.symm g₂), fun g₂ h₂ ↦ by
    dsimp only
    rw [map_mul, oneCocycleEval_mul, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      e.apply_symm_apply]⟩
  invFun c := ⟨fun g₁ ↦ oneCocycleEval c (e g₁), fun g₁ h₁ ↦ by
    dsimp only
    rw [map_mul, oneCocycleEval_mul, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]⟩
  left_inv c := Subtype.ext (funext fun g₁ ↦ congrArg (oneCocycleEval c) (e.symm_apply_apply g₁))
  right_inv c := Subtype.ext (funext fun g₂ ↦ congrArg (oneCocycleEval c) (e.apply_symm_apply g₂))
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Transport of $H^1$ along a group isomorphism $e \colon G_1 \simeq_* G_2$
(`\label{cor:cbi-res-injective-of-quotient-vanishing}`). -/
def firstCohomologyCongrMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (ρ : G₂ →* (M ≃ₗ[k] M)) :
    FirstCohomology (ρ.comp e.toMonoidHom) ≃ₗ[k] FirstCohomology ρ :=
  Submodule.Quotient.equiv (OneCoboundary (ρ.comp e.toMonoidHom)) (OneCoboundary ρ)
    (oneCocycleCongrMulEquiv e ρ) (by
      ext c
      simp only [Submodule.mem_map, mem_oneCoboundary_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨c₀, ⟨m, hm⟩, rfl⟩
        refine ⟨m, fun g₂ ↦ ?_⟩
        change oneCocycleEval c₀ (e.symm g₂) = ρ g₂ m - m
        rw [hm (e.symm g₂), MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.apply_symm_apply]
      · rintro ⟨m, hm⟩
        refine ⟨(oneCocycleCongrMulEquiv e ρ).symm c, ⟨m, fun g₁ ↦ ?_⟩,
          (oneCocycleCongrMulEquiv e ρ).apply_symm_apply c⟩
        change oneCocycleEval c (e g₁) = (ρ.comp e.toMonoidHom) g₁ m - m
        rw [hm (e g₁), MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom])

/-- Induced representation of $G / N$ on $M$ when $N \trianglelefteq G$ satisfies $N \le \ker \rho$
(`\label{def:cbi-inflation-restriction}`). -/
def quotientRep (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G) [N.Normal]
    (htriv : N ≤ ρ.ker) : G ⧸ N →* (M ≃ₗ[k] M) := QuotientGroup.lift N ρ htriv

@[scoped simp] theorem quotientRep_mk (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G) [N.Normal]
    (htriv : N ≤ ρ.ker) (g : G) : quotientRep ρ N htriv (QuotientGroup.mk g) = ρ g := rfl

/-- Inflation of $1$-cocycles $Z^1(G/N, M) \to Z^1(G, M)$ along $G \to G/N$
(`\label{def:cbi-inflation-restriction}`). -/
def inflateCocycle (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G) [N.Normal]
    (htriv : N ≤ ρ.ker) : OneCocycle (quotientRep ρ N htriv) →ₗ[k] OneCocycle ρ where
  toFun c := ⟨fun g ↦ oneCocycleEval c (QuotientGroup.mk g), fun g h ↦ by
    dsimp only
    rw [QuotientGroup.mk_mul, oneCocycleEval_mul, quotientRep_mk]⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)

@[scoped simp]
theorem oneCocycleEval_inflateCocycle (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G) [N.Normal]
    (htriv : N ≤ ρ.ker) (c : OneCocycle (quotientRep ρ N htriv)) (g : G) :
    oneCocycleEval (inflateCocycle ρ N htriv c) g = oneCocycleEval c (QuotientGroup.mk g) := rfl

theorem inflateCocycle_coboundaryMap (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G) [N.Normal]
    (htriv : N ≤ ρ.ker) (m : M) :
    inflateCocycle ρ N htriv (coboundaryMap (quotientRep ρ N htriv) m) = coboundaryMap ρ m := by
  ext g
  simp only [oneCocycleEval_inflateCocycle, oneCocycleEval_coboundaryMap, quotientRep_mk]

/-- Inflation map $\mathrm{inf} \colon H^1(G/N, M) \to H^1(G, M)$ when $N \le \ker \rho$
(`\label{def:cbi-inflation-restriction}`). -/
def inflationMap (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G) [N.Normal] (htriv : N ≤ ρ.ker) :
    FirstCohomology (quotientRep ρ N htriv) →ₗ[k] FirstCohomology ρ :=
  Submodule.mapQ (OneCoboundary (quotientRep ρ N htriv)) (OneCoboundary ρ)
    (inflateCocycle ρ N htriv) (by
      rintro _ ⟨m, rfl⟩
      exact ⟨m, (inflateCocycle_coboundaryMap ρ N htriv m).symm⟩)

@[scoped simp] theorem inflationMap_mk (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G) [N.Normal]
    (htriv : N ≤ ρ.ker) (c : OneCocycle (quotientRep ρ N htriv)) :
    inflationMap ρ N htriv (firstCohomologyMk (quotientRep ρ N htriv) c) =
      firstCohomologyMk ρ (inflateCocycle ρ N htriv c) := rfl

/-- Conjugation of $n \in N$ by $g \in G$ inside a normal subgroup $N \trianglelefteq G$
(`\label{def:cbi-inflation-restriction}`). -/
def normalConj {N : Subgroup G} [hN : N.Normal] (g : G) (n : N) : N :=
  ⟨g * n.1 * g⁻¹, hN.conj_mem n.1 n.2 g⟩

@[scoped simp] theorem normalConj_coe {N : Subgroup G} [N.Normal] (g : G) (n : N) :
    (normalConj g n : G) = g * n.1 * g⁻¹ := rfl

/-- The $k$-module $\mathrm{Hom}_{G/N}(N, M)$ of $G$-conjugation-equivariant group homomorphisms
$f \colon N \to M$, satisfying $f(n_1 n_2) = f(n_1) + f(n_2)$ and $f(g n g^{-1}) = \rho(g)(f(n))$
(`\label{def:cbi-inflation-restriction}`). -/
def EquivariantHom (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G) [N.Normal] :
    Submodule k (N → M) where
  carrier := {f : N → M |
    (∀ n₁ n₂ : N, f (n₁ * n₂) = f n₁ + f n₂) ∧
    (∀ (g : G) (n : N), f (normalConj g n) = ρ g (f n))}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' {f₁ f₂} hf₁ hf₂ :=
    ⟨fun n₁ n₂ ↦ by
      change f₁ (n₁ * n₂) + f₂ (n₁ * n₂) = (f₁ n₁ + f₂ n₁) + (f₁ n₂ + f₂ n₂)
      rw [hf₁.1 n₁ n₂, hf₂.1 n₁ n₂]
      abel,
    fun g n ↦ by
      change f₁ (normalConj g n) + f₂ (normalConj g n) = ρ g (f₁ n + f₂ n)
      rw [hf₁.2 g n, hf₂.2 g n, map_add]⟩
  smul_mem' a {f} hf :=
    ⟨fun n₁ n₂ ↦ by
      change a • f (n₁ * n₂) = a • f n₁ + a • f n₂
      rw [hf.1 n₁ n₂, smul_add],
    fun g n ↦ by
      change a • f (normalConj g n) = ρ g (a • f n)
      rw [hf.2 g n, map_smul]⟩

/-- Evaluation of $f \in \mathrm{Hom}_{G/N}(N, M)$ at $n \in N$
(`\label{def:cbi-inflation-restriction}`). -/
def equivariantHomEval {ρ : G →* (M ≃ₗ[k] M)} {N : Subgroup G} [N.Normal]
    (f : EquivariantHom ρ N) (n : N) : M := f.1 n

@[scoped simp] theorem equivariantHomEval_mk {ρ : G →* (M ≃ₗ[k] M)} {N : Subgroup G} [N.Normal]
    (f : N → M) (hf : f ∈ EquivariantHom ρ N) (n : N) :
    equivariantHomEval (⟨f, hf⟩ : EquivariantHom ρ N) n = f n := rfl

@[scoped simp]
theorem equivariantHomEval_zero {ρ : G →* (M ≃ₗ[k] M)} {N : Subgroup G} [N.Normal] (n : N) :
    equivariantHomEval (0 : EquivariantHom ρ N) n = 0 := rfl

@[scoped simp] theorem equivariantHomEval_add {ρ : G →* (M ≃ₗ[k] M)} {N : Subgroup G} [N.Normal]
    (f₁ f₂ : EquivariantHom ρ N) (n : N) :
    equivariantHomEval (f₁ + f₂) n = equivariantHomEval f₁ n + equivariantHomEval f₂ n := rfl

@[scoped simp] theorem equivariantHomEval_smul {ρ : G →* (M ≃ₗ[k] M)} {N : Subgroup G} [N.Normal]
    (a : k) (f : EquivariantHom ρ N) (n : N) :
    equivariantHomEval (a • f) n = a • equivariantHomEval f n := rfl

@[ext] theorem equivariantHom_ext {ρ : G →* (M ≃ₗ[k] M)} {N : Subgroup G} [N.Normal]
    {f₁ f₂ : EquivariantHom ρ N}
    (h : ∀ n : N, equivariantHomEval f₁ n = equivariantHomEval f₂ n) : f₁ = f₂ :=
  Subtype.ext (funext h)

theorem equivariantHomEval_mul {ρ : G →* (M ≃ₗ[k] M)} {N : Subgroup G} [N.Normal]
    (f : EquivariantHom ρ N) (n₁ n₂ : N) :
    equivariantHomEval f (n₁ * n₂) = equivariantHomEval f n₁ + equivariantHomEval f n₂ :=
  (f.2 : (_ ∧ _)).1 n₁ n₂

@[scoped simp] theorem equivariantHomEval_one {ρ : G →* (M ≃ₗ[k] M)} {N : Subgroup G} [N.Normal]
    (f : EquivariantHom ρ N) : equivariantHomEval f 1 = 0 :=
  left_eq_add.mp (one_mul (1 : N) ▸ equivariantHomEval_mul f 1 1)

theorem equivariantHomEval_inv {ρ : G →* (M ≃ₗ[k] M)} {N : Subgroup G} [N.Normal]
    (f : EquivariantHom ρ N) (n : N) :
    equivariantHomEval f n⁻¹ = -equivariantHomEval f n := by
  have h := equivariantHomEval_mul f n n⁻¹
  rw [mul_inv_cancel, equivariantHomEval_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem equivariantHomEval_conj {ρ : G →* (M ≃ₗ[k] M)} {N : Subgroup G} [N.Normal]
    (f : EquivariantHom ρ N) (g : G) (n : N) :
    equivariantHomEval f (normalConj g n) = ρ g (equivariantHomEval f n) := (f.2 : (_ ∧ _)).2 g n

/-- Bundled additive homomorphism $\mathrm{Additive}\,N \to_+ M$ underlying an element of
`EquivariantHom ρ N` (`\label{def:cbi-inflation-restriction}`). -/
def equivariantHomToAddMonoidHom {ρ : G →* (M ≃ₗ[k] M)} {N : Subgroup G} [N.Normal]
    (f : EquivariantHom ρ N) : Additive N →+ M where
  toFun n := equivariantHomEval f (Additive.toMul n)
  map_zero' := equivariantHomEval_one f
  map_add' n₁ n₂ := equivariantHomEval_mul f (Additive.toMul n₁) (Additive.toMul n₂)

/-- Inner conjugation by any $n_0 \in N$ acts trivially on every $f \in \mathrm{Hom}_{G/N}(N, M)$
because $(M, +)$ is abelian (`\label{def:cbi-inflation-restriction}`). -/
theorem equivariantHomEval_inner_conj {ρ : G →* (M ≃ₗ[k] M)} {N : Subgroup G} [N.Normal]
    (f : EquivariantHom ρ N) (n₀ n : N) :
    equivariantHomEval f (normalConj n₀.1 n) = equivariantHomEval f n := by
  change equivariantHomEval f (n₀ * n * n₀⁻¹) = equivariantHomEval f n
  rw [equivariantHomEval_mul, equivariantHomEval_mul, equivariantHomEval_inv]
  abel

/-- Restriction of $1$-cocycles $Z^1(G, M) \to \mathrm{Hom}_{G/N}(N, M)$ when $N \le \ker \rho$
(`\label{def:cbi-inflation-restriction}`). -/
def restrictCocycleToHom (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G) [N.Normal]
    (htriv : N ≤ ρ.ker) : OneCocycle ρ →ₗ[k] EquivariantHom ρ N where
  toFun c := ⟨fun n ↦ oneCocycleEval c n.1, And.intro
    (fun n₁ n₂ ↦ by
      have hn₁ : ρ n₁.1 = 1 := htriv n₁.2
      simpa [hn₁] using oneCocycleEval_mul c n₁.1 n₂.1)
    (fun g n ↦ oneCocycleEval_conj_of_mem_ker c g (htriv n.2))⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)

@[scoped simp]
theorem equivariantHomEval_restrictCocycleToHom (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G)
    [N.Normal] (htriv : N ≤ ρ.ker) (c : OneCocycle ρ) (n : N) :
    equivariantHomEval (restrictCocycleToHom ρ N htriv c) n = oneCocycleEval c n.1 := rfl

theorem restrictCocycleToHom_coboundaryMap (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G) [N.Normal]
    (htriv : N ≤ ρ.ker) (m : M) :
    restrictCocycleToHom ρ N htriv (coboundaryMap ρ m) = 0 :=
  equivariantHom_ext fun n ↦ by
    have hn : ρ n.1 = 1 := htriv n.2
    rw [equivariantHomEval_restrictCocycleToHom, oneCocycleEval_coboundaryMap, hn]
    exact sub_self m

/-- Equivariant restriction map $\mathrm{res} \colon H^1(G, M) \to \mathrm{Hom}_{G/N}(N, M)$
descending modulo $B^1(G, M)$ when $N \le \ker \rho$ (`\label{def:cbi-inflation-restriction}`). -/
def resToHom (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G) [N.Normal]
    (htriv : N ≤ ρ.ker) : FirstCohomology ρ →ₗ[k] EquivariantHom ρ N :=
  (OneCoboundary ρ).liftQ (restrictCocycleToHom ρ N htriv) (by
    rintro _ ⟨m, rfl⟩
    exact restrictCocycleToHom_coboundaryMap ρ N htriv m)

@[scoped simp] theorem resToHom_mk (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G) [N.Normal]
    (htriv : N ≤ ρ.ker) (c : OneCocycle ρ) :
    resToHom ρ N htriv (firstCohomologyMk ρ c) = restrictCocycleToHom ρ N htriv c := rfl

/-- Triviality of $\ker(\mathrm{inf})$ when $N \le \ker \rho$
(`\label{thm:cbi-inflation-restriction-exact}`). -/
theorem ker_inflationMap_eq_bot (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G) [N.Normal]
    (htriv : N ≤ ρ.ker) : LinearMap.ker (inflationMap ρ N htriv) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change inflationMap ρ N htriv (firstCohomologyMk (quotientRep ρ N htriv) c) = 0 at hx
  rw [inflationMap_mk, firstCohomologyMk_eq_zero_iff, mem_oneCoboundary_iff] at hx
  obtain ⟨m, hm⟩ := hx
  change firstCohomologyMk (quotientRep ρ N htriv) c = 0
  rw [firstCohomologyMk_eq_zero_iff, mem_oneCoboundary_iff]
  refine ⟨m, fun q ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  simpa [oneCocycleEval_inflateCocycle, quotientRep_mk] using hm g

/-- Injectivity of inflation $\mathrm{inf} \colon H^1(G/N, M) \to H^1(G, M)$ when $N \le \ker \rho$
(`\label{thm:cbi-inflation-restriction-exact}`). -/
theorem inflationMap_injective (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G) [N.Normal]
    (htriv : N ≤ ρ.ker) : Function.Injective (inflationMap ρ N htriv) :=
  LinearMap.ker_eq_bot.mp (ker_inflationMap_eq_bot ρ N htriv)

/-- Exactness $\mathrm{im}(\mathrm{inf}) = \ker(\mathrm{res})$ at $H^1(G, M)$
(`\label{thm:cbi-inflation-restriction-exact}`). -/
theorem range_inflationMap_eq_ker_resToHom (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G) [N.Normal]
    (htriv : N ≤ ρ.ker) :
    LinearMap.range (inflationMap ρ N htriv) = LinearMap.ker (resToHom ρ N htriv) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker]
    change resToHom ρ N htriv (inflationMap ρ N htriv
      (firstCohomologyMk (quotientRep ρ N htriv) c)) = 0
    rw [inflationMap_mk, resToHom_mk]
    ext n
    have hn1 : (QuotientGroup.mk n.1 : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff n.1).mpr n.2
    simp only [equivariantHomEval_restrictCocycleToHom, oneCocycleEval_inflateCocycle, hn1,
      oneCocycleEval_one, equivariantHomEval_zero]
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change resToHom ρ N htriv (firstCohomologyMk ρ c) = 0 at hx
    rw [resToHom_mk] at hx
    have hcN : ∀ n : G, n ∈ N → oneCocycleEval c n = 0 := fun n hn ↦ by
      simpa [equivariantHomEval_restrictCocycleToHom] using
        congrArg (fun f ↦ equivariantHomEval f ⟨n, hn⟩) hx
    have hwd : ∀ g₁ g₂ : G, (QuotientGroup.mk g₁ : G ⧸ N) = QuotientGroup.mk g₂ →
        oneCocycleEval c g₁ = oneCocycleEval c g₂ := by
      intro g₁ g₂ hq
      have hmem : g₁⁻¹ * g₂ ∈ N := QuotientGroup.eq.mp hq
      have hmul : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
      have hstep : oneCocycleEval c g₂ = oneCocycleEval c g₁ := by
        rw [hmul, oneCocycleEval_mul, hcN (g₁⁻¹ * g₂) hmem, map_zero, add_zero]
      exact hstep.symm
    let cbarFun : G ⧸ N → M :=
      fun q ↦ Quotient.liftOn' q (oneCocycleEval c) (fun a b hab ↦ hwd a b (Quotient.sound' hab))
    let cbar : OneCocycle (quotientRep ρ N htriv) := ⟨cbarFun, fun q₁ q₂ ↦ by
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      exact oneCocycleEval_mul c g₁ g₂⟩
    refine ⟨firstCohomologyMk (quotientRep ρ N htriv) cbar, ?_⟩
    rw [inflationMap_mk]
    congr 1

/-- Inflation--restriction exactness theorem combining $\ker(\mathrm{inf}) = 0$ and
$\mathrm{im}(\mathrm{inf}) = \ker(\mathrm{res})$ (`\label{thm:cbi-inflation-restriction-exact}`). -/
theorem inflation_restriction_exact (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G) [N.Normal]
    (htriv : N ≤ ρ.ker) :
    LinearMap.ker (inflationMap ρ N htriv) = ⊥ ∧
      LinearMap.range (inflationMap ρ N htriv) = LinearMap.ker (resToHom ρ N htriv) :=
  ⟨ker_inflationMap_eq_bot ρ N htriv, range_inflationMap_eq_ker_resToHom ρ N htriv⟩

/-- Big-image restriction injectivity corollary: whenever $H^1(G/N, M) = 0$, the restriction map
$\mathrm{res} \colon H^1(G, M) \to \mathrm{Hom}_{G/N}(N, M)$ is injective
(`\label{cor:cbi-res-injective-of-quotient-vanishing}`). -/
theorem resToHom_injective_of_h1_quotient_subsingleton (ρ : G →* (M ≃ₗ[k] M)) (N : Subgroup G)
    [N.Normal] (htriv : N ≤ ρ.ker)
    (hvan : Subsingleton (FirstCohomology (quotientRep ρ N htriv))) :
    Function.Injective (resToHom ρ N htriv) := by
  rw [← LinearMap.ker_eq_bot, ← range_inflationMap_eq_ker_resToHom ρ N htriv,
    Submodule.eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  rw [Subsingleton.elim x 0, map_zero]

end InflationRestriction

/-! ### 3. Sah's Lemma and Coprime Maschke Averaging Vanishing Criteria -/

section SahRing

variable {Γ k M : Type*} [Group Γ] [CommRing k] [AddCommGroup M] [Module k M]

/-- Sah's commutator identity: if $g z = z g$, then $\rho(z)(c(g)) - c(g) = \rho(g)(c(z)) - c(z)$
(`\label{thm:cbi-sah-lemma}`). -/
theorem sah_commutator_identity {ρ : Γ →* (M ≃ₗ[k] M)} (c : OneCocycle ρ) {g z : Γ}
    (hcomm : g * z = z * g) :
    ρ z (oneCocycleEval c g) - oneCocycleEval c g =
      ρ g (oneCocycleEval c z) - oneCocycleEval c z := by
  have h1 := oneCocycleEval_mul c g z
  rw [hcomm, oneCocycleEval_mul c z g] at h1
  have hsub := congrArg (fun x ↦ x - (oneCocycleEval c g + oneCocycleEval c z)) h1
  calc
    ρ z (oneCocycleEval c g) - oneCocycleEval c g =
        oneCocycleEval c z + ρ z (oneCocycleEval c g) -
          (oneCocycleEval c g + oneCocycleEval c z) := by abel
    _ = oneCocycleEval c g + ρ g (oneCocycleEval c z) -
          (oneCocycleEval c g + oneCocycleEval c z) := hsub
    _ = ρ g (oneCocycleEval c z) - oneCocycleEval c z := by abel

/-- If $\rho(z) - \mathrm{id}_M$ is injective for some $z \in \Gamma$, then $H^0(\Gamma, M) = 0$
(`\label{thm:cbi-sah-lemma}`). -/
theorem zerothCohomology_eq_bot_of_exists_sub_id_injective (ρ : Γ →* (M ≃ₗ[k] M)) (z : Γ)
    (hinj : Function.Injective ⇑((ρ z).toLinearMap - LinearMap.id (R := k) (M := M))) :
    ZerothCohomology ρ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro m hm
  rw [mem_zerothCohomology_iff] at hm
  apply hinj
  simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_coe, id_eq, hm z, sub_self,
    map_zero]

/-- Sah's central automorphism coboundary formula: if $z \in Z(\Gamma)$ and
$\varphi = \rho(z) - \mathrm{id}_M$ is bijective, then $c = d^0(\varphi^{-1}(c(z)))$ for every
$c \in Z^1(\Gamma, M)$ (`\label{thm:cbi-sah-lemma}`). -/
theorem oneCocycle_eq_coboundary_of_central_bijective (ρ : Γ →* (M ≃ₗ[k] M)) {z : Γ}
    (hz : z ∈ Subgroup.center Γ)
    (hbij : Function.Bijective ⇑((ρ z).toLinearMap - LinearMap.id (R := k) (M := M)))
    (c : OneCocycle ρ) :
    c = coboundaryMap ρ
      ((LinearEquiv.ofBijective ((ρ z).toLinearMap - LinearMap.id (R := k) (M := M)) hbij).symm
        (oneCocycleEval c z)) := by
  let φ : M →ₗ[k] M := (ρ z).toLinearMap - LinearMap.id (R := k) (M := M)
  let m₀ : M := (LinearEquiv.ofBijective φ hbij).symm (oneCocycleEval c z)
  have hφm₀ : φ m₀ = oneCocycleEval c z :=
    (LinearEquiv.ofBijective φ hbij).apply_symm_apply (oneCocycleEval c z)
  change c = coboundaryMap ρ m₀
  ext g
  apply hbij.1
  change φ (oneCocycleEval c g) = φ (oneCocycleEval (coboundaryMap ρ m₀) g)
  have hcomm : g * z = z * g := Subgroup.mem_center_iff.mp hz g
  have hρcomm : ρ z (ρ g m₀) = ρ g (ρ z m₀) := by
    have hmul : ρ (z * g) m₀ = ρ (g * z) m₀ := by rw [hcomm]
    simpa only [map_mul, mul_apply_eq_comp] using hmul
  have hsah : φ (oneCocycleEval c g) = ρ g (oneCocycleEval c z) - oneCocycleEval c z :=
    sah_commutator_identity c hcomm
  rw [hsah, ← hφm₀, oneCocycleEval_coboundaryMap]
  simp only [φ, LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_coe, id_eq, map_sub, hρcomm]

/-- Sah's Lemma (`h1_subsingleton_of_central_automorphism`): if $z \in Z(\Gamma)$ has bijective
$\rho(z) - \mathrm{id}_M$, then $H^1(\Gamma, M) = 0$ (`\label{thm:cbi-sah-lemma}`). -/
theorem h1_subsingleton_of_central_automorphism (ρ : Γ →* (M ≃ₗ[k] M)) {z : Γ}
    (hz : z ∈ Subgroup.center Γ)
    (hbij : Function.Bijective ⇑((ρ z).toLinearMap - LinearMap.id (R := k) (M := M))) :
    Subsingleton (FirstCohomology ρ) := by
  refine Subsingleton.intro (fun x y ↦ ?_)
  obtain ⟨cx, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨cy, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hcx : firstCohomologyMk ρ cx = 0 :=
    (firstCohomologyMk_eq_zero_iff cx).mpr
      ⟨_, (oneCocycle_eq_coboundary_of_central_bijective ρ hz hbij cx).symm⟩
  have hcy : firstCohomologyMk ρ cy = 0 :=
    (firstCohomologyMk_eq_zero_iff cy).mpr
      ⟨_, (oneCocycle_eq_coboundary_of_central_bijective ρ hz hbij cy).symm⟩
  exact hcx.trans hcy.symm

/-- Sah's central scalar vanishing criterion over a commutative ring: if $z \in Z(\Gamma)$ acts as
multiplication by $\mu \in k$ with $\mu - 1 \in k^\times$, then $H^1(\Gamma, M) = 0$
(`\label{cor:cbi-sah-scalar}`). -/
theorem h1_subsingleton_of_central_scalar_unit (ρ : Γ →* (M ≃ₗ[k] M)) {z : Γ}
    (hz : z ∈ Subgroup.center Γ) {μ : k} (hμ : IsUnit (μ - 1)) (hact : ∀ m : M, ρ z m = μ • m) :
    Subsingleton (FirstCohomology ρ) := by
  apply h1_subsingleton_of_central_automorphism ρ hz
  obtain ⟨u, hu⟩ := hμ
  refine Function.bijective_iff_has_inverse.mpr ⟨fun m ↦ (↑u⁻¹ : k) • m, ?_, ?_⟩
  · intro m
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_coe, id_eq, hact]
    rw [show μ • m - m = (μ - 1) • m by rw [sub_smul, one_smul], ← hu, smul_smul, Units.inv_mul,
      one_smul]
  · intro m
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_coe, id_eq, hact]
    rw [show μ • ((↑u⁻¹ : k) • m) - (↑u⁻¹ : k) • m = (μ - 1) • ((↑u⁻¹ : k) • m) by
      rw [sub_smul, one_smul], ← hu, smul_smul, Units.mul_inv, one_smul]

end SahRing

section SahField

variable {Γ k M : Type*} [Group Γ] [Field k] [AddCommGroup M] [Module k M]

/-- Sah's central scalar vanishing criterion over a field $k$: if $z \in Z(\Gamma)$ acts as
scalar multiplication by $\mu \neq 1$, then $H^1(\Gamma, M) = 0$ (`\label{cor:cbi-sah-scalar}`). -/
theorem h1_subsingleton_of_central_scalar (ρ : Γ →* (M ≃ₗ[k] M)) {z : Γ}
    (hz : z ∈ Subgroup.center Γ) {μ : k} (hμ : μ ≠ 1) (hact : ∀ m : M, ρ z m = μ • m) :
    Subsingleton (FirstCohomology ρ) :=
  h1_subsingleton_of_central_scalar_unit ρ hz (IsUnit.mk0 (μ - 1) (sub_ne_zero.mpr hμ)) hact

/-- Explicit central scalar coboundary formula $c = d^0((\mu - 1)^{-1} c(z))$ over a field $k$
(`\label{cor:cbi-sah-scalar}`). -/
theorem oneCocycle_eq_coboundary_of_central_scalar (ρ : Γ →* (M ≃ₗ[k] M)) {z : Γ}
    (hz : z ∈ Subgroup.center Γ) {μ : k} (hμ : μ ≠ 1)
    (hact : ∀ m : M, ρ z m = μ • m) (c : OneCocycle ρ) :
    c = coboundaryMap ρ ((μ - 1)⁻¹ • oneCocycleEval c z) := by
  ext g
  have hsah := sah_commutator_identity c (Subgroup.mem_center_iff.mp hz g)
  rw [hact (oneCocycleEval c g), show μ • oneCocycleEval c g - oneCocycleEval c g =
    (μ - 1) • oneCocycleEval c g by rw [sub_smul, one_smul]] at hsah
  rw [oneCocycleEval_coboundaryMap, map_smul, ← smul_sub, ← hsah, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr hμ), one_smul]

/-- Vanishing of $H^0(\Gamma, M)$ when $z \in \Gamma$ acts as multiplication by $\mu \neq 1$ over a
field $k$ (`\label{cor:cbi-sah-scalar}`). -/
theorem zerothCohomology_eq_bot_of_central_scalar (ρ : Γ →* (M ≃ₗ[k] M)) {z : Γ} {μ : k}
    (hμ : μ ≠ 1) (hact : ∀ m : M, ρ z m = μ • m) : ZerothCohomology ρ = ⊥ := by
  apply zerothCohomology_eq_bot_of_exists_sub_id_injective ρ z
  intro m₁ m₂ hm
  simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_coe, id_eq, hact] at hm
  rw [show μ • m₁ - m₁ = (μ - 1) • m₁ by rw [sub_smul, one_smul],
    show μ • m₂ - m₂ = (μ - 1) • m₂ by rw [sub_smul, one_smul]] at hm
  exact (smul_right_injective M (sub_ne_zero.mpr hμ)) hm

end SahField

section MaschkeAveraging

variable {H k M : Type*} [Group H] [Fintype H]

/-- Maschke averaging summation identity for a finite group $H$:
$|H| \cdot c(g) = \sum_{h \in H} c(h) - \rho(g)\bigl(\sum_{h \in H} c(h)\bigr)$
(`\label{thm:cbi-maschke-coprime-vanishing}`). -/
theorem card_smul_oneCocycleEval_eq_sum_sub [CommRing k] [AddCommGroup M] [Module k M]
    {ρ : H →* (M ≃ₗ[k] M)} (c : OneCocycle ρ) (g : H) :
    (Fintype.card H : k) • oneCocycleEval c g =
      (∑ h : H, oneCocycleEval c h) - ρ g (∑ h : H, oneCocycleEval c h) := by
  have hperm : (∑ h : H, oneCocycleEval c (g * h)) = ∑ h : H, oneCocycleEval c h :=
    Equiv.sum_comp (Equiv.mulLeft g) (oneCocycleEval c)
  have hexp : (∑ h : H, oneCocycleEval c (g * h)) =
      (Fintype.card H : k) • oneCocycleEval c g + ρ g (∑ h : H, oneCocycleEval c h) := by
    simp only [oneCocycleEval_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul k, map_sum]
  rw [hperm] at hexp
  exact eq_sub_of_add_eq hexp.symm

/-- Explicit Maschke averaging coboundary witness $c = d^0\bigl(-|H|^{-1} \sum_{h \in H} c(h)\bigr)$
when $|H| \in k^\times$ (`\label{thm:cbi-maschke-coprime-vanishing}`). -/
theorem oneCocycle_eq_coboundary_of_card_unit [CommRing k] [AddCommGroup M] [Module k M]
    (ρ : H →* (M ≃ₗ[k] M)) (hu : IsUnit (Fintype.card H : k)) (c : OneCocycle ρ) :
    c = coboundaryMap ρ (-(↑hu.unit⁻¹ : k) • ∑ h : H, oneCocycleEval c h) := by
  ext g
  rw [oneCocycleEval_coboundaryMap, neg_smul, map_neg, map_smul, neg_sub_neg, ← smul_sub,
    ← card_smul_oneCocycleEval_eq_sum_sub c g, smul_smul, IsUnit.val_inv_mul, one_smul]

/-- Maschke coprime averaging vanishing (`h1_subsingleton_of_card_unit`): for any finite group $H$
whose order $|H|$ is invertible in $k$, $H^1(H, M) = 0$
(`\label{thm:cbi-maschke-coprime-vanishing}`). -/
theorem h1_subsingleton_of_card_unit [CommRing k] [AddCommGroup M] [Module k M]
    (ρ : H →* (M ≃ₗ[k] M)) (hu : IsUnit (Fintype.card H : k)) :
    Subsingleton (FirstCohomology ρ) := by
  refine Subsingleton.intro (fun x y ↦ ?_)
  obtain ⟨cx, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨cy, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hcx : firstCohomologyMk ρ cx = 0 :=
    (firstCohomologyMk_eq_zero_iff cx).mpr ⟨_, (oneCocycle_eq_coboundary_of_card_unit ρ hu cx).symm⟩
  have hcy : firstCohomologyMk ρ cy = 0 :=
    (firstCohomologyMk_eq_zero_iff cy).mpr ⟨_, (oneCocycle_eq_coboundary_of_card_unit ρ hu cy).symm⟩
  exact hcx.trans hcy.symm

/-- Over a field $k$, $H^1(H, M) = 0$ for every finite group $H$ with $(|H| : k) \neq 0$
(`\label{thm:cbi-maschke-coprime-vanishing}`). -/
theorem h1_subsingleton_of_card_ne_zero [Field k] [AddCommGroup M] [Module k M]
    (ρ : H →* (M ≃ₗ[k] M)) (hcard : (Fintype.card H : k) ≠ 0) :
    Subsingleton (FirstCohomology ρ) :=
  h1_subsingleton_of_card_unit ρ (IsUnit.mk0 (Fintype.card H : k) hcard)

end MaschkeAveraging

/-! ### 4. $\mathrm{GL}_2$ on Cyclotomic-Twisted $\mathrm{ad}^0(1)$ and Vanishing for $p \ge 5$ -/

section GL2AdZeroTwisted

/-- The $k$-submodule $\mathfrak{sl}_2(k) \subseteq M_2(k)$ of trace-zero $2 \times 2$ matrices
(`\label{def:cbi-adzero-twisted-rep}`). -/
def TracelessMatTwo (k : Type*) [CommRing k] : Submodule k (Matrix (Fin 2) (Fin 2) k) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 2) k k)

theorem mem_tracelessMatTwo_iff {k : Type*} [CommRing k] {A : Matrix (Fin 2) (Fin 2) k} :
    A ∈ TracelessMatTwo k ↔ Matrix.trace A = 0 := Iff.rfl

theorem mem_tracelessMatTwo_iff_diag_add {k : Type*} [CommRing k]
    {A : Matrix (Fin 2) (Fin 2) k} : A ∈ TracelessMatTwo k ↔ A 0 0 + A 1 1 = 0 := by
  rw [mem_tracelessMatTwo_iff, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]

/-- Upper-triangular Chevalley basis element $E = e_{0,1} \in \mathfrak{sl}_2(k)$
(`\label{def:cbi-adzero-twisted-rep}`). -/
def chevalleyE (k : Type*) [CommRing k] : TracelessMatTwo k :=
  ⟨Matrix.single 0 1 1, by
    rw [mem_tracelessMatTwo_iff_diag_add]
    simp⟩

/-- Lower-triangular Chevalley basis element $F = e_{1,0} \in \mathfrak{sl}_2(k)$
(`\label{def:cbi-adzero-twisted-rep}`). -/
def chevalleyF (k : Type*) [CommRing k] : TracelessMatTwo k :=
  ⟨Matrix.single 1 0 1, by
    rw [mem_tracelessMatTwo_iff_diag_add]
    simp⟩

/-- Diagonal Cartan Chevalley basis element $H = e_{0,0} - e_{1,1} \in \mathfrak{sl}_2(k)$
(`\label{def:cbi-adzero-twisted-rep}`). -/
def chevalleyH (k : Type*) [CommRing k] : TracelessMatTwo k :=
  ⟨Matrix.single 0 0 1 - Matrix.single 1 1 1, by
    rw [mem_tracelessMatTwo_iff_diag_add]
    simp⟩

theorem chevalleyE_ne_zero (k : Type*) [CommRing k] [Nontrivial k] : chevalleyE k ≠ 0 := by
  intro h
  have h01 := congrArg (fun X : TracelessMatTwo k ↦ X.1 0 1) h
  simp [chevalleyE] at h01

/-- Over any field $k$, $\dim_k \mathfrak{sl}_2(k) = 3$
(`\label{lem:cbi-traceless-finrank-and-center}`). -/
theorem finrank_tracelessMatTwo (k : Type*) [Field k] :
    Module.finrank k (TracelessMatTwo k) = 3 := by
  let trMap := Matrix.traceLinearMap (Fin 2) k k
  have hrange : LinearMap.range trMap = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine ⟨Matrix.single 0 0 x, ?_⟩
    change Matrix.trace (Matrix.single (0 : Fin 2) 0 x) = x
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]
    simp
  have hfr_range : Module.finrank k (LinearMap.range trMap) = 1 := by
    rw [hrange, finrank_top, Module.finrank_self]
  have hq := Submodule.finrank_quotient_add_finrank (TracelessMatTwo k)
  have he : Module.finrank k (Matrix (Fin 2) (Fin 2) k ⧸ TracelessMatTwo k) =
      Module.finrank k (LinearMap.range trMap) := trMap.quotKerEquivRange.finrank_eq
  have hmat : Module.finrank k (Matrix (Fin 2) (Fin 2) k) = 4 := by simp [Module.finrank_matrix]
  omega

/-- Underlying $2 \times 2$ matrix action $X \mapsto \det(g)\,g X g^{-1}$ of $\mathrm{GL}_2(k)$
(`\label{def:cbi-adzero-twisted-rep}`). -/
def adZeroTwistedActionMat {k : Type*} [CommRing k]
    (g : Matrix.GeneralLinearGroup (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k) :
    Matrix (Fin 2) (Fin 2) k := Matrix.det g.1 • (g.1 * X * (g⁻¹).1)

theorem adZeroTwistedActionMat_mem {k : Type*} [CommRing k]
    (g : Matrix.GeneralLinearGroup (Fin 2) k) {X : Matrix (Fin 2) (Fin 2) k}
    (hX : X ∈ TracelessMatTwo k) : adZeroTwistedActionMat g X ∈ TracelessMatTwo k := by
  rw [mem_tracelessMatTwo_iff, adZeroTwistedActionMat, Matrix.trace_smul,
    Matrix.trace_mul_comm (g.1 * X) (g⁻¹).1, ← Matrix.mul_assoc]
  have hinv : (g⁻¹).1 * g.1 = 1 := g.inv_val
  rw [hinv, Matrix.one_mul, mem_tracelessMatTwo_iff.mp hX, smul_zero]

theorem adZeroTwistedActionMat_one {k : Type*} [CommRing k] (X : Matrix (Fin 2) (Fin 2) k) :
    adZeroTwistedActionMat (1 : Matrix.GeneralLinearGroup (Fin 2) k) X = X := by
  simp [adZeroTwistedActionMat]

theorem adZeroTwistedActionMat_mul {k : Type*} [CommRing k]
    (g h : Matrix.GeneralLinearGroup (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k) :
    adZeroTwistedActionMat (g * h) X =
      adZeroTwistedActionMat g (adZeroTwistedActionMat h X) := by
  have hinv : ((g * h)⁻¹).1 = (h⁻¹).1 * (g⁻¹).1 := congrArg Units.val (mul_inv_rev g h)
  change Matrix.det (g.1 * h.1) • ((g.1 * h.1) * X * ((g * h)⁻¹).1) =
    Matrix.det g.1 • (g.1 * (Matrix.det h.1 • (h.1 * X * (h⁻¹).1)) * (g⁻¹).1)
  rw [hinv, Matrix.det_mul, mul_smul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

/-- The cyclotomic-twisted adjoint representation $\mathrm{ad}^0(1)$ of $\mathrm{GL}_2(k)$ on
$\mathfrak{sl}_2(k)$, where $g \in \mathrm{GL}_2(k)$ acts by $X \mapsto \det(g)\,g X g^{-1}$
(`\label{def:cbi-adzero-twisted-rep}`). -/
def adZeroTwistedRep (k : Type*) [CommRing k] :
    Matrix.GeneralLinearGroup (Fin 2) k →* (TracelessMatTwo k ≃ₗ[k] TracelessMatTwo k) where
  toFun g :=
    { toFun := fun X ↦ ⟨adZeroTwistedActionMat g X.1, adZeroTwistedActionMat_mem g X.2⟩
      map_add' := fun X Y ↦ Subtype.ext (by
        change Matrix.det g.1 • (g.1 * (X.1 + Y.1) * (g⁻¹).1) =
          Matrix.det g.1 • (g.1 * X.1 * (g⁻¹).1) + Matrix.det g.1 • (g.1 * Y.1 * (g⁻¹).1)
        rw [Matrix.mul_add, Matrix.add_mul, smul_add])
      map_smul' := fun a X ↦ Subtype.ext (by
        change Matrix.det g.1 • (g.1 * (a • X.1) * (g⁻¹).1) =
          a • (Matrix.det g.1 • (g.1 * X.1 * (g⁻¹).1))
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm])
      invFun := fun X ↦ ⟨adZeroTwistedActionMat g⁻¹ X.1, adZeroTwistedActionMat_mem g⁻¹ X.2⟩
      left_inv := fun X ↦ Subtype.ext (by
        change adZeroTwistedActionMat g⁻¹ (adZeroTwistedActionMat g X.1) = X.1
        rw [← adZeroTwistedActionMat_mul, inv_mul_cancel, adZeroTwistedActionMat_one])
      right_inv := fun X ↦ Subtype.ext (by
        change adZeroTwistedActionMat g (adZeroTwistedActionMat g⁻¹ X.1) = X.1
        rw [← adZeroTwistedActionMat_mul, mul_inv_cancel, adZeroTwistedActionMat_one]) }
  map_one' := LinearEquiv.ext fun X ↦ Subtype.ext (adZeroTwistedActionMat_one X.1)
  map_mul' g h := LinearEquiv.ext fun X ↦ Subtype.ext (adZeroTwistedActionMat_mul g h X.1)

theorem adZeroTwistedRep_coe_apply {k : Type*} [CommRing k]
    (g : Matrix.GeneralLinearGroup (Fin 2) k) (X : TracelessMatTwo k) :
    ((adZeroTwistedRep k g X : TracelessMatTwo k) : Matrix (Fin 2) (Fin 2) k) =
      Matrix.det g.1 • (g.1 * X.1 * (g⁻¹).1) := rfl

/-- Central scalar matrix $\mathrm{diag}(u, u) = u I_2 \in \mathrm{GL}_2(k)$ for $u \in k^\times$
(`\label{def:cbi-adzero-twisted-rep}`). -/
def scalarGL2 (k : Type*) [CommRing k] (u : kˣ) : Matrix.GeneralLinearGroup (Fin 2) k where
  val := (u : k) • 1
  inv := ((u⁻¹ : kˣ) : k) • 1
  val_inv := by rw [smul_mul_smul_comm, mul_one, Units.mul_inv, one_smul]
  inv_val := by rw [smul_mul_smul_comm, mul_one, Units.inv_mul, one_smul]

@[scoped simp] theorem scalarGL2_val (k : Type*) [CommRing k] (u : kˣ) :
    (scalarGL2 k u).1 = (u : k) • (1 : Matrix (Fin 2) (Fin 2) k) := rfl

private theorem mat2_ext_entries {k : Type*} {A B : Matrix (Fin 2) (Fin 2) k}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

theorem scalarGL2_val_eq_diagonal (k : Type*) [CommRing k] (u : kˣ) :
    (scalarGL2 k u).1 = Matrix.diagonal (fun _ ↦ (u : k)) :=
  mat2_ext_entries (by simp [scalarGL2]) (by simp [scalarGL2])
    (by simp [scalarGL2]) (by simp [scalarGL2])

/-- Every scalar matrix $\mathrm{diag}(u, u)$ lies in $Z(\mathrm{GL}_2(k))$
(`\label{lem:cbi-traceless-finrank-and-center}`). -/
theorem scalarGL2_mem_center (k : Type*) [CommRing k] (u : kˣ) :
    scalarGL2 k u ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) k) := by
  rw [Subgroup.mem_center_iff]
  intro g
  ext i j
  have hmat : g.1 * ((u : k) • (1 : Matrix (Fin 2) (Fin 2) k)) =
      ((u : k) • (1 : Matrix (Fin 2) (Fin 2) k)) * g.1 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M i j) hmat

private def transvectionGL2 (k : Type*) [CommRing k] (i j : Fin 2) (hij : i ≠ j) :
    Matrix.GeneralLinearGroup (Fin 2) k where
  val := 1 + Matrix.single i j 1
  inv := 1 + Matrix.single i j (-1)
  val_inv := by
    have hmul : (Matrix.single i j (1 : k)) * Matrix.single i j (-1 : k) = 0 :=
      Matrix.single_mul_single_of_ne (1 : k) i j i hij.symm (-1 : k)
    change (1 + Matrix.single i j 1) * (1 + Matrix.single i j (-1)) = 1
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hmul, add_zero, add_assoc,
      ← Matrix.single_add, neg_add_cancel, Matrix.single_zero, add_zero]
  inv_val := by
    have hmul : (Matrix.single i j (-1 : k)) * Matrix.single i j (1 : k) = 0 :=
      Matrix.single_mul_single_of_ne (-1 : k) i j i hij.symm (1 : k)
    change (1 + Matrix.single i j (-1)) * (1 + Matrix.single i j 1) = 1
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hmul, add_zero, add_assoc,
      ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]

/-- Exact characterization $Z(\mathrm{GL}_2(k)) = \{\mathrm{diag}(u, u) \mid u \in k^\times\}$
(`\label{lem:cbi-traceless-finrank-and-center}`). -/
theorem mem_center_gl2_iff_exists_scalarGL2 {k : Type*} [CommRing k]
    {z : Matrix.GeneralLinearGroup (Fin 2) k} :
    z ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) k) ↔ ∃ u : kˣ, z = scalarGL2 k u := by
  refine ⟨?_, fun ⟨u, hu⟩ ↦ hu ▸ scalarGL2_mem_center k u⟩
  intro hz
  have hc01 := congrArg Units.val
    (Subgroup.mem_center_iff.mp hz (transvectionGL2 k 0 1 (by decide))).symm
  have hc10 := congrArg Units.val
    (Subgroup.mem_center_iff.mp hz (transvectionGL2 k 1 0 (by decide))).symm
  have hs01 : z.1 * Matrix.single 0 1 1 = Matrix.single 0 1 1 * z.1 := by
    change z.1 * (1 + Matrix.single 0 1 1) = (1 + Matrix.single 0 1 1) * z.1 at hc01
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul] at hc01
    exact add_left_cancel hc01
  have hs10 : z.1 * Matrix.single 1 0 1 = Matrix.single 1 0 1 * z.1 := by
    change z.1 * (1 + Matrix.single 1 0 1) = (1 + Matrix.single 1 0 1) * z.1 at hc10
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul] at hc10
    exact add_left_cancel hc10
  have hz10 : z.1 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 0) hs01).symm
  have hdiag : z.1 0 0 = z.1 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1) hs01
  have hz01 : z.1 0 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 1 1) hs10).symm
  have hunit_mul : z.1 0 0 * z.inv 0 0 = 1 := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, hz01, zero_mul, add_zero,
      Matrix.one_apply_eq] using congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 0) z.val_inv
  let u : kˣ := ⟨z.1 0 0, z.inv 0 0, hunit_mul, mul_comm (z.1 0 0) (z.inv 0 0) ▸ hunit_mul⟩
  exact ⟨u, Units.ext (mat2_ext_entries (by simp [scalarGL2, u]) (by simp [scalarGL2, u, hz01])
    (by simp [scalarGL2, u, hz10]) (by simp [scalarGL2, u, ← hdiag]))⟩

/-- Determinant formula $\det(\mathrm{diag}(u, u)) = u^2$ in $\mathrm{GL}_2(k)$
(`\label{lem:cbi-traceless-finrank-and-center}`). -/
theorem det_scalarGL2 (k : Type*) [CommRing k] (u : kˣ) :
    Matrix.det (scalarGL2 k u).1 = (u : k) ^ 2 := by
  rw [scalarGL2_val, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

/-- Every central scalar matrix $\mathrm{diag}(u, u) \in Z(\mathrm{GL}_2(k))$ acts on
$\mathrm{ad}^0(1)$ as multiplication by $u^2$ (`\label{lem:cbi-traceless-finrank-and-center}`). -/
@[scoped simp] theorem adZeroTwistedRep_scalarGL2 (k : Type*) [CommRing k] (u : kˣ)
    (X : TracelessMatTwo k) : adZeroTwistedRep k (scalarGL2 k u) X = ((u : k) ^ 2) • X := by
  apply Subtype.ext
  have hinv : ((scalarGL2 k u)⁻¹).1 = ((u⁻¹ : kˣ) : k) • (1 : Matrix (Fin 2) (Fin 2) k) := rfl
  rw [adZeroTwistedRep_coe_apply, det_scalarGL2, scalarGL2_val, hinv]
  change (u : k) ^ 2 • (((u : k) • 1) * X.1 * (((u⁻¹ : kˣ) : k) • 1)) = (u : k) ^ 2 • X.1
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul,
    show (u : k) ^ 2 * ((u⁻¹ : kˣ) : k) * (u : k) = (u : k) ^ 2 by
      rw [mul_assoc, Units.inv_mul, mul_one]]

theorem two_ne_zero_zmod_of_five_le {p : ℕ} (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := fun h2 ↦ by
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
  omega

theorem four_ne_one_zmod_of_five_le {p : ℕ} (hp5 : 5 ≤ p) : (4 : ZMod p) ≠ 1 := fun h4 ↦ by
  have h3 : ((3 : ℕ) : ZMod p) = 0 :=
    (by norm_num : ((3 : ℕ) : ZMod p) = (4 : ZMod p) - 1).trans (sub_eq_zero.mpr h4)
  have hle : p ≤ 3 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 3 p).mp h3)
  omega

/-- For every prime $p \ge 5$, $H^0(\mathrm{GL}_2(\mathbb{F}_p), \mathrm{ad}^0(1)) = 0$
(`\label{thm:cbi-gl2-adzero-vanishing}`). -/
theorem h0_gl2_adZeroTwisted_eq_bot (p : ℕ) [Fact (Nat.Prime p)] (hp5 : 5 ≤ p) :
    ZerothCohomology (adZeroTwistedRep (ZMod p)) = ⊥ := by
  let u₂ : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) (two_ne_zero_zmod_of_five_le hp5)
  have hsq : ((u₂ : ZMod p) ^ 2) = (4 : ZMod p) := by
    change (2 : ZMod p) ^ 2 = 4
    norm_num
  apply zerothCohomology_eq_bot_of_central_scalar (adZeroTwistedRep (ZMod p))
    (z := scalarGL2 (ZMod p) u₂) (μ := (4 : ZMod p)) (four_ne_one_zmod_of_five_le hp5)
  intro X
  rw [adZeroTwistedRep_scalarGL2, hsq]

/-- Main Big-Image Vanishing Theorem: for **all** primes $p \ge 5$ (including $p = 5$), the central
scalar matrix $\mathrm{diag}(2, 2) \in Z(\mathrm{GL}_2(\mathbb{F}_p))$ acts on
$\mathrm{ad}^0(1) = \mathfrak{sl}_2(\mathbb{F}_p)(1)$ as multiplication by $4 \not\equiv 1 \pmod p$,
so Sah's Lemma forces $H^1(\mathrm{GL}_2(\mathbb{F}_p), \mathrm{ad}^0(1)) = 0$
(`\label{thm:cbi-gl2-adzero-vanishing}`). -/
theorem h1_gl2_adZeroTwisted_subsingleton (p : ℕ) [Fact (Nat.Prime p)] (hp5 : 5 ≤ p) :
    Subsingleton (FirstCohomology (adZeroTwistedRep (ZMod p))) := by
  let u₂ : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) (two_ne_zero_zmod_of_five_le hp5)
  have hsq : ((u₂ : ZMod p) ^ 2) = (4 : ZMod p) := by
    change (2 : ZMod p) ^ 2 = 4
    norm_num
  apply h1_subsingleton_of_central_scalar (adZeroTwistedRep (ZMod p))
    (scalarGL2_mem_center (ZMod p) u₂) (four_ne_one_zmod_of_five_le hp5)
  intro X
  rw [adZeroTwistedRep_scalarGL2, hsq]

/-- Vanishing of $\dim_{\mathbb{F}_p} H^1(\mathrm{GL}_2(\mathbb{F}_p), \mathrm{ad}^0(1))$ for all
primes $p \ge 5$ (`\label{thm:cbi-gl2-adzero-vanishing}`). -/
theorem finrank_h1_gl2_adZeroTwisted_eq_zero (p : ℕ) [Fact (Nat.Prime p)] (hp5 : 5 ≤ p) :
    Module.finrank (ZMod p) (FirstCohomology (adZeroTwistedRep (ZMod p))) = 0 := by
  have : Subsingleton (FirstCohomology (adZeroTwistedRep (ZMod p))) :=
    h1_gl2_adZeroTwisted_subsingleton p hp5
  exact Module.finrank_eq_zero_of_subsingleton (ZMod p)
    (FirstCohomology (adZeroTwistedRep (ZMod p)))

/-- Galois / group extension big-image restriction injection: for any group $G$, prime $p \ge 5$,
and surjective homomorphism $\pi \colon G \to \mathrm{GL}_2(\mathbb{F}_p)$ with kernel
$N = \ker \pi$, restriction $H^1(G, \mathrm{ad}^0(1)) \to
\mathrm{Hom}_{\mathrm{GL}_2(\mathbb{F}_p)}(N, \mathrm{ad}^0(1))$ is injective
(`\label{thm:cbi-gl2-adzero-vanishing}`). -/
theorem resToHom_injective_of_surjective_gl2 {G : Type*} [Group G] (p : ℕ) [Fact (Nat.Prime p)]
    (hp5 : 5 ≤ p) (π : G →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p))
    (hπ : Function.Surjective π) :
    Function.Injective (resToHom ((adZeroTwistedRep (ZMod p)).comp π) π.ker
      (fun g hg ↦ by
        simp only [MonoidHom.mem_ker, MonoidHom.comp_apply] at hg ⊢
        rw [hg, map_one])) := by
  have htriv : π.ker ≤ ((adZeroTwistedRep (ZMod p)).comp π).ker := fun g hg ↦ by
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply] at hg ⊢
    rw [hg, map_one]
  apply resToHom_injective_of_h1_quotient_subsingleton _ _ htriv
  let e := QuotientGroup.quotientKerEquivOfSurjective π hπ
  have hrep : quotientRep ((adZeroTwistedRep (ZMod p)).comp π) π.ker htriv =
      (adZeroTwistedRep (ZMod p)).comp e.toMonoidHom :=
    MonoidHom.ext fun q ↦ LinearEquiv.ext fun X ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rfl
  rw [hrep]
  have : Subsingleton (FirstCohomology (adZeroTwistedRep (ZMod p))) :=
    h1_gl2_adZeroTwisted_subsingleton p hp5
  exact (firstCohomologyCongrMulEquiv e (adZeroTwistedRep (ZMod p))).toEquiv.subsingleton

end GL2AdZeroTwisted

/-! ### 5. Non-Vacuity Witnesses ($p = 5, 7$) and Sharpness Counterexamples -/

section SharpnessAndWitnesses

/-- The trivial $k$-linear representation $g \mapsto \mathrm{id}_M$ of $G$ on $M$
(`\label{thm:cbi-trivial-pgroup-counterexample}`). -/
def trivialRep (G k M : Type*) [Group G] [CommRing k] [AddCommGroup M] [Module k M] :
    G →* (M ≃ₗ[k] M) := 1

@[scoped simp] theorem trivialRep_apply (G k M : Type*) [Group G] [CommRing k] [AddCommGroup M]
    [Module k M] (g : G) (m : M) : trivialRep G k M g m = m := rfl

theorem coboundaryMap_trivialRep_eq_zero (G k M : Type*) [Group G] [CommRing k]
    [AddCommGroup M] [Module k M] : coboundaryMap (trivialRep G k M) = 0 := by
  ext m g
  simp [trivialRep_apply]

theorem oneCoboundary_trivialRep_eq_bot (G k M : Type*) [Group G] [CommRing k]
    [AddCommGroup M] [Module k M] : OneCoboundary (trivialRep G k M) = ⊥ := by
  rw [OneCoboundary, coboundaryMap_trivialRep_eq_zero, LinearMap.range_zero]

theorem zerothCohomology_trivialRep_eq_top (G k M : Type*) [Group G] [CommRing k]
    [AddCommGroup M] [Module k M] : ZerothCohomology (trivialRep G k M) = ⊤ := by
  rw [ZerothCohomology, coboundaryMap_trivialRep_eq_zero, LinearMap.ker_zero]

/-- Explicit $1$-cocycle $g \mapsto \mathrm{toAdd}(g) \cdot a$ on
$\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$ acting trivially on $\mathbb{Z}/n\mathbb{Z}$
(`\label{thm:cbi-trivial-pgroup-counterexample}`). -/
def zmodLinearCocycle (n : ℕ) (a : ZMod n) :
    OneCocycle (trivialRep (Multiplicative (ZMod n)) (ZMod n) (ZMod n)) :=
  ⟨fun g ↦ Multiplicative.toAdd g * a, fun g h ↦ by
    dsimp only
    rw [toAdd_mul, add_mul, trivialRep_apply]⟩

@[scoped simp] theorem oneCocycleEval_zmodLinearCocycle (n : ℕ) (a : ZMod n)
    (g : Multiplicative (ZMod n)) :
    oneCocycleEval (zmodLinearCocycle n a) g = Multiplicative.toAdd g * a := rfl

private theorem oneCocycle_trivial_zmod_natCast {n : ℕ}
    (c : OneCocycle (trivialRep (Multiplicative (ZMod n)) (ZMod n) (ZMod n))) (m : ℕ) :
    oneCocycleEval c (Multiplicative.ofAdd (m : ZMod n)) =
      (m : ZMod n) * oneCocycleEval c (Multiplicative.ofAdd 1) := by
  induction m with
  | zero =>
    have h0 : Multiplicative.ofAdd (0 : ZMod n) = 1 := rfl
    rw [Nat.cast_zero, h0, oneCocycleEval_one, zero_mul]
  | succ m ih =>
    have hmul : Multiplicative.ofAdd (((m + 1 : ℕ) : ZMod n)) =
        Multiplicative.ofAdd (m : ZMod n) * Multiplicative.ofAdd (1 : ZMod n) := by
      rw [← ofAdd_add, Nat.cast_add, Nat.cast_one]
    rw [hmul, oneCocycleEval_mul, trivialRep_apply, ih, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]

/-- Explicit $\mathbb{F}_p$-linear isomorphism between
$H^1(\mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z}), \mathbb{F}_p)$ and $\mathbb{F}_p$ for the
trivial action (`\label{thm:cbi-trivial-pgroup-counterexample}`). -/
def firstCohomologyTrivialZModEquiv (p : ℕ) [NeZero p] :
    FirstCohomology (trivialRep (Multiplicative (ZMod p)) (ZMod p) (ZMod p)) ≃ₗ[ZMod p] ZMod p :=
  let ρ₀ := trivialRep (Multiplicative (ZMod p)) (ZMod p) (ZMod p)
  let evalOne : OneCocycle ρ₀ →ₗ[ZMod p] ZMod p :=
    { toFun := fun c ↦ oneCocycleEval c (Multiplicative.ofAdd 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let fwd : FirstCohomology ρ₀ →ₗ[ZMod p] ZMod p :=
    (OneCoboundary ρ₀).liftQ evalOne (by
      rw [oneCoboundary_trivialRep_eq_bot]
      exact bot_le)
  let bwd : ZMod p →ₗ[ZMod p] FirstCohomology ρ₀ :=
    { toFun := fun a ↦ firstCohomologyMk ρ₀ (zmodLinearCocycle p a)
      map_add' := fun a₁ a₂ ↦ by
        rw [← map_add]
        exact congrArg (firstCohomologyMk ρ₀) (oneCocycle_ext fun g ↦ by simp [mul_add])
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply, ← map_smul]
        refine congrArg (firstCohomologyMk ρ₀) (oneCocycle_ext fun g ↦ ?_)
        simp only [oneCocycleEval_zmodLinearCocycle, oneCocycleEval_smul, smul_eq_mul]
        ring }
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun a ↦ by
      change oneCocycleEval (zmodLinearCocycle p a) (Multiplicative.ofAdd 1) = a
      rw [oneCocycleEval_zmodLinearCocycle, toAdd_ofAdd, one_mul])
    (LinearMap.ext fun x ↦ by
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change firstCohomologyMk ρ₀
        (zmodLinearCocycle p (oneCocycleEval c (Multiplicative.ofAdd 1))) =
        firstCohomologyMk ρ₀ c
      refine congrArg (firstCohomologyMk ρ₀) (oneCocycle_ext fun g ↦ ?_)
      rw [oneCocycleEval_zmodLinearCocycle]
      have hg : g = Multiplicative.ofAdd ((Multiplicative.toAdd g).val : ZMod p) := by
        rw [ZMod.natCast_zmod_val, ofAdd_toAdd]
      conv_rhs => rw [hg]
      rw [oneCocycle_trivial_zmod_natCast, ZMod.natCast_zmod_val])

/-- Sharpness Counterexample 1 (`trivial_action_p_group_h1_nontrivial`): when a cyclic $p$-group
$H = \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ acts trivially on $\mathbb{F}_p$, both
Maschke's coprime order hypothesis ($(|H| : \mathbb{F}_p) = 0$) and Sah's nontrivial scalar
hypothesis ($\rho(z) - \mathrm{id} = 0$) fail, and $H^1(H, \mathbb{F}_p)$ has dimension $1 \neq 0$
(`\label{thm:cbi-trivial-pgroup-counterexample}`). -/
theorem trivial_action_p_group_h1_nontrivial (p : ℕ) [Fact (Nat.Prime p)] :
    (Fintype.card (Multiplicative (ZMod p)) : ZMod p) = 0 ∧
      (∀ z : Multiplicative (ZMod p),
        (trivialRep (Multiplicative (ZMod p)) (ZMod p) (ZMod p) z).toLinearMap -
          LinearMap.id = 0) ∧
      Nontrivial
        (FirstCohomology (trivialRep (Multiplicative (ZMod p)) (ZMod p) (ZMod p))) ∧
      Module.finrank (ZMod p)
        (FirstCohomology (trivialRep (Multiplicative (ZMod p)) (ZMod p) (ZMod p))) = 1 := by
  refine ⟨?_, fun z ↦ LinearMap.ext fun m ↦ by simp [trivialRep_apply],
    (firstCohomologyTrivialZModEquiv p).toEquiv.nontrivial, ?_⟩
  · rw [Fintype.card_multiplicative, ZMod.card, CharP.cast_eq_zero]
  · rw [(firstCohomologyTrivialZModEquiv p).finrank_eq, Module.finrank_self]

/-- Every unit $a \in (\mathbb{Z}/3\mathbb{Z})^\times$ satisfies $a^2 = 1$
(`\label{thm:cbi-p-eq-three-counterexample}`). -/
theorem zmod_three_units_sq_eq_one (a : (ZMod 3)ˣ) : a ^ 2 = 1 := by
  revert a
  decide

/-- Sharpness Counterexample 2 (`p_eq_three_gl2_center_squares_to_one`): at $p = 3$, every unit
$a \in (\mathbb{Z}/3\mathbb{Z})^\times$ satisfies $a^2 = 1$, so every central scalar matrix
$\mathrm{diag}(a, a) \in Z(\mathrm{GL}_2(\mathbb{F}_3))$ has determinant $1$ and acts trivially on
$\mathrm{ad}^0(1)$ (`\label{thm:cbi-p-eq-three-counterexample}`). -/
theorem p_eq_three_gl2_center_squares_to_one :
    (∀ a : (ZMod 3)ˣ, a ^ 2 = 1) ∧
      (∀ a : (ZMod 3)ˣ, Matrix.det (scalarGL2 (ZMod 3) a).1 = 1) ∧
      (∀ a : (ZMod 3)ˣ, adZeroTwistedRep (ZMod 3) (scalarGL2 (ZMod 3) a) = 1) := by
  refine ⟨zmod_three_units_sq_eq_one, ?_, ?_⟩
  · intro a
    rw [det_scalarGL2, ← Units.val_pow_eq_pow_val, zmod_three_units_sq_eq_one a, Units.val_one]
  · intro a
    ext X
    rw [adZeroTwistedRep_scalarGL2, ← Units.val_pow_eq_pow_val, zmod_three_units_sq_eq_one a,
      Units.val_one, one_smul]
    rfl

/-- Full center failure at $p = 3$: **every** central matrix
$z \in Z(\mathrm{GL}_2(\mathbb{F}_3))$ acts trivially on $\mathrm{ad}^0(1)$, so
$\rho(z) - \mathrm{id}$ vanishes identically and fails to be bijective on
$\mathfrak{sl}_2(\mathbb{F}_3)$ (`\label{thm:cbi-p-eq-three-counterexample}`). -/
theorem p_eq_three_gl2_all_center_trivial
    {z : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)}
    (hz : z ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) :
    adZeroTwistedRep (ZMod 3) z = 1 ∧
      ¬ Function.Bijective
        ⇑((adZeroTwistedRep (ZMod 3) z).toLinearMap -
          LinearMap.id (R := ZMod 3) (M := TracelessMatTwo (ZMod 3))) := by
  obtain ⟨a, rfl⟩ := mem_center_gl2_iff_exists_scalarGL2.mp hz
  have h1 : adZeroTwistedRep (ZMod 3) (scalarGL2 (ZMod 3) a) = 1 :=
    p_eq_three_gl2_center_squares_to_one.2.2 a
  refine ⟨h1, fun hbij ↦ ?_⟩
  let φ : TracelessMatTwo (ZMod 3) →ₗ[ZMod 3] TracelessMatTwo (ZMod 3) :=
    (adZeroTwistedRep (ZMod 3) (scalarGL2 (ZMod 3) a)).toLinearMap - LinearMap.id
  have hφ0 : φ (chevalleyE (ZMod 3)) = φ 0 := by simp [φ, h1]
  exact chevalleyE_ne_zero (ZMod 3) (hbij.1 hφ0)

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete unconditional big-image witness at $p = 5$ (`\mathrm{GL}_2(\mathbb{F}_5)`):
$\dim_{\mathbb{F}_5} \mathfrak{sl}_2(\mathbb{F}_5) = 3$, $d^0(E) \neq 0$ in $B^1 \subseteq Z^1$,
both $H^0$ and $H^1$ vanish, and Maschke averaging vanishes for
$\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ over $\mathbb{F}_5$
(`\label{prop:cbi-concrete-p5-p7-witnesses}`). -/
theorem gl2_zmod5_big_image_witness :
    Module.finrank (ZMod 5) (TracelessMatTwo (ZMod 5)) = 3 ∧
      coboundaryMap (adZeroTwistedRep (ZMod 5)) (chevalleyE (ZMod 5)) ≠ 0 ∧
      ZerothCohomology (adZeroTwistedRep (ZMod 5)) = ⊥ ∧
      Subsingleton (FirstCohomology (adZeroTwistedRep (ZMod 5))) ∧
      Module.finrank (ZMod 5) (FirstCohomology (adZeroTwistedRep (ZMod 5))) = 0 ∧
      Subsingleton (FirstCohomology
        (trivialRep (Multiplicative (ZMod 3)) (ZMod 5) (ZMod 5))) := by
  have hp5 : 5 ≤ 5 := le_rfl
  refine ⟨finrank_tracelessMatTwo (ZMod 5), ?_, h0_gl2_adZeroTwisted_eq_bot 5 hp5,
    h1_gl2_adZeroTwisted_subsingleton 5 hp5, finrank_h1_gl2_adZeroTwisted_eq_zero 5 hp5, ?_⟩
  · intro h0
    have hmem : chevalleyE (ZMod 5) ∈ ZerothCohomology (adZeroTwistedRep (ZMod 5)) := h0
    rw [h0_gl2_adZeroTwisted_eq_bot 5 hp5, Submodule.mem_bot] at hmem
    exact chevalleyE_ne_zero (ZMod 5) hmem
  · apply h1_subsingleton_of_card_ne_zero
    rw [Fintype.card_multiplicative, ZMod.card]
    decide

/-- Concrete unconditional big-image witness at $p = 7$ (`\mathrm{GL}_2(\mathbb{F}_7)`):
$\dim_{\mathbb{F}_7} \mathfrak{sl}_2(\mathbb{F}_7) = 3$, $d^0(E) \neq 0$ in $B^1 \subseteq Z^1$,
both $H^0$ and $H^1$ vanish, and Maschke averaging vanishes for
$\mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$ over $\mathbb{F}_7$
(`\label{prop:cbi-concrete-p5-p7-witnesses}`). -/
theorem gl2_zmod7_big_image_witness :
    Module.finrank (ZMod 7) (TracelessMatTwo (ZMod 7)) = 3 ∧
      coboundaryMap (adZeroTwistedRep (ZMod 7)) (chevalleyE (ZMod 7)) ≠ 0 ∧
      ZerothCohomology (adZeroTwistedRep (ZMod 7)) = ⊥ ∧
      Subsingleton (FirstCohomology (adZeroTwistedRep (ZMod 7))) ∧
      Module.finrank (ZMod 7) (FirstCohomology (adZeroTwistedRep (ZMod 7))) = 0 ∧
      Subsingleton (FirstCohomology
        (trivialRep (Multiplicative (ZMod 5)) (ZMod 7) (ZMod 7))) := by
  have hp7 : 5 ≤ 7 := by omega
  refine ⟨finrank_tracelessMatTwo (ZMod 7), ?_, h0_gl2_adZeroTwisted_eq_bot 7 hp7,
    h1_gl2_adZeroTwisted_subsingleton 7 hp7, finrank_h1_gl2_adZeroTwisted_eq_zero 7 hp7, ?_⟩
  · intro h0
    have hmem : chevalleyE (ZMod 7) ∈ ZerothCohomology (adZeroTwistedRep (ZMod 7)) := h0
    rw [h0_gl2_adZeroTwisted_eq_bot 7 hp7, Submodule.mem_bot] at hmem
    exact chevalleyE_ne_zero (ZMod 7) hmem
  · apply h1_subsingleton_of_card_ne_zero
    rw [Fintype.card_multiplicative, ZMod.card]
    decide

/-- Elementary abelian $p$-group $G = \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})^2$
(`\label{prop:cbi-concrete-p5-p7-witnesses}`). -/
abbrev ElemAbPGroupTwo (p : ℕ) : Type := Multiplicative (ZMod p) × Multiplicative (ZMod p)

/-- Kernel of the first projection on `ElemAbPGroupTwo p`
(`\label{prop:cbi-concrete-p5-p7-witnesses}`). -/
def elemAbFstKer (p : ℕ) : Subgroup (ElemAbPGroupTwo p) :=
  (MonoidHom.fst (Multiplicative (ZMod p)) (Multiplicative (ZMod p))).ker

/-- Concrete non-vanishing inflation--restriction witness on `ElemAbPGroupTwo p` acting trivially on
$\mathbb{F}_p$, exhibiting nonzero inflated cohomology classes in $\mathrm{im}(\mathrm{inf})$ and
nonzero equivariant restriction homomorphisms in `EquivariantHom`
(`\label{prop:cbi-concrete-p5-p7-witnesses}`). -/
theorem ab_p_group_inflation_restriction_witness (p : ℕ) [Fact (Nat.Prime p)] :
    ∃ (cInf cRes : FirstCohomology (trivialRep (ElemAbPGroupTwo p) (ZMod p) (ZMod p))),
      cInf ∈ LinearMap.range
        (inflationMap (trivialRep (ElemAbPGroupTwo p) (ZMod p) (ZMod p)) (elemAbFstKer p)
          (fun _ _ ↦ MonoidHom.mem_ker.mpr rfl)) ∧
      cInf ≠ 0 ∧
      resToHom (trivialRep (ElemAbPGroupTwo p) (ZMod p) (ZMod p)) (elemAbFstKer p)
        (fun _ _ ↦ MonoidHom.mem_ker.mpr rfl) cRes ≠ 0 := by
  let ρ := trivialRep (ElemAbPGroupTwo p) (ZMod p) (ZMod p)
  have htriv : elemAbFstKer p ≤ ρ.ker := fun _ _ ↦ MonoidHom.mem_ker.mpr rfl
  let c₁ : OneCocycle ρ := ⟨fun g ↦ Multiplicative.toAdd g.1, fun g h ↦ by
    dsimp only
    rw [Prod.fst_mul, toAdd_mul, trivialRep_apply]⟩
  let c₂ : OneCocycle ρ := ⟨fun g ↦ Multiplicative.toAdd g.2, fun g h ↦ by
    dsimp only
    rw [Prod.snd_mul, toAdd_mul, trivialRep_apply]⟩
  refine ⟨firstCohomologyMk ρ c₁, firstCohomologyMk ρ c₂, ?_, ?_, ?_⟩
  · rw [range_inflationMap_eq_ker_resToHom ρ (elemAbFstKer p) htriv, LinearMap.mem_ker,
      resToHom_mk]
    ext n
    change Multiplicative.toAdd n.1.1 = 0
    have hn : n.1.1 = 1 := n.2
    rw [hn, toAdd_one]
  · rw [ne_eq, firstCohomologyMk_eq_zero_iff, oneCoboundary_trivialRep_eq_bot, Submodule.mem_bot]
    intro hc₁
    exact one_ne_zero (congrArg (fun c ↦ oneCocycleEval c (Multiplicative.ofAdd 1, 1)) hc₁ :
      (1 : ZMod p) = 0)
  · rw [ne_eq, resToHom_mk]
    intro hres
    let n₀ : elemAbFstKer p := ⟨(1, Multiplicative.ofAdd 1), rfl⟩
    exact one_ne_zero (congrArg (fun f ↦ equivariantHomEval f n₀) hres : (1 : ZMod p) = 0)

end SharpnessAndWitnesses

end NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.CocyclesBigImage
