/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Quillen's Plus-Construction Acyclic Homology Model and Whitehead's Lemma

Algebraic and cellular homology foundations for Quillen's $+$-construction on classifying spaces,
perfect normal subgroup attachments, Whitehead's commutator lemma for stable general linear groups,
and the identification $\pi_1(B\mathrm{GL}_\infty(R)^+) = K_1(R) \simeq
\mathrm{GL}_\infty(R)^{\mathrm{ab}}$, formalized under standard Lean axioms.

## Main definitions

* `IsChainBoundary`, `chainCycles`, `chainBoundaries`, `ChainHomology`, `homologyMap`,
  `IsChainHomotopy`: $\mathbb{N}$-graded chain complexes over a commutative ring, homology modules,
  functorial induced maps, and chain homotopies.
* `PlusCellChain`, `plusBoundary`, `plusInclusion`, `plusRetraction`, `plusHomologyEquiv`:
  cellular chain model $C_\bullet^+$ obtained by attaching $2$-cells lifting a perfect subgroup and
  $3$-cells killing the resulting $2$-cycles, together with the chain-homotopy equivalence
  inducing $H_q(C_\bullet) \xrightarrow{\sim} H_q(C_\bullet^+)$ for all $q \ge 0$.
* `IsPerfectSubgroup`, `PlusFundamentalGroup`, `plusPi1AbelianizationEquiv`:
  perfect subgroups $E = [E, E]$, universal $2$-cell quotient $\pi_1(BG^+) = G / E$, and canonical
  abelianization equivalence $(G / E)^{\mathrm{ab}} \simeq G^{\mathrm{ab}}$.
* `elementarySubgroup`, `reindex_finSum_mul`, `finSum_transvection_val`, `StableEndMatrix`,
  `StableGL`, `stableElementarySubgroup`, `AlgebraicK1`, `algebraicK1Mk`, `detK1`, `unitsToK1`:
  finite-rank and stable general linear and elementary groups, $K_1(R) = \mathrm{GL}_\infty(R) /
  E(R)$, and split determinant homomorphisms.

## Main results

* `plusHomologyEquiv`: $H_q(C_\bullet) \simeq_k H_q(C_\bullet^+)$ in all degrees $q \in \mathbb{N}$.
* `steinberg_transvection_comm`, `elementarySubgroup_isPerfect`: Steinberg commutator
  identity $[e_{ij}(a), e_{jk}(b)] = e_{ik}(ab)$ and perfectness $[E_n(R), E_n(R)] = E_n(R)$ for
  all $n \ge 3$.
* `whitehead_comm_mem_elem`, `stableElem_eq_commutator`: Whitehead's lemma
  $[\mathrm{GL}_\infty(R), \mathrm{GL}_\infty(R)] = E(R)$ and $[E(R), E(R)] = E(R)$.
* `k1AbelianizationEquiv`: $K_1(R) \simeq \mathrm{GL}_\infty(R)^{\mathrm{ab}}$.

## References

* D. Quillen, *Cohomology of groups*, Actes du Congrès International des Mathématiciens
  (Nice, 1970), Tome 2, Gauthier-Villars, Paris, 1971, pp. 47–51.
* J.-L. Loday, *K-théorie algébrique et représentations de groupes*, Ann. Sci. École Norm. Sup. (4)
  **9** (1976), no. 3, 309–377.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies, No. 72,
  Princeton University Press, 1971.
-/

public section

universe u

open Matrix
open scoped commutatorElement

namespace PaperLib.NumberTheory.Iwasawa.QuillenPlusHurewicz.PlusAcyclicHomology

/-! ### 1. Graded Chain Complexes, Homology, and Quillen's Cellular 2- and 3-Cell Attachment -/

/-- Boundary condition $\partial_q \circ \partial_{q+1} = 0$ on an $\mathbb{N}$-graded family of
$k$-linear differentials $d_q : C_{q+1} \to_k C_q$. -/
def IsChainBoundary {k : Type*} [CommRing k] {C : ℕ → Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)] (d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) : Prop :=
  ∀ q : ℕ, (d q).comp (d (q + 1)) = 0

/-- Submodule of $q$-cycles $Z_q(C_\bullet) \le C_q$ ($Z_0 = C_0$ and $Z_{r+1} = \ker d_r$). -/
@[expose]
def chainCycles {k : Type*} [CommRing k] {C : ℕ → Type u} [∀ q, AddCommGroup (C q)]
    [∀ q, Module k (C q)] (d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) : ∀ q : ℕ, Submodule k (C q)
  | 0 => ⊤
  | r + 1 => LinearMap.ker (d r)

/-- Submodule of $q$-boundaries $B_q(C_\bullet) = \mathrm{im}(d_q) \le C_q$. -/
@[expose]
def chainBoundaries {k : Type*} [CommRing k] {C : ℕ → Type u} [∀ q, AddCommGroup (C q)]
    [∀ q, Module k (C q)] (d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) (q : ℕ) : Submodule k (C q) :=
  LinearMap.range (d q)

/-- Every boundary is a cycle whenever $\partial_q \circ \partial_{q+1} = 0$. -/
theorem boundaries_le_cycles {k : Type*} [CommRing k] {C : ℕ → Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)]
    {d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q} (hd : IsChainBoundary d) (q : ℕ) :
    chainBoundaries d q ≤ chainCycles d q := by
  rcases q with _ | r
  · exact le_top
  · exact fun _ ⟨x, hx⟩ ↦ hx ▸ LinearMap.congr_fun (hd r) x

/-- Degree-$q$ homology $k$-module $H_q(C_\bullet) = Z_q(C_\bullet) / B_q(C_\bullet)$. -/
@[expose]
def ChainHomology {k : Type*} [CommRing k] {C : ℕ → Type u} [∀ q, AddCommGroup (C q)]
    [∀ q, Module k (C q)] (d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) (q : ℕ) : Type u :=
  chainCycles d q ⧸ (chainBoundaries d q).comap (chainCycles d q).subtype

instance instAddCommGroupChainHomology {k : Type*} [CommRing k] {C : ℕ → Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)] (d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) (q : ℕ) :
    AddCommGroup (ChainHomology d q) := Submodule.Quotient.addCommGroup _

instance instModuleChainHomology {k : Type*} [CommRing k] {C : ℕ → Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)] (d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) (q : ℕ) :
    Module k (ChainHomology d q) := Submodule.Quotient.module _

/-- Homology class $[z] \in H_q(C_\bullet)$ of a $q$-cycle $z \in Z_q(C_\bullet)$. -/
def mkHomologyClass {k : Type*} [CommRing k] {C : ℕ → Type u} [∀ q, AddCommGroup (C q)]
    [∀ q, Module k (C q)] (d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) {q : ℕ}
    (z : C q) (hz : z ∈ chainCycles d q) : ChainHomology d q := Submodule.Quotient.mk ⟨z, hz⟩

theorem mkHomologyClass_eq_zero_iff {k : Type*} [CommRing k] {C : ℕ → Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)] {d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q} {q : ℕ}
    (z : C q) (hz : z ∈ chainCycles d q) :
    mkHomologyClass d z hz = 0 ↔ z ∈ chainBoundaries d q := Submodule.Quotient.mk_eq_zero _

/-- Chain map condition $f_q \circ d^C_q = d^D_q \circ f_{q+1}$ for all $q \in \mathbb{N}$. -/
def IsChainMap {k : Type*} [CommRing k] {C D : ℕ → Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)] [∀ q, AddCommGroup (D q)] [∀ q, Module k (D q)]
    (dC : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) (dD : ∀ q : ℕ, D (q + 1) →ₗ[k] D q)
    (f : ∀ q : ℕ, C q →ₗ[k] D q) : Prop :=
  ∀ q : ℕ, (f q).comp (dC q) = (dD q).comp (f (q + 1))

/-- Every chain map sends $q$-cycles into $q$-cycles. -/
theorem map_cycles_le {k : Type*} [CommRing k] {C D : ℕ → Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)] [∀ q, AddCommGroup (D q)] [∀ q, Module k (D q)]
    {dC : ∀ q : ℕ, C (q + 1) →ₗ[k] C q} {dD : ∀ q : ℕ, D (q + 1) →ₗ[k] D q}
    {f : ∀ q : ℕ, C q →ₗ[k] D q} (hf : IsChainMap dC dD f) (q : ℕ) :
    (chainCycles dC q).map (f q) ≤ chainCycles dD q := by
  rcases q with _ | r
  · exact le_top
  · rintro _ ⟨x, hx, rfl⟩
    change (dD r) ((f (r + 1)) x) = 0
    have hcomm : (f r) ((dC r) x) = (dD r) ((f (r + 1)) x) := LinearMap.congr_fun (hf r) x
    rw [← hcomm, hx, map_zero]

/-- Induced $k$-linear map $H_q(f) : H_q(C_\bullet) \to_k H_q(D_\bullet)$ of a chain map. -/
def homologyMap {k : Type*} [CommRing k] {C D : ℕ → Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)] [∀ q, AddCommGroup (D q)] [∀ q, Module k (D q)]
    {dC : ∀ q : ℕ, C (q + 1) →ₗ[k] C q} {dD : ∀ q : ℕ, D (q + 1) →ₗ[k] D q}
    {f : ∀ q : ℕ, C q →ₗ[k] D q} (hf : IsChainMap dC dD f) (q : ℕ) :
    ChainHomology dC q →ₗ[k] ChainHomology dD q :=
  Submodule.mapQ ((chainBoundaries dC q).comap (chainCycles dC q).subtype)
    ((chainBoundaries dD q).comap (chainCycles dD q).subtype)
    ((f q).restrict (fun _ hx ↦ map_cycles_le hf q (Submodule.mem_map_of_mem hx)))
    (by
      rintro ⟨x, _⟩ ⟨w, hw⟩
      exact ⟨(f (q + 1)) w, (LinearMap.congr_fun (hf q) w).symm.trans (congrArg (f q) hw)⟩)

@[simp]
theorem homologyMap_mk {k : Type*} [CommRing k] {C D : ℕ → Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)] [∀ q, AddCommGroup (D q)] [∀ q, Module k (D q)]
    {dC : ∀ q : ℕ, C (q + 1) →ₗ[k] C q} {dD : ∀ q : ℕ, D (q + 1) →ₗ[k] D q}
    {f : ∀ q : ℕ, C q →ₗ[k] D q} (hf : IsChainMap dC dD f) {q : ℕ}
    (z : C q) (hz : z ∈ chainCycles dC q) :
    homologyMap hf q (mkHomologyClass dC z hz) =
      mkHomologyClass dD (f q z) (map_cycles_le hf q (Submodule.mem_map_of_mem hz)) := by rfl

theorem isChainMap_id {k : Type*} [CommRing k] {C : ℕ → Type u} [∀ q, AddCommGroup (C q)]
    [∀ q, Module k (C q)] (d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) :
    IsChainMap d d (fun _ ↦ LinearMap.id) := fun _ ↦ rfl

theorem isChainMap_comp {k : Type*} [CommRing k] {C D E : ℕ → Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)] [∀ q, AddCommGroup (D q)] [∀ q, Module k (D q)]
    [∀ q, AddCommGroup (E q)] [∀ q, Module k (E q)]
    {dC : ∀ q : ℕ, C (q + 1) →ₗ[k] C q} {dD : ∀ q : ℕ, D (q + 1) →ₗ[k] D q}
    {dE : ∀ q : ℕ, E (q + 1) →ₗ[k] E q} {f : ∀ q : ℕ, C q →ₗ[k] D q} {g : ∀ q : ℕ, D q →ₗ[k] E q}
    (hf : IsChainMap dC dD f) (hg : IsChainMap dD dE g) :
    IsChainMap dC dE (fun r ↦ (g r).comp (f r)) := fun r ↦ by
  rw [LinearMap.comp_assoc, hf r, ← LinearMap.comp_assoc, hg r, LinearMap.comp_assoc]

@[simp]
theorem homologyMap_id {k : Type*} [CommRing k] {C : ℕ → Type u} [∀ q, AddCommGroup (C q)]
    [∀ q, Module k (C q)] (d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) (q : ℕ) :
    homologyMap (isChainMap_id d) q = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨⟨_, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem homologyMap_comp {k : Type*} [CommRing k] {C D E : ℕ → Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)] [∀ q, AddCommGroup (D q)] [∀ q, Module k (D q)]
    [∀ q, AddCommGroup (E q)] [∀ q, Module k (E q)]
    {dC : ∀ q : ℕ, C (q + 1) →ₗ[k] C q} {dD : ∀ q : ℕ, D (q + 1) →ₗ[k] D q}
    {dE : ∀ q : ℕ, E (q + 1) →ₗ[k] E q} {f : ∀ q : ℕ, C q →ₗ[k] D q} {g : ∀ q : ℕ, D q →ₗ[k] E q}
    (hf : IsChainMap dC dD f) (hg : IsChainMap dD dE g) (q : ℕ) :
    (homologyMap hg q).comp (homologyMap hf q) = homologyMap (isChainMap_comp hf hg) q := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨⟨_, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- Chain homotopy $h_q : C_q \to_k D_{q+1}$ between chain maps $f, g : C_\bullet \to D_\bullet$:
$f_0 - g_0 = d^D_0 \circ h_0$ and $f_{q+1} - g_{q+1} = d^D_{q+1} \circ h_{q+1} + h_q \circ d^C_q$.
-/
def IsChainHomotopy {k : Type*} [CommRing k] {C D : ℕ → Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)] [∀ q, AddCommGroup (D q)] [∀ q, Module k (D q)]
    (dC : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) (dD : ∀ q : ℕ, D (q + 1) →ₗ[k] D q)
    (f g : ∀ q : ℕ, C q →ₗ[k] D q) (h : ∀ q : ℕ, C q →ₗ[k] D (q + 1)) : Prop :=
  f 0 - g 0 = (dD 0).comp (h 0) ∧
    ∀ q : ℕ, f (q + 1) - g (q + 1) = (dD (q + 1)).comp (h (q + 1)) + (h q).comp (dC q)

/-- Chain-homotopic chain maps induce identical homomorphisms on homology in all degrees. -/
theorem homologyMap_eq_of_homotopy {k : Type*} [CommRing k] {C D : ℕ → Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)] [∀ q, AddCommGroup (D q)] [∀ q, Module k (D q)]
    {dC : ∀ q : ℕ, C (q + 1) →ₗ[k] C q} {dD : ∀ q : ℕ, D (q + 1) →ₗ[k] D q}
    {f g : ∀ q : ℕ, C q →ₗ[k] D q} {h : ∀ q : ℕ, C q →ₗ[k] D (q + 1)}
    (hf : IsChainMap dC dD f) (hg : IsChainMap dC dD g) (hh : IsChainHomotopy dC dD f g h) (q : ℕ) :
    homologyMap hf q = homologyMap hg q := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change homologyMap hf q (mkHomologyClass dC z hz) = homologyMap hg q (mkHomologyClass dC z hz)
  rw [homologyMap_mk, homologyMap_mk, ← sub_eq_zero]
  change Submodule.Quotient.mk (⟨f q z - g q z, _⟩ : chainCycles dD q) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  rcases q with _ | r
  · exact ⟨h 0 z, (LinearMap.congr_fun hh.1 z).symm⟩
  · have hr := LinearMap.congr_fun (hh.2 r) z
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at hr
    have hdz : dC r z = 0 := hz
    rw [hdz, map_zero, add_zero] at hr
    exact ⟨h (r + 1) z, hr.symm⟩

/-- Cellular chain modules $C_q^+$ of Quillen's $+$-construction obtained by attaching $2$-cells
$W_2$ and $3$-cells $W_3$. -/
@[expose]
def PlusCellChain (C : ℕ → Type u) (W₂ W₃ : Type u) : ℕ → Type u
  | 0 => C 0
  | 1 => C 1
  | 2 => C 2 × W₂
  | 3 => C 3 × W₃
  | r + 4 => C (r + 4)

instance instAddCommGroupPlusCellChain {C : ℕ → Type u} {W₂ W₃ : Type u}
    [∀ q, AddCommGroup (C q)] [AddCommGroup W₂] [AddCommGroup W₃] :
    ∀ q : ℕ, AddCommGroup (PlusCellChain C W₂ W₃ q)
  | 0 => inferInstanceAs (AddCommGroup (C 0))
  | 1 => inferInstanceAs (AddCommGroup (C 1))
  | 2 => inferInstanceAs (AddCommGroup (C 2 × W₂))
  | 3 => inferInstanceAs (AddCommGroup (C 3 × W₃))
  | r + 4 => inferInstanceAs (AddCommGroup (C (r + 4)))

instance instModulePlusCellChain {k : Type*} [CommRing k] {C : ℕ → Type u} {W₂ W₃ : Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)]
    [AddCommGroup W₂] [Module k W₂] [AddCommGroup W₃] [Module k W₃] :
    ∀ q : ℕ, Module k (PlusCellChain C W₂ W₃ q)
  | 0 => inferInstanceAs (Module k (C 0))
  | 1 => inferInstanceAs (Module k (C 1))
  | 2 => inferInstanceAs (Module k (C 2 × W₂))
  | 3 => inferInstanceAs (Module k (C 3 × W₃))
  | r + 4 => inferInstanceAs (Module k (C (r + 4)))

/-- Cellular boundary operator $\partial_q^+ : C_{q+1}^+ \to_k C_q^+$ attached to a $2$-chain
perfectness lift $\sigma_2 : W_2 \to_k C_2$ and $3$-cell acyclicity isomorphism
$\psi : W_3 \simeq_k W_2$. -/
def plusBoundary {k : Type*} [CommRing k] {C : ℕ → Type u} {W₂ W₃ : Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)]
    [AddCommGroup W₂] [Module k W₂] [AddCommGroup W₃] [Module k W₃]
    (d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) (σ₂ : W₂ →ₗ[k] C 2) (ψ : W₃ ≃ₗ[k] W₂) :
    ∀ q : ℕ, PlusCellChain C W₂ W₃ (q + 1) →ₗ[k] PlusCellChain C W₂ W₃ q
  | 0 => d 0
  | 1 => (d 1).comp (LinearMap.fst k (C 2) W₂ + σ₂.comp (LinearMap.snd k (C 2) W₂))
  | 2 => LinearMap.prod
      ((d 2).comp (LinearMap.fst k (C 3) W₃) -
        (σ₂.comp ψ.toLinearMap).comp (LinearMap.snd k (C 3) W₃))
      (ψ.toLinearMap.comp (LinearMap.snd k (C 3) W₃))
  | 3 => LinearMap.prod (d 3) 0
  | r + 4 => d (r + 4)

/-- `plusBoundary d σ₂ ψ` satisfies $\partial_q^+ \circ \partial_{q+1}^+ = 0$ in all degrees. -/
theorem plusBoundary_isChainBoundary {k : Type*} [CommRing k] {C : ℕ → Type u} {W₂ W₃ : Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)]
    [AddCommGroup W₂] [Module k W₂] [AddCommGroup W₃] [Module k W₃]
    {d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q} (hd : IsChainBoundary d)
    (σ₂ : W₂ →ₗ[k] C 2) (ψ : W₃ ≃ₗ[k] W₂) :
    IsChainBoundary (plusBoundary d σ₂ ψ) := by
  intro q
  match q with
  | 0 => exact LinearMap.ext fun ⟨c₂, w₂⟩ ↦ LinearMap.congr_fun (hd 0) (c₂ + σ₂ w₂)
  | 1 =>
    refine LinearMap.ext fun ⟨c₃, w₃⟩ ↦ ?_
    change (d 1) ((d 2) c₃ - σ₂ (ψ w₃) + σ₂ (ψ w₃)) = 0
    rw [sub_add_cancel]
    exact LinearMap.congr_fun (hd 1) c₃
  | 2 =>
    refine LinearMap.ext fun c₄ ↦ Prod.ext ?_ (map_zero ψ)
    change (d 2) ((d 3) c₄) - σ₂ (ψ 0) = 0
    rw [map_zero, map_zero, sub_zero]
    exact LinearMap.congr_fun (hd 2) c₄
  | 3 => exact LinearMap.ext fun c₅ ↦ Prod.ext (LinearMap.congr_fun (hd 3) c₅) rfl
  | r + 4 => exact hd (r + 4)

/-- Canonical cellular inclusion $\iota_q : C_q \hookrightarrow C_q^+$. -/
def plusInclusion {k : Type*} [CommRing k] {C : ℕ → Type u} {W₂ W₃ : Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)]
    [AddCommGroup W₂] [Module k W₂] [AddCommGroup W₃] [Module k W₃] :
    ∀ q : ℕ, C q →ₗ[k] PlusCellChain C W₂ W₃ q
  | 0 | 1 | _ + 4 => LinearMap.id
  | 2 => LinearMap.inl k (C 2) W₂
  | 3 => LinearMap.inl k (C 3) W₃

/-- Cellular retraction $\rho_q : C_q^+ \to_k C_q$ folding attached $2$-cells back along $\sigma_2$.
-/
def plusRetraction {k : Type*} [CommRing k] {C : ℕ → Type u} {W₂ W₃ : Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)]
    [AddCommGroup W₂] [Module k W₂] [AddCommGroup W₃] [Module k W₃] (σ₂ : W₂ →ₗ[k] C 2) :
    ∀ q : ℕ, PlusCellChain C W₂ W₃ q →ₗ[k] C q
  | 0 | 1 | _ + 4 => LinearMap.id
  | 2 => LinearMap.fst k (C 2) W₂ + σ₂.comp (LinearMap.snd k (C 2) W₂)
  | 3 => LinearMap.fst k (C 3) W₃

/-- Explicit cellular chain homotopy $h_q : C_q^+ \to_k C_{q+1}^+$ supported in degree $2$. -/
def plusChainHomotopy {k : Type*} [CommRing k] {C : ℕ → Type u} {W₂ W₃ : Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)]
    [AddCommGroup W₂] [Module k W₂] [AddCommGroup W₃] [Module k W₃] (ψ : W₃ ≃ₗ[k] W₂) :
    ∀ q : ℕ, PlusCellChain C W₂ W₃ q →ₗ[k] PlusCellChain C W₂ W₃ (q + 1)
  | 0 | 1 | 3 | _ + 4 => 0
  | 2 => (LinearMap.inr k (C 3) W₃).comp (ψ.symm.toLinearMap.comp (LinearMap.snd k (C 2) W₂))

theorem plusInclusion_isChainMap {k : Type*} [CommRing k] {C : ℕ → Type u} {W₂ W₃ : Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)]
    [AddCommGroup W₂] [Module k W₂] [AddCommGroup W₃] [Module k W₃]
    (d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) (σ₂ : W₂ →ₗ[k] C 2) (ψ : W₃ ≃ₗ[k] W₂) :
    IsChainMap d (plusBoundary d σ₂ ψ) plusInclusion := by
  intro q
  match q with
  | 0 | 3 | _ + 4 => rfl
  | 1 =>
    refine LinearMap.ext fun c₂ ↦ ?_
    change (d 1) c₂ = (d 1) (c₂ + σ₂ 0)
    simp
  | 2 =>
    refine LinearMap.ext fun c₃ ↦ Prod.ext ?_ (map_zero ψ).symm
    change (d 2) c₃ = (d 2) c₃ - σ₂ (ψ 0)
    simp

theorem plusRetraction_isChainMap {k : Type*} [CommRing k] {C : ℕ → Type u} {W₂ W₃ : Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)]
    [AddCommGroup W₂] [Module k W₂] [AddCommGroup W₃] [Module k W₃]
    (d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) (σ₂ : W₂ →ₗ[k] C 2) (ψ : W₃ ≃ₗ[k] W₂) :
    IsChainMap (plusBoundary d σ₂ ψ) d (plusRetraction σ₂) := by
  intro q
  match q with
  | 0 | 1 | 3 | _ + 4 => rfl
  | 2 => exact LinearMap.ext fun ⟨c₃, w₃⟩ ↦ sub_add_cancel ((d 2) c₃) (σ₂ (ψ w₃))

theorem plusRetraction_comp_incl {k : Type*} [CommRing k] {C : ℕ → Type u} {W₂ W₃ : Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)]
    [AddCommGroup W₂] [Module k W₂] [AddCommGroup W₃] [Module k W₃]
    (σ₂ : W₂ →ₗ[k] C 2) (q : ℕ) :
    (plusRetraction σ₂ q).comp (plusInclusion (W₂ := W₂) (W₃ := W₃) q) = LinearMap.id := by
  match q with
  | 0 | 1 | 3 | _ + 4 => rfl
  | 2 =>
    refine LinearMap.ext fun c₂ ↦ ?_
    change c₂ + σ₂ 0 = c₂
    simp

theorem plusIncl_comp_retr_homotopic {k : Type*} [CommRing k] {C : ℕ → Type u}
    {W₂ W₃ : Type u} [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)]
    [AddCommGroup W₂] [Module k W₂] [AddCommGroup W₃] [Module k W₃]
    (d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) (σ₂ : W₂ →ₗ[k] C 2) (ψ : W₃ ≃ₗ[k] W₂) :
    IsChainHomotopy (plusBoundary d σ₂ ψ) (plusBoundary d σ₂ ψ)
      (fun _ ↦ LinearMap.id)
      (fun q ↦ (plusInclusion q).comp (plusRetraction σ₂ q))
      (plusChainHomotopy ψ) := by
  refine ⟨LinearMap.ext fun x ↦ (sub_self x).trans (map_zero (plusBoundary d σ₂ ψ 0)).symm,
    fun q ↦ ?_⟩
  match q with
  | 0 =>
    exact LinearMap.ext fun x ↦
      (sub_self x).trans ((add_zero _).trans (map_zero (plusBoundary d σ₂ ψ 1))).symm
  | 3 =>
    exact LinearMap.ext fun x ↦
      (sub_self x).trans ((add_zero _).trans (map_zero (plusBoundary d σ₂ ψ 4))).symm
  | r + 4 =>
    exact LinearMap.ext fun x ↦
      (sub_self x).trans ((add_zero _).trans (map_zero (plusBoundary d σ₂ ψ (r + 5)))).symm
  | 1 =>
    refine LinearMap.ext fun ⟨c₂, w₂⟩ ↦ Prod.ext ?_ ?_
    · change c₂ - (c₂ + σ₂ w₂) = (d 2) 0 - σ₂ (ψ (ψ.symm w₂)) + 0
      rw [map_zero, ψ.apply_symm_apply]
      abel
    · change w₂ - 0 = ψ (ψ.symm w₂) + 0
      rw [ψ.apply_symm_apply, sub_zero, add_zero]
  | 2 =>
    refine LinearMap.ext fun ⟨c₃, w₃⟩ ↦ Prod.ext ?_ ?_
    · change c₃ - c₃ = (d 3) 0 + 0
      rw [sub_self, map_zero, add_zero]
    · change w₃ - 0 = 0 + ψ.symm (ψ w₃)
      rw [ψ.symm_apply_apply, sub_zero, zero_add]

/-- **Quillen's Acyclic Cellular $+$-Attachment Homology Isomorphism**:
attaching $2$-cells $W_2$ whose boundaries lift along $\sigma_2 : W_2 \to_k C_2$ and $3$-cells
$W_3 \simeq_k W_2$ killing the resulting $2$-cycles induces a canonical $k$-linear isomorphism
$H_q(C_\bullet) \xrightarrow{\sim} H_q(C_\bullet^+)$ in all degrees $q \in \mathbb{N}$
(Quillen 1970; Loday 1976, Théorème 1.1.1). -/
def plusHomologyEquiv {k : Type*} [CommRing k] {C : ℕ → Type u} {W₂ W₃ : Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)]
    [AddCommGroup W₂] [Module k W₂] [AddCommGroup W₃] [Module k W₃]
    (d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) (σ₂ : W₂ →ₗ[k] C 2) (ψ : W₃ ≃ₗ[k] W₂) (q : ℕ) :
    ChainHomology d q ≃ₗ[k] ChainHomology (plusBoundary d σ₂ ψ) q :=
  let fwd := homologyMap (plusInclusion_isChainMap d σ₂ ψ) q
  let bwd := homologyMap (plusRetraction_isChainMap d σ₂ ψ) q
  have hcomp_left : bwd.comp fwd = LinearMap.id := by
    dsimp only [fwd, bwd]
    rw [homologyMap_comp]
    have hid : (fun r ↦ (plusRetraction σ₂ r).comp
        (plusInclusion (W₂ := W₂) (W₃ := W₃) r)) = fun _ ↦ LinearMap.id :=
      funext (plusRetraction_comp_incl σ₂)
    have hcongr : homologyMap (isChainMap_comp (plusInclusion_isChainMap d σ₂ ψ)
        (plusRetraction_isChainMap d σ₂ ψ)) q = homologyMap (isChainMap_id d) q := by congr 1
    rw [hcongr, homologyMap_id]
  have hcomp_right : fwd.comp bwd = LinearMap.id := by
    dsimp only [fwd, bwd]
    rw [homologyMap_comp,
      ← homologyMap_eq_of_homotopy (isChainMap_id (plusBoundary d σ₂ ψ))
        (isChainMap_comp (plusRetraction_isChainMap d σ₂ ψ) (plusInclusion_isChainMap d σ₂ ψ))
        (plusIncl_comp_retr_homotopic d σ₂ ψ) q,
      homologyMap_id]
  { fwd with
    invFun := bwd
    left_inv := fun x ↦ LinearMap.congr_fun hcomp_left x
    right_inv := fun y ↦ LinearMap.congr_fun hcomp_right y }

@[simp]
theorem plusHomologyEquiv_apply {k : Type*} [CommRing k] {C : ℕ → Type u} {W₂ W₃ : Type u}
    [∀ q, AddCommGroup (C q)] [∀ q, Module k (C q)]
    [AddCommGroup W₂] [Module k W₂] [AddCommGroup W₃] [Module k W₃]
    (d : ∀ q : ℕ, C (q + 1) →ₗ[k] C q) (σ₂ : W₂ →ₗ[k] C 2) (ψ : W₃ ≃ₗ[k] W₂)
    (q : ℕ) (x : ChainHomology d q) :
    plusHomologyEquiv d σ₂ ψ q x = homologyMap (plusInclusion_isChainMap d σ₂ ψ) q x := by rfl

/-- Closed concrete ground evaluation for `ChainHomology`, `PlusCellChain`, and `plusHomologyEquiv`
in degree $2$ over $\mathbb{Z}$ with attached cell lattice $\mathbb{Z} \times \mathbb{Z}$. -/
theorem plusHomology_ground :
    IsChainBoundary (k := ℤ) (C := fun _ ↦ ℤ) (fun _ ↦ 0) ∧
      plusHomologyEquiv (C := fun _ ↦ ℤ) (fun _ ↦ 0)
        (3 • LinearMap.fst ℤ ℤ ℤ - 5 • LinearMap.snd ℤ ℤ ℤ) (LinearEquiv.prodComm ℤ ℤ ℤ) 2
        (mkHomologyClass (C := fun _ ↦ ℤ) (fun _ ↦ 0) (q := 2) (1 : ℤ)
          (LinearMap.mem_ker.mpr rfl)) ≠ 0 := by
  refine ⟨fun _ ↦ rfl, fun h0 ↦ ?_⟩
  let eqv := plusHomologyEquiv (C := fun _ ↦ ℤ) (fun _ ↦ 0)
    (3 • LinearMap.fst ℤ ℤ ℤ - 5 • LinearMap.snd ℤ ℤ ℤ) (LinearEquiv.prodComm ℤ ℤ ℤ) 2
  have hret := congrArg eqv.symm h0
  rw [LinearEquiv.symm_apply_apply, map_zero] at hret
  rcases (mkHomologyClass_eq_zero_iff (C := fun _ ↦ ℤ) (d := fun _ ↦ 0) (q := 2) (1 : ℤ)
    (LinearMap.mem_ker.mpr rfl)).mp hret with ⟨w, hw⟩
  exact zero_ne_one (hw : (0 : ℤ →ₗ[ℤ] ℤ) w = 1)

/-! ### 2. Perfect Subgroups and Universal Fundamental Group Quotient `π₁(BG⁺) = G / E` -/

/-- A subgroup $E \le G$ is **perfect** if $[E, E] = E$. -/
def IsPerfectSubgroup {G : Type*} [Group G] (E : Subgroup G) : Prop := ⁅E, E⁆ = E

/-- For every subgroup $E \le G$, $[E, E] \le E$. -/
private theorem commutator_self_le {G : Type*} [Group G] (E : Subgroup G) : ⁅E, E⁆ ≤ E :=
  Subgroup.commutator_le.mpr fun _ h₁ _ h₂ ↦
    E.mul_mem (E.mul_mem (E.mul_mem h₁ h₂) (E.inv_mem h₁)) (E.inv_mem h₂)

theorem isPerfectSubgroup_iff_le {G : Type*} [Group G] (E : Subgroup G) :
    IsPerfectSubgroup E ↔ E ≤ ⁅E, E⁆ :=
  ⟨fun h ↦ h.symm.le, fun h ↦ le_antisymm (commutator_self_le E) h⟩

/-- Every perfect subgroup $E \le G$ is contained in the commutator subgroup $[G, G]$. -/
theorem perfect_le_commutator {G : Type*} [Group G] {E : Subgroup G} (hE : IsPerfectSubgroup E) :
    E ≤ commutator G := hE ▸ Subgroup.commutator_mono le_top le_top

/-- Every homomorphism from $G$ into an abelian group vanishes on any perfect subgroup $E \le G$. -/
theorem perfect_le_ker_of_comm {G A : Type*} [Group G] [CommGroup A] {E : Subgroup G}
    (hE : IsPerfectSubgroup E) (f : G →* A) : E ≤ f.ker :=
  (perfect_le_commutator hE).trans (Group.Abelianization.commutator_le_ker f)

/-- Algebraic model of Quillen's fundamental group $\pi_1(BG^+) = G / E$ obtained by quotienting
$G$ by a subgroup $E \le G$ (a group when $E \trianglelefteq G$). -/
@[expose]
def PlusFundamentalGroup (G : Type*) [Group G] (E : Subgroup G) : Type _ := G ⧸ E

instance instGroupPlusFundamentalGroup (G : Type*) [Group G] (E : Subgroup G) [E.Normal] :
    Group (PlusFundamentalGroup G E) := inferInstanceAs (Group (G ⧸ E))

/-- Canonical quotient homomorphism $\pi_1(BG) = G \twoheadrightarrow \pi_1(BG^+) = G / E$. -/
def plusPi1Mk {G : Type*} [Group G] (E : Subgroup G) [E.Normal] : G →* PlusFundamentalGroup G E :=
  QuotientGroup.mk' E

/-- Universal factorization of homomorphisms $f : G \to* H$ vanishing on $E$ through
$\pi_1(BG^+) = G / E$. -/
def plusPi1Lift {G H : Type*} [Group G] [Group H] (E : Subgroup G) [E.Normal]
    (f : G →* H) (hf : E ≤ f.ker) : PlusFundamentalGroup G E →* H := QuotientGroup.lift E f hf

@[simp]
theorem plusPi1Lift_mk {G H : Type*} [Group G] [Group H] (E : Subgroup G) [E.Normal]
    (f : G →* H) (hf : E ≤ f.ker) (g : G) : plusPi1Lift E f hf (plusPi1Mk E g) = f g := by rfl

/-- **Abelianization Invariance $H_1(BG; \mathbb{Z}) \simeq H_1(BG^+; \mathbb{Z})$**:
for any normal perfect subgroup $E \trianglelefteq G$, killing $E$ preserves abelianization:
$(G / E)^{\mathrm{ab}} \simeq* G^{\mathrm{ab}}$. -/
def plusPi1AbelianizationEquiv {G : Type*} [Group G] (E : Subgroup G) [E.Normal]
    (hE : IsPerfectSubgroup E) :
    Group.Abelianization (PlusFundamentalGroup G E) ≃* Group.Abelianization G :=
  let toG : Group.Abelianization (PlusFundamentalGroup G E) →* Group.Abelianization G :=
    Group.Abelianization.lift
      (plusPi1Lift E Group.Abelianization.of (perfect_le_ker_of_comm hE Group.Abelianization.of))
  let fromG : Group.Abelianization G →* Group.Abelianization (PlusFundamentalGroup G E) :=
    Group.Abelianization.map (plusPi1Mk E)
  MonoidHom.toMulEquiv toG fromG
    (by
      ext q
      exact QuotientGroup.induction_on q fun _ ↦ rfl)
    (by
      ext
      rfl)

/-- For a normal perfect subgroup $E \trianglelefteq G$, the fundamental group $\pi_1(BG^+) = G / E$
is abelian if and only if $E = [G, G]$. -/
theorem comm_plusPi1_iff_eq_comm {G : Type*} [Group G] (E : Subgroup G)
    [E.Normal] (hE : IsPerfectSubgroup E) :
    IsMulCommutative (PlusFundamentalGroup G E) ↔ E = commutator G := by
  refine ⟨fun _ ↦ le_antisymm (perfect_le_commutator hE) ?_, fun heq ↦ ?_⟩
  · rw [_root_.commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨g₁, g₂, rfl⟩
    have h1 : plusPi1Mk E ⁅g₁, g₂⁆ = 1 := by
      rw [map_commutatorElement]
      exact Commute.commutator_eq (mul_comm' _ _)
    exact (QuotientGroup.ker_mk' E : (plusPi1Mk E).ker = E) ▸ MonoidHom.mem_ker.mpr h1
  · refine ⟨⟨fun a b ↦ QuotientGroup.induction_on a fun x ↦
      QuotientGroup.induction_on b fun y ↦ QuotientGroup.eq.mpr ?_⟩⟩
    have hcomm_mem : ⁅y⁻¹, x⁻¹⁆ ∈ E := by
      rw [heq, _root_.commutator_eq_closure]
      exact Subgroup.subset_closure ⟨y⁻¹, x⁻¹, rfl⟩
    have hid : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by simp [commutatorElement_def, mul_assoc]
    rwa [hid]

/-! ### 3. Elementary Matrices, Steinberg Commutators, and Finite-Rank Whitehead Block Lemma -/

/-- Subgroup $E_n(R) \le \mathrm{GL}_n(R)$ generated by elementary transvection matrices
$e_{ij}(c) = I_n + c E_{ij}$ ($i \ne j$). -/
def elementarySubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) :=
  Subgroup.closure
    {g | ∃ (i j : Fin n) (hij : i ≠ j) (c : R),
      Matrix.GeneralLinearGroup.transvection i j hij c = g}

theorem transvection_mem_elementary {n : ℕ} {R : Type*} [CommRing R]
    (i j : Fin n) (hij : i ≠ j) (c : R) :
    Matrix.GeneralLinearGroup.transvection i j hij c ∈ elementarySubgroup n R :=
  Subgroup.subset_closure ⟨i, j, hij, c, rfl⟩

theorem elementarySubgroup_le_iff {n : ℕ} {R : Type*} [CommRing R]
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) R)} :
    elementarySubgroup n R ≤ H ↔
      ∀ (i j : Fin n) (hij : i ≠ j) (c : R),
        Matrix.GeneralLinearGroup.transvection i j hij c ∈ H := by
  rw [elementarySubgroup, Subgroup.closure_le]
  refine ⟨fun h i j hij c ↦ h ⟨i, j, hij, c, rfl⟩, ?_⟩
  rintro h _ ⟨i, j, hij, c, rfl⟩
  exact h i j hij c

/-- Every matrix in $E_n(R)$ has determinant $1$. -/
theorem det_eq_one_of_mem_elementary {n : ℕ} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin n) R} (hg : g ∈ elementarySubgroup n R) :
    g.val.det = 1 := by
  have hle : elementarySubgroup n R ≤
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) R →* Rˣ).ker :=
    elementarySubgroup_le_iff.mpr fun i j hij c ↦
      MonoidHom.mem_ker.mpr (Units.ext (Matrix.det_transvection_of_ne i j hij c))
  exact congrArg Units.val (hle hg)

/-- **Steinberg Commutator Relation**: for pairwise distinct $i, j, k \in \mathrm{Fin}\,n$ and
$a, b \in R$, $[e_{ij}(a), e_{jk}(b)] = e_{ik}(ab)$ in $\mathrm{GL}_n(R)$. -/
theorem steinberg_transvection_comm {n : ℕ} {R : Type*} [CommRing R]
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    ⁅Matrix.GeneralLinearGroup.transvection i j hij a,
      Matrix.GeneralLinearGroup.transvection j k hjk b⁆ =
      Matrix.GeneralLinearGroup.transvection i k hik (a * b) := by
  apply Units.ext
  change (1 + Matrix.single i j a) * (1 + Matrix.single j k b) *
      (1 + Matrix.single i j (-a)) * (1 + Matrix.single j k (-b)) = 1 + Matrix.single i k (a * b)
  have hstep1 : (1 + Matrix.single i j a) * (1 + Matrix.single j k b) =
      1 + Matrix.single i j a + Matrix.single j k b + Matrix.single i k (a * b) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.single_mul_single_same]
    abel
  have hstep2 : (1 + Matrix.single i j a + Matrix.single j k b + Matrix.single i k (a * b)) *
      (1 + Matrix.single i j (-a)) = 1 + Matrix.single j k b + Matrix.single i k (a * b) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.single_mul_single_of_ne a i j i hij.symm (-a),
      Matrix.single_mul_single_of_ne b j k i hik.symm (-a),
      Matrix.single_mul_single_of_ne (a * b) i k i hik.symm (-a), add_zero]
    calc 1 + Matrix.single i j a + Matrix.single j k b + Matrix.single i k (a * b) +
          Matrix.single i j (-a)
        = 1 + Matrix.single j k b + Matrix.single i k (a * b) +
          (Matrix.single i j a + Matrix.single i j (-a)) := by abel
      _ = 1 + Matrix.single j k b + Matrix.single i k (a * b) := by
          rw [← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]
  have hstep3 : (1 + Matrix.single j k b + Matrix.single i k (a * b)) *
      (1 + Matrix.single j k (-b)) = 1 + Matrix.single i k (a * b) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.single_mul_single_of_ne b j k j hjk.symm (-b),
      Matrix.single_mul_single_of_ne (a * b) i k j hjk.symm (-b), add_zero]
    calc 1 + Matrix.single j k b + Matrix.single i k (a * b) + Matrix.single j k (-b)
        = 1 + Matrix.single i k (a * b) +
          (Matrix.single j k b + Matrix.single j k (-b)) := by abel
      _ = 1 + Matrix.single i k (a * b) := by
          rw [← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]
  rw [hstep1, hstep2, hstep3]

/-- **Perfectness of $E_n(R)$ for $n \ge 3$**: for every commutative ring $R$ and $n \ge 3$,
$[E_n(R), E_n(R)] = E_n(R)$ and $E_n(R) \le [\mathrm{GL}_n(R), \mathrm{GL}_n(R)]$. -/
theorem elementarySubgroup_isPerfect {n : ℕ} (hn : 3 ≤ n) (R : Type*) [CommRing R] :
    IsPerfectSubgroup (elementarySubgroup n R) ∧
      elementarySubgroup n R ≤ commutator (Matrix.GeneralLinearGroup (Fin n) R) := by
  have hperf : IsPerfectSubgroup (elementarySubgroup n R) := by
    rw [isPerfectSubgroup_iff_le, elementarySubgroup_le_iff]
    intro i k hik c
    let jNat : ℕ := if (i : ℕ) = 0 ∨ (k : ℕ) = 0 then
      (if (i : ℕ) = 1 ∨ (k : ℕ) = 1 then 2 else 1) else 0
    have hj_ok : jNat < n ∧ (i : ℕ) ≠ jNat ∧ jNat ≠ (k : ℕ) := by
      dsimp only [jNat]
      by_cases h0 : (i : ℕ) = 0 ∨ (k : ℕ) = 0
      · by_cases h1 : (i : ℕ) = 1 ∨ (k : ℕ) = 1
        · rw [ite_eq_left h0, ite_eq_left h1]
          have hne : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hik (Fin.ext h)
          omega
        · rw [ite_eq_left h0, ite_eq_right h1]
          omega
      · rw [ite_eq_right h0]
        omega
    let j : Fin n := ⟨jNat, hj_ok.1⟩
    have hij : i ≠ j := fun h ↦ hj_ok.2.1 (congrArg Fin.val h)
    have hjk : j ≠ k := fun h ↦ hj_ok.2.2 (congrArg Fin.val h)
    have hst := steinberg_transvection_comm hij hjk hik c 1
    rw [mul_one] at hst
    rw [← hst]
    exact Subgroup.commutator_mem_commutator
      (transvection_mem_elementary i j hij c) (transvection_mem_elementary j k hjk 1)
  exact ⟨hperf, perfect_le_commutator hperf⟩

/-- Reindexing along `finSumFinEquiv` commutes with matrix multiplication. -/
theorem reindex_finSum_mul {m n : ℕ} {R : Type*} [CommRing R]
    (M N : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) :
    M.reindex finSumFinEquiv finSumFinEquiv * N.reindex finSumFinEquiv finSumFinEquiv =
      (M * N).reindex finSumFinEquiv finSumFinEquiv := by simp

private theorem reindex_mul_eq_one {m n : ℕ} {R : Type*} [CommRing R]
    {M N : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R} (h : M * N = Matrix.fromBlocks 1 0 0 1) :
    M.reindex finSumFinEquiv finSumFinEquiv * N.reindex finSumFinEquiv finSumFinEquiv = 1 := by
  rw [reindex_finSum_mul, h]
  simp [Matrix.fromBlocks_one]

/-- Block stabilization homomorphism $\mathrm{GL}_n(R) \hookrightarrow \mathrm{GL}_{n+m}(R)$
sending $A \mapsto \mathrm{diag}(A, I_m)$. -/
def glStabilizeAdd (n m : ℕ) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin (n + m)) R where
  toFun A :=
    { val := (Matrix.fromBlocks A.val 0 0 1).reindex finSumFinEquiv finSumFinEquiv
      inv := (Matrix.fromBlocks (↑A⁻¹ : Matrix (Fin n) (Fin n) R) 0 0 1).reindex
        finSumFinEquiv finSumFinEquiv
      val_inv := reindex_mul_eq_one (by simp [Matrix.fromBlocks_multiply])
      inv_val := reindex_mul_eq_one (by simp [Matrix.fromBlocks_multiply]) }
  map_one' := Units.ext (by simp [Matrix.fromBlocks_one])
  map_mul' A B := Units.ext (by
    change (Matrix.fromBlocks (A.val * B.val) 0 0 1).reindex finSumFinEquiv finSumFinEquiv =
      (Matrix.fromBlocks A.val 0 0 1).reindex finSumFinEquiv finSumFinEquiv *
        (Matrix.fromBlocks B.val 0 0 1).reindex finSumFinEquiv finSumFinEquiv
    rw [reindex_finSum_mul, Matrix.fromBlocks_multiply]
    simp)

@[simp]
theorem glStabilizeAdd_val {n m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin n) R) :
    (glStabilizeAdd n m R A).val =
      (Matrix.fromBlocks A.val 0 0 1).reindex finSumFinEquiv finSumFinEquiv := by rfl

private def upperBlockShear {n : ℕ} {R : Type*} [CommRing R] (X : Matrix (Fin n) (Fin n) R) :
    Matrix.GeneralLinearGroup (Fin (n + n)) R where
  val := (Matrix.fromBlocks 1 X 0 1).reindex finSumFinEquiv finSumFinEquiv
  inv := (Matrix.fromBlocks 1 (-X) 0 1).reindex finSumFinEquiv finSumFinEquiv
  val_inv := reindex_mul_eq_one (by simp [Matrix.fromBlocks_multiply])
  inv_val := reindex_mul_eq_one (by simp [Matrix.fromBlocks_multiply])

private def lowerBlockShear {n : ℕ} {R : Type*} [CommRing R] (X : Matrix (Fin n) (Fin n) R) :
    Matrix.GeneralLinearGroup (Fin (n + n)) R where
  val := (Matrix.fromBlocks 1 0 X 1).reindex finSumFinEquiv finSumFinEquiv
  inv := (Matrix.fromBlocks 1 0 (-X) 1).reindex finSumFinEquiv finSumFinEquiv
  val_inv := reindex_mul_eq_one (by simp [Matrix.fromBlocks_multiply])
  inv_val := reindex_mul_eq_one (by simp [Matrix.fromBlocks_multiply])

/-- Entry formula for a transvection matrix indexed via `finSumFinEquiv`. -/
theorem finSum_transvection_val {m n : ℕ} {R : Type*} [CommRing R]
    (u₀ v₀ a' b' : Fin m ⊕ Fin n) (huv : finSumFinEquiv u₀ ≠ finSumFinEquiv v₀) (c : R) :
    (Matrix.GeneralLinearGroup.transvection (finSumFinEquiv u₀) (finSumFinEquiv v₀) huv c).val
        (finSumFinEquiv a') (finSumFinEquiv b') =
      (if a' = b' then 1 else 0) + (if u₀ = a' ∧ v₀ = b' then c else 0) := by
  simp only [Matrix.GeneralLinearGroup.val_transvection, Matrix.transvection,
    Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply, Equiv.apply_eq_iff_eq]

private theorem matrix_eq_sum_single {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) :
    X = ∑ p : Fin n × Fin n, Matrix.single p.1 p.2 (X p.1 p.2) := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hp
    by_cases h1 : p.1 = i
    · have h2 : p.2 ≠ j := fun h ↦ hp (Prod.ext h1 h)
      simp [Matrix.single, h2]
    · simp [Matrix.single, h1]
  · exact fun habs ↦ absurd (Finset.mem_univ (i, j)) habs

private theorem additive_shear_mem_elementary {n : ℕ} {R : Type*} [CommRing R]
    (F : Matrix (Fin n) (Fin n) R → Matrix.GeneralLinearGroup (Fin (n + n)) R)
    (hzero : F 0 = 1) (hadd : ∀ Y Z, F (Y + Z) = F Y * F Z)
    (hsingle : ∀ i j c, F (Matrix.single i j c) ∈ elementarySubgroup (n + n) R)
    (X : Matrix (Fin n) (Fin n) R) : F X ∈ elementarySubgroup (n + n) R := by
  have hprod : ∀ s : Finset (Fin n × Fin n),
      F (∑ p ∈ s, Matrix.single p.1 p.2 (X p.1 p.2)) ∈ elementarySubgroup (n + n) R := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty =>
      rw [Finset.sum_empty, hzero]
      exact Subgroup.one_mem _
    | cons p s _ ih =>
      rw [Finset.sum_cons, hadd]
      exact Subgroup.mul_mem _ (hsingle p.1 p.2 (X p.1 p.2)) ih
  exact (matrix_eq_sum_single X).symm ▸ hprod Finset.univ

private theorem upperBlockShear_mem_elementary {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) : upperBlockShear X ∈ elementarySubgroup (n + n) R := by
  refine additive_shear_mem_elementary upperBlockShear
    (Units.ext (by simp [upperBlockShear, Matrix.fromBlocks_one]))
    (fun Y Z ↦ Units.ext (by
      change (Matrix.fromBlocks 1 (Y + Z) 0 1).reindex finSumFinEquiv finSumFinEquiv =
        (Matrix.fromBlocks 1 Y 0 1).reindex finSumFinEquiv finSumFinEquiv *
          (Matrix.fromBlocks 1 Z 0 1).reindex finSumFinEquiv finSumFinEquiv
      rw [reindex_finSum_mul, Matrix.fromBlocks_multiply]
      simp [add_comm])) (fun i j c ↦ ?_) X
  let u : Fin (n + n) := finSumFinEquiv (Sum.inl i)
  let v : Fin (n + n) := finSumFinEquiv (Sum.inr j)
  have huv : u ≠ v := fun h ↦ Sum.inl_ne_inr (finSumFinEquiv.injective h)
  have heq : upperBlockShear (Matrix.single i j c) =
      Matrix.GeneralLinearGroup.transvection u v huv c := Units.ext (Matrix.ext fun a b ↦ by
    obtain ⟨a', rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨b', rfl⟩ := finSumFinEquiv.surjective b
    dsimp only [u, v]
    rw [finSum_transvection_val]
    change (Matrix.fromBlocks 1 (Matrix.single i j c) 0 1).reindex finSumFinEquiv finSumFinEquiv
        (finSumFinEquiv a') (finSumFinEquiv b') = _
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
      finSumFinEquiv.symm_apply_apply]
    rcases a' with ai | ai
    · rcases b' with bj | bj
      · simp [Matrix.one_apply]
      · simp [Matrix.single]
    · rcases b' with bj | bj
      · simp
      · simp [Matrix.one_apply])
  exact heq.symm ▸ transvection_mem_elementary u v huv c

private theorem lowerBlockShear_mem_elementary {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) : lowerBlockShear X ∈ elementarySubgroup (n + n) R := by
  refine additive_shear_mem_elementary lowerBlockShear
    (Units.ext (by simp [lowerBlockShear, Matrix.fromBlocks_one]))
    (fun Y Z ↦ Units.ext (by
      change (Matrix.fromBlocks 1 0 (Y + Z) 1).reindex finSumFinEquiv finSumFinEquiv =
        (Matrix.fromBlocks 1 0 Y 1).reindex finSumFinEquiv finSumFinEquiv *
          (Matrix.fromBlocks 1 0 Z 1).reindex finSumFinEquiv finSumFinEquiv
      rw [reindex_finSum_mul, Matrix.fromBlocks_multiply]
      simp [add_comm])) (fun i j c ↦ ?_) X
  let u : Fin (n + n) := finSumFinEquiv (Sum.inr i)
  let v : Fin (n + n) := finSumFinEquiv (Sum.inl j)
  have huv : u ≠ v := fun h ↦ Sum.inl_ne_inr (finSumFinEquiv.injective h).symm
  have heq : lowerBlockShear (Matrix.single i j c) =
      Matrix.GeneralLinearGroup.transvection u v huv c := Units.ext (Matrix.ext fun a b ↦ by
    obtain ⟨a', rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨b', rfl⟩ := finSumFinEquiv.surjective b
    dsimp only [u, v]
    rw [finSum_transvection_val]
    change (Matrix.fromBlocks 1 0 (Matrix.single i j c) 1).reindex finSumFinEquiv finSumFinEquiv
        (finSumFinEquiv a') (finSumFinEquiv b') = _
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
      finSumFinEquiv.symm_apply_apply]
    rcases a' with ai | ai
    · rcases b' with bj | bj
      · simp [Matrix.one_apply]
      · simp
    · rcases b' with bj | bj
      · simp [Matrix.single]
      · simp [Matrix.one_apply])
  exact heq.symm ▸ transvection_mem_elementary u v huv c

/-- Corollary diagonal matrix $\mathrm{diag}(A, A^{-1}) \in \mathrm{GL}_{n+n}(R)$. -/
def whiteheadCoroDiag {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin n) R) : Matrix.GeneralLinearGroup (Fin (n + n)) R where
  val := (Matrix.fromBlocks A.val 0 0 (↑A⁻¹ : Matrix (Fin n) (Fin n) R)).reindex
    finSumFinEquiv finSumFinEquiv
  inv := (Matrix.fromBlocks (↑A⁻¹ : Matrix (Fin n) (Fin n) R) 0 0 A.val).reindex
    finSumFinEquiv finSumFinEquiv
  val_inv := reindex_mul_eq_one (by simp [Matrix.fromBlocks_multiply])
  inv_val := reindex_mul_eq_one (by simp [Matrix.fromBlocks_multiply])

@[simp]
theorem whiteheadCoroDiag_val {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin n) R) :
    (whiteheadCoroDiag A).val =
      (Matrix.fromBlocks A.val 0 0 (↑A⁻¹ : Matrix (Fin n) (Fin n) R)).reindex
        finSumFinEquiv finSumFinEquiv := by rfl

/-- **Whitehead's Diagonal Factorization Lemma**: for every $A \in \mathrm{GL}_n(R)$, the block
matrix $\mathrm{diag}(A, A^{-1})$ lies in the elementary subgroup $E_{n+n}(R)$. -/
theorem whiteheadCoroDiag_mem_elem {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin n) R) :
    whiteheadCoroDiag A ∈ elementarySubgroup (n + n) R := by
  let Ainv : Matrix (Fin n) (Fin n) R := ↑A⁻¹
  let wA := upperBlockShear A.val * lowerBlockShear (-Ainv) * upperBlockShear A.val
  let wNeg := upperBlockShear (-1 : Matrix (Fin n) (Fin n) R) *
    lowerBlockShear (1 : Matrix (Fin n) (Fin n) R) * upperBlockShear (-1 : Matrix (Fin n) (Fin n) R)
  have hwA_mem : wA ∈ elementarySubgroup (n + n) R := Subgroup.mul_mem _
    (Subgroup.mul_mem _ (upperBlockShear_mem_elementary _) (lowerBlockShear_mem_elementary _))
    (upperBlockShear_mem_elementary _)
  have hwNeg_mem : wNeg ∈ elementarySubgroup (n + n) R := Subgroup.mul_mem _
    (Subgroup.mul_mem _ (upperBlockShear_mem_elementary _) (lowerBlockShear_mem_elementary _))
    (upperBlockShear_mem_elementary _)
  have heq : whiteheadCoroDiag A = wA * wNeg := Units.ext (by
    dsimp only [whiteheadCoroDiag, wA, wNeg, upperBlockShear, lowerBlockShear, Ainv]
    simp only [Units.val_mul, reindex_finSum_mul, Matrix.fromBlocks_multiply]
    congr 1
    simp)
  exact heq.symm ▸ Subgroup.mul_mem _ hwA_mem hwNeg_mem

/-- **Finite-Rank Whitehead Commutator Lemma**: for every $A, B \in \mathrm{GL}_n(R)$, the
block-stabilized commutator $\mathrm{diag}([A, B], I_n)$ lies in $E_{n+n}(R)$. -/
theorem whitehead_comm_mem_elem {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix.GeneralLinearGroup (Fin n) R) :
    glStabilizeAdd n n R ⁅A, B⁆ ∈ elementarySubgroup (n + n) R := by
  have hfac : glStabilizeAdd n n R ⁅A, B⁆ =
      whiteheadCoroDiag A * whiteheadCoroDiag B * whiteheadCoroDiag (B * A)⁻¹ := Units.ext (by
    rw [glStabilizeAdd_val]
    simp only [Units.val_mul, whiteheadCoroDiag_val, reindex_finSum_mul, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have htop : (A * B * (B * A)⁻¹).val = ⁅A, B⁆.val := congrArg Units.val (by group)
    have hbot : (A⁻¹ * B⁻¹ * (B * A)⁻¹⁻¹).val = (1 : Matrix.GeneralLinearGroup (Fin n) R).val :=
      congrArg Units.val (by group)
    exact congrArg (fun M ↦ M.reindex finSumFinEquiv finSumFinEquiv)
      (congrArg₂ (fun X Y ↦ Matrix.fromBlocks X 0 0 Y) htop hbot).symm)
  exact hfac.symm ▸ Subgroup.mul_mem _ (Subgroup.mul_mem _ (whiteheadCoroDiag_mem_elem A)
    (whiteheadCoroDiag_mem_elem B)) (whiteheadCoroDiag_mem_elem (B * A)⁻¹)

/-! ### 4. Stable General Linear Group `GL_∞(R)`, Stable Whitehead Lemma, and `K₁(R)` -/

/-- Stably-identity infinite matrix $I_\infty + \Delta$ over $R$, represented by its finitely
supported perturbation $\Delta : \mathbb{N} \times \mathbb{N} \to_0 R$. -/
@[ext]
structure StableEndMatrix (R : Type*) [CommRing R] where
  /-- Finitely supported off-identity perturbation $\Delta = M - I_\infty$. -/
  pert : (ℕ × ℕ) →₀ R

/-- Support cutoff $N(M)$ beyond which $M$ agrees with the infinite identity matrix. -/
def stableCutoff {R : Type*} [CommRing R] (M : StableEndMatrix R) : ℕ :=
  M.pert.support.sup fun p ↦ max p.1 p.2 + 1

/-- Matrix entry $M_{i,j} = \delta_{i,j} + \Delta(i, j)$ of a `StableEndMatrix`. -/
def stableEntry {R : Type*} [CommRing R] (M : StableEndMatrix R) (i j : ℕ) : R :=
  (if i = j then 1 else 0) + M.pert (i, j)

theorem pert_eq_zero_of_cutoff_le {R : Type*} [CommRing R] (M : StableEndMatrix R) {i j : ℕ}
    (h : stableCutoff M ≤ i ∨ stableCutoff M ≤ j) : M.pert (i, j) = 0 := by
  by_contra hne
  have hle : max i j + 1 ≤ stableCutoff M :=
    Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2 + 1) (Finsupp.mem_support_iff.mpr hne)
  omega

/-- Top-left $N \times N$ matrix truncation of a `StableEndMatrix`. -/
def truncMatrix {R : Type*} [CommRing R] (N : ℕ) (M : StableEndMatrix R) :
    Matrix (Fin N) (Fin N) R := Matrix.of fun i j ↦ stableEntry M i j

theorem stableEndMatrix_eq_of_trunc {R : Type*} [CommRing R] {A B : StableEndMatrix R} {N : ℕ}
    (hA : stableCutoff A ≤ N) (hB : stableCutoff B ≤ N) (heq : truncMatrix N A = truncMatrix N B) :
    A = B := by
  refine StableEndMatrix.ext (Finsupp.ext fun ⟨i, j⟩ ↦ ?_)
  by_cases hij : i < N ∧ j < N
  · exact add_left_cancel (congrFun (congrFun heq ⟨i, hij.1⟩) ⟨j, hij.2⟩)
  · have hge : N ≤ i ∨ N ≤ j := by omega
    rw [pert_eq_zero_of_cutoff_le A (hge.imp (le_trans hA) (le_trans hA)),
      pert_eq_zero_of_cutoff_le B (hge.imp (le_trans hB) (le_trans hB))]

/-- Finitely supported perturbation $(A B) - I_\infty$ of the product of two `StableEndMatrix`
elements. -/
@[expose]
noncomputable def stableMulPert {R : Type*} [CommRing R] (A B : StableEndMatrix R) :
    (ℕ × ℕ) →₀ R :=
  let K := max (stableCutoff A) (stableCutoff B)
  Finsupp.onFinset (Finset.range K ×ˢ Finset.range K)
    (fun p ↦ if p.1 < K ∧ p.2 < K then
      A.pert p + B.pert p + ∑ k ∈ Finset.range K, A.pert (p.1, k) * B.pert (k, p.2) else 0)
    (fun p hp ↦ by
      by_cases hlt : p.1 < K ∧ p.2 < K
      · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt.1, Finset.mem_range.mpr hlt.2⟩
      · simp [hlt] at hp)

noncomputable instance instOneStableEndMatrix {R : Type*} [CommRing R] :
    One (StableEndMatrix R) := ⟨⟨0⟩⟩

@[simp]
private theorem one_pert {R : Type*} [CommRing R] : (1 : StableEndMatrix R).pert = 0 := rfl

noncomputable instance instMulStableEndMatrix {R : Type*} [CommRing R] :
    Mul (StableEndMatrix R) := ⟨fun A B ↦ ⟨stableMulPert A B⟩⟩

theorem stableCutoff_mul_le {R : Type*} [CommRing R] (A B : StableEndMatrix R) :
    stableCutoff (A * B) ≤ max (stableCutoff A) (stableCutoff B) := by
  let K := max (stableCutoff A) (stableCutoff B)
  refine Finset.sup_le fun p hp ↦ ?_
  have hne : stableMulPert A B p ≠ 0 := Finsupp.mem_support_iff.mp hp
  dsimp only [stableMulPert, Finsupp.onFinset_apply] at hne
  by_cases hlt : p.1 < K ∧ p.2 < K
  · omega
  · exact absurd (ite_eq_right_of_eq_false _ _ (eq_false hlt)) hne

theorem truncMatrix_one {R : Type*} [CommRing R] (N : ℕ) :
    truncMatrix N (1 : StableEndMatrix R) = 1 :=
  Matrix.ext fun _ _ ↦ by simp [truncMatrix, stableEntry, Matrix.one_apply, Fin.ext_iff]

theorem truncMatrix_mul {R : Type*} [CommRing R] {A B : StableEndMatrix R} {N : ℕ}
    (hA : stableCutoff A ≤ N) (hB : stableCutoff B ≤ N) :
    truncMatrix N (A * B) = truncMatrix N A * truncMatrix N B := by
  let K := max (stableCutoff A) (stableCutoff B)
  have hKN : K ≤ N := max_le hA hB
  ext i j
  dsimp only [truncMatrix, Matrix.of_apply, Matrix.mul_apply, stableEntry]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((if (i : ℕ) = k then 1 else 0) + A.pert (i, k)) *
    ((if k = (j : ℕ) then 1 else 0) + B.pert (k, j))) N]
  have hexp : ∀ k : ℕ,
      ((if (i : ℕ) = k then (1 : R) else 0) + A.pert (i, k)) *
        ((if k = (j : ℕ) then (1 : R) else 0) + B.pert (k, j)) =
      (if (i : ℕ) = k ∧ k = (j : ℕ) then 1 else 0) + (if (i : ℕ) = k then B.pert (k, j) else 0) +
        (if k = (j : ℕ) then A.pert (i, k) else 0) + A.pert (i, k) * B.pert (k, j) := fun k ↦ by
    by_cases hik : (i : ℕ) = k
    · subst hik
      by_cases hkj : (i : ℕ) = (j : ℕ)
      · simp only [hkj, and_self, ↓reduceIte]
        ring
      · simp only [hkj, and_false, ↓reduceIte]
        ring
    · by_cases hkj : k = (j : ℕ)
      · subst hkj
        simp only [hik, false_and, ↓reduceIte]
        ring
      · simp [hik, hkj]
  simp_rw [hexp, Finset.sum_add_distrib]
  have hs1 : (∑ k ∈ Finset.range N, if (i : ℕ) = k ∧ k = (j : ℕ) then (1 : R) else 0) =
      if (i : ℕ) = (j : ℕ) then 1 else 0 := by
    by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hij), Finset.sum_eq_single (i : ℕ)]
      · simp [hij]
      · exact fun k _ hk ↦ ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk h.1.symm)
      · exact fun habs ↦ absurd (Finset.mem_range.mpr i.isLt) habs
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hij)]
      exact Finset.sum_eq_zero fun k _ ↦
        ite_eq_right_of_eq_false _ _ (eq_false fun ⟨h1, h2⟩ ↦ hij (h1.trans h2))
  have hs2 : (∑ k ∈ Finset.range N, if (i : ℕ) = k then B.pert (k, j) else 0) = B.pert (i, j) :=
    Finset.sum_eq_single (i : ℕ) (fun k _ hk ↦ by simp [Ne.symm hk])
      (fun habs ↦ absurd (Finset.mem_range.mpr i.isLt) habs) |>.trans (by simp)
  have hs3 : (∑ k ∈ Finset.range N, if k = (j : ℕ) then A.pert (i, k) else 0) = A.pert (i, j) :=
    Finset.sum_eq_single (j : ℕ) (fun k _ hk ↦ by simp [hk])
      (fun habs ↦ absurd (Finset.mem_range.mpr j.isLt) habs) |>.trans (by simp)
  rw [hs1, hs2, hs3]
  change (if (i : ℕ) = (j : ℕ) then 1 else 0) + stableMulPert A B (i, j) = _
  dsimp only [stableMulPert, Finsupp.onFinset_apply]
  by_cases hijK : (i : ℕ) < K ∧ (j : ℕ) < K
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hijK)]
    have hsum_eq : (∑ k ∈ Finset.range K, A.pert (i, k) * B.pert (k, j)) =
        ∑ k ∈ Finset.range N, A.pert (i, k) * B.pert (k, j) :=
      Finset.sum_subset (Finset.range_mono hKN) fun k _ hkK ↦ by
        rw [pert_eq_zero_of_cutoff_le A (Or.inr
          (le_trans (le_max_left _ _) (not_lt.mp (Finset.mem_range.not.mp hkK)))), zero_mul]
    rw [hsum_eq]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hijK), add_zero]
    have hge : K ≤ (i : ℕ) ∨ K ≤ (j : ℕ) := by omega
    have hA0 := pert_eq_zero_of_cutoff_le A
      (hge.imp (le_trans (le_max_left _ _)) (le_trans (le_max_left _ _)))
    have hB0 := pert_eq_zero_of_cutoff_le B
      (hge.imp (le_trans (le_max_right _ _)) (le_trans (le_max_right _ _)))
    have hsum0 : ∑ k ∈ Finset.range N, A.pert (i, k) * B.pert (k, j) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hge.elim
        (fun hiK ↦ by
          rw [pert_eq_zero_of_cutoff_le A (Or.inl (le_trans (le_max_left _ _) hiK)), zero_mul])
        (fun hjK ↦ by
          rw [pert_eq_zero_of_cutoff_le B (Or.inr (le_trans (le_max_right _ _) hjK)), mul_zero])
    rw [hA0, hB0, hsum0]
    ring

noncomputable instance instMonoidStableEndMatrix {R : Type*} [CommRing R] :
    Monoid (StableEndMatrix R) where
  mul := (· * ·)
  one := 1
  one_mul A := by
    have h1 : stableCutoff (1 : StableEndMatrix R) = 0 := by simp [stableCutoff]
    refine stableEndMatrix_eq_of_trunc (N := stableCutoff A)
      ((stableCutoff_mul_le 1 A).trans (max_le (by omega) le_rfl)) le_rfl ?_
    rw [truncMatrix_mul (by omega) le_rfl, truncMatrix_one, Matrix.one_mul]
  mul_one A := by
    have h1 : stableCutoff (1 : StableEndMatrix R) = 0 := by simp [stableCutoff]
    refine stableEndMatrix_eq_of_trunc (N := stableCutoff A)
      ((stableCutoff_mul_le A 1).trans (max_le le_rfl (by omega))) le_rfl ?_
    rw [truncMatrix_mul le_rfl (by omega), truncMatrix_one, Matrix.mul_one]
  mul_assoc A B C := by
    let N := max (max (stableCutoff A) (stableCutoff B)) (stableCutoff C)
    have hA : stableCutoff A ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    have hB : stableCutoff B ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
    have hC : stableCutoff C ≤ N := le_max_right _ _
    have hAB : stableCutoff (A * B) ≤ N := (stableCutoff_mul_le A B).trans (max_le hA hB)
    have hBC : stableCutoff (B * C) ≤ N := (stableCutoff_mul_le B C).trans (max_le hB hC)
    refine stableEndMatrix_eq_of_trunc (N := N)
      ((stableCutoff_mul_le (A * B) C).trans (max_le hAB hC))
      ((stableCutoff_mul_le A (B * C)).trans (max_le hA hBC)) ?_
    rw [truncMatrix_mul hAB hC, truncMatrix_mul hA hB, truncMatrix_mul hA hBC,
      truncMatrix_mul hB hC, Matrix.mul_assoc]

/-- The stable general linear group $\mathrm{GL}_\infty(R) = \bigcup_{n \ge 1} \mathrm{GL}_n(R)$,
realized as the group of invertible stably-identity matrices. -/
@[expose]
def StableGL (R : Type*) [CommRing R] : Type _ := (StableEndMatrix R)ˣ

noncomputable instance instGroupStableGL (R : Type*) [CommRing R] : Group (StableGL R) :=
  inferInstanceAs (Group (StableEndMatrix R)ˣ)

private noncomputable def embedEndMatrixRaw {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) : StableEndMatrix R :=
  ⟨Finsupp.onFinset (Finset.range n ×ˢ Finset.range n)
    (fun p ↦ if h : p.1 < n ∧ p.2 < n then
      X ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ - (if p.1 = p.2 then 1 else 0) else 0)
    (fun p hp ↦ by
      by_cases h : p.1 < n ∧ p.2 < n
      · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.1, Finset.mem_range.mpr h.2⟩
      · simp [h] at hp)⟩

private theorem cutoff_embedRaw_le {n : ℕ} {R : Type*} [CommRing R] (X : Matrix (Fin n) (Fin n) R) :
    stableCutoff (embedEndMatrixRaw X) ≤ n := by
  refine Finset.sup_le fun p hp ↦ ?_
  have hne := Finsupp.mem_support_iff.mp hp
  dsimp only [embedEndMatrixRaw, Finsupp.onFinset_apply] at hne
  by_cases h : p.1 < n ∧ p.2 < n
  · omega
  · simp [h] at hne

private theorem stableEntry_embedRaw {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) (a b : ℕ) :
    stableEntry (embedEndMatrixRaw X) a b =
      if h : a < n ∧ b < n then X ⟨a, h.1⟩ ⟨b, h.2⟩ else if a = b then 1 else 0 := by
  dsimp only [stableEntry, embedEndMatrixRaw, Finsupp.onFinset_apply]
  by_cases h : a < n ∧ b < n
  · rw [dite_eq_left h, dite_eq_left h]
    ring
  · rw [dite_eq_right h, dite_eq_right h, add_zero]

private theorem trunc_embedRaw {n : ℕ} {R : Type*} [CommRing R] (X : Matrix (Fin n) (Fin n) R) :
    truncMatrix n (embedEndMatrixRaw X) = X :=
  Matrix.ext fun _ _ ↦ by simp [truncMatrix, stableEntry_embedRaw]

/-- Monoid embedding $\mathrm{Mat}_n(R) \to* \mathrm{StableEndMatrix}(R)$ placing an $n \times n$
matrix in the top-left corner and $I_\infty$ in the complementary block. -/
noncomputable def embedEndMatrix (n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin n) (Fin n) R →* StableEndMatrix R where
  toFun := embedEndMatrixRaw
  map_one' := by
    have h0 : stableCutoff (1 : StableEndMatrix R) ≤ n := by simp [stableCutoff]
    refine stableEndMatrix_eq_of_trunc (N := n) (cutoff_embedRaw_le 1) h0 ?_
    rw [trunc_embedRaw, truncMatrix_one]
  map_mul' X Y := by
    refine stableEndMatrix_eq_of_trunc (N := n) (cutoff_embedRaw_le (X * Y))
      ((stableCutoff_mul_le _ _).trans (max_le (cutoff_embedRaw_le X) (cutoff_embedRaw_le Y))) ?_
    rw [truncMatrix_mul (cutoff_embedRaw_le X) (cutoff_embedRaw_le Y),
      trunc_embedRaw, trunc_embedRaw, trunc_embedRaw]

theorem cutoff_embedEndMatrix_le {n : ℕ} {R : Type*} [CommRing R] (X : Matrix (Fin n) (Fin n) R) :
    stableCutoff (embedEndMatrix n R X) ≤ n := cutoff_embedRaw_le X

@[simp]
theorem truncMatrix_embedEndMatrix {n : ℕ} {R : Type*} [CommRing R] (X : Matrix (Fin n) (Fin n) R) :
    truncMatrix n (embedEndMatrix n R X) = X := trunc_embedRaw X

/-- Canonical injective stabilization $\mathrm{GL}_n(R) \hookrightarrow \mathrm{GL}_\infty(R)$. -/
noncomputable def stableEmbedGL (n : ℕ) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin n) R →* StableGL R := Units.map (embedEndMatrix n R)

theorem stableEmbedGL_injective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (stableEmbedGL n R) := fun A B h ↦ by
  apply Units.ext
  have hval : embedEndMatrix n R A.val = embedEndMatrix n R B.val := congrArg Units.val h
  simpa only [truncMatrix_embedEndMatrix] using congrArg (truncMatrix n) hval

/-- Stabilization compatibility: $\iota_{n+m}(\mathrm{diag}(A, I_m)) = \iota_n(A)$ in
$\mathrm{GL}_\infty(R)$. -/
theorem stableEmbedGL_stabilizeAdd {n m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin n) R) :
    stableEmbedGL (n + m) R (glStabilizeAdd n m R A) = stableEmbedGL n R A := by
  apply Units.ext
  change embedEndMatrix (n + m) R ((glStabilizeAdd n m R A).val) = embedEndMatrix n R A.val
  refine stableEndMatrix_eq_of_trunc (N := n + m) (cutoff_embedEndMatrix_le _)
    ((cutoff_embedEndMatrix_le _).trans (Nat.le_add_right n m)) ?_
  rw [truncMatrix_embedEndMatrix, glStabilizeAdd_val]
  ext i j
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  change ((Matrix.fromBlocks A.val 0 0 1).reindex finSumFinEquiv finSumFinEquiv)
      (finSumFinEquiv i') (finSumFinEquiv j') =
    stableEntry (embedEndMatrixRaw A.val) (finSumFinEquiv i') (finSumFinEquiv j')
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
    finSumFinEquiv.symm_apply_apply]
  rcases i' with ii | ii
  · rcases j' with jj | jj
    · have hi : (finSumFinEquiv (Sum.inl ii : Fin n ⊕ Fin m) : ℕ) = ii := by simp
      have hj : (finSumFinEquiv (Sum.inl jj : Fin n ⊕ Fin m) : ℕ) = jj := by simp
      rw [hi, hj, stableEntry_embedRaw]
      simp [ii.isLt, jj.isLt]
    · have hi : (finSumFinEquiv (Sum.inl ii : Fin n ⊕ Fin m) : ℕ) = ii := by simp
      have hj : (finSumFinEquiv (Sum.inr jj : Fin n ⊕ Fin m) : ℕ) = n + jj := by simp
      rw [hi, hj, stableEntry_embedRaw]
      simp [show (ii : ℕ) ≠ n + (jj : ℕ) by omega]
  · rcases j' with jj | jj
    · have hi : (finSumFinEquiv (Sum.inr ii : Fin n ⊕ Fin m) : ℕ) = n + ii := by simp
      have hj : (finSumFinEquiv (Sum.inl jj : Fin n ⊕ Fin m) : ℕ) = jj := by simp
      rw [hi, hj, stableEntry_embedRaw]
      simp [show n + (ii : ℕ) ≠ (jj : ℕ) by omega]
    · have hi : (finSumFinEquiv (Sum.inr ii : Fin n ⊕ Fin m) : ℕ) = n + ii := by simp
      have hj : (finSumFinEquiv (Sum.inr jj : Fin n ⊕ Fin m) : ℕ) = n + jj := by simp
      have hnot : ¬ (n + (ii : ℕ) < n ∧ n + (jj : ℕ) < n) := by omega
      rw [hi, hj, stableEntry_embedRaw]
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, hnot, ↓reduceDIte, Fin.ext_iff,
        add_right_inj]

private noncomputable def liftFinGL {R : Type*} [CommRing R] (g : StableGL R) (N : ℕ)
    (hval : stableCutoff g.val ≤ N) (hinv : stableCutoff g.inv ≤ N) :
    Matrix.GeneralLinearGroup (Fin N) R where
  val := truncMatrix N g.val
  inv := truncMatrix N g.inv
  val_inv := by rw [← truncMatrix_mul hval hinv, g.val_inv, truncMatrix_one]
  inv_val := by rw [← truncMatrix_mul hinv hval, g.inv_val, truncMatrix_one]

private theorem stableEmbedGL_liftFinGL {R : Type*} [CommRing R] (g : StableGL R) (N : ℕ)
    (hval : stableCutoff g.val ≤ N) (hinv : stableCutoff g.inv ≤ N) :
    stableEmbedGL N R (liftFinGL g N hval hinv) = g :=
  Units.ext (stableEndMatrix_eq_of_trunc (cutoff_embedEndMatrix_le _) hval
    (truncMatrix_embedEndMatrix _))

/-- Exhaustion of $\mathrm{GL}_\infty(R)$: every $g \in \mathrm{StableGL}(R)$ comes from a finite
stage $\mathrm{GL}_n(R)$. -/
theorem exists_fin_gl_of_stableGL {R : Type*} [CommRing R] (g : StableGL R) :
    ∃ (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) R), stableEmbedGL n R A = g :=
  ⟨max (stableCutoff g.val) (stableCutoff g.inv),
    liftFinGL g _ (le_max_left _ _) (le_max_right _ _),
    stableEmbedGL_liftFinGL g _ (le_max_left _ _) (le_max_right _ _)⟩

/-- Stable elementary subgroup $E(R) \le \mathrm{GL}_\infty(R)$ generated by all finite-rank
elementary subgroups $E_n(R)$. -/
noncomputable def stableElementarySubgroup (R : Type*) [CommRing R] : Subgroup (StableGL R) :=
  ⨆ n : ℕ, (elementarySubgroup n R).map (stableEmbedGL n R)

theorem mem_stableElementary_of_fin {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix.GeneralLinearGroup (Fin n) R} (hA : A ∈ elementarySubgroup n R) :
    stableEmbedGL n R A ∈ stableElementarySubgroup R := Subgroup.mem_iSup_of_mem n ⟨A, hA, rfl⟩

/-- **Stable Whitehead Lemma**: in $\mathrm{GL}_\infty(R)$, the stable elementary subgroup $E(R)$
coincides with the commutator subgroup $[\mathrm{GL}_\infty(R), \mathrm{GL}_\infty(R)]$ and is
perfect ($[E(R), E(R)] = E(R)$) (Quillen 1970; Loday 1976, §1.1; Milnor 1971, Lemma 3.1). -/
theorem stableElem_eq_commutator (R : Type*) [CommRing R] :
    stableElementarySubgroup R = commutator (StableGL R) ∧
      IsPerfectSubgroup (stableElementarySubgroup R) := by
  have hperf : IsPerfectSubgroup (stableElementarySubgroup R) := by
    rw [isPerfectSubgroup_iff_le, stableElementarySubgroup, iSup_le_iff]
    intro n
    rw [Subgroup.map_le_iff_le_comap, elementarySubgroup_le_iff]
    intro i j hij c
    let m := 3
    have hnm : 3 ≤ n + m := by omega
    let i' : Fin (n + m) := finSumFinEquiv (Sum.inl i)
    let j' : Fin (n + m) := finSumFinEquiv (Sum.inl j)
    have hij' : i' ≠ j' := fun h ↦ hij (Sum.inl_injective (finSumFinEquiv.injective h))
    have hemb : stableEmbedGL n R (Matrix.GeneralLinearGroup.transvection i j hij c) =
        stableEmbedGL (n + m) R (Matrix.GeneralLinearGroup.transvection i' j' hij' c) := by
      rw [← stableEmbedGL_stabilizeAdd (m := m)]
      refine congrArg _ (Units.ext (Matrix.ext fun a b ↦ ?_))
      obtain ⟨a', rfl⟩ := finSumFinEquiv.surjective a
      obtain ⟨b', rfl⟩ := finSumFinEquiv.surjective b
      dsimp only [i', j']
      rw [glStabilizeAdd_val, finSum_transvection_val, Matrix.reindex_apply,
        Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
      rcases a' with ai | ai
      · rcases b' with bj | bj
        · simp [Matrix.transvection, Matrix.one_apply, Matrix.single]
        · simp
      · rcases b' with bj | bj
        · simp
        · simp [Matrix.one_apply]
    change stableEmbedGL n R (Matrix.GeneralLinearGroup.transvection i j hij c) ∈
      ⁅stableElementarySubgroup R, stableElementarySubgroup R⁆
    rw [hemb]
    have hmem_e : Matrix.GeneralLinearGroup.transvection i' j' hij' c ∈
        ⁅elementarySubgroup (n + m) R, elementarySubgroup (n + m) R⁆ := by
      rw [(elementarySubgroup_isPerfect hnm R).1]
      exact transvection_mem_elementary i' j' hij' c
    let F : ℕ → Subgroup (StableGL R) := fun k ↦ (elementarySubgroup k R).map (stableEmbedGL k R)
    have hmap_le : (⁅elementarySubgroup (n + m) R, elementarySubgroup (n + m) R⁆).map
        (stableEmbedGL (n + m) R) ≤ ⁅stableElementarySubgroup R, stableElementarySubgroup R⁆ := by
      rw [Subgroup.map_commutator]
      exact Subgroup.commutator_mono (le_iSup F (n + m)) (le_iSup F (n + m))
    exact hmap_le ⟨_, hmem_e, rfl⟩
  have hcomm_le : commutator (StableGL R) ≤ stableElementarySubgroup R := by
    rw [_root_.commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨g, h, rfl⟩
    let N := max (max (stableCutoff g.val) (stableCutoff g.inv))
      (max (stableCutoff h.val) (stableCutoff h.inv))
    let A := liftFinGL g N (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _))
    let B := liftFinGL h N (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _))
    have hA : stableEmbedGL N R A = g := stableEmbedGL_liftFinGL g N _ _
    have hB : stableEmbedGL N R B = h := stableEmbedGL_liftFinGL h N _ _
    rw [← hA, ← hB, ← map_commutatorElement, ← stableEmbedGL_stabilizeAdd (m := N)]
    exact mem_stableElementary_of_fin (whitehead_comm_mem_elem A B)
  exact ⟨le_antisymm (perfect_le_commutator hperf) hcomm_le, hperf⟩

instance instNormalStableElementary (R : Type*) [CommRing R] :
    (stableElementarySubgroup R).Normal := (stableElem_eq_commutator R).1.symm ▸ inferInstance

/-- Algebraic $K_1$-group $K_1(R) := \pi_1(B\mathrm{GL}_\infty(R)^+) =
\mathrm{GL}_\infty(R) / E(R)$. -/
@[expose]
def AlgebraicK1 (R : Type*) [CommRing R] : Type _ :=
  PlusFundamentalGroup (StableGL R) (stableElementarySubgroup R)

noncomputable instance instCommGroupAlgebraicK1 (R : Type*) [CommRing R] :
    CommGroup (AlgebraicK1 R) :=
  { instGroupPlusFundamentalGroup (StableGL R) (stableElementarySubgroup R) with
    mul_comm := fun a b ↦ @mul_comm' _ _
      ((comm_plusPi1_iff_eq_comm (stableElementarySubgroup R)
        (stableElem_eq_commutator R).2).mpr (stableElem_eq_commutator R).1) a b }

/-- Canonical projection $\mathrm{GL}_\infty(R) \twoheadrightarrow K_1(R)$. -/
noncomputable def algebraicK1Mk (R : Type*) [CommRing R] : StableGL R →* AlgebraicK1 R :=
  plusPi1Mk (stableElementarySubgroup R)

theorem k1Mk_eq_one_of_mem_elem {R : Type*} [CommRing R] {g : StableGL R}
    (hg : g ∈ stableElementarySubgroup R) : algebraicK1Mk R g = 1 :=
  (QuotientGroup.eq_one_iff g).mpr hg

/-- **Identification $K_1(R) \simeq* \mathrm{GL}_\infty(R)^{\mathrm{ab}}$**:
Quillen's fundamental group $\pi_1(B\mathrm{GL}_\infty(R)^+) = K_1(R)$ is canonically isomorphic to
the abelianization of $\mathrm{GL}_\infty(R)$. -/
noncomputable def k1AbelianizationEquiv (R : Type*) [CommRing R] :
    AlgebraicK1 R ≃* Group.Abelianization (StableGL R) :=
  let toAb : AlgebraicK1 R →* Group.Abelianization (StableGL R) :=
    plusPi1Lift (stableElementarySubgroup R) Group.Abelianization.of
      (perfect_le_ker_of_comm (stableElem_eq_commutator R).2 Group.Abelianization.of)
  let fromAb : Group.Abelianization (StableGL R) →* AlgebraicK1 R :=
    Group.Abelianization.lift (algebraicK1Mk R)
  MonoidHom.toMulEquiv toAb fromAb
    (by
      ext q
      exact QuotientGroup.induction_on q fun _ ↦ rfl)
    (by
      ext
      rfl)

private theorem det_truncMatrix_succ {R : Type*} [CommRing R] (M : StableEndMatrix R) {N : ℕ}
    (hN : stableCutoff M ≤ N) : (truncMatrix (N + 1) M).det = (truncMatrix N M).det := by
  have hre : truncMatrix (N + 1) M =
      (Matrix.fromBlocks (truncMatrix N M) 0 0 (1 : Matrix (Fin 1) (Fin 1) R)).reindex
        finSumFinEquiv finSumFinEquiv := by
    ext i j
    obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
      finSumFinEquiv.symm_apply_apply]
    change stableEntry M (finSumFinEquiv i') (finSumFinEquiv j') =
      (Matrix.fromBlocks (truncMatrix N M) 0 0 (1 : Matrix (Fin 1) (Fin 1) R)) i' j'
    rcases i' with ii | ii
    · rcases j' with jj | jj
      · have hi : (finSumFinEquiv (Sum.inl ii : Fin N ⊕ Fin 1) : ℕ) = ii := by simp
        have hj : (finSumFinEquiv (Sum.inl jj : Fin N ⊕ Fin 1) : ℕ) = jj := by simp
        rw [hi, hj]
        rfl
      · have hi : (finSumFinEquiv (Sum.inl ii : Fin N ⊕ Fin 1) : ℕ) = ii := by simp
        have hj : (finSumFinEquiv (Sum.inr jj : Fin N ⊕ Fin 1) : ℕ) = N + jj := by simp
        rw [hi, hj, Fin.eq_zero jj]
        dsimp only [stableEntry, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        rw [pert_eq_zero_of_cutoff_le M (Or.inr (by omega))]
        simp [ii.isLt.ne]
    · rcases j' with jj | jj
      · have hi : (finSumFinEquiv (Sum.inr ii : Fin N ⊕ Fin 1) : ℕ) = N + ii := by simp
        have hj : (finSumFinEquiv (Sum.inl jj : Fin N ⊕ Fin 1) : ℕ) = jj := by simp
        rw [hi, hj, Fin.eq_zero ii]
        dsimp only [stableEntry, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        rw [pert_eq_zero_of_cutoff_le M (Or.inl (by omega))]
        simp [jj.isLt.ne']
      · have hi : (finSumFinEquiv (Sum.inr ii : Fin N ⊕ Fin 1) : ℕ) = N + ii := by simp
        have hj : (finSumFinEquiv (Sum.inr jj : Fin N ⊕ Fin 1) : ℕ) = N + jj := by simp
        rw [hi, hj, Fin.eq_zero ii, Fin.eq_zero jj]
        dsimp only [stableEntry, Matrix.fromBlocks_apply₂₂]
        rw [pert_eq_zero_of_cutoff_le M (Or.inl (by omega))]
        simp
  rw [hre, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private theorem det_truncMatrix_of_le {R : Type*} [CommRing R] (M : StableEndMatrix R) {N : ℕ}
    (hN : stableCutoff M ≤ N) :
    (truncMatrix N M).det = (truncMatrix (stableCutoff M) M).det := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction d with
  | zero => rfl
  | succ _ ih =>
    rw [Nat.add_succ, det_truncMatrix_succ M (Nat.le_add_right _ _), ih (Nat.le_add_right _ _)]

/-- Stable determinant monoid homomorphism $\det : \mathrm{StableEndMatrix}(R) \to* R$. -/
noncomputable def stableMatDet (R : Type*) [CommRing R] : StableEndMatrix R →* R where
  toFun M := (truncMatrix (stableCutoff M) M).det
  map_one' := by
    have h0 : stableCutoff (1 : StableEndMatrix R) = 0 := by simp [stableCutoff]
    change (truncMatrix (stableCutoff (1 : StableEndMatrix R)) (1 : StableEndMatrix R)).det = 1
    rw [h0, truncMatrix_one, Matrix.det_one]
  map_mul' A B := by
    let N := max (stableCutoff A) (stableCutoff B)
    have hA : stableCutoff A ≤ N := le_max_left _ _
    have hB : stableCutoff B ≤ N := le_max_right _ _
    rw [← det_truncMatrix_of_le (A * B) (stableCutoff_mul_le A B),
      ← det_truncMatrix_of_le A hA, ← det_truncMatrix_of_le B hB,
      truncMatrix_mul hA hB, Matrix.det_mul]

/-- Stable determinant homomorphism $\det : \mathrm{GL}_\infty(R) \to* R^\times$. -/
noncomputable def stableDet (R : Type*) [CommRing R] : StableGL R →* Rˣ :=
  Units.map (stableMatDet R)

@[simp]
theorem stableDet_embedGL {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin n) R) :
    (stableDet R (stableEmbedGL n R A) : R) = A.val.det := by
  change stableMatDet R (embedEndMatrix n R A.val) = A.val.det
  dsimp only [stableMatDet, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← det_truncMatrix_of_le _ (cutoff_embedEndMatrix_le A.val), truncMatrix_embedEndMatrix]

/-- Determinant homomorphism $\det_{K_1} : K_1(R) \to* R^\times$ induced by `stableDet`. -/
noncomputable def detK1 (R : Type*) [CommRing R] : AlgebraicK1 R →* Rˣ :=
  plusPi1Lift (stableElementarySubgroup R) (stableDet R)
    (perfect_le_ker_of_comm (stableElem_eq_commutator R).2 (stableDet R))

private theorem fin1_mat_mul {R : Type*} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Fin 1 ↦ a) * (Matrix.of fun _ _ : Fin 1 ↦ b) =
      Matrix.of fun _ _ : Fin 1 ↦ a * b :=
  Matrix.ext fun i j ↦ by
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [Matrix.mul_apply]

/-- Rank-$1$ unit inclusion $R^\times \hookrightarrow K_1(R)$ splitting $\det_{K_1}$. -/
noncomputable def unitsToK1 (R : Type*) [CommRing R] : Rˣ →* AlgebraicK1 R :=
  (algebraicK1Mk R).comp
    ((stableEmbedGL 1 R).comp
      { toFun := fun u ↦
          { val := Matrix.of fun _ _ ↦ (u : R)
            inv := Matrix.of fun _ _ ↦ (↑u⁻¹ : R)
            val_inv := (fin1_mat_mul (u : R) (↑u⁻¹ : R)).trans
              (Matrix.ext fun i j ↦ by
                rw [Fin.eq_zero i, Fin.eq_zero j]
                simp)
            inv_val := (fin1_mat_mul (↑u⁻¹ : R) (u : R)).trans
              (Matrix.ext fun i j ↦ by
                rw [Fin.eq_zero i, Fin.eq_zero j]
                simp) }
        map_one' := Units.ext (Matrix.ext fun i j ↦ by
          rw [Fin.eq_zero i, Fin.eq_zero j]
          rfl)
        map_mul' := fun u v ↦ Units.ext (fin1_mat_mul (u : R) (v : R)).symm })

/-- Splitting identity $\det_{K_1}(\iota_1(u)) = u$ for all $u \in R^\times$. -/
@[simp]
theorem detK1_unitsToK1 {R : Type*} [CommRing R] (u : Rˣ) :
    detK1 R (unitsToK1 R u) = u := by
  apply Units.ext
  change (stableDet R (stableEmbedGL 1 R _) : R) = (u : R)
  rw [stableDet_embedGL, Matrix.det_unique]
  rfl

/-- Concrete ground evaluations for Steinberg commutators in $\mathrm{GL}_3(\mathbb{Z})$,
perfectness of $E_3(\mathbb{Z})$, and nontriviality of $-1 \in K_1(\mathbb{Z})$. -/
theorem whitehead_and_k1_ground :
    ⁅Matrix.GeneralLinearGroup.transvection (0 : Fin 3) 1 (by omega) (3 : ℤ),
      Matrix.GeneralLinearGroup.transvection (1 : Fin 3) 2 (by omega) (5 : ℤ)⁆ =
      Matrix.GeneralLinearGroup.transvection (0 : Fin 3) 2 (by omega) (15 : ℤ) ∧
    IsPerfectSubgroup (elementarySubgroup 3 ℤ) ∧
    detK1 ℤ (unitsToK1 ℤ (-1 : ℤˣ)) = (-1 : ℤˣ) ∧
    unitsToK1 ℤ (-1 : ℤˣ) ≠ 1 := by
  have hst := steinberg_transvection_comm (n := 3) (R := ℤ)
    (i := 0) (j := 1) (k := 2) (by omega) (by omega) (by omega) 3 5
  norm_num at hst
  refine ⟨hst, (elementarySubgroup_isPerfect (by omega) ℤ).1, detK1_unitsToK1 (-1 : ℤˣ), ?_⟩
  intro h1
  have hd := congrArg (detK1 ℤ) h1
  rw [detK1_unitsToK1, map_one] at hd
  have hv := congrArg Units.val hd
  norm_num at hv

end PaperLib.NumberTheory.Iwasawa.QuillenPlusHurewicz.PlusAcyclicHomology
