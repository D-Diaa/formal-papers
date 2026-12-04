module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RepresentationTheory.Pi.Basic
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic

import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.SymmetricAlgebra.OrbitSeparation

/-!
# Zero-Separating Homogeneous Invariants and the Degree of Reductivity

For a representation `ρ : Representation R G V` over a commutative semiring `R`, the contragredient
action `ρ.dual` extends to `SymmetricAlgebra R (Module.Dual R V)`. A homogeneous invariant `f` of
positive degree `d` *separates `v` from zero* when
`SymmetricAlgebra.lift (Module.Dual.eval R V v) f ≠ 0`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Representation.dualInvariantsVanishing`: vanishing locus `𝒱((V*)^G)` of all
  `G`-invariant linear forms on `V`.
- `PaperLib.Representation.dualInvariantsVanishingSubrep`: `𝒱((V*)^G)` as a subrepresentation.
- `PaperLib.Representation.HasHomogeneousInvariantSeparating`: predicate asserting that a vector
  is separated from zero by a homogeneous `G`-invariant of degree `d`.
- `PaperLib.Representation.sepDeg`: pointwise zero-separation degree `ε(G, v)`.
- `PaperLib.Representation.gammaDeg`: uniform zero-separating degree `γ(G, V)`.
- `PaperLib.Representation.IsZeroSeparated`: uniform zero-separation of a representation.
- `PaperLib.Representation.reductivityDeg`: degree of reductivity `δ(G, V)`.
- `PaperLib.Representation.orbitNormSym`: orbit norm `∏_{g ∈ G} g • ι(φ)` in `Sym(V*)`.
- `PaperLib.Representation.repPolyAction`: induced `G`-action on `MvPolynomial ι R` in a basis.

## Main results

- `PaperLib.Representation.reductivityDeg_le_card`: sharp orbit-norm bound `δ(G, V) ≤ |G|` for any
  finite group over a field.
- `PaperLib.Representation.reductivityDeg_eq_zero_iff`: `δ(G, V) = 0 ↔ V^G = ⊥`.
- `PaperLib.Representation.sepDeg_eq_one_iff`,
  `PaperLib.Representation.reductivityDeg_eq_one_iff`: degree-`1` separation and reductivity
  criteria via `𝒱((V*)^G)`.
- `PaperLib.Representation.gammaDeg_prod`, `PaperLib.Representation.reductivityDeg_prod`,
  `PaperLib.Representation.gammaDeg_pi`, `PaperLib.Representation.reductivityDeg_pi`: binary and
  finite indexed direct-sum formulas for `γ` and `δ`.
- `PaperLib.Representation.hasHomogeneousInvariantSeparating_iff_mvPolynomial`: coordinate bridge
  between basis-free zero-separation in `Sym(V*)` and homogeneous invariants in `MvPolynomial ι R`.

## References

- H. Derksen and G. Kemper, *Computational Invariant Theory*, Springer, 2002.
  `doi:10.1007/978-3-662-04958-7`
- G. Kemper, *Separating invariants*, J. Symbolic Comput. 44 (2009), 1212–1223.
  `doi:10.1016/j.jsc.2008.02.012`
- E. Dufresne, *Separating invariants and finite reflection groups*, Adv. Math. 221 (2009),
  1979–1989. `doi:10.1016/j.aim.2009.03.013`
- H. E. A. E. Campbell and D. L. Wehlau, *Modular Invariant Theory*, Springer, 2011.
  `doi:10.1007/978-3-642-17404-9`
-/

public section

namespace PaperLib.Representation

open TauCeti.SymmetricAlgebra
open _root_.Representation

/-! ### 1. Linear invariant vanishing locus -/

section DualInvariantsVanishing

variable {R G V : Type*} [CommRing R] [Group G] [AddCommMonoid V] [Module R V]
  (ρ : Representation R G V)

/-- The vanishing locus `𝒱((V*)^G)` of all `G`-invariant linear forms on `V`. -/
noncomputable def dualInvariantsVanishing : Submodule R V := ρ.dual.invariants.dualCoannihilator

theorem dualInvariantsVanishing_def :
    dualInvariantsVanishing ρ = ρ.dual.invariants.dualCoannihilator := by
  rw [dualInvariantsVanishing]

@[grind =] theorem mem_dualInvariantsVanishing_iff {v : V} :
    v ∈ dualInvariantsVanishing ρ ↔ ∀ φ ∈ ρ.dual.invariants, φ v = 0 :=
  Submodule.mem_dualCoannihilator v

/-- The vanishing locus `𝒱((V*)^G)` is stable under the group action. -/
theorem apply_mem_dualInvariantsVanishing (g : G) {v : V} (hv : v ∈ dualInvariantsVanishing ρ) :
    ρ g v ∈ dualInvariantsVanishing ρ :=
  (mem_dualInvariantsVanishing_iff ρ).2 fun φ hφ ↦ by
    rw [TauCeti.Representation.apply_of_mem_invariants_dual hφ g v]
    exact (mem_dualInvariantsVanishing_iff ρ).1 hv φ hφ

@[grind =] theorem apply_mem_dualInvariantsVanishing_iff (g : G) {v : V} :
    ρ g v ∈ dualInvariantsVanishing ρ ↔ v ∈ dualInvariantsVanishing ρ :=
  ⟨fun h ↦ by simpa using apply_mem_dualInvariantsVanishing ρ g⁻¹ h,
    apply_mem_dualInvariantsVanishing ρ g⟩

/-- The vanishing locus `𝒱((V*)^G)` as a `Subrepresentation` of `ρ`. -/
@[expose] noncomputable def dualInvariantsVanishingSubrep : Subrepresentation ρ where
  toSubmodule := dualInvariantsVanishing ρ
  apply_mem_toSubmodule g _ hv := apply_mem_dualInvariantsVanishing ρ g hv

@[simp] theorem toSubmodule_dualInvariantsVanishingSubrep :
    (dualInvariantsVanishingSubrep ρ).toSubmodule = dualInvariantsVanishing ρ := rfl

end DualInvariantsVanishing

/-! ### 2. Basis-free zero-separation by homogeneous invariants -/

private theorem sSup_image_nat_le {α : Type*} {f : α → ℕ} {s : Set α} {B : ℕ}
    (h : ∀ x ∈ s, f x ≤ B) : sSup (f '' s) ≤ B :=
  (Set.eq_empty_or_nonempty (f '' s)).elim (fun he ↦ by rw [he, csSup_empty]; exact Nat.zero_le B)
    (fun hne ↦ csSup_le hne fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ h x hx)

section SeparatingAndDegrees

variable {R G V : Type*} [CommSemiring R] [Group G] [AddCommMonoid V] [Module R V]
  (ρ : Representation R G V)

/-- A vector `v : V` is separated from zero in degree `d` if there exists a homogeneous
`G`-invariant `f ∈ Symᵈ(V*)^G` with `SymmetricAlgebra.lift (Module.Dual.eval R V v) f ≠ 0`. -/
def HasHomogeneousInvariantSeparating (d : ℕ) (v : V) : Prop :=
  ∃ f ∈ ρ.dual.symmetricAlgebraInvariants, f ∈ homogeneousSubmodule R (Module.Dual R V) d ∧
    SymmetricAlgebra.lift (Module.Dual.eval R V v) f ≠ 0

theorem hasHomogeneousInvariantSeparating_def (d : ℕ) (v : V) :
    HasHomogeneousInvariantSeparating ρ d v ↔
      ∃ f ∈ ρ.dual.symmetricAlgebraInvariants, f ∈ homogeneousSubmodule R (Module.Dual R V) d ∧
        SymmetricAlgebra.lift (Module.Dual.eval R V v) f ≠ 0 := Iff.rfl

/-- Zero cannot be separated from zero by any homogeneous invariant of positive degree. -/
theorem not_hasHomogeneousInvariantSeparating_zero {d : ℕ} (hd : 0 < d) :
    ¬ HasHomogeneousInvariantSeparating ρ d 0 := fun ⟨_, _, hfd, hfne⟩ ↦ hfne <| by
  rw [show Module.Dual.eval R V (0 : V) = (0 : R) • Module.Dual.eval R V (0 : V) by simp,
    lift_smul_of_mem_homogeneousSubmodule (hp := hfd), zero_pow hd.ne', zero_smul]

/-- Zero-separation in degree `d` is invariant along `G`-orbits. -/
theorem hasHomogeneousInvariantSeparating_apply_iff (g : G) (d : ℕ) (v : V) :
    HasHomogeneousInvariantSeparating ρ d (ρ g v) ↔
      HasHomogeneousInvariantSeparating ρ d v := by
  have hfwd : ∀ (h : G) (w : V), HasHomogeneousInvariantSeparating ρ d w →
      HasHomogeneousInvariantSeparating ρ d (ρ h w) := fun h w ⟨f, hfG, hfd, hfne⟩ ↦ by
    have hev := ρ.lift_eval_symmetricAlgebra_dual h (ρ h w) f
    rw [inv_self_apply, (ρ.dual.mem_symmetricAlgebraInvariants f).1 hfG h] at hev
    exact ⟨f, hfG, hfd, by rwa [hev]⟩
  exact ⟨fun h ↦ by simpa using hfwd g⁻¹ (ρ g v) h, hfwd g v⟩

theorem hasHomogeneousInvariantSeparating_smul_iff [NoZeroDivisors R] {c : R} (hc : c ≠ 0)
    (d : ℕ) (v : V) :
    HasHomogeneousInvariantSeparating ρ d (c • v) ↔ HasHomogeneousInvariantSeparating ρ d v :=
  ⟨fun ⟨f, hfG, hfd, hfne⟩ ↦ ⟨f, hfG, hfd, fun h0 ↦ hfne <| by
      rw [map_smul, lift_smul_of_mem_homogeneousSubmodule (hp := hfd), h0, smul_zero]⟩,
    fun ⟨f, hfG, hfd, hfne⟩ ↦ ⟨f, hfG, hfd, by
      rw [map_smul, lift_smul_of_mem_homogeneousSubmodule (hp := hfd), smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero d hc) hfne⟩⟩

/-! ### 3. Pointwise separation degree, uniform degree `γ`, and degree of reductivity `δ` -/

/-- Pointwise zero-separation degree `ε(G, v)`: least positive degree of a homogeneous invariant
not vanishing at `v` (or `0` if none exists). -/
noncomputable def sepDeg (v : V) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ HasHomogeneousInvariantSeparating ρ d v}

theorem sepDeg_def (v : V) :
    sepDeg ρ v = sInf {d : ℕ | 0 < d ∧ HasHomogeneousInvariantSeparating ρ d v} := by
  rw [sepDeg]

/-- Uniform zero-separating degree `γ(G, V)`: supremum of `sepDeg v` over nonzero `v : V`. -/
noncomputable def gammaDeg : ℕ := sSup (sepDeg ρ '' {v : V | v ≠ 0})

theorem gammaDeg_def : gammaDeg ρ = sSup (sepDeg ρ '' {v : V | v ≠ 0}) := by
  rw [gammaDeg]

/-- Uniform zero-separation: every nonzero vector is separated in degree `1 ≤ d ≤ B`. -/
def IsZeroSeparated : Prop :=
  ∃ B : ℕ, ∀ v : V, v ≠ 0 → ∃ d, 0 < d ∧ d ≤ B ∧ HasHomogeneousInvariantSeparating ρ d v

theorem isZeroSeparated_def : IsZeroSeparated ρ ↔
    ∃ B : ℕ, ∀ v : V, v ≠ 0 → ∃ d, 0 < d ∧ d ≤ B ∧ HasHomogeneousInvariantSeparating ρ d v :=
  Iff.rfl

/-- If no positive-degree invariant separates `v` from zero, then `sepDeg ρ v = 0`. -/
theorem sepDeg_eq_zero_of_forall_not {v : V}
    (h : ∀ d, 0 < d → ¬ HasHomogeneousInvariantSeparating ρ d v) : sepDeg ρ v = 0 := by
  have he : {d : ℕ | 0 < d ∧ HasHomogeneousInvariantSeparating ρ d v} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun d ⟨hd, hs⟩ ↦ h d hd hs
  rw [sepDeg_def, he, Nat.sInf_empty]

@[simp, grind =] theorem sepDeg_zero : sepDeg ρ 0 = 0 :=
  sepDeg_eq_zero_of_forall_not ρ fun _ hd ↦ not_hasHomogeneousInvariantSeparating_zero ρ hd

/-- Separating `v` in positive degree `d` bounds `sepDeg ρ v ≤ d`. -/
theorem sepDeg_le_of_hasHomogeneousInvariantSeparating {d : ℕ} {v : V} (hd : 0 < d)
    (h : HasHomogeneousInvariantSeparating ρ d v) : sepDeg ρ v ≤ d := Nat.sInf_le ⟨hd, h⟩

/-- Whenever `v` is separated in some positive degree, `sepDeg ρ v` realizes that separation. -/
theorem hasHomogeneousInvariantSeparating_sepDeg {v : V}
    (h : ∃ d, 0 < d ∧ HasHomogeneousInvariantSeparating ρ d v) :
    HasHomogeneousInvariantSeparating ρ (sepDeg ρ v) v :=
  (Nat.sInf_mem (s := {d : ℕ | 0 < d ∧ HasHomogeneousInvariantSeparating ρ d v}) h).2

/-- A positive-degree invariant separating `v` ensures `1 ≤ sepDeg ρ v`. -/
theorem one_le_sepDeg_of_hasHomogeneousInvariantSeparating {d : ℕ} {v : V} (hd : 0 < d)
    (h : HasHomogeneousInvariantSeparating ρ d v) : 1 ≤ sepDeg ρ v :=
  (Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ HasHomogeneousInvariantSeparating ρ n v}) ⟨d, hd, h⟩).1

/-- Lower bound on `sepDeg v` when `v` is separated in some positive degree and not below `k`. -/
theorem le_sepDeg_of_forall_not {k : ℕ} {v : V}
    (hex : ∃ d, 0 < d ∧ HasHomogeneousInvariantSeparating ρ d v)
    (h : ∀ d, 0 < d → d < k → ¬ HasHomogeneousInvariantSeparating ρ d v) : k ≤ sepDeg ρ v :=
  let hm := Nat.sInf_mem (s := {d : ℕ | 0 < d ∧ HasHomogeneousInvariantSeparating ρ d v}) hex
  le_of_not_gt fun hlt ↦ h (sepDeg ρ v) hm.1 hlt hm.2

@[simp, grind =] theorem sepDeg_apply (g : G) (v : V) : sepDeg ρ (ρ g v) = sepDeg ρ v := by
  simp only [sepDeg_def, hasHomogeneousInvariantSeparating_apply_iff]

variable {ρ} in
/-- Uniform zero-separation bounds the image of `sepDeg` on nonzero vectors from above. -/
theorem bddAbove_sepDeg_image_nonzero (h : IsZeroSeparated ρ) :
    BddAbove (sepDeg ρ '' {v : V | v ≠ 0}) :=
  let ⟨B, hB⟩ := h
  ⟨B, fun _ ⟨v, hv, hve⟩ ↦ let ⟨_, hd, hdB, hs⟩ := hB v hv
    hve ▸ (sepDeg_le_of_hasHomogeneousInvariantSeparating ρ hd hs).trans hdB⟩

variable {ρ} in
/-- On a zero-separated representation, `sepDeg v ≤ gammaDeg` for every vector `v`. -/
theorem sepDeg_le_gammaDeg (h : IsZeroSeparated ρ) (v : V) : sepDeg ρ v ≤ gammaDeg ρ :=
  (eq_or_ne v 0).elim (fun hv ↦ by simp [hv])
    fun hv ↦ le_csSup (bddAbove_sepDeg_image_nonzero h) ⟨v, hv, rfl⟩

/-- Pointwise upper bound on `sepDeg` over nonzero vectors bounds `gammaDeg`. -/
theorem gammaDeg_le_of_forall_le {B : ℕ} (h : ∀ v : V, v ≠ 0 → sepDeg ρ v ≤ B) :
    gammaDeg ρ ≤ B := sSup_image_nat_le h

end SeparatingAndDegrees

section ReductivityDeg

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  (ρ : Representation R G V)

/-- Degree of reductivity `δ(G, V)`: supremum of `sepDeg v` over nonzero `v ∈ ρ.invariants`. -/
noncomputable def reductivityDeg : ℕ :=
  sSup (sepDeg ρ '' {v : V | v ∈ ρ.invariants ∧ v ≠ 0})

theorem reductivityDeg_def :
    reductivityDeg ρ = sSup (sepDeg ρ '' {v : V | v ∈ ρ.invariants ∧ v ≠ 0}) := by
  rw [reductivityDeg]

/-- Pointwise upper bound on `sepDeg` over nonzero fixed vectors bounds `reductivityDeg`. -/
theorem reductivityDeg_le_of_forall_le {B : ℕ}
    (h : ∀ v : V, v ∈ ρ.invariants → v ≠ 0 → sepDeg ρ v ≤ B) : reductivityDeg ρ ≤ B :=
  sSup_image_nat_le fun v ⟨hi, hv⟩ ↦ h v hi hv

/-- If `ρ` has no nonzero fixed vectors, its degree of reductivity is `0`. -/
theorem reductivityDeg_eq_zero_of_invariants_eq_bot (h : ρ.invariants = ⊥) :
    reductivityDeg ρ = 0 := Nat.eq_zero_of_le_zero <|
  reductivityDeg_le_of_forall_le ρ fun _ hinv hv ↦ absurd ((Submodule.mem_bot R).1 (h ▸ hinv)) hv

variable {ρ} in
/-- On a zero-separated representation, `δ(G, V) ≤ γ(G, V)`. -/
theorem reductivityDeg_le_gammaDeg (h : IsZeroSeparated ρ) : reductivityDeg ρ ≤ gammaDeg ρ :=
  reductivityDeg_le_of_forall_le ρ fun v _ _ ↦ sepDeg_le_gammaDeg h v

end ReductivityDeg

/-! ### 4. Equivariant functoriality and group-homomorphism invariance -/

section Functoriality

variable {R G V₁ V₂ : Type*} [CommSemiring R] [Group G]
  [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]

/-- Evaluating the pullback of `p ∈ Sym(V₂*)` along `f.dualMap` at `v` equals evaluating `p` at
`f v`. -/
theorem lift_eval_map_dualMap (f : V₁ →ₗ[R] V₂) (v : V₁)
    (p : SymmetricAlgebra R (Module.Dual R V₂)) :
    SymmetricAlgebra.lift (Module.Dual.eval R V₁ v) (SymmetricAlgebra.map R f.dualMap p) =
      SymmetricAlgebra.lift (Module.Dual.eval R V₂ (f v)) p :=
  AlgHom.congr_fun (show (SymmetricAlgebra.lift (Module.Dual.eval R V₁ v)).comp
      (SymmetricAlgebra.map R f.dualMap) = SymmetricAlgebra.lift (Module.Dual.eval R V₂ (f v)) from
    SymmetricAlgebra.algHom_ext <| LinearMap.ext fun _ ↦ by simp) p

variable {ρ₁ : Representation R G V₁} {ρ₂ : Representation R G V₂}

/-- Pullback of zero-separation along an unbundled intertwining map. -/
theorem hasHomogeneousInvariantSeparating_of_isIntertwiningMap {f : V₁ →ₗ[R] V₂}
    (hf : IsIntertwiningMap ρ₁ ρ₂ f) {d : ℕ} {v : V₁}
    (h : HasHomogeneousInvariantSeparating ρ₂ d (f v)) :
    HasHomogeneousInvariantSeparating ρ₁ d v :=
  let ⟨p, hpG, hpd, hpne⟩ := h
  ⟨SymmetricAlgebra.map R f.dualMap p, map_mem_symmetricAlgebraInvariants hf.dualMap hpG,
    map_mem_homogeneousSubmodule f.dualMap hpd, by rwa [lift_eval_map_dualMap]⟩

/-- Pullback of zero-separation along a bundled `IntertwiningMap`. -/
theorem hasHomogeneousInvariantSeparating_of_intertwiningMap (f : IntertwiningMap ρ₁ ρ₂)
    {d : ℕ} {v : V₁} (h : HasHomogeneousInvariantSeparating ρ₂ d (f v)) :
    HasHomogeneousInvariantSeparating ρ₁ d v :=
  hasHomogeneousInvariantSeparating_of_isIntertwiningMap
    ⟨fun g w ↦ IntertwiningMap.isIntertwining ρ₁ ρ₂ f g w⟩ h

private theorem sepDeg_le_of_isIntertwiningMap {f : V₁ →ₗ[R] V₂} (hf : IsIntertwiningMap ρ₁ ρ₂ f)
    {v : V₁} (h : ∃ d, 0 < d ∧ HasHomogeneousInvariantSeparating ρ₂ d (f v)) :
    sepDeg ρ₁ v ≤ sepDeg ρ₂ (f v) :=
  let hm := Nat.sInf_mem (s := {d : ℕ | 0 < d ∧ HasHomogeneousInvariantSeparating ρ₂ d (f v)}) h
  sepDeg_le_of_hasHomogeneousInvariantSeparating ρ₁ hm.1
    (hasHomogeneousInvariantSeparating_of_isIntertwiningMap hf hm.2)

/-- A bundled intertwining map does not increase `sepDeg` when the image is separated. -/
theorem sepDeg_le_of_intertwiningMap (f : IntertwiningMap ρ₁ ρ₂) {v : V₁}
    (h : ∃ d, 0 < d ∧ HasHomogeneousInvariantSeparating ρ₂ d (f v)) :
    sepDeg ρ₁ v ≤ sepDeg ρ₂ (f v) :=
  sepDeg_le_of_isIntertwiningMap ⟨fun g w ↦ IntertwiningMap.isIntertwining ρ₁ ρ₂ f g w⟩ h

private theorem isZeroSeparated_of_isIntertwiningMap_injective {f : V₁ →ₗ[R] V₂}
    (hf : IsIntertwiningMap ρ₁ ρ₂ f) (hinj : Function.Injective f) (h : IsZeroSeparated ρ₂) :
    IsZeroSeparated ρ₁ :=
  let ⟨B, hB⟩ := h
  ⟨B, fun v hv ↦ let ⟨d, hd, hdB, hs⟩ := hB (f v) fun h0 ↦ hv (hinj (by rwa [map_zero]))
    ⟨d, hd, hdB, hasHomogeneousInvariantSeparating_of_isIntertwiningMap hf hs⟩⟩

private theorem sepDeg_of_retract {f : V₁ →ₗ[R] V₂} {r : V₂ →ₗ[R] V₁}
    (hf : IsIntertwiningMap ρ₁ ρ₂ f) (hr : IsIntertwiningMap ρ₂ ρ₁ r)
    {v : V₁} (h : r (f v) = v) : sepDeg ρ₂ (f v) = sepDeg ρ₁ v := by
  simp only [sepDeg_def]; congr 1; ext d
  exact and_congr_right fun _ ↦ ⟨hasHomogeneousInvariantSeparating_of_isIntertwiningMap hf,
    fun h1 ↦ hasHomogeneousInvariantSeparating_of_isIntertwiningMap hr (h.symm ▸ h1)⟩

private theorem sSup_image_congr_equiv {α β : Type*} (e : α ≃ β) {s : Set α} {t : Set β}
    {f : α → ℕ} {g : β → ℕ} (hs : ∀ x, e x ∈ t ↔ x ∈ s) (hf : ∀ x, g (e x) = f x) :
    sSup (g '' t) = sSup (f '' s) := by
  congr 1; ext n
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨e.symm y, (hs _).1 (by simpa using hy),
      h ▸ by rw [← hf, e.apply_symm_apply]⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨e x, (hs x).2 hx, h ▸ hf x⟩⟩

/-- An equivalence of representations preserves zero-separation in every degree. -/
theorem hasHomogeneousInvariantSeparating_equiv_iff (e : ρ₁.Equiv ρ₂) (d : ℕ) (v : V₁) :
    HasHomogeneousInvariantSeparating ρ₂ d (e v) ↔
      HasHomogeneousInvariantSeparating ρ₁ d v :=
  ⟨hasHomogeneousInvariantSeparating_of_intertwiningMap e.toIntertwiningMap, fun h ↦
    hasHomogeneousInvariantSeparating_of_intertwiningMap e.symm.toIntertwiningMap (d := d)
      (by simpa using h)⟩

/-- An equivalence of representations preserves `sepDeg`. -/
theorem sepDeg_equiv (e : ρ₁.Equiv ρ₂) (v : V₁) : sepDeg ρ₂ (e v) = sepDeg ρ₁ v := by
  simp only [sepDeg_def, hasHomogeneousInvariantSeparating_equiv_iff]

theorem isZeroSeparated_equiv_iff (e : ρ₁.Equiv ρ₂) :
    IsZeroSeparated ρ₂ ↔ IsZeroSeparated ρ₁ :=
  ⟨isZeroSeparated_of_isIntertwiningMap_injective
      ⟨fun g w ↦ IntertwiningMap.isIntertwining ρ₁ ρ₂ e.toIntertwiningMap g w⟩ e.injective,
    isZeroSeparated_of_isIntertwiningMap_injective
      ⟨fun g w ↦ IntertwiningMap.isIntertwining ρ₂ ρ₁ e.symm.toIntertwiningMap g w⟩
      e.symm.injective⟩

/-- An equivalence of representations preserves `gammaDeg`. -/
theorem gammaDeg_equiv (e : ρ₁.Equiv ρ₂) : gammaDeg ρ₂ = gammaDeg ρ₁ :=
  sSup_image_congr_equiv e.toEquiv (fun _ ↦ e.toLinearEquiv.map_ne_zero_iff) (sepDeg_equiv e)

end Functoriality

section FunctorialityRing

variable {R G V₁ V₂ : Type*} [CommRing R] [Group G]

private theorem comp_mem_dual_invariants [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂]
    [Module R V₂] {ρ₁ : Representation R G V₁} {ρ₂ : Representation R G V₂}
    (f : IntertwiningMap ρ₁ ρ₂) {φ : Module.Dual R V₂} (hφ : φ ∈ ρ₂.dual.invariants) :
    φ.comp f.toLinearMap ∈ ρ₁.dual.invariants :=
  TauCeti.Representation.mem_invariants_dual_iff.2 fun g u ↦ by
    change φ (f (ρ₁ g u)) = φ (f u)
    rw [IntertwiningMap.isIntertwining ρ₁ ρ₂ f g u,
      TauCeti.Representation.apply_of_mem_invariants_dual hφ g (f u)]

/-- An equivalence of representations preserves membership in `dualInvariantsVanishing`. -/
theorem mem_dualInvariantsVanishing_equiv_iff [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂]
    [Module R V₂] {ρ₁ : Representation R G V₁} {ρ₂ : Representation R G V₂} (e : ρ₁.Equiv ρ₂)
    (v : V₁) : e v ∈ dualInvariantsVanishing ρ₂ ↔ v ∈ dualInvariantsVanishing ρ₁ := by
  simp only [mem_dualInvariantsVanishing_iff]
  exact ⟨fun h φ hφ ↦ by simpa using h _ (comp_mem_dual_invariants e.symm.toIntertwiningMap hφ),
    fun h φ hφ ↦ h _ (comp_mem_dual_invariants e.toIntertwiningMap hφ)⟩

/-- An equivalence of representations preserves `reductivityDeg`. -/
theorem reductivityDeg_equiv [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    {ρ₁ : Representation R G V₁} {ρ₂ : Representation R G V₂} (e : ρ₁.Equiv ρ₂) :
    reductivityDeg ρ₂ = reductivityDeg ρ₁ :=
  sSup_image_congr_equiv e.toEquiv (fun x ↦ and_congr
    ⟨fun hx ↦ (mem_invariants _ _).2 fun g ↦ e.injective <|
        (IntertwiningMap.isIntertwining ρ₁ ρ₂ e.toIntertwiningMap g x).trans
          ((mem_invariants _ _).1 hx g),
      fun hx ↦ (mem_invariants _ _).2 fun g ↦
        (IntertwiningMap.isIntertwining ρ₁ ρ₂ e.toIntertwiningMap g x).symm.trans <|
          congrArg e ((mem_invariants _ _).1 hx g)⟩
    e.toLinearEquiv.map_ne_zero_iff) (sepDeg_equiv e)

end FunctorialityRing

section Comp

variable {R G H V : Type*} [CommSemiring R] [Group G] [Group H] [AddCommMonoid V] [Module R V]
  (ρ : Representation R G V)

/-- Restriction along any group homomorphism preserves zero-separation. -/
theorem hasHomogeneousInvariantSeparating_comp (f : H →* G) {d : ℕ} {v : V}
    (h : HasHomogeneousInvariantSeparating ρ d v) :
    HasHomogeneousInvariantSeparating (ρ.comp f) d v :=
  let ⟨p, hpG, hpd, hpne⟩ := h
  ⟨p, by rw [dual_comp, mem_symmetricAlgebraInvariants]; intro g
         rw [symmetricAlgebra_comp_apply]; exact (ρ.dual.mem_symmetricAlgebraInvariants p).1 hpG _,
    hpd, hpne⟩

/-- Restricting along a group homomorphism cannot increase `sepDeg` for separated vectors. -/
theorem sepDeg_comp_le (f : H →* G) {v : V}
    (h : ∃ d, 0 < d ∧ HasHomogeneousInvariantSeparating ρ d v) :
    sepDeg (ρ.comp f) v ≤ sepDeg ρ v :=
  let hm := Nat.sInf_mem (s := {d : ℕ | 0 < d ∧ HasHomogeneousInvariantSeparating ρ d v}) h
  sepDeg_le_of_hasHomogeneousInvariantSeparating (ρ.comp f) hm.1
    (hasHomogeneousInvariantSeparating_comp ρ f hm.2)

/-- Restriction along a surjective group homomorphism does not change zero-separation. -/
theorem hasHomogeneousInvariantSeparating_comp_of_surjective_iff {f : H →* G}
    (hf : Function.Surjective f) (d : ℕ) (v : V) :
    HasHomogeneousInvariantSeparating (ρ.comp f) d v ↔
      HasHomogeneousInvariantSeparating ρ d v := by
  simp only [hasHomogeneousInvariantSeparating_def, dual_comp,
    symmetricAlgebraInvariants_comp_of_surjective ρ.dual f hf]

/-- Restriction along a surjective group homomorphism preserves `sepDeg`. -/
theorem sepDeg_comp_of_surjective {f : H →* G} (hf : Function.Surjective f) (v : V) :
    sepDeg (ρ.comp f) v = sepDeg ρ v := by
  simp only [sepDeg_def, hasHomogeneousInvariantSeparating_comp_of_surjective_iff ρ hf]

/-- Restriction along a surjective group homomorphism preserves `gammaDeg`. -/
theorem gammaDeg_comp_of_surjective {f : H →* G} (hf : Function.Surjective f) :
    gammaDeg (ρ.comp f) = gammaDeg ρ := by
  simp only [gammaDeg_def, sepDeg_comp_of_surjective ρ hf]

end Comp

/-- Restriction along a surjective group homomorphism preserves `dualInvariantsVanishing`. -/
theorem dualInvariantsVanishing_comp_of_surjective {R G H V : Type*} [CommRing R] [Group G]
    [Group H] [AddCommMonoid V] [Module R V] (ρ : Representation R G V) {f : H →* G}
    (hf : Function.Surjective f) :
    dualInvariantsVanishing (ρ.comp f) = dualInvariantsVanishing ρ := by
  rw [dualInvariantsVanishing_def, dualInvariantsVanishing_def, dual_comp,
    invariants_comp_of_surjective ρ.dual f hf]

/-- Restriction along a surjective group homomorphism preserves `reductivityDeg`. -/
theorem reductivityDeg_comp_of_surjective {R G H V : Type*} [CommRing R] [Group G] [Group H]
    [AddCommGroup V] [Module R V] (ρ : Representation R G V) {f : H →* G}
    (hf : Function.Surjective f) : reductivityDeg (ρ.comp f) = reductivityDeg ρ := by
  rw [reductivityDeg_def, reductivityDeg_def, invariants_comp_of_surjective ρ f hf]
  congr 1; ext n; simp [sepDeg_comp_of_surjective ρ hf]

/-! ### 5. Orbit norm invariants and sharp degree bounds for finite groups -/

section OrbitNorm

variable {R G V : Type*} [CommSemiring R] [Group G] [Fintype G] [AddCommMonoid V] [Module R V]
  (ρ : Representation R G V)

/-- The orbit norm `∏_{g ∈ G} g • ι(φ)` in `Sym(V*)` of a linear form `φ : Module.Dual R V`. -/
noncomputable def orbitNormSym (φ : Module.Dual R V) : SymmetricAlgebra R (Module.Dual R V) :=
  ∏ g : G, ρ.dual.symmetricAlgebra g (SymmetricAlgebra.ι R (Module.Dual R V) φ)

theorem orbitNormSym_def (φ : Module.Dual R V) : orbitNormSym ρ φ =
    ∏ g : G, ρ.dual.symmetricAlgebra g (SymmetricAlgebra.ι R (Module.Dual R V) φ) := by
  rw [orbitNormSym]

/-- The orbit norm of any linear form is `G`-invariant. -/
theorem orbitNormSym_mem_symmetricAlgebraInvariants (φ : Module.Dual R V) :
    orbitNormSym ρ φ ∈ ρ.dual.symmetricAlgebraInvariants := by
  rw [mem_symmetricAlgebraInvariants]; intro h
  rw [orbitNormSym_def, symmetricAlgebra_apply, map_prod]
  refine (Finset.prod_congr rfl fun g _ ↦ ?_).trans
    (Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun _ ↦ rfl)
  rw [← symmetricAlgebra_apply, ← mul_apply_eq_comp, ← map_mul]; rfl

/-- The orbit norm of a linear form is homogeneous of degree `Fintype.card G`. -/
theorem orbitNormSym_mem_homogeneousSubmodule (φ : Module.Dual R V) :
    orbitNormSym ρ φ ∈ homogeneousSubmodule R (Module.Dual R V) (Fintype.card G) := by
  classical
  suffices ∀ s : Finset G, (∏ g ∈ s, ρ.dual.symmetricAlgebra g
      (SymmetricAlgebra.ι R (Module.Dual R V) φ)) ∈
        homogeneousSubmodule R (Module.Dual R V) s.card by
    simpa [orbitNormSym_def] using this Finset.univ
  intro s; induction s using Finset.induction with
  | empty => simp
  | insert g s hgs ih =>
    rw [Finset.prod_insert hgs, Finset.card_insert_of_notMem hgs, add_comm]
    exact SetLike.mul_mem_graded
      (ρ.dual.symmetricAlgebra_mem_homogeneousSubmodule g (ι_mem_homogeneousSubmodule R _ φ)) ih

/-- Evaluating `orbitNormSym φ` at `v` yields `∏ g, φ (ρ g⁻¹ v)`. -/
theorem lift_eval_orbitNormSym (φ : Module.Dual R V) (v : V) :
    SymmetricAlgebra.lift (Module.Dual.eval R V v) (orbitNormSym ρ φ) =
      ∏ g : G, φ (ρ g⁻¹ v) := by
  rw [orbitNormSym_def, map_prod]
  exact Finset.prod_congr rfl fun g _ ↦ by
    rw [ρ.lift_eval_symmetricAlgebra_dual g v, SymmetricAlgebra.lift_ι_apply]; rfl

end OrbitNorm

/-- On a `G`-fixed vector `v`, evaluating `orbitNormSym φ` yields `(φ v) ^ Fintype.card G`. -/
theorem lift_eval_orbitNormSym_of_mem_invariants {R G V : Type*} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup V] [Module R V] (ρ : Representation R G V) (φ : Module.Dual R V) {v : V}
    (hv : v ∈ ρ.invariants) :
    SymmetricAlgebra.lift (Module.Dual.eval R V v) (orbitNormSym ρ φ) = (φ v) ^ Fintype.card G := by
  rw [lift_eval_orbitNormSym]
  simp [show ∀ g : G, φ (ρ g⁻¹ v) = φ v from fun g ↦ by rw [(mem_invariants _ _).1 hv g⁻¹]]

section FiniteField

variable {K G V : Type*} [Field K] [Group G] [Finite G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V)

/-- For a finite group over a field, every nonzero vector is separated from zero in some positive
degree `1 ≤ d ≤ |G|` (with no finite-dimensionality hypothesis). -/
theorem exists_hasHomogeneousInvariantSeparating_of_ne_zero {v : V} (hv : v ≠ 0) :
    ∃ d, 0 < d ∧ d ≤ Nat.card G ∧ HasHomogeneousInvariantSeparating ρ d v := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨φ, hφne⟩ : ∃ φ : Module.Dual K V, φ v ≠ 0 := by
    by_contra h; push Not at h; exact hv ((Module.forall_dual_apply_eq_zero_iff K v).1 h)
  let a : G → SymmetricAlgebra K (Module.Dual K V) :=
    fun g ↦ ρ.dual.symmetricAlgebra g (SymmetricAlgebra.ι K (Module.Dual K V) φ)
  let e : ℕ → SymmetricAlgebra K (Module.Dual K V) :=
    fun k ↦ ∑ t ∈ (Finset.univ : Finset G).powersetCard k, ∏ g ∈ t, a g
  have heG : ∀ k, e k ∈ ρ.dual.symmetricAlgebraInvariants := fun k ↦ by
    rw [mem_symmetricAlgebraInvariants]; intro h
    simp only [e, symmetricAlgebra_apply, map_sum, map_prod]
    refine Finset.sum_bij (fun t _ ↦ t.map (Equiv.mulLeft h).toEmbedding) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_map]
      exact (Finset.mem_powersetCard.1 ht).2
    · intro t₁ _ t₂ _ heq
      ext g
      have hg := Finset.ext_iff.1 heq (h * g)
      simpa [Finset.mem_map] using hg
    · intro s hs
      refine ⟨s.map (Equiv.mulLeft h⁻¹).toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_map]
        exact (Finset.mem_powersetCard.1 hs).2
      · ext g; simp
    · intro t _
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun g _ ↦ ?_
      rw [← symmetricAlgebra_apply, ← mul_apply_eq_comp, ← map_mul]; rfl
  have heHom : ∀ k, e k ∈ homogeneousSubmodule K (Module.Dual K V) k := fun k ↦ by
    refine Submodule.sum_mem _ fun t ht ↦ ?_
    rw [← (Finset.mem_powersetCard.1 ht).2]
    clear ht k
    induction t using Finset.induction with
    | empty => simp
    | insert g t hgt ih =>
      rw [Finset.prod_insert hgt, Finset.card_insert_of_notMem hgt, add_comm]
      exact SetLike.mul_mem_graded
        (ρ.dual.symmetricAlgebra_mem_homogeneousSubmodule g (ι_mem_homogeneousSubmodule K _ φ)) ih
  by_contra h; push Not at h
  let ev : SymmetricAlgebra K (Module.Dual K V) →ₐ[K] K :=
    SymmetricAlgebra.lift (Module.Dual.eval K V v)
  let x : G → K := fun g ↦ φ (ρ g⁻¹ v)
  have hx1 : x 1 ≠ 0 := by simpa [x] using hφne
  have hev : ∀ k, ev (e k) = ∑ t ∈ (Finset.univ : Finset G).powersetCard k, ∏ g ∈ t, x g :=
    fun k ↦ by
      simp only [e, map_sum, map_prod]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.prod_congr rfl fun g _ ↦ ?_
      dsimp only [ev, a]
      rw [ρ.lift_eval_symmetricAlgebra_dual g v, SymmetricAlgebra.lift_ι_apply]; rfl
  have hprod0 : ∏ g : G, (-x g + x 1) = 0 := Finset.prod_eq_zero (Finset.mem_univ 1) (by ring)
  have hexpand : ∏ g : G, (-x g + x 1) = ∑ t ∈ (Finset.univ : Finset G).powerset,
      (-1 : K) ^ t.card * x 1 ^ (Fintype.card G - t.card) * ∏ g ∈ t, x g := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hsub : (Finset.univ \ t).card = Fintype.card G - t.card := by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.1 ht), Finset.card_univ]
    have hneg : ∏ g ∈ t, (-x g) = (-1 : K) ^ t.card * ∏ g ∈ t, x g := by
      rw [show (fun g ↦ -x g) = fun g ↦ (-1 : K) * x g from funext fun _ ↦ by ring,
        Finset.prod_mul_distrib, Finset.prod_const]
    rw [Finset.prod_const, hsub, hneg]; ring
  have hgroup : ∑ t ∈ (Finset.univ : Finset G).powerset,
      (-1 : K) ^ t.card * x 1 ^ (Fintype.card G - t.card) * ∏ g ∈ t, x g =
      ∑ k ∈ Finset.range (Fintype.card G + 1),
        (-1 : K) ^ k * x 1 ^ (Fintype.card G - k) * ev (e k) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := Finset.range (Fintype.card G + 1)) fun t _ ↦
        Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ t))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : (Finset.univ : Finset G).powerset.filter (fun t ↦ t.card = k) =
        (Finset.univ : Finset G).powersetCard k := by ext t; simp [Finset.mem_powersetCard]
    rw [hfilt, hev k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(Finset.mem_powersetCard.1 ht).2]
  have hsum : ∑ k ∈ Finset.range (Fintype.card G + 1),
      (-1 : K) ^ k * x 1 ^ (Fintype.card G - k) * ev (e k) = x 1 ^ Fintype.card G := by
    rw [Finset.sum_eq_single 0]
    · simp [hev 0]
    · intro k hk hk0
      have hkle : k ≤ Nat.card G :=
        Nat.card_eq_fintype_card (α := G) ▸ Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have h0 : ev (e k) = 0 := by
        by_contra hne
        exact h k (Nat.pos_of_ne_zero hk0) hkle ⟨e k, heG k, heHom k, hne⟩
      rw [h0, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0
  rw [hexpand, hgroup, hsum] at hprod0
  exact pow_ne_zero (Fintype.card G) hx1 hprod0

/-- For a finite group over a field, every nonzero vector has `1 ≤ sepDeg ρ v`. -/
theorem one_le_sepDeg_of_ne_zero {v : V} (hv : v ≠ 0) : 1 ≤ sepDeg ρ v :=
  let ⟨_, hd, _, hs⟩ := exists_hasHomogeneousInvariantSeparating_of_ne_zero ρ hv
  one_le_sepDeg_of_hasHomogeneousInvariantSeparating ρ hd hs

theorem sepDeg_eq_zero_iff (v : V) : sepDeg ρ v = 0 ↔ v = 0 :=
  ⟨fun h ↦ by_contra fun hv ↦ by have := one_le_sepDeg_of_ne_zero ρ hv; omega,
    fun h ↦ by simp [h]⟩

/-- For a finite group over a field, every vector satisfies `sepDeg ρ v ≤ Nat.card G`. -/
theorem sepDeg_le_card (v : V) : sepDeg ρ v ≤ Nat.card G :=
  (eq_or_ne v 0).elim (fun h ↦ by simp [h]) fun hv ↦
    let ⟨_, hd, hdle, hs⟩ := exists_hasHomogeneousInvariantSeparating_of_ne_zero ρ hv
    (sepDeg_le_of_hasHomogeneousInvariantSeparating ρ hd hs).trans hdle

/-- Over any field `K` and finite group `G`, every nonzero fixed vector `v ∈ ρ.invariants` is
separated from zero in degree `Nat.card G` via `orbitNormSym`. -/
theorem hasHomogeneousInvariantSeparating_card_of_mem_invariants {v : V} (hv : v ∈ ρ.invariants)
    (hne : v ≠ 0) : HasHomogeneousInvariantSeparating ρ (Nat.card G) v := by
  have := Fintype.ofFinite G
  obtain ⟨φ, hφne⟩ : ∃ φ : Module.Dual K V, φ v ≠ 0 := by
    by_contra h; push Not at h; exact hne ((Module.forall_dual_apply_eq_zero_iff K v).1 h)
  exact ⟨orbitNormSym ρ φ, orbitNormSym_mem_symmetricAlgebraInvariants ρ φ,
    Nat.card_eq_fintype_card (α := G) ▸ orbitNormSym_mem_homogeneousSubmodule ρ φ,
    (lift_eval_orbitNormSym_of_mem_invariants ρ φ hv).symm ▸ pow_ne_zero _ hφne⟩

/-- Every nonzero `G`-invariant vector has `1 ≤ sepDeg ρ v`. -/
theorem one_le_sepDeg_of_mem_invariants {v : V} (hv : v ∈ ρ.invariants) (hne : v ≠ 0) :
    1 ≤ sepDeg ρ v := one_le_sepDeg_of_hasHomogeneousInvariantSeparating ρ Nat.card_pos
  (hasHomogeneousInvariantSeparating_card_of_mem_invariants ρ hv hne)

/-- Every `G`-invariant vector has `sepDeg ρ v ≤ Nat.card G`. -/
theorem sepDeg_le_card_of_mem_invariants {v : V} (hv : v ∈ ρ.invariants) :
    sepDeg ρ v ≤ Nat.card G := (eq_or_ne v 0).elim (fun h ↦ by simp [h]) fun hne ↦
  sepDeg_le_of_hasHomogeneousInvariantSeparating ρ Nat.card_pos
    (hasHomogeneousInvariantSeparating_card_of_mem_invariants ρ hv hne)

/-- For a finite group over a field, `sepDeg` on nonzero fixed vectors is bounded above by `|G|`.
-/
theorem bddAbove_sepDeg_image_invariants :
    BddAbove (sepDeg ρ '' {v : V | v ∈ ρ.invariants ∧ v ≠ 0}) :=
  ⟨Nat.card G, fun _ ⟨_, ⟨hv, _⟩, h⟩ ↦ h ▸ sepDeg_le_card_of_mem_invariants ρ hv⟩

/-- For a finite group over a field, every fixed vector satisfies `sepDeg ρ v ≤ reductivityDeg ρ`.
-/
theorem sepDeg_le_reductivityDeg {v : V} (hv : v ∈ ρ.invariants) :
    sepDeg ρ v ≤ reductivityDeg ρ := (eq_or_ne v 0).elim (fun h ↦ by simp [h]) fun hne ↦
  le_csSup (bddAbove_sepDeg_image_invariants ρ) ⟨v, ⟨hv, hne⟩, rfl⟩

/-- **Sharp orbit-norm upper bound**: for any finite group `G` over a field `K`,
`δ(G, V) ≤ |G|`. -/
theorem reductivityDeg_le_card : reductivityDeg ρ ≤ Nat.card G :=
  reductivityDeg_le_of_forall_le ρ fun _ hv _ ↦ sepDeg_le_card_of_mem_invariants ρ hv

/-- For a finite group over a field, `reductivityDeg = 0` iff `ρ.invariants = ⊥`. -/
theorem reductivityDeg_eq_zero_iff : reductivityDeg ρ = 0 ↔ ρ.invariants = ⊥ :=
  ⟨fun h ↦ (Submodule.eq_bot_iff _).2 fun v hv ↦ by_contra fun hne ↦ by
      have := one_le_sepDeg_of_mem_invariants ρ hv hne; have := sepDeg_le_reductivityDeg ρ hv
      omega,
    reductivityDeg_eq_zero_of_invariants_eq_bot ρ⟩

/-- When `ρ.invariants ≠ ⊥`, the degree of reductivity is attained at a nonzero fixed vector. -/
theorem exists_mem_invariants_sepDeg_eq_reductivityDeg (h : ρ.invariants ≠ ⊥) :
    ∃ v ∈ ρ.invariants, v ≠ 0 ∧ sepDeg ρ v = reductivityDeg ρ := by
  obtain ⟨v₀, hv₀, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨v, ⟨hv, hvne⟩, hveq⟩ := Nat.sSup_mem
    (s := sepDeg ρ '' {v : V | v ∈ ρ.invariants ∧ v ≠ 0}) ⟨sepDeg ρ v₀, v₀, ⟨hv₀, hv₀ne⟩, rfl⟩
    (bddAbove_sepDeg_image_invariants ρ)
  exact ⟨v, hv, hvne, hveq⟩

end FiniteField

/-! ### 6. Degree-1 characterizations -/

section DegreeOne

variable {R G V : Type*} [CommRing R] [Group G] [AddCommMonoid V] [Module R V]

/-- A vector is separated from zero in degree `1` iff it lies outside `𝒱((V*)^G)`. -/
theorem hasHomogeneousInvariantSeparating_one_iff (ρ : Representation R G V) (v : V) :
    HasHomogeneousInvariantSeparating ρ 1 v ↔ v ∉ dualInvariantsVanishing ρ := by
  rw [hasHomogeneousInvariantSeparating_def, mem_dualInvariantsVanishing_iff]; push Not
  refine ⟨fun ⟨f, hfG, hf1, hfne⟩ ↦ ?_, fun ⟨φ, hφ, hφv⟩ ↦
    ⟨SymmetricAlgebra.ι R (Module.Dual R V) φ,
      (ρ.dual.ι_mem_symmetricAlgebraInvariants_iff φ).2 ((mem_invariants _ _).1 hφ),
      ι_mem_homogeneousSubmodule R _ φ, by simpa using hφv⟩⟩
  let φ := homogeneousSubmoduleOneEquiv R (Module.Dual R V) ⟨f, hf1⟩
  have hι : SymmetricAlgebra.ι R (Module.Dual R V) φ = f :=
    ι_homogeneousSubmoduleOneEquiv_apply R (Module.Dual R V) ⟨f, hf1⟩
  exact ⟨φ, (mem_invariants _ _).2 <|
    (ρ.dual.ι_mem_symmetricAlgebraInvariants_iff φ).1 (hι.symm ▸ hfG), by simpa [← hι] using hfne⟩

/-- A vector has separation degree `1` iff it lies outside `𝒱((V*)^G)`. -/
theorem sepDeg_eq_one_iff (ρ : Representation R G V) (v : V) :
    sepDeg ρ v = 1 ↔ v ∉ dualInvariantsVanishing ρ :=
  ⟨fun h ↦ (hasHomogeneousInvariantSeparating_one_iff ρ v).1 <| h ▸
      hasHomogeneousInvariantSeparating_sepDeg ρ (by_contra fun he ↦ zero_ne_one <| by
        rw [← h, sepDeg_eq_zero_of_forall_not ρ fun d hd hs ↦ he ⟨d, hd, hs⟩]),
    fun hv ↦ let h1 := (hasHomogeneousInvariantSeparating_one_iff ρ v).2 hv
      le_antisymm (sepDeg_le_of_hasHomogeneousInvariantSeparating ρ zero_lt_one h1)
        (one_le_sepDeg_of_hasHomogeneousInvariantSeparating ρ zero_lt_one h1)⟩

end DegreeOne

/-- **Degree-1 reductivity criterion**: for a finite group over a field, `δ(G, V) = 1` iff
`V^G ≠ 0` and no nonzero fixed vector vanishes on all invariant linear forms. -/
theorem reductivityDeg_eq_one_iff {K G V : Type*} [Field K] [Group G] [Finite G]
    [AddCommGroup V] [Module K V] (ρ : Representation K G V) :
    reductivityDeg ρ = 1 ↔ ρ.invariants ≠ ⊥ ∧ ρ.invariants ⊓ dualInvariantsVanishing ρ = ⊥ := by
  refine ⟨fun h ↦ ⟨fun hb ↦ by rw [reductivityDeg_eq_zero_of_invariants_eq_bot ρ hb] at h; omega,
      (Submodule.eq_bot_iff _).2 fun v ⟨hinv, hvan⟩ ↦ by_contra fun hne ↦
        ((sepDeg_eq_one_iff ρ v).1 <| le_antisymm (h ▸ sepDeg_le_reductivityDeg ρ hinv)
          (one_le_sepDeg_of_mem_invariants ρ hinv hne)) hvan⟩, fun ⟨hne, hinf⟩ ↦ ?_⟩
  obtain ⟨v₀, hv₀, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine le_antisymm (reductivityDeg_le_of_forall_le ρ fun v hv hvn ↦ ?_)
    ((one_le_sepDeg_of_mem_invariants ρ hv₀ hv₀ne).trans (sepDeg_le_reductivityDeg ρ hv₀))
  rw [(sepDeg_eq_one_iff ρ v).2 fun hvan ↦
    hvn ((Submodule.mem_bot K).1 (hinf ▸ (⟨hv, hvan⟩ : v ∈ ρ.invariants ⊓ _)))]

/-! ### 7. Direct-sum (`prod` and finite `pi`) formulas -/

section DirectSumProd

variable {R G V₁ V₂ : Type*} [CommSemiring R] [Group G]
  [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
  (ρ₁ : Representation R G V₁) (ρ₂ : Representation R G V₂)

@[simp] theorem sepDeg_prod_inl (v₁ : V₁) : sepDeg (ρ₁.prod ρ₂) (v₁, 0) = sepDeg ρ₁ v₁ :=
  sepDeg_of_retract (f := LinearMap.inl R V₁ V₂) (r := LinearMap.fst R V₁ V₂)
    ⟨fun _ _ ↦ by simp⟩ ⟨fun _ _ ↦ by simp⟩ rfl

@[simp] theorem sepDeg_prod_inr (v₂ : V₂) : sepDeg (ρ₁.prod ρ₂) (0, v₂) = sepDeg ρ₂ v₂ :=
  sepDeg_of_retract (f := LinearMap.inr R V₁ V₂) (r := LinearMap.snd R V₁ V₂)
    ⟨fun _ _ ↦ by simp⟩ ⟨fun _ _ ↦ by simp⟩ rfl

/-- A binary direct sum is zero-separated iff both summands are. -/
theorem isZeroSeparated_prod_iff :
    IsZeroSeparated (ρ₁.prod ρ₂) ↔ IsZeroSeparated ρ₁ ∧ IsZeroSeparated ρ₂ := by
  refine ⟨fun h ↦ ⟨isZeroSeparated_of_isIntertwiningMap_injective (f := LinearMap.inl R V₁ V₂)
        ⟨fun _ _ ↦ by simp⟩ (fun _ _ hab ↦ congrArg Prod.fst hab) h,
      isZeroSeparated_of_isIntertwiningMap_injective (f := LinearMap.inr R V₁ V₂)
        ⟨fun _ _ ↦ by simp⟩ (fun _ _ hab ↦ congrArg Prod.snd hab) h⟩,
    fun ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩⟩ ↦ ⟨max B₁ B₂, fun ⟨v₁, v₂⟩ hv ↦ (eq_or_ne v₁ 0).elim
      (fun h1 ↦ let ⟨d, hd, hdB, hs⟩ := hB₂ v₂ fun h2 ↦ hv (Prod.ext h1 h2)
        ⟨d, hd, hdB.trans (le_max_right _ _),
          hasHomogeneousInvariantSeparating_of_intertwiningMap (IntertwiningMap.snd R ρ₁ ρ₂) hs⟩)
      (fun h1 ↦ let ⟨d, hd, hdB, hs⟩ := hB₁ v₁ h1
        ⟨d, hd, hdB.trans (le_max_left _ _),
          hasHomogeneousInvariantSeparating_of_intertwiningMap (IntertwiningMap.fst R ρ₁ ρ₂) hs⟩)⟩⟩

variable {ρ₁ ρ₂} in
/-- A binary direct sum of zero-separated representations is zero-separated. -/
theorem isZeroSeparated_prod (h₁ : IsZeroSeparated ρ₁) (h₂ : IsZeroSeparated ρ₂) :
    IsZeroSeparated (ρ₁.prod ρ₂) := (isZeroSeparated_prod_iff ρ₁ ρ₂).2 ⟨h₁, h₂⟩

variable {ρ₁ ρ₂} in
/-- **Binary direct-sum formula for `γ`**: `γ(G, V₁ ⊕ V₂) = max (γ(G, V₁)) (γ(G, V₂))`. -/
theorem gammaDeg_prod (h₁ : IsZeroSeparated ρ₁) (h₂ : IsZeroSeparated ρ₂) :
    gammaDeg (ρ₁.prod ρ₂) = max (gammaDeg ρ₁) (gammaDeg ρ₂) := by
  have h12 := isZeroSeparated_prod h₁ h₂
  refine le_antisymm (gammaDeg_le_of_forall_le (ρ₁.prod ρ₂) fun ⟨v₁, v₂⟩ hv ↦
    (eq_or_ne v₁ 0).elim
      (fun h1 ↦ let ⟨_, hB⟩ := h₂; let ⟨d, hd, _, hs⟩ := hB v₂ fun h2 ↦ hv (Prod.ext h1 h2)
        (sepDeg_le_of_intertwiningMap (IntertwiningMap.snd R ρ₁ ρ₂) (v := (v₁, v₂))
          ⟨d, hd, hs⟩).trans ((sepDeg_le_gammaDeg h₂ v₂).trans (le_max_right _ _)))
      (fun h1 ↦ let ⟨_, hB⟩ := h₁; let ⟨d, hd, _, hs⟩ := hB v₁ h1
        (sepDeg_le_of_intertwiningMap (IntertwiningMap.fst R ρ₁ ρ₂) (v := (v₁, v₂))
          ⟨d, hd, hs⟩).trans ((sepDeg_le_gammaDeg h₁ v₁).trans (le_max_left _ _)))) <| max_le
    (gammaDeg_le_of_forall_le ρ₁ fun v₁ _ ↦ by
      rw [← sepDeg_prod_inl ρ₁ ρ₂ v₁]; exact sepDeg_le_gammaDeg h12 (v₁, 0))
    (gammaDeg_le_of_forall_le ρ₂ fun v₂ _ ↦ by
      rw [← sepDeg_prod_inr ρ₁ ρ₂ v₂]; exact sepDeg_le_gammaDeg h12 (0, v₂))

end DirectSumProd

/-- **Binary direct-sum formula for `δ`**: for a finite group over a field,
`δ(G, V₁ ⊕ V₂) = max (δ(G, V₁)) (δ(G, V₂))`. -/
theorem reductivityDeg_prod {K G V₁ V₂ : Type*} [Field K] [Group G] [Finite G]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂) :
    reductivityDeg (ρ₁.prod ρ₂) = max (reductivityDeg ρ₁) (reductivityDeg ρ₂) := by
  have hmem : ∀ v : V₁ × V₂, v ∈ (ρ₁.prod ρ₂).invariants ↔
      v.1 ∈ ρ₁.invariants ∧ v.2 ∈ ρ₂.invariants := fun _ ↦ by
    simp only [mem_invariants, Prod.ext_iff, prod_apply_apply, forall_and]
  refine le_antisymm (reductivityDeg_le_of_forall_le (ρ₁.prod ρ₂) fun ⟨v₁, v₂⟩ hv hne ↦
    let ⟨hv₁, hv₂⟩ := (hmem (v₁, v₂)).1 hv
    (eq_or_ne v₁ 0).elim
      (fun h1 ↦ (sepDeg_le_of_intertwiningMap (IntertwiningMap.snd K ρ₁ ρ₂) (v := (v₁, v₂))
        (let ⟨d, hd, _, hs⟩ := exists_hasHomogeneousInvariantSeparating_of_ne_zero ρ₂ fun h2 ↦
          hne (Prod.ext h1 h2); ⟨d, hd, hs⟩)).trans
          ((sepDeg_le_reductivityDeg ρ₂ hv₂).trans (le_max_right _ _)))
      (fun h1 ↦ (sepDeg_le_of_intertwiningMap (IntertwiningMap.fst K ρ₁ ρ₂) (v := (v₁, v₂))
        (let ⟨d, hd, _, hs⟩ := exists_hasHomogeneousInvariantSeparating_of_ne_zero ρ₁ h1
        ⟨d, hd, hs⟩)).trans
          ((sepDeg_le_reductivityDeg ρ₁ hv₁).trans (le_max_left _ _)))) <| max_le
    (reductivityDeg_le_of_forall_le ρ₁ fun v₁ hv₁ _ ↦ by
      rw [← sepDeg_prod_inl ρ₁ ρ₂ v₁]
      exact sepDeg_le_reductivityDeg (ρ₁.prod ρ₂) ((hmem (v₁, 0)).2 ⟨hv₁, zero_mem _⟩))
    (reductivityDeg_le_of_forall_le ρ₂ fun v₂ hv₂ _ ↦ by
      rw [← sepDeg_prod_inr ρ₁ ρ₂ v₂]
      exact sepDeg_le_reductivityDeg (ρ₁.prod ρ₂) ((hmem (0, v₂)).2 ⟨zero_mem _, hv₂⟩))

section DirectSumPi

variable {R G ι : Type*} [CommSemiring R] [Group G] {V : ι → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)] (ρ : ∀ i, Representation R G (V i))

private theorem isIntertwiningMap_proj (i : ι) :
    IsIntertwiningMap (_root_.Representation.pi ρ) (ρ i) (LinearMap.proj i) :=
  ⟨fun g x ↦ _root_.Representation.pi_apply ρ g x i⟩

private theorem isIntertwiningMap_single [DecidableEq ι] (i : ι) :
    IsIntertwiningMap (ρ i) (_root_.Representation.pi ρ) (LinearMap.single R V i) :=
  ⟨fun g v ↦ funext fun j ↦ by
    rw [_root_.Representation.pi_apply]
    rcases eq_or_ne j i with rfl | hji <;> simp [Pi.single_eq_of_ne, *]⟩

@[simp] theorem sepDeg_pi_single [DecidableEq ι] (i : ι) (v : V i) :
    sepDeg (_root_.Representation.pi ρ) (Pi.single i v) = sepDeg (ρ i) v :=
  sepDeg_of_retract (isIntertwiningMap_single ρ i) (isIntertwiningMap_proj ρ i) (by simp)

/-- A finite product representation is zero-separated iff every factor is. -/
theorem isZeroSeparated_pi_iff [Finite ι] :
    IsZeroSeparated (_root_.Representation.pi ρ) ↔ ∀ i, IsZeroSeparated (ρ i) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun h i ↦ isZeroSeparated_of_isIntertwiningMap_injective (isIntertwiningMap_single ρ i)
      (fun _ _ hab ↦ by simpa using congrFun hab i) h, fun h ↦ ?_⟩
  choose B hB using h
  refine ⟨Finset.univ.sup B, fun x hx ↦ let ⟨i, hi⟩ := Function.ne_iff.1 hx
    let ⟨d, hd, hdB, hs⟩ := hB i (x i) hi
    ⟨d, hd, hdB.trans (Finset.le_sup (Finset.mem_univ i)),
      hasHomogeneousInvariantSeparating_of_isIntertwiningMap (isIntertwiningMap_proj ρ i) hs⟩⟩

variable {ρ} in
/-- A finite product of zero-separated representations is zero-separated. -/
theorem isZeroSeparated_pi [Finite ι] (h : ∀ i, IsZeroSeparated (ρ i)) :
    IsZeroSeparated (_root_.Representation.pi ρ) := (isZeroSeparated_pi_iff ρ).2 h

variable {ρ} in
/-- **Finite direct-sum formula for `γ`**: `γ(G, ∏ᵢ Vᵢ) = supᵢ γ(G, Vᵢ)`. -/
theorem gammaDeg_pi [Fintype ι] (h : ∀ i, IsZeroSeparated (ρ i)) :
    gammaDeg (_root_.Representation.pi ρ) = Finset.univ.sup fun i ↦ gammaDeg (ρ i) := by
  classical
  have hpi := isZeroSeparated_pi h
  refine le_antisymm (gammaDeg_le_of_forall_le (_root_.Representation.pi ρ) fun x hx ↦
    let ⟨i, hi⟩ := Function.ne_iff.1 hx; let ⟨_, hB⟩ := h i; let ⟨d, hd, _, hs⟩ := hB (x i) hi
    (sepDeg_le_of_isIntertwiningMap (isIntertwiningMap_proj ρ i) ⟨d, hd, hs⟩).trans
      ((sepDeg_le_gammaDeg (h i) (x i)).trans
        (Finset.le_sup (f := fun j ↦ gammaDeg (ρ j)) (Finset.mem_univ i))))
    (Finset.sup_le fun i _ ↦ gammaDeg_le_of_forall_le (ρ i) fun v _ ↦ by
      rw [← sepDeg_pi_single ρ i v]; exact sepDeg_le_gammaDeg hpi (Pi.single i v))

end DirectSumPi

/-- **Finite direct-sum formula for `δ`**: for a finite group over a field,
`δ(G, ∏ᵢ Vᵢ) = supᵢ δ(G, Vᵢ)`. -/
theorem reductivityDeg_pi {K G ι : Type*} [Field K] [Group G] [Finite G] [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (ρ : ∀ i, Representation K G (V i)) :
    reductivityDeg (_root_.Representation.pi ρ) = Finset.univ.sup fun i ↦ reductivityDeg (ρ i) := by
  classical
  refine le_antisymm (reductivityDeg_le_of_forall_le (_root_.Representation.pi ρ) fun x hx hne ↦
    let ⟨i, hi⟩ := Function.ne_iff.1 hne
    (sepDeg_le_of_isIntertwiningMap (isIntertwiningMap_proj ρ i)
      (let ⟨d, hd, _, hs⟩ := exists_hasHomogeneousInvariantSeparating_of_ne_zero (ρ i) hi
      ⟨d, hd, hs⟩)).trans
      ((sepDeg_le_reductivityDeg (ρ i) ((mem_invariants_pi_iff ρ).1 hx i)).trans
        (Finset.le_sup (f := fun j ↦ reductivityDeg (ρ j)) (Finset.mem_univ i))))
    (Finset.sup_le fun i _ ↦ reductivityDeg_le_of_forall_le (ρ i) fun v hv _ ↦ by
      rw [← sepDeg_pi_single ρ i v]
      exact sepDeg_le_reductivityDeg (_root_.Representation.pi ρ)
        ((mem_invariants_pi_iff ρ).2 fun j ↦ by
          rcases eq_or_ne j i with rfl | hji <;> simp [Pi.single_eq_of_ne, *]))

/-! ### 8. Coordinate bridge to `MvPolynomial` -/

section MvPolynomialBridge

variable {R G V ι : Type*} [CommSemiring R] [Group G] [AddCommMonoid V] [Module R V]
  (ρ : Representation R G V) [Finite ι] [DecidableEq ι] (b : Module.Basis ι R V)

/-- Algebra endomorphism of `MvPolynomial ι R` obtained by conjugating
`SymmetricAlgebra.map R (ρ.dual g)` along `SymmetricAlgebra.equivMvPolynomial b.dualBasis`. -/
noncomputable def repPolyAction (g : G) : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
  ((SymmetricAlgebra.equivMvPolynomial b.dualBasis).toAlgHom.comp
    (SymmetricAlgebra.map R (ρ.dual g))).comp
    (SymmetricAlgebra.equivMvPolynomial b.dualBasis).symm.toAlgHom

theorem repPolyAction_def (g : G) (f : MvPolynomial ι R) :
    repPolyAction ρ b g f = SymmetricAlgebra.equivMvPolynomial b.dualBasis
      (ρ.dual.symmetricAlgebra g ((SymmetricAlgebra.equivMvPolynomial b.dualBasis).symm f)) := by
  simp [repPolyAction, symmetricAlgebra_apply]

/-- `repPolyAction` intertwines `equivMvPolynomial` with `ρ.dual.symmetricAlgebra`. -/
theorem repPolyAction_equivMvPolynomial (g : G) (p : SymmetricAlgebra R (Module.Dual R V)) :
    repPolyAction ρ b g (SymmetricAlgebra.equivMvPolynomial b.dualBasis p) =
      SymmetricAlgebra.equivMvPolynomial b.dualBasis (ρ.dual.symmetricAlgebra g p) := by
  simp [repPolyAction_def]

/-- Value of `repPolyAction b g` on a coordinate indeterminate `MvPolynomial.X i`. -/
theorem repPolyAction_X (g : G) (i : ι) : repPolyAction ρ b g (MvPolynomial.X i) =
    b.dualBasis.constr R MvPolynomial.X (ρ.dual g (b.dualBasis i)) := by
  rw [repPolyAction_def, (SymmetricAlgebra.equivMvPolynomial b.dualBasis).symm_apply_eq.2
    (SymmetricAlgebra.equivMvPolynomial_ι_apply b.dualBasis i).symm,
    symmetricAlgebra_ι, SymmetricAlgebra.equivMvPolynomial_ι]

@[simp] theorem repPolyAction_one (f : MvPolynomial ι R) : repPolyAction ρ b 1 f = f := by
  simp [repPolyAction_def]

@[simp] theorem repPolyAction_mul (g h : G) (f : MvPolynomial ι R) :
    repPolyAction ρ b (g * h) f = repPolyAction ρ b g (repPolyAction ρ b h f) := by
  simp [repPolyAction_def, map_mul]

/-- Evaluating `repPolyAction ρ b g f` at `b.equivFun v` equals evaluating `f` at
`b.equivFun (ρ g⁻¹ v)`. -/
theorem eval_repPolyAction (g : G) (v : V) (f : MvPolynomial ι R) :
    MvPolynomial.eval (b.equivFun v) (repPolyAction ρ b g f) =
      MvPolynomial.eval (b.equivFun (ρ g⁻¹ v)) f := by
  rw [← (SymmetricAlgebra.equivMvPolynomial b.dualBasis).apply_symm_apply f,
    repPolyAction_equivMvPolynomial, ← b.lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis,
    ρ.lift_eval_symmetricAlgebra_dual g v, b.lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis]

/-- The induced polynomial action preserves total homogeneity of every degree. -/
theorem isHomogeneous_repPolyAction_iff (g : G) (d : ℕ) (f : MvPolynomial ι R) :
    MvPolynomial.IsHomogeneous (repPolyAction ρ b g f) d ↔ MvPolynomial.IsHomogeneous f d := by
  let e := SymmetricAlgebra.equivMvPolynomial b.dualBasis
  rw [← e.apply_symm_apply f, repPolyAction_equivMvPolynomial,
    SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff,
    SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff]
  exact ⟨fun h ↦ (show ρ.dual.symmetricAlgebra g⁻¹ (ρ.dual.symmetricAlgebra g (e.symm f)) =
      e.symm f by rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]) ▸
      ρ.dual.symmetricAlgebra_mem_homogeneousSubmodule g⁻¹ h,
    ρ.dual.symmetricAlgebra_mem_homogeneousSubmodule g⟩

/-- **Coordinate characterization of zero-separation**: in a finite basis `b`, `v` is separated
from zero in degree `d` iff some degree-`d` homogeneous invariant in `MvPolynomial ι R` does not
vanish at `b.equivFun v`. -/
theorem hasHomogeneousInvariantSeparating_iff_mvPolynomial (d : ℕ) (v : V) :
    HasHomogeneousInvariantSeparating ρ d v ↔
      ∃ f : MvPolynomial ι R, MvPolynomial.IsHomogeneous f d ∧
        (∀ g : G, repPolyAction ρ b g f = f) ∧ MvPolynomial.eval (b.equivFun v) f ≠ 0 := by
  let e := SymmetricAlgebra.equivMvPolynomial b.dualBasis
  exact ⟨fun ⟨p, hpG, hpd, hpne⟩ ↦ ⟨e p,
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R _ b.dualBasis d p).2 hpd,
      fun g ↦ by rw [repPolyAction_equivMvPolynomial,
        (ρ.dual.mem_symmetricAlgebraInvariants p).1 hpG g],
      by rwa [← b.lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis]⟩,
    fun ⟨f, hfd, hfG, hfne⟩ ↦ ⟨e.symm f,
      (mem_symmetricAlgebraInvariants _ _).2 fun g ↦ e.injective <| by
        rw [← repPolyAction_equivMvPolynomial, e.apply_symm_apply, hfG g],
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R _ b.dualBasis d _).1
        ((e.apply_symm_apply f).symm ▸ hfd),
      by rwa [b.lift_eval_apply_eq_eval_equivMvPolynomial_dualBasis, e.apply_symm_apply]⟩⟩

end MvPolynomialBridge

/-- Explicit matrix-column expansion of `repPolyAction ρ b g (MvPolynomial.X i)`. -/
theorem repPolyAction_X_eq_sum {R G V ι : Type*} [CommSemiring R] [Group G] [AddCommMonoid V]
    [Module R V] [Fintype ι] [DecidableEq ι] (ρ : Representation R G V) (b : Module.Basis ι R V)
    (g : G) (i : ι) : repPolyAction ρ b g (MvPolynomial.X i) =
    ∑ j : ι, b.equivFun (ρ g⁻¹ (b j)) i • MvPolynomial.X j := by
  rw [repPolyAction_X, Module.Basis.constr_apply_fintype]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [Module.Basis.dualBasis_repr, dual_apply, Module.Dual.transpose_apply,
      Module.Basis.equivFun_apply]

/-! ### 9. Non-vacuity and non-tautology witnesses on `[Nontrivial]` carriers -/

section Witnesses

/-- Scalar action of `ℚˣ` on `ℚ`: negative witness for `IsZeroSeparated`. -/
private def unitScalarRep : Representation ℚ ℚˣ ℚ where
  toFun g := (g : ℚ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_comm]

private theorem unitScalarRep_apply (g : ℚˣ) (x : ℚ) : unitScalarRep g x = (g : ℚ) * x := rfl

/-- Negative witness on `ℚ`: no positive-degree invariant separates `1`. -/
private theorem unitScalarRep_witness :
    (∀ d, 0 < d → ¬ HasHomogeneousInvariantSeparating unitScalarRep d 1) ∧
      ¬ IsZeroSeparated unitScalarRep ∧ sepDeg unitScalarRep (1 : ℚ) = 0 := by
  have hnot : ∀ d, 0 < d → ¬ HasHomogeneousInvariantSeparating unitScalarRep d (1 : ℚ) := by
    rintro d hd ⟨f, hfG, hfd, hfne⟩
    let g : ℚˣ := (Units.mk0 (2 : ℚ) two_ne_zero)⁻¹
    have hev := unitScalarRep.lift_eval_symmetricAlgebra_dual g (1 : ℚ) f
    rw [(unitScalarRep.dual.mem_symmetricAlgebraInvariants f).1 hfG g,
      show unitScalarRep g⁻¹ (1 : ℚ) = (2 : ℚ) • (1 : ℚ) by simp [g, unitScalarRep_apply],
      map_smul, lift_smul_of_mem_homogeneousSubmodule (hp := hfd), smul_eq_mul] at hev
    have hpow : (1 : ℚ) < (2 : ℚ) ^ d := by
      simpa [one_pow] using pow_lt_pow_left₀ (one_lt_two (α := ℚ)) zero_le_one hd.ne'
    exact (mul_eq_zero.1 (by linarith : ((2 : ℚ) ^ d - 1) * _ = 0)).elim
      (fun h ↦ hpow.ne' (sub_eq_zero.1 h)) hfne
  exact ⟨hnot, fun ⟨_, hB⟩ ↦ let ⟨d, hd, _, hs⟩ := hB 1 one_ne_zero; hnot d hd hs,
    sepDeg_eq_zero_of_forall_not unitScalarRep hnot⟩

/-- The sign representation of `ℤˣ` (order `2`) on `ℚ`. -/
private def signRep : Representation ℚ ℤˣ ℚ where
  toFun g := ((g : ℤ) : ℚ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_comm]

private theorem signRep_apply (g : ℤˣ) (x : ℚ) : signRep g x = ((g : ℤ) : ℚ) * x := rfl

/-- Positive witness on `ℚ`: `IsZeroSeparated`, `γ = 2`, `δ = 0`, `dualInvariantsVanishing = ⊤`. -/
private theorem signRep_witness : IsZeroSeparated signRep ∧ gammaDeg signRep = 2 ∧
    reductivityDeg signRep = 0 ∧ dualInvariantsVanishing signRep = ⊤ := by
  have hvan : dualInvariantsVanishing signRep = ⊤ := eq_top_iff.2 fun x _ ↦
    (mem_dualInvariantsVanishing_iff _).2 fun φ hφ ↦ by
      have h := TauCeti.Representation.apply_of_mem_invariants_dual hφ (-1 : ℤˣ) x
      simp only [signRep_apply, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul, map_neg] at h; linarith
  have h2 : ∀ {x : ℚ}, x ≠ 0 → HasHomogeneousInvariantSeparating signRep 2 x := fun {x} hx ↦
    ⟨orbitNormSym signRep LinearMap.id,
      orbitNormSym_mem_symmetricAlgebraInvariants signRep LinearMap.id,
      by simpa [show Fintype.card ℤˣ = 2 by decide] using
        orbitNormSym_mem_homogeneousSubmodule signRep LinearMap.id,
      by rw [lift_eval_orbitNormSym signRep LinearMap.id x]
         exact Finset.prod_ne_zero_iff.2 fun g _ ↦
           mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero g⁻¹)) hx⟩
  have hsep : IsZeroSeparated signRep := ⟨2, fun _ hx ↦ ⟨2, two_pos, le_rfl, h2 hx⟩⟩
  have hdeg : ∀ {x : ℚ}, x ≠ 0 → sepDeg signRep x = 2 := fun hx ↦
    le_antisymm (sepDeg_le_of_hasHomogeneousInvariantSeparating signRep two_pos (h2 hx))
      (le_sepDeg_of_forall_not signRep ⟨2, two_pos, h2 hx⟩ fun d hd hdlt ↦ by
        obtain rfl : d = 1 := by omega
        rw [hasHomogeneousInvariantSeparating_one_iff signRep, hvan]; simp)
  exact ⟨hsep, le_antisymm (gammaDeg_le_of_forall_le signRep fun _ hx ↦ (hdeg hx).le)
      (hdeg one_ne_zero ▸ sepDeg_le_gammaDeg hsep (1 : ℚ)),
    reductivityDeg_eq_zero_of_invariants_eq_bot signRep ((Submodule.eq_bot_iff _).2 fun x hx ↦ by
      have h := (mem_invariants _ _).1 hx (-1 : ℤˣ)
      simp [signRep_apply] at h; linarith), hvan⟩

/-- On `_root_.Representation.trivial ℚ ℤˣ ℚ`, `dualInvariantsVanishing = ⊥` and `δ = 1`. -/
private theorem trivialRep_witness :
    dualInvariantsVanishing (_root_.Representation.trivial ℚ ℤˣ ℚ) = ⊥ ∧
      reductivityDeg (_root_.Representation.trivial ℚ ℤˣ ℚ) = 1 := by
  have hbot : dualInvariantsVanishing (_root_.Representation.trivial ℚ ℤˣ ℚ) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun _ hx ↦ by
      simpa using (mem_dualInvariantsVanishing_iff _).1 hx (LinearMap.id : Module.Dual ℚ ℚ)
        (TauCeti.Representation.mem_invariants_dual_iff.2 fun _ _ ↦ rfl)
  exact ⟨hbot, (reductivityDeg_eq_one_iff _).2
    ⟨by rw [invariants_eq_top]; exact top_ne_bot, by simp [hbot]⟩⟩

/-- Unipotent shear of `Multiplicative (ZMod 2)` on `ZMod 2 × ZMod 2`, realizing `δ = 2 = |G|`. -/
private def shearZModTwoRep : Representation (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2)
    where
  toFun g := { toFun := fun v ↦ (v.1 + Multiplicative.toAdd g * v.2, v.2)
               map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext (by dsimp; ring) rfl
               map_smul' := fun _ ⟨_, _⟩ ↦ Prod.ext (by dsimp; ring) rfl }
  map_one' := LinearMap.ext fun ⟨_, _⟩ ↦ by simp
  map_mul' g h := LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext (by
    change x + Multiplicative.toAdd (g * h) * y =
      x + Multiplicative.toAdd h * y + Multiplicative.toAdd g * y
    rw [toAdd_mul]; ring) rfl

private theorem shearZModTwoRep_apply (g : Multiplicative (ZMod 2)) (v : ZMod 2 × ZMod 2) :
    shearZModTwoRep g v = (v.1 + Multiplicative.toAdd g * v.2, v.2) := rfl

/-- Modular witness on `ZMod 2 × ZMod 2`: `sepDeg (0, 1) = 1`, `sepDeg (1, 0) = δ = 2 = |G|`. -/
private theorem shearZModTwoRep_witness :
    ((1 : ZMod 2), (0 : ZMod 2)) ∈ dualInvariantsVanishing shearZModTwoRep ∧
      ((0 : ZMod 2), (1 : ZMod 2)) ∉ dualInvariantsVanishing shearZModTwoRep ∧
      sepDeg shearZModTwoRep ((0 : ZMod 2), (1 : ZMod 2)) = 1 ∧
      sepDeg shearZModTwoRep ((1 : ZMod 2), (0 : ZMod 2)) = 2 ∧
      reductivityDeg shearZModTwoRep = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set e₁ : ZMod 2 × ZMod 2 := (1, 0)
  have hinv : e₁ ∈ shearZModTwoRep.invariants :=
    (mem_invariants _ _).2 fun _ ↦ by simp [e₁, shearZModTwoRep_apply]
  have hvan : e₁ ∈ dualInvariantsVanishing shearZModTwoRep :=
    (mem_dualInvariantsVanishing_iff _).2 fun φ hφ ↦ by
      have h1 := TauCeti.Representation.apply_of_mem_invariants_dual hφ
        (Multiplicative.ofAdd (1 : ZMod 2)) (0, 1)
      simp only [shearZModTwoRep_apply, toAdd_ofAdd, one_mul, zero_add] at h1
      rw [show e₁ = (1, 1) - (0, 1) by ext <;> simp [e₁], map_sub, h1, sub_self]
  have hnvan : ((0 : ZMod 2), (1 : ZMod 2)) ∉ dualInvariantsVanishing shearZModTwoRep :=
    fun h ↦ one_ne_zero ((mem_dualInvariantsVanishing_iff _).1 h (LinearMap.snd _ _ _)
      (TauCeti.Representation.mem_invariants_dual_iff.2 fun _ _ ↦ rfl))
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have := one_le_sepDeg_of_mem_invariants shearZModTwoRep hinv
    (fun h ↦ one_ne_zero (congrArg Prod.fst h))
  have : sepDeg shearZModTwoRep e₁ ≠ 1 := fun h ↦
    ((sepDeg_eq_one_iff shearZModTwoRep _).1 h) hvan
  have := sepDeg_le_reductivityDeg shearZModTwoRep hinv
  have := (reductivityDeg_le_card shearZModTwoRep).trans (le_of_eq hcard)
  exact ⟨hvan, hnvan, (sepDeg_eq_one_iff shearZModTwoRep _).2 hnvan, by omega, by omega⟩

end Witnesses

end PaperLib.Representation
