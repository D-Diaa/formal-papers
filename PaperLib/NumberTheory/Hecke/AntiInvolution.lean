module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import TauCeti.NumberTheory.HeckeRing.Commutativity
public import TauCeti.NumberTheory.HeckeRing.Degree

import Mathlib.Tactic.Group
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv
import TauCeti.NumberTheory.HeckeRing.Normalizer

/-!
# Hecke Anti-Involutions, Opposite Ring Equivalences, and Group-Theoretic Collapse

For any diagonal Hecke pair `(H, Δ)` in a group `G` and any anti-involution
`ι : HeckeAntiInvolution Δ H` — without assuming that `ι` fixes double cosets — Shimura's
multiplication multiplicities reverse order (`HeckeAntiInvolution.multiplicity_bar`):
`m(g₁, g₂; d) = m(bar g₂, bar g₁; bar d)`. Reindexing finitely supported coefficients along the
induced involution on `HeckeCoset Δ H H` produces an involutive `R`-linear equivalence
`HeckeAntiInvolution.onHeckeRing` over any semiring `R` that reverses products of unit basis
elements, and over any commutative semiring `R` reverses general convolution products
(`HeckeAntiInvolution.onHeckeRing_mul`) and bundles into an involutive ring isomorphism
`HeckeAntiInvolution.toOppositeRingEquiv : 𝕋 Δ H R ≃+* (𝕋 Δ H R)ᵐᵒᵖ`.

When `Δ = K.toSubmonoid` for a subgroup `K ≥ H` commensurating `H` (`IsHeckeTriple.of_subgroup`),
group inversion `x ↦ x⁻¹` defines the canonical anti-involution `HeckeAntiInvolution.inv K H`, and
composing `LeftCosetModule.deg` with `(inv K H).onHeckeRing R` yields the right-coset degree
homomorphism `LeftCosetModule.degRight`. Finally, we establish the two canonical group-theoretic
collapse isomorphisms of Hecke rings over an arbitrary semiring `R`: the trivial pair
`HeckeCosetModule.selfRingEquiv : 𝕋 H.toSubmonoid H R ≃+* R` and, for a normal subgroup
`H ⊴ G`, the quotient group-ring isomorphism
`HeckeCosetModule.monoidAlgebraQuotientRingEquiv : MonoidAlgebra R (G ⧸ H) ≃+* 𝕋 ⊤ H R`,
witnessed by concrete noncommuting and non-self-adjoint elements on `Equiv.Perm (Fin 3)`.

## Main declarations

* `HeckeAntiInvolution.onHeckeCoset_one`, `HeckeAntiInvolution.heckeCosetEquiv`,
  `HeckeAntiInvolution.multiplicity_bar`
* `HeckeAntiInvolution.onHeckeRing`, `HeckeAntiInvolution.onHeckeRing_mul`,
  `HeckeAntiInvolution.toOppositeRingEquiv`,
  `HeckeAntiInvolution.commute_iff_onHeckeRing_mul_eq`
* `IsHeckeTriple.of_subgroup`, `HeckeAntiInvolution.inv`, `LeftCosetModule.degRight`
* `IsHeckeTriple.instSelf`, `HeckeCoset.instUniqueSelf`, `HeckeCosetModule.selfRingEquiv`
* `IsHeckeTriple.instTopOfNormal`, `HeckeCoset.quotientGroupEquiv`,
  `HeckeCoset.degree_top_of_normal`, `HeckeCosetModule.monoidAlgebraQuotientRingEquiv`
* `HeckeCosetModule.exists_not_commute_perm_fin3`,
  `HeckeCosetModule.exists_inv_onHeckeRing_perm_fin3_witness`
-/

public section

open DoubleCoset Subgroup
open scoped Pointwise HeckeCosetModule

namespace HeckeAntiInvolution

section Multiplicity

variable {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G}
variable (ι : HeckeAntiInvolution Δ H)

/-- Every Hecke anti-involution fixes the identity double coset `1 = H 1 H`. -/
@[scoped simp, scoped grind =]
theorem onHeckeCoset_one [IsHeckeTriple Δ H H] :
    ι.onHeckeCoset (1 : HeckeCoset Δ H H) = 1 := by
  rw [HeckeCoset.one_def H, ι.onHeckeCoset_mk]
  exact congrArg (HeckeCoset.mk H H) (Subtype.ext (ι.bar_one Δ.one_mem))

/-- The involutive permutation of `HeckeCoset Δ H H` induced by `ι : HeckeAntiInvolution Δ H`. -/
noncomputable def heckeCosetEquiv [IsHeckeTriple Δ H H] :
    HeckeCoset Δ H H ≃ HeckeCoset Δ H H where
  toFun := ι.onHeckeCoset
  invFun := ι.onHeckeCoset
  left_inv := ι.onHeckeCoset_onHeckeCoset
  right_inv := ι.onHeckeCoset_onHeckeCoset

/-- The underlying function of `HeckeAntiInvolution.heckeCosetEquiv` is `ι.onHeckeCoset`. -/
theorem heckeCosetEquiv_def [IsHeckeTriple Δ H H] :
    ⇑ι.heckeCosetEquiv = ι.onHeckeCoset := (rfl)

/-- Applying `ι.heckeCosetEquiv` to a double coset `D` yields `ι.onHeckeCoset D`. -/
@[simp, grind =]
theorem heckeCosetEquiv_apply [IsHeckeTriple Δ H H] (D : HeckeCoset Δ H H) :
    ι.heckeCosetEquiv D = ι.onHeckeCoset D := (rfl)

/-- `ι.heckeCosetEquiv` is its own inverse equivalence. -/
@[simp]
theorem heckeCosetEquiv_symm [IsHeckeTriple Δ H H] :
    ι.heckeCosetEquiv.symm = ι.heckeCosetEquiv := (rfl)

private lemma out_mul_inv_mul_mem {g₁ g₂ d u : G} (hu : u ∈ H)
    (hmem : (u * g₂)⁻¹ * d ∈ doubleCoset g₁ (H : Set G) H) :
    ((((QuotientGroup.mk ⟨u, hu⟩ : DecompQuotient H H g₂).out : G)) * g₂)⁻¹ * d ∈
      doubleCoset g₁ (H : Set G) H := by
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul
    ((ConjAct.toConjAct g₂ • H).subgroupOf H) (⟨u, hu⟩ : H)
  have hout : (((QuotientGroup.mk ⟨u, hu⟩ : DecompQuotient H H g₂).out : G)) = u * n := by
    simpa [Subgroup.coe_mul] using congrArg (Subtype.val : H → G) hn
  obtain ⟨h₁, hh₁, h₂, hh₂, heq⟩ := mem_doubleCoset.mp hmem
  refine mem_doubleCoset.mpr ⟨g₂⁻¹ * (n : G)⁻¹ * g₂ * h₁,
    H.mul_mem (by simpa [mul_assoc] using H.inv_mem (conj_mem_of_stabilizer g₂ n)) hh₁,
    h₂, hh₂, ?_⟩
  rw [hout]
  calc (u * n * g₂)⁻¹ * d
      = (g₂⁻¹ * (n : G)⁻¹ * g₂) * ((u * g₂)⁻¹ * d) := by group
    _ = (g₂⁻¹ * (n : G)⁻¹ * g₂) * (h₁ * g₁ * h₂) := by rw [heq]
    _ = g₂⁻¹ * (n : G)⁻¹ * g₂ * h₁ * g₁ * h₂ := by group

private lemma bar_oneSided_mem_doubleCoset [IsHeckeTriple Δ H H]
    (g₁ g₂ d : Δ) {i : DecompQuotient H H (g₁ : G)}
    (hxΔ : ((i.out : G) * g₁)⁻¹ * (d : G) ∈ Δ)
    {u v : G} (hu : u ∈ H) (hv : v ∈ H)
    (hxeq : ((i.out : G) * g₁)⁻¹ * (d : G) = u * (g₂ : G) * v) :
    (ι.bar v (IsHeckeTriple.mem_of_mem_left (Δ := Δ) H hv) * ι.bar (g₂ : G) g₂.2)⁻¹ *
        ι.bar (d : G) d.2 ∈
      doubleCoset (ι.bar (g₁ : G) g₁.2) (H : Set G) H := by
  have houtΔ : ((i.out : H) : G) ∈ Δ := IsHeckeTriple.mem_of_mem_left (Δ := Δ) H (i.out : H).2
  have huΔ : u ∈ Δ := IsHeckeTriple.mem_of_mem_left (Δ := Δ) H hu
  have hvΔ : v ∈ Δ := IsHeckeTriple.mem_of_mem_left (Δ := Δ) H hv
  have houtg₁Δ : (i.out : G) * (g₁ : G) ∈ Δ := mul_mem houtΔ g₁.2
  have hug₂Δ : u * (g₂ : G) ∈ Δ := mul_mem huΔ g₂.2
  have hd : (d : G) = (i.out : G) * (g₁ : G) * (((i.out : G) * g₁)⁻¹ * (d : G)) := by group
  have hbar_x : ι.bar (((i.out : G) * g₁)⁻¹ * (d : G)) hxΔ =
      ι.bar v hvΔ * (ι.bar (g₂ : G) g₂.2 * ι.bar u huΔ) := by
    rw [ι.bar_congr hxeq hxΔ (mul_mem hug₂Δ hvΔ), ι.bar_mul hug₂Δ hvΔ, ι.bar_mul huΔ g₂.2]
  have hbar_d : ι.bar (d : G) d.2 =
      ι.bar (((i.out : G) * g₁)⁻¹ * (d : G)) hxΔ *
        (ι.bar (g₁ : G) g₁.2 * ι.bar (i.out : G) houtΔ) := by
    rw [ι.bar_congr hd d.2 (mul_mem houtg₁Δ hxΔ), ι.bar_mul houtg₁Δ hxΔ, ι.bar_mul houtΔ g₁.2]
  refine mem_doubleCoset.mpr ⟨ι.bar u huΔ, ι.bar_mem_H huΔ hu,
    ι.bar (i.out : G) houtΔ, ι.bar_mem_H houtΔ (i.out : H).2, ?_⟩
  rw [hbar_d, hbar_x]
  group

private lemma bar_diff_mem_of_bar_eq [IsHeckeTriple Δ H H] {x₁ x₂ : G}
    (hx₁ : x₁ ∈ Δ) (hx₂ : x₂ ∈ Δ) {g : Δ} {a₁ b₁ a₂ b₂ : G}
    (ha₁ : a₁ ∈ H) (hb₁ : b₁ ∈ H) (hb₂ : b₂ ∈ H)
    (hbar₁ : ι.bar x₁ hx₁ = a₁ * (g : G) * b₁)
    (hbar₂ : ι.bar x₂ hx₂ = a₂ * (g : G) * b₂)
    (hconj : (g : G)⁻¹ * (a₁⁻¹ * a₂) * (g : G) ∈ H) : x₂ * x₁⁻¹ ∈ H := by
  set m : G := (g : G)⁻¹ * (a₁⁻¹ * a₂) * (g : G) with hm
  have hx₂eq : ι.bar x₂ hx₂ = a₁ * (g : G) * (m * b₂) := by rw [hbar₂, hm]; group
  have ha₁Δ : a₁ ∈ Δ := IsHeckeTriple.mem_of_mem_left (Δ := Δ) H ha₁
  have hb₁Δ : b₁ ∈ Δ := IsHeckeTriple.mem_of_mem_left (Δ := Δ) H hb₁
  have hmb₂Δ : m * b₂ ∈ Δ := mul_mem (IsHeckeTriple.mem_of_mem_left (Δ := Δ) H hconj)
    (IsHeckeTriple.mem_of_mem_left (Δ := Δ) H hb₂)
  have ha₁gΔ : a₁ * (g : G) ∈ Δ := mul_mem ha₁Δ g.2
  have hx₁' : x₁ = ι.bar b₁ hb₁Δ * (ι.bar (g : G) g.2 * ι.bar a₁ ha₁Δ) := by
    have h := (ι.bar_bar hx₁ (ι.bar_mem_Δ x₁ hx₁)).symm
    rw [ι.bar_congr hbar₁ (ι.bar_mem_Δ x₁ hx₁) (mul_mem ha₁gΔ hb₁Δ),
      ι.bar_mul ha₁gΔ hb₁Δ, ι.bar_mul ha₁Δ g.2] at h
    exact h
  have hx₂' : x₂ = ι.bar (m * b₂) hmb₂Δ * (ι.bar (g : G) g.2 * ι.bar a₁ ha₁Δ) := by
    have h := (ι.bar_bar hx₂ (ι.bar_mem_Δ x₂ hx₂)).symm
    rw [ι.bar_congr hx₂eq (ι.bar_mem_Δ x₂ hx₂) (mul_mem ha₁gΔ hmb₂Δ),
      ι.bar_mul ha₁gΔ hmb₂Δ, ι.bar_mul ha₁Δ g.2] at h
    exact h
  have hcalc : x₂ * x₁⁻¹ = ι.bar (m * b₂) hmb₂Δ * (ι.bar b₁ hb₁Δ)⁻¹ := by
    rw [hx₁', hx₂']; group
  rw [hcalc]
  exact H.mul_mem (ι.bar_mem_H hmb₂Δ (H.mul_mem hconj hb₂))
    (H.inv_mem (ι.bar_mem_H hb₁Δ hb₁))

private noncomputable def barMultiplicityFwd [IsHeckeTriple Δ H H] (g₁ g₂ d : Δ)
    (p : {i : DecompQuotient H H (g₁ : G) |
      ((i.out : G) * g₁)⁻¹ * (d : G) ∈ doubleCoset (g₂ : G) (H : Set G) H}) :
    {j : DecompQuotient H H (ι.bar (g₂ : G) g₂.2) |
      ((j.out : G) * ι.bar (g₂ : G) g₂.2)⁻¹ * ι.bar (d : G) d.2 ∈
        doubleCoset (ι.bar (g₁ : G) g₁.2) (H : Set G) H} := by
  classical
  let hx : ∃ u ∈ H, ∃ v ∈ H, ((p.1.out : G) * g₁)⁻¹ * (d : G) = u * (g₂ : G) * v :=
    mem_doubleCoset.mp p.2
  let u := hx.choose
  have hu : u ∈ H := hx.choose_spec.1
  let v := hx.choose_spec.2.choose
  have hv : v ∈ H := hx.choose_spec.2.choose_spec.1
  have hxeq : ((p.1.out : G) * g₁)⁻¹ * (d : G) = u * (g₂ : G) * v :=
    hx.choose_spec.2.choose_spec.2
  have hvΔ : v ∈ Δ := IsHeckeTriple.mem_of_mem_left (Δ := Δ) H hv
  exact ⟨QuotientGroup.mk ⟨ι.bar v hvΔ, ι.bar_mem_H hvΔ hv⟩,
    out_mul_inv_mul_mem (ι.bar_mem_H hvΔ hv)
      (ι.bar_oneSided_mem_doubleCoset g₁ g₂ d
        (IsHeckeTriple.mem_of_mem_doubleCoset g₂.2 p.2) hu hv hxeq)⟩

private lemma barMultiplicityFwd_injective [IsHeckeTriple Δ H H] (g₁ g₂ d : Δ) :
    Function.Injective (ι.barMultiplicityFwd g₁ g₂ d) := by
  classical
  intro p₁ p₂ heq
  let hx₁ : ∃ u ∈ H, ∃ v ∈ H, ((p₁.1.out : G) * g₁)⁻¹ * (d : G) = u * (g₂ : G) * v :=
    mem_doubleCoset.mp p₁.2
  let hx₂ : ∃ u ∈ H, ∃ v ∈ H, ((p₂.1.out : G) * g₁)⁻¹ * (d : G) = u * (g₂ : G) * v :=
    mem_doubleCoset.mp p₂.2
  have hu₁ : hx₁.choose ∈ H := hx₁.choose_spec.1
  have hv₁ : hx₁.choose_spec.2.choose ∈ H := hx₁.choose_spec.2.choose_spec.1
  have hxeq₁ := hx₁.choose_spec.2.choose_spec.2
  have hu₂ : hx₂.choose ∈ H := hx₂.choose_spec.1
  have hv₂ : hx₂.choose_spec.2.choose ∈ H := hx₂.choose_spec.2.choose_spec.1
  have hxeq₂ := hx₂.choose_spec.2.choose_spec.2
  have hu₁Δ : hx₁.choose ∈ Δ := IsHeckeTriple.mem_of_mem_left (Δ := Δ) H hu₁
  have hv₁Δ : hx₁.choose_spec.2.choose ∈ Δ := IsHeckeTriple.mem_of_mem_left (Δ := Δ) H hv₁
  have hu₂Δ : hx₂.choose ∈ Δ := IsHeckeTriple.mem_of_mem_left (Δ := Δ) H hu₂
  have hv₂Δ : hx₂.choose_spec.2.choose ∈ Δ := IsHeckeTriple.mem_of_mem_left (Δ := Δ) H hv₂
  have hx₁Δ := IsHeckeTriple.mem_of_mem_doubleCoset g₂.2 p₁.2
  have hx₂Δ := IsHeckeTriple.mem_of_mem_doubleCoset g₂.2 p₂.2
  have hmk : (QuotientGroup.mk ⟨ι.bar hx₁.choose_spec.2.choose hv₁Δ, ι.bar_mem_H hv₁Δ hv₁⟩ :
        DecompQuotient H H (ι.bar (g₂ : G) g₂.2)) =
      QuotientGroup.mk ⟨ι.bar hx₂.choose_spec.2.choose hv₂Δ, ι.bar_mem_H hv₂Δ hv₂⟩ :=
    congrArg Subtype.val heq
  have hconj := conj_mem_of_mk_eq (ι.bar (g₂ : G) g₂.2) hmk
  have hbar₁ : ι.bar (((p₁.1.out : G) * g₁)⁻¹ * (d : G)) hx₁Δ =
      ι.bar hx₁.choose_spec.2.choose hv₁Δ * (ι.bar (g₂ : G) g₂.2) * ι.bar hx₁.choose hu₁Δ := by
    rw [ι.bar_congr hxeq₁ hx₁Δ (mul_mem (mul_mem hu₁Δ g₂.2) hv₁Δ),
      ι.bar_mul (mul_mem hu₁Δ g₂.2) hv₁Δ, ι.bar_mul hu₁Δ g₂.2, mul_assoc]
  have hbar₂ : ι.bar (((p₂.1.out : G) * g₁)⁻¹ * (d : G)) hx₂Δ =
      ι.bar hx₂.choose_spec.2.choose hv₂Δ * (ι.bar (g₂ : G) g₂.2) * ι.bar hx₂.choose hu₂Δ := by
    rw [ι.bar_congr hxeq₂ hx₂Δ (mul_mem (mul_mem hu₂Δ g₂.2) hv₂Δ),
      ι.bar_mul (mul_mem hu₂Δ g₂.2) hv₂Δ, ι.bar_mul hu₂Δ g₂.2, mul_assoc]
  have hdiff : (((p₂.1.out : G) * g₁)⁻¹ * (d : G)) *
      ((((p₁.1.out : G) * g₁)⁻¹ * (d : G)))⁻¹ ∈ H :=
    ι.bar_diff_mem_of_bar_eq hx₁Δ hx₂Δ (g := ⟨ι.bar (g₂ : G) g₂.2, ι.bar_mem_Δ _ _⟩)
      (ι.bar_mem_H hv₁Δ hv₁) (ι.bar_mem_H hu₁Δ hu₁) (ι.bar_mem_H hu₂Δ hu₂)
      hbar₁ hbar₂ hconj
  have hcoset : (((p₂.1.out : G) * g₁ : G) : G ⧸ H) = (((p₁.1.out : G) * g₁ : G) : G ⧸ H) := by
    rw [QuotientGroup.eq]
    have hcanc : (((p₂.1.out : G) * g₁)⁻¹ * (d : G)) *
        ((((p₁.1.out : G) * g₁)⁻¹ * (d : G)))⁻¹ =
        ((p₂.1.out : G) * g₁)⁻¹ * ((p₁.1.out : G) * g₁) := by group
    exact hcanc ▸ hdiff
  exact Subtype.ext (mk_out_mul_injective H H (g₁ : G) hcoset.symm)

private lemma multiplicity_le_bar [IsHeckeTriple Δ H H] (g₁ g₂ d : Δ) :
    multiplicity H H H (g₁ : G) (g₂ : G) (d : G) ≤
      multiplicity H H H
        (ι.bar (g₂ : G) g₂.2) (ι.bar (g₁ : G) g₁.2) (ι.bar (d : G) d.2) := by
  classical
  let b₂ : Δ := ⟨ι.bar (g₂ : G) g₂.2, ι.bar_mem_Δ _ _⟩
  let : Fintype (DecompQuotient H H (ι.bar (g₂ : G) g₂.2)) :=
    Subgroup.fintypeOfIndexNeZero
      (IsHeckeTriple.commensurable_conjAct_right (Δ := Δ) (H₁ := H) (H₂ := H) b₂).1.relIndex_ne_zero
  let : Finite {j : DecompQuotient H H (ι.bar (g₂ : G) g₂.2) |
      ((j.out : G) * ι.bar (g₂ : G) g₂.2)⁻¹ * ι.bar (d : G) d.2 ∈
        doubleCoset (ι.bar (g₁ : G) g₁.2) (H : Set G) H} := Subtype.finite
  rw [multiplicity_eq_card_filter, multiplicity_eq_card_filter]
  exact Nat.card_le_card_of_injective
    (ι.barMultiplicityFwd g₁ g₂ d) (ι.barMultiplicityFwd_injective g₁ g₂ d)

/-- Any Hecke anti-involution `ι : HeckeAntiInvolution Δ H` reverses Shimura's multiplication
multiplicities without any coset-fixing assumption:
`m(g₁, g₂; d) = m(bar g₂, bar g₁; bar d)` for all `g₁, g₂, d ∈ Δ`. -/
theorem multiplicity_bar [IsHeckeTriple Δ H H] (g₁ g₂ d : Δ) :
    multiplicity H H H (g₁ : G) (g₂ : G) (d : G) =
      multiplicity H H H
        (ι.bar (g₂ : G) g₂.2) (ι.bar (g₁ : G) g₁.2) (ι.bar (d : G) d.2) := by
  refine le_antisymm (ι.multiplicity_le_bar g₁ g₂ d) ?_
  have hrev := ι.multiplicity_le_bar
    ⟨ι.bar (g₂ : G) g₂.2, ι.bar_mem_Δ _ _⟩
    ⟨ι.bar (g₁ : G) g₁.2, ι.bar_mem_Δ _ _⟩
    ⟨ι.bar (d : G) d.2, ι.bar_mem_Δ _ _⟩
  simpa only [ι.bar_bar g₁.2, ι.bar_bar g₂.2, ι.bar_bar d.2] using hrev

end Multiplicity

section Semiring

variable {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G}
variable (ι : HeckeAntiInvolution Δ H)

private noncomputable def ofLinearEquiv (R : Type*) [Semiring R] :
    (HeckeCoset Δ H H →₀ R) ≃ₗ[R] 𝕋 Δ H R :=
  { HeckeCosetModule.of with
    map_add' f g := by ext D; simp [HeckeCosetModule.of_apply, HeckeCosetModule.add_apply]
    map_smul' r f := by ext D; simp [HeckeCosetModule.of_apply, HeckeCosetModule.smul_apply] }

/-- The `R`-linear involution of the Hecke ring `𝕋 Δ H R` induced by `ι : HeckeAntiInvolution Δ H`,
sending `single R D r ↦ single R (ι.onHeckeCoset D) r`. -/
noncomputable def onHeckeRing (R : Type*) [Semiring R] [IsHeckeTriple Δ H H] :
    𝕋 Δ H R ≃ₗ[R] 𝕋 Δ H R :=
  (ofLinearEquiv R).symm.trans ((Finsupp.domLCongr ι.heckeCosetEquiv).trans (ofLinearEquiv R))

/-- Defining equation for `HeckeAntiInvolution.onHeckeRing` via `Finsupp.domCongr`. -/
theorem onHeckeRing_def (R : Type*) [Semiring R] [IsHeckeTriple Δ H H] (f : 𝕋 Δ H R) :
    ι.onHeckeRing R f =
      HeckeCosetModule.of (Finsupp.domCongr ι.heckeCosetEquiv (HeckeCosetModule.of.symm f)) :=
  (rfl)

/-- Evaluating `ι.onHeckeRing R f` at a double coset `D` yields `f (ι.onHeckeCoset D)`. -/
@[simp, grind =]
theorem onHeckeRing_apply {R : Type*} [Semiring R] [IsHeckeTriple Δ H H]
    (f : 𝕋 Δ H R) (D : HeckeCoset Δ H H) :
    (ι.onHeckeRing R f) D = f (ι.onHeckeCoset D) := (rfl)

/-- `ι.onHeckeRing R` sends the single-coset basis element `single R D r` to
`single R (ι.onHeckeCoset D) r`. -/
@[simp]
theorem onHeckeRing_single {R : Type*} [Semiring R] [IsHeckeTriple Δ H H]
    (D : HeckeCoset Δ H H) (r : R) :
    ι.onHeckeRing R (HeckeCosetModule.single R D r) =
      HeckeCosetModule.single R (ι.onHeckeCoset D) r := by
  classical
  ext E
  rw [ι.onHeckeRing_apply, HeckeCosetModule.single_apply, HeckeCosetModule.single_apply]
  have heq : (D = ι.onHeckeCoset E) ↔ (ι.onHeckeCoset D = E) :=
    ⟨fun h ↦ by rw [h, ι.onHeckeCoset_onHeckeCoset],
     fun h ↦ by rw [← h, ι.onHeckeCoset_onHeckeCoset]⟩
  simp only [heq]

/-- `ι.onHeckeRing R` is an involution on `𝕋 Δ H R`. -/
@[simp]
theorem onHeckeRing_onHeckeRing {R : Type*} [Semiring R] [IsHeckeTriple Δ H H] (f : 𝕋 Δ H R) :
    ι.onHeckeRing R (ι.onHeckeRing R f) = f := by
  ext D
  rw [ι.onHeckeRing_apply, ι.onHeckeRing_apply, ι.onHeckeCoset_onHeckeCoset]

/-- The inverse linear equivalence of `ι.onHeckeRing R` is `ι.onHeckeRing R` itself. -/
@[simp]
theorem onHeckeRing_symm (R : Type*) [Semiring R] [IsHeckeTriple Δ H H] :
    (ι.onHeckeRing R).symm = ι.onHeckeRing R :=
  LinearEquiv.ext fun f ↦
    (LinearEquiv.symm_apply_eq (ι.onHeckeRing R)).mpr (ι.onHeckeRing_onHeckeRing f).symm

/-- `ι.onHeckeRing R` fixes the multiplicative identity `1 : 𝕋 Δ H R`. -/
@[simp]
theorem onHeckeRing_one {R : Type*} [Semiring R] [IsHeckeTriple Δ H H] :
    ι.onHeckeRing R (1 : 𝕋 Δ H R) = 1 := by
  rw [HeckeCosetModule.one_def, ι.onHeckeRing_single, ι.onHeckeCoset_one,
    ← HeckeCosetModule.one_def]

/-- Action of `onHeckeRing` on the convolution structure constants: `onHeckeRing` reverses the
order of the barred representatives. -/
theorem onHeckeRing_structureConstants {R : Type*} [Semiring R] [IsHeckeTriple Δ H H]
    (g₁ g₂ : Δ) :
    ι.onHeckeRing R (HeckeCosetModule.structureConstants R H H H g₁ g₂) =
      HeckeCosetModule.structureConstants R H H H
        ⟨ι.bar (g₂ : G) g₂.2, ι.bar_mem_Δ _ _⟩ ⟨ι.bar (g₁ : G) g₁.2, ι.bar_mem_Δ _ _⟩ := by
  ext E
  rw [ι.onHeckeRing_apply, HeckeCosetModule.structureConstants_apply,
    HeckeCosetModule.structureConstants_apply,
    ι.multiplicity_bar g₁ g₂ (ι.onHeckeCoset E).rep]
  congr 1
  refine DoubleCoset.multiplicity_doubleCoset_congr _ _ ?_
  have hmk : HeckeCoset.mk H H ⟨ι.bar (((ι.onHeckeCoset E).rep : Δ) : G)
      (ι.onHeckeCoset E).rep.2, ι.bar_mem_Δ _ _⟩ = E := by
    rw [← ι.onHeckeCoset_mk, HeckeCoset.mk_rep, ι.onHeckeCoset_onHeckeCoset]
  rw [← HeckeCoset.toSet_eq_doubleCoset_rep]
  exact HeckeCoset.mem_toSet_iff.mpr hmk

/-- Over any semiring `R`, `onHeckeRing` reverses multiplication on unit double-coset basis
elements. -/
theorem onHeckeRing_single_one_mul_single_one {R : Type*} [Semiring R] [IsHeckeTriple Δ H H]
    (D₁ D₂ : HeckeCoset Δ H H) :
    ι.onHeckeRing R (HeckeCosetModule.single R D₁ 1 * HeckeCosetModule.single R D₂ 1) =
      HeckeCosetModule.single R (ι.onHeckeCoset D₂) 1 *
        HeckeCosetModule.single R (ι.onHeckeCoset D₁) 1 := by
  rw [HeckeCosetModule.single_mul_single, one_smul, one_smul,
    ι.onHeckeRing_structureConstants D₁.rep D₂.rep,
    HeckeCosetModule.single_mul_single, one_smul, one_smul]
  set b₁ : Δ := ⟨ι.bar (D₁.rep : G) D₁.rep.2, ι.bar_mem_Δ _ _⟩
  set b₂ : Δ := ⟨ι.bar (D₂.rep : G) D₂.rep.2, ι.bar_mem_Δ _ _⟩
  have hb₁ : ι.onHeckeCoset D₁ = HeckeCoset.mk H H b₁ := by
    conv_lhs => rw [← HeckeCoset.mk_rep D₁, ι.onHeckeCoset_mk]
  have hb₂ : ι.onHeckeCoset D₂ = HeckeCoset.mk H H b₂ := by
    conv_lhs => rw [← HeckeCoset.mk_rep D₂, ι.onHeckeCoset_mk]
  have hrep₁ : (((ι.onHeckeCoset D₁).rep : Δ) : G) ∈ doubleCoset (b₁ : G) (H : Set G) H := by
    rw [hb₁]; exact HeckeCoset.rep_mk_mem_doubleCoset b₁
  have hrep₂ : (((ι.onHeckeCoset D₂).rep : Δ) : G) ∈ doubleCoset (b₂ : G) (H : Set G) H := by
    rw [hb₂]; exact HeckeCoset.rep_mk_mem_doubleCoset b₂
  ext E
  rw [HeckeCosetModule.structureConstants_apply, HeckeCosetModule.structureConstants_apply,
    DoubleCoset.multiplicity_doubleCoset_congr_second H H H _ _ hrep₁,
    ι.multiplicity_bar (ι.onHeckeCoset D₂).rep b₁ E.rep,
    DoubleCoset.multiplicity_doubleCoset_congr_second H H H _ _
      (ι.bar_mem_doubleCoset b₂.2 (ι.onHeckeCoset D₂).rep.2 hrep₂),
    ← ι.multiplicity_bar b₂ b₁ E.rep]

end Semiring

section CommSemiring

variable {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G}
variable (ι : HeckeAntiInvolution Δ H)

/-- Over a commutative semiring `R`, `onHeckeRing` is an anti-endomorphism of the Hecke ring:
`ι.onHeckeRing R (f * g) = ι.onHeckeRing R g * ι.onHeckeRing R f`. -/
theorem onHeckeRing_mul {R : Type*} [CommSemiring R] [IsHeckeTriple Δ H H]
    (f g : 𝕋 Δ H R) :
    ι.onHeckeRing R (f * g) = ι.onHeckeRing R g * ι.onHeckeRing R f := by
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd f₁ f₂ h₁ h₂ => rw [_root_.add_mul, map_add, map_add, h₁, h₂, _root_.mul_add]
  | hsingle D₁ a =>
    induction g using HeckeCosetModule.induction_linear with
    | h0 => simp
    | hadd g₁ g₂ h₁ h₂ => rw [_root_.mul_add, map_add, map_add, h₁, h₂, _root_.add_mul]
    | hsingle D₂ b =>
      have hsingle_mul : ∀ (E₁ E₂ : HeckeCoset Δ H H) (x y : R),
          HeckeCosetModule.single R E₁ x * HeckeCosetModule.single R E₂ y =
            x • y • (HeckeCosetModule.single R E₁ 1 * HeckeCosetModule.single R E₂ 1) := by
        intro E₁ E₂ x y
        rw [HeckeCosetModule.single_mul_single, HeckeCosetModule.single_mul_single,
          one_smul, one_smul]
      rw [hsingle_mul D₁ D₂ a b, map_smul, map_smul, ι.onHeckeRing_single_one_mul_single_one,
        ι.onHeckeRing_single, ι.onHeckeRing_single,
        hsingle_mul (ι.onHeckeCoset D₂) (ι.onHeckeCoset D₁) b a, smul_comm]

/-- Over a commutative semiring `R`, any `HeckeAntiInvolution Δ H` induces a canonical ring
isomorphism `𝕋 Δ H R ≃+* (𝕋 Δ H R)ᵐᵒᵖ` with the opposite ring via `f ↦ op (ι.onHeckeRing R f)`. -/
noncomputable def toOppositeRingEquiv (R : Type*) [CommSemiring R] [IsHeckeTriple Δ H H] :
    𝕋 Δ H R ≃+* (𝕋 Δ H R)ᵐᵒᵖ where
  toFun f := MulOpposite.op (ι.onHeckeRing R f)
  invFun x := ι.onHeckeRing R x.unop
  left_inv f := by simp
  right_inv x := by simp
  map_mul' f g := by rw [ι.onHeckeRing_mul, MulOpposite.op_mul]
  map_add' f g := by rw [map_add, MulOpposite.op_add]

/-- The underlying function of `ι.toOppositeRingEquiv R` is `MulOpposite.op ∘ ι.onHeckeRing R`. -/
theorem toOppositeRingEquiv_def (R : Type*) [CommSemiring R] [IsHeckeTriple Δ H H] :
    ⇑(ι.toOppositeRingEquiv R) = MulOpposite.op ∘ ι.onHeckeRing R := (rfl)

/-- Applying `ι.toOppositeRingEquiv R` to `f` yields `MulOpposite.op (ι.onHeckeRing R f)`. -/
@[simp, grind =]
theorem toOppositeRingEquiv_apply {R : Type*} [CommSemiring R] [IsHeckeTriple Δ H H]
    (f : 𝕋 Δ H R) :
    ι.toOppositeRingEquiv R f = MulOpposite.op (ι.onHeckeRing R f) := (rfl)

/-- Applying the inverse of `ι.toOppositeRingEquiv R` to `x` yields `ι.onHeckeRing R x.unop`. -/
@[simp, grind =]
theorem toOppositeRingEquiv_symm_apply {R : Type*} [CommSemiring R] [IsHeckeTriple Δ H H]
    (x : (𝕋 Δ H R)ᵐᵒᵖ) :
    (ι.toOppositeRingEquiv R).symm x = ι.onHeckeRing R x.unop := (rfl)

/-- Unwrapping `MulOpposite.op` after applying `ι.toOppositeRingEquiv R` to a single-coset basis
element `single R D r` yields `single R (ι.onHeckeCoset D) r`. -/
theorem unop_toOppositeRingEquiv_single {R : Type*} [CommSemiring R] [IsHeckeTriple Δ H H]
    (D : HeckeCoset Δ H H) (r : R) :
    (ι.toOppositeRingEquiv R (HeckeCosetModule.single R D r)).unop =
      HeckeCosetModule.single R (ι.onHeckeCoset D) r := by
  simp

/-- Self-adjoint commutation criterion: two `onHeckeRing`-fixed elements `f, g : 𝕋 Δ H R` commute
if and only if their product `f * g` is `onHeckeRing`-fixed. -/
theorem commute_iff_onHeckeRing_mul_eq {R : Type*} [CommSemiring R] [IsHeckeTriple Δ H H]
    {f g : 𝕋 Δ H R} (hf : ι.onHeckeRing R f = f) (hg : ι.onHeckeRing R g = g) :
    Commute f g ↔ ι.onHeckeRing R (f * g) = f * g := by
  rw [commute_iff_eq, ι.onHeckeRing_mul, hg, hf, eq_comm]

end CommSemiring

section Inversion

variable {G : Type*} [Group G]

/-- Group inversion `x ↦ x⁻¹` on a subgroup `K` defines a canonical `HeckeAntiInvolution` of
`(K.toSubmonoid, H)` for any subgroup `H ≤ G`. -/
def inv (K H : Subgroup G) : HeckeAntiInvolution K.toSubmonoid H :=
  ofAmbient
    { toFun g := MulOpposite.op g⁻¹
      map_one' := MulOpposite.unop_injective inv_one
      map_mul' a b := MulOpposite.unop_injective (mul_inv_rev a b) }
    inv_inv
    (fun _ hg ↦ H.inv_mem hg)
    (fun _ hg ↦ K.inv_mem hg)

/-- Evaluating the inversion anti-involution `HeckeAntiInvolution.inv K H` on `x ∈ K.toSubmonoid`
returns `x⁻¹`. -/
@[simp, grind =]
theorem inv_bar (K H : Subgroup G) (x : G) (hx : x ∈ K.toSubmonoid) :
    (inv K H).bar x hx = x⁻¹ := by
  dsimp only [inv]
  rw [ofAmbient_bar]
  rfl

/-- On double cosets, `HeckeAntiInvolution.inv K H` sends `H g H` to `H g⁻¹ H`. -/
theorem inv_onHeckeCoset_mk (K H : Subgroup G) [IsHeckeTriple K.toSubmonoid H H]
    (g : K.toSubmonoid) :
    (inv K H).onHeckeCoset (HeckeCoset.mk H H g) =
      HeckeCoset.mk H H ⟨(g : G)⁻¹, K.inv_mem g.2⟩ := by
  rw [onHeckeCoset_mk]
  exact congrArg (HeckeCoset.mk H H) (Subtype.ext (inv_bar K H (g : G) g.2))

end Inversion

end HeckeAntiInvolution

namespace IsHeckeTriple

variable {G : Type*} [Group G]

/-- Subgroups `H ≤ K ≤ G` with `K` contained in the commensurator of `H` form a diagonal Hecke
triple `(K.toSubmonoid, H, H)`. -/
theorem of_subgroup {H K : Subgroup G} (hHK : H ≤ K)
    (hcomm : K.toSubmonoid ≤ (Subgroup.Commensurable.commensurator H).toSubmonoid) :
    IsHeckeTriple K.toSubmonoid H H :=
  IsHeckeTriple.of_diagonal (fun _ hx ↦ hHK hx) hcomm

/-- Every subgroup `H ≤ G` forms a trivial diagonal Hecke triple `(H.toSubmonoid, H, H)`. -/
scoped instance instSelf (H : Subgroup G) : IsHeckeTriple H.toSubmonoid H H :=
  IsHeckeTriple.of_diagonal le_rfl fun g hg ↦ by
    change g ∈ Subgroup.Commensurable.commensurator H
    rw [Subgroup.Commensurable.commensurator_mem_iff]
    have hfix : MulAut.conj g • H = H := by
      ext x
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
      exact (Subgroup.mem_normalizer_iff''.mp (Subgroup.le_normalizer hg) x).symm
    rw [hfix]

/-- Every normal subgroup `H ⊴ G` forms a diagonal Hecke triple `(⊤, H, H)` with the full ambient
group `G`. -/
scoped instance instTopOfNormal (H : Subgroup G) [hN : H.Normal] :
    IsHeckeTriple (⊤ : Submonoid G) H H :=
  IsHeckeTriple.of_diagonal le_top fun g _ ↦ by
    change g ∈ Subgroup.Commensurable.commensurator H
    rw [Subgroup.Commensurable.commensurator_mem_iff]
    have hfix : MulAut.conj g • H = H := by
      ext x
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
      exact ⟨fun hx ↦ by simpa [mul_assoc] using hN.conj_mem _ hx g,
        fun hx ↦ by simpa [mul_assoc] using hN.conj_mem x hx g⁻¹⟩
    rw [hfix]

end IsHeckeTriple

namespace LeftCosetModule

variable {G : Type*} [Group G]

/-- The right-coset degree homomorphism `𝕋 K.toSubmonoid H R →+* R` for subgroups `H, K ≤ G`
forming a Hecke pair over a commutative semiring `R`, defined as `deg ∘ (inv K H).onHeckeRing R`. -/
noncomputable def degRight (K H : Subgroup G) (R : Type*) [CommSemiring R]
    [IsHeckeTriple K.toSubmonoid H H] : 𝕋 K.toSubmonoid H R →+* R where
  toFun f := deg K.toSubmonoid H R ((HeckeAntiInvolution.inv K H).onHeckeRing R f)
  map_one' := by rw [(HeckeAntiInvolution.inv K H).onHeckeRing_one, map_one]
  map_mul' f g := by
    rw [(HeckeAntiInvolution.inv K H).onHeckeRing_mul, map_mul, mul_comm]
  map_zero' := by rw [map_zero, map_zero]
  map_add' f g := by rw [map_add, map_add]

/-- Defining equation for `LeftCosetModule.degRight` as
`deg K.toSubmonoid H R ∘ (HeckeAntiInvolution.inv K H).onHeckeRing R`. -/
theorem degRight_def (K H : Subgroup G) (R : Type*) [CommSemiring R]
    [IsHeckeTriple K.toSubmonoid H H] :
    ⇑(degRight K H R) = deg K.toSubmonoid H R ∘ (HeckeAntiInvolution.inv K H).onHeckeRing R :=
  (rfl)

/-- Evaluating `LeftCosetModule.degRight K H R` at `f` applies `deg` to
`(HeckeAntiInvolution.inv K H).onHeckeRing R f`. -/
@[simp, grind =]
theorem degRight_apply (K H : Subgroup G) (R : Type*) [CommSemiring R]
    [IsHeckeTriple K.toSubmonoid H H] (f : 𝕋 K.toSubmonoid H R) :
    degRight K H R f = deg K.toSubmonoid H R ((HeckeAntiInvolution.inv K H).onHeckeRing R f) :=
  (rfl)

/-- On a basis element `single R (HeckeCoset.mk H H g) a`, `degRight` evaluates to the right-coset
count `[H : H ∩ g⁻¹ H g] • a`. -/
theorem degRight_single_mk (K H : Subgroup G) (R : Type*) [CommSemiring R]
    [IsHeckeTriple K.toSubmonoid H H] (g : K.toSubmonoid) (a : R) :
    degRight K H R (HeckeCosetModule.single R (HeckeCoset.mk H H g) a) =
      ((ConjAct.toConjAct (g : G)⁻¹ • H).relIndex H) • a := by
  rw [degRight_apply, (HeckeAntiInvolution.inv K H).onHeckeRing_single,
    HeckeAntiInvolution.inv_onHeckeCoset_mk, deg_single, HeckeCoset.degree_mk]

end LeftCosetModule

namespace HeckeCoset

variable {G : Type*} [Group G]

/-- The double-coset quotient `HeckeCoset H.toSubmonoid H H` of a subgroup `H` by itself consists
solely of the identity double coset `1`. -/
scoped instance instUniqueSelf (H : Subgroup G) : Unique (HeckeCoset H.toSubmonoid H H) where
  default := 1
  uniq D := by
    induction D using HeckeCoset.induction with
    | h g =>
      rw [HeckeCoset.one_def H]
      exact HeckeCoset.mk_eq_mk_of_mem
        (DoubleCoset.mem_doubleCoset.mpr ⟨(g : G), g.2, 1, H.one_mem, by group⟩)

/-- For a normal subgroup `H ⊴ G`, the quotient `G ⧸ H` maps bijectively onto the Hecke double-coset
quotient `HeckeCoset (⊤ : Submonoid G) H H` via `g H ↦ H g H`. -/
def quotientGroupEquiv (H : Subgroup G) [hN : H.Normal] :
    (G ⧸ H) ≃ HeckeCoset (⊤ : Submonoid G) H H where
  toFun := Quotient.lift (fun g : G ↦ HeckeCoset.mk H H ⟨g, Submonoid.mem_top g⟩) fun a b hab ↦ by
    have hmem : a⁻¹ * b ∈ H := QuotientGroup.eq.mp (Quotient.sound hab)
    exact (HeckeCoset.mk_eq_mk_of_mem
      (DoubleCoset.mem_doubleCoset.mpr ⟨1, H.one_mem, a⁻¹ * b, hmem, by group⟩)).symm
  invFun := Quotient.lift (fun g : (⊤ : Submonoid G) ↦ ((g : G) : G ⧸ H)) fun a b hab ↦ by
    have hmem : (a : G) ∈ doubleCoset (b : G) (H : Set G) H :=
      HeckeCoset.eq_iff.mp (Quotient.sound hab) ▸ DoubleCoset.mem_doubleCoset_self H H (a : G)
    obtain ⟨h₁, hh₁, h₂, hh₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hmem
    refine (QuotientGroup.eq.mpr ?_).symm
    have hrew : (b : G)⁻¹ * (a : G) = ((b : G)⁻¹ * h₁ * (b : G)) * h₂ := by
      rw [heq]; group
    rw [hrew]
    exact H.mul_mem (by simpa [mul_assoc] using hN.conj_mem h₁ hh₁ (b : G)⁻¹) hh₂
  left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  right_inv D := by induction D using HeckeCoset.induction with | h _ => rfl

/-- Applying `HeckeCoset.quotientGroupEquiv H` to a quotient class `g H` yields the double coset
`H g H`. -/
@[simp, grind =]
theorem quotientGroupEquiv_mk (H : Subgroup G) [H.Normal] (g : G) :
    quotientGroupEquiv H (g : G ⧸ H) = HeckeCoset.mk H H ⟨g, Submonoid.mem_top g⟩ := (rfl)

/-- Applying the inverse of `HeckeCoset.quotientGroupEquiv H` to a double coset `H g H` yields the
quotient class `g H`. -/
@[simp, grind =]
theorem quotientGroupEquiv_symm_mk (H : Subgroup G) [H.Normal] (g : (⊤ : Submonoid G)) :
    (quotientGroupEquiv H).symm (HeckeCoset.mk H H g) = ((g : G) : G ⧸ H) := (rfl)

/-- Every double coset of a normal subgroup `H ⊴ G` in `G` has degree `1`. -/
@[scoped simp]
theorem degree_top_of_normal (H : Subgroup G) [hN : H.Normal]
    (D : HeckeCoset (⊤ : Submonoid G) H H) : D.degree = 1 := by
  induction D using HeckeCoset.induction with
  | h g =>
    rw [HeckeCoset.degree_mk]
    have hfix : ConjAct.toConjAct (g : G) • H = H := by
      ext x
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
        ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct]
      exact ⟨fun hx ↦ by simpa [mul_assoc] using hN.conj_mem _ hx (g : G),
        fun hx ↦ by simpa [mul_assoc] using hN.conj_mem x hx (g : G)⁻¹⟩
    rw [hfix]
    simp

end HeckeCoset

namespace HeckeCosetModule

open scoped IsHeckeTriple HeckeCoset

section Collapse

variable {G : Type*} [Group G]

/-- For any subgroup `H ≤ G` and semiring `R`, the degree homomorphism `LeftCosetModule.deg`
is a ring isomorphism `𝕋 H.toSubmonoid H R ≃+* R` with inverse `r ↦ single R 1 r`. -/
noncomputable def selfRingEquiv (H : Subgroup G) (R : Type*) [Semiring R] :
    𝕋 H.toSubmonoid H R ≃+* R where
  toFun := LeftCosetModule.deg H.toSubmonoid H R
  invFun r := single R 1 r
  left_inv f := by
    have hf : f = single R 1 (f 1) := by
      classical
      ext D
      obtain rfl : D = 1 := Subsingleton.elim D 1
      simp [single_apply]
    dsimp only
    conv_lhs => rw [hf]
    rw [LeftCosetModule.deg_single, HeckeCoset.degree_one, one_smul, ← hf]
  right_inv r := by
    rw [LeftCosetModule.deg_single, HeckeCoset.degree_one, one_smul]
  map_mul' := map_mul (LeftCosetModule.deg H.toSubmonoid H R)
  map_add' := map_add (LeftCosetModule.deg H.toSubmonoid H R)

/-- The underlying function of `HeckeCosetModule.selfRingEquiv H R` is
`LeftCosetModule.deg H.toSubmonoid H R`. -/
theorem selfRingEquiv_def (H : Subgroup G) (R : Type*) [Semiring R] :
    ⇑(selfRingEquiv H R) = LeftCosetModule.deg H.toSubmonoid H R := (rfl)

/-- Applying `HeckeCosetModule.selfRingEquiv H R` to `f` computes its degree
`LeftCosetModule.deg H.toSubmonoid H R f`. -/
@[simp, grind =]
theorem selfRingEquiv_apply (H : Subgroup G) (R : Type*) [Semiring R]
    (f : 𝕋 H.toSubmonoid H R) :
    selfRingEquiv H R f = LeftCosetModule.deg H.toSubmonoid H R f := (rfl)

/-- Applying the inverse of `HeckeCosetModule.selfRingEquiv H R` to `r` yields `single R 1 r`. -/
@[simp, grind =]
theorem selfRingEquiv_symm_apply (H : Subgroup G) (R : Type*) [Semiring R] (r : R) :
    (selfRingEquiv H R).symm r = single R 1 r := (rfl)

private noncomputable def monoidAlgebraQuotientAddEquiv (H : Subgroup G) [H.Normal]
    (R : Type*) [Semiring R] :
    MonoidAlgebra R (G ⧸ H) ≃+ 𝕋 (⊤ : Submonoid G) H R :=
  MonoidAlgebra.coeffAddEquiv.trans
    ((Finsupp.domCongr (HeckeCoset.quotientGroupEquiv H)).trans
      (HeckeAntiInvolution.ofLinearEquiv (Δ := (⊤ : Submonoid G)) (H := H) R).toAddEquiv)

private lemma monoidAlgebraQuotientAddEquiv_single (H : Subgroup G) [H.Normal]
    (R : Type*) [Semiring R] (q : G ⧸ H) (r : R) :
    monoidAlgebraQuotientAddEquiv H R (MonoidAlgebra.single q r) =
      single R (HeckeCoset.quotientGroupEquiv H q) r := by
  classical
  ext D
  change Finsupp.domCongr (HeckeCoset.quotientGroupEquiv H)
      (MonoidAlgebra.single q r).coeff D = single R (HeckeCoset.quotientGroupEquiv H q) r D
  rw [MonoidAlgebra.coeff_single, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.mapDomain_single, Finsupp.single_apply, single_apply]

/-- For a normal subgroup `H ⊴ G` and any semiring `R`, linear extension along
`HeckeCoset.quotientGroupEquiv H` defines a canonical ring isomorphism
`MonoidAlgebra R (G ⧸ H) ≃+* 𝕋 (⊤ : Submonoid G) H R`. -/
noncomputable def monoidAlgebraQuotientRingEquiv (H : Subgroup G) [hN : H.Normal]
    (R : Type*) [Semiring R] :
    MonoidAlgebra R (G ⧸ H) ≃+* 𝕋 (⊤ : Submonoid G) H R :=
  { monoidAlgebraQuotientAddEquiv H R with
    map_mul' p₁ p₂ := by
      change monoidAlgebraQuotientAddEquiv H R (p₁ * p₂) =
        monoidAlgebraQuotientAddEquiv H R p₁ * monoidAlgebraQuotientAddEquiv H R p₂
      induction p₁ using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => rw [_root_.add_mul, map_add, map_add, h₁, h₂, _root_.add_mul]
      | single q₁ r₁ =>
        induction p₂ using MonoidAlgebra.induction_linear with
        | zero => simp
        | add y₁ y₂ h₁ h₂ => rw [_root_.mul_add, map_add, map_add, h₁, h₂, _root_.mul_add]
        | single q₂ r₂ =>
          refine Quotient.inductionOn₂' q₁ q₂ fun g₁ g₂ ↦ ?_
          change monoidAlgebraQuotientAddEquiv H R
              (MonoidAlgebra.single (g₁ : G ⧸ H) r₁ * MonoidAlgebra.single (g₂ : G ⧸ H) r₂) =
            monoidAlgebraQuotientAddEquiv H R (MonoidAlgebra.single (g₁ : G ⧸ H) r₁) *
              monoidAlgebraQuotientAddEquiv H R (MonoidAlgebra.single (g₂ : G ⧸ H) r₂)
          rw [MonoidAlgebra.single_mul_single, ← QuotientGroup.mk_mul,
            monoidAlgebraQuotientAddEquiv_single, monoidAlgebraQuotientAddEquiv_single,
            monoidAlgebraQuotientAddEquiv_single, HeckeCoset.quotientGroupEquiv_mk,
            HeckeCoset.quotientGroupEquiv_mk, HeckeCoset.quotientGroupEquiv_mk]
          have hg₁ : g₁ ∈ Subgroup.normalizer (H : Set G) :=
            Subgroup.mem_normalizer_iff.mpr fun h ↦
              ⟨fun hh ↦ hN.conj_mem h hh g₁,
               fun hh ↦ by
                 have h1 := hN.conj_mem (g₁ * h * g₁⁻¹) hh g₁⁻¹
                 have h2 : g₁⁻¹ * (g₁ * h * g₁⁻¹) * (g₁⁻¹)⁻¹ = h := by group
                 rwa [h2] at h1⟩
          have hnorm := single_mul_single_of_mem_normalizer (Δ := (⊤ : Submonoid G))
            (x := ⟨g₁, Submonoid.mem_top g₁⟩) (y := ⟨g₂, Submonoid.mem_top g₂⟩) R hg₁
          rw [single_mul_single, ← one_smul R (structureConstants R H H H _ _),
            ← one_smul R ((1 : R) • _), ← single_mul_single, hnorm, ← mul_smul, smul_single_one]
          rfl }

/-- Defining equation for `HeckeCosetModule.monoidAlgebraQuotientRingEquiv` via
`Finsupp.domCongr`. -/
theorem monoidAlgebraQuotientRingEquiv_def (H : Subgroup G) [H.Normal]
    (R : Type*) [Semiring R] (p : MonoidAlgebra R (G ⧸ H)) :
    monoidAlgebraQuotientRingEquiv H R p =
      HeckeCosetModule.of (Finsupp.domCongr (HeckeCoset.quotientGroupEquiv H) p.coeff) := (rfl)

/-- `HeckeCosetModule.monoidAlgebraQuotientRingEquiv H R` sends the basis element
`MonoidAlgebra.single q r` to `single R (HeckeCoset.quotientGroupEquiv H q) r`. -/
@[simp, grind =]
theorem monoidAlgebraQuotientRingEquiv_single (H : Subgroup G) [H.Normal]
    (R : Type*) [Semiring R] (q : G ⧸ H) (r : R) :
    monoidAlgebraQuotientRingEquiv H R (MonoidAlgebra.single q r) =
      single R (HeckeCoset.quotientGroupEquiv H q) r :=
  monoidAlgebraQuotientAddEquiv_single H R q r

/-- The inverse of `HeckeCosetModule.monoidAlgebraQuotientRingEquiv H R` sends `single R D r` to
`MonoidAlgebra.single ((HeckeCoset.quotientGroupEquiv H).symm D) r`. -/
@[simp, grind =]
theorem monoidAlgebraQuotientRingEquiv_symm_single (H : Subgroup G) [H.Normal]
    (R : Type*) [Semiring R] (D : HeckeCoset (⊤ : Submonoid G) H H) (r : R) :
    (monoidAlgebraQuotientRingEquiv H R).symm (single R D r) =
      MonoidAlgebra.single ((HeckeCoset.quotientGroupEquiv H).symm D) r := by
  apply (monoidAlgebraQuotientRingEquiv H R).injective
  rw [RingEquiv.apply_symm_apply, monoidAlgebraQuotientRingEquiv_single,
    Equiv.apply_symm_apply]

end Collapse

section Witnesses

private lemma mk_bot_top_injective {G : Type*} [Group G] {x y : G}
    (h : HeckeCoset.mk (⊥ : Subgroup G) ⊥ ⟨x, Submonoid.mem_top x⟩ =
      HeckeCoset.mk ⊥ ⊥ ⟨y, Submonoid.mem_top y⟩) : x = y := by
  have hq := congrArg (HeckeCoset.quotientGroupEquiv (⊥ : Subgroup G)).symm h
  rw [HeckeCoset.quotientGroupEquiv_symm_mk, HeckeCoset.quotientGroupEquiv_symm_mk,
    QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one] at hq
  exact hq

/-- Domain-authentic `[Nontrivial]` noncommutativity witness on `G = Equiv.Perm (Fin 3)` (`S₃`)
with `H = ⊥`: exhibits concrete elements `f, g : 𝕋 ⊤ ⊥ ℤ` that fail to commute even though
`HeckeAntiInvolution.inv ⊤ ⊥` is a Hecke anti-involution on `(⊤, ⊥)`. -/
theorem exists_not_commute_perm_fin3 :
    Nontrivial (𝕋 (⊤ : Submonoid (Equiv.Perm (Fin 3))) ⊥ ℤ) ∧
      ∃ f g : 𝕋 (⊤ : Submonoid (Equiv.Perm (Fin 3))) ⊥ ℤ, ¬ Commute f g := by
  classical
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let Dσ : HeckeCoset (⊤ : Submonoid (Equiv.Perm (Fin 3))) ⊥ ⊥ :=
    HeckeCoset.mk ⊥ ⊥ ⟨σ, Submonoid.mem_top σ⟩
  let Dτ : HeckeCoset (⊤ : Submonoid (Equiv.Perm (Fin 3))) ⊥ ⊥ :=
    HeckeCoset.mk ⊥ ⊥ ⟨τ, Submonoid.mem_top τ⟩
  have hστ_ne : σ * τ ≠ τ * σ := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    exact absurd h0 (by decide)
  refine ⟨⟨0, 1, fun h01 ↦ by
      have h := DFunLike.congr_fun h01 1
      simp [one_def] at h⟩,
    single ℤ Dσ 1, single ℤ Dτ 1, ?_⟩
  rw [commute_iff_eq]
  have hnorm : ∀ g : Equiv.Perm (Fin 3),
      g ∈ Subgroup.normalizer ((⊥ : Subgroup (Equiv.Perm (Fin 3))) : Set _) :=
    fun g ↦ Subgroup.mem_normalizer_iff.mpr fun h ↦ by simp
  rw [single_mul_single_of_mem_normalizer (Δ := (⊤ : Submonoid (Equiv.Perm (Fin 3)))) ℤ (hnorm σ),
    single_mul_single_of_mem_normalizer (Δ := (⊤ : Submonoid (Equiv.Perm (Fin 3)))) ℤ (hnorm τ)]
  intro heq
  have hval := DFunLike.congr_fun heq
    (HeckeCoset.mk ⊥ ⊥ (⟨σ, Submonoid.mem_top σ⟩ * ⟨τ, Submonoid.mem_top τ⟩))
  have hDne : HeckeCoset.mk (⊥ : Subgroup (Equiv.Perm (Fin 3))) ⊥ ⟨τ * σ, Submonoid.mem_top _⟩ ≠
      HeckeCoset.mk ⊥ ⊥ ⟨σ * τ, Submonoid.mem_top _⟩ :=
    fun h ↦ hστ_ne (mk_bot_top_injective h).symm
  simp [hDne] at hval

/-- Domain-authentic positive and negative self-adjointness witnesses for
`HeckeAntiInvolution.inv ⊤ ⊥` on `𝕋 (⊤ : Submonoid (Equiv.Perm (Fin 3))) ⊥ ℤ`: exhibits a
3-cycle basis element genuinely moved by `onHeckeRing ℤ` alongside a non-scalar self-adjoint sum
fixed by `onHeckeRing ℤ`. -/
theorem exists_inv_onHeckeRing_perm_fin3_witness :
    let ι₀ : HeckeAntiInvolution (⊤ : Submonoid (Equiv.Perm (Fin 3))) ⊥ :=
      HeckeAntiInvolution.inv (⊤ : Subgroup (Equiv.Perm (Fin 3))) ⊥
    (∃ f : 𝕋 (⊤ : Submonoid (Equiv.Perm (Fin 3))) ⊥ ℤ, ι₀.onHeckeRing ℤ f ≠ f) ∧
      (∃ h : 𝕋 (⊤ : Submonoid (Equiv.Perm (Fin 3))) ⊥ ℤ,
        (∀ r : ℤ, h ≠ single ℤ 1 r) ∧ ι₀.onHeckeRing ℤ h = h) := by
  classical
  let ι₀ : HeckeAntiInvolution (⊤ : Submonoid (Equiv.Perm (Fin 3))) ⊥ :=
    HeckeAntiInvolution.inv (⊤ : Subgroup (Equiv.Perm (Fin 3))) ⊥
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc_ne_one : c ≠ 1 := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    exact absurd h0 (by decide)
  have hcinv_ne_c : c⁻¹ ≠ c := by
    intro h
    have h0 := DFunLike.congr_fun (congrArg (c * ·) h) 0
    have hmul : (c * c⁻¹) 0 = 0 := by simp
    rw [hmul] at h0
    exact absurd h0 (by decide)
  let Dc : HeckeCoset (⊤ : Submonoid (Equiv.Perm (Fin 3))) ⊥ ⊥ :=
    HeckeCoset.mk ⊥ ⊥ ⟨c, Submonoid.mem_top c⟩
  let Dcinv : HeckeCoset (⊤ : Submonoid (Equiv.Perm (Fin 3))) ⊥ ⊥ :=
    HeckeCoset.mk ⊥ ⊥ ⟨c⁻¹, Submonoid.mem_top c⁻¹⟩
  have hDne : Dcinv ≠ Dc := fun h ↦ hcinv_ne_c (mk_bot_top_injective h)
  have h1ne : (1 : HeckeCoset (⊤ : Submonoid (Equiv.Perm (Fin 3))) ⊥ ⊥) ≠ Dc := by
    rw [HeckeCoset.one_def ⊥]
    exact fun h ↦ hc_ne_one (mk_bot_top_injective h).symm
  have hbar_c : ι₀.onHeckeCoset Dc = Dcinv := by
    rw [ι₀.onHeckeCoset_mk]
    exact congrArg (HeckeCoset.mk ⊥ ⊥)
      (Subtype.ext (HeckeAntiInvolution.inv_bar (⊤ : Subgroup (Equiv.Perm (Fin 3))) ⊥ c trivial))
  have hbar_cinv : ι₀.onHeckeCoset Dcinv = Dc := by
    rw [← hbar_c, ι₀.onHeckeCoset_onHeckeCoset]
  refine ⟨⟨single ℤ Dc 1, ?_⟩, ⟨single ℤ Dc 1 + single ℤ Dcinv 1, ?_, ?_⟩⟩
  · intro heq
    rw [ι₀.onHeckeRing_single, hbar_c] at heq
    have hval := DFunLike.congr_fun heq Dc
    simp [hDne] at hval
  · intro r hr
    have hval := DFunLike.congr_fun hr Dc
    simp [hDne, h1ne] at hval
  · rw [map_add, ι₀.onHeckeRing_single, ι₀.onHeckeRing_single, hbar_c, hbar_cinv, add_comm]

end Witnesses

end HeckeCosetModule
