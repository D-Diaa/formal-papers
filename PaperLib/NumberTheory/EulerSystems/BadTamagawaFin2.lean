/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bad-Prime Tamagawa Finiteness and Rational Unramified Local Cohomology Vanishing

Algebraic and linear-algebraic theory of local Euler factors at primes $\ell \ne p$,
weight-purity injectivity and surjectivity of $1 - \mathrm{Frob}_\ell$ on inertia-fixed
subspaces $V_f(\chi)(r)^{I_\ell}$, integral unramified versus finite-condition lattice
quotients, bad-prime Tamagawa defect groups $\Phi_\ell^{\mathrm{Frob}_\ell = 1}$, explicit
Néron multiplicative component formulas, Lagrange order annihilation, and away-from-$p$ as
well as rational scalar-extension localization collapse, following Bloch and Kato (1990,
Sections 4 and 5), Fontaine and Perrin-Riou (1994, Proposition I.4.2.2), and Kato (2004,
Section 14).

## Mathematical overview

1. **Integral unramified subgroup and Fontaine--Perrin-Riou Tamagawa quotient**:
   For an ambient local cocycle group $C$ mapping by inertia restriction to a finite torsion
   inertia cohomology group $\Phi_\ell = H^1(I_\ell, T)_{\mathrm{tors}}$ with Frobenius
   automorphism $\mathrm{Frob}_\ell \in \mathrm{Aut}(\Phi_\ell)$, the unramified subgroup
   $H^1_{\mathrm{ur}} = \ker(\mathrm{res})$ lies inside the finite-condition subgroup
   $H^1_f = \mathrm{res}^{-1}(\Phi_\ell^{\mathrm{Frob}_\ell = 1})$, and surjective inertia
   restriction induces an additive group isomorphism
   $H^1_f / H^1_{\mathrm{ur}} \simeq_+ \Phi_\ell^{\mathrm{Frob}_\ell = 1}$. Consequently the
   local Tamagawa number $c_\ell(T) = \# \Phi_\ell^{\mathrm{Frob}_\ell = 1}$ is finite,
   satisfies $c_\ell(T) \ge 1$, is multiplicative on direct sums, satisfies exact-sequence
   divisibility bounds, equals $1$ at good unramified primes, and evaluates on cyclic Néron
   component groups $\mathbb{Z} / n \mathbb{Z}$ to $n$ in the split multiplicative case and
   to $1$ (odd $n$) or $2$ (even $n$) in the nonsplit multiplicative case.
2. **Lagrange annihilation and away-from-$p$ versus rational localization**:
   Scalar multiplication by $c_\ell(T)$ kills $\Phi_\ell^{\mathrm{Frob}_\ell = 1}$ and sends
   $H^1_f$ into $H^1_{\mathrm{ur}}$. When $\gcd(p, c_\ell(T)) = 1$, all $p^m$-torsion in the
   Tamagawa defect vanishes integrally. Over the ring of integers $\mathcal{O}_F$ of a number
   field $F$ localized away from $p$, the canonical unit $p \in \mathcal{O}_F[1/p]^\times$
   annihilates every $p$-power Tamagawa defect ($c_\ell(T) \mid p^m$), whereas extending
   scalars to $F$ kills every finite Tamagawa defect unconditionally.
-/

@[expose] public section

namespace PaperLib.NumberTheory.EulerSystems.BadTamagawaFin2

/-! ### 1. Integral Unramified Subgroup and Bad-Prime Tamagawa Defect Group -/

/-- Algebraic Fontaine--Perrin-Riou local Tamagawa datum for an ambient local cocycle group
$C$ and torsion inertia cohomology group $\Phi_\ell = H^1(I_\ell, T)_{\mathrm{tors}}$,
recording the inertia restriction homomorphism and the Frobenius automorphism on $\Phi_\ell$. -/
@[scoped ext]
structure LocalTamagawaPair (C Φ : Type*) [AddCommGroup C] [AddCommGroup Φ] where
  /-- Inertia restriction homomorphism from the ambient cocycle group to $\Phi_\ell$. -/
  resHom : C →+ Φ
  /-- Frobenius automorphism acting on the torsion inertia cohomology group $\Phi_\ell$. -/
  frobAut : Φ ≃+ Φ

/-- The additive endomorphism $\mathrm{id}_\Phi - \mathrm{Frob}_\ell : \Phi \to_+ \Phi$ of
the torsion inertia cohomology group. -/
def oneSubHom {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ]
    (P : LocalTamagawaPair C Φ) : Φ →+ Φ :=
  AddMonoidHom.id Φ - P.frobAut.toAddMonoidHom

/-- Pointwise evaluation of $\mathrm{id}_\Phi - \mathrm{Frob}_\ell$. -/
@[scoped simp]
theorem oneSubHom_apply {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ]
    (P : LocalTamagawaPair C Φ) (x : Φ) :
    oneSubHom P x = x - P.frobAut x :=
  rfl

/-- The Frobenius-fixed subgroup $\Phi_\ell^{\mathrm{Frob}_\ell = 1} =
\ker(\mathrm{id}_\Phi - \mathrm{Frob}_\ell)$, which measures the bad-prime Tamagawa defect. -/
def tamagawaFixed {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ]
    (P : LocalTamagawaPair C Φ) : AddSubgroup Φ :=
  (oneSubHom P).ker

/-- Membership in the Frobenius-fixed Tamagawa subgroup holds iff $\mathrm{Frob}_\ell(x) = x$. -/
@[scoped simp]
theorem mem_tamagawaFixed_iff {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ]
    (P : LocalTamagawaPair C Φ) (x : Φ) :
    x ∈ tamagawaFixed P ↔ P.frobAut x = x := by
  rw [tamagawaFixed, AddMonoidHom.mem_ker, oneSubHom_apply, sub_eq_zero, eq_comm]

/-- The integral unramified subgroup $H^1_{\mathrm{ur}}(\mathbb{Q}_\ell, T) =
\ker(\mathrm{res})$ inside the ambient cocycle group $C$. -/
def unramifiedSub {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ]
    (P : LocalTamagawaPair C Φ) : AddSubgroup C :=
  P.resHom.ker

/-- The integral Bloch--Kato finite-condition subgroup $H^1_f(\mathbb{Q}_\ell, T) =
\mathrm{res}^{-1}(\Phi_\ell^{\mathrm{Frob}_\ell = 1})$ inside the ambient cocycle group $C$
at a prime $\ell \ne p$ where $H^1_f(\mathbb{Q}_\ell, V) = 0$. -/
def blochKatoSub {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ]
    (P : LocalTamagawaPair C Φ) : AddSubgroup C :=
  (tamagawaFixed P).comap P.resHom

/-- The relative integral unramified subgroup inside $H^1_f(\mathbb{Q}_\ell, T)$, pulled back
along the canonical inclusion of $H^1_f(\mathbb{Q}_\ell, T)$ into $C$. -/
def unramifiedRel {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ]
    (P : LocalTamagawaPair C Φ) : AddSubgroup (blochKatoSub P) :=
  (unramifiedSub P).comap (blochKatoSub P).subtype

/-- Every unramified local class lies inside the integral Bloch--Kato subgroup:
$H^1_{\mathrm{ur}}(\mathbb{Q}_\ell, T) \le H^1_f(\mathbb{Q}_\ell, T)$. -/
theorem unramifiedSub_le_blochKatoSub {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ]
    (P : LocalTamagawaPair C Φ) :
    unramifiedSub P ≤ blochKatoSub P := by
  intro c hc
  change P.resHom c ∈ tamagawaFixed P
  have hc0 : P.resHom c = 0 := hc
  rw [hc0]
  exact (tamagawaFixed P).zero_mem

/-- Finiteness of the Tamagawa defect subgroup $\Phi_\ell^{\mathrm{Frob}_\ell = 1}$ whenever
the torsion inertia cohomology group $\Phi_\ell$ is finite. -/
theorem finite_tamagawaFixed {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ] [Finite Φ]
    (P : LocalTamagawaPair C Φ) :
    Finite (tamagawaFixed P) :=
  Subtype.finite

/-- The bad-prime local Tamagawa number
$c_\ell(T) = \mathrm{Nat.card}(\Phi_\ell^{\mathrm{Frob}_\ell = 1})$. -/
noncomputable def tamagawaNum {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ] [Finite Φ]
    (P : LocalTamagawaPair C Φ) : ℕ :=
  @Fintype.card (tamagawaFixed P) (Fintype.ofFinite (tamagawaFixed P))

private theorem tamagawaNum_eq_natCard {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ]
    [Finite Φ] (P : LocalTamagawaPair C Φ) :
    tamagawaNum P = Nat.card (tamagawaFixed P) :=
  (@Nat.card_eq_fintype_card (tamagawaFixed P) (Fintype.ofFinite (tamagawaFixed P))).symm

/-- Every bad-prime Tamagawa number is a positive natural number ($c_\ell(T) \ge 1$). -/
theorem tamagawaNum_pos {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ] [Finite Φ]
    (P : LocalTamagawaPair C Φ) :
    1 ≤ tamagawaNum P := by
  rw [tamagawaNum_eq_natCard]
  exact Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'

/-- Fontaine--Perrin-Riou Proposition I.4.2.2 quotient isomorphism: when inertia restriction
maps $C$ surjectively onto $\Phi_\ell$, restriction induces a canonical additive isomorphism
between $H^1_f(\mathbb{Q}_\ell, T) / H^1_{\mathrm{ur}}(\mathbb{Q}_\ell, T)$ and the Frobenius
fixed subgroup $\Phi_\ell^{\mathrm{Frob}_\ell = 1}$. -/
noncomputable def tamagawaQuotEquiv {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ]
    (P : LocalTamagawaPair C Φ) (hsurj : Function.Surjective P.resHom) :
    (blochKatoSub P ⧸ unramifiedRel P) ≃+ tamagawaFixed P := by
  let ψ : blochKatoSub P →+ tamagawaFixed P :=
    { toFun := fun z ↦ ⟨P.resHom z.1, z.2⟩
      map_zero' := by
        ext
        exact P.resHom.map_zero
      map_add' := fun x y ↦ by
        ext
        exact P.resHom.map_add x.1 y.1 }
  have hker : ψ.ker = unramifiedRel P := by
    ext z
    simp [ψ, unramifiedRel, unramifiedSub, Subtype.ext_iff, AddSubgroup.mem_addSubgroupOf]
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    rcases hsurj y with ⟨c, rfl⟩
    exact ⟨⟨c, hy⟩, rfl⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj)

/-- Bijectivity of the Fontaine--Perrin-Riou quotient map under surjective inertia restriction. -/
theorem tamagawaQuotEquiv_bijective {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ]
    (P : LocalTamagawaPair C Φ) (hsurj : Function.Surjective P.resHom) :
    Function.Bijective (tamagawaQuotEquiv P hsurj) :=
  (tamagawaQuotEquiv P hsurj).bijective

/-- Under surjective inertia restriction and finiteness of $\Phi_\ell$, the integral quotient
$H^1_f(\mathbb{Q}_\ell, T) / H^1_{\mathrm{ur}}(\mathbb{Q}_\ell, T)$ is finite of exact
cardinality $c_\ell(T) = \mathrm{Nat.card}(\Phi_\ell^{\mathrm{Frob}_\ell = 1})$. -/
theorem card_blochKato_quot_eq_tamagawaNum {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ]
    [Finite Φ] (P : LocalTamagawaPair C Φ) (hsurj : Function.Surjective P.resHom) :
    Finite (blochKatoSub P ⧸ unramifiedRel P) ∧
      Nat.card (blochKatoSub P ⧸ unramifiedRel P) = tamagawaNum P := by
  let e := tamagawaQuotEquiv P hsurj
  refine ⟨Finite.of_equiv (tamagawaFixed P) e.symm.toEquiv, ?_⟩
  rw [tamagawaNum_eq_natCard]
  exact Nat.card_congr e.toEquiv

/-- Direct-sum product of two local Tamagawa pairs, modeling $T_1 \oplus T_2$. -/
def prodTamagawa {C₁ Φ₁ C₂ Φ₂ : Type*} [AddCommGroup C₁] [AddCommGroup Φ₁]
    [AddCommGroup C₂] [AddCommGroup Φ₂]
    (P₁ : LocalTamagawaPair C₁ Φ₁) (P₂ : LocalTamagawaPair C₂ Φ₂) :
    LocalTamagawaPair (C₁ × C₂) (Φ₁ × Φ₂) where
  resHom := P₁.resHom.prodMap P₂.resHom
  frobAut := P₁.frobAut.prodCongr P₂.frobAut

/-- Multiplicativity of local Tamagawa numbers on direct sums:
$c_\ell(T_1 \oplus T_2) = c_\ell(T_1) \cdot c_\ell(T_2)$. -/
theorem tamagawaNum_prod {C₁ Φ₁ C₂ Φ₂ : Type*} [AddCommGroup C₁] [AddCommGroup Φ₁]
    [AddCommGroup C₂] [AddCommGroup Φ₂] [Finite Φ₁] [Finite Φ₂]
    (P₁ : LocalTamagawaPair C₁ Φ₁) (P₂ : LocalTamagawaPair C₂ Φ₂) :
    tamagawaNum (prodTamagawa P₁ P₂) = tamagawaNum P₁ * tamagawaNum P₂ := by
  let e : tamagawaFixed (prodTamagawa P₁ P₂) ≃ tamagawaFixed P₁ × tamagawaFixed P₂ :=
    { toFun := fun z ↦
        ⟨⟨z.1.1, by
            have hz := (mem_tamagawaFixed_iff (prodTamagawa P₁ P₂) z.1).mp z.2
            exact (mem_tamagawaFixed_iff P₁ z.1.1).mpr (congrArg Prod.fst hz)⟩,
         ⟨z.1.2, by
            have hz := (mem_tamagawaFixed_iff (prodTamagawa P₁ P₂) z.1).mp z.2
            exact (mem_tamagawaFixed_iff P₂ z.1.2).mpr (congrArg Prod.snd hz)⟩⟩
      invFun := fun p ↦
        ⟨(p.1.1, p.2.1), by
          rw [mem_tamagawaFixed_iff]
          exact Prod.ext
            ((mem_tamagawaFixed_iff P₁ p.1.1).mp p.1.2)
            ((mem_tamagawaFixed_iff P₂ p.2.1).mp p.2.2)⟩
      left_inv := fun z ↦ by
        ext
        · rfl
        · rfl
      right_inv := fun p ↦ by
        ext
        · rfl
        · rfl }
  rw [tamagawaNum_eq_natCard, tamagawaNum_eq_natCard, tamagawaNum_eq_natCard,
    Nat.card_congr e, Nat.card_prod]

/-- Induced additive homomorphism between Frobenius-fixed Tamagawa defect subgroups associated
to a Frobenius-equivariant homomorphism $f : \Phi_1 \to_+ \Phi_2$. -/
def mapTamagawa {C₁ Φ₁ C₂ Φ₂ : Type*} [AddCommGroup C₁] [AddCommGroup Φ₁]
    [AddCommGroup C₂] [AddCommGroup Φ₂]
    (P₁ : LocalTamagawaPair C₁ Φ₁) (P₂ : LocalTamagawaPair C₂ Φ₂)
    (f : Φ₁ →+ Φ₂) (hf : ∀ x : Φ₁, P₂.frobAut (f x) = f (P₁.frobAut x)) :
    tamagawaFixed P₁ →+ tamagawaFixed P₂ where
  toFun z := ⟨f z.1, by
    rw [mem_tamagawaFixed_iff, hf z.1, (mem_tamagawaFixed_iff P₁ z.1).mp z.2]⟩
  map_zero' := by
    ext
    exact f.map_zero
  map_add' x y := by
    ext
    exact f.map_add x.1 y.1

private theorem card_dvd_of_add_injective {G H : Type*} [AddGroup G] [AddGroup H] [Finite H]
    (f : G →+ H) (hf : Function.Injective f) :
    Nat.card G ∣ Nat.card H := by
  let fm : Multiplicative G →* Multiplicative H :=
    { toFun := fun x ↦ Multiplicative.ofAdd (f (Multiplicative.toAdd x))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp }
  have hfm : Function.Injective fm := fun x y hxy ↦
    Multiplicative.toAdd.injective (hf (Multiplicative.ofAdd.injective hxy))
  have hH : Finite (Multiplicative H) := Finite.of_equiv H Multiplicative.ofAdd
  have hdvd := Subgroup.card_dvd_of_injective fm hfm
  rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd] at hdvd

/-- An injective Frobenius-equivariant homomorphism $f : \Phi_1 \to_+ \Phi_2$ induces an
injective map on Tamagawa defect groups and gives $c_\ell(T_1) \mid c_\ell(T_2)$. -/
theorem tamagawaNum_dvd_of_injective {C₁ Φ₁ C₂ Φ₂ : Type*} [AddCommGroup C₁]
    [AddCommGroup Φ₁] [AddCommGroup C₂] [AddCommGroup Φ₂] [Finite Φ₁] [Finite Φ₂]
    (P₁ : LocalTamagawaPair C₁ Φ₁) (P₂ : LocalTamagawaPair C₂ Φ₂)
    (f : Φ₁ →+ Φ₂) (hf : ∀ x : Φ₁, P₂.frobAut (f x) = f (P₁.frobAut x))
    (hinj : Function.Injective f) :
    Function.Injective (mapTamagawa P₁ P₂ f hf) ∧ tamagawaNum P₁ ∣ tamagawaNum P₂ := by
  have hmap_inj : Function.Injective (mapTamagawa P₁ P₂ f hf) := by
    intro x y hxy
    exact Subtype.ext (hinj (congrArg Subtype.val hxy))
  refine ⟨hmap_inj, ?_⟩
  rw [tamagawaNum_eq_natCard, tamagawaNum_eq_natCard]
  exact card_dvd_of_add_injective (mapTamagawa P₁ P₂ f hf) hmap_inj

/-- Exact-sequence divisibility for Tamagawa numbers: for any Frobenius-equivariant left-exact
sequence $0 \to \Phi_1 \xrightarrow{i} \Phi_2 \xrightarrow{q} \Phi_3$ of finite torsion
inertia groups with $i$ injective and $\ker(q) = \mathrm{im}(i)$, one has both
$c_\ell(T_1) \mid c_\ell(T_2)$ and $c_\ell(T_2) \mid c_\ell(T_1) \cdot c_\ell(T_3)$. -/
theorem tamagawaNum_dvd_mul_of_exact {C₁ Φ₁ C₂ Φ₂ C₃ Φ₃ : Type*}
    [AddCommGroup C₁] [AddCommGroup Φ₁] [AddCommGroup C₂] [AddCommGroup Φ₂]
    [AddCommGroup C₃] [AddCommGroup Φ₃] [Finite Φ₁] [Finite Φ₂] [Finite Φ₃]
    (P₁ : LocalTamagawaPair C₁ Φ₁) (P₂ : LocalTamagawaPair C₂ Φ₂)
    (P₃ : LocalTamagawaPair C₃ Φ₃)
    (i : Φ₁ →+ Φ₂) (hi : ∀ x, P₂.frobAut (i x) = i (P₁.frobAut x))
    (q : Φ₂ →+ Φ₃) (hq : ∀ y, P₃.frobAut (q y) = q (P₂.frobAut y))
    (hinj : Function.Injective i) (hexact : q.ker = i.range) :
    tamagawaNum P₁ ∣ tamagawaNum P₂ ∧ tamagawaNum P₂ ∣ tamagawaNum P₁ * tamagawaNum P₃ := by
  have hdvd₁ : tamagawaNum P₁ ∣ tamagawaNum P₂ :=
    (tamagawaNum_dvd_of_injective P₁ P₂ i hi hinj).2
  let iMap := mapTamagawa P₁ P₂ i hi
  let qMap := mapTamagawa P₂ P₃ q hq
  have hi_inj : Function.Injective iMap := (tamagawaNum_dvd_of_injective P₁ P₂ i hi hinj).1
  have hker_eq : qMap.ker = iMap.range := by
    ext y
    constructor
    · intro hy
      have hqy : q y.1 = 0 := congrArg Subtype.val hy
      have hy_ker : y.1 ∈ q.ker := hqy
      rw [hexact] at hy_ker
      rcases hy_ker with ⟨x, hx⟩
      have hx_fix : x ∈ tamagawaFixed P₁ := by
        rw [mem_tamagawaFixed_iff]
        apply hinj
        rw [← hi x, hx]
        exact (mem_tamagawaFixed_iff P₂ y.1).mp y.2
      exact ⟨⟨x, hx_fix⟩, Subtype.ext hx⟩
    · rintro ⟨x, rfl⟩
      ext
      change q (i x.1) = 0
      have hmem : i x.1 ∈ i.range := ⟨x.1, rfl⟩
      rw [← hexact] at hmem
      exact hmem
  have hcard_ker : Nat.card qMap.ker = tamagawaNum P₁ := by
    rw [hker_eq, tamagawaNum_eq_natCard]
    have heq : tamagawaFixed P₁ ≃ iMap.range := Equiv.ofBijective iMap.rangeRestrict
      ⟨fun a b hab ↦ hi_inj (congrArg Subtype.val hab),
       fun ⟨_, ⟨x, hx⟩⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    exact (Nat.card_congr heq).symm
  have hcard_quot : qMap.ker.index = Nat.card qMap.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange qMap).toEquiv
  have hlagr : tamagawaNum P₂ = qMap.ker.index * Nat.card qMap.ker := by
    rw [tamagawaNum_eq_natCard]
    exact (AddSubgroup.index_mul_card qMap.ker).symm
  rw [hcard_quot, hcard_ker] at hlagr
  have hdvd_rng : Nat.card qMap.range ∣ tamagawaNum P₃ := by
    rw [tamagawaNum_eq_natCard]
    exact card_dvd_of_add_injective qMap.range.subtype Subtype.val_injective
  rcases hdvd_rng with ⟨m, hm⟩
  refine ⟨hdvd₁, ⟨m, ?_⟩⟩
  rw [hlagr, hm]
  ring

/-- At a good unramified prime where $\Phi_\ell$ is subsingleton, the integral Bloch--Kato
subgroup coincides with the unramified subgroup and $c_\ell(T) = 1$. -/
theorem tamagawaNum_eq_one_of_good {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ]
    [Subsingleton Φ] (P : LocalTamagawaPair C Φ) :
    blochKatoSub P = unramifiedSub P ∧ tamagawaNum P = 1 := by
  have heq : blochKatoSub P = unramifiedSub P := by
    ext c
    simp [blochKatoSub, unramifiedSub, Subsingleton.elim (P.resHom c) 0]
  refine ⟨heq, ?_⟩
  rw [tamagawaNum_eq_natCard]
  exact Nat.card_unique

/-- The negation automorphism $x \mapsto -x$ of an additive commutative group, representing
Frobenius on the Néron component group in the nonsplit multiplicative case. -/
def negAut (Φ : Type*) [AddCommGroup Φ] : Φ ≃+ Φ where
  toFun x := -x
  invFun x := -x
  left_inv x := neg_neg x
  right_inv x := neg_neg x
  map_add' x y := neg_add x y

/-- Pointwise evaluation of the negation automorphism on $\Phi$. -/
@[scoped simp]
theorem negAut_apply (Φ : Type*) [AddCommGroup Φ] (x : Φ) :
    negAut Φ x = -x :=
  rfl

/-- Split multiplicative Néron local Tamagawa pair of Kodaira type $I_n$ over $\mathbb{Z} /
n\mathbb{Z}$, with surjective projection from $\mathbb{Z} \times (\mathbb{Z} / n\mathbb{Z})$
and identity Frobenius action $\mathrm{Frob}_\ell = \mathrm{id}$. -/
def splitNeron (n : ℕ) : LocalTamagawaPair (ℤ × ZMod n) (ZMod n) where
  resHom := AddMonoidHom.snd ℤ (ZMod n)
  frobAut := AddEquiv.refl (ZMod n)

/-- Nonsplit multiplicative Néron local Tamagawa pair of Kodaira type $I_n$ over
$\mathbb{Z} / n\mathbb{Z}$, with surjective projection from
$\mathbb{Z} \times (\mathbb{Z} / n\mathbb{Z})$ and Frobenius action
$\mathrm{Frob}_\ell = -\mathrm{id}$. -/
def nonsplitNeron (n : ℕ) : LocalTamagawaPair (ℤ × ZMod n) (ZMod n) where
  resHom := AddMonoidHom.snd ℤ (ZMod n)
  frobAut := negAut (ZMod n)

/-- For split multiplicative Kodaira type $I_n$ with nonzero $n$, the Tamagawa number equals
$n$. -/
theorem tamagawaNum_splitNeron (n : ℕ) [NeZero n] :
    tamagawaNum (splitNeron n) = n := by
  have htop : tamagawaFixed (splitNeron n) = ⊤ := by
    ext x
    simp [splitNeron]
  rw [tamagawaNum_eq_natCard, htop]
  have heq : (⊤ : AddSubgroup (ZMod n)) ≃ ZMod n := Equiv.Set.univ (ZMod n)
  rw [Nat.card_congr heq, Nat.card_zmod]

private theorem eq_zero_of_two_tors_odd {m : ℕ} {x : ZMod (2 * m + 1)} (hx : x + x = 0) :
    x = 0 := by
  have h2x : (2 : ZMod (2 * m + 1)) * x = 0 := by
    rw [two_mul x]
    exact hx
  have hm : ((2 * m + 2 : ℕ) : ZMod (2 * m + 1)) * x = 0 := by
    have hstep : (m + 1 : ZMod (2 * m + 1)) * ((2 : ZMod (2 * m + 1)) * x) = 0 := by
      rw [h2x, mul_zero]
    have hcast : ((2 * m + 2 : ℕ) : ZMod (2 * m + 1)) = (m + 1) * 2 := by
      push_cast
      ring
    rw [hcast, mul_assoc]
    exact hstep
  have hn1 : ((2 * m + 2 : ℕ) : ZMod (2 * m + 1)) = 1 := by
    have hsplit : (2 * m + 2 : ℕ) = (2 * m + 1) + 1 := by omega
    rw [hsplit, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  rw [hn1, one_mul] at hm
  exact hm

/-- For nonsplit multiplicative Kodaira type $I_n$ with odd $n$, the Tamagawa number equals $1$. -/
theorem tamagawaNum_nonsplitNeron_odd {n : ℕ} [NeZero n] (hodd : Odd n) :
    tamagawaNum (nonsplitNeron n) = 1 := by
  rcases hodd with ⟨m, rfl⟩
  have hsub : Subsingleton (tamagawaFixed (nonsplitNeron (2 * m + 1))) := by
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
    have hxx : x + x = 0 := by
      have hfx : -x = x := (mem_tamagawaFixed_iff (nonsplitNeron (2 * m + 1)) x).mp hx
      calc x + x = x - -x := by abel
        _ = x - x := by rw [hfx]
        _ = 0 := sub_self x
    have hyy : y + y = 0 := by
      have hfy : -y = y := (mem_tamagawaFixed_iff (nonsplitNeron (2 * m + 1)) y).mp hy
      calc y + y = y - -y := by abel
        _ = y - y := by rw [hfy]
        _ = 0 := sub_self y
    exact (eq_zero_of_two_tors_odd hxx).trans (eq_zero_of_two_tors_odd hyy).symm
  rw [tamagawaNum_eq_natCard]
  exact Nat.card_unique

/-- For nonsplit multiplicative Kodaira type $I_n$ with nonzero even $n$, the Tamagawa number
equals $2$. -/
theorem tamagawaNum_nonsplitNeron_even {n : ℕ} [NeZero n] (heven : Even n) :
    tamagawaNum (nonsplitNeron n) = 2 := by
  rcases heven with ⟨m, hm⟩
  have hn_eq : n = 2 * m := by omega
  have hm_pos : 0 < m := by
    have hn_pos : 0 < n := NeZero.pos n
    omega
  have hm_mem : ((m : ℕ) : ZMod n) ∈ tamagawaFixed (nonsplitNeron n) := by
    rw [mem_tamagawaFixed_iff]
    change -((m : ℕ) : ZMod n) = ((m : ℕ) : ZMod n)
    have hsum : ((m : ℕ) : ZMod n) + ((m : ℕ) : ZMod n) = 0 := by
      have hc : ((m : ℕ) : ZMod n) + ((m : ℕ) : ZMod n) = ((2 * m : ℕ) : ZMod n) := by
        push_cast
        ring
      rw [hc, ← hn_eq, ZMod.natCast_self]
    exact neg_eq_iff_add_eq_zero.mpr hsum
  have hm_ne : ((m : ℕ) : ZMod n) ≠ 0 := by
    intro h0
    have hdvd : n ∣ m := (ZMod.natCast_eq_zero_iff m n).mp h0
    have hle : n ≤ m := Nat.le_of_dvd hm_pos hdvd
    omega
  have hmem_cases : ∀ x : ZMod n,
      x ∈ tamagawaFixed (nonsplitNeron n) → x = 0 ∨ x = ((m : ℕ) : ZMod n) := by
    intro x hx
    have hfx : -x = x := (mem_tamagawaFixed_iff (nonsplitNeron n) x).mp hx
    have hxx : x + x = 0 := neg_eq_iff_add_eq_zero.mp hfx
    have hlt : x.val < n := ZMod.val_lt x
    have hxcast : ((x.val : ℕ) : ZMod n) = x := ZMod.natCast_zmod_val x
    have h2val : ((2 * x.val : ℕ) : ZMod n) = 0 := by
      have hc : ((2 * x.val : ℕ) : ZMod n) = ((x.val : ℕ) : ZMod n) + ((x.val : ℕ) : ZMod n) := by
        push_cast
        ring
      rw [hc, hxcast]
      exact hxx
    have hdvd : n ∣ 2 * x.val := (ZMod.natCast_eq_zero_iff (2 * x.val) n).mp h2val
    rcases hdvd with ⟨q, hq⟩
    have hq_lt : q < 2 := by nlinarith
    have hq_cases : q = 0 ∨ q = 1 := by omega
    rcases hq_cases with rfl | rfl
    · left
      have hv0 : x.val = 0 := by omega
      rw [← hxcast, hv0, Nat.cast_zero]
    · right
      have hvm : x.val = m := by omega
      rw [← hxcast, hvm]
  let f : Bool → tamagawaFixed (nonsplitNeron n) := fun b ↦
    if b then ⟨((m : ℕ) : ZMod n), hm_mem⟩ else 0
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ hb
    cases b₁
    · cases b₂
      · rfl
      · exfalso
        exact hm_ne (congrArg Subtype.val hb).symm
    · cases b₂
      · exfalso
        exact hm_ne (congrArg Subtype.val hb)
      · rfl
  have hf_surj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rcases hmem_cases x hx with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  rw [tamagawaNum_eq_natCard, ← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)]
  simp

/-! ### 2. Order Annihilation and Away-from-p versus Rational Localization Collapse -/

private theorem add_lagrange_nsmul_eq_zero {G : Type*} [AddGroup G] (x : G) :
    Nat.card G • x = 0 := by
  have h := @pow_card_eq_one' (Multiplicative G) _ (Multiplicative.ofAdd x)
  have hcard : Nat.card (Multiplicative G) = Nat.card G := Nat.card_congr Multiplicative.toAdd
  rw [hcard] at h
  exact Multiplicative.ofAdd.injective h

/-- Lagrange order annihilation: scalar multiplication by the local Tamagawa number $c_\ell(T)$
annihilates every element of the Tamagawa defect group $\Phi_\ell^{\mathrm{Frob}_\ell = 1}$. -/
theorem tamagawaNum_nsmul_eq_zero {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ] [Finite Φ]
    (P : LocalTamagawaPair C Φ) (x : tamagawaFixed P) :
    tamagawaNum P • x = 0 := by
  rw [tamagawaNum_eq_natCard]
  exact add_lagrange_nsmul_eq_zero x

/-- Multiplying any local Bloch--Kato class $z \in H^1_f(\mathbb{Q}_\ell, T)$ by the Tamagawa
number $c_\ell(T)$ lands inside the integral unramified subgroup
$H^1_{\mathrm{ur}}(\mathbb{Q}_\ell, T)$. -/
theorem blochKato_nsmul_mem_unramified {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ]
    [Finite Φ] (P : LocalTamagawaPair C Φ) (z : blochKatoSub P) :
    tamagawaNum P • z.1 ∈ unramifiedSub P := by
  change P.resHom (tamagawaNum P • z.1) = 0
  rw [map_nsmul]
  have hz : tamagawaNum P • (⟨P.resHom z.1, z.2⟩ : tamagawaFixed P) = 0 :=
    tamagawaNum_nsmul_eq_zero P ⟨P.resHom z.1, z.2⟩
  exact congrArg Subtype.val hz

/-- The $p^m$-torsion subgroup of the Frobenius-fixed Tamagawa defect group
$\Phi_\ell^{\mathrm{Frob}_\ell = 1}$. -/
def primePowTors {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ]
    (P : LocalTamagawaPair C Φ) (p m : ℕ) : AddSubgroup (tamagawaFixed P) where
  carrier := {x : tamagawaFixed P | (p ^ m) • x = 0}
  zero_mem' := smul_zero (p ^ m)
  add_mem' := fun {a b} ha hb ↦ by
    change (p ^ m) • (a + b) = 0
    rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun {a} ha ↦ by
    change (p ^ m) • (-a) = 0
    rw [smul_neg, ha, neg_zero]

/-- When $\gcd(p, c_\ell(T)) = 1$, every $p^m$-torsion subgroup of the Tamagawa defect group
$\Phi_\ell^{\mathrm{Frob}_\ell = 1}$ vanishes identically. -/
theorem primePowTors_eq_bot_of_coprime {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ]
    [Finite Φ] (P : LocalTamagawaPair C Φ) {p : ℕ} (hcop : Nat.Coprime p (tamagawaNum P))
    (m : ℕ) :
    primePowTors P p m = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hcop_pow : Nat.Coprime (p ^ m) (tamagawaNum P) := hcop.pow_left m
  have hbez := Nat.gcd_eq_gcd_ab (p ^ m) (tamagawaNum P)
  rw [hcop_pow] at hbez
  have hpm_z : ((p ^ m : ℕ) : ℤ) • x = 0 := by
    rw [natCast_zsmul]
    exact hx
  have hc_z : ((tamagawaNum P : ℕ) : ℤ) • x = 0 := by
    rw [natCast_zsmul]
    exact tamagawaNum_nsmul_eq_zero P x
  calc x = (1 : ℤ) • x := (one_zsmul x).symm
    _ = (((p ^ m : ℕ) : ℤ) * Nat.gcdA (p ^ m) (tamagawaNum P) +
          ((tamagawaNum P : ℕ) : ℤ) * Nat.gcdB (p ^ m) (tamagawaNum P)) • x := by
        rw [← hbez]
        norm_cast
    _ = Nat.gcdA (p ^ m) (tamagawaNum P) • (((p ^ m : ℕ) : ℤ) • x) +
          Nat.gcdB (p ^ m) (tamagawaNum P) • (((tamagawaNum P : ℕ) : ℤ) • x) := by
        rw [add_smul, mul_comm ((p ^ m : ℕ) : ℤ), mul_comm ((tamagawaNum P : ℕ) : ℤ),
          mul_smul, mul_smul]
    _ = 0 := by rw [hpm_z, hc_z, smul_zero, smul_zero, add_zero]

/-- The canonical invertible unit $(p : \mathcal{O}_F[1/p]) \in
(\mathrm{Localization.Away}\ (p : \mathcal{O}_F))^\times$ obtained by localizing the ring of
integers $\mathcal{O}_F$ of a field $F$ away from $p$. -/
noncomputable def awayPrimeUnit (F : Type*) [Field F] (p : ℕ) :
    (Localization.Away (p : NumberField.RingOfIntegers F))ˣ where
  val := (p : Localization.Away (p : NumberField.RingOfIntegers F))
  inv := IsLocalization.Away.invSelf (p : NumberField.RingOfIntegers F)
  val_inv := by
    have h := IsLocalization.Away.mul_invSelf
      (S := Localization.Away (p : NumberField.RingOfIntegers F))
      (p : NumberField.RingOfIntegers F)
    simpa using h
  inv_val := by
    rw [mul_comm]
    have h := IsLocalization.Away.mul_invSelf
      (S := Localization.Away (p : NumberField.RingOfIntegers F))
      (p : NumberField.RingOfIntegers F)
    simpa using h

/-- Underlying ring value of the away-from-$p$ prime unit. -/
@[scoped simp]
theorem awayPrimeUnit_val (F : Type*) [Field F] (p : ℕ) :
    (awayPrimeUnit F p).val = (p : Localization.Away (p : NumberField.RingOfIntegers F)) :=
  rfl

/-- Multiplicative cancellation between the $m$-th inverse power of the away-from-$p$ unit
and $p^m$ inside $\mathrm{Localization.Away}\ (p : \mathcal{O}_F)$. -/
theorem awayPrimeUnit_inv_pow_mul (F : Type*) [Field F] (p m : ℕ) :
    (awayPrimeUnit F p).inv ^ m *
      ((p : Localization.Away (p : NumberField.RingOfIntegers F)) ^ m) = 1 := by
  rw [← awayPrimeUnit_val F p, ← mul_pow, (awayPrimeUnit F p).inv_val, one_pow]

/-- In any module $M$ over $\mathrm{Localization.Away}\ (p : \mathcal{O}_F)$, any element
annihilated by $c_\ell(T)$ for a $p$-power Tamagawa defect ($c_\ell(T) \mid p^m$) is killed
identically by the $m$-th power of the inverse of the away-from-$p$ unit. -/
theorem away_prime_kills_prime_pow_tamagawa (F : Type*) [Field F]
    {p m : ℕ} {C Φ M : Type*} [AddCommGroup C] [AddCommGroup Φ] [Finite Φ] [AddCommGroup M]
    [Module (Localization.Away (p : NumberField.RingOfIntegers F)) M]
    (P : LocalTamagawaPair C Φ) (hdvd : tamagawaNum P ∣ p ^ m)
    {y : M} (hy : tamagawaNum P • y = 0) :
    ((awayPrimeUnit F p).inv ^ m) •
      (((p : Localization.Away (p : NumberField.RingOfIntegers F)) ^ m) • y) = y ∧ y = 0 := by
  have hcancel :
      ((awayPrimeUnit F p).inv ^ m) •
        (((p : Localization.Away (p : NumberField.RingOfIntegers F)) ^ m) • y) = y := by
    rw [← mul_smul, awayPrimeUnit_inv_pow_mul F p m, one_smul]
  rcases hdvd with ⟨q, hq⟩
  have hpm_y : (p ^ m) • y = 0 := by
    rw [hq, mul_comm, mul_smul, hy, smul_zero]
  have hcast_y : ((p : Localization.Away (p : NumberField.RingOfIntegers F)) ^ m) • y = 0 := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact hpm_y
  refine ⟨hcancel, ?_⟩
  rw [← hcancel, hcast_y, smul_zero]

/-- Extending scalars to $\mathrm{Localization.Away}\ (p : \mathcal{O}_F)$ annihilates the
entire Tamagawa defect group whenever $c_\ell(T) \mid p^m$. -/
theorem subsingleton_away_tensor_of_dvd_pow (F : Type*) [Field F]
    {p m : ℕ} {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ] [Finite Φ]
    (P : LocalTamagawaPair C Φ) (hdvd : tamagawaNum P ∣ p ^ m) :
    Subsingleton
      (TensorProduct ℤ (Localization.Away (p : NumberField.RingOfIntegers F))
        (tamagawaFixed P)) := by
  have hall : ∀ t : TensorProduct ℤ (Localization.Away (p : NumberField.RingOfIntegers F))
      (tamagawaFixed P), t = 0 := by
    intro t
    refine TensorProduct.inductionOn t (fun s x ↦ ?_) (fun u v hu hv ↦ ?_)
    · have hx : tamagawaNum P • (s ⊗ₜ[ℤ] x) = 0 := by
        change tamagawaNum P • TensorProduct.mk ℤ
          (Localization.Away (p : NumberField.RingOfIntegers F)) (tamagawaFixed P) s x = 0
        rw [← map_nsmul, tamagawaNum_nsmul_eq_zero P x, map_zero]
      exact (away_prime_kills_prime_pow_tamagawa F P hdvd hx).2
    · rw [hu, hv, add_zero]
  exact ⟨fun a b ↦ (hall a).trans (hall b).symm⟩

/-- Extending scalars to any number field $F$ annihilates the entire finite Tamagawa defect
group $\Phi_\ell^{\mathrm{Frob}_\ell = 1}$ unconditionally (regardless of which primes divide
$c_\ell(T)$), forcing rational collapse of the integral Tamagawa defect. -/
theorem subsingleton_field_tensor_tamagawa (F : Type*) [Field F] [NumberField F]
    {C Φ : Type*} [AddCommGroup C] [AddCommGroup Φ] [Finite Φ]
    (P : LocalTamagawaPair C Φ) :
    Subsingleton (TensorProduct ℤ F (tamagawaFixed P)) := by
  have hc_pos : 1 ≤ tamagawaNum P := tamagawaNum_pos P
  have hc_ne : (tamagawaNum P : F) ≠ 0 := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mp hc_pos)
  have hall : ∀ t : TensorProduct ℤ F (tamagawaFixed P), t = 0 := by
    intro t
    refine TensorProduct.inductionOn t (fun a x ↦ ?_) (fun u v hu hv ↦ ?_)
    · have hnsmul : tamagawaNum P • (a ⊗ₜ[ℤ] x) = 0 := by
        change tamagawaNum P • TensorProduct.mk ℤ F (tamagawaFixed P) a x = 0
        rw [← map_nsmul, tamagawaNum_nsmul_eq_zero P x, map_zero]
      have hsmul : (tamagawaNum P : F) • (a ⊗ₜ[ℤ] x) = 0 := by
        rw [Nat.cast_smul_eq_nsmul]
        exact hnsmul
      calc a ⊗ₜ[ℤ] x = (1 : F) • (a ⊗ₜ[ℤ] x) := (one_smul F _).symm
        _ = ((tamagawaNum P : F)⁻¹ * (tamagawaNum P : F)) • (a ⊗ₜ[ℤ] x) := by
            rw [inv_mul_cancel₀ hc_ne]
        _ = (tamagawaNum P : F)⁻¹ • ((tamagawaNum P : F) • (a ⊗ₜ[ℤ] x)) := mul_smul _ _ _
        _ = 0 := by rw [hsmul, smul_zero]
    · rw [hu, hv, add_zero]
  exact ⟨fun a b ↦ (hall a).trans (hall b).symm⟩

end PaperLib.NumberTheory.EulerSystems.BadTamagawaFin2
