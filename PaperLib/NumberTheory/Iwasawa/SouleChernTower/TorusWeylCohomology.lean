/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import PaperLib.NumberTheory.Iwasawa.SouleChern.TorusWeyl
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Diagonal Torus Cohomology, Weyl Symmetric Polynomials, and Torus Chern Classes

Building on `TorusKunnethBase`, this module establishes:
1. Elementary symmetric polynomial identities (Pascal, Whitney-sum convolution, stabilization).
2. Injectivity and Weyl `S_N`-equivariance of `torusEvenPolyHom`, identification of its
   Weyl-invariant subalgebra with `(ZMod n)[c_1, …, c_N]` on `c_i = e_i(t_1, …, t_N)`.
3. Pure-degree elementary symmetric torus Chern classes `torusChernClass`, Galois scaling,
   modulus coherence, Whitney sum (`torusChernClass_blockSum`), stabilization
   (`torusChernClass_stabilize`), and the classifying-space bridge `classifyingTorusChernClass`.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology
open Rep.FiniteCyclicGroup
open PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicTorusKunneth
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SelfInjectiveLimits
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylCohomology

universe u

private theorem map_comp_id_trivial {k G₁ G₂ G₃ : Type u} [CommRing k]
    [Group G₁] [Group G₂] [Group G₃] (φ₁ : G₁ →* G₂) (φ₂ : G₂ →* G₃) (n : ℕ)
    (x : groupCohomology (Rep.trivial k G₃ k) n) :
    groupCohomology.map φ₁ (𝟙 (Rep.trivial k G₁ k)) n
        (groupCohomology.map φ₂ (𝟙 (Rep.trivial k G₂ k)) n x) =
      groupCohomology.map (φ₂.comp φ₁) (𝟙 (Rep.trivial k G₁ k)) n x := by
  have h := congrArg (fun a : CohomologyRing k G₁ ↦ a n)
    (congrArg (fun f ↦ f (DirectSum.of _ n x)) (cohomologyRingMap_comp (k := k) φ₂ φ₁).symm)
  simpa only [AlgHom.comp_apply, cohomologyRingMap_of, DirectSum.of_eq_same] using h

private theorem map_congr_id_trivial {k G₁ G₂ : Type u} [CommRing k]
    [Group G₁] [Group G₂] {φ ψ : G₁ →* G₂} (h : φ = ψ) (n : ℕ)
    (x : groupCohomology (Rep.trivial k G₂ k) n) :
    groupCohomology.map φ (𝟙 (Rep.trivial k G₁ k)) n x =
      groupCohomology.map ψ (𝟙 (Rep.trivial k G₁ k)) n x := by
  subst h; rfl

private theorem of_eq_iff {k G : Type u} [CommRing k] [Group G] {n : ℕ}
    {x y : groupCohomology (Rep.trivial k G k) n}
    (h : DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) n x =
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) n y) :
    x = y := by
  simpa only [DirectSum.of_eq_same] using congrArg (fun a : CohomologyRing k G ↦ a n) h

private theorem evenOf_smul' {k G : Type u} [CommRing k] [Group G] (m : ℕ) (c : k)
    (x : groupCohomology (Rep.trivial k G k) (2 * m)) :
    evenOf k G m (c • x) = c • evenOf k G m x := by
  apply Subtype.ext
  apply DFinsupp.ext; intro j
  change (DFinsupp.single (2 * m) (c • x) : CohomologyRing k G) j =
    (c • (DFinsupp.single (2 * m) x : CohomologyRing k G)) j
  rw [DFinsupp.smul_apply]
  by_cases hj : 2 * m = j
  · subst hj; simp
  · simp [hj]

private theorem directSum_of_trivialCup_eq {k G : Type u} [CommRing k] [Group G]
    {a b c : ℕ} (h : a + b = c)
    (x : groupCohomology (Rep.trivial k G k) a)
    (y : groupCohomology (Rep.trivial k G k) b) :
    DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k G k) n : Type u)) (a + b)
        (trivialCup k G a b (a + b) rfl x y) =
      DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k G k) n : Type u)) c
        (trivialCup k G a b c h x y) := by
  subst h; rfl

/-! ### 1. Elementary Symmetric Identities, Finite Torus Polynomial Ring, and Weyl Invariants -/

section SymmetricAndFiniteTorus

/-- Pascal identity for `Multiset.esymm` (`\label{lem:sct-twc-esymm-add}`). -/
theorem multiset_esymm_cons {R : Type*} [CommSemiring R] (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = a * s.esymm k + s.esymm (k + 1) := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons]
  rw [add_comm, ← Multiset.sum_map_mul_left]

/-- **Whitney-Sum Convolution Identity** for `Multiset.esymm`:
`e_k(s + t) = ∑_{i + j = k} e_i(s) * e_j(t)` (`\label{lem:sct-twc-esymm-add}`). -/
theorem multiset_esymm_add {R : Type*} [CommSemiring R] (s t : Multiset R) (k : ℕ) :
    (s + t).esymm k = ∑ p ∈ Finset.antidiagonal k, s.esymm p.1 * t.esymm p.2 := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    rw [zero_add, Finset.sum_eq_single (0, k)]
    · simp
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hi : 0 < i := by
        by_contra h0; push Not at h0
        exact hne (Prod.ext (by omega) (by omega))
      rw [Multiset.esymm_of_card_lt (by simpa using hi), zero_mul]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) h
  | cons a s ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Multiset.cons_add, multiset_esymm_cons, ih k, ih (k + 1),
        Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
      simp only [Multiset.esymm_zero, one_mul]
      rw [Finset.mul_sum, ← add_assoc, add_comm _ (t.esymm (k + 1)), add_assoc,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [multiset_esymm_cons]; ring

/-- Stabilization identity `(0 ::ₘ s).esymm k = s.esymm k` (`\label{lem:sct-twc-esymm-add}`). -/
theorem multiset_esymm_cons_zero {R : Type*} [CommSemiring R] (s : Multiset R) (k : ℕ) :
    ((0 : R) ::ₘ s).esymm k = s.esymm k := by
  cases k with
  | zero => simp
  | succ k => rw [multiset_esymm_cons, zero_mul, zero_add]

/-- Canonical polynomial algebra homomorphism `k[t_1, …, t_N] →ₐ[k] H^{2*}(T_N; k)` attached to
a degree-`2` class `t ∈ H^2(C, k)` (`\label{def:sct-twc-torus-poly}`). -/
@[expose] def torusEvenPolyHom {k C : Type u} [CommRing k] [Group C]
    (t : groupCohomology (Rep.trivial k C k) 2) (N : ℕ) :
    MvPolynomial (Fin N) k →ₐ[k] evenCohomologySubalgebra k (Fin N → C) :=
  MvPolynomial.aeval fun i : Fin N ↦
    evenOf k (Fin N → C) 1
      (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) i)
        (𝟙 (Rep.trivial k (Fin N → C) k)) 2 t)

@[simp] theorem torusEvenPolyHom_X {k C : Type u} [CommRing k] [Group C]
    (t : groupCohomology (Rep.trivial k C k) 2) (N : ℕ) (i : Fin N) :
    torusEvenPolyHom t N (MvPolynomial.X i) = evenOf k (Fin N → C) 1
      (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) i)
        (𝟙 (Rep.trivial k (Fin N → C) k)) 2 t) :=
  MvPolynomial.aeval_X _ i

/-- Weyl `S_N`-action homomorphism on `(Fin N → C)` (`\label{def:sct-twc-torus-poly}`). -/
@[expose] def permTorusHom (C : Type u) [Group C] (N : ℕ) (w : Equiv.Perm (Fin N)) :
    (Fin N → C) →* (Fin N → C) where
  toFun u := u ∘ ⇑w.symm
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Exact Weyl `S_N`-equivariance of `torusEvenPolyHom`:
`w^*(torusEvenPolyHom t N P) = torusEvenPolyHom t N (rename w⁻¹ P)`
(`\label{thm:sct-twc-torus-weyl}`). -/
theorem evenCohomologyRingMap_permTorusHom_torusEvenPolyHom {k C : Type u} [CommRing k] [Group C]
    (t : groupCohomology (Rep.trivial k C k) 2) (N : ℕ) (w : Equiv.Perm (Fin N))
    (P : MvPolynomial (Fin N) k) :
    evenCohomologyRingMap k (Fin N → C) (permTorusHom C N w) (torusEvenPolyHom t N P) =
      torusEvenPolyHom t N (MvPolynomial.rename (⇑w.symm) P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [torusEvenPolyHom]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]; congr 1
    simp only [torusEvenPolyHom, MvPolynomial.rename_X, MvPolynomial.aeval_X,
      evenCohomologyRingMap_evenOf]
    congr 1
    have hcomp : (Pi.evalMonoidHom (fun _ ↦ C) i).comp (permTorusHom C N w) =
        Pi.evalMonoidHom (fun _ ↦ C) (w.symm i) := MonoidHom.ext fun _ ↦ rfl
    rw [map_comp_id_trivial, map_congr_id_trivial hcomp]

/-- Injectivity of `torusEvenPolyHom (canonicalGenTwo ζ hζ) N` for any finite cyclic group `C`
containing an element `ζ` of order `n` (`\label{thm:sct-twc-torus-weyl}`). -/
theorem torusEvenPolyHom_canonical_injective {n : ℕ} {C : Type} [CommGroup C]
    [Fintype C] [IsCyclic C] (ζ : C) (hζ : orderOf ζ = n) (N : ℕ) :
    Function.Injective (torusEvenPolyHom (canonicalGenTwo ζ hζ) N) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  obtain ⟨u, hu⟩ := canonicalGenTwo_eq_unit_smul_cyclicGenTwo ζ hζ g hg
  have hdvd : n ∣ Nat.card C := by
    rw [Nat.card_eq_fintype_card, ← hζ]; exact orderOf_dvd_card
  have hcard : (Nat.card C : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  let eP : ((Fin N → C) × PUnit) ≃* (Fin N → C) :=
    { toFun := Prod.fst
      invFun := fun v ↦ (v, PUnit.unit)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hfac : (evenCohomologyRingMap (ZMod n) (Fin N → C) eP.toMonoidHom).comp
        (torusEvenPolyHom (canonicalGenTwo ζ hζ) N) =
      torusProdPolyHom (ZMod n) (H := PUnit) (canonicalGenTwo ζ hζ) N := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, torusEvenPolyHom_X, torusProdPolyHom_X,
      evenCohomologyRingMap_evenOf]
    congr 1
    have hcomp : (Pi.evalMonoidHom (fun _ ↦ C) i).comp eP.toMonoidHom =
        torusProdCoord C PUnit i := MonoidHom.ext fun _ ↦ rfl
    change groupCohomology.map eP.toMonoidHom
        (𝟙 (Rep.trivial (ZMod n) ((Fin N → C) × PUnit) (ZMod n))) 2
        (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) i)
          (𝟙 (Rep.trivial (ZMod n) (Fin N → C) (ZMod n))) 2 (canonicalGenTwo ζ hζ)) = _
    rw [map_comp_id_trivial, map_congr_id_trivial hcomp]
  intro P Q hPQ
  have h1 : torusProdPolyHom (ZMod n) (H := PUnit)
        ((u : ZMod n) • cyclicGenTwo (ZMod n) g hg) N P =
      torusProdPolyHom (ZMod n) (H := PUnit)
        ((u : ZMod n) • cyclicGenTwo (ZMod n) g hg) N Q := by
    rw [← hu, ← hfac, AlgHom.comp_apply, AlgHom.comp_apply, hPQ]
  exact torusProdPolyHom_injective g hg hcard (subsingleton_groupCohomology_punit (ZMod n)) u N h1

/-- Subalgebra of Weyl `S_N`-invariant classes in `evenCohomologySubalgebra k (Fin N → C)`
(`\label{def:sct-twc-torus-poly}`). -/
@[expose] def weylInvariantEvenSubalgebra (k C : Type u) [CommRing k] [Group C] (N : ℕ) :
    Subalgebra k (evenCohomologySubalgebra k (Fin N → C)) where
  carrier := {x | ∀ w : Equiv.Perm (Fin N),
    evenCohomologyRingMap k (Fin N → C) (permTorusHom C N w) x = x}
  mul_mem' {x y} hx hy w := by rw [map_mul, hx w, hy w]
  add_mem' {x y} hx hy w := by rw [map_add, hx w, hy w]
  algebraMap_mem' r w := by simp

/-- Elementary symmetric polynomial algebra map `k[c_1, …, c_N] →ₐ[k] weylInvariantEvenSubalgebra`
sending `X i ↦ e_{i+1}(t_1, …, t_N)` (`\label{def:sct-twc-torus-poly}`). -/
@[expose] def torusEsymmPolyHom {k C : Type u} [CommRing k] [Group C]
    (t : groupCohomology (Rep.trivial k C k) 2) (N : ℕ) :
    MvPolynomial (Fin N) k →ₐ[k] weylInvariantEvenSubalgebra k C N :=
  ((torusEvenPolyHom t N).comp
    ((MvPolynomial.symmetricSubalgebra (Fin N) k).val.comp
      (MvPolynomial.esymmAlgEquiv (Fin N) k (Fintype.card_fin N)).toAlgHom)).codRestrict
    (weylInvariantEvenSubalgebra k C N) fun P w ↦ by
      let Q := MvPolynomial.esymmAlgEquiv (Fin N) k (Fintype.card_fin N) P
      have hsym : Q.1.IsSymmetric := Q.2
      change evenCohomologyRingMap k (Fin N → C) (permTorusHom C N w)
        (torusEvenPolyHom t N Q.1) = torusEvenPolyHom t N Q.1
      rw [evenCohomologyRingMap_permTorusHom_torusEvenPolyHom, hsym w.symm]

/-- **Weyl-Invariant Polynomial Subalgebra Identification**: when `torusEvenPolyHom t N` is
injective (in particular for `t = canonicalGenTwo ζ hζ`), `torusEsymmPolyHom t N` is an
isomorphism onto `(torusEvenPolyHom t N).range ⊓ weylInvariantEvenSubalgebra k C N`
(`\label{thm:sct-twc-torus-weyl}`). -/
theorem torusEsymmPolyHom_injective {k C : Type u} [CommRing k] [Group C]
    {t : groupCohomology (Rep.trivial k C k) 2} {N : ℕ}
    (hinj : Function.Injective (torusEvenPolyHom t N)) :
    Function.Injective (torusEsymmPolyHom t N) := by
  intro P Q hPQ
  have h1 := congrArg Subtype.val hPQ
  exact (MvPolynomial.esymmAlgEquiv (Fin N) k (Fintype.card_fin N)).injective
    (Subtype.ext (hinj h1))

theorem range_torusEsymmPolyHom_eq_inf {k C : Type u} [CommRing k] [Group C]
    {t : groupCohomology (Rep.trivial k C k) 2} {N : ℕ}
    (hinj : Function.Injective (torusEvenPolyHom t N))
    (x : evenCohomologySubalgebra k (Fin N → C)) :
    (∃ P : MvPolynomial (Fin N) k, (torusEsymmPolyHom t N P : _) = x) ↔
      x ∈ (torusEvenPolyHom t N).range ∧ x ∈ weylInvariantEvenSubalgebra k C N := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨⟨_, rfl⟩, (torusEsymmPolyHom t N P).2⟩
  · rintro ⟨⟨Q, rfl⟩, hW⟩
    have hsym : Q.IsSymmetric := fun w ↦ hinj <| by
      have h1 := evenCohomologyRingMap_permTorusHom_torusEvenPolyHom t N w.symm Q
      simp only [Equiv.symm_symm] at h1
      rw [← h1]
      exact hW w.symm
    refine ⟨(MvPolynomial.esymmAlgEquiv (Fin N) k (Fintype.card_fin N)).symm ⟨Q, hsym⟩, ?_⟩
    change torusEvenPolyHom t N
      ((MvPolynomial.esymmAlgEquiv (Fin N) k (Fintype.card_fin N)
        ((MvPolynomial.esymmAlgEquiv (Fin N) k (Fintype.card_fin N)).symm ⟨Q, hsym⟩)).1) = _
    rw [AlgEquiv.apply_symm_apply]; rfl

/-- Homogeneous degree-`2i` elementary symmetric Chern class `c_i = e_i(t_1, …, t_N)` in
`H^{2i}(Fin N → C, k)` (`\label{def:sct-twc-torus-chern}`). -/
@[expose] def torusChernClass {k C : Type u} [CommRing k] [Group C]
    (t : groupCohomology (Rep.trivial k C k) 2) (N i : ℕ) :
    groupCohomology (Rep.trivial k (Fin N → C) k) (2 * i) :=
  (torusEvenPolyHom t N (MvPolynomial.esymm (Fin N) k i) : CohomologyRing k (Fin N → C)) (2 * i)

/-- `torusEvenPolyHom t N (esymm i)` is pure of degree `2i`, equal to `evenOf i (torusChernClass)`
(`\label{prop:sct-twc-torus-chern}`). -/
theorem evenOf_torusChernClass {k C : Type u} [CommRing k] [Group C]
    (t : groupCohomology (Rep.trivial k C k) 2) (N i : ℕ) :
    evenOf k (Fin N → C) i (torusChernClass t N i) =
      torusEvenPolyHom t N (MvPolynomial.esymm (Fin N) k i) := by
  have hpure : ∀ (s : Finset (Fin N)),
      ∃ α : groupCohomology (Rep.trivial k (Fin N → C) k) (2 * s.card),
        ∏ j ∈ s, evenOf k (Fin N → C) 1
          (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) j)
            (𝟙 (Rep.trivial k (Fin N → C) k)) 2 t) =
        evenOf k (Fin N → C) s.card α := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨(H0IsoOfIsTrivial (Rep.trivial k (Fin N → C) k)).inv 1, Subtype.ext ?_⟩
      rfl
    | insert a s ha ih =>
      obtain ⟨α, hα⟩ := ih
      rw [Finset.prod_insert ha, hα, Finset.card_insert_of_notMem ha]
      refine ⟨trivialCup k (Fin N → C) 2 (2 * s.card) (2 * (s.card + 1)) (by omega)
          (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) a)
            (𝟙 (Rep.trivial k (Fin N → C) k)) 2 t) α, Subtype.ext ?_⟩
      simp only [Subalgebra.coe_mul, coe_evenOf, DirectSum.of_mul_of]
      exact directSum_of_trivialCup_eq (by omega) _ _
  have hsum : ∃ β : groupCohomology (Rep.trivial k (Fin N → C) k) (2 * i),
      torusEvenPolyHom t N (MvPolynomial.esymm (Fin N) k i) = evenOf k (Fin N → C) i β := by
    let val : Fin N → evenCohomologySubalgebra k (Fin N → C) := fun j ↦
      evenOf k (Fin N → C) 1
        (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) j)
          (𝟙 (Rep.trivial k (Fin N → C) k)) 2 t)
    change ∃ β, MvPolynomial.aeval val (MvPolynomial.esymm (Fin N) k i) = evenOf k (Fin N → C) i β
    rw [MvPolynomial.esymm, map_sum]
    have hterm : ∀ s ∈ (Finset.univ : Finset (Fin N)).powersetCard i,
        ∃ α : groupCohomology (Rep.trivial k (Fin N → C) k) (2 * i),
          MvPolynomial.aeval val (∏ j ∈ s, MvPolynomial.X j) =
          evenOf k (Fin N → C) i α := fun s hs ↦ by
      obtain ⟨α, hα⟩ := hpure s
      have hcard : s.card = i := (Finset.mem_powersetCard.mp hs).2
      subst hcard
      refine ⟨α, ?_⟩
      rw [map_prod (MvPolynomial.aeval (R := k) val)]
      simpa only [MvPolynomial.aeval_X] using hα
    classical
    choose α hα using hterm
    refine ⟨∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard i,
        if hs : s ∈ (Finset.univ : Finset (Fin N)).powersetCard i then α s hs else 0, ?_⟩
    apply Subtype.ext
    change (evenCohomologySubalgebra k (Fin N → C)).val _ = _
    rw [map_sum (evenCohomologySubalgebra k (Fin N → C)).val, coe_evenOf, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Subalgebra.coe_val, hs, ↓reduceDIte]; rw [hα s hs, coe_evenOf]
  obtain ⟨β, hβ⟩ := hsum
  have hβ_eq : torusChernClass t N i = β := by
    simp only [torusChernClass, hβ, coe_evenOf, DirectSum.of_eq_same]
  rw [hβ_eq, hβ]

@[simp] theorem torusChernClass_zero {k C : Type u} [CommRing k] [Group C]
    (t : groupCohomology (Rep.trivial k C k) 2) (N : ℕ) :
    torusChernClass t N 0 = (H0IsoOfIsTrivial (Rep.trivial k (Fin N → C) k)).inv 1 := by
  simp only [torusChernClass, MvPolynomial.esymm_zero, map_one]; rfl

theorem torusChernClass_one {k C : Type u} [CommRing k] [Group C]
    (t : groupCohomology (Rep.trivial k C k) 2) (N : ℕ) :
    torusChernClass t N 1 =
      ∑ i : Fin N, groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) i)
        (𝟙 (Rep.trivial k (Fin N → C) k)) 2 t := by
  let u : Fin N → groupCohomology (Rep.trivial k (Fin N → C) k) (2 * 1) := fun i ↦
    groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) i)
      (𝟙 (Rep.trivial k (Fin N → C) k)) 2 t
  change torusChernClass t N 1 = ∑ i : Fin N, u i
  apply of_eq_iff
  rw [← coe_evenOf, evenOf_torusChernClass, MvPolynomial.esymm_one, map_sum]
  change (evenCohomologySubalgebra k (Fin N → C)).val _ = _
  rw [map_sum (evenCohomologySubalgebra k (Fin N → C)).val, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [torusEvenPolyHom, MvPolynomial.aeval_X, Subalgebra.coe_val, coe_evenOf, u]

theorem torusChernClass_eq_zero_of_gt {k C : Type u} [CommRing k] [Group C]
    (t : groupCohomology (Rep.trivial k C k) 2) {N i : ℕ} (hi : N < i) :
    torusChernClass t N i = 0 := by
  unfold torusChernClass torusEvenPolyHom
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm,
    Multiset.esymm_of_card_lt (by simp [hi]), Subalgebra.coe_zero]
  rfl

/-- Weyl `S_N`-invariance of `torusChernClass` (`\label{prop:sct-twc-torus-chern}`). -/
theorem map_permTorusHom_torusChernClass {k C : Type u} [CommRing k] [Group C]
    (t : groupCohomology (Rep.trivial k C k) 2) (N i : ℕ) (w : Equiv.Perm (Fin N)) :
    groupCohomology.map (permTorusHom C N w) (𝟙 (Rep.trivial k (Fin N → C) k)) (2 * i)
        (torusChernClass t N i) =
      torusChernClass t N i := by
  have h := evenCohomologyRingMap_permTorusHom_torusEvenPolyHom t N w
    (MvPolynomial.esymm (Fin N) k i)
  rw [MvPolynomial.esymm_isSymmetric (Fin N) k i w.symm, ← evenOf_torusChernClass,
    evenCohomologyRingMap_evenOf] at h
  exact of_eq_iff (congrArg Subtype.val h)

/-- **Galois / Scalar Scaling of `torusChernClass`**: if `σ : C →* C` scales `t` by `c : k`, then
`(Pi.map σ)^*(c_i) = c ^ i • c_i` (`\label{prop:sct-twc-torus-chern}`). -/
theorem map_pi_torusChernClass_of_smul {k C : Type u} [CommRing k] [Group C]
    (t : groupCohomology (Rep.trivial k C k) 2) (σ : C →* C) (c : k)
    (hσ : groupCohomology.map σ (𝟙 (Rep.trivial k C k)) 2 t = c • t) (N i : ℕ) :
    groupCohomology.map (piMapMonoidHom fun _ : Fin N ↦ σ)
        (𝟙 (Rep.trivial k (Fin N → C) k)) (2 * i) (torusChernClass t N i) =
      c ^ i • torusChernClass t N i := by
  apply of_eq_iff
  rw [← coe_evenOf, ← evenCohomologyRingMap_evenOf, evenOf_torusChernClass,
    ← coe_evenOf, evenOf_smul', evenOf_torusChernClass]
  apply congrArg Subtype.val
  let val : Fin N → evenCohomologySubalgebra k (Fin N → C) := fun j ↦
    evenOf k (Fin N → C) 1
      (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) j)
        (𝟙 (Rep.trivial k (Fin N → C) k)) 2 t)
  change evenCohomologyRingMap k (Fin N → C) (piMapMonoidHom fun _ : Fin N ↦ σ)
      (MvPolynomial.aeval val (MvPolynomial.esymm (Fin N) k i)) =
    c ^ i • MvPolynomial.aeval val (MvPolynomial.esymm (Fin N) k i)
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_esymm_eq_multiset_esymm,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, Multiset.pow_smul_esymm, Multiset.map_map]
  congr 1; refine Multiset.map_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply, val, evenCohomologyRingMap_evenOf]
  have hcomm : (Pi.evalMonoidHom (fun _ ↦ C) j).comp (piMapMonoidHom fun _ : Fin N ↦ σ) =
      σ.comp (Pi.evalMonoidHom (fun _ ↦ C) j) := MonoidHom.ext fun _ ↦ rfl
  have hmap : groupCohomology.map (piMapMonoidHom fun _ : Fin N ↦ σ)
        (𝟙 (Rep.trivial k (Fin N → C) k)) 2
        (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) j)
          (𝟙 (Rep.trivial k (Fin N → C) k)) 2 t) =
      c • groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) j)
        (𝟙 (Rep.trivial k (Fin N → C) k)) 2 t := by
    rw [map_comp_id_trivial, map_congr_id_trivial hcomm, ← map_comp_id_trivial, hσ, map_smul]
  rw [hmap, evenOf_smul']

/-- **Modulus Coherence of `torusChernClass`**: coefficient reduction `σ : k →+* k'` carrying
`t₁ ↦ t₀` carries `torusChernClass t₁ N i` to `torusChernClass t₀ N i`
(`\label{prop:sct-twc-torus-chern}`). -/
theorem cohomologyCoeffMap_torusChernClass {k k' C : Type u} [CommRing k] [CommRing k'] [Group C]
    (σ : k →+* k') (t₁ : groupCohomology (Rep.trivial k C k) 2)
    (t₀ : groupCohomology (Rep.trivial k' C k') 2)
    (ht : cohomologyCoeffMap σ C 2 t₁ = t₀) (N i : ℕ) :
    cohomologyCoeffMap σ (Fin N → C) (2 * i) (torusChernClass t₁ N i) =
      torusChernClass t₀ N i := by
  apply of_eq_iff
  rw [← cohomologyRingCoeffMap_of, ← coe_evenOf, evenOf_torusChernClass, ← coe_evenOf,
    evenOf_torusChernClass]
  have hP : ∀ P : MvPolynomial (Fin N) k,
      cohomologyRingCoeffMap σ (Fin N → C)
          (torusEvenPolyHom t₁ N P : CohomologyRing k (Fin N → C)) =
        (torusEvenPolyHom t₀ N (MvPolynomial.map σ P) : CohomologyRing k' (Fin N → C)) := fun P ↦ by
    induction P using MvPolynomial.induction_on with
    | C r =>
      have h1 : (torusEvenPolyHom t₁ N (MvPolynomial.C r) : CohomologyRing k (Fin N → C)) =
          DirectSum.of _ 0 (r • (H0IsoOfIsTrivial (Rep.trivial k (Fin N → C) k)).inv 1) := by
        rw [torusEvenPolyHom, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
        change (r • evenOf k (Fin N → C) 0
          ((H0IsoOfIsTrivial (Rep.trivial k (Fin N → C) k)).inv 1) :
            CohomologyRing k (Fin N → C)) = _
        rw [← Subalgebra.coe_smul, ← evenOf_smul', coe_evenOf]
      have h2 : (torusEvenPolyHom t₀ N (MvPolynomial.map σ (MvPolynomial.C r)) :
            CohomologyRing k' (Fin N → C)) =
          DirectSum.of _ 0
            (σ r • (H0IsoOfIsTrivial (Rep.trivial k' (Fin N → C) k')).inv 1) := by
        rw [MvPolynomial.map_C, torusEvenPolyHom, MvPolynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one]
        change (σ r • evenOf k' (Fin N → C) 0
          ((H0IsoOfIsTrivial (Rep.trivial k' (Fin N → C) k')).inv 1) :
            CohomologyRing k' (Fin N → C)) = _
        rw [← Subalgebra.coe_smul, ← evenOf_smul', coe_evenOf]
      rw [h1, h2, cohomologyRingCoeffMap_of, cohomologyCoeffMap_smul, cohomologyCoeffMap_one]
    | add p q hp hq => simp only [map_add, Subalgebra.coe_add, hp, hq]
    | mul_X p j hp =>
      simp only [map_mul, Subalgebra.coe_mul, hp]; congr 1
      simp only [torusEvenPolyHom, MvPolynomial.map_X, MvPolynomial.aeval_X, coe_evenOf,
        cohomologyRingCoeffMap_of, cohomologyCoeffMap_map, ht]
  simpa only [MvPolynomial.map_esymm] using hP (MvPolynomial.esymm (Fin N) k i)

/-- **Block-Sum Torus Homomorphism** `(Fin a → C) × (Fin b → C) →* (Fin (a + b) → C)`
matching `blockDirectSumHom_diagonalTorusHom` (`\label{prop:sct-twc-torus-whitney}`). -/
@[expose] def torusBlockSumHom (C : Type u) [Group C] (a b : ℕ) :
    ((Fin a → C) × (Fin b → C)) →* (Fin (a + b) → C) where
  toFun uv := Sum.elim uv.1 uv.2 ∘ finSumFinEquiv.symm
  map_one' := funext fun i ↦ by
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp
  map_mul' _ _ := funext fun i ↦ by
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp

/-- **Whitney Sum Formula on Tori**:
`torusBlockSumHom^*(c_m) = ∑_{p=0}^m pr₁^*(c_p) ⌣ pr₂^*(c_{m-p})`
(`\label{prop:sct-twc-torus-whitney}`). -/
theorem torusChernClass_blockSum {k C : Type u} [CommRing k] [Group C]
    (t : groupCohomology (Rep.trivial k C k) 2) (a b m : ℕ) :
    groupCohomology.map (torusBlockSumHom C a b)
        (𝟙 (Rep.trivial k ((Fin a → C) × (Fin b → C)) k)) (2 * m)
        (torusChernClass t (a + b) m) =
      ∑ p : Fin (m + 1),
        trivialCup k ((Fin a → C) × (Fin b → C)) (2 * p.val) (2 * (m - p.val)) (2 * m) (by omega)
          (groupCohomology.map (MonoidHom.fst (Fin a → C) (Fin b → C))
            (𝟙 (Rep.trivial k ((Fin a → C) × (Fin b → C)) k)) (2 * p.val)
            (torusChernClass t a p.val))
          (groupCohomology.map (MonoidHom.snd (Fin a → C) (Fin b → C))
            (𝟙 (Rep.trivial k ((Fin a → C) × (Fin b → C)) k)) (2 * (m - p.val))
            (torusChernClass t b (m - p.val))) := by
  apply of_eq_iff
  rw [← coe_evenOf, ← evenCohomologyRingMap_evenOf, evenOf_torusChernClass]
  have hRHS : DirectSum.of
      (fun d ↦ (groupCohomology (Rep.trivial k ((Fin a → C) × (Fin b → C)) k) d : Type u)) (2 * m)
      (∑ p : Fin (m + 1),
        trivialCup k ((Fin a → C) × (Fin b → C)) (2 * p.val) (2 * (m - p.val)) (2 * m) (by omega)
          (groupCohomology.map (MonoidHom.fst (Fin a → C) (Fin b → C))
            (𝟙 (Rep.trivial k ((Fin a → C) × (Fin b → C)) k)) (2 * p.val)
            (torusChernClass t a p.val))
          (groupCohomology.map (MonoidHom.snd (Fin a → C) (Fin b → C))
            (𝟙 (Rep.trivial k ((Fin a → C) × (Fin b → C)) k)) (2 * (m - p.val))
            (torusChernClass t b (m - p.val)))) =
      ((evenCohomologySubalgebra k ((Fin a → C) × (Fin b → C))).val
        (∑ p : Fin (m + 1),
          evenCohomologyRingMap k (Fin a → C) (MonoidHom.fst (Fin a → C) (Fin b → C))
            (evenOf k (Fin a → C) p.val (torusChernClass t a p.val)) *
          evenCohomologyRingMap k (Fin b → C) (MonoidHom.snd (Fin a → C) (Fin b → C))
            (evenOf k (Fin b → C) (m - p.val) (torusChernClass t b (m - p.val))))) := by
    rw [map_sum, map_sum (evenCohomologySubalgebra k ((Fin a → C) × (Fin b → C))).val]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Subalgebra.coe_val, Subalgebra.coe_mul, evenCohomologyRingMap_evenOf,
      evenCohomologyRingMap_evenOf, coe_evenOf, coe_evenOf, DirectSum.of_mul_of]
    exact (directSum_of_trivialCup_eq (by omega) _ _).symm
  rw [hRHS]; apply congrArg Subtype.val
  let f := fun i : Fin (a + b) ↦
    evenCohomologyRingMap k (Fin (a + b) → C) (torusBlockSumHom C a b)
      (evenOf k (Fin (a + b) → C) 1
        (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) i)
          (𝟙 (Rep.trivial k (Fin (a + b) → C) k)) 2 t))
  let fa := fun i : Fin a ↦
    evenCohomologyRingMap k (Fin a → C) (MonoidHom.fst (Fin a → C) (Fin b → C))
      (evenOf k (Fin a → C) 1
        (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) i)
          (𝟙 (Rep.trivial k (Fin a → C) k)) 2 t))
  let fb := fun j : Fin b ↦
    evenCohomologyRingMap k (Fin b → C) (MonoidHom.snd (Fin a → C) (Fin b → C))
      (evenOf k (Fin b → C) 1
        (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) j)
          (𝟙 (Rep.trivial k (Fin b → C) k)) 2 t))
  have hLHS : evenCohomologyRingMap k (Fin (a + b) → C) (torusBlockSumHom C a b)
      (torusEvenPolyHom t (a + b) (MvPolynomial.esymm (Fin (a + b)) k m)) =
      ((Finset.univ : Finset (Fin (a + b))).val.map f).esymm m := by
    rw [torusEvenPolyHom, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hmult : (Finset.univ : Finset (Fin (a + b))).val.map f =
      (Finset.univ : Finset (Fin a)).val.map fa + (Finset.univ : Finset (Fin b)).val.map fb := by
    have huniv : (Finset.univ : Finset (Fin (a + b))).val =
        ((Finset.univ : Finset (Fin a)).val.map (finSumFinEquiv ∘ Sum.inl)) +
        ((Finset.univ : Finset (Fin b)).val.map (finSumFinEquiv ∘ Sum.inr)) := by
      rw [← Multiset.map_map, ← Multiset.map_map, ← Multiset.map_add]
      have hsum_univ : (Finset.univ : Finset (Fin a ⊕ Fin b)).val =
          (Finset.univ : Finset (Fin a)).val.map Sum.inl +
          (Finset.univ : Finset (Fin b)).val.map Sum.inr := by
        have h : (Finset.univ : Finset (Fin a ⊕ Fin b)) =
            (Finset.univ : Finset (Fin a)).disjSum (Finset.univ : Finset (Fin b)) := by
          ext x; cases x <;> simp
        rw [h]; rfl
      rw [← hsum_univ]
      conv_lhs => rw [← Finset.map_univ_equiv finSumFinEquiv]
      rfl
    rw [huniv, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    congr 1
    · refine Multiset.map_congr rfl fun i _ ↦ ?_
      simp only [Function.comp_apply, f, fa, evenCohomologyRingMap_evenOf]
      congr 1
      have hhom : (Pi.evalMonoidHom (fun _ ↦ C) (finSumFinEquiv (Sum.inl i))).comp
          (torusBlockSumHom C a b) =
          (Pi.evalMonoidHom (fun _ ↦ C) i).comp (MonoidHom.fst (Fin a → C) (Fin b → C)) :=
        MonoidHom.ext fun _ ↦ by simp [torusBlockSumHom]
      rw [map_comp_id_trivial, map_congr_id_trivial hhom, ← map_comp_id_trivial]
    · refine Multiset.map_congr rfl fun j _ ↦ ?_
      simp only [Function.comp_apply, f, fb, evenCohomologyRingMap_evenOf]
      congr 1
      have hhom : (Pi.evalMonoidHom (fun _ ↦ C) (finSumFinEquiv (Sum.inr j))).comp
          (torusBlockSumHom C a b) =
          (Pi.evalMonoidHom (fun _ ↦ C) j).comp (MonoidHom.snd (Fin a → C) (Fin b → C)) :=
        MonoidHom.ext fun _ ↦ by simp [torusBlockSumHom]
      rw [map_comp_id_trivial, map_congr_id_trivial hhom, ← map_comp_id_trivial]
  rw [hLHS, hmult, multiset_esymm_add]
  symm
  refine Finset.sum_bij (fun q _ ↦ (q.val, m - q.val))
    (fun q _ ↦ Finset.mem_antidiagonal.mpr (by omega))
    (fun q₁ _ q₂ _ h ↦ Fin.ext (congrArg Prod.fst h))
    (fun p hp ↦
      have hpm : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      ⟨⟨p.1, by omega⟩, Finset.mem_univ _, Prod.ext rfl (by dsimp only; omega)⟩)
    fun q _ ↦ ?_
  rw [evenOf_torusChernClass, evenOf_torusChernClass, torusEvenPolyHom, torusEvenPolyHom,
    ← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_esymm_eq_multiset_esymm,
    ← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_esymm_eq_multiset_esymm]

/-- **Stabilization on Tori**: restricting `torusChernClass t (N + 1) i` along `u ↦ (u, 1)` yields
`torusChernClass t N i` (`\label{prop:sct-twc-torus-whitney}`). -/
theorem torusChernClass_stabilize {k C : Type u} [CommRing k] [Group C]
    (t : groupCohomology (Rep.trivial k C k) 2) (N i : ℕ) :
    groupCohomology.map ((torusBlockSumHom C N 1).comp (MonoidHom.inl (Fin N → C) (Fin 1 → C)))
        (𝟙 (Rep.trivial k (Fin N → C) k)) (2 * i) (torusChernClass t (N + 1) i) =
      torusChernClass t N i := by
  let stab := (torusBlockSumHom C N 1).comp (MonoidHom.inl (Fin N → C) (Fin 1 → C))
  apply of_eq_iff
  rw [← coe_evenOf, ← evenCohomologyRingMap_evenOf, evenOf_torusChernClass, ← coe_evenOf,
    evenOf_torusChernClass]
  apply congrArg Subtype.val
  let f := fun j : Fin (N + 1) ↦
    evenCohomologyRingMap k (Fin (N + 1) → C) stab
      (evenOf k (Fin (N + 1) → C) 1
        (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) j)
          (𝟙 (Rep.trivial k (Fin (N + 1) → C) k)) 2 t))
  let g := fun j : Fin N ↦
    evenOf k (Fin N → C) 1
      (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) j)
        (𝟙 (Rep.trivial k (Fin N → C) k)) 2 t)
  rw [torusEvenPolyHom, torusEvenPolyHom, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have huniv : (Finset.univ : Finset (Fin (N + 1))).val =
      (Fin.last N) ::ₘ (Finset.univ : Finset (Fin N)).val.map Fin.castSucc := by
    have h1 : (Finset.univ : Finset (Fin (N + 1))) =
        insert (Fin.last N) ((Finset.univ : Finset (Fin N)).map Fin.castSuccEmb) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
        true_iff]
      exact Fin.lastCases (Or.inl rfl) (fun l ↦ Or.inr ⟨l, trivial, rfl⟩) j
    rw [h1, Finset.insert_val_of_notMem (by simp)]
    rfl
  have hlast : f (Fin.last N) = 0 := by
    apply Subtype.ext; simp only [f, evenCohomologyRingMap_evenOf, coe_evenOf, Subalgebra.coe_zero]
    have htriv : (Pi.evalMonoidHom (fun _ ↦ C) (Fin.last N)).comp stab =
        (1 : PUnit →* C).comp (1 : (Fin N → C) →* PUnit) :=
      MonoidHom.ext fun u ↦ by
        change (Sum.elim u (1 : Fin 1 → C) (finSumFinEquiv.symm (Fin.last N))) = 1
        have hl : Fin.last N = finSumFinEquiv (Sum.inr (0 : Fin 1)) := by ext; simp
        rw [hl, finSumFinEquiv.symm_apply_apply]; rfl
    have hzero : groupCohomology.map (1 : PUnit →* C) (𝟙 (Rep.trivial k PUnit k)) 2 t = 0 :=
      @Subsingleton.elim _ (subsingleton_groupCohomology_punit k 1) _ 0
    have hmap : groupCohomology.map stab (𝟙 (Rep.trivial k (Fin N → C) k)) 2
        (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) (Fin.last N))
          (𝟙 (Rep.trivial k (Fin (N + 1) → C) k)) 2 t) = 0 := by
      rw [map_comp_id_trivial, map_congr_id_trivial htriv, ← map_comp_id_trivial, hzero, map_zero]
    rw [hmap, map_zero]
  have hcast : ∀ j : Fin N, f j.castSucc = g j := fun j ↦ by
    simp only [f, g, evenCohomologyRingMap_evenOf]; congr 1
    have hhom : (Pi.evalMonoidHom (fun _ ↦ C) j.castSucc).comp stab =
        Pi.evalMonoidHom (fun _ ↦ C) j := MonoidHom.ext fun u ↦ by
      change Sum.elim u (1 : Fin 1 → C) (finSumFinEquiv.symm j.castSucc) = u j
      have hj : j.castSucc = finSumFinEquiv (Sum.inl j) := by ext; simp
      rw [hj, finSumFinEquiv.symm_apply_apply]; rfl
    rw [map_comp_id_trivial, map_congr_id_trivial hhom]
  change ((Finset.univ : Finset (Fin (N + 1))).val.map f).esymm i =
    ((Finset.univ : Finset (Fin N)).val.map g).esymm i
  rw [huniv, Multiset.map_cons, hlast, multiset_esymm_cons_zero, Multiset.map_map]
  congr 1; exact Multiset.map_congr rfl fun j _ ↦ hcast j

/-- Classifying-space bridge: transferring `torusChernClass` to `H^{2i}(BT_N(Fq); ZMod n)` via
`torusClassifyingCohomologyIso` (`\label{prop:sct-twc-classifying}`). -/
@[expose] def classifyingTorusChernClass {n : ℕ} {Fq : Type} [Field Fq] [Fintype Fq]
    (ζ : Fqˣ) (hζ : orderOf ζ = n) (N i : ℕ) :
    (TopCat.of (TauCeti.classifyingSpace (Fin N → Fqˣ))).singularCohomology
      (ModuleCat.of (ZMod n) (ZMod n)) (ZMod n) (ModuleCat.of (ZMod n) (ZMod n)) (2 * i) :=
  let _ := Classical.decEq Fq
  (torusClassifyingCohomologyIso (ZMod n) Fq (ZMod n) N (2 * i)).inv
    (torusChernClass (canonicalGenTwo ζ hζ) N i)

@[simp] theorem torusClassifyingCohomologyIso_hom_classifyingTorusChernClass {n : ℕ}
    {Fq : Type} [Field Fq] [Fintype Fq] (ζ : Fqˣ) (hζ : orderOf ζ = n) (N i : ℕ) :
    let _ := Classical.decEq Fq
    (torusClassifyingCohomologyIso (ZMod n) Fq (ZMod n) N (2 * i)).hom
        (classifyingTorusChernClass ζ hζ N i) =
      torusChernClass (canonicalGenTwo ζ hζ) N i := by
  classical
  exact (torusClassifyingCohomologyIso (ZMod n) Fq (ZMod n) N (2 * i)).inv_hom_id_apply _

end SymmetricAndFiniteTorus

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylCohomology
